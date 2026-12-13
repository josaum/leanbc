//! Reduce a closed application when the caller needs just one field or a
//! natural literal. Carry substitutions in a local environment so unused
//! motives, branches and proofs need never be built in the expression arena.
//! Only ordinary beta, zeta, delta, projection and constructor iota steps run
//! here. A stuck demand resumes the normal VM at the original application.

use super::{KRuleHook, Vm, VmError};
use crate::inst_expr_levels;
use alloc::vec;
use alloc::vec::Vec;
use lbc_isa::{
    Arena, BigNat, CM_IS_NAT_BUILTIN, ConstId, ConstantInfo, ExprId, ExprKind, ExprTag, GenMap,
};

// Bounds on temporary state, independent of the ordinary reduction fuel.
// Arithmetic operands may ask the normal VM for another closed reduction.
// Give a new VM enough observations before judging the fallback rate.
const MIN_FALLBACK_STEPS: u64 = 4_096;
const MAX_NESTING: u32 = 8;
const MAX_BINDINGS: usize = 131_072;
const MAX_SPINE: usize = 8192;
const MAX_FRAMES: usize = 4096;
const MAX_QUOTE_DEPTH: u32 = 128;
const MAX_QUOTE_NODES: u32 = 4096;

#[derive(Clone, Copy)]
struct Term {
    expr: ExprId,
    // One-based index of the innermost binding. Zero is the empty environment.
    scope: usize,
}

struct Binding {
    outer: usize,
    value: Term,
}

impl Term {
    fn closed(expr: ExprId) -> Self {
        Self { expr, scope: 0 }
    }

    fn lookup(self, env: &[Binding], index: u32) -> Option<usize> {
        let mut scope = self.scope;
        for _ in 0..index {
            scope = env.get(scope.checked_sub(1)?)?.outer;
        }
        scope.checked_sub(1)
    }

    // Resolve variables at capture time. A tail call passing through an
    // argument then keeps its original closure, without a chain of aliases.
    fn capture(self, arena: &Arena, env: &[Binding], expr: ExprId) -> Option<Self> {
        let node = arena.expr_node(expr);
        if node.tag == ExprTag::BVar {
            Some(env.get(self.lookup(env, node.a)?)?.value)
        } else if node.has_loose_bvars() {
            Some(Self { expr, ..self })
        } else {
            Some(Self::closed(expr))
        }
    }

    // Read back only the requested operand. Memoizing a binding is safe
    // because readback performs substitution alone, without reduction.
    fn quote(
        self,
        arena: &mut Arena,
        env: &mut [Binding],
        depth: u32,
        left: &mut u32,
    ) -> Option<ExprId> {
        let depth = depth.checked_sub(1)?;
        *left = left.checked_sub(1)?;
        if !arena.expr_node(self.expr).has_loose_bvars() {
            return Some(self.expr);
        }
        let child = |expr| Self { expr, ..self };
        match arena.expr_kind(self.expr) {
            ExprKind::BVar(index) => {
                let i = self.lookup(env, index)?;
                let value = env.get(i)?.value.quote(arena, env, depth, left)?;
                env[i].value = Self::closed(value);
                Some(value)
            }
            ExprKind::App { fn_expr, arg } => {
                let f = child(fn_expr).quote(arena, env, depth, left)?;
                let x = child(arg).quote(arena, env, depth, left)?;
                Some(arena.mk_app(f, x))
            }
            ExprKind::Proj {
                type_id,
                field_idx,
                struct_expr,
            } => {
                let s = child(struct_expr).quote(arena, env, depth, left)?;
                Some(arena.mk_proj(type_id, field_idx, s))
            }
            // Leave substitution under further binders to the ordinary VM.
            _ => None,
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum Demand {
    Field(ConstId, u32),
    Numeral,
    Rec {
        head: ExprId,
        prefix: Option<ExprId>,
    },
}

struct Frame {
    demand: Demand,
    base: usize,
    mark: usize,
}

fn specialize(
    arena: &mut Arena,
    head: ExprId,
    body: ExprId,
    cache: &mut GenMap<(ExprId, ExprId), ExprId>,
) -> Option<Term> {
    if !arena.expr_node(body).has_level_param() {
        return Some(Term::closed(body));
    }
    // The head includes every universe argument. Different recursor rules
    // can use the same head, so the body must also be part of the key.
    if let Some(expr) = cache.get((head, body)) {
        return Some(Term::closed(expr));
    }
    let ExprKind::Const { levels, .. } = arena.expr_kind(head) else {
        return None;
    };
    let levels = levels.to_vec();
    let expr = inst_expr_levels(arena, body, &levels);
    cache.insert((head, body), expr);
    Some(Term::closed(expr))
}

impl Vm<'_, '_> {
    // Repeatedly retrying shorter prefixes of a stuck demand can cost
    // quadratic time. Stop if most of the work has been abandoned. Cheap
    // misses interspersed with successful large reductions are harmless.
    fn too_many_fallbacks(&self) -> bool {
        self.stats.lazy_fallback_steps >= MIN_FALLBACK_STEPS
            && self.stats.lazy_fallback_steps > self.stats.lazy_steps / 2
    }

    /// None means unsupported. Propagate VM errors and charge work even
    /// when a later step falls back. Returning a field does not unfold it.
    pub(super) fn reduce_closed<K: KRuleHook>(
        &mut self,
        arena: &mut Arena,
        app: ExprId,
        demand: Demand,
        hook: &mut K,
    ) -> Option<Result<ExprId, VmError>> {
        let previous = self.stats.lazy_fallback_steps;
        if self.too_many_fallbacks() {
            return None;
        }
        let start = self.stats.lazy_steps;
        let result = self.try_demand(arena, app, demand, hook);
        if result.is_none() {
            // Include nested attempts exactly once. No fuel is refunded.
            self.stats.lazy_fallback_steps = previous + (self.stats.lazy_steps - start);
        }
        result
    }

    fn try_demand<K: KRuleHook>(
        &mut self,
        arena: &mut Arena,
        app: ExprId,
        demand: Demand,
        hook: &mut K,
    ) -> Option<Result<ExprId, VmError>> {
        let node = arena.expr_node(app);
        if self.call_depth > MAX_NESTING
            || node.has_loose_bvars()
            || node.has_fvar()
            || self.rewrites.is_some()
        {
            return None;
        }
        let ExprKind::App {
            fn_expr: prefix,
            arg: last,
        } = arena.expr_kind(app)
        else {
            return None;
        };
        let mut memo = None;
        let mut cur = Term::closed(app);
        let mut args = Vec::<Term>::new();
        let mut env = Vec::<Binding>::new();
        let mut levels = GenMap::placeholder();
        let mut frames = vec![Frame {
            demand,
            base: 0,
            mark: 0,
        }];
        loop {
            if env.len() >= MAX_BINDINGS || args.len() >= MAX_SPINE || frames.len() >= MAX_FRAMES {
                return None;
            }
            let base = frames.last()?.base;
            let arity = args.len().checked_sub(base)?;
            let kind = arena.expr_kind(cur.expr);
            if let ExprKind::App { fn_expr, arg } = kind {
                args.push(cur.capture(arena, &env, arg)?);
                cur.expr = fn_expr;
                continue;
            }
            if let ExprKind::BVar(_) = kind {
                cur = cur.capture(arena, &env, cur.expr)?;
                continue;
            }
            if let Err(err) = self.tick() {
                return Some(Err(err));
            }
            self.stats.lazy_steps += 1;
            let ctor = match kind {
                ExprKind::Lam { .. } if arity > 0 => {
                    // One multi-argument beta step, as in the ordinary WHNF loop.
                    if arity > MAX_BINDINGS - env.len() {
                        return None;
                    }
                    while args.len() > base {
                        let ExprKind::Lam { body, .. } = arena.expr_kind(cur.expr) else {
                            break;
                        };
                        env.push(Binding {
                            outer: cur.scope,
                            value: args.pop()?,
                        });
                        cur = Term {
                            expr: body,
                            scope: env.len(),
                        };
                    }
                    continue;
                }
                ExprKind::Let { val, body, .. } => {
                    let value = cur.capture(arena, &env, val)?;
                    env.push(Binding {
                        outer: cur.scope,
                        value,
                    });
                    cur = Term {
                        expr: body,
                        scope: env.len(),
                    };
                    continue;
                }
                ExprKind::Proj {
                    type_id,
                    field_idx,
                    struct_expr,
                } => {
                    frames.push(Frame {
                        demand: Demand::Field(type_id, field_idx),
                        base: args.len(),
                        mark: env.len(),
                    });
                    cur.expr = struct_expr;
                    continue;
                }
                ExprKind::Const { id, levels: us } => {
                    let decl = self.get_decl(id)?;
                    if decl.header().level_params.len() != us.len() || decl.is_unsafe() {
                        return None;
                    }
                    let builtin = self.meta.get(id) & CM_IS_NAT_BUILTIN != 0;
                    match decl {
                        ConstantInfo::Def(v) if !builtin => {
                            cur = specialize(arena, cur.expr, v.value, &mut levels)?;
                            continue;
                        }
                        ConstantInfo::Rec(rec) if !rec.k && arity > rec.major_idx() => {
                            let major = args[args.len() - 1 - rec.major_idx()];
                            // Only normalize the last argument if reduction itself
                            // demands that exact closed expression as a major.
                            let direct = matches!(demand, Demand::Numeral)
                                && major.expr == last
                                && major.scope == 0;
                            frames.push(Frame {
                                demand: Demand::Rec {
                                    head: cur.expr,
                                    prefix: direct.then_some(prefix),
                                },
                                base: args.len(),
                                mark: env.len(),
                            });
                            cur = major;
                            continue;
                        }
                        ConstantInfo::Ctor(_) => id,
                        _ if builtin && arity == 2 && frames.len() > 1 => {
                            // Share the VM's validated arithmetic and its caches.
                            let mut call = cur.expr;
                            for _ in 0..2 {
                                let mut remaining = MAX_QUOTE_NODES;
                                let arg = args.pop()?.quote(
                                    arena,
                                    &mut env,
                                    MAX_QUOTE_DEPTH,
                                    &mut remaining,
                                )?;
                                call = arena.mk_app(call, arg);
                            }
                            match self.whnf_with_k(arena, call, hook) {
                                Err(err) => return Some(Err(err)),
                                Ok(val) if val == call || self.too_many_fallbacks() => {
                                    return None;
                                }
                                Ok(val) => cur = Term::closed(val),
                            }
                            continue;
                        }
                        _ => return None,
                    }
                }
                ExprKind::LitNatSmall(n) if arity == 0 => {
                    match frames.last()?.demand {
                        Demand::Numeral => {
                            if let Some(key) = memo {
                                self.caches.store_whnf_cache(arena, key, cur.expr, true);
                            }
                            return Some(Ok(cur.expr));
                        }
                        Demand::Rec {
                            prefix: Some(f), ..
                        } if cur.expr != last && memo.is_none() => {
                            let key = arena.mk_app(f, cur.expr);
                            if let Some(hit) = self.caches.probe_whnf_cache(arena, key, true)
                                && matches!(arena.expr_kind(hit), ExprKind::LitNatSmall(_))
                            {
                                return Some(Ok(hit));
                            }
                            memo = Some(key);
                        }
                        _ => {}
                    }
                    if n == 0 {
                        self.wk.nat_zero?
                    } else {
                        args.push(Term::closed(arena.mk_lit_nat(BigNat::from_u64(n - 1))));
                        self.wk.nat_succ?
                    }
                }
                _ => return None,
            };

            let ConstantInfo::Ctor(c) = self.get_decl(ctor)? else {
                return None;
            };
            let frame = frames.pop()?;
            let fields = c.num_fields as usize;
            if args.len() - base != c.num_params as usize + fields {
                return None;
            }
            // The spine is reversed. Drop constructor parameters first.
            args.truncate(base + fields);
            match frame.demand {
                Demand::Numeral => return None,
                Demand::Field(ty, field) => {
                    if c.induct != ty || field >= c.num_fields {
                        return None;
                    }
                    cur = args[args.len() - 1 - field as usize];
                    args.truncate(base);
                    if frames.is_empty() {
                        // Preserve the caller's transparency for the chosen field.
                        // No binding from this evaluator may escape into the arena.
                        return (!arena.expr_node(cur.expr).has_loose_bvars())
                            .then_some(Ok(cur.expr));
                    }
                    env.truncate(frame.mark.max(cur.scope));
                }
                Demand::Rec { head, .. } => {
                    let ExprKind::Const { id, .. } = arena.expr_kind(head) else {
                        return None;
                    };
                    let ConstantInfo::Rec(rec) = self.get_decl(id)? else {
                        return None;
                    };
                    let rule = rec.rules.iter().find(|r| r.ctor == ctor)?;
                    if rule.nfields != c.num_fields {
                        return None;
                    }
                    // Replace the major and indices by the fields. Keep the
                    // parameters, motives, minors and all trailing arguments.
                    let at = base.checked_sub(rec.major_idx() + 1)?;
                    let retain = args[base..].iter().fold(frame.mark, |m, t| m.max(t.scope));
                    env.truncate(retain);
                    args.drain(at..at + 1 + rec.num_indices as usize);
                    args[at..].rotate_right(fields);
                    cur = specialize(arena, head, rule.rhs, &mut levels)?;
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{NoKRule, VmCaches, VmConfig, WellKnown};
    use lbc_isa::{BinderInfo, ConstMetaTable, NameId};

    #[test]
    fn quote_closes_nested_scopes_once_and_refuses_unbound_variables() {
        let mut arena = Arena::new();
        let f = arena.mk_const(ConstId(0), &[]);
        let zero = arena.mk_bvar(0);
        let outer = arena.mk_bvar(1);
        let one = arena.mk_lit_nat(BigNat::from_u64(1));
        let fx = arena.mk_app(f, zero);
        let pair = arena.mk_app(fx, zero);
        let both = arena.mk_app(pair, outer);
        // x := 1, y := f x. Read back (f y y x) under the two bindings.
        let mut env = [
            Binding {
                outer: 0,
                value: Term::closed(one),
            },
            Binding {
                outer: 1,
                value: Term { expr: fx, scope: 1 },
            },
        ];
        let term = Term {
            expr: both,
            scope: 2,
        };
        arena.enter_scratch();
        let mut budget = 100;
        let actual = term
            .quote(&mut arena, &mut env, MAX_QUOTE_DEPTH, &mut budget)
            .unwrap();
        let y = arena.mk_app(f, one);
        let expected = [y, y, one].into_iter().fold(f, |t, x| arena.mk_app(t, x));
        assert_eq!(actual, expected);
        assert_eq!(env[1].value.scope, 0);
        assert_eq!(env[1].value.expr, y);
        assert!(!arena.expr_node(actual).has_loose_bvars());
        let unknown = arena.mk_bvar(2);
        assert!(term.capture(&arena, &env, unknown).is_none());
        assert_eq!(
            Term::closed(zero).quote(&mut arena, &mut env, 8, &mut budget),
            None
        );
        assert_eq!(term.quote(&mut arena, &mut env, 1, &mut budget), None);
        let mut empty = 0;
        assert_eq!(term.quote(&mut arena, &mut env, 8, &mut empty), None);
    }

    #[test]
    fn expensive_stuck_demand_stops_speculation_and_preserves_fuel_charges() {
        let mut arena = Arena::new();
        let name = NameId(0);
        let prop = arena.mk_sort(arena.lvl_zero());
        let var = arena.mk_bvar(0);
        let identity = arena.mk_lam(name, prop, var, BinderInfo::Default);
        let mut body = identity;
        for _ in 0..MIN_FALLBACK_STEPS {
            body = arena.mk_let(name, prop, var, body, false);
        }
        let fun = arena.mk_lam(name, prop, body, BinderInfo::Default);
        let app = arena.mk_app(fun, prop);
        let meta = ConstMetaTable::default();
        let known = WellKnown::default();
        let mut caches = VmCaches::new();
        let start = 50_000;
        let mut vm = Vm::new(
            &[],
            &meta,
            &[],
            &known,
            &mut caches,
            VmConfig { fuel: start },
        );
        // The head is a lambda, so a numeral demand cannot produce a value.
        let mut hook = NoKRule;
        assert_eq!(
            vm.reduce_closed(&mut arena, app, Demand::Numeral, &mut hook),
            None
        );
        assert!(vm.stats.lazy_fallback_steps >= MIN_FALLBACK_STEPS);
        assert_eq!(vm.stats.lazy_steps, vm.stats.lazy_fallback_steps);
        assert_eq!(start - vm.fuel, vm.stats.lazy_steps);
        let remaining = vm.fuel;
        assert_eq!(
            vm.reduce_closed(&mut arena, app, Demand::Numeral, &mut hook),
            None
        );
        assert_eq!(vm.fuel, remaining);
        assert_eq!(vm.whnf(&mut arena, app), Ok(identity));
    }
}
