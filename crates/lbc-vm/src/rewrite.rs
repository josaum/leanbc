use crate::subst::{inst_expr_levels, inst_level};
use alloc::vec::Vec;
use lbc_isa::{Arena, ConstId, ExprId, ExprKind, LevelId};

/// Maximum number of pattern variables (`FVar(1..=MAX_REWRITE_HOLES)`) in a certified rewrite rule.
pub const MAX_REWRITE_HOLES: usize = 8;

/// A data-driven semantic rewrite rule `Const(head_const, [Param(0..num_lparams)]) lhs_args* ↦ rhs`.
///
/// Pattern variables are represented as `ExprKind::FVar(1..=hole_types.len())` so they match
/// `TypeChecker::push_local` IDs directly during TCB `is_def_eq` certification.
///
/// **TCB Soundness Contract:** Rules MUST ONLY be inserted into `CertifiedRewriteTable` after
/// passing `lbc_kernel::certify_rewrite` (which verifies `Γ ⊢ lhs ≡_def rhs` via the unmodified
/// CIC `TypeChecker`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RewriteRule {
    pub head_const: ConstId,
    pub num_lparams: u16,
    /// Dependent telescope of types for holes `FVar(1..=hole_types.len())`.
    pub hole_types: Vec<ExprId>,
    /// Pattern arguments matched against the prefix of an application spine.
    pub lhs_args: Vec<ExprId>,
    /// Replacement expression (every `FVar` must be bound by `lhs_args`).
    pub rhs: ExprId,
}

/// Flat dense table of TCB-certified rewrite rules indexed by `ConstId(u32)` for O(1) lookup.
/// Zero `BTreeMap`, zero string hashing, zero heap allocation during matching.
#[derive(Clone, Default, Debug)]
pub struct CertifiedRewriteTable {
    rules: Vec<RewriteRule>,
    /// Dense index: `by_head[cid.0]` stores indices into `rules`.
    by_head: Vec<Vec<u32>>,
}

impl CertifiedRewriteTable {
    pub fn new() -> Self {
        Self::default()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.rules.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.rules.is_empty()
    }

    #[inline]
    pub fn rules(&self) -> &[RewriteRule] {
        &self.rules
    }

    #[inline(always)]
    pub fn has_rules_for(&self, head: ConstId) -> bool {
        self.by_head
            .get(head.0 as usize)
            .is_some_and(|slot| !slot.is_empty())
    }

    /// Inserts an ALREADY-CERTIFIED rule. Only call with rules approved by `lbc_kernel::certify_rewrite`!
    pub fn push_certified_unchecked(&mut self, rule: RewriteRule) {
        let head_idx = rule.head_const.0 as usize;
        if head_idx >= self.by_head.len() {
            self.by_head.resize_with(head_idx + 1, Vec::new);
        }
        let ridx = self.rules.len() as u32;
        self.by_head[head_idx].push(ridx);
        self.rules.push(rule);
    }

    /// Attempts to match a certified rewrite rule against `App*(Const(head, lvls), args)`.
    /// Returns `Some(rewritten_expr)` (interned in current arena mode — typically `ScratchArena`)
    /// on the first matching rule, or `None` if no rule matches.
    pub fn try_rewrite(
        &self,
        arena: &mut Arena,
        head: ConstId,
        lvls: &[LevelId],
        args: &[ExprId],
    ) -> Option<ExprId> {
        let slot = self.by_head.get(head.0 as usize)?;
        if slot.is_empty() {
            return None;
        }
        for &ridx in slot {
            let rule = &self.rules[ridx as usize];
            if lvls.len() != rule.num_lparams as usize || args.len() < rule.lhs_args.len() {
                continue;
            }
            let num_holes = rule.hole_types.len();
            if num_holes > MAX_REWRITE_HOLES {
                continue;
            }
            let mut bindings = [None; MAX_REWRITE_HOLES];
            let mut ok = true;
            for (&pat, &arg) in rule.lhs_args.iter().zip(args.iter()) {
                if !match_pattern(arena, pat, arg, lvls, num_holes, 0, &mut bindings) {
                    ok = false;
                    break;
                }
            }
            if !ok {
                continue;
            }
            let rhs_lvl = if lvls.is_empty() {
                rule.rhs
            } else {
                inst_expr_levels(arena, rule.rhs, lvls)
            };
            let Some(mut out) = subst_holes(arena, rhs_lvl, num_holes, &bindings) else {
                continue;
            };
            for &extra in &args[rule.lhs_args.len()..] {
                out = arena.mk_app(out, extra);
            }
            return Some(out);
        }
        None
    }
}

#[inline]
fn level_matches(arena: &mut Arena, pat: LevelId, target: LevelId, lvls: &[LevelId]) -> bool {
    if lvls.is_empty() {
        pat == target
    } else {
        inst_level(arena, pat, lvls) == target
    }
}

/// Structural pattern matcher over `ExprId` DAGs with stack-allocated hole bindings.
/// Prevents binder variable capture by refusing to bind open terms under binders.
fn match_pattern(
    arena: &mut Arena,
    pat: ExprId,
    target: ExprId,
    lvls: &[LevelId],
    num_holes: usize,
    binder_depth: u32,
    bindings: &mut [Option<ExprId>; MAX_REWRITE_HOLES],
) -> bool {
    // Fast-path: identical closed ground sub-DAG (no holes, no level params).
    let pnode = arena.expr_node(pat);
    if pat == target && !pnode.has_fvar() && !pnode.has_level_param() {
        return true;
    }

    match arena.expr_kind(pat) {
        ExprKind::FVar(fid) => {
            if fid == 0 || (fid as usize) > num_holes {
                return matches!(arena.expr_kind(target), ExprKind::FVar(tid) if tid == fid);
            }
            // Prevent variable capture when matching inside Lam/Pi/Let binders.
            if binder_depth > 0 && arena.expr_node(target).has_loose_bvars() {
                return false;
            }
            let slot = (fid - 1) as usize;
            match bindings[slot] {
                None => {
                    bindings[slot] = Some(target);
                    true
                }
                Some(prev) => prev == target,
            }
        }
        ExprKind::BVar(i) => matches!(arena.expr_kind(target), ExprKind::BVar(j) if i == j),
        ExprKind::Sort(pl) => match arena.expr_kind(target) {
            ExprKind::Sort(tl) => level_matches(arena, pl, tl, lvls),
            _ => false,
        },
        ExprKind::Const { id: pid, levels: pls } => {
            let pls_len = pls.len();
            let (tid, tls_len) = match arena.expr_kind(target) {
                ExprKind::Const { id, levels } => (id, levels.len()),
                _ => return false,
            };
            if pid != tid || pls_len != tls_len {
                return false;
            }
            if pls_len == 0 {
                return true;
            }
            if lvls.is_empty() {
                let (p_eq, t_eq) = match (arena.expr_kind(pat), arena.expr_kind(target)) {
                    (ExprKind::Const { levels: a, .. }, ExprKind::Const { levels: b, .. }) => {
                        (a == b, true)
                    }
                    _ => (false, false),
                };
                return t_eq && p_eq;
            }
            let p_copy: Vec<LevelId> = match arena.expr_kind(pat) {
                ExprKind::Const { levels, .. } => levels.to_vec(),
                _ => return false,
            };
            let t_copy: Vec<LevelId> = match arena.expr_kind(target) {
                ExprKind::Const { levels, .. } => levels.to_vec(),
                _ => return false,
            };
            p_copy
                .iter()
                .zip(t_copy.iter())
                .all(|(&pl, &tl)| level_matches(arena, pl, tl, lvls))
        }
        ExprKind::App { fn_expr: pf, arg: pa } => match arena.expr_kind(target) {
            ExprKind::App { fn_expr: tf, arg: ta } => {
                match_pattern(arena, pf, tf, lvls, num_holes, binder_depth, bindings)
                    && match_pattern(arena, pa, ta, lvls, num_holes, binder_depth, bindings)
            }
            _ => false,
        },
        ExprKind::Lam {
            binder_type: pty,
            body: pbody,
            ..
        } => match arena.expr_kind(target) {
            ExprKind::Lam {
                binder_type: tty,
                body: tbody,
                ..
            } => {
                match_pattern(arena, pty, tty, lvls, num_holes, binder_depth, bindings)
                    && match_pattern(
                        arena,
                        pbody,
                        tbody,
                        lvls,
                        num_holes,
                        binder_depth + 1,
                        bindings,
                    )
            }
            _ => false,
        },
        ExprKind::Pi {
            binder_type: pty,
            body: pbody,
            ..
        } => match arena.expr_kind(target) {
            ExprKind::Pi {
                binder_type: tty,
                body: tbody,
                ..
            } => {
                match_pattern(arena, pty, tty, lvls, num_holes, binder_depth, bindings)
                    && match_pattern(
                        arena,
                        pbody,
                        tbody,
                        lvls,
                        num_holes,
                        binder_depth + 1,
                        bindings,
                    )
            }
            _ => false,
        },
        ExprKind::Let {
            ty: pty,
            val: pval,
            body: pbody,
            ..
        } => match arena.expr_kind(target) {
            ExprKind::Let {
                ty: tty,
                val: tval,
                body: tbody,
                ..
            } => {
                match_pattern(arena, pty, tty, lvls, num_holes, binder_depth, bindings)
                    && match_pattern(arena, pval, tval, lvls, num_holes, binder_depth, bindings)
                    && match_pattern(
                        arena,
                        pbody,
                        tbody,
                        lvls,
                        num_holes,
                        binder_depth + 1,
                        bindings,
                    )
            }
            _ => false,
        },
        ExprKind::Proj {
            type_id: pc,
            field_idx: pi,
            struct_expr: ps,
        } => match arena.expr_kind(target) {
            ExprKind::Proj {
                type_id: tc,
                field_idx: ti,
                struct_expr: ts,
            } => {
                pc == tc
                    && pi == ti
                    && match_pattern(arena, ps, ts, lvls, num_holes, binder_depth, bindings)
            }
            _ => false,
        },
        ExprKind::LitNatSmall(a) => {
            matches!(arena.expr_kind(target), ExprKind::LitNatSmall(b) if a == b)
        }
        ExprKind::LitNatBig(a) => match arena.expr_kind(target) {
            ExprKind::LitNatBig(b) => a == b || arena.get_bignat(a) == arena.get_bignat(b),
            _ => false,
        },
        ExprKind::LitStr(a) => match arena.expr_kind(target) {
            ExprKind::LitStr(b) => a == b || arena.get_str(a) == arena.get_str(b),
            _ => false,
        },
    }
}

/// Replaces pattern variables `FVar(1..=num_holes)` in `expr` with matched `bindings`.
/// Returns `None` if an unbound hole `FVar` is encountered.
fn subst_holes(
    arena: &mut Arena,
    expr: ExprId,
    num_holes: usize,
    bindings: &[Option<ExprId>; MAX_REWRITE_HOLES],
) -> Option<ExprId> {
    if !arena.expr_node(expr).has_fvar() {
        return Some(expr);
    }
    match arena.expr_kind(expr) {
        ExprKind::FVar(fid) => {
            if fid >= 1 && (fid as usize) <= num_holes {
                bindings[(fid - 1) as usize]
            } else {
                Some(expr)
            }
        }
        ExprKind::App { fn_expr, arg } => {
            let nf = subst_holes(arena, fn_expr, num_holes, bindings)?;
            let na = subst_holes(arena, arg, num_holes, bindings)?;
            Some(if nf == fn_expr && na == arg {
                expr
            } else {
                arena.mk_app(nf, na)
            })
        }
        ExprKind::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let nt = subst_holes(arena, binder_type, num_holes, bindings)?;
            let nb = subst_holes(arena, body, num_holes, bindings)?;
            Some(if nt == binder_type && nb == body {
                expr
            } else {
                arena.mk_lam(binder_name, nt, nb, binder_info)
            })
        }
        ExprKind::Pi {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let nt = subst_holes(arena, binder_type, num_holes, bindings)?;
            let nb = subst_holes(arena, body, num_holes, bindings)?;
            Some(if nt == binder_type && nb == body {
                expr
            } else {
                arena.mk_pi(binder_name, nt, nb, binder_info)
            })
        }
        ExprKind::Let {
            decl_name,
            ty,
            val,
            body,
            nondep,
        } => {
            let nt = subst_holes(arena, ty, num_holes, bindings)?;
            let nv = subst_holes(arena, val, num_holes, bindings)?;
            let nb = subst_holes(arena, body, num_holes, bindings)?;
            Some(if nt == ty && nv == val && nb == body {
                expr
            } else {
                arena.mk_let(decl_name, nt, nv, nb, nondep)
            })
        }
        ExprKind::Proj {
            type_id,
            field_idx,
            struct_expr,
        } => {
            let ns = subst_holes(arena, struct_expr, num_holes, bindings)?;
            Some(if ns == struct_expr {
                expr
            } else {
                arena.mk_proj(type_id, field_idx, ns)
            })
        }
        _ => Some(expr),
    }
}

/// Collects the bitmask of pattern holes (`bit (fid - 1)`) referenced in `expr`,
/// returning `Err(())` if any out-of-range `FVar` is present.
#[allow(clippy::result_unit_err)]
pub fn collect_fvar_hole_mask(arena: &Arena, expr: ExprId, num_holes: usize) -> Result<u32, ()> {
    if !arena.expr_node(expr).has_fvar() {
        return Ok(0);
    }
    let mut mask = 0u32;
    let mut stack = Vec::new();
    stack.push(expr);
    while let Some(e) = stack.pop() {
        if !arena.expr_node(e).has_fvar() {
            continue;
        }
        match arena.expr_kind(e) {
            ExprKind::FVar(fid) => {
                if fid == 0 || (fid as usize) > num_holes || (fid as usize) > MAX_REWRITE_HOLES {
                    return Err(());
                }
                mask |= 1u32 << (fid - 1);
            }
            ExprKind::App { fn_expr, arg } => {
                stack.push(fn_expr);
                stack.push(arg);
            }
            ExprKind::Lam { binder_type, body, .. } | ExprKind::Pi { binder_type, body, .. } => {
                stack.push(binder_type);
                stack.push(body);
            }
            ExprKind::Let { ty, val, body, .. } => {
                stack.push(ty);
                stack.push(val);
                stack.push(body);
            }
            ExprKind::Proj { struct_expr, .. } => stack.push(struct_expr),
            _ => {}
        }
    }
    Ok(mask)
}
