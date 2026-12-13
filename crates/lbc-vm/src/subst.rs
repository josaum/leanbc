use alloc::vec::Vec;
use lbc_isa::{Arena, ExprId, ExprKind, ExprTag, GenMap, LevelId, LevelNode};

/// Instantiate positional universe parameters (`LevelNode::Param(i)`) with `lvl_args[i]`.
pub fn inst_level(arena: &mut Arena, lvl: LevelId, lvl_args: &[LevelId]) -> LevelId {
    if lvl_args.is_empty() || !arena.level_has_param(lvl) {
        return lvl;
    }
    match arena.levels[lvl.0 as usize] {
        LevelNode::Zero => lvl,
        LevelNode::Param(idx) => lvl_args.get(idx as usize).copied().unwrap_or(lvl),
        LevelNode::ParamName(_) => lvl,
        LevelNode::Succ(u) => {
            let nu = inst_level(arena, u, lvl_args);
            if nu == u { lvl } else { arena.lvl_succ(nu) }
        }
        LevelNode::Max(u, v) => {
            let nu = inst_level(arena, u, lvl_args);
            let nv = inst_level(arena, v, lvl_args);
            if nu == u && nv == v {
                lvl
            } else {
                arena.lvl_max(nu, nv)
            }
        }
        LevelNode::IMax(u, v) => {
            let nu = inst_level(arena, u, lvl_args);
            let nv = inst_level(arena, v, lvl_args);
            if nu == u && nv == v {
                lvl
            } else {
                arena.lvl_imax(nu, nv)
            }
        }
    }
}

/// Instantiate universe level parameters across an expression DAG (zero-allocation reusable `GenMap`).
pub fn inst_expr_levels(arena: &mut Arena, expr: ExprId, lvl_args: &[LevelId]) -> ExprId {
    if lvl_args.is_empty() {
        return expr;
    }
    instantiate(arena, expr, &[], lvl_args)
}

#[inline]
fn inst_const_levels(
    arena: &mut Arena,
    expr: ExprId,
    id: lbc_isa::ConstId,
    len: usize,
    lvl_args: &[LevelId],
) -> ExprId {
    if len <= 8 {
        let mut src = [LevelId(0); 8];
        if let ExprKind::Const { levels, .. } = arena.expr_kind(expr) {
            src[..len].copy_from_slice(levels);
        }
        let mut dst = [LevelId(0); 8];
        let mut changed = false;
        for i in 0..len {
            let nl = inst_level(arena, src[i], lvl_args);
            if nl != src[i] {
                changed = true;
            }
            dst[i] = nl;
        }
        if changed {
            arena.mk_const(id, &dst[..len])
        } else {
            expr
        }
    } else {
        let lvls_copy: Vec<LevelId> = match arena.expr_kind(expr) {
            ExprKind::Const { levels, .. } => levels.to_vec(),
            _ => Vec::new(),
        };
        let mut changed = false;
        let mut new_lvls = Vec::with_capacity(lvls_copy.len());
        for l in lvls_copy {
            let nl = inst_level(arena, l, lvl_args);
            if nl != l {
                changed = true;
            }
            new_lvls.push(nl);
        }
        if changed {
            arena.mk_const(id, &new_lvls)
        } else {
            expr
        }
    }
}

/// Substitute `bvar(0)` with `subst[0]`, `bvar(1)` with `subst[1]`, ...,
/// shifting remaining loose `bvar(k >= subst.len())` down by `subst.len()`.
pub fn instantiate_bvars(arena: &mut Arena, expr: ExprId, subst: &[ExprId]) -> ExprId {
    if subst.is_empty() {
        return expr;
    }
    instantiate(arena, expr, subst, &[])
}

// Simultaneously instantiate universes in the source and open its binders.
// Substitution terms belong to the caller, so never apply the callee's
// universe parameters to them.
fn instantiate(arena: &mut Arena, expr: ExprId, subst: &[ExprId], levels: &[LevelId]) -> ExprId {
    let node = arena.expr_node(expr);
    let levels = if node.has_level_param() { levels } else { &[] };
    let subst = if node.has_loose_bvars() { subst } else { &[] };
    if subst.is_empty() && levels.is_empty() {
        return expr;
    }
    if matches!(node.tag, ExprTag::BVar | ExprTag::Sort | ExprTag::Const) {
        return inst_atom(arena, expr, subst, levels, 0);
    }
    let mut cache = core::mem::replace(&mut arena.subst_pair_cache, GenMap::placeholder());
    cache.clear();
    let res = instantiate_rec(arena, expr, subst, levels, 0, &mut cache);
    arena.subst_pair_cache = cache;
    res
}

#[inline]
pub fn instantiate_one(arena: &mut Arena, expr: ExprId, arg: ExprId) -> ExprId {
    if !arena.expr_node(expr).has_loose_bvars() {
        return expr;
    }
    instantiate_bvars(arena, expr, &[arg])
}

/// Reverse-order substitution: `subst_rev[last]` maps to `bvar(0)` and `subst_rev[0]` maps to `bvar(n-1)`.
pub fn instantiate_bvars_rev(arena: &mut Arena, expr: ExprId, subst_rev: &[ExprId]) -> ExprId {
    instantiate_env(arena, expr, subst_rev, &[], |_, &arg| arg)
}

/// Environments are outermost first. Read back just the suffix that can
/// occur in the expression, before borrowing the arena's substitution cache.
pub(crate) fn instantiate_env<T>(
    arena: &mut Arena,
    expr: ExprId,
    env: &[T],
    levels: &[LevelId],
    quote: impl Fn(&mut Arena, &T) -> ExprId,
) -> ExprId {
    let loose = arena.expr_node(expr).loose_bvars;
    // A saturated range is only a lower bound.
    let n = if loose == u16::MAX {
        env.len()
    } else {
        env.len().min(loose as usize)
    };
    if n == 0 {
        return inst_expr_levels(arena, expr, levels);
    }
    let mut small = [ExprId(0); 16];
    let mut large;
    let args = if n <= small.len() {
        &mut small[..n]
    } else {
        large = alloc::vec![ExprId(0); n];
        &mut large[..]
    };
    for (out, val) in args.iter_mut().zip(env.iter().rev()) {
        *out = quote(arena, val);
    }
    instantiate(arena, expr, args, levels)
}

#[inline]
fn inst_atom(
    arena: &mut Arena,
    expr: ExprId,
    subst: &[ExprId],
    levels: &[LevelId],
    offset: u32,
) -> ExprId {
    match arena.expr_kind(expr) {
        ExprKind::BVar(idx) if idx >= offset && !subst.is_empty() => {
            let rel = (idx - offset) as usize;
            if rel < subst.len() {
                shift_loose_bvars(arena, subst[rel], offset, 0)
            } else {
                arena.mk_bvar(idx - subst.len() as u32)
            }
        }
        ExprKind::Sort(l) => {
            let nl = inst_level(arena, l, levels);
            if nl == l { expr } else { arena.mk_sort(nl) }
        }
        ExprKind::Const { id, levels: args } => {
            inst_const_levels(arena, expr, id, args.len(), levels)
        }
        _ => expr,
    }
}

fn instantiate_rec(
    arena: &mut Arena,
    expr: ExprId,
    subst: &[ExprId],
    levels: &[LevelId],
    offset: u32,
    cache: &mut GenMap<(ExprId, u32), ExprId>,
) -> ExprId {
    let node = arena.expr_node(expr);
    let binds = !subst.is_empty() && (node.loose_bvars as u32) > offset;
    if !binds && (levels.is_empty() || !node.has_level_param()) {
        return expr;
    }
    if node.tag == ExprTag::BVar && offset == 0 {
        return inst_atom(arena, expr, subst, levels, offset);
    }
    // A levels-only substitution is independent of binder depth.
    let key = (expr, if subst.is_empty() { 0 } else { offset });
    if let Some(res) = cache.get(key) {
        return res;
    }
    let res = match arena.expr_kind(expr) {
        ExprKind::BVar(_) | ExprKind::Sort(_) | ExprKind::Const { .. } => {
            inst_atom(arena, expr, subst, levels, offset)
        }
        ExprKind::FVar(_)
        | ExprKind::LitNatSmall(_)
        | ExprKind::LitNatBig(_)
        | ExprKind::LitStr(_) => expr,
        ExprKind::App { fn_expr, arg } => {
            let nf = instantiate_rec(arena, fn_expr, subst, levels, offset, cache);
            let na = instantiate_rec(arena, arg, subst, levels, offset, cache);
            if nf == fn_expr && na == arg {
                expr
            } else {
                arena.mk_app(nf, na)
            }
        }
        ExprKind::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let nt = instantiate_rec(arena, binder_type, subst, levels, offset, cache);
            let nb = instantiate_rec(arena, body, subst, levels, offset + 1, cache);
            if nt == binder_type && nb == body {
                expr
            } else {
                arena.mk_lam(binder_name, nt, nb, binder_info)
            }
        }
        ExprKind::Pi {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let nt = instantiate_rec(arena, binder_type, subst, levels, offset, cache);
            let nb = instantiate_rec(arena, body, subst, levels, offset + 1, cache);
            if nt == binder_type && nb == body {
                expr
            } else {
                arena.mk_pi(binder_name, nt, nb, binder_info)
            }
        }
        ExprKind::Let {
            decl_name,
            ty,
            val,
            body,
            nondep,
        } => {
            let nt = instantiate_rec(arena, ty, subst, levels, offset, cache);
            let nv = instantiate_rec(arena, val, subst, levels, offset, cache);
            let nb = instantiate_rec(arena, body, subst, levels, offset + 1, cache);
            if nt == ty && nv == val && nb == body {
                expr
            } else {
                arena.mk_let(decl_name, nt, nv, nb, nondep)
            }
        }
        ExprKind::Proj {
            type_id,
            field_idx,
            struct_expr,
        } => {
            let ns = instantiate_rec(arena, struct_expr, subst, levels, offset, cache);
            if ns == struct_expr {
                expr
            } else {
                arena.mk_proj(type_id, field_idx, ns)
            }
        }
    };
    cache.insert(key, res);
    res
}

fn shift_loose_bvars(arena: &mut Arena, expr: ExprId, delta: u32, cutoff: u32) -> ExprId {
    if delta == 0 || (arena.expr_node(expr).loose_bvars as u32) <= cutoff {
        return expr;
    }
    match arena.expr_kind(expr) {
        ExprKind::BVar(idx) => {
            if idx >= cutoff {
                arena.mk_bvar(idx + delta)
            } else {
                expr
            }
        }
        ExprKind::App { fn_expr, arg } => {
            let nf = shift_loose_bvars(arena, fn_expr, delta, cutoff);
            let na = shift_loose_bvars(arena, arg, delta, cutoff);
            arena.mk_app(nf, na)
        }
        ExprKind::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let nt = shift_loose_bvars(arena, binder_type, delta, cutoff);
            let nb = shift_loose_bvars(arena, body, delta, cutoff + 1);
            arena.mk_lam(binder_name, nt, nb, binder_info)
        }
        ExprKind::Pi {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let nt = shift_loose_bvars(arena, binder_type, delta, cutoff);
            let nb = shift_loose_bvars(arena, body, delta, cutoff + 1);
            arena.mk_pi(binder_name, nt, nb, binder_info)
        }
        ExprKind::Let {
            decl_name,
            ty,
            val,
            body,
            nondep,
        } => {
            let nt = shift_loose_bvars(arena, ty, delta, cutoff);
            let nv = shift_loose_bvars(arena, val, delta, cutoff);
            let nb = shift_loose_bvars(arena, body, delta, cutoff + 1);
            arena.mk_let(decl_name, nt, nv, nb, nondep)
        }
        ExprKind::Proj {
            type_id,
            field_idx,
            struct_expr,
        } => {
            let ns = shift_loose_bvars(arena, struct_expr, delta, cutoff);
            arena.mk_proj(type_id, field_idx, ns)
        }
        _ => expr,
    }
}

/// Abstract a sequence of `FVar` IDs `[f0, f1, ..., f_{n-1}]` into De Bruijn indices
/// where `f_{n-1} -> bvar(0)` and `f0 -> bvar(n-1)`.
pub fn abstract_fvars(arena: &mut Arena, expr: ExprId, fvars: &[u32]) -> ExprId {
    if fvars.is_empty() || !arena.expr_node(expr).has_fvar() {
        return expr;
    }
    let mut cache = core::mem::replace(&mut arena.subst_pair_cache, GenMap::placeholder());
    cache.clear();
    let res = abstract_rec(arena, expr, fvars, 0, &mut cache);
    arena.subst_pair_cache = cache;
    res
}

fn abstract_rec(
    arena: &mut Arena,
    expr: ExprId,
    fvars: &[u32],
    offset: u32,
    cache: &mut GenMap<(ExprId, u32), ExprId>,
) -> ExprId {
    if !arena.expr_node(expr).has_fvar() {
        return expr;
    }
    if let Some(res) = cache.get((expr, offset)) {
        return res;
    }
    let res = match arena.expr_kind(expr) {
        ExprKind::FVar(id) => {
            if let Some(pos) = fvars.iter().rposition(|&f| f == id) {
                let db = (fvars.len() - 1 - pos) as u32 + offset;
                arena.mk_bvar(db)
            } else {
                expr
            }
        }
        ExprKind::App { fn_expr, arg } => {
            let nf = abstract_rec(arena, fn_expr, fvars, offset, cache);
            let na = abstract_rec(arena, arg, fvars, offset, cache);
            if nf == fn_expr && na == arg {
                expr
            } else {
                arena.mk_app(nf, na)
            }
        }
        ExprKind::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let nt = abstract_rec(arena, binder_type, fvars, offset, cache);
            let nb = abstract_rec(arena, body, fvars, offset + 1, cache);
            if nt == binder_type && nb == body {
                expr
            } else {
                arena.mk_lam(binder_name, nt, nb, binder_info)
            }
        }
        ExprKind::Pi {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let nt = abstract_rec(arena, binder_type, fvars, offset, cache);
            let nb = abstract_rec(arena, body, fvars, offset + 1, cache);
            if nt == binder_type && nb == body {
                expr
            } else {
                arena.mk_pi(binder_name, nt, nb, binder_info)
            }
        }
        ExprKind::Let {
            decl_name,
            ty,
            val,
            body,
            nondep,
        } => {
            let nt = abstract_rec(arena, ty, fvars, offset, cache);
            let nv = abstract_rec(arena, val, fvars, offset, cache);
            let nb = abstract_rec(arena, body, fvars, offset + 1, cache);
            if nt == ty && nv == val && nb == body {
                expr
            } else {
                arena.mk_let(decl_name, nt, nv, nb, nondep)
            }
        }
        ExprKind::Proj {
            type_id,
            field_idx,
            struct_expr,
        } => {
            let ns = abstract_rec(arena, struct_expr, fvars, offset, cache);
            if ns == struct_expr {
                expr
            } else {
                arena.mk_proj(type_id, field_idx, ns)
            }
        }
        _ => expr,
    };
    cache.insert((expr, offset), res);
    res
}

/// Replace all occurrences of `FVar(target)` with `replacement` (closed expr).
pub fn replace_fvar(arena: &mut Arena, expr: ExprId, target: u32, replacement: ExprId) -> ExprId {
    if !arena.expr_node(expr).has_fvar() {
        return expr;
    }
    if let ExprKind::FVar(id) = arena.expr_kind(expr) {
        return if id == target { replacement } else { expr };
    }
    let mut cache = core::mem::replace(&mut arena.subst_expr_cache, GenMap::placeholder());
    cache.clear();
    let res = replace_fvar_rec(arena, expr, target, replacement, &mut cache);
    arena.subst_expr_cache = cache;
    res
}

fn replace_fvar_rec(
    arena: &mut Arena,
    expr: ExprId,
    target: u32,
    replacement: ExprId,
    cache: &mut GenMap<ExprId, ExprId>,
) -> ExprId {
    if !arena.expr_node(expr).has_fvar() {
        return expr;
    }
    if let Some(res) = cache.get(expr) {
        return res;
    }
    let res = match arena.expr_kind(expr) {
        ExprKind::FVar(id) if id == target => replacement,
        ExprKind::App { fn_expr, arg } => {
            let nf = replace_fvar_rec(arena, fn_expr, target, replacement, cache);
            let na = replace_fvar_rec(arena, arg, target, replacement, cache);
            if nf == fn_expr && na == arg {
                expr
            } else {
                arena.mk_app(nf, na)
            }
        }
        ExprKind::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let nt = replace_fvar_rec(arena, binder_type, target, replacement, cache);
            let nb = replace_fvar_rec(arena, body, target, replacement, cache);
            if nt == binder_type && nb == body {
                expr
            } else {
                arena.mk_lam(binder_name, nt, nb, binder_info)
            }
        }
        ExprKind::Pi {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let nt = replace_fvar_rec(arena, binder_type, target, replacement, cache);
            let nb = replace_fvar_rec(arena, body, target, replacement, cache);
            if nt == binder_type && nb == body {
                expr
            } else {
                arena.mk_pi(binder_name, nt, nb, binder_info)
            }
        }
        ExprKind::Let {
            decl_name,
            ty,
            val,
            body,
            nondep,
        } => {
            let nt = replace_fvar_rec(arena, ty, target, replacement, cache);
            let nv = replace_fvar_rec(arena, val, target, replacement, cache);
            let nb = replace_fvar_rec(arena, body, target, replacement, cache);
            if nt == ty && nv == val && nb == body {
                expr
            } else {
                arena.mk_let(decl_name, nt, nv, nb, nondep)
            }
        }
        ExprKind::Proj {
            type_id,
            field_idx,
            struct_expr,
        } => {
            let ns = replace_fvar_rec(arena, struct_expr, target, replacement, cache);
            if ns == struct_expr {
                expr
            } else {
                arena.mk_proj(type_id, field_idx, ns)
            }
        }
        _ => expr,
    };
    cache.insert(expr, res);
    res
}

#[cfg(test)]
mod tests {
    use super::*;
    use lbc_isa::{BinderInfo, ConstId};

    #[test]
    fn simultaneous_substitution_respects_scope_and_caller_universes() {
        let mut a = Arena::new();
        let u = a.lvl_param(0);
        let one = a.lvl_succ(a.lvl_zero());
        let sort_u = a.mk_sort(u);
        let sort_one = a.mk_sort(one);
        let f = a.mk_const(ConstId(1), &[u]);
        let instantiated_f = a.mk_const(ConstId(1), &[one]);
        let g = a.mk_const(ConstId(2), &[u]);
        let x = a.mk_name_path("x");
        let b0 = a.mk_bvar(0);
        let b1 = a.mk_bvar(1);
        let b2 = a.mk_bvar(2);
        let arg = a.mk_app(g, b0);
        let lifted = a.mk_app(g, b1);

        // The same node appears outside and inside the binder. Only the
        // outer occurrence of #0 is replaced. #2 becomes #1 in the body.
        let shared = a.mk_app(f, b0);
        let body = a.mk_app(shared, b1);
        let body = a.mk_app(body, b2);
        let lam = a.mk_lam(x, sort_u, body, BinderInfo::Default);
        let source = a.mk_app(shared, lam);
        let outer = a.mk_app(instantiated_f, arg);
        let inner = a.mk_app(instantiated_f, b0);
        let inner = a.mk_app(inner, lifted);
        let inner = a.mk_app(inner, b1);
        let lambda = a.mk_lam(x, sort_one, inner, BinderInfo::Default);
        let expected = a.mk_app(outer, lambda);
        assert_eq!(instantiate(&mut a, source, &[arg], &[one]), expected);
        let leveled = inst_expr_levels(&mut a, source, &[one]);
        assert_eq!(instantiate_one(&mut a, leveled, arg), expected);
    }

    #[test]
    fn environment_readback_skips_unreachable_entries_and_handles_saturation() {
        let mut a = Arena::new();
        let x = a.mk_fvar(1);
        let y = a.mk_fvar(2);
        let b0 = a.mk_bvar(0);
        let b1 = a.mk_bvar(1);
        let node = a.mk_app(b0, b1);
        let expected = a.mk_app(y, x);
        let opened = instantiate_env(&mut a, node, &[None, Some(x), Some(y)], &[], |_, v| {
            v.expect("unreachable environment entry was quoted")
        });
        assert_eq!(opened, expected);
        for depth in [16, 17, u16::MAX as usize + 1] {
            let mut env = alloc::vec![y; depth];
            env[0] = x;
            let outermost = a.mk_bvar(depth as u32 - 1);
            assert_eq!(instantiate_bvars_rev(&mut a, outermost, &env), x);
        }
    }
}
