use alloc::vec::Vec;
use lbc_isa::{Arena, ExprId, ExprKind, GenMap, LevelId, LevelNode};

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
    if lvl_args.is_empty() || !arena.expr_node(expr).has_level_param() {
        return expr;
    }
    match arena.expr_kind(expr) {
        ExprKind::Sort(l) => {
            let nl = inst_level(arena, l, lvl_args);
            return if nl == l { expr } else { arena.mk_sort(nl) };
        }
        ExprKind::Const { id, levels } => {
            return inst_const_levels(arena, expr, id, levels.len(), lvl_args);
        }
        _ => {}
    }
    let mut cache = core::mem::replace(&mut arena.subst_expr_cache, GenMap::placeholder());
    cache.clear();
    let res = inst_expr_rec(arena, expr, lvl_args, &mut cache);
    arena.subst_expr_cache = cache;
    res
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

fn inst_expr_rec(
    arena: &mut Arena,
    expr: ExprId,
    lvl_args: &[LevelId],
    cache: &mut GenMap<ExprId, ExprId>,
) -> ExprId {
    if !arena.expr_node(expr).has_level_param() {
        return expr;
    }
    if let Some(res) = cache.get(expr) {
        return res;
    }
    let res = match arena.expr_kind(expr) {
        ExprKind::BVar(_)
        | ExprKind::FVar(_)
        | ExprKind::LitNatSmall(_)
        | ExprKind::LitNatBig(_)
        | ExprKind::LitStr(_) => expr,
        ExprKind::Sort(l) => {
            let nl = inst_level(arena, l, lvl_args);
            if nl == l { expr } else { arena.mk_sort(nl) }
        }
        ExprKind::Const { id, levels } => {
            let len = levels.len();
            inst_const_levels(arena, expr, id, len, lvl_args)
        }
        ExprKind::App { fn_expr, arg } => {
            let nf = inst_expr_rec(arena, fn_expr, lvl_args, cache);
            let na = inst_expr_rec(arena, arg, lvl_args, cache);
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
            let nt = inst_expr_rec(arena, binder_type, lvl_args, cache);
            let nb = inst_expr_rec(arena, body, lvl_args, cache);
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
            let nt = inst_expr_rec(arena, binder_type, lvl_args, cache);
            let nb = inst_expr_rec(arena, body, lvl_args, cache);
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
            let nt = inst_expr_rec(arena, ty, lvl_args, cache);
            let nv = inst_expr_rec(arena, val, lvl_args, cache);
            let nb = inst_expr_rec(arena, body, lvl_args, cache);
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
            let ns = inst_expr_rec(arena, struct_expr, lvl_args, cache);
            if ns == struct_expr {
                expr
            } else {
                arena.mk_proj(type_id, field_idx, ns)
            }
        }
    };
    cache.insert(expr, res);
    res
}

/// Substitute `bvar(0)` with `subst[0]`, `bvar(1)` with `subst[1]`, ...,
/// shifting remaining loose `bvar(k >= subst.len())` down by `subst.len()`.
pub fn instantiate_bvars(arena: &mut Arena, expr: ExprId, subst: &[ExprId]) -> ExprId {
    if subst.is_empty() || !arena.expr_node(expr).has_loose_bvars() {
        return expr;
    }
    if let ExprKind::BVar(idx) = arena.expr_kind(expr) {
        let rel = idx as usize;
        return if rel < subst.len() {
            subst[rel]
        } else {
            arena.mk_bvar(idx - subst.len() as u32)
        };
    }
    let mut cache = core::mem::replace(&mut arena.subst_pair_cache, GenMap::placeholder());
    cache.clear();
    let res = inst_bvar_rec(arena, expr, subst, 0, &mut cache);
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
    let loose = arena.expr_node(expr).loose_bvars;
    if subst_rev.is_empty() || loose == 0 {
        return expr;
    }
    // Only the most recent binders can occur. A saturated range is a
    // lower bound, so in that case we must preserve the full substitution.
    let subst_rev = if loose == u16::MAX {
        subst_rev
    } else {
        &subst_rev[subst_rev.len().saturating_sub(loose as usize)..]
    };
    let n = subst_rev.len();
    if n <= 16 {
        let mut buf = [ExprId(0); 16];
        for i in 0..n {
            buf[i] = subst_rev[n - 1 - i];
        }
        instantiate_bvars(arena, expr, &buf[..n])
    } else {
        let mut fwd = Vec::with_capacity(n);
        for &e in subst_rev.iter().rev() {
            fwd.push(e);
        }
        instantiate_bvars(arena, expr, &fwd)
    }
}

fn inst_bvar_rec(
    arena: &mut Arena,
    expr: ExprId,
    subst: &[ExprId],
    offset: u32,
    cache: &mut GenMap<(ExprId, u32), ExprId>,
) -> ExprId {
    let node = arena.expr_node(expr);
    if (node.loose_bvars as u32) <= offset {
        return expr;
    }
    if let Some(res) = cache.get((expr, offset)) {
        return res;
    }
    let res = match arena.expr_kind(expr) {
        ExprKind::BVar(idx) => {
            if idx < offset {
                expr
            } else {
                let rel = (idx - offset) as usize;
                if rel < subst.len() {
                    shift_loose_bvars(arena, subst[rel], offset, 0)
                } else {
                    arena.mk_bvar(idx - subst.len() as u32)
                }
            }
        }
        ExprKind::FVar(_)
        | ExprKind::Sort(_)
        | ExprKind::Const { .. }
        | ExprKind::LitNatSmall(_)
        | ExprKind::LitNatBig(_)
        | ExprKind::LitStr(_) => expr,
        ExprKind::App { fn_expr, arg } => {
            let nf = inst_bvar_rec(arena, fn_expr, subst, offset, cache);
            let na = inst_bvar_rec(arena, arg, subst, offset, cache);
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
            let nt = inst_bvar_rec(arena, binder_type, subst, offset, cache);
            let nb = inst_bvar_rec(arena, body, subst, offset + 1, cache);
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
            let nt = inst_bvar_rec(arena, binder_type, subst, offset, cache);
            let nb = inst_bvar_rec(arena, body, subst, offset + 1, cache);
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
            let nt = inst_bvar_rec(arena, ty, subst, offset, cache);
            let nv = inst_bvar_rec(arena, val, subst, offset, cache);
            let nb = inst_bvar_rec(arena, body, subst, offset + 1, cache);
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
            let ns = inst_bvar_rec(arena, struct_expr, subst, offset, cache);
            if ns == struct_expr {
                expr
            } else {
                arena.mk_proj(type_id, field_idx, ns)
            }
        }
    };
    cache.insert((expr, offset), res);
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
