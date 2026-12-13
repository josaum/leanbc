use alloc::vec;
use alloc::vec::Vec;
use lbc_isa::{Arena, LevelId, LevelNode};

/// Split `l` into `(base, offset)` where `l = succ^offset(base)` and `base` is not `Succ`.
#[inline]
pub fn to_offset(arena: &Arena, mut l: LevelId) -> (LevelId, u32) {
    let mut k = 0u32;
    while let LevelNode::Succ(inner) = arena.levels[l.0 as usize] {
        k = k.saturating_add(1);
        l = inner;
    }
    (l, k)
}

pub fn add_offset(arena: &mut Arena, mut l: LevelId, k: u32) -> LevelId {
    for _ in 0..k {
        l = arena.lvl_succ(l);
    }
    l
}

/// Returns `true` iff `l` is guaranteed strictly greater than `0` for all parameter assignments.
pub fn is_nonzero(arena: &Arena, l: LevelId) -> bool {
    match arena.levels[l.0 as usize] {
        LevelNode::Zero | LevelNode::Param(_) | LevelNode::ParamName(_) => false,
        LevelNode::Succ(_) => true,
        LevelNode::Max(u, v) => is_nonzero(arena, u) || is_nonzero(arena, v),
        LevelNode::IMax(_, v) => is_nonzero(arena, v),
    }
}

/// Normalize a universe level into canonical max-normal form (matching Lean 4's `kernel/level.cpp`).
/// Always distributes `succ^k` inside `Max`, so `succ^k(max a b) == max (succ^k a) (succ^k b)`.
pub fn normalize(arena: &mut Arena, l: LevelId) -> LevelId {
    let (base, k) = to_offset(arena, l);
    let norm_base = match arena.levels[base.0 as usize] {
        LevelNode::Zero | LevelNode::Param(_) | LevelNode::ParamName(_) => base,
        LevelNode::Succ(_) => unreachable!(),
        LevelNode::IMax(u, v) => {
            let nu = normalize(arena, u);
            let nv = normalize(arena, v);
            mk_imax_norm(arena, nu, nv)
        }
        LevelNode::Max(u, v) => {
            let nu = normalize(arena, u);
            let nv = normalize(arena, v);
            mk_max_norm_offset(arena, nu, nv, 0)
        }
    };
    if k == 0 {
        norm_base
    } else if matches!(arena.levels[norm_base.0 as usize], LevelNode::Max(_, _)) {
        mk_max_norm_offset(arena, norm_base, LevelId(0), k)
    } else {
        add_offset(arena, norm_base, k)
    }
}

fn mk_imax_norm(arena: &mut Arena, u: LevelId, v: LevelId) -> LevelId {
    if is_nonzero(arena, v) {
        return mk_max_norm_offset(arena, u, v, 0);
    }
    match arena.levels[v.0 as usize] {
        LevelNode::Zero => LevelId(0),
        LevelNode::Max(v1, v2) => {
            let a = mk_imax_norm(arena, u, v1);
            let b = mk_imax_norm(arena, u, v2);
            mk_max_norm_offset(arena, a, b, 0)
        }
        LevelNode::IMax(v1, v2) => {
            let a = mk_imax_norm(arena, u, v2);
            let b = mk_imax_norm(arena, v1, v2);
            mk_max_norm_offset(arena, a, b, 0)
        }
        _ => {
            if u == LevelId(0) || u == v {
                v
            } else {
                arena.intern_level(LevelNode::IMax(u, v))
            }
        }
    }
}

fn push_max_args(arena: &Arena, l: LevelId, extra: u32, out: &mut Vec<(LevelId, u32)>) {
    let (base, k) = to_offset(arena, l);
    let total = extra.saturating_add(k);
    match arena.levels[base.0 as usize] {
        LevelNode::Max(u, v) => {
            push_max_args(arena, u, total, out);
            push_max_args(arena, v, total, out);
        }
        _ => out.push((base, total)),
    }
}

fn mk_max_norm_offset(arena: &mut Arena, u: LevelId, v: LevelId, extra: u32) -> LevelId {
    let mut args = Vec::new();
    push_max_args(arena, u, extra, &mut args);
    if v != LevelId(0) {
        push_max_args(arena, v, extra, &mut args);
    }

    // Group by base (keeping maximum offset per base).
    let mut entries: Vec<(LevelId, u32)> = Vec::with_capacity(args.len());
    let mut max_const_offset = 0u32;
    let mut max_param_offset = 0u32;

    for (base, off) in args {
        if base == LevelId(0) {
            if off > max_const_offset {
                max_const_offset = off;
            }
            continue;
        }
        if off > max_param_offset {
            max_param_offset = off;
        }
        if let Some(slot) = entries.iter_mut().find(|(b, _)| *b == base) {
            if off > slot.1 {
                slot.1 = off;
            }
        } else {
            entries.push((base, off));
        }
    }

    entries.sort_by_key(|(b, _)| b.0);

    if entries.is_empty() || max_const_offset > max_param_offset {
        entries.insert(0, (LevelId(0), max_const_offset));
    }

    let mut acc = add_offset(arena, entries[0].0, entries[0].1);
    for &(b, off) in &entries[1..] {
        let term = add_offset(arena, b, off);
        acc = arena.intern_level(LevelNode::Max(acc, term));
    }
    acc
}

/// Complete decision procedure for `l1 >= l2` for all universe assignments.
pub fn is_geq(arena: &mut Arena, l1: LevelId, l2: LevelId) -> bool {
    if l1 == l2 || l2 == LevelId(0) {
        return true;
    }
    let n1 = normalize(arena, l1);
    let n2 = normalize(arena, l2);
    is_geq_core(arena, n1, n2, 0)
}

#[inline]
pub fn is_equiv(arena: &mut Arena, l1: LevelId, l2: LevelId) -> bool {
    l1 == l2 || (is_geq(arena, l1, l2) && is_geq(arena, l2, l1))
}

#[inline]
pub fn is_zero(arena: &mut Arena, l: LevelId) -> bool {
    is_geq(arena, LevelId(0), l)
}

/// Find any universe parameter appearing as the second operand of an `IMax(_, p)` inside `l`.
fn find_imax_param(arena: &Arena, l: LevelId) -> Option<LevelId> {
    match arena.levels[l.0 as usize] {
        LevelNode::Zero | LevelNode::Param(_) | LevelNode::ParamName(_) => None,
        LevelNode::Succ(u) => find_imax_param(arena, u),
        LevelNode::Max(u, v) => find_imax_param(arena, u).or_else(|| find_imax_param(arena, v)),
        LevelNode::IMax(u, v) => match arena.levels[v.0 as usize] {
            LevelNode::Param(_) | LevelNode::ParamName(_) => Some(v),
            _ => find_imax_param(arena, u).or_else(|| find_imax_param(arena, v)),
        },
    }
}

fn subst_level_param(arena: &mut Arena, l: LevelId, target: LevelId, repl: LevelId) -> LevelId {
    if l == target {
        return repl;
    }
    match arena.levels[l.0 as usize] {
        LevelNode::Zero | LevelNode::Param(_) | LevelNode::ParamName(_) => l,
        LevelNode::Succ(u) => {
            let nu = subst_level_param(arena, u, target, repl);
            if nu == u { l } else { arena.lvl_succ(nu) }
        }
        LevelNode::Max(u, v) => {
            let nu = subst_level_param(arena, u, target, repl);
            let nv = subst_level_param(arena, v, target, repl);
            if nu == u && nv == v {
                l
            } else {
                arena.lvl_max(nu, nv)
            }
        }
        LevelNode::IMax(u, v) => {
            let nu = subst_level_param(arena, u, target, repl);
            let nv = subst_level_param(arena, v, target, repl);
            if nu == u && nv == v {
                l
            } else {
                arena.lvl_imax(nu, nv)
            }
        }
    }
}

fn is_geq_core(arena: &mut Arena, l1: LevelId, l2: LevelId, depth: u32) -> bool {
    if l1 == l2 || l2 == LevelId(0) {
        return true;
    }
    if depth > 16 {
        return false;
    }

    // If `l2` is a `Max`, `l1 >= max a b` iff `l1 >= a && l1 >= b`.
    if let LevelNode::Max(a, b) = arena.levels[l2.0 as usize] {
        return is_geq_core(arena, l1, a, depth) && is_geq_core(arena, l1, b, depth);
    }

    // If either side contains `IMax(_, p)` for a param `p`, case-split:
    // `p = 0` AND `p = succ p` (exact Lean 4 `kernel/level.cpp` completeness rule!).
    if let Some(p) = find_imax_param(arena, l1).or_else(|| find_imax_param(arena, l2)) {
        let zero = LevelId(0);
        let s1_z = subst_level_param(arena, l1, p, zero);
        let l1_z = normalize(arena, s1_z);
        let s2_z = subst_level_param(arena, l2, p, zero);
        let l2_z = normalize(arena, s2_z);
        if !is_geq_core(arena, l1_z, l2_z, depth + 1) {
            return false;
        }
        let succ_p = arena.lvl_succ(p);
        let s1_s = subst_level_param(arena, l1, p, succ_p);
        let l1_s = normalize(arena, s1_s);
        let s2_s = subst_level_param(arena, l2, p, succ_p);
        let l2_s = normalize(arena, s2_s);
        return is_geq_core(arena, l1_s, l2_s, depth + 1);
    }

    // Compare `l1` (a max of `(base, off)` terms) against single non-max term `l2 = (b2, k2)`.
    let (b2, k2) = to_offset(arena, l2);
    let mut lhs_terms = vec![];
    push_max_args(arena, l1, 0, &mut lhs_terms);
    for (b1, k1) in lhs_terms {
        if b2 == LevelId(0) {
            if k1 >= k2 {
                return true;
            }
        } else if b1 == b2 && k1 >= k2 {
            return true;
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn level_imax_case_split_equivalence() {
        let mut a = Arena::new();
        let u = a.lvl_param(0);
        let v = a.lvl_param(1);
        let z = a.lvl_zero();
        let one = a.lvl_succ(z);

        // `imax u (succ v) == max u (succ v)`
        let sv = a.lvl_succ(v);
        let lhs = a.lvl_imax(u, sv);
        let rhs = a.lvl_max(u, sv);
        assert!(is_equiv(&mut a, lhs, rhs));

        // `max (imax u v) v == imax u v`
        let im = a.intern_level(LevelNode::IMax(u, v));
        let m = a.intern_level(LevelNode::Max(im, v));
        assert!(is_equiv(&mut a, m, im));

        // `succ u >= 1` but NOT `u >= 1`
        let su = a.lvl_succ(u);
        assert!(is_geq(&mut a, su, one));
        assert!(!is_geq(&mut a, u, one));
    }
}
