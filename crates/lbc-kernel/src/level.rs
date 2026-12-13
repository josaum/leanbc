use alloc::vec::Vec;
use core::cmp::Ordering;
use lbc_isa::{Arena, LevelId, LevelNode, NameId, NameNode};

/// Split `l` into `(base, offset)` where `l = succ^offset(base)` and `base` is not `Succ`.
#[inline]
pub fn to_offset(arena: &Arena, l: LevelId) -> (LevelId, u32) {
    arena.level_offset(l)
}

pub fn add_offset(arena: &mut Arena, mut l: LevelId, k: u32) -> LevelId {
    for _ in 0..k {
        l = arena.lvl_succ(l);
    }
    l
}

/// Returns `true` iff `l` is guaranteed strictly greater than `0` for all parameter assignments.
pub fn is_nonzero(arena: &Arena, l: LevelId) -> bool {
    arena.level_is_nonzero(l)
}

/// Reproduce the native kernel's normal forms. A max distributes its
/// offset over sorted operands. An imax uses the smart constructor on its
/// normalized operands, preserving their order, then reattaches its offset.
pub fn normalize(arena: &mut Arena, l: LevelId) -> LevelId {
    normalize_in(arena, l, &[])
}

fn normalize_in(arena: &mut Arena, l: LevelId, params: &[NameId]) -> LevelId {
    let (base, k) = to_offset(arena, l);
    match arena.levels[base.0 as usize] {
        LevelNode::Zero | LevelNode::Param(_) | LevelNode::ParamName(_) => l,
        LevelNode::Succ(_) => unreachable!(),
        LevelNode::Max(u, v) => {
            let nu = normalize_in(arena, u, params);
            let nv = normalize_in(arena, v, params);
            mk_max_norm_offset(arena, nu, nv, k, params)
        }
        LevelNode::IMax(u, v) => {
            let nu = normalize_in(arena, u, params);
            let nv = normalize_in(arena, v, params);
            let inner = arena.lvl_imax(nu, nv);
            add_offset(arena, inner, k)
        }
    }
}

// Compare names by components from the root. Most universe parameters
// are single strings, so siblings can be compared without allocating.
fn name_cmp(arena: &Arena, mut a: NameId, mut b: NameId) -> Ordering {
    use NameNode::*;
    let parent = |n: NameId| match arena.names[n.0 as usize] {
        Str { parent, .. } | Num { parent, .. } | BigNum { parent, .. } => parent,
        Anonymous => NameId(0),
    };
    let depth = |mut n| {
        let mut len = 0;
        while n != NameId(0) {
            n = parent(n);
            len += 1;
        }
        len
    };
    let (da, db) = (depth(a), depth(b));
    let mut order = da.cmp(&db);
    for _ in db..da {
        a = parent(a);
    }
    for _ in da..db {
        b = parent(b);
    }
    // Walk back from equal depths. A differing prefix wins over the suffix.
    while a != b {
        let x = arena.names[a.0 as usize];
        let y = arena.names[b.0 as usize];
        let cmp = match (x, y) {
            (Anonymous, _) => return Ordering::Less,
            (_, Anonymous) => return Ordering::Greater,
            (Str { s, .. }, Str { s: t, .. }) => arena.get_str(s).cmp(arena.get_str(t)),
            (Str { .. }, _) => Ordering::Greater,
            (_, Str { .. }) => Ordering::Less,
            (Num { n, .. }, Num { n: m, .. }) => n.cmp(&m),
            (BigNum { n, .. }, BigNum { n: m, .. }) => arena.get_bignat(n).cmp(arena.get_bignat(m)),
            (BigNum { n, .. }, Num { n: m, .. }) => arena
                .get_bignat(n)
                .to_u64()
                .map_or(Ordering::Greater, |v| v.cmp(&m)),
            (Num { n, .. }, BigNum { n: m, .. }) => arena
                .get_bignat(m)
                .to_u64()
                .map_or(Ordering::Less, |v| n.cmp(&v)),
        };
        order = cmp.then(order);
        a = parent(a);
        b = parent(b);
    }
    order
}

fn norm_cmp(arena: &Arena, x: LevelId, y: LevelId, params: &[NameId]) -> Ordering {
    use LevelNode::*;
    let (a, i) = to_offset(arena, x);
    let (b, j) = to_offset(arena, y);
    if a == b {
        return i.cmp(&j);
    }
    let kind = |l| match l {
        Zero => 0,
        Max(..) => 1,
        IMax(..) => 2,
        Param(_) => 3,
        ParamName(_) => 4,
        Succ(_) => unreachable!(),
    };
    let left = arena.levels[a.0 as usize];
    let right = arena.levels[b.0 as usize];
    match (left, right) {
        (Max(l, r), Max(u, v)) | (IMax(l, r), IMax(u, v)) => {
            norm_cmp(arena, l, u, params).then_with(|| norm_cmp(arena, r, v, params))
        }
        (Param(l), Param(r)) => match (params.get(l as usize), params.get(r as usize)) {
            (Some(&n), Some(&m)) => name_cmp(arena, n, m),
            _ => l.cmp(&r),
        },
        (ParamName(n), ParamName(m)) => name_cmp(arena, n, m),
        _ => kind(left).cmp(&kind(right)),
    }
}

fn push_max_args(arena: &Arena, l: LevelId, out: &mut Vec<(LevelId, u32)>) {
    if let LevelNode::Max(u, v) = arena.levels[l.0 as usize] {
        push_max_args(arena, u, out);
        push_max_args(arena, v, out);
    } else {
        out.push(to_offset(arena, l));
    }
}

fn mk_max_norm_offset(
    arena: &mut Arena,
    u: LevelId,
    v: LevelId,
    extra: u32,
    params: &[NameId],
) -> LevelId {
    let mut args = Vec::new();
    push_max_args(arena, u, &mut args);
    if v != LevelId(0) {
        push_max_args(arena, v, &mut args);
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

    entries.sort_unstable_by(|l, r| norm_cmp(arena, l.0, r.0, params));

    if entries.is_empty() || max_const_offset > max_param_offset {
        entries.insert(0, (LevelId(0), max_const_offset));
    }

    let mut acc = LevelId(0);
    for (b, off) in entries.into_iter().rev() {
        let term = add_offset(arena, b, off + extra);
        acc = arena.lvl_max(term, acc);
    }
    acc
}

/// Constructor field bounds follow the native kernel's is_geq. Mutual
/// bounds need not imply definitional equality.
pub fn is_geq(arena: &mut Arena, l1: LevelId, l2: LevelId) -> bool {
    is_geq_in(arena, l1, l2, &[])
}

pub(crate) fn is_geq_in(arena: &mut Arena, l1: LevelId, l2: LevelId, params: &[NameId]) -> bool {
    if l1 == l2 || l2 == LevelId(0) {
        return true;
    }
    let lhs = normalize_in(arena, l1, params);
    let rhs = normalize_in(arena, l2, params);
    if lhs == rhs || rhs == LevelId(0) {
        return true;
    }
    let left = arena.levels[lhs.0 as usize];
    let right = arena.levels[rhs.0 as usize];
    if let LevelNode::Max(a, b) = right {
        return is_geq_in(arena, lhs, a, params) && is_geq_in(arena, lhs, b, params);
    }
    if let LevelNode::Max(a, b) = left
        && (is_geq_in(arena, a, rhs, params) || is_geq_in(arena, b, rhs, params))
    {
        return true;
    }
    if let LevelNode::IMax(a, b) = right {
        return is_geq_in(arena, lhs, a, params) && is_geq_in(arena, lhs, b, params);
    }
    if let LevelNode::IMax(_, b) = left {
        return is_geq_in(arena, b, rhs, params);
    }
    let (a, i) = to_offset(arena, lhs);
    let (b, j) = to_offset(arena, rhs);
    if a == b || b == LevelId(0) {
        return i >= j;
    }
    i == j && i > 0 && is_geq_in(arena, a, b, params)
}

#[inline]
pub fn is_equiv(arena: &mut Arena, l1: LevelId, l2: LevelId) -> bool {
    is_equiv_in(arena, l1, l2, &[])
}

#[inline]
pub(crate) fn is_equiv_in(arena: &mut Arena, l1: LevelId, l2: LevelId, params: &[NameId]) -> bool {
    l1 == l2 || normalize_in(arena, l1, params) == normalize_in(arena, l2, params)
}

#[inline]
pub fn is_zero(arena: &mut Arena, l: LevelId) -> bool {
    is_equiv(arena, l, LevelId(0))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn level_bounds_are_distinct_from_definitional_equality() {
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

        // Both bounds hold, but Lean rejects the two different normal forms.
        let im = a.intern_level(LevelNode::IMax(u, v));
        let m = a.intern_level(LevelNode::Max(im, v));
        assert!(is_geq(&mut a, m, im));
        assert!(is_geq(&mut a, im, m));
        assert!(!is_equiv(&mut a, m, im));

        // The native kernel decomposes an imax on the right first.
        let nested = a.lvl_imax(im, v);
        assert!(is_geq(&mut a, im, nested));

        // `succ u >= 1` but NOT `u >= 1`
        let su = a.lvl_succ(u);
        assert!(is_geq(&mut a, su, one));
        assert!(!is_geq(&mut a, u, one));
    }

    #[test]
    fn symbolic_imax_does_not_distribute_over_max_or_imax() {
        let mut a = Arena::new();
        let u = a.lvl_param(0);
        let v = a.lvl_param(1);
        let w = a.lvl_param(2);
        let vw = a.lvl_max(v, w);
        let lhs = a.lvl_imax(u, vw);
        let uv = a.lvl_imax(u, v);
        let uw = a.lvl_imax(u, w);
        let rhs = a.lvl_max(uv, uw);
        assert!(!is_equiv(&mut a, lhs, rhs));
        let nested = a.lvl_imax(u, uv);
        assert!(!is_equiv(&mut a, nested, uv));
        let wv = a.lvl_max(w, v);
        let swapped = a.lvl_imax(u, wv);
        assert!(is_equiv(&mut a, lhs, swapped));
    }

    #[test]
    fn max_order_uses_parameter_names_instead_of_intern_or_binder_order() {
        let mut a = Arena::new();
        let z = a.mk_name_path("z");
        let ab = a.mk_name_path("a.b");
        let root = a.mk_name_path("a");
        assert_eq!(name_cmp(&a, ab, z), Ordering::Less);
        assert_eq!(name_cmp(&a, root, ab), Ordering::Less);
        let x = a.lvl_param(0);
        let y = a.lvl_param(1);
        let sy = a.lvl_succ(y);
        let imax = a.intern_level(LevelNode::IMax(x, sy));
        let max = a.lvl_max(x, sy);
        assert!(is_equiv_in(&mut a, imax, max, &[ab, z]));
        assert!(!is_equiv_in(&mut a, imax, max, &[z, ab]));
    }

    #[test]
    fn raw_imax_keeps_its_outer_successor() {
        let mut a = Arena::new();
        let u = a.lvl_param(0);
        let v = a.lvl_param(1);
        let one = a.lvl_succ(LevelId(0));
        let iu = a.lvl_imax(one, u);
        assert!(is_equiv(&mut a, iu, u));
        let sv = a.lvl_succ(v);
        let raw = a.intern_level(LevelNode::IMax(u, sv));
        let max = a.lvl_max(u, sv);
        assert!(is_equiv(&mut a, raw, max));
        let lhs = a.lvl_succ(raw);
        let rhs = a.lvl_succ(max);
        assert!(!is_equiv(&mut a, lhs, rhs));
        let su = a.lvl_succ(u);
        let ssv = a.lvl_succ(sv);
        let distributed = a.lvl_max(su, ssv);
        assert!(is_equiv(&mut a, rhs, distributed));
    }
}
