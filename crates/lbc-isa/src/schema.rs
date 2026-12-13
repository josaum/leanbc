use crate::arena::ConstId;
use crate::decl::{ConstantInfo, QuotKind, ReducibilityHints};
use alloc::vec::Vec;

/// Branchless Holland-schema `(M, V)` hyperplane match in a single CPU register.
#[inline(always)]
pub const fn matches_schema(desc: u64, mask: u64, template: u64) -> bool {
    (desc & mask) == (template & mask)
}

// ---- Packed 64-bit `ConstMeta` bit layout ----
// bits  0..3  : DeclKind (0=Axiom, 1=Def, 2=Thm, 3=Opaque, 4=Quot, 5=Induct, 6=Ctor, 7=Rec)
// bit   3     : IS_UNSAFE
// bits  4..6  : HintsKind (0=Opaque, 1=Abbrev, 2=Regular)
// bit   6     : HAS_BYTECODE (Def with compiled code != NONE)
// bit   7     : IS_NAT_BUILTIN (any of the 17 kernel-accelerated Nat.* ops)
// bit   8     : IS_QUOT_LIFT
// bit   9     : IS_QUOT_MK
// bit  10     : IS_REC_K
// bit  11     : IS_STRUCT_IND (non-rec, 1 ctor, 0 indices — structure-eta eligible)
// bits 12..17 : WellKnownTag (5 bits, 0..=31)
// bits 17..24 : level_params_len (saturated at 127)
// bits 24..32 : aux8 (rec.major_idx or ctor.num_params, saturated at 255)
// bits 32..64 : regular_height (u32, for Def with ReducibilityHints::Regular(h))

pub const CM_KIND_MASK: u64 = 0b111;
pub const CM_KIND_AXIOM: u64 = 0;
pub const CM_KIND_DEF: u64 = 1;
pub const CM_KIND_THM: u64 = 2;
pub const CM_KIND_OPAQUE: u64 = 3;
pub const CM_KIND_QUOT: u64 = 4;
pub const CM_KIND_INDUCT: u64 = 5;
pub const CM_KIND_CTOR: u64 = 6;
pub const CM_KIND_REC: u64 = 7;

pub const CM_IS_UNSAFE: u64 = 1 << 3;
pub const CM_HINTS_SHIFT: u32 = 4;
pub const CM_HINTS_MASK: u64 = 0b11 << CM_HINTS_SHIFT;
pub const CM_HINTS_OPAQUE: u64 = 0 << CM_HINTS_SHIFT;
pub const CM_HINTS_ABBREV: u64 = 1 << CM_HINTS_SHIFT;
pub const CM_HINTS_REGULAR: u64 = 2 << CM_HINTS_SHIFT;

pub const CM_HAS_BYTECODE: u64 = 1 << 6;
pub const CM_IS_NAT_BUILTIN: u64 = 1 << 7;
pub const CM_IS_QUOT_LIFT: u64 = 1 << 8;
pub const CM_IS_QUOT_MK: u64 = 1 << 9;
pub const CM_IS_REC_K: u64 = 1 << 10;
pub const CM_IS_STRUCT_IND: u64 = 1 << 11;

pub const CM_WK_SHIFT: u32 = 12;
pub const CM_WK_MASK: u64 = 0x1f << CM_WK_SHIFT;

pub const CM_LP_SHIFT: u32 = 17;
pub const CM_LP_MASK: u64 = 0x7f << CM_LP_SHIFT;

pub const CM_AUX8_SHIFT: u32 = 24;
pub const CM_HEIGHT_SHIFT: u32 = 32;

/// Holland schema for a bytecode-compiled non-Nat `Def` eligible for direct tail-jump.
pub const SCHEMA_TAIL_JUMP_MASK: u64 = CM_KIND_MASK | CM_HAS_BYTECODE | CM_IS_NAT_BUILTIN;
pub const SCHEMA_TAIL_JUMP_VAL: u64 = CM_KIND_DEF | CM_HAS_BYTECODE;

/// Holland schema for a K-eligible recursor.
pub const SCHEMA_REC_K_MASK: u64 = CM_KIND_MASK | CM_IS_REC_K;
pub const SCHEMA_REC_K_VAL: u64 = CM_KIND_REC | CM_IS_REC_K;

#[repr(u8)]
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum WellKnownTag {
    None = 0,
    NatZero = 1,
    NatSucc = 2,
    NatAdd = 3,
    NatSub = 4,
    NatMul = 5,
    NatDiv = 6,
    NatMod = 7,
    NatPow = 8,
    NatGcd = 9,
    NatLand = 10,
    NatLor = 11,
    NatXor = 12,
    NatShl = 13,
    NatShr = 14,
    NatBeq = 15,
    NatBle = 16,
}

impl WellKnownTag {
    #[inline(always)]
    pub const fn from_meta(meta: u64) -> Self {
        match ((meta >> CM_WK_SHIFT) & 0x1f) as u8 {
            1 => Self::NatZero,
            2 => Self::NatSucc,
            3 => Self::NatAdd,
            4 => Self::NatSub,
            5 => Self::NatMul,
            6 => Self::NatDiv,
            7 => Self::NatMod,
            8 => Self::NatPow,
            9 => Self::NatGcd,
            10 => Self::NatLand,
            11 => Self::NatLor,
            12 => Self::NatXor,
            13 => Self::NatShl,
            14 => Self::NatShr,
            15 => Self::NatBeq,
            16 => Self::NatBle,
            _ => Self::None,
        }
    }
}

/// Extract `ReducibilityHints` directly from a 64-bit `ConstMeta` without touching `decls[id]`.
#[inline(always)]
pub const fn meta_hints(meta: u64) -> ReducibilityHints {
    match meta & CM_HINTS_MASK {
        CM_HINTS_ABBREV => ReducibilityHints::Abbrev,
        CM_HINTS_REGULAR => ReducibilityHints::Regular((meta >> CM_HEIGHT_SHIFT) as u32),
        _ => ReducibilityHints::Opaque,
    }
}

/// Dense L1-cached `u64` descriptor table indexed directly by `ConstId(u32)`.
#[derive(Clone, Default, Debug)]
pub struct ConstMetaTable {
    pub entries: Vec<u64>,
}

impl ConstMetaTable {
    pub fn with_capacity(cap: usize) -> Self {
        Self {
            entries: Vec::with_capacity(cap),
        }
    }

    #[inline(always)]
    pub fn get(&self, id: ConstId) -> u64 {
        self.entries.get(id.0 as usize).copied().unwrap_or(0)
    }

    #[inline]
    pub fn set(&mut self, id: ConstId, meta: u64) {
        let idx = id.0 as usize;
        if self.entries.len() <= idx {
            self.entries.resize(idx + 1, 0);
        }
        self.entries[idx] = meta;
    }

    /// Encode a `ConstantInfo` + its optional `WellKnownTag` into a single `u64` Holland descriptor.
    pub fn pack_decl(d: &ConstantInfo, wk_tag: WellKnownTag) -> u64 {
        let h = d.header();
        let lp = (h.level_params.len().min(127) as u64) << CM_LP_SHIFT;
        let unsafe_bit = if d.is_unsafe() { CM_IS_UNSAFE } else { 0 };
        let wk_bits = ((wk_tag as u64) << CM_WK_SHIFT)
            | if matches!(
                wk_tag,
                WellKnownTag::NatSucc
                    | WellKnownTag::NatAdd
                    | WellKnownTag::NatSub
                    | WellKnownTag::NatMul
                    | WellKnownTag::NatDiv
                    | WellKnownTag::NatMod
                    | WellKnownTag::NatPow
                    | WellKnownTag::NatGcd
                    | WellKnownTag::NatLand
                    | WellKnownTag::NatLor
                    | WellKnownTag::NatXor
                    | WellKnownTag::NatShl
                    | WellKnownTag::NatShr
                    | WellKnownTag::NatBeq
                    | WellKnownTag::NatBle
            ) {
                CM_IS_NAT_BUILTIN
            } else {
                0
            };

        let kind_bits = match d {
            ConstantInfo::Axiom(_) => CM_KIND_AXIOM,
            ConstantInfo::Def(v) => {
                let bc = if !v.code.is_none() {
                    CM_HAS_BYTECODE
                } else {
                    0
                };
                let hints_bits = match v.hints {
                    ReducibilityHints::Opaque => CM_HINTS_OPAQUE,
                    ReducibilityHints::Abbrev => CM_HINTS_ABBREV,
                    ReducibilityHints::Regular(ht) => {
                        CM_HINTS_REGULAR | ((ht as u64) << CM_HEIGHT_SHIFT)
                    }
                };
                CM_KIND_DEF | bc | hints_bits
            }
            ConstantInfo::Thm(_) => CM_KIND_THM,
            ConstantInfo::Opaque(_) => CM_KIND_OPAQUE,
            ConstantInfo::Quot(q) => {
                let qb = match q.kind {
                    QuotKind::Lift => CM_IS_QUOT_LIFT,
                    QuotKind::Ctor => CM_IS_QUOT_MK,
                    _ => 0,
                };
                CM_KIND_QUOT | qb
            }
            ConstantInfo::Induct(v) => {
                let sb = if !v.is_rec && v.ctors.len() == 1 && v.num_indices == 0 {
                    CM_IS_STRUCT_IND
                } else {
                    0
                };
                CM_KIND_INDUCT | sb
            }
            ConstantInfo::Ctor(v) => {
                CM_KIND_CTOR | (((v.num_params.min(255)) as u64) << CM_AUX8_SHIFT)
            }
            ConstantInfo::Rec(v) => {
                let kb = if v.k { CM_IS_REC_K } else { 0 };
                CM_KIND_REC | kb | (((v.major_idx().min(255)) as u64) << CM_AUX8_SHIFT)
            }
        };

        kind_bits | unsafe_bit | wk_bits | lp
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arena::{Arena, ExprId, NameId, SCRATCH_BIT};
    use crate::bytecode::CodeOffset;
    use crate::decl::{ConstantHeader, DefinitionSafety, DefinitionVal, RecursorVal};
    use crate::fastmap::{FastKey, GenMap};

    #[test]
    fn dual_arena_bit31_and_apoptosis_invariants() {
        let mut a = Arena::new();
        let s0 = a.mk_sort(a.lvl_zero());
        let c0 = a.mk_const(ConstId(0), &[]);
        assert!(!s0.is_scratch());
        assert!(!c0.is_scratch());
        assert!(a.expr_node(s0).is_whnf_leaf());
        assert!(!a.expr_node(c0).is_whnf_leaf());
        let perm_before = a.exprs.len();

        // Enter scratch mode: existing PermArena terms hit in O(1) without scratch allocation!
        let prev = a.enter_scratch();
        assert!(!prev);
        let c0_again = a.mk_const(ConstId(0), &[]);
        assert_eq!(c0_again, c0);
        assert_eq!(a.scratch_exprs.len(), 0);

        // Fresh FVar + App go strictly into ScratchArena (bit 31 == 1) and never pollute PermArena.
        let fv = a.mk_fvar(7);
        assert!(fv.is_scratch());
        assert!(!a.expr_node(fv).is_whnf_leaf());
        assert!(a.expr_node(fv).has_fvar());
        let app = a.mk_app(c0, fv);
        assert!(app.is_scratch());
        assert!(a.expr_node(app).has_fvar());
        assert_eq!(a.exprs.len(), perm_before);
        assert_eq!(a.scratch_exprs.len(), 2);

        // O(1) apoptosis prunes all scratch nodes while preserving PermArena.
        let pruned = a.apoptosis();
        assert_eq!(pruned, 2);
        assert_eq!(a.scratch_exprs.len(), 0);
        assert_eq!(a.peak_scratch_exprs, 2);
        assert_eq!(a.total_exprs_pruned, 2);
        assert_eq!(a.exprs.len(), perm_before);
        a.set_scratch_mode(prev);
    }

    #[test]
    fn holland_schema_const_meta_packing() {
        let def_regular = ConstantInfo::Def(DefinitionVal {
            header: ConstantHeader {
                id: ConstId(3),
                name: NameId(1),
                level_params: alloc::vec![NameId(2)],
                ty: ExprId(0),
            },
            value: ExprId(0),
            code: CodeOffset(42),
            hints: ReducibilityHints::Regular(17),
            safety: DefinitionSafety::Safe,
        });
        let m_reg = ConstMetaTable::pack_decl(&def_regular, WellKnownTag::None);
        assert!(matches_schema(m_reg, SCHEMA_TAIL_JUMP_MASK, SCHEMA_TAIL_JUMP_VAL));
        assert_eq!(meta_hints(m_reg), ReducibilityHints::Regular(17));
        assert_eq!(WellKnownTag::from_meta(m_reg), WellKnownTag::None);

        let m_nat = ConstMetaTable::pack_decl(&def_regular, WellKnownTag::NatAdd);
        assert!(!matches_schema(m_nat, SCHEMA_TAIL_JUMP_MASK, SCHEMA_TAIL_JUMP_VAL));
        assert_ne!(m_nat & CM_IS_NAT_BUILTIN, 0);
        assert_eq!(WellKnownTag::from_meta(m_nat), WellKnownTag::NatAdd);

        let rec_k = ConstantInfo::Rec(RecursorVal {
            header: ConstantHeader {
                id: ConstId(4),
                name: NameId(3),
                level_params: alloc::vec![],
                ty: ExprId(0),
            },
            all: alloc::vec![],
            num_params: 2,
            num_indices: 1,
            num_motives: 1,
            num_minors: 1,
            rules: alloc::vec![],
            k: true,
            is_unsafe: false,
        });
        let m_rec = ConstMetaTable::pack_decl(&rec_k, WellKnownTag::None);
        assert!(matches_schema(m_rec, SCHEMA_REC_K_MASK, SCHEMA_REC_K_VAL));
        assert_eq!(((m_rec >> CM_AUX8_SHIFT) & 0xff) as usize, 5);
    }

    #[test]
    fn bit31_genmap_hash_avalanche() {
        let mut map: GenMap<ExprId, u32> = GenMap::with_capacity(64);
        let p = ExprId(5);
        let s = ExprId(5 | SCRATCH_BIT);
        assert_ne!(p.fast_hash() & 63, s.fast_hash() & 63);
        map.insert(p, 100);
        map.insert(s, 200);
        assert_eq!(map.get(p), Some(100));
        assert_eq!(map.get(s), Some(200));
    }
}
