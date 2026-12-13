use crate::arena::{ConstId, ExprId, NameId};
use crate::bytecode::CodeOffset;
use alloc::vec::Vec;

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum ReducibilityHints {
    Opaque,
    Abbrev,
    Regular(u32),
}

impl ReducibilityHints {
    /// Mirrors Lean 4 `ReducibilityHints.lt`: returns `true` when `self` should be unfolded before `other`.
    #[inline]
    pub fn should_unfold_before(self, other: Self) -> bool {
        match (self, other) {
            (Self::Abbrev, Self::Abbrev) => false,
            (Self::Abbrev, _) => true,
            (Self::Regular(d1), Self::Regular(d2)) => d1 > d2,
            (Self::Regular(_), Self::Opaque) => true,
            _ => false,
        }
    }
}

#[repr(u8)]
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum DefinitionSafety {
    Unsafe = 0,
    Safe = 1,
    Partial = 2,
}

impl DefinitionSafety {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Unsafe),
            1 => Some(Self::Safe),
            2 => Some(Self::Partial),
            _ => None,
        }
    }
}

#[repr(u8)]
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum QuotKind {
    Type = 0,
    Ctor = 1,
    Lift = 2,
    Ind = 3,
}

impl QuotKind {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Type),
            1 => Some(Self::Ctor),
            2 => Some(Self::Lift),
            3 => Some(Self::Ind),
            _ => None,
        }
    }
}

#[derive(Clone, Eq, PartialEq, Debug)]
pub struct ConstantHeader {
    pub id: ConstId,
    pub name: NameId,
    pub level_params: Vec<NameId>,
    pub ty: ExprId,
}

#[derive(Clone, Eq, PartialEq, Debug)]
pub struct AxiomVal {
    pub header: ConstantHeader,
    pub is_unsafe: bool,
}

#[derive(Clone, Eq, PartialEq, Debug)]
pub struct DefinitionVal {
    pub header: ConstantHeader,
    pub value: ExprId,
    /// Entry offset in the `.code` section for bytecode WHNF reduction.
    pub code: CodeOffset,
    pub hints: ReducibilityHints,
    pub safety: DefinitionSafety,
}

#[derive(Clone, Eq, PartialEq, Debug)]
pub struct TheoremVal {
    pub header: ConstantHeader,
    pub value: ExprId,
}

#[derive(Clone, Eq, PartialEq, Debug)]
pub struct OpaqueVal {
    pub header: ConstantHeader,
    pub value: ExprId,
    pub is_unsafe: bool,
}

#[derive(Clone, Eq, PartialEq, Debug)]
pub struct QuotVal {
    pub header: ConstantHeader,
    pub kind: QuotKind,
}

#[derive(Clone, Eq, PartialEq, Debug)]
pub struct InductiveVal {
    pub header: ConstantHeader,
    pub num_params: u32,
    pub num_indices: u32,
    pub all: Vec<ConstId>,
    pub ctors: Vec<ConstId>,
    pub num_nested: u32,
    pub is_rec: bool,
    pub is_unsafe: bool,
    pub is_reflexive: bool,
}

#[derive(Clone, Eq, PartialEq, Debug)]
pub struct ConstructorVal {
    pub header: ConstantHeader,
    pub induct: ConstId,
    pub cidx: u32,
    pub num_params: u32,
    pub num_fields: u32,
    pub is_unsafe: bool,
}

#[derive(Clone, Eq, PartialEq, Debug)]
pub struct RecursorRule {
    pub ctor: ConstId,
    pub nfields: u32,
    pub rhs: ExprId,
    pub rhs_code: CodeOffset,
}

#[derive(Clone, Eq, PartialEq, Debug)]
pub struct RecursorVal {
    pub header: ConstantHeader,
    pub all: Vec<ConstId>,
    pub num_params: u32,
    pub num_indices: u32,
    pub num_motives: u32,
    pub num_minors: u32,
    pub rules: Vec<RecursorRule>,
    pub k: bool,
    pub is_unsafe: bool,
}

impl RecursorVal {
    #[inline]
    pub fn major_idx(&self) -> usize {
        (self.num_params + self.num_motives + self.num_minors + self.num_indices) as usize
    }
    #[inline]
    pub fn first_index_idx(&self) -> usize {
        (self.num_params + self.num_motives + self.num_minors) as usize
    }
}

#[derive(Clone, Eq, PartialEq, Debug)]
pub enum ConstantInfo {
    Axiom(AxiomVal),
    Def(DefinitionVal),
    Thm(TheoremVal),
    Opaque(OpaqueVal),
    Quot(QuotVal),
    Induct(InductiveVal),
    Ctor(ConstructorVal),
    Rec(RecursorVal),
}

impl ConstantInfo {
    #[inline]
    pub fn header(&self) -> &ConstantHeader {
        match self {
            Self::Axiom(v) => &v.header,
            Self::Def(v) => &v.header,
            Self::Thm(v) => &v.header,
            Self::Opaque(v) => &v.header,
            Self::Quot(v) => &v.header,
            Self::Induct(v) => &v.header,
            Self::Ctor(v) => &v.header,
            Self::Rec(v) => &v.header,
        }
    }

    #[inline]
    pub fn is_unsafe(&self) -> bool {
        match self {
            Self::Axiom(v) => v.is_unsafe,
            Self::Def(v) => v.safety != DefinitionSafety::Safe,
            Self::Thm(_) | Self::Quot(_) => false,
            Self::Opaque(v) => v.is_unsafe,
            Self::Induct(v) => v.is_unsafe,
            Self::Ctor(v) => v.is_unsafe,
            Self::Rec(v) => v.is_unsafe,
        }
    }

    #[inline]
    pub fn kind_str(&self) -> &'static str {
        match self {
            Self::Axiom(_) => "axiom",
            Self::Def(_) => "def",
            Self::Thm(_) => "theorem",
            Self::Opaque(_) => "opaque",
            Self::Quot(_) => "quot",
            Self::Induct(_) => "inductive",
            Self::Ctor(_) => "ctor",
            Self::Rec(_) => "recursor",
        }
    }
}
