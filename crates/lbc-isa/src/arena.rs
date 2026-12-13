use crate::nat::BigNat;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::fmt;

/// Bit 31 of `ExprId(u32)` selects the ephemeral `ScratchArena` (1) vs persistent `PermArena` (0).
pub const SCRATCH_BIT: u32 = 1 << 31;
pub const EXPR_IDX_MASK: u32 = 0x7fff_ffff;

#[repr(transparent)]
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug, Default)]
pub struct StrId(pub u32);

#[repr(transparent)]
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug, Default)]
pub struct NameId(pub u32);

#[repr(transparent)]
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug, Default)]
pub struct LevelId(pub u32);

#[repr(transparent)]
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug, Default)]
pub struct ExprId(pub u32);

impl ExprId {
    #[inline(always)]
    pub const fn is_scratch(self) -> bool {
        (self.0 & SCRATCH_BIT) != 0
    }

    #[inline(always)]
    pub const fn raw_index(self) -> usize {
        (self.0 & EXPR_IDX_MASK) as usize
    }

    #[inline(always)]
    pub const fn from_scratch(idx: u32) -> Self {
        Self(idx | SCRATCH_BIT)
    }
}

#[repr(transparent)]
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug, Default)]
pub struct ConstId(pub u32);

#[repr(transparent)]
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug, Default)]
pub struct BigNatId(pub u32);

#[repr(u8)]
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug, Default)]
pub enum BinderInfo {
    #[default]
    Default = 0,
    Implicit = 1,
    StrictImplicit = 2,
    InstImplicit = 3,
}

impl BinderInfo {
    #[inline]
    pub fn from_u8(v: u8) -> Self {
        match v & 0b11 {
            0 => Self::Default,
            1 => Self::Implicit,
            2 => Self::StrictImplicit,
            _ => Self::InstImplicit,
        }
    }
}

#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub enum NameNode {
    Anonymous,
    Str { parent: NameId, s: StrId },
    Num { parent: NameId, n: u64 },
    BigNum { parent: NameId, n: BigNatId },
}

#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub enum LevelNode {
    Zero,
    Succ(LevelId),
    Max(LevelId, LevelId),
    IMax(LevelId, LevelId),
    Param(u16),
    ParamName(NameId),
}

#[repr(u8)]
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub enum ExprTag {
    BVar = 0,
    FVar = 1,
    Sort = 2,
    Const = 3,
    App = 4,
    Lam = 5,
    Pi = 6,
    Let = 7,
    LitNatSmall = 8,
    LitNatBig = 9,
    LitStr = 10,
    Proj = 11,
}

impl ExprTag {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::BVar),
            1 => Some(Self::FVar),
            2 => Some(Self::Sort),
            3 => Some(Self::Const),
            4 => Some(Self::App),
            5 => Some(Self::Lam),
            6 => Some(Self::Pi),
            7 => Some(Self::Let),
            8 => Some(Self::LitNatSmall),
            9 => Some(Self::LitNatBig),
            10 => Some(Self::LitStr),
            11 => Some(Self::Proj),
            _ => None,
        }
    }
}

/// Compact 16-byte hash-consed expression node (4 nodes per 64B cache line).
///
/// `flags` bit layout:
/// - bits 0..2: `BinderInfo`
/// - bit 2: `FLAG_NONDEP` (for `Let`)
/// - bit 3: `FLAG_HAS_LEVEL_PARAM` (short-circuits `inst_expr_levels` in 1 cycle)
/// - bit 4: `FLAG_HAS_FVAR` (short-circuits `abstract_fvars`/`replace_fvar` & `perm_whnf` eligibility)
/// - bit 5: `FLAG_IS_WHNF_LEAF` (1-cycle WHNF short-circuit for `BVar/Sort/Lam/Pi/Lit`)
#[repr(C)]
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub struct ExprNode {
    pub tag: ExprTag,
    pub flags: u8,
    pub loose_bvars: u16,
    pub hash: u32,
    pub a: u32,
    pub b: u32,
}

const _: () = assert!(core::mem::size_of::<ExprNode>() == 16);

pub const FLAG_NONDEP: u8 = 1 << 2;
pub const FLAG_HAS_LEVEL_PARAM: u8 = 1 << 3;
pub const FLAG_HAS_FVAR: u8 = 1 << 4;
/// Set on expressions that are ALWAYS already in WHNF under both `whnf_core` and `whnf`
/// (`BVar`, `Sort`, `Lam`, `Pi`, `LitNatSmall`, `LitNatBig`, `LitStr`).
/// Note: `FVar` is NOT marked `WHNF_LEAF` because `let`-bound `FVar`s unfold in full `whnf`!
pub const FLAG_IS_WHNF_LEAF: u8 = 1 << 5;

/// Saturation-safe binder decrement: `u16::MAX` stays saturated so deep binders never under-report.
#[inline(always)]
pub const fn dec_loose_bvars(r: u16) -> u16 {
    if r == u16::MAX {
        u16::MAX
    } else {
        r.saturating_sub(1)
    }
}

impl ExprNode {
    #[inline(always)]
    pub fn binder_info(&self) -> BinderInfo {
        BinderInfo::from_u8(self.flags)
    }
    #[inline(always)]
    pub fn is_nondep(&self) -> bool {
        (self.flags & FLAG_NONDEP) != 0
    }
    #[inline(always)]
    pub fn has_level_param(&self) -> bool {
        (self.flags & FLAG_HAS_LEVEL_PARAM) != 0
    }
    #[inline(always)]
    pub fn has_fvar(&self) -> bool {
        (self.flags & FLAG_HAS_FVAR) != 0
    }
    #[inline(always)]
    pub fn is_whnf_leaf(&self) -> bool {
        (self.flags & FLAG_IS_WHNF_LEAF) != 0
    }
    #[inline(always)]
    pub fn has_loose_bvars(&self) -> bool {
        self.loose_bvars > 0
    }
}

/// High-level view of an `ExprNode` resolved against either `perm` or `scratch` `extra`.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum ExprKind<'a> {
    BVar(u32),
    FVar(u32),
    Sort(LevelId),
    Const {
        id: ConstId,
        levels: &'a [LevelId],
    },
    App {
        fn_expr: ExprId,
        arg: ExprId,
    },
    Lam {
        binder_name: NameId,
        binder_type: ExprId,
        body: ExprId,
        binder_info: BinderInfo,
    },
    Pi {
        binder_name: NameId,
        binder_type: ExprId,
        body: ExprId,
        binder_info: BinderInfo,
    },
    Let {
        decl_name: NameId,
        ty: ExprId,
        val: ExprId,
        body: ExprId,
        nondep: bool,
    },
    LitNatSmall(u64),
    LitNatBig(BigNatId),
    LitStr(StrId),
    Proj {
        type_id: ConstId,
        field_idx: u32,
        struct_expr: ExprId,
    },
}

#[derive(Clone, Debug)]
struct IndexTable {
    buckets: Vec<u32>,
    len: usize,
}

const EMPTY: u32 = u32::MAX;

impl IndexTable {
    fn new() -> Self {
        Self {
            buckets: vec![EMPTY; 64],
            len: 0,
        }
    }

    fn clear(&mut self) {
        self.buckets.fill(EMPTY);
        self.len = 0;
    }

    #[inline]
    fn find(&self, hash: u32, mut eq: impl FnMut(u32) -> bool) -> Option<u32> {
        if self.buckets.is_empty() {
            return None;
        }
        let mask = self.buckets.len() - 1;
        let mut slot = (hash as usize) & mask;
        loop {
            let entry = self.buckets[slot];
            if entry == EMPTY {
                return None;
            }
            if eq(entry) {
                return Some(entry);
            }
            slot = (slot + 1) & mask;
        }
    }

    fn insert(&mut self, hash: u32, idx: u32, mut get_hash: impl FnMut(u32) -> u32) {
        if (self.len + 1) * 10 >= self.buckets.len() * 7 {
            let new_cap = self.buckets.len() * 2;
            let mut new_buckets = vec![EMPTY; new_cap];
            let mask = new_cap - 1;
            for &entry in &self.buckets {
                if entry != EMPTY {
                    let h = get_hash(entry);
                    let mut slot = (h as usize) & mask;
                    while new_buckets[slot] != EMPTY {
                        slot = (slot + 1) & mask;
                    }
                    new_buckets[slot] = entry;
                }
            }
            self.buckets = new_buckets;
        }
        let mask = self.buckets.len() - 1;
        let mut slot = (hash as usize) & mask;
        while self.buckets[slot] != EMPTY {
            slot = (slot + 1) & mask;
        }
        self.buckets[slot] = idx;
        self.len += 1;
    }
}

/// Scratch expressions are dense and start at zero in every generation. Each
/// bucket holds a 24-bit generation, an 8-bit fingerprint and a 32-bit index.
/// Only the generation determines vacancy. Fingerprint matches still require
/// exact expression equality, including any payload in scratch_extra.
#[derive(Clone, Debug)]
struct GenIndexTable {
    buckets: Vec<(u32, u32)>,
    active: usize,
    generation: u32,
}

impl GenIndexTable {
    const GEN_MASK: u32 = 0x00ff_ffff;

    fn new() -> Self {
        Self {
            buckets: vec![(0, 0); 256],
            active: 256,
            generation: 1,
        }
    }

    #[inline(always)]
    fn clear(&mut self) {
        // After a huge declaration, keep the allocation but concentrate the
        // next declaration's probes in the first 128 KiB until it needs more.
        self.active = self.buckets.len().min(16_384);
        self.advance_generation();
    }

    fn advance_generation(&mut self) {
        self.generation += 1;
        if self.generation > Self::GEN_MASK {
            self.buckets.fill((0, 0));
            self.generation = 1;
        }
    }

    #[inline]
    fn stamp(&self, hash: u32) -> u32 {
        self.generation | (hash & !Self::GEN_MASK)
    }

    /// Probe only once on misses. Return an existing match or reserve the next
    /// scratch index in the first vacant slot.
    #[inline]
    fn find_or_reserve(
        &mut self,
        hash: u32,
        exprs: &[ExprNode],
        mut eq: impl FnMut(u32) -> bool,
    ) -> Option<u32> {
        let mask = self.active - 1;
        let key = self.stamp(hash);
        let mut slot = hash as usize & mask;
        loop {
            let (stamp, entry) = self.buckets[slot];
            if stamp & Self::GEN_MASK != self.generation {
                break;
            }
            if stamp == key && eq(entry) {
                return Some(entry);
            }
            slot = (slot + 1) & mask;
        }
        // The fingerprint filters most collisions even at 80% occupancy.
        if exprs.len() >= self.active - self.active / 5 {
            self.grow(exprs);
            slot = self.vacant(hash);
        }
        // Reusing an allocation during growth advances the generation.
        self.buckets[slot] = (self.stamp(hash), exprs.len() as u32);
        None
    }

    fn vacant(&self, hash: u32) -> usize {
        let mask = self.active - 1;
        let mut slot = hash as usize & mask;
        while self.buckets[slot].0 & Self::GEN_MASK == self.generation {
            slot = (slot + 1) & mask;
        }
        slot
    }

    #[cold]
    fn grow(&mut self, exprs: &[ExprNode]) {
        // Rebuild from the contiguous current generation instead of following
        // randomly ordered pointers through the old table.
        self.active *= 2;
        if self.active > self.buckets.len() {
            self.buckets = vec![(0, 0); self.active];
        } else {
            self.advance_generation();
        }
        for (idx, node) in exprs.iter().enumerate() {
            let slot = self.vacant(node.hash);
            self.buckets[slot] = (self.stamp(node.hash), idx as u32);
        }
    }
}

#[inline(always)]
pub fn mix32(a: u32, b: u32) -> u32 {
    let mut x = a.wrapping_mul(0x9e37_79b9) ^ b.wrapping_add(0x85eb_ca6b);
    x ^= x >> 16;
    x = x.wrapping_mul(0x7feb_352d);
    x ^= x >> 15;
    x
}

#[inline]
pub fn hash_bytes(bytes: &[u8]) -> u32 {
    let mut h = 0x811c_9dc5u32;
    for &b in bytes {
        h ^= b as u32;
        h = h.wrapping_mul(0x0100_0193);
    }
    h
}

/// Dual-tier hash-consed arena:
/// - **Perm tier (`bit 31 = 0`):** Persistent types, definitions, inductives, recursor rules.
/// - **Scratch tier (`bit 31 = 1`):** Transient `TheoremVal` proofs & WHNF/defeq expressions,
///   wiped in **O(1)** via `apoptosis()` after every declaration (zero allocator churn!).
#[derive(Clone, Debug)]
pub struct Arena {
    // Strings
    pub str_bytes: Vec<u8>,
    pub str_spans: Vec<(u32, u32)>,
    str_table: IndexTable,

    // BigNats
    pub big_nats: Vec<BigNat>,
    big_table: IndexTable,
    big_hashes: Vec<u32>,

    // Names
    pub names: Vec<NameNode>,
    name_hashes: Vec<u32>,
    name_table: IndexTable,

    // Universe Levels
    pub levels: Vec<LevelNode>,
    pub level_flags: Vec<u8>,
    level_hashes: Vec<u32>,
    level_table: IndexTable,

    // Persistent Expressions (bit 31 == 0)
    pub exprs: Vec<ExprNode>,
    pub extra: Vec<u32>,
    expr_table: IndexTable,

    // Ephemeral Scratch Expressions (bit 31 == 1) — wiped via O(1) apoptosis!
    pub scratch_exprs: Vec<ExprNode>,
    pub scratch_extra: Vec<u32>,
    scratch_table: GenIndexTable,
    scratch_mode: bool,
    pub peak_scratch_exprs: usize,
    pub total_exprs_pruned: u64,

    /// Reusable O(1)-clear substitution memo caches (zero per-call heap allocations in `lbc-vm::subst`).
    pub subst_expr_cache: crate::fastmap::GenMap<ExprId, ExprId>,
    pub subst_pair_cache: crate::fastmap::GenMap<(ExprId, u32), ExprId>,
}

impl Default for Arena {
    fn default() -> Self {
        Self::new()
    }
}

impl Arena {
    pub fn new() -> Self {
        let mut arena = Self {
            str_bytes: Vec::new(),
            str_spans: Vec::new(),
            str_table: IndexTable::new(),
            big_nats: Vec::new(),
            big_table: IndexTable::new(),
            big_hashes: Vec::new(),
            names: Vec::new(),
            name_hashes: Vec::new(),
            name_table: IndexTable::new(),
            levels: Vec::new(),
            level_flags: Vec::new(),
            level_hashes: Vec::new(),
            level_table: IndexTable::new(),
            exprs: Vec::new(),
            extra: Vec::new(),
            expr_table: IndexTable::new(),
            scratch_exprs: Vec::with_capacity(1024),
            scratch_extra: Vec::with_capacity(2048),
            scratch_table: GenIndexTable::new(),
            scratch_mode: false,
            peak_scratch_exprs: 0,
            total_exprs_pruned: 0,
            subst_expr_cache: crate::fastmap::GenMap::with_capacity(64),
            subst_pair_cache: crate::fastmap::GenMap::with_capacity(64),
        };
        let anon = arena.intern_name(NameNode::Anonymous);
        debug_assert_eq!(anon, NameId(0));
        let zero = arena.intern_level(LevelNode::Zero);
        debug_assert_eq!(zero, LevelId(0));
        arena
    }

    /// Switch expression allocation to the ephemeral `ScratchArena` (`bit 31 = 1`).
    #[inline(always)]
    pub fn enter_scratch(&mut self) -> bool {
        let prev = self.scratch_mode;
        self.scratch_mode = true;
        prev
    }

    /// Restore previous arena allocation tier (`perm` vs `scratch`).
    #[inline(always)]
    pub fn set_scratch_mode(&mut self, mode: bool) {
        self.scratch_mode = mode;
    }

    #[inline(always)]
    pub fn in_scratch_mode(&self) -> bool {
        self.scratch_mode
    }

    /// **Apoptosis**: O(1) wipe of all transient `ScratchArena` expressions (proof terms,
    /// WHNF reductions, FVar openings) while preserving backing Vec capacity (zero reallocs!).
    #[inline]
    pub fn apoptosis(&mut self) -> usize {
        let pruned = self.scratch_exprs.len();
        if pruned > self.peak_scratch_exprs {
            self.peak_scratch_exprs = pruned;
        }
        self.total_exprs_pruned += pruned as u64;
        self.scratch_exprs.clear();
        self.scratch_extra.clear();
        self.scratch_table.clear();
        pruned
    }

    pub fn rebuild_indices(&mut self) {
        self.big_table.clear();
        self.big_hashes.clear();
        for (i, n) in self.big_nats.iter().enumerate() {
            let hash = Self::hash_big(n);
            self.big_hashes.push(hash);
            // A decoded pool can contain duplicate values. Preserve the first
            // canonical ID without filling a probe chain with identical keys.
            if self.find_bignat(n, hash).is_none() {
                self.big_table
                    .insert(hash, i as u32, |j| self.big_hashes[j as usize]);
            }
        }
        self.str_table.clear();
        for i in 0..self.str_spans.len() {
            let (off, len) = self.str_spans[i];
            let h = hash_bytes(&self.str_bytes[off as usize..(off + len) as usize]);
            let str_bytes = &self.str_bytes;
            let str_spans = &self.str_spans;
            self.str_table.insert(h, i as u32, |idx| {
                let (o, l) = str_spans[idx as usize];
                hash_bytes(&str_bytes[o as usize..(o + l) as usize])
            });
        }
        self.name_table.clear();
        self.name_hashes.clear();
        for i in 0..self.names.len() {
            let h = Self::compute_name_hash(self.names[i]);
            self.name_hashes.push(h);
            let hashes = &self.name_hashes;
            self.name_table.insert(h, i as u32, |idx| hashes[idx as usize]);
        }
        self.level_table.clear();
        self.level_hashes.clear();
        self.level_flags.clear();
        for i in 0..self.levels.len() {
            let node = self.levels[i];
            let has_param = match node {
                LevelNode::Zero => false,
                LevelNode::Param(_) | LevelNode::ParamName(_) => true,
                LevelNode::Succ(u) => self.level_has_param(u),
                LevelNode::Max(u, v) | LevelNode::IMax(u, v) => {
                    self.level_has_param(u) || self.level_has_param(v)
                }
            };
            self.level_flags.push(has_param as u8);
            let h = Self::compute_level_hash(node);
            self.level_hashes.push(h);
            let hashes = &self.level_hashes;
            self.level_table.insert(h, i as u32, |idx| hashes[idx as usize]);
        }
        self.expr_table.clear();
        for i in 0..self.exprs.len() {
            // Recompute canonical flags, loose_bvars, and hash bottom-up from the validated DAG.
            // Never trust untrusted flags/hashes from serialized `.lbc` bytes!
            let e = self.exprs[i];
            let (flags, loose, h) = match e.tag {
                ExprTag::BVar => (
                    FLAG_IS_WHNF_LEAF,
                    e.a.saturating_add(1).min(u16::MAX as u32) as u16,
                    mix32(101, e.a),
                ),
                ExprTag::FVar => (FLAG_HAS_FVAR, 0, mix32(103, e.a)),
                ExprTag::Sort => (
                    FLAG_IS_WHNF_LEAF
                        | if self.level_has_param(LevelId(e.a)) {
                            FLAG_HAS_LEVEL_PARAM
                        } else {
                            0
                        },
                    0,
                    mix32(107, e.a),
                ),
                ExprTag::Const => {
                    let cid = e.a & 0x00ff_ffff;
                    let len = (e.a >> 24) as usize;
                    let mut hh = mix32(109, cid);
                    let mut has_lp = false;
                    if len > 0 {
                        let start = e.b as usize;
                        for &raw_l in &self.extra[start..start + len] {
                            hh = mix32(hh, raw_l);
                            if self.level_has_param(LevelId(raw_l)) {
                                has_lp = true;
                            }
                        }
                    }
                    (if has_lp { FLAG_HAS_LEVEL_PARAM } else { 0 }, 0, hh)
                }
                ExprTag::App => {
                    let fn_n = self.exprs[e.a as usize];
                    let arg_n = self.exprs[e.b as usize];
                    (
                        (fn_n.flags | arg_n.flags) & (FLAG_HAS_LEVEL_PARAM | FLAG_HAS_FVAR),
                        fn_n.loose_bvars.max(arg_n.loose_bvars),
                        mix32(mix32(113, e.a), e.b),
                    )
                }
                ExprTag::Lam => {
                    let start = e.b as usize;
                    let ty = self.extra[start];
                    let body = self.extra[start + 1];
                    let ty_n = self.exprs[ty as usize];
                    let bd_n = self.exprs[body as usize];
                    let bi = e.flags & 0b11;
                    (
                        FLAG_IS_WHNF_LEAF
                            | bi
                            | ((ty_n.flags | bd_n.flags) & (FLAG_HAS_LEVEL_PARAM | FLAG_HAS_FVAR)),
                        ty_n.loose_bvars.max(dec_loose_bvars(bd_n.loose_bvars)),
                        mix32(mix32(mix32(127, e.a), ty), mix32(body, bi as u32)),
                    )
                }
                ExprTag::Pi => {
                    let start = e.b as usize;
                    let ty = self.extra[start];
                    let body = self.extra[start + 1];
                    let ty_n = self.exprs[ty as usize];
                    let bd_n = self.exprs[body as usize];
                    let bi = e.flags & 0b11;
                    (
                        FLAG_IS_WHNF_LEAF
                            | bi
                            | ((ty_n.flags | bd_n.flags) & (FLAG_HAS_LEVEL_PARAM | FLAG_HAS_FVAR)),
                        ty_n.loose_bvars.max(dec_loose_bvars(bd_n.loose_bvars)),
                        mix32(mix32(mix32(131, e.a), ty), mix32(body, bi as u32)),
                    )
                }
                ExprTag::Let => {
                    let start = e.b as usize;
                    let ty = self.extra[start];
                    let val = self.extra[start + 1];
                    let body = self.extra[start + 2];
                    let ty_n = self.exprs[ty as usize];
                    let val_n = self.exprs[val as usize];
                    let bd_n = self.exprs[body as usize];
                    let nondep = (e.flags & FLAG_NONDEP) != 0;
                    (
                        (if nondep { FLAG_NONDEP } else { 0 })
                            | ((ty_n.flags | val_n.flags | bd_n.flags)
                                & (FLAG_HAS_LEVEL_PARAM | FLAG_HAS_FVAR)),
                        ty_n.loose_bvars
                            .max(val_n.loose_bvars)
                            .max(dec_loose_bvars(bd_n.loose_bvars)),
                        mix32(
                            mix32(mix32(137, e.a), ty),
                            mix32(val, mix32(body, nondep as u32)),
                        ),
                    )
                }
                ExprTag::LitNatSmall => (FLAG_IS_WHNF_LEAF, 0, mix32(mix32(139, e.a), e.b)),
                ExprTag::LitNatBig => (FLAG_IS_WHNF_LEAF, 0, mix32(149, e.a)),
                ExprTag::LitStr => (FLAG_IS_WHNF_LEAF, 0, mix32(151, e.a)),
                ExprTag::Proj => {
                    let start = e.b as usize;
                    let field_idx = self.extra[start];
                    let se = self.extra[start + 1];
                    let s_n = self.exprs[se as usize];
                    (
                        s_n.flags & (FLAG_HAS_LEVEL_PARAM | FLAG_HAS_FVAR),
                        s_n.loose_bvars,
                        mix32(mix32(157, e.a), mix32(field_idx, se)),
                    )
                }
            };
            self.exprs[i].flags = flags;
            self.exprs[i].loose_bvars = loose;
            self.exprs[i].hash = h;
            let exprs = &self.exprs;
            self.expr_table
                .insert(h, i as u32, |idx| exprs[idx as usize].hash);
        }
        self.scratch_exprs.clear();
        self.scratch_extra.clear();
        self.scratch_table.clear();
    }

    // ---- Strings ----

    pub fn intern_str(&mut self, s: &str) -> StrId {
        let bytes = s.as_bytes();
        let h = hash_bytes(bytes);
        if let Some(id) = self.str_table.find(h, |idx| {
            let (off, len) = self.str_spans[idx as usize];
            &self.str_bytes[off as usize..(off + len) as usize] == bytes
        }) {
            return StrId(id);
        }
        let off = self.str_bytes.len() as u32;
        let len = bytes.len() as u32;
        self.str_bytes.extend_from_slice(bytes);
        let id = self.str_spans.len() as u32;
        self.str_spans.push((off, len));
        let str_bytes = &self.str_bytes;
        let str_spans = &self.str_spans;
        self.str_table.insert(h, id, |idx| {
            let (o, l) = str_spans[idx as usize];
            hash_bytes(&str_bytes[o as usize..(o + l) as usize])
        });
        StrId(id)
    }

    #[inline]
    pub fn get_str(&self, id: StrId) -> &str {
        let (off, len) = self.str_spans[id.0 as usize];
        core::str::from_utf8(&self.str_bytes[off as usize..(off + len) as usize]).unwrap_or("")
    }

    pub fn lookup_str(&self, s: &str) -> Option<StrId> {
        let bytes = s.as_bytes();
        let h = hash_bytes(bytes);
        self.str_table
            .find(h, |idx| {
                let (off, len) = self.str_spans[idx as usize];
                &self.str_bytes[off as usize..(off + len) as usize] == bytes
            })
            .map(StrId)
    }

    pub fn lookup_name(&self, node: NameNode) -> Option<NameId> {
        let h = Self::compute_name_hash(node);
        self.name_table
            .find(h, |idx| self.names[idx as usize] == node)
            .map(NameId)
    }

    pub fn lookup_name_path(&self, dotted: &str) -> Option<NameId> {
        let mut cur = NameId(0);
        for seg in dotted.split('.') {
            if !seg.is_empty() {
                let sid = self.lookup_str(seg)?;
                cur = self.lookup_name(NameNode::Str { parent: cur, s: sid })?;
            }
        }
        Some(cur)
    }

    // ---- BigNat ----

    // Hash the complete value in four independent lanes. Hashes route the
    // lookup only. Colliding integers still require exact limb equality.
    fn hash_big(n: &BigNat) -> u32 {
        let mut buf = [0];
        let limbs = n.limbs_as_slice(&mut buf);
        let mut h = [0x123456789abcdefu64; 4];
        for (i, &x) in limbs.iter().enumerate() {
            let a = &mut h[i & 3];
            *a = (*a ^ x).rotate_left(23).wrapping_mul(0x9e3779b185ebca87);
        }
        let mut all = limbs.len() as u64;
        for a in h {
            all = (all ^ a).rotate_left(17).wrapping_mul(0x9e3779b185ebca87);
        }
        (all ^ (all >> 32)) as u32
    }

    fn find_bignat(&self, n: &BigNat, hash: u32) -> Option<u32> {
        self.big_table.find(hash, |i| {
            self.big_hashes[i as usize] == hash && &self.big_nats[i as usize] == n
        })
    }

    pub fn intern_bignat(&mut self, n: BigNat) -> BigNatId {
        let hash = Self::hash_big(&n);
        if let Some(i) = self.find_bignat(&n, hash) {
            return BigNatId(i);
        }
        let id = self.big_nats.len() as u32;
        self.big_nats.push(n);
        self.big_hashes.push(hash);
        self.big_table
            .insert(hash, id, |j| self.big_hashes[j as usize]);
        BigNatId(id)
    }

    #[inline]
    pub fn get_bignat(&self, id: BigNatId) -> &BigNat {
        &self.big_nats[id.0 as usize]
    }

    // ---- Names ----

    fn compute_name_hash(node: NameNode) -> u32 {
        match node {
            NameNode::Anonymous => 1723,
            NameNode::Str { parent, s } => mix32(mix32(1, parent.0), s.0),
            NameNode::Num { parent, n } => mix32(mix32(2, parent.0), (n ^ (n >> 32)) as u32),
            NameNode::BigNum { parent, n } => mix32(mix32(3, parent.0), n.0),
        }
    }

    pub fn intern_name(&mut self, node: NameNode) -> NameId {
        let h = Self::compute_name_hash(node);
        if let Some(id) = self.name_table.find(h, |idx| self.names[idx as usize] == node) {
            return NameId(id);
        }
        let id = self.names.len() as u32;
        self.names.push(node);
        self.name_hashes.push(h);
        let hashes = &self.name_hashes;
        self.name_table.insert(h, id, |idx| hashes[idx as usize]);
        NameId(id)
    }

    pub fn mk_name_str(&mut self, parent: NameId, s: &str) -> NameId {
        let sid = self.intern_str(s);
        self.intern_name(NameNode::Str { parent, s: sid })
    }

    pub fn mk_name_path(&mut self, dotted: &str) -> NameId {
        let mut cur = NameId(0);
        for seg in dotted.split('.') {
            if !seg.is_empty() {
                cur = self.mk_name_str(cur, seg);
            }
        }
        cur
    }

    pub fn format_name(&self, id: NameId) -> String {
        let mut parts = Vec::new();
        let mut cur = id;
        let mut guard = 0usize;
        while guard < 1024 {
            guard += 1;
            match self.names[cur.0 as usize] {
                NameNode::Anonymous => break,
                NameNode::Str { parent, s } => {
                    parts.push(String::from(self.get_str(s)));
                    cur = parent;
                }
                NameNode::Num { parent, n } => {
                    parts.push(alloc::format!("{n}"));
                    cur = parent;
                }
                NameNode::BigNum { parent, n } => {
                    parts.push(alloc::format!("{}", self.get_bignat(n)));
                    cur = parent;
                }
            }
        }
        parts.reverse();
        if parts.is_empty() {
            String::from("[anonymous]")
        } else {
            parts.join(".")
        }
    }

    // ---- Levels ----

    fn compute_level_hash(node: LevelNode) -> u32 {
        match node {
            LevelNode::Zero => 2221,
            LevelNode::Succ(u) => mix32(11, u.0),
            LevelNode::Max(u, v) => mix32(mix32(13, u.0), v.0),
            LevelNode::IMax(u, v) => mix32(mix32(17, u.0), v.0),
            LevelNode::Param(idx) => mix32(19, idx as u32),
            LevelNode::ParamName(n) => mix32(23, n.0),
        }
    }

    #[inline(always)]
    pub fn level_has_param(&self, id: LevelId) -> bool {
        self.level_flags.get(id.0 as usize).copied().unwrap_or(0) != 0
    }

    pub fn intern_level(&mut self, node: LevelNode) -> LevelId {
        let h = Self::compute_level_hash(node);
        if let Some(id) = self.level_table.find(h, |idx| self.levels[idx as usize] == node) {
            return LevelId(id);
        }
        let has_param = match node {
            LevelNode::Zero => false,
            LevelNode::Param(_) | LevelNode::ParamName(_) => true,
            LevelNode::Succ(u) => self.level_has_param(u),
            LevelNode::Max(u, v) | LevelNode::IMax(u, v) => {
                self.level_has_param(u) || self.level_has_param(v)
            }
        };
        let id = self.levels.len() as u32;
        self.levels.push(node);
        self.level_flags.push(has_param as u8);
        self.level_hashes.push(h);
        let hashes = &self.level_hashes;
        self.level_table.insert(h, id, |idx| hashes[idx as usize]);
        LevelId(id)
    }

    #[inline(always)]
    pub fn lvl_zero(&self) -> LevelId {
        LevelId(0)
    }

    pub fn lvl_succ(&mut self, u: LevelId) -> LevelId {
        self.intern_level(LevelNode::Succ(u))
    }

    pub fn level_is_nonzero(&self, l: LevelId) -> bool {
        match self.levels[l.0 as usize] {
            LevelNode::Zero | LevelNode::Param(_) | LevelNode::ParamName(_) => false,
            LevelNode::Succ(_) => true,
            LevelNode::Max(u, v) => self.level_is_nonzero(u) || self.level_is_nonzero(v),
            LevelNode::IMax(_, v) => self.level_is_nonzero(v),
        }
    }

    pub fn level_offset(&self, mut l: LevelId) -> (LevelId, u32) {
        let mut k = 0;
        while let LevelNode::Succ(inner) = self.levels[l.0 as usize] {
            k += 1;
            l = inner;
        }
        (l, k)
    }

    /// Smart constructors for inferred and instantiated levels. Decoders must
    /// instead preserve raw nodes until the kernel asks for a normal form.
    pub fn lvl_max(&mut self, u: LevelId, v: LevelId) -> LevelId {
        if u == v || v == LevelId(0) {
            return u;
        }
        if u == LevelId(0) {
            return v;
        }
        for (outer, inner) in [(v, u), (u, v)] {
            if let LevelNode::Max(a, b) = self.levels[outer.0 as usize]
                && (a == inner || b == inner)
            {
                return outer;
            }
        }
        let (a, i) = self.level_offset(u);
        let (b, j) = self.level_offset(v);
        if a == b {
            return if i > j { u } else { v };
        }
        self.intern_level(LevelNode::Max(u, v))
    }

    pub fn lvl_imax(&mut self, u: LevelId, v: LevelId) -> LevelId {
        if self.level_is_nonzero(v) {
            return self.lvl_max(u, v);
        }
        if v == LevelId(0)
            || u == LevelId(0)
            || u == v
            || matches!(self.levels[u.0 as usize], LevelNode::Succ(LevelId(0)))
        {
            return v;
        }
        self.intern_level(LevelNode::IMax(u, v))
    }

    pub fn lvl_param(&mut self, idx: u16) -> LevelId {
        self.intern_level(LevelNode::Param(idx))
    }

    pub fn format_level(&self, id: LevelId) -> String {
        match self.levels[id.0 as usize] {
            LevelNode::Zero => String::from("0"),
            LevelNode::Succ(u) => {
                let mut k = 1u32;
                let mut cur = u;
                while let LevelNode::Succ(inner) = self.levels[cur.0 as usize] {
                    k += 1;
                    cur = inner;
                }
                if cur == LevelId(0) {
                    alloc::format!("{k}")
                } else {
                    alloc::format!("{}+{k}", self.format_level(cur))
                }
            }
            LevelNode::Max(u, v) => {
                alloc::format!("max {} {}", self.format_level(u), self.format_level(v))
            }
            LevelNode::IMax(u, v) => {
                alloc::format!("imax {} {}", self.format_level(u), self.format_level(v))
            }
            LevelNode::Param(i) => alloc::format!("u_{i}"),
            LevelNode::ParamName(n) => self.format_name(n),
        }
    }

    // ---- Dual-Arena Expressions (Perm bit31=0 | Scratch bit31=1) ----

    #[inline]
    fn find_in_perm(&self, node: ExprNode, extra_payload: Option<&[u32]>) -> Option<ExprId> {
        let h = node.hash;
        self.expr_table
            .find(h, |idx| {
                let existing = self.exprs[idx as usize];
                if existing.tag != node.tag
                    || existing.flags != node.flags
                    || existing.hash != node.hash
                {
                    return false;
                }
                match extra_payload {
                    None => existing.a == node.a && existing.b == node.b,
                    Some(slice) => {
                        if existing.a != node.a {
                            return false;
                        }
                        let start = existing.b as usize;
                        self.extra.get(start..start + slice.len()) == Some(slice)
                    }
                }
            })
            .map(ExprId)
    }

    fn intern_expr_raw(
        &mut self,
        node: ExprNode,
        extra_payload: Option<&[u32]>,
        can_hit_perm: bool,
    ) -> ExprId {
        if !self.scratch_mode {
            // Strict directionality invariant: PermArena (bit 31 = 0) must NEVER reference ScratchArena (bit 31 = 1).
            debug_assert!(
                can_hit_perm || node.tag == ExprTag::FVar,
                "PermArena attempted to intern a node referencing a ScratchArena child (tag={:?})",
                node.tag
            );
            if let Some(id) = self.find_in_perm(node, extra_payload) {
                return id;
            }
            let mut final_node = node;
            if let Some(slice) = extra_payload {
                final_node.b = self.extra.len() as u32;
                self.extra.extend_from_slice(slice);
            }
            let id = self.exprs.len() as u32;
            self.exprs.push(final_node);
            let exprs = &self.exprs;
            self.expr_table
                .insert(final_node.hash, id, |idx| exprs[idx as usize].hash);
            return ExprId(id);
        }

        // In scratch mode: if no child references ScratchArena, try O(1) hit in PermArena first!
        // Preserves canonical pointer equality (`a == b`) with persistent terms and enables
        // crystallized `perm_whnf_cache` hits across declarations!
        if can_hit_perm
            && let Some(id) = self.find_in_perm(node, extra_payload) {
                return id;
            }

        let h = node.hash;
        if let Some(idx) = self.scratch_table.find_or_reserve(h, &self.scratch_exprs, |idx| {
            let existing = self.scratch_exprs[idx as usize];
            if existing.tag != node.tag
                || existing.flags != node.flags
                || existing.hash != node.hash
            {
                return false;
            }
            match extra_payload {
                None => existing.a == node.a && existing.b == node.b,
                Some(slice) => {
                    if existing.a != node.a {
                        return false;
                    }
                    let start = existing.b as usize;
                    self.scratch_extra.get(start..start + slice.len()) == Some(slice)
                }
            }
        }) {
            return ExprId::from_scratch(idx);
        }

        let mut final_node = node;
        if let Some(slice) = extra_payload {
            final_node.b = self.scratch_extra.len() as u32;
            self.scratch_extra.extend_from_slice(slice);
        }
        let idx = self.scratch_exprs.len() as u32;
        self.scratch_exprs.push(final_node);
        ExprId::from_scratch(idx)
    }

    #[inline(always)]
    pub fn expr_node(&self, id: ExprId) -> ExprNode {
        if id.is_scratch() {
            self.scratch_exprs[id.raw_index()]
        } else {
            self.exprs[id.0 as usize]
        }
    }

    // Most callers inspect just one tag. Inlining lets the optimizer omit
    // decoding the other variants. Keep the size-optimized WASM build small.
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    #[cfg_attr(target_arch = "wasm32", inline)]
    pub fn expr_kind(&self, id: ExprId) -> ExprKind<'_> {
        let (n, extra) = if id.is_scratch() {
            (
                self.scratch_exprs[id.raw_index()],
                self.scratch_extra.as_slice(),
            )
        } else {
            (self.exprs[id.0 as usize], self.extra.as_slice())
        };
        match n.tag {
            ExprTag::BVar => ExprKind::BVar(n.a),
            ExprTag::FVar => ExprKind::FVar(n.a),
            ExprTag::Sort => ExprKind::Sort(LevelId(n.a)),
            ExprTag::Const => {
                let len = (n.a >> 24) as usize;
                let cid = ConstId(n.a & 0x00ff_ffff);
                if len == 0 {
                    ExprKind::Const {
                        id: cid,
                        levels: &[],
                    }
                } else {
                    let start = n.b as usize;
                    let raw = &extra[start..start + len];
                    let levels = unsafe {
                        core::slice::from_raw_parts(raw.as_ptr() as *const LevelId, raw.len())
                    };
                    ExprKind::Const { id: cid, levels }
                }
            }
            ExprTag::App => ExprKind::App {
                fn_expr: ExprId(n.a),
                arg: ExprId(n.b),
            },
            ExprTag::Lam => {
                let start = n.b as usize;
                ExprKind::Lam {
                    binder_name: NameId(n.a),
                    binder_type: ExprId(extra[start]),
                    body: ExprId(extra[start + 1]),
                    binder_info: n.binder_info(),
                }
            }
            ExprTag::Pi => {
                let start = n.b as usize;
                ExprKind::Pi {
                    binder_name: NameId(n.a),
                    binder_type: ExprId(extra[start]),
                    body: ExprId(extra[start + 1]),
                    binder_info: n.binder_info(),
                }
            }
            ExprTag::Let => {
                let start = n.b as usize;
                ExprKind::Let {
                    decl_name: NameId(n.a),
                    ty: ExprId(extra[start]),
                    val: ExprId(extra[start + 1]),
                    body: ExprId(extra[start + 2]),
                    nondep: n.is_nondep(),
                }
            }
            ExprTag::LitNatSmall => ExprKind::LitNatSmall(((n.b as u64) << 32) | (n.a as u64)),
            ExprTag::LitNatBig => ExprKind::LitNatBig(BigNatId(n.a)),
            ExprTag::LitStr => ExprKind::LitStr(StrId(n.a)),
            ExprTag::Proj => {
                let start = n.b as usize;
                ExprKind::Proj {
                    type_id: ConstId(n.a),
                    field_idx: extra[start],
                    struct_expr: ExprId(extra[start + 1]),
                }
            }
        }
    }

    pub fn mk_bvar(&mut self, idx: u32) -> ExprId {
        let range = (idx.saturating_add(1)).min(u16::MAX as u32) as u16;
        let node = ExprNode {
            tag: ExprTag::BVar,
            flags: FLAG_IS_WHNF_LEAF,
            loose_bvars: range,
            hash: mix32(101, idx),
            a: idx,
            b: 0,
        };
        self.intern_expr_raw(node, None, true)
    }

    pub fn mk_fvar(&mut self, id: u32) -> ExprId {
        let node = ExprNode {
            tag: ExprTag::FVar,
            flags: FLAG_HAS_FVAR,
            loose_bvars: 0,
            hash: mix32(103, id),
            a: id,
            b: 0,
        };
        // FVars are strictly transient; never probe PermArena for them!
        self.intern_expr_raw(node, None, false)
    }

    pub fn mk_sort(&mut self, lvl: LevelId) -> ExprId {
        let flags = FLAG_IS_WHNF_LEAF
            | if self.level_has_param(lvl) {
                FLAG_HAS_LEVEL_PARAM
            } else {
                0
            };
        let node = ExprNode {
            tag: ExprTag::Sort,
            flags,
            loose_bvars: 0,
            hash: mix32(107, lvl.0),
            a: lvl.0,
            b: 0,
        };
        self.intern_expr_raw(node, None, true)
    }

    pub fn mk_const(&mut self, id: ConstId, levels: &[LevelId]) -> ExprId {
        debug_assert!(id.0 < (1 << 24));
        debug_assert!(levels.len() < 256);
        let mut h = mix32(109, id.0);
        let mut has_lp = false;
        for &l in levels {
            h = mix32(h, l.0);
            if self.level_has_param(l) {
                has_lp = true;
            }
        }
        let packed_a = ((levels.len() as u32) << 24) | (id.0 & 0x00ff_ffff);
        let node = ExprNode {
            tag: ExprTag::Const,
            flags: if has_lp { FLAG_HAS_LEVEL_PARAM } else { 0 },
            loose_bvars: 0,
            hash: h,
            a: packed_a,
            b: 0,
        };
        if levels.is_empty() {
            self.intern_expr_raw(node, None, true)
        } else {
            // SAFETY: `LevelId` is `#[repr(transparent)]` over `u32`.
            let raw = unsafe {
                core::slice::from_raw_parts(levels.as_ptr() as *const u32, levels.len())
            };
            self.intern_expr_raw(node, Some(raw), true)
        }
    }

    pub fn mk_app(&mut self, fn_expr: ExprId, arg: ExprId) -> ExprId {
        let fn_n = self.expr_node(fn_expr);
        let arg_n = self.expr_node(arg);
        let flags = (fn_n.flags | arg_n.flags) & (FLAG_HAS_LEVEL_PARAM | FLAG_HAS_FVAR);
        let loose = fn_n.loose_bvars.max(arg_n.loose_bvars);
        let node = ExprNode {
            tag: ExprTag::App,
            flags,
            loose_bvars: loose,
            hash: mix32(mix32(113, fn_expr.0), arg.0),
            a: fn_expr.0,
            b: arg.0,
        };
        let can_hit_perm = ((fn_expr.0 | arg.0) & SCRATCH_BIT) == 0;
        self.intern_expr_raw(node, None, can_hit_perm)
    }

    pub fn mk_lam(
        &mut self,
        binder_name: NameId,
        binder_type: ExprId,
        body: ExprId,
        binder_info: BinderInfo,
    ) -> ExprId {
        let ty_n = self.expr_node(binder_type);
        let bd_n = self.expr_node(body);
        let flags = FLAG_IS_WHNF_LEAF
            | (binder_info as u8)
            | ((ty_n.flags | bd_n.flags) & (FLAG_HAS_LEVEL_PARAM | FLAG_HAS_FVAR));
        let loose = ty_n.loose_bvars.max(dec_loose_bvars(bd_n.loose_bvars));
        let h = mix32(
            mix32(mix32(127, binder_name.0), binder_type.0),
            mix32(body.0, binder_info as u32),
        );
        let node = ExprNode {
            tag: ExprTag::Lam,
            flags,
            loose_bvars: loose,
            hash: h,
            a: binder_name.0,
            b: 0,
        };
        let can_hit_perm = ((binder_type.0 | body.0) & SCRATCH_BIT) == 0;
        self.intern_expr_raw(node, Some(&[binder_type.0, body.0]), can_hit_perm)
    }

    pub fn mk_pi(
        &mut self,
        binder_name: NameId,
        binder_type: ExprId,
        body: ExprId,
        binder_info: BinderInfo,
    ) -> ExprId {
        let ty_n = self.expr_node(binder_type);
        let bd_n = self.expr_node(body);
        let flags = FLAG_IS_WHNF_LEAF
            | (binder_info as u8)
            | ((ty_n.flags | bd_n.flags) & (FLAG_HAS_LEVEL_PARAM | FLAG_HAS_FVAR));
        let loose = ty_n.loose_bvars.max(dec_loose_bvars(bd_n.loose_bvars));
        let h = mix32(
            mix32(mix32(131, binder_name.0), binder_type.0),
            mix32(body.0, binder_info as u32),
        );
        let node = ExprNode {
            tag: ExprTag::Pi,
            flags,
            loose_bvars: loose,
            hash: h,
            a: binder_name.0,
            b: 0,
        };
        let can_hit_perm = ((binder_type.0 | body.0) & SCRATCH_BIT) == 0;
        self.intern_expr_raw(node, Some(&[binder_type.0, body.0]), can_hit_perm)
    }

    pub fn mk_let(
        &mut self,
        decl_name: NameId,
        ty: ExprId,
        val: ExprId,
        body: ExprId,
        nondep: bool,
    ) -> ExprId {
        let ty_n = self.expr_node(ty);
        let val_n = self.expr_node(val);
        let bd_n = self.expr_node(body);
        let flags = (if nondep { FLAG_NONDEP } else { 0 })
            | ((ty_n.flags | val_n.flags | bd_n.flags) & (FLAG_HAS_LEVEL_PARAM | FLAG_HAS_FVAR));
        let loose = ty_n
            .loose_bvars
            .max(val_n.loose_bvars)
            .max(dec_loose_bvars(bd_n.loose_bvars));
        let h = mix32(
            mix32(mix32(137, decl_name.0), ty.0),
            mix32(val.0, mix32(body.0, nondep as u32)),
        );
        let node = ExprNode {
            tag: ExprTag::Let,
            flags,
            loose_bvars: loose,
            hash: h,
            a: decl_name.0,
            b: 0,
        };
        let can_hit_perm = ((ty.0 | val.0 | body.0) & SCRATCH_BIT) == 0;
        self.intern_expr_raw(node, Some(&[ty.0, val.0, body.0]), can_hit_perm)
    }

    pub fn mk_lit_nat(&mut self, n: BigNat) -> ExprId {
        match n {
            BigNat::Small(v) => {
                let lo = v as u32;
                let hi = (v >> 32) as u32;
                let node = ExprNode {
                    tag: ExprTag::LitNatSmall,
                    flags: FLAG_IS_WHNF_LEAF,
                    loose_bvars: 0,
                    hash: mix32(mix32(139, lo), hi),
                    a: lo,
                    b: hi,
                };
                self.intern_expr_raw(node, None, true)
            }
            big => {
                let bid = self.intern_bignat(big);
                let node = ExprNode {
                    tag: ExprTag::LitNatBig,
                    flags: FLAG_IS_WHNF_LEAF,
                    loose_bvars: 0,
                    hash: mix32(149, bid.0),
                    a: bid.0,
                    b: 0,
                };
                self.intern_expr_raw(node, None, true)
            }
        }
    }

    pub fn mk_lit_str(&mut self, s: StrId) -> ExprId {
        let node = ExprNode {
            tag: ExprTag::LitStr,
            flags: FLAG_IS_WHNF_LEAF,
            loose_bvars: 0,
            hash: mix32(151, s.0),
            a: s.0,
            b: 0,
        };
        self.intern_expr_raw(node, None, true)
    }

    pub fn mk_proj(&mut self, type_id: ConstId, field_idx: u32, struct_expr: ExprId) -> ExprId {
        let s_n = self.expr_node(struct_expr);
        let flags = s_n.flags & (FLAG_HAS_LEVEL_PARAM | FLAG_HAS_FVAR);
        let node = ExprNode {
            tag: ExprTag::Proj,
            flags,
            loose_bvars: s_n.loose_bvars,
            hash: mix32(mix32(157, type_id.0), mix32(field_idx, struct_expr.0)),
            a: type_id.0,
            b: 0,
        };
        let can_hit_perm = !struct_expr.is_scratch();
        self.intern_expr_raw(node, Some(&[field_idx, struct_expr.0]), can_hit_perm)
    }
}

impl crate::fastmap::FastKey for ExprId {
    #[inline(always)]
    fn fast_hash(self) -> usize {
        self.0.fast_hash()
    }
}

impl crate::fastmap::FastKey for ConstId {
    #[inline(always)]
    fn fast_hash(self) -> usize {
        self.0.fast_hash()
    }
}

impl crate::fastmap::FastKey for NameId {
    #[inline(always)]
    fn fast_hash(self) -> usize {
        self.0.fast_hash()
    }
}

impl crate::fastmap::FastKey for (ExprId, ExprId) {
    #[inline(always)]
    fn fast_hash(self) -> usize {
        (self.0.0, self.1.0).fast_hash()
    }
}

impl crate::fastmap::FastKey for (ExprId, u32) {
    #[inline(always)]
    fn fast_hash(self) -> usize {
        (self.0.0, self.1).fast_hash()
    }
}

impl fmt::Display for ConstId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "#c{}", self.0)
    }
}

#[cfg(test)]
mod index_tests {
    use super::*;
    use crate::Bundle;

    #[test]
    fn scratch_indices_survive_growth_reuse_and_generation_wrap() {
        let mut a = Arena::new();
        let perm = a.mk_sort(LevelId(0));
        a.enter_scratch();
        for pass in 0..3 {
            // Grow past the prefix retained by clear. The next pass grows
            // within that same allocation and must stamp the triggering entry too.
            let offset = pass * 30_000;
            for i in 0..30_000 {
                let id = a.mk_fvar(offset + i);
                assert_eq!(id, ExprId::from_scratch(i));
                assert_eq!(a.mk_fvar(offset + i), id);
            }
            for i in (0..30_000).rev() {
                assert_eq!(a.mk_fvar(offset + i), ExprId::from_scratch(i));
            }
            assert_eq!(a.mk_sort(LevelId(0)), perm);
            if pass == 1 {
                a.scratch_table.generation = GenIndexTable::GEN_MASK;
            }
            assert_eq!(a.apoptosis(), 30_000);
            if pass == 1 {
                assert_eq!(a.scratch_table.generation, 1);
            }
        }
    }

    #[test]
    fn scratch_hash_collision_still_checks_the_payload() {
        let mut a = Arena::new();
        a.enter_scratch();
        let ty = a.mk_sort(LevelId(0));
        let x = a.mk_fvar(1);
        let y = a.mk_fvar(2);
        let make = |a: &mut Arena, body| a.mk_lam(NameId(0), ty, body, BinderInfo::Default);
        let first = make(&mut a, x);
        let mut node = a.expr_node(first);
        node.b = 0;
        let second = a.intern_expr_raw(node, Some(&[ty.0, y.0]), false);
        assert_ne!(first, second);
        assert_eq!(make(&mut a, x), first);
        assert_eq!(a.intern_expr_raw(node, Some(&[ty.0, y.0]), false), second);
    }

    #[test]
    fn equal_fingerprints_keep_distinct_values() {
        let mut arena = Arena::new();
        let x = BigNat::from_u64(41_731);
        let y = BigNat::from_u64(117_977);
        assert_eq!(Arena::hash_big(&x), Arena::hash_big(&y));
        let a = arena.intern_bignat(x.clone());
        let b = arena.intern_bignat(y.clone());
        assert_ne!(a, b);
        assert_eq!(arena.intern_bignat(x), a);
        assert_eq!(arena.intern_bignat(y), b);
    }

    #[test]
    fn big_nat_ids_survive_growth_and_bundle_decode() {
        let mut bundle = Bundle::new();
        let entries: Vec<_> = (0..1024u64)
            .map(|i| {
                let n = BigNat::from_limbs(alloc::vec![i, u64::MAX, i]);
                let id = bundle.arena.intern_bignat(n.clone());
                (id, n)
            })
            .collect();
        bundle.arena.big_nats.push(entries[0].1.clone());
        let mut loaded = Bundle::decode(&bundle.encode()).unwrap();
        assert_eq!(loaded.arena.big_table.len, entries.len());
        for (id, n) in entries {
            assert_eq!(bundle.arena.intern_bignat(n.clone()), id);
            assert_eq!(loaded.arena.intern_bignat(n), id);
        }
    }
}
