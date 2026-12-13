use std::collections::HashMap;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(transparent)]
pub struct ConstId(pub u32);

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(transparent)]
pub struct ExprId(pub u32);

#[repr(u8)]
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum ExprTag {
    BVar = 0,      // a = idx
    FVar = 1,      // a = fvar_id
    Sort = 2,      // a = level_id
    Const = 3,     // a = ConstId, b = level_off, c = level_len
    App = 4,       // a = fn_expr, b = arg_expr
    Lam = 5,       // a = ty_expr, b = body_expr, c = binder_info
    Pi = 6,        // a = ty_expr, b = body_expr, c = binder_info
    Let = 7,       // a = ty_expr, b = val_expr, c = body_expr
    Proj = 8,      // a = struct_const_id, b = proj_idx, c = struct_expr
    LitNat = 9,    // a = lo, b = hi
    LitStr = 10,   // a = str_id (lossless real `.olean` string literal node)
    LitNatBig = 11,// a = bignat_id (lossless real `.olean` >64-bit literal node)
}

impl ExprTag {
    #[allow(dead_code)]
    pub const COUNT: usize = 10;

    /// Baseline `.lbc` wire encoding size (tag + payload) for MDL byte accounting.
    #[inline]
    pub const fn wire_bytes(tag: u8) -> u32 {
        match tag {
            0 => 3,  // BVar: tag(1) + idx(2)
            1 => 5,  // FVar: tag(1) + id(4)
            2 => 3,  // Sort: tag(1) + lvl(2)
            3 => 7,  // Const: tag(1) + cid(4) + lvl_slice(2)
            4 => 9,  // App: tag(1) + fn(4) + arg(4)
            5 => 10, // Lam: tag(1) + ty(4) + body(4) + binfo(1)
            6 => 10, // Pi:  tag(1) + ty(4) + body(4) + binfo(1)
            7 => 13, // Let: tag(1) + ty(4) + val(4) + body(4)
            8 => 11, // Proj: tag(1) + cid(4) + idx(2) + struct(4)
            9 => 5,  // LitNat: tag(1) + val(4)
            10 => 5, // LitStr: tag(1) + str_id(4)
            11 => 5, // LitNatBig: tag(1) + bignat_id(4)
            _ => 9,
        }
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
#[repr(C)]
pub struct ExprNode {
    pub tag: u8,
    pub flags: u8,
    pub loose_bvar_range: u16,
    pub a: u32,
    pub b: u32,
    pub c: u32,
}

const _: () = assert!(core::mem::size_of::<ExprNode>() == 16);

impl ExprNode {
    #[inline]
    pub fn children(&self, out: &mut [ExprId; 3]) -> usize {
        match self.tag {
            4 | 5 | 6 => {
                out[0] = ExprId(self.a);
                out[1] = ExprId(self.b);
                2
            }
            7 => {
                out[0] = ExprId(self.a);
                out[1] = ExprId(self.b);
                out[2] = ExprId(self.c);
                3
            }
            8 => {
                out[0] = ExprId(self.c);
                1
            }
            _ => 0,
        }
    }
}

/// Hash-consed expression arena used during offline profiling & round-trip certification.
#[derive(Default)]
pub struct ProfileArena {
    pub nodes: Vec<ExprNode>,
    intern_map: HashMap<ExprNode, ExprId>,
    pub const_names: Vec<String>,
    level_pool: Vec<u32>,
    level_slices: HashMap<Vec<u32>, (u32, u32)>,
}

impl ProfileArena {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn add_const_name(&mut self, name: impl Into<String>) -> ConstId {
        let id = ConstId(self.const_names.len() as u32);
        self.const_names.push(name.into());
        id
    }

    pub fn ensure_const_name(&mut self, id: ConstId, name: String) {
        let idx = id.0 as usize;
        if self.const_names.len() <= idx {
            self.const_names.resize_with(idx + 1, String::new);
        }
        if self.const_names[idx].is_empty() {
            self.const_names[idx] = name;
        }
    }

    pub fn const_name(&self, id: ConstId) -> &str {
        self.const_names
            .get(id.0 as usize)
            .map(String::as_str)
            .filter(|s| !s.is_empty())
            .unwrap_or("?")
    }

    /// Interns a universe-level argument list to a canonical `(lvl_off, lvl_len)` pair so
    /// identical polymorphic constant instantiations (e.g. `Eq.{1}`, `List.cons.{0}`) unify
    /// across all modules while preserving exact round-trip `mk_const(cid, lvl_off, lvl_len)`.
    pub fn intern_levels(&mut self, levels: &[lbc_isa::LevelId]) -> (u32, u32) {
        if levels.is_empty() {
            return (0, 0);
        }
        let key: Vec<u32> = levels.iter().map(|l| l.0).collect();
        if let Some(&span) = self.level_slices.get(&key) {
            return span;
        }
        let off = self.level_pool.len() as u32;
        let len = key.len() as u32;
        self.level_pool.extend_from_slice(&key);
        self.level_slices.insert(key, (off, len));
        (off, len)
    }

    pub fn intern(&mut self, node: ExprNode) -> ExprId {
        if let Some(&id) = self.intern_map.get(&node) {
            return id;
        }
        let id = ExprId(self.nodes.len() as u32);
        self.nodes.push(node);
        self.intern_map.insert(node, id);
        id
    }

    #[inline]
    pub fn node(&self, id: ExprId) -> ExprNode {
        self.nodes[id.0 as usize]
    }

    pub fn mk_bvar(&mut self, idx: u32) -> ExprId {
        self.intern(ExprNode {
            tag: ExprTag::BVar as u8,
            flags: 1,
            loose_bvar_range: (idx.saturating_add(1)).min(u16::MAX as u32) as u16,
            a: idx,
            b: 0,
            c: 0,
        })
    }

    pub fn mk_fvar(&mut self, id: u32) -> ExprId {
        self.intern(ExprNode {
            tag: ExprTag::FVar as u8,
            flags: 2,
            loose_bvar_range: 0,
            a: id,
            b: 0,
            c: 0,
        })
    }

    pub fn mk_sort(&mut self, lvl_id: u32) -> ExprId {
        self.intern(ExprNode {
            tag: ExprTag::Sort as u8,
            flags: 0,
            loose_bvar_range: 0,
            a: lvl_id,
            b: 0,
            c: 0,
        })
    }

    pub fn mk_const(&mut self, cid: ConstId, lvl_off: u32, lvl_len: u32) -> ExprId {
        self.intern(ExprNode {
            tag: ExprTag::Const as u8,
            flags: 0,
            loose_bvar_range: 0,
            a: cid.0,
            b: lvl_off,
            c: lvl_len,
        })
    }

    pub fn mk_lit_nat(&mut self, val: u64) -> ExprId {
        self.intern(ExprNode {
            tag: ExprTag::LitNat as u8,
            flags: 0,
            loose_bvar_range: 0,
            a: val as u32,
            b: (val >> 32) as u32,
            c: 0,
        })
    }

    pub fn mk_lit_str(&mut self, str_id: u32) -> ExprId {
        self.intern(ExprNode {
            tag: ExprTag::LitStr as u8,
            flags: 0,
            loose_bvar_range: 0,
            a: str_id,
            b: 0,
            c: 0,
        })
    }

    pub fn mk_lit_bignat(&mut self, bignat_id: u32) -> ExprId {
        self.intern(ExprNode {
            tag: ExprTag::LitNatBig as u8,
            flags: 0,
            loose_bvar_range: 0,
            a: bignat_id,
            b: 0,
            c: 0,
        })
    }

    pub fn mk_app(&mut self, f: ExprId, a: ExprId) -> ExprId {
        let nf = self.node(f);
        let na = self.node(a);
        self.intern(ExprNode {
            tag: ExprTag::App as u8,
            flags: nf.flags | na.flags,
            loose_bvar_range: nf.loose_bvar_range.max(na.loose_bvar_range),
            a: f.0,
            b: a.0,
            c: 0,
        })
    }

    pub fn mk_binder(&mut self, tag: ExprTag, ty: ExprId, body: ExprId, binfo: u32) -> ExprId {
        let nt = self.node(ty);
        let nb = self.node(body);
        let dec = if nb.loose_bvar_range == u16::MAX {
            u16::MAX
        } else {
            nb.loose_bvar_range.saturating_sub(1)
        };
        let r = nt.loose_bvar_range.max(dec);
        self.intern(ExprNode {
            tag: tag as u8,
            flags: nt.flags | nb.flags,
            loose_bvar_range: r,
            a: ty.0,
            b: body.0,
            c: binfo,
        })
    }

    pub fn mk_let(&mut self, ty: ExprId, val: ExprId, body: ExprId) -> ExprId {
        let nt = self.node(ty);
        let nv = self.node(val);
        let nb = self.node(body);
        let dec = if nb.loose_bvar_range == u16::MAX {
            u16::MAX
        } else {
            nb.loose_bvar_range.saturating_sub(1)
        };
        let r = nt.loose_bvar_range.max(nv.loose_bvar_range).max(dec);
        self.intern(ExprNode {
            tag: ExprTag::Let as u8,
            flags: nt.flags | nv.flags | nb.flags,
            loose_bvar_range: r,
            a: ty.0,
            b: val.0,
            c: body.0,
        })
    }

    pub fn mk_proj(&mut self, cid: ConstId, idx: u32, s: ExprId) -> ExprId {
        let ns = self.node(s);
        self.intern(ExprNode {
            tag: ExprTag::Proj as u8,
            flags: ns.flags,
            loose_bvar_range: ns.loose_bvar_range,
            a: cid.0,
            b: idx,
            c: s.0,
        })
    }

    /// Computes exact in-degree (DAG reference count) for every node in the arena.
    /// Critical for honest DAG-aware MDL: shared interior nodes (`refcount > 1`) cannot
    /// be deleted when a single parent collapses into a macro.
    pub fn compute_refcounts(&self, roots: &[ExprId]) -> Vec<u32> {
        let mut rc = vec![0u32; self.nodes.len()];
        for &r in roots {
            rc[r.0 as usize] = rc[r.0 as usize].saturating_add(1);
        }
        let mut ch = [ExprId(0); 3];
        for n in &self.nodes {
            let k = n.children(&mut ch);
            for &c in &ch[..k] {
                rc[c.0 as usize] = rc[c.0 as usize].saturating_add(1);
            }
        }
        rc
    }
}

/// Structural observations gathered while translating one live pre-apoptosis declaration
/// from `lbc_isa::Arena` (`PermArena` + `ScratchArena`) into `ProfileArena`.
#[derive(Copy, Clone, Default, Debug)]
pub struct DeclIngestFeatures {
    pub has_lit_str: bool,
    pub has_proj: bool,
    pub touches_bitvec_or_sint64: bool,
}

/// Zero-overhead streaming bridge from `lbc_isa::Arena` (`PermArena` bit31=0 + `ScratchArena` bit31=1)
/// into `ProfileArena`. Persistent `PermArena` nodes are translated at most once across the entire
/// `.olean` module stream, while transient `ScratchArena` proof-body nodes use a generation-stamped
/// O(1)-reset table matching `Arena::apoptosis()`.
pub struct OleanBridge {
    perm_vals: Vec<ExprId>,
    perm_seen: Vec<bool>,
    scratch_vals: Vec<ExprId>,
    scratch_stamps: Vec<u32>,
    scratch_generation: u32,
    pub tag_frequencies: [u64; 12],
}

impl Default for OleanBridge {
    fn default() -> Self {
        Self::new()
    }
}

impl OleanBridge {
    pub fn new() -> Self {
        Self {
            perm_vals: Vec::with_capacity(65_536),
            perm_seen: Vec::with_capacity(65_536),
            scratch_vals: Vec::with_capacity(8_192),
            scratch_stamps: Vec::with_capacity(8_192),
            scratch_generation: 1,
            tag_frequencies: [0; 12],
        }
    }

    #[inline]
    fn reset_scratch_generation(&mut self) {
        self.scratch_generation = self.scratch_generation.wrapping_add(1);
        if self.scratch_generation == 0 {
            self.scratch_stamps.fill(0);
            self.scratch_generation = 1;
        }
    }

    pub fn ingest_decl(
        &mut self,
        dst: &mut ProfileArena,
        src: &lbc_isa::Arena,
        decl: &lbc_isa::ConstantInfo,
        roots: &mut Vec<ExprId>,
    ) -> DeclIngestFeatures {
        let hdr = decl.header();
        let decl_name = src.format_name(hdr.name);
        let mut feats = DeclIngestFeatures {
            has_lit_str: false,
            has_proj: false,
            touches_bitvec_or_sint64: is_int64_or_bitvec_name(&decl_name),
        };
        dst.ensure_const_name(ConstId(hdr.id.0), decl_name);

        let ty_id = self.translate_expr(dst, src, hdr.ty, &mut feats);
        roots.push(ty_id);

        match decl {
            lbc_isa::ConstantInfo::Def(v) => {
                let body_id = self.translate_expr(dst, src, v.value, &mut feats);
                roots.push(body_id);
            }
            lbc_isa::ConstantInfo::Thm(v) => {
                let body_id = self.translate_expr(dst, src, v.value, &mut feats);
                roots.push(body_id);
            }
            lbc_isa::ConstantInfo::Opaque(v) => {
                let body_id = self.translate_expr(dst, src, v.value, &mut feats);
                roots.push(body_id);
            }
            lbc_isa::ConstantInfo::Rec(v) => {
                for r in &v.rules {
                    let rhs_id = self.translate_expr(dst, src, r.rhs, &mut feats);
                    roots.push(rhs_id);
                }
            }
            _ => {}
        }

        // Match OleanStreamSession's per-declaration apoptosis cycle.
        self.reset_scratch_generation();
        feats
    }

    fn translate_expr(
        &mut self,
        dst: &mut ProfileArena,
        src: &lbc_isa::Arena,
        id: lbc_isa::ExprId,
        feats: &mut DeclIngestFeatures,
    ) -> ExprId {
        let is_scratch = id.is_scratch();
        let raw_idx = id.raw_index();
        if is_scratch {
            if raw_idx < self.scratch_stamps.len()
                && self.scratch_stamps[raw_idx] == self.scratch_generation
            {
                let cached = self.scratch_vals[raw_idx];
                self.observe_cached_features(dst, cached, feats);
                return cached;
            }
        } else if raw_idx < self.perm_seen.len() && self.perm_seen[raw_idx] {
            let cached = self.perm_vals[raw_idx];
            self.observe_cached_features(dst, cached, feats);
            return cached;
        }

        let mapped = match src.expr_kind(id) {
            lbc_isa::ExprKind::BVar(idx) => {
                self.tag_frequencies[ExprTag::BVar as usize] += 1;
                dst.mk_bvar(idx)
            }
            lbc_isa::ExprKind::FVar(fid) => {
                self.tag_frequencies[ExprTag::FVar as usize] += 1;
                dst.mk_fvar(fid)
            }
            lbc_isa::ExprKind::Sort(lvl) => {
                self.tag_frequencies[ExprTag::Sort as usize] += 1;
                dst.mk_sort(lvl.0)
            }
            lbc_isa::ExprKind::Const { id: cid, levels } => {
                self.tag_frequencies[ExprTag::Const as usize] += 1;
                let cname = dst.const_name(ConstId(cid.0));
                if is_int64_or_bitvec_name(cname) {
                    feats.touches_bitvec_or_sint64 = true;
                }
                let (lo, ll) = dst.intern_levels(levels);
                dst.mk_const(ConstId(cid.0), lo, ll)
            }
            lbc_isa::ExprKind::App { fn_expr, arg } => {
                let f = self.translate_expr(dst, src, fn_expr, feats);
                let a = self.translate_expr(dst, src, arg, feats);
                self.tag_frequencies[ExprTag::App as usize] += 1;
                dst.mk_app(f, a)
            }
            lbc_isa::ExprKind::Lam {
                binder_type,
                body,
                binder_info,
                ..
            } => {
                let ty = self.translate_expr(dst, src, binder_type, feats);
                let bd = self.translate_expr(dst, src, body, feats);
                self.tag_frequencies[ExprTag::Lam as usize] += 1;
                dst.mk_binder(ExprTag::Lam, ty, bd, binder_info as u32)
            }
            lbc_isa::ExprKind::Pi {
                binder_type,
                body,
                binder_info,
                ..
            } => {
                let ty = self.translate_expr(dst, src, binder_type, feats);
                let bd = self.translate_expr(dst, src, body, feats);
                self.tag_frequencies[ExprTag::Pi as usize] += 1;
                dst.mk_binder(ExprTag::Pi, ty, bd, binder_info as u32)
            }
            lbc_isa::ExprKind::Let { ty, val, body, .. } => {
                let t = self.translate_expr(dst, src, ty, feats);
                let v = self.translate_expr(dst, src, val, feats);
                let b = self.translate_expr(dst, src, body, feats);
                self.tag_frequencies[ExprTag::Let as usize] += 1;
                dst.mk_let(t, v, b)
            }
            lbc_isa::ExprKind::Proj {
                type_id,
                field_idx,
                struct_expr,
            } => {
                feats.has_proj = true;
                let s = self.translate_expr(dst, src, struct_expr, feats);
                self.tag_frequencies[ExprTag::Proj as usize] += 1;
                dst.mk_proj(ConstId(type_id.0), field_idx, s)
            }
            lbc_isa::ExprKind::LitNatSmall(v) => {
                self.tag_frequencies[ExprTag::LitNat as usize] += 1;
                dst.mk_lit_nat(v)
            }
            lbc_isa::ExprKind::LitNatBig(bid) => {
                self.tag_frequencies[ExprTag::LitNatBig as usize] += 1;
                dst.mk_lit_bignat(bid.0)
            }
            lbc_isa::ExprKind::LitStr(sid) => {
                feats.has_lit_str = true;
                self.tag_frequencies[ExprTag::LitStr as usize] += 1;
                dst.mk_lit_str(sid.0)
            }
        };

        if is_scratch {
            if self.scratch_stamps.len() <= raw_idx {
                self.scratch_stamps.resize(raw_idx + 1, 0);
                self.scratch_vals.resize(raw_idx + 1, ExprId(0));
            }
            self.scratch_stamps[raw_idx] = self.scratch_generation;
            self.scratch_vals[raw_idx] = mapped;
        } else {
            if self.perm_seen.len() <= raw_idx {
                self.perm_seen.resize(raw_idx + 1, false);
                self.perm_vals.resize(raw_idx + 1, ExprId(0));
            }
            self.perm_seen[raw_idx] = true;
            self.perm_vals[raw_idx] = mapped;
        }
        mapped
    }

    #[inline]
    fn observe_cached_features(
        &self,
        dst: &ProfileArena,
        id: ExprId,
        feats: &mut DeclIngestFeatures,
    ) {
        let n = dst.node(id);
        if n.tag == ExprTag::LitStr as u8 {
            feats.has_lit_str = true;
        } else if n.tag == ExprTag::Proj as u8 {
            feats.has_proj = true;
        } else if n.tag == ExprTag::Const as u8
            && is_int64_or_bitvec_name(dst.const_name(ConstId(n.a)))
        {
            feats.touches_bitvec_or_sint64 = true;
        }
    }
}

#[inline]
fn is_int64_or_bitvec_name(s: &str) -> bool {
    s.starts_with("Int64.")
        || s.starts_with("UInt64.")
        || s.starts_with("USize.")
        || s.starts_with("ISize.")
        || s.starts_with("BitVec.")
}
