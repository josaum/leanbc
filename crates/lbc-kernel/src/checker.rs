use crate::adaptive::{AdaptiveCtrl, AdaptiveMetrics};
use crate::error::{KernelError, diagnostic_name};
use crate::inductive::{self, unwind_app};
use crate::level;
use alloc::string::String;
use alloc::vec::Vec;
use lbc_isa::{
    Arena, BigNat, BinderInfo, Bundle, CM_IS_STRUCT_IND, CM_KIND_DEF, CM_KIND_MASK, ConstId,
    ConstMetaTable, ConstantInfo, DefinitionSafety, ExprId, ExprKind, ExprTag, GenMap, GenSet,
    LevelId, LevelNode, NameId, QuotKind, QuotVal, RecursorVal, ReducibilityHints, meta_hints,
};
use lbc_vm::{
    KRuleHook, Vm, VmCaches, VmConfig, VmError, VmStats, WellKnown, abstract_fvars,
    inst_expr_levels, instantiate_bvars_rev, instantiate_one, recompile_trusted_bytecode,
    replace_fvar,
};

#[derive(Copy, Clone, Debug)]
pub struct VerifyOptions {
    pub fuel_per_decl: u64,
    pub check_unsafe: bool,
}

impl Default for VerifyOptions {
    fn default() -> Self {
        Self {
            fuel_per_decl: 50_000_000,
            check_unsafe: true,
        }
    }
}

#[derive(Clone, Default, Debug)]
pub struct VerifyReport {
    pub decls_verified: usize,
    pub axioms_used: Vec<String>,
    pub vm_stats: VmStats,
    pub adaptive_metrics: AdaptiveMetrics,
}

#[derive(Copy, Clone, Debug)]
struct LocalDecl {
    id: u32,
    ty: ExprId,
    val: Option<ExprId>,
}

enum EqualityStep {
    Done(bool),
    CompareArgs {
        left: ExprId,
        right: ExprId,
        a: ExprId,
        b: ExprId,
    },
}

/// Long-lived, zero-reallocation kernel scratch state reused across an entire stream of
/// declarations. Clearing ephemeral caches between declarations takes ~3 ns (O(1) generation bump)
/// while keeping crystallized `perm_whnf` warm until `AdaptiveCtrl` melts it.
#[derive(Clone, Debug)]
pub struct KernelScratch {
    lctx: Vec<LocalDecl>,
    next_fvar: u32,
    eq_locals: GenMap<(ExprId, u32), u32>,
    infer_cache: GenMap<ExprId, ExprId>,
    /// Separate `infer_only = true` cache (mirrors Lean 4 `m_infer_type_cache[1]`).
    /// Never leaks into `infer_cache` so unchecked inference cannot bypass full checking.
    infer_only_cache: GenMap<ExprId, ExprId>,
    /// `0` = false, `1` = true.
    defeq_cache: GenMap<(ExprId, ExprId), u8>,
    wf_seen: GenSet<ExprId>,
    wf_stack: Vec<ExprId>,
    pub vm_caches: VmCaches,
    pub vm_stats: VmStats,
    pub adaptive: AdaptiveCtrl,
}

impl Default for KernelScratch {
    fn default() -> Self {
        Self::new()
    }
}

impl KernelScratch {
    pub fn new() -> Self {
        Self {
            lctx: Vec::with_capacity(64),
            next_fvar: 1,
            eq_locals: GenMap::placeholder(),
            infer_cache: GenMap::with_capacity(1024),
            infer_only_cache: GenMap::with_capacity(1024),
            defeq_cache: GenMap::with_capacity(1024),
            wf_seen: GenSet::with_capacity(128),
            wf_stack: Vec::with_capacity(64),
            vm_caches: VmCaches::new(),
            vm_stats: VmStats::default(),
            adaptive: AdaptiveCtrl::new(),
        }
    }

    /// Find unseen prerequisites before type checking an arbitrary-order declaration.
    /// States are 0 (unseen), 1 (visiting) and 2 (verified). This is only a scheduling
    /// hint. The kernel still checks visibility, including back edges and self references.
    pub fn collect_pending_refs(
        &mut self,
        arena: &Arena,
        decl: &ConstantInfo,
        state: &[u8],
        pending: &mut Vec<usize>,
    ) {
        pending.clear();
        if decl.is_unsafe() {
            return;
        }
        self.wf_stack.clear();
        match decl {
            ConstantInfo::Def(v) => self.wf_stack.push(v.value),
            ConstantInfo::Thm(v) => self.wf_stack.push(v.value),
            ConstantInfo::Opaque(v) => self.wf_stack.push(v.value),
            ConstantInfo::Axiom(_) | ConstantInfo::Quot(_) => {}
            // Mutual inductives and recursors have their own visibility rules.
            ConstantInfo::Induct(_) | ConstantInfo::Ctor(_) | ConstantInfo::Rec(_) => return,
        }
        self.wf_stack.push(decl.header().ty);
        self.wf_seen.clear();
        crate::analysis::visit_constants(arena, &mut self.wf_stack, &mut self.wf_seen, |id| {
            let idx = id.0 as usize;
            if state.get(idx) == Some(&0) {
                pending.push(idx);
            }
        });
        // One constant may appear with many different universe arguments.
        pending.sort_unstable();
        pending.dedup();
    }

    /// Reset ephemeral state and release the bounded arithmetic window.
    /// Keep `perm_whnf` and `CoUnfoldTable` alive across declarations.
    #[inline(always)]
    pub fn reset_for_decl(&mut self) {
        self.lctx.clear();
        self.next_fvar = 1;
        self.eq_locals.clear();
        self.infer_cache.clear();
        self.infer_only_cache.clear();
        self.defeq_cache.clear();
        self.vm_caches.clear_ephemeral();
    }

    /// Force an O(1) melt of the crystallized `perm_whnf` cache (e.g. when a cross-module
    /// override replaces a previously stubbed constant).
    #[inline(always)]
    pub fn melt_perm_cache(&mut self) {
        self.vm_caches.melt_perm();
    }
}

/// Core Lean-4-compatible CIC Typechecker backed by `lbc-vm` with **zero hot-path cloning**,
/// **zero hot-path string formatting**, **bit-31 dual-arena apoptosis**, and **Holland-schema dispatch**.
pub struct TypeChecker<'a, 's> {
    pub arena: &'a mut Arena,
    pub decls: &'a [ConstantInfo],
    pub meta: &'a ConstMetaTable,
    pub code: &'a [u32],
    pub wk: &'a WellKnown,
    scratch: &'s mut KernelScratch,
    current_const_id: ConstId,
    current_is_safe: bool,
    allow_forward_unsafe: bool,
    pub(crate) visible_limit: usize,
    pub(crate) verified_bitmap: Option<&'a [u64]>,
    pub(crate) allowed_mutual: Option<&'a [ConstId]>,
    pub(crate) allow_self_rec: Option<ConstId>,
    current_name_id: NameId,
    fuel: u64,
    depth: u32,
    eta_depth: u16,
}

/// Dedicated re-entrancy cap for K-reduction and structure-eta callbacks, decoupled from the
/// enclosing binder/typechecking telescope depth so deep Mathlib telescopes never suppress eta.
const MAX_ETA_DEPTH: u16 = 16;

/// Zero-clone, zero-allocation adapter hooking `TypeChecker` directly into `lbc-vm`'s K-rule
/// and structure-eta callbacks using `GenMap::placeholder()` swaps.
struct KernelKHook<'b, 'a> {
    current_const_id: ConstId,
    decls: &'a [ConstantInfo],
    meta: &'a ConstMetaTable,
    code: &'a [u32],
    wk: &'a WellKnown,
    lctx: &'b mut Vec<LocalDecl>,
    next_fvar: &'b mut u32,
    infer_cache: &'b mut GenMap<ExprId, ExprId>,
    infer_only_cache: &'b mut GenMap<ExprId, ExprId>,
    defeq_cache: &'b mut GenMap<(ExprId, ExprId), u8>,
    adaptive: &'b mut AdaptiveCtrl,
    vm_stats: &'b mut VmStats,
    visible_limit: usize,
    verified_bitmap: Option<&'a [u64]>,
    allow_forward_unsafe: bool,
    allowed_mutual: Option<&'a [ConstId]>,
    allow_self_rec: Option<ConstId>,
    fuel: u64,
    depth: u32,
    eta_depth: u16,
}

impl<'b, 'a> KRuleHook for KernelKHook<'b, 'a> {
    #[inline]
    fn lookup_let_fvar(&self, fvar_id: u32) -> Option<ExprId> {
        self.lctx
            .iter()
            .rev()
            .find(|d| d.id == fvar_id)
            .and_then(|d| d.val)
    }

    fn check_k_reduction(
        &mut self,
        arena: &mut Arena,
        caches: &mut VmCaches,
        rec: &RecursorVal,
        rec_levels: &[LevelId],
        args: &[ExprId],
    ) -> Result<bool, VmError> {
        if self.eta_depth >= MAX_ETA_DEPTH {
            return Ok(false);
        }
        let major_idx = rec.major_idx();
        let Some(&major) = args.get(major_idx) else {
            return Ok(false);
        };
        if rec.rules.len() != 1 {
            return Ok(false);
        }
        let ctor_id = rec.rules[0].ctor;
        let Some(ConstantInfo::Ctor(cval)) = self.decls.get(ctor_id.0 as usize) else {
            return Ok(false);
        };

        // Zero-allocation swap into scoped scratch!
        let saved_lctx_len = self.lctx.len();
        let mut temp = KernelScratch {
            lctx: core::mem::take(self.lctx),
            next_fvar: *self.next_fvar,
            eq_locals: GenMap::placeholder(),
            infer_cache: core::mem::replace(self.infer_cache, GenMap::placeholder()),
            infer_only_cache: core::mem::replace(self.infer_only_cache, GenMap::placeholder()),
            defeq_cache: core::mem::replace(self.defeq_cache, GenMap::placeholder()),
            wf_seen: GenSet::with_capacity(0),
            wf_stack: Vec::new(),
            vm_caches: core::mem::replace(caches, VmCaches::placeholder()),
            vm_stats: *self.vm_stats,
            adaptive: core::mem::take(self.adaptive),
        };

        let result = {
            let mut sub = TypeChecker {
                arena,
                decls: self.decls,
                meta: self.meta,
                code: self.code,
                wk: self.wk,
                scratch: &mut temp,
                current_const_id: self.current_const_id,
                current_is_safe: false,
                allow_forward_unsafe: self.allow_forward_unsafe,
                visible_limit: self.visible_limit,
                verified_bitmap: self.verified_bitmap,
                allowed_mutual: self.allowed_mutual,
                allow_self_rec: self.allow_self_rec,
                current_name_id: NameId(0),
                fuel: self.fuel / 4 + 1,
                depth: self.depth + 1,
                eta_depth: self.eta_depth + 1,
            };
            sub.check_k_inner(cval, rec, rec_levels, args, major)
        };

        temp.lctx.truncate(saved_lctx_len);
        *self.lctx = temp.lctx;
        *self.next_fvar = temp.next_fvar;
        *self.infer_cache = temp.infer_cache;
        *self.infer_only_cache = temp.infer_only_cache;
        *self.defeq_cache = temp.defeq_cache;
        *caches = temp.vm_caches;
        *self.adaptive = temp.adaptive;
        *self.vm_stats = temp.vm_stats;
        Ok(result)
    }

    fn to_ctor_when_structure(
        &mut self,
        arena: &mut Arena,
        caches: &mut VmCaches,
        rec: &RecursorVal,
        major: ExprId,
    ) -> Result<Option<(ConstId, Vec<ExprId>)>, VmError> {
        if self.eta_depth >= MAX_ETA_DEPTH || rec.rules.len() != 1 || rec.num_indices != 0 {
            return Ok(None);
        }
        let ctor_id = rec.rules[0].ctor;
        let Some(ConstantInfo::Ctor(cval)) = self.decls.get(ctor_id.0 as usize) else {
            return Ok(None);
        };
        if (self.meta.get(cval.induct) & CM_IS_STRUCT_IND) == 0 {
            return Ok(None);
        }

        let saved_lctx_len = self.lctx.len();
        let mut temp = KernelScratch {
            lctx: core::mem::take(self.lctx),
            next_fvar: *self.next_fvar,
            eq_locals: GenMap::placeholder(),
            infer_cache: core::mem::replace(self.infer_cache, GenMap::placeholder()),
            infer_only_cache: core::mem::replace(self.infer_only_cache, GenMap::placeholder()),
            defeq_cache: core::mem::replace(self.defeq_cache, GenMap::placeholder()),
            wf_seen: GenSet::with_capacity(0),
            wf_stack: Vec::new(),
            vm_caches: core::mem::replace(caches, VmCaches::placeholder()),
            vm_stats: *self.vm_stats,
            adaptive: core::mem::take(self.adaptive),
        };

        let result = {
            let mut sub = TypeChecker {
                arena,
                decls: self.decls,
                meta: self.meta,
                code: self.code,
                wk: self.wk,
                scratch: &mut temp,
                current_const_id: self.current_const_id,
                current_is_safe: false,
                allow_forward_unsafe: self.allow_forward_unsafe,
                visible_limit: self.visible_limit,
                verified_bitmap: self.verified_bitmap,
                allowed_mutual: self.allowed_mutual,
                allow_self_rec: self.allow_self_rec,
                current_name_id: NameId(0),
                fuel: self.fuel / 4 + 1,
                depth: self.depth + 1,
                eta_depth: self.eta_depth + 1,
            };
            sub.struct_eta_inner(ctor_id, cval, major)
        };

        temp.lctx.truncate(saved_lctx_len);
        *self.lctx = temp.lctx;
        *self.next_fvar = temp.next_fvar;
        *self.infer_cache = temp.infer_cache;
        *self.infer_only_cache = temp.infer_only_cache;
        *self.defeq_cache = temp.defeq_cache;
        *caches = temp.vm_caches;
        *self.adaptive = temp.adaptive;
        *self.vm_stats = temp.vm_stats;
        Ok(result)
    }
}

impl<'a, 's> TypeChecker<'a, 's> {
    #[inline]
    pub fn new(
        arena: &'a mut Arena,
        decls: &'a [ConstantInfo],
        meta: &'a ConstMetaTable,
        code: &'a [u32],
        wk: &'a WellKnown,
        scratch: &'s mut KernelScratch,
        opts: VerifyOptions,
    ) -> Self {
        let limit = decls.len();
        Self {
            arena,
            decls,
            meta,
            code,
            wk,
            scratch,
            current_const_id: ConstId(0),
            current_is_safe: true,
            allow_forward_unsafe: false,
            visible_limit: limit,
            verified_bitmap: None,
            allowed_mutual: None,
            allow_self_rec: None,
            current_name_id: NameId(0),
            fuel: opts.fuel_per_decl,
            depth: 0,
            eta_depth: 0,
        }
    }

    #[inline]
    pub(crate) fn is_const_visible(&self, id: ConstId) -> bool {
        let idx = id.0 as usize;
        let already_verified = match self.verified_bitmap {
            Some(bm) => bm
                .get(idx >> 6)
                .is_some_and(|&w| (w & (1u64 << (idx & 63))) != 0),
            None => idx < self.visible_limit,
        };
        if already_verified || self.allow_forward_unsafe {
            return true;
        }
        if self.allow_self_rec == Some(id) {
            return true;
        }
        if let Some(mutual) = self.allowed_mutual {
            if mutual.contains(&id) {
                return true;
            }
            if let Some(d) = self.decls.get(idx) {
                match d {
                    ConstantInfo::Ctor(cv) if mutual.contains(&cv.induct) => return true,
                    ConstantInfo::Rec(rv) if self.allow_self_rec.is_some() && rv.all == mutual => {
                        return true;
                    }
                    _ => {}
                }
            }
        }
        false
    }

    #[cold]
    fn current_name(&self) -> String {
        diagnostic_name(self.arena, self.current_name_id)
    }

    fn check_k_inner(
        &mut self,
        cval: &lbc_isa::ConstructorVal,
        rec: &RecursorVal,
        rec_levels: &[LevelId],
        args: &[ExprId],
        major: ExprId,
    ) -> bool {
        let Ok(major_ty) = self.infer_type_only(major) else {
            return false;
        };
        let Ok(major_ty_whnf) = self.whnf(major_ty) else {
            return false;
        };
        let (m_head, m_args) = unwind_app(self.arena, major_ty_whnf);
        let m_ind_ok = matches!(
            self.arena.expr_kind(m_head),
            ExprKind::Const { id, .. } if id == cval.induct
        );
        if !m_ind_ok || m_args.len() != (rec.num_params + rec.num_indices) as usize {
            return false;
        }
        let ctor_lvls = if rec_levels.len() > cval.header.level_params.len() {
            &rec_levels[rec_levels.len() - cval.header.level_params.len()..]
        } else {
            rec_levels
        };
        let mut ctor_ty = inst_expr_levels(self.arena, cval.header.ty, ctor_lvls);
        for &p in &args[..rec.num_params as usize] {
            let Ok(w) = self.whnf(ctor_ty) else {
                return false;
            };
            if let ExprKind::Pi { body, .. } = self.arena.expr_kind(w) {
                ctor_ty = instantiate_one(self.arena, body, p);
            } else {
                return false;
            }
        }
        let Ok(ctor_ty_whnf) = self.whnf(ctor_ty) else {
            return false;
        };
        let (_, c_args) = unwind_app(self.arena, ctor_ty_whnf);
        if c_args.len() != m_args.len() {
            return false;
        }
        for i in (rec.num_params as usize)..m_args.len() {
            match self.is_def_eq(m_args[i], c_args[i]) {
                Ok(true) => {}
                _ => return false,
            }
        }
        true
    }

    fn struct_eta_inner(
        &mut self,
        ctor_id: ConstId,
        cval: &lbc_isa::ConstructorVal,
        major: ExprId,
    ) -> Option<(ConstId, Vec<ExprId>)> {
        let major_ty = self.infer_type_only(major).ok()?;
        let major_ty_whnf = self.whnf(major_ty).ok()?;
        let (head, params) = unwind_app(self.arena, major_ty_whnf);
        let head_ok = matches!(
            self.arena.expr_kind(head),
            ExprKind::Const { id, .. } if id == cval.induct
        );
        if !head_ok || params.len() != cval.num_params as usize {
            return None;
        }
        if let Ok(s_ty) = self.infer_type_only(major_ty_whnf)
            && let Ok(u) = self.ensure_sort(s_ty)
                && level::is_zero(self.arena, u) {
                    return None;
                }
        let mut ctor_args = Vec::with_capacity((cval.num_params + cval.num_fields) as usize);
        ctor_args.extend_from_slice(&params);
        for i in 0..cval.num_fields {
            ctor_args.push(self.arena.mk_proj(cval.induct, i, major));
        }
        Some((ctor_id, ctor_args))
    }

    #[inline(always)]
    pub fn get_decl(&self, id: ConstId) -> Option<&'a ConstantInfo> {
        self.decls.get(id.0 as usize)
    }

    #[inline]
    fn levels_equiv(&mut self, u: LevelId, v: LevelId) -> bool {
        if u == v {
            return true;
        }
        let params = self
            .get_decl(self.current_const_id)
            .map_or(&[][..], |ci| ci.header().level_params.as_slice());
        level::is_equiv_in(self.arena, u, v, params)
    }

    #[inline(always)]
    pub fn lctx_len(&self) -> usize {
        self.scratch.lctx.len()
    }

    #[inline(always)]
    pub fn truncate_lctx(&mut self, len: usize) {
        self.scratch.lctx.truncate(len);
    }

    #[inline]
    pub fn push_local(&mut self, ty: ExprId, val: Option<ExprId>) -> ExprId {
        let id = self.scratch.next_fvar;
        self.scratch.next_fvar += 1;
        self.scratch.lctx.push(LocalDecl { id, ty, val });
        self.arena.mk_fvar(id)
    }

    #[inline]
    fn lookup_local(&self, id: u32) -> Option<LocalDecl> {
        self.scratch.lctx.iter().rev().find(|d| d.id == id).copied()
    }

    fn run_vm_whnf(&mut self, expr: ExprId, unfold_defs: bool) -> Result<ExprId, KernelError> {
        self.scratch.vm_stats.whnf_calls += 1;
        // 1-cycle zero-divisor leaf check: skip GenMap hashing & Vm construction entirely!
        let node = self.arena.expr_node(expr);
        if node.is_whnf_leaf() {
            return Ok(expr);
        }
        if node.tag == ExprTag::Const {
            let cid = ConstId(node.a & 0x00ff_ffff);
            if !unfold_defs || (self.meta.get(cid) & CM_KIND_MASK) != CM_KIND_DEF {
                return Ok(expr);
            }
        }
        if node.tag == ExprTag::FVar && self.lookup_local(node.a).and_then(|d| d.val).is_none() {
            return Ok(expr);
        }

        if let Some(hit) = self
            .scratch
            .vm_caches
            .probe_whnf_cache(self.arena, expr, unfold_defs)
        {
            return Ok(hit);
        }

        let orig = expr;
        let mut cur = expr;
        let mut vm = Vm::new(
            self.decls,
            self.meta,
            self.code,
            self.wk,
            &mut self.scratch.vm_caches,
            VmConfig { fuel: self.fuel },
        );
        let result = loop {
            let mut khook = KernelKHook {
                current_const_id: self.current_const_id,
                decls: self.decls,
                meta: self.meta,
                code: self.code,
                wk: self.wk,
                lctx: &mut self.scratch.lctx,
                next_fvar: &mut self.scratch.next_fvar,
                infer_cache: &mut self.scratch.infer_cache,
                infer_only_cache: &mut self.scratch.infer_only_cache,
                defeq_cache: &mut self.scratch.defeq_cache,
                adaptive: &mut self.scratch.adaptive,
                vm_stats: &mut self.scratch.vm_stats,
                visible_limit: self.visible_limit,
                verified_bitmap: self.verified_bitmap,
                allow_forward_unsafe: self.allow_forward_unsafe,
                allowed_mutual: self.allowed_mutual,
                allow_self_rec: self.allow_self_rec,
                fuel: vm.fuel,
                depth: self.depth + 1,
                eta_depth: self.eta_depth,
            };
            let next = if cur == orig {
                vm.whnf_after_miss(self.arena, cur, unfold_defs, &mut khook)
            } else if unfold_defs {
                vm.whnf_with_k(self.arena, cur, &mut khook)
            } else {
                vm.whnf_core_with_k(self.arena, cur, &mut khook)
            };
            let next = match next {
                Ok(n) => n,
                Err(e) => break Err(KernelError::from(e)),
            };

            if unfold_defs
                && !self.scratch.lctx.is_empty()
                && self.arena.expr_node(next).has_fvar()
            {
                let mut head = next;
                while let ExprKind::App { fn_expr, .. } = self.arena.expr_kind(head) {
                    head = fn_expr;
                }
                if let ExprKind::FVar(fid) = self.arena.expr_kind(head)
                    && let Some(LocalDecl { val: Some(v), .. }) = self
                        .scratch
                        .lctx
                        .iter()
                        .rev()
                        .find(|d| d.id == fid)
                        .copied()
                    {
                        let (_, args) = unwind_app(self.arena, next);
                        let mut rebuilt = v;
                        for a in args {
                            rebuilt = self.arena.mk_app(rebuilt, a);
                        }
                        cur = rebuilt;
                        continue;
                    }
            }
            break Ok(next);
        };
        self.fuel = vm.fuel;
        let s = vm.stats;
        let _ = vm;
        self.add_vm_stats(s);
        // The VM has already cached the initial result. Only a local let
        // expansion can change it.
        if cur != orig
            && let Ok(res) = result
        {
            self.scratch
                .vm_caches
                .store_whnf_cache(self.arena, orig, res, unfold_defs);
        }
        result
    }

    #[inline(always)]
    fn add_vm_stats(&mut self, s: VmStats) {
        self.scratch.vm_stats.whnf_calls += s.whnf_calls;
        self.scratch.vm_stats.rewrite_hits += s.rewrite_hits;
        self.scratch.vm_stats.bytecode_steps += s.bytecode_steps;
        self.scratch.vm_stats.lazy_steps += s.lazy_steps;
        self.scratch.vm_stats.lazy_fallback_steps += s.lazy_fallback_steps;
        self.scratch.vm_stats.bytecode_calls += s.bytecode_calls;
        self.scratch.vm_stats.nat_fast_ops += s.nat_fast_ops;
        self.scratch.vm_stats.rec_reductions += s.rec_reductions;
        self.scratch.vm_stats.proj_reductions += s.proj_reductions;
        self.scratch.vm_stats.quot_reductions += s.quot_reductions;
    }

    #[inline]
    pub fn whnf_core(&mut self, expr: ExprId) -> Result<ExprId, KernelError> {
        self.run_vm_whnf(expr, false)
    }

    #[inline]
    pub fn whnf(&mut self, expr: ExprId) -> Result<ExprId, KernelError> {
        self.run_vm_whnf(expr, true)
    }

    pub fn ensure_sort(&mut self, ty: ExprId) -> Result<LevelId, KernelError> {
        let w = self.whnf(ty)?;
        match self.arena.expr_kind(w) {
            ExprKind::Sort(u) => Ok(u),
            _ => Err(KernelError::ExpectedSort(w)),
        }
    }

    #[inline]
    pub fn ensure_sort_type(&mut self, ty: ExprId) -> Result<LevelId, KernelError> {
        let s_ty = self.infer_type(ty)?;
        self.ensure_sort(s_ty)
    }

    pub fn infer_type_in_empty_lctx(&mut self, expr: ExprId) -> Result<ExprId, KernelError> {
        let saved = core::mem::take(&mut self.scratch.lctx);
        let res = self.infer_type(expr);
        self.scratch.lctx = saved;
        res
    }

    // =========================================================================
    // Bidirectional CIC Type Inference
    // =========================================================================

    pub fn infer_type(&mut self, expr: ExprId) -> Result<ExprId, KernelError> {
        self.infer_with_mode(expr, false)
    }

    /// Internal queries may skip argument checks. Results must never satisfy a
    /// subsequent request for full checking.
    pub fn infer_type_only(&mut self, expr: ExprId) -> Result<ExprId, KernelError> {
        self.infer_with_mode(expr, true)
    }

    fn cached_type(&self, expr: ExprId, infer_only: bool) -> Option<ExprId> {
        self.scratch.infer_cache.get(expr).or_else(|| {
            if infer_only {
                self.scratch.infer_only_cache.get(expr)
            } else {
                None
            }
        })
    }

    fn cache_type(&mut self, expr: ExprId, ty: ExprId, infer_only: bool) {
        if infer_only {
            self.scratch.infer_only_cache.insert(expr, ty);
        } else {
            self.scratch.infer_cache.insert(expr, ty);
        }
    }

    fn infer_with_mode(&mut self, expr: ExprId, infer_only: bool) -> Result<ExprId, KernelError> {
        if let Some(ty) = self.cached_type(expr, infer_only) {
            return Ok(ty);
        }
        if self.depth > 512 {
            return Err(KernelError::RecursionLimit(if infer_only {
                "infer_type_only"
            } else {
                "infer_type"
            }));
        }
        let saved = self.lctx_len();
        self.depth += 1;
        let result = self.infer_type_uncached(expr, infer_only);
        self.depth -= 1;
        self.truncate_lctx(saved);
        let ty = result?;
        self.cache_type(expr, ty, infer_only);
        Ok(ty)
    }

    /// Traverse applications and binder bodies on an explicit stack. Keep
    /// bound variables in the input DAG until an operation needs an open term.
    /// Rebuilding every subtree for every binder is quadratic on long lets.
    fn infer_type_uncached(
        &mut self,
        expr: ExprId,
        infer_only: bool,
    ) -> Result<ExprId, KernelError> {
        enum Frame {
            Function(ExprId),
            Argument {
                arg: ExprId,
                dom: ExprId,
                body: ExprId,
            },
            Lam {
                name: NameId,
                info: BinderInfo,
                dom: ExprId,
                id: u32,
            },
            Pi(LevelId),
            Let {
                id: u32,
                val: ExprId,
            },
        }

        let mut stack = Vec::new();
        let mut locals: Vec<ExprId> = Vec::new();
        // Open subterms may be shared across different binders. A fresh
        // innermost fvar uniquely identifies the full path in this traversal.
        let mut open_types = GenMap::<(ExprId, u32), ExprId>::placeholder();
        let mut cur = expr;
        'visit: loop {
            let cached = if stack.is_empty() {
                None
            } else if let Some(local) = locals
                .last()
                .filter(|_| self.arena.expr_node(cur).has_loose_bvars())
            {
                open_types.get((cur, local.0))
            } else {
                self.cached_type(cur, infer_only)
            };
            let mut ty = if let Some(ty) = cached {
                ty
            } else {
                match self.arena.expr_kind(cur) {
                    ExprKind::App { fn_expr, arg } => {
                        stack.push((cur, Frame::Function(arg)));
                        cur = fn_expr;
                        continue;
                    }
                    ExprKind::Lam {
                        binder_name,
                        binder_info,
                        binder_type,
                        body,
                    } => {
                        let dom = instantiate_bvars_rev(self.arena, binder_type, &locals);
                        if !infer_only {
                            self.ensure_sort_type(dom)?;
                        }
                        let id = self.scratch.next_fvar;
                        locals.push(self.push_local(dom, None));
                        stack.push((
                            cur,
                            Frame::Lam {
                                name: binder_name,
                                info: binder_info,
                                dom,
                                id,
                            },
                        ));
                        cur = body;
                        continue;
                    }
                    ExprKind::Pi {
                        binder_type, body, ..
                    } => {
                        let dom = instantiate_bvars_rev(self.arena, binder_type, &locals);
                        let dom_ty = self.infer_with_mode(dom, infer_only)?;
                        let u = self.ensure_sort(dom_ty)?;
                        locals.push(self.push_local(dom, None));
                        stack.push((cur, Frame::Pi(u)));
                        cur = body;
                        continue;
                    }
                    ExprKind::Let { ty, val, body, .. } => {
                        let dom = instantiate_bvars_rev(self.arena, ty, &locals);
                        let val = instantiate_bvars_rev(self.arena, val, &locals);
                        if !infer_only {
                            self.ensure_sort_type(dom)?;
                            let val_ty = self.infer_type(val)?;
                            self.check_type_eq(dom, val_ty)?;
                        }
                        let id = self.scratch.next_fvar;
                        locals.push(self.push_local(dom, Some(val)));
                        stack.push((cur, Frame::Let { id, val }));
                        cur = body;
                        continue;
                    }
                    _ => {
                        let opened = instantiate_bvars_rev(self.arena, cur, &locals);
                        self.infer_atom(opened, infer_only)?
                    }
                }
            };
            loop {
                let Some((parent, frame)) = stack.pop() else {
                    return Ok(ty);
                };
                if let Some(local) = locals
                    .last()
                    .filter(|_| self.arena.expr_node(cur).has_loose_bvars())
                {
                    open_types.insert((cur, local.0), ty);
                } else {
                    self.cache_type(cur, ty, infer_only);
                }
                cur = parent;
                match frame {
                    Frame::Function(arg) => {
                        let w = self.whnf(ty)?;
                        let ExprKind::Pi {
                            binder_type: dom,
                            body,
                            ..
                        } = self.arena.expr_kind(w)
                        else {
                            return Err(KernelError::ExpectedPi {
                                const_name: self.current_name(),
                                got: w,
                            });
                        };
                        if !infer_only {
                            stack.push((cur, Frame::Argument { arg, dom, body }));
                            cur = arg;
                            continue 'visit;
                        }
                        ty = self.apply_result_type(body, arg, &locals);
                    }
                    Frame::Argument { arg, dom, body } => {
                        self.check_type_eq(dom, ty)?;
                        ty = self.apply_result_type(body, arg, &locals);
                    }
                    Frame::Lam {
                        name,
                        info,
                        dom,
                        id,
                    } => {
                        locals.pop();
                        self.scratch.lctx.pop();
                        let body = abstract_fvars(self.arena, ty, &[id]);
                        ty = self.arena.mk_pi(name, dom, body, info);
                    }
                    Frame::Pi(u) => {
                        let v = self.ensure_sort(ty)?;
                        locals.pop();
                        self.scratch.lctx.pop();
                        let level = self.arena.lvl_imax(u, v);
                        ty = self.arena.mk_sort(level);
                    }
                    Frame::Let { id, val } => {
                        locals.pop();
                        self.scratch.lctx.pop();
                        ty = replace_fvar(self.arena, ty, id, val);
                    }
                }
            }
        }
    }

    fn check_type_eq(&mut self, expected: ExprId, actual: ExprId) -> Result<(), KernelError> {
        if !self.is_def_eq(actual, expected)? {
            return Err(KernelError::TypeMismatch {
                const_name: self.current_name(),
                expected,
                actual,
            });
        }
        Ok(())
    }

    fn apply_result_type(&mut self, body: ExprId, arg: ExprId, locals: &[ExprId]) -> ExprId {
        if !self.arena.expr_node(body).has_loose_bvars() {
            return body;
        }
        let arg = instantiate_bvars_rev(self.arena, arg, locals);
        instantiate_one(self.arena, body, arg)
    }

    fn infer_atom(&mut self, expr: ExprId, infer_only: bool) -> Result<ExprId, KernelError> {
        match self.arena.expr_kind(expr) {
            ExprKind::BVar(idx) => Err(KernelError::UnexpectedBVar(idx)),
            ExprKind::FVar(id) => self
                .lookup_local(id)
                .map(|d| d.ty)
                .ok_or(KernelError::UnknownFVar(id)),

            ExprKind::Sort(u) => {
                let su = self.arena.lvl_succ(u);
                Ok(self.arena.mk_sort(su))
            }

            ExprKind::Const { id, levels } => {
                if !self.is_const_visible(id) {
                    return Err(KernelError::ForwardOrSelfRef {
                        decl: self.current_const_id,
                        target: id,
                    });
                }
                let lvls_len = levels.len();
                let decl = self.get_decl(id).ok_or(KernelError::UnknownConst(id))?;
                let h = decl.header();
                if lvls_len != h.level_params.len() {
                    return Err(KernelError::LevelArityMismatch {
                        const_id: id,
                        expected: h.level_params.len(),
                        actual: lvls_len,
                    });
                }
                if self.current_is_safe && decl.is_unsafe() {
                    return Err(KernelError::UnsafeDependency {
                        safe_const: self.current_name(),
                        unsafe_dep: id,
                    });
                }
                if lvls_len == 0 || !self.arena.expr_node(h.ty).has_level_param() {
                    return Ok(h.ty);
                }
                if lvls_len <= 8 {
                    let mut buf = [LevelId(0); 8];
                    buf[..lvls_len].copy_from_slice(levels);
                    Ok(inst_expr_levels(self.arena, h.ty, &buf[..lvls_len]))
                } else {
                    let lvls = levels.to_vec();
                    Ok(inst_expr_levels(self.arena, h.ty, &lvls))
                }
            }

            ExprKind::App { .. }
            | ExprKind::Lam { .. }
            | ExprKind::Pi { .. }
            | ExprKind::Let { .. } => unreachable!("handled by the inference stack"),

            ExprKind::LitNatSmall(_) | ExprKind::LitNatBig(_) => {
                let nat_id = self.wk.nat.ok_or(KernelError::MissingWellKnown("Nat"))?;
                Ok(self.arena.mk_const(nat_id, &[]))
            }

            ExprKind::LitStr(_) => {
                let str_id = self
                    .wk
                    .string
                    .ok_or(KernelError::MissingWellKnown("String"))?;
                Ok(self.arena.mk_const(str_id, &[]))
            }

            ExprKind::Proj {
                type_id,
                field_idx,
                struct_expr,
            } => self.infer_proj(type_id, field_idx, struct_expr, infer_only),
        }
    }

    fn infer_proj(
        &mut self,
        type_id: ConstId,
        field_idx: u32,
        struct_expr: ExprId,
        infer_only: bool,
    ) -> Result<ExprId, KernelError> {
        let s_ty = self.infer_with_mode(struct_expr, infer_only)?;
        let s_ty_whnf = self.whnf(s_ty)?;
        let (head, args) = unwind_app(self.arena, s_ty_whnf);
        let (head_id, head_lvls) = match self.arena.expr_kind(head) {
            ExprKind::Const { id, levels } => (id, levels.to_vec()),
            _ => {
                return Err(KernelError::InvalidProj {
                    type_id,
                    field_idx,
                    reason: "struct expression does not have an inductive type",
                });
            }
        };
        if head_id != type_id {
            return Err(KernelError::InvalidProj {
                type_id,
                field_idx,
                reason: "projection type_id does not match struct type",
            });
        }
        let Some(ConstantInfo::Induct(ind)) = self.get_decl(type_id) else {
            return Err(KernelError::InvalidProj {
                type_id,
                field_idx,
                reason: "projection target is not an inductive type",
            });
        };
        if ind.ctors.len() != 1 || ind.num_indices != 0 {
            return Err(KernelError::InvalidProj {
                type_id,
                field_idx,
                reason: "projection requires a single-constructor 0-index structure",
            });
        }
        if args.len() != ind.num_params as usize {
            return Err(KernelError::InvalidProj {
                type_id,
                field_idx,
                reason: "struct type parameter count mismatch",
            });
        }
        let Some(ConstantInfo::Ctor(cval)) = self.get_decl(ind.ctors[0]) else {
            return Err(KernelError::InvalidProj {
                type_id,
                field_idx,
                reason: "missing structure constructor",
            });
        };
        if field_idx >= cval.num_fields {
            return Err(KernelError::InvalidProj {
                type_id,
                field_idx,
                reason: "projection field index out of bounds",
            });
        }

        let s_sort_ty = self.infer_with_mode(s_ty_whnf, infer_only)?;
        let s_sort = self.ensure_sort(s_sort_ty)?;
        let struct_is_prop = level::is_zero(self.arena, s_sort);

        let mut cty = inst_expr_levels(self.arena, cval.header.ty, &head_lvls);
        for &p in &args {
            cty = self.whnf(cty)?;
            match self.arena.expr_kind(cty) {
                ExprKind::Pi { body, .. } => cty = instantiate_one(self.arena, body, p),
                _ => {
                    return Err(KernelError::InvalidProj {
                        type_id,
                        field_idx,
                        reason: "malformed structure constructor parameter telescope",
                    });
                }
            }
        }
        for i in 0..field_idx {
            cty = self.whnf(cty)?;
            match self.arena.expr_kind(cty) {
                ExprKind::Pi {
                    binder_type, body, ..
                } => {
                    // With earlier binders already instantiated, a closed tail
                    // does not use this field. Lean skips it without projecting.
                    if !self.arena.expr_node(body).has_loose_bvars() {
                        cty = body;
                        continue;
                    }
                    if struct_is_prop {
                        let f_sort_ty = self.infer_type_only(binder_type)?;
                        let f_sort = self.ensure_sort(f_sort_ty)?;
                        if !level::is_zero(self.arena, f_sort) {
                            return Err(KernelError::PropEliminationForbidden {
                                const_name: self.current_name(),
                                detail: "cannot project across non-Prop field of a Prop structure",
                            });
                        }
                    }
                    let prev_proj = self.arena.mk_proj(type_id, i, struct_expr);
                    cty = instantiate_one(self.arena, body, prev_proj);
                }
                _ => {
                    return Err(KernelError::InvalidProj {
                        type_id,
                        field_idx,
                        reason: "malformed structure constructor field telescope",
                    });
                }
            }
        }
        cty = self.whnf(cty)?;
        let field_ty = match self.arena.expr_kind(cty) {
            ExprKind::Pi { binder_type, .. } => binder_type,
            _ => {
                return Err(KernelError::InvalidProj {
                    type_id,
                    field_idx,
                    reason: "missing target field binder",
                });
            }
        };
        if struct_is_prop {
            let f_sort_ty = self.infer_type_only(field_ty)?;
            let f_sort = self.ensure_sort(f_sort_ty)?;
            if !level::is_zero(self.arena, f_sort) {
                return Err(KernelError::PropEliminationForbidden {
                    const_name: self.current_name(),
                    detail: "cannot project non-Prop field from a Prop structure",
                });
            }
        }
        Ok(field_ty)
    }

    // =========================================================================
    // Definitional Equality (`is_def_eq`)
    // =========================================================================

    fn is_prop(&mut self, expr: ExprId) -> Result<bool, KernelError> {
        let ty = self.infer_type_only(expr)?;
        let ty_ty = self.infer_type_only(ty)?;
        let u = self.ensure_sort(ty_ty)?;
        Ok(level::is_zero(self.arena, u))
    }

    pub fn is_def_eq(&mut self, t: ExprId, s: ExprId) -> Result<bool, KernelError> {
        if t == s {
            return Ok(true);
        }
        if self.depth > 512 {
            return Err(KernelError::RecursionLimit("is_def_eq"));
        }
        self.depth += 1;
        let result = self.compare_apps(t, s);
        self.depth -= 1;
        result
    }

    // Constructor tails and unary applications may nest arbitrarily deeply.
    // Keep their continuations here so each argument still gets its own
    // proof-irrelevance and cache checks.
    fn compare_apps(&mut self, mut t: ExprId, mut s: ExprId) -> Result<bool, KernelError> {
        let mut pending = Vec::new();
        let mut equal = loop {
            let key = if t.0 <= s.0 { (t, s) } else { (s, t) };
            if let Some(cached) = self.scratch.defeq_cache.get(key) {
                break cached != 0;
            }
            match self.is_def_eq_core(t, s)? {
                EqualityStep::Done(ok) => {
                    self.scratch.defeq_cache.insert(key, ok as u8);
                    break ok;
                }
                EqualityStep::CompareArgs { left, right, a, b } => {
                    self.charge_comparison_step()?;
                    pending.push((key, left, right));
                    t = a;
                    s = b;
                }
            }
        };
        for (key, left, right) in pending.into_iter().rev() {
            // Failing congruence alone does not rule out structure eta or unit.
            equal = equal
                || self.try_struct_eta(left, right)?
                || self.try_struct_eta(right, left)?
                || self.try_unit_like(left, right)?;
            self.scratch.defeq_cache.insert(key, equal as u8);
        }
        Ok(equal)
    }

    fn is_def_eq_core(&mut self, t0: ExprId, s0: ExprId) -> Result<EqualityStep, KernelError> {
        let mut t = self.whnf_core(t0)?;
        let mut s = self.whnf_core(s0)?;
        if t == s {
            return Ok(EqualityStep::Done(true));
        }

        let can_be_prop = !matches!(
            self.arena.expr_node(t).tag,
            ExprTag::Sort
                | ExprTag::Pi
                | ExprTag::LitNatSmall
                | ExprTag::LitNatBig
                | ExprTag::LitStr
        );
        if can_be_prop && self.is_prop(t)? {
            let ty_t = self.infer_type_only(t)?;
            let ty_s = self.infer_type_only(s)?;
            return self.is_def_eq(ty_t, ty_s).map(EqualityStep::Done);
        }

        let mut pending_couple: Option<(ConstId, ConstId)> = None;
        let mut unfolded_t_const: Option<ConstId> = None;
        let mut unfolded_s_const: Option<ConstId> = None;
        // A wrapper on one side can hide a call that the other side
        // unfolds first. Retain a bounded prefix of the delta path so
        // congruence can still prove equality at that earlier call.
        let mut unfolded = Vec::new();

        loop {
            if t == s {
                if let (Some((c1, c2)), Some(ut), Some(us)) =
                    (pending_couple, unfolded_t_const, unfolded_s_const)
                    && ut == c1 && us == c2 {
                        self.scratch.adaptive.co_unfold.record(c1, c2);
                    }
                return Ok(EqualityStep::Done(true));
            }
            if self.try_string_lit_expansion(t, s)? {
                return Ok(EqualityStep::Done(true));
            }

            let dt = self.delta_priority(t);
            let ds = self.delta_priority(s);
            match (dt, ds) {
                (None, None) => {
                    // A symbolic Nat.add can expose thousands of successors, one
                    // reduction at a time. Cancel each common successor here so
                    // comparing its arguments never grows the Rust call stack.
                    if let Some(a) = self.nat_succ_arg(t)
                        && let Some(b) = self.nat_succ_arg(s)
                    {
                        self.charge_comparison_step()?;
                        t = self.whnf_core(a)?;
                        s = self.whnf_core(b)?;
                        unfolded.clear();
                        pending_couple = None;
                        unfolded_t_const = None;
                        unfolded_s_const = None;
                        continue;
                    }
                    let step = self.compare_same_head(t, s)?;
                    if matches!(step, EqualityStep::CompareArgs { .. }) {
                        return Ok(step);
                    }
                    if matches!(step, EqualityStep::Done(true)) {
                        if let (Some((c1, c2)), Some(ut), Some(us)) =
                            (pending_couple, unfolded_t_const, unfolded_s_const)
                            && ut == c1 && us == c2 {
                                self.scratch.adaptive.co_unfold.record(c1, c2);
                            }
                        return Ok(EqualityStep::Done(true));
                    }
                    break;
                }
                (Some((_, cid_t)), None) => {
                    if unfolded_t_const.is_none() {
                        unfolded_t_const = cid_t;
                    }
                    t = self.unfold_one(t)?;
                    t = self.whnf_core(t)?;
                }
                (None, Some((_, cid_s))) => {
                    if unfolded_s_const.is_none() {
                        unfolded_s_const = cid_s;
                    }
                    s = self.unfold_one(s)?;
                    s = self.whnf_core(s)?;
                }
                (Some((pt, cid_t)), Some((ps, cid_s))) => {
                    if let (Some(a), Some(b)) = (cid_t, cid_s)
                        && a != b
                    {
                        for &(id, call, left) in &unfolded {
                            if ((left && id == b) || (!left && id == a))
                                && self.try_same_head_args(call, if left { s } else { t })?
                            {
                                return Ok(EqualityStep::Done(true));
                            }
                        }
                        const HISTORY: usize = 8;
                        for (id, call, left, prio, other) in
                            [(a, t, true, pt, ps), (b, s, false, ps, pt)]
                        {
                            if unfolded.len() < HISTORY
                                && matches!(prio, DeltaPrio::Def(ReducibilityHints::Regular(_)))
                                && prio.should_unfold_before(other)
                            {
                                unfolded.push((id, call, left));
                            }
                        }
                    }
                    // Never allow `co_unfold` (mod-64 hashed bitset) to override Lean's
                    // strict `ReducibilityHints` height order (`Abbrev` > `Regular(h)` > `Opaque`)
                    // or unfold a `CM_IS_NAT_BUILTIN` prematurely: unfolding `Nat.sub` in lockstep
                    // with `Sub.sub` steps right past their meeting point `Nat.sub` into `Nat.brecOn`!
                    if pt.should_unfold_before(ps) {
                        if let (Some(c1), Some(c2)) = (cid_t, cid_s)
                            && c1 != c2 && pending_couple.is_none() {
                                pending_couple = Some((c1, c2));
                            }
                        if unfolded_t_const.is_none() {
                            unfolded_t_const = cid_t;
                        }
                        t = self.unfold_one(t)?;
                        t = self.whnf_core(t)?;
                    } else if ps.should_unfold_before(pt) {
                        if let (Some(c1), Some(c2)) = (cid_t, cid_s)
                            && c1 != c2 && pending_couple.is_none() {
                                pending_couple = Some((c1, c2));
                            }
                        if unfolded_s_const.is_none() {
                            unfolded_s_const = cid_s;
                        }
                        s = self.unfold_one(s)?;
                        s = self.whnf_core(s)?;
                    } else {
                        // Mirror Lean 4's `lazy_delta_reduction`: only attempt `is_def_eq_args`
                        // when both sides have the SAME non-`Abbrev` head (`Regular`, `Opaque`,
                        // or `LocalLet`). Never run `try_same_head_args` on `Abbrev` defs
                        // (`Int.casesOn`, `Nat.casesOn`, `HSub.hSub`, `Decidable.decide`),
                        // otherwise `casesOn` compares unapplied `Lam` branches with open `FVar`s
                        // before reducing its major premise!
                        if cid_t == cid_s
                            && !matches!(pt, DeltaPrio::Def(ReducibilityHints::Abbrev))
                            && self.try_same_head_args(t, s)?
                        {
                            if let (Some((c1, c2)), Some(ut), Some(us)) =
                                (pending_couple, unfolded_t_const, unfolded_s_const)
                                && ut == c1 && us == c2 {
                                    self.scratch.adaptive.co_unfold.record(c1, c2);
                                }
                            return Ok(EqualityStep::Done(true));
                        }
                        if let (Some(c1), Some(c2)) = (cid_t, cid_s)
                            && c1 != c2 && self.scratch.adaptive.co_unfold.is_coupled(c1, c2) {
                                self.scratch.adaptive.metrics.co_unfold_hits += 1;
                            }
                        if unfolded_t_const.is_none() {
                            unfolded_t_const = cid_t;
                        }
                        if unfolded_s_const.is_none() {
                            unfolded_s_const = cid_s;
                        }
                        t = self.unfold_one(t)?;
                        t = self.whnf_core(t)?;
                        s = self.unfold_one(s)?;
                        s = self.whnf_core(s)?;
                    }
                }
            }
        }

        let eq = self.is_def_eq_whnf(t, s)?;
        if eq
            && let (Some((c1, c2)), Some(ut), Some(us)) =
                (pending_couple, unfolded_t_const, unfolded_s_const)
                && ut == c1 && us == c2 {
                    self.scratch.adaptive.co_unfold.record(c1, c2);
                }
        Ok(EqualityStep::Done(eq))
    }

    #[inline]
    fn delta_priority(&self, e: ExprId) -> Option<(DeltaPrio, Option<ConstId>)> {
        let mut head = e;
        while let ExprKind::App { fn_expr, .. } = self.arena.expr_kind(head) {
            head = fn_expr;
        }
        match self.arena.expr_kind(head) {
            ExprKind::FVar(fid) => {
                if matches!(self.lookup_local(fid), Some(LocalDecl { val: Some(_), .. })) {
                    Some((DeltaPrio::LocalLet, None))
                } else {
                    None
                }
            }
            ExprKind::Const { id, .. } => {
                self.get_decl(id)?;
                let m = self.meta.get(id);
                if (m & CM_KIND_MASK) == CM_KIND_DEF {
                    Some((DeltaPrio::Def(meta_hints(m)), Some(id)))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn unfold_one(&mut self, e: ExprId) -> Result<ExprId, KernelError> {
        let (head, args) = unwind_app(self.arena, e);
        match self.arena.expr_kind(head) {
            ExprKind::FVar(fid) => {
                if let Some(LocalDecl { val: Some(v), .. }) = self.lookup_local(fid) {
                    let mut out = v;
                    for a in args {
                        out = self.arena.mk_app(out, a);
                    }
                    return Ok(out);
                }
                Ok(e)
            }
            ExprKind::Const { id, levels } => {
                let lvls = levels.to_vec();
                let mut vm = Vm::new(
                    self.decls,
                    self.meta,
                    self.code,
                    self.wk,
                    &mut self.scratch.vm_caches,
                    VmConfig { fuel: self.fuel },
                );
                let mut khook = KernelKHook {
                    current_const_id: self.current_const_id,
                    decls: self.decls,
                    meta: self.meta,
                    code: self.code,
                    wk: self.wk,
                    lctx: &mut self.scratch.lctx,
                    next_fvar: &mut self.scratch.next_fvar,
                    infer_cache: &mut self.scratch.infer_cache,
                    infer_only_cache: &mut self.scratch.infer_only_cache,
                    defeq_cache: &mut self.scratch.defeq_cache,
                    adaptive: &mut self.scratch.adaptive,
                    vm_stats: &mut self.scratch.vm_stats,
                    visible_limit: self.visible_limit,
                    verified_bitmap: self.verified_bitmap,
                    allow_forward_unsafe: self.allow_forward_unsafe,
                    allowed_mutual: self.allowed_mutual,
                    allow_self_rec: self.allow_self_rec,
                    fuel: vm.fuel,
                    depth: self.depth + 1,
                    eta_depth: self.eta_depth,
                };
                let unfolded = vm.unfold_def_step(self.arena, id, &lvls, &args, &mut khook);
                self.fuel = vm.fuel;
                let s = vm.stats;
                let _ = vm;
                self.add_vm_stats(s);
                Ok(unfolded?.unwrap_or(e))
            }
            _ => Ok(e),
        }
    }

    // Congruence can force an argument that the selected case discards. Only
    // change the order for a saturated function of the form λ …, rec … #i.
    fn splits_on_parameter(&self, id: ConstId, arity: usize) -> bool {
        if self.meta.get(id) & (CM_KIND_MASK | lbc_isa::CM_IS_NAT_BUILTIN) != CM_KIND_DEF {
            return false;
        }
        let Some(ConstantInfo::Def(def)) = self.get_decl(id) else {
            return false;
        };
        let mut body = def.value;
        for _ in 0..arity {
            let ExprKind::Lam { body: inner, .. } = self.arena.expr_kind(body) else {
                return false;
            };
            body = inner;
        }
        let ExprKind::App { mut fn_expr, arg } = self.arena.expr_kind(body) else {
            return false;
        };
        if self.arena.expr_node(arg).tag != ExprTag::BVar {
            return false;
        }
        let mut prefix = 0;
        while let ExprKind::App { fn_expr: f, .. } = self.arena.expr_kind(fn_expr) {
            fn_expr = f;
            prefix += 1;
        }
        let ExprKind::Const { id, .. } = self.arena.expr_kind(fn_expr) else {
            return false;
        };
        matches!(self.get_decl(id), Some(ConstantInfo::Rec(r))
            if !r.k && r.num_minors > 1 && r.major_idx() == prefix)
    }

    // The two calls may share a very expensive discriminant. Spend at most
    // 128 units across both sides and charge even a failed probe. Only exact
    // identity after ordinary delta/iota reduction can settle the comparison.
    fn same_case_result(&mut self, t: ExprId, s: ExprId) -> Result<bool, KernelError> {
        const LIMIT: u64 = 128;
        if self.fuel < 2 * LIMIT {
            return Ok(false);
        }
        let reserved = self.fuel - LIMIT;
        self.fuel = LIMIT;
        let result = (|| {
            let left = self.unfold_one(t)?;
            let left = self.whnf_core(left)?;
            let right = self.unfold_one(s)?;
            Ok(left == self.whnf_core(right)?)
        })();
        let exhausted = self.fuel == 0;
        self.fuel += reserved;
        match result {
            Err(KernelError::Vm { err: VmError::OutOfFuel, .. }) if exhausted => Ok(false),
            other => other,
        }
    }

    fn try_same_head_args(&mut self, t: ExprId, s: ExprId) -> Result<bool, KernelError> {
        match self.compare_same_head(t, s)? {
            EqualityStep::Done(ok) => Ok(ok),
            EqualityStep::CompareArgs { a, b, .. } => self.is_def_eq(a, b),
        }
    }

    fn compare_same_head(&mut self, t: ExprId, s: ExprId) -> Result<EqualityStep, KernelError> {
        // Zero-allocation lockstep spine walk: reject arity/head mismatches without any heap Vec!
        let mut th = t;
        let mut sh = s;
        let mut stack_t = [ExprId(0); 16];
        let mut stack_s = [ExprId(0); 16];
        let mut arity = 0usize;
        let mut heap_t: Vec<ExprId> = Vec::new();
        let mut heap_s: Vec<ExprId> = Vec::new();

        loop {
            match (self.arena.expr_kind(th), self.arena.expr_kind(sh)) {
                (
                    ExprKind::App {
                        fn_expr: ft,
                        arg: at,
                    },
                    ExprKind::App {
                        fn_expr: fs,
                        arg: as_,
                    },
                ) => {
                    if arity < 16 {
                        stack_t[arity] = at;
                        stack_s[arity] = as_;
                    } else {
                        if arity == 16 {
                            heap_t.extend_from_slice(&stack_t);
                            heap_s.extend_from_slice(&stack_s);
                        }
                        heap_t.push(at);
                        heap_s.push(as_);
                    }
                    arity += 1;
                    th = ft;
                    sh = fs;
                }
                (ExprKind::App { .. }, _) | (_, ExprKind::App { .. }) => {
                    return Ok(EqualityStep::Done(false));
                }
                _ => break,
            }
        }

        let heads_eq = match (self.arena.expr_kind(th), self.arena.expr_kind(sh)) {
            (
                ExprKind::Const {
                    id: c1,
                    levels: l1,
                },
                ExprKind::Const {
                    id: c2,
                    levels: l2,
                },
            ) if c1 == c2 && l1.len() == l2.len() => {
                let n = l1.len();
                if n == 0 {
                    true
                } else if n <= 8 {
                    let mut b1 = [LevelId(0); 8];
                    let mut b2 = [LevelId(0); 8];
                    b1[..n].copy_from_slice(l1);
                    b2[..n].copy_from_slice(l2);
                    b1[..n]
                        .iter()
                        .zip(b2[..n].iter())
                        .all(|(&a, &b)| self.levels_equiv(a, b))
                } else {
                    let v1 = l1.to_vec();
                    let v2 = l2.to_vec();
                    v1.iter()
                        .zip(v2.iter())
                        .all(|(&a, &b)| self.levels_equiv(a, b))
                }
            }
            (ExprKind::FVar(a), ExprKind::FVar(b)) if a == b => true,
            _ => false,
        };
        if !heads_eq {
            return Ok(EqualityStep::Done(false));
        }
        if arity == 0 {
            return Ok(EqualityStep::Done(true));
        }
        let (ta, sa) = if arity <= 16 {
            (&stack_t[..arity], &stack_s[..arity])
        } else {
            (heap_t.as_slice(), heap_s.as_slice())
        };
        if arity >= 2
            && ta != sa
            && let ExprKind::Const { id, .. } = self.arena.expr_kind(th)
            && self.splits_on_parameter(id, arity)
            && self.same_case_result(t, s)?
        {
            return Ok(EqualityStep::Done(true));
        }
        // Arguments are stored last-to-first. Compare the prefix in binder
        // order and leave the final argument to the caller's work stack.
        for i in (1..arity).rev() {
            if !self.is_def_eq(ta[i], sa[i])? {
                return Ok(EqualityStep::Done(false));
            }
        }
        if ta[0] == sa[0] {
            return Ok(EqualityStep::Done(true));
        }
        Ok(EqualityStep::CompareArgs {
            left: t,
            right: s,
            a: ta[0],
            b: sa[0],
        })
    }

    // Reopening the same binder with fresh IDs defeats memoization of a
    // shared proof DAG. Reuse only assumption variables, never local lets.
    // The exact domain (including outer fvars) fixes the type, and the
    // context depth keeps simultaneously live binders distinct.
    fn push_eq_local(&mut self, ty: ExprId) -> ExprId {
        let key = (ty, self.lctx_len() as u32);
        if let Some(id) = self.scratch.eq_locals.get(key) {
            self.scratch.lctx.push(LocalDecl { id, ty, val: None });
            return self.arena.mk_fvar(id);
        }
        self.scratch.eq_locals.insert(key, self.scratch.next_fvar);
        self.push_local(ty, None)
    }

    fn is_def_eq_whnf(&mut self, t: ExprId, s: ExprId) -> Result<bool, KernelError> {
        if t == s {
            return Ok(true);
        }

        match (self.as_nat_lit(t), self.as_nat_lit(s)) {
            (Some(a), Some(b)) => return Ok(a == b),
            (Some(n), None) => return self.def_eq_nat_vs_expr(n, s),
            (None, Some(n)) => return self.def_eq_nat_vs_expr(n, t),
            (None, None) => {}
        }

        let structural = match (self.arena.expr_kind(t), self.arena.expr_kind(s)) {
            (ExprKind::Sort(u), ExprKind::Sort(v)) => self.levels_equiv(u, v),
            (ExprKind::FVar(a), ExprKind::FVar(b)) => a == b,
            (ExprKind::LitStr(a), ExprKind::LitStr(b)) => a == b,
            (
                ExprKind::Const {
                    id: c1,
                    levels: l1,
                },
                ExprKind::Const {
                    id: c2,
                    levels: l2,
                },
            ) => {
                if c1 != c2 || l1.len() != l2.len() {
                    false
                } else {
                    let v1 = l1.to_vec();
                    let v2 = l2.to_vec();
                    v1.iter()
                        .zip(v2.iter())
                        .all(|(&a, &b)| self.levels_equiv(a, b))
                }
            }
            (
                ExprKind::Proj {
                    type_id: t1,
                    field_idx: i1,
                    struct_expr: s1,
                },
                ExprKind::Proj {
                    type_id: t2,
                    field_idx: i2,
                    struct_expr: s2,
                },
            ) => t1 == t2 && i1 == i2 && self.is_def_eq(s1, s2)?,

            (
                ExprKind::Pi {
                    binder_type: d1,
                    body: b1,
                    ..
                },
                ExprKind::Pi {
                    binder_type: d2,
                    body: b2,
                    ..
                },
            ) => {
                if !self.is_def_eq(d1, d2)? {
                    return Ok(false);
                }
                let saved = self.lctx_len();
                let fv = self.push_eq_local(d1);
                let ob1 = instantiate_one(self.arena, b1, fv);
                let ob2 = instantiate_one(self.arena, b2, fv);
                let ok = self.is_def_eq(ob1, ob2)?;
                self.truncate_lctx(saved);
                return Ok(ok);
            }

            (
                ExprKind::Lam {
                    binder_type: d1,
                    body: b1,
                    ..
                },
                ExprKind::Lam { body: b2, .. },
            ) => {
                let saved = self.lctx_len();
                let fv = self.push_eq_local(d1);
                let ob1 = instantiate_one(self.arena, b1, fv);
                let ob2 = instantiate_one(self.arena, b2, fv);
                let ok = self.is_def_eq(ob1, ob2)?;
                self.truncate_lctx(saved);
                return Ok(ok);
            }

            (
                ExprKind::Lam {
                    binder_type: d,
                    body: b,
                    ..
                },
                _,
            ) => {
                let saved = self.lctx_len();
                let fv = self.push_eq_local(d);
                let ob = instantiate_one(self.arena, b, fv);
                let s_app = self.arena.mk_app(s, fv);
                let ok = self.is_def_eq(ob, s_app)?;
                self.truncate_lctx(saved);
                return Ok(ok);
            }
            (
                _,
                ExprKind::Lam {
                    binder_type: d,
                    body: b,
                    ..
                },
            ) => {
                let saved = self.lctx_len();
                let fv = self.push_eq_local(d);
                let ob = instantiate_one(self.arena, b, fv);
                let t_app = self.arena.mk_app(t, fv);
                let ok = self.is_def_eq(t_app, ob)?;
                self.truncate_lctx(saved);
                return Ok(ok);
            }

            _ => {
                if self.arena.expr_node(t).tag == ExprTag::App
                    && self.arena.expr_node(s).tag == ExprTag::App
                {
                    let (th, ta) = unwind_app(self.arena, t);
                    let (sh, sa) = unwind_app(self.arena, s);
                    if ta.len() == sa.len() && self.is_def_eq_whnf(th, sh)? {
                        let mut all_ok = true;
                        for (&a, &b) in ta.iter().zip(sa.iter()) {
                            if !self.is_def_eq(a, b)? {
                                all_ok = false;
                                break;
                            }
                        }
                        if all_ok {
                            return Ok(true);
                        }
                    }
                }
                false
            }
        };
        if structural {
            return Ok(true);
        }
        // Unit-like & single-ctor structure eta applies even to 0-arg `Const`s (`Unit.unit = x`)!
        if self.try_struct_eta(t, s)? || self.try_struct_eta(s, t)? {
            return Ok(true);
        }
        // String literal vs `String.ofList` or `String` constructor (Lean 4 `try_string_lit_expansion`).
        if self.try_string_lit_expansion(t, s)? {
            return Ok(true);
        }
        // Unit-like structure defeq (`t ≡ s` for two arbitrary terms of a 0-field structure).
        if self.try_unit_like(t, s)? {
            return Ok(true);
        }
        Ok(false)
    }

    /// Mirrors Lean 4 `try_string_lit_expansion` (`ExprDefEq.lean` / kernel `is_def_eq_core`):
    /// expands a string literal `LitStr` via `String.ofList` when compared against either
    /// `String.ofList ...` or a constructor application of `String` (never expanding two literals
    /// against each other).
    fn try_string_lit_expansion(&mut self, t: ExprId, s: ExprId) -> Result<bool, KernelError> {
        let Some(of_list_id) = self.wk.string_of_list else {
            return Ok(false);
        };
        let (lit_sid, other) = match (self.arena.expr_kind(t), self.arena.expr_kind(s)) {
            (ExprKind::LitStr(_), ExprKind::LitStr(_)) => return Ok(false),
            (ExprKind::LitStr(sid), _) => (sid, s),
            (_, ExprKind::LitStr(sid)) => (sid, t),
            _ => return Ok(false),
        };
        let mut head = other;
        while let ExprKind::App { fn_expr, .. } = self.arena.expr_kind(head) {
            head = fn_expr;
        }
        let matches_target = match self.arena.expr_kind(head) {
            ExprKind::Const { id, .. } if id == of_list_id => true,
            ExprKind::Const { id, .. } => {
                matches!(self.get_decl(id), Some(ConstantInfo::Ctor(cv)) if Some(cv.induct) == self.wk.string)
            }
            _ => false,
        };
        if !matches_target {
            return Ok(false);
        }
        if let Some(expanded) = lbc_vm::string_lit_to_ctor(
            self.arena,
            self.wk,
            lit_sid,
            &mut self.scratch.vm_caches.str_char_buf,
        ) {
            return self.is_def_eq(expanded, other);
        }
        Ok(false)
    }

    /// Cancel only actual Nat.succ constructors. The VM remains responsible
    /// for exposing successors through the definitions of arithmetic operations.
    fn nat_succ_arg(&self, e: ExprId) -> Option<ExprId> {
        if let ExprKind::App { fn_expr, arg } = self.arena.expr_kind(e)
            && let ExprKind::Const { id, levels: [] } = self.arena.expr_kind(fn_expr)
            && self.wk.nat_succ == Some(id)
        {
            return Some(arg);
        }
        None
    }

    fn charge_comparison_step(&mut self) -> Result<(), KernelError> {
        // Traversal still costs fuel when both WHNFs came from caches.
        self.fuel = self.fuel.checked_sub(1).ok_or(VmError::OutOfFuel)?;
        Ok(())
    }

    fn as_nat_lit(&self, e: ExprId) -> Option<BigNat> {
        match self.arena.expr_kind(e) {
            ExprKind::LitNatSmall(v) => Some(BigNat::from_u64(v)),
            ExprKind::LitNatBig(b) => Some(self.arena.get_bignat(b).clone()),
            _ => None,
        }
    }

    fn def_eq_nat_vs_expr(&mut self, n: BigNat, mut other: ExprId) -> Result<bool, KernelError> {
        // Count successors without interning a new (possibly large) numeral
        // for every predecessor. The u64 fuel budget bounds the counter.
        let mut offset = 0;
        while let Some(arg) = self.nat_succ_arg(other) {
            if n.to_u64() == Some(offset) {
                return Ok(false);
            }
            self.charge_comparison_step()?;
            offset += 1;
            other = self.whnf_core(arg)?;
            // A literal never unfolds. Follow the same one-sided lazy delta
            // steps as is_def_eq_core, including local lets and open operands.
            while self.delta_priority(other).is_some() {
                let unfolded = self.unfold_one(other)?;
                other = self.whnf_core(unfolded)?;
            }
        }
        if let Some(base) = self.as_nat_lit(other) {
            return Ok(n == base.add(&BigNat::from_u64(offset)));
        }
        Ok(n.to_u64() == Some(offset)
            && matches!(self.arena.expr_kind(other),
                ExprKind::Const { id, levels: [] } if self.wk.nat_zero == Some(id)))
    }

    fn try_struct_eta(&mut self, ctor_side: ExprId, other: ExprId) -> Result<bool, KernelError> {
        // Zero-allocation fast head probe before unwinding arguments!
        let mut head = ctor_side;
        let mut argc = 0usize;
        while let ExprKind::App { fn_expr, .. } = self.arena.expr_kind(head) {
            head = fn_expr;
            argc += 1;
        }
        let ExprKind::Const { id: ctor_id, .. } = self.arena.expr_kind(head) else {
            return Ok(false);
        };
        let Some(ConstantInfo::Ctor(cval)) = self.get_decl(ctor_id) else {
            return Ok(false);
        };
        if (self.meta.get(cval.induct) & CM_IS_STRUCT_IND) == 0 {
            return Ok(false);
        }
        if argc != (cval.num_params + cval.num_fields) as usize {
            return Ok(false);
        }
        let (_, args) = unwind_app(self.arena, ctor_side);
        let ty1 = self.infer_type_only(ctor_side)?;
        let ty2 = self.infer_type_only(other)?;
        if !self.is_def_eq(ty1, ty2)? {
            return Ok(false);
        }
        for i in 0..cval.num_fields {
            let field_val = args[(cval.num_params + i) as usize];
            let proj = self.arena.mk_proj(cval.induct, i, other);
            if !self.is_def_eq(field_val, proj)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Mirrors Lean 4 `type_checker::is_def_eq_unit_like`:
    /// Two arbitrary terms `t` and `s` whose types are definitionally equal to the same
    /// structure-like inductive (`!is_rec`, 1 constructor, 0 indices) with `num_fields == 0`
    /// (e.g., `PUnit.{u}`, `Unit`) are definitionally equal even when neither side is a ctor.
    fn try_unit_like(&mut self, t: ExprId, s: ExprId) -> Result<bool, KernelError> {
        let t_ty = self.infer_type_only(t)?;
        let t_ty = self.whnf(t_ty)?;
        let mut head = t_ty;
        while let ExprKind::App { fn_expr, .. } = self.arena.expr_kind(head) {
            head = fn_expr;
        }
        let ExprKind::Const { id, .. } = self.arena.expr_kind(head) else {
            return Ok(false);
        };
        if (self.meta.get(id) & CM_IS_STRUCT_IND) == 0 {
            return Ok(false);
        }
        let Some(ConstantInfo::Induct(ival)) = self.get_decl(id) else {
            return Ok(false);
        };
        let Some(&ctor_id) = ival.ctors.first() else {
            return Ok(false);
        };
        let Some(ConstantInfo::Ctor(cval)) = self.get_decl(ctor_id) else {
            return Ok(false);
        };
        if cval.num_fields != 0 {
            return Ok(false);
        }
        let s_ty = self.infer_type_only(s)?;
        self.is_def_eq(t_ty, s_ty)
    }

    fn check_level_bounds(arena: &Arena, l: LevelId, max_lp: usize) -> bool {
        match arena.levels[l.0 as usize] {
            LevelNode::Zero => true,
            LevelNode::Param(p) => (p as usize) < max_lp,
            LevelNode::ParamName(_) => false,
            LevelNode::Succ(u) => Self::check_level_bounds(arena, u, max_lp),
            LevelNode::Max(u, v) | LevelNode::IMax(u, v) => {
                Self::check_level_bounds(arena, u, max_lp)
                    && Self::check_level_bounds(arena, v, max_lp)
            }
        }
    }

    /// 1-cycle fast-path input well-formedness check: rejects top-level FVars, loose BVars,
    /// and out-of-bounds/unbound universe level parameters.
    fn check_input_expr_wf(
        &mut self,
        const_id: ConstId,
        root: ExprId,
        max_lp: usize,
    ) -> Result<(), KernelError> {
        let node = self.arena.expr_node(root);
        if node.has_fvar() {
            return Err(KernelError::FreeVarInInput(const_id));
        }
        if node.has_loose_bvars() {
            return Err(KernelError::LooseBVarInInput(const_id));
        }
        if !node.has_level_param() {
            return Ok(());
        }
        self.scratch.wf_seen.clear();
        self.scratch.wf_stack.clear();
        self.scratch.wf_stack.push(root);
        while let Some(e) = self.scratch.wf_stack.pop() {
            if !self.arena.expr_node(e).has_level_param() || !self.scratch.wf_seen.insert(e) {
                continue;
            }
            match self.arena.expr_kind(e) {
                ExprKind::Sort(u) => {
                    if !Self::check_level_bounds(self.arena, u, max_lp) {
                        return Err(KernelError::UnboundLevelParam(const_id));
                    }
                }
                ExprKind::Const { levels, .. } => {
                    for &l in levels {
                        if !Self::check_level_bounds(self.arena, l, max_lp) {
                            return Err(KernelError::UnboundLevelParam(const_id));
                        }
                    }
                }
                ExprKind::App { fn_expr, arg } => {
                    self.scratch.wf_stack.push(fn_expr);
                    self.scratch.wf_stack.push(arg);
                }
                ExprKind::Lam {
                    binder_type, body, ..
                }
                | ExprKind::Pi {
                    binder_type, body, ..
                } => {
                    self.scratch.wf_stack.push(binder_type);
                    self.scratch.wf_stack.push(body);
                }
                ExprKind::Let { ty, val, body, .. } => {
                    self.scratch.wf_stack.push(ty);
                    self.scratch.wf_stack.push(val);
                    self.scratch.wf_stack.push(body);
                }
                ExprKind::Proj { struct_expr, .. } => {
                    self.scratch.wf_stack.push(struct_expr);
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn verify_quot(&mut self, v: &QuotVal) -> Result<(), KernelError> {
        let expected_lp = match v.kind {
            QuotKind::Type | QuotKind::Ctor | QuotKind::Ind => 1,
            QuotKind::Lift => 2,
        };
        if v.header.level_params.len() != expected_lp {
            return Err(KernelError::InvalidQuot {
                name: self.current_name(),
                reason: "unexpected universe parameter count on Quot constant",
            });
        }
        let u = self.arena.lvl_param(0);
        let prop = self.arena.mk_sort(self.arena.lvl_zero());
        let su = self.arena.mk_sort(u);
        let b0 = self.arena.mk_bvar(0);
        let b1 = self.arena.mk_bvar(1);
        let b2 = self.arena.mk_bvar(2);
        let b3 = self.arena.mk_bvar(3);
        let b4 = self.arena.mk_bvar(4);
        let n0 = NameId(0);
        let bi_imp = BinderInfo::Implicit;
        let bi_def = BinderInfo::Default;

        // α → α → Prop (under binder α : Sort u)
        let rel_ty = {
            let inner = self.arena.mk_pi(n0, b1, prop, bi_def);
            self.arena.mk_pi(n0, b0, inner, bi_def)
        };

        let expected = match v.kind {
            QuotKind::Type => {
                // {α : Sort u} → (α → α → Prop) → Sort u
                let p1 = self.arena.mk_pi(n0, rel_ty, su, bi_def);
                self.arena.mk_pi(n0, su, p1, bi_imp)
            }
            QuotKind::Ctor => {
                // {α : Sort u} → (r : α → α → Prop) → α → Quot.{u} α r
                let Some(quot_id) = self.wk.quot else {
                    return Err(KernelError::InvalidQuot {
                        name: self.current_name(),
                        reason: "Quot.mk declared before Quot",
                    });
                };
                if !self.is_const_visible(quot_id) {
                    return Err(KernelError::ForwardOrSelfRef {
                        decl: v.header.id,
                        target: quot_id,
                    });
                }
                let q = self.arena.mk_const(quot_id, &[u]);
                let q_a = self.arena.mk_app(q, b2);
                let q_a_r = self.arena.mk_app(q_a, b1);
                let p2 = self.arena.mk_pi(n0, b1, q_a_r, bi_def);
                let p1 = self.arena.mk_pi(n0, rel_ty, p2, bi_def);
                self.arena.mk_pi(n0, su, p1, bi_imp)
            }
            QuotKind::Lift => {
                // {α : Sort u} → {r : α → α → Prop} → {β : Sort v} → (f : α → β) →
                //   (∀ (a b : α), r a b → Eq.{v} β (f a) (f b)) → Quot.{u} α r → β
                let (Some(quot_id), Some(eq_id)) = (self.wk.quot, self.wk.eq) else {
                    return Err(KernelError::InvalidQuot {
                        name: self.current_name(),
                        reason: "Quot.lift requires prior Quot and Eq",
                    });
                };
                if !self.is_const_visible(quot_id) {
                    return Err(KernelError::ForwardOrSelfRef {
                        decl: v.header.id,
                        target: quot_id,
                    });
                }
                if !self.is_const_visible(eq_id) {
                    return Err(KernelError::ForwardOrSelfRef {
                        decl: v.header.id,
                        target: eq_id,
                    });
                }
                let lv = self.arena.lvl_param(1);
                let sv = self.arena.mk_sort(lv);
                let b5 = self.arena.mk_bvar(5);
                // Under α=b2, r=b1, β=b0: f : α → β
                let f_ty = self.arena.mk_pi(n0, b2, b1, bi_def);
                // Under α=b3, r=b2, β=b1, f=b0:
                //   ∀ (a : α=b3) (b : α=b4) (_ : r=b4 a=b1 b=b0), Eq.{v} β=b4 (f=b3 a=b2) (f=b3 b=b1)
                let eq_c = self.arena.mk_const(eq_id, &[lv]);
                let fa = self.arena.mk_app(b3, b2);
                let fb = self.arena.mk_app(b3, b1);
                let eq_b = self.arena.mk_app(eq_c, b4);
                let eq_b_fa = self.arena.mk_app(eq_b, fa);
                let eq_b_fa_fb = self.arena.mk_app(eq_b_fa, fb);
                let r_a = self.arena.mk_app(b4, b1);
                let r_a_b = self.arena.mk_app(r_a, b0);
                let h_inner1 = self.arena.mk_pi(n0, r_a_b, eq_b_fa_fb, bi_def);
                let h_inner2 = self.arena.mk_pi(n0, b4, h_inner1, bi_def);
                let h_ty = self.arena.mk_pi(n0, b3, h_inner2, bi_def);
                // Under α=b4, r=b3, β=b2, f=b1, h=b0: Quot.{u} α r → β (shifted by 1 -> b3)
                let q = self.arena.mk_const(quot_id, &[u]);
                let q_a = self.arena.mk_app(q, b4);
                let q_a_r = self.arena.mk_app(q_a, b3);
                let _ = b5;
                let p5 = self.arena.mk_pi(n0, q_a_r, b3, bi_def);
                let p4 = self.arena.mk_pi(n0, h_ty, p5, bi_def);
                let p3 = self.arena.mk_pi(n0, f_ty, p4, bi_def);
                let p2 = self.arena.mk_pi(n0, sv, p3, bi_imp);
                let p1 = self.arena.mk_pi(n0, rel_ty, p2, bi_imp);
                self.arena.mk_pi(n0, su, p1, bi_imp)
            }
            QuotKind::Ind => {
                // {α : Sort u} → {r : α → α → Prop} → {β : Quot.{u} α r → Prop} →
                //   (∀ (a : α), β (Quot.mk.{u} α r a)) → ∀ (q : Quot.{u} α r), β q
                let (Some(quot_id), Some(qmk_id)) = (self.wk.quot, self.wk.quot_mk) else {
                    return Err(KernelError::InvalidQuot {
                        name: self.current_name(),
                        reason: "Quot.ind requires prior Quot and Quot.mk",
                    });
                };
                if !self.is_const_visible(quot_id) {
                    return Err(KernelError::ForwardOrSelfRef {
                        decl: v.header.id,
                        target: quot_id,
                    });
                }
                if !self.is_const_visible(qmk_id) {
                    return Err(KernelError::ForwardOrSelfRef {
                        decl: v.header.id,
                        target: qmk_id,
                    });
                }
                let q = self.arena.mk_const(quot_id, &[u]);
                // Under α=b1, r=b0: β : Quot.{u} α r → Prop
                let q_a1 = self.arena.mk_app(q, b1);
                let q_a1_r = self.arena.mk_app(q_a1, b0);
                let beta_ty = self.arena.mk_pi(n0, q_a1_r, prop, bi_def);
                // Under α=b2, r=b1, β=b0: ∀ (a : α=b2), β=b1 (Quot.mk.{u} α=b3 r=b2 a=b0)
                let qmk = self.arena.mk_const(qmk_id, &[u]);
                let qmk_a = self.arena.mk_app(qmk, b3);
                let qmk_a_r = self.arena.mk_app(qmk_a, b2);
                let qmk_a_r_a = self.arena.mk_app(qmk_a_r, b0);
                let beta_qmk = self.arena.mk_app(b1, qmk_a_r_a);
                let h_ty = self.arena.mk_pi(n0, b2, beta_qmk, bi_def);
                // Under α=b3, r=b2, β=b1, h=b0: ∀ (q : Quot.{u} α=b3 r=b2), β=b2 q=b0
                let q_a3 = self.arena.mk_app(q, b3);
                let q_a3_r = self.arena.mk_app(q_a3, b2);
                let beta_q = self.arena.mk_app(b2, b0);
                let p4 = self.arena.mk_pi(n0, q_a3_r, beta_q, bi_def);
                let p3 = self.arena.mk_pi(n0, h_ty, p4, bi_def);
                let p2 = self.arena.mk_pi(n0, beta_ty, p3, bi_imp);
                let p1 = self.arena.mk_pi(n0, rel_ty, p2, bi_imp);
                self.arena.mk_pi(n0, su, p1, bi_imp)
            }
        };

        if !self.is_def_eq(v.header.ty, expected)? {
            return Err(KernelError::InvalidQuot {
                name: self.current_name(),
                reason: "Quot constant type does not match canonical Lean 4 quotient type",
            });
        }
        Ok(())
    }

    // =========================================================================
    // Declaration Verification (Zero Hot-Path Allocations)
    // =========================================================================

    pub fn verify_decl(
        &mut self,
        decl: &'a ConstantInfo,
        idx: usize,
        opts: VerifyOptions,
    ) -> Result<(), KernelError> {
        let h = decl.header();
        if h.id.0 as usize != idx {
            return Err(KernelError::UnknownConst(h.id));
        }

        // Duplicate universe level parameter check (slice scan — typically 0..4 params, zero alloc!).
        let lps = &h.level_params;
        for i in 0..lps.len() {
            for j in (i + 1)..lps.len() {
                if lps[i] == lps[j] {
                    return Err(KernelError::DuplicateLevelParam(h.id));
                }
            }
        }

        self.scratch.reset_for_decl();
        self.current_const_id = h.id;
        self.current_name_id = h.name;
        self.current_is_safe = opts.check_unsafe && !decl.is_unsafe();
        self.allow_forward_unsafe = decl.is_unsafe();
        self.visible_limit = idx;
        self.allowed_mutual = None;
        self.allow_self_rec = None;
        self.fuel = opts.fuel_per_decl;
        self.depth = 0;
        self.eta_depth = 0;

        // Input well-formedness: reject top-level FVars, loose BVars, and unbound Level::Param(i).
        self.check_input_expr_wf(h.id, h.ty, lps.len())?;

        match decl {
            ConstantInfo::Axiom(v) => {
                self.ensure_sort_type(v.header.ty)?;
            }
            ConstantInfo::Def(v) => {
                self.check_input_expr_wf(h.id, v.value, lps.len())?;
                self.ensure_sort_type(v.header.ty)?;
                // Both `Unsafe` and `Partial` (`._unsafe_rec`) are quarantined via `is_unsafe() == true`
                // so NO safe declaration can ever depend on them.
                self.current_is_safe = opts.check_unsafe && v.safety == DefinitionSafety::Safe;
                self.allow_forward_unsafe = v.safety != DefinitionSafety::Safe;
                let val_ty = self.infer_type(v.value)?;
                if !self.is_def_eq(val_ty, v.header.ty)? {
                    return Err(KernelError::TypeMismatch {
                        const_name: self.current_name(),
                        expected: v.header.ty,
                        actual: val_ty,
                    });
                }
            }
            ConstantInfo::Thm(v) => {
                self.check_input_expr_wf(h.id, v.value, lps.len())?;
                let s = self.ensure_sort_type(v.header.ty)?;
                if !level::is_zero(self.arena, s) {
                    return Err(KernelError::TypeMismatch {
                        const_name: self.current_name(),
                        expected: self.arena.mk_sort(LevelId(0)),
                        actual: self.arena.mk_sort(s),
                    });
                }
                let val_ty = self.infer_type(v.value)?;
                if !self.is_def_eq(val_ty, v.header.ty)? {
                    return Err(KernelError::TypeMismatch {
                        const_name: self.current_name(),
                        expected: v.header.ty,
                        actual: val_ty,
                    });
                }
            }
            ConstantInfo::Opaque(v) => {
                self.check_input_expr_wf(h.id, v.value, lps.len())?;
                self.ensure_sort_type(v.header.ty)?;
                let val_ty = self.infer_type(v.value)?;
                if !self.is_def_eq(val_ty, v.header.ty)? {
                    return Err(KernelError::TypeMismatch {
                        const_name: self.current_name(),
                        expected: v.header.ty,
                        actual: val_ty,
                    });
                }
            }
            ConstantInfo::Quot(v) => {
                self.ensure_sort_type(v.header.ty)?;
                self.verify_quot(v)?;
            }
            ConstantInfo::Induct(v) => {
                inductive::verify_inductive(self, v)?;
            }
            ConstantInfo::Ctor(v) => {
                let Some(ConstantInfo::Induct(ind)) = self.get_decl(v.induct) else {
                    return Err(KernelError::InvalidConstructor {
                        name: self.current_name(),
                        reason: "constructor does not belong to an InductiveVal",
                    });
                };
                if !self.is_const_visible(v.induct) {
                    return Err(KernelError::ForwardOrSelfRef {
                        decl: v.header.id,
                        target: v.induct,
                    });
                }
                if ind.ctors.get(v.cidx as usize) != Some(&v.header.id) {
                    return Err(KernelError::InvalidConstructor {
                        name: self.current_name(),
                        reason: "orphan constructor not listed at cidx in parent inductive",
                    });
                }
                if v.num_params != ind.num_params
                    || v.header.level_params.len() != ind.header.level_params.len()
                {
                    return Err(KernelError::InvalidConstructor {
                        name: self.current_name(),
                        reason: "constructor params or level params disagree with parent inductive",
                    });
                }
                self.allowed_mutual = Some(&ind.all);
                self.ensure_sort_type(v.header.ty)?;
                self.allowed_mutual = None;
            }
            ConstantInfo::Rec(v) => {
                for rule in &v.rules {
                    self.check_input_expr_wf(h.id, rule.rhs, lps.len())?;
                }
                inductive::verify_recursor(self, v)?;
            }
        }
        Ok(())
    }
}

#[derive(Copy, Clone, Debug)]
enum DeltaPrio {
    LocalLet,
    Def(ReducibilityHints),
}

impl DeltaPrio {
    #[inline]
    fn should_unfold_before(self, other: Self) -> bool {
        match (self, other) {
            (Self::LocalLet, Self::LocalLet) => false,
            (Self::LocalLet, _) => true,
            (_, Self::LocalLet) => false,
            (Self::Def(a), Self::Def(b)) => a.should_unfold_before(b),
        }
    }
}

pub(crate) fn register_names(
    arena: &Arena,
    decls: &[ConstantInfo],
    start: usize,
    names: &mut GenMap<NameId, ConstId>,
) -> Result<(), KernelError> {
    for (i, decl) in decls.iter().enumerate().skip(start) {
        let name = decl.header().name;
        let id = ConstId(i as u32);
        if names.get(name).is_some_and(|prev| prev != id) {
            return Err(KernelError::DuplicateDeclaration(diagnostic_name(arena, name)));
        }
        names.insert(name, id);
        inductive::check_rec_slot(arena, decls, names, decl)?;
    }
    Ok(())
}

/// Verify a single declaration incrementally in-place inside `ScratchArena` **without**
/// running apoptosis or adaptive horizon melting yet.
///
/// Callers may run pre-apoptosis analysis (e.g. axiom taint, unused-hypothesis detection,
/// dependency-cone extraction) on the still-live `ScratchArena` proof body before calling
/// [`finish_decl`].
#[allow(clippy::too_many_arguments)]
#[inline]
pub fn verify_decl_in_scratch(
    arena: &mut Arena,
    decls: &[ConstantInfo],
    meta: &ConstMetaTable,
    code: &[u32],
    wk: &WellKnown,
    scratch: &mut KernelScratch,
    verified_bitmap: Option<&[u64]>,
    idx: usize,
    opts: VerifyOptions,
) -> Result<(), KernelError> {
    let decl = &decls[idx];
    let prev_scratch = arena.enter_scratch();
    let res = {
        let mut tc = TypeChecker::new(arena, decls, meta, code, wk, scratch, opts);
        tc.verified_bitmap = verified_bitmap;
        match tc.verify_decl(decl, idx, opts) {
            Ok(()) => Ok(()),
            Err(mut err) => {
                if let KernelError::Vm { const_name, .. } = &mut err
                    && const_name.is_empty() {
                        *const_name = diagnostic_name(tc.arena, decl.header().name);
                    }
                Err(err)
            }
        }
    };
    arena.set_scratch_mode(prev_scratch);
    res
}

/// Execute O(1) **Apoptosis** on `ScratchArena` and run the 64-byte adaptive **Horizon Melting**
/// controller after verifying (and optionally analyzing) a declaration.
#[inline]
pub fn finish_decl(arena: &mut Arena, scratch: &mut KernelScratch) {
    let pruned = arena.apoptosis();
    scratch.adaptive.metrics.exprs_pruned += pruned as u64;
    scratch.adaptive.sync_and_maybe_melt(&mut scratch.vm_caches);
}

/// Verify a single declaration incrementally in-place inside `ScratchArena`, then execute
/// O(1) **Apoptosis** + adaptive **Horizon Melting** so transient verification nodes never
/// pollute `PermArena`.
///
/// When `verified_bitmap` is `Some(bm)`, only already-verified constants in `bm` (plus valid
/// mutual inductive families) are visible; when `None`, strict prefix `0..idx` applies.
#[allow(clippy::too_many_arguments)]
#[inline]
pub fn verify_decl_with_bitmap(
    arena: &mut Arena,
    decls: &[ConstantInfo],
    meta: &ConstMetaTable,
    code: &[u32],
    wk: &WellKnown,
    scratch: &mut KernelScratch,
    verified_bitmap: Option<&[u64]>,
    idx: usize,
    opts: VerifyOptions,
) -> Result<(), KernelError> {
    let res = verify_decl_in_scratch(
        arena,
        decls,
        meta,
        code,
        wk,
        scratch,
        verified_bitmap,
        idx,
        opts,
    );
    finish_decl(arena, scratch);
    res
}

/// Convenience wrapper for prefix-ordered streaming verification (`0..idx` visible).
#[allow(clippy::too_many_arguments)]
#[inline]
pub fn verify_decl_streaming(
    arena: &mut Arena,
    decls: &[ConstantInfo],
    meta: &ConstMetaTable,
    code: &[u32],
    wk: &WellKnown,
    scratch: &mut KernelScratch,
    idx: usize,
    opts: VerifyOptions,
) -> Result<(), KernelError> {
    verify_decl_with_bitmap(arena, decls, meta, code, wk, scratch, None, idx, opts)
}

/// Verify an arbitrary-order slice of declarations in demand-driven topological order:
/// guarantees EVERY non-unsafe, non-inductive-family dependency is verified BEFORE any
/// dependent, and immediately rejects self-references and dependency cycles (`ForwardOrSelfRef`).
#[allow(clippy::too_many_arguments)]
pub fn verify_all_topological<F: FnMut(&Arena, usize)>(
    arena: &mut Arena,
    decls: &[ConstantInfo],
    meta: &ConstMetaTable,
    code: &[u32],
    wk: &WellKnown,
    scratch: &mut KernelScratch,
    opts: VerifyOptions,
    mut on_verified: F,
) -> Result<usize, KernelError> {
    let n = decls.len();
    register_names(arena, decls, 0, &mut GenMap::with_capacity(n))?;
    let mut state: Vec<u8> = alloc::vec![0u8; n]; // 0 = unvisited, 1 = visiting, 2 = verified
    let mut verified_bits: Vec<u64> = alloc::vec![0u64; n.div_ceil(64) + 1];
    let mut stack: Vec<usize> = Vec::with_capacity(64);
    let mut pending = Vec::new();
    let mut count = 0usize;

    for root in 0..n {
        if state[root] == 2 {
            continue;
        }
        stack.push(root);
        while let Some(&cur) = stack.last() {
            if state[cur] == 2 {
                stack.pop();
                continue;
            }
            if state[cur] == 0 {
                state[cur] = 1;
                scratch.collect_pending_refs(arena, &decls[cur], &state, &mut pending);
                if !pending.is_empty() {
                    // Keep siblings unseen until popped so they can depend on each other.
                    stack.extend(pending.drain(..).rev());
                    continue;
                }
            }
            match verify_decl_with_bitmap(
                arena,
                decls,
                meta,
                code,
                wk,
                scratch,
                Some(&verified_bits),
                cur,
                opts,
            ) {
                Ok(()) => {
                    state[cur] = 2;
                    verified_bits[cur >> 6] |= 1u64 << (cur & 63);
                    on_verified(arena, cur);
                    count += 1;
                    stack.pop();
                }
                Err(KernelError::ForwardOrSelfRef { target, .. }) => {
                    let tidx = target.0 as usize;
                    if tidx < n && state[tidx] == 0 {
                        stack.push(tidx);
                    } else {
                        return Err(KernelError::ForwardOrSelfRef {
                            decl: ConstId(cur as u32),
                            target,
                        });
                    }
                }
                Err(e) => return Err(e),
            }
        }
    }
    Ok(count)
}

/// Verifies every declaration in a `.lbc` bundle in-place (zero `decls.clone()`!) using
/// TCB-recompiled bytecode (ignoring untrusted `.lbc` code sections), topological cycle
/// enforcement, `ScratchArena` apoptosis, and `ConstMetaTable` Holland-schema dispatch.
pub fn verify_bundle(
    bundle: &mut Bundle,
    opts: VerifyOptions,
) -> Result<VerifyReport, KernelError> {
    // Recompile bytecode inside the TCB from verified Def/Rec expression terms!
    bundle.code = recompile_trusted_bytecode(&bundle.arena, &mut bundle.decls);
    let (wk, meta) = WellKnown::resolve_with_meta(&bundle.arena, &bundle.decls);
    let mut scratch = KernelScratch::new();
    let mut report = VerifyReport::default();

    let decls = &bundle.decls;
    let verified = verify_all_topological(
        &mut bundle.arena,
        decls,
        &meta,
        &bundle.code,
        &wk,
        &mut scratch,
        opts,
        |arena, i| {
            if let ConstantInfo::Axiom(ax) = &decls[i] {
                report.axioms_used.push(arena.format_name(ax.header.name));
            }
        },
    )?;
    report.decls_verified = verified;
    report.vm_stats = scratch.vm_stats;
    report.adaptive_metrics = scratch.adaptive.metrics;
    Ok(report)
}
