use crate::rewrite::CertifiedRewriteTable;
use crate::subst::{inst_expr_levels, inst_level, instantiate_bvars_rev};
use crate::value::{NeutralHead, VmVal};
use crate::well_known::WellKnown;
use alloc::boxed::Box;
use alloc::vec;
use alloc::vec::Vec;
use core::fmt;
use lbc_isa::{
    Arena, BigNat, CM_AUX8_SHIFT, CM_HAS_BYTECODE, CM_IS_NAT_BUILTIN, CM_IS_QUOT_LIFT,
    CM_IS_QUOT_MK, CM_KIND_CTOR, CM_KIND_DEF, CM_KIND_MASK, CM_KIND_QUOT, CM_KIND_REC, CodeOffset,
    ConstId, ConstMetaTable, ConstantInfo, ExprId, ExprKind, ExprTag, GenMap, Instr, LevelId, Op,
    RecursorVal, SCHEMA_REC_K_MASK, SCHEMA_REC_K_VAL, SCHEMA_TAIL_JUMP_MASK, SCHEMA_TAIL_JUMP_VAL,
    WellKnownTag, matches_schema,
};

mod lazy;
use lazy::Demand;

const NAT_PROBE_MAX_FUEL: u64 = 128;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum VmError {
    OutOfFuel,
    CallDepthExceeded(u32),
    InvalidCodeOffset(u32),
    InvalidOpcode(u32),
    StackUnderflow,
    EnvUnderflow(u32),
    UnknownConst(ConstId),
}

impl fmt::Display for VmError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::OutOfFuel => write!(f, "VM reduction fuel exhausted"),
            Self::CallDepthExceeded(eid) => write!(f, "VM call depth exceeded at #{eid}"),
            Self::InvalidCodeOffset(pc) => write!(f, "invalid bytecode PC 0x{pc:x}"),
            Self::InvalidOpcode(w) => write!(f, "invalid bytecode instruction 0x{w:08x}"),
            Self::StackUnderflow => write!(f, "VM operand stack underflow"),
            Self::EnvUnderflow(i) => write!(f, "VM environment index {i} out of bounds"),
            Self::UnknownConst(c) => write!(f, "unknown constant {c}"),
        }
    }
}

/// Optional callbacks allowing `lbc-kernel` to supply definitional equality checks
/// for K-like recursor reduction (`Eq.rec`, `HEq.rec`, `True.rec`) and Lean 4's
/// structure-eta recursor reduction (`to_ctor_when_structure`) — with **zero cache cloning**
/// by passing `&mut VmCaches` directly through!
pub trait KRuleHook {
    fn check_k_reduction(
        &mut self,
        arena: &mut Arena,
        caches: &mut VmCaches,
        rec: &RecursorVal,
        rec_levels: &[LevelId],
        args: &[ExprId],
    ) -> Result<bool, VmError>;

    fn to_ctor_when_structure(
        &mut self,
        _arena: &mut Arena,
        _caches: &mut VmCaches,
        _rec: &RecursorVal,
        _major: ExprId,
    ) -> Result<Option<(ConstId, Vec<ExprId>)>, VmError> {
        Ok(None)
    }

    /// Mirrors Lean 4 `type_checker::whnf_fvar`: returns the `let`-binding value for a local
    /// free variable if one exists in the current local context.
    #[inline]
    fn lookup_let_fvar(&self, _fvar_id: u32) -> Option<ExprId> {
        None
    }
}

pub struct NoKRule;

impl KRuleHook for NoKRule {
    #[inline]
    fn check_k_reduction(
        &mut self,
        _arena: &mut Arena,
        _caches: &mut VmCaches,
        _rec: &RecursorVal,
        _rec_levels: &[LevelId],
        _args: &[ExprId],
    ) -> Result<bool, VmError> {
        Ok(false)
    }
}

#[derive(Copy, Clone, Debug)]
pub struct VmConfig {
    pub fuel: u64,
}

impl Default for VmConfig {
    fn default() -> Self {
        Self { fuel: 100_000_000 }
    }
}

#[derive(Copy, Clone, Default, Debug)]
pub struct VmStats {
    /// WHNF and WHNF-core requests, including leaf and cache hits. A kernel
    /// request delegated to the VM counts once. Continuation probes are internal.
    pub whnf_calls: u64,
    pub bytecode_steps: u64,
    /// Head steps in the closed-term evaluator, including work before fallback.
    pub lazy_steps: u64,
    /// Subset of lazy_steps spent on demands that resumed ordinary reduction.
    pub lazy_fallback_steps: u64,
    pub bytecode_calls: u64,
    pub nat_fast_ops: u64,
    pub rec_reductions: u64,
    pub proj_reductions: u64,
    pub quot_reductions: u64,
    pub rewrite_hits: u64,
}

impl VmStats {
    pub fn steps(&self) -> u64 {
        self.bytecode_steps
            + self.lazy_steps
            + self.rec_reductions
            + self.proj_reductions
            + self.quot_reductions
            + self.nat_fast_ops
    }
}

/// Dual-tier WHNF memoization caches with O(1) generation-stamped resets and probe telemetry:
/// - `perm_whnf`: crystallized persistent cache for closed `PermArena` terms (survives across
///   declarations until melted by `AdaptiveCtrl` or a cross-module override).
/// - `whnf`, `whnf_core`, `whnf_nat`: ephemeral per-declaration caches cleared in O(1).
#[derive(Clone, Debug)]
pub struct VmCaches {
    pub perm_whnf: GenMap<ExprId, ExprId>,
    pub whnf: GenMap<ExprId, ExprId>,
    pub whnf_core: GenMap<ExprId, ExprId>,
    /// First-use markers and slots for arithmetic values consumed by another
    /// arithmetic operation. Evicted keys fall back to normal WHNF interning
    /// on reuse, bounding recomputation even on a highly shared DAG.
    whnf_nat: GenMap<ExprId, u32>,
    nat_values: Vec<(ExprId, BigNat)>,
    nat_cursor: usize,
    /// Reusable spill buffer for string-literal codepoints longer than 64 chars (zero steady-state alloc).
    pub str_char_buf: Vec<u32>,
    // Rolling window telemetry drained by `AdaptiveCtrl::sync_and_maybe_melt`.
    pub win_lookups: u64,
    pub win_probes: u64,
    pub win_perm_hits: u64,
    pub win_scratch_hits: u64,
    pub win_misses: u64,
}

impl Default for VmCaches {
    fn default() -> Self {
        Self::new()
    }
}

impl VmCaches {
    pub fn new() -> Self {
        Self {
            perm_whnf: GenMap::with_capacity(4096),
            whnf: GenMap::with_capacity(1024),
            whnf_core: GenMap::with_capacity(1024),
            whnf_nat: GenMap::with_capacity(256),
            nat_values: Vec::new(),
            nat_cursor: 0,
            str_char_buf: Vec::new(),
            win_lookups: 0,
            win_probes: 0,
            win_perm_hits: 0,
            win_scratch_hits: 0,
            win_misses: 0,
        }
    }

    /// Zero-allocation swap placeholder (never accessed before being swapped back).
    #[inline(always)]
    pub const fn placeholder() -> Self {
        Self {
            perm_whnf: GenMap::placeholder(),
            whnf: GenMap::placeholder(),
            whnf_core: GenMap::placeholder(),
            whnf_nat: GenMap::placeholder(),
            nat_values: Vec::new(),
            nat_cursor: 0,
            str_char_buf: Vec::new(),
            win_lookups: 0,
            win_probes: 0,
            win_perm_hits: 0,
            win_scratch_hits: 0,
            win_misses: 0,
        }
    }

    // Up to 32 MiB of limbs per verifier. Smaller values already have
    // cheap literal representations. Never store slot numbers in ExprIds.
    const NAT_SLOTS: usize = 256;
    const MAX_LIMBS: usize = 16_384;

    fn remember_nat(&mut self, expr: ExprId, n: &BigNat) {
        let mut slot = u32::MAX;
        if let BigNat::Big(words) = n
            && (64..=Self::MAX_LIMBS).contains(&words.len())
        {
            slot = self.nat_cursor as u32;
            if self.nat_cursor == self.nat_values.len() {
                self.nat_values.push((expr, n.clone()));
            } else {
                self.nat_values[self.nat_cursor] = (expr, n.clone());
            }
            self.nat_cursor = (self.nat_cursor + 1) % Self::NAT_SLOTS;
        }
        self.whnf_nat.insert(expr, slot);
    }

    #[inline]
    fn cached_nat(&self, expr: ExprId) -> Option<&BigNat> {
        let slot = self.whnf_nat.get(expr)?;
        let (key, value) = self.nat_values.get(slot as usize)?;
        // A slot can have wrapped since this expression was first seen.
        (*key == expr).then_some(value)
    }

    /// One logical miss can involve both a permanent and a scratch table lookup.
    #[inline]
    pub fn probe_whnf_cache(
        &mut self,
        arena: &Arena,
        expr: ExprId,
        unfold_defs: bool,
    ) -> Option<ExprId> {
        let node = arena.expr_node(expr);
        if node.is_whnf_leaf() {
            return Some(expr);
        }
        if unfold_defs {
            if !expr.is_scratch() {
                let (hit, probes) = self.perm_whnf.get_instrumented(expr);
                self.win_lookups += 1;
                self.win_probes += probes as u64;
                if let Some(c) = hit {
                    self.win_perm_hits += 1;
                    return Some(c);
                }
            }
            let (hit, probes) = self.whnf.get_instrumented(expr);
            self.win_lookups += 1;
            self.win_probes += probes as u64;
            if let Some(c) = hit {
                self.win_scratch_hits += 1;
                return Some(c);
            }
        } else {
            let (hit, probes) = self.whnf_core.get_instrumented(expr);
            self.win_lookups += 1;
            self.win_probes += probes as u64;
            if let Some(c) = hit {
                self.win_scratch_hits += 1;
                return Some(c);
            }
        }
        self.win_misses += 1;
        None
    }

    #[inline]
    pub fn store_whnf_cache(
        &mut self,
        arena: &Arena,
        orig_expr: ExprId,
        res: ExprId,
        unfold_defs: bool,
    ) {
        let node = arena.expr_node(orig_expr);
        if node.is_whnf_leaf() {
            return;
        }
        if unfold_defs {
            if !orig_expr.is_scratch()
                && !res.is_scratch()
                && !node.has_fvar()
                && !node.has_loose_bvars()
            {
                self.perm_whnf.insert(orig_expr, res);
            } else {
                self.whnf.insert(orig_expr, res);
            }
        } else {
            self.whnf_core.insert(orig_expr, res);
        }
    }

    /// Reset ephemeral maps by generation and drop up to NAT_SLOTS owned numbers.
    /// Keep the permanent tier warm across declarations.
    #[inline(always)]
    pub fn clear_ephemeral(&mut self) {
        self.whnf.clear();
        self.whnf_core.clear();
        self.whnf_nat.clear();
        self.nat_values.clear();
        self.nat_cursor = 0;
    }

    /// O(1) horizon melt of the crystallized `perm_whnf` tier (generation bump).
    #[inline(always)]
    pub fn melt_perm(&mut self) {
        self.perm_whnf.clear();
    }

    /// O(1) clear of both persistent and ephemeral tiers.
    #[inline(always)]
    pub fn clear(&mut self) {
        self.perm_whnf.clear();
        self.clear_ephemeral();
    }
}

enum NatHead {
    Val(BigNat),
    Succ(ExprId),
    Other,
}

enum WhnfFrame<'a> {
    MemoRec {
        app: ExprId,
        unfold_defs: bool,
    },
    Proj {
        type_id: ConstId,
        field_idx: u32,
        orig: ExprId,
        orig_struct: ExprId,
        saved_unfold: bool,
    },
    AppHead {
        args: Vec<ExprId>,
        orig_app: ExprId,
        orig_head: ExprId,
        saved_unfold: bool,
    },
    RecMajor {
        rec: &'a RecursorVal,
        lvls: Vec<LevelId>,
        args: Vec<ExprId>,
        orig_app: ExprId,
        head_whnf: ExprId,
        orig_head: ExprId,
        saved_unfold: bool,
    },
    QuotMajor {
        args: Vec<ExprId>,
        orig_app: ExprId,
        head_whnf: ExprId,
        orig_head: ExprId,
        saved_unfold: bool,
    },
    NatExtract {
        id: ConstId,
        cmeta: u64,
        tag: WellKnownTag,
        args: Vec<ExprId>,
        orig_app: ExprId,
        head_whnf: ExprId,
        orig_head: ExprId,
        saved_unfold: bool,
        lhs_val: Option<BigNat>,
        succ_count: u64,
        tried_full: bool,
        orig_arg: ExprId,
    },
}

struct BcCallFrame {
    pc: usize,
    env: Vec<VmVal>,
    lvl_args: Vec<LevelId>,
    pending: Vec<VmVal>,
    stack: Vec<VmVal>,
}

/// Open-term call-by-name ZAM Bytecode Reduction VM for Lean 4 CIC terms.
pub struct Vm<'a, 'c> {
    pub decls: &'a [ConstantInfo],
    pub meta: &'a ConstMetaTable,
    pub code: &'a [u32],
    pub wk: &'a WellKnown,
    pub rewrites: Option<&'a CertifiedRewriteTable>,
    pub caches: &'c mut VmCaches,
    pub fuel: u64,
    pub call_depth: u32,
    pub stats: VmStats,
}

impl<'a, 'c> Vm<'a, 'c> {
    #[inline]
    pub fn new(
        decls: &'a [ConstantInfo],
        meta: &'a ConstMetaTable,
        code: &'a [u32],
        wk: &'a WellKnown,
        caches: &'c mut VmCaches,
        cfg: VmConfig,
    ) -> Self {
        Self {
            decls,
            meta,
            code,
            wk,
            rewrites: None,
            caches,
            fuel: cfg.fuel,
            call_depth: 0,
            stats: VmStats::default(),
        }
    }

    #[inline(always)]
    fn tick(&mut self) -> Result<(), VmError> {
        if self.fuel == 0 {
            return Err(VmError::OutOfFuel);
        }
        self.fuel -= 1;
        Ok(())
    }

    #[inline(always)]
    fn get_decl(&self, id: ConstId) -> Option<&'a ConstantInfo> {
        self.decls.get(id.0 as usize)
    }

    pub fn whnf_core(&mut self, arena: &mut Arena, expr: ExprId) -> Result<ExprId, VmError> {
        let mut no_k = NoKRule;
        self.whnf_impl(arena, expr, false, &mut no_k)
    }

    pub fn whnf_core_with_k<K: KRuleHook>(
        &mut self,
        arena: &mut Arena,
        expr: ExprId,
        k_hook: &mut K,
    ) -> Result<ExprId, VmError> {
        self.whnf_impl(arena, expr, false, k_hook)
    }

    pub fn whnf(&mut self, arena: &mut Arena, expr: ExprId) -> Result<ExprId, VmError> {
        let mut no_k = NoKRule;
        self.whnf_impl(arena, expr, true, &mut no_k)
    }

    pub fn whnf_with_k<K: KRuleHook>(
        &mut self,
        arena: &mut Arena,
        expr: ExprId,
        k_hook: &mut K,
    ) -> Result<ExprId, VmError> {
        self.whnf_impl(arena, expr, true, k_hook)
    }

    /// Single-step δ-unfold of a `DefinitionVal` using its compiled bytecode chunk.
    pub fn unfold_def_step<K: KRuleHook>(
        &mut self,
        arena: &mut Arena,
        cid: ConstId,
        lvls: &[LevelId],
        args: &[ExprId],
        k_hook: &mut K,
    ) -> Result<Option<ExprId>, VmError> {
        let Some(ConstantInfo::Def(def)) = self.get_decl(cid) else {
            return Ok(None);
        };
        let cmeta = self.meta.get(cid);
        if (cmeta & CM_IS_NAT_BUILTIN) != 0 && args.len() >= 2 {
            let tag = WellKnownTag::from_meta(cmeta);
            if tag != WellKnownTag::NatSucc
                && let Some(a) = self.probe_nat_operand(arena, args[0], k_hook)?
                && let Some(b) = self.probe_nat_operand(arena, args[1], k_hook)?
                && let Some(base_res) = self.eval_nat_binop(arena, tag, &a, &b)
            {
                self.stats.nat_fast_ops += 1;
                let mut out = base_res;
                for &extra in &args[2..] {
                    out = arena.mk_app(out, extra);
                }
                return Ok(Some(out));
            }
        }
        if !def.code.is_none() {
            let vm_args: Vec<VmVal> = args.iter().map(|&a| VmVal::Expr(a)).collect();
            let val = self.exec_bytecode(arena, def.code, lvls, Vec::new(), vm_args, false, k_hook)?;
            let q = val.quote(arena);
            return Ok(Some(self.whnf_impl(arena, q, false, k_hook)?));
        }
        let mut e = inst_expr_levels(arena, def.value, lvls);
        for &a in args {
            e = arena.mk_app(e, a);
        }
        Ok(Some(e))
    }

    fn whnf_impl<K: KRuleHook>(
        &mut self,
        arena: &mut Arena,
        orig_expr: ExprId,
        unfold_defs: bool,
        k_hook: &mut K,
    ) -> Result<ExprId, VmError> {
        self.stats.whnf_calls += 1;
        // 1-cycle zero-divisor short-circuit: BVar/Sort/Lam/Pi/Lit are ALWAYS already in WHNF!
        let node = arena.expr_node(orig_expr);
        if node.is_whnf_leaf() {
            return Ok(orig_expr);
        }
        // 2-cycle short-circuit for bare non-Def Consts (Induct/Ctor/Axiom/Thm/Opaque/Quot/Rec)
        // and any bare Const under `whnf_core`: keeps trivial identity mappings out of caches.
        if node.tag == ExprTag::Const {
            let cid = ConstId(node.a & 0x00ff_ffff);
            if !unfold_defs || (self.meta.get(cid) & CM_KIND_MASK) != CM_KIND_DEF {
                return Ok(orig_expr);
            }
        }
        if node.tag == ExprTag::FVar && k_hook.lookup_let_fvar(node.a).is_none() {
            return Ok(orig_expr);
        }

        if let Some(hit) = self.caches.probe_whnf_cache(arena, orig_expr, unfold_defs) {
            return Ok(hit);
        }
        self.whnf_after_miss(arena, orig_expr, unfold_defs, k_hook)
    }

    /// Continue a request after the caller checked leaves and missed both
    /// cache tiers. The kernel also has this fast path to avoid constructing
    /// a VM for cache hits. Keep the fuel and recursion checks here.
    pub fn whnf_after_miss<K: KRuleHook>(
        &mut self,
        arena: &mut Arena,
        orig_expr: ExprId,
        unfold_defs: bool,
        k_hook: &mut K,
    ) -> Result<ExprId, VmError> {
        if self.call_depth > 1024 {
            return Err(VmError::CallDepthExceeded(orig_expr.0));
        }
        self.call_depth += 1;
        let res = self.whnf_impl_uncached(arena, orig_expr, unfold_defs, k_hook);
        self.call_depth -= 1;
        let res = res?;
        self.caches
            .store_whnf_cache(arena, orig_expr, res, unfold_defs);
        Ok(res)
    }

    fn whnf_impl_uncached<K: KRuleHook>(
        &mut self,
        arena: &mut Arena,
        mut expr: ExprId,
        mut unfold_defs: bool,
        k_hook: &mut K,
    ) -> Result<ExprId, VmError> {
        // Explicit heap continuation stack for `Proj`, `AppHead`, and `Rec` major-premise reductions:
        // allows arbitrarily deep interleaved `Nat.sub`/`Nat.pred`/`Nat.brecOn`/`PProd` chains
        // to execute at O(1) Rust stack depth while preserving full `perm_whnf`/`whnf` memoization.
        let mut frames: Vec<WhnfFrame<'a>> = Vec::new();
        loop {
            self.tick()?;
            // Only a full reduction inside an arithmetic operand can consume
            // an unboxed number. A caller expecting a term must get a real ID.
            let mut immediate = if unfold_defs
                && !self.caches.nat_values.is_empty()
                && matches!(frames.last(), Some(WhnfFrame::NatExtract { .. }))
            {
                self.caches.cached_nat(expr).cloned()
            } else {
                None
            };
            let done_val: Option<ExprId> = if immediate.is_some() {
                Some(expr)
            } else if !frames.is_empty() {
                self.caches.probe_whnf_cache(arena, expr, unfold_defs)
            } else {
                None
            };
            let done_val: Option<ExprId> = if done_val.is_some() {
                done_val
            } else {
                match arena.expr_kind(expr) {
                ExprKind::BVar(_)
                | ExprKind::Sort(_)
                | ExprKind::Lam { .. }
                | ExprKind::Pi { .. }
                | ExprKind::LitNatSmall(_)
                | ExprKind::LitNatBig(_)
                | ExprKind::LitStr(_) => Some(expr),

                ExprKind::FVar(fid) => {
                    // Mirrors Lean 4 `type_checker::whnf_fvar`: zeta-reduce let-bound FVars in both whnf and whnf_core.
                    if let Some(val) = k_hook.lookup_let_fvar(fid) {
                        expr = val;
                        continue;
                    }
                    Some(expr)
                }

                ExprKind::Let { val, body, .. } => {
                    expr = crate::subst::instantiate_one(arena, body, val);
                    continue;
                }

                ExprKind::Proj {
                    type_id,
                    field_idx,
                    struct_expr,
                } => {
                    frames.push(WhnfFrame::Proj {
                        type_id,
                        field_idx,
                        orig: expr,
                        orig_struct: struct_expr,
                        saved_unfold: unfold_defs,
                    });
                    expr = struct_expr;
                    unfold_defs = true;
                    continue;
                }

                ExprKind::Const { id, levels } => {
                    if unfold_defs {
                        let lvls = levels.to_vec();
                        if let Some(ConstantInfo::Def(def)) = self.get_decl(id) {
                            if !def.code.is_none() {
                                let v = self.exec_bytecode(
                                    arena,
                                    def.code,
                                    &lvls,
                                    Vec::new(),
                                    Vec::new(),
                                    true,
                                    k_hook,
                                )?;
                                let next = v.quote(arena);
                                if next != expr {
                                    expr = next;
                                    continue;
                                }
                            } else {
                                expr = inst_expr_levels(arena, def.value, &lvls);
                                continue;
                            }
                        }
                    }
                    Some(expr)
                }

                ExprKind::App { .. } => {
                    let mut args = Vec::new();
                    let mut head = expr;
                    while let ExprKind::App { fn_expr, arg } = arena.expr_kind(head) {
                        args.push(arg);
                        head = fn_expr;
                    }
                    args.reverse();

                    let head_whnf = match arena.expr_kind(head) {
                        ExprKind::Lam { .. } | ExprKind::Const { .. } => head,
                        _ => {
                            frames.push(WhnfFrame::AppHead {
                                args,
                                orig_app: expr,
                                orig_head: head,
                                saved_unfold: unfold_defs,
                            });
                            expr = head;
                            unfold_defs = false;
                            continue;
                        }
                    };

                    if let ExprKind::Lam { .. } = arena.expr_kind(head_whnf) {
                        let mut cur = head_whnf;
                        let mut consumed = 0usize;
                        while consumed < args.len() {
                            if let ExprKind::Lam { body, .. } = arena.expr_kind(cur) {
                                consumed += 1;
                                cur = body;
                            } else {
                                break;
                            }
                        }
                        let mut next = instantiate_bvars_rev(arena, cur, &args[..consumed]);
                        for &rem in &args[consumed..] {
                            next = arena.mk_app(next, rem);
                        }
                        expr = next;
                        continue;
                    }

                    if matches!(arena.expr_kind(head_whnf), ExprKind::App { .. }) {
                        let mut rebuilt = head_whnf;
                        for &a in &args {
                            rebuilt = arena.mk_app(rebuilt, a);
                        }
                        expr = rebuilt;
                        continue;
                    }

                    if let ExprKind::FVar(fid) = arena.expr_kind(head_whnf)
                        && let Some(val) = k_hook.lookup_let_fvar(fid) {
                            let mut rebuilt = val;
                            for &a in &args {
                                rebuilt = arena.mk_app(rebuilt, a);
                            }
                            expr = rebuilt;
                            continue;
                        }

                    if let ExprKind::Const { id, .. } = arena.expr_kind(head_whnf) {
                        if unfold_defs
                            && let Some(table) = self.rewrites
                                && table.has_rules_for(id) {
                                    let lvls = match arena.expr_kind(head_whnf) {
                                        ExprKind::Const { levels, .. } => levels.to_vec(),
                                        _ => Vec::new(),
                                    };
                                    if let Some(rewritten) =
                                        table.try_rewrite(arena, id, &lvls, &args)
                                    {
                                        self.stats.rewrite_hits += 1;
                                        expr = rewritten;
                                        continue;
                                    }
                                }
                        let cmeta = self.meta.get(id);

                        if (cmeta & CM_IS_NAT_BUILTIN) != 0 {
                            let tag = WellKnownTag::from_meta(cmeta);
                            if tag == WellKnownTag::NatSucc {
                                // `Nat.succ` is a constructor (already in WHNF!). Only fold an
                                // already-literal argument in O(1); never eagerly force open args.
                                if args.len() == 1
                                    && let NatHead::Val(n) = self.classify_nat_head(arena, args[0]) {
                                        self.stats.nat_fast_ops += 1;
                                        expr = arena.mk_lit_nat(n.succ());
                                        continue;
                                    }
                            } else if unfold_defs && args.len() >= 2 {
                                let arg0 = args[0];
                                frames.push(WhnfFrame::NatExtract {
                                    id,
                                    cmeta,
                                    tag,
                                    args,
                                    orig_app: expr,
                                    head_whnf,
                                    orig_head: head,
                                    saved_unfold: unfold_defs,
                                    lhs_val: None,
                                    succ_count: 0,
                                    tried_full: false,
                                    orig_arg: arg0,
                                });
                                expr = arg0;
                                unfold_defs = false;
                                continue;
                            }
                        }

                        match cmeta & CM_KIND_MASK {
                            CM_KIND_REC => {
                                let aux = ((cmeta >> CM_AUX8_SHIFT) & 0xff) as usize;
                                if aux == 255 || args.len() > aux {
                                    let lvls = match arena.expr_kind(head_whnf) {
                                        ExprKind::Const { levels, .. } => levels.to_vec(),
                                        _ => Vec::new(),
                                    };
                                    if let Some(ConstantInfo::Rec(rec)) = self.get_decl(id) {
                                        let major_idx = rec.major_idx();
                                        if args.len() > major_idx {
                                            if matches_schema(
                                                cmeta,
                                                SCHEMA_REC_K_MASK,
                                                SCHEMA_REC_K_VAL,
                                            ) && rec.rules.len() == 1
                                                && k_hook.check_k_reduction(
                                                    arena,
                                                    self.caches,
                                                    rec,
                                                    &lvls,
                                                    &args,
                                                )?
                                            {
                                                let rule = &rec.rules[0];
                                                let prefix_len = (rec.num_params
                                                    + rec.num_motives
                                                    + rec.num_minors)
                                                    as usize;
                                                let mut rhs_args = Vec::with_capacity(
                                                    prefix_len + args.len() - major_idx - 1,
                                                );
                                                rhs_args.extend_from_slice(&args[..prefix_len]);
                                                rhs_args.extend_from_slice(&args[major_idx + 1..]);
                                                self.stats.rec_reductions += 1;
                                                expr = self.invoke_rec_rule(
                                                    arena,
                                                    rule.rhs,
                                                    rule.rhs_code,
                                                    &lvls,
                                                    &rhs_args,
                                                    unfold_defs,
                                                    k_hook,
                                                )?;
                                                continue;
                                            }
                                            let major_arg = args[major_idx];
                                            frames.push(WhnfFrame::RecMajor {
                                                rec,
                                                lvls,
                                                args,
                                                orig_app: expr,
                                                head_whnf,
                                                orig_head: head,
                                                saved_unfold: unfold_defs,
                                            });
                                            expr = major_arg;
                                            unfold_defs = true;
                                            continue;
                                        }
                                    }
                                }
                            }
                            CM_KIND_QUOT => {
                                if (cmeta & CM_IS_QUOT_LIFT) != 0 && args.len() >= 6 {
                                    let q_arg = args[5];
                                    frames.push(WhnfFrame::QuotMajor {
                                        args,
                                        orig_app: expr,
                                        head_whnf,
                                        orig_head: head,
                                        saved_unfold: unfold_defs,
                                    });
                                    expr = q_arg;
                                    unfold_defs = true;
                                    continue;
                                }
                            }
                            CM_KIND_DEF => {
                                if unfold_defs && cmeta & CM_IS_NAT_BUILTIN == 0 {
                                    // Run only after a cache miss for the original demand.
                                    // A projection selects its field without forcing it.
                                    let demand = match frames.last() {
                                        Some(WhnfFrame::Proj { type_id, field_idx, orig_struct, .. })
                                            if *orig_struct == expr => Some(Demand::Field(*type_id, *field_idx)),
                                        Some(WhnfFrame::NatExtract { orig_arg, tried_full: true, .. })
                                            if *orig_arg == expr => Some(Demand::Numeral),
                                        _ => None,
                                    };
                                    if let Some(demand) = demand
                                        && let Some(result) = self.reduce_closed(arena, expr, demand, k_hook)
                                    {
                                        expr = result?;
                                        if matches!(demand, Demand::Field(..))
                                            && let Some(WhnfFrame::Proj { saved_unfold, .. }) = frames.pop()
                                        {
                                            self.stats.proj_reductions += 1;
                                            unfold_defs = saved_unfold;
                                        }
                                        continue;
                                    }
                                }
                                if unfold_defs
                                    && let Some(next) = self.unfold_def_app(
                                        arena,
                                        id,
                                        cmeta,
                                        head_whnf,
                                        &args,
                                        expr,
                                        k_hook,
                                    )? {
                                        expr = next;
                                        continue;
                                    }
                            }
                            _ => {}
                        }
                    }

                    if head_whnf != head {
                        let mut rebuilt = head_whnf;
                        for &a in &args {
                            rebuilt = arena.mk_app(rebuilt, a);
                        }
                        Some(rebuilt)
                    } else {
                        Some(expr)
                    }
                }
            }
            };

            // Unwind explicit continuation frames whenever a sub-expression finishes WHNF.
            let mut val = done_val.unwrap();
            loop {
                let Some(frame) = frames.pop() else {
                    return Ok(val);
                };
                match frame {
                    WhnfFrame::MemoRec { app, unfold_defs } => {
                        self.caches.store_whnf_cache(arena, app, val, unfold_defs);
                    }
                    WhnfFrame::Proj {
                        type_id,
                        field_idx,
                        orig,
                        orig_struct,
                        saved_unfold,
                    } => {
                        self.caches.store_whnf_cache(arena, orig_struct, val, true);
                        if let ExprKind::LitStr(sid) = arena.expr_kind(val)
                            && let Some(expanded) = string_lit_to_ctor(
                                arena,
                                self.wk,
                                sid,
                                &mut self.caches.str_char_buf,
                            ) {
                                frames.push(WhnfFrame::Proj {
                                    type_id,
                                    field_idx,
                                    orig,
                                    orig_struct: expanded,
                                    saved_unfold,
                                });
                                expr = expanded;
                                unfold_defs = true;
                                break;
                            }
                        if let Some((ctor_id, ctor_args)) = self.extract_ctor_app(arena, val)?
                            && let Some(ConstantInfo::Ctor(cval)) = self.get_decl(ctor_id) {
                                let idx = (cval.num_params + field_idx) as usize;
                                if let Some(&field_val) = ctor_args.get(idx) {
                                    self.stats.proj_reductions += 1;
                                    expr = field_val;
                                    unfold_defs = saved_unfold;
                                    break;
                                }
                            }
                        // Stuck projection: keep unwinding outer continuation frames.
                        val = if val == orig_struct {
                            orig
                        } else {
                            arena.mk_proj(type_id, field_idx, val)
                        };
                        let _ = saved_unfold;
                    }
                    WhnfFrame::AppHead {
                        args,
                        orig_app,
                        orig_head,
                        saved_unfold,
                    } => {
                        self.caches.store_whnf_cache(arena, orig_head, val, false);
                        if val == orig_head {
                            // Head is already in WHNF and wasn't `Lam`/`Const` (e.g. FVar/BVar/stuck Proj).
                            if let ExprKind::FVar(fid) = arena.expr_kind(val)
                                && let Some(let_val) = k_hook.lookup_let_fvar(fid) {
                                    let mut rebuilt = let_val;
                                    for &a in &args {
                                        rebuilt = arena.mk_app(rebuilt, a);
                                    }
                                    expr = rebuilt;
                                    unfold_defs = saved_unfold;
                                    break;
                                }
                            val = orig_app;
                        } else {
                            let mut rebuilt = val;
                            for &a in &args {
                                rebuilt = arena.mk_app(rebuilt, a);
                            }
                            expr = rebuilt;
                            unfold_defs = saved_unfold;
                            break;
                        }
                    }
                    WhnfFrame::RecMajor {
                        rec,
                        lvls,
                        args,
                        orig_app,
                        head_whnf,
                        orig_head,
                        saved_unfold,
                    } => {
                        let major_idx = rec.major_idx();
                        self.caches
                            .store_whnf_cache(arena, args[major_idx], val, true);
                        if let ExprKind::LitStr(sid) = arena.expr_kind(val)
                            && let Some(expanded) = string_lit_to_ctor(
                                arena,
                                self.wk,
                                sid,
                                &mut self.caches.str_char_buf,
                            ) {
                                let mut next_args = args;
                                next_args[major_idx] = expanded;
                                frames.push(WhnfFrame::RecMajor {
                                    rec,
                                    lvls,
                                    args: next_args,
                                    orig_app,
                                    head_whnf,
                                    orig_head,
                                    saved_unfold,
                                });
                                expr = expanded;
                                unfold_defs = true;
                                break;
                            }
                        // Different index expressions often reduce to the same
                        // numeral. Key the entire call by that reduced major,
                        // retaining motives, minor premises and trailing args.
                        let mut memo = None;
                        if val != args[major_idx]
                            && matches!(
                                arena.expr_kind(val),
                                ExprKind::LitNatSmall(_) | ExprKind::LitNatBig(_)
                            )
                        {
                            let mut app = head_whnf;
                            for (i, &arg) in args.iter().enumerate() {
                                app = arena.mk_app(app, if i == major_idx { val } else { arg });
                            }
                            if let Some(hit) =
                                self.caches.probe_whnf_cache(arena, app, saved_unfold)
                            {
                                val = hit;
                                continue;
                            }
                            memo = Some(app);
                        }
                        let ctor_match = match self.extract_ctor_app(arena, val)? {
                            Some(m) => Some(m),
                            None => k_hook.to_ctor_when_structure(arena, self.caches, rec, val)?,
                        };
                        let reduced = if let Some((ctor_id, ctor_args)) = ctor_match {
                            if let (Some(rule), Some(ConstantInfo::Ctor(cval))) = (
                                rec.rules.iter().find(|r| r.ctor == ctor_id),
                                self.get_decl(ctor_id),
                            ) {
                                let fields_start = cval.num_params as usize;
                                if ctor_args.len() == fields_start + (rule.nfields as usize) {
                                    let prefix_len =
                                        (rec.num_params + rec.num_motives + rec.num_minors)
                                            as usize;
                                    let mut rhs_args = Vec::with_capacity(
                                        prefix_len
                                            + (rule.nfields as usize)
                                            + args.len()
                                            - major_idx
                                            - 1,
                                    );
                                    rhs_args.extend_from_slice(&args[..prefix_len]);
                                    rhs_args.extend_from_slice(&ctor_args[fields_start..]);
                                    rhs_args.extend_from_slice(&args[major_idx + 1..]);
                                    self.stats.rec_reductions += 1;
                                    Some(self.invoke_rec_rule(
                                        arena,
                                        rule.rhs,
                                        rule.rhs_code,
                                        &lvls,
                                        &rhs_args,
                                        saved_unfold,
                                        k_hook,
                                    )?)
                                } else {
                                    None
                                }
                            } else {
                                None
                            }
                        } else {
                            None
                        };
                        if let Some(next_expr) = reduced {
                            // Cache only successful reductions, after the RHS
                            // reaches WHNF in the original transparency mode.
                            if let Some(app) = memo {
                                frames.push(WhnfFrame::MemoRec {
                                    app,
                                    unfold_defs: saved_unfold,
                                });
                            }
                            expr = next_expr;
                            unfold_defs = saved_unfold;
                            break;
                        }
                        // Stuck recursor application: rebuild and keep unwinding outer frames.
                        val = if head_whnf != orig_head {
                            let mut rebuilt = head_whnf;
                            for &a in &args {
                                rebuilt = arena.mk_app(rebuilt, a);
                            }
                            rebuilt
                        } else {
                            orig_app
                        };
                        let _ = saved_unfold;
                    }
                    WhnfFrame::QuotMajor {
                        args,
                        orig_app,
                        head_whnf,
                        orig_head,
                        saved_unfold,
                    } => {
                        self.caches.store_whnf_cache(arena, args[5], val, true);
                        let mut q_args = Vec::new();
                        let mut q_head = val;
                        while let ExprKind::App { fn_expr, arg } = arena.expr_kind(q_head) {
                            q_args.push(arg);
                            q_head = fn_expr;
                        }
                        q_args.reverse();
                        if let ExprKind::Const { id, .. } = arena.expr_kind(q_head)
                            && (self.meta.get(id) & CM_IS_QUOT_MK) != 0 && q_args.len() == 3 {
                                self.stats.quot_reductions += 1;
                                let mut res = arena.mk_app(args[3], q_args[2]);
                                for &extra in &args[6..] {
                                    res = arena.mk_app(res, extra);
                                }
                                expr = res;
                                unfold_defs = saved_unfold;
                                break;
                            }
                        val = if head_whnf != orig_head {
                            let mut rebuilt = head_whnf;
                            for &a in &args {
                                rebuilt = arena.mk_app(rebuilt, a);
                            }
                            rebuilt
                        } else {
                            orig_app
                        };
                        let _ = saved_unfold;
                    }
                    WhnfFrame::NatExtract {
                        id,
                        cmeta,
                        tag,
                        args,
                        orig_app,
                        head_whnf,
                        orig_head,
                        saved_unfold,
                        lhs_val,
                        succ_count,
                        tried_full,
                        orig_arg,
                    } => {
                        let head = if let Some(n) = immediate.take() {
                            NatHead::Val(n)
                        } else {
                            self.caches
                                .store_whnf_cache(arena, orig_arg, val, tried_full);
                            self.classify_nat_head(arena, val)
                        };
                        match head {
                            NatHead::Succ(inner) => {
                                frames.push(WhnfFrame::NatExtract {
                                    id,
                                    cmeta,
                                    tag,
                                    args,
                                    orig_app,
                                    head_whnf,
                                    orig_head,
                                    saved_unfold,
                                    lhs_val,
                                    succ_count: succ_count.saturating_add(1),
                                    tried_full: false,
                                    orig_arg: inner,
                                });
                                expr = inner;
                                unfold_defs = false;
                                break;
                            }
                            NatHead::Val(n) => {
                                let total = if succ_count == 0 {
                                    n
                                } else {
                                    n.add(&BigNat::from_u64(succ_count))
                                };
                                match lhs_val {
                                    None => {
                                        let arg1 = args[1];
                                        frames.push(WhnfFrame::NatExtract {
                                            id,
                                            cmeta,
                                            tag,
                                            args,
                                            orig_app,
                                            head_whnf,
                                            orig_head,
                                            saved_unfold,
                                            lhs_val: Some(total),
                                            succ_count: 0,
                                            tried_full: false,
                                            orig_arg: arg1,
                                        });
                                        expr = arg1;
                                        unfold_defs = false;
                                        break;
                                    }
                                    Some(a) => {
                                        // The parent needs a number, not a term. Transfer the
                                        // first result directly. Large shared intermediates
                                        // can be reused from a bounded window of exact values.
                                        if args.len() == 2
                                            && matches!(
                                                frames.last(),
                                                Some(WhnfFrame::NatExtract { .. })
                                            )
                                            && (matches!(a, BigNat::Big(_))
                                                || matches!(total, BigNat::Big(_)))
                                            && self.caches.whnf_nat.get(orig_app).is_none()
                                            && let Some(n) = Self::nat_arithmetic(tag, &a, &total)
                                        {
                                            self.caches.remember_nat(orig_app, &n);
                                            self.tick()?; // charge the skipped literal step
                                            self.stats.nat_fast_ops += 1;
                                            immediate = Some(n);
                                            continue;
                                        }
                                        if let Some(base_res) =
                                            self.eval_nat_binop(arena, tag, &a, &total)
                                        {
                                            self.stats.nat_fast_ops += 1;
                                            let mut out = base_res;
                                            for &extra in &args[2..] {
                                                out = arena.mk_app(out, extra);
                                            }
                                            expr = out;
                                            unfold_defs = saved_unfold;
                                            break;
                                        }
                                    }
                                }
                            }
                            NatHead::Other => {
                                if !tried_full {
                                    frames.push(WhnfFrame::NatExtract {
                                        id,
                                        cmeta,
                                        tag,
                                        args,
                                        orig_app,
                                        head_whnf,
                                        orig_head,
                                        saved_unfold,
                                        lhs_val,
                                        succ_count,
                                        tried_full: true,
                                        orig_arg: val,
                                    });
                                    expr = val;
                                    unfold_defs = true;
                                    break;
                                }
                            }
                        }
                        if (cmeta & CM_KIND_MASK) == CM_KIND_DEF && saved_unfold
                            && let Some(next) = self.unfold_def_app(
                                arena,
                                id,
                                cmeta,
                                head_whnf,
                                &args,
                                orig_app,
                                k_hook,
                            )? {
                                expr = next;
                                unfold_defs = saved_unfold;
                                break;
                            }
                        val = if head_whnf != orig_head {
                            let mut rebuilt = head_whnf;
                            for &a in &args {
                                rebuilt = arena.mk_app(rebuilt, a);
                            }
                            rebuilt
                        } else {
                            orig_app
                        };
                    }
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn unfold_def_app<K: KRuleHook>(
        &mut self,
        arena: &mut Arena,
        id: ConstId,
        cmeta: u64,
        head_whnf: ExprId,
        args: &[ExprId],
        orig_app: ExprId,
        k_hook: &mut K,
    ) -> Result<Option<ExprId>, VmError> {
        let lvls = match arena.expr_kind(head_whnf) {
            ExprKind::Const { levels, .. } => levels.to_vec(),
            _ => Vec::new(),
        };
        if let Some(ConstantInfo::Def(def)) = self.get_decl(id) {
            if (cmeta & CM_HAS_BYTECODE) != 0 {
                let vm_args: Vec<VmVal> = args.iter().map(|&a| VmVal::Expr(a)).collect();
                let v = self.exec_bytecode(
                    arena,
                    def.code,
                    &lvls,
                    Vec::new(),
                    vm_args,
                    true,
                    k_hook,
                )?;
                let next = v.quote(arena);
                if next != orig_app {
                    return Ok(Some(next));
                }
            } else {
                let mut next = inst_expr_levels(arena, def.value, &lvls);
                for &a in args {
                    next = arena.mk_app(next, a);
                }
                return Ok(Some(next));
            }
        }
        Ok(None)
    }

    fn probe_nat_operand<K: KRuleHook>(
        &mut self,
        arena: &mut Arena,
        operand: ExprId,
        k_hook: &mut K,
    ) -> Result<Option<BigNat>, VmError> {
        let node = arena.expr_node(operand);
        if !node.has_fvar() && !node.has_loose_bvars() {
            // Closed aliases can need substantial reduction before BigNat
            // arithmetic applies. Let them use the ordinary reduction fuel.
            return self.extract_nat_whnf(arena, operand, false, k_hook);
        }

        // An open operand can expand a long successor spine without reaching
        // a literal. Keep most of the fuel for ordinary unfolding.
        let allowance = (self.fuel / 4).min(NAT_PROBE_MAX_FUEL);
        let reserved = self.fuel - allowance;
        self.fuel = allowance;
        let result = self.extract_nat_whnf(arena, operand, true, k_hook);
        let allowance_exhausted = self.fuel == 0;
        self.fuel += reserved;
        match result {
            Err(VmError::OutOfFuel) if allowance_exhausted && reserved > 0 => Ok(None),
            result => result,
        }
    }

    fn extract_nat_whnf<K: KRuleHook>(
        &mut self,
        arena: &mut Arena,
        mut e: ExprId,
        metered_probe: bool,
        k_hook: &mut K,
    ) -> Result<Option<BigNat>, VmError> {
        let mut succs: u64 = 0;
        loop {
            let w = self.whnf_impl(arena, e, false, k_hook)?;
            let head = match self.classify_nat_head(arena, w) {
                NatHead::Other => {
                    let w = self.whnf_impl(arena, w, true, k_hook)?;
                    self.classify_nat_head(arena, w)
                }
                head => head,
            };
            match head {
                NatHead::Val(n) => {
                    return Ok(Some(if succs == 0 {
                        n
                    } else {
                        n.add(&BigNat::from_u64(succs))
                    }));
                }
                NatHead::Succ(inner) => {
                    // Charge a probe even when the constructor came from a cache.
                    if metered_probe {
                        self.tick()?;
                    }
                    succs = succs.saturating_add(1);
                    e = inner;
                }
                NatHead::Other => return Ok(None),
            }
        }
    }

    #[inline]
    fn classify_nat_head(&self, arena: &Arena, w: ExprId) -> NatHead {
        match arena.expr_kind(w) {
            ExprKind::LitNatSmall(v) => NatHead::Val(BigNat::from_u64(v)),
            ExprKind::LitNatBig(bid) => NatHead::Val(arena.get_bignat(bid).clone()),
            ExprKind::Const { id, .. } if self.wk.nat_zero == Some(id) => NatHead::Val(BigNat::ZERO),
            ExprKind::App { fn_expr, arg } => {
                if let ExprKind::Const { id, .. } = arena.expr_kind(fn_expr)
                    && self.wk.nat_succ == Some(id) {
                        return NatHead::Succ(arg);
                    }
                NatHead::Other
            }
            _ => NatHead::Other,
        }
    }

    fn eval_nat_binop(
        &self,
        arena: &mut Arena,
        tag: WellKnownTag,
        a: &BigNat,
        b: &BigNat,
    ) -> Option<ExprId> {
        let base_res = match tag {
            WellKnownTag::NatBeq => {
                let cid = if a == b {
                    self.wk.bool_true?
                } else {
                    self.wk.bool_false?
                };
                arena.mk_const(cid, &[])
            }
            WellKnownTag::NatBle => {
                let cid = if a <= b {
                    self.wk.bool_true?
                } else {
                    self.wk.bool_false?
                };
                arena.mk_const(cid, &[])
            }
            _ => arena.mk_lit_nat(Self::nat_arithmetic(tag, a, b)?),
        };
        Some(base_res)
    }

    fn nat_arithmetic(tag: WellKnownTag, a: &BigNat, b: &BigNat) -> Option<BigNat> {
        let base_res = match tag {
            WellKnownTag::NatAdd => a.add(b),
            WellKnownTag::NatSub => a.sub(b),
            WellKnownTag::NatMul => a.mul(b),
            WellKnownTag::NatDiv => a.div(b),
            WellKnownTag::NatMod => a.rem(b),
            WellKnownTag::NatPow => a.pow(b)?,
            WellKnownTag::NatGcd => a.gcd(b),
            WellKnownTag::NatLand => a.bitwise_and(b),
            WellKnownTag::NatLor => a.bitwise_or(b),
            WellKnownTag::NatXor => a.bitwise_xor(b),
            // Zero needs no allocation even if the count exceeds usize::MAX.
            WellKnownTag::NatShl if a.is_zero() => BigNat::ZERO,
            WellKnownTag::NatShl => {
                let sh = b.to_usize()?;
                if sh > (1 << 20) {
                    return None;
                }
                a.shl_usize(sh)
            }
            WellKnownTag::NatShr => {
                let sh = b.to_usize().unwrap_or(usize::MAX);
                a.shr_usize(sh)
            }
            _ => return None,
        };
        Some(base_res)
    }

    fn extract_ctor_app(
        &self,
        arena: &mut Arena,
        e: ExprId,
    ) -> Result<Option<(ConstId, Vec<ExprId>)>, VmError> {
        match arena.expr_kind(e) {
            ExprKind::LitNatSmall(0) => {
                if let Some(z) = self.wk.nat_zero {
                    return Ok(Some((z, Vec::new())));
                }
                return Ok(None);
            }
            ExprKind::LitNatSmall(v) => {
                if let Some(s) = self.wk.nat_succ {
                    let pred = arena.mk_lit_nat(BigNat::from_u64(v - 1));
                    return Ok(Some((s, vec![pred])));
                }
                return Ok(None);
            }
            ExprKind::LitNatBig(bid) => {
                let bn = arena.get_bignat(bid).clone();
                if bn.is_zero() {
                    if let Some(z) = self.wk.nat_zero {
                        return Ok(Some((z, Vec::new())));
                    }
                } else if let Some(s) = self.wk.nat_succ {
                    let pred = arena.mk_lit_nat(bn.pred());
                    return Ok(Some((s, vec![pred])));
                }
                return Ok(None);
            }
            _ => {}
        }

        let mut args = Vec::new();
        let mut head = e;
        while let ExprKind::App { fn_expr, arg } = arena.expr_kind(head) {
            args.push(arg);
            head = fn_expr;
        }
        args.reverse();
        if let ExprKind::Const { id, .. } = arena.expr_kind(head)
            && (self.meta.get(id) & CM_KIND_MASK) == CM_KIND_CTOR {
                return Ok(Some((id, args)));
            }
        Ok(None)
    }

    #[allow(clippy::too_many_arguments)]
    fn invoke_rec_rule<K: KRuleHook>(
        &mut self,
        arena: &mut Arena,
        rhs: ExprId,
        rhs_code: CodeOffset,
        rec_levels: &[LevelId],
        rhs_args: &[ExprId],
        unfold_defs: bool,
        k_hook: &mut K,
    ) -> Result<ExprId, VmError> {
        if !rhs_code.is_none() {
            let vm_args: Vec<VmVal> = rhs_args.iter().map(|&a| VmVal::Expr(a)).collect();
            let v = self.exec_bytecode(
                arena,
                rhs_code,
                rec_levels,
                Vec::new(),
                vm_args,
                unfold_defs,
                k_hook,
            )?;
            return Ok(v.quote(arena));
        }
        let mut out = inst_expr_levels(arena, rhs, rec_levels);
        for &a in rhs_args {
            out = arena.mk_app(out, a);
        }
        Ok(out)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn exec_bytecode<K: KRuleHook>(
        &mut self,
        arena: &mut Arena,
        entry: CodeOffset,
        init_lvls: &[LevelId],
        env: Vec<VmVal>,
        init_args: Vec<VmVal>,
        unfold_defs: bool,
        k_hook: &mut K,
    ) -> Result<VmVal, VmError> {
        if self.call_depth > 1024 {
            return Err(VmError::CallDepthExceeded(entry.0));
        }
        self.call_depth += 1;
        let res = self.exec_bytecode_inner(
            arena,
            entry,
            init_lvls,
            env,
            init_args,
            unfold_defs,
            k_hook,
        );
        self.call_depth -= 1;
        res
    }

    #[allow(clippy::too_many_arguments)]
    fn exec_bytecode_inner<K: KRuleHook>(
        &mut self,
        arena: &mut Arena,
        entry: CodeOffset,
        init_lvls: &[LevelId],
        mut env: Vec<VmVal>,
        init_args: Vec<VmVal>,
        unfold_defs: bool,
        _k_hook: &mut K,
    ) -> Result<VmVal, VmError> {
        self.stats.bytecode_calls += 1;
        let mut pc = entry.0 as usize;
        let mut lvl_args: Vec<LevelId> = init_lvls.to_vec();
        let mut pending: Vec<VmVal> = init_args.into_iter().rev().collect();
        let mut stack: Vec<VmVal> = Vec::new();
        let mut acc = VmVal::Nat(BigNat::ZERO);
        // Explicit heap call-frame stack for non-tail `Op::Apply` on saturated closures:
        // eliminates ALL Rust recursion inside `exec_bytecode_inner`.
        let mut call_frames: Vec<BcCallFrame> = Vec::new();

        loop {
            self.tick()?;
            self.stats.bytecode_steps += 1;
            let raw = *self
                .code
                .get(pc)
                .ok_or(VmError::InvalidCodeOffset(pc as u32))?;
            pc += 1;
            let instr = Instr(raw);
            let op = instr.op().ok_or(VmError::InvalidOpcode(raw))?;
            let imm = instr.imm24();

            match op {
                Op::Access => {
                    let idx = imm as usize;
                    if idx >= env.len() {
                        return Err(VmError::EnvUnderflow(imm));
                    }
                    acc = env[env.len() - 1 - idx].clone();
                }

                Op::Push => {
                    stack.push(acc.clone());
                }

                Op::Const => {
                    let expr_id = ExprId(
                        *self
                            .code
                            .get(pc)
                            .ok_or(VmError::InvalidCodeOffset(pc as u32))?,
                    );
                    pc += 1;
                    let cid = ConstId(imm);
                    let inst_lvls = match arena.expr_kind(expr_id) {
                        ExprKind::Const { levels, .. } => {
                            let ls: Vec<LevelId> = levels.to_vec();
                            ls.into_iter()
                                .map(|l| inst_level(arena, l, &lvl_args))
                                .collect()
                        }
                        _ => Vec::new(),
                    };
                    acc = VmVal::Neutral {
                        head: NeutralHead::Const {
                            id: cid,
                            levels: inst_lvls,
                        },
                        spine: Vec::new(),
                    };
                }

                Op::Sort => {
                    let lid = inst_level(arena, LevelId(imm), &lvl_args);
                    acc = VmVal::Neutral {
                        head: NeutralHead::Sort(lid),
                        spine: Vec::new(),
                    };
                }

                Op::NatSmall => {
                    acc = VmVal::Nat(BigNat::from_u64(imm as u64));
                }

                Op::LitExpr => {
                    let eid = ExprId(imm);
                    acc = match arena.expr_kind(eid) {
                        ExprKind::LitNatSmall(v) => VmVal::Nat(BigNat::from_u64(v)),
                        ExprKind::LitNatBig(bid) => VmVal::Nat(arena.get_bignat(bid).clone()),
                        ExprKind::LitStr(sid) => VmVal::Neutral {
                            head: NeutralHead::LitStr(sid),
                            spine: Vec::new(),
                        },
                        _ => VmVal::Expr(eid),
                    };
                }

                Op::MakePi => {
                    acc = VmVal::Neutral {
                        head: NeutralHead::Pi {
                            origin: ExprId(imm),
                            env: env.clone(),
                            lvl_args: lvl_args.clone(),
                        },
                        spine: Vec::new(),
                    };
                }

                Op::Closure => {
                    let target = *self
                        .code
                        .get(pc)
                        .ok_or(VmError::InvalidCodeOffset(pc as u32))?;
                    pc += 1;
                    let origin = ExprId(imm);
                    let grab_instr = Instr(
                        *self
                            .code
                            .get(target as usize)
                            .ok_or(VmError::InvalidCodeOffset(target))?,
                    );
                    let arity = if grab_instr.op() == Some(Op::Grab) {
                        grab_instr.imm24()
                    } else {
                        1
                    };
                    let body_pc = if grab_instr.op() == Some(Op::Grab) {
                        target + 2
                    } else {
                        target
                    };
                    acc = VmVal::Closure {
                        code: CodeOffset(body_pc),
                        remaining: arity,
                        origin,
                        env: env.clone(),
                        lvl_args: lvl_args.clone(),
                    };
                }

                Op::Grab => {
                    let mut origin = ExprId(
                        *self
                            .code
                            .get(pc)
                            .ok_or(VmError::InvalidCodeOffset(pc as u32))?,
                    );
                    pc += 1;
                    let arity = imm as usize;
                    if pending.len() >= arity {
                        for _ in 0..arity {
                            let arg = pending.pop().unwrap();
                            env.push(arg);
                        }
                    } else {
                        let avail = pending.len();
                        for _ in 0..avail {
                            let arg = pending.pop().unwrap();
                            env.push(arg);
                            if let ExprKind::Lam { body, .. } = arena.expr_kind(origin) {
                                origin = body;
                            }
                        }
                        let closure = VmVal::Closure {
                            code: CodeOffset(pc as u32),
                            remaining: (arity - avail) as u32,
                            origin,
                            env,
                            lvl_args,
                        };
                        if let Some(frame) = call_frames.pop() {
                            acc = closure;
                            pc = frame.pc;
                            env = frame.env;
                            lvl_args = frame.lvl_args;
                            pending = frame.pending;
                            stack = frame.stack;
                            continue;
                        }
                        return Ok(closure);
                    }
                }

                Op::LetPush => {
                    // A thunk captures the preceding environment. Retaining it in the
                    // environment of the next let would recursively copy every prefix.
                    // Read back the *unreduced* term once and share its arena ID.
                    env.push(match &acc {
                        VmVal::Thunk { .. } => VmVal::Expr(acc.quote(arena)),
                        value => value.clone(),
                    });
                }

                Op::EnvPop => {
                    let n = imm as usize;
                    if n > env.len() {
                        return Err(VmError::EnvUnderflow(imm));
                    }
                    env.truncate(env.len() - n);
                }

                Op::Proj => {
                    let type_cid = ConstId(
                        *self
                            .code
                            .get(pc)
                            .ok_or(VmError::InvalidCodeOffset(pc as u32))?,
                    );
                    pc += 1;
                    let field_idx = imm;
                    let struct_val = core::mem::replace(&mut acc, VmVal::Nat(BigNat::ZERO));
                    acc = VmVal::Neutral {
                        head: NeutralHead::Proj {
                            type_id: type_cid,
                            field_idx,
                            struct_val: Box::new(struct_val),
                        },
                        spine: Vec::new(),
                    };
                }

                Op::EvalExpr => {
                    let eid = ExprId(imm);
                    let node = arena.expr_node(eid);
                    if !node.has_loose_bvars() && !node.has_level_param() {
                        acc = VmVal::Expr(eid);
                    } else {
                        acc = VmVal::Thunk {
                            expr: eid,
                            env: env.clone(),
                            lvl_args: lvl_args.clone(),
                        };
                    }
                }

                Op::NatOp => return Err(VmError::InvalidOpcode(raw)),

                Op::Apply => {
                    let argc = imm as usize;
                    if stack.len() < argc {
                        return Err(VmError::StackUnderflow);
                    }
                    let mut call_args = Vec::with_capacity(argc);
                    for _ in 0..argc {
                        call_args.push(stack.pop().unwrap());
                    }
                    let func = core::mem::replace(&mut acc, VmVal::Nat(BigNat::ZERO));
                    if call_args.is_empty() {
                        acc = func;
                    } else {
                        match func {
                            VmVal::Closure {
                                code: target_code,
                                remaining,
                                mut origin,
                                env: mut cenv,
                                lvl_args: clvls,
                            } => {
                                let rem = remaining as usize;
                                if call_args.len() >= rem {
                                    let mut iter = call_args.into_iter();
                                    for _ in 0..rem {
                                        cenv.push(iter.next().unwrap());
                                    }
                                    let next_pending: Vec<VmVal> = iter.rev().collect();
                                    call_frames.push(BcCallFrame {
                                        pc,
                                        env,
                                        lvl_args,
                                        pending,
                                        stack,
                                    });
                                    self.stats.bytecode_calls += 1;
                                    pc = target_code.0 as usize;
                                    env = cenv;
                                    lvl_args = clvls;
                                    pending = next_pending;
                                    stack = Vec::new();
                                    continue;
                                } else {
                                    let consumed = call_args.len();
                                    for a in call_args {
                                        cenv.push(a);
                                        if let ExprKind::Lam { body, .. } = arena.expr_kind(origin)
                                        {
                                            origin = body;
                                        }
                                    }
                                    acc = VmVal::Closure {
                                        code: target_code,
                                        remaining: (rem - consumed) as u32,
                                        origin,
                                        env: cenv,
                                        lvl_args: clvls,
                                    };
                                }
                            }
                            VmVal::Neutral { head, mut spine } => {
                                spine.extend(call_args);
                                acc = VmVal::Neutral { head, spine };
                            }
                            other => {
                                let mut e = other.quote(arena);
                                for a in call_args {
                                    let ae = a.quote(arena);
                                    e = arena.mk_app(e, ae);
                                }
                                acc = VmVal::Expr(e);
                            }
                        }
                    }
                }

                Op::TailApply => {
                    let argc = imm as usize;
                    if stack.len() < argc {
                        return Err(VmError::StackUnderflow);
                    }
                    let mut call_args = Vec::with_capacity(argc);
                    for _ in 0..argc {
                        call_args.push(stack.pop().unwrap());
                    }
                    let func = core::mem::replace(&mut acc, VmVal::Nat(BigNat::ZERO));
                    let return_val: Option<VmVal> = match func {
                        VmVal::Closure {
                            code: target_code,
                            remaining,
                            env: mut cenv,
                            lvl_args: clvls,
                            ..
                        } if (remaining as usize) <= call_args.len() + pending.len() => {
                            for a in call_args.into_iter().rev() {
                                pending.push(a);
                            }
                            for _ in 0..remaining {
                                cenv.push(pending.pop().unwrap());
                            }
                            env = cenv;
                            lvl_args = clvls;
                            pc = target_code.0 as usize;
                            continue;
                        }
                        VmVal::Neutral {
                            head: NeutralHead::Const { id, levels },
                            mut spine,
                        } => {
                            let cmeta = self.meta.get(id);
                            if unfold_defs
                                && matches_schema(
                                    cmeta,
                                    SCHEMA_TAIL_JUMP_MASK,
                                    SCHEMA_TAIL_JUMP_VAL,
                                )
                                && let Some(ConstantInfo::Def(def)) = self.get_decl(id) {
                                    for a in call_args.into_iter().rev() {
                                        pending.push(a);
                                    }
                                    for a in spine.into_iter().rev() {
                                        pending.push(a);
                                    }
                                    env.clear();
                                    lvl_args = levels;
                                    pc = def.code.0 as usize;
                                    continue;
                                }
                            spine.extend(call_args);
                            if stack.is_empty() {
                                spine.extend(core::mem::take(&mut pending).into_iter().rev());
                                Some(VmVal::Neutral {
                                    head: NeutralHead::Const { id, levels },
                                    spine,
                                })
                            } else {
                                acc = VmVal::Neutral {
                                    head: NeutralHead::Const { id, levels },
                                    spine,
                                };
                                None
                            }
                        }
                        VmVal::Neutral { head, mut spine } if stack.is_empty() => {
                            spine.extend(call_args);
                            spine.extend(core::mem::take(&mut pending).into_iter().rev());
                            Some(VmVal::Neutral { head, spine })
                        }
                        other if stack.is_empty() => {
                            let mut e = other.quote(arena);
                            for a in call_args {
                                let ae = a.quote(arena);
                                e = arena.mk_app(e, ae);
                            }
                            while let Some(a) = pending.pop() {
                                let ae = a.quote(arena);
                                e = arena.mk_app(e, ae);
                            }
                            Some(VmVal::Expr(e))
                        }
                        VmVal::Closure {
                            code: target_code,
                            remaining,
                            mut origin,
                            env: mut cenv,
                            lvl_args: clvls,
                        } => {
                            let rem = remaining as usize;
                            let consumed = call_args.len();
                            for a in call_args {
                                cenv.push(a);
                                if let ExprKind::Lam { body, .. } = arena.expr_kind(origin) {
                                    origin = body;
                                }
                            }
                            acc = VmVal::Closure {
                                code: target_code,
                                remaining: (rem - consumed) as u32,
                                origin,
                                env: cenv,
                                lvl_args: clvls,
                            };
                            None
                        }
                        VmVal::Neutral { head, mut spine } => {
                            spine.extend(call_args);
                            acc = VmVal::Neutral { head, spine };
                            None
                        }
                        other => {
                            let mut e = other.quote(arena);
                            for a in call_args {
                                let ae = a.quote(arena);
                                e = arena.mk_app(e, ae);
                            }
                            acc = VmVal::Expr(e);
                            None
                        }
                    };
                    if let Some(val) = return_val {
                        if let Some(frame) = call_frames.pop() {
                            acc = val;
                            pc = frame.pc;
                            env = frame.env;
                            lvl_args = frame.lvl_args;
                            pending = frame.pending;
                            stack = frame.stack;
                            continue;
                        }
                        return Ok(val);
                    }
                }

                Op::Return => {
                    let ret_val = core::mem::replace(&mut acc, VmVal::Nat(BigNat::ZERO));
                    let out_val = match ret_val {
                        VmVal::Closure {
                            code: target_code,
                            remaining,
                            env: mut cenv,
                            lvl_args: clvls,
                            ..
                        } if !pending.is_empty() && (remaining as usize) <= pending.len() => {
                            for _ in 0..remaining {
                                cenv.push(pending.pop().unwrap());
                            }
                            env = cenv;
                            lvl_args = clvls;
                            pc = target_code.0 as usize;
                            continue;
                        }
                        VmVal::Neutral {
                            head: NeutralHead::Const { id, levels },
                            spine,
                        } if unfold_defs
                            && matches_schema(
                                self.meta.get(id),
                                SCHEMA_TAIL_JUMP_MASK,
                                SCHEMA_TAIL_JUMP_VAL,
                            ) =>
                        {
                            if let Some(ConstantInfo::Def(def)) = self.get_decl(id) {
                                for a in spine.into_iter().rev() {
                                    pending.push(a);
                                }
                                env.clear();
                                lvl_args = levels;
                                pc = def.code.0 as usize;
                                continue;
                            }
                            let mut s = spine;
                            s.extend(core::mem::take(&mut pending).into_iter().rev());
                            VmVal::Neutral {
                                head: NeutralHead::Const { id, levels },
                                spine: s,
                            }
                        }
                        VmVal::Neutral { head, mut spine } => {
                            if !pending.is_empty() {
                                spine.extend(core::mem::take(&mut pending).into_iter().rev());
                            }
                            VmVal::Neutral { head, spine }
                        }
                        other => {
                            if pending.is_empty() {
                                other
                            } else {
                                let mut e = other.quote(arena);
                                while let Some(a) = pending.pop() {
                                    let ae = a.quote(arena);
                                    e = arena.mk_app(e, ae);
                                }
                                VmVal::Expr(e)
                            }
                        }
                    };
                    if let Some(frame) = call_frames.pop() {
                        acc = out_val;
                        pc = frame.pc;
                        env = frame.env;
                        lvl_args = frame.lvl_args;
                        pending = frame.pending;
                        stack = frame.stack;
                        continue;
                    }
                    return Ok(out_val);
                }
            }
        }
    }
}

/// Mirrors Lean 4 `string_lit_to_constructor` / `Lean.Expr.toCtorIfLit`:
/// `expand(LitStr s) = String.ofList (List.cons.{0} Char (Char.ofNat n₁) (… (List.nil.{0} Char)))`.
///
/// Uses a zero-alloc `[u32; 64]` stack buffer for strings up to 64 Unicode scalar values and
/// spills only longer literals into the reusable `spill` buffer. Returns `None` unless
/// `String.ofList`, `List.nil`, `List.cons`, `Char`, and `Char.ofNat` all passed structural
/// `WellKnown` validation.
pub fn string_lit_to_ctor(
    arena: &mut Arena,
    wk: &WellKnown,
    sid: lbc_isa::StrId,
    spill: &mut Vec<u32>,
) -> Option<ExprId> {
    let string_of_list = wk.string_of_list?;
    let list_nil = wk.list_nil?;
    let list_cons = wk.list_cons?;
    let char_id = wk.char?;
    let char_of_nat = wk.char_of_nat?;

    let mut stack_buf = [0u32; 64];
    let mut stack_len = 0usize;
    let mut spilled = false;
    for ch in arena.get_str(sid).chars() {
        let cp = ch as u32;
        if !spilled {
            if stack_len < stack_buf.len() {
                stack_buf[stack_len] = cp;
                stack_len += 1;
            } else {
                spill.clear();
                spill.extend_from_slice(&stack_buf);
                spill.push(cp);
                spilled = true;
            }
        } else {
            spill.push(cp);
        }
    }
    let codepoints: &[u32] = if spilled {
        spill.as_slice()
    } else {
        &stack_buf[..stack_len]
    };

    let lvl_zero = arena.lvl_zero();
    let char_ty = arena.mk_const(char_id, &[]);
    let nil_fn = arena.mk_const(list_nil, &[lvl_zero]);
    let mut acc = arena.mk_app(nil_fn, char_ty);

    if !codepoints.is_empty() {
        let cons_fn = arena.mk_const(list_cons, &[lvl_zero]);
        let cons_char = arena.mk_app(cons_fn, char_ty);
        let char_of_nat_c = arena.mk_const(char_of_nat, &[]);
        for &cp in codepoints.iter().rev() {
            let lit = arena.mk_lit_nat(BigNat::from_u64(cp as u64));
            let ch = arena.mk_app(char_of_nat_c, lit);
            let step = arena.mk_app(cons_char, ch);
            acc = arena.mk_app(step, acc);
        }
    }

    let of_list_c = arena.mk_const(string_of_list, &[]);
    Some(arena.mk_app(of_list_c, acc))
}

#[cfg(test)]
mod tests {
    use super::*;
    use lbc_isa::bytecode::CodeBuilder;
    use lbc_isa::decl::{ConstantHeader, DefinitionVal};
    use lbc_isa::{BinderInfo, Bundle, DefinitionSafety, ReducibilityHints};

    #[test]
    fn nat_window_checks_keys_after_wrap_and_drops_values_between_declarations() {
        let mut caches = VmCaches::new();
        let base = BigNat::ONE.shl_usize(4096);
        for i in 0..=VmCaches::NAT_SLOTS as u32 {
            let n = base.add(&BigNat::from_u64(i as u64));
            caches.remember_nat(ExprId(i), &n);
            assert_eq!(caches.cached_nat(ExprId(i)), Some(&n));
        }
        assert_eq!(caches.nat_values.len(), VmCaches::NAT_SLOTS);
        assert!(caches.cached_nat(ExprId(0)).is_none());
        assert!(caches.whnf_nat.get(ExprId(0)).is_some());
        let huge = BigNat::ONE.shl_usize(VmCaches::MAX_LIMBS * 64);
        caches.remember_nat(ExprId(1000), &huge);
        assert!(caches.cached_nat(ExprId(1000)).is_none());
        caches.clear_ephemeral();
        assert!(caches.nat_values.is_empty());
        assert!(caches.whnf_nat.get(ExprId(1)).is_none());
        caches.remember_nat(ExprId(1), &base);
        assert_eq!(caches.cached_nat(ExprId(1)), Some(&base));
        caches.clear();
        assert!(caches.cached_nat(ExprId(1)).is_none());
    }

    #[test]
    fn let_bound_thunks_share_unreduced_terms() {
        let mut arena = Arena::new();
        let f = arena.mk_fvar(1);
        let last = arena.mk_bvar(0);
        let body = arena.mk_app(f, last);
        let mut expected = arena.mk_lit_nat(BigNat::from_u64(7));
        let mut cb = CodeBuilder::new();
        let entry = cb.pos();
        cb.emit(Op::NatSmall, 7);
        cb.emit(Op::LetPush, 0);
        for _ in 0..12 {
            cb.emit(Op::EvalExpr, body.0);
            cb.emit(Op::LetPush, 0);
            expected = arena.mk_app(f, expected);
        }
        cb.emit(Op::Access, 0);
        cb.emit(Op::Return, 0);
        let known = WellKnown::default();
        let meta = ConstMetaTable::default();
        let mut caches = VmCaches::new();
        let mut vm = Vm::new(
            &[],
            &meta,
            &cb.words,
            &known,
            &mut caches,
            VmConfig { fuel: 32 },
        );
        let result = vm
            .exec_bytecode(
                &mut arena,
                entry,
                &[],
                Vec::new(),
                Vec::new(),
                true,
                &mut NoKRule,
            )
            .unwrap();
        assert!(matches!(result, VmVal::Expr(e) if e == expected));
    }

    #[test]
    fn tail_branch_capture_preserves_binders_and_extra_arguments() {
        let mut arena = Arena::new();
        let name = arena.mk_name_path("x");
        let level = arena.lvl_zero();
        let ty = arena.mk_sort(level);
        let head = arena.mk_fvar(1);
        let arg = arena.mk_fvar(2);
        let extra = arena.mk_fvar(3);
        // (fun f x => f (fun _ => x)) head arg extra
        let outer = arena.mk_bvar(1);
        let branch = arena.mk_lam(name, ty, outer, BinderInfo::Default);
        let body = arena.mk_app(outer, branch);
        let inner = arena.mk_lam(name, ty, body, BinderInfo::Default);
        let root = arena.mk_lam(name, ty, inner, BinderInfo::Default);
        let mut cb = CodeBuilder::new();
        let entry = crate::compile_chunk(&arena, root, &mut cb, &mut crate::CompileScratch::new());
        let meta = ConstMetaTable::default();
        let known = WellKnown::default();
        let mut caches = VmCaches::new();
        let mut vm = Vm::new(
            &[],
            &meta,
            &cb.words,
            &known,
            &mut caches,
            VmConfig { fuel: 3 },
        );
        let args = [head, arg, extra].into_iter().map(VmVal::Expr).collect();
        let result = vm
            .exec_bytecode(
                &mut arena,
                entry,
                &[],
                Vec::new(),
                args,
                false,
                &mut NoKRule,
            )
            .unwrap();
        let expected_branch = arena.mk_lam(name, ty, arg, BinderInfo::Default);
        let expected_head = arena.mk_app(head, expected_branch);
        let expected = arena.mk_app(expected_head, extra);
        assert_eq!(result.quote(&mut arena), expected);
    }

    #[test]
    fn shifting_zero_never_allocates_a_huge_integer() {
        let mut arena = Arena::new();
        let known = WellKnown::default();
        let meta = ConstMetaTable::default();
        let mut caches = VmCaches::new();
        let vm = Vm::new(&[], &meta, &[], &known, &mut caches, VmConfig { fuel: 32 });
        let zero = arena.mk_lit_nat(BigNat::ZERO);
        let one = BigNat::from_u64(1);
        let huge = one.shl_usize(64);
        assert_eq!(
            vm.eval_nat_binop(&mut arena, WellKnownTag::NatShl, &BigNat::ZERO, &huge),
            Some(zero)
        );
        assert_eq!(
            vm.eval_nat_binop(&mut arena, WellKnownTag::NatShl, &one, &huge),
            None
        );
    }

    #[test]
    fn nat_operand_probe_reserves_fuel_for_fallback() {
        let mut arena = Arena::new();
        let zero = arena.lvl_zero();
        let one = arena.lvl_succ(zero);
        let prop = arena.mk_sort(zero);
        let type_zero = arena.mk_sort(one);
        let literal = arena.mk_lit_nat(BigNat::from_u64(4));
        let name = arena.mk_name_path("unused");
        let mut closed = literal;
        let mut symbolic = arena.mk_fvar(1);
        for _ in 0..=NAT_PROBE_MAX_FUEL {
            symbolic = arena.mk_let(name, type_zero, prop, symbolic, true);
            closed = arena.mk_let(name, type_zero, prop, closed, true);
        }

        let known = WellKnown::default();
        let meta = ConstMetaTable::default();
        let mut caches = VmCaches::new();
        let start = 1024;
        let mut vm = Vm::new(
            &[],
            &meta,
            &[],
            &known,
            &mut caches,
            VmConfig { fuel: start },
        );

        assert_eq!(
            vm.probe_nat_operand(&mut arena, symbolic, &mut NoKRule),
            Ok(None)
        );
        assert_eq!(vm.fuel, start - NAT_PROBE_MAX_FUEL);
        vm.fuel = 12;
        assert_eq!(
            vm.probe_nat_operand(&mut arena, symbolic, &mut NoKRule),
            Ok(None)
        );
        assert_eq!(vm.fuel, 9);

        vm.fuel = start;
        assert_eq!(
            vm.probe_nat_operand(&mut arena, closed, &mut NoKRule),
            Ok(Some(BigNat::from_u64(4)))
        );
        assert!(start - vm.fuel > NAT_PROBE_MAX_FUEL);
        vm.fuel = 0;
        assert_eq!(
            vm.probe_nat_operand(&mut arena, symbolic, &mut NoKRule),
            Err(VmError::OutOfFuel)
        );
    }

    #[test]
    fn nat_operand_probe_charges_cached_successors() {
        let mut arena = Arena::new();
        let known = WellKnown {
            nat_succ: Some(ConstId(0)),
            ..WellKnown::default()
        };
        let succ = arena.mk_const(ConstId(0), &[]);
        let mut term = arena.mk_fvar(1);
        let mut caches = VmCaches::new();
        for _ in 0..16 {
            term = arena.mk_app(succ, term);
            caches.whnf_core.insert(term, term);
        }
        let meta = ConstMetaTable::default();
        let mut vm = Vm::new(&[], &meta, &[], &known, &mut caches, VmConfig { fuel: 12 });

        assert_eq!(
            vm.probe_nat_operand(&mut arena, term, &mut NoKRule),
            Ok(None)
        );
        assert_eq!(vm.fuel, 9);
    }

    #[test]
    fn bytecode_vm_reduces_church_numerals_and_open_fvars() {
        let mut b = Bundle::new();
        let zero = b.arena.lvl_zero();
        let one = b.arena.lvl_succ(zero);
        let type0 = b.arena.mk_sort(one);
        let a_n = b.arena.mk_name_path("a");
        let f_n = b.arena.mk_name_path("f");
        let x_n = b.arena.mk_name_path("x");
        let b0 = b.arena.mk_bvar(0);
        let b1 = b.arena.mk_bvar(1);

        let fx = b.arena.mk_app(b1, b0);
        let ffx = b.arena.mk_app(b1, fx);
        let a_to_a = b.arena.mk_pi(x_n, b0, b1, BinderInfo::Default);
        let lam_x = b.arena.mk_lam(x_n, b1, ffx, BinderInfo::Default);
        let lam_f = b.arena.mk_lam(f_n, a_to_a, lam_x, BinderInfo::Default);
        let apply2_val = b.arena.mk_lam(a_n, type0, lam_f, BinderInfo::Default);

        let mut cb = CodeBuilder::new();
        let entry = cb.pos();
        cb.emit(Op::Grab, 3);
        cb.emit_word(apply2_val.0);
        cb.emit(Op::Access, 0);
        cb.emit(Op::Push, 0);
        cb.emit(Op::Access, 1);
        cb.emit(Op::Apply, 1);
        cb.emit(Op::Push, 0);
        cb.emit(Op::Access, 1);
        cb.emit(Op::TailApply, 1);
        cb.emit(Op::Return, 0);
        b.code = cb.words;

        let apply2_id = ConstId(0);
        b.decls.push(ConstantInfo::Def(DefinitionVal {
            header: ConstantHeader {
                id: apply2_id,
                name: b.arena.mk_name_path("apply2"),
                level_params: Vec::new(),
                ty: type0,
            },
            value: apply2_val,
            code: entry,
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
        }));

        let (wk, meta) = WellKnown::resolve_with_meta(&b.arena, &b.decls);
        let mut caches = VmCaches::new();
        let mut vm = Vm::new(&b.decls, &meta, &b.code, &wk, &mut caches, VmConfig::default());

        let fv_a = b.arena.mk_fvar(0);
        let fv_f = b.arena.mk_fvar(1);
        let fv_x = b.arena.mk_fvar(2);
        let c = b.arena.mk_const(apply2_id, &[]);
        let e1 = b.arena.mk_app(c, fv_a);
        let e2 = b.arena.mk_app(e1, fv_f);
        let call = b.arena.mk_app(e2, fv_x);

        let reduced = vm.whnf(&mut b.arena, call).expect("whnf failed");
        let fx_expected = b.arena.mk_app(fv_f, fv_x);
        let expected = b.arena.mk_app(fv_f, fx_expected);
        assert_eq!(reduced, expected);
        assert!(vm.stats.bytecode_calls >= 1);
        assert!(vm.stats.bytecode_steps >= 5);
    }

    #[test]
    fn tail_call_flatten_survives_2500_tail_steps_and_still_enforces_fuel() {
        // Construct a self-tail-recursive `loop_def : Nat -> Nat` compiled with `Op::TailApply`
        // that loops unconditionally via `SCHEMA_TAIL_JUMP` -> verifies fuel termination (`OutOfFuel`),
        // AND a 2,500-deep `Closure` tail-chain (> 2x `call_depth == 1024`) -> verifies O(1) stack depth.
        let mut b = Bundle::new();
        let zero = b.arena.lvl_zero();
        let one = b.arena.lvl_succ(zero);
        let type0 = b.arena.mk_sort(one);
        let loop_id = ConstId(0);
        let id_id = ConstId(1);

        let mut cb = CodeBuilder::new();
        // `loop_def` (ConstId 0): TailApply self with 0 args -> infinite tail loop
        let loop_entry = cb.pos();
        let loop_const = b.arena.mk_const(loop_id, &[]);
        cb.emit(Op::Const, loop_id.0);
        cb.emit_word(loop_const.0);
        cb.emit(Op::Return, 0);

        // `chain_step` (ConstId 1): `fun (x : Type) => x` — invoke 2,500-deep nested `App(id, ...)`
        // via `TailApply` through `exec_bytecode` to confirm `call_depth` never exceeds 2.
        let x_n = b.arena.mk_name_path("x");
        let b0 = b.arena.mk_bvar(0);
        let id_lam = b.arena.mk_lam(x_n, type0, b0, BinderInfo::Default);
        let id_entry = cb.pos();
        cb.emit(Op::Grab, 1);
        cb.emit_word(id_lam.0);
        cb.emit(Op::Access, 0);
        cb.emit(Op::Return, 0);

        b.code = cb.words;
        b.decls.push(ConstantInfo::Def(DefinitionVal {
            header: ConstantHeader {
                id: loop_id,
                name: b.arena.mk_name_path("tail_loop"),
                level_params: Vec::new(),
                ty: type0,
            },
            value: loop_const,
            code: loop_entry,
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
        }));
        b.decls.push(ConstantInfo::Def(DefinitionVal {
            header: ConstantHeader {
                id: id_id,
                name: b.arena.mk_name_path("tail_id"),
                level_params: Vec::new(),
                ty: type0,
            },
            value: id_lam,
            code: id_entry,
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
        }));

        let (wk, meta) = WellKnown::resolve_with_meta(&b.arena, &b.decls);
        let mut caches = VmCaches::new();

        // 1. Fuel soundness guard: infinite tail jump MUST hit `OutOfFuel` with zero scratch leakage!
        let prev_scratch = b.arena.enter_scratch();
        let scratch_before = b.arena.scratch_exprs.len();
        let mut vm_fuel = Vm::new(
            &b.decls,
            &meta,
            &b.code,
            &wk,
            &mut caches,
            VmConfig { fuel: 5_000 },
        );
        let err = vm_fuel.whnf(&mut b.arena, loop_const).unwrap_err();
        assert_eq!(err, VmError::OutOfFuel);
        assert_eq!(
            b.arena.scratch_exprs.len(),
            scratch_before,
            "diverging tail-call loop must not accumulate ScratchArena nodes"
        );
        assert_eq!(vm_fuel.call_depth, 0);
        b.arena.set_scratch_mode(prev_scratch);

        // 2. Deep 2,500-nested `tail_id (tail_id (... (tail_id fvar0)))` (> 2x call_depth limit 1024):
        // With `TailCallFlatten`, `Op::Return` returns `VmVal::Expr(arg)` back to `whnf_impl_uncached`'s
        // outer loop, reducing all 2,500 layers at `call_depth <= 2` with zero scratch leakage!
        let fv0 = b.arena.mk_fvar(0);
        let id_c = b.arena.mk_const(id_id, &[]);
        let mut nested = fv0;
        for _ in 0..2_500 {
            nested = b.arena.mk_app(id_c, nested);
        }
        let prev_scratch = b.arena.enter_scratch();
        let scratch_before_deep = b.arena.scratch_exprs.len();
        let mut vm_deep = Vm::new(
            &b.decls,
            &meta,
            &b.code,
            &wk,
            &mut caches,
            VmConfig { fuel: 200_000 },
        );
        let reduced = vm_deep
            .whnf(&mut b.arena, nested)
            .expect("2500-deep tail chain must succeed");
        assert_eq!(reduced, fv0);
        assert_eq!(vm_deep.call_depth, 0);
        assert_eq!(
            b.arena.scratch_exprs.len(),
            scratch_before_deep,
            "2500-deep tail-id reduction must not leak ScratchArena nodes"
        );
        b.arena.set_scratch_mode(prev_scratch);
    }

    #[test]
    fn flat_continuation_stack_survives_2500_deep_proj_and_non_tail_closure_calls() {
        use lbc_isa::decl::{ConstructorVal, InductiveVal};
        let mut b = Bundle::new();
        let zero = b.arena.lvl_zero();
        let one = b.arena.lvl_succ(zero);
        let type0 = b.arena.mk_sort(one);
        let box_ind_id = ConstId(0);
        let box_mk_id = ConstId(1);
        let wrap_id = ConstId(2);

        let ind_c = b.arena.mk_const(box_ind_id, &[]);
        let mk_c = b.arena.mk_const(box_mk_id, &[]);
        let x_n = b.arena.mk_name_path("x");
        let b0 = b.arena.mk_bvar(0);
        let mk_ty = b.arena.mk_pi(x_n, type0, ind_c, BinderInfo::Default);
        let wrap_lam = b.arena.mk_lam(x_n, type0, b0, BinderInfo::Default);

        // Non-tail `Op::Apply` of a saturated `Closure` (`(fun x => x) y`), chained 2,500 deep
        // inside nested `Proj(Box, 0, Box.mk (...))` — verifies BOTH `WhnfFrame::Proj` and
        // `BcCallFrame` execute at O(1) Rust stack depth (> 2x `call_depth == 1024`).
        let mut cb = CodeBuilder::new();
        let id_closure_pc = cb.pos();
        cb.emit(Op::Grab, 1);
        cb.emit_word(wrap_lam.0);
        cb.emit(Op::Access, 0);
        cb.emit(Op::Return, 0);

        let wrap_entry = cb.pos();
        cb.emit(Op::Grab, 1);
        cb.emit_word(wrap_lam.0);
        cb.emit(Op::Access, 0);
        cb.emit(Op::Push, 0);
        cb.emit(Op::Closure, wrap_lam.0);
        cb.emit_word(id_closure_pc.0);
        cb.emit(Op::Apply, 1); // non-tail saturated Closure call -> exercises `BcCallFrame`
        cb.emit(Op::Return, 0);
        b.code = cb.words;

        b.decls.push(ConstantInfo::Induct(InductiveVal {
            header: ConstantHeader {
                id: box_ind_id,
                name: b.arena.mk_name_path("Box"),
                level_params: Vec::new(),
                ty: type0,
            },
            num_params: 0,
            num_indices: 0,
            all: vec![box_ind_id],
            ctors: vec![box_mk_id],
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        }));
        b.decls.push(ConstantInfo::Ctor(ConstructorVal {
            header: ConstantHeader {
                id: box_mk_id,
                name: b.arena.mk_name_path("Box.mk"),
                level_params: Vec::new(),
                ty: mk_ty,
            },
            induct: box_ind_id,
            cidx: 0,
            num_params: 0,
            num_fields: 1,
            is_unsafe: false,
        }));
        b.decls.push(ConstantInfo::Def(DefinitionVal {
            header: ConstantHeader {
                id: wrap_id,
                name: b.arena.mk_name_path("non_tail_wrap"),
                level_params: Vec::new(),
                ty: type0,
            },
            value: wrap_lam,
            code: wrap_entry,
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
        }));

        let (wk, meta) = WellKnown::resolve_with_meta(&b.arena, &b.decls);
        let mut caches = VmCaches::new();
        let fv0 = b.arena.mk_fvar(42);
        let wrap_c = b.arena.mk_const(wrap_id, &[]);

        // Build 2,500-deep `Proj(Box, 0, non_tail_wrap (Box.mk (Proj(Box, 0, ...))))`
        let mut expr = fv0;
        for _ in 0..2_500 {
            let boxed = b.arena.mk_app(mk_c, expr);
            let wrapped = b.arena.mk_app(wrap_c, boxed);
            expr = b.arena.mk_proj(box_ind_id, 0, wrapped);
        }

        let mut vm = Vm::new(
            &b.decls,
            &meta,
            &b.code,
            &wk,
            &mut caches,
            VmConfig { fuel: 500_000 },
        );
        let reduced = vm
            .whnf(&mut b.arena, expr)
            .expect("2500-deep interleaved Proj + non-tail Closure chain must succeed");
        assert_eq!(reduced, fv0);
        assert_eq!(vm.call_depth, 0);
        assert_eq!(vm.stats.proj_reductions, 2_500);
    }
}
