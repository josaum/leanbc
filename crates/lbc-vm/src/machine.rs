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
    pub bytecode_steps: u64,
    pub bytecode_calls: u64,
    pub nat_fast_ops: u64,
    pub rec_reductions: u64,
    pub proj_reductions: u64,
    pub quot_reductions: u64,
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
    pub whnf_nat: GenMap<ExprId, ExprId>,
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
            str_char_buf: Vec::new(),
            win_lookups: 0,
            win_probes: 0,
            win_perm_hits: 0,
            win_scratch_hits: 0,
            win_misses: 0,
        }
    }

    /// O(1) clear of ephemeral per-declaration caches, keeping crystallized `perm_whnf` warm.
    #[inline(always)]
    pub fn clear_ephemeral(&mut self) {
        self.whnf.clear();
        self.whnf_core.clear();
        self.whnf_nat.clear();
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
        self.whnf.clear();
        self.whnf_core.clear();
        self.whnf_nat.clear();
    }
}

/// Open-term call-by-name ZAM Bytecode Reduction VM for Lean 4 CIC terms.
pub struct Vm<'a, 'c> {
    pub decls: &'a [ConstantInfo],
    pub meta: &'a ConstMetaTable,
    pub code: &'a [u32],
    pub wk: &'a WellKnown,
    pub caches: &'c mut VmCaches,
    pub fuel: u64,
    pub call_depth: u32,
    in_extract_nat: bool,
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
            caches,
            fuel: cfg.fuel,
            call_depth: 0,
            in_extract_nat: false,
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

        if unfold_defs {
            if self.in_extract_nat {
                if let Some(c) = self.caches.whnf_nat.get(orig_expr) {
                    self.caches.win_scratch_hits += 1;
                    return Ok(c);
                }
            } else {
                if !orig_expr.is_scratch() {
                    let (hit, probes) = self.caches.perm_whnf.get_instrumented(orig_expr);
                    self.caches.win_lookups += 1;
                    self.caches.win_probes += probes as u64;
                    if let Some(c) = hit {
                        self.caches.win_perm_hits += 1;
                        return Ok(c);
                    }
                }
                let (hit, probes) = self.caches.whnf.get_instrumented(orig_expr);
                self.caches.win_lookups += 1;
                self.caches.win_probes += probes as u64;
                if let Some(c) = hit {
                    self.caches.win_scratch_hits += 1;
                    return Ok(c);
                }
            }
        } else {
            let (hit, probes) = self.caches.whnf_core.get_instrumented(orig_expr);
            self.caches.win_lookups += 1;
            self.caches.win_probes += probes as u64;
            if let Some(c) = hit {
                self.caches.win_scratch_hits += 1;
                return Ok(c);
            }
        }
        self.caches.win_misses += 1;

        if self.call_depth > 1024 {
            return Err(VmError::CallDepthExceeded(orig_expr.0));
        }
        self.call_depth += 1;
        let res = self.whnf_impl_uncached(arena, orig_expr, unfold_defs, k_hook);
        self.call_depth -= 1;
        let res = res?;
        if unfold_defs {
            if self.in_extract_nat {
                self.caches.whnf_nat.insert(orig_expr, res);
            } else if !orig_expr.is_scratch()
                && !res.is_scratch()
                && !node.has_fvar()
                && !node.has_loose_bvars()
            {
                self.caches.perm_whnf.insert(orig_expr, res);
            } else {
                self.caches.whnf.insert(orig_expr, res);
            }
        } else {
            self.caches.whnf_core.insert(orig_expr, res);
        }
        Ok(res)
    }

    fn whnf_impl_uncached<K: KRuleHook>(
        &mut self,
        arena: &mut Arena,
        mut expr: ExprId,
        unfold_defs: bool,
        k_hook: &mut K,
    ) -> Result<ExprId, VmError> {
        loop {
            self.tick()?;
            match arena.expr_kind(expr) {
                ExprKind::BVar(_)
                | ExprKind::Sort(_)
                | ExprKind::Lam { .. }
                | ExprKind::Pi { .. }
                | ExprKind::LitNatSmall(_)
                | ExprKind::LitNatBig(_)
                | ExprKind::LitStr(_) => return Ok(expr),

                ExprKind::FVar(fid) => {
                    // Mirrors Lean 4 `type_checker::whnf_fvar`: zeta-reduce let-bound FVars in both whnf and whnf_core.
                    if let Some(val) = k_hook.lookup_let_fvar(fid) {
                        expr = val;
                        continue;
                    }
                    return Ok(expr);
                }

                ExprKind::Let { val, body, .. } => {
                    expr = crate::subst::instantiate_one(arena, body, val);
                }

                ExprKind::Proj {
                    type_id,
                    field_idx,
                    struct_expr,
                } => {
                    if let Some(reduced) =
                        self.reduce_proj_expr(arena, type_id, field_idx, struct_expr, k_hook)?
                    {
                        expr = reduced;
                    } else {
                        return Ok(expr);
                    }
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
                                if next == expr {
                                    return Ok(expr);
                                }
                                expr = next;
                                continue;
                            }
                            expr = inst_expr_levels(arena, def.value, &lvls);
                            continue;
                        }
                    }
                    return Ok(expr);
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
                        _ => self.whnf_impl(arena, head, false, k_hook)?,
                    };

                    if let ExprKind::Lam { .. } = arena.expr_kind(head_whnf) {
                        let mut cur = head_whnf;
                        let mut subst = Vec::new();
                        let mut consumed = 0usize;
                        while consumed < args.len() {
                            if let ExprKind::Lam { body, .. } = arena.expr_kind(cur) {
                                subst.push(args[consumed]);
                                consumed += 1;
                                cur = body;
                            } else {
                                break;
                            }
                        }
                        let mut next = instantiate_bvars_rev(arena, cur, &subst);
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

                    if let ExprKind::FVar(fid) = arena.expr_kind(head_whnf) {
                        if let Some(val) = k_hook.lookup_let_fvar(fid) {
                            let mut rebuilt = val;
                            for &a in &args {
                                rebuilt = arena.mk_app(rebuilt, a);
                            }
                            expr = rebuilt;
                            continue;
                        }
                    }

                    if let ExprKind::Const { id, .. } = arena.expr_kind(head_whnf) {
                        let cmeta = self.meta.get(id);

                        if (cmeta & CM_IS_NAT_BUILTIN) != 0 {
                            if let Some(res) = self.try_reduce_nat(arena, cmeta, &args, k_hook)? {
                                expr = res;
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
                                        if let Some(res) = self.try_reduce_rec(
                                            arena,
                                            cmeta,
                                            rec,
                                            &lvls,
                                            &args,
                                            unfold_defs,
                                            k_hook,
                                        )? {
                                            expr = res;
                                            continue;
                                        }
                                    }
                                }
                            }
                            CM_KIND_QUOT => {
                                if (cmeta & CM_IS_QUOT_LIFT) != 0 && args.len() >= 6 {
                                    if let Some(res) =
                                        self.try_reduce_quot_lift(arena, &args, k_hook)?
                                    {
                                        expr = res;
                                        continue;
                                    }
                                }
                            }
                            CM_KIND_DEF => {
                                if unfold_defs
                                    && !(self.in_extract_nat && (cmeta & CM_IS_NAT_BUILTIN) != 0)
                                {
                                    let lvls = match arena.expr_kind(head_whnf) {
                                        ExprKind::Const { levels, .. } => levels.to_vec(),
                                        _ => Vec::new(),
                                    };
                                    if let Some(ConstantInfo::Def(def)) = self.get_decl(id) {
                                        if (cmeta & CM_HAS_BYTECODE) != 0 {
                                            let vm_args: Vec<VmVal> =
                                                args.iter().map(|&a| VmVal::Expr(a)).collect();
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
                                            if next == expr {
                                                return Ok(expr);
                                            }
                                            expr = next;
                                            continue;
                                        }
                                        let mut next = inst_expr_levels(arena, def.value, &lvls);
                                        for &a in &args {
                                            next = arena.mk_app(next, a);
                                        }
                                        expr = next;
                                        continue;
                                    }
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
                        return Ok(rebuilt);
                    }
                    return Ok(expr);
                }
            }
        }
    }

    fn reduce_proj_expr<K: KRuleHook>(
        &mut self,
        arena: &mut Arena,
        _type_id: ConstId,
        field_idx: u32,
        struct_expr: ExprId,
        k_hook: &mut K,
    ) -> Result<Option<ExprId>, VmError> {
        let mut s = self.whnf_impl(arena, struct_expr, true, k_hook)?;
        if let ExprKind::LitStr(sid) = arena.expr_kind(s) {
            if let Some(expanded) =
                string_lit_to_ctor(arena, self.wk, sid, &mut self.caches.str_char_buf)
            {
                s = self.whnf_impl(arena, expanded, true, k_hook)?;
            }
        }
        if let Some((ctor_id, ctor_args)) = self.extract_ctor_app(arena, s)? {
            if let Some(ConstantInfo::Ctor(cval)) = self.get_decl(ctor_id) {
                let idx = (cval.num_params + field_idx) as usize;
                if let Some(&field_val) = ctor_args.get(idx) {
                    self.stats.proj_reductions += 1;
                    return Ok(Some(field_val));
                }
            }
        }
        Ok(None)
    }

    fn extract_nat<K: KRuleHook>(
        &mut self,
        arena: &mut Arena,
        expr: ExprId,
        k_hook: &mut K,
    ) -> Result<Option<BigNat>, VmError> {
        let w = self.whnf_impl(arena, expr, false, k_hook)?;
        if let Some(n) = self.match_nat_literal(arena, w, k_hook)? {
            return Ok(Some(n));
        }
        let (head, _) = Self::split_app(arena, w);
        if let ExprKind::Const { id, .. } = arena.expr_kind(head) {
            if self.is_nat_builtin(id) {
                return Ok(None);
            }
        }
        let prev = self.in_extract_nat;
        self.in_extract_nat = true;
        let w_full = self.whnf_impl(arena, w, true, k_hook);
        self.in_extract_nat = prev;
        let w_full = w_full?;
        self.match_nat_literal(arena, w_full, k_hook)
    }

    fn split_app(arena: &Arena, mut e: ExprId) -> (ExprId, usize) {
        let mut n = 0;
        while let ExprKind::App { fn_expr, .. } = arena.expr_kind(e) {
            e = fn_expr;
            n += 1;
        }
        (e, n)
    }

    fn match_nat_literal<K: KRuleHook>(
        &mut self,
        arena: &mut Arena,
        w: ExprId,
        k_hook: &mut K,
    ) -> Result<Option<BigNat>, VmError> {
        Ok(match arena.expr_kind(w) {
            ExprKind::LitNatSmall(v) => Some(BigNat::from_u64(v)),
            ExprKind::LitNatBig(bid) => Some(arena.get_bignat(bid).clone()),
            ExprKind::Const { id, .. } if self.wk.nat_zero == Some(id) => Some(BigNat::ZERO),
            ExprKind::App { fn_expr, arg } => {
                if let ExprKind::Const { id, .. } = arena.expr_kind(fn_expr) {
                    if self.wk.nat_succ == Some(id) {
                        return Ok(self.extract_nat(arena, arg, k_hook)?.map(|n| n.succ()));
                    }
                }
                None
            }
            _ => None,
        })
    }

    fn try_reduce_nat<K: KRuleHook>(
        &mut self,
        arena: &mut Arena,
        cmeta: u64,
        args: &[ExprId],
        k_hook: &mut K,
    ) -> Result<Option<ExprId>, VmError> {
        if (cmeta & CM_IS_NAT_BUILTIN) == 0 {
            return Ok(None);
        }
        let tag = WellKnownTag::from_meta(cmeta);
        if tag == WellKnownTag::NatSucc {
            if args.len() == 1 {
                if let Some(n) = self.extract_nat(arena, args[0], k_hook)? {
                    self.stats.nat_fast_ops += 1;
                    return Ok(Some(arena.mk_lit_nat(n.succ())));
                }
            }
            return Ok(None);
        }
        if args.len() < 2 {
            return Ok(None);
        }

        let Some(a) = self.extract_nat(arena, args[0], k_hook)? else {
            return Ok(None);
        };
        let Some(b) = self.extract_nat(arena, args[1], k_hook)? else {
            return Ok(None);
        };

        let base_res = match tag {
            WellKnownTag::NatAdd => arena.mk_lit_nat(a.add(&b)),
            WellKnownTag::NatSub => arena.mk_lit_nat(a.sub(&b)),
            WellKnownTag::NatMul => arena.mk_lit_nat(a.mul(&b)),
            WellKnownTag::NatDiv => arena.mk_lit_nat(a.div(&b)),
            WellKnownTag::NatMod => arena.mk_lit_nat(a.rem(&b)),
            WellKnownTag::NatPow => {
                let Some(p) = a.pow(&b) else {
                    return Ok(None);
                };
                arena.mk_lit_nat(p)
            }
            WellKnownTag::NatGcd => arena.mk_lit_nat(a.gcd(&b)),
            WellKnownTag::NatLand => arena.mk_lit_nat(a.bitwise_and(&b)),
            WellKnownTag::NatLor => arena.mk_lit_nat(a.bitwise_or(&b)),
            WellKnownTag::NatXor => arena.mk_lit_nat(a.bitwise_xor(&b)),
            WellKnownTag::NatShl => {
                let Some(sh) = b.to_usize() else {
                    return Ok(None);
                };
                if sh > (1 << 20) {
                    return Ok(None);
                }
                arena.mk_lit_nat(a.shl_usize(sh))
            }
            WellKnownTag::NatShr => {
                let sh = b.to_usize().unwrap_or(usize::MAX);
                arena.mk_lit_nat(a.shr_usize(sh))
            }
            WellKnownTag::NatBeq => {
                let Some(cid) = (if a == b {
                    self.wk.bool_true
                } else {
                    self.wk.bool_false
                }) else {
                    return Ok(None);
                };
                arena.mk_const(cid, &[])
            }
            WellKnownTag::NatBle => {
                let Some(cid) = (if a <= b {
                    self.wk.bool_true
                } else {
                    self.wk.bool_false
                }) else {
                    return Ok(None);
                };
                arena.mk_const(cid, &[])
            }
            _ => return Ok(None),
        };

        self.stats.nat_fast_ops += 1;
        let mut out = base_res;
        for &extra in &args[2..] {
            out = arena.mk_app(out, extra);
        }
        Ok(Some(out))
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
        if let ExprKind::Const { id, .. } = arena.expr_kind(head) {
            if (self.meta.get(id) & CM_KIND_MASK) == CM_KIND_CTOR {
                return Ok(Some((id, args)));
            }
        }
        Ok(None)
    }

    #[allow(clippy::too_many_arguments)]
    fn try_reduce_rec<K: KRuleHook>(
        &mut self,
        arena: &mut Arena,
        cmeta: u64,
        rec: &'a RecursorVal,
        rec_levels: &[LevelId],
        args: &[ExprId],
        unfold_defs: bool,
        k_hook: &mut K,
    ) -> Result<Option<ExprId>, VmError> {
        let major_idx = rec.major_idx();
        if args.len() <= major_idx {
            return Ok(None);
        }

        if matches_schema(cmeta, SCHEMA_REC_K_MASK, SCHEMA_REC_K_VAL) && rec.rules.len() == 1 {
            if k_hook.check_k_reduction(arena, self.caches, rec, rec_levels, args)? {
                let rule = &rec.rules[0];
                let prefix_len = (rec.num_params + rec.num_motives + rec.num_minors) as usize;
                let mut rhs_args = Vec::with_capacity(prefix_len + args.len() - major_idx - 1);
                rhs_args.extend_from_slice(&args[..prefix_len]);
                rhs_args.extend_from_slice(&args[major_idx + 1..]);
                self.stats.rec_reductions += 1;
                return Ok(Some(self.invoke_rec_rule(
                    arena,
                    rule.rhs,
                    rule.rhs_code,
                    rec_levels,
                    &rhs_args,
                    unfold_defs,
                    k_hook,
                )?));
            }
        }

        let mut major = self.whnf_impl(arena, args[major_idx], true, k_hook)?;
        if let ExprKind::LitStr(sid) = arena.expr_kind(major) {
            if let Some(expanded) =
                string_lit_to_ctor(arena, self.wk, sid, &mut self.caches.str_char_buf)
            {
                major = self.whnf_impl(arena, expanded, true, k_hook)?;
            }
        }
        let ctor_match = match self.extract_ctor_app(arena, major)? {
            Some(m) => Some(m),
            None => k_hook.to_ctor_when_structure(arena, self.caches, rec, major)?,
        };
        let Some((ctor_id, ctor_args)) = ctor_match else {
            return Ok(None);
        };
        let Some(rule) = rec.rules.iter().find(|r| r.ctor == ctor_id) else {
            return Ok(None);
        };
        let Some(ConstantInfo::Ctor(cval)) = self.get_decl(ctor_id) else {
            return Ok(None);
        };
        let fields_start = cval.num_params as usize;
        if ctor_args.len() != fields_start + (rule.nfields as usize) {
            return Ok(None);
        }

        let prefix_len = (rec.num_params + rec.num_motives + rec.num_minors) as usize;
        let mut rhs_args =
            Vec::with_capacity(prefix_len + (rule.nfields as usize) + args.len() - major_idx - 1);
        rhs_args.extend_from_slice(&args[..prefix_len]);
        rhs_args.extend_from_slice(&ctor_args[fields_start..]);
        rhs_args.extend_from_slice(&args[major_idx + 1..]);

        self.stats.rec_reductions += 1;
        Ok(Some(self.invoke_rec_rule(
            arena,
            rule.rhs,
            rule.rhs_code,
            rec_levels,
            &rhs_args,
            unfold_defs,
            k_hook,
        )?))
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

    fn try_reduce_quot_lift<K: KRuleHook>(
        &mut self,
        arena: &mut Arena,
        args: &[ExprId],
        k_hook: &mut K,
    ) -> Result<Option<ExprId>, VmError> {
        let q = self.whnf_impl(arena, args[5], true, k_hook)?;
        let mut q_args = Vec::new();
        let mut head = q;
        while let ExprKind::App { fn_expr, arg } = arena.expr_kind(head) {
            q_args.push(arg);
            head = fn_expr;
        }
        q_args.reverse();
        if let ExprKind::Const { id, .. } = arena.expr_kind(head) {
            if (self.meta.get(id) & CM_IS_QUOT_MK) != 0 && q_args.len() == 3 {
                self.stats.quot_reductions += 1;
                let mut res = arena.mk_app(args[3], q_args[2]);
                for &extra in &args[6..] {
                    res = arena.mk_app(res, extra);
                }
                return Ok(Some(res));
            }
        }
        Ok(None)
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
        k_hook: &mut K,
    ) -> Result<VmVal, VmError> {
        self.stats.bytecode_calls += 1;
        let mut pc = entry.0 as usize;
        let mut lvl_args: Vec<LevelId> = init_lvls.to_vec();
        let mut pending: Vec<VmVal> = init_args.into_iter().rev().collect();
        let mut stack: Vec<VmVal> = Vec::new();
        let mut acc = VmVal::Nat(BigNat::ZERO);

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
                        return Ok(VmVal::Closure {
                            code: CodeOffset(pc as u32),
                            remaining: (arity - avail) as u32,
                            origin,
                            env,
                            lvl_args,
                        });
                    }
                }

                Op::LetPush => {
                    env.push(acc.clone());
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
                    let se = acc.quote(arena);
                    if let Some(reduced) =
                        self.reduce_proj_expr(arena, type_cid, field_idx, se, k_hook)?
                    {
                        acc = VmVal::Expr(reduced);
                    } else {
                        acc = VmVal::Neutral {
                            head: NeutralHead::Proj {
                                type_id: type_cid,
                                field_idx,
                                struct_val: Box::new(acc),
                            },
                            spine: Vec::new(),
                        };
                    }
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
                    acc = self.apply_vm_val(arena, func, call_args, unfold_defs, k_hook)?;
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
                    match func {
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
                                && !(self.in_extract_nat && (cmeta & CM_IS_NAT_BUILTIN) != 0)
                                && matches_schema(
                                    cmeta,
                                    SCHEMA_TAIL_JUMP_MASK,
                                    SCHEMA_TAIL_JUMP_VAL,
                                )
                            {
                                if let Some(ConstantInfo::Def(def)) = self.get_decl(id) {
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
                            }
                            // TailCallFlatten: hand off tail Rec/Nat/Quot/Def applications to the
                            // caller's outer trampoline (`whnf_impl_uncached`) instead of recursing
                            // through `apply_vm_val` + `exec_bytecode` + `whnf_impl` on the Rust stack.
                            spine.extend(call_args);
                            if stack.is_empty() {
                                spine.extend(pending.into_iter().rev());
                                return Ok(VmVal::Neutral {
                                    head: NeutralHead::Const { id, levels },
                                    spine,
                                });
                            }
                            acc = self.apply_vm_val(
                                arena,
                                VmVal::Neutral {
                                    head: NeutralHead::Const { id, levels },
                                    spine,
                                },
                                Vec::new(),
                                unfold_defs,
                                k_hook,
                            )?;
                        }
                        VmVal::Neutral { head, mut spine } if stack.is_empty() => {
                            spine.extend(call_args);
                            spine.extend(pending.into_iter().rev());
                            return Ok(VmVal::Neutral { head, spine });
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
                            return Ok(VmVal::Expr(e));
                        }
                        other => {
                            acc = self.apply_vm_val(arena, other, call_args, unfold_defs, k_hook)?;
                        }
                    }
                }

                Op::Return => {
                    let ret_val = core::mem::replace(&mut acc, VmVal::Nat(BigNat::ZERO));
                    match ret_val {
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
                            && !(self.in_extract_nat
                                && (self.meta.get(id) & CM_IS_NAT_BUILTIN) != 0)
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
                            s.extend(pending.into_iter().rev());
                            return Ok(VmVal::Neutral {
                                head: NeutralHead::Const { id, levels },
                                spine: s,
                            });
                        }
                        VmVal::Neutral { head, mut spine } => {
                            if !pending.is_empty() {
                                spine.extend(pending.into_iter().rev());
                            }
                            return Ok(VmVal::Neutral { head, spine });
                        }
                        other => {
                            if pending.is_empty() {
                                return Ok(other);
                            }
                            let mut e = other.quote(arena);
                            while let Some(a) = pending.pop() {
                                let ae = a.quote(arena);
                                e = arena.mk_app(e, ae);
                            }
                            return Ok(VmVal::Expr(e));
                        }
                    }
                }
            }
        }
    }

    #[inline(always)]
    fn is_nat_builtin(&self, id: ConstId) -> bool {
        (self.meta.get(id) & CM_IS_NAT_BUILTIN) != 0
    }

    fn apply_vm_val<K: KRuleHook>(
        &mut self,
        arena: &mut Arena,
        func: VmVal,
        args: Vec<VmVal>,
        unfold_defs: bool,
        k_hook: &mut K,
    ) -> Result<VmVal, VmError> {
        if args.is_empty() {
            return Ok(func);
        }
        match func {
            VmVal::Closure {
                code,
                remaining,
                mut origin,
                mut env,
                lvl_args,
            } => {
                let rem = remaining as usize;
                if args.len() >= rem {
                    let mut iter = args.into_iter();
                    for _ in 0..rem {
                        env.push(iter.next().unwrap());
                    }
                    let rest: Vec<VmVal> = iter.collect();
                    self.exec_bytecode(arena, code, &lvl_args, env, rest, unfold_defs, k_hook)
                } else {
                    let consumed = args.len();
                    for a in args {
                        env.push(a);
                        if let ExprKind::Lam { body, .. } = arena.expr_kind(origin) {
                            origin = body;
                        }
                    }
                    Ok(VmVal::Closure {
                        code,
                        remaining: (rem - consumed) as u32,
                        origin,
                        env,
                        lvl_args,
                    })
                }
            }
            VmVal::Neutral {
                head: NeutralHead::Const { id, levels },
                mut spine,
            } => {
                spine.extend(args);
                let cmeta = self.meta.get(id);
                let needs_exprs = (cmeta & CM_IS_NAT_BUILTIN) != 0
                    || matches!(cmeta & CM_KIND_MASK, CM_KIND_REC | CM_KIND_QUOT);
                if needs_exprs {
                    let arg_exprs: Vec<ExprId> = spine.iter().map(|v| v.quote(arena)).collect();
                    if (cmeta & CM_IS_NAT_BUILTIN) != 0 {
                        if let Some(res) = self.try_reduce_nat(arena, cmeta, &arg_exprs, k_hook)? {
                            return Ok(VmVal::Expr(res));
                        }
                    }
                    match cmeta & CM_KIND_MASK {
                        CM_KIND_REC => {
                            let aux = ((cmeta >> CM_AUX8_SHIFT) & 0xff) as usize;
                            if aux == 255 || arg_exprs.len() > aux {
                                if let Some(ConstantInfo::Rec(rec)) = self.get_decl(id) {
                                    if let Some(res) = self.try_reduce_rec(
                                        arena,
                                        cmeta,
                                        rec,
                                        &levels,
                                        &arg_exprs,
                                        unfold_defs,
                                        k_hook,
                                    )? {
                                        return Ok(VmVal::Expr(res));
                                    }
                                }
                            }
                        }
                        CM_KIND_QUOT => {
                            if (cmeta & CM_IS_QUOT_LIFT) != 0 && arg_exprs.len() >= 6 {
                                if let Some(res) =
                                    self.try_reduce_quot_lift(arena, &arg_exprs, k_hook)?
                                {
                                    return Ok(VmVal::Expr(res));
                                }
                            }
                        }
                        _ => {}
                    }
                }
                if unfold_defs
                    && (cmeta & (CM_KIND_MASK | CM_HAS_BYTECODE)) == (CM_KIND_DEF | CM_HAS_BYTECODE)
                    && !(self.in_extract_nat && (cmeta & CM_IS_NAT_BUILTIN) != 0)
                {
                    if let Some(ConstantInfo::Def(def)) = self.get_decl(id) {
                        return self.exec_bytecode(
                            arena,
                            def.code,
                            &levels,
                            Vec::new(),
                            spine,
                            true,
                            k_hook,
                        );
                    }
                }
                Ok(VmVal::Neutral {
                    head: NeutralHead::Const { id, levels },
                    spine,
                })
            }
            VmVal::Neutral { head, mut spine } => {
                spine.extend(args);
                Ok(VmVal::Neutral { head, spine })
            }
            other => {
                let mut e = other.quote(arena);
                for a in args {
                    let ae = a.quote(arena);
                    e = arena.mk_app(e, ae);
                }
                let w = self.whnf_impl(arena, e, unfold_defs, k_hook)?;
                Ok(VmVal::Expr(w))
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
}
