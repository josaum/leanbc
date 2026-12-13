use crate::taint::{AxiomTaint, decl_flags};
use alloc::vec;
use alloc::vec::Vec;
use core::ops::Range;
use lbc_isa::{Arena, BinderInfo, ConstId, ConstantInfo, ExprId, ExprKind, GenSet};
use lbc_vm::WellKnown;

/// Compact interpretive sidecar retained after `ScratchArena` apoptosis wipes proof bodies.
#[derive(Clone, Debug)]
pub struct DeclDigest {
    pub const_id: ConstId,
    pub type_root: ExprId,
    pub taint: AxiomTaint,
    pub type_deps: Range<u32>,
    pub proof_deps: Range<u32>,
    pub dag_nodes: u32,
    pub flags: u16,
}

/// Persistent corpus-level dependency hypergraph & axiom-taint index.
#[derive(Clone, Default, Debug)]
pub struct CorpusIndex {
    /// Indexed directly by `ConstId(u32)`; `None` for declarations not yet digested.
    pub digests: Vec<Option<DeclDigest>>,
    /// Flat dependency pool sliced by `DeclDigest::type_deps` and `DeclDigest::proof_deps`.
    pub dep_pool: Vec<ConstId>,
    /// Custom/non-standard axioms indexed by `(bit - AxiomTaint::FIRST_CUSTOM_AXIOM_BIT)`.
    pub custom_axioms: Vec<ConstId>,
    /// Per-`ConstId` assigned axiom bit (`u32::MAX` = not an axiom).
    pub axiom_bit: Vec<u32>,
}

impl CorpusIndex {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn clear(&mut self) {
        self.digests.clear();
        self.dep_pool.clear();
        self.custom_axioms.clear();
        self.axiom_bit.clear();
    }

    pub fn reserve_decls(&mut self, n: usize) {
        if self.digests.len() < n {
            self.digests.resize(n, None);
        }
        if self.axiom_bit.len() < n {
            self.axiom_bit.resize(n, u32::MAX);
        }
    }

    /// Assign (or reuse) a dedicated taint bit for a non-standard/custom axiom.
    pub fn register_custom_axiom(&mut self, id: ConstId) -> u32 {
        let idx = id.0 as usize;
        if self.axiom_bit.len() <= idx {
            self.axiom_bit.resize(idx + 1, u32::MAX);
        }
        let existing = self.axiom_bit[idx];
        if existing != u32::MAX {
            return existing;
        }
        let bit = AxiomTaint::FIRST_CUSTOM_AXIOM_BIT + self.custom_axioms.len() as u32;
        self.custom_axioms.push(id);
        self.axiom_bit[idx] = bit;
        bit
    }

    #[inline]
    pub fn get(&self, id: ConstId) -> Option<&DeclDigest> {
        self.digests.get(id.0 as usize).and_then(|o| o.as_ref())
    }

    /// Extract the complete transitive dependency cone supporting `target` (deduplicated BFS).
    pub fn extract_dependency_cone(
        &self,
        target: ConstId,
        include_proof_deps: bool,
    ) -> Vec<ConstId> {
        let n = self.digests.len();
        let mut visited = vec![0u64; n.div_ceil(64) + 1];
        let mut queue = Vec::with_capacity(64);
        let mut head = 0usize;

        let mark = |vis: &mut [u64], id: ConstId| -> bool {
            let w = (id.0 >> 6) as usize;
            let b = 1u64 << (id.0 & 63);
            if w >= vis.len() || (vis[w] & b) != 0 {
                return false;
            }
            vis[w] |= b;
            true
        };

        if mark(&mut visited, target) {
            queue.push(target);
        }

        while head < queue.len() {
            let cur = queue[head];
            head += 1;
            let Some(d) = self.get(cur) else {
                continue;
            };

            for &dep in &self.dep_pool[d.type_deps.start as usize..d.type_deps.end as usize] {
                if mark(&mut visited, dep) {
                    queue.push(dep);
                }
            }
            if include_proof_deps {
                for &dep in &self.dep_pool[d.proof_deps.start as usize..d.proof_deps.end as usize] {
                    if mark(&mut visited, dep) {
                        queue.push(dep);
                    }
                }
            }
        }
        queue
    }
}

/// Reusable zero-steady-state-allocation scratch state for pre-apoptosis DAG analysis.
#[derive(Clone, Debug)]
pub struct PreApoptosisAnalyzer {
    seen_expr: GenSet<ExprId>,
    seen_const: GenSet<ConstId>,
    seen_bvar: GenSet<(ExprId, u32)>,
    work_stack: Vec<ExprId>,
    bvar_stack: Vec<(ExprId, u32)>,
}

impl Default for PreApoptosisAnalyzer {
    fn default() -> Self {
        Self::new()
    }
}

impl PreApoptosisAnalyzer {
    pub fn new() -> Self {
        Self {
            seen_expr: GenSet::with_capacity(1024),
            seen_const: GenSet::with_capacity(256),
            seen_bvar: GenSet::with_capacity(512),
            work_stack: Vec::with_capacity(512),
            bvar_stack: Vec::with_capacity(256),
        }
    }

    /// Analyze a kernel-verified declaration **while its proof body is still live in `ScratchArena`**
    /// (immediately before `finish_decl` / apoptosis wipes it), recording its `DeclDigest` into `index`.
    pub fn analyze_and_record<'a>(
        &mut self,
        arena: &Arena,
        wk: &WellKnown,
        index: &'a mut CorpusIndex,
        decl: &ConstantInfo,
    ) -> &'a DeclDigest {
        let h = decl.header();
        let const_id = h.id;
        let cid = const_id.0 as usize;
        if index.digests.len() <= cid {
            index.digests.resize(cid + 1, None);
        }
        if index.axiom_bit.len() <= cid {
            index.axiom_bit.resize(cid + 1, u32::MAX);
        }

        let mut taint = AxiomTaint::default();
        let mut flags: u16 = 0;

        match decl {
            ConstantInfo::Thm(_) => flags |= decl_flags::IS_THEOREM,
            ConstantInfo::Axiom(_) => {
                flags |= decl_flags::IS_AXIOM;
                let bit = if wk.propext == Some(const_id) {
                    AxiomTaint::BIT_PROPEXT
                } else if wk.classical_choice == Some(const_id) {
                    AxiomTaint::BIT_CHOICE
                } else if wk.quot_sound == Some(const_id) {
                    AxiomTaint::BIT_QUOT_SOUND
                } else if wk.sorry_ax == Some(const_id) {
                    AxiomTaint::BIT_SORRY_AX
                } else {
                    flags |= decl_flags::IS_CUSTOM_AXIOM;
                    index.register_custom_axiom(const_id)
                };
                index.axiom_bit[cid] = bit;
                taint.set_bit(bit);
            }
            _ => {}
        }

        // 1. Collect canonical type dependencies (Const + Proj type ids) & propagate taint.
        let type_start = index.dep_pool.len() as u32;
        self.collect_deps_from_roots(arena, &[h.ty], &mut index.dep_pool);
        let type_end = index.dep_pool.len() as u32;
        for &dep in &index.dep_pool[type_start as usize..type_end as usize] {
            if let Some(d) = index.get(dep) {
                taint.or_assign(&d.taint);
            }
        }

        // 2. Heuristic refutation check (`∀ ..., False` or `∀ ..., Not _`).
        if Self::is_refutation_type(arena, h.ty, wk.false_id, wk.not_id) {
            flags |= decl_flags::IS_REFUTATION;
        }

        // 3. Walk proof/value DAG while still alive in `ScratchArena` (or `PermArena` for Def/Rec).
        let proof_start = index.dep_pool.len() as u32;
        let dag_nodes = match decl {
            ConstantInfo::Def(v) => {
                if Self::is_trivial_body(arena, v.value, wk.true_id, wk.empty_id) {
                    flags |= decl_flags::TRIVIAL_DEF_BODY;
                }
                self.collect_deps_from_roots(arena, &[v.value], &mut index.dep_pool)
            }
            ConstantInfo::Thm(v) => {
                if self.has_unused_proof_hypothesis(arena, v.value) {
                    flags |= decl_flags::UNUSED_PROOF_HYP;
                }
                self.collect_deps_from_roots(arena, &[v.value], &mut index.dep_pool)
            }
            ConstantInfo::Opaque(v) => {
                self.collect_deps_from_roots(arena, &[v.value], &mut index.dep_pool)
            }
            ConstantInfo::Rec(v) => {
                let mut roots = Vec::with_capacity(v.rules.len());
                for r in &v.rules {
                    roots.push(r.rhs);
                }
                self.collect_deps_from_roots(arena, &roots, &mut index.dep_pool)
            }
            _ => 0,
        };
        let proof_end = index.dep_pool.len() as u32;
        for &dep in &index.dep_pool[proof_start as usize..proof_end as usize] {
            if let Some(d) = index.get(dep) {
                taint.or_assign(&d.taint);
            }
        }

        if taint.uses_std_axioms() {
            flags |= decl_flags::USES_STD_AXIOM;
        }
        if taint.uses_custom_axiom() {
            flags |= decl_flags::USES_CUSTOM_AXIOM;
        }
        if taint.uses_sorry() {
            flags |= decl_flags::USES_SORRY;
        }

        index.digests[cid] = Some(DeclDigest {
            const_id,
            type_root: h.ty,
            taint,
            type_deps: type_start..type_end,
            proof_deps: proof_start..proof_end,
            dag_nodes,
            flags,
        });
        index.digests[cid].as_ref().unwrap()
    }

    fn collect_deps_from_roots(
        &mut self,
        arena: &Arena,
        roots: &[ExprId],
        dep_pool: &mut Vec<ConstId>,
    ) -> u32 {
        if roots.is_empty() {
            return 0;
        }
        self.seen_expr.clear();
        self.seen_const.clear();
        self.work_stack.clear();
        for &r in roots {
            self.work_stack.push(r);
        }

        let mut nodes_seen = 0u32;
        while let Some(id) = self.work_stack.pop() {
            if !self.seen_expr.insert(id) {
                continue;
            }
            nodes_seen = nodes_seen.saturating_add(1);

            match arena.expr_kind(id) {
                ExprKind::Const { id: cid, .. } => {
                    if self.seen_const.insert(cid) {
                        dep_pool.push(cid);
                    }
                }
                ExprKind::App { fn_expr, arg } => {
                    self.work_stack.push(fn_expr);
                    self.work_stack.push(arg);
                }
                ExprKind::Lam {
                    binder_type, body, ..
                }
                | ExprKind::Pi {
                    binder_type, body, ..
                } => {
                    self.work_stack.push(binder_type);
                    self.work_stack.push(body);
                }
                ExprKind::Let { ty, val, body, .. } => {
                    self.work_stack.push(ty);
                    self.work_stack.push(val);
                    self.work_stack.push(body);
                }
                ExprKind::Proj {
                    type_id,
                    struct_expr,
                    ..
                } => {
                    if self.seen_const.insert(type_id) {
                        dep_pool.push(type_id);
                    }
                    self.work_stack.push(struct_expr);
                }
                _ => {}
            }
        }
        nodes_seen
    }

    /// Heuristic check: walk leading `Lam` binders of a theorem's proof term; for each binder
    /// with `BinderInfo::Default`, check whether `bvar 0` is referenced anywhere inside its body.
    pub fn has_unused_proof_hypothesis(&mut self, arena: &Arena, mut cur: ExprId) -> bool {
        while let ExprKind::Lam {
            body, binder_info, ..
        } = arena.expr_kind(cur)
        {
            if binder_info == BinderInfo::Default && !self.uses_bvar_zero(arena, body) {
                return true;
            }
            cur = body;
        }
        false
    }

    /// Exact occurrence check for `bvar 0` accelerated by `loose_bvars <= depth` pruning.
    fn uses_bvar_zero(&mut self, arena: &Arena, root: ExprId) -> bool {
        if !arena.expr_node(root).has_loose_bvars() {
            return false;
        }
        self.seen_bvar.clear();
        self.bvar_stack.clear();
        self.bvar_stack.push((root, 0));

        while let Some((id, depth)) = self.bvar_stack.pop() {
            let n = arena.expr_node(id);
            if (n.loose_bvars as u32) <= depth {
                continue;
            }
            if !self.seen_bvar.insert((id, depth)) {
                continue;
            }
            match arena.expr_kind(id) {
                ExprKind::BVar(idx) => {
                    if idx == depth {
                        return true;
                    }
                }
                ExprKind::App { fn_expr, arg } => {
                    self.bvar_stack.push((fn_expr, depth));
                    self.bvar_stack.push((arg, depth));
                }
                ExprKind::Lam {
                    binder_type, body, ..
                }
                | ExprKind::Pi {
                    binder_type, body, ..
                } => {
                    self.bvar_stack.push((binder_type, depth));
                    self.bvar_stack.push((body, depth + 1));
                }
                ExprKind::Let { ty, val, body, .. } => {
                    self.bvar_stack.push((ty, depth));
                    self.bvar_stack.push((val, depth));
                    self.bvar_stack.push((body, depth + 1));
                }
                ExprKind::Proj { struct_expr, .. } => {
                    self.bvar_stack.push((struct_expr, depth));
                }
                _ => {}
            }
        }
        false
    }

    fn is_refutation_type(
        arena: &Arena,
        mut ty: ExprId,
        false_id: Option<ConstId>,
        not_id: Option<ConstId>,
    ) -> bool {
        if false_id.is_none() && not_id.is_none() {
            return false;
        }
        while let ExprKind::Pi { body, .. } = arena.expr_kind(ty) {
            ty = body;
        }
        let mut head = ty;
        while let ExprKind::App { fn_expr, .. } = arena.expr_kind(head) {
            head = fn_expr;
        }
        if let ExprKind::Const { id, .. } = arena.expr_kind(head) {
            Some(id) == false_id || Some(id) == not_id
        } else {
            false
        }
    }

    fn is_trivial_body(
        arena: &Arena,
        mut body: ExprId,
        true_id: Option<ConstId>,
        empty_id: Option<ConstId>,
    ) -> bool {
        while let ExprKind::Lam { body: inner, .. } = arena.expr_kind(body) {
            body = inner;
        }
        match arena.expr_kind(body) {
            ExprKind::LitNatSmall(0) => true,
            ExprKind::Const { id, .. } => Some(id) == true_id || Some(id) == empty_id,
            _ => false,
        }
    }
}
