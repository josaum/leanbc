use alloc::vec::Vec;
use lbc_isa::{Arena, ConstId, ConstantInfo, DefinitionSafety, ExprId, ExprKind, GenSet};

/// Compact, zero-trace streaming analysis report updated incrementally as each declaration
/// is compiled and verified in memory.
///
/// Tracks exact transitive `sorryAx` and arbitrary-axiom dependence using unbounded per-`ConstId`
/// bitsets (never truncated at 64 axioms).
#[derive(Clone, Default, Debug)]
pub struct StreamAnalysis {
    pub total_decls: u32,
    pub axioms: u32,
    pub defs: u32,
    pub theorems: u32,
    pub opaques: u32,
    pub quots: u32,
    pub inductives: u32,
    pub ctors: u32,
    pub recursors: u32,
    pub nested_inductives: u32,
    pub unsafe_decls: u32,
    pub partial_decls: u32,
    pub polymorphic_decls: u32,
    pub max_level_params: u16,
    /// Exact bitset indexed by `ConstId`: bit `i` is set iff `ConstId(i)` transitively depends
    /// on `sorryAx` (including `sorryAx` itself).
    sorry_taint: Vec<u64>,
    /// Exact bitset indexed by `ConstId`: bit `i` is set iff `ConstId(i)` transitively depends
    /// on any `AxiomVal` (including axioms themselves).
    axiom_taint: Vec<u64>,
    /// `ConstId` of `sorryAx` if encountered.
    pub sorry_axiom: Option<ConstId>,
    /// Number of non-`sorryAx` declarations transitively depending on `sorryAx`.
    pub sorry_tainted_decls: u32,
    /// Number of declarations referencing at least one axiom transitively.
    pub axiom_dependent_decls: u32,
    /// Reusable DAG visited set for O(1)-clear dependency scans.
    seen_exprs: GenSet<ExprId>,
    /// Reusable traversal stack (zero per-decl allocation).
    stack: Vec<ExprId>,
}

#[inline(always)]
fn bitset_get(bits: &[u64], idx: usize) -> bool {
    bits.get(idx >> 6)
        .is_some_and(|&w| (w & (1u64 << (idx & 63))) != 0)
}

#[inline(always)]
fn bitset_set(bits: &mut Vec<u64>, idx: usize) {
    let w = idx >> 6;
    if bits.len() <= w {
        bits.resize(w + 1, 0);
    }
    bits[w] |= 1u64 << (idx & 63);
}

impl StreamAnalysis {
    pub fn new() -> Self {
        Self {
            seen_exprs: GenSet::with_capacity(256),
            stack: Vec::with_capacity(128),
            ..Default::default()
        }
    }

    pub fn reserve_decls(&mut self, cap: usize) {
        let words = cap.div_ceil(64) + 1;
        self.sorry_taint.reserve(words);
        self.axiom_taint.reserve(words);
    }

    /// Incrementally analyze `decl` right after it is verified in-memory (while any deferred
    /// proof body is still live in `ScratchArena`). Zero `String` formatting on the hot path.
    pub fn observe_decl(
        &mut self,
        arena: &Arena,
        decl: &ConstantInfo,
        sorry_name_id: Option<lbc_isa::NameId>,
    ) {
        let h = decl.header();
        let cid = h.id.0 as usize;

        self.total_decls += 1;
        if !h.level_params.is_empty() {
            self.polymorphic_decls += 1;
            let lp = h.level_params.len() as u16;
            if lp > self.max_level_params {
                self.max_level_params = lp;
            }
        }
        if decl.is_unsafe() {
            self.unsafe_decls += 1;
        }

        let mut uses_any_axiom = false;
        let mut uses_sorry = false;

        self.seen_exprs.clear();
        self.stack.clear();
        self.stack.push(h.ty);

        match decl {
            ConstantInfo::Axiom(_) => {
                self.axioms += 1;
                uses_any_axiom = true;
                if sorry_name_id == Some(h.name) {
                    self.sorry_axiom = Some(h.id);
                    uses_sorry = true;
                }
            }
            ConstantInfo::Def(v) => {
                self.defs += 1;
                if v.safety == DefinitionSafety::Partial {
                    self.partial_decls += 1;
                }
                self.stack.push(v.value);
            }
            ConstantInfo::Thm(v) => {
                self.theorems += 1;
                self.stack.push(v.value);
            }
            ConstantInfo::Opaque(v) => {
                self.opaques += 1;
                self.stack.push(v.value);
            }
            ConstantInfo::Quot(_) => {
                self.quots += 1;
            }
            ConstantInfo::Induct(v) => {
                self.inductives += 1;
                if v.num_nested > 0 {
                    self.nested_inductives += 1;
                }
            }
            ConstantInfo::Ctor(_) => {
                self.ctors += 1;
            }
            ConstantInfo::Rec(v) => {
                self.recursors += 1;
                for r in &v.rules {
                    self.stack.push(r.rhs);
                }
            }
        }

        // Fast iterative DAG sweep propagating exact unbounded axiom & sorryAx bitsets.
        while let Some(e) = self.stack.pop() {
            if !self.seen_exprs.insert(e) {
                continue;
            }
            match arena.expr_kind(e) {
                ExprKind::Const { id, .. } => {
                    let dep = id.0 as usize;
                    if bitset_get(&self.axiom_taint, dep) {
                        uses_any_axiom = true;
                    }
                    if bitset_get(&self.sorry_taint, dep) {
                        uses_sorry = true;
                    }
                }
                ExprKind::App { fn_expr, arg } => {
                    self.stack.push(fn_expr);
                    self.stack.push(arg);
                }
                ExprKind::Lam {
                    binder_type, body, ..
                }
                | ExprKind::Pi {
                    binder_type, body, ..
                } => {
                    self.stack.push(binder_type);
                    self.stack.push(body);
                }
                ExprKind::Let { ty, val, body, .. } => {
                    self.stack.push(ty);
                    self.stack.push(val);
                    self.stack.push(body);
                }
                ExprKind::Proj { struct_expr, .. } => {
                    self.stack.push(struct_expr);
                }
                _ => {}
            }
        }

        if uses_any_axiom {
            bitset_set(&mut self.axiom_taint, cid);
            self.axiom_dependent_decls += 1;
        }
        if uses_sorry {
            bitset_set(&mut self.sorry_taint, cid);
            if self.sorry_axiom != Some(h.id) {
                self.sorry_tainted_decls += 1;
            }
        }
    }

    #[inline]
    pub fn decl_uses_sorry(&self, cid: ConstId) -> bool {
        bitset_get(&self.sorry_taint, cid.0 as usize)
    }

    #[inline]
    pub fn decl_uses_any_axiom(&self, cid: ConstId) -> bool {
        bitset_get(&self.axiom_taint, cid.0 as usize)
    }
}
