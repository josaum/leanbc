//! Bytecode-Native, LeJEPA-Guided, Kernel-Verified CIC Proof Search Engine.
//!
//! Architecture:
//! - Lives 100% outside the `#![no_std]` TCB (`lbc-isa` / `lbc-vm` / `lbc-kernel` / `lbc-ffi`),
//!   adding **0 bytes** to the bare WASM TCB.
//! - Synthesizes de Bruijn CIC proof terms directly inside `ScratchArena` (no `.lean` syntax,
//!   no tactic interpreter, no Lean C++ runtime).
//! - Guides backward-chaining premise selection with our trained Stratum-Centered SIGReg
//!   Post-Order DAG LeJEPA encoder + bilinear InfoNCE head (`z_goal^T W z_premise`).
//! - Certifies every synthesized proof through the unmodified `#![no_std]` `lbc-kernel`
//!   (`TypeChecker::infer_type` + `is_def_eq` with strict causal prefix `&decls[..target_idx]`),
//!   then wipes `ScratchArena` in O(1) via apoptosis.

use crate::jepa_dag::{LbcjDataset, TrainedPremiseModel, train_causal_premise_model};
use lbc_isa::{
    Arena, BinderInfo, ConstId, ConstMetaTable, ConstantInfo, ExprId, ExprKind, LevelId, LevelNode,
    NameId,
};
use lbc_kernel::{KernelScratch, TypeChecker, VerifyOptions, finish_decl};
use lbc_vm::{WellKnown, abstract_fvars, inst_expr_levels, instantiate_one};
use std::collections::{HashMap, HashSet};
use std::time::Instant;

const BASE_LMETA: u16 = 10_000;
const BASE_TMETA: u32 = 0x6000_0000;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum RankerKind {
    NoPremise,
    Recency,
    SymbolIdf,
    LejepaBilinear,
    Hybrid,
}

impl RankerKind {
    pub fn label(self) -> &'static str {
        match self {
            Self::NoPremise => "No-Premise (Local CIC)",
            Self::Recency => "Recency Top-K",
            Self::SymbolIdf => "Symbol-IDF Top-K",
            Self::LejepaBilinear => "LeJEPA-Bilinear Top-K",
            Self::Hybrid => "Hybrid (LeJEPA+IDF)",
        }
    }
}

#[derive(Clone, Debug)]
pub struct ProverConfig {
    pub max_depth: usize,
    pub top_k: usize,
    pub node_budget: usize,
    pub fuel_per_attempt: u64,
    pub max_lparams_for_lemma: usize,
}

impl Default for ProverConfig {
    fn default() -> Self {
        Self {
            max_depth: 3,
            top_k: 24,
            node_budget: 140,
            fuel_per_attempt: 30_000,
            max_lparams_for_lemma: 4,
        }
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
enum ConclHead {
    Const(ConstId),
    AnyMeta,
    Other,
}

#[derive(Clone, Debug)]
struct PremiseMeta {
    type_consts: Vec<u32>,
}

/// Fast causal premise & typeclass-instance index built once over `PermArena` declarations.
pub struct PremiseIndex {
    pub by_head: HashMap<ConstId, Vec<u32>>,
    pub wildcards: Vec<u32>,
    pub instances_by_head: HashMap<ConstId, Vec<u32>>,
    meta_by_cid: Vec<Option<PremiseMeta>>,
    pub idf: Vec<f64>,
    // Resolved standard propositional combinator IDs (optional; works gracefully when absent).
    pub c_eq: Option<ConstId>,
    pub c_eq_refl: Option<ConstId>,
    pub c_eq_symm: Option<ConstId>,
    pub c_eq_trans: Option<ConstId>,
    pub c_eq_mp: Option<ConstId>,
    pub c_eq_mpr: Option<ConstId>,
    pub c_congr_arg: Option<ConstId>,
    pub c_true: Option<ConstId>,
    pub c_true_intro: Option<ConstId>,
    pub c_false: Option<ConstId>,
    pub c_false_elim: Option<ConstId>,
    pub c_and: Option<ConstId>,
    pub c_and_intro: Option<ConstId>,
    pub c_and_left: Option<ConstId>,
    pub c_and_right: Option<ConstId>,
    pub c_or: Option<ConstId>,
    pub c_or_inl: Option<ConstId>,
    pub c_or_inr: Option<ConstId>,
    pub c_iff: Option<ConstId>,
    pub c_iff_intro: Option<ConstId>,
    pub c_iff_mp: Option<ConstId>,
    pub c_iff_mpr: Option<ConstId>,
    pub c_not: Option<ConstId>,
    pub c_ne: Option<ConstId>,
    pub c_exists: Option<ConstId>,
    pub c_exists_intro: Option<ConstId>,
}

impl PremiseIndex {
    pub fn build(arena: &Arena, decls: &[ConstantInfo]) -> Self {
        let n = decls.len();
        let mut by_head: HashMap<ConstId, Vec<u32>> = HashMap::new();
        let mut wildcards: Vec<u32> = Vec::new();
        let mut instances_by_head: HashMap<ConstId, Vec<u32>> = HashMap::new();
        let mut meta_by_cid: Vec<Option<PremiseMeta>> = vec![None; n];
        let mut df: Vec<u32> = vec![0; n];

        let mut name_map: HashMap<String, ConstId> = HashMap::with_capacity(64);
        for d in decls {
            let h = d.header();
            let s = arena.format_name(h.name);
            match s.as_str() {
                "Eq" | "Eq.refl" | "Eq.symm" | "Eq.trans" | "Eq.mp" | "Eq.mpr" | "congrArg"
                | "True" | "True.intro" | "False" | "False.elim" | "And" | "And.intro"
                | "And.left" | "And.right" | "Or" | "Or.inl" | "Or.inr" | "Iff" | "Iff.intro"
                | "Iff.mp" | "Iff.mpr" | "Not" | "Ne" | "Exists" | "Exists.intro" => {
                    name_map.insert(s, h.id);
                }
                _ => {}
            }
        }

        for d in decls {
            if d.is_unsafe() {
                continue;
            }
            let usable = matches!(
                d,
                ConstantInfo::Thm(_)
                    | ConstantInfo::Axiom(_)
                    | ConstantInfo::Ctor(_)
                    | ConstantInfo::Def(_)
            );
            if !usable {
                continue;
            }
            let h = d.header();
            let cid = h.id;
            let (head, pi_depth) = extract_conclusion_head(arena, h.ty);
            if pi_depth > 24 {
                continue;
            }
            let mut tconsts = Vec::new();
            collect_type_consts(arena, h.ty, &mut tconsts);
            for &tc in &tconsts {
                if (tc as usize) < n {
                    df[tc as usize] = df[tc as usize].saturating_add(1);
                }
            }

            let is_thm_or_ctor = matches!(
                d,
                ConstantInfo::Thm(_) | ConstantInfo::Axiom(_) | ConstantInfo::Ctor(_)
            );
            if is_thm_or_ctor {
                match head {
                    ConclHead::Const(hc) => by_head.entry(hc).or_default().push(cid.0),
                    ConclHead::AnyMeta => wildcards.push(cid.0),
                    ConclHead::Other => {}
                }
            }
            // Also index defs/ctors as potential typeclass instances by conclusion head.
            if matches!(d, ConstantInfo::Def(_) | ConstantInfo::Ctor(_) | ConstantInfo::Axiom(_))
                && let ConclHead::Const(hc) = head
            {
                instances_by_head.entry(hc).or_default().push(cid.0);
            }

            meta_by_cid[cid.0 as usize] = Some(PremiseMeta {
                type_consts: tconsts,
            });
        }

        let nf = (n as f64) + 1.0;
        let idf: Vec<f64> = df
            .into_iter()
            .map(|c| (nf / ((c as f64) + 1.0)).ln().max(0.1))
            .collect();

        Self {
            by_head,
            wildcards,
            instances_by_head,
            meta_by_cid,
            idf,
            c_eq: name_map.get("Eq").copied(),
            c_eq_refl: name_map.get("Eq.refl").copied(),
            c_eq_symm: name_map.get("Eq.symm").copied(),
            c_eq_trans: name_map.get("Eq.trans").copied(),
            c_eq_mp: name_map.get("Eq.mp").copied(),
            c_eq_mpr: name_map.get("Eq.mpr").copied(),
            c_congr_arg: name_map.get("congrArg").copied(),
            c_true: name_map.get("True").copied(),
            c_true_intro: name_map.get("True.intro").copied(),
            c_false: name_map.get("False").copied(),
            c_false_elim: name_map.get("False.elim").copied(),
            c_and: name_map.get("And").copied(),
            c_and_intro: name_map.get("And.intro").copied(),
            c_and_left: name_map.get("And.left").copied(),
            c_and_right: name_map.get("And.right").copied(),
            c_or: name_map.get("Or").copied(),
            c_or_inl: name_map.get("Or.inl").copied(),
            c_or_inr: name_map.get("Or.inr").copied(),
            c_iff: name_map.get("Iff").copied(),
            c_iff_intro: name_map.get("Iff.intro").copied(),
            c_iff_mp: name_map.get("Iff.mp").copied(),
            c_iff_mpr: name_map.get("Iff.mpr").copied(),
            c_not: name_map.get("Not").copied(),
            c_ne: name_map.get("Ne").copied(),
            c_exists: name_map.get("Exists").copied(),
            c_exists_intro: name_map.get("Exists.intro").copied(),
        }
    }

    fn rank_candidates(
        &self,
        arena: &Arena,
        goal_ty: ExprId,
        target_head: ConclHead,
        visible_limit: u32,
        ranker: RankerKind,
        model: Option<&TrainedPremiseModel>,
        top_k: usize,
    ) -> Vec<ConstId> {
        if ranker == RankerKind::NoPremise || top_k == 0 {
            return Vec::new();
        }
        // Pool all causally prior head-compatible candidates (exact head + selected wildcards).
        let mut pool: Vec<u32> = Vec::with_capacity(128);
        if let ConclHead::Const(hc) = target_head {
            if let Some(list) = self.by_head.get(&hc) {
                for &cid in list {
                    if cid < visible_limit {
                        pool.push(cid);
                    }
                }
            }
        }
        // Include a small slice of recent wildcard lemmas (excluding trivial identity cycles).
        let mut wc_added = 0usize;
        for &cid in self.wildcards.iter().rev() {
            if cid < visible_limit {
                pool.push(cid);
                wc_added += 1;
                if wc_added >= 8 {
                    break;
                }
            }
        }
        if pool.is_empty() {
            return Vec::new();
        }

        match ranker {
            RankerKind::NoPremise => Vec::new(),
            RankerKind::Recency => {
                pool.sort_unstable_by(|a, b| b.cmp(a));
                pool.truncate(top_k);
                pool.into_iter().map(ConstId).collect()
            }
            RankerKind::SymbolIdf => {
                let mut g_consts = Vec::new();
                collect_type_consts(arena, goal_ty, &mut g_consts);
                let mut scored: Vec<(f64, u32)> = pool
                    .into_iter()
                    .map(|cid| (self.idf_overlap(&g_consts, cid), cid))
                    .collect();
                scored.sort_by(|a, b| b.0.total_cmp(&a.0).then_with(|| b.1.cmp(&a.1)));
                scored.truncate(top_k);
                scored.into_iter().map(|(_, c)| ConstId(c)).collect()
            }
            RankerKind::LejepaBilinear => {
                let Some(m) = model else {
                    return Vec::new();
                };
                let g_proj = m.encode_goal_proj(arena, goal_ty);
                let mut scored: Vec<(f64, u32)> = pool
                    .into_iter()
                    .map(|cid| (m.score_candidate(&g_proj, cid), cid))
                    .collect();
                scored.sort_by(|a, b| b.0.total_cmp(&a.0).then_with(|| b.1.cmp(&a.1)));
                scored.truncate(top_k);
                scored.into_iter().map(|(_, c)| ConstId(c)).collect()
            }
            RankerKind::Hybrid => {
                let mut g_consts = Vec::new();
                collect_type_consts(arena, goal_ty, &mut g_consts);
                let g_proj = model.map(|m| m.encode_goal_proj(arena, goal_ty));
                let mut idf_scores: Vec<f64> = Vec::with_capacity(pool.len());
                let mut jepa_scores: Vec<f64> = Vec::with_capacity(pool.len());
                for &cid in &pool {
                    idf_scores.push(self.idf_overlap(&g_consts, cid));
                    let js = match (model, &g_proj) {
                        (Some(m), Some(gp)) => m.score_candidate(gp, cid),
                        _ => 0.0,
                    };
                    jepa_scores.push(if js.is_finite() { js } else { 0.0 });
                }
                z_normalize_inplace(&mut idf_scores);
                z_normalize_inplace(&mut jepa_scores);
                let inv_lim = 1.0 / (visible_limit.max(1) as f64);
                let mut scored: Vec<(f64, u32)> = pool
                    .into_iter()
                    .enumerate()
                    .map(|(i, cid)| {
                        let rec = (cid as f64) * inv_lim;
                        (0.55 * idf_scores[i] + 0.45 * jepa_scores[i] + 0.05 * rec, cid)
                    })
                    .collect();
                scored.sort_by(|a, b| b.0.total_cmp(&a.0).then_with(|| b.1.cmp(&a.1)));
                scored.truncate(top_k);
                scored.into_iter().map(|(_, c)| ConstId(c)).collect()
            }
        }
    }

    fn idf_overlap(&self, g_consts: &[u32], cid: u32) -> f64 {
        let Some(Some(meta)) = self.meta_by_cid.get(cid as usize) else {
            return 0.0;
        };
        let p_consts = &meta.type_consts;
        let mut i = 0usize;
        let mut j = 0usize;
        let mut inter = 0.0;
        while i < g_consts.len() && j < p_consts.len() {
            if g_consts[i] == p_consts[j] {
                let c = g_consts[i] as usize;
                inter += self.idf.get(c).copied().unwrap_or(1.0);
                i += 1;
                j += 1;
            } else if g_consts[i] < p_consts[j] {
                i += 1;
            } else {
                j += 1;
            }
        }
        let denom = ((p_consts.len() as f64) + 2.0).sqrt();
        inter / denom
    }
}

fn z_normalize_inplace(xs: &mut [f64]) {
    if xs.len() < 2 {
        return;
    }
    let mean = xs.iter().sum::<f64>() / (xs.len() as f64);
    let var = xs.iter().map(|x| (x - mean) * (x - mean)).sum::<f64>() / (xs.len() as f64);
    let std = var.sqrt().max(1e-6);
    for x in xs {
        *x = (*x - mean) / std;
    }
}

fn extract_conclusion_head(arena: &Arena, mut e: ExprId) -> (ConclHead, usize) {
    let mut depth = 0usize;
    while let ExprKind::Pi { body, .. } = arena.expr_kind(e) {
        e = body;
        depth += 1;
        if depth > 64 {
            break;
        }
    }
    while let ExprKind::App { fn_expr, .. } = arena.expr_kind(e) {
        e = fn_expr;
    }
    let head = match arena.expr_kind(e) {
        ExprKind::Const { id, .. } => ConclHead::Const(id),
        ExprKind::BVar(_) | ExprKind::FVar(_) => ConclHead::AnyMeta,
        _ => ConclHead::Other,
    };
    (head, depth)
}

fn collect_type_consts(arena: &Arena, root: ExprId, out: &mut Vec<u32>) {
    let mut stack = vec![root];
    let mut seen: HashSet<u32> = HashSet::with_capacity(32);
    let mut steps = 0usize;
    while let Some(e) = stack.pop() {
        if !seen.insert(e.0) || steps > 256 {
            continue;
        }
        steps += 1;
        match arena.expr_kind(e) {
            ExprKind::Const { id, .. } => out.push(id.0),
            ExprKind::App { fn_expr, arg } => {
                stack.push(arg);
                stack.push(fn_expr);
            }
            ExprKind::Pi {
                binder_type, body, ..
            }
            | ExprKind::Lam {
                binder_type, body, ..
            } => {
                stack.push(body);
                stack.push(binder_type);
            }
            ExprKind::Let {
                ty, val, body, ..
            } => {
                stack.push(body);
                stack.push(val);
                stack.push(ty);
            }
            ExprKind::Proj {
                type_id,
                struct_expr,
                ..
            } => {
                out.push(type_id.0);
                stack.push(struct_expr);
            }
            _ => {}
        }
    }
    out.sort_unstable();
    out.dedup();
}

#[derive(Copy, Clone, Debug)]
struct LocalHyp {
    expr: ExprId,
    ty: ExprId,
}

#[derive(Clone, Debug)]
pub struct ProveOutcome {
    pub solved: bool,
    pub kernel_verified: bool,
    pub nodes_explored: usize,
    pub proof_dag_nodes: usize,
    pub used_premise: Option<ConstId>,
}

/// First-order term + universe-level unifier over sentinel metavariables (`BASE_LMETA`, `BASE_TMETA`).
struct UnifyState {
    lvl_metas: Vec<Option<LevelId>>,
    term_metas: Vec<Option<ExprId>>,
}

impl UnifyState {
    fn new(num_lvls: usize, num_terms: usize) -> Self {
        Self {
            lvl_metas: vec![None; num_lvls],
            term_metas: vec![None; num_terms],
        }
    }

    fn unify_level(&mut self, arena: &Arena, pat: LevelId, tgt: LevelId) -> bool {
        if pat == tgt {
            return true;
        }
        match (arena.levels[pat.0 as usize], arena.levels[tgt.0 as usize]) {
            (LevelNode::Param(k), _) if k >= BASE_LMETA => {
                let idx = (k - BASE_LMETA) as usize;
                if idx >= self.lvl_metas.len() {
                    return false;
                }
                match self.lvl_metas[idx] {
                    Some(prev) => prev == tgt,
                    None => {
                        self.lvl_metas[idx] = Some(tgt);
                        true
                    }
                }
            }
            (LevelNode::Succ(p), LevelNode::Succ(t)) => self.unify_level(arena, p, t),
            (LevelNode::Max(p1, p2), LevelNode::Max(t1, t2))
            | (LevelNode::IMax(p1, p2), LevelNode::IMax(t1, t2)) => {
                self.unify_level(arena, p1, t1) && self.unify_level(arena, p2, t2)
            }
            (LevelNode::Zero, LevelNode::Zero) => true,
            (LevelNode::Param(a), LevelNode::Param(b)) => a == b,
            _ => false,
        }
    }

    fn unify_expr(
        &mut self,
        tc: &mut TypeChecker<'_, '_>,
        pat: ExprId,
        tgt: ExprId,
        depth: usize,
    ) -> bool {
        if depth > 40 {
            return false;
        }
        if pat == tgt {
            return true;
        }
        if let ExprKind::FVar(fid) = tc.arena.expr_kind(pat) {
            if fid >= BASE_TMETA {
                let idx = (fid - BASE_TMETA) as usize;
                if idx >= self.term_metas.len() {
                    return false;
                }
                match self.term_metas[idx] {
                    Some(prev) => {
                        return prev == tgt || tc.is_def_eq(prev, tgt).unwrap_or(false);
                    }
                    None => {
                        self.term_metas[idx] = Some(tgt);
                        return true;
                    }
                }
            }
        }

        if self.unify_expr_struct(tc, pat, tgt, depth) {
            return true;
        }

        // Fallback: 1-step `whnf_core` on target/pattern (handles `Abbrev` like `Not`/`Ne`, beta, proj).
        let wp = tc.whnf_core(pat).unwrap_or(pat);
        let wt = tc.whnf_core(tgt).unwrap_or(tgt);
        if wp != pat || wt != tgt {
            return self.unify_expr_struct(tc, wp, wt, depth + 1);
        }
        // Final ground-term definitional equality check when pattern contains no metas.
        if !expr_has_meta(tc.arena, pat) {
            return tc.is_def_eq(pat, tgt).unwrap_or(false);
        }
        false
    }

    fn unify_expr_struct(
        &mut self,
        tc: &mut TypeChecker<'_, '_>,
        pat: ExprId,
        tgt: ExprId,
        depth: usize,
    ) -> bool {
        if pat == tgt {
            return true;
        }
        if let ExprKind::FVar(fid) = tc.arena.expr_kind(pat) {
            if fid >= BASE_TMETA {
                return self.unify_expr(tc, pat, tgt, depth + 1);
            }
        }
        match (tc.arena.expr_kind(pat), tc.arena.expr_kind(tgt)) {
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
                    return false;
                }
                let lv1 = l1.to_vec();
                let lv2 = l2.to_vec();
                lv1.iter()
                    .zip(lv2.iter())
                    .all(|(&a, &b)| self.unify_level(tc.arena, a, b))
            }
            (ExprKind::Sort(u), ExprKind::Sort(v)) => self.unify_level(tc.arena, u, v),
            (ExprKind::FVar(a), ExprKind::FVar(b)) => a == b,
            (ExprKind::BVar(a), ExprKind::BVar(b)) => a == b,
            (ExprKind::LitNatSmall(a), ExprKind::LitNatSmall(b)) => a == b,
            (ExprKind::LitNatBig(a), ExprKind::LitNatBig(b)) => {
                tc.arena.get_bignat(a) == tc.arena.get_bignat(b)
            }
            (ExprKind::LitStr(a), ExprKind::LitStr(b)) => a == b,
            (
                ExprKind::App {
                    fn_expr: pf,
                    arg: pa,
                },
                ExprKind::App {
                    fn_expr: tf,
                    arg: ta,
                },
            ) => {
                self.unify_expr(tc, pf, tf, depth + 1) && self.unify_expr(tc, pa, ta, depth + 1)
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
            ) => t1 == t2 && i1 == i2 && self.unify_expr(tc, s1, s2, depth + 1),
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
                if !self.unify_expr(tc, d1, d2, depth + 1) {
                    return false;
                }
                let saved = tc.lctx_len();
                let fv = tc.push_local(d2, None);
                let ob1 = instantiate_one(tc.arena, b1, fv);
                let ob2 = instantiate_one(tc.arena, b2, fv);
                let ok = self.unify_expr(tc, ob1, ob2, depth + 1);
                tc.truncate_lctx(saved);
                ok
            }
            (
                ExprKind::Lam {
                    binder_type: d1,
                    body: b1,
                    ..
                },
                ExprKind::Lam {
                    binder_type: d2,
                    body: b2,
                    ..
                },
            ) => {
                let saved = tc.lctx_len();
                let fv = tc.push_local(d2, None);
                let _ = d1;
                let ob1 = instantiate_one(tc.arena, b1, fv);
                let ob2 = instantiate_one(tc.arena, b2, fv);
                let ok = self.unify_expr(tc, ob1, ob2, depth + 1);
                tc.truncate_lctx(saved);
                ok
            }
            _ => false,
        }
    }

    fn subst_level(&self, arena: &mut Arena, lid: LevelId) -> LevelId {
        match arena.levels[lid.0 as usize] {
            LevelNode::Param(k) if k >= BASE_LMETA => {
                let idx = (k - BASE_LMETA) as usize;
                self.lvl_metas
                    .get(idx)
                    .copied()
                    .flatten()
                    .unwrap_or_else(|| arena.lvl_zero())
            }
            LevelNode::Succ(inner) => {
                let s = self.subst_level(arena, inner);
                if s == inner { lid } else { arena.lvl_succ(s) }
            }
            LevelNode::Max(a, b) => {
                let sa = self.subst_level(arena, a);
                let sb = self.subst_level(arena, b);
                if sa == a && sb == b {
                    lid
                } else {
                    arena.lvl_max(sa, sb)
                }
            }
            LevelNode::IMax(a, b) => {
                let sa = self.subst_level(arena, a);
                let sb = self.subst_level(arena, b);
                if sa == a && sb == b {
                    lid
                } else {
                    arena.lvl_imax(sa, sb)
                }
            }
            _ => lid,
        }
    }

    fn subst_expr(&self, arena: &mut Arena, e: ExprId) -> ExprId {
        let mut cache: HashMap<ExprId, ExprId> = HashMap::new();
        self.subst_expr_rec(arena, e, &mut cache)
    }

    fn subst_expr_rec(
        &self,
        arena: &mut Arena,
        e: ExprId,
        cache: &mut HashMap<ExprId, ExprId>,
    ) -> ExprId {
        if let Some(&c) = cache.get(&e) {
            return c;
        }
        let out = match arena.expr_kind(e) {
            ExprKind::FVar(fid) if fid >= BASE_TMETA => {
                let idx = (fid - BASE_TMETA) as usize;
                self.term_metas.get(idx).copied().flatten().unwrap_or(e)
            }
            ExprKind::Sort(u) => {
                let su = self.subst_level(arena, u);
                if su == u { e } else { arena.mk_sort(su) }
            }
            ExprKind::Const { id, levels } => {
                if levels.is_empty() {
                    e
                } else {
                    let lvls = levels.to_vec();
                    let new_lvls: Vec<LevelId> =
                        lvls.iter().map(|&l| self.subst_level(arena, l)).collect();
                    if new_lvls == lvls {
                        e
                    } else {
                        arena.mk_const(id, &new_lvls)
                    }
                }
            }
            ExprKind::App { fn_expr, arg } => {
                let f = self.subst_expr_rec(arena, fn_expr, cache);
                let a = self.subst_expr_rec(arena, arg, cache);
                if f == fn_expr && a == arg {
                    e
                } else {
                    arena.mk_app(f, a)
                }
            }
            ExprKind::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let d = self.subst_expr_rec(arena, binder_type, cache);
                let b = self.subst_expr_rec(arena, body, cache);
                if d == binder_type && b == body {
                    e
                } else {
                    arena.mk_lam(binder_name, d, b, binder_info)
                }
            }
            ExprKind::Pi {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let d = self.subst_expr_rec(arena, binder_type, cache);
                let b = self.subst_expr_rec(arena, body, cache);
                if d == binder_type && b == body {
                    e
                } else {
                    arena.mk_pi(binder_name, d, b, binder_info)
                }
            }
            ExprKind::Let {
                decl_name,
                ty,
                val,
                body,
                nondep,
            } => {
                let nt = self.subst_expr_rec(arena, ty, cache);
                let nv = self.subst_expr_rec(arena, val, cache);
                let nb = self.subst_expr_rec(arena, body, cache);
                if nt == ty && nv == val && nb == body {
                    e
                } else {
                    arena.mk_let(decl_name, nt, nv, nb, nondep)
                }
            }
            ExprKind::Proj {
                type_id,
                field_idx,
                struct_expr,
            } => {
                let ns = self.subst_expr_rec(arena, struct_expr, cache);
                if ns == struct_expr {
                    e
                } else {
                    arena.mk_proj(type_id, field_idx, ns)
                }
            }
            _ => e,
        };
        cache.insert(e, out);
        out
    }
}

fn expr_has_meta(arena: &Arena, root: ExprId) -> bool {
    let mut stack = vec![root];
    let mut seen: HashSet<u32> = HashSet::new();
    while let Some(e) = stack.pop() {
        if !seen.insert(e.0) {
            continue;
        }
        match arena.expr_kind(e) {
            ExprKind::FVar(fid) if fid >= BASE_TMETA => return true,
            ExprKind::Sort(u) => {
                if level_has_meta(arena, u) {
                    return true;
                }
            }
            ExprKind::Const { levels, .. } => {
                if levels.iter().any(|&l| level_has_meta(arena, l)) {
                    return true;
                }
            }
            ExprKind::App { fn_expr, arg } => {
                stack.push(fn_expr);
                stack.push(arg);
            }
            ExprKind::Lam {
                binder_type, body, ..
            }
            | ExprKind::Pi {
                binder_type, body, ..
            } => {
                stack.push(binder_type);
                stack.push(body);
            }
            ExprKind::Let {
                ty, val, body, ..
            } => {
                stack.push(ty);
                stack.push(val);
                stack.push(body);
            }
            ExprKind::Proj { struct_expr, .. } => stack.push(struct_expr),
            _ => {}
        }
    }
    false
}

fn level_has_meta(arena: &Arena, lid: LevelId) -> bool {
    match arena.levels[lid.0 as usize] {
        LevelNode::Param(k) => k >= BASE_LMETA,
        LevelNode::Succ(inner) => level_has_meta(arena, inner),
        LevelNode::Max(a, b) | LevelNode::IMax(a, b) => {
            level_has_meta(arena, a) || level_has_meta(arena, b)
        }
        _ => false,
    }
}

fn unwind_app_vec(arena: &Arena, mut e: ExprId) -> (ExprId, Vec<ExprId>) {
    let mut args = Vec::new();
    while let ExprKind::App { fn_expr, arg } = arena.expr_kind(e) {
        args.push(arg);
        e = fn_expr;
    }
    args.reverse();
    (e, args)
}

fn count_dag_nodes(arena: &Arena, root: ExprId) -> usize {
    let mut stack = vec![root];
    let mut seen: HashSet<u32> = HashSet::new();
    while let Some(e) = stack.pop() {
        if !seen.insert(e.0) {
            continue;
        }
        match arena.expr_kind(e) {
            ExprKind::App { fn_expr, arg } => {
                stack.push(fn_expr);
                stack.push(arg);
            }
            ExprKind::Lam {
                binder_type, body, ..
            }
            | ExprKind::Pi {
                binder_type, body, ..
            } => {
                stack.push(binder_type);
                stack.push(body);
            }
            ExprKind::Let {
                ty, val, body, ..
            } => {
                stack.push(ty);
                stack.push(val);
                stack.push(body);
            }
            ExprKind::Proj { struct_expr, .. } => stack.push(struct_expr),
            _ => {}
        }
    }
    seen.len()
}

struct SearchCtx<'a> {
    index: &'a PremiseIndex,
    model: Option<&'a TrainedPremiseModel>,
    ranker: RankerKind,
    cfg: &'a ProverConfig,
    visible_limit: u32,
    nodes_explored: usize,
    unify_attempts: usize,
    active_goals: HashSet<ExprId>,
    used_premise: Option<ConstId>,
}

/// Attempts to synthesize and kernel-verify a proof of `decls[target_idx]` using ONLY
/// causally prior declarations `0..target_idx` in `ScratchArena`, followed by O(1) apoptosis.
#[allow(clippy::too_many_arguments)]
pub fn prove_and_verify_theorem(
    arena: &mut Arena,
    decls: &[ConstantInfo],
    meta: &ConstMetaTable,
    code: &[u32],
    wk: &WellKnown,
    scratch: &mut KernelScratch,
    index: &PremiseIndex,
    model: Option<&TrainedPremiseModel>,
    target_idx: usize,
    ranker: RankerKind,
    cfg: &ProverConfig,
) -> ProveOutcome {
    let goal_hdr = decls[target_idx].header();
    let goal_ty = goal_hdr.ty;
    let num_lparams = goal_hdr.level_params.len();

    let prev_scratch = arena.enter_scratch();
    scratch.reset_for_decl();

    let opts = VerifyOptions {
        fuel_per_decl: cfg.fuel_per_attempt,
        check_unsafe: true,
    };

    let mut sctx = SearchCtx {
        index,
        model,
        ranker,
        cfg,
        visible_limit: target_idx as u32,
        nodes_explored: 0,
        unify_attempts: 0,
        active_goals: HashSet::with_capacity(16),
        used_premise: None,
    };

    // Strict causal slice `&decls[..target_idx]`: forward/self references are impossible!
    let synthesized = {
        let mut tc = TypeChecker::new(arena, &decls[..target_idx], meta, code, wk, scratch, opts);
        let hyps: Vec<LocalHyp> = Vec::new();
        solve_goal(&mut tc, &mut sctx, goal_ty, goal_ty, &hyps, 0)
    };

    let (solved, kernel_verified, proof_dag_nodes) = if let Some(proof_expr) = synthesized {
        let dag_sz = count_dag_nodes(arena, proof_expr);
        // Independent TCB verification in fresh empty local context over `&decls[..target_idx]`.
        let node = arena.expr_node(proof_expr);
        let closed_ok = !node.has_fvar()
            && !node.has_loose_bvars()
            && check_expr_lparams_bounded(arena, proof_expr, num_lparams);
        let verified = if closed_ok {
            scratch.reset_for_decl();
            let verify_opts = VerifyOptions {
                fuel_per_decl: 2_000_000,
                check_unsafe: true,
            };
            let mut tc = TypeChecker::new(
                arena,
                &decls[..target_idx],
                meta,
                code,
                wk,
                scratch,
                verify_opts,
            );
            match tc.infer_type(proof_expr) {
                Ok(inferred_ty) => tc.is_def_eq(inferred_ty, goal_ty).unwrap_or(false),
                Err(_) => false,
            }
        } else {
            false
        };
        (verified, verified, dag_sz)
    } else {
        (false, false, 0)
    };

    arena.set_scratch_mode(prev_scratch);
    finish_decl(arena, scratch);

    ProveOutcome {
        solved,
        kernel_verified,
        nodes_explored: sctx.nodes_explored,
        proof_dag_nodes,
        used_premise: sctx.used_premise,
    }
}

fn check_expr_lparams_bounded(arena: &Arena, root: ExprId, num_lparams: usize) -> bool {
    let mut stack = vec![root];
    let mut seen: HashSet<u32> = HashSet::new();
    while let Some(e) = stack.pop() {
        if !seen.insert(e.0) {
            continue;
        }
        match arena.expr_kind(e) {
            ExprKind::Sort(u) => {
                if !check_lvl_bounded(arena, u, num_lparams) {
                    return false;
                }
            }
            ExprKind::Const { levels, .. } => {
                if levels.iter().any(|&l| !check_lvl_bounded(arena, l, num_lparams)) {
                    return false;
                }
            }
            ExprKind::App { fn_expr, arg } => {
                stack.push(fn_expr);
                stack.push(arg);
            }
            ExprKind::Lam {
                binder_type, body, ..
            }
            | ExprKind::Pi {
                binder_type, body, ..
            } => {
                stack.push(binder_type);
                stack.push(body);
            }
            ExprKind::Let {
                ty, val, body, ..
            } => {
                stack.push(ty);
                stack.push(val);
                stack.push(body);
            }
            ExprKind::Proj { struct_expr, .. } => stack.push(struct_expr),
            _ => {}
        }
    }
    true
}

fn check_lvl_bounded(arena: &Arena, lid: LevelId, num_lparams: usize) -> bool {
    match arena.levels[lid.0 as usize] {
        LevelNode::Zero => true,
        LevelNode::Param(k) => (k as usize) < num_lparams,
        LevelNode::ParamName(_) => false,
        LevelNode::Succ(u) => check_lvl_bounded(arena, u, num_lparams),
        LevelNode::Max(a, b) | LevelNode::IMax(a, b) => {
            check_lvl_bounded(arena, a, num_lparams) && check_lvl_bounded(arena, b, num_lparams)
        }
    }
}

fn solve_goal(
    tc: &mut TypeChecker<'_, '_>,
    sctx: &mut SearchCtx<'_>,
    goal: ExprId,
    rank_query_expr: ExprId,
    parent_hyps: &[LocalHyp],
    depth: usize,
) -> Option<ExprId> {
    if sctx.nodes_explored >= sctx.cfg.node_budget
        || sctx.unify_attempts >= 400
        || depth > sctx.cfg.max_depth
    {
        return None;
    }
    if !sctx.active_goals.insert(goal) {
        return None;
    }
    sctx.nodes_explored += 1;

    // 1. Peel all `Pi` binders (including `Not P` = `P → False` via 1-step `whnf_core` when needed).
    let saved_lctx = tc.lctx_len();
    let mut binders: Vec<(NameId, ExprId, BinderInfo, u32)> = Vec::new();
    let mut hyps: Vec<LocalHyp> = parent_hyps.to_vec();
    let mut cur = goal;

    loop {
        let step_cur = match tc.arena.expr_kind(cur) {
            ExprKind::Pi { .. } => cur,
            _ => {
                // Unfold `Not P` and `Ne a b` into `Pi` (`_ → False`) so intro peels them cleanly.
                let (h, _) = unwind_app_vec(tc.arena, cur);
                if matches!(tc.arena.expr_kind(h), ExprKind::Const { id, .. } if sctx.index.c_not == Some(id) || sctx.index.c_ne == Some(id))
                {
                    tc.whnf(cur).unwrap_or(cur)
                } else {
                    cur
                }
            }
        };
        if let ExprKind::Pi {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = tc.arena.expr_kind(step_cur)
        {
            let fv = tc.push_local(binder_type, None);
            let fv_id = match tc.arena.expr_kind(fv) {
                ExprKind::FVar(i) => i,
                _ => unreachable!(),
            };
            binders.push((binder_name, binder_type, binder_info, fv_id));
            hyps.push(LocalHyp {
                expr: fv,
                ty: binder_type,
            });
            // Also expose 1-step `And.left` / `And.right` projections from conjunctive hypotheses!
            expand_conjunctive_hyp(tc.arena, sctx.index, fv, binder_type, &mut hyps);
            cur = instantiate_one(tc.arena, body, fv);
        } else {
            break;
        }
    }

    let body_proof = solve_atomic(tc, sctx, cur, rank_query_expr, &hyps, depth);
    tc.truncate_lctx(saved_lctx);
    sctx.active_goals.remove(&goal);

    let mut proof = body_proof?;
    if !binders.is_empty() {
        let fvar_ids: Vec<u32> = binders.iter().map(|b| b.3).collect();
        proof = abstract_fvars(tc.arena, proof, &fvar_ids);
        for i in (0..binders.len()).rev() {
            let (bname, bty, bi, _) = binders[i];
            let dom_abs = abstract_fvars(tc.arena, bty, &fvar_ids[..i]);
            proof = tc.arena.mk_lam(bname, dom_abs, proof, bi);
        }
    }
    Some(proof)
}

fn expand_conjunctive_hyp(
    arena: &mut Arena,
    index: &PremiseIndex,
    hyp_expr: ExprId,
    hyp_ty: ExprId,
    hyps: &mut Vec<LocalHyp>,
) {
    let (head, args) = unwind_app_vec(arena, hyp_ty);
    if let ExprKind::Const { id, .. } = arena.expr_kind(head) {
        if index.c_and == Some(id) && args.len() == 2 {
            if let (Some(c_l), Some(c_r)) = (index.c_and_left, index.c_and_right) {
                let l_fn = arena.mk_const(c_l, &[]);
                let l1 = arena.mk_app(l_fn, args[0]);
                let l2 = arena.mk_app(l1, args[1]);
                let lp = arena.mk_app(l2, hyp_expr);
                hyps.push(LocalHyp {
                    expr: lp,
                    ty: args[0],
                });

                let r_fn = arena.mk_const(c_r, &[]);
                let r1 = arena.mk_app(r_fn, args[0]);
                let r2 = arena.mk_app(r1, args[1]);
                let rp = arena.mk_app(r2, hyp_expr);
                hyps.push(LocalHyp {
                    expr: rp,
                    ty: args[1],
                });
            }
        } else if index.c_iff == Some(id) && args.len() == 2 {
            if let (Some(c_mp), Some(c_mpr)) = (index.c_iff_mp, index.c_iff_mpr) {
                let n0 = NameId(0);
                let mp_ty = arena.mk_pi(n0, args[0], args[1], BinderInfo::Default);
                let mp_fn = arena.mk_const(c_mp, &[]);
                let mp1 = arena.mk_app(mp_fn, args[0]);
                let mp2 = arena.mk_app(mp1, args[1]);
                let mpp = arena.mk_app(mp2, hyp_expr);
                hyps.push(LocalHyp {
                    expr: mpp,
                    ty: mp_ty,
                });

                let mpr_ty = arena.mk_pi(n0, args[1], args[0], BinderInfo::Default);
                let mpr_fn = arena.mk_const(c_mpr, &[]);
                let mpr1 = arena.mk_app(mpr_fn, args[0]);
                let mpr2 = arena.mk_app(mpr1, args[1]);
                let mprp = arena.mk_app(mpr2, hyp_expr);
                hyps.push(LocalHyp {
                    expr: mprp,
                    ty: mpr_ty,
                });
            }
        } else if index.c_eq == Some(id) && args.len() == 3 {
            // If `h : P = Q` where `P, Q : Prop` (`args[0] = Sort 0`), expose `Eq.mp h` and `Eq.mpr h`.
            if matches!(arena.expr_kind(args[0]), ExprKind::Sort(u) if u == arena.lvl_zero()) {
                if let (Some(c_mp), Some(c_mpr)) = (index.c_eq_mp, index.c_eq_mpr) {
                    let n0 = NameId(0);
                    let mp_ty = arena.mk_pi(n0, args[1], args[2], BinderInfo::Default);
                    let mp_fn = arena.mk_const(c_mp, &[]);
                    let mp1 = arena.mk_app(mp_fn, args[1]);
                    let mp2 = arena.mk_app(mp1, args[2]);
                    let mpp = arena.mk_app(mp2, hyp_expr);
                    hyps.push(LocalHyp {
                        expr: mpp,
                        ty: mp_ty,
                    });

                    let mpr_ty = arena.mk_pi(n0, args[2], args[1], BinderInfo::Default);
                    let mpr_fn = arena.mk_const(c_mpr, &[]);
                    let mpr1 = arena.mk_app(mpr_fn, args[1]);
                    let mpr2 = arena.mk_app(mpr1, args[2]);
                    let mprp = arena.mk_app(mpr2, hyp_expr);
                    hyps.push(LocalHyp {
                        expr: mprp,
                        ty: mpr_ty,
                    });
                }
            }
        }
    }
}

fn solve_atomic(
    tc: &mut TypeChecker<'_, '_>,
    sctx: &mut SearchCtx<'_>,
    target: ExprId,
    rank_query_expr: ExprId,
    hyps: &[LocalHyp],
    depth: usize,
) -> Option<ExprId> {
    // 1. Direct local assumption (`is_def_eq(h.ty, target)`).
    for h in hyps.iter().rev() {
        if h.ty == target || tc.is_def_eq(h.ty, target).unwrap_or(false) {
            return Some(h.expr);
        }
    }

    // 2. Explosion from local `h : False`.
    if let (Some(c_false), Some(c_fe)) = (sctx.index.c_false, sctx.index.c_false_elim) {
        for h in hyps.iter().rev() {
            if matches!(tc.arena.expr_kind(h.ty), ExprKind::Const { id, .. } if id == c_false) {
                if let Ok(tgt_sort_ty) = tc.infer_type_only(target)
                    && let Ok(u) = tc.ensure_sort(tgt_sort_ty)
                {
                    let fe = tc.arena.mk_const(c_fe, &[u]);
                    let e1 = tc.arena.mk_app(fe, target);
                    return Some(tc.arena.mk_app(e1, h.expr));
                }
            }
        }
    }

    // 3. Structural zero-cost rules on target head (`Eq.refl`, `Eq.symm`, `True.intro`, `And`, `Iff`, `Or`, `Exists`).
    let target_whnf = {
        let (h0, _) = unwind_app_vec(tc.arena, target);
        match tc.arena.expr_kind(h0) {
            ExprKind::Const { id, .. }
                if sctx.index.c_eq == Some(id)
                    || sctx.index.c_true == Some(id)
                    || sctx.index.c_and == Some(id)
                    || sctx.index.c_or == Some(id)
                    || sctx.index.c_iff == Some(id)
                    || sctx.index.c_exists == Some(id) =>
            {
                target
            }
            _ => tc.whnf_core(target).unwrap_or(target),
        }
    };
    let (head, args) = unwind_app_vec(tc.arena, target_whnf);
    if let ExprKind::Const { id, levels } = tc.arena.expr_kind(head) {
        let lvls = levels.to_vec();
        // `True.intro`
        if sctx.index.c_true == Some(id) && args.is_empty() {
            if let Some(ti) = sctx.index.c_true_intro {
                return Some(tc.arena.mk_const(ti, &[]));
            }
        }
        // `Eq.refl` & local `Eq.symm`
        if sctx.index.c_eq == Some(id) && args.len() == 3 && lvls.len() == 1 {
            let (ty_a, lhs, rhs) = (args[0], args[1], args[2]);
            if lhs == rhs || tc.is_def_eq(lhs, rhs).unwrap_or(false) {
                if let Some(refl_id) = sctx.index.c_eq_refl {
                    let rc = tc.arena.mk_const(refl_id, &lvls);
                    let r1 = tc.arena.mk_app(rc, ty_a);
                    return Some(tc.arena.mk_app(r1, lhs));
                }
            }
            // Local `Eq.symm` on `h : rhs = lhs`
            if let Some(symm_id) = sctx.index.c_eq_symm {
                let eq_c = tc.arena.mk_const(id, &lvls);
                let s1 = tc.arena.mk_app(eq_c, ty_a);
                let s2 = tc.arena.mk_app(s1, rhs);
                let flipped = tc.arena.mk_app(s2, lhs);
                for h in hyps.iter().rev() {
                    if h.ty == flipped || tc.is_def_eq(h.ty, flipped).unwrap_or(false) {
                        let sc = tc.arena.mk_const(symm_id, &lvls);
                        let e1 = tc.arena.mk_app(sc, ty_a);
                        let e2 = tc.arena.mk_app(e1, rhs);
                        let e3 = tc.arena.mk_app(e2, lhs);
                        return Some(tc.arena.mk_app(e3, h.expr));
                    }
                }
            }
            // Local 1-step `Eq.trans` chaining through any local equality hypothesis `h : a = b`.
            if let Some(trans_id) = sctx.index.c_eq_trans
                && depth < sctx.cfg.max_depth
            {
                for h in hyps.iter().rev() {
                    let (hh, hargs) = unwind_app_vec(tc.arena, h.ty);
                    if !matches!(tc.arena.expr_kind(hh), ExprKind::Const { id: hid, .. } if hid == id)
                        || hargs.len() != 3
                    {
                        continue;
                    }
                    let (ha, hb) = (hargs[1], hargs[2]);
                    // Case A: `h : lhs = mid` -> solve `mid = rhs`
                    if ha == lhs && hb != lhs && hb != rhs {
                        let eq_c = tc.arena.mk_const(id, &lvls);
                        let g1 = tc.arena.mk_app(eq_c, ty_a);
                        let g2 = tc.arena.mk_app(g1, hb);
                        let sub = tc.arena.mk_app(g2, rhs);
                        if let Some(p2) = solve_goal(tc, sctx, sub, sub, hyps, depth + 1) {
                            let tc_c = tc.arena.mk_const(trans_id, &lvls);
                            let e1 = tc.arena.mk_app(tc_c, ty_a);
                            let e2 = tc.arena.mk_app(e1, lhs);
                            let e3 = tc.arena.mk_app(e2, hb);
                            let e4 = tc.arena.mk_app(e3, rhs);
                            let e5 = tc.arena.mk_app(e4, h.expr);
                            return Some(tc.arena.mk_app(e5, p2));
                        }
                    }
                    // Case B: `h : mid = lhs` -> `Eq.trans (Eq.symm h) p2`
                    if hb == lhs && ha != lhs && ha != rhs
                        && let Some(symm_id) = sctx.index.c_eq_symm
                    {
                        let eq_c = tc.arena.mk_const(id, &lvls);
                        let g1 = tc.arena.mk_app(eq_c, ty_a);
                        let g2 = tc.arena.mk_app(g1, ha);
                        let sub = tc.arena.mk_app(g2, rhs);
                        if let Some(p2) = solve_goal(tc, sctx, sub, sub, hyps, depth + 1) {
                            let sc = tc.arena.mk_const(symm_id, &lvls);
                            let s1 = tc.arena.mk_app(sc, ty_a);
                            let s2 = tc.arena.mk_app(s1, ha);
                            let s3 = tc.arena.mk_app(s2, lhs);
                            let h_symm = tc.arena.mk_app(s3, h.expr);
                            let tc_c = tc.arena.mk_const(trans_id, &lvls);
                            let e1 = tc.arena.mk_app(tc_c, ty_a);
                            let e2 = tc.arena.mk_app(e1, lhs);
                            let e3 = tc.arena.mk_app(e2, ha);
                            let e4 = tc.arena.mk_app(e3, rhs);
                            let e5 = tc.arena.mk_app(e4, h_symm);
                            return Some(tc.arena.mk_app(e5, p2));
                        }
                    }
                }
            }
            // Structural congruence `congrArg.{u, v} α β a₁ a₂ f h_eq : f a₁ = f a₂`.
            if let Some(cg_id) = sctx.index.c_congr_arg
                && depth < sctx.cfg.max_depth
                && let (
                    ExprKind::App {
                        fn_expr: lf,
                        arg: la,
                    },
                    ExprKind::App {
                        fn_expr: rf,
                        arg: ra,
                    },
                ) = (tc.arena.expr_kind(lhs), tc.arena.expr_kind(rhs))
                && lf == rf
                && la != ra
            {
                if let Ok(dom_ty) = tc.infer_type_only(la)
                    && let Ok(dom_sort_ty) = tc.infer_type_only(dom_ty)
                    && let Ok(u) = tc.ensure_sort(dom_sort_ty)
                {
                    let eq_u = tc.arena.mk_const(id, &[u]);
                    let g1 = tc.arena.mk_app(eq_u, dom_ty);
                    let g2 = tc.arena.mk_app(g1, la);
                    let sub = tc.arena.mk_app(g2, ra);
                    if let Some(h_arg) = solve_goal(tc, sctx, sub, sub, hyps, depth + 1) {
                        let v = lvls[0];
                        let cg = tc.arena.mk_const(cg_id, &[u, v]);
                        let e1 = tc.arena.mk_app(cg, dom_ty);
                        let e2 = tc.arena.mk_app(e1, ty_a);
                        let e3 = tc.arena.mk_app(e2, la);
                        let e4 = tc.arena.mk_app(e3, ra);
                        let e5 = tc.arena.mk_app(e4, lf);
                        return Some(tc.arena.mk_app(e5, h_arg));
                    }
                }
            }
        }
        // `And.intro`
        if sctx.index.c_and == Some(id) && args.len() == 2 && depth < sctx.cfg.max_depth {
            if let Some(ai) = sctx.index.c_and_intro {
                if let Some(p1) = solve_goal(tc, sctx, args[0], args[0], hyps, depth + 1)
                    && let Some(p2) = solve_goal(tc, sctx, args[1], args[1], hyps, depth + 1)
                {
                    let c = tc.arena.mk_const(ai, &[]);
                    let e1 = tc.arena.mk_app(c, args[0]);
                    let e2 = tc.arena.mk_app(e1, args[1]);
                    let e3 = tc.arena.mk_app(e2, p1);
                    return Some(tc.arena.mk_app(e3, p2));
                }
            }
        }
        // `Iff.intro`
        if sctx.index.c_iff == Some(id) && args.len() == 2 && depth < sctx.cfg.max_depth {
            if let Some(ii) = sctx.index.c_iff_intro {
                let n0 = NameId(0);
                let g1 = tc.arena.mk_pi(n0, args[0], args[1], BinderInfo::Default);
                let g2 = tc.arena.mk_pi(n0, args[1], args[0], BinderInfo::Default);
                if let Some(p1) = solve_goal(tc, sctx, g1, g1, hyps, depth + 1)
                    && let Some(p2) = solve_goal(tc, sctx, g2, g2, hyps, depth + 1)
                {
                    let c = tc.arena.mk_const(ii, &[]);
                    let e1 = tc.arena.mk_app(c, args[0]);
                    let e2 = tc.arena.mk_app(e1, args[1]);
                    let e3 = tc.arena.mk_app(e2, p1);
                    return Some(tc.arena.mk_app(e3, p2));
                }
            }
        }
        // `Or.inl` / `Or.inr`
        if sctx.index.c_or == Some(id) && args.len() == 2 && depth < sctx.cfg.max_depth {
            if let Some(inl) = sctx.index.c_or_inl {
                if let Some(p1) = solve_goal(tc, sctx, args[0], args[0], hyps, depth + 1) {
                    let c = tc.arena.mk_const(inl, &[]);
                    let e1 = tc.arena.mk_app(c, args[0]);
                    let e2 = tc.arena.mk_app(e1, args[1]);
                    return Some(tc.arena.mk_app(e2, p1));
                }
            }
            if let Some(inr) = sctx.index.c_or_inr {
                if let Some(p2) = solve_goal(tc, sctx, args[1], args[1], hyps, depth + 1) {
                    let c = tc.arena.mk_const(inr, &[]);
                    let e1 = tc.arena.mk_app(c, args[0]);
                    let e2 = tc.arena.mk_app(e1, args[1]);
                    return Some(tc.arena.mk_app(e2, p2));
                }
            }
        }
        // `Exists.intro` using matching local witness `fv : α`
        if sctx.index.c_exists == Some(id)
            && args.len() == 2
            && lvls.len() == 1
            && depth < sctx.cfg.max_depth
        {
            if let Some(ei) = sctx.index.c_exists_intro {
                let (alpha, pred) = (args[0], args[1]);
                for h in hyps.iter().rev() {
                    if h.ty == alpha || tc.is_def_eq(h.ty, alpha).unwrap_or(false) {
                        let sub = tc.arena.mk_app(pred, h.expr);
                        if let Some(pw) = solve_goal(tc, sctx, sub, sub, hyps, depth + 1) {
                            let c = tc.arena.mk_const(ei, &lvls);
                            let e1 = tc.arena.mk_app(c, alpha);
                            let e2 = tc.arena.mk_app(e1, pred);
                            let e3 = tc.arena.mk_app(e2, h.expr);
                            return Some(tc.arena.mk_app(e3, pw));
                        }
                    }
                }
            }
        }
    }

    if depth >= sctx.cfg.max_depth {
        return None;
    }

    // 4. Local Modus Ponens / backward chaining with local functional hypotheses `h : ∀ ..., R`.
    for h in hyps.iter().rev() {
        if matches!(tc.arena.expr_kind(h.ty), ExprKind::Pi { .. }) {
            if let Some(p) = try_apply_callable(tc, sctx, h.expr, h.ty, 0, target, hyps, depth) {
                return Some(p);
            }
        }
    }

    // 5. Premise-Guided Backward Chaining over LeJEPA / IDF / Recency / Hybrid Top-K lemmas!
    let target_head = match tc.arena.expr_kind(head) {
        ExprKind::Const { id, .. } => ConclHead::Const(id),
        _ => ConclHead::Other,
    };
    let top_k = if depth == 0 {
        sctx.cfg.top_k
    } else {
        (sctx.cfg.top_k / 3).max(4)
    };
    let query_for_rank = if depth == 0 { rank_query_expr } else { target };
    let candidates = sctx.index.rank_candidates(
        tc.arena,
        query_for_rank,
        target_head,
        sctx.visible_limit,
        sctx.ranker,
        sctx.model,
        top_k,
    );

    // Precompute flipped `Eq` target (`Eq.{u} α rhs lhs`) so lemmas oriented backwards still match!
    let flipped_eq = if let (Some(eq_id), Some(symm_id)) = (sctx.index.c_eq, sctx.index.c_eq_symm)
    {
        if let ExprKind::Const { id, levels } = tc.arena.expr_kind(head)
            && id == eq_id
            && args.len() == 3
            && levels.len() == 1
        {
            let lvls = levels.to_vec();
            let (ty_a, lhs, rhs) = (args[0], args[1], args[2]);
            let eq_c = tc.arena.mk_const(eq_id, &lvls);
            let f1 = tc.arena.mk_app(eq_c, ty_a);
            let f2 = tc.arena.mk_app(f1, rhs);
            let flipped = tc.arena.mk_app(f2, lhs);
            Some((symm_id, lvls, ty_a, rhs, lhs, flipped))
        } else {
            None
        }
    } else {
        None
    };

    for cid in candidates {
        if sctx.nodes_explored >= sctx.cfg.node_budget || sctx.unify_attempts >= 400 {
            break;
        }
        let Some(decl) = tc.get_decl(cid) else {
            continue;
        };
        let hdr = decl.header();
        let n_lvls = hdr.level_params.len();
        if n_lvls > sctx.cfg.max_lparams_for_lemma {
            continue;
        }
        let lemma_lvls: Vec<LevelId> = (0..n_lvls)
            .map(|k| tc.arena.lvl_param(BASE_LMETA + k as u16))
            .collect();
        let head_const = tc.arena.mk_const(cid, &lemma_lvls);
        let lemma_ty = if n_lvls == 0 {
            hdr.ty
        } else {
            inst_expr_levels(tc.arena, hdr.ty, &lemma_lvls)
        };
        if let Some(proof) =
            try_apply_callable(tc, sctx, head_const, lemma_ty, n_lvls, target, hyps, depth)
        {
            sctx.used_premise = Some(cid);
            return Some(proof);
        }
        if let Some((symm_id, ref lvls, ty_a, rhs, lhs, flipped)) = flipped_eq {
            if let Some(rev_proof) =
                try_apply_callable(tc, sctx, head_const, lemma_ty, n_lvls, flipped, hyps, depth)
            {
                let sc = tc.arena.mk_const(symm_id, lvls);
                let e1 = tc.arena.mk_app(sc, ty_a);
                let e2 = tc.arena.mk_app(e1, rhs);
                let e3 = tc.arena.mk_app(e2, lhs);
                sctx.used_premise = Some(cid);
                return Some(tc.arena.mk_app(e3, rev_proof));
            }
        }
    }

    None
}

#[allow(clippy::too_many_arguments)]
fn try_apply_callable(
    tc: &mut TypeChecker<'_, '_>,
    sctx: &mut SearchCtx<'_>,
    head_expr: ExprId,
    callable_ty: ExprId,
    n_lvls: usize,
    target: ExprId,
    hyps: &[LocalHyp],
    depth: usize,
) -> Option<ExprId> {
    sctx.unify_attempts += 1;
    if sctx.unify_attempts > 400 {
        return None;
    }
    // Peel Pi telescope into sentinel term metavariables `BASE_TMETA + j`.
    let mut binder_tys: Vec<ExprId> = Vec::new();
    let mut binder_infos: Vec<BinderInfo> = Vec::new();
    let mut cur = callable_ty;
    while let ExprKind::Pi {
        binder_type,
        body,
        binder_info,
        ..
    } = tc.arena.expr_kind(cur)
    {
        let idx = binder_tys.len();
        if idx >= 18 {
            return None;
        }
        binder_tys.push(binder_type);
        binder_infos.push(binder_info);
        let meta = tc.arena.mk_fvar(BASE_TMETA + idx as u32);
        cur = instantiate_one(tc.arena, body, meta);
    }

    let n_args = binder_tys.len();
    let mut unify = UnifyState::new(n_lvls, n_args);

    // Unify conclusion `cur` against `target`.
    if !unify.unify_expr(tc, cur, target, 0) {
        return None;
    }

    // Type-guided implicit inference pass: unify expected binder type `P_j` against `infer_type_only(arg_j)`
    // for every already-bound argument to solve implicit `{α : Type u}` parameters automatically!
    for _pass in 0..2 {
        let mut progress = false;
        for j in (0..n_args).rev() {
            if let Some(bound_val) = unify.term_metas[j] {
                if expr_has_meta(tc.arena, binder_tys[j]) {
                    let expected_ty = unify.subst_expr(tc.arena, binder_tys[j]);
                    if expr_has_meta(tc.arena, expected_ty) {
                        if let Ok(actual_ty) = tc.infer_type_only(bound_val) {
                            let before_bound: usize =
                                unify.term_metas.iter().filter(|x| x.is_some()).count();
                            let _ = unify.unify_expr(tc, expected_ty, actual_ty, 0);
                            let after_bound: usize =
                                unify.term_metas.iter().filter(|x| x.is_some()).count();
                            if after_bound > before_bound {
                                progress = true;
                            }
                        }
                    }
                }
            }
        }
        if !progress {
            break;
        }
    }

    // Resolve all remaining unbound arguments (subgoals & typeclass instances) left-to-right.
    let mut solved_args: Vec<ExprId> = vec![ExprId(0); n_args];
    for j in 0..n_args {
        if let Some(v) = unify.term_metas[j] {
            solved_args[j] = unify.subst_expr(tc.arena, v);
            continue;
        }
        let sub_ty = unify.subst_expr(tc.arena, binder_tys[j]);
        if expr_has_meta(tc.arena, sub_ty) {
            return None;
        }
        let arg_sol = if binder_infos[j] == BinderInfo::InstImplicit {
            solve_instance(tc, sctx, sub_ty, hyps)
        } else {
            solve_goal(tc, sctx, sub_ty, sub_ty, hyps, depth + 1)
        }?;
        unify.term_metas[j] = Some(arg_sol);
        solved_args[j] = arg_sol;
    }

    // Build final application term with substituted universe levels.
    let mut out = unify.subst_expr(tc.arena, head_expr);
    for a in solved_args {
        let sa = unify.subst_expr(tc.arena, a);
        out = tc.arena.mk_app(out, sa);
    }
    Some(out)
}

fn solve_instance(
    tc: &mut TypeChecker<'_, '_>,
    sctx: &mut SearchCtx<'_>,
    inst_ty: ExprId,
    hyps: &[LocalHyp],
) -> Option<ExprId> {
    for h in hyps.iter().rev() {
        if h.ty == inst_ty || tc.is_def_eq(h.ty, inst_ty).unwrap_or(false) {
            return Some(h.expr);
        }
    }
    let (head, _) = unwind_app_vec(tc.arena, inst_ty);
    let ExprKind::Const { id: cls_id, .. } = tc.arena.expr_kind(head) else {
        return None;
    };
    let cands = sctx.index.instances_by_head.get(&cls_id)?;
    let mut tried = 0usize;
    for &cid in cands.iter().rev() {
        if cid >= sctx.visible_limit {
            continue;
        }
        tried += 1;
        if tried > 12 {
            break;
        }
        let Some(decl) = tc.get_decl(ConstId(cid)) else {
            continue;
        };
        let hdr = decl.header();
        let n_lvls = hdr.level_params.len();
        if n_lvls > 3 {
            continue;
        }
        let lvls: Vec<LevelId> = (0..n_lvls)
            .map(|k| tc.arena.lvl_param(BASE_LMETA + k as u16))
            .collect();
        let head_c = tc.arena.mk_const(ConstId(cid), &lvls);
        let ty = if n_lvls == 0 {
            hdr.ty
        } else {
            inst_expr_levels(tc.arena, hdr.ty, &lvls)
        };
        if let Some(inst_e) = try_apply_callable(
            tc,
            sctx,
            head_c,
            ty,
            n_lvls,
            inst_ty,
            hyps,
            sctx.cfg.max_depth,
        ) {
            return Some(inst_e);
        }
    }
    None
}

#[derive(Clone, Debug)]
pub struct ProverRankerReport {
    pub ranker: RankerKind,
    pub total_theorems: usize,
    pub solved: usize,
    pub kernel_verified: usize,
    pub solved_with_premise: usize,
    pub avg_nodes: f64,
    pub total_ms: f64,
    pub sample_solved: Vec<(String, usize, Option<String>)>,
}

#[derive(Clone, Debug)]
pub struct ProverAblationReport {
    pub total_decls: usize,
    pub train_decls: usize,
    pub eval_theorems: usize,
    pub train_ms: f64,
    pub runs: Vec<ProverRankerReport>,
}

/// Runs a strictly causal 5-way bytecode proof-search ablation on real Lean 4 `.olean` theorems:
/// trains `DagEncoder` + bilinear head on the causal prefix `0..split`, then evaluates
/// `NoPremise`, `Recency`, `SymbolIdf`, `LejepaBilinear`, and `Hybrid` on held-out theorems
/// `split..N`, verifying every synthesized proof independently through `lbc-kernel`.
#[allow(clippy::too_many_arguments)]
pub fn run_bytecode_prover_ablation(
    arena: &mut Arena,
    decls: &[ConstantInfo],
    meta: &ConstMetaTable,
    code: &[u32],
    wk: &WellKnown,
    scratch: &mut KernelScratch,
    dataset: &LbcjDataset,
    max_eval_theorems: usize,
    epochs: usize,
    cfg: &ProverConfig,
) -> ProverAblationReport {
    let n = decls.len();
    // Temporal split: first 75% declarations for training (subsampled to <= 2,500 for fast CPU
    // training), last 25% theorems strictly held out.
    let split = (dataset.decls.len() * 3) / 4;
    let mut train_ids: Vec<usize> = (0..split)
        .filter(|&i| dataset.decls[i].proof_node_len > 0 && dataset.decls[i].type_node_len > 0)
        .collect();
    if train_ids.len() > 2_500 {
        let stride = (train_ids.len() as f64) / 2_500.0;
        let mut sub = Vec::with_capacity(2_500);
        for i in 0..2_500 {
            let pos = ((i as f64) * stride) as usize;
            sub.push(train_ids[pos.min(train_ids.len() - 1)]);
        }
        train_ids = sub;
    }

    let t_train = Instant::now();
    let model = train_causal_premise_model(dataset, &train_ids, 28, 24, epochs, 0x7E1E_BA5E);
    let train_ms = t_train.elapsed().as_secs_f64() * 1000.0;
    eprintln!(
        "[PROVER] LeJEPA+Bilinear trained on {} decls in {:.1} ms",
        train_ids.len(),
        train_ms
    );

    let index = PremiseIndex::build(arena, decls);
    eprintln!(
        "[PROVER] PremiseIndex built: {} head buckets, {} wildcards, {} instance buckets",
        index.by_head.len(),
        index.wildcards.len(),
        index.instances_by_head.len()
    );

    // Select up to `max_eval_theorems` held-out safe non-private theorems from the final 25% of `decls`.
    let decl_split = (n * 3) / 4;
    let mut eval_targets: Vec<usize> = Vec::new();
    for idx in decl_split..n {
        if let ConstantInfo::Thm(v) = &decls[idx] {
            let name = arena.format_name(v.header.name);
            if name.starts_with("_private.") || name.contains("._proof_") || name.contains("._simp_") {
                continue;
            }
            eval_targets.push(idx);
        }
    }
    // Evenly subsample across the held-out tail if larger than `max_eval_theorems`.
    if eval_targets.len() > max_eval_theorems && max_eval_theorems > 0 {
        let stride = (eval_targets.len() as f64) / (max_eval_theorems as f64);
        let mut sub = Vec::with_capacity(max_eval_theorems);
        for i in 0..max_eval_theorems {
            let pos = ((i as f64) * stride) as usize;
            sub.push(eval_targets[pos.min(eval_targets.len() - 1)]);
        }
        eval_targets = sub;
    }

    let rankers = [
        RankerKind::NoPremise,
        RankerKind::Recency,
        RankerKind::SymbolIdf,
        RankerKind::LejepaBilinear,
        RankerKind::Hybrid,
    ];
    let mut runs = Vec::with_capacity(rankers.len());

    for ranker in rankers {
        let t_run = Instant::now();
        let mut solved = 0usize;
        let mut verified = 0usize;
        let mut with_prem = 0usize;
        let mut nodes_sum = 0usize;
        let mut samples = Vec::new();

        for &tidx in &eval_targets {
            let out = prove_and_verify_theorem(
                arena,
                decls,
                meta,
                code,
                wk,
                scratch,
                &index,
                Some(&model),
                tidx,
                ranker,
                cfg,
            );
            nodes_sum += out.nodes_explored;
            if out.solved {
                solved += 1;
                if out.kernel_verified {
                    verified += 1;
                }
                if out.used_premise.is_some() {
                    with_prem += 1;
                }
                if samples.len() < 8 {
                    let tname = arena.format_name(decls[tidx].header().name);
                    let pname = out
                        .used_premise
                        .map(|cid| arena.format_name(decls[cid.0 as usize].header().name));
                    samples.push((tname, out.proof_dag_nodes, pname));
                }
            }
        }
        let total_ms = t_run.elapsed().as_secs_f64() * 1000.0;
        eprintln!(
            "[PROVER] {:<24}: {}/{} solved ({} verified) in {:.1} ms",
            ranker.label(),
            solved,
            eval_targets.len(),
            verified,
            total_ms
        );
        let nt = eval_targets.len().max(1) as f64;
        runs.push(ProverRankerReport {
            ranker,
            total_theorems: eval_targets.len(),
            solved,
            kernel_verified: verified,
            solved_with_premise: with_prem,
            avg_nodes: (nodes_sum as f64) / nt,
            total_ms,
            sample_solved: samples,
        });
    }

    ProverAblationReport {
        total_decls: n,
        train_decls: train_ids.len(),
        eval_theorems: eval_targets.len(),
        train_ms,
        runs,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lbc_isa::{AxiomVal, Bundle, ConstantHeader, TheoremVal};
    use lbc_kernel::verify_bundle;

    #[test]
    fn bytecode_prover_synthesizes_and_kernel_verifies_multi_step_and_premise_proofs() {
        let mut b = Bundle::new();
        let zero = b.arena.lvl_zero();
        let prop = b.arena.mk_sort(zero);
        let p_n = b.arena.mk_name_path("P");
        let q_n = b.arena.mk_name_path("Q");
        let r_n = b.arena.mk_name_path("R");
        let h_n = b.arena.mk_name_path("h");
        let b0 = b.arena.mk_bvar(0);
        let b1 = b.arena.mk_bvar(1);
        let b2 = b.arena.mk_bvar(2);

        // Axiom A, B, C : Prop; ax_ab : A → B; ax_bc : B → C
        let a_id = ConstId(0);
        let b_id = ConstId(1);
        let c_id = ConstId(2);
        let ab_id = ConstId(3);
        let bc_id = ConstId(4);
        let target_id = ConstId(5);
        let target2_id = ConstId(6);

        let a_c = b.arena.mk_const(a_id, &[]);
        let b_c = b.arena.mk_const(b_id, &[]);
        let c_c = b.arena.mk_const(c_id, &[]);
        let ab_ty = b.arena.mk_pi(h_n, a_c, b_c, BinderInfo::Default);
        let bc_ty = b.arena.mk_pi(h_n, b_c, c_c, BinderInfo::Default);
        let ac_ty = b.arena.mk_pi(h_n, a_c, c_c, BinderInfo::Default);

        // Polymorphic syllogism goal: `∀ (P Q R : Prop), (P → Q) → (Q → R) → P → R`
        // under [P(5), Q(4), R(3), hpq(2), hqr(1), hp(0)] -> R = b3
        let b3 = b.arena.mk_bvar(3);
        let g_p = b.arena.mk_pi(h_n, b2, b3, BinderInfo::Default); // under [P(4), Q(3), R(2), hpq(1), hqr(0)]: P=b4, R=b2 -> wait check indices!
        let _ = (g_p, b1, b0, p_n, q_n, r_n);
        // Build cleanly:
        // depth 0: P : Prop
        // depth 1: Q : Prop
        // depth 2: R : Prop
        // depth 3: hpq : P(2) -> Q(1) => under binder: P(3), Q(2), R(1)
        let pq_ty = b.arena.mk_pi(h_n, b2, b2, BinderInfo::Default); // under [P(2), Q(1), R(0)]: dom=P(2), body under 1 binder=Q(2)
        // depth 4: hqr : Q(2) -> R(1) => under [P(3), Q(2), R(1), hpq(0)]: dom=Q(2), body under 1 binder=R(2)
        let qr_ty = b.arena.mk_pi(h_n, b2, b2, BinderInfo::Default);
        // depth 5: hp : P(4) => body R(3): under [P(4), Q(3), R(2), hpq(1), hqr(0)]: dom=P(4), body under 1 binder=R(3)
        let b4 = b.arena.mk_bvar(4);
        let p_to_r = b.arena.mk_pi(h_n, b4, b3, BinderInfo::Default);
        let s3 = b.arena.mk_pi(h_n, qr_ty, p_to_r, BinderInfo::Default);
        let s2 = b.arena.mk_pi(h_n, pq_ty, s3, BinderInfo::Default);
        let s1 = b.arena.mk_pi(r_n, prop, s2, BinderInfo::Default);
        let s0 = b.arena.mk_pi(q_n, prop, s1, BinderInfo::Default);
        let syll_ty = b.arena.mk_pi(p_n, prop, s0, BinderInfo::Default);

        for (id, name, ty) in [
            (a_id, "A", prop),
            (b_id, "B", prop),
            (c_id, "C", prop),
            (ab_id, "ax_ab", ab_ty),
            (bc_id, "ax_bc", bc_ty),
        ] {
            b.decls.push(ConstantInfo::Axiom(AxiomVal {
                header: ConstantHeader {
                    id,
                    name: b.arena.mk_name_path(name),
                    level_params: vec![],
                    ty,
                },
                is_unsafe: false,
            }));
        }
        // Dummy target theorem slots (their stored `value` is ignored — prover synthesizes from scratch!).
        b.decls.push(ConstantInfo::Thm(TheoremVal {
            header: ConstantHeader {
                id: target_id,
                name: b.arena.mk_name_path("thm_ac"),
                level_params: vec![],
                ty: ac_ty,
            },
            value: prop,
        }));
        b.decls.push(ConstantInfo::Thm(TheoremVal {
            header: ConstantHeader {
                id: target2_id,
                name: b.arena.mk_name_path("thm_syllogism"),
                level_params: vec![],
                ty: syll_ty,
            },
            value: prop,
        }));

        // Verify the axioms prefix only.
        let mut prefix_b = Bundle::new();
        prefix_b.arena = b.arena.clone();
        prefix_b.decls = b.decls[..5].to_vec();
        verify_bundle(&mut prefix_b, VerifyOptions::default()).expect("axioms must verify");

        let (wk, meta) = WellKnown::resolve_with_meta(&b.arena, &b.decls);
        let mut scratch = KernelScratch::new();
        let index = PremiseIndex::build(&b.arena, &b.decls);
        let cfg = ProverConfig::default();

        // 1. `thm_ac : A → C` requires 2-step premise chaining (`ax_bc (ax_ab h)`)!
        //    NoPremise MUST fail; Recency/SymbolIdf MUST synthesize & kernel-verify it!
        let out_no = prove_and_verify_theorem(
            &mut b.arena,
            &b.decls,
            &meta,
            &b.code,
            &wk,
            &mut scratch,
            &index,
            None,
            5,
            RankerKind::NoPremise,
            &cfg,
        );
        assert!(!out_no.solved, "A -> C should not be solvable without premises");

        let out_rec = prove_and_verify_theorem(
            &mut b.arena,
            &b.decls,
            &meta,
            &b.code,
            &wk,
            &mut scratch,
            &index,
            None,
            5,
            RankerKind::Recency,
            &cfg,
        );
        assert!(
            out_rec.solved && out_rec.kernel_verified,
            "Recency backward chaining must synthesize & kernel-verify A -> C"
        );
        assert_eq!(out_rec.used_premise, Some(bc_id));
        assert_eq!(b.arena.scratch_exprs.len(), 0, "apoptosis must wipe scratch");

        // 2. `thm_syllogism : ∀ P Q R, (P → Q) → (Q → R) → P → R` solved locally with zero premises!
        let out_syll = prove_and_verify_theorem(
            &mut b.arena,
            &b.decls,
            &meta,
            &b.code,
            &wk,
            &mut scratch,
            &index,
            None,
            6,
            RankerKind::NoPremise,
            &cfg,
        );
        assert!(
            out_syll.solved && out_syll.kernel_verified,
            "local CIC backward chaining must synthesize & kernel-verify syllogism"
        );
        assert_eq!(b.arena.scratch_exprs.len(), 0, "apoptosis must wipe scratch");
    }
}
