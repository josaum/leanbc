use lbc_isa::{
    Arena, ConstId, ConstMetaTable, ConstantInfo, DefinitionSafety, ExprId, ExprKind, LevelNode,
};
use lbc_kernel::{
    CertifiedRewriteTable, KernelScratch, RewriteRule, VerifyOptions, certify_and_insert_rewrite,
};
use lbc_vm::{MAX_REWRITE_HOLES, WellKnown, collect_fvar_hole_mask, instantiate_one};
use std::time::Instant;

#[derive(Clone, Debug)]
pub struct MinedRewriteEntry {
    pub source_kind: &'static str,
    pub source_name: String,
    pub head_name: String,
    pub arity: usize,
    pub num_lparams: u16,
    pub num_holes: usize,
}

#[derive(Clone, Debug)]
pub struct RewriteMineReport {
    pub def_candidates: usize,
    pub thm_eq_candidates: usize,
    pub total_candidates: usize,
    pub certified_accepted: usize,
    pub certified_def_shortcuts: usize,
    pub certified_thm_eqs: usize,
    pub rejected_by_tcb: usize,
    pub certify_ms: f64,
    #[allow(dead_code)]
    pub table: CertifiedRewriteTable,
    pub samples: Vec<MinedRewriteEntry>,
}

/// Structurally identifies the core `Eq` inductive (zero string-name checks):
/// 1 param, 1 index, 1 constructor, K-recursor enabled.
fn detect_structural_eq_inductive(decls: &[ConstantInfo]) -> Option<ConstId> {
    for d in decls {
        if let ConstantInfo::Rec(rec) = d {
            if rec.k && rec.num_params == 2 && rec.num_indices == 1 && rec.rules.len() == 1 {
                if let Some(&ind_id) = rec.all.first() {
                    if let Some(ConstantInfo::Induct(ind)) = decls.get(ind_id.0 as usize) {
                        if ind.num_params == 2 && ind.num_indices == 1 && ind.ctors.len() == 1 {
                            return Some(ind_id);
                        }
                    }
                }
            }
        }
    }
    None
}

fn expr_node_budget(arena: &Arena, root: ExprId, limit: usize) -> usize {
    let mut stack = vec![root];
    let mut count = 0usize;
    while let Some(e) = stack.pop() {
        count += 1;
        if count > limit {
            return count;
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
            ExprKind::Let { ty, val, body, .. } => {
                stack.push(ty);
                stack.push(val);
                stack.push(body);
            }
            ExprKind::Proj { struct_expr, .. } => stack.push(struct_expr),
            _ => {}
        }
    }
    count
}

fn expr_mentions_const(arena: &Arena, root: ExprId, target: ConstId) -> bool {
    let mut stack = vec![root];
    while let Some(e) = stack.pop() {
        match arena.expr_kind(e) {
            ExprKind::Const { id, .. } if id == target => return true,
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
            ExprKind::Let { ty, val, body, .. } => {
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

fn unwind_app_spine(arena: &Arena, mut e: ExprId) -> (ExprId, Vec<ExprId>) {
    let mut args = Vec::new();
    while let ExprKind::App { fn_expr, arg } = arena.expr_kind(e) {
        args.push(arg);
        e = fn_expr;
    }
    args.reverse();
    (e, args)
}

/// Mines candidate semantic rewrite rules (`L ↦ R`) automatically from a streamed `.olean`
/// environment (safe `Def` shortcut bodies + structural `Eq` definitional equation lemmas),
/// then passes EVERY candidate through the unmodified TCB `lbc_kernel::certify_rewrite` gate.
#[allow(clippy::too_many_arguments)]
pub fn mine_and_certify_rewrites(
    arena: &mut Arena,
    decls: &[ConstantInfo],
    meta: &ConstMetaTable,
    code: &[u32],
    wk: &WellKnown,
    scratch: &mut KernelScratch,
    max_candidates: usize,
) -> RewriteMineReport {
    let t0 = Instant::now();
    let eq_ind = detect_structural_eq_inductive(decls);

    // Stage 1 (untrusted): harvest candidate rules entirely in `PermArena` (small closed patterns)
    // or temporary scratch? Note: `RewriteRule` expressions live in `PermArena` so they survive
    // subsequent per-declaration `ScratchArena` apoptosis! Keep candidates compact and bounded.
    let mut candidates: Vec<(&'static str, String, RewriteRule)> = Vec::new();
    let mut def_candidates = 0usize;
    let mut thm_eq_candidates = 0usize;

    let def_budget = max_candidates / 2;
    let thm_budget = max_candidates - def_budget;

    // Strategy A: Direct non-recursive safe `Def` fast-paths (`id`, `const`, projections, wrapper unwraps).
    for d in decls {
        if def_candidates >= def_budget {
            break;
        }
        let ConstantInfo::Def(def) = d else {
            continue;
        };
        if def.safety != DefinitionSafety::Safe {
            continue;
        }
        let num_lparams = def.header.level_params.len() as u16;
        let mut cur = def.value;
        let mut hole_types: Vec<ExprId> = Vec::new();
        let mut lhs_args: Vec<ExprId> = Vec::new();
        while let ExprKind::Lam {
            binder_type, body, ..
        } = arena.expr_kind(cur)
        {
            if hole_types.len() >= MAX_REWRITE_HOLES {
                break;
            }
            let fid = (hole_types.len() + 1) as u32;
            let fvar = arena.mk_fvar(fid);
            hole_types.push(binder_type);
            lhs_args.push(fvar);
            cur = instantiate_one(arena, body, fvar);
        }
        if lhs_args.is_empty() || arena.expr_node(cur).has_loose_bvars() {
            continue;
        }
        // Only promote compact non-recursive definitional shortcuts (<= 5 AST nodes).
        if expr_node_budget(arena, cur, 5) > 5 || expr_mentions_const(arena, cur, def.header.id) {
            continue;
        }
        // Must actually be a simplification (FVar, Proj, Const, Lit, or small App — not raw Lam).
        if matches!(arena.expr_kind(cur), ExprKind::Lam { .. } | ExprKind::Pi { .. }) {
            continue;
        }
        let name = arena.format_name(def.header.name);
        candidates.push((
            "def-shortcut",
            name,
            RewriteRule {
                head_const: def.header.id,
                num_lparams,
                hole_types,
                lhs_args,
                rhs: cur,
            },
        ));
        def_candidates += 1;
    }

    // Strategy B: Definitional equation theorems `∀ x*, Eq α (head args*) rhs` (zero name checks!).
    if let Some(eq_id) = eq_ind {
        for d in decls {
            if thm_eq_candidates >= thm_budget {
                break;
            }
            let ConstantInfo::Thm(thm) = d else {
                continue;
            };
            let num_lparams = thm.header.level_params.len() as u16;
            let mut cur = thm.header.ty;
            let mut hole_types: Vec<ExprId> = Vec::new();
            while let ExprKind::Pi {
                binder_type, body, ..
            } = arena.expr_kind(cur)
            {
                if hole_types.len() >= MAX_REWRITE_HOLES {
                    break;
                }
                let fid = (hole_types.len() + 1) as u32;
                let fvar = arena.mk_fvar(fid);
                hole_types.push(binder_type);
                cur = instantiate_one(arena, body, fvar);
            }
            if hole_types.is_empty() || arena.expr_node(cur).has_loose_bvars() {
                continue;
            }
            let (eq_head, eq_args) = unwind_app_spine(arena, cur);
            let is_eq = matches!(arena.expr_kind(eq_head), ExprKind::Const { id, .. } if id == eq_id);
            if !is_eq || eq_args.len() != 3 {
                continue;
            }
            let lhs = eq_args[1];
            let rhs = eq_args[2];
            if lhs == rhs || expr_node_budget(arena, rhs, 12) > 12 {
                continue;
            }
            let (lhs_head, lhs_args) = unwind_app_spine(arena, lhs);
            if lhs_args.is_empty() {
                continue;
            }
            let ExprKind::Const {
                id: head_const,
                levels,
            } = arena.expr_kind(lhs_head)
            else {
                continue;
            };
            // Head levels must be canonical positional `Param(0..num_lparams)`.
            let head_lvls_canonical = levels.len() == num_lparams as usize
                && levels
                    .iter()
                    .enumerate()
                    .all(|(i, &l)| matches!(arena.levels[l.0 as usize], LevelNode::Param(p) if p as usize == i));
            if !head_lvls_canonical {
                continue;
            }
            // Fast pre-filter: all RHS holes must be bound by LHS.
            let Ok(rhs_mask) = collect_fvar_hole_mask(arena, rhs, hole_types.len()) else {
                continue;
            };
            let mut lhs_mask = 0u32;
            let mut lhs_ok = true;
            for &a in &lhs_args {
                match collect_fvar_hole_mask(arena, a, hole_types.len()) {
                    Ok(m) => lhs_mask |= m,
                    Err(()) => {
                        lhs_ok = false;
                        break;
                    }
                }
            }
            if !lhs_ok || (rhs_mask & !lhs_mask) != 0 {
                continue;
            }

            let name = arena.format_name(thm.header.name);
            candidates.push((
                "thm-eq",
                name,
                RewriteRule {
                    head_const,
                    num_lparams,
                    hole_types,
                    lhs_args,
                    rhs,
                },
            ));
            thm_eq_candidates += 1;
        }
    }

    // Stage 2 (TCB Certification Gate): strictly validate every candidate with unmodified `is_def_eq`.
    let total_candidates = candidates.len();
    let mut table = CertifiedRewriteTable::new();
    let mut certified_accepted = 0usize;
    let mut certified_def_shortcuts = 0usize;
    let mut certified_thm_eqs = 0usize;
    let mut rejected_by_tcb = 0usize;
    let mut def_samples: Vec<MinedRewriteEntry> = Vec::new();
    let mut thm_samples: Vec<MinedRewriteEntry> = Vec::new();

    let cert_opts = VerifyOptions {
        fuel_per_decl: 50_000, // Tight fuel budget per candidate so slow reductions reject fast.
        check_unsafe: true,
    };

    for (src_kind, src_name, rule) in candidates {
        let head_name = decls
            .get(rule.head_const.0 as usize)
            .map(|d| arena.format_name(d.header().name))
            .unwrap_or_else(|| format!("#{}", rule.head_const.0));
        let arity = rule.lhs_args.len();
        let num_lparams = rule.num_lparams;
        let num_holes = rule.hole_types.len();

        if certify_and_insert_rewrite(
            arena, decls, meta, code, wk, scratch, &mut table, rule, cert_opts,
        ) {
            certified_accepted += 1;
            let entry = MinedRewriteEntry {
                source_kind: src_kind,
                source_name: src_name,
                head_name,
                arity,
                num_lparams,
                num_holes,
            };
            if src_kind == "def-shortcut" {
                certified_def_shortcuts += 1;
                if def_samples.len() < 8 {
                    def_samples.push(entry);
                }
            } else {
                certified_thm_eqs += 1;
                if thm_samples.len() < 8 {
                    thm_samples.push(entry);
                }
            }
        } else {
            rejected_by_tcb += 1;
        }
    }

    let mut samples = def_samples;
    samples.extend(thm_samples);

    RewriteMineReport {
        def_candidates,
        thm_eq_candidates,
        total_candidates,
        certified_accepted,
        certified_def_shortcuts,
        certified_thm_eqs,
        rejected_by_tcb,
        certify_ms: t0.elapsed().as_secs_f64() * 1000.0,
        table,
        samples,
    }
}
