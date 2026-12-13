use crate::checker::{KernelScratch, TypeChecker, VerifyOptions, finish_decl};
use alloc::vec::Vec;
use lbc_isa::{
    Arena, ConstMetaTable, ConstantInfo, DefinitionSafety, ExprId, ExprKind, LevelId, LevelNode,
};
use lbc_vm::{
    CertifiedRewriteTable, MAX_REWRITE_HOLES, RewriteRule, WellKnown, collect_fvar_hole_mask,
};

fn level_params_in_bounds(arena: &Arena, lvl: LevelId, max_params: u16) -> bool {
    if !arena.level_has_param(lvl) {
        return true;
    }
    match arena.levels[lvl.0 as usize] {
        LevelNode::Zero => true,
        LevelNode::Param(p) => p < max_params,
        LevelNode::ParamName(_) => false,
        LevelNode::Succ(u) => level_params_in_bounds(arena, u, max_params),
        LevelNode::Max(u, v) | LevelNode::IMax(u, v) => {
            level_params_in_bounds(arena, u, max_params)
                && level_params_in_bounds(arena, v, max_params)
        }
    }
}

fn expr_level_params_in_bounds(arena: &Arena, root: ExprId, max_params: u16) -> bool {
    if !arena.expr_node(root).has_level_param() {
        return true;
    }
    let mut stack = Vec::new();
    stack.push(root);
    while let Some(e) = stack.pop() {
        if !arena.expr_node(e).has_level_param() {
            continue;
        }
        match arena.expr_kind(e) {
            ExprKind::Sort(l) => {
                if !level_params_in_bounds(arena, l, max_params) {
                    return false;
                }
            }
            ExprKind::Const { levels, .. } => {
                for &l in levels {
                    if !level_params_in_bounds(arena, l, max_params) {
                        return false;
                    }
                }
            }
            ExprKind::App { fn_expr, arg } => {
                stack.push(fn_expr);
                stack.push(arg);
            }
            ExprKind::Lam { binder_type, body, .. } | ExprKind::Pi { binder_type, body, .. } => {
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
    true
}

fn is_const_safe_for_rewrite(decl: &ConstantInfo) -> bool {
    match decl {
        ConstantInfo::Def(d) => d.safety == DefinitionSafety::Safe,
        ConstantInfo::Ctor(c) => !c.is_unsafe,
        ConstantInfo::Rec(r) => !r.is_unsafe,
        ConstantInfo::Quot(_) => true,
        _ => false,
    }
}

/// Mechanical TCB Certification Gate for data-driven semantic rewrite rules (`L ↦ R`).
///
/// Runs the **unmodified** CIC `TypeChecker` inside `ScratchArena` (leaving zero persistent
/// heap/arena artifacts) to verify:
/// 1. Structural well-formedness (hole count ≤ `MAX_REWRITE_HOLES`, valid dependent hole telescope,
///    every hole referenced in `rhs` is bound in `lhs_args`, no loose BVars, level params in range).
/// 2. `head_const` is safe (never `Unsafe` or `Partial`).
/// 3. `Γ ⊢ hole_types[i] : Sort u_i` for every pattern variable `FVar(1..=k)`.
/// 4. `Γ ⊢ lhs : T_L`, `Γ ⊢ rhs : T_R`, `T_L ≡_def T_R`, and **`lhs ≡_def rhs`** via unmodified `is_def_eq`.
///
/// Returns `true` iff the rule is mechanically certified as a definitional shortcut (adding
/// **0 bytes of trust** to the TCB). Any type error, fuel exhaustion, or non-defeq candidate is
/// silently rejected (`false`).
#[allow(clippy::too_many_arguments)]
pub fn certify_rewrite(
    arena: &mut Arena,
    decls: &[ConstantInfo],
    meta: &ConstMetaTable,
    code: &[u32],
    wk: &WellKnown,
    scratch: &mut KernelScratch,
    rule: &RewriteRule,
    opts: VerifyOptions,
) -> bool {
    let num_holes = rule.hole_types.len();
    if num_holes > MAX_REWRITE_HOLES || rule.lhs_args.is_empty() {
        return false;
    }
    let Some(head_decl) = decls.get(rule.head_const.0 as usize) else {
        return false;
    };
    if !is_const_safe_for_rewrite(head_decl) {
        return false;
    }
    if head_decl.header().level_params.len() != rule.num_lparams as usize {
        return false;
    }

    // 1. Validate dependent hole telescope & absence of loose BVars / out-of-range level params.
    for (i, &ty) in rule.hole_types.iter().enumerate() {
        if arena.expr_node(ty).has_loose_bvars()
            || !expr_level_params_in_bounds(arena, ty, rule.num_lparams)
        {
            return false;
        }
        // Telescope order: `hole_types[i]` may only reference earlier holes `FVar(1..=i)`.
        if collect_fvar_hole_mask(arena, ty, i).is_err() {
            return false;
        }
    }

    let mut lhs_bound_mask = 0u32;
    for &arg in &rule.lhs_args {
        if arena.expr_node(arg).has_loose_bvars()
            || !expr_level_params_in_bounds(arena, arg, rule.num_lparams)
        {
            return false;
        }
        let Ok(m) = collect_fvar_hole_mask(arena, arg, num_holes) else {
            return false;
        };
        lhs_bound_mask |= m;
    }

    if arena.expr_node(rule.rhs).has_loose_bvars()
        || !expr_level_params_in_bounds(arena, rule.rhs, rule.num_lparams)
    {
        return false;
    }
    let Ok(rhs_mask) = collect_fvar_hole_mask(arena, rule.rhs, num_holes) else {
        return false;
    };
    if (rhs_mask & !lhs_bound_mask) != 0 {
        return false;
    }

    // 2. Run unmodified CIC `TypeChecker` entirely inside `ScratchArena`, then wipe via apoptosis.
    let prev_scratch = arena.enter_scratch();
    scratch.reset_for_decl();

    let certified = (|| -> bool {
        let mut head_lvls = Vec::with_capacity(rule.num_lparams as usize);
        for p in 0..rule.num_lparams {
            head_lvls.push(arena.lvl_param(p));
        }
        let mut lhs = arena.mk_const(rule.head_const, &head_lvls);
        for &arg in &rule.lhs_args {
            lhs = arena.mk_app(lhs, arg);
        }
        if lhs == rule.rhs {
            return false;
        }

        let mut tc = TypeChecker::new(arena, decls, meta, code, wk, scratch, opts);
        for &hty in &rule.hole_types {
            if tc.ensure_sort_type(hty).is_err() {
                return false;
            }
            tc.push_local(hty, None);
        }

        let Ok(ty_lhs) = tc.infer_type(lhs) else {
            return false;
        };
        let Ok(ty_rhs) = tc.infer_type(rule.rhs) else {
            return false;
        };
        match tc.is_def_eq(ty_lhs, ty_rhs) {
            Ok(true) => {}
            _ => return false,
        }
        matches!(tc.is_def_eq(lhs, rule.rhs), Ok(true))
    })();

    arena.set_scratch_mode(prev_scratch);
    finish_decl(arena, scratch);
    certified
}

/// Certifies `rule` via `certify_rewrite` and inserts it into `table` ONLY if certified.
#[allow(clippy::too_many_arguments)]
pub fn certify_and_insert_rewrite(
    arena: &mut Arena,
    decls: &[ConstantInfo],
    meta: &ConstMetaTable,
    code: &[u32],
    wk: &WellKnown,
    scratch: &mut KernelScratch,
    table: &mut CertifiedRewriteTable,
    rule: RewriteRule,
    opts: VerifyOptions,
) -> bool {
    if certify_rewrite(arena, decls, meta, code, wk, scratch, &rule, opts) {
        table.push_certified_unchecked(rule);
        true
    } else {
        false
    }
}
