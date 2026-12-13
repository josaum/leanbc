use crate::checker::TypeChecker;
use crate::error::{KernelError, diagnostic_name};
use crate::level;
use alloc::vec::Vec;
use lbc_isa::{
    Arena, ConstId, ConstantInfo, ConstructorVal, ExprId, ExprKind, GenMap, GenSet, InductiveVal,
    LevelId, NameId, NameNode, RecursorVal,
};
use lbc_vm::{inst_expr_levels, instantiate_one};

/// Validates an `InductiveVal`, its `ConstructorVal`s, and its `RecursorVal`s for soundness.
/// Zero `String` formatting on the happy path; uses flat slices and O(1) `GenSet`s.
pub fn verify_inductive<'a>(
    tc: &mut TypeChecker<'a, '_>,
    ind: &'a InductiveVal,
) -> Result<(), KernelError> {
    if ind.all.is_empty() || !ind.all.contains(&ind.header.id) {
        return Err(KernelError::InvalidInductive {
            name: diagnostic_name(tc.arena, ind.header.name),
            reason: "inductive `all` group must be non-empty and contain self",
        });
    }
    for &mid in &ind.all {
        let Some(ConstantInfo::Induct(m_ind)) = tc.get_decl(mid) else {
            return Err(KernelError::InvalidInductive {
                name: diagnostic_name(tc.arena, ind.header.name),
                reason: "inductive `all` entry does not reference an InductiveVal",
            });
        };
        if m_ind.all != ind.all || m_ind.num_params != ind.num_params {
            return Err(KernelError::InvalidInductive {
                name: diagnostic_name(tc.arena, ind.header.name),
                reason: "mutual inductive group mismatch",
            });
        }
    }

    // Inductive's own header type must NOT reference itself or forward decls!
    tc.allowed_mutual = None;
    tc.ensure_sort_type(ind.header.ty)?;

    let total_binders = ind.num_params + ind.num_indices;
    let saved_lctx = tc.lctx_len();
    let mut cur = ind.header.ty;
    let mut param_fvars = Vec::with_capacity(ind.num_params as usize);

    for i in 0..total_binders {
        cur = tc.whnf(cur)?;
        match tc.arena.expr_kind(cur) {
            ExprKind::Pi {
                binder_type, body, ..
            } => {
                let fv = tc.push_local(binder_type, None);
                if i < ind.num_params {
                    param_fvars.push(fv);
                }
                cur = instantiate_one(tc.arena, body, fv);
            }
            _ => {
                tc.truncate_lctx(saved_lctx);
                return Err(KernelError::InvalidInductive {
                    name: diagnostic_name(tc.arena, ind.header.name),
                    reason: "inductive type has fewer Pi binders than num_params + num_indices",
                });
            }
        }
    }
    cur = tc.whnf(cur)?;
    let ind_sort = match tc.arena.expr_kind(cur) {
        ExprKind::Sort(u) => u,
        _ => {
            tc.truncate_lctx(saved_lctx);
            return Err(KernelError::InvalidInductive {
                name: diagnostic_name(tc.arena, ind.header.name),
                reason: "inductive type does not end in a Sort",
            });
        }
    };
    tc.truncate_lctx(saved_lctx);

    let is_prop = level::is_zero(tc.arena, ind_sort);
    let mutual = ind.all.as_slice();
    // Constructors may reference the mutual inductive types in `ind.all`.
    tc.allowed_mutual = Some(mutual);

    for (expected_cidx, &ctor_id) in ind.ctors.iter().enumerate() {
        let Some(ConstantInfo::Ctor(cval)) = tc.get_decl(ctor_id) else {
            tc.allowed_mutual = None;
            return Err(KernelError::InvalidInductive {
                name: diagnostic_name(tc.arena, ind.header.name),
                reason: "missing constructor declaration",
            });
        };
        if cval.induct != ind.header.id || cval.cidx != expected_cidx as u32 {
            tc.allowed_mutual = None;
            return Err(KernelError::InvalidInductive {
                name: diagnostic_name(tc.arena, ind.header.name),
                reason: "constructor induct/cidx mismatch",
            });
        }
        if cval.num_params != ind.num_params
            || cval.header.level_params.len() != ind.header.level_params.len()
        {
            tc.allowed_mutual = None;
            return Err(KernelError::InvalidInductive {
                name: diagnostic_name(tc.arena, ind.header.name),
                reason: "constructor num_params or level_params mismatch",
            });
        }
        if let Err(e) = verify_constructor(tc, ind, cval, ind_sort, is_prop, mutual) {
            tc.allowed_mutual = None;
            return Err(e);
        }
    }

    tc.allowed_mutual = None;
    Ok(())
}

fn verify_constructor(
    tc: &mut TypeChecker<'_, '_>,
    ind: &InductiveVal,
    cval: &ConstructorVal,
    ind_sort: LevelId,
    ind_is_prop: bool,
    mutual: &[ConstId],
) -> Result<(), KernelError> {
    tc.ensure_sort_type(cval.header.ty)?;

    let saved = tc.lctx_len();
    let mut cur = cval.header.ty;
    let mut param_fvars = Vec::with_capacity(cval.num_params as usize);

    for _ in 0..cval.num_params {
        cur = tc.whnf(cur)?;
        match tc.arena.expr_kind(cur) {
            ExprKind::Pi {
                binder_type, body, ..
            } => {
                let fv = tc.push_local(binder_type, None);
                param_fvars.push(fv);
                cur = instantiate_one(tc.arena, body, fv);
            }
            _ => {
                tc.truncate_lctx(saved);
                return Err(KernelError::InvalidInductive {
                    name: diagnostic_name(tc.arena, cval.header.name),
                    reason: "constructor has fewer binders than num_params",
                });
            }
        }
    }

    let mut seen_nested: Vec<ConstId> = Vec::new();
    for _ in 0..cval.num_fields {
        cur = tc.whnf(cur)?;
        match tc.arena.expr_kind(cur) {
            ExprKind::Pi {
                binder_type, body, ..
            } => {
                seen_nested.clear();
                // Mirror Lean 4 `inductive.cpp`: `unsafe inductive` types (e.g. Batteries
                // `MLListImpl`) intentionally bypass strict positivity; soundness of all safe
                // declarations is preserved by `KernelError::UnsafeDependency`.
                if !(ind.is_unsafe && cval.is_unsafe)
                    && !check_strictly_positive(tc, binder_type, mutual, &mut seen_nested, 0)?
                {
                    tc.truncate_lctx(saved);
                    return Err(KernelError::NonStrictlyPositive {
                        induct: diagnostic_name(tc.arena, ind.header.name),
                        ctor: diagnostic_name(tc.arena, cval.header.name),
                    });
                }
                if !ind_is_prop {
                    let field_sort_ty = tc.infer_type(binder_type)?;
                    let field_sort = tc.ensure_sort(field_sort_ty)?;
                    if !level::is_geq_in(
                        tc.arena,
                        ind_sort,
                        field_sort,
                        &cval.header.level_params,
                    ) {
                        tc.truncate_lctx(saved);
                        return Err(KernelError::InvalidInductive {
                            name: diagnostic_name(tc.arena, cval.header.name),
                            reason: "constructor field universe exceeds inductive universe",
                        });
                    }
                }
                let fv = tc.push_local(binder_type, None);
                cur = instantiate_one(tc.arena, body, fv);
            }
            _ => {
                tc.truncate_lctx(saved);
                return Err(KernelError::InvalidInductive {
                    name: diagnostic_name(tc.arena, cval.header.name),
                    reason: "constructor has fewer binders than num_fields",
                });
            }
        }
    }

    cur = tc.whnf(cur)?;
    let (head, args) = unwind_app(tc.arena, cur);
    let head_ok = matches!(
        tc.arena.expr_kind(head),
        ExprKind::Const { id, .. } if id == ind.header.id
    );
    if !head_ok || args.len() != (ind.num_params + ind.num_indices) as usize {
        tc.truncate_lctx(saved);
        return Err(KernelError::InvalidInductive {
            name: diagnostic_name(tc.arena, cval.header.name),
            reason: "constructor result type does not match inductive head/arity",
        });
    }
    for (i, &pfv) in param_fvars.iter().enumerate() {
        if !tc.is_def_eq(args[i], pfv)? {
            tc.truncate_lctx(saved);
            return Err(KernelError::InvalidInductive {
                name: diagnostic_name(tc.arena, cval.header.name),
                reason: "constructor result parameter mismatch",
            });
        }
    }
    tc.truncate_lctx(saved);
    Ok(())
}

fn check_strictly_positive(
    tc: &mut TypeChecker<'_, '_>,
    ty: ExprId,
    mutual: &[ConstId],
    seen_nested: &mut Vec<ConstId>,
    depth: u32,
) -> Result<bool, KernelError> {
    if depth > 64 {
        return Ok(false);
    }
    let w = tc.whnf(ty)?;
    if !mentions_any_const(tc.arena, w, mutual) {
        return Ok(true);
    }
    match tc.arena.expr_kind(w) {
        ExprKind::Pi {
            binder_type, body, ..
        }
        | ExprKind::Lam {
            binder_type, body, ..
        } => {
            if mentions_any_const(tc.arena, binder_type, mutual) {
                return Ok(false);
            }
            let saved = tc.lctx_len();
            let fv = tc.push_local(binder_type, None);
            let opened = instantiate_one(tc.arena, body, fv);
            let ok = check_strictly_positive(tc, opened, mutual, seen_nested, depth + 1)?;
            tc.truncate_lctx(saved);
            Ok(ok)
        }
        _ => {
            let (head, args) = unwind_app(tc.arena, w);
            match tc.arena.expr_kind(head) {
                ExprKind::Const { id, .. } if mutual.contains(&id) => {
                    for &a in &args {
                        if mentions_any_const(tc.arena, a, mutual) {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                }
                ExprKind::Const { id, levels } => {
                    let lvls = levels.to_vec();
                    let Some(ConstantInfo::Induct(outer_ind)) = tc.get_decl(id) else {
                        return Ok(false);
                    };
                    let np = outer_ind.num_params as usize;
                    if args.len() < np {
                        return Ok(false);
                    }
                    for &idx_arg in &args[np..] {
                        if mentions_any_const(tc.arena, idx_arg, mutual) {
                            return Ok(false);
                        }
                    }
                    for &p_arg in &args[..np] {
                        if mentions_any_const(tc.arena, p_arg, mutual)
                            && !check_strictly_positive(tc, p_arg, mutual, seen_nested, depth + 1)?
                            {
                                return Ok(false);
                            }
                    }
                    if seen_nested.contains(&id) {
                        return Ok(true);
                    }
                    seen_nested.push(id);
                    let ctors = outer_ind.ctors.clone();
                    let mut all_ok = true;
                    'ctor_loop: for ctor_id in ctors {
                        let Some(ConstantInfo::Ctor(cv)) = tc.get_decl(ctor_id) else {
                            all_ok = false;
                            break;
                        };
                        let mut cty = inst_expr_levels(tc.arena, cv.header.ty, &lvls);
                        for &p_arg in &args[..np] {
                            cty = tc.whnf(cty)?;
                            if let ExprKind::Pi { body, .. } = tc.arena.expr_kind(cty) {
                                cty = instantiate_one(tc.arena, body, p_arg);
                            } else {
                                all_ok = false;
                                break 'ctor_loop;
                            }
                        }
                        let saved = tc.lctx_len();
                        for _ in 0..cv.num_fields {
                            cty = tc.whnf(cty)?;
                            if let ExprKind::Pi {
                                binder_type, body, ..
                            } = tc.arena.expr_kind(cty)
                            {
                                if !check_strictly_positive(
                                    tc,
                                    binder_type,
                                    mutual,
                                    seen_nested,
                                    depth + 1,
                                )? {
                                    tc.truncate_lctx(saved);
                                    all_ok = false;
                                    break 'ctor_loop;
                                }
                                let fv = tc.push_local(binder_type, None);
                                cty = instantiate_one(tc.arena, body, fv);
                            } else {
                                tc.truncate_lctx(saved);
                                all_ok = false;
                                break 'ctor_loop;
                            }
                        }
                        tc.truncate_lctx(saved);
                    }
                    seen_nested.pop();
                    Ok(all_ok)
                }
                _ => Ok(false),
            }
        }
    }
}

pub fn verify_recursor<'a>(
    tc: &mut TypeChecker<'a, '_>,
    rec: &'a RecursorVal,
) -> Result<(), KernelError> {
    if rec.all.is_empty() {
        return Err(KernelError::InvalidRecursor {
            name: diagnostic_name(tc.arena, rec.header.name),
            reason: "recursor `all` list is empty",
        });
    }
    if rec.num_motives == 0 {
        return Err(KernelError::InvalidRecursor {
            name: diagnostic_name(tc.arena, rec.header.name),
            reason: "recursor must have at least one motive",
        });
    }
    for &mid in &rec.all {
        if !matches!(tc.get_decl(mid), Some(ConstantInfo::Induct(_))) {
            return Err(KernelError::InvalidRecursor {
                name: diagnostic_name(tc.arena, rec.header.name),
                reason: "recursor `all` entry does not reference an InductiveVal",
            });
        }
        if !tc.is_const_visible(mid) {
            return Err(KernelError::ForwardOrSelfRef {
                decl: rec.header.id,
                target: mid,
            });
        }
    }

    tc.allowed_mutual = Some(&rec.all);
    tc.allow_self_rec = None;
    let res = verify_recursor_inner(tc, rec);
    tc.allowed_mutual = None;
    tc.allow_self_rec = None;
    res
}

/// An inductive reserves its generated recursor name even when an export
/// omits the recursor. Check either arrival order in incremental sessions.
pub fn check_rec_slot(
    arena: &Arena,
    decls: &[ConstantInfo],
    names: &GenMap<NameId, ConstId>,
    decl: &ConstantInfo,
) -> Result<(), KernelError> {
    let name = decl.header().name;
    let lookup = |name| names.get(name).and_then(|id| decls.get(id.0 as usize));
    if !matches!(decl, ConstantInfo::Rec(_))
        && let Some(&NameNode::Str { parent, s }) = arena.names.get(name.0 as usize)
        && arena.get_str(s) == "rec"
        && matches!(lookup(parent), Some(ConstantInfo::Induct(_)))
    {
        return Err(KernelError::DuplicateDeclaration(diagnostic_name(arena, name)));
    }
    if matches!(decl, ConstantInfo::Induct(_))
        && let Some(s) = arena.lookup_str("rec")
        && let Some(rec) = arena.lookup_name(NameNode::Str { parent: name, s })
        && let Some(existing) = lookup(rec)
        && !matches!(existing, ConstantInfo::Rec(_))
    {
        return Err(KernelError::DuplicateDeclaration(diagnostic_name(arena, rec)));
    }
    Ok(())
}

// Lean generates I.rec for each member of a mutual block. Recursors for
// eliminated nested types are numbered under the *first* member, I.rec_1, ...
// Compare Name components, since a single string may itself contain dots.
fn valid_rec_name(arena: &Arena, name: NameId, owner: NameId, nested: u32) -> bool {
    let Some(&NameNode::Str { parent, s }) = arena.names.get(name.0 as usize) else {
        return false;
    };
    if parent != owner {
        return false;
    }
    let suffix = arena.get_str(s);
    if nested == 0 {
        return suffix == "rec";
    }
    suffix.strip_prefix("rec_").is_some_and(|digits| {
        !digits.starts_with('0')
            && digits.bytes().all(|c| c.is_ascii_digit())
            && digits.parse::<u32>().is_ok_and(|i| i <= nested)
    })
}

#[test]
fn generated_recursor_names_use_exact_components_and_nested_indices() {
    let mut arena = Arena::new();
    let owner = arena.mk_name_path("Ns.Struct");
    let rec = arena.mk_name_str(owner, "rec");
    assert!(valid_rec_name(&arena, rec, owner, 0));
    let dotted = arena.mk_name_str(NameId(0), "Ns.Struct.rec");
    assert!(!valid_rec_name(&arena, dotted, owner, 0));
    for (suffix, valid) in [
        ("rec_1", true),
        ("rec_2", true),
        ("rec_3", false),
        ("rec_0", false),
        ("rec_01", false),
        ("rec_+1", false),
        ("rec", false),
        ("not_rec", false),
    ] {
        let name = arena.mk_name_str(owner, suffix);
        assert_eq!(valid_rec_name(&arena, name, owner, 2), valid, "{suffix}");
    }
}

fn verify_recursor_inner<'a>(
    tc: &mut TypeChecker<'a, '_>,
    rec: &'a RecursorVal,
) -> Result<(), KernelError> {
    tc.ensure_sort_type(rec.header.ty)?;

    let major_idx = rec.major_idx();
    let saved = tc.lctx_len();
    let mut cur = rec.header.ty;
    let mut binders = Vec::with_capacity(major_idx + 1);
    for _ in 0..=major_idx {
        cur = tc.whnf(cur)?;
        match tc.arena.expr_kind(cur) {
            ExprKind::Pi {
                binder_type, body, ..
            } => {
                let fv = tc.push_local(binder_type, None);
                binders.push((fv, binder_type));
                cur = instantiate_one(tc.arena, body, fv);
            }
            _ => {
                tc.truncate_lctx(saved);
                return Err(KernelError::InvalidRecursor {
                    name: diagnostic_name(tc.arena, rec.header.name),
                    reason: "recursor type has fewer binders than major_idx + 1",
                });
            }
        }
    }

    // Verify conclusion head is one of the motive FVars (rejects arbitrary forged conclusions like `False`).
    let motive_start = rec.num_params as usize;
    let motive_end = (rec.num_params + rec.num_motives) as usize;
    let cur_whnf = tc.whnf(cur)?;
    let (res_head, _) = unwind_app(tc.arena, cur_whnf);
    if !binders[motive_start..motive_end]
        .iter()
        .any(|(fv, _)| *fv == res_head)
    {
        tc.truncate_lctx(saved);
        return Err(KernelError::InvalidRecursor {
            name: diagnostic_name(tc.arena, rec.header.name),
            reason: "recursor conclusion head is not one of its motives",
        });
    }

    let major_ty = tc.whnf(binders[major_idx].1)?;
    let (major_head, major_args) = unwind_app(tc.arena, major_ty);
    let (major_ind_id, major_ind_lvls) = match tc.arena.expr_kind(major_head) {
        ExprKind::Const { id, levels } => (id, levels.to_vec()),
        _ => {
            tc.truncate_lctx(saved);
            return Err(KernelError::InvalidRecursor {
                name: diagnostic_name(tc.arena, rec.header.name),
                reason: "recursor major premise is not an inductive type",
            });
        }
    };
    let Some(ConstantInfo::Induct(major_ind)) = tc.get_decl(major_ind_id) else {
        tc.truncate_lctx(saved);
        return Err(KernelError::InvalidRecursor {
            name: diagnostic_name(tc.arena, rec.header.name),
            reason: "recursor major premise does not refer to an InductiveVal",
        });
    };
    let valid_name = if rec.all.contains(&major_ind_id) {
        major_ind.all == rec.all
            && valid_rec_name(tc.arena, rec.header.name, major_ind.header.name, 0)
    } else {
        matches!(tc.get_decl(rec.all[0]), Some(ConstantInfo::Induct(main))
            if main.num_nested > 0 && main.all == rec.all
                && valid_rec_name(tc.arena, rec.header.name, main.header.name, main.num_nested))
    };
    if !valid_name {
        tc.truncate_lctx(saved);
        return Err(KernelError::InvalidRecursor {
            name: diagnostic_name(tc.arena, rec.header.name),
            reason: "recursor name or mutual group does not match its inductive",
        });
    }
    if major_args.len() != (major_ind.num_params + major_ind.num_indices) as usize {
        tc.truncate_lctx(saved);
        return Err(KernelError::InvalidRecursor {
            name: diagnostic_name(tc.arena, rec.header.name),
            reason: "recursor major premise arity mismatch",
        });
    }

    // Must have an exact bijection between `rec.rules` and `major_ind.ctors` (no missing/duplicate rules!).
    if rec.rules.len() != major_ind.ctors.len() {
        tc.truncate_lctx(saved);
        return Err(KernelError::InvalidRecursor {
            name: diagnostic_name(tc.arena, rec.header.name),
            reason: "recursor rule count does not match constructor count of major inductive",
        });
    }
    for &ctor_id in &major_ind.ctors {
        if !rec.rules.iter().any(|r| r.ctor == ctor_id) {
            tc.truncate_lctx(saved);
            return Err(KernelError::InvalidRecursor {
                name: diagnostic_name(tc.arena, rec.header.name),
                reason: "recursor is missing a computation rule for a constructor",
            });
        }
    }

    // Evaluate inductive sort AT THE ACTUAL INSTANTIATED `major_ind_lvls`!
    // Catches both concrete `Prop` inductives and universe-polymorphic `Sort u` inductives specialized to `0`.
    let ind_sort = inductive_sort_instantiated(tc, major_ind, &major_ind_lvls)?;
    let ind_is_strictly_prop = level::is_zero(tc.arena, ind_sort);
    let ind_sort_norm = level::normalize(tc.arena, ind_sort);
    let ind_may_be_prop = !level::is_nonzero(tc.arena, ind_sort_norm);

    if rec.k {
        let single_zero_field = if major_ind.ctors.len() == 1 {
            matches!(
                tc.get_decl(major_ind.ctors[0]),
                Some(ConstantInfo::Ctor(cv)) if cv.num_fields == 0
            )
        } else {
            false
        };
        if !ind_is_strictly_prop || !single_zero_field {
            tc.truncate_lctx(saved);
            return Err(KernelError::InvalidRecursor {
                name: diagnostic_name(tc.arena, rec.header.name),
                reason: "K-like reduction claimed on non-K-eligible inductive",
            });
        }
    }

    if ind_may_be_prop && !is_subsingleton_inductive(tc, major_ind, &major_ind_lvls)? {
        let res_sort_ty = tc.infer_type(cur)?;
        let res_sort = tc.ensure_sort(res_sort_ty)?;
        if !level::is_zero(tc.arena, res_sort) {
            tc.truncate_lctx(saved);
            return Err(KernelError::PropEliminationForbidden {
                const_name: diagnostic_name(tc.arena, rec.header.name),
                detail: "non-subsingleton Prop (or Sort-0-specializable) inductive cannot eliminate into Type",
            });
        }
    }

    let prefix_len = (rec.num_params + rec.num_motives + rec.num_minors) as usize;
    let major_params: Vec<ExprId> = major_args
        .iter()
        .take(major_ind.num_params as usize)
        .copied()
        .collect();
    let rec_result_with_fvars = cur;
    let major_fv = binders[major_idx].0;
    let index_fvars: Vec<ExprId> = binders[rec.first_index_idx()..major_idx]
        .iter()
        .map(|(fv, _)| *fv)
        .collect();

    // Computation rules (`rule.rhs`) may invoke this recursor (and mutual recursors) structurally.
    tc.allow_self_rec = Some(rec.header.id);

    for rule in &rec.rules {
        let Some(ConstantInfo::Ctor(cval)) = tc.get_decl(rule.ctor) else {
            tc.truncate_lctx(saved);
            return Err(KernelError::InvalidRecursor {
                name: diagnostic_name(tc.arena, rec.header.name),
                reason: "recursor rule references unknown constructor",
            });
        };
        if cval.induct != major_ind_id || cval.num_fields != rule.nfields {
            tc.truncate_lctx(saved);
            return Err(KernelError::InvalidRecursor {
                name: diagnostic_name(tc.arena, rec.header.name),
                reason: "recursor rule ctor parent or nfields mismatch",
            });
        }
        let rhs_ty = tc.infer_type_in_empty_lctx(rule.rhs)?;

        let rule_saved = tc.lctx_len();
        let mut cty = inst_expr_levels(tc.arena, cval.header.ty, &major_ind_lvls);
        for &pfv in &major_params {
            cty = tc.whnf(cty)?;
            if let ExprKind::Pi { body, .. } = tc.arena.expr_kind(cty) {
                cty = instantiate_one(tc.arena, body, pfv);
            } else {
                tc.truncate_lctx(rule_saved);
                tc.truncate_lctx(saved);
                return Err(KernelError::InvalidRecursor {
                    name: diagnostic_name(tc.arena, rec.header.name),
                    reason: "malformed constructor parameter telescope in recursor rule",
                });
            }
        }
        let mut field_binders: Vec<(ExprId, ExprId)> = Vec::with_capacity(rule.nfields as usize);
        for _ in 0..rule.nfields {
            cty = tc.whnf(cty)?;
            if let ExprKind::Pi {
                binder_type, body, ..
            } = tc.arena.expr_kind(cty)
            {
                let ffv = tc.push_local(binder_type, None);
                field_binders.push((ffv, binder_type));
                cty = instantiate_one(tc.arena, body, ffv);
            } else {
                tc.truncate_lctx(rule_saved);
                tc.truncate_lctx(saved);
                return Err(KernelError::InvalidRecursor {
                    name: diagnostic_name(tc.arena, rec.header.name),
                    reason: "malformed constructor field telescope in recursor rule",
                });
            }
        }
        let mut ctor_app = tc.arena.mk_const(rule.ctor, &major_ind_lvls);
        for &pfv in &major_params {
            ctor_app = tc.arena.mk_app(ctor_app, pfv);
        }
        for &(ffv, _) in &field_binders {
            ctor_app = tc.arena.mk_app(ctor_app, ffv);
        }
        let cty_whnf = tc.whnf(cty)?;
        let (_, ctor_res_args) = unwind_app(tc.arena, cty_whnf);
        let ctor_indices = if ctor_res_args.len() >= major_ind.num_params as usize {
            &ctor_res_args[major_ind.num_params as usize..]
        } else {
            &[]
        };

        let mut expected_res_ty = rec_result_with_fvars;
        if let ExprKind::FVar(mfv_id) = tc.arena.expr_kind(major_fv) {
            expected_res_ty = lbc_vm::replace_fvar(tc.arena, expected_res_ty, mfv_id, ctor_app);
        }
        for (ifv, &cidx_arg) in index_fvars.iter().zip(ctor_indices.iter()) {
            if let ExprKind::FVar(ifv_id) = tc.arena.expr_kind(*ifv) {
                expected_res_ty =
                    lbc_vm::replace_fvar(tc.arena, expected_res_ty, ifv_id, cidx_arg);
            }
        }

        // Verify EVERY binder domain AND codomain of `rule.rhs` matches the exact expected prefix + field types!
        let mut actual_res_ty = rhs_ty;
        for &(arg_fv, expected_arg_ty) in binders[..prefix_len].iter().chain(field_binders.iter()) {
            actual_res_ty = tc.whnf(actual_res_ty)?;
            match tc.arena.expr_kind(actual_res_ty) {
                ExprKind::Pi {
                    binder_type, body, ..
                } => {
                    if !tc.is_def_eq(binder_type, expected_arg_ty)? {
                        tc.truncate_lctx(rule_saved);
                        tc.truncate_lctx(saved);
                        return Err(KernelError::InvalidRecursor {
                            name: diagnostic_name(tc.arena, rec.header.name),
                            reason: "recursor rule RHS binder domain type mismatch",
                        });
                    }
                    actual_res_ty = instantiate_one(tc.arena, body, arg_fv);
                }
                _ => {
                    tc.truncate_lctx(rule_saved);
                    tc.truncate_lctx(saved);
                    return Err(KernelError::InvalidRecursor {
                        name: diagnostic_name(tc.arena, rec.header.name),
                        reason: "recursor rule RHS has insufficient arity",
                    });
                }
            }
        }

        if !tc.is_def_eq(actual_res_ty, expected_res_ty)? {
            tc.truncate_lctx(rule_saved);
            tc.truncate_lctx(saved);
            return Err(KernelError::InvalidRecursor {
                name: diagnostic_name(tc.arena, rec.header.name),
                reason: "recursor rule RHS type does not match recursor result type",
            });
        }
        tc.truncate_lctx(rule_saved);
    }

    tc.truncate_lctx(saved);
    Ok(())
}

fn inductive_sort_instantiated(
    tc: &mut TypeChecker<'_, '_>,
    ind: &InductiveVal,
    lvls: &[LevelId],
) -> Result<LevelId, KernelError> {
    let saved = tc.lctx_len();
    let mut cur = inst_expr_levels(tc.arena, ind.header.ty, lvls);
    for _ in 0..(ind.num_params + ind.num_indices) {
        cur = tc.whnf(cur)?;
        if let ExprKind::Pi {
            binder_type, body, ..
        } = tc.arena.expr_kind(cur)
        {
            let fv = tc.push_local(binder_type, None);
            cur = instantiate_one(tc.arena, body, fv);
        } else {
            break;
        }
    }
    cur = tc.whnf(cur)?;
    let res = match tc.arena.expr_kind(cur) {
        ExprKind::Sort(u) => u,
        _ => {
            tc.truncate_lctx(saved);
            return Err(KernelError::ExpectedSort(cur));
        }
    };
    tc.truncate_lctx(saved);
    Ok(res)
}

pub fn inductive_is_prop(
    tc: &mut TypeChecker<'_, '_>,
    ind: &InductiveVal,
) -> Result<bool, KernelError> {
    let u = inductive_sort_instantiated(tc, ind, &[])?;
    Ok(level::is_zero(tc.arena, u))
}

/// Lean 4 subsingleton-elimination check:
/// - 0 constructors (`False`, `PEmpty`) => subsingleton.
/// - 1 constructor => every non-Prop field MUST appear in the constructor's result indices (`cur`).
///   (Mere mention in a later field — e.g. `BoxOfProof.mk (P : Prop) (h : P)` or `Exists` — does NOT suffice!)
/// - 2+ constructors => never subsingleton.
fn is_subsingleton_inductive(
    tc: &mut TypeChecker<'_, '_>,
    ind: &InductiveVal,
    lvls: &[LevelId],
) -> Result<bool, KernelError> {
    if ind.ctors.is_empty() {
        return Ok(true);
    }
    if ind.ctors.len() > 1 {
        return Ok(false);
    }
    let Some(ConstantInfo::Ctor(cval)) = tc.get_decl(ind.ctors[0]) else {
        return Ok(false);
    };
    let saved = tc.lctx_len();
    let mut cur = inst_expr_levels(tc.arena, cval.header.ty, lvls);
    for _ in 0..cval.num_params {
        cur = tc.whnf(cur)?;
        if let ExprKind::Pi {
            binder_type, body, ..
        } = tc.arena.expr_kind(cur)
        {
            let fv = tc.push_local(binder_type, None);
            cur = instantiate_one(tc.arena, body, fv);
        }
    }
    let mut non_prop_fvars: Vec<u32> = Vec::new();
    for _ in 0..cval.num_fields {
        cur = tc.whnf(cur)?;
        if let ExprKind::Pi {
            binder_type, body, ..
        } = tc.arena.expr_kind(cur)
        {
            let s_ty = tc.infer_type(binder_type)?;
            let s = tc.ensure_sort(s_ty)?;
            let fv = tc.push_local(binder_type, None);
            if !level::is_zero(tc.arena, s)
                && let ExprKind::FVar(fid) = tc.arena.expr_kind(fv) {
                    non_prop_fvars.push(fid);
                }
            cur = instantiate_one(tc.arena, body, fv);
        }
    }
    let cur_whnf = tc.whnf(cur)?;
    let mut ok = true;
    for &fid in &non_prop_fvars {
        if !mentions_fvar(tc.arena, cur_whnf, fid) {
            ok = false;
            break;
        }
    }
    tc.truncate_lctx(saved);
    Ok(ok)
}

#[inline]
pub fn unwind_app(arena: &Arena, mut e: ExprId) -> (ExprId, Vec<ExprId>) {
    let mut args = Vec::new();
    while let ExprKind::App { fn_expr, arg } = arena.expr_kind(e) {
        args.push(arg);
        e = fn_expr;
    }
    args.reverse();
    (e, args)
}

fn mentions_any_const(arena: &Arena, expr: ExprId, set: &[ConstId]) -> bool {
    let mut stack = alloc::vec![expr];
    let mut seen = GenSet::<ExprId>::with_capacity(32);
    while let Some(e) = stack.pop() {
        if !seen.insert(e) {
            continue;
        }
        match arena.expr_kind(e) {
            ExprKind::Const { id, .. } => {
                if set.contains(&id) {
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
            ExprKind::Let { ty, val, body, .. } => {
                stack.push(ty);
                stack.push(val);
                stack.push(body);
            }
            ExprKind::Proj { struct_expr, .. } => {
                stack.push(struct_expr);
            }
            _ => {}
        }
    }
    false
}

fn mentions_fvar(arena: &Arena, expr: ExprId, target: u32) -> bool {
    if !arena.expr_node(expr).has_fvar() {
        return false;
    }
    let mut stack = alloc::vec![expr];
    let mut seen = GenSet::<ExprId>::with_capacity(32);
    while let Some(e) = stack.pop() {
        if !arena.expr_node(e).has_fvar() || !seen.insert(e) {
            continue;
        }
        match arena.expr_kind(e) {
            ExprKind::FVar(id) if id == target => return true,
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
            ExprKind::Proj { struct_expr, .. } => {
                stack.push(struct_expr);
            }
            _ => {}
        }
    }
    false
}
