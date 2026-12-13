use crate::loader::{LoadedModule, ModuleLoader};
use crate::reader::{
    OleanError, RawConstantInfo, RawExpr, RawExprId, RawLevel, RawLevelId, RawModule, RawName,
    RawNameId,
};
use lbc_isa::bytecode::CodeBuilder;
use lbc_isa::decl::ConstantHeader;
use lbc_isa::{
    Arena, AxiomVal, Bundle, CodeOffset, ConstId, ConstantInfo, ConstructorVal, DefinitionVal,
    ExprId, ExprKind, InductiveVal, LevelId, LevelNode, NameId, NameNode, OpaqueVal, Op, QuotVal,
    RecursorRule, RecursorVal, TheoremVal,
};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

#[derive(Clone, Debug, Default)]
pub struct CompileOptions {
    pub search_paths: Vec<PathBuf>,
    pub include_imports: bool,
}

#[derive(Clone, Debug, Default)]
pub struct CompileStats {
    pub modules_loaded: usize,
    pub private_parts_loaded: usize,
    pub constants_compiled: usize,
    pub expr_nodes: usize,
    pub code_words: usize,
    pub shared_expr_hits: usize,
}

pub fn compile_single_file(path: &Path) -> Result<(Bundle, CompileStats), OleanError> {
    compile_module_to_bundle(
        path,
        &CompileOptions {
            search_paths: Vec::new(),
            include_imports: false,
        },
    )
}

pub fn compile_module_to_bundle(
    entry_olean: &Path,
    opts: &CompileOptions,
) -> Result<(Bundle, CompileStats), OleanError> {
    let loader = ModuleLoader::new(opts.search_paths.clone());
    let modules = if opts.include_imports {
        loader.load_with_imports(entry_olean)?
    } else {
        vec![loader.load_single(entry_olean)?]
    };
    lower_modules(&modules)
}

fn intern_raw_name(
    raw_mod: &RawModule,
    id: RawNameId,
    arena: &mut Arena,
    cache: &mut HashMap<RawNameId, NameId>,
) -> NameId {
    if let Some(&nid) = cache.get(&id) {
        return nid;
    }
    let nid = match &raw_mod.names[id.0 as usize] {
        RawName::Anonymous => NameId(0),
        RawName::Str(p, s) => {
            let parent = intern_raw_name(raw_mod, *p, arena, cache);
            arena.mk_name_str(parent, s)
        }
        RawName::Num(p, n) => {
            let parent = intern_raw_name(raw_mod, *p, arena, cache);
            if let Some(v) = n.to_u64() {
                arena.intern_name(NameNode::Num { parent, n: v })
            } else {
                let bid = arena.intern_bignat(n.clone());
                arena.intern_name(NameNode::BigNum { parent, n: bid })
            }
        }
    };
    cache.insert(id, nid);
    nid
}

fn lower_modules(modules: &[LoadedModule]) -> Result<(Bundle, CompileStats), OleanError> {
    let mut bundle = Bundle::new();
    let mut stats = CompileStats {
        modules_loaded: modules.len(),
        ..Default::default()
    };

    // Pass 1: Collect merged constants in topological order and assign dense ConstIds.
    // If a constant appears in both `.olean` and `.olean.private`, `.olean.private` wins
    // (preserving the first-seen declaration slot so topological ordering stays valid).
    struct PendingConst<'a> {
        raw_mod: &'a RawModule,
        info: &'a RawConstantInfo,
        name_id: NameId,
        const_id: ConstId,
    }

    let mut const_map: HashMap<NameId, usize> = HashMap::new();
    let mut pending: Vec<PendingConst<'_>> = Vec::new();
    type NameCache = HashMap<RawNameId, NameId>;
    let mut mod_name_caches: Vec<(NameCache, Option<NameCache>)> =
        Vec::with_capacity(modules.len());

    for m in modules {
        // A public declaration may have a private body, but neither layer
        // may contain two occurrences of the same interned name.
        let mut layer_names = HashSet::with_capacity(m.public.constants.len());
        let mut pub_nc = HashMap::new();
        stats.shared_expr_hits += m.public.shared_expr_hits;
        for ci in &m.public.constants {
            let nid = intern_raw_name(&m.public, ci.val().name, &mut bundle.arena, &mut pub_nc);
            if !layer_names.insert(nid) {
                return Err(OleanError::DuplicateDeclaration(
                    bundle.arena.format_name(nid),
                ));
            }
            if let Some(&slot) = const_map.get(&nid) {
                pending[slot].raw_mod = &m.public;
                pending[slot].info = ci;
            } else {
                let cid = ConstId(pending.len() as u32);
                const_map.insert(nid, pending.len());
                pending.push(PendingConst {
                    raw_mod: &m.public,
                    info: ci,
                    name_id: nid,
                    const_id: cid,
                });
            }
        }
        let priv_nc = if let Some(ref pm) = m.private {
            layer_names.clear();
            stats.private_parts_loaded += 1;
            stats.shared_expr_hits += pm.shared_expr_hits;
            let mut pnc = HashMap::new();
            for ci in &pm.constants {
                let nid = intern_raw_name(pm, ci.val().name, &mut bundle.arena, &mut pnc);
                if !layer_names.insert(nid) {
                    return Err(OleanError::DuplicateDeclaration(
                        bundle.arena.format_name(nid),
                    ));
                }
                if let Some(&slot) = const_map.get(&nid) {
                    // Only overwrite if private has a fuller definition/theorem body or replaces an axiom stub.
                    let replace = matches!(
                        (&pending[slot].info, ci),
                        (_, RawConstantInfo::Def { .. } | RawConstantInfo::Thm { .. })
                            | (
                                RawConstantInfo::Axiom { .. } | RawConstantInfo::Opaque { .. },
                                RawConstantInfo::Opaque { .. }
                            )
                    );
                    if replace {
                        pending[slot].raw_mod = pm;
                        pending[slot].info = ci;
                    }
                } else {
                    let cid = ConstId(pending.len() as u32);
                    const_map.insert(nid, pending.len());
                    pending.push(PendingConst {
                        raw_mod: pm,
                        info: ci,
                        name_id: nid,
                        const_id: cid,
                    });
                }
            }
            Some(pnc)
        } else {
            None
        };
        mod_name_caches.push((pub_nc, priv_nc));
    }

    // Helper: resolve any referenced constant name to a ConstId (creating an external stub slot
    // only if compiling a single file without imports).
    let mut external_stubs: Vec<(NameId, ConstId)> = Vec::new();
    let mut name_to_const = const_map.clone();

    let mut resolve_const = |nid: NameId| -> ConstId {
        if let Some(&idx) = name_to_const.get(&nid) {
            ConstId(idx as u32)
        } else {
            let cid = ConstId((pending.len() + external_stubs.len()) as u32);
            name_to_const.insert(nid, cid.0 as usize);
            external_stubs.push((nid, cid));
            cid
        }
    };

    // Pass 2: Lower every declaration's levels, exprs, and compile reduction bytecode.
    let mut cb = CodeBuilder::new();
    let mut decls: Vec<ConstantInfo> = Vec::with_capacity(pending.len());

    // Per-module name cache keyed by RawModule pointer for fast lookups.
    let mut raw_name_caches: HashMap<*const RawModule, HashMap<RawNameId, NameId>> = HashMap::new();
    for (m, (pnc, prnc)) in modules.iter().zip(mod_name_caches) {
        raw_name_caches.insert(&m.public as *const RawModule, pnc);
        if let (Some(pm), Some(nc)) = (&m.private, prnc) {
            raw_name_caches.insert(pm as *const RawModule, nc);
        }
    }

    for pc in &pending {
        let raw_mod = pc.raw_mod;
        let nc = raw_name_caches
            .get_mut(&(raw_mod as *const RawModule))
            .unwrap();
        let val = pc.info.val();

        // Map this declaration's level_params to positional u16 indices.
        let mut lp_names = Vec::with_capacity(val.level_params.len());
        let mut lp_pos: HashMap<NameId, u16> = HashMap::new();
        for (idx, &raw_lp) in val.level_params.iter().enumerate() {
            let nid = intern_raw_name(raw_mod, raw_lp, &mut bundle.arena, nc);
            lp_names.push(nid);
            lp_pos.insert(nid, idx as u16);
        }

        let mut lvl_cache: HashMap<RawLevelId, LevelId> = HashMap::new();
        let mut expr_cache: HashMap<RawExprId, ExprId> = HashMap::new();

        let ty = lower_expr(
            raw_mod,
            val.ty,
            &mut bundle.arena,
            nc,
            &lp_pos,
            &mut lvl_cache,
            &mut expr_cache,
            &mut resolve_const,
        )?;

        let header = ConstantHeader {
            id: pc.const_id,
            name: pc.name_id,
            level_params: lp_names,
            ty,
        };

        let ci = match pc.info {
            RawConstantInfo::Axiom { is_unsafe, .. } => ConstantInfo::Axiom(AxiomVal {
                header,
                is_unsafe: *is_unsafe,
            }),
            RawConstantInfo::Def {
                value,
                hints,
                safety,
                ..
            } => {
                let val_expr = lower_expr(
                    raw_mod,
                    *value,
                    &mut bundle.arena,
                    nc,
                    &lp_pos,
                    &mut lvl_cache,
                    &mut expr_cache,
                    &mut resolve_const,
                )?;
                let code = compile_expr_chunk(&bundle.arena, val_expr, &mut cb);
                ConstantInfo::Def(DefinitionVal {
                    header,
                    value: val_expr,
                    code,
                    hints: *hints,
                    safety: *safety,
                })
            }
            RawConstantInfo::Thm { value, .. } => {
                let val_expr = lower_expr(
                    raw_mod,
                    *value,
                    &mut bundle.arena,
                    nc,
                    &lp_pos,
                    &mut lvl_cache,
                    &mut expr_cache,
                    &mut resolve_const,
                )?;
                ConstantInfo::Thm(TheoremVal {
                    header,
                    value: val_expr,
                })
            }
            RawConstantInfo::Opaque {
                value, is_unsafe, ..
            } => {
                let val_expr = lower_expr(
                    raw_mod,
                    *value,
                    &mut bundle.arena,
                    nc,
                    &lp_pos,
                    &mut lvl_cache,
                    &mut expr_cache,
                    &mut resolve_const,
                )?;
                ConstantInfo::Opaque(OpaqueVal {
                    header,
                    value: val_expr,
                    is_unsafe: *is_unsafe,
                })
            }
            RawConstantInfo::Quot { kind, .. } => ConstantInfo::Quot(QuotVal {
                header,
                kind: *kind,
            }),
            RawConstantInfo::Induct {
                num_params,
                num_indices,
                all,
                ctors,
                num_nested,
                is_rec,
                is_unsafe,
                is_reflexive,
                ..
            } => {
                let all_ids = all
                    .iter()
                    .map(|&r| {
                        let n = intern_raw_name(raw_mod, r, &mut bundle.arena, nc);
                        resolve_const(n)
                    })
                    .collect();
                let ctor_ids = ctors
                    .iter()
                    .map(|&r| {
                        let n = intern_raw_name(raw_mod, r, &mut bundle.arena, nc);
                        resolve_const(n)
                    })
                    .collect();
                ConstantInfo::Induct(InductiveVal {
                    header,
                    num_params: *num_params,
                    num_indices: *num_indices,
                    all: all_ids,
                    ctors: ctor_ids,
                    num_nested: *num_nested,
                    is_rec: *is_rec,
                    is_unsafe: *is_unsafe,
                    is_reflexive: *is_reflexive,
                })
            }
            RawConstantInfo::Ctor {
                induct,
                cidx,
                num_params,
                num_fields,
                is_unsafe,
                ..
            } => {
                let ind_n = intern_raw_name(raw_mod, *induct, &mut bundle.arena, nc);
                let ind_id = resolve_const(ind_n);
                ConstantInfo::Ctor(ConstructorVal {
                    header,
                    induct: ind_id,
                    cidx: *cidx,
                    num_params: *num_params,
                    num_fields: *num_fields,
                    is_unsafe: *is_unsafe,
                })
            }
            RawConstantInfo::Rec {
                all,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                rules,
                k,
                is_unsafe,
                ..
            } => {
                let all_ids = all
                    .iter()
                    .map(|&r| {
                        let n = intern_raw_name(raw_mod, r, &mut bundle.arena, nc);
                        resolve_const(n)
                    })
                    .collect();
                let mut lrules = Vec::with_capacity(rules.len());
                for r in rules {
                    let cn = intern_raw_name(raw_mod, r.ctor, &mut bundle.arena, nc);
                    let cid = resolve_const(cn);
                    let rhs = lower_expr(
                        raw_mod,
                        r.rhs,
                        &mut bundle.arena,
                        nc,
                        &lp_pos,
                        &mut lvl_cache,
                        &mut expr_cache,
                        &mut resolve_const,
                    )?;
                    let rhs_code = compile_expr_chunk(&bundle.arena, rhs, &mut cb);
                    lrules.push(RecursorRule {
                        ctor: cid,
                        nfields: r.nfields,
                        rhs,
                        rhs_code,
                    });
                }
                ConstantInfo::Rec(RecursorVal {
                    header,
                    all: all_ids,
                    num_params: *num_params,
                    num_indices: *num_indices,
                    num_motives: *num_motives,
                    num_minors: *num_minors,
                    rules: lrules,
                    k: *k,
                    is_unsafe: *is_unsafe,
                })
            }
        };
        decls.push(ci);
    }

    // Append external stub axioms (only non-empty when compiling a single file without imports).
    let sort0 = bundle.arena.mk_sort(bundle.arena.lvl_zero());
    for (nid, cid) in external_stubs {
        decls.push(ConstantInfo::Axiom(AxiomVal {
            header: ConstantHeader {
                id: cid,
                name: nid,
                level_params: Vec::new(),
                ty: sort0,
            },
            is_unsafe: false,
        }));
    }

    stats.constants_compiled = decls.len();
    stats.expr_nodes = bundle.arena.exprs.len();
    stats.code_words = cb.words.len();
    bundle.code = cb.words;
    bundle.decls = decls;
    Ok((bundle, stats))
}

#[allow(clippy::too_many_arguments)]
fn lower_level(
    raw_mod: &RawModule,
    id: RawLevelId,
    arena: &mut Arena,
    nc: &mut HashMap<RawNameId, NameId>,
    lp_pos: &HashMap<NameId, u16>,
    lvl_cache: &mut HashMap<RawLevelId, LevelId>,
) -> LevelId {
    if let Some(&lid) = lvl_cache.get(&id) {
        return lid;
    }
    let lid = match &raw_mod.levels[id.0 as usize] {
        RawLevel::Zero => arena.lvl_zero(),
        RawLevel::Succ(u) => {
            let lu = lower_level(raw_mod, *u, arena, nc, lp_pos, lvl_cache);
            arena.lvl_succ(lu)
        }
        RawLevel::Max(u, v) => {
            let lu = lower_level(raw_mod, *u, arena, nc, lp_pos, lvl_cache);
            let lv = lower_level(raw_mod, *v, arena, nc, lp_pos, lvl_cache);
            // Preserve the same raw levels as the streaming reader.
            arena.intern_level(LevelNode::Max(lu, lv))
        }
        RawLevel::IMax(u, v) => {
            let lu = lower_level(raw_mod, *u, arena, nc, lp_pos, lvl_cache);
            let lv = lower_level(raw_mod, *v, arena, nc, lp_pos, lvl_cache);
            arena.intern_level(LevelNode::IMax(lu, lv))
        }
        RawLevel::Param(rn) => {
            let nid = intern_raw_name(raw_mod, *rn, arena, nc);
            if let Some(&pos) = lp_pos.get(&nid) {
                arena.lvl_param(pos)
            } else {
                arena.intern_level(LevelNode::ParamName(nid))
            }
        }
        RawLevel::MVar(rn) => {
            let nid = intern_raw_name(raw_mod, *rn, arena, nc);
            arena.intern_level(LevelNode::ParamName(nid))
        }
    };
    lvl_cache.insert(id, lid);
    lid
}

#[allow(clippy::too_many_arguments)]
fn lower_expr(
    raw_mod: &RawModule,
    id: RawExprId,
    arena: &mut Arena,
    nc: &mut HashMap<RawNameId, NameId>,
    lp_pos: &HashMap<NameId, u16>,
    lvl_cache: &mut HashMap<RawLevelId, LevelId>,
    expr_cache: &mut HashMap<RawExprId, ExprId>,
    resolve_const: &mut impl FnMut(NameId) -> ConstId,
) -> Result<ExprId, OleanError> {
    if let Some(&eid) = expr_cache.get(&id) {
        return Ok(eid);
    }
    let eid = match &raw_mod.exprs[id.0 as usize] {
        RawExpr::BVar(idx) => {
            let i = idx
                .to_u64()
                .and_then(|v| u32::try_from(v).ok())
                .ok_or(OleanError::InvalidScalarField("BVar index", 0))?;
            arena.mk_bvar(i)
        }
        RawExpr::FVar(rn) | RawExpr::MVar(rn) => {
            let nid = intern_raw_name(raw_mod, *rn, arena, nc);
            arena.mk_fvar(nid.0)
        }
        RawExpr::Sort(rl) => {
            let l = lower_level(raw_mod, *rl, arena, nc, lp_pos, lvl_cache);
            arena.mk_sort(l)
        }
        RawExpr::Const(rn, rls) => {
            let nid = intern_raw_name(raw_mod, *rn, arena, nc);
            let cid = resolve_const(nid);
            let ls: Vec<LevelId> = rls
                .iter()
                .map(|&rl| lower_level(raw_mod, rl, arena, nc, lp_pos, lvl_cache))
                .collect();
            arena.mk_const(cid, &ls)
        }
        RawExpr::App(rf, ra) => {
            let f = lower_expr(raw_mod, *rf, arena, nc, lp_pos, lvl_cache, expr_cache, resolve_const)?;
            let a = lower_expr(raw_mod, *ra, arena, nc, lp_pos, lvl_cache, expr_cache, resolve_const)?;
            arena.mk_app(f, a)
        }
        RawExpr::Lam { name, ty, body, bi } => {
            let nid = intern_raw_name(raw_mod, *name, arena, nc);
            let lty = lower_expr(raw_mod, *ty, arena, nc, lp_pos, lvl_cache, expr_cache, resolve_const)?;
            let lbody = lower_expr(raw_mod, *body, arena, nc, lp_pos, lvl_cache, expr_cache, resolve_const)?;
            arena.mk_lam(nid, lty, lbody, *bi)
        }
        RawExpr::ForallE { name, ty, body, bi } => {
            let nid = intern_raw_name(raw_mod, *name, arena, nc);
            let lty = lower_expr(raw_mod, *ty, arena, nc, lp_pos, lvl_cache, expr_cache, resolve_const)?;
            let lbody = lower_expr(raw_mod, *body, arena, nc, lp_pos, lvl_cache, expr_cache, resolve_const)?;
            arena.mk_pi(nid, lty, lbody, *bi)
        }
        RawExpr::LetE {
            name,
            ty,
            val,
            body,
            nondep,
        } => {
            let nid = intern_raw_name(raw_mod, *name, arena, nc);
            let lty = lower_expr(raw_mod, *ty, arena, nc, lp_pos, lvl_cache, expr_cache, resolve_const)?;
            let lval = lower_expr(raw_mod, *val, arena, nc, lp_pos, lvl_cache, expr_cache, resolve_const)?;
            let lbody = lower_expr(raw_mod, *body, arena, nc, lp_pos, lvl_cache, expr_cache, resolve_const)?;
            arena.mk_let(nid, lty, lval, lbody, *nondep)
        }
        RawExpr::LitNat(n) => arena.mk_lit_nat(n.clone()),
        RawExpr::LitStr(s) => {
            let sid = arena.intern_str(s);
            arena.mk_lit_str(sid)
        }
        RawExpr::Proj {
            type_name,
            idx,
            struct_expr,
        } => {
            let tn = intern_raw_name(raw_mod, *type_name, arena, nc);
            let cid = resolve_const(tn);
            let se = lower_expr(
                raw_mod,
                *struct_expr,
                arena,
                nc,
                lp_pos,
                lvl_cache,
                expr_cache,
                resolve_const,
            )?;
            arena.mk_proj(cid, *idx, se)
        }
    };
    expr_cache.insert(id, eid);
    Ok(eid)
}

/// Compiles an `ExprId` into a straight-line ZAM reduction bytecode chunk.
///
/// - Top-level nested `Lam`s coalesce into a single `GRAB k` instruction.
/// - Nested `App` spines flatten into `PUSH` args + `APPLY argc` / `TAIL_APPLY argc`.
/// - Inner `Lam`s compile lazily via `CLOSURE` with deferred sub-chunks patched after `RETURN`.
pub fn compile_expr_chunk(arena: &Arena, root: ExprId, cb: &mut CodeBuilder) -> CodeOffset {
    let entry = cb.pos();
    let mut deferred: Vec<(usize, ExprId)> = Vec::new();

    // Coalesce leading lambdas at chunk entry into a single GRAB.
    let (arity, body) = peel_lams(arena, root);
    if arity > 0 {
        cb.emit(Op::Grab, arity);
        cb.emit_word(root.0);
    }
    compile_body(arena, body, true, cb, &mut deferred);
    cb.emit(Op::Return, 0);

    // Emit deferred inner lambda chunks and patch their CLOSURE target addresses.
    let mut i = 0;
    while i < deferred.len() {
        let (patch_word_idx, lam_expr) = deferred[i];
        i += 1;
        let sub_entry = cb.pos();
        cb.words[patch_word_idx] = sub_entry.0;
        let (sub_arity, sub_body) = peel_lams(arena, lam_expr);
        cb.emit(Op::Grab, sub_arity.max(1));
        cb.emit_word(lam_expr.0);
        compile_body(arena, sub_body, true, cb, &mut deferred);
        cb.emit(Op::Return, 0);
    }
    entry
}

fn peel_lams(arena: &Arena, mut e: ExprId) -> (u32, ExprId) {
    let mut arity = 0u32;
    while let ExprKind::Lam { body, .. } = arena.expr_kind(e) {
        arity += 1;
        e = body;
    }
    (arity, e)
}

fn compile_body(
    arena: &Arena,
    e: ExprId,
    tail: bool,
    cb: &mut CodeBuilder,
    deferred: &mut Vec<(usize, ExprId)>,
) {
    match arena.expr_kind(e) {
        ExprKind::BVar(idx) => cb.emit(Op::Access, idx),
        ExprKind::FVar(_) => cb.emit(Op::EvalExpr, e.0),
        ExprKind::Sort(l) => cb.emit(Op::Sort, l.0),
        ExprKind::Const { id, .. } => {
            cb.emit(Op::Const, id.0);
            cb.emit_word(e.0);
        }
        ExprKind::LitNatSmall(v) if v < (1 << 24) => cb.emit(Op::NatSmall, v as u32),
        ExprKind::LitNatSmall(_) | ExprKind::LitNatBig(_) | ExprKind::LitStr(_) => {
            cb.emit(Op::LitExpr, e.0);
        }
        ExprKind::Pi { .. } => cb.emit(Op::MakePi, e.0),
        ExprKind::Lam { .. } => {
            cb.emit(Op::Closure, e.0);
            let patch_idx = cb.words.len();
            cb.emit_word(0); // patched with sub-chunk entry
            deferred.push((patch_idx, e));
        }
        ExprKind::Let { val, body, .. } => {
            emit_lazy_arg(arena, val, cb);
            cb.emit(Op::LetPush, 0);
            compile_body(arena, body, tail, cb, deferred);
            if !tail {
                cb.emit(Op::EnvPop, 1);
            }
        }
        ExprKind::Proj {
            type_id,
            field_idx,
            struct_expr,
        } => {
            compile_body(arena, struct_expr, false, cb, deferred);
            cb.emit(Op::Proj, field_idx);
            cb.emit_word(type_id.0);
        }
        ExprKind::App { .. } => {
            // Flatten spine `(((f a_0) a_1) ... a_{n-1})`.
            let mut args = Vec::new();
            let mut head = e;
            while let ExprKind::App { fn_expr, arg } = arena.expr_kind(head) {
                args.push(arg);
                head = fn_expr;
            }
            // Call-by-name: push args lazily (in reverse order so `a_0` sits on top of stack)
            // so dead proof terms (like `Fin.mk _ (Nat.mod_lt ...)`) and untaken `ite` branches
            // are NEVER eagerly evaluated!
            for &arg in &args {
                emit_lazy_arg(arena, arg, cb);
                cb.emit(Op::Push, 0);
            }
            compile_body(arena, head, false, cb, deferred);
            let op = if tail { Op::TailApply } else { Op::Apply };
            cb.emit(op, args.len() as u32);
        }
    }
}

#[inline]
fn emit_lazy_arg(arena: &Arena, arg: ExprId, cb: &mut CodeBuilder) {
    match arena.expr_kind(arg) {
        ExprKind::BVar(idx) => cb.emit(Op::Access, idx),
        ExprKind::Sort(l) => cb.emit(Op::Sort, l.0),
        ExprKind::LitNatSmall(v) if v < (1 << 24) => cb.emit(Op::NatSmall, v as u32),
        ExprKind::LitNatSmall(_) | ExprKind::LitNatBig(_) | ExprKind::LitStr(_) => {
            cb.emit(Op::LitExpr, arg.0);
        }
        ExprKind::Const { id, .. } => {
            cb.emit(Op::Const, id.0);
            cb.emit_word(arg.0);
        }
        _ => cb.emit(Op::EvalExpr, arg.0),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::loader::default_lean_search_paths;

    #[test]
    fn a_layer_cannot_redeclare_a_name() {
        let paths = default_lean_search_paths();
        let Some(path) = paths
            .iter()
            .map(|p| p.join("Init/Prelude.olean"))
            .find(|p| p.exists())
        else {
            return;
        };
        let mut module = ModuleLoader::new(paths).load_single(&path).unwrap();
        let duplicate = module.public.constants[0].clone();
        module.public.constants.push(duplicate);
        assert!(matches!(
            lower_modules(core::slice::from_ref(&module)),
            Err(OleanError::DuplicateDeclaration(_))
        ));
        module.private = Some(module.public.clone());
        module.public.constants.pop();
        assert!(matches!(
            lower_modules(&[module]),
            Err(OleanError::DuplicateDeclaration(_))
        ));
    }

    #[test]
    fn parse_and_compile_live_init_prelude() {
        let paths = default_lean_search_paths();
        let Some(prelude) = paths.iter().map(|p| p.join("Init/Prelude.olean")).find(|p| p.exists()) else {
            return; // skip if Lean toolchain absent
        };
        let (bundle, stats) = compile_single_file(&prelude).expect("compile Init/Prelude.olean");
        assert!(stats.constants_compiled > 1000, "expected >1000 constants, got {}", stats.constants_compiled);
        assert!(stats.code_words > 1000, "expected compiled bytecode words");
        let encoded = bundle.encode();
        let decoded = Bundle::decode(&encoded).expect("decode .lbc roundtrip");
        assert_eq!(decoded.decls.len(), bundle.decls.len());
        assert_eq!(decoded.code.len(), bundle.code.len());
        assert_eq!(decoded.encode(), encoded);
    }
}
