use lbc_isa::decl::{AxiomVal, ConstantHeader, DefinitionVal};
use lbc_isa::{
    Bundle, CodeOffset, ConstId, ConstantInfo, DefinitionSafety, ReducibilityHints,
};
use lbc_kernel::StreamAnalysis;

#[test]
fn sorry_ax_at_65th_axiom_still_taints_dependents() {
    let mut b = Bundle::new();
    let prop = b.arena.mk_sort(b.arena.lvl_zero());

    // Add 64 ordinary axioms first (indices 0..64) so `sorryAx` is axiom #65 (bit 64),
    // which previously overflowed a single u64 axiom bitmask.
    for i in 0..64u32 {
        let name = b.arena.mk_name_path(&format!("ax{i}"));
        b.decls.push(ConstantInfo::Axiom(AxiomVal {
            header: ConstantHeader {
                id: ConstId(i),
                name,
                level_params: vec![],
                ty: prop,
            },
            is_unsafe: false,
        }));
    }

    let sorry_name = b.arena.mk_name_path("sorryAx");
    let sorry_id = ConstId(64);
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: sorry_id,
            name: sorry_name,
            level_params: vec![],
            ty: prop,
        },
        is_unsafe: false,
    }));

    let sorry_expr = b.arena.mk_const(sorry_id, &[]);
    let def_id = ConstId(65);
    b.decls.push(ConstantInfo::Def(DefinitionVal {
        header: ConstantHeader {
            id: def_id,
            name: b.arena.mk_name_path("usesSorry"),
            level_params: vec![],
            ty: prop,
        },
        value: sorry_expr,
        code: CodeOffset::NONE,
        hints: ReducibilityHints::Abbrev,
        safety: DefinitionSafety::Safe,
    }));

    let mut analysis = StreamAnalysis::new();
    analysis.reserve_decls(b.decls.len());
    for d in &b.decls {
        analysis.observe_decl(&b.arena, d, Some(sorry_name));
    }

    assert_eq!(analysis.axioms, 65);
    assert_eq!(analysis.sorry_tainted_decls, 1);
    assert!(analysis.decl_uses_sorry(sorry_id));
    assert!(analysis.decl_uses_sorry(def_id));
    assert!(!analysis.decl_uses_sorry(ConstId(0)));
    assert!(analysis.decl_uses_any_axiom(def_id));
}

#[test]
fn whnf_requests_include_leaf_and_cache_hits_without_reprobing_vm_misses() {
    use lbc_isa::{Arena, ConstMetaTable, NameId};
    use lbc_kernel::{KernelScratch, TypeChecker, VerifyOptions};

    let mut arena = Arena::new();
    let prop = arena.mk_sort(arena.lvl_zero());
    let var = arena.mk_bvar(0);
    let term = arena.mk_let(NameId(0), prop, prop, var, false);
    let mut scratch = KernelScratch::new();
    let meta = ConstMetaTable::default();
    let wk = lbc_vm::WellKnown::default();
    let mut tc = TypeChecker::new(
        &mut arena,
        &[],
        &meta,
        &[],
        &wk,
        &mut scratch,
        VerifyOptions::default(),
    );
    assert_eq!(tc.whnf_core(prop).unwrap(), prop);
    assert_eq!(tc.whnf(term).unwrap(), prop);
    assert_eq!(tc.whnf(term).unwrap(), prop);
    assert_eq!(scratch.vm_stats.whnf_calls, 3);
    assert_eq!(scratch.vm_stats.bytecode_calls, 0);
    assert_eq!(scratch.vm_caches.win_misses, 1);
    assert_eq!(scratch.vm_caches.win_perm_hits, 1);
    // The cold request probes both tables once. The warm one hits the first.
    assert_eq!(scratch.vm_caches.win_lookups, 3);
}

#[test]
fn pending_definitions_check_shared_dependencies_once_and_reject_cycles() {
    use lbc_kernel::{KernelError, KernelScratch, LbcStreamSession, VerifyOptions, verify_bundle};

    // root := left right, where left := fun _ : P => right and right : P.
    // Both siblings refer to P. The first also needs the second.
    let mut b = Bundle::new();
    let a = &mut b.arena;
    let p = a.mk_const(ConstId(3), &[]);
    let left = a.mk_const(ConstId(1), &[]);
    let right = a.mk_const(ConstId(2), &[]);
    let root = a.mk_app(left, right);
    let x = a.mk_name_path("x");
    let fun_ty = a.mk_pi(x, p, p, lbc_isa::BinderInfo::Default);
    let fun = a.mk_lam(x, p, right, lbc_isa::BinderInfo::Default);
    let prop = a.mk_sort(a.lvl_zero());
    let mut header = |i, name: &str, ty| ConstantHeader {
        id: ConstId(i),
        name: a.mk_name_path(name),
        level_params: vec![],
        ty,
    };
    for (i, name, ty, value) in [(0, "root", p, root), (1, "left", fun_ty, fun)] {
        b.decls.push(ConstantInfo::Def(DefinitionVal {
            header: header(i, name, ty),
            value,
            code: CodeOffset::NONE,
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Safe,
        }));
    }
    for (i, name, ty) in [(2, "right", p), (3, "P", prop)] {
        b.decls.push(ConstantInfo::Axiom(AxiomVal {
            header: header(i, name, ty),
            is_unsafe: false,
        }));
    }

    let mut scratch = KernelScratch::new();
    let mut pending = Vec::new();
    scratch.collect_pending_refs(&b.arena, &b.decls[0], &[1, 0, 0, 0], &mut pending);
    assert_eq!(pending, [1, 2, 3]);
    scratch.collect_pending_refs(&b.arena, &b.decls[1], &[1, 1, 0, 2], &mut pending);
    assert_eq!(pending, [2]);
    let mut order = Vec::new();
    let (analysis, _, _) = LbcStreamSession::verify_lbc_slice_with_scratch_cb(
        &b.encode(),
        &mut scratch,
        VerifyOptions::default(),
        |_, _, _, idx| order.push(idx),
    )
    .unwrap();
    assert_eq!(order, [3, 2, 1, 0]);
    assert!(analysis.decl_uses_any_axiom(ConstId(0)));

    let back_edge = b.arena.mk_const(ConstId(0), &[]);
    let ConstantInfo::Def(def) = &mut b.decls[1] else { unreachable!() };
    def.value = b.arena.mk_lam(x, p, back_edge, lbc_isa::BinderInfo::Default);
    assert!(matches!(
        verify_bundle(&mut b, VerifyOptions::default()),
        Err(KernelError::ForwardOrSelfRef { decl: ConstId(1), target: ConstId(0) })
    ));
}
