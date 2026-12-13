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
