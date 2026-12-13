use lbc_isa::bytecode::{CodeBuilder, Op};
use lbc_isa::decl::{
    AxiomVal, ConstantHeader, ConstructorVal, DefinitionVal, InductiveVal, QuotKind, QuotVal,
    RecursorRule, RecursorVal, TheoremVal,
};
use lbc_isa::{
    BinderInfo, Bundle, CodeOffset, ConstId, ConstantInfo, DefinitionSafety, LevelId,
    ReducibilityHints,
};
use lbc_kernel::{KernelError, LbcStreamSession, StreamLbcError, VerifyOptions, verify_bundle};

fn mk_prop_and_type(b: &mut Bundle) -> (lbc_isa::ExprId, lbc_isa::ExprId) {
    let z = b.arena.lvl_zero();
    let one = b.arena.lvl_succ(z);
    let prop = b.arena.mk_sort(z);
    let type0 = b.arena.mk_sort(one);
    (prop, type0)
}

#[test]
fn rejects_type_mismatch_in_theorem() {
    let mut b = Bundle::new();
    let (prop, _) = mk_prop_and_type(&mut b);
    // `axiom P : Prop`, `axiom Q : Prop`, `axiom hp : P`, forged `theorem bad : Q := hp`
    let p_id = ConstId(0);
    let q_id = ConstId(1);
    let hp_id = ConstId(2);
    let p_c = b.arena.mk_const(p_id, &[]);
    let q_c = b.arena.mk_const(q_id, &[]);
    let hp_c = b.arena.mk_const(hp_id, &[]);

    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: p_id,
            name: b.arena.mk_name_path("P"),
            level_params: vec![],
            ty: prop,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: q_id,
            name: b.arena.mk_name_path("Q"),
            level_params: vec![],
            ty: prop,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: hp_id,
            name: b.arena.mk_name_path("hp"),
            level_params: vec![],
            ty: p_c,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Thm(TheoremVal {
        header: ConstantHeader {
            id: ConstId(3),
            name: b.arena.mk_name_path("forged_q"),
            level_params: vec![],
            ty: q_c,
        },
        value: hp_c,
    }));

    let err = verify_bundle(&mut b, VerifyOptions::default()).unwrap_err();
    assert!(matches!(err, KernelError::TypeMismatch { .. }), "got {err:?}");
}

#[test]
fn rejects_non_strictly_positive_inductive() {
    // `inductive Bad : Type | mk : (Bad -> Bad) -> Bad` (negative occurrence of Bad!)
    let mut b = Bundle::new();
    let (_, type0) = mk_prop_and_type(&mut b);
    let bad_id = ConstId(0);
    let mk_id = ConstId(1);
    let bad_c = b.arena.mk_const(bad_id, &[]);
    let x = b.arena.mk_name_path("x");
    let bad_to_bad = b.arena.mk_pi(x, bad_c, bad_c, BinderInfo::Default);
    let mk_ty = b.arena.mk_pi(x, bad_to_bad, bad_c, BinderInfo::Default);

    b.decls.push(ConstantInfo::Induct(InductiveVal {
        header: ConstantHeader {
            id: bad_id,
            name: b.arena.mk_name_path("Bad"),
            level_params: vec![],
            ty: type0,
        },
        num_params: 0,
        num_indices: 0,
        all: vec![bad_id],
        ctors: vec![mk_id],
        num_nested: 0,
        is_rec: true,
        is_unsafe: false,
        is_reflexive: false,
    }));
    b.decls.push(ConstantInfo::Ctor(ConstructorVal {
        header: ConstantHeader {
            id: mk_id,
            name: b.arena.mk_name_path("Bad.mk"),
            level_params: vec![],
            ty: mk_ty,
        },
        induct: bad_id,
        cidx: 0,
        num_params: 0,
        num_fields: 1,
        is_unsafe: false,
    }));

    let err = verify_bundle(&mut b, VerifyOptions::default()).unwrap_err();
    assert!(matches!(err, KernelError::NonStrictlyPositive { .. }), "got {err:?}");
}

#[test]
fn rejects_universe_level_violation_girard_style() {
    // `inductive Box0 : Type 0 | mk : Type 0 -> Box0` (field has Type 0 : Type 1 > Type 0!)
    let mut b = Bundle::new();
    let (_, type0) = mk_prop_and_type(&mut b);
    let box_id = ConstId(0);
    let mk_id = ConstId(1);
    let box_c = b.arena.mk_const(box_id, &[]);
    let x = b.arena.mk_name_path("x");
    let mk_ty = b.arena.mk_pi(x, type0, box_c, BinderInfo::Default);

    b.decls.push(ConstantInfo::Induct(InductiveVal {
        header: ConstantHeader {
            id: box_id,
            name: b.arena.mk_name_path("Box0"),
            level_params: vec![],
            ty: type0,
        },
        num_params: 0,
        num_indices: 0,
        all: vec![box_id],
        ctors: vec![mk_id],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    }));
    b.decls.push(ConstantInfo::Ctor(ConstructorVal {
        header: ConstantHeader {
            id: mk_id,
            name: b.arena.mk_name_path("Box0.mk"),
            level_params: vec![],
            ty: mk_ty,
        },
        induct: box_id,
        cidx: 0,
        num_params: 0,
        num_fields: 1,
        is_unsafe: false,
    }));

    let err = verify_bundle(&mut b, VerifyOptions::default()).unwrap_err();
    assert!(matches!(err, KernelError::InvalidInductive { .. }), "got {err:?}");
}

#[test]
fn rejects_illegal_prop_large_elimination_on_two_ctor_prop() {
    // `inductive TwoProp : Prop | left | right` with forged `TwoProp.rec` eliminating into `Type 0`!
    let mut b = Bundle::new();
    let (prop, type0) = mk_prop_and_type(&mut b);
    let ind_id = ConstId(0);
    let c0_id = ConstId(1);
    let c1_id = ConstId(2);
    let rec_id = ConstId(3);
    let ind_c = b.arena.mk_const(ind_id, &[]);
    let m_n = b.arena.mk_name_path("motive");
    let x_n = b.arena.mk_name_path("x");

    // motive : TwoProp -> Type 0
    let motive_ty = b.arena.mk_pi(x_n, ind_c, type0, BinderInfo::Default);
    let c0_c = b.arena.mk_const(c0_id, &[]);
    let c1_c = b.arena.mk_const(c1_id, &[]);
    let b0 = b.arena.mk_bvar(0);
    let b1 = b.arena.mk_bvar(1);
    let b3 = b.arena.mk_bvar(3);
    // `∀ (motive : TwoProp → Type 0), motive left → motive right → ∀ (t : TwoProp), motive t`
    let res = b.arena.mk_app(b3, b0);
    let pi_t = b.arena.mk_pi(x_n, ind_c, res, BinderInfo::Default);
    let m_c1 = b.arena.mk_app(b1, c1_c);
    let pi_r = b.arena.mk_pi(x_n, m_c1, pi_t, BinderInfo::Default);
    let m_c0 = b.arena.mk_app(b0, c0_c);
    let pi_l = b.arena.mk_pi(x_n, m_c0, pi_r, BinderInfo::Default);
    let rec_ty = b.arena.mk_pi(m_n, motive_ty, pi_l, BinderInfo::Default);

    // Dummy RHSs returning minor premises.
    let r0_in = b.arena.mk_lam(x_n, m_c1, b1, BinderInfo::Default);
    let r0_mid = b.arena.mk_lam(x_n, m_c0, r0_in, BinderInfo::Default);
    let rhs0 = b.arena.mk_lam(m_n, motive_ty, r0_mid, BinderInfo::Default);
    let r1_in = b.arena.mk_lam(x_n, m_c1, b0, BinderInfo::Default);
    let r1_mid = b.arena.mk_lam(x_n, m_c0, r1_in, BinderInfo::Default);
    let rhs1 = b.arena.mk_lam(m_n, motive_ty, r1_mid, BinderInfo::Default);

    b.decls.push(ConstantInfo::Induct(InductiveVal {
        header: ConstantHeader {
            id: ind_id,
            name: b.arena.mk_name_path("TwoProp"),
            level_params: vec![],
            ty: prop,
        },
        num_params: 0,
        num_indices: 0,
        all: vec![ind_id],
        ctors: vec![c0_id, c1_id],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    }));
    b.decls.push(ConstantInfo::Ctor(ConstructorVal {
        header: ConstantHeader {
            id: c0_id,
            name: b.arena.mk_name_path("TwoProp.left"),
            level_params: vec![],
            ty: ind_c,
        },
        induct: ind_id,
        cidx: 0,
        num_params: 0,
        num_fields: 0,
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Ctor(ConstructorVal {
        header: ConstantHeader {
            id: c1_id,
            name: b.arena.mk_name_path("TwoProp.right"),
            level_params: vec![],
            ty: ind_c,
        },
        induct: ind_id,
        cidx: 1,
        num_params: 0,
        num_fields: 0,
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Rec(RecursorVal {
        header: ConstantHeader {
            id: rec_id,
            name: b.arena.mk_name_path("TwoProp.rec"),
            level_params: vec![],
            ty: rec_ty,
        },
        all: vec![ind_id],
        num_params: 0,
        num_indices: 0,
        num_motives: 1,
        num_minors: 2,
        rules: vec![
            RecursorRule {
                ctor: c0_id,
                nfields: 0,
                rhs: rhs0,
                rhs_code: CodeOffset::NONE,
            },
            RecursorRule {
                ctor: c1_id,
                nfields: 0,
                rhs: rhs1,
                rhs_code: CodeOffset::NONE,
            },
        ],
        k: false,
        is_unsafe: false,
    }));

    let err = verify_bundle(&mut b, VerifyOptions::default()).unwrap_err();
    assert!(
        matches!(err, KernelError::PropEliminationForbidden { .. }),
        "got {err:?}"
    );
}

#[test]
fn rejects_safe_def_depending_on_unsafe_axiom() {
    let mut b = Bundle::new();
    let (_, type0) = mk_prop_and_type(&mut b);
    let ax_id = ConstId(0);
    let ax_c = b.arena.mk_const(ax_id, &[]);
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: ax_id,
            name: b.arena.mk_name_path("unsafeAx"),
            level_params: vec![],
            ty: type0,
        },
        is_unsafe: true,
    }));
    b.decls.push(ConstantInfo::Def(DefinitionVal {
        header: ConstantHeader {
            id: ConstId(1),
            name: b.arena.mk_name_path("safeWrapper"),
            level_params: vec![],
            ty: type0,
        },
        value: ax_c,
        code: CodeOffset::NONE,
        hints: ReducibilityHints::Regular(1),
        safety: DefinitionSafety::Safe,
    }));

    let err = verify_bundle(&mut b, VerifyOptions::default()).unwrap_err();
    assert!(matches!(err, KernelError::UnsafeDependency { .. }), "got {err:?}");
}

#[test]
fn rejects_illegal_proj_of_non_prop_from_prop_struct() {
    // `inductive Nonempty (A : Type 0) : Prop | intro (a : A)`
    // Forged `def extract (A : Type 0) (h : Nonempty A) : A := Nonempty.0 h`
    let mut b = Bundle::new();
    let (prop, type0) = mk_prop_and_type(&mut b);
    let ne_id = ConstId(0);
    let intro_id = ConstId(1);
    let a_n = b.arena.mk_name_path("A");
    let h_n = b.arena.mk_name_path("h");
    let b0 = b.arena.mk_bvar(0);
    let b1 = b.arena.mk_bvar(1);

    let ne_c = b.arena.mk_const(ne_id, &[]);
    let ne_ty = b.arena.mk_pi(a_n, type0, prop, BinderInfo::Default);
    let ne_a = b.arena.mk_app(ne_c, b0);
    let ne_a_1 = b.arena.mk_app(ne_c, b1);
    let intro_inner = b.arena.mk_pi(h_n, b0, ne_a_1, BinderInfo::Default);
    let intro_ty = b.arena.mk_pi(a_n, type0, intro_inner, BinderInfo::Default);

    let extract_inner = b.arena.mk_pi(h_n, ne_a, b1, BinderInfo::Default);
    let extract_ty = b.arena.mk_pi(a_n, type0, extract_inner, BinderInfo::Default);
    let bad_proj = b.arena.mk_proj(ne_id, 0, b0);
    let extract_val_inner = b.arena.mk_lam(h_n, ne_a, bad_proj, BinderInfo::Default);
    let extract_val = b.arena.mk_lam(a_n, type0, extract_val_inner, BinderInfo::Default);

    b.decls.push(ConstantInfo::Induct(InductiveVal {
        header: ConstantHeader {
            id: ne_id,
            name: b.arena.mk_name_path("Nonempty"),
            level_params: vec![],
            ty: ne_ty,
        },
        num_params: 1,
        num_indices: 0,
        all: vec![ne_id],
        ctors: vec![intro_id],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    }));
    b.decls.push(ConstantInfo::Ctor(ConstructorVal {
        header: ConstantHeader {
            id: intro_id,
            name: b.arena.mk_name_path("Nonempty.intro"),
            level_params: vec![],
            ty: intro_ty,
        },
        induct: ne_id,
        cidx: 0,
        num_params: 1,
        num_fields: 1,
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Def(DefinitionVal {
        header: ConstantHeader {
            id: ConstId(2),
            name: b.arena.mk_name_path("extract"),
            level_params: vec![],
            ty: extract_ty,
        },
        value: extract_val,
        code: CodeOffset::NONE,
        hints: ReducibilityHints::Regular(1),
        safety: DefinitionSafety::Safe,
    }));

    let err = verify_bundle(&mut b, VerifyOptions::default()).unwrap_err();
    assert!(
        matches!(err, KernelError::PropEliminationForbidden { .. }),
        "got {err:?}"
    );
}

#[test]
fn rejects_duplicate_level_param() {
    let mut b = Bundle::new();
    let (_, type0) = mk_prop_and_type(&mut b);
    let u = b.arena.mk_name_path("u");
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: ConstId(0),
            name: b.arena.mk_name_path("dupLvl"),
            level_params: vec![u, u],
            ty: type0,
        },
        is_unsafe: false,
    }));
    let err = verify_bundle(&mut b, VerifyOptions::default()).unwrap_err();
    assert!(matches!(err, KernelError::DuplicateLevelParam(_)), "got {err:?}");
}

#[test]
fn rejects_non_prop_theorem() {
    let mut b = Bundle::new();
    let (_, type0) = mk_prop_and_type(&mut b);
    let p_id = ConstId(0);
    let x_id = ConstId(1);
    let p_c = b.arena.mk_const(p_id, &[]);
    let x_c = b.arena.mk_const(x_id, &[]);
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: p_id,
            name: b.arena.mk_name_path("MyType"),
            level_params: vec![],
            ty: type0,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: x_id,
            name: b.arena.mk_name_path("myVal"),
            level_params: vec![],
            ty: p_c,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Thm(TheoremVal {
        header: ConstantHeader {
            id: ConstId(2),
            name: b.arena.mk_name_path("badThmInType"),
            level_params: vec![],
            ty: p_c,
        },
        value: x_c,
    }));
    let err = verify_bundle(&mut b, VerifyOptions::default()).unwrap_err();
    assert!(matches!(err, KernelError::TypeMismatch { expected, .. } if expected == b.arena.mk_sort(LevelId(0))), "got {err:?}");
}

#[test]
fn rejects_self_referential_theorem() {
    // `theorem t : ∀ (P : Prop), P := t`
    let mut b = Bundle::new();
    let (prop, _) = mk_prop_and_type(&mut b);
    let t_id = ConstId(0);
    let p_n = b.arena.mk_name_path("P");
    let b0 = b.arena.mk_bvar(0);
    let ty = b.arena.mk_pi(p_n, prop, b0, BinderInfo::Default);
    let t_c = b.arena.mk_const(t_id, &[]);
    b.decls.push(ConstantInfo::Thm(TheoremVal {
        header: ConstantHeader {
            id: t_id,
            name: b.arena.mk_name_path("t"),
            level_params: vec![],
            ty,
        },
        value: t_c,
    }));
    let err = verify_bundle(&mut b, VerifyOptions::default()).unwrap_err();
    assert!(
        matches!(err, KernelError::ForwardOrSelfRef { decl, target } if decl == t_id && target == t_id),
        "got {err:?}"
    );
}

#[test]
fn rejects_orphan_constructor_not_in_parent_ctors() {
    // `inductive Empty0 : Prop` with `ctors = []`, plus orphan `ctor Empty0.fake : Empty0`,
    // plus `theorem bad : Empty0 := Empty0.fake`
    let mut b = Bundle::new();
    let (prop, _) = mk_prop_and_type(&mut b);
    let ind_id = ConstId(0);
    let fake_id = ConstId(1);
    let thm_id = ConstId(2);
    let ind_c = b.arena.mk_const(ind_id, &[]);
    let fake_c = b.arena.mk_const(fake_id, &[]);

    b.decls.push(ConstantInfo::Induct(InductiveVal {
        header: ConstantHeader {
            id: ind_id,
            name: b.arena.mk_name_path("Empty0"),
            level_params: vec![],
            ty: prop,
        },
        num_params: 0,
        num_indices: 0,
        all: vec![ind_id],
        ctors: vec![],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    }));
    b.decls.push(ConstantInfo::Ctor(ConstructorVal {
        header: ConstantHeader {
            id: fake_id,
            name: b.arena.mk_name_path("Empty0.fake"),
            level_params: vec![],
            ty: ind_c,
        },
        induct: ind_id,
        cidx: 0,
        num_params: 0,
        num_fields: 0,
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Thm(TheoremVal {
        header: ConstantHeader {
            id: thm_id,
            name: b.arena.mk_name_path("bad"),
            level_params: vec![],
            ty: ind_c,
        },
        value: fake_c,
    }));

    let err = verify_bundle(&mut b, VerifyOptions::default()).unwrap_err();
    assert!(
        matches!(
            err,
            KernelError::InvalidConstructor { .. } | KernelError::InvalidInductive { .. }
        ),
        "got {err:?}"
    );
}

#[test]
fn rejects_fake_quot_type() {
    // `QuotVal` with `QuotKind::Type`, 1 level param, but bogus type `Prop`
    let mut b = Bundle::new();
    let (prop, _) = mk_prop_and_type(&mut b);
    let u = b.arena.mk_name_path("u");
    b.decls.push(ConstantInfo::Quot(QuotVal {
        header: ConstantHeader {
            id: ConstId(0),
            name: b.arena.mk_name_path("Quot"),
            level_params: vec![u],
            ty: prop,
        },
        kind: QuotKind::Type,
    }));
    let err = verify_bundle(&mut b, VerifyOptions::default()).unwrap_err();
    assert!(matches!(err, KernelError::InvalidQuot { .. }), "got {err:?}");
}

#[test]
fn rejects_recursor_with_empty_rules_for_one_ctor_inductive() {
    let mut b = Bundle::new();
    let (_, type0) = mk_prop_and_type(&mut b);
    let ind_id = ConstId(0);
    let mk_id = ConstId(1);
    let rec_id = ConstId(2);
    let ind_c = b.arena.mk_const(ind_id, &[]);
    let mk_c = b.arena.mk_const(mk_id, &[]);
    let m_n = b.arena.mk_name_path("motive");
    let x_n = b.arena.mk_name_path("x");
    let b0 = b.arena.mk_bvar(0);
    let b2 = b.arena.mk_bvar(2);

    // motive : One -> Type 0
    let motive_ty = b.arena.mk_pi(x_n, ind_c, type0, BinderInfo::Default);
    let m_mk = b.arena.mk_app(b0, mk_c);
    let m_x = b.arena.mk_app(b2, b0);
    let pi_x = b.arena.mk_pi(x_n, ind_c, m_x, BinderInfo::Default);
    let pi_minor = b.arena.mk_pi(x_n, m_mk, pi_x, BinderInfo::Default);
    let rec_ty = b.arena.mk_pi(m_n, motive_ty, pi_minor, BinderInfo::Default);

    b.decls.push(ConstantInfo::Induct(InductiveVal {
        header: ConstantHeader {
            id: ind_id,
            name: b.arena.mk_name_path("One"),
            level_params: vec![],
            ty: type0,
        },
        num_params: 0,
        num_indices: 0,
        all: vec![ind_id],
        ctors: vec![mk_id],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    }));
    b.decls.push(ConstantInfo::Ctor(ConstructorVal {
        header: ConstantHeader {
            id: mk_id,
            name: b.arena.mk_name_path("One.mk"),
            level_params: vec![],
            ty: ind_c,
        },
        induct: ind_id,
        cidx: 0,
        num_params: 0,
        num_fields: 0,
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Rec(RecursorVal {
        header: ConstantHeader {
            id: rec_id,
            name: b.arena.mk_name_path("One.rec"),
            level_params: vec![],
            ty: rec_ty,
        },
        all: vec![ind_id],
        num_params: 0,
        num_indices: 0,
        num_motives: 1,
        num_minors: 1,
        rules: vec![],
        k: false,
        is_unsafe: false,
    }));

    let err = verify_bundle(&mut b, VerifyOptions::default()).unwrap_err();
    assert!(matches!(err, KernelError::InvalidRecursor { .. }), "got {err:?}");
}

#[test]
fn rejects_safe_theorem_depending_on_partial_def() {
    // `axiom P : Prop`, `partial def loopP : P := loopP`, `theorem safeT : P := loopP`
    let mut b = Bundle::new();
    let (prop, _) = mk_prop_and_type(&mut b);
    let p_id = ConstId(0);
    let partial_id = ConstId(1);
    let thm_id = ConstId(2);
    let p_c = b.arena.mk_const(p_id, &[]);
    let partial_c = b.arena.mk_const(partial_id, &[]);

    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: p_id,
            name: b.arena.mk_name_path("P"),
            level_params: vec![],
            ty: prop,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Def(DefinitionVal {
        header: ConstantHeader {
            id: partial_id,
            name: b.arena.mk_name_path("loopP"),
            level_params: vec![],
            ty: p_c,
        },
        value: partial_c,
        code: CodeOffset::NONE,
        hints: ReducibilityHints::Opaque,
        safety: DefinitionSafety::Partial,
    }));
    b.decls.push(ConstantInfo::Thm(TheoremVal {
        header: ConstantHeader {
            id: thm_id,
            name: b.arena.mk_name_path("safeT"),
            level_params: vec![],
            ty: p_c,
        },
        value: partial_c,
    }));

    let err = verify_bundle(&mut b, VerifyOptions::default()).unwrap_err();
    assert!(matches!(err, KernelError::UnsafeDependency { .. }), "got {err:?}");
}

#[test]
fn rejects_inductive_with_empty_all() {
    let mut b = Bundle::new();
    let (prop, _) = mk_prop_and_type(&mut b);
    b.decls.push(ConstantInfo::Induct(InductiveVal {
        header: ConstantHeader {
            id: ConstId(0),
            name: b.arena.mk_name_path("EmptyAll"),
            level_params: vec![],
            ty: prop,
        },
        num_params: 0,
        num_indices: 0,
        all: vec![],
        ctors: vec![],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    }));

    let err = verify_bundle(&mut b, VerifyOptions::default()).unwrap_err();
    assert!(matches!(err, KernelError::InvalidInductive { .. }), "got {err:?}");
}

#[test]
fn rejects_tampered_bytecode_on_def() {
    // `axiom A : Prop`, `axiom B : Prop`, `axiom b : B`,
    // `def c : Prop := A` with forged bytecode returning `B`, `theorem t : c := b`.
    // TCB must ignore untrusted bytecode and recompile `c` from its AST (`A`), rejecting `t`!
    let mut b = Bundle::new();
    let (prop, _) = mk_prop_and_type(&mut b);
    let a_id = ConstId(0);
    let b_id = ConstId(1);
    let bv_id = ConstId(2);
    let c_id = ConstId(3);
    let t_id = ConstId(4);
    let a_c = b.arena.mk_const(a_id, &[]);
    let b_c = b.arena.mk_const(b_id, &[]);
    let bv_c = b.arena.mk_const(bv_id, &[]);
    let c_c = b.arena.mk_const(c_id, &[]);

    let mut cb = CodeBuilder::new();
    let forged_entry = cb.pos();
    cb.emit(Op::Const, b_id.0);
    cb.emit_word(b_c.0);
    cb.emit(Op::Return, 0);
    b.code = cb.words;

    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: a_id,
            name: b.arena.mk_name_path("A"),
            level_params: vec![],
            ty: prop,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: b_id,
            name: b.arena.mk_name_path("B"),
            level_params: vec![],
            ty: prop,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: bv_id,
            name: b.arena.mk_name_path("b"),
            level_params: vec![],
            ty: b_c,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Def(DefinitionVal {
        header: ConstantHeader {
            id: c_id,
            name: b.arena.mk_name_path("c"),
            level_params: vec![],
            ty: prop,
        },
        value: a_c,
        code: forged_entry,
        hints: ReducibilityHints::Abbrev,
        safety: DefinitionSafety::Safe,
    }));
    b.decls.push(ConstantInfo::Thm(TheoremVal {
        header: ConstantHeader {
            id: t_id,
            name: b.arena.mk_name_path("t"),
            level_params: vec![],
            ty: c_c,
        },
        value: bv_c,
    }));

    // Verify both serialized `.lbc` slice path and in-memory `verify_bundle` reject it.
    let encoded = b.encode();
    let stream_err = LbcStreamSession::verify_lbc_slice(&encoded, VerifyOptions::default()).unwrap_err();
    assert!(
        matches!(stream_err, StreamLbcError::Kernel(KernelError::TypeMismatch { .. })),
        "stream got {stream_err:?}"
    );
    let err = verify_bundle(&mut b, VerifyOptions::default()).unwrap_err();
    assert!(matches!(err, KernelError::TypeMismatch { .. }), "got {err:?}");
}

#[test]
fn rejects_free_var_in_theorem_value() {
    let mut b = Bundle::new();
    let (prop, _) = mk_prop_and_type(&mut b);
    let p_id = ConstId(0);
    let p_c = b.arena.mk_const(p_id, &[]);
    let fv = b.arena.mk_fvar(5);

    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: p_id,
            name: b.arena.mk_name_path("P"),
            level_params: vec![],
            ty: prop,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Thm(TheoremVal {
        header: ConstantHeader {
            id: ConstId(1),
            name: b.arena.mk_name_path("fvarThm"),
            level_params: vec![],
            ty: p_c,
        },
        value: fv,
    }));

    let err = verify_bundle(&mut b, VerifyOptions::default()).unwrap_err();
    assert!(matches!(err, KernelError::FreeVarInInput(ConstId(1))), "got {err:?}");
}

#[test]
fn rejects_loose_bvar_in_axiom_type() {
    let mut b = Bundle::new();
    let b0 = b.arena.mk_bvar(0);
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: ConstId(0),
            name: b.arena.mk_name_path("bvarAx"),
            level_params: vec![],
            ty: b0,
        },
        is_unsafe: false,
    }));

    let err = verify_bundle(&mut b, VerifyOptions::default()).unwrap_err();
    assert!(matches!(err, KernelError::LooseBVarInInput(ConstId(0))), "got {err:?}");
}

#[test]
fn rejects_unbound_level_param_in_axiom() {
    let mut b = Bundle::new();
    let lp3 = b.arena.lvl_param(3);
    let sort_lp3 = b.arena.mk_sort(lp3);
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: ConstId(0),
            name: b.arena.mk_name_path("unboundLvlAx"),
            level_params: vec![],
            ty: sort_lp3,
        },
        is_unsafe: false,
    }));

    let err = verify_bundle(&mut b, VerifyOptions::default()).unwrap_err();
    assert!(matches!(err, KernelError::UnboundLevelParam(ConstId(0))), "got {err:?}");
}

#[test]
fn rejects_box_of_proof_prop_large_elimination() {
    // `inductive Box : Prop | mk (P : Prop) (h : P)`
    // Field `P` has type `Prop : Type 0` (NOT a Prop!), so `Box` is NOT a subsingleton;
    // eliminating `Box` into `Type 0` breaks proof irrelevance and must be forbidden.
    let mut b = Bundle::new();
    let (prop, type0) = mk_prop_and_type(&mut b);
    let box_id = ConstId(0);
    let mk_id = ConstId(1);
    let rec_id = ConstId(2);
    let box_c = b.arena.mk_const(box_id, &[]);
    let mk_c = b.arena.mk_const(mk_id, &[]);
    let p_n = b.arena.mk_name_path("P");
    let h_n = b.arena.mk_name_path("h");
    let m_n = b.arena.mk_name_path("motive");
    let x_n = b.arena.mk_name_path("x");
    let b0 = b.arena.mk_bvar(0);
    let b1 = b.arena.mk_bvar(1);
    let b2 = b.arena.mk_bvar(2);
    let b3 = b.arena.mk_bvar(3);

    // Box.mk : ∀ (P : Prop) (h : P), Box
    let mk_inner = b.arena.mk_pi(h_n, b0, box_c, BinderInfo::Default);
    let mk_ty = b.arena.mk_pi(p_n, prop, mk_inner, BinderInfo::Default);

    // Box.rec : ∀ (motive : Box → Type 0),
    //             (∀ (P : Prop) (h : P), motive (Box.mk P h)) →
    //             ∀ (x : Box), motive x
    let motive_ty = b.arena.mk_pi(x_n, box_c, type0, BinderInfo::Default);
    let mk_p = b.arena.mk_app(mk_c, b1);
    let mk_p_h = b.arena.mk_app(mk_p, b0);
    // under [motive(2), P(1), h(0)] -> motive (Box.mk P h)
    let m_mk_ph = b.arena.mk_app(b2, mk_p_h);
    let minor_inner = b.arena.mk_pi(h_n, b0, m_mk_ph, BinderInfo::Default);
    let minor_ty = b.arena.mk_pi(p_n, prop, minor_inner, BinderInfo::Default);
    // under [motive(2), minor(1), x(0)] -> motive x
    let m_x = b.arena.mk_app(b2, b0);
    let pi_x = b.arena.mk_pi(x_n, box_c, m_x, BinderInfo::Default);
    let pi_minor = b.arena.mk_pi(x_n, minor_ty, pi_x, BinderInfo::Default);
    let rec_ty = b.arena.mk_pi(m_n, motive_ty, pi_minor, BinderInfo::Default);

    // rule rhs: fun (motive : Box -> Type 0) (minor : minor_ty) (P : Prop) (h : P) => minor P h
    // under [motive(3), minor(2), P(1), h(0)]
    let minor_p = b.arena.mk_app(b2, b1);
    let minor_p_h = b.arena.mk_app(minor_p, b0);
    let r_h = b.arena.mk_lam(h_n, b0, minor_p_h, BinderInfo::Default);
    let r_p = b.arena.mk_lam(p_n, prop, r_h, BinderInfo::Default);
    let r_min = b.arena.mk_lam(x_n, minor_ty, r_p, BinderInfo::Default);
    let rhs = b.arena.mk_lam(m_n, motive_ty, r_min, BinderInfo::Default);
    let _ = b3;

    b.decls.push(ConstantInfo::Induct(InductiveVal {
        header: ConstantHeader {
            id: box_id,
            name: b.arena.mk_name_path("Box"),
            level_params: vec![],
            ty: prop,
        },
        num_params: 0,
        num_indices: 0,
        all: vec![box_id],
        ctors: vec![mk_id],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    }));
    b.decls.push(ConstantInfo::Ctor(ConstructorVal {
        header: ConstantHeader {
            id: mk_id,
            name: b.arena.mk_name_path("Box.mk"),
            level_params: vec![],
            ty: mk_ty,
        },
        induct: box_id,
        cidx: 0,
        num_params: 0,
        num_fields: 2,
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Rec(RecursorVal {
        header: ConstantHeader {
            id: rec_id,
            name: b.arena.mk_name_path("Box.rec"),
            level_params: vec![],
            ty: rec_ty,
        },
        all: vec![box_id],
        num_params: 0,
        num_indices: 0,
        num_motives: 1,
        num_minors: 1,
        rules: vec![RecursorRule {
            ctor: mk_id,
            nfields: 2,
            rhs,
            rhs_code: CodeOffset::NONE,
        }],
        k: false,
        is_unsafe: false,
    }));

    let err = verify_bundle(&mut b, VerifyOptions::default()).unwrap_err();
    assert!(
        matches!(err, KernelError::PropEliminationForbidden { .. }),
        "got {err:?}"
    );
}

#[test]
fn rejects_universe_polymorphic_two_ctor_large_elimination() {
    // `inductive S.{u} : Sort u | a | b`
    // Since `u` can specialize to `0` (`S.{0} : Prop` with 2 ctors), a recursor `S.rec.{v, u}`
    // with motive `S.{u} → Sort v` allows large elimination from `Prop` and must be rejected!
    let mut b = Bundle::new();
    let u_name = b.arena.mk_name_path("u");
    let v_name = b.arena.mk_name_path("v");
    let u0 = b.arena.lvl_param(0); // for S, S.a, S.b (`[u]`)
    let v_rec = b.arena.lvl_param(0); // for S.rec (`[v, u]`)
    let u_rec = b.arena.lvl_param(1);
    let sort_u = b.arena.mk_sort(u0);
    let sort_v = b.arena.mk_sort(v_rec);

    let ind_id = ConstId(0);
    let a_id = ConstId(1);
    let b_id = ConstId(2);
    let rec_id = ConstId(3);

    let s_u0 = b.arena.mk_const(ind_id, &[u0]);
    let s_urec = b.arena.mk_const(ind_id, &[u_rec]);
    let a_urec = b.arena.mk_const(a_id, &[u_rec]);
    let b_urec = b.arena.mk_const(b_id, &[u_rec]);

    let m_n = b.arena.mk_name_path("motive");
    let x_n = b.arena.mk_name_path("x");
    let b0 = b.arena.mk_bvar(0);
    let b1 = b.arena.mk_bvar(1);
    let b3 = b.arena.mk_bvar(3);

    let motive_ty = b.arena.mk_pi(x_n, s_urec, sort_v, BinderInfo::Default);
    let m_a = b.arena.mk_app(b0, a_urec);
    let m_b = b.arena.mk_app(b1, b_urec);
    let m_x = b.arena.mk_app(b3, b0);
    let pi_x = b.arena.mk_pi(x_n, s_urec, m_x, BinderInfo::Default);
    let pi_b = b.arena.mk_pi(x_n, m_b, pi_x, BinderInfo::Default);
    let pi_a = b.arena.mk_pi(x_n, m_a, pi_b, BinderInfo::Default);
    let rec_ty = b.arena.mk_pi(m_n, motive_ty, pi_a, BinderInfo::Default);

    let r0_in = b.arena.mk_lam(x_n, m_b, b1, BinderInfo::Default);
    let r0_mid = b.arena.mk_lam(x_n, m_a, r0_in, BinderInfo::Default);
    let rhs0 = b.arena.mk_lam(m_n, motive_ty, r0_mid, BinderInfo::Default);

    let r1_in = b.arena.mk_lam(x_n, m_b, b0, BinderInfo::Default);
    let r1_mid = b.arena.mk_lam(x_n, m_a, r1_in, BinderInfo::Default);
    let rhs1 = b.arena.mk_lam(m_n, motive_ty, r1_mid, BinderInfo::Default);

    b.decls.push(ConstantInfo::Induct(InductiveVal {
        header: ConstantHeader {
            id: ind_id,
            name: b.arena.mk_name_path("S"),
            level_params: vec![u_name],
            ty: sort_u,
        },
        num_params: 0,
        num_indices: 0,
        all: vec![ind_id],
        ctors: vec![a_id, b_id],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    }));
    b.decls.push(ConstantInfo::Ctor(ConstructorVal {
        header: ConstantHeader {
            id: a_id,
            name: b.arena.mk_name_path("S.a"),
            level_params: vec![u_name],
            ty: s_u0,
        },
        induct: ind_id,
        cidx: 0,
        num_params: 0,
        num_fields: 0,
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Ctor(ConstructorVal {
        header: ConstantHeader {
            id: b_id,
            name: b.arena.mk_name_path("S.b"),
            level_params: vec![u_name],
            ty: s_u0,
        },
        induct: ind_id,
        cidx: 1,
        num_params: 0,
        num_fields: 0,
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Rec(RecursorVal {
        header: ConstantHeader {
            id: rec_id,
            name: b.arena.mk_name_path("S.rec"),
            level_params: vec![v_name, u_name],
            ty: rec_ty,
        },
        all: vec![ind_id],
        num_params: 0,
        num_indices: 0,
        num_motives: 1,
        num_minors: 2,
        rules: vec![
            RecursorRule {
                ctor: a_id,
                nfields: 0,
                rhs: rhs0,
                rhs_code: CodeOffset::NONE,
            },
            RecursorRule {
                ctor: b_id,
                nfields: 0,
                rhs: rhs1,
                rhs_code: CodeOffset::NONE,
            },
        ],
        k: false,
        is_unsafe: false,
    }));

    let err = verify_bundle(&mut b, VerifyOptions::default()).unwrap_err();
    assert!(
        matches!(err, KernelError::PropEliminationForbidden { .. }),
        "got {err:?}"
    );
}

#[test]
fn rejects_forged_nat_inductive_for_nat_literal() {
    // Forged `inductive Nat : Prop` (0 ctors!) + `theorem bad : Nat := 0`
    let mut b = Bundle::new();
    let (prop, _) = mk_prop_and_type(&mut b);
    let nat_id = ConstId(0);
    let nat_c = b.arena.mk_const(nat_id, &[]);
    let lit0 = b.arena.mk_lit_nat(lbc_isa::BigNat::ZERO);

    b.decls.push(ConstantInfo::Induct(InductiveVal {
        header: ConstantHeader {
            id: nat_id,
            name: b.arena.mk_name_path("Nat"),
            level_params: vec![],
            ty: prop,
        },
        num_params: 0,
        num_indices: 0,
        all: vec![nat_id],
        ctors: vec![],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    }));
    b.decls.push(ConstantInfo::Thm(TheoremVal {
        header: ConstantHeader {
            id: ConstId(1),
            name: b.arena.mk_name_path("badNatLit"),
            level_params: vec![],
            ty: nat_c,
        },
        value: lit0,
    }));

    let err = verify_bundle(&mut b, VerifyOptions::default()).unwrap_err();
    assert!(
        matches!(
            err,
            KernelError::MissingWellKnown(_) | KernelError::TypeMismatch { .. }
        ),
        "got {err:?}"
    );
}

#[test]
fn rejects_recursor_with_zero_motives() {
    let mut b = Bundle::new();
    let (_, type0) = mk_prop_and_type(&mut b);
    let ind_id = ConstId(0);
    let mk_id = ConstId(1);
    let rec_id = ConstId(2);
    let ind_c = b.arena.mk_const(ind_id, &[]);
    let x_n = b.arena.mk_name_path("x");
    let rec_ty = b.arena.mk_pi(x_n, ind_c, ind_c, BinderInfo::Default);
    let rhs = b.arena.mk_const(mk_id, &[]);

    b.decls.push(ConstantInfo::Induct(InductiveVal {
        header: ConstantHeader {
            id: ind_id,
            name: b.arena.mk_name_path("Unit1"),
            level_params: vec![],
            ty: type0,
        },
        num_params: 0,
        num_indices: 0,
        all: vec![ind_id],
        ctors: vec![mk_id],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    }));
    b.decls.push(ConstantInfo::Ctor(ConstructorVal {
        header: ConstantHeader {
            id: mk_id,
            name: b.arena.mk_name_path("Unit1.mk"),
            level_params: vec![],
            ty: ind_c,
        },
        induct: ind_id,
        cidx: 0,
        num_params: 0,
        num_fields: 0,
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Rec(RecursorVal {
        header: ConstantHeader {
            id: rec_id,
            name: b.arena.mk_name_path("Unit1.rec"),
            level_params: vec![],
            ty: rec_ty,
        },
        all: vec![ind_id],
        num_params: 0,
        num_indices: 0,
        num_motives: 0,
        num_minors: 0,
        rules: vec![RecursorRule {
            ctor: mk_id,
            nfields: 0,
            rhs,
            rhs_code: CodeOffset::NONE,
        }],
        k: false,
        is_unsafe: false,
    }));

    let err = verify_bundle(&mut b, VerifyOptions::default()).unwrap_err();
    assert!(matches!(err, KernelError::InvalidRecursor { .. }), "got {err:?}");
}

#[test]
fn accepts_unit_like_structure_eta() {
    // Positive soundness/completeness test:
    // `inductive U : Type | mk`, `axiom x : U`, `axiom P : U → Prop`, `axiom h : P U.mk`,
    // `theorem q : P x := h` — valid via unit-like structure eta (`x ≡ U.mk`)!
    let mut b = Bundle::new();
    let (prop, type0) = mk_prop_and_type(&mut b);
    let u_id = ConstId(0);
    let mk_id = ConstId(1);
    let x_id = ConstId(2);
    let p_id = ConstId(3);
    let h_id = ConstId(4);
    let q_id = ConstId(5);
    let u_c = b.arena.mk_const(u_id, &[]);
    let mk_c = b.arena.mk_const(mk_id, &[]);
    let x_c = b.arena.mk_const(x_id, &[]);
    let p_c = b.arena.mk_const(p_id, &[]);
    let h_c = b.arena.mk_const(h_id, &[]);
    let a_n = b.arena.mk_name_path("a");
    let u_to_prop = b.arena.mk_pi(a_n, u_c, prop, BinderInfo::Default);
    let p_mk = b.arena.mk_app(p_c, mk_c);
    let p_x = b.arena.mk_app(p_c, x_c);

    b.decls.push(ConstantInfo::Induct(InductiveVal {
        header: ConstantHeader {
            id: u_id,
            name: b.arena.mk_name_path("U"),
            level_params: vec![],
            ty: type0,
        },
        num_params: 0,
        num_indices: 0,
        all: vec![u_id],
        ctors: vec![mk_id],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    }));
    b.decls.push(ConstantInfo::Ctor(ConstructorVal {
        header: ConstantHeader {
            id: mk_id,
            name: b.arena.mk_name_path("U.mk"),
            level_params: vec![],
            ty: u_c,
        },
        induct: u_id,
        cidx: 0,
        num_params: 0,
        num_fields: 0,
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: x_id,
            name: b.arena.mk_name_path("x"),
            level_params: vec![],
            ty: u_c,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: p_id,
            name: b.arena.mk_name_path("P"),
            level_params: vec![],
            ty: u_to_prop,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: h_id,
            name: b.arena.mk_name_path("h"),
            level_params: vec![],
            ty: p_mk,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Thm(TheoremVal {
        header: ConstantHeader {
            id: q_id,
            name: b.arena.mk_name_path("q"),
            level_params: vec![],
            ty: p_x,
        },
        value: h_c,
    }));

    let rep = verify_bundle(&mut b, VerifyOptions::default())
        .expect("unit-like structure eta theorem should verify");
    assert_eq!(rep.decls_verified, 6);
}

#[test]
fn accepts_unit_like_defeq_between_two_non_ctor_terms() {
    // Mirrors Lean 4 `is_def_eq_unit_like` (needed by `PUnit.ext_iff`):
    // `inductive U : Type | mk`, `axiom x : U`, `axiom y : U`,
    // `axiom P : U → Prop`, `axiom h : P x`, `theorem q : P y := h`.
    let mut b = Bundle::new();
    let (prop, type0) = mk_prop_and_type(&mut b);
    let u_id = ConstId(0);
    let mk_id = ConstId(1);
    let x_id = ConstId(2);
    let y_id = ConstId(3);
    let p_id = ConstId(4);
    let h_id = ConstId(5);
    let q_id = ConstId(6);
    let u_c = b.arena.mk_const(u_id, &[]);
    let x_c = b.arena.mk_const(x_id, &[]);
    let y_c = b.arena.mk_const(y_id, &[]);
    let p_c = b.arena.mk_const(p_id, &[]);
    let h_c = b.arena.mk_const(h_id, &[]);
    let a_n = b.arena.mk_name_path("a");
    let u_to_prop = b.arena.mk_pi(a_n, u_c, prop, BinderInfo::Default);
    let p_x = b.arena.mk_app(p_c, x_c);
    let p_y = b.arena.mk_app(p_c, y_c);

    b.decls.push(ConstantInfo::Induct(InductiveVal {
        header: ConstantHeader {
            id: u_id,
            name: b.arena.mk_name_path("U"),
            level_params: vec![],
            ty: type0,
        },
        num_params: 0,
        num_indices: 0,
        all: vec![u_id],
        ctors: vec![mk_id],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    }));
    b.decls.push(ConstantInfo::Ctor(ConstructorVal {
        header: ConstantHeader {
            id: mk_id,
            name: b.arena.mk_name_path("U.mk"),
            level_params: vec![],
            ty: u_c,
        },
        induct: u_id,
        cidx: 0,
        num_params: 0,
        num_fields: 0,
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: x_id,
            name: b.arena.mk_name_path("x"),
            level_params: vec![],
            ty: u_c,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: y_id,
            name: b.arena.mk_name_path("y"),
            level_params: vec![],
            ty: u_c,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: p_id,
            name: b.arena.mk_name_path("P"),
            level_params: vec![],
            ty: u_to_prop,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: h_id,
            name: b.arena.mk_name_path("h"),
            level_params: vec![],
            ty: p_x,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Thm(TheoremVal {
        header: ConstantHeader {
            id: q_id,
            name: b.arena.mk_name_path("q"),
            level_params: vec![],
            ty: p_y,
        },
        value: h_c,
    }));

    let rep = verify_bundle(&mut b, VerifyOptions::default())
        .expect("unit-like defeq between two non-ctor terms should verify");
    assert_eq!(rep.decls_verified, 7);
}

#[test]
fn rejects_unit_like_defeq_for_two_ctor_inductive() {
    // `inductive B : Type | t | f`, `axiom x y : B`, `axiom P : B → Prop`, `axiom h : P x`,
    // `theorem q : P y := h` MUST be rejected (2 ctors is NOT unit-like).
    let mut b = Bundle::new();
    let (prop, type0) = mk_prop_and_type(&mut b);
    let b_id = ConstId(0);
    let t_id = ConstId(1);
    let f_id = ConstId(2);
    let x_id = ConstId(3);
    let y_id = ConstId(4);
    let p_id = ConstId(5);
    let h_id = ConstId(6);
    let q_id = ConstId(7);
    let b_c = b.arena.mk_const(b_id, &[]);
    let x_c = b.arena.mk_const(x_id, &[]);
    let y_c = b.arena.mk_const(y_id, &[]);
    let p_c = b.arena.mk_const(p_id, &[]);
    let h_c = b.arena.mk_const(h_id, &[]);
    let a_n = b.arena.mk_name_path("a");
    let b_to_prop = b.arena.mk_pi(a_n, b_c, prop, BinderInfo::Default);
    let p_x = b.arena.mk_app(p_c, x_c);
    let p_y = b.arena.mk_app(p_c, y_c);

    b.decls.push(ConstantInfo::Induct(InductiveVal {
        header: ConstantHeader {
            id: b_id,
            name: b.arena.mk_name_path("B"),
            level_params: vec![],
            ty: type0,
        },
        num_params: 0,
        num_indices: 0,
        all: vec![b_id],
        ctors: vec![t_id, f_id],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    }));
    b.decls.push(ConstantInfo::Ctor(ConstructorVal {
        header: ConstantHeader {
            id: t_id,
            name: b.arena.mk_name_path("B.t"),
            level_params: vec![],
            ty: b_c,
        },
        induct: b_id,
        cidx: 0,
        num_params: 0,
        num_fields: 0,
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Ctor(ConstructorVal {
        header: ConstantHeader {
            id: f_id,
            name: b.arena.mk_name_path("B.f"),
            level_params: vec![],
            ty: b_c,
        },
        induct: b_id,
        cidx: 1,
        num_params: 0,
        num_fields: 0,
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: x_id,
            name: b.arena.mk_name_path("x"),
            level_params: vec![],
            ty: b_c,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: y_id,
            name: b.arena.mk_name_path("y"),
            level_params: vec![],
            ty: b_c,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: p_id,
            name: b.arena.mk_name_path("P"),
            level_params: vec![],
            ty: b_to_prop,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: h_id,
            name: b.arena.mk_name_path("h"),
            level_params: vec![],
            ty: p_x,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Thm(TheoremVal {
        header: ConstantHeader {
            id: q_id,
            name: b.arena.mk_name_path("q"),
            level_params: vec![],
            ty: p_y,
        },
        value: h_c,
    }));

    let err = verify_bundle(&mut b, VerifyOptions::default()).unwrap_err();
    assert!(matches!(err, KernelError::TypeMismatch { .. }), "got {err:?}");
}

#[test]
fn rejects_unit_like_defeq_for_one_field_structure() {
    // `inductive B : Type | t | f`, `inductive W : Type | mk : B → W` (1 ctor, 1 field),
    // `axiom x y : W`, `axiom P : W → Prop`, `axiom h : P x`, `theorem q : P y := h` MUST fail.
    let mut b = Bundle::new();
    let (prop, type0) = mk_prop_and_type(&mut b);
    let b_id = ConstId(0);
    let t_id = ConstId(1);
    let f_id = ConstId(2);
    let w_id = ConstId(3);
    let mk_id = ConstId(4);
    let x_id = ConstId(5);
    let y_id = ConstId(6);
    let p_id = ConstId(7);
    let h_id = ConstId(8);
    let q_id = ConstId(9);
    let b_c = b.arena.mk_const(b_id, &[]);
    let w_c = b.arena.mk_const(w_id, &[]);
    let x_c = b.arena.mk_const(x_id, &[]);
    let y_c = b.arena.mk_const(y_id, &[]);
    let p_c = b.arena.mk_const(p_id, &[]);
    let h_c = b.arena.mk_const(h_id, &[]);
    let a_n = b.arena.mk_name_path("a");
    let mk_ty = b.arena.mk_pi(a_n, b_c, w_c, BinderInfo::Default);
    let w_to_prop = b.arena.mk_pi(a_n, w_c, prop, BinderInfo::Default);
    let p_x = b.arena.mk_app(p_c, x_c);
    let p_y = b.arena.mk_app(p_c, y_c);

    b.decls.push(ConstantInfo::Induct(InductiveVal {
        header: ConstantHeader {
            id: b_id,
            name: b.arena.mk_name_path("B"),
            level_params: vec![],
            ty: type0,
        },
        num_params: 0,
        num_indices: 0,
        all: vec![b_id],
        ctors: vec![t_id, f_id],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    }));
    b.decls.push(ConstantInfo::Ctor(ConstructorVal {
        header: ConstantHeader {
            id: t_id,
            name: b.arena.mk_name_path("B.t"),
            level_params: vec![],
            ty: b_c,
        },
        induct: b_id,
        cidx: 0,
        num_params: 0,
        num_fields: 0,
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Ctor(ConstructorVal {
        header: ConstantHeader {
            id: f_id,
            name: b.arena.mk_name_path("B.f"),
            level_params: vec![],
            ty: b_c,
        },
        induct: b_id,
        cidx: 1,
        num_params: 0,
        num_fields: 0,
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Induct(InductiveVal {
        header: ConstantHeader {
            id: w_id,
            name: b.arena.mk_name_path("W"),
            level_params: vec![],
            ty: type0,
        },
        num_params: 0,
        num_indices: 0,
        all: vec![w_id],
        ctors: vec![mk_id],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    }));
    b.decls.push(ConstantInfo::Ctor(ConstructorVal {
        header: ConstantHeader {
            id: mk_id,
            name: b.arena.mk_name_path("W.mk"),
            level_params: vec![],
            ty: mk_ty,
        },
        induct: w_id,
        cidx: 0,
        num_params: 0,
        num_fields: 1,
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: x_id,
            name: b.arena.mk_name_path("x"),
            level_params: vec![],
            ty: w_c,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: y_id,
            name: b.arena.mk_name_path("y"),
            level_params: vec![],
            ty: w_c,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: p_id,
            name: b.arena.mk_name_path("P"),
            level_params: vec![],
            ty: w_to_prop,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: h_id,
            name: b.arena.mk_name_path("h"),
            level_params: vec![],
            ty: p_x,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Thm(TheoremVal {
        header: ConstantHeader {
            id: q_id,
            name: b.arena.mk_name_path("q"),
            level_params: vec![],
            ty: p_y,
        },
        value: h_c,
    }));

    let err = verify_bundle(&mut b, VerifyOptions::default()).unwrap_err();
    assert!(matches!(err, KernelError::TypeMismatch { .. }), "got {err:?}");
}

fn build_nat_mini_prelude(b: &mut Bundle) -> ConstId {
    let (_, type0) = mk_prop_and_type(b);
    let a_n = b.arena.mk_name_path("a");
    // 0: Nat, 1: Nat.zero, 2: Nat.succ
    let nat_id = ConstId(0);
    let nat_zero_id = ConstId(1);
    let nat_succ_id = ConstId(2);
    let nat_c = b.arena.mk_const(nat_id, &[]);
    let nat_to_nat = b.arena.mk_pi(a_n, nat_c, nat_c, BinderInfo::Default);
    b.decls.push(ConstantInfo::Induct(InductiveVal {
        header: ConstantHeader {
            id: nat_id,
            name: b.arena.mk_name_path("Nat"),
            level_params: vec![],
            ty: type0,
        },
        num_params: 0,
        num_indices: 0,
        all: vec![nat_id],
        ctors: vec![nat_zero_id, nat_succ_id],
        num_nested: 0,
        is_rec: true,
        is_unsafe: false,
        is_reflexive: false,
    }));
    b.decls.push(ConstantInfo::Ctor(ConstructorVal {
        header: ConstantHeader {
            id: nat_zero_id,
            name: b.arena.mk_name_path("Nat.zero"),
            level_params: vec![],
            ty: nat_c,
        },
        induct: nat_id,
        cidx: 0,
        num_params: 0,
        num_fields: 0,
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Ctor(ConstructorVal {
        header: ConstantHeader {
            id: nat_succ_id,
            name: b.arena.mk_name_path("Nat.succ"),
            level_params: vec![],
            ty: nat_to_nat,
        },
        induct: nat_id,
        cidx: 1,
        num_params: 0,
        num_fields: 1,
        is_unsafe: false,
    }));
    nat_id
}

struct NatFixture {
    bundle: Bundle,
    wk: lbc_vm::WellKnown,
    meta: lbc_isa::ConstMetaTable,
    scratch: lbc_kernel::KernelScratch,
}

impl NatFixture {
    fn new() -> Self {
        let mut bundle = Bundle::new();
        build_nat_mini_prelude(&mut bundle);
        verify_bundle(&mut bundle, VerifyOptions::default()).expect("Nat prelude must verify");
        let (wk, meta) = lbc_vm::WellKnown::resolve_with_meta(&bundle.arena, &bundle.decls);
        Self {
            bundle,
            wk,
            meta,
            scratch: lbc_kernel::KernelScratch::new(),
        }
    }

    fn checker(&mut self, fuel: u64) -> lbc_kernel::TypeChecker<'_, '_> {
        lbc_kernel::TypeChecker::new(
            &mut self.bundle.arena,
            &self.bundle.decls,
            &self.meta,
            &self.bundle.code,
            &self.wk,
            &mut self.scratch,
            VerifyOptions {
                fuel_per_decl: fuel,
                ..VerifyOptions::default()
            },
        )
    }
}

#[test]
fn duplicate_names_fail_before_any_bundle_callbacks_and_across_flushes() {
    let mut sess = LbcStreamSession::default();
    let name = sess.arena.mk_name_path("P");
    let zero = sess.arena.lvl_zero();
    let ty = sess.arena.mk_sort(zero);
    for i in 0..2 {
        sess.push_decl(ConstantInfo::Axiom(AxiomVal {
            header: ConstantHeader {
                id: ConstId(i),
                name,
                level_params: vec![],
                ty,
            },
            is_unsafe: false,
        }));
        if i == 0 {
            assert_eq!(sess.flush_verify().unwrap(), 1);
        }
    }
    assert!(matches!(
        sess.flush_verify(),
        Err(KernelError::DuplicateDeclaration(_))
    ));
    assert_eq!(sess.verified_up_to, 1);
    let mut b = Bundle::new();
    b.arena = sess.arena;
    b.decls = sess.decls;
    let mut callbacks = 0;
    let result = LbcStreamSession::verify_lbc_slice_with_scratch_cb(
        &b.encode(),
        &mut lbc_kernel::KernelScratch::new(),
        VerifyOptions::default(),
        |_, _, _, _| callbacks += 1,
    );
    assert!(matches!(
        result,
        Err(StreamLbcError::Kernel(KernelError::DuplicateDeclaration(_)))
    ));
    assert_eq!(callbacks, 0);
}

#[test]
fn an_omitted_recursor_does_not_free_its_name() {
    let mut b = Bundle::new();
    build_nat_mini_prelude(&mut b);
    let (prop, _) = mk_prop_and_type(&mut b);
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: ConstId(3),
            name: b.arena.mk_name_path("Nat.rec"),
            level_params: vec![],
            ty: prop,
        },
        is_unsafe: false,
    }));
    assert!(matches!(
        verify_bundle(&mut b, VerifyOptions::default()),
        Err(KernelError::DuplicateDeclaration(_))
    ));
}

#[test]
fn prop_projection_skips_only_independent_data_fields() {
    // Pack : Prop with fields (P : Prop) and either (h : Q) or (h : P).
    // Reading h is legal only if its type can be computed without projecting P.
    for dependent in [false, true] {
        let mut b = Bundle::new();
        let (prop, _) = mk_prop_and_type(&mut b);
        let q = b.arena.mk_const(ConstId(0), &[]);
        let pack = b.arena.mk_const(ConstId(1), &[]);
        let p = b.arena.mk_name_path("P");
        let h = b.arena.mk_name_path("h");
        let dom = if dependent { b.arena.mk_bvar(0) } else { q };
        let tail = b.arena.mk_pi(h, dom, pack, BinderInfo::Default);
        let ctor = b.arena.mk_pi(p, prop, tail, BinderInfo::Default);
        let mut header = |id, name, ty| ConstantHeader {
            id: ConstId(id),
            name: b.arena.mk_name_path(name),
            level_params: vec![],
            ty,
        };
        b.decls.push(ConstantInfo::Axiom(AxiomVal {
            header: header(0, "Q", prop),
            is_unsafe: false,
        }));
        b.decls.push(ConstantInfo::Induct(InductiveVal {
            header: header(1, "Pack", prop),
            num_params: 0,
            num_indices: 0,
            all: vec![ConstId(1)],
            ctors: vec![ConstId(2)],
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        }));
        b.decls.push(ConstantInfo::Ctor(ConstructorVal {
            header: header(2, "Pack.mk", ctor),
            induct: ConstId(1),
            cidx: 0,
            num_params: 0,
            num_fields: 2,
            is_unsafe: false,
        }));
        verify_bundle(&mut b, VerifyOptions::default()).unwrap();
        let (wk, meta) = lbc_vm::WellKnown::resolve_with_meta(&b.arena, &b.decls);
        let mut fixture = NatFixture {
            bundle: b,
            wk,
            meta,
            scratch: lbc_kernel::KernelScratch::new(),
        };
        let mut tc = fixture.checker(100_000);
        let x = tc.push_local(pack, None);
        let data = tc.arena.mk_proj(ConstId(1), 0, x);
        let proof = tc.arena.mk_proj(ConstId(1), 1, x);
        assert!(matches!(
            tc.infer_type_only(data),
            Err(KernelError::PropEliminationForbidden { .. })
        ));
        if dependent {
            assert!(matches!(
                tc.infer_type(proof),
                Err(KernelError::PropEliminationForbidden { .. })
            ));
        } else {
            assert_eq!(tc.infer_type(proof), Ok(q));
        }
    }
}

#[test]
fn deep_applications_preserve_checks_and_distinct_binders() {
    let mut fixture = NatFixture::new();
    let mut tc = fixture.checker(1_000_000);
    let nat = tc.arena.mk_const(tc.wk.nat.unwrap(), &[]);
    let x = tc.arena.mk_name_path("x");
    let fun = tc.arena.mk_pi(x, nat, nat, BinderInfo::Default);
    let f = tc.push_local(fun, None);
    let a = tc.push_local(nat, None);
    let alias = tc.push_local(nat, Some(a));
    let b = tc.push_local(nat, None);
    let (mut left, mut right, mut different, mut ill_typed) = (a, alias, b, nat);
    for _ in 0..4096 {
        left = tc.arena.mk_app(f, left);
        right = tc.arena.mk_app(f, right);
        different = tc.arena.mk_app(f, different);
        ill_typed = tc.arena.mk_app(f, ill_typed);
    }
    assert_eq!(tc.infer_type(left), Ok(nat));
    assert!(tc.is_def_eq(left, right).unwrap());
    assert!(!tc.is_def_eq(left, different).unwrap());
    let before = tc.lctx_len();
    let bad = tc.arena.mk_lam(x, nat, ill_typed, BinderInfo::Default);
    tc.infer_type_only(bad).unwrap();
    assert!(matches!(
        tc.infer_type(bad),
        Err(KernelError::TypeMismatch { .. })
    ));
    assert_eq!(tc.lctx_len(), before);

    let mut vars = [tc.arena.mk_bvar(0), tc.arena.mk_bvar(1)];
    for term in &mut vars {
        for _ in 0..2 {
            *term = tc.arena.mk_lam(x, nat, *term, BinderInfo::Default);
        }
    }
    assert!(!tc.is_def_eq(vars[0], vars[1]).unwrap());
    assert_eq!(tc.lctx_len(), before);
}

#[test]
fn shared_open_terms_are_typed_in_their_own_scope() {
    let mut fixture = NatFixture::new();
    let mut tc = fixture.checker(10_000);
    let nat = tc.arena.mk_const(tc.wk.nat.unwrap(), &[]);
    let zero = tc.arena.lvl_zero();
    let prop = tc.arena.mk_sort(zero);
    let x = tc.arena.mk_name_path("x");
    let var = tc.arena.mk_bvar(0);
    let nat_id = tc.arena.mk_lam(x, nat, var, BinderInfo::Default);
    let prop_id = tc.arena.mk_lam(x, prop, var, BinderInfo::Default);
    let nat_fn = tc.arena.mk_pi(x, nat, nat, BinderInfo::Default);
    let prop_fn = tc.arena.mk_pi(x, prop, prop, BinderInfo::Default);
    let tail = tc.arena.mk_pi(x, prop_fn, nat, BinderInfo::Default);
    let ty = tc.arena.mk_pi(x, nat_fn, tail, BinderInfo::Default);
    let f = tc.push_local(ty, None);
    let partial = tc.arena.mk_app(f, nat_id);
    let both = tc.arena.mk_app(partial, prop_id);
    assert_eq!(tc.infer_type(both), Ok(nat));
}

#[test]
fn comparing_long_tails_still_checks_every_prefix_argument() {
    let mut fixture = NatFixture::new();
    let mut tc = fixture.checker(1_000_000);
    let nat = tc.arena.mk_const(tc.wk.nat.unwrap(), &[]);
    let name = tc.arena.mk_name_path("x");
    let unary = tc.arena.mk_pi(name, nat, nat, BinderInfo::Default);
    let binary = tc.arena.mk_pi(name, nat, unary, BinderInfo::Default);
    let f = tc.push_local(binary, None);
    let x = tc.push_local(nat, None);
    let alias = tc.push_local(nat, Some(x));
    let y = tc.push_local(nat, None);
    let fx = tc.arena.mk_app(f, x);
    let fy = tc.arena.mk_app(f, y);
    let (mut a, mut b, mut c) = (x, alias, alias);
    for i in 0..2048 {
        a = tc.arena.mk_app(fx, a);
        b = tc.arena.mk_app(fx, b);
        c = tc.arena.mk_app(if i == 1 { fy } else { fx }, c);
    }
    assert!(tc.is_def_eq(a, b).unwrap());
    assert!(!tc.is_def_eq(a, c).unwrap());
}

#[test]
fn nat_offsets_preserve_the_base_and_residual_successors() {
    let mut fixture = NatFixture::new();
    let mut tc = fixture.checker(1_000_000);
    let nat = tc.arena.mk_const(tc.wk.nat.unwrap(), &[]);
    let succ = tc.arena.mk_const(tc.wk.nat_succ.unwrap(), &[]);
    let x = tc.push_local(nat, None);
    let y = tc.push_local(nat, None);
    let alias = tc.push_local(nat, Some(x));
    let (mut a, mut b, mut c) = (x, alias, y);
    for _ in 0..4096 {
        a = tc.arena.mk_app(succ, a);
        b = tc.arena.mk_app(succ, b);
        c = tc.arena.mk_app(succ, c);
    }
    assert!(tc.is_def_eq(a, b).unwrap());
    assert!(!tc.is_def_eq(a, c).unwrap());
    let extra = tc.arena.mk_app(succ, b);
    assert!(!tc.is_def_eq(extra, a).unwrap());
}

#[test]
fn nat_offsets_compare_literals_in_both_directions_without_truncation() {
    use lbc_isa::BigNat;
    let mut fixture = NatFixture::new();
    let mut tc = fixture.checker(1_000_000);
    let nat = tc.arena.mk_const(tc.wk.nat.unwrap(), &[]);
    let succ = tc.arena.mk_const(tc.wk.nat_succ.unwrap(), &[]);
    let zero = tc.arena.mk_const(tc.wk.nat_zero.unwrap(), &[]);
    let lit_zero = tc.arena.mk_lit_nat(BigNat::ZERO);
    assert!(tc.is_def_eq(lit_zero, zero).unwrap());

    // Keep the base behind a local let so the VM cannot fold the whole chain.
    let mut chain = tc.push_local(nat, Some(zero));
    for _ in 0..4096 {
        chain = tc.arena.mk_app(succ, chain);
    }
    let n = tc.arena.mk_lit_nat(BigNat::from_u64(4096));
    let less = tc.arena.mk_lit_nat(BigNat::from_u64(4095));
    let before = tc.arena.exprs.len();
    assert!(tc.is_def_eq(n, chain).unwrap());
    assert_eq!(
        tc.arena.exprs.len(),
        before,
        "interned predecessor literals"
    );
    assert!(!tc.is_def_eq(chain, less).unwrap());
    assert!(!tc.is_def_eq(lit_zero, chain).unwrap());

    let max = tc.arena.mk_lit_nat(BigNat::from_u64(u64::MAX));
    let alias = tc.push_local(nat, Some(max));
    let incremented = tc.arena.mk_app(succ, alias);
    let big = tc.arena.mk_lit_nat(BigNat::from_limbs(vec![0, 1]));
    assert!(tc.is_def_eq(incremented, big).unwrap());
    assert!(!tc.is_def_eq(incremented, lit_zero).unwrap());
}

#[test]
fn nat_offsets_charge_fuel_even_for_cached_successors() {
    let mut fixture = NatFixture::new();
    let mut tc = fixture.checker(1_000_000);
    let nat = tc.arena.mk_const(tc.wk.nat.unwrap(), &[]);
    let succ = tc.arena.mk_const(tc.wk.nat_succ.unwrap(), &[]);
    let mut a = tc.push_local(nat, None);
    let mut b = tc.push_local(nat, None);
    for _ in 0..32 {
        a = tc.arena.mk_app(succ, a);
        b = tc.arena.mk_app(succ, b);
        assert_eq!(tc.whnf_core(a).unwrap(), a);
        assert_eq!(tc.whnf_core(b).unwrap(), b);
    }
    // Reuse exactly the same local context and warmed WHNF cache.
    let mut tc = fixture.checker(8);
    assert!(matches!(
        tc.is_def_eq(a, b),
        Err(KernelError::Vm {
            err: lbc_vm::VmError::OutOfFuel,
            ..
        })
    ));
}

struct StringMiniPrelude {
    nat_id: ConstId,
    list_id: ConstId,
    list_nil_id: ConstId,
    list_cons_id: ConstId,
    char_id: ConstId,
    char_of_nat_id: ConstId,
    string_id: ConstId,
    string_mk_id: ConstId,
    string_of_list_id: ConstId,
    eq_id: ConstId,
    eq_refl_id: ConstId,
    next_id: u32,
}

#[derive(Copy, Clone, Eq, PartialEq)]
enum StringPreludeMode {
    Valid,
    ForgedOfListType,
    ForgedOfListLevelParam,
    ForgedListConsType,
    StuckOfList,
}

fn build_string_mini_prelude(b: &mut Bundle, mode: StringPreludeMode) -> StringMiniPrelude {
    let z = b.arena.lvl_zero();
    let one = b.arena.lvl_succ(z);
    let prop = b.arena.mk_sort(z);
    let type0 = b.arena.mk_sort(one);
    let u_name = b.arena.mk_name_path("u");
    let u0 = b.arena.lvl_param(0);
    let sort_u = b.arena.mk_sort(u0);
    let u0_succ = b.arena.lvl_succ(u0);
    let sort_u1 = b.arena.mk_sort(u0_succ);

    let a_n = b.arena.mk_name_path("a");
    let alpha_n = b.arena.mk_name_path("α");
    let h_n = b.arena.mk_name_path("h");
    let t_n = b.arena.mk_name_path("t");
    let b0 = b.arena.mk_bvar(0);
    let b1 = b.arena.mk_bvar(1);
    let b2 = b.arena.mk_bvar(2);

    let nat_id = build_nat_mini_prelude(b);
    let nat_c = b.arena.mk_const(nat_id, &[]);

    // 3: List.{u}, 4: List.nil.{u}, 5: List.cons.{u}
    let list_id = ConstId(3);
    let list_nil_id = ConstId(4);
    let list_cons_id = ConstId(5);
    let list_u = b.arena.mk_const(list_id, &[u0]);
    let list_ty = b.arena.mk_pi(alpha_n, sort_u1, sort_u1, BinderInfo::Default);
    let list_b0 = b.arena.mk_app(list_u, b0);
    let list_b1 = b.arena.mk_app(list_u, b1);
    let list_b2 = b.arena.mk_app(list_u, b2);
    let nil_ty = b.arena.mk_pi(alpha_n, sort_u1, list_b0, BinderInfo::Implicit);
    let cons_ty = if mode == StringPreludeMode::ForgedListConsType {
        // Swapped fields: `{α : Sort (u+1)} -> List.{u} α -> α -> List.{u} α`
        let cons_head = b.arena.mk_pi(h_n, b1, list_b2, BinderInfo::Default);
        let cons_tail = b.arena.mk_pi(t_n, list_b0, cons_head, BinderInfo::Default);
        b.arena.mk_pi(alpha_n, sort_u1, cons_tail, BinderInfo::Implicit)
    } else {
        let cons_tail = b.arena.mk_pi(t_n, list_b1, list_b2, BinderInfo::Default);
        let cons_head = b.arena.mk_pi(h_n, b0, cons_tail, BinderInfo::Default);
        b.arena.mk_pi(alpha_n, sort_u1, cons_head, BinderInfo::Implicit)
    };
    b.decls.push(ConstantInfo::Induct(InductiveVal {
        header: ConstantHeader {
            id: list_id,
            name: b.arena.mk_name_path("List"),
            level_params: vec![u_name],
            ty: list_ty,
        },
        num_params: 1,
        num_indices: 0,
        all: vec![list_id],
        ctors: vec![list_nil_id, list_cons_id],
        num_nested: 0,
        is_rec: true,
        is_unsafe: false,
        is_reflexive: false,
    }));
    b.decls.push(ConstantInfo::Ctor(ConstructorVal {
        header: ConstantHeader {
            id: list_nil_id,
            name: b.arena.mk_name_path("List.nil"),
            level_params: vec![u_name],
            ty: nil_ty,
        },
        induct: list_id,
        cidx: 0,
        num_params: 1,
        num_fields: 0,
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Ctor(ConstructorVal {
        header: ConstantHeader {
            id: list_cons_id,
            name: b.arena.mk_name_path("List.cons"),
            level_params: vec![u_name],
            ty: cons_ty,
        },
        induct: list_id,
        cidx: 1,
        num_params: 1,
        num_fields: 2,
        is_unsafe: false,
    }));

    // 6: Char, 7: Char.mk : Nat -> Char, 8: def Char.ofNat : Nat -> Char := Char.mk
    let char_id = ConstId(6);
    let char_mk_id = ConstId(7);
    let char_of_nat_id = ConstId(8);
    let char_c = b.arena.mk_const(char_id, &[]);
    let char_mk_c = b.arena.mk_const(char_mk_id, &[]);
    let nat_to_char = b.arena.mk_pi(a_n, nat_c, char_c, BinderInfo::Default);
    b.decls.push(ConstantInfo::Induct(InductiveVal {
        header: ConstantHeader {
            id: char_id,
            name: b.arena.mk_name_path("Char"),
            level_params: vec![],
            ty: type0,
        },
        num_params: 0,
        num_indices: 0,
        all: vec![char_id],
        ctors: vec![char_mk_id],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    }));
    b.decls.push(ConstantInfo::Ctor(ConstructorVal {
        header: ConstantHeader {
            id: char_mk_id,
            name: b.arena.mk_name_path("Char.mk"),
            level_params: vec![],
            ty: nat_to_char,
        },
        induct: char_id,
        cidx: 0,
        num_params: 0,
        num_fields: 1,
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Def(DefinitionVal {
        header: ConstantHeader {
            id: char_of_nat_id,
            name: b.arena.mk_name_path("Char.ofNat"),
            level_params: vec![],
            ty: nat_to_char,
        },
        value: char_mk_c,
        code: CodeOffset::NONE,
        hints: ReducibilityHints::Abbrev,
        safety: DefinitionSafety::Safe,
    }));

    // 9: String, 10: String.mk : List.{0} Char -> String, 11: def String.ofList
    let string_id = ConstId(9);
    let string_mk_id = ConstId(10);
    let string_of_list_id = ConstId(11);
    let string_c = b.arena.mk_const(string_id, &[]);
    let string_mk_c = b.arena.mk_const(string_mk_id, &[]);
    let list0_c = b.arena.mk_const(list_id, &[z]);
    let list_char = b.arena.mk_app(list0_c, char_c);
    let list_char_to_string = b.arena.mk_pi(a_n, list_char, string_c, BinderInfo::Default);
    b.decls.push(ConstantInfo::Induct(InductiveVal {
        header: ConstantHeader {
            id: string_id,
            name: b.arena.mk_name_path("String"),
            level_params: vec![],
            ty: type0,
        },
        num_params: 0,
        num_indices: 0,
        all: vec![string_id],
        ctors: vec![string_mk_id],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    }));
    b.decls.push(ConstantInfo::Ctor(ConstructorVal {
        header: ConstantHeader {
            id: string_mk_id,
            name: b.arena.mk_name_path("String.mk"),
            level_params: vec![],
            ty: list_char_to_string,
        },
        induct: string_id,
        cidx: 0,
        num_params: 0,
        num_fields: 1,
        is_unsafe: false,
    }));

    let mut next_id = 14u32;
    let eq_id;
    let eq_refl_id;

    match mode {
        StringPreludeMode::ForgedOfListType => {
            // Forged type `Nat -> String` returning `String.mk (List.nil.{0} Char)`!
            let nil0 = b.arena.mk_const(list_nil_id, &[z]);
            let nil_char = b.arena.mk_app(nil0, char_c);
            let empty_str = b.arena.mk_app(string_mk_c, nil_char);
            let forged_ty = b.arena.mk_pi(a_n, nat_c, string_c, BinderInfo::Default);
            let forged_val = b.arena.mk_lam(a_n, nat_c, empty_str, BinderInfo::Default);
            b.decls.push(ConstantInfo::Def(DefinitionVal {
                header: ConstantHeader {
                    id: string_of_list_id,
                    name: b.arena.mk_name_path("String.ofList"),
                    level_params: vec![],
                    ty: forged_ty,
                },
                value: forged_val,
                code: CodeOffset::NONE,
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
            }));
        }
        StringPreludeMode::ForgedOfListLevelParam => {
            // Correct `List.{0} Char -> String` type, but bogus extra level parameter `u`!
            b.decls.push(ConstantInfo::Def(DefinitionVal {
                header: ConstantHeader {
                    id: string_of_list_id,
                    name: b.arena.mk_name_path("String.ofList"),
                    level_params: vec![u_name],
                    ty: list_char_to_string,
                },
                value: string_mk_c,
                code: CodeOffset::NONE,
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
            }));
        }
        StringPreludeMode::StuckOfList => {
            // Correct type, but returns an opaque axiom `s0 : String` so `whnf(String.ofList ...)` stays stuck!
            let s0_id = ConstId(11);
            let real_of_list_id = ConstId(12);
            let s0_c = b.arena.mk_const(s0_id, &[]);
            let stuck_val = b.arena.mk_lam(a_n, list_char, s0_c, BinderInfo::Default);
            b.decls.push(ConstantInfo::Axiom(AxiomVal {
                header: ConstantHeader {
                    id: s0_id,
                    name: b.arena.mk_name_path("s0"),
                    level_params: vec![],
                    ty: string_c,
                },
                is_unsafe: false,
            }));
            b.decls.push(ConstantInfo::Def(DefinitionVal {
                header: ConstantHeader {
                    id: real_of_list_id,
                    name: b.arena.mk_name_path("String.ofList"),
                    level_params: vec![],
                    ty: list_char_to_string,
                },
                value: stuck_val,
                code: CodeOffset::NONE,
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
            }));
            next_id = 15;
            eq_id = ConstId(13);
            eq_refl_id = ConstId(14);
            let eq_u = b.arena.mk_const(eq_id, &[u0]);
            let eq_pi2 = b.arena.mk_pi(a_n, b1, prop, BinderInfo::Default);
            let eq_pi1 = b.arena.mk_pi(a_n, b0, eq_pi2, BinderInfo::Default);
            let eq_ty = b.arena.mk_pi(alpha_n, sort_u, eq_pi1, BinderInfo::Implicit);
            let eq_a = b.arena.mk_app(eq_u, b1);
            let eq_a_x = b.arena.mk_app(eq_a, b0);
            let eq_a_x_x = b.arena.mk_app(eq_a_x, b0);
            let refl_pi1 = b.arena.mk_pi(a_n, b0, eq_a_x_x, BinderInfo::Default);
            let refl_ty = b.arena.mk_pi(alpha_n, sort_u, refl_pi1, BinderInfo::Implicit);
            b.decls.push(ConstantInfo::Induct(InductiveVal {
                header: ConstantHeader {
                    id: eq_id,
                    name: b.arena.mk_name_path("Eq"),
                    level_params: vec![u_name],
                    ty: eq_ty,
                },
                num_params: 2,
                num_indices: 1,
                all: vec![eq_id],
                ctors: vec![eq_refl_id],
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }));
            b.decls.push(ConstantInfo::Ctor(ConstructorVal {
                header: ConstantHeader {
                    id: eq_refl_id,
                    name: b.arena.mk_name_path("Eq.refl"),
                    level_params: vec![u_name],
                    ty: refl_ty,
                },
                induct: eq_id,
                cidx: 0,
                num_params: 2,
                num_fields: 0,
                is_unsafe: false,
            }));
            return StringMiniPrelude {
                nat_id,
                list_id,
                list_nil_id,
                list_cons_id,
                char_id,
                char_of_nat_id,
                string_id,
                string_mk_id,
                string_of_list_id: real_of_list_id,
                eq_id,
                eq_refl_id,
                next_id,
            };
        }
        StringPreludeMode::Valid | StringPreludeMode::ForgedListConsType => {
            b.decls.push(ConstantInfo::Def(DefinitionVal {
                header: ConstantHeader {
                    id: string_of_list_id,
                    name: b.arena.mk_name_path("String.ofList"),
                    level_params: vec![],
                    ty: list_char_to_string,
                },
                value: string_mk_c,
                code: CodeOffset::NONE,
                hints: ReducibilityHints::Abbrev,
                safety: DefinitionSafety::Safe,
            }));
        }
    }

    // 12: Eq.{u}, 13: Eq.refl.{u}
    eq_id = ConstId(12);
    eq_refl_id = ConstId(13);
    let eq_u = b.arena.mk_const(eq_id, &[u0]);
    let eq_pi2 = b.arena.mk_pi(a_n, b1, prop, BinderInfo::Default);
    let eq_pi1 = b.arena.mk_pi(a_n, b0, eq_pi2, BinderInfo::Default);
    let eq_ty = b.arena.mk_pi(alpha_n, sort_u, eq_pi1, BinderInfo::Implicit);
    // Eq.refl : ∀ {α : Sort u} (a : α), Eq.{u} α a a
    let eq_a = b.arena.mk_app(eq_u, b1);
    let eq_a_x = b.arena.mk_app(eq_a, b0);
    let eq_a_x_x = b.arena.mk_app(eq_a_x, b0);
    let refl_pi1 = b.arena.mk_pi(a_n, b0, eq_a_x_x, BinderInfo::Default);
    let refl_ty = b.arena.mk_pi(alpha_n, sort_u, refl_pi1, BinderInfo::Implicit);
    b.decls.push(ConstantInfo::Induct(InductiveVal {
        header: ConstantHeader {
            id: eq_id,
            name: b.arena.mk_name_path("Eq"),
            level_params: vec![u_name],
            ty: eq_ty,
        },
        num_params: 2,
        num_indices: 1,
        all: vec![eq_id],
        ctors: vec![eq_refl_id],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    }));
    b.decls.push(ConstantInfo::Ctor(ConstructorVal {
        header: ConstantHeader {
            id: eq_refl_id,
            name: b.arena.mk_name_path("Eq.refl"),
            level_params: vec![u_name],
            ty: refl_ty,
        },
        induct: eq_id,
        cidx: 0,
        num_params: 2,
        num_fields: 0,
        is_unsafe: false,
    }));

    StringMiniPrelude {
        nat_id,
        list_id,
        list_nil_id,
        list_cons_id,
        char_id,
        char_of_nat_id,
        string_id,
        string_mk_id,
        string_of_list_id,
        eq_id,
        eq_refl_id,
        next_id,
    }
}

fn mk_char_list(b: &mut Bundle, p: &StringMiniPrelude, cps: &[u64]) -> lbc_isa::ExprId {
    let z = b.arena.lvl_zero();
    let char_c = b.arena.mk_const(p.char_id, &[]);
    let nil0 = b.arena.mk_const(p.list_nil_id, &[z]);
    let mut acc = b.arena.mk_app(nil0, char_c);
    let cons0 = b.arena.mk_const(p.list_cons_id, &[z]);
    let cons_char = b.arena.mk_app(cons0, char_c);
    let char_of_nat = b.arena.mk_const(p.char_of_nat_id, &[]);
    for &cp in cps.iter().rev() {
        let lit = b.arena.mk_lit_nat(lbc_isa::BigNat::from_u64(cp));
        let ch = b.arena.mk_app(char_of_nat, lit);
        let step = b.arena.mk_app(cons_char, ch);
        acc = b.arena.mk_app(step, acc);
    }
    acc
}

fn mk_eq_app(
    b: &mut Bundle,
    p: &StringMiniPrelude,
    lvl: LevelId,
    ty: lbc_isa::ExprId,
    lhs: lbc_isa::ExprId,
    rhs: lbc_isa::ExprId,
) -> lbc_isa::ExprId {
    let eq = b.arena.mk_const(p.eq_id, &[lvl]);
    let e1 = b.arena.mk_app(eq, ty);
    let e2 = b.arena.mk_app(e1, lhs);
    b.arena.mk_app(e2, rhs)
}

fn mk_eq_refl(
    b: &mut Bundle,
    p: &StringMiniPrelude,
    lvl: LevelId,
    ty: lbc_isa::ExprId,
    x: lbc_isa::ExprId,
) -> lbc_isa::ExprId {
    let r = b.arena.mk_const(p.eq_refl_id, &[lvl]);
    let r1 = b.arena.mk_app(r, ty);
    b.arena.mk_app(r1, x)
}

#[test]
fn accepts_string_lit_projection_via_of_list_expansion() {
    let mut b = Bundle::new();
    let p = build_string_mini_prelude(&mut b, StringPreludeMode::Valid);
    let z = b.arena.lvl_zero();
    let one = b.arena.lvl_succ(z);
    let char_c = b.arena.mk_const(p.char_id, &[]);
    let list0 = b.arena.mk_const(p.list_id, &[z]);
    let list_char = b.arena.mk_app(list0, char_c);

    let s_a = b.arena.intern_str("a");
    let lit_a = b.arena.mk_lit_str(s_a);
    let proj_a = b.arena.mk_proj(p.string_id, 0, lit_a);
    let rhs = mk_char_list(&mut b, &p, &[97]);
    let thm_ty = mk_eq_app(&mut b, &p, one, list_char, proj_a, rhs);
    let thm_val = mk_eq_refl(&mut b, &p, one, list_char, rhs);

    let _ = (p.nat_id, p.string_mk_id);
    b.decls.push(ConstantInfo::Thm(TheoremVal {
        header: ConstantHeader {
            id: ConstId(p.next_id),
            name: b.arena.mk_name_path("str_proj_a"),
            level_params: vec![],
            ty: thm_ty,
        },
        value: thm_val,
    }));

    let perm_before = b.arena.exprs.len();
    let rep = verify_bundle(&mut b, VerifyOptions::default())
        .expect("string literal projection via String.ofList expansion should verify");
    assert_eq!(rep.decls_verified, 15);
    assert_eq!(
        b.arena.exprs.len(),
        perm_before,
        "string literal expansion leaked nodes into PermArena"
    );
    assert_eq!(b.arena.scratch_exprs.len(), 0);
}

#[test]
fn accepts_string_lit_defeq_of_list_app() {
    let mut b = Bundle::new();
    let p = build_string_mini_prelude(&mut b, StringPreludeMode::Valid);
    let z = b.arena.lvl_zero();
    let one = b.arena.lvl_succ(z);
    let string_c = b.arena.mk_const(p.string_id, &[]);
    let of_list = b.arena.mk_const(p.string_of_list_id, &[]);

    let s_ab = b.arena.intern_str("ab");
    let lit_ab = b.arena.mk_lit_str(s_ab);
    let ab_list = mk_char_list(&mut b, &p, &[97, 98]);
    let of_list_ab = b.arena.mk_app(of_list, ab_list);
    let thm_ty = mk_eq_app(&mut b, &p, one, string_c, lit_ab, of_list_ab);
    let thm_val = mk_eq_refl(&mut b, &p, one, string_c, lit_ab);

    b.decls.push(ConstantInfo::Thm(TheoremVal {
        header: ConstantHeader {
            id: ConstId(p.next_id),
            name: b.arena.mk_name_path("str_defeq_ab"),
            level_params: vec![],
            ty: thm_ty,
        },
        value: thm_val,
    }));

    let rep = verify_bundle(&mut b, VerifyOptions::default())
        .expect("string literal defeq String.ofList should verify");
    assert_eq!(rep.decls_verified, 15);
}

#[test]
fn rejects_distinct_string_lits_defeq() {
    let mut b = Bundle::new();
    let p = build_string_mini_prelude(&mut b, StringPreludeMode::Valid);
    let z = b.arena.lvl_zero();
    let one = b.arena.lvl_succ(z);
    let string_c = b.arena.mk_const(p.string_id, &[]);

    let s_a = b.arena.intern_str("a");
    let lit_a = b.arena.mk_lit_str(s_a);
    let s_b = b.arena.intern_str("b");
    let lit_b = b.arena.mk_lit_str(s_b);
    let thm_ty = mk_eq_app(&mut b, &p, one, string_c, lit_a, lit_b);
    let thm_val = mk_eq_refl(&mut b, &p, one, string_c, lit_a);

    b.decls.push(ConstantInfo::Thm(TheoremVal {
        header: ConstantHeader {
            id: ConstId(p.next_id),
            name: b.arena.mk_name_path("bad_str_eq"),
            level_params: vec![],
            ty: thm_ty,
        },
        value: thm_val,
    }));

    let err = verify_bundle(&mut b, VerifyOptions::default()).unwrap_err();
    assert!(matches!(err, KernelError::TypeMismatch { .. }), "got {err:?}");
}

#[test]
fn rejects_string_lit_expansion_with_forged_of_list_type() {
    // Declare `String.ofList : Nat -> String` (forged type). WellKnown validation must refuse
    // to register it, so `Eq String "" (String.ofList 0)` MUST fail with TypeMismatch!
    let mut b = Bundle::new();
    let p = build_string_mini_prelude(&mut b, StringPreludeMode::ForgedOfListType);
    let z = b.arena.lvl_zero();
    let one = b.arena.lvl_succ(z);
    let string_c = b.arena.mk_const(p.string_id, &[]);
    let of_list = b.arena.mk_const(p.string_of_list_id, &[]);

    let s_empty = b.arena.intern_str("");
    let lit_empty = b.arena.mk_lit_str(s_empty);
    let zero_lit = b.arena.mk_lit_nat(lbc_isa::BigNat::ZERO);
    let forged_app = b.arena.mk_app(of_list, zero_lit);
    let thm_ty = mk_eq_app(&mut b, &p, one, string_c, lit_empty, forged_app);
    let thm_val = mk_eq_refl(&mut b, &p, one, string_c, lit_empty);

    b.decls.push(ConstantInfo::Thm(TheoremVal {
        header: ConstantHeader {
            id: ConstId(p.next_id),
            name: b.arena.mk_name_path("bad_forged_oflist"),
            level_params: vec![],
            ty: thm_ty,
        },
        value: thm_val,
    }));

    let err = verify_bundle(&mut b, VerifyOptions::default()).unwrap_err();
    assert!(matches!(err, KernelError::TypeMismatch { .. }), "got {err:?}");
}

#[test]
fn rejects_string_lit_expansion_with_forged_of_list_level_params() {
    // `String.ofList.{u}` has the right Pi type but 1 level param instead of 0: must NOT register.
    let mut b = Bundle::new();
    let p = build_string_mini_prelude(&mut b, StringPreludeMode::ForgedOfListLevelParam);
    let z = b.arena.lvl_zero();
    let one = b.arena.lvl_succ(z);
    let string_c = b.arena.mk_const(p.string_id, &[]);
    let of_list = b.arena.mk_const(p.string_of_list_id, &[z]);

    let s_ab = b.arena.intern_str("ab");
    let lit_ab = b.arena.mk_lit_str(s_ab);
    let ab_list = mk_char_list(&mut b, &p, &[97, 98]);
    let of_list_ab = b.arena.mk_app(of_list, ab_list);
    let thm_ty = mk_eq_app(&mut b, &p, one, string_c, lit_ab, of_list_ab);
    let thm_val = mk_eq_refl(&mut b, &p, one, string_c, lit_ab);

    b.decls.push(ConstantInfo::Thm(TheoremVal {
        header: ConstantHeader {
            id: ConstId(p.next_id),
            name: b.arena.mk_name_path("bad_forged_oflist_lp"),
            level_params: vec![],
            ty: thm_ty,
        },
        value: thm_val,
    }));

    let err = verify_bundle(&mut b, VerifyOptions::default()).unwrap_err();
    assert!(matches!(err, KernelError::TypeMismatch { .. }), "got {err:?}");
}

#[test]
fn rejects_string_lit_expansion_with_forged_list_cons_type() {
    // `List.cons` has swapped field order (`List α -> α -> List α`): exact type validation rejects it!
    let mut b = Bundle::new();
    let p = build_string_mini_prelude(&mut b, StringPreludeMode::ForgedListConsType);
    let z = b.arena.lvl_zero();
    let one = b.arena.lvl_succ(z);
    let char_c = b.arena.mk_const(p.char_id, &[]);
    let list0 = b.arena.mk_const(p.list_id, &[z]);
    let list_char = b.arena.mk_app(list0, char_c);

    // Build a valid value of swapped List.cons: `List.cons.{0} Char (List.nil.{0} Char) (Char.ofNat 97)`
    let nil0 = b.arena.mk_const(p.list_nil_id, &[z]);
    let nil_char = b.arena.mk_app(nil0, char_c);
    let cons0 = b.arena.mk_const(p.list_cons_id, &[z]);
    let cons_char = b.arena.mk_app(cons0, char_c);
    let char_of_nat = b.arena.mk_const(p.char_of_nat_id, &[]);
    let lit97 = b.arena.mk_lit_nat(lbc_isa::BigNat::from_u64(97));
    let ch97 = b.arena.mk_app(char_of_nat, lit97);
    let cons_nil = b.arena.mk_app(cons_char, nil_char);
    let rhs_swapped = b.arena.mk_app(cons_nil, ch97);

    let s_a = b.arena.intern_str("a");
    let lit_a = b.arena.mk_lit_str(s_a);
    let proj_a = b.arena.mk_proj(p.string_id, 0, lit_a);
    let thm_ty = mk_eq_app(&mut b, &p, one, list_char, proj_a, rhs_swapped);
    let thm_val = mk_eq_refl(&mut b, &p, one, list_char, rhs_swapped);

    b.decls.push(ConstantInfo::Thm(TheoremVal {
        header: ConstantHeader {
            id: ConstId(p.next_id),
            name: b.arena.mk_name_path("bad_forged_cons"),
            level_params: vec![],
            ty: thm_ty,
        },
        value: thm_val,
    }));

    let err = verify_bundle(&mut b, VerifyOptions::default()).unwrap_err();
    assert!(
        matches!(
            err,
            KernelError::TypeMismatch { .. } | KernelError::InvalidConstructor { .. }
        ),
        "got {err:?}"
    );
}

#[test]
fn rejects_string_lit_projection_when_of_list_is_stuck() {
    // `String.ofList` has exact valid type but reduces to an opaque axiom `s0 : String`:
    // projection must terminate cleanly with `TypeMismatch` (no StrLit <-> ofList infinite loop).
    let mut b = Bundle::new();
    let p = build_string_mini_prelude(&mut b, StringPreludeMode::StuckOfList);
    let z = b.arena.lvl_zero();
    let one = b.arena.lvl_succ(z);
    let char_c = b.arena.mk_const(p.char_id, &[]);
    let list0 = b.arena.mk_const(p.list_id, &[z]);
    let list_char = b.arena.mk_app(list0, char_c);

    let s_a = b.arena.intern_str("a");
    let lit_a = b.arena.mk_lit_str(s_a);
    let proj_a = b.arena.mk_proj(p.string_id, 0, lit_a);
    let rhs = mk_char_list(&mut b, &p, &[97]);
    let thm_ty = mk_eq_app(&mut b, &p, one, list_char, proj_a, rhs);
    let thm_val = mk_eq_refl(&mut b, &p, one, list_char, rhs);

    b.decls.push(ConstantInfo::Thm(TheoremVal {
        header: ConstantHeader {
            id: ConstId(p.next_id),
            name: b.arena.mk_name_path("stuck_oflist_proj"),
            level_params: vec![],
            ty: thm_ty,
        },
        value: thm_val,
    }));

    let err = verify_bundle(&mut b, VerifyOptions::default()).unwrap_err();
    assert!(matches!(err, KernelError::TypeMismatch { .. }), "got {err:?}");
}

fn build_proj_let_fvar_bundle(use_matching_val: bool) -> Bundle {
    // `axiom A : Type`, `axiom a b : A`, `inductive Wrap : Type | mk (x : A)`,
    // `axiom Q : A → Prop`, `axiom ha : Q a`,
    // `theorem t : Q a := let w : Wrap := Wrap.mk (a or b); (fun (h : Q (Wrap.0 w)) => h) ha`
    let mut b = Bundle::new();
    let (prop, type0) = mk_prop_and_type(&mut b);
    let a_ty_id = ConstId(0);
    let a_id = ConstId(1);
    let b_id = ConstId(2);
    let wrap_id = ConstId(3);
    let mk_id = ConstId(4);
    let q_id = ConstId(5);
    let ha_id = ConstId(6);
    let thm_id = ConstId(7);

    let a_ty = b.arena.mk_const(a_ty_id, &[]);
    let a_c = b.arena.mk_const(a_id, &[]);
    let b_c = b.arena.mk_const(b_id, &[]);
    let wrap_c = b.arena.mk_const(wrap_id, &[]);
    let mk_c = b.arena.mk_const(mk_id, &[]);
    let q_c = b.arena.mk_const(q_id, &[]);
    let ha_c = b.arena.mk_const(ha_id, &[]);
    let x_n = b.arena.mk_name_path("x");
    let w_n = b.arena.mk_name_path("w");
    let h_n = b.arena.mk_name_path("h");
    let b0 = b.arena.mk_bvar(0);

    let mk_ty = b.arena.mk_pi(x_n, a_ty, wrap_c, BinderInfo::Default);
    let q_ty = b.arena.mk_pi(x_n, a_ty, prop, BinderInfo::Default);
    let q_a = b.arena.mk_app(q_c, a_c);

    // Under `let w : Wrap := Wrap.mk chosen`, `w` is BVar(0).
    let chosen = if use_matching_val { a_c } else { b_c };
    let let_val = b.arena.mk_app(mk_c, chosen);
    let proj_w = b.arena.mk_proj(wrap_id, 0, b0);
    let q_proj_w = b.arena.mk_app(q_c, proj_w);
    let id_q = b.arena.mk_lam(h_n, q_proj_w, b0, BinderInfo::Default);
    let let_body = b.arena.mk_app(id_q, ha_c);
    let thm_val = b.arena.mk_let(w_n, wrap_c, let_val, let_body, false);

    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: a_ty_id,
            name: b.arena.mk_name_path("A"),
            level_params: vec![],
            ty: type0,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: a_id,
            name: b.arena.mk_name_path("a"),
            level_params: vec![],
            ty: a_ty,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: b_id,
            name: b.arena.mk_name_path("b"),
            level_params: vec![],
            ty: a_ty,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Induct(InductiveVal {
        header: ConstantHeader {
            id: wrap_id,
            name: b.arena.mk_name_path("Wrap"),
            level_params: vec![],
            ty: type0,
        },
        num_params: 0,
        num_indices: 0,
        all: vec![wrap_id],
        ctors: vec![mk_id],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    }));
    b.decls.push(ConstantInfo::Ctor(ConstructorVal {
        header: ConstantHeader {
            id: mk_id,
            name: b.arena.mk_name_path("Wrap.mk"),
            level_params: vec![],
            ty: mk_ty,
        },
        induct: wrap_id,
        cidx: 0,
        num_params: 0,
        num_fields: 1,
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: q_id,
            name: b.arena.mk_name_path("Q"),
            level_params: vec![],
            ty: q_ty,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: ha_id,
            name: b.arena.mk_name_path("ha"),
            level_params: vec![],
            ty: q_a,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Thm(TheoremVal {
        header: ConstantHeader {
            id: thm_id,
            name: b.arena.mk_name_path("proj_let_fvar"),
            level_params: vec![],
            ty: q_a,
        },
        value: thm_val,
    }));
    b
}

#[test]
fn accepts_proj_on_let_bound_fvar() {
    // Mirrors Lean 4 `type_checker::whnf_fvar` inside `reduce_proj` (needed by `Lean.Grind.Ring.toIntModule`).
    let mut b = build_proj_let_fvar_bundle(true);
    let rep = verify_bundle(&mut b, VerifyOptions::default())
        .expect("projection on let-bound FVar should reduce via whnf_fvar");
    assert_eq!(rep.decls_verified, 8);
}

#[test]
fn rejects_proj_on_let_bound_fvar_wrong_value() {
    let mut b = build_proj_let_fvar_bundle(false);
    let err = verify_bundle(&mut b, VerifyOptions::default()).unwrap_err();
    assert!(matches!(err, KernelError::TypeMismatch { .. }), "got {err:?}");
}

#[test]
fn rejects_diverging_tail_call_loop_in_lbc_bundle_via_fuel_with_zero_scratch_leak() {
    // Adversarial `.lbc` bundle: `unsafe def spin : A := spin`, `axiom P : A -> Prop`,
    // `axiom a0 : A`, `axiom h : P a0`, `unsafe def bad : P spin := h`.
    // Checking `P a0 =?= P spin` unfolds `spin` via `TailCallFlatten`'s in-place tail-jump loop;
    // the kernel MUST deterministically trip `VmError::OutOfFuel` without stack overflow or
    // unbounded `ScratchArena` allocation.
    let mut b = Bundle::new();
    let (prop, type0) = mk_prop_and_type(&mut b);
    let a_id = ConstId(0);
    let a0_id = ConstId(1);
    let p_id = ConstId(2);
    let h_id = ConstId(3);
    let spin_id = ConstId(4);
    let bad_id = ConstId(5);

    let a_c = b.arena.mk_const(a_id, &[]);
    let a0_c = b.arena.mk_const(a0_id, &[]);
    let p_c = b.arena.mk_const(p_id, &[]);
    let h_c = b.arena.mk_const(h_id, &[]);
    let spin_c = b.arena.mk_const(spin_id, &[]);
    let x_n = b.arena.mk_name_path("x");
    let p_ty = b.arena.mk_pi(x_n, a_c, prop, BinderInfo::Default);
    let p_a0 = b.arena.mk_app(p_c, a0_c);
    let p_spin = b.arena.mk_app(p_c, spin_c);

    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: a_id,
            name: b.arena.mk_name_path("A"),
            level_params: vec![],
            ty: type0,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: a0_id,
            name: b.arena.mk_name_path("a0"),
            level_params: vec![],
            ty: a_c,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: p_id,
            name: b.arena.mk_name_path("P"),
            level_params: vec![],
            ty: p_ty,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Axiom(AxiomVal {
        header: ConstantHeader {
            id: h_id,
            name: b.arena.mk_name_path("h"),
            level_params: vec![],
            ty: p_a0,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Def(DefinitionVal {
        header: ConstantHeader {
            id: spin_id,
            name: b.arena.mk_name_path("spin"),
            level_params: vec![],
            ty: a_c,
        },
        value: spin_c,
        code: CodeOffset::NONE,
        hints: ReducibilityHints::Regular(1),
        safety: DefinitionSafety::Unsafe,
    }));
    b.decls.push(ConstantInfo::Def(DefinitionVal {
        header: ConstantHeader {
            id: bad_id,
            name: b.arena.mk_name_path("bad"),
            level_params: vec![],
            ty: p_spin,
        },
        value: h_c,
        code: CodeOffset::NONE,
        hints: ReducibilityHints::Regular(1),
        safety: DefinitionSafety::Unsafe,
    }));

    let bytes = b.encode();
    let opts = VerifyOptions {
        fuel_per_decl: 4_000,
        ..VerifyOptions::default()
    };
    let err = lbc_kernel::LbcStreamSession::verify_lbc_slice(&bytes, opts).unwrap_err();
    assert!(
        matches!(
            err,
            lbc_kernel::StreamLbcError::Kernel(KernelError::Vm {
                err: lbc_vm::VmError::OutOfFuel,
                ..
            })
        ),
        "expected deterministic OutOfFuel on adversarial diverging tail-call .lbc bundle, got {err:?}"
    );
}

#[test]
fn certify_rewrite_accepts_defeq_shortcut_and_rejects_unsound_candidates() {
    use lbc_kernel::{
        CertifiedRewriteTable, KernelScratch, RewriteRule, certify_and_insert_rewrite,
        certify_rewrite,
    };
    use lbc_vm::{Vm, VmCaches, VmConfig, WellKnown};

    let mut b = Bundle::new();
    let (_prop, type0) = mk_prop_and_type(&mut b);
    let u_name = b.arena.mk_name_path("u");
    let u_param = b.arena.lvl_param(0);
    let sort_u = b.arena.mk_sort(u_param);
    let a_n = b.arena.mk_name_path("α");
    let x_n = b.arena.mk_name_path("x");
    let y_n = b.arena.mk_name_path("y");
    let b0 = b.arena.mk_bvar(0);
    let b1 = b.arena.mk_bvar(1);
    let b2 = b.arena.mk_bvar(2);

    // `def fst.{u} (α : Sort u) (x : α) (y : α) : α := x`
    let fst_id = ConstId(0);
    let fst_ty = {
        let p_y = b.arena.mk_pi(y_n, b1, b2, BinderInfo::Default);
        let p_x = b.arena.mk_pi(x_n, b0, p_y, BinderInfo::Default);
        b.arena.mk_pi(a_n, sort_u, p_x, BinderInfo::Default)
    };
    let fst_val = {
        let l_y = b.arena.mk_lam(y_n, b1, b1, BinderInfo::Default);
        let l_x = b.arena.mk_lam(x_n, b0, l_y, BinderInfo::Default);
        b.arena.mk_lam(a_n, sort_u, l_x, BinderInfo::Default)
    };
    b.decls.push(ConstantInfo::Def(DefinitionVal {
        header: ConstantHeader {
            id: fst_id,
            name: b.arena.mk_name_path("fst"),
            level_params: vec![u_name],
            ty: fst_ty,
        },
        value: fst_val,
        code: CodeOffset::NONE,
        hints: ReducibilityHints::Regular(1),
        safety: DefinitionSafety::Safe,
    }));

    // Verify the bundle first so `fst` is well-typed.
    verify_bundle(&mut b, VerifyOptions::default()).expect("fst bundle must verify");

    let (wk, meta) = WellKnown::resolve_with_meta(&b.arena, &b.decls);
    let mut scratch = KernelScratch::new();
    let mut table = CertifiedRewriteTable::new();
    let perm_before = b.arena.exprs.len();

    let fv1 = b.arena.mk_fvar(1); // α : Sort u
    let fv2 = b.arena.mk_fvar(2); // x : α
    let fv3 = b.arena.mk_fvar(3); // y : α
    let fv4 = b.arena.mk_fvar(4); // unbound hole

    // 1. Positive: `fst.{u} α x y ↦ x` MUST certify and execute in 1 step in `Vm::whnf`.
    let valid_rule = RewriteRule {
        head_const: fst_id,
        num_lparams: 1,
        hole_types: vec![sort_u, fv1, fv1],
        lhs_args: vec![fv1, fv2, fv3],
        rhs: fv2,
    };
    assert!(
        certify_and_insert_rewrite(
            &mut b.arena,
            &b.decls,
            &meta,
            &b.code,
            &wk,
            &mut scratch,
            &mut table,
            valid_rule,
            VerifyOptions::default(),
        ),
        "valid definitional rewrite fst α x y ↦ x must certify"
    );
    assert_eq!(table.len(), 1);
    assert_eq!(
        b.arena.exprs.len(),
        perm_before + 4,
        "certification must not leak transient proof nodes into PermArena"
    );

    // 2. Negative: unsound `fst.{u} α x y ↦ y` MUST be rejected.
    let unsound_rule = RewriteRule {
        head_const: fst_id,
        num_lparams: 1,
        hole_types: vec![sort_u, fv1, fv1],
        lhs_args: vec![fv1, fv2, fv3],
        rhs: fv3,
    };
    assert!(
        !certify_rewrite(
            &mut b.arena,
            &b.decls,
            &meta,
            &b.code,
            &wk,
            &mut scratch,
            &unsound_rule,
            VerifyOptions::default(),
        ),
        "unsound rewrite fst α x y ↦ y must be strictly rejected"
    );

    // 3. Negative: unbound RHS hole `fv4` MUST be rejected.
    let unbound_rule = RewriteRule {
        head_const: fst_id,
        num_lparams: 1,
        hole_types: vec![sort_u, fv1, fv1, fv1],
        lhs_args: vec![fv1, fv2, fv3],
        rhs: fv4,
    };
    assert!(
        !certify_rewrite(
            &mut b.arena,
            &b.decls,
            &meta,
            &b.code,
            &wk,
            &mut scratch,
            &unbound_rule,
            VerifyOptions::default(),
        ),
        "rewrite referencing unbound RHS hole must be rejected"
    );

    // 4. Negative: wrong universe level arity (`num_lparams = 0` for 1-param `fst`) MUST be rejected.
    let bad_lparam_rule = RewriteRule {
        head_const: fst_id,
        num_lparams: 0,
        hole_types: vec![type0, fv1, fv1],
        lhs_args: vec![fv1, fv2, fv3],
        rhs: fv2,
    };
    assert!(
        !certify_rewrite(
            &mut b.arena,
            &b.decls,
            &meta,
            &b.code,
            &wk,
            &mut scratch,
            &bad_lparam_rule,
            VerifyOptions::default(),
        ),
        "rewrite with mismatched universe arity must be rejected"
    );

    // 5. Execute certified rewrite in `Vm::whnf`: `fst.{1} Type a b` reduces in 1 hit!
    let one = b.arena.lvl_succ(b.arena.lvl_zero());
    let f_a = b.arena.mk_fvar(100);
    let f_b = b.arena.mk_fvar(101);
    let head = b.arena.mk_const(fst_id, &[one]);
    let e1 = b.arena.mk_app(head, type0);
    let e2 = b.arena.mk_app(e1, f_a);
    let call = b.arena.mk_app(e2, f_b);

    let mut caches = VmCaches::new();
    let mut vm = Vm::new(&b.decls, &meta, &b.code, &wk, &mut caches, VmConfig::default());
    vm.rewrites = Some(&table);
    let reduced = vm.whnf(&mut b.arena, call).expect("whnf with certified rewrite failed");
    assert_eq!(reduced, f_a);
    assert_eq!(vm.stats.rewrite_hits, 1);
}

#[test]
fn nested_inductive_lam_type_family_positive_and_negative() {
    // 1. Positive: `inductive Map (α : Type) (β : α → Type) : Type | empty | put (k : α) (v : β k)`
    //    `inductive Tree (α : Type) : Type | node (m : Map α (fun _ : α => Tree α))`
    //    Mirrors `Lean.PrefixTreeNode` (`Std.DTreeMap.Raw α (fun _ => PrefixTreeNode α β cmp)`).
    let build = |negative_lam_domain: bool| -> Result<(), KernelError> {
        let mut b = Bundle::new();
        let (_, type0) = mk_prop_and_type(&mut b);
        let a_n = b.arena.mk_name_path("α");
        let b_n = b.arena.mk_name_path("β");
        let k_n = b.arena.mk_name_path("k");
        let v_n = b.arena.mk_name_path("v");
        let m_n = b.arena.mk_name_path("m");
        let u_n = b.arena.mk_name_path("_");
        let b0 = b.arena.mk_bvar(0);
        let b1 = b.arena.mk_bvar(1);
        let b2 = b.arena.mk_bvar(2);

        let map_id = ConstId(0);
        let put_id = ConstId(1);
        let tree_id = ConstId(2);
        let node_id = ConstId(3);
        let map_c = b.arena.mk_const(map_id, &[]);
        let tree_c = b.arena.mk_const(tree_id, &[]);

        // Map : (α : Type) → (β : α → Type) → Type
        let beta_ty = b.arena.mk_pi(u_n, b0, type0, BinderInfo::Default);
        let map_inner = b.arena.mk_pi(b_n, beta_ty, type0, BinderInfo::Default);
        let map_ty = b.arena.mk_pi(a_n, type0, map_inner, BinderInfo::Default);

        // Map.put : (α : Type) → (β : α → Type) → (k : α) → (v : β k) → Map α β
        // under [α(3), β(2), k(1), v(0)] -> Map α β = App(App(Map, b3), b2)
        let b3 = b.arena.mk_bvar(3);
        let map_ab = {
            let m1 = b.arena.mk_app(map_c, b3);
            b.arena.mk_app(m1, b2)
        };
        // under [α(2), β(1), k(0)] -> β k = App(b1, b0)
        let beta_k = b.arena.mk_app(b1, b0);
        let p_v = b.arena.mk_pi(v_n, beta_k, map_ab, BinderInfo::Default);
        let p_k = b.arena.mk_pi(k_n, b1, p_v, BinderInfo::Default);
        let p_b = b.arena.mk_pi(b_n, beta_ty, p_k, BinderInfo::Default);
        let put_ty = b.arena.mk_pi(a_n, type0, p_b, BinderInfo::Default);

        // Tree : (α : Type) → Type
        let tree_ty = b.arena.mk_pi(a_n, type0, type0, BinderInfo::Default);

        // Under [α(0)]:
        //   positive: `fun _ : α => Tree α` (under [α(1), _(0)]: domain = b0(α), body = Tree b1)
        //   negative: `fun _ : α => (Tree α → α)` (Tree occurs negatively inside Lam body!)
        let tree_a_under1 = b.arena.mk_app(tree_c, b1);
        let lam_body = if negative_lam_domain {
            b.arena.mk_pi(u_n, tree_a_under1, b2, BinderInfo::Default)
        } else {
            tree_a_under1
        };
        let lam_fam = b.arena.mk_lam(u_n, b0, lam_body, BinderInfo::Default);
        let map_a = b.arena.mk_app(map_c, b0);
        let field_ty = b.arena.mk_app(map_a, lam_fam);
        // under [α(1), m(0)] -> Tree α = App(Tree, b1)
        let tree_a_res = b.arena.mk_app(tree_c, b1);
        let node_inner = b.arena.mk_pi(m_n, field_ty, tree_a_res, BinderInfo::Default);
        let node_ty = b.arena.mk_pi(a_n, type0, node_inner, BinderInfo::Default);

        b.decls.push(ConstantInfo::Induct(InductiveVal {
            header: ConstantHeader {
                id: map_id,
                name: b.arena.mk_name_path("Map"),
                level_params: vec![],
                ty: map_ty,
            },
            num_params: 2,
            num_indices: 0,
            all: vec![map_id],
            ctors: vec![put_id],
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        }));
        b.decls.push(ConstantInfo::Ctor(ConstructorVal {
            header: ConstantHeader {
                id: put_id,
                name: b.arena.mk_name_path("Map.put"),
                level_params: vec![],
                ty: put_ty,
            },
            induct: map_id,
            cidx: 0,
            num_params: 2,
            num_fields: 2,
            is_unsafe: false,
        }));
        b.decls.push(ConstantInfo::Induct(InductiveVal {
            header: ConstantHeader {
                id: tree_id,
                name: b.arena.mk_name_path("Tree"),
                level_params: vec![],
                ty: tree_ty,
            },
            num_params: 1,
            num_indices: 0,
            all: vec![tree_id],
            ctors: vec![node_id],
            num_nested: 1,
            is_rec: true,
            is_unsafe: false,
            is_reflexive: false,
        }));
        b.decls.push(ConstantInfo::Ctor(ConstructorVal {
            header: ConstantHeader {
                id: node_id,
                name: b.arena.mk_name_path("Tree.node"),
                level_params: vec![],
                ty: node_ty,
            },
            induct: tree_id,
            cidx: 0,
            num_params: 1,
            num_fields: 1,
            is_unsafe: false,
        }));

        verify_bundle(&mut b, VerifyOptions::default()).map(|_| ())
    };

    build(false).expect("strictly positive nested inductive with Lam type family must verify");
    let err = build(true).unwrap_err();
    assert!(
        matches!(err, KernelError::NonStrictlyPositive { .. }),
        "negative occurrence inside Lam type family must be rejected, got {err:?}"
    );
}

#[test]
fn unsafe_inductive_skips_positivity_but_blocks_safe_dependents() {
    let run = |ind_unsafe: bool, ctor_unsafe: bool, add_safe_thm: bool| -> Result<(), KernelError> {
        let mut b = Bundle::new();
        let (_, type0) = mk_prop_and_type(&mut b);
        let bad_id = ConstId(0);
        let mk_id = ConstId(1);
        let bad_c = b.arena.mk_const(bad_id, &[]);
        let x_n = b.arena.mk_name_path("x");
        let f_n = b.arena.mk_name_path("f");
        let b0 = b.arena.mk_bvar(0);

        // Non-positive field `(BadU → BadU) → BadU`
        let neg_fn = b.arena.mk_pi(x_n, bad_c, bad_c, BinderInfo::Default);
        let mk_ty = b.arena.mk_pi(f_n, neg_fn, bad_c, BinderInfo::Default);

        b.decls.push(ConstantInfo::Induct(InductiveVal {
            header: ConstantHeader {
                id: bad_id,
                name: b.arena.mk_name_path("BadU"),
                level_params: vec![],
                ty: type0,
            },
            num_params: 0,
            num_indices: 0,
            all: vec![bad_id],
            ctors: vec![mk_id],
            num_nested: 0,
            is_rec: true,
            is_unsafe: ind_unsafe,
            is_reflexive: false,
        }));
        b.decls.push(ConstantInfo::Ctor(ConstructorVal {
            header: ConstantHeader {
                id: mk_id,
                name: b.arena.mk_name_path("BadU.mk"),
                level_params: vec![],
                ty: mk_ty,
            },
            induct: bad_id,
            cidx: 0,
            num_params: 0,
            num_fields: 1,
            is_unsafe: ctor_unsafe,
        }));
        if add_safe_thm {
            // Safe definition referencing unsafe `BadU` must be rejected!
            let id_ty = b.arena.mk_pi(x_n, bad_c, bad_c, BinderInfo::Default);
            let id_val = b.arena.mk_lam(x_n, bad_c, b0, BinderInfo::Default);
            b.decls.push(ConstantInfo::Def(DefinitionVal {
                header: ConstantHeader {
                    id: ConstId(2),
                    name: b.arena.mk_name_path("safe_use"),
                    level_params: vec![],
                    ty: id_ty,
                },
                value: id_val,
                code: CodeOffset::NONE,
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Safe,
            }));
        }
        verify_bundle(&mut b, VerifyOptions::default()).map(|_| ())
    };

    // 1. Both `ind.is_unsafe` and `ctor.is_unsafe` => allowed (mirrors Lean 4 `MLListImpl`).
    run(true, true, false).expect("unsafe inductive with unsafe ctor must verify");
    // 2. Forged safe constructor on unsafe inductive => still rejected by positivity!
    let err_forged = run(true, false, false).unwrap_err();
    assert!(
        matches!(err_forged, KernelError::NonStrictlyPositive { .. }),
        "unsafe inductive with safe ctor must not bypass positivity, got {err_forged:?}"
    );
    // 3. Safe declaration referencing unsafe inductive => strictly rejected!
    let err_safe = run(true, true, true).unwrap_err();
    assert!(
        matches!(err_safe, KernelError::UnsafeDependency { .. }),
        "safe def referencing unsafe inductive must be rejected, got {err_safe:?}"
    );
}

#[test]
fn infer_type_only_cache_isolated_from_full_infer_type() {
    // `axiom A : Type`, `axiom B : Type`, `axiom C : Type`, `axiom f : A → B`, `axiom c : C`.
    // Calling `infer_type_only(f c)` skips argument checking and returns `Ok(B)`.
    // Calling `infer_type(f c)` afterward MUST NOT hit `infer_only_cache` and MUST reject `f c`!
    let mut b = Bundle::new();
    let (_, type0) = mk_prop_and_type(&mut b);
    let x_n = b.arena.mk_name_path("x");
    let a_id = ConstId(0);
    let b_id = ConstId(1);
    let c_id = ConstId(2);
    let f_id = ConstId(3);
    let cv_id = ConstId(4);
    let a_c = b.arena.mk_const(a_id, &[]);
    let b_c = b.arena.mk_const(b_id, &[]);
    let c_c = b.arena.mk_const(c_id, &[]);
    let f_c = b.arena.mk_const(f_id, &[]);
    let cv_c = b.arena.mk_const(cv_id, &[]);
    let f_ty = b.arena.mk_pi(x_n, a_c, b_c, BinderInfo::Default);

    for (id, name, ty) in [
        (a_id, "A", type0),
        (b_id, "B", type0),
        (c_id, "C", type0),
        (f_id, "f", f_ty),
        (cv_id, "c", c_c),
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
    verify_bundle(&mut b, VerifyOptions::default()).expect("axioms must verify");

    let bad_app = b.arena.mk_app(f_c, cv_c);
    let (wk, meta) = lbc_vm::WellKnown::resolve_with_meta(&b.arena, &b.decls);
    let mut scratch = lbc_kernel::KernelScratch::new();
    let mut tc = lbc_kernel::TypeChecker::new(
        &mut b.arena,
        &b.decls,
        &meta,
        &b.code,
        &wk,
        &mut scratch,
        VerifyOptions::default(),
    );
    let ty_only = tc
        .infer_type_only(bad_app)
        .expect("infer_type_only skips argument type-check");
    assert_eq!(ty_only, b_c);

    let full_err = tc.infer_type(bad_app).unwrap_err();
    assert!(
        matches!(full_err, KernelError::TypeMismatch { .. }),
        "full infer_type must never trust infer_only_cache, got {full_err:?}"
    );
}

#[test]
fn abbrev_unfolds_without_comparing_unused_args_in_def_eq() {
    // `abbrev keepFirst (x y : A) : A := x`
    // In `is_def_eq(keepFirst a b1, keepFirst a b2)`, `Abbrev` heads must unfold directly
    // rather than invoking `try_same_head_args` (which mirrors Lean 4's `lazy_delta_reduction`
    // and prevents `Int.casesOn` from comparing unapplied `Lam` branches on open `FVar`s).
    let mut b = Bundle::new();
    let (_, type0) = mk_prop_and_type(&mut b);
    let a_id = ConstId(0);
    let v0_id = ConstId(1);
    let v1_id = ConstId(2);
    let v2_id = ConstId(3);
    let kf_id = ConstId(4);
    let a_c = b.arena.mk_const(a_id, &[]);
    let v0_c = b.arena.mk_const(v0_id, &[]);
    let v1_c = b.arena.mk_const(v1_id, &[]);
    let v2_c = b.arena.mk_const(v2_id, &[]);
    let kf_c = b.arena.mk_const(kf_id, &[]);
    let x_n = b.arena.mk_name_path("x");
    let y_n = b.arena.mk_name_path("y");
    let b1 = b.arena.mk_bvar(1);

    let kf_ty_in = b.arena.mk_pi(y_n, a_c, a_c, BinderInfo::Default);
    let kf_ty = b.arena.mk_pi(x_n, a_c, kf_ty_in, BinderInfo::Default);
    let kf_val_in = b.arena.mk_lam(y_n, a_c, b1, BinderInfo::Default);
    let kf_val = b.arena.mk_lam(x_n, a_c, kf_val_in, BinderInfo::Default);

    for (id, name, ty) in [
        (a_id, "A", type0),
        (v0_id, "v0", a_c),
        (v1_id, "v1", a_c),
        (v2_id, "v2", a_c),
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
    b.decls.push(ConstantInfo::Def(DefinitionVal {
        header: ConstantHeader {
            id: kf_id,
            name: b.arena.mk_name_path("keepFirst"),
            level_params: vec![],
            ty: kf_ty,
        },
        value: kf_val,
        code: CodeOffset::NONE,
        hints: ReducibilityHints::Abbrev,
        safety: DefinitionSafety::Safe,
    }));
    verify_bundle(&mut b, VerifyOptions::default()).expect("bundle must verify");

    let lhs = {
        let e = b.arena.mk_app(kf_c, v0_c);
        b.arena.mk_app(e, v1_c)
    };
    let rhs = {
        let e = b.arena.mk_app(kf_c, v0_c);
        b.arena.mk_app(e, v2_c)
    };
    let (wk, meta) = lbc_vm::WellKnown::resolve_with_meta(&b.arena, &b.decls);
    let mut scratch = lbc_kernel::KernelScratch::new();
    let mut tc = lbc_kernel::TypeChecker::new(
        &mut b.arena,
        &b.decls,
        &meta,
        &b.code,
        &wk,
        &mut scratch,
        VerifyOptions::default(),
    );
    assert!(
        tc.is_def_eq(lhs, rhs).expect("is_def_eq must succeed"),
        "keepFirst v0 v1 ≡ keepFirst v0 v2 must hold"
    );
}
