use lbc_analyze::{CorpusIndex, PreApoptosisAnalyzer, decl_flags};
use lbc_isa::decl::{AxiomVal, ConstantHeader, TheoremVal};
use lbc_isa::{BinderInfo, Bundle, ConstId, ConstantInfo};
use lbc_kernel::{KernelScratch, LbcStreamSession, VerifyOptions};

#[test]
fn lbc_callback_contract_digests_perm_body_after_scratch_apoptosis() {
    // Bundle: `axiom P : Prop`, `axiom hp : P`, `theorem vac : P -> P := fun (h : P) => hp`
    let mut b = Bundle::new();
    let prop = b.arena.mk_sort(b.arena.lvl_zero());
    let p_id = ConstId(0);
    let hp_id = ConstId(1);
    let vac_id = ConstId(2);
    let p_c = b.arena.mk_const(p_id, &[]);
    let hp_c = b.arena.mk_const(hp_id, &[]);
    let h_name = b.arena.mk_name_path("h");
    let pi_pp = b.arena.mk_pi(h_name, p_c, p_c, BinderInfo::Default);
    let lam_vac = b.arena.mk_lam(h_name, p_c, hp_c, BinderInfo::Default);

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
            id: hp_id,
            name: b.arena.mk_name_path("hp"),
            level_params: vec![],
            ty: p_c,
        },
        is_unsafe: false,
    }));
    b.decls.push(ConstantInfo::Thm(TheoremVal {
        header: ConstantHeader {
            id: vac_id,
            name: b.arena.mk_name_path("vac"),
            level_params: vec![],
            ty: pi_pp,
        },
        value: lam_vac,
    }));

    let bytes = b.encode();
    let mut scratch = KernelScratch::new();
    let mut corpus = CorpusIndex::new();
    let mut analyzer = PreApoptosisAnalyzer::new();
    let mut scratch_lens = Vec::new();

    LbcStreamSession::verify_lbc_slice_with_scratch_cb(
        &bytes,
        &mut scratch,
        VerifyOptions::default(),
        |arena, decls, wk, idx| {
            scratch_lens.push((idx, arena.scratch_exprs.len()));
            analyzer.analyze_and_record(arena, wk, &mut corpus, &decls[idx]);
        },
    )
    .expect("bundle should verify");

    assert_eq!(scratch_lens.len(), 3);
    for &(idx, slen) in &scratch_lens {
        assert_eq!(
            slen, 0,
            "expected per-decl apoptosis before .lbc on_verified callback for decl {idx}"
        );
    }

    let d_vac = corpus.get(vac_id).expect("digest for vac");
    assert!(
        d_vac.dag_nodes > 1,
        "expected multi-node proof DAG for vac, got {}",
        d_vac.dag_nodes
    );
    assert_ne!(
        d_vac.flags & decl_flags::UNUSED_PROOF_HYP,
        0,
        "expected UNUSED_PROOF_HYP on vac"
    );
    assert_ne!(
        d_vac.flags & decl_flags::USES_CUSTOM_AXIOM,
        0,
        "expected USES_CUSTOM_AXIOM on vac"
    );
}
