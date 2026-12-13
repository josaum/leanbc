#![no_std]
extern crate alloc;

pub mod digest;
#[cfg(feature = "skeleton")]
pub mod skeleton;
pub mod taint;

pub use digest::{CorpusIndex, DeclDigest, PreApoptosisAnalyzer};
#[cfg(feature = "skeleton")]
pub use skeleton::export_skeleton;
pub use taint::{AxiomTaint, decl_flags};

#[cfg(test)]
mod tests {
    use super::*;
    #[cfg(feature = "skeleton")]
    use alloc::string::String;
    use alloc::vec;
    use lbc_isa::decl::{AxiomVal, ConstantHeader, DefinitionVal, TheoremVal};
    use lbc_isa::{
        BinderInfo, Bundle, CodeOffset, ConstId, ConstantInfo, DefinitionSafety, ReducibilityHints,
    };
    use lbc_vm::WellKnown;

    #[test]
    fn axiom_taint_or_and_spill_bit_300() {
        let mut a = AxiomTaint::default();
        a.set_bit(AxiomTaint::BIT_PROPEXT);
        a.set_bit(12);
        a.set_bit(300);

        let mut b = AxiomTaint::default();
        b.set_bit(AxiomTaint::BIT_SORRY_AX);
        b.set_bit(300);
        b.set_bit(512);

        a.or_assign(&b);
        assert!(a.uses_std_axioms());
        assert!(a.uses_propext());
        assert!(!a.uses_choice());
        assert!(a.uses_sorry());
        assert!(a.uses_custom_axiom());
        assert!(a.has_bit(12));
        assert!(a.has_bit(300));
        assert!(a.has_bit(512));
        assert_eq!(a.spill, vec![300, 512]);
    }

    #[test]
    fn custom_axiom_indices_skip_reserved_bits_and_span_words_and_spill() {
        let mut taint = AxiomTaint::default();
        for bit in [300, 256, 255, 192, 191, 128, 127, 64, 63, 4, 3, 2, 1, 0] {
            taint.set_bit(bit);
        }

        let mut indices = vec![];
        taint.custom_axiom_indices(&mut indices);
        assert_eq!(indices, [0, 59, 60, 123, 124, 187, 188, 251, 252, 296]);
    }

    #[test]
    fn dependency_cone_bfs_on_four_decl_graph() {
        let mut b = Bundle::new();
        let prop = b.arena.mk_sort(b.arena.lvl_zero());
        let c0 = ConstId(0);
        let c1 = ConstId(1);
        let c2 = ConstId(2);
        let c3 = ConstId(3);
        let e0 = b.arena.mk_const(c0, &[]);
        let e1 = b.arena.mk_const(c1, &[]);
        let e2 = b.arena.mk_const(c2, &[]);
        let x = b.arena.mk_name_path("x");
        // c0: axiom P : Prop
        // c1: axiom hp : P          (type_deps = [c0])
        // c2: def q : Prop := P     (proof_deps = [c0])
        // c3: theorem t : q := hp   (type_deps = [c2], proof_deps = [c1])
        b.decls.push(ConstantInfo::Axiom(AxiomVal {
            header: ConstantHeader {
                id: c0,
                name: b.arena.mk_name_path("P"),
                level_params: vec![],
                ty: prop,
            },
            is_unsafe: false,
        }));
        b.decls.push(ConstantInfo::Axiom(AxiomVal {
            header: ConstantHeader {
                id: c1,
                name: b.arena.mk_name_path("hp"),
                level_params: vec![],
                ty: e0,
            },
            is_unsafe: false,
        }));
        b.decls.push(ConstantInfo::Def(DefinitionVal {
            header: ConstantHeader {
                id: c2,
                name: b.arena.mk_name_path("q"),
                level_params: vec![],
                ty: prop,
            },
            value: e0,
            code: CodeOffset::NONE,
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Safe,
        }));
        b.decls.push(ConstantInfo::Thm(TheoremVal {
            header: ConstantHeader {
                id: c3,
                name: b.arena.mk_name_path("t"),
                level_params: vec![],
                ty: e2,
            },
            value: e1,
        }));
        let _ = x;

        let wk = WellKnown::resolve(&b.arena, &b.decls);
        let mut idx = CorpusIndex::new();
        let mut ana = PreApoptosisAnalyzer::new();
        for d in &b.decls {
            ana.analyze_and_record(&b.arena, &wk, &mut idx, d);
        }

        let type_only = idx.extract_dependency_cone(c3, false);
        assert_eq!(type_only, vec![c3, c2]);

        let full = idx.extract_dependency_cone(c3, true);
        assert_eq!(full, vec![c3, c2, c1, c0]);

        let d3 = idx.get(c3).unwrap();
        assert_ne!(d3.flags & decl_flags::USES_CUSTOM_AXIOM, 0);
        assert_eq!(idx.custom_axioms, vec![c0, c1]);
    }

    #[cfg(feature = "skeleton")]
    #[test]
    fn skeleton_exports_theorem_type_and_omits_proof_term() {
        let mut b = Bundle::new();
        let prop = b.arena.mk_sort(b.arena.lvl_zero());
        let p_id = ConstId(0);
        let secret_proof_id = ConstId(1);
        let d_id = ConstId(2);
        let thm_id = ConstId(3);
        let p_e = b.arena.mk_const(p_id, &[]);
        let sp_e = b.arena.mk_const(secret_proof_id, &[]);

        b.decls.push(ConstantInfo::Axiom(AxiomVal {
            header: ConstantHeader {
                id: p_id,
                name: b.arena.mk_name_path("MyProp"),
                level_params: vec![],
                ty: prop,
            },
            is_unsafe: false,
        }));
        b.decls.push(ConstantInfo::Axiom(AxiomVal {
            header: ConstantHeader {
                id: secret_proof_id,
                name: b.arena.mk_name_path("SECRET_PROOF_WITNESS"),
                level_params: vec![],
                ty: p_e,
            },
            is_unsafe: false,
        }));
        b.decls.push(ConstantInfo::Def(DefinitionVal {
            header: ConstantHeader {
                id: d_id,
                name: b.arena.mk_name_path("aliasP"),
                level_params: vec![],
                ty: prop,
            },
            value: p_e,
            code: CodeOffset::NONE,
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Safe,
        }));
        b.decls.push(ConstantInfo::Thm(TheoremVal {
            header: ConstantHeader {
                id: thm_id,
                name: b.arena.mk_name_path("main_thm"),
                level_params: vec![],
                ty: b.arena.mk_const(d_id, &[]),
            },
            value: sp_e,
        }));

        let wk = WellKnown::resolve(&b.arena, &b.decls);
        let mut idx = CorpusIndex::new();
        let mut ana = PreApoptosisAnalyzer::new();
        for d in &b.decls {
            ana.analyze_and_record(&b.arena, &wk, &mut idx, d);
        }

        let mut out = String::new();
        export_skeleton(&b.arena, &b.decls, &idx, &[p_id, d_id, thm_id], &mut out).unwrap();
        assert!(out.contains("theorem main_thm : aliasP"), "got:\n{out}");
        assert!(
            out.contains("def aliasP : Sort(0) := MyProp"),
            "got:\n{out}"
        );
        assert!(
            !out.contains("SECRET_PROOF_WITNESS"),
            "proof term leaked into skeleton:\n{out}"
        );
        assert!(out.contains("CUSTOM_AXIOM_TAINT"), "got:\n{out}");
    }

    #[test]
    fn unused_proof_hyp_positive_and_negative_cases() {
        let mut b = Bundle::new();
        let prop = b.arena.mk_sort(b.arena.lvl_zero());
        let p_id = ConstId(0);
        let hp_id = ConstId(1);
        let p_e = b.arena.mk_const(p_id, &[]);
        let hp_e = b.arena.mk_const(hp_id, &[]);
        let n_h = b.arena.mk_name_path("h");
        let n_imp = b.arena.mk_name_path("a");
        let b0 = b.arena.mk_bvar(0);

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
                ty: p_e,
            },
            is_unsafe: false,
        }));

        // Positive case: `fun (h : P) => hp` (default binder `h` is NEVER used!).
        let unused_proof = b.arena.mk_lam(n_h, p_e, hp_e, BinderInfo::Default);
        let pi_pp = b.arena.mk_pi(n_h, p_e, p_e, BinderInfo::Default);
        let thm_unused = ConstantInfo::Thm(TheoremVal {
            header: ConstantHeader {
                id: ConstId(2),
                name: b.arena.mk_name_path("thm_unused"),
                level_params: vec![],
                ty: pi_pp,
            },
            value: unused_proof,
        });
        b.decls.push(thm_unused);

        // Negative case: `fun {a : Prop} (h : a) => h` (implicit `a` unused in body, default `h` IS used!).
        let lam_used_inner = b.arena.mk_lam(n_h, b0, b0, BinderInfo::Default);
        let used_proof = b
            .arena
            .mk_lam(n_imp, prop, lam_used_inner, BinderInfo::Implicit);
        let pi_used_inner = b.arena.mk_pi(n_h, b0, b0, BinderInfo::Default);
        let pi_used = b
            .arena
            .mk_pi(n_imp, prop, pi_used_inner, BinderInfo::Implicit);
        let thm_used = ConstantInfo::Thm(TheoremVal {
            header: ConstantHeader {
                id: ConstId(3),
                name: b.arena.mk_name_path("thm_used"),
                level_params: vec![],
                ty: pi_used,
            },
            value: used_proof,
        });
        b.decls.push(thm_used);

        let wk = WellKnown::resolve(&b.arena, &b.decls);
        let mut idx = CorpusIndex::new();
        let mut ana = PreApoptosisAnalyzer::new();
        for d in &b.decls {
            ana.analyze_and_record(&b.arena, &wk, &mut idx, d);
        }

        let d_unused = idx.get(ConstId(2)).unwrap();
        assert_ne!(
            d_unused.flags & decl_flags::UNUSED_PROOF_HYP,
            0,
            "expected UNUSED_PROOF_HYP on thm_unused"
        );

        let d_used = idx.get(ConstId(3)).unwrap();
        assert_eq!(
            d_used.flags & decl_flags::UNUSED_PROOF_HYP,
            0,
            "unexpected UNUSED_PROOF_HYP on thm_used"
        );
    }
}
