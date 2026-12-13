mod bit_assign;
mod grammar_miner;
mod isa;
mod jepa_dag;
mod kernel_pareto;
mod lejepa;
mod mdl_miner;
mod prover;
mod rewrite_miner;
mod struct_lift;

use bit_assign::{
    OpcodeSpec, emit_lbc_isa_rust, optimize_and_ablate_bit_assignment, run_algebraic_self_checks,
};
use grammar_miner::mine_and_certify_dag_repair;
use isa::{ExprId, ExprTag, OleanBridge, ProfileArena};
use jepa_dag::{LbcjDataset, run_dag_lejepa_ablation};
use kernel_pareto::{DeclCoverageRecord, KernelHook, format_hook_set, solve_kernel_pareto};
use lbc_kernel::{KernelError, VerifyOptions};
use lbc_olean::{OleanStreamSession, default_lean_search_paths};
use lbc_pack::{
    CORE_TAG_COUNT, CarrierKind, ChainOptions, CompiledGrammarRule, DagCodecSpec, ExtensionPack,
    PackedCarrier, PatNode as PackPatNode, RawExprNode, decode_extension_pack, decode_lbc2_dag,
    decode_lbc3_chained, emit_specialized_tiny_encoder_rs, encode_extension_pack, encode_lbc2_dag,
    encode_lbc3_chained, verify_dag_lossless_roundtrip,
};
use lbc_vm::VmError;
use lejepa::{BytecodePair, extract_decl_bytecode_pair, run_lejepa_ablation};
use mdl_miner::{mine_and_certify_mdl_macros, op_props};
use rewrite_miner::mine_and_certify_rewrites;
use struct_lift::{AlgebraicCarrier, discover_structural_liftings};
use std::path::{Path, PathBuf};
use std::time::Instant;

/// Builds a synthetic Lean-like hash-consed DAG mirroring `Init`/`BenchSuite`/`CliffordWittSFAP`
/// patterns so `lbc-profile` self-tests out of the box before wiring `lbc-olean`.
fn build_demo_lean_corpus() -> (ProfileArena, Vec<ExprId>) {
    let mut a = ProfileArena::new();
    let nat = a.add_const_name("Nat");
    let nat_add = a.add_const_name("Nat.add");
    let eq = a.add_const_name("Eq");
    let char_ty = a.add_const_name("Char");
    let char_of_nat = a.add_const_name("Char.ofNat");
    let list_cons = a.add_const_name("List.cons");
    let list_nil = a.add_const_name("List.nil");
    let str_of_list = a.add_const_name("String.ofList");
    let and_c = a.add_const_name("And");
    let prod_c = a.add_const_name("Prod");

    let e_nat = a.mk_const(nat, 0, 0);
    let e_char = a.mk_const(char_ty, 0, 0);
    let e_nil_char = {
        let nil = a.mk_const(list_nil, 0, 1);
        a.mk_app(nil, e_char)
    };

    let mut roots = Vec::new();
    for i in 0u32..400 {
        let x = a.mk_bvar(0);
        let y = a.mk_bvar(1);
        let lit = a.mk_lit_nat((i % 97) as u64);

        // `Eq.{1} Nat (Nat.add #0 #1) (Nat.add #1 #0)`
        let c_add = a.mk_const(nat_add, 0, 0);
        let lhs = {
            let t = a.mk_app(c_add, x);
            a.mk_app(t, y)
        };
        let rhs = {
            let t = a.mk_app(c_add, y);
            a.mk_app(t, lit)
        };
        let c_eq = a.mk_const(eq, 1, 1);
        let eq1 = a.mk_app(c_eq, e_nat);
        let eq2 = a.mk_app(eq1, lhs);
        let eq3 = a.mk_app(eq2, rhs);

        // Curried `∀ (x : Nat) (y : Nat), Eq ...`
        let pi_in = a.mk_binder(ExprTag::Pi, e_nat, eq3, 0);
        let pi_out = a.mk_binder(ExprTag::Pi, e_nat, pi_in, 0);
        roots.push(pi_out);

        // `String.ofList (List.cons Char (Char.ofNat n) ...)`
        if i % 4 == 0 {
            let mut list = e_nil_char;
            for ch in [104u64, 105, 33, (65 + (i % 26)) as u64] {
                let c_ofnat = a.mk_const(char_of_nat, 0, 0);
                let l = a.mk_lit_nat(ch);
                let chr = a.mk_app(c_ofnat, l);
                let cons = a.mk_const(list_cons, 0, 1);
                let t1 = a.mk_app(cons, e_char);
                let t2 = a.mk_app(t1, chr);
                list = a.mk_app(t2, list);
            }
            let sol = a.mk_const(str_of_list, 0, 0);
            roots.push(a.mk_app(sol, list));
        }

        // `And (Prod.0 #0) (Prod.1 #1)`
        if i % 3 == 0 {
            let p0 = a.mk_proj(prod_c, 0, x);
            let p1 = a.mk_proj(prod_c, 1, y);
            let c_and = a.mk_const(and_c, 0, 0);
            let a1 = a.mk_app(c_and, p0);
            let a2 = a.mk_app(a1, p1);
            let lam_in = a.mk_binder(ExprTag::Lam, e_nat, a2, 0);
            let lam_out = a.mk_binder(ExprTag::Lam, e_nat, lam_in, 0);
            roots.push(lam_out);
        }
    }
    (a, roots)
}

fn core_opcode_specs_with_weights(weights: Option<&[u64; 12]>, free_core: bool) -> Vec<OpcodeSpec> {
    let w = |tag: usize, fallback: u64| -> u64 {
        weights.map_or(fallback, |arr| arr[tag].max(1))
    };
    let pin = |code: u8| -> Option<u8> { if free_core { None } else { Some(code) } };
    let mut out = vec![
        OpcodeSpec {
            name: "BVar".into(),
            props: op_props::HAS_LITERAL_OR_IDX,
            weight: w(ExprTag::BVar as usize, 5000),
            fixed_code: pin(0),
        },
        OpcodeSpec {
            name: "FVar".into(),
            props: op_props::HAS_LITERAL_OR_IDX,
            weight: w(ExprTag::FVar as usize, 2000),
            fixed_code: pin(1),
        },
        OpcodeSpec {
            name: "Sort".into(),
            props: op_props::HAS_LITERAL_OR_IDX,
            weight: w(ExprTag::Sort as usize, 1500),
            fixed_code: pin(2),
        },
        OpcodeSpec {
            name: "Const".into(),
            props: op_props::HAS_CONST_REF,
            weight: w(ExprTag::Const as usize, 9000),
            fixed_code: pin(3),
        },
        OpcodeSpec {
            name: "App".into(),
            props: op_props::IS_APP_FAMILY | op_props::ARITY_BIT1,
            weight: w(ExprTag::App as usize, 18000),
            fixed_code: pin(4),
        },
        OpcodeSpec {
            name: "Lam".into(),
            props: op_props::HAS_BINDER | op_props::ARITY_BIT1,
            weight: w(ExprTag::Lam as usize, 4500),
            fixed_code: pin(5),
        },
        OpcodeSpec {
            name: "Pi".into(),
            props: op_props::HAS_BINDER | op_props::ARITY_BIT1,
            weight: w(ExprTag::Pi as usize, 6000),
            fixed_code: pin(6),
        },
        OpcodeSpec {
            name: "Let".into(),
            props: op_props::HAS_BINDER | op_props::ARITY_BIT0 | op_props::ARITY_BIT1,
            weight: w(ExprTag::Let as usize, 1200),
            fixed_code: pin(7),
        },
        OpcodeSpec {
            name: "Proj".into(),
            props: op_props::HAS_CONST_REF | op_props::IS_STRUCTURAL_PROJ | op_props::ARITY_BIT0,
            weight: w(ExprTag::Proj as usize, 1800),
            fixed_code: pin(8),
        },
        OpcodeSpec {
            name: "LitNat".into(),
            props: op_props::HAS_LITERAL_OR_IDX,
            weight: w(ExprTag::LitNat as usize, 1000),
            fixed_code: pin(9),
        },
    ];
    if let Some(arr) = weights {
        if arr[ExprTag::LitStr as usize] > 0 {
            out.push(OpcodeSpec {
                name: "LitStr".into(),
                props: op_props::HAS_LITERAL_OR_IDX,
                weight: arr[ExprTag::LitStr as usize],
                fixed_code: pin(10),
            });
        }
        if arr[ExprTag::LitNatBig as usize] > 0 {
            out.push(OpcodeSpec {
                name: "LitNatBig".into(),
                props: op_props::HAS_LITERAL_OR_IDX,
                weight: arr[ExprTag::LitNatBig as usize],
                fixed_code: pin(11),
            });
        }
    }
    out
}

fn default_hooks() -> Vec<KernelHook> {
    vec![
        KernelHook {
            id: 0,
            name: "TailCallFlatten",
            // Measured exact incremental bare WASM TCB delta (`193,142 B - 190,274 B`).
            wasm_bytes: 2_868,
            tcb_loc: 113,
        },
        KernelHook {
            id: 1,
            name: "StringOfList",
            wasm_bytes: 2_400,
            tcb_loc: 90,
        },
        KernelHook {
            id: 2,
            name: "StructEta",
            wasm_bytes: 2_900,
            tcb_loc: 110,
        },
        KernelHook {
            id: 3,
            name: "BitVecInt64Fast",
            wasm_bytes: 4_600,
            tcb_loc: 175,
        },
        KernelHook {
            id: 4,
            name: "PropProofIrrel",
            wasm_bytes: 1_900,
            tcb_loc: 70,
        },
    ]
}

fn run_demo_mode(max_macros: usize, sa_iters: usize, free_core: bool, compare_v2: bool) {
    let hooks = default_hooks();
    let mut decl_records = Vec::new();
    for _ in 0..9925 {
        decl_records.push(DeclCoverageRecord {
            req_hooks_mask: 0,
            weight: 1,
            speedup_mask: 0,
            steps_saved: 0,
        });
    }
    // Simulated `CliffordWittSFAP` / Mathlib boundary declarations
    for _ in 0..140 {
        decl_records.push(DeclCoverageRecord {
            req_hooks_mask: 1 << 0,
            weight: 12,
            speedup_mask: 1 << 0,
            steps_saved: 85_000,
        }); // Int64.zero_div class
    }
    for _ in 0..95 {
        decl_records.push(DeclCoverageRecord {
            req_hooks_mask: 1 << 1,
            weight: 5,
            speedup_mask: 1 << 1,
            steps_saved: 24_000,
        }); // String.rawEndPos_empty class
    }
    for _ in 0..60 {
        decl_records.push(DeclCoverageRecord {
            req_hooks_mask: (1 << 0) | (1 << 3),
            weight: 8,
            speedup_mask: 1 << 3,
            steps_saved: 120_000,
        });
    }
    for _ in 0..45 {
        decl_records.push(DeclCoverageRecord {
            req_hooks_mask: (1 << 2) | (1 << 4),
            weight: 15,
            speedup_mask: 0,
            steps_saved: 0,
        });
    }

    let (arena, roots) = build_demo_lean_corpus();
    run_three_layer_report(
        &hooks,
        &decl_records,
        arena,
        &roots,
        None,
        max_macros,
        sa_iters,
        free_core,
        compare_v2,
    );
}

struct RealOleanProfile {
    session: OleanStreamSession,
    arena: ProfileArena,
    roots: Vec<ExprId>,
    tag_frequencies: [u64; 12],
    decl_records: Vec<DeclCoverageRecord>,
    bytecode_pairs: Vec<BytecodePair>,
    lbcj_dataset: Option<LbcjDataset>,
    modules_streamed: usize,
    decls_total: usize,
    decls_ok: usize,
    halted_decls: Vec<(String, String, u64)>,
    total_vm_steps: u64,
    elapsed_ms: f64,
}

fn stream_real_olean_corpora(
    inputs: &[PathBuf],
    extra_search_paths: &[PathBuf],
    verify: bool,
    collect_lejepa: bool,
    collect_lbcj: bool,
    jepa_max_nodes: usize,
    skip_profile_arena: bool,
) -> Result<RealOleanProfile, String> {
    let t0 = Instant::now();
    let mut sess = OleanStreamSession::new(VerifyOptions::default());
    sess.verify_enabled = verify;
    sess.analyze_enabled = false;
    sess.digest_enabled = false;

    let mut search_paths: Vec<PathBuf> = extra_search_paths.to_vec();
    for inp in inputs {
        if let Some(parent) = inp.parent()
            && !parent.as_os_str().is_empty()
            && !search_paths.contains(&parent.to_path_buf())
        {
            search_paths.push(parent.to_path_buf());
        }
        // Also detect `.lake/build/lib/lean` root if `inp` sits nested inside one.
        for anc in inp.ancestors() {
            if anc.ends_with("lib/lean") && !search_paths.contains(&anc.to_path_buf()) {
                search_paths.push(anc.to_path_buf());
            }
            let pkg_dir = anc.join(".lake/packages");
            if pkg_dir.is_dir()
                && let Ok(entries) = std::fs::read_dir(&pkg_dir)
            {
                for ent in entries.flatten() {
                    let lib = ent.path().join(".lake/build/lib/lean");
                    if lib.is_dir() && !search_paths.contains(&lib) {
                        search_paths.push(lib);
                    }
                }
            }
        }
    }
    for p in default_lean_search_paths() {
        if !search_paths.contains(&p) {
            search_paths.push(p);
        }
    }

    let mut profile_arena = ProfileArena::new();
    let mut roots: Vec<ExprId> = Vec::with_capacity(32_768);
    let mut bridge = OleanBridge::new();
    let mut decl_records: Vec<DeclCoverageRecord> = Vec::with_capacity(16_384);
    let mut bytecode_pairs: Vec<BytecodePair> = Vec::new();
    let mut lbcj_dataset: Option<LbcjDataset> = if collect_lbcj {
        Some(LbcjDataset::new(jepa_max_nodes))
    } else {
        None
    };
    let mut halted_decls: Vec<(String, String, u64)> = Vec::new();
    let mut decls_ok = 0usize;

    for inp in inputs {
        sess.stream_module_graph_profile(inp, &search_paths, true, |src_arena, _wk, ev| {
            let feats = if !skip_profile_arena {
                bridge.ingest_decl(&mut profile_arena, src_arena, ev.decl, &mut roots)
            } else {
                isa::DeclIngestFeatures {
                    has_lit_str: false,
                    has_proj: false,
                    touches_bitvec_or_sint64: false,
                }
            };
            if collect_lejepa
                && let Some(pair) =
                    extract_decl_bytecode_pair(src_arena, ev.decl, ev.vm_steps, ev.whnf_calls)
            {
                bytecode_pairs.push(pair);
            }
            if let Some(ds) = lbcj_dataset.as_mut() {
                ds.record_decl(src_arena, ev.decl, ev.vm_steps, ev.whnf_calls);
            }
            let decl_name = src_arena.format_name(ev.decl.header().name);
            let is_thm = matches!(ev.decl, lbc_isa::ConstantInfo::Thm(_));

            let mut req_mask = 0u32;
            let mut speedup_mask = 0u32;
            let mut steps_saved = 0u64;
            let mut weight = 1u64;

            // Hook indices match `default_hooks()`:
            // 0: TailCallFlatten, 1: StringOfList, 2: StructEta, 3: BitVecInt64Fast, 4: PropProofIrrel
            match ev.result {
                Ok(()) => {
                    decls_ok += 1;
                    if feats.has_lit_str && ev.vm_steps > 0 {
                        req_mask |= 1 << 1; // StringOfList (active in leanbc v4.36.0)
                        speedup_mask |= 1 << 1;
                        steps_saved = steps_saved.saturating_add(ev.vm_steps / 2);
                        weight = weight.max(4);
                    }
                    if feats.has_proj && ev.vm_steps >= 256 {
                        req_mask |= 1 << 2; // StructEta / unit-like (active in leanbc v4.36.0)
                        weight = weight.max(3);
                    }
                    if is_thm && ev.vm_steps >= 512 {
                        req_mask |= 1 << 4; // PropProofIrrel (active in leanbc v4.36.0)
                        weight = weight.max(2);
                    }
                    if feats.touches_bitvec_or_sint64 && ev.vm_steps >= 1_000 {
                        speedup_mask |= 1 << 3; // BitVecInt64Fast speedup opportunity
                        steps_saved = steps_saved.saturating_add((ev.vm_steps * 3) / 4);
                        weight = weight.max(6);
                    } else if ev.vm_steps >= 5_000 {
                        speedup_mask |= 1 << 0; // TailCallFlatten frame/step speedup
                        steps_saved = steps_saved.saturating_add(ev.vm_steps / 4);
                        weight = weight.max(4);
                    }
                }
                Err(kerr) => {
                    let detail = match kerr {
                        KernelError::TypeMismatch {
                            expected, actual, ..
                        } => {
                            fn fmt_brief(
                                a: &lbc_isa::Arena,
                                names: &[String],
                                e: lbc_isa::ExprId,
                                d: usize,
                            ) -> String {
                                if d == 0 {
                                    return String::from("…");
                                }
                                match a.expr_kind(e) {
                                    lbc_isa::ExprKind::BVar(i) => format!("#{i}"),
                                    lbc_isa::ExprKind::FVar(i) => format!("@fv{i}"),
                                    lbc_isa::ExprKind::Sort(l) => format!("Sort({l:?})"),
                                    lbc_isa::ExprKind::Const { id, levels } => {
                                        let nm = names
                                            .get(id.0 as usize)
                                            .map(String::as_str)
                                            .filter(|s| !s.is_empty())
                                            .unwrap_or("?");
                                        if levels.is_empty() {
                                            format!("{nm}(c{})", id.0)
                                        } else {
                                            format!("{nm}.{{{levels:?}}}(c{})", id.0)
                                        }
                                    }
                                    lbc_isa::ExprKind::App { fn_expr, arg } => format!(
                                        "({} {})",
                                        fmt_brief(a, names, fn_expr, d - 1),
                                        fmt_brief(a, names, arg, d - 1)
                                    ),
                                    lbc_isa::ExprKind::Lam {
                                        binder_type, body, ..
                                    } => format!(
                                        "(λ:{} => {})",
                                        fmt_brief(a, names, binder_type, d - 1),
                                        fmt_brief(a, names, body, d - 1)
                                    ),
                                    lbc_isa::ExprKind::Pi {
                                        binder_type, body, ..
                                    } => format!(
                                        "(Π:{} → {})",
                                        fmt_brief(a, names, binder_type, d - 1),
                                        fmt_brief(a, names, body, d - 1)
                                    ),
                                    lbc_isa::ExprKind::Let { val, body, .. } => format!(
                                        "(let {} in {})",
                                        fmt_brief(a, names, val, d - 1),
                                        fmt_brief(a, names, body, d - 1)
                                    ),
                                    lbc_isa::ExprKind::Proj {
                                        type_id,
                                        field_idx,
                                        struct_expr,
                                    } => format!(
                                        "({}.{field_idx} {})",
                                        names
                                            .get(type_id.0 as usize)
                                            .map(String::as_str)
                                            .unwrap_or("?"),
                                        fmt_brief(a, names, struct_expr, d - 1)
                                    ),
                                    lbc_isa::ExprKind::LitNatSmall(v) => format!("{v}"),
                                    lbc_isa::ExprKind::LitNatBig(_) => String::from("<bignat>"),
                                    lbc_isa::ExprKind::LitStr(s) => format!("{:?}", a.get_str(s)),
                                }
                            }
                            let mut diffs = Vec::new();
                            fn collect_diffs(
                                a: &lbc_isa::Arena,
                                names: &[String],
                                e1: lbc_isa::ExprId,
                                e2: lbc_isa::ExprId,
                                path: &str,
                                out: &mut Vec<String>,
                            ) {
                                if e1 == e2 || out.len() >= 12 {
                                    return;
                                }
                                let mut s1 = Vec::new();
                                let mut h1 = e1;
                                while let lbc_isa::ExprKind::App { fn_expr, arg } = a.expr_kind(h1) {
                                    s1.push(arg);
                                    h1 = fn_expr;
                                }
                                s1.reverse();
                                let mut s2 = Vec::new();
                                let mut h2 = e2;
                                while let lbc_isa::ExprKind::App { fn_expr, arg } = a.expr_kind(h2) {
                                    s2.push(arg);
                                    h2 = fn_expr;
                                }
                                s2.reverse();
                                if h1 == h2 && s1.len() == s2.len() && !s1.is_empty() {
                                    for (idx, (&a1, &a2)) in s1.iter().zip(s2.iter()).enumerate() {
                                        if a1 != a2 {
                                            collect_diffs(
                                                a,
                                                names,
                                                a1,
                                                a2,
                                                &format!("{path}.arg[{idx}]"),
                                                out,
                                            );
                                        }
                                    }
                                    return;
                                }
                                match (a.expr_kind(e1), a.expr_kind(e2)) {
                                    (
                                        lbc_isa::ExprKind::Lam {
                                            binder_type: t1,
                                            body: b1,
                                            ..
                                        },
                                        lbc_isa::ExprKind::Lam {
                                            binder_type: t2,
                                            body: b2,
                                            ..
                                        },
                                    )
                                    | (
                                        lbc_isa::ExprKind::Pi {
                                            binder_type: t1,
                                            body: b1,
                                            ..
                                        },
                                        lbc_isa::ExprKind::Pi {
                                            binder_type: t2,
                                            body: b2,
                                            ..
                                        },
                                    ) => {
                                        if t1 != t2 {
                                            collect_diffs(a, names, t1, t2, &format!("{path}.ty"), out);
                                        }
                                        if b1 != b2 {
                                            collect_diffs(a, names, b1, b2, &format!("{path}.body"), out);
                                        }
                                    }
                                    _ => {
                                        out.push(format!(
                                            "\n      [{path}]\n        EXP: {}\n        ACT: {}",
                                            fmt_brief(a, names, e1, 14),
                                            fmt_brief(a, names, e2, 14),
                                        ));
                                    }
                                }
                            }
                            collect_diffs(
                                src_arena,
                                &profile_arena.const_names,
                                *expected,
                                *actual,
                                "root",
                                &mut diffs,
                            );
                            format!("{kerr}{}", diffs.join(""))
                        }
                        _ => kerr.to_string(),
                    };
                    halted_decls.push((decl_name, detail, ev.vm_steps));
                    match kerr {
                        KernelError::Vm {
                            err: VmError::CallDepthExceeded(_) | VmError::OutOfFuel,
                            ..
                        } => {
                            req_mask |= 1 << 0; // Unlocked by TailCallFlatten!
                            speedup_mask |= 1 << 0;
                            steps_saved = ev.vm_steps.max(50_000);
                            weight = 12;
                            if feats.touches_bitvec_or_sint64 {
                                speedup_mask |= 1 << 3;
                                steps_saved = steps_saved.saturating_add(75_000);
                            }
                        }
                        KernelError::RecursionLimit(_) => {
                            req_mask |= 1 << 0;
                            weight = 10;
                        }
                        _ => {
                            // Unmodeled error class -> keep outside 5-hook subset (`bit 19`).
                            req_mask |= 1 << 19;
                            weight = 10;
                        }
                    }
                }
            }

            decl_records.push(DeclCoverageRecord {
                req_hooks_mask: req_mask,
                weight,
                speedup_mask,
                steps_saved,
            });
        })
        .map_err(|e| format!("{}: {e}", inp.display()))?;
    }

    Ok(RealOleanProfile {
        arena: profile_arena,
        roots,
        tag_frequencies: bridge.tag_frequencies,
        decls_total: decl_records.len(),
        decls_ok,
        decl_records,
        bytecode_pairs,
        lbcj_dataset,
        modules_streamed: sess.summary.modules_streamed,
        halted_decls,
        total_vm_steps: sess.summary.vm_stats.bytecode_steps
            + sess.summary.vm_stats.rec_reductions
            + sess.summary.vm_stats.proj_reductions
            + sess.summary.vm_stats.quot_reductions
            + sess.summary.vm_stats.nat_fast_ops,
        elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
        session: sess,
    })
}

#[allow(clippy::too_many_arguments)]
fn run_three_layer_report(
    hooks: &[KernelHook],
    decl_records: &[DeclCoverageRecord],
    mut arena: ProfileArena,
    roots: &[ExprId],
    tag_weights: Option<&[u64; 12]>,
    max_macros: usize,
    sa_iters: usize,
    free_core: bool,
    compare_v2: bool,
) {
    // 1. LAYER A: Exact Global Pareto Frontier (Kernel Hooks vs. WASM TCB Bytes)
    let frontier = solve_kernel_pareto(hooks, decl_records, 14_000);
    println!("=== LAYER A: Exact Kernel-Hook vs. WASM TCB Pareto Frontier (budget <= 14 KB) ===");
    println!(
        "{:<8} | {:<10} | {:<13} | {:<12} | Hooks",
        "WASM B", "TCB LOC", "Decls OK", "Steps Saved"
    );
    for p in &frontier {
        println!(
            "{:<8} | {:<10} | {:>6}/{:<6} | {:<12} | {}",
            p.wasm_bytes,
            p.tcb_loc,
            p.decls_verified,
            p.total_decls,
            p.steps_saved,
            format_hook_set(hooks, p.hook_mask)
        );
    }

    // 2. LAYER B: DAG-Aware MDL Macro Dictionary Mining + Round-Trip Soundness Certification
    let mdl = mine_and_certify_mdl_macros(&mut arena, roots, max_macros);
    println!(
        "\n=== LAYER B: Certified MDL Sub-DAG Macro Dictionary (baseline={} B, {} nodes) ===",
        mdl.baseline_wire_bytes, mdl.baseline_nodes
    );
    println!(
        "{:<3} | {:<28} | {:<7} | {:<10} | {:<6} | {:<10} | Certified",
        "K", "Macro Template", "Hits", "Wire -B", "Dict B", "Net MDL B"
    );
    for (i, m) in mdl.selected.iter().enumerate() {
        println!(
            "{:<3} | {:<28} | {:<7} | {:<10} | {:<6} | {:<10} | {}/{} exact",
            i + 1,
            m.template.display_name(&arena),
            m.non_overlapping_hits,
            m.wire_bytes_saved,
            m.dict_cost_bytes,
            m.net_mdl_bytes,
            m.roundtrip_certified_witnesses,
            m.non_overlapping_hits
        );
    }
    if let Some(&(k, comp_b, dict_b, net_b, elim_n)) = mdl.pareto_curve.last() {
        let ratio = (comp_b as f64 + dict_b as f64) / (mdl.baseline_wire_bytes.max(1) as f64);
        println!(
            "MDL Knee reached at K={k}: wire+dict={}/{} B ({:.1}% of baseline, net_saved={net_b} B, nodes_eliminated={elim_n})",
            comp_b + dict_b,
            mdl.baseline_wire_bytes,
            ratio * 100.0
        );
    }

    // 3. LAYER C: Bit-Assignment Optimization (SWAR Reed-Muller ANF + Holland Schema + Order-2 Walsh)
    if compare_v2 {
        println!();
        run_layer_c_report(&arena, &mdl, tag_weights, sa_iters, false);
        println!();
        run_layer_c_report(&arena, &mdl, tag_weights, sa_iters, true);
    } else {
        println!();
        run_layer_c_report(&arena, &mdl, tag_weights, sa_iters, free_core);
    }
}

fn run_layer_c_report(
    arena: &ProfileArena,
    mdl: &mdl_miner::MdlMiningReport,
    tag_weights: Option<&[u64; 12]>,
    sa_iters: usize,
    free_core: bool,
) {
    let mut specs = core_opcode_specs_with_weights(tag_weights, free_core);
    for m in &mdl.selected {
        specs.push(OpcodeSpec {
            name: m.template.display_name(arena),
            props: m.template.semantic_props(),
            weight: m.non_overlapping_hits as u64,
            fixed_code: None,
        });
    }

    let abl = optimize_and_ablate_bit_assignment(&specs, sa_iters);
    let mode_tag = if free_core {
        "free-core .lbc v2, full 0..=255"
    } else {
        "pinned-core .lbc v1, full 0..=255"
    };
    println!(
        "=== LAYER C: Bit-Assignment 4-Way Ablation ({} opcodes; {}) ===",
        specs.len(),
        mode_tag
    );
    println!(
        "{:<22} | {:<9} | {:<12} | {:<9} | {:<12} | {:<9} | Max Deg",
        "Strategy", "Energy", "Pure Schemas", "Schema FP", "Dispatch Ops", "Raw ANF"
    );
    for (label, sc) in [
        ("Sequential (baseline)", &abl.sequential_score),
        ("Constructive O(N)", &abl.constructive_score),
        ("Order-1 Swap SA", &abl.sa_order1_score),
        ("Order-2 Walsh SA", &abl.sa_walsh_score),
    ] {
        println!(
            "{:<22} | {:>9.1} | {:>9}/8  | {:<9} | {:<12} | {:<9} | {}",
            label,
            sc.energy,
            sc.pure_holland_schemas,
            sc.total_false_positives,
            sc.total_dispatch_ops,
            sc.total_anf_gates,
            sc.max_dispatch_degree
        );
    }
    println!(
        "Walsh Order-2 telemetry: epistatic_probes={} coupled_jumps_taken={} (strict_win_over_SA1={})",
        abl.walsh_strict_epistatic_probes,
        abl.walsh_coupled_jumps_taken,
        abl.sa_walsh_score.energy < abl.sa_order1_score.energy
    );

    let (best_codes, best_score) = [
        (&abl.constructive_codes, &abl.constructive_score),
        (&abl.sa_order1_codes, &abl.sa_order1_score),
        (&abl.sa_walsh_codes, &abl.sa_walsh_score),
    ]
    .into_iter()
    .min_by(|a, b| a.1.energy.total_cmp(&b.1.energy))
    .unwrap();
    println!("\n=== CERTIFIED `lbc-isa` CODEGEN PREVIEW ({mode_tag}) ===\n");
    print!("{}", emit_lbc_isa_rust(&specs, best_codes, best_score));
}

struct PackEmitPaths {
    pack_out: Option<PathBuf>,
    lbc3_out: Option<PathBuf>,
    tiny_rs_out: Option<PathBuf>,
    corpus_label: String,
}

#[allow(clippy::too_many_arguments)]
fn run_extension_pack_report(
    mut session: OleanStreamSession,
    mut arena: ProfileArena,
    roots: &[ExprId],
    tag_weights: &[u64; 12],
    max_rules: usize,
    max_rewrites: usize,
    sa_iters: usize,
    free_core: bool,
    emit_paths: &PackEmitPaths,
) -> Result<(), String> {
    // LAYER 1: Arbitrary Syntactic Functors via Generic Bottom-Up DAG Re-Pair (ZERO hardcoded shapes!)
    let t1 = Instant::now();
    let repair = mine_and_certify_dag_repair(&mut arena, roots, max_rules);
    let t1_ms = t1.elapsed().as_secs_f64() * 1000.0;

    // Also run legacy hand-written `MacroTemplate` baseline for honest head-to-head comparison.
    let legacy = mine_and_certify_mdl_macros(&mut arena, roots, max_rules);
    let legacy_net = legacy.pareto_curve.last().map_or(0, |x| x.3);

    println!(
        "=== PACK LAYER 1: Generic DAG Re-Pair Grammar Mining ({} nodes, {:.1} ms; ZERO hardcoded templates) ===",
        repair.total_nodes, t1_ms
    );
    println!(
        "{:<3} | {:<36} | {:<5} | {:<5} | {:<8} | {:<10} | {:<6} | {:<10} | Certified",
        "#", "Discovered Functor", "Nodes", "Holes", "Hits", "Gross B", "Desc B", "Net MDL B"
    );
    for (i, r) in repair.rules.iter().enumerate() {
        println!(
            "{:<3} | {:<36} | {:<5} | {:<5} | {:<8} | {:<10} | {:<6} | {:<10} | {}/{} exact",
            i + 1,
            r.display_name,
            r.rule.core_node_count(),
            r.rule.hole_count,
            r.non_overlapping_hits,
            r.gross_bytes_saved,
            r.description_bytes,
            r.net_mdl_bytes,
            r.certified_witnesses,
            r.non_overlapping_hits
        );
    }
    let ratio = (repair.compressed_wire_bytes as f64 + repair.total_description_bytes as f64)
        / (repair.baseline_wire_bytes.max(1) as f64);
    println!(
        "DAG Re-Pair K={}: wire+desc={}/{} B ({:.1}% of baseline, net_saved={} B) vs hand-written MacroTemplate net_saved={} B (delta={:+} B)",
        repair.rules.len(),
        repair.compressed_wire_bytes + repair.total_description_bytes,
        repair.baseline_wire_bytes,
        ratio * 100.0,
        repair.total_net_mdl_saved,
        legacy_net,
        repair.total_net_mdl_saved - legacy_net,
    );

    // Feed discovered generic `GrammarRule`s directly into Layer C bit-assignment!
    let mut specs = core_opcode_specs_with_weights(Some(tag_weights), free_core);
    for r in &repair.rules {
        specs.push(OpcodeSpec {
            name: r.display_name.clone(),
            props: r.rule.semantic_props(),
            weight: r.non_overlapping_hits,
            fixed_code: None,
        });
    }
    let abl = optimize_and_ablate_bit_assignment(&specs, sa_iters);
    let (best_codes, best_sc) = [
        (&abl.constructive_codes, &abl.constructive_score),
        (&abl.sa_order1_codes, &abl.sa_order1_score),
        (&abl.sa_walsh_codes, &abl.sa_walsh_score),
    ]
    .into_iter()
    .min_by(|a, b| a.1.energy.total_cmp(&b.1.energy))
    .unwrap();
    println!(
        "Layer C on DAG Re-Pair ({} opcodes, free_core={free_core}): Sequential E={:.1} ({}/8 pure) -> Optimized E={:.1} ({}/8 pure, FP={}, DispatchOps={})\n",
        specs.len(),
        abl.sequential_score.energy,
        abl.sequential_score.pure_holland_schemas,
        best_sc.energy,
        best_sc.pure_holland_schemas,
        best_sc.total_false_positives,
        best_sc.total_dispatch_ops,
    );

    // LAYER 2: Discovered & TCB-Certified Semantic Rewrites (`L ↦ R`) via unmodified `is_def_eq`
    let (s_arena, decls, meta, code, wk, scratch) = session.env_parts_mut();
    let rw = mine_and_certify_rewrites(s_arena, decls, meta, code, wk, scratch, max_rewrites);
    println!(
        "=== PACK LAYER 2: TCB-Certified Semantic Rewrites (`is_def_eq` Gate; 0 B added trust) ==="
    );
    println!(
        "Candidates mined={} (def_shortcuts={}, thm_eq_lemmas={}) | CERTIFIED={} (def={}, thm_eq={}) | REJECTED_BY_TCB={} | {:.1} ms",
        rw.total_candidates,
        rw.def_candidates,
        rw.thm_eq_candidates,
        rw.certified_accepted,
        rw.certified_def_shortcuts,
        rw.certified_thm_eqs,
        rw.rejected_by_tcb,
        rw.certify_ms
    );
    for (i, s) in rw.samples.iter().enumerate() {
        println!(
            "  [{:>2}] {:<12} {:<36} -> head={} (arity={}, lparams={}, holes={})",
            i + 1,
            s.source_kind,
            s.source_name,
            s.head_name,
            s.arity,
            s.num_lparams,
            s.num_holes
        );
    }
    println!();

    // LAYER 3: Structural Algebraic Lifting (ZERO string-name matching!)
    let t3 = Instant::now();
    let lift = discover_structural_liftings(s_arena, decls, meta, code, wk, scratch);
    let t3_ms = t3.elapsed().as_secs_f64() * 1000.0;
    println!(
        "=== PACK LAYER 3: Structural Algebraic Lifting ({} inductives, {} Prop skipped, {:.1} ms; ZERO name checks) ===",
        lift.total_inductives, lift.prop_inductives_skipped, t3_ms
    );
    println!(
        "PeanoU64={} | Transitive->PeanoU64={} | UnboxedWrapper(Prop-erased)={} | Newtype={} | EnumTagU8={} | UnitZST={} | Empty={} | Record={} | GeneralADT={}",
        lift.peano_u64_count,
        lift.transitive_peano_u64_count,
        lift.unboxed_wrapper_count,
        lift.newtype_count,
        lift.enum_u8_count,
        lift.unit_zst_count,
        lift.empty_count,
        lift.product_record_count,
        lift.general_adt_count,
    );
    println!("Discovered hardware-liftable carriers (PeanoU64 / EnumTagU8 / Transitive PeanoU64 / Prop-erased UnboxedWrapper):");
    let mut shown = 0usize;
    for item in &lift.lifted {
        let interesting = matches!(
            item.carrier,
            AlgebraicCarrier::PeanoU64 { .. }
                | AlgebraicCarrier::EnumTagU8 { .. }
                | AlgebraicCarrier::UnboxedWrapper { .. }
        ) || item.transitive_target.starts_with("PeanoU64");
        if interesting && shown < 28 {
            let tag = match item.carrier {
                AlgebraicCarrier::PeanoU64 { .. } => "PeanoU64".to_string(),
                AlgebraicCarrier::EnumTagU8 { arity } => format!("EnumTagU8({arity})"),
                AlgebraicCarrier::UnboxedWrapper {
                    total_fields,
                    prop_fields,
                    ..
                } => format!("UnboxedWrapper(1 comp + {prop_fields}/{total_fields} Prop erased)"),
                AlgebraicCarrier::NewtypeTransparent { .. } => "NewtypeTransparent".to_string(),
                _ => format!("{:?}", item.carrier),
            };
            println!(
                "  - {:<24} | {:<46} | chain: {} => {}",
                item.name,
                tag,
                item.chain.join(" -> "),
                item.transitive_target
            );
            shown += 1;
        }
    }

    // =========================================================================
    // PACK LAYER 4: 7-STAGE MULTI-CHAINED TINY-ENCODER ABLATION (`.lbc2` + `.lbc3` + `.lbcp`)
    // Cayley -> Holland -> Hamilton -> Napier (Mirabilis Abbreviatio) -> Dirac -> Maxwell -> Shannon
    // =========================================================================
    let mut core_opcodes = [0u8; CORE_TAG_COUNT];
    core_opcodes.copy_from_slice(&best_codes[..CORE_TAG_COUNT]);
    let mut holland_schemas = [(0u8, 0u8); 8];
    for (p, slot) in holland_schemas.iter_mut().enumerate() {
        *slot = (
            best_sc.decoders[p].schema_mask,
            best_sc.decoders[p].schema_tmpl & best_sc.decoders[p].schema_mask,
        );
    }
    let mut compiled_rules = Vec::with_capacity(repair.rules.len());
    let mut rule_names = Vec::with_capacity(repair.rules.len());
    for (idx, r) in repair.rules.iter().enumerate() {
        let pnodes: Vec<PackPatNode> = r
            .rule
            .nodes
            .iter()
            .map(|&n| match n {
                grammar_miner::PatNode::Hole(h) => PackPatNode::Hole(h),
                grammar_miner::PatNode::Core {
                    tag,
                    child_len,
                    payload_a,
                    payload_b,
                    payload_c,
                } => PackPatNode::Core {
                    tag,
                    child_len,
                    payload_a,
                    payload_b,
                    payload_c,
                },
            })
            .collect();
        compiled_rules.push(CompiledGrammarRule {
            opcode: best_codes[CORE_TAG_COUNT + idx],
            hole_count: r.rule.hole_count,
            nodes: pnodes,
        });
        rule_names.push(r.display_name.clone());
    }
    let dag_spec = DagCodecSpec {
        core_opcodes,
        rules: compiled_rules,
        holland_schemas,
    };

    let raw_nodes: Vec<RawExprNode> = arena
        .nodes
        .iter()
        .map(|n| RawExprNode {
            tag: n.tag,
            flags: n.flags,
            loose_bvar_range: n.loose_bvar_range,
            a: n.a,
            b: n.b,
            c: n.c,
        })
        .collect();
    let raw_roots: Vec<u32> = roots.iter().map(|r| r.0).collect();

    let raw16_bytes = raw_nodes.len() * 16;
    let baseline_v1_bytes = repair.baseline_wire_bytes as usize;

    let t_lbc2 = Instant::now();
    let (lbc2_bytes, _lbc2_st) = encode_lbc2_dag(&raw_nodes, &raw_roots, &dag_spec);
    let lbc2_enc_ms = t_lbc2.elapsed().as_secs_f64() * 1000.0;
    let t_lbc2_d = Instant::now();
    let lbc2_dec = decode_lbc2_dag(&lbc2_bytes).map_err(|e| format!("lbc2 decode: {e}"))?;
    let lbc2_dec_ms = t_lbc2_d.elapsed().as_secs_f64() * 1000.0;
    let lbc2_ok =
        verify_dag_lossless_roundtrip(&raw_nodes, &raw_roots, &lbc2_dec.nodes, &lbc2_dec.roots);
    assert!(lbc2_ok, "lbc2 lossless roundtrip verification FAILED");

    // Honest 5-step incremental ablation of the 7-stage multi-chain!
    let stages: [(&str, ChainOptions); 5] = [
        (
            "LBC3-A: Napier + Shannon rANS only",
            ChainOptions {
                enable_cayley_grammar: false,
                enable_hamilton_dfs: false,
                enable_dirac_mtf: false,
                enable_maxwell_split: false,
            },
        ),
        (
            "LBC3-B: + Cayley DAG Re-Pair + Holland",
            ChainOptions {
                enable_cayley_grammar: true,
                enable_hamilton_dfs: false,
                enable_dirac_mtf: false,
                enable_maxwell_split: false,
            },
        ),
        (
            "LBC3-C: + Hamilton DFS Locality",
            ChainOptions {
                enable_cayley_grammar: true,
                enable_hamilton_dfs: true,
                enable_dirac_mtf: false,
                enable_maxwell_split: false,
            },
        ),
        (
            "LBC3-D: + Dirac 128-MTF + Bra-Ket",
            ChainOptions {
                enable_cayley_grammar: true,
                enable_hamilton_dfs: true,
                enable_dirac_mtf: true,
                enable_maxwell_split: false,
            },
        ),
        (
            "LBC3-FULL: + Maxwell Split (ALL 7)",
            ChainOptions::default(),
        ),
    ];

    println!(
        "\n=== PACK LAYER 4: 7-Stage Multi-Chained Tiny-Encoder Ablation ({} nodes, {} roots) ===",
        raw_nodes.len(),
        raw_roots.len()
    );
    println!(
        "{:<40} | {:>10} | {:>7} | {:>7} | {:>7} | {:>7} | Roundtrip",
        "Encoder Stage", "Bytes", "B/node", "vs 16B", "Enc ms", "Dec ms"
    );
    println!(
        "{:<40} | {:>10} | {:>7.2} | {:>6.2}x | {:>7} | {:>7} | reference",
        "Raw 16-byte ExprNode array",
        raw16_bytes,
        16.0,
        1.00,
        "-",
        "-"
    );
    println!(
        "{:<40} | {:>10} | {:>7.2} | {:>6.2}x | {:>7} | {:>7} | reference",
        "Baseline .lbc v1 wire",
        baseline_v1_bytes,
        baseline_v1_bytes as f64 / (raw_nodes.len().max(1) as f64),
        raw16_bytes as f64 / (baseline_v1_bytes.max(1) as f64),
        "-",
        "-"
    );
    println!(
        "{:<40} | {:>10} | {:>7.2} | {:>6.2}x | {:>7.1} | {:>7.1} | {}",
        "LBC2: Cayley + Holland + Delta-LEB128",
        lbc2_bytes.len(),
        lbc2_bytes.len() as f64 / (raw_nodes.len().max(1) as f64),
        raw16_bytes as f64 / (lbc2_bytes.len().max(1) as f64),
        lbc2_enc_ms,
        lbc2_dec_ms,
        if lbc2_ok { "100% EXACT" } else { "FAIL" }
    );

    let mut full_lbc3_bytes = Vec::new();
    let mut full_lbc3_stats = lbc_pack::Lbc3EncodeStats::default();
    let mut full_dec_ms = 0.0f64;

    for (idx, (label, copts)) in stages.iter().enumerate() {
        let te = Instant::now();
        let (ebytes, estats) = encode_lbc3_chained(&raw_nodes, &raw_roots, &dag_spec, *copts);
        let ems = te.elapsed().as_secs_f64() * 1000.0;
        let td = Instant::now();
        let dec = decode_lbc3_chained(&ebytes).map_err(|e| format!("lbc3 decode: {e}"))?;
        let dms = td.elapsed().as_secs_f64() * 1000.0;
        let ok = verify_dag_lossless_roundtrip(&raw_nodes, &raw_roots, &dec.nodes, &dec.roots);
        assert!(ok, "lbc3 stage `{label}` lossless roundtrip FAILED");
        println!(
            "{:<40} | {:>10} | {:>7.2} | {:>6.2}x | {:>7.1} | {:>7.1} | {}",
            label,
            ebytes.len(),
            ebytes.len() as f64 / (raw_nodes.len().max(1) as f64),
            raw16_bytes as f64 / (ebytes.len().max(1) as f64),
            ems,
            dms,
            if ok { "100% EXACT" } else { "FAIL" }
        );
        if idx + 1 == stages.len() {
            full_lbc3_bytes = ebytes;
            full_lbc3_stats = estats;
            full_dec_ms = dms;
        }
    }

    let shannon_lb = full_lbc3_stats.total_shannon_lower_bound_bytes();
    let rans_actual = full_lbc3_stats.total_rans_encoded_bytes();
    let p_d1 = 100.0 * (full_lbc3_stats.primary_delta1_hits as f64)
        / (full_lbc3_stats.primary_total_refs.max(1) as f64);
    let p_mtf = 100.0 * (full_lbc3_stats.primary_mtf_hits as f64)
        / (full_lbc3_stats.primary_total_refs.max(1) as f64);
    let s_d1 = 100.0 * (full_lbc3_stats.secondary_delta1_hits as f64)
        / (full_lbc3_stats.secondary_total_refs.max(1) as f64);
    let s_mtf = 100.0 * (full_lbc3_stats.secondary_mtf_hits as f64)
        / (full_lbc3_stats.secondary_total_refs.max(1) as f64);
    let c_mtf = 100.0 * (full_lbc3_stats.const_mtf_hits as f64)
        / (full_lbc3_stats.const_total_refs.max(1) as f64);
    let dec_mb_s = (raw16_bytes as f64 / 1_048_576.0) / (full_dec_ms.max(0.001) / 1000.0);

    println!(
        "\n[LBC3-FULL SHANNON & MAXWELL TELEMETRY] decode={:.1} MB/s (equiv 16B nodes) | live_slots={}/{} (Cayley absorbed {} nodes)",
        dec_mb_s,
        full_lbc3_stats.reachable_live_slots,
        full_lbc3_stats.orig_nodes,
        full_lbc3_stats.nodes_absorbed_by_cayley
    );
    println!(
        "  rANS channels total = {} B vs exact Shannon bound = {:.1} B (ratio = {:.4}x) | Napier raw mantissa = {} B | header = {} B",
        rans_actual,
        shannon_lb,
        (rans_actual as f64) / shannon_lb.max(1.0),
        full_lbc3_stats.mantissa_bytes,
        full_lbc3_stats.header_bytes,
    );
    println!(
        "  Dirac/Hamilton hit rates: Primary(delta1={:.1}%, MTF={:.1}%) | Secondary(delta1={:.1}%, MTF={:.1}%) | ConstId(MTF={:.1}%)",
        p_d1, p_mtf, s_d1, s_mtf, c_mtf
    );
    println!(
        "  Channel bytes: op={} B | ref_pri={} B | ref_sec={} B | const={} B | aux={} B | binfo={} B | root={} B | mantissa={} B",
        full_lbc3_stats.ch_op.encoded_bytes,
        full_lbc3_stats.ch_ref_primary.encoded_bytes,
        full_lbc3_stats.ch_ref_secondary.encoded_bytes,
        full_lbc3_stats.ch_const.encoded_bytes,
        full_lbc3_stats.ch_aux.encoded_bytes,
        full_lbc3_stats.ch_binfo.encoded_bytes,
        full_lbc3_stats.ch_root_exp.encoded_bytes,
        full_lbc3_stats.mantissa_bytes,
    );

    // Pack all 3 layers into a portable `.lbcp` binary Extension Pack and verify lossless round-trip!
    let mut packed_carriers = Vec::new();
    for item in &lift.lifted {
        let entry = match item.carrier {
            AlgebraicCarrier::PeanoU64 { .. } => Some((CarrierKind::PeanoU64, 0u16, 0u64)),
            AlgebraicCarrier::UnboxedWrapper {
                carrier_field_idx,
                erased_prop_mask,
                ..
            } => Some((
                CarrierKind::UnboxedWrapper,
                carrier_field_idx,
                erased_prop_mask,
            )),
            AlgebraicCarrier::NewtypeTransparent { .. } => {
                Some((CarrierKind::NewtypeTransparent, 0, 0))
            }
            AlgebraicCarrier::EnumTagU8 { arity } => Some((CarrierKind::EnumTagU8, arity, 0)),
            AlgebraicCarrier::UnitZeroSized { total_fields, .. } => {
                Some((CarrierKind::UnitZeroSized, total_fields, 0))
            }
            AlgebraicCarrier::EmptyUninhabited => Some((CarrierKind::EmptyUninhabited, 0, 0)),
            _ => None,
        };
        if let Some((kind, aux, erased_prop_mask)) = entry {
            packed_carriers.push(PackedCarrier {
                const_id: item.id,
                kind,
                aux,
                erased_prop_mask,
                transitive_root: item.transitive_root,
            });
        }
    }
    let ext_pack = ExtensionPack {
        dag_spec: dag_spec.clone(),
        rewrites: rw.table.rules().to_vec(),
        carriers: packed_carriers.clone(),
    };
    let lbcp_bytes = encode_extension_pack(&ext_pack);
    let lbcp_dec = decode_extension_pack(&lbcp_bytes).map_err(|e| format!("lbcp decode: {e}"))?;
    assert_eq!(ext_pack, lbcp_dec, ".lbcp ExtensionPack roundtrip FAILED");
    println!(
        "  [.lbcp Extension Pack] {} B ({} grammar rules + {} TCB-certified rewrites + {} lifted carriers; FNV-1a 64 verified 100% EXACT)",
        lbcp_bytes.len(),
        ext_pack.dag_spec.rules.len(),
        ext_pack.rewrites.len(),
        ext_pack.carriers.len(),
    );

    if let Some(p) = &emit_paths.pack_out {
        std::fs::write(p, &lbcp_bytes).map_err(|e| format!("write {}: {e}", p.display()))?;
        println!("  Wrote .lbcp pack -> {} ({} B)", p.display(), lbcp_bytes.len());
    }
    if let Some(p) = &emit_paths.lbc3_out {
        std::fs::write(p, &full_lbc3_bytes).map_err(|e| format!("write {}: {e}", p.display()))?;
        println!(
            "  Wrote .lbc3 stream -> {} ({} B)",
            p.display(),
            full_lbc3_bytes.len()
        );
    }
    if let Some(p) = &emit_paths.tiny_rs_out {
        let code = emit_specialized_tiny_encoder_rs(
            &emit_paths.corpus_label,
            &dag_spec,
            &rule_names,
            &packed_carriers,
        );
        std::fs::write(p, &code).map_err(|e| format!("write {}: {e}", p.display()))?;
        println!(
            "  Wrote specialized #![no_std] Rust tiny-encoder spec -> {} ({} B)",
            p.display(),
            code.len()
        );
    }
    Ok(())
}

fn measure_wasm_footprint_note() {
    let tcb = Path::new("/tmp/lbc_ffi_tcb.wasm");
    let full = Path::new("/tmp/lbc_ffi_full.wasm");
    if let Ok(m_tcb) = std::fs::metadata(tcb) {
        if let Ok(m_full) = std::fs::metadata(full) {
            println!(
                "[WASM TCB] /tmp/lbc_ffi_tcb.wasm = {} B ({:.1} KB) | /tmp/lbc_ffi_full.wasm = {} B (+{} B analyze sidecar)",
                m_tcb.len(),
                m_tcb.len() as f64 / 1024.0,
                m_full.len(),
                m_full.len().saturating_sub(m_tcb.len())
            );
        } else {
            println!(
                "[WASM TCB] /tmp/lbc_ffi_tcb.wasm = {} B ({:.1} KB)",
                m_tcb.len(),
                m_tcb.len() as f64 / 1024.0
            );
        }
    }
}

fn print_dag_lejepa_ablation(abl: &jepa_dag::DagLejepaAblation, dag_epochs: usize) {
    println!(
        "\n=== STRUCTURAL POST-ORDER DAG LeJEPA + STRATIFIED SIGReg (paired={} [tr={}, te={}], H={}, d={}, epochs={}) ===",
        abl.total_paired_decls,
        abl.train_decls,
        abl.test_decls,
        abl.hidden_dim,
        abl.latent_dim,
        dag_epochs,
    );
    println!(
        "[STRUCTURAL ORDER CHECK] ||f(App(f,x)) - f(App(x,f))||_2 = {:.4} (bag-of-opcodes = 0.0000)",
        abl.non_commutativity_delta
    );
    println!(
        "{:<24} | {:>7} | {:>6} | {:>6} | {:>5} | {:>6} | {:>5} | {:>5} | {:>5} | {:>5} | {:>5} | {:>5} | {:>5}",
        "Regime",
        "TestMSE",
        "GlobEP",
        "StrtEP",
        "EffRk",
        "KindSp",
        "R@1%",
        "R@10%",
        "MRR",
        "SynAU",
        "NatAU",
        "PrbR2",
        "Time"
    );
    for r in &abl.runs {
        println!(
            "{:<24} | {:>7.4} | {:>6.4} | {:>6.4} | {:>5.2} | {:>6.3} | {:>5.1} | {:>5.1} | {:>5.3} | {:>5.3} | {:>5.3} | {:>5.3} | {:>4.0}m",
            r.label,
            r.test_pred_mse,
            r.sigreg_global,
            r.sigreg_stratified,
            r.effective_rank,
            r.inter_stratum_sep,
            r.recall_at_1,
            r.recall_at_10,
            r.mrr,
            r.anomaly_auroc,
            r.unused_hyp_auroc,
            r.complexity_probe_r2,
            r.train_ms,
        );
    }

    if let Some(first) = abl.runs.first()
        && first.premise_eval.num_eval_theorems > 0
    {
        let pe0 = &first.premise_eval;
        println!(
            "\n=== PROOF-FREE PREMISE SELECTION (z_type -> prior proof_deps; eval_thms={}, cand_lib={}, random R@10={:.2}% / R@50={:.2}%) ===",
            pe0.num_eval_theorems, pe0.num_candidates, pe0.random_r10, pe0.random_r50
        );
        println!(
            "{:<24} | {:>8} | {:>8} | {:>7} | {:>9} | {:>9} | {:>8}",
            "Regime", "Cos R@10", "Cos R@50", "Cos MRR", "BilinR@10", "BilinR@50", "BilinMRR"
        );
        for r in &abl.runs {
            let p = &r.premise_eval;
            println!(
                "{:<24} | {:>7.2}% | {:>7.2}% | {:>7.3} | {:>8.2}% | {:>8.2}% | {:>8.3}",
                r.label,
                p.cos_r10,
                p.cos_r50,
                p.cos_mrr,
                p.bilin_r10,
                p.bilin_r50,
                p.bilin_mrr,
            );
        }
    }

    if let Some(best) = abl.runs.last() {
        println!(
            "\n[{}] Complexity Probe (frozen z_type -> log(raw_proof_nodes)): R2={:.3}, MAE={:.3} | Natural UNUSED_HYP AUROC={:.3} (n_unused={}, n_normal={})",
            best.label,
            best.complexity_probe_r2,
            best.complexity_probe_mae,
            best.unused_hyp_auroc,
            best.unused_hyp_n_pos,
            best.unused_hyp_n_neg,
        );
        if !best.dedup_examples.is_empty() {
            println!("[Cross-Decl PermArena Structural Nearest Neighbors (cos sim)]:");
            for (a, b, sim) in &best.dedup_examples {
                println!("  cos={sim:.4}  {a}  <->  {b}");
            }
        }
    }
    println!();
}

fn usage() {
    eprintln!(
        "lbc-profile - 3-Layer Certified MDL Byte-Encoding & Data-Driven Extension Pack Optimizer for leanbc\n\
         \n\
         USAGE:\n\
           lbc-profile [--demo] [--free-core] [--max-macros <K>] [--sa-iters <N>]\n\
           lbc-profile <file.olean>... [--pack] [--max-rewrites <M>] [--free-core] [--compare-v2] [--max-macros <K>] [--sa-iters <N>] [--no-verify] [--lean-path <dir>]\n"
    );
}

fn run_cli() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut oleans: Vec<PathBuf> = Vec::new();
    let mut extra_paths: Vec<PathBuf> = Vec::new();
    let mut max_macros: usize = 22;
    let mut max_rewrites: usize = 500;
    let mut sa_iters: usize = 25_000;
    let mut verify = true;
    let mut force_demo = false;
    let mut free_core = false;
    let mut compare_v2 = false;
    let mut pack_mode = false;
    let mut lejepa_mode = false;
    let mut jepa_dag_mode = false;
    let mut prove_mode = false;
    let mut prove_theorems: usize = 200;
    let mut prove_top_k: usize = 24;
    let mut prove_depth: usize = 3;
    let mut jepa_export_out: Option<PathBuf> = None;
    let mut jepa_load_in: Option<PathBuf> = None;
    let mut jepa_max_nodes: usize = 128;
    let mut jepa_hidden: usize = 24;
    let mut jepa_samples: usize = 2_500;
    let mut latent_dim: usize = 16;
    let mut lejepa_epochs: usize = 80;
    let mut pack_out: Option<PathBuf> = None;
    let mut lbc3_out: Option<PathBuf> = None;
    let mut tiny_rs_out: Option<PathBuf> = None;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                usage();
                return Ok(());
            }
            "--demo" => force_demo = true,
            "--free-core" => free_core = true,
            "--compare-v2" => compare_v2 = true,
            "--pack" => pack_mode = true,
            "--lejepa" => lejepa_mode = true,
            "--jepa-dag" => jepa_dag_mode = true,
            "--prove" => prove_mode = true,
            "--prove-theorems" => {
                i += 1;
                prove_theorems = args
                    .get(i)
                    .ok_or("missing <N> after --prove-theorems")?
                    .parse()
                    .map_err(|e| format!("invalid --prove-theorems: {e}"))?;
            }
            "--prove-top-k" => {
                i += 1;
                prove_top_k = args
                    .get(i)
                    .ok_or("missing <K> after --prove-top-k")?
                    .parse()
                    .map_err(|e| format!("invalid --prove-top-k: {e}"))?;
            }
            "--prove-depth" => {
                i += 1;
                prove_depth = args
                    .get(i)
                    .ok_or("missing <D> after --prove-depth")?
                    .parse()
                    .map_err(|e| format!("invalid --prove-depth: {e}"))?;
            }
            "--jepa-export" => {
                i += 1;
                jepa_export_out = Some(PathBuf::from(
                    args.get(i).ok_or("missing <out.lbcj> after --jepa-export")?,
                ));
            }
            "--jepa-load" => {
                i += 1;
                jepa_load_in = Some(PathBuf::from(
                    args.get(i).ok_or("missing <in.lbcj> after --jepa-load")?,
                ));
                jepa_dag_mode = true;
            }
            "--jepa-max-nodes" => {
                i += 1;
                jepa_max_nodes = args
                    .get(i)
                    .ok_or("missing <N> after --jepa-max-nodes")?
                    .parse()
                    .map_err(|e| format!("invalid --jepa-max-nodes: {e}"))?;
            }
            "--jepa-hidden" => {
                i += 1;
                jepa_hidden = args
                    .get(i)
                    .ok_or("missing <H> after --jepa-hidden")?
                    .parse()
                    .map_err(|e| format!("invalid --jepa-hidden: {e}"))?;
            }
            "--jepa-samples" => {
                i += 1;
                jepa_samples = args
                    .get(i)
                    .ok_or("missing <S> after --jepa-samples")?
                    .parse()
                    .map_err(|e| format!("invalid --jepa-samples: {e}"))?;
            }
            "--latent-dim" => {
                i += 1;
                latent_dim = args
                    .get(i)
                    .ok_or("missing <d> after --latent-dim")?
                    .parse()
                    .map_err(|e| format!("invalid --latent-dim: {e}"))?;
            }
            "--lejepa-epochs" => {
                i += 1;
                lejepa_epochs = args
                    .get(i)
                    .ok_or("missing <E> after --lejepa-epochs")?
                    .parse()
                    .map_err(|e| format!("invalid --lejepa-epochs: {e}"))?;
            }
            "--emit-pack" => {
                i += 1;
                pack_out = Some(PathBuf::from(
                    args.get(i).ok_or("missing <file.lbcp> after --emit-pack")?,
                ));
                pack_mode = true;
            }
            "--emit-lbc3" => {
                i += 1;
                lbc3_out = Some(PathBuf::from(
                    args.get(i).ok_or("missing <file.lbc3> after --emit-lbc3")?,
                ));
                pack_mode = true;
            }
            "--emit-tiny-encoder" => {
                i += 1;
                tiny_rs_out = Some(PathBuf::from(
                    args.get(i).ok_or("missing <out.rs> after --emit-tiny-encoder")?,
                ));
                pack_mode = true;
            }
            "--no-verify" => verify = false,
            "--max-macros" => {
                i += 1;
                max_macros = args
                    .get(i)
                    .ok_or("missing <K> after --max-macros")?
                    .parse()
                    .map_err(|e| format!("invalid --max-macros: {e}"))?;
            }
            "--max-rewrites" => {
                i += 1;
                max_rewrites = args
                    .get(i)
                    .ok_or("missing <M> after --max-rewrites")?
                    .parse()
                    .map_err(|e| format!("invalid --max-rewrites: {e}"))?;
            }
            "--sa-iters" => {
                i += 1;
                sa_iters = args
                    .get(i)
                    .ok_or("missing <N> after --sa-iters")?
                    .parse()
                    .map_err(|e| format!("invalid --sa-iters: {e}"))?;
            }
            "--lean-path" => {
                i += 1;
                extra_paths.push(PathBuf::from(
                    args.get(i).ok_or("missing <dir> after --lean-path")?,
                ));
            }
            other if other.starts_with('-') => {
                return Err(format!("unknown flag `{other}`"));
            }
            path => oleans.push(PathBuf::from(path)),
        }
        i += 1;
    }

    // 0. Run exact algebraic self-checks (Moebius256 involution + exact 2^(n-2)=4 Walsh scaling)
    run_algebraic_self_checks();
    println!(
        "[PASS] Algebraic self-checks: moebius256 involution + eval_anf256 + FWHT16 2^(n-2)=4 scaling"
    );
    measure_wasm_footprint_note();
    println!();

    if let Some(in_path) = jepa_load_in.as_ref() {
        let raw = std::fs::read(in_path).map_err(|e| format!("read {}: {e}", in_path.display()))?;
        let mut ds = LbcjDataset::read_lbcj_bytes(&raw)?;
        let names_path = in_path.with_extension("lbcj.names");
        if let Ok(txt) = std::fs::read_to_string(&names_path) {
            ds.decl_names = txt.lines().map(String::from).collect();
        }
        let dag_epochs = lejepa_epochs.clamp(6, 24);
        let abl = run_dag_lejepa_ablation(&ds, jepa_hidden, latent_dim, dag_epochs, jepa_samples)?;
        println!(
            "[LBCJ LOADED] {} ({:.2} MB, {} decls, {} nodes)",
            in_path.display(),
            raw.len() as f64 / (1024.0 * 1024.0),
            ds.decls.len(),
            ds.nodes.len(),
        );
        print_dag_lejepa_ablation(&abl, dag_epochs);
        return Ok(());
    }

    if force_demo || oleans.is_empty() {
        run_demo_mode(max_macros, sa_iters, free_core, compare_v2);
        return Ok(());
    }

    let collect_lbcj = jepa_dag_mode || jepa_export_out.is_some() || prove_mode;
    let skip_profile_arena = collect_lbcj && !pack_mode && !compare_v2;
    let mut prof = stream_real_olean_corpora(
        &oleans,
        &extra_paths,
        verify,
        lejepa_mode,
        collect_lbcj,
        jepa_max_nodes,
        skip_profile_arena,
    )?;
    println!(
        "[REAL .olean STREAM] {:.2} ms | modules={} | decls_ok={}/{} | pre_apoptosis_dag_nodes={} | roots={} | vm_steps={}",
        prof.elapsed_ms,
        prof.modules_streamed,
        prof.decls_ok,
        prof.decls_total,
        prof.arena.nodes.len(),
        prof.roots.len(),
        prof.total_vm_steps,
    );
    if !prof.halted_decls.is_empty() {
        println!(
            "[KERNEL HALTS CAPTURED FOR LAYER-A PARETO] count={}",
            prof.halted_decls.len()
        );
        for (name, reason, steps) in prof.halted_decls.iter().take(8) {
            println!("  - {name} (steps={steps}): {reason}");
        }
    }
    println!();

    if let Some(ds) = prof.lbcj_dataset.as_ref() {
        let with_proof = ds.decls.iter().filter(|d| d.proof_node_len > 0).count();
        let unused_hyp = ds
            .decls
            .iter()
            .filter(|d| (d.decl_flags & jepa_dag::DECL_FLAG_UNUSED_HYP) != 0)
            .count();
        println!(
            "[LBCJ PRE-APOPTOSIS STREAM] decls={} (with_proof={}, unused_hyp={}) | flat_postorder_nodes={} | deps={}",
            ds.decls.len(),
            with_proof,
            unused_hyp,
            ds.nodes.len(),
            ds.deps.len(),
        );
        if let Some(out_path) = jepa_export_out.as_ref() {
            let bytes = ds.write_lbcj(out_path)?;
            println!(
                "[LBCJ EXPORTED] {} ({:.2} MB, 0 B added to TCB; mmap-ready for PyTorch/Rust)",
                out_path.display(),
                bytes as f64 / (1024.0 * 1024.0),
            );
        }
        if jepa_dag_mode {
            let dag_epochs = lejepa_epochs.clamp(6, 24);
            let abl = run_dag_lejepa_ablation(
                ds,
                jepa_hidden,
                latent_dim,
                dag_epochs,
                jepa_samples,
            )?;
            print_dag_lejepa_ablation(&abl, dag_epochs);
        }
        if prove_mode {
            let dag_epochs = lejepa_epochs.clamp(6, 16);
            let cfg = prover::ProverConfig {
                max_depth: prove_depth,
                top_k: prove_top_k,
                ..prover::ProverConfig::default()
            };
            let ds_owned = ds.clone();
            let (arena, decls, meta, code, wk, scratch) = prof.session.env_parts_mut();
            let report = prover::run_bytecode_prover_ablation(
                arena,
                decls,
                meta,
                code,
                wk,
                scratch,
                &ds_owned,
                prove_theorems,
                dag_epochs,
                &cfg,
            );
            println!(
                "=== BYTECODE-NATIVE LEJEPA PROOF SEARCH ABLATION (0 B ADDED TO TCB; 100% lbc-kernel VERIFIED) ==="
            );
            println!(
                "  Corpus: {} total decls | train_prefix={} | held-out test theorems={} | depth={} top_k={} | LeJEPA+Bilin train={:.1} ms",
                report.total_decls,
                report.train_decls,
                report.eval_theorems,
                cfg.max_depth,
                cfg.top_k,
                report.train_ms,
            );
            println!(
                "  {:<24} | {:>11} | {:>7} | {:>8} | {:>9} | {:>9} | {:>9}",
                "Ranker", "Solved/Tot", "Pass@1", "Verified", "ViaPrem", "AvgNodes", "Time(ms)"
            );
            println!("  {}", "-".repeat(94));
            for r in &report.runs {
                let pct = 100.0 * (r.solved as f64) / (r.total_theorems.max(1) as f64);
                println!(
                    "  {:<24} | {:>5}/{:<5} | {:>6.2}% | {:>8} | {:>9} | {:>9.1} | {:>9.1}",
                    r.ranker.label(),
                    r.solved,
                    r.total_theorems,
                    pct,
                    r.kernel_verified,
                    r.solved_with_premise,
                    r.avg_nodes,
                    r.total_ms,
                );
            }
            if let Some(best) = report.runs.last()
                && !best.sample_solved.is_empty() {
                    println!("\n  Sample kernel-verified bytecode proofs synthesized from scratch ({}):", best.ranker.label());
                    for (tname, nodes, prem) in &best.sample_solved {
                        match prem {
                            Some(p) => println!("    [VERIFIED] {tname} ({nodes} DAG nodes, premise: {p})"),
                            None => println!("    [VERIFIED] {tname} ({nodes} DAG nodes, local CIC)"),
                        }
                    }
                }
            println!();
        }
        if !lejepa_mode && !pack_mode {
            return Ok(());
        }
    }

    if lejepa_mode {
        let rep = run_lejepa_ablation(&prof.bytecode_pairs, latent_dim, lejepa_epochs)?;
        println!(
            "=== LeJEPA + SIGReg LINEAR BYTECODE PROJECTION (pairs={} [train={}, test={}], d={}) ===",
            rep.total_pairs, rep.train_pairs, rep.test_pairs, rep.latent_dim
        );
        println!(
            "{:<30} | {:>7} | {:>7} | {:>6} | {:>7} | {:>6} | {:>6} | {:>6} | {:>6} | {:>6}",
            "Regime", "TestMSE", "SIGRegA", "EffRkA", "CovErrA", "R@1%", "R@5%", "R@10%", "MRR", "AUROC"
        );
        for m in [&rep.unregularized, &rep.sigreg_mild, &rep.sigreg_strong] {
            println!(
                "{:<30} | {:>7.4} | {:>7.4} | {:>6.2} | {:>7.3} | {:>6.1} | {:>6.1} | {:>6.1} | {:>6.3} | {:>6.3}",
                m.label,
                m.test_pred_mse,
                m.iso_a.epps_pulley_sigreg,
                m.iso_a.effective_rank,
                m.iso_a.cov_frob_err_norm,
                m.recall_at_1,
                m.recall_at_5,
                m.recall_at_10,
                m.mrr,
                m.anomaly_auroc,
            );
        }
        let s = &rep.sigreg_mild;
        println!(
            "\n[LeJEPA SIGReg λ=0.35 Geometry] View A(Statement): ||μ||={:.4}, var∈[{:.2},{:.2}], eff_rank={:.2}/{d} | View B(.lbc3 Proof): ||μ||={:.4}, var∈[{:.2},{:.2}], eff_rank={:.2}/{d}",
            s.iso_a.mean_l2_norm,
            s.iso_a.min_var,
            s.iso_a.max_var,
            s.iso_a.effective_rank,
            s.iso_b.mean_l2_norm,
            s.iso_b.min_var,
            s.iso_b.max_var,
            s.iso_b.effective_rank,
            d = rep.latent_dim,
        );
        println!(
            "  Anomaly residual: clean={:.3} vs mismatched={:.3} ({:.2}x separation, AUROC={:.4}) | train={:.1} ms\n",
            s.clean_residual,
            s.anomaly_residual,
            s.anomaly_residual / s.clean_residual.max(1e-9),
            s.anomaly_auroc,
            s.train_ms,
        );
        if !pack_mode {
            return Ok(());
        }
    }

    if pack_mode {
        let corpus_label = oleans
            .iter()
            .map(|p| {
                p.file_name()
                    .and_then(|s| s.to_str())
                    .unwrap_or("corpus")
                    .to_string()
            })
            .collect::<Vec<_>>()
            .join("+");
        let emit_paths = PackEmitPaths {
            pack_out,
            lbc3_out,
            tiny_rs_out,
            corpus_label,
        };
        return run_extension_pack_report(
            prof.session,
            prof.arena,
            &prof.roots,
            &prof.tag_frequencies,
            max_macros,
            max_rewrites,
            sa_iters,
            free_core,
            &emit_paths,
        );
    }

    let hooks = default_hooks();
    run_three_layer_report(
        &hooks,
        &prof.decl_records,
        prof.arena,
        &prof.roots,
        Some(&prof.tag_frequencies),
        max_macros,
        sa_iters,
        free_core,
        compare_v2,
    );
    Ok(())
}

fn main() {
    // Run on a 32 MiB stack thread so deep `.olean` recursive graphs (53+ modules) never overflow main thread stack.
    let handle = std::thread::Builder::new()
        .name("lbc-profile".into())
        .stack_size(32 * 1024 * 1024)
        .spawn(run_cli)
        .expect("spawn lbc-profile worker");
    match handle.join() {
        Ok(Ok(())) => {}
        Ok(Err(e)) => {
            eprintln!("error: {e}");
            std::process::exit(1);
        }
        Err(_) => {
            eprintln!("error: lbc-profile thread panicked");
            std::process::exit(1);
        }
    }
}
