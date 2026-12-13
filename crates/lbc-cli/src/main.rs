use lbc_analyze::{decl_flags, export_skeleton};
use lbc_isa::{Bundle, disasm_chunk};
use lbc_kernel::{LbcStreamSession, VerifyOptions, verify_bundle};
use lbc_olean::{
    CompileOptions, ModuleLoader, OleanReader, OleanStreamSession, compile_module_to_bundle,
    default_lean_search_paths,
};
use std::io::{BufWriter, Read, Write};
use std::path::{Path, PathBuf};
use std::time::Instant;

fn usage() {
    eprintln!(
        "leanbc - 100% Streaming In-Memory Lean 4 Bytecode Compiler, Analyzer & Proof Checker\n\
         \n\
         USAGE:\n\
           leanbc stream  <file.olean | -> [-q|--quiet] [--no-verify] [--no-analyze] [--lean-path <dir>] [--profile-jsonl <new-file>]\n\
           leanbc audit   <file.olean> [--skeleton <out.lean>] [--cone <ConstName>] [--axioms <ConstName>]... [-q|--quiet] [--lean-path <dir>]\n\
           leanbc corpus  <file.olean>... [--list <paths.txt>] [--jsonl <out.jsonl>] [--continue-on-error] [--no-verify] [-q|--quiet] [--lean-path <dir>]...\n\
           leanbc check   <file.lbc | file.olean> [-q|--quiet] [--no-imports] [--lean-path <dir>]\n\
           leanbc compile <file.olean> [-o <out.lbc>] [--no-imports] [--lean-path <dir>]\n\
           leanbc inspect <file.olean>\n\
           leanbc disasm  <file.lbc> [const_name_substring]\n\
           leanbc bench   <file.olean> [--runs <N>]\n"
    );
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() {
        usage();
        std::process::exit(2);
    }
    let res = match args[0].as_str() {
        "stream" => cmd_stream(&args[1..]),
        "audit" => cmd_audit(&args[1..]),
        "corpus" => cmd_corpus(&args[1..]),
        "inspect" => cmd_inspect(&args[1..]),
        "compile" => cmd_compile(&args[1..]),
        "check" => cmd_check(&args[1..]),
        "disasm" => cmd_disasm(&args[1..]),
        "bench" => cmd_bench(&args[1..]),
        "-h" | "--help" | "help" => {
            usage();
            Ok(())
        }
        other => Err(format!("unknown subcommand `{other}`")),
    };
    if let Err(e) = res {
        eprintln!("error: {e}");
        std::process::exit(1);
    }
}

/// Discover `.olean` search roots for a target module, including ancestor `.lake/build/lib/lean`,
/// all `.lake/packages/*/.lake/build/lib/lean` Lake dependencies (Mathlib, Batteries, Aesop, Qq, ...),
/// and the active Lean toolchain's `lib/lean`.
fn discover_search_paths(path: &Path, mut search_paths: Vec<PathBuf>) -> Vec<PathBuf> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty() && !search_paths.contains(&parent.to_path_buf()) {
            search_paths.push(parent.to_path_buf());
        }
    let canon = std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    for anc in canon.ancestors() {
        if anc.ends_with("lib/lean") && !search_paths.contains(&anc.to_path_buf()) {
            search_paths.push(anc.to_path_buf());
        }
        let pkg_dir = anc.join(".lake/packages");
        if pkg_dir.is_dir()
            && let Ok(entries) = std::fs::read_dir(&pkg_dir) {
                for ent in entries.flatten() {
                    let lib = ent.path().join(".lake/build/lib/lean");
                    if lib.is_dir() && !search_paths.contains(&lib) {
                        search_paths.push(lib);
                    }
                }
            }
    }
    for p in default_lean_search_paths() {
        if !search_paths.contains(&p) {
            search_paths.push(p);
        }
    }
    search_paths
}

/// 100% streaming, in-memory, zero-AST, zero-trace compile + analyze + proofcheck.
fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Corpus-scale multi-module streaming verifier & axiom auditor:
/// pins the shared `Init + Mathlib + PaperLib` base spine ONCE in `OleanStreamSession`
/// and verifies each subsequent target module's incremental delta in milliseconds with O(1) apoptosis.
fn cmd_corpus(args: &[String]) -> Result<(), String> {
    let mut targets: Vec<PathBuf> = Vec::new();
    let mut extra_paths: Vec<PathBuf> = Vec::new();
    let mut jsonl_out: Option<PathBuf> = None;
    let mut continue_on_error = false;
    let mut verify = true;
    let mut quiet = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-q" | "--quiet" => quiet = true,
            "--no-verify" => verify = false,
            "--continue-on-error" => continue_on_error = true,
            "--list" => {
                i += 1;
                let list_path = args.get(i).ok_or("missing <paths.txt> after --list")?;
                let txt = std::fs::read_to_string(list_path)
                    .map_err(|e| format!("{list_path}: {e}"))?;
                for line in txt.lines() {
                    let trimmed = line.trim();
                    if !trimmed.is_empty() && !trimmed.starts_with('#') {
                        targets.push(PathBuf::from(trimmed));
                    }
                }
            }
            "--jsonl" => {
                i += 1;
                jsonl_out = Some(PathBuf::from(
                    args.get(i).ok_or("missing <out.jsonl> after --jsonl")?,
                ));
            }
            "--lean-path" => {
                i += 1;
                extra_paths.push(PathBuf::from(
                    args.get(i).ok_or("missing <dir> after --lean-path")?,
                ));
            }
            other if other.starts_with('-') => return Err(format!("unexpected flag `{other}`")),
            p => targets.push(PathBuf::from(p)),
        }
        i += 1;
    }

    if targets.is_empty() {
        return Err("corpus requires at least one <file.olean> or --list <paths.txt>".into());
    }

    let mut search_paths = extra_paths;
    for t in &targets {
        search_paths = discover_search_paths(t, search_paths);
    }
    let mut jsonl_writer = match jsonl_out.as_ref() {
        Some(p) => {
            let f = std::fs::File::create(p).map_err(|e| format!("{}: {e}", p.display()))?;
            Some(BufWriter::new(f))
        }
        None => None,
    };

    let mut sess = OleanStreamSession::new(VerifyOptions::default());
    sess.verify_enabled = verify;
    sess.analyze_enabled = true;
    sess.digest_enabled = true;

    let total_t0 = Instant::now();
    let mut ok_targets = 0usize;
    let mut err_targets = 0usize;
    let mut tmp_ax = Vec::new();

    for (idx, target) in targets.iter().enumerate() {
        let prev_mods = sess.summary.modules_streamed;
        let prev_ver = sess.summary.decls_verified;
        let prev_pruned = sess.summary.total_exprs_pruned;
        let t0 = Instant::now();
        let res = sess.stream_module_graph_incremental(target, &search_paths);
        let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;

        match res {
            Ok(s) => {
                ok_targets += 1;
                let d_mods = s.modules_streamed.saturating_sub(prev_mods);
                let d_ver = s.decls_verified.saturating_sub(prev_ver);
                let d_pruned = s.total_exprs_pruned.saturating_sub(prev_pruned);

                let mut entry_thms = 0usize;
                let mut entry_defs = 0usize;
                let mut entry_axioms = 0usize;
                let mut sorry_cnt = 0usize;
                let mut custom_ax_names = std::collections::BTreeSet::new();

                for &cid in &sess.last_module_consts {
                    match &sess.decls[cid.0 as usize] {
                        lbc_isa::ConstantInfo::Thm(_) => entry_thms += 1,
                        lbc_isa::ConstantInfo::Def(_) => entry_defs += 1,
                        lbc_isa::ConstantInfo::Axiom(_) => entry_axioms += 1,
                        _ => {}
                    }
                    if let Some(d) = sess.corpus.get(cid) {
                        if (d.flags & decl_flags::USES_SORRY) != 0 {
                            sorry_cnt += 1;
                        }
                        if (d.flags & decl_flags::USES_CUSTOM_AXIOM) != 0 {
                            tmp_ax.clear();
                            d.taint.custom_axiom_indices(&mut tmp_ax);
                            for &ax_i in &tmp_ax {
                                if let Some(&ax_cid) = sess.corpus.custom_axioms.get(ax_i) {
                                    custom_ax_names.insert(
                                        sess.arena.format_name(sess.decls[ax_cid.0 as usize].header().name),
                                    );
                                }
                            }
                        }
                    }
                }

                if !quiet {
                    println!(
                        "[{}/{}] OK {:>8.1} ms | +{:>4} mods +{:>6} ver +{:>9} pruned | entry={} (thms={} defs={} ax={}) | sorry={} custom_ax={} | {}",
                        idx + 1,
                        targets.len(),
                        elapsed_ms,
                        d_mods,
                        d_ver,
                        d_pruned,
                        sess.last_module_consts.len(),
                        entry_thms,
                        entry_defs,
                        entry_axioms,
                        sorry_cnt,
                        custom_ax_names.len(),
                        target.display(),
                    );
                    if !custom_ax_names.is_empty() {
                        let preview: Vec<&str> = custom_ax_names.iter().take(6).map(String::as_str).collect();
                        println!("       CUSTOM_AXIOMS ({}): [{}]", custom_ax_names.len(), preview.join(", "));
                    }
                    let _ = std::io::stdout().flush();
                }
                if let Some(w) = jsonl_writer.as_mut() {
                    let ax_json: Vec<String> = custom_ax_names.iter().map(|a| json_escape(a)).collect();
                    writeln!(
                        w,
                        "{{\"target\":{},\"status\":\"ok\",\"elapsed_ms\":{:.2},\"delta_modules\":{},\"delta_verified\":{},\"delta_pruned\":{},\"entry_decls\":{},\"entry_thms\":{},\"entry_defs\":{},\"entry_axioms\":{},\"sorry\":{},\"custom_axioms\":[{}],\"total_perm_exprs\":{}}}",
                        json_escape(&target.display().to_string()),
                        elapsed_ms,
                        d_mods,
                        d_ver,
                        d_pruned,
                        sess.last_module_consts.len(),
                        entry_thms,
                        entry_defs,
                        entry_axioms,
                        sorry_cnt,
                        ax_json.join(","),
                        s.expr_nodes,
                    )
                    .map_err(|e| format!("jsonl write error: {e}"))?;
                    w.flush().map_err(|e| format!("jsonl flush error: {e}"))?;
                }
            }
            Err(e) => {
                err_targets += 1;
                if !quiet {
                    eprintln!(
                        "[{}/{}] ERR {:>8.1} ms | {} | {}",
                        idx + 1,
                        targets.len(),
                        elapsed_ms,
                        target.display(),
                        e,
                    );
                }
                if let Some(w) = jsonl_writer.as_mut() {
                    writeln!(
                        w,
                        "{{\"target\":{},\"status\":\"error\",\"elapsed_ms\":{:.2},\"error\":{}}}",
                        json_escape(&target.display().to_string()),
                        elapsed_ms,
                        json_escape(&e.to_string()),
                    )
                    .map_err(|we| format!("jsonl write error: {we}"))?;
                    w.flush().map_err(|we| format!("jsonl flush error: {we}"))?;
                }
                if !continue_on_error {
                    return Err(format!("{}: {e}", target.display()));
                }
            }
        }
    }

    if let Some(w) = jsonl_writer.as_mut() {
        w.flush().map_err(|e| format!("jsonl flush error: {e}"))?;
    }
    let total_ms = total_t0.elapsed().as_secs_f64() * 1000.0;
    if !quiet {
        let s = sess.summary;
        println!(
            "CORPUS SUMMARY | targets_ok={}/{} (err={}) | total_ms={:.1} | unique_modules={} (+{} priv) | verified={} | perm_exprs={} pruned={}",
            ok_targets,
            targets.len(),
            err_targets,
            total_ms,
            s.modules_streamed,
            s.private_parts_streamed,
            s.decls_verified,
            s.expr_nodes,
            s.total_exprs_pruned,
        );
    }
    if err_targets > 0 {
        return Err(format!("{err_targets} corpus target(s) failed verification"));
    }
    Ok(())
}

fn cmd_stream(args: &[String]) -> Result<(), String> {
    let mut input: Option<String> = None;
    let mut quiet = false;
    let mut verify = true;
    let mut profile = None;
    let mut analyze = true;
    let mut extra_paths: Vec<PathBuf> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-q" | "--quiet" => quiet = true,
            "--no-verify" => verify = false,
            "--no-analyze" => analyze = false,
            "--profile-jsonl" => {
                i += 1;
                profile = Some(args.get(i).ok_or("missing file after --profile-jsonl")?);
            }
            "--lean-path" => {
                i += 1;
                extra_paths.push(PathBuf::from(
                    args.get(i).ok_or("missing dir after --lean-path")?,
                ));
            }
            p if input.is_none() => input = Some(p.to_string()),
            other => return Err(format!("unexpected argument `{other}`")),
        }
        i += 1;
    }
    let inp = input.ok_or("missing <file.olean | ->")?;
    let mut sess = OleanStreamSession::new(VerifyOptions::default());
    sess.verify_enabled = verify;
    sess.analyze_enabled = analyze;

    let t0 = Instant::now();
    if let Some(out) = profile {
        if inp == "-" || !verify {
            return Err("--profile-jsonl requires verification of an .olean file".into());
        }
        let path = PathBuf::from(&inp);
        let search_paths = discover_search_paths(&path, extra_paths);
        let file = std::fs::File::create_new(out).map_err(|e| format!("{out}: {e}"))?;
        let mut writer = BufWriter::new(file);
        let mut written = Ok(());
        let verified = sess.stream_module_graph_profile(&path, &search_paths, false, |arena, _, ev| {
            if written.is_ok() {
                written = writeln!(
                    writer,
                    concat!(
                        "{{\"const_id\":{},\"name\":{},\"ok\":{},\"verify_ns\":{},",
                        "\"attempts\":{},\"scratch_exprs\":{},\"vm_steps\":{},\"lazy_steps\":{},",
                        "\"lazy_fallback_steps\":{},\"bytecode_calls\":{},",
                        "\"whnf_calls\":{},\"cache_lookups\":{},\"whnf_hits\":{},\"whnf_misses\":{}}}"
                    ),
                    ev.const_id.0,
                    json_escape(&arena.format_name(ev.decl.header().name)),
                    ev.result.is_ok(),
                    ev.verify_time.as_nanos(),
                    ev.attempts,
                    ev.scratch_exprs,
                    ev.vm_steps,
                    ev.lazy_steps,
                    ev.lazy_fallback_steps,
                    ev.bytecode_calls,
                    ev.whnf_calls,
                    ev.cache_lookups,
                    ev.whnf_hits,
                    ev.whnf_misses,
                );
            }
        });
        written
            .and_then(|_| writer.flush())
            .map_err(|e| format!("{out}: {e}"))?;
        verified.map_err(|e| e.to_string())?;
    } else if inp == "-" {
        let mut buf = Vec::new();
        std::io::stdin()
            .read_to_end(&mut buf)
            .map_err(|e| format!("stdin read: {e}"))?;
        sess.ingest_olean_bytes(&buf, None, None)
            .map_err(|e| e.to_string())?;
    } else {
        let path = PathBuf::from(&inp);
        let search_paths = discover_search_paths(&path, extra_paths);
        sess.stream_module_graph(&path, &search_paths)
            .map_err(|e| e.to_string())?;
    }
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;

    if !quiet {
        let s = sess.summary;
        let a = &sess.analysis;
        println!(
            "OK [stream] {:.2} ms | modules={} (+{} priv) | decls={} verified={} | perm_exprs={} peak_scratch={} pruned={} code_words={}",
            elapsed_ms,
            s.modules_streamed,
            s.private_parts_streamed,
            s.decls_compiled,
            s.decls_verified,
            s.expr_nodes,
            s.peak_scratch_exprs,
            s.total_exprs_pruned,
            s.code_words,
        );
        if verify {
            if profile.is_some() {
                println!(
                    "PROFILE | proofs_deferred={} forward_retries={} whnf_calls={} bytecode_calls={} lazy_steps={} lazy_fallback_steps={} whnf_misses={}",
                    s.proofs_deferred,
                    s.forward_retries,
                    s.vm_stats.whnf_calls,
                    s.vm_stats.bytecode_calls,
                    s.vm_stats.lazy_steps,
                    s.vm_stats.lazy_fallback_steps,
                    s.adaptive.whnf_misses,
                );
            }
            println!(
                "ADAPTIVE | perm_whnf_hits={} scratch_whnf_hits={} co_unfold_hits={} horizon_melts={} avg_probes={:.2}",
                s.adaptive.perm_whnf_hits,
                s.adaptive.scratch_whnf_hits,
                s.adaptive.co_unfold_hits,
                s.adaptive.horizon_melts,
                if s.adaptive.cache_lookups > 0 {
                    s.adaptive.cache_probes as f64 / s.adaptive.cache_lookups as f64
                } else {
                    0.0
                },
            );
        }
        if analyze {
            println!(
                "ANALYSIS | defs={} thms={} inds={} (nested={}) ctors={} recs={} axioms={} unsafe={} partial={} poly={} sorry_tainted={}",
                a.defs,
                a.theorems,
                a.inductives,
                a.nested_inductives,
                a.ctors,
                a.recursors,
                a.axioms,
                a.unsafe_decls,
                a.partial_decls,
                a.polymorphic_decls,
                a.sorry_tainted_decls,
            );
        }
    }
    Ok(())
}

/// Streaming verification + pre-apoptosis axiom-taint, triage, skeleton extrusion, and dependency-cone audit.
fn cmd_audit(args: &[String]) -> Result<(), String> {
    let mut input: Option<String> = None;
    let mut skeleton_out: Option<PathBuf> = None;
    let mut cone_name: Option<String> = None;
    let mut axioms_names: Vec<String> = Vec::new();
    let mut quiet = false;
    let mut extra_paths: Vec<PathBuf> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-q" | "--quiet" => quiet = true,
            "--skeleton" => {
                i += 1;
                skeleton_out = Some(PathBuf::from(
                    args.get(i).ok_or("missing path after --skeleton")?,
                ));
            }
            "--cone" => {
                i += 1;
                cone_name = Some(
                    args.get(i)
                        .ok_or("missing constant name after --cone")?
                        .clone(),
                );
            }
            "--axioms" => {
                i += 1;
                axioms_names.push(
                    args.get(i)
                        .ok_or("missing constant name after --axioms")?
                        .clone(),
                );
            }
            "--lean-path" => {
                i += 1;
                extra_paths.push(PathBuf::from(
                    args.get(i).ok_or("missing dir after --lean-path")?,
                ));
            }
            p if input.is_none() => input = Some(p.to_string()),
            other => return Err(format!("unexpected argument `{other}`")),
        }
        i += 1;
    }

    let inp = input.ok_or("missing <file.olean>")?;
    let path = PathBuf::from(&inp);
    let search_paths = discover_search_paths(&path, extra_paths);

    let mut sess = OleanStreamSession::new(VerifyOptions::default());
    sess.verify_enabled = true;
    sess.analyze_enabled = true;
    sess.digest_enabled = true;

    let t0 = Instant::now();
    sess.stream_module_graph(&path, &search_paths)
        .map_err(|e| e.to_string())?;
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;

    let skel_bytes = if let Some(ref skel_path) = skeleton_out {
        let mut skel = String::new();
        export_skeleton(
            &sess.arena,
            &sess.decls,
            &sess.corpus,
            &sess.last_module_consts,
            &mut skel,
        )
        .map_err(|e| format!("skeleton format error: {e}"))?;
        std::fs::write(skel_path, skel.as_bytes())
            .map_err(|e| format!("{}: {e}", skel_path.display()))?;
        Some((skel_path.clone(), skel.len()))
    } else {
        None
    };

    let cone_result = if let Some(ref cname) = cone_name {
        let cid = sess
            .const_id_by_name(cname)
            .ok_or_else(|| format!("constant `{cname}` not found in streamed closure"))?;
        Some((cname.clone(), sess.corpus.extract_dependency_cone(cid, true)))
    } else {
        None
    };

    let mut axioms_results: Vec<(String, Vec<String>)> = Vec::with_capacity(axioms_names.len());
    let mut tmp_custom_ax = Vec::new();
    for cname in &axioms_names {
        let cid = sess
            .const_id_by_name(cname)
            .ok_or_else(|| format!("constant `{cname}` not found in streamed closure"))?;
        let d = sess
            .corpus
            .get(cid)
            .ok_or_else(|| format!("digest missing for constant `{cname}`"))?;
        let mut list: Vec<String> = Vec::new();
        if d.taint.uses_propext() {
            list.push("propext".to_string());
        }
        if d.taint.uses_choice() {
            list.push("Classical.choice".to_string());
        }
        if d.taint.uses_quot_sound() {
            list.push("Quot.sound".to_string());
        }
        if d.taint.uses_sorry() {
            list.push("sorryAx".to_string());
        }
        tmp_custom_ax.clear();
        d.taint.custom_axiom_indices(&mut tmp_custom_ax);
        let mut custom_names: Vec<String> = tmp_custom_ax
            .iter()
            .filter_map(|&ax_i| sess.corpus.custom_axioms.get(ax_i))
            .map(|&ax_cid| sess.arena.format_name(sess.decls[ax_cid.0 as usize].header().name))
            .collect();
        custom_names.sort();
        custom_names.dedup();
        list.extend(custom_names);
        axioms_results.push((cname.clone(), list));
    }

    if !quiet {
        let s = sess.summary;
        println!(
            "OK [audit] {:.2} ms | modules={} (+{} priv) | verified={} | perm_exprs={} pruned={}",
            elapsed_ms,
            s.modules_streamed,
            s.private_parts_streamed,
            s.decls_verified,
            s.expr_nodes,
            s.total_exprs_pruned,
        );

        let mut entry_thms = 0usize;
        let mut entry_defs = 0usize;
        let mut entry_axioms = 0usize;
        let mut uses_sorry = 0usize;
        let mut uses_custom = 0usize;
        let mut uses_std_only = 0usize;
        let mut axiom_free = 0usize;
        let mut custom_ax_seen = std::collections::BTreeSet::new();
        let mut flagged: Vec<(lbc_isa::ConstId, u16)> = Vec::new();
        let mut tmp_ax = Vec::new();

        const REPORT_FLAG_MASK: u16 = decl_flags::USES_CUSTOM_AXIOM
            | decl_flags::USES_SORRY
            | decl_flags::UNUSED_PROOF_HYP
            | decl_flags::IS_REFUTATION
            | decl_flags::TRIVIAL_DEF_BODY;

        for &cid in &sess.last_module_consts {
            match &sess.decls[cid.0 as usize] {
                lbc_isa::ConstantInfo::Thm(_) => entry_thms += 1,
                lbc_isa::ConstantInfo::Def(_) => entry_defs += 1,
                lbc_isa::ConstantInfo::Axiom(_) => entry_axioms += 1,
                _ => {}
            }
            if let Some(d) = sess.corpus.get(cid) {
                let has_sorry = (d.flags & decl_flags::USES_SORRY) != 0;
                let has_custom = (d.flags & decl_flags::USES_CUSTOM_AXIOM) != 0;
                let has_std = (d.flags & decl_flags::USES_STD_AXIOM) != 0;
                if has_sorry {
                    uses_sorry += 1;
                }
                if has_custom {
                    uses_custom += 1;
                    tmp_ax.clear();
                    d.taint.custom_axiom_indices(&mut tmp_ax);
                    for &ax_i in &tmp_ax {
                        if let Some(&ax_cid) = sess.corpus.custom_axioms.get(ax_i) {
                            custom_ax_seen.insert(ax_cid.0);
                        }
                    }
                }
                if has_std && !has_custom && !has_sorry {
                    uses_std_only += 1;
                }
                if !has_std && !has_custom && !has_sorry {
                    axiom_free += 1;
                }
                if (d.flags & REPORT_FLAG_MASK) != 0 {
                    flagged.push((cid, d.flags));
                }
            }
        }

        println!(
            "ENTRY MODULE | decls={} (thms={} defs={} axioms={}) | sorry={} custom_axiom={} std_axiom_only={} axiom_free={}",
            sess.last_module_consts.len(),
            entry_thms,
            entry_defs,
            entry_axioms,
            uses_sorry,
            uses_custom,
            uses_std_only,
            axiom_free,
        );

        if !custom_ax_seen.is_empty() {
            println!("CUSTOM AXIOMS USED ({}):", custom_ax_seen.len());
            for ax_id in &custom_ax_seen {
                let name = sess
                    .arena
                    .format_name(sess.decls[*ax_id as usize].header().name);
                println!("  - {name}");
            }
        } else {
            println!("CUSTOM AXIOMS USED (0)");
        }

        println!("FLAGGED DECLS ({} total, showing up to 50):", flagged.len());
        for &(cid, f) in flagged.iter().take(50) {
            let name = sess
                .arena
                .format_name(sess.decls[cid.0 as usize].header().name);
            let mut tags: Vec<&'static str> = Vec::new();
            if (f & decl_flags::USES_CUSTOM_AXIOM) != 0 {
                tags.push("CUSTOM_AXIOM_TAINT");
            }
            if (f & decl_flags::USES_SORRY) != 0 {
                tags.push("SORRY_TAINT");
            }
            if (f & decl_flags::UNUSED_PROOF_HYP) != 0 {
                tags.push("UNUSED_HYP");
            }
            if (f & decl_flags::IS_REFUTATION) != 0 {
                tags.push("REFUTATION");
            }
            if (f & decl_flags::TRIVIAL_DEF_BODY) != 0 {
                tags.push("TRIVIAL_BODY");
            }
            println!("  - {name} [{}]", tags.join(", "));
        }

        if let Some((skel_path, skel_len)) = skel_bytes {
            let in_len = std::fs::metadata(&path).map(|m| m.len()).unwrap_or(0);
            println!(
                "SKELETON | {} ({} bytes; input .olean = {} bytes)",
                skel_path.display(),
                skel_len,
                in_len
            );
        }

        if let Some((cname, cone)) = cone_result {
            println!("CONE | {cname}: {} declarations (showing up to 50):", cone.len());
            for &cid in cone.iter().take(50) {
                let name = sess
                    .arena
                    .format_name(sess.decls[cid.0 as usize].header().name);
                println!("  - {name}");
            }
        }

        for (cname, list) in &axioms_results {
            println!("AXIOMS | {cname}: [{}]", list.join(", "));
        }
    }

    Ok(())
}

fn cmd_inspect(args: &[String]) -> Result<(), String> {
    let path = args.first().ok_or("missing <file.olean>")?;
    let bytes = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
    let hdr = OleanReader::parse_header(&bytes).map_err(|e| e.to_string())?;
    let loader = ModuleLoader::new(default_lean_search_paths());
    let loaded = loader
        .load_single(Path::new(path))
        .map_err(|e| e.to_string())?;
    println!("File:          {path} ({} bytes)", bytes.len());
    println!("Format:        .olean v{} (flags=0x{:02x})", hdr.version, hdr.flags);
    println!("Lean version:  {} ({})", hdr.lean_version, hdr.git_hash);
    println!("Base addr:     0x{:016x}  Root: 0x{:016x}", hdr.base_addr, hdr.root_ptr);
    println!("Module system: {}", loaded.public.is_module);
    println!("Imports ({}):", loaded.public.imports.len());
    for imp in &loaded.public.imports {
        println!("  - {}", loaded.public.format_name(imp.module));
    }
    println!(
        "Public consts: {} (exprs={}, shared DAG hits={})",
        loaded.public.constants.len(),
        loaded.public.exprs.len(),
        loaded.public.shared_expr_hits
    );
    if let Some(ref pm) = loaded.private {
        println!(
            "Private consts: {} (exprs={}, shared DAG hits={})",
            pm.constants.len(),
            pm.exprs.len(),
            pm.shared_expr_hits
        );
    }
    Ok(())
}

fn parse_compile_flags(
    args: &[String],
) -> Result<(PathBuf, Option<PathBuf>, bool, CompileOptions), String> {
    let mut input: Option<PathBuf> = None;
    let mut output: Option<PathBuf> = None;
    let mut include_imports = true;
    let mut quiet = false;
    let mut extra_paths: Vec<PathBuf> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-o" | "--output" => {
                i += 1;
                output = Some(PathBuf::from(args.get(i).ok_or("missing path after -o")?));
            }
            "-q" | "--quiet" => quiet = true,
            "--no-imports" => include_imports = false,
            "--lean-path" => {
                i += 1;
                extra_paths.push(PathBuf::from(
                    args.get(i).ok_or("missing dir after --lean-path")?,
                ));
            }
            p if input.is_none() => input = Some(PathBuf::from(p)),
            other => return Err(format!("unexpected argument `{other}`")),
        }
        i += 1;
    }
    let inp = input.ok_or("missing input file path")?;
    let mut search_paths = extra_paths;
    if let Some(parent) = inp.parent()
        && !parent.as_os_str().is_empty() {
            search_paths.push(parent.to_path_buf());
        }
    for p in default_lean_search_paths() {
        if !search_paths.contains(&p) {
            search_paths.push(p);
        }
    }
    Ok((
        inp,
        output,
        quiet,
        CompileOptions {
            search_paths,
            include_imports,
        },
    ))
}

fn cmd_compile(args: &[String]) -> Result<(), String> {
    let (input, output, quiet, opts) = parse_compile_flags(args)?;
    let out_path = output.unwrap_or_else(|| input.with_extension("lbc"));
    let t0 = Instant::now();
    let (bundle, stats) = compile_module_to_bundle(&input, &opts).map_err(|e| e.to_string())?;
    let encoded = bundle.encode();
    std::fs::write(&out_path, &encoded).map_err(|e| format!("{}: {e}", out_path.display()))?;
    let elapsed = t0.elapsed();
    if !quiet {
        let in_size = std::fs::metadata(&input).map(|m| m.len()).unwrap_or(0);
        println!(
            "Compiled {} -> {} in {:.2} ms",
            input.display(),
            out_path.display(),
            elapsed.as_secs_f64() * 1000.0
        );
        println!(
            "  Modules: {} (private parts: {}), Constants: {}, Expr nodes: {}, Code words: {}",
            stats.modules_loaded,
            stats.private_parts_loaded,
            stats.constants_compiled,
            stats.expr_nodes,
            stats.code_words
        );
        println!(
            "  Size: .olean={} bytes -> .lbc={} bytes (shared .olean DAG hits: {})",
            in_size,
            encoded.len(),
            stats.shared_expr_hits
        );
    }
    Ok(())
}

fn cmd_check(args: &[String]) -> Result<(), String> {
    let (input, _, quiet, opts) = parse_compile_flags(args)?;
    let is_lbc = input.extension().and_then(|s| s.to_str()) == Some("lbc");

    if !is_lbc && opts.include_imports {
        // Default `.olean` checking now uses the 100% streaming zero-AST in-memory engine!
        let mut sess = OleanStreamSession::new(VerifyOptions::default());
        let t0 = Instant::now();
        let summary = sess
            .stream_module_graph(&input, &opts.search_paths)
            .map_err(|e| e.to_string())?;
        let total_ms = t0.elapsed().as_secs_f64() * 1000.0;
        if !quiet {
            let a = &sess.analysis;
            println!("VERIFIED OK (streaming): {}", input.display());
            println!("  Declarations checked: {} ({} modules)", summary.decls_verified, summary.modules_streamed);
            println!("  Total in-memory time: {:.2} ms", total_ms);
            println!(
                "  Analysis:             defs={} thms={} inds={} axioms={} unsafe={} sorry_tainted={}",
                a.defs, a.theorems, a.inductives, a.axioms, a.unsafe_decls, a.sorry_tainted_decls
            );
        }
        return Ok(());
    }

    let t_load = Instant::now();
    if is_lbc {
        let bytes = std::fs::read(&input).map_err(|e| format!("{}: {e}", input.display()))?;
        let t_verify = Instant::now();
        let (analysis, _vm, adapt) =
            LbcStreamSession::verify_lbc_slice(&bytes, VerifyOptions::default())
                .map_err(|e| format!("{e:?}"))?;
        let verify_ms = t_verify.elapsed().as_secs_f64() * 1000.0;
        if !quiet {
            println!("VERIFIED OK (.lbc): {}", input.display());
            println!("  Declarations checked: {}", analysis.total_decls);
            println!("  In-memory time:       {:.2} ms", verify_ms);
            println!(
                "  Apoptosis/Adaptive:   pruned={} perm_whnf_hits={} co_unfold_hits={} melts={}",
                adapt.exprs_pruned, adapt.perm_whnf_hits, adapt.co_unfold_hits, adapt.horizon_melts
            );
            println!(
                "  Analysis:             defs={} thms={} inds={} axioms={} unsafe={} sorry_tainted={}",
                analysis.defs, analysis.theorems, analysis.inductives, analysis.axioms,
                analysis.unsafe_decls, analysis.sorry_tainted_decls
            );
        }
        return Ok(());
    }

    let (mut bundle, _) = compile_module_to_bundle(&input, &opts).map_err(|e| e.to_string())?;
    let load_ms = t_load.elapsed().as_secs_f64() * 1000.0;
    let t_verify = Instant::now();
    let report = verify_bundle(&mut bundle, VerifyOptions::default()).map_err(|e| e.to_string())?;
    let verify_ms = t_verify.elapsed().as_secs_f64() * 1000.0;
    if !quiet {
        println!("VERIFIED OK: {}", input.display());
        println!("  Declarations checked: {}", report.decls_verified);
        println!("  Load/Compile time:    {:.2} ms", load_ms);
        println!("  Kernel verify time:   {:.2} ms", verify_ms);
    }
    Ok(())
}

fn cmd_disasm(args: &[String]) -> Result<(), String> {
    let path = args.first().ok_or("missing <file.lbc>")?;
    let filter = args.get(1).map(|s| s.as_str());
    let bytes = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
    let bundle = Bundle::decode(&bytes).map_err(|e| e.to_string())?;
    let mut shown = 0usize;
    for d in &bundle.decls {
        let name = bundle.arena.format_name(d.header().name);
        if let Some(f) = filter
            && !name.contains(f) {
                continue;
            }
        if let lbc_isa::ConstantInfo::Def(def) = d {
            println!("=== def {name} (#c{}, hints={:?}) ===", def.header.id.0, def.hints);
            print!("{}", disasm_chunk(&bundle.code, def.code, 64));
            shown += 1;
            if filter.is_none() && shown >= 10 {
                println!("... (pass a constant name filter to inspect specific definitions)");
                break;
            }
        }
    }
    if shown == 0 {
        println!("No matching compiled definitions found.");
    }
    Ok(())
}

fn cmd_bench(args: &[String]) -> Result<(), String> {
    let mut runs = 5usize;
    let mut filtered = Vec::new();
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--runs" {
            i += 1;
            runs = args
                .get(i)
                .ok_or("missing number after --runs")?
                .parse()
                .map_err(|_| "invalid --runs value")?;
        } else {
            filtered.push(args[i].clone());
        }
        i += 1;
    }
    let (input, _, _, opts) = parse_compile_flags(&filtered)?;

    // 1. Pre-load raw `.olean` bytes into owned RAM buffers via `std::fs::read` intentionally so
    //    `bench` measures pure in-RAM streaming throughput (independent of OS page faults / mmap).
    let loader = ModuleLoader::new(opts.search_paths.clone());
    let mods = loader
        .load_with_imports(&input)
        .map_err(|e| e.to_string())?;
    type RawMemModule = (Vec<u8>, Option<Vec<u8>>, Option<Vec<u8>>);
    let mut raw_mem_modules: Vec<RawMemModule> = Vec::with_capacity(mods.len());
    let mut total_olean_bytes = 0usize;
    for m in &mods {
        let pub_b = std::fs::read(&m.path).map_err(|e| e.to_string())?;
        let srv_p = PathBuf::from(format!("{}.server", m.path.display()));
        let prv_p = PathBuf::from(format!("{}.private", m.path.display()));
        let srv_b = if srv_p.exists() {
            Some(std::fs::read(&srv_p).map_err(|e| e.to_string())?)
        } else {
            None
        };
        let prv_b = if prv_p.exists() {
            Some(std::fs::read(&prv_p).map_err(|e| e.to_string())?)
        } else {
            None
        };
        total_olean_bytes +=
            pub_b.len() + srv_b.as_ref().map_or(0, |v| v.len()) + prv_b.as_ref().map_or(0, |v| v.len());
        raw_mem_modules.push((pub_b, srv_b, prv_b));
    }

    let mut stream_compile_only = Vec::with_capacity(runs);
    let mut stream_full_times = Vec::with_capacity(runs);
    let mut last_summary = None;
    let mut last_analysis = None;

    for _ in 0..runs {
        // Pure in-memory compile + analyze (no proofcheck)
        let tc = Instant::now();
        let mut s_comp = OleanStreamSession::new(VerifyOptions::default());
        s_comp.verify_enabled = false;
        for (p, s, pr) in &raw_mem_modules {
            s_comp
                .ingest_olean_bytes(p, s.as_deref(), pr.as_deref())
                .map_err(|e| e.to_string())?;
        }
        stream_compile_only.push(tc.elapsed().as_secs_f64() * 1000.0);

        // Full 100% in-memory stream: decode + bytecode compile + analyze + proofcheck
        let tf = Instant::now();
        let mut s_full = OleanStreamSession::new(VerifyOptions::default());
        for (p, s, pr) in &raw_mem_modules {
            s_full
                .ingest_olean_bytes(p, s.as_deref(), pr.as_deref())
                .map_err(|e| e.to_string())?;
        }
        stream_full_times.push(tf.elapsed().as_secs_f64() * 1000.0);
        last_summary = Some(s_full.summary);
        last_analysis = Some(s_full.analysis);
    }

    stream_compile_only.sort_by(|a, b| a.partial_cmp(b).unwrap());
    stream_full_times.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let med = runs / 2;
    let sum = last_summary.unwrap();
    let ana = last_analysis.unwrap();
    let compile_ms = stream_compile_only[med];
    let full_ms = stream_full_times[med];
    let verify_only_ms = (full_ms - compile_ms).max(0.0);
    let throughput_mb_s =
        (total_olean_bytes as f64 / (1024.0 * 1024.0)) / (full_ms / 1000.0).max(1e-9);
    let decls_per_sec = (sum.decls_verified as f64) / (full_ms / 1000.0).max(1e-9);

    println!("Streaming Benchmark (100% in-memory, 0 traces): {}", input.display());
    println!(
        "  Input RAM:          {:.2} MB across {} modules (+{} priv)",
        total_olean_bytes as f64 / (1024.0 * 1024.0),
        sum.modules_streamed,
        sum.private_parts_streamed
    );
    println!(
        "  Declarations:       {} (defs={}, thms={}, inds={}, axioms={}, sorry_tainted={})",
        sum.decls_verified, ana.defs, ana.theorems, ana.inductives, ana.axioms, ana.sorry_tainted_decls
    );
    println!(
        "  Bytecode compiled:  {} words (perm_exprs={}, peak_scratch={}, pruned={})",
        sum.code_words, sum.expr_nodes, sum.peak_scratch_exprs, sum.total_exprs_pruned
    );
    println!(
        "  Adaptive CPU:       perm_whnf_hits={}, scratch_whnf_hits={}, co_unfold_hits={}, melts={}, avg_probes={:.2}",
        sum.adaptive.perm_whnf_hits,
        sum.adaptive.scratch_whnf_hits,
        sum.adaptive.co_unfold_hits,
        sum.adaptive.horizon_melts,
        if sum.adaptive.cache_lookups > 0 {
            sum.adaptive.cache_probes as f64 / sum.adaptive.cache_lookups as f64
        } else {
            0.0
        },
    );
    println!(
        "  Compile+Analyze:    {:.2} ms med ({runs} runs)",
        compile_ms
    );
    println!(
        "  Proofcheck delta:   {:.2} ms med",
        verify_only_ms
    );
    println!(
        "  TOTAL END-TO-END:   {:.2} ms med ({:.1} MB/s, {:.0} decls/sec)",
        full_ms, throughput_mb_s, decls_per_sec
    );
    Ok(())
}
