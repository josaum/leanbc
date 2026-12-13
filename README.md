# `leanbc` — 100% Streaming In-Memory Lean 4 Bytecode Compiler, Analyzer & Proof Checker

A standalone, clean-room Rust substitute for Lean 4's trusted proof kernel and reduction engine—built for **100% in-memory, zero-AST, zero-trace streaming** compilation, static/axiom analysis, and CIC proof verification.

## Architecture

- **Direct Zero-AST Streaming Frontend (`lbc-olean::OleanStreamSession`, untrusted):**
  - Streams Lean 4.36.0 multi-region compacted `.olean` + `.olean.server` + `.olean.private` byte buffers directly via zero-dependency read-only `MAP_PRIVATE` `mmap` ([mmap.rs](crates/lbc-olean/src/mmap.rs); set `LEANBC_NO_MMAP=1` to force heap `std::fs::read` fallback) straight into `Arena` + bytecode with **zero `RawModule`/`RawExpr` intermediate AST**, **zero disk writes**, and **zero `unsafe` Lean base-address pointer relocation**.
  - Compiles definitions and recursor rules inline to call-by-name ZAM bytecode, computes live transitive axiom/sorry/safety analysis (`StreamAnalysis`), and verifies every declaration incrementally with fail-fast rejection.
- **Zero-Dependency `#![no_std]` TCB (`lbc-isa` + `lbc-vm` + `lbc-kernel`):**
  - `lbc-isa`: Canonical `.lbc` v1 binary format (strict UTF-8 validation on all string spans), 16-byte packed hash-consed `ExprNode` dual arena (bit-31 `PermArena` vs `ScratchArena` with O(1) apoptosis), generation-stamped O(1)-clear `GenMap`/`GenSet`, 64-bit `ConstMetaTable` Holland-schema descriptors, pure-Rust arbitrary-precision `BigNat`, and 32-bit call-by-name ZAM bytecode ISA.
  - `lbc-vm`: In-TCB ZAM bytecode recompiler (`recompile_trusted_bytecode` / `compile_chunk`), open-term call-by-name ZAM reduction VM with **O(1)-stack explicit continuation frames** (`WhnfFrame::{Proj, AppHead, RecMajor, QuotMajor, NatExtract}` + `BcCallFrame` for non-tail closures), `CertifiedRewriteTable` O(1) rewrite matcher, `VmVal::Thunk`, `GRAB`, `TAIL_APPLY`, O(1)-clear WHNF/WHNF-core/Nat caches, zero-alloc `[u32; 64]` stack + hoisted spill `string_lit_to_ctor`, structurally validated `WellKnown` `Nat`/`String`/`List`/`Char`/`Eq` fast paths, `whnf_fvar` zeta-reduction, `Rec`/`Proj`/`Quot`.
  - `lbc-kernel`: Lean-4-compatible CIC typechecker (`LbcStreamSession`, zero-clone `KernelScratch`, 64-byte adaptive horizon-melting controller + co-unfold bitset + XOR rollback stack, `certify_rewrite` unmodified-`is_def_eq` certification gate adding 0 B of trust, demand-driven topological verification, Lean-style universe normalization and separate constructor field bounds, bidirectional inference, lazy-delta `isDefEq`, proof irrelevance, λ-eta, unit/structure-eta + `is_def_eq_unit_like`, string-literal `String.ofList` defeq, K-reduction, strict positivity + nested inductive + recursor + canonical `Quot` verification, and exact unbounded bitwise transitive `sorryAx`/axiom analysis).
- **Zero-Dependency `#![no_std]` 7-Stage Tiny-Encoders (`lbc-pack`, outside TCB):**
  - Implements `.lbc2` (Cayley DAG Re-Pair + Holland opcodes + delta-LEB128), **7-stage multi-chained `.lbc3`** (Cayley DAG Re-Pair → Holland 8/8 pure 1-instruction opcodes → Hamilton reverse-child DFS post-order locality → Napier *Mirabilis Abbreviatio* `clz` log-scale/mantissa split → Dirac 128-slot L1 MTF impulse rings + Bra-Ket dual origin → Maxwell temperature-separated channels → division-free 12-bit `#![no_std]` Shannon rANS), portable `.lbcp` Extension Packs, and standalone `#![no_std]` Rust tiny-encoder codegen.
- **Offline Data-Driven Extension Pack Discovery & LeJEPA+SIGReg (`lbc-profile`, outside TCB):**
  - **Layer A/B/C:** Exact $2^R$ Kernel-Hook vs. WASM TCB Pareto solver, DAG-aware MDL macro mining + generic bottom-up DAG Re-Pair grammar discovery (100% round-trip certified), and SWAR 256-pt Reed-Muller ANF / O(N) constructive Holland Schema bit-assignment.
  - **Certified Extension Pack (`--pack`):** Mined DAG Re-Pair grammar + TCB-certified `is_def_eq` semantic rewrites + zero-string-name structural algebraic lifting (`PeanoU64`, Prop-erased `UnboxedWrapper`, `EnumTagU8`, transitive hardware carrier chains).
  - **LeJEPA + SIGReg (`--lejepa`, `--jepa-export`, `--jepa-load`, `--jepa-dag`):**
    - Linear bytecode projection (`--lejepa`) + **Structural Post-Order DAG LeJEPA + Stratified 17-pt Epps–Pulley SIGReg** ([jepa_dag.rs](crates/lbc-profile/src/jepa_dag.rs), zero-copy mmap PyTorch consumer in [scripts/train_lejepa.py](scripts/train_lejepa.py)).
    - Extracts flat Hamilton topological post-order `(type_dag, proof_dag, decl_kind, raw_nodes, vm_steps)` tensors straight out of `on_verified` before apoptosis wipes `ScratchArena` into mmap-ready `.lbcj` streams (**0 bytes added to the `#![no_std]` TCB**).
    - Asymmetric bottom-up DAG encoder (`W0 != W1`) strictly distinguishes `App(f, x)` from `App(x, f)`, trains across 3 views (`v_type`, `v_proof`, stochastic `v_mask`), and evaluates premise retrieval, zero-supervision anomaly triage, frozen `z_type` proof-complexity linear probes, and cross-declaration structural deduplication.
- **`#![no_std]` Pre-Apoptosis Corpus Interpretation (`lbc-analyze`, outside TCB):**
  - Strictly outside the TCB (`lbc-isa`, `lbc-vm`, and `lbc-kernel` never depend on `lbc-analyze`).
  - Feature-gated `skeleton` formatter (`default = ["skeleton"]`; disabled in `lbc-olean` and `lbc-ffi` so `core::fmt` formatting tables never bloat WASM builds).
  - Provides `AxiomTaint` (256-bit inline mask + sorted spill `Vec<u32>`), `DeclDigest`, `CorpusIndex` with transitive dependency-cone BFS (`extract_dependency_cone`), `PreApoptosisAnalyzer` (runs while proof bodies are still live in `ScratchArena`), and `export_skeleton` (reads exclusively from `PermArena`, emitting proof-free canonical signatures/definitions).
- **C ABI & WebAssembly (`lbc-ffi`):** Exports `lbc_verify_bundle`, `lbc_session_new`, `lbc_session_verify_lbc`, `lbc_session_digest_count`, `lbc_session_get_digest` (exact 48-byte `LbcDeclDigestFfi` with explicit `_reserved: u32` aligning `taint_words` to offset 16; return codes `0` ok, `1` out-of-range, `2` `analyze` feature disabled, `-1` null pointer), and `lbc_session_free` ([leanbc.h](crates/lbc-ffi/include/leanbc.h)). The optional `analyze` feature is enabled by default. Each verification replaces the session’s digests. A failed call leaves the session with zero digests, even if a prefix passed. A standalone FFI build omits the kernel's `diagnostic-names` feature because the ABI returns status codes. The CLI keeps named errors. With Rust 1.100.1, the bare `wasm32-unknown-unknown` build measured 229,448 bytes using `--no-default-features` and the `wasm` profile. The workflow prints its size on every run.

## Verified Arrow streams

Use [leanbc-arrow](tools/leanbc-arrow/README.md) to verify a module and
stream its entry declarations, proof sizes and transitive axiom flags as
Zstandard-compressed Arrow IPC. The adapter builds separately from the
verifier workspace and the WebAssembly kernel.

## Quickstart

```bash
# Run unit tests + live streaming tests + adversarial negative soundness suite
cargo test --workspace

# 100% streaming in-memory compile + analyze + proofcheck (zero temp files, zero traces)
LEAN_LIB="$(lean --print-prefix)/lib/lean"
cargo run --release -p lbc-cli -- stream "$LEAN_LIB/Init/Classical.olean"

# Strictly silent fail-fast mode (exit 0 = verified, 0 bytes output)
cargo run --release -p lbc-cli -- stream -q "$LEAN_LIB/Init/Core.olean"

# Pipe raw .olean bytes directly over stdin (zero disk files)
cat "$LEAN_LIB/Init/Prelude.olean" | cargo run --release -p lbc-cli -- stream - --no-verify

# Audit axiom taint, per-theorem axiom lists (--axioms), triage flags, proof-free skeleton, and dependency cones
cargo run --release -p lbc-cli -- audit "$LEAN_LIB/Init/Classical.olean"
cargo run --release -p lbc-cli -- audit /tmp/BenchSuite.olean --skeleton /tmp/bench_skeleton.lean --cone Pair.mk.injEq --axioms Pair.mk.injEq

# Pure in-memory streaming benchmark (compile+analyze vs proofcheck throughput)
cargo run --release -p lbc-cli -- bench "$LEAN_LIB/Init/Classical.olean" --runs 5

# Build & benchmark 3-layer Certified Extension Pack + 7-stage .lbc3 tiny-encoder + Rust codegen
cargo run --release -p lbc-profile -- "$LEAN_LIB/Init/Data/SInt.olean" --pack --free-core --max-macros 10 --emit-pack /tmp/sint.lbcp --emit-lbc3 /tmp/sint.lbc3 --emit-tiny-encoder /tmp/sint_tiny.rs

# Run LeJEPA + SIGReg linear projection or export mmap-ready post-order .lbcj + Structural DAG LeJEPA
cargo run --release -p lbc-profile -- "$LEAN_LIB/Init/Classical.olean" --lejepa --latent-dim 16 --lejepa-epochs 80
cargo run --release -p lbc-profile -- "$LEAN_LIB/Init/Classical.olean" "$LEAN_LIB/Init/Data/SInt.olean" --jepa-export /tmp/init_classical_sint.lbcj --jepa-dag
python3 scripts/train_lejepa.py /tmp/init_classical_sint.lbcj --epochs 15 --batch-size 512

# Build WASM (bare TCB or full with analyze) + C staticlib and run C ABI smoke test
cargo build --profile wasm --target wasm32-unknown-unknown -p lbc-ffi --no-default-features
# Optional, before the next build overwrites the bare module. Binaryen 123 produced 194,517 bytes.
# wasm-opt target/wasm32-unknown-unknown/wasm/lbc_ffi.wasm --enable-bulk-memory --enable-sign-ext --enable-nontrapping-float-to-int -Oz -o /tmp/leanbc-bare.wasm
cargo build --profile wasm --target wasm32-unknown-unknown -p lbc-ffi
cargo build --release -p lbc-cli -p lbc-ffi
./target/release/leanbc compile /tmp/BenchSuite.olean -o /tmp/bench_suite.lbc
cc -O2 tests/c_smoke.c target/release/liblbc_ffi.a -o /tmp/c_smoke
/tmp/c_smoke /tmp/bench_suite.lbc
```

## Profiling verification

The `.olean` and `.lbc` verifiers walk shared subterms once to schedule pending
dependencies of safe definitions and proofs. The kernel still checks visibility
and cycles. Scratch lookups use a short fingerprint followed by exact equality.
Nested arithmetic can reuse up to 256 recent large values (32 MiB of limbs)
within a declaration. This limit applies only to that reuse window.

When two applications share a definition that immediately splits on a parameter,
the kernel can reduce the selected branches before comparing all arguments.
Both sides share a 128-unit allowance from the declaration's fuel. Identical
results establish equality. Otherwise, ordinary comparison resumes with the
remaining fuel. VM readback substitutes universe levels and captured variables
in one traversal. Each captured argument keeps its own universe parameters.

When a projection needs one field or arithmetic needs a numeral, the
[VM](crates/lbc-vm/src/machine/lazy.rs) can keep arguments of a closed
application unevaluated. A recursor may reuse a result under the exact same
function and arguments with the final index normalized, provided reduction
already demanded that index. Open terms, certified rewrite tables and stuck
demands use ordinary reduction. All attempts consume the same fuel budget.
After 4,096 abandoned steps, the VM stops trying this path if more than half
of its work on this path has fallen back.

```bash
cargo build --locked --release -p lbc-cli
target/release/leanbc stream "$(lean --print-prefix)/lib/lean/Init/Prelude.olean" \
  --no-analyze --profile-jsonl prelude.jsonl
jq -s 'sort_by(-.verify_ns)[:10] | .[] | [.name, .verify_ns, .attempts, .scratch_exprs]' prelude.jsonl
```

Use a new output path. Each row covers one declaration in a module, including
its own retries. A later module can override and reverify the same `const_id`.
Keep both rows when aggregating work across imports.
`verify_ns` excludes decoding and callback time. `scratch_exprs` includes discarded
decodes. `whnf_calls` counts normalization requests, including leaf and cache hits.
`bytecode_calls` counts bytecode invocations. `lazy_steps` counts the subset of
`vm_steps` executed with suspended arguments. `lazy_fallback_steps` counts the
subset of those steps spent on attempts that resumed ordinary reduction.
Cache hits and misses include internal continuations. A miss can probe two tables.
Regenerate older profiling datasets before comparing WHNF features. Earlier
builds recorded bytecode calls in that field. A failed verification still exits nonzero.

## Kernel regression checks

On Linux with Lean 4.35.0, Python 3.10+ and a release CLI, replay the
[Lean Kernel Arena snapshot](https://github.com/leanprover/lean-kernel-arena/tree/00d4e1e4a6b118b0a1d47d0914a11c0e2a3d8fdf).

```bash
curl -fsSL https://arena.lean-lang.org/lean-arena-tests.tar.gz -o /tmp/arena.tar.gz
python3 scripts/kernel_arena.py target/release/leanbc /tmp/arena.tar.gz --variants --pairs 12
# Run only a particular generated pair, with no archive download.
python3 scripts/kernel_arena.py target/release/leanbc --seed 0 --start 5 --pairs 1
python3 -m unittest discover -s scripts -p 'test_kernel*.py'
```

The runner verifies a pinned SHA-256 over the 238 ordered export paths and
contents before replaying any case. Each UTF-8 path and each payload has a
big-endian length prefix (4 and 8 bytes respectively). Repacking the tarball
with new timestamps preserves the digest. Changing a verdict directory,
case order or proof changes it. The runner compares each original export with
`leanchecker --from-export`, then verifies the converted `.olean` and compiled
`.lbc` with LeanBC. The compiler must reject all six duplicate-name inputs before
writing a bundle. Negative cases also exercise standalone verification. Twelve
focused cases and the nine `--variants` additionally replay the converted module
with Lean's `--fresh` and LeanBC's `check`. The variants cover deep binders and
a finite countermodel with a changed operation. A short-circuit regression
limits peak scratch use to 100,000 expressions and checks the failing theorem.

`--pairs N` generates one valid and one altered body per index. Cases cover
dependent binders, beta and let reduction, universe equality, argument counts
and transitive axiom dependencies. For example, `max (imax u v) v` and
`imax u v` agree for all numerical assignments but Lean 4.35 gives them distinct
normal forms. Each negative must fail for the intended reason. For each positive,
LeanBC rechecks the body against the type inferred by Lean's kernel and its audit
must agree with `Lean.collectAxioms`.

Each JSON line includes the input digest and per-checker observations on success.
Crashes, timeouts, incomplete verification and unknown diagnostics fail the run.
Use `--failures DIR` to save failing inputs and `--seed S --start I --pairs 1`
to reproduce a generated pair. Scheduled and manual CI run 512 pairs and
`--full` for all 238 archived exports. To split the archive across workers, use
`--full --shard 1/3`, then `2/3` and `3/3`. The sampled RSS limits are 3 GiB
per LeanBC process and 9 GiB for Lean's original export replay
(`--lean-memory-mib`). The deepest list case can use about 8 GiB in Lean.
CI checks the imports of Mathlib's `Mathlib.Tactic.Linter.DirectoryDependency`
separately. The archive omits the full Mathlib export. Agreement on these
cases does not establish kernel soundness.

## Security Hardening & Kernel Completeness

All 14 findings from an adversarial Codex CLI (`gpt-6.3-astra`, `xhigh`) review plus 3 real-world Lean 4.36.0 / Mathlib completeness gaps surfaced by streaming `sedenion/formal` (`CliffordWittSFAP.olean`) were fixed inside the TCB and locked down with **61/61 workspace tests** (0 warnings):

| Finding / Completeness Gap | Fix | Regression Tests |
|---|---|---|
| `GenMap::placeholder()` + `get_unchecked` UB | Removed all `get_unchecked` in `fastmap.rs` and `arena.rs`; guarded empty `slots` | `lbc_isa::fastmap::tests::placeholder_get_and_insert_are_safe` |
| Untrusted `ExprNode` flags/hashes in `.lbc` | `Arena::rebuild_indices()` recomputes canonical `flags`, `loose_bvars`, and `hash` bottom-up | Covered on every `Bundle::decode` + `soundness_negative` |
| Cyclic / forward `ExprId`, bad IDs, or invalid UTF-8 in `.lbc` | `Bundle::decode` enforces `names[0]=Anonymous`, `levels[0]=Zero`, `child < i`, `h.id.0 == idx`, and strict `from_utf8` | `decode_rejects_self_and_forward_expr_references`, `decode_rejects_invalid_utf8_string_literal` |
| `DefinitionSafety::Partial` callable from `Safe` | `ConstantInfo::is_unsafe()` treats `safety != Safe` as unsafe, quarantining `Partial` defs | `rejects_safe_theorem_depending_on_partial_def` |
| Untrusted `.lbc` bytecode execution | Moved ZAM compiler into `#![no_std]` `lbc-vm`; TCB discards and recompiles untrusted `.lbc` bytecode | `rejects_tampered_bytecode_on_def` |
| Spoofed `Nat`/`String`/`List`/`Char`/`Eq` by name alone | Exact structural type + level-arity validation + 3-pass registration (`Induct\|Quot` -> `Ctor` -> rest) in `WellKnown` | `rejects_forged_nat_inductive_for_nat_literal`, `rejects_string_lit_expansion_with_forged_{of_list_type,of_list_level_params,list_cons_type}` |
| Self-reference / dependency cycles (`t := t`) | Demand-driven topological verification (`verify_all_topological` + `verified_bitmap`) | `rejects_self_referential_theorem` |
| Top-level `FVar`, loose `BVar`, or unbound `LevelParam` | Pre-check well-formedness rejects all three before inference | `rejects_free_var_in_theorem_value`, `rejects_loose_bvar_in_axiom_type`, `rejects_unbound_level_param_in_axiom` |
| Arbitrary `Quot` declarations | Exact canonical type verification for all 4 `QuotKind`s (`Type`, `Ctor`, `Lift`, `Ind`) | `rejects_fake_quot_type` |
| Orphan constructors outside parent `InductiveVal::ctors` | Constructor ownership & index validation in `inductive.rs` | `rejects_orphan_constructor_not_in_parent_ctors` |
| Empty or inconsistent `InductiveVal::all` | Enforces non-empty `all` containing self and matching mutual groups | `rejects_inductive_with_empty_all` |
| Missing recursor rules or `num_motives == 0` | Enforces `num_motives >= 1`, motive conclusion head, rule-ctor bijection, and binder-domain checks | `rejects_recursor_with_empty_rules_for_one_ctor_inductive`, `rejects_recursor_with_zero_motives` |
| `BoxOfProof` subsingleton & universe-poly large elim | Tightened `is_subsingleton_inductive` + `inductive_sort_instantiated` / `!level::is_nonzero` | `rejects_box_of_proof_prop_large_elimination`, `rejects_universe_polymorphic_two_ctor_large_elimination` |
| Unit-like structure eta & `is_def_eq_unit_like` (`PUnit.ext_iff`) | `try_struct_eta` + `try_unit_like` (mirrors Lean 4 `type_checker::is_def_eq_unit_like`) | `accepts_unit_like_structure_eta`, `accepts_unit_like_defeq_between_two_non_ctor_terms`, `rejects_unit_like_defeq_for_{two_ctor_inductive,one_field_structure}` |
| String-literal expansion (`String.rawEndPos_empty`) | `string_lit_to_ctor` (`String.ofList`, zero-alloc `[u32; 64]` stack + spill, scratch-only) in `Proj`/`Rec`/`is_def_eq` | `accepts_string_lit_{projection_via_of_list_expansion,defeq_of_list_app}`, `rejects_distinct_string_lits_defeq`, `rejects_string_lit_projection_when_of_list_is_stuck` |
| Let-bound FVar zeta in nested `Proj`/`App` (`Lean.Grind.Ring.toIntModule`) | `KRuleHook::lookup_let_fvar` in `whnf` + `whnf_core` (mirrors Lean 4 `type_checker::whnf_fvar`) | `accepts_proj_on_let_bound_fvar`, `rejects_proj_on_let_bound_fvar_wrong_value` |
| Silent axiom stubbing on missing `.olean` imports | `OleanStreamSession` rejects unresolved external constants (`UnknownConst`) when `verify_enabled` | Enforced in `lbc-olean/src/stream.rs` |
| `sorryAx` truncation past 64 axioms | Replaced 64-bit masks in `StreamAnalysis` with unbounded `sorry_taint` / `axiom_taint` bitsets | `crates/lbc-kernel/tests/analysis.rs` (`sorry_ax_at_65th_axiom_still_taints_dependents`) |

## Benchmarks

Apple Silicon (`aarch64-apple-darwin`), Rust `--release`, Lean 4.36.0 `.olean` + `.olean.private`, 5-run median (pure in-memory `leanbc bench`):

| Module | Decls | Total | Compile+Analyze | Proofcheck | Throughput |
|---|---:|---:|---:|---:|---:|
| `Init/Prelude` | 2,352 | 58.32 ms | 11.23 ms | 47.10 ms | 79.4 MB/s |
| `Init/Core` | 4,487 | 100.17 ms | 23.50 ms | 76.67 ms | 133.2 MB/s |
| `Init/Classical` | 9,926 | **327.67 ms** | 66.05 ms | 261.63 ms | **111.8 MB/s · 30,292 decls/s** |

- `Init/Classical` improved from 352.45 ms to **327.67 ms** (+12.1% vs the 292.33 ms pre-hardening baseline, well within budget).
- Cold `leanbc stream /tmp/BenchSuite.olean` (4,600 decls): **115.44 ms**.
- `Init/Classical` peak RSS (`/usr/bin/time -l leanbc stream ... -q`): dropped from **41.7 MB** (`std::fs::read`) to **23.9 MB** (`25,067,520` bytes with read-only `mmap`), **0 stdout bytes** in `-q` mode.
- `Init/Data/SInt.olean` (228 modules, **38,038 / 38,038 decls verified**, 78.1M pruned, `avg_probes = 1.04`), `Init/Data/Char/Ordinal.olean` (264 modules, **42,862 / 42,862 decls verified**, `19.85 s`, `77.7 MB` max RSS, `89.9M` pruned), and `Init/Data/Iterators/Lemmas/Consumers/Loop.olean` (163 modules, **22,455 / 22,455 decls verified**, `11.28 s`).
- **7-Stage Multi-Chained `.lbc3` Tiny-Encoder (`lbc-pack`, 100% O(N) lossless roundtrip):**
  - `Init/Classical.olean` (`298,289` nodes): `4.77 MB` (16B) / `2.77 MB` (`.lbc v1`) → **`528.8 KB`** (**`1.77 B/node`**, **`9.03x`** vs 16B, `rANS/Shannon = 1.0028x`, **`274.7 MB/s`** decode, `.lbcp` pack = `9.2 KB`).
  - `Init/Data/SInt.olean` (`2,969,995` nodes): `47.52 MB` (16B) / `27.10 MB` (`.lbc v1`) → **`5.45 MB`** (**`1.84 B/node`**, **`8.72x`** vs 16B, `rANS/Shannon = 1.0005x`, **`282.1 MB/s`** decode, **8/8 pure 1-instruction Holland Schemas**, `.lbcp` pack = `9.5 KB`).
- **LeJEPA + SIGReg:**
  - *Linear projection (`--lejepa`, `Init/Classical.olean`, 8,956 decls, `d=16`):* SIGReg (`λ=0.70`) cuts Epps-Pulley non-Gaussianity **26.2x** (`0.3665 → 0.0140`), lifts effective rank **3.2x** (`3.25 → 10.37/16`), achieves **`51.4%` Recall@10** (25.7x random), and **`0.958` AUROC**.
  - *Pre-Apoptosis `.lbcj` + Structural Post-Order DAG LeJEPA (`--jepa-export` / `--jepa-load` + `--jepa-dag`, `Init/Classical + Init/Data/SInt`, **47,964 / 47,964 decls** across 281 modules streamed in `18.83 s` → `4.50M` flat post-order nodes, `1.05M` dep edges, `75.21 MB` mmap-ready `.lbcj`):*
    - Strict structural order sensitivity: `||f(App(f,x)) - f(App(x,f))||_2 = 1.61–3.45` (vs `0.0000` for bag-of-opcodes).
    - **Stratum-Centered `z - μ_kind` 17-pt SIGReg (`λ=0.05`, 3,200 paired, `H=20, d=16`, `6.0 s` CPU):** restores inter-stratum separation **11x** over uncentered stratified SIGReg (`KindSp: 0.033 → 0.366`) while hitting **`47.6%` R@1** (vs `31.2%` Global / `30.2%` No-SIGReg), **`88.0%` R@10**, **`0.619` MRR**, **`0.983` Synthetic Mismatch AUROC**, and **`R² = 0.299`** frozen `z_type -> log(raw_proof_nodes)` complexity linear probe.
    - **Proof-Free Causal `proof_deps` Premise Selection** (`347` held-out theorems, `1,500`-lemma prior `PermArena` library, zero proof lookahead): zero-shot `cos(z_goal_type, z_prem_type)` reaches **`4.79%` R@10** (**5.0x** over `0.96%` random) / **`13.52%` R@50** (**2.8x** over `4.78%` random) / **`0.184` MRR**, and surfaces unsupervised `PermArena` structural equivalents (`Nat.add_right_comm <-> Nat.add_left_comm` at `cos = 1.0000`, `Int.sub_emod_emod <-> Int.add_emod` at `cos = 0.9999`).
    - *Honest separation of anomaly regimes:* JEPA residual `||z_type - z_proof||_2^2` strongly separates synthetic mismatched proofs (`0.983` AUROC), while natural Lean `Init` `UNUSED_HYP` boilerplate lemmas (`n=130`) do not diverge in JEPA residual (`0.428` AUROC) and are instead caught deterministically by `lbc-analyze`'s exact `BVar(0)` reachability check.
- In an earlier run with 82 passing tests, `Loop.olean` verified `22,455 / 22,455` in `4.87 s` with the dedicated `eta_depth: u16` counter.
- Mathlib-scale stress test (`sedenion/formal/CliffordWittSFAP.olean`, **674 modules / 67,051 decls**, `0` sorry-tainted): full `--no-verify` compile+analysis streams in **`2.92 s`** (`peak_scratch = 76,298` nodes, `8.54M` pruned); full CIC `--verify` with `eta_depth: u16` clears all of `Init.*` (`Int64.zero_div`, `Char.ofOrdinal`, `Std.Iter.forIn'_toList`) in `34.93 s` (`1.60 GB` peak RSS) before hitting the `50M` VM fuel cap on `Int32.instRxcHasSize_eq` (exact target for Layer-3 unboxed `Int32 -> UInt32 -> BitVec -> Fin -> Nat` hardware carrier lifting).

## Residual Risks & Interpretation Limits

1. **Well-known primitives trust model:** `Nat`, `String`, `List`, `List.nil`, `List.cons`, `Char`, `Char.ofNat`, `String.ofList`, and `Eq` are matched by name plus exact structural type and universe-level-arity validation.
2. **Read-only `mmap` operational note:** Truncating an `.olean` file concurrently while mapped can trigger `SIGBUS` on Unix; pass `LEANBC_NO_MMAP=1` to force heap `std::fs::read`.
3. **Custom axioms vs `@[megatheorem]`:** `@[megatheorem]` is an environment-extension attribute not present in `ConstantInfo`, so every non-standard axiom receives a sequential custom taint bit (`>= 4`) and sets `USES_CUSTOM_AXIOM`. The audit cannot distinguish a `@[megatheorem]` axiom from any other custom axiom by `ConstantInfo` alone.
4. **Heuristic triage flags:** `UNUSED_HYP`, `REFUTATION`, and `TRIVIAL_BODY` are fast structural heuristics, not semantic proofs:
   - `UNUSED_HYP` inspects only leading `BinderInfo::Default` `Lam` binders.
   - Lean-generated `_proof_N` auxiliaries can trigger them (for example, `Classical.strongIndefiniteDescription._proof_1` and `Classical.typeDecidable._proof_1`).
5. **Arbitrary `ConstId` ordering in digests:** `CorpusIndex::digests` stores `Vec<Option<DeclDigest>>` because declarations can arrive and be digested in arbitrary `ConstId` order.
6. **`unsafe` count includes `Partial`:** `StreamAnalysis::unsafe_decls` rose from 41 to 77 on `BenchSuite` because `DefinitionSafety::Partial` now counts as unsafe.
7. **Semantic faithfulness boundary:** The kernel proves internal CIC consistency relative to the formalized definitions and axioms; it cannot check whether Lean definitions faithfully match an informal paper. `leanbc audit` narrows what a human or downstream reviewer has to inspect.
