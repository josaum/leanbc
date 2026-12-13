# `leanbc` — 100% Streaming In-Memory Lean 4 Bytecode Compiler, Analyzer & Proof Checker

A standalone, clean-room Rust substitute for Lean 4's trusted proof kernel and reduction engine—built for **100% in-memory, zero-AST, zero-trace streaming** compilation, static/axiom analysis, and CIC proof verification.

## Architecture

- **Direct Zero-AST Streaming Frontend (`lbc-olean::OleanStreamSession`, untrusted):**
  - Streams Lean 4.36.0 multi-region compacted `.olean` + `.olean.server` + `.olean.private` byte buffers directly via zero-dependency read-only `MAP_PRIVATE` `mmap` ([mmap.rs](crates/lbc-olean/src/mmap.rs); set `LEANBC_NO_MMAP=1` to force heap `std::fs::read` fallback) straight into `Arena` + bytecode with **zero `RawModule`/`RawExpr` intermediate AST**, **zero disk writes**, and **zero `unsafe` Lean base-address pointer relocation**.
  - Compiles definitions and recursor rules inline to call-by-name ZAM bytecode, computes live transitive axiom/sorry/safety analysis (`StreamAnalysis`), and verifies every declaration incrementally with fail-fast rejection.
- **Zero-Dependency `#![no_std]` TCB (`lbc-isa` + `lbc-vm` + `lbc-kernel`):**
  - `lbc-isa`: Canonical `.lbc` v1 binary format (strict UTF-8 validation on all string spans), 16-byte packed hash-consed `ExprNode` dual arena (bit-31 `PermArena` vs `ScratchArena` with O(1) apoptosis), generation-stamped O(1)-clear `GenMap`/`GenSet`, 64-bit `ConstMetaTable` Holland-schema descriptors, pure-Rust arbitrary-precision `BigNat`, and 32-bit call-by-name ZAM bytecode ISA.
  - `lbc-vm`: In-TCB ZAM bytecode recompiler (`recompile_trusted_bytecode` / `compile_chunk`), open-term call-by-name ZAM reduction VM (`VmVal::Thunk`, `GRAB`, `TAIL_APPLY`, O(1)-clear WHNF/WHNF-core/Nat caches, zero-alloc `[u32; 64]` stack + hoisted spill `string_lit_to_ctor`, structurally validated `WellKnown` `Nat`/`String`/`List`/`Char`/`Eq` fast paths, `whnf_fvar` zeta-reduction, `Rec`/`Proj`/`Quot`).
  - `lbc-kernel`: Lean-4-compatible CIC typechecker (`LbcStreamSession`, zero-clone `KernelScratch`, 64-byte adaptive horizon-melting controller + co-unfold bitset + XOR rollback stack, demand-driven topological verification, complete max-normal-form universe decision procedure with `imax` case splits, bidirectional inference, lazy-delta `isDefEq`, proof irrelevance, λ-eta, unit/structure-eta + `is_def_eq_unit_like`, string-literal `String.ofList` defeq, K-reduction, strict positivity + nested inductive + recursor + canonical `Quot` verification, and exact unbounded bitwise transitive `sorryAx`/axiom analysis).
- **`#![no_std]` Pre-Apoptosis Corpus Interpretation (`lbc-analyze`, outside TCB):**
  - Strictly outside the TCB (`lbc-isa`, `lbc-vm`, and `lbc-kernel` never depend on `lbc-analyze`).
  - Feature-gated `skeleton` formatter (`default = ["skeleton"]`; disabled in `lbc-olean` and `lbc-ffi` so `core::fmt` formatting tables never bloat WASM builds).
  - Provides `AxiomTaint` (256-bit inline mask + sorted spill `Vec<u32>`), `DeclDigest`, `CorpusIndex` with transitive dependency-cone BFS (`extract_dependency_cone`), `PreApoptosisAnalyzer` (runs while proof bodies are still live in `ScratchArena`), and `export_skeleton` (reads exclusively from `PermArena`, emitting proof-free canonical signatures/definitions).
- **C ABI & WebAssembly (`lbc-ffi`):** Exports `lbc_verify_bundle`, `lbc_session_new`, `lbc_session_verify_lbc`, `lbc_session_digest_count`, `lbc_session_get_digest` (exact 48-byte `LbcDeclDigestFfi` with explicit `_reserved: u32` aligning `taint_words` to offset 16; return codes `0` ok, `1` out-of-range, `2` `analyze` feature disabled, `-1` null pointer), and `lbc_session_free` ([leanbc.h](crates/lbc-ffi/include/leanbc.h)). Feature `analyze` (default on) is optional: `wasm32-unknown-unknown` builds at **186 KB** (`190,274 B`, `--no-default-features` bare TCB) and **200 KB** (`204,786 B`, default with `analyze`).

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

# Build WASM (bare TCB or full with analyze) + C staticlib and run C ABI smoke test
cargo build --profile wasm --target wasm32-unknown-unknown -p lbc-ffi --no-default-features
cargo build --profile wasm --target wasm32-unknown-unknown -p lbc-ffi
cargo build --release -p lbc-cli -p lbc-ffi
./target/release/leanbc compile /tmp/BenchSuite.olean -o /tmp/bench_suite.lbc
cc -O2 tests/c_smoke.c target/release/liblbc_ffi.a -o /tmp/c_smoke
/tmp/c_smoke /tmp/bench_suite.lbc
```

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
- Mathlib-scale stress test (`sedenion/formal/CliffordWittSFAP.olean`): cleared `PUnit.ext_iff`, `String.rawEndPos_empty`, and `Lean.Grind.Ring.toIntModule`, streaming **17.02 s** into the Mathlib closure at **91.4 MB peak RSS** (`95,830,016` bytes) before hitting the 1024-frame VM recursion cap on `Int64.zero_div` (`VM call depth exceeded`).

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
