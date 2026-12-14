# leanbc — Streaming In-Memory Lean 4 Bytecode Compiler, Analyzer & Proof Checker

Canonical project index and always-on Antigravity rules for `josaum/leanbc` (`0.1.0`, Apache-2.0, Rust Edition 2024).

## Project Identity (SSoT: `docs/engineering/CHARTER.md`)

- **Title:** `leanbc` — 100% Streaming In-Memory Lean 4 Bytecode Compiler, Analyzer & Proof Checker
- **Vision:** A zero-dependency, `#![no_std]`, clean-room Rust Trusted Computing Base (TCB) for Lean 4 CIC proof verification and reduction—streaming `.olean` modules in-memory with O(1) call-stack WHNF, fail-closed C/WASM/Arrow IPC receipts, `.lbc3` tiny-encoders, and bytecode-native LeJEPA+SIGReg premise retrieval.
- **Non-Goals:** No third-party crates in the core workspace (`Cargo.lock` = 9 workspace crates only); no untrusted crates (`lbc-analyze`, `lbc-olean`, `lbc-pack`, `lbc-profile`, Arrow) inside the TCB; no silent partial receipts on verification failure; no custom axioms or unverified rewrites.
- **Attribution:** Solo author **Dionisio Chiuratto Agourakis** (`@josaum`) + AI `Co-Authored-By:` provenance. Conditional team scaling triggers live in `docs/engineering/CHARTER.md`.

## Hard Invariants (Registry: `docs/engineering/INVARIANTS.md`, `INV-001`–`INV-012`)

- **`INV-001` (Zero-Dep `#![no_std]` TCB):** `lbc-isa`, `lbc-vm`, and `lbc-kernel` remain `#![no_std]` + `alloc` with zero external crates and never depend on `lbc-analyze`, `lbc-olean`, `lbc-pack`, `lbc-profile`, or Arrow (`tools/leanbc-arrow` is a separate `[workspace]`).
- **`INV-002` (Soundness Negative Suite):** All 50+ adversarial negative tests in `crates/lbc-kernel/tests/soundness_negative.rs` pass (safety levels, cycles, free/loose vars, 4 `QuotKind`s, strict positivity, subsingleton/large-elim, structural `WellKnown` validation).
- **`INV-003` & `INV-004` (Untrusted Inputs & Zero-Trust Rewrite Gate):** `.lbc`/`.olean` streams are untrusted (`Bundle::decode` validates checksum/UTF-8/topological order and `lbc-vm` recompiles bytecode); every rewrite/synthesized proof passes unmodified `TypeChecker::is_def_eq` (`certify_rewrite`) inside ephemeral `ScratchArena`.
- **`INV-005` (Dual-Arena Apoptosis & O(1)-Stack VM):** Bit 31 separates `PermArena` (0) from `ScratchArena` (1) with per-declaration apoptosis; WHNF/bytecode runs on explicit heap frames with bounded `fuel_per_decl` (`50_000_000`) and dedicated `eta_depth`.
- **`INV-006` & `INV-007` (Fail-Closed Receipts, C ABI & WASM):** Failed verification clears all `lbc-ffi` session digests and emits zero stdout bytes from `tools/leanbc-arrow` (`leanbc.format=entry-digests-v1`). `LbcDeclDigestFfi` stays 48 B (`taint_words` @ offset 16); bare WASM builds without `diagnostic-names`/`skeleton`.
- **`INV-008`–`INV-010` (Unbounded Taint, Minimal `unsafe` & CI Parity):** Transitive `sorryAx`/custom axioms track beyond 256 axioms (`AxiomTaint` spill vec); `lbc-olean` upgrades public `Axiom` stubs to private `Opaque` bodies and rejects missing imports; `unsafe` stays strictly confined to 2 `LevelId` casts, read-only `mmap` (`LEANBC_NO_MMAP=1` fallback), and `lbc-ffi`.
- **`INV-011` & `INV-012` (Workspace Hygiene & Ecosystem Contract):** `.agents/teamwork/` stays gitignored, `validate_swe_os.py --strict` exits `0`, every `TODO`/`FIXME`/`HACK` cites `TD-NNN`, and `entry-digests-v1` Zstd Arrow IPC (`arrow-* = "=58.3.0"`) remains compatible with `atlas-brain` (`scripts/certify_discovery.py`) and `jcube` Lean `v4.36.0` proofs.

## Verified Commands

```bash
cargo clippy --workspace --locked --all-targets -- -D warnings
ulimit -s 65536 && cargo test --workspace --locked
cargo build --locked --release -p lbc-cli -p lbc-ffi
cargo build --locked --profile wasm --target wasm32-unknown-unknown -p lbc-ffi --no-default-features
cargo build --locked --release --manifest-path tools/leanbc-arrow/Cargo.toml
cargo test --locked --release --manifest-path tools/leanbc-arrow/Cargo.toml
python3 -m unittest discover -s scripts -p 'test_kernel*.py'
python3 .agents/scripts/validate_swe_os.py --strict
```

## Directory Map

- `crates/lbc-{isa,vm,kernel}/` — `#![no_std]` zero-dep Trusted Computing Base (`.lbc` format, O(1)-stack ZAM VM, CIC proof checker).
- `crates/lbc-{analyze,pack,olean,ffi,cli,profile}/` — Outside-TCB axiom analyzer, 7-stage `.lbc3` tiny-encoders, zero-AST `.olean` mmap streamer, C/WASM FFI (`include/leanbc.h`), `leanbc` CLI, and LeJEPA+SIGReg research/prover.
- `tools/leanbc-arrow/` — Separate Cargo workspace (`arrow-* = "=58.3.0"`) streaming Zstd Arrow IPC receipts (`entry-digests-v1`).
- `scripts/` & `tests/` — Lean Kernel Arena differential harness (`kernel_arena.py`), GCS `PaperLib` feeder, `.lbcj` PyTorch LeJEPA trainers, `c_smoke.c`, and Lean fixtures.
- `docs/{engineering,adr,research}/` & `.agents/` — Living governance, MADR 4.0.0 ADRs, research notebook, scoped rules, skills, and validator scripts.

## Ecosystem Integration (ADR-0001)

- **Consumed by `josaum/atlas-brain`:** `tools/leanbc-arrow` streams `entry-digests-v1` Zstd Arrow IPC receipts into `atlas-brain/scripts/certify_discovery.py` to audit generated `Certificate.lean` proofs (`standard_axiom`, `custom_axiom`, `sorry`, `theorem`, `dag_nodes`).
- **Audits `josaum/jcube`:** `leanbc stream` / `audit` independently verifies `jcube/lean/` (`TailFlow`, Lean `v4.36.0`) `.olean` artifacts and zero-axiom guarantees.
- **Navigated by `josaum/leio-code`:** `.leio-code/` and `.leio/` are gitignored for local code-graph MCP navigation.

## Progressive Disclosure Index

- **Rules (`.agents/rules/`):** `invariants-and-architecture.md`, `rust-and-tcb-standards.md`, `testing-and-differential.md`, `git-and-evolution.md`, `problem-solving-and-research.md`, `self-critic-and-debt.md`, `docs-and-changelog.md`.
- **Skills (`.agents/skills/`):** `/swe-problem-structuring`, `/swe-problem-solving`, `/sota-paper-research`, `/hypothesis-and-discovery`, `/session-and-milestone-ops`, `/adr-and-evolution`, `/self-critic-and-debt`, `/test-and-git-hygiene`.
- **Subagents (`.agents/agents/`):** `self-critic.md`, `research-synthesizer.md` (read-only).
