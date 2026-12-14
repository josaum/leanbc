# Technical Debt Register — `leanbc`

Point-in-time register of consciously accepted (`Deliberate / Prudent`) and discovered (`Inadvertent`) debt using Martin Fowler's Quadrant. `Deliberate / Reckless` debt is rejected. Every `TODO(TD-NNN)` in code MUST map here.

## Active Entries (`TD-001`–`TD-008`)

### `TD-001` — Missing Root `LICENSE` File
- **Status:** `Closed` (`2026-12-14` — added root Apache-2.0 `LICENSE` matching `Cargo.toml:18` and `tools/leanbc-arrow/Cargo.toml:5`)
- **Date / Ref:** `2026-12-13` · Commit `2eb500d`
- **Fowler Quadrant:** `Inadvertent / Prudent`
- **Rationale:** `Cargo.toml:18` and `tools/leanbc-arrow/Cargo.toml:5` declare `license = "Apache-2.0"`, but no `LICENSE` or `LICENSE-APACHE` file exists at repo root.
- **Affected Files:** Root directory, `Cargo.toml`, `tools/leanbc-arrow/Cargo.toml`
- **Ongoing Cost:** Resolved — root Apache License 2.0 text is present for automated scanners and downstream `atlas-brain` packaging.
- **Repayment Trigger:** Before first tagged release (`v0.2.0`) or crates.io publish.
- **Owner / Target Milestone:** `@josaum` · Milestone `M2`

### `TD-002` — Missing `std::panic::catch_unwind` at Native `lbc-ffi` `extern "C"` Boundaries
- **Status:** `Open`
- **Date / Ref:** `2026-12-13` · Commit `2eb500d`
- **Fowler Quadrant:** `Inadvertent / Prudent`
- **Rationale:** `crates/lbc-ffi/src/lib.rs` builds as `cdylib`/`staticlib` under `[profile.release]` (`panic = "unwind"`), while only `[profile.wasm]` sets `panic = "abort"`. Unwinding across `extern "C"` is UB on native hosts.
- **Affected Files:** `crates/lbc-ffi/src/lib.rs`
- **Ongoing Cost:** Any unexpected panic inside FFI calls risks undefined behavior in C/Python host processes.
- **Repayment Trigger:** Before embedding `liblbc_ffi` in long-running native host daemons.
- **Owner / Target Milestone:** `@josaum` · Milestone `M2`

### `TD-003` — `rustfmt` Drift & Missing CI Format Gate
- **Status:** `Open`
- **Date / Ref:** `2026-12-13` · Commit `2eb500d`
- **Fowler Quadrant:** `Deliberate / Prudent`
- **Rationale:** 41 Rust files in the core workspace currently fail `cargo fmt -- --check` (`tools/leanbc-arrow` passes), and `.github/workflows/verification.yml` omits a `cargo fmt --check` step.
- **Affected Files:** `crates/**/*.rs`, `.github/workflows/verification.yml`
- **Ongoing Cost:** Formatting noise in diffs when editors run `rustfmt` on save.
- **Repayment Trigger:** Dedicated style-only PR running `cargo fmt --all` + enabling CI gate.
- **Owner / Target Milestone:** `@josaum` · Milestone `M2`

### `TD-004` — `tools/leanbc-arrow` Excluded from CI & Lean-Dependent Test Marked `#[ignore]`
- **Status:** `Closed` (`2026-12-14` — added `cargo clippy --all-targets --locked -- -D warnings` and `cargo test --release --locked -- --include-ignored` for `tools/leanbc-arrow` in `.github/workflows/verification.yml`)
- **Date / Ref:** `2026-12-13` · Commit `2eb500d`
- **Fowler Quadrant:** `Deliberate / Prudent`
- **Rationale:** `tools/leanbc-arrow` is a separate `[workspace]` to keep core `Cargo.lock` dependency-free (`INV-001`), so `.github/workflows/verification.yml` does not currently build, clippy, or test it, and `tools/leanbc-arrow/tests/stream.rs:15` is `#[ignore = "requires Lean 4 on PATH"]`.
- **Affected Files:** `.github/workflows/verification.yml`, `tools/leanbc-arrow/tests/stream.rs`
- **Ongoing Cost:** Resolved — PR CI now lints and runs all `tools/leanbc-arrow` tests including live Lean 4 `entry-digests-v1` receipt streaming.
- **Repayment Trigger:** Add `tools/leanbc-arrow` build/clippy/test (with `--include-ignored` since CI installs Lean 4) to `verification.yml`.
- **Owner / Target Milestone:** `@josaum` · Milestone `M2`

### `TD-005` — Silent Vacuous Pass in Lean-Dependent `lbc-olean` Unit Tests
- **Status:** `Open`
- **Date / Ref:** `2026-12-13` · Commit `2eb500d`
- **Fowler Quadrant:** `Deliberate / Prudent`
- **Rationale:** Several tests in `crates/lbc-olean/src/stream.rs` (`lines 2364, 2399, 2428`) silently `return;` when `Init/*.olean` is absent on `PATH`.
- **Affected Files:** `crates/lbc-olean/src/stream.rs`
- **Ongoing Cost:** `cargo test --workspace` reports green in Lean-less devboxes without actually exercising live `.olean` streaming.
- **Repayment Trigger:** Gate strict non-skip mode via `LEANBC_REQUIRE_LEAN=1` in CI.
- **Owner / Target Milestone:** `@josaum` · Milestone `M2`

### `TD-006` — Split Lean Toolchain (`v4.35.0` vs `v4.36.0`) & Unpinned Rust MSRV
- **Status:** `Open`
- **Date / Ref:** `2026-12-13` · Commit `2eb500d`
- **Fowler Quadrant:** `Deliberate / Prudent`
- **Rationale:** CI and `scripts/kernel_arena.py:267` pin Lean `v4.35.0` (matching `atlas-brain`'s 3 sovereign proof planes), while `README.md`, `BenchSuite.lean`, `lbc-olean/src/loader.rs`, and `stream_formal_papers.py` target Lean `v4.36.0` (matching `jcube/lean/`). Root `Cargo.toml` also lacks `rust-version` / `rust-toolchain.toml` (edition 2024 + `let`-chains require Rust `>=1.88`).
- **Affected Files:** `Cargo.toml`, `.github/workflows/verification.yml`, `scripts/kernel_arena.py`, `tests/lean-fixtures/BenchSuite.lean`
- **Ongoing Cost:** Toolchain ambiguity across devboxes and ecosystem consumers (`atlas-brain` v4.35.0 vs `jcube` v4.36.0).
- **Repayment Trigger:** Pin `rust-toolchain.toml` (`1.98.1` aligned with sibling repos) and document explicit dual-version Lean matrix (`v4.35.0` + `v4.36.0`) in CI.
- **Owner / Target Milestone:** `@josaum` · Milestone `M2`

### `TD-007` — Manifest & Python Script Tooling Gaps
- **Status:** `In Progress` (`2026-12-14` — `crates/lbc-pack/Cargo.toml` switched to `version.workspace = true`; Python lint/typecheck gates for `scripts/*.py` remain)
- **Date / Ref:** `2026-12-13` · Commit `2eb500d`
- **Fowler Quadrant:** `Inadvertent / Prudent`
- **Rationale:** `crates/lbc-pack/Cargo.toml:3` hardcoded `version = "0.1.0"` instead of `version.workspace = true` (fixed); `scripts/*.py` (6 scripts, 1,823 LOC) still lack `pyproject.toml`, `ruff`, and `mypy` gates.
- **Affected Files:** `scripts/*.py` (`crates/lbc-pack/Cargo.toml` resolved)
- **Ongoing Cost:** Python harness regressions are only caught by `test_kernel_arena.py`.
- **Repayment Trigger:** Next release prep (`M2`).
- **Owner / Target Milestone:** `@josaum` · Milestone `M2`

### `TD-008` — 50M VM Fuel Cap on Deeply Boxed Mathlib Arithmetic (`Int32.instRxcHasSize_eq`)
- **Status:** `Open`
- **Date / Ref:** `2026-12-13` · Commit `2eb500d`
- **Fowler Quadrant:** `Deliberate / Prudent`
- **Rationale:** Documented in `README.md:217` — full CIC verification of `sedenion/formal/CliffordWittSFAP.olean` hits the `50_000_000` VM fuel cap on `Int32.instRxcHasSize_eq`.
- **Affected Files:** `crates/lbc-vm/src/well_known.rs`, `crates/lbc-vm/src/machine.rs`, `crates/lbc-kernel/src/checker.rs`
- **Ongoing Cost:** Blocks fuel-bounded verification of deeply boxed `Int32`/`UInt32`/`BitVec` proofs without raising fuel.
- **Repayment Trigger:** Layer-3 unboxed `Int32 -> UInt32 -> BitVec -> Fin -> Nat` hardware carrier lifting (`M3`).
- **Owner / Target Milestone:** `@josaum` · Milestone `M3`
