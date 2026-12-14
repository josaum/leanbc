# Roadmap & Milestone Charters — `leanbc`

Update only on real state transitions (`PLANNED` → `IN_PROGRESS` → `BLOCKED` → `DONE` / `DEFERRED`).

## Verified Recent Milestones

- **Core TCB & O(1)-Stack VM (`41a44b8` → `d854b52`):** Flattened WHNF/bytecode continuations to O(1) call stack, added 3-layer Certified Extension Pack + TCB rewrite gate (`cd9c8f8`), 7-stage `#![no_std]` `.lbc3` tiny-encoders (`6deac93`), and verified 358,849 Mathlib+Sedenion declarations against Lean 4.36.0 (`d854b52`).
- **LeJEPA + SIGReg & Proof Search (`b82408b` → `4fd940d`):** Added `.lbcj` post-order DAG exporter, Stratum-Centered 17-pt Epps–Pulley SIGReg, causal premise retrieval, pinned-spine corpus streaming, GCS `PaperLib` feeder, and equational prover.
- **Hardening & Arrow Receipts (`6032974` → `2eb500d`, PRs #1–#4):** Bounded open-Nat literal probing (#1), enumerated custom axiom bits + active `.olean` regions (#2), iterative Nat offset comparison (#3), and streaming checked entry digests over Zstd Arrow IPC (`tools/leanbc-arrow`, #4).

## Active Milestones

### M1 — Antigravity Engineering OS & Four-Repo Integration Governance
- **Status:** `DONE` (`2026-12-13`)
- **DRI:** Dionisio Chiuratto Agourakis (`@josaum`)
- **Objective:** Establish the 3-tier Antigravity SWE OS (`AGENTS.md`, scoped rules, vendored skills, read-only subagents, hooks/validator, living governance/ADR/research docs) and codify the 4-repo integration contract (`ADR-0001`).
- **Explicit Non-Goals:** Changing TCB verification logic, `.lbc` binary layout, or `entry-digests-v1` Arrow schema.
- **Binary Exit Criteria (DoD):**
  - [x] `python3 .agents/scripts/validate_swe_os.py --strict` exits `0`.
  - [x] `cargo clippy --workspace --locked --all-targets -- -D warnings` exits `0`.
  - [x] `ulimit -s 65536 && cargo test --workspace --locked` passes 100%.
  - [x] `python3 -m unittest discover -s scripts -p 'test_kernel*.py'` passes 100%.

### M2 — CI, Packaging & FFI Hardening (`TD-001`–`TD-007`)
- **Status:** `PLANNED`
- **DRI:** Dionisio Chiuratto Agourakis (`@josaum`)
- **Objective:** Close operational hygiene debt ahead of `v0.2.0`: add root `LICENSE` (`TD-001`), wrap native `lbc-ffi` `extern "C"` calls in `catch_unwind` (`TD-002`), format workspace + gate `cargo fmt --check` (`TD-003`), add `tools/leanbc-arrow` build/clippy/test to CI (`TD-004`), add `LEANBC_REQUIRE_LEAN=1` non-skip CI mode (`TD-005`), align `rust-toolchain.toml` (`1.98.1`) + explicit Lean `v4.35.0`/`v4.36.0` CI matrix (`TD-006`), and unify `lbc-pack` workspace version (`TD-007`).
- **Binary Exit Criteria (DoD):**
  - [ ] `TD-001` through `TD-007` marked `Closed` in `docs/engineering/TECH_DEBT.md`.
  - [ ] `.github/workflows/verification.yml` tests both core workspace and `tools/leanbc-arrow` with zero warnings and zero silent skips.

### M3 — Layer-3 Unboxed Carriers & Cross-Repo Lean `v4.36.0` Verification (`TD-008`)
- **Status:** `PLANNED`
- **DRI:** Dionisio Chiuratto Agourakis (`@josaum`)
- **Objective:** Lift `Int32 -> UInt32 -> BitVec -> Fin -> Nat` hardware carriers to eliminate the 50M fuel cap on `Int32.instRxcHasSize_eq` (`TD-008`) and add reproducible cross-repo audit harnesses verifying `josaum/jcube/lean` (`TailFlow`, `v4.36.0`) and `josaum/atlas-brain` certificates (`v4.35.0`).
- **Binary Exit Criteria (DoD):**
  - [ ] `CliffordWittSFAP.olean` verifies within default fuel cap (`TD-008` closed).
  - [ ] Automated smoke check confirms `tools/leanbc-arrow` `entry-digests-v1` matches `atlas-brain/scripts/certify_discovery.py` expectations.
