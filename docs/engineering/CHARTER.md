# Project Charter — `leanbc`

**Status:** Active (Living Single Source of Truth)
**Snapshot Anchor:** `2026-12-13` · Workspace `v0.1.0` · Git `HEAD` `2eb500d`
**Governance Meta-ADR:** [ADR-0000: Adopt MADR 4.0.0 & 3-Tier Antigravity SWE OS](../adr/0000-use-madr-and-engineering-os.md)
**Ecosystem ADR:** [ADR-0001: Four-Repo Ecosystem Integration (`jcube`, `atlas-brain`, `leio-code`, `leanbc`)](../adr/0001-ecosystem-integration-jcube-atlas-leio-leanbc.md)

---

## 1. Canonical Project Identity

- **Title:** `leanbc` — 100% Streaming In-Memory Lean 4 Bytecode Compiler, Analyzer & Proof Checker
- **Repository:** [`https://github.com/josaum/leanbc`](https://github.com/josaum/leanbc)
- **Workspace Version / Edition / License:** `0.1.0` · Rust Edition `2024` · `Apache-2.0` *(root `LICENSE` file tracked in [`TD-001`](TECH_DEBT.md#td-001))*
- **North-Star Vision:** Deliver a minimal, zero-dependency, `#![no_std]` clean-room Rust Trusted Computing Base (TCB) that verifies and reduces Lean 4 CIC proofs 100% in-memory via O(1)-stack streaming bytecode, exposing fail-closed C/WASM/Arrow IPC receipts (`entry-digests-v1`) and powering compact `.lbc3` codecs and bytecode-native LeJEPA+SIGReg premise retrieval.
- **Explicit Non-Goals:**
  1. Never add third-party crate dependencies to the 9-crate core workspace (`Cargo.lock` stays workspace-only; Arrow lives strictly in separate workspace `tools/leanbc-arrow/`).
  2. Never place `lbc-analyze`, `lbc-olean`, `lbc-pack`, `lbc-profile`, or Arrow inside the `#![no_std]` TCB (`lbc-isa`, `lbc-vm`, `lbc-kernel`).
  3. Never trust `.lbc` bytecode or synthesized/mined rewrite rules without passing the unmodified in-TCB `TypeChecker::is_def_eq` gate.
  4. Never emit partial verification receipts or retained digests when a module or proof fails verification.
  5. Never impose multi-team bureaucracy (`CODEOWNERS`, RACI) while solo-authored.

## 2. Contributor Attribution Policy (`solo`)

- **Sole Human Author & Maintainer:** **Dionisio Chiuratto Agourakis** (`@josaum`, `23/23` commits through `2eb500d`).
- **AI-Assisted Provenance:** AI sessions carry standard `Co-Authored-By:` git trailers; the human maintainer holds sole sign-off on TCB invariants, ADRs, debt acceptance, and releases.
- **Conditional Scaling Triggers:**
  - *Stage 1 (Current — Solo + AI):* `LICENSE` (`TD-001`), clean git identity, `Co-Authored-By:` trailers.
  - *Stage 2 (Small Team — `>=2` sustained maintainers across `>=2` months):* Activate `.github/CODEOWNERS` on `crates/lbc-{isa,vm,kernel}/` and assign milestone DRIs.
  - *Stage 3 (Multi-Team / Research Consortium — `>=5` recurring contributors):* Adopt All Contributors, CRediT (`ANSI/NISO Z39.104-2022`), and subsystem RACI.

## 3. Repository Architecture & Crate Boundary Map

| Path | Trust Level | Role |
| :--- | :--- | :--- |
| `crates/lbc-isa/` | **TCB (`#![no_std]`)** | `.lbc` v1 binary codec, 16 B hash-consed `PermArena`/`ScratchArena`, `GenMap`/`GenSet`, `BigNat`, 32-bit ZAM ISA |
| `crates/lbc-vm/` | **TCB (`#![no_std]`)** | In-TCB bytecode recompiler, O(1)-stack call-by-name ZAM VM, lazy path, `CertifiedRewriteTable`, structural `WellKnown` |
| `crates/lbc-kernel/` | **TCB (`#![no_std]`)** | Lean-4-compatible CIC proof checker (`LbcStreamSession`), adaptive controller, `certify_rewrite`, 50+ negative soundness tests |
| `crates/lbc-analyze/` | Untrusted (`#![no_std]`) | Unbounded `AxiomTaint` (256-bit + spill), `DeclDigest`, `CorpusIndex`, pre-apoptosis analyzer, `skeleton` exporter |
| `crates/lbc-pack/` | Untrusted (`#![no_std]`) | `.lbc2`, 7-stage `.lbc3` (Re-Pair/Holland/Hamilton/Napier/Dirac/Maxwell/rANS), `.lbcp` packs, tiny-encoder codegen |
| `crates/lbc-olean/` | Untrusted (`std`) | Zero-AST read-only `mmap` `.olean`/`.server`/`.private` streamer, pinned-spine corpus graph, public-Axiom→private-Opaque upgrade |
| `crates/lbc-ffi/` | Boundary (`std`) | C ABI (`include/leanbc.h`, 48 B `LbcDeclDigestFfi`) & bare/full `wasm32-unknown-unknown` exports |
| `crates/lbc-cli/` | Untrusted (`std`) | `leanbc` CLI (`stream`, `audit`, `corpus`, `check`, `compile`, `inspect`, `disasm`, `bench`) |
| `crates/lbc-profile/` | Untrusted (`std`) | Offline 3-layer Extension Pack miner, `.lbcj` DAG exporter, CPU DAG LeJEPA+SIGReg, kernel-verified equational prover |
| `tools/leanbc-arrow/` | Separate `[workspace]` | Streams verified entry-module digests as Zstd Arrow IPC (`leanbc.format=entry-digests-v1`, `arrow-* = "=58.3.0"`) |
| `scripts/` & `tests/` | Test / Research | Lean Kernel Arena differential suite (`kernel_arena.py`), GCS `PaperLib` feeder, `.lbcj` PyTorch trainers, `c_smoke.c`, Lean fixtures |
