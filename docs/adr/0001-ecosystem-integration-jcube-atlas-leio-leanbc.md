---
status: accepted
date: 2026-12-13
deciders: "Dionisio Chiuratto Agourakis (@josaum)"
consulted: "N/A"
informed: "N/A"
---

# ADR-0001: Federated Four-Repository Ecosystem Integration (`jcube`, `atlas-brain`, `leio-code`, `leanbc`)

## Context and Problem Statement

Four sibling repositories authored by `@josaum` already form a coupled, multi-language software and formal-verification ecosystem on both local workstations (`/Users/josaum/projects/{jcube,atlas-brain,leio-code,leanbc}`) and GitHub (`josaum/{jcube,atlas-brain,leio-code,leanbc}`):

1. **`josaum/jcube` (`event-jepa-cube` / `jcube-arrow-ipc`):** Pure-Rust Arrow C Data/IPC & CPU graph learning engine, heavy-tailed `TailFlow`/`HyperTailFlow`, TBox+ABox ontology engine, Arrow-first DB/Databricks connectors, and Lean 4 `v4.36.0` proofs (`0 sorry`).
2. **`josaum/atlas-brain` (`AI Brain` / `atlas-brain`):** Zero-token deterministic decision substrate (`Mirabilis Abbreviatio`: `CanonSpace` + `WarrantState`), ontology-first MCP `2026-07-28` runtime, 3 sovereign Lean 4 `v4.35.0` proof planes, Rust native/reasoner/OR/discovery planes, and enterprise Medallion cartridges.
3. **`josaum/leio-code` (`LEIO Code`):** Local Rust CLI + 19-tool stdio / hosted Streamable HTTP MCP for bounded code graphs, stateful navigation, executable doctors, anchored-or-refuse Oxigraph `0.5.10` SPARQL knowledge, Arrow Flight `SemanticBus` + `SIGReg`/`EmbeddingGEPA` harness, and offline JSON-LD 1.1 + W3C PROV evidence.
4. **`josaum/leanbc` (`leanbc` / `tools/leanbc-arrow`):** Zero-dependency `#![no_std]` clean-room Rust Lean 4 CIC proof kernel and O(1)-stack ZAM VM, fail-closed C/WASM/Zstd Arrow IPC receipt streamer (`entry-digests-v1`), `.lbc3` tiny-encoders, and `.lbcj` DAG LeJEPA+SIGReg premise retrieval.

Without an explicit cross-repository integration contract, hidden version pins (such as `atlas-brain`'s exact `== "0.5.1"` check on `event-jepa-cube`), split Lean 4 toolchains (`v4.35.0` vs `v4.36.0`), un-gated cross-repo Rust/Arrow boundaries, and divergent agent configurations create silent breakage across repos.

## Decision Drivers

- **Zero monorepo coupling:** Keep all four repositories independently buildable, testable, and releasable with their own licenses (`MIT`, mixed `MIT`/`Proprietary`, dual `MIT OR Apache-2.0`, `Apache-2.0`) and TCB boundaries (especially `leanbc`'s zero-dependency `#![no_std]` workspace).
- **Wire-level & ABI interoperability:** Standardize on typed Apache Arrow (`arrow-* = "=60.1.0"` in Rust since 2026-12-16, `"=58.3.0"` before, `pyarrow>=23–25` in Python), Zstd-compressed bounded Arrow IPC batches (`<= 256` rows for receipts/streams), offline JSON-LD 1.1 + W3C PROV, and MCP.
- **Fail-closed epistemic safety:** Preserve strict trust boundaries when artifacts cross repository lines.
- **Uniform 3-tier Antigravity SWE OS:** Run the same progressive-disclosure Engineering OS (`AGENTS.md`, scoped `.agents/rules/`, read-only subagents, deterministic hooks/validators, MADR 4.0.0 ADRs, and living `docs/{engineering,adr,research}/`) across all four repos without breaking repo-specific invariants (e.g., `atlas-brain`'s `brain:sourcePath` pins or `leio-code`'s `skill-contract` doctor).

## Considered Options

- **Option 1 (Chosen): Federated per-repo Engineering OS + synchronized `ADR-0001` interface contracts.** Each repo owns its own tailored Engineering OS and verifies its own invariants locally, while carrying this shared integration contract governing wire schemas, toolchain alignment, epistemic trust boundaries, and change-coordination checklists.
- **Option 2: Merge all four repos into a single monorepo.** Rejected — conflicts with mixed public/private visibility (`atlas-brain` is private with proprietary cartridges), incompatible licenses, and `leanbc`'s strict zero-dep `Cargo.lock` TCB invariant.
- **Option 3: Informal ad-hoc pins with no cross-repo contract.** Rejected — already caused hard version coupling (`multiview.py:13` pinning `event-jepa-cube == 0.5.1`) and split CI coverage on `atlas-discovery` and `tools/leanbc-arrow`.

## Decision Outcome

Chosen option: **Option 1 (Federated Engineering OS + Synchronized Interface Contracts)**.

### 1. Canonical Cross-Repository Integration Matrix

| Producer → Consumer | Concrete Interface & Wire Contract | Pin / Verification Surface | Trust / Epistemic Rule |
| :--- | :--- | :--- | :--- |
| **`jcube` → `atlas-brain`** *(Rust)* | `jcube-arrow-ipc` (`jcube_arrow_ipc::fit_graph`) linked by `atlas-discovery/Cargo.toml` (`atlas-discovery/src/encoder.rs`) | Git rev pin (`b1f7542...`); `jcube_graph_abi_version() == 1`; `arrow-* = "=60.1.0"` | Learned relational/entity bindings enter Atlas strictly as **Standard data** (`○`/`◇`), never `●`. |
| **`jcube` → `atlas-brain`** *(Python)* | `event-jepa-cube` (`column_signature`, typed Arrow streams) consumed by `scripts/import_jcube.py`, `scripts/certify_discovery.py`, `cartridges/atlas/canon_v3/multiview.py` | Migrate exact `== "0.5.1"` assert (`atlas-brain` `TD-008`) to `>= "0.5.1"` + ABI capability check before JCube `v0.6.0` | Reject untyped/null-typed/incompatible Arrow schemas without sample inference; preserve `node_id` keys. |
| **`atlas-brain` ↔ `jcube`** *(Eval)* | `jcube/scripts/eval_atlas_amazon_benchmark.py` (`--atlas-url http://localhost:8000/ask` or saved responses) | Documented in `jcube/docs/MULTI_TARGET_WHEELS_AND_ATLAS_INTEGRATION.md` | External black-box scorecard only; zero runtime coupling back into `jcube`. |
| **`leanbc` → `atlas-brain`** *(Proof Receipts)* | `tools/leanbc-arrow` streams Zstd Arrow IPC (`leanbc.format=entry-digests-v1`, 8 non-null columns, `<= 256` rows/batch) audited by `atlas-brain/scripts/certify_discovery.py` | `arrow-* = "=60.1.0"`; `atlas-brain/scripts/tests/test_jcube_certificate.py`; `leanbc/tools/leanbc-arrow/tests/stream.rs` | **Fail-closed:** zero stdout bytes emitted on verification failure; audited certificates still enter Atlas as **Standard data** unless signed by governance. |
| **`leanbc` → `jcube`** *(Independent Proof Audit)* | `leanbc stream` / `audit` verifies `jcube/lean/TailFlow/*.olean` (`v4.36.0`) and zero-axiom guarantees without Lean's C++ kernel | `jcube/lean/` (`v4.36.0`, `0 sorry`) + `leanbc` Lean `v4.36.0` compatibility (`BenchSuite.lean`) | Independent second-opinion audit; zero build dependency from `jcube` onto `leanbc`. |
| **`leio-code` → `atlas-brain`** *(Engineering Evidence)* | Optional read-only CLI (`LEIO_CODE_BIN`) or MCP bridge (`app/atlas_brain/{leio_bridge,leio_mcp_client}.py`, `.codex/config.toml`, `.leio-code/config.toml`) | Offline JSON-LD 1.1 + W3C PROV (`mcp/contracts/context.jsonld`) + anchored-or-refuse SPARQL (`leio-knowledge-core`) | Read-only engineering evidence only; enters Atlas as **Standard data**; `grounded = true` strictly on non-empty Oxigraph bindings. |
| **`leio-code` → All 4 Repos** *(Agent Code Navigation)* | Local 19-tool stdio MCP (`packaging/register-mcp.js` → Antigravity `mcp_config.json`), `src/code_graph.rs` (`event_jepa_cube` → `jcube/event_jepa_cube`), per-repo `.leio-code/` isolation | `LEIO_INDEX_PATH` read-only checkout support; `.leio-code/` gitignored in sibling repos | One `repo_root` per query; zero transcript persistence; future multi-repo N-Quads federation per `leio-code` M3. |

### 2. Shared Toolchain & Contract Alignment Policy

1. **Rust Toolchain:** Target pinned `1.98.1` across all four repos (`jcube`, `atlas-brain`, `leio-code` already pinned; `leanbc` tracked in `TD-006`). All Rust builds/tests use `--locked`.
2. **Apache Arrow Wire Version:** Pin Rust `arrow-* = "=60.1.0"` across `jcube`, `atlas-brain`, `leio-code`, and `leanbc/tools/leanbc-arrow`, moved together from `"=58.3.0"` on 2026-12-16 (matching `pyarrow>=23.0.1` in `jcube` and `pyarrow>=25.0.1` in `atlas-brain`).
3. **Lean 4 Dual-Version Awareness:** `atlas-brain` (3 sovereign planes) and `leanbc` CI Kernel Arena currently pin `v4.35.0`, while `jcube/lean` (`TailFlow`) and `leanbc` `BenchSuite.lean`/`PaperLib` target `v4.36.0`. Any Lean toolchain bump MUST update cross-repo audit notes here or via a superseding ADR.
4. **Epps–Pulley `SIGReg` / `LeJEPA` / `GEPA` Lineage:** `jcube`, `leio-code` (`leio-harness/src/{sigreg,gepa}.rs`), and `leanbc` (`lbc-profile/src/lejepa.rs`) share mathematical foundations while staying decoupled at build time; empirical discoveries and negative results remain explicitly scoped per repository (`docs/research/HYPOTHESES_AND_DISCOVERIES.md`).
5. **Change-Coordination Protocol (Expand-and-Contract):**
   - Before breaking `jcube-arrow-ipc` (`fit_graph`, `column_signature`, ABI v1) or bumping `event-jepa-cube` to `v0.6.0`: check `atlas-brain` (`atlas-discovery/Cargo.toml`, `scripts/import_jcube.py`, `cartridges/atlas/canon_v3/multiview.py`).
   - Before modifying `leanbc`'s `entry-digests-v1` schema or metadata keys: check `atlas-brain/scripts/certify_discovery.py` and `scripts/tests/test_jcube_certificate.py`.
   - Before modifying `leio-code`'s JSON-LD 1.1 PROV schema or stdio MCP envelopes: check `atlas-brain/app/atlas_brain/{leio_bridge,leio_mcp_client}.py`.

### Consequences

- **Good:** Every agent or contributor opening any of the four repositories immediately sees both its local invariants and its exact cross-repo blast radius without requiring a monorepo.
- **Bad / Tradeoffs:** Updates to cross-repo wire contracts require updating this ADR (or creating `ADR-0002`+) across affected sibling repositories.
- **Confirmation:** Verified by passing strict SWE OS validators across all four repositories (`validate_customizations.py --strict` in `jcube`, `validate_swe_os.py --strict` in `atlas-brain`, `leio-code`, and `leanbc`) alongside each repo's native lint/test gates.

## More Information

- Local Governance SSoT: [Project Charter](../engineering/CHARTER.md) · [Invariants](../engineering/INVARIANTS.md) · [Tech Debt](../engineering/TECH_DEBT.md)
- Governance Meta-ADR: [ADR-0000](0000-use-madr-and-engineering-os.md) · [Tactical Decision Log](DECISION_LOG.md)
