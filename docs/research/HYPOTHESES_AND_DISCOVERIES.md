# Engineering Lab Notebook: Ideas, Hypotheses & Discoveries — `leanbc`

Keep exploratory work strictly isolated from committed milestones in `docs/engineering/ROADMAP_AND_MILESTONES.md` and strictly outside the `#![no_std]` TCB (`INV-001`, `INV-004`).

## Ideas & Curiosities Inbox *(Untested — Zero Claims)*

- **CUR-001 (Layer-3 Unboxed Hardware Carriers):** Lifting `Int32 -> UInt32 -> BitVec -> Fin -> Nat` inside certified reduction rules to verify `Int32.instRxcHasSize_eq` within default 50M fuel (`TD-008`).
- **CUR-002 (JCube `TailFlow` Lean `v4.36.0` Streaming Audit):** Running `leanbc audit` + `tools/leanbc-arrow` directly on `josaum/jcube/lean/` `.olean` outputs to emit machine-readable `entry-digests-v1` receipts alongside `lake build`.

## Hypotheses (`HYP-NNN`) & Empirical Discoveries

### `HYP-001` — 7-Stage Multi-Chained `#![no_std]` `.lbc3` Tiny-Encoders (`6deac93`)
- **Question:** Can a 7-stage `#![no_std]` pipeline (Cayley DAG Re-Pair → Holland opcodes → Hamilton reverse-child DFS → Napier `clz` → Dirac 128-slot MTF → Maxwell channels → division-free 12-bit rANS) compress `.lbc` streams far beyond raw `.olean`/`.lbc` while preserving exact lossless round-trip decoding?
- **Status:** `Validated` (`crates/lbc-pack/`, `lbc-profile --pack --emit-lbc3`).

### `HYP-002` — Structural DAG LeJEPA + Stratum-Centered 17-pt Epps–Pulley SIGReg (`b82408b`, `715d42c`, `a8b2273`, `be1c6c1`)
- **Question:** Does training a 3-view structural DAG LeJEPA with stratum-centered (`z - mu`) 17-pt Epps–Pulley SIGReg over post-order `.lbcj` streams improve causal `proof_deps` premise selection without collapsing representation rank?
- **Status:** `Active` (`crates/lbc-profile/src/{jepa_dag,lejepa,prover}.rs`, `scripts/train_lejepa*.py`). Separate synthetic (`SynAU`) vs natural (`NatAU`) metrics are logged to prevent conflating proxy and real proof-dependency retrieval.

## Negative Results & Known Boundaries

- **Boxed Mathlib `Int32` Fuel Exhaustion (`README.md:217`, `TD-008`):** `sedenion/formal/CliffordWittSFAP.olean` exceeds the default `50_000_000` VM fuel cap on `Int32.instRxcHasSize_eq` under boxed kernel reduction. Kept visible until Layer-3 hardware carrier lifting is certified via `is_def_eq`.
