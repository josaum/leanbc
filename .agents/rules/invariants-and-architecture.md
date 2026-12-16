---
trigger: model_decision
description: "Enforce leanbc TCB isolation, CIC soundness invariants (INV-001 to INV-012), fail-closed C/Arrow receipt contracts, and cross-repo compatibility with atlas-brain and jcube."
---

# Invariants & Architectural Discipline (`leanbc`)

- Consult `docs/engineering/INVARIANTS.md` (`INV-001`–`INV-012`) before editing `lbc-isa`, `lbc-vm`, `lbc-kernel`, `lbc-olean`, `lbc-ffi`, or `tools/leanbc-arrow`.
- Never relax or remove an invariant without authoring an accepted MADR 4.0.0 ADR under `docs/adr/`.
- Respect the Explicit Non-Goals in `docs/engineering/CHARTER.md`: keep the `#![no_std]` TCB zero-dependency, fail closed on every invalid proof or unresolved import, and treat `lbc-profile` / `.lbcj` / `scripts/train_lejepa*.py` as strictly untrusted offline research layers.
- Preserve the `entry-digests-v1` Zstd Arrow IPC contract (`arrow-* = "=60.1.0"`) consumed by `josaum/atlas-brain` (`scripts/certify_discovery.py`) per `docs/adr/0001-ecosystem-integration-jcube-atlas-leio-leanbc.md`.
