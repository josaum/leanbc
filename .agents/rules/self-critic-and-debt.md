---
trigger: model_decision
description: "Apply before claiming task or milestone completion, during code or plan review, when logging technical debt or TODOs, or when running postmortems."
---

# Evidence Gate, Self-Critic & Technical Debt

- **Evidence Before Completion:** Never claim completion without fresh post-edit verification outputs and exit codes.
- **5-Point Self-Critic:** Before merging, check (1) Pre-Mortem failure modes, (2) Steelman alternative, (3) Edge/failure modes, (4) Invariant & debt check, (5) Cognitive bias audit.
- **Martin Fowler Tech Debt Quadrant:** Reject `Deliberate / Reckless` debt. Log `Deliberate / Prudent` and discovered debt with all 8 fields in `docs/engineering/TECH_DEBT.md` (`TD-NNN`) and cite `TODO(TD-NNN)` in code.
