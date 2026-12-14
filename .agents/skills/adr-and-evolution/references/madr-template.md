# MADR 4.0.0 & Y-Statement Templates

## 1. MADR 4.0.0 Minimal ADR (`docs/adr/NNNN-<slug>.md`)
> **Immutability Rule:** Never edit the decision body of an `accepted` ADR. To reverse or evolve it, author a new ADR and update ONLY the old ADR's `status` to `superseded by ADR-NNNN`.

```markdown
---
status: "proposed" # proposed | accepted | deprecated | superseded by ADR-NNNN
date: YYYY-MM-DD
deciders: "<Author / Maintainers>"
consulted: "<Reviewers or N/A>"
informed: "<Stakeholders or N/A>"
---

# ADR-NNNN: <Short Decision Title>

## Context and Problem Statement
<2–4 sentences describing the architectural forces and problem.>

## Considered Options
- Option 1: <Chosen option>
- Option 2: <Strongest competing option (steelman)>
- Option 3: <Status quo / alternative>

## Decision Outcome
Chosen option: **Option 1**, because <key decisive criteria>.

### Consequences
- **Good:** <Primary benefit>
- **Bad / Tradeoffs:** <Accepted downside or linked `TD-NNN`>
- **Invariant Impact:** <Affected `INV-NNN` entries in `docs/engineering/INVARIANTS.md`>
```

## 2. Olaf Zimmermann Y-Statement (`docs/adr/DECISION_LOG.md`)
Use for smaller, tactical, or easily reversible design decisions instead of creating full ADR files:

```markdown
- **YYYY-MM-DD (DEC-NNN):** In the context of `<component / use case>`, facing `<concern / constraint>`, we decided for `<chosen option>` and neglected `<rejected alternatives>`, to achieve `<desired quality>`, accepting `<downside / tradeoff>`.
```
