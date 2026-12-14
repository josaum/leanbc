# RFC / Google Design Doc Template

Use this template for Cynefin **Complicated** architectural proposals, cross-layer interfaces, or major refactors. Use IETF RFC 2119 capitalized keywords (`MUST`, `MUST NOT`, `SHOULD`, `SHOULD NOT`, `MAY`).

---

```markdown
# RFC-NNNN: <Concise Title>

- **Status:** Draft | In Review | Accepted | Superseded | Rejected
- **Author(s):** <Name>
- **Date:** YYYY-MM-DD
- **Target Milestone:** <vX.Y.Z or M-N>
- **Related:** `INV-NNN`, `TD-NNN`, `HYP-NNN`, `ADR-NNNN`

## 1. Context & Scope (SCQA)
- **Situation:** <Uncontested baseline facts grounded in files/metrics.>
- **Complication:** <Exact tension, bottleneck, or invariant risk forcing change now.>
- **Question:** <One sharp, falsifiable engineering question.>
- **Answer:** <Concise summary of the proposed direction.>

## 2. Goals
- Goal 1 (measurable / verifiable)
- Goal 2

## 3. Explicit Non-Goals (Mandatory)
- Non-Goal 1 (what this design intentionally will NOT solve now)
- Non-Goal 2

## 4. Proposed Design
- **Architecture & Dataflow:** <Diagram or step-by-step dataflow.>
- **Public Interfaces & Schemas:** <Exact signatures, wire formats, CLI flags, error contracts.>
- **Normative Requirements (RFC 2119):**
  - The component MUST ...
  - The component MUST NOT ...
  - Callers SHOULD ...

## 5. Alternatives Considered (Mandatory — Steelman >= 2)
### Alternative A: <Strongest Competing Approach>
- **Best Case For It:** <Honest steelman argument.>
- **Tradeoffs & Why Rejected:** <Concrete constraints or costs.>
- **Revisit Trigger:** <What would make us switch to Alternative A.>

### Alternative B: <Status Quo / Incremental Option>
- **Best Case For It:** ...
- **Tradeoffs & Why Rejected:** ...
- **Revisit Trigger:** ...

## 6. Cross-Cutting Concerns
- **Invariants (`docs/engineering/INVARIANTS.md`):** Which `INV-NNN` are touched or guarded?
- **Security & Trust Boundaries:** Untrusted inputs, serialization safety, secret handling.
- **Performance & Resource Bounds:** Memory ceilings, latency/throughput targets, scale sensitivity.
- **Testing & Verification Plan:** Unit, property-based, contract, and adversarial tests.
- **Migration, Deprecation & Rollback:** Expand-and-Contract plan + single-step rollback path.
- **Technical Debt (`docs/engineering/TECH_DEBT.md`):** Any deliberate/prudent `TD-NNN` incurred or repaid?
```
