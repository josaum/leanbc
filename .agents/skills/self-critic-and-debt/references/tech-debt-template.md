# Fowler Quadrant & 8-Field `TD-NNN` Register Template

## 1. Martin Fowler's Technical Debt Quadrant Policy

| | **Prudent** | **Reckless** |
|---|---|---|
| **Deliberate** | **PERMITTED ONLY WITH `TD-NNN`** — *"We must ship now and will repay when trigger X fires."* | **REJECTED** — *"We don't have time for design or tests."* Do not merge. |
| **Inadvertent** | **LOG & SCHEDULE** — *"Now we know how we should have built it."* Log upon discovery. | **STRUCTURAL FIX** — *"What's layering?"* Remediate via rules, linters, and skills. |

## 2. Mandatory 8-Field `TD-NNN` Entry (`docs/engineering/TECH_DEBT.md`)
```markdown
### TD-NNN — <Concise Debt Title>
1. **ID & Status:** `TD-NNN` · `Active` | `In Progress` | `Repaid` | `Retired`
2. **Date & Commit/Ref:** `YYYY-MM-DD` · `<commit-sha or PR>`
3. **Fowler Quadrant:** `Deliberate / Prudent` | `Inadvertent / Prudent` | `Inadvertent / Reckless`
4. **Context & Rationale:** <Why this shortcut was consciously accepted or how it was discovered>
5. **Affected Files/Modules:** `<path1>`, `<path2>`
6. **Ongoing Cost ("Interest"):** <Concrete friction, maintenance tax, or risk paid until repaid>
7. **Repayment Trigger / Condition:** <Exact objective event that forces repayment>
8. **Owner & Target Milestone:** `<Maintainer>` · `<Milestone / Release>`
```

## 3. Mandatory Code Cross-Reference Convention
- Every code comment marking deferred work MUST link a registered ID:
  - `# TODO(TD-001): remove compatibility shim after v2.0.0`
  - `// FIXME(TD-002): replace O(N^2) scan once input exceeds 10k rows`
- Every skipped test MUST cite a registered `TD-NNN` or issue number with rationale.
- When `TD-NNN` transitions to `Repaid`, delete all corresponding `TODO(TD-NNN)` comments in the same PR.
