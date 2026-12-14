# Milestone Charter & Release Readiness Template

Use in `docs/engineering/ROADMAP_AND_MILESTONES.md`.

## 1. Milestone Charter Template
```markdown
### Milestone M-N / vX.Y.Z — <Title>
- **Status:** `PLANNED` | `IN_PROGRESS` | `BLOCKED` | `DONE` | `DEFERRED`
- **Target Window:** `YYYY-MM-DD` → `YYYY-MM-DD`
- **DRI / Owner:** `<Maintainer>`
- **Objective:** <Single outcome tied to `docs/engineering/CHARTER.md`>
- **Explicit Non-Goals:**
  - <Out-of-scope item 1>
- **Hard Dependencies:** <Upstream milestones, toolchains, or ADRs>
- **Top Risks & Mitigations (from Klein Pre-Mortem):**
  - Risk 1 → Mitigation + Checkpoint
- **Binary Verifiable Exit Criteria (Definition of Done):**
  - [ ] `<Exact command 1>` exits `0`
  - [ ] `<Exact command 2>` passes with `<exact quantitative threshold>`
  - [ ] Zero unresolved `INV-NNN` invariant violations
```

## 2. 7-Point Milestone Release Readiness Gate
Every box MUST be checked before flipping a milestone to `DONE`:
- [ ] All binary DoD exit criteria verified with fresh post-edit runs.
- [ ] All `INV-NNN` invariants in `docs/engineering/INVARIANTS.md` verified green.
- [ ] 5-Point Adversarial Self-Critic pass completed with zero unresolved blockers.
- [ ] `docs/engineering/TECH_DEBT.md` reviewed for triggered repayments or renewals.
- [ ] `CHANGELOG.md` updated and human-curated under Keep a Changelog 2.0.0.
- [ ] Rollback / migration path documented for any breaking or stateful change.
- [ ] Final 5-field `docs/engineering/SESSION_LOG.md` entry recorded.
