---
name: self-critic-and-debt
description: "Executes Evidence-before-completion gates, the 5-point Adversarial Self-Critic pass, Gary Klein 7-step Pre-Mortems, cognitive bias audits, and Martin Fowler Tech Debt Quadrant logging with 8-field TD-NNN entries in docs/engineering/TECH_DEBT.md and TODO(TD-NNN) code links. Use before claiming completion or accepting/retiring intentional technical debt. Do not use for running test matrices or formatting commits (use test-and-git-hygiene instead)."
---

# Adversarial Self-Critic, Pre-Mortems & Explicit Technical Debt

Catch hidden failure modes, invariant regressions, and cognitive biases *before* declaring work complete or locking major plans, and keep every consciously chosen shortcut transparent, time-stamped, and repayable.

## When to Use / When Not to Use

- **Use this skill when**:
  - Performing a mandatory pre-completion or pre-PR adversarial self-review.
  - Running a Gary Klein 7-step Pre-Mortem before locking a Milestone Charter or architectural RFC.
  - Consciously accepting, auditing, or retiring technical debt in `docs/engineering/TECH_DEBT.md` (`TD-NNN`) and linking `TODO(TD-NNN)` comments.
- **Do not use this skill when**:
  - Designing tests, executing CI verification matrices, or formatting Conventional Commits — use `/test-and-git-hygiene`.
  - Conducting an after-the-fact incident postmortem — use `/session-and-milestone-ops`.
  - Structuring an initial RFC or RCA — use `/swe-problem-structuring`.

## Step-by-Step Protocol

### Rule 1 — Evidence Before Completion (Hard Non-Negotiable Gate)

**NEVER** claim a bug fix, refactor, release, or milestone is complete without executing **fresh, post-final-edit** verification commands and citing the exact observed exit codes and output summaries. Pre-edit runs, cached expectations, or "should pass" statements are invalid evidence.

### Workflow 1 — 5-Point Adversarial Self-Critic Pass (Pre-PR / Pre-Completion)

Load [Adversarial Self-Critic, Pre-Mortem & Bias Rubric](references/self-critic-rubric.md) and score all 5 checks honestly:

1. **Pre-Mortem (Prospective Hindsight)**: Assume this change failed in production or 6 months later — name the top 3 concrete failure mechanisms with exact file/symbol locations.
2. **Steelmanning**: Articulate the strongest honest case for the best rejected alternative; confirm you did not strawman it.
3. **Edge Cases & Failure Modes**: Probe empty/null/NaN inputs, extreme sizes (0, 1, 10×, 100×), malformed external inputs, boundary/FFI errors, resource/memory bounds, concurrency/races, partial failures, and rollback safety.
4. **Invariant & Debt Audit**: Confirm zero regressions against `docs/engineering/INVARIANTS.md` (`INV-NNN`) and zero untracked technical debt or bare `TODO`/`FIXME`/`HACK` comments.
5. **Cognitive Bias Audit**: Explicitly check for **Confirmation Bias**, **Sunk Cost Fallacy**, **Anchoring**, and **Premature Optimization / Over-Engineering**.

For high-stakes diffs, cross-layer boundary changes, or milestone sign-offs, delegate an independent pass to the read-only `.agents/agents/self-critic.md` subagent to eliminate self-confirmation bias.

### Workflow 2 — Gary Klein 7-Step Pre-Mortem (Before Locking Milestones or RFCs)

Execute all 7 steps using the worksheet in [Adversarial Self-Critic, Pre-Mortem & Bias Rubric](references/self-critic-rubric.md):

1. **Brief on the Plan**: Summarize objective, architecture, dependencies, and timeline concisely.
2. **Declare Failure as Established Fact**: State *"It is 6 months from now (or post-release) and this milestone/design has failed spectacularly."*
3. **Independent Failure Generation**: List concrete causes independently without filtering or defending the plan.
4. **Collect & Deduplicate**: Gather all failure modes across code, data/schemas, infrastructure, security, and operations.
5. **Cluster & Rank**: Order by **Likelihood × Blast Radius**.
6. **Convert Top Risks into Concrete Guardrails**: Translate top causes into automated tests, `INV-NNN` invariants, pre-flight gates, or milestone risk mitigations with an assigned DRI.
7. **Schedule Midpoint Revisit**: Record a concrete checkpoint date/commit to re-evaluate whether hidden failure signals are emerging.

### Workflow 3 — Explicit Chosen Technical Debt (`docs/engineering/TECH_DEBT.md`)

Load [Fowler Quadrant & 8-Field TD-NNN Register Template](references/tech-debt-template.md) whenever accepting, discovering, or retiring debt:

1. **Classify via Martin Fowler's Technical Debt Quadrant**:
   - **Deliberate / Prudent**: Permitted **ONLY** when explicitly logged as `TD-NNN` with a clear Repayment Trigger and owner.
   - **Deliberate / Reckless**: **REJECTED** — do not merge ("we don't have time for design/tests").
   - **Inadvertent / Prudent**: Log immediately upon discovery and schedule repayment at next touch or milestone boundary.
   - **Inadvertent / Reckless**: Remediate structurally via rules, linters, skills, and automated checks.
2. **Log All 8 Mandatory Fields in `docs/engineering/TECH_DEBT.md`**:
   `1. ID & Status`, `2. Date & Commit/Ref`, `3. Fowler Quadrant`, `4. Context & Rationale`, `5. Affected Files/Modules`, `6. Ongoing Cost ("Interest")`, `7. Repayment Trigger / Condition`, `8. Owner & Target Milestone`.
3. **Mandatory Code Cross-Reference (`TODO(TD-NNN)`)**:
   - Every `TODO`, `FIXME`, `HACK`, `WORKAROUND`, or skipped test MUST cite an ID: `TODO(TD-NNN): <concise reason>`. Bare untracked TODOs are forbidden.
   - Every short-lived feature flag or compatibility shim MUST carry a `TD-NNN` removal trigger.
4. **Milestone-Boundary Debt Review**: At every milestone boundary, inspect `docs/engineering/TECH_DEBT.md` to repay triggered items, renew with updated triggers if consciously deferred, or mark `Repaid` and remove resolved `TODO(TD-NNN)` comments.

## Reference Material

- Read [Adversarial Self-Critic, Pre-Mortem & Bias Rubric](references/self-critic-rubric.md) when executing the 5-point Self-Critic pass, Gary Klein 7-step Pre-Mortem, cognitive bias check, or domain red-team probes.
- Read [Fowler Quadrant & 8-Field TD-NNN Register Template](references/tech-debt-template.md) when classifying debt, adding an 8-field `TD-NNN` entry to `docs/engineering/TECH_DEBT.md`, or formatting `TODO(TD-NNN)` annotations.

## Verification Checklist

- [ ] Fresh post-edit command outputs and exit codes are cited for every completion claim.
- [ ] All 5 Self-Critic points are explicitly evaluated (and `.agents/agents/self-critic.md` invoked for high-stakes changes).
- [ ] Gary Klein 7-step Pre-Mortem completed for any major milestone or RFC.
- [ ] Every consciously accepted shortcut is Fowler `Deliberate / Prudent` (zero `Deliberate / Reckless`) and has an 8-field `TD-NNN` entry + `TODO(TD-NNN)` code link.
- [ ] Zero bare `TODO`/`FIXME`/`HACK` or unreferenced skipped tests introduced.

## Anti-Patterns

- **Optimistic Risk Questioning**: Asking *"Could anything go wrong?"* instead of assuming failure already happened (Klein prospective hindsight).
- **Stale Verification Claims**: Citing test runs performed before the final edit.
- **Reckless Debt Rationalization**: Labeling missing tests or skipped invariant checks as "acceptable tech debt".
- **Orphan Debt Comments**: Leaving bare `# TODO: clean up later` or keeping `TODO(TD-NNN)` comments after `TD-NNN` is marked `Repaid`.

## Cross-Skill & Governance Handoffs

- Independent read-only adversarial audit → `.agents/agents/self-critic.md` subagent.
- Feeding Pre-Mortem risks into Milestone Charters → `/session-and-milestone-ops`.
- Escalating invariant changes to MADR 4.0.0 ADRs → `/adr-and-evolution`.
- Executing verification matrices & regression tests → `/test-and-git-hygiene`.
