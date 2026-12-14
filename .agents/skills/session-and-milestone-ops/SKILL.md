---
name: session-and-milestone-ops
description: "Operates project timelines, Milestone Charters with binary verifiable DoD and Release Readiness Gates, 5-field session-by-session deliverables logs, Google SRE blameless postmortems, and compounding Lessons Learned promotion into rules, hooks, tests, or /learn proposals. Use when planning milestones, closing work sessions, or running postmortems. Do not use for writing MADR ADRs or cutting SemVer releases (use adr-and-evolution instead)."
---

# Session, Timeline, Milestone & Postmortem Operations

Maintain low-churn temporal continuity, objective binary milestone completion gates, blameless systemic learning, and institutional memory across human and AI sessions.

## When to Use / When Not to Use

- **Use this skill when**:
  - Chartering a new major milestone or updating timeline/status transitions in `docs/engineering/ROADMAP_AND_MILESTONES.md`.
  - Closing a substantial coding or research session by appending a 5-field entry to `docs/engineering/SESSION_LOG.md`.
  - Running a Google SRE Blameless Postmortem after an outage, bug escape, failed run, or missed milestone.
  - Promoting recurring lessons into `docs/engineering/LESSONS_LEARNED.md` and graduating them into rules, hooks, skills, or tests.
- **Do not use this skill when**:
  - Recording immutable MADR 4.0.0 ADRs, curating `CHANGELOG.md`, or cutting SemVer tags — use `/adr-and-evolution`.
  - Registering or triaging technical debt `TD-NNN` or running standalone adversarial self-critiques — use `/self-critic-and-debt`.

## Step-by-Step Protocol

### Workflow 1 — Timeline, Schedule & Milestone Charters (`docs/engineering/ROADMAP_AND_MILESTONES.md`)

1. **Low-Churn State-Transition Updates**: Update timeline/schedule ONLY when a real state transition occurs (`PLANNED` → `IN_PROGRESS` → `BLOCKED` → `DONE` / `DEFERRED`), or when scope/target dates change materially. Never turn the roadmap into noisy daily diary prose.
2. **Mandatory Milestone Charter**: Before starting any major milestone, load [Milestone Charter & Release Readiness Template](references/milestone-charter-template.md) and define:
   - **Objective** (single clear outcome tied to `docs/engineering/CHARTER.md`).
   - **Explicit Non-Goals** (prevents scope creep).
   - **Dependencies** (hard upstream milestones, toolchains, or artifacts).
   - **Risks & Mitigations** (seeded by a Gary Klein Pre-Mortem via `/self-critic-and-debt`).
   - **Binary Verifiable Exit Criteria (Definition of Done)**: Every criterion MUST map to an exact command or verifiable check — **ban subjective words** like "polished", "clean", "mostly done", or "fast enough".
3. **Release Readiness Gate**: Before transitioning any milestone to `DONE`, verify all 7 readiness checks in [Milestone Charter & Release Readiness Template](references/milestone-charter-template.md) (binary exit criteria passed with fresh post-edit evidence, `docs/engineering/INVARIANTS.md` green, 5-point Adversarial Self-Critic pass with zero unresolved blockers, `docs/engineering/TECH_DEBT.md` reviewed for triggered repayments, `CHANGELOG.md` curated, rollback/migration path documented, and final 5-field `docs/engineering/SESSION_LOG.md` entry closed).

### Workflow 2 — 5-Field Session-by-Session Deliverables Log (`docs/engineering/SESSION_LOG.md`)

At the end of every substantial engineering or research session, load [Session Log, Blameless Postmortem & Lessons Templates](references/session-and-postmortem-templates.md) and append one compact entry with **exact 5 fixed fields**:

1. **Goal**: Single concise objective for the session.
2. **Deliverables (files/commits)**: Exact files created/modified and commit SHAs (or branch/PR ref).
3. **Decisions Made**: Key choices made, linking any new `ADR-NNNN`, `DECISION_LOG.md` Y-statement, `HYP-NNN`, or `TD-NNN`.
4. **Verification Commands & Outcomes**: Exact fresh post-edit commands run and observed exit codes/counts (never pre-edit or remembered outputs).
5. **Next Concrete Step / Blockers**: The single crisp next action so the next human or agent session resumes with zero context-reconstruction waste.

### Workflow 3 — Google SRE Blameless Postmortems

Required after any significant bug escape, CI/release breakage, failed compute/production run, or missed milestone.

- **Blameless Principle**: Assume people and tools acted reasonably with the information available at the time. Diagnose strictly **systemic, architectural, process, and tooling root causes** — never blame individuals or prescribe "be more careful next time".
- Include all mandatory sections from [Session Log, Blameless Postmortem & Lessons Templates](references/session-and-postmortem-templates.md): Executive Summary, Impact & Compute/Time Cost, UTC Timeline, Trigger & Systemic Root Causes, What Went Well / What Went Wrong / Where We Got Lucky, Tracked Action Items (each with DRI + Target Milestone/SLO), and Lessons Promoted.

### Workflow 4 — Compounding Lessons Learned & `/learn` Promotion (`docs/engineering/LESSONS_LEARNED.md`)

1. Distill recurring pitfalls from `SESSION_LOG.md`, postmortems, and debugging sessions into concise, indexed `LL-NNN` entries in `docs/engineering/LESSONS_LEARNED.md`.
2. **Graduation Mandate**: A lesson is NOT closed merely by writing prose. Convert it into an executable guardrail so the failure mode cannot recur:
   - Tier 1 Rule (`.agents/rules/*.md`) for coding/process invariants, OR
   - Tier 2 Skill update (`.agents/skills/<name>/SKILL.md`), OR
   - Tier 3 Deterministic Hook / Validator / Automated Test (`.agents/hooks.json`, `tests/`), OR
   - Recommend an Antigravity `/learn` proposal to the user when a cross-session behavioral correction should persist.

## Reference Material

- Read [Milestone Charter & Release Readiness Template](references/milestone-charter-template.md) when drafting a Milestone Charter or running a Milestone Release Readiness Gate.
- Read [Session Log, Blameless Postmortem & Lessons Templates](references/session-and-postmortem-templates.md) when appending to `docs/engineering/SESSION_LOG.md`, writing a Blameless Postmortem, or promoting an `LL-NNN` lesson in `docs/engineering/LESSONS_LEARNED.md`.

## Verification Checklist

- [ ] Milestone Charter defines Objective, Explicit Non-Goals, Dependencies, Risks, and 100% binary command-verifiable DoD criteria.
- [ ] Session Log entry contains all 5 fixed fields with fresh post-edit verification command outputs.
- [ ] Blameless Postmortem contains zero blame language and assigns a DRI + target milestone to every action item.
- [ ] Every `LL-NNN` lesson cites the concrete graduated guardrail locus (rule, skill, hook, test, or `/learn`).

## Anti-Patterns

- **Narrative Diary Churn**: Writing multi-page daily chat summaries instead of crisp 5-field session logs.
- **Subjective Exit Criteria**: Declaring a milestone "95% complete" or "cleaned up" without binary passing commands.
- **Blame-Oriented Postmortems**: Concluding "developer forgot to run check" instead of building a mandatory automated pre-flight gate.
- **Write-Only Lessons**: Recording lessons that never graduate into rules, tests, or hooks and repeat two weeks later.

## Cross-Skill & Governance Handoffs

- Milestone Pre-Mortem & Tech Debt review → `/self-critic-and-debt` (`docs/engineering/TECH_DEBT.md`).
- Release cut, `CHANGELOG.md`, and MADR ADRs → `/adr-and-evolution`.
- Multi-factor failure RCA (Fishbone / Fault Tree) → `/swe-problem-structuring`.
- Empirical lab notebook & spikes → `/hypothesis-and-discovery`.
