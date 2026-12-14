# Session Log, Blameless Postmortem & Lessons Templates

## 1. 5-Field Session Log Entry (`docs/engineering/SESSION_LOG.md`)
```markdown
### YYYY-MM-DD — <Concise Session Title>
1. **Goal:** <Single clear session objective>
2. **Deliverables (files/commits):** <Exact paths, commit SHAs, or PR link>
3. **Decisions Made:** <Key choices + links to `ADR-NNNN`, `DECISION_LOG.md`, `HYP-NNN`, `TD-NNN`>
4. **Verification Commands & Outcomes:**
   - `<cmd 1>` → exit `0` (<observed summary>)
5. **Next Concrete Step / Blockers:** <Single actionable next step or blocker>
```

## 2. Google SRE Blameless Postmortem Template
```markdown
# Postmortem: <Incident / Failure Title> (YYYY-MM-DD)

- **Date / Duration:** YYYY-MM-DD HH:MM–HH:MM UTC
- **Impact & Cost:** <User/system impact, lost compute/hours>
- **DRI:** <Owner>
- **Status:** Draft | Reviewed | Action Items Closed

## Executive Summary
<2–3 factual, blameless sentences.>

## UTC Timeline
- `HH:MM` — Event / observation
- `HH:MM` — Detection & containment
- `HH:MM` — Resolution & verification

## Trigger & Systemic Root Causes
<Diagnose strictly architectural, tooling, test, or process gaps — never blame individuals.>

## What Went Well / What Went Wrong / Where We Got Lucky
- **Went Well:** ...
- **Went Wrong:** ...
- **Got Lucky:** ...

## Tracked Action Items
| ID | Action | Type (Prevent / Detect / Mitigate) | DRI | Target Milestone | Status |
|---|---|---|---|---|---|
| AI-1 | ... | Prevent | ... | ... | Open |

## Lessons Promoted
- Promoted to `docs/engineering/LESSONS_LEARNED.md` as `LL-NNN` and graduated to `<rule / hook / test>`.
```

## 3. Compounding Lesson Entry (`docs/engineering/LESSONS_LEARNED.md`)
```markdown
### LL-NNN — <Lesson Title>
- **Date & Source:** `YYYY-MM-DD` (from `<SESSION_LOG / Postmortem / PR>`)
- **Failure / Pitfall:** <What went wrong and why>
- **Reusable Principle:** <Crisp rule of thumb>
- **Graduated Guardrail Locus:** `<Exact rule, skill, hook, or test path that prevents recurrence>`
```
