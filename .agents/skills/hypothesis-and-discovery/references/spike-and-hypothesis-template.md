# Spike Charter, Hypothesis & Negative Results Templates

Use these templates when updating `docs/research/HYPOTHESES_AND_DISCOVERIES.md`.

## 1. Ideas & Curiosities Inbox Entry
```markdown
- **IDEA-NNN (YYYY-MM-DD):** <Concise idea or anomaly>
  - **Origin:** <Debugging observation / Paper / Benchmark>
  - **Promotion Trigger:** <Condition under which this graduates to HYP-NNN>
```

## 2. Falsifiable Hypothesis & Timeboxed Spike Charter
```markdown
### HYP-NNN — <Short Title>
- **Status:** `Proposed` | `Active` | `Validated` | `Falsified` | `Inconclusive`
- **Date / Commit SHA:** `YYYY-MM-DD` / `<git-sha>`
- **Hypothesis Statement:** We believe that `<specific change or mechanism>` will result in `<measurable outcome>` relative to `<named baseline>`. We will know this is true when `<exact metric, threshold, and test scope>` within `<timebox and resource budget>`.
- **Single Question:** `<One falsifiable question>`
- **Timebox & Stop Condition:** `<e.g., 4 hours max; stop early if smoke check regresses >2%>`
- **Isolation Path:** `<e.g., scripts/spike_hyp_nnn.py or branch spike/hyp-nnn (NEVER imported by production)>`
- **Reproducibility:** Seeds `<e.g., [0, 1, 2, 3, 4]>`, scope `<Synthetic vs Production workload>`, hardware/versions `<spec>`.
- **Observed Outcome:** `<Exact numbers vs baseline + command>`
- **Terminal Disposition:** `<Promote via RFC/ADR | Log Negative Result | Cleanup confirmed>`
```

## 3. Negative Result / Withdrawn Claim Record
```markdown
### NEG-NNN (from HYP-NNN) — <What Failed>
- **Date / Commit SHA:** `YYYY-MM-DD` / `<git-sha>`
- **What Was Tried:** `<Exact mechanism, command, seeds, and dataset/fixture scale>`
- **Observed Failure / Null Result:** `<Metric vs baseline>`
- **Diagnosed Mechanism:** `<Why it failed>`
- **Invalidation Conditions (Revisit ONLY If):** `<Concrete change in assumptions, scale, or upstream dependencies>`
```
