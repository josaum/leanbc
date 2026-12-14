---
name: hypothesis-and-discovery
description: "Manages engineering lab notebook entries, ideas, curiosities, falsifiable HYP-NNN hypotheses, timeboxed throwaway spikes with strict isolation, empirical discoveries, and explicit negative results in docs/research/HYPOTHESES_AND_DISCOVERIES.md. Use when testing unverified technical assumptions or recording empirical findings. Do not use for academic paper critiques or citation audits (use sota-paper-research instead)."
---

# Hypotheses, Timeboxed Spikes & Empirical Discoveries

Keep exploratory R&D fast, falsifiable, and strictly isolated from production commitments, while preserving ideas, curiosities, discoveries, and negative results as durable institutional memory.

## When to Use / When Not to Use

- **Use this skill when**:
  - Exploring a Cynefin *Complex* unknown (e.g., a new algorithm, data structure, kernel optimization, caching strategy, or model variant).
  - Turning a SOTA paper candidate (`/sota-paper-research`) or engineering curiosity into a falsifiable `HYP-NNN` hypothesis and timeboxed spike.
  - Logging empirical discoveries, withdrawn claims, or negative results in `docs/research/HYPOTHESES_AND_DISCOVERIES.md`.
- **Do not use this skill when**:
  - Performing Keshav 3-Pass paper triage or BibTeX audits — use `/sota-paper-research`.
  - Managing committed milestone deliverables, schedules, or incident postmortems — use `/session-and-milestone-ops`.
  - Writing a production architectural RFC for a known *Complicated* problem — use `/swe-problem-structuring`.

## Step-by-Step Protocol

### Step 1 — Separate the Lab Notebook from the Committed Roadmap

- Exploratory ideas, curiosities, `HYP-NNN` hypotheses, spikes, and discoveries belong in `docs/research/HYPOTHESES_AND_DISCOVERIES.md`.
- **Hard Boundary**: Never silently fold unverified experiments into committed milestone deliverables in `docs/engineering/ROADMAP_AND_MILESTONES.md`. An experiment enters a milestone only after earning a `Validated` verdict and passing RFC/ADR review.

### Step 2 — Formulate a Canonical Falsifiable Hypothesis (`HYP-NNN`)

Before running any experiment, assign the next sequential ID (`HYP-001`, `HYP-002`, ...) and write the exact falsifiable statement:

> **Hypothesis (`HYP-NNN`)**: *We believe that* `[specific change or mechanism]` *will result in* `[measurable outcome]` *relative to* `[named baseline]`. *We will know this is true when* `[exact metric, threshold, and test scope]` *within* `[timebox and resource constraints]`.

Track lifecycle state explicitly: `Proposed` → `Active` → `Validated` | `Falsified` | `Inconclusive`.

### Step 3 — Run a Timeboxed Spike with Strict Throwaway Isolation

Load [Spike Charter, Hypothesis & Negative Results Templates](references/spike-and-hypothesis-template.md) and enforce all 5 spike rules:

1. **Single Falsifiable Question**: One spike answers one question (avoid multi-variable kitchen-sink experiments).
2. **Hard Timebox & Stop Condition**: Bound duration and compute budget upfront (typically `2 hours` to `2 days`, with a cheap smoke gate before any expensive run).
3. **Strict Throwaway Isolation**: Place spike scripts in a temporary branch or isolated scratch script (e.g., `scripts/spike_<hyp_id>.*`). Production modules **MUST NEVER** import throwaway spike code.
4. **Reproducibility Pinning**: Record exact git commit SHA, RNG seeds (prefer multi-seed runs), dataset/fixture scale (explicitly tagging **synthetic** vs **production workload**), and toolchain/hardware specs.
5. **Terminal Verdict & Throwaway Cleanup**: When the timebox expires, record `Validated`, `Falsified`, or `Inconclusive` and delete/archive throwaway code. Never merge raw spike code into production — re-implement cleanly with full tests and invariant checks if validated.

### Step 4 — Triage Ideas, Curiosities & Surprising Discoveries

- Log raw sparks in the **Ideas & Curiosities Inbox** without derailing active milestone execution.
- Promote an idea to a formal `HYP-NNN` only when a concrete triage trigger fires (bottleneck measured, paper Pass 3 completed, or milestone capacity available).
- Capture unexpected empirical discoveries immediately with reproducible commands and exact data scope (explicitly noting scale sensitivity).

### Step 5 — Log Negative Results & Withdrawn Claims as First-Class Artifacts

- **Never silently delete failed experiments.** Every `Falsified` hypothesis, null result, or withdrawn prior claim MUST be logged with:
  1. What was tried (commit SHA, seeds, exact command, fixture/data scale).
  2. Observed failure or null metric vs baseline.
  3. Diagnosed mechanism (why it failed).
  4. **Invalidation Conditions**: Exact condition(s) under which the negative result becomes stale and worth revisiting (*"Revisit ONLY if [X] changes"*).

## Reference Material

- Read [Spike Charter, Hypothesis & Negative Results Templates](references/spike-and-hypothesis-template.md) before appending any `HYP-NNN` entry, opening a timeboxed spike, capturing an idea/curiosity, or recording a negative result.

## Verification Checklist

- [ ] Entry is logged in `docs/research/HYPOTHESES_AND_DISCOVERIES.md` (not mixed into committed roadmap scope).
- [ ] `HYP-NNN` uses the exact falsifiable formula (`We believe that... will result in... We will know this is true when... within...`).
- [ ] Spike has a single question, explicit hard timebox, stop condition, and isolated throwaway path with zero production imports.
- [ ] Reproducibility metadata (commit SHA, RNG seeds, synthetic vs production scope, hardware/versions) is captured.
- [ ] Negative results and withdrawn claims include explicit **Invalidation Conditions**.

## Anti-Patterns

- **Productionizing Raw Spike Code**: Merging hacky spike scripts straight into production packages without refactoring, typing, tests, or `INV-NNN` audits.
- **Unbounded Research Rabbit Holes**: Running open-ended tuning for days without a timebox or falsification threshold.
- **File-Drawer Bias**: Deleting failed experiments so future sessions waste time and compute re-testing the same dead end.
- **Toy-Scale Overclaiming**: Marking a hypothesis `Validated` for production based solely on a tiny synthetic fixture without testing scale sensitivity.

## Cross-Skill & Governance Handoffs

- Paper-driven hypotheses → `/sota-paper-research` (Keshav Pass 3 required before spike).
- Independent read-only hypothesis & provenance critique → `.agents/agents/research-synthesizer.md`.
- Validated hypothesis graduating to production → `/swe-problem-structuring` (RFC) + `/adr-and-evolution` (ADR).
- Pre-execution risk & compute safety gate → `/self-critic-and-debt`.
