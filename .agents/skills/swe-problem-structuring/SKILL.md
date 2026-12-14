---
name: swe-problem-structuring
description: "Structures ambiguous problems, multi-factor incidents, and architectural proposals using Cynefin 5C triage, SCQA framing, MECE issue trees, First Principles, Google Design Docs/RFCs (RFC 2119, mandatory Non-Goals), and 5 Whys/Fishbone/Fault Tree RCA. Use before designing features or complex incident RCA. Do not use for active bug fixing or git bisect (use swe-problem-solving instead)."
---

# Software Engineering Problem Structuring

Turn ambiguous requirements, architectural proposals, and complex systems failures into bounded, falsifiable, decision-ready structures before writing code or committing expensive compute.

## When to Use / When Not to Use

- **Use this skill when**:
  - A problem statement is vague, underspecified, or spans multiple architectural layers, services, or storage contracts.
  - A design decision needs a Google Design Doc / RFC with explicit Non-Goals, steelmanned alternatives, and invariant impact checks.
  - An incident or regression involves multiple interacting causes requiring structured Root-Cause Analysis (RCA).
- **Do not use this skill when**:
  - The defect is already well-framed and needs MRE construction, `git bisect`, or Delta Debugging — use `/swe-problem-solving`.
  - The problem sits in Cynefin *Complex* and needs a timeboxed empirical experiment — hand off to `/hypothesis-and-discovery`.
  - The design decision is already made and needs an immutable ADR — use `/adr-and-evolution`.

## Step-by-Step Protocol

### Step 1 — Cynefin 5C Domain Triage (Classify Before Acting)

Always classify the problem domain first so you pick the right response pattern and avoid applying waterfall RFCs to exploratory unknowns or ad-hoc coding to complicated systems.

| Cynefin Domain | Cause-Effect Topology | Required Response | Operational Mode |
| :--- | :--- | :--- | :--- |
| **Clear** | Known, repeatable, linear | Sense → Categorize → Respond | Apply checklist/standard rule (`.agents/rules/`), lint, or verified CLI recipe directly. |
| **Complicated** | Knowable via expert analysis | Sense → Analyze → Respond | Frame SCQA + MECE tree + author Google Design Doc/RFC before implementing. |
| **Complex** | Emergent; knowable only in retrospect | Probe → Sense → Respond | Run safe-to-fail timeboxed spike (`HYP-NNN` via `/hypothesis-and-discovery`); do NOT write a 15-page waterfall RFC. |
| **Chaotic** | No stable pattern; active bleeding | Act → Sense → Respond | Stabilize/contain immediately (abort runaway job, rollback broken release, enable circuit breaker), then transition to RCA. |
| **Confused / Aporetic** | Domain unclear; stakeholders disagree | Decompose → Re-classify | Split into sub-problems and assign each sub-problem to Clear, Complicated, Complex, or Chaotic. |

### Step 2 — Frame with SCQA

Write a crisp 4-part problem frame before listing solutions:

1. **Situation**: Uncontested baseline facts grounded in repository files, metrics, or invariants (`docs/engineering/INVARIANTS.md`).
2. **Complication**: The exact tension, constraint violation, performance cliff, or architectural gap forcing action now.
3. **Question**: One sharp, falsifiable engineering question that bounds the scope.
4. **Answer**: The proposed architectural direction, triage plan, or decision criterion.

### Step 3 — Decompose via MECE Issue Trees & First Principles

- **MECE Issue Trees**:
  - **Mutually Exclusive**: Sibling branches MUST NOT overlap (no double-counted root causes or duplicated responsibilities).
  - **Collectively Exhaustive**: Branches MUST cover 100% of the problem space without hiding ambiguity in a vague "Other" bucket.
  - Use **Diagnostic Trees** ("Why did X happen?") for RCA and **Solution Trees** ("How can we achieve Y?") for design.
- **First Principles Decomposition**:
  - Strip inherited assumptions and framework habits down to irreducible physical, mathematical, and system constraints (memory layout, latency/throughput bounds, consistency guarantees, ABI/schema contracts, security boundaries).
  - Reconstruct the simplest mechanism that satisfies those constraints without cargo-culting.

### Step 4 — Author a Google Design Doc / RFC (Complicated / Architectural Changes)

For any non-trivial architectural change, cross-layer interface, or major refactor, load [RFC / Google Design Doc Template](references/rfc-template.md) and draft an RFC with these mandatory sections:

1. **Context & Scope (SCQA)** and **Goals**.
2. **Explicit Non-Goals** (mandatory — prevents scope creep and aligns with `docs/engineering/CHARTER.md`).
3. **Proposed Design** (exact interfaces, dataflow, schemas, and error handling).
4. **Alternatives Considered** (mandatory — steelman at least 2 realistic alternatives with honest tradeoffs and revisit triggers).
5. **Cross-Cutting Concerns**: `INV-NNN` invariant impact (`docs/engineering/INVARIANTS.md`), performance/memory budget, security & trust boundaries, observability, testing plan, and rollback/migration path.
6. **Normative Requirement Language (IETF RFC 2119)**: Use capitalized `MUST`, `MUST NOT`, `SHOULD`, `SHOULD NOT`, and `MAY` consistently for every hard requirement and constraint.

### Step 5 — Select the Right Root-Cause Analysis (RCA) Method

Match the RCA tool strictly to the failure's causal topology (load [Problem Structuring Methods Playbook](references/methods-playbook.md) for worksheets and worked examples):

- **5 Whys**: Use **ONLY** for a single linear causal chain. Stop immediately and switch if two or more independent factors jointly caused the failure.
- **Ishikawa (Fishbone) Diagram**: Use for multi-factor failures to enumerate contributing causes across 6 categories (*Code/Logic*, *Data/Schema*, *Compute/Infra*, *CI/Tooling*, *Tests/Observability*, *External Dependencies*).
- **Fault Tree Analysis (FTA)**: Use for high-blast-radius or safety-critical failures to model top-down deductive combinations with explicit `AND` / `OR` gates and derive minimal cut sets.

## Reference Material

- Read [RFC / Google Design Doc Template](references/rfc-template.md) when authoring any architectural proposal, cross-layer interface design, or formal design review doc.
- Read [Problem Structuring Methods Playbook](references/methods-playbook.md) when running Cynefin 5C triage, SCQA framing, MECE issue trees, First Principles decomposition, or 5 Whys / Fishbone / Fault Tree RCA.

## Verification Checklist

- [ ] Cynefin 5C domain is explicitly classified before choosing RFC vs spike vs checklist vs stabilization.
- [ ] SCQA states agreed facts, exact complication, single sharp question, and proposed answer.
- [ ] MECE issue tree has zero branch overlap and no unanalyzed "Other" bucket.
- [ ] RFC includes mandatory **Explicit Non-Goals**, steelmanned **Alternatives Considered**, and RFC 2119 normative keywords (`MUST` / `MUST NOT` / `SHOULD` / `MAY`).
- [ ] All affected `INV-NNN` invariants (`docs/engineering/INVARIANTS.md`) and potential `TD-NNN` debts (`docs/engineering/TECH_DEBT.md`) are explicitly checked.
- [ ] RCA method matches causal topology (5 Whys restricted to linear chains; Fishbone/FTA used for multi-factor incidents).

## Anti-Patterns

- **Solution-First Framing**: Jumping straight to "implement X" without SCQA or classifying the Cynefin domain.
- **Waterfall RFC in a Complex Domain**: Writing a 15-page speculative design doc when empirical behavior is unknown — run a timeboxed spike via `/hypothesis-and-discovery` instead.
- **Strawman Alternatives**: Listing fake or obviously broken alternatives instead of steelmanning the strongest competing option.
- **Missing Non-Goals**: Leaving scope boundaries implicit so adjacent features silently hijack implementation.
- **Single-Root-Cause Fallacy**: Forcing 5 Whys onto a multi-factor systems failure.

## Cross-Skill & Governance Handoffs

- Cynefin *Complex* empirical probe → `/hypothesis-and-discovery` (`docs/research/HYPOTHESES_AND_DISCOVERIES.md`).
- Pre-approval failure simulation → `/self-critic-and-debt` (Gary Klein 7-step Pre-Mortem) or read-only `.agents/agents/self-critic.md`.
- Implementation & defect isolation → `/swe-problem-solving`.
- Recording the accepted architectural decision → `/adr-and-evolution` (`docs/adr/`).
- Turning multi-factor RCA into a blameless postmortem → `/session-and-milestone-ops`.
