# Problem Structuring Methods Playbook

Worksheets for Cynefin 5C triage, SCQA framing, MECE issue trees, First Principles decomposition, and causal-topology RCA.

## 1. Cynefin 5C Triage Quick Worksheet
- **Problem Statement:** `<1–2 sentences>`
- **Cause-Effect Check:** Known & repeatable (`Clear`) | Analyzable by experts (`Complicated`) | Only clear in hindsight (`Complex`) | Unstable / actively failing (`Chaotic`) | Mixed / disputed (`Confused`)
- **Chosen Action Mode:** Checklist (`Clear`) | SCQA + MECE + RFC (`Complicated`) | Timeboxed `HYP-NNN` Spike (`Complex`) | Immediate Stabilization → RCA (`Chaotic`) | Decompose & re-triage (`Confused`)

## 2. MECE Issue Tree Worksheet
- **Root Question:** `<Why did X fail? / How can we achieve Y?>`
  - **Branch 1 (Mutually Exclusive):** `<Sub-question 1>`
    - Leaf 1.1: `<Verifiable check>`
    - Leaf 1.2: `<Verifiable check>`
  - **Branch 2 (Mutually Exclusive):** `<Sub-question 2>`
    - Leaf 2.1: `<Verifiable check>`
  - **Exhaustiveness Check:** Confirm no sibling overlap and no unanalyzed "Other" bucket.

## 3. First Principles Worksheet
1. **Inherited Assumption:** What are we doing out of habit or framework convention?
2. **Irreducible Constraints:** What physics, math, protocol, memory, or invariant laws actually bind this system?
3. **Minimal Mechanism:** Starting solely from those constraints, what is the simplest design that works?

## 4. RCA Method Selector & Worksheets

### A. 5 Whys (Linear Single-Chain Causes ONLY)
Stop immediately and switch to Ishikawa/FTA if any "Why" splits into 2+ independent causes.
1. Why did `<symptom>` happen? → `<cause 1>`
2. Why did `<cause 1>` happen? → `<cause 2>`
3. Why did `<cause 2>` happen? → `<cause 3>`
4. Why did `<cause 3>` happen? → `<systemic guardrail gap>`
5. What permanent guardrail prevents recurrence? → `<rule / test / hook / invariant>`

### B. Ishikawa (Fishbone) — Multi-Factor Failures
Enumerate contributing factors across 6 orthogonal categories:
1. **Code & Logic:** Algorithm, boundary handling, error propagation, concurrency.
2. **Data & Schemas:** Nulls, NaNs, encoding, schema drift, scale cliffs.
3. **Compute & Infra:** Memory caps, timeouts, OS/arch differences, env vars.
4. **CI & Tooling:** Build cache, dependency pinning, lockfile/compiler drift.
5. **Tests & Observability:** Missing regression test, silent fallback, weak assertions.
6. **External Dependencies:** Upstream API/library breaking change, rate limit, outage.

### C. Fault Tree Analysis (FTA) — High-Blast-Radius Failures
Model top-down with explicit `AND` (all children required) and `OR` (any child sufficient) gates to find **minimal cut sets** (smallest set of events that causes the top failure):
```text
[TOP EVENT: Production Silent Data Corruption]
 ├── (AND)
 │    ├── [Schema mismatch passes unvalidated]
 │    └── [Integration contract test bypassed or missing]
 └── (OR)
      └── [Non-atomic write truncated on crash]
```
Target guardrails at breaking every single-event cut set first.
