---
name: swe-problem-solving
description: "Solves well-framed software defects, numerical regressions, and implementation bottlenecks using Polya 4-Step reasoning, Scientific Debugging with MREs, git bisect, Delta Debugging, Inversion, Steelmanning, and Walking Skeleton tracer bullets. Use when isolating bugs, interface mismatches, or building vertical slices. Do not use for upfront ambiguous problem framing or RFC authoring (use swe-problem-structuring instead)."
---

# Software Engineering Problem Solving & Scientific Debugging

Isolate root causes deterministically and deliver minimal, invariant-preserving fixes or end-to-end vertical slices without shotgun edits or symptom patching.

## When to Use / When Not to Use

- **Use this skill when**:
  - A concrete bug, failing test, numerical/serialization mismatch, FFI/API error, or performance bottleneck needs root-cause isolation and a permanent regression test.
  - A well-framed subsystem needs a thin, production-quality vertical slice (**Walking Skeleton / Tracer Bullet**) before scaling out.
- **Do not use this skill when**:
  - The problem itself is ambiguous or needs Cynefin triage / an RFC — use `/swe-problem-structuring`.
  - You are running an open-ended research experiment or throwaway prototype — use `/hypothesis-and-discovery`.
  - You only need to format commits or run the standard verification matrix — use `/test-and-git-hygiene`.

## Workflow A — Pólya's 4-Step Problem-Solving Loop

Execute all four steps explicitly on every non-trivial implementation or fix:

1. **Understand the Problem**:
   - State exact inputs, outputs, preconditions, edge cases (empty/null/NaN/unicode/boundary sizes/concurrency), and governing invariants from `docs/engineering/INVARIANTS.md`.
   - Confirm exact environment conditions (runtime versions, feature flags, native vs fallback paths, OS/arch).
2. **Devise a Plan**:
   - **Inversion**: Ask *"What guarantees this fix fails, corrupts state, breaks an invariant, or leaks resources?"* Design guards directly against those failure modes.
   - **Steelmanning**: State the strongest case for the top competing solution before committing to your chosen approach.
   - Break execution into small, verifiable increments (or a **Walking Skeleton** slice for new capabilities).
3. **Carry Out the Plan**:
   - Change **one logical variable at a time**; verify each step with a targeted test command.
   - Never leave speculative debug code or unverified trial edits behind.
4. **Look Back**:
   - Confirm the root cause (not merely a symptom) is eliminated.
   - Add a minimal permanent regression test reproducing the exact MRE.
   - Check whether the fix generalizes, closes or exposes any `TD-NNN` debt (`docs/engineering/TECH_DEBT.md`), or merits a lesson in `docs/engineering/LESSONS_LEARNED.md`.

## Workflow B — Scientific Debugging & Binary Search Isolation

Never practice shotgun debugging. Follow this strict 5-step empirical loop (load [Scientific Debugging & Bisect Playbook](references/debugging-playbook.md) for worksheets and commands):

1. **Construct a Minimal Reproducible Example (MRE)**:
   - Pin RNG seeds, input fixtures/schemas, runtime versions, and exact failing command.
   - Verify the MRE fails reliably before touching production code.
2. **Formulate a Falsifiable Hypothesis**:
   - State *before* inspecting or editing: *"If root cause is X, then probe/test Y will observe signal Z; otherwise X is falsified."*
3. **Bisect the Search Space (Logarithmic Narrowing)**:
   - **Across commits**: Run `git bisect` with an automated test command, exiting `125` on unbuildable commits.
   - **Across pipeline stages**: Binary-search intermediate outputs (input → parser → core logic → serialization → downstream consumer) to pinpoint the exact boundary where truth diverges.
   - **Across inputs (Delta Debugging `ddmin`)**: Iteratively halve failing rows, graph edges, payloads, or config entries until you hold the smallest failing input.
4. **Isolate One Variable at a Time**:
   - Test a single controlled change per run and record observed output in the hypothesis log.
   - Always check scale sensitivity when diagnosing numerical, algorithmic, or performance bugs — toy 10-item fixtures routinely hide behavior that breaks at 10k+ scale.
5. **Apply Minimal Fix & Lock Regression Test**:
   - Fix the verified root cause cleanly, re-run the MRE (now green), promote the MRE into a permanent test, and run the touched-layer verification suite.

## Workflow C — Walking Skeleton / Tracer Bullet Vertical Slices

When building a new cross-layer capability (e.g., core kernel + API wrapper + storage/serialization contract):

- Build the **thinnest production-quality end-to-end slice first**: real types, real boundary error handling, real integration contract, and one passing automated test.
- Keep it green at every commit while widening breadth (edge cases, parallelism, optimization).
- **Tracer Bullet vs. Throwaway Spike**: A Tracer Bullet uses production code standards and is kept and evolved; a Throwaway Spike lives isolated under `/hypothesis-and-discovery` and is deleted once the question is answered.

## Reference Material

- Read [Scientific Debugging & Bisect Playbook](references/debugging-playbook.md) when isolating a bug, running `git bisect`, performing Delta Debugging (`ddmin`), or applying Inversion/Steelmanning and Walking Skeleton checklists.

## Verification Checklist

- [ ] Deterministic MRE reproduced the failure before applying any fix.
- [ ] Every diagnostic probe tested a stated falsifiable hypothesis (one variable changed at a time).
- [ ] Root cause is verified with direct evidence (no guesswork or symptom masking).
- [ ] Permanent minimal regression test added and observed failing before fix / passing after fix.
- [ ] Any `git bisect` session cleaned up with `git bisect reset` and zero temporary debug artifacts left behind.

## Anti-Patterns

- **Shotgun Debugging**: Making 4 simultaneous speculative edits until tests pass without knowing which change fixed the bug.
- **Symptom Patching**: Catching broad exceptions, relaxing assertions, or silently clamping bad values without finding why they occurred.
- **Toy-Fixture Blindness**: Trusting a tiny 10-row unit test without testing scale, empty, or boundary behavior.
- **Horizontal-Layer Silos**: Writing 1,000 lines in one layer before wiring a Walking Skeleton end-to-end check.

## Cross-Skill & Governance Handoffs

- Ambiguous root scope or multi-factor incident → `/swe-problem-structuring`.
- Unknown algorithmic behavior requiring throwaway exploration → `/hypothesis-and-discovery`.
- Full test matrix, PBT/mutation checks, and atomic commit packaging → `/test-and-git-hygiene`.
- Pre-completion adversarial audit & `TD-NNN` registration → `/self-critic-and-debt`.
