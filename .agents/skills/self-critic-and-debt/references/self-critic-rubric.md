# Adversarial Self-Critic, Pre-Mortem & Bias Rubric

## 1. 5-Point Pre-Completion Self-Critic Rubric
Score each item with concrete file/symbol citations before claiming completion or merging:

| # | Check | Pass Criteria |
|---|---|---|
| 1 | **Pre-Mortem** | Named top 3 concrete ways this change fails in production/6 months later + mitigations/rollback. |
| 2 | **Steelman Alternative** | Stated strongest honest case for top rejected option without strawmanning. |
| 3 | **Edge & Failure Modes** | Verified empty/null/NaN/unicode, 0/1/100× scale, malformed external inputs, error propagation, resource caps, concurrency. |
| 4 | **Invariant & Debt Check** | Confirmed zero `INV-NNN` regressions (`docs/engineering/INVARIANTS.md`) and zero untracked `TODO`/`FIXME`/`HACK` or `TD-NNN`. |
| 5 | **Cognitive Bias Audit** | Checked Confirmation Bias (added adversarial tests), Sunk Cost, Anchoring, and Over-Engineering; all verification ran *after* final edit. |

## 2. Gary Klein 7-Step Pre-Mortem Worksheet
1. **Plan Brief:** `<Objective, architecture, dependencies, target date>`
2. **Assumed Failure:** *"It is 6 months from now and this plan failed completely."*
3. **Independent Failure Causes:** List raw failure modes without defending the plan.
4. **Deduplicated Risk Table:**

| Risk | Likelihood (1–5) | Blast Radius (1–5) | Score (L×B) | Concrete Guardrail (Test / Hook / Invariant) | DRI |
|---|---|---|---|---|---|
| ... | ... | ... | ... | ... | ... |

5. **Midpoint Checkpoint:** `<Date / commit to inspect early failure signals>`

## 3. Cognitive Bias Red-Flag Checklist
- **Confirmation Bias:** Did I only test the happy path? Add at least one adversarial/negative test designed to break my own code.
- **Sunk Cost Fallacy:** Am I defending a complex design merely because I already spent hours writing it?
- **Anchoring:** Did I lock onto the first implementation idea without comparing a simpler First-Principles alternative?
- **Over-Engineering:** Does every abstraction have an active caller today (YAGNI)?
