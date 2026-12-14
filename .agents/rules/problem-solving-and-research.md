---
trigger: model_decision
description: "Apply when structuring ambiguous problems, designing RFCs, debugging non-trivial bugs, running hypotheses/spikes, or evaluating SOTA papers."
---

# Problem Structuring, Debugging & Research

- **Cynefin Triage:** `Clear` → checklist; `Complicated` → SCQA + MECE + RFC with Non-Goals & steelmanned alternatives; `Complex` → timeboxed throwaway `HYP-NNN` spike; `Chaotic` → stabilize first, then RCA.
- **Scientific Debugging:** Build a deterministic MRE, state a falsifiable hypothesis, bisect (`git bisect`, pipeline halving, Delta Debugging), change one variable at a time, and lock a permanent regression test.
- **Research Rigor:** Log ideas, `HYP-NNN` hypotheses, and negative results in `docs/research/HYPOTHESES_AND_DISCOVERIES.md`. Tag paper claims `[VERBATIM]` vs `[SUMMARY-ONLY]` in `docs/research/SOTA_LITERATURE.md`.
