---
name: sota-paper-research
description: "Conducts state-of-the-art literature reviews using the Keshav 3-Pass protocol, Five Cs evaluation, verbatim-reading provenance, BibTeX/DOI ledger hygiene, and Paper-to-Benchmark Spike bridging in docs/research/SOTA_LITERATURE.md. Use when evaluating academic papers, preprints, or technical whitepapers. Do not use for internal engineering spikes or throwaway experiments (use hypothesis-and-discovery instead)."
---

# State-of-the-Art (SOTA) Paper Research

Evaluate academic papers, preprints, and technical whitepapers with reproducible scientific rigor before any published claim influences production architecture or code.

## When to Use / When Not to Use

- **Use this skill when**:
  - Triaging, critiquing, or comparing an academic paper, arXiv preprint, or official reference repository for potential adoption.
  - Updating `docs/research/SOTA_LITERATURE.md` or auditing citations in bibliography (`.bib`) files.
  - Designing a Paper-to-Benchmark Spike bridge to test a published method against deterministic project baselines.
- **Do not use this skill when**:
  - Running internal engineering experiments, hypotheses, or throwaway spikes — use `/hypothesis-and-discovery`.
  - Authoring an architectural RFC or MADR ADR after a method is validated — use `/swe-problem-structuring` or `/adr-and-evolution`.

## Step-by-Step Protocol

### Step 1 — Execute Keshav's 3-Pass Protocol & Five Cs

Never read every paper linearly from page 1 to the appendix. Gate effort by pass depth:

1. **Pass 1 (5–10 min — Triage & Five Cs)**:
   - Read title, abstract, introduction, section/subsection headings, conclusions, and scan references.
   - Answer all **Five Cs**:
     - **Category**: What type of paper (theory, system, benchmark, survey, empirical study)?
     - **Context**: Which prior papers/baselines does it build on or challenge?
     - **Correctness**: Do the stated assumptions, derivations, and experimental setups look sound?
     - **Contributions**: What are the concrete claimed deltas over prior art?
     - **Clarity**: Is the paper clearly written and reproducible from the text?
   - **Decision Gate**: Stop and record `Deliberately Reject` or `Watch` in `docs/research/SOTA_LITERATURE.md`, OR advance to Pass 2.
2. **Pass 2 (~1 hr — Comprehension)**:
   - Read body carefully; examine every figure, table, axis, error bar, and ablation; mark unread key citations; skip detailed proofs.
   - Summarize the core mechanism and check whether benchmark wins rely on compute scale, data leakage, or weak baselines.
   - **Decision Gate**: Stop, OR advance to Pass 3 (**mandatory** before any adoption candidate moves to a spike or code).
3. **Pass 3 (4–5 hrs — Virtual Re-Implementation & Paper-vs-Code Audit)**:
   - Mentally re-implement the algorithm from stated assumptions; expose hidden assumptions, unstated hyperparameters, numerical stability traps, and hardware/memory requirements.
   - **Check official reference code verbatim** whenever available — published equations and official reference implementations frequently diverge in subtle normalization, indexing, or hyperparameter details.

### Step 2 — Enforce Verbatim-Reading Provenance (Zero Fabricated Claims)

Tag every technical claim, equation, or metric with exact provenance:

- `[VERBATIM: <source> §/Eq./file:line]` — primary paper text, PDF/HTML section, or official code read directly.
- `[SUMMARY-ONLY: <source>]` — seen only through an abstract, secondary summary, or blog post (**MUST NOT** be treated as verified equation truth or used to justify adoption).
- `[UNVERIFIED]` — corrupted rendering or missing appendix/code.

Never invent DOIs, arXiv IDs, equation numbers, or benchmark metrics.

### Step 3 — Complete Paper Critique Card & BibTeX/DOI Ledger

1. Load [Paper Critique Card & BibTeX Reference](references/paper-critique-template.md) and fill out the structured critique card.
2. Record synthesis in `docs/research/SOTA_LITERATURE.md` (preserving dated historical research snapshots rather than silently rewriting history).
3. Explicitly record **Deliberately Rejected** papers with repo-grounded rationale and revisit conditions.
4. Audit BibTeX hygiene across bibliography files:
   - Enforce consistent `<firstauthor><year><keyword>` citekeys with zero cross-file alias drift.
   - Include canonical `doi` or `eprint` + `archivePrefix = {arXiv}` on every new or edited entry.

### Step 4 — Bridge to a Paper-to-Benchmark Spike

- **Hard Rule**: Never adopt a published method directly into production code on paper claims alone.
- Translate every `Adopt via Spike` candidate into a falsifiable `HYP-NNN` hypothesis and seeded micro-benchmark via `/hypothesis-and-discovery`.
- Explicitly separate **synthetic micro-benchmark evidence** from **production workload / downstream evaluation evidence** — never claim synthetic wins prove production wins.
- For an independent read-only audit of provenance, assumptions, and negative-result conflicts, delegate to `.agents/agents/research-synthesizer.md`.

## Reference Material

- Read [Paper Critique Card & BibTeX Reference](references/paper-critique-template.md) whenever writing a Paper Critique Card, formatting BibTeX entries, or bridging a paper to a benchmark spike.

## Verification Checklist

- [ ] Achieved Keshav Pass depth (`Pass 1`, `Pass 2`, or `Pass 3`) is explicitly declared (`Pass 3` required for adoption candidates).
- [ ] All Five Cs (*Category, Context, Correctness, Contributions, Clarity*) are answered.
- [ ] Every equation, metric, and claim carries `[VERBATIM: ...]`, `[SUMMARY-ONLY: ...]`, or `[UNVERIFIED]` provenance.
- [ ] Explicit vs hidden assumptions, limitations, compute/data requirements, and paper-vs-code deltas are documented.
- [ ] DOI / arXiv ID and canonical citekey are verified without duplicate alias drift.
- [ ] Adoption candidates are bridged to a falsifiable `HYP-NNN` spike; rejections document concrete rationale and revisit conditions.

## Anti-Patterns

- **Abstract-Driven Adoption**: Implementing a method from a blog summary or abstract without Pass 3 assumption and code verification.
- **Unattributed Magic Constants**: Copying paper hyperparameters into code without citing exact `[VERBATIM]` equation/code provenance.
- **Synthetic-to-Production Extrapolation**: Treating a toy synthetic win as proof of production improvement.
- **Silent Rejection**: Discarding a paper in chat without logging `Deliberately Reject` + rationale in `docs/research/SOTA_LITERATURE.md`.

## Cross-Skill & Governance Handoffs

- Independent read-only literature audit → `.agents/agents/research-synthesizer.md` subagent.
- Seeded benchmark spike & `HYP-NNN` execution → `/hypothesis-and-discovery` (`docs/research/HYPOTHESES_AND_DISCOVERIES.md`).
- Validated production design RFC → `/swe-problem-structuring`.
- Immutable adoption ADR & invariant updates → `/adr-and-evolution`.
