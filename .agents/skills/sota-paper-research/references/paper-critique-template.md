# Paper Critique Card & BibTeX Reference

## 1. Structured Paper Critique Card

```markdown
### <CitationKey> — <Paper Title> (<Year>)
- **Authors / Venue / ID:** <Authors> | <Venue/arXiv> | DOI/arXiv: `<verified-id>`
- **Keshav Pass Reached:** `Pass 1` | `Pass 2` | `Pass 3`
- **Disposition:** `Adopt via Spike` | `Watch` | `Deliberately Reject`
- **Five Cs:**
  - **Category:** <Theory / System / Benchmark / Empirical / Survey>
  - **Context:** <Prior art and baselines>
  - **Correctness:** <Soundness of proofs, ablations, leakage controls>
  - **Contributions:** <Concrete claimed deltas>
  - **Clarity:** <Reproducibility, code availability>
- **Verbatim Provenance Log:**
  - `[VERBATIM: §X / Eq. Y / repo/file.py:L10-L25]` <Exact verified claim>
  - `[SUMMARY-ONLY: abstract]` <Unverified summary claim — do not adopt on this basis>
- **Assumptions & Limitations:** <Explicit + hidden assumptions, compute/data scale>
- **Paper-vs-Code Discrepancies:** <Any differences found when auditing reference code, or N/A>
- **Decision Rationale & Revisit Trigger:** <Why Adopt/Watch/Reject; exact condition to revisit>
- **Spike Bridge (if Adopt via Spike):** Linked `HYP-NNN` in `docs/research/HYPOTHESES_AND_DISCOVERIES.md`
```

## 2. BibTeX Hygiene Rules
- Canonical citekey format: `<firstauthor><year><keyword>` (lowercase ASCII, no duplicate aliases for the same work).
- Every entry MUST carry a verified `doi` or `eprint` + `archivePrefix = {arXiv}`.
- Never fabricate page numbers, venues, DOIs, or author lists; mark missing fields explicitly for verification.

```bibtex
@article{firstauthor2026keyword,
  title         = {Exact Title Preserving {Acronyms}},
  author        = {Last, First and Second, Author},
  year          = {2026},
  eprint        = {2601.00000},
  archivePrefix = {arXiv},
  primaryClass  = {cs.SE},
  doi           = {10.48550/arXiv.2601.00000}
}
```
