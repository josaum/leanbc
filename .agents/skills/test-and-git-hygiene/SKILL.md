---
name: test-and-git-hygiene
description: "Applies hybrid Test Pyramid/Trophy, F.I.R.S.T., AAA/GWT, property-based testing (Hypothesis/proptest/fast-check), diff-scoped mutation audits, multi-layer verification matrices, Conventional Commits 1.0.0, atomic bisectable PRs, and proportional Solo/Multi-Person/Multi-Team attribution (CODEOWNERS, All Contributors, CRediT). Use when designing tests, verifying builds, preparing commits/PRs, or updating attribution. Do not use for pre-mortems or TD-NNN logging (use self-critic-and-debt instead)."
---

# Testing, Multi-Layer Verification, Git & Attribution Hygiene

Guarantee high-signal automated verification across language stacks, maintain a clean bisectable Conventional Commits history, and keep people/team attribution proportional to the repository's real contributor model.

## When to Use / When Not to Use

- **Use this skill when**:
  - Designing unit, property-based, contract, or regression tests.
  - Executing the repository's local/CI verification matrix across touched layers.
  - Formatting Conventional Commits 1.0.0, structuring atomic bisectable PRs, or configuring `.githooks/commit-msg`.
  - Checking or scaling project attribution (`LICENSE`, `CITATION.cff`, `Co-Authored-By`, conditional `CODEOWNERS`/CRediT).
- **Do not use this skill when**:
  - Performing adversarial self-critiques, pre-mortems, or `TD-NNN` debt registration — use `/self-critic-and-debt`.
  - Authoring MADR 4.0.0 ADRs, curating `CHANGELOG.md`, or cutting SemVer tags — use `/adr-and-evolution`.
  - Isolating a defect via `git bisect` or Delta Debugging — use `/swe-problem-solving`.

## Step-by-Step Protocol

### Workflow 1 — Test Design & Anti-Coverage-Theater Discipline

1. **Hybrid Test Pyramid / Testing Trophy**:
   - **Static Analysis Base**: Formatters, linters, and strict typecheckers catch whole bug classes before runtime.
   - **Fast Unit & Property-Based Tests (PBT)**: Majority of behavioral tests; verify mathematical, algebraic, serialization, and schema invariants.
   - **Integration / Contract Tests**: Cross-boundary wire/ABI/storage/API contracts with real schemas and failure paths.
   - **Thin End-to-End Tests**: Minimal high-signal E2E scenarios covering critical user journeys.
2. **F.I.R.S.T. Unit Test Principles**:
   - **Fast** (`<50ms` per unit test), **Isolated** (zero shared mutable state or test-order coupling), **Repeatable** (pinned RNG seeds, offline, injected clocks — zero `sleep()`), **Self-Validating** (deterministic boolean pass/fail), **Timely** (written alongside the behavior).
3. **AAA / Given-When-Then & Observable Contracts**:
   - Structure tests clearly into Arrange/Act/Assert (or Given/When/Then). Assert observable public behavior and invariants — never write mock-mirroring tests coupled to private implementation details.
4. **Mandatory Regression Test & Zero Silent Skipping**:
   - Every bug fix MUST include a minimal regression test that reproduces the defect before the fix and passes after.
   - NEVER add skipped or xfailed tests without a registered `TD-NNN` / issue ID and explicit rationale (`docs/engineering/TECH_DEBT.md`).
5. **Property-Based Testing (PBT) & Diff-Scoped Mutation Audits**:
   - Use `hypothesis` (Python), `proptest` (Rust), or `fast-check` (TypeScript) for round-trip, parser, algebraic, and invariant properties. Pin shrunk counterexamples permanently as regression tests.
   - On critical domain diffs, run diff-scoped mutation audits (`mutmut`, `cargo-mutants`, `stryker`) to eliminate weak assertions and coverage theater (see [Verification Matrix, Git & Attribution Reference](references/verification-matrix.md)).

### Workflow 2 — Multi-Layer Verification Matrix

Load [Verification Matrix, Git & Attribution Reference](references/verification-matrix.md) and execute **every** required command from the repository's `AGENTS.md` for touched layers (lint, format, typecheck, unit/contract tests, native/compiled builds, and customization validation).

### Workflow 3 — Git Usage: Conventional Commits 1.0.0 & Atomic Bisectable PRs

1. **Conventional Commits 1.0.0 Header**:
   - Format: `<type>(<optional-scope>)[!]: <imperative subject ≤72 chars>`
   - Allowed types: `feat`, `fix`, `docs`, `style`, `refactor`, `perf`, `test`, `build`, `ci`, `chore`, `revert`.
   - Validate via `.githooks/commit-msg` (`git config core.hooksPath .githooks`) or `commit_msg_check.py`.
2. **Body & Trailers**: Explain **Why > What**; include `BREAKING CHANGE:`, `Refs:`, and transparent `Co-Authored-By:` trailers when AI-assisted.
3. **Atomic, Bisectable Commits**: One logical change per commit; separate mechanical reformatting/refactors from behavioral changes; every commit on `main` MUST build and pass core tests (`git bisect` invariant).
4. **Trunk-Based & Small PRs**: Prefer short-lived branches (`<1–2 days`, `≤3` active), focused PRs (`100–250` LOC target, `400` soft cap, split above `1,000`), Conventional Comments (`nit:`, `suggestion:`, `issue:`, `blocking:`), and NEVER force-push `main`/`master` (`--force-with-lease` only on private unmerged branches).

### Workflow 4 — Conditional People & Team Attribution

Match attribution ceremony strictly to the real contributor model (full taxonomy in [Verification Matrix, Git & Attribution Reference](references/verification-matrix.md)):

- **Tier 1 — Solo + AI-Provenance**: Sole human author, `LICENSE`, `CITATION.cff` (if scholarly), clean git identity, and transparent `Co-Authored-By:` AI provenance — **NO artificial squads, blocking `CODEOWNERS`, or RACI bureaucracy**.
- **Tier 2 — Multi-Person Small Team (`≥2` human maintainers)**: Add `.github/CODEOWNERS` + single DRI per milestone/RFC/postmortem + populated MADR `deciders`/`consulted`/`informed`.
- **Tier 3 — Multi-Team / OSS / Collaborative Research**: Adopt **All Contributors** specification, **CRediT (`ANSI/NISO Z39.104-2022`)** 14 scholarly roles, and lightweight RACI strictly at cross-team boundaries.

## Reference Material

- Read [Verification Matrix, Git & Attribution Reference](references/verification-matrix.md) for stack-agnostic verification patterns, PBT/mutation recipes, Conventional Commits & PR sizing rules, and the full Tier 1–3 attribution + 14-role CRediT (`ANSI/NISO Z39.104-2022`) taxonomy.

## Verification Checklist

- [ ] Every verification command required for touched layers executed fresh post-edit and exited `0`.
- [ ] Bug fixes include a minimal permanent regression test; zero skipped tests lack `TD-NNN`.
- [ ] Commit message passes Conventional Commits 1.0.0 (`commit_msg_check.py`) with Why > What body.
- [ ] Behavioral changes are isolated from mechanical refactors; history remains `git bisect`-clean.
- [ ] Attribution matches real contributor reality without synthetic multi-team bureaucracy.

## Anti-Patterns

- **Coverage Theater**: High line coverage from weak tests that assert only `is not None` or mirror mocks instead of testing contracts.
- **Silent Fallback Passing**: Letting optional native/integration tests silently pass via fallback when the target layer failed to load.
- **Mega-PRs & WIP Chains**: Mixing unrelated refactors, formatting, and features in one unbisectable commit.
- **Fake Multi-Team Bureaucracy**: Adding RACI matrices or blocking `CODEOWNERS` to a solo-maintained repository.

## Cross-Skill & Governance Handoffs

- Scientific bug isolation & `git bisect` → `/swe-problem-solving`.
- Pre-PR adversarial review & `TD-NNN` registration → `/self-critic-and-debt` or `.agents/agents/self-critic.md`.
- SemVer release cuts, `CHANGELOG.md`, and manifest sync → `/adr-and-evolution`.
- Session deliverables & milestone DoD closeout → `/session-and-milestone-ops`.
