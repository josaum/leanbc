---
name: adr-and-evolution
description: "Authors immutable MADR 4.0.0 ADRs, Olaf Zimmermann Y-Statements, Expand-and-Contract deprecations (Hyrum's Law), Keep a Changelog 2.0.0 entries, SemVer 2.0.0 releases, and canonical project identity sync across CHARTER.md and package manifests. Use for architecture decisions, API evolution, or releases. Do not use for session logs or milestones (use session-and-milestone-ops instead)."
---

# Architecture Decision Records (ADRs) & Time Evolution

Govern how architecture, public contracts, versions, changelogs, and canonical project identity evolve safely over time without erasing historical causality or breaking downstream users.

## When to Use / When Not to Use

- **Use this skill when**:
  - Recording a hard-to-reverse architectural choice or any modification/relaxation of an `INV-NNN` invariant (`docs/engineering/INVARIANTS.md`) via MADR 4.0.0.
  - Logging a smaller, tactical, or reversible decision as an Olaf Zimmermann Y-Statement in `docs/adr/DECISION_LOG.md`.
  - Planning a breaking API, schema, CLI, or ABI change via Expand-and-Contract.
  - Curating `CHANGELOG.md` (Keep a Changelog 2.0.0), cutting a SemVer 2.0.0 tag, or synchronizing canonical project identity across package manifests.
- **Do not use this skill when**:
  - Framing an ambiguous problem or authoring a pre-decision design proposal RFC — use `/swe-problem-structuring`.
  - Writing session deliverables logs, milestone charters, or blameless postmortems — use `/session-and-milestone-ops`.
  - Formatting individual commit messages or running the daily test matrix — use `/test-and-git-hygiene`.

## Step-by-Step Protocol

### Workflow 1 — Immutable MADR 4.0.0 ADRs (`docs/adr/NNNN-<slug>.md`)

1. **When Required**: Mandatory for every hard-to-reverse architectural decision (e.g., storage format, protocol/FFI boundary, runtime dependency policy, security model) and **ALWAYS** before modifying or relaxing any `INV-NNN` in `docs/engineering/INVARIANTS.md`.
2. **Sequential Naming**: Number sequentially starting after `docs/adr/0000-use-madr-and-engineering-os.md` (`0001-<kebab-slug>.md`, `0002-<kebab-slug>.md`, ...).
3. **Author Using MADR 4.0.0 Minimal (Default)**: Load [MADR 4.0.0 & Y-Statement Templates](references/madr-template.md). Include all 5 required MADR 4.0.0 YAML frontmatter fields: `status`, `date`, `deciders`, `consulted`, `informed`. Expand to MADR 4.0.0 Full only for high-blast-radius cross-cutting choices.
4. **Strict Nygard Immutability Convention**:
   - **NEVER edit the body of an `accepted` ADR.** History must remain auditable.
   - Allowed lifecycle transitions: `proposed` → `accepted` → `deprecated` | `superseded by ADR-NNNN`.
   - To revise or reverse an accepted decision, author a **new** numbered ADR, set its outcome, and update only the old ADR's frontmatter `status: superseded by ADR-NNNN` plus a one-line cross-reference.
5. **Update the Index**: Register every new or superseded ADR in `docs/adr/README.md`.

### Workflow 2 — Olaf Zimmermann Y-Statements (`docs/adr/DECISION_LOG.md`)

Prevent ADR bloat by logging smaller, tactical, or easily reversible choices as concise one-sentence Y-Statements in `docs/adr/DECISION_LOG.md`:

> *"In the context of `[use case/component]`, facing `[concern]`, we decided for `[option]` and neglected `[other options]`, to achieve `[quality]`, accepting `[downside]`."*

### Workflow 3 — Safe API & Schema Evolution (Expand-and-Contract & Hyrum's Law)

Assume **Hyrum's Law**: with enough users, every observable behavior — public exports, wire/schema field names and types, CLI flags, exit codes, and error contracts — becomes an implicit dependency.

Execute breaking changes via **4-phase Expand-and-Contract** (checklist in [SemVer 2.0.0 Release, Deprecation & Identity Sync Checklist](references/release-checklist.md)):
1. **Expand**: Ship the new interface, column, or endpoint alongside the old contract with full backwards compatibility.
2. **Deprecate**: Emit a clear runtime deprecation warning naming the exact replacement, target removal version, and migration recipe; register a `TD-NNN` removal entry in `docs/engineering/TECH_DEBT.md` and note under `### Deprecated` in `CHANGELOG.md`.
3. **Migrate**: Honor the documented deprecation window and provide a concrete upgrade path in docs/changelog.
4. **Contract**: Remove the deprecated surface in the next MAJOR SemVer release (or a clearly marked pre-1.0 breaking MINOR with `**Breaking:**` notice and migration snippet), and retire the linked `TD-NNN`.

### Workflow 4 — Keep a Changelog 2.0.0, SemVer 2.0.0 & Project Identity Sync

Load [SemVer 2.0.0 Release, Deprecation & Identity Sync Checklist](references/release-checklist.md) before cutting any release or editing canonical identity:

1. **Keep a Changelog 2.0.0 (LLM-Draft / Human-Curate Rule)**:
   - LLMs/scripts may draft `## [Unreleased]` items from Conventional Commits, but a human **MUST curate** every bullet for downstream user impact — NEVER dump raw `git log`.
   - Use strictly the 6 canonical sections: `Added`, `Changed`, `Deprecated`, `Removed`, `Fixed`, `Security`.
   - Format dates as ISO 8601 (`YYYY-MM-DD`), maintain reverse-chronological order, prefix breaking changes with `**Breaking:**`, and keep compare links at the bottom of `CHANGELOG.md`.
2. **SemVer 2.0.0 Release Tag**: Cut annotated tags (`git tag -a vX.Y.Z -m "Release vX.Y.Z"`) only after CI is green and the Release Readiness Gate passes.
3. **Canonical Project Identity & Manifest Sync**: Keep `docs/engineering/CHARTER.md` as Single Source of Truth and synchronize Title, Description, License, Repository URL, Author, and Version across `AGENTS.md`, `README.md`, package manifests (`pyproject.toml`, `package.json`, `Cargo.toml`, etc.), and citation/discovery metadata (`CITATION.cff`, `llms.txt`) — while explicitly checking any companion artifacts that intentionally carry distinct versioning.

## Reference Material

- Read [MADR 4.0.0 & Y-Statement Templates](references/madr-template.md) when writing a new ADR under `docs/adr/` or appending a tactical decision to `docs/adr/DECISION_LOG.md`.
- Read [SemVer 2.0.0 Release, Deprecation & Identity Sync Checklist](references/release-checklist.md) when planning a deprecation, curating `CHANGELOG.md`, cutting a release tag, or syncing project identity across manifests.

## Verification Checklist

- [ ] New ADR includes all 5 MADR 4.0.0 frontmatter fields (`status`, `date`, `deciders`, `consulted`, `informed`) and is indexed in `docs/adr/README.md`.
- [ ] Zero `accepted` ADR bodies were edited in place (revisions use a new superseding ADR).
- [ ] Tactical decisions use Olaf Zimmermann Y-Statements in `docs/adr/DECISION_LOG.md`.
- [ ] Breaking changes follow Expand-and-Contract with a `TD-NNN` removal ticket and `**Breaking:**` changelog notice.
- [ ] `CHANGELOG.md` follows Keep a Changelog 2.0.0 (6 sections, human-curated, ISO date, compare links).
- [ ] Manifest sync verified without clobbering independently versioned artifacts.

## Anti-Patterns

- **Mutating History**: Editing an `accepted` ADR body instead of writing a new superseding ADR.
- **ADR Theater**: Writing a 4-page MADR for a trivial tactical choice that belongs in a 1-sentence Y-Statement.
- **Raw `git log` Changelog**: Dumping commit hashes and chore commits into `CHANGELOG.md` without user-impact curation.
- **Silent Breaking Changes**: Renaming fields, CLI flags, or public exports without deprecation warnings or migration notes.
- **Blind Version Search-and-Replace**: Overwriting companion dataset/preprint/ABI version fields during an unrelated package release.

## Cross-Skill & Governance Handoffs

- Pre-decision design exploration & RFCs → `/swe-problem-structuring`.
- Milestone Release Readiness Gate & session log → `/session-and-milestone-ops`.
- Deprecation removal `TD-NNN` & Pre-Mortem → `/self-critic-and-debt`.
- Pre-release full verification matrix & Conventional Commits → `/test-and-git-hygiene`.
