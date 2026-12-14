# SemVer 2.0.0 Release, Deprecation & Identity Sync Checklist

## 1. 4-Phase Expand-and-Contract Deprecation (Hyrum's Law)
1. **Expand:** Introduce the new API, CLI flag, or schema alongside the existing one with full backwards compatibility.
2. **Deprecate:** Emit a runtime deprecation warning citing the replacement, target removal version, and migration guide; log `### Deprecated` in `CHANGELOG.md` and register a `TD-NNN` removal entry in `docs/engineering/TECH_DEBT.md`.
3. **Migrate:** Honor the announced deprecation window and provide concrete before/after migration examples.
4. **Contract:** Remove the deprecated surface in the next MAJOR release (or pre-1.0 MINOR with a `**Breaking:**` callout) and mark the linked `TD-NNN` as `Repaid`.

## 2. Keep a Changelog 2.0.0 Curation Rules
- Reverse-chronological order with `## [Unreleased]` at top and `## [X.Y.Z] - YYYY-MM-DD` (ISO 8601) for releases.
- Strictly 6 canonical headings: `Added`, `Changed`, `Deprecated`, `Removed`, `Fixed`, `Security`.
- Prefix breaking changes with `**Breaking:**`.
- **Human-Curated:** Summarize downstream user impact concisely — never paste raw `git log` output.
- Maintain comparison reference links (`[Unreleased]`, `[X.Y.Z]`) at EOF.

## 3. SemVer 2.0.0 Release & Project Identity Sync Checklist
- [ ] All CI / local verification gates pass fresh post-edit.
- [ ] `docs/engineering/INVARIANTS.md` verified with zero silent regressions.
- [ ] `docs/engineering/TECH_DEBT.md` reviewed for triggered items.
- [ ] Version, Title, Description, License, Repository URL, and Author synced from `docs/engineering/CHARTER.md` across `AGENTS.md`, `README.md`, package manifests (`pyproject.toml`, `package.json`, `Cargo.toml`, etc.), and `CITATION.cff` (respecting any companion artifacts that intentionally carry distinct versioning).
- [ ] `CHANGELOG.md` promoted from `## [Unreleased]` to `## [X.Y.Z] - YYYY-MM-DD` with compare links updated.
- [ ] Annotated SemVer tag created: `git tag -a vX.Y.Z -m "Release vX.Y.Z"`.
