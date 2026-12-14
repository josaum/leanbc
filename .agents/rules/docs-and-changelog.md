---
trigger: glob
globs: "**/docs/**/*.md, **/CHANGELOG.md, **/README.md, **/AGENTS.md"
---

# Documentation & Changelog Standards

- Keep `docs/engineering/CHARTER.md` as Single Source of Truth for Title, Vision, Description, Non-Goals, and Attribution.
- Keep `CHANGELOG.md` compliant with Keep a Changelog 2.0.0 (`## [Unreleased]` + 6 canonical sections: `Added`, `Changed`, `Deprecated`, `Removed`, `Fixed`, `Security`).
- Run `python3 .agents/scripts/validate_swe_os.py --strict` after modifying `.agents/` or governance docs.
