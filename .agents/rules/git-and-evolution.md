---
trigger: model_decision
description: "Apply when committing, branching, opening PRs, tagging releases, authoring ADRs, or evolving public APIs and schemas."
---

# Git Workflow, Time Evolution & Attribution

- **Conventional Commits 1.0.0:** `^(feat|fix|docs|style|refactor|perf|test|build|ci|chore|revert)(\([a-z0-9._/-]+\))?!?: .{1,72}$` (validated by `.agents/scripts/commit_msg_check.py` / `.githooks/commit-msg`).
- **Atomic & Bisectable:** One logical change per commit; explain Why > What; add `Co-Authored-By:` for AI-assisted sessions.
- **Immutable ADRs:** Record hard-to-reverse decisions in `docs/adr/NNNN-<slug>.md` (MADR 4.0.0). Never mutate an `accepted` ADR body; supersede with a new ADR. Record tactical choices as Y-Statements in `docs/adr/DECISION_LOG.md`.
- **Safe Deprecation:** Use 4-phase Expand-and-Contract for breaking changes and curate `CHANGELOG.md` under Keep a Changelog 2.0.0.
