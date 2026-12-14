## 1. Summary & Why

<!-- Briefly describe what changed, why it is needed, and any key tradeoffs or explicit non-goals. -->

- **Linked Issue / Milestone / ADR**: <!-- e.g. #42, v1.2.0, docs/adr/0001-..., or N/A -->
- **Change Type**:
  - [ ] `feat` (new capability)
  - [ ] `fix` (bug fix — includes regression test)
  - [ ] `refactor` / `perf` (internal structure or performance)
  - [ ] `docs` / `test` (documentation or test coverage)
  - [ ] `build` / `ci` / `chore` (packaging, CI, tooling)
  - [ ] `BREAKING CHANGE` (document migration path below and in `CHANGELOG.md`)

## 2. Verification Evidence

<!-- Record only commands actually executed AFTER the final edit, with observed outcomes. -->

| Gate | Command | Outcome |
|---|---|---|
| Lint & Format | `<lint/format command>` | <!-- pass / N/A --> |
| Typecheck / Build | `<typecheck/build command>` | <!-- pass / N/A --> |
| Unit & Contract Tests | `<test command>` | <!-- pass / N/A --> |
| Customization Validator | `python3 .agents/scripts/validate_swe_os.py --strict` | <!-- pass / N/A --> |

## 3. Invariants & Technical Debt

- [ ] All affected invariants (`INV-NNN` in `docs/engineering/INVARIANTS.md`) are preserved, or explicitly updated via an accepted ADR.
- [ ] Any consciously chosen shortcut is logged in `docs/engineering/TECH_DEBT.md` (`TD-NNN`) with a repayment trigger, repaid debts are closed, and zero bare `TODO`/`FIXME`/`HACK` comments lack `(TD-NNN)` or `(#issue)`.

## 4. Changelog (`[Unreleased]`)

- [ ] Updated `CHANGELOG.md` under `## [Unreleased]` following Keep a Changelog 2.0.0 (`Added`, `Changed`, `Deprecated`, `Removed`, `Fixed`, `Security`), **OR** `N/A` reason: <!-- explain why non-user-facing -->

## 5. Self-Critic Checklist (5-Point Pre-Merge Audit)

- [ ] **Pre-Mortem**: Identified the top concrete failure modes and documented mitigations / rollback plan.
- [ ] **Steelman Alternative**: Evaluated the strongest rejected alternative and confirmed the chosen tradeoffs.
- [ ] **Edge & Failure Modes**: Checked empty/null/NaN inputs, scale bounds, malformed external inputs, concurrency, and partial failures.
- [ ] **Invariant & Debt Check**: Confirmed no invariant (`INV-NNN`) was silently weakened and no untracked tech debt (`TD-NNN`) was introduced.
- [ ] **Cognitive Bias Audit**: Checked against confirmation bias (added adversarial tests), sunk cost, anchoring, and over-engineering; all verification commands above were run *after* the final edit.
