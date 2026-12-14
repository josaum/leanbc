# Verification Matrix, Git & Attribution Reference

## 1. Stack-Agnostic Verification Matrix Pattern
Adapt these gates to each repository's real commands in `AGENTS.md`:

| Touched Layer | Mandatory Verification Gates |
|---|---|
| **Python** | Formatter (`ruff format --check .`), linter (`ruff check .`), static typing (`mypy` / `pyright`), unit + PBT (`pytest`) |
| **TypeScript / JS** | Formatter/linter (`eslint` / `biome`), typecheck (`tsc --noEmit`), unit/contract tests (`vitest` / `jest`) |
| **Rust** | `cargo fmt -- --check`, `cargo clippy --all-targets --locked -- -D warnings`, `cargo test --locked` |
| **Go** | `gofmt -l .`, `go vet ./...`, `go test -race ./...` |
| **Docs & `.agents/`** | Customization validator (`validate_swe_os.py --strict`), relative Markdown link check |

## 2. Property-Based Testing (PBT) & Diff-Scoped Mutation Audits
- **PBT Libraries:** `hypothesis` (Python), `proptest` (Rust), `fast-check` (TypeScript), `rapid` (Go).
  - Test round-trip serialization (`decode(encode(x)) == x`), idempotence (`f(f(x)) == f(x)`), monotonicity, and parser total-safety (never crashes on arbitrary bytes/UTF-8).
  - Permanently pin shrunk counterexamples as deterministic regression tests.
- **Diff-Scoped Mutation Testing:** Run `mutmut` (Python), `cargo-mutants` (Rust), or `stryker` (JS/TS) on critical business/invariant diffs to expose weak assertions.

## 3. Conventional Commits 1.0.0 & PR Sizing
- **Header Regex:** `^(feat|fix|docs|style|refactor|perf|test|build|ci|chore|revert)(\([a-z0-9._/-]+\))?!?: .{1,72}$`
- **PR Size Targets:** Ideal `100–250` LOC, soft ceiling `400` LOC, split above `1,000` LOC (excluding generated lockfiles/fixtures).
- **Conventional Comments:** Prefix review feedback with `nit:`, `suggestion:`, `question:`, `issue:`, or `blocking:` so urgency is unambiguous.

## 4. Conditional People & Team Attribution Taxonomy

| Tier | Trigger | Required Artifacts | Forbidden Bloat |
|---|---|---|---|
| **Tier 1: Solo + AI-Provenance** | 1 human maintainer | `LICENSE`, clean git identity, `Co-Authored-By:` for AI sessions, optional `CITATION.cff` | Blocking `CODEOWNERS`, artificial squads, RACI |
| **Tier 2: Multi-Person** | `>=2` active human maintainers | `.github/CODEOWNERS`, `AUTHORS.md`, single **DRI** per milestone/RFC/postmortem, MADR `deciders`/`consulted`/`informed` | Cross-team RACI theater |
| **Tier 3: Multi-Team / Research** | Multiple teams or multi-author papers | **All Contributors** spec, **CRediT (`ANSI/NISO Z39.104-2022`)** 14 roles, lightweight RACI for cross-team RFCs/releases | Unowned shared milestones |

### CRediT (`ANSI/NISO Z39.104-2022`) 14 Scholarly Roles
`Conceptualization`, `Data curation`, `Formal analysis`, `Funding acquisition`, `Investigation`, `Methodology`, `Project administration`, `Resources`, `Software`, `Supervision`, `Validation`, `Visualization`, `Writing – original draft`, `Writing – review & editing`.
