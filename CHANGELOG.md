# Changelog

All notable changes to **`leanbc`** will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/2.0.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Added
- Added root Apache License 2.0 `LICENSE` matching `Cargo.toml` and `tools/leanbc-arrow/Cargo.toml` (`TD-001`).
- Added `tools/leanbc-arrow` `clippy -D warnings` and `--release --locked -- --include-ignored` tests to `.github/workflows/verification.yml` so live Lean 4 `entry-digests-v1` receipt streaming is gated on every PR (`TD-004`).
- Bootstrapped 3-tier Antigravity Engineering Operating System (`AGENTS.md`, scoped `.agents/rules/`, vendored `.agents/skills/`, read-only specialist subagents, deterministic `.agents/hooks.json` & stdlib validator, opt-in `.githooks/commit-msg`, `.github/PULL_REQUEST_TEMPLATE.md`, and living `docs/{engineering,adr,research}/`).
- Added synchronized four-repository ecosystem integration ADR (`docs/adr/0001-ecosystem-integration-jcube-atlas-leio-leanbc.md`) codifying fail-closed `entry-digests-v1` Zstd Arrow IPC receipts (`tools/leanbc-arrow`), Lean 4 `v4.35.0`/`v4.36.0` verification surfaces, and coordination across `josaum/jcube`, `josaum/atlas-brain`, `josaum/leio-code`, and `josaum/leanbc`.

### Changed
- `tools/leanbc-arrow` moves its Arrow crates from `=58.3.0` to `=60.1.0` (`Y-004`, ADR-0001); `entry-digests-v1` is unchanged and the kernel workspace lock is untouched.
- Inherited `version.workspace = true` in `crates/lbc-pack/Cargo.toml` instead of hardcoding `0.1.0` (`TD-007`).
