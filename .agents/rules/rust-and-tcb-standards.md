---
trigger: glob
globs: "**/crates/**/*.rs, **/tools/**/*.rs, **/Cargo.toml, **/tests/c_smoke.c, **/include/*.h"
---

# Rust, `#![no_std]` TCB, C ABI & Arrow Standards (`leanbc`)

## 1. Strict `#![no_std]` TCB Isolation (`INV-001`)

- `crates/lbc-isa`, `crates/lbc-vm`, and `crates/lbc-kernel` MUST stay `#![no_std]` + `alloc` with zero third-party dependencies.
- Never add dependencies from `lbc-isa`/`lbc-vm`/`lbc-kernel` onto `lbc-analyze`, `lbc-olean`, `lbc-pack`, `lbc-profile`, or any external crate.
- Keep `tools/leanbc-arrow` isolated in its own `[workspace]` (`arrow-* = "=60.1.0"`) so core `Cargo.lock` remains 100% workspace-only.

## 2. Memory, Stack & Fuel Discipline (`INV-005`)

- Never introduce unbounded recursion in WHNF reduction, bytecode execution, or `Nat` offset comparison; use explicit heap continuation frames (`WhnfFrame`, `BcCallFrame`) and respect `fuel_per_decl` (`50_000_000` default) and `eta_depth`.
- Preserve `PermArena` (bit 31 = 0) vs `ScratchArena` (bit 31 = 1) separation; per-declaration apoptosis MUST leave `scratch_exprs.is_empty()`.
- Any rewrite rule or synthesized proof MUST pass unmodified `TypeChecker::is_def_eq` (`certify_rewrite`) inside `ScratchArena`.

## 3. Minimal Audited `unsafe` & C/WASM ABI (`INV-006`, `INV-007`, `INV-009`)

- Never add `get_unchecked` or ad-hoc `unsafe` in `lbc-isa`, `lbc-vm`, or `lbc-kernel`.
- Keep `LbcDeclDigestFfi` at 48 bytes with `taint_words` at offset 16 (matching compile-time asserts in `crates/lbc-ffi/src/lib.rs` and `crates/lbc-ffi/include/leanbc.h`).
- On verification failure, `lbc_session_verify_lbc` MUST clear all session digests and `tools/leanbc-arrow` MUST emit zero stdout bytes.
- Never pull `diagnostic-names` or `lbc-analyze/skeleton` into bare WASM builds (`--no-default-features --profile wasm`).
- Track `TD-002` (wrapping native `extern "C"` entrypoints in `catch_unwind`) before changing `lbc-ffi` panic behavior.

## 4. Verification Before Completion

- Always run `--locked`:
  - `cargo clippy --workspace --locked --all-targets -- -D warnings`
  - `ulimit -s 65536 && cargo test --workspace --locked`
  - `cargo build --locked --release --manifest-path tools/leanbc-arrow/Cargo.toml` (whenever `tools/leanbc-arrow` or digest schemas change)
- Do not add bare `TODO`/`FIXME`/`HACK` comments; cite `TODO(TD-NNN): ...` referencing `docs/engineering/TECH_DEBT.md`.
