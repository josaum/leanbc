---
trigger: glob
globs: "**/tests/**, **/scripts/kernel*.py, **/scripts/test_*.py, **/crates/**/tests/**"
---

# Soundness, Differential Kernel & Regression Testing (`leanbc`)

## 1. Adversarial Soundness Suite (`INV-002`)

- Every kernel bug fix or CIC feature MUST add a targeted negative regression case in `crates/lbc-kernel/tests/soundness_negative.rs`.
- Never weaken, skip, or delete an existing soundness negative test.

## 2. Stack Guard & Non-Vacuous Verification (`TD-005`)

- Debug workspace tests require `ulimit -s 65536 && cargo test --workspace --locked` (due to `Init` streaming debug frames).
- Be explicit in verification reports when `lean` is absent on `PATH`: `lbc-olean` Lean-dependent tests and `tools/leanbc-arrow`'s `#[ignore]` integration test do not execute live `.olean` verification without `lean` installed (`TD-004`, `TD-005`).

## 3. Differential & FFI Smoke Verification (`INV-010`)

- Run `python3 -m unittest discover -s scripts -p 'test_kernel*.py'` whenever modifying `scripts/kernel_arena.py` or `scripts/kernel_cases.py`.
- When `lean` is installed, run the C ABI smoke test (`cc -O2 tests/c_smoke.c target/release/liblbc_ffi.a ...`) and `scripts/kernel_arena.py --variants --pairs 12 --seed 0`.
- Keep `tools/leanbc-arrow` schema assertions (`leanbc.format=entry-digests-v1`, 8 non-null columns, batch size `<= 256`, zero bytes on failure) locked against `atlas-brain/scripts/certify_discovery.py`.
