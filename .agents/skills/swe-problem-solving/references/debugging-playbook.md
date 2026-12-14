# Scientific Debugging & Bisect Playbook

## 1. MRE & Hypothesis Log Worksheet
- **Failing Command:** `<exact command with pinned seed/env>`
- **Expected vs Observed:** `<expected>` vs `<observed>`
- **Environment:** `<OS, language/compiler version, git SHA>`

| # | Falsifiable Hypothesis | Single Probe / Variable Changed | Predicted Signal | Observed Signal | Verdict |
|---|---|---|---|---|---|
| 1 | If X causes failure, then probe Y shows Z | ... | ... | ... | Confirmed / Falsified |

## 2. Automated `git bisect` Recipe
```bash
git bisect start
git bisect bad HEAD
git bisect good <known-good-sha-or-tag>
# Script exits 0 (good), 1..124/126..127 (bad), or 125 (skip unbuildable commit)
git bisect run bash -c '<build_cmd> || exit 125; <targeted_mre_test_cmd>'
# Always clean up when finished:
git bisect reset
```

## 3. Pipeline Stage Binary Search
For a multi-stage pipeline `S1 -> S2 -> S3 -> S4 -> S5 -> S6`:
1. Inspect midpoint `S3` output against expected invariant.
2. If `S3` is valid, defect lies in `S4..S6`; otherwise in `S1..S3`.
3. Repeat until isolated to a single stage boundary (`O(log N)` probes).

## 4. Delta Debugging (`ddmin`) for Minimal Failing Inputs
1. Split failing input `I` (rows, records, config keys, edges) into 2 halves `I1`, `I2`.
2. If `I1` alone reproduces the failure, set `I = I1` and repeat; else if `I2` alone reproduces, set `I = I2`.
3. If neither half reproduces, increase granularity (`n = 4, 8, ...`) and test complements `I \ chunk_k`.
4. Stop when removing any single element makes the failure disappear; check that minimal input into the permanent regression test suite.

## 5. Inversion, Steelmanning & Walking Skeleton Checklists
- **Inversion Check:** List 3 concrete ways the proposed fix could fail (boundary values, error paths, scale cliffs, concurrency) and guard each explicitly.
- **Steelman Check:** Write the strongest 2-sentence case for the best alternative approach before committing.
- **Walking Skeleton Check:** Real types + real boundary/FFI/API contract + 1 passing automated integration test on commit 1 before widening scope.
