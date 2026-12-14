# State-of-the-Art (SOTA) Literature & Synthesis — `leanbc`

Evaluate papers with Keshav's 3-Pass protocol, Five Cs, and strict `[VERBATIM]` vs `[SUMMARY-ONLY]` reading provenance.

## Reference Foundations

- **Lean 4 Kernel & Calculus of Inductive Constructions (`[SUMMARY-ONLY]`):** de Moura & Ullrich (2021), *The Lean 4 Theorem Prover and Programming Language* (CADE-28); Lean 4 reference kernel (`leanprover/lean4` `v4.35.0` / `v4.36.0`) and `leanprover/lean-kernel-arena` differential corpus (`00d4e1e4a6b118b0a1d47d0914a11c0e2a3d8fdf`).
- **ZAM Call-by-Name Abstract Machine (`[SUMMARY-ONLY]`):** Leroy (1990), *The ZINC Experiment*; Grégoire & Leroy (2002), *A Compiled Implementation of Strong Reduction* (ICFP) — informs `lbc-vm`'s O(1)-stack bytecode execution and open-term WHNF.
- **Asymmetric Numeral Systems & Re-Pair (`[SUMMARY-ONLY]`):** Duda (2009), *Asymmetric Numeral Systems*; Larsson & Moffat (2000), *Off-Line Dictionary-Based Compression* — informs `lbc-pack`'s `#![no_std]` division-free 12-bit rANS and Cayley DAG Re-Pair stages.
- **LeJEPA & Epps–Pulley SIGReg (`[SUMMARY-ONLY]`):** Balestriero & LeCun (2025/2026), *LeJEPA / Sketched Isotropic Gaussian Regularization (Epps–Pulley 17-pt characteristic function)* — informs `lbc-profile` (`lejepa.rs`) and `scripts/train_lejepa*.py`, shared conceptually with `josaum/jcube` and `josaum/leio-code` (`leio-harness/src/sigreg.rs`).
