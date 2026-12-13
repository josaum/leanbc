use std::fmt::Write;

// ============================================================================
// 1. Exact 256-Point (8-Variable) SWAR Binary Moebius / Fast Reed-Muller Engine
// ============================================================================

/// In-place 8-variable Binary Moebius Transform over GF(2)^256 packed in `[u64; 4]`.
/// Self-inverse involution: `moebius256(moebius256(tt)) == tt`.
#[inline]
pub fn moebius256(mut w: [u64; 4]) -> [u64; 4] {
    for x in &mut w {
        *x ^= (*x & 0x5555_5555_5555_5555) << 1;
        *x ^= (*x & 0x3333_3333_3333_3333) << 2;
        *x ^= (*x & 0x0F0F_0F0F_0F0F_0F0F) << 4;
        *x ^= (*x & 0x00FF_00FF_00FF_00FF) << 8;
        *x ^= (*x & 0x0000_FFFF_0000_FFFF) << 16;
        *x ^= (*x & 0x0000_0000_FFFF_FFFF) << 32;
    }
    w[1] ^= w[0];
    w[3] ^= w[2];
    w[2] ^= w[0];
    w[3] ^= w[1];
    w
}

/// Branchless zero-LUT ANF evaluator matching `evalBranchlessAnf` generalized to 8 bits.
#[inline]
pub fn eval_anf256(anf: [u64; 4], x: u8) -> bool {
    let mut m = !0u64;
    if (x & 1) == 0 {
        m &= 0x5555_5555_5555_5555;
    }
    if (x & 2) == 0 {
        m &= 0x3333_3333_3333_3333;
    }
    if (x & 4) == 0 {
        m &= 0x0F0F_0F0F_0F0F_0F0F;
    }
    if (x & 8) == 0 {
        m &= 0x00FF_00FF_00FF_00FF;
    }
    if (x & 16) == 0 {
        m &= 0x0000_FFFF_0000_FFFF;
    }
    if (x & 32) == 0 {
        m &= 0x0000_0000_FFFF_FFFF;
    }

    let mut p = (anf[0] & m).count_ones();
    if (x & 64) != 0 {
        p ^= (anf[1] & m).count_ones();
    }
    if (x & 128) != 0 {
        p ^= (anf[2] & m).count_ones();
    }
    if (x & 192) == 192 {
        p ^= (anf[3] & m).count_ones();
    }
    (p & 1) != 0
}

#[inline]
fn set_bit256(w: &mut [u64; 4], idx: u8) {
    w[(idx >> 6) as usize] |= 1u64 << (idx & 63);
}

#[inline]
fn get_bit256(w: &[u64; 4], idx: u8) -> bool {
    ((w[(idx >> 6) as usize] >> (idx & 63)) & 1) != 0
}

/// Exact ANF gate complexity: `(monomial_count, weighted_gate_cost, max_degree)`.
pub fn anf_complexity(anf: [u64; 4]) -> (u32, u32, u32) {
    let mut monomials = 0u32;
    let mut gate_cost = 0u32;
    let mut max_deg = 0u32;
    for (wi, &word_init) in anf.iter().enumerate() {
        let mut word = word_init;
        let base = (wi as u32) << 6;
        while word != 0 {
            let tz = word.trailing_zeros();
            word &= word - 1;
            let u = base + tz;
            let deg = u.count_ones();
            monomials += 1;
            gate_cost += deg.max(1);
            if deg > max_deg {
                max_deg = deg;
            }
        }
    }
    (monomials, gate_cost, max_deg)
}

// ============================================================================
// 2. 4-Variable (16-Point) FWHT with Exact 2^(n-2) = 4 Mixed-Partial Scaling
// ============================================================================

/// In-place 16-point Fast Walsh-Hadamard Transform.
/// For any Order-2 mask `u` (`popcnt(u) == 2`), `w[u] / 4.0` equals the exact
/// mean discrete mixed partial derivative `E[d^2 f / dx_i dx_j]`.
pub fn fwht16(buf: &mut [f64; 16]) {
    let mut stride = 1usize;
    while stride < 16 {
        let mut i = 0usize;
        while i < 16 {
            for j in 0..stride {
                let u = buf[i + j];
                let v = buf[i + j + stride];
                buf[i + j] = u + v;
                buf[i + j + stride] = u - v;
            }
            i += stride * 2;
        }
        stride <<= 1;
    }
}

/// Self-check verifying (a) `moebius256` involution + exact reconstruction on all 256 inputs
/// and (b) exact `2^(n-2) = 4` ratio between `fwht16` Order-2 output and brute-force mixed partial.
pub fn run_algebraic_self_checks() {
    let mut rng = 0x2026_CAFE_FEED_BEEFu64;
    for _ in 0..16 {
        let tt = [
            splitmix64(&mut rng),
            splitmix64(&mut rng),
            splitmix64(&mut rng),
            splitmix64(&mut rng),
        ];
        let anf = moebius256(tt);
        assert_eq!(moebius256(anf), tt, "moebius256 involution failed");
        for x in 0u8..=255 {
            assert_eq!(
                eval_anf256(anf, x),
                get_bit256(&tt, x),
                "eval_anf256 reconstruction failed at x={x}"
            );
        }
    }

    // Positive control for Order-2 Walsh scaling (n = 4 => scale = 2^(4-2) = 4):
    let mut f = [0.0f64; 16];
    for (z, slot) in f.iter_mut().enumerate() {
        let x0 = (z & 1) as f64;
        let x1 = ((z >> 1) & 1) as f64;
        let x2 = ((z >> 2) & 1) as f64;
        let x3 = ((z >> 3) & 1) as f64;
        // Exact mixed partial d^2f/(dx0 dx2) = +7.5 everywhere; d^2f/(dx1 dx3) = -3.25 everywhere.
        *slot = 1.0 + 2.0 * x0 - 4.0 * x1 + 7.5 * x0 * x2 - 3.25 * x1 * x3;
    }
    let mut w = f;
    fwht16(&mut w);
    let measured_02 = w[0b0101] / 4.0;
    let measured_13 = w[0b1010] / 4.0;
    assert!(
        (measured_02 - 7.5).abs() < 1e-12,
        "Order-2 Walsh scale mismatch: {measured_02}"
    );
    assert!(
        (measured_13 - (-3.25)).abs() < 1e-12,
        "Order-2 Walsh scale mismatch: {measured_13}"
    );
}

// ============================================================================
// 3. Opcode Bit-Assignment Optimizer (Holland Schema Purity + Minimal ANF)
// ============================================================================

#[derive(Clone, Debug)]
pub struct OpcodeSpec {
    pub name: String,
    pub props: u8,   // 8 semantic decoder control bits
    pub weight: u64, // Observed corpus frequency
    pub fixed_code: Option<u8>,
}

#[derive(Copy, Clone, Debug)]
pub struct PropertyDecoder {
    pub prop_bit: u8,
    pub schema_mask: u8,
    pub schema_tmpl: u8,
    pub schema_false_positives: u32,
    pub anf_mask: [u64; 4],
    #[allow(dead_code)]
    pub anf_monomials: u32,
    pub anf_gates: u32,
    pub anf_max_deg: u32,
}

#[derive(Clone, Debug)]
pub struct AssignmentScore {
    pub energy: f64,
    pub pure_holland_schemas: u32,
    pub total_false_positives: u32,
    /// Actual active decoder gate/op count: charges 2 ops for each `fp == 0` pure
    /// `(op & M) == (V & M)` Holland Schema and `anf_gates` only when `fp > 0`.
    pub total_dispatch_ops: u32,
    pub total_anf_gates: u32,
    #[allow(dead_code)]
    pub total_anf_monomials: u32,
    pub max_dispatch_degree: u32,
    pub decoders: [PropertyDecoder; 8],
}

/// Evaluates an assignment `codes[i] -> u8` across all 8 semantic control properties.
/// For unassigned bytecode slots (`don't-cares`), applies the minimal Holland hyperplane
/// completion so dead opcodes never artificially inflate Reed-Muller ANF gate count.
pub fn evaluate_assignment(specs: &[OpcodeSpec], codes: &[u8]) -> AssignmentScore {
    let mut assigned = [false; 256];
    let mut slot_props = [0u8; 256];
    for (i, &c) in codes.iter().enumerate() {
        assigned[c as usize] = true;
        slot_props[c as usize] = specs[i].props;
    }

    let mut decoders = [PropertyDecoder {
        prop_bit: 0,
        schema_mask: 0,
        schema_tmpl: 0,
        schema_false_positives: 0,
        anf_mask: [0; 4],
        anf_monomials: 0,
        anf_gates: 0,
        anf_max_deg: 0,
    }; 8];

    let mut pure_schemas = 0u32;
    let mut total_fp = 0u32;
    let mut total_dispatch_ops = 0u32;
    let mut total_gates = 0u32;
    let mut total_monomials = 0u32;
    let mut max_dispatch_deg = 0u32;

    for p in 0..8u8 {
        let pbit = 1u8 << p;
        let mut all_ones = 0xFFu8;
        let mut all_zeros = 0xFFu8;
        let mut pos_count = 0u32;

        for (i, &c) in codes.iter().enumerate() {
            if (specs[i].props & pbit) != 0 {
                all_ones &= c;
                all_zeros &= !c;
                pos_count += 1;
            }
        }

        let (mask, tmpl, fp) = if pos_count == 0 {
            (0xFFu8, 0xFFu8, 0u32)
        } else {
            let m = all_ones | all_zeros;
            let v = all_ones;
            let mut fps = 0u32;
            for (i, &c) in codes.iter().enumerate() {
                if (specs[i].props & pbit) == 0 && (c & m) == (v & m) {
                    fps += 1;
                }
            }
            (m, v, fps)
        };

        if pos_count > 0 && fp == 0 {
            pure_schemas += 1;
        }
        total_fp += fp;

        // Build 256-bit truth table with Holland-hyperplane don't-care completion on unused slots.
        let mut tt = [0u64; 4];
        for c in 0u8..=255 {
            let val = if assigned[c as usize] {
                (slot_props[c as usize] & pbit) != 0
            } else if pos_count > 0 {
                (c & mask) == (tmpl & mask)
            } else {
                false
            };
            if val {
                set_bit256(&mut tt, c);
            }
        }

        let anf = moebius256(tt);
        let (mons, gates, deg) = anf_complexity(anf);
        total_monomials += mons;
        total_gates += gates;

        // Actual dispatch cost: if `fp == 0`, runtime executes `(op & M) == (V & M)` (2 ops, deg 1),
        // never touching the GF(2) ANF fallback!
        let (dispatch_cost, dispatch_deg) = if pos_count == 0 {
            (0u32, 0u32)
        } else if fp == 0 {
            (2u32, 1u32)
        } else {
            (gates, deg)
        };
        total_dispatch_ops += dispatch_cost;
        if dispatch_deg > max_dispatch_deg {
            max_dispatch_deg = dispatch_deg;
        }

        decoders[p as usize] = PropertyDecoder {
            prop_bit: p,
            schema_mask: mask,
            schema_tmpl: tmpl,
            schema_false_positives: fp,
            anf_mask: anf,
            anf_monomials: mons,
            anf_gates: gates,
            anf_max_deg: deg,
        };
    }

    // Energy: strongly reward pure 1-instruction Holland schemas & charge only active dispatch gates.
    let energy = (total_fp as f64) * 35.0
        + (total_dispatch_ops as f64) * 1.0
        + (max_dispatch_deg as f64) * 4.0
        - (pure_schemas as f64) * 20.0;

    AssignmentScore {
        energy,
        pure_holland_schemas: pure_schemas,
        total_false_positives: total_fp,
        total_dispatch_ops,
        total_anf_gates: total_gates,
        total_anf_monomials: total_monomials,
        max_dispatch_degree: max_dispatch_deg,
        decoders,
    }
}

/// Mechanical soundness check: verifies uniqueness of assigned opcodes AND exact
/// ANF reconstruction on every assigned opcode across all 8 decoder control bits.
pub fn certify_assignment(specs: &[OpcodeSpec], codes: &[u8], score: &AssignmentScore) {
    let mut seen = [false; 256];
    for (i, &c) in codes.iter().enumerate() {
        assert!(!seen[c as usize], "duplicate opcode byte 0x{c:02X}");
        seen[c as usize] = true;
        if let Some(fixed) = specs[i].fixed_code {
            assert_eq!(
                c, fixed,
                "fixed opcode constraint violated for {}",
                specs[i].name
            );
        }
        for p in 0..8u8 {
            let expected = ((specs[i].props >> p) & 1) != 0;
            let got = eval_anf256(score.decoders[p as usize].anf_mask, c);
            assert_eq!(
                got, expected,
                "ANF decoder mismatch on op {} (0x{c:02X}) prop bit {p}",
                specs[i].name
            );
        }
    }
}

#[derive(Clone, Debug)]
pub struct BitAssignAblation {
    #[allow(dead_code)]
    pub sequential_codes: Vec<u8>,
    pub sequential_score: AssignmentScore,
    pub constructive_codes: Vec<u8>,
    pub constructive_score: AssignmentScore,
    pub sa_order1_codes: Vec<u8>,
    pub sa_order1_score: AssignmentScore,
    pub sa_walsh_codes: Vec<u8>,
    pub sa_walsh_score: AssignmentScore,
    pub walsh_coupled_jumps_taken: u32,
    pub walsh_strict_epistatic_probes: u32,
}

#[inline]
fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

fn initial_sequential_codes(specs: &[OpcodeSpec]) -> Vec<u8> {
    assert!(
        specs.len() <= 256,
        "8-bit opcode space supports at most 256 opcodes; got {}",
        specs.len()
    );
    let mut used = [false; 256];
    let mut codes = vec![0u8; specs.len()];
    for (i, s) in specs.iter().enumerate() {
        if let Some(c) = s.fixed_code {
            assert!(!used[c as usize], "conflicting fixed opcode 0x{c:02X}");
            used[c as usize] = true;
            codes[i] = c;
        }
    }
    let mut next_free = 0u8;
    for (i, s) in specs.iter().enumerate() {
        if s.fixed_code.is_none() {
            while used[next_free as usize] {
                next_free = next_free.wrapping_add(1);
            }
            used[next_free as usize] = true;
            codes[i] = next_free;
        }
    }
    codes
}

/// Exact $O(N)$ constructive bit-partition for unpinned opcodes (`.lbc` v2) and
/// bit-7 macro separation for pinned-core opcodes (`.lbc` v1).
///
/// Exploits the mutually exclusive 4-way semantic family partition:
/// - Bit 7 (`0x80`): `IS_MACRO` -> `(op & 0x80) == 0x80`
/// - Bits 6..5 (`0x60`): `00` Leaf/Const, `01` `HAS_BINDER`, `10` `IS_APP_FAMILY`, `11` `IS_STRUCTURAL_PROJ`
/// - Bit 4 (`0x10`): `HAS_CONST_REF` -> `(op & 0x10) == 0x10`
/// - Bit 3 (`0x08`): `ARITY_BIT1` (engaged automatically when every 5-bit bucket has `<= 8` opcodes,
///   guaranteeing 6/8 pure 1-instruction Holland Schemas in $O(N)$ time; otherwise falls back to
///   4-bit prefix with 16 slots/bucket for 5/8 pure schemas).
pub fn constructive_bit_partition(specs: &[OpcodeSpec]) -> Vec<u8> {
    const HAS_BINDER: u8 = 1 << 0;
    const IS_APP_FAMILY: u8 = 1 << 1;
    const HAS_CONST_REF: u8 = 1 << 2;
    const IS_MACRO: u8 = 1 << 3;
    const ARITY_BIT1: u8 = 1 << 5;
    const IS_STRUCTURAL_PROJ: u8 = 1 << 7;

    assert!(
        specs.len() <= 256,
        "8-bit opcode space supports at most 256 opcodes; got {}",
        specs.len()
    );

    let has_fixed = specs.iter().any(|s| s.fixed_code.is_some());
    if has_fixed {
        // Pinned-core `.lbc` v1: keep fixed codes intact, partition unpinned macros into `0x80..=0xFF`
        // (and organize their lower prefix bits cleanly by family/const_ref when free).
        let mut used = [false; 256];
        let mut codes = vec![0u8; specs.len()];
        for (i, s) in specs.iter().enumerate() {
            if let Some(c) = s.fixed_code {
                assert!(!used[c as usize], "conflicting fixed opcode 0x{c:02X}");
                used[c as usize] = true;
                codes[i] = c;
            }
        }
        for (i, s) in specs.iter().enumerate() {
            if s.fixed_code.is_none() {
                let is_macro = (s.props & IS_MACRO) != 0;
                let fam: u8 = if (s.props & IS_STRUCTURAL_PROJ) != 0 {
                    3
                } else if (s.props & IS_APP_FAMILY) != 0 {
                    2
                } else if (s.props & HAS_BINDER) != 0 {
                    1
                } else {
                    0
                };
                let cref = u8::from((s.props & HAS_CONST_REF) != 0);
                let base = if is_macro {
                    0x80 | (fam << 5) | (cref << 4)
                } else {
                    (fam << 5) | (cref << 4)
                };
                let mut slot = base;
                while used[slot as usize] {
                    slot = if is_macro {
                        0x80 | (slot.wrapping_add(1) & 0x7F)
                    } else {
                        slot.wrapping_add(1) & 0x7F
                    };
                    if slot == base {
                        // Full half-space fallback: scan all 256 slots.
                        while used[slot as usize] {
                            slot = slot.wrapping_add(1);
                        }
                        break;
                    }
                }
                used[slot as usize] = true;
                codes[i] = slot;
            }
        }
        return codes;
    }

    // Free-core `.lbc` v2: check whether 5-bit prefix (with Bit 3 = ARITY_BIT1, 8 slots/bucket)
    // or 4-bit prefix (16 slots/bucket) fits every bucket without overflow.
    let prefix_of = |props: u8, use_arity1: bool| -> u8 {
        let m = u8::from((props & IS_MACRO) != 0);
        let fam: u8 = if (props & IS_STRUCTURAL_PROJ) != 0 {
            3
        } else if (props & IS_APP_FAMILY) != 0 {
            2
        } else if (props & HAS_BINDER) != 0 {
            1
        } else {
            0
        };
        let cref = u8::from((props & HAS_CONST_REF) != 0);
        let a1 = if use_arity1 {
            u8::from((props & ARITY_BIT1) != 0)
        } else {
            0
        };
        (m << 7) | (fam << 5) | (cref << 4) | (a1 << 3)
    };

    let mut counts5 = [0u16; 32];
    let mut counts4 = [0u16; 16];
    for s in specs {
        let p5 = (prefix_of(s.props, true) >> 3) as usize;
        let p4 = (prefix_of(s.props, false) >> 4) as usize;
        counts5[p5] += 1;
        counts4[p4] += 1;
    }

    let use_arity1 = counts5.iter().all(|&c| c <= 8);
    let fits_4bit = counts4.iter().all(|&c| c <= 16);
    if !fits_4bit {
        return initial_sequential_codes(specs);
    }

    let mut used = [false; 256];
    let mut codes = vec![0u8; specs.len()];
    let mut next_in_bucket = [0u8; 32];
    for (i, s) in specs.iter().enumerate() {
        let base = prefix_of(s.props, use_arity1);
        let bidx = if use_arity1 {
            (base >> 3) as usize
        } else {
            (base >> 4) as usize
        };
        let off = next_in_bucket[bidx];
        next_in_bucket[bidx] = off + 1;
        let slot = base | off;
        debug_assert!(!used[slot as usize]);
        used[slot as usize] = true;
        codes[i] = slot;
    }
    codes
}

fn run_sa(
    specs: &[OpcodeSpec],
    enable_walsh_order2: bool,
    iters: usize,
    seed: u64,
) -> (Vec<u8>, AssignmentScore, u32, u32) {
    let mut rng = seed;
    // Separate PRNG stream for Order-2 Walsh hypercube probes so Order-1 SA and Order-2 Walsh SA
    // share the exact same Order-1 proposal sequence whenever `walsh_jumps == 0` (preventing
    // false ablation wins caused merely by PRNG stream perturbation).
    let mut walsh_rng = seed ^ 0x5741_4C53_485F_4F32;
    let seq_init = initial_sequential_codes(specs);
    let seq_eval = evaluate_assignment(specs, &seq_init);
    let con_init = constructive_bit_partition(specs);
    let con_eval = evaluate_assignment(specs, &con_init);
    let (mut codes, mut cur) = if con_eval.energy < seq_eval.energy {
        (con_init, con_eval)
    } else {
        (seq_init, seq_eval)
    };
    let mut best_codes = codes.clone();
    let mut best_score = cur.clone();

    let free_indices: Vec<usize> = specs
        .iter()
        .enumerate()
        .filter(|(_, s)| s.fixed_code.is_none())
        .map(|(i, _)| i)
        .collect();
    if free_indices.is_empty() {
        return (best_codes, best_score, 0, 0);
    }

    let mut occupied = [None::<usize>; 256];
    for (i, &c) in codes.iter().enumerate() {
        occupied[c as usize] = Some(i);
    }

    let mut temp = 40.0f64;
    let cool = (0.05f64 / temp).powf(1.0 / (iters.max(1) as f64));
    let mut walsh_jumps = 0u32;
    let mut walsh_epistatic = 0u32;

    for step in 0..iters {
        // Every 64 steps, if Order-2 Walsh is enabled, probe a 4-swap 16-point hypercube
        // and execute the strongest negative-epistasis coupled pair jump.
        if enable_walsh_order2 && step > 0 && (step & 63) == 0 && free_indices.len() >= 4 {
            let mut swaps = [(0usize, 0u8); 4];
            let mut ok = true;
            for k in 0..4 {
                let idx = free_indices[(splitmix64(&mut walsh_rng) as usize) % free_indices.len()];
                let target = splitmix64(&mut walsh_rng) as u8; // Full 8-bit opcode space (0..=255)
                if specs[idx].fixed_code.is_some()
                    || occupied[target as usize].is_some_and(|o| specs[o].fixed_code.is_some())
                    || swaps[..k].iter().any(|&(pi, pt)| {
                        pi == idx || pt == target || codes[pi] == target || pt == codes[idx]
                    })
                {
                    ok = false;
                    break;
                }
                swaps[k] = (idx, target);
            }

            if ok {
                let mut f_cube = [0.0f64; 16];
                let saved_codes = codes.clone();
                for (z, f_slot) in f_cube.iter_mut().enumerate() {
                    codes.copy_from_slice(&saved_codes);
                    let mut occ_tmp = occupied;
                    for (bit, &(idx, dst)) in swaps.iter().enumerate() {
                        if ((z >> bit) & 1) != 0 {
                            let src = codes[idx];
                            if let Some(other) = occ_tmp[dst as usize] {
                                codes[other] = src;
                                occ_tmp[src as usize] = Some(other);
                            } else {
                                occ_tmp[src as usize] = None;
                            }
                            codes[idx] = dst;
                            occ_tmp[dst as usize] = Some(idx);
                        }
                    }
                    *f_slot = evaluate_assignment(specs, &codes).energy;
                }
                codes.copy_from_slice(&saved_codes);

                let mut w = f_cube;
                fwht16(&mut w);

                // Find strongest synergistic (negative mixed partial) pair (i, j).
                let mut best_pair_z = 0usize;
                let mut best_epistasis = -1e-6f64;
                for (u, &wu) in w.iter().enumerate().skip(1) {
                    if u.count_ones() == 2 {
                        let mixed_partial = wu / 4.0; // Exact 2^(4-2) scaling
                        if mixed_partial < best_epistasis {
                            best_epistasis = mixed_partial;
                            best_pair_z = u;
                        }
                    }
                }
                if best_pair_z != 0 {
                    walsh_epistatic += 1;
                    let cand_e = f_cube[best_pair_z];
                    if cand_e < cur.energy {
                        for (bit, &(idx, dst)) in swaps.iter().enumerate() {
                            if ((best_pair_z >> bit) & 1) != 0 {
                                let src = codes[idx];
                                if let Some(other) = occupied[dst as usize] {
                                    codes[other] = src;
                                    occupied[src as usize] = Some(other);
                                } else {
                                    occupied[src as usize] = None;
                                }
                                codes[idx] = dst;
                                occupied[dst as usize] = Some(idx);
                            }
                        }
                        cur = evaluate_assignment(specs, &codes);
                        walsh_jumps += 1;
                        if cur.energy < best_score.energy {
                            best_score = cur.clone();
                            best_codes = codes.clone();
                        }
                    }
                }
            }
        }

        // Standard Order-1 single-opcode move / swap across the full 8-bit byte (0..=255).
        let idx = free_indices[(splitmix64(&mut rng) as usize) % free_indices.len()];
        let dst = splitmix64(&mut rng) as u8;
        let src = codes[idx];
        if src == dst {
            temp *= cool;
            continue;
        }
        let other_opt = occupied[dst as usize];
        if let Some(other) = other_opt
            && specs[other].fixed_code.is_some()
        {
            temp *= cool;
            continue;
        }

        // Apply move
        codes[idx] = dst;
        if let Some(other) = other_opt {
            codes[other] = src;
        }

        let cand = evaluate_assignment(specs, &codes);
        let de = cand.energy - cur.energy;
        let u01 = ((splitmix64(&mut rng) >> 11) as f64) * (1.0 / ((1u64 << 53) as f64));
        if de <= 0.0 || u01 < (-de / temp).exp() {
            occupied[dst as usize] = Some(idx);
            occupied[src as usize] = other_opt;
            cur = cand;
            if cur.energy < best_score.energy {
                best_score = cur.clone();
                best_codes = codes.clone();
            }
        } else {
            // Rollback
            codes[idx] = src;
            if let Some(other) = other_opt {
                codes[other] = dst;
            }
        }
        temp *= cool;
    }

    (best_codes, best_score, walsh_jumps, walsh_epistatic)
}

/// Runs an honest 4-way ablation (`Sequential` vs. `Constructive O(N)` vs. `Order-1 SA` vs.
/// `Order-2 Walsh SA`) across the full 8-bit opcode byte (`0..=255`) and certifies every output.
pub fn optimize_and_ablate_bit_assignment(specs: &[OpcodeSpec], iters: usize) -> BitAssignAblation {
    let seq_codes = initial_sequential_codes(specs);
    let seq_score = evaluate_assignment(specs, &seq_codes);
    certify_assignment(specs, &seq_codes, &seq_score);

    let con_codes = constructive_bit_partition(specs);
    let con_score = evaluate_assignment(specs, &con_codes);
    certify_assignment(specs, &con_codes, &con_score);

    let (sa1_codes, sa1_score, _, _) = run_sa(specs, false, iters, 0x000A_11CE_0001);
    certify_assignment(specs, &sa1_codes, &sa1_score);

    let (saw_codes, saw_score, jumps, epi) = run_sa(specs, true, iters, 0x000A_11CE_0001);
    certify_assignment(specs, &saw_codes, &saw_score);

    BitAssignAblation {
        sequential_codes: seq_codes,
        sequential_score: seq_score,
        constructive_codes: con_codes,
        constructive_score: con_score,
        sa_order1_codes: sa1_codes,
        sa_order1_score: sa1_score,
        sa_walsh_codes: saw_codes,
        sa_walsh_score: saw_score,
        walsh_coupled_jumps_taken: jumps,
        walsh_strict_epistatic_probes: epi,
    }
}

/// Emits ready-to-paste `#![no_std]` Rust constants for `lbc-isa`:
/// optimized 8-bit opcode tags + 1-instruction Holland Schema dispatch predicates.
pub fn emit_lbc_isa_rust(specs: &[OpcodeSpec], codes: &[u8], score: &AssignmentScore) -> String {
    let mut out = String::with_capacity(2048);
    writeln!(
        out,
        "// AUTO-GENERATED BY `lbc-profile` (CERTIFIED LOSSLESS FUNCTOR + ANF DECODER)"
    )
    .unwrap();
    writeln!(
        out,
        "// Pure Holland Schemas: {}/8 | Active Dispatch Ops: {} (raw ANF={}) | Max Active Degree: {}\n",
        score.pure_holland_schemas,
        score.total_dispatch_ops,
        score.total_anf_gates,
        score.max_dispatch_degree
    )
    .unwrap();

    for (i, s) in specs.iter().enumerate() {
        let ident: String = s
            .name
            .chars()
            .map(|c| {
                if c.is_ascii_alphanumeric() {
                    c.to_ascii_uppercase()
                } else {
                    '_'
                }
            })
            .collect();
        writeln!(
            out,
            "pub const OP_{ident}: u8 = 0x{:02X}; // props=0b{:08b} weight={}",
            codes[i], s.props, s.weight
        )
        .unwrap();
    }

    writeln!(
        out,
        "\n// Branchless 1-instruction Holland Schema predicates `(op & M) == (V & M)`:"
    )
    .unwrap();
    let prop_names = [
        "HAS_BINDER",
        "IS_APP_FAMILY",
        "HAS_CONST_REF",
        "IS_MACRO",
        "ARITY_BIT0",
        "ARITY_BIT1",
        "HAS_LITERAL_OR_IDX",
        "IS_STRUCTURAL_PROJ",
    ];
    for d in &score.decoders {
        let pname = prop_names[d.prop_bit as usize];
        let fn_suffix = pname.to_ascii_lowercase();
        let fn_name = if fn_suffix.starts_with("is_") {
            fn_suffix
        } else {
            format!("is_{fn_suffix}")
        };
        if d.schema_false_positives == 0 {
            writeln!(
                out,
                "#[inline(always)] pub const fn {fn_name}(op: u8) -> bool {{ (op & 0x{:02X}) == 0x{:02X} }} // PURE Holland Schema (2 ops; dead ANF={})",
                d.schema_mask,
                d.schema_tmpl & d.schema_mask,
                d.anf_gates
            )
            .unwrap();
        } else {
            writeln!(
                out,
                "// {pname}: schema has {} false positives -> fallback to branchless ANF (gates={}, deg={})",
                d.schema_false_positives, d.anf_gates, d.anf_max_deg
            )
            .unwrap();
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn algebraic_self_checks_pass() {
        run_algebraic_self_checks();
    }

    #[test]
    fn bit_assign_handles_full_256_domain_without_u8_wrap() {
        let mut specs = Vec::with_capacity(140);
        for i in 0..140u8 {
            specs.push(OpcodeSpec {
                name: format!("OP_{i}"),
                props: i.wrapping_mul(29),
                weight: 10 + (i as u64),
                fixed_code: if i < 10 { Some(i) } else { None },
            });
        }
        let abl = optimize_and_ablate_bit_assignment(&specs, 512);
        assert!(abl.sa_order1_score.energy <= abl.sequential_score.energy);
        assert!(abl.sa_walsh_score.energy <= abl.sequential_score.energy);
        if abl.walsh_coupled_jumps_taken == 0 {
            assert_eq!(
                abl.sa_walsh_codes, abl.sa_order1_codes,
                "without coupled jumps, isolated Walsh PRNG must leave Order-1 trajectory identical"
            );
        }
    }
}
