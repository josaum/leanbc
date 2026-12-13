use crate::dag_codec::{
    CORE_TAG_COUNT, CompiledGrammarRule, DagCodecSpec, MAX_GRAMMAR_HOLES, MAX_PAT_NODES, PatNode,
    RawExprNode, read_pat_node, write_pat_node,
};
use crate::leb::{ByteReader, PackError, fnv1a_64, write_uleb32};
use crate::napier::{
    BitReader, BitWriter, DiracMtf, napier_join_u32, napier_join_u64, napier_split_u32,
    napier_split_u64,
};
use crate::rans::{RansChannelStats, rans_decode_channel, rans_encode_channel};
use alloc::vec;
use alloc::vec::Vec;

pub const LBC3_MAGIC: [u8; 4] = *b"LBC3";
pub const LBC3_VERSION: u16 = 1;

const MTF_SIZE: usize = 128;
const CONST_MTF_SIZE: usize = 64;
const REF_DELTA1_SYM: u8 = 0;
const REF_MTF_BASE: u8 = 1;
/// Ket (local backward horizon): `v = (cur_slot - cslot) - 2`, Napier `exp ∈ 0..=32` -> `129..=161`.
const REF_KET_BASE: u8 = REF_MTF_BASE + (MTF_SIZE as u8); // 129
/// Bra (global origin attractor): `v = cslot`, Napier `exp ∈ 0..=32` -> `162..=194`.
const REF_BRA_BASE: u8 = REF_KET_BASE + 33; // 162

/// Toggleable feature flags for honest per-stage ablation of the 7-stage multi-chain.
#[derive(Copy, Clone, Debug)]
pub struct ChainOptions {
    /// Stage 1 (Cayley): enable DAG Re-Pair quotient grammar contraction.
    pub enable_cayley_grammar: bool,
    /// Stage 3 (Hamilton): enable reverse-child DFS post-order locality re-indexing.
    pub enable_hamilton_dfs: bool,
    /// Stage 5 (Dirac): enable 32-entry MTF impulse ring on refs & ConstIds.
    pub enable_dirac_mtf: bool,
    /// Stage 6 (Maxwell): split primary spine refs vs secondary arg/body refs into separate ensembles.
    pub enable_maxwell_split: bool,
}

impl Default for ChainOptions {
    fn default() -> Self {
        Self {
            enable_cayley_grammar: true,
            enable_hamilton_dfs: true,
            enable_dirac_mtf: true,
            enable_maxwell_split: true,
        }
    }
}

/// Complete 7-stage telemetry & per-channel Shannon entropy efficiency report.
#[derive(Copy, Clone, Debug, Default)]
pub struct Lbc3EncodeStats {
    pub orig_nodes: usize,
    pub reachable_live_slots: usize,
    pub nodes_absorbed_by_cayley: usize,
    pub grammar_rule_hits: usize,
    pub primary_delta1_hits: usize,
    pub primary_mtf_hits: usize,
    pub primary_total_refs: usize,
    pub secondary_delta1_hits: usize,
    pub secondary_mtf_hits: usize,
    pub secondary_total_refs: usize,
    pub const_mtf_hits: usize,
    pub const_total_refs: usize,
    pub header_bytes: usize,
    pub ch_op: RansChannelStats,
    pub ch_ref_primary: RansChannelStats,
    pub ch_ref_secondary: RansChannelStats,
    pub ch_const: RansChannelStats,
    pub ch_aux: RansChannelStats,
    pub ch_binfo: RansChannelStats,
    pub ch_root_exp: RansChannelStats,
    pub mantissa_bytes: usize,
    pub total_bytes: usize,
}

impl Lbc3EncodeStats {
    pub fn total_shannon_lower_bound_bytes(&self) -> f64 {
        self.ch_op.shannon_lower_bound_bytes
            + self.ch_ref_primary.shannon_lower_bound_bytes
            + self.ch_ref_secondary.shannon_lower_bound_bytes
            + self.ch_const.shannon_lower_bound_bytes
            + self.ch_aux.shannon_lower_bound_bytes
            + self.ch_binfo.shannon_lower_bound_bytes
            + self.ch_root_exp.shannon_lower_bound_bytes
    }

    pub fn total_rans_encoded_bytes(&self) -> usize {
        self.ch_op.encoded_bytes
            + self.ch_ref_primary.encoded_bytes
            + self.ch_ref_secondary.encoded_bytes
            + self.ch_const.encoded_bytes
            + self.ch_aux.encoded_bytes
            + self.ch_binfo.encoded_bytes
            + self.ch_root_exp.encoded_bytes
    }
}

/// Decoded `.lbc3` multi-chained DAG stream.
#[derive(Clone, Debug)]
pub struct DecodedLbc3Dag {
    pub spec: DagCodecSpec,
    pub nodes: Vec<RawExprNode>,
    pub roots: Vec<u32>,
    pub live_slots: usize,
}

fn match_rule_for_chain(
    nodes: &[RawExprNode],
    rc: &[u32],
    absorbed: &[bool],
    root_id: u32,
    rule: &CompiledGrammarRule,
) -> Option<([u32; MAX_GRAMMAR_HOLES], usize, [u32; MAX_PAT_NODES], usize)> {
    let mut holes = [0u32; MAX_GRAMMAR_HOLES];
    let mut hole_seen = 0u16;
    let mut abs_buf = [0u32; MAX_PAT_NODES];
    let mut abs_len = 0usize;

    let mut target_stack = [(0u32, false); MAX_PAT_NODES + MAX_GRAMMAR_HOLES];
    let mut tsp = 0usize;
    target_stack[0] = (root_id, true);
    tsp += 1;

    for &pnode in rule.nodes.iter().rev() {
        if tsp == 0 {
            return None;
        }
        tsp -= 1;
        let (tid, is_root) = target_stack[tsp];
        match pnode {
            PatNode::Hole(h) => {
                let hi = h as usize;
                if hi >= MAX_GRAMMAR_HOLES {
                    return None;
                }
                if (hole_seen & (1u16 << hi)) != 0 {
                    if holes[hi] != tid {
                        return None;
                    }
                } else {
                    holes[hi] = tid;
                    hole_seen |= 1u16 << hi;
                }
            }
            PatNode::Core {
                tag,
                child_len,
                payload_a,
                payload_b,
                payload_c,
            } => {
                let idx = tid as usize;
                if absorbed[idx] {
                    return None;
                }
                if !is_root {
                    if rc[idx] != 1 {
                        return None;
                    }
                    if abs_len >= MAX_PAT_NODES {
                        return None;
                    }
                    abs_buf[abs_len] = tid;
                    abs_len += 1;
                }
                let node = nodes[idx];
                if node.tag != tag {
                    return None;
                }
                let payload_ok = match tag {
                    0 | 1 | 2 | 10 | 11 => node.a == payload_a,
                    3 => node.a == payload_a && node.b == payload_b && node.c == payload_c,
                    4 | 7 => true,
                    5 | 6 => node.c == payload_a,
                    8 | 9 => node.a == payload_a && node.b == payload_b,
                    _ => false,
                };
                if !payload_ok {
                    return None;
                }
                let mut ch = [0u32; 3];
                let k = node.children(&mut ch);
                if k != child_len as usize {
                    return None;
                }
                for &c in &ch[..k] {
                    if tsp >= target_stack.len() {
                        return None;
                    }
                    target_stack[tsp] = (c, false);
                    tsp += 1;
                }
            }
        }
    }
    if tsp != 0 {
        return None;
    }
    Some((holes, rule.hole_count as usize, abs_buf, abs_len))
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn encode_ref_sym(
    cslot: u32,
    cur_slot: u32,
    use_dirac: bool,
    mtf: &mut DiracMtf<MTF_SIZE>,
    ch: &mut Vec<u8>,
    bits: &mut BitWriter,
    delta1_hits: &mut usize,
    mtf_hits: &mut usize,
    total_refs: &mut usize,
) {
    *total_refs += 1;
    let delta = cur_slot - cslot;
    debug_assert!(delta >= 1);
    if delta == 1 {
        *delta1_hits += 1;
        ch.push(REF_DELTA1_SYM);
        return;
    }
    if use_dirac {
        if let Some(pos) = mtf.lookup_or_insert(cslot) {
            *mtf_hits += 1;
            ch.push(REF_MTF_BASE + pos);
            return;
        }
        // Dirac Bra-Ket Origin Duality: encode whichever is logarithmically closer —
        // local backward Ket (`delta - 2`) OR global origin Bra (`cslot`)!
        let ket_v = delta - 2;
        if cslot < ket_v {
            let (exp, nbits, mant) = napier_split_u32(cslot);
            ch.push(REF_BRA_BASE + exp);
            bits.write_bits(mant as u64, nbits);
            return;
        }
    }
    let (exp, nbits, mant) = napier_split_u32(delta - 2);
    ch.push(REF_KET_BASE + exp);
    bits.write_bits(mant as u64, nbits);
}

#[inline(always)]
fn decode_ref_sym(
    sym: u8,
    cur_slot: u32,
    use_dirac: bool,
    mtf: &mut DiracMtf<MTF_SIZE>,
    bits: &mut BitReader<'_>,
) -> Result<u32, PackError> {
    if sym == REF_DELTA1_SYM {
        if cur_slot < 1 {
            return Err(PackError::InvalidRefDelta {
                slot: cur_slot,
                delta: 1,
            });
        }
        return Ok(cur_slot - 1);
    }
    if sym < REF_KET_BASE {
        if !use_dirac {
            return Err(PackError::InvalidRule("MTF ref symbol when Dirac disabled"));
        }
        let cslot = mtf.fetch_and_promote(sym - REF_MTF_BASE)?;
        if cslot >= cur_slot {
            return Err(PackError::InvalidRefDelta {
                slot: cur_slot,
                delta: 0,
            });
        }
        return Ok(cslot);
    }
    if sym < REF_BRA_BASE {
        let exp = sym - REF_KET_BASE;
        let nbits = exp.saturating_sub(1);
        let mant = bits.read_bits(nbits)? as u32;
        let v = napier_join_u32(exp, mant);
        let delta = v.checked_add(2).ok_or(PackError::VarintOverflow)?;
        if delta > cur_slot {
            return Err(PackError::InvalidRefDelta {
                slot: cur_slot,
                delta,
            });
        }
        let cslot = cur_slot - delta;
        if use_dirac {
            mtf.push_front(cslot);
        }
        return Ok(cslot);
    }
    let exp = sym - REF_BRA_BASE;
    if exp > 32 {
        return Err(PackError::InvalidRule("Napier Bra ref exponent > 32"));
    }
    let nbits = exp.saturating_sub(1);
    let mant = bits.read_bits(nbits)? as u32;
    let cslot = napier_join_u32(exp, mant);
    if cslot >= cur_slot {
        return Err(PackError::InvalidRefDelta {
            slot: cur_slot,
            delta: 0,
        });
    }
    if use_dirac {
        mtf.push_front(cslot);
    }
    Ok(cslot)
}

#[inline(always)]
fn encode_napier_u32(v: u32, ch: &mut Vec<u8>, bits: &mut BitWriter) {
    let (exp, nbits, mant) = napier_split_u32(v);
    ch.push(exp);
    bits.write_bits(mant as u64, nbits);
}

#[inline(always)]
fn decode_napier_u32(exp: u8, bits: &mut BitReader<'_>) -> Result<u32, PackError> {
    if exp > 32 {
        return Err(PackError::InvalidRule("Napier u32 exponent > 32"));
    }
    let nbits = exp.saturating_sub(1);
    let mant = bits.read_bits(nbits)? as u32;
    Ok(napier_join_u32(exp, mant))
}

#[inline(always)]
fn encode_napier_u64(v: u64, ch: &mut Vec<u8>, bits: &mut BitWriter) {
    let (exp, nbits, mant) = napier_split_u64(v);
    ch.push(exp);
    bits.write_bits(mant, nbits);
}

#[inline(always)]
fn decode_napier_u64(exp: u8, bits: &mut BitReader<'_>) -> Result<u64, PackError> {
    if exp > 64 {
        return Err(PackError::InvalidRule("Napier u64 exponent > 64"));
    }
    let nbits = exp.saturating_sub(1);
    let mant = bits.read_bits(nbits)?;
    Ok(napier_join_u64(exp, mant))
}

/// **7-Stage Multi-Chained `.lbc3` Tiny-Encoder (`#![no_std]`):**
///
/// 1. **Cayley** — Multi-round DAG Re-Pair quotient contraction (`rc == 1` honest)
/// 2. **Holland** — 8/8 pure 1-instruction opcode bit-partitioning
/// 3. **Hamilton** — Reverse-child DFS post-order locality re-indexing (putting spine preds at `delta == 1`)
/// 4. **Napier** — *Mirabilis Abbreviatio* `log2` scale / raw mantissa split
/// 5. **Dirac** — 32-entry L1 MTF impulse ring on hot refs & `ConstId`s
/// 6. **Maxwell** — Homogeneous temperature-separated channels (`op`, `ref_primary`, `ref_secondary`, `const`, `aux`, `binfo`, `root`)
/// 7. **Shannon** — 12-bit `#![no_std]` rANS entropy coder compressing every channel to its exact entropy limit!
pub fn encode_lbc3_chained(
    nodes: &[RawExprNode],
    roots: &[u32],
    spec: &DagCodecSpec,
    opts: ChainOptions,
) -> (Vec<u8>, Lbc3EncodeStats) {
    let n = nodes.len();
    let mut rc = vec![0u32; n];
    for &r in roots {
        if (r as usize) < n {
            rc[r as usize] = rc[r as usize].saturating_add(1);
        }
    }
    let mut ch_tmp = [0u32; 3];
    for node in nodes {
        let k = node.children(&mut ch_tmp);
        for &c in &ch_tmp[..k] {
            rc[c as usize] = rc[c as usize].saturating_add(1);
        }
    }

    // STAGE 1 (Cayley): Greedy DAG Re-Pair contraction on exclusive (`rc == 1`) interior nodes.
    let active_rules: &[CompiledGrammarRule] = if opts.enable_cayley_grammar {
        &spec.rules
    } else {
        &[]
    };
    let mut rule_order: Vec<usize> = (0..active_rules.len()).collect();
    rule_order.sort_by(|&a, &b| {
        active_rules[b]
            .core_node_count()
            .cmp(&active_rules[a].core_node_count())
            .then_with(|| a.cmp(&b))
    });

    let mut absorbed = vec![false; n];
    let mut matched_rule: Vec<u16> = vec![u16::MAX; n];
    let mut hole_span: Vec<(u32, u8)> = vec![(0, 0); n];
    let mut hole_pool: Vec<u32> = Vec::new();
    let mut grammar_hits = 0usize;
    let mut nodes_absorbed = 0usize;

    if !rule_order.is_empty() {
        for u in (0..n).rev() {
            if absorbed[u] {
                continue;
            }
            for &ridx in &rule_order {
                let rule = &active_rules[ridx];
                if let Some((holes, hcount, abs_nodes, abs_len)) =
                    match_rule_for_chain(nodes, &rc, &absorbed, u as u32, rule)
                {
                    for &aid in &abs_nodes[..abs_len] {
                        absorbed[aid as usize] = true;
                    }
                    let off = hole_pool.len() as u32;
                    hole_pool.extend_from_slice(&holes[..hcount]);
                    hole_span[u] = (off, hcount as u8);
                    matched_rule[u] = ridx as u16;
                    grammar_hits += 1;
                    nodes_absorbed += abs_len;
                    break;
                }
            }
        }
    }

    // STAGE 3 (Hamilton): Reverse-child iterative post-order DFS locality re-indexing!
    // Emits ONLY live nodes reachable from `roots`, placing each primary spine child (`ch[0]`)
    // immediately before its parent so `delta == 1` dominates the primary ensemble!
    let mut emit_order: Vec<u32> = Vec::with_capacity(n - nodes_absorbed);
    let mut slot_of: Vec<u32> = vec![u32::MAX; n];

    if opts.enable_hamilton_dfs {
        // State: 0 = unvisited, 1 = on stack, 2 = emitted
        let mut state = vec![0u8; n];
        let mut dfs_stack: Vec<(u32, bool)> = Vec::with_capacity(1024);
        let mut child_buf = [0u32; MAX_GRAMMAR_HOLES];

        for &r in roots {
            let ri = r as usize;
            if ri >= n || state[ri] == 2 {
                continue;
            }
            dfs_stack.push((r, false));
            while let Some((u, ready)) = dfs_stack.pop() {
                let ui = u as usize;
                if ready {
                    if state[ui] != 2 {
                        state[ui] = 2;
                        slot_of[ui] = emit_order.len() as u32;
                        emit_order.push(u);
                    }
                    continue;
                }
                if state[ui] != 0 {
                    continue;
                }
                state[ui] = 1;
                dfs_stack.push((u, true));
                let ridx = matched_rule[ui];
                let k = if ridx != u16::MAX {
                    let (off, len) = hole_span[ui];
                    let l = len as usize;
                    child_buf[..l].copy_from_slice(&hole_pool[off as usize..off as usize + l]);
                    l
                } else {
                    let mut raw = [0u32; 3];
                    let l = nodes[ui].children(&mut raw);
                    child_buf[..l].copy_from_slice(&raw[..l]);
                    l
                };
                // Push `ch[0]` FIRST so it is popped and emitted LAST — right before `u` (`delta == 1`)!
                for &c in &child_buf[..k] {
                    if state[c as usize] == 0 {
                        dfs_stack.push((c, false));
                    }
                }
            }
        }
    } else {
        // Baseline insertion-order topological emission (for honest Hamilton ablation).
        for u in 0..n {
            if !absorbed[u] {
                slot_of[u] = emit_order.len() as u32;
                emit_order.push(u as u32);
            }
        }
    }

    let live_slots = emit_order.len();

    // STAGES 2, 4, 5, 6 (Holland + Napier + Dirac + Maxwell):
    // Route operands into 7 homogeneous low-entropy channels + 1 packed raw mantissa bitstream.
    let mut ch_op: Vec<u8> = Vec::with_capacity(live_slots);
    let mut ch_ref_primary: Vec<u8> = Vec::with_capacity(live_slots);
    let mut ch_ref_secondary: Vec<u8> = Vec::with_capacity(live_slots);
    let mut ch_const: Vec<u8> = Vec::with_capacity(live_slots / 4);
    let mut ch_aux: Vec<u8> = Vec::with_capacity(live_slots / 2);
    let mut ch_binfo: Vec<u8> = Vec::with_capacity(live_slots / 8);
    let mut ch_root_exp: Vec<u8> = Vec::with_capacity(roots.len());
    let mut mant_bits = BitWriter::with_capacity(live_slots * 2);

    let mut primary_mtf = DiracMtf::<MTF_SIZE>::new();
    let mut secondary_mtf = DiracMtf::<MTF_SIZE>::new();
    let mut const_mtf = DiracMtf::<CONST_MTF_SIZE>::new();

    let mut stats = Lbc3EncodeStats {
        orig_nodes: n,
        reachable_live_slots: live_slots,
        nodes_absorbed_by_cayley: nodes_absorbed,
        grammar_rule_hits: grammar_hits,
        ..Default::default()
    };

    let use_mtf = opts.enable_dirac_mtf;
    let split_maxwell = opts.enable_maxwell_split;

    for (cur_idx, &u) in emit_order.iter().enumerate() {
        let cur_slot = cur_idx as u32;
        let ui = u as usize;
        let ridx = matched_rule[ui];
        if ridx != u16::MAX {
            let rule = &active_rules[ridx as usize];
            ch_op.push(rule.opcode);
            let (off, len) = hole_span[ui];
            let slice = &hole_pool[off as usize..off as usize + len as usize];
            for (h_i, &child) in slice.iter().enumerate() {
                let cslot = slot_of[child as usize];
                if h_i == 0 || !split_maxwell {
                    encode_ref_sym(
                        cslot,
                        cur_slot,
                        use_mtf,
                        &mut primary_mtf,
                        &mut ch_ref_primary,
                        &mut mant_bits,
                        &mut stats.primary_delta1_hits,
                        &mut stats.primary_mtf_hits,
                        &mut stats.primary_total_refs,
                    );
                } else {
                    encode_ref_sym(
                        cslot,
                        cur_slot,
                        use_mtf,
                        &mut secondary_mtf,
                        &mut ch_ref_secondary,
                        &mut mant_bits,
                        &mut stats.secondary_delta1_hits,
                        &mut stats.secondary_mtf_hits,
                        &mut stats.secondary_total_refs,
                    );
                }
            }
        } else {
            let node = nodes[ui];
            ch_op.push(spec.core_opcodes[node.tag as usize]);
            match node.tag {
                0 | 1 | 2 | 10 | 11 => {
                    encode_napier_u32(node.a, &mut ch_aux, &mut mant_bits);
                }
                3 => {
                    // ConstId through Dirac MTF-32 + Napier; level_off & level_len through Napier.
                    stats.const_total_refs += 1;
                    if use_mtf {
                        if let Some(pos) = const_mtf.lookup_or_insert(node.a) {
                            stats.const_mtf_hits += 1;
                            ch_const.push(pos);
                        } else {
                            let (exp, nbits, mant) = napier_split_u32(node.a);
                            ch_const.push((CONST_MTF_SIZE as u8) + exp);
                            mant_bits.write_bits(mant as u64, nbits);
                        }
                    } else {
                        let (exp, nbits, mant) = napier_split_u32(node.a);
                        ch_const.push((CONST_MTF_SIZE as u8) + exp);
                        mant_bits.write_bits(mant as u64, nbits);
                    }
                    encode_napier_u32(node.c, &mut ch_aux, &mut mant_bits); // lvl_len (usually 0!)
                    if node.c > 0 {
                        encode_napier_u32(node.b, &mut ch_aux, &mut mant_bits);
                    }
                }
                4 => {
                    let s0 = slot_of[node.a as usize];
                    let s1 = slot_of[node.b as usize];
                    encode_ref_sym(
                        s0,
                        cur_slot,
                        use_mtf,
                        &mut primary_mtf,
                        &mut ch_ref_primary,
                        &mut mant_bits,
                        &mut stats.primary_delta1_hits,
                        &mut stats.primary_mtf_hits,
                        &mut stats.primary_total_refs,
                    );
                    if split_maxwell {
                        encode_ref_sym(
                            s1,
                            cur_slot,
                            use_mtf,
                            &mut secondary_mtf,
                            &mut ch_ref_secondary,
                            &mut mant_bits,
                            &mut stats.secondary_delta1_hits,
                            &mut stats.secondary_mtf_hits,
                            &mut stats.secondary_total_refs,
                        );
                    } else {
                        encode_ref_sym(
                            s1,
                            cur_slot,
                            use_mtf,
                            &mut primary_mtf,
                            &mut ch_ref_primary,
                            &mut mant_bits,
                            &mut stats.primary_delta1_hits,
                            &mut stats.primary_mtf_hits,
                            &mut stats.primary_total_refs,
                        );
                    }
                }
                5 | 6 => {
                    ch_binfo.push(node.c as u8);
                    let s0 = slot_of[node.a as usize];
                    let s1 = slot_of[node.b as usize];
                    encode_ref_sym(
                        s0,
                        cur_slot,
                        use_mtf,
                        &mut primary_mtf,
                        &mut ch_ref_primary,
                        &mut mant_bits,
                        &mut stats.primary_delta1_hits,
                        &mut stats.primary_mtf_hits,
                        &mut stats.primary_total_refs,
                    );
                    if split_maxwell {
                        encode_ref_sym(
                            s1,
                            cur_slot,
                            use_mtf,
                            &mut secondary_mtf,
                            &mut ch_ref_secondary,
                            &mut mant_bits,
                            &mut stats.secondary_delta1_hits,
                            &mut stats.secondary_mtf_hits,
                            &mut stats.secondary_total_refs,
                        );
                    } else {
                        encode_ref_sym(
                            s1,
                            cur_slot,
                            use_mtf,
                            &mut primary_mtf,
                            &mut ch_ref_primary,
                            &mut mant_bits,
                            &mut stats.primary_delta1_hits,
                            &mut stats.primary_mtf_hits,
                            &mut stats.primary_total_refs,
                        );
                    }
                }
                7 => {
                    let s0 = slot_of[node.a as usize];
                    let s1 = slot_of[node.b as usize];
                    let s2 = slot_of[node.c as usize];
                    encode_ref_sym(
                        s0,
                        cur_slot,
                        use_mtf,
                        &mut primary_mtf,
                        &mut ch_ref_primary,
                        &mut mant_bits,
                        &mut stats.primary_delta1_hits,
                        &mut stats.primary_mtf_hits,
                        &mut stats.primary_total_refs,
                    );
                    for s in [s1, s2] {
                        if split_maxwell {
                            encode_ref_sym(
                                s,
                                cur_slot,
                                use_mtf,
                                &mut secondary_mtf,
                                &mut ch_ref_secondary,
                                &mut mant_bits,
                                &mut stats.secondary_delta1_hits,
                                &mut stats.secondary_mtf_hits,
                                &mut stats.secondary_total_refs,
                            );
                        } else {
                            encode_ref_sym(
                                s,
                                cur_slot,
                                use_mtf,
                                &mut primary_mtf,
                                &mut ch_ref_primary,
                                &mut mant_bits,
                                &mut stats.primary_delta1_hits,
                                &mut stats.primary_mtf_hits,
                                &mut stats.primary_total_refs,
                            );
                        }
                    }
                }
                8 => {
                    stats.const_total_refs += 1;
                    if use_mtf {
                        if let Some(pos) = const_mtf.lookup_or_insert(node.a) {
                            stats.const_mtf_hits += 1;
                            ch_const.push(pos);
                        } else {
                            let (exp, nbits, mant) = napier_split_u32(node.a);
                            ch_const.push((CONST_MTF_SIZE as u8) + exp);
                            mant_bits.write_bits(mant as u64, nbits);
                        }
                    } else {
                        let (exp, nbits, mant) = napier_split_u32(node.a);
                        ch_const.push((CONST_MTF_SIZE as u8) + exp);
                        mant_bits.write_bits(mant as u64, nbits);
                    }
                    encode_napier_u32(node.b, &mut ch_aux, &mut mant_bits);
                    let s0 = slot_of[node.c as usize];
                    encode_ref_sym(
                        s0,
                        cur_slot,
                        use_mtf,
                        &mut primary_mtf,
                        &mut ch_ref_primary,
                        &mut mant_bits,
                        &mut stats.primary_delta1_hits,
                        &mut stats.primary_mtf_hits,
                        &mut stats.primary_total_refs,
                    );
                }
                9 => {
                    let val = (node.a as u64) | ((node.b as u64) << 32);
                    encode_napier_u64(val, &mut ch_aux, &mut mant_bits);
                }
                _ => {}
            }
        }
    }

    // Encode root slots using zigzag delta from previous root slot through Napier!
    let mut prev_rslot = 0i64;
    for &r in roots {
        let rslot = slot_of[r as usize] as i64;
        let diff = rslot - prev_rslot;
        prev_rslot = rslot;
        let zz = ((diff << 1) ^ (diff >> 63)) as u64;
        encode_napier_u64(zz, &mut ch_root_exp, &mut mant_bits);
    }

    // STAGE 7 (Shannon): Serialize header + rANS-compressed channels + raw mantissa bitstream + FNV-1a 64.
    let mut out = Vec::with_capacity(live_slots * 2 + 256);
    out.extend_from_slice(&LBC3_MAGIC);
    out.extend_from_slice(&LBC3_VERSION.to_le_bytes());
    let flags: u8 = (if opts.enable_dirac_mtf { 1 } else { 0 })
        | (if opts.enable_maxwell_split { 2 } else { 0 });
    out.push(flags);
    out.push(active_rules.len() as u8);
    out.extend_from_slice(&spec.core_opcodes);
    for &(m, v) in &spec.holland_schemas {
        out.push(m);
        out.push(v);
    }
    for rule in active_rules {
        out.push(rule.opcode);
        out.push(rule.hole_count);
        out.push(rule.nodes.len() as u8);
        for &p in &rule.nodes {
            write_pat_node(&mut out, p);
        }
    }
    write_uleb32(&mut out, live_slots as u32);
    write_uleb32(&mut out, roots.len() as u32);
    stats.header_bytes = out.len();

    stats.ch_op = rans_encode_channel(&ch_op, &mut out);
    stats.ch_ref_primary = rans_encode_channel(&ch_ref_primary, &mut out);
    stats.ch_ref_secondary = rans_encode_channel(&ch_ref_secondary, &mut out);
    stats.ch_const = rans_encode_channel(&ch_const, &mut out);
    stats.ch_aux = rans_encode_channel(&ch_aux, &mut out);
    stats.ch_binfo = rans_encode_channel(&ch_binfo, &mut out);
    stats.ch_root_exp = rans_encode_channel(&ch_root_exp, &mut out);

    let mant_raw = mant_bits.finish();
    stats.mantissa_bytes = mant_raw.len();
    write_uleb32(&mut out, mant_raw.len() as u32);
    out.extend_from_slice(&mant_raw);

    let csum = fnv1a_64(&out);
    out.extend_from_slice(&csum.to_le_bytes());
    stats.total_bytes = out.len();

    (out, stats)
}

/// **Division-Free, Zero-Hash `#![no_std]` `.lbc3` Multi-Chained Tiny-Decoder:**
///
/// Reverses all 7 stages in linear O(N) time with FNV-1a 64 checksum verification and O(1)
/// structural acyclicity enforcement on every decoded back-reference!
pub fn decode_lbc3_chained(bytes: &[u8]) -> Result<DecodedLbc3Dag, PackError> {
    if bytes.len() < 8 + 4 + 2 + 2 + CORE_TAG_COUNT + 16 {
        return Err(PackError::TooShort);
    }
    let body = &bytes[..bytes.len() - 8];
    let expected = u64::from_le_bytes(bytes[bytes.len() - 8..].try_into().unwrap());
    let actual = fnv1a_64(body);
    if expected != actual {
        return Err(PackError::ChecksumMismatch { expected, actual });
    }

    let mut rd = ByteReader::new(body);
    if rd.take(4)? != LBC3_MAGIC {
        return Err(PackError::BadMagic);
    }
    let ver = rd.read_u16_le()?;
    if ver != LBC3_VERSION {
        return Err(PackError::UnsupportedVersion(ver));
    }
    let flags = rd.read_u8()?;
    let use_mtf = (flags & 1) != 0;
    let split_maxwell = (flags & 2) != 0;
    let rule_count = rd.read_u8()? as usize;

    let mut core_opcodes = [0u8; CORE_TAG_COUNT];
    core_opcodes.copy_from_slice(rd.take(CORE_TAG_COUNT)?);
    let mut holland_schemas = [(0u8, 0u8); 8];
    for slot in &mut holland_schemas {
        slot.0 = rd.read_u8()?;
        slot.1 = rd.read_u8()?;
    }

    let mut dispatch = [u16::MAX; 256];
    for (tag, &op) in core_opcodes.iter().enumerate() {
        dispatch[op as usize] = tag as u16;
    }

    let mut rules = Vec::with_capacity(rule_count);
    for ridx in 0..rule_count {
        let opcode = rd.read_u8()?;
        let hole_count = rd.read_u8()?;
        let pat_len = rd.read_u8()? as usize;
        if (hole_count as usize) > MAX_GRAMMAR_HOLES || pat_len == 0 || pat_len > MAX_PAT_NODES {
            return Err(PackError::InvalidRule("lbc3 grammar rule bounds"));
        }
        let mut pnodes = Vec::with_capacity(pat_len);
        for _ in 0..pat_len {
            pnodes.push(read_pat_node(&mut rd)?);
        }
        dispatch[opcode as usize] = (CORE_TAG_COUNT + ridx) as u16;
        rules.push(CompiledGrammarRule {
            opcode,
            hole_count,
            nodes: pnodes,
        });
    }

    let live_slots = rd.read_uleb32()? as usize;
    let root_count = rd.read_uleb32()? as usize;

    let ch_op = rans_decode_channel(&mut rd)?;
    let ch_ref_primary = rans_decode_channel(&mut rd)?;
    let ch_ref_secondary = rans_decode_channel(&mut rd)?;
    let ch_const = rans_decode_channel(&mut rd)?;
    let ch_aux = rans_decode_channel(&mut rd)?;
    let ch_binfo = rans_decode_channel(&mut rd)?;
    let ch_root_exp = rans_decode_channel(&mut rd)?;

    if ch_op.len() != live_slots || ch_root_exp.len() != root_count {
        return Err(PackError::InvalidRule("channel length mismatch"));
    }

    let mant_len = rd.read_uleb32()? as usize;
    let mant_bytes = rd.take(mant_len)?;
    let mut bits = BitReader::new(mant_bytes);

    let mut primary_mtf = DiracMtf::<MTF_SIZE>::new();
    let mut secondary_mtf = DiracMtf::<MTF_SIZE>::new();
    let mut const_mtf = DiracMtf::<CONST_MTF_SIZE>::new();

    let mut p_ref_i = 0usize;
    let mut s_ref_i = 0usize;
    let mut const_i = 0usize;
    let mut aux_i = 0usize;
    let mut binfo_i = 0usize;

    let mut slot_expr: Vec<u32> = Vec::with_capacity(live_slots);
    let mut nodes: Vec<RawExprNode> = Vec::with_capacity(live_slots);
    let mut hole_buf = [0u32; MAX_GRAMMAR_HOLES];
    let mut exp_stack = [0u32; MAX_PAT_NODES + MAX_GRAMMAR_HOLES];

    let next_u8 = |buf: &[u8], idx: &mut usize| -> Result<u8, PackError> {
        let v = *buf.get(*idx).ok_or(PackError::TooShort)?;
        *idx += 1;
        Ok(v)
    };

    for (cur_idx, &op) in ch_op.iter().enumerate() {
        let cur_slot = cur_idx as u32;
        let kind = dispatch[op as usize];
        if kind == u16::MAX {
            return Err(PackError::InvalidOpcode(op));
        }
        if (kind as usize) < CORE_TAG_COUNT {
            let tag = kind as u8;
            let node = match tag {
                0 | 1 | 2 | 10 | 11 => {
                    let exp = next_u8(&ch_aux, &mut aux_i)?;
                    let a = decode_napier_u32(exp, &mut bits)?;
                    RawExprNode::new_core(tag, a, 0, 0)
                }
                3 => {
                    let csym = next_u8(&ch_const, &mut const_i)?;
                    let cid = if csym < (CONST_MTF_SIZE as u8) {
                        if !use_mtf {
                            return Err(PackError::InvalidRule("const MTF sym when disabled"));
                        }
                        const_mtf.fetch_and_promote(csym)?
                    } else {
                        let cid = decode_napier_u32(csym - (CONST_MTF_SIZE as u8), &mut bits)?;
                        if use_mtf {
                            const_mtf.push_front(cid);
                        }
                        cid
                    };
                    let llen_exp = next_u8(&ch_aux, &mut aux_i)?;
                    let llen = decode_napier_u32(llen_exp, &mut bits)?;
                    let loff = if llen > 0 {
                        let loff_exp = next_u8(&ch_aux, &mut aux_i)?;
                        decode_napier_u32(loff_exp, &mut bits)?
                    } else {
                        0
                    };
                    RawExprNode::new_core(3, cid, loff, llen)
                }
                4 => {
                    let s0 = decode_ref_sym(
                        next_u8(&ch_ref_primary, &mut p_ref_i)?,
                        cur_slot,
                        use_mtf,
                        &mut primary_mtf,
                        &mut bits,
                    )?;
                    let s1 = if split_maxwell {
                        decode_ref_sym(
                            next_u8(&ch_ref_secondary, &mut s_ref_i)?,
                            cur_slot,
                            use_mtf,
                            &mut secondary_mtf,
                            &mut bits,
                        )?
                    } else {
                        decode_ref_sym(
                            next_u8(&ch_ref_primary, &mut p_ref_i)?,
                            cur_slot,
                            use_mtf,
                            &mut primary_mtf,
                            &mut bits,
                        )?
                    };
                    RawExprNode::new_core(4, slot_expr[s0 as usize], slot_expr[s1 as usize], 0)
                }
                5 | 6 => {
                    let binfo = next_u8(&ch_binfo, &mut binfo_i)? as u32;
                    let s0 = decode_ref_sym(
                        next_u8(&ch_ref_primary, &mut p_ref_i)?,
                        cur_slot,
                        use_mtf,
                        &mut primary_mtf,
                        &mut bits,
                    )?;
                    let s1 = if split_maxwell {
                        decode_ref_sym(
                            next_u8(&ch_ref_secondary, &mut s_ref_i)?,
                            cur_slot,
                            use_mtf,
                            &mut secondary_mtf,
                            &mut bits,
                        )?
                    } else {
                        decode_ref_sym(
                            next_u8(&ch_ref_primary, &mut p_ref_i)?,
                            cur_slot,
                            use_mtf,
                            &mut primary_mtf,
                            &mut bits,
                        )?
                    };
                    RawExprNode::new_core(tag, slot_expr[s0 as usize], slot_expr[s1 as usize], binfo)
                }
                7 => {
                    let s0 = decode_ref_sym(
                        next_u8(&ch_ref_primary, &mut p_ref_i)?,
                        cur_slot,
                        use_mtf,
                        &mut primary_mtf,
                        &mut bits,
                    )?;
                    let mut s12 = [0u32; 2];
                    for slot_out in &mut s12 {
                        *slot_out = if split_maxwell {
                            decode_ref_sym(
                                next_u8(&ch_ref_secondary, &mut s_ref_i)?,
                                cur_slot,
                                use_mtf,
                                &mut secondary_mtf,
                                &mut bits,
                            )?
                        } else {
                            decode_ref_sym(
                                next_u8(&ch_ref_primary, &mut p_ref_i)?,
                                cur_slot,
                                use_mtf,
                                &mut primary_mtf,
                                &mut bits,
                            )?
                        };
                    }
                    RawExprNode::new_core(
                        7,
                        slot_expr[s0 as usize],
                        slot_expr[s12[0] as usize],
                        slot_expr[s12[1] as usize],
                    )
                }
                8 => {
                    let csym = next_u8(&ch_const, &mut const_i)?;
                    let cid = if csym < (CONST_MTF_SIZE as u8) {
                        if !use_mtf {
                            return Err(PackError::InvalidRule("proj MTF sym when disabled"));
                        }
                        const_mtf.fetch_and_promote(csym)?
                    } else {
                        let cid = decode_napier_u32(csym - (CONST_MTF_SIZE as u8), &mut bits)?;
                        if use_mtf {
                            const_mtf.push_front(cid);
                        }
                        cid
                    };
                    let pidx = decode_napier_u32(next_u8(&ch_aux, &mut aux_i)?, &mut bits)?;
                    let s0 = decode_ref_sym(
                        next_u8(&ch_ref_primary, &mut p_ref_i)?,
                        cur_slot,
                        use_mtf,
                        &mut primary_mtf,
                        &mut bits,
                    )?;
                    RawExprNode::new_core(8, cid, pidx, slot_expr[s0 as usize])
                }
                9 => {
                    let v = decode_napier_u64(next_u8(&ch_aux, &mut aux_i)?, &mut bits)?;
                    RawExprNode::new_core(9, v as u32, (v >> 32) as u32, 0)
                }
                _ => return Err(PackError::InvalidOpcode(op)),
            };
            let eid = nodes.len() as u32;
            nodes.push(node);
            slot_expr.push(eid);
        } else {
            let rule = &rules[(kind as usize) - CORE_TAG_COUNT];
            let hc = rule.hole_count as usize;
            for (h, slot) in hole_buf.iter_mut().enumerate().take(hc) {
                let cslot = if h == 0 || !split_maxwell {
                    decode_ref_sym(
                        next_u8(&ch_ref_primary, &mut p_ref_i)?,
                        cur_slot,
                        use_mtf,
                        &mut primary_mtf,
                        &mut bits,
                    )?
                } else {
                    decode_ref_sym(
                        next_u8(&ch_ref_secondary, &mut s_ref_i)?,
                        cur_slot,
                        use_mtf,
                        &mut secondary_mtf,
                        &mut bits,
                    )?
                };
                *slot = slot_expr[cslot as usize];
            }
            let mut sp = 0usize;
            for &p in &rule.nodes {
                match p {
                    PatNode::Hole(h) => {
                        exp_stack[sp] = hole_buf[h as usize];
                        sp += 1;
                    }
                    PatNode::Core {
                        tag,
                        child_len,
                        payload_a,
                        payload_b,
                        payload_c,
                    } => {
                        let cl = child_len as usize;
                        if sp < cl {
                            return Err(PackError::InvalidRule("post-order stack underflow"));
                        }
                        let base = sp - cl;
                        let node = match tag {
                            0 | 1 | 2 | 10 | 11 => RawExprNode::new_core(tag, payload_a, 0, 0),
                            3 => RawExprNode::new_core(3, payload_a, payload_b, payload_c),
                            4 => RawExprNode::new_core(4, exp_stack[base], exp_stack[base + 1], 0),
                            5 | 6 => RawExprNode::new_core(
                                tag,
                                exp_stack[base],
                                exp_stack[base + 1],
                                payload_a,
                            ),
                            7 => RawExprNode::new_core(
                                7,
                                exp_stack[base],
                                exp_stack[base + 1],
                                exp_stack[base + 2],
                            ),
                            8 => RawExprNode::new_core(8, payload_a, payload_b, exp_stack[base]),
                            9 => RawExprNode::new_core(9, payload_a, payload_b, 0),
                            _ => return Err(PackError::InvalidRule("bad tag during expand")),
                        };
                        let eid = nodes.len() as u32;
                        nodes.push(node);
                        sp = base;
                        exp_stack[sp] = eid;
                        sp += 1;
                    }
                }
            }
            if sp != 1 {
                return Err(PackError::InvalidRule("post-order rule root mismatch"));
            }
            slot_expr.push(exp_stack[0]);
        }
    }

    let mut roots = Vec::with_capacity(root_count);
    let mut prev_rslot = 0i64;
    for &exp in &ch_root_exp {
        let zz = decode_napier_u64(exp, &mut bits)?;
        let diff = ((zz >> 1) as i64) ^ (-((zz & 1) as i64));
        let rslot = prev_rslot + diff;
        prev_rslot = rslot;
        if rslot < 0 || (rslot as usize) >= slot_expr.len() {
            return Err(PackError::OutOfBounds("lbc3 root slot"));
        }
        roots.push(slot_expr[rslot as usize]);
    }

    Ok(DecodedLbc3Dag {
        spec: DagCodecSpec {
            core_opcodes,
            rules,
            holland_schemas,
        },
        nodes,
        roots,
        live_slots,
    })
}
