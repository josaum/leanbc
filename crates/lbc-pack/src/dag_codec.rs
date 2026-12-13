use crate::leb::{ByteReader, PackError, fnv1a_64, write_uleb32, write_uleb64};
use alloc::vec;
use alloc::vec::Vec;

pub const LBC2_MAGIC: [u8; 4] = *b"LBC2";
pub const LBC2_VERSION: u16 = 1;
pub const MAX_GRAMMAR_HOLES: usize = 8;
pub const MAX_PAT_NODES: usize = 16;

/// Core `lbc-isa` expression tag numbers (`0..12`).
pub const CORE_TAG_COUNT: usize = 12;

/// Canonical 16-byte wire-independent expression node (mirrors `lbc-isa` / `lbc-profile`).
/// - `0` BVar: `a = idx`
/// - `1` FVar: `a = fvar_id`
/// - `2` Sort: `a = level_id`
/// - `3` Const: `a = cid, b = lvl_off, c = lvl_len`
/// - `4` App: `a = fn_id, b = arg_id`
/// - `5` Lam: `a = ty_id, b = body_id, c = binder_info`
/// - `6` Pi:  `a = ty_id, b = body_id, c = binder_info`
/// - `7` Let: `a = ty_id, b = val_id, c = body_id`
/// - `8` Proj: `a = struct_cid, b = proj_idx, c = struct_id`
/// - `9` LitNat: `a = lo, b = hi`
/// - `10` LitStr: `a = str_id`
/// - `11` LitNatBig: `a = bignat_id`
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
#[repr(C)]
pub struct RawExprNode {
    pub tag: u8,
    pub flags: u8,
    pub loose_bvar_range: u16,
    pub a: u32,
    pub b: u32,
    pub c: u32,
}

const _: () = assert!(core::mem::size_of::<RawExprNode>() == 16);

impl RawExprNode {
    #[inline(always)]
    pub fn children(&self, out: &mut [u32; 3]) -> usize {
        match self.tag {
            4..=6 => {
                out[0] = self.a;
                out[1] = self.b;
                2
            }
            7 => {
                out[0] = self.a;
                out[1] = self.b;
                out[2] = self.c;
                3
            }
            8 => {
                out[0] = self.c;
                1
            }
            _ => 0,
        }
    }

    #[inline(always)]
    pub const fn new_core(tag: u8, a: u32, b: u32, c: u32) -> Self {
        Self {
            tag,
            flags: 0,
            loose_bvar_range: 0,
            a,
            b,
            c,
        }
    }
}

/// Post-order pattern atom for universal `#![no_std]` syntactic functor expansion.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum PatNode {
    Hole(u8),
    Core {
        tag: u8,
        child_len: u8,
        payload_a: u32,
        payload_b: u32,
        payload_c: u32,
    },
}

/// A compiled grammar rule paired with its Layer-C assigned `u8` opcode.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledGrammarRule {
    pub opcode: u8,
    pub hole_count: u8,
    pub nodes: Vec<PatNode>,
}

impl CompiledGrammarRule {
    pub fn core_node_count(&self) -> usize {
        self.nodes
            .iter()
            .filter(|n| matches!(n, PatNode::Core { .. }))
            .count()
    }
}

/// Complete opcode table for `.lbc2` encoding/decoding:
/// - `core_opcodes[tag]` assigns the 1-byte opcode for each of the 12 core tags.
/// - `rules` lists compiled DAG Re-Pair grammar rules (each with a distinct `u8` opcode).
/// - `holland_schemas` stores the 8 Layer-C `(mask, val)` single-instruction predicates.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DagCodecSpec {
    pub core_opcodes: [u8; CORE_TAG_COUNT],
    pub rules: Vec<CompiledGrammarRule>,
    pub holland_schemas: [(u8, u8); 8],
}

impl DagCodecSpec {
    pub fn identity_v1() -> Self {
        Self {
            core_opcodes: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
            rules: Vec::new(),
            holland_schemas: [(0, 0); 8],
        }
    }
}

/// Statistics returned by the `.lbc2` tiny-encoder.
#[derive(Copy, Clone, Debug, Default)]
pub struct Lbc2EncodeStats {
    pub orig_nodes: usize,
    pub emitted_live_slots: usize,
    pub nodes_absorbed_by_grammar: usize,
    pub grammar_rule_hits: usize,
    pub header_bytes: usize,
    pub payload_bytes: usize,
    pub total_bytes: usize,
}

/// Decoded `.lbc2` DAG stream.
#[derive(Clone, Debug)]
pub struct DecodedLbc2Dag {
    pub spec: DagCodecSpec,
    pub nodes: Vec<RawExprNode>,
    pub roots: Vec<u32>,
    pub live_slots: usize,
}

/// Matches a post-order `CompiledGrammarRule` rooted at `root_id` in `nodes`, ensuring EVERY
/// absorbed interior node has `rc == 1` and is not already absorbed.
/// Returns `Some((holes, hole_count, absorbed_nodes, absorbed_count))` on exact match.
fn match_rule_at(
    nodes: &[RawExprNode],
    rc: &[u32],
    absorbed: &[bool],
    root_id: u32,
    rule: &CompiledGrammarRule,
) -> Option<([u32; MAX_GRAMMAR_HOLES], usize, [u32; MAX_PAT_NODES], usize)> {
    // Walk post-order pattern backwards from the root (`rule.nodes.len() - 1`) using an explicit
    // tiny stack of `(target_expr_id, is_root)`.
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
                // Check fixed non-child payloads.
                let payload_ok = match tag {
                    0 | 1 | 2 | 10 | 11 => node.a == payload_a,
                    3 => node.a == payload_a && node.b == payload_b && node.c == payload_c,
                    4 | 7 => true,
                    5 | 6 => node.c == payload_a,
                    8 => node.a == payload_a && node.b == payload_b,
                    9 => node.a == payload_a && node.b == payload_b,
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
                // In post-order, children appear `[ch[0], ch[1], ..., ch[k-1]]` before parent.
                // Scanning `rule.nodes` in reverse encounters `ch[k-1]` first, then `ch[k-2]`, ..., `ch[0]`.
                // So pushing `ch[0]..ch[k-1]` in forward order leaves `ch[k-1]` on top of stack!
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

#[inline]
pub(crate) fn write_pat_node(out: &mut Vec<u8>, p: PatNode) {
    match p {
        PatNode::Hole(h) => {
            out.push(0x80 | (h & 0x7f));
        }
        PatNode::Core {
            tag,
            child_len,
            payload_a,
            payload_b,
            payload_c,
        } => {
            out.push((tag & 0x0f) | ((child_len & 0x07) << 4));
            match tag {
                0 | 1 | 2 | 5 | 6 | 10 | 11 => write_uleb32(out, payload_a),
                3 => {
                    write_uleb32(out, payload_a);
                    write_uleb32(out, payload_b);
                    write_uleb32(out, payload_c);
                }
                4 | 7 => {}
                8 | 9 => {
                    write_uleb32(out, payload_a);
                    write_uleb32(out, payload_b);
                }
                _ => {}
            }
        }
    }
}

#[inline]
pub(crate) fn read_pat_node(rd: &mut ByteReader<'_>) -> Result<PatNode, PackError> {
    let hdr = rd.read_u8()?;
    if (hdr & 0x80) != 0 {
        let h = hdr & 0x7f;
        if (h as usize) >= MAX_GRAMMAR_HOLES {
            return Err(PackError::InvalidRule("hole index >= MAX_GRAMMAR_HOLES"));
        }
        return Ok(PatNode::Hole(h));
    }
    let tag = hdr & 0x0f;
    let child_len = (hdr >> 4) & 0x07;
    let (payload_a, payload_b, payload_c) = match tag {
        0 | 1 | 2 | 5 | 6 | 10 | 11 => (rd.read_uleb32()?, 0, 0),
        3 => (rd.read_uleb32()?, rd.read_uleb32()?, rd.read_uleb32()?),
        4 | 7 => (0, 0, 0),
        8 | 9 => (rd.read_uleb32()?, rd.read_uleb32()?, 0),
        _ => return Err(PackError::InvalidRule("unknown PatNode ExprTag")),
    };
    Ok(PatNode::Core {
        tag,
        child_len,
        payload_a,
        payload_b,
        payload_c,
    })
}

/// **Special-Purpose `.lbc2` Bit-Packed DAG Tiny-Encoder (`#![no_std]`):**
///
/// Combines:
/// 1. Greedy top-down DAG Re-Pair grammar contraction (biggest rules first, `rc == 1` honest).
/// 2. Live-slot compaction (eliminating absorbed interior nodes completely from the wire stream).
/// 3. Layer-C Holland-Schema 1-byte opcodes.
/// 4. Relative backward-delta LEB128 `ExprId` references (`(cur_slot - child_slot) - 1`,
///    compressing local child pointers to 1 byte and providing O(1) structural acyclicity).
/// 5. Trailing FNV-1a 64-bit integrity checksum.
pub fn encode_lbc2_dag(
    nodes: &[RawExprNode],
    roots: &[u32],
    spec: &DagCodecSpec,
) -> (Vec<u8>, Lbc2EncodeStats) {
    let n = nodes.len();
    let mut rc = vec![0u32; n];
    for &r in roots {
        if (r as usize) < n {
            rc[r as usize] = rc[r as usize].saturating_add(1);
        }
    }
    let mut ch = [0u32; 3];
    for node in nodes {
        let k = node.children(&mut ch);
        for &c in &ch[..k] {
            rc[c as usize] = rc[c as usize].saturating_add(1);
        }
    }

    // Order rules by descending absorbed core node count so larger functors win cleanly.
    let mut rule_order: Vec<usize> = (0..spec.rules.len()).collect();
    rule_order.sort_by(|&a, &b| {
        spec.rules[b]
            .core_node_count()
            .cmp(&spec.rules[a].core_node_count())
            .then_with(|| a.cmp(&b))
    });

    // Top-down greedy contraction (`u = n-1 ..= 0`): if `u` is not absorbed by a parent, try
    // matching the largest grammar rule at `u` and mark its exclusive (`rc == 1`) interior nodes absorbed!
    let mut absorbed = vec![false; n];
    // `matched_rule[u] = u16::MAX` if core node, else index into `spec.rules`.
    let mut matched_rule: Vec<u16> = vec![u16::MAX; n];
    let mut hole_span: Vec<(u32, u8)> = vec![(0, 0); n];
    let mut hole_pool: Vec<u32> = Vec::new();
    let mut grammar_hits = 0usize;
    let mut nodes_absorbed = 0usize;

    for u in (0..n).rev() {
        if absorbed[u] {
            continue;
        }
        for &ridx in &rule_order {
            let rule = &spec.rules[ridx];
            if let Some((holes, hcount, abs_nodes, abs_len)) =
                match_rule_at(nodes, &rc, &absorbed, u as u32, rule)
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

    // Assign compact live slot IDs `0..live_slots` in topological order.
    let mut slot_of = vec![u32::MAX; n];
    let mut live_slots = 0u32;
    for u in 0..n {
        if !absorbed[u] {
            slot_of[u] = live_slots;
            live_slots += 1;
        }
    }

    // Emit `.lbc2` binary stream.
    let mut out = Vec::with_capacity((live_slots as usize) * 5 + 128);
    out.extend_from_slice(&LBC2_MAGIC);
    out.extend_from_slice(&LBC2_VERSION.to_le_bytes());
    out.push(spec.rules.len() as u8);
    out.extend_from_slice(&spec.core_opcodes);
    for &(m, v) in &spec.holland_schemas {
        out.push(m);
        out.push(v);
    }
    for rule in &spec.rules {
        out.push(rule.opcode);
        out.push(rule.hole_count);
        out.push(rule.nodes.len() as u8);
        for &p in &rule.nodes {
            write_pat_node(&mut out, p);
        }
    }
    write_uleb32(&mut out, live_slots);
    write_uleb32(&mut out, roots.len() as u32);
    let header_bytes = out.len();

    // Emit live slots in topological order with relative backward-delta `ExprId` varints!
    let mut cur_slot = 0u32;
    for u in 0..n {
        if absorbed[u] {
            continue;
        }
        let ridx = matched_rule[u];
        if ridx != u16::MAX {
            let rule = &spec.rules[ridx as usize];
            out.push(rule.opcode);
            let (off, len) = hole_span[u];
            for &child in &hole_pool[off as usize..off as usize + len as usize] {
                let cslot = slot_of[child as usize];
                debug_assert!(cslot < cur_slot);
                let delta_m1 = (cur_slot - cslot) - 1;
                write_uleb32(&mut out, delta_m1);
            }
        } else {
            let node = nodes[u];
            let op = spec.core_opcodes[node.tag as usize];
            out.push(op);
            match node.tag {
                0 | 1 | 2 | 10 | 11 => write_uleb32(&mut out, node.a),
                3 => {
                    write_uleb32(&mut out, node.a);
                    write_uleb32(&mut out, node.b);
                    write_uleb32(&mut out, node.c);
                }
                4 => {
                    let s0 = slot_of[node.a as usize];
                    let s1 = slot_of[node.b as usize];
                    debug_assert!(s0 < cur_slot && s1 < cur_slot);
                    write_uleb32(&mut out, (cur_slot - s0) - 1);
                    write_uleb32(&mut out, (cur_slot - s1) - 1);
                }
                5 | 6 => {
                    let s0 = slot_of[node.a as usize];
                    let s1 = slot_of[node.b as usize];
                    debug_assert!(s0 < cur_slot && s1 < cur_slot);
                    out.push(node.c as u8);
                    write_uleb32(&mut out, (cur_slot - s0) - 1);
                    write_uleb32(&mut out, (cur_slot - s1) - 1);
                }
                7 => {
                    let s0 = slot_of[node.a as usize];
                    let s1 = slot_of[node.b as usize];
                    let s2 = slot_of[node.c as usize];
                    debug_assert!(s0 < cur_slot && s1 < cur_slot && s2 < cur_slot);
                    write_uleb32(&mut out, (cur_slot - s0) - 1);
                    write_uleb32(&mut out, (cur_slot - s1) - 1);
                    write_uleb32(&mut out, (cur_slot - s2) - 1);
                }
                8 => {
                    let s0 = slot_of[node.c as usize];
                    debug_assert!(s0 < cur_slot);
                    write_uleb32(&mut out, node.a);
                    write_uleb32(&mut out, node.b);
                    write_uleb32(&mut out, (cur_slot - s0) - 1);
                }
                9 => {
                    let val = (node.a as u64) | ((node.b as u64) << 32);
                    write_uleb64(&mut out, val);
                }
                _ => {}
            }
        }
        cur_slot += 1;
    }

    // Emit root live-slot IDs.
    for &r in roots {
        let rslot = slot_of[r as usize];
        debug_assert!(rslot < live_slots);
        write_uleb32(&mut out, rslot);
    }

    let payload_bytes = out.len() - header_bytes;
    let csum = fnv1a_64(&out);
    out.extend_from_slice(&csum.to_le_bytes());

    let stats = Lbc2EncodeStats {
        orig_nodes: n,
        emitted_live_slots: live_slots as usize,
        nodes_absorbed_by_grammar: nodes_absorbed,
        grammar_rule_hits: grammar_hits,
        header_bytes,
        payload_bytes,
        total_bytes: out.len(),
    };
    (out, stats)
}

/// **Zero-Hash, Linear-Pass `#![no_std]` `.lbc2` Tiny-Decoder:**
///
/// Decodes an `.lbc2` byte slice directly into a flat `Vec<RawExprNode>` + `roots` with:
/// - FNV-1a 64 checksum verification,
/// - 256-entry O(1) opcode dispatch lookup table (`0..12` core or `12..` grammar rule),
/// - O(1) structural acyclicity check on every backward `delta` reference,
/// - Zero hashing and zero `HashMap` allocations!
pub fn decode_lbc2_dag(bytes: &[u8]) -> Result<DecodedLbc2Dag, PackError> {
    if bytes.len() < 8 + 4 + 2 + 1 + CORE_TAG_COUNT + 16 {
        return Err(PackError::TooShort);
    }
    let body = &bytes[..bytes.len() - 8];
    let expected_csum = u64::from_le_bytes(bytes[bytes.len() - 8..].try_into().unwrap());
    let actual_csum = fnv1a_64(body);
    if expected_csum != actual_csum {
        return Err(PackError::ChecksumMismatch {
            expected: expected_csum,
            actual: actual_csum,
        });
    }

    let mut rd = ByteReader::new(body);
    let magic = rd.take(4)?;
    if magic != LBC2_MAGIC {
        return Err(PackError::BadMagic);
    }
    let version = rd.read_u16_le()?;
    if version != LBC2_VERSION {
        return Err(PackError::UnsupportedVersion(version));
    }
    let rule_count = rd.read_u8()? as usize;
    let mut core_opcodes = [0u8; CORE_TAG_COUNT];
    core_opcodes.copy_from_slice(rd.take(CORE_TAG_COUNT)?);

    let mut holland_schemas = [(0u8, 0u8); 8];
    for slot in &mut holland_schemas {
        slot.0 = rd.read_u8()?;
        slot.1 = rd.read_u8()?;
    }

    // Build O(1) 256-entry opcode dispatch table:
    // - `0..12`: core tag
    // - `12 + ridx`: grammar rule `ridx`
    // - `u16::MAX`: unassigned / invalid opcode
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
            return Err(PackError::InvalidRule("rule hole_count or pat_len out of range"));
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

    let mut slot_expr: Vec<u32> = Vec::with_capacity(live_slots);
    let mut nodes: Vec<RawExprNode> = Vec::with_capacity(live_slots);
    let mut hole_buf = [0u32; MAX_GRAMMAR_HOLES];
    let mut exp_stack = [0u32; MAX_PAT_NODES + MAX_GRAMMAR_HOLES];

    #[inline(always)]
    fn resolve_ref(
        rd: &mut ByteReader<'_>,
        cur_slot: u32,
        slot_expr: &[u32],
    ) -> Result<u32, PackError> {
        let delta_m1 = rd.read_uleb32()?;
        let delta = delta_m1.checked_add(1).ok_or(PackError::VarintOverflow)?;
        if delta > cur_slot {
            return Err(PackError::InvalidRefDelta {
                slot: cur_slot,
                delta,
            });
        }
        Ok(slot_expr[(cur_slot - delta) as usize])
    }

    for cur_slot in 0..(live_slots as u32) {
        let op = rd.read_u8()?;
        let kind = dispatch[op as usize];
        if kind == u16::MAX {
            return Err(PackError::InvalidOpcode(op));
        }
        if (kind as usize) < CORE_TAG_COUNT {
            let tag = kind as u8;
            let node = match tag {
                0 | 1 | 2 | 10 | 11 => RawExprNode::new_core(tag, rd.read_uleb32()?, 0, 0),
                3 => RawExprNode::new_core(
                    3,
                    rd.read_uleb32()?,
                    rd.read_uleb32()?,
                    rd.read_uleb32()?,
                ),
                4 => {
                    let f = resolve_ref(&mut rd, cur_slot, &slot_expr)?;
                    let a = resolve_ref(&mut rd, cur_slot, &slot_expr)?;
                    RawExprNode::new_core(4, f, a, 0)
                }
                5 | 6 => {
                    let binfo = rd.read_u8()? as u32;
                    let ty = resolve_ref(&mut rd, cur_slot, &slot_expr)?;
                    let body = resolve_ref(&mut rd, cur_slot, &slot_expr)?;
                    RawExprNode::new_core(tag, ty, body, binfo)
                }
                7 => {
                    let ty = resolve_ref(&mut rd, cur_slot, &slot_expr)?;
                    let val = resolve_ref(&mut rd, cur_slot, &slot_expr)?;
                    let body = resolve_ref(&mut rd, cur_slot, &slot_expr)?;
                    RawExprNode::new_core(7, ty, val, body)
                }
                8 => {
                    let cid = rd.read_uleb32()?;
                    let pidx = rd.read_uleb32()?;
                    let s = resolve_ref(&mut rd, cur_slot, &slot_expr)?;
                    RawExprNode::new_core(8, cid, pidx, s)
                }
                9 => {
                    let v = rd.read_uleb64()?;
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
            for slot in hole_buf.iter_mut().take(hc) {
                *slot = resolve_ref(&mut rd, cur_slot, &slot_expr)?;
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
                return Err(PackError::InvalidRule("post-order rule did not produce 1 root"));
            }
            slot_expr.push(exp_stack[0]);
        }
    }

    let mut roots = Vec::with_capacity(root_count);
    for _ in 0..root_count {
        let rslot = rd.read_uleb32()? as usize;
        let eid = *slot_expr
            .get(rslot)
            .ok_or(PackError::OutOfBounds("root slot"))?;
        roots.push(eid);
    }

    Ok(DecodedLbc2Dag {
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

/// Verifies exact O(N) DAG-isomorphic roundtrip equality between original `(orig_nodes, orig_roots)`
/// and decoded `(dec_nodes, dec_roots)` without exponential tree traversal.
pub fn verify_dag_lossless_roundtrip(
    orig_nodes: &[RawExprNode],
    orig_roots: &[u32],
    dec_nodes: &[RawExprNode],
    dec_roots: &[u32],
) -> bool {
    if orig_roots.len() != dec_roots.len() {
        return false;
    }
    // Since every decoded node maps uniquely back to one original node (one-to-one on live slots
    // and one-to-one on `rc == 1` absorbed nodes), `verified_orig[dec_id] == orig_id` caches
    // exact structural equivalence in O(N) time and O(N) memory!
    let mut verified_orig = vec![u32::MAX; dec_nodes.len()];
    let mut stack: Vec<(u32, u32)> = Vec::with_capacity(64);

    for (&or, &dr) in orig_roots.iter().zip(dec_roots.iter()) {
        stack.push((or, dr));
        while let Some((oid, did)) = stack.pop() {
            let di = did as usize;
            let oi = oid as usize;
            if oi >= orig_nodes.len() || di >= dec_nodes.len() {
                return false;
            }
            if verified_orig[di] == oid {
                continue;
            }
            let on = orig_nodes[oi];
            let dn = dec_nodes[di];
            if on.tag != dn.tag {
                return false;
            }
            match on.tag {
                0 | 1 | 2 | 10 | 11 => {
                    if on.a != dn.a {
                        return false;
                    }
                }
                3 => {
                    if on.a != dn.a || on.b != dn.b || on.c != dn.c {
                        return false;
                    }
                }
                4 => {
                    stack.push((on.a, dn.a));
                    stack.push((on.b, dn.b));
                }
                5 | 6 => {
                    if on.c != dn.c {
                        return false;
                    }
                    stack.push((on.a, dn.a));
                    stack.push((on.b, dn.b));
                }
                7 => {
                    stack.push((on.a, dn.a));
                    stack.push((on.b, dn.b));
                    stack.push((on.c, dn.c));
                }
                8 => {
                    if on.a != dn.a || on.b != dn.b {
                        return false;
                    }
                    stack.push((on.c, dn.c));
                }
                9 => {
                    if on.a != dn.a || on.b != dn.b {
                        return false;
                    }
                }
                _ => return false,
            }
            verified_orig[di] = oid;
        }
    }
    true
}
