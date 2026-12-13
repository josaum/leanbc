use crate::isa::{ConstId, ExprId, ExprNode, ExprTag, ProfileArena};
use crate::mdl_miner::op_props;
use std::collections::HashMap;

pub const MAX_GRAMMAR_HOLES: usize = 8;
pub const MAX_PAT_NODES: usize = 16;

/// Generic post-order pattern node over the 12 core `lbc-isa` expression primitives.
/// Replaces hand-written `MacroTemplate` enums with an arbitrary rooted-pattern DAG functor.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum PatNode {
    /// Wildcard child `ExprId` operand `#0..#7`.
    Hole(u8),
    /// Fixed core `lbc-isa` node taking `child_len` operands popped from the post-order stack.
    Core {
        tag: u8,
        child_len: u8,
        payload_a: u32,
        payload_b: u32,
        payload_c: u32,
    },
}

/// A discovered, round-trip-certified syntactic functor (`expand_grammar(rule, holes) == e`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct GrammarRule {
    pub nodes: Vec<PatNode>,
    pub hole_count: u8,
}

impl GrammarRule {
    /// Wire bytes of one emitted macro instruction: 1-byte opcode + 4 bytes per hole operand.
    #[inline]
    pub const fn wire_bytes(&self) -> u32 {
        1 + (self.hole_count as u32) * 4
    }

    /// MDL description length L(r): header (2B) + 4B per pattern node in the extension pack table.
    #[allow(dead_code)]
    #[inline]
    pub fn description_bytes(&self) -> u32 {
        2 + (self.nodes.len() as u32) * 4
    }

    /// Number of core AST nodes fused into this single functor.
    pub fn core_node_count(&self) -> usize {
        self.nodes
            .iter()
            .filter(|n| matches!(n, PatNode::Core { .. }))
            .count()
    }

    /// Derives Layer-C Holland Schema semantic property flags purely from `self.nodes`.
    pub fn semantic_props(&self) -> u8 {
        let hc = self.hole_count as usize;
        let arity = if hc > 3 { 3u8 } else { hc as u8 };
        let arity_bits = ((arity & 1) << 4) | (((arity >> 1) & 1) << 5);
        let mut p = op_props::IS_MACRO | arity_bits;

        let root_tag = match self.nodes.last() {
            Some(PatNode::Core { tag, .. }) => *tag,
            _ => 255,
        };
        match root_tag {
            4 => p |= op_props::IS_APP_FAMILY,
            5..=7 => p |= op_props::HAS_BINDER,
            8 => p |= op_props::IS_STRUCTURAL_PROJ,
            _ => {}
        }

        for n in &self.nodes {
            if let PatNode::Core { tag, .. } = *n {
                match tag {
                    0 | 1 | 2 | 9 | 10 | 11 => p |= op_props::HAS_LITERAL_OR_IDX,
                    3 | 8 => p |= op_props::HAS_CONST_REF,
                    _ => {}
                }
            }
        }
        p
    }

    /// Compact human-readable formula for diagnostics / extension pack manifest.
    pub fn format_expr(&self, arena: &ProfileArena) -> String {
        let mut stack: Vec<String> = Vec::with_capacity(self.nodes.len());
        for n in &self.nodes {
            match *n {
                PatNode::Hole(h) => stack.push(format!("#{h}")),
                PatNode::Core {
                    tag,
                    child_len,
                    payload_a,
                    payload_b,
                    ..
                } => {
                    let cl = child_len as usize;
                    let start = stack.len().saturating_sub(cl);
                    let ch: Vec<String> = stack.drain(start..).collect();
                    let s = match tag {
                        0 => format!("BV({payload_a})"),
                        1 => format!("FV({payload_a})"),
                        2 => format!("Sort({payload_a})"),
                        3 => format!("C({})", arena.const_name(ConstId(payload_a))),
                        4 => format!("App({},{})", ch[0], ch[1]),
                        5 => format!("Lam{payload_a}({},{})", ch[0], ch[1]),
                        6 => format!("Pi{payload_a}({},{})", ch[0], ch[1]),
                        7 => format!("Let({},{},{})", ch[0], ch[1], ch[2]),
                        8 => format!(
                            "Proj({}.{payload_b},{})",
                            arena.const_name(ConstId(payload_a)),
                            ch[0]
                        ),
                        9 => {
                            let v = (payload_a as u64) | ((payload_b as u64) << 32);
                            format!("Nat({v})")
                        }
                        10 => format!("Str({payload_a})"),
                        11 => format!("BigNat({payload_a})"),
                        _ => format!("Op{tag}"),
                    };
                    stack.push(s);
                }
            }
        }
        stack.pop().unwrap_or_else(|| String::from("?"))
    }
}

/// Universal 25-line functor expander: reconstructs the exact core `ExprId` for ANY `GrammarRule`.
/// Soundness property enforced on every witness: `expand_grammar(arena, rule, holes) == orig_root`.
pub fn expand_grammar(arena: &mut ProfileArena, rule: &GrammarRule, holes: &[ExprId]) -> ExprId {
    let mut stack = [ExprId(0); MAX_PAT_NODES + MAX_GRAMMAR_HOLES];
    let mut sp = 0usize;
    for node in &rule.nodes {
        match *node {
            PatNode::Hole(h) => {
                stack[sp] = holes[h as usize];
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
                debug_assert!(sp >= cl);
                let base = sp - cl;
                let id = match tag {
                    0 => arena.mk_bvar(payload_a),
                    1 => arena.mk_fvar(payload_a),
                    2 => arena.mk_sort(payload_a),
                    3 => arena.mk_const(ConstId(payload_a), payload_b, payload_c),
                    4 => arena.mk_app(stack[base], stack[base + 1]),
                    5 => arena.mk_binder(ExprTag::Lam, stack[base], stack[base + 1], payload_a),
                    6 => arena.mk_binder(ExprTag::Pi, stack[base], stack[base + 1], payload_a),
                    7 => arena.mk_let(stack[base], stack[base + 1], stack[base + 2]),
                    8 => arena.mk_proj(ConstId(payload_a), payload_b, stack[base]),
                    9 => arena.mk_lit_nat((payload_a as u64) | ((payload_b as u64) << 32)),
                    10 => arena.mk_lit_str(payload_a),
                    11 => arena.mk_lit_bignat(payload_a),
                    _ => unreachable!("invalid ExprTag {tag} in GrammarRule"),
                };
                sp = base;
                stack[sp] = id;
                sp += 1;
            }
        }
    }
    debug_assert_eq!(sp, 1);
    stack[0]
}

#[derive(Clone, Debug)]
pub struct CertifiedGrammarRule {
    pub rule: GrammarRule,
    pub display_name: String,
    pub non_overlapping_hits: u64,
    pub certified_witnesses: u64,
    pub gross_bytes_saved: u64,
    pub description_bytes: u32,
    pub net_mdl_bytes: i64,
}

#[derive(Clone, Debug)]
pub struct DagRepairReport {
    pub total_nodes: usize,
    pub baseline_wire_bytes: u64,
    pub compressed_wire_bytes: u64,
    pub total_description_bytes: u64,
    pub total_net_mdl_saved: i64,
    pub rules: Vec<CertifiedGrammarRule>,
}

/// Extracts the canonical single-node `PatNode::Core` (with fixed non-child payloads) from `ExprNode`.
#[inline]
fn core_pat_from_node(n: &ExprNode) -> PatNode {
    match n.tag {
        0 | 1 | 2 | 10 | 11 => PatNode::Core {
            tag: n.tag,
            child_len: 0,
            payload_a: n.a,
            payload_b: 0,
            payload_c: 0,
        },
        3 => PatNode::Core {
            tag: 3,
            child_len: 0,
            payload_a: n.a,
            payload_b: n.b,
            payload_c: n.c,
        },
        4 => PatNode::Core {
            tag: 4,
            child_len: 2,
            payload_a: 0,
            payload_b: 0,
            payload_c: 0,
        },
        5 | 6 => PatNode::Core {
            tag: n.tag,
            child_len: 2,
            payload_a: n.c, // binder_info
            payload_b: 0,
            payload_c: 0,
        },
        7 => PatNode::Core {
            tag: 7,
            child_len: 3,
            payload_a: 0,
            payload_b: 0,
            payload_c: 0,
        },
        8 => PatNode::Core {
            tag: 8,
            child_len: 1,
            payload_a: n.a, // struct_const_id
            payload_b: n.b, // proj_idx
            payload_c: 0,
        },
        9 => PatNode::Core {
            tag: 9,
            child_len: 0,
            payload_a: n.a,
            payload_b: n.b,
            payload_c: 0,
        },
        _ => PatNode::Core {
            tag: n.tag,
            child_len: 0,
            payload_a: 0,
            payload_b: 0,
            payload_c: 0,
        },
    }
}

/// Composes `parent` and `child` by substituting `child` into `parent`'s `slot`-th hole,
/// renumbering all resulting holes `0..new_hole_count` in canonical post-order.
fn compose_grammar_rules(parent: &GrammarRule, slot: u8, child: &GrammarRule) -> GrammarRule {
    let mut out_nodes = Vec::with_capacity(parent.nodes.len() + child.nodes.len() - 1);
    let mut next_hole = 0u8;
    for &pn in &parent.nodes {
        match pn {
            PatNode::Hole(h) if h == slot => {
                for &cn in &child.nodes {
                    match cn {
                        PatNode::Hole(_) => {
                            out_nodes.push(PatNode::Hole(next_hole));
                            next_hole += 1;
                        }
                        core => out_nodes.push(core),
                    }
                }
            }
            PatNode::Hole(_) => {
                out_nodes.push(PatNode::Hole(next_hole));
                next_hole += 1;
            }
            core => out_nodes.push(core),
        }
    }
    GrammarRule {
        nodes: out_nodes,
        hole_count: next_hole,
    }
}

#[derive(Clone)]
struct SymEntry {
    rule: GrammarRule,
    wire_bytes: u32,
}

#[inline]
fn pack_digram_key(parent_sym: u32, slot: u8, child_sym: u32) -> u64 {
    ((parent_sym as u64) << 36) | ((slot as u64) << 32) | (child_sym as u64)
}

#[inline]
fn unpack_digram_key(k: u64) -> (u32, u8, u32) {
    let parent_sym = (k >> 36) as u32;
    let slot = ((k >> 32) & 0xf) as u8;
    let child_sym = (k & 0xffff_ffff) as u32;
    (parent_sym, slot, child_sym)
}

/// Discovers arbitrary rooted-pattern DAG functors via iterative bottom-up **DAG Re-Pair**
/// with exact `refcount == 1` interior-node ownership and mechanical round-trip certification
/// (`expand_grammar(arena, &rule, &holes) == root`) on 100% of contracted witnesses.
///
/// Stops automatically at the MDL knee when no further contraction reduces total description
/// length (`wire_bytes + rule_table_bytes`).
pub fn mine_and_certify_dag_repair(
    arena: &mut ProfileArena,
    roots: &[ExprId],
    max_rules: usize,
) -> DagRepairReport {
    let n = arena.nodes.len();
    let rc = arena.compute_refcounts(roots);
    let baseline_wire_bytes: u64 = arena
        .nodes
        .iter()
        .map(|node| ExprTag::wire_bytes(node.tag) as u64)
        .sum();

    if n == 0 || max_rules == 0 {
        return DagRepairReport {
            total_nodes: n,
            baseline_wire_bytes,
            compressed_wire_bytes: baseline_wire_bytes,
            total_description_bytes: 0,
            total_net_mdl_saved: 0,
            rules: Vec::new(),
        };
    }

    // Intern all distinct core single-node symbols appearing in the arena.
    let mut core_sym_map: HashMap<PatNode, u32> = HashMap::new();
    let mut syms: Vec<SymEntry> = Vec::new();
    let mut node_sym: Vec<u32> = Vec::with_capacity(n);

    for node in &arena.nodes {
        let pat = core_pat_from_node(node);
        let sid = *core_sym_map.entry(pat).or_insert_with(|| {
            let id = syms.len() as u32;
            let cl = match pat {
                PatNode::Core { child_len, .. } => child_len,
                PatNode::Hole(_) => 0,
            };
            let mut pat_nodes = Vec::with_capacity(cl as usize + 1);
            for h in 0..cl {
                pat_nodes.push(PatNode::Hole(h));
            }
            pat_nodes.push(pat);
            syms.push(SymEntry {
                rule: GrammarRule {
                    nodes: pat_nodes,
                    hole_count: cl,
                },
                wire_bytes: ExprTag::wire_bytes(node.tag),
            });
            id
        });
        node_sym.push(sid);
    }

    // Virtual contracted DAG state:
    // - `absorbed[u]` is true once `u` has been folded into its unique parent (`rc[u] == 1`).
    // - `custom_holes[u]` is `(u32::MAX, 0)` while `u` is still a core node (children come
    //   directly from `arena.nodes[u]` with zero memory overhead), and switches to a span in
    //   `hole_pool` once `u` is contracted into a multi-node `GrammarRule`.
    let mut absorbed = vec![false; n];
    let mut custom_holes: Vec<(u32, u8)> = vec![(u32::MAX, 0); n];
    let mut hole_pool: Vec<ExprId> = Vec::new();

    let mut rules_out: Vec<CertifiedGrammarRule> = Vec::new();
    let mut total_gross_saved: u64 = 0;
    let mut total_desc_bytes: u64 = 0;

    // Reusable buffers across rounds.
    let mut freq: HashMap<u64, u32> = HashMap::new();
    let mut trial_stamp: Vec<u32> = vec![0; n];
    let mut cur_stamp: u32 = 0;

    for _round in 0..max_rules {
        freq.clear();

        // Pass 1: Count every contractible edge `(u, slot -> v)` where `rc[v] == 1`.
        let mut ch_buf = [ExprId(0); MAX_GRAMMAR_HOLES];
        for u in 0..n {
            if absorbed[u] {
                continue;
            }
            let psym = node_sym[u];
            let p_entry = &syms[psym as usize];
            let p_arity = p_entry.rule.hole_count as usize;
            if p_arity == 0 {
                continue;
            }
            let (hoff, hlen) = custom_holes[u];
            let children: &[ExprId] = if hoff == u32::MAX {
                let mut raw = [ExprId(0); 3];
                let k = arena.nodes[u].children(&mut raw);
                ch_buf[..k].copy_from_slice(&raw[..k]);
                &ch_buf[..k]
            } else {
                &hole_pool[hoff as usize..hoff as usize + hlen as usize]
            };

            let p_nodes_len = p_entry.rule.nodes.len();
            for (slot, &child_id) in children.iter().enumerate() {
                let v = child_id.0 as usize;
                if rc[v] != 1 || absorbed[v] {
                    continue;
                }
                let csym = node_sym[v];
                let c_entry = &syms[csym as usize];
                let new_holes = p_arity - 1 + c_entry.rule.hole_count as usize;
                let new_pat_len = p_nodes_len + c_entry.rule.nodes.len() - 1;
                if new_holes > MAX_GRAMMAR_HOLES || new_pat_len > MAX_PAT_NODES {
                    continue;
                }
                let key = pack_digram_key(psym, slot as u8, csym);
                *freq.entry(key).or_insert(0) += 1;
            }
        }

        if freq.is_empty() {
            break;
        }

        // Rank candidates by upper-bound MDL net byte savings.
        let mut ranked: Vec<(i64, u64, i64, u32)> = Vec::new();
        for (&key, &count) in &freq {
            if count < 2 {
                continue;
            }
            let (psym, _slot, csym) = unpack_digram_key(key);
            let p_e = &syms[psym as usize];
            let c_e = &syms[csym as usize];
            let new_holes = (p_e.rule.hole_count as u32) - 1 + (c_e.rule.hole_count as u32);
            let new_wire = 1 + new_holes * 4;
            let delta = (p_e.wire_bytes as i64 + c_e.wire_bytes as i64) - (new_wire as i64);
            if delta <= 0 {
                continue;
            }
            let new_pat_len = (p_e.rule.nodes.len() + c_e.rule.nodes.len() - 1) as u32;
            let desc_bytes = 2 + new_pat_len * 4;
            let upper_net = (count as i64) * delta - (desc_bytes as i64);
            if upper_net > 0 {
                ranked.push((upper_net, key, delta, desc_bytes));
            }
        }

        if ranked.is_empty() {
            break;
        }
        ranked.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));

        // Evaluate exact non-overlapping hits on the top 12 candidates (handles self-overlapping chains!).
        let top_k = ranked.len().min(12);
        let mut best: Option<(i64, u64, u64, i64, u32)> = None; // (net, key, exact_hits, delta, desc)
        for &(_upper, key, delta, desc_bytes) in &ranked[..top_k] {
            let (target_psym, target_slot, target_csym) = unpack_digram_key(key);
            cur_stamp = cur_stamp.wrapping_add(1);
            if cur_stamp == 0 {
                trial_stamp.fill(0);
                cur_stamp = 1;
            }
            let mut exact_hits = 0u64;
            let slot_idx = target_slot as usize;

            // Bottom-up topological scan (`u = 0..n`, since hash-consed children always have `v < u`):
            for u in 0..n {
                if absorbed[u] || node_sym[u] != target_psym || trial_stamp[u] == cur_stamp {
                    continue;
                }
                let child_id = {
                    let (hoff, _hlen) = custom_holes[u];
                    if hoff == u32::MAX {
                        let mut raw = [ExprId(0); 3];
                        let k = arena.nodes[u].children(&mut raw);
                        if slot_idx >= k {
                            continue;
                        }
                        raw[slot_idx]
                    } else {
                        hole_pool[hoff as usize + slot_idx]
                    }
                };
                let v = child_id.0 as usize;
                if rc[v] != 1 || absorbed[v] || node_sym[v] != target_csym || trial_stamp[v] == cur_stamp {
                    continue;
                }
                trial_stamp[u] = cur_stamp;
                trial_stamp[v] = cur_stamp;
                exact_hits += 1;
            }

            let net = (exact_hits as i64) * delta - (desc_bytes as i64);
            if net > 0 && best.is_none_or(|b| net > b.0) {
                best = Some((net, key, exact_hits, delta, desc_bytes));
            }
        }

        let Some((best_net, best_key, expected_hits, delta, desc_bytes)) = best else {
            break;
        };

        let (psym, slot, csym) = unpack_digram_key(best_key);
        let composed = compose_grammar_rules(&syms[psym as usize].rule, slot, &syms[csym as usize].rule);
        let new_wire = composed.wire_bytes();
        let new_sym_id = syms.len() as u32;
        syms.push(SymEntry {
            rule: composed.clone(),
            wire_bytes: new_wire,
        });

        // Pass 2: Apply non-overlapping contraction bottom-up AND mechanically certify
        // `expand_grammar(arena, &composed, &new_holes) == ExprId(u)` on EVERY witness!
        let mut applied_hits = 0u64;
        let mut certified_witnesses = 0u64;
        let slot_idx = slot as usize;
        let mut p_holes_tmp = [ExprId(0); MAX_GRAMMAR_HOLES];
        let mut c_holes_tmp = [ExprId(0); MAX_GRAMMAR_HOLES];
        let mut merged_tmp = [ExprId(0); MAX_GRAMMAR_HOLES];

        for u in 0..n {
            if absorbed[u] || node_sym[u] != psym {
                continue;
            }
            let p_len = {
                let (hoff, hlen) = custom_holes[u];
                if hoff == u32::MAX {
                    let mut raw = [ExprId(0); 3];
                    let k = arena.nodes[u].children(&mut raw);
                    p_holes_tmp[..k].copy_from_slice(&raw[..k]);
                    k
                } else {
                    let len = hlen as usize;
                    p_holes_tmp[..len]
                        .copy_from_slice(&hole_pool[hoff as usize..hoff as usize + len]);
                    len
                }
            };
            if slot_idx >= p_len {
                continue;
            }
            let v = p_holes_tmp[slot_idx].0 as usize;
            if rc[v] != 1 || absorbed[v] || node_sym[v] != csym {
                continue;
            }
            let c_len = {
                let (hoff, hlen) = custom_holes[v];
                if hoff == u32::MAX {
                    let mut raw = [ExprId(0); 3];
                    let k = arena.nodes[v].children(&mut raw);
                    c_holes_tmp[..k].copy_from_slice(&raw[..k]);
                    k
                } else {
                    let len = hlen as usize;
                    c_holes_tmp[..len]
                        .copy_from_slice(&hole_pool[hoff as usize..hoff as usize + len]);
                    len
                }
            };

            let mut mlen = 0usize;
            for (i, &ph) in p_holes_tmp.iter().enumerate().take(p_len) {
                if i == slot_idx {
                    merged_tmp[mlen..mlen + c_len].copy_from_slice(&c_holes_tmp[..c_len]);
                    mlen += c_len;
                } else {
                    merged_tmp[mlen] = ph;
                    mlen += 1;
                }
            }

            // Mechanical functorial soundness certification: `expand(match(e)) == e`!
            let reconstructed = expand_grammar(arena, &composed, &merged_tmp[..mlen]);
            assert_eq!(
                reconstructed,
                ExprId(u as u32),
                "DAG Re-Pair functor soundness violation at node #{u}"
            );
            certified_witnesses += 1;
            applied_hits += 1;

            // Commit contraction in virtual DAG.
            absorbed[v] = true;
            node_sym[u] = new_sym_id;
            let pool_off = hole_pool.len() as u32;
            hole_pool.extend_from_slice(&merged_tmp[..mlen]);
            custom_holes[u] = (pool_off, mlen as u8);
        }

        debug_assert_eq!(applied_hits, expected_hits);
        let gross_saved = applied_hits * (delta as u64);
        total_gross_saved += gross_saved;
        total_desc_bytes += desc_bytes as u64;
        let display_name = composed.format_expr(arena);
        rules_out.push(CertifiedGrammarRule {
            rule: composed,
            display_name,
            non_overlapping_hits: applied_hits,
            certified_witnesses,
            gross_bytes_saved: gross_saved,
            description_bytes: desc_bytes,
            net_mdl_bytes: best_net,
        });
    }

    let compressed_wire_bytes = baseline_wire_bytes.saturating_sub(total_gross_saved);
    let total_net_mdl_saved = (total_gross_saved as i64) - (total_desc_bytes as i64);

    DagRepairReport {
        total_nodes: n,
        baseline_wire_bytes,
        compressed_wire_bytes,
        total_description_bytes: total_desc_bytes,
        total_net_mdl_saved,
        rules: rules_out,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dag_repair_discovers_multi_round_spines_respects_refcounts_and_certifies_roundtrip() {
        let mut a = ProfileArena::new();
        let f_id = a.add_const_name("F");
        let shared_c = a.mk_const(f_id, 0, 0);
        let mut roots = Vec::new();

        // Build 120 distinct 4-arg spines `(((F x0) x1) x2) x3` where `F` is shared (rc > 1),
        // while intermediate `App` nodes have `rc == 1` -> DAG Re-Pair MUST discover generic
        // `App(App(..))` multi-node rules WITHOUT absorbing shared `F`, and certify 100% roundtrip!
        for i in 0u32..120 {
            let a0 = a.mk_lit_nat(i as u64);
            let a1 = a.mk_lit_nat((i + 1000) as u64);
            let a2 = a.mk_lit_nat((i + 2000) as u64);
            let a3 = a.mk_lit_nat((i + 3000) as u64);
            let e1 = a.mk_app(shared_c, a0);
            let e2 = a.mk_app(e1, a1);
            let e3 = a.mk_app(e2, a2);
            let e4 = a.mk_app(e3, a3);
            roots.push(e4);
        }

        let nodes_before = a.nodes.len();
        let rep = mine_and_certify_dag_repair(&mut a, &roots, 8);
        assert_eq!(
            a.nodes.len(),
            nodes_before,
            "round-trip certification must never intern new arena nodes"
        );
        assert!(
            !rep.rules.is_empty(),
            "DAG Re-Pair must discover multi-node App spines automatically"
        );
        assert!(rep.total_net_mdl_saved > 0);
        // Must have composed beyond 2 nodes into a 3+ node rule in Round 2+.
        assert!(
            rep.rules.iter().any(|r| r.rule.core_node_count() >= 3),
            "multi-round DAG Re-Pair should compose into >=3-node spines; got {:?}",
            rep.rules.iter().map(|r| &r.display_name).collect::<Vec<_>>()
        );
        for r in &rep.rules {
            assert_eq!(r.non_overlapping_hits, r.certified_witnesses);
            assert!(r.net_mdl_bytes > 0);
        }
    }
}
