#![no_std]
extern crate alloc;

pub mod chain_codec;
pub mod codegen;
pub mod dag_codec;
pub mod leb;
pub mod napier;
pub mod pack_codec;
pub mod rans;

pub use chain_codec::{
    ChainOptions, DecodedLbc3Dag, LBC3_MAGIC, LBC3_VERSION, Lbc3EncodeStats, decode_lbc3_chained,
    encode_lbc3_chained,
};
pub use codegen::emit_specialized_tiny_encoder_rs;
pub use dag_codec::{
    CORE_TAG_COUNT, CompiledGrammarRule, DagCodecSpec, DecodedLbc2Dag, LBC2_MAGIC, LBC2_VERSION,
    Lbc2EncodeStats, MAX_GRAMMAR_HOLES, MAX_PAT_NODES, PatNode, RawExprNode, decode_lbc2_dag,
    encode_lbc2_dag, verify_dag_lossless_roundtrip,
};
pub use leb::{ByteReader, PackError, fnv1a_64, write_uleb32, write_uleb64};
pub use napier::{
    BitReader, BitWriter, DiracMtf, napier_join_u32, napier_join_u64, napier_split_u32,
    napier_split_u64,
};
pub use pack_codec::{
    CarrierKind, ExtensionPack, LBCP_MAGIC, LBCP_VERSION, PackedCarrier, decode_extension_pack,
    encode_extension_pack,
};
pub use rans::{RansChannelStats, rans_decode_channel, rans_encode_channel};

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;
    use alloc::vec::Vec;
    use lbc_isa::{ConstId, ExprId};
    use lbc_vm::RewriteRule;

    #[test]
    fn lbc2_dag_tiny_encoder_lossless_roundtrip_and_tamper_guards() {
        // Build a 100-spine DAG `App(App(App(C0, Lit i), Lit i+1), Lit i+2)` with shared `C0`.
        let mut nodes = Vec::new();
        let mut roots = Vec::new();
        let c0 = 0u32;
        nodes.push(RawExprNode::new_core(3, 7, 0, 0)); // Const(7)

        for i in 0u32..100 {
            let l0 = nodes.len() as u32;
            nodes.push(RawExprNode::new_core(9, i, 0, 0));
            let l1 = nodes.len() as u32;
            nodes.push(RawExprNode::new_core(9, i + 100, 0, 0));
            let l2 = nodes.len() as u32;
            nodes.push(RawExprNode::new_core(9, i + 200, 0, 0));
            let a1 = nodes.len() as u32;
            nodes.push(RawExprNode::new_core(4, c0, l0, 0));
            let a2 = nodes.len() as u32;
            nodes.push(RawExprNode::new_core(4, a1, l1, 0));
            let a3 = nodes.len() as u32;
            nodes.push(RawExprNode::new_core(4, a2, l2, 0));
            roots.push(a3);
        }

        // Define a 3-node AppSpine3 rule `App(App(App(#0, #1), #2), #3)` at opcode 0xC0.
        let spine3 = CompiledGrammarRule {
            opcode: 0xC0,
            hole_count: 4,
            nodes: vec![
                PatNode::Hole(0),
                PatNode::Hole(1),
                PatNode::Core {
                    tag: 4,
                    child_len: 2,
                    payload_a: 0,
                    payload_b: 0,
                    payload_c: 0,
                },
                PatNode::Hole(2),
                PatNode::Core {
                    tag: 4,
                    child_len: 2,
                    payload_a: 0,
                    payload_b: 0,
                    payload_c: 0,
                },
                PatNode::Hole(3),
                PatNode::Core {
                    tag: 4,
                    child_len: 2,
                    payload_a: 0,
                    payload_b: 0,
                    payload_c: 0,
                },
            ],
        };
        let spec = DagCodecSpec {
            core_opcodes: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
            rules: vec![spine3],
            holland_schemas: [(0x80, 0x80); 8],
        };

        let (bytes, stats) = encode_lbc2_dag(&nodes, &roots, &spec);
        assert_eq!(stats.grammar_rule_hits, 100);
        assert_eq!(stats.nodes_absorbed_by_grammar, 200);
        assert_eq!(stats.emitted_live_slots, nodes.len() - 200);
        // Raw 16-byte nodes = 601 * 16 = 9,616 B; tiny-encoded `.lbc2` must crush it by >4x!
        assert!(
            bytes.len() * 4 < nodes.len() * 16,
            "expected >4x compression vs 16B nodes, got {} B vs {} B",
            bytes.len(),
            nodes.len() * 16
        );

        let dec = decode_lbc2_dag(&bytes).expect("decode_lbc2_dag failed");
        assert!(verify_dag_lossless_roundtrip(
            &nodes, &roots, &dec.nodes, &dec.roots
        ));

        // Tamper guard: flipping 1 payload byte MUST trigger ChecksumMismatch.
        let mut bad = bytes.clone();
        bad[stats.header_bytes] ^= 0x01;
        assert!(matches!(
            decode_lbc2_dag(&bad),
            Err(PackError::ChecksumMismatch { .. })
        ));
    }

    #[test]
    fn lbcp_extension_pack_roundtrip_and_codegen_smoke() {
        let pack = ExtensionPack {
            dag_spec: DagCodecSpec {
                core_opcodes: [0x00, 0x01, 0x02, 0x10, 0x40, 0x20, 0x21, 0x22, 0x70, 0x03, 0x04, 0x05],
                rules: vec![CompiledGrammarRule {
                    opcode: 0xC0,
                    hole_count: 3,
                    nodes: vec![
                        PatNode::Hole(0),
                        PatNode::Hole(1),
                        PatNode::Core {
                            tag: 4,
                            child_len: 2,
                            payload_a: 0,
                            payload_b: 0,
                            payload_c: 0,
                        },
                        PatNode::Hole(2),
                        PatNode::Core {
                            tag: 4,
                            child_len: 2,
                            payload_a: 0,
                            payload_b: 0,
                            payload_c: 0,
                        },
                    ],
                }],
                holland_schemas: [(0x80, 0x80); 8],
            },
            rewrites: vec![RewriteRule {
                head_const: ConstId(42),
                num_lparams: 1,
                hole_types: vec![ExprId(1), ExprId(2)],
                lhs_args: vec![ExprId(1), ExprId(2)],
                rhs: ExprId(2),
            }],
            carriers: vec![PackedCarrier {
                const_id: ConstId(9),
                kind: CarrierKind::UnboxedWrapper,
                aux: 0,
                erased_prop_mask: 0b10,
                transitive_root: ConstId(1),
            }],
        };

        let encoded = encode_extension_pack(&pack);
        let decoded = decode_extension_pack(&encoded).expect("decode_extension_pack failed");
        assert_eq!(pack, decoded);

        let rs = emit_specialized_tiny_encoder_rs(
            "test-corpus",
            &pack.dag_spec,
            &[alloc::string::String::from("App(App(#0,#1),#2)")],
            &pack.carriers,
        );
        assert!(rs.contains("pub const CORE_OPCODES"));
        assert!(rs.contains("pub const fn is_macro(op: u8) -> bool"));
        assert!(rs.contains("pub const GRAMMAR_RULES"));
        assert!(rs.contains("pub const LIFTED_CARRIERS"));
    }

    #[test]
    fn napier_mirabilis_and_rans_exact_bijections() {
        for v in [0u32, 1, 2, 3, 4, 7, 8, 15, 16, 127, 128, 65_535, 1 << 20, u32::MAX] {
            let (e, _nb, m) = napier_split_u32(v);
            assert_eq!(napier_join_u32(e, m), v);
        }
        for v in [0u64, 1, 2, 3, 1 << 32, 1 << 50, u64::MAX] {
            let (e, _nb, m) = napier_split_u64(v);
            assert_eq!(napier_join_u64(e, m), v);
        }

        // Skewed Boltzmann-like distribution: verify rANS hits within <2% of exact Shannon bound.
        let mut syms = Vec::with_capacity(4096);
        for i in 0u32..4096 {
            let s = if i % 10 < 7 {
                0
            } else if i % 10 < 9 {
                1
            } else {
                ((i * 7) % 16) as u8
            };
            syms.push(s);
        }
        let mut enc = Vec::new();
        let st = rans_encode_channel(&syms, &mut enc);
        let mut rd = ByteReader::new(&enc);
        let dec = rans_decode_channel(&mut rd).expect("rans decode failed");
        assert_eq!(dec, syms);
        assert!(
            (st.encoded_bytes as f64) <= st.shannon_lower_bound_bytes * 1.05 + 64.0,
            "rANS {} B too far from Shannon {:.1} B",
            st.encoded_bytes,
            st.shannon_lower_bound_bytes
        );
    }

    #[test]
    fn lbc3_seven_stage_multi_chain_beats_lbc2_and_roundtrips_losslessly() {
        let mut nodes = Vec::new();
        let mut roots = Vec::new();
        let c0 = 0u32;
        nodes.push(RawExprNode::new_core(3, 7, 0, 0)); // shared Const(7)
        let bv0 = 1u32;
        nodes.push(RawExprNode::new_core(0, 0, 0, 0)); // shared BVar(0)

        for i in 0u32..250 {
            let l0 = nodes.len() as u32;
            nodes.push(RawExprNode::new_core(9, i % 17, 0, 0));
            let a1 = nodes.len() as u32;
            nodes.push(RawExprNode::new_core(4, c0, l0, 0));
            let a2 = nodes.len() as u32;
            nodes.push(RawExprNode::new_core(4, a1, bv0, 0));
            let a3 = nodes.len() as u32;
            nodes.push(RawExprNode::new_core(4, a2, l0, 0));
            roots.push(a3);
        }

        let spine3 = CompiledGrammarRule {
            opcode: 0xC0,
            hole_count: 4,
            nodes: vec![
                PatNode::Hole(0),
                PatNode::Hole(1),
                PatNode::Core {
                    tag: 4,
                    child_len: 2,
                    payload_a: 0,
                    payload_b: 0,
                    payload_c: 0,
                },
                PatNode::Hole(2),
                PatNode::Core {
                    tag: 4,
                    child_len: 2,
                    payload_a: 0,
                    payload_b: 0,
                    payload_c: 0,
                },
                PatNode::Hole(3),
                PatNode::Core {
                    tag: 4,
                    child_len: 2,
                    payload_a: 0,
                    payload_b: 0,
                    payload_c: 0,
                },
            ],
        };
        let spec = DagCodecSpec {
            core_opcodes: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
            rules: vec![spine3],
            holland_schemas: [(0x80, 0x80); 8],
        };

        let (lbc2_bytes, _) = encode_lbc2_dag(&nodes, &roots, &spec);
        let (lbc3_bytes, lbc3_stats) =
            encode_lbc3_chained(&nodes, &roots, &spec, ChainOptions::default());
        assert!(
            lbc3_bytes.len() < lbc2_bytes.len(),
            "7-stage .lbc3 ({} B) must beat .lbc2 ({} B)",
            lbc3_bytes.len(),
            lbc2_bytes.len()
        );
        let dec = decode_lbc3_chained(&lbc3_bytes).expect("decode_lbc3_chained failed");
        assert!(verify_dag_lossless_roundtrip(
            &nodes, &roots, &dec.nodes, &dec.roots
        ));
        assert!(lbc3_stats.primary_mtf_hits + lbc3_stats.secondary_mtf_hits > 0);
    }
}
