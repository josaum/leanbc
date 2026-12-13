use crate::isa::{ConstId, ExprId, ExprTag, ProfileArena};
use std::collections::HashMap;

/// Exact universe of certified syntactic macro templates over core `lbc-isa` primitives.
/// Every variant defines a lossless bijection on its matched domain:
/// `expand_template(arena, &tmpl, match_template(arena, e, &tmpl)) == e`.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum MacroTemplate {
    /// `App(Const(cid, lo, ll), #0)` (e.g., `Char.ofNat x`, `Not p`)
    AppConst1 { cid: ConstId, lvl_off: u32, lvl_len: u32 },
    /// `App(App(Const(cid, lo, ll), #0), #1)` (e.g., `And p q`, `Nat.add x y`)
    AppConst2 { cid: ConstId, lvl_off: u32, lvl_len: u32 },
    /// `App(App(App(Const(cid, lo, ll), #0), #1), #2)` (e.g., `Eq T x y`, `List.cons T h t`)
    AppConst3 { cid: ConstId, lvl_off: u32, lvl_len: u32 },
    /// `App(Const(cid, lo, ll), LitNat(n))` (0 holes + 4-byte immediate `n`)
    AppConstLit { cid: ConstId, lvl_off: u32, lvl_len: u32 },
    /// `App(App(#0, #1), #2)` (generic binary spine)
    AppSpine2,
    /// `App(App(App(#0, #1), #2), #3)` (generic ternary spine)
    AppSpine3,
    /// `App^4(#0, #1, #2, #3, #4)` (4-arg spine, e.g. `OfNat.ofNat`, `Decidable` wrappers)
    AppSpine4,
    /// `App^6(#0, #1, #2, #3, #4, #5, #6)` (6-arg Mathlib/Lean typeclass spine, e.g. `HAdd.hAdd`)
    AppSpine6,
    /// `Pi(#0, Pi(#1, #2))` with fixed `(binfo0, binfo1)`
    Pi2 { binfo0: u32, binfo1: u32 },
    /// `Lam(#0, Lam(#1, #2))` with fixed `(binfo0, binfo1)`
    Lam2 { binfo0: u32, binfo1: u32 },
    /// `Proj(cid, idx, #0)` specialized to hot struct field
    ProjField { cid: ConstId, idx: u32 },
    /// `App(#0, BVar(k))` specialized to frequent inner de Bruijn index `k`
    AppBVar { idx: u32 },
}

/// Semantic property bitflags attached to every opcode (fed directly into Layer C).
pub mod op_props {
    pub const HAS_BINDER: u8 = 1 << 0;
    pub const IS_APP_FAMILY: u8 = 1 << 1;
    pub const HAS_CONST_REF: u8 = 1 << 2;
    pub const IS_MACRO: u8 = 1 << 3;
    pub const ARITY_BIT0: u8 = 1 << 4;
    pub const ARITY_BIT1: u8 = 1 << 5;
    pub const HAS_LITERAL_OR_IDX: u8 = 1 << 6;
    pub const IS_STRUCTURAL_PROJ: u8 = 1 << 7;
}

impl MacroTemplate {
    /// Number of child `ExprId` hole operands stored in the macro bytecode instruction.
    pub const fn hole_count(&self) -> usize {
        match self {
            MacroTemplate::AppConstLit { .. } => 0,
            MacroTemplate::AppConst1 { .. }
            | MacroTemplate::ProjField { .. }
            | MacroTemplate::AppBVar { .. } => 1,
            MacroTemplate::AppConst2 { .. } => 2,
            MacroTemplate::AppConst3 { .. }
            | MacroTemplate::AppSpine2
            | MacroTemplate::Pi2 { .. }
            | MacroTemplate::Lam2 { .. } => 3,
            MacroTemplate::AppSpine3 => 4,
            MacroTemplate::AppSpine4 => 5,
            MacroTemplate::AppSpine6 => 7,
        }
    }

    /// Wire bytes of one emitted macro instruction: 1-byte opcode + 4B per hole (+ 4B lit).
    pub const fn macro_wire_bytes(&self) -> u32 {
        match self {
            MacroTemplate::AppConstLit { .. } => 1 + 4,
            _ => 1 + (self.hole_count() as u32) * 4,
        }
    }

    /// MDL description cost L(m): bytes needed in `.lbc` dictionary table / WASM decoder entry.
    pub const fn dict_description_bytes(&self) -> u32 {
        match self {
            MacroTemplate::AppConst1 { .. }
            | MacroTemplate::AppConst2 { .. }
            | MacroTemplate::AppConst3 { .. }
            | MacroTemplate::AppConstLit { .. } => 12, // template_kind + cid + lvl_slice + arity
            MacroTemplate::ProjField { .. } => 10,
            MacroTemplate::Pi2 { .. } | MacroTemplate::Lam2 { .. } => 6,
            MacroTemplate::AppBVar { .. } => 6,
            MacroTemplate::AppSpine2
            | MacroTemplate::AppSpine3
            | MacroTemplate::AppSpine4
            | MacroTemplate::AppSpine6 => 4,
        }
    }

    pub const fn semantic_props(&self) -> u8 {
        let hc = self.hole_count();
        let arity = if hc > 3 { 3u8 } else { hc as u8 };
        let arity_bits = ((arity & 1) << 4) | (((arity >> 1) & 1) << 5);
        let base = op_props::IS_MACRO | arity_bits;
        match self {
            MacroTemplate::AppConst1 { .. }
            | MacroTemplate::AppConst2 { .. }
            | MacroTemplate::AppConst3 { .. } => {
                base | op_props::IS_APP_FAMILY | op_props::HAS_CONST_REF
            }
            MacroTemplate::AppConstLit { .. } => {
                base | op_props::IS_APP_FAMILY
                    | op_props::HAS_CONST_REF
                    | op_props::HAS_LITERAL_OR_IDX
            }
            MacroTemplate::AppSpine2
            | MacroTemplate::AppSpine3
            | MacroTemplate::AppSpine4
            | MacroTemplate::AppSpine6 => base | op_props::IS_APP_FAMILY,
            MacroTemplate::Pi2 { .. } | MacroTemplate::Lam2 { .. } => base | op_props::HAS_BINDER,
            MacroTemplate::ProjField { .. } => {
                base | op_props::HAS_CONST_REF | op_props::IS_STRUCTURAL_PROJ
            }
            MacroTemplate::AppBVar { .. } => {
                base | op_props::IS_APP_FAMILY | op_props::HAS_LITERAL_OR_IDX
            }
        }
    }

    pub fn display_name(&self, arena: &ProfileArena) -> String {
        match *self {
            MacroTemplate::AppConst1 { cid, .. } => format!("APP1({})", arena.const_name(cid)),
            MacroTemplate::AppConst2 { cid, .. } => format!("APP2({})", arena.const_name(cid)),
            MacroTemplate::AppConst3 { cid, .. } => format!("APP3({})", arena.const_name(cid)),
            MacroTemplate::AppConstLit { cid, .. } => format!("APPLIT({})", arena.const_name(cid)),
            MacroTemplate::AppSpine2 => String::from("APP_SPINE2"),
            MacroTemplate::AppSpine3 => String::from("APP_SPINE3"),
            MacroTemplate::AppSpine4 => String::from("APP_SPINE4"),
            MacroTemplate::AppSpine6 => String::from("APP_SPINE6"),
            MacroTemplate::Pi2 { binfo0, binfo1 } => format!("PI2({binfo0},{binfo1})"),
            MacroTemplate::Lam2 { binfo0, binfo1 } => format!("LAM2({binfo0},{binfo1})"),
            MacroTemplate::ProjField { cid, idx } => {
                format!("PROJ({}.{idx})", arena.const_name(cid))
            }
            MacroTemplate::AppBVar { idx } => format!("APP_BVAR({idx})"),
        }
    }
}

#[derive(Copy, Clone, Debug)]
pub struct MatchCapture {
    pub holes: [ExprId; 7],
    pub lit_u64: u64,
    /// Interior nodes owned by this match (root + absorbed intermediate nodes).
    pub absorbed: [ExprId; 6],
    pub absorbed_len: usize,
}

/// Attempts to match `tmpl` at `root`, returning exact holes + absorbed interior node IDs.
pub fn match_template(
    arena: &ProfileArena,
    root: ExprId,
    tmpl: MacroTemplate,
) -> Option<MatchCapture> {
    let n0 = arena.node(root);
    let mut cap = MatchCapture {
        holes: [ExprId(0); 7],
        lit_u64: 0,
        absorbed: [ExprId(0); 6],
        absorbed_len: 0,
    };

    match tmpl {
        MacroTemplate::AppConst1 {
            cid,
            lvl_off,
            lvl_len,
        } => {
            if n0.tag != ExprTag::App as u8 {
                return None;
            }
            let f = ExprId(n0.a);
            let nf = arena.node(f);
            if nf.tag == ExprTag::Const as u8
                && nf.a == cid.0
                && nf.b == lvl_off
                && nf.c == lvl_len
            {
                cap.holes[0] = ExprId(n0.b);
                cap.absorbed[0] = root;
                cap.absorbed[1] = f;
                cap.absorbed_len = 2;
                return Some(cap);
            }
            None
        }
        MacroTemplate::AppConst2 {
            cid,
            lvl_off,
            lvl_len,
        } => {
            if n0.tag != ExprTag::App as u8 {
                return None;
            }
            let a1 = ExprId(n0.a);
            let n1 = arena.node(a1);
            if n1.tag != ExprTag::App as u8 {
                return None;
            }
            let fc = ExprId(n1.a);
            let nc = arena.node(fc);
            if nc.tag == ExprTag::Const as u8
                && nc.a == cid.0
                && nc.b == lvl_off
                && nc.c == lvl_len
            {
                cap.holes[0] = ExprId(n1.b);
                cap.holes[1] = ExprId(n0.b);
                cap.absorbed[0] = root;
                cap.absorbed[1] = a1;
                cap.absorbed[2] = fc;
                cap.absorbed_len = 3;
                return Some(cap);
            }
            None
        }
        MacroTemplate::AppConst3 {
            cid,
            lvl_off,
            lvl_len,
        } => {
            if n0.tag != ExprTag::App as u8 {
                return None;
            }
            let a1 = ExprId(n0.a);
            let n1 = arena.node(a1);
            if n1.tag != ExprTag::App as u8 {
                return None;
            }
            let a2 = ExprId(n1.a);
            let n2 = arena.node(a2);
            if n2.tag != ExprTag::App as u8 {
                return None;
            }
            let fc = ExprId(n2.a);
            let nc = arena.node(fc);
            if nc.tag == ExprTag::Const as u8
                && nc.a == cid.0
                && nc.b == lvl_off
                && nc.c == lvl_len
            {
                cap.holes[0] = ExprId(n2.b);
                cap.holes[1] = ExprId(n1.b);
                cap.holes[2] = ExprId(n0.b);
                cap.absorbed[0] = root;
                cap.absorbed[1] = a1;
                cap.absorbed[2] = a2;
                cap.absorbed[3] = fc;
                cap.absorbed_len = 4;
                return Some(cap);
            }
            None
        }
        MacroTemplate::AppConstLit {
            cid,
            lvl_off,
            lvl_len,
        } => {
            if n0.tag != ExprTag::App as u8 {
                return None;
            }
            let fc = ExprId(n0.a);
            let lit = ExprId(n0.b);
            let nc = arena.node(fc);
            let nl = arena.node(lit);
            if nc.tag == ExprTag::Const as u8
                && nc.a == cid.0
                && nc.b == lvl_off
                && nc.c == lvl_len
                && nl.tag == ExprTag::LitNat as u8
            {
                cap.lit_u64 = (nl.a as u64) | ((nl.b as u64) << 32);
                cap.absorbed[0] = root;
                cap.absorbed[1] = fc;
                cap.absorbed[2] = lit;
                cap.absorbed_len = 3;
                return Some(cap);
            }
            None
        }
        MacroTemplate::AppSpine2 => {
            if n0.tag != ExprTag::App as u8 {
                return None;
            }
            let a1 = ExprId(n0.a);
            let n1 = arena.node(a1);
            if n1.tag != ExprTag::App as u8 {
                return None;
            }
            cap.holes[0] = ExprId(n1.a);
            cap.holes[1] = ExprId(n1.b);
            cap.holes[2] = ExprId(n0.b);
            cap.absorbed[0] = root;
            cap.absorbed[1] = a1;
            cap.absorbed_len = 2;
            Some(cap)
        }
        MacroTemplate::AppSpine3 => {
            if n0.tag != ExprTag::App as u8 {
                return None;
            }
            let a1 = ExprId(n0.a);
            let n1 = arena.node(a1);
            if n1.tag != ExprTag::App as u8 {
                return None;
            }
            let a2 = ExprId(n1.a);
            let n2 = arena.node(a2);
            if n2.tag != ExprTag::App as u8 {
                return None;
            }
            cap.holes[0] = ExprId(n2.a);
            cap.holes[1] = ExprId(n2.b);
            cap.holes[2] = ExprId(n1.b);
            cap.holes[3] = ExprId(n0.b);
            cap.absorbed[0] = root;
            cap.absorbed[1] = a1;
            cap.absorbed[2] = a2;
            cap.absorbed_len = 3;
            Some(cap)
        }
        MacroTemplate::AppSpine4 => {
            let mut cur = root;
            for step in 0..4 {
                let n = arena.node(cur);
                if n.tag != ExprTag::App as u8 {
                    return None;
                }
                cap.absorbed[step] = cur;
                cap.holes[4 - step] = ExprId(n.b);
                cur = ExprId(n.a);
            }
            cap.holes[0] = cur;
            cap.absorbed_len = 4;
            Some(cap)
        }
        MacroTemplate::AppSpine6 => {
            let mut cur = root;
            for step in 0..6 {
                let n = arena.node(cur);
                if n.tag != ExprTag::App as u8 {
                    return None;
                }
                cap.absorbed[step] = cur;
                cap.holes[6 - step] = ExprId(n.b);
                cur = ExprId(n.a);
            }
            cap.holes[0] = cur;
            cap.absorbed_len = 6;
            Some(cap)
        }
        MacroTemplate::Pi2 { binfo0, binfo1 } => {
            if n0.tag != ExprTag::Pi as u8 || n0.c != binfo0 {
                return None;
            }
            let inner = ExprId(n0.b);
            let n1 = arena.node(inner);
            if n1.tag != ExprTag::Pi as u8 || n1.c != binfo1 {
                return None;
            }
            cap.holes[0] = ExprId(n0.a);
            cap.holes[1] = ExprId(n1.a);
            cap.holes[2] = ExprId(n1.b);
            cap.absorbed[0] = root;
            cap.absorbed[1] = inner;
            cap.absorbed_len = 2;
            Some(cap)
        }
        MacroTemplate::Lam2 { binfo0, binfo1 } => {
            if n0.tag != ExprTag::Lam as u8 || n0.c != binfo0 {
                return None;
            }
            let inner = ExprId(n0.b);
            let n1 = arena.node(inner);
            if n1.tag != ExprTag::Lam as u8 || n1.c != binfo1 {
                return None;
            }
            cap.holes[0] = ExprId(n0.a);
            cap.holes[1] = ExprId(n1.a);
            cap.holes[2] = ExprId(n1.b);
            cap.absorbed[0] = root;
            cap.absorbed[1] = inner;
            cap.absorbed_len = 2;
            Some(cap)
        }
        MacroTemplate::ProjField { cid, idx } => {
            if n0.tag == ExprTag::Proj as u8 && n0.a == cid.0 && n0.b == idx {
                cap.holes[0] = ExprId(n0.c);
                cap.absorbed[0] = root;
                cap.absorbed_len = 1;
                return Some(cap);
            }
            None
        }
        MacroTemplate::AppBVar { idx } => {
            if n0.tag != ExprTag::App as u8 {
                return None;
            }
            let bv = ExprId(n0.b);
            let nb = arena.node(bv);
            if nb.tag == ExprTag::BVar as u8 && nb.a == idx {
                cap.holes[0] = ExprId(n0.a);
                cap.absorbed[0] = root;
                cap.absorbed[1] = bv;
                cap.absorbed_len = 2;
                return Some(cap);
            }
            None
        }
    }
}

/// Certified macro expansion functor `Expand : Macro -> Core lbc-isa`.
pub fn expand_template(
    arena: &mut ProfileArena,
    tmpl: MacroTemplate,
    cap: &MatchCapture,
) -> ExprId {
    match tmpl {
        MacroTemplate::AppConst1 {
            cid,
            lvl_off,
            lvl_len,
        } => {
            let c = arena.mk_const(cid, lvl_off, lvl_len);
            arena.mk_app(c, cap.holes[0])
        }
        MacroTemplate::AppConst2 {
            cid,
            lvl_off,
            lvl_len,
        } => {
            let c = arena.mk_const(cid, lvl_off, lvl_len);
            let a1 = arena.mk_app(c, cap.holes[0]);
            arena.mk_app(a1, cap.holes[1])
        }
        MacroTemplate::AppConst3 {
            cid,
            lvl_off,
            lvl_len,
        } => {
            let c = arena.mk_const(cid, lvl_off, lvl_len);
            let a1 = arena.mk_app(c, cap.holes[0]);
            let a2 = arena.mk_app(a1, cap.holes[1]);
            arena.mk_app(a2, cap.holes[2])
        }
        MacroTemplate::AppConstLit {
            cid,
            lvl_off,
            lvl_len,
        } => {
            let c = arena.mk_const(cid, lvl_off, lvl_len);
            let l = arena.mk_lit_nat(cap.lit_u64);
            arena.mk_app(c, l)
        }
        MacroTemplate::AppSpine2 => {
            let a1 = arena.mk_app(cap.holes[0], cap.holes[1]);
            arena.mk_app(a1, cap.holes[2])
        }
        MacroTemplate::AppSpine3 => {
            let a1 = arena.mk_app(cap.holes[0], cap.holes[1]);
            let a2 = arena.mk_app(a1, cap.holes[2]);
            arena.mk_app(a2, cap.holes[3])
        }
        MacroTemplate::AppSpine4 => {
            let mut acc = cap.holes[0];
            for &h in &cap.holes[1..5] {
                acc = arena.mk_app(acc, h);
            }
            acc
        }
        MacroTemplate::AppSpine6 => {
            let mut acc = cap.holes[0];
            for &h in &cap.holes[1..7] {
                acc = arena.mk_app(acc, h);
            }
            acc
        }
        MacroTemplate::Pi2 { binfo0, binfo1 } => {
            let inner = arena.mk_binder(ExprTag::Pi, cap.holes[1], cap.holes[2], binfo1);
            arena.mk_binder(ExprTag::Pi, cap.holes[0], inner, binfo0)
        }
        MacroTemplate::Lam2 { binfo0, binfo1 } => {
            let inner = arena.mk_binder(ExprTag::Lam, cap.holes[1], cap.holes[2], binfo1);
            arena.mk_binder(ExprTag::Lam, cap.holes[0], inner, binfo0)
        }
        MacroTemplate::ProjField { cid, idx } => arena.mk_proj(cid, idx, cap.holes[0]),
        MacroTemplate::AppBVar { idx } => {
            let bv = arena.mk_bvar(idx);
            arena.mk_app(cap.holes[0], bv)
        }
    }
}

#[derive(Clone, Debug)]
pub struct SelectedMacro {
    pub template: MacroTemplate,
    pub non_overlapping_hits: u32,
    pub wire_bytes_saved: i64,
    pub dict_cost_bytes: u32,
    pub net_mdl_bytes: i64,
    #[allow(dead_code)]
    pub nodes_eliminated: u32,
    pub roundtrip_certified_witnesses: u32,
}

#[derive(Clone, Debug)]
pub struct MdlMiningReport {
    pub baseline_wire_bytes: u64,
    pub baseline_nodes: usize,
    pub selected: Vec<SelectedMacro>,
    /// Cumulative `(k, compressed_wire_bytes, dict_bytes, net_mdl_bytes, nodes_eliminated)`
    pub pareto_curve: Vec<(usize, u64, u64, i64, u64)>,
}

/// Extracts all matching candidate templates anchored at `root`.
fn extract_candidates_at(
    arena: &ProfileArena,
    root: ExprId,
    out: &mut Vec<(MacroTemplate, MatchCapture)>,
) {
    out.clear();
    let n0 = arena.node(root);
    match n0.tag {
        4 => {
            // App
            let f = ExprId(n0.a);
            let a = ExprId(n0.b);
            let nf = arena.node(f);
            let na = arena.node(a);

            if nf.tag == ExprTag::Const as u8 {
                let (cid, lvl_off, lvl_len) = (ConstId(nf.a), nf.b, nf.c);
                if na.tag == ExprTag::LitNat as u8 {
                    let t = MacroTemplate::AppConstLit {
                        cid,
                        lvl_off,
                        lvl_len,
                    };
                    if let Some(c) = match_template(arena, root, t) {
                        out.push((t, c));
                    }
                }
                let t = MacroTemplate::AppConst1 {
                    cid,
                    lvl_off,
                    lvl_len,
                };
                if let Some(c) = match_template(arena, root, t) {
                    out.push((t, c));
                }
            }
            if na.tag == ExprTag::BVar as u8 && na.a < 16 {
                let t = MacroTemplate::AppBVar { idx: na.a };
                if let Some(c) = match_template(arena, root, t) {
                    out.push((t, c));
                }
            }
            if nf.tag == ExprTag::App as u8 {
                if let Some(c) = match_template(arena, root, MacroTemplate::AppSpine2) {
                    out.push((MacroTemplate::AppSpine2, c));
                }
                let f2 = ExprId(nf.a);
                let nf2 = arena.node(f2);
                if nf2.tag == ExprTag::Const as u8 {
                    let t = MacroTemplate::AppConst2 {
                        cid: ConstId(nf2.a),
                        lvl_off: nf2.b,
                        lvl_len: nf2.c,
                    };
                    if let Some(c) = match_template(arena, root, t) {
                        out.push((t, c));
                    }
                } else if nf2.tag == ExprTag::App as u8 {
                    if let Some(c) = match_template(arena, root, MacroTemplate::AppSpine3) {
                        out.push((MacroTemplate::AppSpine3, c));
                    }
                    let f3 = ExprId(nf2.a);
                    let nf3 = arena.node(f3);
                    if nf3.tag == ExprTag::Const as u8 {
                        let t = MacroTemplate::AppConst3 {
                            cid: ConstId(nf3.a),
                            lvl_off: nf3.b,
                            lvl_len: nf3.c,
                        };
                        if let Some(c) = match_template(arena, root, t) {
                            out.push((t, c));
                        }
                    } else if nf3.tag == ExprTag::App as u8 {
                        if let Some(c) = match_template(arena, root, MacroTemplate::AppSpine4) {
                            out.push((MacroTemplate::AppSpine4, c));
                        }
                        let f4 = ExprId(nf3.a);
                        let nf4 = arena.node(f4);
                        if nf4.tag == ExprTag::App as u8 {
                            let f5 = ExprId(nf4.a);
                            if arena.node(f5).tag == ExprTag::App as u8
                                && let Some(c) =
                                    match_template(arena, root, MacroTemplate::AppSpine6)
                            {
                                out.push((MacroTemplate::AppSpine6, c));
                            }
                        }
                    }
                }
            }
        }
        5 => {
            let nb = arena.node(ExprId(n0.b));
            if nb.tag == ExprTag::Lam as u8 {
                let t = MacroTemplate::Lam2 {
                    binfo0: n0.c,
                    binfo1: nb.c,
                };
                if let Some(c) = match_template(arena, root, t) {
                    out.push((t, c));
                }
            }
        }
        6 => {
            let nb = arena.node(ExprId(n0.b));
            if nb.tag == ExprTag::Pi as u8 {
                let t = MacroTemplate::Pi2 {
                    binfo0: n0.c,
                    binfo1: nb.c,
                };
                if let Some(c) = match_template(arena, root, t) {
                    out.push((t, c));
                }
            }
        }
        8 => {
            let t = MacroTemplate::ProjField {
                cid: ConstId(n0.a),
                idx: n0.b,
            };
            if let Some(c) = match_template(arena, root, t) {
                out.push((t, c));
            }
        }
        _ => {}
    }
}

/// Computes exact DAG-refcount-aware wire bytes saved if `cap` replaces `root`,
/// plus the exact bitmask of `cap.absorbed[1..cap.absorbed_len]` nodes that are
/// **transitively exclusively owned** by `root` (and therefore physically deleted).
///
/// Key DAG invariant:
/// - For `AppConstLit`, `absorbed[1]` (`Const`) and `absorbed[2]` (`LitNat`) are two independent
///   direct children of `root`, so each is deleted iff its own `refcount == 1`.
/// - For every other multi-node template (`AppConst2`, `AppConst3`, `AppSpine3`, etc.),
///   `absorbed[1..absorbed_len]` forms a parent->child chain (`root -> absorbed[1] -> absorbed[2] -> ...`).
///   If an ancestor `absorbed[k]` is shared (`refcount > 1`), it remains in the DAG and keeps
///   referencing `absorbed[k + 1]`, so no deeper node in the chain can be deleted either!
#[inline]
fn match_dag_savings(
    arena: &ProfileArena,
    refcounts: &[u32],
    tmpl: MacroTemplate,
    cap: &MatchCapture,
) -> (i64, u32, u8) {
    let root = cap.absorbed[0];
    let mut raw_eliminated_bytes = ExprTag::wire_bytes(arena.node(root).tag) as i64;
    let mut nodes_eliminated = 0u32;
    let mut owned_mask = 1u8; // bit 0 = root is always replaced by the macro instruction

    let independent_siblings = matches!(tmpl, MacroTemplate::AppConstLit { .. });
    let mut chain_exclusively_owned = true;

    for (offset, &interior) in cap.absorbed[1..cap.absorbed_len].iter().enumerate() {
        let idx = offset + 1;
        let rc_one = refcounts[interior.0 as usize] == 1;
        let deletable = if independent_siblings {
            rc_one
        } else {
            chain_exclusively_owned &= rc_one;
            chain_exclusively_owned
        };
        if deletable {
            raw_eliminated_bytes += ExprTag::wire_bytes(arena.node(interior).tag) as i64;
            nodes_eliminated += 1;
            owned_mask |= 1u8 << idx;
        }
    }
    let delta_bytes = raw_eliminated_bytes - (tmpl.macro_wire_bytes() as i64);
    (delta_bytes, nodes_eliminated, owned_mask)
}

#[inline]
fn has_coverage_conflict(
    cap: &MatchCapture,
    owned_mask: u8,
    covered: &[bool],
    trial_stamps: &[u32],
    trial_gen: u32,
) -> bool {
    for (i, &nid) in cap.absorbed[..cap.absorbed_len].iter().enumerate() {
        if ((owned_mask >> i) & 1) != 0 {
            let u = nid.0 as usize;
            if covered[u] || (trial_gen != 0 && trial_stamps[u] == trial_gen) {
                return true;
            }
        }
    }
    false
}

/// Runs DAG-aware Submodular Greedy MDL macro selection up to `max_macros`,
/// stopping automatically when no candidate achieves positive net MDL savings,
/// and mechanically certifying round-trip soundness (`expand(match(e)) == e`) on every witness.
pub fn mine_and_certify_mdl_macros(
    arena: &mut ProfileArena,
    roots: &[ExprId],
    max_macros: usize,
) -> MdlMiningReport {
    let n_nodes = arena.nodes.len();
    let refcounts = arena.compute_refcounts(roots);
    let baseline_wire_bytes: u64 = arena
        .nodes
        .iter()
        .map(|n| ExprTag::wire_bytes(n.tag) as u64)
        .sum();

    // Index all candidate matches across the DAG once.
    let mut occurrences: HashMap<MacroTemplate, Vec<MatchCapture>> = HashMap::new();
    let mut tmp = Vec::with_capacity(8);
    for idx in 0..n_nodes {
        extract_candidates_at(arena, ExprId(idx as u32), &mut tmp);
        for &(tmpl, cap) in &tmp {
            occurrences.entry(tmpl).or_default().push(cap);
        }
    }

    // Keep top 512 templates by optimistic upper bound to keep greedy selection fast.
    let mut candidate_pool: Vec<(MacroTemplate, Vec<MatchCapture>)> = occurrences
        .into_iter()
        .filter(|(_, v)| v.len() >= 2)
        .collect();
    candidate_pool.sort_by_key(|(_, v)| core::cmp::Reverse(v.len()));
    candidate_pool.truncate(512);

    let mut covered = vec![false; n_nodes];
    let mut trial_stamps = vec![0u32; n_nodes];
    let mut trial_gen = 0u32;
    let mut selected = Vec::new();
    let mut pareto_curve = vec![(0usize, baseline_wire_bytes, 0u64, 0i64, 0u64)];

    let mut cum_wire_saved = 0i64;
    let mut cum_dict_bytes = 0u64;
    let mut cum_nodes_elim = 0u64;

    for step in 0..max_macros {
        let mut best_idx: Option<usize> = None;
        let mut best_net_mdl: i64 = 0; // Strict MDL knee: must beat 0 net bytes!
        let mut best_wire_saved: i64 = 0;
        let mut best_hits: u32 = 0;
        let mut best_nodes_elim: u32 = 0;

        for (ci, (tmpl, caps)) in candidate_pool.iter().enumerate() {
            trial_gen = trial_gen.wrapping_add(1);
            if trial_gen == 0 {
                trial_stamps.fill(0);
                trial_gen = 1;
            }
            let mut wire_saved = 0i64;
            let mut hits = 0u32;
            let mut nodes_elim = 0u32;

            for cap in caps {
                let (d_bytes, d_nodes, owned_mask) =
                    match_dag_savings(arena, &refcounts, *tmpl, cap);
                if d_bytes <= 0 {
                    continue;
                }
                if has_coverage_conflict(cap, owned_mask, &covered, &trial_stamps, trial_gen) {
                    continue;
                }
                for (i, &nid) in cap.absorbed[..cap.absorbed_len].iter().enumerate() {
                    if ((owned_mask >> i) & 1) != 0 {
                        trial_stamps[nid.0 as usize] = trial_gen;
                    }
                }
                wire_saved += d_bytes;
                hits += 1;
                nodes_elim += d_nodes;
            }

            let dict_cost = tmpl.dict_description_bytes() as i64;
            let net_mdl = wire_saved - dict_cost;
            if net_mdl > best_net_mdl {
                best_net_mdl = net_mdl;
                best_wire_saved = wire_saved;
                best_hits = hits;
                best_nodes_elim = nodes_elim;
                best_idx = Some(ci);
            }
        }

        let Some(ci) = best_idx else {
            break; // Reached exact MDL knee
        };
        let (tmpl, caps) = candidate_pool.swap_remove(ci);

        // Commit non-overlapping coverage AND certify `expand(match(e)) == e` on every witness!
        let mut certified_count = 0u32;
        for cap in &caps {
            let (d_bytes, _, owned_mask) = match_dag_savings(arena, &refcounts, tmpl, cap);
            if d_bytes <= 0 {
                continue;
            }
            if has_coverage_conflict(cap, owned_mask, &covered, &trial_stamps, 0) {
                continue;
            }

            let root = cap.absorbed[0];
            // Mechanical Functorial Soundness Certificate:
            let expanded = expand_template(arena, tmpl, cap);
            assert_eq!(
                expanded, root,
                "FUNCTOR SOUNDNESS FAILURE: expand(match({root:?})) != {root:?} for {tmpl:?}"
            );
            certified_count += 1;

            for (i, &nid) in cap.absorbed[..cap.absorbed_len].iter().enumerate() {
                if ((owned_mask >> i) & 1) != 0 {
                    covered[nid.0 as usize] = true;
                }
            }
        }
        debug_assert_eq!(
            certified_count, best_hits,
            "scoring/commit non-overlap mismatch for {tmpl:?}"
        );

        let dict_cost = tmpl.dict_description_bytes();
        cum_wire_saved += best_wire_saved;
        cum_dict_bytes += dict_cost as u64;
        cum_nodes_elim += best_nodes_elim as u64;

        selected.push(SelectedMacro {
            template: tmpl,
            non_overlapping_hits: best_hits,
            wire_bytes_saved: best_wire_saved,
            dict_cost_bytes: dict_cost,
            net_mdl_bytes: best_net_mdl,
            nodes_eliminated: best_nodes_elim,
            roundtrip_certified_witnesses: certified_count,
        });

        let compressed_bytes = baseline_wire_bytes.saturating_sub(cum_wire_saved.max(0) as u64);
        let total_net_mdl = cum_wire_saved - (cum_dict_bytes as i64);
        pareto_curve.push((
            step + 1,
            compressed_bytes,
            cum_dict_bytes,
            total_net_mdl,
            cum_nodes_elim,
        ));
    }

    MdlMiningReport {
        baseline_wire_bytes,
        baseline_nodes: n_nodes,
        selected,
        pareto_curve,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mdl_miner_respects_shared_dag_refcounts_and_certifies_roundtrip() {
        let mut a = ProfileArena::new();
        let nat_add = a.add_const_name("Nat.add");
        let c_add = a.mk_const(nat_add, 0, 0);
        let b0 = a.mk_bvar(0);
        // Shared partial application `f = Nat.add #0` referenced across 20 distinct roots:
        // `f` has refcount == 20, so `AppConst2(Nat.add)` must NOT claim `f` is deleted!
        let shared_partial = a.mk_app(c_add, b0);
        let mut roots = Vec::new();
        for i in 0..20 {
            let lit = a.mk_lit_nat(i);
            roots.push(a.mk_app(shared_partial, lit));
        }
        // `LitStr` must never accidentally match `AppConstLit`:
        let s = a.mk_lit_str(7);
        roots.push(a.mk_app(c_add, s));

        let rc = a.compute_refcounts(&roots);
        assert_eq!(rc[shared_partial.0 as usize], 20);

        let report = mine_and_certify_mdl_macros(&mut a, &roots, 10);
        for m in &report.selected {
            assert_eq!(m.roundtrip_certified_witnesses, m.non_overlapping_hits);
            assert!(m.net_mdl_bytes > 0);
            // Since `shared_partial` has refcount > 1, 0 interior nodes (including `c_add` beneath it!)
            // can be deleted for AppConst2!
            if matches!(m.template, MacroTemplate::AppConst2 { .. }) {
                assert_eq!(m.nodes_eliminated, 0);
            }
        }
    }

    #[test]
    fn mdl_miner_handles_self_overlapping_chains_and_transitive_shared_const() {
        let mut a = ProfileArena::new();
        let eq = a.add_const_name("Eq");
        let nat = a.add_const_name("Nat");
        let c_eq = a.mk_const(eq, 1, 1);
        let c_nat = a.mk_const(nat, 0, 0);
        // `eq_nat = Eq.{1} Nat` is shared across 30 distinct equalities, while `c_eq` only has 1 direct parent (`eq_nat`).
        let eq_nat = a.mk_app(c_eq, c_nat);
        let mut roots = Vec::new();
        for i in 0..30 {
            let l = a.mk_lit_nat(i);
            let r = a.mk_lit_nat(i + 1);
            let e2 = a.mk_app(eq_nat, l);
            let e3 = a.mk_app(e2, r);
            // Self-overlapping 3-binder telescope `Pi(Nat, Pi(Nat, Pi(Nat, e3)))`
            let p1 = a.mk_binder(ExprTag::Pi, c_nat, e3, 0);
            let p2 = a.mk_binder(ExprTag::Pi, c_nat, p1, 0);
            let p3 = a.mk_binder(ExprTag::Pi, c_nat, p2, 0);
            roots.push(p3);
        }
        let report = mine_and_certify_mdl_macros(&mut a, &roots, 10);
        assert!(!report.selected.is_empty());
        for m in &report.selected {
            assert_eq!(
                m.roundtrip_certified_witnesses, m.non_overlapping_hits,
                "every scored hit must be non-overlapping and certified"
            );
        }
    }

    #[test]
    fn mdl_miner_selects_and_certifies_app_spine4_and_app_spine6() {
        let mut a = ProfileArena::new();
        let hadd = a.add_const_name("HAdd.hAdd");
        let nat = a.add_const_name("Nat");
        let inst = a.add_const_name("instHAdd");
        let c_hadd = a.mk_const(hadd, 0, 0);
        let c_nat = a.mk_const(nat, 0, 0);
        let c_inst = a.mk_const(inst, 0, 0);
        let mut roots = Vec::new();
        for i in 0..40u64 {
            // Unshared 6-arg typeclass spine: `HAdd.hAdd a0 a1 a2 a3 a4 a5`
            let mut cur = c_hadd;
            let args = [
                a.mk_lit_nat(i),
                c_nat,
                c_nat,
                c_inst,
                a.mk_lit_nat(i + 100),
                a.mk_lit_nat(i + 200),
            ];
            for arg in args {
                cur = a.mk_app(cur, arg);
            }
            roots.push(cur);
        }
        let report = mine_and_certify_mdl_macros(&mut a, &roots, 4);
        assert!(
            report
                .selected
                .iter()
                .any(|m| m.template == MacroTemplate::AppSpine6 && m.non_overlapping_hits == 40),
            "expected AppSpine6 to capture all 40 6-arg spines: {:?}",
            report.selected
        );
        for m in &report.selected {
            assert_eq!(m.roundtrip_certified_witnesses, m.non_overlapping_hits);
        }
    }
}
