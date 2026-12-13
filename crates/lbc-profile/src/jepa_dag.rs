#![allow(clippy::needless_range_loop)]
//! Pre-apoptosis flat post-order DAG exporter (`.lbcj`) and zero-dependency
//! structural Post-Order DAG LeJEPA + Stratified 17-point Epps–Pulley SIGReg.
//!
//! Architecture:
//! - Lives 100% outside the `#![no_std]` TCB (`lbc-isa` / `lbc-vm` / `lbc-kernel` / `lbc-ffi`),
//!   adding **0 bytes** to the bare WASM TCB.
//! - Extracts Hamilton topological post-order DAG views straight from `lbc-olean`'s
//!   pre-apoptosis `on_verified` hook while `ScratchArena` proof bodies are still live:
//!   - `v_type`: committed `PermArena` type DAG
//!   - `v_proof`: live `ScratchArena` proof/body DAG (captured right before O(1) apoptosis)
//!   - `v_mask`: stochastic masked proof sub-DAG (dropping 25–40% of non-root subtrees into `HOLE`)
//! - Encodes each flat post-order slice via an asymmetric bottom-up DAG encoder
//!   (`h_u = tanh(e_u + W0 h_{c0} + W1 h_{c1} + W2 h_{c2} + b)` with `W0 != W1`),
//!   distinguishing `App(f, x)` from `App(x, f)` where bag-of-opcodes projections are blind.
//! - Regularizes per-`DeclKind` strata with 17-point Gauss–Hermite / trapezoidal Epps–Pulley
//!   SIGReg (`t in [0, 3.0]`, `M` random unit slices) so `Theorem`, `Def`, and `Induct`
//!   representations stay isotropic within strata without crushing inter-stratum separation.

use lbc_isa::{Arena, ConstantInfo, ExprId, ExprKind};
use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::Path;
use std::time::Instant;

pub const LBCJ_MAGIC: [u8; 4] = *b"LBCJ";
pub const LBCJ_VERSION: u32 = 1;

/// Synthetic opcode tag for masked/truncated subtrees in stochastic LeJEPA local views.
pub const OP_HOLE: u8 = 12;
pub const NUM_OPS: usize = 13;

pub const DECL_FLAG_HAS_PROOF: u8 = 1 << 0;
pub const DECL_FLAG_UNUSED_HYP: u8 = 1 << 1;
pub const DECL_FLAG_IS_UNSAFE: u8 = 1 << 2;
pub const DECL_FLAG_TRUNCATED: u8 = 1 << 3;

pub const NODE_FLAG_HAS_BVAR: u8 = 1 << 0;
pub const NODE_FLAG_HAS_LPARAM: u8 = 1 << 1;
pub const NODE_FLAG_IS_SCRATCH: u8 = 1 << 2;
pub const NODE_FLAG_IS_SHARED: u8 = 1 << 3;

pub const NO_CHILD: u32 = u32::MAX;

/// 56-byte C-layout declaration header for zero-copy mmap consumption in Rust or PyTorch.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct LbcjDecl {
    pub const_id: u32,
    pub decl_kind: u8,
    pub decl_flags: u8,
    pub num_lparams: u16,
    pub type_node_off: u32,
    pub type_node_len: u32,
    pub proof_node_off: u32,
    pub proof_node_len: u32,
    pub type_dep_off: u32,
    pub type_dep_len: u32,
    pub proof_dep_off: u32,
    pub proof_dep_len: u32,
    pub raw_type_nodes: u32,
    pub raw_proof_nodes: u32,
    pub vm_steps: u32,
    pub whnf_calls: u32,
}

const _: () = assert!(core::mem::size_of::<LbcjDecl>() == 56);

/// 16-byte C-layout post-order DAG node (4 nodes per 64-byte cache line).
/// Every child index `c0`, `c1`, and (`Let` only) `aux` satisfies `c < local_node_idx`.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct LbcjNode {
    pub op: u8,
    pub flags: u8,
    pub arity: u8,
    pub binfo: u8,
    pub c0: u32,
    pub c1: u32,
    /// For `Let`: `c2` local child index; for `Const`/`Proj`: `ConstId`;
    /// for `BVar`: de Bruijn index; for `LitNat`: low 32 bits; for `Sort`: level hash.
    pub aux: u32,
}

const _: () = assert!(core::mem::size_of::<LbcjNode>() == 16);

/// In-memory flat post-order dataset exported straight from `on_verified` before apoptosis.
#[derive(Clone, Debug, Default)]
pub struct LbcjDataset {
    pub decls: Vec<LbcjDecl>,
    pub decl_names: Vec<String>,
    pub nodes: Vec<LbcjNode>,
    pub deps: Vec<u32>,
    pub max_nodes_per_view: usize,
}

impl LbcjDataset {
    pub fn new(max_nodes_per_view: usize) -> Self {
        Self {
            decls: Vec::with_capacity(8_192),
            decl_names: Vec::with_capacity(8_192),
            nodes: Vec::with_capacity(262_144),
            deps: Vec::with_capacity(65_536),
            max_nodes_per_view: max_nodes_per_view.max(16),
        }
    }

    #[inline]
    pub fn type_slice(&self, d: &LbcjDecl) -> &[LbcjNode] {
        let s = d.type_node_off as usize;
        &self.nodes[s..s + d.type_node_len as usize]
    }

    #[inline]
    pub fn proof_slice(&self, d: &LbcjDecl) -> &[LbcjNode] {
        let s = d.proof_node_off as usize;
        &self.nodes[s..s + d.proof_node_len as usize]
    }

    /// Captures a declaration's `PermArena` type DAG and live `ScratchArena` proof/body DAG
    /// into flat topological post-order right before apoptosis wipes `ScratchArena`.
    pub fn record_decl(
        &mut self,
        arena: &Arena,
        decl: &ConstantInfo,
        vm_steps: u64,
        whnf_calls: u64,
    ) {
        let hdr = decl.header();
        let decl_kind: u8 = match decl {
            ConstantInfo::Axiom(_) => 0,
            ConstantInfo::Def(_) => 1,
            ConstantInfo::Thm(_) => 2,
            ConstantInfo::Opaque(_) => 3,
            ConstantInfo::Quot(_) => 4,
            ConstantInfo::Induct(_) => 5,
            ConstantInfo::Ctor(_) => 6,
            ConstantInfo::Rec(_) => 7,
        };
        let proof_root = match decl {
            ConstantInfo::Def(v) => Some(v.value),
            ConstantInfo::Thm(v) => Some(v.value),
            ConstantInfo::Opaque(v) => Some(v.value),
            _ => None,
        };

        let type_node_off = self.nodes.len() as u32;
        let type_dep_off = self.deps.len() as u32;
        let (type_len, raw_type_nodes, type_trunc) = extract_postorder_dag(
            arena,
            hdr.ty,
            self.max_nodes_per_view,
            &mut self.nodes,
            &mut self.deps,
        );
        let type_dep_len = self.deps.len() as u32 - type_dep_off;

        let proof_node_off = self.nodes.len() as u32;
        let proof_dep_off = self.deps.len() as u32;
        let (proof_len, raw_proof_nodes, proof_trunc, unused_hyp) = if let Some(val) = proof_root {
            let uh = detect_unused_proof_hyp(arena, val);
            let (len, raw_n, tr) = extract_postorder_dag(
                arena,
                val,
                self.max_nodes_per_view,
                &mut self.nodes,
                &mut self.deps,
            );
            (len, raw_n, tr, uh)
        } else {
            (0, 0, false, false)
        };
        let proof_dep_len = self.deps.len() as u32 - proof_dep_off;

        let mut decl_flags = 0u8;
        if proof_len > 0 {
            decl_flags |= DECL_FLAG_HAS_PROOF;
        }
        if unused_hyp {
            decl_flags |= DECL_FLAG_UNUSED_HYP;
        }
        if decl.is_unsafe() {
            decl_flags |= DECL_FLAG_IS_UNSAFE;
        }
        if type_trunc || proof_trunc {
            decl_flags |= DECL_FLAG_TRUNCATED;
        }

        self.decl_names.push(arena.format_name(hdr.name));
        self.decls.push(LbcjDecl {
            const_id: hdr.id.0,
            decl_kind,
            decl_flags,
            num_lparams: hdr.level_params.len().min(u16::MAX as usize) as u16,
            type_node_off,
            type_node_len: type_len,
            proof_node_off,
            proof_node_len: proof_len,
            type_dep_off,
            type_dep_len,
            proof_dep_off,
            proof_dep_len,
            raw_type_nodes,
            raw_proof_nodes,
            vm_steps: vm_steps.min(u32::MAX as u64) as u32,
            whnf_calls: whnf_calls.min(u32::MAX as u64) as u32,
        });
    }

    /// Writes the zero-copy mmap-friendly `.lbcj` binary file (plus optional `.names.txt` sidecar).
    pub fn write_lbcj(&self, path: &Path) -> Result<usize, String> {
        let f = File::create(path).map_err(|e| format!("create {}: {e}", path.display()))?;
        let mut w = BufWriter::new(f);

        // 32-byte aligned header
        let mut hdr = [0u8; 32];
        hdr[0..4].copy_from_slice(&LBCJ_MAGIC);
        hdr[4..8].copy_from_slice(&LBCJ_VERSION.to_le_bytes());
        hdr[8..12].copy_from_slice(&(self.decls.len() as u32).to_le_bytes());
        hdr[12..16].copy_from_slice(&(self.nodes.len() as u32).to_le_bytes());
        hdr[16..20].copy_from_slice(&(self.deps.len() as u32).to_le_bytes());
        hdr[20..24].copy_from_slice(&(self.max_nodes_per_view as u32).to_le_bytes());
        w.write_all(&hdr).map_err(|e| e.to_string())?;

        for d in &self.decls {
            let mut buf = [0u8; 56];
            buf[0..4].copy_from_slice(&d.const_id.to_le_bytes());
            buf[4] = d.decl_kind;
            buf[5] = d.decl_flags;
            buf[6..8].copy_from_slice(&d.num_lparams.to_le_bytes());
            buf[8..12].copy_from_slice(&d.type_node_off.to_le_bytes());
            buf[12..16].copy_from_slice(&d.type_node_len.to_le_bytes());
            buf[16..20].copy_from_slice(&d.proof_node_off.to_le_bytes());
            buf[20..24].copy_from_slice(&d.proof_node_len.to_le_bytes());
            buf[24..28].copy_from_slice(&d.type_dep_off.to_le_bytes());
            buf[28..32].copy_from_slice(&d.type_dep_len.to_le_bytes());
            buf[32..36].copy_from_slice(&d.proof_dep_off.to_le_bytes());
            buf[36..40].copy_from_slice(&d.proof_dep_len.to_le_bytes());
            buf[40..44].copy_from_slice(&d.raw_type_nodes.to_le_bytes());
            buf[44..48].copy_from_slice(&d.raw_proof_nodes.to_le_bytes());
            buf[48..52].copy_from_slice(&d.vm_steps.to_le_bytes());
            buf[52..56].copy_from_slice(&d.whnf_calls.to_le_bytes());
            w.write_all(&buf).map_err(|e| e.to_string())?;
        }

        for n in &self.nodes {
            let mut buf = [0u8; 16];
            buf[0] = n.op;
            buf[1] = n.flags;
            buf[2] = n.arity;
            buf[3] = n.binfo;
            buf[4..8].copy_from_slice(&n.c0.to_le_bytes());
            buf[8..12].copy_from_slice(&n.c1.to_le_bytes());
            buf[12..16].copy_from_slice(&n.aux.to_le_bytes());
            w.write_all(&buf).map_err(|e| e.to_string())?;
        }

        for &dep in &self.deps {
            w.write_all(&dep.to_le_bytes()).map_err(|e| e.to_string())?;
        }
        w.flush().map_err(|e| e.to_string())?;

        // Emit newline-delimited declaration names sidecar for human/Python inspection.
        let names_path = path.with_extension("lbcj.names");
        if let Ok(nf) = File::create(&names_path) {
            let mut nw = BufWriter::new(nf);
            for nm in &self.decl_names {
                let _ = writeln!(nw, "{nm}");
            }
            let _ = nw.flush();
        }

        Ok(32 + self.decls.len() * 56 + self.nodes.len() * 16 + self.deps.len() * 4)
    }

    /// Reads an `.lbcj` binary blob back into memory and validates header & post-order invariants.
    pub fn read_lbcj_bytes(bytes: &[u8]) -> Result<Self, String> {
        if bytes.len() < 32 {
            return Err("lbcj buffer too short for header".into());
        }
        if bytes[0..4] != LBCJ_MAGIC {
            return Err("bad LBCJ magic".into());
        }
        let version = u32::from_le_bytes(bytes[4..8].try_into().unwrap());
        if version != LBCJ_VERSION {
            return Err(format!("unsupported LBCJ version {version}"));
        }
        let num_decls = u32::from_le_bytes(bytes[8..12].try_into().unwrap()) as usize;
        let num_nodes = u32::from_le_bytes(bytes[12..16].try_into().unwrap()) as usize;
        let num_deps = u32::from_le_bytes(bytes[16..20].try_into().unwrap()) as usize;
        let max_nodes_per_view = u32::from_le_bytes(bytes[20..24].try_into().unwrap()) as usize;

        let expected = 32usize
            .checked_add(num_decls * 56)
            .and_then(|x| x.checked_add(num_nodes * 16))
            .and_then(|x| x.checked_add(num_deps * 4))
            .ok_or("lbcj size overflow")?;
        if bytes.len() != expected {
            return Err(format!(
                "lbcj byte length mismatch: got {}, expected {}",
                bytes.len(),
                expected
            ));
        }

        let mut off = 32usize;
        let mut decls = Vec::with_capacity(num_decls);
        for _ in 0..num_decls {
            let b = &bytes[off..off + 56];
            decls.push(LbcjDecl {
                const_id: u32::from_le_bytes(b[0..4].try_into().unwrap()),
                decl_kind: b[4],
                decl_flags: b[5],
                num_lparams: u16::from_le_bytes(b[6..8].try_into().unwrap()),
                type_node_off: u32::from_le_bytes(b[8..12].try_into().unwrap()),
                type_node_len: u32::from_le_bytes(b[12..16].try_into().unwrap()),
                proof_node_off: u32::from_le_bytes(b[16..20].try_into().unwrap()),
                proof_node_len: u32::from_le_bytes(b[20..24].try_into().unwrap()),
                type_dep_off: u32::from_le_bytes(b[24..28].try_into().unwrap()),
                type_dep_len: u32::from_le_bytes(b[28..32].try_into().unwrap()),
                proof_dep_off: u32::from_le_bytes(b[32..36].try_into().unwrap()),
                proof_dep_len: u32::from_le_bytes(b[36..40].try_into().unwrap()),
                raw_type_nodes: u32::from_le_bytes(b[40..44].try_into().unwrap()),
                raw_proof_nodes: u32::from_le_bytes(b[44..48].try_into().unwrap()),
                vm_steps: u32::from_le_bytes(b[48..52].try_into().unwrap()),
                whnf_calls: u32::from_le_bytes(b[52..56].try_into().unwrap()),
            });
            off += 56;
        }

        let mut nodes = Vec::with_capacity(num_nodes);
        for _ in 0..num_nodes {
            let b = &bytes[off..off + 16];
            nodes.push(LbcjNode {
                op: b[0],
                flags: b[1],
                arity: b[2],
                binfo: b[3],
                c0: u32::from_le_bytes(b[4..8].try_into().unwrap()),
                c1: u32::from_le_bytes(b[8..12].try_into().unwrap()),
                aux: u32::from_le_bytes(b[12..16].try_into().unwrap()),
            });
            off += 16;
        }

        let mut deps = Vec::with_capacity(num_deps);
        for _ in 0..num_deps {
            deps.push(u32::from_le_bytes(bytes[off..off + 4].try_into().unwrap()));
            off += 4;
        }

        // Validate topological post-order invariants on every exported slice.
        for d in &decls {
            for (slice_off, slice_len) in [
                (d.type_node_off as usize, d.type_node_len as usize),
                (d.proof_node_off as usize, d.proof_node_len as usize),
            ] {
                if slice_off + slice_len > nodes.len() {
                    return Err("node slice out of bounds".into());
                }
                for (i, n) in nodes[slice_off..slice_off + slice_len].iter().enumerate() {
                    let iu = i as u32;
                    if n.c0 != NO_CHILD && n.c0 >= iu {
                        return Err(format!("non-post-order c0={} at node {iu}", n.c0));
                    }
                    if n.c1 != NO_CHILD && n.c1 >= iu {
                        return Err(format!("non-post-order c1={} at node {iu}", n.c1));
                    }
                    if n.op == 7 && n.aux != NO_CHILD && n.aux >= iu {
                        return Err(format!("non-post-order let c2={} at node {iu}", n.aux));
                    }
                }
            }
        }

        Ok(Self {
            decls,
            decl_names: Vec::new(),
            nodes,
            deps,
            max_nodes_per_view,
        })
    }
}

/// Checks if a top-level `Lam` proof binder never references `BVar(0)` in its body
/// (classic signature of an unused hypothesis in a theorem's Pi telescope).
fn detect_unused_proof_hyp(arena: &Arena, mut root: ExprId) -> bool {
    let mut hops = 0usize;
    while hops < 32 {
        hops += 1;
        match arena.expr_kind(root) {
            ExprKind::Lam { body, .. } => {
                // If `body` has no loose BVar(0) at depth 0, this hypothesis is unused!
                if !expr_uses_bvar0(arena, body) {
                    return true;
                }
                root = body;
            }
            _ => break,
        }
    }
    false
}

fn expr_uses_bvar0(arena: &Arena, root: ExprId) -> bool {
    let mut stack: Vec<(ExprId, u32)> = vec![(root, 0)];
    let mut seen: HashSet<(u32, u32)> = HashSet::new();
    let mut budget = 2048usize;
    while let Some((e, depth)) = stack.pop() {
        let node = arena.expr_node(e);
        if (node.loose_bvars as u32) <= depth {
            continue;
        }
        if !seen.insert((e.0, depth)) {
            continue;
        }
        budget = budget.saturating_sub(1);
        if budget == 0 {
            return true; // conservative on huge terms
        }
        match arena.expr_kind(e) {
            ExprKind::BVar(idx) => {
                if idx == depth {
                    return true;
                }
            }
            ExprKind::App { fn_expr, arg } => {
                stack.push((arg, depth));
                stack.push((fn_expr, depth));
            }
            ExprKind::Lam {
                binder_type, body, ..
            }
            | ExprKind::Pi {
                binder_type, body, ..
            } => {
                stack.push((body, depth + 1));
                stack.push((binder_type, depth));
            }
            ExprKind::Let {
                ty, val, body, ..
            } => {
                stack.push((body, depth + 1));
                stack.push((val, depth));
                stack.push((ty, depth));
            }
            ExprKind::Proj { struct_expr, .. } => stack.push((struct_expr, depth)),
            _ => {}
        }
    }
    false
}

/// Extracts an expression DAG into flat Hamilton topological post-order (children strictly
/// precede parents), keeping at most `max_nodes` BFS-selected upper-DAG nodes (substituting
/// deeper pruned subtrees with `OP_HOLE`) while also returning the exact un-capped DAG node count.
pub fn extract_postorder_dag(
    arena: &Arena,
    root: ExprId,
    max_nodes: usize,
    out_nodes: &mut Vec<LbcjNode>,
    out_deps: &mut Vec<u32>,
) -> (u32, u32, bool) {
    // Pass 1: exact un-capped reachable node count + dep collection (capped traversal at 100k).
    let mut visited: HashSet<u32> = HashSet::with_capacity(64);
    let mut raw_stack: Vec<ExprId> = vec![root];
    let mut dep_seen: HashSet<u32> = HashSet::new();
    let mut raw_count = 0u32;
    while let Some(e) = raw_stack.pop() {
        if !visited.insert(e.0) {
            continue;
        }
        raw_count = raw_count.saturating_add(1);
        if raw_count >= 100_000 {
            break;
        }
        match arena.expr_kind(e) {
            ExprKind::Const { id, .. } => {
                if dep_seen.insert(id.0) {
                    out_deps.push(id.0);
                }
            }
            ExprKind::Proj {
                type_id,
                struct_expr,
                ..
            } => {
                if dep_seen.insert(type_id.0) {
                    out_deps.push(type_id.0);
                }
                raw_stack.push(struct_expr);
            }
            ExprKind::App { fn_expr, arg } => {
                raw_stack.push(arg);
                raw_stack.push(fn_expr);
            }
            ExprKind::Lam {
                binder_type, body, ..
            }
            | ExprKind::Pi {
                binder_type, body, ..
            } => {
                raw_stack.push(body);
                raw_stack.push(binder_type);
            }
            ExprKind::Let {
                ty, val, body, ..
            } => {
                raw_stack.push(body);
                raw_stack.push(val);
                raw_stack.push(ty);
            }
            _ => {}
        }
    }

    // Pass 2: BFS keep-set of up to `max_nodes - 1` nodes (reserve 1 slot for shared OP_HOLE if truncated).
    let keep_budget = max_nodes.saturating_sub(1).max(1);
    let mut keep: HashSet<u32> = HashSet::with_capacity(keep_budget.min(visited.len()) + 1);
    let mut queue = std::collections::VecDeque::with_capacity(64);
    let mut refcount: HashMap<u32, u16> = HashMap::with_capacity(64);
    let mut truncated = false;

    keep.insert(root.0);
    queue.push_back(root);
    while let Some(e) = queue.pop_front() {
        let mut kids = [None; 3];
        let k = expr_children(arena, e, &mut kids);
        for kid in kids[..k].iter().flatten() {
            *refcount.entry(kid.0).or_insert(0) += 1;
            if !keep.contains(&kid.0) {
                if keep.len() < keep_budget {
                    keep.insert(kid.0);
                    queue.push_back(*kid);
                } else {
                    truncated = true;
                }
            }
        }
    }

    // Pass 3: Iterative post-order emission into `out_nodes` with guaranteed `child < parent`.
    let base_len = out_nodes.len();
    let mut hole_idx: Option<u32> = None;
    let mut emit_hole = |nodes: &mut Vec<LbcjNode>| -> u32 {
        if let Some(h) = hole_idx {
            h
        } else {
            let idx = (nodes.len() - base_len) as u32;
            nodes.push(LbcjNode {
                op: OP_HOLE,
                flags: 0,
                arity: 0,
                binfo: 0,
                c0: NO_CHILD,
                c1: NO_CHILD,
                aux: 0,
            });
            hole_idx = Some(idx);
            idx
        }
    };

    let mut local_map: HashMap<u32, u32> = HashMap::with_capacity(keep.len() + 1);
    let mut dfs: Vec<(ExprId, bool)> = vec![(root, false)];
    while let Some((e, expanded)) = dfs.pop() {
        let key = e.0;
        if local_map.contains_key(&key) {
            continue;
        }
        if !keep.contains(&key) {
            let h = emit_hole(out_nodes);
            local_map.insert(key, h);
            continue;
        }
        if !expanded {
            dfs.push((e, true));
            let mut kids = [None; 3];
            let k = expr_children(arena, e, &mut kids);
            // Reverse push so c0 is emitted first (Hamilton DFS locality).
            for kid in kids[..k].iter().rev().flatten() {
                if !local_map.contains_key(&kid.0) {
                    dfs.push((*kid, false));
                }
            }
            continue;
        }

        let enode = arena.expr_node(e);
        let mut flags = 0u8;
        if enode.has_loose_bvars() {
            flags |= NODE_FLAG_HAS_BVAR;
        }
        if enode.has_level_param() {
            flags |= NODE_FLAG_HAS_LPARAM;
        }
        if e.is_scratch() {
            flags |= NODE_FLAG_IS_SCRATCH;
        }
        if refcount.get(&key).copied().unwrap_or(0) > 1 {
            flags |= NODE_FLAG_IS_SHARED;
        }

        let (op, arity, binfo, c0, c1, aux) = match arena.expr_kind(e) {
            ExprKind::BVar(idx) => (0u8, 0u8, 0u8, NO_CHILD, NO_CHILD, idx),
            ExprKind::FVar(id) => (1, 0, 0, NO_CHILD, NO_CHILD, id),
            ExprKind::Sort(lvl) => (2, 0, 0, NO_CHILD, NO_CHILD, lvl.0),
            ExprKind::Const { id, levels } => (
                3,
                0,
                levels.len().min(255) as u8,
                NO_CHILD,
                NO_CHILD,
                id.0,
            ),
            ExprKind::App { fn_expr, arg } => (
                4,
                2,
                0,
                local_map[&fn_expr.0],
                local_map[&arg.0],
                0,
            ),
            ExprKind::Lam {
                binder_info,
                binder_type,
                body,
                ..
            } => (
                5,
                2,
                binder_info as u8,
                local_map[&binder_type.0],
                local_map[&body.0],
                0,
            ),
            ExprKind::Pi {
                binder_info,
                binder_type,
                body,
                ..
            } => (
                6,
                2,
                binder_info as u8,
                local_map[&binder_type.0],
                local_map[&body.0],
                0,
            ),
            ExprKind::Let {
                ty, val, body, nondep, ..
            } => (
                7,
                3,
                u8::from(nondep),
                local_map[&ty.0],
                local_map[&val.0],
                local_map[&body.0],
            ),
            ExprKind::Proj {
                type_id,
                field_idx,
                struct_expr,
            } => (
                8,
                1,
                field_idx.min(255) as u8,
                local_map[&struct_expr.0],
                NO_CHILD,
                type_id.0,
            ),
            ExprKind::LitNatSmall(v) => (9, 0, 0, NO_CHILD, NO_CHILD, v as u32),
            ExprKind::LitNatBig(id) => (10, 0, 0, NO_CHILD, NO_CHILD, id.0),
            ExprKind::LitStr(id) => (11, 0, 0, NO_CHILD, NO_CHILD, id.0),
        };

        let local_idx = (out_nodes.len() - base_len) as u32;
        out_nodes.push(LbcjNode {
            op,
            flags,
            arity,
            binfo,
            c0,
            c1,
            aux,
        });
        local_map.insert(key, local_idx);
    }

    let emitted = (out_nodes.len() - base_len) as u32;
    (emitted, raw_count, truncated)
}

#[inline]
fn expr_children(arena: &Arena, e: ExprId, out: &mut [Option<ExprId>; 3]) -> usize {
    match arena.expr_kind(e) {
        ExprKind::App { fn_expr, arg } => {
            out[0] = Some(fn_expr);
            out[1] = Some(arg);
            2
        }
        ExprKind::Lam {
            binder_type, body, ..
        }
        | ExprKind::Pi {
            binder_type, body, ..
        } => {
            out[0] = Some(binder_type);
            out[1] = Some(body);
            2
        }
        ExprKind::Let {
            ty, val, body, ..
        } => {
            out[0] = Some(ty);
            out[1] = Some(val);
            out[2] = Some(body);
            3
        }
        ExprKind::Proj { struct_expr, .. } => {
            out[0] = Some(struct_expr);
            1
        }
        _ => 0,
    }
}

// ============================================================================
// Stochastic Local Sub-DAG Masking (v_mask for 3-view LeJEPA)
// ============================================================================

/// Creates a stochastic masked sub-DAG view by dropping ~`mask_prob` (e.g. 0.30) of
/// non-root interior/leaf nodes into `OP_HOLE` while preserving exact post-order indices.
pub fn mask_postorder_dag(slice: &[LbcjNode], mask_prob: f64, rng: &mut u64) -> Vec<LbcjNode> {
    if slice.len() <= 2 {
        return slice.to_vec();
    }
    let mut out = slice.to_vec();
    let root_idx = slice.len() - 1;
    let thresh = (mask_prob.clamp(0.0, 0.8) * (u32::MAX as f64)) as u32;
    for i in 0..root_idx {
        let r = (splitmix64(rng) >> 32) as u32;
        if r < thresh {
            out[i] = LbcjNode {
                op: OP_HOLE,
                flags: 0,
                arity: 0,
                binfo: 0,
                c0: NO_CHILD,
                c1: NO_CHILD,
                aux: 0,
            };
        }
    }
    out
}

// ============================================================================
// Asymmetric Bottom-Up Structural Post-Order DAG Encoder + Exact Reverse BPTT
// ============================================================================

const CONST_BUCKETS: usize = 512;
const BVAR_BUCKETS: usize = 16;
const FLAG_BUCKETS: usize = 16;

/// Asymmetric post-order DAG neural encoder:
///   `h_u = tanh(E_op[op_u] + E_const[hash(aux_u)] + E_bvar[bvar_u] + E_flag[flags_u]
///               + W0 h_{c0} + W1 h_{c1} + W2 h_{c2} + b)`
///   `g   = [h_root || mean_u(h_u)]  in R^{2H}`
///   `z   = W_proj g + b_proj        in R^D`
///
/// Because `W0 != W1` (independently initialized & learned), `App(f, x)` and `App(x, f)`
/// produce strictly distinct embeddings even when their opcode histograms are identical.
#[derive(Clone, Debug)]
pub struct DagEncoder {
    pub h: usize,
    pub d: usize,
    pub e_op: Vec<f64>,    // [NUM_OPS, H]
    pub e_const: Vec<f64>, // [CONST_BUCKETS, H]
    pub e_bvar: Vec<f64>,  // [BVAR_BUCKETS, H]
    pub e_flag: Vec<f64>,  // [FLAG_BUCKETS, H]
    pub w0: Vec<f64>,      // [H, H] left / fn / ty child
    pub w1: Vec<f64>,      // [H, H] right / arg / body child
    pub w2: Vec<f64>,      // [H, H] let-body child
    pub b: Vec<f64>,       // [H]
    pub w_proj: Vec<f64>,  // [D, 2H]
    pub b_proj: Vec<f64>,  // [D]
}

#[derive(Clone, Debug)]
pub struct DagGrad {
    pub e_op: Vec<f64>,
    pub e_const: Vec<f64>,
    pub e_bvar: Vec<f64>,
    pub e_flag: Vec<f64>,
    pub w0: Vec<f64>,
    pub w1: Vec<f64>,
    pub w2: Vec<f64>,
    pub b: Vec<f64>,
    pub w_proj: Vec<f64>,
    pub b_proj: Vec<f64>,
}

/// Forward trace kept for one DAG slice during exact reverse-mode BPTT.
pub struct DagCache {
    pub states: Vec<f64>, // [L, H]
    pub mean_h: Vec<f64>, // [H]
    pub len: usize,
}

impl DagEncoder {
    pub fn new(hidden_dim: usize, latent_dim: usize, seed: u64) -> Self {
        let mut rng = seed;
        let h = hidden_dim;
        let d = latent_dim;
        let scale_e = 0.35 / (h as f64).sqrt();
        let scale_w = 0.45 / (h as f64).sqrt();
        let scale_p = 1.0 / ((2 * h) as f64).sqrt();

        let mut rand_vec = |n: usize, s: f64| -> Vec<f64> {
            (0..n).map(|_| rand_normal(&mut rng) * s).collect()
        };

        Self {
            h,
            d,
            e_op: rand_vec(NUM_OPS * h, scale_e),
            e_const: rand_vec(CONST_BUCKETS * h, scale_e),
            e_bvar: rand_vec(BVAR_BUCKETS * h, scale_e),
            e_flag: rand_vec(FLAG_BUCKETS * h, scale_e * 0.5),
            w0: rand_vec(h * h, scale_w),
            w1: rand_vec(h * h, scale_w),
            w2: rand_vec(h * h, scale_w * 0.5),
            b: vec![0.0; h],
            w_proj: rand_vec(d * 2 * h, scale_p),
            b_proj: vec![0.0; d],
        }
    }

    pub fn zero_grad(&self) -> DagGrad {
        DagGrad {
            e_op: vec![0.0; self.e_op.len()],
            e_const: vec![0.0; self.e_const.len()],
            e_bvar: vec![0.0; self.e_bvar.len()],
            e_flag: vec![0.0; self.e_flag.len()],
            w0: vec![0.0; self.w0.len()],
            w1: vec![0.0; self.w1.len()],
            w2: vec![0.0; self.w2.len()],
            b: vec![0.0; self.b.len()],
            w_proj: vec![0.0; self.w_proj.len()],
            b_proj: vec![0.0; self.b_proj.len()],
        }
    }

    /// Two-hash signed feature hashing over 512 buckets (`512 x 512 = 262,144` distinct symbol
    /// signatures with zero dynamic vocabulary growth, mitigating hash collisions on 10k+ decls).
    #[inline]
    fn const_buckets2(aux: u32) -> (usize, usize, f64) {
        let h1 = aux.wrapping_mul(0x9E37_79B1);
        let h2 = aux.wrapping_mul(0x85EB_CA6B) ^ (aux >> 13);
        let b1 = ((h1 >> 23) as usize) % CONST_BUCKETS;
        let b2 = ((h2 >> 16) as usize) % CONST_BUCKETS;
        let s2 = if (h2 & 1) == 0 { 1.0 } else { -1.0 };
        (b1, b2, s2)
    }

    /// Single cache-friendly topological post-order forward sweep.
    pub fn forward(&self, slice: &[LbcjNode]) -> (Vec<f64>, DagCache) {
        let h = self.h;
        let d = self.d;
        let l = slice.len();
        if l == 0 {
            return (
                self.b_proj.clone(),
                DagCache {
                    states: Vec::new(),
                    mean_h: vec![0.0; h],
                    len: 0,
                },
            );
        }

        let mut states = vec![0.0f64; l * h];
        let mut mean_h = vec![0.0f64; h];
        let mut acc = vec![0.0f64; h];

        for (u, node) in slice.iter().enumerate() {
            let op_idx = (node.op as usize).min(NUM_OPS - 1);
            let flag_idx = (node.flags as usize) & (FLAG_BUCKETS - 1);
            let op_row = &self.e_op[op_idx * h..(op_idx + 1) * h];
            let fl_row = &self.e_flag[flag_idx * h..(flag_idx + 1) * h];
            for j in 0..h {
                acc[j] = self.b[j] + op_row[j] + fl_row[j];
            }
            if node.op == 3 || node.op == 8 {
                let (b1, b2, s2) = Self::const_buckets2(node.aux);
                let r1 = &self.e_const[b1 * h..(b1 + 1) * h];
                let r2 = &self.e_const[b2 * h..(b2 + 1) * h];
                for j in 0..h {
                    acc[j] += core::f64::consts::FRAC_1_SQRT_2 * (r1[j] + s2 * r2[j]);
                }
            } else if node.op == 0 {
                let bb = (node.aux as usize).min(BVAR_BUCKETS - 1);
                let row = &self.e_bvar[bb * h..(bb + 1) * h];
                for j in 0..h {
                    acc[j] += row[j];
                }
            }

            if node.c0 != NO_CHILD {
                let c0 = node.c0 as usize;
                let hc = &states[c0 * h..(c0 + 1) * h];
                for j in 0..h {
                    let wrow = &self.w0[j * h..(j + 1) * h];
                    let mut s = 0.0;
                    for k in 0..h {
                        s += wrow[k] * hc[k];
                    }
                    acc[j] += s;
                }
            }
            if node.c1 != NO_CHILD {
                let c1 = node.c1 as usize;
                let hc = &states[c1 * h..(c1 + 1) * h];
                for j in 0..h {
                    let wrow = &self.w1[j * h..(j + 1) * h];
                    let mut s = 0.0;
                    for k in 0..h {
                        s += wrow[k] * hc[k];
                    }
                    acc[j] += s;
                }
            }
            if node.op == 7 && node.aux != NO_CHILD {
                let c2 = node.aux as usize;
                let hc = &states[c2 * h..(c2 + 1) * h];
                for j in 0..h {
                    let wrow = &self.w2[j * h..(j + 1) * h];
                    let mut s = 0.0;
                    for k in 0..h {
                        s += wrow[k] * hc[k];
                    }
                    acc[j] += s;
                }
            }

            let dst = &mut states[u * h..(u + 1) * h];
            for j in 0..h {
                let v = acc[j].tanh();
                dst[j] = v;
                mean_h[j] += v;
            }
        }

        let inv_l = 1.0 / (l as f64);
        for v in &mut mean_h {
            *v *= inv_l;
        }
        let root_h = &states[(l - 1) * h..l * h];
        let mut z = self.b_proj.clone();
        for o in 0..d {
            let prow = &self.w_proj[o * 2 * h..(o + 1) * 2 * h];
            let mut s = 0.0;
            for j in 0..h {
                s += prow[j] * root_h[j] + prow[h + j] * mean_h[j];
            }
            z[o] += s;
        }
        (
            z,
            DagCache {
                states,
                mean_h,
                len: l,
            },
        )
    }

    /// Exact reverse-mode backpropagation through the post-order DAG (1 backward pass).
    pub fn backward(
        &self,
        slice: &[LbcjNode],
        cache: &DagCache,
        dz: &[f64],
        grad: &mut DagGrad,
    ) {
        let h = self.h;
        let d = self.d;
        let l = cache.len;
        for o in 0..d {
            grad.b_proj[o] += dz[o];
        }
        if l == 0 {
            return;
        }

        let root_h = &cache.states[(l - 1) * h..l * h];
        let mut d_root = vec![0.0f64; h];
        let mut d_mean = vec![0.0f64; h];
        for o in 0..d {
            let g = dz[o];
            let prow = &self.w_proj[o * 2 * h..(o + 1) * 2 * h];
            let grow = &mut grad.w_proj[o * 2 * h..(o + 1) * 2 * h];
            for j in 0..h {
                grow[j] += g * root_h[j];
                grow[h + j] += g * cache.mean_h[j];
                d_root[j] += g * prow[j];
                d_mean[j] += g * prow[h + j];
            }
        }

        let inv_l = 1.0 / (l as f64);
        let mut d_states = vec![0.0f64; l * h];
        for u in 0..l {
            let dst = &mut d_states[u * h..(u + 1) * h];
            for j in 0..h {
                dst[j] = d_mean[j] * inv_l;
            }
        }
        let rdst = &mut d_states[(l - 1) * h..l * h];
        for j in 0..h {
            rdst[j] += d_root[j];
        }

        let mut delta = vec![0.0f64; h];
        for u in (0..l).rev() {
            let hu = &cache.states[u * h..(u + 1) * h];
            let dhu = &d_states[u * h..(u + 1) * h];
            for j in 0..h {
                delta[j] = dhu[j] * (1.0 - hu[j] * hu[j]);
                grad.b[j] += delta[j];
            }

            let node = &slice[u];
            let op_idx = (node.op as usize).min(NUM_OPS - 1);
            let flag_idx = (node.flags as usize) & (FLAG_BUCKETS - 1);
            for j in 0..h {
                grad.e_op[op_idx * h + j] += delta[j];
                grad.e_flag[flag_idx * h + j] += delta[j];
            }
            if node.op == 3 || node.op == 8 {
                let (b1, b2, s2) = Self::const_buckets2(node.aux);
                for j in 0..h {
                    let g = core::f64::consts::FRAC_1_SQRT_2 * delta[j];
                    grad.e_const[b1 * h + j] += g;
                    grad.e_const[b2 * h + j] += s2 * g;
                }
            } else if node.op == 0 {
                let bb = (node.aux as usize).min(BVAR_BUCKETS - 1);
                for j in 0..h {
                    grad.e_bvar[bb * h + j] += delta[j];
                }
            }

            if node.c0 != NO_CHILD {
                let c0 = node.c0 as usize;
                let hc = &cache.states[c0 * h..(c0 + 1) * h];
                let dhc = &mut d_states[c0 * h..(c0 + 1) * h];
                for j in 0..h {
                    let dj = delta[j];
                    let wrow = &self.w0[j * h..(j + 1) * h];
                    let grow = &mut grad.w0[j * h..(j + 1) * h];
                    for k in 0..h {
                        grow[k] += dj * hc[k];
                        dhc[k] += dj * wrow[k];
                    }
                }
            }
            if node.c1 != NO_CHILD {
                let c1 = node.c1 as usize;
                let hc = &cache.states[c1 * h..(c1 + 1) * h];
                let dhc = &mut d_states[c1 * h..(c1 + 1) * h];
                for j in 0..h {
                    let dj = delta[j];
                    let wrow = &self.w1[j * h..(j + 1) * h];
                    let grow = &mut grad.w1[j * h..(j + 1) * h];
                    for k in 0..h {
                        grow[k] += dj * hc[k];
                        dhc[k] += dj * wrow[k];
                    }
                }
            }
            if node.op == 7 && node.aux != NO_CHILD {
                let c2 = node.aux as usize;
                let hc = &cache.states[c2 * h..(c2 + 1) * h];
                let dhc = &mut d_states[c2 * h..(c2 + 1) * h];
                for j in 0..h {
                    let dj = delta[j];
                    let wrow = &self.w2[j * h..(j + 1) * h];
                    let grow = &mut grad.w2[j * h..(j + 1) * h];
                    for k in 0..h {
                        grow[k] += dj * hc[k];
                        dhc[k] += dj * wrow[k];
                    }
                }
            }
        }
    }
}

struct DagAdam {
    m: DagGrad,
    v: DagGrad,
    step: usize,
}

impl DagAdam {
    fn new(enc: &DagEncoder) -> Self {
        Self {
            m: enc.zero_grad(),
            v: enc.zero_grad(),
            step: 0,
        }
    }

    fn step(&mut self, enc: &mut DagEncoder, grad: &DagGrad, lr: f64, wd: f64) {
        self.step += 1;
        let b1 = 0.9f64;
        let b2 = 0.999f64;
        let bc1 = 1.0 - b1.powi(self.step as i32);
        let bc2 = 1.0 - b2.powi(self.step as i32);
        let upd = |w: &mut [f64], g: &[f64], m: &mut [f64], v: &mut [f64], apply_wd: bool| {
            for i in 0..w.len() {
                let gi = g[i].clamp(-5.0, 5.0);
                m[i] = b1 * m[i] + (1.0 - b1) * gi;
                v[i] = b2 * v[i] + (1.0 - b2) * gi * gi;
                let mh = m[i] / bc1;
                let vh = v[i] / bc2;
                let decay = if apply_wd { wd * w[i] } else { 0.0 };
                w[i] -= lr * (mh / (vh.sqrt() + 1e-8) + decay);
            }
        };
        upd(&mut enc.e_op, &grad.e_op, &mut self.m.e_op, &mut self.v.e_op, true);
        upd(&mut enc.e_const, &grad.e_const, &mut self.m.e_const, &mut self.v.e_const, true);
        upd(&mut enc.e_bvar, &grad.e_bvar, &mut self.m.e_bvar, &mut self.v.e_bvar, true);
        upd(&mut enc.e_flag, &grad.e_flag, &mut self.m.e_flag, &mut self.v.e_flag, true);
        upd(&mut enc.w0, &grad.w0, &mut self.m.w0, &mut self.v.w0, true);
        upd(&mut enc.w1, &grad.w1, &mut self.m.w1, &mut self.v.w1, true);
        upd(&mut enc.w2, &grad.w2, &mut self.m.w2, &mut self.v.w2, true);
        upd(&mut enc.b, &grad.b, &mut self.m.b, &mut self.v.b, false);
        upd(&mut enc.w_proj, &grad.w_proj, &mut self.m.w_proj, &mut self.v.w_proj, true);
        upd(&mut enc.b_proj, &grad.b_proj, &mut self.m.b_proj, &mut self.v.b_proj, false);
    }
}

// ============================================================================
// 17-Point Epps–Pulley SIGReg (Global & Stratified by DeclKind)
// ============================================================================

/// Exact 17-point trapezoidal quadrature over `t in [0, 3.0]` with Gaussian spectral
/// weight `rho(t) = exp(-t^2 / 2)`, matching Balestriero & LeCun's LeJEPA reference.
pub struct EppsPulley17 {
    pub t: [f64; 17],
    pub phi: [f64; 17],
    pub weights: [f64; 17],
}

impl EppsPulley17 {
    pub fn new(t_max: f64) -> Self {
        let mut t = [0.0f64; 17];
        let mut phi = [0.0f64; 17];
        let mut weights = [0.0f64; 17];
        let dt = t_max / 16.0;
        for q in 0..17 {
            let tq = (q as f64) * dt;
            let p = (-0.5 * tq * tq).exp();
            let trap = if q == 0 || q == 16 { 0.5 * dt } else { dt };
            t[q] = tq;
            phi[q] = p;
            weights[q] = trap * p;
        }
        Self { t, phi, weights }
    }

    /// Evaluates Epps–Pulley SIGReg over rows `indices` of `z` (`[N, D]`) along `M` unit slices
    /// `dirs` (`[M, D]`), adding `scale * d(SIGReg)/dZ` into `dz`.
    /// When `center_subset` is true, regularizes the stratum-centered residuals `z_i - mu_S`
    /// with exact backpropagation through the subset mean `mu_S`, keeping each stratum
    /// isotropic `N(0, I_d)` while preserving inter-stratum centroid separation (`KindSp`).
    #[allow(clippy::too_many_arguments)]
    pub fn loss_and_grad_subset_ex(
        &self,
        z: &[f64],
        d: usize,
        indices: &[usize],
        dirs: &[f64],
        num_slices: usize,
        scale: f64,
        center_subset: bool,
        dz: &mut [f64],
    ) -> f64 {
        let b = indices.len();
        if b < 2 || num_slices == 0 {
            return 0.0;
        }
        let inv_b = 1.0 / (b as f64);
        let inv_m = 1.0 / (num_slices as f64);
        let mut u = vec![0.0f64; b];
        let mut du = vec![0.0f64; b];
        let mut total = 0.0f64;

        for m in 0..num_slices {
            let dir = &dirs[m * d..(m + 1) * d];
            let mut u_sum = 0.0;
            for (bi, &row) in indices.iter().enumerate() {
                let zr = &z[row * d..(row + 1) * d];
                let mut dot = 0.0;
                for j in 0..d {
                    dot += zr[j] * dir[j];
                }
                u[bi] = dot;
                u_sum += dot;
                du[bi] = 0.0;
            }
            if center_subset {
                let u_mean = u_sum * inv_b;
                for bi in 0..b {
                    u[bi] -= u_mean;
                }
            }

            let mut slice_loss = 0.0f64;
            for q in 0..17 {
                let tq = self.t[q];
                let wq = self.weights[q];
                let mut c_sum = 0.0;
                let mut s_sum = 0.0;
                for bi in 0..b {
                    let ang = tq * u[bi];
                    c_sum += ang.cos();
                    s_sum += ang.sin();
                }
                let ecf_re = c_sum * inv_b;
                let ecf_im = s_sum * inv_b;
                let dr = ecf_re - self.phi[q];
                slice_loss += wq * (dr * dr + ecf_im * ecf_im);

                let coeff = 2.0 * wq * tq * inv_b;
                for bi in 0..b {
                    let ang = tq * u[bi];
                    du[bi] += coeff * (-dr * ang.sin() + ecf_im * ang.cos());
                }
            }
            total += slice_loss * inv_m;

            if center_subset {
                // Exact Jacobian through mean subtraction: dL/du_i = dL/du_tilde_i - mean(dL/du_tilde).
                let du_mean = du.iter().sum::<f64>() * inv_b;
                for bi in 0..b {
                    du[bi] -= du_mean;
                }
            }

            let gscale = scale * inv_m;
            for (bi, &row) in indices.iter().enumerate() {
                let g = du[bi] * gscale;
                let dzr = &mut dz[row * d..(row + 1) * d];
                for j in 0..d {
                    dzr[j] += g * dir[j];
                }
            }
        }
        total
    }

    #[allow(clippy::too_many_arguments)]
    pub fn loss_and_grad_subset(
        &self,
        z: &[f64],
        d: usize,
        indices: &[usize],
        dirs: &[f64],
        num_slices: usize,
        scale: f64,
        dz: &mut [f64],
    ) -> f64 {
        self.loss_and_grad_subset_ex(z, d, indices, dirs, num_slices, scale, false, dz)
    }
}

fn sample_unit_slices(d: usize, num_slices: usize, rng: &mut u64) -> Vec<f64> {
    let mut dirs = vec![0.0f64; num_slices * d];
    for m in 0..num_slices {
        let row = &mut dirs[m * d..(m + 1) * d];
        let mut n2 = 0.0;
        for j in 0..d {
            let v = rand_normal(rng);
            row[j] = v;
            n2 += v * v;
        }
        let inv = 1.0 / n2.sqrt().max(1e-12);
        for v in row {
            *v *= inv;
        }
    }
    dirs
}

// ============================================================================
// Stratified vs Global LeJEPA Training + 4 Downstream Probes
// ============================================================================

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum SigRegMode {
    None,
    Global,
    StratifiedRaw,
    StratifiedCentered,
}

#[derive(Clone, Debug, Default)]
pub struct PremiseEvalReport {
    pub num_eval_theorems: usize,
    pub num_candidates: usize,
    pub cos_r10: f64,
    pub cos_r50: f64,
    pub cos_mrr: f64,
    pub bilin_r10: f64,
    pub bilin_r50: f64,
    pub bilin_mrr: f64,
    pub random_r10: f64,
    pub random_r50: f64,
}

#[derive(Clone, Debug)]
pub struct DagLejepaConfig {
    pub hidden_dim: usize,
    pub latent_dim: usize,
    pub epochs: usize,
    pub batch_size: usize,
    pub num_slices: usize,
    pub lam: f64,
    pub lr: f64,
    pub mask_prob: f64,
    pub mode: SigRegMode,
    pub seed: u64,
}

#[derive(Clone, Debug)]
pub struct DagLejepaRunReport {
    pub label: String,
    pub test_pred_mse: f64,
    pub sigreg_global: f64,
    pub sigreg_stratified: f64,
    pub effective_rank: f64,
    pub inter_stratum_sep: f64,
    pub recall_at_1: f64,
    pub recall_at_10: f64,
    pub mrr: f64,
    pub anomaly_auroc: f64,
    pub unused_hyp_auroc: f64,
    pub unused_hyp_n_pos: usize,
    pub unused_hyp_n_neg: usize,
    pub complexity_probe_r2: f64,
    pub complexity_probe_mae: f64,
    pub premise_eval: PremiseEvalReport,
    pub train_ms: f64,
    pub dedup_examples: Vec<(String, String, f64)>,
}

#[derive(Clone, Debug)]
pub struct DagLejepaAblation {
    pub total_paired_decls: usize,
    pub train_decls: usize,
    pub test_decls: usize,
    pub hidden_dim: usize,
    pub latent_dim: usize,
    pub non_commutativity_delta: f64,
    pub runs: Vec<DagLejepaRunReport>,
}

/// Maps Lean `DeclKind` into coarse structural strata (`0=Theorem`, `1=Def/Opaque`, `2=Other`).
#[inline]
fn kind_stratum(kind: u8) -> usize {
    match kind {
        2 => 0,     // Theorem (Prop proofs)
        1 | 3 => 1, // Def / Opaque (computational Type terms)
        _ => 2,     // Axiom / Induct / Ctor / Rec / Quot
    }
}

pub fn train_and_eval_dag_lejepa(
    dataset: &LbcjDataset,
    cfg: &DagLejepaConfig,
    label: &str,
    train_ids: &[usize],
    test_ids: &[usize],
) -> (DagEncoder, DagLejepaRunReport) {
    let t0 = Instant::now();
    let mut rng = cfg.seed;
    let mut enc = DagEncoder::new(cfg.hidden_dim, cfg.latent_dim, cfg.seed ^ 0xA5A5_5A5A);
    let mut adam = DagAdam::new(&enc);
    let ep17 = EppsPulley17::new(3.0);

    let d = cfg.latent_dim;
    let batch_sz = cfg.batch_size.min(train_ids.len()).max(2);
    let mut order: Vec<usize> = train_ids.to_vec();

    for epoch in 0..cfg.epochs {
        // Fisher-Yates shuffle each epoch.
        for i in (1..order.len()).rev() {
            let j = (splitmix64(&mut rng) as usize) % (i + 1);
            order.swap(i, j);
        }
        let lr = cfg.lr * 0.5 * (1.0 + (core::f64::consts::PI * epoch as f64 / cfg.epochs.max(1) as f64).cos());

        for chunk in order.chunks(batch_sz) {
            let b = chunk.len();
            if b < 8 {
                continue;
            }
            let dirs = sample_unit_slices(d, cfg.num_slices, &mut rng);

            // 3 views per declaration: v_type, v_proof, v_mask(proof)
            let mut z0 = vec![0.0f64; b * d];
            let mut z1 = vec![0.0f64; b * d];
            let mut z2 = vec![0.0f64; b * d];
            let mut c0s = Vec::with_capacity(b);
            let mut c1s = Vec::with_capacity(b);
            let mut c2s = Vec::with_capacity(b);
            let mut masked_views: Vec<Vec<LbcjNode>> = Vec::with_capacity(b);

            for (bi, &di) in chunk.iter().enumerate() {
                let decl = &dataset.decls[di];
                let t_slice = dataset.type_slice(decl);
                let p_slice = dataset.proof_slice(decl);
                let m_slice = mask_postorder_dag(p_slice, cfg.mask_prob, &mut rng);

                let (zt, ct) = enc.forward(t_slice);
                let (zp, cp) = enc.forward(p_slice);
                let (zm, cm) = enc.forward(&m_slice);

                z0[bi * d..(bi + 1) * d].copy_from_slice(&zt);
                z1[bi * d..(bi + 1) * d].copy_from_slice(&zp);
                z2[bi * d..(bi + 1) * d].copy_from_slice(&zm);
                c0s.push(ct);
                c1s.push(cp);
                c2s.push(cm);
                masked_views.push(m_slice);
            }

            // Prediction loss: (1 - lam) * mean_{b,v} ||z_{b,v} - zbar_b||^2
            let mut dz0 = vec![0.0f64; b * d];
            let mut dz1 = vec![0.0f64; b * d];
            let mut dz2 = vec![0.0f64; b * d];
            let pred_scale = (1.0 - cfg.lam) * 2.0 / ((b * 3 * d) as f64);
            for bi in 0..b {
                for j in 0..d {
                    let idx = bi * d + j;
                    let mean = (z0[idx] + z1[idx] + z2[idx]) / 3.0;
                    dz0[idx] = pred_scale * (z0[idx] - mean);
                    dz1[idx] = pred_scale * (z1[idx] - mean);
                    dz2[idx] = pred_scale * (z2[idx] - mean);
                }
            }

            // SIGReg regularization (None, Global, or Stratified by DeclKind).
            if cfg.mode != SigRegMode::None && cfg.lam > 0.0 {
                // Scale SIGReg gradient by `B` (consistent with Epps–Pulley `* B` statistic,
                // damped softly so Adam step size stays stable across batch sizes).
                let reg_w = cfg.lam * (b as f64).sqrt() / 3.0;
                match cfg.mode {
                    SigRegMode::None => {}
                    SigRegMode::Global => {
                        let all_idx: Vec<usize> = (0..b).collect();
                        ep17.loss_and_grad_subset(&z0, d, &all_idx, &dirs, cfg.num_slices, reg_w, &mut dz0);
                        ep17.loss_and_grad_subset(&z1, d, &all_idx, &dirs, cfg.num_slices, reg_w, &mut dz1);
                        ep17.loss_and_grad_subset(&z2, d, &all_idx, &dirs, cfg.num_slices, reg_w, &mut dz2);
                    }
                    SigRegMode::StratifiedRaw | SigRegMode::StratifiedCentered => {
                        let center = cfg.mode == SigRegMode::StratifiedCentered;
                        let mut strata: [Vec<usize>; 3] = [Vec::new(), Vec::new(), Vec::new()];
                        for (bi, &di) in chunk.iter().enumerate() {
                            strata[kind_stratum(dataset.decls[di].decl_kind)].push(bi);
                        }
                        let active: Vec<&Vec<usize>> =
                            strata.iter().filter(|s| s.len() >= 16).collect();
                        if active.is_empty() {
                            let all_idx: Vec<usize> = (0..b).collect();
                            ep17.loss_and_grad_subset_ex(&z0, d, &all_idx, &dirs, cfg.num_slices, reg_w, center, &mut dz0);
                            ep17.loss_and_grad_subset_ex(&z1, d, &all_idx, &dirs, cfg.num_slices, reg_w, center, &mut dz1);
                            ep17.loss_and_grad_subset_ex(&z2, d, &all_idx, &dirs, cfg.num_slices, reg_w, center, &mut dz2);
                        } else {
                            for st in &active {
                                let sw = reg_w * (st.len() as f64 / b as f64);
                                ep17.loss_and_grad_subset_ex(&z0, d, st, &dirs, cfg.num_slices, sw, center, &mut dz0);
                                ep17.loss_and_grad_subset_ex(&z1, d, st, &dirs, cfg.num_slices, sw, center, &mut dz1);
                                ep17.loss_and_grad_subset_ex(&z2, d, st, &dirs, cfg.num_slices, sw, center, &mut dz2);
                            }
                        }
                    }
                }
            }

            let mut grad = enc.zero_grad();
            for (bi, &di) in chunk.iter().enumerate() {
                let decl = &dataset.decls[di];
                enc.backward(
                    dataset.type_slice(decl),
                    &c0s[bi],
                    &dz0[bi * d..(bi + 1) * d],
                    &mut grad,
                );
                enc.backward(
                    dataset.proof_slice(decl),
                    &c1s[bi],
                    &dz1[bi * d..(bi + 1) * d],
                    &mut grad,
                );
                enc.backward(
                    &masked_views[bi],
                    &c2s[bi],
                    &dz2[bi * d..(bi + 1) * d],
                    &mut grad,
                );
            }
            adam.step(&mut enc, &grad, lr, 1e-4);
        }
    }

    let train_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let report = evaluate_dag_lejepa(dataset, &enc, label, train_ids, test_ids, train_ms);
    (enc, report)
}

fn evaluate_dag_lejepa(
    dataset: &LbcjDataset,
    enc: &DagEncoder,
    label: &str,
    train_ids: &[usize],
    test_ids: &[usize],
    train_ms: f64,
) -> DagLejepaRunReport {
    let d = enc.d;
    let n_te = test_ids.len();
    let mut zt_te = vec![0.0f64; n_te * d];
    let mut zp_te = vec![0.0f64; n_te * d];
    let mut pred_mse = 0.0f64;
    let mut clean_res = Vec::with_capacity(n_te);
    let mut test_strata = Vec::with_capacity(n_te);
    let mut unused_scores = Vec::new();
    let mut normal_scores = Vec::new();

    for (i, &di) in test_ids.iter().enumerate() {
        let decl = &dataset.decls[di];
        let (zt, _) = enc.forward(dataset.type_slice(decl));
        let (zp, _) = enc.forward(dataset.proof_slice(decl));
        zt_te[i * d..(i + 1) * d].copy_from_slice(&zt);
        zp_te[i * d..(i + 1) * d].copy_from_slice(&zp);
        let mut sq = 0.0;
        for j in 0..d {
            let diff = zt[j] - zp[j];
            sq += diff * diff;
        }
        pred_mse += sq / (d as f64);
        clean_res.push(sq);
        test_strata.push(kind_stratum(decl.decl_kind));
        if decl.decl_kind == 2 {
            if (decl.decl_flags & DECL_FLAG_UNUSED_HYP) != 0 {
                unused_scores.push(sq);
            } else {
                normal_scores.push(sq);
            }
        }
    }
    pred_mse /= n_te.max(1) as f64;

    // Evaluate global & stratified Epps–Pulley SIGReg + effective rank on held-out z_type.
    let ep17 = EppsPulley17::new(3.0);
    let mut erng = 0xCAFE_BABE_1234_5678u64;
    let eval_dirs = sample_unit_slices(d, 256, &mut erng);
    let mut dummy_dz = vec![0.0f64; n_te * d];
    let all_idx: Vec<usize> = (0..n_te).collect();
    let sigreg_global = ep17.loss_and_grad_subset(&zt_te, d, &all_idx, &eval_dirs, 256, 0.0, &mut dummy_dz);

    let mut strata: [Vec<usize>; 3] = [Vec::new(), Vec::new(), Vec::new()];
    for (i, &s) in test_strata.iter().enumerate() {
        strata[s].push(i);
    }
    let mut sigreg_strat = 0.0f64;
    let mut strat_w = 0.0f64;
    for st in &strata {
        if st.len() >= 16 {
            let v = ep17.loss_and_grad_subset_ex(&zt_te, d, st, &eval_dirs, 256, 0.0, true, &mut dummy_dz);
            sigreg_strat += v * (st.len() as f64);
            strat_w += st.len() as f64;
        }
    }
    let sigreg_stratified = if strat_w > 0.0 { sigreg_strat / strat_w } else { sigreg_global };
    let effective_rank = compute_effective_rank(&zt_te, n_te, d);

    // Inter-stratum centroid separation between Theorem (0) and Def (1), normalized by avg within-stratum std.
    let inter_stratum_sep = compute_inter_stratum_sep(&zt_te, d, &strata[0], &strata[1]);

    // 1. Premise / Statement-to-Proof Retrieval over a 500-item held-out pool (or full test if smaller).
    let pool = n_te.min(500);
    let mut r1 = 0usize;
    let mut r10 = 0usize;
    let mut mrr_sum = 0.0f64;
    let norm_rows = |mat: &[f64], count: usize| -> Vec<f64> {
        let mut out = vec![0.0f64; count * d];
        for i in 0..count {
            let src = &mat[i * d..(i + 1) * d];
            let n = src.iter().map(|x| x * x).sum::<f64>().sqrt().max(1e-12);
            for j in 0..d {
                out[i * d + j] = src[j] / n;
            }
        }
        out
    };
    let zt_n = norm_rows(&zt_te, pool);
    let zp_n = norm_rows(&zp_te, pool);
    for i in 0..pool {
        let mut self_sim = 0.0;
        for j in 0..d {
            self_sim += zt_n[i * d + j] * zp_n[i * d + j];
        }
        let mut rank = 1usize;
        for k in 0..pool {
            if k == i {
                continue;
            }
            let mut sim = 0.0;
            for j in 0..d {
                sim += zt_n[i * d + j] * zp_n[k * d + j];
            }
            if sim > self_sim {
                rank += 1;
            }
        }
        if rank == 1 {
            r1 += 1;
        }
        if rank <= 10 {
            r10 += 1;
        }
        mrr_sum += 1.0 / (rank as f64);
    }

    // 2. Zero-Supervision Anomaly AUROC: clean vs circularly-mismatched proof pairs.
    let mut mis_res = Vec::with_capacity(n_te);
    let shift = (n_te / 2).max(1);
    for i in 0..n_te {
        let k = (i + shift) % n_te;
        let mut sq = 0.0;
        for j in 0..d {
            let diff = zt_te[i * d + j] - zp_te[k * d + j];
            sq += diff * diff;
        }
        mis_res.push(sq);
    }
    let anomaly_auroc = compute_auroc(&clean_res, &mis_res);

    // 2b. Natural UNUSED_HYP AUROC over ALL held-out theorems in the full dataset (not just the
    // small test slice), so rare real UNUSED_HYP flags (~1.5% of corpus) have full statistical power.
    let train_set: HashSet<usize> = train_ids.iter().copied().collect();
    let mut nat_unused_res = Vec::new();
    let mut nat_normal_res = Vec::new();
    let mut normal_stride = 0usize;
    for (di, decl) in dataset.decls.iter().enumerate() {
        if train_set.contains(&di) || decl.decl_kind != 2 || decl.type_node_len == 0 || decl.proof_node_len == 0 {
            continue;
        }
        let is_unused = (decl.decl_flags & DECL_FLAG_UNUSED_HYP) != 0;
        if !is_unused {
            normal_stride += 1;
            if nat_normal_res.len() >= 1_500 || (dataset.decls.len() > 6_000 && !normal_stride.is_multiple_of(8)) {
                continue;
            }
        }
        let (zt, _) = enc.forward(dataset.type_slice(decl));
        let (zp, _) = enc.forward(dataset.proof_slice(decl));
        let sq: f64 = zt.iter().zip(zp.iter()).map(|(a, b)| (a - b) * (a - b)).sum();
        if is_unused {
            nat_unused_res.push(sq);
        } else {
            nat_normal_res.push(sq);
        }
    }
    let unused_hyp_n_pos = nat_unused_res.len();
    let unused_hyp_n_neg = nat_normal_res.len();
    let unused_hyp_auroc = if unused_hyp_n_pos >= 4 && unused_hyp_n_neg >= 4 {
        compute_auroc(&nat_normal_res, &nat_unused_res)
    } else if unused_scores.len() >= 4 && normal_scores.len() >= 4 {
        compute_auroc(&normal_scores, &unused_scores)
    } else {
        0.5
    };

    // 3. True Proof-Free Premise Selection (type -> prior proof_deps without seeing v_proof).
    let premise_eval = eval_proof_deps_premise_selection(dataset, enc, train_ids, test_ids);

    // 4. Pre-Apoptosis Proof Complexity Linear Probe: frozen z_type -> log(1 + raw_proof_nodes).
    let (complexity_probe_r2, complexity_probe_mae) =
        fit_and_eval_complexity_probe(dataset, enc, train_ids, test_ids, &zt_te);

    // 4. Cross-Declaration Structural Deduplication: top-3 closest distinct-name pairs in z_type.
    let mut dedup_examples: Vec<(String, String, f64)> = Vec::new();
    let scan = pool.min(200);
    for i in 0..scan {
        let mut best_k = None;
        let mut best_sim = -2.0f64;
        for k in (i + 1)..scan {
            let mut sim = 0.0;
            for j in 0..d {
                sim += zt_n[i * d + j] * zt_n[k * d + j];
            }
            if sim > best_sim && sim < 0.99999 {
                best_sim = sim;
                best_k = Some(k);
            }
        }
        if let Some(k) = best_k {
            let n1 = dataset
                .decl_names
                .get(test_ids[i])
                .cloned()
                .unwrap_or_else(|| format!("c{}", dataset.decls[test_ids[i]].const_id));
            let n2 = dataset
                .decl_names
                .get(test_ids[k])
                .cloned()
                .unwrap_or_else(|| format!("c{}", dataset.decls[test_ids[k]].const_id));
            if n1 != n2 {
                dedup_examples.push((n1, n2, best_sim));
            }
        }
    }
    dedup_examples.sort_by(|a, b| b.2.total_cmp(&a.2));
    dedup_examples.truncate(3);

    DagLejepaRunReport {
        label: label.to_string(),
        test_pred_mse: pred_mse,
        sigreg_global,
        sigreg_stratified,
        effective_rank,
        inter_stratum_sep,
        recall_at_1: 100.0 * (r1 as f64) / (pool.max(1) as f64),
        recall_at_10: 100.0 * (r10 as f64) / (pool.max(1) as f64),
        mrr: mrr_sum / (pool.max(1) as f64),
        anomaly_auroc,
        unused_hyp_auroc,
        unused_hyp_n_pos,
        unused_hyp_n_neg,
        complexity_probe_r2,
        complexity_probe_mae,
        premise_eval,
        train_ms,
        dedup_examples,
    }
}

/// Evaluates genuine proof-free premise selection directly on the `.lbcj` dependency graph:
/// given a held-out theorem's `PermArena` `z_type` (never touching `v_proof`), rank all prior
/// `Def`/`Theorem`/`Opaque` `PermArena` declarations in the candidate library by:
/// 1. Zero-shot cosine similarity `cos(z_goal, z_prem)`
/// 2. Frozen-latent bilinear head `z_goal^T W z_prem` fit via InfoNCE on train-split `proof_deps`
///
/// Strictly enforces causal ordering (`cand_decl_idx < goal_decl_idx`) so future lemmas can
/// never leak into the candidate pool.
fn eval_proof_deps_premise_selection(
    dataset: &LbcjDataset,
    enc: &DagEncoder,
    train_ids: &[usize],
    test_ids: &[usize],
) -> PremiseEvalReport {
    let d = enc.d;
    let mut cid_to_idx: HashMap<u32, usize> = HashMap::with_capacity(dataset.decls.len());
    for (idx, decl) in dataset.decls.iter().enumerate() {
        cid_to_idx.insert(decl.const_id, idx);
    }

    // Count how often each Def/Theorem/Opaque declaration is cited in any `proof_deps` slice,
    // and build a library of the top 1,500 most-cited mathematical lemma/def premises.
    let mut cite_freq: HashMap<usize, u32> = HashMap::new();
    for decl in &dataset.decls {
        if decl.decl_kind != 2 || decl.proof_dep_len == 0 {
            continue;
        }
        let s = decl.proof_dep_off as usize;
        let e = s + decl.proof_dep_len as usize;
        for &cid in &dataset.deps[s..e] {
            if let Some(&pidx) = cid_to_idx.get(&cid) {
                let pk = dataset.decls[pidx].decl_kind;
                if (pk == 1 || pk == 2 || pk == 3) && dataset.decls[pidx].type_node_len > 0 {
                    *cite_freq.entry(pidx).or_insert(0) += 1;
                }
            }
        }
    }
    let mut cands: Vec<(usize, u32)> = cite_freq.into_iter().collect();
    cands.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    cands.truncate(1_500);
    let cand_decls: Vec<usize> = cands.into_iter().map(|(idx, _)| idx).collect();
    let n_cand = cand_decls.len();
    if n_cand < 20 {
        return PremiseEvalReport::default();
    }
    let mut decl_to_cand: HashMap<usize, usize> = HashMap::with_capacity(n_cand);
    for (ci, &di) in cand_decls.iter().enumerate() {
        decl_to_cand.insert(di, ci);
    }

    // Encode candidate PermArena `z_type` once (raw and L2-normalized).
    let mut cand_z = vec![0.0f64; n_cand * d];
    let mut cand_zn = vec![0.0f64; n_cand * d];
    for (ci, &di) in cand_decls.iter().enumerate() {
        let (z, _) = enc.forward(dataset.type_slice(&dataset.decls[di]));
        let n = z.iter().map(|x| x * x).sum::<f64>().sqrt().max(1e-12);
        for j in 0..d {
            cand_z[ci * d + j] = z[j];
            cand_zn[ci * d + j] = z[j] / n;
        }
    }

    // Helper: collect causal prior candidate premises for a theorem `di`.
    let prior_true_cands = |di: usize| -> Vec<usize> {
        let decl = &dataset.decls[di];
        let s = decl.proof_dep_off as usize;
        let e = s + decl.proof_dep_len as usize;
        let mut out = Vec::new();
        for &cid in &dataset.deps[s..e] {
            if let Some(&pidx) = cid_to_idx.get(&cid)
                && pidx < di
                && let Some(&ci) = decl_to_cand.get(&pidx)
                && !out.contains(&ci)
            {
                out.push(ci);
            }
        }
        out
    };

    // Build train (goal_z, pos_cand_idx) pairs for the lightweight d x d bilinear head W.
    let mut tr_goals: Vec<(Vec<f64>, Vec<usize>, usize)> = Vec::new();
    for &di in train_ids {
        if dataset.decls[di].decl_kind != 2 {
            continue;
        }
        let pos = prior_true_cands(di);
        if !pos.is_empty() {
            let (z, _) = enc.forward(dataset.type_slice(&dataset.decls[di]));
            let n = z.iter().map(|x| x * x).sum::<f64>().sqrt().max(1e-12);
            let zn: Vec<f64> = z.into_iter().map(|x| x / n).collect();
            tr_goals.push((zn, pos, di));
        }
    }

    // Initialize W = I_d (starts exactly at cosine similarity) and train with sampled InfoNCE.
    let mut w = vec![0.0f64; d * d];
    for i in 0..d {
        w[i * d + i] = 1.0;
    }
    let mut m_w = vec![0.0f64; d * d];
    let mut v_w = vec![0.0f64; d * d];
    let mut rng = 0xD1CE_CAFE_F00D_1234u64;
    let n_neg = 32usize.min(n_cand - 1);
    let temp = 0.25f64;
    let mut adam_step = 0i32;

    if !tr_goals.is_empty() {
        for _epoch in 0..8 {
            let mut gw = vec![0.0f64; d * d];
            let mut count = 0usize;
            for (gz, pos_list, goal_di) in &tr_goals {
                // Compute W^T gz once per goal (actually gz^T W = row vector)
                let mut g_proj = vec![0.0f64; d];
                for j in 0..d {
                    let mut s = 0.0;
                    for i in 0..d {
                        s += gz[i] * w[i * d + j];
                    }
                    g_proj[j] = s;
                }
                for &pos_ci in pos_list.iter().take(4) {
                    // Sample n_neg negatives strictly prior to goal_di (or random fallback).
                    let mut cands_idx = Vec::with_capacity(1 + n_neg);
                    cands_idx.push(pos_ci);
                    let mut tries = 0usize;
                    while cands_idx.len() < 1 + n_neg && tries < n_neg * 4 {
                        tries += 1;
                        let ci = (splitmix64(&mut rng) as usize) % n_cand;
                        if cand_decls[ci] < *goal_di && !pos_list.contains(&ci) {
                            cands_idx.push(ci);
                        }
                    }
                    if cands_idx.len() < 2 {
                        continue;
                    }
                    let mut logits = Vec::with_capacity(cands_idx.len());
                    let mut max_l = f64::NEG_INFINITY;
                    for &ci in &cands_idx {
                        let pz = &cand_zn[ci * d..(ci + 1) * d];
                        let mut dot = 0.0;
                        for j in 0..d {
                            dot += g_proj[j] * pz[j];
                        }
                        let l = dot / temp;
                        if l > max_l {
                            max_l = l;
                        }
                        logits.push(l);
                    }
                    let mut exp_sum = 0.0;
                    for l in &mut logits {
                        *l = (*l - max_l).exp();
                        exp_sum += *l;
                    }
                    let inv_s = 1.0 / exp_sum.max(1e-12);
                    // dL/d(g_proj) = (1/temp) * sum_k (p_k - y_k) * pz_k
                    let mut dp = vec![0.0f64; d];
                    for (k, &ci) in cands_idx.iter().enumerate() {
                        let prob = logits[k] * inv_s;
                        let coeff = (prob - if k == 0 { 1.0 } else { 0.0 }) / temp;
                        let pz = &cand_zn[ci * d..(ci + 1) * d];
                        for j in 0..d {
                            dp[j] += coeff * pz[j];
                        }
                    }
                    for i in 0..d {
                        for j in 0..d {
                            gw[i * d + j] += gz[i] * dp[j];
                        }
                    }
                    count += 1;
                }
            }
            if count > 0 {
                adam_step += 1;
                let inv_c = 1.0 / (count as f64);
                let b1 = 0.9f64;
                let b2 = 0.999f64;
                let bc1 = 1.0 - b1.powi(adam_step);
                let bc2 = 1.0 - b2.powi(adam_step);
                for idx in 0..(d * d) {
                    let g = gw[idx] * inv_c + 1e-3 * w[idx];
                    m_w[idx] = b1 * m_w[idx] + (1.0 - b1) * g;
                    v_w[idx] = b2 * v_w[idx] + (1.0 - b2) * g * g;
                    w[idx] -= 0.05 * (m_w[idx] / bc1) / ((v_w[idx] / bc2).sqrt() + 1e-8);
                }
            }
        }
    }

    // Evaluate both Zero-Shot Cosine and Bilinear Head on held-out test theorems.
    let mut n_eval = 0usize;
    let mut cos_r10_sum = 0.0;
    let mut cos_r50_sum = 0.0;
    let mut cos_mrr_sum = 0.0;
    let mut bil_r10_sum = 0.0;
    let mut bil_r50_sum = 0.0;
    let mut bil_mrr_sum = 0.0;
    let mut rand_r10_sum = 0.0;
    let mut rand_r50_sum = 0.0;

    for &di in test_ids {
        if dataset.decls[di].decl_kind != 2 {
            continue;
        }
        let pos = prior_true_cands(di);
        if pos.is_empty() {
            continue;
        }
        let prior_cands: Vec<usize> = (0..n_cand).filter(|&ci| cand_decls[ci] < di).collect();
        if prior_cands.len() < 50 {
            continue;
        }

        let (z, _) = enc.forward(dataset.type_slice(&dataset.decls[di]));
        let n = z.iter().map(|x| x * x).sum::<f64>().sqrt().max(1e-12);
        let gz: Vec<f64> = z.into_iter().map(|x| x / n).collect();
        let mut g_proj = vec![0.0f64; d];
        for j in 0..d {
            let mut s = 0.0;
            for i in 0..d {
                s += gz[i] * w[i * d + j];
            }
            g_proj[j] = s;
        }

        let mut cos_scores: Vec<(f64, usize)> = Vec::with_capacity(prior_cands.len());
        let mut bil_scores: Vec<(f64, usize)> = Vec::with_capacity(prior_cands.len());
        for &ci in &prior_cands {
            let pz = &cand_zn[ci * d..(ci + 1) * d];
            let mut cs = 0.0;
            let mut bs = 0.0;
            for j in 0..d {
                cs += gz[j] * pz[j];
                bs += g_proj[j] * pz[j];
            }
            cos_scores.push((cs, ci));
            bil_scores.push((bs, ci));
        }

        let score_ranking = |scores: &mut Vec<(f64, usize)>| -> (f64, f64, f64) {
            scores.sort_by(|a, b| b.0.total_cmp(&a.0));
            let mut hit10 = 0usize;
            let mut hit50 = 0usize;
            let mut best_rank = usize::MAX;
            for (r, &(_, ci)) in scores.iter().enumerate() {
                if pos.contains(&ci) {
                    if r < 10 {
                        hit10 += 1;
                    }
                    if r < 50 {
                        hit50 += 1;
                    }
                    if r + 1 < best_rank {
                        best_rank = r + 1;
                    }
                }
            }
            let denom = pos.len() as f64;
            let mrr = if best_rank < usize::MAX {
                1.0 / (best_rank as f64)
            } else {
                0.0
            };
            (hit10 as f64 / denom, hit50 as f64 / denom, mrr)
        };

        let (cr10, cr50, cmrr) = score_ranking(&mut cos_scores);
        let (br10, br50, bmrr) = score_ranking(&mut bil_scores);
        cos_r10_sum += cr10;
        cos_r50_sum += cr50;
        cos_mrr_sum += cmrr;
        bil_r10_sum += br10;
        bil_r50_sum += br50;
        bil_mrr_sum += bmrr;
        rand_r10_sum += 10.0 / (prior_cands.len() as f64);
        rand_r50_sum += 50.0 / (prior_cands.len() as f64);
        n_eval += 1;
    }

    let nf = n_eval.max(1) as f64;
    PremiseEvalReport {
        num_eval_theorems: n_eval,
        num_candidates: n_cand,
        cos_r10: 100.0 * cos_r10_sum / nf,
        cos_r50: 100.0 * cos_r50_sum / nf,
        cos_mrr: cos_mrr_sum / nf,
        bilin_r10: 100.0 * bil_r10_sum / nf,
        bilin_r50: 100.0 * bil_r50_sum / nf,
        bilin_mrr: bil_mrr_sum / nf,
        random_r10: 100.0 * rand_r10_sum / nf,
        random_r50: 100.0 * rand_r50_sum / nf,
    }
}

/// Trained Stratum-Centered SIGReg `DagEncoder` + InfoNCE bilinear premise-selection head
/// (`s(g, p) = z_g^T W z_p`) for causal bytecode-native proof search.
pub struct TrainedPremiseModel {
    pub enc: DagEncoder,
    pub bilin_w: Vec<f64>,
    pub dim: usize,
    pub cand_zn: HashMap<u32, Vec<f64>>,
    pub max_nodes: usize,
}

impl TrainedPremiseModel {
    /// Encode any live `Arena` goal expression (including subgoals synthesized in `ScratchArena`)
    /// into its L2-normalized latent vector `z_goal` and project `g_proj = z_goal^T W`.
    pub fn encode_goal_proj(&self, arena: &Arena, goal_ty: ExprId) -> Vec<f64> {
        let mut nodes = Vec::with_capacity(64);
        let mut deps = Vec::with_capacity(16);
        extract_postorder_dag(arena, goal_ty, self.max_nodes, &mut nodes, &mut deps);
        let (z, _) = self.enc.forward(&nodes);
        let norm = z.iter().map(|x| x * x).sum::<f64>().sqrt().max(1e-12);
        let d = self.dim;
        let mut proj = vec![0.0f64; d];
        for j in 0..d {
            let mut s = 0.0;
            for i in 0..d {
                s += (z[i] / norm) * self.bilin_w[i * d + j];
            }
            proj[j] = s;
        }
        proj
    }

    /// Score a single candidate `ConstId` against a pre-projected goal vector `g_proj`.
    #[inline]
    pub fn score_candidate(&self, g_proj: &[f64], const_id: u32) -> f64 {
        let Some(pz) = self.cand_zn.get(&const_id) else {
            return f64::NEG_INFINITY;
        };
        let mut dot = 0.0;
        for (a, b) in g_proj.iter().zip(pz.iter()) {
            dot += a * b;
        }
        dot
    }
}

/// Trains a causal Stratum-Centered SIGReg `DagEncoder` + bilinear InfoNCE premise head
/// strictly on `train_ids` (zero leakage from held-out test theorems).
pub fn train_causal_premise_model(
    dataset: &LbcjDataset,
    train_ids: &[usize],
    hidden_dim: usize,
    latent_dim: usize,
    epochs: usize,
    seed: u64,
) -> TrainedPremiseModel {
    let cfg = DagLejepaConfig {
        hidden_dim,
        latent_dim,
        epochs,
        batch_size: 128,
        num_slices: 32,
        lam: 0.05,
        lr: 0.012,
        mask_prob: 0.30,
        mode: SigRegMode::StratifiedCentered,
        seed,
    };
    let (enc, _) = train_and_eval_dag_lejepa(dataset, &cfg, "ProverLeJEPA", train_ids, &[]);
    let d = latent_dim;

    // Pre-encode every declaration's PermArena type DAG into L2-normalized latent vectors.
    let mut cid_to_idx: HashMap<u32, usize> = HashMap::with_capacity(dataset.decls.len());
    let mut cand_zn: HashMap<u32, Vec<f64>> = HashMap::with_capacity(dataset.decls.len());
    for (di, decl) in dataset.decls.iter().enumerate() {
        cid_to_idx.insert(decl.const_id, di);
        let (z, _) = enc.forward(dataset.type_slice(decl));
        let norm = z.iter().map(|x| x * x).sum::<f64>().sqrt().max(1e-12);
        cand_zn.insert(decl.const_id, z.into_iter().map(|x| x / norm).collect());
    }

    // Build causal training pairs `(z_goal, [pos_const_id], goal_di)` strictly from `train_ids`.
    // Also bucket candidates by their root-node `aux` (conclusion head) for hard-negative mining.
    let mut train_cids: Vec<(usize, u32)> = Vec::new();
    let mut head_buckets: HashMap<u32, Vec<(usize, u32)>> = HashMap::new();
    let mut decl_head: Vec<u32> = vec![u32::MAX; dataset.decls.len()];
    for (di, decl) in dataset.decls.iter().enumerate() {
        let tslice = dataset.type_slice(decl);
        let h_aux = tslice
            .iter()
            .rev()
            .find(|n| n.op == 3)
            .map(|n| n.aux)
            .unwrap_or(u32::MAX);
        decl_head[di] = h_aux;
        if decl.decl_kind == 0 || decl.decl_kind == 1 || decl.decl_kind == 2 || decl.decl_kind == 6 {
            train_cids.push((di, decl.const_id));
            if h_aux != u32::MAX {
                head_buckets.entry(h_aux).or_default().push((di, decl.const_id));
            }
        }
    }
    let mut tr_goals: Vec<(Vec<f64>, Vec<u32>, usize, u32)> = Vec::new();
    for &di in train_ids {
        let decl = &dataset.decls[di];
        if decl.decl_kind != 2 {
            continue;
        }
        let s = decl.proof_dep_off as usize;
        let e = s + decl.proof_dep_len as usize;
        let mut pos = Vec::new();
        for &cid in &dataset.deps[s..e] {
            if let Some(&pidx) = cid_to_idx.get(&cid)
                && pidx < di
                && !pos.contains(&cid)
            {
                pos.push(cid);
            }
        }
        if !pos.is_empty()
            && let Some(gz) = cand_zn.get(&decl.const_id)
        {
            tr_goals.push((gz.clone(), pos, di, decl_head[di]));
        }
    }

    // Train bilinear head W (initialized to I_d) with hard-negative sampled InfoNCE + Adam.
    let mut w = vec![0.0f64; d * d];
    for i in 0..d {
        w[i * d + i] = 1.0;
    }
    let mut m_w = vec![0.0f64; d * d];
    let mut v_w = vec![0.0f64; d * d];
    let mut rng = seed ^ 0xD1CE_CAFE_F00D_1234;
    let n_neg = 48usize.min(train_cids.len().saturating_sub(1));
    let temp = 0.20f64;
    let mut adam_step = 0i32;

    if !tr_goals.is_empty() && n_neg >= 2 {
        for _epoch in 0..14 {
            let mut gw = vec![0.0f64; d * d];
            let mut count = 0usize;
            for (gz, pos_list, goal_di, g_head) in &tr_goals {
                let mut g_proj = vec![0.0f64; d];
                for j in 0..d {
                    let mut s = 0.0;
                    for i in 0..d {
                        s += gz[i] * w[i * d + j];
                    }
                    g_proj[j] = s;
                }
                let same_head = head_buckets.get(g_head);
                for &pos_cid in pos_list.iter().take(6) {
                    let mut cands_cid = Vec::with_capacity(1 + n_neg);
                    cands_cid.push(pos_cid);
                    // 50% hard negatives from the same conclusion-head bucket (matching prover lookup!)
                    if let Some(hb) = same_head {
                        let target_hard = 1 + n_neg / 2;
                        let mut tries = 0usize;
                        while cands_cid.len() < target_hard && tries < n_neg * 2 {
                            tries += 1;
                            let (ci_di, cid) = hb[(splitmix64(&mut rng) as usize) % hb.len()];
                            if ci_di < *goal_di && !pos_list.contains(&cid) {
                                cands_cid.push(cid);
                            }
                        }
                    }
                    // Remaining negatives sampled causally across all prior declarations.
                    let mut tries = 0usize;
                    while cands_cid.len() < 1 + n_neg && tries < n_neg * 4 {
                        tries += 1;
                        let (ci_di, cid) = train_cids[(splitmix64(&mut rng) as usize) % train_cids.len()];
                        if ci_di < *goal_di && !pos_list.contains(&cid) {
                            cands_cid.push(cid);
                        }
                    }
                    if cands_cid.len() < 2 {
                        continue;
                    }
                    let mut logits = Vec::with_capacity(cands_cid.len());
                    let mut max_l = f64::NEG_INFINITY;
                    for &cid in &cands_cid {
                        let pz = &cand_zn[&cid];
                        let mut dot = 0.0;
                        for j in 0..d {
                            dot += g_proj[j] * pz[j];
                        }
                        let l = dot / temp;
                        if l > max_l {
                            max_l = l;
                        }
                        logits.push(l);
                    }
                    let mut exp_sum = 0.0;
                    for l in &mut logits {
                        *l = (*l - max_l).exp();
                        exp_sum += *l;
                    }
                    let inv_s = 1.0 / exp_sum.max(1e-12);
                    let mut dp = vec![0.0f64; d];
                    for (k, &cid) in cands_cid.iter().enumerate() {
                        let prob = logits[k] * inv_s;
                        let coeff = (prob - if k == 0 { 1.0 } else { 0.0 }) / temp;
                        let pz = &cand_zn[&cid];
                        for j in 0..d {
                            dp[j] += coeff * pz[j];
                        }
                    }
                    for i in 0..d {
                        for j in 0..d {
                            gw[i * d + j] += gz[i] * dp[j];
                        }
                    }
                    count += 1;
                }
            }
            if count > 0 {
                adam_step += 1;
                let inv_c = 1.0 / (count as f64);
                let b1 = 0.9f64;
                let b2 = 0.999f64;
                let bc1 = 1.0 - b1.powi(adam_step);
                let bc2 = 1.0 - b2.powi(adam_step);
                for idx in 0..(d * d) {
                    let g = gw[idx] * inv_c + 1e-3 * w[idx];
                    m_w[idx] = b1 * m_w[idx] + (1.0 - b1) * g;
                    v_w[idx] = b2 * v_w[idx] + (1.0 - b2) * g * g;
                    w[idx] -= 0.05 * (m_w[idx] / bc1) / ((v_w[idx] / bc2).sqrt() + 1e-8);
                }
            }
        }
    }

    TrainedPremiseModel {
        enc,
        bilin_w: w,
        dim: d,
        cand_zn,
        max_nodes: dataset.max_nodes_per_view,
    }
}

/// Runs the 3-regime Structural Post-Order DAG LeJEPA ablation:
/// 1. Unregularized (`λ = 0.0`)
/// 2. Global SIGReg (`λ = 0.05`)
/// 3. Stratified-by-DeclKind SIGReg (`λ = 0.05`)
pub fn run_dag_lejepa_ablation(
    dataset: &LbcjDataset,
    hidden_dim: usize,
    latent_dim: usize,
    epochs: usize,
    max_samples: usize,
) -> Result<DagLejepaAblation, String> {
    let mut paired: Vec<usize> = dataset
        .decls
        .iter()
        .enumerate()
        .filter(|(_, d)| d.type_node_len > 0 && d.proof_node_len > 0)
        .map(|(i, _)| i)
        .collect();
    if paired.len() < 40 {
        return Err(format!(
            "need at least 40 paired declarations for DAG LeJEPA; found {}",
            paired.len()
        ));
    }
    // Deterministic stride subsample if corpus exceeds `max_samples` so CPU training finishes in seconds.
    let mut rng = 0x517C_C1B7_2722_0A95u64;
    for i in (1..paired.len()).rev() {
        let j = (splitmix64(&mut rng) as usize) % (i + 1);
        paired.swap(i, j);
    }
    if paired.len() > max_samples {
        paired.truncate(max_samples);
    }
    let split = (paired.len() * 4) / 5;
    let train_ids = &paired[..split];
    let test_ids = &paired[split..];

    let batch_size = 256.min(train_ids.len());
    let specs = [
        ("No-SIGReg (λ=0.00)", SigRegMode::None, 0.0),
        ("Global SIGReg (λ=0.05)", SigRegMode::Global, 0.05),
        ("Stratified Raw (λ=0.05)", SigRegMode::StratifiedRaw, 0.05),
        ("Stratified z-μ (λ=0.05)", SigRegMode::StratifiedCentered, 0.05),
    ];
    let mut runs = Vec::with_capacity(specs.len());
    let mut non_comm_delta = 0.0f64;

    for (label, mode, lam) in specs {
        let cfg = DagLejepaConfig {
            hidden_dim,
            latent_dim,
            epochs,
            batch_size,
            num_slices: 128,
            lam,
            lr: 0.015,
            mask_prob: 0.30,
            mode,
            seed: 0x1337_BEEF_CAFE_0001,
        };
        let (enc, rep) = train_and_eval_dag_lejepa(dataset, &cfg, label, train_ids, test_ids);
        if mode == SigRegMode::StratifiedCentered {
            non_comm_delta = measure_non_commutativity(&enc);
        }
        runs.push(rep);
    }

    Ok(DagLejepaAblation {
        total_paired_decls: paired.len(),
        train_decls: train_ids.len(),
        test_decls: test_ids.len(),
        hidden_dim,
        latent_dim,
        non_commutativity_delta: non_comm_delta,
        runs,
    })
}

/// Measures `||f(App(f, x)) - f(App(x, f))||_2` on two synthetic post-order DAGs with identical
/// opcode histograms (`{Const(1), Const(2), App}`), verifying structural order sensitivity.
pub fn measure_non_commutativity(enc: &DagEncoder) -> f64 {
    let f_node = LbcjNode {
        op: 3,
        flags: 0,
        arity: 0,
        binfo: 0,
        c0: NO_CHILD,
        c1: NO_CHILD,
        aux: 101,
    };
    let x_node = LbcjNode {
        op: 3,
        flags: 0,
        arity: 0,
        binfo: 0,
        c0: NO_CHILD,
        c1: NO_CHILD,
        aux: 202,
    };
    let dag_fx = [
        f_node,
        x_node,
        LbcjNode {
            op: 4,
            flags: 0,
            arity: 2,
            binfo: 0,
            c0: 0,
            c1: 1,
            aux: 0,
        },
    ];
    let dag_xf = [
        f_node,
        x_node,
        LbcjNode {
            op: 4,
            flags: 0,
            arity: 2,
            binfo: 0,
            c0: 1,
            c1: 0,
            aux: 0,
        },
    ];
    let (z1, _) = enc.forward(&dag_fx);
    let (z2, _) = enc.forward(&dag_xf);
    z1.iter()
        .zip(z2.iter())
        .map(|(a, b)| (a - b) * (a - b))
        .sum::<f64>()
        .sqrt()
}

/// Ridge regression linear probe on frozen `z_type` predicting `log(1 + raw_proof_nodes)`.
fn fit_and_eval_complexity_probe(
    dataset: &LbcjDataset,
    enc: &DagEncoder,
    train_ids: &[usize],
    test_ids: &[usize],
    zt_te: &[f64],
) -> (f64, f64) {
    let d = enc.d;
    let p = d + 1; // +1 bias column
    let mut xtx = vec![0.0f64; p * p];
    let mut xty = vec![0.0f64; p];
    let sub_tr = train_ids.len().min(2000);
    for &di in &train_ids[..sub_tr] {
        let decl = &dataset.decls[di];
        let (zt, _) = enc.forward(dataset.type_slice(decl));
        let y = (1.0 + decl.raw_proof_nodes as f64).ln();
        for i in 0..p {
            let xi = if i < d { zt[i] } else { 1.0 };
            xty[i] += xi * y;
            for j in 0..p {
                let xj = if j < d { zt[j] } else { 1.0 };
                xtx[i * p + j] += xi * xj;
            }
        }
    }
    for i in 0..d {
        xtx[i * p + i] += 1.0; // ridge lambda = 1.0
    }
    xtx[d * p + d] += 1e-6;
    let Some(w) = solve_linear_system(xtx, xty, p) else {
        return (0.0, 0.0);
    };

    let n = test_ids.len().max(1);
    let ys: Vec<f64> = test_ids
        .iter()
        .map(|&di| (1.0 + dataset.decls[di].raw_proof_nodes as f64).ln())
        .collect();
    let y_mean = ys.iter().sum::<f64>() / (n as f64);
    let mut sse = 0.0;
    let mut sst = 0.0;
    let mut mae = 0.0;
    for (i, &y) in ys.iter().enumerate() {
        let mut pred = w[d];
        for j in 0..d {
            pred += w[j] * zt_te[i * d + j];
        }
        let err = y - pred;
        sse += err * err;
        sst += (y - y_mean) * (y - y_mean);
        mae += err.abs();
    }
    let r2 = if sst > 1e-12 { 1.0 - sse / sst } else { 0.0 };
    (r2, mae / (n as f64))
}

fn solve_linear_system(mut a: Vec<f64>, mut b: Vec<f64>, n: usize) -> Option<Vec<f64>> {
    for col in 0..n {
        let mut piv = col;
        let mut best = a[col * n + col].abs();
        for r in (col + 1)..n {
            let v = a[r * n + col].abs();
            if v > best {
                best = v;
                piv = r;
            }
        }
        if best < 1e-12 {
            return None;
        }
        if piv != col {
            for c in col..n {
                a.swap(col * n + c, piv * n + c);
            }
            b.swap(col, piv);
        }
        let diag = a[col * n + col];
        for r in (col + 1)..n {
            let f = a[r * n + col] / diag;
            for c in col..n {
                a[r * n + c] -= f * a[col * n + c];
            }
            b[r] -= f * b[col];
        }
    }
    let mut x = vec![0.0f64; n];
    for r in (0..n).rev() {
        let mut s = b[r];
        for c in (r + 1)..n {
            s -= a[r * n + c] * x[c];
        }
        x[r] = s / a[r * n + r];
    }
    Some(x)
}

fn compute_inter_stratum_sep(z: &[f64], d: usize, s0: &[usize], s1: &[usize]) -> f64 {
    if s0.len() < 2 || s1.len() < 2 {
        return 0.0;
    }
    let centroid = |idxs: &[usize]| -> Vec<f64> {
        let mut c = vec![0.0f64; d];
        for &i in idxs {
            for j in 0..d {
                c[j] += z[i * d + j];
            }
        }
        let inv = 1.0 / (idxs.len() as f64);
        for v in &mut c {
            *v *= inv;
        }
        c
    };
    let c0 = centroid(s0);
    let c1 = centroid(s1);
    let dist = c0
        .iter()
        .zip(c1.iter())
        .map(|(a, b)| (a - b) * (a - b))
        .sum::<f64>()
        .sqrt();
    let spread = |idxs: &[usize], c: &[f64]| -> f64 {
        let mut s = 0.0;
        for &i in idxs {
            for j in 0..d {
                let diff = z[i * d + j] - c[j];
                s += diff * diff;
            }
        }
        (s / (idxs.len() as f64)).sqrt()
    };
    let avg_spread = 0.5 * (spread(s0, &c0) + spread(s1, &c1));
    dist / avg_spread.max(1e-9)
}

fn compute_effective_rank(z: &[f64], n: usize, d: usize) -> f64 {
    if n < 2 || d == 0 {
        return 0.0;
    }
    let mut mean = vec![0.0f64; d];
    for i in 0..n {
        for j in 0..d {
            mean[j] += z[i * d + j];
        }
    }
    for m in &mut mean {
        *m /= n as f64;
    }
    let mut cov = vec![0.0f64; d * d];
    let inv = 1.0 / ((n - 1) as f64);
    for i in 0..n {
        for a in 0..d {
            let da = z[i * d + a] - mean[a];
            for b in a..d {
                cov[a * d + b] += da * (z[i * d + b] - mean[b]) * inv;
            }
        }
    }
    for a in 0..d {
        for b in 0..a {
            cov[a * d + b] = cov[b * d + a];
        }
    }
    // Jacobi eigenvalues of symmetric covariance matrix
    for _ in 0..(40 * d) {
        let mut p = 0;
        let mut q = 1;
        let mut max_off = 0.0;
        for i in 0..d {
            for j in (i + 1)..d {
                let v = cov[i * d + j].abs();
                if v > max_off {
                    max_off = v;
                    p = i;
                    q = j;
                }
            }
        }
        if max_off < 1e-11 {
            break;
        }
        let app = cov[p * d + p];
        let aqq = cov[q * d + q];
        let apq = cov[p * d + q];
        let tau = (aqq - app) / (2.0 * apq);
        let t = if tau >= 0.0 {
            1.0 / (tau + (1.0 + tau * tau).sqrt())
        } else {
            -1.0 / (-tau + (1.0 + tau * tau).sqrt())
        };
        let c = 1.0 / (1.0 + t * t).sqrt();
        let s = t * c;
        for k in 0..d {
            if k != p && k != q {
                let akp = cov[k * d + p];
                let akq = cov[k * d + q];
                cov[k * d + p] = c * akp - s * akq;
                cov[p * d + k] = cov[k * d + p];
                cov[k * d + q] = s * akp + c * akq;
                cov[q * d + k] = cov[k * d + q];
            }
        }
        cov[p * d + p] = app - t * apq;
        cov[q * d + q] = aqq + t * apq;
        cov[p * d + q] = 0.0;
        cov[q * d + p] = 0.0;
    }
    let eigs: Vec<f64> = (0..d).map(|i| cov[i * d + i].max(0.0)).collect();
    let tr: f64 = eigs.iter().sum();
    if tr <= 1e-12 {
        return 0.0;
    }
    let mut h = 0.0;
    for &e in &eigs {
        let p = e / tr;
        if p > 1e-15 {
            h -= p * p.ln();
        }
    }
    h.exp()
}

fn compute_auroc(neg: &[f64], pos: &[f64]) -> f64 {
    if neg.is_empty() || pos.is_empty() {
        return 0.5;
    }
    let mut pairs: Vec<(f64, u8)> = Vec::with_capacity(neg.len() + pos.len());
    for &v in neg {
        pairs.push((v, 0));
    }
    for &v in pos {
        pairs.push((v, 1));
    }
    pairs.sort_by(|a, b| a.0.total_cmp(&b.0));
    let mut neg_seen = 0.0f64;
    let mut wins = 0.0f64;
    let mut i = 0usize;
    while i < pairs.len() {
        let mut j = i;
        let mut n_cnt = 0.0;
        let mut p_cnt = 0.0;
        while j < pairs.len() && (pairs[j].0 - pairs[i].0).abs() <= 1e-15 {
            if pairs[j].1 == 0 {
                n_cnt += 1.0;
            } else {
                p_cnt += 1.0;
            }
            j += 1;
        }
        wins += p_cnt * (neg_seen + 0.5 * n_cnt);
        neg_seen += n_cnt;
        i = j;
    }
    wins / ((neg.len() as f64) * (pos.len() as f64))
}

#[inline]
fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

fn rand_normal(rng: &mut u64) -> f64 {
    let u1 = (((splitmix64(rng) >> 11) as f64) / ((1u64 << 53) as f64)).max(1e-12);
    let u2 = ((splitmix64(rng) >> 11) as f64) / ((1u64 << 53) as f64);
    (-2.0 * u1.ln()).sqrt() * (2.0 * core::f64::consts::PI * u2).cos()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_synthetic_node(op: u8, c0: u32, c1: u32, aux: u32) -> LbcjNode {
        let arity = match op {
            4..=6 => 2,
            7 => 3,
            8 => 1,
            _ => 0,
        };
        LbcjNode {
            op,
            flags: 0,
            arity,
            binfo: 0,
            c0,
            c1,
            aux,
        }
    }

    #[test]
    fn dag_encoder_is_strictly_non_commutative_on_app_order() {
        let enc = DagEncoder::new(12, 8, 42);
        let delta = measure_non_commutativity(&enc);
        assert!(
            delta > 1e-3,
            "structural post-order encoder must distinguish App(f, x) from App(x, f), got {delta}"
        );
    }

    #[test]
    fn dag_bptt_and_epps_pulley17_analytic_gradients_match_central_differences() {
        let mut enc = DagEncoder::new(6, 4, 777);
        let dag = [
            mk_synthetic_node(3, NO_CHILD, NO_CHILD, 11), // 0: Const 11
            mk_synthetic_node(0, NO_CHILD, NO_CHILD, 0),  // 1: BVar 0
            mk_synthetic_node(4, 0, 1, 0),                // 2: App(0, 1)
            mk_synthetic_node(7, 0, 1, 2),                // 3: Let(0, 1, 2)
            mk_synthetic_node(5, 0, 3, 0),                // 4: Lam(0, 3)
        ];
        let ep17 = EppsPulley17::new(3.0);
        let mut rng = 999u64;
        let dirs = sample_unit_slices(4, 8, &mut rng);

        // Batch of 4 copies with slight variations so SIGReg gradient is nontrivial.
        let dags = [
            dag.to_vec(),
            vec![
                mk_synthetic_node(3, NO_CHILD, NO_CHILD, 23),
                mk_synthetic_node(0, NO_CHILD, NO_CHILD, 1),
                mk_synthetic_node(4, 1, 0, 0),
            ],
            vec![
                mk_synthetic_node(2, NO_CHILD, NO_CHILD, 1),
                mk_synthetic_node(8, 0, NO_CHILD, 5),
            ],
            vec![
                mk_synthetic_node(3, NO_CHILD, NO_CHILD, 7),
                mk_synthetic_node(6, 0, 0, 0),
            ],
        ];
        let all_idx = [0usize, 1, 2, 3];

        let eval_loss = |e: &DagEncoder| -> f64 {
            let mut z = vec![0.0f64; 4 * 4];
            for (i, g) in dags.iter().enumerate() {
                let (zi, _) = e.forward(g);
                z[i * 4..(i + 1) * 4].copy_from_slice(&zi);
            }
            let mut dz = vec![0.0f64; 16];
            ep17.loss_and_grad_subset(&z, 4, &all_idx, &dirs, 8, 1.0, &mut dz)
        };

        let mut z = vec![0.0f64; 16];
        let mut caches = Vec::new();
        for (i, g) in dags.iter().enumerate() {
            let (zi, ci) = enc.forward(g);
            z[i * 4..(i + 1) * 4].copy_from_slice(&zi);
            caches.push(ci);
        }
        let mut dz = vec![0.0f64; 16];
        let _loss = ep17.loss_and_grad_subset(&z, 4, &all_idx, &dirs, 8, 1.0, &mut dz);
        let mut grad = enc.zero_grad();
        for (i, g) in dags.iter().enumerate() {
            enc.backward(g, &caches[i], &dz[i * 4..(i + 1) * 4], &mut grad);
        }

        let eps = 1e-6;
        // Check W0, W1, W2, E_op, W_proj entries
        let mut max_rel = 0.0f64;
        for idx in [0usize, 5, 13, 21] {
            let orig = enc.w0[idx];
            enc.w0[idx] = orig + eps;
            let lp = eval_loss(&enc);
            enc.w0[idx] = orig - eps;
            let lm = eval_loss(&enc);
            enc.w0[idx] = orig;
            let num = (lp - lm) / (2.0 * eps);
            let ana = grad.w0[idx];
            let rel = (num - ana).abs() / (num.abs() + ana.abs() + 1e-8);
            max_rel = max_rel.max(rel);
        }
        for idx in [0usize, 7, 19] {
            let orig = enc.w1[idx];
            enc.w1[idx] = orig + eps;
            let lp = eval_loss(&enc);
            enc.w1[idx] = orig - eps;
            let lm = eval_loss(&enc);
            enc.w1[idx] = orig;
            let num = (lp - lm) / (2.0 * eps);
            let ana = grad.w1[idx];
            let rel = (num - ana).abs() / (num.abs() + ana.abs() + 1e-8);
            max_rel = max_rel.max(rel);
        }
        for idx in [0usize, 3, 10] {
            let orig = enc.w_proj[idx];
            enc.w_proj[idx] = orig + eps;
            let lp = eval_loss(&enc);
            enc.w_proj[idx] = orig - eps;
            let lm = eval_loss(&enc);
            enc.w_proj[idx] = orig;
            let num = (lp - lm) / (2.0 * eps);
            let ana = grad.w_proj[idx];
            let rel = (num - ana).abs() / (num.abs() + ana.abs() + 1e-8);
            max_rel = max_rel.max(rel);
        }
        assert!(
            max_rel < 1e-5,
            "analytic DAG BPTT + Epps-Pulley17 gradient drifted from central FD: max_rel={max_rel}"
        );
    }

    #[test]
    fn centered_epps_pulley17_analytic_gradient_matches_central_differences() {
        let ep17 = EppsPulley17::new(3.0);
        let d = 4usize;
        let b = 6usize;
        let mut rng = 0xDEAD_BEEF_1234_5678u64;
        let dirs = sample_unit_slices(d, 16, &mut rng);
        // Non-zero stratum mean (+3.5 shift) so centering is genuinely active!
        let mut z: Vec<f64> = (0..(b * d)).map(|_| rand_normal(&mut rng) * 1.2 + 3.5).collect();
        let idxs: Vec<usize> = (0..b).collect();
        let mut dz = vec![0.0f64; b * d];
        let _loss = ep17.loss_and_grad_subset_ex(&z, d, &idxs, &dirs, 16, 1.0, true, &mut dz);

        // Shift invariance check: shifting all points by +100.0 leaves centered loss identical!
        let z_shifted: Vec<f64> = z.iter().map(|v| v + 100.0).collect();
        let mut dz_s = vec![0.0f64; b * d];
        let l1 = ep17.loss_and_grad_subset_ex(&z, d, &idxs, &dirs, 16, 1.0, true, &mut dz_s);
        let l2 = ep17.loss_and_grad_subset_ex(&z_shifted, d, &idxs, &dirs, 16, 1.0, true, &mut dz_s);
        assert!(
            (l1 - l2).abs() < 1e-12,
            "centered SIGReg must be strictly shift-invariant: l1={l1} l2={l2}"
        );

        let eps = 1e-6;
        let mut max_rel = 0.0f64;
        for idx in 0..(b * d) {
            let orig = z[idx];
            z[idx] = orig + eps;
            let mut tmp = vec![0.0f64; b * d];
            let lp = ep17.loss_and_grad_subset_ex(&z, d, &idxs, &dirs, 16, 1.0, true, &mut tmp);
            z[idx] = orig - eps;
            let lm = ep17.loss_and_grad_subset_ex(&z, d, &idxs, &dirs, 16, 1.0, true, &mut tmp);
            z[idx] = orig;
            let num = (lp - lm) / (2.0 * eps);
            let ana = dz[idx];
            let rel = (num - ana).abs() / (num.abs() + ana.abs() + 1e-8);
            max_rel = max_rel.max(rel);
        }
        assert!(
            max_rel < 1e-5,
            "centered Epps-Pulley17 analytic gradient drifted from central FD: max_rel={max_rel}"
        );
    }

    #[test]
    fn lbcj_binary_roundtrip_preserves_postorder_and_header() {
        let mut ds = LbcjDataset::new(64);
        ds.decl_names.push("Test.thm".into());
        ds.nodes.push(mk_synthetic_node(3, NO_CHILD, NO_CHILD, 1));
        ds.nodes.push(mk_synthetic_node(3, NO_CHILD, NO_CHILD, 2));
        ds.nodes.push(mk_synthetic_node(4, 0, 1, 0));
        ds.nodes.push(mk_synthetic_node(0, NO_CHILD, NO_CHILD, 0));
        ds.deps.extend_from_slice(&[1, 2]);
        ds.decls.push(LbcjDecl {
            const_id: 42,
            decl_kind: 2,
            decl_flags: DECL_FLAG_HAS_PROOF,
            num_lparams: 1,
            type_node_off: 0,
            type_node_len: 3,
            proof_node_off: 3,
            proof_node_len: 1,
            type_dep_off: 0,
            type_dep_len: 2,
            proof_dep_off: 2,
            proof_dep_len: 0,
            raw_type_nodes: 3,
            raw_proof_nodes: 1,
            vm_steps: 17,
            whnf_calls: 3,
        });

        let tmp = std::env::temp_dir().join("leanbc_lbcj_roundtrip_test.lbcj");
        let nbytes = ds.write_lbcj(&tmp).expect("write lbcj");
        let raw = std::fs::read(&tmp).expect("read lbcj");
        assert_eq!(raw.len(), nbytes);
        let decoded = LbcjDataset::read_lbcj_bytes(&raw).expect("decode lbcj");
        assert_eq!(decoded.decls, ds.decls);
        assert_eq!(decoded.nodes, ds.nodes);
        assert_eq!(decoded.deps, ds.deps);
        let _ = std::fs::remove_file(&tmp);
        let _ = std::fs::remove_file(tmp.with_extension("lbcj.names"));
    }
}
