#!/usr/bin/env python3
"""GPU-Scale Level-Synchronous Vectorized Post-Order DAG LeJEPA + Stratum-Centered SIGReg
+ Causal Premise-Retrieval Trainer for `.lbcj` Lean 4 Bytecode Corpora (400k -> 10.6M+ decls).

Reads zero-copy mmap `.lbcj` files exported by `lbc-profile --jepa-export` (32B header + 56B
`LbcjDecl` + 16B `LbcjNode` + 4B `deps`), batches flat topological post-order DAGs by depth
level so the GPU executes O(max_depth) dense matmuls instead of Python per-node loops, and
jointly optimizes:
  1. 3-view LeJEPA centroid invariance (`v_type`, `v_proof`, `v_mask`)
  2. Stratum-Centered 17-point Epps-Pulley SIGReg (`z - mu_kind` per DeclKind stratum)
  3. Causal proof-free premise retrieval InfoNCE (`s(g, p) = <W_q z_g, W_k z_p> / tau`)

Runs seamlessly on CUDA (`r740`/`r770`/`5860`), Apple Silicon MPS, or CPU (`--device auto`).
"""

from __future__ import annotations

import argparse
import math
from pathlib import Path
import struct
import time
import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

NO_CHILD = 0xFFFFFFFF
OP_HOLE = 12
NUM_OPS = 13

DECL_DTYPE = np.dtype(
    [
        ("const_id", "<u4"),
        ("decl_kind", "u1"),
        ("decl_flags", "u1"),
        ("num_lparams", "<u2"),
        ("type_node_off", "<u4"),
        ("type_node_len", "<u4"),
        ("proof_node_off", "<u4"),
        ("proof_node_len", "<u4"),
        ("type_dep_off", "<u4"),
        ("type_dep_len", "<u4"),
        ("proof_dep_off", "<u4"),
        ("proof_dep_len", "<u4"),
        ("raw_type_nodes", "<u4"),
        ("raw_proof_nodes", "<u4"),
        ("vm_steps", "<u4"),
        ("whnf_calls", "<u4"),
    ],
    align=False,
)
assert DECL_DTYPE.itemsize == 56

NODE_DTYPE = np.dtype(
    [
        ("op", "u1"),
        ("flags", "u1"),
        ("arity", "u1"),
        ("binfo", "u1"),
        ("c0", "<u4"),
        ("c1", "<u4"),
        ("aux", "<u4"),
    ],
    align=False,
)
assert NODE_DTYPE.itemsize == 16


class MmapLbcjDataset:
    """Zero-copy memory-mapped `.lbcj` dataset."""

    def __init__(self, path: Path) -> None:
        self.path = path
        with path.open("rb") as f:
            hdr = f.read(32)
        magic, ver, n_decls, n_nodes, n_deps, max_nodes = struct.unpack("<4sIIIII", hdr[:24])
        if magic != b"LBCJ" or ver != 1:
            raise ValueError(f"Unsupported LBCJ header: magic={magic!r} ver={ver}")
        self.n_decls = n_decls
        self.n_nodes = n_nodes
        self.n_deps = n_deps
        self.max_nodes = max_nodes

        off = 32
        self.decls = np.memmap(path, dtype=DECL_DTYPE, mode="r", offset=off, shape=(n_decls,))
        off += n_decls * 56
        self.nodes = np.memmap(path, dtype=NODE_DTYPE, mode="r", offset=off, shape=(n_nodes,))
        off += n_nodes * 16
        self.deps = np.memmap(path, dtype="<u4", mode="r", offset=off, shape=(n_deps,))

        self.cid_to_idx = {int(c): i for i, c in enumerate(self.decls["const_id"])}

    def kind_stratum(self, decl_kind: np.ndarray) -> np.ndarray:
        out = np.full(decl_kind.shape, 2, dtype=np.int64)
        out[decl_kind == 2] = 0
        out[(decl_kind == 1) | (decl_kind == 3)] = 1
        return out


def pack_dag_batch(
    nodes_arr: np.ndarray,
    offs: np.ndarray,
    lens: np.ndarray,
    mask_prob: float = 0.0,
    rng: np.random.Generator | None = None,
) -> dict[str, torch.Tensor | list[torch.Tensor]]:
    """Packs B post-order DAG slices into a single contiguous level-sorted batch for O(depth) GPU sweep."""
    b = len(offs)
    total_nodes = int(lens.sum())
    if total_nodes == 0:
        raise ValueError("Empty DAG batch")

    op = np.empty(total_nodes, dtype=np.int64)
    flags = np.empty(total_nodes, dtype=np.int64)
    aux = np.empty(total_nodes, dtype=np.int64)
    c0 = np.full(total_nodes, -1, dtype=np.int64)
    c1 = np.full(total_nodes, -1, dtype=np.int64)
    c2 = np.full(total_nodes, -1, dtype=np.int64)
    graph_idx = np.empty(total_nodes, dtype=np.int64)
    depth = np.zeros(total_nodes, dtype=np.int64)
    root_idx = np.empty(b, dtype=np.int64)

    cursor = 0
    max_depth = 0
    for gi in range(b):
        off = int(offs[gi])
        ln = int(lens[gi])
        sl = nodes_arr[off : off + ln]
        base = cursor

        op_g = sl["op"].astype(np.int64, copy=True)
        fl_g = (sl["flags"].astype(np.int64) & 15)
        ax_g = sl["aux"].astype(np.int64, copy=True)
        c0_g = sl["c0"].astype(np.int64)
        c1_g = sl["c1"].astype(np.int64)

        if mask_prob > 0.0 and ln > 2 and rng is not None:
            drop = rng.random(ln - 1) < mask_prob
            op_g[:-1][drop] = OP_HOLE
            fl_g[:-1][drop] = 0
            ax_g[:-1][drop] = 0
            c0_g[:-1][drop] = NO_CHILD
            c1_g[:-1][drop] = NO_CHILD

        for u in range(ln):
            gu = base + u
            op[gu] = min(op_g[u], NUM_OPS - 1)
            flags[gu] = fl_g[u]
            aux[gu] = ax_g[u]
            graph_idx[gu] = gi
            d_u = 0
            if c0_g[u] != NO_CHILD and c0_g[u] < u:
                c0[gu] = base + c0_g[u]
                d_u = max(d_u, int(depth[c0[gu]]) + 1)
            if c1_g[u] != NO_CHILD and c1_g[u] < u:
                c1[gu] = base + c1_g[u]
                d_u = max(d_u, int(depth[c1[gu]]) + 1)
            if op_g[u] == 7 and ax_g[u] != NO_CHILD and ax_g[u] < u:
                c2[gu] = base + ax_g[u]
                d_u = max(d_u, int(depth[c2[gu]]) + 1)
            depth[gu] = d_u
            if d_u > max_depth:
                max_depth = d_u

        root_idx[gi] = base + ln - 1
        cursor += ln

    levels = [torch.from_numpy(np.nonzero(depth == d)[0]) for d in range(max_depth + 1)]
    return {
        "op": torch.from_numpy(op),
        "flags": torch.from_numpy(flags),
        "aux": torch.from_numpy(aux),
        "c0": torch.from_numpy(c0),
        "c1": torch.from_numpy(c1),
        "c2": torch.from_numpy(c2),
        "graph_idx": torch.from_numpy(graph_idx),
        "root_idx": torch.from_numpy(root_idx),
        "num_graphs": b,
        "levels": levels,
    }


class VectorizedDagEncoder(nn.Module):
    """Level-synchronous asymmetric DAG encoder with 2-hash signed feature hashing (4096 buckets)."""

    def __init__(self, hidden_dim: int = 256, latent_dim: int = 128, const_buckets: int = 4096):
        super().__init__()
        self.h = hidden_dim
        self.d = latent_dim
        self.const_buckets = const_buckets

        self.e_op = nn.Embedding(NUM_OPS, hidden_dim)
        self.e_flag = nn.Embedding(16, hidden_dim)
        self.e_bvar = nn.Embedding(32, hidden_dim)
        self.e_const = nn.Embedding(const_buckets, hidden_dim)

        self.w0 = nn.Linear(hidden_dim, hidden_dim, bias=False)
        self.w1 = nn.Linear(hidden_dim, hidden_dim, bias=False)
        self.w2 = nn.Linear(hidden_dim, hidden_dim, bias=False)
        self.norm = nn.LayerNorm(hidden_dim)
        self.proj = nn.Sequential(
            nn.Linear(2 * hidden_dim, hidden_dim),
            nn.GELU(),
            nn.Linear(hidden_dim, latent_dim),
        )
        # Asymmetric premise-retrieval bilinear heads
        self.q_head = nn.Linear(latent_dim, latent_dim, bias=False)
        self.k_head = nn.Linear(latent_dim, latent_dim, bias=False)
        nn.init.eye_(self.q_head.weight)
        nn.init.eye_(self.k_head.weight)

    def forward(self, batch: dict, device: torch.device) -> torch.Tensor:
        op = batch["op"].to(device, non_blocking=True)
        flags = batch["flags"].to(device, non_blocking=True)
        aux = batch["aux"].to(device, non_blocking=True)
        c0 = batch["c0"].to(device, non_blocking=True)
        c1 = batch["c1"].to(device, non_blocking=True)
        c2 = batch["c2"].to(device, non_blocking=True)
        graph_idx = batch["graph_idx"].to(device, non_blocking=True)
        root_idx = batch["root_idx"].to(device, non_blocking=True)
        num_graphs: int = batch["num_graphs"]

        base_emb = self.e_op(op) + self.e_flag(flags)

        # 2-hash signed feature hashing for Const (op=3) and Proj (op=8), branchless (0 CPU-GPU syncs)
        is_const = ((op == 3) | (op == 8)).to(base_emb.dtype).unsqueeze(-1)
        h1 = (aux * 2654435761) & 0xFFFFFFFF
        h2 = ((aux * 2246822519) & 0xFFFFFFFF) ^ (aux >> 13)
        b1 = (h1 >> 16) % self.const_buckets
        b2 = (h2 >> 16) % self.const_buckets
        s2 = torch.where((h2 & 1) == 0, 1.0, -1.0).to(base_emb.dtype).unsqueeze(-1)
        c_emb = 0.70710678 * (self.e_const(b1) + s2 * self.e_const(b2))
        base_emb = base_emb + c_emb * is_const

        is_bvar = (op == 0).to(base_emb.dtype).unsqueeze(-1)
        base_emb = base_emb + self.e_bvar(aux.clamp(0, 31)) * is_bvar

        # Branchless level-synchronous bottom-up DAG sweep (strictly O(max_depth) launches, 0 syncs).
        n_nodes = op.shape[0]
        states = torch.zeros((n_nodes, self.h), device=device, dtype=base_emb.dtype)
        for lvl_idx_cpu in batch["levels"]:
            idx = lvl_idx_cpu.to(device, non_blocking=True)
            acc = base_emb[idx]
            k0 = c0[idx]
            m0 = (k0 >= 0).to(acc.dtype).unsqueeze(-1)
            acc = acc + self.w0(states[k0.clamp_min(0)]) * m0
            k1 = c1[idx]
            m1 = (k1 >= 0).to(acc.dtype).unsqueeze(-1)
            acc = acc + self.w1(states[k1.clamp_min(0)]) * m1
            k2 = c2[idx]
            m2 = (k2 >= 0).to(acc.dtype).unsqueeze(-1)
            acc = acc + self.w2(states[k2.clamp_min(0)]) * m2
            states = states.index_copy(0, idx, torch.tanh(self.norm(acc)))

        h_root = states[root_idx]  # [B, H]
        h_sum = torch.zeros((num_graphs, self.h), device=device, dtype=states.dtype)
        h_sum.index_add_(0, graph_idx, states)
        counts = torch.bincount(graph_idx, minlength=num_graphs).clamp_min(1).to(states.dtype).unsqueeze(-1)
        h_mean = h_sum / counts
        return self.proj(torch.cat([h_root, h_mean], dim=-1))

    def query_proj(self, z: torch.Tensor) -> torch.Tensor:
        return F.normalize(self.q_head(z), dim=-1)

    def key_proj(self, z: torch.Tensor) -> torch.Tensor:
        return F.normalize(self.k_head(z), dim=-1)


class StratifiedCenteredSIGReg17(nn.Module):
    """Stratum-centered 17-point Epps-Pulley SIGReg preserving inter-kind separation."""

    def __init__(self, num_slices: int = 256, num_points: int = 17, t_max: float = 3.0):
        super().__init__()
        self.num_slices = num_slices
        t = torch.linspace(0.0, t_max, num_points)
        dt = t_max / (num_points - 1)
        w = torch.full_like(t, dt)
        w[0] *= 0.5
        w[-1] *= 0.5
        phi = torch.exp(-0.5 * t * t)
        self.register_buffer("t", t)
        self.register_buffer("phi", phi)
        self.register_buffer("weights", w * phi)

    def _ep_loss(self, z: torch.Tensor, dirs: torch.Tensor) -> torch.Tensor:
        b = z.shape[0]
        zc = z - z.mean(dim=0, keepdim=True)
        u = zc @ dirs  # [B, M]
        angles = u.unsqueeze(-1) * self.t  # [B, M, Q]
        ecf_re = torch.cos(angles).mean(dim=0)
        ecf_im = torch.sin(angles).mean(dim=0)
        err = (ecf_re - self.phi).square() + ecf_im.square()
        return (err * self.weights).sum(dim=-1).mean() * b

    def forward(self, z: torch.Tensor, strata_cpu: np.ndarray) -> torch.Tensor:
        d = z.shape[1]
        dirs = torch.randn(d, self.num_slices, device=z.device, dtype=z.dtype)
        dirs = dirs / dirs.norm(dim=0, keepdim=True).clamp_min(1e-8)
        total = torch.zeros((), device=z.device, dtype=z.dtype)
        active = 0
        for s in (0, 1, 2):
            idx_np = np.nonzero(strata_cpu == s)[0]
            if len(idx_np) >= 4:
                idx = torch.from_numpy(idx_np).to(z.device, non_blocking=True)
                total = total + self._ep_loss(z[idx], dirs)
                active += 1
        if active == 0:
            return self._ep_loss(z, dirs)
        return total / active


def pick_device(req: str) -> torch.device:
    if req != "auto":
        return torch.device(req)
    if torch.cuda.is_available():
        return torch.device("cuda")
    if hasattr(torch.backends, "mps") and torch.backends.mps.is_available():
        return torch.device("mps")
    return torch.device("cpu")


def main() -> int:
    ap = argparse.ArgumentParser(description="GPU-scale vectorized DAG LeJEPA + SIGReg trainer")
    ap.add_argument("lbcj", type=Path, help="Input .lbcj binary file")
    ap.add_argument("--device", default="auto", help="auto|cuda|mps|cpu")
    ap.add_argument("--hidden-dim", type=int, default=256)
    ap.add_argument("--latent-dim", type=int, default=128)
    ap.add_argument("--const-buckets", type=int, default=4096)
    ap.add_argument("--batch-size", type=int, default=256)
    ap.add_argument("--epochs", type=int, default=10)
    ap.add_argument("--lr", type=float, default=3e-3)
    ap.add_argument("--lam", type=float, default=0.15, help="SIGReg weight (higher prevents rank collapse on large D)")
    ap.add_argument("--premise-weight", type=float, default=0.25, help="Weight for causal proof-free premise InfoNCE")
    ap.add_argument("--tau", type=float, default=0.10, help="InfoNCE softmax temperature")
    ap.add_argument("--num-slices", type=int, default=256)
    ap.add_argument("--max-decls", type=int, default=0, help="Optional cap for fast smoke tests (0=all)")
    ap.add_argument("--save", type=Path, default=None, help="Optional checkpoint .pt output path")
    args = ap.parse_args()

    device = pick_device(args.device)
    ds = MmapLbcjDataset(args.lbcj)
    paired_mask = (ds.decls["type_node_len"] > 0) & (ds.decls["proof_node_len"] > 0)
    paired_idx = np.nonzero(paired_mask)[0]
    if args.max_decls > 0 and len(paired_idx) > args.max_decls:
        paired_idx = paired_idx[: args.max_decls]

    split = int(len(paired_idx) * 0.85)
    train_idx = paired_idx[:split]
    test_idx = paired_idx[split:]

    # Build causal (goal_idx -> list of valid prior premise_idx) adjacency for InfoNCE + R@10/R@50 eval.
    valid_type = ds.decls["type_node_len"] > 0
    causal_deps: dict[int, list[int]] = {}
    for gi in paired_idx:
        d_off = int(ds.decls["proof_dep_off"][gi])
        d_len = int(ds.decls["proof_dep_len"][gi])
        if d_len == 0:
            continue
        p_list: list[int] = []
        for cid in ds.deps[d_off : d_off + d_len]:
            pi = ds.cid_to_idx.get(int(cid))
            if pi is not None and pi < int(gi) and bool(valid_type[pi]):
                p_list.append(pi)
        if p_list:
            causal_deps[int(gi)] = p_list

    print(
        f"[lbcj-gpu] device={device} | file={args.lbcj} | total={ds.n_decls} paired={len(paired_idx)} "
        f"(train={len(train_idx)} test={len(test_idx)} with_causal_deps={len(causal_deps)}) "
        f"| H={args.hidden_dim} D={args.latent_dim} B={args.batch_size} lam={args.lam}"
    )

    model = VectorizedDagEncoder(args.hidden_dim, args.latent_dim, args.const_buckets).to(device)
    sigreg = StratifiedCenteredSIGReg17(num_slices=args.num_slices).to(device)
    opt = torch.optim.AdamW(model.parameters(), lr=args.lr, weight_decay=1e-4)
    rng = np.random.default_rng(42)

    for epoch in range(1, args.epochs + 1):
        t0 = time.perf_counter()
        perm = rng.permutation(train_idx)
        pred_acc = 0.0
        reg_acc = 0.0
        prem_acc = 0.0
        steps = 0
        model.train()
        for start in range(0, len(perm), args.batch_size):
            batch_ids = perm[start : start + args.batch_size]
            if len(batch_ids) < 8:
                continue
            sub = ds.decls[batch_ids]
            strata_cpu = ds.kind_stratum(sub["decl_kind"])
            b_type = pack_dag_batch(ds.nodes, sub["type_node_off"], sub["type_node_len"])
            b_proof = pack_dag_batch(ds.nodes, sub["proof_node_off"], sub["proof_node_len"])
            b_mask = pack_dag_batch(ds.nodes, sub["proof_node_off"], sub["proof_node_len"], 0.30, rng)

            zt = model(b_type, device)
            zp = model(b_proof, device)
            zm = model(b_mask, device)

            stacked = torch.stack([zt, zp, zm], dim=0)
            centroid = stacked.mean(dim=0, keepdim=True)
            pred_loss = (stacked - centroid).square().mean()
            reg_loss = (
                sigreg(zt, strata_cpu) + sigreg(zp, strata_cpu) + sigreg(zm, strata_cpu)
            ) / 3.0
            loss = (1.0 - args.lam) * pred_loss + args.lam * reg_loss

            # Causal proof-free premise retrieval InfoNCE using bilinear (q_head, k_head)
            prem_loss_val = 0.0
            if args.premise_weight > 0.0:
                q_pos_rows: list[int] = []
                pos_prem_ids: list[int] = []
                for row_i, gi in enumerate(batch_ids):
                    plist = causal_deps.get(int(gi))
                    if plist:
                        q_pos_rows.append(row_i)
                        pos_prem_ids.append(plist[int(rng.integers(0, len(plist)))])
                if len(q_pos_rows) >= 8:
                    prem_arr = np.array(pos_prem_ids, dtype=np.int64)
                    prem_sub = ds.decls[prem_arr]
                    b_prem = pack_dag_batch(ds.nodes, prem_sub["type_node_off"], prem_sub["type_node_len"])
                    z_prem = model(b_prem, device)
                    q_idx = torch.tensor(q_pos_rows, dtype=torch.long, device=device)
                    q_vec = model.query_proj(zt[q_idx])
                    k_vec = model.key_proj(z_prem)
                    logits = (q_vec @ k_vec.T) / args.tau
                    targets = torch.arange(len(q_pos_rows), device=device)
                    prem_loss = F.cross_entropy(logits, targets)
                    loss = loss + args.premise_weight * prem_loss
                    prem_loss_val = float(prem_loss.item())

            opt.zero_grad(set_to_none=True)
            loss.backward()
            torch.nn.utils.clip_grad_norm_(model.parameters(), 2.0)
            opt.step()

            pred_acc += float(pred_loss.item())
            reg_acc += float(reg_loss.item())
            prem_acc += prem_loss_val
            steps += 1

        dt = time.perf_counter() - t0
        print(
            f"  epoch {epoch:02d}/{args.epochs} | pred_mse={pred_acc/max(steps,1):.4f} "
            f"sigreg={reg_acc/max(steps,1):.4f} prem_nce={prem_acc/max(steps,1):.4f} "
            f"| {dt:.2f}s ({len(train_idx)/max(dt,1e-6):.0f} decls/s)"
        )

    # Evaluate held-out cross-view retrieval R@1 / R@10, effective rank, and causal premise R@10 / R@50.
    model.eval()
    eval_slice = test_idx[: min(len(test_idx), 1024)]
    with torch.no_grad():
        sub = ds.decls[eval_slice]
        zt_raw = model(pack_dag_batch(ds.nodes, sub["type_node_off"], sub["type_node_len"]), device)
        zp_raw = model(pack_dag_batch(ds.nodes, sub["proof_node_off"], sub["proof_node_len"]), device)
        zt = F.normalize(zt_raw, dim=-1)
        zp = F.normalize(zp_raw, dim=-1)
        sim = zt @ zp.T
        ranks = (sim > sim.diag().unsqueeze(1)).sum(dim=1)
        r1 = float((ranks < 1).float().mean().item()) * 100.0
        r10 = float((ranks < 10).float().mean().item()) * 100.0
        cov = torch.cov(zt_raw.T)
        evals = torch.linalg.eigvalsh(cov).clamp_min(1e-9)
        p = evals / evals.sum()
        eff_rank = float(torch.exp(-(p * torch.log(p)).sum()).item())

        # Causal premise retrieval R@10 / R@50 against all prior type embeddings
        max_test_idx = int(eval_slice.max()) if len(eval_slice) > 0 else 0
        cand_idx = np.nonzero(valid_type[: max_test_idx + 1])[0]
        cand_pos = {int(c): i for i, c in enumerate(cand_idx)}
        key_chunks: list[torch.Tensor] = []
        for s0 in range(0, len(cand_idx), args.batch_size):
            c_sub = ds.decls[cand_idx[s0 : s0 + args.batch_size]]
            z_c = model(pack_dag_batch(ds.nodes, c_sub["type_node_off"], c_sub["type_node_len"]), device)
            key_chunks.append(model.key_proj(z_c))
        all_keys = torch.cat(key_chunks, dim=0) if key_chunks else torch.empty((0, args.latent_dim), device=device)
        q_test = model.query_proj(zt_raw)
        hit10 = 0
        hit50 = 0
        n_prem_eval = 0
        for row_i, gi in enumerate(eval_slice):
            plist = [cand_pos[pi] for pi in causal_deps.get(int(gi), []) if pi in cand_pos]
            if not plist:
                continue
            limit = cand_pos.get(int(gi), len(cand_idx))
            if limit == 0:
                continue
            scores = q_test[row_i] @ all_keys[:limit].T
            top50 = torch.topk(scores, k=min(50, limit)).indices.tolist()
            pset = set(plist)
            if any(x in pset for x in top50[:10]):
                hit10 += 1
            if any(x in pset for x in top50):
                hit50 += 1
            n_prem_eval += 1
        pr10 = 100.0 * hit10 / max(n_prem_eval, 1)
        pr50 = 100.0 * hit50 / max(n_prem_eval, 1)
        print(
            f"[EVAL held-out N={len(eval_slice)}] CrossView R@1={r1:.2f}% R@10={r10:.2f}% | "
            f"Premise(N={n_prem_eval}) R@10={pr10:.2f}% R@50={pr50:.2f}% | EffRank={eff_rank:.1f}/{args.latent_dim}"
        )

    if args.save is not None:
        args.save.parent.mkdir(parents=True, exist_ok=True)
        torch.save({"model": model.state_dict(), "args": vars(args)}, args.save)
        print(f"[SAVED] {args.save}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
