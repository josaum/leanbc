#!/usr/bin/env python3
"""
Zero-copy mmap PyTorch trainer for `leanbc` flat post-order `.lbcj` exports.

Implements Balestriero & LeCun's LeJEPA + 17-point Epps-Pulley SIGReg over
topological post-order Lean 4 bytecode DAGs (`v_type`, `v_proof`, `v_mask`),
with stratified-by-DeclKind SIGReg and downstream premise retrieval + complexity
linear probe evaluation.

Usage:
    cargo run --release -p lbc-profile -- <Init/Data/SInt.olean> --jepa-export /tmp/init_sint.lbcj
    python3 scripts/train_lejepa.py /tmp/init_sint.lbcj --epochs 20 --batch-size 512
"""

from __future__ import annotations

import argparse
import mmap
import struct
import time
from pathlib import Path

import numpy as np

try:
    import torch
    import torch.nn as nn
except ImportError as exc:  # pragma: no cover
    raise SystemExit(f"PyTorch is required to run scripts/train_lejepa.py: {exc}")


LBCJ_MAGIC = b"LBCJ"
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
    ]
)
NODE_DTYPE = np.dtype(
    [
        ("op", "u1"),
        ("flags", "u1"),
        ("arity", "u1"),
        ("binfo", "u1"),
        ("c0", "<u4"),
        ("c1", "<u4"),
        ("aux", "<u4"),
    ]
)

assert DECL_DTYPE.itemsize == 56
assert NODE_DTYPE.itemsize == 16


class LbcjMmapDataset:
    """Zero-copy memory-mapped reader for `.lbcj` flat post-order DAG streams."""

    def __init__(self, path: Path) -> None:
        self._fp = path.open("rb")
        self._mm = mmap.mmap(self._fp.fileno(), 0, access=mmap.ACCESS_READ)
        magic, version, num_decls, num_nodes, num_deps, max_nodes = struct.unpack_from(
            "<4sIIIII", self._mm, 0
        )
        if magic != LBCJ_MAGIC or version != 1:
            raise ValueError(f"Unsupported .lbcj header: magic={magic!r}, version={version}")
        self.max_nodes = max_nodes
        off = 32
        self.decls = np.frombuffer(self._mm, dtype=DECL_DTYPE, count=num_decls, offset=off)
        off += num_decls * DECL_DTYPE.itemsize
        self.nodes = np.frombuffer(self._mm, dtype=NODE_DTYPE, count=num_nodes, offset=off)
        off += num_nodes * NODE_DTYPE.itemsize
        self.deps = np.frombuffer(self._mm, dtype="<u4", count=num_deps, offset=off)

    def close(self) -> None:
        self._mm.close()
        self._fp.close()


class SIGRegEppsPulley(nn.Module):
    """Sketched Isotropic Gaussian Regularization via 17-pt Epps-Pulley test."""

    def __init__(self, num_slices: int = 512, num_points: int = 17, t_max: float = 3.0):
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

    def forward(self, z: torch.Tensor) -> torch.Tensor:
        B, D = z.shape
        if B < 2:
            return z.new_zeros(())
        dirs = torch.randn(D, self.num_slices, device=z.device, dtype=z.dtype)
        dirs = dirs / dirs.norm(dim=0, keepdim=True).clamp_min(1e-8)
        u = z @ dirs
        angles = u.unsqueeze(-1) * self.t
        ecf_re = torch.cos(angles).mean(dim=0)
        ecf_im = torch.sin(angles).mean(dim=0)
        err = (ecf_re - self.phi).square() + ecf_im.square()
        return (err * self.weights).sum(dim=-1).mean() * B


def lejepa_bytecode_loss(
    view_latents: list[torch.Tensor],
    sigreg: SIGRegEppsPulley,
    kinds: torch.Tensor | None = None,
    lam: float = 0.05,
    stratify: bool = True,
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
    stacked = torch.stack(view_latents, dim=0)  # [V, B, D]
    centroid = stacked.mean(dim=0, keepdim=True)
    pred_loss = (stacked - centroid).square().mean()

    if not stratify or kinds is None:
        reg_loss = sum(sigreg(z) for z in view_latents) / len(view_latents)
    else:
        # Strata: Theorem (2) vs Def/Opaque (1,3) vs Other
        strata_ids = torch.where(
            kinds == 2,
            torch.zeros_like(kinds),
            torch.where((kinds == 1) | (kinds == 3), torch.ones_like(kinds), torch.full_like(kinds, 2)),
        )
        reg_terms = []
        for s in (0, 1, 2):
            mask = strata_ids == s
            if int(mask.sum().item()) >= 32:
                w = mask.float().mean()
                # Center stratum residuals `z_s - mu_s` to keep each DeclKind isotropic
                # while preserving inter-stratum centroid separation.
                reg_terms.append(
                    w
                    * sum(sigreg(z[mask] - z[mask].mean(dim=0, keepdim=True)) for z in view_latents)
                    / len(view_latents)
                )
        reg_loss = (
            sum(reg_terms)
            if reg_terms
            else sum(sigreg(z) for z in view_latents) / len(view_latents)
        )

    total = (1.0 - lam) * pred_loss + lam * reg_loss
    return total, pred_loss, reg_loss


class PostOrderDagEncoder(nn.Module):
    """Asymmetric topological post-order DAG encoder (distinguishes App(f,x) vs App(x,f))."""

    def __init__(self, hidden_dim: int = 64, latent_dim: int = 32, const_buckets: int = 256):
        super().__init__()
        self.hidden_dim = hidden_dim
        self.const_buckets = const_buckets
        self.e_op = nn.Embedding(NUM_OPS, hidden_dim)
        self.e_const = nn.Embedding(const_buckets, hidden_dim)
        self.e_bvar = nn.Embedding(16, hidden_dim)
        self.e_flag = nn.Embedding(16, hidden_dim)
        self.w0 = nn.Linear(hidden_dim, hidden_dim, bias=False)
        self.w1 = nn.Linear(hidden_dim, hidden_dim, bias=False)
        self.w2 = nn.Linear(hidden_dim, hidden_dim, bias=False)
        self.bias = nn.Parameter(torch.zeros(hidden_dim))
        self.proj = nn.Linear(2 * hidden_dim, latent_dim)

    def encode_batch(
        self,
        nodes_np: np.ndarray,
        slices: list[tuple[int, int]],
        mask_prob: float = 0.0,
        device: torch.device = torch.device("cpu"),
    ) -> torch.Tensor:
        """Level-synchronous batched post-order evaluation across a minibatch of DAGs."""
        # Pack slices into [B, max_L] tensors so PyTorch evaluates all B DAGs in lockstep!
        B = len(slices)
        max_l = max((ln for _, ln in slices), default=1)
        op = np.full((B, max_l), OP_HOLE, dtype=np.int64)
        fl = np.zeros((B, max_l), dtype=np.int64)
        c0 = np.full((B, max_l), -1, dtype=np.int64)
        c1 = np.full((B, max_l), -1, dtype=np.int64)
        c2 = np.full((B, max_l), -1, dtype=np.int64)
        cb = np.zeros((B, max_l), dtype=np.int64)
        bv = np.zeros((B, max_l), dtype=np.int64)
        valid = np.zeros((B, max_l), dtype=np.float32)
        lengths = np.zeros(B, dtype=np.int64)

        for bi, (off, ln) in enumerate(slices):
            sl = nodes_np[off : off + ln]
            lengths[bi] = max(ln, 1)
            if ln == 0:
                continue
            ops_i = sl["op"].astype(np.int64)
            fl_i = (sl["flags"] & 15).astype(np.int64)
            c0_i = sl["c0"].astype(np.int64)
            c1_i = sl["c1"].astype(np.int64)
            aux_i = sl["aux"].astype(np.int64)
            c0_i = np.where(c0_i == NO_CHILD, -1, c0_i)
            c1_i = np.where(c1_i == NO_CHILD, -1, c1_i)
            c2_i = np.where((ops_i == 7) & (aux_i != NO_CHILD), aux_i, -1)

            if mask_prob > 0.0 and ln > 2:
                drop = np.random.rand(ln - 1) < mask_prob
                ops_i[:-1] = np.where(drop, OP_HOLE, ops_i[:-1])
                c0_i[:-1] = np.where(drop, -1, c0_i[:-1])
                c1_i[:-1] = np.where(drop, -1, c1_i[:-1])
                c2_i[:-1] = np.where(drop, -1, c2_i[:-1])

            op[bi, :ln] = np.minimum(ops_i, NUM_OPS - 1)
            fl[bi, :ln] = fl_i
            c0[bi, :ln] = c0_i
            c1[bi, :ln] = c1_i
            c2[bi, :ln] = c2_i
            cb[bi, :ln] = ((aux_i.astype(np.uint64) * 2654435761) >> 24) % self.const_buckets
            bv[bi, :ln] = np.minimum(aux_i, 15)
            valid[bi, :ln] = 1.0

        op_t = torch.from_numpy(op).to(device)
        fl_t = torch.from_numpy(fl).to(device)
        cb_t = torch.from_numpy(cb).to(device)
        bv_t = torch.from_numpy(bv).to(device)
        c0_t = torch.from_numpy(c0).to(device)
        c1_t = torch.from_numpy(c1).to(device)
        c2_t = torch.from_numpy(c2).to(device)
        valid_t = torch.from_numpy(valid).to(device)

        is_const = ((op_t == 3) | (op_t == 8)).unsqueeze(-1).float()
        is_bvar = (op_t == 0).unsqueeze(-1).float()
        base = (
            self.e_op(op_t)
            + self.e_flag(fl_t)
            + self.e_const(cb_t) * is_const
            + self.e_bvar(bv_t) * is_bvar
            + self.bias
        )  # [B, max_L, H]

        # Sweep topological post-order positions u = 0..max_L-1 (every child < u is already computed).
        states_list: list[torch.Tensor] = []
        batch_idx = torch.arange(B, device=device)
        zero_h = torch.zeros(B, self.hidden_dim, device=device)

        for u in range(max_l):
            acc = base[:, u, :]
            if u > 0:
                prev = torch.stack(states_list, dim=1)  # [B, u, H]
                for child_idx, lin in ((c0_t[:, u], self.w0), (c1_t[:, u], self.w1), (c2_t[:, u], self.w2)):
                    has_c = child_idx >= 0
                    if has_c.any():
                        safe = child_idx.clamp_min(0)
                        gathered = prev[batch_idx, safe]
                        gathered = torch.where(has_c.unsqueeze(-1), gathered, zero_h)
                        acc = acc + lin(gathered)
            hu = torch.tanh(acc) * valid_t[:, u].unsqueeze(-1)
            states_list.append(hu)

        states = torch.stack(states_list, dim=1)  # [B, max_L, H]
        root_idx = torch.from_numpy(lengths - 1).to(device)
        h_root = states[batch_idx, root_idx]
        h_mean = states.sum(dim=1) / valid_t.sum(dim=1, keepdim=True).clamp_min(1.0)
        return self.proj(torch.cat([h_root, h_mean], dim=-1))


def main() -> None:
    ap = argparse.ArgumentParser(description="Train LeJEPA + Stratified SIGReg on .lbcj streams")
    ap.add_argument("lbcj_path", type=Path)
    ap.add_argument("--epochs", type=int, default=15)
    ap.add_argument("--batch-size", type=int, default=512)
    ap.add_argument("--hidden-dim", type=int, default=64)
    ap.add_argument("--latent-dim", type=int, default=32)
    ap.add_argument("--lam", type=float, default=0.05)
    ap.add_argument("--lr", type=float, default=3e-3)
    ap.add_argument("--mask-prob", type=float, default=0.30)
    ap.add_argument("--no-stratify", action="store_true")
    args = ap.parse_args()

    device = torch.device("cuda" if torch.cuda.is_available() else "mps" if torch.backends.mps.is_available() else "cpu")
    ds = LbcjMmapDataset(args.lbcj_path)
    paired_idx = np.nonzero((ds.decls["type_node_len"] > 0) & (ds.decls["proof_node_len"] > 0))[0]
    rng = np.random.default_rng(42)
    rng.shuffle(paired_idx)
    split = int(0.8 * len(paired_idx))
    tr_idx, te_idx = paired_idx[:split], paired_idx[split:]
    print(f"[LBCJ] loaded {len(ds.decls)} decls ({len(paired_idx)} paired), {len(ds.nodes)} nodes -> device={device}")

    model = PostOrderDagEncoder(args.hidden_dim, args.latent_dim).to(device)
    sigreg = SIGRegEppsPulley(num_slices=512, num_points=17, t_max=3.0).to(device)
    opt = torch.optim.AdamW(model.parameters(), lr=args.lr, weight_decay=1e-4)

    t0 = time.perf_counter()
    for ep in range(1, args.epochs + 1):
        rng.shuffle(tr_idx)
        tot_p, tot_r, steps = 0.0, 0.0, 0
        for s in range(0, len(tr_idx), args.batch_size):
            batch = tr_idx[s : s + args.batch_size]
            if len(batch) < 32:
                continue
            d_b = ds.decls[batch]
            t_slices = list(zip(d_b["type_node_off"].tolist(), d_b["type_node_len"].tolist()))
            p_slices = list(zip(d_b["proof_node_off"].tolist(), d_b["proof_node_len"].tolist()))
            kinds = torch.from_numpy(d_b["decl_kind"].astype(np.int64)).to(device)

            z_type = model.encode_batch(ds.nodes, t_slices, mask_prob=0.0, device=device)
            z_proof = model.encode_batch(ds.nodes, p_slices, mask_prob=0.0, device=device)
            z_mask = model.encode_batch(ds.nodes, p_slices, mask_prob=args.mask_prob, device=device)

            loss, pl, rl = lejepa_bytecode_loss(
                [z_type, z_proof, z_mask],
                sigreg,
                kinds=kinds,
                lam=args.lam,
                stratify=not args.no_stratify,
            )
            opt.zero_grad()
            loss.backward()
            opt.step()
            tot_p += float(pl.item())
            tot_r += float(rl.item())
            steps += 1
        if ep == 1 or ep % 5 == 0 or ep == args.epochs:
            print(f"epoch {ep:02d}/{args.epochs} | pred={tot_p/max(steps,1):.4f} | sigreg={tot_r/max(steps,1):.4f}")

    # Evaluate held-out Recall@10 over 500 declarations
    with torch.no_grad():
        eval_b = te_idx[: min(500, len(te_idx))]
        d_e = ds.decls[eval_b]
        zt = model.encode_batch(
            ds.nodes, list(zip(d_e["type_node_off"].tolist(), d_e["type_node_len"].tolist())), device=device
        )
        zp = model.encode_batch(
            ds.nodes, list(zip(d_e["proof_node_off"].tolist(), d_e["proof_node_len"].tolist())), device=device
        )
        zt_n = zt / zt.norm(dim=-1, keepdim=True).clamp_min(1e-8)
        zp_n = zp / zp.norm(dim=-1, keepdim=True).clamp_min(1e-8)
        sim = zt_n @ zp_n.T
        ranks = (sim > sim.diag().unsqueeze(1)).sum(dim=1) + 1
        r1 = float((ranks == 1).float().mean().item() * 100.0)
        r10 = float((ranks <= 10).float().mean().item() * 100.0)
        mrr = float((1.0 / ranks.float()).mean().item())
        print(f"[EVAL n={len(eval_b)}] R@1={r1:.1f}% | R@10={r10:.1f}% | MRR={mrr:.3f} | elapsed={time.perf_counter()-t0:.2f}s")
    ds.close()


if __name__ == "__main__":
    main()
