#!/usr/bin/env python3
"""Zero-mirror GCS streaming corpus feeder for Google DeepMind's `formal-papers` / `PaperLib` (85,809 modules).

Streams any topic regex (e.g. Riemann Hypothesis / Zeta / Prime Number Theorem / `@[megatheorem]`)
or horizontal shard (`--shard k/N`) directly from `formal-papers-cache` on GCS, unpacks `.ltar`
artifacts into module paths via `leantar`, and feeds them into a single pinned-spine `leanbc corpus`
invocation (verifying shared Mathlib/Init ONCE, then verifying each PaperLib module's delta in ms).
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import urllib.request

DEFAULT_REV = "73c76b4ba5589d4214cc55baeacc7d3984d29c86"
DEFAULT_TOOLCHAIN_DIR = "leanprover--lean4---v4.36.0"
GCS_BASE = "https://storage.googleapis.com/formal-papers-cache"


def load_manifest(cache_path: Path, rev: str, toolchain_dir: str) -> dict[str, tuple[str, str]]:
    if not cache_path.exists():
        url = f"{GCS_BASE}/modules/google-deepmind/formal-papers/tc/{toolchain_dir}/{rev}.jsonl.gz"
        print(f"[gcs] Downloading PaperLib manifest ({rev[:10]}) -> {cache_path}", file=sys.stderr)
        cache_path.parent.mkdir(parents=True, exist_ok=True)
        urllib.request.urlretrieve(url, cache_path)
    out: dict[str, tuple[str, str]] = {}
    with gzip.open(cache_path, "rt", encoding="utf-8") as gz:
        hdr = json.loads(gz.readline())
        print(
            f"[gcs] Loaded manifest: schema={hdr.get('schema')} count={hdr.get('count')}",
            file=sys.stderr,
        )
        for line in gz:
            mod, in_hash, ltar, _sha = json.loads(line)
            out[mod] = (in_hash, ltar)
    return out


def fetch_and_unpack_modules(
    mods: list[str],
    manifest: dict[str, tuple[str, str]],
    work_dir: Path,
    leantar: str,
    workers: int = 16,
) -> list[Path]:
    lib_root = work_dir / "lib" / "lean"
    ir_root = work_dir / "ir"
    tmp_art = work_dir / "tmp_art"
    lib_root.mkdir(parents=True, exist_ok=True)
    ir_root.mkdir(parents=True, exist_ok=True)
    tmp_art.mkdir(parents=True, exist_ok=True)

    to_fetch: list[tuple[str, str, str]] = []
    olean_paths: list[Path] = []
    for mod in mods:
        olean_p = lib_root / f"{mod}.olean"
        olean_paths.append(olean_p)
        if olean_p.exists():
            continue
        if mod not in manifest:
            print(f"[warn] Module not in manifest: {mod}", file=sys.stderr)
            continue
        in_hash, ltar = manifest[mod]
        to_fetch.append((mod, in_hash, ltar))

    if to_fetch:
        art_base = f"{GCS_BASE}/artifacts/google-deepmind/formal-papers/"

        def _dl(item: tuple[str, str, str]) -> tuple[str, str, Path]:
            mod, in_hash, ltar = item
            chash = ltar[:-5] if ltar.endswith(".ltar") else ltar
            dst = tmp_art / ltar
            if not dst.exists():
                urllib.request.urlretrieve(art_base + chash + ".art", dst)
            return mod, in_hash, dst

        print(f"[gcs] Fetching {len(to_fetch)} .ltar artifact(s) ({workers} workers)...", file=sys.stderr)
        with ThreadPoolExecutor(max_workers=workers) as pool:
            fetched = list(pool.map(_dl, to_fetch))

        # Unpack each module into an isolated subdir so flat basenames never collide, then move cleanly.
        jobs = []
        unpack_dirs: list[tuple[str, Path, Path]] = []
        for idx, (mod, in_hash, art_p) in enumerate(fetched):
            u_lib = tmp_art / f"u_{idx}" / "lib"
            u_ir = tmp_art / f"u_{idx}" / "ir"
            u_lib.mkdir(parents=True, exist_ok=True)
            u_ir.mkdir(parents=True, exist_ok=True)
            jobs.append({"file": str(art_p), "hash": in_hash, "base": [str(u_lib), str(u_ir)]})
            unpack_dirs.append((mod, u_lib, art_p))

        subprocess.run(
            [leantar, "-f", "-x", "-j", "-"],
            input=json.dumps(jobs).encode(),
            check=True,
        )

        for mod, u_lib, art_p in unpack_dirs:
            dst_dir = lib_root / Path(mod).parent
            dst_dir.mkdir(parents=True, exist_ok=True)
            base_name = Path(mod).name
            for f in u_lib.iterdir():
                if f.is_file() and f.name.startswith(base_name + "."):
                    shutil.move(str(f), str(dst_dir / f.name))
            shutil.rmtree(u_lib.parent, ignore_errors=True)
            if art_p.exists():
                art_p.unlink()

    return [p for p in olean_paths if p.exists()]


def resolve_paperlib_closure(
    seeds: list[str],
    manifest: dict[str, tuple[str, str]],
    rev: str,
) -> list[str]:
    """Resolve transitive PaperLib.* imports from GitHub raw sources so `leanbc corpus`
    has every PaperLib dependency unpacked locally."""
    seen: set[str] = set()
    ordered: list[str] = []
    visiting: set[str] = set()

    def dfs(mod: str) -> None:
        if mod in seen or mod in visiting or mod not in manifest:
            return
        visiting.add(mod)
        url = f"https://raw.githubusercontent.com/google-deepmind/formal-papers/{rev}/{mod}.lean"
        try:
            txt = urllib.request.urlopen(url, timeout=15).read().decode("utf-8", errors="replace")
            for imp in re.findall(r"^(?:public\s+)?import\s+(PaperLib\.[A-Za-z0-9_.]+)", txt, re.M):
                dep = imp.replace(".", "/")
                if dep in manifest:
                    dfs(dep)
        except Exception as exc:
            print(f"[warn] Could not read imports for {mod}: {exc}", file=sys.stderr)
        visiting.discard(mod)
        seen.add(mod)
        ordered.append(mod)

    for s in seeds:
        dfs(s)
    return ordered


def parse_shard(spec: str) -> tuple[int, int]:
    parts = spec.split("/")
    if len(parts) != 2:
        raise ValueError(f"invalid --shard '{spec}'; expected k/N (e.g. 0/64)")
    k, n = int(parts[0]), int(parts[1])
    if n <= 0 or not (0 <= k < n):
        raise ValueError(f"invalid --shard '{spec}'; require 0 <= k < N and N > 0")
    return k, n


def default_leanbc_bin() -> str:
    repo_bin = Path(__file__).resolve().parents[1] / "target" / "release" / "leanbc"
    if repo_bin.exists():
        return str(repo_bin)
    return shutil.which("leanbc") or str(repo_bin)


def find_leantar(toolchain_dir: str) -> str:
    candidate = Path.home() / ".elan" / "toolchains" / toolchain_dir / "bin" / "leantar"
    if candidate.exists():
        return str(candidate)
    found = shutil.which("leantar")
    if found:
        return found
    raise FileNotFoundError(
        f"leantar not found at {candidate} or in PATH; install Lean toolchain {toolchain_dir} via elan"
    )


def main() -> int:
    ap = argparse.ArgumentParser(description="Stream Google DeepMind PaperLib shards through leanbc corpus")
    ap.add_argument("--filter", default=None, help="Regex over PaperLib module paths (e.g. 'Riemann|Zeta')")
    ap.add_argument("--module", action="append", default=[], help="Explicit PaperLib module path(s), e.g. PaperLib/AlgebraicGeometry/LangWeilHypersurface/CurveRiemannHypothesis")
    ap.add_argument("--limit", type=int, default=20, help="Max seed modules when using --filter")
    ap.add_argument("--shard", default=None, help="Horizontal shard k/N (0-indexed, e.g. 0/64)")
    ap.add_argument("--resolve-deps", action="store_true", help="Recursively fetch transitive PaperLib.* deps")
    ap.add_argument("--work-dir", default="/tmp/leanbc-paperlib-stream", help="Transient unpack dir")
    ap.add_argument("--manifest-cache", default="/tmp/paperlib_manifest_v4_36_0.jsonl.gz")
    ap.add_argument("--leanbc", default=default_leanbc_bin(), help="Path to leanbc binary")
    ap.add_argument("--lean-path", action="append", default=[], help="Additional .olean search paths (e.g. Mathlib)")
    ap.add_argument("--jsonl", default="/tmp/paperlib_corpus_audit.jsonl", help="Audit JSONL output path")
    ap.add_argument("--continue-on-error", action="store_true")
    ap.add_argument("--no-verify", action="store_true")
    ap.add_argument("--fetch-only", action="store_true", help="Unpack oleans and print paths without invoking leanbc")
    ap.add_argument("--workers", type=int, default=16)
    args = ap.parse_args()

    shard_pair = parse_shard(args.shard) if args.shard else None
    manifest = load_manifest(Path(args.manifest_cache), DEFAULT_REV, DEFAULT_TOOLCHAIN_DIR)

    seeds: list[str] = list(args.module)
    if args.filter:
        pat = re.compile(args.filter, re.I)
        matched = sorted(m for m in manifest if pat.search(m))
        if shard_pair is not None:
            k, n = shard_pair
            matched = [m for i, m in enumerate(matched) if i % n == k]
        seeds.extend(matched[: args.limit])
    elif shard_pair is not None and not seeds:
        k, n = shard_pair
        all_mods = sorted(manifest.keys())
        seeds = [m for i, m in enumerate(all_mods) if i % n == k][: args.limit]

    if not seeds:
        print("error: specify --module, --filter, or --shard", file=sys.stderr)
        return 2

    all_to_fetch = resolve_paperlib_closure(seeds, manifest, DEFAULT_REV) if args.resolve_deps else seeds
    leantar = find_leantar(DEFAULT_TOOLCHAIN_DIR)
    work_dir = Path(args.work_dir)
    fetch_and_unpack_modules(all_to_fetch, manifest, work_dir, leantar, workers=args.workers)

    lib_root = work_dir / "lib" / "lean"
    target_oleans = [lib_root / f"{m}.olean" for m in seeds if (lib_root / f"{m}.olean").exists()]
    list_file = work_dir / "targets.txt"
    list_file.write_text("\n".join(str(p) for p in target_oleans) + "\n", encoding="utf-8")
    print(
        f"[ready] Unpacked {len(all_to_fetch)} PaperLib module(s); {len(target_oleans)} target(s) -> {list_file}",
        file=sys.stderr,
    )
    if args.fetch_only:
        for p in target_oleans:
            print(p)
        return 0

    if not Path(args.leanbc).exists() and shutil.which(args.leanbc) is None:
        print(
            f"error: leanbc binary not found at '{args.leanbc}'; build it with `cargo build --release -p lbc-cli`",
            file=sys.stderr,
        )
        return 2

    cmd = [args.leanbc, "corpus", "--list", str(list_file), "--jsonl", args.jsonl, "--lean-path", str(lib_root)]
    for lp in args.lean_path:
        cmd.extend(["--lean-path", lp])
    if args.continue_on_error:
        cmd.append("--continue-on-error")
    if args.no_verify:
        cmd.append("--no-verify")
    print("[exec]", " ".join(cmd), file=sys.stderr)
    return subprocess.call(cmd)


if __name__ == "__main__":
    raise SystemExit(main())
