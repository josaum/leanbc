"""Replay pinned Lean Kernel Arena exports on Linux. The default is twelve regressions."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import tarfile
import tempfile
import time

FIXTURES = Path(__file__).resolve().parents[1] / "tests" / "kernel-arena"
ARCHIVE_SHA256 = "11ac498471937f0387e10dc9b29f78492450a8845fffb8fece51f113d41377d2"
DUPLICATES = {
    "tutorial/132_dup_defs", "tutorial/133_dup_ind_def", "tutorial/134_dup_ctor_def",
    "tutorial/135_dup_rec_def", "tutorial/138_dup_ctor_rec", "tutorial/139_DupConCon",
}
MAGMA = "perf/magma-list-pair-n7"
SHORT = "perf/short-circuit-and"
PROBES = DUPLICATES | {
    MAGMA, SHORT, SHORT + "-bad",
    "tutorial/091_projProp3", "tutorial/136_misnamed_rec_user", "tutorial/137_dup_rec_def2",
}


def split_duplicate(source, root):
    """Preserve the order of individual constants in malformed mutual groups."""
    prefix, parts = [], []

    def emit(decl):
        path = root / f"part-{len(parts)}.ndjson"
        path.write_text("\n".join([*prefix, json.dumps(decl)]) + "\n")
        parts.append(path)

    for line in source.read_text().splitlines():
        row = json.loads(line)
        if "inductive" in row:
            keys = ("types", "ctors", "recs")
            for key in keys:
                for item in row["inductive"][key]:
                    emit({"inductive": {k: [item] if k == key else [] for k in keys}})
        elif "def" in row:
            emit(row)
        else:
            prefix.append(line)
    return parts


def change_magma_operation(source):
    """Falsify the finite countermodel without changing its proof or types."""
    # In the SHA-pinned n7 export, node 6200 is Nat.mul applied to zero
    # (446). Both summands share it. Using one (2489) changes the operation
    # from constant zero to addition modulo seven, falsifying EquationLHS.
    old = b'{"app":{"arg":446,"fn":6199},"ie":6200}'
    new = b'{"app":{"arg":2489,"fn":6199},"ie":6200}'
    data = source.read_bytes()
    if data.count(old) != 1:
        raise RuntimeError("unexpected finite countermodel expression")
    source.write_bytes(data.replace(old, new))


def binder_variant(depth, valid):
    """Prove ∀ P : Prop, P → … → P, or return P itself instead of its proof."""
    rows = [
        {"meta": {"exporter": {"name": "leanbc-test", "version": "0.1.0"},
                  "format": {"version": "3.1.0"}, "lean": {"version": "4.35.0",
                  "githash": "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"}}},
        {"in": 1, "str": {"pre": 0, "str": "binderTest"}},
    ]

    def expr(**node):
        idx = len(rows) - 2
        rows.append({"ie": idx, **node})
        return idx

    prop = expr(sort=0)
    variables = [expr(bvar=i) for i in range(depth + 1)]
    ty = variables[depth]
    value = variables[depth - 1 if valid else depth]
    for domain in reversed([prop, *variables[:depth]]):
        binder = {"name": 0, "type": domain, "binderInfo": "default"}
        ty = expr(forallE=dict(binder, body=ty))
        value = expr(lam=dict(binder, body=value))
    rows.append({"thm": {"all": [1], "levelParams": [], "name": 1, "type": ty, "value": value}})
    return "".join(json.dumps(row) + "\n" for row in rows)


def check(cmd, accept, timeout=60, duplicate=False):
    """Never count a crash, resource limit, or failed conversion as a rejection."""
    start = time.monotonic()
    peak = 0
    with subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True) as proc:
        while True:
            try:
                text = proc.communicate(timeout=0.05)[0]
                break
            except subprocess.TimeoutExpired:
                try:
                    status = Path(f"/proc/{proc.pid}/status").read_text()
                except FileNotFoundError:
                    status = ""
                match = re.search(r"VmRSS:\s+(\d+)", status)
                if match:
                    peak = max(peak, int(match[1]))
                if time.monotonic() - start > timeout or peak > 3 * 1024**2:
                    proc.kill()
                    proc.communicate()
                    raise RuntimeError(f"resource limit ({timeout}s, 3 GiB RSS) for {cmd}")
    if proc.returncode != (0 if accept else 1):
        raise RuntimeError(f"unexpected exit {proc.returncode} for {cmd}: {text[:600]}")
    if not accept:
        if duplicate and "duplicate declaration" not in text.lower():
            raise RuntimeError(f"did not reject duplicate declaration: {text[:600]}")
        if not text or re.search(
            "fuel exhausted|recursion depth|call depth|stack overflow|memory allocation|"
            "out of memory|i/o error|missing import|no such file|panicked", text, re.I
        ):
            raise RuntimeError(f"inconclusive rejection for {cmd}: {text[:600]}")
    return text, round(time.monotonic() - start, 4), peak


def replay(name, source, accept, binary, lean, timeout):
    root = source.parent
    obj = root / "ArenaInput.olean"
    duplicate = name in DUPLICATES
    parts = split_duplicate(source, root) if duplicate else [source]
    count = int(subprocess.check_output([root / "bridge", obj, *parts], timeout=60))
    text, elapsed, peak = check([binary, "stream", obj, "--no-analyze"], accept, timeout, duplicate)
    if accept and (not count or f"decls={count} verified={count} " not in text):
        raise RuntimeError(f"incomplete verification: {text[:600]}")
    if not accept and not text.startswith("error: "):
        raise RuntimeError(f"unexpected rejection: {text[:600]}")
    if name == SHORT:
        # Deterministic across hosts. Eager congruence used 14.6M nodes,
        # whereas reducing the selected case uses fewer than 25k.
        scratch = re.search(r"peak_scratch=(\d+)", text)
        if not scratch or int(scratch[1]) > 100_000:
            raise RuntimeError(f"unused branch evaluated: {text[:600]}")
    if name == SHORT + "-bad" and "type mismatch in `short_circuit_and_bad`" not in text:
        raise RuntimeError(f"unexpected conditional rejection: {text[:600]}")
    compare_lean = name in PROBES or name.startswith("generated/")
    if compare_lean:
        # Check both sides of the bridge against the pinned Lean kernel.
        checker = lean / "bin" / "leanchecker"
        check([checker, "--from-export", source], accept, timeout)
        check([checker, "--fresh", "--verbose", "ArenaInput"], accept, timeout)
        check([binary, "check", obj], accept, duplicate=duplicate)
    if compare_lean or not accept:
        check([binary, "check", obj, "--no-imports"], accept, timeout, duplicate)
        bundle = obj.with_suffix(".lbc")
        bundle.unlink(missing_ok=True)
        check([binary, "compile", obj, "--no-imports", "-o", bundle], not duplicate, duplicate=duplicate)
        if duplicate and bundle.exists():
            raise RuntimeError("duplicate declarations produced a binary")
        if not duplicate:
            check([binary, "check", bundle], accept, timeout)
    result = dict(case=name, accepted=accept, decls=count, seconds=elapsed, sampled_peak_kib=peak)
    print(json.dumps(result), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--full", action="store_true", help="replay all 238 available exports")
    parser.add_argument("--variants", action="store_true", help="also check eight binder variants and one altered countermodel")
    args = parser.parse_args()
    if hashlib.sha256(args.archive.read_bytes()).hexdigest() != ARCHIVE_SHA256:
        raise SystemExit("Unexpected Arena archive. Review the snapshot before updating its hash.")
    if "version 4.35.0," not in subprocess.check_output(["lean", "--version"], text=True):
        raise SystemExit("Use Lean 4.35.0 for this snapshot.")
    lean = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    limits = json.loads((FIXTURES / "timeouts.json").read_text())
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_STACK, (64 * 1024**2, 64 * 1024**2))
    os.environ["LEAN_NUM_THREADS"] = "1"
    with tempfile.TemporaryDirectory() as tmp, tarfile.open(args.archive) as archive:
        root = Path(tmp)
        source = root / "input.ndjson"
        subprocess.run(["lean", "-j1", "-c", root / "bridge.c", FIXTURES / "Bridge.lean"], check=True)
        subprocess.run([lean / "bin" / "leanc", "-O2", "-o", root / "bridge", root / "bridge.c"], check=True)
        os.environ["LEAN_PATH"] = os.pathsep.join([tmp, str(lean / "lib" / "lean")])
        if args.variants:
            for depth in (1, 4, 16, 96):
                for valid in (True, False):
                    source.write_text(binder_variant(depth, valid))
                    name = f"generated/binders-{depth}-{'valid' if valid else 'invalid'}"
                    replay(name, source, valid, args.binary.resolve(), lean, 60)
        seen = set()
        for entry in archive:
            verdict, path = entry.name.split("/", 1)
            name = path.removesuffix(".ndjson")
            if not args.full and name not in PROBES:
                continue
            if name in seen or verdict not in ("good", "bad") or not entry.isfile():
                raise RuntimeError(f"invalid archive entry {entry.name}")
            seen.add(name)
            source.write_bytes(archive.extractfile(entry).read())
            try:
                replay(name, source, verdict == "good", args.binary.resolve(), lean, limits.get(name, 60))
                if args.variants and name == MAGMA:
                    change_magma_operation(source)
                    replay("generated/magma-add-mod-7", source, False, args.binary.resolve(), lean, 60)
            except Exception as err:
                raise RuntimeError(f"{name}: {err}") from err
        if not PROBES <= seen or len(seen) != (238 if args.full else len(PROBES)):
            raise RuntimeError(f"incomplete replay ({len(seen)} cases)")


if __name__ == "__main__":
    main()
