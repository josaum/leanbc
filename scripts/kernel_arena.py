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

from kernel_cases import binder_variant, generate

FIXTURES = Path(__file__).resolve().parents[1] / "tests" / "kernel-arena"
# Derived from the reviewed 11ac4984... archive. Upstream rebuilds the tar
# headers on publication, but names, verdicts, sharding order and bytes matter.
EXPORTS_SHA256 = "10687d23865aa11a0574de5990503633cf329d2596cb957210b7fca468dc2dee"
EXPORT_COUNT = 238
EXPORT_BYTES = 56_138_813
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


# Exit code 1 is shared by kernel errors, bad command lines and I/O failures.
# Never infer rejection from the exit status alone.
INCONCLUSIVE = re.compile(
    r"fuel exhausted|OutOfFuel|RecursionLimit|CallDepthExceeded|recursion depth|call depth|"
    r"stack overflow|memory allocation|out of memory|i/o error|missing import|no such file|"
    r"\bpanic(?:ked)?\b|heartbeat limit|maximum recursion|interrupted|internal error",
    re.I,
)
KERNEL_ERROR = re.compile(
    r"error: (?:type mismatch|invalid (?:constructor|inductive|recursor|quotient|projection)|"
    r"expected (?:Pi|Sort)|illegal Prop elimination|strict positivity violation|"
    r"duplicate (?:universe parameter|declaration)|unbound (?:de Bruijn|universe parameter)|"
    r"universe level arity mismatch|safe declaration|forbidden self/forward reference|"
    r"unknown (?:constant|local fvar)|unexpected free variable)"
)


# The bundle CLI prints the Rust variant. VM errors and missing builtins
# are inconclusive even when wrapped in a Kernel diagnostic.
BUNDLE_ERROR = re.compile(
    r"error: Kernel\((?:UnknownConst|DuplicateDeclaration|UnexpectedBVar|UnknownFVar|"
    r"LevelArityMismatch|DuplicateLevelParam|UnboundLevelParam|FreeVarInInput|LooseBVarInInput|"
    r"ForwardOrSelfRef|InvalidConstructor|ExpectedSort|ExpectedPi|TypeMismatch|InvalidProj|"
    r"PropEliminationForbidden|UnsafeDependency|InvalidInductive|NonStrictlyPositive|"
    r"InvalidRecursor|InvalidQuot)\b"
)


def run(cmd, timeout, memory_mib=3072):
    """Keep tool failures distinct from semantic disagreements."""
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
                if time.monotonic() - start > timeout or peak > memory_mib * 1024:
                    proc.kill()
                    proc.communicate()
                    raise RuntimeError(f"resource limit ({timeout}s, {memory_mib} MiB RSS) for {cmd}")
    if proc.returncode not in (0, 1) or INCONCLUSIVE.search(text):
        raise RuntimeError(f"inconclusive exit {proc.returncode} for {cmd}: {text[:600]}")
    return proc.returncode, text, round(time.monotonic() - start, 4), peak


def verdict(engine, code, text, count, duplicate):
    """Require a positive check or a recognized rejection on each path."""
    if code == 0:
        if engine == "lean":
            return True if text.strip() == "Lean default kernel accepts the solution" else None
        if engine == "fresh":
            return True if text.strip() == "replaying ArenaInput with --fresh" else None
        if engine == "stream":
            return True if text.startswith("OK [stream]") and f"decls={count} verified={count} " in text else None
        if engine == "compile":
            return True if text.startswith("Compiled ") else None
        if text.startswith("VERIFIED OK") and re.search(rf"Declarations checked: {count}\b", text):
            return True
        return None
    if code != 1:
        return None
    if duplicate:
        if engine == "fresh":
            return False if "environment already contains" in text else None
        return False if "duplicate declaration" in text.lower() else None
    if engine == "lean":
        if text.startswith(("Lean default kernel rejects the solution:", "Quotient post-check rejects the solution:",
                            "Lean default kernel accepts the solution\nQuotient post-check rejects the solution:")):
            return False
    elif engine == "fresh":
        if "uncaught exception: while replaying declaration " in text:
            return False
    elif engine == "bundle":
        if BUNDLE_ERROR.match(text):
            return False
    elif engine != "compile" and KERNEL_ERROR.match(text):
        return False
    return None


def check_mutation(engine, text, family):
    """A malformed helper or unrelated error must never pass a negative control."""
    arity = family == "instantiation"
    if engine in ("lean", "fresh"):
        expected = ("incorrect number of universe levels parameters for 'ident'" if arity else
                    "declaration type mismatch, 'candidate'")
        if "while replaying declaration 'candidate'" not in text:
            raise RuntimeError(f"wrong declaration rejected: {text[:600]}")
    elif engine == "bundle":
        expected = "LevelArityMismatch" if arity else 'TypeMismatch { const_name: "candidate"'
    else:
        expected = "universe level arity mismatch" if arity else "type mismatch in `candidate`"
    if expected not in text:
        raise RuntimeError(f"wrong {engine} rejection: {text[:600]}")


def probe_candidate(source, obj, binary, count, timeout):
    """Recheck Lean's inferred type and compare both transitive axiom sets."""
    inferred = obj.with_name("Inferred.olean")
    inferred.unlink(missing_ok=True)
    code, text, _, _ = run([source.parent / "bridge", "--probe", inferred, source], timeout)
    if code or not inferred.exists():
        raise RuntimeError(f"Lean inference failed: {text[:600]}")
    info = json.loads(text)
    code, text, _, _ = run([binary, "stream", inferred, "--no-analyze"], timeout)
    if verdict("stream", code, text, count, False) is not True:
        raise RuntimeError(f"inferred type failed: {text[:600]}")
    code, text, _, _ = run([binary, "audit", obj, "--axioms", "candidate"], timeout)
    matches = re.findall(r"^AXIOMS \| candidate: \[(.*)\]$", text, re.M)
    if code or len(matches) != 1:
        raise RuntimeError(f"missing axiom report: {text[:600]}")
    axioms = matches[0].split(", ") if matches[0] else []
    if sorted(axioms) != sorted(info["axioms"]):
        raise RuntimeError(f"axiom disagreement: Lean={info['axioms']}, LeanBC={axioms}")
    return dict(axioms=axioms, inferred_type_changed=info["changed"])


def replay(name, source, accept, binary, lean, timeout, lean_mib=9216, family=None):
    root = source.parent
    obj = root / "ArenaInput.olean"
    duplicate = name in DUPLICATES
    parts = split_duplicate(source, root) if duplicate else [source]
    obj.unlink(missing_ok=True)
    code, text, _, _ = run([root / "bridge", obj, *parts], 60)
    if code or not obj.exists() or not text.strip().isdigit() or int(text) == 0:
        raise RuntimeError(f"conversion failed: {text[:600]}")
    count = int(text)
    observations = {}
    diagnostics = {}

    def observe(engine, cmd):
        limit = lean_mib if engine == "lean" else 3072
        code, output, seconds, peak = run(cmd, timeout, limit)
        seen = verdict(engine, code, output, count, duplicate)
        if seen is None:
            raise RuntimeError(f"inconclusive {engine} exit {code}: {output[:600]}")
        observations[engine] = dict(accepted=seen, seconds=seconds, sampled_peak_kib=peak)
        expected = not duplicate if engine == "compile" else accept
        if seen != expected:
            diagnostics[engine] = output[:600]
        elif family and not seen:
            check_mutation(engine, output, family)
        return output

    # The original export is the reference. In particular the bridge must
    # never be able to turn a rejected export into a matching pair of accepts.
    checker = lean / "bin" / "leanchecker"
    observe("lean", [checker, "--from-export", source])
    text = observe("stream", [binary, "stream", obj, "--no-analyze"])
    focused = name in PROBES or name.startswith("generated/")
    if focused:
        observe("fresh", [checker, "--fresh", "--verbose", "ArenaInput"])
        observe("check", [binary, "check", obj])
    if focused or not accept:
        observe("standalone", [binary, "check", obj, "--no-imports"])
    bundle = obj.with_suffix(".lbc")
    bundle.unlink(missing_ok=True)
    observe("compile", [binary, "compile", obj, "--no-imports", "-o", bundle])
    if bundle.exists() != (not duplicate):
        raise RuntimeError(f"unexpected bundle availability: {diagnostics}")
    if not duplicate:
        observe("bundle", [binary, "check", bundle])
    if diagnostics:
        raise RuntimeError(f"expected accept={accept}, observations={observations}, disagreements={diagnostics}")
    if name == SHORT:
        # Eager congruence used 14.6M nodes. Reducing the selected case uses fewer than 25k.
        scratch = re.search(r"peak_scratch=(\d+)", text)
        if not scratch or int(scratch[1]) > 100_000:
            raise RuntimeError(f"unused branch evaluated: {text[:600]}")
    if name == SHORT + "-bad" and "type mismatch in `short_circuit_and_bad`" not in text:
        raise RuntimeError(f"unexpected conditional rejection: {text[:600]}")
    details = probe_candidate(source, obj, binary, count, timeout) if family and accept else {}
    stream = observations["stream"]
    return dict(case=name, expected=accept, decls=count, **stream, engines=observations, **details,
                sha256=hashlib.sha256(source.read_bytes()).hexdigest())


def shard(value):
    try:
        index, total = map(int, value.split("/"))
        if 1 <= index <= total <= 238:
            return index, total
    except ValueError:
        pass
    raise argparse.ArgumentTypeError("expected 1-based INDEX/TOTAL, e.g. 1/3")


def build_bridge(root):
    if "version 4.35.0," not in subprocess.check_output(["lean", "--version"], text=True):
        raise SystemExit("Use Lean 4.35.0 for this snapshot.")
    lean = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_STACK, (64 * 1024**2, 64 * 1024**2))
    os.environ["LEAN_NUM_THREADS"] = "1"
    subprocess.run(["lean", "-j1", "-c", root / "bridge.c", FIXTURES / "Bridge.lean"], check=True)
    subprocess.run([lean / "bin" / "leanc", "-O2", "-o", root / "bridge", root / "bridge.c"], check=True)
    os.environ["LEAN_PATH"] = os.pathsep.join([str(root), str(lean / "lib" / "lean")])
    return lean


def exports_digest(archive):
    """Hash length-prefixed paths and file contents in replay order."""
    digest = hashlib.sha256()
    total = 0
    for position, entry in enumerate(archive):
        total += entry.size
        if (entry.type not in (tarfile.REGTYPE, tarfile.AREGTYPE) or entry.issparse()
                or entry.size < 0 or total > EXPORT_BYTES or position >= EXPORT_COUNT):
            raise ValueError(f"unexpected Arena entry {entry.name!r}")
        name = entry.name.encode("utf-8")
        digest.update(len(name).to_bytes(4, "big"))
        digest.update(name)
        digest.update(entry.size.to_bytes(8, "big"))
        with archive.extractfile(entry) as data:
            for chunk in iter(lambda: data.read(1024 * 1024), b""):
                digest.update(chunk)
    return digest.hexdigest()


def replay_archive(args, source, compare):
    index, total = args.shard
    limits = json.loads((FIXTURES / "timeouts.json").read_text())
    with tarfile.open(args.archive, mode="r:gz") as archive:
        # Authenticate the entire snapshot before replaying even a single shard.
        if exports_digest(archive) != EXPORTS_SHA256:
            raise SystemExit("Unexpected Arena exports. Review the snapshot before updating its hash.")
        if args.variants and index == 1:
            for depth in (1, 4, 16, 96):
                for valid in (True, False):
                    source.write_text(binder_variant(depth, valid))
                    name = f"generated/binders-{depth}-{'valid' if valid else 'invalid'}"
                    compare(name, valid)
        seen = set()
        for position, entry in enumerate(archive):
            verdict_label, path = entry.name.split("/", 1)
            name = path.removesuffix(".ndjson")
            if name in seen or verdict_label not in ("good", "bad") or not entry.isfile():
                raise RuntimeError(f"invalid archive entry {entry.name}")
            seen.add(name)
            if position % total != index - 1 or (not args.full and name not in PROBES):
                continue
            source.write_bytes(archive.extractfile(entry).read())
            compare(name, verdict_label == "good", limits.get(name, 60))
            if args.variants and name == MAGMA:
                change_magma_operation(source)
                compare("generated/magma-add-mod-7", False)
        if not PROBES <= seen or len(seen) != EXPORT_COUNT:
            raise RuntimeError(f"incomplete archive ({len(seen)} cases)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("archive", type=Path, nargs="?", help="pinned Arena export archive")
    parser.add_argument("--full", action="store_true", help="compare all 238 exports to leanchecker")
    parser.add_argument("--variants", action="store_true", help="add eight binder proofs and one altered countermodel")
    parser.add_argument("--shard", type=shard, default=(1, 1), help="run archive shard INDEX/TOTAL with --full")
    parser.add_argument("--lean-memory-mib", type=int, default=9216, help="RSS limit for leanchecker --from-export")
    parser.add_argument("--pairs", type=int, default=0, help="number of generated valid/invalid pairs")
    parser.add_argument("--seed", type=int, default=0, help="seed for generated pairs")
    parser.add_argument("--start", type=int, default=0, help="first pair index, starting at zero")
    parser.add_argument("--failures", type=Path, help="save failing original exports to this directory")
    args = parser.parse_args()
    if not args.archive and (not args.pairs or args.full or args.variants):
        parser.error("provide an archive or use --pairs without archive flags")
    if args.shard != (1, 1) and not args.full:
        parser.error("--shard requires --full")
    if args.pairs < 0 or args.start < 0 or args.lean_memory_mib <= 0:
        parser.error("invalid pair range or memory limit")
    binary = args.binary.resolve()
    failed = []
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        source = root / "input.ndjson"
        lean = build_bridge(root)

        def compare(name, accept, timeout=60, family=None):
            try:
                row = replay(name, source, accept, binary, lean, timeout, args.lean_memory_mib, family)
            except (RuntimeError, subprocess.SubprocessError, json.JSONDecodeError) as err:
                failed.append(name)
                data = source.read_bytes()
                row = dict(case=name, expected=accept, error=str(err), sha256=hashlib.sha256(data).hexdigest())
                if args.failures:
                    args.failures.mkdir(parents=True, exist_ok=True)
                    (args.failures / (row["sha256"] + ".ndjson")).write_bytes(data)
            print(json.dumps(row), flush=True)

        if args.archive:
            replay_archive(args, source, compare)
        for index in range(args.start, args.start + args.pairs):
            family, (valid, invalid) = generate(args.seed, index)
            for accept, data in ((True, valid), (False, invalid)):
                source.write_text(data)
                name = f"pairs/{args.seed}/{index}/{family}/{'valid' if accept else 'invalid'}"
                compare(name, accept, family=family)
    if failed:
        raise SystemExit(f"{len(failed)} failed comparisons: {', '.join(failed[:10])}")


if __name__ == "__main__":
    main()
