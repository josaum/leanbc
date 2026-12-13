"""Regression tests for the differential runner, independent of the Lean toolchain."""
import argparse
import io
import json
import sys
import tarfile
import unittest

import kernel_arena as arena
from kernel_cases import FAMILIES, generate


class DifferentialTests(unittest.TestCase):
    def test_pairs_only_switch_the_last_body(self):
        for i, family in enumerate(FAMILIES):
            with self.subTest(family=family.__name__):
                result = generate(42, i)
                self.assertEqual(result, generate(42, i))
                name, (good, bad) = result
                self.assertEqual(name, family.__name__)
                left, right = good.splitlines(), bad.splitlines()
                self.assertEqual(left[:-1], right[:-1])
                first, second = json.loads(left[-1]), json.loads(right[-1])
                kind, = first
                self.assertNotEqual(first[kind].pop("value"), second[kind].pop("value"))
                self.assertEqual(first, second)

    def test_only_completed_checks_count(self):
        text = "OK [stream] 0.05 ms | decls=3 verified=3 |"
        self.assertIs(arena.verdict("stream", 0, text, 3, False), True)
        self.assertIsNone(arena.verdict("stream", 0, text, 4, False))
        self.assertIsNone(arena.verdict("bundle", 0, "VERIFIED OK\nDeclarations checked: 30", 3, False))
        self.assertIsNone(arena.verdict("lean", 0, "", 3, False))

    def test_bad_inputs_and_tool_failures_do_not_count_as_kernel_rejections(self):
        for engine, msg in [
            ("lean", "uncaught exception: expected JSON"),
            ("stream", "error: unknown option"),
            ("bundle", "error: Format(Truncated)"),
            ("bundle", "error: Kernel(Vm { err: InvalidOpcode })"),
            ("bundle", "error: Kernel(UnknownFailure)"),
            ("compile", "error: cannot write file"),
        ]:
            with self.subTest(engine=engine):
                self.assertIsNone(arena.verdict(engine, 1, msg, 1, False))
        for msg in ["panic", "OutOfFuel", "RecursionLimit", "stack overflow", "out of memory"]:
            cmd = [sys.executable, "-c", f"print('error: Kernel({msg})'); raise SystemExit(1)"]
            with self.assertRaisesRegex(RuntimeError, "inconclusive"):
                arena.run(cmd, 10)

    def test_duplicate_must_be_identified(self):
        msg = "uncaught exception: Duplicate declaration: x"
        self.assertIs(arena.verdict("lean", 1, msg, 2, True), False)
        self.assertIsNone(arena.verdict("lean", 1, msg, 2, False))
        self.assertIsNone(arena.verdict("stream", 1, "error: type mismatch", 2, True))

    def test_wrong_reason_and_wrong_declaration_fail(self):
        with self.assertRaisesRegex(RuntimeError, "wrong declaration"):
            arena.check_mutation("lean", "while replaying declaration 'helper'", "dependent")
        with self.assertRaisesRegex(RuntimeError, "wrong stream rejection"):
            arena.check_mutation("stream", "type mismatch in `candidate`", "instantiation")

    def test_archive_pin_covers_exports_and_order_but_ignores_repacking(self):
        def fingerprint(entries, timestamp=0):
            raw = io.BytesIO()
            with tarfile.open(fileobj=raw, mode="w:gz") as archive:
                for name, content in entries:
                    info = tarfile.TarInfo(name)
                    info.mtime = timestamp
                    if content is None:
                        info.type = tarfile.SYMTYPE
                        info.linkname = "good/a.ndjson"
                        archive.addfile(info)
                    else:
                        info.size = len(content)
                        archive.addfile(info, io.BytesIO(content))
            raw.seek(0)
            with tarfile.open(fileobj=raw, mode="r:gz") as archive:
                return arena.exports_digest(archive)

        a = ("good/a.ndjson", b"one")
        b = ("bad/b.ndjson", b"two")
        expected = fingerprint([a, b])
        self.assertEqual(fingerprint([a, b], timestamp=12345), expected)
        for entries in ([b, a], [a], [a, b, b], [a, ("good/b.ndjson", b"two")],
                        [a, ("bad/b.ndjson", b"too")]):
            with self.subTest(entries=entries):
                self.assertNotEqual(fingerprint(entries), expected)
        with self.assertRaises(ValueError):
            fingerprint([a, ("bad/b.ndjson", None)])

    def test_shard_range(self):
        self.assertEqual(arena.shard("2/3"), (2, 3))
        for value in ("0/3", "1/239", "4/3", "1", "1/2/3"):
            with self.assertRaises(argparse.ArgumentTypeError):
                arena.shard(value)


if __name__ == "__main__":
    unittest.main()
