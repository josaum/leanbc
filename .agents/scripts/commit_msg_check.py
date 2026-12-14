#!/usr/bin/env python3
"""Conventional Commits 1.0.0 validator for Antigravity SWE OS.

Usage:
    python3 .agents/scripts/commit_msg_check.py <msg-file>
    python3 .agents/scripts/commit_msg_check.py --stdin
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

ALLOWED_TYPES = (
    "feat",
    "fix",
    "docs",
    "style",
    "refactor",
    "perf",
    "test",
    "build",
    "ci",
    "chore",
    "revert",
)

CUT_LINE_RE = re.compile(r"^# -+ >8 -+\s*$")
AUTO_MERGE_RE = re.compile(r"^Merge \S")
AUTO_REVERT_RE = re.compile(r'^(?:Revert (?:"[^"]*\S[^"]*"|[^"\s].*)|Reapply "[^"]*\S[^"]*")$')

HEADER_RE = re.compile(
    r"^(?P<type>feat|fix|docs|style|refactor|perf|test|build|ci|chore|revert)"
    r"(?:\((?P<scope>[a-z0-9._/-]+)\))?"
    r"(?P<breaking>!)?: "
    r"(?P<desc>.{1,72})$"
)
HEADER_ANY_DESC_RE = re.compile(
    r"^(?P<type>feat|fix|docs|style|refactor|perf|test|build|ci|chore|revert)"
    r"(?:\((?P<scope>[a-z0-9._/-]+)\))?"
    r"(?P<breaking>!)?:(?P<rest>.*)$"
)

BREAKING_PREFIX_RE = re.compile(r"^(?:BREAKING CHANGE|BREAKING-CHANGE):")
BREAKING_VALID_RE = re.compile(r"^(?:BREAKING CHANGE|BREAKING-CHANGE): \S")
COAUTHOR_PREFIX_RE = re.compile(r"^Co-[Aa]uthored-[Bb]y:")
COAUTHOR_VALID_RE = re.compile(r"^Co-[Aa]uthored-[Bb]y: \S")


def clean_message(raw: str) -> list[str]:
    """Truncate git verbose diff section, strip '#' comments, and trim outer blanks."""
    cleaned: list[str] = []
    for line in raw.removeprefix("\ufeff").replace("\r\n", "\n").split("\n"):
        if CUT_LINE_RE.match(line):
            break
        if line.startswith("#"):
            continue
        cleaned.append(line)

    start = 0
    while start < len(cleaned) and not cleaned[start].strip():
        start += 1
    end = len(cleaned)
    while end > start and not cleaned[end - 1].strip():
        end -= 1
    return cleaned[start:end]


def validate_commit_message(raw: str) -> list[str]:
    """Validate a raw commit message and return a list of error diagnostics."""
    lines = clean_message(raw)
    if not lines:
        return ["Commit message is empty (after stripping comments)."]

    header = lines[0]
    errors: list[str] = []
    if any(ord(ch) < 32 or ch in "\x7f\x85\u2028\u2029" for ch in header):
        errors.append("Commit header must not contain control or Unicode line-separator characters.")

    if AUTO_MERGE_RE.match(header) or AUTO_REVERT_RE.match(header):
        return errors

    if header != header.lstrip():
        errors.append("Commit header must not start with leading whitespace.")

    match = HEADER_RE.match(header)
    if match is None:
        any_match = HEADER_ANY_DESC_RE.match(header)
        if any_match is not None:
            rest = any_match.group("rest")
            if not rest.strip():
                errors.append("Commit header is missing a description after ':'.")
            elif not rest.startswith(" "):
                errors.append("Commit header must have a single space after ':'.")
            else:
                desc_part = rest[1:]
                if len(desc_part) > 72:
                    errors.append(f"Commit description is {len(desc_part)} characters (max 72).")
                else:
                    errors.append(
                        "Invalid commit header format. Expected '<type>[(scope)][!]: <description (1-72 chars)>'."
                    )
        else:
            errors.append(
                "Invalid commit header. Expected '<type>[(scope)][!]: <description (1-72 chars)>' "
                f"with type in ({', '.join(ALLOWED_TYPES)}) and scope matching [a-z0-9._/-]+. "
                "Example: feat(rust): add zero-copy Arrow batch reader"
            )
    else:
        desc = match.group("desc")
        if not desc.strip():
            errors.append("Commit description must not be empty or whitespace-only.")
        if desc != desc.lstrip():
            errors.append("Commit header must have exactly one space after ':'.")
        if desc != desc.rstrip():
            errors.append("Commit header must not have trailing whitespace.")

    if len(lines) >= 2:
        if lines[1].strip() != "":
            errors.append("Separate the commit header from the body/footer with a blank line.")
        for line_idx, line in enumerate(lines[2:], start=3):
            if BREAKING_PREFIX_RE.match(line) and not BREAKING_VALID_RE.match(line):
                errors.append(
                    f"Line {line_idx}: BREAKING CHANGE trailer must have a single space "
                    "and non-empty description after ':'."
                )
            if COAUTHOR_PREFIX_RE.match(line) and not COAUTHOR_VALID_RE.match(line):
                errors.append(f"Line {line_idx}: Co-Authored-By trailer must have a single space and author after ':'.")

    return errors


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Validate a Git commit message against Conventional Commits 1.0.0.",
    )
    parser.add_argument(
        "msg_file",
        nargs="?",
        type=Path,
        help="Path to the commit message file (e.g., .git/COMMIT_EDITMSG).",
    )
    parser.add_argument(
        "--stdin",
        action="store_true",
        help="Read the commit message from standard input.",
    )
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)

    if args.stdin and args.msg_file is not None:
        parser.error("Cannot specify both <msg-file> and --stdin.")
    if not args.stdin and args.msg_file is None:
        parser.error("Provide <msg-file> or --stdin.")

    if args.stdin:
        try:
            if hasattr(sys.stdin, "buffer"):
                raw = sys.stdin.buffer.read().decode("utf-8")
            else:
                raw = sys.stdin.read()
        except (OSError, UnicodeDecodeError) as exc:
            sys.stderr.write(f"commit_msg_check: failed to decode stdin as UTF-8: {exc}\n")
            return 1
    else:
        try:
            raw = args.msg_file.read_bytes().decode("utf-8")
        except (OSError, UnicodeDecodeError) as exc:
            sys.stderr.write(f"commit_msg_check: failed to read '{args.msg_file}': {exc}\n")
            return 1

    errors = validate_commit_message(raw)
    if not errors:
        return 0

    lines = clean_message(raw)
    header_preview = lines[0] if lines else "<empty>"
    sys.stderr.write(f"commit_msg_check: invalid commit message header: {header_preview!r}\n")
    for err in errors:
        sys.stderr.write(f"  - {err}\n")
    sys.stderr.write("  Example: feat(rust): add zero-copy Arrow batch reader\n")
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
