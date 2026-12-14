#!/usr/bin/env python3
"""Antigravity PreToolUse guardrail hook for Antigravity SWE OS.

Reads a PreToolUse JSON event from stdin and emits strict camelCase Antigravity
protojson on stdout (`{}` to allow, `{"decision": "deny", "reason": "..."}` to
block) while always exiting 0 so workspace hooks fail predictably.
"""

from __future__ import annotations

import json
import os
import posixpath
import re
import sys
from typing import Any

COMMAND_TOOLS = frozenset({"run_command", "bash", "shell", "execute_command"})
WRITE_TOOLS = frozenset(
    {
        "write_file",
        "edit_file",
        "write_to_file",
        "replace_file_content",
        "multi_replace_file_content",
        "edit",
        "write",
    }
)

SHELL_KEYWORDS = frozenset(
    {
        "if",
        "then",
        "elif",
        "else",
        "fi",
        "do",
        "done",
        "while",
        "until",
        "for",
        "!",
        "{",
        "}",
    }
)
CMD_POS_KEYWORDS = frozenset({"if", "then", "elif", "else", "do", "while", "until", "time", "!", "{"})
SHELL_BINARIES = frozenset({"sh", "bash", "zsh", "dash", "ksh"})

ENV_ASSIGN_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*=.*")
PLAIN_WORD_RE = re.compile(r"""[^ \t\r\n;&|()<>'"\\$`]+""")
DQ_RUN_RE = re.compile(r'[^"\\$`]+')
SUB_SKIP_RE = re.compile(r"""[^'"\\$`#<>()]+""")
SUB_SKIP_HEREDOC_RE = re.compile(r"""[^'"\\$`#<>()\n]+""")
SUB_SKIP_ARITH_RE = re.compile(r"""[^'"\\$`#<>()|;]+""")
SUB_SKIP_ARITH_HEREDOC_RE = re.compile(r"""[^'"\\$`#<>()|;\n]+""")
SUB_DQ_SKIP_RE = re.compile(r'[^"\\$`]+')
HEREDOC_SKIP_RE = re.compile(r"[^\\$`]+")
PARAM_SKIP_RE = re.compile(r"""[^'"\\$`\}]+""")
PARAM_DQ_SKIP_RE = re.compile(r'[^"\\$`\}]+')
FAST_SIMPLE_PARAM_RE = re.compile(r"""[^'"\\$`\}]+""")
SIMPLE_PARAM_RUN_RE = re.compile(r"""(?:\$\{[^'"\\$`\}]*(?:\$\([A-Za-z0-9_./:-]+\)[^'"\\$`\}]*)*\})+""")
OPEN_PARAM_RUN_RE = re.compile(r"""(?:\$\{[^'"\\$`\}]*)+""")
OPEN_PARAM_DQ_RUN_RE = re.compile(r'(?:\$\{[^"\\$`\}]*)+')
CLOSE_BRACE_RUN_RE = re.compile(r"\}+")
SIMPLE_ANSI_SQ_RUN_RE = re.compile(r"(?:\$'[^'\\]*')+")
SIMPLE_LOCALE_DQ_RUN_RE = re.compile(r'(?:\$"[^"\\$`]*")+')
SIMPLE_DQ_RUN_RE = re.compile(r"""(?:"[^"\\$`]*(?:\$\{[^'"\\$`\}]+\}[^"\\$`]*)*")+""")
ANSI_SQ_SKIP_RE = re.compile(r"[^'\\]+")
SUB_WORD_RE = re.compile(r"""[^ \t\r\n'"\\`$()#;&|<>]+""")
SUB_WS_RE = re.compile(r"[ \t\r]+")
OPEN_DOLLAR_RUN_RE = re.compile(r"(?:\$\()+")
FAST_SIMPLE_SUB_RE = re.compile(r"""[^'"\\`$()#<]+""")
SIMPLE_DOLLAR_SUB_RUN_RE = re.compile(r"""(?:\$\([^'"\\`$()#<]*(?:\$\{[^'"\\$`\}]+\}[^'"\\`$()#<]*)*\))+""")
TRIVIAL_DOLLAR_SUB_RUN_RE = re.compile(r"(?:\$\([A-Za-z0-9_./:-]+\))+")
TRIVIAL_BT_RUN_RE = re.compile(r"(?:`[A-Za-z0-9_./:-]+`)+")
SIMPLE_BT_RUN_RE = re.compile(r"(?:`[^\\`]+`)+")
BT_SKIP_RE = re.compile(r"[^\\`]+")
TRIVIAL_SNIPPET_RE = re.compile(r"^[A-Za-z0-9_./:-]+$")
FD_REDIR_RE = re.compile(r"(?:[0-9]+|\{[A-Za-z_][A-Za-z0-9_]*\})(?:>>|>&|>\||>|<<<|<<-|<<|<&|<>|<)")
REDIR_OP_RE = re.compile(r"(?:&>>|&>|>>|>&|>\||>|<<<|<<-|<<|<&|<>|<)")
FALLBACK_SPLIT_RE = re.compile(r"(?:&&|\|\||[;|\n])")
FALLBACK_REDIR_TOKEN_RE = re.compile(
    r"^(?:[0-9]+|\{[A-Za-z_][A-Za-z0-9_]*\})?(?:>>|>&|>\||>|<<<|<<-|<<|<&|<>|<)|^(?:&>>|&>)"
)
FALLBACK_REDIR_OP_ONLY_RE = re.compile(
    r"^(?:(?:[0-9]+|\{[A-Za-z_][A-Za-z0-9_]*\})?(?:>>|>&|>\||>|<<<|<<-|<<|<&|<>|<)|&>>|&>)$"
)

ANSI_C_SIMPLE_ESCAPES: dict[str, str] = {
    "a": "\a",
    "b": "\b",
    "e": "\x1b",
    "E": "\x1b",
    "f": "\f",
    "n": "\n",
    "r": "\r",
    "t": "\t",
    "v": "\v",
    "\\": "\\",
    "'": "'",
    '"': '"',
    "?": "?",
}
HEX_DIGITS = frozenset("0123456789abcdefABCDEF")
OCTAL_DIGITS = frozenset("01234567")

GIT_VALUE_OPTS = frozenset(
    {
        "-C",
        "-c",
        "--git-dir",
        "--work-tree",
        "--namespace",
        "--config-env",
        "--attr-source",
    }
)
GIT_PUSH_VALUE_OPTS = frozenset({"-o", "--push-option", "--repo", "--receive-pack", "--exec"})
GIT_CLEAN_VALUE_OPTS = frozenset({"-e", "--exclude"})
NESTED_SHELL_VALUE_OPTS = frozenset({"-o", "+o", "-O", "+O", "--rcfile", "--init-file"})

SUDO_VALUE_OPTS = frozenset(
    {
        "-u",
        "-g",
        "-C",
        "-D",
        "-h",
        "-p",
        "-r",
        "-R",
        "-t",
        "-T",
        "-U",
        "--user",
        "--group",
        "--close-from",
        "--host",
        "--prompt",
        "--role",
        "--type",
        "--command-timeout",
        "--other-user",
        "--chdir",
        "--chroot",
    }
)
ENV_VALUE_OPTS = frozenset({"-u", "-C", "--unset", "--chdir"})
TIMEOUT_VALUE_OPTS = frozenset({"-k", "-s", "--kill-after", "--signal"})

PROTECTED_BRANCHES = frozenset({"main", "master"})
SECRET_EXACT_NAMES = frozenset({"id_rsa", "id_ed25519", "credentials.json"})
MAX_RECURSION_DEPTH = 8


def _allow() -> None:
    sys.stdout.write("{}\n")


def _deny(reason: str) -> None:
    sys.stdout.write(json.dumps({"decision": "deny", "reason": reason}) + "\n")


def _first_non_empty_str(mapping: dict[str, Any], keys: tuple[str, ...]) -> str | None:
    for key in keys:
        val = mapping.get(key)
        if isinstance(val, str) and val.strip():
            return val
    return None


def _coerce_args_dict(raw_args: Any) -> dict[str, Any] | None:
    if isinstance(raw_args, dict):
        return raw_args
    if isinstance(raw_args, str) and raw_args.strip():
        try:
            decoded = json.loads(raw_args)
        except json.JSONDecodeError:
            return None
        if isinstance(decoded, dict):
            return decoded
    return None


def extract_tool_call(
    payload: dict[str, Any],
) -> tuple[str, dict[str, Any], str | None]:
    """Normalize native Antigravity and adapter PreToolUse payloads."""
    tool_call = payload.get("toolCall") if isinstance(payload.get("toolCall"), dict) else None

    tool_name = ""
    if tool_call is not None:
        raw_name = tool_call.get("name")
        if isinstance(raw_name, str):
            tool_name = raw_name.strip().lower()
    if not tool_name:
        for key in ("toolName", "tool_name", "name"):
            raw_name = payload.get(key)
            if isinstance(raw_name, str) and raw_name.strip():
                tool_name = raw_name.strip().lower()
                break

    tool_args: dict[str, Any] | None = None
    if tool_call is not None:
        for key in ("args", "arguments", "input"):
            if key in tool_call:
                tool_args = _coerce_args_dict(tool_call.get(key))
                if tool_args is not None:
                    break
    if tool_args is None:
        for key in ("toolInput", "tool_input", "args", "arguments", "input"):
            if key in payload:
                tool_args = _coerce_args_dict(payload.get(key))
                if tool_args is not None:
                    break
    if tool_args is None:
        tool_args = payload

    cwd = _first_non_empty_str(tool_args, ("Cwd", "cwd"))
    if cwd is None:
        cwd = _first_non_empty_str(payload, ("cwd", "Cwd"))
    if cwd is None:
        ws_paths = payload.get("workspacePaths")
        if isinstance(ws_paths, list) and ws_paths and isinstance(ws_paths[0], str) and ws_paths[0].strip():
            cwd = ws_paths[0]

    return tool_name, tool_args, cwd


def _extract_command(tool_args: dict[str, Any], payload: dict[str, Any]) -> str | None:
    keys = ("CommandLine", "commandLine", "command_line", "command", "cmd")
    return _first_non_empty_str(tool_args, keys) or _first_non_empty_str(payload, keys)


def _extract_target_path(tool_args: dict[str, Any], payload: dict[str, Any]) -> str | None:
    keys = (
        "Path",
        "path",
        "TargetFile",
        "targetFile",
        "target_file",
        "file_path",
        "filePath",
        "AbsolutePath",
        "absolutePath",
        "absolute_path",
    )
    return _first_non_empty_str(tool_args, keys) or _first_non_empty_str(payload, keys)


class _UnclosedQuoteError(Exception):
    """Raised when a shell command has an unterminated single or double quote."""


def _scan_ansi_c_single_quote(command: str, start: int) -> tuple[int, str, bool]:
    """Scan and decode a Bash ANSI-C $'...' string starting right after \"$'\".

    Returns (end_index_after_closing_quote, decoded_text, closed).
    """
    n = len(command)
    j = start
    out: list[str] = []
    while j < n:
        skip_m = ANSI_SQ_SKIP_RE.match(command, j)
        if skip_m is not None:
            out.append(skip_m.group(0))
            j = skip_m.end()
            if j >= n:
                break
        c = command[j]
        if c == "'":
            return j + 1, "".join(out), True
        if c == "\\":
            if j + 1 >= n:
                out.append("\\")
                return n, "".join(out), False
            nxt = command[j + 1]
            simple = ANSI_C_SIMPLE_ESCAPES.get(nxt)
            if simple is not None:
                out.append(simple)
                j += 2
                continue
            if nxt == "x":
                k = j + 2
                limit = min(n, k + 2)
                while k < limit and command[k] in HEX_DIGITS:
                    k += 1
                if k > j + 2:
                    out.append(chr(int(command[j + 2 : k], 16)))
                    j = k
                else:
                    out.append("\\x")
                    j += 2
                continue
            if nxt in {"u", "U"}:
                max_digits = 4 if nxt == "u" else 8
                k = j + 2
                limit = min(n, k + max_digits)
                while k < limit and command[k] in HEX_DIGITS:
                    k += 1
                if k > j + 2:
                    codepoint = int(command[j + 2 : k], 16)
                    out.append(chr(codepoint) if 0 <= codepoint <= 0x10FFFF else "\ufffd")
                    j = k
                else:
                    out.append("\\" + nxt)
                    j += 2
                continue
            if nxt in OCTAL_DIGITS:
                k = j + 1
                limit = min(n, k + 3)
                while k < limit and command[k] in OCTAL_DIGITS:
                    k += 1
                out.append(chr(int(command[j + 1 : k], 8) & 0xFF))
                j = k
                continue
            if nxt == "c":
                if j + 2 < n:
                    ctrl_ch = command[j + 2]
                    if ctrl_ch == "\\" and j + 3 < n and command[j + 3] == "\\":
                        out.append(chr(0x1C))
                        j += 4
                    else:
                        code = ord(ctrl_ch)
                        if 0x61 <= code <= 0x7A:
                            code -= 0x20
                        out.append(chr(code ^ 0x40) if code < 128 else ctrl_ch)
                        j += 3
                else:
                    out.append("\\c")
                    j += 2
                continue
            out.append("\\")
            out.append(nxt)
            j += 2
            continue
        out.append(c)
        j += 1
    return n, "".join(out), False


def _is_quoted_heredoc_ahead(command: str, idx: int) -> bool:
    """Return True if a quoted heredoc delimiter starts right after '<<' or '<<-'.

    Quoted delimiters (', ", \\, $', $") are never valid Bash arithmetic shift
    operands, so seeing one after '<<' or '<<-' unambiguously signals a heredoc.
    """
    n = len(command)
    j = idx
    while j < n:
        if command[j] in " \t":
            j += 1
            continue
        if command[j] == "\\" and j + 1 < n and command[j + 1] == "\n":
            j += 2
            continue
        break
    while j < n:
        ch = command[j]
        if ch in " \t\r\n;&|()<>[]#{}":
            return False
        if ch in {"'", '"'}:
            return True
        if ch == "$":
            if j + 1 < n and command[j + 1] in {"'", '"'}:
                return True
            j += 1
            continue
        if ch == "\\":
            if j + 1 < n and command[j + 1] == "\n":
                j += 2
                continue
            return True
        j += 1
    return False


def _preceded_by_for_keyword(command: str, idx: int) -> bool:
    """Return True if '((' at idx is directly preceded by a standalone 'for' keyword."""
    j = idx
    while j > 0:
        if command[j - 1] in " \t":
            j -= 1
            continue
        if j >= 2 and command[j - 1] == "\n" and command[j - 2] == "\\":
            j -= 2
            continue
        break
    if j < 3 or command[j - 3 : j] != "for":
        return False
    k = j - 3
    if k == 0:
        return True
    if command[k - 1] not in " \t\r\n;&|({":
        return False
    while k > 0:
        if command[k - 1] in " \t\r":
            k -= 1
            continue
        if k >= 2 and command[k - 1] == "\n" and command[k - 2] == "\\":
            k -= 2
            continue
        break
    if k == 0 or command[k - 1] in "\n;&|({":
        return True
    word_end = k
    while k > 0 and command[k - 1] not in " \t\r\n;&|()<>'\"\\`$#":
        k -= 1
    return command[k:word_end] in CMD_POS_KEYWORDS


def _parse_heredoc_delim(command: str, start: int) -> tuple[int, str, bool] | None:
    """Parse a heredoc delimiter word starting right after '<<' or '<<-'.

    Returns (end_index, decoded_delim, expand_body) or None if no valid delimiter starts here.
    """
    n = len(command)
    j = start
    while j < n:
        if command[j] in " \t":
            j += 1
            continue
        if command[j] == "\\" and j + 1 < n and command[j + 1] == "\n":
            j += 2
            continue
        break
    if j >= n or command[j] in "\r\n;&|()<>#":
        return None

    parts: list[str] = []
    was_quoted = False
    while j < n:
        ch = command[j]
        if ch in " \t\r\n;&|()<>":
            break
        if ch == "'":
            was_quoted = True
            end_sq = command.find("'", j + 1)
            if end_sq < 0:
                return None
            parts.append(command[j + 1 : end_sq])
            j = end_sq + 1
            continue
        if ch == '"' or (ch == "$" and j + 1 < n and command[j + 1] == '"'):
            was_quoted = True
            j += 2 if ch == "$" else 1
            closed_dq = False
            while j < n:
                c = command[j]
                if c == '"':
                    j += 1
                    closed_dq = True
                    break
                if c == "\\" and j + 1 < n:
                    nxt = command[j + 1]
                    if nxt == "\n":
                        j += 2
                    elif nxt in {'"', "\\", "$", "`"}:
                        parts.append(nxt)
                        j += 2
                    else:
                        parts.append("\\")
                        parts.append(nxt)
                        j += 2
                    continue
                parts.append(c)
                j += 1
            if not closed_dq:
                return None
            continue
        if ch == "$" and j + 1 < n and command[j + 1] == "'":
            was_quoted = True
            end_sq, decoded, closed = _scan_ansi_c_single_quote(command, j + 2)
            if not closed:
                return None
            parts.append(decoded)
            j = end_sq
            continue
        if ch == "\\":
            if j + 1 < n and command[j + 1] == "\n":
                j += 2
                continue
            was_quoted = True
            if j + 1 < n:
                parts.append(command[j + 1])
                j += 2
            else:
                parts.append("\\")
                j += 1
            continue
        parts.append(ch)
        j += 1

    return j, "".join(parts), not was_quoted


def _consume_heredoc_bodies(
    command: str,
    start: int,
    pending_heredocs: list[tuple[str, bool, bool]],
) -> tuple[int, list[str]]:
    """Consume queued heredoc bodies starting right after '\\n'.

    Returns (new_index, list_of_unquoted_body_texts).
    """
    n = len(command)
    pos = start
    unquoted_bodies: list[str] = []
    for delim, strip_tabs, expand_body in pending_heredocs:
        if pos >= n:
            break
        tab_prefix = r"\t*" if strip_tabs else ""
        delim_re = re.compile(rf"(?m)^{tab_prefix}{re.escape(delim)}\r?$")
        match = delim_re.search(command, pos)
        if match is not None:
            if expand_body and match.start() > pos:
                unquoted_bodies.append(command[pos : match.start()])
            end_pos = match.end()
            pos = end_pos + 1 if end_pos < n and command[end_pos] == "\n" else end_pos
        else:
            if expand_body and n > pos:
                unquoted_bodies.append(command[pos:n])
            pos = n
    pending_heredocs.clear()
    return pos, unquoted_bodies


def _unescape_backtick_body(body: str, in_double: bool) -> str:
    """Unescape one POSIX backtick layer (\\$, \\`, \\\\, and \\\" inside double quotes)."""
    if "\\" not in body:
        return body
    escapable = {"$", "`", "\\", '"'} if in_double else {"$", "`", "\\"}
    out: list[str] = []
    i = 0
    n = len(body)
    while i < n:
        ch = body[i]
        if ch == "\\" and i + 1 < n and body[i + 1] in escapable:
            out.append(body[i + 1])
            i += 2
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _scan_backtick(command: str, start: int) -> tuple[int, bool]:
    """Scan a `...` substitution starting right after the opening backtick."""
    n = len(command)
    j = start
    while j < n:
        bt_m = BT_SKIP_RE.match(command, j)
        if bt_m is not None:
            j = bt_m.end()
            if j >= n:
                break
        c = command[j]
        if c == "\\":
            j += 2
            continue
        if c == "`":
            return j + 1, True
        j += 1
    return n, False


def _scan_balanced_expansion(
    command: str,
    start: int,
    initial_mode: str,
    initial_param_in_double: bool = False,
) -> tuple[int, bool]:
    """Scan a balanced $(...) or ${...} expansion iteratively in O(N) time.

    Supports nested single/ANSI-C/double/locale quotes, backslash escapes,
    nested $(...), ${...}, and `...`, word-boundary '#...\\n' comments,
    and POSIX 'case ... in ... ) ... ;; ... esac' pattern delimiters without
    Python call-stack recursion.
    """
    n = len(command)
    j = start
    mode = initial_mode  # "SUB" | "DQ" | "PARAM"
    param_in_double = initial_param_in_double
    param_depth = 1
    paren_depth = 1
    paren_is_word: list[bool] = []
    arith_depths: list[tuple[int, bool]] = []
    pending_heredocs: list[tuple[str, bool, bool]] = []
    at_word_start = True
    at_cmd_pos = True
    prev_was_for = False
    case_states: list[list[Any]] = []
    stack: list[tuple[Any, ...]] = []

    if mode == "SUB" and j < n and command[j] == "(":
        arith_depths.append((paren_depth, False))
        paren_depth += 1
        paren_is_word.append(False)
        j += 1

    def finish_word_boundary() -> None:
        if case_states and case_states[-1][0] == paren_depth and case_states[-1][1] == "WORD" and case_states[-1][2]:
            case_states[-1][1] = "IN"
            case_states[-1][2] = False

    def pop_frame() -> None:
        nonlocal mode, param_in_double, param_depth, paren_depth, paren_is_word, arith_depths, pending_heredocs
        nonlocal case_states, at_cmd_pos, at_word_start, prev_was_for
        frame = stack.pop()
        frame_kind = frame[0]
        if frame_kind == "DQ":
            mode = "DQ"
        elif frame_kind == "PARAM":
            mode = "PARAM"
            param_in_double = bool(frame[1])
            param_depth = int(frame[2])
        else:
            mode = "SUB"
            paren_depth = frame[1]
            paren_is_word = frame[2]
            arith_depths = frame[3]
            pending_heredocs = frame[4]
            case_states = frame[5]
            at_cmd_pos = frame[6]
            at_word_start = False
            prev_was_for = False

    while j < n:
        if mode == "DQ":
            dq_m = SUB_DQ_SKIP_RE.match(command, j)
            if dq_m is not None:
                j = dq_m.end()
                if j >= n:
                    break
            c = command[j]
            if c == "\\":
                j += 2
                continue
            if c == '"':
                pop_frame()
                j += 1
                continue
            if c == "$" and j + 1 < n:
                nxt = command[j + 1]
                if nxt == "(":
                    stack.append(("DQ",))
                    mode = "SUB"
                    paren_depth = 1
                    paren_is_word = []
                    arith_depths = []
                    pending_heredocs = []
                    case_states = []
                    at_word_start = True
                    at_cmd_pos = True
                    prev_was_for = False
                    j += 2
                    if j < n and command[j] == "(":
                        arith_depths.append((paren_depth, False))
                        paren_depth += 1
                        paren_is_word.append(False)
                        j += 1
                    continue
                if nxt == "{":
                    stack.append(("DQ",))
                    mode = "PARAM"
                    param_in_double = True
                    param_depth = 1
                    j += 2
                    continue
            if c == "`":
                bt_end, _ = _scan_backtick(command, j + 1)
                j = bt_end
                continue
            j += 1
            continue

        if mode == "PARAM":
            pm = (PARAM_DQ_SKIP_RE if param_in_double else PARAM_SKIP_RE).match(command, j)
            if pm is not None:
                j = pm.end()
                if j >= n:
                    break
            c = command[j]
            if c == "}":
                close_m = CLOSE_BRACE_RUN_RE.match(command, j)
                assert close_m is not None
                count = close_m.end() - j
                if count < param_depth:
                    param_depth -= count
                    j = close_m.end()
                    continue
                j += param_depth
                if not stack:
                    return j, True
                pop_frame()
                continue
            if c == "$":
                if j + 1 < n:
                    nxt = command[j + 1]
                    if nxt == "{":
                        open_p = (OPEN_PARAM_DQ_RUN_RE if param_in_double else OPEN_PARAM_RUN_RE).match(command, j)
                        assert open_p is not None
                        param_depth += open_p.group(0).count("${")
                        j = open_p.end()
                        continue
                    if nxt == "(":
                        simple_m = SIMPLE_DOLLAR_SUB_RUN_RE.match(command, j)
                        if simple_m is not None and "case" not in simple_m.group(0):
                            j = simple_m.end()
                            continue
                        stack.append(("PARAM", param_in_double, param_depth))
                        mode = "SUB"
                        paren_depth = 1
                        paren_is_word = []
                        arith_depths = []
                        pending_heredocs = []
                        case_states = []
                        at_word_start = True
                        at_cmd_pos = True
                        prev_was_for = False
                        j += 2
                        if j < n and command[j] == "(":
                            arith_depths.append((paren_depth, False))
                            paren_depth += 1
                            paren_is_word.append(False)
                            j += 1
                        continue
                    if nxt == "'" and not param_in_double:
                        ansi_m = SIMPLE_ANSI_SQ_RUN_RE.match(command, j)
                        if ansi_m is not None:
                            j = ansi_m.end()
                            continue
                        end_sq, _, closed = _scan_ansi_c_single_quote(command, j + 2)
                        if not closed:
                            return n, False
                        j = end_sq
                        continue
                    if nxt == '"' and not param_in_double:
                        loc_m = SIMPLE_LOCALE_DQ_RUN_RE.match(command, j)
                        if loc_m is not None:
                            j = loc_m.end()
                            continue
                        stack.append(("PARAM", False, param_depth))
                        mode = "DQ"
                        j += 2
                        continue
                j += 1
                continue
            if c == "\\":
                j += 2
                continue
            if c == '"':
                stack.append(("PARAM", param_in_double, param_depth))
                mode = "DQ"
                j += 1
                continue
            if c == "'" and not param_in_double:
                end_sq = command.find("'", j + 1)
                if end_sq < 0:
                    return n, False
                j = end_sq + 1
                continue
            if c == "`":
                bt_end, _ = _scan_backtick(command, j + 1)
                j = bt_end
                continue
            j += 1
            continue

        c = command[j]
        if c in " \t\r":
            finish_word_boundary()
            at_word_start = True
            ws_m = SUB_WS_RE.match(command, j)
            j = ws_m.end() if ws_m is not None else j + 1
            continue

        if c == "\n":
            finish_word_boundary()
            at_word_start = True
            prev_was_for = False
            if not (case_states and case_states[-1][0] == paren_depth and case_states[-1][1] == "PATTERN"):
                at_cmd_pos = True
            j += 1
            if pending_heredocs:
                j, _ = _consume_heredoc_bodies(command, j, pending_heredocs)
            continue

        if c == "#":
            if at_word_start:
                nl = command.find("\n", j)
                if nl < 0:
                    return n, False
                finish_word_boundary()
                at_word_start = True
                prev_was_for = False
                if not (case_states and case_states[-1][0] == paren_depth and case_states[-1][1] == "PATTERN"):
                    at_cmd_pos = True
                j = nl + 1
                if pending_heredocs:
                    j, _ = _consume_heredoc_bodies(command, j, pending_heredocs)
            else:
                prev_was_for = False
                j += 1
            continue

        if c == "'":
            if case_states and case_states[-1][0] == paren_depth and case_states[-1][1] == "WORD":
                case_states[-1][2] = True
            at_word_start = False
            at_cmd_pos = False
            prev_was_for = False
            end_sq = command.find("'", j + 1)
            if end_sq < 0:
                return n, False
            j = end_sq + 1
            continue

        if c == '"':
            if case_states and case_states[-1][0] == paren_depth and case_states[-1][1] == "WORD":
                case_states[-1][2] = True
            at_word_start = False
            at_cmd_pos = False
            prev_was_for = False
            stack.append(
                (
                    "SUB",
                    paren_depth,
                    paren_is_word,
                    arith_depths,
                    pending_heredocs,
                    case_states,
                    at_cmd_pos,
                )
            )
            mode = "DQ"
            j += 1
            continue

        if c == "\\":
            if j + 1 < n and command[j + 1] == "\n":
                j += 2
                continue
            if case_states and case_states[-1][0] == paren_depth and case_states[-1][1] == "WORD":
                case_states[-1][2] = True
            at_word_start = False
            at_cmd_pos = False
            prev_was_for = False
            j += 2
            continue

        if c == "`":
            if case_states and case_states[-1][0] == paren_depth and case_states[-1][1] == "WORD":
                case_states[-1][2] = True
            at_word_start = False
            at_cmd_pos = False
            prev_was_for = False
            bt_end, _ = _scan_backtick(command, j + 1)
            j = bt_end
            continue

        if c == "$":
            prev_was_for = False
            if j + 1 < n:
                nxt = command[j + 1]
                if nxt == "(":
                    if case_states and case_states[-1][0] == paren_depth and case_states[-1][1] == "WORD":
                        case_states[-1][2] = True
                    open_m = OPEN_DOLLAR_RUN_RE.match(command, j)
                    assert open_m is not None
                    count = (open_m.end() - j) // 2
                    paren_depth += count
                    paren_is_word.extend([True] * count)
                    at_word_start = True
                    at_cmd_pos = True
                    j = open_m.end()
                    if j < n and command[j] == "(":
                        arith_depths.append((paren_depth, False))
                        paren_depth += 1
                        paren_is_word.append(False)
                        j += 1
                    continue
                if nxt == "{":
                    if case_states and case_states[-1][0] == paren_depth and case_states[-1][1] == "WORD":
                        case_states[-1][2] = True
                    at_word_start = False
                    at_cmd_pos = False
                    param_run_m = SIMPLE_PARAM_RUN_RE.match(command, j)
                    if param_run_m is not None:
                        j = param_run_m.end()
                        continue
                    stack.append(
                        (
                            "SUB",
                            paren_depth,
                            paren_is_word,
                            arith_depths,
                            pending_heredocs,
                            case_states,
                            at_cmd_pos,
                        )
                    )
                    mode = "PARAM"
                    param_in_double = False
                    param_depth = 1
                    j += 2
                    continue
                if nxt == "'":
                    if case_states and case_states[-1][0] == paren_depth and case_states[-1][1] == "WORD":
                        case_states[-1][2] = True
                    at_word_start = False
                    at_cmd_pos = False
                    ansi_m = SIMPLE_ANSI_SQ_RUN_RE.match(command, j)
                    if ansi_m is not None:
                        j = ansi_m.end()
                        continue
                    end_sq, _, closed = _scan_ansi_c_single_quote(command, j + 2)
                    if not closed:
                        return n, False
                    j = end_sq
                    continue
                if nxt == '"':
                    if case_states and case_states[-1][0] == paren_depth and case_states[-1][1] == "WORD":
                        case_states[-1][2] = True
                    at_word_start = False
                    at_cmd_pos = False
                    loc_m = SIMPLE_LOCALE_DQ_RUN_RE.match(command, j)
                    if loc_m is not None:
                        j = loc_m.end()
                        continue
                    stack.append(
                        (
                            "SUB",
                            paren_depth,
                            paren_is_word,
                            arith_depths,
                            pending_heredocs,
                            case_states,
                            at_cmd_pos,
                        )
                    )
                    mode = "DQ"
                    j += 2
                    continue
            if case_states and case_states[-1][0] == paren_depth and case_states[-1][1] == "WORD":
                case_states[-1][2] = True
            at_word_start = False
            at_cmd_pos = False
            j += 1
            continue

        if c == "(":
            finish_word_boundary()
            is_for_arith = prev_was_for
            prev_was_for = False
            if case_states and case_states[-1][0] == paren_depth and case_states[-1][1] == "PATTERN":
                at_word_start = True
                j += 1
                continue
            if not arith_depths and j + 1 < n and command[j + 1] == "(":
                arith_depths.append((paren_depth + 1, is_for_arith))
                paren_depth += 2
                paren_is_word.extend([False, False])
                at_word_start = True
                at_cmd_pos = True
                j += 2
                continue
            is_proc_sub = j > 0 and command[j - 1] in "<>"
            paren_depth += 1
            paren_is_word.append(is_proc_sub)
            at_word_start = True
            at_cmd_pos = True
            j += 1
            continue

        if c == ")":
            finish_word_boundary()
            prev_was_for = False
            if case_states and case_states[-1][0] == paren_depth and case_states[-1][1] == "PATTERN":
                case_states[-1][1] = "BODY"
                at_word_start = True
                at_cmd_pos = True
                j += 1
                continue
            paren_depth -= 1
            j += 1
            if paren_depth == 0:
                if not stack:
                    return j, True
                pop_frame()
                continue
            while arith_depths and (
                paren_depth < arith_depths[-1][0]
                or (paren_depth == arith_depths[-1][0] and (j >= n or command[j] != ")"))
            ):
                arith_depths.pop()
            is_word_paren = paren_is_word.pop() if paren_is_word else False
            at_word_start = not is_word_paren
            at_cmd_pos = False
            continue

        if c in ";&|<>":
            finish_word_boundary()
            prev_was_for = False
            if c == "<" and j + 1 < n and command[j + 1] == "<":
                if j + 2 < n and command[j + 2] == "<":
                    at_word_start = True
                    j += 3
                    continue
                strip_tabs = j + 2 < n and command[j + 2] == "-"
                delim_start = j + 3 if strip_tabs else j + 2
                if not arith_depths or _is_quoted_heredoc_ahead(command, delim_start):
                    parsed = _parse_heredoc_delim(command, delim_start)
                    if parsed is not None:
                        delim_end, delim, expand_body = parsed
                        pending_heredocs.append((delim, strip_tabs, expand_body))
                        at_word_start = False
                        j = delim_end
                        continue
                    at_word_start = True
                    j = delim_start
                    continue
                at_word_start = True
                j += 2
                continue
            at_word_start = True
            if c == ";" and j + 1 < n and command[j + 1] in {";", "&"}:
                step = 3 if (command[j + 1] == ";" and j + 2 < n and command[j + 2] == "&") else 2
                if step == 2 and command[j + 1] == ";":
                    while arith_depths and not (arith_depths[-1][1] and paren_depth == arith_depths[-1][0] + 1):
                        arith_depths.pop()
                else:
                    arith_depths.clear()
                if case_states and case_states[-1][0] == paren_depth and case_states[-1][1] == "BODY":
                    case_states[-1][1] = "PATTERN"
                    at_cmd_pos = False
                else:
                    at_cmd_pos = True
                j += step
                continue
            if c in ";&|":
                if c == ";":
                    while arith_depths and not (arith_depths[-1][1] and paren_depth == arith_depths[-1][0] + 1):
                        arith_depths.pop()
                if not (case_states and case_states[-1][0] == paren_depth and case_states[-1][1] == "PATTERN"):
                    at_cmd_pos = True
                if j + 1 < n and command[j : j + 2] in {"&&", "||", "|&"}:
                    if command[j : j + 2] == "|&":
                        arith_depths.clear()
                    j += 2
                else:
                    j += 1
                continue
            j += 1
            continue

        word_m = SUB_WORD_RE.match(command, j)
        assert word_m is not None
        word = word_m.group(0)
        word_end = word_m.end()
        is_standalone_unquoted = at_word_start and (word_end >= n or command[word_end] in " \t\r\n;&|()<>")

        if is_standalone_unquoted:
            prev_was_for = word == "for" and at_cmd_pos
            if word == "case" and at_cmd_pos:
                case_states.append([paren_depth, "WORD", False])
                at_cmd_pos = False
            elif case_states and case_states[-1][0] == paren_depth:
                st = case_states[-1][1]
                if st == "WORD":
                    case_states[-1][2] = True
                elif st == "IN" and word == "in":
                    case_states[-1][1] = "PATTERN"
                elif st == "PATTERN" and word == "esac":
                    case_states.pop()
                    at_cmd_pos = False
                elif st == "BODY" and word == "esac" and at_cmd_pos:
                    case_states.pop()
                    at_cmd_pos = False
                elif st == "BODY":
                    at_cmd_pos = word in CMD_POS_KEYWORDS if at_cmd_pos else False
            elif at_cmd_pos:
                at_cmd_pos = word in CMD_POS_KEYWORDS
        else:
            prev_was_for = False
            if case_states and case_states[-1][0] == paren_depth and case_states[-1][1] == "WORD":
                case_states[-1][2] = True
            at_cmd_pos = False

        at_word_start = False
        j = word_end

    return n, False


def _scan_dollar_sub(command: str, start: int) -> tuple[int, bool]:
    """Scan a $(...) substitution starting right after '$(' in O(N) iterative time."""
    n = len(command)
    fast_m = FAST_SIMPLE_SUB_RE.match(command, start)
    if fast_m is not None:
        fast_end = fast_m.end()
        if fast_end < n and command[fast_end] == ")" and "case" not in fast_m.group(0):
            return fast_end + 1, True
    return _scan_balanced_expansion(command, start, "SUB")


def _scan_param_expansion(command: str, start: int, in_double: bool = False) -> tuple[int, bool]:
    """Scan a ${...} parameter expansion starting right after '${' in O(N) iterative time."""
    n = len(command)
    fast_m = FAST_SIMPLE_PARAM_RE.match(command, start)
    if fast_m is not None:
        fast_end = fast_m.end()
        if fast_end < n and command[fast_end] == "}":
            return fast_end + 1, True
    return _scan_balanced_expansion(command, start, "PARAM", initial_param_in_double=in_double)


def _extract_heredoc_substitutions(body: str, seen: set[str], snippets: list[str]) -> None:
    """Extract unique non-trivial $(...) and `...` snippets from an unquoted heredoc body."""
    if "$(" not in body and "`" not in body:
        return
    n = len(body)
    i = 0
    mode = "HEREDOC"  # "HEREDOC" | "PARAM" | "DQ"
    stack: list[str] = []

    def add_snippet(snippet: str) -> None:
        if snippet and snippet not in seen and TRIVIAL_SNIPPET_RE.fullmatch(snippet) is None:
            seen.add(snippet)
            snippets.append(snippet)

    while i < n:
        if mode == "DQ":
            skip_m = SUB_DQ_SKIP_RE.match(body, i)
            if skip_m is not None:
                i = skip_m.end()
                if i >= n:
                    break
            ch = body[i]
            if ch == "\\":
                i += 2
                continue
            if ch == '"':
                mode = stack.pop() if stack else "HEREDOC"
                i += 1
                continue
            if ch == "$" and i + 1 < n:
                nxt = body[i + 1]
                if nxt == "{":
                    stack.append("DQ")
                    mode = "PARAM"
                    i += 2
                    continue
                if nxt == "(":
                    triv_m = TRIVIAL_DOLLAR_SUB_RUN_RE.match(body, i)
                    if triv_m is not None:
                        i = triv_m.end()
                        continue
                    start = i + 2
                    end_idx, closed = _scan_dollar_sub(body, start)
                    if closed:
                        add_snippet(body[start : end_idx - 1].strip())
                    i = end_idx
                    continue
            if ch == "`":
                triv_bt = TRIVIAL_BT_RUN_RE.match(body, i)
                if triv_bt is not None:
                    i = triv_bt.end()
                    continue
                start = i + 1
                end_idx, closed = _scan_backtick(body, start)
                if closed:
                    add_snippet(_unescape_backtick_body(body[start : end_idx - 1], in_double=True).strip())
                i = end_idx
                continue
            i += 1
            continue

        if mode == "PARAM":
            skip_m = PARAM_DQ_SKIP_RE.match(body, i)
            if skip_m is not None:
                i = skip_m.end()
                if i >= n:
                    break
            ch = body[i]
            if ch == "\\":
                i += 2
                continue
            if ch == "}":
                mode = stack.pop() if stack else "HEREDOC"
                i += 1
                continue
            if ch == '"':
                stack.append("PARAM")
                mode = "DQ"
                i += 1
                continue
            if ch == "$" and i + 1 < n:
                nxt = body[i + 1]
                if nxt == "{":
                    stack.append("PARAM")
                    mode = "PARAM"
                    i += 2
                    continue
                if nxt == "(":
                    triv_m = TRIVIAL_DOLLAR_SUB_RUN_RE.match(body, i)
                    if triv_m is not None:
                        i = triv_m.end()
                        continue
                    start = i + 2
                    end_idx, closed = _scan_dollar_sub(body, start)
                    if closed:
                        add_snippet(body[start : end_idx - 1].strip())
                    i = end_idx
                    continue
            if ch == "`":
                triv_bt = TRIVIAL_BT_RUN_RE.match(body, i)
                if triv_bt is not None:
                    i = triv_bt.end()
                    continue
                start = i + 1
                end_idx, closed = _scan_backtick(body, start)
                if closed:
                    add_snippet(_unescape_backtick_body(body[start : end_idx - 1], in_double=True).strip())
                i = end_idx
                continue
            i += 1
            continue

        skip_m = HEREDOC_SKIP_RE.match(body, i)
        if skip_m is not None:
            i = skip_m.end()
            if i >= n:
                break
        ch = body[i]
        if ch == "\\":
            if i + 1 < n and body[i + 1] in {"$", "`", "\\", "\n"}:
                i += 2
            else:
                i += 1
            continue
        if ch == "$" and i + 1 < n:
            nxt = body[i + 1]
            if nxt == "{":
                stack.append("HEREDOC")
                mode = "PARAM"
                i += 2
                continue
            if nxt == "(":
                triv_m = TRIVIAL_DOLLAR_SUB_RUN_RE.match(body, i)
                if triv_m is not None:
                    i = triv_m.end()
                    continue
                start = i + 2
                end_idx, closed = _scan_dollar_sub(body, start)
                if closed:
                    add_snippet(body[start : end_idx - 1].strip())
                i = end_idx
                continue
        if ch == "`":
            triv_bt = TRIVIAL_BT_RUN_RE.match(body, i)
            if triv_bt is not None:
                i = triv_bt.end()
                continue
            start = i + 1
            end_idx, closed = _scan_backtick(body, start)
            if closed:
                add_snippet(_unescape_backtick_body(body[start : end_idx - 1], in_double=False).strip())
            i = end_idx
            continue
        i += 1


def _extract_substitutions(command: str) -> list[str]:
    """Extract unique non-trivial closed $(...), `...`, and <(...)/(>...) snippets in O(N) time."""
    if "$(" not in command and "`" not in command and "<(" not in command and ">(" not in command:
        return []

    snippets: list[str] = []
    seen: set[str] = set()
    n = len(command)
    i = 0
    mode = "ROOT"  # "ROOT" | "DQ" | "PARAM"
    param_in_double = False
    at_word_start = True
    arith_paren_depth = 0
    arith_is_for = False
    pending_heredocs: list[tuple[str, bool, bool]] = []
    stack: list[tuple[Any, ...]] = []

    def add_snippet(snippet: str) -> None:
        if snippet and snippet not in seen and TRIVIAL_SNIPPET_RE.fullmatch(snippet) is None:
            seen.add(snippet)
            snippets.append(snippet)

    def pop_mode() -> None:
        nonlocal mode, param_in_double, at_word_start
        if not stack:
            mode = "ROOT"
            param_in_double = False
            at_word_start = False
            return
        frame = stack.pop()
        if frame[0] == "PARAM":
            mode = "PARAM"
            param_in_double = bool(frame[1])
        else:
            mode = frame[0]
            if mode == "ROOT":
                at_word_start = False

    while i < n:
        if mode == "DQ":
            skip_m = SUB_DQ_SKIP_RE.match(command, i)
            if skip_m is not None:
                i = skip_m.end()
                if i >= n:
                    break
            ch = command[i]
            if ch == "\\":
                i += 2
                continue
            if ch == '"':
                pop_mode()
                i += 1
                continue
            if ch == "$" and i + 1 < n:
                nxt = command[i + 1]
                if nxt == "{":
                    stack.append(("DQ",))
                    mode = "PARAM"
                    param_in_double = True
                    i += 2
                    continue
                if nxt == "(":
                    triv_m = TRIVIAL_DOLLAR_SUB_RUN_RE.match(command, i)
                    if triv_m is not None:
                        i = triv_m.end()
                        continue
                    start = i + 2
                    end_idx, closed = _scan_dollar_sub(command, start)
                    if closed:
                        add_snippet(command[start : end_idx - 1].strip())
                    i = end_idx
                    continue
            if ch == "`":
                triv_bt = TRIVIAL_BT_RUN_RE.match(command, i)
                if triv_bt is not None:
                    i = triv_bt.end()
                    continue
                start = i + 1
                end_idx, closed = _scan_backtick(command, start)
                if closed:
                    raw_snippet = command[start : end_idx - 1]
                    add_snippet(_unescape_backtick_body(raw_snippet, in_double=True).strip())
                i = end_idx
                continue
            i += 1
            continue

        if mode == "PARAM":
            skip_m = (PARAM_DQ_SKIP_RE if param_in_double else PARAM_SKIP_RE).match(command, i)
            if skip_m is not None:
                i = skip_m.end()
                if i >= n:
                    break
            ch = command[i]
            if ch == "\\":
                i += 2
                continue
            if ch == "}":
                pop_mode()
                i += 1
                continue
            if ch == '"':
                stack.append(("PARAM", param_in_double))
                mode = "DQ"
                i += 1
                continue
            if ch == "'" and not param_in_double:
                end_sq = command.find("'", i + 1)
                if end_sq < 0:
                    break
                i = end_sq + 1
                continue
            if ch == "$" and i + 1 < n:
                nxt = command[i + 1]
                if nxt == "'" and not param_in_double:
                    end_sq, _, closed = _scan_ansi_c_single_quote(command, i + 2)
                    if not closed:
                        break
                    i = end_sq
                    continue
                if nxt == '"' and not param_in_double:
                    stack.append(("PARAM", False))
                    mode = "DQ"
                    i += 2
                    continue
                if nxt == "{":
                    stack.append(("PARAM", param_in_double))
                    mode = "PARAM"
                    i += 2
                    continue
                if nxt == "(":
                    triv_m = TRIVIAL_DOLLAR_SUB_RUN_RE.match(command, i)
                    if triv_m is not None:
                        i = triv_m.end()
                        continue
                    start = i + 2
                    end_idx, closed = _scan_dollar_sub(command, start)
                    if closed:
                        add_snippet(command[start : end_idx - 1].strip())
                    i = end_idx
                    continue
            if ch == "`":
                triv_bt = TRIVIAL_BT_RUN_RE.match(command, i)
                if triv_bt is not None:
                    i = triv_bt.end()
                    continue
                start = i + 1
                end_idx, closed = _scan_backtick(command, start)
                if closed:
                    raw_snippet = command[start : end_idx - 1]
                    add_snippet(_unescape_backtick_body(raw_snippet, in_double=param_in_double).strip())
                i = end_idx
                continue
            i += 1
            continue

        if arith_paren_depth > 0:
            skip_re = SUB_SKIP_ARITH_HEREDOC_RE if pending_heredocs else SUB_SKIP_ARITH_RE
        else:
            skip_re = SUB_SKIP_HEREDOC_RE if pending_heredocs else SUB_SKIP_RE
        skip_m = skip_re.match(command, i)
        if skip_m is not None:
            i = skip_m.end()
            at_word_start = command[i - 1] in " \t\r\n;&|(<>"
            if i >= n:
                break

        ch = command[i]
        if ch == "\n":
            i += 1
            if pending_heredocs:
                i, unquoted_bodies = _consume_heredoc_bodies(command, i, pending_heredocs)
                for body in unquoted_bodies:
                    _extract_heredoc_substitutions(body, seen, snippets)
            at_word_start = True
            continue
        if ch == ";":
            if i + 1 < n and command[i + 1] == "&":
                arith_paren_depth = 0
                arith_is_for = False
                i += 2
            elif i + 2 < n and command[i + 1] == ";" and command[i + 2] == "&":
                arith_paren_depth = 0
                arith_is_for = False
                i += 3
            else:
                if arith_paren_depth > 0 and not (arith_is_for and arith_paren_depth == 2):
                    arith_paren_depth = 0
                    arith_is_for = False
                i += 1
            at_word_start = True
            continue
        if ch == "|":
            if i + 1 < n and command[i + 1] == "&":
                arith_paren_depth = 0
                arith_is_for = False
                i += 2
            else:
                i += 1
            at_word_start = True
            continue
        if ch == "\\":
            if i + 1 < n and command[i + 1] == "\n":
                i += 2
            else:
                at_word_start = False
                i += 2
            continue
        if ch == "#":
            if at_word_start:
                nl = command.find("\n", i)
                if nl < 0:
                    i = n
                else:
                    i = nl + 1
                    if pending_heredocs:
                        i, unquoted_bodies = _consume_heredoc_bodies(command, i, pending_heredocs)
                        for body in unquoted_bodies:
                            _extract_heredoc_substitutions(body, seen, snippets)
                at_word_start = True
            else:
                at_word_start = False
                i += 1
            continue
        if ch == "(":
            if arith_paren_depth > 0:
                arith_paren_depth += 1
                i += 1
            elif i + 1 < n and command[i + 1] == "(":
                is_for_arith = _preceded_by_for_keyword(command, i)
                if at_word_start or is_for_arith:
                    arith_paren_depth = 2
                    arith_is_for = is_for_arith
                    i += 2
                else:
                    i += 1
            else:
                i += 1
            at_word_start = True
            continue
        if ch == ")":
            if arith_paren_depth > 0:
                arith_paren_depth -= 1
                if arith_paren_depth == 0 or (arith_paren_depth == 1 and (i + 1 >= n or command[i + 1] != ")")):
                    arith_paren_depth = 0
                    arith_is_for = False
            i += 1
            at_word_start = True
            continue
        if ch in "<>":
            if ch == "<" and i + 1 < n and command[i + 1] == "<":
                if i + 2 < n and command[i + 2] == "<":
                    i += 3
                    at_word_start = True
                    continue
                strip_tabs = i + 2 < n and command[i + 2] == "-"
                delim_start = i + 3 if strip_tabs else i + 2
                if arith_paren_depth == 0 or _is_quoted_heredoc_ahead(command, delim_start):
                    parsed = _parse_heredoc_delim(command, delim_start)
                    if parsed is not None:
                        delim_end, delim, expand_body = parsed
                        pending_heredocs.append((delim, strip_tabs, expand_body))
                        i = delim_end
                        at_word_start = False
                        continue
                    i = delim_start
                    at_word_start = True
                    continue
                i += 2
                at_word_start = True
                continue
            if i + 1 < n and command[i + 1] == "(":
                start = i + 2
                end_idx, closed = _scan_dollar_sub(command, start)
                if closed:
                    add_snippet(command[start : end_idx - 1].strip())
                i = end_idx
                at_word_start = False
                continue
            i += 1
            at_word_start = True
            continue
        if ch == "'":
            at_word_start = False
            end_sq = command.find("'", i + 1)
            if end_sq < 0:
                break
            i = end_sq + 1
            continue
        if ch == '"':
            at_word_start = False
            dq_run_m = SIMPLE_DQ_RUN_RE.match(command, i)
            if dq_run_m is not None:
                i = dq_run_m.end()
                continue
            stack.append(("ROOT",))
            mode = "DQ"
            i += 1
            continue

        if ch == "$" and i + 1 < n:
            nxt = command[i + 1]
            if nxt == "'":
                at_word_start = False
                ansi_m = SIMPLE_ANSI_SQ_RUN_RE.match(command, i)
                if ansi_m is not None:
                    i = ansi_m.end()
                    continue
                end_sq, _, closed = _scan_ansi_c_single_quote(command, i + 2)
                if not closed:
                    break
                i = end_sq
                continue
            if nxt == '"':
                at_word_start = False
                loc_m = SIMPLE_LOCALE_DQ_RUN_RE.match(command, i)
                if loc_m is not None:
                    i = loc_m.end()
                    continue
                stack.append(("ROOT",))
                mode = "DQ"
                i += 2
                continue
            if nxt == "{":
                at_word_start = False
                param_run_m = SIMPLE_PARAM_RUN_RE.match(command, i)
                if param_run_m is not None:
                    i = param_run_m.end()
                    continue
                stack.append(("ROOT",))
                mode = "PARAM"
                param_in_double = False
                i += 2
                continue
            if nxt == "(":
                at_word_start = False
                triv_m = TRIVIAL_DOLLAR_SUB_RUN_RE.match(command, i)
                if triv_m is not None:
                    i = triv_m.end()
                    continue
                start = i + 2
                end_idx, closed = _scan_dollar_sub(command, start)
                if closed:
                    add_snippet(command[start : end_idx - 1].strip())
                i = end_idx
                continue

        if ch == "`":
            at_word_start = False
            triv_bt = TRIVIAL_BT_RUN_RE.match(command, i)
            if triv_bt is not None:
                i = triv_bt.end()
                continue
            start = i + 1
            end_idx, closed = _scan_backtick(command, start)
            if closed:
                raw_snippet = command[start : end_idx - 1]
                add_snippet(_unescape_backtick_body(raw_snippet, in_double=False).strip())
            i = end_idx
            continue

        at_word_start = False
        i += 1

    return snippets


def _scan_double_quote_chunks(command: str, start: int, chunks: list[str]) -> int:
    """Scan a double-quoted (or locale-quoted $\"...\") span into chunks; return index after closing '\"'."""
    n = len(command)
    i = start
    while i < n:
        dq_m = DQ_RUN_RE.match(command, i)
        if dq_m is not None:
            chunks.append(dq_m.group(0))
            i = dq_m.end()
            if i >= n:
                break
        c = command[i]
        if c == '"':
            return i + 1
        if c == "$":
            if i + 1 < n and command[i + 1] == "(":
                simple_m = SIMPLE_DOLLAR_SUB_RUN_RE.match(command, i)
                if simple_m is not None and "case" not in simple_m.group(0):
                    chunks.append(simple_m.group(0))
                    i = simple_m.end()
                    continue
                sub_end, _ = _scan_dollar_sub(command, i + 2)
                chunks.append(command[i:sub_end])
                i = sub_end
            elif i + 1 < n and command[i + 1] == "{":
                param_run_m = SIMPLE_PARAM_RUN_RE.match(command, i)
                if param_run_m is not None:
                    chunks.append(param_run_m.group(0))
                    i = param_run_m.end()
                    continue
                param_end, _ = _scan_param_expansion(command, i + 2, in_double=True)
                chunks.append(command[i:param_end])
                i = param_end
            else:
                chunks.append("$")
                i += 1
            continue
        if c == "`":
            bt_run_m = SIMPLE_BT_RUN_RE.match(command, i)
            if bt_run_m is not None:
                chunks.append(bt_run_m.group(0))
                i = bt_run_m.end()
                continue
            bt_end, _ = _scan_backtick(command, i + 1)
            chunks.append(command[i:bt_end])
            i = bt_end
            continue
        if c == "\\":
            if i + 1 >= n:
                chunks.append("\\")
                i += 1
                break
            nxt = command[i + 1]
            if nxt == "\n":
                i += 2
            elif nxt in {'"', "\\", "$", "`"}:
                chunks.append(nxt)
                i += 2
            else:
                chunks.append("\\")
                chunks.append(nxt)
                i += 2
            continue
    raise _UnclosedQuoteError("unclosed double quote")


def _lex_shell_tokens(command: str) -> list[tuple[str, str]]:
    """Linear-time O(N) POSIX shell tokenizer separating words, redirections, and operators."""
    tokens: list[tuple[str, str]] = []
    n = len(command)
    i = 0
    chunks: list[str] = []
    has_word = False
    word_was_quoted = False
    prev_was_redir = False
    expect_heredoc_strip_tabs: bool | None = None
    pending_heredocs: list[tuple[str, bool, bool]] = []
    arith_paren_depth = 0
    arith_is_for = False
    at_cmd_pos = True
    prev_was_for = False

    def flush_word() -> None:
        nonlocal has_word, word_was_quoted, prev_was_redir, expect_heredoc_strip_tabs
        nonlocal at_cmd_pos, prev_was_for
        if has_word:
            word_val = "".join(chunks)
            tokens.append(("WORD", word_val))
            if expect_heredoc_strip_tabs is not None:
                pending_heredocs.append((word_val, expect_heredoc_strip_tabs, not word_was_quoted))
                expect_heredoc_strip_tabs = None
            if prev_was_redir:
                prev_was_for = False
            else:
                prev_was_for = (not word_was_quoted) and word_val == "for" and at_cmd_pos
                if at_cmd_pos:
                    at_cmd_pos = (not word_was_quoted) and word_val in CMD_POS_KEYWORDS
            chunks.clear()
            has_word = False
            word_was_quoted = False
            prev_was_redir = False

    def note_heredoc_redir(op: str, after_op: int) -> None:
        nonlocal expect_heredoc_strip_tabs
        is_heredoc_strip = op.endswith("<<-")
        is_heredoc_plain = op.endswith("<<") and not op.endswith("<<<")
        if not (is_heredoc_strip or is_heredoc_plain):
            expect_heredoc_strip_tabs = None
            return
        if arith_paren_depth > 0 and not _is_quoted_heredoc_ahead(command, after_op):
            expect_heredoc_strip_tabs = None
            return
        expect_heredoc_strip_tabs = is_heredoc_strip

    while i < n:
        ch = command[i]

        if ch in " \t\r":
            flush_word()
            i += 1
            continue

        if ch == "#" and not has_word:
            nl = command.find("\n", i)
            if nl < 0:
                break
            i = nl
            continue

        if ch == "\n":
            flush_word()
            tokens.append(("SEP", "\n"))
            prev_was_redir = False
            expect_heredoc_strip_tabs = None
            at_cmd_pos = True
            prev_was_for = False
            i += 1
            if pending_heredocs:
                i, _ = _consume_heredoc_bodies(command, i, pending_heredocs)
            continue

        # Bash stdout+stderr redirections (&>>, &>) must be matched before & / &&
        if ch == "&" and i + 1 < n and command[i + 1] == ">":
            flush_word()
            op = "&>>" if (i + 2 < n and command[i + 2] == ">") else "&>"
            tokens.append(("REDIR", op))
            prev_was_redir = True
            expect_heredoc_strip_tabs = None
            prev_was_for = False
            i += len(op)
            continue

        if ch in ";&|()":
            flush_word()
            expect_heredoc_strip_tabs = None
            if ch == "(":
                is_for_arith = prev_was_for
                prev_was_for = False
                at_cmd_pos = True
                if arith_paren_depth > 0:
                    arith_paren_depth += 1
                    tokens.append(("SEP", "("))
                    i += 1
                elif i + 1 < n and command[i + 1] == "(":
                    arith_paren_depth = 2
                    arith_is_for = is_for_arith
                    tokens.append(("SEP", "(("))
                    i += 2
                else:
                    tokens.append(("SEP", "("))
                    i += 1
                prev_was_redir = False
                continue
            if ch == ")":
                prev_was_for = False
                at_cmd_pos = False
                if arith_paren_depth > 0:
                    arith_paren_depth -= 1
                    if arith_paren_depth == 0 or (arith_paren_depth == 1 and (i + 1 >= n or command[i + 1] != ")")):
                        arith_paren_depth = 0
                        arith_is_for = False
                tokens.append(("SEP", ")"))
                i += 1
                prev_was_redir = False
                continue
            prev_was_for = False
            at_cmd_pos = True
            two = command[i : i + 2]
            if two in {"&&", "||", "|&", ";;"}:
                if two == "|&":
                    arith_paren_depth = 0
                    arith_is_for = False
                elif two == ";;":
                    if i + 2 < n and command[i + 2] == "&":
                        arith_paren_depth = 0
                        arith_is_for = False
                    elif arith_paren_depth > 0 and not (arith_is_for and arith_paren_depth == 2):
                        arith_paren_depth = 0
                        arith_is_for = False
                tokens.append(("SEP", two))
                i += 2
            else:
                if ch == ";":
                    if two == ";&" or (arith_paren_depth > 0 and not (arith_is_for and arith_paren_depth == 2)):
                        arith_paren_depth = 0
                        arith_is_for = False
                tokens.append(("SEP", ch))
                i += 1
            prev_was_redir = False
            continue

        # FD-prefixed redirection at word boundary (e.g. 2>&1, 2>/dev/null, {fd}>/dev/null)
        if not has_word and not prev_was_redir and (ch.isdigit() or ch == "{"):
            fd_match = FD_REDIR_RE.match(command, i)
            if fd_match is not None:
                op = fd_match.group(0)
                tokens.append(("REDIR", op))
                prev_was_redir = True
                prev_was_for = False
                note_heredoc_redir(op, fd_match.end())
                i = fd_match.end()
                continue

        if ch in "<>":
            flush_word()
            redir_match = REDIR_OP_RE.match(command, i)
            assert redir_match is not None
            op = redir_match.group(0)
            tokens.append(("REDIR", op))
            prev_was_redir = True
            prev_was_for = False
            note_heredoc_redir(op, redir_match.end())
            i = redir_match.end()
            continue

        if ch == "'":
            has_word = True
            word_was_quoted = True
            end = command.find("'", i + 1)
            if end < 0:
                raise _UnclosedQuoteError("unclosed single quote")
            chunks.append(command[i + 1 : end])
            i = end + 1
            continue

        if ch == '"':
            has_word = True
            word_was_quoted = True
            dq_run_m = SIMPLE_DQ_RUN_RE.match(command, i)
            if dq_run_m is not None:
                run = dq_run_m.group(0)
                chunks.append(run[1:-1].replace('""', ""))
                i = dq_run_m.end()
                continue
            i = _scan_double_quote_chunks(command, i + 1, chunks)
            continue

        if ch == "`":
            has_word = True
            bt_run_m = SIMPLE_BT_RUN_RE.match(command, i)
            if bt_run_m is not None:
                chunks.append(bt_run_m.group(0))
                i = bt_run_m.end()
                continue
            bt_end, _ = _scan_backtick(command, i + 1)
            chunks.append(command[i:bt_end])
            i = bt_end
            continue

        if ch == "$":
            has_word = True
            if i + 1 < n and command[i + 1] == "'":
                word_was_quoted = True
                ansi_m = SIMPLE_ANSI_SQ_RUN_RE.match(command, i)
                if ansi_m is not None:
                    run = ansi_m.group(0)
                    chunks.append(run[2:-1].replace("'$'", ""))
                    i = ansi_m.end()
                    continue
                end_sq, decoded, closed = _scan_ansi_c_single_quote(command, i + 2)
                if not closed:
                    raise _UnclosedQuoteError("unclosed ANSI-C single quote")
                chunks.append(decoded)
                i = end_sq
            elif i + 1 < n and command[i + 1] == '"':
                word_was_quoted = True
                loc_m = SIMPLE_LOCALE_DQ_RUN_RE.match(command, i)
                if loc_m is not None:
                    run = loc_m.group(0)
                    chunks.append(run[2:-1].replace('"$"', ""))
                    i = loc_m.end()
                    continue
                i = _scan_double_quote_chunks(command, i + 2, chunks)
            elif i + 1 < n and command[i + 1] == "(":
                simple_m = SIMPLE_DOLLAR_SUB_RUN_RE.match(command, i)
                if simple_m is not None and "case" not in simple_m.group(0):
                    chunks.append(simple_m.group(0))
                    i = simple_m.end()
                    continue
                sub_end, _ = _scan_dollar_sub(command, i + 2)
                chunks.append(command[i:sub_end])
                i = sub_end
            elif i + 1 < n and command[i + 1] == "{":
                param_run_m = SIMPLE_PARAM_RUN_RE.match(command, i)
                if param_run_m is not None:
                    chunks.append(param_run_m.group(0))
                    i = param_run_m.end()
                    continue
                param_end, _ = _scan_param_expansion(command, i + 2, in_double=False)
                chunks.append(command[i:param_end])
                i = param_end
            else:
                chunks.append("$")
                i += 1
            continue

        if ch == "\\":
            if i + 1 < n:
                nxt = command[i + 1]
                if nxt == "\n":
                    i += 2
                    continue
                has_word = True
                word_was_quoted = True
                chunks.append(nxt)
                i += 2
            else:
                has_word = True
                word_was_quoted = True
                chunks.append("\\")
                i += 1
            continue

        plain_m = PLAIN_WORD_RE.match(command, i)
        assert plain_m is not None
        has_word = True
        chunks.append(plain_m.group(0))
        i = plain_m.end()

    flush_word()
    return tokens


def _strip_fallback_redirections(tokens: list[str]) -> list[str]:
    cleaned: list[str] = []
    i = 0
    n = len(tokens)
    while i < n:
        tok = tokens[i]
        if FALLBACK_REDIR_OP_ONLY_RE.match(tok):
            i += 2
            continue
        if FALLBACK_REDIR_TOKEN_RE.match(tok):
            i += 1
            continue
        cleaned.append(tok.lstrip("\\") if tok.startswith("\\") else tok)
        i += 1
    return cleaned


def _split_command_segments(command: str) -> list[list[str]]:
    """Tokenize a shell command into operator-separated segments with redirections stripped."""
    try:
        tokens = _lex_shell_tokens(command)
    except _UnclosedQuoteError:
        segments: list[list[str]] = []
        for chunk in FALLBACK_SPLIT_RE.split(command):
            parts = _strip_fallback_redirections(chunk.split())
            if parts:
                segments.append(parts)
        return segments

    segments = []
    current: list[str] = []
    idx = 0
    total = len(tokens)
    while idx < total:
        kind, val = tokens[idx]
        if kind == "SEP":
            if current:
                segments.append(current)
                current = []
            idx += 1
            continue
        if kind == "REDIR":
            idx += 1
            if idx < total and tokens[idx][0] == "WORD":
                idx += 1
            continue
        current.append(val)
        idx += 1
    if current:
        segments.append(current)
    return segments


def _expand_env_split_escapes(raw: str) -> str:
    """Expand GNU coreutils env -S escapes (\\c, \\_, \\t, \\n) outside single quotes."""
    if "\\" not in raw:
        return raw
    out: list[str] = []
    n = len(raw)
    i = 0
    in_single = False
    while i < n:
        ch = raw[i]
        if in_single:
            if ch == "'":
                in_single = False
            out.append(ch)
            i += 1
            continue
        if ch == "'":
            in_single = True
            out.append(ch)
            i += 1
            continue
        if ch == "\\" and i + 1 < n:
            nxt = raw[i + 1]
            if nxt == "c":
                break
            if nxt == "_":
                out.append(" ")
                i += 2
                continue
            if nxt == "t":
                out.append("\t")
                i += 2
                continue
            if nxt == "n":
                out.append("\n")
                i += 2
                continue
            out.append(ch)
            out.append(nxt)
            i += 2
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _split_env_string(raw: str) -> list[str]:
    """Tokenize GNU env -S / --split-string argument into argv words."""
    expanded = _expand_env_split_escapes(raw)
    try:
        return [val for kind, val in _lex_shell_tokens(expanded) if kind == "WORD"]
    except _UnclosedQuoteError:
        return expanded.split()


def _strip_prefixes(tokens: list[str]) -> list[str]:
    """Strip leading shell keywords, env assignments, and command wrappers."""
    cur_tokens = tokens
    idx = 0
    n = len(cur_tokens)
    env_splits = 0
    while idx < n:
        tok = cur_tokens[idx]
        if tok in SHELL_KEYWORDS or ENV_ASSIGN_RE.match(tok):
            idx += 1
            continue

        base = posixpath.basename(tok).lower()
        if base in {"builtin", "nohup"}:
            idx += 1
            if idx < n and cur_tokens[idx] == "--":
                idx += 1
            continue

        if base == "time":
            idx += 1
            while idx < n and cur_tokens[idx] in {"-p", "--"}:
                end_opts = cur_tokens[idx] == "--"
                idx += 1
                if end_opts:
                    break
            continue

        if base == "exec":
            idx += 1
            while idx < n:
                cur = cur_tokens[idx]
                if cur == "--":
                    idx += 1
                    break
                if cur == "-a":
                    idx += 2
                    continue
                if cur.startswith("-") and len(cur) > 1:
                    if _short_flag_takes_next_arg(cur, "a"):
                        idx += 2
                    else:
                        idx += 1
                    continue
                break
            continue

        if base == "command":
            idx += 1
            is_lookup_only = False
            while idx < n:
                cur = cur_tokens[idx]
                if cur == "--":
                    idx += 1
                    break
                if (
                    cur.startswith("-")
                    and not cur.startswith("--")
                    and len(cur) > 1
                    and set(cur[1:]) <= {"p", "v", "V"}
                ):
                    if "v" in cur[1:] or "V" in cur[1:]:
                        is_lookup_only = True
                    idx += 1
                    continue
                break
            if is_lookup_only:
                return []
            continue

        if base == "env":
            idx += 1
            while idx < n:
                cur = cur_tokens[idx]
                if cur == "--":
                    idx += 1
                    break
                if cur == "-S" or cur == "--split-string":
                    if env_splits < 5 and idx + 1 < n:
                        env_splits += 1
                        expanded = _split_env_string(cur_tokens[idx + 1])
                        cur_tokens = [*expanded, *cur_tokens[idx + 2 :]]
                        idx = 0
                        n = len(cur_tokens)
                        continue
                    idx += 2
                    continue
                if cur.startswith("--split-string="):
                    if env_splits < 5:
                        env_splits += 1
                        expanded = _split_env_string(cur.split("=", 1)[1])
                        cur_tokens = [*expanded, *cur_tokens[idx + 1 :]]
                        idx = 0
                        n = len(cur_tokens)
                        continue
                    idx += 1
                    continue
                if cur.startswith("-") and not cur.startswith("--") and len(cur) > 1:
                    s_pos = cur.find("S", 1)
                    if s_pos > 0 and all(ch not in "uC" for ch in cur[1:s_pos]):
                        if env_splits < 5:
                            env_splits += 1
                            attached = cur[s_pos + 1 :]
                            if attached:
                                expanded = _split_env_string(attached)
                                cur_tokens = [*expanded, *cur_tokens[idx + 1 :]]
                            elif idx + 1 < n:
                                expanded = _split_env_string(cur_tokens[idx + 1])
                                cur_tokens = [*expanded, *cur_tokens[idx + 2 :]]
                            else:
                                cur_tokens = []
                            idx = 0
                            n = len(cur_tokens)
                            continue
                if cur in ENV_VALUE_OPTS or _short_flag_takes_next_arg(cur, "uC"):
                    idx += 2
                    continue
                if cur.startswith("-") or ENV_ASSIGN_RE.match(cur):
                    idx += 1
                    continue
                break
            continue

        if base == "sudo":
            idx += 1
            while idx < n:
                cur = cur_tokens[idx]
                if cur == "--":
                    idx += 1
                    break
                if cur in SUDO_VALUE_OPTS or _short_flag_takes_next_arg(cur, "ugChprtTUDR"):
                    idx += 2
                    continue
                if cur.startswith("-"):
                    idx += 1
                    continue
                break
            continue

        if base == "nice":
            idx += 1
            while idx < n:
                cur = cur_tokens[idx]
                if cur == "--":
                    idx += 1
                    break
                if cur in {"-n", "--adjustment"}:
                    idx += 2
                    continue
                if cur.startswith("-"):
                    idx += 1
                    continue
                break
            continue

        if base == "timeout":
            idx += 1
            while idx < n:
                cur = cur_tokens[idx]
                if cur == "--":
                    idx += 1
                    break
                if cur in TIMEOUT_VALUE_OPTS or _short_flag_takes_next_arg(cur, "ks"):
                    idx += 2
                    continue
                if cur.startswith("-"):
                    idx += 1
                    continue
                break
            if idx < n:
                idx += 1  # consume duration positional argument
            continue

        break

    return cur_tokens[idx:]


def _short_flag_chars(token: str, value_flags: str = "") -> str:
    """Return short-option flag characters before any value-taking option char."""
    if not token.startswith("-") or token.startswith("--") or len(token) <= 1:
        return ""
    flags: list[str] = []
    for ch in token[1:]:
        if ch in value_flags:
            break
        flags.append(ch)
    return "".join(flags)


def _short_flag_takes_next_arg(token: str, value_flags: str) -> bool:
    """Return True if a short-option bundle ends with a value-taking flag expecting the next arg."""
    if len(token) <= 1 or token[0] not in {"-", "+"} or token.startswith("--"):
        return False
    for idx, ch in enumerate(token[1:], start=1):
        if ch in value_flags:
            return idx == len(token) - 1
    return False


def _short_flag_contains(token: str, chars: str, value_flags: str = "") -> bool:
    flags = _short_flag_chars(token, value_flags)
    return bool(flags) and any(c in flags for c in chars)


def _refspec_dest(ref: str) -> str:
    cleaned = ref.lstrip("+")
    dest = cleaned.split(":", 1)[1] if ":" in cleaned else cleaned
    if dest.startswith("refs/heads/"):
        dest = dest[len("refs/heads/") :]
    return dest


def _is_protected_ref(ref: str) -> bool:
    return _refspec_dest(ref) in PROTECTED_BRANCHES


def _check_git_push(sub_args: list[str]) -> str | None:
    has_force = False
    has_all_or_mirror = False
    has_repo_opt = False
    positionals: list[str] = []

    i = 0
    n = len(sub_args)
    end_of_opts = False
    while i < n:
        tok = sub_args[i]
        if not end_of_opts and tok == "--":
            end_of_opts = True
            i += 1
            continue
        if not end_of_opts and tok.startswith("-"):
            if tok == "--force" or _short_flag_contains(tok, "f", value_flags="o"):
                has_force = True
            if tok in {"--all", "--mirror", "--branches"}:
                has_all_or_mirror = True
            if tok == "--repo" or tok.startswith("--repo="):
                has_repo_opt = True
            if tok in GIT_PUSH_VALUE_OPTS or _short_flag_takes_next_arg(tok, "o"):
                i += 2
            else:
                i += 1
            continue
        positionals.append(tok)
        i += 1

    refspecs = positionals if has_repo_opt else positionals[1:]
    for ref in refspecs:
        if ref.startswith("+"):
            dest = _refspec_dest(ref)
            if dest in PROTECTED_BRANCHES or dest in {"HEAD", "@"}:
                return (
                    f"Blocked destructive command: force-pushing refspec '{ref}' to a protected branch "
                    "is not permitted."
                )

    # Explicit -f / --force overrides --force-with-lease in Git regardless of flag order.
    if has_force:
        if not refspecs:
            return (
                "Blocked destructive command: bare 'git push --force'/'-f' without an explicit non-protected branch "
                "or '--force-with-lease' is not permitted."
            )
        if has_all_or_mirror:
            return (
                "Blocked destructive command: 'git push --force' with '--all'/'--mirror'/'--branches' is not permitted."
            )
        for ref in refspecs:
            dest = _refspec_dest(ref)
            if dest in PROTECTED_BRANCHES or dest in {"HEAD", "@"}:
                return (
                    f"Blocked destructive command: force-pushing '{ref}' without '--force-with-lease' is not permitted."
                )

    return None


def _check_git_reset(sub_args: list[str]) -> str | None:
    for tok in sub_args:
        if tok == "--":
            break
        if len(tok) >= 4 and "--hard".startswith(tok):
            return "Blocked destructive command: 'git reset --hard' discards uncommitted work."
    return None


def _parse_git_pathspec(raw_spec: str) -> tuple[bool, str]:
    """Strip Git pathspec magic signatures and return (is_exclude, stripped_path)."""
    if raw_spec.startswith(":("):
        close = raw_spec.find(")")
        if close < 0:
            return False, ""
        magic_tokens = {m.strip().lower() for m in raw_spec[2:close].split(",") if m.strip()}
        return ("exclude" in magic_tokens), raw_spec[close + 1 :]
    if raw_spec.startswith(":"):
        k = 1
        n = len(raw_spec)
        is_exclude = False
        while k < n and raw_spec[k] in "/!^":
            if raw_spec[k] in "!^":
                is_exclude = True
            k += 1
        if k < n and raw_spec[k] == ":":
            k += 1
        return is_exclude, raw_spec[k:]
    return False, raw_spec


def _check_git_clean(sub_args: list[str]) -> str | None:
    is_dry_run = False
    has_force = False
    has_dir = False
    pathspecs: list[str] = []

    i = 0
    n = len(sub_args)
    end_of_opts = False
    while i < n:
        tok = sub_args[i]
        if not end_of_opts and tok == "--":
            end_of_opts = True
            i += 1
            continue
        if not end_of_opts and tok.startswith("-"):
            if tok == "--no-dry-run":
                is_dry_run = False
            elif tok == "--dry-run" or _short_flag_contains(tok, "n", value_flags="e"):
                is_dry_run = True
            if tok == "--force" or _short_flag_contains(tok, "f", value_flags="e"):
                has_force = True
            if _short_flag_contains(tok, "d", value_flags="e"):
                has_dir = True
            if tok in GIT_CLEAN_VALUE_OPTS or _short_flag_takes_next_arg(tok, "e"):
                i += 2
            else:
                i += 1
            continue
        pathspecs.append(tok)
        i += 1

    if is_dry_run or not (has_force and has_dir):
        return None

    if not pathspecs:
        return "Blocked destructive command: 'git clean -fd' without a scoped subdirectory wipes untracked files."

    positive_specs = 0
    for raw_spec in pathspecs:
        is_exclude, body = _parse_git_pathspec(raw_spec)
        if is_exclude:
            continue
        positive_specs += 1
        if not body.strip():
            return f"Blocked destructive command: 'git clean -fd' targeting '{raw_spec}' wipes the repository root."
        norm = posixpath.normpath(body.replace("\\", "/"))
        stripped_root = norm.lstrip("/")
        if (
            norm in {"", ".", "/", "..", "*", "**"}
            or stripped_root in {"", "*", "**"}
            or norm.startswith("../")
            or norm.startswith("**/")
            or norm.startswith("*/")
        ):
            return f"Blocked destructive command: 'git clean -fd' targeting '{raw_spec}' wipes the repository root."

    if positive_specs == 0:
        return "Blocked destructive command: 'git clean -fd' with exclude-only pathspecs wipes the repository root."

    return None


def _check_git(args: list[str]) -> str | None:
    i = 0
    n = len(args)
    subcmd = ""
    while i < n:
        tok = args[i]
        if tok in GIT_VALUE_OPTS:
            i += 2
            continue
        if tok.startswith("-"):
            i += 1
            continue
        subcmd = tok.lower()
        i += 1
        break

    sub_args = args[i:]
    if subcmd == "push":
        return _check_git_push(sub_args)
    if subcmd == "reset":
        return _check_git_reset(sub_args)
    if subcmd == "clean":
        return _check_git_clean(sub_args)
    return None


def _check_rm_target(raw_target: str) -> str | None:
    cleaned = raw_target.strip().replace("\\", "/")
    if not cleaned:
        return None

    collapsed = re.sub(r"/+", "/", cleaned)
    base = collapsed
    while base.endswith("/*") or base.endswith("/.*"):
        base = base[:-2] if base.endswith("/*") else base[:-3]
        if not base:
            base = "/"
            break

    base_no_slash = base.rstrip("/") if base != "/" else "/"
    norm = posixpath.normpath(base)

    home_tokens = {"~", "$HOME", "${HOME}"}
    if base_no_slash in home_tokens or norm in home_tokens:
        return f"Blocked destructive command: recursive 'rm' targeting home directory '{raw_target}'."

    env_home = os.environ.get("HOME", "").strip()
    if env_home and posixpath.normpath(env_home) != "/" and norm == posixpath.normpath(env_home):
        return f"Blocked destructive command: recursive 'rm' targeting home directory '{raw_target}'."

    if norm == "/":
        return f"Blocked destructive command: recursive 'rm' targeting filesystem root '{raw_target}'."

    parts = [p for p in norm.split("/") if p and p != "."]
    if any(p.lower() == ".git" for p in parts):
        return f"Blocked destructive command: recursive 'rm' targeting git metadata '{raw_target}'."

    return None


def _check_rm(args: list[str]) -> str | None:
    has_recursive = False
    targets: list[str] = []

    end_of_opts = False
    for tok in args:
        if not end_of_opts and tok == "--":
            end_of_opts = True
            continue
        if not end_of_opts and tok.startswith("-"):
            if (len(tok) >= 3 and "--recursive".startswith(tok)) or _short_flag_contains(tok, "rR"):
                has_recursive = True
            continue
        targets.append(tok)

    if not has_recursive:
        return None

    for target in targets:
        reason = _check_rm_target(target)
        if reason is not None:
            return reason
    return None


def _check_nested_shell(args: list[str], depth: int) -> str | None:
    has_c = False
    i = 0
    n = len(args)
    while i < n:
        tok = args[i]
        if tok in {"--", "-"}:
            i += 1
            break
        if tok in NESTED_SHELL_VALUE_OPTS:
            i += 2
            continue
        if tok.startswith("--"):
            i += 1
            continue
        if tok.startswith("-") and len(tok) > 1:
            if "c" in _short_flag_chars(tok, value_flags="oO"):
                has_c = True
            if _short_flag_takes_next_arg(tok, "oO"):
                i += 2
            else:
                i += 1
            continue
        if tok.startswith("+") and len(tok) > 1:
            if _short_flag_takes_next_arg(tok, "oO"):
                i += 2
            else:
                i += 1
            continue
        break

    if has_c and i < n:
        return check_command(args[i], depth + 1)
    return None


def check_command(command: str, depth: int = 0) -> str | None:
    """Inspect a shell command string and return a deny reason or None."""
    if depth > MAX_RECURSION_DEPTH:
        return None

    for raw_segment in _split_command_segments(command):
        if len(raw_segment) < 2 or raw_segment[0].startswith("#"):
            continue
        tokens = _strip_prefixes(raw_segment)
        if len(tokens) < 2:
            continue

        exe = posixpath.basename(tokens[0]).lower()
        args = tokens[1:]

        if exe == "eval":
            eval_args = args[1:] if args and args[0] == "--" else args
            if eval_args:
                reason = check_command(" ".join(eval_args), depth + 1)
                if reason is not None:
                    return reason
            continue

        if exe in SHELL_BINARIES:
            reason = _check_nested_shell(args, depth)
            if reason is not None:
                return reason
            continue

        if exe == "git":
            reason = _check_git(args)
            if reason is not None:
                return reason
            continue

        if exe == "rm":
            reason = _check_rm(args)
            if reason is not None:
                return reason

    seen_snippets: set[str] = set()
    for snippet in _extract_substitutions(command):
        if snippet in seen_snippets or TRIVIAL_SNIPPET_RE.fullmatch(snippet) is not None:
            continue
        seen_snippets.add(snippet)
        reason = check_command(snippet, depth + 1)
        if reason is not None:
            return reason

    return None


def _check_normalized_write_path(norm: str, raw_path: str) -> str | None:
    parts = [p for p in norm.split("/") if p and p != "."]
    if not parts:
        return None

    lower_parts = [p.lower() for p in parts]
    basename_lower = lower_parts[-1]

    if ".git" in lower_parts:
        return f"Blocked write inside .git directory: {raw_path}"

    if (
        basename_lower == ".env"
        or (basename_lower.startswith(".env.") and basename_lower != ".env.example")
        or basename_lower.endswith(".pem")
        or basename_lower.endswith(".key")
        or basename_lower in SECRET_EXACT_NAMES
    ):
        return f"Blocked write to protected secret file: {raw_path}"

    if basename_lower in {"agents.md", "gemini.md"}:
        for i in range(len(lower_parts) - 2):
            if lower_parts[i] == ".agents" and lower_parts[i + 1] == "teamwork":
                return (
                    f"Blocked {parts[-1]} inside .agents/teamwork/: "
                    "Antigravity loads AGENTS.md/GEMINI.md as always-on rules."
                )

    return None


def _has_existing_lexical_prefix(path: str) -> bool:
    """Return True if path or any non-trivial ancestor exists lexically (including dangling symlinks)."""
    cur = path
    while cur and cur not in {".", "/"}:
        try:
            if os.path.lexists(cur):
                return True
        except (OSError, ValueError):
            return False
        parent = os.path.dirname(cur)
        if parent == cur:
            break
        cur = parent
    return False


def check_write_path(raw_path: str, cwd: str | None) -> str | None:
    """Inspect a file write/edit target path (lexically and via realpath for symlinks)."""
    cleaned = raw_path.strip().replace("\\", "/")
    if not cleaned:
        return None

    if not posixpath.isabs(cleaned) and cwd and cwd.strip():
        joined = posixpath.join(cwd.strip().replace("\\", "/"), cleaned)
    else:
        joined = cleaned
    norm = posixpath.normpath(joined)

    reason = _check_normalized_write_path(norm, raw_path)
    if reason is not None:
        return reason

    if "\x00" in joined:
        nul_prefix = joined.split("\x00", 1)[0]
        if nul_prefix.strip():
            nul_norm = posixpath.normpath(nul_prefix)
            reason = _check_normalized_write_path(nul_norm, raw_path)
            if reason is not None:
                return reason
            should_check_nul_real = posixpath.isabs(nul_prefix) or bool(cwd and cwd.strip())
            if not should_check_nul_real:
                should_check_nul_real = _has_existing_lexical_prefix(nul_prefix)
            if should_check_nul_real:
                try:
                    real_nul_norm = posixpath.normpath(os.path.realpath(nul_prefix).replace("\\", "/"))
                except (OSError, ValueError):
                    return None
                if real_nul_norm != nul_norm:
                    return _check_normalized_write_path(real_nul_norm, raw_path)
        return None

    should_check_realpath = posixpath.isabs(joined) or bool(cwd and cwd.strip())
    if not should_check_realpath:
        should_check_realpath = _has_existing_lexical_prefix(joined)

    if should_check_realpath:
        try:
            real_norm = posixpath.normpath(os.path.realpath(joined).replace("\\", "/"))
        except (OSError, ValueError):
            return None
        if real_norm != norm:
            return _check_normalized_write_path(real_norm, raw_path)

    return None


def evaluate_payload(payload: dict[str, Any]) -> str | None:
    """Evaluate a parsed hook payload and return a deny reason or None."""
    tool_name, tool_args, cwd = extract_tool_call(payload)

    if tool_name in COMMAND_TOOLS:
        command = _extract_command(tool_args, payload)
        return check_command(command) if command else None

    if tool_name in WRITE_TOOLS:
        target_path = _extract_target_path(tool_args, payload)
        return check_write_path(target_path, cwd) if target_path else None

    if tool_name == "":
        command = _extract_command(tool_args, payload)
        if command:
            reason = check_command(command)
            if reason is not None:
                return reason
        target_path = _extract_target_path(tool_args, payload)
        if target_path:
            return check_write_path(target_path, cwd)

    return None


def main() -> int:
    """Entry point: always emits strict protojson and exits 0."""
    try:
        raw = sys.stdin.read()
        if not raw.strip():
            _allow()
            return 0
        payload = json.loads(raw)
        if not isinstance(payload, dict):
            _allow()
            return 0
        reason = evaluate_payload(payload)
        if reason:
            _deny(reason)
        else:
            _allow()
    except Exception:
        _allow()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
