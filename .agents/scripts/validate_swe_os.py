#!/usr/bin/env python3
"""Project-agnostic strict validator for Antigravity SWE OS repositories.

Stdlib-only (Python 3.11+). Validates root AGENTS.md budget, flat .agents/rules/,
hooks.json protojson schema, custom agents, vendored skills, opt-in git hooks,
and living docs/{engineering,adr,research}/ governance artifacts.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
from datetime import date
from pathlib import Path
from typing import Any

MAX_AGENTS_MD_BYTES = 8192
VALID_RULE_TRIGGERS = {"always_on", "glob", "model_decision"}
REQUIRED_MADR_FIELDS = {"status", "date", "deciders", "consulted", "informed"}
REQUIRED_ENGINEERING_DOCS = [
    "docs/engineering/CHARTER.md",
    "docs/engineering/INVARIANTS.md",
    "docs/engineering/ROADMAP_AND_MILESTONES.md",
    "docs/engineering/SESSION_LOG.md",
    "docs/engineering/LESSONS_LEARNED.md",
    "docs/engineering/TECH_DEBT.md",
]
REQUIRED_RESEARCH_DOCS = [
    "docs/research/HYPOTHESES_AND_DISCOVERIES.md",
    "docs/research/SOTA_LITERATURE.md",
]


def parse_frontmatter(text: str) -> tuple[dict[str, str], str]:
    """Parse minimal flat YAML frontmatter delimited by --- lines."""
    lines = text.splitlines()
    if not lines or lines[0].strip() != "---":
        return {}, text
    end_idx = None
    for idx in range(1, len(lines)):
        if lines[idx].strip() == "---":
            end_idx = idx
            break
    if end_idx is None:
        return {}, text
    meta: dict[str, str] = {}
    for line in lines[1:end_idx]:
        stripped = line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        if ":" in stripped:
            key, val = stripped.split(":", 1)
            meta[key.strip()] = val.strip().strip('"').strip("'")
    body = "\n".join(lines[end_idx + 1 :])
    return meta, body


def validate_repo(root: Path, strict: bool = False) -> dict[str, Any]:
    checks: list[dict[str, Any]] = []

    def record(name: str, ok: bool, detail: str) -> None:
        checks.append({"name": name, "ok": ok, "detail": detail})

    # 1. Root AGENTS.md
    agents_md = root / "AGENTS.md"
    if agents_md.is_file():
        raw = agents_md.read_bytes()
        size = len(raw)
        has_fm = raw.decode("utf-8", errors="replace").lstrip().startswith("---\n")
        record(
            "agents_md_exists_and_budget",
            size <= MAX_AGENTS_MD_BYTES and not has_fm,
            f"bytes={size} (max={MAX_AGENTS_MD_BYTES}), frontmatter={has_fm}",
        )
    else:
        record("agents_md_exists_and_budget", False, "Missing root AGENTS.md")

    # 2. .gitignore isolates .agents/teamwork/
    gitignore = root / ".gitignore"
    gi_text = gitignore.read_text(encoding="utf-8") if gitignore.is_file() else ""
    gi_ok = ".agents/teamwork/" in gi_text
    record(
        "gitignore_teamwork_isolated",
        gi_ok,
        "Found .agents/teamwork/" if gi_ok else "Missing .agents/teamwork/ in .gitignore",
    )

    # 3. Flat .agents/rules/*.md
    rules_dir = root / ".agents" / "rules"
    if rules_dir.is_dir():
        nested = [p for p in rules_dir.rglob("*.md") if p.parent != rules_dir]
        record("rules_flat_layout", len(nested) == 0, f"nested={len(nested)}")
        rule_files = sorted(rules_dir.glob("*.md"))
        bad_rules: list[str] = []
        for rf in rule_files:
            meta, _ = parse_frontmatter(rf.read_text(encoding="utf-8"))
            trig = meta.get("trigger", "")
            if trig not in VALID_RULE_TRIGGERS:
                bad_rules.append(f"{rf.name}: invalid trigger={trig!r}")
            elif trig == "glob" and not meta.get("globs"):
                bad_rules.append(f"{rf.name}: trigger=glob missing globs")
            elif trig == "model_decision" and not meta.get("description"):
                bad_rules.append(f"{rf.name}: trigger=model_decision missing description")
        record(
            "rules_valid_frontmatter",
            len(rule_files) > 0 and not bad_rules,
            f"count={len(rule_files)}, errors={bad_rules}",
        )
    else:
        record("rules_flat_layout", not strict, "No .agents/rules directory")

    # 4. .agents/hooks.json
    hooks_file = root / ".agents" / "hooks.json"
    if hooks_file.is_file():
        try:
            data = json.loads(hooks_file.read_text(encoding="utf-8"))
            pre = data.get("hooks", {}).get("PreToolUse", [])
            ok_hooks = isinstance(pre, list) and len(pre) > 0
            missing_scripts: list[str] = []
            for entry in pre:
                for h in entry.get("hooks", []):
                    cmd = h.get("command", "")
                    m = re.search(r"\./(scripts/[^\s]+)", cmd)
                    if m:
                        target = root / ".agents" / m.group(1)
                        if not target.is_file():
                            missing_scripts.append(str(target))
            record(
                "hooks_json_valid",
                ok_hooks and not missing_scripts,
                f"PreToolUse={len(pre)}, missing={missing_scripts}",
            )
        except json.JSONDecodeError as exc:
            record("hooks_json_valid", False, f"JSON error: {exc}")
    else:
        record("hooks_json_valid", False, "Missing .agents/hooks.json")

    # 5. Zero deprecated .agents/workflows/
    workflows_dir = root / ".agents" / "workflows"
    record(
        "no_deprecated_workflows",
        not workflows_dir.exists(),
        "Absent" if not workflows_dir.exists() else "Deprecated .agents/workflows exists",
    )

    # 6. Read-only custom subagents
    agents_dir = root / ".agents" / "agents"
    if agents_dir.is_dir():
        agent_files = sorted(agents_dir.glob("*.md"))
        bad_agents: list[str] = []
        for af in agent_files:
            meta, _ = parse_frontmatter(af.read_text(encoding="utf-8"))
            if not meta.get("name") or not meta.get("description"):
                bad_agents.append(f"{af.name}: missing name/description")
        record(
            "custom_agents_valid",
            len(agent_files) > 0 and not bad_agents,
            f"count={len(agent_files)}, errors={bad_agents}",
        )

    # 7. Vendored skills (if present)
    skills_dir = root / ".agents" / "skills"
    if skills_dir.is_dir():
        skill_files = sorted(skills_dir.glob("*/SKILL.md"))
        bad_skills: list[str] = []
        for sf in skill_files:
            meta, _ = parse_frontmatter(sf.read_text(encoding="utf-8"))
            if meta.get("name") != sf.parent.name or not meta.get("description"):
                bad_skills.append(f"{sf.parent.name}: invalid frontmatter")
        record(
            "vendored_skills_valid",
            not bad_skills,
            f"count={len(skill_files)}, errors={bad_skills}",
        )

    # 8. Opt-in git hook executable
    commit_hook = root / ".githooks" / "commit-msg"
    hook_ok = commit_hook.is_file() and os.access(commit_hook, os.X_OK)
    record(
        "githooks_commit_msg_executable",
        hook_ok,
        "Executable" if hook_ok else "Missing or non-executable .githooks/commit-msg",
    )

    # 9. PR template
    pr_tpl = root / ".github" / "PULL_REQUEST_TEMPLATE.md"
    record(
        "pr_template_exists",
        pr_tpl.is_file(),
        "Present" if pr_tpl.is_file() else "Missing .github/PULL_REQUEST_TEMPLATE.md",
    )

    # 10. Living engineering & research docs
    missing_docs = [p for p in REQUIRED_ENGINEERING_DOCS + REQUIRED_RESEARCH_DOCS if not (root / p).is_file()]
    record(
        "living_governance_docs",
        not missing_docs,
        "All present" if not missing_docs else f"Missing: {missing_docs}",
    )

    # 11. ADRs (MADR 4.0.0)
    adr_dir = root / "docs" / "adr"
    adr_readme = adr_dir / "README.md"
    adr_log = adr_dir / "DECISION_LOG.md"
    adr_files = sorted(p for p in adr_dir.glob("[0-9][0-9][0-9][0-9]-*.md")) if adr_dir.is_dir() else []
    bad_adrs: list[str] = []
    for af in adr_files:
        meta, _ = parse_frontmatter(af.read_text(encoding="utf-8"))
        missing_f = REQUIRED_MADR_FIELDS - set(meta.keys())
        if missing_f:
            bad_adrs.append(f"{af.name}: missing {sorted(missing_f)}")
        else:
            try:
                date.fromisoformat(meta["date"])
            except ValueError:
                bad_adrs.append(f"{af.name}: invalid ISO date {meta['date']!r}")
    record(
        "adrs_madr4_valid",
        adr_readme.is_file() and adr_log.is_file() and len(adr_files) > 0 and not bad_adrs,
        f"adrs={len(adr_files)}, errors={bad_adrs}",
    )

    # 12. CHANGELOG.md
    changelog = root / "CHANGELOG.md"
    if changelog.is_file():
        cl_text = changelog.read_text(encoding="utf-8")
        cl_ok = "## [Unreleased]" in cl_text
        record(
            "changelog_unreleased",
            cl_ok,
            "Found ## [Unreleased]" if cl_ok else "Missing ## [Unreleased]",
        )
    else:
        record("changelog_unreleased", not strict, "No CHANGELOG.md")

    passed = sum(1 for c in checks if c["ok"])
    failed = len(checks) - passed
    return {
        "root": str(root),
        "strict": strict,
        "total": len(checks),
        "passed": passed,
        "failed": failed,
        "ok": failed == 0,
        "checks": checks,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Validate Antigravity SWE OS setup in a repository.")
    parser.add_argument(
        "--root",
        type=Path,
        default=Path.cwd(),
        help="Target repository root (default: CWD)",
    )
    parser.add_argument("--strict", action="store_true", help="Enable strict enforcement on all checks")
    parser.add_argument("--json", action="store_true", dest="as_json", help="Emit machine-readable JSON")
    args = parser.parse_args(argv)

    result = validate_repo(args.root.resolve(), strict=args.strict)
    if args.as_json:
        print(json.dumps(result, indent=2))
    else:
        print(f"Antigravity SWE OS Validator (root={result['root']}, strict={result['strict']})")
        for c in result["checks"]:
            tag = "PASS" if c["ok"] else "FAIL"
            print(f"  [{tag}] {c['name']}: {c['detail']}")
        print(f"Summary: total={result['total']} passed={result['passed']} failed={result['failed']} ok={result['ok']}")
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
