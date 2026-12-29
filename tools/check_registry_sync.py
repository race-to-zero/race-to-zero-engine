# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Verify registry synchronization and workflow engine SHA pins.

Prevents components (AutoMod, PR intake/verifier, Research Issue registry) from
silently drifting onto incompatible challenge registry versions.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import sys
from typing import Any, Mapping, Sequence

DEFAULT_REPOSITORY_ID = 1515721584
_SHA40_RE = re.compile(r"^[0-9a-f]{40}$")
_AUTOMOD_REF_RE = re.compile(
    r"repository:\s*race-to-zero/race-to-zero-engine\s*\n\s*ref:\s*([0-9a-fA-F]+)",
    re.MULTILINE,
)
_VERIFY_VREF_RE = re.compile(r'^\s*vref\s*=\s*"([0-9a-fA-F]+)"', re.MULTILINE)
_VERIFY_DEFAULT_RE = re.compile(r'verifier_ref:[\s\S]{0,240}?default:\s*"([0-9a-fA-F]+)"')


def check_engine_registry_sync(
    engine_root: Path,
    *,
    expected_repository_id: int = DEFAULT_REPOSITORY_ID,
) -> dict[str, Any]:
    """Verify `community/research_issues.json` covers every case in `challenges/open_races.json`."""
    open_path = engine_root / "challenges" / "open_races.json"
    reg_path = engine_root / "community" / "research_issues.json"
    errors: list[str] = []

    if not open_path.is_file():
        return {"ok": False, "errors": [f"missing:{open_path}"], "open_cases": 0, "registry_issues": 0}
    if not reg_path.is_file():
        return {"ok": False, "errors": [f"missing:{reg_path}"], "open_cases": 0, "registry_issues": 0}

    open_doc = json.loads(open_path.read_text(encoding="utf-8"))
    reg_doc = json.loads(reg_path.read_text(encoding="utf-8"))

    if not isinstance(reg_doc, Mapping) or int(reg_doc.get("repository_id") or 0) != int(expected_repository_id):
        errors.append(
            f"research_issues_repository_id_mismatch:{reg_doc.get('repository_id')!r}!={expected_repository_id}"
        )

    open_cases: set[tuple[str, int, str]] = set()
    for race in open_doc.get("races") or []:
        if not isinstance(race, Mapping):
            continue
        rid = str(race.get("race_id") or "").strip()
        sv = int(race.get("spec_version") or race.get("version") or 1)
        for case in race.get("cases") or []:
            cid = str(case.get("case_id") if isinstance(case, Mapping) else case).strip()
            if rid and cid:
                open_cases.add((rid, sv, cid))

    reg_cases: set[tuple[str, int, str]] = set()
    seen_nums: set[int] = set()
    seen_node_ids: set[str] = set()
    dup_nums: list[int] = []
    dup_nodes: list[str] = []
    invalid_rows = 0

    for row in reg_doc.get("issues") or []:
        if not isinstance(row, Mapping):
            invalid_rows += 1
            continue
        row_repo = int(row.get("repository_id") or 0)
        rid = str(row.get("race_id") or "").strip()
        sv = int(row.get("spec_version") or 1)
        cid = str(row.get("case_id") or "").strip()
        inum = row.get("issue_number")
        nid = str(row.get("issue_node_id") or "").strip()
        if row_repo != int(expected_repository_id) or not rid or not cid or type(inum) is not int or inum <= 0 or not nid:
            invalid_rows += 1
            continue
        if inum in seen_nums:
            dup_nums.append(inum)
        seen_nums.add(inum)
        if nid in seen_node_ids:
            dup_nodes.append(nid)
        seen_node_ids.add(nid)
        reg_cases.add((rid, sv, cid))

    missing = sorted(open_cases - reg_cases)
    extra = sorted(reg_cases - open_cases)
    if invalid_rows:
        errors.append(f"invalid_registry_rows:{invalid_rows}")
    if dup_nums:
        errors.append(f"duplicate_issue_numbers:{dup_nums[:10]}")
    if dup_nodes:
        errors.append(f"duplicate_issue_node_ids:{dup_nodes[:10]}")
    if missing:
        errors.append(
            "missing_open_cases_from_research_issues:"
            + ",".join(f"{r}:v{v}:{c}" for r, v, c in missing[:20])
        )

    return {
        "ok": len(errors) == 0,
        "errors": errors,
        "open_cases": len(open_cases),
        "registry_issues": len(reg_cases),
        "missing_cases": [f"{r}:v{v}:{c}" for r, v, c in missing],
        "extra_historical_cases": [f"{r}:v{v}:{c}" for r, v, c in extra],
    }


def check_workflow_engine_pins(workflows_dir: Path) -> dict[str, Any]:
    """Verify `automod.yml` and `verify-and-publish.yml` (`vref` + `default`) pin the same 40-char engine SHA."""
    automod_wf = workflows_dir / "automod.yml"
    verify_wf = workflows_dir / "verify-and-publish.yml"
    errors: list[str] = []
    pins: dict[str, str | None] = {
        "automod.yml": None,
        "verify-and-publish.yml": None,
        "verify-and-publish.yml:default": None,
    }

    if not automod_wf.is_file():
        errors.append(f"missing:{automod_wf}")
    else:
        m = _AUTOMOD_REF_RE.search(automod_wf.read_text(encoding="utf-8"))
        if not m:
            errors.append("automod_engine_ref_missing")
        else:
            sha = m.group(1)
            pins["automod.yml"] = sha
            if not _SHA40_RE.fullmatch(sha):
                errors.append(f"automod_engine_ref_invalid:{sha}")

    if not verify_wf.is_file():
        errors.append(f"missing:{verify_wf}")
    else:
        vtxt = verify_wf.read_text(encoding="utf-8")
        m = _VERIFY_VREF_RE.search(vtxt)
        if not m:
            errors.append("verify_engine_vref_missing")
        else:
            sha = m.group(1)
            pins["verify-and-publish.yml"] = sha
            if not _SHA40_RE.fullmatch(sha):
                errors.append(f"verify_engine_vref_invalid:{sha}")
        md = _VERIFY_DEFAULT_RE.search(vtxt)
        if not md:
            errors.append("verify_engine_default_missing")
        else:
            dsha = md.group(1)
            pins["verify-and-publish.yml:default"] = dsha
            if not _SHA40_RE.fullmatch(dsha):
                errors.append(f"verify_engine_default_invalid:{dsha}")

    unique_pins = {v for v in pins.values() if v}
    if len(unique_pins) > 1:
        errors.append(f"engine_pin_mismatch:{pins}")

    return {"ok": len(errors) == 0, "errors": errors, "pins": pins}


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify Race to Zero registry sync and workflow engine SHA pins.")
    parser.add_argument("--engine-root", type=Path, default=Path("."))
    parser.add_argument("--flagship-workflows-dir", type=Path, default=None)
    args = parser.parse_args(argv)

    reg_res = check_engine_registry_sync(args.engine_root)
    report: dict[str, Any] = {"ok": reg_res["ok"], "registry": reg_res}
    if args.flagship_workflows_dir is not None:
        wf_res = check_workflow_engine_pins(args.flagship_workflows_dir)
        report["workflows"] = wf_res
        report["ok"] = bool(report["ok"] and wf_res["ok"])

    print(json.dumps(report, indent=2, sort_keys=True))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
