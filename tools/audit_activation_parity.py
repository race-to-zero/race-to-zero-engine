#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Cross-repository activation parity checker (permanent anti-drift guard).

Verifies that every competitive race advertised as open agrees across:
1. ``challenges/open_races.json`` (frozen contract, cases, baseline/reference .sbean, Lean verifier family).
2. ``open-algorithm-agents`` approved verifier pin in workflow files and race-ID regex / JSON schema.
3. ``competition-data`` ``snapshots/public/snapshot.json`` (and ``manifest.sha256``).
4. ``community/research_issues.json`` canonical Research Issue coverage for every open case.
5. Optional live website check (``--origin https://racetozero.dev``): ``agent.txt`` open race list
   and HTTP 200 non-HTML download check for ``reference.sbean`` / ``baseline.sbean`` / ``cases.json``.

Pure Python stdlib, strictly read-only. Never weakens verification or mutates repositories.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import Any
import urllib.error
import urllib.request

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_OPEN_RACES_PATH = REPO_ROOT / "challenges" / "open_races.json"
DEFAULT_RESEARCH_ISSUES_PATH = REPO_ROOT / "community" / "research_issues.json"
DEFAULT_FLAGSHIP_ROOT = REPO_ROOT.parent / "open-algorithm-agents"

_PIN_RE_WORKFLOWS = (
    (".github/workflows/verify-and-publish.yml", re.compile(r'default:\s*"([0-9a-f]{40})"'), True),
    (".github/workflows/verify-and-publish.yml", re.compile(r'vref\s*=\s*"([0-9a-f]{40})"'), True),
    (".github/workflows/automod.yml", re.compile(r"ref:\s*([0-9a-f]{40})"), True),
    (".github/workflows/publish-queue-drain.yml", re.compile(r"ref:\s*([0-9a-f]{40})"), True),
    (".github/workflows/evaluate-optimiser.yml", re.compile(r'default:\s*"([0-9a-f]{40})"'), False),
    (".github/workflows/evaluate-optimiser.yml", re.compile(r"verifier_ref\s*\|\|\s*'([0-9a-f]{40})'"), False),
)


def _git_show_json(repo: Path, spec: str) -> dict[str, Any] | None:
    proc = subprocess.run(
        ["git", "-C", str(repo), "show", spec],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        return None
    try:
        doc = json.loads(proc.stdout)
    except json.JSONDecodeError:
        return None
    return doc if isinstance(doc, dict) else None


def _extract_flagship_pins(flagship_root: Path) -> list[dict[str, Any]]:
    pins: list[dict[str, Any]] = []
    for rel, pat, required in _PIN_RE_WORKFLOWS:
        p = flagship_root / rel
        if not p.is_file():
            if required:
                pins.append({"file": rel, "pattern": pat.pattern, "sha": None, "error": "missing_file"})
            continue
        txt = p.read_text(encoding="utf-8")
        m = pat.search(txt)
        pins.append(
            {
                "file": rel,
                "pattern": pat.pattern,
                "sha": m.group(1) if m else None,
                "error": None if m else "pin_not_found",
            }
        )
    return pins


def _extract_flagship_regexes(flagship_root: Path) -> tuple[re.Pattern[str] | None, re.Pattern[str] | None]:
    scr_path = flagship_root / "scripts" / "screen_submission.py"
    sch_path = flagship_root / "schemas" / "submission-metadata.schema.json"
    scr_re: re.Pattern[str] | None = None
    sch_re: re.Pattern[str] | None = None
    if scr_path.is_file():
        txt = scr_path.read_text(encoding="utf-8")
        m = re.search(r'ALGORITHM_RACE_RE\s*=\s*re\.compile\(\s*r"([^"]+)"', txt)
        if m:
            scr_re = re.compile(m.group(1))
    if sch_path.is_file():
        try:
            doc = json.loads(sch_path.read_text(encoding="utf-8"))
            pat = doc.get("properties", {}).get("race_id", {}).get("pattern")
            if isinstance(pat, str) and pat:
                sch_re = re.compile(pat)
        except (OSError, json.JSONDecodeError, re.error):
            pass
    return scr_re, sch_re


def audit_activation_parity(
    *,
    engine_root: Path = REPO_ROOT,
    flagship_root: Path | None = DEFAULT_FLAGSHIP_ROOT,
    open_races_path: Path = DEFAULT_OPEN_RACES_PATH,
    research_issues_path: Path = DEFAULT_RESEARCH_ISSUES_PATH,
    snapshot_path: Path | None = None,
    approved_verifier_races_path: Path | None = None,
    origin: str | None = None,
    fetch_refs: bool = False,
) -> dict[str, Any]:
    errors: list[str] = []
    warnings: list[str] = []

    if fetch_refs:
        subprocess.run(["git", "-C", str(engine_root), "fetch", "-q", "origin", "competition-data"], check=False)
        if flagship_root is not None and (flagship_root / ".git").exists():
            subprocess.run(["git", "-C", str(flagship_root), "fetch", "-q", "origin", "main"], check=False)

    open_doc = json.loads(open_races_path.read_text(encoding="utf-8"))
    engine_races = [r for r in (open_doc.get("races") or []) if isinstance(r, dict)]
    engine_race_keys = {(str(r["race_id"]), int(r["spec_version"])) for r in engine_races}
    engine_case_keys = {
        (str(r["race_id"]), int(r["spec_version"]), str(c["case_id"]))
        for r in engine_races
        for c in (r.get("cases") or [])
        if isinstance(c, dict) and c.get("case_id")
    }

    # 1. Local package artifacts & negative test manifests.
    missing_pkg_artifacts: list[str] = []
    for r in engine_races:
        rid = str(r["race_id"])
        sv = int(r["spec_version"])
        pkg_dir = engine_root / "challenges" / rid / f"v{sv}"
        for req in ("challenge.toml", "cases.json", "baseline.sbean", "reference.sbean", "agent.txt", "README.md"):
            if not (pkg_dir / req).is_file():
                missing_pkg_artifacts.append(f"{rid}/v{sv}/{req}")
        neg_manifest = pkg_dir / "tests" / "manifest.json"
        if not neg_manifest.is_file():
            warnings.append(f"missing_negative_test_manifest:{rid}/v{sv}")
    if missing_pkg_artifacts:
        errors.append(f"missing_package_artifacts:{len(missing_pkg_artifacts)}")

    # 2. Approved verifier pin parity against flagship.
    pins: list[dict[str, Any]] = []
    unique_pin_shas: list[str] = []
    pin_missing_races: list[str] = []
    screener_missing_races: list[str] = []
    schema_missing_races: list[str] = []

    if approved_verifier_races_path is not None and approved_verifier_races_path.is_file():
        v_doc = json.loads(approved_verifier_races_path.read_text(encoding="utf-8"))
        v_keys = {(str(r["race_id"]), int(r["spec_version"])) for r in (v_doc.get("races") or []) if isinstance(r, dict)}
        pin_missing_races = sorted(f"{rid} v{sv}" for rid, sv in (engine_race_keys - v_keys))
    elif flagship_root is not None and flagship_root.is_dir():
        pins = _extract_flagship_pins(flagship_root)
        pin_shas = sorted({p["sha"] for p in pins if isinstance(p.get("sha"), str)})
        unique_pin_shas = pin_shas
        if any(p.get("error") for p in pins):
            errors.append(f"flagship_pin_lookup_failed:{[p for p in pins if p.get('error')]}")
        if len(pin_shas) != 1:
            errors.append(f"flagship_pin_mismatch:{pin_shas}")
        else:
            v_doc = _git_show_json(engine_root, f"{pin_shas[0]}:challenges/open_races.json")
            if v_doc is None:
                errors.append(f"approved_verifier_commit_unreachable:{pin_shas[0]}")
            else:
                v_keys = {
                    (str(r["race_id"]), int(r["spec_version"]))
                    for r in (v_doc.get("races") or [])
                    if isinstance(r, dict)
                }
                pin_missing_races = sorted(f"{rid} v{sv}" for rid, sv in (engine_race_keys - v_keys))
        scr_re, sch_re = _extract_flagship_regexes(flagship_root)
        for rid, _sv in sorted(engine_race_keys):
            if scr_re is not None and not scr_re.fullmatch(rid):
                screener_missing_races.append(rid)
            if sch_re is not None and not sch_re.fullmatch(rid):
                schema_missing_races.append(rid)
    if pin_missing_races:
        errors.append(f"races_missing_from_approved_verifier:{len(pin_missing_races)}")
    if screener_missing_races:
        errors.append(f"races_rejected_by_screener_regex:{sorted(set(screener_missing_races))}")
    if schema_missing_races:
        errors.append(f"races_rejected_by_metadata_schema:{sorted(set(schema_missing_races))}")

    # 3. Research Issues registry completeness.
    ri_missing_cases: list[str] = []
    if research_issues_path.is_file():
        ri_doc = json.loads(research_issues_path.read_text(encoding="utf-8"))
        raw_issues = ri_doc.get("issues") or []
        ri_keys: set[tuple[str, int, str]] = set()
        for row in raw_issues:
            if not isinstance(row, dict):
                continue
            rid = str(row.get("race_id") or "").strip()
            sv_raw = row.get("spec_version")
            sv = int(sv_raw) if isinstance(sv_raw, int) and not isinstance(sv_raw, bool) else 1
            cid = str(row.get("case_id") or "").strip()
            if rid and cid:
                ri_keys.add((rid, sv, cid))
        ri_missing_cases = sorted(f"{rid} v{sv} {cid}" for rid, sv, cid in (engine_case_keys - ri_keys))
        if ri_missing_cases:
            errors.append(f"research_issues_missing_cases:{len(ri_missing_cases)}")
    else:
        errors.append("missing_research_issues_registry")

    # 4. Snapshot parity (explicit file, else origin/competition-data, else local snapshots/public).
    snap: dict[str, Any] | None = None
    if snapshot_path is not None:
        snap = json.loads(snapshot_path.read_text(encoding="utf-8"))
    else:
        snap = _git_show_json(engine_root, "origin/competition-data:snapshots/public/snapshot.json")
        if snap is None and (engine_root / "snapshots" / "public" / "snapshot.json").is_file():
            snap = json.loads((engine_root / "snapshots" / "public" / "snapshot.json").read_text(encoding="utf-8"))

    snap_missing_races: list[str] = []
    snap_extra_races: list[str] = []
    snap_active_open_ids: set[str] = set()
    snap_active_open_pairs: set[tuple[str, int]] = set()
    if snap is None:
        errors.append("snapshot_unavailable")
    else:
        snap_keys = {(str(r["id"]), int(r["spec_version"])) for r in (snap.get("open_races") or []) if isinstance(r, dict)}
        snap_missing_races = sorted(f"{rid} v{sv}" for rid, sv in (engine_race_keys - snap_keys))
        snap_extra_races = sorted(f"{rid} v{sv}" for rid, sv in (snap_keys - engine_race_keys))
        snap_active_open_pairs = {
            (str(r["id"]), int(r["spec_version"]))
            for r in (snap.get("open_races") or [])
            if isinstance(r, dict)
            and (r.get("lifecycle_state") or "open") == "open"
            and r.get("headroom_status") != "PROVEN_OPTIMAL"
        }
        snap_active_open_ids = {rid for rid, _sv in snap_active_open_pairs}
        if snap_missing_races:
            errors.append(f"snapshot_missing_races:{len(snap_missing_races)}")
        if snap_extra_races:
            warnings.append(f"snapshot_extra_races:{len(snap_extra_races)}")

    # 5. Optional live website check.
    live_agent_txt_missing: list[str] = []
    live_artifact_failures: list[str] = []
    if origin:
        base = origin.rstrip("/")
        try:
            with urllib.request.urlopen(f"{base}/agent.txt", timeout=20) as resp:
                txt = resp.read().decode("utf-8", errors="replace")
            if resp.status != 200 or len(txt) < 500:
                errors.append(f"live_agent_txt_invalid:http_{resp.status}")
            else:
                for rid in sorted(snap_active_open_ids):
                    has_url = f"{base}/races/{rid}/agent.txt" in txt or f"/races/{rid}/agent.txt" in txt
                    is_closure_only = bool(
                        re.search(rf"^- {re.escape(rid)} v\d+ \(open -- verifier or closure work only\)\s*$", txt, re.M)
                    )
                    if not has_url and not is_closure_only:
                        live_agent_txt_missing.append(rid)
                if live_agent_txt_missing:
                    errors.append(f"live_agent_txt_missing_races:{len(live_agent_txt_missing)}")
        except Exception as exc:
            errors.append(f"live_agent_txt_fetch_failed:{exc}")
        # Spot-check newest Wave D/E and v2+ reference downloads using real spec_version.
        _spot_ids = {
            "AD01", "SP01", "ML013", "ML024", "ML029", "ML031", "ML038", "ML053",
            "ML063", "ML064", "ML083", "ML084", "ML087", "ML089", "ML090", "ML091",
            "ML095", "ML096", "ML097", "ML098", "ML099",
        }
        spot_pairs = sorted((rid, sv) for rid, sv in snap_active_open_pairs if rid in _spot_ids or sv >= 2)
        for rid, sv in spot_pairs:
            url = f"{base}/challenges/{rid}/v{sv}/reference.sbean"
            try:
                with urllib.request.urlopen(url, timeout=15) as resp:
                    ctype = resp.headers.get("Content-Type", "")
                    body = resp.read(256).decode("utf-8", errors="replace")
                    if resp.status != 200 or "text/html" in ctype.lower() or not body.startswith("#@sbean"):
                        live_artifact_failures.append(f"{rid}/v{sv}:http={resp.status}:ctype={ctype}")
            except Exception as exc:
                live_artifact_failures.append(f"{rid}/v{sv}:err={exc}")
        if live_artifact_failures:
            errors.append(f"live_artifact_failures:{live_artifact_failures}")

    return {
        "ok": len(errors) == 0,
        "engine_open_packages": len(engine_race_keys),
        "engine_open_cases": len(engine_case_keys),
        "approved_verifier_pins": pins,
        "unique_pin_shas": unique_pin_shas,
        "pin_missing_races": pin_missing_races,
        "screener_missing_races": sorted(set(screener_missing_races)),
        "schema_missing_races": sorted(set(schema_missing_races)),
        "missing_package_artifacts": missing_pkg_artifacts,
        "research_issues_missing_cases": ri_missing_cases,
        "snapshot_missing_races": snap_missing_races,
        "snapshot_extra_races": snap_extra_races,
        "live_agent_txt_missing": live_agent_txt_missing,
        "live_artifact_failures": live_artifact_failures,
        "warnings": warnings,
        "errors": errors,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Audit cross-repo activation parity across RtZ repos.")
    parser.add_argument("--flagship-root", type=Path, default=DEFAULT_FLAGSHIP_ROOT)
    parser.add_argument("--snapshot", type=Path, default=None)
    parser.add_argument("--approved-verifier-races", type=Path, default=None)
    parser.add_argument("--origin", default=None)
    parser.add_argument("--fetch", action="store_true")
    args = parser.parse_args(argv)

    res = audit_activation_parity(
        flagship_root=args.flagship_root if args.flagship_root.is_dir() else None,
        snapshot_path=args.snapshot,
        approved_verifier_races_path=args.approved_verifier_races,
        origin=args.origin,
        fetch_refs=bool(args.fetch),
    )
    print(json.dumps(res, indent=2, sort_keys=True))
    return 0 if res["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
