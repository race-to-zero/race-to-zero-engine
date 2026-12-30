#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Saturation & verifier-limitation audit gate for open competitive races (#422).

Prevents accidentally promoting or advertising a case whose shipped reference
solution has exhausted the only supported verifier/certificate family as if it
were an unrestricted globally open problem.

Permanent principle:
    "The limitations of our verifier must never be mistaken for the limits of
    computation. When a search space is exhausted, investigate whether we have
    solved the problem or merely exhausted our representation of it."
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Any, Mapping, Sequence

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools.optimality import SEARCH_SPACE_STATUSES, VERIFIER_LIMITED_NOTICE

DEFAULT_SNAPSHOT_PATH = REPO_ROOT / "snapshots" / "public" / "snapshot.json"


def check_no_unmarked_saturated_cases(
    open_races: Sequence[Mapping[str, Any]],
    *,
    saturation_findings: Sequence[Mapping[str, Any]] | None = None,
) -> dict[str, Any]:
    """Validate search_space_status integrity across open races and per-case entries.

    Fails closed (``ok=False``) when:
    - Any race or case declares an invalid ``search_space_status``.
    - Any ``verifier_limited`` or ``potentially_verifier_limited`` race/case is
      improperly labeled ``lifecycle_state`` in ``("optimal", "closed")``.
    - Any ``globally_optimal`` / ``closed`` status lacks ``lower_bound == upper``.
    - A supplied saturation finding shows ``restricted_lower_bound >= incumbent_cost``
      with ``has_unrestricted_verifier=False`` while the case is still advertised
      as ``search_space_status == "open"`` (unmarked verifier exhaustion!).
    """
    errors: list[str] = []
    warnings: list[str] = []
    audited_cases = 0

    race_by_id = {str(r.get("id")): r for r in open_races if isinstance(r, Mapping)}
    for race in open_races:
        if not isinstance(race, Mapping):
            continue
        rid = str(race.get("id", "<unknown>"))
        r_sss = race.get("search_space_status")
        r_life = str(race.get("lifecycle_state", "open"))
        if r_sss is not None and r_sss not in SEARCH_SPACE_STATUSES:
            errors.append(f"{rid}: invalid search_space_status {r_sss!r}")
        if r_sss in ("verifier_limited", "partially_verifier_limited", "potentially_verifier_limited") and r_life in ("optimal", "closed"):
            errors.append(
                f"{rid}: verifier-limited race MUST NOT be marked lifecycle_state={r_life!r}"
            )
        if r_sss in ("globally_optimal", "formally_optimal"):
            lb = race.get("lower_bound")
            agg = race.get("aggregate_incumbent_cost", race.get("baseline_cost"))
            if lb is None or agg is None:
                errors.append(
                    f"{rid}: {r_sss} requires full-space lower_bound ({lb!r}) == upper ({agg!r})"
                )
            elif lb != agg:
                # On genesis main (empty events/ledger.jsonl), case_incumbents hold
                # shipped reference costs while community-solved PROVEN_OPTIMAL races
                # (e.g. ML061/ML062) match formally proved lower bounds via verified
                # community PR incumbents recorded in PROVEN_OPTIMAL_THEOREMS.
                from tools.audit_headroom import PROVEN_OPTIMAL_THEOREMS

                case_incs_map = race.get("case_incumbents")
                spec_ver = int(race.get("spec_version", 1))
                verified_sum = 0
                verified_community_match = (
                    isinstance(case_incs_map, Mapping)
                    and len(case_incs_map) > 0
                    and lb <= agg
                )
                if verified_community_match:
                    for cid, cinfo in sorted(case_incs_map.items()):
                        if not isinstance(cinfo, Mapping):
                            verified_community_match = False
                            break
                        meta = PROVEN_OPTIMAL_THEOREMS.get(str(cid))
                        if (
                            meta is None
                            or int(meta.get("spec_version", 1)) != spec_ver
                            or meta.get("incumbent_cost") is None
                            or type(cinfo.get("cost")) is not int
                            or cinfo.get("lower_bound") != meta["lower_bound"]
                            or cinfo.get("lower_bound_theorem") != meta["theorem"]
                            or int(meta["lower_bound"]) != int(meta["incumbent_cost"])
                        ):
                            verified_community_match = False
                            break
                        verified_sum += min(cinfo["cost"], int(meta["incumbent_cost"]))
                if not (verified_community_match and verified_sum == lb):
                    errors.append(
                        f"{rid}: {r_sss} requires full-space lower_bound ({lb!r}) == upper ({agg!r})"
                    )
        case_incs = race.get("case_incumbents")
        if isinstance(case_incs, Mapping):
            for cid, cinfo in sorted(case_incs.items()):
                if not isinstance(cinfo, Mapping):
                    continue
                audited_cases += 1
                css = cinfo.get("search_space_status")
                if css is not None and css not in SEARCH_SPACE_STATUSES:
                    errors.append(f"{rid}/{cid}: invalid search_space_status {css!r}")
                if css == "verifier_limited":
                    warnings.append(f"{rid}/{cid}: verifier_limited -- {VERIFIER_LIMITED_NOTICE}")
                elif css == "potentially_verifier_limited":
                    warnings.append(
                        f"{rid}/{cid}: potentially_verifier_limited -- verify beyond current certificate family"
                    )

    for finding in saturation_findings or ():
        if not isinstance(finding, Mapping):
            continue
        rid = str(finding.get("race_id", ""))
        cid = str(finding.get("case_id", ""))
        has_unr = bool(finding.get("has_unrestricted_verifier", False))
        r_lb = finding.get("restricted_lower_bound")
        inc = finding.get("incumbent_cost")
        if (
            not has_unr
            and type(r_lb) is int
            and type(inc) is int
            and r_lb >= inc
        ):
            race = race_by_id.get(rid)
            if race is None:
                continue
            cinfo = (race.get("case_incumbents") or {}).get(cid, {})
            css = cinfo.get("search_space_status", "open")
            if css == "open":
                errors.append(
                    f"{rid}/{cid}: unmarked verifier exhaustion "
                    f"(restricted_lower_bound={r_lb} >= incumbent_cost={inc}, no unrestricted verifier)"
                )
            elif css in ("globally_optimal", "formally_optimal", "closed"):
                errors.append(
                    f"{rid}/{cid}: restricted-bound saturation MUST NOT be marked {css!r}"
                )

    return {
        "ok": len(errors) == 0,
        "audited_races": len(open_races),
        "audited_cases": audited_cases,
        "errors": errors,
        "warnings": warnings,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Audit open competitive races for unmarked verifier saturation."
    )
    parser.add_argument("--snapshot", type=Path, default=DEFAULT_SNAPSHOT_PATH)
    parser.add_argument("--findings", type=Path, default=None)
    parser.add_argument("--strict", action="store_true")
    args = parser.parse_args(argv)

    snap = json.loads(args.snapshot.read_text(encoding="utf-8"))
    findings = (
        json.loads(args.findings.read_text(encoding="utf-8"))
        if args.findings is not None and args.findings.is_file()
        else None
    )
    if isinstance(findings, dict):
        findings = findings.get("findings", [])
    report = check_no_unmarked_saturated_cases(
        snap.get("open_races", []),
        saturation_findings=findings,
    )
    print(json.dumps(report, indent=2))
    if not report["ok"]:
        return 1
    if args.strict and report["warnings"]:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
