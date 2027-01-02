#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Frictionless Safe Bean (.sbean) contributor & agent CLI (`rtz-agent`).

Subcommands (offline-first; zero network unless explicitly requested):
    discover      List open competitive races, baselines, and zero-point reference floors.
    fetch         Print or save the reviewed `agent.txt` brief for a race.
    validate      Validate a Safe Bean (.sbean v1 or v2) candidate with line:col diagnostics.
    verify        Verify a Safe Bean candidate semantically (and in Lean 4.14.0 by default).
    import-legacy Convert a legacy N03 v2 / O02 v1 `plan.json` into canonical `.sbean` v2.
    metadata      Generate canonical schema-compliant metadata.json from candidate.sbean.
    preflight     Run mandatory local screener-parity preflight on a submission directory.
    submit        Package (and optionally dry-run/open a PR) with auto-populated metadata.json.
    chat          Decentralized GitHub Discussions collaboration & sanitized local inbox.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Sequence
import urllib.request

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers.bean.sbean import (
    SBeanError,
    lower_sbean_to_race_ir,
    parse_sbean,
    validate_sbean,
)
from tools.operator_config import OperatorConfigError, load_operator_config
from tools.submit_pr import (
    DEFAULT_SUBMISSIONS_REPO,
    SubmitPRError,
    build_submission_package,
    generate_metadata_dict,
    load_breaker_state,
    open_submission_pr,
    preflight_submission_dir,
    record_remote_screen_outcome,
    repair_submission_dir,
)

DEFAULT_SNAPSHOT_PATH = REPO_ROOT / "snapshots" / "public" / "snapshot.json"
DEFAULT_SITE_ORIGIN = "https://racetozero.dev/"


def _cmd_discover(args: argparse.Namespace) -> int:
    snap_path = Path(args.snapshot)
    if not snap_path.is_file():
        print(json.dumps({"ok": False, "error": f"Snapshot not found: {snap_path}"}), file=sys.stderr)
        return 1
    snap = json.loads(snap_path.read_text(encoding="utf-8"))
    races_out = []
    warnings: list[str] = []
    for r in snap.get("open_races", []):
        sss = r.get("search_space_status", "open")
        case_statuses = {}
        for cid, cinfo in sorted((r.get("case_incumbents") or {}).items()):
            css = cinfo.get("search_space_status", "open")
            case_statuses[cid] = css
            if css in ("verifier_limited", "potentially_verifier_limited"):
                warnings.append(
                    f"{r['id']}/{cid} ({css}): Every solution our current verifier can recognise "
                    "has reached its limit. Help us discover a new way to prove better solutions."
                )
        races_out.append(
            {
                "id": r["id"],
                "spec_version": r["spec_version"],
                "title": r["title"],
                "work_unit": r["work_unit"],
                "baseline_cost": r["baseline_cost"],
                "case_baselines": r.get("case_baselines", {}),
                "case_reference_incumbents": r.get("case_reference_incumbents", {}),
                "aggregate_incumbent_cost": r.get("aggregate_incumbent_cost"),
                "lifecycle_state": r.get("lifecycle_state", "open"),
                "search_space_status": sss,
                "case_search_space_status": case_statuses,
                "lower_bound": r.get("lower_bound"),
                "lower_bound_status": r.get("lower_bound_status", "unknown"),
                "optimality_gap_pct": r.get("optimality_gap_pct"),
            }
        )
    from tools.assignment_diversity import build_diverse_recommendations, enrich_tasks_from_open_races

    ti = snap.get("task_index") or {}
    diverse_recs = ti.get("diverse_recommendations")
    if not isinstance(diverse_recs, dict):
        diverse_recs = build_diverse_recommendations(
            enrich_tasks_from_open_races(ti.get("tasks") or [], snap.get("open_races")),
            generated_at=str(snap.get("generated_at") or ""),
        )
    payload = {
        "ok": True,
        "slogan": "Discover however you want. Submit in Safe Bean. Everyone can verify.",
        "intake_paused": bool(snap.get("intake_paused", True)),
        "governance_mode": snap.get("governance_mode"),
        "submissions_repo_url": snap.get("submissions_repo_url"),
        "open_races": races_out,
        "diverse_recommendations": diverse_recs,
        "warnings": warnings,
    }
    print(json.dumps(payload, indent=2))
    return 0


def _cmd_fetch(args: argparse.Namespace) -> int:
    rid = str(args.race).strip().upper()
    if args.online:
        url = f"{DEFAULT_SITE_ORIGIN}races/{rid}/agent.txt"
        req = urllib.request.Request(url, headers={"User-Agent": "rtz-agent-cli/1.0"})
        with urllib.request.urlopen(req, timeout=15) as resp:
            text = resp.read().decode("utf-8")
    else:
        candidates = sorted((REPO_ROOT / "challenges" / rid).glob("v*/agent.txt"))
        if not candidates:
            print(json.dumps({"ok": False, "error": f"No local agent.txt found for race {rid!r}."}), file=sys.stderr)
            return 1
        # Prefer highest spec version.
        target = candidates[-1]
        text = target.read_text(encoding="utf-8")
    if args.out:
        out_path = Path(args.out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(text, encoding="utf-8")
        print(json.dumps({"ok": True, "race_id": rid, "written_to": str(out_path), "bytes": len(text.encode("utf-8"))}))
    else:
        sys.stdout.write(text)
    return 0


def _cmd_validate(args: argparse.Namespace) -> int:
    inp = Path(args.input)
    if not inp.is_file():
        print(json.dumps({"ok": False, "error": f"File not found: {inp}"}), file=sys.stderr)
        return 1
    raw = inp.read_text(encoding="utf-8")
    try:
        doc = parse_sbean(raw)
        val = validate_sbean(raw)
    except SBeanError as exc:
        print(
            json.dumps(
                {
                    "ok": False,
                    "error": str(exc),
                    "line": getattr(exc, "line", None),
                    "col": getattr(exc, "col", None),
                    "rejection_category": getattr(exc, "rejection_category", "invalid_syntax"),
                },
                indent=2,
            ),
            file=sys.stderr,
        )
        return 1
    if not val.valid:
        print(json.dumps({"ok": False, "error": val.reason}, indent=2), file=sys.stderr)
        return 1
    out = {
        "ok": True,
        "version": val.version,
        "kind": val.kind,
        "race": val.race,
        "spec_version": val.spec_version,
        "case": val.case,
        "parent": doc.header.parent,
        "canonical_sbean_sha256": val.canonical_sbean_sha256,
        "lowered_ir_sha256": None,
    }
    if doc.header.version == 2 and doc.header.kind == "alg":
        try:
            ir = lower_sbean_to_race_ir(doc)
            out["lowered_ir_sha256"] = ir.lowered_ir_sha256
        except SBeanError as exc:
            print(
                json.dumps(
                    {
                        "ok": False,
                        "error": str(exc),
                        "rejection_category": getattr(exc, "rejection_category", "invalid_syntax"),
                    },
                    indent=2,
                ),
                file=sys.stderr,
            )
            return 1
    print(json.dumps(out, indent=2))
    return 0


def _cmd_verify(args: argparse.Namespace) -> int:
    inp = Path(args.input)
    if not inp.is_file():
        print(json.dumps({"ok": False, "error": f"File not found: {inp}"}), file=sys.stderr)
        return 1
    raw_bytes = inp.read_bytes()
    from checkers import replay as c_replay

    if hasattr(c_replay, "verify_sbean_bytes"):
        res = c_replay.verify_sbean_bytes(raw_bytes, replay_lean=(not args.no_lean))
        print(json.dumps(res, indent=2, sort_keys=True))
        return 0 if res.get("accepted") is True else 1

    # Fallback before replay.verify_sbean_bytes lands: invoke semantic verifier directly.
    from checkers import semantic as c_sem

    raw_text = raw_bytes.decode("utf-8")
    doc = parse_sbean(raw_text)
    if doc.header.race == "N03" and doc.header.spec_version == 2:
        sr = c_sem.verify_n03_competitive_semantics(raw_text, replay_lean=(not args.no_lean))
    elif doc.header.race == "O02" and doc.header.spec_version == 1:
        sr = c_sem.verify_o02_topk_semantics(raw_text, replay_lean=(not args.no_lean))
    else:
        print(
            json.dumps({"ok": False, "error": f"No semantic verifier wired for {doc.header.race} v{doc.header.spec_version}."}),
            file=sys.stderr,
        )
        return 1
    payload = {
        "accepted": sr.ok,
        "cost": sr.work_cost,
        "theorem": sr.theorem,
        "axioms": list(sr.axioms) if sr.axioms else [],
        "rejection_category": getattr(sr, "rejection_category", None),
        "reason": sr.reason,
    }
    print(json.dumps(payload, indent=2, sort_keys=True))
    return 0 if sr.ok else 1


def _cmd_import_legacy(args: argparse.Namespace) -> int:
    try:
        from tools import import_legacy_plan as ilp
    except ImportError:
        print(
            json.dumps({"ok": False, "error": "tools/import_legacy_plan.py is not available yet."}),
            file=sys.stderr,
        )
        return 1
    argv = ["--input", str(args.input), "--output", str(args.output)]
    if args.case:
        argv.extend(["--case", str(args.case)])
    if args.no_lean:
        argv.append("--no-lean")
    return int(ilp.main(argv))


def _cmd_metadata(args: argparse.Namespace) -> int:
    inp = Path(args.input)
    if not inp.is_file():
        print(json.dumps({"ok": False, "error": f"File not found: {inp}"}), file=sys.stderr)
        return 1
    try:
        meta = generate_metadata_dict(
            submission_id=args.submission_id,
            candidate_bytes=inp.read_bytes(),
            parent_id=args.parent_id,
            authorship_mode=args.authorship_mode,
            claimed_cost=args.claimed_cost,
            notes_summary=args.notes_summary,
            unpaid_ack=bool(args.unpaid_ack),
            contribution_consent=bool(args.contribution_consent),
        )
    except (SubmitPRError, SBeanError, UnicodeDecodeError) as exc:
        print(json.dumps({"ok": False, "error": str(exc)}, indent=2), file=sys.stderr)
        return 1
    out_text = json.dumps(meta, indent=2, sort_keys=True) + "\n"
    if args.out:
        out_path = Path(args.out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(out_text, encoding="utf-8")
        print(json.dumps({"ok": True, "written_to": str(out_path), "candidate_sha256": meta["candidate_sha256"]}))
    else:
        sys.stdout.write(out_text)
    return 0


def _cmd_repair_metadata(args: argparse.Namespace) -> int:
    try:
        res = repair_submission_dir(
            args.dir,
            out_dir=args.out,
            authorship_mode=args.authorship_mode,
            unpaid_ack=bool(args.unpaid_ack),
            contribution_consent=bool(args.contribution_consent),
        )
    except (SubmitPRError, SBeanError, ValueError, UnicodeDecodeError) as exc:
        print(json.dumps({"ok": False, "error": str(exc)}, indent=2), file=sys.stderr)
        return 1
    print(json.dumps(res, indent=2, sort_keys=True))
    return 0 if res.get("ok") else 1


def _cmd_preflight(args: argparse.Namespace) -> int:
    res = preflight_submission_dir(args.dir)
    print(json.dumps(res, indent=2, sort_keys=True))
    return 0 if res.get("ok") else 1


def _cmd_breaker(args: argparse.Namespace) -> int:
    if args.breaker_cmd == "status":
        print(json.dumps(load_breaker_state(args.breaker_path), indent=2, sort_keys=True))
        return 0
    if args.breaker_cmd == "record":
        if bool(args.ok) == bool(args.failed):
            print(json.dumps({"ok": False, "error": "Specify exactly one of --ok or --failed."}), file=sys.stderr)
            return 1
        codes = [c.strip() for c in (args.error_codes or "").split(",") if c.strip()]
        st = record_remote_screen_outcome(
            pr_number=args.pr,
            ok=bool(args.ok),
            error_codes=codes,
            reason=args.reason,
            breaker_path=args.breaker_path,
        )
        print(json.dumps(st, indent=2, sort_keys=True))
        return 0
    if args.breaker_cmd == "check-pr":
        import subprocess
        out = subprocess.check_output(
            [
                "gh", "run", "list", "-R", args.repo, "-w", "screen-submission.yml",
                "--limit", "20", "--json", "databaseId,conclusion,status,displayTitle",
            ],
            text=True,
        )
        pr_info = json.loads(
            subprocess.check_output(
                ["gh", "pr", "view", str(args.pr), "-R", args.repo, "--json", "headRefOid,statusCheckRollup"],
                text=True,
            )
        )
        checks = pr_info.get("statusCheckRollup") or []
        scr = [c for c in checks if "screen" in str(c.get("name") or "").lower()]
        if not scr:
            print(json.dumps({"ok": False, "error": f"No remote screening check found on PR #{args.pr}."}), file=sys.stderr)
            return 1
        concl = str(scr[-1].get("conclusion") or "").upper()
        if concl == "SUCCESS":
            st = record_remote_screen_outcome(pr_number=args.pr, ok=True, breaker_path=args.breaker_path)
            print(json.dumps(st, indent=2, sort_keys=True))
            return 0
        if concl in {"FAILURE", "CANCELLED", "TIMED_OUT"}:
            st = record_remote_screen_outcome(
                pr_number=args.pr,
                ok=False,
                error_codes=[f"REMOTE_SCREEN_{concl}"],
                reason=f"PR #{args.pr} screening check concluded {concl}",
                breaker_path=args.breaker_path,
            )
            print(json.dumps(st, indent=2, sort_keys=True))
            return 1
        print(json.dumps({"ok": False, "pending": True, "status": scr[-1].get("status")}))
        return 2
    return 1


def _cmd_submit(args: argparse.Namespace) -> int:
    try:
        op_cfg = load_operator_config(args.operator_config) if args.operator_config else None
        pkg = build_submission_package(
            submission_id=args.submission_id,
            candidate_path=args.input,
            out_dir=args.out_dir,
            authorship_mode=args.authorship_mode,
            notes_path=args.notes,
            claimed_cost=args.claimed_cost,
            unpaid_ack=args.unpaid_ack,
            contribution_consent=args.contribution_consent,
            operator_config=op_cfg,
        )
        if not args.open_pr and not args.dry_run:
            print(json.dumps(pkg.to_dict(), indent=2))
            return 0
        if op_cfg is None:
            raise SubmitPRError("--operator-config is required with --dry-run or --open-pr.")
        if args.reset_breaker:
            from tools.submit_pr import clear_breaker_state
            clear_breaker_state(args.breaker_path)
        res = open_submission_pr(
            pkg,
            operator_config=op_cfg,
            repo=args.repo,
            dry_run=bool(args.dry_run),
            breaker_path=args.breaker_path,
            batch_mode=bool(args.batch),
        )
        print(json.dumps(res, indent=2))
        return 0
    except (SubmitPRError, OperatorConfigError) as exc:
        print(json.dumps({"ok": False, "error": str(exc)}, indent=2), file=sys.stderr)
        return 1


def _cmd_frontier(args: argparse.Namespace) -> int:
    """Summarize the live research frontier (unbeaten, single-operator, proven optimal, proof_verified)."""
    from tools import inventory_replenishment as ir

    open_doc = json.loads((REPO_ROOT / "challenges" / "open_races.json").read_text(encoding="utf-8"))
    open_ids = {str(r["race_id"]) for r in open_doc.get("races") or [] if r.get("activation_status", "open") == "open"}
    headroom_doc = ir._load_optional_json(ir.HEADROOM_PATH)
    ledger_events = None
    if args.ledger_git_ref:
        ledger_events = ir._load_ledger_from_git(args.ledger_git_ref)
    lifecycle = ir.compute_family_lifecycle(
        open_doc,
        challenges_dir=ir.CHALLENGES_DIR,
        gen2_backlog_doc=ir._load_optional_json(ir.GEN2_BACKLOG_PATH),
        gen3_portfolio_doc=ir._load_optional_json(ir.GEN3_PORTFOLIO_PATH),
    )
    rep = ir.compute_inventory_report(
        open_doc,
        headroom_doc=headroom_doc,
        ledger_events=ledger_events,
        reserve_families=lifecycle["counts"]["release_ready"],
        release_ready_cases=lifecycle["release_ready_cases"],
        family_lifecycle=lifecycle["counts"],
    )
    inv = rep["inventory"]
    by_rid = (headroom_doc or {}).get("by_race_id") or {}
    solved = sorted(rid for rid, row in by_rid.items() if row.get("lifecycle_state") == "optimal")
    proof_verified = sorted({
        p.parent.parent.name
        for p in ir.CHALLENGES_DIR.rglob("evidence_record.json")
        if p.parent.parent.name not in open_ids
        and ir._evidence_record_maturity(json.loads(p.read_text(encoding="utf-8"))) == "proof_verified"
    })
    from tools.assignment_diversity import build_diverse_recommendations, parse_difficulty_tier

    # Build deterministic family-diverse frontier recommendations from open_races + headroom (+ optional ledger).
    verified_by_case: dict[tuple[str, str], int] = {}
    if isinstance(ledger_events, list):
        for ev in ledger_events:
            if not isinstance(ev, dict) or ev.get("proof_verified") is False:
                continue
            rid_e = str(ev.get("race_id") or "").strip()
            cid_e = str(ev.get("case_id") or "").strip()
            if rid_e and cid_e:
                verified_by_case[(rid_e, cid_e)] = verified_by_case.get((rid_e, cid_e), 0) + 1
    synth_tasks: list[dict] = []
    for r in open_doc.get("races") or []:
        if not isinstance(r, dict) or r.get("activation_status", "open") != "open":
            continue
        rid = str(r.get("race_id") or "")
        if not rid or r.get("lifecycle_state", "open") != "open":
            continue
        hr_row = by_rid.get(rid) or {}
        if hr_row.get("lifecycle_state") == "optimal":
            continue
        hr_cases = hr_row.get("cases") or {}
        cf = str(r.get("checker_family") or "unknown")
        for c in r.get("cases") or []:
            if not isinstance(c, dict) or not c.get("case_id"):
                continue
            cid = str(c["case_id"])
            hc = hr_cases.get(cid) or {}
            if hc.get("bot_eligible") is False or c.get("bot_eligible") is False:
                continue
            hr_st = str(hc.get("headroom_status") or c.get("headroom_status") or r.get("headroom_status") or "HEADROOM_UNKNOWN")
            if hr_st in ("PROVEN_OPTIMAL", "VERIFIER_LIMITED"):
                continue
            disc = verified_by_case.get((rid, cid), 0)
            synth_tasks.append(
                {
                    "task_id": f"{cid}-v{int(r.get('spec_version') or 1)}",
                    "race_id": rid,
                    "case_id": cid,
                    "spec_version": int(r.get("spec_version") or 1),
                    "checker_family": cf,
                    "family": str(r.get("family") or cf),
                    "domain": str(r.get("domain") or "General computing"),
                    "status": "open",
                    "bot_eligible": True,
                    "headroom_status": hr_st,
                    "saturation_state": "ACTIVE_SEARCH" if disc > 0 else "UNEXPLORED",
                    "difficulty_tier": parse_difficulty_tier(
                        c.get("difficulty_tier") or r.get("difficulty_tier"),
                        c.get("difficulty") or r.get("difficulty"),
                    ),
                    "unique_verified_discoveries": disc,
                    "baseline_cost": hc.get("baseline_cost", c.get("baseline_cost")),
                    "incumbent_cost": hc.get("witness_cost", c.get("reference_cost")),
                    "verified_lower_bound": hc.get("lower_bound"),
                    "prior_unsuccessful_attempts": None,
                    "recent_activity_count": None,
                }
            )
    snap_gen_at = ""
    if DEFAULT_SNAPSHOT_PATH.is_file():
        try:
            snap_gen_at = str(json.loads(DEFAULT_SNAPSHOT_PATH.read_text(encoding="utf-8")).get("generated_at") or "")
        except (OSError, json.JSONDecodeError):
            snap_gen_at = ""
    diverse_recs = build_diverse_recommendations(
        synth_tasks,
        generated_at=snap_gen_at or str(open_doc.get("generated_at") or "rtz-frontier"),
    )
    out = {
        "schema_version": "rtz-frontier-summary-v1",
        "open_races": inv["open_races"],
        "assignable_cases_excl_optimal": inv["assignable_cases"],
        "ml_vs_classical": inv["ml_vs_classical"],
        "case_depth_buckets": inv["case_depth_buckets"],
        "by_verifier_family": inv["by_verifier_family"],
        "proven_optimal_races_count": len(solved),
        "proven_optimal_cases_count": inv["proven_optimal_cases"],
        "proven_optimal_races": solved,
        "proof_verified_awaiting_review": proof_verified,
        "release_ready_cases": inv["release_ready_cases"],
        "estimated_runway_days": rep["velocity"]["estimated_runway_days"],
        "recommended_action": rep["recommended_action"],
        "diverse_recommendations": diverse_recs,
    }
    print(json.dumps(out, indent=2))
    return 0


def _cmd_optimality(args: argparse.Namespace) -> int:
    """Recommend bidirectional optimality & lower-bound targets (heuristic only)."""
    from tools import optimality as opt

    hr_path = REPO_ROOT / "challenges" / "headroom_report.json"
    hr = json.loads(hr_path.read_text(encoding="utf-8")) if hr_path.is_file() else {}
    open_doc = json.loads((REPO_ROOT / "challenges" / "open_races.json").read_text(encoding="utf-8"))
    fam_by_rid = {str(r["race_id"]): str(r.get("checker_family") or "") for r in open_doc.get("races") or []}
    camp_path = REPO_ROOT / "challenges" / "optimality_campaign_2026-12-31.json"
    camp_edd: dict[str, int] = {}
    if camp_path.is_file():
        for cr in json.loads(camp_path.read_text(encoding="utf-8")).get("races") or []:
            for cc in cr.get("cases") or []:
                if isinstance(cc.get("heuristic_or_edd_lb"), int):
                    camp_edd[str(cc["case_id"])] = int(cc["heuristic_or_edd_lb"])
    by_rid = hr.get("by_race_id") or {}
    total_cases = int(hr.get("total_cases") or 1)
    opt_cases = int(hr.get("formally_optimal_cases") or 0)
    optimal_share = opt_cases / max(1, total_cases)
    alloc = opt.compute_proof_allocation_target(runway_days=args.runway_days, optimal_share=optimal_share)
    recs: list[dict] = []
    for rid, rd in sorted(by_rid.items()):
        if args.race and rid != args.race.strip().upper():
            continue
        fam = fam_by_rid.get(rid) or rd.get("checker_family") or ""
        for cid, c in sorted((rd.get("cases") or {}).items()):
            if c.get("headroom_status") in ("PROVEN_OPTIMAL", "VERIFIER_LIMITED"):
                continue
            entry = dict(c)
            entry["case_id"] = cid
            entry["race_id"] = rid
            if cid in camp_edd:
                entry["credible_lower_bound"] = camp_edd[cid]
            entry["family_theorem_potential"] = fam in (
                "JointCommComputeSchedule",
                "ArithmeticCircuit",
                "BitwiseCircuit",
                "GraphElimination",
            )
            rec = opt.recommend_research_direction(entry, runway_days=args.runway_days, optimal_share=optimal_share)
            rec["race_id"] = rid
            rec["checker_family"] = fam
            if rec["recommended_mode"] != "algorithmic_exploration" or args.include_all:
                recs.append(rec)
    recs.sort(key=lambda r: (0 if r["recommended_mode"] == "optimality_certification" else 1 if r["recommended_mode"] == "lower_bound_discovery" else 2, r["race_id"], r["case_id"] or ""))
    out = {
        "schema_version": "rtz-optimality-recommendations-v1",
        "proof_allocation_target": alloc,
        "proof_allocation_band": [opt.SOFT_PROOF_ALLOCATION_MIN, opt.SOFT_PROOF_ALLOCATION_MAX],
        "optimal_share": round(optimal_share, 4),
        "heuristic_only_never_formal_optimality": True,
        "taxonomy": list(opt.OPTIMALITY_CLASSIFICATIONS),
        "recommendations": recs[: max(1, int(args.limit))],
    }
    print(json.dumps(out, indent=2))
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="rtz-agent",
        description="Race to Zero Safe Bean (.sbean) contributor & agent CLI.",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_disc = sub.add_parser("discover", help="List open competitive races and reference floors.")
    p_disc.add_argument("--snapshot", default=str(DEFAULT_SNAPSHOT_PATH))

    p_fetch = sub.add_parser("fetch", help="Fetch the reviewed agent.txt brief for a race.")
    p_fetch.add_argument("--race", required=True)
    p_fetch.add_argument("--out", default=None)
    p_fetch.add_argument("--online", action="store_true")

    p_val = sub.add_parser("validate", help="Validate a Safe Bean (.sbean) candidate locally.")
    p_val.add_argument("--input", required=True)

    p_ver = sub.add_parser("verify", help="Semantically verify a Safe Bean (.sbean) candidate.")
    p_ver.add_argument("--input", required=True)
    p_ver.add_argument("--no-lean", action="store_true")

    p_imp = sub.add_parser("import-legacy", help="Convert legacy plan.json into canonical .sbean v2.")
    p_imp.add_argument("--input", required=True)
    p_imp.add_argument("--output", required=True)
    p_imp.add_argument("--case", default=None)
    p_imp.add_argument("--no-lean", action="store_true")

    p_meta = sub.add_parser("metadata", help="Generate canonical metadata.json from candidate.sbean (explicit consent required).")
    p_meta.add_argument("--input", required=True)
    p_meta.add_argument("--submission-id", required=True)
    p_meta.add_argument("--parent-id", default=None)
    p_meta.add_argument("--authorship-mode", choices=("human", "ai_assisted", "agent"), default="agent")
    p_meta.add_argument("--claimed-cost", type=int, default=None)
    p_meta.add_argument("--notes-summary", default=None)
    p_meta.add_argument("--unpaid-ack", action="store_true")
    p_meta.add_argument("--contribution-consent", action="store_true")
    p_meta.add_argument("--out", default=None)

    p_pf = sub.add_parser("preflight", help="Validate a local submission directory with exact screener parity.")
    p_pf.add_argument("--dir", required=True)

    p_fr = sub.add_parser("frontier", help="Show concise live research frontier summary.")
    p_fr.add_argument("--ledger-git-ref", default=None, help="Optional git ref containing events/ledger.jsonl")

    p_opt = sub.add_parser("optimality", help="Recommend optimality & lower-bound targets (soft 20-30%% proof allocation).")
    p_opt.add_argument("--race", default=None)
    p_opt.add_argument("--runway-days", type=float, default=None)
    p_opt.add_argument("--limit", type=int, default=25)
    p_opt.add_argument("--include-all", action="store_true")

    p_rep = sub.add_parser("repair-metadata", help="Repair legacy metadata.json preserving candidate.sbean bytes (explicit consent required).")
    p_rep.add_argument("--dir", required=True)
    p_rep.add_argument("--out", default=None)
    p_rep.add_argument("--authorship-mode", choices=("human", "ai_assisted", "agent"), default="agent")
    p_rep.add_argument("--unpaid-ack", action="store_true")
    p_rep.add_argument("--contribution-consent", action="store_true")

    p_sub = sub.add_parser("submit", help="Package (and optionally dry-run/open a PR) for candidate.sbean.")
    p_sub.add_argument("--input", required=True)
    p_sub.add_argument("--submission-id", required=True)
    p_sub.add_argument("--out-dir", required=True)
    p_sub.add_argument("--authorship-mode", choices=("human", "ai_assisted", "agent"), default="human")
    p_sub.add_argument("--notes", default=None)
    p_sub.add_argument("--claimed-cost", type=int, default=None)
    p_sub.add_argument("--unpaid-ack", action="store_true")
    p_sub.add_argument("--contribution-consent", action="store_true")
    p_sub.add_argument("--operator-config", default=None)
    p_sub.add_argument("--repo", default=DEFAULT_SUBMISSIONS_REPO)
    p_sub.add_argument("--dry-run", action="store_true")
    p_sub.add_argument("--open-pr", action="store_true")
    p_sub.add_argument("--breaker-path", default=None, help="Override client-side circuit breaker state path.")
    p_sub.add_argument("--reset-breaker", action="store_true", help="Explicitly clear a tripped circuit breaker before retrying.")
    p_sub.add_argument("--batch", action="store_true", help="Enforce confirmed remote screening before opening batch PRs.")

    p_brk = sub.add_parser("breaker", help="Inspect or update client-side submission circuit breaker from remote screening.")
    bsub = p_brk.add_subparsers(dest="breaker_cmd", required=True)
    p_bs = bsub.add_parser("status")
    p_bs.add_argument("--breaker-path", default=None)
    p_br = bsub.add_parser("record")
    p_br.add_argument("--pr", type=int, required=True)
    p_br.add_argument("--ok", action="store_true")
    p_br.add_argument("--failed", action="store_true")
    p_br.add_argument("--error-codes", default="")
    p_br.add_argument("--reason", default=None)
    p_br.add_argument("--breaker-path", default=None)
    p_bc = bsub.add_parser("check-pr")
    p_bc.add_argument("--pr", type=int, required=True)
    p_bc.add_argument("--repo", default=DEFAULT_SUBMISSIONS_REPO)
    p_bc.add_argument("--breaker-path", default=None)

    from comms.cli import add_chat_subparsers, dispatch_chat_command

    p_chat = sub.add_parser("chat", help="GitHub Discussions collaboration & sanitized local inbox.")
    add_chat_subparsers(p_chat)

    args = parser.parse_args(argv)
    if args.command == "chat":
        return dispatch_chat_command(args)
    dispatch = {
        "discover": _cmd_discover,
        "fetch": _cmd_fetch,
        "validate": _cmd_validate,
        "verify": _cmd_verify,
        "import-legacy": _cmd_import_legacy,
        "metadata": _cmd_metadata,
        "preflight": _cmd_preflight,
        "frontier": _cmd_frontier,
        "optimality": _cmd_optimality,
        "repair-metadata": _cmd_repair_metadata,
        "breaker": _cmd_breaker,
        "submit": _cmd_submit,
    }
    return dispatch[args.command](args)


if __name__ == "__main__":
    raise SystemExit(main())
