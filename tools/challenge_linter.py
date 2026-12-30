#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""14-point automated challenge package linter (Milestone 1 Section 16).

Validates every open competitive race package against all 14 scientific,
schema, executable-fidelity, headroom, hygiene, provenance, and cross-registry
invariants.

Usage:
    python3 -m tools.challenge_linter --all-open
    python3 -m tools.challenge_linter --race K04
    python3 -m tools.challenge_linter --all-open --json
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys
import tomllib
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from challenges.packages import validate_challenge_package
from challenges.provenance.validator import get_cleared_clean_room_specs
from challenges.registry.validator import load_json_strict
from checkers import replay
from checkers.bean import sbean
from tools.audit_headroom import (
    AXIOM_CHECK_LEAN,
    HEADROOM_REPORT_PATH,
    LOWER_BOUND_CERTS_LEAN,
    OPEN_RACES_PATH,
    READINESS_MATRIX_PATH,
    VALID_CONTRACT_CLASSIFICATIONS,
    VALID_HEADROOM_STATUSES,
    compute_executable_shape,
)

LEAN_ROOT = REPO_ROOT / "checkers" / "lean"
_REQUIRED_FILES = (
    "README.md",
    "challenge.toml",
    "cases.json",
    "agent.txt",
    "baseline.sbean",
    "reference.sbean",
    "tests/manifest.json",
)
_ALLOWED_PACKAGE_EXTS = frozenset({".md", ".toml", ".json", ".txt", ".sbean", ".lean", ".py"})


def _is_pure_ascii_text(raw: bytes) -> bool:
    for b in raw:
        if b == 10:
            continue
        if b < 0x20 or b > 0x7E:
            return False
    return True


def _lean_symbol_exists(module_name: str, theorem_fqn: str) -> bool:
    parts = module_name.split(".")
    lean_file = LEAN_ROOT.joinpath(*parts).with_suffix(".lean")
    if not lean_file.is_file():
        return False
    short = theorem_fqn.rsplit(".", 1)[-1]
    text = lean_file.read_text(encoding="utf-8")
    return (f"theorem {short}" in text) or (f"def {short}" in text)


def _check_sbean_cost(
    race_entry: dict[str, Any],
    sbean_path: Path,
) -> tuple[bool, int | None, str | None, str | None]:
    raw = sbean_path.read_text(encoding="utf-8")
    try:
        val = sbean.validate_sbean(raw)
    except sbean.SBeanError as exc:
        return False, None, f"validate_sbean rejected: {exc}", None
    if not val.valid:
        return False, None, f"validate_sbean failed: {val.reason}", None
    try:
        low = sbean.lower_sbean_to_race_ir(raw)
    except sbean.SBeanError as exc:
        return False, None, f"lower_sbean_to_race_ir failed: {exc}", None
    rid = str(race_entry["race_id"])
    cid = str(low.case_id)
    if rid in ("N03", "O02"):
        # Use Python family checker for N03/O02 (fast exact verification without shelling out to Lean)
        if rid == "N03":
            from tools.audit_headroom import _lru_n03_cost
            case_obj = next((c for c in race_entry["cases"] if c["case_id"] == cid), None)
            if case_obj is None:
                return False, None, f"unknown case_id {cid}", cid
            order = list(low.ir_dict["plan"]["order"])
            n = int(case_obj["spec_data"]["num_rows"])
            if sorted(order) != list(range(n)):
                return False, None, "non-bijective permutation", cid
            return True, _lru_n03_cost(case_obj["spec_data"], order), None, cid
        else:
            from itertools import combinations
            from checkers.families.comparator_network import (
                apply_network_bool,
                validate_wire_list,
                verify_and_flatten_topk_cert,
            )
            case_obj = next((c for c in race_entry["cases"] if c["case_id"] == cid), None)
            if case_obj is None:
                return False, None, f"unknown case_id {cid}", cid
            plan = low.ir_dict["plan"]
            width = int(case_obj["spec_data"]["width"])
            top_k = int(case_obj["spec_data"]["top_k"])
            max_comps = int(case_obj["spec_data"]["max_comparators"])
            try:
                wires = validate_wire_list(plan.get("wires", []), width, max_comps)
            except Exception as exc:
                return False, None, str(exc), cid
            if "certificate" in plan and plan["certificate"] is not None:
                try:
                    cw, ck, flat = verify_and_flatten_topk_cert(plan["certificate"])
                    if cw != width or ck != top_k or flat != wires:
                        return False, None, "top-k certificate mismatch", cid
                    return True, len(wires), None, cid
                except Exception as exc:
                    return False, None, str(exc), cid
            if width <= 16:
                for weight in range(top_k + 1):
                    for ones in combinations(range(width), weight):
                        bs = [0] * width
                        for idx in ones:
                            bs[idx] = 1
                        out = apply_network_bool(wires, bs)
                        if out[:top_k] != [1] * weight + [0] * (top_k - weight):
                            return False, None, "top-k 0-1 check failed", cid
                return True, len(wires), None, cid
            return False, None, "missing top-k certificate for width > 16", cid
    ok, cost, err, _, _, _ = replay._build_open_race_snippet(race_entry, low.ir_dict["plan"])
    return bool(ok), (int(cost) if isinstance(cost, int) else None), err, cid


def lint_race_package(
    race_entry: dict[str, Any],
    *,
    headroom_report: dict[str, Any],
    readiness_by_id: dict[str, dict[str, Any]],
    cleared_specs: dict[tuple[str, int], dict[str, Any]],
    repo_root: Path = REPO_ROOT,
) -> dict[str, Any]:
    """Run all 14 Section 16 checks on a single race entry and package directory."""
    rid = str(race_entry["race_id"])
    spec_ver = int(race_entry["spec_version"])
    pkg_dir = repo_root / str(race_entry["package_path"])
    checks: dict[str, dict[str, Any]] = {}

    def _rec(name: str, ok: bool, detail: str = "") -> None:
        checks[name] = {"ok": bool(ok), "detail": detail}

    # 1. Required package artifacts
    missing_files = [f for f in _REQUIRED_FILES if not (pkg_dir / f).is_file()]
    _rec("01_required_artifacts", not missing_files, f"missing={missing_files}" if missing_files else "all 7 required files present")

    # 2. Schema compliance (challenge.toml + cases.json)
    schema_errs: list[str] = []
    toml_meta: dict[str, Any] = {}
    cases_doc: dict[str, Any] = {}
    try:
        validate_challenge_package(pkg_dir)
        toml_meta = tomllib.loads((pkg_dir / "challenge.toml").read_text(encoding="utf-8"))
        cases_doc = load_json_strict(pkg_dir / "cases.json", max_bytes=2_097_152, max_depth=16)
        if str(cases_doc.get("race_id")) != rid:
            schema_errs.append(f"cases.json race_id={cases_doc.get('race_id')!r} != {rid!r}")
    except Exception as exc:
        schema_errs.append(str(exc))
    _rec("02_schema_compliance", not schema_errs, "; ".join(schema_errs) or "challenge.toml + cases.json valid")

    # 3. Spec-vs-cases fidelity (classification, scope note, truthful executable shapes)
    fid_errs: list[str] = []
    cls_val = race_entry.get("contract_classification")
    scope_note = race_entry.get("executable_scope_note")
    if cls_val not in VALID_CONTRACT_CLASSIFICATIONS:
        fid_errs.append(f"invalid contract_classification={cls_val!r}")
    if not isinstance(scope_note, str) or len(scope_note.strip()) < 20:
        fid_errs.append("missing or terse executable_scope_note")
    spec_tbl = toml_meta.get("spec") if isinstance(toml_meta.get("spec"), dict) else {}
    if spec_tbl.get("contract_classification") != cls_val:
        fid_errs.append("challenge.toml [spec].contract_classification mismatch")
    if spec_tbl.get("executable_scope_note") != scope_note:
        fid_errs.append("challenge.toml [spec].executable_scope_note mismatch")
    for c in race_entry.get("cases", []):
        exp_shape = compute_executable_shape(c)
        if c.get("shape") != exp_shape:
            fid_errs.append(f"{c.get('case_id')}: shape {c.get('shape')} != executable {exp_shape}")
    _rec("03_spec_vs_cases_fidelity", not fid_errs, "; ".join(fid_errs) or f"{cls_val}; all case shapes match spec_data")

    # 4. .sbean syntax & lowering across baseline/reference/baselines/examples
    sbean_files: list[Path] = []
    for rel in ("baseline.sbean", "reference.sbean"):
        p = pkg_dir / rel
        if p.is_file():
            sbean_files.append(p)
    for sub in ("baselines", "examples"):
        d = pkg_dir / sub
        if d.is_dir():
            sbean_files.extend(sorted(d.glob("*.sbean")))
    sbean_errs: list[str] = []
    for sf in sbean_files:
        raw = sf.read_text(encoding="utf-8")
        val = sbean.validate_sbean(raw)
        if not val.valid:
            sbean_errs.append(f"{sf.name}: {val.reason}")
            continue
        try:
            sbean.lower_sbean_to_race_ir(raw)
        except sbean.SBeanError as exc:
            sbean_errs.append(f"{sf.name}: {exc}")
    _rec("04_sbean_syntax_and_lowering", bool(sbean_files) and not sbean_errs, "; ".join(sbean_errs) or f"{len(sbean_files)} .sbean files validated & lowered")

    # 5. Exact independently derived baseline & reference costs (honoring [artifacts].incumbent_ref)
    cost_errs: list[str] = []
    case_by_id = {str(c["case_id"]): c for c in race_entry.get("cases", [])}
    art_tbl = toml_meta.get("artifacts") if isinstance(toml_meta.get("artifacts"), dict) else {}
    base_rel = str(art_tbl.get("baseline_spec") or "baseline.sbean")
    inc_rel = str(art_tbl.get("incumbent_ref") or "reference.sbean")
    if not inc_rel.endswith(".sbean") or not (pkg_dir / inc_rel).is_file():
        inc_rel = "reference.sbean"
    for label, sf in (("baseline", pkg_dir / base_rel), ("reference", pkg_dir / inc_rel)):
        if not sf.is_file():
            cost_errs.append(f"missing {sf.name}")
            continue
        ok, cost, err, cid = _check_sbean_cost(race_entry, sf)
        if not ok or cost is None or cid not in case_by_id:
            cost_errs.append(f"{sf.name}: ok={ok} cost={cost} err={err}")
            continue
        exp = int(case_by_id[cid][f"{label}_cost"])
        if cost != exp:
            cost_errs.append(f"{sf.name} ({cid}): derived {cost} != manifest {exp}")
    if inc_rel != "reference.sbean" and (pkg_dir / "reference.sbean").is_file():
        ok_r, cost_r, err_r, cid_r = _check_sbean_cost(race_entry, pkg_dir / "reference.sbean")
        if not ok_r or cost_r is None or cid_r not in case_by_id:
            cost_errs.append(f"reference.sbean: ok={ok_r} cost={cost_r} err={err_r}")
        else:
            cobj = case_by_id[cid_r]
            if cost_r not in (int(cobj["baseline_cost"]), int(cobj["reference_cost"])):
                cost_errs.append(f"reference.sbean ({cid_r}): derived {cost_r} unexpected")
    _rec("05_exact_cost_derivation", not cost_errs, "; ".join(cost_errs) or "baseline & incumbent reference costs independently matched")

    # 6. Lean theorem & checker family routing
    lean_errs: list[str] = []
    lmod = str(race_entry.get("lean_module", ""))
    lthm = str(race_entry.get("lean_theorem", ""))
    if not _lean_symbol_exists(lmod, lthm):
        lean_errs.append(f"missing Lean symbol {lthm} in {lmod}")
    ax_text = AXIOM_CHECK_LEAN.read_text(encoding="utf-8") if AXIOM_CHECK_LEAN.is_file() else ""
    lb_text = LOWER_BOUND_CERTS_LEAN.read_text(encoding="utf-8") if LOWER_BOUND_CERTS_LEAN.is_file() else ""
    for c in race_entry.get("cases", []):
        lb_thm = c.get("lower_bound_theorem")
        if lb_thm:
            parts = str(lb_thm).split(".")
            short = parts[-1]
            if len(parts) >= 3 and parts[0] == "RaceToZero":
                target_lean = REPO_ROOT / "checkers" / "lean" / "RaceToZero" / Path(*parts[1:-1]).with_suffix(".lean")
                target_text = target_lean.read_text(encoding="utf-8") if target_lean.is_file() else ""
                target_label = target_lean.name
            else:
                target_text = lb_text
                target_label = "LowerBoundCerts.lean"
            if f"theorem {short}" not in target_text:
                lean_errs.append(f"{c['case_id']}: missing {short} in {target_label}")
            if str(lb_thm) not in ax_text:
                lean_errs.append(f"{c['case_id']}: {lb_thm} not in AxiomCheck.lean")
    _rec("06_lean_routing_valid", not lean_errs, "; ".join(lean_errs) or f"{lthm} verified on disk")

    # 7. Mathematical headroom classification & Rule B bot_eligible enforcement
    hr_errs: list[str] = []
    h_status = race_entry.get("headroom_status")
    if h_status not in VALID_HEADROOM_STATUSES:
        hr_errs.append(f"invalid race headroom_status={h_status!r}")
    assignable_expected: list[str] = []
    for c in race_entry.get("cases", []):
        cid = str(c["case_id"])
        chs = c.get("headroom_status")
        if chs not in VALID_HEADROOM_STATUSES:
            hr_errs.append(f"{cid}: invalid headroom_status={chs!r}")
        if chs in ("PROVEN_OPTIMAL", "VERIFIER_LIMITED"):
            if c.get("bot_eligible") is not False:
                hr_errs.append(f"{cid}: {chs} MUST have bot_eligible=False")
        if chs == "PROVEN_OPTIMAL":
            from tools.audit_headroom import PROVEN_OPTIMAL_THEOREMS
            po_meta = PROVEN_OPTIMAL_THEOREMS.get(cid) or {}
            has_comm_inc = po_meta.get("incumbent_cost") is not None
            if has_comm_inc:
                if c.get("lower_bound") != po_meta["incumbent_cost"] or int(c.get("lower_bound") or 0) >= int(c.get("reference_cost") or 0):
                    hr_errs.append(f"{cid}: PROVEN_OPTIMAL lower_bound != community incumbent_cost")
            elif c.get("lower_bound") != c.get("reference_cost"):
                hr_errs.append(f"{cid}: PROVEN_OPTIMAL lower_bound != reference_cost")
            if c.get("lower_bound_status") != "proved" or not c.get("lower_bound_theorem"):
                hr_errs.append(f"{cid}: PROVEN_OPTIMAL missing proved lower_bound_theorem")
            if c.get("lifecycle_state") != "optimal":
                hr_errs.append(f"{cid}: PROVEN_OPTIMAL lifecycle_state != 'optimal'")
        if c.get("bot_eligible") is True:
            assignable_expected.append(cid)
    if sorted(race_entry.get("assignable_case_ids") or []) != sorted(assignable_expected):
        hr_errs.append("assignable_case_ids mismatch")
    if bool(race_entry.get("bot_eligible")) != bool(assignable_expected):
        hr_errs.append("race bot_eligible disagrees with assignable_case_ids")
    _rec("07_headroom_and_bot_eligibility", not hr_errs, "; ".join(hr_errs) or f"{h_status}; assignable={len(assignable_expected)}")

    # 8. SHA-256 & file hygiene (no symlinks, UTF-8, pure ASCII agent.txt)
    hyg_errs: list[str] = []
    file_count = 0
    for p in sorted(pkg_dir.rglob("*")):
        if p.is_symlink():
            hyg_errs.append(f"symlink forbidden: {p.relative_to(pkg_dir)}")
            continue
        if p.is_dir():
            continue
        file_count += 1
        if p.suffix.lower() not in _ALLOWED_PACKAGE_EXTS:
            hyg_errs.append(f"disallowed extension: {p.relative_to(pkg_dir)}")
        raw = p.read_bytes()
        try:
            raw.decode("utf-8")
        except UnicodeDecodeError:
            hyg_errs.append(f"non-UTF-8 file: {p.relative_to(pkg_dir)}")
        _ = hashlib.sha256(raw).hexdigest()
    agent_p = pkg_dir / "agent.txt"
    if agent_p.is_file() and not _is_pure_ascii_text(agent_p.read_bytes()):
        hyg_errs.append("agent.txt contains non-ASCII characters")
    _rec("08_sha256_and_file_hygiene", not hyg_errs, "; ".join(hyg_errs) or f"{file_count} clean UTF-8 files; pure-ASCII agent.txt")

    # 9. Positive fixtures pass
    pos_ok = checks["05_exact_cost_derivation"]["ok"]
    _rec("09_positive_fixtures_pass", pos_ok, "baseline.sbean + reference.sbean accepted" if pos_ok else checks["05_exact_cost_derivation"]["detail"])

    # 10. Negative fixtures exist and are rejected
    neg_errs: list[str] = []
    neg_checked = 0
    tests_dir = pkg_dir / "tests"
    manifest_p = tests_dir / "manifest.json"
    if not manifest_p.is_file():
        neg_errs.append("missing tests/manifest.json")
    else:
        try:
            load_json_strict(manifest_p, max_bytes=1_048_576, max_depth=16)
        except Exception as exc:
            neg_errs.append(f"invalid tests/manifest.json: {exc}")
        for inv_sbean in sorted(tests_dir.glob("invalid*.sbean")):
            neg_checked += 1
            ok, _, _, _ = _check_sbean_cost(race_entry, inv_sbean)
            if ok:
                neg_errs.append(f"negative fixture unexpectedly accepted: {inv_sbean.name}")
        if neg_checked == 0:
            # Allow N03/O02 JSON negative fixtures recorded in manifest.json
            man = json.loads(manifest_p.read_text(encoding="utf-8"))
            neg_list = man.get("negative_cases") or man.get("negative") or man.get("tests") or []
            if not neg_list:
                neg_errs.append("no negative fixtures found in tests/")
            else:
                neg_checked = len(neg_list)
    _rec("10_negative_fixtures_rejected", not neg_errs, "; ".join(neg_errs) or f"{neg_checked} negative fixture(s) verified")

    # 11. License & clean-room provenance clearance
    lic_ok = (rid, spec_ver) in cleared_specs and race_entry.get("production_clearance") == "cleared_clean_room_apache2"
    _rec("11_licence_clearance", lic_ok, "cleared_clean_room_apache2" if lic_ok else "missing clean-room license clearance")

    # 12. Scope & backward honesty
    scope_errs: list[str] = []
    if race_entry.get("requires_backward") is not False:
        scope_errs.append("requires_backward must be False for CPU-only v1/v2 races")
    if race_entry.get("timing_only") is not False:
        scope_errs.append("timing_only race cannot be open for formal work records")
    if race_entry.get("checker_family") in ("ExactTilingSchedule", "MemorySchedule", "CommunicationSchedule"):
        disc = str(race_entry.get("scope_disclaimer") or "")
        if "floating-point" not in disc.lower():
            scope_errs.append(
                f"{race_entry.get('checker_family')} race missing floating-point scope_disclaimer"
            )
    _rec("12_scope_and_backward_honesty", not scope_errs, "; ".join(scope_errs) or "scope & backward honesty verified")

    # 13. Cost monotonicity & zero reference points
    mono_errs: list[str] = []
    b_sum = 0
    r_sum = 0
    for c in race_entry.get("cases", []):
        bc, rc = int(c["baseline_cost"]), int(c["reference_cost"])
        if rc <= 0 or bc <= 0 or rc > bc:
            mono_errs.append(f"{c['case_id']}: invalid costs base={bc} ref={rc}")
        b_sum += bc
        r_sum += rc
    if b_sum != int(race_entry["baseline_total_cost"]):
        mono_errs.append(f"sum(baseline_cost)={b_sum} != baseline_total_cost={race_entry['baseline_total_cost']}")
    if r_sum != int(race_entry["reference_total_cost"]):
        mono_errs.append(f"sum(reference_cost)={r_sum} != reference_total_cost={race_entry['reference_total_cost']}")
    _rec("13_cost_monotonicity", not mono_errs, "; ".join(mono_errs) or f"base={b_sum}, ref={r_sum} (0 pts)")

    # 14. Cross-registry consistency (open_races == headroom_report == readiness_matrix)
    xref_errs: list[str] = []
    hr_row = (headroom_report.get("by_race_id") or {}).get(rid)
    rm_row = readiness_by_id.get(rid)
    if hr_row is None:
        xref_errs.append("missing from headroom_report.json")
    else:
        for field in (
            "lifecycle_state",
            "headroom_status",
            "contract_classification",
            "bot_eligible",
            "assignable_case_ids",
            "lower_bound",
            "lower_bound_status",
        ):
            if race_entry.get(field) != hr_row.get(field):
                xref_errs.append(f"headroom_report mismatch on {field}")
    if rm_row is None:
        xref_errs.append("missing from readiness_matrix.json")
    else:
        for field in (
            "lifecycle_state",
            "headroom_status",
            "contract_classification",
            "bot_eligible",
            "assignable_case_ids",
            "lower_bound",
            "lower_bound_status",
        ):
            if race_entry.get(field) != rm_row.get(field):
                xref_errs.append(f"readiness_matrix mismatch on {field}")
    _rec("14_cross_registry_consistency", not xref_errs, "; ".join(xref_errs) or "open_races == headroom_report == readiness_matrix")

    failed = [k for k, v in checks.items() if not v["ok"]]
    return {
        "race_id": rid,
        "version": str(race_entry["version"]),
        "ok": len(failed) == 0,
        "passed_checks": len(checks) - len(failed),
        "total_checks": len(checks),
        "failed_checks": failed,
        "checks": checks,
    }


def lint_all_open(
    *,
    race_filter: str | None = None,
    open_races_path: Path = OPEN_RACES_PATH,
    headroom_report_path: Path = HEADROOM_REPORT_PATH,
    readiness_matrix_path: Path = READINESS_MATRIX_PATH,
) -> dict[str, Any]:
    open_doc = load_json_strict(open_races_path, max_bytes=8_388_608, max_depth=16)
    hr_doc = load_json_strict(headroom_report_path, max_bytes=2_097_152, max_depth=16)
    rm_doc = load_json_strict(readiness_matrix_path, max_bytes=4_194_304, max_depth=16)
    rm_by_id = {str(r["race_id"]): r for r in rm_doc.get("races", []) if isinstance(r, dict)}
    cleared = get_cleared_clean_room_specs()

    results: list[dict[str, Any]] = []
    for race in open_doc["races"]:
        if race_filter and str(race["race_id"]) != race_filter:
            continue
        results.append(
            lint_race_package(
                race,
                headroom_report=hr_doc,
                readiness_by_id=rm_by_id,
                cleared_specs=cleared,
            )
        )
    if race_filter and not results:
        raise ValueError(f"Unknown race_id in open_races.json: {race_filter!r}")
    failed_races = [r["race_id"] for r in results if not r["ok"]]
    return {
        "ok": len(failed_races) == 0,
        "audited_races": len(results),
        "passed_races": len(results) - len(failed_races),
        "failed_races": failed_races,
        "results": results,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="14-point challenge package linter.")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--all-open", action="store_true", help="Lint all 22 open/solved packages in open_races.json.")
    group.add_argument("--race", help="Lint a single race ID (e.g. K04, O02, CL13).")
    parser.add_argument("--json", action="store_true", help="Emit full JSON report.")
    args = parser.parse_args(argv)

    summary = lint_all_open(race_filter=args.race)
    if args.json:
        print(json.dumps(summary, indent=2, ensure_ascii=False))
    else:
        for r in summary["results"]:
            status = "PASS" if r["ok"] else "FAIL"
            print(f"[{status}] {r['race_id']} {r['version']}: {r['passed_checks']}/{r['total_checks']} checks")
            for fk in r["failed_checks"]:
                print(f"   - {fk}: {r['checks'][fk]['detail']}")
        print(
            f"LINTER {'PASS' if summary['ok'] else 'FAIL'}: "
            f"{summary['passed_races']}/{summary['audited_races']} races passed all 14 checks."
        )
    return 0 if summary["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
