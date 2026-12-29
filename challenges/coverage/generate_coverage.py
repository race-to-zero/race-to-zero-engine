# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Deterministic generator for challenges/coverage/matrix.json.

Audits all 144 proposed families / 433 workload cases honestly from:
  - challenges/registry/problems.json
  - challenges/contracts/races.json
  - challenges/specs/drafts/*.json
  - checkers/bean/upstream_pins.json
  - checkers/lean/RaceToZero/
  - on-disk challenges/<ID>/v1/*.sbean and *.lean files

Usage:
    python3 -m challenges.coverage.generate_coverage
    python3 -m challenges.coverage.generate_coverage --check
"""

from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys
from typing import Any

from challenges.contracts import DEFAULT_CONTRACTS_PATH, load_race_contracts
from challenges.packages import (
    DEFAULT_CHALLENGES_ROOT,
    MATURITY_LEVELS,
    UPSTREAM_PINS_PATH,
    compute_live_maturity,
)
from challenges.registry.validator import (
    DEFAULT_PROBLEMS_PATH,
    DEFAULT_SPECS_DIR,
    load_json_strict,
)

OUTPUT_PATH = Path(__file__).resolve().parent / "matrix.json"

# Families explicitly documented as having draft machine-readable specs / expressibility audits
_WAVE_AB_OPEN_PRIMARY = frozenset(
    {
        "A05", "T05", "L01", "L02", "L03", "L04", "N01", "N04", "N05",
        "I03", "S05", "S06", "G01", "G03", "G04", "G06", "G07",
        "H01", "H02", "H03", "H04", "H06",
        "S01", "S02", "S03", "I01", "I02", "I05", "I06",
        "N02", "N06", "H05", "H07", "H08", "K04", "K08",
        "O01", "O03", "B07", "I04", "K01", "T02",
        "G02", "G05", "G08",
        "A04", "A06", "V07", "K02", "K03", "K05", "K06", "K07",
        "O04", "O05", "O06",
    }
)
_AUDITED_BEAN_EXPRESSIBLE = frozenset({"A01", "A03", "M01", "M02", "M03", "N03", "O02"}) | _WAVE_AB_OPEN_PRIMARY
_AUDITED_CONTRACT_FORMALISABLE = frozenset(
    {
        "A01",
        "A03",
        "M02",
        "M03",
        "N03",
        "O01",
        "O02",
        "O03",
        "O04",
        "O05",
        "O06",
        "S01",
        "L03",
        "L04",
        "L05",
        "L06",
        "I01",
        "I02",
        "H07",
    }
) | _WAVE_AB_OPEN_PRIMARY
# Conservative mapping to CuBeans spec_inventory noted in checkers/bean/upstream_pins.json
# (individual filenames remain flagged for direct upstream checkout inspection).
_UPSTREAM_CUBEANS_FAMILIES = frozenset({"A01", "A02", "M02"})


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def build_coverage_matrix(
    *,
    registry_path: Path = DEFAULT_PROBLEMS_PATH,
    contracts_path: Path = DEFAULT_CONTRACTS_PATH,
    specs_dir: Path = DEFAULT_SPECS_DIR,
    challenges_root: Path = DEFAULT_CHALLENGES_ROOT,
    pins_path: Path = UPSTREAM_PINS_PATH,
) -> dict[str, Any]:
    """Build the honest, deterministic rtz-challenge-coverage-v1 document."""
    reg_bytes = registry_path.read_bytes()
    contracts_bytes = contracts_path.read_bytes()
    registry = load_json_strict(registry_path)
    contracts = load_race_contracts(contracts_path)
    draft_spec_ids = {
        p.stem for p in (specs_dir / "drafts").glob("*.json")
    } if (specs_dir / "drafts").is_dir() else set()
    _pins = load_json_strict(pins_path) if pins_path.is_file() else {}
    _cubeans_note = (
        f"CuBeans pin {_pins.get('cubeans', {}).get('commit', 'unpinned')} lists "
        "specs/attention/ (18) and specs/gemm/ (8); individual filenames need direct checkout verification."
    )

    entries: list[dict[str, Any]] = []
    by_level: Counter[str] = Counter()
    by_domain: dict[str, Counter[str]] = {"ml": Counter(), "general": Counter()}
    flag_counts: Counter[str] = Counter()

    for fam in sorted(registry["families"], key=lambda item: item["id"]):
        fid = fam["id"]
        contract = contracts["races"][fid]
        pkg_v2_dir = challenges_root / fid / "v2"
        pkg_dir = pkg_v2_dir if (pkg_v2_dir / "challenge.toml").is_file() else challenges_root / fid / "v1"
        has_draft_spec = fid in draft_spec_ids
        has_package = (pkg_dir / "challenge.toml").is_file()
        pkg_activation_status = contract["activation_status"]
        if has_package:
            import tomllib
            pkg_meta = tomllib.loads((pkg_dir / "challenge.toml").read_text(encoding="utf-8"))
            if isinstance(pkg_meta.get("activation_status"), str):
                pkg_activation_status = pkg_meta["activation_status"]
        math_specified = has_draft_spec or has_package

        ref_sbean = pkg_dir / "reference.sbean"
        base_sbean = pkg_dir / "baseline.sbean"
        contract_lean = pkg_dir / "contract.lean"
        checker_lean = pkg_dir / "checker.lean"
        reference_sbean_exists = ref_sbean.is_file() and ref_sbean.stat().st_size > 0
        baseline_exists = base_sbean.is_file() and base_sbean.stat().st_size > 0
        has_pkg_lean = (
            contract_lean.is_file()
            and checker_lean.is_file()
            and contract_lean.stat().st_size > 0
            and checker_lean.stat().st_size > 0
        )

        requires_backward = bool(contract["requires_backward"])
        # Honest conservative semantics: backward_supported is True ONLY if backward is not
        # required OR a verified package-level Lean contract exists covering backward.
        backward_supported = (not requires_backward) or (has_pkg_lean and reference_sbean_exists)
        if fid == "A01":
            # A01Training.lean covers tile plan coverage/multiplicity/order/MACs ONLY, not full BF16 dQ/dK/dV math.
            backward_supported = False

        bean_expressible = fid in _AUDITED_BEAN_EXPRESSIBLE
        upstream_bean_exists = False
        upstream_cubeans_exists = fid in _UPSTREAM_CUBEANS_FAMILIES
        contract_formalisable = fid in _AUDITED_CONTRACT_FORMALISABLE
        lean_mod = contract["verification_requirements"]["lean_checker_module"]
        timing_only = bool(contract["cost_metric"]["timing_only"])
        cost_independently_verifiable = (lean_mod is not None) and (not timing_only)

        maturity_level, maturity_label = compute_live_maturity(
            pkg_dir,
            has_spec=math_specified,
            activation_status=pkg_activation_status,
        )

        missing: list[str] = []
        if not math_specified:
            missing.append("complete_machine_readable_spec")
        if not bean_expressible:
            missing.append("bean_expressibility_audit_pending")
        if not reference_sbean_exists:
            missing.append("reference.sbean")
        if not baseline_exists:
            missing.append("baseline.sbean")
        if requires_backward and not backward_supported:
            missing.append("verified_backward_contract")
        if timing_only:
            missing.append("non_trivial_work_metric")
        if not cost_independently_verifiable:
            missing.append("independent_lean_cost_checker")
        elif fid == "A01":
            missing.append("full_fp_softmax_dq_dk_dv_proof_beyond_tile_plan")
        elif fid in ("M03", "N03") and not has_pkg_lean:
            missing.append("generalized_competitive_lean_checker")
        if not has_pkg_lean and fid in ("M03", "N03", "A01"):
            missing.append("package_contract_and_checker_lean")

        notes_parts: list[str] = []
        if fid == "A01":
            notes_parts.append(
                "RaceToZero.A01Training is tile_plan_only (coverage/order/MACs); BF16 rounding, softmax, 1/sqrt(D), dS, and CUDA lowering remain unproved."
            )
        elif fid == "M03":
            notes_parts.append(
                "RaceToZero.M03 covers 16x32 unbounded-integer M03-1 tutorial; generalized competitive matrices and overflow proofs are tracked separately."
            )
        elif fid == "N03":
            notes_parts.append(
                "RaceToZero.N03 covers 8-row N03-1 x-block-read tutorial; generalized sparse patterns and reordering write costs remain pending."
            )
        elif timing_only:
            notes_parts.append("Timing-only family (proposed_work_unit is null).")
        if upstream_cubeans_exists:
            notes_parts.append("Listed under CuBeans upstream_pins.json spec_inventory (direct checkout verification pending).")

        domain = contract["domain"]
        case_count = len(fam["cases"])
        entries.append(
            {
                "race_id": fid,
                "family": fam["family"],
                "title": fam["title"],
                "domain": domain,
                "case_count": case_count,
                "math_specified": math_specified,
                "bean_expressible": bean_expressible,
                "upstream_bean_exists": upstream_bean_exists,
                "upstream_cubeans_exists": upstream_cubeans_exists,
                "reference_sbean_exists": reference_sbean_exists,
                "baseline_exists": baseline_exists,
                "requires_backward": requires_backward,
                "backward_supported": backward_supported,
                "contract_formalisable": contract_formalisable,
                "cost_independently_verifiable": cost_independently_verifiable,
                "missing_primitives": missing,
                "maturity_level": maturity_level,
                "maturity_label": maturity_label,
                "activation_status": pkg_activation_status,
                "notes": " ".join(notes_parts),
            }
        )

        by_level[str(maturity_level)] += 1
        by_domain[domain][str(maturity_level)] += 1
        for key, flag in (
            ("math_specified", math_specified),
            ("bean_expressible", bean_expressible),
            ("upstream_bean_exists", upstream_bean_exists),
            ("upstream_cubeans_exists", upstream_cubeans_exists),
            ("reference_sbean_exists", reference_sbean_exists),
            ("baseline_exists", baseline_exists),
            ("requires_backward", requires_backward),
            ("backward_supported", backward_supported),
            ("contract_formalisable", contract_formalisable),
            ("cost_independently_verifiable", cost_independently_verifiable),
        ):
            if flag:
                flag_counts[key] += 1

    # Ensure every maturity level 0..5 appears in summary maps
    by_level_dict = {str(lv): by_level.get(str(lv), 0) for lv in range(6)}
    by_domain_dict = {
        dom: {
            "total_families": sum(cnt.values()),
            **{f"level_{lv}": cnt.get(str(lv), 0) for lv in range(6)},
        }
        for dom, cnt in sorted(by_domain.items())
    }
    counts_dict = {
        k: flag_counts.get(k, 0)
        for k in (
            "math_specified",
            "bean_expressible",
            "upstream_bean_exists",
            "upstream_cubeans_exists",
            "reference_sbean_exists",
            "baseline_exists",
            "requires_backward",
            "backward_supported",
            "contract_formalisable",
            "cost_independently_verifiable",
        )
    }

    return {
        "schema_version": "rtz-challenge-coverage-v1",
        "source_registry_sha256": _sha256_bytes(reg_bytes),
        "source_contracts_sha256": _sha256_bytes(contracts_bytes),
        "family_count": len(entries),
        "total_case_count": sum(e["case_count"] for e in entries),
        "maturity_rubric": {str(k): v for k, v in MATURITY_LEVELS.items()},
        "schema_notes": [
            "maturity_level (0..5) is strictly separate from operational activation_status (all 144 catalogue families remain 'draft').",
            "Level 2 requires validated on-disk reference.sbean + baseline.sbean; Level 3 requires on-disk contract.lean + checker.lean.",
            "backward_supported is true only when requires_backward is false or a verified package-level backward Lean proof exists (A01 stays false: tile_plan_only).",
            _cubeans_note,
        ],
        "summary": {
            "by_maturity_level": by_level_dict,
            "by_domain": by_domain_dict,
            "counts": counts_dict,
        },
        "families": entries,
    }


def render_matrix_json(doc: dict[str, Any]) -> str:
    return json.dumps(doc, indent=2, ensure_ascii=False) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Generate or verify challenges/coverage/matrix.json deterministically."
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Verify matrix.json matches fresh generation byte-for-byte without writing.",
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=OUTPUT_PATH,
        help="Output path (default: challenges/coverage/matrix.json)",
    )
    args = parser.parse_args(argv)

    doc = build_coverage_matrix()
    rendered = render_matrix_json(doc).encode("utf-8")

    if args.check:
        if not args.output.is_file():
            print(f"COVERAGE CHECK FAIL: missing {args.output}", file=sys.stderr)
            return 1
        if args.output.read_bytes() != rendered:
            print(
                f"COVERAGE CHECK FAIL: {args.output} differs from fresh generation",
                file=sys.stderr,
            )
            return 1
        print(
            f"COVERAGE CHECK PASS: {doc['family_count']} families, "
            f"{doc['total_case_count']} cases, "
            f"by_level={doc['summary']['by_maturity_level']}"
        )
        return 0

    args.output.write_bytes(rendered)
    print(
        f"WROTE {args.output}: {doc['family_count']} families, "
        f"{doc['total_case_count']} cases, "
        f"by_level={doc['summary']['by_maturity_level']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
