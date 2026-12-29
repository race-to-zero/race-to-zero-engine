#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Staging-ONLY automatic challenge replenishment engine.

Reads `saturation_registry.json` and `equivalence_registry.json`, detects
replenishment triggers (formally closed, search plateau, verifier-limited, or
difficulty-tier shortage), generates harder successor candidates into isolated
`challenges/staged_successors/`, and performs canonical non-duplication checks.

Hard safety invariant:
- NEVER modifies `challenges/open_races.json`, any active `challenges/<ID>/`
  package, `events/ledger.jsonl`, or any public snapshot.
- `auto_activated` is strictly `False`. Human + Lean review gates activation.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
from typing import Any, Mapping

from .challenge_generator import (
    GENERATOR_REGISTRY,
    GeneratedChallengePackage,
    generate_h07_v2_successor,
    write_generated_package,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_STAGING_DIR = REPO_ROOT / "challenges" / "staged_successors"
DEFAULT_SATURATION_PATH = REPO_ROOT / "challenges" / "saturation_registry.json"
DEFAULT_EQUIVALENCE_PATH = REPO_ROOT / "challenges" / "equivalence_registry.json"

_FAMILY_TO_GENERATOR: dict[str, str] = {
    "ArithmeticCircuit": "BilinearArithGenerator",
    "BitwiseCircuit": "BitwiseSynthesisGenerator",
    "MemorySchedule": "MemoryPebblingGenerator",
    "PermutationCache": "PermutationCacheGenerator",
    "TropicalCircuit": "TropicalCircuitGenerator",
    "CommunicationSchedule": "CommScheduleGenerator",
}


def _resolve_generator_name(checker_family: str, alg_submode: str = "") -> str | None:
    if checker_family == "ArithmeticCircuit" and alg_submode == "linear":
        return "LinearTransformGenerator"
    return _FAMILY_TO_GENERATOR.get(checker_family)


def _package_fingerprint(pkg: GeneratedChallengePackage) -> str:
    payload = [
        {"alg_block": pkg.alg_block, "alg_submode": pkg.alg_submode, "spec_data": c.spec_data}
        for c in pkg.cases
    ]
    return hashlib.sha256(
        json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    ).hexdigest()


def _max_case_tier(
    row: Mapping[str, Any],
    cases_map: Mapping[str, Any] | None,
) -> int:
    explicit = row.get("difficulty_tier")
    if isinstance(explicit, int) and explicit > 0:
        return explicit
    if isinstance(cases_map, Mapping):
        tiers: list[int] = []
        for cid in row.get("case_ids") or []:
            c_row = cases_map.get(str(cid))
            if isinstance(c_row, Mapping):
                t = c_row.get("difficulty_tier")
                if isinstance(t, int) and t > 0:
                    tiers.append(t)
        if tiers:
            return max(tiers)
    return 2


def detect_replenishment_triggers(
    saturation_registry: Mapping[str, Any] | None,
    *,
    min_tier1_cases: int = 6,
    min_tier34_cases: int = 12,
) -> list[dict[str, Any]]:
    """Identify closed, plateaued, verifier-limited, or tier-shortage replenishment triggers."""
    triggers: list[dict[str, Any]] = []
    if not isinstance(saturation_registry, Mapping):
        return triggers

    races = saturation_registry.get("races") or saturation_registry.get("by_race_id") or {}
    cases_map = saturation_registry.get("cases") if isinstance(saturation_registry.get("cases"), Mapping) else None
    items = races.values() if isinstance(races, Mapping) else (races if isinstance(races, list) else [])

    for row in items:
        if not isinstance(row, Mapping):
            continue
        rid = str(row.get("race_id") or "").strip().upper()
        if not rid:
            continue
        flags = set(str(f) for f in (row.get("status_flags") or row.get("saturation_flags") or []))
        status = str(row.get("headroom_status") or row.get("status") or "")
        if status:
            flags.add(status)
        checker_family = str(row.get("checker_family") or "ArithmeticCircuit")
        alg_submode = str(row.get("alg_submode") or "")
        base_tier = _max_case_tier(row, cases_map)
        spec_ver = int(row.get("spec_version") or 1)
        if "PROVEN_OPTIMAL" in flags and "OPEN" not in flags:
            triggers.append(
                {
                    "reason": "formally_closed",
                    "race_id": rid,
                    "checker_family": checker_family,
                    "alg_submode": alg_submode,
                    "spec_version": spec_ver,
                    "target_tier": min(5, base_tier + 1),
                }
            )
        elif "VERIFIER_LIMITED" in flags:
            triggers.append(
                {
                    "reason": "verifier_limited",
                    "race_id": rid,
                    "checker_family": checker_family,
                    "alg_submode": alg_submode,
                    "spec_version": spec_ver,
                    "target_tier": min(5, max(base_tier, 3) + 1),
                }
            )
        elif "SEARCH_PLATEAU" in flags:
            triggers.append(
                {
                    "reason": "search_plateau",
                    "race_id": rid,
                    "checker_family": checker_family,
                    "alg_submode": alg_submode,
                    "spec_version": spec_ver,
                    "target_tier": min(5, base_tier + 1),
                }
            )

    tier_dist = (
        (saturation_registry.get("inventory_health") or {}).get("tier_distribution")
        or saturation_registry.get("tier_distribution")
        or {}
    )
    if isinstance(tier_dist, Mapping):
        t1 = int(tier_dist.get("1", tier_dist.get("tier_1", 0)) or 0)
        t34 = int(tier_dist.get("3", tier_dist.get("tier_3", 0)) or 0) + int(
            tier_dist.get("4", tier_dist.get("tier_4", 0)) or 0
        )
        if t1 < min_tier1_cases:
            triggers.append(
                {
                    "reason": "tier_1_shortage",
                    "race_id": "GEN_T1",
                    "checker_family": "BitwiseCircuit",
                    "alg_submode": "total",
                    "spec_version": 0,
                    "target_tier": 1,
                }
            )
        if t34 < min_tier34_cases:
            triggers.append(
                {
                    "reason": "tier_3_4_shortage",
                    "race_id": "GEN_T3",
                    "checker_family": "ArithmeticCircuit",
                    "alg_submode": "arith",
                    "spec_version": 0,
                    "target_tier": 3,
                }
            )
    return triggers


def _collect_existing_fingerprints(
    equivalence_registry: Mapping[str, Any] | None,
) -> set[str]:
    fps: set[str] = set()
    if not isinstance(equivalence_registry, Mapping):
        return fps
    for grp in equivalence_registry.get("equivalence_groups") or []:
        if not isinstance(grp, Mapping):
            continue
        for key in ("fingerprint", "canonical_core_sha256"):
            if grp.get(key):
                fps.add(str(grp[key]))
        for member in grp.get("members") or []:
            if isinstance(member, Mapping):
                for mkey in ("core_sha256", "full_sha256"):
                    if member.get(mkey):
                        fps.add(str(member[mkey]))
    for fp_map_key in ("case_fingerprints", "fingerprints"):
        raw = equivalence_registry.get(fp_map_key)
        if isinstance(raw, Mapping):
            for v in raw.values():
                if isinstance(v, str):
                    fps.add(v)
                elif isinstance(v, Mapping) and v.get("fingerprint"):
                    fps.add(str(v["fingerprint"]))
    return fps


def run_replenishment_staging(
    *,
    saturation_registry: Mapping[str, Any] | None,
    equivalence_registry: Mapping[str, Any] | None = None,
    staging_dir: Path = DEFAULT_STAGING_DIR,
    base_seed: int = 20260700,
    max_staged: int = 6,
) -> dict[str, Any]:
    """Generate staged successor candidates ONLY into `staging_dir` (never activates)."""
    triggers = detect_replenishment_triggers(saturation_registry)
    known_fps = _collect_existing_fingerprints(equivalence_registry)
    staged: list[dict[str, Any]] = []
    skipped_duplicates: list[dict[str, Any]] = []
    skipped_unsupported: list[dict[str, Any]] = []

    tier_before: dict[str, int] = {}
    if isinstance(saturation_registry, Mapping):
        raw_td = (
            (saturation_registry.get("inventory_health") or {}).get("tier_distribution")
            or saturation_registry.get("tier_distribution")
            or {}
        )
        if isinstance(raw_td, Mapping):
            tier_before = {str(k): int(v) for k, v in raw_td.items() if isinstance(v, int)}
    uses_tier_prefix = any(k.startswith("tier_") for k in tier_before)
    tier_projected = dict(tier_before)

    for idx, trig in enumerate(triggers):
        if len(staged) + len(skipped_duplicates) >= max(0, int(max_staged)):
            break
        rid = str(trig["race_id"])
        next_ver = int(trig.get("spec_version") or 0) + 1
        target_tier = int(trig.get("target_tier") or 3)
        seed = base_seed + idx * 101
        checker_family = str(trig.get("checker_family") or "")
        alg_submode = str(trig.get("alg_submode") or "")

        if rid == "H07" and next_ver == 2:
            pkg = generate_h07_v2_successor(seed=seed)
        else:
            gen_name = _resolve_generator_name(checker_family, alg_submode)
            if gen_name is None:
                skipped_unsupported.append(
                    {
                        "race_id": rid,
                        "spec_version": next_ver,
                        "trigger_reason": trig["reason"],
                        "checker_family": checker_family,
                        "reason": f"no_generator_registered_for_{checker_family}",
                    }
                )
                continue
            gen_fn = GENERATOR_REGISTRY[gen_name]
            out_rid = rid if rid.startswith("GEN_") else f"{rid}"
            extra_kwargs: dict[str, Any] = {}
            if gen_name == "BilinearArithGenerator":
                extra_kwargs["mode"] = "matmul_tensor"
                extra_kwargs["randomize_blocks"] = True
            pkg = gen_fn(
                race_id=out_rid,
                spec_version=next_ver,
                seed=seed,
                difficulty_tier=target_tier,
                title=f"Staged successor for {rid} v{next_ver} ({trig['reason']})",
                **extra_kwargs,
            )

        fp = _package_fingerprint(pkg)
        if fp in known_fps:
            skipped_duplicates.append({"race_id": pkg.race_id, "spec_version": pkg.spec_version, "fingerprint": fp})
            continue
        known_fps.add(fp)

        pkg_dir = staging_dir / pkg.race_id / f"v{pkg.spec_version}"
        write_generated_package(pkg, pkg_dir)
        staged.append(
            {
                "race_id": pkg.race_id,
                "spec_version": pkg.spec_version,
                "trigger_reason": trig["reason"],
                "checker_family": checker_family,
                "generator_id": pkg.generator_id,
                "generator_digest": pkg.generator_digest,
                "fingerprint": fp,
                "difficulty_tier": pkg.difficulty_tier,
                "case_count": len(pkg.cases),
                "staged_path": str(pkg_dir),
                "auto_activated": False,
            }
        )
        tkey = f"tier_{pkg.difficulty_tier}" if uses_tier_prefix else str(pkg.difficulty_tier)
        tier_projected[tkey] = tier_projected.get(tkey, 0) + len(pkg.cases)

    report = {
        "schema_version": "rtz-replenishment-report-v1",
        "auto_activated": False,
        "staging_dir": str(staging_dir),
        "trigger_count": len(triggers),
        "staged_count": len(staged),
        "skipped_duplicate_count": len(skipped_duplicates),
        "skipped_unsupported_count": len(skipped_unsupported),
        "tier_balance_before": tier_before,
        "tier_balance_projected": tier_projected,
        "staged": staged,
        "skipped_duplicates": skipped_duplicates,
        "skipped_unsupported": skipped_unsupported,
    }
    staging_dir.mkdir(parents=True, exist_ok=True)
    (staging_dir / "replenishment_report.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8"
    )
    return report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Staging-ONLY automatic challenge replenishment (never activates races)."
    )
    parser.add_argument(
        "--stage",
        action="store_true",
        help="Generate successor candidates strictly into --staging-dir.",
    )
    parser.add_argument("--saturation", type=Path, default=DEFAULT_SATURATION_PATH)
    parser.add_argument("--equivalence", type=Path, default=DEFAULT_EQUIVALENCE_PATH)
    parser.add_argument("--staging-dir", type=Path, default=DEFAULT_STAGING_DIR)
    parser.add_argument("--base-seed", type=int, default=20260700)
    parser.add_argument("--max-staged", type=int, default=8)
    args = parser.parse_args(argv)

    sat = json.loads(args.saturation.read_text(encoding="utf-8")) if args.saturation.is_file() else {}
    eq = json.loads(args.equivalence.read_text(encoding="utf-8")) if args.equivalence.is_file() else {}

    if not args.stage:
        triggers = detect_replenishment_triggers(sat)
        print(
            json.dumps(
                {
                    "schema_version": "rtz-replenishment-dry-run-v1",
                    "auto_activated": False,
                    "trigger_count": len(triggers),
                    "triggers": triggers,
                },
                indent=2,
            )
        )
        return 0

    report = run_replenishment_staging(
        saturation_registry=sat,
        equivalence_registry=eq,
        staging_dir=args.staging_dir,
        base_seed=args.base_seed,
        max_staged=args.max_staged,
    )
    print(
        json.dumps(
            {
                "auto_activated": report["auto_activated"],
                "trigger_count": report["trigger_count"],
                "staged_count": report["staged_count"],
                "skipped_duplicate_count": report["skipped_duplicate_count"],
                "skipped_unsupported_count": report["skipped_unsupported_count"],
                "report_path": str(args.staging_dir / "replenishment_report.json"),
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
