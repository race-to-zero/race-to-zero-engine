# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Standardized Race to Zero challenge package loader, validator, and offline exporter.

Pure Python standard library (uses ``tomllib``). Strictly separates
``maturity_level`` (0..5) from operational ``activation_status`` and never
creates placeholder ``.sbean`` or ``.lean`` files.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import shutil
import tomllib
from typing import Any

from challenges.contracts import get_race_contract, load_race_contracts
from challenges.registry.validator import (
    DEFAULT_PROBLEMS_PATH,
    DEFAULT_SCHEMAS_DIR,
    load_json_strict,
    load_registry,
    validate_against_schema,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_CHALLENGES_ROOT = Path(__file__).resolve().parent
UPSTREAM_PINS_PATH = REPO_ROOT / "checkers" / "bean" / "upstream_pins.json"
PACKAGE_SCHEMA_PATH = DEFAULT_SCHEMAS_DIR / "challenge-package.schema.json"

MATURITY_LEVELS: dict[int, str] = {
    0: "PROPOSED",
    1: "SPECIFIED",
    2: "EXECUTABLE",
    3: "FORMALISED",
    4: "COMPETITION_READY",
    5: "INDEPENDENTLY_REPRODUCED",
}

_REQUIRED_PACKAGE_FILES = ("README.md", "challenge.toml", "cases.json", "agent.txt")


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def _toml_scalar(value: Any) -> str:
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, int):
        return str(value)
    if isinstance(value, str):
        escaped = (
            value.replace("\\", "\\\\")
            .replace('"', '\\"')
            .replace("\n", "\\n")
            .replace("\r", "\\r")
            .replace("\t", "\\t")
        )
        return f'"{escaped}"'
    if isinstance(value, list):
        return "[" + ", ".join(_toml_scalar(item) for item in value) + "]"
    raise ValueError(f"Unsupported TOML scalar value: {value!r}")


def _render_toml_table(title: str, mapping: dict[str, Any]) -> list[str]:
    lines = [f"[{title}]"]
    for key, val in mapping.items():
        if val is None:
            # TOML has no null literal; encode absent artifact/unit explicitly as ""
            lines.append(f'{key} = ""')
        else:
            lines.append(f"{key} = {_toml_scalar(val)}")
    lines.append("")
    return lines


def _normalize_toml_nulls(data: dict[str, Any]) -> dict[str, Any]:
    """Convert empty-string sentinels in nullable TOML fields back to None."""
    out = json.loads(json.dumps(data))
    cm = out.get("cost_metric")
    if isinstance(cm, dict) and cm.get("unit") == "":
        cm["unit"] = None
    ver = out.get("verification")
    if isinstance(ver, dict) and ver.get("lean_checker_module") == "":
        ver["lean_checker_module"] = None
    art = out.get("artifacts")
    if isinstance(art, dict):
        for k in (
            "reference_spec",
            "baseline_spec",
            "incumbent_ref",
            "contract_lean",
            "checker_lean",
            "tests_manifest",
        ):
            if art.get(k) == "":
                art[k] = None
    return out


def render_challenge_toml(meta: dict[str, Any]) -> str:
    """Render a validated package metadata dict to clean, round-trippable TOML."""
    lines: list[str] = [
        "# Copyright 2026 Race to Zero contributors",
        "# SPDX-License-Identifier: Apache-2.0",
        "# Note: Empty string \"\" encodes null for nullable TOML fields.",
        "",
    ]
    top_keys = (
        "schema_version",
        "race_id",
        "version",
        "title",
        "domain",
        "family",
        "activation_status",
        "maturity_level",
        "maturity_label",
        "target_maturity_level",
        "blockers",
    )
    for k in top_keys:
        if k in meta:
            lines.append(f"{k} = {_toml_scalar(meta[k])}")
    lines.append("")
    for section in (
        "spec",
        "numerical_contract",
        "resource_budgets",
        "submission",
        "cost_metric",
        "verification",
        "benchmark",
        "artifacts",
    ):
        if section in meta:
            lines.extend(_render_toml_table(section, meta[section]))
    text = "\n".join(lines).rstrip() + "\n"
    # Verify round-trip parse cleanly
    tomllib.loads(text)
    return text


def compute_live_maturity(
    pkg_dir: Path,
    *,
    has_spec: bool,
    recorded_checks: dict[str, Any] | None = None,
    activation_status: str = "draft",
    independently_reproduced: bool = False,
) -> tuple[int, str]:
    """Compute evidence-backed maturity level 0..5.

    File presence of ``.sbean`` / ``.lean`` alone never promotes a family past
    Level 1 (SPECIFIED). Levels 2..5 require explicit recorded check evidence
    (either passed via ``recorded_checks`` or loaded from ``evidence_record.json``).
    Level 4 has NO circular requirement that ``activation_status == "open"``.
    """
    if not has_spec and not (pkg_dir / "challenge.toml").is_file():
        return (0, MATURITY_LEVELS[0])

    checks: dict[str, Any] = {}
    if recorded_checks is not None:
        checks = dict(recorded_checks)
    else:
        ev_path = pkg_dir / "evidence_record.json"
        if ev_path.is_file():
            try:
                loaded = load_json_strict(ev_path)
                if isinstance(loaded, dict):
                    raw_checks = loaded.get("recorded_checks", loaded)
                    if isinstance(raw_checks, dict):
                        checks = raw_checks
            except Exception:
                checks = {}

    level = 1  # SPECIFIED
    if (
        checks.get("reference_executed_ok") is True
        and checks.get("baseline_executed_ok") is True
    ):
        level = 2  # EXECUTABLE
        if (
            checks.get("proof_replayed_ok") is True
            and checks.get("axioms_clean") is True
        ):
            level = 3  # FORMALISED
            if checks.get("independent_readiness_reviewed") is True:
                level = 4  # COMPETITION_READY (independent of activation_status!)
                if (
                    independently_reproduced
                    or checks.get("reproduction_receipts_verified") is True
                ):
                    level = 5  # INDEPENDENTLY_REPRODUCED
    return (level, MATURITY_LEVELS[level])


def _load_toml_package(pkg_dir: Path) -> dict[str, Any]:
    toml_path = pkg_dir / "challenge.toml"
    if not toml_path.is_file():
        raise FileNotFoundError(f"challenge.toml not found in {pkg_dir}")
    raw = tomllib.loads(toml_path.read_text(encoding="utf-8"))
    return _normalize_toml_nulls(raw)


def list_challenge_packages(root: Path | None = None) -> list[dict[str, Any]]:
    """List all standardized challenge packages found under ``root``."""
    base = DEFAULT_CHALLENGES_ROOT if root is None else Path(root)
    results: list[dict[str, Any]] = []
    if not base.is_dir():
        return results
    for toml_path in sorted(base.glob("*/*/challenge.toml")):
        pkg_dir = toml_path.parent
        meta = _load_toml_package(pkg_dir)
        live_level, live_label = compute_live_maturity(
            pkg_dir,
            has_spec=True,
            activation_status=meta["activation_status"],
        )
        results.append(
            {
                "race_id": meta["race_id"],
                "version": meta["version"],
                "path": str(pkg_dir),
                "title": meta["title"],
                "domain": meta["domain"],
                "activation_status": meta["activation_status"],
                "declared_maturity_level": meta["maturity_level"],
                "live_maturity_level": live_level,
                "live_maturity_label": live_label,
            }
        )
    return results


def load_challenge_package(
    race_id: str,
    version: str = "v1",
    root: Path | None = None,
) -> dict[str, Any]:
    """Load a standardized challenge package by race_id and version."""
    base = DEFAULT_CHALLENGES_ROOT if root is None else Path(root)
    pkg_dir = base / race_id / version
    if not pkg_dir.is_dir():
        raise FileNotFoundError(f"Challenge package not found: {pkg_dir}")
    meta = _load_toml_package(pkg_dir)
    cases = load_json_strict(pkg_dir / "cases.json")
    agent_txt = (pkg_dir / "agent.txt").read_text(encoding="utf-8")
    readme = (pkg_dir / "README.md").read_text(encoding="utf-8")
    live_level, live_label = compute_live_maturity(
        pkg_dir,
        has_spec=True,
        activation_status=meta["activation_status"],
    )
    return {
        "path": str(pkg_dir),
        "metadata": meta,
        "cases": cases,
        "agent_txt": agent_txt,
        "readme": readme,
        "live_maturity_level": live_level,
        "live_maturity_label": live_label,
    }


def validate_challenge_package(path: Path | str) -> dict[str, Any]:
    """Validate a standardized challenge package directory and any present .sbean files."""
    pkg_dir = Path(path)
    if not pkg_dir.is_dir():
        raise ValueError(f"Challenge package directory not found: {pkg_dir}")

    missing_files = [
        name for name in _REQUIRED_PACKAGE_FILES
        if not (pkg_dir / name).is_file() or (pkg_dir / name).stat().st_size == 0
    ]
    if missing_files:
        raise ValueError(f"{pkg_dir}: missing or empty required files: {missing_files}")

    meta = _load_toml_package(pkg_dir)
    schema = load_json_strict(PACKAGE_SCHEMA_PATH)
    validate_against_schema(meta, schema, path="challenge.toml")

    if meta["maturity_label"] != MATURITY_LEVELS[meta["maturity_level"]]:
        raise ValueError(
            f"{pkg_dir}: maturity_label {meta['maturity_label']!r} does not match level {meta['maturity_level']}"
        )

    cases = load_json_strict(pkg_dir / "cases.json")
    if not isinstance(cases, dict) or cases.get("race_id") != meta["race_id"]:
        raise ValueError(f"{pkg_dir}: cases.json race_id mismatch")
    if not isinstance(cases.get("cases"), list) or not cases["cases"]:
        raise ValueError(f"{pkg_dir}: cases.json must contain a non-empty 'cases' list")

    # Validate core .sbean files strictly when present; report negative fixtures in tests/ separately.
    from checkers.bean.sbean import SBeanError, validate_sbean

    core_sbeans: dict[str, dict[str, Any]] = {}
    for rel in ("reference.sbean", "baseline.sbean"):
        p = pkg_dir / rel
        if p.is_file():
            res = validate_sbean(p.read_bytes())
            core_sbeans[rel] = {"valid": res.valid, "kind": res.kind, "sha256": res.sha256}

    examples_dir = pkg_dir / "examples"
    example_sbeans: dict[str, dict[str, Any]] = {}
    if examples_dir.is_dir():
        for p in sorted(examples_dir.glob("*.sbean")):
            res = validate_sbean(p.read_bytes())
            example_sbeans[p.name] = {"valid": res.valid, "kind": res.kind, "sha256": res.sha256}

    tests_dir = pkg_dir / "tests"
    test_sbeans: dict[str, dict[str, Any]] = {}
    if tests_dir.is_dir():
        for p in sorted(tests_dir.glob("*.sbean")):
            try:
                res = validate_sbean(p.read_bytes())
                test_sbeans[p.name] = {"valid": res.valid, "kind": res.kind, "sha256": res.sha256}
            except SBeanError as exc:
                # Negative fixtures (e.g. compute_bomb.sbean) are expected to fail validation.
                test_sbeans[p.name] = {"valid": False, "error": str(exc)}

    lean_files = sorted(p.name for p in pkg_dir.glob("*.lean") if p.stat().st_size > 0)
    live_level, live_label = compute_live_maturity(
        pkg_dir,
        has_spec=True,
        activation_status=meta["activation_status"],
    )

    return {
        "valid": True,
        "race_id": meta["race_id"],
        "version": meta["version"],
        "activation_status": meta["activation_status"],
        "declared_maturity_level": meta["maturity_level"],
        "live_maturity_level": live_level,
        "live_maturity_label": live_label,
        "core_sbeans": core_sbeans,
        "example_sbeans": example_sbeans,
        "test_sbeans": test_sbeans,
        "lean_files": lean_files,
        "case_count": len(cases["cases"]),
    }


def generate_agent_brief(
    race_id: str,
    version: str = "v1",
    *,
    problems_path: Path = DEFAULT_PROBLEMS_PATH,
) -> str:
    """Generate a self-contained, reviewed agent.txt brief strictly from authoritative data.

    Never embeds public discussion prose, comments, or unreviewed text.
    """
    contract = get_race_contract(race_id)
    reg = load_registry(problems_path)
    fam = next((f for f in reg["families"] if f["id"] == race_id), None)
    if fam is None:
        raise KeyError(f"generate_agent_brief supports catalogue race IDs; unknown {race_id!r}")

    vr = contract["verification_requirements"]
    cm = contract["cost_metric"]
    nc = contract["numerical_contract"]
    limits = contract["resource_limits"]
    kinds = ", ".join(contract["accepted_kinds"])

    lines: list[str] = [
        f"RACE TO ZERO · REVIEWED AGENT BRIEF · {race_id} ({version})",
        "=" * 64,
        f"Title: {contract['title']}",
        f"Domain / Family: {contract['domain']} / {contract['family']}",
        f"Activation status: {contract['activation_status']} (NOT open for ranked submission unless explicitly activated)",
        f"Phase: {contract['phase']}",
        "",
        "INSTRUCTIONS (TRUSTED TEMPLATE — NO EXTERNAL PROSE)",
        "-" * 64,
        "Help speed up every computer on the planet. Take one Race to Zero challenge.",
        "Return one bounded submission matching the accepted kind(s) below.",
        "Never send runnable arbitrary code, shell commands, .olean blobs, or claimed proofs.",
        "Only a formally proved strict reduction in the frozen work metric earns a record.",
        "Empirical timing is measured separately on isolated approved hardware.",
        "",
        "TASK & REQUIRED RESULT",
        "-" * 64,
        f"Task: {fam['task']}",
        f"Required result: {fam['required_result']}",
        f"Accepted submission kinds: {kinds}",
        f"Kind rationale: {contract['accepted_kinds_rationale']}",
        "",
        "BACKWARD / GRADIENT CONTRACT",
        "-" * 64,
        f"requires_backward: {str(contract['requires_backward']).lower()}",
    ]
    if contract["requires_backward"]:
        lines.append("CRITICAL: #@kind cbean submissions for this race MUST include a non-empty bwd_dag.")
        lines.append(f"Required gradients: {', '.join(contract['required_gradients'])}")
    else:
        lines.append("Required gradients: none")
    lines.append(f"Rationale: {contract['backward_rationale']}")

    lines.extend(
        [
            "",
            "FROZEN CASES",
            "-" * 64,
        ]
    )
    for case in fam["cases"]:
        shape_str = ", ".join(f"{k}={v}" for k, v in case["shape"].items())
        lines.append(f"- {case['case_id']}: {shape_str}")

    lines.extend(
        [
            "",
            "NUMERICAL CONTRACT & COST METRIC",
            "-" * 64,
            f"Model: {nc['model']}",
            f"Exact arithmetic: {str(nc['exact_arithmetic']).lower()}",
            f"Error bound: {nc['error_bound']}",
            f"Notes: {nc['notes']}",
            f"Work unit: {cm['unit'] if cm['unit'] is not None else 'null (TIMING ONLY)'}",
            f"Timing only: {str(cm['timing_only']).lower()}",
            f"Direction: {cm['direction']}",
            "",
            "RESOURCE LIMITS",
            "-" * 64,
        ]
    )
    for lk, lv in limits.items():
        lines.append(f"- {lk}: {lv}")

    lines.extend(
        [
            "",
            "VERIFICATION STATUS & UNPROVED OBLIGATIONS",
            "-" * 64,
            f"semantic_verifier_status: {vr['semantic_verifier_status']}",
            f"lean_checker_module: {vr['lean_checker_module'] or 'none'}",
            "Unproved obligations:",
        ]
    )
    for ob in vr["unproved_obligations"]:
        lines.append(f"- {ob}")

    lines.extend(
        [
            "",
            "UNPAID PARTICIPATION NOTICE",
            "-" * 64,
            "Participation is unpaid. You cover your own AI use and any computing costs you choose.",
            "We offer no payment, reimbursement, prizes, equity, tokens or revenue share.",
            "Points have no monetary value. They cannot be sold, transferred or redeemed.",
            "",
        ]
    )
    return "\n".join(lines)


def _build_default_package_metadata(
    race_id: str,
    version: str,
    *,
    contract: dict[str, Any],
    fam: dict[str, Any],
    target_maturity_level: int,
    maturity_level: int,
    artifacts: dict[str, str | None],
    blockers: list[str],
    related_tutorial: str | None = None,
) -> dict[str, Any]:
    spec_obj: dict[str, Any] = {
        "task": fam["task"],
        "required_result": fam["required_result"],
        "contract_ref": f"challenges/contracts/races.json#/races/{race_id}",
        "cases_file": "cases.json",
        "agent_brief_file": "agent.txt",
    }
    if related_tutorial is not None:
        spec_obj["related_tutorial"] = related_tutorial

    return {
        "schema_version": "rtz-challenge-package-v1",
        "race_id": race_id,
        "version": version,
        "title": contract["title"],
        "domain": contract["domain"],
        "family": contract["family"],
        "activation_status": contract["activation_status"],
        "maturity_level": maturity_level,
        "maturity_label": MATURITY_LEVELS[maturity_level],
        "target_maturity_level": target_maturity_level,
        "blockers": blockers,
        "spec": spec_obj,
        "numerical_contract": {
            "model": contract["numerical_contract"]["model"],
            "exact_arithmetic": contract["numerical_contract"]["exact_arithmetic"],
            "error_bound": contract["numerical_contract"]["error_bound"],
            "requires_backward": contract["requires_backward"],
            "required_gradients": list(contract["required_gradients"]),
            "notes": contract["numerical_contract"]["notes"],
        },
        "resource_budgets": dict(contract["resource_limits"]),
        "submission": {
            "accepted_kinds": list(contract["accepted_kinds"]),
            "rationale": contract["accepted_kinds_rationale"],
        },
        "cost_metric": dict(contract["cost_metric"]),
        "verification": {
            "semantic_verifier_status": contract["verification_requirements"]["semantic_verifier_status"],
            "lean_checker_module": contract["verification_requirements"]["lean_checker_module"],
            "unproved_obligations": list(contract["verification_requirements"]["unproved_obligations"]),
        },
        "benchmark": dict(contract["benchmark_requirements"]),
        "artifacts": artifacts,
    }


def init_challenge_scaffold(
    race_id: str,
    out_dir: Path | str,
    *,
    version: str = "v1",
) -> Path:
    """Create a bounded draft challenge package scaffold with ZERO placeholder .sbean/.lean files."""
    contract = get_race_contract(race_id)
    reg = load_registry()
    fam = next((f for f in reg["families"] if f["id"] == race_id), None)
    if fam is None:
        raise KeyError(f"Cannot scaffold non-catalogue ID {race_id!r}")

    pkg_dir = Path(out_dir) / race_id / version
    pkg_dir.mkdir(parents=True, exist_ok=True)

    meta = _build_default_package_metadata(
        race_id,
        version,
        contract=contract,
        fam=fam,
        target_maturity_level=3,
        maturity_level=1,
        artifacts={
            "reference_spec": None,
            "baseline_spec": None,
            "incumbent_ref": None,
            "contract_lean": None,
            "checker_lean": None,
            "tests_manifest": None,
        },
        blockers=list(contract["verification_requirements"]["unproved_obligations"]),
    )
    (pkg_dir / "challenge.toml").write_text(render_challenge_toml(meta), encoding="utf-8")

    cases_doc = {
        "schema_version": "rtz-challenge-cases-v1",
        "race_id": race_id,
        "version": version,
        "activation_status": contract["activation_status"],
        "cases": fam["cases"],
    }
    (pkg_dir / "cases.json").write_text(
        json.dumps(cases_doc, indent=2) + "\n", encoding="utf-8"
    )
    (pkg_dir / "agent.txt").write_text(
        generate_agent_brief(race_id, version=version), encoding="utf-8"
    )
    readme_lines = [
        f"# {race_id} · {contract['title']} ({version})",
        "",
        f"- **Domain / Family:** {contract['domain']} / {contract['family']}",
        f"- **Operational status:** `{contract['activation_status']}`",
        f"- **Scaffold maturity:** `1` (`SPECIFIED`) — live maturity is computed dynamically from verified `.sbean` and `.lean` files.",
        f"- **Cost metric:** `{contract['cost_metric']['unit']}` (`timing_only={contract['cost_metric']['timing_only']}`)",
        "",
        "## Task",
        fam["task"],
        "",
        "## Required Result",
        fam["required_result"],
        "",
        "## Missing Artifacts / Blockers",
    ]
    for ob in contract["verification_requirements"]["unproved_obligations"]:
        readme_lines.append(f"- {ob}")
    readme_lines.append("")
    (pkg_dir / "README.md").write_text("\n".join(readme_lines), encoding="utf-8")
    return pkg_dir


def export_offline_research_package(
    race_id: str,
    out_dir: Path | str,
    *,
    version: str = "v1",
    root: Path | None = None,
) -> dict[str, Any]:
    """Export a self-contained offline research folder with manifest.sha256.

    Includes only public reviewed package metadata, contract, cases, agent brief,
    dependency pins, and any present public .sbean/.lean/example artifacts.
    Never exports private confirmation inputs or secrets.
    """
    base = DEFAULT_CHALLENGES_ROOT if root is None else Path(root)
    pkg_dir = base / race_id / version
    if not pkg_dir.is_dir():
        raise FileNotFoundError(f"Challenge package not found: {pkg_dir}")

    export_dir = Path(out_dir) / f"{race_id}-{version}-research"
    if export_dir.exists():
        shutil.rmtree(export_dir)
    meta_dir = export_dir / "metadata"
    meta_dir.mkdir(parents=True, exist_ok=True)

    # Copy core reviewed metadata
    for fname in ("challenge.toml", "cases.json", "agent.txt"):
        shutil.copy2(pkg_dir / fname, meta_dir / fname)
    shutil.copy2(pkg_dir / "README.md", export_dir / "README.md")

    contract = get_race_contract(race_id)
    (meta_dir / "contract.json").write_text(
        json.dumps(contract, indent=2) + "\n", encoding="utf-8"
    )
    if UPSTREAM_PINS_PATH.is_file():
        shutil.copy2(UPSTREAM_PINS_PATH, meta_dir / "dependency_pins.json")

    # Copy public artifact files if present (never private confirmation data)
    for fname in ("reference.sbean", "baseline.sbean", "contract.lean", "checker.lean"):
        src = pkg_dir / fname
        if src.is_file():
            shutil.copy2(src, export_dir / fname)

    examples_src = pkg_dir / "examples"
    if examples_src.is_dir():
        examples_dst = export_dir / "examples"
        examples_dst.mkdir(parents=True, exist_ok=True)
        for src in sorted(examples_src.iterdir()):
            if src.is_file() and "private" not in src.name.lower() and "secret" not in src.name.lower():
                shutil.copy2(src, examples_dst / src.name)

    tests_manifest = pkg_dir / "tests" / "manifest.json"
    if tests_manifest.is_file():
        (export_dir / "tests").mkdir(parents=True, exist_ok=True)
        shutil.copy2(tests_manifest, export_dir / "tests" / "manifest.json")

    # Emit deterministic manifest.sha256 covering every exported file
    checksums: list[str] = []
    files_map: dict[str, str] = {}
    for p in sorted(export_dir.rglob("*")):
        if p.is_file() and p.name != "manifest.sha256":
            rel = p.relative_to(export_dir).as_posix()
            digest = _sha256_file(p)
            files_map[rel] = digest
            checksums.append(f"{digest}  {rel}")
    manifest_path = export_dir / "manifest.sha256"
    manifest_path.write_text("\n".join(checksums) + "\n", encoding="utf-8")

    return {
        "race_id": race_id,
        "version": version,
        "export_dir": str(export_dir),
        "manifest_path": str(manifest_path),
        "file_count": len(files_map),
        "files": files_map,
    }


__all__ = [
    "DEFAULT_CHALLENGES_ROOT",
    "MATURITY_LEVELS",
    "compute_live_maturity",
    "export_offline_research_package",
    "generate_agent_brief",
    "init_challenge_scaffold",
    "list_challenge_packages",
    "load_challenge_package",
    "render_challenge_toml",
    "validate_challenge_package",
]
