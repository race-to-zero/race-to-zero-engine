# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Authoritative CPU-first capability configuration loader and runtime invariant checker.

Pure Python 3.12+ stdlib. Fails closed on missing, unknown, corrupt, or
contradictory capability entries. Zero network calls, zero GPU commands.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Any, Mapping, Sequence

from challenges.registry.validator import ValidationError, validate_against_schema

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_CAPABILITIES_PATH = REPO_ROOT / "security" / "capabilities.json"
DEFAULT_CAPABILITIES_SCHEMA_PATH = REPO_ROOT / "challenges" / "schemas" / "capabilities.schema.json"
CAPABILITIES_SCHEMA_VERSION = "rtz-capabilities-v1"

CAPABILITY_STATUSES: tuple[str, ...] = (
    "available_locally",
    "available_for_public_contribution",
    "research_only",
    "disabled_by_policy",
    "awaiting_implementation",
    "awaiting_infrastructure",
    "awaiting_explicit_release_authorisation",
)

REQUIRED_CAPABILITIES: tuple[str, ...] = (
    "static_website_launch",
    "cpu_discovery",
    "lean_verification",
    "cpu_proof_reproduction",
    "competitive_submission",
    "competitive_scoring",
    "gpu_benchmarking",
    "optimiser_research",
    "autonomous_optimiser_promotion",
)

POLICY_DISABLED_CAPABILITIES: tuple[str, ...] = (
    "gpu_benchmarking",
    "autonomous_optimiser_promotion",
)

EXPECTED_PUBLIC_NOTICES: Mapping[str, str] = {
    "public_summary": "Race to Zero currently focuses on CPU-based discovery and Lean-verified improvements. No GPU is required.",
    "gpu_notice": "GPU benchmarking is planned for a future release.",
    "rsi_notice": "Discover and compare new optimisers. Production promotion is currently disabled.",
    "cpu_accessibility_tagline": "You don't need a GPU to help make computing faster.",
}


class CapabilityDisabledError(RuntimeError):
    """Raised when a capability is disabled by policy, unavailable, invalid, or contradicted."""


def load_capabilities(path: Path | str | None = None) -> dict[str, Any]:
    """Load and strictly validate ``security/capabilities.json``."""
    target = Path(path) if path is not None else DEFAULT_CAPABILITIES_PATH
    try:
        raw = json.loads(target.read_text(encoding="utf-8"))
    except Exception as exc:
        raise CapabilityDisabledError(f"Failed to load capabilities config {target}: {exc}") from exc
    if not isinstance(raw, dict):
        raise CapabilityDisabledError("Capabilities configuration must be a JSON object.")
    validate_capabilities_doc(raw)
    return raw


def validate_capabilities_doc(doc: Mapping[str, Any]) -> list[str]:
    """Validate a capabilities document against Draft 2020-12 schema and policy invariants.

    Raises ``CapabilityDisabledError`` on any failure; returns ``[]`` when valid.
    """
    if not isinstance(doc, Mapping):
        raise CapabilityDisabledError("Capabilities document must be a mapping.")
    schema = json.loads(DEFAULT_CAPABILITIES_SCHEMA_PATH.read_text(encoding="utf-8"))
    try:
        validate_against_schema(dict(doc), schema)
    except ValidationError as exc:
        raise CapabilityDisabledError(f"Invalid capabilities document: {exc}") from exc

    if doc.get("launch_profile") != "cpu_first_lean":
        raise CapabilityDisabledError(f"Unsupported launch_profile: {doc.get('launch_profile')!r}")
    if doc.get("gpu_required") is not False:
        raise CapabilityDisabledError("CPU-first launch invariant violated: gpu_required must be false.")
    if doc.get("autonomous_production_promotion_allowed") is not False:
        raise CapabilityDisabledError(
            "Safety invariant violated: autonomous_production_promotion_allowed must be false."
        )

    caps = doc.get("capabilities")
    assert isinstance(caps, Mapping)
    for cap_name in REQUIRED_CAPABILITIES:
        if cap_name not in caps:
            raise CapabilityDisabledError(f"Missing required capability entry: {cap_name!r}")
        entry = caps[cap_name]
        if not isinstance(entry, Mapping):
            raise CapabilityDisabledError(f"Capability entry {cap_name!r} must be an object.")
        if type(entry.get("enabled_in_production")) is not bool:
            raise CapabilityDisabledError(f"{cap_name}.enabled_in_production must be boolean.")
        if type(entry.get("available_locally")) is not bool:
            raise CapabilityDisabledError(f"{cap_name}.available_locally must be boolean.")
        if entry.get("status") not in CAPABILITY_STATUSES:
            raise CapabilityDisabledError(f"Invalid status for {cap_name}: {entry.get('status')!r}")

    # Hard CPU-first / disabled-by-policy invariants.
    for disabled_name in POLICY_DISABLED_CAPABILITIES:
        entry = caps[disabled_name]
        if entry["status"] != "disabled_by_policy":
            raise CapabilityDisabledError(
                f"{disabled_name} must have status='disabled_by_policy' (got {entry['status']!r})."
            )
        if entry["enabled_in_production"] is not False:
            raise CapabilityDisabledError(
                f"{disabled_name}.enabled_in_production must be false."
            )
        if entry["available_locally"] is not False:
            raise CapabilityDisabledError(
                f"{disabled_name}.available_locally must be false."
            )

    if caps["optimiser_research"]["enabled_in_production"] is not False:
        raise CapabilityDisabledError("optimiser_research.enabled_in_production must be false.")
    if caps["optimiser_research"]["status"] != "research_only":
        raise CapabilityDisabledError("optimiser_research must have status='research_only'.")

    # Static launch & Stage 2 CPU intake may be enabled ONLY under explicit
    # governance_mode="bootstrap_founder_governed" (or established_decentralised);
    # GPU benchmarking & autonomous optimiser promotion stay unconditionally disabled.
    gov_mode = doc.get("governance_mode")
    if gov_mode not in ("bootstrap_founder_governed", "established_decentralised"):
        for awaiting_name in ("static_website_launch", "competitive_submission", "competitive_scoring"):
            if caps[awaiting_name]["enabled_in_production"] is not False:
                raise CapabilityDisabledError(
                    f"{awaiting_name}.enabled_in_production must remain false prior to release."
                )

    return []


def get_capability(name: str, doc: Mapping[str, Any] | None = None) -> dict[str, Any]:
    """Return a copy of one declared capability entry, failing closed if missing/unknown."""
    if not isinstance(name, str) or not name.strip():
        raise CapabilityDisabledError("Capability name must be a non-empty string.")
    cfg = load_capabilities() if doc is None else doc
    validate_capabilities_doc(cfg)
    caps = cfg["capabilities"]
    if name not in caps:
        raise CapabilityDisabledError(f"Unknown or missing capability: {name!r}")
    return dict(caps[name])


def assert_capability_enabled(
    name: str,
    *,
    context: str = "production",
    doc: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Fail closed unless capability ``name`` is explicitly enabled for ``context``."""
    if context not in ("production", "local"):
        raise CapabilityDisabledError(f"Unsupported capability context: {context!r}")
    entry = get_capability(name, doc=doc)
    status = entry["status"]
    if status == "disabled_by_policy":
        note = entry.get("future_release_note") or entry["summary"]
        raise CapabilityDisabledError(f"capability_disabled_by_policy:{name}: {note}")
    if context == "production":
        if entry["enabled_in_production"] is not True:
            raise CapabilityDisabledError(
                f"capability_not_enabled_in_production:{name}:status={status}"
            )
    else:
        if entry["available_locally"] is not True or status not in (
            "available_locally",
            "available_for_public_contribution",
            "research_only",
        ):
            raise CapabilityDisabledError(
                f"capability_not_available_locally:{name}:status={status}"
            )
    return entry


def assert_runtime_matches_capabilities(
    doc: Mapping[str, Any] | None = None,
    *,
    approval_policy_path: Path | str | None = None,
) -> dict[str, Any]:
    """Verify live runtime flags and ``approval_policy.json`` agree with ``capabilities.json``."""
    cfg = load_capabilities() if doc is None else doc
    validate_capabilities_doc(cfg)
    errors: list[str] = []
    checks: dict[str, bool] = {}

    # 1. GPU dispatch disabled in bench module.
    try:
        from bench import DEFAULT_DISPATCH_ENABLED

        ok_bench = DEFAULT_DISPATCH_ENABLED is False
    except Exception as exc:
        ok_bench = False
        errors.append(f"bench_import_failed:{exc}")
    checks["bench_default_dispatch_disabled"] = ok_bench
    if not ok_bench:
        errors.append("bench_default_dispatch_must_be_false")

    # 2. Autonomous pipeline disabled.
    try:
        from pipeline.flags import AUTONOMOUS_PIPELINE_ENABLED

        ok_pipe = AUTONOMOUS_PIPELINE_ENABLED is False
    except Exception as exc:
        ok_pipe = False
        errors.append(f"pipeline_flags_import_failed:{exc}")
    checks["autonomous_pipeline_disabled"] = ok_pipe
    if not ok_pipe:
        errors.append("autonomous_pipeline_must_be_false")

    # 3. Policy-disabled capability states.
    caps = cfg["capabilities"]
    ok_gpu_cap = (
        caps["gpu_benchmarking"]["status"] == "disabled_by_policy"
        and caps["gpu_benchmarking"]["enabled_in_production"] is False
        and caps["gpu_benchmarking"]["available_locally"] is False
    )
    checks["gpu_benchmarking_disabled_by_policy"] = ok_gpu_cap
    if not ok_gpu_cap:
        errors.append("gpu_benchmarking_must_be_disabled_by_policy")

    ok_promo_cap = (
        caps["autonomous_optimiser_promotion"]["status"] == "disabled_by_policy"
        and caps["autonomous_optimiser_promotion"]["enabled_in_production"] is False
        and caps["autonomous_optimiser_promotion"]["available_locally"] is False
        and cfg["autonomous_production_promotion_allowed"] is False
    )
    checks["autonomous_optimiser_promotion_disabled_by_policy"] = ok_promo_cap
    if not ok_promo_cap:
        errors.append("autonomous_optimiser_promotion_must_be_disabled_by_policy")

    # 4. Cross-check approval_policy.json.
    try:
        from security.approval_policy import (
            assert_approval_policy_matches_capabilities,
            load_approval_policy,
        )

        pol = load_approval_policy(approval_policy_path)
        pol_errors = assert_approval_policy_matches_capabilities(pol, cfg)
        ok_pol = len(pol_errors) == 0
        errors.extend(pol_errors)
    except Exception as exc:
        ok_pol = False
        errors.append(f"approval_policy_consistency_failed:{exc}")
    checks["approval_policy_matches_capabilities"] = ok_pol

    if errors:
        raise CapabilityDisabledError(
            "Runtime/capability consistency check failed: " + "; ".join(errors)
        )

    return {
        "ok": True,
        "schema_version": cfg["schema_version"],
        "launch_profile": cfg["launch_profile"],
        "gpu_required": cfg["gpu_required"],
        "autonomous_production_promotion_allowed": cfg["autonomous_production_promotion_allowed"],
        "checks": checks,
        "errors": [],
    }


def compact_capabilities_summary(doc: Mapping[str, Any] | None = None) -> dict[str, Any]:
    """Return a concise summary suitable for ``rtz status`` output."""
    cfg = load_capabilities() if doc is None else doc
    caps = cfg["capabilities"]
    return {
        "launch_profile": cfg["launch_profile"],
        "gpu_required": cfg["gpu_required"],
        "gpu_benchmarking": caps["gpu_benchmarking"]["status"],
        "autonomous_optimiser_promotion": caps["autonomous_optimiser_promotion"]["status"],
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="python3 -m security.capabilities",
        description="Validate authoritative CPU-first capability configuration against live runtime invariants.",
    )
    parser.add_argument("--check", action="store_true", help="Verify schema, invariants, and runtime consistency.")
    parser.add_argument("--path", default=None, help="Optional path to capabilities JSON file.")
    parser.add_argument("--json", action="store_true", help="Emit JSON output.")
    args = parser.parse_args(argv)

    try:
        cfg = load_capabilities(args.path)
        if args.check:
            report = assert_runtime_matches_capabilities(cfg)
        else:
            report = {
                "ok": True,
                "schema_version": cfg["schema_version"],
                "launch_profile": cfg["launch_profile"],
                "gpu_required": cfg["gpu_required"],
                "autonomous_production_promotion_allowed": cfg["autonomous_production_promotion_allowed"],
                "public_notices": cfg["public_notices"],
                "capabilities": cfg["capabilities"],
            }
    except Exception as exc:
        err_payload = {"ok": False, "error": str(exc)}
        if args.json:
            print(json.dumps(err_payload, indent=2))
        else:
            print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    if args.json:
        print(json.dumps(report, indent=2))
    else:
        print(f"Race to Zero Capabilities — profile={report['launch_profile']} gpu_required={report['gpu_required']}")
        if args.check:
            for key, ok in report["checks"].items():
                print(f"  [{'OK' if ok else 'FAIL'}] {key}")
        else:
            print(f"  {report['public_notices']['public_summary']}")
            for name, entry in report["capabilities"].items():
                print(f"  - {name}: {entry['status']} (prod={entry['enabled_in_production']}, local={entry['available_locally']})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
