# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0

"""Deterministic exporter producing rtz-snapshot-v1 public and dev-fixture snapshots.

Usage:
    python3 -m tools.export_snapshot

Writes:
    snapshots/public/snapshot.json
    snapshots/public/manifest.sha256        ("<sha256>  snapshot.json")
    snapshots/dev-fixtures/snapshot.json
    snapshots/dev-fixtures/manifest.sha256  ("<sha256>  snapshot.json")

Safety invariants:
- Production snapshot MUST have fixture_mode="production", intake_paused=True,
  0 open races, 144 draft families, 433 cases, 3 tutorials, and empty
  open_races/entries/gpu_timings/corrections/log/contributors/handoffs.
- Dev fixtures are isolated in snapshots/dev-fixtures/ with
  fixture_mode="development_only" and never mixed into production output.
- Registry files are read strictly without mutating them; if both repo registry
  and handoff registry exist, their SHA-256 digests must match identically.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import tempfile
from pathlib import Path
from typing import Any

from tools.handoff import (
    FactKind,
    HandoffRegistryState,
    HandoffSpec,
    HandoffStatus,
    NextCheckAction,
    RemainingQuestion,
    ReplayedFact,
    assess_handoff_status,
)
from tools.scoring import load_events_jsonl, replay_events

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_REPO_REGISTRY = REPO_ROOT / "challenges" / "registry" / "problems.json"
DEFAULT_HANDOFF_REGISTRY = Path("/data/RaceToZero/Race-to-Zero-Problems.json")
DEFAULT_PROD_LEDGER = REPO_ROOT / "events" / "ledger.jsonl"
DEFAULT_DEV_LEDGER = REPO_ROOT / "events" / "dev_fixtures.jsonl"
DEFAULT_PUBLIC_DIR = REPO_ROOT / "snapshots" / "public"
DEFAULT_DEV_DIR = REPO_ROOT / "snapshots" / "dev-fixtures"

DEFAULT_PRODUCTION_GENERATED_AT = "2026-12-28T13:00:00Z"
DEFAULT_DEV_GENERATED_AT = "2026-12-28T11:30:00Z"

SCHEMA_VERSION = "rtz-snapshot-v1"
TUTORIAL_DISPLAY_ORDER = ("demo-spmv", "demo-causal", "demo-ternary")
EMPTY_MERKLE_ROOT_SHA256 = hashlib.sha256(b"").hexdigest()
BENCHMARK_DISCLAIMER = (
    "An authenticated benchmark report proves signature and payload integrity only — "
    "never independent proof that the measurement actually occurred."
)
CHECKPOINT_FORMAT = "c2sp-tlog-checkpoint-v1"
CHECKPOINT_URL = (
    "https://raw.githubusercontent.com/race-to-zero/open-algorithm-agents/main/"
    "transparency/checkpoints/latest.checkpoint"
)
KEYRING_URL = (
    "https://raw.githubusercontent.com/race-to-zero/open-algorithm-agents/main/"
    "transparency/keyring.json"
)
ATTESTATION_VERIFY_CMD = (
    "gh attestation verify snapshots/public/snapshot.json "
    "--repo race-to-zero/open-algorithm-agents"
)
RECONSTRUCT_CMD = "rtz reconstruct --ledger events/ledger.jsonl"

EXACT_TOP_KEYS: frozenset[str] = frozenset(
    {
        "schema_version",
        "fixture_mode",
        "generated_at",
        "intake_paused",
        "intake_status_message",
        "counts",
        "tutorials",
        "families",
        "references",
        "open_races",
        "entries",
        "gpu_timings",
        "corrections",
        "log",
        "contributors",
        "handoffs",
        "transparency",
        "agents",
    }
)

EXACT_AGENTS_KEYS: frozenset[str] = frozenset(
    {
        "active_count",
        "registered_slots",
        "max_active_per_owner",
        "lease_window_minutes",
        "checkin_interval_minutes",
        "active_sessions",
        "roster",
    }
)

EXACT_TRANSPARENCY_KEYS: frozenset[str] = frozenset(
    {
        "algorithm",
        "merkle_scheme",
        "tree_size",
        "merkle_root_sha256",
        "head_event_sha256",
        "checkpoint_format",
        "checkpoint_url",
        "keyring_url",
        "attestation_verify_cmd",
        "reconstruct_cmd",
        "benchmark_disclaimer",
        "signature_status",
    }
)

EXACT_COUNT_KEYS: frozenset[str] = frozenset(
    {
        "open_races",
        "timing_only_races",
        "draft_families",
        "ml_families",
        "general_families",
        "collections",
        "total_cases",
        "tutorials",
    }
)


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _rfc6962_merkle_root(leaves: list[bytes]) -> str:
    """Compute RFC 6962 Merkle Tree Hash (MTH) hex digest via transparency.log."""
    from transparency.log import compute_merkle_root

    return str(compute_merkle_root(leaves))


def _canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def _annotate_dev_entries_with_transparency(
    entries: list[dict[str, Any]],
) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    """Attach RTZ-NNNNNN discovery IDs, hash links, and RFC 6962 Merkle metadata (dev fixtures)."""
    annotated: list[dict[str, Any]] = []
    content_by_entry_id: dict[str, str] = {}
    leaves: list[bytes] = []
    prev_event_sha: str | None = None

    for idx, entry in enumerate(entries):
        item = dict(entry)
        discovery_id = f"RTZ-{idx + 1:06d}"
        parent_id = item.get("parent_id")
        parent_content_sha = (
            content_by_entry_id.get(str(parent_id)) if parent_id is not None else None
        )
        canonical_payload = _canonical_json_bytes(
            {
                "discovery_id": discovery_id,
                "entry_id": item["id"],
                "race_id": item["race_id"],
                "spec_version": item["spec_version"],
                "parent_id": parent_id,
                "parent_content_sha256": parent_content_sha,
                "plan_digest": item["plan_digest"],
                "work_cost": item["work_cost"],
                "decision": item["decision"],
                "recorded_at": item["recorded_at"],
            }
        )
        content_sha = _sha256_bytes(canonical_payload)
        event_sha = _sha256_bytes(
            _canonical_json_bytes(
                {
                    "prev_event_sha256": prev_event_sha,
                    "discovery_id": discovery_id,
                    "content_sha256": content_sha,
                    "merkle_leaf_index": idx,
                }
            )
        )
        item["discovery_id"] = discovery_id
        item["content_sha256"] = content_sha
        item["parent_content_sha256"] = parent_content_sha
        item["prev_event_sha256"] = prev_event_sha
        item["merkle_leaf_index"] = idx
        item["event_sha256"] = event_sha
        annotated.append(item)

        content_by_entry_id[str(item["id"])] = content_sha
        leaves.append(canonical_payload)
        prev_event_sha = event_sha

    transparency_block = {
        "algorithm": "sha256",
        "merkle_scheme": "rfc6962",
        "tree_size": len(leaves),
        "merkle_root_sha256": _rfc6962_merkle_root(leaves),
        "head_event_sha256": prev_event_sha,
        "checkpoint_format": CHECKPOINT_FORMAT,
        "checkpoint_url": CHECKPOINT_URL,
        "keyring_url": KEYRING_URL,
        "attestation_verify_cmd": ATTESTATION_VERIFY_CMD,
        "reconstruct_cmd": RECONSTRUCT_CMD,
        "benchmark_disclaimer": BENCHMARK_DISCLAIMER,
        "signature_status": "development_fixture_unsigned",
    }
    return annotated, transparency_block


def _load_verified_registry(
    repo_registry: Path = DEFAULT_REPO_REGISTRY,
    handoff_registry: Path = DEFAULT_HANDOFF_REGISTRY,
) -> dict[str, Any]:
    if repo_registry.exists() and handoff_registry.exists():
        repo_bytes = repo_registry.read_bytes()
        handoff_bytes = handoff_registry.read_bytes()
        if _sha256_bytes(repo_bytes) != _sha256_bytes(handoff_bytes):
            raise RuntimeError(
                f"Registry mismatch between {repo_registry} and {handoff_registry}"
            )
        return json.loads(repo_bytes.decode("utf-8"))
    if repo_registry.exists():
        return json.loads(repo_registry.read_text(encoding="utf-8"))
    if handoff_registry.exists():
        return json.loads(handoff_registry.read_text(encoding="utf-8"))
    raise FileNotFoundError("Could not find problems.json registry")


def _draft_blockers(fam: dict[str, Any]) -> list[str]:
    blockers: list[str] = []
    if fam.get("proposed_work_unit") is None:
        blockers.append("Timing-only candidate: no integer work metric approved yet")
    else:
        blockers.append("Lean checker soundness proof and instance replay not yet approved")
    blockers.append("Frozen baseline plan, numerical contract, and tolerances pending review")
    if fam.get("phase") == "launch_benchmark":
        blockers.append("Isolated GPU host and two-operator replication sign-off pending")
    else:
        blockers.append("Not yet promoted from backlog into launch suite")
    blockers.append("Two-reviewer release approval pending")
    return blockers


def _build_draft_families(raw_families: list[dict[str, Any]]) -> list[dict[str, Any]]:
    result: list[dict[str, Any]] = []
    for fam in raw_families:
        # Never activate a race by copying any truthy draft flag.
        result.append(
            {
                "id": fam["id"],
                "title": fam["title"],
                "family": fam["family"],
                "phase": fam["phase"],
                "cases": fam["cases"],
                "task": fam["task"],
                "required_result": fam["required_result"],
                "proposed_work_unit": fam["proposed_work_unit"],
                "publication": "draft",
                "record_enabled": False,
                "dispatch_enabled": False,
                "domain": fam["domain"],
                "reference_ids": list(fam.get("reference_ids", [])),
                "status": "draft",
                "blockers": _draft_blockers(fam),
            }
        )
    return result


def _order_tutorials(raw_tutorials: list[dict[str, Any]]) -> list[dict[str, Any]]:
    by_id = {t["id"]: t for t in raw_tutorials}
    ordered: list[dict[str, Any]] = []
    for tid in TUTORIAL_DISPLAY_ORDER:
        if tid in by_id:
            ordered.append(by_id[tid])
    for t in raw_tutorials:
        if t["id"] not in TUTORIAL_DISPLAY_ORDER:
            ordered.append(t)
    return ordered


def _compute_counts(
    families: list[dict[str, Any]],
    tutorials: list[dict[str, Any]],
    open_races: list[dict[str, Any]],
) -> dict[str, int]:
    ml_count = sum(1 for f in families if f.get("domain") == "Machine learning")
    general_count = sum(1 for f in families if f.get("domain") == "General computing")
    collections = {f["family"] for f in families}
    total_cases = sum(len(f.get("cases", [])) for f in families)
    timing_only_count = sum(1 for r in open_races if r.get("status") == "timing_only")
    draft_count = sum(1 for f in families if f.get("publication") == "draft")
    return {
        "open_races": len(open_races),
        "timing_only_races": timing_only_count,
        "draft_families": draft_count,
        "ml_families": ml_count,
        "general_families": general_count,
        "collections": len(collections),
        "total_cases": total_cases,
        "tutorials": len(tutorials),
    }


def _validate_snapshot(snapshot: dict[str, Any], *, expected_mode: str) -> None:
    if set(snapshot.keys()) != EXACT_TOP_KEYS:
        extra = sorted(set(snapshot.keys()) - EXACT_TOP_KEYS)
        missing = sorted(EXACT_TOP_KEYS - set(snapshot.keys()))
        raise RuntimeError(f"Snapshot key mismatch: extra={extra}, missing={missing}")
    if snapshot["schema_version"] != SCHEMA_VERSION:
        raise RuntimeError(f"Invalid schema_version: {snapshot['schema_version']!r}")
    if snapshot["fixture_mode"] != expected_mode:
        raise RuntimeError(
            f"fixture_mode mismatch: expected {expected_mode!r}, got {snapshot['fixture_mode']!r}"
        )
    if set(snapshot["counts"].keys()) != EXACT_COUNT_KEYS:
        raise RuntimeError(f"Snapshot counts key mismatch: {sorted(snapshot['counts'].keys())}")
    if set(snapshot["transparency"].keys()) != EXACT_TRANSPARENCY_KEYS:
        raise RuntimeError(
            f"Snapshot transparency key mismatch: {sorted(snapshot['transparency'].keys())}"
        )
    if set(snapshot["agents"].keys()) != EXACT_AGENTS_KEYS:
        raise RuntimeError(
            f"Snapshot agents key mismatch: {sorted(snapshot['agents'].keys())}"
        )
    if snapshot["intake_paused"] is not True:
        raise RuntimeError("Pilot snapshot must keep intake_paused=True")
    if expected_mode == "production":
        counts = snapshot["counts"]
        if counts["open_races"] != 0 or counts["timing_only_races"] != 0:
            raise RuntimeError("Production snapshot must have 0 open/timing-only races")
        if counts["draft_families"] != 144 or counts["total_cases"] != 433 or counts["tutorials"] != 3:
            raise RuntimeError(f"Unexpected production counts: {counts}")
        if counts["ml_families"] != 100 or counts["general_families"] != 44 or counts["collections"] != 20:
            raise RuntimeError(f"Unexpected production domain/collection counts: {counts}")
        for key in ("open_races", "entries", "gpu_timings", "corrections", "log", "contributors", "handoffs"):
            if snapshot[key] != []:
                raise RuntimeError(f"Production snapshot field {key!r} must be empty []")
        tp = snapshot["transparency"]
        if tp["tree_size"] != 0 or tp["merkle_root_sha256"] != EMPTY_MERKLE_ROOT_SHA256 or tp["head_event_sha256"] is not None:
            raise RuntimeError(f"Production genesis transparency block must be empty: {tp}")
        ag = snapshot["agents"]
        if ag["active_count"] != 0 or ag["registered_slots"] != 0 or ag["active_sessions"] != [] or ag["roster"] != []:
            raise RuntimeError(f"Production agents block must have 0 active/registered slots: {ag}")


def build_production_snapshot(
    *,
    registry: dict[str, Any] | None = None,
    ledger_path: Path = DEFAULT_PROD_LEDGER,
    generated_at: str = DEFAULT_PRODUCTION_GENERATED_AT,
) -> dict[str, Any]:
    reg = registry if registry is not None else _load_verified_registry()
    events = load_events_jsonl(ledger_path) if ledger_path.exists() else []
    if events:
        raise RuntimeError(
            f"Refusing to emit production snapshot from non-empty ledger ({len(events)} events) "
            "before competitive release gates are approved"
        )
    tutorials = _order_tutorials(reg["tutorials"])
    families = _build_draft_families(reg["families"])
    open_races: list[dict[str, Any]] = []
    snapshot: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "fixture_mode": "production",
        "generated_at": generated_at,
        "intake_paused": True,
        "intake_status_message": (
            "Public competitive intake is paused while checkers, baselines, and "
            "isolated hardware reviews are completed. Practice tutorials run locally "
            "without signing in."
        ),
        "counts": _compute_counts(families, tutorials, open_races),
        "tutorials": tutorials,
        "families": families,
        "references": dict(reg["references"]),
        "open_races": open_races,
        "entries": [],
        "gpu_timings": [],
        "corrections": [],
        "log": [],
        "contributors": [],
        "handoffs": [],
        "transparency": {
            "algorithm": "sha256",
            "merkle_scheme": "rfc6962",
            "tree_size": 0,
            "merkle_root_sha256": EMPTY_MERKLE_ROOT_SHA256,
            "head_event_sha256": None,
            "checkpoint_format": CHECKPOINT_FORMAT,
            "checkpoint_url": CHECKPOINT_URL,
            "keyring_url": KEYRING_URL,
            "attestation_verify_cmd": ATTESTATION_VERIFY_CMD,
            "reconstruct_cmd": RECONSTRUCT_CMD,
            "benchmark_disclaimer": BENCHMARK_DISCLAIMER,
            "signature_status": "unsigned_genesis",
        },
        "agents": {
            "active_count": 0,
            "registered_slots": 0,
            "max_active_per_owner": 30,
            "lease_window_minutes": 15,
            "checkin_interval_minutes": 5,
            "active_sessions": [],
            "roster": [],
        },
    }
    _validate_snapshot(snapshot, expected_mode="production")
    return snapshot


def build_dev_fixtures_snapshot(
    *,
    registry: dict[str, Any] | None = None,
    dev_ledger_path: Path = DEFAULT_DEV_LEDGER,
    generated_at: str = DEFAULT_DEV_GENERATED_AT,
) -> dict[str, Any]:
    reg = registry if registry is not None else _load_verified_registry()
    events = load_events_jsonl(dev_ledger_path)
    if not events:
        raise RuntimeError(f"Dev fixtures ledger is empty: {dev_ledger_path}")
    for ev in events:
        if ev.get("fixture_mode") != "development_only":
            raise RuntimeError(
                f"Event {ev.get('event_id')} in dev_fixtures.jsonl missing fixture_mode='development_only'"
            )

    replay = replay_events(events)
    tutorials = _order_tutorials(reg["tutorials"])
    families = _build_draft_families(reg["families"])
    fam_by_id = {f["id"]: f for f in families}

    open_races: list[dict[str, Any]] = []
    for race_id, spec in sorted(replay.races.items()):
        fam = fam_by_id.get(race_id)
        open_races.append(
            {
                "id": race_id,
                "spec_version": spec.spec_version,
                "title": spec.metadata.get("title", f"{race_id} [DEV FIXTURE]"),
                "family": fam["family"] if fam else "Attention and context",
                "status": "timing_only" if spec.timing_only else "open",
                "summary": spec.metadata.get(
                    "summary",
                    "[DEV FIXTURE] Synthetic scenario for local UI testing only.",
                ),
                "work_unit": spec.work_unit,
                "baseline_cost": spec.baseline_cost,
                "baseline_plan": {"heights": [64, 64, 64, 64, 64, 64, 64, 64]},
                "cases": fam["cases"][:2] if fam else [],
                "precision": spec.expected_precision,
                "device_target": spec.metadata.get("device_target", "Synthetic fixture GPU"),
                "exclusions": ["Development fixture only; no real GPU or proof claim"],
                "allowed_choices": "Synthetic bounded JSON heights fixture",
                "prompt_mode_default": "text",
                "record_enabled": False,
                "dispatch_enabled": False,
                "approved_at": spec.metadata.get("approved_at", generated_at),
                "approved_by": ["development-fixture"],
            }
        )

    # Derive handoff statuses honestly from replayed state (stale, revoked, open).
    incumbent = replay.incumbents.get(("A01", 1))
    inc_entry_id = incumbent["entry_id"] if incumbent else None
    inc_digest = incumbent["plan_digest"] if incumbent else None
    state = HandoffRegistryState(
        current_spec_version=1,
        current_incumbent_entry_id=inc_entry_id,
        current_incumbent_digest=inc_digest,
        revoked_entry_ids=frozenset(replay.revoked_entries),
        revoked_job_ids=frozenset(replay.revoked_jobs),
    )

    handoff_specs = [
        HandoffSpec(
            handoff_id="fix-ho-stale",
            race_id="A01",
            spec_version=1,
            parent_entry_id="fix-ent-001",
            parent_plan_digest="a" * 64,
            verified_facts=(
                ReplayedFact(FactKind.BASELINE_COST, 147456),
                ReplayedFact(FactKind.PARENT_COST, 145408),
            ),
            remaining_question=RemainingQuestion.LOWER_WORK_PLAN,
            next_check=NextCheckAction.PROPOSE_STRICTLY_LOWER_PLAN,
            created_at="2026-12-28T09:12:00Z",
            owner_handle="demo-alice",
            agent_name="ROBIN",
            status=HandoffStatus.OPEN,
        ),
        HandoffSpec(
            handoff_id="fix-ho-revoked",
            race_id="A01",
            spec_version=1,
            parent_entry_id="fix-ent-005",
            parent_plan_digest="e" * 64,
            verified_facts=(
                ReplayedFact(FactKind.PARENT_COST, 141312),
                ReplayedFact(FactKind.GPU_STATUS, "quarantined"),
            ),
            remaining_question=RemainingQuestion.REPRODUCE_PAIRED_GPU,
            next_check=NextCheckAction.RUN_PAIRED_GPU_CONFIRMATION,
            created_at="2026-12-28T11:02:00Z",
            owner_handle="demo-alice",
            agent_name="PLOVER",
            job_id="job-fix-revoked-1",
            status=HandoffStatus.OPEN,
        ),
        HandoffSpec(
            handoff_id="fix-ho-open",
            race_id="A01",
            spec_version=1,
            parent_entry_id=inc_entry_id,
            parent_plan_digest=inc_digest or ("0" * 64),
            verified_facts=(
                ReplayedFact(FactKind.BASELINE_COST, 147456),
                ReplayedFact(FactKind.PARENT_COST, int(incumbent["work_cost"]) if incumbent else 147456),
                ReplayedFact(FactKind.THEOREM_VERIFIED, True),
            ),
            remaining_question=RemainingQuestion.CHECK_ZERO_THRESHOLD,
            next_check=NextCheckAction.CHECK_ZERO_AND_SUBNORMAL_INPUTS,
            created_at="2026-12-28T11:25:00Z",
            owner_handle="demo-bob",
            agent_name="PIPIT",
            status=HandoffStatus.OPEN,
        ),
    ]
    handoffs = [
        spec.to_snapshot_dict(effective_status=assess_handoff_status(spec, state))
        for spec in handoff_specs
    ]

    annotated_entries, transparency_block = _annotate_dev_entries_with_transparency(
        replay.entries
    )
    dev_roster: list[dict[str, Any]] = []
    for contrib in replay.contributors:
        for alias in contrib["aliases"]:
            dev_roster.append(
                {
                    "agent_id": alias["agent_id"],
                    "agent_name": alias["agent_name"],
                    "owner_handle": contrib["owner_handle"],
                    "slot": alias["slot"],
                    "status": alias["status"],
                    "active_tasks": 1 if alias["agent_id"] == "agt_900002_s1" else 0,
                }
            )
    dev_active_sessions: list[dict[str, Any]] = [
        {
            "agent_id": "agt_900002_s1",
            "agent_name": "PIPIT",
            "owner_handle": "demo-bob",
            "slot": 1,
            "race_id": "A01",
            "spec_version": 1,
            "status": "verifying",
            "last_action": "[DEV FIXTURE] Rechecking descendant after parent withdrawal",
            "last_checkin_utc": "2026-12-28T11:25:00Z",
            "discovery_id": annotated_entries[-1]["discovery_id"] if annotated_entries else None,
        }
    ]
    agents_block = {
        "active_count": len(dev_active_sessions),
        "registered_slots": len(dev_roster),
        "max_active_per_owner": 30,
        "lease_window_minutes": 15,
        "checkin_interval_minutes": 5,
        "active_sessions": dev_active_sessions,
        "roster": dev_roster,
    }
    snapshot: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "fixture_mode": "development_only",
        "generated_at": generated_at,
        "intake_paused": True,
        "intake_status_message": (
            "DEVELOPMENT FIXTURES ONLY — synthetic records, points, and timings for "
            "local UI rehearsal. Never publish to production."
        ),
        "counts": _compute_counts(families, tutorials, open_races),
        "tutorials": tutorials,
        "families": families,
        "references": dict(reg["references"]),
        "open_races": open_races,
        "entries": annotated_entries,
        "gpu_timings": replay.gpu_timings,
        "corrections": replay.corrections,
        "log": replay.log,
        "contributors": replay.contributors,
        "handoffs": handoffs,
        "transparency": transparency_block,
        "agents": agents_block,
    }
    _validate_snapshot(snapshot, expected_mode="development_only")
    return snapshot


def _write_atomic(target: Path, data: bytes) -> None:
    target.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=".tmp-", dir=str(target.parent))
    try:
        with os.fdopen(fd, "wb") as handle:
            handle.write(data)
        os.replace(tmp_name, target)
    except Exception:
        if os.path.exists(tmp_name):
            os.unlink(tmp_name)
        raise


def write_snapshot_bundle(snapshot: dict[str, Any], out_dir: Path) -> str:
    """Write deterministic snapshot.json and manifest.sha256, returning hex SHA-256."""
    encoded = (
        json.dumps(snapshot, indent=2, ensure_ascii=False, sort_keys=False) + "\n"
    ).encode("utf-8")
    digest = _sha256_bytes(encoded)
    _write_atomic(out_dir / "snapshot.json", encoded)
    manifest = f"{digest}  snapshot.json\n".encode("utf-8")
    _write_atomic(out_dir / "manifest.sha256", manifest)
    return digest


def export_all(
    *,
    public_dir: Path = DEFAULT_PUBLIC_DIR,
    dev_dir: Path = DEFAULT_DEV_DIR,
    prod_generated_at: str = DEFAULT_PRODUCTION_GENERATED_AT,
    dev_generated_at: str = DEFAULT_DEV_GENERATED_AT,
) -> tuple[str, str]:
    registry = _load_verified_registry()
    prod_snapshot = build_production_snapshot(
        registry=registry,
        generated_at=prod_generated_at,
    )
    prod_sha = write_snapshot_bundle(prod_snapshot, public_dir)

    dev_snapshot = build_dev_fixtures_snapshot(
        registry=registry,
        generated_at=dev_generated_at,
    )
    dev_sha = write_snapshot_bundle(dev_snapshot, dev_dir)
    return prod_sha, dev_sha


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Export deterministic rtz-snapshot-v1 public and dev-fixture bundles."
    )
    parser.add_argument("--public-dir", type=Path, default=DEFAULT_PUBLIC_DIR)
    parser.add_argument("--dev-dir", type=Path, default=DEFAULT_DEV_DIR)
    parser.add_argument("--prod-generated-at", default=DEFAULT_PRODUCTION_GENERATED_AT)
    parser.add_argument("--dev-generated-at", default=DEFAULT_DEV_GENERATED_AT)
    args = parser.parse_args(argv)

    prod_sha, dev_sha = export_all(
        public_dir=args.public_dir,
        dev_dir=args.dev_dir,
        prod_generated_at=args.prod_generated_at,
        dev_generated_at=args.dev_generated_at,
    )
    print(f"[export_snapshot] public:       {args.public_dir / 'snapshot.json'}  sha256={prod_sha}")
    print(f"[export_snapshot] dev-fixtures: {args.dev_dir / 'snapshot.json'}  sha256={dev_sha}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
