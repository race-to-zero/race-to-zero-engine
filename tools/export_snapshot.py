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
from datetime import datetime, timezone
import hashlib
import json
import os
import re
import shutil
import stat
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
from tools.scoring import assert_replay_invariants, load_events_jsonl, replay_events
from tools.search_space import describe_search_space_status, is_case_bot_eligible

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_REPO_REGISTRY = REPO_ROOT / "challenges" / "registry" / "problems.json"
DEFAULT_HANDOFF_REGISTRY = Path("/data/RaceToZero/Race-to-Zero-Problems.json")
DEFAULT_CONTRACTS_PATH = REPO_ROOT / "challenges" / "contracts" / "races.json"
DEFAULT_COVERAGE_PATH = REPO_ROOT / "challenges" / "coverage" / "matrix.json"
DEFAULT_ALIASES_PATH = REPO_ROOT / "challenges" / "registry" / "aliases.json"
DEFAULT_CLASSICAL_BACKLOG_PATH = REPO_ROOT / "challenges" / "classical" / "backlog.json"
DEFAULT_PROPOSAL_MAP_PATH = REPO_ROOT / "challenges" / "expansion" / "proposal_map.json"
DEFAULT_COVERAGE_AUDIT_PATH = REPO_ROOT / "challenges" / "expansion" / "coverage_audit.json"
DEFAULT_DISCUSSIONS_CONFIG_PATH = REPO_ROOT / "community" / "discussions.config.json"
DEFAULT_RACE_THREADS_PATH = REPO_ROOT / "community" / "race_threads.json"
DEFAULT_DISCUSSIONS_SNAPSHOT_PATH = REPO_ROOT / "community" / "discussions_snapshot.json"
DEFAULT_RESEARCH_ISSUES_PATH = REPO_ROOT / "community" / "research_issues.json"
DEFAULT_RESEARCH_ISSUES_SNAPSHOT_PATH = REPO_ROOT / "community" / "research_issues_snapshot.json"
DEFAULT_AUTOMOD_QUARANTINE_PATH = REPO_ROOT / "community" / "automod_quarantine_index.json"
DEFAULT_CONTINUITY_MANIFEST_PATH = REPO_ROOT / "transparency" / "continuity_manifest.json"
DEFAULT_TOOLCHAIN_REGISTRY_PATH = REPO_ROOT / "checkers" / "lean" / "toolchain_registry.json"
DEFAULT_LICENCE_PROVENANCE_PATH = REPO_ROOT / "challenges" / "provenance" / "licence_provenance.json"
DEFAULT_OPEN_RACES_PATH = REPO_ROOT / "challenges" / "open_races.json"
DEFAULT_ACTIVATION_MATRIX_PATH = REPO_ROOT / "challenges" / "activation_matrix.json"
DEFAULT_READINESS_MATRIX_PATH = REPO_ROOT / "challenges" / "readiness_matrix.json"
DEFAULT_HEADROOM_REPORT_PATH = REPO_ROOT / "challenges" / "headroom_report.json"
DEFAULT_LOWER_BOUND_REPLAY_CMD = (
    "cd checkers/lean && lake build RaceToZero.LowerBoundCerts && python3 check_axioms.py"
)
ALLOWED_PUBLIC_ARTIFACT_EXTS: frozenset[str] = frozenset({".sbean", ".json", ".md"})
SUBMISSIONS_REPO_URL = "https://github.com/race-to-zero/open-algorithm-agents"
MAX_INLINE_SBEAN_BYTES = 8192
MAX_SNAPSHOT_BYTES = 1_048_576
MAX_PUBLIC_SNAPSHOT_BYTES = 8 * 1024 * 1024
MAX_EXPANSION_CATALOGUE_BYTES = 300 * 1024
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
    "https://raw.githubusercontent.com/race-to-zero/race-to-zero-engine/main/"
    "transparency/checkpoints/latest.checkpoint"
)
KEYRING_URL = (
    "https://raw.githubusercontent.com/race-to-zero/race-to-zero-engine/main/"
    "transparency/keyring.json"
)
ATTESTATION_VERIFY_CMD = (
    "gh attestation verify snapshots/public/snapshot.json "
    "--repo race-to-zero/race-to-zero-engine"
)
RECONSTRUCT_CMD = "rtz reconstruct --ledger events/ledger.jsonl"

EXACT_TOP_KEYS: frozenset[str] = frozenset(
    {
        "schema_version",
        "fixture_mode",
        "generated_at",
        "last_scientific_record_utc",
        "last_synced_utc",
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
        "solved_archive",
        "readiness_summary",
        "transparency",
        "agents",
        "task_index",
        "optimiser_discovery",
        "performance_evidence",
        "coverage_summary",
        "family_aliases",
        "classical_backlog",
        "expansion_summary",
        "community",
        "continuity",
        "governance_mode",
        "target_governance_mode",
        "submissions_repo_url",
        "activation_matrix_summary",
        "capabilities",
    }
)
OPTIONAL_TOP_KEYS: frozenset[str] = frozenset(
    {
        "authorship_summary",
        "saturation_summary",
        "inventory_health",
        "equivalence_groups",
        "ml_frontier",
        "governance_disclosure",
    }
)

DISCOVERY_LEVELS: list[dict[str, Any]] = [
    {
        "level": 0,
        "name": "Implementation",
        "artifact_kind": "schedule / .sbean cbean",
        "record_rule": "Empirical timing only (T0-T3); never earns a formal work record.",
    },
    {
        "level": 1,
        "name": "Algorithm",
        "artifact_kind": ".sbean bean/cbean or bounded JSON plan",
        "record_rule": "Formally proved strict reduction via pinned Lean kernel earns a record.",
    },
    {
        "level": 2,
        "name": "Optimiser (RSI@home)",
        "artifact_kind": ".sbean v2 (#@kind opt)",
        "record_rule": "Separate empirical NAUC tracks (eval-count vs wall-clock); never conflated with Level 1 records.",
    },
]

OPTIMISER_DISCLAIMER = (
    "Level 2 optimizer benchmarks measure empirical search efficiency on frozen suites "
    "(separate eval-count and wall-clock tracks). They never earn Level 1 formal work "
    "records or Level 0 GPU speed claims. Research-archive-only; zero auto-deployment."
)

PERFORMANCE_LEVELS_LEGEND: list[dict[str, str]] = [
    {
        "level": "T0",
        "label": "Unmeasured / Pending / Disputed",
        "meaning": "No verified independent operator measurement yet, or evidence is disputed/invalid.",
    },
    {
        "level": "T1",
        "label": "Single Independent Operator",
        "meaning": "One approved independent organization passed checks on a pinned hardware config.",
    },
    {
        "level": "T2",
        "label": "Two-Operator Replicated",
        "meaning": "Two distinct approved organizations agree on the same hardware configuration.",
    },
    {
        "level": "T3",
        "label": "Multi-Org Replicated (3+)",
        "meaning": "Three or more independent approved organizations agree with matching 95% CIs.",
    },
]

DEV_FIXTURE_BANNER = "DEV FIXTURE — NOT REAL (ephemeral synthetic CPU demonstration)"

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

OPTIONAL_COUNT_KEYS: frozenset[str] = frozenset(
    {
        "ml_frontier_open_count",
        "ml_frontier_total_families",
        "ml_frontier_roadmap_families",
        "ml_frontier_gen2_families",
        "raw_catalogue_entries",
        "total_historical_races",
        "total_historical_cases",
        "archived_optimal_races",
        "open_cases_with_verified_record",
        "open_cases_pending_only",
        "open_cases_unattempted",
        "historical_discovery_bearing_races",
        "active_discovery_bearing_races",
        "historical_verified_discoveries",
    }
)

EXACT_COUNT_KEYS: frozenset[str] = frozenset(
    {
        "open_races",
        "primary_families_total",
        "primary_open_families",
        "primary_draft_families",
        "classical_proposals_total",
        "classical_open_families",
        "classical_draft_proposals",
        "open_competitive_cases",
        "assignable_cases",
        "formally_optimal_cases",
        "solved_challenges",
        "verifier_limited_cases",
        "potentially_verifier_limited_cases",
        "aliases",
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
    if fam.get("proposed_work_unit") is None:
        return [
            "Timing-only candidate: no integer work metric approved yet; isolated GPU benchmarking planned for a future release."
        ]
    return ["Draft specification pending formal Lean checker, frozen baseline, and release review."]


def _load_contracts_map(contracts_path: Path = DEFAULT_CONTRACTS_PATH) -> dict[str, dict[str, Any]]:
    if not contracts_path.exists():
        raise FileNotFoundError(f"Authoritative race contracts missing: {contracts_path}")
    data = json.loads(contracts_path.read_text(encoding="utf-8"))
    races = data.get("races")
    if not isinstance(races, dict) or len(races) != 144:
        raise RuntimeError(f"Unexpected contracts map in {contracts_path}")
    return races


def _load_coverage_matrix(
    coverage_path: Path = DEFAULT_COVERAGE_PATH,
) -> tuple[dict[str, Any], dict[str, dict[str, Any]]]:
    if not coverage_path.exists():
        raise FileNotFoundError(f"Challenge coverage matrix missing: {coverage_path}")
    matrix = json.loads(coverage_path.read_text(encoding="utf-8"))
    families = matrix.get("families")
    if not isinstance(families, list) or len(families) != 144:
        raise RuntimeError(f"Unexpected coverage matrix in {coverage_path}")
    by_id = {str(row["race_id"]): row for row in families}
    summary = {
        "schema_version": matrix["schema_version"],
        "family_count": int(matrix["family_count"]),
        "total_case_count": int(matrix["total_case_count"]),
        "by_level": dict(matrix["summary"]["by_maturity_level"]),
        "by_domain": dict(matrix["summary"]["by_domain"]),
        "counts": dict(matrix["summary"]["counts"]),
        "maturity_rubric": dict(matrix["maturity_rubric"]),
    }
    return summary, by_id


def _validate_public_artifact_bytes(rel_path: str, raw: bytes) -> None:
    """Enforce strict allowlist & content safety on exported public challenge artifacts."""
    if "\\" in rel_path:
        raise RuntimeError(f"Backslash forbidden in public artifact path: {rel_path!r}")
    segs = rel_path.split("/")
    if any(not s or s in (".", "..") or s.startswith(".") for s in segs):
        raise RuntimeError(f"Unsafe path segment in public artifact path: {rel_path!r}")
    ext = Path(rel_path).suffix.lower()
    if ext not in ALLOWED_PUBLIC_ARTIFACT_EXTS:
        raise RuntimeError(
            f"Disallowed extension {ext!r} for public challenge artifact: {rel_path!r}"
        )
    if b"\x00" in raw:
        raise RuntimeError(f"NUL byte forbidden in public challenge artifact: {rel_path!r}")
    text = raw.decode("utf-8")
    head = text.lstrip()[:32].lower()
    if head.startswith("<!doctype html") or head.startswith("<html"):
        raise RuntimeError(f"HTML content forbidden in public challenge artifact: {rel_path!r}")
    if ext == ".json":
        json.loads(text)
    elif ext == ".sbean" and not text.startswith("#@sbean "):
        raise RuntimeError(f"Exported .sbean missing #@sbean header: {rel_path!r}")


def _read_regular_non_symlink(path: Path, rel_label: str) -> bytes:
    st = os.lstat(path)
    if stat.S_ISLNK(st.st_mode) or not stat.S_ISREG(st.st_mode):
        raise RuntimeError(f"Public challenge artifact must be a regular non-symlink file: {rel_label!r}")
    raw = path.read_bytes()
    _validate_public_artifact_bytes(rel_label, raw)
    return raw


def _collect_public_challenge_artifacts(
    pkg_entries: list[dict[str, Any]],
) -> tuple[dict[str, bytes], dict[tuple[str, str], dict[str, str]]]:
    """Collect validated public challenge artifacts (.sbean/.json/.md) and manifest.json digests.

    Exports ONLY: reference.sbean, baseline.sbean, cases.json, README.md,
    examples/*.sbean, and deterministic manifest.json per package.
    """
    challenges_root = (REPO_ROOT / "challenges").resolve()
    artifacts: dict[str, bytes] = {}
    manifest_info: dict[tuple[str, str], dict[str, str]] = {}
    seen_keys: set[tuple[str, str]] = set()

    for entry in sorted(pkg_entries, key=lambda e: (str(e["race_id"]), str(e["version"]))):
        rid = str(entry["race_id"])
        ver = str(entry["version"])
        key = (rid, ver)
        if key in seen_keys:
            continue
        seen_keys.add(key)

        pkg_dir = Path(entry["path"])
        if pkg_dir.is_symlink() or not pkg_dir.is_dir():
            raise RuntimeError(f"Challenge package dir must be a regular directory: {pkg_dir}")
        pkg_resolved = pkg_dir.resolve()
        try:
            pkg_resolved.relative_to(challenges_root)
        except ValueError as exc:
            raise RuntimeError(f"Challenge package escapes challenges/ root: {pkg_dir}") from exc

        ver_num = int(ver.lstrip("v")) if ver.lstrip("v").isdigit() else 1
        rel_base = f"challenges/{rid}/{ver}"
        pkg_files: list[tuple[str, bytes]] = []

        for fname in ("reference.sbean", "baseline.sbean", "cases.json", "README.md"):
            target = pkg_dir / fname
            if os.path.lexists(target):
                rel_out = f"{rel_base}/{fname}"
                raw = _read_regular_non_symlink(target, rel_out)
                pkg_files.append((fname, raw))

        examples_dir = pkg_dir / "examples"
        if os.path.lexists(examples_dir):
            if examples_dir.is_symlink() or not examples_dir.is_dir():
                raise RuntimeError(f"Challenge examples dir must not be a symlink: {examples_dir}")
            for ex_file in sorted(examples_dir.iterdir(), key=lambda p: p.name):
                if ex_file.suffix.lower() != ".sbean":
                    continue
                rel_out = f"{rel_base}/examples/{ex_file.name}"
                raw = _read_regular_non_symlink(ex_file, rel_out)
                pkg_files.append((f"examples/{ex_file.name}", raw))

        pkg_files.sort(key=lambda item: item[0])
        manifest_entries: list[dict[str, Any]] = []
        for local_rel, raw in pkg_files:
            out_rel = f"{rel_base}/{local_rel}"
            artifacts[out_rel] = raw
            manifest_entries.append(
                {
                    "path": local_rel,
                    "bytes": len(raw),
                    "sha256": _sha256_bytes(raw),
                }
            )

        manifest_doc = {
            "schema_version": "rtz-challenge-artifacts-v1",
            "race_id": rid,
            "spec_version": ver_num,
            "version": ver,
            "files": manifest_entries,
        }
        manifest_bytes = (
            json.dumps(manifest_doc, separators=(",", ":"), ensure_ascii=False, sort_keys=False)
            + "\n"
        ).encode("utf-8")
        manifest_rel = f"{rel_base}/manifest.json"
        _validate_public_artifact_bytes(manifest_rel, manifest_bytes)
        artifacts[manifest_rel] = manifest_bytes
        manifest_info[key] = {
            "path": manifest_rel,
            "sha256": _sha256_bytes(manifest_bytes),
        }

    return artifacts, manifest_info


def _build_package_info(
    pkg_entry: dict[str, Any] | None,
    *,
    include_inline_text: bool = False,
    include_exported_details: bool = False,
    manifest_meta: dict[str, str] | None = None,
) -> dict[str, Any]:
    if pkg_entry is None:
        return {
            "has_package": False,
            "version": None,
            "reference_sbean_path": None,
            "reference_sbean_sha256": None,
            "baseline_sbean_path": None,
            "baseline_sbean_sha256": None,
            "example_sbeans": [],
        }

    pkg_dir = Path(pkg_entry["path"])
    rid = str(pkg_entry["race_id"])
    ver = str(pkg_entry["version"])
    rel_prefix = f"challenges/{rid}/{ver}"
    is_exported = bool(include_exported_details or manifest_meta is not None or rid == "M03")

    def _inspect_file(filename: str) -> tuple[str | None, str | None, str | None]:
        target = pkg_dir / filename
        if not target.is_file() or target.is_symlink():
            return None, None, None
        raw = target.read_bytes()
        rel_path = f"{rel_prefix}/{filename}"
        digest = _sha256_bytes(raw)
        inline_text = (
            raw.decode("utf-8")
            if include_inline_text and filename.endswith(".sbean") and len(raw) <= MAX_INLINE_SBEAN_BYTES
            else None
        )
        return rel_path, digest, inline_text

    ref_path, ref_sha, ref_text = _inspect_file("reference.sbean")
    base_path, base_sha, base_text = _inspect_file("baseline.sbean")
    inline_showcase = include_inline_text and rid == "M03"

    examples: list[dict[str, str]] = []
    examples_dir = pkg_dir / "examples"
    if is_exported and examples_dir.is_dir() and not examples_dir.is_symlink():
        for ex_file in sorted(examples_dir.glob("*.sbean"), key=lambda p: p.name):
            if ex_file.is_file() and not ex_file.is_symlink():
                ex_bytes = ex_file.read_bytes()
                examples.append(
                    {
                        "name": ex_file.name,
                        "path": f"{rel_prefix}/examples/{ex_file.name}",
                        "sha256": _sha256_bytes(ex_bytes),
                    }
                )

    info: dict[str, Any] = {
        "has_package": True,
        "version": ver,
        "reference_sbean_path": ref_path,
        "reference_sbean_sha256": ref_sha,
        "baseline_sbean_path": base_path,
        "baseline_sbean_sha256": base_sha,
        "example_sbeans": examples,
    }
    if is_exported:
        cases_path, cases_sha, _ = _inspect_file("cases.json")
        readme_path, readme_sha, _ = _inspect_file("README.md")
        info["public_base_path"] = f"/{rel_prefix}"
        info["cases_json_path"] = cases_path
        info["cases_json_sha256"] = cases_sha
        info["readme_path"] = readme_path
        info["readme_sha256"] = readme_sha
        if manifest_meta is not None:
            info["manifest_json_path"] = manifest_meta["path"]
            info["manifest_json_sha256"] = manifest_meta["sha256"]
        elif (REPO_ROOT / "snapshots" / "public" / rel_prefix / "manifest.json").is_file():
            m_rel = f"{rel_prefix}/manifest.json"
            m_bytes = (REPO_ROOT / "snapshots" / "public" / m_rel).read_bytes()
            info["manifest_json_path"] = m_rel
            info["manifest_json_sha256"] = _sha256_bytes(m_bytes)
    if inline_showcase and ref_text is not None:
        info["reference_sbean_text"] = ref_text
    if inline_showcase and base_text is not None:
        info["baseline_sbean_text"] = base_text
    return info


def _build_draft_families(
    raw_families: list[dict[str, Any]],
    contracts_by_id: dict[str, dict[str, Any]] | None = None,
    coverage_by_id: dict[str, dict[str, Any]] | None = None,
    packages_by_id: dict[str, dict[str, Any]] | None = None,
    open_ids: set[str] | None = None,
    open_races_by_id: dict[str, dict[str, Any]] | None = None,
    manifest_info: dict[tuple[str, str], dict[str, str]] | None = None,
) -> list[dict[str, Any]]:
    contracts = contracts_by_id if contracts_by_id is not None else _load_contracts_map()
    if coverage_by_id is None:
        _, coverage_by_id = _load_coverage_matrix()
    if packages_by_id is None:
        from challenges.packages import list_challenge_packages

        packages_by_id = {}
        for entry in list_challenge_packages():
            rid = str(entry["race_id"])
            prev = packages_by_id.get(rid)
            e_open = entry.get("activation_status") == "open"
            p_open = prev is not None and prev.get("activation_status") == "open"
            if prev is None or (e_open and not p_open) or (e_open == p_open and str(entry["version"]) > str(prev["version"])):
                packages_by_id[rid] = entry

    eff_open_ids = open_ids or set()
    eff_or_by_id = open_races_by_id or {}
    result: list[dict[str, Any]] = []
    for fam in raw_families:
        fam_id = fam["id"]
        if fam_id not in contracts:
            raise RuntimeError(f"Missing authoritative contract for family {fam_id!r}")
        if fam_id not in coverage_by_id:
            raise RuntimeError(f"Missing coverage row for family {fam_id!r}")
        cov = coverage_by_id[fam_id]
        race_obj = eff_or_by_id.get(fam_id)
        is_open_pkg = fam_id in eff_open_ids
        is_optimal = bool(race_obj and race_obj.get("lifecycle_state") == "optimal")
        pkg_entry = packages_by_id.get(fam_id)
        pkg_manifest = (
            manifest_info.get((str(pkg_entry["race_id"]), str(pkg_entry["version"])))
            if manifest_info and pkg_entry is not None
            else None
        )
        raw_contract = contracts[fam_id]
        if fam_id in ("M03", "A01"):
            fam_contract: dict[str, Any] = raw_contract
        elif is_open_pkg:
            fam_contract = {
                "race_id": raw_contract["race_id"],
                "spec_version": raw_contract["spec_version"],
                "activation_status": raw_contract["activation_status"],
                "accepted_kinds": list(raw_contract["accepted_kinds"]),
                "requires_backward": bool(raw_contract["requires_backward"]),
                "required_gradients": list(raw_contract.get("required_gradients", [])),
                "cost_metric": dict(raw_contract["cost_metric"]),
                "numerical_contract": dict(raw_contract["numerical_contract"]),
                "resource_limits": dict(raw_contract["resource_limits"]),
                "verification_requirements": {
                    "semantic_verifier_status": raw_contract["verification_requirements"]["semantic_verifier_status"],
                    "lean_checker_module": raw_contract["verification_requirements"]["lean_checker_module"],
                },
            }
        elif raw_contract.get("requires_backward") is True:
            fam_contract = {
                "race_id": raw_contract["race_id"],
                "spec_version": raw_contract["spec_version"],
                "activation_status": raw_contract["activation_status"],
                "accepted_kinds": list(raw_contract["accepted_kinds"]),
                "requires_backward": True,
                "required_gradients": list(raw_contract.get("required_gradients", [])),
                "cost_metric": {"timing_only": bool(raw_contract["cost_metric"]["timing_only"])},
                "resource_limits": dict(raw_contract["resource_limits"]),
            }
        else:
            fam_contract = {
                "race_id": raw_contract["race_id"],
                "spec_version": raw_contract["spec_version"],
                "activation_status": raw_contract["activation_status"],
                "accepted_kinds": list(raw_contract["accepted_kinds"]),
                "requires_backward": False,
                "cost_metric": {"timing_only": bool(raw_contract["cost_metric"]["timing_only"])},
            }
        # Never activate a race by copying any truthy draft flag.
        # Activation requires explicit package activation_status="open" + clean-room provenance clearance.
        fam_item: dict[str, Any] = {
            "id": fam_id,
            "title": fam["title"],
            "family": fam["family"],
            "phase": fam["phase"],
            "cases": fam["cases"],
            "task": fam["task"],
            "required_result": fam["required_result"],
            "proposed_work_unit": fam["proposed_work_unit"],
            "publication": "open" if (is_open_pkg and not is_optimal) else ("closed" if is_optimal else "draft"),
            "record_enabled": bool(is_open_pkg and not is_optimal),
            "dispatch_enabled": False,
            "domain": fam["domain"],
            "reference_ids": list(fam.get("reference_ids", [])),
            "status": "retired" if is_optimal else ("open" if is_open_pkg else "draft"),
            "blockers": [] if is_open_pkg else _draft_blockers(fam),
            "contract": fam_contract,
            "maturity_level": int(cov["maturity_level"]),
            "maturity_label": str(cov["maturity_label"]),
            "missing_primitives": list(cov.get("missing_primitives", [])),
            "package_info": _build_package_info(
                pkg_entry,
                include_inline_text=(fam_id == "M03"),
                include_exported_details=(is_open_pkg or fam_id == "M03"),
                manifest_meta=pkg_manifest,
            ),
        }
        if race_obj is not None:
            for opt_key in (
                "headroom_status",
                "contract_classification",
                "search_space_status",
            ):
                if race_obj.get(opt_key) is not None:
                    fam_item[opt_key] = race_obj[opt_key]
        result.append(fam_item)
    return result


def _extract_case_cost(case_obj: dict[str, Any], case_id: str) -> int:
    for key in ("compare_exchanges", "total_cost", "cost"):
        if key in case_obj:
            val = case_obj[key]
            if type(val) is int and val > 0:
                return val
            raise RuntimeError(f"Invalid {key!r} cost for case {case_id!r}: {val!r}")
    raise RuntimeError(f"No supported cost key found for case {case_id!r}")


def _build_open_races_from_packages(
    registry: dict[str, Any],
    *,
    open_races_path: Path = DEFAULT_OPEN_RACES_PATH,
) -> tuple[list[dict[str, Any]], dict[str, int]]:
    """Construct verified Stage 2 open races exclusively from open, clean-room cleared packages.

    Loads `challenges/open_races.json` (`rtz-open-races-v1`) when present so all
    primary and classical clean-room open races drive the public snapshot without
    hardcoded race allowlists. Never embeds raw `spec_data` into `snapshot.json`.
    """
    import tomllib
    from challenges.provenance.validator import get_cleared_clean_room_specs

    cleared = get_cleared_clean_room_specs()
    fam_by_id = {f["id"]: f for f in registry["families"]}
    open_races: list[dict[str, Any]] = []
    open_versions: dict[str, int] = {}

    # Preserve rich legacy package loading for N03/O02 (and fallback if open_races.json absent).
    pkg_meta_by_id: dict[str, tuple[dict[str, Any], Path]] = {}
    for toml_path in sorted((REPO_ROOT / "challenges").glob("*/*/challenge.toml")):
        meta = tomllib.loads(toml_path.read_text(encoding="utf-8"))
        if meta.get("activation_status") == "open":
            pkg_meta_by_id[str(meta["race_id"])] = (meta, toml_path.parent)

    def _build_from_open_manifest_entry(entry: dict[str, Any]) -> dict[str, Any]:
        rid = str(entry["race_id"])
        spec_ver = int(entry["spec_version"])
        if (rid, spec_ver) not in cleared:
            raise RuntimeError(
                f"Refusing to open {rid} v{spec_ver}: missing cleared_clean_room_apache2 provenance entry"
            )
        cr = cleared[(rid, spec_ver)]
        source = str(entry.get("source", "primary" if rid in fam_by_id else "classical"))
        cases_raw = entry.get("cases", [])
        case_baselines: dict[str, int] = {}
        case_reference_incumbents: dict[str, int] = {}
        snap_cases: list[dict[str, Any]] = []
        for idx, c in enumerate(cases_raw):
            cid = str(c.get("case_id", f"{rid}-{idx + 1}"))
            b_cost = int(c["baseline_cost"])
            if b_cost < 1:
                raise RuntimeError(f"{rid} {cid}: baseline_cost must be >= 1, got {b_cost}")
            case_baselines[cid] = b_cost
            if c.get("reference_cost") is not None:
                case_reference_incumbents[cid] = int(c["reference_cost"])
            shape_raw = c.get("shape")
            shape_obj: dict[str, int | float | str] = {}
            if isinstance(shape_raw, dict) and shape_raw:
                for sk, sv in shape_raw.items():
                    if isinstance(sv, (int, float, str)) and not isinstance(sv, bool):
                        shape_obj[str(sk)] = sv
                    else:
                        shape_obj[str(sk)] = str(sv)
            else:
                spec_d = c.get("spec_data")
                if isinstance(spec_d, dict):
                    for sk in (
                        "num_rows", "cache_capacity", "width", "top_k", "n1", "n2",
                        "max_depth", "num_inputs", "max_ops", "rows", "cols",
                        "max_tiles", "bit_width", "word_bits", "max_abs_delta",
                        "max_runs", "n", "num_comps", "s", "t", "mask_mode",
                    ):
                        sv = spec_d.get(sk)
                        if isinstance(sv, (int, float, str)) and not isinstance(sv, bool):
                            shape_obj[sk] = sv
                    if "allowed_heights" in spec_d and isinstance(spec_d["allowed_heights"], list):
                        shape_obj["num_groups"] = len(spec_d.get("expected_counts") or ())
                    if "values" in spec_d and isinstance(spec_d["values"], list):
                        shape_obj["length"] = len(spec_d["values"])
                    if "keys" in spec_d and isinstance(spec_d["keys"], list):
                        shape_obj["length"] = len(spec_d["keys"])
                    if "src" in spec_d and isinstance(spec_d["src"], list):
                        shape_obj["m"] = len(spec_d["src"])
                    if "tgt" in spec_d and isinstance(spec_d["tgt"], list):
                        shape_obj["n"] = len(spec_d["tgt"])
                    if "edges" in spec_d and isinstance(spec_d["edges"], list):
                        shape_obj["edge_count"] = len(spec_d["edges"])
                if not shape_obj:
                    shape_obj["case"] = cid
            snap_cases.append({"case_id": cid, "shape": shape_obj})

        baseline_total = int(entry.get("baseline_total_cost", sum(case_baselines.values())))
        if sum(case_baselines.values()) != baseline_total:
            raise RuntimeError(
                f"{rid} v{spec_ver}: sum(case_baselines)={sum(case_baselines.values())} "
                f"!= baseline_total_cost={baseline_total}"
            )
        # Keep rich baseline_plan for existing N03/O02 packages; compact for the 64 new races.
        pkg_pair = pkg_meta_by_id.get(rid)
        if rid in ("N03", "O02") and pkg_pair is not None and (pkg_pair[1] / "baseline.json").is_file():
            baseline_doc = json.loads((pkg_pair[1] / "baseline.json").read_text(encoding="utf-8"))
            baseline_plan: dict[str, Any] = {"role": "frozen_baseline", "cases": baseline_doc["cases"]}
            meta_t, pkg_d = pkg_pair
            title = str(meta_t["title"])
            summary = str(meta_t["spec"]["task"])
            work_unit = str(meta_t["cost_metric"]["unit"])
            precision = str(meta_t["numerical_contract"]["model"])
            allowed_choices = str(meta_t["submission"]["rationale"])
            if (pkg_d / "cases.json").is_file():
                cdoc = json.loads((pkg_d / "cases.json").read_text(encoding="utf-8"))
                snap_cases = []
                for idx, cc in enumerate(cdoc["cases"]):
                    sr = cc.get("shape", {})
                    so = {
                        str(sk): (sv if isinstance(sv, (int, float, str)) and not isinstance(sv, bool) else str(sv))
                        for sk, sv in (sr.items() if isinstance(sr, dict) else [("value", str(sr))])
                    }
                    snap_cases.append({"case_id": str(cc.get("case_id", f"{rid}-{idx + 1}")), "shape": so})
        else:
            baseline_plan = None
            title = str(entry["title"])
            summary = str(entry.get("summary") or f"Clean-room {entry['checker_family']} ({rid} v{spec_ver}).")
            work_unit = str(entry["work_unit"])
            precision = "Exact Lean 4.14.0"
            allowed_choices = f"Safe Bean v2 ({entry['alg_block']})"

        scope_disc = entry.get("scope_disclaimer")
        exclusions = ["GPU timing separate."]
        if scope_disc:
            exclusions.append(str(scope_disc))
        family_name = str(entry.get("family") or (fam_by_id[rid]["family"] if rid in fam_by_id else "Classical algorithms"))
        if source == "ml_frontier" or re.fullmatch(r"ML\d{3}", rid):
            domain_label = "Machine learning"
        elif source == "classical":
            domain_label = "General computing"
        elif rid in fam_by_id and fam_by_id[rid].get("domain"):
            domain_label = str(fam_by_id[rid]["domain"])
        else:
            domain_label = "General computing"
        race_obj: dict[str, Any] = {
            "id": rid,
            "spec_version": spec_ver,
            "title": title,
            "family": family_name,
            "domain": domain_label,
            "status": "open",
            "summary": summary,
            "work_unit": work_unit,
            "baseline_cost": baseline_total,
            "baseline_plan": baseline_plan,
            "case_baselines": case_baselines,
            "cases": snap_cases,
            "precision": precision,
            "device_target": "CPU-only Lean 4.14.0",
            "exclusions": exclusions,
            "allowed_choices": allowed_choices,
            "prompt_mode_default": "text",
            "agent_txt_path": f"/races/{rid}/agent.txt",
            "record_enabled": True,
            "dispatch_enabled": False,
            "approved_at": str(cr["founder_activated_utc"]),
            "approved_by": [f"@Chokyotager ({cr['founder_github_user_id']})"],
            "source": source,
            "checker_family": str(entry["checker_family"]),
            "lean_theorem": str(entry["lean_theorem"]),
            "alg_block": str(entry["alg_block"]),
            "alg_submode": entry.get("alg_submode"),
            "scope_disclaimer": str(scope_disc) if scope_disc is not None else None,
        }
        if case_reference_incumbents and len(case_reference_incumbents) == len(case_baselines):
            ref_total = sum(case_reference_incumbents.values())
            race_obj["case_reference_incumbents"] = case_reference_incumbents
            race_obj["reference_total_cost"] = ref_total
            race_obj["reference_points"] = 0
        return race_obj

    if open_races_path.is_file():
        manifest_doc = json.loads(open_races_path.read_text(encoding="utf-8"))
        if not isinstance(manifest_doc, dict) or manifest_doc.get("schema_version") != "rtz-open-races-v1":
            raise RuntimeError(f"Invalid open_races.json schema at {open_races_path}")
        for entry in manifest_doc.get("races", []):
            if not isinstance(entry, dict) or entry.get("activation_status") != "open":
                continue
            r_obj = _build_from_open_manifest_entry(entry)
            open_races.append(r_obj)
            open_versions[r_obj["id"]] = int(r_obj["spec_version"])
        return open_races, open_versions

    for rid, (meta, pkg_dir) in sorted(pkg_meta_by_id.items()):
        ver_str = str(meta["version"])
        spec_ver = int(ver_str.lstrip("v"))
        if (rid, spec_ver) not in cleared:
            raise RuntimeError(
                f"Refusing to open {rid} v{spec_ver}: missing cleared_clean_room_apache2 provenance entry"
            )
        cr = cleared[(rid, spec_ver)]
        fam = fam_by_id[rid]
        baseline_doc = json.loads((pkg_dir / "baseline.json").read_text(encoding="utf-8"))
        baseline_total = int(baseline_doc["total_cost"])
        case_baselines = {
            str(cid): _extract_case_cost(cobj, str(cid))
            for cid, cobj in sorted(baseline_doc["cases"].items())
        }
        if sum(case_baselines.values()) != baseline_total:
            raise RuntimeError(
                f"{rid} v{spec_ver}: sum(case_baselines)={sum(case_baselines.values())} "
                f"!= baseline total_cost={baseline_total}"
            )
        case_reference_incumbents: dict[str, int] = {}
        reference_total_cost: int | None = None
        incumbent_ref_rel = meta.get("artifacts", {}).get("incumbent_ref")
        if isinstance(incumbent_ref_rel, str) and incumbent_ref_rel.strip():
            ref_path = pkg_dir / incumbent_ref_rel.strip()
            if ref_path.suffix.lower() != ".json":
                ref_path = pkg_dir / "examples" / "improved_candidate.json"
            if ref_path.is_file():
                ref_doc = json.loads(ref_path.read_text(encoding="utf-8"))
                case_reference_incumbents = {
                    str(cid): _extract_case_cost(cobj, str(cid))
                    for cid, cobj in sorted(ref_doc["cases"].items())
                }
                if set(case_reference_incumbents.keys()) != set(case_baselines.keys()):
                    raise RuntimeError(
                        f"{rid} v{spec_ver}: reference cases {sorted(case_reference_incumbents)} "
                        f"!= baseline cases {sorted(case_baselines)}"
                    )
                reference_total_cost = sum(case_reference_incumbents.values())
                if reference_total_cost != int(ref_doc["total_cost"]):
                    raise RuntimeError(
                        f"{rid} v{spec_ver}: sum(case_reference_incumbents)={reference_total_cost} "
                        f"!= reference total_cost={ref_doc['total_cost']}"
                    )
        cases_doc = json.loads((pkg_dir / "cases.json").read_text(encoding="utf-8"))
        snap_cases = []
        for idx, c in enumerate(cases_doc["cases"]):
            shape_raw = c.get("shape", {})
            shape_obj: dict[str, int | float | str] = {}
            if isinstance(shape_raw, dict):
                for sk, sv in shape_raw.items():
                    if isinstance(sv, (int, float, str)) and not isinstance(sv, bool):
                        shape_obj[str(sk)] = sv
                    else:
                        shape_obj[str(sk)] = str(sv)
            else:
                shape_obj["value"] = str(shape_raw)
            snap_cases.append(
                {
                    "case_id": str(c.get("case_id", f"{rid}-{idx + 1}")),
                    "shape": shape_obj,
                }
            )
        race_obj = {
            "id": rid,
            "spec_version": spec_ver,
            "title": str(meta["title"]),
            "family": str(fam["family"]),
            "status": "open",
            "summary": str(meta["spec"]["task"]),
            "work_unit": str(meta["cost_metric"]["unit"]),
            "baseline_cost": baseline_total,
            "baseline_plan": {"role": "frozen_baseline", "cases": baseline_doc["cases"]},
            "case_baselines": case_baselines,
            "cases": snap_cases,
            "precision": str(meta["numerical_contract"]["model"]),
            "device_target": "CPU-only formal verification (Lean 4.14.0); isolated GPU benchmarking planned for a future stage",
            "exclusions": [
                "Wall-clock latency and GPU timings are separate from formal work records.",
                "No external gm/upstream code or test data imported (clean-room Apache-2.0 spec).",
            ],
            "allowed_choices": str(meta["submission"]["rationale"]),
            "prompt_mode_default": "text",
            "agent_txt_path": f"/races/{rid}/agent.txt",
            "record_enabled": True,
            "dispatch_enabled": False,
            "approved_at": str(cr["founder_activated_utc"]),
            "approved_by": [f"@Chokyotager ({cr['founder_github_user_id']})"],
            "source": "primary",
        }
        if case_reference_incumbents and reference_total_cost is not None:
            race_obj["case_reference_incumbents"] = case_reference_incumbents
            race_obj["reference_total_cost"] = reference_total_cost
            race_obj["reference_points"] = 0
        open_races.append(race_obj)
        open_versions[rid] = spec_ver
    return open_races, open_versions


def _reference_optimisers_list() -> list[dict[str, Any]]:
    from optimisers.library import list_optimisers

    items: list[dict[str, Any]] = []
    for cap in list_optimisers():
        items.append(
            {
                "name": cap.name,
                "family": cap.family,
                "supported_spaces": list(cap.supported_spaces),
                "requires_population": bool(cap.requires_population),
                "requires_gradients": bool(cap.requires_gradients),
                "supports_batch": bool(cap.supports_batch),
                "supports_checkpoint": bool(cap.supports_checkpoint),
                "availability": cap.availability,
                "compute_notes": cap.compute_notes,
                "is_fallback": bool(cap.is_fallback),
            }
        )
    return items


def _load_rsi_alpha_races() -> list[dict[str, Any]]:
    contracts_path = REPO_ROOT / "challenges" / "rsi_at_home" / "contracts.json"
    if not contracts_path.is_file():
        return []
    try:
        doc = json.loads(contracts_path.read_text(encoding="utf-8"))
        races = doc.get("races", [])
        return [r for r in races if isinstance(r, dict)]
    except (OSError, json.JSONDecodeError):
        return []


def _build_production_optimiser_discovery(
    optimiser_events: Sequence[dict[str, Any]] = (),
    entries: Sequence[dict[str, Any]] = (),
) -> dict[str, Any]:
    """Project real RSI@home ledger events into snapshot `optimiser_discovery`.

    Returns honest empty arrays when zero empirical optimiser events exist.
    """
    revoked_ids: set[str] = {
        str(ev["optimiser_id"])
        for ev in optimiser_events
        if ev.get("type") == "optimiser_revoked" and ev.get("optimiser_id")
    }
    registered: dict[str, dict[str, Any]] = {}
    reconciliations: dict[str, list[dict[str, Any]]] = {}
    for ev in optimiser_events:
        if ev.get("type") == "optimiser_classification_reconciled" and ev.get("optimiser_id"):
            reconciliations.setdefault(str(ev["optimiser_id"]).strip(), []).append(dict(ev))

    discoveries: list[dict[str, Any]] = []
    confirmed_records: list[dict[str, Any]] = []
    archived_candidates: list[dict[str, Any]] = []
    confirmed_incumbents: dict[str, dict[str, Any]] = {}
    curves: list[dict[str, Any]] = []
    efficiency_over_time: list[dict[str, Any]] = []
    recursive_generations: list[dict[str, Any]] = []
    nodes: list[dict[str, Any]] = []
    edges: list[dict[str, Any]] = []
    seen_nodes: set[str] = set()

    for ev in optimiser_events:
        ev_type = ev.get("type")
        opt_id = str(ev.get("optimiser_id", "")).strip()
        if not opt_id or opt_id in revoked_ids:
            continue
        if ev_type == "optimiser_registered":
            registered[opt_id] = dict(ev)
            parent_id = ev.get("parent_id")
            if opt_id not in seen_nodes:
                seen_nodes.add(opt_id)
                nodes.append({
                    "id": opt_id,
                    "label": str(ev.get("label") or opt_id),
                    "level": 2,
                    "generation": int(ev.get("generation", 0)),
                    "owner_handle": ev.get("owner_handle"),
                    "agent_name": ev.get("agent_name"),
                    "classification": None,
                    "advances_incumbent": False,
                    "nauc": None,
                })
            if parent_id:
                edges.append({
                    "from": str(parent_id),
                    "to": opt_id,
                    "relation": "parent",
                })
        elif ev_type == "optimiser_evaluated":
            reg = registered.get(opt_id, {})
            nauc = ev.get("mean_nauc")
            raw_cls = str(ev.get("classification") or "archived_inconclusive")
            raw_adv = bool(ev.get("advances_incumbent", False)) and (raw_cls == "confirmed_improvement")
            recs = reconciliations.get(opt_id) or []
            eff_cls = raw_cls
            eff_adv = raw_adv
            reconciled_note: str | None = None
            reconciled_hist: list[dict[str, Any]] = []
            if recs:
                latest_rec = recs[-1]
                eff_cls = str(latest_rec.get("new_classification") or raw_cls)
                eff_adv = bool(latest_rec.get("advances_incumbent", False)) and (eff_cls == "confirmed_improvement")
                reconciled_note = str(latest_rec.get("reason") or "") or None
                reconciled_hist = list(latest_rec.get("historical_receipts") or [])
            disc = {
                "evidence_kind": "community_discovery",
                "optimiser_id": opt_id,
                "evaluation_id": ev.get("evaluation_id"),
                "evaluation_purpose": ev.get("evaluation_purpose", "initial_pr_evaluation"),
                "race_id": ev.get("race_id"),
                "spec_version": int(ev.get("spec_version", 1)),
                "split": ev.get("split", "fresh_confirmation"),
                "contract_revision": ev.get("contract_revision"),
                "contract_sha256": ev.get("contract_sha256"),
                "sbean_sha256": ev.get("sbean_sha256") or reg.get("sbean_sha256"),
                "parent_id": ev.get("parent_id") or reg.get("parent_id"),
                "owner_handle": ev.get("owner_handle") or reg.get("owner_handle"),
                "agent_name": ev.get("agent_name") or reg.get("agent_name"),
                "classification": eff_cls,
                "advances_incumbent": eff_adv,
                "original_classification": raw_cls,
                "classification_reasons": ev.get("classification_reasons") or [],
                "reconciled_note": reconciled_note,
                "historical_receipts": reconciled_hist,
                "incumbent_id": ev.get("incumbent_id") or "opt_metropolis_v1",
                "incumbent_generation": ev.get("incumbent_generation"),
                "incumbent_mean_nauc": ev.get("incumbent_mean_nauc"),
                "delta_vs_incumbent": ev.get("delta_vs_incumbent"),
                "mean_nauc": nauc,
                "median_nauc": ev.get("median_nauc"),
                "worst_family_nauc": ev.get("worst_family_nauc"),
                "ci95_low": ev.get("ci95_low"),
                "ci95_high": ev.get("ci95_high"),
                "paired_delta_ci95": ev.get("paired_delta_ci95"),
                "paired_delta_ci98": ev.get("paired_delta_ci98"),
                "task_mean_ci95": ev.get("task_mean_ci95"),
                "cluster_ci95": ev.get("cluster_ci95"),
                "median_task_delta": ev.get("median_task_delta"),
                "worst_family_delta": ev.get("worst_family_delta"),
                "p_value_paired": ev.get("p_value_paired"),
                "cohens_d_paired": ev.get("cohens_d_paired"),
                "n_tasks": ev.get("n_tasks"),
                "n_pairs": ev.get("n_pairs"),
                "conventional_controls": ev.get("conventional_controls") or {},
                "budget_evals": ev.get("budget_evals"),
                "seeds": ev.get("seeds") or [],
                "suite_digest": ev.get("suite_digest"),
                "nauc_per_second": ev.get("nauc_per_second"),
                "total_wall_seconds": ev.get("total_wall_seconds"),
                "total_evals_consumed": ev.get("total_evals_consumed"),
                "total_inner_evals_used": ev.get("total_inner_evals_used", 0),
                "confirmation_salt_sha256": ev.get("confirmation_salt_sha256"),
                "pr_number": ev.get("pr_number") or reg.get("pr_number"),
                "merge_commit_sha": ev.get("merge_commit_sha") or reg.get("merge_commit_sha"),
                "receipt_sha256": ev.get("receipt_sha256"),
                "recorded_at": ev.get("recorded_at"),
                "generation": int(ev.get("generation", reg.get("generation", 0))),
            }
            discoveries.append(disc)
            if eff_adv:
                confirmed_records.append(disc)
                rid_key = str(ev.get("race_id") or "")
                prev_inc = confirmed_incumbents.get(rid_key)
                if prev_inc is None or int(disc["generation"]) >= int(prev_inc.get("generation", 0)):
                    confirmed_incumbents[rid_key] = disc
            else:
                archived_candidates.append(disc)
            if isinstance(nauc, (int, float)):
                efficiency_over_time.append({
                    "evidence_kind": "community_discovery",
                    "classification": eff_cls,
                    "advances_incumbent": eff_adv,
                    "recorded_at": ev.get("recorded_at"),
                    "optimiser_id": opt_id,
                    "race_id": ev.get("race_id"),
                    "mean_nauc": float(nauc),
                    "ci95_low": ev.get("ci95_low"),
                    "ci95_high": ev.get("ci95_high"),
                    "paired_delta_ci95": ev.get("paired_delta_ci95"),
                    "incumbent_id": disc["incumbent_id"],
                    "incumbent_mean_nauc": ev.get("incumbent_mean_nauc"),
                    "delta_vs_incumbent": ev.get("delta_vs_incumbent"),
                    "total_evals_consumed": ev.get("total_evals_consumed"),
                    "nauc_per_second": ev.get("nauc_per_second"),
                    "owner_handle": disc["owner_handle"],
                    "agent_name": disc["agent_name"],
                    "pr_number": disc["pr_number"],
                })
                for n in nodes:
                    if n["id"] == opt_id:
                        n["nauc"] = float(nauc)
                        n["classification"] = eff_cls
                        n["advances_incumbent"] = eff_adv
            if isinstance(ev.get("convergence_curve"), list) and ev["convergence_curve"]:
                curves.append({
                    "optimiser": opt_id,
                    "task_id": ev.get("race_id") or "OPT-01",
                    "classification": eff_cls,
                    "advances_incumbent": eff_adv,
                    "budget_evals": ev.get("budget_evals"),
                    "mean_nauc": nauc,
                    "median_nauc": ev.get("median_nauc"),
                    "final_norm_score": ev.get("final_norm_score"),
                    "best_objective": ev.get("best_objective"),
                    "seeds": ev.get("seeds", []),
                    "points": ev["convergence_curve"],
                })
        elif ev_type == "rsi_generation_recorded":
            recursive_generations.append({
                "evidence_kind": "recursive_experiment",
                "optimiser_id": opt_id,
                "generation": int(ev.get("generation", 0)),
                "parent_id": ev.get("parent_id"),
                "discovered_by": ev.get("discovered_by"),
                "confirmation_nauc": ev.get("confirmation_nauc"),
                "control_confirmation_nauc": ev.get("control_confirmation_nauc"),
                "outer_evals_used": int(ev.get("outer_evals_used", 0)),
                "inner_evals_used": int(ev.get("inner_evals_used", 0)),
                "verdict": ev.get("verdict"),
                "recorded_at": ev.get("recorded_at"),
            })

    opt_id_set = set(registered.keys()) | {d["optimiser_id"] for d in discoveries}
    verified_discoveries_enabled: list[dict[str, Any]] = []
    for e in entries:
        cited_opt = e.get("optimiser_id") or (e.get("metadata") or {}).get("optimiser_id")
        if cited_opt and str(cited_opt) in opt_id_set and e.get("decision") == "accepted_record":
            verified_discoveries_enabled.append({
                "evidence_kind": "lean_verified_discovery",
                "entry_id": e.get("id"),
                "race_id": e.get("race_id"),
                "case_id": e.get("case_id"),
                "optimiser_id": str(cited_opt),
                "work_cost": e.get("work_cost"),
                "owner_handle": e.get("owner_handle"),
                "recorded_at": e.get("recorded_at"),
            })

    # Load reproducible reference benchmarks & recursive experiment summary read-only
    # (kept strictly separate from community archive `discoveries` and Level 1 records).
    reference_benchmarks: dict[str, Any] | None = None
    recursive_experiment_summary: dict[str, Any] | None = None
    bench_path = REPO_ROOT / "docs" / "rsi_alpha_benchmark_results.json"
    if bench_path.is_file():
        try:
            bdoc = json.loads(bench_path.read_text(encoding="utf-8"))
            reference_benchmarks = {
                "evidence_kind": "reference_benchmark",
                "suite_revision": bdoc.get("suite_revision"),
                "contracts_sha256": bdoc.get("contracts_sha256"),
                "confirmation_salt_sha256": bdoc.get("confirmation_salt_sha256"),
                "order_invariance_verified": bdoc.get("order_invariance_verified"),
                "cubeans_pt_emc": bdoc.get("cubeans_pt_emc"),
                "superseded_revisions": bdoc.get("superseded_revisions") or [],
                "races": {
                    rid: {
                        "suite_digest": rdata.get("suite_digest"),
                        "n_tasks": rdata.get("n_tasks"),
                        "budget_evals": rdata.get("budget_evals"),
                        "seeds": rdata.get("seeds"),
                        "is_proxy": rdata.get("is_proxy"),
                        "discrimination": rdata.get("discrimination"),
                        "results": [
                            {
                                "optimiser": row.get("optimiser"),
                                "kind": row.get("kind"),
                                "mean_nauc": row.get("mean_nauc"),
                                "ci95": row.get("ci95"),
                                "total_wall_seconds": row.get("total_wall_seconds"),
                                "nauc_per_second": row.get("nauc_per_second"),
                                "total_inner_evals": row.get("total_inner_evals", 0),
                            }
                            for row in (rdata.get("results") or [])
                        ],
                    }
                    for rid, rdata in sorted((bdoc.get("race_benchmarks") or {}).items())
                },
            }
            if isinstance(bdoc.get("recursive_experiment"), dict):
                rexp = bdoc["recursive_experiment"]
                recursive_experiment_summary = {
                    "evidence_kind": "recursive_experiment",
                    "verdict": rexp.get("verdict"),
                    "recursion_mechanism": rexp.get("recursion_mechanism"),
                    "confirmation_suite_digest": rexp.get("confirmation_suite_digest"),
                    "dev_inner_suite_digest": rexp.get("dev_inner_suite_digest"),
                    "budgets": rexp.get("budgets"),
                    "generations": rexp.get("generations") or [],
                    "fixed_search_control": rexp.get("fixed_search_control"),
                    "random_search_control": rexp.get("random_search_control"),
                    "conventional_baselines": rexp.get("conventional_baselines"),
                    "gen2_vs_control_confirmation": rexp.get("gen2_vs_control_confirmation"),
                    "final_vs_random_confirmation": rexp.get("final_vs_random_confirmation"),
                    "final_vs_gen0_confirmation": rexp.get("final_vs_gen0_confirmation"),
                    "head_to_head_summary": rexp.get("head_to_head_summary"),
                    "head_to_head_reps": rexp.get("head_to_head_reps") or [],
                    "diagnostics": rexp.get("diagnostics"),
                    "real_rtz_transfer": rexp.get("real_rtz_transfer"),
                    "total_compute_expenditure": rexp.get("total_compute_expenditure"),
                }
        except (OSError, json.JSONDecodeError):
            pass

    return {
        "fixture_mode": "production",
        "banner": None,
        "disclaimer": OPTIMISER_DISCLAIMER,
        "submission_format": ".sbean v2 (#@kind opt)",
        "races": _load_rsi_alpha_races(),
        "levels": DISCOVERY_LEVELS,
        "reference_optimisers": _reference_optimisers_list(),
        "reference_benchmarks": reference_benchmarks,
        "recursive_experiment_summary": recursive_experiment_summary,
        "discoveries": discoveries,
        "confirmed_records": confirmed_records,
        "archived_candidates": archived_candidates,
        "confirmed_incumbents": confirmed_incumbents,
        "convergence_curves": curves,
        "efficiency_over_time": efficiency_over_time,
        "recursive_generations": recursive_generations,
        "verified_discoveries_enabled": verified_discoveries_enabled,
        "lineage": {"nodes": nodes, "edges": edges},
    }


def _build_dev_optimiser_discovery() -> dict[str, Any]:
    from optimisers import benchmarks, evaluator, library

    n03_task = benchmarks.get_n03_optimiser_task()
    curves: list[dict[str, Any]] = []
    for opt_name in ("uniform_random", "local_search", "simulated_annealing"):
        report = evaluator.evaluate_optimiser(
            lambda space, seed, _name=opt_name: library.get_optimiser(_name, space, seed=seed),
            [n03_task],
            budget_evals=48,
            wall_budget_s=5.0,
            seeds=(11, 22, 33),
            optimiser_name=opt_name,
        )
        # Omit volatile wall-clock durations so snapshot SHA-256 stays 100% deterministic.
        curves.append(
            {
                "optimiser_name": opt_name,
                "task_id": n03_task.task_id,
                "suite_digest": report["suite_digest"],
                "budget_evals": report["budget_evals"],
                "seeds": list(report["seeds"]),
                "mean_nauc": report["aggregate"]["mean_nauc"],
                "median_nauc": report["aggregate"]["median_nauc"],
                "mean_final_norm_score": report["aggregate"]["mean_final_norm_score"],
                "best_verified_objective": report["per_family_results"]["N03"][
                    "best_verified_objective"
                ],
                "points": [
                    {"eval": int(pt[0]), "mean_norm_score": float(pt[2])}
                    for pt in report["convergence_curve"]
                ],
                "is_fixture": True,
            }
        )

    discoveries = [
        {
            "id": "fix-opt-001",
            "name": "simulated_annealing [DEV FIXTURE]",
            "parent_id": None,
            "level": 2,
            "track": "eval_count",
            "task_id": n03_task.task_id,
            "median_nauc": curves[2]["median_nauc"],
            "status": "dev_fixture_only",
            "is_fixture": True,
        },
        {
            "id": "fix-opt-002",
            "name": "local_search_baseline [DEV FIXTURE]",
            "parent_id": "fix-opt-001",
            "level": 2,
            "track": "eval_count",
            "task_id": n03_task.task_id,
            "median_nauc": curves[1]["median_nauc"],
            "status": "dev_fixture_only",
            "is_fixture": True,
        },
    ]
    lineage = {
        "nodes": [
            {"id": "seed-uniform-random", "label": "uniform_random (seed)", "level": 2, "is_fixture": True},
            {"id": "fix-opt-001", "label": "simulated_annealing [DEV FIXTURE]", "level": 2, "is_fixture": True},
            {"id": "fix-opt-002", "label": "local_search_baseline [DEV FIXTURE]", "level": 2, "is_fixture": True},
        ],
        "edges": [
            {"from": "seed-uniform-random", "to": "fix-opt-001", "relation": "baseline_comparison"},
            {"from": "fix-opt-001", "to": "fix-opt-002", "relation": "fixture_lineage"},
        ],
    }
    return {
        "fixture_mode": "development_only",
        "banner": DEV_FIXTURE_BANNER,
        "disclaimer": OPTIMISER_DISCLAIMER,
        "levels": DISCOVERY_LEVELS,
        "reference_optimisers": _reference_optimisers_list(),
        "discoveries": discoveries,
        "convergence_curves": curves,
        "lineage": lineage,
    }


def _build_production_performance_evidence() -> dict[str, Any]:
    from bench.scenarios import BENCHMARK_INTEGRITY_DISCLAIMER, FEDERATED_PROTOCOL_VERSION

    return {
        "fixture_mode": "production",
        "banner": None,
        "protocol_version": FEDERATED_PROTOCOL_VERSION,
        "disclaimer": BENCHMARK_INTEGRITY_DISCLAIMER,
        "levels_legend": PERFORMANCE_LEVELS_LEGEND,
        "entries": [],
        "hardware_boards": [],
        "scenarios_summary": {},
    }


def _build_dev_performance_evidence() -> dict[str, Any]:
    from bench.scenarios import (
        BENCHMARK_INTEGRITY_DISCLAIMER,
        FEDERATED_PROTOCOL_VERSION,
        run_all_scenarios,
    )

    sim = run_all_scenarios()
    scenarios = sim["scenarios"]
    entries = [
        {"scenario_id": key, **val, "is_fixture": True}
        for key, val in sorted(scenarios.items())
    ]
    hw_reg = scenarios.get("9_hardware_specific_regression", {})
    hardware_boards = [
        {
            "hardware_config": "H100-SXM5-80GB (bf16) [DEV FIXTURE]",
            "evidence_level": hw_reg.get("h100_level", "T2"),
            "outcome": hw_reg.get("h100_outcome", "reproducibly_faster"),
            "work_record_awarded": False,
            "is_fixture": True,
        },
        {
            "hardware_config": "RTX-3090-24GB (bf16) [DEV FIXTURE]",
            "evidence_level": hw_reg.get("rtx3090_level", "T2"),
            "outcome": hw_reg.get("rtx3090_outcome", "reproducibly_slower"),
            "work_record_awarded": False,
            "is_fixture": True,
        },
    ]
    return {
        "fixture_mode": "development_only",
        "banner": sim["banner"],
        "protocol_version": FEDERATED_PROTOCOL_VERSION,
        "disclaimer": BENCHMARK_INTEGRITY_DISCLAIMER,
        "levels_legend": PERFORMANCE_LEVELS_LEGEND,
        "entries": entries,
        "hardware_boards": hardware_boards,
        "scenarios_summary": scenarios,
    }


def _parse_iso_utc_dt(raw: Any) -> datetime | None:
    if not isinstance(raw, str) or not raw.strip():
        return None
    val = raw.strip()
    if val.endswith("Z"):
        val = val[:-1] + "+00:00"
    try:
        dt = datetime.fromisoformat(val)
    except ValueError:
        return None
    return dt if dt.tzinfo is not None else dt.replace(tzinfo=timezone.utc)


_COMPUTATIONALLY_EXHAUSTED_CASES: frozenset[tuple[str, int, str]] = frozenset(
    {
        # Exact zero-FP LCM component BnB optima (NOT Lean-certified).
        ("ML105", 1, "ML105-1"),
        ("ML105", 1, "ML105-2"),
        ("ML105", 1, "ML105-3"),
        # Exact Held-Karp subset-DP optima (NOT Lean-certified).
        ("ML111", 1, "ML111-1"),
        ("ML111", 1, "ML111-2"),
        ("ML111", 1, "ML111-3"),
        # Degenerate PolyDAGApprox v1 cases hitting literal cost=0 in live ledger.
        ("ML013", 1, "ML013-1"),
        ("ML029", 1, "ML029-1"),
        ("ML029", 1, "ML029-2"),
        ("ML029", 1, "ML029-3"),
        ("ML063", 1, "ML063-1"),
        ("ML063", 1, "ML063-2"),
        ("ML063", 1, "ML063-3"),
        ("ML064", 1, "ML064-1"),
        ("ML064", 1, "ML064-2"),
        ("ML064", 1, "ML064-3"),
    }
)


def _classify_saturation_state(
    *,
    headroom_status: str,
    lifecycle_state: str,
    unique_verified_discoveries: int,
    days_since_improvement: float | None,
    outstanding_verifications: int | None,
    distinct_operators: int,
) -> str:
    """Classify a case into the 8 explicit saturation states (plateau != optimal)."""
    hr = headroom_status.upper()
    lc = lifecycle_state.lower()
    if hr == "PROVEN_OPTIMAL" or lc in ("optimal", "formally_optimal", "globally_optimal"):
        return "PROVEN_OPTIMAL"
    if hr == "VERIFIER_LIMITED" or lc == "verifier_limited":
        return "VERIFIER_LIMITED"
    if hr == "POTENTIALLY_VERIFIER_LIMITED" or (
        distinct_operators >= 2 and days_since_improvement is not None and days_since_improvement >= 3.0
    ):
        return "LOWER_BOUND_PENDING"
    if unique_verified_discoveries >= 2 and days_since_improvement is not None and days_since_improvement >= 3.0:
        return "SEARCH_PLATEAU"
    if (outstanding_verifications is not None and outstanding_verifications > 0) or (
        days_since_improvement is not None and days_since_improvement < 1.0
    ):
        return "ACTIVE_SEARCH"
    if unique_verified_discoveries == 0 and (outstanding_verifications or 0) == 0:
        return "UNEXPLORED"
    if hr == "HEADROOM_DEMONSTRATED":
        return "HEADROOM_DEMONSTRATED"
    return "HEADROOM_UNKNOWN"


def _extract_case_pending_prs(open_prs: Any) -> dict[tuple[str, int, str], int]:
    """Count open PRs per `(race_id, spec_version, case_id)` from GitHub PR payloads."""
    counts: dict[tuple[str, int, str], int] = {}
    if not isinstance(open_prs, list):
        return counts
    pr_case_re = re.compile(r"^\[([A-Z]{1,3}\d{1,3})\s+v(\d+)\s*\(([A-Za-z0-9_-]+)\)\]")
    for pr in open_prs:
        if not isinstance(pr, dict):
            continue
        title = str(pr.get("title") or "").strip()
        m = pr_case_re.match(title)
        if m:
            key = (m.group(1), int(m.group(2)), m.group(3))
            counts[key] = counts.get(key, 0) + 1
    return counts


def _extract_case_issue_notes(
    ri_snapshot: Any,
    now_dt: datetime | None,
) -> tuple[dict[tuple[str, int, str], int], dict[tuple[str, int, str], int]]:
    """Extract `(recent_7d_notes_by_case, negative_result_notes_by_case)` from `research_issues_snapshot.json`."""
    recent_7d: dict[tuple[str, int, str], int] = {}
    neg_notes: dict[tuple[str, int, str], int] = {}
    if not isinstance(ri_snapshot, dict):
        return recent_7d, neg_notes
    for iss in ri_snapshot.get("issues") or []:
        if not isinstance(iss, dict):
            continue
        rid = str(iss.get("race_id") or "").strip()
        sv = int(iss.get("spec_version") or 1)
        cid = str(iss.get("case_id") or "").strip()
        if not rid or not cid:
            continue
        key = (rid, sv, cid)
        for note in iss.get("recent_notes") or []:
            if not isinstance(note, dict):
                continue
            tag = str(note.get("tag") or "").upper()
            if "NEGATIVE" in tag or "UNSUCCESSFUL" in tag:
                neg_notes[key] = neg_notes.get(key, 0) + 1
            if now_dt is not None:
                ndt = _parse_iso_utc_dt(note.get("timestamp_utc") or note.get("updated_utc"))
                if ndt is not None and 0.0 <= (now_dt - ndt).total_seconds() <= 7 * 86400:
                    recent_7d[key] = recent_7d.get(key, 0) + 1
    return recent_7d, neg_notes


def _attach_task_index(
    snapshot: dict[str, Any],
    *,
    events: list[dict[str, Any]] | None = None,
    open_prs: list[dict[str, Any]] | None = None,
    research_issues_snapshot: dict[str, Any] | None = None,
) -> dict[str, Any]:
    from worker.selector import (
        SUPPORTED_SEARCH_ADAPTERS,
        TASK_INDEX_SCHEMA_VERSION,
        build_task_index_from_snapshot,
    )

    if snapshot.get("fixture_mode") != "production":
        task_index = build_task_index_from_snapshot(
            snapshot,
            snapshot_sha256=None,
            generated_at=snapshot["generated_at"],
        )
        snapshot["task_index"] = task_index
        return snapshot

    # Build evidence-derived telemetry strictly from verified ledger events & optional live inputs.
    now_dt = _parse_iso_utc_dt(snapshot.get("generated_at"))
    src_events = events if events is not None else [
        e for e in (snapshot.get("entries") or []) if isinstance(e, dict) and not e.get("is_fixture")
    ]
    by_case_events: dict[tuple[str, int, str], list[dict[str, Any]]] = {}
    for ev in src_events:
        if not isinstance(ev, dict):
            continue
        if ev.get("proof_verified") is False:
            continue
        rid_e = str(ev.get("race_id") or "").strip()
        sv_e = int(ev.get("spec_version") or 1)
        cid_e = str(ev.get("case_id") or "").strip()
        if not rid_e or not cid_e:
            c_costs = ev.get("case_costs")
            if isinstance(c_costs, dict) and len(c_costs) == 1:
                cid_e = next(iter(c_costs.keys()))
        if rid_e and cid_e:
            by_case_events.setdefault((rid_e, sv_e, cid_e), []).append(ev)

    has_open_prs = isinstance(open_prs, list)
    pending_by_case = _extract_case_pending_prs(open_prs) if has_open_prs else {}
    has_ri_snap = isinstance(research_issues_snapshot, dict)
    ri_recent_7d, ri_neg_notes = _extract_case_issue_notes(research_issues_snapshot, now_dt) if has_ri_snap else ({}, {})
    gpu_enabled = bool(
        ((snapshot.get("capabilities") or {}).get("capabilities") or {})
        .get("gpu_benchmarking", {})
        .get("enabled_in_production", False)
    )

    # Map race -> verifier_class (checker_family) and case/race difficulty_tier from open_races.json if present.
    from tools.assignment_diversity import build_diverse_recommendations, parse_difficulty_tier

    verifier_class_by_race: dict[str, str] = {}
    race_diff_by_id: dict[str, int | None] = {}
    case_diff_by_key: dict[tuple[str, str], int | None] = {}
    if DEFAULT_OPEN_RACES_PATH.is_file():
        try:
            or_doc = json.loads(DEFAULT_OPEN_RACES_PATH.read_text(encoding="utf-8"))
            for or_r in or_doc.get("races") or []:
                if isinstance(or_r, dict) and or_r.get("race_id"):
                    or_rid = str(or_r["race_id"])
                    verifier_class_by_race[or_rid] = str(or_r.get("checker_family") or "unknown")
                    r_dt = parse_difficulty_tier(or_r.get("difficulty_tier"), or_r.get("difficulty"))
                    race_diff_by_id[or_rid] = r_dt
                    for or_c in or_r.get("cases") or []:
                        if isinstance(or_c, dict) and or_c.get("case_id"):
                            c_dt = parse_difficulty_tier(
                                or_c.get("difficulty_tier"),
                                or_c.get("difficulty") or or_r.get("difficulty"),
                            )
                            case_diff_by_key[(or_rid, str(or_c["case_id"]))] = c_dt if c_dt is not None else r_dt
        except (OSError, json.JSONDecodeError):
            pass

    # Production Rule B: strictly include ONLY bot_eligible == True cases of active open races.
    fam_domain_by_id = {
        str(f.get("id")): str(f.get("domain") or "General computing")
        for f in snapshot.get("families", [])
        if isinstance(f, dict) and f.get("id")
    }
    _HEADROOM_PRIORITY_TIER = {
        "HEADROOM_DEMONSTRATED": 0,
        "HEADROOM_UNKNOWN": 1,
        "POTENTIALLY_VERIFIER_LIMITED": 2,
    }
    _EXCLUDED_HEADROOM = frozenset({"PROVEN_OPTIMAL", "VERIFIER_LIMITED"})
    _EXCLUDED_SS = frozenset({"formally_optimal", "globally_optimal", "verifier_limited", "closed"})
    raw_tasks: list[tuple[int, int, str, str, str, dict[str, Any]]] = []
    state_counts: dict[str, int] = {}
    by_family: dict[str, dict[str, Any]] = {}
    by_verifier: dict[str, dict[str, Any]] = {}
    total_verified_discoveries = 0

    for race in snapshot.get("open_races", []):
        if not isinstance(race, dict):
            continue
        if race.get("status") != "open" or race.get("record_enabled") is not True:
            continue
        if str(race.get("lifecycle_state", "open")) != "open":
            continue
        if race.get("bot_eligible") is False:
            continue
        rid = str(race["id"])
        spec_ver = int(race.get("spec_version") or 1)
        family = str(race.get("family") or "General")[:128]
        raw_domain = race.get("domain")
        if isinstance(raw_domain, str) and raw_domain.strip():
            domain = raw_domain.strip()[:64]
        elif race.get("source") == "ml_frontier" or re.fullmatch(r"ML\d{3}", rid):
            domain = "Machine learning"
        else:
            domain = fam_domain_by_id.get(rid, "General computing")[:64]
        v_class = str(race.get("checker_family") or verifier_class_by_race.get(rid) or "unknown")
        work_unit = str(race["work_unit"])[:256] if isinstance(race.get("work_unit"), str) else None
        has_adapter = rid in SUPPORTED_SEARCH_ADAPTERS
        cincs = race.get("case_incumbents") or {}
        assignable = race.get("assignable_case_ids") or []
        for cid in assignable:
            cinfo = cincs.get(cid)
            if not isinstance(cinfo, dict) or cinfo.get("bot_eligible") is not True:
                continue
            hr_status = str(cinfo.get("headroom_status") or "HEADROOM_UNKNOWN")
            ss_status = str(cinfo.get("search_space_status") or "open").lower()
            if hr_status in _EXCLUDED_HEADROOM or ss_status in _EXCLUDED_SS:
                continue
            ckey = (rid, spec_ver, str(cid))
            cevts = by_case_events.get(ckey, [])
            unique_disc = len(cevts)
            total_verified_discoveries += unique_disc
            first_imp = 1 if unique_disc >= 1 else 0
            subseq_imp = max(0, unique_disc - 1)
            owner_ids = {
                str(ev.get("owner_id"))
                for ev in cevts
                if ev.get("owner_id") is not None and str(ev.get("owner_id")).strip()
            }
            distinct_ops = len(owner_ids)
            methods = {
                str(ev.get("authorship_mode") or ev.get("method") or "").strip().lower()
                for ev in cevts
                if str(ev.get("authorship_mode") or ev.get("method") or "").strip()
            }
            method_div: int | None = len(methods) if unique_disc > 0 else (0 if src_events else None)
            ts_list = [
                dt
                for dt in (_parse_iso_utc_dt(ev.get("recorded_at") or ev.get("timestamp_utc")) for ev in cevts)
                if dt is not None
            ]
            last_dt = max(ts_list) if ts_list else None
            last_iso = last_dt.strftime("%Y-%m-%dT%H:%M:%SZ") if last_dt else None
            days_since: float | None = (
                round(max(0.0, (now_dt - last_dt).total_seconds() / 86400.0), 3)
                if (now_dt is not None and last_dt is not None)
                else None
            )
            recent_disc_7d = sum(
                1 for dt in ts_list if now_dt is not None and 0.0 <= (now_dt - dt).total_seconds() <= 7 * 86400
            )
            pending_cnt: int | None = pending_by_case.get(ckey, 0) if has_open_prs else None
            recent_act: int | None = (
                (recent_disc_7d + ri_recent_7d.get(ckey, 0))
                if (now_dt is not None and (has_ri_snap or unique_disc > 0))
                else (recent_disc_7d if now_dt is not None and src_events else None)
            )
            prior_neg: int | None = ri_neg_notes.get(ckey, 0) if has_ri_snap else None
            missing_repro: int | None = 0 if gpu_enabled else None

            b_cost = cinfo.get("baseline_cost")
            r_cost = cinfo.get("reference_cost")
            i_cost = cinfo.get("cost")
            eff_base = b_cost if isinstance(b_cost, int) and not isinstance(b_cost, bool) else None
            eff_ref = r_cost if isinstance(r_cost, int) and not isinstance(r_cost, bool) else None
            eff_inc = i_cost if isinstance(i_cost, int) and not isinstance(i_cost, bool) else eff_base
            abs_imp = (eff_base - eff_inc) if (eff_base is not None and eff_inc is not None) else None
            ref_imp = (eff_ref - eff_inc) if (eff_ref is not None and eff_inc is not None) else None
            rel_imp = (
                round(100.0 * abs_imp / eff_base, 3)
                if (abs_imp is not None and eff_base is not None and eff_base > 0)
                else None
            )
            lb_raw = cinfo.get("lower_bound")
            lb_val = lb_raw if isinstance(lb_raw, int) and not isinstance(lb_raw, bool) else None
            rem_gap = (
                (eff_inc - lb_val)
                if (lb_val is not None and eff_inc is not None and eff_inc >= lb_val)
                else None
            )
            gap_pct = (
                round(100.0 * rem_gap / eff_inc, 3)
                if (rem_gap is not None and eff_inc is not None and eff_inc > 0)
                else (0.0 if (rem_gap == 0 and eff_inc == 0) else None)
            )
            if (rid, spec_ver, str(cid)) in _COMPUTATIONALLY_EXHAUSTED_CASES or (
                eff_inc is not None and eff_inc == 0
            ):
                sat_state = "COMPUTATIONALLY_EXHAUSTED"
            else:
                sat_state = _classify_saturation_state(
                    headroom_status=hr_status,
                    lifecycle_state=str(cinfo.get("lifecycle_state") or "open"),
                    unique_verified_discoveries=unique_disc,
                    days_since_improvement=days_since,
                    outstanding_verifications=pending_cnt,
                    distinct_operators=distinct_ops,
                )
            state_counts[sat_state] = state_counts.get(sat_state, 0) + 1
            for bucket_map, bkey in ((by_family, family), (by_verifier, v_class)):
                b = bucket_map.setdefault(
                    bkey,
                    {
                        "assignable_cases": 0,
                        "unexplored_cases": 0,
                        "verified_cases": 0,
                        "unique_verified_discoveries": 0,
                        "pending_verifications": 0 if has_open_prs else None,
                    },
                )
                b["assignable_cases"] += 1
                if unique_disc == 0:
                    b["unexplored_cases"] += 1
                else:
                    b["verified_cases"] += 1
                b["unique_verified_discoveries"] += unique_disc
                if has_open_prs and pending_cnt is not None:
                    b["pending_verifications"] = int(b["pending_verifications"] or 0) + pending_cnt

            rem = 0.5
            if eff_base and eff_inc is not None and eff_base > 0:
                rem = max(0.0, min(1.0, eff_inc / eff_base))
            if hr_status == "HEADROOM_DEMONSTRATED":
                score = 0.78 + 0.14 * rem + (0.08 if has_adapter else 0.0)
            elif hr_status == "HEADROOM_UNKNOWN":
                score = 0.45 + 0.20 * rem + (0.07 if has_adapter else 0.0)
            else:
                score = 0.25 + 0.15 * rem + (0.04 if has_adapter else 0.0)
            # Deprioritize computationally exhausted cases in automatic assignment (keep manually accessible
            # and open for formal lower-bound certificates; never mark PROVEN_OPTIMAL without a Lean proof).
            if sat_state == "COMPUTATIONALLY_EXHAUSTED":
                score = 0.05
                sub_tier = 3
                tier = 9
            else:
                # Prefer unexplored and zero-pending-PR cases cleanly.
                sub_tier = 0 if (unique_disc == 0 and (pending_cnt or 0) == 0) else (1 if (pending_cnt or 0) == 0 else 2)
                tier = _HEADROOM_PRIORITY_TIER.get(hr_status, 2)
            eff_diff_tier = parse_difficulty_tier(
                cinfo.get("difficulty_tier") if cinfo.get("difficulty_tier") is not None else case_diff_by_key.get((rid, str(cid))),
                cinfo.get("difficulty") or race.get("difficulty"),
            )
            if eff_diff_tier is None:
                eff_diff_tier = parse_difficulty_tier(
                    race.get("difficulty_tier") if race.get("difficulty_tier") is not None else race_diff_by_id.get(rid),
                    race.get("difficulty"),
                )
            task_item: dict[str, Any] = {
                "task_id": f"{cid}-v{spec_ver}",
                "race_id": rid,
                "case_id": str(cid),
                "spec_version": spec_ver,
                "checker_family": v_class,
                "family": family,
                "domain": domain,
                "difficulty_tier": eff_diff_tier,
                "phase": "open",
                "status": "open",
                "record_enabled": True,
                "dispatch_enabled": bool(race.get("dispatch_enabled", False)),
                "bot_eligible": True,
                "headroom_status": hr_status,
                "saturation_state": sat_state,
                "hardware_class": "cpu-only",
                "has_search_adapter": has_adapter,
                "headroom_score": round(max(0.0, min(1.0, score)), 4),
                "exploration_count": unique_disc,
                "unique_verified_discoveries": unique_disc,
                "first_improvement_count": first_imp,
                "subsequent_improvement_count": subseq_imp,
                "absolute_improvement": abs_imp,
                "relative_improvement_pct": rel_imp,
                "last_improvement_utc": last_iso,
                "days_since_improvement": days_since,
                "distinct_operators": distinct_ops,
                "search_method_diversity": method_div,
                "verified_lower_bound": lb_val,
                "remaining_provable_gap": rem_gap,
                "optimality_gap_pct": gap_pct,
                "remaining_headroom_status": cinfo.get("remaining_headroom_status"),
                "verifier_limited_evidence": bool(hr_status in ("VERIFIER_LIMITED", "POTENTIALLY_VERIFIER_LIMITED")),
                "outstanding_verifications": pending_cnt,
                "missing_reproductions": missing_repro,
                "baseline_cost": eff_base,
                "reference_cost": eff_ref,
                "incumbent_cost": eff_inc,
                "historical_improvement_vs_reference": ref_imp,
                "headroom_note": cinfo.get("headroom_note"),
                "work_unit": work_unit,
                "blockers": [],
                "revoked": False,
                "is_tutorial": False,
                "prior_unsuccessful_attempts": prior_neg,
                "recent_activity_count": recent_act,
                "estimated_compute_units": 10,
            }
            raw_tasks.append((tier, sub_tier, domain, family, str(cid), task_item))

    # Reconcile snapshot["saturation_summary"] and snapshot["inventory_health"] authoritatively
    # from live task_index / state_counts / counts so no stale saturation_registry.json numbers
    # can ever contradict by_state or assignable denominators.
    sat_sum = dict(snapshot.get("saturation_summary") or {})
    counts_live = snapshot.get("counts") if isinstance(snapshot.get("counts"), dict) else {}
    assignable_live = len(raw_tasks)
    exhausted_live = int(state_counts.get("COMPUTATIONALLY_EXHAUSTED", 0))
    no_record_live = int(sum(1 for row in raw_tasks if int(row[5]["unique_verified_discoveries"]) == 0))
    sat_sum["assignable_cases"] = assignable_live
    sat_sum["open_search_ready"] = assignable_live - exhausted_live
    sat_sum["search_plateau"] = int(state_counts.get("SEARCH_PLATEAU", 0))
    sat_sum["lower_bound_pending"] = int(state_counts.get("LOWER_BOUND_PENDING", 0))
    sat_sum["verifier_limited"] = int(counts_live.get("verifier_limited_cases", sat_sum.get("verifier_limited", 0)) or 0)
    sat_sum["formally_optimal"] = int(counts_live.get("formally_optimal_cases", sat_sum.get("formally_optimal", 0)) or 0)
    sat_sum["unexplored"] = int(state_counts.get("UNEXPLORED", 0))
    sat_sum["unexplored_no_record"] = no_record_live
    sat_sum["unattempted"] = no_record_live
    sat_sum["active_search"] = int(state_counts.get("ACTIVE_SEARCH", 0))
    sat_sum["headroom_demonstrated"] = int(state_counts.get("HEADROOM_DEMONSTRATED", 0))
    sat_sum["headroom_unknown"] = int(state_counts.get("HEADROOM_UNKNOWN", 0))
    sat_sum["unique_verified_discoveries"] = int(total_verified_discoveries)
    sat_sum["by_state"] = dict(sorted(state_counts.items()))
    sat_sum["by_family"] = dict(sorted(by_family.items()))
    sat_sum["by_verifier_class"] = dict(sorted(by_verifier.items()))
    sat_sum["telemetry_sources"] = {
        "verified_ledger": bool(src_events),
        "open_prs_snapshot": has_open_prs,
        "research_issues_snapshot": has_ri_snap,
        "gpu_benchmarking_enabled": gpu_enabled,
    }
    snapshot["saturation_summary"] = sat_sum
    if isinstance(snapshot.get("inventory_health"), dict):
        snapshot["inventory_health"]["active_open"] = sat_sum["open_search_ready"]
        snapshot["inventory_health"]["assignable_cases"] = assignable_live

    # Enrich snapshot.counts with authoritative lifecycle & saturation counters (unknown stays None, never 0).
    all_open_arr = [r for r in (snapshot.get("open_races") or []) if isinstance(r, dict)]
    active_open_arr = [
        r for r in all_open_arr
        if str(r.get("lifecycle_state") or "open") == "open" and r.get("headroom_status") != "PROVEN_OPTIMAL"
    ]
    solved_arr = [a for a in (snapshot.get("solved_archive") or []) if isinstance(a, dict)]
    hist_race_keys = {(str(r["id"]), int(r.get("spec_version") or 1)) for r in all_open_arr} | {
        (str(a["race_id"]), int(a.get("spec_version") or 1)) for a in solved_arr
    }
    active_race_keys = {(str(r["id"]), int(r.get("spec_version") or 1)) for r in active_open_arr}
    hist_case_keys: set[tuple[str, int, str]] = set()
    active_open_case_keys: set[tuple[str, int, str]] = set()
    for r in all_open_arr:
        rid_r = str(r["id"])
        sv_r = int(r.get("spec_version") or 1)
        is_act = (rid_r, sv_r) in active_race_keys
        cincs_r = r.get("case_incumbents") or {}
        for cs in (r.get("cases") or []):
            if not isinstance(cs, dict) or not cs.get("case_id"):
                continue
            cid_r = str(cs["case_id"])
            hist_case_keys.add((rid_r, sv_r, cid_r))
            if is_act:
                ci_r = cincs_r.get(cid_r) or {}
                hr_r = str(ci_r.get("headroom_status") or cs.get("headroom_status") or "")
                ss_r = str(ci_r.get("search_space_status") or cs.get("search_space_status") or "open").lower()
                if hr_r != "PROVEN_OPTIMAL" and ss_r not in ("formally_optimal", "globally_optimal"):
                    active_open_case_keys.add((rid_r, sv_r, cid_r))
    for a in solved_arr:
        ar_id = str(a["race_id"])
        ar_sv = int(a.get("spec_version") or 1)
        for ac in (a.get("cases") or []):
            if isinstance(ac, dict) and ac.get("case_id"):
                hist_case_keys.add((ar_id, ar_sv, str(ac["case_id"])))
    verified_entries_all = [
        e for e in (snapshot.get("entries") or [])
        if isinstance(e, dict)
        and e.get("decision") == "accepted_record"
        and e.get("status") == "verified"
        and not e.get("is_fixture")
        and not e.get("withdrawn_reason")
    ]
    hist_disc_races = {
        (str(e["race_id"]), int(e.get("spec_version") or 1))
        for e in verified_entries_all
        if e.get("race_id")
    }
    act_disc_races = hist_disc_races & active_race_keys
    verified_case_keys: set[tuple[str, int, str]] = set()
    for e in verified_entries_all:
        rid_e = str(e.get("race_id") or "")
        sv_e = int(e.get("spec_version") or 1)
        cid_e = str(e.get("case_id") or "")
        if not cid_e and isinstance(e.get("case_costs"), dict):
            for ck in e["case_costs"]:
                verified_case_keys.add((rid_e, sv_e, str(ck)))
        elif rid_e and cid_e:
            verified_case_keys.add((rid_e, sv_e, cid_e))
    open_with_rec = active_open_case_keys & verified_case_keys
    open_pending_only: int | None = None
    open_unattempted: int | None = None
    if has_open_prs:
        pending_case_keys = {k for k, v in pending_by_case.items() if v > 0 and k in active_open_case_keys}
        open_pending_only = len(pending_case_keys - open_with_rec)
        open_unattempted = len(active_open_case_keys - open_with_rec - pending_case_keys)
    counts_ref = snapshot.get("counts")
    if isinstance(counts_ref, dict):
        counts_ref["raw_catalogue_entries"] = len(all_open_arr)
        counts_ref["total_historical_races"] = len(hist_race_keys)
        counts_ref["total_historical_cases"] = len(hist_case_keys)
        counts_ref["archived_optimal_races"] = len(solved_arr)
        counts_ref["open_cases_with_verified_record"] = len(open_with_rec)
        counts_ref["open_cases_pending_only"] = open_pending_only
        counts_ref["open_cases_unattempted"] = open_unattempted
        counts_ref["historical_discovery_bearing_races"] = len(hist_disc_races)
        counts_ref["active_discovery_bearing_races"] = len(act_disc_races)
        counts_ref["historical_verified_discoveries"] = len(verified_entries_all)

    # Diversity interleaving within each headroom priority tier (round-robin across families).
    tasks: list[dict[str, Any]] = []
    for tier in (0, 1, 2, 9):
        tier_rows = [row for row in raw_tasks if row[0] == tier]
        by_fam: dict[str, list[tuple[int, int, str, str, str, dict[str, Any]]]] = {}
        for row in sorted(tier_rows, key=lambda r: (r[1], r[2], r[3], r[4])):
            by_fam.setdefault(row[3], []).append(row)
        fam_keys = sorted(by_fam)
        round_idx = 0
        while True:
            added = False
            for fk in fam_keys:
                bucket = by_fam[fk]
                if round_idx < len(bucket):
                    tasks.append(bucket[round_idx][5])
                    added = True
            if not added:
                break
            round_idx += 1

    snapshot["task_index"] = {
        "schema_version": TASK_INDEX_SCHEMA_VERSION,
        "generated_at": snapshot["generated_at"],
        "snapshot_sha256": None,
        "source_fixture_mode": "production",
        "intake_paused": bool(snapshot.get("intake_paused", False)),
        "tasks": tasks,
        "diverse_recommendations": build_diverse_recommendations(
            tasks,
            generated_at=snapshot["generated_at"],
        ),
    }
    return snapshot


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


def _latest_scientific_record_utc(events: list[dict[str, Any]]) -> str | None:
    """Return the latest ISO-8601 UTC timestamp from verified ledger events, or None when empty."""
    stamps: list[str] = []
    for ev in events:
        if not isinstance(ev, dict):
            continue
        ts = ev.get("timestamp_utc") or ev.get("recorded_at")
        if isinstance(ts, str) and ts.endswith("Z"):
            stamps.append(ts)
    return max(stamps) if stamps else None


def _build_readiness_summary(
    *,
    readiness_matrix_path: Path = DEFAULT_READINESS_MATRIX_PATH,
) -> dict[str, dict[str, Any]]:
    """Build compact per-race readiness & exclusion map from readiness_matrix.json and packages."""
    import tomllib

    summary: dict[str, dict[str, Any]] = {}

    if readiness_matrix_path.is_file():
        doc = json.loads(readiness_matrix_path.read_text(encoding="utf-8"))
        rows: list[dict[str, Any]] = []
        if isinstance(doc, dict):
            for key in ("races", "entries", "rows"):
                val = doc.get(key)
                if isinstance(val, list):
                    rows = [r for r in val if isinstance(r, dict)]
                    break
            if not rows and isinstance(doc.get("by_race_id"), dict):
                rows = [r for r in doc["by_race_id"].values() if isinstance(r, dict)]
        for row in rows:
            rid = str(row.get("race_id", "")).strip()
            if not rid:
                continue
            status = str(
                row.get("readiness_status")
                or row.get("status")
                or row.get("audit_status")
                or "draft"
            )
            excl = row.get("exclusion_reason") or row.get("demotion_reason")
            repair = row.get("required_repair")
            act = row.get("activation_status")
            note = row.get("summary") or row.get("notes")
            entry: dict[str, Any] = {
                "race_id": rid,
                "readiness_status": status,
                "exclusion_reason": str(excl) if excl is not None else None,
                "required_repair": str(repair) if repair is not None else None,
                "summary": str(note) if note is not None else None,
            }
            if type(row.get("spec_version")) is int and row["spec_version"] >= 1:
                entry["spec_version"] = int(row["spec_version"])
            if isinstance(act, str) and act.strip():
                entry["activation_status"] = act.strip()
            summary[rid] = entry

    # Fill in any demoted package metadata from challenge.toml + evidence_record.json
    # when not yet covered by readiness_matrix.json.
    _REPAIR_HINTS: dict[str, str] = {
        "semantic_proxy_excluded": "Replace the proxy model with a domain-faithful Lean 4.14.0 semantic verifier matching the stated mathematical task.",
        "cost_metric_mismatch": "Align the Lean 4.14.0 verified cost metric with the stated work unit before reopening.",
        "output_witness_only": "Replace the fixed-instance output witness with an operation-counting algorithm verifier in Lean 4.14.0.",
    }
    for toml_path in sorted((REPO_ROOT / "challenges").glob("*/*/challenge.toml")):
        try:
            meta = tomllib.loads(toml_path.read_text(encoding="utf-8"))
        except Exception:
            continue
        rid = str(meta.get("race_id", "")).strip()
        if not rid or rid in summary:
            continue
        act = str(meta.get("activation_status", "draft")).strip()
        if act == "open":
            continue
        ev_path = toml_path.parent / "evidence_record.json"
        demotion_code: str | None = None
        if ev_path.is_file():
            try:
                ev_doc = json.loads(ev_path.read_text(encoding="utf-8"))
                raw_dr = ev_doc.get("demotion_reason")
                if isinstance(raw_dr, str) and raw_dr.strip():
                    demotion_code = raw_dr.strip()
            except Exception:
                pass
        blockers = meta.get("blockers") or []
        blocker_text = str(blockers[0]).strip() if isinstance(blockers, list) and blockers else None
        if demotion_code or (blocker_text and any(k in blocker_text for k in _REPAIR_HINTS)):
            if demotion_code is None and blocker_text:
                demotion_code = blocker_text.split(":", 1)[0].strip()
            ver_str = str(meta.get("version", "v1")).lstrip("v")
            spec_ver = int(ver_str) if ver_str.isdigit() else 1
            summary[rid] = {
                "race_id": rid,
                "spec_version": spec_ver,
                "readiness_status": f"demoted_{demotion_code}" if demotion_code else "demoted_draft",
                "activation_status": act,
                "exclusion_reason": blocker_text or demotion_code,
                "required_repair": _REPAIR_HINTS.get(
                    demotion_code or "",
                    "Provide a domain-faithful Lean 4.14.0 verifier and matching cost metric before reopening.",
                ),
                "summary": f"Demoted to draft pending domain-faithful Lean verification ({rid} v{spec_ver}).",
            }
    return dict(sorted(summary.items()))


def _compute_counts(
    families: list[dict[str, Any]],
    tutorials: list[dict[str, Any]],
    open_races: list[dict[str, Any]],
    *,
    classical_backlog: dict[str, Any] | None = None,
    family_aliases: dict[str, Any] | None = None,
    solved_archive: list[dict[str, Any]] | None = None,
    ml_frontier_total_families: int | None = None,
    ml_frontier_roadmap_families: int | None = None,
    ml_frontier_gen2_families: int | None = None,
) -> dict[str, int]:
    ml_count = sum(1 for f in families if f.get("domain") == "Machine learning")
    general_count = sum(1 for f in families if f.get("domain") == "General computing")
    collections = {f["family"] for f in families}
    total_cases = sum(len(f.get("cases", [])) for f in families)
    active_races = [r for r in open_races if str(r.get("lifecycle_state", "open")) == "open"]
    optimal_races = [r for r in open_races if str(r.get("lifecycle_state", "open")) == "optimal"]
    timing_only_count = sum(1 for r in active_races if r.get("status") == "timing_only")
    primary_open = sum(1 for r in active_races if r.get("source", "primary") == "primary")
    classical_open = sum(1 for r in active_races if r.get("source") == "classical")
    ml_frontier_open = sum(1 for r in active_races if r.get("source") == "ml_frontier")
    primary_optimal = sum(1 for r in optimal_races if r.get("source", "primary") == "primary")
    draft_count = sum(1 for f in families if f.get("publication") == "draft")
    classical_proposals = (classical_backlog or {}).get("proposals", [])
    classical_backlog_ids = {
        str(p["id"]).replace("-", "")
        for p in classical_proposals
        if isinstance(p, dict) and p.get("id")
    }
    classical_backlog_open = sum(
        1 for r in active_races
        if r.get("source") == "classical" and str(r.get("id")) in classical_backlog_ids
    )
    classical_total = len(classical_proposals)
    classical_draft = max(0, classical_total - classical_backlog_open)
    formally_optimal_cases = 0
    verifier_limited_cases = 0
    potentially_verifier_limited_cases = 0
    assignable_cases = 0
    total_open_array_cases = sum(len(r.get("cases", [])) for r in open_races)
    has_case_incumbents = any(isinstance(r.get("case_incumbents"), dict) for r in open_races)
    for r in open_races:
        if isinstance(r.get("assignable_case_ids"), list):
            assignable_cases += len(r["assignable_case_ids"])
        cincs = r.get("case_incumbents")
        if isinstance(cincs, dict):
            for cinfo in cincs.values():
                if not isinstance(cinfo, dict):
                    continue
                st = cinfo.get("search_space_status")
                hr = cinfo.get("headroom_status")
                if hr == "PROVEN_OPTIMAL" or st in ("formally_optimal", "globally_optimal"):
                    formally_optimal_cases += 1
                elif st == "verifier_limited" or hr == "VERIFIER_LIMITED":
                    verifier_limited_cases += 1
                elif st == "potentially_verifier_limited" or hr == "POTENTIALLY_VERIFIER_LIMITED":
                    potentially_verifier_limited_cases += 1
    open_competitive_cases = (
        max(0, total_open_array_cases - formally_optimal_cases)
        if has_case_incumbents
        else total_open_array_cases
    )
    alias_count = len((family_aliases or {}).get("aliases", {}))
    solved_count = len(solved_archive) if solved_archive is not None else len(optimal_races)
    if primary_optimal and draft_count == (len(families) - primary_open - primary_optimal):
        primary_draft_val = draft_count
    else:
        primary_draft_val = draft_count
    counts_out: dict[str, int] = {
        "open_races": len(active_races),
        "primary_families_total": len(families),
        "primary_open_families": primary_open,
        "primary_draft_families": primary_draft_val,
        "classical_proposals_total": classical_total,
        "classical_open_families": classical_open,
        "classical_draft_proposals": classical_draft,
        "open_competitive_cases": open_competitive_cases,
        "assignable_cases": assignable_cases,
        "formally_optimal_cases": formally_optimal_cases,
        "solved_challenges": solved_count,
        "verifier_limited_cases": verifier_limited_cases,
        "potentially_verifier_limited_cases": potentially_verifier_limited_cases,
        "aliases": alias_count,
        "timing_only_races": timing_only_count,
        "draft_families": primary_draft_val,
        "ml_families": ml_count,
        "general_families": general_count,
        "collections": len(collections),
        "total_cases": total_cases,
        "tutorials": len(tutorials),
    }
    if ml_frontier_total_families is not None:
        counts_out["ml_frontier_open_count"] = ml_frontier_open
        counts_out["ml_frontier_total_families"] = int(ml_frontier_total_families)
        if ml_frontier_roadmap_families is not None:
            counts_out["ml_frontier_roadmap_families"] = int(ml_frontier_roadmap_families)
        if ml_frontier_gen2_families is not None:
            counts_out["ml_frontier_gen2_families"] = int(ml_frontier_gen2_families)
    return counts_out


def _load_classical_and_aliases(
    registry: dict[str, Any],
) -> tuple[dict[str, Any], dict[str, Any]]:
    from challenges.classical.validator import (
        load_aliases,
        load_backlog,
        validate_aliases,
        validate_backlog,
    )

    aliases_doc = load_aliases(DEFAULT_ALIASES_PATH)
    backlog_doc = load_backlog(DEFAULT_CLASSICAL_BACKLOG_PATH)
    validate_backlog(backlog_doc, registry=registry)
    validate_aliases(aliases_doc, registry=registry, backlog=backlog_doc)
    return aliases_doc, backlog_doc


def _build_expansion_artifacts(
    *,
    proposal_map_path: Path = DEFAULT_PROPOSAL_MAP_PATH,
    coverage_audit_path: Path = DEFAULT_COVERAGE_AUDIT_PATH,
) -> tuple[dict[str, Any], bytes, str]:
    """Validate and package expansion proposal_map + coverage_audit into a split bundle."""
    from challenges.expansion.validator import (
        load_coverage_audit,
        load_proposal_map,
        validate_coverage_audit,
        validate_proposal_map,
    )

    proposal_map = load_proposal_map(proposal_map_path)
    coverage_audit = load_coverage_audit(coverage_audit_path)
    validate_proposal_map(proposal_map)
    validate_coverage_audit(coverage_audit)

    catalogue_doc = {
        "schema_version": "rtz-expansion-catalogue-v1",
        "proposal_map": proposal_map,
        "coverage_audit": coverage_audit,
    }
    catalogue_bytes = (
        json.dumps(catalogue_doc, separators=(",", ":"), ensure_ascii=False, sort_keys=False)
        + "\n"
    ).encode("utf-8")
    if len(catalogue_bytes) > MAX_EXPANSION_CATALOGUE_BYTES:
        raise RuntimeError(
            f"Expansion catalog exceeds 300 KiB cap: "
            f"{len(catalogue_bytes)} > {MAX_EXPANSION_CATALOGUE_BYTES} bytes"
        )
    catalogue_sha256 = _sha256_bytes(catalogue_bytes)

    pilots: list[dict[str, Any]] = []
    for entry in proposal_map["proposals"]:
        if entry.get("pilot_module") and entry.get("duplicate_of") is None:
            pilots.append(
                {
                    "proposal_id": entry["proposal_id"],
                    "title": entry["title"],
                    "priority": entry["priority"],
                    "domain": entry["domain"],
                    "pilot_module": entry["pilot_module"],
                    "maturity_level": int(entry["maturity_level"]),
                    "test_evidence_status": entry["test_evidence_status"],
                    "aliases": list(entry.get("aliases", [])),
                    "related_existing_ids": list(entry.get("related_existing_ids", [])),
                }
            )

    expansion_summary: dict[str, Any] = {
        "schema_version": "rtz-expansion-summary-v1",
        "catalogue_file": "expansion-catalogue.json",
        "catalogue_sha256": catalogue_sha256,
        "total_proposal_ids": int(proposal_map["total_proposal_ids"]),
        "unique_canonical_count": int(proposal_map["unique_canonical_count"]),
        "duplicate_count": int(proposal_map["duplicate_count"]),
        "backward_contracts": int(coverage_audit["baseline"]["backward_contracts"]),
        "counts": dict(proposal_map["counts"]),
        "pilots": pilots,
    }
    return expansion_summary, catalogue_bytes, catalogue_sha256


def _compact_thread_rows(raw: Any) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    items = raw.get("threads", []) if isinstance(raw, dict) else (raw if isinstance(raw, list) else [])
    for item in items:
        if not isinstance(item, dict):
            continue
        url = item.get("url")
        if url is not None and (not isinstance(url, str) or not url.startswith("https://github.com/race-to-zero/")):
            continue
        rows.append(
            {
                "race_id": str(item.get("race_id", "")),
                "spec_version": int(item["spec_version"]) if type(item.get("spec_version")) is int else 1,
                "number": int(item["number"]) if type(item.get("number")) is int else None,
                "url": url,
                "desired_category_slug": str(item.get("desired_category_slug", "")),
                "actual_category_slug": str(item.get("actual_category_slug", "")),
                "status": str(item.get("status", "open")),
            }
        )
    return rows


def _compact_discussion_items(
    raw: Any,
    *,
    limit: int = 20,
    quarantine_index: Mapping[str, Any] | None = None,
) -> list[dict[str, Any]]:
    if not isinstance(raw, list):
        return []
    out: list[dict[str, Any]] = []
    for item in raw[:limit]:
        if not isinstance(item, dict):
            continue
        status_u = str(item.get("automod_status") or item.get("automod_decision") or "").upper()
        if (
            bool(item.get("quarantined", False))
            or bool(item.get("is_minimized", False))
            or bool(item.get("is_deleted", False))
            or status_u in ("QUARANTINE", "MINIMISE", "ESCALATE", "EXCLUDED", "UNAVAILABLE")
        ):
            continue
        if quarantine_index is not None:
            node_id = str(item.get("content_node_id") or item.get("discussion_node_id") or "")
            body_sha = item.get("body_sha256") or item.get("content_sha256")
            if node_id:
                try:
                    from comms.automod import is_quarantined_in_index

                    if is_quarantined_in_index(node_id, body_sha if isinstance(body_sha, str) else None, quarantine_index):
                        continue
                except Exception:
                    continue
        clean = dict(item)
        clean.pop("body_html", None)
        clean.pop("raw_html", None)
        out.append(clean)
    return out


def _compact_research_issue_rows(raw: Any) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    items = raw.get("issues", []) if isinstance(raw, dict) else (raw if isinstance(raw, list) else [])
    for item in items:
        if not isinstance(item, dict):
            continue
        url = item.get("url")
        if url is not None and (not isinstance(url, str) or not url.startswith("https://github.com/race-to-zero/")):
            continue
        rows.append(
            {
                "race_id": str(item.get("race_id", "")),
                "spec_version": int(item["spec_version"]) if type(item.get("spec_version")) is int else 1,
                "case_id": str(item["case_id"]) if isinstance(item.get("case_id"), str) and item["case_id"] else None,
                "issue_number": int(item["issue_number"]) if type(item.get("issue_number")) is int else None,
                "url": url,
                "status": str(item.get("status", "open")),
                "labels": [str(lb) for lb in item.get("labels", []) if isinstance(lb, str)][:8],
            }
        )
    return rows


def _build_governance_disclosure() -> dict[str, Any]:
    """Build honest governance & pending reviewer onboarding disclosure without fabricating consent."""
    reg_path = REPO_ROOT / "security" / "reviewers.json"
    active_indep = 0
    if reg_path.is_file():
        try:
            reg_doc = json.loads(reg_path.read_text(encoding="utf-8"))
            for rev in reg_doc.get("reviewers") or []:
                if (
                    isinstance(rev, dict)
                    and rev.get("status") == "active"
                    and "security_reviewer" in (rev.get("roles") or [])
                    and rev.get("github_login") != "Chokyotager"
                ):
                    active_indep += 1
        except (OSError, json.JSONDecodeError):
            pass
    return {
        "active_independent_security_reviewers": active_indep,
        "pending_appointments": [
            {
                "github_login": "riatzukiza",
                "github_user_id": 10676925,
                "role": "security_reviewer",
                "status": "pending_independent_human_confirmation_and_mfa",
                "associated_agent_alias": "MERLIN",
                "agent_inherits_review_authority": False,
                "tracking_issue": "https://github.com/race-to-zero/race-to-zero-engine/issues/5",
                "pending_prs": [
                    "https://github.com/race-to-zero/race-to-zero-engine/pull/1",
                    "https://github.com/race-to-zero/open-algorithm-agents/pull/1162",
                    "https://github.com/race-to-zero/race-to-zero.github.io/pull/14",
                ],
            }
        ],
    }


def _build_community_block(
    *,
    discussions_config_path: Path = DEFAULT_DISCUSSIONS_CONFIG_PATH,
    race_threads_path: Path = DEFAULT_RACE_THREADS_PATH,
    discussions_snapshot_path: Path = DEFAULT_DISCUSSIONS_SNAPSHOT_PATH,
    research_issues_path: Path = DEFAULT_RESEARCH_ISSUES_PATH,
    research_issues_snapshot_path: Path = DEFAULT_RESEARCH_ISSUES_SNAPSHOT_PATH,
    live_activity_snapshot_path: Path | None = None,
    quarantine_index_path: Path | None = None,
    clearance_index_path: Path | None = None,
    generated_at: str | None = None,
) -> dict[str, Any]:
    from comms.discussions import model_moderation_capacity
    from comms.ingestion import load_quarantine_index
    from tools.handoff import ContributionKind

    q_src = quarantine_index_path if quarantine_index_path is not None else (
        DEFAULT_AUTOMOD_QUARANTINE_PATH if DEFAULT_AUTOMOD_QUARANTINE_PATH.exists() else None
    )
    q_index, q_unavail = load_quarantine_index(q_src)

    # Evaluate explicit AutoMod clearance freshness fail-closed (never weaken expiry).
    moderation_state = "unavailable"
    moderation_last_scan_utc: str | None = None
    moderation_coverage_complete: bool | None = None
    clearance_unavail = True
    if clearance_index_path is not None and clearance_index_path.is_file():
        try:
            c_doc = json.loads(clearance_index_path.read_text(encoding="utf-8"))
            if isinstance(c_doc, dict) and c_doc.get("schema_version") == "rtz-automod-clearance-v1":
                clearance_unavail = False
                raw_scan = c_doc.get("last_scan_utc")
                moderation_last_scan_utc = str(raw_scan) if isinstance(raw_scan, str) and raw_scan else None
                cov = c_doc.get("coverage_complete")
                moderation_coverage_complete = cov if isinstance(cov, bool) else False
                scan_dt = _parse_iso_utc_dt(moderation_last_scan_utc)
                now_dt = _parse_iso_utc_dt(generated_at) or datetime.now(timezone.utc)
                if scan_dt is None:
                    moderation_state = "unavailable"
                elif not moderation_coverage_complete:
                    moderation_state = "incomplete"
                else:
                    age_s = max(0.0, (now_dt - scan_dt).total_seconds())
                    warn_s = float(c_doc.get("warn_after_seconds") or 900)
                    stale_s = float(c_doc.get("stale_after_seconds") or 1800)
                    if age_s > stale_s:
                        moderation_state = "stale"
                    elif age_s > warn_s:
                        moderation_state = "warning"
                    else:
                        moderation_state = "fresh"
        except (OSError, json.JSONDecodeError, ValueError):
            moderation_state = "unavailable"
            clearance_unavail = True

    live_activity_synced_utc: str | None = None
    if live_activity_snapshot_path is not None and live_activity_snapshot_path.is_file():
        try:
            la_doc = json.loads(live_activity_snapshot_path.read_text(encoding="utf-8"))
            if isinstance(la_doc, dict):
                raw_ls = la_doc.get("synced_utc")
                live_activity_synced_utc = str(raw_ls) if isinstance(raw_ls, str) and raw_ls else None
                mf = la_doc.get("moderation_freshness")
                if clearance_unavail and isinstance(mf, dict):
                    ms = str(mf.get("state") or "")
                    if ms in ("fresh", "warning", "stale", "incomplete", "unavailable"):
                        moderation_state = ms
                    if isinstance(mf.get("last_scan_utc"), str):
                        moderation_last_scan_utc = mf["last_scan_utc"]
                    if isinstance(mf.get("coverage_complete"), bool):
                        moderation_coverage_complete = mf["coverage_complete"]
                    if ms in ("fresh", "warning"):
                        clearance_unavail = False
        except (OSError, json.JSONDecodeError, ValueError):
            pass

    safety_unavailable = bool(q_unavail or clearance_unavail or moderation_state in ("stale", "incomplete", "unavailable"))

    cfg = json.loads(discussions_config_path.read_text(encoding="utf-8"))
    categories = [
        {
            "slug": str(cat["slug"]),
            "name": str(cat["name"]),
            "description": str(cat["description"]),
            "layer": str(cat["layer"]),
            "allow_execution_triggers": False,
        }
        for cat in cfg["categories"]
    ]
    moderation_capacity = []
    for n in (100, 1000, 10000):
        row = model_moderation_capacity(n)
        moderation_capacity.append(
            {
                "active_contributors": int(row["active_contributors"]),
                "tier": str(row["tier"]),
                "estimated_posts_per_day": float(row["estimated_posts_per_day"]),
                "flagged_items_per_day": int(row["flagged_items_per_day"]),
                "moderator_review_hours_per_day": float(row["moderator_review_hours_per_day"]),
                "recommended_moderator_headcount": int(row["recommended_moderator_headcount"]),
                "rate_limits": {str(k): int(v) for k, v in row["rate_limits"].items()},
                "auto_llm_acceptance": False,
                "moderator_scientific_authority": False,
            }
        )

    last_synced_utc: str | None = None
    welcome_discussion: dict[str, Any] | None = None
    race_threads: list[dict[str, Any]] = []
    recent_activity: list[dict[str, Any]] = []
    handoffs: list[dict[str, Any]] = []
    open_questions: list[dict[str, Any]] = []
    negative_results: list[dict[str, Any]] = []
    reproduction_requests: list[dict[str, Any]] = []

    if race_threads_path.is_file():
        try:
            rt_doc = json.loads(race_threads_path.read_text(encoding="utf-8"))
            race_threads = _compact_thread_rows(rt_doc)
        except (OSError, json.JSONDecodeError, ValueError):
            race_threads = []

    if discussions_snapshot_path.is_file():
        try:
            ds_doc = json.loads(discussions_snapshot_path.read_text(encoding="utf-8"))
            if isinstance(ds_doc, dict):
                raw_sync = ds_doc.get("last_synced_utc")
                last_synced_utc = str(raw_sync) if isinstance(raw_sync, str) and raw_sync else None
                raw_welcome = ds_doc.get("welcome_discussion")
                if isinstance(raw_welcome, dict):
                    w_url = raw_welcome.get("url")
                    if isinstance(w_url, str) and w_url.startswith("https://github.com/race-to-zero/"):
                        welcome_discussion = {
                            k: raw_welcome[k]
                            for k in ("number", "title", "url", "created_utc", "category_slug")
                            if k in raw_welcome
                        }
                if not race_threads and ds_doc.get("race_threads"):
                    race_threads = _compact_thread_rows(ds_doc["race_threads"])
                if not q_unavail and not bool(ds_doc.get("safety_state_unavailable", False)):
                    recent_activity = _compact_discussion_items(ds_doc.get("recent_activity"), quarantine_index=q_index)
                    handoffs = _compact_discussion_items(ds_doc.get("handoffs"), quarantine_index=q_index)
                    open_questions = _compact_discussion_items(ds_doc.get("open_questions"), quarantine_index=q_index)
                    negative_results = _compact_discussion_items(ds_doc.get("negative_results"), quarantine_index=q_index)
                    reproduction_requests = _compact_discussion_items(ds_doc.get("reproduction_requests"), quarantine_index=q_index)
        except (OSError, json.JSONDecodeError, ValueError):
            pass

    ri_last_synced_utc: str | None = None
    ri_issues: list[dict[str, Any]] = []
    ri_activity: list[dict[str, Any]] = []
    if research_issues_path.is_file():
        try:
            ri_doc = json.loads(research_issues_path.read_text(encoding="utf-8"))
            ri_issues = _compact_research_issue_rows(ri_doc)
        except (OSError, json.JSONDecodeError, ValueError):
            ri_issues = []
    if research_issues_snapshot_path.is_file():
        try:
            ris_doc = json.loads(research_issues_snapshot_path.read_text(encoding="utf-8"))
            if isinstance(ris_doc, dict):
                raw_rs = ris_doc.get("last_synced_utc")
                ri_last_synced_utc = str(raw_rs) if isinstance(raw_rs, str) and raw_rs else None
                if not ri_issues and ris_doc.get("issues"):
                    ri_issues = _compact_research_issue_rows(ris_doc["issues"])
                if not q_unavail and not bool(ris_doc.get("safety_state_unavailable", False)):
                    ri_activity = _compact_discussion_items(ris_doc.get("recent_activity"), quarantine_index=q_index)
        except (OSError, json.JSONDecodeError, ValueError):
            pass

    return {
        "discussions_enabled": bool(cfg["enabled"]),
        "requires_founder_authorisation": bool(cfg["requires_founder_authorisation"]),
        "repository": str(cfg["repository"]),
        "security_reporting_channel": str(cfg["security_reporting_channel"]),
        "thread_naming_pattern": str(cfg["thread_naming_pattern"]),
        "discussion_categories": categories,
        "contribution_kinds": [k.value for k in ContributionKind],
        "moderation_capacity": moderation_capacity,
        "community_handoffs": [],
        "last_synced_utc": last_synced_utc,
        "welcome_discussion": welcome_discussion,
        "race_threads": race_threads,
        "recent_activity": recent_activity,
        "handoffs": handoffs,
        "open_questions": open_questions,
        "negative_results": negative_results,
        "reproduction_requests": reproduction_requests,
        "research_issues": {
            "last_synced_utc": ri_last_synced_utc,
            "issues": ri_issues,
            "recent_activity": ri_activity,
        },
        "live_activity_synced_utc": live_activity_synced_utc,
        "moderation_state": moderation_state,
        "moderation_last_scan_utc": moderation_last_scan_utc,
        "moderation_coverage_complete": moderation_coverage_complete,
        "safety_state_unavailable": safety_unavailable,
    }


def _enforce_publication_licence_gate(
    registry: dict[str, Any],
    open_races: list[dict[str, Any]],
    *,
    open_race_versions: dict[str, int] | None = None,
) -> None:
    """Fail closed if any published/open race cites `gm` or any non-cleared source."""
    from challenges.provenance.validator import assert_no_uncleared_sources_in_production

    open_ids = {str(r.get("id")) for r in open_races if isinstance(r, dict)}
    versions = open_race_versions
    if versions is None:
        versions = {
            str(r["id"]): int(r["spec_version"])
            for r in open_races
            if isinstance(r, dict) and isinstance(r.get("spec_version"), int)
        }
    shadow_reg = dict(registry)
    shadow_families: list[dict[str, Any]] = []
    for fam in registry.get("families", []):
        if fam.get("id") in open_ids:
            mutated = dict(fam)
            mutated["publication"] = "open"
            mutated["record_enabled"] = True
            shadow_families.append(mutated)
        else:
            shadow_families.append(fam)
    shadow_reg["families"] = shadow_families
    assert_no_uncleared_sources_in_production(
        registry=shadow_reg,
        open_race_versions=versions,
    )


def _build_continuity_block(
    *,
    continuity_manifest_path: Path = DEFAULT_CONTINUITY_MANIFEST_PATH,
    toolchain_registry_path: Path = DEFAULT_TOOLCHAIN_REGISTRY_PATH,
    licence_provenance_path: Path = DEFAULT_LICENCE_PROVENANCE_PATH,
    keyring: dict[str, Any] | None = None,
) -> dict[str, Any]:
    from transparency.continuity import verify_continuity_manifest

    cm = json.loads(continuity_manifest_path.read_text(encoding="utf-8"))
    tc_reg = json.loads(toolchain_registry_path.read_text(encoding="utf-8"))
    prov = json.loads(licence_provenance_path.read_text(encoding="utf-8"))

    eff_keyring = keyring
    if eff_keyring is None:
        kr_rel = cm.get("signing_keys", {}).get("keyring_path")
        if isinstance(kr_rel, str) and kr_rel.strip():
            kr_path = REPO_ROOT / kr_rel
            if kr_path.is_file():
                eff_keyring = json.loads(kr_path.read_text(encoding="utf-8"))

    ver = verify_continuity_manifest(
        cm,
        repo_root=REPO_ROOT,
        keyring=eff_keyring,
        require_signature=False,
        check_policy_files=False,
    )
    if cm.get("signatures"):
        if (
            ver.get("ok") is not True
            or ver.get("signature_status") != "signed_verified"
            or int(ver.get("verified_signatures", 0)) < 1
        ):
            raise ValueError(
                f"Continuity manifest signature verification failed: {ver.get('errors')}"
            )
        sig_status = "signed_verified"
    else:
        if ver.get("ok") is not True or ver.get("signature_status") != "unsigned_genesis":
            raise ValueError(
                f"Unsigned continuity manifest failed validation: {ver.get('errors')}"
            )
        sig_status = "unsigned_genesis"

    bean_epoch = next(
        (ep for ep in tc_reg["epochs"] if ep.get("role") == "bean_0.5.3_strict_v1_required_toolchain"),
        None,
    )
    bean_tc = str(bean_epoch["toolchain"]) if bean_epoch else "leanprover/lean4:v4.36.0"
    legacy_origins = cm.get("legacy_fallback_origins") or ["https://race-to-zero.github.io/"]

    return {
        "canonical_project_id": str(cm["canonical_project_id"]),
        "canonical_origin": str(cm["canonical_origin"]),
        "legacy_origin": str(legacy_origins[0]),
        "manifest_path": "transparency/continuity_manifest.json",
        "signature_status": sig_status,
        "provisioned_key_count": int(cm["signing_keys"]["provisioned_key_count"]),
        "witnessed_by_external": bool(cm["latest_checkpoint"]["witnessed_by_external"]),
        "auto_trust_on_primary_outage": False,
        "mirrors": [
            {
                "id": str(m["mirror_id"]),
                "role": str(m["kind"]),
                "status": str(m["status"]),
                "url": m["url"],
                "auto_trust_on_primary_outage": False,
            }
            for m in cm["mirrors"]
        ],
        "lean_toolchains": {
            "active_checker_toolchain": str(tc_reg["active_toolchain"]),
            "bean_strict_v1_toolchain": bean_tc,
            "silent_migration_allowed": False,
        },
        "licence_summary": {
            "total_registry_refs": int(prov["coverage_summary"]["registry_reference_count"]),
            "gm_citing_families": int(prov["coverage_summary"]["families_citing_gm_count"]),
            "gm_clearance": str(prov["registry_references"]["gm"]["production_clearance"]),
            "qualified_human_legal_reviews_completed": int(
                prov["coverage_summary"]["qualified_human_legal_reviews_completed"]
            ),
        },
        "domain_loss_policy": (
            "DNS or origin changes alone never transfer trust over agent instructions or "
            "verification policies; pinned project identities and offline public keys govern."
        ),
        "verify_cmd": "rtz continuity verify",
        "reconstruct_cmd": "rtz reconstruct --verify-lean",
    }


def _build_activation_matrix_summary(
    *,
    matrix_path: Path = DEFAULT_ACTIVATION_MATRIX_PATH,
) -> dict[str, Any]:
    raw = json.loads(matrix_path.read_text(encoding="utf-8"))
    entries = raw.get("entries", [])
    activated_count = sum(
        1
        for entry in entries
        if isinstance(entry, dict)
        and (entry.get("record_enabled") is True or entry.get("activated_in_production") is True)
    )
    return {
        "schema_version": str(raw["schema_version"]),
        "activated_count": int(activated_count),
        "reusable_checker_family_count": len(raw.get("reusable_checker_families", [])),
        "catalogue_counts": {str(k): int(v) for k, v in raw["catalogue_counts"].items()},
        "operational_breakdown": {str(k): int(v) for k, v in raw["operational_breakdown"].items()},
        "licence_breakdown": {str(k): int(v) for k, v in raw["licence_breakdown"].items()},
        "source_digests": {str(k): str(v) for k, v in raw["source_digests"].items()},
    }


_CONTRADICTORY_HEADROOM_PHRASES: tuple[str, ...] = (
    "no strictly better",
    "nor a strictly better",
    "neither a tight lean lower bound nor a strictly better",
)


def validate_snapshot_metadata_invariants(snapshot: dict[str, Any]) -> list[str]:
    """Check scientific metadata consistency invariants on a production snapshot.

    Returns a list of violation descriptions (empty when all invariants hold).
    Enforced by `_validate_snapshot` and CI regression tests to prevent contradictory
    headroom notes, stale incumbents, algebraic gap errors, and mismatched denominators.
    """
    violations: list[str] = []
    open_races = snapshot.get("open_races") or []
    counts = snapshot.get("counts") or {}
    task_index = snapshot.get("task_index") or {}
    tasks = task_index.get("tasks") or []
    sat = snapshot.get("saturation_summary") or {}

    for r in open_races:
        if not isinstance(r, dict):
            continue
        rid = str(r.get("id") or "")
        cincs = r.get("case_incumbents") or {}
        r_ref = r.get("reference_total_cost")
        r_agg = r.get("aggregate_incumbent_cost")
        r_hr = str(r.get("headroom_status") or "")
        r_note_l = str(r.get("headroom_note") or "").lower()
        has_comp_record = any(
            isinstance(ci, dict)
            and (
                ci.get("source") == "competitive_record"
                or (
                    isinstance(ci.get("cost"), int)
                    and isinstance(ci.get("reference_cost"), int)
                    and ci["cost"] < ci["reference_cost"]
                )
            )
            for ci in cincs.values()
        )
        if has_comp_record or (
            isinstance(r_agg, int) and isinstance(r_ref, int) and r_agg < r_ref
        ):
            if r_hr == "HEADROOM_UNKNOWN":
                violations.append(f"race {rid}: incumbent beats reference yet headroom_status=HEADROOM_UNKNOWN")
            if any(p in r_note_l for p in _CONTRADICTORY_HEADROOM_PHRASES):
                violations.append(f"race {rid}: incumbent beats reference yet headroom_note contradicts it")

        for cid, ci in cincs.items():
            if not isinstance(ci, dict):
                continue
            cost = ci.get("cost")
            ref = ci.get("reference_cost")
            lb = ci.get("lower_bound")
            gap = ci.get("remaining_provable_gap")
            gap_pct = ci.get("optimality_gap_pct")
            hr = str(ci.get("headroom_status") or "")
            note_l = str(ci.get("headroom_note") or "").lower()
            beats_ref = (
                ci.get("source") == "competitive_record"
                or (isinstance(cost, int) and isinstance(ref, int) and cost < ref)
            )
            if beats_ref:
                if hr == "HEADROOM_UNKNOWN":
                    violations.append(
                        f"case {cid}: competitive incumbent U={cost} < ref={ref} yet headroom_status=HEADROOM_UNKNOWN"
                    )
                if any(p in note_l for p in _CONTRADICTORY_HEADROOM_PHRASES):
                    violations.append(
                        f"case {cid}: competitive incumbent U={cost} < ref={ref} yet headroom_note contradicts it"
                    )
            if isinstance(lb, int) and not isinstance(lb, bool) and isinstance(cost, int) and not isinstance(cost, bool):
                if lb > cost:
                    violations.append(f"case {cid}: lower_bound L={lb} exceeds incumbent U={cost}")
                if gap is not None and gap != (cost - lb):
                    violations.append(f"case {cid}: remaining_provable_gap={gap} != U-L={cost - lb}")
            elif lb is None:
                if gap is not None:
                    violations.append(f"case {cid}: remaining_provable_gap={gap} must be None when lower_bound is None")
                if gap_pct is not None:
                    violations.append(f"case {cid}: optimality_gap_pct={gap_pct} must be None when lower_bound is None")

    # Task index and saturation_summary denominator invariants
    if isinstance(sat, dict) and sat:
        by_state = sat.get("by_state") or {}
        if isinstance(by_state, dict) and by_state:
            state_sum = sum(int(v) for v in by_state.values())
            if state_sum != len(tasks):
                violations.append(
                    f"saturation_summary.by_state sum ({state_sum}) != task_index length ({len(tasks)})"
                )
            if "assignable_cases" in counts and state_sum != int(counts["assignable_cases"]):
                violations.append(
                    f"saturation_summary.by_state sum ({state_sum}) != counts.assignable_cases ({counts['assignable_cases']})"
                )
            if sat.get("assignable_cases") is not None and int(sat["assignable_cases"]) != len(tasks):
                violations.append(
                    f"saturation_summary.assignable_cases ({sat['assignable_cases']}) != task_index ({len(tasks)})"
                )
            if sat.get("lower_bound_pending") != int(by_state.get("LOWER_BOUND_PENDING", 0)):
                violations.append(
                    f"saturation_summary.lower_bound_pending ({sat.get('lower_bound_pending')}) != by_state.LOWER_BOUND_PENDING ({by_state.get('LOWER_BOUND_PENDING', 0)})"
                )
            if sat.get("unexplored") != int(by_state.get("UNEXPLORED", 0)):
                violations.append(
                    f"saturation_summary.unexplored ({sat.get('unexplored')}) != by_state.UNEXPLORED ({by_state.get('UNEXPLORED', 0)})"
                )
            if sat.get("search_plateau") != int(by_state.get("SEARCH_PLATEAU", 0)):
                violations.append(
                    f"saturation_summary.search_plateau ({sat.get('search_plateau')}) != by_state.SEARCH_PLATEAU ({by_state.get('SEARCH_PLATEAU', 0)})"
                )
            if "formally_optimal_cases" in counts and sat.get("formally_optimal") != int(counts["formally_optimal_cases"]):
                violations.append(
                    f"saturation_summary.formally_optimal ({sat.get('formally_optimal')}) != counts.formally_optimal_cases ({counts['formally_optimal_cases']})"
                )
            if "verifier_limited_cases" in counts and sat.get("verifier_limited") != int(counts["verifier_limited_cases"]):
                violations.append(
                    f"saturation_summary.verifier_limited ({sat.get('verifier_limited')}) != counts.verifier_limited_cases ({counts['verifier_limited_cases']})"
                )
        for bucket_key in ("by_family", "by_verifier_class"):
            bmap = sat.get(bucket_key)
            if isinstance(bmap, dict) and bmap:
                bsum = sum(int(v.get("assignable_cases", 0)) for v in bmap.values() if isinstance(v, dict))
                if bsum != len(tasks):
                    violations.append(
                        f"saturation_summary.{bucket_key} assignable sum ({bsum}) != task_index ({len(tasks)})"
                    )
    return violations


def _validate_snapshot(snapshot: dict[str, Any], *, expected_mode: str) -> None:
    keys = set(snapshot.keys())
    extra = sorted(keys - EXACT_TOP_KEYS - OPTIONAL_TOP_KEYS)
    missing = sorted(EXACT_TOP_KEYS - keys)
    if extra or missing:
        raise RuntimeError(f"Snapshot key mismatch: extra={extra}, missing={missing}")
    if snapshot["schema_version"] != SCHEMA_VERSION:
        raise RuntimeError(f"Invalid schema_version: {snapshot['schema_version']!r}")
    if snapshot["fixture_mode"] != expected_mode:
        raise RuntimeError(
            f"fixture_mode mismatch: expected {expected_mode!r}, got {snapshot['fixture_mode']!r}"
        )
    if set(snapshot["counts"].keys()) - OPTIONAL_COUNT_KEYS != EXACT_COUNT_KEYS:
        raise RuntimeError(f"Snapshot counts key mismatch: {sorted(snapshot['counts'].keys())}")
    if set(snapshot["transparency"].keys()) != EXACT_TRANSPARENCY_KEYS:
        raise RuntimeError(
            f"Snapshot transparency key mismatch: {sorted(snapshot['transparency'].keys())}"
        )
    if set(snapshot["agents"].keys()) != EXACT_AGENTS_KEYS:
        raise RuntimeError(
            f"Snapshot agents key mismatch: {sorted(snapshot['agents'].keys())}"
        )
    if snapshot["governance_mode"] not in ("bootstrap_founder_governed", "established_decentralised"):
        raise RuntimeError(f"Invalid governance_mode: {snapshot['governance_mode']!r}")
    if snapshot["target_governance_mode"] != "established_decentralised":
        raise RuntimeError(f"Invalid target_governance_mode: {snapshot['target_governance_mode']!r}")
    if snapshot["submissions_repo_url"] != SUBMISSIONS_REPO_URL:
        raise RuntimeError(f"Unexpected submissions_repo_url: {snapshot['submissions_repo_url']!r}")
    if snapshot["last_synced_utc"] != snapshot["generated_at"]:
        raise RuntimeError(
            f"Snapshot last_synced_utc ({snapshot['last_synced_utc']!r}) != generated_at ({snapshot['generated_at']!r})"
        )
    if expected_mode == "production":
        counts = snapshot["counts"]
        active_races = [
            r for r in snapshot["open_races"] if str(r.get("lifecycle_state", "open")) == "open"
        ]
        optimal_races = [
            r for r in snapshot["open_races"] if str(r.get("lifecycle_state", "open")) == "optimal"
        ]
        open_count = len(active_races)
        total_activated = len(snapshot["open_races"])
        primary_open_count = sum(
            1 for r in active_races if r.get("source", "primary") == "primary"
        )
        primary_optimal_count = sum(
            1 for r in optimal_races if r.get("source", "primary") == "primary"
        )
        classical_open_count = sum(1 for r in active_races if r.get("source") == "classical")
        classical_backlog_ids = {
            str(p["id"]).replace("-", "")
            for p in (snapshot.get("classical_backlog") or {}).get("proposals", [])
            if isinstance(p, dict) and p.get("id")
        }
        classical_backlog_open_count = sum(
            1 for r in active_races
            if r.get("source") == "classical" and str(r.get("id")) in classical_backlog_ids
        )
        ml_frontier_open_count = sum(1 for r in active_races if r.get("source") == "ml_frontier")
        if primary_open_count + classical_open_count + ml_frontier_open_count != open_count:
            raise RuntimeError(
                f"Unknown open race source: primary={primary_open_count}, classical={classical_open_count}, "
                f"ml_frontier={ml_frontier_open_count}, total={open_count}"
            )
        total_array_cases = sum(len(r.get("cases", [])) for r in snapshot["open_races"])
        expected_non_optimal_cases = total_array_cases - counts["formally_optimal_cases"]
        if snapshot["intake_paused"] is not (open_count == 0):
            raise RuntimeError(
                f"Production intake_paused ({snapshot['intake_paused']}) disagrees with open_races ({open_count})"
            )
        if snapshot["activation_matrix_summary"]["activated_count"] not in (
            total_activated,
            primary_open_count + primary_optimal_count,
            primary_open_count + primary_optimal_count + classical_backlog_open_count,
            open_count,
            primary_open_count,
            open_count - ml_frontier_open_count,
        ):
            raise RuntimeError(
                f"Activation matrix activated_count ({snapshot['activation_matrix_summary']['activated_count']}) "
                f"disagrees with activated packages ({total_activated}) / active open ({open_count})"
            )
        if counts["open_races"] != open_count or counts["timing_only_races"] != 0:
            raise RuntimeError(f"Unexpected production open/timing-only counts: {counts}")
        if (
            counts["primary_families_total"] != 144
            or counts["primary_open_families"] != primary_open_count
            or counts["primary_draft_families"] != (144 - primary_open_count - primary_optimal_count)
            or counts["draft_families"] != (144 - primary_open_count - primary_optimal_count)
            or counts["classical_proposals_total"] != 42
            or counts["classical_open_families"] != classical_open_count
            or counts["classical_draft_proposals"] != (42 - classical_backlog_open_count)
            or counts["open_competitive_cases"] != expected_non_optimal_cases
            or counts["solved_challenges"] != len(snapshot["solved_archive"])
            or counts["total_cases"] != 433
            or counts["tutorials"] != 3
        ):
            raise RuntimeError(f"Unexpected production counts: {counts}")
        if counts["ml_families"] != 100 or counts["general_families"] != 44 or counts["collections"] != 20:
            raise RuntimeError(f"Unexpected production domain/collection counts: {counts}")
        if total_activated == 0:
            for key in ("entries", "gpu_timings", "corrections", "log", "contributors", "handoffs"):
                if snapshot[key] != []:
                    raise RuntimeError(f"Production snapshot field {key!r} must be empty []")
        if snapshot["entries"] == []:
            if snapshot["last_scientific_record_utc"] is not None:
                raise RuntimeError(
                    f"Production last_scientific_record_utc must be None when entries is empty: "
                    f"{snapshot['last_scientific_record_utc']!r}"
                )
            tp = snapshot["transparency"]
            if tp["tree_size"] != 0 or tp["merkle_root_sha256"] != EMPTY_MERKLE_ROOT_SHA256 or tp["head_event_sha256"] is not None:
                raise RuntimeError(f"Production genesis transparency block must be empty: {tp}")
            ag = snapshot["agents"]
            if ag["active_count"] != 0 or ag["registered_slots"] != 0 or ag["active_sessions"] != [] or ag["roster"] != []:
                raise RuntimeError(f"Production agents block must have 0 active/registered slots: {ag}")
        # Rule B invariant: task_index MUST contain ONLY bot_eligible == True non-optimal, non-verifier-limited cases.
        expected_eligible_cases: set[str] = set()
        for r in active_races:
            for cid in r.get("assignable_case_ids", []):
                expected_eligible_cases.add(str(cid))
        indexed_cases: set[str] = set()
        for t in snapshot["task_index"]["tasks"]:
            if (
                t.get("status") != "open"
                or t.get("bot_eligible") is not True
                or t.get("headroom_status") in ("PROVEN_OPTIMAL", "VERIFIER_LIMITED")
            ):
                raise RuntimeError(f"Non-bot-eligible task leaked into production task_index: {t}")
            indexed_cases.add(str(t.get("case_id", "")))
        if indexed_cases != expected_eligible_cases:
            raise RuntimeError(
                f"Production task_index cases mismatch assignable_case_ids: "
                f"extra={sorted(indexed_cases - expected_eligible_cases)}, "
                f"missing={sorted(expected_eligible_cases - indexed_cases)}"
            )
        if counts["assignable_cases"] != len(indexed_cases):
            raise RuntimeError(
                f"counts.assignable_cases ({counts['assignable_cases']}) != task_index ({len(indexed_cases)})"
            )
        meta_violations = validate_snapshot_metadata_invariants(snapshot)
        if meta_violations:
            raise RuntimeError(
                "Snapshot metadata invariant violation(s): " + "; ".join(meta_violations[:10])
            )
        # Solved-archive integrity invariant: optimal_cost == lower_bound, 0.0% gap, honest attribution
        # (shipped reference earns 0 pts; community-solved optimal races cite PRs and preserve points).
        for arch in snapshot["solved_archive"]:
            is_ref = arch.get("is_shipped_reference")
            ref_attr = str(arch.get("reference_attribution", ""))
            attr_ok = (
                (is_ref is True and "0 pts" in ref_attr)
                or (is_ref is False and "PRs #" in ref_attr and "points preserved" in ref_attr)
            )
            if (
                arch.get("optimal_cost") != arch.get("lower_bound")
                or arch.get("optimality_gap_pct") != 0.0
                or arch.get("lifecycle_state") != "optimal"
                or not attr_ok
            ):
                raise RuntimeError(f"Invalid solved_archive entry: {arch.get('race_id')!r}")
        # PR #74 preservation invariant: if E-O02-v1-PR74 is in entries, O02-1 <= 31 and @Chokyotager >= 100 pts.
        if any(e.get("id") == "E-O02-v1-PR74" for e in snapshot["entries"]):
            o02 = next((r for r in snapshot["open_races"] if r.get("id") == "O02"), None)
            if o02 is None or int(o02["case_incumbents"]["O02-1"]["cost"]) > 31:
                raise RuntimeError("PR #74 invariant violated: O02-1 incumbent cost > 31")
            chok = next((c for c in snapshot["contributors"] if c.get("owner_handle") == "Chokyotager"), None)
            if chok is None or int(chok.get("total_points", 0)) < 100:
                raise RuntimeError("PR #74 invariant violated: @Chokyotager missing or < 100 pts")


def _load_headroom_report(
    headroom_path: Path = DEFAULT_HEADROOM_REPORT_PATH,
) -> dict[str, dict[str, Any]]:
    if not headroom_path.is_file():
        return {}
    doc = json.loads(headroom_path.read_text(encoding="utf-8"))
    if not isinstance(doc, dict) or doc.get("schema_version") != "rtz-headroom-report-v1":
        raise RuntimeError(f"Invalid headroom_report.json schema at {headroom_path}")
    by_race = doc.get("by_race_id")
    if not isinstance(by_race, dict):
        raise RuntimeError(f"headroom_report.json missing by_race_id dict at {headroom_path}")
    return {str(k): v for k, v in by_race.items() if isinstance(v, dict)}


def _build_solved_archive_record(
    race_obj: dict[str, Any],
    hr_race: dict[str, Any],
    pkg_info: dict[str, Any],
    *,
    closed_at: str,
) -> dict[str, Any]:
    from tools.audit_headroom import PROVEN_OPTIMAL_THEOREMS

    rid = str(race_obj["id"])
    spec_ver = int(race_obj["spec_version"])
    hr_cases = hr_race.get("cases") or {}
    ex_paths = {
        str(ex.get("name")): str(ex.get("path"))
        for ex in pkg_info.get("example_sbeans", [])
        if isinstance(ex, dict)
    }
    case_results: list[dict[str, Any]] = []
    theorems: list[str] = []
    axioms_set: set[str] = set()
    optimal_total = 0
    lb_total = 0
    community_prs: list[int] = []
    for cid in sorted(race_obj.get("case_baselines") or {}):
        c_inc = race_obj["case_incumbents"][cid]
        hc = hr_cases.get(cid) or {}
        meta = PROVEN_OPTIMAL_THEOREMS.get(cid) or {}
        c_base = int(c_inc["baseline_cost"])
        c_opt = int(c_inc["cost"])
        has_community_inc = meta.get("incumbent_cost") is not None
        if has_community_inc:
            c_opt = min(c_opt, int(meta["incumbent_cost"]))
            if meta.get("incumbent_pr") is not None:
                community_prs.append(int(meta["incumbent_pr"]))
        c_lb_raw = hc.get("lower_bound")
        c_lb = int(c_lb_raw) if isinstance(c_lb_raw, int) and not isinstance(c_lb_raw, bool) else c_opt
        if c_opt != c_lb:
            raise RuntimeError(
                f"Refusing to archive {rid} {cid}: optimal_cost={c_opt} != lower_bound={c_lb}"
            )
        thm = str(hc.get("lower_bound_theorem") or c_inc.get("lower_bound_theorem") or "")
        if thm:
            theorems.append(thm)
        for ax in hc.get("lower_bound_axioms") or ():
            axioms_set.add(str(ax))
        ex_name = f"reference_{cid}.sbean"
        ref_path = ex_paths.get(ex_name) or pkg_info.get("reference_sbean_path")
        case_results.append(
            {
                "case_id": cid,
                "baseline_cost": c_base,
                "optimal_cost": c_opt,
                "lower_bound": c_lb,
                "theorem": thm or None,
                "status": "optimal",
                "reference_sbean_path": ref_path,
                **(
                    {"incumbent_pr": int(meta["incumbent_pr"])}
                    if has_community_inc and meta.get("incumbent_pr") is not None
                    else {}
                ),
            }
        )
        optimal_total += c_opt
        lb_total += c_lb

    if optimal_total != lb_total:
        raise RuntimeError(
            f"Refusing to archive {rid}: optimal_total={optimal_total} != lb_total={lb_total}"
        )
    axioms = sorted(axioms_set or set(hr_race.get("lower_bound_axioms") or ["Classical.choice", "Quot.sound", "propext"]))
    replay_cmd = str(hr_race.get("lower_bound_replay_command") or DEFAULT_LOWER_BOUND_REPLAY_CMD)
    thm_summary = ", ".join(theorems) if theorems else str(hr_race.get("lower_bound_theorem") or "")
    is_community = len(community_prs) > 0
    if is_community:
        pr_str = ", ".join(f"#{p}" for p in sorted(set(community_prs)))
        attr_text = f"Community discoveries (PRs {pr_str}, points preserved) — formally verified optimal under v{spec_ver} contract"
        strategy = "lagrange_annihilation_interval_ratio_dp"
        admissible_space = (
            "Sequential odd-polynomial compositions (oddOnly=true, maxDegree=9, deg 1 -> 0 matmuls, "
            "deg 2k-1 -> k matmuls) over CertifiedPolyApprox v1; excludes arbitrary DAGs and BF16/FP16 rounding"
        )
        opt_label = f"Community incumbent (PRs {pr_str}) = proved lower bound"
        opt_owner = f"Community contributors (PRs {pr_str}, points preserved)"
    else:
        attr_text = f"Shipped reference (0 pts) — formally verified optimal under v{spec_ver} contract"
        strategy = "distinct_non_unit_rows" if rid == "S02" else "exact_integer_rank"
        admissible_space = f"Full Safe Bean {race_obj.get('alg_block') or 'contract'} DAG space (arbitrary topology, reuse, cancellation)"
        opt_label = "Shipped reference = proved lower bound"
        opt_owner = "Shipped reference (0 pts)"
    base_total = int(race_obj["baseline_cost"])
    return {
        "id": f"{rid}-v{spec_ver}-optimal",
        "race_id": rid,
        "spec_version": spec_ver,
        "title": str(race_obj["title"]),
        "work_unit": race_obj.get("work_unit"),
        "baseline_cost": base_total,
        "optimal_cost": optimal_total,
        "lower_bound": lb_total,
        "optimality_gap_pct": 0.0,
        "lifecycle_state": "optimal",
        "headroom_status": "PROVEN_OPTIMAL",
        "contract_classification": race_obj.get("contract_classification"),
        "executable_scope_note": race_obj.get("executable_scope_note"),
        "solution_discoverer": attr_text,
        "optimality_prover": "Race to Zero formal verification (Lean 4.14.0)",
        "race_closer": "Race to Zero formal lower-bound closure",
        "reference_attribution": attr_text,
        "solution_attribution": attr_text,
        "is_shipped_reference": not is_community,
        "theorem": thm_summary or None,
        "lower_bound_theorem": thm_summary or None,
        "lean_version": "4.14.0",
        "axioms": axioms,
        "lower_bound_axioms": axioms,
        "replay_command": replay_cmd,
        "lower_bound_replay_command": replay_cmd,
        "lower_bound_strategy": strategy,
        "admissible_space": admissible_space,
        "closed_at": closed_at,
        "summary": (
            f"All {len(case_results)} cases match formally proved Lean 4.14.0 lower bounds "
            f"({optimal_total} = {lb_total}, 0.0% gap). {attr_text}."
        ),
        "closed_cases": [cr["case_id"] for cr in case_results],
        "total_cases": len(case_results),
        "case_results": case_results,
        "reference_sbean_path": pkg_info.get("reference_sbean_path"),
        "reference_sbean_sha256": pkg_info.get("reference_sbean_sha256"),
        "baseline_sbean_path": pkg_info.get("baseline_sbean_path"),
        "baseline_sbean_sha256": pkg_info.get("baseline_sbean_sha256"),
        "cases_json_path": pkg_info.get("cases_json_path"),
        "history": [
            {
                "label": "Frozen baseline",
                "cost": base_total,
                "kind": "baseline",
                "owner_handle": "Frozen baseline (0 pts)",
                "recorded_at": race_obj.get("approved_at"),
            },
            {
                "label": opt_label,
                "cost": optimal_total,
                "kind": "optimal",
                "owner_handle": opt_owner,
                "recorded_at": closed_at,
            },
        ],
    }


def _collect_archived_prior_version_solved_records(
    open_races: list[dict[str, Any]],
    *,
    existing_ids: set[str],
    challenges_root: Path = REPO_ROOT / "challenges",
) -> list[dict[str, Any]]:
    """Scan challenges/<RID>/v{k}/cases.json (k < active_spec_version) for archived optimal versions.

    Preserves formally optimal prior versions (e.g., H07 v1) inside snapshot.solved_archive
    while open_races carries the active successor version (e.g., H07 v2).
    """
    archived: list[dict[str, Any]] = []
    for race_obj in open_races:
        rid = str(race_obj.get("id") or "")
        active_ver = int(race_obj.get("spec_version") or 1)
        if not rid or active_ver <= 1:
            continue
        for k in range(1, active_ver):
            arch_id = f"{rid}-v{k}-optimal"
            if arch_id in existing_ids:
                continue
            vdir = challenges_root / rid / f"v{k}"
            cases_path = vdir / "cases.json"
            if not cases_path.is_file():
                continue
            try:
                cases_doc = json.loads(cases_path.read_text(encoding="utf-8"))
            except (OSError, json.JSONDecodeError):
                continue
            cases_list = cases_doc.get("cases") if isinstance(cases_doc, dict) else None
            if not isinstance(cases_list, list) or not cases_list:
                continue
            all_optimal = True
            case_baselines: dict[str, int] = {}
            case_incumbents: dict[str, dict[str, Any]] = {}
            hr_cases: dict[str, dict[str, Any]] = {}
            axioms_union: set[str] = set()
            base_total = 0
            for c in cases_list:
                if not isinstance(c, dict):
                    all_optimal = False
                    break
                cid = str(c.get("case_id") or "")
                b_cost = c.get("baseline_cost")
                r_cost = c.get("reference_cost")
                lb_val = c.get("lower_bound")
                thm = c.get("lower_bound_theorem")
                if (
                    not cid
                    or c.get("headroom_status") != "PROVEN_OPTIMAL"
                    or c.get("lifecycle_state") != "optimal"
                    or isinstance(b_cost, bool) or not isinstance(b_cost, int)
                    or isinstance(r_cost, bool) or not isinstance(r_cost, int)
                    or isinstance(lb_val, bool) or not isinstance(lb_val, int)
                    or r_cost != lb_val
                    or not thm
                ):
                    all_optimal = False
                    break
                case_baselines[cid] = b_cost
                base_total += b_cost
                c_axioms = [str(a) for a in (c.get("lower_bound_axioms") or ["Classical.choice", "Quot.sound", "propext"])]
                axioms_union.update(c_axioms)
                case_incumbents[cid] = {
                    "baseline_cost": b_cost,
                    "cost": r_cost,
                    "lower_bound_theorem": str(thm),
                }
                hr_cases[cid] = {
                    "lower_bound": lb_val,
                    "lower_bound_theorem": str(thm),
                    "lower_bound_axioms": c_axioms,
                }
            if not all_optimal:
                continue

            ref_sbean = vdir / "reference.sbean"
            base_sbean = vdir / "baseline.sbean"
            ex_dir = vdir / "examples"
            ex_entries = (
                [
                    {"name": p.name, "path": f"/challenges/{rid}/v{k}/examples/{p.name}"}
                    for p in sorted(ex_dir.glob("reference_*.sbean"))
                ]
                if ex_dir.is_dir()
                else []
            )
            prior_pkg_info = {
                "reference_sbean_path": f"/challenges/{rid}/v{k}/reference.sbean" if ref_sbean.is_file() else None,
                "reference_sbean_sha256": hashlib.sha256(ref_sbean.read_bytes()).hexdigest() if ref_sbean.is_file() else None,
                "baseline_sbean_path": f"/challenges/{rid}/v{k}/baseline.sbean" if base_sbean.is_file() else None,
                "baseline_sbean_sha256": hashlib.sha256(base_sbean.read_bytes()).hexdigest() if base_sbean.is_file() else None,
                "cases_json_path": f"/challenges/{rid}/v{k}/cases.json",
                "example_sbeans": ex_entries,
            }
            prior_race_obj = {
                "id": rid,
                "spec_version": k,
                "title": str(cases_doc.get("title") or race_obj["title"]),
                "work_unit": cases_doc.get("work_unit") or race_obj.get("work_unit"),
                "baseline_cost": base_total,
                "case_baselines": case_baselines,
                "case_incumbents": case_incumbents,
                "contract_classification": cases_doc.get("contract_classification") or race_obj.get("contract_classification"),
                "executable_scope_note": cases_doc.get("executable_scope_note") or race_obj.get("executable_scope_note"),
                "alg_block": cases_doc.get("alg_block") or race_obj.get("alg_block"),
            }
            prior_hr_race = {
                "cases": hr_cases,
                "lower_bound_axioms": sorted(axioms_union),
                "lower_bound_replay_command": str(cases_doc.get("lower_bound_replay_command") or DEFAULT_LOWER_BOUND_REPLAY_CMD),
            }
            archived.append(
                _build_solved_archive_record(
                    prior_race_obj,
                    prior_hr_race,
                    prior_pkg_info,
                    closed_at=str(cases_doc.get("closed_at") or "2026-12-29T16:15:00Z"),
                )
            )
            existing_ids.add(arch_id)
    return archived


def _build_authorship_summary(
    entries: list[dict[str, Any]],
    contributors: list[dict[str, Any]],
) -> dict[str, int]:
    """Compute honest disjoint authorship counts and point totals from live records."""
    agent_entries = 0
    ai_assisted_entries = 0
    human_entries = 0
    for ent in entries:
        mode = str(ent.get("authorship_mode") or "").strip().lower()
        if not mode:
            mode = "agent" if ent.get("agent_id") else "human"
        if mode == "agent":
            agent_entries += 1
        elif mode == "ai_assisted":
            ai_assisted_entries += 1
        else:
            human_entries += 1
    return {
        "total_entries": agent_entries + ai_assisted_entries + human_entries,
        "autonomous_agent_entries": agent_entries,
        "ai_assisted_entries": ai_assisted_entries,
        "human_entries": human_entries,
        "agent_points": sum(int(c.get("agent_points", 0)) for c in contributors),
        "ai_assisted_points": sum(int(c.get("ai_assisted_points", 0)) for c in contributors),
        "direct_human_points": sum(int(c.get("direct_human_points", 0)) for c in contributors),
    }


def _build_discovery_telemetry(
    *,
    entries: list[dict[str, Any]],
    saturation_registry_path: Path | None = None,
    equivalence_registry_path: Path | None = None,
) -> dict[str, Any]:
    """Load optional compact saturation/inventory/equivalence summaries (omitted if absent)."""
    out: dict[str, Any] = {}
    sat_path = saturation_registry_path or (REPO_ROOT / "challenges" / "saturation_registry.json")
    if sat_path.is_file():
        try:
            sat_doc = json.loads(sat_path.read_text(encoding="utf-8"))
            if isinstance(sat_doc, dict):
                ih = sat_doc.get("inventory_health") if isinstance(sat_doc.get("inventory_health"), dict) else {}
                cbf = sat_doc.get("counts_by_flag") if isinstance(sat_doc.get("counts_by_flag"), dict) else {}
                attempted_cases = {
                    (str(e.get("race_id") or ""), str(e.get("case_id") or ""))
                    for e in entries
                    if e.get("race_id")
                }
                unattempted = 0
                raw_cases = sat_doc.get("cases")
                case_iter = raw_cases.values() if isinstance(raw_cases, dict) else (raw_cases or [])
                for c_row in case_iter:
                    if not isinstance(c_row, dict):
                        continue
                    flags = set(c_row.get("status_flags") or [])
                    if "OPEN" in flags and "PROVEN_OPTIMAL" not in flags and "VERIFIER_LIMITED" not in flags:
                        if (str(c_row.get("race_id") or ""), str(c_row.get("case_id") or "")) not in attempted_cases:
                            unattempted += 1
                out["saturation_summary"] = {
                    "open_search_ready": int(ih.get("search_ready_cases", 0)),
                    "search_plateau": int(cbf.get("SEARCH_PLATEAU", 0)),
                    "lower_bound_pending": int(cbf.get("LOWER_BOUND_PENDING", 0)),
                    "verifier_limited": int(ih.get("verifier_limited_cases", 0)),
                    "formally_optimal": int(ih.get("formally_optimal_cases", 0)),
                    "unattempted": unattempted,
                }
                staged_dir = REPO_ROOT / "challenges" / "staged_successors"
                staged_count = (
                    sum(1 for p in staged_dir.iterdir() if p.is_dir())
                    if staged_dir.is_dir()
                    else 0
                )
                raw_tiers = ih.get("tier_distribution") if isinstance(ih.get("tier_distribution"), dict) else {}
                out["inventory_health"] = {
                    "tier_counts": {str(k): int(v) for k, v in raw_tiers.items() if isinstance(v, int)},
                    "active_open": int(ih.get("search_ready_cases", 0)),
                    "staged_successors": staged_count,
                    "status": str(ih.get("recommended_next_action") or "healthy")[:240],
                }
        except (OSError, json.JSONDecodeError, TypeError, ValueError):
            pass

    eq_path = equivalence_registry_path or (REPO_ROOT / "challenges" / "equivalence_registry.json")
    if eq_path.is_file():
        try:
            eq_doc = json.loads(eq_path.read_text(encoding="utf-8"))
            if isinstance(eq_doc, dict):
                groups: list[dict[str, Any]] = []
                for g in eq_doc.get("equivalence_groups") or []:
                    if not isinstance(g, dict) or not g.get("group_id") or not g.get("member_case_ids"):
                        continue
                    rids = [str(r) for r in (g.get("member_race_ids") or []) if r]
                    cdiffs = sorted((g.get("constraint_differences") or {}).keys())
                    note_txt = str(g.get("note") or "")[:240] or None
                    groups.append(
                        {
                            "group_id": str(g["group_id"])[:64],
                            "canonical_race_id": rids[0] if rids else None,
                            "members": [str(m) for m in g["member_case_ids"] if m],
                            "shared_structure": (str(g.get("checker_family") or g.get("alg_block") or "")[:120] or None),
                            "constraint_difference": (", ".join(str(k) for k in cdiffs)[:240] or None),
                            "note": note_txt,
                        }
                    )
                if groups:
                    out["equivalence_groups"] = groups
        except (OSError, json.JSONDecodeError, TypeError, ValueError):
            pass
    return out


def _compute_ml_frontier_family_counts(
    ml_frontier_doc: dict[str, Any] | None,
    open_races: list[dict[str, Any]],
) -> tuple[int | None, int | None, int | None]:
    roadmap_ids: set[str] = set()
    if ml_frontier_doc is not None:
        for f in ml_frontier_doc.get("families") or []:
            if isinstance(f, dict) and f.get("ml_id"):
                roadmap_ids.add(str(f["ml_id"]))
    gen2_ids: set[str] = set()
    gen2_path = REPO_ROOT / "challenges" / "ml_frontier_gen2_backlog.json"
    if gen2_path.is_file():
        gen2_doc = json.loads(gen2_path.read_text(encoding="utf-8"))
        for f in gen2_doc.get("families") or []:
            fid = str(f.get("id") or "") if isinstance(f, dict) else ""
            if fid.startswith("ML") and fid[2:].isdigit():
                gen2_ids.add(fid)
    open_ml_ids = {
        str(r["id"])
        for r in open_races
        if isinstance(r, dict) and r.get("source") == "ml_frontier" and r.get("id")
    }
    union_ids = roadmap_ids | gen2_ids | open_ml_ids
    if not union_ids:
        return None, None, None
    return len(union_ids), len(roadmap_ids), len(gen2_ids | (open_ml_ids - roadmap_ids))


def _load_ml_frontier_roadmap() -> dict[str, Any] | None:
    """Embed the Milestone 5 ML Frontier roadmap (outside the frozen 144-family registry) when present."""
    path = REPO_ROOT / "challenges" / "ml_frontier" / "roadmap.json"
    if not path.is_file():
        return None
    doc = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(doc, dict) or doc.get("schema_version") != "rtz-ml-frontier-roadmap-v1":
        raise RuntimeError(f"Invalid ML Frontier roadmap schema at {path}")
    return doc


def build_production_snapshot(
    *,
    registry: dict[str, Any] | None = None,
    ledger_path: Path = DEFAULT_PROD_LEDGER,
    generated_at: str = DEFAULT_PRODUCTION_GENERATED_AT,
    expansion_summary: dict[str, Any] | None = None,
    verifier_keyring: dict[str, Any] | None = None,
    manifest_info: dict[tuple[str, str], dict[str, str]] | None = None,
    headroom_report_path: Path = DEFAULT_HEADROOM_REPORT_PATH,
    open_prs_json_path: Path | None = None,
    discussions_snapshot_path: Path | None = None,
    research_issues_snapshot_path: Path | None = None,
    live_activity_snapshot_path: Path | None = None,
    quarantine_index_path: Path | None = None,
    clearance_index_path: Path | None = None,
    approved_verifier_races_path: Path | None = None,
) -> dict[str, Any]:
    from challenges.packages import list_challenge_packages

    reg = registry if registry is not None else _load_verified_registry()
    open_races, open_versions = _build_open_races_from_packages(reg)
    _enforce_publication_licence_gate(reg, open_races, open_race_versions=open_versions)
    headroom_by_race = _load_headroom_report(headroom_report_path)
    packages_by_id: dict[str, dict[str, Any]] = {}
    for entry in list_challenge_packages():
        rid_p = str(entry["race_id"])
        # Never let a staged review/draft v2 package (e.g. ML111/v2) shadow an open v1 package.
        if rid_p in open_versions and str(entry["version"]) != f"v{open_versions[rid_p]}":
            continue
        prev_p = packages_by_id.get(rid_p)
        if prev_p is None or str(entry["version"]) > str(prev_p["version"]):
            packages_by_id[rid_p] = entry

    events = load_events_jsonl(ledger_path) if ledger_path.exists() else []
    if events and not open_races:
        raise RuntimeError(
            f"Refusing to emit production snapshot from non-empty ledger ({len(events)} events) "
            "while zero competitive races are open"
        )
    prod_replay = replay_events(events, mode="production", verifier_keyring=verifier_keyring)
    assert_replay_invariants(prod_replay)
    fam_ids = {str(f["id"]) for f in reg["families"]}
    solved_archive: list[dict[str, Any]] = []
    approved_verifier_keys: set[tuple[str, int]] | None = None
    if approved_verifier_races_path is not None and approved_verifier_races_path.is_file():
        av_doc = json.loads(approved_verifier_races_path.read_text(encoding="utf-8"))
        approved_verifier_keys = {
            (str(r["race_id"]), int(r["spec_version"]))
            for r in (av_doc.get("races") or [])
            if isinstance(r, dict) and r.get("race_id") and r.get("spec_version") is not None
        }
    for race_obj in open_races:
        c_baselines = race_obj.get("case_baselines") or {}
        if not c_baselines:
            continue
        rid = str(race_obj["id"])
        spec_ver = int(race_obj["spec_version"])
        c_refs = race_obj.get("case_reference_incumbents") or {}
        hr_race = headroom_by_race.get(rid) or {}
        if hr_race and int(hr_race.get("spec_version") or 1) != spec_ver:
            hr_race = {}
        hr_cases = hr_race.get("cases") or {}
        pkg_entry = packages_by_id.get(rid)
        pkg_manifest = (
            manifest_info.get((str(pkg_entry["race_id"]), str(pkg_entry["version"])))
            if manifest_info and pkg_entry is not None
            else None
        )
        full_pkg_info = _build_package_info(
            pkg_entry,
            include_inline_text=False,
            include_exported_details=True,
            manifest_meta=pkg_manifest,
        )
        # Primary families already carry full package_info in families[]; attach directly for classical races.
        if rid not in fam_ids:
            race_obj["package_info"] = full_pkg_info
        if hr_race.get("contract_classification") is not None:
            race_obj["contract_classification"] = str(hr_race["contract_classification"])
        if hr_race.get("executable_scope_note") is not None:
            race_obj["executable_scope_note"] = str(hr_race["executable_scope_note"])

        case_incumbents: dict[str, dict[str, Any]] = {}
        agg_cost = 0
        for cid in sorted(c_baselines):
            cbase = int(c_baselines[cid])
            cref_raw = c_refs.get(cid)
            cref = int(cref_raw) if cref_raw is not None else None
            cinc = prod_replay.case_incumbents.get((rid, spec_ver, cid))
            best = cbase
            source = "frozen_baseline"
            entry_id: str | None = None
            if cref is not None and cref < best:
                best = cref
                source = "verified_reference"
            if cinc is not None and int(cinc["work_cost"]) < best:
                best = int(cinc["work_cost"])
                source = "competitive_record"
                entry_id = str(cinc["entry_id"])
            case_incumbents[cid] = {
                "cost": best,
                "baseline_cost": cbase,
                "reference_cost": cref,
                "savings_pct": round(100.0 * (1.0 - (best / cbase)), 6),
                "source": source,
                "entry_id": entry_id,
            }
            agg_cost += best
        race_obj["case_incumbents"] = case_incumbents
        race_obj["aggregate_incumbent_cost"] = agg_cost
        race_obj["aggregate_savings_pct"] = round(
            100.0 * (1.0 - (agg_cost / int(race_obj["baseline_cost"]))), 6
        )

        race_lifecycle = str(hr_race.get("lifecycle_state") or "open")
        race_obj["lifecycle_state"] = race_lifecycle
        race_obj["lower_bound"] = (
            int(hr_race["lower_bound"])
            if isinstance(hr_race.get("lower_bound"), int) and not isinstance(hr_race.get("lower_bound"), bool)
            else None
        )
        race_obj["lower_bound_status"] = str(hr_race.get("lower_bound_status") or "unknown")
        race_obj["optimality_gap_pct"] = (
            0.0 if race_lifecycle == "optimal" and race_obj["lower_bound"] == agg_cost else hr_race.get("optimality_gap_pct")
        )
        if hr_race.get("headroom_status") is not None:
            race_obj["headroom_status"] = str(hr_race["headroom_status"])
        if hr_race.get("headroom_note") is not None:
            race_obj["headroom_note"] = str(hr_race["headroom_note"])
        if hr_race.get("lower_bound_axioms"):
            race_obj["lower_bound_axioms"] = [str(a) for a in hr_race["lower_bound_axioms"]]
        if hr_race.get("lower_bound_replay_command"):
            race_obj["lower_bound_replay_command"] = str(hr_race["lower_bound_replay_command"])

        race_thms: list[str] = []
        # Honest measured search_space_status + headroom_status per case (#422 / #428 / #430 / #542 / #550),
        # reconciled dynamically against live competitive incumbents U and verified lower bounds L.
        for cid, cinfo in race_obj["case_incumbents"].items():
            hc = hr_cases.get(cid) or {}
            hr_st = str(hc.get("headroom_status") or "")
            if not hr_st:
                if rid == "O02" and cid == "O02-2":
                    hr_st = "VERIFIER_LIMITED"
                elif rid == "O02" and cid == "O02-3":
                    hr_st = "POTENTIALLY_VERIFIER_LIMITED"
                elif rid == "O02" and cid == "O02-1":
                    hr_st = "HEADROOM_DEMONSTRATED"
                else:
                    hr_st = "HEADROOM_UNKNOWN"

            best_u = int(cinfo["cost"])
            cbase_i = int(cinfo["baseline_cost"])
            cref_i = cinfo.get("reference_cost")
            cinfo["incumbent_cost"] = best_u
            cinfo["historical_improvement_vs_baseline"] = cbase_i - best_u
            cinfo["historical_improvement_vs_reference"] = (
                (int(cref_i) - best_u) if isinstance(cref_i, int) and not isinstance(cref_i, bool) else None
            )

            # Resolve strongest formally verified lower bound L from static Lean theorems + live ledger bounds.
            lb_val: int | None = (
                int(hc["lower_bound"])
                if isinstance(hc.get("lower_bound"), int) and not isinstance(hc.get("lower_bound"), bool)
                else None
            )
            lb_status = str(hc.get("lower_bound_status") or ("exact" if lb_val is not None and hr_st == "PROVEN_OPTIMAL" else ("proved" if lb_val is not None else "unknown")))
            lb_thm = str(hc["lower_bound_theorem"]) if hc.get("lower_bound_theorem") else None
            live_lb = prod_replay.lower_bound_incumbents.get((rid, spec_ver, cid))
            if isinstance(live_lb, dict):
                live_lb_val = live_lb.get("lower_bound")
                if isinstance(live_lb_val, int) and not isinstance(live_lb_val, bool):
                    if lb_val is None or live_lb_val > lb_val:
                        lb_val = live_lb_val
                        lb_status = "exact" if lb_val == best_u and str(live_lb.get("admissible_space") or "") == "full_admissible_space" else "proved"
                        if live_lb.get("theorem_name"):
                            lb_thm = str(live_lb["theorem_name"])
                        if lb_val == best_u and str(live_lb.get("admissible_space") or "") == "full_admissible_space":
                            hr_st = "PROVEN_OPTIMAL"

            if lb_val is not None:
                cinfo["lower_bound"] = lb_val
                cinfo["verified_lower_bound"] = lb_val
                rem_gap = best_u - lb_val
                cinfo["remaining_provable_gap"] = rem_gap
                cinfo["optimality_gap_pct"] = (
                    round(100.0 * rem_gap / best_u, 4) if best_u > 0 else (0.0 if rem_gap == 0 else None)
                )
            else:
                cinfo["verified_lower_bound"] = None
                cinfo["remaining_provable_gap"] = None
                cinfo["optimality_gap_pct"] = None
            cinfo["lower_bound_status"] = lb_status
            if lb_thm:
                cinfo["lower_bound_theorem"] = lb_thm
                race_thms.append(lb_thm)
            if hc.get("lower_bound_axioms") and race_lifecycle != "optimal":
                cinfo["lower_bound_axioms"] = [str(a) for a in hc["lower_bound_axioms"]]

            # Reconcile headroom_status and headroom_note against live (baseline, reference, U, L).
            beats_ref = cinfo["source"] == "competitive_record" or (
                isinstance(cref_i, int) and not isinstance(cref_i, bool) and best_u < int(cref_i)
            )
            raw_note = str(hc.get("headroom_note") or "")
            if hr_st == "PROVEN_OPTIMAL":
                cinfo["remaining_headroom_status"] = "proven_optimal"
                cinfo["headroom_note"] = raw_note or (
                    f"Baseline {cbase_i}, reference {cref_i}, incumbent U={best_u}, certified lower bound L={lb_val} "
                    f"(remaining provable gap 0; formally proved optimal)."
                )
            elif hr_st in ("VERIFIER_LIMITED", "POTENTIALLY_VERIFIER_LIMITED"):
                cinfo["remaining_headroom_status"] = "bounded_gap" if lb_val is not None else "unbounded_open"
                if beats_ref and any(p in raw_note.lower() for p in _CONTRADICTORY_HEADROOM_PHRASES):
                    cinfo["headroom_note"] = (
                        f"Baseline {cbase_i}, verified reference {cref_i}, live competitive incumbent U={best_u} "
                        f"({cinfo.get('entry_id')}); verifier-scoped contract ({hr_st})."
                    )
                elif raw_note:
                    cinfo["headroom_note"] = raw_note
            elif beats_ref:
                if hr_st == "HEADROOM_UNKNOWN":
                    hr_st = "HEADROOM_DEMONSTRATED"
                cinfo["remaining_headroom_status"] = "bounded_gap" if lb_val is not None else "unbounded_open"
                entry_tag = f" ({cinfo['entry_id']})" if cinfo.get("entry_id") else ""
                ref_part = f", verified reference {cref_i}" if cref_i is not None else ""
                if lb_val is not None:
                    cinfo["headroom_note"] = (
                        f"Baseline {cbase_i}{ref_part}, live competitive incumbent U={best_u}{entry_tag}; "
                        f"certified lower bound L={lb_val} (remaining provable gap {best_u - lb_val}). "
                        "Historical improvement over baseline/reference does not establish further headroom below U."
                    )
                else:
                    cinfo["headroom_note"] = (
                        f"Baseline {cbase_i}{ref_part}, live competitive incumbent U={best_u}{entry_tag}; "
                        "no certified lower bound yet (remaining headroom below U is open/unknown)."
                    )
            else:
                cinfo["remaining_headroom_status"] = "bounded_gap" if lb_val is not None else "unbounded_open"
                if raw_note and not (lb_val is not None and "neither a universal lean lower bound" in raw_note.lower()):
                    cinfo["headroom_note"] = raw_note
                else:
                    ref_part = f", verified reference {cref_i}" if cref_i is not None else ""
                    lb_part = (
                        f"certified lower bound L={lb_val} (remaining provable gap {best_u - lb_val})"
                        if lb_val is not None
                        else "no certified lower bound yet"
                    )
                    cinfo["headroom_note"] = (
                        f"Baseline {cbase_i}{ref_part}; no competitive record below reference yet; "
                        f"{lb_part}; open for algorithmic discovery or formal lower-bound certification."
                    )
            cinfo["headroom_status"] = hr_st

            if hr_st == "PROVEN_OPTIMAL":
                cinfo["search_space_status"] = "formally_optimal"
            elif hr_st == "VERIFIER_LIMITED":
                cinfo["search_space_status"] = "verifier_limited"
                cinfo["search_space_note"] = (
                    "Every solution our current verifier can recognise has reached its limit. "
                    "Help us discover a new way to prove better solutions. "
                    "(Shipped 102 is restricted min in TopKCert(w<=4); unrestricted dev probe reached 96 "
                    "across all 242,825 hw<=5 inputs, awaiting SAT/LRAT or w<=16 Lean verifier.)"
                )
            elif hr_st == "POTENTIALLY_VERIFIER_LIMITED":
                cinfo["search_space_status"] = "potentially_verifier_limited"
                cinfo["search_space_note"] = (
                    "Shipped 292 matched TopKCert(w<=4) DP. Lean now allows leaf(w<=8) + partitionMerge; "
                    "unrestricted dev probe reached 276 (awaiting w<=16 cert or SAT/LRAT Lean verifier)."
                )
            else:
                cinfo["search_space_status"] = "open"
                if rid == "O02" and cid == "O02-1":
                    live_note = (
                        f"PR #74 live record: {cinfo['cost']} ({cinfo['entry_id']})."
                        if cinfo["source"] == "competitive_record" and cinfo["entry_id"]
                        else "Shipped 35 matched TopKCert(w<=4); unrestricted dev probe reached 31."
                    )
                    cinfo["search_space_note"] = (
                        "Unrestricted cert-free Lean 4.14.0 verification enabled via checkTopKHammingLeK_sound "
                        f"(697 Hamming-weight<=3 inputs). {live_note}"
                    )

            cinfo_cost = cinfo.get("cost")
            impossible_strict = isinstance(cinfo_cost, int) and not isinstance(cinfo_cost, bool) and cinfo_cost <= 0
            cinfo["bot_eligible"] = (
                hr_st not in ("PROVEN_OPTIMAL", "VERIFIER_LIMITED")
                and hc.get("bot_eligible") is not False
                and not impossible_strict
                and is_case_bot_eligible(race_obj["lifecycle_state"], cinfo["search_space_status"])
            )

        # Reconcile race-level headroom_status, headroom_note, lower_bound, and gap from live per-case states.
        case_vals = list(race_obj["case_incumbents"].values())
        case_hr_statuses = [str(ci.get("headroom_status") or "HEADROOM_UNKNOWN") for ci in case_vals]
        case_lbs = [ci.get("lower_bound") for ci in case_vals]
        if case_vals and all(isinstance(x, int) and not isinstance(x, bool) for x in case_lbs):
            agg_lb = sum(int(x) for x in case_lbs)
            race_obj["lower_bound"] = agg_lb
            race_obj["remaining_provable_gap"] = agg_cost - agg_lb
            race_obj["optimality_gap_pct"] = (
                round(100.0 * (agg_cost - agg_lb) / agg_cost, 4) if agg_cost > 0 else (0.0 if agg_cost == agg_lb else None)
            )
            race_obj["lower_bound_status"] = "exact" if agg_lb == agg_cost else "proved"
        elif any(isinstance(x, int) and not isinstance(x, bool) for x in case_lbs):
            race_obj["lower_bound_status"] = "partial"
            race_obj["remaining_provable_gap"] = None
            race_obj["optimality_gap_pct"] = None
        else:
            race_obj["remaining_provable_gap"] = None
            race_obj["optimality_gap_pct"] = None

        race_has_comp = any(
            ci.get("source") == "competitive_record"
            or (
                isinstance(ci.get("reference_cost"), int)
                and int(ci["cost"]) < int(ci["reference_cost"])
            )
            for ci in case_vals
        )
        if case_hr_statuses and all(s == "PROVEN_OPTIMAL" for s in case_hr_statuses):
            race_obj["headroom_status"] = "PROVEN_OPTIMAL"
            race_lifecycle = "optimal"
            race_obj["lifecycle_state"] = "optimal"
        elif race_has_comp:
            if str(race_obj.get("headroom_status") or "") in ("", "HEADROOM_UNKNOWN"):
                race_obj["headroom_status"] = "HEADROOM_DEMONSTRATED"
            r_note_cur = str(race_obj.get("headroom_note") or "")
            if not r_note_cur or any(p in r_note_cur.lower() for p in _CONTRADICTORY_HEADROOM_PHRASES):
                n_comp = sum(1 for ci in case_vals if ci.get("source") == "competitive_record")
                ref_tot = race_obj.get("reference_total_cost")
                ref_str = f", reference total {ref_tot}" if ref_tot is not None else ""
                lb_r = race_obj.get("lower_bound")
                lb_str = (
                    f"; certified lower bound total L={lb_r} (remaining provable gap {agg_cost - lb_r})"
                    if isinstance(lb_r, int)
                    else "; no full-race certified lower bound yet (remaining headroom below U is open/unknown)"
                )
                race_obj["headroom_note"] = (
                    f"Baseline total {race_obj['baseline_cost']}{ref_str}, live aggregate incumbent U={agg_cost} "
                    f"({n_comp}/{len(case_vals)} case(s) improved via verified competitive records){lb_str}."
                )

        if race_thms and race_lifecycle == "optimal":
            race_obj["lower_bound_theorem"] = ", ".join(race_thms)
        assignable_case_ids = sorted(
            cid for cid, cinfo in race_obj["case_incumbents"].items() if cinfo["bot_eligible"]
        )
        for case_spec in race_obj.get("cases", []):
            cid = str(case_spec.get("case_id", ""))
            cinfo = race_obj["case_incumbents"].get(cid)
            if isinstance(cinfo, dict):
                case_spec["search_space_status"] = cinfo["search_space_status"]
                if "search_space_note" in cinfo:
                    case_spec["search_space_note"] = cinfo["search_space_note"]
                case_spec["headroom_status"] = cinfo["headroom_status"]
                if "lower_bound" in cinfo:
                    case_spec["lower_bound"] = cinfo["lower_bound"]
                if "lower_bound_status" in cinfo:
                    case_spec["lower_bound_status"] = cinfo["lower_bound_status"]
                if "lower_bound_theorem" in cinfo:
                    case_spec["lower_bound_theorem"] = cinfo["lower_bound_theorem"]
                case_spec["bot_eligible"] = bool(cinfo["bot_eligible"])
        race_sss, race_ss_note = describe_search_space_status(
            rid,
            {cid: cinfo["search_space_status"] for cid, cinfo in race_obj["case_incumbents"].items()},
        )
        race_obj["search_space_status"] = race_sss
        race_obj["search_space_note"] = race_ss_note
        race_obj["assignable_case_ids"] = assignable_case_ids
        race_obj["bot_eligible"] = race_lifecycle == "open" and len(assignable_case_ids) > 0
        # Fail-closed drift guard: exclude any race missing from the approved production verifier pin
        # without disrupting unrelated open races.
        if (
            approved_verifier_keys is not None
            and race_lifecycle == "open"
            and (rid, spec_ver) not in approved_verifier_keys
        ):
            for cinfo in race_obj["case_incumbents"].values():
                cinfo["bot_eligible"] = False
                cinfo["search_space_note"] = (
                    "verifier_pin_pending: excluded from active task assignment until approved "
                    "production verifier supports this exact contract."
                )
            for case_spec in race_obj.get("cases", []):
                case_spec["bot_eligible"] = False
            race_obj["assignable_case_ids"] = []
            race_obj["bot_eligible"] = False
            race_obj["search_space_note"] = (
                "verifier_pin_pending: excluded from active task assignment until approved "
                "production verifier supports this exact contract."
            )

        if race_lifecycle == "optimal":
            solved_archive.append(
                _build_solved_archive_record(
                    race_obj,
                    hr_race,
                    full_pkg_info,
                    closed_at=str(hr_race.get("closed_at") or "2026-12-29T12:27:46Z"),
                )
            )
    existing_arch_ids = {str(item["id"]) for item in solved_archive}
    solved_archive.extend(
        _collect_archived_prior_version_solved_records(
            open_races,
            existing_ids=existing_arch_ids,
        )
    )
    solved_archive.sort(key=lambda item: (str(item["race_id"]), int(item["spec_version"])))
    from security.capabilities import assert_runtime_matches_capabilities, load_capabilities

    assert_runtime_matches_capabilities()
    capabilities_doc = load_capabilities()
    coverage_summary, coverage_by_id = _load_coverage_matrix()
    family_aliases, classical_backlog = _load_classical_and_aliases(reg)
    exp_summary = (
        expansion_summary
        if expansion_summary is not None
        else _build_expansion_artifacts()[0]
    )
    activation_matrix_summary = _build_activation_matrix_summary()
    ml_frontier_doc = _load_ml_frontier_roadmap()
    _ml_total_fams, _ml_roadmap_fams, _ml_gen2_fams = _compute_ml_frontier_family_counts(
        ml_frontier_doc, open_races
    )
    tutorials = _order_tutorials(reg["tutorials"])
    open_races_by_id = {str(r["id"]): r for r in open_races}
    families = _build_draft_families(
        reg["families"],
        coverage_by_id=coverage_by_id,
        packages_by_id=packages_by_id,
        open_ids=set(open_versions.keys()),
        open_races_by_id=open_races_by_id,
        manifest_info=manifest_info,
    )
    active_races = [r for r in open_races if str(r.get("lifecycle_state", "open")) == "open"]
    intake_paused = len(active_races) == 0
    if intake_paused:
        status_msg = (
            "Public competitive intake is paused while checkers, baselines, and "
            "isolated hardware reviews are completed. Browse all 144 draft challenges "
            "and plain-text agent.txt briefs without signing in; future public "
            "submissions use PRs to race-to-zero/open-algorithm-agents."
        )
    else:
        primary_open = sum(1 for r in active_races if r.get("source", "primary") == "primary")
        classical_open = sum(1 for r in active_races if r.get("source") == "classical")
        ml_frontier_open = sum(1 for r in active_races if r.get("source") == "ml_frontier")
        if len(active_races) <= 6:
            open_labels = ", ".join(f"{r['id']} v{r['spec_version']}" for r in active_races)
            status_msg = (
                f"Stage 2 CPU-only competition is OPEN for clean-room Apache-2.0 races "
                f"({open_labels}) via PRs to race-to-zero/open-algorithm-agents. "
                "M03 remains closed pending legal review; isolated GPU benchmarking planned for a future stage."
            )
        else:
            classical_noun = "classical race" if classical_open == 1 else "classical races"
            assignable_total = sum(len(r.get("assignable_case_ids", [])) for r in active_races)
            ml_clause = (
                f", {ml_frontier_open} ML Frontier races" if ml_frontier_open else ""
            )
            status_msg = (
                f"Stage 2 CPU-only competition is OPEN for {len(active_races)} active clean-room "
                f"Apache-2.0 races ({primary_open} primary families, {classical_open} {classical_noun}{ml_clause}, "
                f"{assignable_total} assignable open cases). {len(solved_archive)} formally optimal "
                "families are archived under /archive/ (shipped references earn 0 pts). "
                "Submit candidate.sbean via PR to race-to-zero/open-algorithm-agents."
            )
    snapshot: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "fixture_mode": "production",
        "generated_at": generated_at,
        "last_scientific_record_utc": _latest_scientific_record_utc(events),
        "last_synced_utc": generated_at,
        "intake_paused": intake_paused,
        "intake_status_message": status_msg,
        "counts": _compute_counts(
            families,
            tutorials,
            open_races,
            classical_backlog=classical_backlog,
            family_aliases=family_aliases,
            solved_archive=solved_archive,
            ml_frontier_total_families=_ml_total_fams,
            ml_frontier_roadmap_families=_ml_roadmap_fams,
            ml_frontier_gen2_families=_ml_gen2_fams,
        ),
        "tutorials": tutorials,
        "families": families,
        "references": dict(reg["references"]),
        "open_races": open_races,
        "entries": list(prod_replay.entries) if events else [],
        "gpu_timings": list(prod_replay.gpu_timings) if events else [],
        "corrections": list(prod_replay.corrections) if events else [],
        "log": list(prod_replay.log) if events else [],
        "contributors": list(prod_replay.contributors) if events else [],
        "handoffs": [],
        "solved_archive": solved_archive,
        "readiness_summary": _build_readiness_summary(),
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
        "optimiser_discovery": _build_production_optimiser_discovery(
            optimiser_events=list(prod_replay.optimiser_events) if events else [],
            entries=list(prod_replay.entries) if events else [],
        ),
        "performance_evidence": _build_production_performance_evidence(),
        "coverage_summary": coverage_summary,
        "family_aliases": family_aliases,
        "classical_backlog": classical_backlog,
        "expansion_summary": exp_summary,
        "community": _build_community_block(
            discussions_snapshot_path=discussions_snapshot_path or DEFAULT_DISCUSSIONS_SNAPSHOT_PATH,
            research_issues_snapshot_path=research_issues_snapshot_path or DEFAULT_RESEARCH_ISSUES_SNAPSHOT_PATH,
            live_activity_snapshot_path=live_activity_snapshot_path,
            quarantine_index_path=quarantine_index_path,
            clearance_index_path=clearance_index_path,
            generated_at=generated_at,
        ),
        "continuity": _build_continuity_block(),
        "governance_mode": str(capabilities_doc["governance_mode"]),
        "target_governance_mode": str(capabilities_doc["target_governance_mode"]),
        "governance_disclosure": _build_governance_disclosure(),
        "submissions_repo_url": SUBMISSIONS_REPO_URL,
        "activation_matrix_summary": activation_matrix_summary,
        "authorship_summary": _build_authorship_summary(
            list(prod_replay.entries) if events else [],
            list(prod_replay.contributors) if events else [],
        ),
        **_build_discovery_telemetry(entries=list(prod_replay.entries) if events else []),
        "capabilities": capabilities_doc,
    }
    if ml_frontier_doc is not None:
        snapshot["ml_frontier"] = ml_frontier_doc
    _enforce_publication_licence_gate(reg, open_races, open_race_versions=open_versions)
    open_prs_list: list[dict[str, Any]] | None = None
    if open_prs_json_path is not None and open_prs_json_path.is_file():
        raw_prs = json.loads(open_prs_json_path.read_text(encoding="utf-8"))
        if isinstance(raw_prs, list):
            open_prs_list = raw_prs
        elif isinstance(raw_prs, dict) and isinstance(raw_prs.get("open_prs"), list):
            open_prs_list = raw_prs["open_prs"]
    eff_ri_path = research_issues_snapshot_path or DEFAULT_RESEARCH_ISSUES_SNAPSHOT_PATH
    ri_snap_data = (
        json.loads(eff_ri_path.read_text(encoding="utf-8"))
        if eff_ri_path.is_file()
        else None
    )
    _attach_task_index(
        snapshot,
        events=events,
        open_prs=open_prs_list,
        research_issues_snapshot=ri_snap_data if isinstance(ri_snap_data, dict) else None,
    )
    _validate_snapshot(snapshot, expected_mode="production")
    return snapshot


def build_dev_fixtures_snapshot(
    *,
    registry: dict[str, Any] | None = None,
    dev_ledger_path: Path = DEFAULT_DEV_LEDGER,
    generated_at: str = DEFAULT_DEV_GENERATED_AT,
    expansion_summary: dict[str, Any] | None = None,
    verifier_keyring: dict[str, Any] | None = None,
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

    replay = replay_events(events, mode="development", verifier_keyring=verifier_keyring)
    assert_replay_invariants(replay)
    from security.capabilities import assert_runtime_matches_capabilities, load_capabilities

    assert_runtime_matches_capabilities()
    capabilities_doc = load_capabilities()
    coverage_summary, coverage_by_id = _load_coverage_matrix()
    family_aliases, classical_backlog = _load_classical_and_aliases(reg)
    exp_summary = (
        expansion_summary
        if expansion_summary is not None
        else _build_expansion_artifacts()[0]
    )
    activation_matrix_summary = _build_activation_matrix_summary()
    tutorials = _order_tutorials(reg["tutorials"])
    families = _build_draft_families(reg["families"], coverage_by_id=coverage_by_id)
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
    dev_solved_archive: list[dict[str, Any]] = []
    snapshot: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "fixture_mode": "development_only",
        "generated_at": generated_at,
        "last_scientific_record_utc": _latest_scientific_record_utc(events),
        "last_synced_utc": generated_at,
        "intake_paused": True,
        "intake_status_message": (
            "DEVELOPMENT FIXTURES ONLY — synthetic records, points, and timings for "
            "local UI rehearsal. Never publish to production."
        ),
        "counts": _compute_counts(
            families,
            tutorials,
            open_races,
            classical_backlog=classical_backlog,
            family_aliases=family_aliases,
            solved_archive=dev_solved_archive,
        ),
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
        "solved_archive": dev_solved_archive,
        "readiness_summary": _build_readiness_summary(),
        "transparency": transparency_block,
        "agents": agents_block,
        "optimiser_discovery": _build_dev_optimiser_discovery(),
        "performance_evidence": _build_dev_performance_evidence(),
        "coverage_summary": coverage_summary,
        "family_aliases": family_aliases,
        "classical_backlog": classical_backlog,
        "expansion_summary": exp_summary,
        "community": _build_community_block(),
        "continuity": _build_continuity_block(),
        "governance_mode": str(capabilities_doc["governance_mode"]),
        "target_governance_mode": str(capabilities_doc["target_governance_mode"]),
        "submissions_repo_url": SUBMISSIONS_REPO_URL,
        "activation_matrix_summary": activation_matrix_summary,
        "authorship_summary": _build_authorship_summary(annotated_entries, replay.contributors),
        **_build_discovery_telemetry(entries=annotated_entries),
        "capabilities": capabilities_doc,
    }
    _attach_task_index(snapshot)
    _validate_snapshot(snapshot, expected_mode="development_only")
    return snapshot


def _write_atomic(target: Path, data: bytes) -> None:
    target.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=".tmp-", dir=str(target.parent))
    try:
        with os.fdopen(fd, "wb") as handle:
            handle.write(data)
        os.chmod(tmp_name, 0o644)
        os.replace(tmp_name, target)
    except Exception:
        if os.path.exists(tmp_name):
            os.unlink(tmp_name)
        raise


def write_snapshot_bundle(
    snapshot: dict[str, Any],
    out_dir: Path,
    *,
    extra_files: dict[str, bytes] | None = None,
    max_bytes: int = MAX_PUBLIC_SNAPSHOT_BYTES,
    clean_challenges_dir: bool = False,
) -> str:
    """Write deterministic compact snapshot.json and manifest.sha256, returning hex SHA-256.

    Compact serialization keeps both public and dev-fixture bundles well under
    the 1 MiB strict JSON loader limit even with 144 embedded contracts,
    task_index, coverage_summary, optimiser_discovery, performance_evidence,
    classical_backlog, and expansion_summary.
    """
    encoded = (
        json.dumps(snapshot, separators=(",", ":"), ensure_ascii=False, sort_keys=False) + "\n"
    ).encode("utf-8")
    if len(encoded) > max_bytes:
        raise RuntimeError(
            f"Snapshot exceeds strict byte cap: {len(encoded)} > {max_bytes} bytes"
        )
    digest = _sha256_bytes(encoded)
    if clean_challenges_dir:
        challenges_out = out_dir / "challenges"
        expected_challenge_rels = {
            rel for rel in (extra_files or {}) if rel.startswith("challenges/")
        }
        if challenges_out.is_dir():
            for existing in sorted(challenges_out.rglob("*"), reverse=True):
                rel_ex = existing.relative_to(out_dir).as_posix()
                if existing.is_symlink() or existing.is_file():
                    if rel_ex not in expected_challenge_rels:
                        existing.unlink()
                elif existing.is_dir():
                    try:
                        existing.rmdir()
                    except OSError:
                        pass
    _write_atomic(out_dir / "snapshot.json", encoded)
    manifest_lines = [f"{digest}  snapshot.json"]
    if extra_files:
        for rel_name in sorted(extra_files):
            payload = extra_files[rel_name]
            _write_atomic(out_dir / rel_name, payload)
            manifest_lines.append(f"{_sha256_bytes(payload)}  {rel_name}")
    manifest = ("\n".join(manifest_lines) + "\n").encode("utf-8")
    _write_atomic(out_dir / "manifest.sha256", manifest)
    return digest


def export_all(
    *,
    public_dir: Path = DEFAULT_PUBLIC_DIR,
    dev_dir: Path = DEFAULT_DEV_DIR,
    prod_generated_at: str = DEFAULT_PRODUCTION_GENERATED_AT,
    dev_generated_at: str = DEFAULT_DEV_GENERATED_AT,
    open_prs_json_path: Path | None = None,
    discussions_snapshot_path: Path | None = None,
    research_issues_snapshot_path: Path | None = None,
    live_activity_snapshot_path: Path | None = None,
    quarantine_index_path: Path | None = None,
    clearance_index_path: Path | None = None,
    approved_verifier_races_path: Path | None = None,
) -> tuple[str, str]:
    from challenges.packages import list_challenge_packages

    registry = _load_verified_registry()
    exp_summary, catalogue_bytes, _catalogue_sha = _build_expansion_artifacts()
    open_races_preview, open_versions_preview = _build_open_races_from_packages(registry)
    all_pkgs = list_challenge_packages()
    export_pkg_entries: list[dict[str, Any]] = []
    for pkg in all_pkgs:
        rid = str(pkg["race_id"])
        ver_str = str(pkg["version"])
        spec_ver = int(ver_str.lstrip("v")) if ver_str.lstrip("v").isdigit() else -1
        if (rid in open_versions_preview and spec_ver == open_versions_preview[rid]) or (
            rid == "M03" and ver_str == "v1"
        ):
            export_pkg_entries.append(pkg)
        elif rid in open_versions_preview and 1 <= spec_ver < open_versions_preview[rid]:
            v_cases = REPO_ROOT / "challenges" / rid / ver_str / "cases.json"
            if v_cases.is_file():
                try:
                    c_doc = json.loads(v_cases.read_text(encoding="utf-8"))
                    c_list = c_doc.get("cases") if isinstance(c_doc, dict) else None
                    if (
                        isinstance(c_list, list)
                        and c_list
                        and all(
                            isinstance(c, dict)
                            and c.get("headroom_status") == "PROVEN_OPTIMAL"
                            and c.get("lifecycle_state") == "optimal"
                            for c in c_list
                        )
                    ):
                        export_pkg_entries.append(pkg)
                except (OSError, json.JSONDecodeError):
                    pass
    challenge_artifacts, manifest_info = _collect_public_challenge_artifacts(export_pkg_entries)

    prod_snapshot = build_production_snapshot(
        registry=registry,
        generated_at=prod_generated_at,
        expansion_summary=exp_summary,
        manifest_info=manifest_info,
        open_prs_json_path=open_prs_json_path,
        discussions_snapshot_path=discussions_snapshot_path,
        research_issues_snapshot_path=research_issues_snapshot_path,
        live_activity_snapshot_path=live_activity_snapshot_path,
        quarantine_index_path=quarantine_index_path,
        clearance_index_path=clearance_index_path,
        approved_verifier_races_path=approved_verifier_races_path,
    )
    extra_public: dict[str, bytes] = {"expansion-catalogue.json": catalogue_bytes}
    extra_public.update(challenge_artifacts)
    prod_sha = write_snapshot_bundle(
        prod_snapshot,
        public_dir,
        extra_files=extra_public,
        max_bytes=MAX_PUBLIC_SNAPSHOT_BYTES,
        clean_challenges_dir=True,
    )

    dev_snapshot = build_dev_fixtures_snapshot(
        registry=registry,
        generated_at=dev_generated_at,
        expansion_summary=exp_summary,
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
    parser.add_argument(
        "--sync-now",
        action="store_true",
        help="Stamp production last_synced_utc / generated_at with current UTC wall-clock time.",
    )
    parser.add_argument("--open-prs-json", type=Path, default=None)
    parser.add_argument("--discussions-snapshot", type=Path, default=None)
    parser.add_argument("--research-issues-snapshot", type=Path, default=None)
    parser.add_argument("--live-activity-snapshot", type=Path, default=None)
    parser.add_argument("--quarantine-index", type=Path, default=None)
    parser.add_argument("--clearance-index", type=Path, default=None)
    parser.add_argument("--approved-verifier-races", type=Path, default=None)
    args = parser.parse_args(argv)

    prod_generated_at = (
        datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        if args.sync_now
        else args.prod_generated_at
    )
    prod_sha, dev_sha = export_all(
        public_dir=args.public_dir,
        dev_dir=args.dev_dir,
        prod_generated_at=prod_generated_at,
        dev_generated_at=args.dev_generated_at,
        open_prs_json_path=args.open_prs_json,
        discussions_snapshot_path=args.discussions_snapshot,
        research_issues_snapshot_path=args.research_issues_snapshot,
        live_activity_snapshot_path=args.live_activity_snapshot,
        quarantine_index_path=args.quarantine_index,
        clearance_index_path=args.clearance_index,
        approved_verifier_races_path=args.approved_verifier_races,
    )
    print(f"[export_snapshot] public:       {args.public_dir / 'snapshot.json'}  sha256={prod_sha}")
    print(f"[export_snapshot] dev-fixtures: {args.dev_dir / 'snapshot.json'}  sha256={dev_sha}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
