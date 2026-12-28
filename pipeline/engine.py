# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Autonomous data-only discovery pipeline engine (fail-closed behind disabled flags).

Lifecycle:
    submit -> screen -> claim_next_job (pull-based) -> record_verifier_receipt
    -> reconcile_and_publish_batch -> update_incumbent -> refresh_task_index
    (+ independent subsystem suspension, identity/bird attribution, handoffs,
    incumbent notifications, deterministic `(cost, submitted_utc, canonical_sha256)`
    tie-breaking, and recovery-safe revocation).

Never writes into real `events/ledger.jsonl` or `snapshots/public/snapshot.json`
when running in `simulation_mode=True` against an isolated temp directory.
"""

from __future__ import annotations

import copy
from dataclasses import dataclass, field
from datetime import datetime, timezone
import hashlib
import json
import math
from pathlib import Path
import shutil
import time
from typing import Any, Mapping

from checkers.semantic import ALLOWED_LEAN_AXIOMS, verify_m03_sbean_semantics
from security.sandbox import (
    IsolationPolicy,
    evaluate_isolation_policy,
    production_isolation_policy,
)
from tools.handoff import (
    FactKind,
    HandoffSpec,
    NextCheckAction,
    RemainingQuestion,
    ReplayedFact,
)
from tools.identity import AuthorshipMode, IdentityRegistry
from transparency.cas import canonical_json_bytes, sha256_bytes
from transparency.recovery import find_dependent_discoveries
from worker.selector import build_task_index_from_snapshot

from .abuse import AbuseController, AbuseDecision
from .boundaries import BOT_DATA_PUBLISHER, BOT_INTAKE_SCREENER, BOT_VERIFIER_RUNNER
from .flags import AutonomyConfig, SuspensionController, default_production_config
from .reconciler import (
    ReconciliationError,
    assert_formal_proof_evidence,
    assert_no_llm_acceptance,
    commit_data_batch_atomically,
    rebuild_state_from_events,
    reconcile_records,
)

REPO_ROOT = Path(__file__).resolve().parent.parent


class PipelineDisabledError(RuntimeError):
    """Raised when attempting to run the pipeline or a suspended subsystem."""


def _utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _parse_utc(ts: str) -> datetime:
    text = ts.strip()
    if text.endswith("Z"):
        text = text[:-1] + "+00:00"
    try:
        dt = datetime.fromisoformat(text)
    except ValueError:
        return datetime.now(timezone.utc)
    return dt.replace(tzinfo=timezone.utc) if dt.tzinfo is None else dt.astimezone(timezone.utc)


def _synthetic_owner_id(contributor_id: str) -> int:
    """Stable positive integer owner ID when caller supplies a handle string only."""
    return 1_000_000 + (int(hashlib.sha256(contributor_id.encode("utf-8")).hexdigest()[:8], 16) % 900_000_000)


def verify_m03_sbean_independently(
    sbean_source: str | bytes,
    *,
    incumbent_cost: int | None,
    use_sandbox: bool = False,
    isolation_policy: IsolationPolicy | None = None,
) -> dict[str, Any]:
    """Independently verify an M03 `.sbean` submission via real Lean 4.14.0 replay.

    Enforces `RaceToZero.M03.checkM03_sound`, standard axiom allowlist
    (`Classical.choice`, `Quot.sound`, `propext`), zero-LLM acceptance, and
    strict cost reduction (`derived_cost < incumbent_cost`) when an incumbent
    exists. When `use_sandbox=True` or a production `isolation_policy` is
    passed, runs Lean 4.14.0 inside the disposable `bwrap` + cgroups v2 sandbox
    using narrow read-only `/opt/rtz-lean` and `/opt/rtz-lean-lib` mounts (zero
    `/home`, zero network) and fails closed with `status="unavailable"` if any
    required isolation primitive is missing.
    """
    raw = sbean_source.encode("utf-8") if isinstance(sbean_source, str) else bytes(sbean_source)
    canonical_sha256 = sha256_bytes(raw)

    if isolation_policy is not None:
        eff_policy: IsolationPolicy | None = isolation_policy
        eff_sandbox = bool(
            eff_policy.require_hard_isolation
            or eff_policy.require_network_isolation
            or eff_policy.require_fs_isolation
            or eff_policy.require_cgroup_limits
        )
    elif use_sandbox:
        eff_policy = production_isolation_policy()
        eff_sandbox = True
    else:
        eff_policy = None
        eff_sandbox = False

    if incumbent_cost is not None and (
        isinstance(incumbent_cost, bool) or not isinstance(incumbent_cost, int) or incumbent_cost < 0
    ):
        return {
            "status": "failed",
            "accepted": False,
            "proof_verified": False,
            "semantic_proved": False,
            "strict_improvement": False,
            "formal_replay_digest": canonical_sha256,
            "cost": None,
            "incumbent_cost": incumbent_cost,
            "theorem": "RaceToZero.M03.checkM03_sound",
            "lean_version": None,
            "axioms": [],
            "parser_mode": "none",
            "receipt_sha256": None,
            "canonical_plan_sha256": None,
            "llm_judgement_used": False,
            "sandbox_requested": eff_sandbox,
            "sandbox_used": False,
            "isolation_receipt": evaluate_isolation_policy(eff_policy).to_dict(),
            "reason": "incumbent_cost must be None or a non-negative integer.",
            "detail": "Invalid incumbent_cost parameter.",
        }

    sem = verify_m03_sbean_semantics(raw, replay_lean=True, isolation_policy=eff_policy)
    receipt = sem.replay_receipt or {}
    iso_receipt = sem.isolation_receipt or receipt.get("isolation_receipt") or evaluate_isolation_policy(eff_policy).to_dict()

    if eff_sandbox and iso_receipt.get("sandbox_status") == "unavailable":
        return {
            "status": "unavailable",
            "accepted": False,
            "proof_verified": False,
            "semantic_proved": False,
            "strict_improvement": False,
            "formal_replay_digest": canonical_sha256,
            "cost": None,
            "incumbent_cost": incumbent_cost,
            "theorem": "RaceToZero.M03.checkM03_sound",
            "lean_version": None,
            "axioms": [],
            "parser_mode": sem.parser_mode,
            "receipt_sha256": receipt.get("receipt_sha256"),
            "canonical_plan_sha256": receipt.get("canonical_plan_sha256"),
            "llm_judgement_used": False,
            "sandbox_requested": True,
            "sandbox_used": False,
            "isolation_receipt": iso_receipt,
            "reason": "sandbox_unavailable",
            "detail": iso_receipt.get("reason") or receipt.get("error") or "Required sandbox isolation unavailable.",
        }

    sandbox_used = bool(eff_sandbox and iso_receipt.get("sandbox_status") == "enforced")
    axioms = list(sem.axioms)
    disallowed = [a for a in axioms if a not in ALLOWED_LEAN_AXIOMS]
    semantic_proved = bool(
        sem.status == "proved"
        and sem.math_ok is True
        and isinstance(sem.derived_cost, int)
        and not isinstance(sem.derived_cost, bool)
        and receipt.get("accepted") is True
        and not disallowed
    )
    strict_improvement = bool(
        semantic_proved and (incumbent_cost is None or sem.derived_cost < incumbent_cost)
    )
    eligible = bool(semantic_proved and strict_improvement)

    if not semantic_proved:
        reason = receipt.get("error") or sem.detail or "Lean 4 semantic verification failed."
        status = "failed"
    elif not strict_improvement:
        reason = (
            f"No strict cost reduction: derived_cost {sem.derived_cost} is not strictly less "
            f"than incumbent_cost {incumbent_cost}."
        )
        status = "no_improvement"
    else:
        reason = None
        status = "proved"

    return {
        "status": status,
        "accepted": eligible,
        "proof_verified": eligible,
        "semantic_proved": semantic_proved,
        "strict_improvement": strict_improvement,
        "formal_replay_digest": canonical_sha256,
        "cost": sem.derived_cost if semantic_proved else None,
        "incumbent_cost": incumbent_cost,
        "theorem": sem.theorem,
        "lean_version": sem.lean_version,
        "axioms": axioms,
        "parser_mode": sem.parser_mode,
        "receipt_sha256": receipt.get("receipt_sha256"),
        "canonical_plan_sha256": receipt.get("canonical_plan_sha256"),
        "llm_judgement_used": False,
        "sandbox_requested": eff_sandbox,
        "sandbox_used": sandbox_used,
        "isolation_receipt": iso_receipt,
        "reason": reason,
        "detail": sem.detail,
    }


_SELF_DECLARED_ID_KEYS: frozenset[str] = frozenset({
    "owner_id",
    "owner_handle",
    "author_id",
    "contributor_user_id",
})


def _check_self_declared_identity_conflict(
    payload: bytes | str | Mapping[str, Any],
    *,
    auth_uid: int,
    auth_handle: str,
) -> str | None:
    """Reject any self-declared identity inside payload conflicting with authenticated owner."""
    obj: Any = None
    if isinstance(payload, Mapping):
        obj = payload
    elif isinstance(payload, (bytes, str)):
        text = payload.decode("utf-8", errors="ignore") if isinstance(payload, bytes) else payload
        stripped = text.lstrip()
        if stripped.startswith("{"):
            try:
                obj = json.loads(text)
            except ValueError:
                return None
    if not isinstance(obj, Mapping):
        return None
    for key in _SELF_DECLARED_ID_KEYS:
        if key not in obj or obj[key] is None:
            continue
        val = obj[key]
        if key == "owner_handle":
            if not isinstance(val, str) or val.strip().lstrip("@").lower() != auth_handle.lower():
                return f"Payload self-declared {key}={val!r} conflicts with authenticated handle {auth_handle!r}."
        else:
            if isinstance(val, bool) or str(val).strip() != str(auth_uid):
                return f"Payload self-declared {key}={val!r} conflicts with authenticated owner_id {auth_uid}."
    return None


@dataclass
class PipelineJob:
    """One pull-based verification job with lease expiry for offline worker failover."""

    job_id: str
    discovery_id: str
    contributor_id: str
    contributor_user_id: int
    agent_id: str
    agent_name: str
    race_id: str
    spec_version: int
    canonical_sha256: str
    cost_claim: int
    seq: int
    submitted_at: str
    authorship_mode: str = "human"
    slot: int = 0
    parent_discovery_id: str | None = None
    status: str = "queued"  # queued | leased | verified | rejected
    claimed_by: str | None = None
    lease_expires_mono: float | None = None
    verifier_receipt: dict[str, Any] | None = None
    attempts: int = 0
    payload_bytes: bytes = field(default=b"", repr=False)


class AutonomousPipeline:
    """Orchestrates pull-based autonomous discovery behind disabled production flags."""

    def __init__(
        self,
        config: AutonomyConfig | None = None,
        *,
        root_dir: str | Path | None = None,
        simulation_mode: bool = False,
        suspension: SuspensionController | None = None,
        abuse: AbuseController | None = None,
        identity_registry: IdentityRegistry | None = None,
    ) -> None:
        self.config = config if config is not None else default_production_config()
        self.simulation_mode = bool(simulation_mode)
        self.root_dir = Path(root_dir) if root_dir is not None else None
        self.suspension = suspension
        self.abuse = abuse if abuse is not None else AbuseController(
            max_submissions_per_contributor=self.config.max_submissions_per_contributor,
            max_submissions_per_race=self.config.max_submissions_per_race,
            max_verify_compute_units=self.config.max_verify_compute_units,
        )
        self.identities = identity_registry if identity_registry is not None else IdentityRegistry()

        if self.simulation_mode:
            if self.root_dir is None:
                raise PipelineDisabledError("simulation_mode=True requires an explicit isolated root_dir.")
            if self.root_dir.resolve() == REPO_ROOT.resolve():
                raise PipelineDisabledError(
                    "simulation_mode=True refuses to target the live repository root."
                )
        elif not self.config.pipeline_enabled:
            raise PipelineDisabledError(
                "Autonomous pipeline is DISABLED in production (AUTONOMOUS_PIPELINE_ENABLED=False). "
                "Use simulation_mode=True with an isolated temporary root_dir for local tests."
            )

        self._jobs: dict[str, PipelineJob] = {}
        self._events: list[dict[str, Any]] = []
        self._seq: int = 0
        self._incumbents: dict[str, dict[str, Any]] = {}
        self._task_index: dict[str, Any] | None = None
        self._handoffs: list[dict[str, Any]] = []
        self._notifications: list[dict[str, Any]] = []
        self._gpu_timings: list[dict[str, Any]] = []

    def _assert_not_suspended(
        self,
        *,
        race_id: str | None = None,
        subsystem: str | None = None,
    ) -> None:
        if self.suspension is None:
            return
        if subsystem is not None and self.suspension.is_subsystem_suspended(subsystem):
            raise PipelineDisabledError(
                f"Autonomous subsystem {subsystem!r} is suspended by a security maintainer."
            )
        if self.suspension.is_suspended(race_id):
            scope = f"race {race_id!r}" if race_id else "pipeline"
            raise PipelineDisabledError(f"Autonomous {scope} is suspended by a security maintainer.")

    def submit(
        self,
        *,
        contributor_id: str,
        race_id: str,
        payload: bytes | str | Mapping[str, Any],
        cost_claim: int,
        spec_version: int = 1,
        estimated_compute_units: int = 10,
        malicious: bool = False,
        submitted_at: str | None = None,
        contributor_user_id: int | None = None,
        parent_discovery_id: str | None = None,
        authorship_mode: str = "human",
        slot: int | None = None,
        request_new_slot: bool = False,
    ) -> dict[str, Any]:
        """Submit, screen, and attribute a candidate via `BOT_INTAKE_SCREENER`.

        ``authorship_mode`` is strictly attribution metadata (``"human"``,
        ``"ai_assisted"``, or ``"agent"``). Direct ``"human"`` and
        ``"ai_assisted"`` submissions allocate NO agent bird slot.
        """
        if not self.simulation_mode and not self.config.intake_enabled:
            raise PipelineDisabledError("Autonomous intake is DISABLED (AUTONOMOUS_INTAKE_ENABLED=False).")
        self._assert_not_suspended(race_id=race_id, subsystem="intake")
        if "screen_intake" not in BOT_INTAKE_SCREENER.permissions:
            raise PipelineDisabledError("Intake screener permission missing.")

        try:
            mode = (
                authorship_mode
                if isinstance(authorship_mode, AuthorshipMode)
                else AuthorshipMode(authorship_mode)
            )
        except ValueError as exc:
            raise ValueError(
                f"Invalid authorship_mode {authorship_mode!r}; expected 'human', 'ai_assisted', or 'agent'."
            ) from exc

        ts = submitted_at or _utc_now()
        uid = contributor_user_id if contributor_user_id is not None else _synthetic_owner_id(contributor_id)
        safe_handle = "".join(ch for ch in contributor_id if ch.isalnum() or ch == "-")[:39].strip("-") or "contrib"
        if not safe_handle[0].isalnum():
            safe_handle = f"u{safe_handle}"

        if isinstance(cost_claim, bool) or not isinstance(cost_claim, int) or cost_claim < 0:
            raise ValueError(f"cost_claim must be a non-negative integer, got {cost_claim!r}.")
        if isinstance(spec_version, bool) or not isinstance(spec_version, int) or spec_version < 1:
            raise ValueError(f"spec_version must be a positive integer, got {spec_version!r}.")
        if isinstance(estimated_compute_units, bool) or not isinstance(estimated_compute_units, int) or estimated_compute_units < 0:
            raise ValueError(f"estimated_compute_units must be a non-negative integer, got {estimated_compute_units!r}.")
        if isinstance(payload, Mapping):
            # Reject NaN/Infinity cleanly before screening.
            json.dumps(dict(payload), allow_nan=False)

        spoof_err = _check_self_declared_identity_conflict(
            payload,
            auth_uid=uid,
            auth_handle=safe_handle,
        )
        if spoof_err is not None:
            return {
                "accepted": False,
                "reason_code": "self_declared_identity_conflict",
                "detail": spoof_err,
                "canonical_sha256": None,
                "can_appeal": False,
                "quarantined_scope": None,
            }

        if mode in (AuthorshipMode.HUMAN, AuthorshipMode.AI_ASSISTED) and (
            slot not in (None, 0) or request_new_slot
        ):
            return {
                "accepted": False,
                "reason_code": "slot_requires_agent_mode",
                "detail": "Agent bird slots apply only when authorship_mode='agent'.",
                "canonical_sha256": None,
                "can_appeal": False,
                "quarantined_scope": None,
            }

        decision: AbuseDecision = self.abuse.screen_submission(
            contributor_id=contributor_id,
            race_id=race_id,
            payload=payload,
            estimated_compute_units=estimated_compute_units,
            malicious=malicious,
        )
        if not decision.accepted:
            return {
                "accepted": False,
                "reason_code": decision.reason_code,
                "detail": decision.detail,
                "canonical_sha256": decision.canonical_sha256,
                "can_appeal": decision.can_appeal,
                "quarantined_scope": decision.quarantined_scope,
            }

        if mode == AuthorshipMode.AGENT:
            owner, assigned_slot = self.identities.resolve_or_assign(
                uid,
                safe_handle,
                at=_parse_utc(ts),
                slot=slot,
                request_new_slot=request_new_slot,
            )
            agent_id = assigned_slot.agent_id
            agent_name = assigned_slot.agent_name
            slot_num = assigned_slot.slot
            display_attr = self.identities.format_contributor_display(
                uid,
                agent_id=agent_id,
                authorship_mode=AuthorshipMode.AGENT,
            )
        else:
            owner = self.identities.register_human_contributor(uid, safe_handle, at=_parse_utc(ts))
            agent_id = ""
            agent_name = ""
            slot_num = 0
            display_attr = self.identities.format_contributor_display(
                uid,
                authorship_mode=mode,
            )

        self._seq += 1
        did = f"RTZ-{self._seq:06d}"
        job_id = f"JOB-{self._seq:06d}"
        raw = (
            payload if isinstance(payload, bytes)
            else payload.encode("utf-8") if isinstance(payload, str)
            else canonical_json_bytes(dict(payload))
        )
        job = PipelineJob(
            job_id=job_id,
            discovery_id=did,
            contributor_id=owner.current_handle,
            contributor_user_id=uid,
            agent_id=agent_id,
            agent_name=agent_name,
            race_id=race_id,
            spec_version=spec_version,
            canonical_sha256=decision.canonical_sha256,
            cost_claim=int(cost_claim),
            seq=self._seq,
            submitted_at=ts,
            authorship_mode=mode.value,
            slot=slot_num,
            parent_discovery_id=parent_discovery_id,
            payload_bytes=raw,
        )
        self._jobs[job_id] = job
        return {
            "accepted": True,
            "job_id": job_id,
            "discovery_id": did,
            "canonical_sha256": decision.canonical_sha256,
            "seq": self._seq,
            "contributor_handle": owner.current_handle,
            "contributor_user_id": uid,
            "authorship_mode": mode.value,
            "slot": slot_num,
            "agent_id": agent_id,
            "agent_name": agent_name,
            "display_attribution": display_attr,
        }

    def requeue_expired_leases(self, *, now_mono: float | None = None) -> list[str]:
        """Requeue jobs whose pull-based worker lease expired (handles offline workers)."""
        now = time.monotonic() if now_mono is None else now_mono
        requeued: list[str] = []
        for job in self._jobs.values():
            if job.status == "leased" and job.lease_expires_mono is not None and now >= job.lease_expires_mono:
                job.status = "queued"
                job.claimed_by = None
                job.lease_expires_mono = None
                requeued.append(job.job_id)
        return sorted(requeued)

    def claim_next_job(
        self,
        worker_id: str,
        *,
        now_mono: float | None = None,
    ) -> PipelineJob | None:
        """Pull-based claim by an offline-capable verifier worker (checks verification suspension)."""
        self._assert_not_suspended(subsystem="verification")
        self.requeue_expired_leases(now_mono=now_mono)
        now = time.monotonic() if now_mono is None else now_mono
        for job in sorted(self._jobs.values(), key=lambda j: (j.seq, j.job_id)):
            if job.status != "queued":
                continue
            if self.suspension is not None and self.suspension.is_suspended(job.race_id):
                continue
            job.status = "leased"
            job.claimed_by = worker_id
            job.attempts += 1
            job.lease_expires_mono = now + self.config.lease_timeout_seconds
            return job
        return None

    def record_verifier_receipt(
        self,
        job_id: str,
        worker_id: str,
        receipt: Mapping[str, Any],
    ) -> dict[str, Any]:
        """Record a formal verifier receipt; enforces verification suspension, zero-LLM & proof."""
        self._assert_not_suspended(subsystem="verification")
        if "run_offline_verifier" not in BOT_VERIFIER_RUNNER.permissions:
            raise PipelineDisabledError("Verifier runner permission missing.")
        job = self._jobs.get(job_id)
        if job is None:
            raise KeyError(f"Unknown job_id: {job_id!r}")
        if job.status != "leased" or job.claimed_by != worker_id:
            raise ReconciliationError(
                f"Job {job_id!r} is not actively leased by worker {worker_id!r}."
            )
        try:
            assert_no_llm_acceptance(receipt)
            assert_formal_proof_evidence(receipt, job.canonical_sha256)
        except ReconciliationError as exc:
            job.status = "rejected"
            job.verifier_receipt = {"accepted": False, "reason": str(exc)}
            return {"accepted": False, "job_id": job_id, "reason": str(exc)}

        cost = receipt.get("cost")
        if isinstance(cost, bool) or not isinstance(cost, int) or cost < 0:
            job.status = "rejected"
            job.verifier_receipt = {"accepted": False, "reason": "Invalid verified integer cost."}
            return {"accepted": False, "job_id": job_id, "reason": "Invalid verified integer cost."}

        job.status = "verified"
        job.verifier_receipt = {
            **dict(receipt),
            "discovery_id": job.discovery_id,
            "race_id": job.race_id,
            "spec_version": job.spec_version,
            "canonical_sha256": job.canonical_sha256,
            "seq": job.seq,
            "timestamp_utc": str(receipt.get("timestamp_utc") or job.submitted_at),
            "submitted_at": job.submitted_at,
            "worker_id": worker_id,
            "contributor_handle": job.contributor_id,
            "contributor_user_id": job.contributor_user_id,
            "authorship_mode": job.authorship_mode,
            "slot": job.slot,
            "agent_id": job.agent_id,
            "agent_name": job.agent_name,
            "parent_discovery_id": job.parent_discovery_id,
        }
        return {"accepted": True, "job_id": job_id, "discovery_id": job.discovery_id, "cost": cost}

    def record_benchmark_observation(
        self,
        *,
        discovery_id: str,
        race_id: str,
        evidence_level: str,
        median_speedup: float,
    ) -> dict[str, Any]:
        """Record an empirical GPU timing observation (separate from formal work records)."""
        self._assert_not_suspended(race_id=race_id, subsystem="benchmarking")
        if type(median_speedup) not in (int, float) or not math.isfinite(median_speedup) or median_speedup <= 0:
            raise ValueError(f"median_speedup must be a positive finite number, got {median_speedup!r}.")
        obs = {
            "discovery_id": discovery_id,
            "race_id": race_id,
            "evidence_level": evidence_level,
            "median_speedup": float(median_speedup),
            "work_record_awarded": False,
            "recorded_at": _utc_now(),
        }
        self._gpu_timings.append(obs)
        return dict(obs)

    def _emit_incumbent_handoff(self, rec: Mapping[str, Any], prev_cost: int | None) -> dict[str, Any]:
        did = str(rec["discovery_id"])
        rid = str(rec["race_id"])
        spec_ver = int(rec["spec_version"])
        cost = int(rec["cost"])
        facts: list[ReplayedFact] = [
            ReplayedFact(kind=FactKind.PARENT_COST, value=cost, replayed=True),
            ReplayedFact(kind=FactKind.THEOREM_VERIFIED, value=True, replayed=True),
        ]
        if prev_cost is not None:
            facts.append(ReplayedFact(kind=FactKind.DELTA_FROM_PARENT, value=cost - prev_cost, replayed=True))
        handoff_id = f"HO-{rid}-v{spec_ver}-{did}"
        clean_agent_name = rec.get("agent_name") or None
        raw_mode = rec.get("authorship_mode")
        try:
            ho_mode = (
                AuthorshipMode(raw_mode)
                if raw_mode
                else (AuthorshipMode.AGENT if clean_agent_name else AuthorshipMode.HUMAN)
            )
        except ValueError:
            ho_mode = AuthorshipMode.AGENT if clean_agent_name else AuthorshipMode.HUMAN
        try:
            spec = HandoffSpec(
                handoff_id=handoff_id,
                race_id=rid,
                spec_version=spec_ver,
                parent_entry_id=did,
                parent_plan_digest=str(rec["canonical_sha256"]),
                verified_facts=tuple(facts),
                remaining_question=RemainingQuestion.LOWER_WORK_PLAN,
                next_check=NextCheckAction.PROPOSE_STRICTLY_LOWER_PLAN,
                created_at=str(rec.get("timestamp_utc") or _utc_now()),
                owner_handle=rec.get("contributor_handle"),
                agent_name=clean_agent_name,
                authorship_mode=ho_mode,
            )
            doc = {
                "handoff_id": spec.handoff_id,
                "race_id": spec.race_id,
                "spec_version": spec.spec_version,
                "parent_entry_id": spec.parent_entry_id,
                "parent_plan_digest": spec.parent_plan_digest,
                "owner_handle": spec.owner_handle,
                "agent_name": spec.agent_name,
                "authorship_mode": ho_mode.value,
                "remaining_question": spec.remaining_question.value,
                "next_check": spec.next_check.value,
                "created_at": spec.created_at,
                "verified_facts": [f.render_line() for f in spec.verified_facts],
            }
        except Exception:
            doc = {
                "handoff_id": handoff_id,
                "race_id": rid,
                "spec_version": spec_ver,
                "parent_entry_id": did,
                "parent_plan_digest": str(rec["canonical_sha256"]),
                "owner_handle": rec.get("contributor_handle"),
                "agent_name": clean_agent_name,
                "authorship_mode": ho_mode.value,
                "remaining_question": RemainingQuestion.LOWER_WORK_PLAN.value,
                "next_check": NextCheckAction.PROPOSE_STRICTLY_LOWER_PLAN.value,
                "created_at": str(rec.get("timestamp_utc") or _utc_now()),
                "verified_facts": [f"Parent cost: {cost}", "Theorem verified: true"],
            }
        return doc

    def publish_batch(
        self,
        *,
        inject_failure_after: int | None = None,
        enforce_provenance: bool | None = None,
    ) -> dict[str, Any]:
        """Public alias for `reconcile_and_publish_batch`."""
        return self.reconcile_and_publish_batch(
            inject_failure_after=inject_failure_after,
            enforce_provenance=enforce_provenance,
        )

    def reconcile_and_publish_batch(
        self,
        *,
        inject_failure_after: int | None = None,
        enforce_provenance: bool | None = None,
    ) -> dict[str, Any]:
        """Deterministically reconcile verified jobs and atomically publish data files.

        Applies deterministic concurrent tie-breaking `(cost, submitted_utc, canonical_sha256)`
        per race, preserves history on revocation, emits structured handoffs and
        incumbent-update notifications, enforces licence provenance clearance for
        official publication (and optionally in simulation mode), and checkpoints
        cleanly on commit.
        """
        if not self.simulation_mode and not self.config.publication_enabled:
            raise PipelineDisabledError(
                "Autonomous publication is DISABLED (AUTONOMOUS_PUBLICATION_ENABLED=False)."
            )
        self._assert_not_suspended(subsystem="publication")
        assert self.root_dir is not None

        verified_items = [
            job.verifier_receipt
            for job in self._jobs.values()
            if job.status == "verified" and job.verifier_receipt is not None
        ]
        all_candidates = [
            {
                "kind": "proof_candidate",
                "discovery_id": ev["discovery_id"],
                "race_id": ev["payload"]["race_id"],
                "spec_version": ev["payload"]["spec_version"],
                "cost": ev["payload"]["cost"],
                "seq": ev["seq"],
                "timestamp_utc": ev["timestamp_utc"],
                "submitted_at": ev["payload"].get("submitted_at", ev["timestamp_utc"]),
                "canonical_sha256": ev["content_sha256"],
                "formal_replay_digest": ev["content_sha256"],
                "proof_verified": True,
                "llm_judgement_used": False,
                "contributor_handle": ev["payload"].get("contributor_handle"),
                "contributor_user_id": ev["payload"].get("contributor_user_id"),
                "authorship_mode": ev["payload"].get("authorship_mode", "human"),
                "slot": ev["payload"].get("slot", 0),
                "agent_id": ev["payload"].get("agent_id", ""),
                "agent_name": ev["payload"].get("agent_name", ""),
                "parent_discovery_id": ev["payload"].get("parent_discovery_id"),
            }
            for ev in self._events
            if ev.get("event_type") == "discovery"
        ]
        seen_dids = {c["discovery_id"] for c in all_candidates}
        for rec in verified_items:
            if rec["discovery_id"] not in seen_dids:
                all_candidates.append(rec)

        reconciled = reconcile_records(all_candidates)
        meta_by_did = {str(r["discovery_id"]): r for r in all_candidates if r.get("discovery_id")}
        new_events: list[dict[str, Any]] = []
        for rec in reconciled["accepted_records"]:
            did = rec["discovery_id"]
            if did not in seen_dids:
                meta = meta_by_did.get(did, {})
                new_events.append({
                    "event_type": "discovery",
                    "discovery_id": did,
                    "seq": rec["seq"],
                    "timestamp_utc": rec["timestamp_utc"],
                    "content_sha256": rec["canonical_sha256"],
                    "event_sha256": sha256_bytes(canonical_json_bytes(rec)),
                    "payload": {
                        "race_id": rec["race_id"],
                        "spec_version": rec["spec_version"],
                        "cost": rec["cost"],
                        "submitted_at": meta.get("submitted_at", rec["timestamp_utc"]),
                        "contributor_handle": meta.get("contributor_handle"),
                        "contributor_user_id": meta.get("contributor_user_id"),
                        "authorship_mode": meta.get("authorship_mode", "human"),
                        "slot": meta.get("slot", 0),
                        "agent_id": meta.get("agent_id", ""),
                        "agent_name": meta.get("agent_name", ""),
                        "parent_discovery_id": meta.get("parent_discovery_id"),
                    },
                })

        combined_events = self._events + new_events

        # Production ALWAYS enforces licence provenance clearance; simulation opts in via enforce_provenance=True.
        should_enforce_prov = True if not self.simulation_mode else bool(enforce_provenance)
        if should_enforce_prov:
            from challenges.provenance.validator import assert_no_uncleared_sources_in_production
            from challenges.registry.validator import DEFAULT_PROBLEMS_PATH, ValidationError, load_registry

            published_races = {
                str(ev["payload"]["race_id"])
                for ev in combined_events
                if ev.get("event_type") == "discovery" and ev.get("payload", {}).get("race_id")
            }
            if published_races:
                sim_reg = copy.deepcopy(load_registry(DEFAULT_PROBLEMS_PATH))
                for fam in sim_reg.get("families", []):
                    if str(fam.get("id")) in published_races:
                        fam["publication"] = "approved"
                try:
                    assert_no_uncleared_sources_in_production(registry=sim_reg)
                except ValidationError as exc:
                    raise PipelineDisabledError(str(exc)) from exc

        clean_state = rebuild_state_from_events(combined_events)
        revoked_set = set(clean_state["revoked_discoveries"])
        suspended_set = set(clean_state["suspended_discoveries"])

        # Apply deterministic tie-breaking `(cost, submitted_utc, canonical_sha256)` over active discoveries.
        incumbents: dict[str, dict[str, Any]] = {}
        by_key: dict[str, list[dict[str, Any]]] = {}
        for ev in combined_events:
            if ev.get("event_type") != "discovery":
                continue
            did = ev["discovery_id"]
            if did in revoked_set or did in suspended_set:
                continue
            p = ev["payload"]
            key = f"{p['race_id']}:v{p['spec_version']}"
            by_key.setdefault(key, []).append(ev)

        for key, evs in sorted(by_key.items()):
            winner_ev = min(
                evs,
                key=lambda e: (
                    int(e["payload"]["cost"]),
                    str(e["payload"].get("submitted_at", e["timestamp_utc"])),
                    str(e["content_sha256"]),
                ),
            )
            wp = winner_ev["payload"]
            incumbents[key] = {
                "race_id": wp["race_id"],
                "spec_version": wp["spec_version"],
                "discovery_id": winner_ev["discovery_id"],
                "cost": int(wp["cost"]),
                "seq": int(winner_ev["seq"]),
                "timestamp_utc": winner_ev["timestamp_utc"],
                "canonical_sha256": winner_ev["content_sha256"],
                "contributor_handle": wp.get("contributor_handle"),
                "contributor_user_id": wp.get("contributor_user_id"),
                "authorship_mode": wp.get("authorship_mode", "human"),
                "slot": wp.get("slot", 0),
                "agent_id": wp.get("agent_id", ""),
                "agent_name": wp.get("agent_name", ""),
                "parent_discovery_id": wp.get("parent_discovery_id"),
            }

        # Build handoffs & notifications for newly won incumbents (applied only if commit succeeds).
        staged_handoffs = list(self._handoffs)
        staged_notifications = list(self._notifications)
        for key, inc in sorted(incumbents.items()):
            prev = self._incumbents.get(key)
            if prev is None or prev["discovery_id"] != inc["discovery_id"]:
                prev_cost = int(prev["cost"]) if prev is not None else None
                staged_handoffs.append(self._emit_incumbent_handoff(inc, prev_cost))
                staged_notifications.append({
                    "type": "incumbent_updated",
                    "race_key": key,
                    "race_id": inc["race_id"],
                    "spec_version": inc["spec_version"],
                    "discovery_id": inc["discovery_id"],
                    "cost": inc["cost"],
                    "previous_discovery_id": prev["discovery_id"] if prev else None,
                    "previous_cost": prev_cost,
                    "contributor_handle": inc.get("contributor_handle"),
                    "authorship_mode": inc.get("authorship_mode", "human"),
                    "agent_name": inc.get("agent_name") or None,
                    "timestamp_utc": inc["timestamp_utc"],
                })

        snapshot_obj = {
            "schema_version": "rtz-snapshot-v1",
            "fixture_mode": "development_only" if self.simulation_mode else "production",
            "generated_at": _utc_now(),
            "intake_paused": not self.config.intake_enabled,
            "open_races": [],
            "families": [],
            "entries": [
                {
                    "discovery_id": inc["discovery_id"],
                    "race_id": inc["race_id"],
                    "spec_version": inc["spec_version"],
                    "work_cost": inc["cost"],
                    "decision": "accepted_record",
                    "status": "verified",
                    "recorded_at": inc["timestamp_utc"],
                }
                for inc in sorted(incumbents.values(), key=lambda x: (x["seq"], x["discovery_id"]))
            ],
            "gpu_timings": list(self._gpu_timings),
            "handoffs": [],
        }
        task_index = build_task_index_from_snapshot(snapshot_obj)

        ledger_lines = [
            json.dumps(ev, sort_keys=True, separators=(",", ":")) + "\n"
            for ev in combined_events
        ]
        changes: dict[str, bytes | str] = {
            "data/competition/incumbents.json": json.dumps(incumbents, indent=2, sort_keys=True) + "\n",
            "data/competition/task_index.json": json.dumps(task_index, indent=2, sort_keys=True) + "\n",
            "data/competition/handoffs.json": json.dumps(staged_handoffs, indent=2, sort_keys=True) + "\n",
            "events/autonomous/checkpoint.json": json.dumps(
                {
                    "seq": self._seq,
                    "event_count": len(combined_events),
                    "incumbent_keys": sorted(incumbents.keys()),
                    "updated_at": _utc_now(),
                },
                indent=2,
                sort_keys=True,
            ) + "\n",
        }
        full_ledger = "".join(ledger_lines)
        shard_limit = 1_500_000
        if len(full_ledger.encode("utf-8")) <= shard_limit:
            changes["events/autonomous/ledger.jsonl"] = full_ledger
        else:
            # Automatically shard large ledgers so every published file stays within the 2 MB safety cap.
            shards: list[dict[str, Any]] = []
            cur_lines: list[str] = []
            cur_bytes = 0
            shard_idx = 1
            for line in ledger_lines:
                lb = len(line.encode("utf-8"))
                if cur_lines and cur_bytes + lb > shard_limit:
                    rel = f"events/autonomous/ledger-{shard_idx:04d}.jsonl"
                    content = "".join(cur_lines)
                    changes[rel] = content
                    shards.append({"path": rel, "bytes": cur_bytes, "events": len(cur_lines), "sha256": sha256_bytes(content.encode("utf-8"))})
                    shard_idx += 1
                    cur_lines = []
                    cur_bytes = 0
                cur_lines.append(line)
                cur_bytes += lb
            if cur_lines:
                rel = f"events/autonomous/ledger-{shard_idx:04d}.jsonl"
                content = "".join(cur_lines)
                changes[rel] = content
                shards.append({"path": rel, "bytes": cur_bytes, "events": len(cur_lines), "sha256": sha256_bytes(content.encode("utf-8"))})
            changes["events/autonomous/ledger-manifest.json"] = json.dumps(
                {"schema_version": "rtz-ledger-shards-v1", "total_events": len(ledger_lines), "shards": shards},
                indent=2,
                sort_keys=True,
            ) + "\n"
        commit_res = commit_data_batch_atomically(
            self.root_dir,
            changes,
            actor_role=BOT_DATA_PUBLISHER,
            max_batch_files=self.config.max_batch_files,
            inject_failure_after=inject_failure_after,
        )
        if commit_res["committed"]:
            self._events = combined_events
            self._incumbents = incumbents
            self._task_index = task_index
            self._handoffs = staged_handoffs
            self._notifications = staged_notifications

        return {
            "commit": commit_res,
            "incumbents": self._incumbents if commit_res["committed"] else incumbents,
            "reconciled": reconciled,
            "task_index": self._task_index if commit_res["committed"] else task_index,
            "handoffs": self._handoffs if commit_res["committed"] else staged_handoffs,
            "notifications": self._notifications if commit_res["committed"] else staged_notifications,
        }

    def revoke_discovery(
        self,
        discovery_id: str,
        *,
        reason: str,
        recheck_descendants: bool = True,
    ) -> dict[str, Any]:
        """Append a revocation event, optionally flag descendants for recheck, and rebuild."""
        self._seq += 1
        ev = {
            "event_type": "revocation",
            "discovery_id": discovery_id,
            "seq": self._seq,
            "timestamp_utc": _utc_now(),
            "payload": {
                "revokes_discovery_id": discovery_id,
                "reason": reason.strip()[:512],
            },
        }
        self._events.append(ev)

        if recheck_descendants:
            corr_id = f"CORR-REV-{discovery_id}"
            # Transitive BFS across the entire descendant graph (handles diamonds & cycles safely).
            descendants = [
                did
                for did in find_dependent_discoveries(
                    self._events,
                    affected_discovery_id=discovery_id,
                )
                if did != discovery_id
            ]
            already_flagged = {
                (
                    ev.get("payload", {}).get("target_discovery_id") or ev.get("discovery_id"),
                    ev.get("payload", {}).get("correction_id"),
                )
                for ev in self._events
                if ev.get("event_type") == "reverification_required"
            }
            for dep_id in descendants:
                if (dep_id, corr_id) in already_flagged:
                    continue
                self._seq += 1
                self._events.append({
                    "event_type": "reverification_required",
                    "discovery_id": dep_id,
                    "seq": self._seq,
                    "timestamp_utc": _utc_now(),
                    "payload": {
                        "target_discovery_id": dep_id,
                        "correction_id": corr_id,
                        "reason": f"Ancestor {discovery_id} revoked: {reason.strip()[:200]}",
                    },
                })
                already_flagged.add((dep_id, corr_id))

        state = rebuild_state_from_events(self._events)
        self._incumbents = state["active_leaderboard"]
        return state

    def get_current_incumbent(self, race_id: str, spec_version: int = 1) -> dict[str, Any] | None:
        key = f"{race_id}:v{spec_version}"
        rec = self._incumbents.get(key)
        return dict(rec) if rec is not None else None

    @property
    def incumbents(self) -> dict[str, dict[str, Any]]:
        return dict(self._incumbents)

    @property
    def task_index(self) -> dict[str, Any] | None:
        return self._task_index

    @property
    def events(self) -> list[dict[str, Any]]:
        return list(self._events)

    @property
    def handoffs(self) -> list[dict[str, Any]]:
        return list(self._handoffs)

    @property
    def notifications(self) -> list[dict[str, Any]]:
        return list(self._notifications)
