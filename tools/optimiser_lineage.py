# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Non-monetary optimizer lineage, attribution, and anti-gaming ledger.

Design rules:
- Optimizer `parent_id` links are immutable once registered.
- Strict anti-gaming checks reject circular lineage (cycles), self-attribution
  loops, self-reproductions, duplicate credits, and unbounded recursive fan-out.
- Credit is strictly flat, capped, and non-monetary:
    - Direct downstream discovery assist: `POINTS_ASSIST` (25) to the directly
      used optimizer's owner ONLY (zero recursive ancestor propagation).
    - Independent reproduction: `POINTS_REPRODUCTION` (10) per distinct
      non-author reproducer per optimizer.
    - Zero points for submission volume, timing, or spend.
- Revoked optimizers retain immutable history (`revoked=True`) while suspending
  unconfirmed downstream credit flags for audit.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from datetime import datetime, timezone
import re
from typing import Any

from tools.scoring import (
    POINTS_ASSIST,
    POINTS_REPRODUCTION,
    UNPAID_FULL_NOTICE,
)

LINEAGE_GRAPH_SCHEMA_VERSION = "rtz-optimiser-lineage-graph-v1"
MAX_DIRECT_ASSISTS_PER_DISCOVERY = 1

_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._:-]{0,127}$")
_SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
_LOGIN_RE = re.compile(r"^[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})$")


class OptimiserLineageError(ValueError):
    """Raised on invalid lineage records, cycles, immutability, or self-credit violations."""


def _utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _require_id(value: str, name: str) -> str:
    if not isinstance(value, str) or not _ID_RE.match(value):
        raise OptimiserLineageError(f"Invalid {name}: {value!r}.")
    return value


def _require_sha256(value: str | None, name: str, *, allow_none: bool = False) -> str | None:
    if value is None:
        if allow_none:
            return None
        raise OptimiserLineageError(f"{name} is required and must be 64-hex lowercase SHA-256.")
    if not isinstance(value, str) or not _SHA256_RE.match(value):
        raise OptimiserLineageError(f"Invalid {name} SHA-256 digest: {value!r}.")
    return value


def _require_user_id(value: int, name: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int) or value <= 0:
        raise OptimiserLineageError(f"{name} must be a positive integer GitHub user ID, got {value!r}.")
    return value


def _require_login(value: str, name: str) -> str:
    if not isinstance(value, str) or not _LOGIN_RE.match(value):
        raise OptimiserLineageError(f"Invalid {name}: {value!r}.")
    return value


@dataclass
class OptimiserRecord:
    """Immutable-parent lineage record for one registered optimizer version."""

    optimiser_id: str
    version: str
    parent_id: str | None
    contributor_login: str
    contributor_user_id: int
    search_method: str
    sha256: str
    benchmark_evidence_sha256: str | None = None
    downstream_discoveries: list[dict[str, Any]] = field(default_factory=list)
    successor_optimisers: list[str] = field(default_factory=list)
    independent_reproductions: list[dict[str, Any]] = field(default_factory=list)
    revoked: bool = False
    revocations: list[dict[str, Any]] = field(default_factory=list)
    corrections: list[dict[str, Any]] = field(default_factory=list)
    registered_at: str = field(default_factory=_utc_now)

    def to_dict(self) -> dict[str, Any]:
        return {
            "optimiser_id": self.optimiser_id,
            "version": self.version,
            "parent_id": self.parent_id,
            "contributor_login": self.contributor_login,
            "contributor_user_id": self.contributor_user_id,
            "search_method": self.search_method,
            "sha256": self.sha256,
            "benchmark_evidence_sha256": self.benchmark_evidence_sha256,
            "downstream_discoveries": [dict(d) for d in self.downstream_discoveries],
            "successor_optimisers": list(self.successor_optimisers),
            "independent_reproductions": [dict(r) for r in self.independent_reproductions],
            "revoked": self.revoked,
            "revocations": [dict(r) for r in self.revocations],
            "corrections": [dict(c) for c in self.corrections],
            "registered_at": self.registered_at,
        }


class OptimiserLineageLedger:
    """Append-safe lineage ledger enforcing anti-gaming and non-monetary attribution."""

    def __init__(self) -> None:
        self._records: dict[str, OptimiserRecord] = {}
        self._discovery_credit_claims: set[str] = set()

    def get(self, optimiser_id: str) -> OptimiserRecord:
        if optimiser_id not in self._records:
            raise OptimiserLineageError(f"Unknown optimiser_id: {optimiser_id!r}.")
        return self._records[optimiser_id]

    @property
    def records(self) -> dict[str, OptimiserRecord]:
        return dict(self._records)

    def _has_ancestor(self, node_id: str, target_id: str) -> bool:
        """Walk parent links from `node_id` to detect whether `target_id` is an ancestor."""
        seen: set[str] = set()
        cur: str | None = node_id
        while cur is not None:
            if cur == target_id:
                return True
            if cur in seen:
                return True
            seen.add(cur)
            rec = self._records.get(cur)
            cur = rec.parent_id if rec is not None else None
        return False

    def _would_create_successor_cycle(self, parent_id: str, child_id: str) -> bool:
        if parent_id == child_id:
            return True
        # Reaching parent_id by walking successors from child_id indicates a cycle.
        stack = [child_id]
        visited: set[str] = set()
        while stack:
            cur = stack.pop()
            if cur == parent_id:
                return True
            if cur in visited:
                continue
            visited.add(cur)
            rec = self._records.get(cur)
            if rec is not None:
                stack.extend(rec.successor_optimisers)
        return self._has_ancestor(parent_id, child_id)

    def register_optimiser(
        self,
        *,
        optimiser_id: str,
        version: str,
        parent_id: str | None,
        contributor_login: str,
        contributor_user_id: int,
        search_method: str,
        sha256: str,
        benchmark_evidence_sha256: str | None = None,
        registered_at: str | None = None,
    ) -> OptimiserRecord:
        oid = _require_id(optimiser_id, "optimiser_id")
        if oid in self._records:
            raise OptimiserLineageError(f"Duplicate optimiser_id rejected: {oid!r}.")
        if not isinstance(version, str) or not version.strip() or len(version) > 64:
            raise OptimiserLineageError(f"Invalid version: {version!r}.")
        if not isinstance(search_method, str) or not search_method.strip() or len(search_method) > 128:
            raise OptimiserLineageError(f"Invalid search_method: {search_method!r}.")

        login = _require_login(contributor_login, "contributor_login")
        uid = _require_user_id(contributor_user_id, "contributor_user_id")
        digest = _require_sha256(sha256, "sha256")
        assert digest is not None
        bench_sha = _require_sha256(
            benchmark_evidence_sha256, "benchmark_evidence_sha256", allow_none=True
        )

        pid: str | None = None
        if parent_id is not None:
            pid = _require_id(parent_id, "parent_id")
            if pid == oid:
                raise OptimiserLineageError(f"Circular credit rejected: {oid!r} cannot be its own parent.")
            if pid not in self._records:
                raise OptimiserLineageError(f"Parent optimizer not registered: {pid!r}.")
            if self._would_create_successor_cycle(pid, oid):
                raise OptimiserLineageError(f"Circular lineage rejected between {pid!r} and {oid!r}.")

        rec = OptimiserRecord(
            optimiser_id=oid,
            version=version.strip(),
            parent_id=pid,
            contributor_login=login,
            contributor_user_id=uid,
            search_method=search_method.strip(),
            sha256=digest,
            benchmark_evidence_sha256=bench_sha,
            registered_at=registered_at or _utc_now(),
        )
        self._records[oid] = rec
        if pid is not None:
            parent_rec = self._records[pid]
            if oid not in parent_rec.successor_optimisers:
                parent_rec.successor_optimisers.append(oid)
        return rec

    def add_successor_link(self, parent_id: str, child_id: str) -> None:
        """Link an existing child to `parent_id` only if immutable and cycle-free."""
        parent = self.get(parent_id)
        child = self.get(child_id)
        if child.parent_id is not None and child.parent_id != parent.optimiser_id:
            raise OptimiserLineageError(
                f"parent_id for {child_id!r} is immutable ({child.parent_id!r} != {parent_id!r})."
            )
        if self._would_create_successor_cycle(parent_id, child_id):
            raise OptimiserLineageError(
                f"Circular lineage rejected: linking {parent_id!r} -> {child_id!r} creates a cycle."
            )
        child.parent_id = parent_id
        if child_id not in parent.successor_optimisers:
            parent.successor_optimisers.append(child_id)

    def record_downstream_discovery(
        self,
        optimiser_id: str,
        *,
        discovery_id: str,
        race_id: str,
        contributor_user_id: int,
        evidence_sha256: str,
        confirmed: bool = True,
        allow_self_attribution: bool = False,
    ) -> dict[str, Any]:
        """Record a downstream discovery that used `optimiser_id`.

        Rejects self-attribution loops by default (`contributor_user_id ==
        optimizer.contributor_user_id`). Even if an entry is recorded with
        `allow_self_attribution=True`, `compute_non_monetary_credit` NEVER
        awards assist points for self-use.
        """
        rec = self.get(optimiser_id)
        did = _require_id(discovery_id, "discovery_id")
        rid = _require_id(race_id, "race_id")
        uid = _require_user_id(contributor_user_id, "contributor_user_id")
        ev_sha = _require_sha256(evidence_sha256, "evidence_sha256")

        if uid == rec.contributor_user_id and not allow_self_attribution:
            raise OptimiserLineageError(
                f"Self-attribution loop rejected: owner user_id={uid} cannot claim "
                f"downstream assist credit on their own optimizer {optimiser_id!r}."
            )

        for existing in rec.downstream_discoveries:
            if existing["discovery_id"] == did:
                raise OptimiserLineageError(
                    f"Duplicate downstream discovery {did!r} already recorded for {optimiser_id!r}."
                )

        if did in self._discovery_credit_claims:
            raise OptimiserLineageError(
                f"Discovery {did!r} already attributes a direct optimizer (flat cap={MAX_DIRECT_ASSISTS_PER_DISCOVERY})."
            )

        entry = {
            "discovery_id": did,
            "race_id": rid,
            "contributor_user_id": uid,
            "evidence_sha256": ev_sha,
            "confirmed": bool(confirmed),
        }
        rec.downstream_discoveries.append(entry)
        self._discovery_credit_claims.add(did)
        return dict(entry)

    def record_reproduction(
        self,
        optimiser_id: str,
        *,
        reproducer_user_id: int,
        reproducer_login: str,
        evidence_sha256: str,
        recorded_at: str | None = None,
    ) -> dict[str, Any]:
        """Record an independent reproduction by a non-author GitHub account."""
        rec = self.get(optimiser_id)
        uid = _require_user_id(reproducer_user_id, "reproducer_user_id")
        login = _require_login(reproducer_login, "reproducer_login")
        ev_sha = _require_sha256(evidence_sha256, "evidence_sha256")
        if uid == rec.contributor_user_id:
            raise OptimiserLineageError(
                f"Self-reproduction rejected: owner user_id={uid} cannot independently reproduce {optimiser_id!r}."
            )
        for existing in rec.independent_reproductions:
            if existing["reproducer_user_id"] == uid:
                raise OptimiserLineageError(
                    f"Duplicate reproduction by user_id={uid} on {optimiser_id!r} rejected."
                )
        item = {
            "reproducer_user_id": uid,
            "reproducer_login": login,
            "evidence_sha256": ev_sha,
            "recorded_at": recorded_at or _utc_now(),
        }
        rec.independent_reproductions.append(item)
        return dict(item)

    def revoke_optimiser(
        self,
        optimiser_id: str,
        *,
        reason: str,
        revoked_by: str | None = None,
        recorded_at: str | None = None,
    ) -> dict[str, Any]:
        """Mark an optimizer revoked while preserving its full immutable history."""
        rec = self.get(optimiser_id)
        if not isinstance(reason, str) or not reason.strip():
            raise OptimiserLineageError("Revocation reason must be a non-empty string.")
        rev = {
            "optimiser_id": optimiser_id,
            "reason": reason.strip()[:512],
            "revoked_by": revoked_by,
            "recorded_at": recorded_at or _utc_now(),
        }
        rec.revoked = True
        rec.revocations.append(rev)
        return dict(rev)

    def record_correction(
        self,
        optimiser_id: str,
        *,
        summary: str,
        evidence_sha256: str | None = None,
        recorded_at: str | None = None,
    ) -> dict[str, Any]:
        """Append an immutable correction record without deleting prior history."""
        rec = self.get(optimiser_id)
        if not isinstance(summary, str) or not summary.strip():
            raise OptimiserLineageError("Correction summary must be a non-empty string.")
        ev_sha = _require_sha256(evidence_sha256, "evidence_sha256", allow_none=True)
        corr = {
            "optimiser_id": optimiser_id,
            "summary": summary.strip()[:512],
            "evidence_sha256": ev_sha,
            "recorded_at": recorded_at or _utc_now(),
        }
        rec.corrections.append(corr)
        return dict(corr)

    def to_dict(self) -> dict[str, Any]:
        return {
            "optimisers": [
                self._records[oid].to_dict() for oid in sorted(self._records.keys())
            ],
            "unpaid_notice": UNPAID_FULL_NOTICE,
        }


def compute_non_monetary_credit(ledger: OptimiserLineageLedger) -> dict[str, Any]:
    """Compute strictly flat, capped, non-monetary recognition credit from lineage.

    Rules enforced:
    - Direct optimizer used by a downstream discovery earns flat `POINTS_ASSIST`
      (25) ONLY for that optimizer's owner — zero recursive ancestor fan-out!
    - Self-attribution (`disc.contributor_user_id == optimizer.contributor_user_id`)
      always earns 0 points (defense-in-depth).
    - Revoked optimizers suspend unconfirmed downstream assist credit for audit
      while keeping history visible.
    - Independent non-author reproductions earn flat `POINTS_REPRODUCTION` (10)
      once per reproducer per optimizer.
    - Monetary value is strictly 0.
    """
    awards: list[dict[str, Any]] = []
    suspended_credits: list[dict[str, Any]] = []
    excluded_self_attributions: list[dict[str, Any]] = []
    totals_by_user: dict[int, dict[str, Any]] = {}
    credited_discoveries: set[str] = set()

    def _bucket(uid: int, login: str | None = None) -> dict[str, Any]:
        if uid not in totals_by_user:
            totals_by_user[uid] = {
                "contributor_user_id": uid,
                "contributor_login": login,
                "direct_assists": 0,
                "reproductions": 0,
                "points": 0,
            }
        elif login and not totals_by_user[uid]["contributor_login"]:
            totals_by_user[uid]["contributor_login"] = login
        return totals_by_user[uid]

    for oid in sorted(ledger.records.keys()):
        rec = ledger.records[oid]
        # Ensure author appears in audit summary even if credit is suspended/zero.
        _bucket(rec.contributor_user_id, rec.contributor_login)

        for disc in rec.downstream_discoveries:
            did = disc["discovery_id"]
            if disc["contributor_user_id"] == rec.contributor_user_id:
                excluded_self_attributions.append({
                    "optimiser_id": oid,
                    "discovery_id": did,
                    "contributor_user_id": rec.contributor_user_id,
                    "reason": "self_attribution_blocked",
                })
                continue
            if did in credited_discoveries:
                continue
            credited_discoveries.add(did)

            if rec.revoked and not disc.get("confirmed_after_revocation", False):
                suspended_credits.append({
                    "kind": "direct_downstream_assist",
                    "optimiser_id": oid,
                    "discovery_id": did,
                    "contributor_user_id": rec.contributor_user_id,
                    "contributor_login": rec.contributor_login,
                    "points_suspended": POINTS_ASSIST,
                    "status": "suspended_revoked_optimiser",
                    "reason": "Optimizer is revoked; downstream credit suspended for audit.",
                })
                continue

            if not disc.get("confirmed", True):
                suspended_credits.append({
                    "kind": "direct_downstream_assist",
                    "optimiser_id": oid,
                    "discovery_id": did,
                    "contributor_user_id": rec.contributor_user_id,
                    "contributor_login": rec.contributor_login,
                    "points_suspended": POINTS_ASSIST,
                    "status": "pending_confirmation",
                    "reason": "Downstream discovery is not yet confirmed.",
                })
                continue

            award = {
                "kind": "direct_downstream_assist",
                "optimiser_id": oid,
                "discovery_id": did,
                "race_id": disc["race_id"],
                "recipient_user_id": rec.contributor_user_id,
                "recipient_login": rec.contributor_login,
                "points": POINTS_ASSIST,
                "recursive_ancestor_bonus": 0,
            }
            awards.append(award)
            b = _bucket(rec.contributor_user_id, rec.contributor_login)
            b["direct_assists"] += 1
            b["points"] += POINTS_ASSIST

        for repro in rec.independent_reproductions:
            ruid = repro["reproducer_user_id"]
            if ruid == rec.contributor_user_id:
                excluded_self_attributions.append({
                    "optimiser_id": oid,
                    "reproducer_user_id": ruid,
                    "reason": "self_reproduction_blocked",
                })
                continue
            if rec.revoked:
                suspended_credits.append({
                    "kind": "independent_reproduction",
                    "optimiser_id": oid,
                    "recipient_user_id": ruid,
                    "recipient_login": repro["reproducer_login"],
                    "points_suspended": POINTS_REPRODUCTION,
                    "status": "suspended_revoked_optimiser",
                    "reason": "Optimizer is revoked; reproduction credit held for audit.",
                })
                continue
            award = {
                "kind": "independent_reproduction",
                "optimiser_id": oid,
                "recipient_user_id": ruid,
                "recipient_login": repro["reproducer_login"],
                "points": POINTS_REPRODUCTION,
            }
            awards.append(award)
            b = _bucket(ruid, repro["reproducer_login"])
            b["reproductions"] += 1
            b["points"] += POINTS_REPRODUCTION

    return {
        "policy": "flat_direct_only_non_recursive",
        "max_direct_assists_per_discovery": MAX_DIRECT_ASSISTS_PER_DISCOVERY,
        "points_per_direct_assist": POINTS_ASSIST,
        "points_per_reproduction": POINTS_REPRODUCTION,
        "monetary_value": 0,
        "volume_timing_spend_points": 0,
        "unpaid_notice": UNPAID_FULL_NOTICE,
        "totals_by_user": [totals_by_user[k] for k in sorted(totals_by_user.keys())],
        "awards": awards,
        "suspended_credits": suspended_credits,
        "excluded_self_attributions": excluded_self_attributions,
    }


def build_lineage_graph(ledger: OptimiserLineageLedger) -> dict[str, Any]:
    """Export JSON-serializable nodes and edges for `/optimisers/` visualization."""
    nodes: list[dict[str, Any]] = []
    edges: list[dict[str, Any]] = []
    seen_discoveries: set[str] = set()

    revoked_count = 0
    total_downstream = 0

    for oid in sorted(ledger.records.keys()):
        rec = ledger.records[oid]
        if rec.revoked:
            revoked_count += 1
        nodes.append({
            "id": f"opt:{oid}",
            "kind": "optimiser",
            "optimiser_id": oid,
            "version": rec.version,
            "parent_id": rec.parent_id,
            "contributor_login": rec.contributor_login,
            "contributor_user_id": rec.contributor_user_id,
            "search_method": rec.search_method,
            "sha256": rec.sha256,
            "benchmark_evidence_sha256": rec.benchmark_evidence_sha256,
            "revoked": rec.revoked,
            "successor_count": len(rec.successor_optimisers),
            "downstream_discovery_count": len(rec.downstream_discoveries),
            "independent_reproduction_count": len(rec.independent_reproductions),
        })
        if rec.parent_id is not None:
            edges.append({
                "source": f"opt:{rec.parent_id}",
                "target": f"opt:{oid}",
                "kind": "optimiser_parent",
                "immutable": True,
                "credit_propagated": False,
            })
        for disc in rec.downstream_discoveries:
            total_downstream += 1
            did = disc["discovery_id"]
            if did not in seen_discoveries:
                seen_discoveries.add(did)
                nodes.append({
                    "id": f"disc:{did}",
                    "kind": "discovery",
                    "discovery_id": did,
                    "race_id": disc["race_id"],
                    "contributor_user_id": disc["contributor_user_id"],
                    "evidence_sha256": disc["evidence_sha256"],
                })
            if disc["contributor_user_id"] == rec.contributor_user_id:
                c_status = "self_excluded"
            elif rec.revoked:
                c_status = "suspended_revoked_optimiser"
            elif not disc.get("confirmed", True):
                c_status = "pending_confirmation"
            else:
                c_status = "active"
            edges.append({
                "source": f"opt:{oid}",
                "target": f"disc:{did}",
                "kind": "used_by_discovery",
                "credit_status": c_status,
                "points_awarded": POINTS_ASSIST if c_status == "active" else 0,
            })

    return {
        "schema_version": LINEAGE_GRAPH_SCHEMA_VERSION,
        "nodes": nodes,
        "edges": edges,
        "summary": {
            "optimiser_count": len(ledger.records),
            "discovery_count": len(seen_discoveries),
            "downstream_links": total_downstream,
            "revoked_count": revoked_count,
            "monetary_value": 0,
        },
        "unpaid_notice": UNPAID_FULL_NOTICE,
    }
