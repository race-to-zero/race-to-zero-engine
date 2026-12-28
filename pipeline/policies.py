# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Machine-readable per-race acceptance policies derived from repo data.

Generated dynamically from `challenges/contracts/races.json` and
`challenges/coverage/matrix.json` — zero hardcoded duplicate race lists.
"""

from __future__ import annotations

from dataclasses import dataclass
import json
from pathlib import Path
from typing import Any

ACCEPTANCE_POLICY_SCHEMA_VERSION = "rtz-acceptance-policy-v1"
REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_CONTRACTS_PATH = REPO_ROOT / "challenges" / "contracts" / "races.json"
DEFAULT_MATRIX_PATH = REPO_ROOT / "challenges" / "coverage" / "matrix.json"


@dataclass(frozen=True)
class AcceptancePolicy:
    """Immutable acceptance policy for one race derived from contracts + coverage matrix."""

    schema_version: str
    race_id: str
    spec_version: int
    title: str
    domain: str
    family: str
    activation_status: str
    acceptance_track: str  # formal_proof_record | tile_plan_only | timing_only_empirical | draft_unspecified
    formal_record_eligible: bool
    tile_plan_only: bool
    timing_only: bool
    requires_backward: bool
    backward_supported: bool
    cost_unit: str | None
    cost_independently_verifiable: bool
    maturity_level: int
    missing_primitives: tuple[str, ...]
    llm_judgement_allowed: bool = False
    empirical_gpu_separate: bool = True
    work_record_from_gpu_timing: bool = False

    def __post_init__(self) -> None:
        if self.llm_judgement_allowed is not False:
            raise ValueError("llm_judgement_allowed must always be False.")
        if self.empirical_gpu_separate is not True:
            raise ValueError("empirical_gpu_separate must always be True.")
        if self.work_record_from_gpu_timing is not False:
            raise ValueError("work_record_from_gpu_timing must always be False.")

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "race_id": self.race_id,
            "spec_version": self.spec_version,
            "title": self.title,
            "domain": self.domain,
            "family": self.family,
            "activation_status": self.activation_status,
            "acceptance_track": self.acceptance_track,
            "formal_record_eligible": self.formal_record_eligible,
            "tile_plan_only": self.tile_plan_only,
            "timing_only": self.timing_only,
            "requires_backward": self.requires_backward,
            "backward_supported": self.backward_supported,
            "cost_unit": self.cost_unit,
            "cost_independently_verifiable": self.cost_independently_verifiable,
            "maturity_level": self.maturity_level,
            "missing_primitives": list(self.missing_primitives),
            "llm_judgement_allowed": False,
            "empirical_gpu_separate": True,
            "work_record_from_gpu_timing": False,
        }


def _classify_track(
    *,
    timing_only: bool,
    requires_backward: bool,
    backward_supported: bool,
    cost_independently_verifiable: bool,
    contract_formalisable: bool,
) -> tuple[str, bool, bool]:
    if timing_only:
        return "timing_only_empirical", False, False
    if requires_backward and not backward_supported and contract_formalisable and cost_independently_verifiable:
        return "tile_plan_only", False, True
    if contract_formalisable and cost_independently_verifiable and (not requires_backward or backward_supported):
        return "formal_proof_record", True, False
    return "draft_unspecified", False, False


def load_acceptance_policies(
    *,
    contracts_path: str | Path | None = None,
    matrix_path: str | Path | None = None,
) -> dict[str, AcceptancePolicy]:
    """Load per-race acceptance policies dynamically from contracts & coverage matrix."""
    c_path = Path(contracts_path) if contracts_path is not None else DEFAULT_CONTRACTS_PATH
    m_path = Path(matrix_path) if matrix_path is not None else DEFAULT_MATRIX_PATH

    contracts_doc = json.loads(c_path.read_text(encoding="utf-8"))
    matrix_doc = json.loads(m_path.read_text(encoding="utf-8"))

    raw_contracts = contracts_doc.get("races", [])
    contract_by_id = {
        str(r["race_id"]): r
        for r in (raw_contracts if isinstance(raw_contracts, list) else raw_contracts.values())
        if isinstance(r, dict) and r.get("race_id")
    }

    raw_matrix = matrix_doc.get("families", [])
    matrix_by_id = {
        str(r.get("race_id") or r.get("id")): r
        for r in (raw_matrix if isinstance(raw_matrix, list) else raw_matrix.values())
        if isinstance(r, dict) and (r.get("race_id") or r.get("id"))
    }

    policies: dict[str, AcceptancePolicy] = {}
    for race_id in sorted(contract_by_id.keys()):
        contract = contract_by_id[race_id]
        mat = matrix_by_id.get(race_id, {})
        cost_meta = contract.get("cost_metric") or {}

        timing_only = bool(cost_meta.get("timing_only", False))
        requires_bwd = bool(contract.get("requires_backward", mat.get("requires_backward", False)))
        bwd_supported = bool(mat.get("backward_supported", not requires_bwd))
        cost_verifiable = bool(mat.get("cost_independently_verifiable", False))
        formalisable = bool(mat.get("contract_formalisable", False))

        track, formal_eligible, tile_only = _classify_track(
            timing_only=timing_only,
            requires_backward=requires_bwd,
            backward_supported=bwd_supported,
            cost_independently_verifiable=cost_verifiable,
            contract_formalisable=formalisable,
        )

        policies[race_id] = AcceptancePolicy(
            schema_version=ACCEPTANCE_POLICY_SCHEMA_VERSION,
            race_id=race_id,
            spec_version=int(contract.get("spec_version") or 1),
            title=str(contract.get("title") or race_id),
            domain=str(contract.get("domain") or mat.get("domain") or "unknown"),
            family=str(contract.get("family") or mat.get("family") or "unknown"),
            activation_status=str(contract.get("activation_status") or "draft"),
            acceptance_track=track,
            formal_record_eligible=formal_eligible,
            tile_plan_only=tile_only,
            timing_only=timing_only,
            requires_backward=requires_bwd,
            backward_supported=bwd_supported,
            cost_unit=cost_meta.get("unit"),
            cost_independently_verifiable=cost_verifiable,
            maturity_level=int(mat.get("maturity_level") or 0),
            missing_primitives=tuple(str(x) for x in mat.get("missing_primitives", [])),
            llm_judgement_allowed=False,
            empirical_gpu_separate=True,
            work_record_from_gpu_timing=False,
        )

    return policies


def get_acceptance_policy(
    race_id: str,
    *,
    contracts_path: str | Path | None = None,
    matrix_path: str | Path | None = None,
) -> AcceptancePolicy:
    """Return the machine-readable acceptance policy for one race ID."""
    policies = load_acceptance_policies(contracts_path=contracts_path, matrix_path=matrix_path)
    if race_id not in policies:
        raise KeyError(f"Unknown race_id {race_id!r} in acceptance policies.")
    return policies[race_id]
