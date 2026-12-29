# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Reusable Checker Family 15: Heterogeneous Tensor Fusion & Rematerialization DAGs.

Matches `RaceToZero.Families.FusionRematDAG.checkFusionRematDAG_sound`.
Models byte/tile-weighted SRAM capacity, per-node rematerialization costs, and
byte-weighted HBM load/store traffic.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from .base import CheckerResult, CheckerValidationError, require_strict_int

ALLOWED_FUSION_INSTRS: frozenset[str] = frozenset({"load", "compute", "store", "evict"})


@dataclass(frozen=True)
class FusionNodeSpec:
    id: int
    deps: tuple[int, ...]
    size: int
    recompute_cost: int
    is_input: bool
    is_output: bool


@dataclass(frozen=True)
class FusionRematDAGCase:
    race_id: str
    case_id: str
    num_nodes: int
    capacity: int
    allow_recompute: bool
    max_instrs: int
    load_unit_cost: int
    store_unit_cost: int
    nodes: tuple[FusionNodeSpec, ...]
    cost_unit: str = "Weighted HBM IO + rematerialization cost"
    lean_module: str = "RaceToZero.Families.FusionRematDAG"
    lean_theorem: str = "RaceToZero.Families.FusionRematDAG.checkFusionRematDAG_sound"


def _normalize_instr(instr: Any, idx: int) -> tuple[str, int]:
    if isinstance(instr, (list, tuple)):
        if len(instr) != 2:
            raise CheckerValidationError(f"instrs[{idx}] must be [op, node_id].")
        kind = instr[0]
        if type(kind) is not str or kind not in ALLOWED_FUSION_INSTRS:
            raise CheckerValidationError(f"instrs[{idx}][0] invalid instruction {kind!r}.")
        return kind, require_strict_int(instr[1], f"instrs[{idx}][1]", min_value=0, max_value=255)
    if isinstance(instr, dict):
        kind = instr.get("op")
        if type(kind) is not str or kind not in ALLOWED_FUSION_INSTRS:
            raise CheckerValidationError(f"instrs[{idx}].op invalid instruction {kind!r}.")
        return kind, require_strict_int(instr.get("id"), f"instrs[{idx}].id", min_value=0, max_value=255)
    raise CheckerValidationError(f"instrs[{idx}] must be a list or object.")


def simulate_fusion_remat_dag(
    case: FusionRematDAGCase,
    instrs: list[tuple[str, int]],
) -> tuple[bool, int | None, str | None, dict[str, Any]]:
    """Simulate a weighted SRAM fusion/rematerialization schedule."""
    if not (1 <= case.capacity <= 256):
        raise CheckerValidationError(f"capacity {case.capacity} out of bounds [1, 256].")
    if len(case.nodes) != case.num_nodes:
        raise CheckerValidationError("nodes length does not match num_nodes.")
    for i, node in enumerate(case.nodes):
        if node.id != i:
            raise CheckerValidationError(f"nodes[{i}].id ({node.id}) != {i}.")
        if node.size < 1:
            raise CheckerValidationError(f"nodes[{i}].size ({node.size}) must be >= 1.")
        if node.recompute_cost < 0:
            raise CheckerValidationError(f"nodes[{i}].recompute_cost must be >= 0.")
        if any(d < 0 or d >= i for d in node.deps):
            raise CheckerValidationError(f"nodes[{i}].deps must reference strictly earlier nodes < {i}.")

    if not (1 <= len(instrs) <= case.max_instrs):
        raise CheckerValidationError(
            f"Instruction count {len(instrs)} out of bounds [1, {case.max_instrs}]."
        )

    resident: set[int] = set()
    resident_bytes = 0
    in_slow_mem: set[int] = {n.id for n in case.nodes if n.is_input}
    computed: set[int] = set()
    stored_outputs: set[int] = set()
    loaded_bytes = 0
    stored_bytes = 0
    recompute_cost_sum = 0
    peak_bytes = 0

    for step, (kind, nid) in enumerate(instrs):
        if nid < 0 or nid >= case.num_nodes:
            return False, None, f"step {step} ({kind}): node id {nid} out of range 0..{case.num_nodes - 1}.", {}
        node = case.nodes[nid]

        if kind == "load":
            if nid not in in_slow_mem:
                return False, None, f"step {step}: load({nid}) not present in slow memory.", {}
            if nid in resident:
                return False, None, f"step {step}: load({nid}) already resident in SRAM.", {}
            if resident_bytes + node.size > case.capacity:
                return (
                    False,
                    None,
                    f"step {step}: load({nid}) size={node.size} exceeds SRAM capacity {case.capacity} (used {resident_bytes}).",
                    {},
                )
            resident.add(nid)
            resident_bytes += node.size
            loaded_bytes += node.size
        elif kind == "compute":
            if node.is_input:
                return False, None, f"step {step}: compute({nid}) forbidden on raw input node.", {}
            if nid in resident:
                return False, None, f"step {step}: compute({nid}) already resident in SRAM.", {}
            if resident_bytes + node.size > case.capacity:
                return (
                    False,
                    None,
                    f"step {step}: compute({nid}) size={node.size} exceeds SRAM capacity {case.capacity} (used {resident_bytes}).",
                    {},
                )
            missing_deps = [d for d in node.deps if d not in resident]
            if missing_deps:
                return False, None, f"step {step}: compute({nid}) missing resident deps {missing_deps}.", {}
            if nid in computed:
                if not case.allow_recompute:
                    return False, None, f"step {step}: compute({nid}) duplicate compute disallowed (allow_recompute=false).", {}
                recompute_cost_sum += node.recompute_cost
            else:
                computed.add(nid)
            resident.add(nid)
            resident_bytes += node.size
        elif kind == "store":
            if nid not in resident:
                return False, None, f"step {step}: store({nid}) node not resident in SRAM.", {}
            in_slow_mem.add(nid)
            stored_outputs.add(nid)
            stored_bytes += node.size
        elif kind == "evict":
            if nid not in resident:
                return False, None, f"step {step}: evict({nid}) node not resident in SRAM.", {}
            resident.remove(nid)
            resident_bytes -= node.size

        if resident_bytes > peak_bytes:
            peak_bytes = resident_bytes

    missing_outputs = [n.id for n in case.nodes if n.is_output and n.id not in stored_outputs]
    total_cost = (
        case.load_unit_cost * loaded_bytes
        + case.store_unit_cost * stored_bytes
        + recompute_cost_sum
    )
    details = {
        "loaded_bytes": loaded_bytes,
        "stored_bytes": stored_bytes,
        "recompute_cost_sum": recompute_cost_sum,
        "peak_sram_bytes": peak_bytes,
        "num_instrs": len(instrs),
    }
    if missing_outputs:
        return False, total_cost, f"Required output nodes not stored: {missing_outputs}.", details
    return True, total_cost, None, details


class FusionRematDAGChecker:
    """Weighted SRAM fusion & rematerialization DAG checker matching Lean `checkFusionRematDAG_sound`."""

    FAMILY_NAME = "FusionRematDAGChecker"
    SUPPORTED_RACES: frozenset[str] = frozenset()

    def verify_case(
        self,
        case: FusionRematDAGCase,
        plan: Any,
        *,
        claimed_cost: int | None = None,
    ) -> CheckerResult:
        try:
            if not isinstance(plan, dict):
                raise CheckerValidationError("FusionRematDAG plan must be a dict.")
            raw_instrs = plan.get("instrs")
            if not isinstance(raw_instrs, list):
                raise CheckerValidationError("FusionRematDAG plan requires list field 'instrs'.")
            if claimed_cost is not None:
                require_strict_int(claimed_cost, "claimed_cost", min_value=0)
            if "capacity" in plan:
                cap = require_strict_int(plan["capacity"], "plan.capacity", min_value=1, max_value=256)
                if cap != case.capacity:
                    raise CheckerValidationError(
                        f"plan.capacity {cap} != case.capacity {case.capacity}."
                    )
            if "allow_recompute" in plan:
                ar = plan["allow_recompute"]
                if type(ar) is not bool or ar != case.allow_recompute:
                    raise CheckerValidationError(
                        f"plan.allow_recompute {ar!r} != case.allow_recompute {case.allow_recompute!r}."
                    )

            instrs = [_normalize_instr(x, i) for i, x in enumerate(raw_instrs)]
            ok, cost, err, details = simulate_fusion_remat_dag(case, instrs)
            if not ok:
                return CheckerResult(
                    family=self.FAMILY_NAME,
                    race_id=case.race_id,
                    case_id=case.case_id,
                    valid=False,
                    cost=cost,
                    cost_unit=case.cost_unit,
                    error=err,
                    details=details,
                    lean_module=case.lean_module,
                    lean_theorem=case.lean_theorem,
                )
            if claimed_cost is not None and cost != claimed_cost:
                return CheckerResult(
                    family=self.FAMILY_NAME,
                    race_id=case.race_id,
                    case_id=case.case_id,
                    valid=False,
                    cost=cost,
                    cost_unit=case.cost_unit,
                    error=f"Claimed cost {claimed_cost} != independently derived cost {cost}.",
                    details=details,
                    lean_module=case.lean_module,
                    lean_theorem=case.lean_theorem,
                )
            return CheckerResult(
                family=self.FAMILY_NAME,
                race_id=case.race_id,
                case_id=case.case_id,
                valid=True,
                cost=cost,
                cost_unit=case.cost_unit,
                details=details,
                lean_module=case.lean_module,
                lean_theorem=case.lean_theorem,
            )
        except CheckerValidationError as exc:
            return CheckerResult(
                family=self.FAMILY_NAME,
                race_id=case.race_id,
                case_id=case.case_id,
                valid=False,
                cost=None,
                cost_unit=case.cost_unit,
                error=str(exc),
                lean_module=case.lean_module,
                lean_theorem=case.lean_theorem,
            )
