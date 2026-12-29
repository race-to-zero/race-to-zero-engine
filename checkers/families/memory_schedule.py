# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Reusable Checker Family 9: Fast-Memory & Rematerialization Schedules (`MemoryScheduleChecker`).

Exact DAG memory-hierarchy / pebbling / checkpointing schedule checker matching
`RaceToZero.Families.MemorySchedule.checkMemSchedule_sound`.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from .base import CheckerResult, CheckerValidationError, require_strict_int

ALLOWED_MEM_INSTRS: frozenset[str] = frozenset({"load", "compute", "store", "evict"})


@dataclass(frozen=True)
class MemNodeSpec:
    id: int
    deps: tuple[int, ...]
    is_input: bool
    is_output: bool


@dataclass(frozen=True)
class MemoryScheduleCase:
    race_id: str
    case_id: str
    num_nodes: int
    capacity: int
    allow_recompute: bool
    max_instrs: int
    load_cost: int
    store_cost: int
    recompute_cost: int
    nodes: tuple[MemNodeSpec, ...]
    cost_unit: str = "Fast-memory transfer and recomputation cost"
    lean_module: str = "RaceToZero.Families.MemorySchedule"
    lean_theorem: str = "RaceToZero.Families.MemorySchedule.checkMemSchedule_sound"


def _normalize_instr(instr: Any, idx: int) -> tuple[str, int]:
    if isinstance(instr, (list, tuple)):
        if len(instr) != 2:
            raise CheckerValidationError(f"instrs[{idx}] must be [op, node_id].")
        kind = instr[0]
        if type(kind) is not str or kind not in ALLOWED_MEM_INSTRS:
            raise CheckerValidationError(f"instrs[{idx}][0] invalid instruction {kind!r}.")
        return kind, require_strict_int(instr[1], f"instrs[{idx}][1]", min_value=0, max_value=255)
    if isinstance(instr, dict):
        kind = instr.get("op")
        if type(kind) is not str or kind not in ALLOWED_MEM_INSTRS:
            raise CheckerValidationError(f"instrs[{idx}].op invalid instruction {kind!r}.")
        return kind, require_strict_int(instr.get("id"), f"instrs[{idx}].id", min_value=0, max_value=255)
    raise CheckerValidationError(f"instrs[{idx}] must be a list or object.")


def simulate_mem_schedule(
    case: MemoryScheduleCase,
    instrs: list[tuple[str, int]],
) -> tuple[bool, int | None, str | None, dict[str, Any]]:
    """Simulate a memory schedule enforcing capacity, dependency residency, and recompute rules."""
    if not (1 <= case.capacity <= 64):
        raise CheckerValidationError(f"capacity {case.capacity} out of bounds [1, 64].")
    if len(case.nodes) != case.num_nodes:
        raise CheckerValidationError("nodes length does not match num_nodes.")
    for i, node in enumerate(case.nodes):
        if node.id != i:
            raise CheckerValidationError(f"nodes[{i}].id ({node.id}) != {i}.")
        if any(d < 0 or d >= i for d in node.deps):
            raise CheckerValidationError(f"nodes[{i}].deps must reference strictly earlier nodes < {i}.")

    if not (1 <= len(instrs) <= case.max_instrs):
        raise CheckerValidationError(
            f"Instruction count {len(instrs)} out of bounds [1, {case.max_instrs}]."
        )

    resident: set[int] = set()
    in_slow_mem: set[int] = {n.id for n in case.nodes if n.is_input}
    computed: set[int] = set()
    stored_outputs: set[int] = set()
    loads = 0
    stores = 0
    extra_computes = 0
    peak_resident = 0

    for step, (kind, nid) in enumerate(instrs):
        if nid < 0 or nid >= case.num_nodes:
            return False, None, f"step {step} ({kind}): node id {nid} out of range 0..{case.num_nodes-1}.", {}
        node = case.nodes[nid]

        if kind == "load":
            if nid not in in_slow_mem:
                return False, None, f"step {step}: load({nid}) not present in slow memory.", {}
            if nid in resident:
                return False, None, f"step {step}: load({nid}) already resident in fast memory.", {}
            if len(resident) + 1 > case.capacity:
                return False, None, f"step {step}: load({nid}) exceeds fast-memory capacity {case.capacity}.", {}
            resident.add(nid)
            loads += 1
        elif kind == "compute":
            if node.is_input:
                return False, None, f"step {step}: compute({nid}) forbidden on raw input node.", {}
            if nid in resident:
                return False, None, f"step {step}: compute({nid}) already resident in fast memory.", {}
            if len(resident) + 1 > case.capacity:
                return False, None, f"step {step}: compute({nid}) exceeds fast-memory capacity {case.capacity}.", {}
            missing_deps = [d for d in node.deps if d not in resident]
            if missing_deps:
                return False, None, f"step {step}: compute({nid}) missing resident deps {missing_deps}.", {}
            if nid in computed:
                if not case.allow_recompute:
                    return False, None, f"step {step}: compute({nid}) duplicate compute disallowed (allow_recompute=false).", {}
                extra_computes += 1
            else:
                computed.add(nid)
            resident.add(nid)
        elif kind == "store":
            if nid not in resident:
                return False, None, f"step {step}: store({nid}) node not resident in fast memory.", {}
            in_slow_mem.add(nid)
            stored_outputs.add(nid)
            stores += 1
        elif kind == "evict":
            if nid not in resident:
                return False, None, f"step {step}: evict({nid}) node not resident in fast memory.", {}
            resident.remove(nid)

        if len(resident) > peak_resident:
            peak_resident = len(resident)

    missing_outputs = [n.id for n in case.nodes if n.is_output and n.id not in stored_outputs]
    total_cost = (
        case.load_cost * loads
        + case.store_cost * stores
        + case.recompute_cost * extra_computes
    )
    details = {
        "loads": loads,
        "stores": stores,
        "extra_computes": extra_computes,
        "peak_resident": peak_resident,
        "num_instrs": len(instrs),
    }
    if missing_outputs:
        return False, total_cost, f"Required output nodes not stored: {missing_outputs}.", details
    return True, total_cost, None, details


class MemoryScheduleChecker:
    """DAG fast-memory schedule checker matching Lean `checkMemSchedule_sound`."""

    FAMILY_NAME = "MemoryScheduleChecker"
    SUPPORTED_RACES: frozenset[str] = frozenset()

    def verify_case(
        self,
        case: MemoryScheduleCase,
        plan: Any,
        *,
        claimed_cost: int | None = None,
    ) -> CheckerResult:
        try:
            if not isinstance(plan, dict):
                raise CheckerValidationError("MemorySchedule plan must be a dict.")
            raw_instrs = plan.get("instrs")
            if not isinstance(raw_instrs, list):
                raise CheckerValidationError("MemorySchedule plan requires list field 'instrs'.")
            if claimed_cost is not None:
                require_strict_int(claimed_cost, "claimed_cost", min_value=0)
            if "capacity" in plan:
                cap = require_strict_int(plan["capacity"], "plan.capacity", min_value=1, max_value=64)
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
            ok, cost, err, details = simulate_mem_schedule(case, instrs)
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
            if claimed_cost is not None and claimed_cost != cost:
                return CheckerResult(
                    family=self.FAMILY_NAME,
                    race_id=case.race_id,
                    case_id=case.case_id,
                    valid=False,
                    cost=cost,
                    cost_unit=case.cost_unit,
                    error=f"Claimed cost {claimed_cost} != exact derived cost {cost}.",
                    details={**details, "claimed_cost": claimed_cost, "derived_cost": cost},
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
