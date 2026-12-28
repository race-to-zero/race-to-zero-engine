# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Reusable Checker Family 4: Graph & DP Certificates (`GraphDPChecker`).

Covers `G01`–`G08`, `CL01` (shortest path / A*), `CL19` (edit distance),
`L01`–`L04`, `S01`–`S06`.
Matches `RaceToZero.Families.GraphDP` (`checkShortestPathCert_sound`,
`checkEditScript_sound`) with exact primal-dual optimality verification and
cache/relaxation block-read accounting.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from .base import CheckerResult, CheckerValidationError, require_strict_int


@dataclass(frozen=True)
class ShortestPathCase:
    race_id: str
    case_id: str
    num_vertices: int
    source: int
    edges: tuple[tuple[int, int, int], ...]  # (src, dst, nonnegative_weight)
    cache_capacity: int = 8
    block_size: int = 4
    cost_unit: str = "Index and value block reads under a fixed cache and preprocessing budget"
    lean_module: str = "RaceToZero.Families.GraphDP"
    lean_theorem: str = "RaceToZero.Families.GraphDP.checkShortestPathCert_sound"


@dataclass(frozen=True)
class EditDistanceCase:
    race_id: str
    case_id: str
    src: tuple[int, ...]
    tgt: tuple[int, ...]
    optimal_distance: int
    cost_unit: str = "Edit operations / DP cell evaluations"
    lean_module: str = "RaceToZero.Families.GraphDP"
    lean_theorem: str = "RaceToZero.Families.GraphDP.checkEditScript_sound"


class GraphDPChecker:
    """Reusable primal-dual graph shortest-path & edit-distance certificate checker."""

    FAMILY_NAME = "GraphDPChecker"
    SUPPORTED_RACES: frozenset[str] = frozenset(
        {"G01", "G02", "G03", "G04", "G05", "G06", "G07", "G08", "CL01", "CL19",
         "L01", "L02", "L03", "L04", "S01", "S02", "S03", "S04", "S05", "S06"}
    )

    def verify_shortest_path_schedule(
        self,
        case: ShortestPathCase,
        plan: Any,
        *,
        claimed_cost: int | None = None,
    ) -> CheckerResult:
        """Verify an edge-relaxation schedule (`edge_order`) producing exact
        single-source shortest-path distances with primal-dual optimality check
        (`dist[v] <= dist[u] + w` for all edges AND tight parent witnesses for all
        reachable vertices), charging modelled LRU block reads of vertex blocks!
        """
        try:
            if not isinstance(plan, dict):
                raise CheckerValidationError("Shortest-path plan must be a JSON object.")
            raw_relax = plan.get("relaxations")
            if not isinstance(raw_relax, list) or not raw_relax:
                raise CheckerValidationError("Plan must provide a non-empty 'relaxations' list of edge indices.")
            if len(raw_relax) > len(case.edges) * case.num_vertices:
                raise CheckerValidationError("Relaxation trace exceeds bounded length.")
            if claimed_cost is not None:
                require_strict_int(claimed_cost, "claimed_cost", min_value=0)

            inf = 10**18
            dist = [inf] * case.num_vertices
            parent: list[int | None] = [None] * case.num_vertices
            dist[case.source] = 0

            cache: list[int] = []
            block_reads = 0

            def touch_vertex(v: int) -> None:
                nonlocal block_reads
                blk = v // case.block_size
                if blk in cache:
                    cache.remove(blk)
                    cache.insert(0, blk)
                else:
                    block_reads += 1
                    cache.insert(0, blk)
                    if len(cache) > case.cache_capacity:
                        cache.pop()

            for step, raw_eidx in enumerate(raw_relax):
                eidx = require_strict_int(raw_eidx, f"relaxations[{step}]", min_value=0, max_value=len(case.edges) - 1)
                u, v, w = case.edges[eidx]
                touch_vertex(u)
                touch_vertex(v)
                if dist[u] < inf and dist[u] + w < dist[v]:
                    dist[v] = dist[u] + w
                    parent[v] = u

            # Dual feasibility check: every edge (u, v, w) must satisfy dist[v] <= dist[u] + w!
            for u, v, w in case.edges:
                if dist[u] < inf and dist[v] > dist[u] + w:
                    raise CheckerValidationError(
                        f"Shortest-path optimality violated on edge ({u}->{v}, w={w}): "
                        f"dist[{v}]={dist[v]} > dist[{u}]+{w}={dist[u]+w}."
                    )

            # Primal witness check: every reachable non-source vertex has a tight predecessor
            for v in range(case.num_vertices):
                if v == case.source or dist[v] == inf:
                    continue
                if parent[v] is None:
                    raise CheckerValidationError(f"Reachable vertex {v} missing parent witness.")
        except CheckerValidationError as exc:
            return CheckerResult(
                family=self.FAMILY_NAME,
                race_id=case.race_id,
                case_id=case.case_id,
                valid=False,
                cost=None,
                cost_unit=case.cost_unit,
                lean_module=case.lean_module,
                lean_theorem=case.lean_theorem,
                error=str(exc),
            )

        if claimed_cost is not None and claimed_cost != block_reads:
            return CheckerResult(
                family=self.FAMILY_NAME,
                race_id=case.race_id,
                case_id=case.case_id,
                valid=False,
                cost=block_reads,
                cost_unit=case.cost_unit,
                lean_module=case.lean_module,
                lean_theorem=case.lean_theorem,
                error=f"Claimed block reads {claimed_cost} != exact {block_reads}.",
            )

        return CheckerResult(
            family=self.FAMILY_NAME,
            race_id=case.race_id,
            case_id=case.case_id,
            valid=True,
            cost=block_reads,
            cost_unit=case.cost_unit,
            lean_module=case.lean_module,
            lean_theorem=case.lean_theorem,
            details={
                "block_reads": block_reads,
                "relaxation_steps": len(raw_relax),
                "reachable_vertices": sum(1 for d in dist if d < 10**18),
            },
        )

    def verify_edit_script(
        self,
        case: EditDistanceCase,
        plan: Any,
        *,
        claimed_cost: int | None = None,
    ) -> CheckerResult:
        try:
            if not isinstance(plan, dict) or not isinstance(plan.get("ops"), list):
                raise CheckerValidationError("Edit-script plan must provide an 'ops' list.")
            ops = plan["ops"]
            if claimed_cost is not None:
                require_strict_int(claimed_cost, "claimed_cost", min_value=0)

            pos = 0
            out: list[int] = []
            cost = 0
            for idx, op in enumerate(ops):
                if not isinstance(op, dict) or "op" not in op:
                    raise CheckerValidationError(f"ops[{idx}] must be an object with 'op'.")
                kind = op["op"]
                if kind == "match":
                    if pos >= len(case.src):
                        raise CheckerValidationError(f"ops[{idx}] match past end of src.")
                    out.append(case.src[pos])
                    pos += 1
                elif kind == "sub":
                    if pos >= len(case.src):
                        raise CheckerValidationError(f"ops[{idx}] sub past end of src.")
                    ch = require_strict_int(op.get("char"), f"ops[{idx}].char", min_value=0, max_value=1_000_000)
                    out.append(ch)
                    pos += 1
                    cost += 1
                elif kind == "ins":
                    ch = require_strict_int(op.get("char"), f"ops[{idx}].char", min_value=0, max_value=1_000_000)
                    out.append(ch)
                    cost += 1
                elif kind == "del":
                    if pos >= len(case.src):
                        raise CheckerValidationError(f"ops[{idx}] del past end of src.")
                    pos += 1
                    cost += 1
                else:
                    raise CheckerValidationError(f"Unknown edit op {kind!r}.")

            if pos != len(case.src) or tuple(out) != case.tgt:
                raise CheckerValidationError("Edit script does not transform src into exact tgt.")
            if cost < case.optimal_distance:
                raise CheckerValidationError("Impossible cost below frozen optimal distance.")
        except CheckerValidationError as exc:
            return CheckerResult(
                family=self.FAMILY_NAME,
                race_id=case.race_id,
                case_id=case.case_id,
                valid=False,
                cost=None,
                cost_unit=case.cost_unit,
                lean_module=case.lean_module,
                lean_theorem=case.lean_theorem,
                error=str(exc),
            )

        if claimed_cost is not None and claimed_cost != cost:
            return CheckerResult(
                family=self.FAMILY_NAME,
                race_id=case.race_id,
                case_id=case.case_id,
                valid=False,
                cost=cost,
                cost_unit=case.cost_unit,
                lean_module=case.lean_module,
                lean_theorem=case.lean_theorem,
                error=f"Claimed edit cost {claimed_cost} != exact {cost}.",
            )

        return CheckerResult(
            family=self.FAMILY_NAME,
            race_id=case.race_id,
            case_id=case.case_id,
            valid=True,
            cost=cost,
            cost_unit=case.cost_unit,
            lean_module=case.lean_module,
            lean_theorem=case.lean_theorem,
            details={"edit_cost": cost, "script_len": len(ops)},
        )
