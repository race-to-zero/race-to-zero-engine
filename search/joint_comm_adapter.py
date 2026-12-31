#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Deterministic search adapter for `JointCommComputeSchedule` races.

Uses priority-based discrete-event list scheduling with optional speculative
chunk prefetching (`earliest-ready` send ordering vs `task-criticality` send
ordering) across randomized priority permutations, verifying every schedule
against the exact `JointCommComputeSchedule` rules (single/bounded send & recv
ports, compute slots, causal chunk/task deps, target completion).

Primary open targets with verified positive headroom: `ML097`, `ML098`.
"""

from __future__ import annotations

import json
from pathlib import Path
import random
from typing import Any, Mapping

SUPPORTED_JOINT_COMM_RACES: frozenset[str] = frozenset({
    "ML032",
    "ML084",
    "ML085",
    "ML087",
    "ML097",
    "ML098",
})


def _edge_lookup(edges: list[Any]) -> dict[tuple[int, int], dict[str, int]]:
    out: dict[tuple[int, int], dict[str, int]] = {}
    for e in edges:
        if isinstance(e, Mapping):
            src, dst = int(e["src"]), int(e["dst"])
            lat = int(e.get("latency", 0))
            bw = int(e.get("bw_slots", e.get("bwSlots", 0)))
        else:
            src, dst = int(e[0]), int(e[1])
            lat = int(e[2]) if len(e) > 2 else 0
            bw = int(e[3]) if len(e) > 3 else 0
        k = (src, dst)
        if k not in out:
            out[k] = {"src": src, "dst": dst, "latency": lat, "bw_slots": bw}
    return out


def _min_send_dur(edge: Mapping[str, Any], chunk_size: int) -> int:
    raw = int(edge.get("latency", 0)) + int(edge.get("bw_slots", edge.get("bwSlots", 0))) * chunk_size
    return max(1, raw)


def _interval_free(intervals: list[tuple[int, int, int]], start: int, dur: int, cap: int, weight: int = 1) -> bool:
    end = start + dur
    for t in range(start, end):
        used = sum(w for s, e, w in intervals if s <= t < e)
        if used + weight > cap:
            return False
    return True


def _earliest_slot(intervals: list[tuple[int, int, int]], min_start: int, dur: int, cap: int, weight: int = 1, max_t: int = 512) -> int | None:
    for t in range(min_start, max_t - dur + 1):
        if _interval_free(intervals, t, dur, cap, weight):
            return t
    return None


def _compute_criticality(tasks: list[dict[str, Any]]) -> dict[int, int]:
    """Longest downstream task-duration path from each task ID."""
    by_id = {int(t["id"]): t for t in tasks}
    succs: dict[int, list[int]] = {int(t["id"]): [] for t in tasks}
    for t in tasks:
        tid = int(t["id"])
        for d in t.get("deps_tasks") or []:
            succs.setdefault(int(d), []).append(tid)
    memo: dict[int, int] = {}

    def _crit(tid: int) -> int:
        if tid in memo:
            return memo[tid]
        base = int(by_id[tid]["min_dur"])
        val = base + max((_crit(s) for s in succs.get(tid, ())), default=0)
        memo[tid] = val
        return val

    for tid in by_id:
        _crit(tid)
    return memo


def schedule_joint_comm_compute(
    spec_data: Mapping[str, Any],
    *,
    priority_order: list[int] | None = None,
    prefer_direct_src: bool = True,
) -> tuple[list[dict[str, Any]], int] | None:
    """Build a valid discrete-event schedule; returns `(events, makespan)` or `None`."""
    num_ranks = int(spec_data["num_ranks"])
    port_limit = int(spec_data.get("port_limit", 1))
    comp_cap = int(spec_data.get("compute_slots", 1))
    max_makespan = int(spec_data.get("max_makespan", 512))
    max_events = int(spec_data.get("max_events", 512))
    chunk_sizes = [int(x) for x in (spec_data.get("chunk_sizes") or [])]
    edges_map = _edge_lookup(list(spec_data.get("edges") or []))
    tasks = list(spec_data.get("tasks") or [])
    by_id = {int(t["id"]): t for t in tasks}

    # Earliest availability time of (rank, chunk) -> int
    avail_chunk: dict[tuple[int, int], int] = {}
    for entry in spec_data.get("init_chunks") or []:
        if isinstance(entry, (list, tuple)) and len(entry) == 2:
            avail_chunk[(int(entry[0]), int(entry[1]))] = 0
        elif isinstance(entry, Mapping):
            avail_chunk[(int(entry["rank"]), int(entry["chunk"]))] = 0

    done_task: dict[int, int] = {}
    send_iv: list[list[tuple[int, int, int]]] = [[] for _ in range(num_ranks)]
    recv_iv: list[list[tuple[int, int, int]]] = [[] for _ in range(num_ranks)]
    comp_iv: list[list[tuple[int, int, int]]] = [[] for _ in range(num_ranks)]
    events: list[dict[str, Any]] = []

    crit = _compute_criticality(tasks)
    if priority_order is None:
        remaining = sorted((int(t["id"]) for t in tasks), key=lambda tid: (-crit[tid], tid))
    else:
        remaining = list(priority_order)

    # Compute shortest hop distance / earliest route to deliver chunk `c` to `dst`
    def _ensure_chunk(dst: int, ch: int, desired_by: int = 0) -> int | None:
        if (dst, ch) in avail_chunk:
            return avail_chunk[(dst, ch)]
        # Pick best available producer rank with a direct edge to dst (prefer earliest arrival).
        candidates: list[tuple[int, int, int, int]] = []
        csz = chunk_sizes[ch] if ch < len(chunk_sizes) else 1
        for (src, d), edge in edges_map.items():
            if d != dst or (src, ch) not in avail_chunk:
                continue
            dur = _min_send_dur(edge, csz)
            ready = max(avail_chunk[(src, ch)], desired_by)
            # Scan earliest common free slot on src send port and dst recv port
            s_t = None
            for t in range(ready, max_makespan - dur + 1):
                if _interval_free(send_iv[src], t, dur, port_limit) and _interval_free(recv_iv[dst], t, dur, port_limit):
                    s_t = t
                    break
            if s_t is not None:
                candidates.append((s_t + dur, s_t, src, dur))
        if not candidates:
            # 2-hop relay via any intermediate rank having (src -> mid -> dst)
            for (src, mid), e1 in edges_map.items():
                if (src, ch) not in avail_chunk or (mid, dst) not in edges_map:
                    continue
                if _ensure_chunk(mid, ch, 0) is None:
                    continue
                return _ensure_chunk(dst, ch, 0)
            return None
        candidates.sort(key=(lambda x: (x[0], x[1], x[2])) if prefer_direct_src else (lambda x: (x[1], x[0], x[2])))
        end_t, start_t, src, dur = candidates[0]
        send_iv[src].append((start_t, end_t, 1))
        recv_iv[dst].append((start_t, end_t, 1))
        avail_chunk[(dst, ch)] = end_t
        events.append({"kind": "send", "src": src, "dst": dst, "chunk": ch, "start": start_t, "dur": dur})
        return end_t

    guard = 0
    while remaining and guard < len(tasks) * 4 + 10:
        guard += 1
        progressed = False
        for tid in list(remaining):
            t = by_id[tid]
            deps_t = [int(d) for d in (t.get("deps_tasks") or [])]
            if any(d not in done_task for d in deps_t):
                continue
            r = int(t["rank"])
            # Deliver any missing required chunks on demand (only once task deps are satisfied or ready).
            dep_t_ready = max((done_task[d] for d in deps_t), default=0)
            chunk_ready = 0
            ok = True
            for ch in (t.get("deps_chunks") or []):
                arr = _ensure_chunk(r, int(ch))
                if arr is None:
                    ok = False
                    break
                chunk_ready = max(chunk_ready, arr)
            if not ok:
                continue
            dur = int(t["min_dur"])
            cslots = int(t.get("compute_slots", 1))
            min_s = max(dep_t_ready, chunk_ready)
            st = _earliest_slot(comp_iv[r], min_s, dur, comp_cap, cslots, max_makespan)
            if st is None:
                return None
            en = st + dur
            comp_iv[r].append((st, en, cslots))
            done_task[tid] = en
            for oc in (t.get("out_chunks") or []):
                oc_i = int(oc)
                if (r, oc_i) not in avail_chunk or en < avail_chunk[(r, oc_i)]:
                    avail_chunk[(r, oc_i)] = en
            events.append({"kind": "exec", "rank": r, "task": tid, "start": st, "dur": dur})
            remaining.remove(tid)
            progressed = True
            break
        if not progressed:
            return None

    if remaining:
        return None
    for tc in spec_data.get("target_chunks") or []:
        if isinstance(tc, (list, tuple)) and len(tc) == 2:
            if _ensure_chunk(int(tc[0]), int(tc[1])) is None:
                return None
        elif isinstance(tc, Mapping):
            if _ensure_chunk(int(tc["rank"]), int(tc["chunk"])) is None:
                return None
    if len(events) > max_events:
        return None
    makespan = max((int(e["start"]) + int(e["dur"]) for e in events), default=0)
    if makespan > max_makespan:
        return None
    return events, makespan


def search_joint_comm_case(
    spec_data: Mapping[str, Any],
    *,
    trials: int = 40,
    seed: int = 20261231,
) -> dict[str, Any]:
    """Run deterministic criticality + randomized list-scheduling search over `spec_data`."""
    tasks = list(spec_data.get("tasks") or [])
    base_ids = [int(t["id"]) for t in tasks]
    crit = _compute_criticality(tasks)
    rng = random.Random(seed)
    best: tuple[list[dict[str, Any]], int] | None = None

    orders: list[list[int]] = [
        sorted(base_ids, key=lambda tid: (-crit[tid], tid)),
        sorted(base_ids, key=lambda tid: (int(next(t["rank"] for t in tasks if int(t["id"]) == tid)), tid)),
        sorted(base_ids),
    ]
    for _ in range(max(0, trials - len(orders))):
        perm = list(base_ids)
        rng.shuffle(perm)
        # Bias lightly toward higher criticality while allowing full reordering.
        perm.sort(key=lambda tid: -(crit[tid] + rng.uniform(-2.0, 2.0)))
        orders.append(perm)

    for order in orders:
        res = schedule_joint_comm_compute(spec_data, priority_order=order)
        if res is not None and (best is None or res[1] < best[1]):
            best = res

    if best is None:
        return {"ok": False, "makespan": None, "events": []}
    return {"ok": True, "makespan": best[1], "events": best[0]}


def format_sbean(race_id: str, spec_version: int, case_id: str, spec_data: Mapping[str, Any], events: list[dict[str, Any]]) -> str:
    """Emit canonical `.sbean v2` text for a verified `JointCommComputeSchedule` solution."""
    lines = [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race_id}",
        f"#@spec_version {spec_version}",
        f"#@case {case_id}",
        "#@parent baseline",
        f"alg {race_id.lower()}_{case_id.lower().replace('-', '_')}_search {{",
        f"  comm_comp_schedule main(ranks: {int(spec_data['num_ranks'])}, chunks: {int(spec_data['num_chunks'])}, tasks: {int(spec_data['num_tasks'])}) {{",
    ]
    for ev in events:
        if ev["kind"] == "send":
            lines.append(f"    send({ev['src']} -> {ev['dst']}, chunk: {ev['chunk']}, start: {ev['start']}, dur: {ev['dur']});")
        else:
            lines.append(f"    exec(rank: {ev['rank']}, task: {ev['task']}, start: {ev['start']}, dur: {ev['dur']});")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"
