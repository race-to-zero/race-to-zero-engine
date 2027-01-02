#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""FusionRematDAG: Exact Capacity-Cut Lower-Bound Prover & Stronger Schedule Search.

Implements:
1. Exact `FusionRematDAG` simulator matching `RaceToZero.Families.FusionRematDAG`.
2. Exact Capacity-Cut & Multi-Cut Certificate Synthesizer for:
   - `FusionRematLowerBound.checkMandatoryIOCert`
   - `FusionRematLowerBound.checkFusionCapacitySpillCert`
   - `FusionRematLowerBound.checkFusionMultiCutCert`
   using exact 0/1 knapsack excess-eviction DP + branch-and-bound max-weight
   pairwise-disjoint cut packing.
3. Stronger Fusion/Remat Schedule Search combining:
   - Dominance-pruned Best-First / Beam A* search over canonicalized SRAM states
     with an admissible mandatory-IO lower bound, and
   - Iterated Local Search (ILS) / Large Neighborhood Search (LNS) over
     topological compute orders, exact 0/1-knapsack eviction subsets, and
     per-node spill-vs-rematerialization policies.
4. Live Lean 4.14.0 verification of every certified lower bound and every
   strictly improved schedule.
"""

from __future__ import annotations

import argparse
from collections import deque
import heapq
import json
import math
import pathlib
import random
import re
import shutil
import subprocess
import time
from typing import Any

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "checkers" / "lean"


# ---------------------------------------------------------------------------
# Spec Loading & Exact Simulator
# ---------------------------------------------------------------------------


def load_live_incumbents() -> dict[str, int]:
    """Read exact live competition incumbents from origin/competition-data snapshot."""
    try:
        proc = subprocess.run(
            ["git", "show", "origin/competition-data:snapshots/public/snapshot.json"],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            timeout=15,
            check=False,
        )
        if proc.returncode == 0 and proc.stdout.strip():
            snap = json.loads(proc.stdout)
            out: dict[str, int] = {}
            for t in (snap.get("task_index") or {}).get("tasks", []):
                cid = t.get("case_id")
                val = t.get("incumbent_cost")
                if cid and isinstance(val, int):
                    out[cid] = min(out[cid], val) if cid in out else val
            for e in snap.get("entries", []):
                if e.get("decision") == "accepted_record" and not e.get("withdrawn_reason"):
                    for cid, val in (e.get("case_costs") or {}).items():
                        if isinstance(val, int):
                            out[cid] = min(out[cid], val) if cid in out else val
            if out:
                return out
    except Exception:
        pass
    return {}


def load_fusion_cases() -> list[dict[str, Any]]:
    """Load all FusionRematDAG cases from challenges/open_races.json."""
    open_races = json.loads((REPO_ROOT / "challenges" / "open_races.json").read_text(encoding="utf-8"))
    live = load_live_incumbents()
    cases: list[dict[str, Any]] = []
    for r in open_races.get("races", []):
        if r.get("checker_family") != "FusionRematDAG":
            continue
        pkg = REPO_ROOT / r["package_path"]
        cdata = json.loads((pkg / "cases.json").read_text(encoding="utf-8"))
        for c in cdata.get("cases", []):
            cid = c["case_id"]
            ref_cost = c.get("reference_cost")
            inc_cost = live.get(cid, ref_cost)
            cases.append({
                "race_id": r["race_id"],
                "case_id": cid,
                "package_path": r["package_path"],
                "baseline_cost": c.get("baseline_cost"),
                "reference_cost": ref_cost,
                "live_incumbent": inc_cost,
                "spec": c["spec_data"],
            })
    return cases


_INSTR_RE = re.compile(r"\b(load|compute|store|evict)\s*\(\s*(\d+)\s*\)\s*;")


def parse_sbean_instrs(path: pathlib.Path) -> list[tuple[str, int]]:
    """Parse instructions from a FusionRematDAG .sbean file."""
    text = path.read_text(encoding="utf-8")
    return [(m.group(1), int(m.group(2))) for m in _INSTR_RE.finditer(text)]


def format_sbean(race_id: str, case_id: str, spec: dict[str, Any], instrs: list[tuple[str, int]]) -> str:
    """Format a FusionRematDAG schedule in canonical .sbean v2 syntax."""
    allow_str = "true" if spec["allow_recompute"] else "false"
    lines = [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race_id}",
        "#@spec_version 1",
        f"#@case {case_id}",
        "#@parent incumbent",
        "alg main {",
        f"  fusion_remat_dag plan(capacity: {spec['capacity']}, allow_recompute: {allow_str}) {{",
    ]
    for op, nid in instrs:
        lines.append(f"    {op}({nid});")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def verify_schedule(spec: dict[str, Any], instrs: list[tuple[str, int]]) -> tuple[bool, int | None, str]:
    """Exact Python replica of FusionRematDAG.checkFusionRematDAG."""
    num_nodes = spec["num_nodes"]
    cap = spec["capacity"]
    allow_recomp = bool(spec["allow_recompute"])
    max_instrs = spec["max_instrs"]
    load_u = spec["load_unit_cost"]
    store_u = spec["store_unit_cost"]
    nodes = spec["nodes"]

    if not (1 <= cap <= 256) or len(nodes) != num_nodes:
        return False, None, "invalid spec"
    for i, nd in enumerate(nodes):
        if nd["id"] != i or nd["size"] < 1 or any(d >= i for d in nd["deps"]):
            return False, None, f"invalid node {i}"
    if not (1 <= len(instrs) <= max_instrs):
        return False, None, f"instr count {len(instrs)} out of range 1..{max_instrs}"

    resident: set[int] = set()
    res_bytes = 0
    in_slow: set[int] = {nd["id"] for nd in nodes if nd["is_input"]}
    computed: set[int] = set()
    stored_outputs: set[int] = set()
    loaded_bytes = 0
    stored_bytes = 0
    recomp_sum = 0

    for step_idx, (op, nid) in enumerate(instrs):
        if not (0 <= nid < num_nodes):
            return False, None, f"step {step_idx}: oob id {nid}"
        nd = nodes[nid]
        sz = nd["size"]
        if op == "load":
            if nid not in in_slow or nid in resident or res_bytes + sz > cap:
                return False, None, f"step {step_idx}: invalid load({nid})"
            resident.add(nid)
            res_bytes += sz
            loaded_bytes += sz
        elif op == "compute":
            already = nid in computed
            if nd["is_input"] or nid in resident or res_bytes + sz > cap:
                return False, None, f"step {step_idx}: invalid compute({nid}) meta/cap"
            if any(d not in resident for d in nd["deps"]):
                return False, None, f"step {step_idx}: missing deps for compute({nid})"
            if already and not allow_recomp:
                return False, None, f"step {step_idx}: disallowed recompute({nid})"
            resident.add(nid)
            res_bytes += sz
            computed.add(nid)
            if already:
                recomp_sum += nd["recompute_cost"]
        elif op == "store":
            if nid not in resident:
                return False, None, f"step {step_idx}: store({nid}) not resident"
            in_slow.add(nid)
            stored_outputs.add(nid)
            stored_bytes += sz
        elif op == "evict":
            if nid not in resident:
                return False, None, f"step {step_idx}: evict({nid}) not resident"
            resident.remove(nid)
            res_bytes -= sz
        else:
            return False, None, f"step {step_idx}: unknown op {op}"

    for nd in nodes:
        if nd["is_output"] and nd["id"] not in stored_outputs:
            return False, None, f"missing output {nd['id']}"

    total_cost = load_u * loaded_bytes + store_u * stored_bytes + recomp_sum
    return True, total_cost, "ok"


# ---------------------------------------------------------------------------
# Exact Capacity-Cut & Multi-Cut Certificate Synthesizer
# ---------------------------------------------------------------------------


def evict_penalty(spec: dict[str, Any], nid: int) -> int:
    """Exact replica of FusionRematLowerBound.evictPenalty."""
    nd = spec["nodes"][nid]
    sz = nd["size"]
    if nd["is_input"]:
        return spec["load_unit_cost"] * sz
    spill_cost = (
        spec["load_unit_cost"] * sz
        if nd["is_output"]
        else (spec["load_unit_cost"] + spec["store_unit_cost"]) * sz
    )
    if spec["allow_recompute"]:
        return min(spill_cost, nd["recompute_cost"])
    return spill_cost


def knap_min_penalty(spec: dict[str, Any], excess: int, c_ids: list[int]) -> int | None:
    """Exact replica of FusionRematLowerBound.knapMinPenalty."""
    if excess <= 0:
        return 0
    dp: list[int | None] = [None] * (excess + 1)
    dp[0] = 0
    for v in c_ids:
        sz = spec["nodes"][v]["size"]
        pen = evict_penalty(spec, v)
        nxt = list(dp)
        for s in range(excess + 1):
            cur = dp[s]
            if cur is None:
                continue
            ns = min(excess, s + sz)
            cand = cur + pen
            if nxt[ns] is None or cand < nxt[ns]:
                nxt[ns] = cand
        dp = nxt
    return dp[excess]


def dedup_preserve(xs: list[int]) -> list[int]:
    seen: set[int] = set()
    out: list[int] = []
    for x in xs:
        if x not in seen:
            seen.add(x)
            out.append(x)
    return out


def compute_dag_paths(spec: dict[str, Any]) -> tuple[
    dict[int, list[int]],
    dict[int, dict[int, list[int]]],
    list[int],
    list[int],
]:
    """Compute shortest output-dependency chains and strict ancestor chains.

    Returns:
      - to_out[v]: chain [c0, ..., out] for isDepChainToOutput (empty if v is itself an output)
      - strict_path[a][b]: non-empty chain [c0, ..., b] for isStrictDepChain (all non-input)
      - req_inputs: sorted list of mandatory input IDs
      - req_outputs: sorted list of output IDs
    """
    nodes = spec["nodes"]
    n = spec["num_nodes"]

    # Reverse edges: dep -> list of non-input consumers
    children: list[list[int]] = [[] for _ in range(n)]
    for nd in nodes:
        if not nd["is_input"]:
            for d in nd["deps"]:
                children[d].append(nd["id"])

    # 1. Shortest chain to an output (isDepChainToOutput)
    to_out: dict[int, list[int]] = {}
    q: deque[int] = deque()
    for nd in nodes:
        if nd["is_output"]:
            to_out[nd["id"]] = []
            q.append(nd["id"])
    while q:
        u = q.popleft()
        nd = nodes[u]
        if nd["is_input"]:
            continue
        for d in nd["deps"]:
            if d not in to_out:
                to_out[d] = [u] + to_out[u]
                q.append(d)

    # 2. Shortest strict non-input chain a -> ... -> b (isStrictDepChain)
    strict_path: dict[int, dict[int, list[int]]] = {i: {} for i in range(n)}
    for start in range(n):
        bfs: deque[int] = deque()
        for ch in children[start]:
            if ch not in strict_path[start]:
                strict_path[start][ch] = [ch]
                bfs.append(ch)
        while bfs:
            cur = bfs.popleft()
            p_cur = strict_path[start][cur]
            for nxt in children[cur]:
                if nxt not in strict_path[start]:
                    strict_path[start][nxt] = p_cur + [nxt]
                    bfs.append(nxt)

    req_inputs = sorted(nd["id"] for nd in nodes if nd["is_input"] and nd["id"] in to_out)
    req_outputs = sorted(nd["id"] for nd in nodes if nd["is_output"])
    return to_out, strict_path, req_inputs, req_outputs


def synthesize_fusion_lower_bound(spec: dict[str, Any]) -> dict[str, Any]:
    """Synthesize the strongest verifiable FusionRematLowerBound certificate."""
    nodes = spec["nodes"]
    cap = spec["capacity"]
    to_out, strict_path, req_inputs, req_outputs = compute_dag_paths(spec)

    mand_io = (
        spec["load_unit_cost"] * sum(nodes[i]["size"] for i in req_inputs)
        + spec["store_unit_cost"] * sum(nodes[o]["size"] for o in req_outputs)
    )
    input_witnesses = [[i, to_out[i]] for i in req_inputs]

    # Collect all candidate single cuts (including smaller overflowing subsets for multi-cut packing)
    # Each entry: (gain, target, conflict_wits, bitmask)
    all_candidates: list[tuple[int, int, list[dict[str, Any]], int]] = []
    seen_sig: set[tuple[int, int]] = set()

    for nd in nodes:
        t = nd["id"]
        if nd["is_input"] or t not in to_out:
            continue
        r_set = dedup_preserve([t] + list(nd["deps"]))
        r_set_s = set(r_set)
        r_bytes = sum(nodes[x]["size"] for x in r_set)

        # Find all valid conflict witnesses for target t
        wits: list[dict[str, Any]] = []
        for v in range(t):
            if v in r_set_s:
                continue
            if t not in strict_path[v]:
                continue
            # Find a mandatory consumer u > t with v in u.deps and AncOf(t, u)
            best_u = None
            for u, t_to_u in strict_path[t].items():
                if u in to_out and not nodes[u]["is_input"] and v in nodes[u]["deps"]:
                    best_u = (u, t_to_u)
                    break
            if best_u is None:
                continue
            u, t_to_u = best_u
            wits.append({
                "id": v,
                "to_target": strict_path[v][t],
                "consumer": u,
                "target_to_consumer": t_to_u,
                "consumer_to_out": to_out[u],
            })

        if not wits:
            continue

        # Helper to record a subset of wits
        def add_subset(sub_wits: list[dict[str, Any]]) -> None:
            if not sub_wits:
                return
            c_ids = [w["id"] for w in sub_wits]
            tot_bytes = r_bytes + sum(nodes[v]["size"] for v in c_ids)
            if tot_bytes <= cap:
                return
            excess = tot_bytes - cap
            gain = knap_min_penalty(spec, excess, c_ids)
            if gain is None or gain <= 0:
                return
            mask = 0
            for v in c_ids:
                mask |= 1 << v
            sig = (t, mask)
            if sig in seen_sig:
                return
            seen_sig.add(sig)
            all_candidates.append((gain, t, sub_wits, mask))

        add_subset(wits)

        # Also add smaller overflowing subsets so disjoint multi-cut packing can avoid collisions
        k = len(wits)
        if 2 <= k <= 9:
            # Enumerate subsets of size >= 1 (up to 512 subsets)
            for m in range(1, (1 << k) - 1):
                sub = [wits[i] for i in range(k) if (m >> i) & 1]
                add_subset(sub)
        elif k > 9:
            # Sort wits by descending (evict_penalty / size) and try prefixes + single-drop subsets
            order = sorted(
                range(k),
                key=lambda idx: (
                    evict_penalty(spec, wits[idx]["id"]) / max(1, nodes[wits[idx]["id"]]["size"]),
                    nodes[wits[idx]["id"]]["size"],
                ),
                reverse=True,
            )
            cur: list[dict[str, Any]] = []
            for idx in order:
                cur.append(wits[idx])
                add_subset(list(cur))
            for drop_idx in range(k):
                add_subset([wits[i] for i in range(k) if i != drop_idx])

    # Deduplicate dominated candidates: if two candidates have identical bitmask, keep max gain
    best_by_mask: dict[int, tuple[int, int, list[dict[str, Any]], int]] = {}
    for cand in all_candidates:
        gain, t, sw, mask = cand
        prev = best_by_mask.get(mask)
        if prev is None or gain > prev[0]:
            best_by_mask[mask] = cand

    # Filter out strictly dominated masks (mask1 subset of mask2 with gain1 >= gain2)
    deduped = sorted(best_by_mask.values(), key=lambda x: (-x[0], x[3].bit_count()))
    pruned: list[tuple[int, int, list[dict[str, Any]], int]] = []
    for cand in deduped:
        g, _, _, m = cand
        dominated = False
        for pg, _, _, pm in pruned:
            if (pm & m) == pm and pg >= g:
                dominated = True
                break
        if not dominated:
            pruned.append(cand)

    # Exact branch-and-bound max-weight pairwise-disjoint cut packing
    # Keep top 80 candidates by gain/popcount efficiency + top gain for fast exact packing
    if len(pruned) > 80:
        by_gain = pruned[:45]
        by_ratio = sorted(pruned, key=lambda x: -(x[0] / max(1, x[3].bit_count())))[:45]
        seen_m: set[int] = set()
        merged: list[tuple[int, int, list[dict[str, Any]], int]] = []
        for c in by_gain + by_ratio:
            if c[3] not in seen_m:
                seen_m.add(c[3])
                merged.append(c)
        pruned = sorted(merged, key=lambda x: -x[0])

    best_extra = 0
    best_sel: list[tuple[int, int, list[dict[str, Any]], int]] = []
    suffix_max = [0] * (len(pruned) + 1)
    for i in range(len(pruned) - 1, -1, -1):
        suffix_max[i] = suffix_max[i + 1] + pruned[i][0]

    nodes_expanded = 0
    max_bnb_nodes = 150000

    def bnb(idx: int, used_mask: int, cur_gain: int, chosen: list[tuple[int, int, list[dict[str, Any]], int]]) -> None:
        nonlocal best_extra, best_sel, nodes_expanded
        nodes_expanded += 1
        if nodes_expanded > max_bnb_nodes:
            return
        if cur_gain > best_extra:
            best_extra = cur_gain
            best_sel = list(chosen)
        if idx >= len(pruned):
            return
        if cur_gain + suffix_max[idx] <= best_extra:
            return
        g, t, sw, mask = pruned[idx]
        if (used_mask & mask) == 0:
            chosen.append(pruned[idx])
            bnb(idx + 1, used_mask | mask, cur_gain + g, chosen)
            chosen.pop()
        bnb(idx + 1, used_mask, cur_gain, chosen)

    bnb(0, 0, 0, [])

    cuts_out: list[dict[str, Any]] = []
    for g, t, sw, _ in sorted(best_sel, key=lambda x: x[1]):
        cuts_out.append({
            "target": t,
            "target_to_out": to_out[t],
            "conflict_wits": sw,
            "gain": g,
        })

    method = (
        "mandatory_io"
        if not cuts_out
        else ("capacity_spill_cut" if len(cuts_out) == 1 else "multi_cut_knapsack")
    )
    return {
        "method": method,
        "mandatory_io_lb": mand_io,
        "extra_cut_lb": best_extra,
        "certified_lb": mand_io + best_extra,
        "input_witnesses": input_witnesses,
        "req_outputs": req_outputs,
        "cuts": cuts_out,
    }


# ---------------------------------------------------------------------------
# Stronger Schedule Search: Beam A* + Order-Driven Exact-Knapsack ILS/LNS
# ---------------------------------------------------------------------------


def _knapsack_evict_subset(
    candidates: list[tuple[int, int, float]],
    deficit: int,
) -> list[int] | None:
    """Exact 0/1 knapsack selecting subset of (node_id, size, weight) with sum(size) >= deficit minimizing sum(weight)."""
    if deficit <= 0:
        return []
    tot_avail = sum(sz for _, sz, _ in candidates)
    if tot_avail < deficit:
        return None
    # dp[s] = (min_weight, chosen_tuple)
    inf = 1e30
    dp_w: list[float] = [inf] * (deficit + 1)
    dp_ids: list[list[int] | None] = [None] * (deficit + 1)
    dp_w[0] = 0.0
    dp_ids[0] = []
    for nid, sz, w in candidates:
        nw = list(dp_w)
        nids = list(dp_ids)
        for s in range(deficit + 1):
            cur = dp_w[s]
            if cur >= inf:
                continue
            ns = min(deficit, s + sz)
            cand_w = cur + w
            if cand_w < nw[ns]:
                nw[ns] = cand_w
                prev = dp_ids[s]
                nids[ns] = (prev + [nid]) if prev is not None else [nid]
        dp_w = nw
        dp_ids = nids
    return dp_ids[deficit]


class FusionMaterializer:
    """Fast cost-aware schedule materializer driven by topological order & remat policy."""

    def __init__(self, spec: dict[str, Any]) -> None:
        self.spec = spec
        self.nodes = spec["nodes"]
        self.n = spec["num_nodes"]
        self.cap = spec["capacity"]
        self.allow_recomp = bool(spec["allow_recompute"])
        self.max_instrs = spec["max_instrs"]
        self.load_u = spec["load_unit_cost"]
        self.store_u = spec["store_unit_cost"]
        self.to_out, _, self.req_inputs, self.req_outputs = compute_dag_paths(spec)
        self.mandatory_set = set(self.to_out.keys())
        self.mandatory_non_inputs = sorted(
            nid for nid in self.mandatory_set if not self.nodes[nid]["is_input"]
        )
        self.consumers: list[list[int]] = [[] for _ in range(self.n)]
        for nd in self.nodes:
            if nd["id"] in self.mandatory_set and not nd["is_input"]:
                for d in nd["deps"]:
                    self.consumers[d].append(nd["id"])
        # Precompute static subtree recompute lower bound for each node
        self.static_remat_cost: list[int] = [0] * self.n
        for nd in self.nodes:
            nid = nd["id"]
            if nd["is_input"]:
                self.static_remat_cost[nid] = self.load_u * nd["size"]
            else:
                self.static_remat_cost[nid] = nd["recompute_cost"]

    def _estimate_remat_chain(
        self,
        nid: int,
        resident: set[int],
        in_slow: set[int],
        memo: dict[int, tuple[int, str]],
        visiting: set[int],
    ) -> tuple[int, str]:
        """Estimate minimum cost to bring `nid` into SRAM (`load` vs `recompute`)."""
        if nid in resident:
            return 0, "res"
        if nid in memo:
            return memo[nid]
        nd = self.nodes[nid]
        best_cost = 10**15
        best_mode = "none"
        if nid in in_slow:
            best_cost = self.load_u * nd["size"]
            best_mode = "load"
        if self.allow_recomp and not nd["is_input"] and nid not in visiting:
            # Check whether all deps fit together with nid
            req_bytes = nd["size"] + sum(self.nodes[d]["size"] for d in set(nd["deps"]))
            if req_bytes <= self.cap:
                visiting.add(nid)
                rcost = nd["recompute_cost"]
                ok = True
                seen_d: set[int] = set()
                for d in nd["deps"]:
                    if d in seen_d:
                        continue
                    seen_d.add(d)
                    c_d, m_d = self._estimate_remat_chain(d, resident, in_slow, memo, visiting)
                    if m_d == "none":
                        ok = False
                        break
                    rcost += c_d
                visiting.remove(nid)
                if ok and rcost < best_cost:
                    best_cost = rcost
                    best_mode = "recomp"
        memo[nid] = (best_cost, best_mode)
        return best_cost, best_mode

    def materialize(
        self,
        topo_order: list[int],
        prefer_remat: set[int],
        evict_bias: list[float] | None = None,
        dep_order_mode: int = 0,
    ) -> tuple[int | None, list[tuple[str, int]] | None]:
        """Execute `topo_order` with exact knapsack eviction & remat-vs-spill decisions."""
        nodes = self.nodes
        cap = self.cap
        load_u = self.load_u
        store_u = self.store_u
        allow_recomp = self.allow_recomp
        max_instrs = self.max_instrs

        pos_in_order = {nid: idx for idx, nid in enumerate(topo_order)}
        # For each node v, sorted list of positions of consumers in topo_order
        use_positions: list[list[int]] = [[] for _ in range(self.n)]
        for idx, u in enumerate(topo_order):
            for d in set(nodes[u]["deps"]):
                use_positions[d].append(idx)

        resident: set[int] = set()
        res_bytes = 0
        in_slow: set[int] = {nd["id"] for nd in nodes if nd["is_input"]}
        computed: set[int] = set()
        stored_outputs: set[int] = set()
        loaded_bytes = 0
        stored_bytes = 0
        recomp_sum = 0
        instrs: list[tuple[str, int]] = []

        def next_use_after(v: int, cur_step: int) -> int:
            for p in use_positions[v]:
                if p >= cur_step:
                    return p
            return 10**9

        def is_dead(v: int, cur_step: int) -> bool:
            if nodes[v]["is_output"] and v not in stored_outputs:
                return False
            return next_use_after(v, cur_step) == 10**9

        def do_evict(v: int) -> None:
            nonlocal res_bytes
            resident.remove(v)
            res_bytes -= nodes[v]["size"]
            instrs.append(("evict", v))

        def do_store(v: int) -> None:
            nonlocal stored_bytes
            in_slow.add(v)
            stored_outputs.add(v)
            stored_bytes += nodes[v]["size"]
            instrs.append(("store", v))

        def do_load(v: int) -> None:
            nonlocal res_bytes, loaded_bytes
            resident.add(v)
            res_bytes += nodes[v]["size"]
            loaded_bytes += nodes[v]["size"]
            instrs.append(("load", v))

        def do_compute(v: int) -> None:
            nonlocal res_bytes, recomp_sum
            already = v in computed
            resident.add(v)
            res_bytes += nodes[v]["size"]
            computed.add(v)
            if already:
                recomp_sum += nodes[v]["recompute_cost"]
            instrs.append(("compute", v))

        def evict_dead(cur_step: int, protected: set[int]) -> None:
            for v in sorted(list(resident)):
                if v not in protected and is_dead(v, cur_step):
                    do_evict(v)

        def make_room(needed: int, cur_step: int, protected: set[int]) -> bool:
            evict_dead(cur_step, protected)
            deficit = res_bytes + needed - cap
            if deficit <= 0:
                return True
            cands: list[tuple[int, int, float]] = []
            for v in sorted(resident):
                if v in protected:
                    continue
                nd = nodes[v]
                sz = nd["size"]
                nu = next_use_after(v, cur_step)
                # Compute effective eviction cost for v
                if v in in_slow:
                    eff_cost = float(load_u * sz)
                    if allow_recomp and not nd["is_input"] and v in prefer_remat:
                        eff_cost = min(eff_cost, float(nd["recompute_cost"]) + 0.1)
                elif allow_recomp and not nd["is_input"] and v in prefer_remat:
                    # Estimate recursive recompute cost if we discard without storing
                    eff_cost = float(nd["recompute_cost"])
                    for d in set(nd["deps"]):
                        if d not in resident:
                            eff_cost += float(load_u * nodes[d]["size"])
                else:
                    eff_cost = float((store_u + load_u) * sz)
                # Prefer evicting nodes used furthest in the future
                bias = evict_bias[v] if evict_bias is not None else 0.0
                weight = eff_cost * 100.0 - min(nu, 1000) * 0.05 + bias
                if weight < 0.001:
                    weight = 0.001
                cands.append((v, sz, weight))

            chosen = _knapsack_evict_subset(cands, deficit)
            if chosen is None:
                return False
            for v in chosen:
                nd = nodes[v]
                if v not in in_slow:
                    want_remat = allow_recomp and (not nd["is_input"]) and (v in prefer_remat)
                    if not want_remat:
                        do_store(v)
                do_evict(v)
            return res_bytes + needed <= cap

        def ensure_resident(v: int, cur_step: int, protected: set[int], depth: int = 0) -> bool:
            if v in resident:
                return True
            if depth > 12 or len(instrs) > max_instrs:
                return False
            nd = nodes[v]
            memo: dict[int, tuple[int, str]] = {}
            _, mode = self._estimate_remat_chain(v, resident, in_slow, memo, set())
            if mode == "none":
                return False
            if mode == "load":
                if not make_room(nd["size"], cur_step, protected):
                    return False
                do_load(v)
                return True
            # Recompute v: materialize its deps first
            deps = dedup_preserve(list(nd["deps"]))
            if dep_order_mode == 1:
                deps.sort(key=lambda d: (-nodes[d]["size"], d))
            elif dep_order_mode == 2:
                deps.sort(key=lambda d: (nodes[d]["size"], d))
            sub_prot = set(protected)
            for d in deps:
                if not ensure_resident(d, cur_step, sub_prot, depth + 1):
                    return False
                sub_prot.add(d)
            if not make_room(nd["size"], cur_step, sub_prot):
                return False
            do_compute(v)
            return True

        for step_idx, u in enumerate(topo_order):
            if u in resident and u in computed:
                if nodes[u]["is_output"] and u not in stored_outputs:
                    do_store(u)
                continue
            nd = nodes[u]
            deps = dedup_preserve(list(nd["deps"]))
            if dep_order_mode == 1:
                deps.sort(key=lambda d: (-nodes[d]["size"], d))
            elif dep_order_mode == 2:
                deps.sort(key=lambda d: (nodes[d]["size"], d))
            prot: set[int] = set()
            for d in deps:
                if not ensure_resident(d, step_idx, prot):
                    return None, None
                prot.add(d)
            if not make_room(nd["size"], step_idx, prot):
                return None, None
            do_compute(u)
            if nd["is_output"] and u not in stored_outputs:
                do_store(u)
            if len(instrs) > max_instrs:
                return None, None

        # Ensure all required outputs are stored
        for o in self.req_outputs:
            if o not in stored_outputs:
                if not ensure_resident(o, len(topo_order), set()):
                    return None, None
                do_store(o)

        if len(instrs) > max_instrs:
            return None, None
        total_cost = load_u * loaded_bytes + store_u * stored_bytes + recomp_sum
        return total_cost, instrs


def generate_initial_topo_orders(mat: FusionMaterializer, rng: random.Random) -> list[list[int]]:
    """Generate diverse high-quality initial topological orders."""
    nodes = mat.nodes
    mand_non_in = mat.mandatory_non_inputs
    mand_set = set(mand_non_in)

    # Build indegree & children restricted to mand_non_in
    deps_in: dict[int, set[int]] = {
        u: {d for d in nodes[u]["deps"] if d in mand_set} for u in mand_non_in
    }
    ch_in: dict[int, list[int]] = {u: [] for u in mand_non_in}
    for u, ds in deps_in.items():
        for d in ds:
            ch_in[d].append(u)

    # Critical path height (distance to an output)
    height: dict[int, int] = {}
    for u in reversed(mand_non_in):
        height[u] = 1 + max((height[c] for c in ch_in[u]), default=0)

    # Subtree total size (Sethi-Ullman register pressure proxy)
    sub_size: dict[int, int] = {}
    for u in mand_non_in:
        sub_size[u] = nodes[u]["size"] + sum(sub_size[d] for d in deps_in[u])

    orders: list[list[int]] = []
    # 1. Natural ID order
    orders.append(list(mand_non_in))

    # 2. Priority-queue topological sorts with various keys
    def kahn(score_fn) -> list[int]:
        indeg = {u: len(deps_in[u]) for u in mand_non_in}
        ready = [u for u in mand_non_in if indeg[u] == 0]
        res: list[int] = []
        while ready:
            ready.sort(key=score_fn)
            u = ready.pop(0)
            res.append(u)
            for c in ch_in[u]:
                indeg[c] -= 1
                if indeg[c] == 0:
                    ready.append(c)
        return res

    # Depth-first / LIFO (finishes branches before starting new ones!)
    def dfs_order(reverse_ch: bool = False) -> list[int]:
        indeg = {u: len(deps_in[u]) for u in mand_non_in}
        stack = [u for u in mand_non_in if indeg[u] == 0]
        if reverse_ch:
            stack.reverse()
        res: list[int] = []
        while stack:
            u = stack.pop()
            res.append(u)
            nxt = list(ch_in[u])
            if reverse_ch:
                nxt.reverse()
            for c in nxt:
                indeg[c] -= 1
                if indeg[c] == 0:
                    stack.append(c)
        return res

    orders.append(dfs_order(False))
    orders.append(dfs_order(True))
    orders.append(kahn(lambda u: (-height[u], u)))
    orders.append(kahn(lambda u: (height[u], u)))
    orders.append(kahn(lambda u: (-sub_size[u], u)))
    orders.append(kahn(lambda u: (nodes[u]["size"], -len(ch_in[u]), u)))
    orders.append(kahn(lambda u: (-nodes[u]["size"], u)))

    # 3. Greedy min-delta-live-bytes topological order
    def min_live_order() -> list[int]:
        indeg = {u: len(deps_in[u]) for u in mand_non_in}
        rem_uses: dict[int, int] = {}
        for u in mat.mandatory_set:
            rem_uses[u] = len(mat.consumers[u])
        ready = [u for u in mand_non_in if indeg[u] == 0]
        res: list[int] = []
        while ready:
            def delta(u: int) -> tuple[int, int, int]:
                freed = sum(
                    nodes[d]["size"]
                    for d in set(nodes[u]["deps"])
                    if rem_uses.get(d, 0) == 1 and not nodes[d]["is_output"]
                )
                return (nodes[u]["size"] - freed, -freed, u)
            ready.sort(key=delta)
            u = ready.pop(0)
            res.append(u)
            for d in set(nodes[u]["deps"]):
                rem_uses[d] = max(0, rem_uses.get(d, 0) - 1)
            for c in ch_in[u]:
                indeg[c] -= 1
                if indeg[c] == 0:
                    ready.append(c)
        return res

    orders.append(min_live_order())

    # 4. Random topological orders
    for _ in range(12):
        indeg = {u: len(deps_in[u]) for u in mand_non_in}
        ready = [u for u in mand_non_in if indeg[u] == 0]
        res = []
        while ready:
            idx = rng.randrange(len(ready))
            u = ready.pop(idx)
            res.append(u)
            for c in ch_in[u]:
                indeg[c] -= 1
                if indeg[c] == 0:
                    ready.append(c)
        orders.append(res)

    # Deduplicate
    seen: set[tuple[int, ...]] = set()
    unique: list[list[int]] = []
    for o in orders:
        t = tuple(o)
        if t not in seen and len(o) == len(mand_non_in):
            seen.add(t)
            unique.append(o)
    return unique


def beam_astar_search(
    mat: FusionMaterializer,
    lb_target: int,
    ub_init: int,
    max_expansions: int = 8000,
    time_budget: float = 0.8,
) -> tuple[int | None, list[tuple[str, int]] | None]:
    """Dominance-pruned Layered Beam A* search over canonicalized FusionRematDAG states.

    Advances layer-by-layer by number of computed mandatory non-input nodes, ranking
    states by admissible lower bound `g + h_rem_io` with lossless eager output-storing
    and dead-node eviction.
    """
    del max_expansions
    t0 = time.monotonic()
    spec = mat.spec
    nodes = mat.nodes
    n = mat.n
    cap = mat.cap
    load_u = mat.load_u
    store_u = mat.store_u
    allow_recomp = mat.allow_recomp
    max_instrs = mat.max_instrs
    mand_non_in = mat.mandatory_non_inputs

    mand_out_mask = 0
    for o in mat.req_outputs:
        mand_out_mask |= 1 << o
    mand_in_mask = 0
    for i in mat.req_inputs:
        mand_in_mask |= 1 << i

    dep_masks = [0] * n
    non_in_dep_masks = [0] * n
    for nd in nodes:
        m = 0
        nm = 0
        for d in nd["deps"]:
            m |= 1 << d
            if not nodes[d]["is_input"]:
                nm |= 1 << d
        dep_masks[nd["id"]] = m
        non_in_dep_masks[nd["id"]] = nm

    cons_masks = [0] * n
    for v in range(n):
        m = 0
        for c in mat.consumers[v]:
            m |= 1 << c
        cons_masks[v] = m

    sizes = [nd["size"] for nd in nodes]
    recomp_costs = [nd["recompute_cost"] for nd in nodes]
    is_input = [bool(nd["is_input"]) for nd in nodes]
    is_output = [bool(nd["is_output"]) for nd in nodes]

    init_slow = 0
    for nd in nodes:
        if nd["is_input"]:
            init_slow |= 1 << nd["id"]

    def mask_bytes(m: int) -> int:
        tot = 0
        x = m
        while x:
            lsb = x & -x
            tot += sizes[lsb.bit_length() - 1]
            x ^= lsb
        return tot

    def h_rem(loaded_m: int, stored_m: int) -> int:
        return load_u * mask_bytes(mand_in_mask & ~loaded_m) + store_u * mask_bytes(mand_out_mask & ~stored_m)

    def normalize(
        res_m: int, slow_m: int, comp_m: int, stored_m: int, g: int, ops: list[tuple[str, int]]
    ) -> tuple[int, int, int, int, int, list[tuple[str, int]]]:
        to_store = res_m & mand_out_mask & ~stored_m
        while to_store:
            lsb = to_store & -to_store
            v = lsb.bit_length() - 1
            to_store ^= lsb
            slow_m |= lsb
            stored_m |= lsb
            g += store_u * sizes[v]
            ops.append(("store", v))
        x = res_m
        while x:
            lsb = x & -x
            v = lsb.bit_length() - 1
            x ^= lsb
            if (cons_masks[v] & ~comp_m) == 0 and (not is_output[v] or (stored_m & lsb)):
                res_m ^= lsb
                ops.append(("evict", v))
        return res_m, slow_m, comp_m, stored_m, g, ops

    def evict_options(
        res_m: int, slow_m: int, comp_m: int, prot_m: int, deficit: int
    ) -> list[tuple[int, int, int, list[tuple[str, int]]]]:
        avail_m = res_m & ~prot_m
        avail: list[int] = []
        x = avail_m
        while x:
            lsb = x & -x
            avail.append(lsb.bit_length() - 1)
            x ^= lsb
        if sum(sizes[v] for v in avail) < deficit:
            return []
        plans: list[tuple[int, int, int, int, list[tuple[str, int]]]] = []
        seen: set[tuple[int, int]] = set()

        def add_p(ev_ids: list[int], remat_set: set[int]) -> None:
            ev_m = 0
            nslow = slow_m
            ec = 0
            ops: list[tuple[str, int]] = []
            for v in ev_ids:
                b = 1 << v
                ev_m |= b
                if (nslow & b) == 0:
                    if not (allow_recomp and not is_input[v] and v in remat_set):
                        nslow |= b
                        ec += store_u * sizes[v]
                        ops.append(("store", v))
                ops.append(("evict", v))
            sig = (ev_m, nslow)
            if sig not in seen:
                seen.add(sig)
                fut = 0
                for v in ev_ids:
                    b = 1 << v
                    if (cons_masks[v] & ~comp_m) == 0:
                        continue
                    fut += (load_u * sizes[v]) if (nslow & b) else recomp_costs[v]
                plans.append((ec + fut, ev_m, nslow, ec, ops))

        c1 = [
            (v, sizes[v], float(load_u * sizes[v]) if (slow_m & (1 << v)) else float((store_u + load_u) * sizes[v]))
            for v in avail
        ]
        k1 = _knapsack_evict_subset(c1, deficit)
        if k1 is not None:
            add_p(k1, set())

        if allow_recomp:
            c2 = []
            rpref: set[int] = set()
            for v in avail:
                b = 1 << v
                if slow_m & b:
                    w = float(load_u * sizes[v])
                else:
                    rc = float(recomp_costs[v])
                    sp = float((store_u + load_u) * sizes[v])
                    if not is_input[v] and rc <= sp:
                        rpref.add(v)
                        w = rc + 0.05
                    else:
                        w = sp
                c2.append((v, sizes[v], w))
            k2 = _knapsack_evict_subset(c2, deficit)
            if k2 is not None:
                add_p(k2, rpref)

        singles = [v for v in avail if sizes[v] >= deficit]
        singles.sort(key=lambda v: evict_penalty(spec, v))
        for v in singles[:3]:
            add_p([v], set())
            if allow_recomp and not is_input[v] and ((slow_m >> v) & 1) == 0:
                add_p([v], {v})

        plans.sort(key=lambda x: (x[0], x[3], len(x[4])))
        return [(ev_m, nslow, ec, ops) for _, ev_m, nslow, ec, ops in plans[:3]]

    def materialize_node(
        res_m: int, slow_m: int, comp_m: int, loaded_m: int, g: int, target_v: int, prot_m: int, depth: int = 0
    ) -> list[tuple[int, int, int, int, list[tuple[str, int]]]]:
        if (res_m >> target_v) & 1:
            return [(res_m, slow_m, loaded_m, g, [])]
        if depth > 4:
            return []
        out: list[tuple[int, int, int, int, list[tuple[str, int]]]] = []
        b = 1 << target_v
        if slow_m & b:
            used = mask_bytes(res_m)
            deficit = used + sizes[target_v] - cap
            if deficit <= 0:
                out.append((res_m | b, slow_m, loaded_m | b, g + load_u * sizes[target_v], [("load", target_v)]))
            else:
                for ev_m, nslow, ec, eops in evict_options(res_m, slow_m, comp_m, prot_m, deficit)[:2]:
                    out.append(((res_m ^ ev_m) | b, nslow, loaded_m | b, g + ec + load_u * sizes[target_v], eops + [("load", target_v)]))
        if allow_recomp and not is_input[target_v] and (comp_m & b):
            deps = dedup_preserve(list(nodes[target_v]["deps"]))
            if sizes[target_v] + sum(sizes[d] for d in deps) <= cap:
                partials = [(res_m, slow_m, loaded_m, g, [])]
                sub_prot = prot_m
                for d in deps:
                    nxt_p = []
                    for r1, s1, l1, g1, ops1 in partials[:2]:
                        for r2, s2, l2, g2, ops2 in materialize_node(r1, s1, comp_m, l1, g1, d, sub_prot, depth + 1)[:2]:
                            nxt_p.append((r2, s2, l2, g2, ops1 + ops2))
                    partials = nxt_p
                    sub_prot |= 1 << d
                    if not partials:
                        break
                for r1, s1, l1, g1, ops1 in partials[:2]:
                    used = mask_bytes(r1)
                    deficit = used + sizes[target_v] - cap
                    if deficit <= 0:
                        out.append((r1 | b, s1, l1, g1 + recomp_costs[target_v], ops1 + [("compute", target_v)]))
                    else:
                        for ev_m, nslow, ec, eops in evict_options(r1, s1, comp_m, dep_masks[target_v] | prot_m, deficit)[:2]:
                            out.append(((r1 ^ ev_m) | b, nslow, l1, g1 + ec + recomp_costs[target_v], ops1 + eops + [("compute", target_v)]))
        out.sort(key=lambda x: x[3])
        return out[:3]

    beam_width = 48 if n <= 32 else 28
    max_next_nodes = 4 if n <= 32 else 3
    beam: list[tuple[int, int, int, int, int, int, list[tuple[str, int]]]] = [
        (0, init_slow, 0, 0, 0, 0, [])
    ]
    best_cost = ub_init
    best_ops: list[tuple[str, int]] | None = None

    for _layer in range(len(mand_non_in)):
        if (time.monotonic() - t0) > time_budget or best_cost <= lb_target:
            break
        next_map: dict[tuple[int, int, int, int], tuple[int, int, int, int, int, int, list[tuple[str, int]]]] = {}
        for res_m, slow_m, comp_m, stored_m, loaded_m, g, ops in beam:
            ready = []
            for u in mand_non_in:
                if (comp_m >> u) & 1:
                    continue
                if (non_in_dep_masks[u] & comp_m) == non_in_dep_masks[u]:
                    ready.append((mask_bytes(dep_masks[u] & ~res_m), u))
            ready.sort()
            for _, u in ready[:max_next_nodes]:
                deps = dedup_preserve(list(nodes[u]["deps"]))
                deps.sort(key=lambda d: (0 if (res_m >> d) & 1 else 1, -sizes[d], d))
                partials = [(res_m, slow_m, loaded_m, g, [])]
                prot = 0
                for d in deps:
                    nxt_p = []
                    for r1, s1, l1, g1, ops1 in partials[:2]:
                        for r2, s2, l2, g2, ops2 in materialize_node(r1, s1, comp_m, l1, g1, d, prot)[:2]:
                            nxt_p.append((r2, s2, l2, g2, ops1 + ops2))
                    partials = nxt_p
                    prot |= 1 << d
                    if not partials:
                        break
                ub_bit = 1 << u
                for r1, s1, l1, g1, ops1 in partials[:2]:
                    used = mask_bytes(r1)
                    deficit = used + sizes[u] - cap
                    cand_after = []
                    if deficit <= 0:
                        cand_after.append((r1 | ub_bit, s1, g1, ops1 + [("compute", u)]))
                    else:
                        for ev_m, nslow, ec, eops in evict_options(r1, s1, comp_m, dep_masks[u], deficit)[:2]:
                            cand_after.append(((r1 ^ ev_m) | ub_bit, nslow, g1 + ec, ops1 + eops + [("compute", u)]))
                    for r2, s2, g2, ops2 in cand_after:
                        r3, s3, c3, st3, g3, ops3 = normalize(r2, s2, comp_m | ub_bit, stored_m, g2, list(ops2))
                        full_ops = ops + ops3
                        if len(full_ops) > max_instrs:
                            continue
                        if g3 + h_rem(l1, st3) >= best_cost:
                            continue
                        key = (r3, s3, c3, st3)
                        prev = next_map.get(key)
                        if prev is None or g3 < prev[5]:
                            next_map[key] = (r3, s3, c3, st3, l1, g3, full_ops)
        if not next_map:
            break
        beam = sorted(next_map.values(), key=lambda x: (x[5] + h_rem(x[4], x[3]), x[5], mask_bytes(x[0])))[:beam_width]

    for _, _, _, stored_m, _, g, ops in beam:
        if (stored_m & mand_out_mask) == mand_out_mask and g < best_cost:
            ok, vc, _ = verify_schedule(spec, ops)
            if ok and vc == g:
                best_cost = g
                best_ops = ops

    if best_ops is not None:
        return best_cost, best_ops
    return None, None


def ils_lns_search(
    mat: FusionMaterializer,
    lb_target: int,
    ub_init: int,
    time_budget: float = 1.5,
    seed: int = 42,
) -> tuple[int | None, list[tuple[str, int]] | None]:
    """Iterated Local Search / Large Neighborhood Search over topo orders & remat policies."""
    t0 = time.monotonic()
    rng = random.Random(seed)
    nodes = mat.nodes
    mand_non_in = mat.mandatory_non_inputs
    mand_set = set(mand_non_in)
    deps_in = {u: {d for d in nodes[u]["deps"] if d in mand_set} for u in mand_non_in}

    # Precompute interesting remat candidates (non-inputs with recompute_cost <= (store+load)*size)
    remat_cands: list[int] = []
    if mat.allow_recomp:
        for u in mand_non_in:
            nd = nodes[u]
            spill_c = (mat.load_u if nd["is_output"] else (mat.load_u + mat.store_u)) * nd["size"]
            if nd["recompute_cost"] <= spill_c + 4:
                remat_cands.append(u)

    def eval_cfg(
        order: list[int],
        remat_set: set[int],
        bias: list[float] | None,
        dep_mode: int = 0,
    ) -> tuple[int | None, list[tuple[str, int]] | None]:
        return mat.materialize(order, remat_set, bias, dep_mode)

    best_cost = ub_init
    best_instrs: list[tuple[str, int]] | None = None
    best_cfg: tuple[list[int], set[int], list[float], int] | None = None

    init_orders = generate_initial_topo_orders(mat, rng)
    init_remat_sets: list[set[int]] = [set()]
    if mat.allow_recomp and remat_cands:
        init_remat_sets.append(set(remat_cands))
        init_remat_sets.append(
            {
                u
                for u in remat_cands
                if nodes[u]["recompute_cost"]
                < (mat.load_u + mat.store_u) * nodes[u]["size"]
            }
        )

    # Phase 1: Evaluate all initial seeds across remat presets & dep modes
    for order in init_orders:
        for rset in init_remat_sets:
            for dmode in (0, 1):
                c, ins = eval_cfg(order, rset, None, dmode)
                if c is not None and ins is not None and c < best_cost:
                    ok, vc, _ = verify_schedule(mat.spec, ins)
                    if ok and vc == c:
                        best_cost = c
                        best_instrs = ins
                        best_cfg = (list(order), set(rset), [0.0] * mat.n, dmode)
                        if best_cost <= lb_target:
                            return best_cost, best_instrs
        if (time.monotonic() - t0) > time_budget * 0.4:
            break

    # If nothing beat ub_init yet, still pick the best valid initial config to start ILS from
    if best_cfg is None:
        cur_best_c = 10**18
        for order in init_orders[:8]:
            for rset in init_remat_sets[:2]:
                c, ins = eval_cfg(order, rset, None, 0)
                if c is not None and ins is not None and c < cur_best_c:
                    cur_best_c = c
                    best_cfg = (list(order), set(rset), [0.0] * mat.n, 0)

    if best_cfg is None:
        return best_cost if best_instrs is not None else None, best_instrs

    # Phase 2: Iterated Local Search + LNS mutations
    cur_order, cur_rset, cur_bias, cur_dmode = best_cfg
    cur_c, _ = eval_cfg(cur_order, cur_rset, cur_bias, cur_dmode)
    if cur_c is None:
        cur_c = best_cost

    def valid_swap(order: list[int], i: int, j: int) -> bool:
        if i > j:
            i, j = j, i
        # Check whether order[j] depends on any node in order[i..j-1]
        # or any node in order[i+1..j] depends on order[i]
        u_i = order[i]
        u_j = order[j]
        between_plus_i = set(order[i:j])
        if deps_in[u_j] & between_plus_i:
            return False
        for k in range(i + 1, j + 1):
            if u_i in deps_in[order[k]]:
                return False
        return True

    def valid_move(order: list[int], src: int, dst: int) -> list[int] | None:
        if src == dst:
            return None
        u = order[src]
        if dst < src:
            # Moving earlier: u cannot depend on any node in order[dst:src]
            if deps_in[u] & set(order[dst:src]):
                return None
            return order[:dst] + [u] + order[dst:src] + order[src + 1:]
        else:
            # Moving later: no node in order[src+1:dst+1] can depend on u
            for k in range(src + 1, dst + 1):
                if u in deps_in[order[k]]:
                    return None
            return order[:src] + order[src + 1:dst + 1] + [u] + order[dst + 1:]

    # Greedy single-bit sweep on remat_cands first
    if mat.allow_recomp and remat_cands:
        improved = True
        while improved and (time.monotonic() - t0) < time_budget * 0.65:
            improved = False
            for u in remat_cands:
                nxt_r = set(cur_rset)
                if u in nxt_r:
                    nxt_r.remove(u)
                else:
                    nxt_r.add(u)
                c, ins = eval_cfg(cur_order, nxt_r, cur_bias, cur_dmode)
                if c is not None and ins is not None and c < cur_c:
                    cur_c = c
                    cur_rset = nxt_r
                    improved = True
                    if c < best_cost:
                        ok, vc, _ = verify_schedule(mat.spec, ins)
                        if ok and vc == c:
                            best_cost = c
                            best_instrs = ins
                            best_cfg = (list(cur_order), set(cur_rset), list(cur_bias), cur_dmode)
                            if best_cost <= lb_target:
                                return best_cost, best_instrs

    # Main ILS/LNS loop
    n_ord = len(cur_order)
    stagnation = 0
    while (time.monotonic() - t0) < time_budget:
        if best_cost <= lb_target:
            break
        cand_order = list(cur_order)
        cand_rset = set(cur_rset)
        cand_bias = list(cur_bias)
        cand_dmode = cur_dmode

        move_type = rng.random()
        if move_type < 0.40 and n_ord >= 2:
            # LNS move: relocate a random node to a valid position
            for _ in range(8):
                src = rng.randrange(n_ord)
                dst = rng.randrange(n_ord)
                moved = valid_move(cand_order, src, dst)
                if moved is not None:
                    cand_order = moved
                    break
        elif move_type < 0.65 and n_ord >= 2:
            # Topological swap
            for _ in range(8):
                i = rng.randrange(n_ord)
                j = rng.randrange(n_ord)
                if i != j and valid_swap(cand_order, i, j):
                    cand_order[i], cand_order[j] = cand_order[j], cand_order[i]
                    break
        elif move_type < 0.85 and mat.allow_recomp and remat_cands:
            # Flip 1-2 remat bits
            k_flips = 1 if rng.random() < 0.7 else min(2, len(remat_cands))
            for u in rng.sample(remat_cands, k_flips):
                if u in cand_rset:
                    cand_rset.remove(u)
                else:
                    cand_rset.add(u)
        else:
            # Perturb eviction bias on 1-3 nodes (explores alternative eviction victims!)
            for _ in range(rng.randint(1, 3)):
                v = rng.randrange(mat.n)
                cand_bias[v] = rng.choice([-250.0, -80.0, 0.0, 80.0, 250.0])
            if rng.random() < 0.25:
                cand_dmode = rng.choice([0, 1, 2])

        c, ins = eval_cfg(cand_order, cand_rset, cand_bias, cand_dmode)
        if c is not None and ins is not None:
            if c < best_cost:
                ok, vc, _ = verify_schedule(mat.spec, ins)
                if ok and vc == c:
                    best_cost = c
                    best_instrs = ins
                    best_cfg = (list(cand_order), set(cand_rset), list(cand_bias), cand_dmode)
                    cur_order, cur_rset, cur_bias, cur_dmode = (
                        list(cand_order),
                        set(cand_rset),
                        list(cand_bias),
                        cand_dmode,
                    )
                    cur_c = c
                    stagnation = 0
                    if best_cost <= lb_target:
                        return best_cost, best_instrs
                    continue
            # Accept equal or slightly worse (SA/ILS) to escape plateaus
            if c <= cur_c or (c <= cur_c + 2 and rng.random() < 0.08):
                cur_order, cur_rset, cur_bias, cur_dmode = cand_order, cand_rset, cand_bias, cand_dmode
                cur_c = c
                stagnation = 0
            else:
                stagnation += 1
        else:
            stagnation += 1

        if stagnation >= 80:
            # Random restart from best_cfg or fresh initial order
            if rng.random() < 0.5 and best_cfg is not None:
                cur_order, cur_rset, cur_bias, cur_dmode = (
                    list(best_cfg[0]),
                    set(best_cfg[1]),
                    [0.0] * mat.n,
                    best_cfg[3],
                )
            else:
                cur_order = list(rng.choice(init_orders))
                cur_rset = set(rng.choice(init_remat_sets))
                cur_bias = [0.0] * mat.n
                cur_dmode = rng.choice([0, 1])
            cc, _ = eval_cfg(cur_order, cur_rset, cur_bias, cur_dmode)
            cur_c = cc if cc is not None else best_cost
            stagnation = 0

    return (best_cost if best_instrs is not None else None), best_instrs


def solve_fusion_dag(
    spec: dict[str, Any],
    lb_target: int,
    ub_init: int,
    budget: float = 2.0,
) -> tuple[int | None, list[tuple[str, int]] | None, str]:
    """Run both Beam A* and ILS/LNS to find the lowest-cost valid schedule."""
    mat = FusionMaterializer(spec)
    best_cost = ub_init
    best_instrs: list[tuple[str, int]] | None = None
    best_method = "none"

    # 1. ILS/LNS first (fast and scales to all DAG sizes)
    c_ils, ins_ils = ils_lns_search(mat, lb_target, best_cost, time_budget=budget * 0.65)
    if c_ils is not None and ins_ils is not None and c_ils < best_cost:
        best_cost = c_ils
        best_instrs = ins_ils
        best_method = "ils_lns"
        if best_cost <= lb_target:
            return best_cost, best_instrs, best_method

    # 2. Dominance-pruned Beam A* (excels on tricky eviction/recompute tradeoffs)
    c_as, ins_as = beam_astar_search(
        mat, lb_target, best_cost, max_expansions=12000, time_budget=budget * 0.35
    )
    if c_as is not None and ins_as is not None and c_as < best_cost:
        ok, vc, _ = verify_schedule(spec, ins_as)
        if ok and vc == c_as:
            best_cost = c_as
            best_instrs = ins_as
            best_method = "beam_astar"

    return (best_cost if best_instrs is not None else None), best_instrs, best_method


# ---------------------------------------------------------------------------
# Lean 4.14.0 Rendering & Live Verification
# ---------------------------------------------------------------------------


def find_lake_binary() -> str | None:
    found = shutil.which("lake")
    if found:
        return found
    elan = pathlib.Path.home() / ".elan" / "bin" / "lake"
    if elan.is_file():
        return str(elan)
    return None


def render_nat_list(xs: list[int]) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def render_fusion_spec_lean(spec: dict[str, Any]) -> str:
    nodes_str = []
    for nd in spec["nodes"]:
        nodes_str.append(
            f"{{ id := {nd['id']}, deps := {render_nat_list(nd['deps'])}, "
            f"size := {nd['size']}, recomputeCost := {nd['recompute_cost']}, "
            f"isInput := {'true' if nd['is_input'] else 'false'}, "
            f"isOutput := {'true' if nd['is_output'] else 'false'} }}"
        )
    return (
        f"{{ numNodes := {spec['num_nodes']}, capacity := {spec['capacity']}, "
        f"allowRecompute := {'true' if spec['allow_recompute'] else 'false'}, "
        f"maxInstrs := {spec['max_instrs']}, "
        f"loadUnitCost := {spec['load_unit_cost']}, "
        f"storeUnitCost := {spec['store_unit_cost']}, "
        f"nodes := [{', '.join(nodes_str)}] }}"
    )


def render_fusion_instrs_lean(instrs: list[tuple[str, int]]) -> str:
    return "[" + ", ".join(f".{op} {nid}" for op, nid in instrs) + "]"


def render_cut_lean(cut: dict[str, Any]) -> str:
    wits = []
    for w in cut["conflict_wits"]:
        wits.append(
            f"{{ id := {w['id']}, toTarget := {render_nat_list(w['to_target'])}, "
            f"consumer := {w['consumer']}, targetToConsumer := {render_nat_list(w['target_to_consumer'])}, "
            f"consumerToOut := {render_nat_list(w['consumer_to_out'])} }}"
        )
    return (
        f"{{ target := {cut['target']}, "
        f"targetToOut := {render_nat_list(cut['target_to_out'])}, "
        f"conflictWits := [{', '.join(wits)}] }}"
    )


def render_cert_check_expr(spec_ident: str, cert: dict[str, Any]) -> str:
    in_wits = "[" + ", ".join(f"({w[0]}, {render_nat_list(w[1])})" for w in cert["input_witnesses"]) + "]"
    req_outs = render_nat_list(cert["req_outputs"])
    lb = cert["certified_lb"]
    cuts = cert["cuts"]
    if not cuts:
        return f"checkMandatoryIOCert {spec_ident} {in_wits} {req_outs} {lb}"
    if len(cuts) == 1:
        return f"checkFusionCapacitySpillCert {spec_ident} {in_wits} {req_outs} {render_cut_lean(cuts[0])} {lb}"
    cuts_str = "[" + ", ".join(render_cut_lean(c) for c in cuts) + "]"
    return f"checkFusionMultiCutCert {spec_ident} {in_wits} {req_outs} {cuts_str} {lb}"


def verify_batch_in_lean(
    entries: list[dict[str, Any]],
) -> tuple[dict[str, bool], dict[str, bool], str]:
    """Live-verify all certified LBs and discovered UB schedules in Lean 4.14.0."""
    lake = find_lake_binary()
    if lake is None:
        return {}, {}, "lake binary not found"

    lb_ok: dict[str, bool] = {}
    ub_ok: dict[str, bool] = {}
    chunk_sz = 12
    for start in range(0, len(entries), chunk_sz):
        chunk = entries[start : start + chunk_sz]
        lines = [
            "import RaceToZero.Families.FusionRematDAG",
            "import RaceToZero.Families.FusionRematLowerBound",
            "open RaceToZero.Families.FusionRematDAG",
            "open RaceToZero.Families.FusionRematLowerBound",
            "set_option maxHeartbeats 4000000",
            "set_option maxRecDepth 8192",
            "",
        ]
        chunk_lb: list[str] = []
        chunk_ub: list[str] = []
        for idx, ent in enumerate(chunk):
            cid = ent["case_id"]
            sname = f"spec_{idx}"
            lines.append(f"private def {sname} : FusionDAGSpec := {render_fusion_spec_lean(ent['spec'])}")
            expr = render_cert_check_expr(sname, ent["cert"])
            lines.append(f"private theorem lb_ok_{idx} : {expr} = true := by decide")
            chunk_lb.append(cid)
            if ent.get("improved_instrs") is not None:
                ins_str = render_fusion_instrs_lean(ent["improved_instrs"])
                cost = ent["improved_cost"]
                lines.append(
                    f"private theorem ub_ok_{idx} : checkFusionRematDAG {sname} {ins_str} {cost} = true := by decide"
                )
                chunk_ub.append(cid)

        snippet = "\n".join(lines) + "\n"
        proc = subprocess.run(
            [lake, "env", "lean", "--stdin"],
            input=snippet,
            cwd=LEAN_DIR,
            capture_output=True,
            text=True,
            timeout=180,
            check=False,
        )
        if proc.returncode != 0:
            return lb_ok, ub_ok, f"chunk {start}: " + proc.stdout + "\n" + proc.stderr
        for c in chunk_lb:
            lb_ok[c] = True
        for c in chunk_ub:
            ub_ok[c] = True
    return lb_ok, ub_ok, "ok"


# ---------------------------------------------------------------------------
# Main Campaign Driver
# ---------------------------------------------------------------------------


def main() -> int:
    parser = argparse.ArgumentParser(description="FusionRematDAG lower-bound prover and schedule search")
    parser.add_argument("--case", type=str, default=None, help="Run only one case_id (e.g. ML057-1)")
    parser.add_argument("--budget", type=float, default=1.5, help="Per-case search budget in seconds")
    parser.add_argument("--no-lean", action="store_true", help="Skip live Lean verification")
    parser.add_argument(
        "--out",
        type=str,
        default=str(REPO_ROOT / "challenges" / "fusion_search_and_bounds_report.json"),
        help="Output JSON report path",
    )
    args = parser.parse_args()

    cases = load_fusion_cases()
    if args.case:
        cases = [c for c in cases if c["case_id"] == args.case]
        if not cases:
            print(f"ERROR: case {args.case!r} not found")
            return 1

    print(f"Running FusionRematDAG LB prover + search across {len(cases)} case(s) (budget={args.budget}s/case)...")
    t_start = time.monotonic()

    results: list[dict[str, Any]] = []
    batch_for_lean: list[dict[str, Any]] = []

    for c in cases:
        cid = c["case_id"]
        spec = c["spec"]
        inc = c["live_incumbent"]

        cert = synthesize_fusion_lower_bound(spec)
        lb = cert["certified_lb"]

        # Only run search if incumbent > certified_lb!
        improved_cost: int | None = None
        improved_instrs: list[tuple[str, int]] | None = None
        search_method = "skipped_already_optimal"

        if inc is None or lb < inc:
            c_found, ins_found, sm = solve_fusion_dag(
                spec,
                lb_target=lb,
                ub_init=(inc if inc is not None else 10**9),
                budget=args.budget,
            )
            search_method = sm
            if c_found is not None and ins_found is not None and (inc is None or c_found < inc):
                improved_cost = c_found
                improved_instrs = ins_found

        best_ub = improved_cost if improved_cost is not None else inc
        proven_optimal = (best_ub is not None and lb == best_ub)
        strengthened = cert["extra_cut_lb"] > 0

        entry = {
            "race_id": c["race_id"],
            "case_id": cid,
            "num_nodes": spec["num_nodes"],
            "capacity": spec["capacity"],
            "allow_recompute": spec["allow_recompute"],
            "baseline_cost": c["baseline_cost"],
            "reference_cost": c["reference_cost"],
            "live_incumbent": inc,
            "mandatory_io_lb": cert["mandatory_io_lb"],
            "extra_cut_lb": cert["extra_cut_lb"],
            "certified_lb": lb,
            "lb_method": cert["method"],
            "lb_strengthened_over_io": strengthened,
            "num_cuts": len(cert["cuts"]),
            "discovered_cost": improved_cost,
            "best_ub": best_ub,
            "ub_improved": improved_cost is not None,
            "search_method": search_method,
            "proven_optimal": proven_optimal,
            "lean_lb_verified": False,
            "lean_ub_verified": False if improved_cost is not None else None,
            "cert": cert,
            "discovered_sbean": (
                format_sbean(c["race_id"], cid, spec, improved_instrs)
                if improved_instrs is not None
                else None
            ),
            "discovered_instrs": (
                [[op, nid] for op, nid in improved_instrs]
                if improved_instrs is not None
                else None
            ),
        }
        results.append(entry)
        batch_for_lean.append({
            "case_id": cid,
            "spec": spec,
            "cert": cert,
            "improved_cost": improved_cost,
            "improved_instrs": improved_instrs,
        })

        flags = []
        if strengthened:
            flags.append(f"+{cert['extra_cut_lb']}LB({cert['method']})")
        if improved_cost is not None:
            flags.append(f"UB {inc}->{improved_cost}({search_method})")
        if proven_optimal:
            flags.append("PROVEN_OPTIMAL")
        if flags:
            print(f"  {cid}: io={cert['mandatory_io_lb']} lb={lb} inc={inc} best={best_ub} | {' '.join(flags)}")

    lean_status = "skipped"
    if not args.no_lean:
        print(f"Live-verifying {len(batch_for_lean)} LB certs and {sum(1 for e in batch_for_lean if e['improved_instrs'] is not None)} UB schedules in Lean 4.14.0...")
        lb_ok_map, ub_ok_map, msg = verify_batch_in_lean(batch_for_lean)
        lean_status = msg
        if msg != "ok":
            print(f"ERROR: Lean batch verification failed:\n{msg[:1000]}")
            return 1
        for r in results:
            cid = r["case_id"]
            r["lean_lb_verified"] = bool(lb_ok_map.get(cid, False))
            if r["ub_improved"]:
                r["lean_ub_verified"] = bool(ub_ok_map.get(cid, False))
        print("Lean 4.14.0 batch verification PASSED 100%!")

    elapsed = round(time.monotonic() - t_start, 2)
    summary = {
        "total_cases": len(results),
        "lb_strengthened_count": sum(1 for r in results if r["lb_strengthened_over_io"]),
        "proven_optimal_count": sum(1 for r in results if r["proven_optimal"]),
        "proven_optimal_cases": [r["case_id"] for r in results if r["proven_optimal"]],
        "ub_improved_count": sum(1 for r in results if r["ub_improved"]),
        "ub_improved_cases": [
            {
                "case_id": r["case_id"],
                "old_incumbent": r["live_incumbent"],
                "new_cost": r["discovered_cost"],
                "certified_lb": r["certified_lb"],
                "proven_optimal": r["proven_optimal"],
                "search_method": r["search_method"],
            }
            for r in results
            if r["ub_improved"]
        ],
        "lean_verified_lb_count": sum(1 for r in results if r["lean_lb_verified"]),
        "lean_verified_ub_count": sum(1 for r in results if r["lean_ub_verified"] is True),
        "elapsed_seconds": elapsed,
        "lean_status": lean_status,
    }
    report = {
        "schema_version": "rtz-fusion-search-and-bounds-v1",
        "summary": summary,
        "cases": results,
    }
    out_path = pathlib.Path(args.out)
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_path} in {elapsed}s:")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
