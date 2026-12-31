#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
r"""Deterministic builder and Lean 4.14.0 verifier for ML Frontier Gen III Batch 3.

Generates 2 genuinely novel, non-duplicate, scientifically faithful ML Frontier
Gen III families (6 cases) reusing existing pure-core Lean 4.14.0 verifiers
with ZERO Lean modifications and ZERO edits to open_races.json,
readiness_matrix.json, licence_provenance.json, headroom_report.json,
community/research_issues.json, or Gen III Batch 1/2 packages:

  - ML130 v1 (FusionRematDAG / fusion_remat_dag) --
      DiT / diffusion transformer multi-step denoising feature-reuse and
      invariant conditioning DAG (T=3,4,5 timesteps; B=3 blocks;
      24, 29, 34 nodes; tight weighted SRAM caps 15, 16, 16).
  - ML131 v1 (FusionRematDAG / fusion_remat_dag) --
      Multimodal vision-audio-text encoder/decoder fusion & cross-modal
      weighted SRAM scheduling (heterogeneous tile sizes vis=4, aud=3,
      bridge=2, txt=1; 24, 30, 36 nodes; tight weighted SRAM caps 14, 15, 16).
      NOTE: Honestly upgraded from portfolio's unit-slot `MemorySchedule` tag
      to `FusionRematDAG` because the contract explicitly requires
      heterogeneous per-node tensor widths under a shared SRAM byte pool.

Honest skips / deferrals (NO duplicate or semantically dishonest packages emitted):
  - ML114 (DynamicMaskCover): Mathematical impossibility in current
      DynamicMaskCover.lean. `maskPred` only encodes
      `docQ[q] = docK[k] /\ (causal -> k <= q) /\ (|q-k| <= W \/ k in globalK)`.
      Any tree containing a node `a` with two children `a1 < a2` forces
      `doc[a] = doc[a1] = doc[a2]` (self-attention). Avoiding cross-sibling
      leakage `a2 -> a1` forces either `a in globalK` (which leaks to any
      sibling branch `b > a` of `a`) or `a < a1 < a2 <= a + W` (which implies
      `0 < a2 - a1 < W`, forcing `a2 -> a1`). Hence depth>=2, width>=2
      speculative draft trees cannot be expressed without cross-sibling leaks;
      only disjoint per-doc prefix chains are expressible, which already ship
      as open race ML105 (16/32/48). DynamicMaskCover also omits KV-commit
      scheduling. Unblocker: add explicit `treeParent` ancestor relation.
  - ML121 (JointCommComputeSchedule / CommunicationSchedule): Verifier extension
      required (matches ml_frontier_gen3_portfolio.json status
      `needs_verifier_extension`). Neither Lean checker tracks per-stage peak
      live activation memory `<= M` (compute slots free at `endSlot`, not
      saved activations). Without `M`, the core ZB-1P/ZB-2P vs 1F1B memory vs
      bubble trade-off is unenforceable, and candidates can defer B/W
      unboundedly. Also note ML086 (FusionRematDAG) and ML098
      (JointCommComputeSchedule) already cover pipeline scheduling/partitioning.
  - ML128 (CertifiedPolyApprox): Hard degree cap at 9 in three live modules:
      `checkers/bean/sbean.py:125` (`MAX_ALG_POLY_DEGREE = 9`),
      `checkers/families/certified_poly_approx.py:19` (`MAX_POLY_DEGREE = 9`),
      and `checkers/lean/RaceToZero/Families/PolyApproxLowerBound.lean:1167`
      (`maxDegree == 9`). Emitting degree<=9 would duplicate ML061/ML062.

Usage:
    python3 tools/build_ml_gen3_batch3.py --write
    python3 tools/build_ml_gen3_batch3.py --verify-lean
    python3 tools/build_ml_gen3_batch3.py --write --verify-lean --write-evidence
"""

from __future__ import annotations

import argparse
from collections import defaultdict
import hashlib
import json
import os
from pathlib import Path
import resource
import sys
import tempfile
import time
import tomllib
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers.families.fusion_remat_dag import (
    FusionNodeSpec,
    FusionRematDAGCase,
    simulate_fusion_remat_dag,
)
from tools.audit_headroom import compute_executable_shape

GENERATOR_ID = "ml_gen3_batch3_builder"
GENERATOR_VERSION = "1.0.0"
STANDARD_AXIOMS = ["Classical.choice", "Quot.sound", "propext"]


# ---------------------------------------------------------------------------
# Generic helpers (pure ASCII output for linter compliance)
# ---------------------------------------------------------------------------

def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _sha256_json(obj: Any) -> str:
    return _sha256_text(json.dumps(obj, sort_keys=True, separators=(",", ":")))


def _write_json(path: Path, doc: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(doc, indent=2, ensure_ascii=True) + "\n", encoding="utf-8")


def _fmt_hdr(race_id: str, spec_version: int, case_id: str, parent: str) -> list[str]:
    return [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race_id}",
        f"#@spec_version {spec_version}",
        f"#@case {case_id}",
        f"#@parent {parent}",
    ]


def _toml_scalar(value: Any) -> str:
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, int):
        return str(value)
    if isinstance(value, str):
        escaped = (
            value.replace("\\", "\\\\")
            .replace('"', '\\"')
            .replace("\n", "\\n")
            .replace("\r", "\\r")
            .replace("\t", "\\t")
        )
        return f'"{escaped}"'
    if isinstance(value, list):
        return "[" + ", ".join(_toml_scalar(x) for x in value) + "]"
    raise ValueError(f"Unsupported TOML scalar: {value!r}")


def _assert_pure_ascii(text: str, label: str) -> None:
    for idx, ch in enumerate(text):
        code = ord(ch)
        if code == 10:
            continue
        if code < 0x20 or code > 0x7E:
            raise ValueError(f"Non-ASCII character {ch!r} (U+{code:04X}) at index {idx} in {label}")


def _render_challenge_toml(
    fam: dict[str, Any],
    *,
    maturity_level: int,
    maturity_label: str,
) -> str:
    ver = fam["version"]
    lines: list[str] = [
        "# Copyright 2026 Race to Zero contributors",
        "# SPDX-License-Identifier: Apache-2.0",
        '# Note: Empty string "" encodes null for nullable TOML fields.',
        "",
        'schema_version = "rtz-challenge-package-v1"',
        f"race_id = {_toml_scalar(fam['race_id'])}",
        f"version = {_toml_scalar(ver)}",
        f"title = {_toml_scalar(fam['title'])}",
        'domain = "ml"',
        f"family = {_toml_scalar(fam['domain_key'])}",
        'activation_status = "review"',
        'lifecycle_state = "draft"',
        'headroom_status = "HEADROOM_UNKNOWN"',
        f"maturity_level = {maturity_level}",
        f"maturity_label = {_toml_scalar(maturity_label)}",
        "target_maturity_level = 4",
        'blockers = ["Staged for maintainer review and atomic activation; not yet wired into open_races.json."]',
        "",
        "[spec]",
        f"task = {_toml_scalar(fam['summary'])}",
        f"required_result = {_toml_scalar('Exact Lean 4.14.0 verified ' + fam['checker_family'] + ' artifact for ' + fam['title'] + '.')}",
        f"contract_ref = {_toml_scalar(fam['contract_ref'])}",
        'cases_file = "cases.json"',
        'agent_brief_file = "agent.txt"',
        f"contract_classification = {_toml_scalar(fam['contract_classification'])}",
        f"executable_scope_note = {_toml_scalar(fam['executable_scope_note'])}",
        "",
        "[numerical_contract]",
        'model = "exact_discrete_clean_room_v1"',
        "exact_arithmetic = true",
        'error_bound = "0 (exact Lean 4.14.0 formal verification)"',
        "requires_backward = false",
        "required_gradients = []",
        f"notes = {_toml_scalar('Clean-room Apache-2.0 ML Frontier Gen III Batch 3 specification verified in ' + fam['lean_module'] + '.')}",
        "",
        "[resource_budgets]",
        "max_sbean_bytes = 65536",
        "max_sbean_lines = 1500",
        "max_nesting_depth = 16",
        "max_ast_nodes = 8192",
        "max_capsule_stages = 16",
        "max_expanded_ops = 1000000",
        "max_tensor_elements = 67108864",
        "max_intermediate_bytes = 268435456",
        "max_loop_trip_count = 65536",
        "max_emitted_code_bytes = 262144",
        "max_exec_seconds = 60",
        "",
        "[submission]",
        'accepted_kinds = ["alg"]',
        f"rationale = {_toml_scalar('Native Safe Bean v2 (#@kind alg, #@spec_version ' + str(fam['spec_version']) + ', block=' + fam['alg_block'] + ') verified in pure core Lean 4.14.0 (' + fam['lean_module'] + ').')}",
        "",
        "[cost_metric]",
        f"unit = {_toml_scalar(fam['work_unit'])}",
        'direction = "minimize"',
        "timing_only = false",
        f"description = {_toml_scalar('Exact proved work cost in ' + fam['work_unit'] + ' verified by ' + fam['lean_theorem'] + '.')}",
        "",
        "[verification]",
        f"semantic_verifier_status = {_toml_scalar(fam['semantic_verifier_status'])}",
        f"lean_checker_module = {_toml_scalar(fam['lean_module'])}",
        f"unproved_obligations = {_toml_scalar(fam['unproved_obligations'])}",
        "",
        "[benchmark]",
        "required_for_record = false",
        "required_for_reproduced_gain = true",
        "timing_only = false",
        'protocol = "paired-v1"',
        "requires_fresh_confirmation = true",
        "requires_independent_replication = true",
        "",
        "[artifacts]",
        'reference_spec = "reference.sbean"',
        'baseline_spec = "baseline.sbean"',
        'incumbent_ref = "reference.sbean"',
        'contract_lean = ""',
        'checker_lean = ""',
        'tests_manifest = "tests/manifest.json"',
        "",
    ]
    text = "\n".join(lines)
    _assert_pure_ascii(text, f"{fam['race_id']}/challenge.toml")
    tomllib.loads(text)
    return text


def _render_fusion_sbean(
    race_id: str,
    spec_version: int,
    case_id: str,
    parent: str,
    capacity: int,
    allow_recompute: bool,
    instrs: list[tuple[str, int]],
) -> str:
    lines = _fmt_hdr(race_id, spec_version, case_id, parent)
    lines.append("alg main {")
    ar = "true" if allow_recompute else "false"
    lines.append(f"  fusion_remat_dag plan(capacity: {capacity}, allow_recompute: {ar}) {{")
    for op, nid in instrs:
        lines.append(f"    {op}({nid});")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# Generic FusionRematDAG schedulers (naive baseline vs byte-aware Belady+remat)
# ---------------------------------------------------------------------------

def _schedule_naive_eager(
    nodes: list[FusionNodeSpec],
    capacity: int,
    load_u: int,
    store_u: int,
) -> tuple[list[tuple[str, int]], int, dict[str, Any]]:
    """Naive eager-spill baseline: topological order, store every reusable/output node, never recompute."""
    node_map = {n.id: n for n in nodes}
    consumers: dict[int, list[int]] = defaultdict(list)
    for n in nodes:
        for d in n.deps:
            consumers[d].append(n.id)

    resident: set[int] = set()
    used_bytes = 0
    in_slow: set[int] = {n.id for n in nodes if n.is_input}
    instrs: list[tuple[str, int]] = []

    def evict_node(nid: int) -> None:
        nonlocal used_bytes
        if nid not in in_slow and not node_map[nid].is_input:
            instrs.append(("store", nid))
            in_slow.add(nid)
        instrs.append(("evict", nid))
        resident.remove(nid)
        used_bytes -= node_map[nid].size

    def make_room(need: int, protect: set[int]) -> None:
        while used_bytes + need > capacity:
            cands = sorted(resident - protect)
            if not cands:
                raise RuntimeError(f"Naive baseline stuck: need={need}, used={used_bytes}, cap={capacity}")
            evict_node(cands[0])

    for n in nodes:
        if n.is_input:
            continue
        protect = set(n.deps)
        for d in n.deps:
            if d not in resident:
                make_room(node_map[d].size, protect)
                instrs.append(("load", d))
                resident.add(d)
                used_bytes += node_map[d].size
        make_room(n.size, protect)
        instrs.append(("compute", n.id))
        resident.add(n.id)
        used_bytes += n.size
        # Eagerly spill every output or reused intermediate and evict immediately
        if n.is_output or len(consumers[n.id]) > 0:
            instrs.append(("store", n.id))
            in_slow.add(n.id)
        instrs.append(("evict", n.id))
        resident.remove(n.id)
        used_bytes -= n.size

    case = FusionRematDAGCase(
        race_id="_CHECK",
        case_id="_BASE",
        num_nodes=len(nodes),
        capacity=capacity,
        allow_recompute=True,
        max_instrs=1024,
        load_unit_cost=load_u,
        store_unit_cost=store_u,
        nodes=tuple(nodes),
    )
    ok, cost, err, stats = simulate_fusion_remat_dag(case, instrs)
    if not ok or cost is None:
        raise RuntimeError(f"Naive baseline failed simulation: {err}")
    return instrs, cost, stats


def _schedule_smart_belady(
    nodes: list[FusionNodeSpec],
    capacity: int,
    load_u: int,
    store_u: int,
    *,
    remat_ratio: float = 1.0,
    size_weight: float = 0.0,
    allow_remat_deps_in_sram: bool = True,
    pin_max_size: int = 0,
    order_override: list[int] | None = None,
) -> tuple[list[tuple[str, int]], int, dict[str, Any]]:
    """Byte-weighted Belady farthest-next-use + selective rematerialization schedule."""
    node_map = {n.id: n for n in nodes}
    order = order_override if order_override is not None else [n.id for n in nodes if not n.is_input]
    pos = {nid: i for i, nid in enumerate(order)}
    consumers: dict[int, list[int]] = defaultdict(list)
    for n in nodes:
        if n.id in pos:
            for d in n.deps:
                consumers[d].append(pos[n.id])
    for k in consumers:
        consumers[k].sort()

    resident: set[int] = set()
    used_bytes = 0
    in_slow: set[int] = {n.id for n in nodes if n.is_input}
    computed: set[int] = set()
    stored_outputs: set[int] = set()
    instrs: list[tuple[str, int]] = []

    def next_use(nid: int, cur_step: int) -> int:
        for p in consumers.get(nid, []):
            if p >= cur_step:
                return p
        return 10**9

    def remat_eligible(nid: int) -> bool:
        nd = node_map[nid]
        if nd.is_input or nd.is_output or nid in in_slow:
            return False
        spill_cost = (load_u + store_u) * nd.size
        # Cheap direct recompute: all deps are inputs (in HBM) or currently resident
        dep_reload = sum(
            load_u * node_map[d].size
            for d in nd.deps
            if d not in resident and d in in_slow
        )
        if not all((d in resident) or (d in in_slow) for d in nd.deps):
            return False
        return (nd.recompute_cost + dep_reload) <= spill_cost * remat_ratio

    def evict_one(cur_step: int, protect: set[int]) -> None:
        nonlocal used_bytes
        cands = list(resident - protect)
        if not cands:
            raise RuntimeError(f"Smart scheduler stuck at step {cur_step}: protect={protect}, used={used_bytes}, cap={capacity}")
        # First drop dead non-output nodes (or already-stored outputs) for free
        dead = [
            r for r in cands
            if next_use(r, cur_step) >= 10**9 and (not node_map[r].is_output or r in stored_outputs)
        ]
        if dead:
            victim = max(dead, key=lambda r: (node_map[r].size, -r))
            instrs.append(("evict", victim))
            resident.remove(victim)
            used_bytes -= node_map[victim].size
            return

        # Evict output already computed and never used again after storing
        done_out = [r for r in cands if node_map[r].is_output and next_use(r, cur_step) >= 10**9]
        if done_out:
            victim = max(done_out, key=lambda r: (node_map[r].size, -r))
            if victim not in stored_outputs:
                instrs.append(("store", victim))
                in_slow.add(victim)
                stored_outputs.add(victim)
            instrs.append(("evict", victim))
            resident.remove(victim)
            used_bytes -= node_map[victim].size
            return

        def evict_score(r: int) -> tuple[float, int, int]:
            nd = node_map[r]
            nu = next_use(r, cur_step)
            dist = nu - cur_step
            is_tiny_pin = 1 if (pin_max_size > 0 and nd.size <= pin_max_size and dist <= 6) else 0
            # Prefer evicting nodes already in HBM (zero store cost) or cheap to recompute,
            # weighted by byte footprint and distance to next use.
            already_stored_bonus = 1.0 if r in in_slow else 0.0
            cheap_remat = 1.0 if remat_eligible(r) else 0.0
            val = dist * (1.0 + size_weight * nd.size) + 2.0 * already_stored_bonus + 1.5 * cheap_remat - 3.0 * is_tiny_pin
            return (val, nd.size, -r)

        victim = max(cands, key=evict_score)
        nv = node_map[victim]
        if victim not in in_slow and not nv.is_input:
            should_store = True
            if allow_remat_deps_in_sram and remat_eligible(victim):
                should_store = False
            if should_store:
                instrs.append(("store", victim))
                in_slow.add(victim)
                if nv.is_output:
                    stored_outputs.add(victim)
        instrs.append(("evict", victim))
        resident.remove(victim)
        used_bytes -= nv.size

    def make_room(need: int, cur_step: int, protect: set[int]) -> None:
        while used_bytes + need > capacity:
            evict_one(cur_step, protect)

    def ensure_resident(nid: int, cur_step: int, protect: set[int]) -> None:
        nonlocal used_bytes
        if nid in resident:
            return
        nd = node_map[nid]
        if nid in in_slow:
            make_room(nd.size, cur_step, protect)
            instrs.append(("load", nid))
            resident.add(nid)
            used_bytes += nd.size
            return
        # Recompute evicted node (deps must be made resident first)
        assert not nd.is_input, f"Input {nid} unexpectedly missing from in_slow!"
        sub_protect = set(protect) | set(nd.deps)
        for d in nd.deps:
            ensure_resident(d, cur_step, sub_protect)
        make_room(nd.size, cur_step, sub_protect)
        instrs.append(("compute", nid))
        resident.add(nid)
        used_bytes += nd.size
        computed.add(nid)

    for step, nid in enumerate(order):
        n = node_map[nid]
        # Free dead nodes proactively before loading deps
        for r in list(resident):
            if r not in n.deps and next_use(r, step) >= 10**9:
                if node_map[r].is_output and r not in stored_outputs:
                    instrs.append(("store", r))
                    in_slow.add(r)
                    stored_outputs.add(r)
                instrs.append(("evict", r))
                resident.remove(r)
                used_bytes -= node_map[r].size

        protect = set(n.deps)
        for d in n.deps:
            ensure_resident(d, step, protect)
        make_room(n.size, step, protect)
        instrs.append(("compute", nid))
        resident.add(nid)
        used_bytes += n.size
        computed.add(nid)
        if n.is_output and nid not in stored_outputs and next_use(nid, step + 1) >= 10**9:
            instrs.append(("store", nid))
            in_slow.add(nid)
            stored_outputs.add(nid)

    # Ensure every output node is stored in HBM
    for n in nodes:
        if n.is_output and n.id not in stored_outputs:
            if n.id not in resident:
                ensure_resident(n.id, len(order), set())
            instrs.append(("store", n.id))
            in_slow.add(n.id)
            stored_outputs.add(n.id)

    case = FusionRematDAGCase(
        race_id="_CHECK",
        case_id="_REF",
        num_nodes=len(nodes),
        capacity=capacity,
        allow_recompute=True,
        max_instrs=1024,
        load_unit_cost=load_u,
        store_unit_cost=store_u,
        nodes=tuple(nodes),
    )
    ok, cost, err, stats = simulate_fusion_remat_dag(case, instrs)
    if not ok or cost is None:
        raise RuntimeError(f"Smart scheduler failed simulation: {err}")
    return instrs, cost, stats


def _pick_best_smart_schedule(
    nodes: list[FusionNodeSpec],
    capacity: int,
    load_u: int,
    store_u: int,
) -> tuple[list[tuple[str, int]], int, dict[str, Any]]:
    """Deterministic policy sweep (zero randomness) selecting lowest verified cost."""
    best: tuple[int, list[tuple[str, int]], dict[str, Any]] | None = None
    configs = [
        dict(remat_ratio=0.0, size_weight=0.0, pin_max_size=0),
        dict(remat_ratio=0.8, size_weight=0.0, pin_max_size=0),
        dict(remat_ratio=1.0, size_weight=0.0, pin_max_size=0),
        dict(remat_ratio=1.0, size_weight=0.5, pin_max_size=0),
        dict(remat_ratio=1.0, size_weight=0.5, pin_max_size=1),
        dict(remat_ratio=1.0, size_weight=1.0, pin_max_size=1),
        dict(remat_ratio=1.0, size_weight=0.25, pin_max_size=2),
        dict(remat_ratio=1.2, size_weight=0.5, pin_max_size=1),
    ]
    for cfg in configs:
        try:
            instrs, cost, stats = _schedule_smart_belady(nodes, capacity, load_u, store_u, **cfg)
        except RuntimeError:
            continue
        if len(instrs) > 900:
            continue
        if best is None or cost < best[0]:
            best = (cost, instrs, stats)
    if best is None:
        raise RuntimeError(f"No valid smart schedule found for cap={capacity}")
    return best[1], best[0], best[2]


# ---------------------------------------------------------------------------
# Family 1: ML130 v1 -- DiT / Diffusion Transformer Multi-Step Feature Reuse
# ---------------------------------------------------------------------------

def _build_dit_dag(
    num_steps: int,
    num_blocks: int,
) -> list[FusionNodeSpec]:
    """Build an exact multi-step DiT denoising DAG with invariant conditioning reuse.

    Node types & heterogeneous tensor sizes:
      - z_0: noisy initial latent input (size=4)
      - c_txt: text prompt conditioning embedding (size=3)
      - c_pos: sinusoidal timestep basis table (size=1)
      - w_cond[b]: per-block cross-attention K/V projection weights (size=2)
      - cond_kv[b]: INVARIANT cross-attention K/V branch computed ONCE from
        (c_txt, w_cond[b]) and reused across ALL T denoising steps (size=3, remat=4)
      - Per denoising step t in 0..T-1:
          - adaln[t]: compact AdaLN scale/shift/gate modulation vector (size=1, remat=1)
          - blk[t, b]: DiT transformer block consuming (prev, cond_kv[b], adaln[t]);
            for b==B-1 and t>=1, ALSO consumes downsampled cross-step feature
            summary `feat[t-1]` (exact feature reuse / U-ViT skip!) (size=4, remat=6)
          - feat[t]: pooled/cached step summary feature derived from blk[t, 0]
            for exact reuse at step t+1 (size=2, remat=2)
      - Outputs:
          - final denoised latent `blk[T-1, B-1]` (size=4, is_output=True)
          - final conditioning summary `cfg_out` depending on all `cond_kv[b]`
            (size=2, recompute=2, is_output=True) so every invariant branch is live
            to completion.
    """
    nodes: list[FusionNodeSpec] = []

    def add(deps: list[int], size: int, recompute_cost: int, *, is_input: bool = False, is_output: bool = False) -> int:
        nid = len(nodes)
        nodes.append(
            FusionNodeSpec(
                id=nid,
                deps=tuple(sorted(set(deps))),
                size=size,
                recompute_cost=recompute_cost,
                is_input=is_input,
                is_output=is_output,
            )
        )
        return nid

    z_0 = add([], size=4, recompute_cost=0, is_input=True)
    c_txt = add([], size=3, recompute_cost=0, is_input=True)
    c_pos = add([], size=1, recompute_cost=0, is_input=True)
    w_cond = [add([], size=2, recompute_cost=0, is_input=True) for _ in range(num_blocks)]

    # Invariant cross-attention K/V conditioning branches reused across ALL timesteps
    cond_kv = [add([c_txt, w_cond[b]], size=3, recompute_cost=4) for b in range(num_blocks)]

    prev_latent = z_0
    prev_feat: int | None = None
    last_blk = -1

    for t in range(num_steps):
        adaln_t = add([c_pos, c_txt], size=1, recompute_cost=1)
        cur = prev_latent
        step_feat = -1
        for b in range(num_blocks):
            is_last_node = (t == num_steps - 1 and b == num_blocks - 1)
            deps = [cur, cond_kv[b], adaln_t]
            if b == num_blocks - 1 and prev_feat is not None:
                deps.append(prev_feat)
            blk = add(deps, size=4, recompute_cost=6, is_output=is_last_node)
            if b == 0 and t < num_steps - 1:
                step_feat = add([blk, adaln_t], size=2, recompute_cost=2)
            cur = blk
            last_blk = blk
        prev_latent = last_blk
        prev_feat = step_feat

    # Final CFG invariant-branch summary output
    add(list(cond_kv), size=2, recompute_cost=2, is_output=True)
    return nodes


def _build_ml130() -> dict[str, Any]:
    load_u, store_u = 2, 2
    configs = [
        ("ML130-1", "INTERMEDIATE", "Tier 3", 3, 3, 15, "3-step DiT denoising (B=3 blocks, invariant cond_kv reuse, SRAM cap=15)."),
        ("ML130-2", "ADVANCED", "Tier 4", 4, 3, 16, "4-step DiT denoising (B=3 blocks, invariant cond_kv reuse, SRAM cap=16)."),
        ("ML130-3", "EXPERT", "Frontier", 5, 3, 16, "5-step DiT denoising (B=3 blocks, invariant cond_kv reuse, SRAM cap=16)."),
    ]
    cases_wrapped: list[dict[str, Any]] = []
    for cid, diff, tier, num_steps, num_blocks, cap, desc in configs:
        nodes = _build_dit_dag(num_steps, num_blocks)
        b_instrs, b_cost, b_stats = _schedule_naive_eager(nodes, cap, load_u, store_u)
        r_instrs, r_cost, r_stats = _pick_best_smart_schedule(nodes, cap, load_u, store_u)
        assert r_cost < b_cost, f"{cid}: ref {r_cost} >= base {b_cost}"
        lb_io = sum(n.size for n in nodes if n.is_input) * load_u + sum(n.size for n in nodes if n.is_output) * store_u
        assert r_cost > lb_io, f"{cid}: ref {r_cost} <= trivial IO floor {lb_io}"
        max_instrs = min(1024, max(len(b_instrs), len(r_instrs)) + 64)

        spec_data = {
            "verifier_family": "FusionRematDAG",
            "alg_block": "fusion_remat_dag",
            "num_nodes": len(nodes),
            "capacity": cap,
            "allow_recompute": True,
            "max_instrs": max_instrs,
            "load_unit_cost": load_u,
            "store_unit_cost": store_u,
            "nodes": [
                {
                    "id": n.id,
                    "deps": list(n.deps),
                    "size": n.size,
                    "recompute_cost": n.recompute_cost,
                    "is_input": n.is_input,
                    "is_output": n.is_output,
                }
                for n in nodes
            ],
        }
        # Negative fixture: drop final output store
        bad_instrs = list(r_instrs)
        for idx in range(len(bad_instrs) - 1, -1, -1):
            if bad_instrs[idx][0] == "store":
                bad_instrs.pop(idx)
                break
        fcase = FusionRematDAGCase(
            race_id="ML130",
            case_id=cid,
            num_nodes=len(nodes),
            capacity=cap,
            allow_recompute=True,
            max_instrs=max_instrs,
            load_unit_cost=load_u,
            store_unit_cost=store_u,
            nodes=tuple(nodes),
        )
        ok_bad, _, _, _ = simulate_fusion_remat_dag(fcase, bad_instrs)
        assert not ok_bad, f"{cid} negative fixture unexpectedly passed!"

        case_obj = {
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "incumbent_provenance": "project_reference",
            "baseline_cost": int(b_cost),
            "reference_cost": int(r_cost),
            "search_space_status": "open",
            "spec_data": spec_data,
            "shape": compute_executable_shape({"spec_data": spec_data}),
            "lifecycle_state": "draft",
            "headroom_status": "HEADROOM_UNKNOWN",
            "headroom_note": (
                f"{desc} Trivial unique input-load + output-store IO floor is {lb_io}. "
                f"Baseline eager-spill achieves {b_cost}; byte-aware Belady+remat reference achieves {r_cost} "
                f"(recompute_cost_sum={r_stats['recompute_cost_sum']}, gap_vs_floor={r_cost - lb_io}). "
                "Neither a universal Lean lower bound nor a proved global optimum has been established."
            ),
            "bot_eligible": False,
            "lower_bound": None,
            "lower_bound_status": "unknown",
            "lower_bound_theorem": None,
        }
        cases_wrapped.append({
            "case": case_obj,
            "baseline_sbean": _render_fusion_sbean("ML130", 1, cid, "none", cap, True, b_instrs),
            "reference_sbean": _render_fusion_sbean("ML130", 1, cid, "baseline", cap, True, r_instrs),
            "invalid_sbean": _render_fusion_sbean("ML130", 1, cid, "baseline", cap, True, bad_instrs),
            "invalid_reason": "Missing required output store(); incomplete denoising output must be rejected by Lean.",
        })

    return {
        "race_id": "ML130",
        "version": "v1",
        "spec_version": 1,
        "title": "DiT timestep feature-reuse and invariant conditioning DAG",
        "domain_key": "diffusion_multimodal",
        "impact_area": "faster_diffusion_inference",
        "checker_family": "FusionRematDAG",
        "lean_module": "RaceToZero.Families.FusionRematDAG",
        "lean_theorem": "RaceToZero.Families.FusionRematDAG.checkFusionRematDAG_sound",
        "alg_block": "fusion_remat_dag",
        "alg_submode": "default",
        "work_unit": "Weighted HBM IO + rematerialization cost",
        "contract_classification": "scheduling_abstraction",
        "contract_ref": "challenges/ml_frontier_gen3_portfolio.json#ML130",
        "summary": "Schedule exact multi-step DiT denoising graphs with invariant cross-attention conditioning reuse, compact AdaLN vectors, and cross-step summary skips under tight weighted SRAM caps.",
        "executable_scope_note": (
            "Discrete weighted-SRAM inference scheduling abstraction for multi-step Diffusion Transformer (DiT) "
            "denoising DAGs (T=3,4,5 timesteps; B=3 blocks; 24, 29, and 34 nodes; SRAM cap=15,16,16). "
            "Models invariant text cross-attention K/V branches (size 3, recompute cost 4) reused across ALL "
            "denoising steps, compact per-step AdaLN modulation tensors (size 1, recompute cost 1), full-latent "
            "DiT blocks (size 4, recompute cost 6), and cross-step summary skip features (size 2, recompute cost 2). "
            "Exact feature reuse only (zero approximation); requires_backward=false -- does not cover approximate "
            "Taylor/DeepCache error thresholds, backward training gradients, or GPU kernel latency."
        ),
        "scope_disclaimer": (
            "Discrete symbolic SRAM capacity, dependency residency, and weighted IO/recompute cost model for exact "
            "inference reuse only; does not cover approximate caching error bounds, training backward passes, or wall-clock latency."
        ),
        "equivalence_audit_note": (
            "Keyword and topology audit against all 242 open races (including all 23 FusionRematDAG races): zero prior "
            "diffusion or DiT races exist. Distinct from ML056 (single-pass multi-layer transformer), ML058 (uniform "
            "checkpointing), and ML086 (pipeline-parallel schedule): ML130 couples T-step sequential denoising with "
            "invariant cross-step conditioning fan-out and heterogeneous latent/cond_kv/adaln/summary sizes."
        ),
        "semantic_verifier_status": "implemented",
        "unproved_obligations": [
            "Approximate diffusion feature-caching error bounds (e.g., Taylor/DeepCache thresholds), floating-point math, and GPU latency are outside this exact reuse contract.",
        ],
        "cases": cases_wrapped,
    }


# ---------------------------------------------------------------------------
# Family 2: ML131 v1 -- Multimodal Vision-Audio-Text Fusion SRAM Scheduling
# ---------------------------------------------------------------------------

def _build_multimodal_fusion_dag(
    num_vis: int,
    num_aud: int,
    num_txt: int,
    num_dec: int,
) -> list[FusionNodeSpec]:
    """Build a heterogeneous vision-audio-text encoder/decoder fusion DAG.

    Sharp asymmetric tile widths compete inside one shared SRAM byte pool:
      - Vision patch-CNN / ViT tiles:      size=4, recompute_cost=5
      - Audio spectrogram / Conformer:     size=3, recompute_cost=4
      - Cross-modal alignment bridges:     size=2, recompute_cost=3
      - Text token / KV tiles:             size=1, recompute_cost=2
      - Interleaved cross-attn decoder:    size=3 (vis/aud stages), size=2 (txt stage)
    """
    nodes: list[FusionNodeSpec] = []

    def add(deps: list[int], size: int, recompute_cost: int, *, is_input: bool = False, is_output: bool = False) -> int:
        nid = len(nodes)
        nodes.append(
            FusionNodeSpec(
                id=nid,
                deps=tuple(sorted(set(deps))),
                size=size,
                recompute_cost=recompute_cost,
                is_input=is_input,
                is_output=is_output,
            )
        )
        return nid

    # Shared raw inputs (one compact weight/seed per modality + bridge)
    raw_v = add([], size=4, recompute_cost=0, is_input=True)
    raw_a = add([], size=3, recompute_cost=0, is_input=True)
    raw_t = add([], size=1, recompute_cost=0, is_input=True)
    w_v2t = add([], size=2, recompute_cost=0, is_input=True)
    w_a2t = add([], size=2, recompute_cost=0, is_input=True)

    # Heterogeneous encoder streams
    vis: list[int] = []
    prev = raw_v
    for _ in range(num_vis):
        prev = add([prev, raw_v], size=4, recompute_cost=5)
        vis.append(prev)

    aud: list[int] = []
    prev = raw_a
    for _ in range(num_aud):
        prev = add([prev, raw_a], size=3, recompute_cost=4)
        aud.append(prev)

    txt: list[int] = []
    prev = raw_t
    for _ in range(num_txt):
        prev = add([prev, raw_t], size=1, recompute_cost=2)
        txt.append(prev)

    # Cross-modal alignment bridge tokens (vision->text and audio->text)
    v_bridge = [add([vis[i], w_v2t], size=2, recompute_cost=3) for i in range(num_vis)]
    a_bridge = [add([aud[i], w_a2t], size=2, recompute_cost=3) for i in range(num_aud)]

    # Interleaved cross-attention fusion decoder stages attending across all 3 modalities
    prev_dec = txt[0]
    for lyr in range(num_dec):
        vi = lyr % num_vis
        ai = lyr % num_aud
        ti = lyr % num_txt
        ti_anchor = 0
        # Cross-attend to vision patch tile + aligned bridge + anchor vis[0]
        dv_deps = [prev_dec, vis[vi], v_bridge[vi]]
        dv = add(dv_deps, size=3, recompute_cost=5)
        # Cross-attend to audio frame tile + aligned bridge
        da_deps = [dv, aud[ai], a_bridge[ai]]
        da = add(da_deps, size=3, recompute_cost=4)
        # Text self-attention + anchor token txt[0]
        dt_deps = [da, txt[ti], txt[ti_anchor]]
        is_last = (lyr == num_dec - 1)
        prev_dec = add(dt_deps, size=2, recompute_cost=2, is_output=is_last)

    # Aligned modality summary outputs ensuring all 3 streams must complete cleanly
    add([vis[-1], v_bridge[0], w_v2t], size=2, recompute_cost=3, is_output=True)
    add([aud[-1], a_bridge[0], w_a2t], size=2, recompute_cost=3, is_output=True)
    return nodes


def _build_ml131() -> dict[str, Any]:
    load_u, store_u = 2, 2
    configs = [
        ("ML131-1", "INTERMEDIATE", "Tier 3", 2, 2, 3, 2, 14, "2 vis / 2 aud / 3 txt tiles, 2 interleaved cross-modal stages (SRAM cap=14)."),
        ("ML131-2", "ADVANCED", "Tier 4", 3, 2, 4, 3, 15, "3 vis / 2 aud / 4 txt tiles, 3 interleaved cross-modal stages (SRAM cap=15)."),
        ("ML131-3", "EXPERT", "Frontier", 3, 3, 5, 4, 16, "3 vis / 3 aud / 5 txt tiles, 4 interleaved cross-modal stages (SRAM cap=16)."),
    ]
    cases_wrapped: list[dict[str, Any]] = []
    for cid, diff, tier, nv, na, nt, nd, cap, desc in configs:
        nodes = _build_multimodal_fusion_dag(nv, na, nt, nd)
        b_instrs, b_cost, b_stats = _schedule_naive_eager(nodes, cap, load_u, store_u)
        r_instrs, r_cost, r_stats = _pick_best_smart_schedule(nodes, cap, load_u, store_u)
        assert r_cost < b_cost, f"{cid}: ref {r_cost} >= base {b_cost}"
        lb_io = sum(n.size for n in nodes if n.is_input) * load_u + sum(n.size for n in nodes if n.is_output) * store_u
        assert r_cost > lb_io, f"{cid}: ref {r_cost} <= trivial IO floor {lb_io}"
        max_instrs = min(1024, max(len(b_instrs), len(r_instrs)) + 64)

        spec_data = {
            "verifier_family": "FusionRematDAG",
            "alg_block": "fusion_remat_dag",
            "num_nodes": len(nodes),
            "capacity": cap,
            "allow_recompute": True,
            "max_instrs": max_instrs,
            "load_unit_cost": load_u,
            "store_unit_cost": store_u,
            "nodes": [
                {
                    "id": n.id,
                    "deps": list(n.deps),
                    "size": n.size,
                    "recompute_cost": n.recompute_cost,
                    "is_input": n.is_input,
                    "is_output": n.is_output,
                }
                for n in nodes
            ],
        }
        # Negative fixture: drop final output store
        bad_instrs = list(r_instrs)
        for idx in range(len(bad_instrs) - 1, -1, -1):
            if bad_instrs[idx][0] == "store":
                bad_instrs.pop(idx)
                break
        fcase = FusionRematDAGCase(
            race_id="ML131",
            case_id=cid,
            num_nodes=len(nodes),
            capacity=cap,
            allow_recompute=True,
            max_instrs=max_instrs,
            load_unit_cost=load_u,
            store_unit_cost=store_u,
            nodes=tuple(nodes),
        )
        ok_bad, _, _, _ = simulate_fusion_remat_dag(fcase, bad_instrs)
        assert not ok_bad, f"{cid} negative fixture unexpectedly passed!"

        case_obj = {
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "incumbent_provenance": "project_reference",
            "baseline_cost": int(b_cost),
            "reference_cost": int(r_cost),
            "search_space_status": "open",
            "spec_data": spec_data,
            "shape": compute_executable_shape({"spec_data": spec_data}),
            "lifecycle_state": "draft",
            "headroom_status": "HEADROOM_UNKNOWN",
            "headroom_note": (
                f"{desc} Trivial unique input-load + output-store IO floor is {lb_io}. "
                f"Baseline eager-spill achieves {b_cost}; byte-aware Belady+remat reference achieves {r_cost} "
                f"(recompute_cost_sum={r_stats['recompute_cost_sum']}, gap_vs_floor={r_cost - lb_io}). "
                "Neither a universal Lean lower bound nor a proved global optimum has been established."
            ),
            "bot_eligible": False,
            "lower_bound": None,
            "lower_bound_status": "unknown",
            "lower_bound_theorem": None,
        }
        cases_wrapped.append({
            "case": case_obj,
            "baseline_sbean": _render_fusion_sbean("ML131", 1, cid, "none", cap, True, b_instrs),
            "reference_sbean": _render_fusion_sbean("ML131", 1, cid, "baseline", cap, True, r_instrs),
            "invalid_sbean": _render_fusion_sbean("ML131", 1, cid, "baseline", cap, True, bad_instrs),
            "invalid_reason": "Missing required output store(); incomplete cross-modal output must be rejected by Lean.",
        })

    return {
        "race_id": "ML131",
        "version": "v1",
        "spec_version": 1,
        "title": "Multimodal vision-audio-text encoder/decoder fusion SRAM scheduling",
        "domain_key": "diffusion_multimodal",
        "impact_area": "faster_multimodal_prefill",
        "checker_family": "FusionRematDAG",
        "lean_module": "RaceToZero.Families.FusionRematDAG",
        "lean_theorem": "RaceToZero.Families.FusionRematDAG.checkFusionRematDAG_sound",
        "alg_block": "fusion_remat_dag",
        "alg_submode": "default",
        "work_unit": "Weighted HBM IO + rematerialization cost",
        "contract_classification": "scheduling_abstraction",
        "contract_ref": "challenges/ml_frontier_gen3_portfolio.json#ML131",
        "summary": "Schedule interleaved heterogeneous vision (size 4), audio (size 3), alignment-bridge (size 2), and text (size 1) encoder/decoder tiles under a single shared SRAM byte pool.",
        "executable_scope_note": (
            "Discrete weighted-SRAM prefill/inference scheduling abstraction for multimodal vision-audio-text "
            "encoder/decoder fusion DAGs (24, 30, and 36 nodes; SRAM byte caps 14, 15, and 16). "
            "Enforces sharp heterogeneous tile widths (vision patch tiles size=4/remat=5, audio frame tiles size=3/remat=4, "
            "cross-modal alignment bridges size=2/remat=3, text token tiles size=1/remat=2) inside ONE shared SRAM byte pool. "
            "Honesty upgrade: ml_frontier_gen3_portfolio.json originally tagged ML131 as unit-slot MemorySchedule, which cannot "
            "represent heterogeneous tensor widths; FusionRematDAG.lean enforces exact per-node byte widths and weighted HBM traffic. "
            "Requires storing the final fused decoder output plus vision/audio summary tokens. requires_backward=false -- does not "
            "cover backward training gradients, dynamic sequence lengths, or GPU kernel latency."
        ),
        "scope_disclaimer": (
            "Discrete symbolic weighted-SRAM capacity, cross-modal dependency order, and byte-weighted IO/recompute cost model "
            "for fixed-length multimodal prefill only; does not cover backward gradients, dynamic lengths, or wall-clock latency."
        ),
        "equivalence_audit_note": (
            "Keyword and topology audit against all 242 open races (all 23 FusionRematDAG + 42 MemorySchedule + 12 CoupledHierarchySchedule): "
            "zero prior multimodal vision-audio-text fusion races exist. Upgraded honestly from unit-slot MemorySchedule to FusionRematDAG "
            "to preserve exact heterogeneous tile widths (4:3:2:1) across modalities."
        ),
        "semantic_verifier_status": "implemented",
        "unproved_obligations": [
            "Dynamic sequence lengths, floating-point cross-attention numerics, backward training gradients, and hardware timing are outside this fixed-shape scheduling contract.",
        ],
        "cases": cases_wrapped,
    }


# ---------------------------------------------------------------------------
# Package emitter & real Lean 4.14.0 verifier
# ---------------------------------------------------------------------------

def build_all_families() -> list[dict[str, Any]]:
    return [
        _build_ml130(),
        _build_ml131(),
    ]


def _build_cases_doc(fam: dict[str, Any], gen_digest: str) -> dict[str, Any]:
    cases_list = [c["case"] for c in fam["cases"]]
    return {
        "schema_version": "rtz-challenge-cases-v1",
        "race_id": fam["race_id"],
        "version": fam["version"],
        "spec_version": fam["spec_version"],
        "activation_status": "review",
        "lifecycle_state": "draft",
        "checker_family": fam["checker_family"],
        "lean_module": fam["lean_module"],
        "lean_theorem": fam["lean_theorem"],
        "alg_block": fam["alg_block"],
        "alg_submode": fam["alg_submode"],
        "requires_backward": False,
        "contract_classification": fam["contract_classification"],
        "executable_scope_note": fam["executable_scope_note"],
        "scope_disclaimer": fam["scope_disclaimer"],
        "equivalence_audit_note": fam["equivalence_audit_note"],
        "ml_frontier": {
            "ml_id": fam["race_id"],
            "generation": "gen3_batch3",
            "domain_key": fam["domain_key"],
            "impact_area": fam["impact_area"],
            "generator_id": GENERATOR_ID,
            "generator_version": GENERATOR_VERSION,
            "generator_digest": gen_digest,
            "auto_activated": False,
        },
        "cases": cases_list,
        "headroom_status": "HEADROOM_UNKNOWN",
        "bot_eligible": False,
        "assignable_case_ids": [],
        "lower_bound": None,
        "lower_bound_status": "unknown",
    }


def _render_agent_txt(fam: dict[str, Any], gen_digest: str) -> str:
    rid = fam["race_id"]
    ver = fam["version"]
    lines = [
        f"RACE TO ZERO -- {rid} ({ver}): {fam['title']}",
        "",
        "status: review (staged draft, NOT yet in open_races.json)",
        f"checker_family: {fam['checker_family']}",
        f"lean_module: {fam['lean_module']}",
        f"lean_theorem: {fam['lean_theorem']}",
        f"alg_block: {fam['alg_block']}",
        f"work_unit: {fam['work_unit']}",
        f"contract_classification: {fam['contract_classification']}",
        f"executable_scope_note: {fam['executable_scope_note']}",
        f"spec_version: {fam['spec_version']}",
        "requires_backward: false",
        f"generator_digest: {gen_digest}",
        "",
        "FROZEN CASES:",
    ]
    for cw in fam["cases"]:
        c = cw["case"]
        lines.append(
            f"  - {c['case_id']} ({c['difficulty_tier']}): baseline={c['baseline_cost']}, "
            f"shipped_reference={c['reference_cost']} (0 pts)"
        )
    lines.extend([
        "",
        "SUBMISSION FORMAT:",
        f"  Submit a single Safe Bean v2 (#@kind alg, #@spec_version {fam['spec_version']}) file as candidate.sbean",
        "  Note: this package is staged (activation_status=review) and not yet in open_races.json.",
        f"  Local check: python3 -m checkers.bean.sbean check challenges/{rid}/{ver}/reference.sbean",
        f"  Lean replay: python3 -m checkers.replay --input challenges/{rid}/{ver}/reference.sbean",
        "",
        "Participation is unpaid. Points have no monetary value.",
        "",
    ])
    text = "\n".join(lines)
    _assert_pure_ascii(text, f"{rid}/agent.txt")
    return text


def _render_readme(fam: dict[str, Any]) -> str:
    rid = fam["race_id"]
    ver = fam["version"]
    cases_list = [c["case"] for c in fam["cases"]]
    base_tot = sum(int(c["baseline_cost"]) for c in cases_list)
    ref_tot = sum(int(c["reference_cost"]) for c in cases_list)
    lines = [
        f"# {rid} ({ver}) -- {fam['title']}",
        "",
        "> **Discover however you want. Submit in Safe Bean. Everyone can verify.**",
        "",
        f"- **Contract classification:** `{fam['contract_classification']}`",
        "- **Status:** `review` / `draft` (staged for maintainer review; NOT yet in `open_races.json`)",
        "- **Requires backward:** `false`",
        f"- **Executable scope:** {fam['executable_scope_note']}",
        f"- **Verifier theorem:** `{fam['lean_theorem']}` (pure core Lean 4.14.0, standard axioms only)",
        f"- **Equivalence audit:** {fam['equivalence_audit_note']}",
    ]
    if fam["scope_disclaimer"]:
        lines.append(f"- **Scope disclaimer:** {fam['scope_disclaimer']}")
    lines.extend([
        "",
        "## Frozen Executable Cases",
        "",
        f"| Case | Executable Shape | Baseline (`{fam['work_unit']}`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status |",
        "|---|---|---:|---:|---:|---|",
    ])
    for c in cases_list:
        shape_s = ", ".join(f"{k}={v}" for k, v in c["shape"].items())
        lines.append(
            f"| `{c['case_id']}` | `{shape_s}` | `{c['baseline_cost']}` | `{c['reference_cost']}` | `Unproved` | `HEADROOM_UNKNOWN` |"
        )
    lines.extend([
        f"| **Total** | | **`{base_tot}`** | **`{ref_tot}`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** |",
        "",
        "## Local Check & Replay",
        "",
        "```bash",
        f"python3 -m checkers.bean.sbean check challenges/{rid}/{ver}/reference.sbean",
        f"python3 -m checkers.replay --input challenges/{rid}/{ver}/reference.sbean",
        "```",
        "",
    ])
    text = "\n".join(lines)
    _assert_pure_ascii(text, f"{rid}/README.md")
    return text


def write_packages(families: list[dict[str, Any]], *, has_lean_evidence: bool = False) -> None:
    for fam in families:
        rid = fam["race_id"]
        ver = fam["version"]
        pkg_dir = REPO_ROOT / "challenges" / rid / ver
        (pkg_dir / "baselines").mkdir(parents=True, exist_ok=True)
        (pkg_dir / "examples").mkdir(parents=True, exist_ok=True)
        (pkg_dir / "tests").mkdir(parents=True, exist_ok=True)

        gen_digest = _sha256_json([c["case"]["spec_data"] for c in fam["cases"]])
        cases_doc = _build_cases_doc(fam, gen_digest)

        mat_lvl = 3 if has_lean_evidence else 1
        mat_lbl = "FORMALISED" if has_lean_evidence else "SPECIFIED"
        (pkg_dir / "challenge.toml").write_text(
            _render_challenge_toml(fam, maturity_level=mat_lvl, maturity_label=mat_lbl),
            encoding="utf-8",
        )
        _write_json(pkg_dir / "cases.json", cases_doc)
        (pkg_dir / "agent.txt").write_text(_render_agent_txt(fam, gen_digest), encoding="utf-8")
        (pkg_dir / "README.md").write_text(_render_readme(fam), encoding="utf-8")

        for cw in fam["cases"]:
            cid = cw["case"]["case_id"]
            for label in ("baseline_sbean", "reference_sbean", "invalid_sbean"):
                _assert_pure_ascii(cw[label], f"{cid}/{label}")
            (pkg_dir / "baselines" / f"baseline_{cid}.sbean").write_text(cw["baseline_sbean"], encoding="utf-8")
            (pkg_dir / "examples" / f"reference_{cid}.sbean").write_text(cw["reference_sbean"], encoding="utf-8")

        first = fam["cases"][0]
        (pkg_dir / "baseline.sbean").write_text(first["baseline_sbean"], encoding="utf-8")
        (pkg_dir / "reference.sbean").write_text(first["reference_sbean"], encoding="utf-8")
        (pkg_dir / "tests" / "invalid_case1.sbean").write_text(first["invalid_sbean"], encoding="utf-8")
        manifest = {
            "schema_version": "rtz-negative-tests-v1",
            "race_id": rid,
            "version": ver,
            "tests": [
                {
                    "id": f"{rid.lower()}_{ver}_invalid_case1",
                    "file": "tests/invalid_case1.sbean",
                    "case_id": first["case"]["case_id"],
                    "expected_valid": False,
                    "reason": first["invalid_reason"],
                }
            ],
        }
        _write_json(pkg_dir / "tests" / "manifest.json", manifest)


def _temp_open_entry(fam: dict[str, Any]) -> dict[str, Any]:
    cases_list = [c["case"] for c in fam["cases"]]
    ver = fam["version"]
    return {
        "race_id": fam["race_id"],
        "slug": f"{fam['race_id'].lower()}-{ver}",
        "version": ver,
        "spec_version": fam["spec_version"],
        "title": fam["title"],
        "source": "ml_frontier",
        "domain": "ml",
        "family": fam["domain_key"],
        "package_path": f"challenges/{fam['race_id']}/{ver}",
        "activation_status": "open",
        "production_clearance": "cleared_clean_room_apache2",
        "licence": "Apache-2.0",
        "requires_backward": False,
        "timing_only": False,
        "accepted_kinds": ["alg"],
        "direction": "minimize",
        "checker_family": fam["checker_family"],
        "lean_module": fam["lean_module"],
        "lean_theorem": fam["lean_theorem"],
        "alg_block": fam["alg_block"],
        "alg_submode": fam["alg_submode"],
        "work_unit": fam["work_unit"],
        "contract_classification": fam["contract_classification"],
        "executable_scope_note": fam["executable_scope_note"],
        "scope_disclaimer": fam["scope_disclaimer"],
        "cases": [
            {
                "case_id": c["case_id"],
                "baseline_cost": c["baseline_cost"],
                "reference_cost": c["reference_cost"],
                "search_space_status": "open",
                "spec_data": c["spec_data"],
                "shape": c["shape"],
            }
            for c in cases_list
        ],
    }


def verify_all_with_lean(families: list[dict[str, Any]], *, write_evidence: bool = False) -> dict[str, Any]:
    elan_bin = str(Path.home() / ".elan" / "bin")
    if elan_bin not in os.environ.get("PATH", ""):
        os.environ["PATH"] = elan_bin + os.pathsep + os.environ.get("PATH", "")

    from checkers import replay
    from checkers.bean import sbean
    from challenges.registry.validator import load_json_strict, validate_against_schema

    pkg_schema = load_json_strict(REPO_ROOT / "challenges" / "schemas" / "challenge-package.schema.json")
    open_doc = {
        "schema_version": "rtz-open-races-v1",
        "races": [_temp_open_entry(fam) for fam in families],
    }

    report: dict[str, Any] = {
        "families": {},
        "all_passed": True,
        "max_replay_s": 0.0,
        "max_child_rss_mb": 0.0,
    }
    with tempfile.TemporaryDirectory(prefix="rtz_ml_gen3_b3_") as td:
        tmp_open = Path(td) / "open_races.json"
        _write_json(tmp_open, open_doc)

        for fam in families:
            rid = fam["race_id"]
            ver = fam["version"]
            pkg_dir = REPO_ROOT / "challenges" / rid / ver
            if (pkg_dir / "challenge.toml").is_file():
                meta = tomllib.loads((pkg_dir / "challenge.toml").read_text(encoding="utf-8"))
                if meta.get("cost_metric", {}).get("unit") == "":
                    meta["cost_metric"]["unit"] = None
                if meta.get("verification", {}).get("lean_checker_module") == "":
                    meta["verification"]["lean_checker_module"] = None
                for k in ("reference_spec", "baseline_spec", "incumbent_ref", "contract_lean", "checker_lean", "tests_manifest"):
                    if meta.get("artifacts", {}).get(k) == "":
                        meta["artifacts"][k] = None
                validate_against_schema(meta, pkg_schema, path=f"{rid}/{ver}/challenge.toml")

            fam_rows: list[dict[str, Any]] = []
            verified_cases: list[dict[str, Any]] = []
            for cw in fam["cases"]:
                cid = cw["case"]["case_id"]
                row: dict[str, Any] = {"case_id": cid}
                for label, sbean_text in (("baseline", cw["baseline_sbean"]), ("reference", cw["reference_sbean"])):
                    t0 = time.monotonic()
                    rec = replay.verify_sbean_bytes(sbean_text.encode("utf-8"), open_races_path=tmp_open)
                    dt = round(time.monotonic() - t0, 3)
                    rss_mb = round(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024.0, 1)
                    report["max_replay_s"] = max(report["max_replay_s"], dt)
                    report["max_child_rss_mb"] = max(report["max_child_rss_mb"], rss_mb)
                    expected_cost = cw["case"][f"{label}_cost"]
                    axioms = sorted(rec.get("axioms") or rec.get("theorem_axioms") or [])
                    if not rec.get("accepted"):
                        report["all_passed"] = False
                        raise RuntimeError(f"{cid} {label} REJECTED by Lean: {rec}")
                    if rec.get("cost") != expected_cost:
                        report["all_passed"] = False
                        raise RuntimeError(f"{cid} {label} cost mismatch: {rec.get('cost')} != {expected_cost}")
                    if any(a not in STANDARD_AXIOMS for a in axioms):
                        report["all_passed"] = False
                        raise RuntimeError(f"{cid} {label} unexpected axioms: {axioms}")
                    row[label] = {
                        "accepted": True,
                        "cost": rec["cost"],
                        "replay_s": dt,
                        "peak_child_rss_mb": rss_mb,
                        "axioms": axioms,
                        "theorem": rec.get("lean_theorem") or fam["lean_theorem"],
                    }
                    print(
                        f"[PASS] {cid:10s} {label:9s} cost={rec['cost']:4d} time={dt:.3f}s rss={rss_mb:.1f}MB axioms={axioms}",
                        flush=True,
                    )
                verified_cases.append({
                    "case_id": cid,
                    "baseline_cost": row["baseline"]["cost"],
                    "baseline_replay_s": row["baseline"]["replay_s"],
                    "baseline_theorem": row["baseline"]["theorem"],
                    "baseline_axioms": row["baseline"]["axioms"],
                    "baseline_sbean_sha256": _sha256_text(cw["baseline_sbean"]),
                    "reference_cost": row["reference"]["cost"],
                    "reference_replay_s": row["reference"]["replay_s"],
                    "reference_theorem": row["reference"]["theorem"],
                    "reference_axioms": row["reference"]["axioms"],
                    "reference_sbean_sha256": _sha256_text(cw["reference_sbean"]),
                })
                fam_rows.append(row)

            first = fam["cases"][0]
            t0 = time.monotonic()
            inv_rejected = False
            inv_reason = ""
            try:
                rec_inv = replay.verify_sbean_bytes(first["invalid_sbean"].encode("utf-8"), open_races_path=tmp_open)
                dt_inv = round(time.monotonic() - t0, 3)
                if not rec_inv.get("accepted"):
                    inv_rejected = True
                    inv_reason = str(rec_inv.get("error") or rec_inv.get("rejection_category") or "rejected")
                else:
                    raise RuntimeError(f"{rid} {ver} negative fixture UNEXPECTEDLY ACCEPTED!")
            except sbean.SBeanError as exc:
                dt_inv = round(time.monotonic() - t0, 3)
                inv_rejected = True
                inv_reason = f"SBeanError: {exc}"
            rss_mb = round(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024.0, 1)
            report["max_replay_s"] = max(report["max_replay_s"], dt_inv)
            report["max_child_rss_mb"] = max(report["max_child_rss_mb"], rss_mb)
            print(
                f"[PASS] {rid + ' ' + ver:10s} negative  rejected={inv_rejected} time={dt_inv:.3f}s rss={rss_mb:.1f}MB ({inv_reason[:80]})",
                flush=True,
            )

            report["families"][f"{rid}/{ver}"] = {
                "checker_family": fam["checker_family"],
                "theorem": fam["lean_theorem"],
                "cases": fam_rows,
                "negative_rejected": inv_rejected,
                "negative_replay_s": dt_inv,
                "negative_reason": inv_reason,
            }

            if write_evidence:
                ev_doc = {
                    "schema_version": "rtz-challenge-evidence-v1",
                    "race_id": rid,
                    "version": ver,
                    "activation_status": "review",
                    "recorded_checks": {
                        "reference_executed_ok": True,
                        "baseline_executed_ok": True,
                        "proof_replayed_ok": True,
                        "axioms_clean": True,
                        "independent_readiness_reviewed": False,
                        "reproduction_receipts_verified": False,
                    },
                    "lean_verification": {
                        "lean_version": "4.14.0",
                        "module": fam["lean_module"],
                        "theorem": fam["lean_theorem"],
                        "axioms": list(STANDARD_AXIOMS),
                        "negative_fixture_rejected": True,
                        "negative_fixture_replay_s": dt_inv,
                        "negative_fixture_reason": inv_reason,
                        "negative_sbean_sha256": _sha256_text(first["invalid_sbean"]),
                        "verified_cases": verified_cases,
                    },
                }
                _write_json(pkg_dir / "evidence_record.json", ev_doc)
                (pkg_dir / "challenge.toml").write_text(
                    _render_challenge_toml(fam, maturity_level=3, maturity_label="FORMALISED"),
                    encoding="utf-8",
                )
    return report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Build & Lean-verify ML Frontier Gen III Batch 3.")
    parser.add_argument("--write", action="store_true", help="Write staged packages for ML130, ML131.")
    parser.add_argument("--verify-lean", action="store_true", help="Replay all baselines, references, and negatives in Lean 4.14.0.")
    parser.add_argument("--write-evidence", action="store_true", help="Write evidence_record.json and bump maturity_level=3 after Lean pass.")
    parser.add_argument("--report-json", type=Path, default=None, help="Optional path to dump full verification JSON report.")
    args = parser.parse_args(argv)

    families = build_all_families()
    if args.write:
        write_packages(families, has_lean_evidence=False)
        print("Wrote 2 staged packages (6 cases): ML130/v1, ML131/v1.", flush=True)

    if args.verify_lean:
        report = verify_all_with_lean(families, write_evidence=bool(args.write_evidence))
        if args.report_json is not None:
            _write_json(args.report_json, report)
        print(
            f"ALL PASSED: {report['all_passed']}, max_replay_s={report['max_replay_s']:.3f}s, "
            f"max_child_rss_mb={report['max_child_rss_mb']:.1f}MB",
            flush=True,
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
