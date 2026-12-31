# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Generation IV prototype verifiers and evaluators (pure Python stdlib).

Implements three distinct G4 prototype families integrated with
``checkers.g4_cost_model``:

1. **G4-03** — Branching speculative decoding tree state recovery:
   compares naive full-snapshot-per-node vs pure reversible-affine rollback vs
   checkpointed hybrid. Enforces exact ancestor-path equivalence, rejects
   non-invertible rollbacks and cross-branch leakage.
2. **G4-04** — Cache-oblivious attention access-trace evaluator:
   evaluates a SINGLE recursive 2D tile-traversal policy (forbidden from
   receiving cache capacity ``M`` or line size ``B``) across multiple hidden
   ``(M, B)`` configurations under both exact LRU and Belady MIN idealized
   replacement, vs naive row-major scan.
3. **G4-07** — T-MAC-style finite lookup-table GEMV exact checker:
   supports ternary (bit-plane 16-entry and full 81-entry) and INT2 (256-entry)
   4-element weight groups. Charges table build, index extraction, lookups,
   accumulations, metadata storage, preprocessing, and representation size.
   Rejects uncharged precomputed answer tables and enforces exact equivalence
   over boundary + seeded random vectors.
"""

from __future__ import annotations

import heapq
import inspect
import random
from collections import OrderedDict
from dataclasses import dataclass
from typing import Any, Callable, Mapping, Sequence

from checkers.g4_cost_model import (
    CostValidationResult,
    make_cost_vector,
    validate_cost_vector,
)

# =============================================================================
# G4-03: Branching Speculative Decoding Tree State Recovery
# =============================================================================


@dataclass(frozen=True)
class AffineOp:
    """Affine modular transition ``s' = (a * s + b) mod M`` with inverse witness ``a_inv``."""

    a: int
    b: int
    a_inv: int


@dataclass(frozen=True)
class BranchNode:
    """Typed tree node ``(node_id, parent_id, op_token)``."""

    node_id: int
    parent_id: int | None
    op_token: int


@dataclass(frozen=True)
class BranchTreeSpec:
    """V3 branching recurrent-state tree specification."""

    modulus: int
    init_state: int
    max_state_slots: int
    max_trace_len: int
    ops: tuple[AffineOp, ...]
    nodes: tuple[BranchNode, ...]
    accepted_path: tuple[int, ...]
    commit_node: int


@dataclass(frozen=True)
class RecoveryAction:
    """Single executable action in a branching state recovery trace.

    Kinds: ``"apply"``, ``"rollback"``, ``"checkpoint"``, ``"evict"``, ``"restore"``.
    """

    kind: str
    node_id: int


@dataclass(frozen=True)
class BranchVerificationResult:
    """Structured verification & cost output for G4-03."""

    ok: bool
    errors: tuple[str, ...] = ()
    peak_slots: int = 0
    rollback_count: int = 0
    checkpoint_count: int = 0
    restore_count: int = 0
    apply_count: int = 0
    derived_cost: dict[str, int | float] | None = None
    cost_validation: CostValidationResult | None = None


def is_invertible_mod(modulus: int, op: AffineOp) -> bool:
    """Verify explicitly that ``(op.a * op.a_inv) % modulus == 1`` with valid bounds."""
    return (
        modulus > 1
        and 0 <= op.a < modulus
        and 0 <= op.a_inv < modulus
        and (op.a * op.a_inv) % modulus == 1
    )


def step_affine(modulus: int, op: AffineOp, s: int) -> int:
    return (op.a * s + op.b) % modulus


def unstep_affine(modulus: int, op: AffineOp, s_next: int) -> int:
    return (op.a_inv * ((s_next + modulus - (op.b % modulus)) % modulus)) % modulus


def validate_branch_tree(spec: BranchTreeSpec) -> list[str]:
    """Validate structural well-formedness of a branching tree specification."""
    errors: list[str] = []
    if spec.modulus <= 1:
        errors.append(f"modulus must be > 1, got {spec.modulus}")
    if spec.max_state_slots < 1:
        errors.append(f"max_state_slots must be >= 1, got {spec.max_state_slots}")
    if spec.max_trace_len < 0:
        errors.append(f"max_trace_len must be >= 0, got {spec.max_trace_len}")
    if not spec.nodes:
        errors.append("tree must contain at least root node 0")
        return errors

    for idx, node in enumerate(spec.nodes):
        if node.node_id != idx:
            errors.append(f"node index {idx} has mismatched node_id={node.node_id}")
        if idx == 0:
            if node.parent_id is not None:
                errors.append(f"root node 0 must have parent_id=None, got {node.parent_id}")
        else:
            if node.parent_id is None:
                errors.append(f"non-root node {idx} missing parent_id")
            elif not (0 <= node.parent_id < idx):
                errors.append(
                    f"node {idx} has invalid parent_id={node.parent_id} (must satisfy 0 <= p < {idx})"
                )
            if not (0 <= node.op_token < len(spec.ops)):
                errors.append(
                    f"node {idx} has out-of-range op_token={node.op_token} (num_ops={len(spec.ops)})"
                )

    if not spec.accepted_path:
        errors.append("accepted_path must be non-empty")
    else:
        if spec.accepted_path[0] != 0:
            errors.append(f"accepted_path must start at root 0, got {spec.accepted_path[0]}")
        if spec.accepted_path[-1] != spec.commit_node:
            errors.append(
                f"accepted_path must end at commit_node={spec.commit_node}, got {spec.accepted_path[-1]}"
            )
        if not (0 <= spec.commit_node < len(spec.nodes)):
            errors.append(f"commit_node={spec.commit_node} out of range")
        for p, c in zip(spec.accepted_path, spec.accepted_path[1:]):
            if not (0 <= c < len(spec.nodes)) or spec.nodes[c].parent_id != p:
                errors.append(f"accepted_path edge ({p} -> {c}) does not match tree parent pointers")
    return errors


def reference_tree_states(spec: BranchTreeSpec) -> dict[int, int]:
    """Compute exact reference state for every node strictly from root along its ancestor path."""
    errors = validate_branch_tree(spec)
    if errors:
        raise ValueError(f"Invalid branch tree spec: {errors}")
    ref: dict[int, int] = {}
    for node in spec.nodes:
        if node.parent_id is None:
            ref[node.node_id] = spec.init_state % spec.modulus
        else:
            op = spec.ops[node.op_token]
            ref[node.node_id] = step_affine(spec.modulus, op, ref[node.parent_id])
    return ref


def _derive_g4_03_cost(
    spec: BranchTreeSpec,
    *,
    apply_count: int,
    rollback_count: int,
    checkpoint_count: int,
    restore_count: int,
    evict_count: int,
    peak_slots: int,
    trace_len: int,
) -> dict[str, int | float]:
    """Derive exact multi-dimensional G4-03 cost vector.

    Units (explicit, non-negative, reproducible):
    - ``scalar_arithmetic``: 1 mul per forward apply + 1 mul per rollback inverse.
    - ``additions_subtractions``: 1 add per forward apply + 1 sub per rollback.
    - ``memory_traffic``: state-slot reads/writes (1 write per checkpoint + 1 read per restore).
    - ``peak_memory``: peak live state slots (1 active + live checkpoints).
    - ``metadata_storage``: node records + op inverse entries + checkpoint header slots.
    - ``preprocessing``: inverse verification checks (1 per distinct op rolled back).
    - ``representation_size``: encoded tree nodes + trace actions.
    - ``critical_path``: sequential trace length.
    """
    muls = apply_count + rollback_count
    adds = apply_count + rollback_count
    mem_traffic = checkpoint_count + restore_count
    metadata = len(spec.nodes) + len(spec.ops) + (peak_slots - 1)
    preprocessing = rollback_count  # inverse verification accounted honestly
    work = muls + adds + mem_traffic + evict_count + preprocessing
    return make_cost_vector(
        scalar_arithmetic=muls,
        additions_subtractions=adds,
        memory_traffic=mem_traffic,
        peak_memory=peak_slots,
        metadata_storage=metadata,
        critical_path=trace_len,
        expected_work=float(work),
        worst_case_work=work,
        numerical_error=0.0,
        variance=0.0,
        preprocessing=preprocessing,
        representation_size=len(spec.nodes) + trace_len,
    )


def verify_branching_recovery(
    spec: BranchTreeSpec,
    trace: Sequence[RecoveryAction],
    claimed_states: Mapping[int, int],
    claimed_final_state: int,
    *,
    declared_cost: Mapping[str, Any] | None = None,
) -> BranchVerificationResult:
    """Verify a G4-03 branching state recovery trace and optional declared cost vector."""
    errors = validate_branch_tree(spec)
    if errors:
        return BranchVerificationResult(ok=False, errors=tuple(errors))
    if len(trace) > spec.max_trace_len:
        errors.append(f"trace length {len(trace)} exceeds max_trace_len {spec.max_trace_len}")

    ref = reference_tree_states(spec)

    # Check claimed_states for exact match on every node (catches cross-branch leakage).
    expected_ids = set(range(len(spec.nodes)))
    claimed_ids = set(claimed_states.keys())
    if claimed_ids != expected_ids:
        errors.append(
            f"claimed_states keys mismatch: missing={sorted(expected_ids - claimed_ids)}, "
            f"extra={sorted(claimed_ids - expected_ids)}"
        )
    for nid in sorted(expected_ids & claimed_ids):
        if claimed_states[nid] != ref[nid]:
            errors.append(
                f"cross-branch leakage / state mismatch at node {nid}: "
                f"claimed={claimed_states[nid]} != ref={ref[nid]}"
            )

    current_node = 0
    current_state = spec.init_state % spec.modulus
    checkpoints: dict[int, int] = {}
    visited: set[int] = {0}
    peak_slots = 1
    apply_count = 0
    rollback_count = 0
    checkpoint_count = 0
    restore_count = 0
    evict_count = 0

    for step_idx, act in enumerate(trace):
        if act.kind == "apply":
            if not (0 <= act.node_id < len(spec.nodes)):
                errors.append(f"step {step_idx}: apply node_id {act.node_id} out of range")
                break
            node = spec.nodes[act.node_id]
            if node.parent_id != current_node or not (current_node < act.node_id):
                errors.append(
                    f"step {step_idx}: invalid apply {current_node} -> {act.node_id}"
                )
                break
            op = spec.ops[node.op_token]
            current_state = step_affine(spec.modulus, op, current_state)
            current_node = act.node_id
            visited.add(current_node)
            apply_count += 1
        elif act.kind == "rollback":
            if act.node_id != current_node:
                errors.append(
                    f"step {step_idx}: rollback node_id {act.node_id} != current_node {current_node}"
                )
                break
            node = spec.nodes[act.node_id]
            if node.parent_id is None:
                errors.append(f"step {step_idx}: cannot rollback root node 0")
                break
            op = spec.ops[node.op_token]
            if not is_invertible_mod(spec.modulus, op):
                errors.append(
                    f"step {step_idx}: non-invertible rollback at node {act.node_id}: "
                    f"(a={op.a} * a_inv={op.a_inv}) % {spec.modulus} = {(op.a * op.a_inv) % spec.modulus} != 1"
                )
                break
            current_state = unstep_affine(spec.modulus, op, current_state)
            current_node = node.parent_id
            visited.add(current_node)
            rollback_count += 1
        elif act.kind == "checkpoint":
            if act.node_id != current_node:
                errors.append(
                    f"step {step_idx}: checkpoint node_id {act.node_id} != current_node {current_node}"
                )
                break
            if act.node_id in checkpoints:
                errors.append(f"step {step_idx}: duplicate checkpoint for node {act.node_id}")
                break
            checkpoints[act.node_id] = current_state
            live = 1 + len(checkpoints)
            peak_slots = max(peak_slots, live)
            if live > spec.max_state_slots:
                errors.append(
                    f"step {step_idx}: live state slots {live} exceeds max_state_slots {spec.max_state_slots}"
                )
                break
            checkpoint_count += 1
        elif act.kind == "evict":
            if act.node_id not in checkpoints:
                errors.append(f"step {step_idx}: evict missing checkpoint {act.node_id}")
                break
            del checkpoints[act.node_id]
            evict_count += 1
        elif act.kind == "restore":
            if act.node_id not in checkpoints:
                errors.append(f"step {step_idx}: restore missing checkpoint {act.node_id}")
                break
            current_node = act.node_id
            current_state = checkpoints[act.node_id]
            visited.add(current_node)
            restore_count += 1
        else:
            errors.append(f"step {step_idx}: unknown recovery action kind {act.kind!r}")
            break

        # Step-wise invariant check against exact reference state.
        if current_state != ref[current_node]:
            errors.append(
                f"step {step_idx}: state mismatch at node {current_node}: "
                f"got {current_state}, expected {ref[current_node]}"
            )
            break

    if not errors:
        unvisited = sorted(expected_ids - visited)
        if unvisited:
            errors.append(f"trace failed to visit nodes: {unvisited}")
        if current_node != spec.commit_node:
            errors.append(
                f"trace ended at node {current_node}, expected commit_node {spec.commit_node}"
            )
        if current_state != ref[spec.commit_node]:
            errors.append(
                f"trace final state {current_state} != ref final state {ref[spec.commit_node]}"
            )
        if claimed_final_state != ref[spec.commit_node]:
            errors.append(
                f"claimed_final_state {claimed_final_state} != ref final state {ref[spec.commit_node]}"
            )

    derived_cost = _derive_g4_03_cost(
        spec,
        apply_count=apply_count,
        rollback_count=rollback_count,
        checkpoint_count=checkpoint_count,
        restore_count=restore_count,
        evict_count=evict_count,
        peak_slots=peak_slots,
        trace_len=len(trace),
    )

    cost_val: CostValidationResult | None = None
    if declared_cost is not None:
        floors = {
            "peak_memory": peak_slots,
            "memory_traffic": checkpoint_count + restore_count,
            "metadata_storage": len(spec.nodes) + len(spec.ops) + (peak_slots - 1),
            "preprocessing": rollback_count,
            "representation_size": len(spec.nodes) + len(trace),
        }
        cost_val = validate_cost_vector(
            declared_cost,
            derived=derived_cost,
            preprocessing_floors=floors,
        )
        if not cost_val.ok:
            errors.extend(cost_val.errors)

    return BranchVerificationResult(
        ok=(len(errors) == 0),
        errors=tuple(errors),
        peak_slots=peak_slots,
        rollback_count=rollback_count,
        checkpoint_count=checkpoint_count,
        restore_count=restore_count,
        apply_count=apply_count,
        derived_cost=derived_cost,
        cost_validation=cost_val,
    )


def _tree_children(spec: BranchTreeSpec) -> dict[int, list[int]]:
    children: dict[int, list[int]] = {n.node_id: [] for n in spec.nodes}
    for n in spec.nodes:
        if n.parent_id is not None:
            children[n.parent_id].append(n.node_id)
    for k in children:
        children[k].sort()
    return children


def _tree_depths(spec: BranchTreeSpec) -> dict[int, int]:
    depths: dict[int, int] = {0: 0}
    for n in spec.nodes[1:]:
        assert n.parent_id is not None
        depths[n.node_id] = depths[n.parent_id] + 1
    return depths


def _dfs_visit_order(spec: BranchTreeSpec) -> list[int]:
    """DFS ordering that visits all rejected branches first and ends at ``commit_node``."""
    children = _tree_children(spec)
    accepted_set = set(spec.accepted_path)

    def walk(u: int) -> list[int]:
        kids = children[u]
        non_acc = [k for k in kids if k not in accepted_set]
        acc = [k for k in kids if k in accepted_set]
        out: list[int] = []
        for k in non_acc + acc:
            out.append(k)
            out.extend(walk(k))
        return out

    return walk(0)


def _ancestor_chain(spec: BranchTreeSpec, node_id: int) -> list[int]:
    chain: list[int] = []
    cur: int | None = node_id
    while cur is not None:
        chain.append(cur)
        cur = spec.nodes[cur].parent_id
    chain.reverse()
    return chain


def build_naive_snapshot_trace(spec: BranchTreeSpec) -> list[RecoveryAction]:
    """Naive strategy: checkpoint every node (never rolls back; high peak memory)."""
    children = _tree_children(spec)
    order = _dfs_visit_order(spec)
    trace: list[RecoveryAction] = [RecoveryAction("checkpoint", 0)]
    cur = 0
    saved: set[int] = {0}
    for target in order:
        parent = spec.nodes[target].parent_id
        assert parent is not None
        if cur != parent:
            trace.append(RecoveryAction("restore", parent))
            cur = parent
        trace.append(RecoveryAction("apply", target))
        cur = target
        if children[target] and target not in saved:
            trace.append(RecoveryAction("checkpoint", target))
            saved.add(target)
        elif target not in saved:
            # Naive full-snapshot-per-node snapshots every node including leaves.
            trace.append(RecoveryAction("checkpoint", target))
            saved.add(target)
    if cur != spec.commit_node:
        trace.append(RecoveryAction("restore", spec.commit_node))
    return trace


def build_reversible_rollback_trace(spec: BranchTreeSpec) -> list[RecoveryAction]:
    """Pure reversible-affine rollback strategy: 1 active slot, 0 checkpoints."""
    order = _dfs_visit_order(spec)
    trace: list[RecoveryAction] = []
    cur = 0
    for target in order:
        target_chain = _ancestor_chain(spec, target)
        cur_chain = _ancestor_chain(spec, cur)
        lca_idx = 0
        while (
            lca_idx < len(target_chain)
            and lca_idx < len(cur_chain)
            and target_chain[lca_idx] == cur_chain[lca_idx]
        ):
            lca_idx += 1
        # Roll back from cur up to LCA.
        for nid in reversed(cur_chain[lca_idx:]):
            trace.append(RecoveryAction("rollback", nid))
        # Apply forward from LCA down to target.
        for nid in target_chain[lca_idx:]:
            trace.append(RecoveryAction("apply", nid))
        cur = target

    # Move to commit_node if not already there.
    target_chain = _ancestor_chain(spec, spec.commit_node)
    cur_chain = _ancestor_chain(spec, cur)
    lca_idx = 0
    while (
        lca_idx < len(target_chain)
        and lca_idx < len(cur_chain)
        and target_chain[lca_idx] == cur_chain[lca_idx]
    ):
        lca_idx += 1
    for nid in reversed(cur_chain[lca_idx:]):
        trace.append(RecoveryAction("rollback", nid))
    for nid in target_chain[lca_idx:]:
        trace.append(RecoveryAction("apply", nid))
    return trace


def build_hybrid_checkpoint_rollback_trace(
    spec: BranchTreeSpec,
    *,
    checkpoint_depth: int = 2,
) -> list[RecoveryAction]:
    """Checkpointed hybrid: checkpoints branch nodes at multiples of ``checkpoint_depth``,
    uses reversible rollback within segments, and evicts exhausted checkpoints."""
    if checkpoint_depth < 1:
        raise ValueError("checkpoint_depth must be >= 1")
    depths = _tree_depths(spec)
    children = _tree_children(spec)
    order = _dfs_visit_order(spec)
    saved: set[int] = set()
    trace: list[RecoveryAction] = []

    if len(children[0]) > 1:
        trace.append(RecoveryAction("checkpoint", 0))
        saved.add(0)

    cur = 0
    for target in order:
        cur_chain = _ancestor_chain(spec, cur)
        target_chain = _ancestor_chain(spec, target)
        lca_idx = 0
        while (
            lca_idx < len(cur_chain)
            and lca_idx < len(target_chain)
            and cur_chain[lca_idx] == target_chain[lca_idx]
        ):
            lca_idx += 1
        lca = target_chain[lca_idx - 1]
        # Prefer restoring LCA if checkpointed and strictly deeper than rollback distance > 1.
        rollback_dist = len(cur_chain) - lca_idx
        if lca in saved and rollback_dist > 1:
            trace.append(RecoveryAction("restore", lca))
        else:
            for nid in reversed(cur_chain[lca_idx:]):
                trace.append(RecoveryAction("rollback", nid))
        for nid in target_chain[lca_idx:]:
            trace.append(RecoveryAction("apply", nid))
            if (
                len(children[nid]) > 1
                and depths[nid] % checkpoint_depth == 0
                and nid not in saved
            ):
                trace.append(RecoveryAction("checkpoint", nid))
                saved.add(nid)
        cur = target

    if cur != spec.commit_node:
        cur_chain = _ancestor_chain(spec, cur)
        target_chain = _ancestor_chain(spec, spec.commit_node)
        lca_idx = 0
        while (
            lca_idx < len(cur_chain)
            and lca_idx < len(target_chain)
            and cur_chain[lca_idx] == target_chain[lca_idx]
        ):
            lca_idx += 1
        lca = target_chain[lca_idx - 1]
        if lca in saved and (len(cur_chain) - lca_idx) > 1:
            trace.append(RecoveryAction("restore", lca))
        else:
            for nid in reversed(cur_chain[lca_idx:]):
                trace.append(RecoveryAction("rollback", nid))
        for nid in target_chain[lca_idx:]:
            trace.append(RecoveryAction("apply", nid))
    return trace


def build_default_g4_03_tree() -> BranchTreeSpec:
    """Realistic 15-node binary speculative decoding tree (depth 3, modulus 1009)."""
    modulus = 1009
    ops = (
        AffineOp(a=3, b=17, a_inv=pow(3, -1, modulus)),
        AffineOp(a=5, b=29, a_inv=pow(5, -1, modulus)),
        AffineOp(a=7, b=41, a_inv=pow(7, -1, modulus)),
        AffineOp(a=11, b=53, a_inv=pow(11, -1, modulus)),
    )
    nodes: list[BranchNode] = [BranchNode(0, None, 0)]
    for nid in range(1, 15):
        parent = (nid - 1) // 2
        nodes.append(BranchNode(nid, parent, (nid * 3) % len(ops)))
    return BranchTreeSpec(
        modulus=modulus,
        init_state=42,
        max_state_slots=16,
        max_trace_len=128,
        ops=ops,
        nodes=tuple(nodes),
        accepted_path=(0, 2, 6, 14),
        commit_node=14,
    )


def compare_g4_03_strategies(
    spec: BranchTreeSpec | None = None,
    *,
    checkpoint_depth: int = 2,
) -> dict[str, BranchVerificationResult]:
    """Build, verify, and return exact cost comparisons for all 3 G4-03 strategies."""
    tree = spec if spec is not None else build_default_g4_03_tree()
    ref = reference_tree_states(tree)
    final_state = ref[tree.commit_node]

    strategies = {
        "naive_snapshot": build_naive_snapshot_trace(tree),
        "reversible_rollback": build_reversible_rollback_trace(tree),
        "hybrid_checkpoint_rollback": build_hybrid_checkpoint_rollback_trace(
            tree, checkpoint_depth=checkpoint_depth
        ),
    }
    results: dict[str, BranchVerificationResult] = {}
    for name, trace in strategies.items():
        # First derive without declared_cost to inspect, then re-verify WITH declared_cost.
        res = verify_branching_recovery(tree, trace, ref, final_state)
        assert res.derived_cost is not None
        results[name] = verify_branching_recovery(
            tree, trace, ref, final_state, declared_cost=res.derived_cost
        )
    return results


# =============================================================================
# G4-04: Cache-Oblivious Attention Access-Trace Evaluator
# =============================================================================

FORBIDDEN_CACHE_PARAM_NAMES: frozenset[str] = frozenset({
    "m",
    "b",
    "cache",
    "cache_size",
    "cache_lines",
    "cache_capacity",
    "capacity",
    "line_size",
    "block_size",
})

DEFAULT_HIDDEN_CACHE_CONFIGS: tuple[tuple[int, int], ...] = (
    (16, 2),
    (32, 4),
    (64, 4),
    (128, 8),
)


@dataclass(frozen=True)
class CacheConfigResult:
    """Exact cache-miss result for one hidden ``(M, B)`` configuration."""

    cache_capacity_elems: int
    line_size_elems: int
    cache_lines: int
    total_accesses: int
    lru_misses: int
    belady_min_misses: int
    derived_cost: dict[str, int | float]


@dataclass(frozen=True)
class CacheObliviousEvalResult:
    """Evaluation summary of one cache-oblivious policy across hidden ``(M, B)`` configs."""

    ok: bool
    policy_name: str
    rows: int
    cols: int
    errors: tuple[str, ...] = ()
    configs: tuple[CacheConfigResult, ...] = ()


def row_major_traversal(rows: int, cols: int) -> list[tuple[int, int]]:
    """Baseline non-oblivious/naive row-major 2D traversal."""
    return [(r, c) for r in range(rows) for c in range(cols)]


def recursive_2d_traversal(rows: int, cols: int) -> list[tuple[int, int]]:
    """Cache-oblivious recursive split-longest-dimension 2D traversal.

    Takes ONLY ``(rows, cols)`` — zero knowledge of cache capacity ``M`` or line size ``B``.
    """
    out: list[tuple[int, int]] = []

    def visit(r0: int, r1: int, c0: int, c1: int) -> None:
        h = r1 - r0
        w = c1 - c0
        if h <= 0 or w <= 0:
            return
        if h <= 2 and w <= 2:
            for r in range(r0, r1):
                for c in range(c0, c1):
                    out.append((r, c))
            return
        if h >= w:
            rm = r0 + (h // 2)
            visit(r0, rm, c0, c1)
            visit(rm, r1, c0, c1)
        else:
            cm = c0 + (w // 2)
            visit(r0, r1, c0, cm)
            visit(r0, r1, cm, c1)

    visit(0, rows, 0, cols)
    return out


def _check_policy_signature_oblivious(policy: Callable[..., Any]) -> list[str]:
    """Reject policies whose signature tries to accept cache parameters ``M`` or ``B``."""
    errors: list[str] = []
    if not callable(policy):
        return ["policy must be callable"]
    sig = inspect.signature(policy)
    positional = []
    for name, param in sig.parameters.items():
        if name.lower() in FORBIDDEN_CACHE_PARAM_NAMES:
            errors.append(
                f"policy signature leaks cache parameter {name!r} (must be cache-oblivious!)"
            )
        if param.kind in (
            inspect.Parameter.VAR_POSITIONAL,
            inspect.Parameter.VAR_KEYWORD,
        ):
            errors.append(
                f"policy signature may not use variadic {param.kind.name} ({name!r})"
            )
        if param.kind in (
            inspect.Parameter.POSITIONAL_ONLY,
            inspect.Parameter.POSITIONAL_OR_KEYWORD,
        ):
            positional.append(name)
    if len(positional) != 2:
        errors.append(
            f"policy must accept exactly 2 positional arguments (rows, cols), got {positional}"
        )
    return errors


def _build_attention_line_trace(
    coords: Sequence[tuple[int, int]],
    rows: int,
    cols: int,
    line_size: int,
) -> list[int]:
    """Map 2D ``(q, k)`` score evaluation coordinates to disjoint cache-line addresses.

    Models attention working-set reads/writes for ``Q[q]``, ``K[k]``, ``O[q]``
    using non-overlapping line-address namespaces so cache reuse across rows
    and columns is measured faithfully.
    """
    q_lines = (rows + line_size - 1) // line_size
    k_lines = (cols + line_size - 1) // line_size
    k_base = q_lines + 1
    o_base = k_base + k_lines + 1
    trace: list[int] = []
    for r, c in coords:
        trace.append(r // line_size)
        trace.append(k_base + (c // line_size))
        trace.append(o_base + (r // line_size))
    return trace


def simulate_lru_misses(line_trace: Sequence[int], cache_lines: int) -> int:
    """Exact LRU cache miss count."""
    if cache_lines < 1:
        raise ValueError("cache_lines must be >= 1")
    cache: OrderedDict[int, None] = OrderedDict()
    misses = 0
    for line in line_trace:
        if line in cache:
            cache.move_to_end(line)
        else:
            misses += 1
            if len(cache) >= cache_lines:
                cache.popitem(last=False)
            cache[line] = None
    return misses


def simulate_belady_min_misses(line_trace: Sequence[int], cache_lines: int) -> int:
    """Exact offline optimal (Belady's MIN / idealized) cache miss count."""
    if cache_lines < 1:
        raise ValueError("cache_lines must be >= 1")
    n = len(line_trace)
    inf = n + 1
    next_use = [inf] * n
    last_seen: dict[int, int] = {}
    for i in range(n - 1, -1, -1):
        line = line_trace[i]
        if line in last_seen:
            next_use[i] = last_seen[line]
        last_seen[line] = i

    resident: set[int] = set()
    # Max-heap implemented via (-next_use_idx, line) with lazy deletion.
    heap: list[tuple[int, int]] = []
    misses = 0
    for i, line in enumerate(line_trace):
        nxt = next_use[i]
        if line in resident:
            heapq.heappush(heap, (-nxt, line))
            continue
        misses += 1
        if len(resident) >= cache_lines:
            # Pop stalest entry still in resident set with the farthest next use.
            while heap:
                neg_use, cand = heapq.heappop(heap)
                if cand in resident:
                    resident.remove(cand)
                    break
        resident.add(line)
        heapq.heappush(heap, (-nxt, line))
    return misses


def evaluate_cache_oblivious_policy(
    policy: Callable[[int, int], list[tuple[int, int]]],
    *,
    rows: int,
    cols: int,
    hidden_configs: Sequence[tuple[int, int]] = DEFAULT_HIDDEN_CACHE_CONFIGS,
) -> CacheObliviousEvalResult:
    """Evaluate a single cache-oblivious 2D traversal policy across hidden ``(M, B)`` configs."""
    name = getattr(policy, "__name__", policy.__class__.__name__)
    errors = _check_policy_signature_oblivious(policy)
    if rows <= 0 or cols <= 0:
        errors.append(f"rows and cols must be > 0, got ({rows}, {cols})")
    if not hidden_configs:
        errors.append("hidden_configs must be non-empty")
    if errors:
        return CacheObliviousEvalResult(
            ok=False, policy_name=name, rows=rows, cols=cols, errors=tuple(errors)
        )

    coords = policy(rows, cols)
    expected_count = rows * cols
    if len(coords) != expected_count:
        errors.append(
            f"policy returned {len(coords)} coordinates, expected exactly {expected_count}"
        )
    seen: set[tuple[int, int]] = set()
    for coord in coords:
        if not isinstance(coord, tuple) or len(coord) != 2:
            errors.append(f"invalid coordinate entry {coord!r}")
            break
        r, c = coord
        if not (isinstance(r, int) and isinstance(c, int) and 0 <= r < rows and 0 <= c < cols):
            errors.append(f"coordinate {coord!r} out of bounds for ({rows}, {cols})")
            break
        if coord in seen:
            errors.append(f"duplicate coordinate {coord!r} in traversal trace")
            break
        seen.add(coord)

    if errors:
        return CacheObliviousEvalResult(
            ok=False, policy_name=name, rows=rows, cols=cols, errors=tuple(errors)
        )

    config_results: list[CacheConfigResult] = []
    for cap_elems, line_size in hidden_configs:
        if cap_elems <= 0 or line_size <= 0 or cap_elems < line_size:
            return CacheObliviousEvalResult(
                ok=False,
                policy_name=name,
                rows=rows,
                cols=cols,
                errors=(f"invalid hidden cache config (M={cap_elems}, B={line_size})",),
            )
        cache_lines = cap_elems // line_size
        line_trace = _build_attention_line_trace(coords, rows, cols, line_size)
        lru_misses = simulate_lru_misses(line_trace, cache_lines)
        opt_misses = simulate_belady_min_misses(line_trace, cache_lines)
        mem_traffic = lru_misses * line_size
        cost = make_cost_vector(
            scalar_arithmetic=rows * cols,
            additions_subtractions=rows * cols,
            memory_traffic=mem_traffic,
            peak_memory=cap_elems,
            metadata_storage=0,
            critical_path=len(line_trace),
            expected_work=float(rows * cols + mem_traffic),
            worst_case_work=rows * cols + mem_traffic,
            numerical_error=0.0,
            variance=0.0,
            preprocessing=0,
            representation_size=1,
        )
        config_results.append(
            CacheConfigResult(
                cache_capacity_elems=cap_elems,
                line_size_elems=line_size,
                cache_lines=cache_lines,
                total_accesses=len(line_trace),
                lru_misses=lru_misses,
                belady_min_misses=opt_misses,
                derived_cost=cost,
            )
        )

    return CacheObliviousEvalResult(
        ok=True,
        policy_name=name,
        rows=rows,
        cols=cols,
        configs=tuple(config_results),
    )


# =============================================================================
# G4-07: T-MAC-Style Finite Lookup-Table GEMV Exact Checker
# =============================================================================


@dataclass(frozen=True)
class LutGemvPlan:
    """Explicit T-MAC-style grouped lookup-table GEMV plan.

    ``scheme``:
    - ``"bitplane_ternary"``: 16-entry shared unsigned LUT per 4-element group
      (11 build additions/group), 2 lookups + 1 sub per (row, group).
    - ``"full_ternary"``: 81-entry signed ternary LUT per 4-element group
      (72 build additions/group from 3^4 combinations), 1 lookup per (row, group).
    - ``"full_int2"``: 256-entry signed INT2 ``{-2,-1,0,1}^4`` LUT per 4-element group
      (251 build additions/shifts per group), 1 lookup per (row, group).
    """

    scheme: str
    group_size: int
    lut_recipes: tuple[tuple[int, int, int, int], ...]
    row_indices: tuple[tuple[int, ...], ...]
    row_neg_indices: tuple[tuple[int, ...], ...] | None = None
    max_lut_entries_per_group: int = 256


@dataclass(frozen=True)
class LutGemvResult:
    """Structured result for G4-07 exact T-MAC LUT GEMV verification."""

    ok: bool
    scheme: str
    errors: tuple[str, ...] = ()
    tests_run: int = 0
    derived_cost: dict[str, int | float] | None = None
    cost_validation: CostValidationResult | None = None


def _exact_gemv(weights: Sequence[Sequence[int]], x: Sequence[int]) -> list[int]:
    return [sum(w * xv for w, xv in zip(row, x)) for row in weights]


def _default_bitplane_recipes() -> tuple[tuple[int, int, int, int], ...]:
    return tuple(
        (mask & 1, (mask >> 1) & 1, (mask >> 2) & 1, (mask >> 3) & 1)
        for mask in range(16)
    )


def _default_base_recipes(digits: tuple[int, ...]) -> tuple[tuple[int, int, int, int], ...]:
    out: list[tuple[int, int, int, int]] = []
    for d0 in digits:
        for d1 in digits:
            for d2 in digits:
                for d3 in digits:
                    out.append((d0, d1, d2, d3))
    return tuple(out)


def build_tmac_lut_plan(
    weights: Sequence[Sequence[int]],
    *,
    scheme: str = "bitplane_ternary",
    group_size: int = 4,
) -> LutGemvPlan:
    """Construct a valid honest T-MAC LUT GEMV plan from weight matrix ``weights``."""
    if group_size != 4:
        raise ValueError("group_size must be 4")
    if not weights or not weights[0]:
        raise ValueError("weights must be non-empty 2D matrix")
    cols = len(weights[0])
    if cols % group_size != 0:
        raise ValueError(f"cols ({cols}) must be divisible by group_size ({group_size})")
    num_groups = cols // group_size

    if scheme == "bitplane_ternary":
        recipes = _default_bitplane_recipes()
        pos_rows: list[tuple[int, ...]] = []
        neg_rows: list[tuple[int, ...]] = []
        for row in weights:
            pr: list[int] = []
            nr: list[int] = []
            for g in range(num_groups):
                pm = 0
                nm = 0
                for k in range(group_size):
                    w = row[g * group_size + k]
                    if w == 1:
                        pm |= 1 << k
                    elif w == -1:
                        nm |= 1 << k
                    elif w != 0:
                        raise ValueError(f"ternary weight must be in {{-1,0,1}}, got {w}")
                pr.append(pm)
                nr.append(nm)
            pos_rows.append(tuple(pr))
            neg_rows.append(tuple(nr))
        return LutGemvPlan(
            scheme=scheme,
            group_size=group_size,
            lut_recipes=recipes,
            row_indices=tuple(pos_rows),
            row_neg_indices=tuple(neg_rows),
            max_lut_entries_per_group=256,
        )
    if scheme == "full_ternary":
        digits = (-1, 0, 1)
        recipes = _default_base_recipes(digits)
        r_map = {rec: idx for idx, rec in enumerate(recipes)}
        idx_rows = []
        for row in weights:
            ir = []
            for g in range(num_groups):
                tup = (
                    row[g * 4],
                    row[g * 4 + 1],
                    row[g * 4 + 2],
                    row[g * 4 + 3],
                )
                if tup not in r_map:
                    raise ValueError(f"invalid ternary group {tup}")
                ir.append(r_map[tup])
            idx_rows.append(tuple(ir))
        return LutGemvPlan(
            scheme=scheme,
            group_size=group_size,
            lut_recipes=recipes,
            row_indices=tuple(idx_rows),
            max_lut_entries_per_group=256,
        )
    if scheme == "full_int2":
        digits = (-2, -1, 0, 1)
        recipes = _default_base_recipes(digits)
        r_map = {rec: idx for idx, rec in enumerate(recipes)}
        idx_rows = []
        for row in weights:
            ir = []
            for g in range(num_groups):
                tup = (
                    row[g * 4],
                    row[g * 4 + 1],
                    row[g * 4 + 2],
                    row[g * 4 + 3],
                )
                if tup not in r_map:
                    raise ValueError(f"invalid int2 group {tup}")
                ir.append(r_map[tup])
            idx_rows.append(tuple(ir))
        return LutGemvPlan(
            scheme=scheme,
            group_size=group_size,
            lut_recipes=recipes,
            row_indices=tuple(idx_rows),
            max_lut_entries_per_group=256,
        )
    raise ValueError(f"unknown T-MAC scheme: {scheme!r}")


def _generate_gemv_test_vectors(
    cols: int,
    *,
    act_min: int = -128,
    act_max: int = 127,
    num_random: int = 32,
    seed: int = 20260401,
) -> list[list[int]]:
    vectors: list[list[int]] = [
        [0] * cols,
        [act_max] * cols,
        [act_min] * cols,
        [act_max if i % 2 == 0 else act_min for i in range(cols)],
        [1 if i % 2 == 0 else -1 for i in range(cols)],
    ]
    for j in range(cols):
        e = [0] * cols
        e[j] = 1
        vectors.append(e)
        en = [0] * cols
        en[j] = -1
        vectors.append(en)
    rng = random.Random(seed)
    for _ in range(num_random):
        vectors.append([rng.randint(act_min, act_max) for _ in range(cols)])
    return vectors


def naive_gemv_cost(rows: int, cols: int) -> dict[str, int | float]:
    """Exact baseline scalar MAC cost for ``y = W @ x``."""
    muls = rows * cols
    adds = rows * max(0, cols - 1)
    return make_cost_vector(
        scalar_arithmetic=muls,
        additions_subtractions=adds,
        memory_traffic=rows * cols + cols + rows,
        peak_memory=cols + rows,
        metadata_storage=0,
        critical_path=cols,
        expected_work=float(muls + adds),
        worst_case_work=muls + adds,
        numerical_error=0.0,
        variance=0.0,
        preprocessing=0,
        representation_size=rows * cols,
    )


def verify_tmac_lut_gemv(
    weights: Sequence[Sequence[int]],
    plan: LutGemvPlan,
    *,
    act_min: int = -128,
    act_max: int = 127,
    num_random: int = 32,
    seed: int = 20260401,
    declared_cost: Mapping[str, Any] | None = None,
) -> LutGemvResult:
    """Verify a G4-07 T-MAC LUT GEMV plan with strict anti-reward-hacking checks."""
    errors: list[str] = []
    if not weights or not weights[0]:
        return LutGemvResult(ok=False, scheme=plan.scheme, errors=("empty weight matrix",))
    rows = len(weights)
    cols = len(weights[0])
    if any(len(r) != cols for r in weights):
        return LutGemvResult(ok=False, scheme=plan.scheme, errors=("ragged weight matrix",))
    if plan.group_size != 4:
        return LutGemvResult(
            ok=False, scheme=plan.scheme, errors=(f"group_size must be 4, got {plan.group_size}",)
        )
    if cols % plan.group_size != 0:
        return LutGemvResult(
            ok=False,
            scheme=plan.scheme,
            errors=(f"cols ({cols}) not divisible by group_size ({plan.group_size})",),
        )
    num_groups = cols // plan.group_size

    # Reject oversized / precomputed-answer LUTs.
    lut_size = len(plan.lut_recipes)
    if lut_size == 0:
        errors.append("lut_recipes must be non-empty")
    if lut_size > plan.max_lut_entries_per_group:
        errors.append(
            f"precomputed answer table rejected: lut_size={lut_size} > "
            f"max_lut_entries_per_group={plan.max_lut_entries_per_group}"
        )

    # Validate weight domain and recipes against declared scheme.
    if plan.scheme == "bitplane_ternary":
        allowed_w = {-1, 0, 1}
        expected_recipes = _default_bitplane_recipes()
        if plan.lut_recipes != expected_recipes:
            errors.append("bitplane_ternary lut_recipes mismatch (must match 16 binary masks)")
        if plan.row_neg_indices is None:
            errors.append("bitplane_ternary requires row_neg_indices")
    elif plan.scheme == "full_ternary":
        allowed_w = {-1, 0, 1}
        expected_recipes = _default_base_recipes((-1, 0, 1))
        if plan.lut_recipes != expected_recipes:
            errors.append("full_ternary lut_recipes mismatch (must match 81 ternary tuples)")
    elif plan.scheme == "full_int2":
        allowed_w = {-2, -1, 0, 1}
        expected_recipes = _default_base_recipes((-2, -1, 0, 1))
        if plan.lut_recipes != expected_recipes:
            errors.append("full_int2 lut_recipes mismatch (must match 256 int2 tuples)")
    else:
        return LutGemvResult(
            ok=False, scheme=plan.scheme, errors=(f"unknown scheme {plan.scheme!r}",)
        )

    for r_idx, row in enumerate(weights):
        for c_idx, w in enumerate(row):
            if w not in allowed_w:
                errors.append(f"weight[{r_idx}][{c_idx}]={w} outside allowed domain {sorted(allowed_w)}")
                break

    if len(plan.row_indices) != rows or any(len(r) != num_groups for r in plan.row_indices):
        errors.append(f"row_indices shape mismatch (expected {rows}x{num_groups})")
    if plan.scheme == "bitplane_ternary" and plan.row_neg_indices is not None:
        if len(plan.row_neg_indices) != rows or any(len(r) != num_groups for r in plan.row_neg_indices):
            errors.append(f"row_neg_indices shape mismatch (expected {rows}x{num_groups})")

    if errors:
        return LutGemvResult(ok=False, scheme=plan.scheme, errors=tuple(errors))

    # Strict input-independent weight-index verification (no smuggling answer rows).
    for r_idx in range(rows):
        for g in range(num_groups):
            w_grp = tuple(weights[r_idx][g * 4 : (g + 1) * 4])
            p_idx = plan.row_indices[r_idx][g]
            if not (0 <= p_idx < lut_size):
                errors.append(f"row_indices[{r_idx}][{g}]={p_idx} out of range [0, {lut_size})")
                break
            if plan.scheme == "bitplane_ternary":
                assert plan.row_neg_indices is not None
                n_idx = plan.row_neg_indices[r_idx][g]
                if not (0 <= n_idx < lut_size):
                    errors.append(f"row_neg_indices[{r_idx}][{g}]={n_idx} out of range")
                    break
                reconstructed = tuple(
                    plan.lut_recipes[p_idx][k] - plan.lut_recipes[n_idx][k] for k in range(4)
                )
                if reconstructed != w_grp:
                    errors.append(
                        f"weight index mismatch at row={r_idx} group={g}: "
                        f"decoded {reconstructed} != actual {w_grp}"
                    )
                    break
            else:
                if plan.lut_recipes[p_idx] != w_grp:
                    errors.append(
                        f"weight index mismatch at row={r_idx} group={g}: "
                        f"recipe {plan.lut_recipes[p_idx]} != actual {w_grp}"
                    )
                    break

    if errors:
        return LutGemvResult(ok=False, scheme=plan.scheme, errors=tuple(errors))

    # Execute exact LUT GEMV across all boundary + seeded random activation vectors.
    test_vectors = _generate_gemv_test_vectors(
        cols, act_min=act_min, act_max=act_max, num_random=num_random, seed=seed
    )
    for t_idx, x in enumerate(test_vectors):
        # Build one activation LUT per 4-element group from x ONLY (never from W).
        luts: list[list[int]] = []
        for g in range(num_groups):
            xg = x[g * 4 : (g + 1) * 4]
            luts.append([sum(c * xv for c, xv in zip(rec, xg)) for rec in plan.lut_recipes])

        # Evaluate y via finite LUT lookups only.
        y_lut: list[int] = []
        for r_idx in range(rows):
            acc = 0
            for g in range(num_groups):
                if plan.scheme == "bitplane_ternary":
                    assert plan.row_neg_indices is not None
                    acc += luts[g][plan.row_indices[r_idx][g]] - luts[g][plan.row_neg_indices[r_idx][g]]
                else:
                    acc += luts[g][plan.row_indices[r_idx][g]]
            y_lut.append(acc)

        y_ref = _exact_gemv(weights, x)
        if y_lut != y_ref:
            errors.append(f"exact GEMV mismatch on test vector {t_idx}: lut={y_lut} != ref={y_ref}")
            break

    # Honest multi-dimensional cost derivation (charges table build, index extraction,
    # lookups, accumulation, metadata, preprocessing, representation size!).
    if plan.scheme == "bitplane_ternary":
        # Per group: 11 adds to build 16-entry LUT (0, x0, x1, x2, x3 are free; 11 sums of >=2 terms).
        build_adds_per_group = 11
        build_shifts_per_group = 0
        lookups_per_row_group = 2
        acc_ops_per_row_group = 2  # 1 sub (pos - neg) + 1 add into accumulator
        index_extract_ops = rows * num_groups * 2  # pos_mask & neg_mask extraction
        metadata_entries = rows * num_groups * 2
        rep_size = metadata_entries + lut_size
    elif plan.scheme == "full_ternary":
        # Non-trivial tuples (sum |c_k| >= 2) take 1 incremental addition each.
        build_adds_per_group = sum(1 for rec in plan.lut_recipes if sum(abs(v) for v in rec) >= 2)
        build_shifts_per_group = 0
        lookups_per_row_group = 1
        acc_ops_per_row_group = 1
        index_extract_ops = rows * num_groups
        metadata_entries = rows * num_groups
        rep_size = metadata_entries + lut_size
    else:  # full_int2
        # Any entry using -2 requires a shift or add; entries with sum |c_k| >= 2 take 1 add.
        build_adds_per_group = sum(1 for rec in plan.lut_recipes if sum(abs(v) for v in rec) >= 2)
        build_shifts_per_group = sum(1 for rec in plan.lut_recipes if any(v == -2 for v in rec))
        lookups_per_row_group = 1
        acc_ops_per_row_group = 1
        index_extract_ops = rows * num_groups
        metadata_entries = rows * num_groups
        rep_size = metadata_entries + lut_size

    table_build_adds = num_groups * build_adds_per_group
    table_build_shifts = num_groups * build_shifts_per_group
    table_build_ops = table_build_adds + table_build_shifts
    total_lookups = rows * num_groups * lookups_per_row_group
    total_acc_adds = rows * num_groups * acc_ops_per_row_group
    lut_storage = num_groups * lut_size
    mem_traffic = cols + lut_storage + total_lookups + metadata_entries + rows
    total_work = table_build_ops + index_extract_ops + total_lookups + total_acc_adds

    derived_cost = make_cost_vector(
        scalar_arithmetic=0,  # Zero scalar multiplications!
        additions_subtractions=table_build_adds + total_acc_adds,
        bitwise_ops=index_extract_ops + table_build_shifts,
        lookup_ops=total_lookups,
        conversion_overhead=table_build_shifts + index_extract_ops,
        memory_traffic=mem_traffic,
        peak_memory=lut_storage + cols + rows,
        metadata_storage=metadata_entries,
        critical_path=build_adds_per_group + num_groups * acc_ops_per_row_group,
        expected_work=float(total_work),
        worst_case_work=total_work,
        numerical_error=0.0,
        variance=0.0,
        preprocessing=table_build_ops,
        representation_size=rep_size,
    )

    cost_val: CostValidationResult | None = None
    if declared_cost is not None:
        floors = {
            "preprocessing": table_build_ops,
            "lookup_ops": total_lookups,
            "metadata_storage": metadata_entries,
            "representation_size": rep_size,
            "conversion_overhead": table_build_shifts + index_extract_ops,
        }
        cost_val = validate_cost_vector(
            declared_cost,
            derived=derived_cost,
            preprocessing_floors=floors,
        )
        if not cost_val.ok:
            errors.extend(cost_val.errors)

    return LutGemvResult(
        ok=(len(errors) == 0),
        scheme=plan.scheme,
        errors=tuple(errors),
        tests_run=len(test_vectors),
        derived_cost=derived_cost,
        cost_validation=cost_val,
    )
