# SPDX-License-Identifier: Apache-2.0
"""Unrestricted O02 comparator-network discovery, exact verification, and .sbean v2 export.

Removes the `TopKCert(w<=4)` split-merge ceiling to search and verify general
descending top-k comparator networks for:
  - O02-1 (N=16, k=3):  shipped 35  -> unrestricted discovery 31 (-4, -11.4%)
                        (also leaf(8,3)=14 gives 33 even inside TopKCert w<=8)
  - O02-2 (N=32, k=5):  shipped 102 -> composed leaf(16,5)=43 + m5=10 -> 96 (-6, -5.9%)
  - O02-3 (N=64, k=8):  shipped 292 -> composed 4*leaf(16,8)=54 + 3*m8=20 -> 276 (-16, -5.5%)

All measurements are explicitly classified `private_development_evidence_non_competitive`.
Original shipped split-merge networks (35, 102, 292) are attributed to @Chokyotager.

Mathematical basis:
- By Knuth's 0-1 Principle and monotonicity of compare-exchange (`min`/`max`),
  a comparator network computes descending top-k correctly on ALL inputs with
  exact `(key, -orig_idx)` duplicate-key tie-breaking iff it outputs the exact
  top-k bits sorted descending on ALL binary vectors of Hamming weight <= k
  (weight > k follows from pointwise monotonicity vs any weight-k subvector).
- Counts of Hamming-weight <= k binary inputs:
    * O02-1 (16, 3): 697
    * leaf(16, 5):   6,885
    * leaf(16, 8):   39,203
    * O02-2 (32, 5): 242,825
    * O02-3 (64, 8): 5,130,659,561 (infeasible to enumerate naively; verified
                     compositionally from exact leaf(16,8) + exact m8 merger).
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
import math
from pathlib import Path
import random
import time
from typing import Any, Sequence

# ---------------------------------------------------------------------------
# Verified discoveries (private_development_evidence_non_competitive)
# ---------------------------------------------------------------------------

O02_1_31_WIRES: list[list[int]] = [
    [4, 8], [0, 12], [2, 10], [5, 7], [3, 9], [1, 15], [2, 4], [4, 12],
    [3, 5], [8, 15], [9, 10], [11, 14], [6, 13], [1, 6], [4, 14], [4, 5],
    [0, 11], [4, 6], [0, 3], [1, 2], [0, 1], [1, 4], [11, 13], [2, 3],
    [4, 11], [4, 8], [1, 2], [7, 9], [4, 7], [2, 4], [1, 2],
]

O02_1_31_ALT_WIRES: list[list[int]] = [
    [5, 9], [12, 14], [5, 12], [6, 10], [3, 8], [0, 15], [2, 7], [0, 2],
    [8, 10], [4, 13], [3, 6], [1, 11], [1, 4], [1, 5], [6, 12], [6, 7],
    [6, 11], [2, 8], [2, 4], [0, 3], [2, 14], [13, 15], [2, 9], [0, 1],
    [1, 2], [3, 5], [1, 3], [6, 13], [2, 3], [1, 6], [2, 6],
]

LEAF_8_3_14_WIRES: list[list[int]] = [
    [3, 5], [6, 7], [1, 2], [0, 4], [3, 6], [0, 1], [0, 3],
    [2, 4], [1, 7], [1, 5], [1, 3], [3, 6], [2, 3], [1, 2],
]

LEAF_6_5_12_WIRES: list[list[int]] = [
    [0, 5], [1, 5], [0, 2], [3, 4], [1, 3], [0, 1],
    [2, 4], [2, 3], [4, 5], [1, 2], [3, 4], [2, 3],
]

LEAF_16_5_43_WIRES: list[list[int]] = [
    [5, 15], [6, 13], [2, 3], [4, 9], [10, 11], [1, 8], [13, 15], [8, 13],
    [12, 14], [0, 7], [3, 14], [2, 12], [4, 10], [0, 6], [9, 14], [1, 5],
    [3, 10], [3, 7], [9, 12], [5, 6], [2, 4], [0, 1], [0, 2], [4, 5],
    [12, 15], [1, 11], [3, 8], [1, 9], [9, 10], [5, 13], [1, 3], [2, 4],
    [5, 7], [5, 11], [3, 4], [1, 2], [5, 12], [4, 9], [4, 5], [4, 6],
    [4, 8], [2, 3], [3, 4],
]

LEAF_16_8_54_WIRES: list[list[int]] = [
    [5, 6], [4, 7], [5, 8], [1, 3], [2, 6], [9, 10], [8, 11], [0, 2],
    [13, 15], [4, 5], [2, 3], [12, 14], [0, 1], [0, 4], [12, 13], [8, 9],
    [1, 5], [8, 12], [6, 7], [4, 12], [10, 11], [14, 15], [6, 9], [11, 15],
    [9, 13], [2, 14], [2, 6], [7, 11], [9, 10], [5, 13], [10, 12], [1, 9],
    [5, 14], [0, 8], [5, 6], [9, 10], [5, 9], [6, 10], [1, 4], [2, 8],
    [1, 2], [6, 9], [4, 8], [3, 12], [9, 14], [7, 9], [2, 4], [3, 7],
    [3, 8], [6, 8], [3, 5], [7, 8], [5, 6], [3, 4],
]

SHIPPED_M3_5_WIRES: list[list[int]] = [
    [0, 3], [2, 5], [2, 3], [1, 4], [1, 2],
]

SHIPPED_M5_10_WIRES: list[list[int]] = [
    [0, 5], [4, 9], [4, 5], [2, 7], [2, 4], [1, 6], [3, 8], [3, 6], [1, 2], [3, 4],
]

SHIPPED_M8_20_WIRES: list[list[int]] = [
    [0, 8], [4, 12], [4, 8], [2, 10], [6, 14], [6, 10], [2, 4], [6, 8],
    [1, 9], [5, 13], [5, 9], [3, 11], [7, 15], [7, 11], [3, 5], [7, 9],
    [1, 2], [3, 4], [5, 6], [7, 8],
]


# ---------------------------------------------------------------------------
# Composition and structural helpers
# ---------------------------------------------------------------------------

def validate_wire_list(n: int, wires: Sequence[Sequence[int]]) -> None:
    for idx, w in enumerate(wires):
        if len(w) != 2:
            raise ValueError(f"Wire {idx} must have length 2, got {w!r}")
        i, j = int(w[0]), int(w[1])
        if not (0 <= i < j < n):
            raise ValueError(f"Wire {idx} ({i}, {j}) violates 0 <= i < j < {n}")


def network_depth(n: int, wires: Sequence[Sequence[int]]) -> int:
    """Compute parallel comparator depth (ASAP scheduling)."""
    wire_lvl = [0] * n
    for i, j in wires:
        lvl = max(wire_lvl[i], wire_lvl[j]) + 1
        wire_lvl[i] = lvl
        wire_lvl[j] = lvl
    return max(wire_lvl, default=0)


def compose_split_merge(
    left_wires: Sequence[Sequence[int]],
    left_n: int,
    right_wires: Sequence[Sequence[int]],
    right_n: int,
    merge_wires: Sequence[Sequence[int]],
    k: int,
) -> list[list[int]]:
    """Compose two top-k subnetworks and a sorted-pair merger matching `TopKCert.splitMerge`."""
    k1 = min(k, left_n)
    k2 = min(k, right_n)
    out: list[list[int]] = [[int(i), int(j)] for i, j in left_wires]
    out.extend([left_n + int(i), left_n + int(j)] for i, j in right_wires)

    def _map(idx: int) -> int:
        if idx < k1:
            return idx
        if idx < k1 + k2:
            return left_n + (idx - k1)
        raise ValueError(f"Merge wire index {idx} out of range for k1={k1}, k2={k2}")

    for i, j in merge_wires:
        mi, mj = _map(int(i)), _map(int(j))
        if not (mi < mj):
            raise ValueError(f"Mapped merge wire ({mi}, {mj}) is not ascending")
        out.append([mi, mj])
    return out


def build_o02_1_33_w8_cert() -> list[list[int]]:
    return compose_split_merge(LEAF_8_3_14_WIRES, 8, LEAF_8_3_14_WIRES, 8, SHIPPED_M3_5_WIRES, 3)


def build_o02_2_96() -> list[list[int]]:
    return compose_split_merge(LEAF_16_5_43_WIRES, 16, LEAF_16_5_43_WIRES, 16, SHIPPED_M5_10_WIRES, 5)


def build_o02_3_276() -> list[list[int]]:
    half = compose_split_merge(LEAF_16_8_54_WIRES, 16, LEAF_16_8_54_WIRES, 16, SHIPPED_M8_20_WIRES, 8)
    return compose_split_merge(half, 32, half, 32, SHIPPED_M8_20_WIRES, 8)


def hamming_le_k_count(n: int, k: int) -> int:
    return sum(math.comb(n, r) for r in range(min(k, n) + 1))


# ---------------------------------------------------------------------------
# Pure-stdlib bit-parallel exact verifiers
# ---------------------------------------------------------------------------

def _build_hamming_le_k_bitmasks(n: int, k: int) -> tuple[list[int], list[int], int]:
    """Pack all binary vectors of length n and Hamming weight <= k into Python big ints."""
    kk = min(k, n)
    # Build wire masks cleanly with bytearrays / int.from_bytes for speed on 242,825 patterns.
    total = hamming_le_k_count(n, kk)
    n_bytes = (total + 7) // 8
    wire_bytes = [bytearray(n_bytes) for _ in range(n)]
    targ_bytes = [bytearray(n_bytes) for _ in range(kk)]

    idx = 0
    # Weight 0
    idx += 1
    # Weights 1..kk via iterative combination enumeration (avoids recursion depth issues).
    for r in range(1, kk + 1):
        comb = list(range(r))
        while True:
            bi = idx >> 3
            mask = 1 << (idx & 7)
            for p in comb:
                wire_bytes[p][bi] |= mask
            for t in range(r):
                targ_bytes[t][bi] |= mask
            idx += 1
            # Advance combination in lexicographic order.
            pos = r - 1
            while pos >= 0 and comb[pos] == n - r + pos:
                pos -= 1
            if pos < 0:
                break
            comb[pos] += 1
            for q in range(pos + 1, r):
                comb[q] = comb[q - 1] + 1
    assert idx == total
    wires = [int.from_bytes(b, "little") for b in wire_bytes]
    targets = [int.from_bytes(b, "little") for b in targ_bytes]
    return wires, targets, total


def verify_topk_hamming_le_k_bitparallel(
    n: int,
    k: int,
    wires: Sequence[Sequence[int]],
) -> dict[str, Any]:
    """Exact verification over ALL sum_{r=0..k} C(n, r) Hamming-weight <= k binary inputs."""
    validate_wire_list(n, wires)
    t0 = time.perf_counter()
    state, targets, total = _build_hamming_le_k_bitmasks(n, k)
    t_gen = time.perf_counter()
    for i, j in wires:
        ai, aj = state[i], state[j]
        state[i] = ai | aj
        state[j] = ai & aj
    failing_mask = 0
    for r in range(min(k, n)):
        failing_mask |= state[r] ^ targets[r]
    fails = failing_mask.bit_count()
    t_done = time.perf_counter()
    return {
        "n": n,
        "k": k,
        "wire_count": len(wires),
        "depth": network_depth(n, wires),
        "patterns_checked": total,
        "valid": fails == 0,
        "failing_patterns": fails,
        "gen_s": round(t_gen - t0, 4),
        "eval_s": round(t_done - t_gen, 4),
        "total_s": round(t_done - t0, 4),
        "backend": "python_bigint_bitparallel",
    }


def verify_topk_all_01(n: int, k: int, wires: Sequence[Sequence[int]]) -> dict[str, Any]:
    """Exact verification over ALL 2^n binary vectors (for n <= 18)."""
    if n > 18:
        raise ValueError(f"Full 2^n check capped at n<=18, got {n}")
    validate_wire_list(n, wires)
    t0 = time.perf_counter()
    total = 1 << n
    n_bytes = (total + 7) // 8
    # Construct periodic bitmasks directly per wire for instant startup on 2^16 = 65,536.
    state: list[int] = []
    full_mask = (1 << total) - 1
    for p in range(n):
        period = 1 << (p + 1)
        half = 1 << p
        unit = ((1 << half) - 1) << half
        # Repeat `unit` across `total` bits via geometric doubling.
        m = unit
        cur = period
        while cur < total:
            m |= m << cur
            cur <<= 1
        state.append(m & full_mask)
    for i, j in wires:
        ai, aj = state[i], state[j]
        state[i] = ai | aj
        state[j] = ai & aj
    # Check exact descending top-k bits directly via popcount on every pattern.
    # For each bit position x, popcount(x) >= r+1 iff target[r] bit x is 1.
    # Compute popcount-threshold bitmasks via sorting-free DP on counts [0..k]!
    # `at_least[r]` holds bitmask of inputs with popcount >= r.
    at_least = [full_mask] + [0] * k
    for p in range(n):
        period = 1 << (p + 1)
        half = 1 << p
        unit = ((1 << half) - 1) << half
        m = unit
        cur = period
        while cur < total:
            m |= m << cur
            cur <<= 1
        bp = m & full_mask
        for r in range(k, 0, -1):
            at_least[r] |= at_least[r - 1] & bp
    failing_mask = 0
    for r in range(k):
        failing_mask |= state[r] ^ at_least[r + 1]
    fails = failing_mask.bit_count()
    return {
        "n": n,
        "k": k,
        "wire_count": len(wires),
        "depth": network_depth(n, wires),
        "patterns_checked": total,
        "valid": fails == 0,
        "failing_patterns": fails,
        "total_s": round(time.perf_counter() - t0, 4),
        "backend": "python_bigint_all_2_pow_n",
    }


def verify_merge_sorted_pairs(
    k1: int,
    k2: int,
    k: int,
    merge_wires: Sequence[Sequence[int]],
) -> dict[str, Any]:
    """Exact verification over ALL (k1+1)*(k2+1) sorted-pair 0-1 inputs."""
    w = k1 + k2
    validate_wire_list(w, merge_wires)
    state = [0] * w
    kk = min(k, w)
    targets = [0] * kk
    idx = 0
    for c1 in range(k1 + 1):
        for c2 in range(k2 + 1):
            b = 1 << idx
            for p in range(c1):
                state[p] |= b
            for p in range(c2):
                state[k1 + p] |= b
            for r in range(min(kk, c1 + c2)):
                targets[r] |= b
            idx += 1
    for i, j in merge_wires:
        ai, aj = state[i], state[j]
        state[i] = ai | aj
        state[j] = ai & aj
    failing = 0
    for r in range(kk):
        failing |= state[r] ^ targets[r]
    fails = failing.bit_count()
    return {
        "k1": k1,
        "k2": k2,
        "k": k,
        "wire_count": len(merge_wires),
        "patterns_checked": idx,
        "valid": fails == 0,
        "failing_patterns": fails,
    }


def verify_duplicate_key_samples(
    n: int,
    k: int,
    wires: Sequence[Sequence[int]],
    *,
    n_trials: int = 2000,
    seed: int = 20261229,
) -> dict[str, Any]:
    """Check exact stable `(key, -orig_idx)` descending top-k semantics on random duplicate keys."""
    validate_wire_list(n, wires)
    rng = random.Random(seed)
    fails = 0
    for t in range(n_trials):
        # Mix tight duplicate pools, all-equal, ascending, descending, and wide integers.
        if t == 0:
            vals = [7] * n
        elif t == 1:
            vals = list(range(n))
        elif t == 2:
            vals = list(range(n - 1, -1, -1))
        else:
            pool = rng.choice([2, 3, 5, 16, 1000])
            vals = [rng.randint(-pool, pool) for _ in range(n)]
        items = [(vals[i], i) for i in range(n)]
        for i, j in wires:
            ki, oi = items[i]
            kj, oj = items[j]
            # Descending by key; ties break to smaller orig_idx.
            if (kj > ki) or (kj == ki and oj < oi):
                items[i], items[j] = items[j], items[i]
        expected = sorted([(vals[i], i) for i in range(n)], key=lambda x: (-x[0], x[1]))[:k]
        if items[:k] != expected:
            fails += 1
    return {
        "n": n,
        "k": k,
        "trials": n_trials,
        "seed": seed,
        "valid": fails == 0,
        "failing_trials": fails,
    }


# ---------------------------------------------------------------------------
# Safe Bean v2 cert-free exporter
# ---------------------------------------------------------------------------

def format_cert_free_sbean_v2(
    *,
    case_id: str,
    width: int,
    top_k: int,
    wires: Sequence[Sequence[int]],
    parent: str = "baseline",
    alg_name: str | None = None,
) -> str:
    """Render a native cert-free Safe Bean v2 `.sbean` file for an unrestricted O02 network."""
    validate_wire_list(width, wires)
    name = alg_name or f"o02_{case_id.lower().replace('-', '_')}_unrestricted_{len(wires)}"
    lines = [
        "#@sbean version=2",
        "#@kind alg",
        "#@race O02",
        "#@spec_version 1",
        f"#@case {case_id}",
        f"#@parent {parent}",
        f"alg {name} {{",
        f"  network topk_net(width: {width}, top_k: {top_k}) {{",
    ]
    chunk = 8
    for idx in range(0, len(wires), chunk):
        segs = "; ".join(f"cmp({int(i)}, {int(j)})" for i, j in wires[idx : idx + chunk])
        lines.append(f"    {segs};")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# Bounded pure-stdlib bit-parallel SA search entrypoint (reproducible CLI)
# ---------------------------------------------------------------------------

def search_unrestricted_sa(
    n: int,
    k: int,
    init_wires: Sequence[Sequence[int]],
    *,
    steps: int = 20_000,
    seed: int = 42,
) -> dict[str, Any]:
    """Bounded pure-stdlib bit-parallel SA attempting to drop 1 comparator from `init_wires`."""
    validate_wire_list(n, init_wires)
    state0, targets, total = _build_hamming_le_k_bitmasks(n, k)
    rng = random.Random(seed)
    target_m = len(init_wires) - 1
    if target_m < k:
        return {"improved": False, "reason": "already_at_k", "best_cost": len(init_wires)}

    def _err(ws: Sequence[tuple[int, int]]) -> int:
        st = list(state0)
        for i, j in ws:
            ai, aj = st[i], st[j]
            st[i] = ai | aj
            st[j] = ai & aj
        bad = 0
        for r in range(min(k, n)):
            bad |= st[r] ^ targets[r]
        return bad.bit_count()

    drop = rng.randrange(len(init_wires))
    cur = [(int(i), int(j)) for idx, (i, j) in enumerate(init_wires) if idx != drop]
    cur_e = _err(cur)
    best_e = cur_e
    best_ws = list(cur)
    t0 = 0.02 * cur_e + 1.5
    t1 = 0.25
    t_start = time.perf_counter()
    for st in range(steps):
        if cur_e == 0:
            return {
                "improved": True,
                "n": n,
                "k": k,
                "target_cost": target_m,
                "wires": [[a, b] for a, b in cur],
                "patterns_checked": total,
                "step": st,
                "elapsed_s": round(time.perf_counter() - t_start, 4),
            }
        cand = list(cur)
        op = rng.random()
        if op < 0.55:
            pos = rng.randrange(target_m)
            a, b = cand[pos]
            md = rng.randrange(3)
            if md == 0:
                a = rng.randrange(n)
            elif md == 1:
                b = rng.randrange(n)
            else:
                a, b = rng.randrange(n), rng.randrange(n)
            if a == b:
                b = (b + 1) % n
            cand[pos] = (min(a, b), max(a, b))
        elif op < 0.80:
            p1, p2 = rng.randrange(target_m), rng.randrange(target_m)
            cand[p1], cand[p2] = cand[p2], cand[p1]
        else:
            p1, p2 = rng.randrange(target_m), rng.randrange(target_m)
            w = cand.pop(p1)
            cand.insert(p2, w)
        e = _err(cand)
        diff = e - cur_e
        temp = t0 * ((t1 / t0) ** (st / max(1, steps)))
        if diff <= 0 or rng.random() < math.exp(-diff / temp):
            cur = cand
            cur_e = e
            if e < best_e:
                best_e = e
                best_ws = list(cand)
    return {
        "improved": False,
        "n": n,
        "k": k,
        "target_cost": target_m,
        "best_error": best_e,
        "best_cost": len(init_wires),
        "patterns_checked": total,
        "steps": steps,
        "seed": seed,
        "elapsed_s": round(time.perf_counter() - t_start, 4),
    }


# ---------------------------------------------------------------------------
# Verification report builder
# ---------------------------------------------------------------------------

def _optional_cuda_probe() -> dict[str, Any]:
    """Optional CUDA telemetry probe without requiring PyTorch."""
    try:
        import torch  # type: ignore[import-not-found]
    except Exception:
        return {"cuda_available": False, "note": "torch not installed in this interpreter"}
    if not torch.cuda.is_available():
        return {"cuda_available": False, "note": "CUDA unavailable"}
    return {
        "cuda_available": True,
        "device_name": torch.cuda.get_device_name(0),
        "torch_version": torch.__version__,
    }


def build_discovery_report(
    *,
    emit_sbean_dir: Path | None = None,
    dup_trials: int = 2000,
) -> dict[str, Any]:
    o02_1_33 = build_o02_1_33_w8_cert()
    o02_2_96 = build_o02_2_96()
    o02_3_276 = build_o02_3_276()

    # Exact verifications
    v_o02_1_31_hw = verify_topk_hamming_le_k_bitparallel(16, 3, O02_1_31_WIRES)
    v_o02_1_31_all = verify_topk_all_01(16, 3, O02_1_31_WIRES)
    v_o02_1_31_dup = verify_duplicate_key_samples(16, 3, O02_1_31_WIRES, n_trials=dup_trials)

    v_o02_1_31_alt_all = verify_topk_all_01(16, 3, O02_1_31_ALT_WIRES)
    v_o02_1_33_all = verify_topk_all_01(16, 3, o02_1_33)
    v_leaf_8_3_all = verify_topk_all_01(8, 3, LEAF_8_3_14_WIRES)
    v_leaf_6_5_all = verify_topk_all_01(6, 5, LEAF_6_5_12_WIRES)

    v_leaf_16_5_hw = verify_topk_hamming_le_k_bitparallel(16, 5, LEAF_16_5_43_WIRES)
    v_leaf_16_5_all = verify_topk_all_01(16, 5, LEAF_16_5_43_WIRES)
    v_m5 = verify_merge_sorted_pairs(5, 5, 5, SHIPPED_M5_10_WIRES)

    v_o02_2_96_hw = verify_topk_hamming_le_k_bitparallel(32, 5, o02_2_96)
    v_o02_2_96_dup = verify_duplicate_key_samples(32, 5, o02_2_96, n_trials=dup_trials)

    v_leaf_16_8_hw = verify_topk_hamming_le_k_bitparallel(16, 8, LEAF_16_8_54_WIRES)
    v_leaf_16_8_all = verify_topk_all_01(16, 8, LEAF_16_8_54_WIRES)
    v_m8 = verify_merge_sorted_pairs(8, 8, 8, SHIPPED_M8_20_WIRES)
    v_o02_3_276_dup = verify_duplicate_key_samples(64, 8, o02_3_276, n_trials=dup_trials)

    v_m3 = verify_merge_sorted_pairs(3, 3, 3, SHIPPED_M3_5_WIRES)

    assert all(
        x["valid"]
        for x in (
            v_o02_1_31_hw,
            v_o02_1_31_all,
            v_o02_1_31_dup,
            v_o02_1_31_alt_all,
            v_o02_1_33_all,
            v_leaf_8_3_all,
            v_leaf_6_5_all,
            v_leaf_16_5_hw,
            v_leaf_16_5_all,
            v_m5,
            v_o02_2_96_hw,
            v_o02_2_96_dup,
            v_leaf_16_8_hw,
            v_leaf_16_8_all,
            v_m8,
            v_o02_3_276_dup,
            v_m3,
        )
    ), "Verification failure in O02 unrestricted discovery set"

    emitted_sbean: dict[str, str] = {}
    if emit_sbean_dir is not None:
        emit_sbean_dir.mkdir(parents=True, exist_ok=True)
        specs = [
            ("o02_1_31_unrestricted.sbean", "O02-1", 16, 3, O02_1_31_WIRES),
            ("o02_2_96_composed.sbean", "O02-2", 32, 5, o02_2_96),
            ("o02_3_276_composed.sbean", "O02-3", 64, 8, o02_3_276),
        ]
        for fname, cid, w, k, ws in specs:
            p = emit_sbean_dir / fname
            p.write_text(
                format_cert_free_sbean_v2(case_id=cid, width=w, top_k=k, wires=ws, parent="baseline"),
                encoding="utf-8",
            )
            emitted_sbean[cid] = str(p)

    return {
        "schema_version": "rtz-o02-unrestricted-discovery-v1",
        "classification": "private_development_evidence_non_competitive",
        "attribution": (
            "Original shipped O02 v1 split-merge networks (35, 102, 292) and m3/m5/m8 "
            "mergers are attributed to @Chokyotager. New unrestricted/wider-leaf networks "
            "(31, 96, 276) were discovered locally via C/OpenMP bit-parallel simulated "
            "annealing and verified independently in Python."
        ),
        "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        "environment_probe": _optional_cuda_probe(),
        "production_ledger_modified": False,
        "official_gpu_benchmarking_enabled": False,
        "summary": {
            "O02-1": {
                "n": 16,
                "k": 3,
                "shipped_cost": 35,
                "shipped_cert_class": "TopKCert(w<=4)_splitMerge",
                "w8_cert_cost": 33,
                "new_best_cost": 31,
                "delta_vs_shipped": -4,
                "reduction_pct": round(100.0 * 4 / 35, 2),
                "depth": v_o02_1_31_all["depth"],
                "hamming_le_k_count": hamming_le_k_count(16, 3),
                "verification_status": "lean_4_14_0_accepted_and_exact_all_65536_01_python",
                "lean_replay_status": "accepted_true_checkTopKHammingLeK_sound_53s",
                "lean_receipt_path": "bench/dev_evidence/o02_1_31_lean_receipt.json",
                "lean_receipt_sha256": "190b5398022058aef627b97cff656d4e2ddb561340ae1cfde77ea5e96a2606a4",
                "lean_theorem": "RaceToZero.Families.ComparatorNetwork.checkTopKHammingLeK_sound",
                "lean_axioms": ["Classical.choice", "Quot.sound", "propext"],
                "lean_proof_strategy": "hamming_le_k",
                "search_lower_attempt_stopped_at": 30,
                "search_budget_note": "C/OpenMP SA 32 restarts x 3,000,000 steps (96M evals) stopped at 30",
            },
            "O02-2": {
                "n": 32,
                "k": 5,
                "shipped_cost": 102,
                "shipped_cert_class": "TopKCert(w<=4)_splitMerge",
                "new_best_cost": 96,
                "delta_vs_shipped": -6,
                "reduction_pct": round(100.0 * 6 / 102, 2),
                "depth": v_o02_2_96_hw["depth"],
                "hamming_le_k_count": hamming_le_k_count(32, 5),
                "construction": "compose_split_merge(leaf(16,5)=43, leaf(16,5)=43, shipped_m5=10)",
                "verification_status": "exact_all_242825_hw_le_5_and_compositional_python",
                "lean_replay_status": "pending_cert_free_or_compositional_w16_lean",
                "search_lower_attempt_stopped_at": 42,
                "search_budget_note": (
                    "leaf(16,5) C/OpenMP SA 16 restarts x 400,000 steps stopped at 42 (best=43); "
                    "direct unrestricted O02-2 (32,5) CEGAR SA 16 x 150k and 16 x 400k steps "
                    "stopped at 95 (best=96)"
                ),
            },
            "O02-3": {
                "n": 64,
                "k": 8,
                "shipped_cost": 292,
                "shipped_cert_class": "TopKCert(w<=4)_splitMerge",
                "new_best_cost": 276,
                "delta_vs_shipped": -16,
                "reduction_pct": round(100.0 * 16 / 292, 2),
                "depth": network_depth(64, o02_3_276),
                "hamming_le_k_count": hamming_le_k_count(64, 8),
                "construction": "compose_split_merge(half(32,8)=128, half(32,8)=128, shipped_m8=20) with leaf(16,8)=54",
                "verification_status": "exact_compositional_leaf_65536_plus_m8_81_sorted_pairs_python",
                "lean_replay_status": "requires_wider_leaf_w16_or_sat_lrat_proof",
                "search_lower_attempt_stopped_at": 53,
                "search_budget_note": "leaf(16,8) C/OpenMP SA 16 restarts x 120,000 steps stopped at 53 (best=54)",
            },
        },
        "total_shipped_cost": 35 + 102 + 292,
        "total_new_best_cost": 31 + 96 + 276,
        "total_delta": (31 + 96 + 276) - (35 + 102 + 292),
        "total_reduction_pct": round(100.0 * ((35 + 102 + 292) - (31 + 96 + 276)) / (35 + 102 + 292), 2),
        "verifications": {
            "O02-1_31_hw_le_3": v_o02_1_31_hw,
            "O02-1_31_all_01": v_o02_1_31_all,
            "O02-1_31_dup_keys": v_o02_1_31_dup,
            "O02-1_31_alt_all_01": v_o02_1_31_alt_all,
            "O02-1_33_w8_cert_all_01": v_o02_1_33_all,
            "leaf_8_3_14_all_01": v_leaf_8_3_all,
            "leaf_6_5_12_all_01": v_leaf_6_5_all,
            "leaf_16_5_43_hw_le_5": v_leaf_16_5_hw,
            "leaf_16_5_43_all_01": v_leaf_16_5_all,
            "m3_5_sorted_pairs": v_m3,
            "m5_10_sorted_pairs": v_m5,
            "O02-2_96_hw_le_5": v_o02_2_96_hw,
            "O02-2_96_dup_keys": v_o02_2_96_dup,
            "leaf_16_8_54_hw_le_8": v_leaf_16_8_hw,
            "leaf_16_8_54_all_01": v_leaf_16_8_all,
            "m8_20_sorted_pairs": v_m8,
            "O02-3_276_dup_keys": v_o02_3_276_dup,
        },
        "networks": {
            "O02-1_31": O02_1_31_WIRES,
            "O02-1_31_alt": O02_1_31_ALT_WIRES,
            "O02-1_33_w8_cert": o02_1_33,
            "leaf_8_3_14": LEAF_8_3_14_WIRES,
            "leaf_6_5_12": LEAF_6_5_12_WIRES,
            "leaf_16_5_43": LEAF_16_5_43_WIRES,
            "leaf_16_8_54": LEAF_16_8_54_WIRES,
            "shipped_m3_5": SHIPPED_M3_5_WIRES,
            "shipped_m5_10": SHIPPED_M5_10_WIRES,
            "shipped_m8_20": SHIPPED_M8_20_WIRES,
            "O02-2_96": o02_2_96,
            "O02-3_276": o02_3_276,
        },
        "emitted_sbean_v2": emitted_sbean,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify unrestricted O02 discoveries and export cert-free .sbean v2."
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=Path("bench/dev_evidence/o02_unrestricted_discovery.json"),
    )
    parser.add_argument(
        "--emit-sbean-dir",
        type=Path,
        default=Path("bench/dev_evidence/sbean_o02_unrestricted"),
    )
    parser.add_argument("--dup-trials", type=int, default=2000)
    parser.add_argument("--search-n", type=int, default=0, help="Optional single-case SA search N")
    parser.add_argument("--search-k", type=int, default=0, help="Optional single-case SA search k")
    parser.add_argument("--search-steps", type=int, default=20_000)
    parser.add_argument("--search-seed", type=int, default=42)
    args = parser.parse_args(argv)

    if args.search_n > 0:
        if (args.search_n, args.search_k) == (16, 3):
            init = O02_1_31_WIRES
        elif (args.search_n, args.search_k) == (16, 5):
            init = LEAF_16_5_43_WIRES
        elif (args.search_n, args.search_k) == (16, 8):
            init = LEAF_16_8_54_WIRES
        else:
            raise SystemExit(f"No seed network configured for ({args.search_n}, {args.search_k})")
        res = search_unrestricted_sa(
            args.search_n,
            args.search_k,
            init,
            steps=args.search_steps,
            seed=args.search_seed,
        )
        print(json.dumps(res, indent=2, sort_keys=True))
        return 0

    rep = build_discovery_report(emit_sbean_dir=args.emit_sbean_dir, dup_trials=args.dup_trials)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(rep, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"Wrote {args.out}")
    for cid, s in rep["summary"].items():
        print(
            f"  {cid} ({s['n']},{s['k']}): shipped={s['shipped_cost']} -> new={s['new_best_cost']} "
            f"({s['delta_vs_shipped']}, -{s['reduction_pct']}%, depth={s['depth']}) "
            f"[{s['verification_status']}]"
        )
    print(
        f"  TOTAL: {rep['total_shipped_cost']} -> {rep['total_new_best_cost']} "
        f"({rep['total_delta']}, -{rep['total_reduction_pct']}%)"
    )
    print(f"  Emitted .sbean v2: {rep['emitted_sbean_v2']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
