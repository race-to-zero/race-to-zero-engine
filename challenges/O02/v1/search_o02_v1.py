#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Executable local search for pruned compositional O02 v1 top-k comparator networks."""

from __future__ import annotations

import json
from pathlib import Path
import sys

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers.families.comparator_network import (
    ComparatorCase,
    ComparatorNetworkChecker,
    check_merge_topk_01,
    extract_max_net,
    verify_and_flatten_topk_cert,
)


def _odd_even_merge(n: int) -> list[tuple[int, int]]:
    p = 1
    while p < n:
        p *= 2
    wires: list[tuple[int, int]] = []

    def rec(idxs: list[int]) -> None:
        m = len(idxs)
        if m <= 1:
            return
        if m == 2:
            wires.append((idxs[0], idxs[1]))
            return
        rec(idxs[0::2])
        rec(idxs[1::2])
        for i in range(1, m - 1, 2):
            wires.append((idxs[i], idxs[i + 1]))

    rec(list(range(p)))
    return [(i, j) for (i, j) in wires if i < n and j < n]


def search_pruned_merger(k1: int, k2: int, k: int) -> list[list[int]]:
    """Discover a pruned sorted-pair top-k merger verified on all (k1+1)*(k2+1) 0-1 pairs."""
    m = 1
    while m < max(k1, k2):
        m *= 2
    slots: list[int | None] = list(range(k1)) + [None] * (m - k1) + list(range(k1, k1 + k2)) + [None] * (m - k2)
    net: list[tuple[int, int]] = []
    for u, v in _odd_even_merge(2 * m):
        su, sv = slots[u], slots[v]
        if su is not None and sv is not None:
            net.append((su, sv) if su < sv else (sv, su))
        elif su is None and sv is not None:
            slots[u], slots[v] = slots[v], slots[u]
    assert check_merge_topk_01(k1, k2, k, net)
    changed = True
    while changed:
        changed = False
        for idx in range(len(net) - 1, -1, -1):
            trial = net[:idx] + net[idx + 1 :]
            if check_merge_topk_01(k1, k2, k, trial):
                net = trial
                changed = True
                break
    return [list(p) for p in net]


def main() -> int:
    leaf4 = [[0, 1], [2, 3], [0, 2], [1, 3], [1, 2]]
    m33 = search_pruned_merger(3, 3, 3)
    m44_5 = search_pruned_merger(4, 4, 5)
    m55_5 = search_pruned_merger(5, 5, 5)
    m44_8 = search_pruned_merger(4, 4, 8)
    m88_8 = search_pruned_merger(8, 8, 8)

    checker = ComparatorNetworkChecker()
    l4_3 = {"kind": "leaf", "width": 4, "k": 3, "wires": leaf4}
    b8_3 = {"kind": "split_merge", "k": 3, "left": l4_3, "right": l4_3, "merge_wires": m33}
    c1 = {"kind": "split_merge", "k": 3, "left": b8_3, "right": b8_3, "merge_wires": m33}

    l4_4 = {"kind": "leaf", "width": 4, "k": 4, "wires": leaf4}
    b8_5 = {"kind": "split_merge", "k": 5, "left": l4_4, "right": l4_4, "merge_wires": m44_5}
    b16_5 = {"kind": "split_merge", "k": 5, "left": b8_5, "right": b8_5, "merge_wires": m55_5}
    c2 = {"kind": "split_merge", "k": 5, "left": b16_5, "right": b16_5, "merge_wires": m55_5}

    b8_8 = {"kind": "split_merge", "k": 8, "left": l4_4, "right": l4_4, "merge_wires": m44_8}
    b16_8 = {"kind": "split_merge", "k": 8, "left": b8_8, "right": b8_8, "merge_wires": m88_8}
    b32_8 = {"kind": "split_merge", "k": 8, "left": b16_8, "right": b16_8, "merge_wires": m88_8}
    c3 = {"kind": "split_merge", "k": 8, "left": b32_8, "right": b32_8, "merge_wires": m88_8}

    summary = {}
    for cid, n, k, mc, cert in (("O02-1", 16, 3, 256, c1), ("O02-2", 32, 5, 1024, c2), ("O02-3", 64, 8, 4096, c3)):
        base_len = len(extract_max_net(n, k))
        _, _, flat = verify_and_flatten_topk_cert(cert)
        res = checker.verify_case(
            ComparatorCase(race_id="O02", case_id=cid, width=n, top_k=k, max_comparators=mc),
            {"wires": [list(p) for p in flat], "certificate": cert},
        )
        assert res.valid and res.cost == len(flat)
        summary[cid] = {"baseline_cost": base_len, "discovered_cost": res.cost}
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
