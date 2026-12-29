#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Executable local search (greedy + simulated annealing) for competitive N03 v2.

Can emit validated canonical Safe Bean v2 (#@kind alg) candidate files via --emit-sbean.
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import random
import sys

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers.families.permutation_cache import (
    PermutationCacheCase,
    PermutationCacheChecker,
)
from tools.import_legacy_plan import import_legacy_plan_dict

CASES_PATH = Path(__file__).resolve().parent / "cases.json"


def search_case(case_dict: dict, *, steps: int = 4000, seed: int = 202603) -> tuple[list[int], int]:
    checker = PermutationCacheChecker()
    rows = tuple(tuple(r) for r in case_dict["rows"])
    pcase = PermutationCacheCase(
        race_id="N03",
        case_id=case_dict["case_id"],
        num_rows=len(rows),
        cache_capacity=case_dict["cache_capacity"],
        perm_table_blocks=case_dict["perm_table_blocks"],
        restore_rows_per_block=case_dict["restore_rows_per_block"],
        rows=rows,
    )
    n = len(rows)
    rem = set(range(n))
    cur = [0]
    rem.remove(0)
    while rem:
        last_set = set(rows[cur[-1]])
        nxt = max(rem, key=lambda r: (len(last_set & set(rows[r])), -r))
        cur.append(nxt)
        rem.remove(nxt)
    cur_res = checker.verify_case(pcase, cur)
    assert cur_res.valid and cur_res.cost is not None
    cur_cost = cur_res.cost
    best, best_cost = list(cur), cur_cost

    rng = random.Random(seed)
    for step in range(steps):
        temp = max(0.1, 2.0 * (1.0 - step / max(1, steps)))
        i, j = rng.sample(range(n), 2)
        cand = list(cur)
        mode = step % 3
        if mode == 0:
            cand[i], cand[j] = cand[j], cand[i]
        elif mode == 1:
            val = cand.pop(i)
            cand.insert(j, val)
        else:
            a, b = (i, j) if i < j else (j, i)
            cand[a : b + 1] = reversed(cand[a : b + 1])
        res = checker.verify_case(pcase, cand)
        assert res.valid and res.cost is not None
        if res.cost <= cur_cost or rng.random() < math.exp((cur_cost - res.cost) / temp):
            cur, cur_cost = cand, res.cost
            if res.cost < best_cost:
                best, best_cost = list(cand), res.cost
    return best, best_cost


def main() -> int:
    parser = argparse.ArgumentParser(description="Local search for competitive N03 v2.")
    parser.add_argument("--steps", type=int, default=4000)
    parser.add_argument("--seed", type=int, default=202603)
    parser.add_argument("--parent", default="baseline", help="#@parent value for emitted .sbean files")
    parser.add_argument(
        "--emit-sbean",
        type=Path,
        default=None,
        help="Optional directory to write validated canonical candidate_<CASE>.sbean v2 files",
    )
    args = parser.parse_args()

    doc = json.loads(CASES_PATH.read_text(encoding="utf-8"))
    checker = PermutationCacheChecker()
    summary = {}
    if args.emit_sbean is not None:
        args.emit_sbean.mkdir(parents=True, exist_ok=True)
    for c in doc["cases"]:
        rows = tuple(tuple(r) for r in c["rows"])
        pcase = PermutationCacheCase(
            race_id="N03",
            case_id=c["case_id"],
            num_rows=len(rows),
            cache_capacity=c["cache_capacity"],
            perm_table_blocks=c["perm_table_blocks"],
            restore_rows_per_block=c["restore_rows_per_block"],
            rows=rows,
        )
        base_res = checker.verify_case(pcase, list(range(len(rows))))
        best_order, best_cost = search_case(c, steps=args.steps, seed=args.seed)
        entry: dict[str, object] = {
            "baseline_cost": base_res.cost,
            "discovered_cost": best_cost,
            "order": best_order,
        }
        if args.emit_sbean is not None:
            imp = import_legacy_plan_dict(
                {
                    "race_id": "n03-competitive-v2",
                    "spec_version": 2,
                    "parent_id": args.parent,
                    "plan": {"case_id": c["case_id"], "order": best_order},
                }
            )
            out_path = args.emit_sbean / f"candidate_{c['case_id']}.sbean"
            out_path.write_text(imp.sbean_text, encoding="utf-8")
            entry["sbean_path"] = str(out_path)
            entry["canonical_sbean_sha256"] = imp.canonical_sbean_sha256
        summary[c["case_id"]] = entry
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
