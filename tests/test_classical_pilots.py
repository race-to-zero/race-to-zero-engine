# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for the four draft classical pilots (CL-01, CL-07, CL-13, CL-19)."""

from __future__ import annotations

from pathlib import Path
import random
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from challenges.classical.pilots import (
    CL01_CASES,
    CL07_CASES,
    CL13_CASES,
    CL19_CASES,
    run_cl01_pilot,
    run_cl07_pilot,
    run_cl13_pilot,
    run_cl19_pilot,
    solve_cl01_astar,
    solve_cl01_dijkstra,
    solve_cl07_elkan,
    solve_cl07_lloyd,
    solve_cl19_myers64,
    solve_cl19_wagner_fischer,
    sort_cl13_merge_stable,
    sort_cl13_radix_stable,
    verify_cl01_result,
    verify_cl07_result,
    verify_cl13_result,
    verify_cl19_result,
)


def _assert_receipt_common(tc: unittest.TestCase, rec: dict, pilot_id: str) -> None:
    tc.assertEqual(rec["pilot_id"], pilot_id)
    tc.assertEqual(rec["status"], "draft_pilot")
    tc.assertIsNone(rec["official_race_id"])
    tc.assertEqual(rec["spec_version"], 1)
    tc.assertTrue(rec["reference_match"], f"{pilot_id} {rec['case_id']} {rec['method']}: {rec['errors']}")
    tc.assertEqual(rec["errors"], [])
    tc.assertEqual(len(rec["sha256"]), 64)


class TestCL01RouteFinding(unittest.TestCase):
    def test_all_cases_dijkstra_and_astar(self) -> None:
        for cid in CL01_CASES:
            _assert_receipt_common(self, run_cl01_pilot(cid, method="dijkstra"), "CL-01")
            _assert_receipt_common(self, run_cl01_pilot(cid, method="astar"), "CL-01")

    def test_equal_cost_different_hops_both_accepted(self) -> None:
        g = CL01_CASES["equal_cost_diff_hops"]
        ref = solve_cl01_dijkstra(g)
        pot = ref["potential"]
        ok_short, errs_short = verify_cl01_result(
            g, {"reachable": True, "path": [0, 4], "path_cost": 10, "potential": pot}
        )
        ok_long, errs_long = verify_cl01_result(
            g, {"reachable": True, "path": [0, 1, 2, 3, 4], "path_cost": 10, "potential": pot}
        )
        self.assertTrue(ok_short, errs_short)
        self.assertTrue(ok_long, errs_long)

    def test_negative_cases_rejected(self) -> None:
        g = CL01_CASES["equal_cost_diff_hops"]
        ref = solve_cl01_dijkstra(g)
        pot = ref["potential"]
        # Suboptimal route.
        self.assertFalse(verify_cl01_result(
            g, {"reachable": True, "path": [0, 1, 2, 3, 4], "path_cost": 12, "potential": pot}
        )[0])
        # Missing edge.
        self.assertFalse(verify_cl01_result(
            g, {"reachable": True, "path": [0, 2, 4], "path_cost": 10, "potential": pot}
        )[0])
        # Infeasible potential.
        bad_pot = list(pot)
        bad_pot[4] = 99
        self.assertFalse(verify_cl01_result(
            g, {"reachable": True, "path": [0, 4], "path_cost": 10, "potential": bad_pot}
        )[0])
        # Disconnected graph: bogus path & invalid cut.
        gd = CL01_CASES["disconnected_target"]
        self.assertFalse(verify_cl01_result(
            gd, {"reachable": True, "path": [0, 5], "path_cost": 1, "potential": [0, 0, 0, 0, 0, 1]}
        )[0])
        self.assertFalse(verify_cl01_result(gd, {"reachable": False, "cut_set": [0, 1]})[0])  # edge 1->2 crosses
        self.assertFalse(verify_cl01_result(gd, {"reachable": False, "cut_set": [0, 1, 2, 3, 4, 5]})[0])  # t in cut
        self.assertTrue(verify_cl01_result(gd, {"reachable": False, "cut_set": [0, 1, 2]})[0])


class TestCL07KMeans(unittest.TestCase):
    def test_all_cases_lloyd_and_elkan_match_bit_for_bit(self) -> None:
        for cid in CL07_CASES:
            _assert_receipt_common(self, run_cl07_pilot(cid, method="lloyd"), "CL-07")
            _assert_receipt_common(self, run_cl07_pilot(cid, method="elkan"), "CL-07")

        # Confirm equidistant lowest-index tie-break explicitly.
        eq = solve_cl07_lloyd(CL07_CASES["equidistant_tie"])
        self.assertEqual(eq["trajectory"][0]["assignments"][1], 0)

        # Confirm empty centre (9999, 9999) stays unchanged across all updates.
        em = solve_cl07_lloyd(CL07_CASES["empty_centre"])
        for step in em["trajectory"]:
            self.assertEqual(step["counts"][2], 0)
            self.assertEqual(step["centres"][2], [9999, 9999])

        # Confirm Elkan skips distance evals on clustered multi-iteration instance.
        cl_lloyd = solve_cl07_lloyd(CL07_CASES["clustered_multi_iter"])
        cl_elkan = solve_cl07_elkan(CL07_CASES["clustered_multi_iter"])
        self.assertLess(cl_elkan["distance_evals"], cl_lloyd["distance_evals"])

    def test_negative_cases_rejected(self) -> None:
        inst = CL07_CASES["equidistant_tie"]
        bad_tie = solve_cl07_lloyd(inst)
        bad_tie["trajectory"][0]["assignments"][1] = 1  # wrong tie-break!
        self.assertFalse(verify_cl07_result(inst, bad_tie)[0])

        inst_e = CL07_CASES["empty_centre"]
        bad_empty = solve_cl07_lloyd(inst_e)
        bad_empty["trajectory"][0]["centres"][2] = [0, 0]  # dropped/re-seeded empty centre!
        self.assertFalse(verify_cl07_result(inst_e, bad_empty)[0])

        bad_final = solve_cl07_lloyd(inst_e)
        bad_final["final_centres"][0] = [999, 999]
        self.assertFalse(verify_cl07_result(inst_e, bad_final)[0])


class TestCL13StableSort(unittest.TestCase):
    def test_all_cases_merge_and_radix(self) -> None:
        for cid in CL13_CASES:
            _assert_receipt_common(self, run_cl13_pilot(cid, method="merge"), "CL-13")
            _assert_receipt_common(self, run_cl13_pilot(cid, method="radix"), "CL-13")

    def test_negative_cases_rejected(self) -> None:
        recs = CL13_CASES["all_equal_keys"]["records"]
        good = sort_cl13_merge_stable(recs)

        # Unstable tie reorder on all-equal keys MUST FAIL.
        swapped = dict(good)
        s_list = [list(x) for x in good["sorted_records"]]
        s_list[0], s_list[1] = s_list[1], s_list[0]
        swapped["sorted_records"] = s_list
        self.assertFalse(verify_cl13_result(recs, swapped)[0])

        # Duplicate row_id / missing row_id.
        dup = dict(good)
        d_list = [list(x) for x in good["sorted_records"]]
        d_list[-1] = list(d_list[0])
        dup["sorted_records"] = d_list
        self.assertFalse(verify_cl13_result(recs, dup)[0])

        # Unsorted output.
        mixed = CL13_CASES["mixed_duplicates"]["records"]
        gm = sort_cl13_merge_stable(mixed)
        unsorted = dict(gm)
        u_list = [list(x) for x in gm["sorted_records"]]
        u_list[0], u_list[-1] = u_list[-1], u_list[0]
        unsorted["sorted_records"] = u_list
        self.assertFalse(verify_cl13_result(mixed, unsorted)[0])

        # Scratch-cap violation.
        self.assertFalse(verify_cl13_result(recs, good, max_scratch_bytes=16)[0])


class TestCL19EditDistance(unittest.TestCase):
    def test_all_cases_wagner_fischer_and_myers64(self) -> None:
        for cid in CL19_CASES:
            _assert_receipt_common(self, run_cl19_pilot(cid, method="wagner_fischer"), "CL-19")
            _assert_receipt_common(self, run_cl19_pilot(cid, method="myers64"), "CL-19")

    def test_random_pairs_across_word_boundaries(self) -> None:
        rng = random.Random(20261228)
        alphabet = "acgt"
        for m, n in ((1, 1), (15, 20), (63, 64), (64, 65), (65, 63), (70, 72)):
            a = "".join(rng.choice(alphabet) for _ in range(m))
            b = "".join(rng.choice(alphabet) for _ in range(n))
            wf = solve_cl19_wagner_fischer(a, b)
            my = solve_cl19_myers64(a, b)
            self.assertEqual(my["distance"], wf["distance"], f"Mismatch at ({m}, {n})")
            ok, errs = verify_cl19_result(a, b, my)
            self.assertTrue(ok, errs)

    def test_negative_cases_rejected(self) -> None:
        a, b = "kitten", "sitting"
        good = solve_cl19_wagner_fischer(a, b)
        # Wrong distance.
        bad_d = dict(good)
        bad_d["distance"] = good["distance"] - 1
        self.assertFalse(verify_cl19_result(a, b, bad_d)[0])
        # Invalid edit script.
        bad_s = dict(good)
        bad_s["edit_script"] = [["match", ch] for ch in a]
        self.assertFalse(verify_cl19_result(a, b, bad_s)[0])
        # Table-size cap violation.
        self.assertFalse(verify_cl19_result(a, b, good, max_table_cells=4)[0])


if __name__ == "__main__":
    unittest.main()
