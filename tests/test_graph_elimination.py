# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for GraphElimination pure core Lean 4.14.0 verifier and GEN06 generalisation pilot."""

from __future__ import annotations

import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers.generalisation import (  # noqa: E402
    ALL_TRACK_IDS,
    AUTONOMOUS_PROMOTION_POLICY,
    BudgetExceededError,
    GeneralisationError,
    PILOT_TRACK_IDS,
    PROOF_SCOPE_EMPIRICAL,
    SUPPORTED_TRACK_IDS,
    TRACK_ALLOWED_STRATEGIES,
    check_complexity_against_instances,
    execute_generator,
    format_gen_algo_obean,
    parse_gen_algo,
)

LEAN_DIR = REPO_ROOT / "checkers" / "lean"
GRAPH_ELIM_LEAN = LEAN_DIR / "RaceToZero" / "Families" / "GraphElimination.lean"
TRACKS_JSON = REPO_ROOT / "challenges" / "generalisation" / "tracks.json"

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
FORBIDDEN_AXIOMS = frozenset({"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"})

REQUIRED_THEOREMS = (
    "RaceToZero.Families.GraphElimination.contains_iff_mem_nat",
    "RaceToZero.Families.GraphElimination.nodupBool_sound",
    "RaceToZero.Families.GraphElimination.perm_of_nodup_mem_iff",
    "RaceToZero.Families.GraphElimination.isPermOf_sound",
    "RaceToZero.Families.GraphElimination.checkJacobianElim_sound",
    "RaceToZero.Families.GraphElimination.checkFillInElim_sound",
    "RaceToZero.Families.GraphElimination.bowtiePair_fwd_check",
    "RaceToZero.Families.GraphElimination.bowtiePair_rev_check",
    "RaceToZero.Families.GraphElimination.bowtiePair_cross_check",
    "RaceToZero.Families.GraphElimination.bowtiePair_cross_beats_fwd_and_rev",
    "RaceToZero.Families.GraphElimination.bowtiePair_reject_missing_intermediate",
    "RaceToZero.Families.GraphElimination.bowtiePair_reject_duplicate_intermediate",
    "RaceToZero.Families.GraphElimination.bowtiePair_reject_non_intermediate",
    "RaceToZero.Families.GraphElimination.bowtiePair_reject_wrong_cost",
    "RaceToZero.Families.GraphElimination.star5_natural_check",
    "RaceToZero.Families.GraphElimination.star5_mindeg_check",
    "RaceToZero.Families.GraphElimination.star5_mindeg_beats_natural",
    "RaceToZero.Families.GraphElimination.grid3_natural_check",
    "RaceToZero.Families.GraphElimination.grid3_nd_check",
    "RaceToZero.Families.GraphElimination.grid3_nd_beats_natural",
    "RaceToZero.Families.GraphElimination.star5_reject_duplicate_vertex",
    "RaceToZero.Families.GraphElimination.star5_reject_missing_vertex",
    "RaceToZero.Families.GraphElimination.star5_reject_wrong_fill",
)

_DEPENDS_RE = re.compile(r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]\s*$")
_NO_AXIOMS_RE = re.compile(r"^'([^']+)'\s+does not depend on any axioms\s*$")


def _strip_lean_comments(src: str) -> str:
    """Strip Lean line (`--`) and nested block (`/- ... -/`) comments."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src[i : i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(src[i])
        i += 1
    return "".join(out)


def _find_lake() -> str:
    found = shutil.which("lake")
    if found:
        return found
    elan = Path.home() / ".elan" / "bin" / "lake"
    if elan.is_file():
        return str(elan)
    raise unittest.SkipTest("lake binary not available")


def _parse_axioms(text: str) -> dict[str, list[str]]:
    normalized = re.sub(r",\s*\n\s*", ", ", text)
    parsed: dict[str, list[str]] = {}
    for raw in normalized.splitlines():
        line = raw.strip()
        m1 = _DEPENDS_RE.match(line)
        if m1:
            items = [x.strip() for x in m1.group(2).split(",") if x.strip()]
            parsed[m1.group(1)] = sorted(set(items))
            continue
        m2 = _NO_AXIOMS_RE.match(line)
        if m2:
            parsed[m2.group(1)] = []
    return parsed


def _elim_jac_cost(edges: list[list[int]], order: list[int], intermediates: list[int]) -> tuple[int, dict]:
    if sorted(order) != sorted(intermediates) or len(order) != len(set(order)):
        raise ValueError("Invalid intermediate elimination permutation")
    adj = {(u, v): w for u, v, w in edges}
    cost = 0
    for v in order:
        ins = [(u, w) for (u, d), w in adj.items() if d == v]
        outs = [(t, w) for (s, t), w in adj.items() if s == v]
        cost += len(ins) * len(outs)
        adj = {(s, d): w for (s, d), w in adj.items() if s != v and d != v}
        for u, wu in ins:
            for t, wt in outs:
                adj[(u, t)] = adj.get((u, t), 0) + wu * wt
    return cost, adj


def _elim_fill_cost(num_v: int, edges: list[list[int]], order: list[int]) -> tuple[int, int]:
    if sorted(order) != list(range(num_v)) or len(order) != len(set(order)):
        raise ValueError("Invalid vertex elimination permutation")
    e_set = {(a, b) if a < b else (b, a) for a, b in edges}
    fill = 0
    flops = 0
    for v in order:
        nbrs = sorted({b if a == v else a for (a, b) in e_set if a == v or b == v})
        d = len(nbrs)
        flops += d * (d + 1)
        e_set = {e for e in e_set if v not in e}
        for i in range(d):
            for j in range(i + 1, d):
                e = (nbrs[i], nbrs[j])
                if e not in e_set:
                    e_set.add(e)
                    fill += 1
    return fill, flops


def _bowtie_instance() -> dict:
    return {
        "track_id": "GEN06",
        "instance_id": "bowtie-pair-00",
        "mode": "jacobian",
        "num_nodes": 14,
        "inputs": [0, 1, 2, 3],
        "outputs": [10, 11, 12, 13],
        "intermediates": [4, 5, 6, 7, 8, 9],
        "edges": [
            [0, 4, 2],
            [4, 5, 3],
            [4, 6, -1],
            [5, 10, 1],
            [5, 11, 2],
            [5, 12, -1],
            [6, 10, 2],
            [6, 11, -1],
            [6, 12, 3],
            [1, 7, 1],
            [2, 7, 2],
            [3, 7, -1],
            [1, 8, -2],
            [2, 8, 1],
            [3, 8, 3],
            [7, 9, 2],
            [8, 9, -1],
            [9, 13, 4],
        ],
    }


def _star5_instance() -> dict:
    return {
        "track_id": "GEN06",
        "instance_id": "star-5-00",
        "mode": "fill_in",
        "num_vertices": 5,
        "edges": [[0, 1], [0, 2], [0, 3], [0, 4]],
    }


def _grid3_instance() -> dict:
    edges = []
    for r in range(3):
        for c in range(3):
            v = r * 3 + c
            if c + 1 < 3:
                edges.append([v, v + 1])
            if r + 1 < 3:
                edges.append([v, v + 3])
    return {
        "track_id": "GEN06",
        "instance_id": "grid-3x3-00",
        "mode": "fill_in",
        "num_vertices": 9,
        "edges": edges,
    }


def _make_gen06_prog(alg_id: str, strategy: dict, *, envelope_format: str = "obean"):
    text = format_gen_algo_obean(
        track_id="GEN06",
        name=alg_id,
        envelope_format=envelope_format,
        spec={
            "schema_version": "rtz-gen-algo-v1",
            "track_id": "GEN06",
            "algorithm_id": alg_id,
            "description": f"GEN06 test strategy {alg_id}.",
            "strategy": strategy,
        },
    )
    return parse_gen_algo(text, expected_track="GEN06")


class TestGraphEliminationLean(unittest.TestCase):
    def test_static_purity_no_sorry_axiom_native_decide_mathlib(self) -> None:
        self.assertTrue(GRAPH_ELIM_LEAN.is_file(), f"Missing {GRAPH_ELIM_LEAN}")
        code = _strip_lean_comments(GRAPH_ELIM_LEAN.read_text(encoding="utf-8"))
        for token in (r"\bsorry\b", r"\baxiom\b", r"\bnative_decide\b", r"\bMathlib\b", r"\bunsafe\b", r"\bimplemented_by\b"):
            self.assertIsNone(re.search(token, code), f"Forbidden token {token!r} found in Lean source")

    def test_lean_typecheck_and_standard_axioms_only(self) -> None:
        lake = _find_lake()
        src = GRAPH_ELIM_LEAN.read_text(encoding="utf-8")
        print_block = "\n" + "\n".join(f"#print axioms {t}" for t in REQUIRED_THEOREMS) + "\n"
        # Use stdin so we never contend with concurrent `lake build` on `.lake/build`.
        proc = subprocess.run(
            [lake, "env", "lean", "--stdin"],
            input=src + print_block,
            cwd=str(LEAN_DIR),
            capture_output=True,
            text=True,
            timeout=180,
            check=False,
        )
        combined = "\n".join(p for p in (proc.stdout, proc.stderr) if p)
        self.assertEqual(proc.returncode, 0, f"Lean verification failed:\n{combined}")
        parsed = _parse_axioms(combined)
        for thm in REQUIRED_THEOREMS:
            self.assertIn(thm, parsed, f"Missing theorem in #print axioms output: {thm}")
            axioms = set(parsed[thm])
            self.assertFalse(axioms & FORBIDDEN_AXIOMS, f"{thm} uses forbidden axioms: {axioms}")
            self.assertTrue(axioms <= ALLOWED_AXIOMS, f"{thm} uses non-standard axioms: {axioms}")


class TestGEN06TrackAndPolicies(unittest.TestCase):
    def test_tracks_json_preserves_gen01_05_and_declares_gen06_pilot(self) -> None:
        data = json.loads(TRACKS_JSON.read_text(encoding="utf-8"))
        self.assertEqual([t["track_id"] for t in data["tracks"]], list(SUPPORTED_TRACK_IDS))
        self.assertEqual(list(PILOT_TRACK_IDS), ["GEN06"])
        self.assertEqual(list(ALL_TRACK_IDS), [*SUPPORTED_TRACK_IDS, "GEN06"])

        pilots = {t["track_id"]: t for t in data.get("pilot_tracks", [])}
        self.assertIn("GEN06", pilots)
        g6 = pilots["GEN06"]
        self.assertEqual(g6["title"], "General AD & sparse vertex elimination policy")
        self.assertEqual(g6["status"], "staged_preview")
        self.assertIs(g6["counts_toward_open_instance_races"], False)
        self.assertEqual(g6["proof_scope"], PROOF_SCOPE_EMPIRICAL)
        self.assertEqual(g6["autonomous_production_optimiser_promotion"], AUTONOMOUS_PROMOTION_POLICY)
        expected_strats = {
            "min_markowitz",
            "min_fill",
            "min_degree",
            "forward_order",
            "reverse_order",
            "weighted_priority",
        }
        self.assertEqual(set(g6["allowed_strategy_kinds"]), expected_strats)
        self.assertEqual(TRACK_ALLOWED_STRATEGIES["GEN06"], expected_strats)

    def test_gen06_jacobian_cross_country_beats_forward_and_reverse(self) -> None:
        inst = _bowtie_instance()
        fwd_p = _make_gen06_prog("g6_fwd", {"kind": "forward_order"})
        rev_p = _make_gen06_prog("g6_rev", {"kind": "reverse_order"}, envelope_format="sbean")
        mk_p = _make_gen06_prog("g6_mk", {"kind": "min_markowitz", "tie_break": "lowest_id"})
        wp_p = _make_gen06_prog("g6_wp", {"kind": "weighted_priority", "weights": [0.0, 0.0, 0.1, 1.0, 0.5]})

        fwd_sol = execute_generator(fwd_p, inst).solution["elim_order"]
        rev_sol = execute_generator(rev_p, inst).solution["elim_order"]
        mk_sol = execute_generator(mk_p, inst).solution["elim_order"]
        wp_sol = execute_generator(wp_p, inst).solution["elim_order"]

        c_fwd, j_fwd = _elim_jac_cost(inst["edges"], fwd_sol, inst["intermediates"])
        c_rev, j_rev = _elim_jac_cost(inst["edges"], rev_sol, inst["intermediates"])
        c_mk, j_mk = _elim_jac_cost(inst["edges"], mk_sol, inst["intermediates"])
        c_wp, j_wp = _elim_jac_cost(inst["edges"], wp_sol, inst["intermediates"])

        self.assertEqual(c_fwd, 17)
        self.assertEqual(c_rev, 17)
        self.assertEqual(c_mk, 16)
        self.assertEqual(c_wp, 16)
        self.assertLess(c_mk, c_fwd)
        self.assertLess(c_mk, c_rev)
        self.assertEqual(j_fwd, j_rev)
        self.assertEqual(j_mk, j_fwd)
        self.assertEqual(j_wp, j_fwd)

    def test_gen06_fill_in_policies_beat_natural_order(self) -> None:
        star = _star5_instance()
        nat_p = _make_gen06_prog("g6_nat", {"kind": "forward_order"})
        md_p = _make_gen06_prog("g6_md", {"kind": "min_degree", "tie_break": "lowest_id"})
        mf_p = _make_gen06_prog("g6_mf", {"kind": "min_fill", "tie_break": "highest_id"})
        expr_p = _make_gen06_prog("g6_expr", {"kind": "min_fill", "score_expr": "10 * fill_added + deg"})

        f_nat, fl_nat = _elim_fill_cost(5, star["edges"], execute_generator(nat_p, star).solution["elim_order"])
        f_md, fl_md = _elim_fill_cost(5, star["edges"], execute_generator(md_p, star).solution["elim_order"])
        f_mf, fl_mf = _elim_fill_cost(5, star["edges"], execute_generator(mf_p, star).solution["elim_order"])
        f_ex, fl_ex = _elim_fill_cost(5, star["edges"], execute_generator(expr_p, star).solution["elim_order"])
        self.assertEqual((f_nat, fl_nat), (6, 40))
        self.assertEqual((f_md, fl_md), (0, 8))
        self.assertEqual((f_mf, fl_mf), (0, 8))
        self.assertEqual((f_ex, fl_ex), (0, 8))

        grid = _grid3_instance()
        gf_nat, gfl_nat = _elim_fill_cost(9, grid["edges"], execute_generator(nat_p, grid).solution["elim_order"])
        gf_mf, gfl_mf = _elim_fill_cost(9, grid["edges"], execute_generator(mf_p, grid).solution["elim_order"])
        self.assertEqual((gf_nat, gfl_nat), (8, 74))
        self.assertLess(gf_mf, gf_nat)
        self.assertLess(gfl_mf, gfl_nat)

        # Deterministic replay check.
        self.assertEqual(execute_generator(mf_p, grid), execute_generator(mf_p, grid))

    def test_gen06_anti_memorisation_and_safety_rejections(self) -> None:
        bad_extras = [
            {"lookup": {"a": 1}},
            {"answers": [4, 5, 6]},
            {"0": 4},
            {"GEN06-public_dev-00": [4, 5, 6]},
            {"seed": "rtz-gen-public-dev-v1"},
        ]
        for extra in bad_extras:
            raw = format_gen_algo_obean(
                track_id="GEN06",
                name="bad_memo",
                spec={
                    "schema_version": "rtz-gen-algo-v1",
                    "track_id": "GEN06",
                    "algorithm_id": "bad_memo",
                    "strategy": {"kind": "min_markowitz", **extra},
                },
            )
            with self.assertRaises(GeneralisationError) as ctx:
                parse_gen_algo(raw, expected_track="GEN06")
            self.assertIn("memorisation", ctx.exception.rejection_category)

        # Wrong weight vector length, non-finite weight, unknown strategy, forbidden code token.
        for strat in (
            {"kind": "weighted_priority", "weights": [1.0, 2.0]},
            {"kind": "weighted_priority", "weights": [1.0, 0.0, 0.0, 0.0, 999.0]},
            {"kind": "python_hook"},
            {"kind": "min_degree", "score_expr": "unknown_var + deg"},
        ):
            raw = format_gen_algo_obean(
                track_id="GEN06",
                name="bad_strat",
                spec={
                    "schema_version": "rtz-gen-algo-v1",
                    "track_id": "GEN06",
                    "algorithm_id": "bad_strat",
                    "strategy": strat,
                },
            )
            with self.assertRaises(GeneralisationError):
                parse_gen_algo(raw, expected_track="GEN06")

        # Anti-memorisation complexity check against tiny instance set.
        wp = _make_gen06_prog(
            "verbose_g6",
            {"kind": "min_markowitz", "score_expr": "10 * markowitz + 2 * fill_added + in_deg + out_deg - 0.1 * deg"},
        )
        with self.assertRaises(GeneralisationError) as ctx2:
            check_complexity_against_instances(wp, [{"track_id": "GEN06", "instance_id": "t0"}])
        self.assertEqual(ctx2.exception.rejection_category, "memorisation_complexity_exceeded")

        # Step budget enforcement.
        with self.assertRaises(BudgetExceededError) as ctx3:
            execute_generator(wp, _bowtie_instance(), max_steps=5)
        self.assertEqual(ctx3.exception.rejection_category, "step_budget_exceeded")


if __name__ == "__main__":
    unittest.main()
