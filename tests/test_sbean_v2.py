# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Comprehensive Safe Bean v2 (.sbean v2), Lean 4.14.0 O02/N03, WhileTile/Sort, and Bound tests."""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from challenges import contracts as rtz_contracts
from checkers import replay, semantic
from checkers.bean import sbean

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def _effective_contracts_path(tmpdir: Path) -> Path | None:
    """Use authoritative races.json if it already enables 'alg'; else build a temp copy."""
    n03 = rtz_contracts.get_race_contract("N03")
    o02 = rtz_contracts.get_race_contract("O02")
    if "alg" in n03.get("accepted_kinds", ()) and "alg" in o02.get("accepted_kinds", ()):
        return None
    data = rtz_contracts.load_race_contracts()
    for rid in ("N03", "O02"):
        data["races"][rid]["accepted_kinds"] = ["alg"]
        data["races"][rid]["resource_limits"]["max_sbean_bytes"] = 65536
        data["races"][rid]["resource_limits"]["max_sbean_lines"] = 1200
        data["races"][rid]["resource_limits"]["max_ast_nodes"] = 8192
    p = tmpdir / "races_v2.json"
    p.write_text(json.dumps(data), encoding="utf-8")
    return p


def _make_strided_o02_case1_sbean() -> str:
    """Valid O02-1 (N=16, k=3, 35 wires) using non-contiguous strided partition_merge."""
    # Left 8-block uses strided [0,2,4,6] and [1,3,5,7]; right 8-block identical;
    # top-level merges [0..7] and [8..15] via partition_merge as well.
    leaf4 = [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)]
    merge_strided = [(0, 1), (2, 3), (4, 5), (1, 4), (1, 2)]
    merge_top = [(0, 3), (2, 5), (2, 3), (1, 4), (1, 2)]

    def remap(wmap: list[int], ws: list[tuple[int, int]]) -> list[tuple[int, int]]:
        return [(wmap[a], wmap[b]) for a, b in ws]

    lw8 = [0, 2, 4, 6]
    rw8 = [1, 3, 5, 7]
    surv8 = [0, 1, 2, 3, 4, 5]
    block8 = remap(lw8, leaf4) + remap(rw8, leaf4) + remap(surv8, merge_strided)
    left16 = list(range(8))
    right16 = list(range(8, 16))
    surv16 = [0, 1, 2, 8, 9, 10]
    full_wires = remap(left16, block8) + remap(right16, block8) + remap(surv16, merge_top)
    net_lines = "    " + "\n    ".join(
        " ".join(f"cmp({a}, {b});" for a, b in full_wires[i : i + 8])
        for i in range(0, len(full_wires), 8)
    )
    return (
        "#@sbean version=2\n"
        "#@kind alg\n"
        "#@race O02\n"
        "#@spec_version 1\n"
        "#@case O02-1\n"
        "#@parent baseline\n"
        "alg o02_case1_strided_partition {\n"
        "  network topk_net(width: 16, top_k: 3) {\n"
        f"{net_lines}\n"
        "  }\n"
        "  cert topk_cert {\n"
        "    leaf l4(width: 4, top_k: 3) {\n"
        "      cmp(0, 1); cmp(2, 3); cmp(0, 2); cmp(1, 3); cmp(1, 2);\n"
        "    };\n"
        "    partition_merge b8(left: l4, right: l4, left_wires: [0, 2, 4, 6], right_wires: [1, 3, 5, 7], top_k: 3) {\n"
        "      cmp(0, 1); cmp(2, 3); cmp(4, 5); cmp(1, 4); cmp(1, 2);\n"
        "    };\n"
        "    partition_merge top16(left: b8, right: b8, left_wires: [0, 1, 2, 3, 4, 5, 6, 7], right_wires: [8, 9, 10, 11, 12, 13, 14, 15], top_k: 3) {\n"
        "      cmp(0, 3); cmp(2, 5); cmp(2, 3); cmp(1, 4); cmp(1, 2);\n"
        "    };\n"
        "    root top16;\n"
        "  }\n"
        "}\n"
    )


def _make_leaf8_o02_case1_sbean() -> str:
    """Valid O02-1 using a width-8 leaf (unlocked by raising leaf ceiling 6 -> 8)."""
    # 8-wire top-3 network flattened from strided 8-block (15 wires), certified directly as leaf(8, 3)!
    leaf8 = [
        (0, 2), (4, 6), (0, 4), (2, 6), (2, 4),
        (1, 3), (5, 7), (1, 5), (3, 7), (3, 5),
        (0, 1), (2, 3), (4, 5), (1, 4), (1, 2),
    ]
    merge33 = [(0, 3), (2, 5), (2, 3), (1, 4), (1, 2)]
    full = (
        leaf8
        + [(a + 8, b + 8) for a, b in leaf8]
        + [([0, 1, 2, 8, 9, 10][a], [0, 1, 2, 8, 9, 10][b]) for a, b in merge33]
    )
    net_lines = "    " + "\n    ".join(
        " ".join(f"cmp({a}, {b});" for a, b in full[i : i + 8])
        for i in range(0, len(full), 8)
    )
    leaf_lines = "      " + "\n      ".join(
        " ".join(f"cmp({a}, {b});" for a, b in leaf8[i : i + 8])
        for i in range(0, len(leaf8), 8)
    )
    return (
        "#@sbean version=2\n"
        "#@kind alg\n"
        "#@race O02\n"
        "#@spec_version 1\n"
        "#@case O02-1\n"
        "#@parent baseline\n"
        "alg o02_case1_leaf8 {\n"
        "  network topk_net(width: 16, top_k: 3) {\n"
        f"{net_lines}\n"
        "  }\n"
        "  cert topk_cert {\n"
        "    leaf l8(width: 8, top_k: 3) {\n"
        f"{leaf_lines}\n"
        "    };\n"
        "    merge top16(left: l8, right: l8, top_k: 3) {\n"
        "      cmp(0, 3); cmp(2, 5); cmp(2, 3); cmp(1, 4); cmp(1, 2);\n"
        "    };\n"
        "    root top16;\n"
        "  }\n"
        "}\n"
    )


class TestSafeBeanV2(unittest.TestCase):
    def setUp(self) -> None:
        self._td = tempfile.TemporaryDirectory(prefix="rtz_sbean_v2_test_")
        self.tmp = Path(self._td.name)
        self.contracts_path = _effective_contracts_path(self.tmp)

    def tearDown(self) -> None:
        self._td.cleanup()

    def test_n03_v2_sbean_lean_verification_and_canonicalization(self) -> None:
        sem = semantic.verify_n03_competitive_semantics(
            sbean.SAMPLE_SBEAN_N03_V2,
            replay_lean=True,
            contracts_path=self.contracts_path,
        )
        self.assertEqual(sem.status, "proved", sem.detail)
        self.assertTrue(sem.math_ok)
        self.assertEqual(sem.derived_cost, 28)
        self.assertEqual(sem.parser_mode, "sbean_v2_alg")
        self.assertEqual(sem.case_id, "N03-1")
        self.assertIsNone(sem.rejection_category)
        self.assertEqual(sem.theorem, "RaceToZero.N03Competitive.checkCase_sound")
        self.assertTrue(set(sem.axioms).issubset(ALLOWED_AXIOMS), sem.axioms)
        self.assertIsNotNone(sem.canonical_sbean_sha256)
        self.assertIsNotNone(sem.lowered_ir_sha256)
        assert sem.replay_receipt is not None
        self.assertEqual(sem.replay_receipt["source_kind"], "sbean")
        self.assertEqual(sem.replay_receipt["canonical_sbean_sha256"], sem.canonical_sbean_sha256)
        self.assertEqual(sem.replay_receipt["lowered_ir_sha256"], sem.lowered_ir_sha256)
        self.assertEqual(sem.replay_receipt["canonical_plan_sha256"], sem.lowered_ir_sha256)

        # Canonicalization must be invariant to comments and whitespace changes
        noisy = sbean.SAMPLE_SBEAN_N03_V2.replace(
            "alg n03_case1_example {",
            "// leading comment\nalg   n03_case1_example   {\n\n  // inner comment",
        )
        c1, h1 = sbean.canonicalize_sbean(sbean.SAMPLE_SBEAN_N03_V2)
        c2, h2 = sbean.canonicalize_sbean(noisy)
        self.assertEqual(c1, c2)
        self.assertEqual(h1, h2)
        # Idempotent
        c3, h3 = sbean.canonicalize_sbean(c1)
        self.assertEqual(c1, c3)
        self.assertEqual(h1, h3)

    def test_o02_v1_sbean_split_merge_partition_merge_and_leaf8_lean(self) -> None:
        # 1. Standard split_merge O02-1 (cost 35)
        sem = semantic.verify_o02_topk_semantics(
            sbean.SAMPLE_SBEAN_O02_V1,
            replay_lean=True,
            contracts_path=self.contracts_path,
        )
        self.assertEqual(sem.status, "proved", sem.detail)
        self.assertTrue(sem.math_ok)
        self.assertEqual(sem.derived_cost, 35)
        self.assertEqual(sem.parser_mode, "sbean_v2_alg")
        self.assertEqual(sem.case_id, "O02-1")
        self.assertIsNone(sem.rejection_category)
        self.assertEqual(sem.theorem, "RaceToZero.O02TopK.checkO02Case_sound")
        self.assertTrue(set(sem.axioms).issubset(ALLOWED_AXIOMS), sem.axioms)

        # 2. Non-contiguous strided partition_merge O02-1 (cost 35) verified in Lean 4.14.0!
        strided_sbean = _make_strided_o02_case1_sbean()
        sem_pm = semantic.verify_o02_topk_semantics(
            strided_sbean,
            replay_lean=True,
            contracts_path=self.contracts_path,
        )
        self.assertEqual(sem_pm.status, "proved", sem_pm.detail)
        self.assertTrue(sem_pm.math_ok)
        self.assertEqual(sem_pm.derived_cost, 35)
        self.assertIsNone(sem_pm.rejection_category)
        self.assertTrue(set(sem_pm.axioms).issubset(ALLOWED_AXIOMS), sem_pm.axioms)

        # 3. Width-8 leaf O02-1 (cost 35) verified in Lean 4.14.0!
        leaf8_sbean = _make_leaf8_o02_case1_sbean()
        sem_l8 = semantic.verify_o02_topk_semantics(
            leaf8_sbean,
            replay_lean=True,
            contracts_path=self.contracts_path,
        )
        self.assertEqual(sem_l8.status, "proved", sem_l8.detail)
        self.assertTrue(sem_l8.math_ok)
        self.assertEqual(sem_l8.derived_cost, 35)
        self.assertTrue(set(sem_l8.axioms).issubset(ALLOWED_AXIOMS), sem_l8.axioms)

    def test_replay_cli_native_sbean(self) -> None:
        if self.contracts_path is not None:
            # Skip CLI subprocess only if real races.json has not added 'alg' yet;
            # still test verify_sbean_bytes directly with contracts_path.
            rec = replay.verify_sbean_bytes(
                sbean.SAMPLE_SBEAN_N03_V2.encode("utf-8"),
                contracts_path=self.contracts_path,
            )
            self.assertTrue(rec["accepted"], rec)
            self.assertEqual(rec["cost"], 28)
            self.assertEqual(rec["source_kind"], "sbean")
            return

        cand = self.tmp / "candidate.sbean"
        cand.write_text(sbean.SAMPLE_SBEAN_N03_V2, encoding="utf-8")
        proc = subprocess.run(
            [sys.executable, "-m", "checkers.replay", "--input", str(cand)],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
        rec = json.loads(proc.stdout)
        self.assertTrue(rec["accepted"])
        self.assertEqual(rec["cost"], 28)
        self.assertEqual(rec["source_kind"], "sbean")
        self.assertEqual(rec["parser_mode"], "sbean_v2_alg")

    def test_rejects_legacy_json_by_default_and_json_disguised_as_sbean(self) -> None:
        # Legacy dict rejected by default
        sem_rej = semantic.verify_n03_competitive_semantics(
            {"case_id": "N03-1", "order": list(range(16))}, replay_lean=False
        )
        self.assertEqual(sem_rej.status, "failed")
        self.assertFalse(sem_rej.math_ok)
        self.assertEqual(sem_rej.rejection_category, "invalid_syntax")

        # Historical internal opt-in still works
        sem_int = semantic.verify_n03_competitive_semantics(
            {"case_id": "N03-1", "order": list(range(16))},
            replay_lean=False,
            allow_legacy_json=True,
        )
        self.assertEqual(sem_int.status, "passed")
        self.assertEqual(sem_int.derived_cost, 72)

        # Raw JSON renamed to .sbean rejected with line:col
        with self.assertRaises(sbean.SBeanError) as ctx:
            sbean.parse_sbean('{"race_id": "n03-competitive-v2", "plan": {"order": [0, 1]}}')
        self.assertIn("line 1:1:", str(ctx.exception))

        # JSON body wrapped behind valid v2 header rejected with line:col
        wrapped_json = (
            "#@sbean version=2\n#@kind alg\n#@race N03\n#@spec_version 2\n#@case N03-1\n#@parent baseline\n"
            '{"order": [0, 1, 2, 3]}\n'
        )
        with self.assertRaises(sbean.SBeanError) as ctx2:
            sbean.parse_sbean_alg(wrapped_json)
        self.assertEqual(ctx2.exception.line, 7)
        self.assertIn("Raw JSON is forbidden", str(ctx2.exception))

    def test_rejects_malformed_unsupported_cycles_mismatch_restore_perm_bounds_forbidden_bombs(self) -> None:
        # 1. Malformed syntax reports line:col
        bad_syntax = sbean.SAMPLE_SBEAN_N03_V2.replace("visit row_order;", "visit row_order")
        with self.assertRaises(sbean.SBeanError) as ctx:
            sbean.parse_sbean_alg(bad_syntax)
        self.assertIsNotNone(ctx.exception.line)
        self.assertIsNotNone(ctx.exception.col)

        # 2. Unsupported primitive
        bad_prim = (
            "#@sbean version=2\n#@kind alg\n#@race N03\n#@spec_version 2\n#@case N03-1\n#@parent baseline\n"
            "alg x { magic_op foo {} }\n"
        )
        with self.assertRaises(sbean.SBeanError) as ctx_p:
            sbean.parse_sbean_alg(bad_prim)
        self.assertIn("Unsupported Safe Bean v2 alg construct", str(ctx_p.exception))

        # 3. Cyclic cert DAG (self-cycle & forward ref)
        cyclic_cert = sbean.SAMPLE_SBEAN_O02_V1.replace(
            "merge n1(left: n0, right: n0, top_k: 3)",
            "merge n1(left: n1, right: n0, top_k: 3)",
        )
        with self.assertRaises(sbean.SBeanError) as ctx_c:
            sbean.parse_sbean_alg(cyclic_cert)
        self.assertIn("Cyclic or undefined", str(ctx_c.exception))
        self.assertIsNotNone(ctx_c.exception.line)

        fwd_ref_cert = sbean.SAMPLE_SBEAN_O02_V1.replace(
            "merge n1(left: n0, right: n0, top_k: 3)",
            "merge n1(left: n2, right: n0, top_k: 3)",
        )
        with self.assertRaises(sbean.SBeanError):
            sbean.parse_sbean_alg(fwd_ref_cert)

        # 4. Valid cert for a DIFFERENT network -> certificate_mismatch!
        mismatched = sbean.SAMPLE_SBEAN_O02_V1.replace("cmp(0, 1); cmp(2, 3);", "cmp(2, 3); cmp(0, 1);", 1)
        sem_mm = semantic.verify_o02_topk_semantics(
            mismatched, replay_lean=False, contracts_path=self.contracts_path
        )
        self.assertEqual(sem_mm.status, "failed")
        self.assertFalse(sem_mm.math_ok)
        self.assertEqual(sem_mm.rejection_category, "certificate_mismatch")

        # 5. Wrong restore on N03 v2 -> mathematically_incorrect!
        wrong_restore = sbean.SAMPLE_SBEAN_N03_V2.replace("restore identity;", "restore row_order;")
        sem_wr = semantic.verify_n03_competitive_semantics(
            wrong_restore, replay_lean=False, contracts_path=self.contracts_path
        )
        self.assertEqual(sem_wr.status, "failed")
        self.assertEqual(sem_wr.rejection_category, "mathematically_incorrect")

        # 6. Wrong permutation (duplicate entry)
        dup_perm = sbean.SAMPLE_SBEAN_N03_V2.replace("[13, 1, 5,", "[13, 13, 5,")
        with self.assertRaises(sbean.SBeanError) as ctx_dup:
            sbean.parse_sbean_alg(dup_perm)
        self.assertIn("duplicate", str(ctx_dup.exception).lower())

        # 7. Invalid wire bounds (reversed & OOB)
        rev_wire = sbean.SAMPLE_SBEAN_O02_V1.replace("cmp(0, 1);", "cmp(1, 0);", 1)
        with self.assertRaises(sbean.SBeanError):
            sbean.parse_sbean_alg(rev_wire)
        oob_wire = sbean.SAMPLE_SBEAN_O02_V1.replace("cmp(0, 1);", "cmp(0, 16);", 1)
        with self.assertRaises(sbean.SBeanError):
            sbean.parse_sbean_alg(oob_wire)

        # 8. Forbidden tokens
        for token in ("oracle", "assume", "extern", "import", "https://evil.test", "..", "__global__", "NaN"):
            bad_tok = sbean.SAMPLE_SBEAN_N03_V2 + f"// {token}\n"
            with self.assertRaises(sbean.SBeanError, msg=f"Must reject forbidden token {token}"):
                sbean.parse_sbean_alg(bad_tok)

        # 9. Resource-limit bomb (exceeds max_ast_nodes)
        with self.assertRaises(sbean.SBeanError) as ctx_res:
            sbean.validate_sbean(
                sbean.SAMPLE_SBEAN_O02_V1,
                limits={"max_ast_nodes": 5},
                contracts_path=self.contracts_path,
            )
        self.assertEqual(ctx_res.exception.rejection_category, "resource_limit_exceeded")

    def test_o02_unrestricted_hamming_le_k_and_unsupported_proof_strategy(self) -> None:
        # 1. Cert-free O02-1 (same 35 wires, NO cert block!) is verified directly in Lean 4.14.0
        #    via `checkTopKHammingLeK_sound` and binds the EXACT SAME `canonical_network_sha256`!
        sem_cert = semantic.verify_o02_topk_semantics(
            sbean.SAMPLE_SBEAN_O02_V1, replay_lean=False, contracts_path=self.contracts_path
        )
        no_cert_o02_1 = sbean.SAMPLE_SBEAN_O02_V1.split("  cert topk_cert {")[0] + "}\n"
        sem_ham = semantic.verify_o02_topk_semantics(
            no_cert_o02_1, replay_lean=True, contracts_path=self.contracts_path
        )
        self.assertEqual(sem_ham.status, "proved", sem_ham.detail)
        self.assertTrue(sem_ham.math_ok)
        self.assertEqual(sem_ham.derived_cost, 35)
        self.assertEqual(sem_ham.proof_strategy, "hamming_le_k")
        self.assertEqual(sem_ham.theorem, "RaceToZero.Families.ComparatorNetwork.checkTopKHammingLeK_sound")
        self.assertTrue(set(sem_ham.axioms).issubset(ALLOWED_AXIOMS), sem_ham.axioms)
        self.assertEqual(sem_ham.canonical_network_sha256, sem_cert.canonical_network_sha256)

        # 2. Genuinely non-split-merge O02-1 network (odd-even cross-wired 16-wire top-3, no cert):
        #    Take the 35-wire network and prepend a harmless cross-half comparator cmp(0, 15);
        #    (36 wires, breaks [0..7]/[8..15] split-merge separation) -> STILL proved via checkTopKHammingLeK_sound!
        non_split_merge = no_cert_o02_1.replace(
            "  network topk_net(width: 16, top_k: 3) {\n",
            "  network topk_net(width: 16, top_k: 3) {\n    cmp(0, 15);\n",
        )
        sem_nsm = semantic.verify_o02_topk_semantics(
            non_split_merge, replay_lean=True, contracts_path=self.contracts_path
        )
        self.assertEqual(sem_nsm.status, "proved", sem_nsm.detail)
        self.assertTrue(sem_nsm.math_ok)
        self.assertEqual(sem_nsm.derived_cost, 36)
        self.assertEqual(sem_nsm.proof_strategy, "hamming_le_k")
        self.assertTrue(set(sem_nsm.axioms).issubset(ALLOWED_AXIOMS), sem_nsm.axioms)

        # 3. Broken cert-free O02-1 network (missing final wire) -> mathematically_incorrect + counterexample!
        broken_o02_1 = no_cert_o02_1.replace("cmp(1, 2);\n  }", "\n  }", 1)
        sem_broken = semantic.verify_o02_topk_semantics(
            broken_o02_1, replay_lean=True, contracts_path=self.contracts_path
        )
        self.assertEqual(sem_broken.status, "failed")
        self.assertFalse(sem_broken.math_ok)
        self.assertEqual(sem_broken.rejection_category, "mathematically_incorrect")
        self.assertIn("counterexample", sem_broken.detail.lower())

        # 4. Valid uncertified O02-2 network (extractMax 32, 5 = 145 wires, NO cert block):
        #    Must NOT be accepted, and MUST be classified as unsupported_proof_strategy (NOT mathematically_incorrect)!
        wires_o02_2 = [(p, p + 1 + d) for p in range(5) for d in range(32 - p - 1)]
        net_lines_2 = "    " + "\n    ".join(
            " ".join(f"cmp({a}, {b});" for a, b in wires_o02_2[i : i + 8])
            for i in range(0, len(wires_o02_2), 8)
        )
        uncert_o02_2 = (
            "#@sbean version=2\n#@kind alg\n#@race O02\n#@spec_version 1\n#@case O02-2\n#@parent baseline\n"
            "alg o02_case2_uncert {\n"
            "  network topk_net(width: 32, top_k: 5) {\n"
            f"{net_lines_2}\n"
            "  }\n"
            "}\n"
        )
        sem_uncert2 = semantic.verify_o02_topk_semantics(
            uncert_o02_2, replay_lean=True, contracts_path=self.contracts_path
        )
        self.assertEqual(sem_uncert2.status, "failed")
        self.assertFalse(sem_uncert2.math_ok)
        self.assertEqual(sem_uncert2.rejection_category, "unsupported_proof_strategy")

    def test_while_tile_and_sort_expr_bounded_enablement(self) -> None:
        self.assertIn("WhileTileStmt", sbean.ALLOWED_BEAN_AST_NODES)
        self.assertIn("SortExpr", sbean.ALLOWED_BEAN_AST_NODES)
        self.assertEqual(len(sbean.ALLOWED_BEAN_AST_NODES), 30)
        for rej in ("OracleDecl", "OracleCallExpr", "AssumeClause", "RandExpr", "AbsentExpr"):
            self.assertNotIn(rej, sbean.ALLOWED_BEAN_AST_NODES)
            self.assertIn(rej, sbean.EXPLICITLY_REJECTED_BEAN_AST_NODES)

        # Bounded while_tile + sort_asc passes resource analysis and charges bounded ops
        bounded_src = (
            "#@sbean version=1\n#@kind bean\n#@race M03\n#@spec_version 1\n#@parent none\n"
            "bean test_bounded(x: i32[B, 4]) -> (y: i32[B, 4]) {\n"
            "  while_tile t in 0..4 (t < 4) {\n"
            "    let s = sort_asc(x)\n"
            "    y[0, 0] := s[0, 0]\n"
            "  }\n"
            "}\n"
        )
        rep = sbean.analyze_sbean_resources(bounded_src)
        self.assertTrue(rep["within_limits"], rep["violations"])
        self.assertGreaterEqual(rep["loop_nesting_depth"], 1)
        self.assertGreaterEqual(rep["max_loop_trip_product"], 4)
        self.assertGreater(rep["estimated_expanded_ops"], 0)

        # Unbounded / excessive while_tile fails closed
        unbounded_wt = bounded_src.replace("0..4", "0..N")
        rep_bad = sbean.analyze_sbean_resources(unbounded_wt)
        self.assertFalse(rep_bad["within_limits"])

        excessive_wt = bounded_src.replace("0..4", "0..5000")
        rep_hi = sbean.analyze_sbean_resources(excessive_wt)
        self.assertFalse(rep_hi["within_limits"])

    def test_kind_bound_parsing_and_fail_closed_gate(self) -> None:
        bound_sbean = (
            "#@sbean version=2\n"
            "#@kind bound\n"
            "#@race O02\n"
            "#@spec_version 1\n"
            "#@case O02-1\n"
            "#@parent none\n"
            "bound o02_demo_lb {\n"
            "  strategy exhaustive_finite;\n"
            '  admissible_space "o02-topk-v1:O02-1:all_valid_comparator_networks";\n'
            "  lower_bound 35;\n"
            '  witness "pending_external_review";\n'
            "}\n"
        )
        decl = sbean.parse_sbean_bound(bound_sbean)
        self.assertEqual(decl.strategy, "exhaustive_finite")
        self.assertEqual(decl.lower_bound, 35)

        gate = sbean.evaluate_bound_gate(bound_sbean)
        self.assertFalse(gate["accepted"])
        self.assertEqual(gate["status"], "disabled_pending_reviewed_verifier")
        self.assertEqual(gate["rejection_category"], "lower_bound_verifier_disabled")

        with self.assertRaises(sbean.SBeanError) as ctx_b:
            sbean.validate_sbean(bound_sbean, contracts_path=self.contracts_path)
        self.assertEqual(ctx_b.exception.rejection_category, "lower_bound_verifier_disabled")

        sem_b = semantic.verify_race_semantics("O02", bound_sbean, replay_lean=True)
        self.assertEqual(sem_b.status, "failed")
        self.assertFalse(sem_b.math_ok)
        self.assertEqual(sem_b.rejection_category, "lower_bound_verifier_disabled")

        # Invalid strategy rejected with line:col
        bad_strat = bound_sbean.replace("exhaustive_finite", "hand_waving")
        with self.assertRaises(sbean.SBeanError) as ctx_bs:
            sbean.parse_sbean_bound(bad_strat)
        self.assertIsNotNone(ctx_bs.exception.line)

    def test_dag_construct_parsing_and_acyclicity(self) -> None:
        valid_dag = (
            "#@sbean version=2\n#@kind alg\n#@race M03\n#@spec_version 1\n#@parent none\n"
            "alg demo_dag {\n"
            "  dag addsub(inputs: 4, outputs: 2) {\n"
            "    node t0 = add(in[0], in[1]);\n"
            "    node t1 = sub(t0, in[2]);\n"
            "    node t2 = add(in[2], in[3]);\n"
            "    out [t1, t2];\n"
            "  }\n"
            "}\n"
        )
        mod = sbean.parse_sbean_alg(valid_dag)
        self.assertEqual(len(mod.decls), 1)
        # Cyclic / forward reference in dag rejected
        bad_dag = valid_dag.replace("node t0 = add(in[0], in[1]);", "node t0 = add(t1, in[1]);")
        with self.assertRaises(sbean.SBeanError) as ctx_d:
            sbean.parse_sbean_alg(bad_dag)
        self.assertIn("undefined or cyclic/forward", str(ctx_d.exception))


if __name__ == "__main__":
    unittest.main()
