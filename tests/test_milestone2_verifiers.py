# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""End-to-end Milestone 2 tests for bitdag, tropdag, and memsched (.sbean v2 -> IR -> Lean 4.14.0)."""

from __future__ import annotations

import json
from pathlib import Path
import tempfile
import unittest

from checkers.bean.sbean import (
    SBeanError,
    canonicalize_sbean,
    lower_sbean_to_race_ir,
    parse_sbean_alg,
    validate_sbean,
)
from checkers.replay import verify_sbean_bytes

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def _build_temp_open_races(tmp_dir: Path) -> Path:
    """Create a synthetic rtz-open-races-v1 fixture covering all 3 new families & modes."""
    # Bitwise 1: 3-input, 2-output nonlinear (half-adder-like + maj: out0 = x0^x1^x2, out1 = (x0&x1)|(x0&x2)|(x1&x2))
    tt_x0 = [(m >> 0) & 1 for m in range(8)]
    tt_x1 = [(m >> 1) & 1 for m in range(8)]
    tt_x2 = [(m >> 2) & 1 for m in range(8)]
    tt_parity = [a ^ b ^ c for a, b, c in zip(tt_x0, tt_x1, tt_x2)]
    tt_maj = [1 if (a + b + c) >= 2 else 0 for a, b, c in zip(tt_x0, tt_x1, tt_x2)]

    # Bitwise 2: 2-input total-op mode (out0 = ~(x0 ^ x1))
    tt_xnor = [1 ^ (((m >> 0) & 1) ^ ((m >> 1) & 1)) for m in range(4)]

    # Tropical 1: min_plus 2x3 matrix with none (+inf)
    # row0(x) = min(x0 + 3, x1 + 5)
    # row1(x) = min(x0 + 7, x1 + 9)
    # Common shift trick: t0 = add(x0, 3); t1 = add(x1, 5); t2 = min(t0, t1); t3 = add(t2, 4) -> 4 ops vs 6 naive!
    trop_min_mat = [[3, 5, None], [7, 9, None]]

    # Tropical 2: max_plus 2x3 matrix with none (-inf)
    # row0(x) = max(x0 - 2, x2 + 4)
    # row1(x) = max(x1 + 1, x2 + 6)
    trop_max_mat = [[-2, None, 4], [None, 1, 6]]

    # MemSched: diamond DAG: 0(in), 1(in), 2(deps=[0,1]), 3(deps=[0]), 4(deps=[2,3], out)
    # With capacity=3, load_cost=5, store_cost=5, recompute_cost=1:
    # allow_recompute=true lets node 0 be evicted & reloaded OR node 3 recomputed cheaper when node 2 needs room.
    diamond_nodes = [
        {"id": 0, "deps": [], "is_input": True, "is_output": False},
        {"id": 1, "deps": [], "is_input": True, "is_output": False},
        {"id": 2, "deps": [0, 1], "is_input": False, "is_output": False},
        {"id": 3, "deps": [0, 2], "is_input": False, "is_output": False},
        {"id": 4, "deps": [2, 3], "is_input": False, "is_output": True},
    ]

    doc = {
        "schema_version": "rtz-open-races-v1",
        "races": [
            {
                "race_id": "CL91",
                "spec_version": 1,
                "slug": "cl91-v1",
                "activation_status": "open",
                "source": "classical",
                "checker_family": "BitwiseCircuit",
                "alg_block": "bitdag",
                "alg_submode": "nonlinear",
                "accepted_kinds": ["alg"],
                "requires_backward": False,
                "production_clearance": "cleared_clean_room_apache2",
                "cases": [
                    {
                        "case_id": "CL91-1",
                        "spec_data": {
                            "num_inputs": 3,
                            "max_ops": 32,
                            "cost_mode": "nonlinear",
                            "target_truth_tables": [tt_parity, tt_maj],
                        },
                    }
                ],
            },
            {
                "race_id": "CL92",
                "spec_version": 1,
                "slug": "cl92-v1",
                "activation_status": "open",
                "source": "classical",
                "checker_family": "BitwiseCircuit",
                "alg_block": "bitdag",
                "alg_submode": "total",
                "accepted_kinds": ["alg"],
                "requires_backward": False,
                "production_clearance": "cleared_clean_room_apache2",
                "cases": [
                    {
                        "case_id": "CL92-1",
                        "spec_data": {
                            "num_inputs": 2,
                            "max_ops": 16,
                            "cost_mode": "total",
                            "target_truth_tables": [tt_xnor],
                        },
                    }
                ],
            },
            {
                "race_id": "CL93",
                "spec_version": 1,
                "slug": "cl93-v1",
                "activation_status": "open",
                "source": "classical",
                "checker_family": "TropicalCircuit",
                "alg_block": "tropdag",
                "alg_submode": "min_plus",
                "accepted_kinds": ["alg"],
                "requires_backward": False,
                "production_clearance": "cleared_clean_room_apache2",
                "cases": [
                    {
                        "case_id": "CL93-1",
                        "spec_data": {
                            "num_inputs": 3,
                            "max_ops": 32,
                            "max_const_abs": 10000,
                            "semiring": "min_plus",
                            "target_matrix": trop_min_mat,
                        },
                    }
                ],
            },
            {
                "race_id": "CL94",
                "spec_version": 1,
                "slug": "cl94-v1",
                "activation_status": "open",
                "source": "classical",
                "checker_family": "TropicalCircuit",
                "alg_block": "tropdag",
                "alg_submode": "max_plus",
                "accepted_kinds": ["alg"],
                "requires_backward": False,
                "production_clearance": "cleared_clean_room_apache2",
                "cases": [
                    {
                        "case_id": "CL94-1",
                        "spec_data": {
                            "num_inputs": 3,
                            "max_ops": 32,
                            "max_const_abs": 10000,
                            "semiring": "max_plus",
                            "target_matrix": trop_max_mat,
                        },
                    }
                ],
            },
            {
                "race_id": "CL95",
                "spec_version": 1,
                "slug": "cl95-v1",
                "activation_status": "open",
                "source": "classical",
                "checker_family": "MemorySchedule",
                "alg_block": "memsched",
                "alg_submode": None,
                "accepted_kinds": ["alg"],
                "requires_backward": False,
                "production_clearance": "cleared_clean_room_apache2",
                "cases": [
                    {
                        "case_id": "CL95-1",
                        "spec_data": {
                            "num_nodes": 5,
                            "capacity": 3,
                            "allow_recompute": False,
                            "max_instrs": 32,
                            "load_cost": 5,
                            "store_cost": 5,
                            "recompute_cost": 1,
                            "nodes": diamond_nodes,
                        },
                    },
                    {
                        "case_id": "CL95-2",
                        "spec_data": {
                            "num_nodes": 5,
                            "capacity": 3,
                            "allow_recompute": True,
                            "max_instrs": 32,
                            "load_cost": 5,
                            "store_cost": 5,
                            "recompute_cost": 1,
                            "nodes": diamond_nodes,
                        },
                    },
                ],
            },
        ],
    }
    target = tmp_dir / "open_races.json"
    target.write_text(json.dumps(doc, indent=2) + "\n", encoding="utf-8")
    return target


class TestMilestone2Verifiers(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.tmp_dir = Path(self._tmp.name)
        self.open_races_path = _build_temp_open_races(self.tmp_dir)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def _replay(self, text: str) -> dict:
        return verify_sbean_bytes(
            text.encode("utf-8"),
            require_hard_isolation=False,
            require_cgroup_limits=False,
            open_races_path=self.open_races_path,
        )

    def test_bitdag_nonlinear_baseline_improved_and_invalid_lean_replay(self) -> None:
        # Baseline: 5 nonlinear gates (3 AND + 2 OR for majority, 2 XOR for parity)
        baseline = """#@sbean version=2
#@kind alg
#@race CL91
#@spec_version 1
#@case CL91-1
#@parent none
alg main {
  bitdag main(inputs: 3, outputs: 2, cost_mode: nonlinear) {
    t0 = xor(x0, x1);
    t1 = xor(t0, x2);
    t2 = and(x0, x1);
    t3 = and(x0, x2);
    t4 = and(x1, x2);
    t5 = or(t2, t3);
    t6 = or(t5, t4);
    out[0] = t1;
    out[1] = t6;
  }
}
"""
        # Improved: maj = (x0 & x1) | ((x0 ^ x1) & x2) -> 3 nonlinear gates!
        improved = """#@sbean version=2
#@kind alg
#@race CL91
#@spec_version 1
#@case CL91-1
#@parent baseline
alg main {
  bitdag main(inputs: 3, outputs: 2, cost_mode: nonlinear) {
    t0 = xor(x0, x1);
    t1 = xor(t0, x2);
    t2 = and(x0, x1);
    t3 = and(t0, x2);
    t4 = or(t2, t3);
    out[1] = t4;
    out[0] = t1;
  }
}
"""
        # Semantically wrong (outputs swapped!)
        wrong = improved.replace("out[1] = t4;\n    out[0] = t1;", "out[0] = t4;\n    out[1] = t1;")

        # Canonicalization round-trip stability
        canon_txt, canon_sha = canonicalize_sbean(improved)
        self.assertEqual(canonicalize_sbean(canon_txt)[1], canon_sha)
        self.assertTrue(validate_sbean(improved, open_races_path=self.open_races_path).valid)

        r_base = self._replay(baseline)
        self.assertTrue(r_base["accepted"], r_base)
        self.assertEqual(r_base["cost"], 5)
        self.assertEqual(r_base["theorem"], "RaceToZero.Families.BitwiseCircuit.checkBitDAG_sound")
        self.assertTrue(set(r_base["axioms"]) <= ALLOWED_AXIOMS)

        r_imp = self._replay(improved)
        self.assertTrue(r_imp["accepted"], r_imp)
        self.assertEqual(r_imp["cost"], 3)
        self.assertLess(r_imp["cost"], r_base["cost"])
        self.assertTrue(set(r_imp["axioms"]) <= ALLOWED_AXIOMS)

        r_bad = self._replay(wrong)
        self.assertFalse(r_bad["accepted"])
        self.assertEqual(r_bad["rejection_category"], "mathematically_incorrect")
        self.assertTrue(set(r_bad["axioms"]) <= ALLOWED_AXIOMS)

    def test_bitdag_total_mode_with_const_and_not(self) -> None:
        xnor = """#@sbean version=2
#@kind alg
#@race CL92
#@spec_version 1
#@case CL92-1
#@parent none
alg main {
  bitdag main(inputs: 2, outputs: 1, cost_mode: total) {
    t0 = xor(x0, x1);
    t1 = const(1);
    t2 = xor(t0, t1);
    out[0] = t2;
  }
}
"""
        xnor_imp = """#@sbean version=2
#@kind alg
#@race CL92
#@spec_version 1
#@case CL92-1
#@parent baseline
alg main {
  bitdag main(inputs: 2, outputs: 1, cost_mode: total) {
    t0 = xor(x0, x1);
    t1 = not(t0);
    out[0] = t1;
  }
}
"""
        r1 = self._replay(xnor)
        self.assertTrue(r1["accepted"], r1)
        self.assertEqual(r1["cost"], 3)
        r2 = self._replay(xnor_imp)
        self.assertTrue(r2["accepted"], r2)
        self.assertEqual(r2["cost"], 2)
        self.assertTrue(set(r2["axioms"]) <= ALLOWED_AXIOMS)

    def test_tropdag_min_plus_and_max_plus_lean_replay(self) -> None:
        min_naive = """#@sbean version=2
#@kind alg
#@race CL93
#@spec_version 1
#@case CL93-1
#@parent none
alg main {
  tropdag main(inputs: 3, outputs: 2, semiring: min_plus) {
    t0 = add(x0, 3);
    t1 = add(x1, 5);
    t2 = min(t0, t1);
    t3 = add(x0, 7);
    t4 = add(x1, 9);
    t5 = min(t3, t4);
    out[0] = t2;
    out[1] = t5;
  }
}
"""
        min_factored = """#@sbean version=2
#@kind alg
#@race CL93
#@spec_version 1
#@case CL93-1
#@parent baseline
alg main {
  tropdag main(inputs: 3, outputs: 2, semiring: min_plus) {
    t0 = add(x0, 3);
    t1 = add(x1, 5);
    t2 = min(t0, t1);
    t3 = add(t2, 4);
    out[0] = t2;
    out[1] = t3;
  }
}
"""
        min_wrong = min_factored.replace("add(t2, 4)", "add(t2, 5)")

        max_valid = """#@sbean version=2
#@kind alg
#@race CL94
#@spec_version 1
#@case CL94-1
#@parent none
alg main {
  tropdag main(inputs: 3, outputs: 2, semiring: max_plus) {
    t0 = add(x0, -2);
    t1 = add(x2, 4);
    t2 = max(t0, t1);
    t3 = add(x1, 1);
    t4 = add(t1, 2);
    t5 = max(t3, t4);
    out[0] = t2;
    out[1] = t5;
  }
}
"""
        r_mn = self._replay(min_naive)
        self.assertTrue(r_mn["accepted"], r_mn)
        self.assertEqual(r_mn["cost"], 6)
        self.assertEqual(r_mn["theorem"], "RaceToZero.Families.TropicalCircuit.checkMinPlusDAG_sound")

        r_mf = self._replay(min_factored)
        self.assertTrue(r_mf["accepted"], r_mf)
        self.assertEqual(r_mf["cost"], 4)
        self.assertTrue(set(r_mf["axioms"]) <= ALLOWED_AXIOMS)

        r_mw = self._replay(min_wrong)
        self.assertFalse(r_mw["accepted"])
        self.assertEqual(r_mw["rejection_category"], "mathematically_incorrect")
        self.assertTrue(set(r_mw["axioms"]) <= ALLOWED_AXIOMS)

        r_mx = self._replay(max_valid)
        self.assertTrue(r_mx["accepted"], r_mx)
        self.assertEqual(r_mx["cost"], 6)
        self.assertEqual(r_mx["theorem"], "RaceToZero.Families.TropicalCircuit.checkMaxPlusDAG_sound")
        self.assertTrue(set(r_mx["axioms"]) <= ALLOWED_AXIOMS)

    def test_memsched_valid_capacity_dep_recompute_and_missing_output(self) -> None:
        valid_no_recomp = """#@sbean version=2
#@kind alg
#@race CL95
#@spec_version 1
#@case CL95-1
#@parent none
alg main {
  memsched main(capacity: 3, allow_recompute: false) {
    load(0);
    load(1);
    compute(2);
    evict(1);
    compute(3);
    evict(0);
    compute(4);
    store(4);
  }
}
"""
        cap_overflow = """#@sbean version=2
#@kind alg
#@race CL95
#@spec_version 1
#@case CL95-1
#@parent none
alg main {
  memsched main(capacity: 3, allow_recompute: false) {
    load(0);
    load(1);
    compute(2);
    compute(3);
    store(3);
  }
}
"""
        missing_dep = """#@sbean version=2
#@kind alg
#@race CL95
#@spec_version 1
#@case CL95-1
#@parent none
alg main {
  memsched main(capacity: 3, allow_recompute: false) {
    load(0);
    compute(2);
    store(2);
  }
}
"""
        missing_output = """#@sbean version=2
#@kind alg
#@race CL95
#@spec_version 1
#@case CL95-1
#@parent none
alg main {
  memsched main(capacity: 3, allow_recompute: false) {
    load(0);
    load(1);
    compute(2);
    evict(1);
    compute(3);
    evict(0);
    compute(4);
  }
}
"""
        dup_recomp_disallowed = """#@sbean version=2
#@kind alg
#@race CL95
#@spec_version 1
#@case CL95-1
#@parent none
alg main {
  memsched main(capacity: 3, allow_recompute: false) {
    load(0);
    load(1);
    compute(2);
    evict(2);
    compute(2);
    evict(1);
    compute(3);
    evict(0);
    compute(4);
    store(4);
  }
}
"""
        dup_recomp_allowed = dup_recomp_disallowed.replace(
            "#@case CL95-1", "#@case CL95-2"
        ).replace(
            "allow_recompute: false", "allow_recompute: true"
        )

        r_ok = self._replay(valid_no_recomp)
        self.assertTrue(r_ok["accepted"], r_ok)
        self.assertEqual(r_ok["cost"], 15)  # 2*5 loads + 1*5 store
        self.assertEqual(r_ok["theorem"], "RaceToZero.Families.MemorySchedule.checkMemSchedule_sound")
        self.assertTrue(set(r_ok["axioms"]) <= ALLOWED_AXIOMS)

        for label, bad in [
            ("capacity overflow", cap_overflow),
            ("missing dep", missing_dep),
            ("missing output", missing_output),
            ("dup compute disallowed", dup_recomp_disallowed),
        ]:
            rb = self._replay(bad)
            self.assertFalse(rb["accepted"], f"{label} should fail")
            self.assertEqual(rb["rejection_category"], "mathematically_incorrect", label)
            self.assertTrue(set(rb["axioms"]) <= ALLOWED_AXIOMS, label)

        r_recomp = self._replay(dup_recomp_allowed)
        self.assertTrue(r_recomp["accepted"], r_recomp)
        self.assertEqual(r_recomp["cost"], 16)  # 2*5 loads + 1*5 store + 1*1 recompute

    def test_parser_bounds_and_adversarial_rejections(self) -> None:
        base_bit = """#@sbean version=2
#@kind alg
#@race CL91
#@spec_version 1
#@case CL91-1
#@parent none
alg main {
  bitdag main(inputs: 2, outputs: 2, cost_mode: nonlinear) {
    t0 = xor(x0, x1);
    t1 = const(1);
    out[0] = t0;
    out[1] = t1;
  }
}
"""
        base_trop = """#@sbean version=2
#@kind alg
#@race CL93
#@spec_version 1
#@case CL93-1
#@parent none
alg main {
  tropdag main(inputs: 2, outputs: 1, semiring: min_plus) {
    t0 = add(x0, 1);
    t1 = min(t0, x1);
    out[0] = t1;
  }
}
"""
        base_mem = """#@sbean version=2
#@kind alg
#@race CL95
#@spec_version 1
#@case CL95-1
#@parent none
alg main {
  memsched main(capacity: 3, allow_recompute: false) {
    load(0);
    store(0);
  }
}
"""
        many_bit_ops = "\n".join(f"    t{i} = const(0);" for i in range(257))
        many_mem_ops = "\n".join("    load(0);" for _ in range(513))
        bad_cases = [
            ("bitdag unknown op", base_bit.replace("xor(", "nand(")),
            ("bitdag out-of-order tmp", base_bit.replace("t1 = const(1);", "t2 = const(1);")),
            ("bitdag leading zero tmp", base_bit.replace("t0 = xor", "t00 = xor")),
            ("bitdag leading zero var", base_bit.replace("x0", "x00")),
            ("bitdag forward ref", base_bit.replace("const(1)", "not(t1)")),
            ("bitdag input oob", base_bit.replace("x1", "x2")),
            ("bitdag const 2", base_bit.replace("const(1)", "const(2)")),
            ("bitdag dup out", base_bit.replace("out[1] = t1;", "out[0] = t1;")),
            ("bitdag missing out", base_bit.replace("    out[1] = t1;\n", "")),
            ("bitdag op after out", base_bit.replace("out[1] = t1;", "t2 = not(t0);\n    out[1] = t2;")),
            ("bitdag inputs=9", base_bit.replace("inputs: 2", "inputs: 9")),
            ("bitdag outputs=17", base_bit.replace("outputs: 2", "outputs: 17")),
            ("bitdag 257 ops", f"#@sbean version=2\n#@kind alg\n#@race CL91\n#@spec_version 1\n#@case CL91-1\n#@parent none\nalg main {{\n  bitdag main(inputs: 1, outputs: 1, cost_mode: total) {{\n{many_bit_ops}\n    out[0] = x0;\n  }}\n}}\n"),
            ("tropdag max in min_plus", base_trop.replace("min(", "max(")),
            ("tropdag min in max_plus", base_trop.replace("min_plus", "max_plus")),
            ("tropdag const 10001", base_trop.replace("add(x0, 1)", "add(x0, 10001)")),
            ("tropdag const -10001", base_trop.replace("add(x0, 1)", "add(x0, -10001)")),
            ("tropdag inputs=17", base_trop.replace("inputs: 2", "inputs: 17")),
            ("memsched unknown op", base_mem.replace("load(0)", "prefetch(0)")),
            ("memsched cap=0", base_mem.replace("capacity: 3", "capacity: 0")),
            ("memsched cap=65", base_mem.replace("capacity: 3", "capacity: 65")),
            ("memsched id=256", base_mem.replace("load(0)", "load(256)")),
            ("memsched empty", base_mem.replace("    load(0);\n    store(0);\n", "")),
            ("memsched 513 instrs", f"#@sbean version=2\n#@kind alg\n#@race CL95\n#@spec_version 1\n#@case CL95-1\n#@parent none\nalg main {{\n  memsched main(capacity: 3, allow_recompute: false) {{\n{many_mem_ops}\n  }}\n}}\n"),
            ("path traversal injection", base_mem.replace("load(0);", "load(0); // ..")),
            ("import injection", base_mem.replace("load(0);", "import os;")),
            ("oracle injection", base_bit.replace("xor(", "oracle(")),
        ]
        for label, bad in bad_cases:
            with self.assertRaises(SBeanError, msg=label):
                parse_sbean_alg(bad)

        # Header/spec mismatches fail closed through verify_sbean_bytes
        for label, bad in [
            ("cost_mode mismatch", base_bit.replace("cost_mode: nonlinear", "cost_mode: total")),
            ("semiring mismatch", base_trop.replace("min_plus", "max_plus").replace("min(", "max(")),
            ("capacity mismatch", base_mem.replace("capacity: 3", "capacity: 4")),
            ("allow_recompute mismatch", base_mem.replace("allow_recompute: false", "allow_recompute: true")),
        ]:
            rec = self._replay(bad)
            self.assertFalse(rec["accepted"], label)

    def test_zero_op_wire_through_bitdag_and_tropdag(self) -> None:
        # 0-op bitdag and tropdag are explicitly allowed by frozen grammar.
        bit0 = """#@sbean version=2
#@kind alg
#@race CL92
#@spec_version 1
#@case CL92-1
#@parent none
alg main {
  bitdag main(inputs: 2, outputs: 1, cost_mode: total) {
    out[0] = x0;
  }
}
"""
        ir = lower_sbean_to_race_ir(bit0, open_races_path=self.open_races_path)
        self.assertEqual(ir.ir_dict["plan"]["ops"], [])
        self.assertEqual(ir.ir_dict["plan"]["out"], [0])
        # Semantically wrong for XNOR target -> Lean proves false!
        rec = self._replay(bit0)
        self.assertFalse(rec["accepted"])
        self.assertEqual(rec["rejection_category"], "mathematically_incorrect")
        self.assertTrue(set(rec["axioms"]) <= ALLOWED_AXIOMS)


if __name__ == "__main__":
    unittest.main()
