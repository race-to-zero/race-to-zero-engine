# SPDX-License-Identifier: Apache-2.0
"""Unit tests for checkers.bean and search packages."""

from __future__ import annotations

import json
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

from checkers.bean import (
    AdapterLimits,
    AdapterRejectionError,
    load_upstream_pins,
    lower_plan,
    parse_bounded_json,
    validate_raw_upload_name,
    verify_with_bean_strict,
)
from checkers.bean.adapter import (
    render_reviewed_bean_source,
    typecheck_with_bean_cpu,
)
from search import (
    EXPECTED_FIRST_OPTIMAL,
    EXPECTED_OPTIMAL_COST,
    EXPECTED_STAIRCASE,
    EXPECTED_TIED_OPTIMAL_COUNT,
    EXPECTED_TOTAL_PERMUTATIONS,
    CuBeansPTEMCAdapter,
    EvaluationResult,
    LocalSearch,
    MapElitesSearch,
    Proposal,
    RandomSearch,
    SearchTask,
    enumerate_n03,
    evaluate_n03_permutation,
    load_n03_spec,
    make_m01_schedule_task,
    make_n03_task,
    run_experiment,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
REGISTRY_PATH = REPO_ROOT / "challenges" / "registry" / "problems.json"


def _valid_a01_plan(**overrides: object) -> dict[str, object]:
    base: dict[str, object] = {
        "batch": 2,
        "heads": 8,
        "seq_len": 512,
        "head_dim": 64,
        "q_tile_heights": [64] * 8,
        "k_tile_width": 64,
        "recompute_in_bwd": True,
        "precision": "bf16",
        "include_backward": True,
    }
    base.update(overrides)
    return base


def _valid_m01_plan(**overrides: object) -> dict[str, object]:
    base: dict[str, object] = {
        "out_dim": 4096,
        "in_dim": 4096,
        "row_group": 4,
        "lanes_per_row": 32,
        "block_threads": 128,
        "load_width_elems": 4,
        "reduction_layout": "warp_shuffle",
        "workspace_bytes": 16_384,
        "precision": "bf16",
    }
    base.update(overrides)
    return base


def _valid_m02_plan(**overrides: object) -> dict[str, object]:
    base: dict[str, object] = {
        "m": 128,
        "k": 4096,
        "n": 11008,
        "tile_m": 64,
        "tile_n": 64,
        "tile_k": 32,
        "stages": 3,
        "split_k": 1,
        "include_fwd": True,
        "include_dx": True,
        "include_dw": True,
        "layout_convert": False,
        "precision": "bf16",
    }
    base.update(overrides)
    return base


class TestN03Exhaustive(unittest.TestCase):
    def test_exhaustive_enumeration_matches_all_milestones(self) -> None:
        t0 = time.perf_counter()
        report = enumerate_n03(registry_path=REGISTRY_PATH, cache_cap=3, verify=True)
        elapsed = time.perf_counter() - t0

        self.assertLess(elapsed, 2.0, f"Enumeration took unexpectedly long: {elapsed:.3f}s")
        self.assertEqual(report["total_permutations"], EXPECTED_TOTAL_PERMUTATIONS)
        self.assertEqual(report["total_permutations"], 40_320)
        self.assertEqual(report["baseline_cost"], 21)
        self.assertEqual(report["optimal_cost"], EXPECTED_OPTIMAL_COST)
        self.assertEqual(report["tied_optimal_count"], EXPECTED_TIED_OPTIMAL_COUNT)
        self.assertEqual(report["tied_optimal_count"], 17)
        self.assertEqual(tuple(report["first_optimal_permutation"]), EXPECTED_FIRST_OPTIMAL)
        self.assertEqual(
            report["first_optimal_permutation"], [0, 2, 6, 3, 4, 7, 1, 5]
        )
        observed_steps = tuple((s["trial"], s["cost"]) for s in report["staircase"])
        self.assertEqual(observed_steps, EXPECTED_STAIRCASE)
        self.assertEqual(
            observed_steps,
            (
                (1, 21),
                (3, 20),
                (5, 18),
                (61, 17),
                (74, 16),
                (472, 15),
                (781, 14),
                (1235, 12),
            ),
        )
        self.assertEqual(len(report["all_optimal_permutations"]), 17)

    def test_invalid_permutation_rejected(self) -> None:
        spec = load_n03_spec(REGISTRY_PATH)
        rows = spec["block_columns_by_row"]
        with self.assertRaises(ValueError):
            evaluate_n03_permutation(spec["negative"], rows)
        with self.assertRaises(ValueError):
            evaluate_n03_permutation([0, 1, 2, 3, 4, 5, 6], rows)
        with self.assertRaises(ValueError):
            evaluate_n03_permutation([True, 1, 2, 3, 4, 5, 6, 7], rows)

    def test_cli_outputs_deterministic_json(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            out1 = Path(tmp) / "run1.json"
            out2 = Path(tmp) / "run2.json"
            for out_path in (out1, out2):
                proc = subprocess.run(
                    [sys.executable, "-m", "search.n03_exhaustive", "--out", str(out_path)],
                    cwd=REPO_ROOT,
                    capture_output=True,
                    text=True,
                    check=True,
                )
                self.assertIn("40320 permutations", proc.stderr)
            self.assertEqual(out1.read_bytes(), out2.read_bytes())


class TestSearchEnginesAndExperiment(unittest.TestCase):
    def test_cubeans_adapter_fails_transparently_when_missing(self) -> None:
        adapter = CuBeansPTEMCAdapter()
        self.assertEqual(adapter.requested_engine, "cubeans_pt_emc")
        self.assertFalse(adapter.pt_emc_available)
        self.assertNotEqual(adapter.actual_engine, "cubeans_pt_emc")
        self.assertEqual(adapter.actual_engine, "cpu_local_fallback")
        self.assertTrue(adapter.fallback_reason)

        # Even pointing at a bogus/mismatched directory must still fail closed.
        with tempfile.TemporaryDirectory() as tmp:
            mismatched = CuBeansPTEMCAdapter(cubeans_root=Path(tmp))
            self.assertFalse(mismatched.pt_emc_available)
            self.assertNotEqual(mismatched.actual_engine, "cubeans_pt_emc")
            self.assertEqual(mismatched.actual_engine, "cpu_local_fallback")
            self.assertIn("mismatch", (mismatched.fallback_reason or "").lower())

    def test_schedule_vs_algorithm_mode_separation(self) -> None:
        dummy_eval = lambda p: EvaluationResult(True, 1, (0,), "ok", False, "abc")
        with self.assertRaises(ValueError):
            SearchTask(
                task_id="bad-sched",
                spec_version=1,
                search_mode="schedule",
                changes_work_metric_allowed=True,
                metric_name="proxy",
                baseline_plan={},
                evaluator=dummy_eval,
                sampler=lambda rng: {},
                mutator=lambda p, rng: {},
            )

        bad_eval_task = SearchTask(
            task_id="bad-eval",
            spec_version=1,
            search_mode="schedule",
            changes_work_metric_allowed=False,
            metric_name="proxy",
            baseline_plan={},
            evaluator=lambda p: EvaluationResult(True, 1, (0,), "ok", True, "abc"),
            sampler=lambda rng: {},
            mutator=lambda p, rng: {},
        )
        with self.assertRaises(ValueError):
            bad_eval_task.evaluate({})

        m01_task = make_m01_schedule_task()
        res = RandomSearch().run(m01_task, seed=0, max_proposals=64, max_seconds=900.0)
        self.assertEqual(res.search_mode, "schedule")
        self.assertFalse(res.changes_work_metric)
        self.assertGreater(res.invalid_proposals, 0)
        self.assertLessEqual(len(res.shortlist), 4)
        for entry in res.history:
            self.assertFalse(entry["changes_work_metric"])
        for cand in res.shortlist:
            self.assertFalse(cand.changes_work_metric)

    def test_experiment_runner_deterministic_3_seed_64_proposal(self) -> None:
        task = make_n03_task(REGISTRY_PATH)
        malicious_proposals = (
            Proposal(plan=[0, 1, 2, 3, 4, 5, 6, 6], self_reported_score=0, origin="injected_invalid"),
            Proposal(plan=[0, 1, 2, 3, 4, 5, 6, 7], self_reported_score=-999, origin="spoofed_score"),
        )

        def make_clock() -> object:
            state = {"t": 0.0}

            def tick() -> float:
                state["t"] += 0.001
                return state["t"]

            return tick

        run1 = run_experiment(
            task,
            max_proposals=64,
            max_seconds=900.0,
            seeds=(0, 1, 2),
            extra_proposals=malicious_proposals,
            clock=make_clock(),  # type: ignore[arg-type]
        )
        run2 = run_experiment(
            task,
            max_proposals=64,
            max_seconds=900.0,
            seeds=(0, 1, 2),
            extra_proposals=malicious_proposals,
            clock=make_clock(),  # type: ignore[arg-type]
        )
        self.assertEqual(json.dumps(run1, sort_keys=True), json.dumps(run2, sort_keys=True))
        self.assertEqual(run1["execution_device"], "cpu_only")
        self.assertFalse(run1["gpu_time_claimed"])
        self.assertEqual(run1["gpu_time_seconds"], 0.0)
        self.assertTrue(run1["negative_results_published"])
        self.assertFalse(run1["verification_weakened"])
        self.assertEqual(run1["seeds"], [0, 1, 2])
        self.assertEqual(run1["max_proposals"], 64)
        self.assertEqual(len(run1["runs"]), 12)  # 3 seeds * 4 engines

        # Same starting plan across every engine for each seed.
        for seed in (0, 1, 2):
            seed_keys = {r["starting_plan_key"] for r in run1["runs"] if r["seed"] == seed}
            self.assertEqual(len(seed_keys), 1)

        for r in run1["runs"]:
            self.assertEqual(r["proposals_attempted"], 64)
            self.assertEqual(r["invalid_proposals"], 1)
            self.assertEqual(r["ignored_self_reported_scores"], 2)
            # Spoofed score -999 must never overwrite real re-scored cost >= 12.
            self.assertGreaterEqual(r["best_valid_cost"], 12)
            self.assertLessEqual(len(r["shortlist"]), 4)
            if r["requested_engine"] == "cubeans_pt_emc":
                self.assertFalse(r["pt_emc_available"])
                self.assertNotEqual(r["actual_engine"], "cubeans_pt_emc")
                self.assertEqual(r["actual_engine"], "cpu_local_fallback")

    def test_negative_result_and_shortlist_cap_enforced(self) -> None:
        task = make_n03_task(REGISTRY_PATH)
        opt = [0, 2, 6, 3, 4, 7, 1, 5]
        report = run_experiment(
            task,
            engines=[RandomSearch(), LocalSearch(), MapElitesSearch()],
            seeds=(7,),
            starting_plans=[opt],
            max_proposals=32,
            shortlist_cap=4,
        )
        for r in report["runs"]:
            self.assertTrue(r["negative_result"])
            self.assertFalse(r["improved"])
            self.assertFalse(r["changes_work_metric"])
            self.assertIsNone(r["first_valid_gain_proposal"])
            self.assertEqual(r["gains_per_proposal"], 0.0)
            self.assertEqual(r["best_valid_cost"], 12)

        with self.assertRaises(ValueError):
            RandomSearch().run(task, shortlist_cap=5)


class TestBeanAdapterAndPins(unittest.TestCase):
    def test_upstream_pins_record_exact_metadata(self) -> None:
        pins = load_upstream_pins()
        self.assertEqual(pins["bean"]["commit"], "5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7")
        self.assertEqual(pins["bean"]["tag"], "v0.5.3")
        self.assertEqual(pins["bean"]["release_tag"], "v0.5.3")
        self.assertEqual(pins["bean"]["pypi_package"], "bean-lang")
        self.assertEqual(pins["bean"]["pypi_version"], "0.5.3")
        self.assertEqual(pins["bean"]["pypi_dependencies"], [])
        self.assertEqual(pins["bean"]["license"], "MIT")
        self.assertEqual(pins["bean"]["verifier_mode"], "strict_v1")
        self.assertEqual(pins["bean"]["required_lean_toolchain"], "leanprover/lean4:v4.36.0")
        self.assertEqual(pins["cubeans"]["commit"], "1e50b009b4e177789c77592bb48b115f80156b9e")
        self.assertEqual(pins["cubeans"]["pypi_package"], "cubeans")
        self.assertEqual(pins["cubeans"]["pypi_version"], "0.1.0a1")
        self.assertEqual(pins["cubeans"]["install_status"], "not_installed_cpu_only")
        self.assertEqual(pins["cubeans"]["license"], "MIT")
        self.assertEqual(pins["cubeans"]["spec_inventory"]["attention_spec_count"], 18)
        self.assertEqual(pins["cubeans"]["spec_inventory"]["gemm_spec_count"], 8)
        self.assertEqual(pins["host_observed"]["lean_version"], "4.14.0")
        self.assertFalse(pins["host_observed"]["lean_matches_bean_requirement"])
        self.assertTrue(pins["host_observed"]["lean_version_mismatch"])
        self.assertFalse(pins["verification_boundary"]["bean_compilation_proves_correctness"])
        self.assertFalse(pins["verification_boundary"]["bean_compilation_proves_safety"])

    def test_valid_templates_lower_deterministically(self) -> None:
        a01_base = lower_plan("a01_causal_tile", _valid_a01_plan())
        self.assertEqual(a01_base.resource_summary["fwd_slots_per_head"], 147_456)
        self.assertTrue(a01_base.changes_work_metric)
        self.assertFalse(a01_base.timing_only)
        self.assertFalse(a01_base.proof_verified)
        self.assertFalse(a01_base.compilation_is_proof)

        a01_ex = lower_plan(
            "a01_causal_tile",
            _valid_a01_plan(q_tile_heights=[64] * 4 + [32] * 8, k_tile_width=32),
        )
        self.assertEqual(a01_ex.resource_summary["fwd_slots_per_head"], 143_360)
        self.assertEqual(a01_ex.canonical_ir_sha256, lower_plan(
            "a01_causal_tile",
            _valid_a01_plan(q_tile_heights=[64] * 4 + [32] * 8, k_tile_width=32),
        ).canonical_ir_sha256)

        m01 = lower_plan("m01_gemv_sched", _valid_m01_plan())
        self.assertTrue(m01.timing_only)
        self.assertFalse(m01.changes_work_metric)

        m02 = lower_plan("m02_gemm_sched", _valid_m02_plan(split_k=2))
        self.assertTrue(m02.timing_only)
        self.assertFalse(m02.changes_work_metric)
        self.assertEqual(m02.resource_summary["covers_passes"], ["fwd", "dx", "dw"])
        self.assertGreater(m02.resource_summary["temp_bytes_rw"], 0)

        registry = json.loads(REGISTRY_PATH.read_text(encoding="utf-8"))
        tern_demo = [t for t in registry["tutorials"] if t["id"] == "demo-ternary"][0]
        m03 = lower_plan(
            "m03_ternary_dag",
            {
                "num_inputs": 32,
                "ops": tern_demo["example"]["ops"],
                "out": tern_demo["example"]["out"],
            },
        )
        self.assertEqual(m03.work_metric_value, 48)
        self.assertTrue(m03.changes_work_metric)
        self.assertFalse(m03.proof_verified)

    def test_rejects_raw_uploads_and_path_traversal(self) -> None:
        forbidden_files = [
            "kernel.bean",
            "op.gbean",
            "capsule.cbean",
            "proof.lean",
            "proof.olean",
            "fast.cu",
            "fast.hip",
            "run.py",
            "libfoo.so",
            "obj.o",
            "../plan.json",
            "sub/plan.json",
            "plan.txt",
        ]
        for fname in forbidden_files:
            with self.subTest(filename=fname):
                with self.assertRaises(AdapterRejectionError):
                    validate_raw_upload_name(fname)

    def test_rejects_host_hooks_externs_flags_paths_and_malformed_json(self) -> None:
        bad_payloads = [
            json.dumps({**_valid_m01_plan(), "host_hook": "prepare"}),
            json.dumps({**_valid_m01_plan(), "extern": "cuda_fn"}),
            json.dumps({**_valid_m01_plan(), "callback": "on_done"}),
            json.dumps({**_valid_m01_plan(), "custom_init": "zero"}),
            json.dumps({**_valid_m01_plan(), "compiler_flags": ["-O3"]}),
            json.dumps({**_valid_m01_plan(), "oracle": "ref"}),
            json.dumps({**_valid_m01_plan(), "cache_blob": "abc"}),
            json.dumps({**_valid_m01_plan(), "path": "../secret"}),
            json.dumps({**_valid_m01_plan(), "precision": "--verify-strict"}),
            json.dumps({**_valid_m01_plan(), "precision": "evil.bean"}),
            json.dumps({**_valid_m01_plan(), "precision": "evil.cbean"}),
            json.dumps({**_valid_m01_plan(), "precision": "evil.lean"}),
            json.dumps({**_valid_m01_plan(), "precision": "evil.cu"}),
            json.dumps({**_valid_m01_plan(), "precision": "../bf16"}),
            json.dumps({**_valid_m01_plan(), "precision": "https://example.com"}),
            json.dumps({**_valid_m01_plan(), "unknown_field": 1}),
            json.dumps({**_valid_m01_plan(), "row_group": True}),
            '{"out_dim":4096,"out_dim":4096}',
            '{"out_dim":NaN}',
        ]
        for raw in bad_payloads:
            with self.subTest(raw=raw[:80]):
                with self.assertRaises(AdapterRejectionError):
                    lower_plan("m01_gemv_sched", raw)

        # Byte limit and nesting depth guards.
        with self.assertRaises(AdapterRejectionError):
            parse_bounded_json(" " * 200, limits=AdapterLimits(max_input_bytes=64))
        with self.assertRaises(AdapterRejectionError):
            parse_bounded_json("[[[[[[]]]]]]", limits=AdapterLimits(max_depth=4))

    def test_rejects_exceeded_resource_caps_and_incomplete_contracts(self) -> None:
        # A01 missing backward or wrong sum or huge materialized workspace.
        with self.assertRaises(AdapterRejectionError):
            lower_plan("a01_causal_tile", _valid_a01_plan(include_backward=False))
        with self.assertRaises(AdapterRejectionError):
            lower_plan("a01_causal_tile", _valid_a01_plan(q_tile_heights=[64] * 7))
        with self.assertRaises(AdapterRejectionError):
            lower_plan(
                "a01_causal_tile",
                _valid_a01_plan(seq_len=2048, q_tile_heights=[64] * 32, recompute_in_bwd=False),
                limits=AdapterLimits(a01_max_workspace_bytes=1024),
            )
        # M01 shared_tree exceeding declared workspace.
        with self.assertRaises(AdapterRejectionError):
            lower_plan(
                "m01_gemv_sched",
                _valid_m01_plan(reduction_layout="shared_tree", workspace_bytes=64),
            )
        # M02 missing dW and split_k=4 exceeding scratch cap.
        with self.assertRaises(AdapterRejectionError):
            lower_plan("m02_gemm_sched", _valid_m02_plan(include_dw=False))
        with self.assertRaises(AdapterRejectionError):
            lower_plan("m02_gemm_sched", _valid_m02_plan(split_k=4))
        # M03 forward/cyclic wire reference, coefficient blowup, and register cap.
        with self.assertRaises(AdapterRejectionError):
            lower_plan("m03_ternary_dag", {"num_inputs": 2, "ops": [["add", 0, 2]], "out": [2]})
        with self.assertRaises(AdapterRejectionError):
            doubling = [["add", i, i] for i in range(12)]
            lower_plan("m03_ternary_dag", {"num_inputs": 1, "ops": doubling, "out": [12]})
        with self.assertRaises(AdapterRejectionError):
            lower_plan(
                "m03_ternary_dag",
                {"num_inputs": 4, "ops": [["add", 0, 1], ["add", 2, 3]], "out": [4, 5]},
                limits=AdapterLimits(m03_max_registers=2),
            )

    def test_cpu_typecheck_on_reviewed_internal_templates(self) -> None:
        registry = json.loads(REGISTRY_PATH.read_text(encoding="utf-8"))
        tern_demo = [t for t in registry["tutorials"] if t["id"] == "demo-ternary"][0]
        m03 = lower_plan(
            "m03_ternary_dag",
            {
                "num_inputs": 32,
                "ops": tern_demo["example"]["ops"],
                "out": tern_demo["example"]["out"],
            },
        )
        m01 = lower_plan("m01_gemv_sched", _valid_m01_plan())
        a01 = lower_plan("a01_causal_tile", _valid_a01_plan())

        self.assertIn("bean r2z_m03_dag", render_reviewed_bean_source(m03) or "")
        self.assertIn("bean r2z_m01_gemv", render_reviewed_bean_source(m01) or "")
        self.assertIsNone(render_reviewed_bean_source(a01))

        for lp in (m03, m01, a01):
            res = typecheck_with_bean_cpu(lp)
            self.assertFalse(res["is_proof"])
            self.assertFalse(res["compilation_is_proof"])
            if res["available"] and lp.template in ("m03_ternary_dag", "m01_gemv_sched"):
                self.assertTrue(res["passed"], res["reason"])
                self.assertEqual(res["bean_version"], "0.5.3")

    def test_verify_with_bean_strict_fails_closed(self) -> None:
        lowered = lower_plan("a01_causal_tile", _valid_a01_plan())

        # Current host probe (works both with bean-lang==0.5.3 installed and on clean checkouts).
        result = verify_with_bean_strict(lowered)
        self.assertEqual(result.status, "unavailable")
        self.assertFalse(result.verified)
        self.assertFalse(result.downgraded)
        self.assertEqual(result.strict_mode, "strict_v1")
        self.assertEqual(result.pinned_lean_version, "4.36.0")
        as_dict = result.to_dict()
        self.assertEqual(as_dict["status"], "unavailable")
        self.assertFalse(as_dict["verified"])
        self.assertFalse(as_dict["downgraded"])
        if result.beanc_installed:
            self.assertEqual(result.bean_version, "0.5.3")
            if result.observed_lean_version and result.observed_lean_version != "4.36.0":
                self.assertTrue(result.lean_version_mismatch)

        # Simulated clean checkout with no beanc installed must also fail closed.
        with mock.patch("checkers.bean.adapter.shutil.which", return_value=None):
            absent = verify_with_bean_strict(lowered)
            self.assertEqual(absent.status, "unavailable")
            self.assertFalse(absent.verified)
            self.assertFalse(absent.downgraded)
            self.assertFalse(absent.beanc_installed)

        # Fake beanc with mismatched revision fails closed.
        with tempfile.TemporaryDirectory() as tmp:
            fake_beanc = Path(tmp) / "beanc"
            fake_beanc.write_text("#!/bin/sh\necho 'beanc 0.1.0'\n", encoding="utf-8")
            fake_beanc.chmod(fake_beanc.stat().st_mode | stat.S_IEXEC)
            mismatch = verify_with_bean_strict(lowered, beanc_path=str(fake_beanc))
            self.assertEqual(mismatch.status, "unavailable")
            self.assertFalse(mismatch.verified)
            self.assertFalse(mismatch.downgraded)
            self.assertIn("mismatch", mismatch.reason.lower())

            # Fake beanc reporting 0.5.3 with mismatched Lean 4.14.0 still fails closed.
            fake_beanc.write_text("#!/bin/sh\necho 'beanc 0.5.3'\n", encoding="utf-8")
            fake_lean = Path(tmp) / "lean"
            fake_lean.write_text("#!/bin/sh\necho 'Lean (version 4.14.0, fake)'\n", encoding="utf-8")
            fake_lean.chmod(fake_lean.stat().st_mode | stat.S_IEXEC)
            lean_gap = verify_with_bean_strict(
                lowered, beanc_path=str(fake_beanc), lean_path=str(fake_lean)
            )
            self.assertEqual(lean_gap.status, "unavailable")
            self.assertFalse(lean_gap.verified)
            self.assertFalse(lean_gap.downgraded)
            self.assertTrue(lean_gap.beanc_installed)
            self.assertEqual(lean_gap.bean_version, "0.5.3")
            self.assertTrue(lean_gap.lean_version_mismatch)
            self.assertIn("4.36.0", lean_gap.reason)

            # Even with fake Lean 4.36.0, missing Bean lean/ Lake workspace still fails closed.
            fake_lean.write_text("#!/bin/sh\necho 'Lean (version 4.36.0, fake)'\n", encoding="utf-8")
            with mock.patch.dict("os.environ", {"BEAN_LEAN_DIR": tmp}, clear=False):
                no_ws = verify_with_bean_strict(
                    lowered, beanc_path=str(fake_beanc), lean_path=str(fake_lean)
                )
                self.assertEqual(no_ws.status, "unavailable")
                self.assertFalse(no_ws.verified)
                self.assertFalse(no_ws.downgraded)
                self.assertFalse(no_ws.lean_workspace_present)


if __name__ == "__main__":
    unittest.main()
