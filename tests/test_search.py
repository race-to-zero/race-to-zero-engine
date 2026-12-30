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
    ALLOWED_BEAN_AST_NODES,
    EXPLICITLY_REJECTED_BEAN_AST_NODES,
    MAX_SBEAN_BYTES,
    SAMPLE_SBEAN_BEAN,
    SAMPLE_SBEAN_CBEAN,
    AdapterLimits,
    AdapterRejectionError,
    SBeanError,
    analyze_sbean_resources,
    canonical_sbean_sha256,
    get_training_races_requiring_bwd,
    load_upstream_pins,
    lower_plan,
    parse_bounded_json,
    parse_sbean,
    validate_raw_upload_name,
    validate_sbean,
    validate_sbean_submission,
    verify_sbean_strict,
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
        from search.cubeans_adapter import PINNED_CUBEANS_COMMIT, probe_cubeans_runtime

        probe = probe_cubeans_runtime()
        adapter = CuBeansPTEMCAdapter()
        self.assertEqual(adapter.requested_engine, "cubeans_pt_emc")
        if probe["pt_emc_available"]:
            # Real pinned CuBeans + scikit-learn installed (e.g., cubeans conda env).
            self.assertTrue(adapter.pt_emc_available)
            self.assertEqual(adapter.actual_engine, "cubeans_pt_emc")
            self.assertEqual(adapter.observed_cubeans_commit, PINNED_CUBEANS_COMMIT)
            self.assertIsNone(adapter.fallback_reason)
        else:
            # Stdlib-only / missing CuBeans environment fails closed transparently.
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
                if r["pt_emc_available"]:
                    self.assertEqual(r["actual_engine"], "cubeans_pt_emc")
                    self.assertIsNotNone(r["optimizer_stats"])
                else:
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
        self.assertEqual(pins["cubeans"]["commit"], "570a9ce2dcc81889913fdd00e5ddeadc2eee25cf")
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

        import importlib.metadata as _md

        try:
            _installed_bean_ver = _md.version("bean-lang")
        except _md.PackageNotFoundError:
            _installed_bean_ver = None

        for lp in (m03, m01, a01):
            res = typecheck_with_bean_cpu(lp)
            self.assertFalse(res["is_proof"])
            self.assertFalse(res["compilation_is_proof"])
            if res["available"] and lp.template in ("m03_ternary_dag", "m01_gemv_sched"):
                self.assertTrue(res["passed"], res["reason"])
                if _installed_bean_ver == "0.5.3":
                    self.assertEqual(res["bean_version"], "0.5.3")
                else:
                    self.assertEqual(res["bean_version"], _installed_bean_ver)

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
        import importlib.metadata as _md

        try:
            _installed_bean_ver = _md.version("bean-lang")
        except _md.PackageNotFoundError:
            _installed_bean_ver = None
        if result.beanc_installed:
            if _installed_bean_ver is None or _installed_bean_ver == "0.5.3":
                self.assertEqual(result.bean_version, "0.5.3")
            else:
                self.assertEqual(result.bean_version, _installed_bean_ver)
                self.assertFalse(result.verified)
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


def _mutate_cbean_json(mutator: object, *, race: str = "A01") -> str:
    text = SAMPLE_SBEAN_CBEAN.replace("#@race A01", f"#@race {race}", 1)
    marker = "capsule_json <<EOF\n"
    head, rest = text.split(marker, 1)
    body_json, tail = rest.split("\nEOF", 1)
    data = json.loads(body_json)
    mutator(data)  # type: ignore[operator]
    return head + marker + json.dumps(data, indent=2, sort_keys=True) + "\nEOF" + tail


class TestSBeanV1(unittest.TestCase):
    def test_samples_pass_and_verify_strict_fails_closed(self) -> None:
        for sample, expected_kind, expected_race in (
            (SAMPLE_SBEAN_BEAN, "bean", "M03"),
            (SAMPLE_SBEAN_CBEAN, "cbean", "A01"),
        ):
            with self.subTest(kind=expected_kind):
                doc = parse_sbean(sample)
                self.assertEqual(doc.header.kind, expected_kind)
                self.assertEqual(doc.header.race, expected_race)
                self.assertEqual(canonical_sbean_sha256(sample), doc.sha256)

                res = validate_sbean(sample)
                self.assertTrue(res.valid)
                self.assertFalse(res.proof_verified)
                self.assertFalse(res.compilation_is_proof)
                self.assertEqual(res.sha256, doc.sha256)

                strict = verify_sbean_strict(sample, bean_lean_dir="/nonexistent/bean/lean")
                self.assertIn(strict["status"], ("unavailable", "failed"))
                if strict["status"] == "unavailable":
                    self.assertFalse(strict["verified"])
                self.assertFalse(strict["downgraded"])
                self.assertFalse(strict["compilation_is_proof"])

                # Force missing elan toolchain -> must return status="unavailable".
                with mock.patch("checkers.bean.sbean._check_elan_toolchain_installed", return_value=False):
                    unavail = verify_sbean_strict(sample)
                    self.assertEqual(unavail["status"], "unavailable")
                    self.assertFalse(unavail["verified"])
                    self.assertFalse(unavail["downgraded"])
                    self.assertIn("elan toolchain", unavail["reason"])

        # Adapter accepts validated .sbean filename and rejects raw .bean/.cbean/.gbean.
        validate_raw_upload_name("candidate.sbean")
        self.assertTrue(validate_sbean_submission(SAMPLE_SBEAN_BEAN, filename="m03.sbean").valid)
        for bad_name in ("m03.bean", "op.cbean", "gen.gbean", "p.lean", "k.cu"):
            with self.subTest(bad_name=bad_name):
                with self.assertRaises(AdapterRejectionError):
                    validate_sbean_submission(SAMPLE_SBEAN_BEAN, filename=bad_name)

    def test_adversarial_bean_and_header_inputs_rejected(self) -> None:
        bad_header_cases = [
            b"\xef\xbb\xbf" + SAMPLE_SBEAN_BEAN.encode("utf-8"),  # UTF-8 BOM
            SAMPLE_SBEAN_BEAN.replace("#@sbean version=1", "#@sbean version=99", 1),
            SAMPLE_SBEAN_BEAN.replace("#@kind bean", "#@kind gbean", 1),
            SAMPLE_SBEAN_BEAN.replace("#@spec_version 1", "#@spec_version 0", 1),
            SAMPLE_SBEAN_BEAN.replace("#@parent none", "#@parent ../evil", 1),
            "#@sbean version=1\n#@kind bean\n#@kind cbean\n#@race M03\n#@spec_version 1\n#@parent none\nbean f() {}\n",
            "#@sbean version=1\n#@kind bean\n#@race M03\n#@spec_version 1\n#@parent none\n#@author spoof\nbean f() {}\n",
            SAMPLE_SBEAN_BEAN + "\n" + ("\n" * 400),  # > 400 lines
            SAMPLE_SBEAN_BEAN + (" " * (MAX_SBEAN_BYTES + 1)),  # > 32,768 bytes
        ]
        for idx, raw in enumerate(bad_header_cases):
            with self.subTest(header_case=idx):
                with self.assertRaises(SBeanError):
                    validate_sbean(raw)

        bad_bean_snippets = [
            "oracle foo(x: i32) -> i32",
            "assume B >= 1",
            "extern fn helper()",
            "import os",
            "#include <stdio.h>",
            "let u = \"https://example.com\"",
            "let f = \"file:///etc/passwd\"",
            "let p = \"../secret\"",
            "__asm__(\"nop\")",
            "asm { mov r0, r1 }",
            "__global__ void k() {}",
            "// inline ptx tweak",
            "// --allow-structural-dsl-cert",
            "// --no-verify",
            "// -Xptxas=-v",
            "let x = NaN",
            "let x = Infinity",
        ]
        for snippet in bad_bean_snippets:
            with self.subTest(snippet=snippet):
                mutated = SAMPLE_SBEAN_BEAN.replace("let x0 = x[p, 0]", snippet + "\n    let x0 = x[p, 0]", 1)
                with self.assertRaises(SBeanError):
                    validate_sbean(mutated)

    def test_adversarial_cbean_inputs_rejected(self) -> None:
        # Missing bwd_dag on training races (A01, M02, C08).
        for race in ("A01", "M02", "C08"):
            with self.subTest(missing_bwd_race=race):
                no_bwd = _mutate_cbean_json(lambda d: d.__setitem__("bwd_dag", None), race=race)
                with self.assertRaises(SBeanError):
                    validate_sbean(no_bwd)

        # MegaExternNode / extern stage.
        ext_stage = _mutate_cbean_json(
            lambda d: d["fwd_dag"]["stages"][0].update(
                {"kind": "extern", "extern_kind": "cublaslt_gemm"}
            )
        )
        with self.assertRaises(SBeanError):
            validate_sbean(ext_stage)

        mega_ext = _mutate_cbean_json(lambda d: d["metadata"].update({"node": "MegaExternNode"}))
        with self.assertRaises(SBeanError):
            validate_sbean(mega_ext)

        # prepare_hook, custom_inits, custom init_kind, non-empty assumptions.
        for bad_meta in (
            {"prepare_hook": "run"},
            {"custom_inits": {"w": "fn"}},
            {"prepare": "setup"},
        ):
            with self.subTest(bad_meta=bad_meta):
                with self.assertRaises(SBeanError):
                    validate_sbean(_mutate_cbean_json(lambda d, m=bad_meta: d["metadata"].update(m)))

        custom_state = _mutate_cbean_json(
            lambda d: d["state_sig"].append(
                {"name": "buf", "dtype": "bf16", "shape": [1], "init_kind": "custom"}
            )
        )
        with self.assertRaises(SBeanError):
            validate_sbean(custom_state)

        with_assumptions = _mutate_cbean_json(
            lambda d: d["assumptions"].append({"dim": "B", "op": ">=", "value": 1})
        )
        with self.assertRaises(SBeanError):
            validate_sbean(with_assumptions)

        # Duplicate keys inside capsule_json.
        dup_json = SAMPLE_SBEAN_CBEAN.replace(
            '"assumptions": [],',
            '"assumptions": [],\n  "assumptions": [{"dim": "B", "op": ">=", "value": 1}],',
            1,
        )
        with self.assertRaises(SBeanError):
            validate_sbean(dup_json)

        # Cycle in fwd_dag (both buffer dataflow and explicit_edges).
        def _add_dataflow_cycle(d: dict[str, object]) -> None:
            fwd = d["fwd_dag"]  # type: ignore[index]
            s1 = fwd["stages"][0]  # type: ignore[index]
            s2 = dict(s1)
            s1["inputs"] = {"x": "b2"}
            s1["outputs"] = {"y": "b1"}
            s2["stage_id"] = "fwd_copy_2"
            s2["inputs"] = {"x": "b1"}
            s2["outputs"] = {"y": "b2"}
            fwd["stages"].append(s2)  # type: ignore[attr-defined]

        with self.assertRaises(SBeanError):
            validate_sbean(_mutate_cbean_json(_add_dataflow_cycle))

        def _add_explicit_cycle(d: dict[str, object]) -> None:
            fwd = d["fwd_dag"]  # type: ignore[index]
            s1 = fwd["stages"][0]  # type: ignore[index]
            s2 = dict(s1)
            s2["stage_id"] = "fwd_copy_2"
            s2["inputs"] = {"x": "tmp_in"}
            s2["outputs"] = {"y": "tmp_out"}
            fwd["stages"].append(s2)  # type: ignore[attr-defined]
            fwd["explicit_edges"] = [["fwd_copy", "fwd_copy_2", "a"], ["fwd_copy_2", "fwd_copy", "b"]]  # type: ignore[index]

        with self.assertRaises(SBeanError):
            validate_sbean(_mutate_cbean_json(_add_explicit_cycle))

        # > 16 stages rejected.
        def _too_many_stages(d: dict[str, object]) -> None:
            fwd = d["fwd_dag"]  # type: ignore[index]
            base = fwd["stages"][0]  # type: ignore[index]
            fwd["stages"] = [{**base, "stage_id": f"s{i}", "inputs": {"x": f"in{i}"}, "outputs": {"y": f"out{i}"}} for i in range(16)]

        with self.assertRaises(SBeanError):
            validate_sbean(_mutate_cbean_json(_too_many_stages))  # 16 fwd + 1 bwd = 17 > 16

    def test_pure_stdlib_ci_path_without_bean_lang(self) -> None:
        with mock.patch.dict(
            sys.modules,
            {"bean_ast": None, "bean_typecheck": None, "bean_cbean": None},
        ):
            r_bean = validate_sbean(SAMPLE_SBEAN_BEAN)
            self.assertTrue(r_bean.valid)
            self.assertFalse(r_bean.bean_lang_checked)
            self.assertFalse(r_bean.proof_verified)

            r_cbean = validate_sbean(SAMPLE_SBEAN_CBEAN)
            self.assertTrue(r_cbean.valid)
            self.assertFalse(r_cbean.bean_lang_checked)
            self.assertEqual(r_cbean.stage_count, 2)
            self.assertTrue(r_cbean.has_bwd_dag)

            # Static gate still blocks attacks even with bean-lang absent.
            with self.assertRaises(SBeanError):
                validate_sbean(
                    SAMPLE_SBEAN_BEAN.replace("let x0 = x[p, 0]", "oracle bad()\n    let x0 = x[p, 0]")
                )
            with self.assertRaises(SBeanError):
                validate_sbean(_mutate_cbean_json(lambda d: d.__setitem__("bwd_dag", None)))

    def test_sbean_cli_check_exit_codes(self) -> None:
        for sample in (SAMPLE_SBEAN_BEAN, SAMPLE_SBEAN_CBEAN):
            proc = subprocess.run(
                [sys.executable, "-m", "checkers.bean.sbean", "check", "-"],
                cwd=REPO_ROOT,
                input=sample,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            payload = json.loads(proc.stdout)
            self.assertTrue(payload["valid"])
            self.assertFalse(payload["proof_verified"])

        with tempfile.TemporaryDirectory() as tmp:
            bad = Path(tmp) / "bad.sbean"
            bad.write_text(
                SAMPLE_SBEAN_BEAN.replace("let x0 = x[p, 0]", "import os\n    let x0 = x[p, 0]"),
                encoding="utf-8",
            )
            proc = subprocess.run(
                [sys.executable, "-m", "checkers.bean.sbean", "check", str(bad)],
                cwd=REPO_ROOT,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertNotEqual(proc.returncode, 0)
            self.assertFalse(json.loads(proc.stdout)["valid"])

    def test_contracts_integration_positive_allowlist_and_resource_bounds(self) -> None:
        from dataclasses import dataclass as _dc
        from challenges.contracts import training_races_requiring_backward
        from checkers.bean.sbean import _walk_bean_ast

        self.assertEqual(get_training_races_requiring_bwd(), training_races_requiring_backward())
        self.assertIn("F01", get_training_races_requiring_bwd())
        self.assertIn("A01", get_training_races_requiring_bwd())
        self.assertIn("M02", get_training_races_requiring_bwd())
        self.assertIn("C08", get_training_races_requiring_bwd())
        self.assertNotIn("M03", get_training_races_requiring_bwd())

        # Positive allowlist excludes dangerous AST node classes; bounded WhileTileStmt & SortExpr
        # were explicitly enabled in Safe Bean v2 (#414) -> 30/35 concrete AST nodes.
        for bad_node in ("OracleDecl", "OracleCallExpr", "AssumeClause", "RandExpr", "AbsentExpr"):
            self.assertIn(bad_node, EXPLICITLY_REJECTED_BEAN_AST_NODES)
            self.assertNotIn(bad_node, ALLOWED_BEAN_AST_NODES)
        self.assertIn("WhileTileStmt", ALLOWED_BEAN_AST_NODES)
        self.assertIn("SortExpr", ALLOWED_BEAN_AST_NODES)

        @_dc
        class FakeUnapprovedNode:
            x: int = 1

        with self.assertRaises(SBeanError):
            _walk_bean_ast(FakeUnapprovedNode(), max_depth=16, max_ast_nodes=2048)

        # Unapproved key in cbean metadata rejected by positive allowlist.
        unknown_meta = _mutate_cbean_json(lambda d: d["metadata"].update({"arbitrary_extra": 1}))
        with self.assertRaises(SBeanError):
            validate_sbean(unknown_meta)

        # Unbounded symbolic loop dim Z fails closed in analyze_sbean_resources().
        unbounded_loop = """\
#@sbean version=1
#@kind bean
#@race M03
#@spec_version 1
#@parent none
bean unbounded_z(x: i32[B, 32]) -> (y: i32[B, 16]) {
  par p in 0..B {
    for t in 0..Z {
      let v = x[p, 0]
      y[p, 0] := v
    }
  }
}
"""
        res_unbounded = analyze_sbean_resources(unbounded_loop)
        self.assertFalse(res_unbounded["within_limits"])
        self.assertIn("Z", res_unbounded["unbounded_symbols"])
        with self.assertRaises(SBeanError):
            validate_sbean(unbounded_loop)

        # Verify invalid .sbean returns status="failed" in verify_sbean_strict.
        bad_strict = verify_sbean_strict(unknown_meta)
        self.assertEqual(bad_strict["status"], "failed")
        self.assertFalse(bad_strict["verified"])
        self.assertFalse(bad_strict["downgraded"])

    def test_shared_conformance_corpus_manifest(self) -> None:
        corpus_dir = REPO_ROOT / "challenges" / "corpus" / "sbean"
        manifest = json.loads((corpus_dir / "manifest.json").read_text(encoding="utf-8"))
        self.assertEqual(manifest["schema_version"], "rtz-sbean-corpus-v1")
        fixtures = manifest["fixtures"]
        self.assertGreaterEqual(len(fixtures), 13)

        for entry in fixtures:
            fname = entry["file"]
            raw = (corpus_dir / fname).read_text(encoding="utf-8")
            limits_override = entry.get("limits_override")
            with self.subTest(fixture=fname):
                if entry["expected_static_sbean"] == "pass":
                    self.assertEqual(canonical_sbean_sha256(raw), entry["sha256"])
                    res = validate_sbean(raw, limits=limits_override)
                    self.assertTrue(res.valid)
                    self.assertEqual(res.kind, entry["kind"])
                    self.assertEqual(res.race, entry["race"])
                    self.assertFalse(res.proof_verified)
                    self.assertFalse(res.compilation_is_proof)
                    if entry["expected_resource_check"] == "pass":
                        self.assertIsNotNone(res.resource_analysis)
                        self.assertTrue(res.resource_analysis["within_limits"])  # type: ignore[index]
                else:
                    with self.assertRaises(SBeanError) as ctx:
                        validate_sbean(raw, limits=limits_override)
                    needle = entry["expected_error_substring"]
                    if needle:
                        self.assertIn(needle.lower(), str(ctx.exception).lower())
                    if entry["expected_resource_check"] == "fail":
                        rep = analyze_sbean_resources(raw, limits=limits_override)
                        self.assertFalse(rep["within_limits"])
                        # Also verify pure-stdlib fallback catches the compute bomb!
                        with mock.patch.dict(sys.modules, {"bean_ast": None}):
                            rep_stdlib = analyze_sbean_resources(raw, limits=limits_override)
                            self.assertFalse(rep_stdlib["within_limits"])

    def test_verify_sbean_strict_isolated_subprocess_fail_closed(self) -> None:
        import importlib.metadata as _md
        import importlib.util

        has_bean = importlib.util.find_spec("bean_ast") is not None
        try:
            installed_bean_ver = _md.version("bean-lang")
        except _md.PackageNotFoundError:
            installed_bean_ver = None
        expected_status = "failed" if (has_bean and installed_bean_ver == "0.5.3") else "unavailable"
        # When preconditions are met, verify_sbean_strict runs an isolated worker and
        # rejects invalid / failed / tampered output without ever claiming verified.
        with mock.patch("checkers.bean.sbean._check_elan_toolchain_installed", return_value=True), \
             mock.patch("checkers.bean.sbean._resolve_bean_lean_dir", return_value=Path("/tmp")):
            fake_proc = subprocess.CompletedProcess(
                args=[],
                returncode=0,
                stdout=json.dumps({
                    "ok": True,
                    "sbean_sha256": "0" * 64,  # digest mismatch!
                    "mode": "ml",
                    "theorem_name": "BeanCert.strict_ml_correct",
                    "axioms": ["propext"],
                    "error": None,
                }),
                stderr="",
            )
            with mock.patch("checkers.bean.sbean.subprocess.run", return_value=fake_proc):
                res = verify_sbean_strict(SAMPLE_SBEAN_BEAN)
                self.assertEqual(res["status"], expected_status)
                self.assertFalse(res["verified"])
                self.assertFalse(res["proof_verified"])

            fake_sorry = subprocess.CompletedProcess(
                args=[],
                returncode=0,
                stdout=json.dumps({
                    "ok": True,
                    "sbean_sha256": canonical_sbean_sha256(SAMPLE_SBEAN_BEAN),
                    "mode": "ml",
                    "theorem_name": "BeanCert.strict_ml_correct",
                    "axioms": ["propext", "sorryAx"],  # forbidden axiom!
                    "error": None,
                }),
                stderr="",
            )
            with mock.patch("checkers.bean.sbean.subprocess.run", return_value=fake_sorry):
                res2 = verify_sbean_strict(SAMPLE_SBEAN_BEAN)
                self.assertEqual(res2["status"], expected_status)
                self.assertFalse(res2["verified"])
                self.assertFalse(res2["proof_verified"])
                self.assertFalse(res2["verified"])


class TestExpressivenessBench(unittest.TestCase):
    def test_expressiveness_tiers_deterministic_and_honest(self) -> None:
        from search.expressiveness_bench import (
            DagPlan,
            format_markdown_report,
            load_m03_matrix_and_baseline,
            run_expressiveness_bench,
            verify_m03_dag,
        )

        matrix, baseline = load_m03_matrix_and_baseline(REGISTRY_PATH)
        ok, cost, _ = verify_m03_dag(baseline, matrix)
        self.assertTrue(ok)
        self.assertEqual(cost, 80)

        # Wrong output and non-acyclic DAGs must be rejected independently.
        wrong = DagPlan(ops=baseline.ops, out=(0,) + baseline.out[1:])
        bad_ok, _, _ = verify_m03_dag(wrong, matrix)
        self.assertFalse(bad_ok)
        cyclic = DagPlan(ops=(("add", 0, 32),), out=baseline.out)
        cyc_ok, _, _ = verify_m03_dag(cyclic, matrix)
        self.assertFalse(cyc_ok)

        r1 = run_expressiveness_bench(seed=42, budget=40, registry_path=REGISTRY_PATH)
        r2 = run_expressiveness_bench(seed=42, budget=40, registry_path=REGISTRY_PATH)
        self.assertEqual(r1["execution_device"], "cpu_only")
        self.assertFalse(r1["gpu_time_claimed"])
        self.assertEqual(r1["baseline_cost"], 80)

        by_tier_1 = {t["tier"]: t for t in r1["tiers"]}
        by_tier_2 = {t["tier"]: t for t in r2["tiers"]}
        self.assertEqual(
            set(by_tier_1.keys()),
            {
                "restricted_template",
                "sbean_cse_straightline",
                "sbean_expressive_factoring",
                "upstream_cubeans_probe",
            },
        )

        # Deterministic discrete metrics for fixed seed.
        for name in ("restricted_template", "sbean_cse_straightline", "sbean_expressive_factoring"):
            t1, t2 = by_tier_1[name], by_tier_2[name]
            self.assertEqual(t1["best_verified_cost"], t2["best_verified_cost"])
            self.assertEqual(t1["strict_improvements"], t2["strict_improvements"])
            self.assertEqual(t1["search_diversity"], t2["search_diversity"])
            self.assertEqual(
                t1["previously_inaccessible_discoveries"],
                t2["previously_inaccessible_discoveries"],
            )
            self.assertEqual(t1["valid_candidate_ratio"], 1.0)

        # Tier A preserves negative result at theoretical row-private minimum (80).
        ta = by_tier_1["restricted_template"]
        self.assertEqual(ta["best_verified_cost"], 80)
        self.assertEqual(ta["strict_improvements"], 0)
        self.assertTrue(ta["negative_result"])
        self.assertEqual(ta["previously_inaccessible_discoveries"], 0)

        # Tier B strictly beats Tier A; Tier C reaches <= Tier B.
        tb = by_tier_1["sbean_cse_straightline"]
        tc = by_tier_1["sbean_expressive_factoring"]
        self.assertLess(tb["best_verified_cost"], ta["best_verified_cost"])
        self.assertGreater(tb["previously_inaccessible_discoveries"], 0)
        self.assertLessEqual(tc["best_verified_cost"], tb["best_verified_cost"])
        self.assertGreater(tc["previously_inaccessible_discoveries"], 0)

        # Tier D honestly reports CuBeans availability without fabricating gains.
        from search.engines import probe_cubeans_availability

        td = by_tier_1["upstream_cubeans_probe"]
        self.assertEqual(td["status"], "unavailable")
        self.assertEqual(td["pt_emc_available"], bool(probe_cubeans_availability()["pt_emc_available"]))
        self.assertIsNone(td["best_verified_cost"])

        md = format_markdown_report(r1)
        self.assertIn("restricted_template", md)
        self.assertIn("sbean_expressive_factoring", md)
        self.assertIn("unavailable", md)

    def test_expressiveness_bench_cli(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-m", "search.expressiveness_bench", "--seed", "42", "--budget", "40", "--json"],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            check=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["schema_version"], "rtz-expressiveness-bench-v1")
        self.assertEqual(len(payload["tiers"]), 4)


if __name__ == "__main__":
    unittest.main()
