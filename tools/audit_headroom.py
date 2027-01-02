#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Mathematical headroom audit and spec-vs-reality alignment for all open races.

Classifies every case across the 22 competitive races (66 cases) strictly as:
- ``PROVEN_OPTIMAL``: upper bound == Lean 4.14.0 proved universal lower bound
  (``bot_eligible = False``, ``lifecycle_state = "optimal"``).
- ``VERIFIER_LIMITED``: current verifier certificate family exhausted while
  unrestricted solutions may exist (``bot_eligible = False``).
- ``POTENTIALLY_VERIFIER_LIMITED``: certificate-scoped verifier with known
  remaining headroom inside or beyond current certificates (``bot_eligible = True``).
- ``HEADROOM_DEMONSTRATED``: concrete valid candidate strictly beating the
  shipped reference cost has been verified (``bot_eligible = True``).
- ``HEADROOM_UNKNOWN``: neither a lower bound matching the shipped reference nor
  a strictly better witness has been established yet (``bot_eligible = True``).

Usage:
    python3 -m tools.audit_headroom --write
    python3 -m tools.audit_headroom --sync-metadata
    python3 -m tools.audit_headroom --check
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path
import random
import re
import sys
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers import replay

OPEN_RACES_PATH = REPO_ROOT / "challenges" / "open_races.json"
READINESS_MATRIX_PATH = REPO_ROOT / "challenges" / "readiness_matrix.json"
HEADROOM_REPORT_PATH = REPO_ROOT / "challenges" / "headroom_report.json"
LEDGER_PATH = REPO_ROOT / "events" / "ledger.jsonl"
LOWER_BOUND_CERTS_LEAN = (
    REPO_ROOT / "checkers" / "lean" / "RaceToZero" / "LowerBoundCerts.lean"
)
AXIOM_CHECK_LEAN = REPO_ROOT / "checkers" / "lean" / "RaceToZero" / "AxiomCheck.lean"

HEADROOM_SCHEMA_VERSION = "rtz-headroom-report-v1"
LOWER_BOUND_REPLAY_CMD = (
    "cd checkers/lean && lake build RaceToZero.LowerBoundCerts && python3 check_axioms.py"
)
STANDARD_AXIOMS: tuple[str, ...] = ("Classical.choice", "Quot.sound", "propext")

VALID_HEADROOM_STATUSES: frozenset[str] = frozenset(
    {
        "PROVEN_OPTIMAL",
        "VERIFIER_LIMITED",
        "POTENTIALLY_VERIFIER_LIMITED",
        "HEADROOM_DEMONSTRATED",
        "HEADROOM_UNKNOWN",
    }
)

VALID_CONTRACT_CLASSIFICATIONS: frozenset[str] = frozenset(
    {
        "complete_problem",
        "mathematical_subproblem",
        "scheduling_abstraction",
        "microbenchmark",
        "tutorial",
    }
)

# Verified Lean 4.14.0 lower-bound theorems in RaceToZero.LowerBoundCerts (#547).
PROVEN_OPTIMAL_THEOREMS: dict[str, dict[str, Any]] = {
    "H05-1": {
        "theorem": "RaceToZero.LowerBoundCerts.h05_1_mul_lower_bound",
        "lower_bound": 2,
        "axioms": list(STANDARD_AXIOMS),
        "method": "Exact integer nonlinear monomial rank (D=1) via checkArithRankLowerBound_sound.",
    },
    # Verified Lean 4.14.0 bottleneck-rank compute-sum lower bounds (JointCommComputeOptimalCerts).
    "ML032-v2-1": {"spec_version": 2, "theorem": "RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml032_v2_1", "lower_bound": 13, "axioms": list(STANDARD_AXIOMS), "method": "Bottleneck-rank compute-sum lower bound (computeSlots = 1) via checkRankComputeLB_sound."},
    "ML032-v2-2": {"spec_version": 2, "theorem": "RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml032_v2_2", "lower_bound": 16, "axioms": list(STANDARD_AXIOMS), "method": "Bottleneck-rank compute-sum lower bound (computeSlots = 1) via checkRankComputeLB_sound."},
    "ML032-v2-3": {"spec_version": 2, "theorem": "RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml032_v2_3", "lower_bound": 19, "axioms": list(STANDARD_AXIOMS), "method": "Bottleneck-rank compute-sum lower bound (computeSlots = 1) via checkRankComputeLB_sound."},
    "ML084-1": {"theorem": "RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml084_1", "lower_bound": 7, "axioms": list(STANDARD_AXIOMS), "method": "Bottleneck-rank compute-sum lower bound (computeSlots = 1) via checkRankComputeLB_sound."},
    "ML084-2": {"theorem": "RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml084_2", "lower_bound": 9, "axioms": list(STANDARD_AXIOMS), "method": "Bottleneck-rank compute-sum lower bound (computeSlots = 1) via checkRankComputeLB_sound."},
    "ML084-3": {"theorem": "RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml084_3", "lower_bound": 11, "axioms": list(STANDARD_AXIOMS), "method": "Bottleneck-rank compute-sum lower bound (computeSlots = 1) via checkRankComputeLB_sound."},
    "ML085-v2-1": {"spec_version": 2, "theorem": "RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml085_v2_1", "lower_bound": 9, "axioms": list(STANDARD_AXIOMS), "method": "Bottleneck-rank compute-sum lower bound (computeSlots = 1) via checkRankComputeLB_sound."},
    "ML085-v2-2": {"spec_version": 2, "theorem": "RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml085_v2_2", "lower_bound": 11, "axioms": list(STANDARD_AXIOMS), "method": "Bottleneck-rank compute-sum lower bound (computeSlots = 1) via checkRankComputeLB_sound."},
    "ML085-v2-3": {"spec_version": 2, "theorem": "RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml085_v2_3", "lower_bound": 12, "axioms": list(STANDARD_AXIOMS), "method": "Bottleneck-rank compute-sum lower bound (computeSlots = 1) via checkRankComputeLB_sound."},
    "ML087-1": {"theorem": "RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml087_1", "lower_bound": 8, "axioms": list(STANDARD_AXIOMS), "method": "Bottleneck-rank compute-sum lower bound (computeSlots = 1) via checkRankComputeLB_sound."},
    "ML087-2": {"theorem": "RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml087_2", "lower_bound": 10, "axioms": list(STANDARD_AXIOMS), "method": "Bottleneck-rank compute-sum lower bound (computeSlots = 1) via checkRankComputeLB_sound."},
    "ML087-3": {"theorem": "RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml087_3", "lower_bound": 12, "axioms": list(STANDARD_AXIOMS), "method": "Bottleneck-rank compute-sum lower bound (computeSlots = 1) via checkRankComputeLB_sound."},
    # Verified Lean 4.14.0 star-egress mandatory-delivery + dependent-tail lower bounds (JointCommComputeOptimalCerts).
    "ML097-1": {"theorem": "RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml097_1", "lower_bound": 22, "axioms": list(STANDARD_AXIOMS), "method": "Star-egress mandatory-delivery + dependent-tail lower bound (2 * 3 * 3 + 4 = 22) via checkStarEgressTailLB_sound."},
    "ML097-2": {"theorem": "RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml097_2", "lower_bound": 32, "axioms": list(STANDARD_AXIOMS), "method": "Star-egress mandatory-delivery + dependent-tail lower bound (3 * 3 * 3 + 5 = 32) via checkStarEgressTailLB_sound."},
    "ML097-3": {"theorem": "RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml097_3", "lower_bound": 42, "axioms": list(STANDARD_AXIOMS), "method": "Star-egress mandatory-delivery + dependent-tail lower bound (3 * 4 * 3 + 6 = 42) via checkStarEgressTailLB_sound."},
    # Verified Lean 4.14.0 zero-mul affine midpoint-deviation lower bounds (PolyDAGAffineLowerBound).
    "ML013-2": {
        "theorem": "RaceToZero.Families.PolyDAGAffineLowerBound.opt_ml013_2",
        "lower_bound": 1,
        "incumbent_cost": 1,
        "incumbent_pr": 1634,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.PolyDAGAffineLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "affine_midpoint",
        "method": "Zero-mul affine midpoint-deviation impossibility (|2*f(1/2)-(f(0)+f(1))| = 2/3 > 4*eps = 8/25) via checkZeroMulAffineImpossible_sound (PR #1634 incumbent = 1; proof lead by @code-rascal / WARBLER [session alias PENGUIN]).",
    },
    "ML013-3": {
        "theorem": "RaceToZero.Families.PolyDAGAffineLowerBound.opt_ml013_3",
        "lower_bound": 1,
        "incumbent_cost": 1,
        "incumbent_pr": 1636,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.PolyDAGAffineLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "affine_midpoint",
        "method": "Zero-mul affine midpoint-deviation impossibility (|2*f(1/2)-(f(0)+f(1))| = 25/27 > 4*eps = 12/25) via checkZeroMulAffineImpossible_sound (PR #1636 incumbent = 1; proof lead by @code-rascal / WARBLER [session alias PENGUIN]).",
    },
    # Verified Lean 4.14.0 non-negativity optimality for zero-cost PolyDAGApprox incumbents (0 pts anti-farming).
    "ML013-1": {"theorem": "RaceToZero.Families.PolyDAGAffineLowerBound.polyDAG_zero_cost_lb", "lower_bound": 0, "incumbent_cost": 0, "incumbent_pr": 1637, "replay_command": "cd checkers/lean && lake build RaceToZero.Families.PolyDAGAffineLowerBound && python3 check_axioms.py", "axioms": [], "proof_family": "nonnegative_nat_zero_cost", "method": "Universal Nat.zero_le lower bound matching zero-cost community incumbent (PR #1637 = 0; 0 pts anti-farming)."},
    "ML029-1": {"theorem": "RaceToZero.Families.PolyDAGAffineLowerBound.polyDAG_zero_cost_lb", "lower_bound": 0, "incumbent_cost": 0, "incumbent_pr": 1635, "replay_command": "cd checkers/lean && lake build RaceToZero.Families.PolyDAGAffineLowerBound && python3 check_axioms.py", "axioms": [], "proof_family": "nonnegative_nat_zero_cost", "method": "Universal Nat.zero_le lower bound matching zero-cost community incumbent (PR #1635 = 0; 0 pts anti-farming)."},
    "ML029-2": {"theorem": "RaceToZero.Families.PolyDAGAffineLowerBound.polyDAG_zero_cost_lb", "lower_bound": 0, "incumbent_cost": 0, "incumbent_pr": 1638, "replay_command": "cd checkers/lean && lake build RaceToZero.Families.PolyDAGAffineLowerBound && python3 check_axioms.py", "axioms": [], "proof_family": "nonnegative_nat_zero_cost", "method": "Universal Nat.zero_le lower bound matching zero-cost community incumbent (PR #1638 = 0; 0 pts anti-farming)."},
    "ML029-3": {"theorem": "RaceToZero.Families.PolyDAGAffineLowerBound.polyDAG_zero_cost_lb", "lower_bound": 0, "incumbent_cost": 0, "incumbent_pr": 1639, "replay_command": "cd checkers/lean && lake build RaceToZero.Families.PolyDAGAffineLowerBound && python3 check_axioms.py", "axioms": [], "proof_family": "nonnegative_nat_zero_cost", "method": "Universal Nat.zero_le lower bound matching zero-cost community incumbent (PR #1639 = 0; 0 pts anti-farming)."},
    "ML063-1": {"theorem": "RaceToZero.Families.PolyDAGAffineLowerBound.polyDAG_zero_cost_lb", "lower_bound": 0, "incumbent_cost": 0, "incumbent_pr": 1715, "replay_command": "cd checkers/lean && lake build RaceToZero.Families.PolyDAGAffineLowerBound && python3 check_axioms.py", "axioms": [], "proof_family": "nonnegative_nat_zero_cost", "method": "Universal Nat.zero_le lower bound matching zero-cost community incumbent (PR #1715 = 0; 0 pts anti-farming)."},
    "ML063-2": {"theorem": "RaceToZero.Families.PolyDAGAffineLowerBound.polyDAG_zero_cost_lb", "lower_bound": 0, "incumbent_cost": 0, "incumbent_pr": 1712, "replay_command": "cd checkers/lean && lake build RaceToZero.Families.PolyDAGAffineLowerBound && python3 check_axioms.py", "axioms": [], "proof_family": "nonnegative_nat_zero_cost", "method": "Universal Nat.zero_le lower bound matching zero-cost community incumbent (PR #1712 = 0; 0 pts anti-farming)."},
    "ML063-3": {"theorem": "RaceToZero.Families.PolyDAGAffineLowerBound.polyDAG_zero_cost_lb", "lower_bound": 0, "incumbent_cost": 0, "incumbent_pr": 1714, "replay_command": "cd checkers/lean && lake build RaceToZero.Families.PolyDAGAffineLowerBound && python3 check_axioms.py", "axioms": [], "proof_family": "nonnegative_nat_zero_cost", "method": "Universal Nat.zero_le lower bound matching zero-cost community incumbent (PR #1714 = 0; 0 pts anti-farming)."},
    "ML064-1": {"theorem": "RaceToZero.Families.PolyDAGAffineLowerBound.polyDAG_zero_cost_lb", "lower_bound": 0, "incumbent_cost": 0, "incumbent_pr": 1717, "replay_command": "cd checkers/lean && lake build RaceToZero.Families.PolyDAGAffineLowerBound && python3 check_axioms.py", "axioms": [], "proof_family": "nonnegative_nat_zero_cost", "method": "Universal Nat.zero_le lower bound matching zero-cost community incumbent (PR #1717 = 0; 0 pts anti-farming)."},
    "ML064-2": {"theorem": "RaceToZero.Families.PolyDAGAffineLowerBound.polyDAG_zero_cost_lb", "lower_bound": 0, "incumbent_cost": 0, "incumbent_pr": 1716, "replay_command": "cd checkers/lean && lake build RaceToZero.Families.PolyDAGAffineLowerBound && python3 check_axioms.py", "axioms": [], "proof_family": "nonnegative_nat_zero_cost", "method": "Universal Nat.zero_le lower bound matching zero-cost community incumbent (PR #1716 = 0; 0 pts anti-farming)."},
    "ML064-3": {"theorem": "RaceToZero.Families.PolyDAGAffineLowerBound.polyDAG_zero_cost_lb", "lower_bound": 0, "incumbent_cost": 0, "incumbent_pr": 1718, "replay_command": "cd checkers/lean && lake build RaceToZero.Families.PolyDAGAffineLowerBound && python3 check_axioms.py", "axioms": [], "proof_family": "nonnegative_nat_zero_cost", "method": "Universal Nat.zero_le lower bound matching zero-cost community incumbent (PR #1718 = 0; 0 pts anti-farming)."},
    # Verified Lean 4.14.0 pipeline release + bottleneck-rank + tail lower bounds (JointCommPipelineLowerBound).
    "ML098-1": {
        "theorem": "RaceToZero.Families.JointCommPipelineLowerBound.opt_ml098_1",
        "lower_bound": 18,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.JointCommPipelineLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "pipeline_release_tail",
        "method": "Pipeline release (5) + bottleneck-rank compute (8) + downstream tail (5) = 18 via checkPipelineReleaseTailLB_sound (proof lead by @code-rascal / WARBLER [session alias PENGUIN]).",
    },
    "ML098-2": {
        "theorem": "RaceToZero.Families.JointCommPipelineLowerBound.opt_ml098_2",
        "lower_bound": 27,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.JointCommPipelineLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "pipeline_release_tail",
        "method": "Pipeline release (6) + bottleneck-rank compute (15) + downstream tail (6) = 27 via checkPipelineReleaseTailLB_sound (proof lead by @code-rascal / WARBLER [session alias PENGUIN]).",
    },
    "ML098-3": {
        "theorem": "RaceToZero.Families.JointCommPipelineLowerBound.opt_ml098_3",
        "lower_bound": 34,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.JointCommPipelineLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "pipeline_release_tail",
        "method": "Pipeline release (6) + bottleneck-rank compute (15) + downstream tail (13) = 34 via checkPipelineReleaseTailLB_sound (proof lead by @code-rascal / WARBLER [session alias PENGUIN]).",
    },
    # Verified Lean 4.14.0 weighted ingress + inter-island cut + port rounds lower bounds (CommWeightedCutLowerBound).
    "P04-1": {
        "theorem": "RaceToZero.Families.CommWeightedCutLowerBound.opt_p04_1",
        "lower_bound": 54,
        "incumbent_cost": 54,
        "incumbent_pr": 649,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.CommWeightedCutLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "weighted_ingress_cut",
        "method": "Weighted ingress (30) + inter-island cut (6) + alpha*ceil(5/2) (18) = 54 via checkWeightedIngressCutLB_sound (PR #649 incumbent = 54; proof lead by @code-rascal / WARBLER [session alias PENGUIN]).",
    },
    "P04-2": {
        "theorem": "RaceToZero.Families.CommWeightedCutLowerBound.opt_p04_2",
        "lower_bound": 66,
        "incumbent_cost": 66,
        "incumbent_pr": 650,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.CommWeightedCutLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "weighted_ingress_cut",
        "method": "Weighted ingress (40) + inter-island cut (8) + alpha*ceil(5/2) (18) = 66 via checkWeightedIngressCutLB_sound (PR #650 incumbent = 66; proof lead by @code-rascal / WARBLER [session alias PENGUIN]).",
    },
    "P04-3": {
        "theorem": "RaceToZero.Families.CommWeightedCutLowerBound.opt_p04_3",
        "lower_bound": 144,
        "incumbent_cost": 144,
        "incumbent_pr": 651,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.CommWeightedCutLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "weighted_ingress_cut",
        "method": "Weighted ingress (96) + inter-island cut (24) + alpha*ceil(8/2) (24) = 144 via checkWeightedIngressCutLB_sound (PR #651 incumbent = 144; proof lead by @code-rascal / WARBLER [session alias PENGUIN]).",
    },
    # Verified Lean 4.14.0 full all-reduce 2*(N-1) transfers per chunk + round-port lower bound (CommWeightedCutLowerBound).
    "ML048-1": {
        "theorem": "RaceToZero.Families.CommWeightedCutLowerBound.opt_ml048_1",
        "lower_bound": 84,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.CommWeightedCutLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "full_allreduce_transfer",
        "method": "Full all-reduce 2*(N-1) transfers/chunk (24) + alpha*ceil(24/4) (60) = 84 via checkFullAllReduceLB_sound.",
    },
    # Verified Lean 4.14.0 exact-rational LP dual certificates for DynamicMaskCover (DynamicMaskCoverOptimalCerts).
    "ML025-1": {
        "theorem": "RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml025_1",
        "lower_bound": 191,
        "incumbent_cost": 191,
        "incumbent_pr": 1279,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.DynamicMaskCoverOptimalCerts && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "dynamic_mask_dual",
        "method": "Exact-rational LP dual certificate (den=2, all allowed rectangles verified in pure kernel rfl) via checkDynMaskDualCert_of_true (PR #1279 incumbent = 191; dual witness lead by @code-rascal / WARBLER [session alias PENGUIN], Issue #1207).",
    },
    "ML025-2": {
        "theorem": "RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml025_2",
        "lower_bound": 305,
        "incumbent_cost": 305,
        "incumbent_pr": 1280,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.DynamicMaskCoverOptimalCerts && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "dynamic_mask_dual",
        "method": "Exact-rational LP dual certificate (den=1, all allowed rectangles verified in pure kernel rfl) via checkDynMaskDualCert_of_true (PR #1280 incumbent = 305; dual witness lead by @code-rascal / WARBLER [session alias PENGUIN], Issue #1207).",
    },
    "ML025-3": {
        "theorem": "RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml025_3",
        "lower_bound": 384,
        "incumbent_cost": 384,
        "incumbent_pr": 1281,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.DynamicMaskCoverOptimalCerts && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "dynamic_mask_dual",
        "method": "Exact-rational LP dual certificate (den=14, all allowed rectangles verified in pure kernel rfl) via checkDynMaskDualCert_of_true (PR #1281 incumbent = 384; dual witness lead by @code-rascal / WARBLER [session alias PENGUIN], Issue #1207).",
    },
    "ML026-1": {
        "theorem": "RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml026_1",
        "lower_bound": 92,
        "incumbent_cost": 92,
        "incumbent_pr": 1282,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.DynamicMaskCoverOptimalCerts && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "dynamic_mask_dual",
        "method": "Exact-rational LP dual certificate (den=1, all allowed rectangles verified in pure kernel rfl) via checkDynMaskDualCert_of_true (PR #1282 incumbent = 92; dual witness lead by @code-rascal / WARBLER [session alias PENGUIN], Issue #1210).",
    },
    "ML026-2": {
        "theorem": "RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml026_2",
        "lower_bound": 112,
        "incumbent_cost": 112,
        "incumbent_pr": 1283,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.DynamicMaskCoverOptimalCerts && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "dynamic_mask_dual",
        "method": "Exact-rational LP dual certificate (den=1, all allowed rectangles verified in pure kernel rfl) via checkDynMaskDualCert_of_true (PR #1283 incumbent = 112; dual witness lead by @code-rascal / WARBLER [session alias PENGUIN], Issue #1210).",
    },
    "ML026-3": {
        "theorem": "RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml026_3",
        "lower_bound": 157,
        "incumbent_cost": 157,
        "incumbent_pr": 1284,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.DynamicMaskCoverOptimalCerts && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "dynamic_mask_dual",
        "method": "Exact-rational LP dual certificate (den=1, all allowed rectangles verified in pure kernel rfl) via checkDynMaskDualCert_of_true (PR #1284 incumbent = 157; dual witness lead by @code-rascal / WARBLER [session alias PENGUIN], Issue #1210).",
    },
    "ML105-1": {
        "theorem": "RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml105_1",
        "lower_bound": 110,
        "incumbent_cost": 110,
        "incumbent_pr": 1816,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.DynamicMaskCoverOptimalCerts && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "dynamic_mask_dual",
        "method": "Exact-rational LP dual certificate (den=1, all allowed rectangles verified in pure kernel rfl) via checkDynMaskDualCert_of_true (PR #1816 incumbent = 110; dual witness lead by @code-rascal / WARBLER [session alias PENGUIN], Issue #1798).",
    },
    "ML105-2": {
        "theorem": "RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml105_2",
        "lower_bound": 220,
        "incumbent_cost": 220,
        "incumbent_pr": 1819,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.DynamicMaskCoverOptimalCerts && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "dynamic_mask_dual",
        "method": "Exact-rational LP dual certificate (den=1, all allowed rectangles verified in pure kernel rfl) via checkDynMaskDualCert_of_true (PR #1819 incumbent = 220; dual witness lead by @code-rascal / WARBLER [session alias PENGUIN], Issue #1798).",
    },
    "ML105-3": {
        "theorem": "RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml105_3",
        "lower_bound": 336,
        "incumbent_cost": 336,
        "incumbent_pr": 1818,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.DynamicMaskCoverOptimalCerts && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "dynamic_mask_dual",
        "method": "Exact-rational LP dual certificate (den=1, 48x48 grid / 18,970 allowed rectangles verified in pure kernel rfl) via checkDynMaskDualCert_of_true (PR #1818 incumbent = 336; dual witness lead by @code-rascal / WARBLER [session alias PENGUIN], Issue #1798).",
    },
    # Verified Lean 4.14.0 BilinearTensor substitution + Hopcroft-Kerr/Winograd quotient-rank certs (BilinearOptimalCerts).
    "ML001-1": {
        "theorem": "RaceToZero.Families.BilinearOptimalCerts.opt_ml001_1",
        "lower_bound": 7,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.BilinearOptimalCerts && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "bilinear_quotient_rank",
        "method": "Constructive Hopcroft-Kerr / Winograd matMul222_rank_ge_7 theorem via checkBilinearQuotientRankCert_sound (R(<2,2,2>) >= 7 = Strassen).",
    },
    "ML009-1": {
        "theorem": "RaceToZero.Families.BilinearOptimalCerts.opt_ml009_1",
        "lower_bound": 19,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.BilinearOptimalCerts && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "bilinear_quotient_rank",
        "method": "Iterated 3-step support-disjoint slice substitution + <2,2,2> quotient-rank lower bound via checkBilinearQuotientRankCert_sound (R(U_4 x U_4) >= 19).",
    },
    "ML012-1": {
        "theorem": "RaceToZero.Families.BilinearOptimalCerts.opt_ml012_1",
        "lower_bound": 7,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.BilinearOptimalCerts && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "bilinear_quotient_rank",
        "method": "Constructive Hopcroft-Kerr / Winograd quotient-rank lower bound via checkBilinearQuotientRankCert_sound (2:4-sparse <2,2,2> rank >= 7).",
    },
    # Verified Lean 4.14.0 FusionRematDAG mandatory-IO & capacity-spill knapsack certs (FusionOptimalCerts).
    "ML059-1": {
        "theorem": "RaceToZero.Families.FusionOptimalCerts.opt_ml059_1",
        "lower_bound": 56,
        "incumbent_cost": 56,
        "incumbent_pr": 1302,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.FusionOptimalCerts && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "fusion_capacity_spill",
        "method": "Mandatory IO lower bound matching verified live incumbent (56, PR #1302) via checkMandatoryIOCert_sound.",
    },
    "ML077-1": {
        "theorem": "RaceToZero.Families.FusionOptimalCerts.opt_ml077_1",
        "lower_bound": 17,
        "incumbent_cost": 17,
        "incumbent_pr": 1469,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.FusionOptimalCerts && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "fusion_capacity_spill",
        "method": "Mandatory IO (12) + capacity-bottleneck conflict-cut knapsack penalty (+5) = 17 (PR #1469) via checkFusionCapacitySpillCert_sound.",
    },
    "ML086-1": {
        "theorem": "RaceToZero.Families.FusionOptimalCerts.opt_ml086_1",
        "lower_bound": 36,
        "incumbent_cost": 36,
        "incumbent_pr": 1472,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.FusionOptimalCerts && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "fusion_capacity_spill",
        "method": "Mandatory IO lower bound matching verified live incumbent (36, PR #1472) via checkMandatoryIOCert_sound.",
    },
    "ML086-2": {
        "theorem": "RaceToZero.Families.FusionOptimalCerts.opt_ml086_2",
        "lower_bound": 42,
        "incumbent_cost": 42,
        "incumbent_pr": 1473,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.FusionOptimalCerts && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "fusion_capacity_spill",
        "method": "Mandatory IO lower bound matching verified live incumbent (42, PR #1473) via checkMandatoryIOCert_sound.",
    },
    "ML086-3": {
        "theorem": "RaceToZero.Families.FusionOptimalCerts.opt_ml086_3",
        "lower_bound": 36,
        "incumbent_cost": 36,
        "incumbent_pr": 1474,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.FusionOptimalCerts && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "fusion_capacity_spill",
        "method": "Mandatory IO lower bound matching verified live incumbent (36, PR #1474) via checkMandatoryIOCert_sound.",
    },
    "H05-2": {
        "theorem": "RaceToZero.LowerBoundCerts.h05_2_mul_lower_bound",
        "lower_bound": 3,
        "axioms": list(STANDARD_AXIOMS),
        "method": "Exact integer nonlinear monomial rank (D=1) via checkArithRankLowerBound_sound.",
    },
    "H05-3": {
        "theorem": "RaceToZero.LowerBoundCerts.h05_3_mul_lower_bound",
        "lower_bound": 4,
        "axioms": list(STANDARD_AXIOMS),
        "method": "Exact integer nonlinear monomial rank (D=1) via checkArithRankLowerBound_sound.",
    },
    "I05-1": {
        "theorem": "RaceToZero.LowerBoundCerts.i05_1_mul_lower_bound",
        "lower_bound": 2,
        "axioms": list(STANDARD_AXIOMS),
        "method": "Exact integer nonlinear monomial rank (D=2) via checkArithRankLowerBound_sound.",
    },
    "I05-2": {
        "theorem": "RaceToZero.LowerBoundCerts.i05_2_mul_lower_bound",
        "lower_bound": 3,
        "axioms": list(STANDARD_AXIOMS),
        "method": "Exact integer nonlinear monomial rank (D=2) via checkArithRankLowerBound_sound.",
    },
    "I05-3": {
        "theorem": "RaceToZero.LowerBoundCerts.i05_3_mul_lower_bound",
        "lower_bound": 4,
        "axioms": list(STANDARD_AXIOMS),
        "method": "Exact integer nonlinear monomial rank (D=2) via checkArithRankLowerBound_sound.",
    },
    "I06-1": {
        "theorem": "RaceToZero.LowerBoundCerts.i06_1_mul_lower_bound",
        "lower_bound": 4,
        "axioms": list(STANDARD_AXIOMS),
        "method": "Exact integer nonlinear monomial rank (D=5) via checkArithRankLowerBound_sound.",
    },
    "I06-2": {
        "theorem": "RaceToZero.LowerBoundCerts.i06_2_mul_lower_bound",
        "lower_bound": 6,
        "axioms": list(STANDARD_AXIOMS),
        "method": "Exact integer nonlinear monomial rank (D=5) via checkArithRankLowerBound_sound.",
    },
    "I06-3": {
        "theorem": "RaceToZero.LowerBoundCerts.i06_3_mul_lower_bound",
        "lower_bound": 8,
        "axioms": list(STANDARD_AXIOMS),
        "method": "Exact integer nonlinear monomial rank (D=5) via checkArithRankLowerBound_sound.",
    },
    "K04-1": {
        "theorem": "RaceToZero.LowerBoundCerts.k04_1_mul_lower_bound",
        "lower_bound": 3,
        "axioms": list(STANDARD_AXIOMS),
        "method": "Exact integer nonlinear monomial rank (D=1) via checkArithRankLowerBound_sound.",
    },
    "K04-2": {
        "theorem": "RaceToZero.LowerBoundCerts.k04_2_mul_lower_bound",
        "lower_bound": 6,
        "axioms": list(STANDARD_AXIOMS),
        "method": "Exact integer nonlinear monomial rank (D=1) via checkArithRankLowerBound_sound.",
    },
    "K04-3": {
        "theorem": "RaceToZero.LowerBoundCerts.k04_3_mul_lower_bound",
        "lower_bound": 10,
        "axioms": list(STANDARD_AXIOMS),
        "method": "Exact integer nonlinear monomial rank (D=1) via checkArithRankLowerBound_sound.",
    },
    "N06-1": {
        "theorem": "RaceToZero.LowerBoundCerts.n06_1_mul_lower_bound",
        "lower_bound": 3,
        "axioms": list(STANDARD_AXIOMS),
        "method": "Exact integer nonlinear monomial rank (D=2) via checkArithRankLowerBound_sound.",
    },
    "N06-2": {
        "theorem": "RaceToZero.LowerBoundCerts.n06_2_mul_lower_bound",
        "lower_bound": 6,
        "axioms": list(STANDARD_AXIOMS),
        "method": "Exact integer nonlinear monomial rank (D=2) via checkArithRankLowerBound_sound.",
    },
    "N06-3": {
        "theorem": "RaceToZero.LowerBoundCerts.n06_3_mul_lower_bound",
        "lower_bound": 10,
        "axioms": list(STANDARD_AXIOMS),
        "method": "Exact integer nonlinear monomial rank (D=2) via checkArithRankLowerBound_sound.",
    },
    "S02-1": {
        "theorem": "RaceToZero.LowerBoundCerts.s02_1_op_lower_bound",
        "lower_bound": 4,
        "axioms": list(STANDARD_AXIOMS),
        "method": "Exact pairwise-distinct non-unit output row count via checkLinearDistinctLowerBound_sound.",
    },
    "S02-2": {
        "theorem": "RaceToZero.LowerBoundCerts.s02_2_op_lower_bound",
        "lower_bound": 6,
        "axioms": list(STANDARD_AXIOMS),
        "method": "Exact pairwise-distinct non-unit output row count via checkLinearDistinctLowerBound_sound.",
    },
    "S02-3": {
        "theorem": "RaceToZero.LowerBoundCerts.s02_3_op_lower_bound",
        "lower_bound": 8,
        "axioms": list(STANDARD_AXIOMS),
        "method": "Exact pairwise-distinct non-unit output row count via checkLinearDistinctLowerBound_sound.",
    },
    "S03-1": {
        "theorem": "RaceToZero.LowerBoundCerts.s03_1_mul_lower_bound",
        "lower_bound": 3,
        "axioms": list(STANDARD_AXIOMS),
        "method": "Exact integer nonlinear monomial rank (D=1) via checkArithRankLowerBound_sound.",
    },
    "S03-2": {
        "theorem": "RaceToZero.LowerBoundCerts.s03_2_mul_lower_bound",
        "lower_bound": 4,
        "axioms": list(STANDARD_AXIOMS),
        "method": "Exact integer nonlinear monomial rank (D=1) via checkArithRankLowerBound_sound.",
    },
    "S03-3": {
        "theorem": "RaceToZero.LowerBoundCerts.s03_3_mul_lower_bound",
        "lower_bound": 5,
        "axioms": list(STANDARD_AXIOMS),
        "method": "Exact integer nonlinear monomial rank (D=1) via checkArithRankLowerBound_sound.",
    },
    "O03-1": {
        "theorem": "RaceToZero.LowerBoundCerts.o03_1_lower_bound_3",
        "lower_bound": 3,
        "axioms": ["Quot.sound", "propext"],
        "method": "Exhaustive Lean 4.14.0 proof that no comparator network with <= 2 comparators merges (2, 2).",
    },
    "H07-1": {
        "theorem": "RaceToZero.LowerBoundCerts.h07_1_mul_lower_bound",
        "lower_bound": 4,
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "bilinear_flattening",
        "method": "Full-space bilinear flattening rank lower bound via checkBilinearFlatteningLB_sound.",
    },
    "H07-2": {
        "theorem": "RaceToZero.LowerBoundCerts.h07_2_mul_lower_bound",
        "lower_bound": 8,
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "bilinear_flattening",
        "method": "Full-space bilinear flattening rank lower bound via checkBilinearFlatteningLB_sound.",
    },
    "H07-3": {
        "theorem": "RaceToZero.LowerBoundCerts.h07_3_mul_lower_bound",
        "lower_bound": 12,
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "bilinear_flattening",
        "method": "Full-space bilinear flattening rank lower bound via checkBilinearFlatteningLB_sound.",
    },
    "H08-1": {
        "theorem": "RaceToZero.LowerBoundCerts.h08_1_mul_lower_bound",
        "lower_bound": 6,
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "bilinear_flattening",
        "method": "Full-space bilinear flattening rank lower bound via checkBilinearFlatteningLB_sound.",
    },
    "ML061-1": {
        "theorem": "RaceToZero.Families.PolyApproxLowerBound.ml061_1_lower_bound_5",
        "lower_bound": 5,
        "incumbent_cost": 5,
        "incumbent_pr": 1033,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.PolyApproxLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "poly_approx_interval_ratio_dp",
        "method": (
            "Exact rational Lagrange-annihilation interval-ratio DP in pure core Lean 4.14.0 "
            "via checkPolyOptLowerBound_sound (ML061-1 PR #1033 incumbent = 5; scoped strictly to "
            "sequential oddOnly=true, maxDegree=9 composition; outside contract, degree-9 Paterson-Stockmeyer "
            "evaluates in 4 matmuls with error <= 0.048252720 <= 0.05)."
        ),
    },
    "ML061-2": {
        "theorem": "RaceToZero.Families.PolyApproxLowerBound.ml061_2_lower_bound_5",
        "lower_bound": 5,
        "incumbent_cost": 5,
        "incumbent_pr": 1036,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.PolyApproxLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "poly_approx_interval_ratio_dp",
        "method": (
            "Exact rational Lagrange-annihilation interval-ratio DP in pure core Lean 4.14.0 "
            "via checkPolyOptLowerBound_sound (ML061-2 PR #1036 incumbent = 5; scoped strictly to "
            "sequential oddOnly=true, maxDegree=9 composition)."
        ),
    },
    "ML061-3": {
        "theorem": "RaceToZero.Families.PolyApproxLowerBound.ml061_3_lower_bound_7",
        "lower_bound": 7,
        "incumbent_cost": 7,
        "incumbent_pr": 1034,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.PolyApproxLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "poly_approx_interval_ratio_dp",
        "method": (
            "Exact rational Lagrange-annihilation interval-ratio DP in pure core Lean 4.14.0 "
            "via checkPolyOptLowerBound_sound (ML061-3 PR #1034 incumbent = 7; narrow margin "
            "+0.0012779229 vs eps=0.10; scoped strictly to sequential oddOnly=true, maxDegree=9 composition)."
        ),
    },
    "ML062-1": {
        "theorem": "RaceToZero.Families.PolyApproxLowerBound.ml062_1_lower_bound_6",
        "lower_bound": 6,
        "incumbent_cost": 6,
        "incumbent_pr": 1035,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.PolyApproxLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "poly_approx_interval_ratio_dp",
        "method": (
            "Exact rational Lagrange-annihilation interval-ratio DP in pure core Lean 4.14.0 "
            "via checkPolyOptLowerBound_sound (ML062-1 PR #1035 incumbent = 6; scoped strictly to "
            "sequential oddOnly=true, maxDegree=9 composition)."
        ),
    },
    "ML062-2": {
        "theorem": "RaceToZero.Families.PolyApproxLowerBound.ml062_2_lower_bound_7",
        "lower_bound": 7,
        "incumbent_cost": 7,
        "incumbent_pr": 1037,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.PolyApproxLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "poly_approx_interval_ratio_dp",
        "method": (
            "Exact rational Lagrange-annihilation interval-ratio DP in pure core Lean 4.14.0 "
            "via checkPolyOptLowerBound_sound (ML062-2 PR #1037 incumbent = 7; scoped strictly to "
            "sequential oddOnly=true, maxDegree=9 composition)."
        ),
    },
    "ML062-3": {
        "theorem": "RaceToZero.Families.PolyApproxLowerBound.ml062_3_lower_bound_8",
        "lower_bound": 8,
        "incumbent_cost": 8,
        "incumbent_pr": 1038,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.PolyApproxLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "poly_approx_interval_ratio_dp",
        "method": (
            "Exact rational Lagrange-annihilation interval-ratio DP in pure core Lean 4.14.0 "
            "via checkPolyOptLowerBound_sound (ML062-3 PR #1038 incumbent = 8; scoped strictly to "
            "sequential oddOnly=true, maxDegree=9 composition)."
        ),
    },
    "A03-1": {
        "theorem": "RaceToZero.Families.ExactTilingLowerBound.exactTiling_explicit_cost_ge_activeCells",
        "lower_bound": 26,
        "incumbent_cost": 26,
        "incumbent_pr": 150,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.ExactTilingLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "exact_tiling_explicit",
        "method": ("Exact active-cell area lower bound for explicit mask cover via exactTiling_explicit_cost_ge_activeCells. (community discovery PR #150 incumbent = 26)."),
    },
    "A03-2": {
        "theorem": "RaceToZero.Families.ExactTilingLowerBound.exactTiling_explicit_cost_ge_activeCells",
        "lower_bound": 50,
        "incumbent_cost": 50,
        "incumbent_pr": 153,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.ExactTilingLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "exact_tiling_explicit",
        "method": ("Exact active-cell area lower bound for explicit mask cover via exactTiling_explicit_cost_ge_activeCells. (community discovery PR #153 incumbent = 50)."),
    },
    "A03-3": {
        "theorem": "RaceToZero.Families.ExactTilingLowerBound.exactTiling_explicit_cost_ge_activeCells",
        "lower_bound": 81,
        "incumbent_cost": 81,
        "incumbent_pr": 152,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.ExactTilingLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "exact_tiling_explicit",
        "method": ("Exact active-cell area lower bound for explicit mask cover via exactTiling_explicit_cost_ge_activeCells. (community discovery PR #152 incumbent = 81)."),
    },
    "A04-1": {
        "theorem": "RaceToZero.Families.ExactTilingLowerBound.exactTiling_explicit_cost_ge_activeCells",
        "lower_bound": 20,
        "incumbent_cost": 20,
        "incumbent_pr": 118,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.ExactTilingLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "exact_tiling_explicit",
        "method": ("Exact active-cell area lower bound for explicit mask cover via exactTiling_explicit_cost_ge_activeCells. (community discovery PR #118 incumbent = 20)."),
    },
    "A04-2": {
        "theorem": "RaceToZero.Families.ExactTilingLowerBound.exactTiling_explicit_cost_ge_activeCells",
        "lower_bound": 30,
        "incumbent_cost": 30,
        "incumbent_pr": 119,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.ExactTilingLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "exact_tiling_explicit",
        "method": ("Exact active-cell area lower bound for explicit mask cover via exactTiling_explicit_cost_ge_activeCells. (community discovery PR #119 incumbent = 30)."),
    },
    "A04-3": {
        "theorem": "RaceToZero.Families.ExactTilingLowerBound.exactTiling_explicit_cost_ge_activeCells",
        "lower_bound": 40,
        "incumbent_cost": 40,
        "incumbent_pr": 120,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.ExactTilingLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "exact_tiling_explicit",
        "method": ("Exact active-cell area lower bound for explicit mask cover via exactTiling_explicit_cost_ge_activeCells. (community discovery PR #120 incumbent = 40)."),
    },
    "A06-1": {
        "theorem": "RaceToZero.Families.ExactTilingLowerBound.exactTiling_lowerBand_cost_ge_activeCells",
        "lower_bound": 26,
        "incumbent_cost": 26,
        "incumbent_pr": 121,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.ExactTilingLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "exact_tiling_lower_band",
        "method": ("Exact active-cell area lower bound for lower-band mask cover via exactTiling_lowerBand_cost_ge_activeCells. (community discovery PR #121 incumbent = 26)."),
    },
    "A06-2": {
        "theorem": "RaceToZero.Families.ExactTilingLowerBound.exactTiling_lowerBand_cost_ge_activeCells",
        "lower_bound": 57,
        "incumbent_cost": 57,
        "incumbent_pr": 122,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.ExactTilingLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "exact_tiling_lower_band",
        "method": ("Exact active-cell area lower bound for lower-band mask cover via exactTiling_lowerBand_cost_ge_activeCells. (community discovery PR #122 incumbent = 57)."),
    },
    "A06-3": {
        "theorem": "RaceToZero.Families.ExactTilingLowerBound.exactTiling_lowerBand_cost_ge_activeCells",
        "lower_bound": 100,
        "incumbent_cost": 100,
        "incumbent_pr": 123,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.ExactTilingLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "exact_tiling_lower_band",
        "method": ("Exact active-cell area lower bound for lower-band mask cover via exactTiling_lowerBand_cost_ge_activeCells. (community discovery PR #123 incumbent = 100)."),
    },
    "S04-1": {
        "theorem": "RaceToZero.Families.ExactTilingLowerBound.exactTiling_lowerBand_cost_ge_activeCells",
        "lower_bound": 21,
        "incumbent_cost": 21,
        "incumbent_pr": 156,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.ExactTilingLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "exact_tiling_lower_band",
        "method": ("Exact active-cell area lower bound for lower-band mask cover via exactTiling_lowerBand_cost_ge_activeCells. (community discovery PR #156 incumbent = 21)."),
    },
    "S04-2": {
        "theorem": "RaceToZero.Families.ExactTilingLowerBound.exactTiling_lowerBand_cost_ge_activeCells",
        "lower_bound": 42,
        "incumbent_cost": 42,
        "incumbent_pr": 157,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.ExactTilingLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "exact_tiling_lower_band",
        "method": ("Exact active-cell area lower bound for lower-band mask cover via exactTiling_lowerBand_cost_ge_activeCells. (community discovery PR #157 incumbent = 42)."),
    },
    "S04-3": {
        "theorem": "RaceToZero.Families.ExactTilingLowerBound.exactTiling_lowerBand_cost_ge_activeCells",
        "lower_bound": 70,
        "incumbent_cost": 70,
        "incumbent_pr": 159,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.ExactTilingLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "exact_tiling_lower_band",
        "method": ("Exact active-cell area lower bound for lower-band mask cover via exactTiling_lowerBand_cost_ge_activeCells. (community discovery PR #159 incumbent = 70)."),
    },
    "ML024-1": {
        "theorem": "RaceToZero.Families.ExactTilingLowerBound.exactTiling_lowerBand_cost_ge_activeCells",
        "lower_bound": 50,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.ExactTilingLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "exact_tiling_lower_band",
        "method": ("Exact active-cell area lower bound for lower-band mask cover via exactTiling_lowerBand_cost_ge_activeCells. (shipped reference = 50; earns 0 pts)."),
    },
    "ML024-2": {
        "theorem": "RaceToZero.Families.ExactTilingLowerBound.exactTiling_lowerBand_cost_ge_activeCells",
        "lower_bound": 80,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.ExactTilingLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "exact_tiling_lower_band",
        "method": ("Exact active-cell area lower bound for lower-band mask cover via exactTiling_lowerBand_cost_ge_activeCells. (shipped reference = 80; earns 0 pts)."),
    },
    "ML024-3": {
        "theorem": "RaceToZero.Families.ExactTilingLowerBound.exactTiling_lowerBand_cost_ge_activeCells",
        "lower_bound": 117,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.ExactTilingLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "exact_tiling_lower_band",
        "method": ("Exact active-cell area lower bound for lower-band mask cover via exactTiling_lowerBand_cost_ge_activeCells. (shipped reference = 117; earns 0 pts)."),
    },
    "P05-1": {
        "theorem": "RaceToZero.Families.ExactTilingLowerBound.bucketPacking_cost_ge_minHeightAligned",
        "lower_bound": 66,
        "incumbent_cost": 66,
        "incumbent_pr": 151,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.ExactTilingLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "bucket_packing_aligned",
        "method": ("Exact min-height aligned bucket-packing lower bound via bucketPacking_cost_ge_minHeightAligned. (community discovery PR #151 incumbent = 66)."),
    },
    "P05-2": {
        "theorem": "RaceToZero.Families.ExactTilingLowerBound.bucketPacking_cost_ge_minHeightAligned",
        "lower_bound": 76,
        "incumbent_cost": 76,
        "incumbent_pr": 155,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.ExactTilingLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "bucket_packing_aligned",
        "method": ("Exact min-height aligned bucket-packing lower bound via bucketPacking_cost_ge_minHeightAligned. (community discovery PR #155 incumbent = 76)."),
    },
    "P05-3": {
        "theorem": "RaceToZero.Families.ExactTilingLowerBound.bucketPacking_cost_ge_minHeightAligned",
        "lower_bound": 100,
        "incumbent_cost": 100,
        "incumbent_pr": 154,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.ExactTilingLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "bucket_packing_aligned",
        "method": ("Exact min-height aligned bucket-packing lower bound via bucketPacking_cost_ge_minHeightAligned. (community discovery PR #154 incumbent = 100)."),
    },
    "V07-1": {
        "theorem": "RaceToZero.Families.ExactTilingLowerBound.bucketPacking_cost_ge_minHeightAligned",
        "lower_bound": 84,
        "incumbent_cost": 84,
        "incumbent_pr": 124,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.ExactTilingLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "bucket_packing_aligned",
        "method": ("Exact min-height aligned bucket-packing lower bound via bucketPacking_cost_ge_minHeightAligned. (community discovery PR #124 incumbent = 84)."),
    },
    "V07-2": {
        "theorem": "RaceToZero.Families.ExactTilingLowerBound.bucketPacking_cost_ge_minHeightAligned",
        "lower_bound": 86,
        "incumbent_cost": 86,
        "incumbent_pr": 125,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.ExactTilingLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "bucket_packing_aligned",
        "method": ("Exact min-height aligned bucket-packing lower bound via bucketPacking_cost_ge_minHeightAligned. (community discovery PR #125 incumbent = 86)."),
    },
    "V07-3": {
        "theorem": "RaceToZero.Families.ExactTilingLowerBound.bucketPacking_cost_ge_minHeightAligned",
        "lower_bound": 58,
        "incumbent_cost": 58,
        "incumbent_pr": 126,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.ExactTilingLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "bucket_packing_aligned",
        "method": ("Exact min-height aligned bucket-packing lower bound via bucketPacking_cost_ge_minHeightAligned. (community discovery PR #126 incumbent = 58)."),
    },
    "V08-1": {
        "theorem": "RaceToZero.Families.ExactTilingLowerBound.bucketPacking_cost_ge_minHeightAligned",
        "lower_bound": 72,
        "incumbent_cost": 72,
        "incumbent_pr": 165,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.ExactTilingLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "bucket_packing_aligned",
        "method": ("Exact min-height aligned bucket-packing lower bound via bucketPacking_cost_ge_minHeightAligned. (community discovery PR #165 incumbent = 72)."),
    },
    "V08-2": {
        "theorem": "RaceToZero.Families.ExactTilingLowerBound.bucketPacking_cost_ge_minHeightAligned",
        "lower_bound": 90,
        "incumbent_cost": 90,
        "incumbent_pr": 166,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.ExactTilingLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "bucket_packing_aligned",
        "method": ("Exact min-height aligned bucket-packing lower bound via bucketPacking_cost_ge_minHeightAligned. (community discovery PR #166 incumbent = 90)."),
    },
    "V08-3": {
        "theorem": "RaceToZero.Families.ExactTilingLowerBound.bucketPacking_cost_ge_minHeightAligned",
        "lower_bound": 96,
        "incumbent_cost": 96,
        "incumbent_pr": 167,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.ExactTilingLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "bucket_packing_aligned",
        "method": ("Exact min-height aligned bucket-packing lower bound via bucketPacking_cost_ge_minHeightAligned. (community discovery PR #167 incumbent = 96)."),
    },
    "ML081-1": {
        "theorem": "RaceToZero.Families.ExactTilingLowerBound.bucketPacking_cost_ge_minHeightAligned",
        "lower_bound": 120,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.ExactTilingLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "bucket_packing_aligned",
        "method": ("Exact min-height aligned bucket-packing lower bound via bucketPacking_cost_ge_minHeightAligned. (shipped reference = 120; earns 0 pts)."),
    },
    "ML081-2": {
        "theorem": "RaceToZero.Families.ExactTilingLowerBound.bucketPacking_cost_ge_minHeightAligned",
        "lower_bound": 220,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.ExactTilingLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "bucket_packing_aligned",
        "method": ("Exact min-height aligned bucket-packing lower bound via bucketPacking_cost_ge_minHeightAligned. (shipped reference = 220; earns 0 pts)."),
    },
    "ML081-3": {
        "theorem": "RaceToZero.Families.ExactTilingLowerBound.bucketPacking_cost_ge_minHeightAligned",
        "lower_bound": 292,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.ExactTilingLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "bucket_packing_aligned",
        "method": ("Exact min-height aligned bucket-packing lower bound via bucketPacking_cost_ge_minHeightAligned. (shipped reference = 292; earns 0 pts)."),
    },
    "ML031-1": {
        "theorem": "RaceToZero.Families.FusionRematLowerBound.checkMandatoryIOCert_sound",
        "lower_bound": 40,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.FusionRematLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "fusion_remat_mandatory_io",
        "method": ("Exact mandatory transitive input/output HBM IO lower bound via checkMandatoryIOCert_sound. (shipped reference = 40; earns 0 pts)."),
    },
    "ML031-2": {
        "theorem": "RaceToZero.Families.FusionRematLowerBound.checkMandatoryIOCert_sound",
        "lower_bound": 52,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.FusionRematLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "fusion_remat_mandatory_io",
        "method": ("Exact mandatory transitive input/output HBM IO lower bound via checkMandatoryIOCert_sound. (shipped reference = 52; earns 0 pts)."),
    },
    "ML031-3": {
        "theorem": "RaceToZero.Families.FusionRematLowerBound.checkMandatoryIOCert_sound",
        "lower_bound": 64,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.FusionRematLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "fusion_remat_mandatory_io",
        "method": ("Exact mandatory transitive input/output HBM IO lower bound via checkMandatoryIOCert_sound. (shipped reference = 64; earns 0 pts)."),
    },
    "ML051-1": {
        "theorem": "RaceToZero.Families.FusionRematLowerBound.checkMandatoryIOCert_sound",
        "lower_bound": 64,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.FusionRematLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "fusion_remat_mandatory_io",
        "method": ("Exact mandatory transitive input/output HBM IO lower bound via checkMandatoryIOCert_sound. (shipped reference = 64; earns 0 pts)."),
    },
    "ML051-2": {
        "theorem": "RaceToZero.Families.FusionRematLowerBound.checkMandatoryIOCert_sound",
        "lower_bound": 84,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.FusionRematLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "fusion_remat_mandatory_io",
        "method": ("Exact mandatory transitive input/output HBM IO lower bound via checkMandatoryIOCert_sound. (shipped reference = 84; earns 0 pts)."),
    },
    "ML051-3": {
        "theorem": "RaceToZero.Families.FusionRematLowerBound.checkMandatoryIOCert_sound",
        "lower_bound": 104,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.FusionRematLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "fusion_remat_mandatory_io",
        "method": ("Exact mandatory transitive input/output HBM IO lower bound via checkMandatoryIOCert_sound. (shipped reference = 104; earns 0 pts)."),
    },
    "ML053-1": {
        "theorem": "RaceToZero.Families.FusionRematLowerBound.checkMandatoryIOCert_sound",
        "lower_bound": 80,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.FusionRematLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "fusion_remat_mandatory_io",
        "method": ("Exact mandatory transitive input/output HBM IO lower bound via checkMandatoryIOCert_sound. (shipped reference = 80; earns 0 pts)."),
    },
    "ML053-2": {
        "theorem": "RaceToZero.Families.FusionRematLowerBound.checkMandatoryIOCert_sound",
        "lower_bound": 104,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.FusionRematLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "fusion_remat_mandatory_io",
        "method": ("Exact mandatory transitive input/output HBM IO lower bound via checkMandatoryIOCert_sound. (shipped reference = 104; earns 0 pts)."),
    },
    "ML053-3": {
        "theorem": "RaceToZero.Families.FusionRematLowerBound.checkMandatoryIOCert_sound",
        "lower_bound": 128,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.FusionRematLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "fusion_remat_mandatory_io",
        "method": ("Exact mandatory transitive input/output HBM IO lower bound via checkMandatoryIOCert_sound. (shipped reference = 128; earns 0 pts)."),
    },
    "ML065-1": {
        "theorem": "RaceToZero.Families.FusionRematLowerBound.checkMandatoryIOCert_sound",
        "lower_bound": 52,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.FusionRematLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "fusion_remat_mandatory_io",
        "method": ("Exact mandatory transitive input/output HBM IO lower bound via checkMandatoryIOCert_sound. (shipped reference = 52; earns 0 pts)."),
    },
    "ML065-2": {
        "theorem": "RaceToZero.Families.FusionRematLowerBound.checkMandatoryIOCert_sound",
        "lower_bound": 78,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.FusionRematLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "fusion_remat_mandatory_io",
        "method": ("Exact mandatory transitive input/output HBM IO lower bound via checkMandatoryIOCert_sound. (shipped reference = 78; earns 0 pts)."),
    },
    "ML065-3": {
        "theorem": "RaceToZero.Families.FusionRematLowerBound.checkMandatoryIOCert_sound",
        "lower_bound": 104,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.FusionRematLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "fusion_remat_mandatory_io",
        "method": ("Exact mandatory transitive input/output HBM IO lower bound via checkMandatoryIOCert_sound. (shipped reference = 104; earns 0 pts)."),
    },
    "ML066-1": {
        "theorem": "RaceToZero.Families.FusionRematLowerBound.checkMandatoryIOCert_sound",
        "lower_bound": 90,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.FusionRematLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "fusion_remat_mandatory_io",
        "method": ("Exact mandatory transitive input/output HBM IO lower bound via checkMandatoryIOCert_sound. (shipped reference = 90; earns 0 pts)."),
    },
    "ML066-2": {
        "theorem": "RaceToZero.Families.FusionRematLowerBound.checkMandatoryIOCert_sound",
        "lower_bound": 120,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.FusionRematLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "fusion_remat_mandatory_io",
        "method": ("Exact mandatory transitive input/output HBM IO lower bound via checkMandatoryIOCert_sound. (shipped reference = 120; earns 0 pts)."),
    },
    "ML066-3": {
        "theorem": "RaceToZero.Families.FusionRematLowerBound.checkMandatoryIOCert_sound",
        "lower_bound": 150,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.FusionRematLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "fusion_remat_mandatory_io",
        "method": ("Exact mandatory transitive input/output HBM IO lower bound via checkMandatoryIOCert_sound. (shipped reference = 150; earns 0 pts)."),
    },
    "C05-1": {
        "theorem": "RaceToZero.Families.BitwiseDegreeLowerBound.bitwiseCircuit_nonlinear_ge_maxAnfDegree_sub_one",
        "lower_bound": 3,
        "incumbent_cost": 3,
        "incumbent_pr": 246,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.BitwiseDegreeLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "bitwise_anf_degree",
        "method": ("Exact Boyar-Peralta GF(2) ANF algebraic degree minus 1 lower bound via bitwiseCircuit_nonlinear_ge_maxAnfDegree_sub_one. (community discovery PR #246 incumbent = 3)."),
    },
    "C05-2": {
        "theorem": "RaceToZero.Families.BitwiseDegreeLowerBound.bitwiseCircuit_nonlinear_ge_maxAnfDegree_sub_one",
        "lower_bound": 4,
        "incumbent_cost": 4,
        "incumbent_pr": 250,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.BitwiseDegreeLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "bitwise_anf_degree",
        "method": ("Exact Boyar-Peralta GF(2) ANF algebraic degree minus 1 lower bound via bitwiseCircuit_nonlinear_ge_maxAnfDegree_sub_one. (community discovery PR #250 incumbent = 4)."),
    },
    "C05-3": {
        "theorem": "RaceToZero.Families.BitwiseDegreeLowerBound.bitwiseCircuit_nonlinear_ge_maxAnfDegree_sub_one",
        "lower_bound": 5,
        "incumbent_cost": 5,
        "incumbent_pr": 251,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.BitwiseDegreeLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "bitwise_anf_degree",
        "method": ("Exact Boyar-Peralta GF(2) ANF algebraic degree minus 1 lower bound via bitwiseCircuit_nonlinear_ge_maxAnfDegree_sub_one. (community discovery PR #251 incumbent = 5)."),
    },
    "Q05-1": {
        "theorem": "RaceToZero.Families.BitwiseDegreeLowerBound.bitwiseCircuit_nonlinear_ge_maxAnfDegree_sub_one",
        "lower_bound": 2,
        "incumbent_cost": 2,
        "incumbent_pr": 261,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.BitwiseDegreeLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "bitwise_anf_degree",
        "method": ("Exact Boyar-Peralta GF(2) ANF algebraic degree minus 1 lower bound via bitwiseCircuit_nonlinear_ge_maxAnfDegree_sub_one. (community discovery PR #261 incumbent = 2)."),
    },
    "Q05-2": {
        "theorem": "RaceToZero.Families.BitwiseDegreeLowerBound.bitwiseCircuit_nonlinear_ge_maxAnfDegree_sub_one",
        "lower_bound": 2,
        "incumbent_cost": 2,
        "incumbent_pr": 262,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.BitwiseDegreeLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "bitwise_anf_degree",
        "method": ("Exact Boyar-Peralta GF(2) ANF algebraic degree minus 1 lower bound via bitwiseCircuit_nonlinear_ge_maxAnfDegree_sub_one. (community discovery PR #262 incumbent = 2)."),
    },
    "Q05-3": {
        "theorem": "RaceToZero.Families.BitwiseDegreeLowerBound.bitwiseCircuit_nonlinear_ge_maxAnfDegree_sub_one",
        "lower_bound": 3,
        "incumbent_cost": 3,
        "incumbent_pr": 263,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.BitwiseDegreeLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "bitwise_anf_degree",
        "method": ("Exact Boyar-Peralta GF(2) ANF algebraic degree minus 1 lower bound via bitwiseCircuit_nonlinear_ge_maxAnfDegree_sub_one. (community discovery PR #263 incumbent = 3)."),
    },
    "P02-1": {
        "theorem": "RaceToZero.Families.CommPortLowerBound.commSchedule_cost_ge_portLowerBound",
        "lower_bound": 48,
        "incumbent_cost": 48,
        "incumbent_pr": 643,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.CommPortLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "comm_port_lower_bound",
        "method": ("Exact alpha-beta ingress/egress port lower bound (minEdgeCost=1) via commSchedule_cost_ge_portLowerBound. (community discovery PR #643 incumbent = 48)."),
    },
    "P02-2": {
        "theorem": "RaceToZero.Families.CommPortLowerBound.commSchedule_cost_ge_portLowerBound",
        "lower_bound": 80,
        "incumbent_cost": 80,
        "incumbent_pr": 644,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.CommPortLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "comm_port_lower_bound",
        "method": ("Exact alpha-beta ingress/egress port lower bound (minEdgeCost=1) via commSchedule_cost_ge_portLowerBound. (community discovery PR #644 incumbent = 80)."),
    },
    "P02-3": {
        "theorem": "RaceToZero.Families.CommPortLowerBound.commSchedule_cost_ge_portLowerBound",
        "lower_bound": 120,
        "incumbent_cost": 120,
        "incumbent_pr": 645,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.CommPortLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "comm_port_lower_bound",
        "method": ("Exact alpha-beta ingress/egress port lower bound (minEdgeCost=1) via commSchedule_cost_ge_portLowerBound. (community discovery PR #645 incumbent = 120)."),
    },
    "P03-1": {
        "theorem": "RaceToZero.Families.CommPortLowerBound.commSchedule_cost_ge_portLowerBound",
        "lower_bound": 48,
        "incumbent_cost": 48,
        "incumbent_pr": 646,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.CommPortLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "comm_port_lower_bound",
        "method": ("Exact alpha-beta ingress/egress port lower bound (minEdgeCost=1) via commSchedule_cost_ge_portLowerBound. (community discovery PR #646 incumbent = 48)."),
    },
    "P03-2": {
        "theorem": "RaceToZero.Families.CommPortLowerBound.commSchedule_cost_ge_portLowerBound",
        "lower_bound": 80,
        "incumbent_cost": 80,
        "incumbent_pr": 647,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.CommPortLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "comm_port_lower_bound",
        "method": ("Exact alpha-beta ingress/egress port lower bound (minEdgeCost=1) via commSchedule_cost_ge_portLowerBound. (community discovery PR #647 incumbent = 80)."),
    },
    "P03-3": {
        "theorem": "RaceToZero.Families.CommPortLowerBound.commSchedule_cost_ge_portLowerBound",
        "lower_bound": 120,
        "incumbent_cost": 120,
        "incumbent_pr": 648,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.CommPortLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "comm_port_lower_bound",
        "method": ("Exact alpha-beta ingress/egress port lower bound (minEdgeCost=1) via commSchedule_cost_ge_portLowerBound. (community discovery PR #648 incumbent = 120)."),
    },
    "ML085-1": {
        "theorem": "RaceToZero.Families.CommPortLowerBound.commSchedule_cost_ge_portLowerBound",
        "lower_bound": 51,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.CommPortLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "comm_port_lower_bound",
        "method": ("Exact alpha-beta ingress/egress port lower bound (minEdgeCost=1) via commSchedule_cost_ge_portLowerBound. (shipped reference = 51; earns 0 pts)."),
    },
    "ML085-2": {
        "theorem": "RaceToZero.Families.CommPortLowerBound.commSchedule_cost_ge_portLowerBound",
        "lower_bound": 115,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.CommPortLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "comm_port_lower_bound",
        "method": ("Exact alpha-beta ingress/egress port lower bound (minEdgeCost=1) via commSchedule_cost_ge_portLowerBound. (shipped reference = 115; earns 0 pts)."),
    },
    "ML085-3": {
        "theorem": "RaceToZero.Families.CommPortLowerBound.commSchedule_cost_ge_portLowerBound",
        "lower_bound": 203,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.CommPortLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "comm_port_lower_bound",
        "method": ("Exact alpha-beta ingress/egress port lower bound (minEdgeCost=1) via commSchedule_cost_ge_portLowerBound. (shipped reference = 203; earns 0 pts)."),
    },
    "ML032-1": {
        "theorem": "RaceToZero.Families.CommPortLowerBound.commSchedule_cost_ge_portLowerBound",
        "lower_bound": 48,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.CommPortLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "comm_port_lower_bound",
        "method": ("Exact alpha-beta ingress/egress port lower bound (weighted ring minEdgeCost=2) via commSchedule_cost_ge_portLowerBound. (shipped reference = 48; earns 0 pts)."),
    },
    "ML032-2": {
        "theorem": "RaceToZero.Families.CommPortLowerBound.commSchedule_cost_ge_portLowerBound",
        "lower_bound": 110,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.CommPortLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "comm_port_lower_bound",
        "method": ("Exact alpha-beta ingress/egress port lower bound (weighted ring minEdgeCost=2) via commSchedule_cost_ge_portLowerBound. (shipped reference = 110; earns 0 pts)."),
    },
    "ML032-3": {
        "theorem": "RaceToZero.Families.CommPortLowerBound.commSchedule_cost_ge_portLowerBound",
        "lower_bound": 196,
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.CommPortLowerBound && python3 check_axioms.py",
        "axioms": list(STANDARD_AXIOMS),
        "proof_family": "comm_port_lower_bound",
        "method": ("Exact alpha-beta ingress/egress port lower bound (weighted ring minEdgeCost=2) via commSchedule_cost_ge_portLowerBound. (shipped reference = 196; earns 0 pts)."),
    },
}

# Authoritative spec-vs-reality classification for all 22 competitive races (P0 #3).
RACE_SCOPE_METADATA: dict[str, dict[str, str]] = {
    "A04": {
        "contract_classification": "scheduling_abstraction",
        "executable_scope_note": (
            "Discrete 2D exact mask-cover tiling schedule over frozen 8x8, 12x12, and 16x16 "
            "explicit document-block masks (max_tiles = 16, 24, 32). Minimizes total tile slots; "
            "does not verify floating-point attention kernel equivalence."
        ),
    },
    "A06": {
        "contract_classification": "scheduling_abstraction",
        "executable_scope_note": (
            "Discrete 2D exact mask-cover tiling schedule over frozen 8x8 (band 4), 12x12 (band 6), "
            "and 16x16 (band 8) lower-band masks (max_tiles = 16, 24, 32). Minimizes total tile slots; "
            "does not verify floating-point attention kernel equivalence."
        ),
    },
    "CL13": {
        "contract_classification": "complete_problem",
        "executable_scope_note": (
            "Exact stable comparator-network sorting over all 2^N 0-1 inputs for widths N = 8, 10, 12 "
            "with Lean-verified multiset preservation and (key, origIdx) tie-break stability."
        ),
    },
    "H05": {
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": (
            "Exact integer ArithDAG polynomial subproblem (num_inputs = 8, 12, 16; outputs = 2, 3, 4; "
            "cost = scalar multiplications). Formally proved optimal under v1 contract via nonlinear "
            "monomial rank; does not cover full large-scale floating-point tridiagonal solves."
        ),
    },
    "H07": {
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": (
            "Exact integer ArithDAG coupled bilinear cosine-rotation transform (v2 successor to formally "
            "optimal H07 v1; num_inputs = 12, 14, 16; outputs = 8, 10, 12; cost = scalar multiplications "
            "under fixed add/sub and op caps), not full floating-point 1D/2D DCT kernels."
        ),
    },
    "H08": {
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": (
            "Exact integer ArithDAG symmetric 5-tap polyphase filter subproblem (num_inputs = 9, 10, 11; "
            "outputs = 2, 3, 4; cost = scalar multiplications under fixed add/sub and op caps), "
            "not full floating-point audio/image resampling pipelines."
        ),
    },
    "I01": {
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": (
            "Exact integer LinearDAG 1D 4-tap edge-filter bank (num_inputs = 6, 8, 10; "
            "outputs = 3, 5, 7; cost = binary additions/subtractions), representing the core "
            "linear stencil algebra rather than full 2D image memory pipelines."
        ),
    },
    "I02": {
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": (
            "Exact integer LinearDAG 1D 4-tap box-filter bank (num_inputs = 6, 8, 10; "
            "outputs = 3, 5, 7; cost = binary additions/subtractions), representing the core "
            "sliding-window linear algebra rather than full 2D image buffers."
        ),
    },
    "I05": {
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": (
            "Exact integer ArithDAG bilinear interpolation subproblem (num_inputs = 8, 12, 16; "
            "outputs = 2, 3, 4; cost = scalar multiplications). Formally proved optimal under v1 "
            "contract via nonlinear monomial rank; does not cover full image-resampling pipelines."
        ),
    },
    "I06": {
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": (
            "Exact integer ArithDAG affine/vertex transform subproblem (num_inputs = 5, 7, 9; "
            "outputs = 4, 6, 8; cost = scalar multiplications). Formally proved optimal under v1 "
            "contract via nonlinear monomial rank; does not cover full 3D mesh pipelines."
        ),
    },
    "K04": {
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": (
            "Exact integer ArithDAG symmetric centred-product subproblem (num_inputs = 3, 4, 5; "
            "outputs = 3, 6, 10 quadratic polynomials; cost = scalar multiplications). Formally proved "
            "optimal under v1 contract via nonlinear monomial rank; does not represent full 128x16 PCA."
        ),
    },
    "K08": {
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": (
            "Exact integer LinearDAG prefix/suffix histogram-split subproblem (num_inputs = 6, 8, 10; "
            "outputs = 8, 12, 16; cost = binary additions/subtractions), capturing exact split-sum "
            "reuse rather than full decision-tree training."
        ),
    },
    "N02": {
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": (
            "Exact integer ArithDAG batched degree-3 polynomial evaluation (num_inputs = 4, 5, 6; "
            "outputs = 2, 3, 4; cost = scalar multiplications under fixed add/sub and op caps)."
        ),
    },
    "N03": {
        "contract_classification": "scheduling_abstraction",
        "executable_scope_note": (
            "Discrete row-reordering and fully-associative LRU cache-miss + permutation/restoration "
            "block-transfer model over frozen clustered sparse block matrices (16, 32, 64 block rows; "
            "cache capacity 5, 6, 7). Abstracts away floating-point SpMV arithmetic."
        ),
    },
    "N06": {
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": (
            "Exact integer ArithDAG pairwise squared-difference subproblem (num_inputs = 3, 4, 5; "
            "outputs = 3, 6, 10 quadratic polynomials; cost = scalar multiplications). Formally proved "
            "optimal under v1 contract via nonlinear monomial rank; does not cover full N x D matrices."
        ),
    },
    "O01": {
        "contract_classification": "complete_problem",
        "executable_scope_note": (
            "Exact median-selecting comparator networks over all 2^N 0-1 inputs for widths "
            "N = 5 (mid=2), N = 6 (mid=2), and N = 7 (mid=3), minimizing compare-exchange count."
        ),
    },
    "O02": {
        "contract_classification": "complete_problem",
        "executable_scope_note": (
            "Exact stable top-k comparator networks for (N=16, k=3), (N=32, k=5), and (N=64, k=8), "
            "minimizing compare-exchange count. O02-1 uses unrestricted Hamming-weight<=3 Lean "
            "verification; O02-2 is verifier-limited and O02-3 is certificate-scoped."
        ),
    },
    "O03": {
        "contract_classification": "complete_problem",
        "executable_scope_note": (
            "Exact bounded-depth comparator networks merging two sorted runs of sizes (2, 2) depth<=4, "
            "(4, 4) depth<=5, and (8, 8) depth<=6. O03-1 is formally proved optimal (M(2,2)=3); "
            "O03-2 and O03-3 remain open."
        ),
    },
    "S01": {
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": (
            "Exact integer LinearDAG inclusive prefix-sum circuit (num_inputs = 6, 8, 10; "
            "outputs = 6, 8, 10; cost = binary additions), without an explicit parallel-depth cap."
        ),
    },
    "S02": {
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": (
            "Exact integer LinearDAG segmented prefix-sum subproblem (num_inputs = 6, 8, 10; "
            "outputs = 6, 8, 10; 4, 6, 8 distinct non-unit rows; cost = binary additions). Formally "
            "proved optimal under v1 contract."
        ),
    },
    "S03": {
        "contract_classification": "mathematical_subproblem",
        "executable_scope_note": (
            "Exact integer ArithDAG affine-recurrence subproblem (num_inputs = 5, 6, 7; "
            "outputs = 3, 4, 5; cost = scalar multiplications). Formally proved optimal under v1 "
            "contract via nonlinear monomial rank."
        ),
    },
    "V07": {
        "contract_classification": "scheduling_abstraction",
        "executable_scope_note": (
            "Discrete grouped tile-height packing schedule across 4, 6, and 8 expert groups "
            "(allowed_heights = [2, 4, 8, 16, 32]), minimizing padded tile-row slots; does not "
            "verify floating-point MoE routing or GEMM kernel equivalence."
        ),
    },
}


def compute_executable_shape(case_obj: dict[str, Any]) -> dict[str, int | float | str]:
    """Derive truthful compact executable shape strictly from case ``spec_data``."""
    sd = case_obj.get("spec_data")
    if not isinstance(sd, dict):
        raw_shape = case_obj.get("shape")
        if isinstance(raw_shape, dict) and raw_shape:
            return {
                str(k): (v if isinstance(v, (int, float, str)) and not isinstance(v, bool) else str(v))
                for k, v in raw_shape.items()
            }
        return {"case": str(case_obj.get("case_id", ""))}

    shape: dict[str, int | float | str] = {}
    for key in (
        "rows",
        "cols",
        "band_width",
        "max_tiles",
        "mask_mode",
        "num_rows",
        "cache_capacity",
        "perm_table_blocks",
        "restore_rows_per_block",
        "width",
        "top_k",
        "mid",
        "n1",
        "n2",
        "max_comparators",
        "max_depth",
        "num_inputs",
        "max_ops",
        "max_muls",
        "max_add_subs",
        "max_l1",
        "cost_metric",
        "cost_mode",
        "semiring",
        "num_nodes",
        "capacity",
        "load_cost",
        "store_cost",
        "recompute_cost",
        "num_ranks",
        "num_chunks",
        "port_limit",
        "max_rounds",
        "max_transfers",
        "alpha",
        # Milestone 5 ML Frontier verifier families (BilinearTensor, QuantizedLinear, CertifiedPolyApprox)
        "n_a",
        "n_b",
        "n_c",
        "max_rank",
        "max_add_ops",
        "max_denom",
        "n_in",
        "n_out",
        "max_l1_norm",
        "max_shift",
        "domain_scale",
        "domain_lo",
        "domain_hi",
        "eps_num",
        "eps_den",
        "max_steps",
        "max_degree",
        "max_matmuls",
    ):
        val = sd.get(key)
        if isinstance(val, (int, float, str)) and not isinstance(val, bool):
            shape[key] = val
    if isinstance(sd.get("allow_recompute"), bool):
        shape["allow_recompute"] = "true" if sd["allow_recompute"] else "false"
    if isinstance(sd.get("edges"), list):
        shape["num_edges"] = len(sd["edges"])
    if isinstance(sd.get("target_truth_tables"), list):
        shape["num_outputs"] = len(sd["target_truth_tables"])
    if isinstance(sd.get("target_matrix"), list):
        shape["num_outputs"] = len(sd["target_matrix"])

    if isinstance(sd.get("target_polys"), list):
        shape["num_outputs"] = len(sd["target_polys"])
    if isinstance(sd.get("matrix_W"), list):
        shape["num_outputs"] = len(sd["matrix_W"])
    if isinstance(sd.get("expected_counts"), list):
        shape["num_groups"] = len(sd["expected_counts"])
        shape["total_items"] = int(sum(int(x) for x in sd["expected_counts"]))
    if isinstance(sd.get("allowed_heights"), list):
        shape["allowed_heights"] = ",".join(str(int(h)) for h in sd["allowed_heights"])
    if sd.get("alg_block") == "bilin_tensor" and isinstance(sd.get("entries"), list):
        shape["num_entries"] = len(sd["entries"])
    if sd.get("alg_block") == "quant_linear" and isinstance(sd.get("target_rows"), list):
        shape["nnz"] = int(sum(len(r) for r in sd["target_rows"] if isinstance(r, list)))
    if sd.get("alg_block") == "poly_approx" and isinstance(sd.get("odd_only"), bool):
        shape["odd_only"] = "true" if sd["odd_only"] else "false"
    return shape


def _poly_nonlinear_rank(target_polys: list[Any]) -> int:
    nl_monos: set[tuple[int, ...]] = set()
    rows: list[dict[tuple[int, ...], int]] = []
    for poly in target_polys:
        acc: dict[tuple[int, ...], int] = {}
        for term in poly:
            if isinstance(term, dict):
                mono = tuple(sorted(int(v) for v in term["monomial"]))
                coeff = int(term["coeff"])
            else:
                mono = tuple(sorted(int(v) for v in term[0]))
                coeff = int(term[1])
            if len(mono) >= 2:
                acc[mono] = acc.get(mono, 0) + coeff
        acc = {k: v for k, v in acc.items() if v != 0}
        nl_monos.update(acc.keys())
        rows.append(acc)
    cols = sorted(nl_monos)
    if not cols or not rows:
        return 0
    mat = [[Fraction(r.get(c, 0)) for c in cols] for r in rows]
    rank = 0
    nr, nc = len(mat), len(cols)
    for col in range(nc):
        piv = next((r for r in range(rank, nr) if mat[r][col] != 0), None)
        if piv is None:
            continue
        mat[rank], mat[piv] = mat[piv], mat[rank]
        pv = mat[rank][col]
        mat[rank] = [x / pv for x in mat[rank]]
        for r in range(nr):
            if r != rank and mat[r][col] != 0:
                fac = mat[r][col]
                mat[r] = [mat[r][j] - fac * mat[rank][j] for j in range(nc)]
        rank += 1
    return rank


def _distinct_nonunit_rows(matrix_w: list[list[int]]) -> int:
    return len({tuple(int(x) for x in row) for row in matrix_w if sum(abs(int(x)) for x in row) != 1})


def _o03_1_exhaustive_min_check() -> bool:
    pairs = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    for c1 in pairs:
        for c2 in pairs:
            ok = True
            for i in range(3):
                for j in range(3):
                    arr = [0] * i + [1] * (2 - i) + [0] * j + [1] * (2 - j)
                    for u, v in (c1, c2):
                        if arr[u] > arr[v]:
                            arr[u], arr[v] = arr[v], arr[u]
                    if arr != sorted(arr):
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                return False
    return True


def _lru_n03_cost(sd: dict[str, Any], order: list[int]) -> int:
    rows = sd["rows"]
    cap = int(sd["cache_capacity"])
    pb = int(sd["perm_table_blocks"])
    rpb = int(sd["restore_rows_per_block"])
    cache: list[int] = []
    misses = 0
    for r in order:
        for blk in rows[r]:
            if blk in cache:
                cache.remove(blk)
                cache.insert(0, blk)
            else:
                misses += 1
                cache.insert(0, blk)
                if len(cache) > cap:
                    cache.pop()
    if all(order[i] == i for i in range(len(order))):
        return misses
    displaced = sum(1 for i, v in enumerate(order) if v != i)
    restore = (displaced + rpb - 1) // rpb if displaced else 0
    return misses + pb + restore


def _load_live_ledger_best_by_case(ledger_path: Path = LEDGER_PATH) -> dict[str, int]:
    best: dict[str, int] = {}
    if not ledger_path.is_file():
        return best
    for raw_line in ledger_path.read_text(encoding="utf-8").splitlines():
        line = raw_line.strip()
        if not line:
            continue
        ev = json.loads(line)
        if ev.get("type") != "plan_evaluated" or not ev.get("proof_verified"):
            continue
        cid = ev.get("case_id")
        cost = ev.get("work_cost")
        if isinstance(cid, str) and type(cost) is int:
            if cid not in best or cost < best[cid]:
                best[cid] = cost
    return best


def _prune_median(n: int, mid: int, wires: list[tuple[int, int]]) -> list[list[int]]:
    cur = list(wires)
    changed = True
    while changed:
        changed = False
        for i in range(len(cur) - 1, -1, -1):
            cand = cur[:i] + cur[i + 1 :]
            ok = True
            for bits in range(1 << n):
                arr = [(bits >> k) & 1 for k in range(n)]
                exp = sorted(arr)[mid]
                for u, v in cand:
                    if arr[u] > arr[v]:
                        arr[u], arr[v] = arr[v], arr[u]
                if arr[mid] != exp:
                    ok = False
                    break
            if ok:
                cur = cand
                changed = True
                break
    return [[u, v] for u, v in cur]


def _find_demonstrated_witness(
    race_entry: dict[str, Any],
    case_obj: dict[str, Any],
    *,
    live_best_by_case: dict[str, int],
) -> tuple[int | None, str | None]:
    """Construct and independently verify a concrete candidate strictly beating ``reference_cost``."""
    rid = str(race_entry["race_id"])
    cid = str(case_obj["case_id"])
    ref_cost = int(case_obj["reference_cost"])
    sd = case_obj.get("spec_data") or {}

    # 0. Live verified community record in events/ledger.jsonl already beats shipped reference!
    if cid in live_best_by_case and live_best_by_case[cid] < ref_cost:
        return live_best_by_case[cid], "Verified live community record in events/ledger.jsonl."

    plan: dict[str, Any] | None = None
    method: str | None = None

    if rid in ("A03", "A04"):
        tiles = [
            [r_idx, r_idx + 1, min(ones), max(ones) + 1]
            for r_idx, row in enumerate(sd["mask"])
            if (ones := [j for j, v in enumerate(row) if v])
        ]
        plan = {"case_id": cid, "tiles": tiles}
        method = "Row-strip exact mask cover achieving exact nnz tile-slot lower bound."

    elif rid in ("A06", "S04"):
        rows, cols, bw = int(sd["rows"]), int(sd["cols"]), int(sd["band_width"])
        tiles = [
            [r_idx, r_idx + 1, max(0, r_idx - bw + 1), min(cols, r_idx + 1)]
            for r_idx in range(rows)
        ]
        plan = {"case_id": cid, "tiles": tiles}
        method = "Row-strip exact lower-band cover achieving exact nnz tile-slot lower bound."

    elif rid in ("V07", "V08", "P05"):
        h = min(int(x) for x in sd["allowed_heights"])
        groups = [
            {
                "group_id": g_idx,
                "actual_rows": int(cnt),
                "tile_height": h,
                "tile_count": (int(cnt) + h - 1) // h,
            }
            for g_idx, cnt in enumerate(sd["expected_counts"])
        ]
        plan = {"case_id": cid, "groups": groups}
        method = f"Fine-grained grouped packing at minimum allowed tile_height={h}."

    elif rid == "C06":
        n = int(sd["num_inputs"])
        k = len(sd["matrix_W"])
        ops = [["add", 0, 1], ["add", 2, 3], ["add", n, n + 1]]
        outs, prev = [n + 2], n + 2
        for i in range(1, k):
            ops.append(["sub", prev, i - 1])
            t = n + len(ops) - 1
            ops.append(["add", t, i + 3])
            prev = n + len(ops) - 1
            outs.append(prev)
        plan = {"case_id": cid, "ops": ops, "out": outs}
        method = "Sliding-window recurrence (y_i = y_{i-1} - x_{i-1} + x_{i+3})."

    elif rid in ("N05", "C03", "R04", "V03", "V04", "E04", "K02"):
        # Concrete factored bilinear witnesses strictly beating partial references
        n = int(sd["num_inputs"])
        ops_a: list[list[Any]] = []
        def _a_op(k: str, a: int, b: int) -> int:
            idx_n = n + len(ops_a)
            ops_a.append([k, a, b])
            return idx_n
        outs_a: list[int] = []
        if rid == "N05":
            reps = n // 4
            for k in range(reps):
                a, b, c, d = 4 * k, 4 * k + 1, 4 * k + 2, 4 * k + 3
                ac = _a_op("mul", a, c)
                bd = _a_op("mul", b, d)
                p3 = _a_op("mul", _a_op("add", a, b), _a_op("add", c, d))
                outs_a.extend([_a_op("sub", ac, bd), _a_op("sub", _a_op("sub", p3, ac), bd)])
            method = "Full Gauss 3-mul factoring across all complex butterflies."
        elif rid == "C03":
            reps = n // 4
            for k in range(reps):
                a0, a1, w0, w1 = 4 * k, 4 * k + 1, 4 * k + 2, 4 * k + 3
                p0 = _a_op("mul", a0, w0)
                p2 = _a_op("mul", a1, w1)
                pm = _a_op("mul", _a_op("add", a0, a1), _a_op("add", w0, w1))
                p1 = _a_op("sub", _a_op("sub", pm, p0), p2)
                outs_a.extend([p0, p1, p2])
            method = "Full Karatsuba 3-mul factoring across all 2-tap transposed convolutions."
        elif rid == "R04":
            reps = (n - 6) // 2
            kv0 = _a_op("add", _a_op("mul", 0, 4), _a_op("mul", 2, 5))
            kv1 = _a_op("add", _a_op("mul", 1, 4), _a_op("mul", 3, 5))
            for k in range(reps):
                q0, q1 = 6 + 2 * k, 7 + 2 * k
                outs_a.append(_a_op("add", _a_op("mul", q0, kv0), _a_op("mul", q1, kv1)))
            method = "Full associative Q*(K^T*V) contraction."
        elif rid == "V03":
            reps = n // 4
            for k in range(reps):
                v0, v1, v2, v3 = 4 * k, 4 * k + 1, 4 * k + 2, 4 * k + 3
                pc = _a_op("mul", _a_op("add", v0, v1), _a_op("add", v2, v3))
                p01 = _a_op("mul", v0, v1)
                p23 = _a_op("mul", v2, v3)
                outs_a.append(_a_op("add", _a_op("add", pc, p01), p23))
            method = "Full 3-mul block-cross factoring across all latent interaction blocks."
        elif rid == "V04":
            blocks = (n - 4) // 4
            a00, a01, a10, a11 = 0, 1, 2, 3
            for k in range(blocks):
                b00, b01, b10, b11 = 4 + 4 * k, 5 + 4 * k, 6 + 4 * k, 7 + 4 * k
                m1 = _a_op("mul", _a_op("add", a00, a11), _a_op("add", b00, b11))
                m2 = _a_op("mul", _a_op("add", a10, a11), b00)
                m3 = _a_op("mul", a00, _a_op("sub", b01, b11))
                m4 = _a_op("mul", a11, _a_op("sub", b10, b00))
                m5 = _a_op("mul", _a_op("add", a00, a01), b11)
                m6 = _a_op("mul", _a_op("sub", a10, a00), _a_op("add", b00, b01))
                m7 = _a_op("mul", _a_op("sub", a01, a11), _a_op("add", b10, b11))
                c00 = _a_op("add", _a_op("sub", _a_op("add", m1, m4), m5), m7)
                c01 = _a_op("add", m3, m5)
                c10 = _a_op("add", m2, m4)
                c11 = _a_op("add", _a_op("add", _a_op("sub", m1, m2), m3), m6)
                outs_a.extend([c00, c01, c10, c11])
            method = "Full Strassen 7-mul factoring across all 2x2 matrix blocks."
        elif rid == "E04":
            reps = n // 4
            for k in range(reps):
                a, b, c, d = 4 * k, 4 * k + 1, 4 * k + 2, 4 * k + 3
                aa, bb, cc, dd = _a_op("mul", a, a), _a_op("mul", b, b), _a_op("mul", c, c), _a_op("mul", d, d)
                outs_a.extend([
                    _a_op("add", aa, bb),
                    _a_op("add", _a_op("mul", a, c), _a_op("mul", b, d)),
                    _a_op("add", cc, dd),
                    _a_op("add", aa, cc),
                    _a_op("add", _a_op("mul", a, b), _a_op("mul", c, d)),
                    _a_op("add", bb, dd),
                ])
            method = "Full square-term sharing between Left and Right Kronecker Gram blocks."
        elif rid == "K02":
            m = (n - 4) // 2
            for qi in range(2):
                q0, q1 = 2 * qi, 2 * qi + 1
                for k in range(m):
                    p0, p1 = 4 + 2 * k, 5 + 2 * k
                    d0 = _a_op("sub", q0, p0)
                    d1 = _a_op("sub", q1, p1)
                    outs_a.append(_a_op("add", _a_op("mul", d0, d0), _a_op("mul", d1, d1)))
            method = "Direct squared-difference factoring (q - p)^2 avoiding separate norm expansions."
        plan = {"case_id": cid, "ops": ops_a, "out": outs_a}

    elif rid in ("S05", "S06"):
        w = int(sd["width"])
        known_opt: dict[int, list[list[int]]] = {
            6: [[0,1],[2,3],[4,5],[0,2],[1,3],[0,4],[2,4],[1,5],[3,5],[1,2],[3,4],[2,3]],
            7: [[0,6],[2,3],[4,5],[0,2],[1,4],[3,6],[0,1],[2,5],[3,4],[1,2],[4,6],[2,3],[4,5],[1,2],[3,4],[5,6]],
            8: [[0,2],[1,3],[4,6],[5,7],[0,4],[1,5],[2,6],[3,7],[0,1],[2,3],[4,5],[6,7],[2,4],[3,5],[1,4],[3,6],[1,2],[3,4],[5,6]],
            9: [[0,1],[3,4],[6,7],[1,2],[4,5],[7,8],[0,1],[3,4],[6,7],[0,3],[3,6],[0,3],[1,4],[4,7],[1,4],[2,5],[5,8],[2,5],[1,3],[5,7],[2,6],[4,6],[2,4],[2,3],[5,6]],
            10: [[0,5],[1,6],[2,7],[3,8],[4,9],[0,3],[1,4],[5,8],[6,9],[0,2],[3,6],[7,9],[0,1],[2,4],[5,7],[8,9],[1,2],[3,5],[4,6],[7,8],[1,3],[4,7],[2,5],[6,8],[2,3],[4,5],[6,7],[3,4],[5,6]],
        }
        if w in known_opt:
            plan = {"case_id": cid, "wires": known_opt[w]}
            method = f"Known optimal {len(known_opt[w])}-comparator stable sorting network on {w} wires."
        elif w == 11:
            # 12-wire opt6 + opt5 (9 comps) + Batcher odd-even merge(6,5) -> strictly < 44!
            from tools.generate_milestone2_challenges import _batcher_merge_general
            opt6 = [[0,1],[2,3],[4,5],[0,2],[1,3],[0,4],[2,4],[1,5],[3,5],[1,2],[3,4],[2,3]]
            opt5 = [[0,1],[3,4],[2,4],[2,3],[0,3],[0,2],[1,4],[1,3],[1,2]]
            wires11 = opt6 + [[u + 6, v + 6] for u, v in opt5] + [[u, v] for u, v in _batcher_merge_general(6, 5)]
            plan = {"case_id": cid, "wires": wires11}
            method = f"Optimal half-sorts composed with odd-even merge(6,5) ({len(wires11)} comparators)."

    elif race_entry.get("checker_family") == "TropicalCircuit":
        # Full row-shift hoisting + common 2-element combine-pair CSE strictly beats 1-level add-cache ref!
        n = int(sd["num_inputs"])
        sr = str(sd["semiring"])
        mat = sd["target_matrix"]
        comb = "min" if sr == "min_plus" else "max"
        ops_t: list[list[Any]] = []
        outs_t: list[int] = []
        add_c: dict[tuple[int, int], int] = {}
        pair_c: dict[tuple[int, int], int] = {}
        def _t_add(src: int, c_val: int) -> int:
            if c_val == 0:
                return src
            key = (src, c_val)
            if key not in add_c:
                add_c[key] = n + len(ops_t)
                ops_t.append(["add", src, c_val])
            return add_c[key]
        def _t_comb(a: int, b: int) -> int:
            key = (min(a, b), max(a, b))
            if key not in pair_c:
                pair_c[key] = n + len(ops_t)
                ops_t.append([comb, key[0], key[1]])
            return pair_c[key]
        for r_idx, row in enumerate(mat):
            # Check if row == mat[prev] + const
            found = None
            for p_idx in range(r_idx):
                prow = mat[p_idx]
                diffs = set()
                ok_s = True
                for a, b in zip(row, prow):
                    if (a is None) != (b is None):
                        ok_s = False
                        break
                    if a is not None and b is not None:
                        diffs.add(a - b)
                if ok_s and len(diffs) == 1:
                    found = (p_idx, next(iter(diffs)))
                    break
            if found is not None:
                outs_t.append(_t_add(outs_t[found[0]], found[1]))
                continue
            terms = [_t_add(j, w) for j, w in enumerate(row) if w is not None]
            acc = terms[0]
            for t in terms[1:]:
                acc = _t_comb(acc, t)
            outs_t.append(acc)
        if len(ops_t) < ref_cost:
            plan = {"case_id": cid, "ops": ops_t, "out": outs_t}
            method = "Multi-row constant-shift hoisting and shared tropical subtree CSE."

    elif race_entry.get("checker_family") == "MemorySchedule":
        # Optimal non-checkpointed Belady / rematerialisation schedule beats checkpointed reference!
        from tools.generate_milestone2_challenges import _simulate_order_schedule
        nodes = sd["nodes"]
        topo = [nd["id"] for nd in nodes if not nd["is_input"]]
        candidates: list[tuple[list[tuple[str, int]], int]] = []
        for pref_rec in (bool(sd["allow_recompute"]), False):
            try:
                opt_instrs_i, opt_c_i = _simulate_order_schedule(
                    nodes,
                    int(sd["capacity"]),
                    bool(sd["allow_recompute"]),
                    int(sd["load_cost"]),
                    int(sd["store_cost"]),
                    int(sd["recompute_cost"]),
                    topo,
                    eager_spill=False,
                    prefer_recompute=pref_rec,
                )
                candidates.append((opt_instrs_i, opt_c_i))
            except RuntimeError:
                pass
        if candidates:
            opt_instrs, opt_c = min(candidates, key=lambda pair: pair[1])
            if opt_c < ref_cost:
                plan = {"case_id": cid, "instrs": [[op, nid] for op, nid in opt_instrs]}
                method = "Belady farthest-next-use pebbling + selective rematerialisation schedule."

    elif rid in (
        "L01", "L02", "L04", "G01", "G04", "G06", "G07", "H03", "H06", "T04", "V01",
        "Q01", "R03", "R07", "R08", "T07", "V05", "Q06", "K03", "K05", "K06", "K07",
        "O05", "O06", "Q02", "I04", "K01",
        "P01", "P02", "P03", "P04", "P06", "P07",
    ):
        from tools.generate_milestone3_challenges import get_m3_witness_plan
        plan, method = get_m3_witness_plan(rid, cid)

    elif rid.startswith("ML") and race_entry.get("checker_family") in (
        "QuantizedLinear", "CertifiedPolyApprox", "BilinearTensor",
    ):
        # Milestone 5 ML Frontier Wave A deterministic headroom witnesses (BilinearTensor has none -> HEADROOM_UNKNOWN).
        from tools.ml_frontier_generator import get_ml_frontier_witness_plan
        plan, method = get_ml_frontier_witness_plan(rid, cid)

    elif rid in (
        "H05", "I05", "I06", "K04", "N06", "S02", "S03", "B02", "Q04",
        "E02", "V02", "B05", "G03", "D05", "CL06",
        "Q07", "B04", "CL05",
        "E07", "Q08", "CL04",
    ):
        from tools.generate_milestone4_challenges import get_m4_witness_plan
        plan, method = get_m4_witness_plan(rid, cid)

    elif rid == "S01":
        n = int(sd["num_inputs"])
        ops: list[list[Any]] = []
        outs = [0]
        prev = 0
        for i in range(1, n):
            ops.append(["add", prev, i])
            prev = n + len(ops) - 1
            outs.append(prev)
        plan = {"case_id": cid, "ops": ops, "out": outs}
        method = "Sequential ripple-carry prefix-sum LinearDAG achieving n-1 additions."

    elif rid == "I01":
        n = int(sd["num_inputs"])
        k = len(sd["matrix_W"])
        ops, d_idx, outs = [], [], []
        for i in range(k + 1):
            ops.append(["sub", i, i + 2])
            d_idx.append(n + len(ops) - 1)
        for i in range(k):
            ops.append(["add", d_idx[i], d_idx[i + 1]])
            outs.append(n + len(ops) - 1)
        plan = {"case_id": cid, "ops": ops, "out": outs}
        method = "Shared stride-2 difference factoring (d_i = x_i - x_{i+2}, y_i = d_i + d_{i+1})."

    elif rid == "I02":
        n = int(sd["num_inputs"])
        k = len(sd["matrix_W"])
        ops = [["add", 0, 1], ["add", 2, 3], ["add", n, n + 1]]
        outs, prev = [n + 2], n + 2
        for i in range(1, k):
            ops.append(["sub", prev, i - 1])
            t = n + len(ops) - 1
            ops.append(["add", t, i + 3])
            prev = n + len(ops) - 1
            outs.append(prev)
        plan = {"case_id": cid, "ops": ops, "out": outs}
        method = "Sliding-window recurrence (y_i = y_{i-1} - x_{i-1} + x_{i+3})."

    elif rid == "K08":
        n = int(sd["num_inputs"])
        W = sd["matrix_W"]
        vec_to_idx = {tuple(1 if j == i else 0 for j in range(n)): i for i in range(n)}
        ops = []
        cur, cur_v = 0, [1] + [0] * (n - 1)
        for j in range(1, n - 1):
            ops.append(["add", cur, j])
            cur = n + len(ops) - 1
            cur_v = [cur_v[t] + (1 if t == j else 0) for t in range(n)]
            vec_to_idx[tuple(cur_v)] = cur
        cur, cur_v = n - 1, [0] * (n - 1) + [1]
        for j in range(n - 2, 1, -1):
            ops.append(["add", cur, j])
            cur = n + len(ops) - 1
            cur_v = [cur_v[t] + (1 if t == j else 0) for t in range(n)]
            vec_to_idx[tuple(cur_v)] = cur
        outs = [vec_to_idx[tuple(int(x) for x in row)] for row in W]
        plan = {"case_id": cid, "ops": ops, "out": outs}
        method = "Bidirectional prefix/suffix LinearDAG achieving exact distinct non-unit row count."

    elif rid == "CL13":
        if cid == "CL13-1":
            wires = [
                [0, 2], [1, 3], [4, 6], [5, 7], [0, 4], [1, 5], [2, 6], [3, 7],
                [0, 1], [2, 3], [4, 5], [6, 7], [2, 4], [3, 5], [1, 4], [3, 6],
                [1, 2], [3, 4], [5, 6],
            ]
            method = "Known 19-comparator optimal stable sorting network on 8 wires."
        elif cid == "CL13-2":
            wires = [
                [0, 5], [1, 6], [2, 7], [3, 8], [4, 9], [0, 3], [1, 4], [5, 8],
                [6, 9], [0, 2], [3, 6], [7, 9], [0, 1], [2, 4], [5, 7], [8, 9],
                [1, 2], [3, 5], [4, 6], [7, 8], [1, 3], [4, 7], [2, 5], [6, 8],
                [2, 3], [4, 5], [6, 7], [3, 4], [5, 6],
            ]
            method = "Known 29-comparator optimal stable sorting network on 10 wires."
        else:
            ref3 = (REPO_ROOT / "challenges" / "CL13" / "v1" / "examples" / "reference_CL13-3.sbean").read_text(encoding="utf-8")
            ref3_wires = [[int(a), int(b)] for a, b in re.findall(r"cmp\((\d+),\s*(\d+)\)", ref3)]
            opt6 = [[0, 1], [2, 3], [4, 5], [0, 2], [1, 3], [0, 4], [2, 4], [1, 5], [3, 5], [1, 2], [3, 4], [2, 3]]
            wires = opt6 + [[u + 6, v + 6] for u, v in opt6] + ref3_wires[30:]
            method = "12-comparator half-sorts composed with odd-even merge(6,6) (41 < 47)."
        plan = {"case_id": cid, "wires": wires}

    elif rid == "O01":
        if cid == "O01-1":
            wires = [[0, 1], [2, 3], [0, 2], [1, 3], [1, 4], [1, 2], [2, 4]]
            method = "7-comparator median-of-5 network."
        elif cid == "O01-2":
            sort6 = [(0, 1), (2, 3), (4, 5), (0, 2), (1, 3), (0, 4), (3, 5), (1, 4), (2, 5), (1, 2), (3, 4), (2, 3)]
            wires = _prune_median(6, 2, sort6)
            method = "Pruned 10-comparator 3rd-of-6 selection network."
        else:
            sort7 = [(0, 6), (2, 3), (4, 5), (0, 2), (1, 4), (3, 6), (0, 1), (2, 5), (3, 4), (1, 2), (4, 6), (2, 3), (4, 5), (1, 2), (3, 4), (5, 6)]
            wires = _prune_median(7, 3, sort7)
            method = "Pruned 14-comparator median-of-7 network."
        plan = {"case_id": cid, "wires": wires}

    elif rid == "N03":
        ref_doc = json.loads(
            (REPO_ROOT / "challenges" / "N03" / "v2" / "examples" / "improved_candidate.json").read_text(encoding="utf-8")
        )
        ref_perm = list(ref_doc["cases"][cid]["order"])
        best_cost = _lru_n03_cost(sd, ref_perm)
        best_perm = list(ref_perm)
        rng = random.Random(7)
        n = len(best_perm)
        # Local search around shipped reference
        for _ in range(4000):
            i, j = rng.sample(range(n), 2)
            cand = list(best_perm)
            if rng.random() < 0.5:
                cand[i], cand[j] = cand[j], cand[i]
            else:
                x = cand.pop(i)
                cand.insert(j, x)
            sc = _lru_n03_cost(sd, cand)
            if sc < best_cost:
                best_cost = sc
                best_perm = cand
        # Also try deterministic SA from seeds 0..7 for N03-2
        if best_cost >= ref_cost and cid == "N03-2":
            import math
            for seed in range(8):
                r2 = random.Random(seed)
                cur = list(range(n))
                r2.shuffle(cur)
                cur_c = _lru_n03_cost(sd, cur)
                for step in range(4000):
                    temp = max(0.05, 3.0 * (1.0 - step / 4000))
                    i, j = r2.sample(range(n), 2)
                    cand = list(cur)
                    if r2.random() < 0.5:
                        cand[i], cand[j] = cand[j], cand[i]
                    else:
                        x = cand.pop(i)
                        cand.insert(j, x)
                    cc = _lru_n03_cost(sd, cand)
                    if cc <= cur_c or r2.random() < math.exp((cur_c - cc) / temp):
                        cur, cur_c = cand, cc
                        if cur_c < best_cost:
                            best_cost, best_perm = cur_c, list(cur)
        if best_cost < ref_cost:
            return best_cost, "Deterministic swap/insertion local search + simulated annealing over exact N03 v2 LRU+reordering cost."
        return None, None

    if plan is not None:
        ok, cost, err, _, _, _ = replay._build_open_race_snippet(race_entry, plan)
        if ok and isinstance(cost, int) and cost < ref_cost:
            return cost, method
        raise RuntimeError(f"Expected headroom witness for {cid} failed verification: ok={ok}, cost={cost}, err={err}")
    return None, None


def _verify_lean_theorem_registered(theorem_fqn: str) -> None:
    parts = theorem_fqn.split(".")
    short = parts[-1]
    if len(parts) >= 3 and parts[0] == "RaceToZero":
        rel = Path(*parts[1:-1]).with_suffix(".lean")
        target_lean = REPO_ROOT / "checkers" / "lean" / "RaceToZero" / rel
    else:
        target_lean = LOWER_BOUND_CERTS_LEAN
    if not target_lean.is_file():
        raise FileNotFoundError(f"Missing Lean lower-bound module: {target_lean}")
    certs_text = target_lean.read_text(encoding="utf-8")
    if f"theorem {short}" not in certs_text:
        raise RuntimeError(f"Lean theorem {short!r} not found in {target_lean}")
    if AXIOM_CHECK_LEAN.is_file():
        ax_text = AXIOM_CHECK_LEAN.read_text(encoding="utf-8")
        if theorem_fqn not in ax_text:
            raise RuntimeError(f"Lean theorem {theorem_fqn!r} not registered in {AXIOM_CHECK_LEAN}")


def _aggregate_race_headroom_status(case_statuses: list[str]) -> str:
    if all(s == "PROVEN_OPTIMAL" for s in case_statuses):
        return "PROVEN_OPTIMAL"
    if all(s == "VERIFIER_LIMITED" for s in case_statuses):
        return "VERIFIER_LIMITED"
    if "VERIFIER_LIMITED" in case_statuses or "POTENTIALLY_VERIFIER_LIMITED" in case_statuses:
        return "POTENTIALLY_VERIFIER_LIMITED"
    if "HEADROOM_DEMONSTRATED" in case_statuses:
        return "HEADROOM_DEMONSTRATED"
    return "HEADROOM_UNKNOWN"


def build_headroom_report(
    *,
    open_races_path: Path = OPEN_RACES_PATH,
    ledger_path: Path = LEDGER_PATH,
) -> dict[str, Any]:
    open_doc = json.loads(open_races_path.read_text(encoding="utf-8"))
    live_best_by_case = _load_live_ledger_best_by_case(ledger_path)

    counts_by_status: dict[str, int] = {k: 0 for k in sorted(VALID_HEADROOM_STATUSES)}
    by_race_id: dict[str, dict[str, Any]] = {}
    active_open_races = 0
    solved_optimal_races = 0
    formally_optimal_cases = 0
    assignable_cases = 0

    for race in open_doc["races"]:
        rid = str(race["race_id"])
        spec_ver = int(race["spec_version"])
        scope = (
            {
                "contract_classification": str(race["contract_classification"]),
                "executable_scope_note": str(race["executable_scope_note"]),
            }
            if spec_ver >= 2 or rid not in RACE_SCOPE_METADATA
            else RACE_SCOPE_METADATA[rid]
        )
        fam = str(race["checker_family"])
        sub = race.get("alg_submode")

        case_reports: dict[str, dict[str, Any]] = {}
        case_statuses: list[str] = []
        assignable_ids: list[str] = []
        all_lbs: list[int | None] = []

        for c in race["cases"]:
            cid = str(c["case_id"])
            base_cost = int(c["baseline_cost"])
            ref_cost = int(c["reference_cost"])
            sd = c.get("spec_data") or {}

            if cid in PROVEN_OPTIMAL_THEOREMS and int(PROVEN_OPTIMAL_THEOREMS[cid].get("spec_version", 1)) == spec_ver:
                meta = PROVEN_OPTIMAL_THEOREMS[cid]
                lb = int(meta["lower_bound"])
                has_community_inc = meta.get("incumbent_cost") is not None
                if has_community_inc:
                    inc_cost = int(meta["incumbent_cost"])
                    if lb != inc_cost or lb >= ref_cost:
                        raise RuntimeError(
                            f"{cid}: lower_bound {lb} mismatch with incumbent_cost {inc_cost} / ref_cost {ref_cost}"
                        )
                elif lb != ref_cost:
                    raise RuntimeError(f"{cid}: lower_bound {lb} != reference_cost {ref_cost}")
                # Independent Python double-check matching Lean proof
                if fam == "ArithmeticCircuit" and sub == "arith":
                    rk = _poly_nonlinear_rank(sd["target_polys"])
                    if meta.get("proof_family") == "bilinear_flattening":
                        if rk > lb:
                            raise RuntimeError(f"{cid}: Python nonlinear rank {rk} > flattening LB {lb}")
                    elif rk != lb:
                        raise RuntimeError(f"{cid}: Python nonlinear rank {rk} != {lb}")
                elif fam == "ArithmeticCircuit" and sub == "linear":
                    nd = _distinct_nonunit_rows(sd["matrix_W"])
                    if nd != lb:
                        raise RuntimeError(f"{cid}: Python distinct non-unit rows {nd} != {lb}")
                elif cid == "O03-1":
                    if not _o03_1_exhaustive_min_check():
                        raise RuntimeError("O03-1 exhaustive <=2 check failed")
                _verify_lean_theorem_registered(meta["theorem"])

                h_status = "PROVEN_OPTIMAL"
                if has_community_inc:
                    h_note = (
                        f"Formally proved optimal in pure core Lean 4.14.0 "
                        f"(upper = lower = {lb}; {meta['method']}). "
                        f"Community contributor points preserved (PR #{meta['incumbent_pr']})."
                    )
                else:
                    h_note = (
                        f"Formally proved optimal in pure core Lean 4.14.0 "
                        f"(upper = lower = {lb}; {meta['method']}). Shipped reference earns 0 pts."
                    )
                c_life = "optimal"
                bot_elig = False
                lb_status = "proved"
                lb_thm = meta["theorem"]
                lb_axioms = list(meta["axioms"])
                lb_replay = str(meta.get("replay_command") or LOWER_BOUND_REPLAY_CMD)
                w_cost = None
                w_method = None
                formally_optimal_cases += 1

            elif rid == "O02" and cid == "O02-2":
                h_status = "VERIFIER_LIMITED"
                h_note = (
                    "Shipped 102 is minimal within current TopKCert(w<=4) verifier; "
                    "excluded from algorithm search until verifier supports broader proofs."
                )
                c_life = "open"
                bot_elig = False
                lb = None
                lb_status = "unknown"
                lb_thm = None
                lb_axioms = []
                lb_replay = None
                w_cost = None
                w_method = None

            elif rid == "O02" and cid == "O02-3":
                h_status = "POTENTIALLY_VERIFIER_LIMITED"
                h_note = (
                    "Shipped 292 matched TopKCert(w<=4) DP; Lean leaf(w<=8) + partitionMerge "
                    "remains open for improvement, though larger widths may require stronger proofs."
                )
                c_life = "open"
                bot_elig = True
                lb = None
                lb_status = "unknown"
                lb_thm = None
                lb_axioms = []
                lb_replay = None
                w_cost = None
                w_method = None

            else:
                # Guard: fail loud if any non-PROVEN_OPTIMAL ArithmeticCircuit accidentally saturates its rank/row LB!
                if fam == "ArithmeticCircuit" and sub == "arith":
                    rk = _poly_nonlinear_rank(sd["target_polys"])
                    if ref_cost <= rk:
                        raise RuntimeError(
                            f"{cid}: accidental saturation detected (reference_cost={ref_cost} <= nl_rank={rk})!"
                        )
                elif fam == "ArithmeticCircuit" and sub == "linear":
                    nd = _distinct_nonunit_rows(sd["matrix_W"])
                    if ref_cost <= nd:
                        raise RuntimeError(
                            f"{cid}: accidental saturation detected (reference_cost={ref_cost} <= distinct_nonunit={nd})!"
                        )
                w_cost, w_method = _find_demonstrated_witness(
                    race, c, live_best_by_case=live_best_by_case
                )
                if w_cost is not None and w_cost < ref_cost:
                    h_status = "HEADROOM_DEMONSTRATED"
                    h_note = (
                        f"Strict improvement over shipped reference ({ref_cost} -> {w_cost}) "
                        f"verified locally ({w_method})."
                    )
                else:
                    h_status = "HEADROOM_UNKNOWN"
                    h_note = (
                        f"Neither a universal Lean lower bound matching {ref_cost} nor a strictly "
                        f"better valid candidate has been established yet; open for discovery."
                    )
                lit_note = c.get("literature_note") if isinstance(c.get("literature_note"), dict) else None
                excluded_calibration = bool(
                    h_status == "HEADROOM_UNKNOWN"
                    and lit_note is not None
                    and lit_note.get("recommended_bot_eligible") is False
                )
                if excluded_calibration:
                    src_note = str(lit_note.get("source") or "published lower bound")
                    h_note = (
                        f"Calibration case excluded from bot targeting (shipped reference {ref_cost} matches "
                        f"published literature bound; no Lean lower-bound proof yet, so status stays "
                        f"HEADROOM_UNKNOWN rather than PROVEN_OPTIMAL). {src_note}"
                    )
                c_life = "open"
                bot_elig = not excluded_calibration
                lb = None
                lb_status = "unknown"
                lb_thm = None
                lb_axioms = []
                lb_replay = None

            counts_by_status[h_status] += 1
            case_statuses.append(h_status)
            if bot_elig:
                assignable_ids.append(cid)
                assignable_cases += 1
            all_lbs.append(lb)

            case_reports[cid] = {
                "case_id": cid,
                "baseline_cost": base_cost,
                "reference_cost": ref_cost,
                "lifecycle_state": c_life,
                "headroom_status": h_status,
                "headroom_note": h_note,
                "bot_eligible": bot_elig,
                "lower_bound": lb,
                "lower_bound_status": lb_status,
                "lower_bound_theorem": lb_thm,
                "lower_bound_axioms": lb_axioms,
                "lower_bound_replay_command": lb_replay,
                "witness_cost": w_cost,
                "witness_method": w_method,
            }

        race_h_status = _aggregate_race_headroom_status(case_statuses)
        all_optimal = all(s == "PROVEN_OPTIMAL" for s in case_statuses)
        if all_optimal:
            solved_optimal_races += 1
            r_life = "optimal"
            r_lb = sum(int(x) for x in all_lbs if x is not None)
            r_lb_status = "proved"
            r_gap = 0.0
            r_axioms = list(STANDARD_AXIOMS)
            r_replay = LOWER_BOUND_REPLAY_CMD
            r_note = (
                f"All {len(case_statuses)} cases formally proved optimal in pure core Lean 4.14.0 "
                f"(upper = lower = {r_lb}). Shipped reference earns 0 pts; archived and excluded from bot search."
            )
        else:
            active_open_races += 1
            r_life = "open"
            r_lb = None
            r_lb_status = "unknown"
            r_gap = None
            r_axioms = []
            r_replay = None
            if rid == "O02":
                r_note = (
                    "O02-1 has demonstrated headroom (live record 31 vs ref 35); "
                    "O02-2 is verifier-limited (excluded from search); "
                    "O02-3 is potentially verifier-limited (assignable)."
                )
            elif rid == "O03":
                r_note = (
                    "O03-1 is formally proved optimal (M(2,2) = 3, excluded from search); "
                    "O03-2 and O03-3 remain open with headroom unknown."
                )
            elif rid == "H08":
                r_note = (
                    "H08-1 is formally proved optimal (mul LB = 6 via bilinear flattening, excluded from search); "
                    "H08-2 and H08-3 remain open (LOWER_BOUND_PENDING; flattening yields 7 < 9 and 8 < 12)."
                )
            elif race_h_status == "HEADROOM_DEMONSTRATED":
                dem_cnt = sum(1 for s in case_statuses if s == "HEADROOM_DEMONSTRATED")
                r_note = (
                    f"Concrete valid improvements strictly beating the shipped reference verified "
                    f"on {dem_cnt}/{len(case_statuses)} cases."
                )
            else:
                r_note = (
                    "Open for algorithmic discovery; neither a tight Lean lower bound nor a "
                    "strictly better valid candidate has been established yet."
                )

        by_race_id[rid] = {
            "race_id": rid,
            "spec_version": spec_ver,
            "lifecycle_state": r_life,
            "headroom_status": race_h_status,
            "headroom_note": r_note,
            "contract_classification": scope["contract_classification"],
            "executable_scope_note": scope["executable_scope_note"],
            "bot_eligible": len(assignable_ids) > 0,
            "assignable_case_ids": sorted(assignable_ids),
            "baseline_total_cost": int(race["baseline_total_cost"]),
            "reference_total_cost": int(race["reference_total_cost"]),
            "lower_bound": r_lb,
            "lower_bound_status": r_lb_status,
            "optimality_gap_pct": r_gap,
            "lower_bound_axioms": r_axioms,
            "lower_bound_replay_command": r_replay,
            "cases": case_reports,
        }

    return {
        "schema_version": HEADROOM_SCHEMA_VERSION,
        "generated_by": "tools/audit_headroom.py",
        "total_races": len(by_race_id),
        "total_cases": sum(len(r["cases"]) for r in by_race_id.values()),
        "active_open_races": active_open_races,
        "solved_optimal_races": solved_optimal_races,
        "formally_optimal_cases": formally_optimal_cases,
        "assignable_cases": assignable_cases,
        "counts_by_status": counts_by_status,
        "by_race_id": dict(sorted(by_race_id.items())),
    }


def _escape_toml(text: str) -> str:
    return text.replace("\\", "\\\\").replace('"', '\\"')


def _update_challenge_toml(
    toml_path: Path,
    race_hr: dict[str, Any],
) -> None:
    text = toml_path.read_text(encoding="utf-8")
    life = race_hr["lifecycle_state"]
    h_status = race_hr["headroom_status"]
    cls_val = race_hr["contract_classification"]
    scope_note = _escape_toml(race_hr["executable_scope_note"])

    def _upsert_top(src: str, key: str, val_literal: str, after_key: str) -> str:
        pat = re.compile(rf"^{re.escape(key)}\s*=.*$", re.MULTILINE)
        line = f'{key} = {val_literal}'
        if pat.search(src):
            return pat.sub(line, src, count=1)
        anchor = re.compile(rf"^({re.escape(after_key)}\s*=.*)$", re.MULTILINE)
        return anchor.sub(rf"\1\n{line}", src, count=1)

    text = _upsert_top(text, "lifecycle_state", f'"{life}"', "activation_status")
    text = _upsert_top(text, "headroom_status", f'"{h_status}"', "lifecycle_state")

    # Upsert contract_classification & executable_scope_note inside [spec] section
    spec_pat = re.compile(r"(\[spec\][\s\S]*?)(\n\[|\Z)")
    m = spec_pat.search(text)
    if not m:
        raise RuntimeError(f"Missing [spec] table in {toml_path}")
    spec_body = m.group(1)
    for k, v in (
        ("contract_classification", f'"{cls_val}"'),
        ("executable_scope_note", f'"{scope_note}"'),
    ):
        kp = re.compile(rf"^{re.escape(k)}\s*=.*$", re.MULTILINE)
        if kp.search(spec_body):
            spec_body = kp.sub(f"{k} = {v}", spec_body, count=1)
        else:
            spec_body = spec_body.rstrip("\n") + f"\n{k} = {v}\n"
    text = text[: m.start(1)] + spec_body + text[m.end(1) :]
    toml_path.write_text(text, encoding="utf-8")


def _update_readme_md(
    readme_path: Path,
    race_entry: dict[str, Any],
    race_hr: dict[str, Any],
) -> None:
    rid = str(race_entry["race_id"])
    ver = str(race_entry["version"])
    title = str(race_entry["title"])
    unit = str(race_entry["work_unit"])
    thm = str(race_entry["lean_theorem"])
    cls_val = race_hr["contract_classification"]
    scope_note = race_hr["executable_scope_note"]
    life = race_hr["lifecycle_state"]
    h_status = race_hr["headroom_status"]
    h_note = race_hr["headroom_note"]

    lines = [
        f"# {rid} ({ver}) — {title}",
        "",
        "> **Discover however you want. Submit in Safe Bean. Everyone can verify.**",
        "",
        f"- **Contract classification:** `{cls_val}`",
        f"- **Lifecycle / Headroom status:** `{life}` / `{h_status}`",
        f"- **Executable scope:** {scope_note}",
        f"- **Headroom note:** {h_note}",
        f"- **Verifier theorem:** `{thm}` (pure core Lean 4.14.0, standard axioms only)",
    ]
    if race_entry.get("scope_disclaimer"):
        lines.append(f"- **Scope disclaimer:** {race_entry['scope_disclaimer']}")
    if life == "optimal":
        credit_note = (
            "(historical community contributor points preserved; archived and excluded from bot search)"
            if "PolyApproxLowerBound" in str(race_hr.get("lower_bound_replay_command") or "")
            else "(shipped reference earns `0` pts; archived and excluded from bot search)"
        )
        lines.append(
            f"- **Lower-bound replay:** `{race_hr['lower_bound_replay_command']}` {credit_note}"
        )
    lines.extend(
        [
            "",
            "## Frozen Executable Cases",
            "",
            f"| Case | Executable Shape | Baseline (`{unit}`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |",
            "|---|---|---:|---:|---:|---|---|",
        ]
    )
    for c in race_entry["cases"]:
        cid = str(c["case_id"])
        ch = race_hr["cases"][cid]
        sh = ", ".join(f"{k}={v}" for k, v in (c.get("shape") or {}).items())
        lb_str = str(ch["lower_bound"]) if ch["lower_bound"] is not None else "Unproved"
        elig_str = "yes" if ch["bot_eligible"] else "no"
        lines.append(
            f"| `{cid}` | `{sh}` | `{ch['baseline_cost']}` | `{ch['reference_cost']}` | `{lb_str}` | `{ch['headroom_status']}` | `{elig_str}` |"
        )
    tot_lb = str(race_hr["lower_bound"]) if race_hr["lower_bound"] is not None else "Unproved"
    lines.append(
        f"| **Total** | | **`{race_hr['baseline_total_cost']}`** | **`{race_hr['reference_total_cost']}`** | **`{tot_lb}`** | **`{h_status}`** | **`{'yes' if race_hr['bot_eligible'] else 'no'}`** |"
    )
    if any(ch["lower_bound_theorem"] for ch in race_hr["cases"].values()):
        lines.extend(["", "## Formally Verified Lower-Bound Theorems", ""])
        for cid, ch in sorted(race_hr["cases"].items()):
            if ch["lower_bound_theorem"]:
                lines.append(
                    f"- `{cid}` (`>= {ch['lower_bound']}`): `{ch['lower_bound_theorem']}`"
                )
    lines.extend(
        [
            "",
            "## Local Check & Replay",
            "",
            "```bash",
            f"python3 -m checkers.bean.sbean check challenges/{rid}/{ver}/reference.sbean",
            f"python3 -m checkers.replay --input challenges/{rid}/{ver}/reference.sbean",
            "```",
            "",
        ]
    )
    readme_path.write_text("\n".join(lines), encoding="utf-8")


def sync_all_metadata(
    report: dict[str, Any],
    *,
    open_races_path: Path = OPEN_RACES_PATH,
    readiness_matrix_path: Path = READINESS_MATRIX_PATH,
) -> None:
    """Synchronize open_races.json, readiness_matrix.json, and 22 race packages with headroom report."""
    open_doc = json.loads(open_races_path.read_text(encoding="utf-8"))
    by_rid = report["by_race_id"]

    open_doc["active_open_race_count"] = int(report["active_open_races"])
    open_doc["solved_optimal_race_count"] = int(report["solved_optimal_races"])
    open_doc["formally_optimal_case_count"] = int(report["formally_optimal_cases"])
    open_doc["assignable_case_count"] = int(report["assignable_cases"])

    for race in open_doc["races"]:
        rid = str(race["race_id"])
        hr = by_rid[rid]
        race["lifecycle_state"] = hr["lifecycle_state"]
        race["headroom_status"] = hr["headroom_status"]
        race["headroom_note"] = hr["headroom_note"]
        race["contract_classification"] = hr["contract_classification"]
        race["executable_scope_note"] = hr["executable_scope_note"]
        race["bot_eligible"] = hr["bot_eligible"]
        race["assignable_case_ids"] = list(hr["assignable_case_ids"])
        race["lower_bound"] = hr["lower_bound"]
        race["lower_bound_status"] = hr["lower_bound_status"]
        race["optimality_gap_pct"] = hr["optimality_gap_pct"]
        race["lower_bound_axioms"] = list(hr["lower_bound_axioms"])
        race["lower_bound_replay_command"] = hr["lower_bound_replay_command"]

        for c in race["cases"]:
            cid = str(c["case_id"])
            ch = hr["cases"][cid]
            c["shape"] = compute_executable_shape(c)
            c["lifecycle_state"] = ch["lifecycle_state"]
            c["headroom_status"] = ch["headroom_status"]
            c["headroom_note"] = ch["headroom_note"]
            c["bot_eligible"] = ch["bot_eligible"]
            c["lower_bound"] = ch["lower_bound"]
            c["lower_bound_status"] = ch["lower_bound_status"]
            c["lower_bound_theorem"] = ch["lower_bound_theorem"]
            if ch["headroom_status"] == "PROVEN_OPTIMAL":
                c["search_space_status"] = "formally_optimal"
            elif ch["headroom_status"] == "VERIFIER_LIMITED":
                c["search_space_status"] = "verifier_limited"
            elif ch["headroom_status"] == "POTENTIALLY_VERIFIER_LIMITED":
                c["search_space_status"] = "potentially_verifier_limited"
            else:
                c["search_space_status"] = "open"

        pkg_dir = REPO_ROOT / str(race["package_path"])
        _update_challenge_toml(pkg_dir / "challenge.toml", hr)
        _update_readme_md(pkg_dir / "README.md", race, hr)

        # Keep O02/v1/cases.json (pinned by PR #74 contract_sha256) and N03/v2/cases.json untouched!
        if rid not in ("O02", "N03"):
            cases_path = pkg_dir / "cases.json"
            cdoc = json.loads(cases_path.read_text(encoding="utf-8"))
            cdoc["lifecycle_state"] = hr["lifecycle_state"]
            cdoc["headroom_status"] = hr["headroom_status"]
            cdoc["contract_classification"] = hr["contract_classification"]
            cdoc["executable_scope_note"] = hr["executable_scope_note"]
            cdoc["bot_eligible"] = hr["bot_eligible"]
            cdoc["assignable_case_ids"] = list(hr["assignable_case_ids"])
            cdoc["lower_bound"] = hr["lower_bound"]
            cdoc["lower_bound_status"] = hr["lower_bound_status"]
            for c_item in cdoc.get("cases", []):
                cid = str(c_item["case_id"])
                if cid in hr["cases"]:
                    ch = hr["cases"][cid]
                    c_item["shape"] = compute_executable_shape(c_item)
                    c_item["lifecycle_state"] = ch["lifecycle_state"]
                    c_item["headroom_status"] = ch["headroom_status"]
                    c_item["headroom_note"] = ch["headroom_note"]
                    c_item["bot_eligible"] = ch["bot_eligible"]
                    c_item["lower_bound"] = ch["lower_bound"]
                    c_item["lower_bound_status"] = ch["lower_bound_status"]
                    c_item["lower_bound_theorem"] = ch["lower_bound_theorem"]
                    if ch["headroom_status"] == "PROVEN_OPTIMAL":
                        c_item["search_space_status"] = "formally_optimal"
            cases_path.write_text(json.dumps(cdoc, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    open_races_path.write_text(json.dumps(open_doc, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    if readiness_matrix_path.is_file():
        rm = json.loads(readiness_matrix_path.read_text(encoding="utf-8"))
        rm["active_open_race_count"] = int(report["active_open_races"])
        rm["solved_optimal_race_count"] = int(report["solved_optimal_races"])
        rm["formally_optimal_case_count"] = int(report["formally_optimal_cases"])
        rm["assignable_case_count"] = int(report["assignable_cases"])
        for row in rm.get("races", []):
            rid = str(row.get("race_id", ""))
            if rid in by_rid:
                hr = by_rid[rid]
                row["lifecycle_state"] = hr["lifecycle_state"]
                row["headroom_status"] = hr["headroom_status"]
                row["contract_classification"] = hr["contract_classification"]
                row["executable_scope_note"] = hr["executable_scope_note"]
                row["bot_eligible"] = hr["bot_eligible"]
                row["assignable_case_ids"] = list(hr["assignable_case_ids"])
                row["lower_bound"] = hr["lower_bound"]
                row["lower_bound_status"] = hr["lower_bound_status"]
        readiness_matrix_path.write_text(json.dumps(rm, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Audit mathematical headroom across all open competitive races.")
    parser.add_argument("--write", action="store_true", help="Write challenges/headroom_report.json.")
    parser.add_argument("--sync-metadata", action="store_true", help="Sync open_races.json, readiness_matrix.json, and package metadata.")
    parser.add_argument("--check", action="store_true", help="Verify on-disk headroom_report.json matches fresh audit.")
    args = parser.parse_args(argv)

    report = build_headroom_report()
    encoded = json.dumps(report, indent=2, ensure_ascii=False) + "\n"

    if args.check:
        if not HEADROOM_REPORT_PATH.is_file():
            print(f"ERROR: missing {HEADROOM_REPORT_PATH}", file=sys.stderr)
            return 1
        on_disk = HEADROOM_REPORT_PATH.read_text(encoding="utf-8")
        if on_disk != encoded:
            print("ERROR: challenges/headroom_report.json is out of sync; run --write", file=sys.stderr)
            return 1
        print(
            f"HEADROOM CHECK PASS: races={report['total_races']} "
            f"(active={report['active_open_races']}, optimal={report['solved_optimal_races']}), "
            f"cases={report['total_cases']} (assignable={report['assignable_cases']}), "
            f"breakdown={report['counts_by_status']}"
        )
        return 0

    if args.write or args.sync_metadata:
        HEADROOM_REPORT_PATH.write_text(encoded, encoding="utf-8")
        print(f"Wrote {HEADROOM_REPORT_PATH}")
    if args.sync_metadata:
        sync_all_metadata(report)
        print(f"Synced open_races.json, readiness_matrix.json, and all {report['total_races']} challenge packages.")

    print(
        f"HEADROOM AUDIT OK: races={report['total_races']} "
        f"(active={report['active_open_races']}, optimal={report['solved_optimal_races']}), "
        f"cases={report['total_cases']} (optimal_cases={report['formally_optimal_cases']}, "
        f"assignable={report['assignable_cases']}), breakdown={report['counts_by_status']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
