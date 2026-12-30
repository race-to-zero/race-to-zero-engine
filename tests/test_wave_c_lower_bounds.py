# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Wave C Workstream D: Formal Lower-Bound Certificate Infrastructure tests.

Verifies:
1. Pure core Lean 4.14.0 compilation of all 3 new modules:
   - `RaceToZero.Families.BilinearLowerBound`
   - `RaceToZero.Families.PebblingLowerBound`
   - `RaceToZero.Families.CommCutLowerBound`
   Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, and `#print axioms`
   strictly within `{Classical.choice, Quot.sound, propext}`.
2. Real Lean 4.14.0 kernel soundness exercises on concrete instances:
   - `BilinearLowerBound`: `<2,2,2>` matmul tensor rank >= 4 via mode-A/B/C minors
     (connected to `checkBilinearTensor`) + rejects tampered submatrix/leftInv/det=0.
   - `PebblingLowerBound`: compulsory IO + Hong-Kung epoch dual + spill-pair
     strictly exceeding compulsory IO (connected to `checkFusionRematDAG`) + rejects
     tampered capacity/input/recompute-scope certs.
   - `CommCutLowerBound`: 4-rank ring AllReduce bisection + ingress/egress + hop
     latency (connected to `checkCommSchedule`) + rejects tampered cut/edge-cost/hop.
3. Python `checkers/lower_bounds.py` declarative validator:
   - Valid + adversarial/tampered certs for all 5 kinds (`bilinear_minor`,
     `pebbling_cut`, `comm_cut`, `arithmetic_rank`, `restricted_dp`).
   - Strict JSON hardening (duplicate keys, NaN/Infinity, bool/float-as-int,
     unknown fields, Lean code injection, oversized payloads, deep nesting).
   - Scope closure gating (`restricted_representation` and `general_mathematical`
     NEVER close a race as `PROVEN_OPTIMAL`; `full_contract` closes iff `lb == ub`;
     `lb > ub` signals `quarantined`).
   - Anti-farming rejections (duplicate SHA-256, non-strict improvement,
     zero/negative bounds, out-of-range dimensions).
   - Separate 4-role credit attribution (both arrival orders, zero self-reproduction
     credit, zero duplicate reproducer credit, zero shipped-reference points).
4. `challenges/lower_bound_capability_matrix.json` schema & honesty audit covering
   all 13 Wave C §6 lower-bound domains.
"""

from __future__ import annotations

import copy
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "checkers" / "lean"
sys.path.insert(0, str(LEAN_DIR))

import check_axioms  # type: ignore[import-not-found]
from checkers.lower_bounds import (
    CERT_SCHEMA_VERSION,
    LowerBoundCertError,
    attribute_lower_bound_credits,
    evaluate_optimal_closure,
    validate_lower_bound_cert,
)


def _lean_env() -> dict[str, str]:
    env = dict(os.environ)
    elan_bin = str(pathlib.Path.home() / ".elan" / "bin")
    if elan_bin not in env.get("PATH", ""):
        env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    return env


def _sample_matmul_2x2_spec() -> dict:
    """Standard <2,2,2> matrix multiplication tensor C[i,j] = sum_k A[i,k] * B[k,j]."""
    entries = []
    for i in range(2):
        for j in range(2):
            for k in range(2):
                entries.append([i * 2 + k, k * 2 + j, i * 2 + j, 1])
    return {"nA": 4, "nB": 4, "nC": 4, "entries": entries}


def _sample_bilinear_minor_cert(mode: str = "modeA") -> dict:
    """Rank-4 invertible minor (identity 4x4) for <2,2,2> matmul under modeA/B/C."""
    if mode == "modeA":
        # Row a = i*2+k, pick cols (b, c) = (k*2+0, i*2+0) -> identity 4x4.
        rows = [0, 1, 2, 3]
        cols = [[0, 0], [2, 0], [0, 2], [2, 2]]
    elif mode == "modeB":
        # Row b = k*2+j, pick cols (a, c) = (k, j) -> identity 4x4.
        rows = [0, 1, 2, 3]
        cols = [[0, 0], [0, 1], [1, 0], [1, 1]]
    else:
        # modeC: row c = i*2+j, pick cols (a, b) = (i*2, j) -> identity 4x4.
        rows = [0, 1, 2, 3]
        cols = [[0, 0], [0, 1], [2, 0], [2, 1]]
    ident = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
    return {
        "schema_version": CERT_SCHEMA_VERSION,
        "kind": "bilinear_minor",
        "race_id": "M02-TEST",
        "case_id": "matmul-2x2",
        "scope": "full_contract",
        "bound_value": 4,
        "spec": _sample_matmul_2x2_spec(),
        "certificate": {
            "mode": mode,
            "row_indices": rows,
            "col_indices": cols,
            "submatrix": ident,
            "left_inv": ident,
            "det_scale": 1,
        },
    }


def _sample_pebbling_spill_cert(*, allow_recompute: bool = False) -> dict:
    """DAG forcing a spill-or-recompute barrier strictly above compulsory IO.

    Nodes:
      0: input a (size 1)
      1: input b (size 1)
      2: intermediate x = f(a) (size 2, recompute_cost=10)
      3: intermediate y = g(b) (size 2, recompute_cost=10)
      4: output o = h(x, y) (size 1)
    Capacity = 4:
      Computing x with a resident needs dedup([x, a]) + y = 1+2+2 = 5 > 4!
      Computing y with b resident needs dedup([y, b]) + x = 1+2+2 = 5 > 4!
      Compulsory IO = load(a,b)=2 + store(o)=1 = 3.
      Spill barrier (x, y) adds min(2*(1+1), 2*(1+1)) = 4 (no recompute) -> LB = 7!
    """
    return {
        "schema_version": CERT_SCHEMA_VERSION,
        "kind": "pebbling_cut",
        "race_id": "FUS-TEST",
        "case_id": "spill-pair-1",
        "scope": "full_contract",
        "bound_value": 7,
        "spec": {
            "num_nodes": 5,
            "capacity": 4,
            "allow_recompute": allow_recompute,
            "load_unit_cost": 1,
            "store_unit_cost": 1,
            "nodes": [
                {"id": 0, "deps": [], "size": 1, "recompute_cost": 0, "is_input": True, "is_output": False},
                {"id": 1, "deps": [], "size": 1, "recompute_cost": 0, "is_input": True, "is_output": False},
                {"id": 2, "deps": [0], "size": 2, "recompute_cost": 10, "is_input": False, "is_output": False},
                {"id": 3, "deps": [1], "size": 2, "recompute_cost": 10, "is_input": False, "is_output": False},
                {"id": 4, "deps": [0, 1, 2, 3], "size": 1, "recompute_cost": 1, "is_input": False, "is_output": True},
            ],
        },
        "certificate": {
            "pebbling_scope": "full_contract",
            "required_inputs": [0, 1],
            "required_outputs": [4],
            "epoch_targets": [],
            "boundary_inputs": [],
            "edge_flow": [],
            "min_demand_k": 0,
            "max_supply_c": 0,
            "s_max": 0,
            "min_epochs": 0,
            "spill_pairs": [{"x": 2, "y": 3, "out_id": 4}],
        },
    }


def _sample_comm_allreduce_cert() -> dict:
    """4-rank unidirectional ring AllReduce (4 chunks, alpha=1, unit link cost).

    - Bisection S={0,1}: all 4 chunks cross both ways -> 8
    - Rank ingress: all 16 (r, c) pairs lack bits k != r -> 16
    - Rank egress: all 16 (r, c) pairs exclusively own bit r -> 16
    - Hop latency: bit 0 of chunk 0 reaches rank 3 in 3 hops -> 3
    - Total LB = 1 * 3 + max(8, 16, 16) = 19!
    """
    edges = [[r, (r + 1) % 4, 1] for r in range(4)]
    init_masks = [[1 << r for _ in range(4)] for r in range(4)]
    target_masks = [[0b1111 for _ in range(4)] for _ in range(4)]
    return {
        "schema_version": CERT_SCHEMA_VERSION,
        "kind": "comm_cut",
        "race_id": "P01-TEST",
        "case_id": "ring-4-allreduce",
        "scope": "full_contract",
        "bound_value": 19,
        "spec": {
            "num_ranks": 4,
            "num_chunks": 4,
            "alpha": 1,
            "edges": edges,
            "init_masks": init_masks,
            "target_masks": target_masks,
        },
        "certificate": {
            "side_s": [0, 1],
            "require_balanced": True,
            "in_chunks": [{"chunk": c, "target_rank": 0, "bit_idx": 2} for c in range(4)],
            "out_chunks": [{"chunk": c, "target_rank": 2, "bit_idx": 0} for c in range(4)],
            "min_in_edge_cost": 1,
            "min_out_edge_cost": 1,
            "rank_ingress": [
                {"rank": r, "chunk": c, "bit_idx": (r + 1) % 4, "target_rank": r}
                for r in range(4)
                for c in range(4)
            ],
            "rank_egress": [
                {"rank": r, "chunk": c, "bit_idx": r, "target_rank": (r + 1) % 4}
                for r in range(4)
                for c in range(4)
            ],
            "hop_witness": {"chunk": 0, "bit_idx": 0, "target_rank": 3, "min_rounds": 3},
        },
    }


class TestWaveCLowerBoundsLean(unittest.TestCase):
    LEAN_FILES = (
        ("RaceToZero/Families/BilinearLowerBound.lean", "RaceToZero.Families.BilinearLowerBound", [
            "RaceToZero.Families.BilinearLowerBound.rank_ge_of_termsCoeff",
            "RaceToZero.Families.BilinearLowerBound.checkBilinearMinorCert_sound",
            "RaceToZero.Families.BilinearLowerBound.checkBilinearMinorCert_no_lt_rank",
        ]),
        ("RaceToZero/Families/PebblingLowerBound.lean", "RaceToZero.Families.PebblingLowerBound", [
            "RaceToZero.Families.PebblingLowerBound.checkPebblingCutCert_sound",
        ]),
        ("RaceToZero/Families/CommCutLowerBound.lean", "RaceToZero.Families.CommCutLowerBound", [
            "RaceToZero.Families.CommCutLowerBound.checkCommCutCert_sound",
        ]),
    )

    def test_lean_sources_have_no_forbidden_constructs(self) -> None:
        forbidden = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe)\b")
        for rel_path, _, _ in self.LEAN_FILES:
            src = (LEAN_DIR / rel_path).read_text(encoding="utf-8")
            # Strip comments before scanning so docstrings mentioning "ZERO sorry" pass.
            cleaned = re.sub(r"/-.*?-/", "", src, flags=re.S)
            cleaned = re.sub(r"--.*$", "", cleaned, flags=re.M)
            match = forbidden.search(cleaned)
            self.assertIsNone(
                match,
                msg=f"{rel_path} contains forbidden Lean token {match.group(0)!r}!" if match else "",
            )

    def test_lean_modules_compile_and_pass_axiom_audit(self) -> None:
        env = _lean_env()
        for rel_path, module_name, theorems in self.LEAN_FILES:
            proc = subprocess.run(
                ["lake", "env", "lean", rel_path],
                cwd=LEAN_DIR,
                env=env,
                capture_output=True,
                text=True,
                timeout=120,
                check=False,
            )
            self.assertEqual(
                proc.returncode,
                0,
                msg=f"{rel_path} failed to compile:\n{proc.stdout}\n{proc.stderr}",
            )
            # Concatenate source + `#print axioms` into a temp file so we do not rely
            # on prebuilt .olean files (without modifying RaceToZero.lean or AxiomCheck.lean).
            full_src = (LEAN_DIR / rel_path).read_text(encoding="utf-8")
            axiom_block = "\n" + "\n".join(f"#print axioms {t}" for t in theorems) + "\n"
            with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=LEAN_DIR, delete=False) as tf:
                tf.write(full_src + axiom_block)
                tmp_path = pathlib.Path(tf.name)
            try:
                proc_ax = subprocess.run(
                    ["lake", "env", "lean", str(tmp_path)],
                    cwd=LEAN_DIR,
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=120,
                    check=False,
                )
            finally:
                tmp_path.unlink(missing_ok=True)
            combined = "\n".join(p for p in (proc_ax.stdout, proc_ax.stderr) if p)
            self.assertEqual(
                proc_ax.returncode,
                0,
                msg=f"Axiom check invocation failed for {module_name}:\n{combined}",
            )
            parsed, errors = check_axioms.verify_axioms_output(combined, set(theorems))
            self.assertEqual(errors, [], msg=f"Axiom errors in {module_name}: {errors}\n{combined}")
            for thm in theorems:
                self.assertTrue(
                    set(parsed[thm]).issubset({"Classical.choice", "Quot.sound", "propext"}),
                    msg=f"{thm} used disallowed axioms: {parsed[thm]}",
                )

    def test_lean_concrete_positive_and_negative_certificates(self) -> None:
        env = _lean_env()
        # Concatenate all 3 source files into one temp module? Better: append concrete tests
        # directly to each source file (keeps pure core Lean, zero Lakefile changes).
        tests = [
            (
                "RaceToZero/Families/BilinearLowerBound.lean",
                """
namespace ConcreteTest
open RaceToZero.Families.BilinearTensor
open RaceToZero.Families.BilinearLowerBound

def mm2Entries : List TensorEntry := [
  ⟨0,0,0,1⟩, ⟨1,2,0,1⟩, ⟨0,1,1,1⟩, ⟨1,3,1,1⟩,
  ⟨2,0,2,1⟩, ⟨3,2,2,1⟩, ⟨2,1,3,1⟩, ⟨3,3,3,1⟩
]
def mm2Spec : BilinSpec := ⟨4, 4, 4, mm2Entries, 8, 64, 10, 10⟩
def id4 : List (List Int) := [[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]]
def certA : FlatMinorCert := ⟨.modeA, [0,1,2,3], [(0,0),(2,0),(0,2),(2,2)], id4, id4, 1⟩
def certB : FlatMinorCert := ⟨.modeB, [0,1,2,3], [(0,0),(0,1),(1,0),(1,1)], id4, id4, 1⟩
def certC : FlatMinorCert := ⟨.modeC, [0,1,2,3], [(0,0),(0,1),(2,0),(2,1)], id4, id4, 1⟩

theorem mm2_modeA_ok : checkBilinearMinorCert mm2Spec certA 4 = true := by decide
theorem mm2_modeB_ok : checkBilinearMinorCert mm2Spec certB 4 = true := by decide
theorem mm2_modeC_ok : checkBilinearMinorCert mm2Spec certC 4 = true := by decide
theorem mm2_rank_ge_4 :
    ∀ (denom maxRank maxAddOps maxCoeffAbs maxDenom expectedRank expectedAddOps : Nat)
      (terms : List BilinTerm),
      checkBilinearTensor
        { mm2Spec with
          maxRank := maxRank
          maxAddOps := maxAddOps
          maxCoeffAbs := maxCoeffAbs
          maxDenom := maxDenom }
        denom terms expectedRank expectedAddOps = true →
      4 ≤ terms.length ∧ 4 ≤ expectedRank :=
  checkBilinearMinorCert_sound mm2Spec certA 4 mm2_modeA_ok
theorem mm2_reject_det0 : checkBilinearMinorCert mm2Spec { certA with detScale := 0 } 4 = false := by decide
theorem mm2_reject_bad_inv : checkBilinearMinorCert mm2Spec { certA with leftInv := [[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]] } 4 = false := by decide
theorem mm2_reject_bad_sub : checkBilinearMinorCert mm2Spec { certA with submatrix := [[2,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]] } 4 = false := by decide
#print axioms mm2_rank_ge_4
end ConcreteTest
""",
                "ConcreteTest.mm2_rank_ge_4",
            ),
            (
                "RaceToZero/Families/PebblingLowerBound.lean",
                """
namespace ConcreteTest
open RaceToZero.Families.FusionRematDAG
open RaceToZero.Families.PebblingLowerBound

def spillSpec : FusionDAGSpec := {
  numNodes := 5, capacity := 4, allowRecompute := false, maxInstrs := 20,
  loadUnitCost := 1, storeUnitCost := 1,
  nodes := [
    ⟨0, [], 1, 0, true, false⟩,
    ⟨1, [], 1, 0, true, false⟩,
    ⟨2, [0], 2, 10, false, false⟩,
    ⟨3, [1], 2, 10, false, false⟩,
    ⟨4, [0, 1, 2, 3], 1, 1, false, true⟩
  ]
}
def spillCert : PebblingCutCert := {
  scope := .full_contract,
  requiredInputs := [0, 1], requiredOutputs := [4],
  epochTargets := [], boundaryInputs := [], edgeFlow := [],
  minDemandK := 0, maxSupplyC := 0, sMax := 0, minEpochs := 0,
  spillPairs := [⟨2, 3, 4⟩]
}
theorem spill_cert_ok : checkPebblingCutCert spillSpec spillCert 7 = true := by decide
theorem spill_lb_7 :
    (spillCert.scope = .restricted_no_recompute → spillSpec.allowRecompute = false) ∧
    (∀ (instrs : List FusionInstr) (expectedCost : Nat),
      checkFusionRematDAG spillSpec instrs expectedCost = true →
      7 ≤ expectedCost) :=
  checkPebblingCutCert_sound spillSpec spillCert 7 spill_cert_ok
theorem spill_reject_8 : checkPebblingCutCert spillSpec spillCert 8 = false := by decide
theorem spill_reject_dup_in : checkPebblingCutCert spillSpec { spillCert with requiredInputs := [0, 0] } 7 = false := by decide
theorem spill_reject_restricted_recomp :
  checkPebblingCutCert { spillSpec with allowRecompute := true }
    { spillCert with scope := .restricted_no_recompute } 7 = false := by decide
-- Hong-Kung epoch dual test (5 inputs size 1, 5 outputs size 1 each depending on 1 input, cap=2 -> sMax=4, minEpochs=2)
def hkSpec : FusionDAGSpec := {
  numNodes := 10, capacity := 2, allowRecompute := true, maxInstrs := 40,
  loadUnitCost := 1, storeUnitCost := 1,
  nodes := [
    ⟨0, [], 1, 0, true, false⟩, ⟨1, [], 1, 0, true, false⟩,
    ⟨2, [], 1, 0, true, false⟩, ⟨3, [], 1, 0, true, false⟩,
    ⟨4, [], 1, 0, true, false⟩,
    ⟨5, [0], 1, 1, false, true⟩, ⟨6, [1], 1, 1, false, true⟩,
    ⟨7, [2], 1, 1, false, true⟩, ⟨8, [3], 1, 1, false, true⟩,
    ⟨9, [4], 1, 1, false, true⟩
  ]
}
def hkCert : PebblingCutCert := {
  scope := .full_contract,
  requiredInputs := [], requiredOutputs := [5,6,7,8,9],
  epochTargets := [5,6,7,8,9], boundaryInputs := [0,1,2,3,4],
  edgeFlow := [(5,0,1),(6,1,1),(7,2,1),(8,3,1),(9,4,1)],
  minDemandK := 1, maxSupplyC := 1, sMax := 4, minEpochs := 2,
  spillPairs := []
}
theorem hk_cert_ok : checkPebblingCutCert hkSpec hkCert 8 = true := by decide
theorem hk_lb_8 :
    (hkCert.scope = .restricted_no_recompute → hkSpec.allowRecompute = false) ∧
    (∀ (instrs : List FusionInstr) (expectedCost : Nat),
      checkFusionRematDAG hkSpec instrs expectedCost = true →
      8 ≤ expectedCost) :=
  checkPebblingCutCert_sound hkSpec hkCert 8 hk_cert_ok
#print axioms spill_lb_7
#print axioms hk_lb_8
end ConcreteTest
""",
                "ConcreteTest.spill_lb_7",
            ),
            (
                "RaceToZero/Families/CommCutLowerBound.lean",
                """
namespace ConcreteTest
open RaceToZero.Families.CommunicationSchedule
open RaceToZero.Families.CommCutLowerBound

def ring4Spec : CommSpec := {
  numRanks := 4, numChunks := 4,
  edges := [⟨0,1,1⟩, ⟨1,2,1⟩, ⟨2,3,1⟩, ⟨3,0,1⟩],
  portLimit := 4, maxRounds := 16, maxTransfers := 64, alpha := 1,
  initMasks := [[1,1,1,1],[2,2,2,2],[4,4,4,4],[8,8,8,8]],
  targetMasks := [[15,15,15,15],[15,15,15,15],[15,15,15,15],[15,15,15,15]]
}
def ring4Cert : CommCutCert := {
  sideS := [0, 1], requireBalanced := true,
  inChunks := [⟨0,0,2⟩, ⟨1,0,2⟩, ⟨2,0,2⟩, ⟨3,0,2⟩],
  outChunks := [⟨0,2,0⟩, ⟨1,2,0⟩, ⟨2,2,0⟩, ⟨3,2,0⟩],
  minInEdgeCost := 1, minOutEdgeCost := 1,
  rankIngress := [
    ⟨0,0,1,0⟩, ⟨0,1,1,0⟩, ⟨0,2,1,0⟩, ⟨0,3,1,0⟩,
    ⟨1,0,2,1⟩, ⟨1,1,2,1⟩, ⟨1,2,2,1⟩, ⟨1,3,2,1⟩,
    ⟨2,0,3,2⟩, ⟨2,1,3,2⟩, ⟨2,2,3,2⟩, ⟨2,3,3,2⟩,
    ⟨3,0,0,3⟩, ⟨3,1,0,3⟩, ⟨3,2,0,3⟩, ⟨3,3,0,3⟩
  ],
  rankEgress := [
    ⟨0,0,0,1⟩, ⟨0,1,0,1⟩, ⟨0,2,0,1⟩, ⟨0,3,0,1⟩,
    ⟨1,0,1,2⟩, ⟨1,1,1,2⟩, ⟨1,2,1,2⟩, ⟨1,3,1,2⟩,
    ⟨2,0,2,3⟩, ⟨2,1,2,3⟩, ⟨2,2,2,3⟩, ⟨2,3,2,3⟩,
    ⟨3,0,3,0⟩, ⟨3,1,3,0⟩, ⟨3,2,3,0⟩, ⟨3,3,3,0⟩
  ],
  hopWitness := some ⟨0, 0, 3, 3⟩
}
theorem ring4_cert_ok : checkCommCutCert ring4Spec ring4Cert 19 = true := by decide
theorem ring4_lb_19 :
    ∀ (rounds : List (List CommOp)) (expectedCost : Nat),
      checkCommSchedule ring4Spec rounds expectedCost = true →
      certRoundLB ring4Cert ≤ rounds.length ∧
      (∃ bwCost, totalTransferCost ring4Spec.edges rounds = some bwCost ∧
        certBwLB ring4Spec ring4Cert ≤ bwCost ∧
        ring4Spec.alpha * rounds.length + bwCost = expectedCost) ∧
      19 ≤ expectedCost :=
  checkCommCutCert_sound ring4Spec ring4Cert 19 ring4_cert_ok
theorem ring4_reject_20 : checkCommCutCert ring4Spec ring4Cert 20 = false := by decide
theorem ring4_reject_hop4 : checkCommCutCert ring4Spec { ring4Cert with hopWitness := some ⟨0, 0, 3, 4⟩ } 19 = false := by decide
theorem ring4_reject_edge2 : checkCommCutCert ring4Spec { ring4Cert with minInEdgeCost := 2 } 19 = false := by decide
#print axioms ring4_lb_19
end ConcreteTest
""",
                "ConcreteTest.ring4_lb_19",
            ),
        ]
        for rel_path, extra, thm in tests:
            full_src = (LEAN_DIR / rel_path).read_text(encoding="utf-8")
            with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=LEAN_DIR, delete=False) as tf:
                tf.write(full_src + "\n" + extra)
                tmp_path = pathlib.Path(tf.name)
            try:
                proc = subprocess.run(
                    ["lake", "env", "lean", str(tmp_path)],
                    cwd=LEAN_DIR,
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=120,
                    check=False,
                )
            finally:
                tmp_path.unlink(missing_ok=True)
            combined = "\n".join(p for p in (proc.stdout, proc.stderr) if p)
            self.assertEqual(proc.returncode, 0, msg=f"Concrete test failed for {rel_path}:\n{combined}")
            _, errors = check_axioms.verify_axioms_output(combined, {thm})
            self.assertEqual(errors, [], msg=f"Axiom errors for {thm}: {errors}\n{combined}")


class TestWaveCLowerBoundsPython(unittest.TestCase):
    def test_bilinear_minor_all_modes_and_tampering(self) -> None:
        for mode in ("modeA", "modeB", "modeC"):
            doc = _sample_bilinear_minor_cert(mode)
            res = validate_lower_bound_cert(doc)
            self.assertTrue(res["valid"])
            self.assertEqual(res["verified_lb"], 4)
            self.assertEqual(res["scope"], "full_contract")
            self.assertTrue(res["closure_eligible_scope"])

        # Tampered det_scale = 0
        bad = _sample_bilinear_minor_cert()
        bad["certificate"]["det_scale"] = 0
        with self.assertRaises(LowerBoundCertError):
            validate_lower_bound_cert(bad)

        # Tampered submatrix
        bad = _sample_bilinear_minor_cert()
        bad["certificate"]["submatrix"][0][0] = 2
        with self.assertRaises(LowerBoundCertError):
            validate_lower_bound_cert(bad)

        # Tampered left_inv
        bad = _sample_bilinear_minor_cert()
        bad["certificate"]["left_inv"][0][0] = 0
        with self.assertRaises(LowerBoundCertError):
            validate_lower_bound_cert(bad)

        # Out-of-bounds row index
        bad = _sample_bilinear_minor_cert()
        bad["certificate"]["row_indices"][0] = 4
        with self.assertRaises(LowerBoundCertError):
            validate_lower_bound_cert(bad)

        # Wrong claimed rank
        bad = _sample_bilinear_minor_cert()
        bad["bound_value"] = 5
        with self.assertRaises(LowerBoundCertError):
            validate_lower_bound_cert(bad)

    def test_pebbling_cut_valid_and_tampering(self) -> None:
        doc = _sample_pebbling_spill_cert(allow_recompute=False)
        res = validate_lower_bound_cert(doc)
        self.assertEqual(res["verified_lb"], 7)
        self.assertEqual(res["scope"], "full_contract")

        # Claiming 8 must fail
        bad = copy.deepcopy(doc)
        bad["bound_value"] = 8
        with self.assertRaises(LowerBoundCertError):
            validate_lower_bound_cert(bad)

        # restricted_no_recompute rejected when allow_recompute=True
        bad = _sample_pebbling_spill_cert(allow_recompute=True)
        bad["certificate"]["pebbling_scope"] = "restricted_no_recompute"
        with self.assertRaises(LowerBoundCertError):
            validate_lower_bound_cert(bad)

        # restricted_no_recompute when allow_recompute=False MUST stay restricted_representation!
        rest = _sample_pebbling_spill_cert(allow_recompute=False)
        rest["certificate"]["pebbling_scope"] = "restricted_no_recompute"
        res_r = validate_lower_bound_cert(rest)
        self.assertEqual(res_r["scope"], "restricted_representation")
        self.assertFalse(res_r["closure_eligible_scope"])

        # Spill pair fitting in capacity must fail
        bad = copy.deepcopy(doc)
        bad["spec"]["capacity"] = 10
        with self.assertRaises(LowerBoundCertError):
            validate_lower_bound_cert(bad)

        # Duplicate required_inputs must fail
        bad = copy.deepcopy(doc)
        bad["certificate"]["required_inputs"] = [0, 0]
        with self.assertRaises(LowerBoundCertError):
            validate_lower_bound_cert(bad)

    def test_comm_cut_valid_and_tampering(self) -> None:
        doc = _sample_comm_allreduce_cert()
        res = validate_lower_bound_cert(doc)
        self.assertEqual(res["verified_lb"], 19)
        self.assertEqual(res["details"]["bisection_lb"], 8)
        self.assertEqual(res["details"]["ingress_lb"], 16)
        self.assertEqual(res["details"]["egress_lb"], 16)
        self.assertEqual(res["details"]["round_lb"], 3)

        # Overclaiming bound_value must fail
        bad = copy.deepcopy(doc)
        bad["bound_value"] = 20
        with self.assertRaises(LowerBoundCertError):
            validate_lower_bound_cert(bad)

        # Fake hop witness (reachable in 3 hops -> min_rounds=4 invalid)
        bad = copy.deepcopy(doc)
        bad["certificate"]["hop_witness"]["min_rounds"] = 4
        with self.assertRaises(LowerBoundCertError):
            validate_lower_bound_cert(bad)

        # Fake min_in_edge_cost must fail
        bad = copy.deepcopy(doc)
        bad["certificate"]["min_in_edge_cost"] = 2
        with self.assertRaises(LowerBoundCertError):
            validate_lower_bound_cert(bad)

        # Duplicate (rank, chunk) in rank_ingress must fail
        bad = copy.deepcopy(doc)
        bad["certificate"]["rank_ingress"][1] = copy.deepcopy(bad["certificate"]["rank_ingress"][0])
        with self.assertRaises(LowerBoundCertError):
            validate_lower_bound_cert(bad)

    def test_arithmetic_rank_and_restricted_dp_wrappers(self) -> None:
        arith = {
            "schema_version": CERT_SCHEMA_VERSION,
            "kind": "arithmetic_rank",
            "race_id": "H07",
            "case_id": "H07-1",
            "scope": "full_contract",
            "bound_value": 4,
            "spec": {"target_polys_count": 2, "theorem_ref": "h07_1_mul_lower_bound"},
            "certificate": {
                "rank": 4,
                "det_scale": 2,
                "lean_theorem": "RaceToZero.LowerBoundCerts.h07_1_mul_lower_bound",
                "axioms": ["Classical.choice", "Quot.sound", "propext"],
            },
        }
        self.assertTrue(validate_lower_bound_cert(arith)["closure_eligible_scope"])

        bad_ax = copy.deepcopy(arith)
        bad_ax["certificate"]["axioms"].append("sorryAx")
        with self.assertRaises(LowerBoundCertError):
            validate_lower_bound_cert(bad_ax)

        rdp = {
            "schema_version": CERT_SCHEMA_VERSION,
            "kind": "restricted_dp",
            "race_id": "O02",
            "case_id": "O02-1",
            "scope": "restricted_representation",
            "bound_value": 35,
            "spec": {"width": 16, "out_k": 3, "restricted_family": "split_merge"},
            "certificate": {
                "dp_bound": 35,
                "method": "bellman_dp_bfs",
                "evidence_ref": "O02RestrictedBound.topKCert_dp_lower_bound",
            },
        }
        res_rdp = validate_lower_bound_cert(rdp)
        self.assertEqual(res_rdp["scope"], "restricted_representation")
        self.assertFalse(res_rdp["closure_eligible_scope"])

        # Attempting to claim full_contract on restricted_dp MUST fail!
        bad_rdp = copy.deepcopy(rdp)
        bad_rdp["scope"] = "full_contract"
        with self.assertRaises(LowerBoundCertError):
            validate_lower_bound_cert(bad_rdp)

    def test_scope_closure_gating_and_quarantine(self) -> None:
        doc = _sample_bilinear_minor_cert()
        res_full = validate_lower_bound_cert(doc)
        self.assertEqual(evaluate_optimal_closure(res_full, 4)["classification"], "PROVEN_OPTIMAL")
        self.assertTrue(evaluate_optimal_closure(res_full, 4)["closure_allowed"])
        self.assertEqual(evaluate_optimal_closure(res_full, 7)["classification"], "HEADROOM_DEMONSTRATED")
        self.assertEqual(evaluate_optimal_closure(res_full, 3)["lifecycle_state"], "quarantined")

        # restricted_representation NEVER closes even when lb == ub!
        res_r = dict(res_full, scope="restricted_representation")
        close_r = evaluate_optimal_closure(res_r, 4)
        self.assertFalse(close_r["closure_allowed"])
        self.assertEqual(close_r["classification"], "VERIFIER_LIMITED")

        # general_mathematical NEVER auto-closes an executable race contract!
        res_g = dict(res_full, scope="general_mathematical")
        close_g = evaluate_optimal_closure(res_g, 4)
        self.assertFalse(close_g["closure_allowed"])
        self.assertNotEqual(close_g["classification"], "PROVEN_OPTIMAL")

    def test_anti_farming_and_input_hardening(self) -> None:
        doc = _sample_bilinear_minor_cert()
        first = validate_lower_bound_cert(doc)

        # Duplicate SHA-256 rejected
        with self.assertRaises(LowerBoundCertError):
            validate_lower_bound_cert(doc, seen_cert_sha256s={first["cert_sha256"]})

        # Non-strict improvement rejected
        with self.assertRaises(LowerBoundCertError):
            validate_lower_bound_cert(doc, incumbent_lb=4)
        with self.assertRaises(LowerBoundCertError):
            validate_lower_bound_cert(doc, incumbent_lb=5)
        self.assertTrue(validate_lower_bound_cert(doc, incumbent_lb=3)["valid"])

        # Zero / negative bound rejected
        bad = copy.deepcopy(doc)
        bad["bound_value"] = 0
        with self.assertRaises(LowerBoundCertError):
            validate_lower_bound_cert(bad)

        # Unknown / Lean code injection field rejected
        bad = copy.deepcopy(doc)
        bad["lean_script"] = "theorem fake : True := by sorry"
        with self.assertRaises(LowerBoundCertError):
            validate_lower_bound_cert(bad)

        # Duplicate JSON key rejected
        with self.assertRaises(LowerBoundCertError):
            validate_lower_bound_cert('{"bound_value": 1, "bound_value": 4}')

        # NaN / Infinity rejected
        with self.assertRaises(LowerBoundCertError):
            validate_lower_bound_cert('{"bound_value": NaN}')

        # Bool-as-int rejected
        bad = copy.deepcopy(doc)
        bad["certificate"]["det_scale"] = True
        with self.assertRaises(LowerBoundCertError):
            validate_lower_bound_cert(bad)

        # Oversized payload rejected
        with self.assertRaises(LowerBoundCertError):
            validate_lower_bound_cert(" " * 140_000)

        # Deep nesting rejected
        deep: dict = {"a": 1}
        for _ in range(15):
            deep = {"a": deep}
        with self.assertRaises(LowerBoundCertError):
            validate_lower_bound_cert(deep)

    def test_four_role_credit_attribution(self) -> None:
        # Case 1: lower arrives after upper -> lower prover is optimality_closer
        c1 = attribute_lower_bound_credits(
            cert_sha256_digest="abc",
            scope="full_contract",
            upper_cost=4,
            lower_cost=4,
            upper_owner_id="alice",
            upper_event_order=("2026-01-01", 1, "e1"),
            lower_owner_id="bob",
            lower_event_order=("2026-01-02", 2, "e2"),
            reproducers=[
                {"owner_id": "bob", "verified": True},       # self-repro blocked!
                {"owner_id": "carol", "verified": True},     # accepted!
                {"owner_id": "carol", "verified": True},     # duplicate blocked!
                {"owner_id": "dave", "verified": False},     # unverified blocked!
            ],
        )
        self.assertTrue(c1["closure_eligible"])
        self.assertEqual(c1["roles"]["optimality_closer"], "bob")
        self.assertEqual(c1["roles"]["independent_reproducers"], ["carol"])
        self.assertEqual(c1["total_points_by_owner"], {"alice": 100, "bob": 125, "carol": 10})

        # Case 2: upper arrives after lower -> upper discoverer is optimality_closer
        c2 = attribute_lower_bound_credits(
            cert_sha256_digest="def",
            scope="full_contract",
            upper_cost=4,
            lower_cost=4,
            upper_owner_id="alice",
            upper_event_order=("2026-01-03", 3, "e3"),
            lower_owner_id="bob",
            lower_event_order=("2026-01-01", 1, "e1"),
        )
        self.assertEqual(c2["roles"]["optimality_closer"], "alice")
        self.assertEqual(c2["total_points_by_owner"], {"alice": 125, "bob": 100})

        # Case 3: shipped reference gets 0 pts
        c3 = attribute_lower_bound_credits(
            cert_sha256_digest="ghi",
            scope="full_contract",
            upper_cost=4,
            lower_cost=4,
            upper_owner_id="shipped_reference",
            upper_event_order=("2026-01-01", 1, "e1"),
            lower_owner_id="bob",
            lower_event_order=("2026-01-02", 2, "e2"),
        )
        self.assertEqual(c3["total_points_by_owner"], {"bob": 125})

        # Case 4: restricted_representation never awards optimality_closer
        c4 = attribute_lower_bound_credits(
            cert_sha256_digest="jkl",
            scope="restricted_representation",
            upper_cost=4,
            lower_cost=4,
            upper_owner_id="alice",
            upper_event_order=("2026-01-01", 1, "e1"),
            lower_owner_id="bob",
            lower_event_order=("2026-01-02", 2, "e2"),
        )
        self.assertFalse(c4["closure_eligible"])
        self.assertIsNone(c4["roles"]["optimality_closer"])

    def test_capability_matrix_schema_and_counts(self) -> None:
        path = REPO_ROOT / "challenges" / "lower_bound_capability_matrix.json"
        doc = json.loads(path.read_text(encoding="utf-8"))
        self.assertEqual(doc["total_domains"], 13)
        domains = doc["domains"]
        self.assertEqual(len(domains), 13)
        expected_ids = {
            "bilinear_rank",
            "linear_circuit",
            "comparator_networks",
            "sorting_selection",
            "arithmetic_ops",
            "memory_transfers",
            "dag_pebbling",
            "communication_volume",
            "checkpointing",
            "sparse_computation",
            "exact_tiling",
            "parallel_depth",
            "register_temp_storage",
        }
        self.assertEqual({d["domain_id"] for d in domains}, expected_ids)
        allowed = {"lean_proved_full_contract", "lean_proved_restricted", "research_draft"}
        counts = {k: 0 for k in allowed}
        for d in domains:
            self.assertIn(d["status"], allowed)
            counts[d["status"]] += 1
            if d["status"] == "lean_proved_full_contract":
                self.assertTrue(d["supports_proven_optimal_closure"])
                self.assertIsNotNone(d["lean_module"])
                self.assertIsNotNone(d["lean_theorem"])
            else:
                self.assertFalse(d["supports_proven_optimal_closure"])
        self.assertEqual(doc["status_counts"], counts)


if __name__ == "__main__":
    unittest.main()
