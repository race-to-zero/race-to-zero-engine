#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Verify that all Race to Zero Lean 4 theorems use only standard axioms.

Fails closed if:
- `lake env lean` exits non-zero or times out,
- any theorem depends on an axiom outside `{propext, Classical.choice, Quot.sound}`
  (explicitly rejecting `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, and
  any custom axiom), or
- any expected theorem is missing from the `#print axioms` output.
"""

from __future__ import annotations

import pathlib
import re
import shutil
import subprocess
import sys

ALLOWED_AXIOMS: frozenset[str] = frozenset({
    "propext",
    "Classical.choice",
    "Quot.sound",
})

FORBIDDEN_AXIOMS: frozenset[str] = frozenset({
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
})

EXPECTED_THEOREMS: frozenset[str] = frozenset({
    # N03
    "RaceToZero.N03.isPerm8_sound",
    "RaceToZero.N03.checkN03_sound",
    "RaceToZero.N03.checkN03_full_sound",
    "RaceToZero.N03.lruStep_preserves_wf",
    "RaceToZero.N03.lruMisses_baseline",
    "RaceToZero.N03.lruMisses_example",
    "RaceToZero.N03.checkN03_rejects_dup",
    "RaceToZero.N03.n03_trial_1",
    "RaceToZero.N03.n03_trial_3",
    "RaceToZero.N03.n03_trial_5",
    "RaceToZero.N03.n03_trial_61",
    "RaceToZero.N03.n03_trial_74",
    "RaceToZero.N03.n03_trial_472",
    "RaceToZero.N03.n03_trial_781",
    "RaceToZero.N03.n03_trial_1235",
    # A01Tutorial
    "RaceToZero.A01Tutorial.allowedHeight_iff",
    "RaceToZero.A01Tutorial.bandRangesFrom_contiguous",
    "RaceToZero.A01Tutorial.bandRangesFrom_countP",
    "RaceToZero.A01Tutorial.bandSlotsFrom_eq_ranges",
    "RaceToZero.A01Tutorial.checkBands_sound",
    "RaceToZero.A01Tutorial.a01_baseline",
    "RaceToZero.A01Tutorial.a01_example",
    "RaceToZero.A01Tutorial.a01_reject_missing_rows",
    "RaceToZero.A01Tutorial.a01_reject_13_bands",
    "RaceToZero.A01Tutorial.a01_reject_height_48",
    "RaceToZero.A01Tutorial.a01_reject_plan_with_48",
    # M03
    "RaceToZero.M03.dot_zipWith_applyOp",
    "RaceToZero.M03.checkM03_sound",
    "RaceToZero.M03.m03_baseline",
    "RaceToZero.M03.m03_example",
    "RaceToZero.M03.m03_reject_bad_out0",
    "RaceToZero.M03.m03_reject_forward_ref",
    # A01Training
    "RaceToZero.A01Training.allLowerTriPairsCovered_sound",
    "RaceToZero.A01Training.checkA01Training_sound",
    "RaceToZero.A01Training.a01_1_baseline_tile_count",
    "RaceToZero.A01Training.a01_1_baseline_fwd_slots",
    "RaceToZero.A01Training.a01_1_baseline_causal_pairs",
    "RaceToZero.A01Training.a01_1_baseline_check",
    "RaceToZero.A01Training.a01_1_reject_missing_tile",
})

CLASSICAL_PILOT_THEOREMS: frozenset[str] = frozenset({
    # CL-01 (route finding)
    "RaceToZero.ClassicalPilots.cl01_potential_lower_bound",
    "RaceToZero.ClassicalPilots.cl01_optimal_witness_sound",
    "RaceToZero.ClassicalPilots.cl01_unreachable_cut_sound",
    # CL-13 (stable integer sorting)
    "RaceToZero.ClassicalPilots.orderedPair_refl",
    "RaceToZero.ClassicalPilots.orderedPair_trans",
    "RaceToZero.ClassicalPilots.cl13_chain_sorted_stable",
    # CL-19 (edit distance)
    "RaceToZero.ClassicalPilots.cl19_empty_match_sound",
    "RaceToZero.ClassicalPilots.cl19_empty_target_cost",
    "RaceToZero.ClassicalPilots.cl19_edit_script_cost_bound",
    "RaceToZero.ClassicalPilots.cl19_match_preserves_head",
    # CL-07 (k-means deterministic nearest-center tie-break)
    "RaceToZero.ClassicalPilots.distSq_nonneg",
    "RaceToZero.ClassicalPilots.cl07_select_nearest_sound",
})

EXPANSION_PILOT_THEOREMS: frozenset[str] = frozenset({
    # ML01 / ML02 (SVM optimality gap & dual feasibility)
    "RaceToZero.ExpansionPilots.svm_weak_duality_gap_sound",
    "RaceToZero.ExpansionPilots.svm_dual_box_feasible_sound",
    "RaceToZero.ExpansionPilots.svm_equality_check_sound",
    "RaceToZero.ExpansionPilots.svm_equality_rejects_nonzero",
    # ML28 (decoder causal mask & saved-state memory budget)
    "RaceToZero.ExpansionPilots.ml28_causal_mask_blocks_future",
    "RaceToZero.ExpansionPilots.ml28_causal_mask_allows_past_and_self",
    "RaceToZero.ExpansionPilots.ml28_memory_budget_sound",
    "RaceToZero.ExpansionPilots.ml28_fused_reduces_saved_state",
    # ML39 (MoE capacity-bounded routing & token conservation)
    "RaceToZero.ExpansionPilots.ml39_token_conservation",
    "RaceToZero.ExpansionPilots.ml39_expert_capacity_sound",
    "RaceToZero.ExpansionPilots.ml39_empty_expert_valid",
})

WAVE_D_AND_LB_THEOREMS: dict[str, frozenset[str]] = {
    "RaceToZero.Families.ExactTilingLowerBound": frozenset({
        "RaceToZero.Families.ExactTilingLowerBound.exactTiling_cost_ge_activeCells",
        "RaceToZero.Families.ExactTilingLowerBound.exactTiling_explicit_cost_ge_activeCells",
        "RaceToZero.Families.ExactTilingLowerBound.exactTiling_lowerBand_cost_ge_activeCells",
        "RaceToZero.Families.ExactTilingLowerBound.bucketPacking_cost_ge_minHeightAligned",
    }),
    "RaceToZero.Families.BilinearLowerBound": frozenset({
        "RaceToZero.Families.BilinearLowerBound.checkBilinearMinorCert_sound",
        "RaceToZero.Families.BilinearLowerBound.checkBilinearSubstitutionCert_sound",
        "RaceToZero.Families.BilinearLowerBound.checkBilinearQuotientRankCert_sound",
    }),
    "RaceToZero.Families.BilinearOptimalCerts": frozenset({
        "RaceToZero.Families.BilinearOptimalCerts.opt_ml001_1",
        "RaceToZero.Families.BilinearOptimalCerts.opt_ml009_1",
        "RaceToZero.Families.BilinearOptimalCerts.opt_ml012_1",
        "RaceToZero.Families.BilinearOptimalCerts.lb_ml001_2",
        "RaceToZero.Families.BilinearOptimalCerts.lb_ml001_3",
        "RaceToZero.Families.BilinearOptimalCerts.lb_ml002_1",
        "RaceToZero.Families.BilinearOptimalCerts.lb_ml002_2",
        "RaceToZero.Families.BilinearOptimalCerts.lb_ml003_1",
        "RaceToZero.Families.BilinearOptimalCerts.lb_ml004_1",
        "RaceToZero.Families.BilinearOptimalCerts.lb_ml014_1",
        "RaceToZero.Families.BilinearOptimalCerts.lb_ml015_1",
        "RaceToZero.Families.BilinearOptimalCerts.lb_ml078_1",
        "RaceToZero.Families.BilinearOptimalCerts.lb_ml102_1",
        "RaceToZero.Families.BilinearOptimalCerts.lb_ml103_1",
    }),
    "RaceToZero.Families.FusionRematLowerBound": frozenset({
        "RaceToZero.Families.FusionRematLowerBound.fusionRemat_cost_ge_mandatoryIO",
        "RaceToZero.Families.FusionRematLowerBound.checkMandatoryIOCert_sound",
        "RaceToZero.Families.FusionRematLowerBound.checkFusionCapacitySpillCert_sound",
        "RaceToZero.Families.FusionRematLowerBound.checkFusionMultiCutCert_sound",
    }),
    "RaceToZero.Families.FusionOptimalCerts": frozenset({
        "RaceToZero.Families.FusionOptimalCerts.opt_ml051_1",
        "RaceToZero.Families.FusionOptimalCerts.opt_ml051_2",
        "RaceToZero.Families.FusionOptimalCerts.opt_ml051_3",
        "RaceToZero.Families.FusionOptimalCerts.opt_ml059_1",
        "RaceToZero.Families.FusionOptimalCerts.opt_ml077_1",
        "RaceToZero.Families.FusionOptimalCerts.opt_ml086_1",
        "RaceToZero.Families.FusionOptimalCerts.opt_ml086_2",
        "RaceToZero.Families.FusionOptimalCerts.opt_ml086_3",
        "RaceToZero.Families.FusionOptimalCerts.lb_ml027_1",
        "RaceToZero.Families.FusionOptimalCerts.lb_ml056_1",
        "RaceToZero.Families.FusionOptimalCerts.lb_ml056_2",
        "RaceToZero.Families.FusionOptimalCerts.lb_ml056_3",
        "RaceToZero.Families.FusionOptimalCerts.lb_ml058_1",
        "RaceToZero.Families.FusionOptimalCerts.lb_ml058_2",
        "RaceToZero.Families.FusionOptimalCerts.lb_ml058_3",
        "RaceToZero.Families.FusionOptimalCerts.lb_ml071_1",
        "RaceToZero.Families.FusionOptimalCerts.lb_ml073_1",
        "RaceToZero.Families.FusionOptimalCerts.lb_ml077_2",
        "RaceToZero.Families.FusionOptimalCerts.lb_ml077_3",
    }),
    "RaceToZero.Families.BitwiseDegreeLowerBound": frozenset({
        "RaceToZero.Families.BitwiseDegreeLowerBound.bitwiseCircuit_nonlinear_ge_anfDegree_sub_one",
        "RaceToZero.Families.BitwiseDegreeLowerBound.bitwiseCircuit_nonlinear_ge_maxAnfDegree_sub_one",
    }),
    "RaceToZero.Families.CommPortLowerBound": frozenset({
        "RaceToZero.Families.CommPortLowerBound.commSchedule_cost_ge_portLowerBound",
    }),
    "RaceToZero.Families.PolyDAGApprox": frozenset({
        "RaceToZero.Families.PolyDAGApprox.checkPolyDAGApprox_sound",
    }),
    "RaceToZero.Families.CoupledHierarchySchedule": frozenset({
        "RaceToZero.Families.CoupledHierarchySchedule.checkHierSchedule_sound",
    }),
    "RaceToZero.Families.JointCommComputeSchedule": frozenset({
        "RaceToZero.Families.JointCommComputeSchedule.checkCommCompSchedule_sound",
    }),
    "RaceToZero.Families.GraphElimination": frozenset({
        "RaceToZero.Families.GraphElimination.checkJacobianElim_sound",
        "RaceToZero.Families.GraphElimination.checkFillInElim_sound",
    }),
    "RaceToZero.Families.MoEExpertPlacementRouting": frozenset({
        "RaceToZero.Families.MoEExpertPlacementRouting.checkMoEPlacementRouting_sound",
    }),
    "RaceToZero.Families.MeshShardingSynthesis": frozenset({
        "RaceToZero.Families.MeshShardingSynthesis.checkMeshSharding_sound",
    }),
    "RaceToZero.Families.NonCommPrefixCircuit": frozenset({
        "RaceToZero.Families.NonCommPrefixCircuit.rangeProd_append",
        "RaceToZero.Families.NonCommPrefixCircuit.checkNonCommPrefix_sound",
    }),
    "RaceToZero.Families.BuddyRingAttentionBalance": frozenset({
        "RaceToZero.Families.BuddyRingAttentionBalance.isPow2_exists_pow",
        "RaceToZero.Families.BuddyRingAttentionBalance.pow2_dvd_of_le",
        "RaceToZero.Families.BuddyRingAttentionBalance.scaledCommTerm_exact",
        "RaceToZero.Families.BuddyRingAttentionBalance.checkBuddyRingBalance_sound",
    }),
    "RaceToZero.Families.RNSAlphabetGEMM": frozenset({
        "RaceToZero.Families.RNSAlphabetGEMM.checkPairwiseCoprime_sound",
        "RaceToZero.Families.RNSAlphabetGEMM.checkRNSAlphabetGEMM_sound",
    }),
    "RaceToZero.Families.AdaptiveWeightEncoding": frozenset({
        "RaceToZero.Families.AdaptiveWeightEncoding.isPowerOfTwo_sound",
        "RaceToZero.Families.AdaptiveWeightEncoding.checkAdaptiveWeightEncoding_sound",
    }),
    "RaceToZero.Families.HadamardOrthogonalCircuit": frozenset({
        "RaceToZero.Families.HadamardOrthogonalCircuit.applySylvester_norm_sq",
        "RaceToZero.Families.HadamardOrthogonalCircuit.applySigns_norm_sq",
        "RaceToZero.Families.HadamardOrthogonalCircuit.checkHadamardOrthogonal_sound",
    }),
    "RaceToZero.Families.StructuredFactorCircuit": frozenset({
        "RaceToZero.Families.StructuredFactorCircuit.dotInt_basisVec",
        "RaceToZero.Families.StructuredFactorCircuit.checkStructuredFactor_sound",
    }),
    "RaceToZero.Families.HybridRadixCacheEviction": frozenset({
        "RaceToZero.Families.HybridRadixCacheEviction.checkHybridRadixCache_sound",
    }),
    "RaceToZero.Families.AttnFLOPBinPack": frozenset({
        "RaceToZero.Families.AttnFLOPBinPack.checkAttnFLOPBinPack_sound",
    }),
    "RaceToZero.Families.PrefixTreeBatchSchedule": frozenset({
        "RaceToZero.Families.PrefixTreeBatchSchedule.checkPrefixTreeBatch_sound",
    }),
    "RaceToZero.Families.DirectVocabCover": frozenset({
        "RaceToZero.Families.DirectVocabCover.checkDirectVocabCover_sound",
    }),
    "RaceToZero.Families.ExhaustiveMergeTable": frozenset({
        "RaceToZero.Families.ExhaustiveMergeTable.applyOneMerge_length_le",
        "RaceToZero.Families.ExhaustiveMergeTable.checkExhaustiveMergeTable_sound",
    }),
    "RaceToZero.Families.SubmodularCoreset": frozenset({
        "RaceToZero.Families.SubmodularCoreset.checkSubmodularCoreset_sound",
    }),
    "RaceToZero.Families.BankFreeSwizzle": frozenset({
        "RaceToZero.Families.BankFreeSwizzle.applyF2Matrix_left_inv",
        "RaceToZero.Families.BankFreeSwizzle.padMap_injective",
        "RaceToZero.Families.BankFreeSwizzle.checkBankFreeSwizzle_sound",
    }),
    "RaceToZero.Families.WarpSpecModuloSchedule": frozenset({
        "RaceToZero.Families.WarpSpecModuloSchedule.checkWarpSpecModulo_sound",
    }),
    "RaceToZero.Families.NMChannelPermMask": frozenset({
        "RaceToZero.Families.NMChannelPermMask.checkNMChannelPermMask_sound",
    }),
    "RaceToZero.Families.EGraphIRRewrite": frozenset({
        "RaceToZero.Families.EGraphIRRewrite.liveTensorMemAt_le_of_birth_events",
        "RaceToZero.Families.EGraphIRRewrite.checkEGraphIRRewrite_sound",
    }),
}

_DEPENDS_RE = re.compile(
    r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]\s*$"
)
_NO_AXIOMS_RE = re.compile(
    r"^'([^']+)'\s+does not depend on any axioms\s*$"
)


def parse_axioms_output(text: str) -> dict[str, list[str]]:
    """Parse Lean `#print axioms` output into `{theorem: sorted_axioms}`."""
    result: dict[str, list[str]] = {}
    for raw_line in text.splitlines():
        line = raw_line.strip()
        m_dep = _DEPENDS_RE.match(line)
        if m_dep:
            name = m_dep.group(1)
            raw_list = m_dep.group(2).strip()
            axioms = [a.strip() for a in raw_list.split(",") if a.strip()]
            result[name] = sorted(set(axioms))
            continue
        m_none = _NO_AXIOMS_RE.match(line)
        if m_none:
            result[m_none.group(1)] = []
    return result


def verify_axioms_output(
    text: str,
    required_theorems: frozenset[str] | set[str] | None = None,
) -> tuple[dict[str, list[str]], list[str]]:
    """Validate parsed `#print axioms` output. Returns `(parsed, errors)`."""
    # Lean 4 wraps long `#print axioms` lists across multiple lines.
    normalized = re.sub(r"\[\s*\n\s*", "[", text)
    normalized = re.sub(r",\s*\n\s*", ", ", normalized)
    normalized = re.sub(r"\s*\n\s*\]", "]", normalized)
    parsed = parse_axioms_output(normalized)
    errors: list[str] = []

    if not parsed:
        errors.append("No '#print axioms' entries found in Lean output.")
        return parsed, errors

    for thm, axioms in sorted(parsed.items()):
        for ax in axioms:
            if ax in FORBIDDEN_AXIOMS:
                errors.append(f"Theorem '{thm}' uses forbidden axiom '{ax}'.")
            elif ax not in ALLOWED_AXIOMS:
                errors.append(f"Theorem '{thm}' uses disallowed axiom '{ax}'.")

    if required_theorems is not None:
        missing = sorted(set(required_theorems) - set(parsed.keys()))
        for thm in missing:
            errors.append(f"Missing expected theorem in axiom output: '{thm}'.")

    return parsed, errors


def find_lake_binary() -> str:
    """Resolve `lake` from PATH or standard elan location."""
    found = shutil.which("lake")
    if found:
        return found
    elan_lake = pathlib.Path.home() / ".elan" / "bin" / "lake"
    if elan_lake.is_file():
        return str(elan_lake)
    raise FileNotFoundError("Could not locate 'lake' binary on PATH or ~/.elan/bin/lake.")


def main() -> int:
    lean_dir = pathlib.Path(__file__).resolve().parent
    try:
        lake = find_lake_binary()
    except FileNotFoundError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    try:
        proc = subprocess.run(
            [lake, "env", "lean", "RaceToZero/AxiomCheck.lean"],
            cwd=lean_dir,
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )
    except subprocess.TimeoutExpired:
        print("ERROR: lake env lean timed out after 120s.", file=sys.stderr)
        return 1

    combined = "\n".join(part for part in (proc.stdout, proc.stderr) if part)
    if proc.returncode != 0:
        print(f"ERROR: lake env lean failed with exit code {proc.returncode}:", file=sys.stderr)
        print(combined, file=sys.stderr)
        return 1

    parsed, errors = verify_axioms_output(combined, EXPECTED_THEOREMS)
    if errors:
        print("AXIOM CHECK FAILED:", file=sys.stderr)
        for err in errors:
            print(f"  - {err}", file=sys.stderr)
        return 1

    # Also verify ClassicalPilots theorems without modifying AxiomCheck.lean.
    cp_snippet = "import RaceToZero.ClassicalPilots\n" + "\n".join(
        f"#print axioms {thm}" for thm in sorted(CLASSICAL_PILOT_THEOREMS)
    ) + "\n"
    try:
        proc_cp = subprocess.run(
            [lake, "env", "lean", "--stdin"],
            input=cp_snippet,
            cwd=lean_dir,
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )
    except subprocess.TimeoutExpired:
        print("ERROR: lake env lean (ClassicalPilots) timed out after 120s.", file=sys.stderr)
        return 1

    combined_cp = "\n".join(part for part in (proc_cp.stdout, proc_cp.stderr) if part)
    if proc_cp.returncode != 0:
        print(
            f"ERROR: lake env lean (ClassicalPilots) failed with exit code {proc_cp.returncode}:",
            file=sys.stderr,
        )
        print(combined_cp, file=sys.stderr)
        return 1

    parsed_cp, errors_cp = verify_axioms_output(combined_cp, CLASSICAL_PILOT_THEOREMS)
    if errors_cp:
        print("AXIOM CHECK FAILED (ClassicalPilots):", file=sys.stderr)
        for err in errors_cp:
            print(f"  - {err}", file=sys.stderr)
        return 1

    # Also verify ExpansionPilots theorems without modifying AxiomCheck.lean.
    ep_snippet = "import RaceToZero.ExpansionPilots\n" + "\n".join(
        f"#print axioms {thm}" for thm in sorted(EXPANSION_PILOT_THEOREMS)
    ) + "\n"
    try:
        proc_ep = subprocess.run(
            [lake, "env", "lean", "--stdin"],
            input=ep_snippet,
            cwd=lean_dir,
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )
    except subprocess.TimeoutExpired:
        print("ERROR: lake env lean (ExpansionPilots) timed out after 120s.", file=sys.stderr)
        return 1

    combined_ep = "\n".join(part for part in (proc_ep.stdout, proc_ep.stderr) if part)
    if proc_ep.returncode != 0:
        print(
            f"ERROR: lake env lean (ExpansionPilots) failed with exit code {proc_ep.returncode}:",
            file=sys.stderr,
        )
        print(combined_ep, file=sys.stderr)
        return 1

    parsed_ep, errors_ep = verify_axioms_output(combined_ep, EXPANSION_PILOT_THEOREMS)
    if errors_ep:
        print("AXIOM CHECK FAILED (ExpansionPilots):", file=sys.stderr)
        for err in errors_ep:
            print(f"  - {err}", file=sys.stderr)
        return 1

    merged = {**parsed, **parsed_cp, **parsed_ep}
    wd_count = 0
    for mod_name, mod_thms in WAVE_D_AND_LB_THEOREMS.items():
        wd_snippet = f"import {mod_name}\n" + "\n".join(
            f"#print axioms {thm}" for thm in sorted(mod_thms)
        ) + "\n"
        try:
            proc_wd = subprocess.run(
                [lake, "env", "lean", "--stdin"],
                input=wd_snippet,
                cwd=lean_dir,
                capture_output=True,
                text=True,
                timeout=120,
                check=False,
            )
        except subprocess.TimeoutExpired:
            print(f"ERROR: lake env lean ({mod_name}) timed out after 120s.", file=sys.stderr)
            return 1
        combined_wd = "\n".join(part for part in (proc_wd.stdout, proc_wd.stderr) if part)
        if proc_wd.returncode != 0:
            print(f"ERROR: lake env lean ({mod_name}) failed with exit code {proc_wd.returncode}:", file=sys.stderr)
            print(combined_wd, file=sys.stderr)
            return 1
        parsed_wd, errors_wd = verify_axioms_output(combined_wd, mod_thms)
        if errors_wd:
            print(f"AXIOM CHECK FAILED ({mod_name}):", file=sys.stderr)
            for err in errors_wd:
                print(f"  - {err}", file=sys.stderr)
            return 1
        merged.update(parsed_wd)
        wd_count += len(parsed_wd)

    all_used = sorted({ax for axs in merged.values() for ax in axs})
    print(
        f"AXIOM CHECK PASSED: {len(merged)} theorems verified "
        f"({len(parsed)} core + {len(parsed_cp)} ClassicalPilots "
        f"+ {len(parsed_ep)} ExpansionPilots + {wd_count} WaveD/LowerBounds)."
    )
    print(f"Allowed axioms observed: {all_used}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
