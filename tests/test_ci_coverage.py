# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Ensure newly added test modules cannot silently remain outside engine CI."""

from __future__ import annotations

from pathlib import Path
import re
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
CI_WORKFLOW = REPO_ROOT / ".github" / "workflows" / "ci.yml"

# Pre-existing legacy, Lean-only, cross-repo, or optional hardware/env test modules
# tracked explicitly so NO new test module can silently bypass CI.
EXPLICITLY_CLASSIFIED_OUTSIDE_STDLIB_CI: frozenset[str] = frozenset({
    "test_activation_parity.py",
    "test_archive_signed_receipts.py",
    "test_autonomous_publication_chain.py",
    "test_bilinear_tensor_slice_replay.py",
    "test_cross_repo_consistency.py",
    "test_difficulty_audit.py",
    "test_discussions_transport.py",
    "test_fusion_remat_scalability.py",
    "test_g4_branching_and_cost.py",
    "test_g4_exact_lowprec.py",
    "test_g4_replay.py",
    "test_g4_unbiased_estimator.py",
    "test_graph_elimination.py",
    "test_headroom_and_linter.py",
    "test_mcp.py",
    "test_mutation_reachability.py",
    "test_offline_ceremony.py",
    "test_parametric_discovery.py",
    "test_pqc_security.py",
    "test_preservation_bundle.py",
    "test_publication_invariants.py",
    "test_publish_optimiser_workflow.py",
    "test_reconcile_submissions.py",
    "test_research_expansion_roadmap.py",
    "test_research_issues.py",
    "test_research_issues_bulk_sync.py",
    "test_rsi_at_home_alpha.py",
    "test_rsi_baseline_multigen.py",
    "test_rsi_historical_replay.py",
    "test_rsi_surrogate_and_mutations.py",
    "test_saturation_and_wave_d_audit.py",
    "test_saturation_telemetry.py",
    "test_sustainability_audit.py",
    "test_transfer_eval.py",
    "test_wave_b_open_races.py",
    "test_wave_d_lower_bounds.py",
    "test_wave_d_open_races.py",
    "test_wave_d_verifiers.py",
    "test_wave_e_staged.py",
})


class TestCICoverageGuard(unittest.TestCase):
    def test_no_unclassified_test_modules_outside_ci(self) -> None:
        ci_text = CI_WORKFLOW.read_text(encoding="utf-8")
        in_ci = set(re.findall(r"tests/(test_[A-Za-z0-9_]+\.py)", ci_text))
        on_disk = {p.name for p in (REPO_ROOT / "tests").glob("test_*.py")}
        unclassified = sorted(on_disk - in_ci - EXPLICITLY_CLASSIFIED_OUTSIDE_STDLIB_CI)
        self.assertEqual(
            unclassified,
            [],
            f"Test module(s) missing from .github/workflows/ci.yml: {unclassified}",
        )
        # Ensure allowlist contains no stale filenames or duplicates with CI.
        stale = sorted(EXPLICITLY_CLASSIFIED_OUTSIDE_STDLIB_CI - on_disk)
        self.assertEqual(stale, [], f"Stale entries in CI coverage allowlist: {stale}")
        overlap = sorted(EXPLICITLY_CLASSIFIED_OUTSIDE_STDLIB_CI & in_ci)
        self.assertEqual(overlap, [], f"Test modules listed in BOTH CI and allowlist: {overlap}")


if __name__ == "__main__":
    unittest.main()
