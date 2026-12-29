# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""End-to-end pure-core Lean 4.14.0 tests for XLR8 Pilot #1 (`XLR8-AT04` · DynamicMaskCover).

Verifies:
1. Strict internal-only isolation (`AT04`/`XLR8-AT04` absent from `challenges/open_races.json`,
   compact metadata only with no dense mask, default production replay fails closed).
2. All 3 pilot cases (`AT04-1` 16x16, `AT04-2` 32x32, `AT04-3` 40x40 held-out with empty rows)
   pass independent Lean 4.14.0 kernel replay under 8s with `reference_cost < baseline_cost`
   and standard axioms `{Classical.choice, Quot.sound, propext}` only.
3. Adversarial #1 (cross-document leak): `full` tile crossing a doc boundary -> REJECTED by Lean.
4. Adversarial #2 (dropped global/boundary token): omitting 1 active cell -> REJECTED by Lean.
5. Adversarial #3 (overlapping double-count): two tiles overlapping on 1 active cell -> REJECTED by Lean.
6. Adversarial #4 (cost-accounting manipulation): omitting partial-tile or build/metadata overhead
   or claiming lower cost -> REJECTED by both Python checker and Lean 4.14.0 kernel.
"""

from __future__ import annotations

import json
import pathlib
import time
import unittest

from checkers import replay as rtz_replay
from checkers.bean import sbean as rtz_sbean
from checkers.families import ALL_CHECKER_FAMILIES
from checkers.families.dynamic_mask_cover import (
    DynamicMaskCoverCase,
    DynamicMaskCoverChecker,
    MaskTileSpec,
    active_cells,
    compute_tile_cost,
    mask_pred,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
PILOT_DIR = REPO_ROOT / "challenges" / "xlr8" / "pilots" / "AT04"
CASES_PATH = PILOT_DIR / "cases.json"
PILOT_REG_PATH = PILOT_DIR / "pilot_registry.json"
OPEN_RACES_PATH = REPO_ROOT / "challenges" / "open_races.json"
ALLOWED_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}


def _load_cases_doc() -> dict:
    return json.loads(CASES_PATH.read_text(encoding="utf-8"))


def _spec_to_case(case_id: str, spec: dict) -> DynamicMaskCoverCase:
    return DynamicMaskCoverCase(
        race_id="XLR8-AT04",
        case_id=case_id,
        num_q=spec["num_q"],
        num_k=spec["num_k"],
        doc_ids_q=tuple(spec["doc_ids_q"]),
        doc_ids_k=tuple(spec["doc_ids_k"]),
        causal=spec["causal"],
        window_radius=spec["window_radius"],
        global_k=tuple(spec["global_k"]),
        allowed_tiles=tuple((h, w) for h, w in spec["allowed_tiles"]),
        build_cost_per_tile=spec["build_cost_per_tile"],
        meta_read_cost=spec["meta_read_cost"],
        partial_pred_overhead=spec["partial_pred_overhead"],
        max_tiles=spec["max_tiles"],
        max_cost=spec["max_cost"],
    )


def _render_sbean(
    case_id: str,
    mod_name: str,
    num_q: int,
    num_k: int,
    tiles: list[MaskTileSpec],
    *,
    claimed_cost: int | None = None,
) -> bytes:
    cc = f", claimed_cost: {claimed_cost}" if claimed_cost is not None else ""
    lines = [
        "#@sbean version=2",
        "#@kind alg",
        "#@race XLR8-AT04",
        "#@spec_version 1",
        f"#@case {case_id}",
        "#@parent baseline",
        f"alg {mod_name} {{",
        f"  dyn_mask_cover dmc(num_q: {num_q}, num_k: {num_k}{cc}) {{",
    ]
    for t in tiles:
        if not t.is_partial:
            lines.append(f"    full({t.r0}, {t.c0}, {t.h}, {t.w});")
        else:
            rc = ", ".join(f"({q}, {k})" for q, k in t.residual)
            lines.append(f"    partial({t.r0}, {t.c0}, {t.h}, {t.w}) [{rc}];")
    lines.append("  }")
    lines.append("}")
    return ("\n".join(lines) + "\n").encode("utf-8")


def _extract_tiles(sbean_path: pathlib.Path) -> tuple[int, int, list[MaskTileSpec]]:
    doc = rtz_sbean.parse_sbean(sbean_path.read_bytes())
    mod = rtz_sbean.parse_sbean_alg(doc)
    decl = mod.decls[0]
    assert isinstance(decl, rtz_sbean.AlgDynMaskCoverDecl)
    tiles = [
        MaskTileSpec(
            r0=t.r0,
            c0=t.c0,
            h=t.h,
            w=t.w,
            is_partial=(t.kind == "partial"),
            residual=t.residual,
        )
        for t in decl.tiles
    ]
    return decl.num_q, decl.num_k, tiles


class TestXLR8PilotAT04(unittest.TestCase):
    def test_internal_isolation_and_compact_metadata(self) -> None:
        """AT04 must remain strictly internal, absent from open_races.json, with compact metadata only."""
        self.assertIn("DynamicMaskCoverChecker", ALL_CHECKER_FAMILIES)
        self.assertEqual(len(ALL_CHECKER_FAMILIES), 13)

        open_doc = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))
        open_ids = {r["race_id"] for r in open_doc["races"]}
        self.assertNotIn("AT04", open_ids)
        self.assertNotIn("XLR8-AT04", open_ids)

        cases_doc = _load_cases_doc()
        self.assertTrue(cases_doc["internal_only"])
        self.assertEqual(cases_doc["activation_status"], "research_backlog_draft")
        self.assertEqual(len(cases_doc["cases"]), 3)

        reg_doc = json.loads(PILOT_REG_PATH.read_text(encoding="utf-8"))
        self.assertTrue(reg_doc["internal_only"])
        self.assertEqual(reg_doc["races"][0]["activation_status"], "research_backlog_draft")

        for c in cases_doc["cases"]:
            sd = c["spec_data"]
            self.assertNotIn("mask", sd)
            self.assertNotIn("dense_mask", sd)
            for req_key in (
                "num_q",
                "num_k",
                "doc_ids_q",
                "doc_ids_k",
                "causal",
                "window_radius",
                "global_k",
                "allowed_tiles",
                "build_cost_per_tile",
                "meta_read_cost",
                "partial_pred_overhead",
                "max_tiles",
                "max_cost",
            ):
                self.assertIn(req_key, sd)

        # Verify AT04-3 genuinely contains empty query rows (14 and 15)
        c3 = _spec_to_case("AT04-3", cases_doc["cases"][2]["spec_data"])
        act3 = active_cells(c3)
        self.assertEqual([k for (q, k) in act3 if q == 14], [])
        self.assertEqual([k for (q, k) in act3 if q == 15], [])

        # Production default intake (open_races_path=None) must fail closed on XLR8-AT04
        ref1_raw = (REPO_ROOT / cases_doc["cases"][0]["reference_sbean"]).read_bytes()
        prod_rec = rtz_replay.verify_sbean_bytes(ref1_raw)
        self.assertFalse(prod_rec["accepted"])

    def test_positive_all_three_cases_lean_replay(self) -> None:
        """All 3 baselines and interval-compiler references pass Lean 4.14.0 replay < 8s."""
        cases_doc = _load_cases_doc()
        for c in cases_doc["cases"]:
            cid = c["case_id"]
            base_raw = (REPO_ROOT / c["baseline_sbean"]).read_bytes()
            ref_raw = (REPO_ROOT / c["reference_sbean"]).read_bytes()

            # Canonical round-trip check
            for raw in (base_raw, ref_raw):
                doc = rtz_sbean.parse_sbean(raw)
                canon, _ = rtz_sbean.canonicalize_sbean(doc)
                self.assertEqual(canon.encode("utf-8"), raw)

            t0 = time.perf_counter()
            base_rec = rtz_replay.verify_sbean_bytes(base_raw, open_races_path=PILOT_REG_PATH)
            dt_base = time.perf_counter() - t0
            self.assertTrue(base_rec["accepted"], f"{cid} baseline rejected: {base_rec}")
            self.assertEqual(base_rec["cost"], c["baseline_cost"])
            self.assertLess(dt_base, 8.0, f"{cid} baseline Lean replay took {dt_base:.2f}s >= 8s")
            self.assertTrue(set(base_rec["axioms"]).issubset(ALLOWED_AXIOMS))

            t1 = time.perf_counter()
            ref_rec = rtz_replay.verify_sbean_bytes(ref_raw, open_races_path=PILOT_REG_PATH)
            dt_ref = time.perf_counter() - t1
            self.assertTrue(ref_rec["accepted"], f"{cid} reference rejected: {ref_rec}")
            self.assertEqual(ref_rec["cost"], c["reference_cost"])
            self.assertLess(ref_rec["cost"], base_rec["cost"])
            self.assertLess(dt_ref, 8.0, f"{cid} reference Lean replay took {dt_ref:.2f}s >= 8s")
            self.assertTrue(set(ref_rec["axioms"]).issubset(ALLOWED_AXIOMS))

    def test_adversarial_1_cross_document_leak_rejected_by_lean(self) -> None:
        """Adversarial #1: a full tile leaking 1 token across a packed-document boundary is rejected."""
        cases_doc = _load_cases_doc()
        c1_meta = cases_doc["cases"][0]
        c1 = _spec_to_case("AT04-1", c1_meta["spec_data"])
        # Confirm (10, 9) crosses doc boundary (docQ[10]=1 != docK[9]=0) while (10, 10) is active
        self.assertNotEqual(c1.doc_ids_q[10], c1.doc_ids_k[9])
        self.assertFalse(mask_pred(c1, 10, 9))
        self.assertTrue(mask_pred(c1, 10, 10))

        nq, nk, ref_tiles = _extract_tiles(REPO_ROOT / c1_meta["reference_sbean"])
        # Replace whatever tile covers (10, 10) or inject a 1x2 full tile (10, 9, 1, 2) leaking (10, 9)
        tampered: list[MaskTileSpec] = []
        for t in ref_tiles:
            if t.r0 <= 10 < t.r0 + t.h and t.c0 <= 10 < t.c0 + t.w:
                # Re-cover every other cell in this tile individually, and cover (10, 10) via leaking full(10, 9, 1, 2)
                cells = (
                    t.residual
                    if t.is_partial
                    else [(q, k) for q in range(t.r0, t.r0 + t.h) for k in range(t.c0, t.c0 + t.w)]
                )
                for q, k in cells:
                    if (q, k) != (10, 10):
                        tampered.append(MaskTileSpec(q, k, 1, 1, False))
            else:
                tampered.append(t)
        tampered.append(MaskTileSpec(r0=10, c0=9, h=1, w=2, is_partial=False))

        raw = _render_sbean("AT04-1", "at04_adv_cross_doc_leak", nq, nk, tampered)
        rec = rtz_replay.verify_sbean_bytes(raw, open_races_path=PILOT_REG_PATH)
        self.assertFalse(rec["accepted"])
        self.assertEqual(rec["rejection_category"], "mathematically_incorrect")
        self.assertIn("cross-document", (rec["error"] or "").lower())
        self.assertTrue(set(rec["axioms"]).issubset(ALLOWED_AXIOMS))

    def test_adversarial_2_dropped_global_token_rejected_by_lean(self) -> None:
        """Adversarial #2: omitting 1 active global/boundary cell is rejected by Lean."""
        cases_doc = _load_cases_doc()
        c1_meta = cases_doc["cases"][0]
        c1 = _spec_to_case("AT04-1", c1_meta["spec_data"])
        # (9, 0) is an active global sink token (9 - 0 = 9 > window_radius=6, active ONLY via global_k=[0,10])
        self.assertTrue(mask_pred(c1, 9, 0))

        nq, nk, ref_tiles = _extract_tiles(REPO_ROOT / c1_meta["reference_sbean"])
        tampered: list[MaskTileSpec] = []
        dropped = False
        for t in ref_tiles:
            if t.r0 <= 9 < t.r0 + t.h and t.c0 <= 0 < t.c0 + t.w:
                cells = (
                    list(t.residual)
                    if t.is_partial
                    else [(q, k) for q in range(t.r0, t.r0 + t.h) for k in range(t.c0, t.c0 + t.w)]
                )
                rem = [cell for cell in cells if cell != (9, 0)]
                dropped = True
                if rem:
                    tampered.append(MaskTileSpec(t.r0, t.c0, t.h, t.w, True, tuple(rem)))
            else:
                tampered.append(t)
        self.assertTrue(dropped)

        raw = _render_sbean("AT04-1", "at04_adv_dropped_global", nq, nk, tampered)
        rec = rtz_replay.verify_sbean_bytes(raw, open_races_path=PILOT_REG_PATH)
        self.assertFalse(rec["accepted"])
        self.assertEqual(rec["rejection_category"], "mathematically_incorrect")
        self.assertIn("incomplete", (rec["error"] or "").lower())
        self.assertTrue(set(rec["axioms"]).issubset(ALLOWED_AXIOMS))

    def test_adversarial_3_overlapping_double_count_rejected_by_lean(self) -> None:
        """Adversarial #3: two tiles overlapping on 1 active cell (double-count) are rejected by Lean."""
        cases_doc = _load_cases_doc()
        c1_meta = cases_doc["cases"][0]
        nq, nk, ref_tiles = _extract_tiles(REPO_ROOT / c1_meta["reference_sbean"])
        # Append a 1x1 full tile at (0, 0), which is already covered by ref_tiles
        tampered = list(ref_tiles) + [MaskTileSpec(r0=0, c0=0, h=1, w=1, is_partial=False)]

        raw = _render_sbean("AT04-1", "at04_adv_overlap", nq, nk, tampered)
        rec = rtz_replay.verify_sbean_bytes(raw, open_races_path=PILOT_REG_PATH)
        self.assertFalse(rec["accepted"])
        self.assertEqual(rec["rejection_category"], "mathematically_incorrect")
        self.assertIn("overlap", (rec["error"] or "").lower())
        self.assertTrue(set(rec["axioms"]).issubset(ALLOWED_AXIOMS))

    def test_adversarial_4_cost_accounting_manipulation_rejected(self) -> None:
        """Adversarial #4: omitting partial-tile or build/metadata overhead is rejected by Lean."""
        cases_doc = _load_cases_doc()
        c1_meta = cases_doc["cases"][0]
        c1 = _spec_to_case("AT04-1", c1_meta["spec_data"])
        nq, nk, ref_tiles = _extract_tiles(REPO_ROOT / c1_meta["reference_sbean"])

        num_partial = sum(1 for t in ref_tiles if t.is_partial)
        self.assertGreater(num_partial, 0, "AT04-1 reference should include partial tiles to test partial overhead")
        true_cost = compute_tile_cost(c1, ref_tiles)
        cost_without_partial_ovh = true_cost - c1.partial_pred_overhead * num_partial
        cost_area_only = sum(t.h * t.w for t in ref_tiles)
        self.assertLess(cost_area_only, cost_without_partial_ovh)
        self.assertLess(cost_without_partial_ovh, true_cost)

        # (a) Direct Python checker rejects both manipulated claims
        plan_dict = {
            "num_q": nq,
            "num_k": nk,
            "tiles": [
                {
                    "kind": "partial" if t.is_partial else "full",
                    "r0": t.r0,
                    "c0": t.c0,
                    "h": t.h,
                    "w": t.w,
                    "residual": [[q, k] for q, k in t.residual],
                }
                for t in ref_tiles
            ],
        }
        checker = DynamicMaskCoverChecker()
        self.assertFalse(checker.verify_case(c1, plan_dict, claimed_cost=cost_without_partial_ovh).valid)
        self.assertFalse(checker.verify_case(c1, plan_dict, claimed_cost=cost_area_only).valid)

        # (b) Lean 4.14.0 kernel independently derives exact tileCost and rejects underreported claimed_cost
        for label, bad_cost in (
            ("no_partial_ovh", cost_without_partial_ovh),
            ("area_only", cost_area_only),
        ):
            raw = _render_sbean(
                "AT04-1",
                f"at04_adv_cost_{label}",
                nq,
                nk,
                ref_tiles,
                claimed_cost=bad_cost,
            )
            rec = rtz_replay.verify_sbean_bytes(raw, open_races_path=PILOT_REG_PATH)
            self.assertFalse(rec["accepted"], f"Expected rejection for {label}={bad_cost}: {rec}")
            self.assertEqual(rec["rejection_category"], "mathematically_incorrect")
            self.assertIn("claimed cost", (rec["error"] or "").lower())
            self.assertTrue(set(rec["axioms"]).issubset(ALLOWED_AXIOMS))


if __name__ == "__main__":
    unittest.main()
