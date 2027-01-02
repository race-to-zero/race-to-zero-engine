# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Comprehensive live Lean 4.14.0 replay, adversarial negative, and package integrity
tests for Stream 4: Hybrid Serving, Pretraining Data, RLVR Batching & Exact Tokenization.

Covers all 6 pure-core Lean 4.14.0 checker families and 12 ML Frontier races (ML216-ML227, 36 cases):
  1. HybridRadixCacheEviction  (`hybrid_radix_cache`)     — ML216, ML217, ML218
  2. AttnFLOPBinPack           (`attn_flop_binpack`)      — ML219, ML220, ML221
  3. PrefixTreeBatchSchedule   (`prefix_tree_batch`)      — ML222, ML223, ML224
  4. DirectVocabCover          (`direct_vocab_cover`)     — ML225
  5. ExhaustiveMergeTable      (`exhaustive_merge_table`) — ML226
  6. SubmodularCoreset         (`submodular_coreset`)     — ML227
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import unittest

from checkers.bean.sbean import (
    canonicalize_sbean,
    lower_sbean_to_race_ir,
    validate_sbean,
)
from checkers.replay import replay_open_race

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
OPEN_RACES_PATH = REPO_ROOT / "challenges" / "open_races.json"
ENTRIES_PATH = REPO_ROOT / "challenges" / "v2_stream4_data_serving_entries.json"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

STREAM4_RACE_IDS = [f"ML{i}" for i in range(216, 228)]

FAMILY_REPRESENTATIVES = [
    ("HybridRadixCacheEviction", "ML216", "ML216-1", "ML216-3"),
    ("AttnFLOPBinPack", "ML219", "ML219-1", "ML219-3"),
    ("PrefixTreeBatchSchedule", "ML222", "ML222-1", "ML222-3"),
    ("DirectVocabCover", "ML225", "ML225-1", "ML225-3"),
    ("ExhaustiveMergeTable", "ML226", "ML226-1", "ML226-3"),
    ("SubmodularCoreset", "ML227", "ML227-1", "ML227-3"),
]


def _replay_text(sbean_text: str) -> dict:
    low = lower_sbean_to_race_ir(sbean_text, open_races_path=OPEN_RACES_PATH)
    return replay_open_race(low, open_races_path=OPEN_RACES_PATH, timeout_seconds=120)


def _spec_fingerprint(spec_data: dict) -> str:
    raw = json.dumps(spec_data, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


class TestV2Stream4PackagesAndIntegrity(unittest.TestCase):
    """Verify all 12 challenge packages, 36 unique-fingerprint cases, and registry entries."""

    def test_packages_entries_fingerprints_and_canonical_sbean(self) -> None:
        self.assertTrue(ENTRIES_PATH.is_file(), "Missing v2_stream4_data_serving_entries.json")
        entries = json.loads(ENTRIES_PATH.read_text(encoding="utf-8"))
        self.assertEqual(len(entries), 12)
        self.assertEqual([e["race_id"] for e in entries], STREAM4_RACE_IDS)

        open_doc = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))
        open_by_id = {r["race_id"]: r for r in open_doc["races"]}

        seen_fingerprints: set[str] = set()
        total_cases = 0

        for entry in entries:
            rid = entry["race_id"]
            self.assertIn(rid, open_by_id, f"{rid} missing from open_races.json")
            self.assertEqual(entry["licence"], "Apache-2.0")
            self.assertIn(
                entry["contract_classification"],
                {"complete_problem", "mathematical_subproblem", "scheduling_abstraction", "microbenchmark", "tutorial"},
            )
            self.assertTrue(entry["executable_scope_note"].strip())
            self.assertEqual(entry["workload_provenance"]["licence"], "Apache-2.0")
            self.assertFalse(entry["workload_provenance"]["proprietary_code_copied"])

            pkg_dir = REPO_ROOT / "challenges" / rid / "v1"
            for req_file in ("cases.json", "baseline.sbean", "reference.sbean", "manifest.json", "README.md"):
                self.assertTrue((pkg_dir / req_file).is_file(), f"Missing {pkg_dir / req_file}")

            cases_doc = json.loads((pkg_dir / "cases.json").read_text(encoding="utf-8"))
            self.assertEqual(len(cases_doc["cases"]), 3)
            for c in cases_doc["cases"]:
                cid = c["case_id"]
                total_cases += 1
                self.assertGreater(
                    c["baseline_cost"],
                    c["reference_cost"],
                    f"{cid}: expected baseline_cost > reference_cost",
                )
                fp = _spec_fingerprint(c["spec_data"])
                self.assertNotIn(fp, seen_fingerprints, f"Duplicate case fingerprint on {cid}")
                seen_fingerprints.add(fp)

                b_path = pkg_dir / "baselines" / f"baseline_{cid}.sbean"
                r_path = pkg_dir / "examples" / f"reference_{cid}.sbean"
                self.assertTrue(b_path.is_file(), f"Missing {b_path}")
                self.assertTrue(r_path.is_file(), f"Missing {r_path}")

                for p in (b_path, r_path):
                    txt = p.read_text(encoding="utf-8")
                    val = validate_sbean(txt, open_races_path=OPEN_RACES_PATH)
                    self.assertTrue(bool(val.canonical_sbean_sha256))
                    canon, _ = canonicalize_sbean(txt)
                    self.assertEqual(canon, txt, f"{p} is not canonical")
                    low = lower_sbean_to_race_ir(txt, open_races_path=OPEN_RACES_PATH)
                    self.assertEqual(low.case_id, cid)
                    self.assertEqual(low.header_race, rid)

        self.assertEqual(total_cases, 36)
        self.assertEqual(len(seen_fingerprints), 36)


class TestV2Stream4LiveLeanPositiveReplay(unittest.TestCase):
    """Live Lean 4.14.0 kernel replay of baseline & reference across all 6 families & all 12 races."""

    def test_all_12_races_case1_baseline_and_reference_live_lean(self) -> None:
        for rid in STREAM4_RACE_IDS:
            with self.subTest(race_id=rid):
                pkg_dir = REPO_ROOT / "challenges" / rid / "v1"
                cases_doc = json.loads((pkg_dir / "cases.json").read_text(encoding="utf-8"))
                c1 = cases_doc["cases"][0]
                cid = c1["case_id"]

                b_txt = (pkg_dir / "baselines" / f"baseline_{cid}.sbean").read_text(encoding="utf-8")
                r_txt = (pkg_dir / "examples" / f"reference_{cid}.sbean").read_text(encoding="utf-8")

                b_rec = _replay_text(b_txt)
                r_rec = _replay_text(r_txt)

                self.assertTrue(b_rec["accepted"], f"{cid} baseline rejected: {b_rec}")
                self.assertTrue(r_rec["accepted"], f"{cid} reference rejected: {r_rec}")
                self.assertEqual(b_rec["cost"], c1["baseline_cost"], f"{cid} baseline cost mismatch")
                self.assertEqual(r_rec["cost"], c1["reference_cost"], f"{cid} reference cost mismatch")
                self.assertGreater(b_rec["cost"], r_rec["cost"], f"{cid} baseline <= reference")
                self.assertTrue(set(b_rec.get("axioms", [])).issubset(ALLOWED_AXIOMS))
                self.assertTrue(set(r_rec.get("axioms", [])).issubset(ALLOWED_AXIOMS))

    def test_all_6_families_frontier_case3_live_lean(self) -> None:
        for fam, rid, _, cid3 in FAMILY_REPRESENTATIVES:
            with self.subTest(family=fam, case_id=cid3):
                pkg_dir = REPO_ROOT / "challenges" / rid / "v1"
                cases_doc = json.loads((pkg_dir / "cases.json").read_text(encoding="utf-8"))
                c3 = cases_doc["cases"][2]
                self.assertEqual(c3["case_id"], cid3)

                b_txt = (pkg_dir / "baselines" / f"baseline_{cid3}.sbean").read_text(encoding="utf-8")
                r_txt = (pkg_dir / "examples" / f"reference_{cid3}.sbean").read_text(encoding="utf-8")

                b_rec = _replay_text(b_txt)
                r_rec = _replay_text(r_txt)

                self.assertTrue(b_rec["accepted"], f"{cid3} baseline rejected: {b_rec}")
                self.assertTrue(r_rec["accepted"], f"{cid3} reference rejected: {r_rec}")
                self.assertEqual(b_rec["cost"], c3["baseline_cost"])
                self.assertEqual(r_rec["cost"], c3["reference_cost"])
                self.assertGreater(b_rec["cost"], r_rec["cost"])


class TestV2Stream4LiveLeanNegativeReplay(unittest.TestCase):
    """Live Lean 4.14.0 rejection of tampered/invalid candidates for ALL 6 families."""

    def _assert_lean_rejected(self, rec: dict, msg: str) -> None:
        self.assertFalse(rec["accepted"], f"{msg}: {rec}")
        self.assertEqual(rec.get("rejection_category"), "mathematically_incorrect", f"{msg}: {rec}")
        self.assertIn("4.14.0", rec.get("lean_version", ""), f"{msg}: {rec}")
        self.assertTrue(bool(rec.get("theorem")), f"{msg}: {rec}")
        self.assertTrue(set(rec.get("axioms", [])).issubset(ALLOWED_AXIOMS), f"{msg}: {rec}")

    def _load_case(self, rid: str, idx: int = 0) -> dict:
        doc = json.loads((REPO_ROOT / "challenges" / rid / "v1" / "cases.json").read_text(encoding="utf-8"))
        return doc["cases"][idx]

    def test_hybrid_radix_cache_tampered_rejected_by_lean(self) -> None:
        c = self._load_case("ML216", 0)
        spec = c["spec_data"]
        n_nodes = spec["num_nodes"]
        T = len(spec["requests"])

        # 1) Missing required node: step 0 claims restore = target (requires nodes not in empty prevHBM!)
        bad_restore = spec["requests"][0]["target"]
        steps_bad_restore = [
            f"    step(restore: {bad_restore}, promote: [], hbm: [], dram: []);"
        ] + [
            "    step(restore: 0, promote: [], hbm: [], dram: []);"
            for _ in range(T - 1)
        ]
        sbean_bad_restore = "\n".join([
            "#@sbean version=2",
            "#@kind alg",
            "#@race ML216",
            "#@spec_version 1",
            "#@case ML216-1",
            "#@parent none",
            "alg bad_restore {",
            f"  hybrid_radix_cache main(nodes: {n_nodes}, steps: {T}) {{",
            *steps_bad_restore,
            "  }",
            "}",
            "",
        ])
        rec1 = _replay_text(sbean_bad_restore)
        self._assert_lean_rejected(rec1, "Expected missing-node restore rejection")

        # 2) Exceeded HBM capacity: pack all produced nodes across steps into HBM until > cap_hbm
        all_prod: list[int] = []
        steps_bad_cap = []
        for req in spec["requests"]:
            for v in req["produced"]:
                if v not in all_prod:
                    all_prod.append(v)
            hs = ", ".join(str(v) for v in all_prod)
            steps_bad_cap.append(f"    step(restore: 0, promote: [], hbm: [{hs}], dram: []);")
        sbean_bad_cap = "\n".join([
            "#@sbean version=2",
            "#@kind alg",
            "#@race ML216",
            "#@spec_version 1",
            "#@case ML216-1",
            "#@parent none",
            "alg bad_hbm_cap {",
            f"  hybrid_radix_cache main(nodes: {n_nodes}, steps: {T}) {{",
            *steps_bad_cap,
            "  }",
            "}",
            "",
        ])
        rec2 = _replay_text(sbean_bad_cap)
        self._assert_lean_rejected(rec2, "Expected HBM cap overflow rejection")

    def test_attn_flop_binpack_tampered_rejected_by_lean(self) -> None:
        c = self._load_case("ML219", 0)
        spec = c["spec_data"]
        N = spec["num_docs"]
        B = spec["num_bins"]

        # 1) Exceeded bin capacity: cram all documents into bin 0
        sbean_overcap = "\n".join([
            "#@sbean version=2",
            "#@kind alg",
            "#@race ML219",
            "#@spec_version 1",
            "#@case ML219-1",
            "#@parent none",
            "alg bad_bin_cap {",
            f"  attn_flop_binpack main(docs: {N}, bins: {B}) {{",
            f"    bin_of [{', '.join('0' for _ in range(N))}];",
            f"    trunc [{', '.join('0' for _ in range(N))}];",
            "  }",
            "}",
            "",
        ])
        rec1 = _replay_text(sbean_overcap)
        self._assert_lean_rejected(rec1, "Expected bin overflow rejection")

        # 2) Exceeded max_trunc on doc 0
        bad_tr = [spec["max_trunc"][0] + 1] + [0] * (N - 1)
        sbean_overtrunc = "\n".join([
            "#@sbean version=2",
            "#@kind alg",
            "#@race ML219",
            "#@spec_version 1",
            "#@case ML219-1",
            "#@parent none",
            "alg bad_trunc {",
            f"  attn_flop_binpack main(docs: {N}, bins: {B}) {{",
            f"    bin_of [{', '.join(str(i) for i in range(N))}];",
            f"    trunc [{', '.join(str(x) for x in bad_tr)}];",
            "  }",
            "}",
            "",
        ])
        rec2 = _replay_text(sbean_overtrunc)
        self._assert_lean_rejected(rec2, "Expected max_trunc violation rejection")

    def test_prefix_tree_batch_tampered_rejected_by_lean(self) -> None:
        c = self._load_case("ML222", 0)
        spec = c["spec_data"]
        R = spec["num_rollouts"]
        P = spec["num_prefixes"]

        # 1) Violate semantic-group atomicity: put every rollout in its own singleton batch
        sbean_split_grp = "\n".join([
            "#@sbean version=2",
            "#@kind alg",
            "#@race ML222",
            "#@spec_version 1",
            "#@case ML222-1",
            "#@parent none",
            "alg bad_group_split {",
            f"  prefix_tree_batch main(rollouts: {R}, prefixes: {P}) {{",
            *[f"    batch(rollouts: [{s}], retain: []);" for s in range(R)],
            "  }",
            "}",
            "",
        ])
        rec1 = _replay_text(sbean_split_grp)
        self._assert_lean_rejected(rec1, "Expected semantic-group split rejection")

        # 2) Violate max_cache_mem: group rollouts properly by group_id, but retain ALL accumulated prefixes!
        groups: dict[int, list[int]] = {}
        for s, r in enumerate(spec["rollouts"]):
            groups.setdefault(r["group_id"], []).append(s)
        acc_p: list[int] = []
        batch_lines = []
        for g in sorted(groups):
            rs = groups[g]
            for s in rs:
                pid = spec["rollouts"][s]["prefix_id"]
                if pid not in acc_p:
                    acc_p.append(pid)
            batch_lines.append(
                f"    batch(rollouts: [{', '.join(str(x) for x in rs)}], "
                f"retain: [{', '.join(str(p) for p in acc_p)}]);"
            )
        sbean_mem_ovf = "\n".join([
            "#@sbean version=2",
            "#@kind alg",
            "#@race ML222",
            "#@spec_version 1",
            "#@case ML222-1",
            "#@parent none",
            "alg bad_cache_mem {",
            f"  prefix_tree_batch main(rollouts: {R}, prefixes: {P}) {{",
            *batch_lines,
            "  }",
            "}",
            "",
        ])
        rec2 = _replay_text(sbean_mem_ovf)
        self._assert_lean_rejected(rec2, "Expected cache memory cap overflow rejection")

    def test_direct_vocab_cover_tampered_rejected_by_lean(self) -> None:
        c = self._load_case("ML225", 0)
        spec = c["spec_data"]
        bv = spec["base_vocab_size"]
        corpus = spec["corpus"]

        # 1) Wrong string concatenation: drop last symbol of doc 0
        bad_segs = [doc[:-1] if i == 0 else list(doc) for i, doc in enumerate(corpus)]
        sbean_bad_concat = "\n".join([
            "#@sbean version=2",
            "#@kind alg",
            "#@race ML225",
            "#@spec_version 1",
            "#@case ML225-1",
            "#@parent none",
            "alg bad_concat {",
            f"  direct_vocab_cover main(base_vocab: {bv}, docs: {len(corpus)}) {{",
            "    selected [];",
            *[f"    seg [{', '.join(str(x) for x in sg)}];" for sg in bad_segs],
            "  }",
            "}",
            "",
        ])
        rec1 = _replay_text(sbean_bad_concat)
        self._assert_lean_rejected(rec1, "Expected bad concatenation rejection")

        # 2) Unauthorized candidate token: use reference segs but clear selected []!
        ref_txt = (REPO_ROOT / "challenges" / "ML225" / "v1" / "examples" / "reference_ML225-1.sbean").read_text(encoding="utf-8")
        tampered_lines = []
        for line in ref_txt.splitlines():
            if line.strip().startswith("selected ["):
                tampered_lines.append("    selected [];")
            else:
                tampered_lines.append(line)
        rec2 = _replay_text("\n".join(tampered_lines) + "\n")
        self._assert_lean_rejected(rec2, "Expected unselected token rejection")

    def test_exhaustive_merge_table_tampered_rejected_by_lean(self) -> None:
        c = self._load_case("ML226", 0)
        spec = c["spec_data"]
        bv = spec["base_vocab_size"]
        km = spec["max_merges"]

        # 1) Forward-referenced merge rule (0, bv) on step 0 (bv does not exist yet!)
        sbean_fwd = "\n".join([
            "#@sbean version=2",
            "#@kind alg",
            "#@race ML226",
            "#@spec_version 1",
            "#@case ML226-1",
            "#@parent none",
            "alg bad_fwd_ref {",
            f"  exhaustive_merge_table main(base_vocab: {bv}, max_merges: {km}) {{",
            f"    merge(0, {bv});",
            "  }",
            "}",
            "",
        ])
        rec1 = _replay_text(sbean_fwd)
        self._assert_lean_rejected(rec1, "Expected forward-ref merge rejection")

        # 2) Too many merges (km + 1 rules)
        sbean_too_many = "\n".join([
            "#@sbean version=2",
            "#@kind alg",
            "#@race ML226",
            "#@spec_version 1",
            "#@case ML226-1",
            "#@parent none",
            "alg bad_too_many {",
            f"  exhaustive_merge_table main(base_vocab: {bv}, max_merges: {km}) {{",
            *["    merge(0, 1);" for _ in range(km + 1)],
            "  }",
            "}",
            "",
        ])
        rec2 = _replay_text(sbean_too_many)
        self._assert_lean_rejected(rec2, "Expected max_merges overflow rejection")

    def test_submodular_coreset_tampered_rejected_by_lean(self) -> None:
        c = self._load_case("ML227", 0)
        spec = c["spec_data"]
        N = spec["num_items"]
        K = spec["max_select"]

        # 1) Duplicate element in selected
        sbean_dup = "\n".join([
            "#@sbean version=2",
            "#@kind alg",
            "#@race ML227",
            "#@spec_version 1",
            "#@case ML227-1",
            "#@parent none",
            "alg bad_dup {",
            f"  submodular_coreset main(items: {N}, max_select: {K}) {{",
            "    selected [0, 0, 1, 2];",
            "  }",
            "}",
            "",
        ])
        rec1 = _replay_text(sbean_dup)
        self._assert_lean_rejected(rec1, "Expected duplicate item rejection")

        # 2) Violated domain quota: pick only items from domain 0 (violates min_quota=1 for domains 1,2)
        dom0_items = [i for i, d in enumerate(spec["item_domain"]) if d == 0][:2]
        sbean_quota = "\n".join([
            "#@sbean version=2",
            "#@kind alg",
            "#@race ML227",
            "#@spec_version 1",
            "#@case ML227-1",
            "#@parent none",
            "alg bad_quota {",
            f"  submodular_coreset main(items: {N}, max_select: {K}) {{",
            f"    selected [{', '.join(str(x) for x in dom0_items)}];",
            "  }",
            "}",
            "",
        ])
        rec2 = _replay_text(sbean_quota)
        self._assert_lean_rejected(rec2, "Expected domain quota violation rejection")


if __name__ == "__main__":
    unittest.main()
