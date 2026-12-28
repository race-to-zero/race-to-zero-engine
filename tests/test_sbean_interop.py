# SPDX-License-Identifier: Apache-2.0
"""Interoperability tests for checkers.bean.convert and `rtz convert` CLI.

Designed to pass under BOTH:
- `/home/hilbert/miniconda3/envs/racetozero/bin/python3` (has `bean-lang==0.5.3`)
- `/usr/bin/python3` (pure-stdlib CI without `bean-lang`)
"""

from __future__ import annotations

import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from checkers.bean.convert import (
    convert_format,
    extract_gbean_stages,
    reconstruct_cbean_from_stages,
)
from checkers.bean.sbean import SAMPLE_SBEAN_BEAN, SAMPLE_SBEAN_CBEAN, canonical_sbean_sha256

REPO_ROOT = Path(__file__).resolve().parent.parent
M03_48 = REPO_ROOT / "challenges" / "M03" / "v1" / "examples" / "candidate_48ops.sbean"
HAS_BEAN_LANG = importlib.util.find_spec("bean_gbean_v2") is not None


class TestSBeanInterop(unittest.TestCase):
    def test_sbean_to_bean_roundtrip_preserves_metadata(self) -> None:
        src = SAMPLE_SBEAN_BEAN.replace("#@parent none", "#@parent entry_001", 1)
        rep1 = convert_format(src, "sbean", "bean")
        self.assertEqual(rep1.status, "ok")
        self.assertTrue(rep1.representation_equal)
        self.assertIsNone(rep1.semantic_equivalent)  # never assumed True without reverify!
        self.assertTrue(rep1.requires_reverification)
        self.assertTrue(rep1.metadata_preserved)
        self.assertTrue(rep1.dtype_preserved)
        self.assertTrue(rep1.shape_preserved)
        self.assertIsNotNone(rep1.output_text)

        rep2 = convert_format(rep1.output_text or "", "bean", "sbean")
        self.assertEqual(rep2.status, "ok")
        self.assertTrue(rep2.metadata_preserved)
        self.assertEqual(canonical_sbean_sha256(rep2.output_text or ""), canonical_sbean_sha256(src))

    def test_sbean_cbean_roundtrip_and_stage_extraction_reconstruction(self) -> None:
        rep_out = convert_format(SAMPLE_SBEAN_CBEAN, "sbean", "cbean")
        self.assertEqual(rep_out.status, "ok")
        self.assertTrue(rep_out.metadata_preserved)
        self.assertTrue(rep_out.requires_reverification)
        self.assertIsNone(rep_out.semantic_equivalent)

        rep_back = convert_format(rep_out.output_text or "", "cbean", "sbean")
        self.assertEqual(rep_back.status, "ok")
        self.assertEqual(
            canonical_sbean_sha256(rep_back.output_text or ""),
            canonical_sbean_sha256(SAMPLE_SBEAN_CBEAN),
        )

        # Extract BOTH fwd and bwd gbean_v2 stages safely.
        stages = extract_gbean_stages(SAMPLE_SBEAN_CBEAN)
        self.assertEqual(set(stages.keys()), {"fwd_copy", "bwd_copy"})
        self.assertEqual(stages["fwd_copy"]["dag"], "fwd_dag")
        self.assertEqual(stages["bwd_copy"]["dag"], "bwd_dag")

        # Reconstruct cleanly from stage updates (and reject extern/unknown stage).
        rebuilt = reconstruct_cbean_from_stages(
            SAMPLE_SBEAN_CBEAN, {"bwd_copy": stages["bwd_copy"]["gbean_v2_text"]}
        )
        self.assertEqual(rebuilt.status, "ok")
        self.assertIsNotNone(rebuilt.output_text)
        bad_stage = reconstruct_cbean_from_stages(SAMPLE_SBEAN_CBEAN, {"missing": "version 2\n"})
        self.assertEqual(bad_stage.status, "rejected")
        bad_inject = reconstruct_cbean_from_stages(SAMPLE_SBEAN_CBEAN, {"fwd_copy": "extern evil()"})
        self.assertEqual(bad_inject.status, "rejected")

    def test_rejects_unsafe_inputs_and_missing_race(self) -> None:
        unsafe = SAMPLE_SBEAN_BEAN.replace("let x0 = x[p, 0]", "oracle hack()\n    let x0 = x[p, 0]")
        rep = convert_format(unsafe, "sbean", "bean")
        self.assertEqual(rep.status, "rejected")
        self.assertIsNone(rep.output_text)

        raw_bean = "\n".join(ln for ln in SAMPLE_SBEAN_BEAN.splitlines() if not ln.startswith("#@")) + "\n"
        no_race = convert_format(raw_bean, "bean", "sbean")
        self.assertEqual(no_race.status, "rejected")

        wrong_kind = convert_format(SAMPLE_SBEAN_CBEAN, "sbean", "bean")
        self.assertEqual(wrong_kind.status, "unsupported")

    def test_convert_rejects_null_bool_as_int_non_bool_and_duplicate_meta(self) -> None:
        raw_bean = "\n".join(ln for ln in SAMPLE_SBEAN_BEAN.splitlines() if not ln.startswith("#@")) + "\n"
        # bool-as-int and explicit null / string spec_version and non-bool reverify
        self.assertEqual(convert_format(raw_bean, "bean", "sbean", race="M03", spec_version=True).status, "rejected")  # type: ignore[arg-type]
        self.assertEqual(convert_format(raw_bean, "bean", "sbean", race="M03", spec_version=None).status, "rejected")  # type: ignore[arg-type]
        self.assertEqual(convert_format(raw_bean, "bean", "sbean", race="M03", spec_version=0).status, "rejected")
        self.assertEqual(convert_format(raw_bean, "bean", "sbean", race="M03", reverify="false").status, "rejected")  # type: ignore[arg-type]
        self.assertEqual(convert_format(raw_bean, "bean", "sbean", race="M03", reverify=None).status, "rejected")  # type: ignore[arg-type]
        self.assertEqual(convert_format(raw_bean, "bean", "sbean", metadata={"race": "M03", "spec_version": True}).status, "rejected")
        self.assertEqual(convert_format(raw_bean, "bean", "sbean", metadata={"race": "M03", "spec_version": None}).status, "rejected")
        self.assertEqual(convert_format(raw_bean, "bean", "sbean", metadata={"race": "M03", "unknown": 1}).status, "rejected")

        # Duplicate rtz_sbean_meta comment lines must fail closed instead of taking only the first.
        meta_line = '// rtz_sbean_meta: {"kind":"bean","parent":null,"race":"M03","spec_version":1,"version":1}\n'
        dup_meta_bean = meta_line + meta_line + raw_bean
        self.assertEqual(convert_format(dup_meta_bean, "bean", "sbean").status, "rejected")

        # Embedded meta with bool-as-int version or null race must fail closed.
        bad_ver = '// rtz_sbean_meta: {"kind":"bean","parent":null,"race":"M03","spec_version":1,"version":true}\n' + raw_bean
        self.assertEqual(convert_format(bad_ver, "bean", "sbean").status, "rejected")
        null_race = '// rtz_sbean_meta: {"kind":"bean","parent":null,"race":null,"spec_version":1,"version":1}\n' + raw_bean
        self.assertEqual(convert_format(null_race, "bean", "sbean").status, "rejected")

        # reconstruct_cbean_from_stages rejects non-string stage update / bool spec_version / non-bool reverify.
        self.assertEqual(reconstruct_cbean_from_stages(SAMPLE_SBEAN_CBEAN, {"fwd_copy": None}).status, "rejected")  # type: ignore[dict-item]
        self.assertEqual(reconstruct_cbean_from_stages(SAMPLE_SBEAN_CBEAN, {"fwd_copy": "version 2\n"}, spec_version=True).status, "rejected")  # type: ignore[arg-type]
        self.assertEqual(reconstruct_cbean_from_stages(SAMPLE_SBEAN_CBEAN, {"fwd_copy": "version 2\n"}, reverify="true").status, "rejected")  # type: ignore[arg-type]

    def test_gbean_conversion_honest_with_or_without_bean_lang(self) -> None:
        src = M03_48.read_text(encoding="utf-8")
        rep_to_g = convert_format(src, "sbean", "gbean")
        if not HAS_BEAN_LANG:
            self.assertEqual(rep_to_g.status, "unavailable")
            self.assertIsNone(rep_to_g.output_text)
            self.assertTrue(rep_to_g.requires_reverification)
            return

        # With bean-lang==0.5.3 installed: verify real f32-cast bug is detected & reported!
        self.assertEqual(rep_to_g.status, "lossy")
        self.assertFalse(rep_to_g.dtype_preserved)
        self.assertFalse(rep_to_g.representation_equal)
        self.assertFalse(rep_to_g.metadata_preserved)
        self.assertTrue(any("cast_f32" in r or "float" in r for r in rep_to_g.lossy_reasons))
        self.assertIsNotNone(rep_to_g.output_text)

        # Decode back to .sbean with --reverify: must flag lossy AND fail M03 semantic check!
        rep_back = convert_format(rep_to_g.output_text or "", "gbean", "sbean", race="M03", reverify=True)
        self.assertEqual(rep_back.status, "lossy")
        self.assertFalse(rep_back.dtype_preserved)
        self.assertFalse(rep_back.semantic_equivalent)
        self.assertIsNotNone(rep_back.reverification_result)
        self.assertEqual(rep_back.reverification_result["status"], "failed")  # type: ignore[index]

    def test_rtz_convert_cli(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            in_file = Path(tmp) / "m03.sbean"
            out_bean = Path(tmp) / "m03.bean"
            out_sbean = Path(tmp) / "m03_rt.sbean"
            in_file.write_text(M03_48.read_text(encoding="utf-8"), encoding="utf-8")

            p1 = subprocess.run(
                [
                    sys.executable, "-m", "transparency.cli", "convert",
                    "--from", "sbean", "--to", "bean",
                    "--input", str(in_file), "--output", str(out_bean), "--json",
                ],
                cwd=REPO_ROOT, capture_output=True, text=True, check=False,
            )
            self.assertEqual(p1.returncode, 0, p1.stdout + p1.stderr)
            d1 = json.loads(p1.stdout)
            self.assertEqual(d1["status"], "ok")
            self.assertTrue(d1["requires_reverification"])
            self.assertIsNone(d1["semantic_equivalent"])
            self.assertTrue(out_bean.is_file())

            p2 = subprocess.run(
                [
                    sys.executable, "-m", "transparency.cli", "convert",
                    "--from", "bean", "--to", "sbean",
                    "--input", str(out_bean), "--output", str(out_sbean), "--json",
                ],
                cwd=REPO_ROOT, capture_output=True, text=True, check=False,
            )
            self.assertEqual(p2.returncode, 0, p2.stdout + p2.stderr)
            self.assertEqual(
                canonical_sbean_sha256(out_sbean.read_text(encoding="utf-8")),
                canonical_sbean_sha256(in_file.read_text(encoding="utf-8")),
            )

            # Extract stages via CLI on SAMPLE_SBEAN_CBEAN.
            c_file = Path(tmp) / "cap.sbean"
            c_file.write_text(SAMPLE_SBEAN_CBEAN, encoding="utf-8")
            p3 = subprocess.run(
                [
                    sys.executable, "-m", "transparency.cli", "convert",
                    "--from", "sbean", "--to", "gbean",
                    "--input", str(c_file), "--extract-stages", "--json",
                ],
                cwd=REPO_ROOT, capture_output=True, text=True, check=False,
            )
            self.assertEqual(p3.returncode, 0, p3.stdout + p3.stderr)
            d3 = json.loads(p3.stdout)
            self.assertEqual(set(d3["stages"].keys()), {"fwd_copy", "bwd_copy"})


if __name__ == "__main__":
    unittest.main()
