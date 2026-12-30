# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Wave D pure core Lean 4.14.0 lower-bound module tests (60 optimal cases).

Verifies:
1. Static purity of all 4 new Lean 4.14.0 lower-bound modules:
   - `RaceToZero.Families.ExactTilingLowerBound`
   - `RaceToZero.Families.FusionRematLowerBound`
   - `RaceToZero.Families.BitwiseDegreeLowerBound`
   - `RaceToZero.Families.CommPortLowerBound`
   Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero Mathlib,
   zero `unsafe` / `implemented_by` / `extern`.
2. Real Lean 4.14.0 type-checking and `#print axioms` verification via
   `lake env lean --stdin` (no `lake build` lock contention), confirming every
   exported theorem depends strictly on a subset of
   `{"propext", "Classical.choice", "Quot.sound"}`.
3. Concrete Lean 4.14.0 kernel evaluation checks on representative cases from
   each family (explicit/lower_band tiling, bucket packing, multi-hop
   `FusionRematDAG` mandatory IO cert + negative rejection, GF(2) ANF degree on
   `C05-1` and 3-input AND, and `CommPortLowerBound` on `P02-1`, `P03-1`,
   `ML085-1`, and weighted `ML032-1`).
4. Full 60-case audit against `challenges/*/v1/cases.json` and (when fetched)
   live `origin/competition-data` incumbents in `snapshots/public/snapshot.json`:
   - 15 `ExactTilingSchedule` mask-cover cases (`A03`, `A04`, `A06`, `S04`, `ML024`)
   - 12 `ExactTilingSchedule` bucket-packing cases (`P05`, `V07`, `V08`, `ML081`)
   - 15 `FusionRematDAG` mandatory-IO cases (`ML031`, `ML051`, `ML053`, `ML065`, `ML066`)
   - 6 `BitwiseCircuit` nonlinear ANF-degree cases (`C05`, `Q05`)
   - 12 `CommunicationSchedule` port-bound cases (`P02`, `P03`, `ML085`, `ML032`)
"""

from __future__ import annotations

import json
import math
import os
import pathlib
import re
import subprocess
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "checkers" / "lean"
FAMILIES_DIR = LEAN_DIR / "RaceToZero" / "Families"
sys.path.insert(0, str(LEAN_DIR))

import check_axioms  # type: ignore[import-not-found]

MODULES: dict[str, tuple[pathlib.Path, list[str]]] = {
    "ExactTilingLowerBound": (
        FAMILIES_DIR / "ExactTilingLowerBound.lean",
        [
            "RaceToZero.Families.ExactTilingLowerBound.exactTiling_cost_ge_activeCells",
            "RaceToZero.Families.ExactTilingLowerBound.exactTiling_explicit_cost_ge_activeCells",
            "RaceToZero.Families.ExactTilingLowerBound.exactTiling_lowerBand_cost_ge_activeCells",
            "RaceToZero.Families.ExactTilingLowerBound.bucketPacking_cost_ge_minHeightAligned",
        ],
    ),
    "FusionRematLowerBound": (
        FAMILIES_DIR / "FusionRematLowerBound.lean",
        [
            "RaceToZero.Families.FusionRematLowerBound.fusionRemat_cost_ge_mandatoryIO",
            "RaceToZero.Families.FusionRematLowerBound.checkMandatoryIOCert_sound",
        ],
    ),
    "BitwiseDegreeLowerBound": (
        FAMILIES_DIR / "BitwiseDegreeLowerBound.lean",
        [
            "RaceToZero.Families.BitwiseDegreeLowerBound.bitwiseCircuit_nonlinear_ge_anfDegree_sub_one",
            "RaceToZero.Families.BitwiseDegreeLowerBound.bitwiseCircuit_nonlinear_ge_maxAnfDegree_sub_one",
        ],
    ),
    "CommPortLowerBound": (
        FAMILIES_DIR / "CommPortLowerBound.lean",
        [
            "RaceToZero.Families.CommPortLowerBound.commSchedule_cost_ge_portLowerBound",
        ],
    ),
}

FORBIDDEN_CODE_PATTERNS: tuple[tuple[str, str], ...] = (
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\baxiom\b", "axiom"),
    (r"\bnative_decide\b", "native_decide"),
    (r"\bunsafe\b", "unsafe"),
    (r"@\[implemented_by", "implemented_by"),
    (r"@\[extern", "extern"),
    (r"\bimport\s+Mathlib", "Mathlib import"),
)

EXACT_TILING_FAMILIES = ("A03", "A04", "A06", "S04", "ML024")
BUCKET_PACKING_FAMILIES = ("P05", "V07", "V08", "ML081")
FUSION_REMAT_FAMILIES = ("ML031", "ML051", "ML053", "ML065", "ML066")
BITWISE_DEGREE_FAMILIES = ("C05", "Q05")
COMM_PORT_FAMILIES = ("P02", "P03", "ML085", "ML032")


def _lean_env() -> dict[str, str]:
    env = dict(os.environ)
    elan_bin = str(pathlib.Path.home() / ".elan" / "bin")
    if elan_bin not in env.get("PATH", ""):
        env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    return env


def _strip_lean_comments(src: str) -> str:
    """Strip Lean `-- ...` line comments and nested `/- ... -/` block comments."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src.startswith("--", i):
            nl = src.find("\n", i)
            if nl == -1:
                break
            out.append("\n")
            i = nl + 1
        elif src.startswith("/-", i):
            depth += 1
            i += 2
        elif depth > 0 and src.startswith("-/", i):
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(src[i])
            elif src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def _run_lean_stdin(source: str, timeout: int = 120) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=LEAN_DIR,
        env=_lean_env(),
        input=source,
        text=True,
        capture_output=True,
        timeout=timeout,
    )


def _load_cases(family_id: str) -> list[dict]:
    path = REPO_ROOT / "challenges" / family_id / "v1" / "cases.json"
    return json.loads(path.read_text(encoding="utf-8"))["cases"]


def _load_live_incumbents() -> dict[str, int] | None:
    check = subprocess.run(
        ["git", "show", "origin/competition-data:snapshots/public/snapshot.json"],
        cwd=REPO_ROOT,
        text=True,
        capture_output=True,
    )
    if check.returncode != 0:
        return None
    snap = json.loads(check.stdout)
    out: dict[str, int] = {}

    def walk(obj: object) -> None:
        if isinstance(obj, dict):
            cid = obj.get("case_id")
            if isinstance(cid, str):
                for key in ("incumbent_cost", "best_cost", "current_cost"):
                    val = obj.get(key)
                    if isinstance(val, int) and not isinstance(val, bool):
                        out[cid] = val
                        break
            for v in obj.values():
                walk(v)
        elif isinstance(obj, list):
            for v in obj:
                walk(v)

    walk(snap)
    return out


def _active_cells(sd: dict) -> int:
    mode = sd.get("mask_mode", "explicit")
    rows, cols = sd["rows"], sd["cols"]
    if mode == "explicit":
        mat = sd["mask"]
        return sum(1 for r in range(rows) for c in range(cols) if mat[r][c])
    if mode == "lower_band":
        bw = sd["band_width"]
        return sum(1 for r in range(rows) for c in range(cols) if c <= r and r - c < bw)
    raise AssertionError(f"Unsupported mask_mode: {mode!r}")


def _bucket_aligned_lb(sd: dict) -> tuple[int, int, bool]:
    allowed = sd["allowed_heights"]
    min_h = min(allowed)
    div_ok = min_h > 0 and all(h % min_h == 0 for h in allowed)
    lb = sum(math.ceil(cnt / min_h) * min_h for cnt in sd["expected_counts"])
    return lb, min_h, div_ok


def _fusion_mandatory_io_lb(sd: dict) -> tuple[int, bool]:
    by_id = {n["id"]: n for n in sd["nodes"]}
    input_has_deps = any(n["is_input"] and bool(n["deps"]) for n in sd["nodes"])
    # Exact TransReq traversal: stop at input nodes.
    seen: set[int] = set()
    stack = [n["id"] for n in sd["nodes"] if n["is_output"]]
    while stack:
        u = stack.pop()
        if u in seen:
            continue
        seen.add(u)
        node = by_id[u]
        if not node["is_input"]:
            for dep in node["deps"]:
                stack.append(dep)
    req_in = sum(by_id[u]["size"] for u in seen if by_id[u]["is_input"])
    req_out = sum(n["size"] for n in sd["nodes"] if n["is_output"])
    lb = sd["load_unit_cost"] * req_in + sd["store_unit_cost"] * req_out
    return lb, input_has_deps


def _anf_degree(truth_table: list[int | bool]) -> int:
    a = [1 if x else 0 for x in truth_table]
    n = len(a).bit_length() - 1
    assert 1 << n == len(a), f"truth table length must be power of 2, got {len(a)}"
    for i in range(n):
        bit = 1 << i
        for m in range(len(a)):
            if m & bit:
                a[m] ^= a[m ^ bit]
    return max((m.bit_count() for m, coeff in enumerate(a) if coeff), default=0)


def _comm_port_lb(sd: dict) -> tuple[int, int, int, int, int, int]:
    nr, nc = sd["num_ranks"], sd["num_chunks"]
    init, tgt = sd["init_masks"], sd["target_masks"]
    min_ec = min(e[2] for e in sd["edges"])
    in_needs = [
        sum(1 for ch in range(nc) if tgt[r][ch] != 0 and init[r][ch] != tgt[r][ch])
        for r in range(nr)
    ]
    out_needs = []
    for r in range(nr):
        cnt = 0
        for ch in range(nc):
            excl = any(
                ((init[r][ch] >> k) & 1)
                and all((r2 == r) or not ((init[r2][ch] >> k) & 1) for r2 in range(nr))
                and any((t != r) and tgt[t][ch] != 0 and ((tgt[t][ch] >> k) & 1) for t in range(nr))
                for k in range(nr)
            )
            if excl:
                cnt += 1
        out_needs.append(cnt)
    tot = max(sum(in_needs), sum(out_needs))
    mx = max(max(in_needs), max(out_needs))
    pl = sd["port_limit"]
    rounds_lb = math.ceil(mx / pl) if (pl > 0 and mx > 0) else 0
    lb = min_ec * tot + sd["alpha"] * rounds_lb
    return lb, min_ec, sum(in_needs), sum(out_needs), max(in_needs), max(out_needs)


class WaveDLowerBoundsTest(unittest.TestCase):
    def test_01_static_purity_no_forbidden_constructs(self) -> None:
        for name, (path, theorems) in MODULES.items():
            with self.subTest(module=name):
                self.assertTrue(path.is_file(), f"Missing Lean module: {path}")
                raw = path.read_text(encoding="utf-8")
                self.assertIn("SPDX-License-Identifier: Apache-2.0", raw)
                code = _strip_lean_comments(raw)
                for pattern, label in FORBIDDEN_CODE_PATTERNS:
                    self.assertIsNone(
                        re.search(pattern, code),
                        f"{name} contains forbidden construct {label!r}",
                    )
                for thm in theorems:
                    short = thm.rsplit(".", 1)[-1]
                    self.assertRegex(
                        code,
                        rf"\btheorem\s+{re.escape(short)}\b",
                        f"{name} missing theorem {short}",
                    )

    def test_02_lean_kernel_typecheck_and_axioms(self) -> None:
        for name, (path, theorems) in MODULES.items():
            with self.subTest(module=name):
                src = path.read_text(encoding="utf-8")
                prints = "\n".join(f"#print axioms {t}" for t in theorems)
                res = _run_lean_stdin(f"{src}\n\n{prints}\n")
                self.assertEqual(
                    res.returncode,
                    0,
                    f"{name} failed Lean 4.14.0 check:\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}",
                )
                combined = res.stdout + "\n" + res.stderr
                parsed: dict[str, frozenset[str]] = {}
                for m1 in re.finditer(
                    r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]",
                    combined,
                    re.DOTALL,
                ):
                    ax = frozenset(a.strip() for a in m1.group(2).split(",") if a.strip())
                    parsed[m1.group(1)] = ax
                for m2 in re.finditer(
                    r"'([^']+)'\s+does not depend on any axioms",
                    combined,
                ):
                    parsed[m2.group(1)] = frozenset()
                for thm in theorems:
                    self.assertIn(thm, parsed, f"Missing #print axioms line for {thm}\n{combined}")
                    extra = parsed[thm] - check_axioms.ALLOWED_AXIOMS
                    self.assertEqual(
                        extra,
                        frozenset(),
                        f"{thm} uses forbidden axioms {sorted(extra)}",
                    )

    def test_03_lean_kernel_concrete_exercises(self) -> None:
        # 1. ExactTilingLowerBound: A03-1 explicit, A06-1 lower_band, P05-1 & ML081-1 buckets
        a03_1 = _load_cases("A03")[0]["spec_data"]
        a03_mat = "[" + ", ".join(
            "[" + ", ".join("true" if v else "false" for v in row) + "]"
            for row in a03_1["mask"]
        ) + "]"
        exact_src = (FAMILIES_DIR / "ExactTilingLowerBound.lean").read_text(encoding="utf-8") + f"""
namespace WaveDTest
open RaceToZero.Families.ExactTilingLowerBound
theorem test_a03_1_active : activeCells 8 8 (explicitMask {a03_mat}) = 26 := by decide
theorem test_a06_1_active : activeCells 8 8 (lowerBandMask 4) = 26 := by decide
theorem test_p05_1_aligned : minHeightAlignedSum 2 [29, 5, 17, 11] = 66 := by decide
theorem test_ml081_1_aligned : minHeightAlignedSum 4 [3, 19, 0, 52, 7, 34] = 120 := by decide
end WaveDTest
"""
        r1 = _run_lean_stdin(exact_src)
        self.assertEqual(r1.returncode, 0, f"ExactTiling concrete test failed:\n{r1.stdout}\n{r1.stderr}")

        # 2. FusionRematLowerBound: valid 2-hop witness cert accepted, bogus witness rejected
        fusion_src = (FAMILIES_DIR / "FusionRematLowerBound.lean").read_text(encoding="utf-8") + """
namespace WaveDTest
open RaceToZero.Families.FusionRematDAG
open RaceToZero.Families.FusionRematLowerBound
def twoHopSpec : FusionDAGSpec := {
  numNodes := 4
  capacity := 10
  allowRecompute := true
  maxInstrs := 32
  loadUnitCost := 2
  storeUnitCost := 3
  nodes := [
    { id := 0, deps := [], size := 4, recomputeCost := 0, isInput := true, isOutput := false },
    { id := 1, deps := [0], size := 3, recomputeCost := 1, isInput := false, isOutput := false },
    { id := 2, deps := [1], size := 5, recomputeCost := 1, isInput := false, isOutput := true },
    { id := 3, deps := [], size := 9, recomputeCost := 0, isInput := true, isOutput := false }
  ]
}
-- Input 0 reaches output 2 via intermediate 1; dead input 3 is excluded.
theorem test_two_hop_ok : checkMandatoryIOCert twoHopSpec [(0, [1, 2])] [2] (2 * 4 + 3 * 5) = true := by decide
theorem test_dead_input_rejected : checkMandatoryIOCert twoHopSpec [(3, [2])] [2] 1 = false := by decide
theorem test_too_high_lb_rejected : checkMandatoryIOCert twoHopSpec [(0, [1, 2])] [2] 24 = false := by decide
end WaveDTest
"""
        r2 = _run_lean_stdin(fusion_src)
        self.assertEqual(r2.returncode, 0, f"FusionRemat concrete test failed:\n{r2.stdout}\n{r2.stderr}")

        # 3. BitwiseDegreeLowerBound: 3-input AND (deg 3 -> LB 2) and C05-1 (max deg 4 -> LB 3)
        c05_1 = _load_cases("C05")[0]["spec_data"]
        c05_tt_lit = "[" + ", ".join(
            "[" + ", ".join("true" if v else "false" for v in tt) + "]"
            for tt in c05_1["target_truth_tables"]
        ) + "]"
        bit_src = (FAMILIES_DIR / "BitwiseDegreeLowerBound.lean").read_text(encoding="utf-8") + f"""
namespace WaveDTest
open RaceToZero.Families.BitwiseDegreeLowerBound
theorem test_and3_deg : anfDegree 3 [false, false, false, false, false, false, false, true] = 3 := by decide
theorem test_c05_1_max_deg : maxAnfDegree 4 {c05_tt_lit} = 4 := by decide
end WaveDTest
"""
        r3 = _run_lean_stdin(bit_src)
        self.assertEqual(r3.returncode, 0, f"BitwiseDegree concrete test failed:\n{r3.stdout}\n{r3.stderr}")

        # 4. CommPortLowerBound: P02-1, P03-1, ML085-1 (minEdgeCost=1) and ML032-1 (minEdgeCost=2)
        def _comm_spec_lit(sd: dict) -> str:
            edges = "[" + ", ".join(f"CommEdge.mk {u} {v} {w}" for u, v, w in sd["edges"]) + "]"
            init_m = "[" + ", ".join("[" + ", ".join(str(x) for x in row) + "]" for row in sd["init_masks"]) + "]"
            tgt_m = "[" + ", ".join("[" + ", ".join(str(x) for x in row) + "]" for row in sd["target_masks"]) + "]"
            return (
                "{ numRanks := " + str(sd["num_ranks"])
                + ", numChunks := " + str(sd["num_chunks"])
                + ", edges := " + edges
                + ", portLimit := " + str(sd["port_limit"])
                + ", maxRounds := " + str(sd["max_rounds"])
                + ", maxTransfers := " + str(sd["max_transfers"])
                + ", alpha := " + str(sd["alpha"])
                + ", initMasks := " + init_m
                + ", targetMasks := " + tgt_m + " }"
            )

        comm_src = (FAMILIES_DIR / "CommPortLowerBound.lean").read_text(encoding="utf-8") + f"""
namespace WaveDTest
open RaceToZero.Families.CommunicationSchedule
open RaceToZero.Families.CommPortLowerBound
theorem test_p02_1 : portLowerBound {_comm_spec_lit(_load_cases('P02')[0]['spec_data'])} 1 = 48 := by decide
theorem test_p03_1 : portLowerBound {_comm_spec_lit(_load_cases('P03')[0]['spec_data'])} 1 = 48 := by decide
theorem test_ml085_1 : portLowerBound {_comm_spec_lit(_load_cases('ML085')[0]['spec_data'])} 1 = 51 := by decide
theorem test_ml032_1 : portLowerBound {_comm_spec_lit(_load_cases('ML032')[0]['spec_data'])} 2 = 48 := by decide
end WaveDTest
"""
        r4 = _run_lean_stdin(comm_src)
        self.assertEqual(r4.returncode, 0, f"CommPort concrete test failed:\n{r4.stdout}\n{r4.stderr}")

    def test_04_all_60_cases_match_lower_bounds_and_incumbents(self) -> None:
        incumbents = _load_live_incumbents()
        checked = 0

        # 1. Exact Tiling mask cover (15 cases)
        for fid in EXACT_TILING_FAMILIES:
            for c in _load_cases(fid):
                cid = c["case_id"]
                lb = _active_cells(c["spec_data"])
                with self.subTest(case_id=cid):
                    self.assertLessEqual(lb, c["reference_cost"])
                    if incumbents is not None:
                        self.assertEqual(lb, incumbents[cid], f"{cid}: lb={lb} != incumbent={incumbents[cid]}")
                checked += 1

        # 2. Exact Tiling bucket packing (12 cases)
        for fid in BUCKET_PACKING_FAMILIES:
            for c in _load_cases(fid):
                cid = c["case_id"]
                lb, min_h, div_ok = _bucket_aligned_lb(c["spec_data"])
                with self.subTest(case_id=cid):
                    self.assertTrue(div_ok, f"{cid}: min_h={min_h} does not divide all allowed_heights")
                    self.assertLessEqual(lb, c["reference_cost"])
                    if incumbents is not None:
                        self.assertEqual(lb, incumbents[cid], f"{cid}: lb={lb} != incumbent={incumbents[cid]}")
                checked += 1

        # 3. FusionRematDAG mandatory transitive IO (15 cases)
        for fid in FUSION_REMAT_FAMILIES:
            for c in _load_cases(fid):
                cid = c["case_id"]
                lb, input_has_deps = _fusion_mandatory_io_lb(c["spec_data"])
                with self.subTest(case_id=cid):
                    self.assertFalse(input_has_deps, f"{cid}: unexpected input node with non-empty deps")
                    self.assertLessEqual(lb, c["reference_cost"])
                    if incumbents is not None:
                        self.assertEqual(lb, incumbents[cid], f"{cid}: lb={lb} != incumbent={incumbents[cid]}")
                checked += 1

        # 4. BitwiseCircuit nonlinear ANF degree (6 cases)
        for fid in BITWISE_DEGREE_FAMILIES:
            for c in _load_cases(fid):
                cid = c["case_id"]
                sd = c["spec_data"]
                self.assertEqual(sd["cost_mode"], "nonlinear")
                lb = max(0, max(_anf_degree(tt) for tt in sd["target_truth_tables"]) - 1)
                with self.subTest(case_id=cid):
                    self.assertLessEqual(lb, c["reference_cost"])
                    if incumbents is not None:
                        self.assertEqual(lb, incumbents[cid], f"{cid}: lb={lb} != incumbent={incumbents[cid]}")
                checked += 1

        # 5. CommunicationSchedule port & transfer bound (12 cases, incl. weighted ML032)
        for fid in COMM_PORT_FAMILIES:
            for c in _load_cases(fid):
                cid = c["case_id"]
                lb, min_ec, _, _, _, _ = _comm_port_lb(c["spec_data"])
                with self.subTest(case_id=cid):
                    if fid == "ML032":
                        self.assertEqual(min_ec, 2)
                    self.assertLessEqual(lb, c["reference_cost"])
                    if incumbents is not None:
                        self.assertEqual(lb, incumbents[cid], f"{cid}: lb={lb} != incumbent={incumbents[cid]}")
                checked += 1

        self.assertEqual(checked, 60)


if __name__ == "__main__":
    unittest.main()
