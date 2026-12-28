#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Genuine 16-step CPU-only end-to-end Race to Zero rehearsal (§12).

Zero GPU, CUDA, ROCm, paid cloud, central server, or network calls.
All Lean 4.14.0 proofs are replayed live — zero synthetic proof success.

Primary clean non-`gm` challenge:
  - `N03` (`demo-spmv`): `21 -> 18 -> 15 -> 12` reads (42.8571% fewer reads).
Isolated dev-only demonstration (NOT activated, licence-held):
  - `M03` (`challenges/M03/v1/`): `80 -> 48` operations (40.0% fewer operations).

Usage:
  CUDA_VISIBLE_DEVICES="" PATH="$HOME/.elan/bin:$PATH" python3 -m tools.cpu_e2e_rehearsal [--json]
"""

from __future__ import annotations

import argparse
import copy
from datetime import datetime, timezone
import functools
import hashlib
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
WEBSITE_ROOT = REPO_ROOT.parent / "race-to-zero.github.io"
WEBSITE_DIST = WEBSITE_ROOT / "dist"
WEBSITE_PUBLIC = WEBSITE_ROOT / "public"
SNAPSHOT_PUBLIC = REPO_ROOT / "snapshots" / "public" / "snapshot.json"
CANONICAL_JOIN_TXT = REPO_ROOT / "security" / "helpers" / "join.txt"

CHECK_AXIOMS_SCRIPT = REPO_ROOT / "checkers" / "lean" / "check_axioms.py"
M03_BASELINE_SBEAN = REPO_ROOT / "challenges" / "M03" / "v1" / "baseline.sbean"
M03_CANDIDATE_SBEAN = REPO_ROOT / "challenges" / "M03" / "v1" / "examples" / "candidate_48ops.sbean"
PROBLEMS_REGISTRY = REPO_ROOT / "challenges" / "registry" / "problems.json"

FORBIDDEN_GPU_MODULE_PREFIXES: tuple[str, ...] = (
    "torch",
    "cuda",
    "cupy",
    "triton",
    "rocm",
    "jax",
    "tensorflow",
    "pycuda",
    "nvml",
)


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _canonical_json(obj: Any) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False)


def _cpu_env() -> dict[str, str]:
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = ""
    env["ROCR_VISIBLE_DEVICES"] = ""
    env["HIP_VISIBLE_DEVICES"] = ""
    return env


def _find_lean_binary() -> str | None:
    found = shutil.which("lean")
    if found:
        return found
    cand = Path.home() / ".elan" / "bin" / "lean"
    return str(cand) if cand.is_file() else None


def _loaded_gpu_modules() -> list[str]:
    bad: list[str] = []
    for mod in sorted(sys.modules.keys()):
        low = mod.lower()
        if any(low == pref or low.startswith(pref + ".") for pref in FORBIDDEN_GPU_MODULE_PREFIXES):
            bad.append(mod)
    return bad


def _resolve_onboarding_files() -> dict[str, Any]:
    candidates: list[tuple[str, Path]] = [
        ("site_dist", WEBSITE_DIST / "join.txt"),
        ("site_public", WEBSITE_PUBLIC / "join.txt"),
        ("canonical_helpers", CANONICAL_JOIN_TXT),
    ]
    found = next(((src, p) for src, p in candidates if p.is_file()), None)
    agent_path = WEBSITE_DIST / "agent.txt" if (WEBSITE_DIST / "agent.txt").is_file() else None
    if found is not None:
        source_label, join_path = found
        join_bytes = join_path.read_bytes()
        return {
            "onboarding_source": source_label,
            "join_txt_path": str(join_path),
            "join_txt_sha256": _sha256_bytes(join_bytes),
            "join_txt_preview": join_bytes.decode("utf-8").strip().splitlines()[0],
            "agent_txt_path": str(agent_path) if agent_path is not None else None,
            "agent_txt_sha256": _sha256_bytes(agent_path.read_bytes()) if agent_path is not None else None,
        }

    # Standalone open-algorithm-agents checkout (e.g. CI lean-verification job):
    # derive canonical N03 onboarding text deterministically from repo data.
    source_path = SNAPSHOT_PUBLIC if SNAPSHOT_PUBLIC.is_file() else PROBLEMS_REGISTRY
    raw_obj = json.loads(source_path.read_text(encoding="utf-8"))
    tut = next(
        (t for t in raw_obj.get("tutorials", []) if isinstance(t, dict) and t.get("id") == "demo-spmv"),
        None,
    )
    if tut is None:
        reg_obj = json.loads(PROBLEMS_REGISTRY.read_text(encoding="utf-8"))
        tut = next(t for t in reg_obj["tutorials"] if t["id"] == "demo-spmv")
    rows = tut["block_columns_by_row"]
    row_spec = " ".join(f"{i}={''.join(str(v) for v in row)}" for i, row in enumerate(rows))
    fallback_text = (
        f"Reorder rows 0\u2013{len(rows) - 1} to minimise memory reads.\n"
        f"{row_spec}\n"
        "Read each row left to right. Start empty and keep the 3 most recently used "
        "distinct digits across rows. Count a read when a digit is absent. "
        "Return only the row numbers, each once. No tools.\n"
    )
    fallback_bytes = fallback_text.encode("utf-8")
    return {
        "onboarding_source": "repo_snapshot_fallback",
        "join_txt_path": str(source_path),
        "join_txt_sha256": _sha256_bytes(fallback_bytes),
        "join_txt_preview": fallback_text.strip().splitlines()[0],
        "agent_txt_path": None,
        "agent_txt_sha256": None,
    }


def _summarize_contributors(contributors: list[dict[str, Any]]) -> dict[str, Any]:
    return {
        c["owner_id"]: {
            "owner_handle": c["owner_handle"],
            "total_points": c["total_points"],
            "proved_steps": c["proved_steps"],
            "assists": c["assists"],
            "reproductions": c["reproductions"],
            "confirmed_bugs": c["confirmed_bugs"],
        }
        for c in sorted(contributors, key=lambda x: str(x["owner_id"]))
    }


def _summarize_incumbents(incumbents: dict[tuple[str, int], dict[str, Any]]) -> dict[str, Any]:
    return {
        f"{rid}:v{sv}": {
            "entry_id": inc["entry_id"],
            "work_cost": inc["work_cost"],
            "plan_digest": inc["plan_digest"],
            "savings_pct": inc["savings_pct"],
        }
        for (rid, sv), inc in sorted(incumbents.items())
    }


def _independent_replay_subprocess(plan_payload: dict[str, Any]) -> dict[str, Any]:
    """Step 9: spawn a separate CPU-only Python subprocess that replays Lean 4.14.0."""
    code = (
        "import json, sys\n"
        f"sys.path.insert(0, {str(REPO_ROOT)!r})\n"
        "from checkers import replay\n"
        "raw = sys.stdin.buffer.read()\n"
        "rec = replay.verify_payload_bytes(raw)\n"
        "sys.stdout.write(json.dumps(rec, sort_keys=True))\n"
    )
    proc = subprocess.run(
        [sys.executable, "-c", code],
        input=_canonical_json(plan_payload).encode("utf-8"),
        cwd=REPO_ROOT,
        env=_cpu_env(),
        capture_output=True,
        timeout=120,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"Independent Lean replay subprocess failed (exit {proc.returncode}): "
            f"{proc.stderr.decode('utf-8', errors='replace')}"
        )
    return json.loads(proc.stdout.decode("utf-8"))


def _independent_ledger_subprocess(ledger_path: Path, keyring_path: Path | None) -> dict[str, Any]:
    """Step 15: spawn a fresh subprocess reading the JSONL ledger from disk in production mode."""
    code = (
        "import json, sys\n"
        "from pathlib import Path\n"
        f"sys.path.insert(0, {str(REPO_ROOT)!r})\n"
        "from tools.scoring import assert_replay_invariants, load_events_jsonl, replay_events\n"
        "ledger = Path(sys.argv[1])\n"
        "kr = json.loads(Path(sys.argv[2]).read_text('utf-8')) if len(sys.argv) > 2 else None\n"
        "res = replay_events(load_events_jsonl(ledger), mode='production', verifier_keyring=kr)\n"
        "assert_replay_invariants(res)\n"
        "out = {\n"
        "  'contributors': {\n"
        "    c['owner_id']: {\n"
        "      'owner_handle': c['owner_handle'],\n"
        "      'total_points': c['total_points'],\n"
        "      'proved_steps': c['proved_steps'],\n"
        "      'assists': c['assists'],\n"
        "      'reproductions': c['reproductions'],\n"
        "      'confirmed_bugs': c['confirmed_bugs'],\n"
        "    } for c in sorted(res.contributors, key=lambda x: str(x['owner_id']))\n"
        "  },\n"
        "  'incumbents': {\n"
        "    f'{rid}:v{sv}': {\n"
        "      'entry_id': inc['entry_id'],\n"
        "      'work_cost': inc['work_cost'],\n"
        "      'plan_digest': inc['plan_digest'],\n"
        "      'savings_pct': inc['savings_pct'],\n"
        "    } for (rid, sv), inc in sorted(res.incumbents.items())\n"
        "  },\n"
        "}\n"
        "sys.stdout.write(json.dumps(out, sort_keys=True, separators=(',', ':')))\n"
    )
    argv = [sys.executable, "-c", code, str(ledger_path)]
    if keyring_path is not None:
        argv.append(str(keyring_path))
    proc = subprocess.run(
        argv,
        cwd=REPO_ROOT,
        env=_cpu_env(),
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"Independent ledger replay subprocess failed (exit {proc.returncode}): {proc.stderr}"
        )
    return json.loads(proc.stdout)


def _check_website_dist() -> dict[str, Any]:
    if not WEBSITE_DIST.is_dir():
        if not SNAPSHOT_PUBLIC.is_file():
            return {
                "checked": False,
                "site_dist_checked": False,
                "snapshot_fallback_checked": False,
                "reason": "neither sibling race-to-zero.github.io/dist/ nor snapshots/public/snapshot.json present",
            }
        snap = json.loads(SNAPSHOT_PUBLIC.read_text(encoding="utf-8"))
        fams = {
            f["id"]: f
            for f in snap.get("families", [])
            if isinstance(f, dict) and f.get("id") in ("N03", "M03")
        }
        n03_fam = fams.get("N03", {})
        m03_fam = fams.get("M03", {})
        n03_refs = list(n03_fam.get("reference_ids", []))
        m03_refs = list(m03_fam.get("reference_ids", []))
        return {
            "checked": True,
            "site_dist_checked": False,
            "snapshot_fallback_checked": True,
            "snapshot_path": str(SNAPSHOT_PUBLIC),
            "n03_no_gm_hold": "gm" not in n03_refs,
            "m03_has_gm_hold": "gm" in m03_refs,
            "zero_faster_pct": (
                "% faster" not in json.dumps(n03_fam).lower()
                and "% faster" not in json.dumps(m03_fam).lower()
            ),
        }
    n03_agent = WEBSITE_DIST / "races" / "N03" / "agent.txt"
    m03_agent = WEBSITE_DIST / "races" / "M03" / "agent.txt"
    join_txt = WEBSITE_DIST / "join.txt"
    agent_txt = WEBSITE_DIST / "agent.txt"
    checks: dict[str, Any] = {
        "checked": True,
        "site_dist_checked": True,
        "snapshot_fallback_checked": False,
    }
    for label, path in (
        ("join_txt", join_txt),
        ("agent_txt", agent_txt),
        ("n03_agent_txt", n03_agent),
        ("m03_agent_txt", m03_agent),
    ):
        checks[f"{label}_exists"] = path.is_file()
    if n03_agent.is_file():
        txt = n03_agent.read_text(encoding="utf-8")
        checks["n03_no_gm_hold"] = "No gm reciprocity hold" in txt
        checks["n03_has_block_transfers"] = "Block transfers" in txt
    if m03_agent.is_file():
        txt = m03_agent.read_text(encoding="utf-8")
        checks["m03_displays_licence_hold"] = "HOLD" in txt and "excluded_pending_legal_review" in txt
    return checks


def _build_rehearsal_site_snapshot(
    replay_res: Any,
    *,
    phase_label: str,
    n03_claim: str,
    m03_claim: str,
) -> dict[str, Any]:
    """Export a real Astro-compatible snapshot from rehearsal replay state (temp-only!)."""
    from tools import export_snapshot

    base = copy.deepcopy(export_snapshot.build_production_snapshot())
    # Explicitly label temp rehearsal snapshot non-production so it cannot masquerade as real data.
    base["fixture_mode"] = "development_only"
    base["generated_at"] = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    base["intake_status_message"] = (
        f"[TEMP CPU E2E REHEARSAL · {phase_label}] {n03_claim}; "
        f"M03 dev-only (gm licence hold, not activated): {m03_claim}."
    )
    base["entries"] = replay_res.entries
    base["contributors"] = replay_res.contributors
    base["corrections"] = replay_res.corrections
    base["gpu_timings"] = replay_res.gpu_timings
    base["log"] = replay_res.log
    return base


class _QuietHandler(SimpleHTTPRequestHandler):
    def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
        return


def _file_sha256_or_none(path: Path) -> str | None:
    return _sha256_bytes(path.read_bytes()) if path.is_file() else None


def _find_chromium_executable() -> str | None:
    cache_root = Path.home() / ".cache" / "ms-playwright"
    if not cache_root.is_dir():
        return None
    for pat in (
        "chromium-*/chrome-linux/chrome",
        "chromium-*/chrome-linux64/chrome",
        "chromium_headless_shell-*/chrome-linux/headless_shell",
        "chromium_headless_shell-*/chrome-linux64/chrome-headless-shell",
    ):
        matches = sorted(cache_root.glob(pat), reverse=True)
        for m in matches:
            if m.is_file():
                return str(m)
    return None


def _run_temp_astro_browser_check(
    active_snapshot: dict[str, Any],
    corrected_snapshot: dict[str, Any],
) -> dict[str, Any]:
    """Build temp Astro site copies (symlinking node_modules RO) and verify via Playwright."""
    if not WEBSITE_ROOT.is_dir():
        return {"checked": False, "reason": "sibling race-to-zero.github.io repo not present"}
    node_modules = WEBSITE_ROOT / "node_modules"
    astro_bin = node_modules / ".bin" / "astro"
    pw_entry = node_modules / "playwright" / "index.js"
    node_bin = shutil.which("node")
    if not (node_bin and astro_bin.exists() and pw_entry.exists()):
        return {"checked": False, "reason": "node, astro, or playwright unavailable in sibling site repo"}

    watched = [
        SNAPSHOT_PUBLIC,
        WEBSITE_ROOT / "src" / "data" / "snapshot.json",
        WEBSITE_DIST / "index.html",
    ]
    before_digests = {str(p): _file_sha256_or_none(p) for p in watched}

    def _build_and_probe(tmp_site: Path, snapshot_obj: dict[str, Any], mode: str) -> dict[str, Any]:
        snap_dest = tmp_site / "src" / "data" / "snapshot.json"
        snap_dest.write_text(json.dumps(snapshot_obj, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        proc_build = subprocess.run(
            [str(astro_bin), "build"],
            cwd=tmp_site,
            env=_cpu_env(),
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )
        if proc_build.returncode != 0:
            raise RuntimeError(
                f"Temp Astro build ({mode}) failed (exit {proc_build.returncode}):\n"
                f"{proc_build.stdout}\n{proc_build.stderr}"
            )
        dist_dir = tmp_site / "dist"
        handler = functools.partial(_QuietHandler, directory=str(dist_dir))
        server = ThreadingHTTPServer(("127.0.0.1", 0), handler)
        port = server.server_address[1]
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            js_script = r"""
import { createRequire } from 'node:module';
const require = createRequire(import.meta.url);
const { chromium } = require(process.argv[2]);
const baseUrl = process.argv[3];
const mode = process.argv[4];
const execPath = process.argv[5] || undefined;

const browser = await chromium.launch({ headless: true, executablePath: execPath });
const consoleErrors = [];
const pageErrors = [];
try {
  const page = await browser.newPage({ viewport: { width: 1440, height: 900 } });
  page.on('console', (msg) => { if (msg.type() === 'error') consoleErrors.push(msg.text()); });
  page.on('pageerror', (err) => pageErrors.push(String(err)));

  const results = { mode, pages: {}, consoleErrors, pageErrors };

  await page.goto(`${baseUrl}/entries/E-N03-C/`, { waitUntil: 'networkidle' });
  const entryText = await page.innerText('body');
  results.pages.entry = {
    has_id: entryText.includes('E-N03-C'),
    has_cost_12: entryText.includes('12'),
    has_savings_42_9: entryText.includes('42.9%'),
    has_theorem: entryText.includes('RaceToZero.N03.checkN03_full_sound'),
    has_verified: entryText.toLowerCase().includes('verified'),
    has_t0: entryText.includes('T0'),
    has_suspended: entryText.toLowerCase().includes('suspended'),
    has_withdrawn: entryText.toLowerCase().includes('withdrawn'),
    has_revalidated: entryText.toLowerCase().includes('successfully revalidated'),
    has_faster_pct: /%\s*faster/i.test(entryText),
  };

  await page.goto(`${baseUrl}/entries/`, { waitUntil: 'networkidle' });
  const entriesText = await page.innerText('body');
  results.pages.entries = {
    has_id: entriesText.includes('E-N03-C'),
    has_carol: entriesText.toLowerCase().includes('carol'),
    has_verified: entriesText.toLowerCase().includes('verified'),
    has_suspended: entriesText.toLowerCase().includes('suspended'),
    has_faster_pct: /%\s*faster/i.test(entriesText),
  };

  await page.goto(`${baseUrl}/leaderboard/`, { waitUntil: 'networkidle' });
  const lbText = await page.innerText('body');
  const rowCells = async (handle) => {
    const tr = page.locator('tbody tr', { hasText: handle }).first();
    if ((await tr.count()) === 0) return [];
    return (await tr.locator('td').allInnerTexts()).map((s) => s.trim());
  };
  results.pages.leaderboard = {
    has_carol: lbText.toLowerCase().includes('carol'),
    has_eve: lbText.toLowerCase().includes('eve'),
    has_frank: lbText.toLowerCase().includes('frank'),
    has_faster_pct: /%\s*faster/i.test(lbText),
    carol_cells: await rowCells('carol'),
    eve_cells: await rowCells('eve'),
    frank_cells: await rowCells('frank'),
  };

  console.log(JSON.stringify(results));
} finally {
  await browser.close();
}
"""
            script_path = tmp_site / "_probe.mjs"
            script_path.write_text(js_script, encoding="utf-8")
            chromium_exec = _find_chromium_executable() or ""
            proc_pw = subprocess.run(
                [node_bin, str(script_path), str(pw_entry), f"http://127.0.0.1:{port}", mode, chromium_exec],
                cwd=tmp_site,
                env=_cpu_env(),
                capture_output=True,
                text=True,
                timeout=60,
                check=False,
            )
            if proc_pw.returncode != 0:
                raise RuntimeError(
                    f"Playwright probe ({mode}) failed (exit {proc_pw.returncode}):\n"
                    f"{proc_pw.stdout}\n{proc_pw.stderr}"
                )
            return json.loads(proc_pw.stdout.strip().splitlines()[-1])
        finally:
            server.shutdown()
            server.server_close()

    with tempfile.TemporaryDirectory(prefix="rtz_e2e_site_") as tmp_td:
        tmp_site = Path(tmp_td)
        for name in ("astro.config.mjs", "tsconfig.json", "package.json"):
            src = WEBSITE_ROOT / name
            if src.is_file():
                shutil.copy2(src, tmp_site / name)
        shutil.copytree(WEBSITE_ROOT / "src", tmp_site / "src")
        shutil.copytree(WEBSITE_ROOT / "public", tmp_site / "public")
        os.symlink(str(node_modules), str(tmp_site / "node_modules"))

        phase1 = _build_and_probe(tmp_site, active_snapshot, "active_verified")
        phase2 = _build_and_probe(tmp_site, corrected_snapshot, "post_cascading_withdrawal")

    after_digests = {str(p): _file_sha256_or_none(p) for p in watched}
    real_repos_untouched = before_digests == after_digests
    if not real_repos_untouched:
        raise RuntimeError(f"Real repo files changed during temp browser check!\nbefore={before_digests}\nafter={after_digests}")

    p1e = phase1["pages"]["entry"]
    p1lb = phase1["pages"]["leaderboard"]
    p2e = phase2["pages"]["entry"]
    p2lb = phase2["pages"]["leaderboard"]
    ok = (
        real_repos_untouched
        and not phase1["consoleErrors"]
        and not phase1["pageErrors"]
        and not phase2["consoleErrors"]
        and not phase2["pageErrors"]
        and p1e["has_id"] and p1e["has_cost_12"] and p1e["has_savings_42_9"]
        and p1e["has_theorem"] and p1e["has_verified"] and p1e["has_t0"] and not p1e["has_faster_pct"]
        and phase1["pages"]["entries"]["has_id"] and phase1["pages"]["entries"]["has_verified"]
        and not phase1["pages"]["entries"]["has_faster_pct"]
        and p1lb["has_carol"] and p1lb["has_eve"] and p1lb["has_frank"]
        and "100" in p1lb["carol_cells"] and "25" in p1lb["eve_cells"] and "10" in p1lb["frank_cells"]
        and not p1lb["has_faster_pct"]
        and p2e["has_suspended"] and p2e["has_revalidated"] and not p2e["has_faster_pct"]
        and phase2["pages"]["entries"]["has_suspended"] and not phase2["pages"]["entries"]["has_verified"]
        and p2lb["carol_cells"] and "100" not in p2lb["carol_cells"] and "0" in p2lb["carol_cells"]
        and p2lb["eve_cells"] and "25" not in p2lb["eve_cells"] and "0" in p2lb["eve_cells"]
        and p2lb["frank_cells"] and "10" not in p2lb["frank_cells"] and "0" in p2lb["frank_cells"]
    )
    if not ok:
        raise RuntimeError(
            f"Browser assertions failed!\nphase1={json.dumps(phase1)}\nphase2={json.dumps(phase2)}"
        )

    return {
        "checked": True,
        "passed": True,
        "real_repos_untouched": real_repos_untouched,
        "active_verified": phase1,
        "post_cascading_withdrawal": phase2,
    }


def run_cpu_e2e_rehearsal(*, with_browser: bool | None = None) -> dict[str, Any]:
    """Execute all 16 CPU-only end-to-end rehearsal steps inside disposable temp dirs."""
    os.environ["CUDA_VISIBLE_DEVICES"] = ""
    eff_browser = (
        os.environ.get("RTZ_REHEARSAL_BROWSER") == "1"
        if with_browser is None
        else bool(with_browser)
    )
    t0 = time.monotonic()

    lean_bin = _find_lean_binary()
    if lean_bin is None:
        raise RuntimeError("Lean binary not found; live Lean 4.14.0 replay is mandatory for §12 rehearsal.")

    from checkers import pipeline as sbean_pipeline
    from checkers import replay as lean_replay
    from search.n03_exhaustive import enumerate_n03
    from tools.scoring import (
        ALLOWED_REVALIDATION_AXIOMS,
        assert_replay_invariants,
        build_revalidation_receipt,
        load_events_jsonl,
        replay_events,
        write_events_jsonl,
    )
    from transparency import signing

    # Step 1: Read onboarding prompt & generated agent.txt / join.txt.
    step1 = _resolve_onboarding_files()

    # Step 2: Select N03 (primary clean non-gm) + M03 (isolated dev-only, NOT activated!).
    step2 = {
        "primary_race": "demo-spmv",
        "primary_family": "N03",
        "primary_licence_hold_gm": False,
        "isolated_dev_demo_family": "M03",
        "isolated_dev_demo_licence_hold_gm": True,
        "isolated_dev_demo_activated": False,
    }

    # Step 3: Read frozen mathematical objective & contract digest from in-repo registry.
    registry_bytes = PROBLEMS_REGISTRY.read_bytes()
    registry_obj = json.loads(registry_bytes.decode("utf-8"))
    n03_tut = next(t for t in registry_obj["tutorials"] if t["id"] == "demo-spmv")
    n03_contract_sha256 = _sha256_bytes(_canonical_json(n03_tut).encode("utf-8"))
    step3 = {
        "registry_path": str(PROBLEMS_REGISTRY),
        "registry_sha256": _sha256_bytes(registry_bytes),
        "n03_contract_sha256": n03_contract_sha256,
        "n03_baseline_reads": 21,
        "n03_work_unit": "reads",
    }

    # Step 4: Deterministic CPU search (NO hardcoded optimal plan!).
    enum_res = enumerate_n03(registry_path=PROBLEMS_REGISTRY, cache_cap=3, verify=True)
    staircase_by_cost = {row["cost"]: row for row in enum_res["staircase"]}
    plan_base = enum_res["baseline_permutation"]
    plan_a = staircase_by_cost[18]["permutation"]
    plan_b = staircase_by_cost[15]["permutation"]
    plan_c = staircase_by_cost[12]["permutation"]
    step4 = {
        "search_module": "search.n03_exhaustive.enumerate_n03",
        "total_permutations_evaluated": enum_res["total_permutations"],
        "tied_optimal_count": enum_res["tied_optimal_count"],
        "baseline_plan": plan_base,
        "chain_A_18_reads": plan_a,
        "chain_B_15_reads": plan_b,
        "chain_C_12_reads": plan_c,
    }

    # Step 5: Structural validation (`sbean` for M03 dev-only; strict JSON plan for N03).
    payload_a = {"race_id": "demo-spmv", "spec_version": 1, "parent_id": "baseline", "plan": {"order": plan_a}}
    payload_b = {"race_id": "demo-spmv", "spec_version": 1, "parent_id": "E-N03-A", "plan": {"order": plan_b}}
    payload_c = {"race_id": "demo-spmv", "spec_version": 1, "parent_id": "E-N03-B", "plan": {"order": plan_c}}
    parsed_c = lean_replay.parse_bounded_json(_canonical_json(payload_c).encode("utf-8"))
    from checkers.bean import sbean
    m03_cand_bytes = M03_CANDIDATE_SBEAN.read_bytes()
    m03_sbean_val = sbean.validate_sbean(m03_cand_bytes)
    if not m03_sbean_val.valid:
        raise RuntimeError(f"M03 candidate .sbean failed structural validation: {m03_sbean_val.reason}")
    step5 = {
        "n03_strict_json_validated": isinstance(parsed_c, dict),
        "m03_sbean_valid": m03_sbean_val.valid,
        "m03_sbean_sha256": m03_sbean_val.sha256,
    }

    # Step 6 & 7: Trusted checker reconstruction + live Lean 4.14.0 proof replay + axiom audit.
    ax_proc = subprocess.run(
        [sys.executable, str(CHECK_AXIOMS_SCRIPT)],
        cwd=REPO_ROOT / "checkers" / "lean",
        env=_cpu_env(),
        capture_output=True,
        text=True,
        timeout=120,
        check=False,
    )
    if ax_proc.returncode != 0 or "AXIOM CHECK PASSED" not in ax_proc.stdout:
        raise RuntimeError(f"check_axioms.py failed: {ax_proc.stdout}\n{ax_proc.stderr}")

    rec_base = lean_replay.verify_payload_bytes(
        _canonical_json({"race_id": "demo-spmv", "spec_version": 1, "plan": {"order": plan_base}}).encode("utf-8")
    )
    rec_a = lean_replay.verify_payload_bytes(_canonical_json(payload_a).encode("utf-8"))
    rec_b = lean_replay.verify_payload_bytes(_canonical_json(payload_b).encode("utf-8"))
    rec_c = lean_replay.verify_payload_bytes(_canonical_json(payload_c).encode("utf-8"))
    for label, rec, expected_cost in (("base", rec_base, 21), ("A", rec_a, 18), ("B", rec_b, 15), ("C", rec_c, 12)):
        if not rec["accepted"] or rec["cost"] != expected_cost:
            raise RuntimeError(f"N03 Lean replay failed for {label}: {rec}")
        if not set(rec["axioms"]).issubset(ALLOWED_REVALIDATION_AXIOMS):
            raise RuntimeError(f"Disallowed axioms on N03 {label}: {rec['axioms']}")

    # Isolated dev-only M03 demonstration (explicitly NOT activated!).
    m03_base_pipe = sbean_pipeline.run_sbean_pipeline(M03_BASELINE_SBEAN, replay_lean=True)
    m03_cand_pipe = sbean_pipeline.run_sbean_pipeline(M03_CANDIDATE_SBEAN, incumbent_cost=80, replay_lean=True)
    if m03_base_pipe["derived_cost"] != 80 or m03_cand_pipe["derived_cost"] != 48:
        raise RuntimeError("Isolated dev-only M03 Lean proof replay failed.")
    step6_7 = {
        "axiom_audit_line": ax_proc.stdout.strip().splitlines()[0],
        "n03_lean_version": rec_c["lean_version"],
        "n03_theorem": rec_c["theorem"],
        "n03_axioms": rec_c["axioms"],
        "n03_costs": {"baseline": rec_base["cost"], "A": rec_a["cost"], "B": rec_b["cost"], "C": rec_c["cost"]},
        "m03_dev_only_demo": {
            "licence_hold_gm": True,
            "dev_only_demo": True,
            "activated": False,
            "baseline_ops": m03_base_pipe["derived_cost"],
            "candidate_ops": m03_cand_pipe["derived_cost"],
            "math_status": m03_cand_pipe["dimensions"]["mathematical_correctness"]["status"],
        },
    }

    # Step 8: Cost checker strict work reduction wording ("% fewer", NEVER "% faster").
    n03_savings = round(100.0 * (1.0 - rec_c["cost"] / rec_base["cost"]), 1)
    m03_savings = round(100.0 * (1.0 - m03_cand_pipe["derived_cost"] / m03_base_pipe["derived_cost"]), 1)
    n03_claim = f"{n03_savings:.1f}% fewer reads ({rec_base['cost']} -> {rec_c['cost']})"
    m03_claim = f"{m03_savings:.1f}% fewer operations ({m03_base_pipe['derived_cost']} -> {m03_cand_pipe['derived_cost']})"
    assert "% faster" not in n03_claim.lower() and "% faster" not in m03_claim.lower()
    step8 = {
        "n03_work_reduction": n03_claim,
        "m03_dev_only_work_reduction": m03_claim,
        "uses_faster_wording": False,
    }

    # Step 9: Second independent CPU subprocess replays exact Lean proof for C.
    indep_rec_c = _independent_replay_subprocess(payload_c)
    if (
        not indep_rec_c.get("accepted")
        or indep_rec_c.get("cost") != 12
        or indep_rec_c.get("canonical_plan_sha256") != rec_c["canonical_plan_sha256"]
        or not set(indep_rec_c.get("axioms", ())).issubset(ALLOWED_REVALIDATION_AXIOMS)
    ):
        raise RuntimeError(f"Independent Lean replay subprocess disagreed on C: {indep_rec_c}")
    step9 = {
        "accepted": indep_rec_c["accepted"],
        "cost": indep_rec_c["cost"],
        "canonical_plan_sha256": indep_rec_c["canonical_plan_sha256"],
        "receipt_sha256": indep_rec_c["receipt_sha256"],
        "axioms": indep_rec_c["axioms"],
        "cuda_visible_devices": "",
    }

    with tempfile.TemporaryDirectory(prefix="rtz_cpu_e2e_") as td:
        tmpdir = Path(td)

        # Step 10: Build signed canonical rtz-revalidation-receipt-v1 (ephemeral Ed25519 keypair).
        algos = signing.detect_supported_algorithms()
        verifier_keyring: dict[str, Any] | None = None
        keyring_path: Path | None = None
        sig_block: dict[str, Any] | None = None
        signing_mode = "unsigned_hash_bound"

        base_receipt, rev_digest = build_revalidation_receipt(
            entry_id="E-N03-C",
            submission_sha256=indep_rec_c["canonical_plan_sha256"],
            race_id="demo-spmv",
            spec_version=1,
            contract_sha256=n03_contract_sha256,
            applicable_invalidation_event_id="evt-withdraw-b",
            checker_version=lean_replay.RECEIPT_VERSION,
            toolchain_version=indep_rec_c["lean_version"],
            theorem=indep_rec_c["theorem"],
            axioms=indep_rec_c["axioms"],
            recomputed_work_cost=indep_rec_c["cost"],
            replay_result="proved",
            verifier_id="indep-cpu-subprocess-1",
            verifier_provenance={"kind": "local_independent_subprocess", "cuda_visible_devices": ""},
            verifier_owner_id=100004,
        )

        if algos.get(signing.ALG_ED25519):
            ed_priv, ed_pub = signing.generate_ed25519_keypair(tmpdir, "e2e-ver-ed")
            keys = [{
                "key_id": "e2e-ver-ed",
                "algorithm": signing.ALG_ED25519,
                "roles": ["verifier"],
                "public_key_pem": ed_pub.read_text(encoding="utf-8"),
                "status": "active",
                "revoked_at_utc": None,
            }]
            if algos.get(signing.ALG_HYBRID):
                pq_priv, pq_pub = signing.generate_ml_dsa_65_keypair(tmpdir, "e2e-ver-pq")
                keys.append({
                    "key_id": "e2e-ver-pq",
                    "algorithm": signing.ALG_ML_DSA_65,
                    "roles": ["verifier"],
                    "public_key_pem": pq_pub.read_text(encoding="utf-8"),
                    "status": "active",
                    "revoked_at_utc": None,
                })
                signed = signing.sign_receipt(
                    base_receipt,
                    ed_priv,
                    "e2e-ver-ed",
                    algorithm=signing.ALG_HYBRID,
                    pq_private_key_path=pq_priv,
                    pq_key_id="e2e-ver-pq",
                )
                signing_mode = signing.ALG_HYBRID
            else:
                signed = signing.sign_receipt(
                    base_receipt,
                    ed_priv,
                    "e2e-ver-ed",
                    algorithm=signing.ALG_ED25519,
                )
                signing_mode = signing.ALG_ED25519
            sig_block = signed["signature"]
            verifier_keyring = {
                "schema_version": signing.KEYRING_SCHEMA_VERSION,
                "status": "ephemeral_e2e_test",
                "keys": keys,
            }
            keyring_path = tmpdir / "verifier_keyring.json"
            keyring_path.write_text(json.dumps(verifier_keyring, sort_keys=True), encoding="utf-8")

        reval_receipt, reval_digest = build_revalidation_receipt(
            entry_id="E-N03-C",
            submission_sha256=indep_rec_c["canonical_plan_sha256"],
            race_id="demo-spmv",
            spec_version=1,
            contract_sha256=n03_contract_sha256,
            applicable_invalidation_event_id="evt-withdraw-b",
            checker_version=lean_replay.RECEIPT_VERSION,
            toolchain_version=indep_rec_c["lean_version"],
            theorem=indep_rec_c["theorem"],
            axioms=indep_rec_c["axioms"],
            recomputed_work_cost=indep_rec_c["cost"],
            replay_result="proved",
            verifier_id="indep-cpu-subprocess-1",
            verifier_provenance={"kind": "local_independent_subprocess", "cuda_visible_devices": ""},
            verifier_owner_id=100004,
            signature=sig_block,
        )
        assert reval_digest == rev_digest
        step10 = {
            "schema_version": reval_receipt["schema_version"],
            "signing_mode": signing_mode,
            "revalidation_receipt_sha256": reval_digest,
        }

        # Step 11: Write temp JSONL ledger (real Lean-verified A -> B -> C chain: 21 -> 18 -> 15 -> 12).
        ledger_path = tmpdir / "ledger.jsonl"
        base_events: list[dict[str, Any]] = [
            {
                "schema_version": "rtz-event-v1",
                "event_id": "evt-race-n03",
                "type": "race_registered",
                "race_id": "demo-spmv",
                "spec_version": 1,
                "work_unit": "reads",
                "baseline_cost": 21,
                "baseline_plan_digest": rec_base["canonical_plan_sha256"],
                "require_backward": False,
                "recorded_at": "2026-12-28T19:00:00Z",
                "metadata": {"contract_sha256": n03_contract_sha256, "licence_hold_gm": False},
            },
            {
                "schema_version": "rtz-event-v1",
                "event_id": "evt-plan-a",
                "type": "plan_evaluated",
                "entry_id": "E-N03-A",
                "race_id": "demo-spmv",
                "spec_version": 1,
                "parent_id": None,
                "owner_id": 100001,
                "owner_handle": "alice",
                "agent_id": "agent-a1",
                "agent_name": "Kestrel",
                "slot": 1,
                "work_cost": 18,
                "metric_unit": "reads",
                "plan_digest": rec_a["canonical_plan_sha256"],
                "theorem": rec_a["theorem"],
                "lean_version": rec_a["lean_version"],
                "axioms": rec_a["axioms"],
                "proof_verified": True,
                "backward_verified": False,
                "precision_matched": True,
                "all_cases_present": True,
                "zero_threshold_valid": True,
                "is_fixture": False,
                "recorded_at": "2026-12-28T19:01:00Z",
            },
            {
                "schema_version": "rtz-event-v1",
                "event_id": "evt-plan-b",
                "type": "plan_evaluated",
                "entry_id": "E-N03-B",
                "race_id": "demo-spmv",
                "spec_version": 1,
                "parent_id": "E-N03-A",
                "owner_id": 100002,
                "owner_handle": "bob",
                "agent_id": "agent-b1",
                "agent_name": "Merlin",
                "slot": 1,
                "work_cost": 15,
                "metric_unit": "reads",
                "plan_digest": rec_b["canonical_plan_sha256"],
                "theorem": rec_b["theorem"],
                "lean_version": rec_b["lean_version"],
                "axioms": rec_b["axioms"],
                "proof_verified": True,
                "backward_verified": False,
                "precision_matched": True,
                "all_cases_present": True,
                "zero_threshold_valid": True,
                "is_fixture": False,
                "recorded_at": "2026-12-28T19:02:00Z",
            },
            {
                "schema_version": "rtz-event-v1",
                "event_id": "evt-plan-c",
                "type": "plan_evaluated",
                "entry_id": "E-N03-C",
                "race_id": "demo-spmv",
                "spec_version": 1,
                "parent_id": "E-N03-B",
                "owner_id": 100003,
                "owner_handle": "carol",
                "agent_id": "agent-c1",
                "agent_name": "Falcon",
                "slot": 1,
                "work_cost": 12,
                "metric_unit": "reads",
                "plan_digest": rec_c["canonical_plan_sha256"],
                "theorem": rec_c["theorem"],
                "lean_version": rec_c["lean_version"],
                "axioms": rec_c["axioms"],
                "proof_verified": True,
                "backward_verified": False,
                "precision_matched": True,
                "all_cases_present": True,
                "zero_threshold_valid": True,
                "is_fixture": False,
                "recorded_at": "2026-12-28T19:03:00Z",
            },
            {
                "schema_version": "rtz-event-v1",
                "event_id": "evt-assist-c",
                "type": "assist_recorded",
                "entry_id": "E-N03-C",
                "race_id": "demo-spmv",
                "spec_version": 1,
                "owner_id": 100005,
                "owner_handle": "eve",
                "documented": True,
                "reason": "Documented row-ordering hint on E-N03-B -> E-N03-C",
                "recorded_at": "2026-12-28T19:04:00Z",
            },
            {
                "schema_version": "rtz-event-v1",
                "event_id": "evt-repro-c",
                "type": "independent_reproduction",
                "entry_id": "E-N03-C",
                "race_id": "demo-spmv",
                "spec_version": 1,
                "owner_id": 100006,
                "owner_handle": "frank",
                "reproduction_kind": "formal_proof",
                "reproduction_verified": True,
                "checks_passed": True,
                "proof_replayed": True,
                "reason": "Independent Lean 4.14.0 subprocess replay matched cost 12",
                "recorded_at": "2026-12-28T19:05:00Z",
            },
        ]
        write_events_jsonl(ledger_path, base_events)

        # Step 12: Replay ledger in production mode + assert invariants & points (100, 25, 10).
        r12 = replay_events(
            load_events_jsonl(ledger_path),
            mode="production",
            verifier_keyring=verifier_keyring,
        )
        assert_replay_invariants(r12)
        e_c_12 = next(e for e in r12.entries if e["id"] == "E-N03-C")
        assert e_c_12["status"] == "verified"
        assert e_c_12["formal_status"] == "verified"
        assert e_c_12["performance_evidence"] == "T0"
        assert e_c_12["gpu_benchmarking"] == "disabled_by_policy"
        pts12 = _summarize_contributors(r12.contributors)
        inc12 = _summarize_incumbents(r12.incumbents)
        assert pts12["100003"]["total_points"] == 100
        assert pts12["100005"]["total_points"] == 25
        assert pts12["100006"]["total_points"] == 10
        assert inc12["demo-spmv:v1"]["entry_id"] == "E-N03-C"
        step11_12 = {
            "replay_mode": "production",
            "ledger_events": len(base_events),
            "C_status": e_c_12["status"],
            "C_formal_status": e_c_12["formal_status"],
            "C_performance_evidence": e_c_12["performance_evidence"],
            "C_gpu_benchmarking": e_c_12["gpu_benchmarking"],
            "points": pts12,
            "incumbents": inc12,
        }

        # Step 13: Export real Astro-compatible temp snapshot (never touching snapshots/public/).
        active_snapshot = _build_rehearsal_site_snapshot(
            r12,
            phase_label="active_verified",
            n03_claim=n03_claim,
            m03_claim=m03_claim,
        )
        snapshot_path = tmpdir / "snapshot.json"
        snap_text = json.dumps(active_snapshot, indent=2, sort_keys=True) + "\n"
        assert "% fewer" in snap_text and "% faster" not in snap_text.lower()
        snapshot_path.write_text(snap_text, encoding="utf-8")
        step13 = {"temp_snapshot_sha256": _sha256_bytes(snap_text.encode("utf-8")), "contains_faster_pct": False}

        # Step 14: Check sibling website built dist/ files (clean snapshot fallback if absent).
        step14 = _check_website_dist()

        # Step 15: Fresh independent subprocess reads ledger from disk & matches byte-identically.
        in_proc_cmp = {"contributors": pts12, "incumbents": inc12}
        sub_cmp = _independent_ledger_subprocess(ledger_path, keyring_path)
        if _canonical_json(in_proc_cmp) != _canonical_json(sub_cmp):
            raise RuntimeError(f"Subprocess ledger replay diverged!\n{in_proc_cmp}\nvs\n{sub_cmp}")
        step15 = {"byte_identical_replay": True, "replay_mode": "production"}

        # Step 16: Cascading withdrawal propagation on the real Lean-verified A -> B -> C chain!
        ev_withdraw_b = {
            "schema_version": "rtz-event-v1",
            "event_id": "evt-withdraw-b",
            "correction_id": "CORR-W-B",
            "type": "entry_withdrawn",
            "race_id": "demo-spmv",
            "spec_version": 1,
            "entry_id": "E-N03-B",
            "summary": "Rehearsal withdrawal of intermediate node B",
            "changed_assumption": "synthetic_rehearsal_withdrawal",
            "recorded_at": "2026-12-28T19:06:00Z",
        }
        events_16b = base_events + [ev_withdraw_b]
        r16b = replay_events(events_16b, mode="production", verifier_keyring=verifier_keyring)
        assert_replay_invariants(r16b)
        e_c_16b = next(e for e in r16b.entries if e["id"] == "E-N03-C")
        pts_16b = _summarize_contributors(r16b.contributors)
        assert e_c_16b["status"] == "suspended"
        assert pts_16b["100003"]["total_points"] == 0
        assert pts_16b["100005"]["total_points"] == 0
        assert pts_16b["100006"]["total_points"] == 0

        ev_reval_c = {
            "schema_version": "rtz-event-v1",
            "event_id": "evt-reval-c",
            "correction_id": "CORR-REVAL-C",
            "type": "descendant_revalidated",
            "race_id": "demo-spmv",
            "spec_version": 1,
            "entry_id": "E-N03-C",
            "revalidation_proof_verified": True,
            "revalidation_receipt": reval_receipt,
            "revalidation_receipt_sha256": reval_digest,
            "summary": "Authoritative independent CPU Lean 4.14.0 revalidation of C after withdrawal of B",
            "changed_assumption": "independent_lean_replay_post_w_b",
            "recorded_at": "2026-12-28T19:07:00Z",
        }
        events_16c = events_16b + [ev_reval_c]
        r16c = replay_events(events_16c, mode="production", verifier_keyring=verifier_keyring)
        assert_replay_invariants(r16c)
        e_c_16c = next(e for e in r16c.entries if e["id"] == "E-N03-C")
        pts_16c = _summarize_contributors(r16c.contributors)
        inc_16c = _summarize_incumbents(r16c.incumbents)
        assert e_c_16c["status"] == "verified"
        assert e_c_16c["formal_status"] == "verified"
        assert e_c_16c["performance_evidence"] == "T0"
        assert e_c_16c["gpu_benchmarking"] == "disabled_by_policy"
        assert pts_16c["100003"]["total_points"] == 100
        assert pts_16c["100005"]["total_points"] == 25
        assert pts_16c["100006"]["total_points"] == 10
        assert inc_16c["demo-spmv:v1"]["entry_id"] == "E-N03-C"

        ev_withdraw_a = {
            "schema_version": "rtz-event-v1",
            "event_id": "evt-withdraw-a",
            "correction_id": "CORR-W-A",
            "type": "entry_withdrawn",
            "race_id": "demo-spmv",
            "spec_version": 1,
            "entry_id": "E-N03-A",
            "summary": "Rehearsal withdrawal of root ancestor A (must re-suspend C through withdrawn B)",
            "changed_assumption": "synthetic_rehearsal_root_withdrawal",
            "recorded_at": "2026-12-28T19:08:00Z",
        }
        events_16d = events_16c + [ev_withdraw_a]
        r16d = replay_events(events_16d, mode="production", verifier_keyring=verifier_keyring)
        assert_replay_invariants(r16d)
        e_c_16d = next(e for e in r16d.entries if e["id"] == "E-N03-C")
        pts_16d = _summarize_contributors(r16d.contributors)
        assert e_c_16d["status"] == "suspended"
        assert pts_16d["100003"]["total_points"] == 0
        assert pts_16d["100005"]["total_points"] == 0
        assert pts_16d["100006"]["total_points"] == 0
        assert pts_16d["100001"]["total_points"] == 0
        assert pts_16d["100002"]["total_points"] == 0
        assert ("demo-spmv", 1) not in r16d.incumbents

        # Persist final 16-step ledger temporarily and verify browser render if requested.
        write_events_jsonl(ledger_path, events_16d)
        if eff_browser:
            corrected_snapshot = _build_rehearsal_site_snapshot(
                r16d,
                phase_label="post_cascading_withdrawal",
                n03_claim=n03_claim,
                m03_claim=m03_claim,
            )
            browser_result = _run_temp_astro_browser_check(active_snapshot, corrected_snapshot)
        else:
            browser_result = {"checked": False, "reason": "browser_check_not_requested"}

        step16 = {
            "after_withdraw_B": {"C_status": e_c_16b["status"], "C_points": pts_16b["100003"]["total_points"]},
            "after_revalidate_C": {
                "C_status": e_c_16c["status"],
                "C_formal_status": e_c_16c["formal_status"],
                "C_performance_evidence": e_c_16c["performance_evidence"],
                "C_gpu_benchmarking": e_c_16c["gpu_benchmarking"],
                "C_points": pts_16c["100003"]["total_points"],
                "assist_points": pts_16c["100005"]["total_points"],
                "repro_points": pts_16c["100006"]["total_points"],
                "incumbent": inc_16c["demo-spmv:v1"]["entry_id"],
            },
            "after_withdraw_A_through_B": {
                "C_status": e_c_16d["status"],
                "C_points": pts_16d["100003"]["total_points"],
                "assist_points": pts_16d["100005"]["total_points"],
                "repro_points": pts_16d["100006"]["total_points"],
                "incumbent_active": ("demo-spmv", 1) in r16d.incumbents,
            },
            "corrections_count": len(r16d.corrections),
            "correction_statuses": [(c["event_id"], c["status"]) for c in r16d.corrections],
            "browser_check": browser_result,
        }

    gpu_mods = _loaded_gpu_modules()
    elapsed_s = round(time.monotonic() - t0, 3)

    return {
        "schema_version": "rtz-cpu-e2e-rehearsal-v1",
        "passed": len(gpu_mods) == 0,
        "elapsed_seconds": elapsed_s,
        "cuda_visible_devices": os.environ.get("CUDA_VISIBLE_DEVICES", ""),
        "gpu_modules_loaded": gpu_mods,
        "steps": {
            "1_onboarding_files": step1,
            "2_challenge_selection": step2,
            "3_frozen_contract": step3,
            "4_cpu_search": step4,
            "5_structural_validation": step5,
            "6_7_lean_replay_and_axioms": step6_7,
            "8_work_reduction_claim": step8,
            "9_independent_cpu_subprocess": step9,
            "10_revalidation_receipt_signing": step10,
            "11_12_ledger_and_scoring": step11_12,
            "13_temp_snapshot_export": step13,
            "14_website_dist_check": step14,
            "15_fresh_subprocess_ledger_replay": step15,
            "16_cascading_withdrawal_revalidation": step16,
        },
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run genuine 16-step CPU-only Race to Zero E2E rehearsal.")
    parser.add_argument("--json", action="store_true", help="Emit full JSON summary.")
    parser.add_argument(
        "--with-browser",
        action="store_true",
        help="Build temp Astro copies of the rehearsal snapshots and verify with Playwright (never modifies real repos).",
    )
    args = parser.parse_args(argv)
    report = run_cpu_e2e_rehearsal(with_browser=True if args.with_browser else None)
    if args.json:
        sys.stdout.write(json.dumps(report, indent=2, sort_keys=True) + "\n")
    else:
        print(
            f"CPU E2E REHEARSAL PASSED={report['passed']} "
            f"({report['elapsed_seconds']}s, CUDA_VISIBLE_DEVICES={report['cuda_visible_devices']!r}, "
            f"gpu_modules={report['gpu_modules_loaded']})"
        )
        print(f"  N03: {report['steps']['8_work_reduction_claim']['n03_work_reduction']}")
        print(f"  M03 (dev-only, licence hold): {report['steps']['8_work_reduction_claim']['m03_dev_only_work_reduction']}")
        print(f"  Signing mode: {report['steps']['10_revalidation_receipt_signing']['signing_mode']}")
        print(f"  Step 16: {report['steps']['16_cascading_withdrawal_revalidation']}")
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
