# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Deterministic 3-partition commit-reveal evaluator for generalisable algorithms (`GEN01`..`GEN05`).

Key guarantees:
- Pure Python stdlib ONLY.
- Deterministic, domain-separated, versioned instance generators for:
  - `GEN01`: General matrix-chain / tensor contraction optimiser
  - `GEN02`: General memory-aware DAG scheduler
  - `GEN03`: General sparse GEMV CSE circuit generator
  - `GEN04`: General causal/windowed attention tiling algorithm
  - `GEN05`: General comparator network (Top-k / sorting) generator
- Three strict evaluation partitions:
  - `public_dev`: visible development seed for tuning
  - `frozen_validation`: frozen seed for repeatable comparison
  - `fresh_confirmation`: commit-reveal protocol (candidate freezes
    `candidate_sha256` + `precommitment_sha256` prior to `revealed_seed`
    generating unseen confirmation instances, with optional seed commitment
    and strict UTC timestamp ordering checks).
- Independent exact semantic verification of every generated solution per instance
  (including bit-sliced zero-one principle exhaustive proof for `GEN05`!).
- Anti-memorisation complexity check against every partition's instance set.
- Honest reporting:
  - `proof_scope`: `"empirical_sampled_generalisation"` (NEVER universal proof!)
  - `autonomous_production_optimiser_promotion`: `"disabled_by_policy"`
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import random
import re
import statistics
import sys
from typing import Any, Mapping, Sequence

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers.generalisation import (  # noqa: E402
    AUTONOMOUS_PROMOTION_POLICY,
    DEFAULT_MAX_MEMORY_ITEMS,
    DEFAULT_MAX_OUTPUT_BYTES,
    DEFAULT_MAX_STEPS,
    GenAlgoProgram,
    GeneralisationError,
    PROOF_SCOPE_EMPIRICAL,
    SUPPORTED_TRACK_IDS,
    canonical_json_bytes,
    check_complexity_against_instances,
    execute_generator,
    parse_gen_algo,
    sha256_hex,
)

PRECOMMIT_SCHEMA_VERSION = "rtz-gen-precommit-v1"
SEED_COMMIT_SCHEMA_VERSION = "rtz-gen-seed-commit-v1"
EVAL_REPORT_SCHEMA_VERSION = "rtz-gen-eval-report-v1"
PARTITIONS: tuple[str, ...] = ("public_dev", "frozen_validation", "fresh_confirmation")
TRACKS_MANIFEST_PATH = REPO_ROOT / "challenges" / "generalisation" / "tracks.json"

DEFAULT_PUBLIC_DEV_SEED = "rtz-gen-public-dev-v1"
DEFAULT_FROZEN_VAL_SEED = "rtz-gen-frozen-val-v1"
GENERATOR_VERSION = "1.0.0"

_SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
_NONCE_RE = re.compile(r"^[A-Za-z0-9._:-]{12,128}$")
_ROUND_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$")
_ISO_UTC_RE = re.compile(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z$")


class CommitRevealError(ValueError):
    """Raised when a fresh-confirmation commit-reveal check fails."""

    def __init__(self, message: str, *, rejection_category: str = "commit_reveal_failed") -> None:
        self.rejection_category = rejection_category
        super().__init__(message)


class VerificationError(ValueError):
    """Raised when an independently checked generated instance solution is invalid."""

    def __init__(self, message: str, *, rejection_category: str = "invalid_generated_solution") -> None:
        self.rejection_category = rejection_category
        super().__init__(message)


def _derive_rng(track_id: str, generator_version: str, partition: str, seed: str) -> random.Random:
    material = canonical_json_bytes(
        {
            "domain": "rtz-gen-instance-rng-v1",
            "track_id": track_id,
            "generator_version": generator_version,
            "partition": partition,
            "seed": seed,
        }
    )
    seed_int = int.from_bytes(hashlib.sha256(material).digest()[:16], "big")
    return random.Random(seed_int)


def _parse_utc(ts: str, label: str) -> datetime:
    if not isinstance(ts, str) or not _ISO_UTC_RE.match(ts):
        raise CommitRevealError(f"{label} must be ISO-8601 UTC YYYY-MM-DDTHH:MM:SSZ, got {ts!r}.")
    return datetime.strptime(ts, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc)


def _utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


# ---------------------------------------------------------------------------
# Commit-reveal protocol for `fresh_confirmation`
# ---------------------------------------------------------------------------


def create_precommitment(
    *,
    track_id: str,
    generator_version: str,
    target_round_id: str,
    candidate_program: GenAlgoProgram,
    commitment_nonce: str,
    committed_at_utc: str | None = None,
) -> dict[str, Any]:
    """Create an immutable candidate precommitment hash prior to seed reveal."""
    if track_id not in SUPPORTED_TRACK_IDS:
        raise CommitRevealError(f"Unknown track_id: {track_id!r}.")
    if candidate_program.track_id != track_id:
        raise CommitRevealError("Candidate track_id does not match precommitment track_id.")
    if not _ROUND_ID_RE.match(target_round_id):
        raise CommitRevealError(f"Invalid target_round_id: {target_round_id!r}.")
    if not _NONCE_RE.match(commitment_nonce):
        raise CommitRevealError(
            "commitment_nonce must be 12..128 chars matching [A-Za-z0-9._:-]."
        )
    ts = committed_at_utc or _utc_now()
    _parse_utc(ts, "committed_at_utc")
    body = {
        "schema_version": PRECOMMIT_SCHEMA_VERSION,
        "track_id": track_id,
        "generator_version": generator_version,
        "target_round_id": target_round_id,
        "candidate_sha256": candidate_program.sha256,
        "commitment_nonce": commitment_nonce,
        "committed_at_utc": ts,
    }
    return {
        **body,
        "precommitment_sha256": sha256_hex(canonical_json_bytes(body)),
    }


def create_seed_commitment(
    *,
    track_id: str,
    generator_version: str,
    target_round_id: str,
    revealed_seed: str,
) -> dict[str, Any]:
    """Create a seed-authority commitment digest before the seed is revealed."""
    if track_id not in SUPPORTED_TRACK_IDS:
        raise CommitRevealError(f"Unknown track_id: {track_id!r}.")
    if not _ROUND_ID_RE.match(target_round_id):
        raise CommitRevealError(f"Invalid target_round_id: {target_round_id!r}.")
    if not isinstance(revealed_seed, str) or len(revealed_seed) < 8:
        raise CommitRevealError("revealed_seed must be a string of at least 8 characters.")
    if revealed_seed in (DEFAULT_PUBLIC_DEV_SEED, DEFAULT_FROZEN_VAL_SEED):
        raise CommitRevealError(
            "fresh_confirmation seed must not collide with public_dev or frozen_validation seeds.",
            rejection_category="seed_collision",
        )
    payload = {
        "schema_version": SEED_COMMIT_SCHEMA_VERSION,
        "track_id": track_id,
        "generator_version": generator_version,
        "target_round_id": target_round_id,
        "revealed_seed": revealed_seed,
    }
    return {
        "schema_version": SEED_COMMIT_SCHEMA_VERSION,
        "track_id": track_id,
        "generator_version": generator_version,
        "target_round_id": target_round_id,
        "seed_commitment_sha256": sha256_hex(canonical_json_bytes(payload)),
    }


def verify_commit_reveal(
    *,
    track_id: str,
    generator_version: str,
    target_round_id: str,
    candidate_program: GenAlgoProgram,
    precommitment: Mapping[str, Any],
    revealed_seed: str,
    seed_commitment_sha256: str | None = None,
    revealed_at_utc: str | None = None,
) -> dict[str, Any]:
    """Verify candidate precommitment was frozen strictly before fresh confirmation reveal."""
    required = {
        "schema_version",
        "track_id",
        "generator_version",
        "target_round_id",
        "candidate_sha256",
        "commitment_nonce",
        "committed_at_utc",
        "precommitment_sha256",
    }
    missing = sorted(required - set(precommitment.keys()))
    if missing:
        raise CommitRevealError(f"Precommitment missing fields: {missing}.")
    if precommitment["schema_version"] != PRECOMMIT_SCHEMA_VERSION:
        raise CommitRevealError(f"Unsupported precommitment schema: {precommitment['schema_version']!r}.")
    if precommitment["track_id"] != track_id:
        raise CommitRevealError(
            f"Cross-track precommitment replay rejected ({precommitment['track_id']!r} != {track_id!r}).",
            rejection_category="cross_track_replay",
        )
    if precommitment["generator_version"] != generator_version:
        raise CommitRevealError(
            f"Generator version mismatch ({precommitment['generator_version']!r} != {generator_version!r})."
        )
    if precommitment["target_round_id"] != target_round_id:
        raise CommitRevealError(
            f"Cross-round precommitment replay rejected ({precommitment['target_round_id']!r} != {target_round_id!r}).",
            rejection_category="cross_round_replay",
        )
    cand_sha = str(precommitment["candidate_sha256"])
    if not _SHA256_RE.match(cand_sha):
        raise CommitRevealError("Invalid candidate_sha256 in precommitment.")
    if candidate_program.sha256 != cand_sha:
        raise CommitRevealError(
            f"Post-reveal candidate modification rejected: candidate_sha256 {candidate_program.sha256} != {cand_sha}.",
            rejection_category="candidate_tampered",
        )
    nonce = str(precommitment["commitment_nonce"])
    if not _NONCE_RE.match(nonce):
        raise CommitRevealError("Invalid commitment_nonce in precommitment.")
    committed_dt = _parse_utc(str(precommitment["committed_at_utc"]), "committed_at_utc")

    recomputed_body = {
        "schema_version": PRECOMMIT_SCHEMA_VERSION,
        "track_id": precommitment["track_id"],
        "generator_version": precommitment["generator_version"],
        "target_round_id": precommitment["target_round_id"],
        "candidate_sha256": cand_sha,
        "commitment_nonce": nonce,
        "committed_at_utc": precommitment["committed_at_utc"],
    }
    expected_pre = sha256_hex(canonical_json_bytes(recomputed_body))
    if precommitment["precommitment_sha256"] != expected_pre:
        raise CommitRevealError(
            "Precommitment digest mismatch (tampered precommitment record).",
            rejection_category="precommitment_tampered",
        )

    if not isinstance(revealed_seed, str) or len(revealed_seed) < 8:
        raise CommitRevealError("revealed_seed must be a string of at least 8 characters.")
    if revealed_seed in (DEFAULT_PUBLIC_DEV_SEED, DEFAULT_FROZEN_VAL_SEED):
        raise CommitRevealError(
            "fresh_confirmation seed collides with public_dev or frozen_validation seed.",
            rejection_category="seed_collision",
        )

    if seed_commitment_sha256 is not None:
        if not _SHA256_RE.match(seed_commitment_sha256):
            raise CommitRevealError("Invalid seed_commitment_sha256 digest.")
        expected_seed_commit = sha256_hex(
            canonical_json_bytes(
                {
                    "schema_version": SEED_COMMIT_SCHEMA_VERSION,
                    "track_id": track_id,
                    "generator_version": generator_version,
                    "target_round_id": target_round_id,
                    "revealed_seed": revealed_seed,
                }
            )
        )
        if expected_seed_commit != seed_commitment_sha256:
            raise CommitRevealError(
                "Revealed seed does not match committed seed_commitment_sha256.",
                rejection_category="seed_tampered",
            )

    if revealed_at_utc is not None:
        revealed_dt = _parse_utc(revealed_at_utc, "revealed_at_utc")
        if revealed_dt <= committed_dt:
            raise CommitRevealError(
                f"Candidate must be committed strictly prior to seed reveal "
                f"({precommitment['committed_at_utc']} >= {revealed_at_utc}).",
                rejection_category="commit_after_reveal",
            )

    return {
        "verified": True,
        "target_round_id": target_round_id,
        "candidate_sha256": cand_sha,
        "precommitment_sha256": expected_pre,
        "seed_commitment_verified": seed_commitment_sha256 is not None,
        "seed_commitment_sha256": seed_commitment_sha256,
        "revealed_seed_sha256": sha256_hex(revealed_seed),
        "committed_at_utc": precommitment["committed_at_utc"],
        "revealed_at_utc": revealed_at_utc,
    }


# ---------------------------------------------------------------------------
# Deterministic instance generators (`GEN01`..`GEN05`)
# ---------------------------------------------------------------------------


def generate_instances(
    track_id: str,
    partition: str,
    *,
    seed: str | None = None,
    generator_version: str = GENERATOR_VERSION,
) -> list[dict[str, Any]]:
    """Generate deterministic problem instances for one track and partition."""
    if track_id not in SUPPORTED_TRACK_IDS:
        raise ValueError(f"Unknown track_id: {track_id!r}.")
    if partition not in PARTITIONS:
        raise ValueError(f"Unknown partition: {partition!r}.")
    if seed is None:
        if partition == "public_dev":
            seed = DEFAULT_PUBLIC_DEV_SEED
        elif partition == "frozen_validation":
            seed = DEFAULT_FROZEN_VAL_SEED
        else:
            raise CommitRevealError("fresh_confirmation requires an explicit revealed_seed.")

    rng = _derive_rng(track_id, generator_version, partition, seed)
    if partition == "public_dev":
        count = 6
    elif partition == "frozen_validation":
        count = 8
    else:
        count = 8

    instances: list[dict[str, Any]] = []
    for idx in range(count):
        inst_id = f"{track_id}-{partition}-{idx:02d}"
        if track_id == "GEN01":
            lo_n, hi_n = (6, 10) if partition == "public_dev" else ((8, 14) if partition == "frozen_validation" else (10, 16))
            n = rng.randint(lo_n, hi_n)
            # Mix bottlenecks and tall/skinny dimensions so naive L-to-R pays heavily.
            palette = [2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64]
            dims = [rng.choice(palette) for _ in range(n + 1)]
            instances.append({"track_id": track_id, "instance_id": inst_id, "dims": dims})

        elif track_id == "GEN02":
            lo_n, hi_n = (8, 12) if partition == "public_dev" else ((10, 15) if partition == "frozen_validation" else (12, 18))
            num_nodes = rng.randint(lo_n, hi_n)
            num_inputs = max(2, num_nodes // 4)
            sizes = [rng.choice([4, 6, 8, 10, 12, 16]) for _ in range(num_nodes)]
            edges: list[list[int]] = []
            preds: list[list[int]] = [[] for _ in range(num_nodes)]
            for v in range(num_inputs, num_nodes):
                max_p = min(3, v)
                k_p = rng.randint(1, max_p)
                chosen = sorted(rng.sample(range(v), k_p))
                for u in chosen:
                    edges.append([u, v])
                    preds[v].append(u)
            has_succ = {u for u, _ in edges}
            outputs = sorted(v for v in range(num_inputs, num_nodes) if v not in has_succ)
            if not outputs:
                outputs = [num_nodes - 1]
            # Guarantee mathematical feasibility for every node v: sum(size[preds]) + size[v] <= cap.
            min_feasible = max(sizes[v] + sum(sizes[p] for p in preds[v]) for v in range(num_inputs, num_nodes))
            min_feasible = max(min_feasible, max(sizes))
            sram_cap = min_feasible + rng.choice([0, 4, 8, 12, 16])
            instances.append(
                {
                    "track_id": track_id,
                    "instance_id": inst_id,
                    "num_nodes": num_nodes,
                    "node_sizes": sizes,
                    "edges": edges,
                    "inputs": list(range(num_inputs)),
                    "outputs": outputs,
                    "sram_capacity": sram_cap,
                }
            )

        elif track_id == "GEN03":
            if partition == "public_dev":
                num_vars, num_rows = rng.randint(8, 12), rng.randint(6, 10)
            elif partition == "frozen_validation":
                num_vars, num_rows = rng.randint(10, 14), rng.randint(8, 12)
            else:
                num_vars, num_rows = rng.randint(12, 16), rng.randint(9, 14)
            # Embed shared signed motifs across rows so genuine CSE discovers reuse!
            motifs: list[list[tuple[int, int]]] = []
            for _ in range(rng.randint(2, 4)):
                cols = sorted(rng.sample(range(num_vars), rng.randint(2, 3)))
                motifs.append([(c, rng.choice([-1, 1])) for c in cols])
            rows: list[list[list[int]]] = []
            for _ in range(num_rows):
                d: dict[int, int] = {}
                chosen_motifs = rng.sample(motifs, rng.randint(1, min(2, len(motifs))))
                for m in chosen_motifs:
                    flip = rng.choice([-1, 1])
                    for c, sgn in m:
                        d[c] = flip * sgn
                for extra_c in rng.sample(range(num_vars), rng.randint(1, 3)):
                    if extra_c not in d:
                        d[extra_c] = rng.choice([-1, 1])
                if not d:
                    d[0] = 1
                rows.append([[c, d[c]] for c in sorted(d.keys())])
            instances.append(
                {
                    "track_id": track_id,
                    "instance_id": inst_id,
                    "num_vars": num_vars,
                    "rows": rows,
                }
            )

        elif track_id == "GEN04":
            seq_opts = [12, 16, 20, 24] if partition == "public_dev" else ([16, 24, 32] if partition == "frozen_validation" else [20, 28, 32, 36])
            seq_len = rng.choice(seq_opts)
            head_dim = rng.choice([8, 16])
            causal = rng.choice([True, True, False]) if idx % 3 != 2 else False
            if idx % 2 == 0:
                window_size: int | None = rng.choice([4, 6, 8, 12])
                if window_size >= seq_len:
                    window_size = max(4, seq_len // 2)
            else:
                window_size = None
            # Guarantee at least (bq=4, bk=4) fits comfortably or (1, seq_len//2).
            sram_budget = rng.choice([256, 384, 512, 768]) if head_dim == 8 else rng.choice([384, 512, 768, 1024])
            # Defensive minimum so (1, 1) and (2, 2) fit.
            sram_budget = max(sram_budget, 2 * head_dim + 2 * 2 * head_dim + 4)
            overhead = rng.choice([16, 32, 48, 64])
            instances.append(
                {
                    "track_id": track_id,
                    "instance_id": inst_id,
                    "seq_len": seq_len,
                    "head_dim": head_dim,
                    "sram_budget_elems": sram_budget,
                    "causal": causal,
                    "window_size": window_size,
                    "kv_tile_overhead_elems": overhead,
                }
            )

        elif track_id == "GEN05":
            # Width <= 13 keeps bit-sliced exact 0-1 principle proof fast (< 1 ms/instance).
            if partition == "public_dev":
                width = rng.choice([5, 6, 7, 8, 9])
            elif partition == "frozen_validation":
                width = rng.choice([6, 8, 9, 10, 11])
            else:
                width = rng.choice([7, 8, 10, 11, 12])
            if idx % 3 == 0:
                top_k = width
            else:
                top_k = rng.randint(1, max(1, min(width, max(2, width // 2 + 1))))
            instances.append(
                {
                    "track_id": track_id,
                    "instance_id": inst_id,
                    "width": width,
                    "top_k": top_k,
                }
            )

    return instances


# ---------------------------------------------------------------------------
# Independent exact semantic checkers per track
# ---------------------------------------------------------------------------


def verify_gen01_solution(instance: Mapping[str, Any], solution: Mapping[str, Any]) -> dict[str, Any]:
    """Independently check full parenthesisation tree and compute exact scalar mult count."""
    if not isinstance(solution, Mapping) or "splits" not in solution:
        raise VerificationError("GEN01 solution missing 'splits'.")
    dims = [int(x) for x in instance["dims"]]
    n = len(dims) - 1
    splits = solution["splits"]
    if not isinstance(splits, list) or len(splits) != max(0, n - 1):
        raise VerificationError(f"GEN01 expected {max(0, n - 1)} splits, got {type(splits).__name__}.")
    if n <= 1:
        return {"cost": 0, "splits": 0}

    # Replay splits as interval merges; every split [i, k, j] must merge adjacent active [i, k] and [k+1, j].
    active: dict[tuple[int, int], bool] = {(i, i): True for i in range(n)}
    total_cost = 0
    for idx, sp in enumerate(splits):
        if not isinstance(sp, list) or len(sp) != 3 or any(isinstance(x, bool) or not isinstance(x, int) for x in sp):
            raise VerificationError(f"GEN01 split[{idx}] must be [i, k, j] ints.")
        i, k, j = sp
        if not (0 <= i <= k < j < n):
            raise VerificationError(f"GEN01 split[{idx}]={(i, k, j)} out of bounds for n={n}.")
        if (i, k) not in active or (k + 1, j) not in active:
            raise VerificationError(
                f"GEN01 split[{idx}]={(i, k, j)} does not merge two active contiguous intervals."
            )
        del active[(i, k)]
        del active[(k + 1, j)]
        active[(i, j)] = True
        total_cost += dims[i] * dims[k + 1] * dims[j + 1]

    if list(active.keys()) != [(0, n - 1)]:
        raise VerificationError(f"GEN01 final intervals {list(active.keys())} != [(0, {n - 1})].")
    return {"cost": total_cost, "splits": len(splits)}


def verify_gen02_solution(instance: Mapping[str, Any], solution: Mapping[str, Any]) -> dict[str, Any]:
    """Independently simulate SRAM-bounded DAG IO schedule and compute exact IO + remat work."""
    if not isinstance(solution, Mapping) or "instructions" not in solution:
        raise VerificationError("GEN02 solution missing 'instructions'.")
    instrs = solution["instructions"]
    if not isinstance(instrs, list):
        raise VerificationError("GEN02 instructions must be a list.")

    num_nodes = int(instance["num_nodes"])
    sizes = [int(x) for x in instance["node_sizes"]]
    inputs = set(int(x) for x in instance["inputs"])
    outputs = set(int(x) for x in instance["outputs"])
    cap = int(instance["sram_capacity"])
    preds: list[list[int]] = [[] for _ in range(num_nodes)]
    for u, v in instance["edges"]:
        preds[int(v)].append(int(u))

    in_sram: set[int] = set()
    in_hbm: set[int] = set(inputs)
    computed_ever: set[int] = set(inputs)
    stored_outputs: set[int] = set()
    io_bytes = 0
    remat_bytes = 0
    peak_sram = 0

    for idx, ins in enumerate(instrs):
        if not isinstance(ins, Mapping) or "op" not in ins or "node" not in ins:
            raise VerificationError(f"GEN02 instruction[{idx}] malformed.")
        op = ins["op"]
        node = ins["node"]
        if isinstance(node, bool) or not isinstance(node, int) or not (0 <= node < num_nodes):
            raise VerificationError(f"GEN02 instruction[{idx}] invalid node={node!r}.")

        if op == "load":
            if node not in in_hbm:
                raise VerificationError(f"GEN02 instr[{idx}] load({node}) not resident in HBM.")
            if node in in_sram:
                raise VerificationError(f"GEN02 instr[{idx}] redundant load({node}) already in SRAM.")
            in_sram.add(node)
            io_bytes += sizes[node]
        elif op == "compute":
            if node in inputs:
                raise VerificationError(f"GEN02 instr[{idx}] cannot compute input node {node}.")
            if node in in_sram:
                raise VerificationError(f"GEN02 instr[{idx}] compute({node}) already in SRAM.")
            missing_p = [p for p in preds[node] if p not in in_sram]
            if missing_p:
                raise VerificationError(f"GEN02 instr[{idx}] compute({node}) missing SRAM preds {missing_p}.")
            if node in computed_ever:
                remat_bytes += sizes[node]
            computed_ever.add(node)
            in_sram.add(node)
        elif op == "store":
            if node not in in_sram:
                raise VerificationError(f"GEN02 instr[{idx}] store({node}) not resident in SRAM.")
            if node in inputs:
                raise VerificationError(f"GEN02 instr[{idx}] cannot store input node {node}.")
            if node in in_hbm:
                raise VerificationError(f"GEN02 instr[{idx}] redundant store({node}) already in HBM.")
            in_hbm.add(node)
            io_bytes += sizes[node]
            if node in outputs:
                stored_outputs.add(node)
        elif op == "evict":
            if node not in in_sram:
                raise VerificationError(f"GEN02 instr[{idx}] evict({node}) not resident in SRAM.")
            in_sram.remove(node)
        else:
            raise VerificationError(f"GEN02 instr[{idx}] unknown op {op!r}.")

        live = sum(sizes[x] for x in in_sram)
        if live > peak_sram:
            peak_sram = live
        if live > cap:
            raise VerificationError(
                f"GEN02 instr[{idx}] SRAM overflow: {live} > capacity {cap}."
            )

    missing_out = sorted(outputs - stored_outputs)
    if missing_out:
        raise VerificationError(f"GEN02 unstored outputs: {missing_out}.")

    return {
        "cost": io_bytes + remat_bytes,
        "io_bytes": io_bytes,
        "remat_bytes": remat_bytes,
        "peak_sram": peak_sram,
        "instruction_count": len(instrs),
    }


def verify_gen03_solution(instance: Mapping[str, Any], solution: Mapping[str, Any]) -> dict[str, Any]:
    """Independently verify sparse GEMV add/sub/neg DAG via exact symbolic linearity over Z^n."""
    if not isinstance(solution, Mapping) or "nodes" not in solution or "outputs" not in solution:
        raise VerificationError("GEN03 solution missing 'nodes' or 'outputs'.")
    num_vars = int(instance["num_vars"])
    rows = instance["rows"]
    nodes = solution["nodes"]
    outputs = solution["outputs"]
    if not isinstance(nodes, list) or not isinstance(outputs, list):
        raise VerificationError("GEN03 nodes/outputs must be lists.")
    if len(outputs) != len(rows):
        raise VerificationError(f"GEN03 output count {len(outputs)} != expected {len(rows)}.")

    env: dict[str, dict[int, int]] = {f"x{i}": {i: 1} for i in range(num_vars)}

    def _add_vec(a: Mapping[int, int], b: Mapping[int, int], sign_b: int = 1) -> dict[int, int]:
        out = dict(a)
        for k, v in b.items():
            nv = out.get(k, 0) + sign_b * v
            if nv == 0:
                out.pop(k, None)
            else:
                out[k] = nv
        return out

    for idx, nd in enumerate(nodes):
        if not isinstance(nd, Mapping) or not {"id", "op", "args"}.issubset(nd.keys()):
            raise VerificationError(f"GEN03 node[{idx}] malformed.")
        tid = nd["id"]
        op = nd["op"]
        args = nd["args"]
        if not isinstance(tid, str) or not re.match(r"^t(0|[1-9][0-9]*)$", tid):
            raise VerificationError(f"GEN03 node[{idx}] invalid id {tid!r}.")
        if tid in env:
            raise VerificationError(f"GEN03 duplicate node id {tid!r}.")
        if not isinstance(args, list) or any(not isinstance(a, str) for a in args):
            raise VerificationError(f"GEN03 node[{idx}] args must be string refs.")
        for a in args:
            if a not in env:
                raise VerificationError(f"GEN03 node[{idx}] references unknown/future symbol {a!r}.")
        if op == "add":
            if len(args) != 2:
                raise VerificationError(f"GEN03 add expects 2 args, got {len(args)}.")
            env[tid] = _add_vec(env[args[0]], env[args[1]], 1)
        elif op == "sub":
            if len(args) != 2:
                raise VerificationError(f"GEN03 sub expects 2 args, got {len(args)}.")
            env[tid] = _add_vec(env[args[0]], env[args[1]], -1)
        elif op == "neg":
            if len(args) != 1:
                raise VerificationError(f"GEN03 neg expects 1 arg, got {len(args)}.")
            env[tid] = {k: -v for k, v in env[args[0]].items()}
        else:
            raise VerificationError(f"GEN03 unknown op {op!r}.")

    for r_idx, (row, oref) in enumerate(zip(rows, outputs)):
        if not isinstance(oref, str) or oref not in env:
            raise VerificationError(f"GEN03 output[{r_idx}] invalid ref {oref!r}.")
        expected: dict[int, int] = {}
        for col, coeff in row:
            expected[int(col)] = expected.get(int(col), 0) + int(coeff)
            if expected[int(col)] == 0:
                del expected[int(col)]
        if env[oref] != expected:
            raise VerificationError(
                f"GEN03 output[{r_idx}] symbolic mismatch: got {env[oref]}, expected {expected}."
            )

    return {"cost": len(nodes), "ops": len(nodes)}


def _attn_active_range(i: int, seq_len: int, causal: bool, window: int | None) -> tuple[int, int]:
    lo, hi = 0, seq_len
    if causal:
        hi = min(hi, i + 1)
        if window is not None:
            lo = max(lo, i - window + 1)
    elif window is not None:
        lo = max(lo, i - window + 1)
        hi = min(hi, i + window)
    return (lo, max(lo, hi))


def verify_gen04_solution(instance: Mapping[str, Any], solution: Mapping[str, Any]) -> dict[str, Any]:
    """Independently check SRAM limits, exact non-overlapping active mask coverage, and IO+waste cost."""
    if not isinstance(solution, Mapping) or "tiles" not in solution:
        raise VerificationError("GEN04 solution missing 'tiles'.")
    tiles = solution["tiles"]
    if not isinstance(tiles, list):
        raise VerificationError("GEN04 tiles must be a list.")

    seq_len = int(instance["seq_len"])
    head_dim = int(instance["head_dim"])
    sram = int(instance["sram_budget_elems"])
    causal = bool(instance["causal"])
    window = int(instance["window_size"]) if instance["window_size"] is not None else None
    overhead = int(instance["kv_tile_overhead_elems"])

    covered = [[0] * seq_len for _ in range(seq_len)]
    seen_q: set[tuple[int, int]] = set()
    hbm_io = 0
    wasted = 0

    for idx, t in enumerate(tiles):
        if not isinstance(t, Mapping) or not {"q_start", "q_end", "kv_start", "kv_end"}.issubset(t.keys()):
            raise VerificationError(f"GEN04 tile[{idx}] malformed.")
        qs, qe, ks, ke = t["q_start"], t["q_end"], t["kv_start"], t["kv_end"]
        if any(isinstance(v, bool) or not isinstance(v, int) for v in (qs, qe, ks, ke)):
            raise VerificationError(f"GEN04 tile[{idx}] coordinates must be integers.")
        if not (0 <= qs < qe <= seq_len and 0 <= ks < ke <= seq_len):
            raise VerificationError(f"GEN04 tile[{idx}] out of bounds: ({qs},{qe},{ks},{ke}).")
        bq, bk = qe - qs, ke - ks
        need = bq * head_dim + 2 * bk * head_dim + bq * bk
        if need > sram:
            raise VerificationError(f"GEN04 tile[{idx}] SRAM overflow: {need} > {sram}.")

        qr = (qs, qe)
        if qr not in seen_q:
            seen_q.add(qr)
            hbm_io += 2 * bq * head_dim
        hbm_io += 2 * bk * head_dim + overhead

        for q in range(qs, qe):
            lo, hi = _attn_active_range(q, seq_len, causal, window)
            for k in range(ks, ke):
                if lo <= k < hi:
                    if covered[q][k] != 0:
                        raise VerificationError(
                            f"GEN04 overlapping active cell ({q}, {k}) covered by tile[{idx}]."
                        )
                    covered[q][k] = 1
                else:
                    wasted += 1

    for q in range(seq_len):
        lo, hi = _attn_active_range(q, seq_len, causal, window)
        for k in range(lo, hi):
            if covered[q][k] != 1:
                raise VerificationError(f"GEN04 uncovered active attention cell ({q}, {k}).")

    return {
        "cost": hbm_io + wasted,
        "hbm_io": hbm_io,
        "wasted_cells": wasted,
        "tile_count": len(tiles),
    }


def _network_depth(width: int, cmps: Sequence[tuple[int, int]]) -> int:
    wire_d = [0] * width
    for u, v in cmps:
        d = max(wire_d[u], wire_d[v]) + 1
        wire_d[u] = d
        wire_d[v] = d
    return max(wire_d, default=0)


def verify_gen05_solution(instance: Mapping[str, Any], solution: Mapping[str, Any]) -> dict[str, Any]:
    """Independently prove Top-k/sorting comparator network exact over ALL 2^w binary inputs (0-1 principle)."""
    if not isinstance(solution, Mapping) or "comparators" not in solution:
        raise VerificationError("GEN05 solution missing 'comparators'.")
    raw_cmps = solution["comparators"]
    if not isinstance(raw_cmps, list):
        raise VerificationError("GEN05 comparators must be a list.")

    width = int(instance["width"])
    top_k = int(instance["top_k"])
    if width > 16:
        raise VerificationError(f"GEN05 width={width} exceeds exact bit-sliced 0-1 verification ceiling (16).")

    cmps: list[tuple[int, int]] = []
    for idx, pair in enumerate(raw_cmps):
        if (
            not isinstance(pair, list)
            or len(pair) != 2
            or isinstance(pair[0], bool)
            or isinstance(pair[1], bool)
            or not isinstance(pair[0], int)
            or not isinstance(pair[1], int)
        ):
            raise VerificationError(f"GEN05 comparator[{idx}] must be [i, j] ints.")
        i, j = pair
        if not (0 <= i < j < width):
            raise VerificationError(f"GEN05 comparator[{idx}]=[{i}, {j}] invalid for width={width}.")
        cmps.append((i, j))

    # Construct bit-sliced initial wires covering all 2^width binary vectors in parallel.
    total_bits = 1 << width
    wires = [0] * width
    for bit_idx in range(width):
        block = 1 << bit_idx
        pattern = ((1 << block) - 1) << block
        # Repeat 2*block-wide pattern across total_bits.
        val = 0
        period = 2 * block
        # Doubling construction: O(width) bitwise ops!
        chunk = pattern
        span = period
        val = chunk
        while span < total_bits:
            val |= val << span
            span <<= 1
        wires[bit_idx] = val

    for i, j in cmps:
        a, b = wires[i], wires[j]
        wires[i] = a & b
        wires[j] = a | b

    # Verify exact Top-k ascending property across all 2^width binary inputs simultaneously:
    # 1. wires[0] <= wires[1] <= ... <= wires[top_k - 1]
    for p in range(top_k - 1):
        bad = wires[p] & ~wires[p + 1]
        if bad != 0:
            raise VerificationError(
                f"GEN05 Top-{top_k} order violation between wires {p} and {p + 1} (counterexample mask={bad & -bad})."
            )
    # 2. wires[top_k - 1] <= wires[c] for all c >= top_k (transitivity ensures all wires < top_k <= all >= top_k).
    for c in range(top_k, width):
        bad = wires[top_k - 1] & ~wires[c]
        if bad != 0:
            raise VerificationError(
                f"GEN05 Top-{top_k} partition violation: wire {top_k - 1} > wire {c} (counterexample mask={bad & -bad})."
            )

    return {
        "cost": len(cmps),
        "comparators": len(cmps),
        "depth": _network_depth(width, cmps),
        "exhaustive_inputs_checked": total_bits,
    }


def verify_instance_solution(
    track_id: str,
    instance: Mapping[str, Any],
    solution: Mapping[str, Any],
) -> dict[str, Any]:
    if track_id == "GEN01":
        return verify_gen01_solution(instance, solution)
    if track_id == "GEN02":
        return verify_gen02_solution(instance, solution)
    if track_id == "GEN03":
        return verify_gen03_solution(instance, solution)
    if track_id == "GEN04":
        return verify_gen04_solution(instance, solution)
    if track_id == "GEN05":
        return verify_gen05_solution(instance, solution)
    raise ValueError(f"Unknown track_id: {track_id!r}.")


# ---------------------------------------------------------------------------
# Manifest loading & full partition evaluation
# ---------------------------------------------------------------------------


def load_tracks_manifest(path: Path = TRACKS_MANIFEST_PATH) -> dict[str, Any]:
    return json.loads(path.read_text(encoding="utf-8"))


def get_track_entry(track_id: str, manifest: Mapping[str, Any] | None = None) -> dict[str, Any]:
    data = manifest if manifest is not None else load_tracks_manifest()
    for entry in data["tracks"]:
        if entry["track_id"] == track_id:
            return dict(entry)
    raise ValueError(f"Track {track_id!r} not found in manifest.")


def load_program_from_path(path: Path, *, expected_track: str) -> GenAlgoProgram:
    return parse_gen_algo(path.read_bytes(), expected_track=expected_track)


def evaluate_partition(
    *,
    track_id: str,
    partition: str,
    candidate_program: GenAlgoProgram,
    reference_program: GenAlgoProgram | None = None,
    seed: str | None = None,
    generator_version: str = GENERATOR_VERSION,
    gen_op_weight: float | None = None,
    enforce_complexity_bound: bool = True,
    precommitment: Mapping[str, Any] | None = None,
    target_round_id: str | None = None,
    seed_commitment_sha256: str | None = None,
    revealed_at_utc: str | None = None,
    max_steps: int = DEFAULT_MAX_STEPS,
    max_memory_items: int = DEFAULT_MAX_MEMORY_ITEMS,
    max_output_bytes: int = DEFAULT_MAX_OUTPUT_BYTES,
) -> dict[str, Any]:
    """Evaluate a declarative generator across one partition with full accounting and exact checks."""
    if track_id not in SUPPORTED_TRACK_IDS:
        raise ValueError(f"Unknown track_id: {track_id!r}.")
    if partition not in PARTITIONS:
        raise ValueError(f"Unknown partition: {partition!r}.")
    if candidate_program.track_id != track_id:
        raise GeneralisationError(
            f"Candidate track {candidate_program.track_id!r} != requested {track_id!r}."
        )

    commit_receipt: dict[str, Any] | None = None
    if partition == "fresh_confirmation":
        if precommitment is None or target_round_id is None or seed is None:
            raise CommitRevealError(
                "fresh_confirmation requires precommitment, target_round_id, and revealed seed."
            )
        commit_receipt = verify_commit_reveal(
            track_id=track_id,
            generator_version=generator_version,
            target_round_id=target_round_id,
            candidate_program=candidate_program,
            precommitment=precommitment,
            revealed_seed=seed,
            seed_commitment_sha256=seed_commitment_sha256,
            revealed_at_utc=revealed_at_utc,
        )

    track_meta = get_track_entry(track_id)
    if gen_op_weight is None:
        gen_op_weight = float(track_meta["gen_op_weight"])
    if reference_program is None:
        ref_path = REPO_ROOT / track_meta["reference_descriptor"]
        reference_program = load_program_from_path(ref_path, expected_track=track_id)
    elif reference_program.track_id != track_id:
        raise GeneralisationError("Reference program track mismatch.")

    instances = generate_instances(
        track_id, partition, seed=seed, generator_version=generator_version
    )
    instance_set_sha = sha256_hex(canonical_json_bytes(instances))

    complexity_info: dict[str, Any]
    if enforce_complexity_bound:
        complexity_info = check_complexity_against_instances(candidate_program, instances)
    else:
        inst_bytes = len(canonical_json_bytes(instances))
        complexity_info = {
            "descriptor_bytes": candidate_program.descriptor_bytes,
            "param_scalar_count": candidate_program.param_scalar_count,
            "instance_set_bytes": inst_bytes,
            "complexity_ratio": round(candidate_program.descriptor_bytes / max(1, inst_bytes), 6),
            "strictly_smaller": candidate_program.descriptor_bytes < inst_bytes,
        }

    per_instance: list[dict[str, Any]] = []
    cand_costs: list[int] = []
    ref_costs: list[int] = []
    inst_ratios: list[float] = []
    total_gen_ops = 0
    total_ref_gen_ops = 0

    for inst in instances:
        cand_gen = execute_generator(
            candidate_program,
            inst,
            max_steps=max_steps,
            max_memory_items=max_memory_items,
            max_output_bytes=max_output_bytes,
        )
        cand_ver = verify_instance_solution(track_id, inst, cand_gen.solution)

        ref_gen = execute_generator(
            reference_program,
            inst,
            max_steps=max_steps,
            max_memory_items=max_memory_items,
            max_output_bytes=max_output_bytes,
        )
        ref_ver = verify_instance_solution(track_id, inst, ref_gen.solution)

        cc = int(cand_ver["cost"])
        rc = int(ref_ver["cost"])
        ratio = cc / max(1, rc) if rc > 0 else (1.0 if cc == 0 else float(cc))
        cand_costs.append(cc)
        ref_costs.append(rc)
        inst_ratios.append(ratio)
        total_gen_ops += cand_gen.gen_ops
        total_ref_gen_ops += ref_gen.gen_ops

        per_instance.append(
            {
                "instance_id": inst["instance_id"],
                "eval_cost": cc,
                "reference_cost": rc,
                "ratio_vs_reference": round(ratio, 6),
                "gen_ops": cand_gen.gen_ops,
                "reference_gen_ops": ref_gen.gen_ops,
                "combined_score": round(cc + gen_op_weight * cand_gen.gen_ops, 6),
                "peak_memory_items": cand_gen.peak_memory_items,
                "output_bytes": cand_gen.output_bytes,
                "solution_sha256": cand_gen.solution_sha256,
                "verification": cand_ver,
            }
        )

    total_eval_cost = sum(cand_costs)
    total_ref_cost = sum(ref_costs)
    agg_ratio = (
        total_eval_cost / total_ref_cost if total_ref_cost > 0 else (1.0 if total_eval_cost == 0 else float(total_eval_cost))
    )
    combined_total = total_eval_cost + gen_op_weight * total_gen_ops

    return {
        "schema_version": EVAL_REPORT_SCHEMA_VERSION,
        "track_id": track_id,
        "partition": partition,
        "generator_version": generator_version,
        "instance_count": len(instances),
        "instance_set_sha256": instance_set_sha,
        "candidate_algorithm_id": candidate_program.algorithm_id,
        "candidate_sha256": candidate_program.sha256,
        "reference_algorithm_id": reference_program.algorithm_id,
        "reference_sha256": reference_program.sha256,
        "all_instances_valid": True,
        "gen_op_weight": gen_op_weight,
        "metrics": {
            "mean_cost": round(statistics.fmean(cand_costs), 6),
            "median_cost": round(float(statistics.median(cand_costs)), 6),
            "worst_case_cost": max(cand_costs),
            "total_eval_cost": total_eval_cost,
            "total_reference_cost": total_ref_cost,
            "ratio_vs_reference": round(agg_ratio, 6),
            "mean_instance_ratio": round(statistics.fmean(inst_ratios), 6),
            "worst_instance_ratio": round(max(inst_ratios), 6),
            "total_gen_ops": total_gen_ops,
            "total_reference_gen_ops": total_ref_gen_ops,
            "combined_score": round(combined_total, 6),
        },
        "complexity_check": complexity_info,
        "commit_reveal": commit_receipt,
        "proof_scope": PROOF_SCOPE_EMPIRICAL,
        "autonomous_production_optimiser_promotion": AUTONOMOUS_PROMOTION_POLICY,
        "per_instance": per_instance,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Race to Zero declarative generalisable algorithm evaluator (GEN01..GEN05)."
    )
    parser.add_argument("--list-tracks", action="store_true", help="List staged generalisation tracks.")
    parser.add_argument("--track", choices=SUPPORTED_TRACK_IDS, help="Track ID.")
    parser.add_argument("--partition", choices=("public_dev", "frozen_validation"), default="public_dev")
    parser.add_argument("--candidate", type=Path, help="Path to declarative .obean/.sbean candidate.")
    parser.add_argument("--evaluate-all-starters", action="store_true", help="Evaluate baseline & reference for all 5 tracks.")
    parser.add_argument("--json", action="store_true", help="Emit JSON output.")
    args = parser.parse_args(argv)

    manifest = load_tracks_manifest()
    if args.list_tracks:
        if args.json:
            print(json.dumps(manifest, indent=2, sort_keys=True))
        else:
            for t in manifest["tracks"]:
                print(f"{t['track_id']}  [{t['status']}]  {t['title']}  (metric: {t['cost_metric']})")
        return 0

    if args.evaluate_all_starters:
        reports = []
        for t in manifest["tracks"]:
            tid = t["track_id"]
            ref_prog = load_program_from_path(REPO_ROOT / t["reference_descriptor"], expected_track=tid)
            base_prog = load_program_from_path(REPO_ROOT / t["baseline_descriptor"], expected_track=tid)
            for part in ("public_dev", "frozen_validation"):
                reports.append(
                    evaluate_partition(
                        track_id=tid,
                        partition=part,
                        candidate_program=base_prog,
                        reference_program=ref_prog,
                    )
                )
                reports.append(
                    evaluate_partition(
                        track_id=tid,
                        partition=part,
                        candidate_program=ref_prog,
                        reference_program=ref_prog,
                    )
                )
        if args.json:
            print(json.dumps(reports, indent=2, sort_keys=True))
        else:
            for r in reports:
                m = r["metrics"]
                print(
                    f"{r['track_id']} {r['partition']:17s} {r['candidate_algorithm_id']:28s} "
                    f"mean={m['mean_cost']:9.2f} worst={m['worst_case_cost']:7d} "
                    f"ratio={m['ratio_vs_reference']:.3f} gen_ops={m['total_gen_ops']}"
                )
        return 0

    if args.track and args.candidate:
        cand = load_program_from_path(args.candidate, expected_track=args.track)
        report = evaluate_partition(
            track_id=args.track,
            partition=args.partition,
            candidate_program=cand,
        )
        print(json.dumps(report, indent=2, sort_keys=True))
        return 0

    parser.print_help()
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
