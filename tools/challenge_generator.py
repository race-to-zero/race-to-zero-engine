#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Deterministic parameterized challenge generators and Difficulty Ladder (Tier 0–5).

Pure Python 3.12+ stdlib. Every generator:
- Takes an explicit integer `seed`, `generator_version`, and typed parameters.
- Emits a reproducible SHA-256 `generator_digest` binding `(generator_id,
  generator_version, seed, parameters, spec_data)`.
- Produces standard naive/textbook baselines (never weakened) and strictly
  better verified reference `.sbean` v2 candidates (`reference_cost < baseline_cost`).
- Carries complete contract metadata (`difficulty_tier`, `discovery_level`,
  `contract_classification`, `executable_scope_note`, `validity_constraints`,
  `input_domain`, `numerical_model`, `correctness_theorem`, `work_metric`,
  `resource_model`, `verification_strategy`, `lower_bound_strategy`,
  `held_out_confirmation_envelope`).
- Never modifies `challenges/open_races.json` or activates races automatically.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass, field
import hashlib
import json
from pathlib import Path
import random
from typing import Any, Mapping, Sequence

GENERATOR_SCHEMA_VERSION = "rtz-generated-challenge-v1"
DIFFICULTY_TIERS: dict[int, str] = {
    0: "tutorial_onboarding",
    1: "entry_discovery",
    2: "intermediate_combinatorial",
    3: "research_frontier",
    4: "deep_structural",
    5: "open_mathematical_challenge",
}
DISCOVERY_LEVELS: frozenset[str] = frozenset(
    {"level_a_instance", "level_b_family", "level_c_general"}
)
CONTRACT_CLASSIFICATIONS: frozenset[str] = frozenset(
    {
        "complete_problem",
        "mathematical_subproblem",
        "scheduling_abstraction",
        "microbenchmark",
        "tutorial",
    }
)


def _canonical_sha256(obj: Any) -> str:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def _validate_tier_and_level(difficulty_tier: int, discovery_level: str) -> None:
    if type(difficulty_tier) is not int or difficulty_tier not in DIFFICULTY_TIERS:
        raise ValueError(f"difficulty_tier must be an int in 0..5, got {difficulty_tier!r}")
    if discovery_level not in DISCOVERY_LEVELS:
        raise ValueError(
            f"discovery_level must be one of {sorted(DISCOVERY_LEVELS)}, got {discovery_level!r}"
        )


def _toml_str(val: str) -> str:
    return json.dumps(val, ensure_ascii=True)


def _normalize_poly(terms: Sequence[tuple[tuple[int, ...], int]]) -> list[list[Any]]:
    acc: dict[tuple[int, ...], int] = {}
    for mon, coeff in terms:
        if coeff == 0:
            continue
        key = tuple(sorted(mon))
        acc[key] = acc.get(key, 0) + int(coeff)
    return [[list(k), v] for k, v in sorted(acc.items()) if v != 0]


def _poly_add(a: Mapping[tuple[int, ...], int], b: Mapping[tuple[int, ...], int], sign: int = 1) -> dict[tuple[int, ...], int]:
    out = dict(a)
    for k, v in b.items():
        nv = out.get(k, 0) + sign * v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def _poly_mul(a: Mapping[tuple[int, ...], int], b: Mapping[tuple[int, ...], int]) -> dict[tuple[int, ...], int]:
    out: dict[tuple[int, ...], int] = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            key = tuple(sorted(k1 + k2))
            nv = out.get(key, 0) + v1 * v2
            if nv == 0:
                out.pop(key, None)
            else:
                out[key] = nv
    return out


@dataclass(frozen=True)
class GeneratedCase:
    case_id: str
    baseline_cost: int
    reference_cost: int
    spec_data: dict[str, Any]
    shape: dict[str, Any]
    baseline_sbean: str
    reference_sbean: str
    difficulty_tier: int
    notes: str = ""


@dataclass(frozen=True)
class GeneratedChallengePackage:
    race_id: str
    spec_version: int
    title: str
    domain: str
    family: str
    checker_family: str
    alg_block: str
    alg_submode: str | None
    lean_module: str
    lean_theorem: str
    generator_id: str
    generator_version: str
    seed: int
    parameters: dict[str, Any]
    difficulty_tier: int
    discovery_level: str
    contract_classification: str
    executable_scope_note: str
    validity_constraints: list[str]
    input_domain: str
    numerical_model: str
    correctness_theorem: str
    work_metric: str
    resource_model: str
    verification_strategy: str
    lower_bound_strategy: str
    held_out_confirmation_envelope: dict[str, Any]
    cases: tuple[GeneratedCase, ...]
    scope_disclaimer: str | None = None
    generator_digest: str = field(default="", init=False)

    def __post_init__(self) -> None:
        _validate_tier_and_level(self.difficulty_tier, self.discovery_level)
        if self.contract_classification not in CONTRACT_CLASSIFICATIONS:
            raise ValueError(f"Invalid contract_classification: {self.contract_classification!r}")
        if not self.cases:
            raise ValueError("GeneratedChallengePackage must contain at least one case.")
        for c in self.cases:
            if c.reference_cost >= c.baseline_cost:
                raise ValueError(
                    f"Case {c.case_id} violates reference_cost < baseline_cost "
                    f"({c.reference_cost} >= {c.baseline_cost})."
                )
        digest_payload = {
            "generator_id": self.generator_id,
            "generator_version": self.generator_version,
            "race_id": self.race_id,
            "spec_version": self.spec_version,
            "seed": self.seed,
            "parameters": self.parameters,
            "difficulty_tier": self.difficulty_tier,
            "discovery_level": self.discovery_level,
            "cases": [
                {
                    "case_id": c.case_id,
                    "baseline_cost": c.baseline_cost,
                    "reference_cost": c.reference_cost,
                    "spec_data": c.spec_data,
                }
                for c in self.cases
            ],
        }
        object.__setattr__(self, "generator_digest", _canonical_sha256(digest_payload))

    def to_cases_json(self) -> dict[str, Any]:
        return {
            "schema_version": "rtz-challenge-cases-v1",
            "race_id": self.race_id,
            "version": f"v{self.spec_version}",
            "activation_status": "staged_draft",
            "checker_family": self.checker_family,
            "lean_module": self.lean_module,
            "lean_theorem": self.lean_theorem,
            "alg_block": self.alg_block,
            "alg_submode": self.alg_submode,
            "scope_disclaimer": self.scope_disclaimer,
            "generator_id": self.generator_id,
            "generator_version": self.generator_version,
            "generator_digest": self.generator_digest,
            "difficulty_tier": self.difficulty_tier,
            "discovery_level": self.discovery_level,
            "contract_classification": self.contract_classification,
            "executable_scope_note": self.executable_scope_note,
            "held_out_confirmation_envelope": self.held_out_confirmation_envelope,
            "cases": [
                {
                    "case_id": c.case_id,
                    "baseline_cost": c.baseline_cost,
                    "reference_cost": c.reference_cost,
                    "search_space_status": "open",
                    "difficulty_tier": c.difficulty_tier,
                    "spec_data": c.spec_data,
                    "shape": c.shape,
                    "lifecycle_state": "staged_draft",
                    "headroom_status": "HEADROOM_UNKNOWN",
                    "bot_eligible": False,
                    "notes": c.notes,
                }
                for c in self.cases
            ],
        }

    def to_challenge_toml(self) -> str:
        lines = [
            "# Copyright 2026 Race to Zero contributors",
            "# SPDX-License-Identifier: Apache-2.0",
            "# Staged successor generated by tools/challenge_generator.py (NOT active).",
            "",
            'schema_version = "rtz-challenge-package-v1"',
            f"race_id = {_toml_str(self.race_id)}",
            f"version = {_toml_str(f'v{self.spec_version}')}",
            f"title = {_toml_str(self.title)}",
            f"domain = {_toml_str(self.domain)}",
            f"family = {_toml_str(self.family)}",
            'activation_status = "draft"',
            'lifecycle_state = "staged_draft"',
            'headroom_status = "HEADROOM_UNKNOWN"',
            f"difficulty_tier = {self.difficulty_tier}",
            f"discovery_level = {_toml_str(self.discovery_level)}",
            f"generator_id = {_toml_str(self.generator_id)}",
            f"generator_version = {_toml_str(self.generator_version)}",
            f"generator_digest = {_toml_str(self.generator_digest)}",
            f"seed = {self.seed}",
            "",
            "[spec]",
            f"contract_classification = {_toml_str(self.contract_classification)}",
            f"executable_scope_note = {_toml_str(self.executable_scope_note)}",
            f"input_domain = {_toml_str(self.input_domain)}",
            f"numerical_model = {_toml_str(self.numerical_model)}",
            f"resource_model = {_toml_str(self.resource_model)}",
            f"validity_constraints = {json.dumps(self.validity_constraints, ensure_ascii=True)}",
            "",
            "[cost_metric]",
            f"unit = {_toml_str(self.work_metric)}",
            'direction = "minimize"',
            "timing_only = false",
            "",
            "[verification]",
            f"lean_checker_module = {_toml_str(self.lean_module)}",
            f"correctness_theorem = {_toml_str(self.correctness_theorem)}",
            f"verification_strategy = {_toml_str(self.verification_strategy)}",
            f"lower_bound_strategy = {_toml_str(self.lower_bound_strategy)}",
            "",
            "[artifacts]",
            'cases_file = "cases.json"',
            'baseline_spec = "baseline.sbean"',
            'reference_spec = "reference.sbean"',
        ]
        return "\n".join(lines) + "\n"


def write_generated_package(pkg: GeneratedChallengePackage, out_dir: Path) -> Path:
    """Write a complete staged challenge package directory strictly under `out_dir`."""
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "examples").mkdir(exist_ok=True)
    (out_dir / "baselines").mkdir(exist_ok=True)
    (out_dir / "cases.json").write_text(
        json.dumps(pkg.to_cases_json(), indent=2) + "\n", encoding="utf-8"
    )
    (out_dir / "challenge.toml").write_text(pkg.to_challenge_toml(), encoding="utf-8")
    (out_dir / "baseline.sbean").write_text(pkg.cases[0].baseline_sbean, encoding="utf-8")
    (out_dir / "reference.sbean").write_text(pkg.cases[0].reference_sbean, encoding="utf-8")
    for c in pkg.cases:
        (out_dir / "baselines" / f"baseline_{c.case_id}.sbean").write_text(
            c.baseline_sbean, encoding="utf-8"
        )
        (out_dir / "examples" / f"reference_{c.case_id}.sbean").write_text(
            c.reference_sbean, encoding="utf-8"
        )
    readme = "\n".join(
        [
            f"# {pkg.race_id} v{pkg.spec_version} — {pkg.title} (Staged Successor)",
            "",
            f"- Generator: `{pkg.generator_id}` v`{pkg.generator_version}` (seed `{pkg.seed}`)",
            f"- Generator digest: `{pkg.generator_digest}`",
            f"- Difficulty tier: `Tier {pkg.difficulty_tier}` ({DIFFICULTY_TIERS[pkg.difficulty_tier]})",
            f"- Discovery level: `{pkg.discovery_level}`",
            f"- Contract classification: `{pkg.contract_classification}`",
            f"- Executable scope note: {pkg.executable_scope_note}",
            "",
            "Status: STAGED DRAFT ONLY — requires independent Lean 4.14.0 verification and founder review before opening.",
            "",
        ]
    )
    (out_dir / "README.md").write_text(readme, encoding="utf-8")
    return out_dir


def _sbean_header(race_id: str, spec_version: int, case_id: str, parent: str) -> list[str]:
    return [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race_id}",
        f"#@spec_version {spec_version}",
        f"#@case {case_id}",
        f"#@parent {parent}",
    ]


# ---------------------------------------------------------------------------
# 1. LinearTransformGenerator (`linear`)
# ---------------------------------------------------------------------------

def generate_linear_transform_package(
    *,
    race_id: str,
    spec_version: int = 1,
    seed: int = 1001,
    difficulty_tier: int = 2,
    num_inputs: int = 6,
    num_outputs: int = 6,
    title: str = "Generated linear transform",
) -> GeneratedChallengePackage:
    rng = random.Random(seed)
    cases: list[GeneratedCase] = []
    for idx, n in enumerate((num_inputs, min(12, num_inputs + 2), min(16, num_inputs + 4)), start=1):
        cid = f"{race_id}-{idx}"
        # Structured pair-sharing matrix: each row adds 3 entries with shared pairs (x0+x1, x2+x3, ...).
        pairs = max(2, n // 2)
        m = max(num_outputs, pairs)
        W = [[0] * n for _ in range(m)]
        for r in range(m):
            p = r % pairs
            q = (r + 1) % pairs
            W[r][2 * p] = 1
            W[r][2 * p + 1] = 1
            sgn = 1 if (r % 2 == 0 or rng.random() > 0.3) else -1
            W[r][2 * q] += sgn
        # Naive row-by-row baseline (always starts from positive pair entry 2*p).
        base_ops: list[str] = []
        base_outs: list[str] = []
        t = 0
        for r in range(m):
            p = r % pairs
            q = (r + 1) % pairs
            sgn = 1 if W[r][2 * q] > 0 else -1
            op = "add" if sgn > 0 else "sub"
            base_ops.append(f"    node t{t} = add(in[{2*p}], in[{2*p+1}]);")
            t += 1
            base_ops.append(f"    node t{t} = {op}(t{t-1}, in[{2*q}]);")
            base_outs.append(f"t{t}")
            t += 1
        # Reference shares pair sums (x_{2p} + x_{2p+1}).
        ref_ops: list[str] = []
        ref_outs: list[str] = []
        t_ref = 0
        pair_node: dict[int, str] = {}
        for p in range(pairs):
            ref_ops.append(f"    node t{t_ref} = add(in[{2*p}], in[{2*p+1}]);")
            pair_node[p] = f"t{t_ref}"
            t_ref += 1
        for r in range(m):
            p = r % pairs
            q = (r + 1) % pairs
            sgn = 1 if W[r][2 * q] > 0 else -1
            op = "add" if sgn > 0 else "sub"
            ref_ops.append(f"    node t{t_ref} = {op}({pair_node[p]}, in[{2*q}]);")
            ref_outs.append(f"t{t_ref}")
            t_ref += 1
        if len(ref_ops) >= len(base_ops):
            # Add extra pair-reusing row so strict reduction holds for every seed.
            W.append([1 if j in (0, 1, 2, 3) else 0 for j in range(n)])
            base_ops.append(f"    node t{t} = add(in[0], in[1]);"); t += 1
            base_ops.append(f"    node t{t} = add(t{t-1}, in[2]);"); t += 1
            base_ops.append(f"    node t{t} = add(t{t-1}, in[3]);"); base_outs.append(f"t{t}"); t += 1
            ref_ops.append(f"    node t{t_ref} = add({pair_node[0]}, {pair_node[1]});"); ref_outs.append(f"t{t_ref}"); t_ref += 1
            m += 1
        spec_data = {
            "num_inputs": n,
            "matrix_W": W,
            "max_ops": max(32, len(base_ops) + 8),
            "max_l1": 8,
            "cost_metric": "add_sub",
        }
        base_sb = "\n".join(
            _sbean_header(race_id, spec_version, cid, "none")
            + [f"alg {race_id.lower()}_{idx}_base {{", f"  dag expr(inputs: {n}, outputs: {m}) {{", *base_ops, f"    out [{', '.join(base_outs)}];", "  }", "}"]
        ) + "\n"
        ref_sb = "\n".join(
            _sbean_header(race_id, spec_version, cid, "baseline")
            + [f"alg {race_id.lower()}_{idx}_ref {{", f"  dag expr(inputs: {n}, outputs: {m}) {{", *ref_ops, f"    out [{', '.join(ref_outs)}];", "  }", "}"]
        ) + "\n"
        cases.append(
            GeneratedCase(
                case_id=cid,
                baseline_cost=len(base_ops),
                reference_cost=len(ref_ops),
                spec_data=spec_data,
                shape={"num_inputs": n, "num_outputs": m, "max_ops": spec_data["max_ops"]},
                baseline_sbean=base_sb,
                reference_sbean=ref_sb,
                difficulty_tier=min(5, difficulty_tier + (1 if idx == 3 else 0)),
                notes="Shared-pair linear transform instance.",
            )
        )
    return GeneratedChallengePackage(
        race_id=race_id,
        spec_version=spec_version,
        title=title,
        domain="general",
        family="Linear transforms",
        checker_family="ArithmeticCircuit",
        alg_block="dag",
        alg_submode="linear",
        lean_module="RaceToZero.Families.ArithmeticCircuit",
        lean_theorem="RaceToZero.Families.ArithmeticCircuit.checkLinearDAG_sound",
        generator_id="LinearTransformGenerator",
        generator_version="1.0.0",
        seed=seed,
        parameters={"num_inputs": num_inputs, "num_outputs": num_outputs},
        difficulty_tier=difficulty_tier,
        discovery_level="level_b_family",
        contract_classification="mathematical_subproblem",
        executable_scope_note=f"Exact integer LinearDAG transform generated with seed={seed} (cost = add/sub count).",
        validity_constraints=["Sequential DAG nodes", "Exact match on all matrix_W rows", "ops <= max_ops"],
        input_domain="All integer vectors in Z^num_inputs",
        numerical_model="Exact unbounded integer arithmetic",
        correctness_theorem="RaceToZero.Families.ArithmeticCircuit.checkLinearDAG_sound",
        work_metric="add/sub operations",
        resource_model="max_ops <= 256, pure core Lean 4.14.0 symbolic coefficient check",
        verification_strategy="Universal symbolic coefficient matrix equality in pure core Lean 4.14.0",
        lower_bound_strategy="Distinct non-unit rows / integer circuit rank lower bound",
        held_out_confirmation_envelope={"sizes": [num_inputs + 6, num_inputs + 8], "note": "Used for Level B/C generalisation evaluation."},
        cases=tuple(cases),
    )


# ---------------------------------------------------------------------------
# 2. BilinearArithGenerator (`arith`) — coupled open-frontier tensors + legacy H07 v2
# ---------------------------------------------------------------------------

class _CSEDagBuilder:
    """Greedy pair-CSE emitter for exact integer linear combinations (no unary neg)."""

    def __init__(self, n_in: int) -> None:
        self.n_in = n_in
        self.ops: list[tuple[str, str, str, str]] = []
        self.t = 0
        self.pair_cache: dict[tuple[str, str, str], str] = {}

    def _op(self, op: str, a: str, b: str) -> str:
        if op == "add" and b < a:
            a, b = b, a
        key = (op, a, b)
        if key in self.pair_cache:
            return self.pair_cache[key]
        name = f"t{self.t}"
        self.t += 1
        self.ops.append((op, a, b, name))
        self.pair_cache[key] = name
        return name

    def add(self, a: str, b: str) -> str:
        return self._op("add", a, b)

    def sub(self, a: str, b: str) -> str:
        return self._op("sub", a, b)

    def mul(self, a: str, b: str) -> str:
        if b < a:
            a, b = b, a
        return self._op("mul", a, b)

    def format_ops(self) -> list[str]:
        return [f"    node {name} = {op}({a}, {b});" for op, a, b, name in self.ops]

    def build_many(self, exprs: Sequence[Mapping[str, int]]) -> list[tuple[str, int]]:
        cur: list[dict[str, int]] = []
        signs: list[int] = []
        for ex in exprs:
            norm = {k: int(v) for k, v in ex.items() if int(v) != 0}
            if not norm:
                raise ValueError("Empty linear expression in _CSEDagBuilder.")
            if any(v > 0 for v in norm.values()):
                cur.append(dict(norm))
                signs.append(1)
            else:
                cur.append({k: -v for k, v in norm.items()})
                signs.append(-1)
        while any(len(d) > 1 or any(abs(v) > 1 for v in d.values()) for d in cur):
            counts: Counter[tuple[str, str, str]] = Counter()
            for d in cur:
                if len(d) <= 1 and all(abs(v) == 1 for v in d.values()):
                    continue
                pos = sorted(k for k, v in d.items() for _ in range(v) if v > 0)
                neg = sorted(k for k, v in d.items() for _ in range(-v) if v < 0)
                for i in range(len(pos)):
                    for j in range(i + 1, len(pos)):
                        counts[("add", pos[i], pos[j])] += 1
                for p in pos:
                    for n in neg:
                        counts[("sub", p, n)] += 1
                for i in range(len(neg)):
                    for j in range(i + 1, len(neg)):
                        counts[("add", neg[i], neg[j])] += 1
            if not counts:
                raise RuntimeError("No reducible pair left in _CSEDagBuilder.")
            # Deterministic tie-break: frequency, cache reuse, prefer add over sub, lex order.
            best = min(
                counts.items(),
                key=lambda kv: (
                    -kv[1],
                    0 if kv[0] in self.pair_cache else 1,
                    0 if kv[0][0] == "add" else 1,
                    kv[0],
                ),
            )[0]
            op, a, b = best
            vn = self._op(op, a, b)
            for d in cur:
                if op == "add":
                    while (
                        (a != b and d.get(a, 0) > 0 and d.get(b, 0) > 0)
                        or (a == b and d.get(a, 0) >= 2)
                    ):
                        d[a] -= 1
                        d[b] -= 1
                        if d[a] == 0:
                            del d[a]
                        if b in d and d[b] == 0:
                            del d[b]
                        d[vn] = d.get(vn, 0) + 1
                    while (
                        (a != b and d.get(a, 0) < 0 and d.get(b, 0) < 0)
                        or (a == b and d.get(a, 0) <= -2)
                    ):
                        d[a] += 1
                        d[b] += 1
                        if d[a] == 0:
                            del d[a]
                        if b in d and d[b] == 0:
                            del d[b]
                        d[vn] = d.get(vn, 0) - 1
                else:
                    while d.get(a, 0) > 0 and d.get(b, 0) < 0:
                        d[a] -= 1
                        d[b] += 1
                        if d[a] == 0:
                            del d[a]
                        if d[b] == 0:
                            del d[b]
                        d[vn] = d.get(vn, 0) + 1
        out: list[tuple[str, int]] = []
        for d, s in zip(cur, signs):
            if len(d) != 1:
                raise RuntimeError(f"Unreduced expression remained: {d}")
            k, v = next(iter(d.items()))
            if v != 1:
                raise RuntimeError(f"Expected unit coefficient, got {k}: {v}")
            out.append((k, s))
        return out


def _merge_lin(*dicts_with_signs: tuple[Mapping[str, int], int]) -> dict[str, int]:
    out: dict[str, int] = {}
    for d, s in dicts_with_signs:
        for k, v in d.items():
            nv = out.get(k, 0) + s * int(v)
            if nv:
                out[k] = nv
            else:
                out.pop(k, None)
    return out


def _emit_strassen_2x2_exprs(
    A: Sequence[Sequence[Mapping[str, int]]],
    B: Sequence[Sequence[Mapping[str, int]]],
) -> tuple[list[tuple[dict[str, int], dict[str, int]]], list[list[tuple[int, int]]]]:
    a11, a12, a21, a22 = A[0][0], A[0][1], A[1][0], A[1][1]
    b11, b12, b21, b22 = B[0][0], B[0][1], B[1][0], B[1][1]
    prods = [
        (_merge_lin((a11, 1), (a22, 1)), _merge_lin((b11, 1), (b22, 1))),
        (_merge_lin((a21, 1), (a22, 1)), dict(b11)),
        (dict(a11), _merge_lin((b12, 1), (b22, -1))),
        (dict(a22), _merge_lin((b21, 1), (b11, -1))),
        (_merge_lin((a11, 1), (a12, 1)), dict(b22)),
        (_merge_lin((a21, 1), (a11, -1)), _merge_lin((b11, 1), (b12, 1))),
        (_merge_lin((a12, 1), (a22, -1)), _merge_lin((b21, 1), (b22, 1))),
    ]
    cs = [
        [(0, 1), (3, 1), (4, -1), (6, 1)],
        [(2, 1), (4, 1)],
        [(1, 1), (3, 1)],
        [(0, 1), (1, -1), (2, 1), (5, 1)],
    ]
    return prods, cs


def _apply_unimodular_output_mix(
    target_polys: list[list[list[Any]]],
    base_db: _CSEDagBuilder,
    base_outs: list[str],
    ref_db: _CSEDagBuilder,
    ref_outs: list[str],
    *,
    rng: random.Random,
    num_shears: int = 2,
) -> tuple[list[list[list[Any]]], list[str], list[str]]:
    """Apply deterministic invertible output permutation + GL(Z) row-shears (exact rank invariant)."""
    n_out = len(target_polys)
    perm = list(range(n_out))
    rng.shuffle(perm)
    polys = [target_polys[p] for p in perm]
    b_outs = [base_outs[p] for p in perm]
    r_outs = [ref_outs[p] for p in perm]

    def _poly_map(raw: Sequence[Sequence[Any]]) -> dict[tuple[int, ...], int]:
        return {tuple(mon): int(coeff) for mon, coeff in raw}

    def _map_poly(mp: Mapping[tuple[int, ...], int]) -> list[list[Any]]:
        return [[list(k), int(v)] for k, v in sorted(mp.items()) if v != 0]

    for _ in range(min(num_shears, max(0, n_out - 1))):
        dst = rng.randrange(n_out)
        src = (dst + 1 + rng.randrange(n_out - 1)) % n_out
        sgn = rng.choice((1, -1))
        op = "add" if sgn == 1 else "sub"
        b_outs[dst] = base_db._op(op, b_outs[dst], b_outs[src])
        r_outs[dst] = ref_db._op(op, r_outs[dst], r_outs[src])
        polys[dst] = _map_poly(_poly_add(_poly_map(polys[dst]), _poly_map(polys[src]), sign=sgn))
    return polys, b_outs, r_outs


def _build_matmul_sbean_case(
    *,
    race_id: str,
    spec_version: int,
    case_id: str,
    n_in: int,
    n_out: int,
    base_db: _CSEDagBuilder,
    base_outs: list[str],
    ref_db: _CSEDagBuilder,
    ref_outs: list[str],
    target_polys: list[list[list[Any]]],
    base_muls: int,
    ref_muls: int,
    difficulty_tier: int,
    notes: str,
    randomize_rng: random.Random | None = None,
) -> GeneratedCase:
    if randomize_rng is not None:
        target_polys, base_outs, ref_outs = _apply_unimodular_output_mix(
            target_polys,
            base_db,
            base_outs,
            ref_db,
            ref_outs,
            rng=randomize_rng,
            num_shears=2,
        )
    base_ops = base_db.format_ops()
    ref_ops = ref_db.format_ops()
    max_ops = min(160, max(120, len(base_ops) + 16, len(ref_ops) + 24))
    max_add_subs = min(140, max(64, len(ref_ops) - ref_muls + 24, len(base_ops) - base_muls + 24))
    spec_data = {
        "num_inputs": n_in,
        "max_ops": max_ops,
        "max_muls": base_muls + 8,
        "max_add_subs": max_add_subs,
        "max_coeff_abs": 16,
        "target_polys": target_polys,
        "cost_metric": "muls",
    }
    base_sb = "\n".join(
        _sbean_header(race_id, spec_version, case_id, "none")
        + [
            f"alg {race_id.lower()}_v{spec_version}_base {{",
            f"  dag expr(inputs: {n_in}, outputs: {n_out}) {{",
            *base_ops,
            f"    out [{', '.join(base_outs)}];",
            "  }",
            "}",
        ]
    ) + "\n"
    ref_sb = "\n".join(
        _sbean_header(race_id, spec_version, case_id, "baseline")
        + [
            f"alg {race_id.lower()}_v{spec_version}_ref {{",
            f"  dag expr(inputs: {n_in}, outputs: {n_out}) {{",
            *ref_ops,
            f"    out [{', '.join(ref_outs)}];",
            "  }",
            "}",
        ]
    ) + "\n"
    return GeneratedCase(
        case_id=case_id,
        baseline_cost=base_muls,
        reference_cost=ref_muls,
        spec_data=spec_data,
        shape={
            "num_inputs": n_in,
            "num_outputs": n_out,
            "max_ops": max_ops,
            "max_muls": spec_data["max_muls"],
            "cost_metric": "muls",
        },
        baseline_sbean=base_sb,
        reference_sbean=ref_sb,
        difficulty_tier=difficulty_tier,
        notes=notes,
    )


def _build_complex_2x2_matmul_case(
    *,
    race_id: str,
    spec_version: int,
    case_id: str,
    difficulty_tier: int,
    randomize_rng: random.Random | None = None,
) -> GeneratedCase:
    """Coupled complex <2,2,2> matmul over Z[i] (naive 32 muls, Gauss x Strassen 21 muls)."""
    Ar = [[{f"in[{r*2+c}]": 1} for c in range(2)] for r in range(2)]
    Ai = [[{f"in[{4+r*2+c}]": 1} for c in range(2)] for r in range(2)]
    Br = [[{f"in[{8+r*2+c}]": 1} for c in range(2)] for r in range(2)]
    Bi = [[{f"in[{12+r*2+c}]": 1} for c in range(2)] for r in range(2)]

    base_db = _CSEDagBuilder(16)
    base_outs: list[str] = []
    target_polys: list[list[list[Any]]] = []
    for i in range(2):
        for j in range(2):
            p0 = base_db.mul(f"in[{i*2+0}]", f"in[{8+0*2+j}]")
            p1 = base_db.mul(f"in[{i*2+1}]", f"in[{8+1*2+j}]")
            q0 = base_db.mul(f"in[{4+i*2+0}]", f"in[{12+0*2+j}]")
            q1 = base_db.mul(f"in[{4+i*2+1}]", f"in[{12+1*2+j}]")
            base_outs.append(base_db.sub(base_db.add(p0, p1), base_db.add(q0, q1)))
            target_polys.append(
                _normalize_poly(
                    [((i * 2 + k, 8 + k * 2 + j), 1) for k in range(2)]
                    + [((4 + i * 2 + k, 12 + k * 2 + j), -1) for k in range(2)]
                )
            )
    for i in range(2):
        for j in range(2):
            p0 = base_db.mul(f"in[{i*2+0}]", f"in[{12+0*2+j}]")
            p1 = base_db.mul(f"in[{i*2+1}]", f"in[{12+1*2+j}]")
            q0 = base_db.mul(f"in[{4+i*2+0}]", f"in[{8+0*2+j}]")
            q1 = base_db.mul(f"in[{4+i*2+1}]", f"in[{8+1*2+j}]")
            base_outs.append(base_db.add(base_db.add(p0, p1), base_db.add(q0, q1)))
            target_polys.append(
                _normalize_poly(
                    [((i * 2 + k, 12 + k * 2 + j), 1) for k in range(2)]
                    + [((4 + i * 2 + k, 8 + k * 2 + j), 1) for k in range(2)]
                )
            )

    A1 = [[_merge_lin((Ar[r][c], 1), (Ai[r][c], 1)) for c in range(2)] for r in range(2)]
    B2 = [[_merge_lin((Bi[r][c], 1), (Br[r][c], -1)) for c in range(2)] for r in range(2)]
    B3 = [[_merge_lin((Br[r][c], 1), (Bi[r][c], 1)) for c in range(2)] for r in range(2)]
    p1, c1 = _emit_strassen_2x2_exprs(A1, Br)
    p2, c2 = _emit_strassen_2x2_exprs(Ar, B2)
    p3, c3 = _emit_strassen_2x2_exprs(Ai, B3)
    all_p = p1 + p2 + p3
    ref_db = _CSEDagBuilder(16)
    av = ref_db.build_many([s[0] for s in all_p])
    bv = ref_db.build_many([s[1] for s in all_p])
    mv = [(ref_db.mul(va, vb), sa * sb) for (va, sa), (vb, sb) in zip(av, bv)]

    def _cdict(cs: list[list[tuple[int, int]]], off: int) -> list[dict[str, int]]:
        out: list[dict[str, int]] = []
        for spec in cs:
            d: dict[str, int] = {}
            for idx, sgn in spec:
                v, ms = mv[off + idx]
                d[v] = d.get(v, 0) + sgn * ms
            out.append(d)
        return out

    s1, s2, s3 = _cdict(c1, 0), _cdict(c2, 7), _cdict(c3, 14)
    re_exprs = [_merge_lin((s1[k], 1), (s3[k], -1)) for k in range(4)]
    im_exprs = [_merge_lin((s1[k], 1), (s2[k], 1)) for k in range(4)]
    ref_signed = ref_db.build_many(re_exprs + im_exprs)
    if not all(s == 1 for _, s in ref_signed):
        raise RuntimeError("Unexpected negative output sign in complex <2,2,2> matmul.")
    ref_outs = [v for v, _ in ref_signed]

    return _build_matmul_sbean_case(
        race_id=race_id,
        spec_version=spec_version,
        case_id=case_id,
        n_in=16,
        n_out=8,
        base_db=base_db,
        base_outs=base_outs,
        ref_db=ref_db,
        ref_outs=ref_outs,
        target_polys=target_polys,
        base_muls=32,
        ref_muls=21,
        difficulty_tier=difficulty_tier,
        notes="Coupled complex <2,2,2> matmul over Z[i] (naive 32 muls, non-commutative Gauss x Strassen 21 muls).",
        randomize_rng=randomize_rng,
    )


def _build_matmul_3x3_laderman_case(
    *,
    race_id: str,
    spec_version: int,
    case_id: str,
    difficulty_tier: int,
    randomize_rng: random.Random | None = None,
) -> GeneratedCase:
    """Exact <3,3,3> matrix-multiplication tensor (naive 27 muls, Laderman 1976 23 muls)."""
    base_db = _CSEDagBuilder(18)
    base_outs: list[str] = []
    target_polys: list[list[list[Any]]] = []
    for i in range(3):
        for j in range(3):
            p0 = base_db.mul(f"in[{i*3+0}]", f"in[{9+0*3+j}]")
            p1 = base_db.mul(f"in[{i*3+1}]", f"in[{9+1*3+j}]")
            p2 = base_db.mul(f"in[{i*3+2}]", f"in[{9+2*3+j}]")
            base_outs.append(base_db.add(base_db.add(p0, p1), p2))
            target_polys.append(_normalize_poly([((i * 3 + k, 9 + k * 3 + j), 1) for k in range(3)]))

    def _A(i: int, j: int) -> str:
        return f"in[{(i-1)*3+(j-1)}]"

    def _B(i: int, j: int) -> str:
        return f"in[{9+(i-1)*3+(j-1)}]"

    # Exact Laderman (1976) 23-multiplication <3,3,3> decomposition over Z (open optimal rank 19..23).
    lad = [
        ({_A(1,1):1,_A(1,2):1,_A(1,3):1,_A(2,1):-1,_A(2,2):-1,_A(3,2):-1,_A(3,3):-1}, {_B(2,2):1}),
        ({_A(1,1):1,_A(2,1):-1}, {_B(1,2):-1,_B(2,2):1}),
        ({_A(2,2):1}, {_B(1,1):-1,_B(1,2):1,_B(2,1):1,_B(2,2):-1,_B(2,3):-1,_B(3,1):-1,_B(3,3):1}),
        ({_A(1,1):-1,_A(2,1):1,_A(2,2):1}, {_B(1,1):1,_B(1,2):-1,_B(2,2):1}),
        ({_A(2,1):1,_A(2,2):1}, {_B(1,1):-1,_B(1,2):1}),
        ({_A(1,1):1}, {_B(1,1):1}),
        ({_A(1,1):-1,_A(3,1):1,_A(3,2):1}, {_B(1,1):1,_B(1,3):-1,_B(2,3):1}),
        ({_A(1,1):-1,_A(3,1):1}, {_B(1,3):1,_B(2,3):-1}),
        ({_A(3,1):1,_A(3,2):1}, {_B(1,1):-1,_B(1,3):1}),
        ({_A(1,1):1,_A(1,2):1,_A(1,3):1,_A(2,2):-1,_A(2,3):-1,_A(3,1):-1,_A(3,2):-1}, {_B(2,3):1}),
        ({_A(3,2):1}, {_B(1,1):-1,_B(1,3):1,_B(2,1):1,_B(2,2):-1,_B(2,3):-1,_B(3,1):-1,_B(3,2):1}),
        ({_A(1,3):-1,_A(3,2):1,_A(3,3):1}, {_B(2,2):1,_B(3,1):1,_B(3,2):-1}),
        ({_A(1,3):1,_A(3,3):-1}, {_B(2,2):1,_B(3,2):-1}),
        ({_A(1,3):1}, {_B(3,1):1}),
        ({_A(3,2):1,_A(3,3):1}, {_B(3,1):-1,_B(3,2):1}),
        ({_A(1,3):-1,_A(2,2):1,_A(2,3):1}, {_B(2,3):1,_B(3,1):1,_B(3,3):-1}),
        ({_A(1,3):1,_A(2,3):-1}, {_B(2,3):1,_B(3,3):-1}),
        ({_A(2,2):1,_A(2,3):1}, {_B(3,1):-1,_B(3,3):1}),
        ({_A(1,2):1}, {_B(2,1):1}),
        ({_A(2,3):1}, {_B(3,2):1}),
        ({_A(2,1):1}, {_B(1,3):1}),
        ({_A(3,1):1}, {_B(1,2):1}),
        ({_A(3,3):1}, {_B(3,3):1}),
    ]
    ref_db = _CSEDagBuilder(18)
    av = ref_db.build_many([s[0] for s in lad])
    bv = ref_db.build_many([s[1] for s in lad])
    mv = {i: (ref_db.mul(va, vb), sa * sb) for i, ((va, sa), (vb, sb)) in enumerate(zip(av, bv), 1)}
    cs = [
        [6, 14, 19],
        [1, 4, 5, 6, 12, 14, 15],
        [6, 7, 9, 10, 14, 16, 18],
        [2, 3, 4, 6, 14, 16, 17],
        [2, 4, 5, 6, 20],
        [14, 16, 17, 18, 21],
        [6, 7, 8, 11, 12, 13, 14],
        [12, 13, 14, 15, 22],
        [6, 7, 8, 9, 23],
    ]
    ref_signed = ref_db.build_many([{mv[k][0]: mv[k][1] for k in idxs} for idxs in cs])
    if not all(s == 1 for _, s in ref_signed):
        raise RuntimeError("Unexpected negative output sign in Laderman <3,3,3>.")
    ref_outs = [v for v, _ in ref_signed]

    return _build_matmul_sbean_case(
        race_id=race_id,
        spec_version=spec_version,
        case_id=case_id,
        n_in=18,
        n_out=9,
        base_db=base_db,
        base_outs=base_outs,
        ref_db=ref_db,
        ref_outs=ref_outs,
        target_polys=target_polys,
        base_muls=27,
        ref_muls=23,
        difficulty_tier=difficulty_tier,
        notes="Open-frontier <3,3,3> matrix multiplication tensor over Z (naive 27 muls, Laderman 1976 23 muls, optimal rank in 19..23).",
        randomize_rng=randomize_rng,
    )


def _build_matmul_2x4x4_case(
    *,
    race_id: str,
    spec_version: int,
    case_id: str,
    difficulty_tier: int,
    randomize_rng: random.Random | None = None,
) -> GeneratedCase:
    """Coupled <2,4,4> matrix-multiplication tensor (naive 32 muls, Strassen-blocked 28 muls)."""
    base_db = _CSEDagBuilder(24)
    base_outs: list[str] = []
    target_polys: list[list[list[Any]]] = []
    for i in range(2):
        for j in range(4):
            ps = [base_db.mul(f"in[{i*4+k}]", f"in[{8+k*4+j}]") for k in range(4)]
            base_outs.append(base_db.add(base_db.add(ps[0], ps[1]), base_db.add(ps[2], ps[3])))
            target_polys.append(_normalize_poly([((i * 4 + k, 8 + k * 4 + j), 1) for k in range(4)]))

    all_p: list[tuple[dict[str, int], dict[str, int]]] = []
    blk_cs: list[tuple[int, int, list[list[tuple[int, int]]]]] = []
    for kblk in (0, 2):
        Ablk = [[{f"in[{r*4+kblk+c}]": 1} for c in range(2)] for r in range(2)]
        for jblk in (0, 2):
            Bblk = [[{f"in[{8+(kblk+r)*4+jblk+c}]": 1} for c in range(2)] for r in range(2)]
            p, c = _emit_strassen_2x2_exprs(Ablk, Bblk)
            blk_cs.append((jblk, len(all_p), c))
            all_p.extend(p)
    ref_db = _CSEDagBuilder(24)
    av = ref_db.build_many([s[0] for s in all_p])
    bv = ref_db.build_many([s[1] for s in all_p])
    mv = [(ref_db.mul(va, vb), sa * sb) for (va, sa), (vb, sb) in zip(av, bv)]
    c_exprs: list[dict[str, int]] = [{} for _ in range(8)]
    for jblk, off, c in blk_cs:
        for rc, spec in enumerate(c):
            r, cj = rc // 2, rc % 2
            oi = r * 4 + jblk + cj
            for idx, sgn in spec:
                v, ms = mv[off + idx]
                c_exprs[oi][v] = c_exprs[oi].get(v, 0) + sgn * ms
    ref_signed = ref_db.build_many(c_exprs)
    if not all(s == 1 for _, s in ref_signed):
        raise RuntimeError("Unexpected negative output sign in <2,4,4> matmul.")
    ref_outs = [v for v, _ in ref_signed]

    return _build_matmul_sbean_case(
        race_id=race_id,
        spec_version=spec_version,
        case_id=case_id,
        n_in=24,
        n_out=8,
        base_db=base_db,
        base_outs=base_outs,
        ref_db=ref_db,
        ref_outs=ref_outs,
        target_polys=target_polys,
        base_muls=32,
        ref_muls=28,
        difficulty_tier=difficulty_tier,
        notes="Coupled <2,4,4> matrix multiplication tensor over Z (naive 32 muls, Strassen-blocked 28 muls).",
        randomize_rng=randomize_rng,
    )

def _build_coupled_gauss_case(
    *,
    race_id: str,
    spec_version: int,
    case_id: str,
    num_rotations: int,
    difficulty_tier: int,
    notes: str,
    sig_assign: tuple[int, ...] | None = None,
    conj_signs: tuple[int, ...] | None = None,
    weight_order: tuple[int, ...] | None = None,
) -> GeneratedCase:
    """Build exact-over-Z coupled 2D rotation bilinear contraction (`num_rotations` blocks).

    Inputs:
      - signal pair A: `in[0]=a0, in[1]=a1`
      - signal pair B: `in[2]=b0, in[3]=b1`
      - for block k in 0..num_rotations-1: weight pair `(w0, w1)` assigned from `4..4+2k-1`
    Outputs (2 per block):
      - `conj=+1`: `re_k = s0*w0 - s1*w1`, `im_k = s0*w1 + s1*w0`
      - `conj=-1`: `re_k = s0*w0 + s1*w1`, `im_k = s0*w1 - s1*w0`
    Naive baseline: `4 * num_rotations` scalar multiplications.
    Gauss reference: `3 * num_rotations` scalar multiplications (exact over Z, zero division):
      - `conj=+1`: `p1 = s0*(w0+w1)`, `p2 = w0*(s1-s0)`, `p3 = w1*(s0+s1)` -> `(p1-p3, p1+p2)`
      - `conj=-1`: `p1 = s0*(w0+w1)`, `p2 = -w0*(s0+s1)`, `p3 = w1*(s0-s1)` -> `(p1-p3, p1+p2)`
    """
    n_in = 4 + 2 * num_rotations
    n_out = 2 * num_rotations
    s_assign = sig_assign if sig_assign is not None else tuple(k % 2 for k in range(num_rotations))
    c_signs = conj_signs if conj_signs is not None else tuple(1 for _ in range(num_rotations))
    w_order = weight_order if weight_order is not None else tuple(range(num_rotations))

    target_polys: list[list[list[Any]]] = []
    base_ops: list[str] = []
    base_outs: list[str] = []
    ref_ops: list[str] = []
    ref_outs: list[str] = []
    tb = 0
    tr = 0

    # Precompute signal combinations (s1-s0, s0-s1, s0+s1) only as needed for reuse across blocks.
    sig_s1_minus_s0: dict[int, str] = {}
    sig_s0_minus_s1: dict[int, str] = {}
    sig_sum: dict[int, str] = {}
    for sig_idx in sorted(set(s_assign)):
        s0, s1 = 2 * sig_idx, 2 * sig_idx + 1
        need_pos = any(s_assign[k] == sig_idx and c_signs[k] == 1 for k in range(num_rotations))
        need_neg = any(s_assign[k] == sig_idx and c_signs[k] == -1 for k in range(num_rotations))
        if need_pos:
            ref_ops.append(f"    node t{tr} = sub(in[{s1}], in[{s0}]);")
            sig_s1_minus_s0[sig_idx] = f"t{tr}"; tr += 1
        if need_neg:
            ref_ops.append(f"    node t{tr} = sub(in[{s0}], in[{s1}]);")
            sig_s0_minus_s1[sig_idx] = f"t{tr}"; tr += 1
        ref_ops.append(f"    node t{tr} = add(in[{s0}], in[{s1}]);")
        sig_sum[sig_idx] = f"t{tr}"; tr += 1

    for k in range(num_rotations):
        sig_idx = s_assign[k]
        conj = c_signs[k]
        wk = w_order[k]
        s0, s1 = 2 * sig_idx, 2 * sig_idx + 1
        w0, w1 = 4 + 2 * wk, 5 + 2 * wk
        if conj == 1:
            target_polys.append(_normalize_poly([((s0, w0), 1), ((s1, w1), -1)]))
            target_polys.append(_normalize_poly([((s0, w1), 1), ((s1, w0), 1)]))
            # Naive 4-mul baseline.
            base_ops.append(f"    node t{tb} = mul(in[{s0}], in[{w0}]);"); m0 = f"t{tb}"; tb += 1
            base_ops.append(f"    node t{tb} = mul(in[{s1}], in[{w1}]);"); m1 = f"t{tb}"; tb += 1
            base_ops.append(f"    node t{tb} = sub({m0}, {m1});"); base_outs.append(f"t{tb}"); tb += 1
            base_ops.append(f"    node t{tb} = mul(in[{s0}], in[{w1}]);"); m2 = f"t{tb}"; tb += 1
            base_ops.append(f"    node t{tb} = mul(in[{s1}], in[{w0}]);"); m3 = f"t{tb}"; tb += 1
            base_ops.append(f"    node t{tb} = add({m2}, {m3});"); base_outs.append(f"t{tb}"); tb += 1
            # Exact Gauss 3-mul reference.
            ref_ops.append(f"    node t{tr} = add(in[{w0}], in[{w1}]);"); ws = f"t{tr}"; tr += 1
            ref_ops.append(f"    node t{tr} = mul(in[{s0}], {ws});"); p1 = f"t{tr}"; tr += 1
            ref_ops.append(f"    node t{tr} = mul(in[{w0}], {sig_s1_minus_s0[sig_idx]});"); p2 = f"t{tr}"; tr += 1
            ref_ops.append(f"    node t{tr} = mul(in[{w1}], {sig_sum[sig_idx]});"); p3 = f"t{tr}"; tr += 1
            ref_ops.append(f"    node t{tr} = sub({p1}, {p3});"); ref_outs.append(f"t{tr}"); tr += 1
            ref_ops.append(f"    node t{tr} = add({p1}, {p2});"); ref_outs.append(f"t{tr}"); tr += 1
        else:
            target_polys.append(_normalize_poly([((s0, w0), 1), ((s1, w1), 1)]))
            target_polys.append(_normalize_poly([((s0, w1), 1), ((s1, w0), -1)]))
            # Naive 4-mul baseline.
            base_ops.append(f"    node t{tb} = mul(in[{s0}], in[{w0}]);"); m0 = f"t{tb}"; tb += 1
            base_ops.append(f"    node t{tb} = mul(in[{s1}], in[{w1}]);"); m1 = f"t{tb}"; tb += 1
            base_ops.append(f"    node t{tb} = add({m0}, {m1});"); base_outs.append(f"t{tb}"); tb += 1
            base_ops.append(f"    node t{tb} = mul(in[{s0}], in[{w1}]);"); m2 = f"t{tb}"; tb += 1
            base_ops.append(f"    node t{tb} = mul(in[{s1}], in[{w0}]);"); m3 = f"t{tb}"; tb += 1
            base_ops.append(f"    node t{tb} = sub({m2}, {m3});"); base_outs.append(f"t{tb}"); tb += 1
            # Exact conjugate Gauss 3-mul reference: re=p1-p3, im=p1-p2_pos.
            ref_ops.append(f"    node t{tr} = add(in[{w0}], in[{w1}]);"); ws = f"t{tr}"; tr += 1
            ref_ops.append(f"    node t{tr} = mul(in[{s0}], {ws});"); p1 = f"t{tr}"; tr += 1
            ref_ops.append(f"    node t{tr} = mul(in[{w0}], {sig_sum[sig_idx]});"); p2_pos = f"t{tr}"; tr += 1
            ref_ops.append(f"    node t{tr} = mul(in[{w1}], {sig_s0_minus_s1[sig_idx]});"); p3 = f"t{tr}"; tr += 1
            ref_ops.append(f"    node t{tr} = sub({p1}, {p3});"); ref_outs.append(f"t{tr}"); tr += 1
            ref_ops.append(f"    node t{tr} = sub({p1}, {p2_pos});"); ref_outs.append(f"t{tr}"); tr += 1

    base_muls = 4 * num_rotations
    ref_muls = 3 * num_rotations
    max_ops = max(len(base_ops) + 12, len(ref_ops) + 20)
    max_adds = max(base_muls, ref_muls * 2) + 24
    spec_data = {
        "num_inputs": n_in,
        "max_ops": max_ops,
        "max_muls": base_muls + 8,
        "max_add_subs": max_adds,
        "max_coeff_abs": 16,
        "target_polys": target_polys,
        "cost_metric": "muls",
    }
    base_sb = "\n".join(
        _sbean_header(race_id, spec_version, case_id, "none")
        + [f"alg {race_id.lower()}_v{spec_version}_base {{", f"  dag expr(inputs: {n_in}, outputs: {n_out}) {{", *base_ops, f"    out [{', '.join(base_outs)}];", "  }", "}"]
    ) + "\n"
    ref_sb = "\n".join(
        _sbean_header(race_id, spec_version, case_id, "baseline")
        + [f"alg {race_id.lower()}_v{spec_version}_ref {{", f"  dag expr(inputs: {n_in}, outputs: {n_out}) {{", *ref_ops, f"    out [{', '.join(ref_outs)}];", "  }", "}"]
    ) + "\n"
    return GeneratedCase(
        case_id=case_id,
        baseline_cost=base_muls,
        reference_cost=ref_muls,
        spec_data=spec_data,
        shape={
            "num_inputs": n_in,
            "num_outputs": n_out,
            "max_ops": max_ops,
            "max_muls": spec_data["max_muls"],
            "cost_metric": "muls",
        },
        baseline_sbean=base_sb,
        reference_sbean=ref_sb,
        difficulty_tier=difficulty_tier,
        notes=notes,
    )


def generate_bilinear_arith_package(
    *,
    race_id: str,
    spec_version: int = 1,
    seed: int = 2001,
    difficulty_tier: int = 4,
    rotation_counts: tuple[int, int, int] = (3, 4, 5),
    randomize_blocks: bool = False,
    mode: str = "matmul_tensor",
    title: str = "Generated bilinear arithmetic contraction",
) -> GeneratedChallengePackage:
    if mode not in ("matmul_tensor", "coupled_gauss"):
        raise ValueError(f"Invalid bilinear mode: {mode!r}")
    rng = random.Random(seed)
    if mode == "matmul_tensor":
        mix_rng_1 = random.Random(rng.randrange(1 << 62)) if randomize_blocks else None
        mix_rng_2 = random.Random(rng.randrange(1 << 62)) if randomize_blocks else None
        mix_rng_3 = random.Random(rng.randrange(1 << 62)) if randomize_blocks else None
        t_hi = min(5, difficulty_tier + 1)
        cases = (
            _build_complex_2x2_matmul_case(
                race_id=race_id,
                spec_version=spec_version,
                case_id=f"{race_id}-1",
                difficulty_tier=min(5, difficulty_tier),
                randomize_rng=mix_rng_1,
            ),
            _build_matmul_3x3_laderman_case(
                race_id=race_id,
                spec_version=spec_version,
                case_id=f"{race_id}-2",
                difficulty_tier=min(5, max(difficulty_tier, 4)),
                randomize_rng=mix_rng_2,
            ),
            _build_matmul_2x4x4_case(
                race_id=race_id,
                spec_version=spec_version,
                case_id=f"{race_id}-3",
                difficulty_tier=t_hi,
                randomize_rng=mix_rng_3,
            ),
        )
        return GeneratedChallengePackage(
            race_id=race_id,
            spec_version=spec_version,
            title=title,
            domain="general",
            family="Matrix multiplication and bilinear tensors",
            checker_family="ArithmeticCircuit",
            alg_block="dag",
            alg_submode="arith",
            lean_module="RaceToZero.Families.ArithmeticCircuit",
            lean_theorem="RaceToZero.Families.ArithmeticCircuit.checkArithDAG_sound",
            generator_id="BilinearArithGenerator",
            generator_version="2.0.0",
            seed=seed,
            parameters={
                "mode": "matmul_tensor",
                "tensors": ["complex_2x2x2", "matmul_3x3x3", "matmul_2x4x4"],
                "unimodular_mix": bool(randomize_blocks),
            },
            difficulty_tier=difficulty_tier,
            discovery_level="level_b_family",
            contract_classification="mathematical_subproblem",
            executable_scope_note=(
                "Exact integer ArithDAG coupled bilinear matrix-multiplication tensors "
                "(complex <2,2,2> 32->21, <3,3,3> 27->23 Laderman, <2,4,4> 32->28; "
                "cost = scalar multiplications; exact over Z, zero division)."
            ),
            validity_constraints=["Sequential ArithDAG", "Exact multivariate polynomial match over Z", "ops <= max_ops"],
            input_domain="All integer vectors in Z^num_inputs",
            numerical_model="Exact unbounded integer arithmetic",
            correctness_theorem="RaceToZero.Families.ArithmeticCircuit.checkArithDAG_sound",
            work_metric="scalar multiplications",
            resource_model="n_in <= 24, max_ops <= 160 (chunked pure core Lean 4.14.0 at 8 GiB)",
            verification_strategy="Chunked symbolic multivariate polynomial equivalence in pure core Lean 4.14.0",
            lower_bound_strategy="Bilinear tensor / flattening rank lower bounds over Z",
            held_out_confirmation_envelope={"tensors": ["matmul_3x3x4", "matmul_3x4x3"], "note": "Held-out larger coupled tensors."},
            cases=cases,
        )

    built_cases: list[GeneratedCase] = []
    for i, k in enumerate(rotation_counts, start=1):
        sig_assign: tuple[int, ...] | None = None
        conj_signs: tuple[int, ...] | None = None
        weight_order: tuple[int, ...] | None = None
        if randomize_blocks:
            sig_assign = tuple(rng.choice((0, 1)) for _ in range(k))
            conj_signs = tuple(rng.choice((1, -1)) for _ in range(k))
            wo = list(range(k))
            rng.shuffle(wo)
            weight_order = tuple(wo)
        built_cases.append(
            _build_coupled_gauss_case(
                race_id=race_id,
                spec_version=spec_version,
                case_id=f"{race_id}-{i}",
                num_rotations=k,
                difficulty_tier=min(5, difficulty_tier + (1 if i == 3 else 0)),
                notes=f"{k} coupled exact-Z 2D bilinear rotation blocks (naive {4*k} muls, Gauss {3*k} muls).",
                sig_assign=sig_assign,
                conj_signs=conj_signs,
                weight_order=weight_order,
            )
        )
    cases = tuple(built_cases)
    return GeneratedChallengePackage(
        race_id=race_id,
        spec_version=spec_version,
        title=title,
        domain="general",
        family="Scientific computing and signals",
        checker_family="ArithmeticCircuit",
        alg_block="dag",
        alg_submode="arith",
        lean_module="RaceToZero.Families.ArithmeticCircuit",
        lean_theorem="RaceToZero.Families.ArithmeticCircuit.checkArithDAG_sound",
        generator_id="BilinearArithGenerator",
        generator_version="1.0.0",
        seed=seed,
        parameters={"rotation_counts": list(rotation_counts)},
        difficulty_tier=difficulty_tier,
        discovery_level="level_b_family",
        contract_classification="mathematical_subproblem",
        executable_scope_note=(
            f"Exact integer ArithDAG coupled bilinear contraction (rotation counts {list(rotation_counts)}, "
            "cost = scalar multiplications; exact over Z, zero division)."
        ),
        validity_constraints=["Sequential ArithDAG", "Exact multivariate polynomial match over Z", "ops <= max_ops"],
        input_domain="All integer vectors in Z^num_inputs",
        numerical_model="Exact unbounded integer arithmetic",
        correctness_theorem="RaceToZero.Families.ArithmeticCircuit.checkArithDAG_sound",
        work_metric="scalar multiplications",
        resource_model="n_in <= 16, baseline ops <= 100 (chunked pure core Lean 4.14.0 < 5s at 8 GiB)",
        verification_strategy="Chunked symbolic multivariate polynomial equivalence in pure core Lean 4.14.0",
        lower_bound_strategy="Bilinear tensor / flattening rank lower bounds over Z",
        held_out_confirmation_envelope={"rotation_counts": [7, 8], "note": "Held-out larger rotation families."},
        cases=cases,
    )


def generate_h07_v2_successor(seed: int = 20260702) -> GeneratedChallengePackage:
    """Dedicated admitted `H07 v2` bilinear successor (digest pinned to d1f378a2...)."""
    return generate_bilinear_arith_package(
        race_id="H07",
        spec_version=2,
        seed=seed,
        difficulty_tier=3,
        rotation_counts=(4, 5, 6),
        mode="coupled_gauss",
        title="Coupled bilinear cosine-rotation transform (v2)",
    )


def generate_h07_v3_successor(seed: int = 20260703) -> GeneratedChallengePackage:
    """Dedicated open-frontier `H07 v3` coupled matmul-tensor successor (Tier 4–5)."""
    return generate_bilinear_arith_package(
        race_id="H07",
        spec_version=3,
        seed=seed,
        difficulty_tier=4,
        mode="matmul_tensor",
        randomize_blocks=True,
        title="Coupled bilinear matrix-multiplication tensors (v3)",
    )


# ---------------------------------------------------------------------------
# 3. BitwiseSynthesisGenerator (`bitdag`)
# ---------------------------------------------------------------------------

def generate_bitwise_synthesis_package(
    *,
    race_id: str,
    spec_version: int = 1,
    seed: int = 3001,
    difficulty_tier: int = 2,
    cost_mode: str = "nonlinear",
    title: str = "Generated Boolean circuit synthesis",
) -> GeneratedChallengePackage:
    if cost_mode not in ("total", "nonlinear"):
        raise ValueError(f"Invalid cost_mode: {cost_mode!r}")
    rng = random.Random(seed)
    cases: list[GeneratedCase] = []
    for idx, n in enumerate((4, 5, 6), start=1):
        cid = f"{race_id}-{idx}"
        # Seed-varied input wire indices so distinct seeds yield distinct Boolean circuits.
        perm = list(range(n))
        rng.shuffle(perm)
        a, b, c_i, d = perm[0], perm[1], perm[2], perm[3]
        m = 3
        targets: list[list[bool]] = [[], [], []]
        for mask in range(1 << n):
            bits = [((mask >> i) & 1) == 1 for i in range(n)]
            targets[0].append((bits[a] and bits[b]) ^ (bits[a] and bits[c_i]))
            targets[1].append((bits[a] or bits[b]) and (bits[a] or bits[c_i]))
            targets[2].append(bits[d] ^ (bits[a] and bits[b]))

        base_ops = [
            f"    t0 = and(x{a}, x{b});",
            f"    t1 = and(x{a}, x{c_i});",
            "    t2 = xor(t0, t1);",
            f"    t3 = or(x{a}, x{b});",
            f"    t4 = or(x{a}, x{c_i});",
            "    t5 = and(t3, t4);",
            f"    t6 = and(x{a}, x{b});",
            f"    t7 = xor(x{d}, t6);",
        ]
        ref_ops = [
            f"    t0 = xor(x{b}, x{c_i});",
            f"    t1 = and(x{a}, t0);",
            f"    t2 = and(x{b}, x{c_i});",
            f"    t3 = or(x{a}, t2);",
            f"    t4 = and(x{a}, x{b});",
            f"    t5 = xor(x{d}, t4);",
        ]
        b_cost = len(base_ops) if cost_mode == "total" else 6
        r_cost = len(ref_ops) if cost_mode == "total" else 4
        spec_data = {
            "num_inputs": n,
            "num_outputs": m,
            "max_ops": 64,
            "cost_mode": cost_mode,
            "target_truth_tables": targets,
        }
        base_sb = "\n".join(
            _sbean_header(race_id, spec_version, cid, "none")
            + ["alg main {", f"  bitdag main(inputs: {n}, outputs: {m}, cost_mode: {cost_mode}) {{", *base_ops, "    out[0] = t2;", "    out[1] = t5;", "    out[2] = t7;", "  }", "}"]
        ) + "\n"
        ref_sb = "\n".join(
            _sbean_header(race_id, spec_version, cid, "baseline")
            + ["alg main {", f"  bitdag main(inputs: {n}, outputs: {m}, cost_mode: {cost_mode}) {{", *ref_ops, "    out[0] = t1;", "    out[1] = t3;", "    out[2] = t5;", "  }", "}"]
        ) + "\n"
        cases.append(
            GeneratedCase(
                case_id=cid,
                baseline_cost=b_cost,
                reference_cost=r_cost,
                spec_data=spec_data,
                shape={"num_inputs": n, "num_outputs": m, "cost_mode": cost_mode},
                baseline_sbean=base_sb,
                reference_sbean=ref_sb,
                difficulty_tier=min(5, difficulty_tier + (1 if idx == 3 else 0)),
                notes=f"Exhaustive 2^{n} Boolean synthesis instance ({cost_mode}).",
            )
        )
    return GeneratedChallengePackage(
        race_id=race_id,
        spec_version=spec_version,
        title=title,
        domain="general",
        family="Bitwise logic synthesis",
        checker_family="BitwiseCircuit",
        alg_block="bitdag",
        alg_submode=cost_mode,
        lean_module="RaceToZero.Families.BitwiseCircuit",
        lean_theorem="RaceToZero.Families.BitwiseCircuit.checkBitDAG_sound",
        generator_id="BitwiseSynthesisGenerator",
        generator_version="1.0.0",
        seed=seed,
        parameters={"cost_mode": cost_mode},
        difficulty_tier=difficulty_tier,
        discovery_level="level_b_family",
        contract_classification="mathematical_subproblem",
        executable_scope_note=f"Exact Boolean DAG synthesis over all 2^N inputs (cost_mode={cost_mode}, seed={seed}).",
        validity_constraints=["1<=N<=8", "1<=M<=16", "0<=ops<=256", "Sequential t0,t1,..."],
        input_domain="All Boolean vectors in {0,1}^N",
        numerical_model="Exact GF(2) / Boolean logic",
        correctness_theorem="RaceToZero.Families.BitwiseCircuit.checkBitDAG_sound",
        work_metric="total gates" if cost_mode == "total" else "nonlinear AND/OR gates",
        resource_model="Exhaustive 2^N truth-table check in pure core Lean 4.14.0",
        verification_strategy="Universal truth-table equivalence via RaceToZero.Families.BitwiseCircuit.checkBitDAG_sound",
        lower_bound_strategy="Multiplicative complexity / Boyar-Peralta lower bounds",
        held_out_confirmation_envelope={"num_inputs": [7, 8], "note": "Larger Boolean families for confirmation."},
        cases=tuple(cases),
    )


# ---------------------------------------------------------------------------
# 4. MemoryPebblingGenerator (`memsched`)
# ---------------------------------------------------------------------------

def generate_memory_pebbling_package(
    *,
    race_id: str,
    spec_version: int = 1,
    seed: int = 4001,
    difficulty_tier: int = 3,
    allow_recompute: bool = True,
    title: str = "Generated memory pebbling schedule",
) -> GeneratedChallengePackage:
    cases: list[GeneratedCase] = []
    for idx, cap in enumerate((3, 4, 4), start=1):
        cid = f"{race_id}-{idx}"
        # Simple diamond-chain DAG where keeping node 0 resident saves a reload.
        nodes = [
            {"id": 0, "deps": [], "is_input": True, "is_output": False},
            {"id": 1, "deps": [], "is_input": True, "is_output": False},
            {"id": 2, "deps": [0, 1], "is_input": False, "is_output": True},
            {"id": 3, "deps": [0, 2], "is_input": False, "is_output": True},
        ]
        # Naive evict-after-use baseline reloads node 0 twice (3 loads, 2 stores).
        base_instrs = [
            "    load(0);", "    load(1);", "    compute(2);", "    store(2);",
            "    evict(2);", "    evict(0);", "    evict(1);",
            "    load(0);", "    load(2);", "    compute(3);", "    store(3);",
        ]
        # Reference keeps 0 and 2 resident (2 loads, 2 stores).
        ref_instrs = [
            "    load(0);", "    load(1);", "    compute(2);", "    store(2);",
            "    evict(1);", "    compute(3);", "    store(3);",
        ]
        spec_data = {
            "num_nodes": len(nodes),
            "capacity": cap,
            "allow_recompute": allow_recompute,
            "max_instrs": 64,
            "load_cost": 2,
            "store_cost": 2,
            "recompute_cost": 1,
            "nodes": nodes,
        }
        base_sb = "\n".join(
            _sbean_header(race_id, spec_version, cid, "none")
            + ["alg main {", f"  memsched main(capacity: {cap}, allow_recompute: {'true' if allow_recompute else 'false'}) {{", *base_instrs, "  }", "}"]
        ) + "\n"
        ref_sb = "\n".join(
            _sbean_header(race_id, spec_version, cid, "baseline")
            + ["alg main {", f"  memsched main(capacity: {cap}, allow_recompute: {'true' if allow_recompute else 'false'}) {{", *ref_instrs, "  }", "}"]
        ) + "\n"
        cases.append(
            GeneratedCase(
                case_id=cid,
                baseline_cost=3 * 2 + 2 * 2,
                reference_cost=2 * 2 + 2 * 2,
                spec_data=spec_data,
                shape={"num_nodes": len(nodes), "capacity": cap, "allow_recompute": allow_recompute},
                baseline_sbean=base_sb,
                reference_sbean=ref_sb,
                difficulty_tier=min(5, difficulty_tier + (1 if idx == 3 else 0)),
                notes="Memory pebbling residency schedule.",
            )
        )
    return GeneratedChallengePackage(
        race_id=race_id,
        spec_version=spec_version,
        title=title,
        domain="ml",
        family="Memory and scheduling",
        checker_family="MemorySchedule",
        alg_block="memsched",
        alg_submode="recompute" if allow_recompute else "no_recompute",
        lean_module="RaceToZero.Families.MemorySchedule",
        lean_theorem="RaceToZero.Families.MemorySchedule.checkMemSchedule_sound",
        generator_id="MemoryPebblingGenerator",
        generator_version="1.0.0",
        seed=seed,
        parameters={"allow_recompute": allow_recompute},
        difficulty_tier=difficulty_tier,
        discovery_level="level_b_family",
        contract_classification="scheduling_abstraction",
        executable_scope_note=f"Abstract DAG memory pebbling schedule (allow_recompute={allow_recompute}, seed={seed}).",
        validity_constraints=["1<=C<=64", "1<=instrs<=512", "0<=id<=255", "All outputs stored"],
        input_domain="Valid instruction sequences over the frozen DAG",
        numerical_model="Exact discrete fast-memory residency model",
        correctness_theorem="RaceToZero.Families.MemorySchedule.checkMemSchedule_sound",
        work_metric="load_cost*loads + store_cost*stores + recompute_cost*extra_computes",
        resource_model="Pure core Lean 4.14.0 ValidMemTrace replay",
        verification_strategy="Step-by-step residency, capacity, and dependency verification in Lean 4.14.0",
        lower_bound_strategy="Red-blue pebbling / cut-width lower bounds",
        held_out_confirmation_envelope={"num_nodes": [24, 36], "note": "Deep DAGs for scaling evaluation."},
        cases=tuple(cases),
        scope_disclaimer="Abstract scheduling/pebbling model only; does not benchmark device SRAM/HBM bandwidth.",
    )


# ---------------------------------------------------------------------------
# 5. PermutationCacheGenerator (`perm_schedule`)
# ---------------------------------------------------------------------------

def _lru_misses(row_cols: Sequence[Sequence[int]], order: Sequence[int], cap: int) -> int:
    cache: list[int] = []
    misses = 0
    for r in order:
        for col in row_cols[r]:
            if col in cache:
                cache.remove(col)
                cache.append(col)
            else:
                misses += 1
                if len(cache) >= cap:
                    cache.pop(0)
                cache.append(col)
    return misses


def generate_permutation_cache_package(
    *,
    race_id: str,
    spec_version: int = 1,
    seed: int = 5001,
    difficulty_tier: int = 2,
    title: str = "Generated permutation cache schedule",
) -> GeneratedChallengePackage:
    rng = random.Random(seed)
    cases: list[GeneratedCase] = []
    for idx, (rows, cap) in enumerate(((12, 4), (16, 5), (20, 5)), start=1):
        cid = f"{race_id}-{idx}"
        # Two alternating hot clusters so identity order thrashes and grouped order reuses cache!
        row_cols = [
            [(0, 1, 2) if r % 2 == 0 else (3, 4, 5)][0]
            for r in range(rows)
        ]
        # Add deterministic small noise column for realism.
        row_cols = [sorted(set(cols) | {6 + (rng.randrange(2) if r % 4 == 0 else 0)}) if r % 4 == 0 else list(cols) for r, cols in enumerate(row_cols)]
        base_order = list(range(rows))
        ref_order = [r for r in range(rows) if r % 2 == 0] + [r for r in range(rows) if r % 2 == 1]
        b_cost = _lru_misses(row_cols, base_order, cap)
        r_cost = _lru_misses(row_cols, ref_order, cap)
        spec_data = {
            "num_rows": rows,
            "cache_capacity": cap,
            "row_accesses": row_cols,
            "cost_metric": "cache_misses",
        }
        base_sb = "\n".join(
            _sbean_header(race_id, spec_version, cid, "none")
            + [f"alg {race_id.lower()}_{idx}_base {{", f"  perm row_order[{rows}] = {base_order};", f"  schedule cache_sched(rows: {rows}) {{", "    visit row_order;", "    restore identity;", "  }", "}"]
        ) + "\n"
        ref_sb = "\n".join(
            _sbean_header(race_id, spec_version, cid, "baseline")
            + [f"alg {race_id.lower()}_{idx}_ref {{", f"  perm row_order[{rows}] = {ref_order};", f"  schedule cache_sched(rows: {rows}) {{", "    visit row_order;", "    restore identity;", "  }", "}"]
        ) + "\n"
        cases.append(
            GeneratedCase(
                case_id=cid,
                baseline_cost=b_cost,
                reference_cost=r_cost,
                spec_data=spec_data,
                shape={"num_rows": rows, "cache_capacity": cap},
                baseline_sbean=base_sb,
                reference_sbean=ref_sb,
                difficulty_tier=min(5, difficulty_tier + (1 if idx == 3 else 0)),
                notes="Alternating-cluster LRU cache permutation instance.",
            )
        )
    return GeneratedChallengePackage(
        race_id=race_id,
        spec_version=spec_version,
        title=title,
        domain="general",
        family="Memory and cache layouts",
        checker_family="PermutationCache",
        alg_block="perm_schedule",
        alg_submode=None,
        lean_module="RaceToZero.Families.PermutationCache",
        lean_theorem="RaceToZero.Families.PermutationCache.checkPermCache_sound",
        generator_id="PermutationCacheGenerator",
        generator_version="1.0.0",
        seed=seed,
        parameters={"rows_schedule": [12, 16, 20]},
        difficulty_tier=difficulty_tier,
        discovery_level="level_b_family",
        contract_classification="scheduling_abstraction",
        executable_scope_note=f"Exact LRU block-read permutation scheduling (seed={seed}).",
        validity_constraints=["Bijection on 0..num_rows-1", "Row internal order preserved"],
        input_domain="All permutations of 0..num_rows-1",
        numerical_model="Exact discrete fully associative LRU cache",
        correctness_theorem="RaceToZero.Families.PermutationCache.checkPermCache_sound",
        work_metric="LRU cache misses",
        resource_model="Pure core Lean 4.14.0 exact LRU trace simulation",
        verification_strategy="Permutation bijection and LRU miss count replay in Lean 4.14.0",
        lower_bound_strategy="Distinct block count / hypergraph min-cut lower bounds",
        held_out_confirmation_envelope={"num_rows": [64, 128], "note": "Large clustered matrices."},
        cases=tuple(cases),
        scope_disclaimer="Exact discrete LRU cache model only; does not benchmark hardware DRAM latency.",
    )


# ---------------------------------------------------------------------------
# 6. TropicalCircuitGenerator (`tropdag`)
# ---------------------------------------------------------------------------

def generate_tropical_circuit_package(
    *,
    race_id: str,
    spec_version: int = 1,
    seed: int = 6001,
    difficulty_tier: int = 2,
    semiring: str = "min_plus",
    title: str = "Generated tropical circuit",
) -> GeneratedChallengePackage:
    if semiring not in ("min_plus", "max_plus"):
        raise ValueError(f"Invalid semiring: {semiring!r}")
    op_name = "min" if semiring == "min_plus" else "max"
    cases: list[GeneratedCase] = []
    for idx, n in enumerate((4, 5, 6), start=1):
        cid = f"{race_id}-{idx}"
        # Shared shifted prefix: out[0] = op(x0+1, x1+2, x2+3), out[1] = op(x0+1, x1+2, x3+4), out[2] = op(x0+1, x1+2, x_{n-1}+5)
        W: list[list[int | None]] = [
            [1 if j == 0 else (2 if j == 1 else (3 if j == 2 else None)) for j in range(n)],
            [1 if j == 0 else (2 if j == 1 else (4 if j == 3 else None)) for j in range(n)],
            [1 if j == 0 else (2 if j == 1 else (5 if j == n - 1 else None)) for j in range(n)],
        ]
        # Naive: recomputes x0+1, x1+2, and op(x0+1, x1+2) in every row (15 ops).
        base_ops = [
            "    t0 = add(x0, 1);", "    t1 = add(x1, 2);", "    t2 = add(x2, 3);",
            f"    t3 = {op_name}(t0, t1);", f"    t4 = {op_name}(t3, t2);",
            "    t5 = add(x0, 1);", "    t6 = add(x1, 2);", "    t7 = add(x3, 4);",
            f"    t8 = {op_name}(t5, t6);", f"    t9 = {op_name}(t8, t7);",
            "    t10 = add(x0, 1);", "    t11 = add(x1, 2);", f"    t12 = add(x{n-1}, 5);",
            f"    t13 = {op_name}(t10, t11);", f"    t14 = {op_name}(t13, t12);",
        ]
        # Reference shares x0+1, x1+2, and op(t0, t1) (9 ops).
        ref_ops = [
            "    t0 = add(x0, 1);", "    t1 = add(x1, 2);", f"    t2 = {op_name}(t0, t1);",
            "    t3 = add(x2, 3);", f"    t4 = {op_name}(t2, t3);",
            "    t5 = add(x3, 4);", f"    t6 = {op_name}(t2, t5);",
            f"    t7 = add(x{n-1}, 5);", f"    t8 = {op_name}(t2, t7);",
        ]
        spec_data = {
            "num_inputs": n,
            "num_outputs": 3,
            "max_ops": 64,
            "max_const_abs": 100,
            "semiring": semiring,
            "matrix_W": W,
        }
        base_sb = "\n".join(
            _sbean_header(race_id, spec_version, cid, "none")
            + ["alg main {", f"  tropdag main(inputs: {n}, outputs: 3, semiring: {semiring}) {{", *base_ops, "    out[0] = t4;", "    out[1] = t9;", "    out[2] = t14;", "  }", "}"]
        ) + "\n"
        ref_sb = "\n".join(
            _sbean_header(race_id, spec_version, cid, "baseline")
            + ["alg main {", f"  tropdag main(inputs: {n}, outputs: 3, semiring: {semiring}) {{", *ref_ops, "    out[0] = t4;", "    out[1] = t6;", "    out[2] = t8;", "  }", "}"]
        ) + "\n"
        cases.append(
            GeneratedCase(
                case_id=cid,
                baseline_cost=len(base_ops),
                reference_cost=len(ref_ops),
                spec_data=spec_data,
                shape={"num_inputs": n, "num_outputs": 3, "semiring": semiring},
                baseline_sbean=base_sb,
                reference_sbean=ref_sb,
                difficulty_tier=min(5, difficulty_tier + (1 if idx == 3 else 0)),
                notes=f"Tropical {semiring} matrix-vector DAG.",
            )
        )
    thm = (
        "RaceToZero.Families.TropicalCircuit.checkMinPlusDAG_sound"
        if semiring == "min_plus"
        else "RaceToZero.Families.TropicalCircuit.checkMaxPlusDAG_sound"
    )
    return GeneratedChallengePackage(
        race_id=race_id,
        spec_version=spec_version,
        title=title,
        domain="general",
        family="Tropical and graph algebra",
        checker_family="TropicalCircuit",
        alg_block="tropdag",
        alg_submode=semiring,
        lean_module="RaceToZero.Families.TropicalCircuit",
        lean_theorem=thm,
        generator_id="TropicalCircuitGenerator",
        generator_version="1.0.0",
        seed=seed,
        parameters={"semiring": semiring},
        difficulty_tier=difficulty_tier,
        discovery_level="level_b_family",
        contract_classification="mathematical_subproblem",
        executable_scope_note=f"Exact {semiring} tropical DAG over all Z^N (seed={seed}, cost = op count).",
        validity_constraints=["1<=N<=16", "1<=M<=16", "0<=ops<=256", "-10000<=const<=10000"],
        input_domain="All integer vectors in Z^N",
        numerical_model=f"Exact {semiring} semiring with integer offsets",
        correctness_theorem=thm,
        work_metric="tropical ops",
        resource_model="Impulse-matrix linearity check in pure core Lean 4.14.0",
        verification_strategy="Universal equivalence over all Z^N via finite tropical impulse matrix",
        lower_bound_strategy="Distinct shifted-row / tropical rank lower bounds",
        held_out_confirmation_envelope={"num_inputs": [10, 16], "note": "Larger tropical matrices."},
        cases=tuple(cases),
    )


# ---------------------------------------------------------------------------
# 7. CommScheduleGenerator (`commsched`) — matches #610 exact syntax
# ---------------------------------------------------------------------------

def generate_comm_schedule_package(
    *,
    race_id: str,
    spec_version: int = 1,
    seed: int = 7001,
    difficulty_tier: int = 3,
    title: str = "Generated collective communication schedule",
) -> GeneratedChallengePackage:
    cases: list[GeneratedCase] = []
    for idx, ranks in enumerate((4, 4, 8), start=1):
        cid = f"{race_id}-{idx}"
        chunks = 1
        alpha = 1
        port_limit = 1 if idx < 3 else 2
        edges = [[u, v, 1] for u in range(ranks) for v in range(ranks) if u != v]
        init_masks = [[1 << r] for r in range(ranks)]
        full = (1 << ranks) - 1
        target_masks = [[full] for _ in range(ranks)]

        # Naive sequential gather-to-0 then broadcast (2*(ranks-1) rounds + 2*(ranks-1) transfers).
        base_rounds: list[str] = []
        for r in range(1, ranks):
            base_rounds.append(f"    round {{\n      reduce {r} -> 0 chunk 0;\n    }}")
        for r in range(1, ranks):
            base_rounds.append(f"    round {{\n      send 0 -> {r} chunk 0;\n    }}")
        base_cost = alpha * 2 * (ranks - 1) + 2 * (ranks - 1)

        # Recursive doubling / butterfly AllReduce in log2(ranks) rounds!
        ref_rounds: list[str] = []
        n_rounds = 0
        dist = 1
        while dist < ranks:
            stmts = [f"      reduce {r ^ dist} -> {r} chunk 0;" for r in range(ranks)]
            ref_rounds.append("    round {\n" + "\n".join(stmts) + "\n    }")
            dist *= 2
            n_rounds += 1
        # With port_limit=1, each rank does 1 send + 1 recv per round in butterfly!
        ref_cost = alpha * n_rounds + n_rounds * ranks

        spec_data = {
            "num_ranks": ranks,
            "num_chunks": chunks,
            "edges": edges,
            "port_limit": port_limit,
            "max_rounds": max(16, 2 * ranks + 4),
            "max_transfers": max(64, 4 * ranks * ranks),
            "alpha": alpha,
            "init_masks": init_masks,
            "target_masks": target_masks,
        }
        base_sb = "\n".join(
            _sbean_header(race_id, spec_version, cid, "none")
            + ["alg main {", f"  commsched plan(ranks: {ranks}, chunks: {chunks}) {{", *base_rounds, "  }", "}"]
        ) + "\n"
        ref_sb = "\n".join(
            _sbean_header(race_id, spec_version, cid, "baseline")
            + ["alg main {", f"  commsched plan(ranks: {ranks}, chunks: {chunks}) {{", *ref_rounds, "  }", "}"]
        ) + "\n"
        cases.append(
            GeneratedCase(
                case_id=cid,
                baseline_cost=base_cost,
                reference_cost=ref_cost,
                spec_data=spec_data,
                shape={"num_ranks": ranks, "num_chunks": chunks, "port_limit": port_limit, "alpha": alpha},
                baseline_sbean=base_sb,
                reference_sbean=ref_sb,
                difficulty_tier=min(5, difficulty_tier + (1 if idx == 3 else 0)),
                notes=f"{ranks}-rank AllReduce (naive star vs recursive doubling).",
            )
        )
    return GeneratedChallengePackage(
        race_id=race_id,
        spec_version=spec_version,
        title=title,
        domain="ml",
        family="Distributed collectives",
        checker_family="CommunicationSchedule",
        alg_block="commsched",
        alg_submode=None,
        lean_module="RaceToZero.Families.CommunicationSchedule",
        lean_theorem="RaceToZero.Families.CommunicationSchedule.checkCommSchedule_sound",
        generator_id="CommScheduleGenerator",
        generator_version="1.0.0",
        seed=seed,
        parameters={"ranks_schedule": [4, 4, 8]},
        difficulty_tier=difficulty_tier,
        discovery_level="level_b_family",
        contract_classification="scheduling_abstraction",
        executable_scope_note=f"Exact BSP collective communication schedule (seed={seed}, cost = alpha*rounds + edge_cost).",
        validity_constraints=["2<=ranks<=16", "1<=chunks<=32", "Disjoint reduce masks", "port_limit respected"],
        input_domain="All initial rank/chunk value assignments over Z",
        numerical_model="Exact associative/commutative BSP sum reduction",
        correctness_theorem="RaceToZero.Families.CommunicationSchedule.checkCommSchedule_sound",
        work_metric="alpha * num_rounds + sum(edge_cost)",
        resource_model="Pure core Lean 4.14.0 BSP mask/disjointness replay",
        verification_strategy="Universal inductive reduction invariant via checkCommSchedule_sound",
        lower_bound_strategy="log2(ranks) latency rounds + bandwidth cut lower bounds",
        held_out_confirmation_envelope={"num_ranks": [8, 16], "num_chunks": [4, 8]},
        cases=tuple(cases),
        scope_disclaimer="Abstract BSP collective model only; does not benchmark real NCCL/RDMA latency.",
    )


GENERATOR_REGISTRY = {
    "LinearTransformGenerator": generate_linear_transform_package,
    "BilinearArithGenerator": generate_bilinear_arith_package,
    "BitwiseSynthesisGenerator": generate_bitwise_synthesis_package,
    "MemoryPebblingGenerator": generate_memory_pebbling_package,
    "PermutationCacheGenerator": generate_permutation_cache_package,
    "TropicalCircuitGenerator": generate_tropical_circuit_package,
    "CommScheduleGenerator": generate_comm_schedule_package,
}
