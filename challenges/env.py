# SPDX-License-Identifier: Apache-2.0
"""Executable challenge environment connecting `.sbean` v1 packages to `optimisers/` and `checkers/`."""

from __future__ import annotations

from dataclasses import dataclass
import json
from pathlib import Path
import random
import re
from typing import Any, Sequence

from challenges.contracts import get_race_contract
from checkers.pipeline import run_sbean_pipeline
from optimisers.interface import EvaluationFeedback, SearchSpace
from search.expressiveness_bench import (
    DagPlan,
    _compile_signed_terms_with_pool,
    _emit_row_private_tree,
    _row_terms,
    _candidate_subsets_upto_k,
    verify_m03_dag,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
CHALLENGES_ROOT = REPO_ROOT / "challenges"
REGISTRY_PATH = CHALLENGES_ROOT / "registry" / "problems.json"

ALLOWED_INIT_STRATEGIES: frozenset[str] = frozenset(
    {"reference", "baseline", "incumbent", "random", "from_scratch", "population"}
)

_M03_LOAD_RE = re.compile(r"^\s*let\s+r(\d+)\s*=\s*x\[p,\s*(\d+)\]\s*$")
_M03_OP_RE = re.compile(r"^\s*let\s+r(\d+)\s*=\s*r(\d+)\s*([+-])\s*r(\d+)\s*$")
_M03_STORE_RE = re.compile(r"^\s*y\[p,\s*(\d+)\]\s*:=\s*r(\d+)\s*$")


def _extract_m03_dag_from_sbean(text: str, num_inputs: int = 32, num_outputs: int = 16) -> dict[str, Any]:
    ops: list[list[Any]] = []
    out_map: dict[int, int] = {}
    for line in text.splitlines():
        m_load = _M03_LOAD_RE.match(line)
        if m_load:
            continue
        m_op = _M03_OP_RE.match(line)
        if m_op:
            lhs = int(m_op.group(2))
            sym = m_op.group(3)
            rhs = int(m_op.group(4))
            ops.append(["add" if sym == "+" else "sub", lhs, rhs])
            continue
        m_st = _M03_STORE_RE.match(line)
        if m_st:
            out_map[int(m_st.group(1))] = int(m_st.group(2))
    out = [out_map[i] for i in range(num_outputs)]
    return {"ops": ops, "out": out}


def _render_m03_sbean(
    candidate: dict[str, Any],
    *,
    num_inputs: int = 32,
    name: str = "m03_candidate",
    parent: str = "none",
) -> str:
    lines = [
        "#@sbean version=1",
        "#@kind bean",
        "#@race M03",
        "#@spec_version 1",
        f"#@parent {parent}",
        f"bean {name}(x: i32[B, {num_inputs}]) -> (y: i32[B, {len(candidate['out'])}]) {{",
        "  par p in 0..B {",
    ]
    for i in range(num_inputs):
        lines.append(f"    let r{i} = x[p, {i}]")
    for idx, (op, lhs, rhs) in enumerate(candidate["ops"]):
        sym = "+" if op == "add" else "-"
        lines.append(f"    let r{num_inputs + idx} = r{int(lhs)} {sym} r{int(rhs)}")
    for oi, wire in enumerate(candidate["out"]):
        lines.append(f"    y[p, {oi}] := r{int(wire)}")
    lines.extend(["  }", "}"])
    return "\n".join(lines) + "\n"


def _load_m03_matrix() -> list[list[int]]:
    reg = json.loads(REGISTRY_PATH.read_text(encoding="utf-8"))
    matches = [t for t in reg.get("tutorials", []) if t.get("id") == "demo-ternary"]
    if len(matches) != 1:
        raise ValueError(f"Expected 1 demo-ternary tutorial, found {len(matches)}")
    return [[int(v) for v in row] for row in matches[0]["W"]]


@dataclass
class ChallengeEnvironment:
    """Self-contained environment wrapping a versioned executable `.sbean` challenge package."""

    race_id: str
    version: str
    spec: dict[str, Any]
    reference_sbean: str
    baseline_sbean: str
    incumbent_sbean: str | None
    search_space: SearchSpace
    _matrix: list[list[int]]
    _reference_cand: dict[str, Any]
    _baseline_cand: dict[str, Any]
    _incumbent_cand: dict[str, Any] | None

    def init_population(
        self,
        strategy: str,
        count: int,
        rng: random.Random,
    ) -> list[Any]:
        if strategy not in ALLOWED_INIT_STRATEGIES:
            raise ValueError(
                f"Unsupported init strategy {strategy!r}; allowed={sorted(ALLOWED_INIT_STRATEGIES)}"
            )
        if count < 1:
            raise ValueError(f"count must be >= 1, got {count}")
        if strategy == "reference":
            return [json.loads(json.dumps(self._reference_cand)) for _ in range(count)]
        if strategy == "baseline":
            return [json.loads(json.dumps(self._baseline_cand)) for _ in range(count)]
        if strategy == "incumbent":
            if self._incumbent_cand is None:
                raise ValueError(f"No incumbent_sbean configured for {self.race_id}/{self.version}")
            return [json.loads(json.dumps(self._incumbent_cand)) for _ in range(count)]
        if strategy == "from_scratch":
            row_terms = _row_terms(self._matrix)
            n_in = len(self._matrix[0])
            out = []
            for _ in range(count):
                plan = _emit_row_private_tree(row_terms, n_in, rng)
                out.append({"ops": [list(op) for op in plan.ops], "out": list(plan.out)})
            return out
        if strategy == "random":
            return [self.search_space.sample(rng) for _ in range(count)]
        # "population": seed with baseline + reference (if count >= 2), fill remainder randomly.
        pop: list[Any] = [json.loads(json.dumps(self._baseline_cand))]
        if count >= 2:
            pop.append(json.loads(json.dumps(self._reference_cand)))
        while len(pop) < count:
            pop.append(self.search_space.sample(rng))
        return pop

    def render_candidate_sbean(
        self,
        candidate: Any,
        *,
        name: str = "m03_candidate",
        parent: str = "none",
    ) -> str:
        if isinstance(candidate, str):
            return candidate
        if self.race_id == "M03":
            return _render_m03_sbean(
                candidate, num_inputs=len(self._matrix[0]), name=name, parent=parent
            )
        raise ValueError(f"Cannot render candidate for race {self.race_id!r}")

    def evaluate(self, candidate: Any) -> EvaluationFeedback:
        """Independently evaluate a candidate (NEVER trusts self-reported scores)."""
        try:
            if isinstance(candidate, str):
                cand = _extract_m03_dag_from_sbean(
                    candidate, num_inputs=len(self._matrix[0]), num_outputs=len(self._matrix)
                )
            elif isinstance(candidate, dict) and "ops" in candidate and "out" in candidate:
                cand = candidate
            else:
                return EvaluationFeedback(
                    objective=float("inf"),
                    valid=False,
                    cost_charged=1,
                    metadata={"reason": "Invalid candidate format"},
                )
            dag = DagPlan(
                ops=tuple((str(op), int(a), int(b)) for op, a, b in cand["ops"]),
                out=tuple(int(v) for v in cand["out"]),
            )
        except Exception as exc:
            return EvaluationFeedback(
                objective=float("inf"),
                valid=False,
                cost_charged=1,
                metadata={"reason": f"Malformed candidate: {exc}"},
            )

        ok, cost, reason = verify_m03_dag(dag, self._matrix)
        if not ok or cost is None:
            return EvaluationFeedback(
                objective=float("inf"),
                valid=False,
                cost_charged=1,
                metadata={"reason": reason},
            )
        return EvaluationFeedback(
            objective=float(cost),
            valid=True,
            cost_charged=1,
            metadata={"ops": cost, "metric": "binary_add_sub_ops"},
        )

    def submit_for_verification(
        self,
        candidate_or_sbean: Any,
        *,
        incumbent_cost: int | None = None,
        replay_lean: bool = True,
        strict_bean: bool = False,
    ) -> dict[str, Any]:
        """Hand candidate `.sbean` text to `checkers.pipeline.run_sbean_pipeline(...)`."""
        text = self.render_candidate_sbean(candidate_or_sbean)
        return run_sbean_pipeline(
            text,
            incumbent_cost=incumbent_cost,
            replay_lean=replay_lean,
            strict_bean=strict_bean,
        )


def _build_m03_v1_env(incumbent_sbean: str | None = None) -> ChallengeEnvironment:
    pkg_dir = CHALLENGES_ROOT / "M03" / "v1"
    ref_path = pkg_dir / "reference.sbean"
    base_path = pkg_dir / "baseline.sbean"
    if not (ref_path.is_file() and base_path.is_file()):
        raise FileNotFoundError(f"Missing M03/v1 package files under {pkg_dir}")

    ref_text = ref_path.read_text(encoding="utf-8")
    base_text = base_path.read_text(encoding="utf-8")
    matrix = _load_m03_matrix()
    row_terms = _row_terms(matrix)
    num_inputs = len(matrix[0])
    num_outputs = len(matrix)
    cand_pool = _candidate_subsets_upto_k(row_terms, max_k=3)

    def _sample(rng: random.Random) -> dict[str, Any]:
        k = rng.randint(1, min(8, len(cand_pool)))
        atoms = [(a, len(a)) for a in rng.sample(cand_pool, k=k)]
        atoms.sort(key=lambda item: (-len(item[0]), sorted(item[0])))
        plan = _compile_signed_terms_with_pool(
            row_terms, num_inputs, atoms, rng, allow_sign_flip=(rng.random() < 0.7)
        )
        return {"ops": [list(op) for op in plan.ops], "out": list(plan.out)}

    def _mutate(cand: Any, rng: random.Random) -> dict[str, Any]:
        # General signed-term perturbation producing diverse valid DAG candidates.
        return _sample(rng)

    def _validate(cand: Any) -> bool:
        if not isinstance(cand, dict) or "ops" not in cand or "out" not in cand:
            return False
        if not isinstance(cand["ops"], list) or not isinstance(cand["out"], list):
            return False
        return len(cand["out"]) == num_outputs and len(cand["ops"]) <= 96

    def _repair(cand: Any, rng: random.Random) -> dict[str, Any]:
        return cand if _validate(cand) else _sample(rng)

    def _descriptor(cand: Any) -> tuple[int, ...]:
        ops = cand["ops"] if isinstance(cand, dict) and isinstance(cand.get("ops"), list) else []
        subs = sum(1 for o in ops if isinstance(o, (list, tuple)) and len(o) >= 1 and o[0] == "sub")
        return (min(3, len(ops) // 20), min(3, subs // 8))

    space = SearchSpace(
        space_type="program",
        dimension=num_outputs,
        sampler=_sample,
        validator=_validate,
        repairer=_repair,
        metadata={
            "race_id": "M03",
            "version": "v1",
            "mutator": _mutate,
            "descriptor": _descriptor,
            "num_inputs": num_inputs,
            "num_outputs": num_outputs,
        },
    )
    spec = get_race_contract("M03")
    ref_cand = _extract_m03_dag_from_sbean(ref_text, num_inputs, num_outputs)
    base_cand = _extract_m03_dag_from_sbean(base_text, num_inputs, num_outputs)
    inc_cand = (
        _extract_m03_dag_from_sbean(incumbent_sbean, num_inputs, num_outputs)
        if incumbent_sbean is not None
        else None
    )

    return ChallengeEnvironment(
        race_id="M03",
        version="v1",
        spec=spec,
        reference_sbean=ref_text,
        baseline_sbean=base_text,
        incumbent_sbean=incumbent_sbean,
        search_space=space,
        _matrix=matrix,
        _reference_cand=ref_cand,
        _baseline_cand=base_cand,
        _incumbent_cand=inc_cand,
    )


def load_environment(
    race_id: str,
    version: str = "v1",
    *,
    incumbent_sbean: str | None = None,
) -> ChallengeEnvironment:
    """Load an executable `.sbean` ChallengeEnvironment by race ID and version."""
    if race_id == "M03" and version == "v1":
        return _build_m03_v1_env(incumbent_sbean=incumbent_sbean)
    raise FileNotFoundError(
        f"No executable .sbean package exists yet for {race_id}/{version}. "
        "See docs/BEAN_REQUIREMENTS.md for honest blocker details (e.g., M01/M02)."
    )
