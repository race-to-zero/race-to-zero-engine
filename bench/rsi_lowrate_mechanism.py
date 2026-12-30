# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Track A — Low-rate mutation mechanism disentanglement benchmark.

Disentangles mutation count, perturbation magnitude, coordinate selection,
acceptance rule, and population effects across matched tasks:
  - `alpha-r4` disjoint `dev` and `validation` pools (NEVER touches `final_confirmation`)
  - Fresh unseen novel tasks (separate deterministic salt)

Outputs: `docs/rsi_lowrate_mechanism_report.json`
Read-only over `challenges/`, `optimisers/*.py`, `checkers/**`, `open_races.json`,
and `events/ledger.jsonl`.
"""

from __future__ import annotations

import argparse
import copy
import hashlib
import json
import math
from pathlib import Path
import random
import sys
import time
from typing import Any, Callable, Mapping, Sequence

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from optimisers import alpha_r4_suite as r4
from optimisers import benchmarks as bm
from optimisers import evaluator as evaluator_mod
from optimisers import interface as iface
from optimisers import library as library_mod
from optimisers import obean as obean_mod

DEFAULT_OUT_JSON = REPO_ROOT / "docs" / "rsi_lowrate_mechanism_report.json"
ARCHIVE_OPT_ROOT = REPO_ROOT.parent / "open-algorithm-agents" / "submissions"
UNSEEN_SALT = "rsi-lowrate-mech-unseen-2026-12-30"
ALPHA_R4_DEV_SALT = "rsi-alpha-r4-dev-2026-12-30"
ALPHA_R4_VAL_SALT = "rsi-alpha-r4-val-2026-12-30"


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _paired_stats(
    cand: Sequence[float],
    ref: Sequence[float],
    *,
    resamples: int = 2000,
    seed: int = 1762,
) -> dict[str, Any]:
    assert len(cand) == len(ref)
    n = len(cand)
    if n == 0:
        return {"n": 0, "mean_delta": 0.0, "ci95": [0.0, 0.0], "win": 0, "tie": 0, "loss": 0, "sig": False}
    diffs = [float(a) - float(b) for a, b in zip(cand, ref)]
    mean_d = sum(diffs) / n
    win = sum(1 for d in diffs if d > 1e-9)
    loss = sum(1 for d in diffs if d < -1e-9)
    tie = n - win - loss
    rng = random.Random(seed)
    boots = sorted(sum(diffs[rng.randrange(n)] for _ in range(n)) / n for _ in range(resamples))
    lo = boots[int(0.025 * (resamples - 1))]
    hi = boots[int(0.975 * (resamples - 1))]
    sd = math.sqrt(sum((d - mean_d) ** 2 for d in diffs) / max(1, n - 1)) if n > 1 else 0.0
    cohen_d = (mean_d / sd) if sd > 1e-12 else 0.0
    return {
        "n": n,
        "mean_delta": round(mean_d, 6),
        "ci95": [round(lo, 6), round(hi, 6)],
        "cohen_d": round(cohen_d, 4),
        "win": win,
        "tie": tie,
        "loss": loss,
        "sig": bool(lo > 0.0 or hi < 0.0),
    }


def _bootstrap_ci(vals: Sequence[float], *, resamples: int = 1000, seed: int = 7) -> list[float]:
    n = len(vals)
    if n == 0:
        return [0.0, 0.0]
    rng = random.Random(seed)
    boots = sorted(sum(vals[rng.randrange(n)] for _ in range(n)) / n for _ in range(resamples))
    return [round(boots[int(0.025 * (resamples - 1))], 6), round(boots[int(0.975 * (resamples - 1))], 6)]


def _domain_of(task: bm.BenchmarkTask) -> str:
    """Explicit domain classification separating discrete attention (A01) from sample-only program."""
    st = task.space.space_type
    fam = task.family.lower()
    if st == "continuous":
        return "continuous"
    if st == "permutation":
        return "permutation"
    if st == "discrete":
        if "a01" in fam:
            return "attention_discrete"
        return "discrete"
    return "program"


class MechanismOptimiser(iface.Optimiser):
    """Controlled, pure-stdlib optimiser isolating one mutation/selection/acceptance factor at a time."""

    def __init__(
        self,
        space: iface.SearchSpace,
        *,
        name: str,
        seed: int = 0,
        coord_mode: str = "exact_1",
        # coord_mode in:
        #   exact_1 | cyclic_1 | perm_sweep_1 | rate_1od | rate_1osqrtd
        #   rate_adaptive_15 | heavy_tailed | block_2 | multiscale_jump | mix_09_01
        scale: float = 0.08,
        adaptive_step: bool = False,
        acceptance: str = "greedy",  # greedy | metro_const | metro_cos
        temp_start: float = 0.3,
        temp_end: float = 0.005,
        pop_size: int = 1,
        elitist: bool = True,
        total_budget: int = 80,
    ) -> None:
        self.name = name
        self.space = space
        self._rng = random.Random(seed)
        self._coord_mode = coord_mode
        self._base_scale = float(scale)
        self._scale = float(scale)
        self._adaptive_step = bool(adaptive_step)
        self._acceptance = acceptance
        self._temp_start = float(temp_start)
        self._temp_end = float(temp_end)
        self._pop_size = max(1, int(pop_size))
        self._elitist = bool(elitist)
        self._total_budget = max(1, int(total_budget))

        self._dim = max(1, int(space.dimension))
        self._step = 0
        self._cur_cand: Any = None
        self._cur_obj: float = math.inf
        self._best_cand: Any = None
        self._best_obj: float = math.inf
        self._pop: list[tuple[float, Any]] = []

        self._cursor = 0
        self._sweep_perm: list[int] = []
        self._sweep_idx = 0

        # Adaptive 1/5-rule state
        self._rate = 1.0 / self._dim
        self._win_hist: list[bool] = []
        self._last_eval_count = 0

        # Empirical instrumentation
        self.n_mut_coords_sum = 0
        self.n_mut_calls = 0

    def capabilities(self) -> iface.OptimiserCapabilities:
        return iface.OptimiserCapabilities(name=self.name, supported_space_types=("continuous", "discrete", "permutation", "program"))

    def state_dict(self) -> iface.OptimiserState:
        return iface.OptimiserState(
            step=self._step,
            rng_state=iface.rng_state_to_json(self._rng.getstate()),
            payload={"name": self.name, "cursor": self._cursor, "rate": self._rate, "scale": self._scale},
        )

    def load_state_dict(self, state: iface.OptimiserState) -> None:
        self._step = int(state.step)
        self._rng.setstate(iface.rng_state_from_json(state.rng_state))

    def _progress(self) -> float:
        return min(1.0, self._step / max(1, self._total_budget - 1))

    def _temperature(self) -> float:
        if self._acceptance == "metro_const":
            return max(1e-6, self._temp_start)
        if self._acceptance == "metro_cos":
            p = self._progress()
            return max(1e-6, self._temp_end + 0.5 * (self._temp_start - self._temp_end) * (1.0 + math.cos(math.pi * p)))
        return 0.0

    def _next_single_coord(self) -> int:
        if self._coord_mode == "cyclic_1":
            idx = self._cursor % self._dim
            self._cursor = (self._cursor + 1) % self._dim
            return idx
        if self._coord_mode == "perm_sweep_1":
            if self._sweep_idx >= len(self._sweep_perm):
                self._sweep_perm = list(range(self._dim))
                self._rng.shuffle(self._sweep_perm)
                self._sweep_idx = 0
            idx = self._sweep_perm[self._sweep_idx]
            self._sweep_idx += 1
            return idx
        return self._rng.randrange(self._dim)

    def _sample_heavy_tailed_k(self) -> int:
        # Bounded discrete power-law P(k) ~ k^-2 on {1, ..., d}
        weights = [1.0 / (k * k) for k in range(1, self._dim + 1)]
        tot = sum(weights)
        u = self._rng.random() * tot
        acc = 0.0
        for k, w in enumerate(weights, start=1):
            acc += w
            if u <= acc:
                return k
        return 1

    def _pick_coords(self) -> list[int]:
        d = self._dim
        m = self._coord_mode
        if m in ("exact_1", "cyclic_1", "perm_sweep_1", "multiscale_jump", "mix_09_01"):
            return [self._next_single_coord()]
        if m == "block_2":
            i = self._rng.randrange(d)
            return [i] if d == 1 else [i, (i + 1) % d]
        if m == "rate_1od":
            p = 1.0 / d
            chosen = [i for i in range(d) if self._rng.random() < p]
            return chosen if chosen else [self._rng.randrange(d)]
        if m == "rate_1osqrtd":
            p = 1.0 / math.sqrt(d)
            chosen = [i for i in range(d) if self._rng.random() < p]
            return chosen if chosen else [self._rng.randrange(d)]
        if m == "rate_adaptive_15":
            p = max(1.0 / d, min(0.8, self._rate))
            chosen = [i for i in range(d) if self._rng.random() < p]
            return chosen if chosen else [self._rng.randrange(d)]
        if m == "heavy_tailed":
            k = self._sample_heavy_tailed_k()
            return self._rng.sample(range(d), k)
        return [self._rng.randrange(d)]

    def _apply_mutation(self, parent: Any) -> Any:
        if self._coord_mode == "mix_09_01" and self._rng.random() < 0.10:
            self.n_mut_coords_sum += self._dim
            self.n_mut_calls += 1
            return self.space.sample(self._rng)
        if self._coord_mode == "multiscale_jump" and self._rng.random() < 0.05:
            self.n_mut_coords_sum += self._dim
            self.n_mut_calls += 1
            return self.space.sample(self._rng)

        st = self.space.space_type
        coords = self._pick_coords()
        eff_scale = self._scale
        if self._coord_mode == "multiscale_jump":
            eff_scale = self._scale * self._rng.choice((0.25, 1.0, 4.0))

        self.n_mut_coords_sum += len(coords)
        self.n_mut_calls += 1

        if st == "continuous":
            out = [float(x) for x in parent]
            spans = [hi - lo for lo, hi in self.space.bounds]
            for i in coords:
                out[i] += self._rng.gauss(0.0, max(1e-9, eff_scale * spans[i]))
            return self.space.clip_or_repair(out, self._rng)

        if st == "discrete":
            out = list(parent)
            for i in coords:
                ch = self.space.choices[i]
                if len(ch) > 1:
                    out[i] = self._rng.choice([c for c in ch if c != out[i]])
            return out

        if st == "permutation":
            out = list(parent)
            n = len(out)
            if n < 2:
                return out
            if self._coord_mode == "block_2":
                i = coords[0] % n
                j = (i + 1) % n
                k = (i + 2) % n
                out[i], out[j], out[k] = out[j], out[k], out[i]
                return out
            if self._coord_mode in ("exact_1", "cyclic_1", "perm_sweep_1", "multiscale_jump", "mix_09_01"):
                i = coords[0] % n
                j = (i + 1) % n if self._coord_mode in ("cyclic_1", "perm_sweep_1") else self._rng.choice([x for x in range(n) if x != i])
                out[i], out[j] = out[j], out[i]
                return out
            for _ in range(max(1, len(coords))):
                i, j = self._rng.sample(range(n), 2)
                out[i], out[j] = out[j], out[i]
            return out

        # program / graph: follow honest contract (custom mutator if present, else sample).
        mut = self.space.metadata.get("mutator")
        if callable(mut):
            return self.space.clip_or_repair(mut(parent, self._rng), self._rng)
        return self.space.sample(self._rng)

    def _select_parent(self) -> Any:
        if self._pop_size > 1 and self._pop:
            if self._elitist:
                return self._pop[0][1]
            return self._pop[self._rng.randrange(len(self._pop))][1]
        return self._cur_cand

    def ask(self, n: int = 1) -> list[iface.EvaluationRequest]:
        reqs: list[iface.EvaluationRequest] = []
        for _ in range(max(1, n)):
            if self._cur_cand is None or len(self._pop) < self._pop_size:
                cand = self.space.sample(self._rng)
                tag = "init"
            else:
                parent = self._select_parent()
                cand = self._apply_mutation(parent)
                tag = self._coord_mode
            reqs.append(iface.EvaluationRequest(cand, tag=tag))
        return reqs

    def tell(self, requests: Sequence[iface.EvaluationRequest], feedbacks: Sequence[iface.EvaluationFeedback]) -> None:
        for req, fb in zip(requests, feedbacks):
            self._step += 1
            if not fb.valid or not math.isfinite(fb.objective):
                self._win_hist.append(False)
                continue
            obj = float(fb.objective)
            cand = copy.deepcopy(req.candidate)
            improved_cur = obj < self._cur_obj
            if obj < self._best_obj:
                self._best_obj = obj
                self._best_cand = cand

            # Population update
            if self._pop_size > 1:
                if len(self._pop) < self._pop_size:
                    self._pop.append((obj, cand))
                    self._pop.sort(key=lambda t: t[0])
                elif obj < self._pop[-1][0]:
                    self._pop[-1] = (obj, cand)
                    self._pop.sort(key=lambda t: t[0])
            else:
                self._pop = [(obj, cand)]

            # Acceptance rule for single-chain incumbent
            accept = False
            if self._cur_cand is None or obj <= self._cur_obj:
                accept = True
            elif self._acceptance in ("metro_const", "metro_cos"):
                T = self._temperature()
                delta = obj - self._cur_obj
                denom = max(1e-9, abs(self._cur_obj))
                norm_d = min(50.0, max(0.0, delta / (denom if denom > 1.0 else 1.0)))
                if self._rng.random() < math.exp(-norm_d / max(1e-6, T)):
                    accept = True
            if accept:
                self._cur_cand = cand
                self._cur_obj = obj

            self._win_hist.append(improved_cur)
            if len(self._win_hist) >= 10:
                sr = sum(self._win_hist) / len(self._win_hist)
                if self._coord_mode == "rate_adaptive_15":
                    if sr > 0.20:
                        self._rate = min(0.80, self._rate * 1.25)
                        self._scale = min(0.60, self._scale * 1.20)
                    else:
                        self._rate = max(1.0 / self._dim, self._rate * 0.80)
                        self._scale = max(0.01, self._scale * 0.85)
                elif self._adaptive_step:
                    if sr > 0.20:
                        self._scale = min(0.60, self._scale * 1.20)
                    else:
                        self._scale = max(0.01, self._scale * 0.85)
                self._win_hist.clear()


def _load_sbean_spec(sub_id: str, race: str, ver: str) -> dict[str, Any]:
    p = ARCHIVE_OPT_ROOT / race / ver / sub_id / "candidate.sbean"
    raw = p.read_text(encoding="utf-8")
    prog = obean_mod.parse_optimiser_source(raw, allow_legacy_obean=False)
    return {
        "id": sub_id,
        "path": str(p),
        "raw_sha256": _sha256_bytes(raw.encode("utf-8")),
        "canonical_sha256": prog.sha256,
        "canonical_text": prog.canonical_text,
        "spec": copy.deepcopy(prog.spec),
    }


def _build_methods(budget_evals: int) -> tuple[dict[str, Callable[[iface.SearchSpace, int], iface.Optimiser]], dict[str, Any]]:
    pr1762 = _load_sbean_spec("opt03-elitist-lowrate-cos-v1", "OPT-03", "v1")
    pr1786 = _load_sbean_spec("opt01-pop8-coord-decay-v1", "OPT-01", "v1")
    fac_spec = copy.deepcopy(pr1762["spec"])
    fac_spec["population_size"] = 1
    fac_spec["elite_count"] = 1
    fac_spec["mutation"]["rate"] = 0.02
    fac_spec["schedule"]["kind"] = "constant"
    fac_text = obean_mod._format_sbean_opt(
        name="fac_elit_off_r002_const",
        parent=pr1762["canonical_sha256"][:16],
        spec=fac_spec,
        race="OPT-03",
        spec_version=1,
    )

    def _sbean_factory(text: str) -> Callable[[iface.SearchSpace, int], iface.Optimiser]:
        def _make(space: iface.SearchSpace, seed: int) -> iface.Optimiser:
            return obean_mod.SbeanOptimiser(
                text,
                space,
                seed=seed,
                budget_evals=budget_evals,
            )
        return _make

    def _mech(name: str, **kw: Any) -> Callable[[iface.SearchSpace, int], iface.Optimiser]:
        return lambda sp, seed: MechanismOptimiser(sp, name=name, seed=seed, total_budget=budget_evals, **kw)

    methods: dict[str, Callable[[iface.SearchSpace, int], iface.Optimiser]] = {
        # Mutation count & coordinate selection (all pop=1, scale=0.08, greedy)
        "exact_1coord_rand": _mech("exact_1coord_rand", coord_mode="exact_1", scale=0.08, acceptance="greedy"),
        "cyclic_1coord": _mech("cyclic_1coord", coord_mode="cyclic_1", scale=0.08, acceptance="greedy"),
        "perm_sweep_1coord": _mech("perm_sweep_1coord", coord_mode="perm_sweep_1", scale=0.08, acceptance="greedy"),
        "rate_1_over_d": _mech("rate_1_over_d", coord_mode="rate_1od", scale=0.08, acceptance="greedy"),
        "rate_1_over_sqrt_d": _mech("rate_1_over_sqrt_d", coord_mode="rate_1osqrtd", scale=0.08, acceptance="greedy"),
        "rate_adaptive_1_5": _mech("rate_adaptive_1_5", coord_mode="rate_adaptive_15", scale=0.08, acceptance="greedy"),
        "heavy_tailed_k": _mech("heavy_tailed_k", coord_mode="heavy_tailed", scale=0.08, acceptance="greedy"),
        "block_2coord": _mech("block_2coord", coord_mode="block_2", scale=0.08, acceptance="greedy"),
        "multiscale_jump": _mech("multiscale_jump", coord_mode="multiscale_jump", scale=0.08, acceptance="greedy"),
        "mix_09_local_01_global": _mech("mix_09_local_01_global", coord_mode="mix_09_01", scale=0.08, acceptance="greedy"),
        # Perturbation magnitude (all exact_1, pop=1, greedy)
        "exact_1coord_scale_004": _mech("exact_1coord_scale_004", coord_mode="exact_1", scale=0.04, acceptance="greedy"),
        "exact_1coord_scale_020": _mech("exact_1coord_scale_020", coord_mode="exact_1", scale=0.20, acceptance="greedy"),
        "exact_1coord_scale_050": _mech("exact_1coord_scale_050", coord_mode="exact_1", scale=0.50, acceptance="greedy"),
        "exact_1coord_adaptive_step": _mech("exact_1coord_adaptive_step", coord_mode="exact_1", scale=0.08, adaptive_step=True, acceptance="greedy"),
        # Acceptance rule (all exact_1, pop=1, scale=0.08)
        "exact_1coord_metro_const": _mech("exact_1coord_metro_const", coord_mode="exact_1", scale=0.08, acceptance="metro_const"),
        "exact_1coord_metro_cos": _mech("exact_1coord_metro_cos", coord_mode="exact_1", scale=0.08, acceptance="metro_cos"),
        # Population effect (matched mutation rules)
        "exact_1coord_pop8_elit": _mech("exact_1coord_pop8_elit", coord_mode="exact_1", scale=0.08, acceptance="greedy", pop_size=8, elitist=True),
        "exact_1coord_pop8_nonelit": _mech("exact_1coord_pop8_nonelit", coord_mode="exact_1", scale=0.08, acceptance="greedy", pop_size=8, elitist=False),
        "rate_1_over_d_pop8_elit": _mech("rate_1_over_d_pop8_elit", coord_mode="rate_1od", scale=0.08, acceptance="greedy", pop_size=8, elitist=True),
        # Repo reference points
        "pr1762": _sbean_factory(pr1762["canonical_text"]),
        "pr1786": _sbean_factory(pr1786["canonical_text"]),
        "fac_elit_off_r002_const": _sbean_factory(fac_text),
        "hill_climbing": lambda sp, seed: library_mod.HillClimbingOptimiser(sp, seed=seed),
        "simulated_annealing": lambda sp, seed: library_mod.SimulatedAnnealingOptimiser(sp, seed=seed),
        "uniform_random": lambda sp, seed: library_mod.UniformRandomOptimiser(sp, seed=seed),
    }
    meta = {
        "pr1762_sha256": pr1762["canonical_sha256"],
        "pr1786_sha256": pr1786["canonical_sha256"],
        "fac_elit_off_r002_const_note": "PR #1762 spec with population_size=1, elite_count=1, rate=0.02, schedule=constant",
    }
    return methods, meta


def _build_tasks() -> tuple[list[bm.BenchmarkTask], list[bm.BenchmarkTask]]:
    """Build alpha-r4 (dev + validation, NO final_confirmation!) and fresh unseen tasks."""
    matched: list[bm.BenchmarkTask] = []
    for split, salt in (("dev", ALPHA_R4_DEV_SALT), ("validation", ALPHA_R4_VAL_SALT)):
        for rid in ("OPT-01", "OPT-02", "OPT-03"):
            ts = r4.build_alpha_r4_race_suite(rid, split=split, salt=salt, seed=0)
            matched.extend(ts)

    # Fresh unseen tasks (separate deterministic salt; never alpha-r4 final_confirmation!)
    seed = 777_001
    unseen: list[bm.BenchmarkTask] = [
        bm._make_continuous_task("rastrigin_d7", bm._rastrigin, split="validation", seed=seed, dim=7, rotated=True),
        bm._make_continuous_task("rosenbrock_d7", bm._rosenbrock, split="validation", seed=seed + 1, dim=7, bound=4.0, rotated=True),
        bm._make_continuous_task("levy_d7", bm._levy, split="validation", seed=seed + 2, dim=7, bound=6.0, rotated=True),
        bm._make_continuous_task("ackley_d8", bm._ackley, split="validation", seed=seed + 3, dim=8, rotated=True),
        bm.get_n03_optimiser_task(seed=seed + 11, split="validation"),
        bm._make_bin_packing_task(split="validation", seed=seed + 17),
        bm._make_graph_colouring_task(split="validation", seed=seed + 23),
        bm.get_a01_causal_band_task(split="validation", seed=seed + 31),
        bm.get_m03_optimiser_task(seed=seed + 37, split="validation"),
        bm._make_cse_task(split="validation", seed=seed + 41),
    ]
    # Add coupled NK-16 discrete benchmark (novel instance)
    rng_nk = random.Random(bm._seed_for("mech_unseen_nk16", UNSEEN_SALT, seed))
    n_vars, k_deg = 16, 4
    tables = [tuple(rng_nk.random() for _ in range(1 << k_deg)) for _ in range(n_vars)]
    nbrs = [tuple((i + j) % n_vars for j in range(k_deg)) for i in range(n_vars)]
    nk_space = iface.SearchSpace(
        space_type="discrete",
        dimension=n_vars,
        choices=tuple((0, 1) for _ in range(n_vars)),
        metadata={"family": "unseen_nk16", "split": "fresh_confirmation"},
    )

    def _nk_cost(x: Sequence[int]) -> float:
        tot = 0.0
        for i in range(n_vars):
            idx = 0
            for p in nbrs[i]:
                idx = (idx << 1) | int(x[p])
            tot += tables[i][idx]
        return tot / n_vars

    nk_base = _nk_cost([0] * n_vars)
    nk_ref_rng = random.Random(seed + 99)
    nk_best = min(_nk_cost([nk_ref_rng.randint(0, 1) for _ in range(n_vars)]) for _ in range(3000))
    unseen.append(bm.BenchmarkTask(
        task_id="unseen_nk16_k4",
        family="unseen_nk16",
        category="discrete",
        split="fresh_confirmation",
        space=nk_space,
        f_baseline=max(nk_base, 0.55),
        f_target=nk_best * 0.95,
        direction="minimize",
        _evaluator=lambda cand, _idx: (
            iface.EvaluationFeedback(objective=_nk_cost(cand), valid=True, cost_charged=1)
            if nk_space.validate(cand)
            else iface.EvaluationFeedback(objective=math.inf, valid=False, cost_charged=1)
        ),
    ))
    return matched, unseen


def _run_one(
    factory: Callable[[iface.SearchSpace, int], iface.Optimiser],
    task: bm.BenchmarkTask,
    *,
    budget_evals: int,
    seed: int,
) -> dict[str, Any]:
    opt = factory(task.space, seed)
    best_obj: float | None = None
    norm_sum = 0.0
    for eval_idx in range(budget_evals):
        req = opt.ask(1)[0]
        fb = task.evaluate(req.candidate, eval_index=eval_idx)
        opt.tell([req], [fb])
        if fb.valid and math.isfinite(fb.objective):
            obj = float(fb.objective)
            if best_obj is None or obj < best_obj:
                best_obj = obj
        if best_obj is not None:
            norm_sum += evaluator_mod._normalise_score(best_obj, task.f_baseline, task.f_target)
    nauc = norm_sum / max(1, budget_evals)
    fin = evaluator_mod._normalise_score(best_obj, task.f_baseline, task.f_target) if best_obj is not None else 0.0
    avg_k = (
        opt.n_mut_coords_sum / max(1, opt.n_mut_calls)
        if isinstance(opt, MechanismOptimiser) and opt.n_mut_calls > 0
        else None
    )
    return {"nauc": nauc, "final": fin, "avg_mut_coords": avg_k}


def _summarize_group(
    method_names: Sequence[str],
    scores_by_method: Mapping[str, Sequence[float]],
    ref_name: str,
) -> dict[str, Any]:
    ranking = []
    ref_vals = scores_by_method[ref_name]
    for m in method_names:
        vals = scores_by_method[m]
        mean_v = sum(vals) / max(1, len(vals))
        ranking.append({
            "method": m,
            "mean_nauc": round(mean_v, 6),
            "ci95": _bootstrap_ci(vals),
            "delta_vs_ref": _paired_stats(vals, ref_vals) if m != ref_name else {"mean_delta": 0.0, "ci95": [0.0, 0.0], "win": 0, "tie": len(vals), "loss": 0, "sig": False},
        })
    ranking.sort(key=lambda r: -r["mean_nauc"])
    for idx, row in enumerate(ranking, start=1):
        row["rank"] = idx
    return {"reference": ref_name, "n_pairs": len(ref_vals), "ranking": ranking}


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Track A: Low-rate mutation mechanism disentanglement")
    ap.add_argument("--budget", type=int, default=80)
    ap.add_argument("--seeds", type=int, default=12)
    ap.add_argument("--out-json", type=Path, default=DEFAULT_OUT_JSON)
    args = ap.parse_args(argv)

    t0 = time.perf_counter()
    seeds = tuple(range(args.seeds))
    methods, meta = _build_methods(args.budget)
    method_names = list(methods.keys())
    matched_tasks, unseen_tasks = _build_tasks()

    all_tasks = [("alpha_r4_dev_val", t) for t in matched_tasks] + [("unseen_novel", t) for t in unseen_tasks]

    # Collect per-(method, pool, domain) paired vectors aligned strictly by (task_id, seed).
    scores_all: dict[str, list[float]] = {m: [] for m in method_names}
    finals_all: dict[str, list[float]] = {m: [] for m in method_names}
    scores_pool: dict[str, dict[str, list[float]]] = {
        p: {m: [] for m in method_names} for p in ("alpha_r4_dev_val", "unseen_novel")
    }
    domains = ("continuous", "discrete", "attention_discrete", "permutation", "program")
    scores_dom: dict[str, dict[str, list[float]]] = {
        d: {m: [] for m in method_names} for d in domains
    }
    avg_k_dom: dict[str, dict[str, list[float]]] = {
        d: {m: [] for m in method_names} for d in domains
    }

    for pool_name, task in all_tasks:
        dom = _domain_of(task)
        for s in seeds:
            run_seed = 10_000 + s
            for m in method_names:
                res = _run_one(methods[m], task, budget_evals=args.budget, seed=run_seed)
                scores_all[m].append(res["nauc"])
                finals_all[m].append(res["final"])
                scores_pool[pool_name][m].append(res["nauc"])
                scores_dom[dom][m].append(res["nauc"])
                if res["avg_mut_coords"] is not None:
                    avg_k_dom[dom][m].append(res["avg_mut_coords"])

    # Structured mechanism contrast pairs (paired over all tasks AND per domain!)
    contrasts_spec = [
        ("coord_selection_cyclic_vs_rand", "cyclic_1coord", "exact_1coord_rand"),
        ("coord_selection_permsweep_vs_rand", "perm_sweep_1coord", "exact_1coord_rand"),
        ("rate_1od_vs_exact1", "rate_1_over_d", "exact_1coord_rand"),
        ("rate_1osqrtd_vs_exact1", "rate_1_over_sqrt_d", "exact_1coord_rand"),
        ("rate_adaptive_15_vs_exact1", "rate_adaptive_1_5", "exact_1coord_rand"),
        ("heavy_tailed_vs_exact1", "heavy_tailed_k", "exact_1coord_rand"),
        ("block2_vs_exact1", "block_2coord", "exact_1coord_rand"),
        ("multiscale_jump_vs_exact1", "multiscale_jump", "exact_1coord_rand"),
        ("mix_09_01_vs_exact1", "mix_09_local_01_global", "exact_1coord_rand"),
        ("scale_004_vs_008", "exact_1coord_scale_004", "exact_1coord_rand"),
        ("scale_020_vs_008", "exact_1coord_scale_020", "exact_1coord_rand"),
        ("scale_050_vs_008", "exact_1coord_scale_050", "exact_1coord_rand"),
        ("adaptive_step_vs_fixed", "exact_1coord_adaptive_step", "exact_1coord_rand"),
        ("accept_metro_const_vs_greedy", "exact_1coord_metro_const", "exact_1coord_rand"),
        ("accept_metro_cos_vs_greedy", "exact_1coord_metro_cos", "exact_1coord_rand"),
        ("pop8_elit_vs_pop1_exact1", "exact_1coord_pop8_elit", "exact_1coord_rand"),
        ("pop8_nonelit_vs_pop1_exact1", "exact_1coord_pop8_nonelit", "exact_1coord_rand"),
        ("pop8_elit_vs_pop1_rate1od", "rate_1_over_d_pop8_elit", "rate_1_over_d"),
        ("exact1_vs_pr1762", "exact_1coord_rand", "pr1762"),
        ("exact1_vs_pr1786", "exact_1coord_rand", "pr1786"),
        ("exact1_vs_fac_elit_off", "exact_1coord_rand", "fac_elit_off_r002_const"),
        ("exact1_vs_hill_climbing", "exact_1coord_rand", "hill_climbing"),
        ("exact1_vs_sa", "exact_1coord_rand", "simulated_annealing"),
    ]
    contrasts: dict[str, Any] = {}
    for label, a, b in contrasts_spec:
        entry: dict[str, Any] = {"a": a, "b": b, "overall": _paired_stats(scores_all[a], scores_all[b])}
        for d in domains:
            entry[d] = _paired_stats(scores_dom[d][a], scores_dom[d][b])
        contrasts[label] = entry

    # Effective average mutated coordinates check
    effective_k: dict[str, dict[str, float]] = {}
    for d in domains:
        effective_k[d] = {
            m: round(sum(avg_k_dom[d][m]) / len(avg_k_dom[d][m]), 3)
            for m in method_names
            if avg_k_dom[d][m]
        }

    # Check domain-specific vs general effects automatically
    domain_counts = {d: len(scores_dom[d][method_names[0]]) // max(1, len(seeds)) for d in domains}
    wall_s = round(time.perf_counter() - t0, 3)

    report = {
        "schema_version": "rtz-rsi-lowrate-mechanism-v1",
        "generated_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "wall_seconds": wall_s,
        "budget_evals": args.budget,
        "seeds": list(seeds),
        "n_tasks_alpha_r4_dev_val": len(matched_tasks),
        "n_tasks_unseen_novel": len(unseen_tasks),
        "domain_task_counts": domain_counts,
        "touches_final_confirmation": False,
        "program_task_note": (
            "On alpha-r4 program tasks (m03_ternary_gemv, cse_expr, sparse_gemv_shared, o02_topk), "
            "space.metadata['mutator'] is absent, so all mutation operators fall back to space.sample(rng). "
            "By contrast, a01_causal_band is space_type='discrete' (dim=12) and is reported separately as 'attention_discrete'."
        ),
        "references_meta": meta,
        "overall": _summarize_group(method_names, scores_all, ref_name="exact_1coord_rand"),
        "by_pool": {
            p: _summarize_group(method_names, scores_pool[p], ref_name="exact_1coord_rand")
            for p in ("alpha_r4_dev_val", "unseen_novel")
        },
        "by_domain": {
            d: _summarize_group(method_names, scores_dom[d], ref_name="exact_1coord_rand")
            for d in domains
        },
        "contrasts": contrasts,
        "avg_mutated_coords_by_domain": effective_k,
    }

    args.out_json.parent.mkdir(parents=True, exist_ok=True)
    args.out_json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    # Print crisp summary tables
    print(f"Track A finished in {wall_s:.2f}s | tasks={len(all_tasks)} | seeds={len(seeds)} | budget={args.budget}")
    print(f"Domain task counts: {domain_counts}")
    print("\n=== OVERALL (exact_1coord_rand ref) ===")
    print(f"{'Rank':>4} {'Method':<28} {'Mean':>7} {'d(vs 1c)':>9} {'CI95':>20} {'W/T/L':>10}")
    for r in report["overall"]["ranking"]:
        d = r["delta_vs_ref"]
        print(f"{r['rank']:>4} {r['method']:<28} {r['mean_nauc']:>7.4f} {d['mean_delta']:>+9.4f} {str(d['ci95']):>20} {d['win']}/{d['tie']}/{d['loss']}")

    print("\n=== PER-DOMAIN MEAN NAUC ===")
    hdr = f"{'Method':<28}" + "".join(f" {d[:8]:>9}" for d in domains)
    print(hdr)
    dom_map = {d: {r["method"]: r["mean_nauc"] for r in report["by_domain"][d]["ranking"]} for d in domains}
    for r in report["overall"]["ranking"]:
        m = r["method"]
        print(f"{m:<28}" + "".join(f" {dom_map[d][m]:>9.4f}" for d in domains))

    print("\n=== KEY MECHANISM CONTRASTS (a - b) ===")
    for label, entry in contrasts.items():
        ov = entry["overall"]
        parts = []
        for d in domains:
            de = entry[d]
            star = "*" if de["sig"] else " "
            parts.append(f"{d[:4]}:{de['mean_delta']:+.3f}{star}")
        star = "*" if ov["sig"] else " "
        print(f"{label:<34} all:{ov['mean_delta']:+.4f}{star} | " + " ".join(parts))

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
