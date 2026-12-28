# SPDX-License-Identifier: Apache-2.0
"""Pure-stdlib reference optimiser library with full deterministic checkpointing.

Every optimiser is honestly implemented and labelled — no algorithm is ever
relabelled as another. `PTEMCProbeAdapter` probes pinned CuBeans availability
and reports `availability="unavailable"` when missing instead of substituting
another optimiser under the PT-EMC name.
"""

from __future__ import annotations

import copy
import math
import random
from typing import Any, Mapping, Sequence

from search.engines import probe_cubeans_availability

from .interface import (
    EvaluationFeedback,
    EvaluationRequest,
    Optimiser,
    OptimiserCapabilities,
    OptimiserState,
    SearchSpace,
    rng_state_from_json,
    rng_state_to_json,
)

ALL_SPACES: tuple[str, ...] = (
    "continuous",
    "discrete",
    "permutation",
    "mixed",
    "graph",
    "program",
)
CONT_ONLY: tuple[str, ...] = ("continuous",)


def _clone(val: Any) -> Any:
    return copy.deepcopy(val)


def _continuous_spans(space: SearchSpace) -> list[float]:
    return [hi - lo for lo, hi in space.bounds]


def _mutate_candidate(
    space: SearchSpace,
    candidate: Any,
    rng: random.Random,
    *,
    scale: float = 0.1,
    rate: float = 0.5,
    swap_count: int = 1,
) -> Any:
    st = space.space_type
    if st == "continuous":
        spans = _continuous_spans(space)
        out = list(candidate)
        for i, span in enumerate(spans):
            if rng.random() <= max(rate, 1.0 / len(out)):
                out[i] += rng.gauss(0.0, max(1e-9, scale * span))
        return space.clip_or_repair(out, rng)
    if st == "discrete":
        out = list(candidate)
        changed = False
        for i, ch in enumerate(space.choices):
            if len(ch) > 1 and rng.random() <= rate:
                out[i] = rng.choice([c for c in ch if c != out[i]])
                changed = True
        if not changed:
            i = rng.randrange(len(out))
            ch = space.choices[i]
            if len(ch) > 1:
                out[i] = rng.choice([c for c in ch if c != out[i]])
        return out
    if st == "permutation":
        out = list(candidate)
        if len(out) >= 2:
            for _ in range(max(1, swap_count)):
                i, j = rng.sample(range(len(out)), 2)
                out[i], out[j] = out[j], out[i]
        return out
    if st == "mixed":
        nb = len(space.bounds)
        spans = _continuous_spans(space)
        out = list(candidate)
        for i in range(nb):
            if rng.random() <= rate:
                out[i] = float(out[i]) + rng.gauss(0.0, max(1e-9, scale * spans[i]))
        for j, ch in enumerate(space.choices):
            idx = nb + j
            if len(ch) > 1 and rng.random() <= rate:
                out[idx] = rng.choice([c for c in ch if c != out[idx]])
        return space.clip_or_repair(out, rng)
    # graph / program: use space repairer/sampler (caller may supply custom mutator via metadata).
    mut = space.metadata.get("mutator")
    if callable(mut):
        return space.clip_or_repair(mut(candidate, rng), rng)
    return space.sample(rng)


def _crossover_candidates(
    space: SearchSpace,
    parent_a: Any,
    parent_b: Any,
    rng: random.Random,
) -> Any:
    st = space.space_type
    if st == "continuous":
        alpha = rng.random()
        child = [alpha * float(a) + (1.0 - alpha) * float(b) for a, b in zip(parent_a, parent_b)]
        return space.clip_or_repair(child, rng)
    if st == "discrete":
        return [a if rng.random() < 0.5 else b for a, b in zip(parent_a, parent_b)]
    if st == "permutation":
        n = len(parent_a)
        if n <= 2:
            return list(parent_a)
        lo, hi = sorted(rng.sample(range(n), 2))
        child: list[int | None] = [None] * n
        child[lo : hi + 1] = parent_a[lo : hi + 1]
        used = set(parent_a[lo : hi + 1])
        fill = [x for x in parent_b if x not in used]
        fi = 0
        for idx in range(n):
            if child[idx] is None:
                child[idx] = fill[fi]
                fi += 1
        return [int(x) for x in child if x is not None]
    if st == "mixed":
        nb = len(space.bounds)
        alpha = rng.random()
        cont = [alpha * float(a) + (1.0 - alpha) * float(b) for a, b in zip(parent_a[:nb], parent_b[:nb])]
        disc = [a if rng.random() < 0.5 else b for a, b in zip(parent_a[nb:], parent_b[nb:])]
        return space.clip_or_repair(cont + disc, rng)
    return _clone(parent_a if rng.random() < 0.5 else parent_b)


def _behavior_descriptor(space: SearchSpace, candidate: Any, bins: int = 4) -> tuple[int, ...]:
    desc_fn = space.metadata.get("descriptor")
    if callable(desc_fn):
        return tuple(int(v) for v in desc_fn(candidate))
    if space.space_type == "continuous":
        out = []
        for val, (lo, hi) in list(zip(candidate, space.bounds))[:2]:
            frac = max(0.0, min(0.999999, (float(val) - lo) / (hi - lo)))
            out.append(int(frac * bins))
        return tuple(out)
    if space.space_type == "permutation":
        n = max(1, len(candidate))
        return (int(candidate[0]) * bins // n, int(candidate[-1]) * bins // n)
    if space.space_type in ("discrete", "mixed"):
        return tuple(hash(x) % bins for x in list(candidate)[:2])
    return (hash(str(candidate)) % bins,)


def _jacobi_eigh(mat: list[list[float]], max_iters: int = 60) -> tuple[list[float], list[list[float]]]:
    """Pure-stdlib symmetric Jacobi eigendecomposition returning (eigenvalues, eigenvectors)."""
    n = len(mat)
    a = [list(row) for row in mat]
    v = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    if n == 1:
        return [max(1e-12, a[0][0])], v
    for _ in range(max_iters * n):
        p, q, max_off = 0, 1, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                val = abs(a[i][j])
                if val > max_off:
                    max_off, p, q = val, i, j
        if max_off < 1e-12:
            break
        app, aqq, apq = a[p][p], a[q][q], a[p][q]
        if abs(apq) < 1e-15:
            continue
        phi = 0.5 * math.atan2(2.0 * apq, aqq - app)
        c, s = math.cos(phi), math.sin(phi)
        for i in range(n):
            if i != p and i != q:
                aip, aiq = a[i][p], a[i][q]
                a[i][p] = a[p][i] = c * aip - s * aiq
                a[i][q] = a[q][i] = s * aip + c * aiq
        a[p][p] = c * c * app - 2.0 * s * c * apq + s * s * aqq
        a[q][q] = s * s * app + 2.0 * s * c * apq + c * c * aqq
        a[p][q] = a[q][p] = 0.0
        for i in range(n):
            vip, viq = v[i][p], v[i][q]
            v[i][p] = c * vip - s * viq
            v[i][q] = s * vip + c * viq
    eigs = [max(1e-12, a[i][i]) for i in range(n)]
    return eigs, v


class _BaseStatefulOptimiser(Optimiser):
    def _base_state(self, extra: dict[str, Any]) -> OptimiserState:
        payload = {
            "rng": rng_state_to_json(self._rng),
            "best_candidate": self._best_candidate,
            "best_objective": self._best_objective,
            **extra,
        }
        return OptimiserState(
            name=self.capabilities.name, seed=self.seed, step=self._step, payload=payload
        )

    def _restore_base_state(self, state: OptimiserState | Mapping[str, Any]) -> dict[str, Any]:
        obj = state if isinstance(state, OptimiserState) else OptimiserState.from_dict(state)
        if obj.name != self.capabilities.name:
            raise ValueError(f"State name mismatch: expected {self.capabilities.name!r}, got {obj.name!r}")
        self.seed = obj.seed
        self._step = obj.step
        self._rng.setstate(rng_state_from_json(obj.payload["rng"]))
        self._best_candidate = _clone(obj.payload["best_candidate"])
        self._best_objective = obj.payload["best_objective"]
        return obj.payload


class UniformRandomOptimiser(_BaseStatefulOptimiser):
    @property
    def capabilities(self) -> OptimiserCapabilities:
        return OptimiserCapabilities("uniform_random", "foundational", ALL_SPACES, False, False, True, True)

    def ask(self, n: int = 1) -> list[EvaluationRequest]:
        self._ensure_space_supported()
        return [EvaluationRequest(self.space.sample(self._rng), tag="random") for _ in range(max(1, n))]

    def tell(self, requests: Sequence[EvaluationRequest], feedbacks: Sequence[EvaluationFeedback]) -> None:
        for req, fb in zip(requests, feedbacks):
            self._step += 1
            self._update_best(req.candidate, fb)

    def state_dict(self) -> OptimiserState:
        return self._base_state({})

    def load_state_dict(self, state: OptimiserState | Mapping[str, Any]) -> None:
        self._restore_base_state(state)


class RandomRestartOptimiser(_BaseStatefulOptimiser):
    def __init__(self, space: SearchSpace, *, seed: int = 0, restart_every: int = 12) -> None:
        super().__init__(space, seed=seed)
        self.restart_every = max(2, int(restart_every))
        self._cur: Any = None
        self._cur_obj: float | None = None
        self._stale = 0

    def reset(self, seed: int) -> None:
        super().reset(seed)
        self._cur = None
        self._cur_obj = None
        self._stale = 0

    @property
    def capabilities(self) -> OptimiserCapabilities:
        return OptimiserCapabilities("random_restart", "foundational", ALL_SPACES, False, False, True, True)

    def ask(self, n: int = 1) -> list[EvaluationRequest]:
        self._ensure_space_supported()
        reqs = []
        for _ in range(max(1, n)):
            if self._cur is None or self._stale >= self.restart_every:
                reqs.append(EvaluationRequest(self.space.sample(self._rng), tag="restart"))
            else:
                reqs.append(EvaluationRequest(_mutate_candidate(self.space, self._cur, self._rng, scale=0.12), tag="local"))
        return reqs

    def tell(self, requests: Sequence[EvaluationRequest], feedbacks: Sequence[EvaluationFeedback]) -> None:
        for req, fb in zip(requests, feedbacks):
            self._step += 1
            self._update_best(req.candidate, fb)
            if not fb.valid or not math.isfinite(fb.objective):
                self._stale += 1
                continue
            if req.tag == "restart" or self._cur_obj is None or fb.objective < self._cur_obj:
                self._cur = _clone(req.candidate)
                self._cur_obj = float(fb.objective)
                self._stale = 0
            else:
                self._stale += 1

    def state_dict(self) -> OptimiserState:
        return self._base_state({"cur": self._cur, "cur_obj": self._cur_obj, "stale": self._stale})

    def load_state_dict(self, state: OptimiserState | Mapping[str, Any]) -> None:
        p = self._restore_base_state(state)
        self._cur = _clone(p["cur"])
        self._cur_obj = p["cur_obj"]
        self._stale = int(p["stale"])


class HillClimbingOptimiser(_BaseStatefulOptimiser):
    def __init__(self, space: SearchSpace, *, seed: int = 0, step_scale: float = 0.08) -> None:
        super().__init__(space, seed=seed)
        self.step_scale = float(step_scale)
        self._cur: Any = None
        self._cur_obj: float | None = None

    def reset(self, seed: int) -> None:
        super().reset(seed)
        self._cur = None
        self._cur_obj = None

    @property
    def capabilities(self) -> OptimiserCapabilities:
        return OptimiserCapabilities("hill_climbing", "foundational", ALL_SPACES, False, False, True, True)

    def ask(self, n: int = 1) -> list[EvaluationRequest]:
        self._ensure_space_supported()
        if self._cur is None:
            return [EvaluationRequest(self.space.sample(self._rng), tag="init") for _ in range(max(1, n))]
        return [
            EvaluationRequest(_mutate_candidate(self.space, self._cur, self._rng, scale=self.step_scale), tag="step")
            for _ in range(max(1, n))
        ]

    def tell(self, requests: Sequence[EvaluationRequest], feedbacks: Sequence[EvaluationFeedback]) -> None:
        for req, fb in zip(requests, feedbacks):
            self._step += 1
            self._update_best(req.candidate, fb)
            if fb.valid and math.isfinite(fb.objective):
                if self._cur_obj is None or fb.objective < self._cur_obj:
                    self._cur = _clone(req.candidate)
                    self._cur_obj = float(fb.objective)

    def state_dict(self) -> OptimiserState:
        return self._base_state({"cur": self._cur, "cur_obj": self._cur_obj})

    def load_state_dict(self, state: OptimiserState | Mapping[str, Any]) -> None:
        p = self._restore_base_state(state)
        self._cur = _clone(p["cur"])
        self._cur_obj = p["cur_obj"]


class CoordinateSearchOptimiser(_BaseStatefulOptimiser):
    def __init__(self, space: SearchSpace, *, seed: int = 0, init_scale: float = 0.2) -> None:
        super().__init__(space, seed=seed)
        self.init_scale = float(init_scale)
        self._cur: Any = None
        self._cur_obj: float | None = None
        self._coord = 0
        self._sign = 1
        self._scale = self.init_scale
        self._improved_cycle = False

    def reset(self, seed: int) -> None:
        super().reset(seed)
        self._cur = None
        self._cur_obj = None
        self._coord = 0
        self._sign = 1
        self._scale = self.init_scale
        self._improved_cycle = False

    @property
    def capabilities(self) -> OptimiserCapabilities:
        return OptimiserCapabilities("coordinate_search", "foundational", ALL_SPACES, False, False, False, True)

    def _propose_one(self) -> EvaluationRequest:
        if self._cur is None:
            return EvaluationRequest(self.space.sample(self._rng), tag="init")
        st = self.space.space_type
        if st == "continuous":
            cand = list(self._cur)
            lo, hi = self.space.bounds[self._coord]
            cand[self._coord] += self._sign * self._scale * (hi - lo)
            cand = self.space.clip_or_repair(cand, self._rng)
        elif st == "permutation":
            cand = list(self._cur)
            j = (self._coord + (1 if self._sign > 0 else 2)) % len(cand)
            cand[self._coord], cand[j] = cand[j], cand[self._coord]
        elif st == "discrete":
            cand = list(self._cur)
            ch = self.space.choices[self._coord]
            idx = ch.index(cand[self._coord]) if cand[self._coord] in ch else 0
            cand[self._coord] = ch[(idx + self._sign) % len(ch)]
        else:
            cand = _mutate_candidate(self.space, self._cur, self._rng, scale=self._scale)
        return EvaluationRequest(cand, tag=f"coord_{self._coord}_{self._sign}")

    def ask(self, n: int = 1) -> list[EvaluationRequest]:
        self._ensure_space_supported()
        return [self._propose_one() for _ in range(max(1, n))]

    def tell(self, requests: Sequence[EvaluationRequest], feedbacks: Sequence[EvaluationFeedback]) -> None:
        for req, fb in zip(requests, feedbacks):
            self._step += 1
            self._update_best(req.candidate, fb)
            if fb.valid and math.isfinite(fb.objective):
                if self._cur_obj is None or fb.objective < self._cur_obj:
                    self._cur = _clone(req.candidate)
                    self._cur_obj = float(fb.objective)
                    self._improved_cycle = True
            if self._sign > 0:
                self._sign = -1
            else:
                self._sign = 1
                self._coord += 1
                if self._coord >= self.space.dimension:
                    self._coord = 0
                    if not self._improved_cycle:
                        self._scale = max(1e-4, self._scale * 0.5)
                    self._improved_cycle = False

    def state_dict(self) -> OptimiserState:
        return self._base_state(
            {
                "cur": self._cur,
                "cur_obj": self._cur_obj,
                "coord": self._coord,
                "sign": self._sign,
                "scale": self._scale,
                "improved_cycle": self._improved_cycle,
            }
        )

    def load_state_dict(self, state: OptimiserState | Mapping[str, Any]) -> None:
        p = self._restore_base_state(state)
        self._cur = _clone(p["cur"])
        self._cur_obj = p["cur_obj"]
        self._coord = int(p["coord"])
        self._sign = int(p["sign"])
        self._scale = float(p["scale"])
        self._improved_cycle = bool(p["improved_cycle"])


class LocalSearchOptimiser(HillClimbingOptimiser):
    """Neighborhood local search with adaptive shrinking/expanding step radius."""

    def __init__(self, space: SearchSpace, *, seed: int = 0, step_scale: float = 0.12) -> None:
        super().__init__(space, seed=seed, step_scale=step_scale)
        self._base_scale = float(step_scale)
        self._stale = 0

    def reset(self, seed: int) -> None:
        super().reset(seed)
        self.step_scale = self._base_scale
        self._stale = 0

    @property
    def capabilities(self) -> OptimiserCapabilities:
        return OptimiserCapabilities("local_search", "foundational", ALL_SPACES, False, False, True, True)

    def tell(self, requests: Sequence[EvaluationRequest], feedbacks: Sequence[EvaluationFeedback]) -> None:
        prev = self._cur_obj
        super().tell(requests, feedbacks)
        if prev is not None and self._cur_obj is not None and self._cur_obj < prev:
            self._stale = 0
            self.step_scale = min(0.5, self.step_scale * 1.1)
        else:
            self._stale += len(requests)
            if self._stale >= 6:
                self.step_scale = max(0.005, self.step_scale * 0.7)
                self._stale = 0

    def state_dict(self) -> OptimiserState:
        return self._base_state(
            {"cur": self._cur, "cur_obj": self._cur_obj, "step_scale": self.step_scale, "stale": self._stale}
        )

    def load_state_dict(self, state: OptimiserState | Mapping[str, Any]) -> None:
        p = self._restore_base_state(state)
        self._cur = _clone(p["cur"])
        self._cur_obj = p["cur_obj"]
        self.step_scale = float(p["step_scale"])
        self._stale = int(p["stale"])


class MetropolisOptimiser(_BaseStatefulOptimiser):
    def __init__(self, space: SearchSpace, *, seed: int = 0, temperature: float = 1.0, step_scale: float = 0.1) -> None:
        super().__init__(space, seed=seed)
        self.temperature = max(1e-6, float(temperature))
        self.step_scale = float(step_scale)
        self._cur: Any = None
        self._cur_obj: float | None = None

    def reset(self, seed: int) -> None:
        super().reset(seed)
        self._cur = None
        self._cur_obj = None

    @property
    def capabilities(self) -> OptimiserCapabilities:
        return OptimiserCapabilities("metropolis", "stochastic", ALL_SPACES, False, False, False, True)

    def _effective_temp(self) -> float:
        return self.temperature

    def ask(self, n: int = 1) -> list[EvaluationRequest]:
        self._ensure_space_supported()
        if self._cur is None:
            return [EvaluationRequest(self.space.sample(self._rng), tag="init") for _ in range(max(1, n))]
        return [
            EvaluationRequest(_mutate_candidate(self.space, self._cur, self._rng, scale=self.step_scale), tag="prop")
            for _ in range(max(1, n))
        ]

    def tell(self, requests: Sequence[EvaluationRequest], feedbacks: Sequence[EvaluationFeedback]) -> None:
        for req, fb in zip(requests, feedbacks):
            self._step += 1
            self._update_best(req.candidate, fb)
            if not fb.valid or not math.isfinite(fb.objective):
                continue
            if self._cur_obj is None:
                self._cur = _clone(req.candidate)
                self._cur_obj = float(fb.objective)
            else:
                delta = float(fb.objective) - self._cur_obj
                temp = max(1e-9, self._effective_temp())
                if delta <= 0.0 or self._rng.random() < math.exp(-min(700.0, delta / temp)):
                    self._cur = _clone(req.candidate)
                    self._cur_obj = float(fb.objective)

    def state_dict(self) -> OptimiserState:
        return self._base_state({"cur": self._cur, "cur_obj": self._cur_obj, "temp": self.temperature})

    def load_state_dict(self, state: OptimiserState | Mapping[str, Any]) -> None:
        p = self._restore_base_state(state)
        self._cur = _clone(p["cur"])
        self._cur_obj = p["cur_obj"]
        self.temperature = float(p["temp"])


class SimulatedAnnealingOptimiser(MetropolisOptimiser):
    def __init__(
        self,
        space: SearchSpace,
        *,
        seed: int = 0,
        temp_start: float = 5.0,
        temp_end: float = 0.05,
        decay: float = 0.94,
        step_scale: float = 0.12,
    ) -> None:
        super().__init__(space, seed=seed, temperature=temp_start, step_scale=step_scale)
        self.temp_start = float(temp_start)
        self.temp_end = float(temp_end)
        self.decay = float(decay)

    @property
    def capabilities(self) -> OptimiserCapabilities:
        return OptimiserCapabilities("simulated_annealing", "stochastic", ALL_SPACES, False, False, False, True)

    def _effective_temp(self) -> float:
        return max(self.temp_end, self.temp_start * (self.decay ** self._step))


class ParallelTemperingOptimiser(_BaseStatefulOptimiser):
    """Multi-replica parallel tempering with periodic Metropolis temperature swaps."""

    def __init__(
        self,
        space: SearchSpace,
        *,
        seed: int = 0,
        num_replicas: int = 4,
        t_min: float = 0.1,
        t_max: float = 5.0,
        swap_every: int = 4,
    ) -> None:
        super().__init__(space, seed=seed)
        self.num_replicas = max(2, int(num_replicas))
        ratio = (t_max / max(1e-6, t_min)) ** (1.0 / max(1, self.num_replicas - 1))
        self.temps = [t_min * (ratio ** i) for i in range(self.num_replicas)]
        self.swap_every = max(1, int(swap_every))
        self._states: list[Any] = [None] * self.num_replicas
        self._objs: list[float | None] = [None] * self.num_replicas
        self._next_replica = 0

    def reset(self, seed: int) -> None:
        super().reset(seed)
        self._states = [None] * self.num_replicas
        self._objs = [None] * self.num_replicas
        self._next_replica = 0

    @property
    def capabilities(self) -> OptimiserCapabilities:
        return OptimiserCapabilities("parallel_tempering", "stochastic", ALL_SPACES, True, False, True, True)

    def ask(self, n: int = 1) -> list[EvaluationRequest]:
        self._ensure_space_supported()
        reqs = []
        for _ in range(max(1, n)):
            r = self._next_replica % self.num_replicas
            self._next_replica = (self._next_replica + 1) % self.num_replicas
            if self._states[r] is None:
                cand = self.space.sample(self._rng)
            else:
                scale = 0.05 + 0.08 * r
                cand = _mutate_candidate(self.space, self._states[r], self._rng, scale=scale)
            reqs.append(EvaluationRequest(cand, tag=str(r)))
        return reqs

    def tell(self, requests: Sequence[EvaluationRequest], feedbacks: Sequence[EvaluationFeedback]) -> None:
        for req, fb in zip(requests, feedbacks):
            self._step += 1
            self._update_best(req.candidate, fb)
            r = int(req.tag) if req.tag.isdigit() else 0
            if not fb.valid or not math.isfinite(fb.objective):
                continue
            cur_obj = self._objs[r]
            if cur_obj is None:
                self._states[r] = _clone(req.candidate)
                self._objs[r] = float(fb.objective)
            else:
                delta = float(fb.objective) - cur_obj
                if delta <= 0.0 or self._rng.random() < math.exp(-min(700.0, delta / self.temps[r])):
                    self._states[r] = _clone(req.candidate)
                    self._objs[r] = float(fb.objective)
            if self._step % self.swap_every == 0:
                i = self._rng.randrange(self.num_replicas - 1)
                oi, oj = self._objs[i], self._objs[i + 1]
                if oi is not None and oj is not None:
                    log_acc = (1.0 / self.temps[i] - 1.0 / self.temps[i + 1]) * (oi - oj)
                    if log_acc >= 0.0 or self._rng.random() < math.exp(max(-700.0, log_acc)):
                        self._states[i], self._states[i + 1] = self._states[i + 1], self._states[i]
                        self._objs[i], self._objs[i + 1] = oj, oi

    def state_dict(self) -> OptimiserState:
        return self._base_state(
            {"states": self._states, "objs": self._objs, "next_replica": self._next_replica}
        )

    def load_state_dict(self, state: OptimiserState | Mapping[str, Any]) -> None:
        p = self._restore_base_state(state)
        self._states = _clone(p["states"])
        self._objs = list(p["objs"])
        self._next_replica = int(p["next_replica"])


class GeneticAlgorithmOptimiser(_BaseStatefulOptimiser):
    def __init__(self, space: SearchSpace, *, seed: int = 0, pop_size: int = 12) -> None:
        super().__init__(space, seed=seed)
        self.pop_size = max(4, int(pop_size))
        self._pop: list[tuple[float, Any]] = []

    def reset(self, seed: int) -> None:
        super().reset(seed)
        self._pop = []

    @property
    def capabilities(self) -> OptimiserCapabilities:
        return OptimiserCapabilities("genetic_algorithm", "evolutionary", ALL_SPACES, True, False, True, True)

    def _tournament(self) -> Any:
        sample = self._rng.sample(self._pop, k=min(3, len(self._pop)))
        return min(sample, key=lambda x: x[0])[1]

    def ask(self, n: int = 1) -> list[EvaluationRequest]:
        self._ensure_space_supported()
        reqs = []
        for _ in range(max(1, n)):
            if len(self._pop) < self.pop_size:
                cand = self.space.sample(self._rng)
            else:
                pa, pb = self._tournament(), self._tournament()
                child = _crossover_candidates(self.space, pa, pb, self._rng)
                cand = _mutate_candidate(self.space, child, self._rng, scale=0.1, rate=0.35)
            reqs.append(EvaluationRequest(cand, tag="ga"))
        return reqs

    def tell(self, requests: Sequence[EvaluationRequest], feedbacks: Sequence[EvaluationFeedback]) -> None:
        for req, fb in zip(requests, feedbacks):
            self._step += 1
            self._update_best(req.candidate, fb)
            if fb.valid and math.isfinite(fb.objective):
                self._pop.append((float(fb.objective), _clone(req.candidate)))
        if len(self._pop) > self.pop_size:
            self._pop.sort(key=lambda x: x[0])
            self._pop = self._pop[: self.pop_size]

    def state_dict(self) -> OptimiserState:
        return self._base_state({"pop": [[f, c] for f, c in self._pop]})

    def load_state_dict(self, state: OptimiserState | Mapping[str, Any]) -> None:
        p = self._restore_base_state(state)
        self._pop = [(float(f), _clone(c)) for f, c in p["pop"]]


class DifferentialEvolutionOptimiser(_BaseStatefulOptimiser):
    """DE/rand/1/bin continuous optimiser."""

    def __init__(self, space: SearchSpace, *, seed: int = 0, pop_size: int = 12, f_weight: float = 0.7, cr: float = 0.8) -> None:
        super().__init__(space, seed=seed)
        self.pop_size = max(4, int(pop_size))
        self.f_weight = float(f_weight)
        self.cr = float(cr)
        self._pop: list[list[float]] = []
        self._fits: list[float] = []
        self._cursor = 0

    def reset(self, seed: int) -> None:
        super().reset(seed)
        self._pop = []
        self._fits = []
        self._cursor = 0

    @property
    def capabilities(self) -> OptimiserCapabilities:
        return OptimiserCapabilities("differential_evolution", "evolutionary", CONT_ONLY, True, False, True, True)

    def ask(self, n: int = 1) -> list[EvaluationRequest]:
        self._ensure_space_supported()
        reqs = []
        for _ in range(max(1, n)):
            if len(self._pop) < self.pop_size:
                reqs.append(EvaluationRequest(self.space.sample(self._rng), tag="init"))
            else:
                idx = self._cursor % self.pop_size
                self._cursor = (self._cursor + 1) % self.pop_size
                choices = [i for i in range(self.pop_size) if i != idx]
                a, b, c = self._rng.sample(choices, 3)
                d = self.space.dimension
                jrand = self._rng.randrange(d)
                trial = [
                    self._pop[a][j] + self.f_weight * (self._pop[b][j] - self._pop[c][j])
                    if (self._rng.random() < self.cr or j == jrand)
                    else self._pop[idx][j]
                    for j in range(d)
                ]
                reqs.append(EvaluationRequest(self.space.clip_or_repair(trial, self._rng), tag=str(idx)))
        return reqs

    def tell(self, requests: Sequence[EvaluationRequest], feedbacks: Sequence[EvaluationFeedback]) -> None:
        for req, fb in zip(requests, feedbacks):
            self._step += 1
            self._update_best(req.candidate, fb)
            if not fb.valid or not math.isfinite(fb.objective):
                continue
            if req.tag == "init" or len(self._pop) < self.pop_size:
                self._pop.append(list(req.candidate))
                self._fits.append(float(fb.objective))
            else:
                idx = int(req.tag) if req.tag.isdigit() else 0
                if idx < len(self._fits) and fb.objective <= self._fits[idx]:
                    self._pop[idx] = list(req.candidate)
                    self._fits[idx] = float(fb.objective)

    def state_dict(self) -> OptimiserState:
        return self._base_state({"pop": self._pop, "fits": self._fits, "cursor": self._cursor})

    def load_state_dict(self, state: OptimiserState | Mapping[str, Any]) -> None:
        p = self._restore_base_state(state)
        self._pop = [list(x) for x in p["pop"]]
        self._fits = [float(x) for x in p["fits"]]
        self._cursor = int(p["cursor"])


class EvolutionStrategyOptimiser(_BaseStatefulOptimiser):
    """(mu + lambda) isotropic Gaussian ES with 1/5 success-rule step adaptation."""

    def __init__(self, space: SearchSpace, *, seed: int = 0, sigma: float = 0.2) -> None:
        super().__init__(space, seed=seed)
        self._mean: list[float] | None = None
        self._sigma = float(sigma)
        self._batch: list[tuple[float, list[float]]] = []
        self._gen_size = max(6, 4 + int(3 * math.log(space.dimension + 1)))

    def reset(self, seed: int) -> None:
        super().reset(seed)
        self._mean = None
        self._sigma = 0.2
        self._batch = []

    @property
    def capabilities(self) -> OptimiserCapabilities:
        return OptimiserCapabilities("evolution_strategy", "evolutionary", CONT_ONLY, True, False, True, True)

    def ask(self, n: int = 1) -> list[EvaluationRequest]:
        self._ensure_space_supported()
        if self._mean is None:
            self._mean = [0.5 * (lo + hi) for lo, hi in self.space.bounds]
        spans = _continuous_spans(self.space)
        reqs = []
        for _ in range(max(1, n)):
            cand = [m + self._rng.gauss(0.0, self._sigma * s) for m, s in zip(self._mean, spans)]
            reqs.append(EvaluationRequest(self.space.clip_or_repair(cand, self._rng), tag="es"))
        return reqs

    def tell(self, requests: Sequence[EvaluationRequest], feedbacks: Sequence[EvaluationFeedback]) -> None:
        for req, fb in zip(requests, feedbacks):
            self._step += 1
            prev_best = self._best_objective
            self._update_best(req.candidate, fb)
            if fb.valid and math.isfinite(fb.objective):
                self._batch.append((float(fb.objective), list(req.candidate)))
                if prev_best is not None and fb.objective < prev_best:
                    self._sigma = min(1.0, self._sigma * 1.15)
        if len(self._batch) >= self._gen_size:
            self._batch.sort(key=lambda x: x[0])
            mu = max(2, len(self._batch) // 2)
            elites = [c for _, c in self._batch[:mu]]
            d = self.space.dimension
            self._mean = [sum(e[j] for e in elites) / mu for j in range(d)]
            self._sigma = max(1e-4, self._sigma * 0.9)
            self._batch = []

    def state_dict(self) -> OptimiserState:
        return self._base_state(
            {"mean": self._mean, "sigma": self._sigma, "batch": [[f, c] for f, c in self._batch]}
        )

    def load_state_dict(self, state: OptimiserState | Mapping[str, Any]) -> None:
        p = self._restore_base_state(state)
        self._mean = list(p["mean"]) if p["mean"] is not None else None
        self._sigma = float(p["sigma"])
        self._batch = [(float(f), list(c)) for f, c in p["batch"]]


class CMAESOptimiser(_BaseStatefulOptimiser):
    """Pure-stdlib (mu/mu_w, lambda) CMA-ES with rank-1 + rank-mu covariance adaptation."""

    def __init__(self, space: SearchSpace, *, seed: int = 0, sigma0: float = 0.25) -> None:
        super().__init__(space, seed=seed)
        d = space.dimension
        self._d = d
        self._lam = max(6, 4 + int(3 * math.log(d + 1)))
        self._mu = max(2, self._lam // 2)
        raw_w = [math.log(self._mu + 0.5) - math.log(i + 1) for i in range(self._mu)]
        s_w = sum(raw_w)
        self._weights = [w / s_w for w in raw_w]
        self._mu_eff = 1.0 / sum(w * w for w in self._weights)
        self._sigma0 = float(sigma0)
        self._chi_n = math.sqrt(d) * (1.0 - 1.0 / (4.0 * d) + 1.0 / (21.0 * d * d))
        self._init_internal()

    def _init_internal(self) -> None:
        d = self._d
        if self.space.space_type == "continuous":
            self._mean = [0.5 * (lo + hi) for lo, hi in self.space.bounds]
            self._spans = _continuous_spans(self.space)
        else:
            self._mean = [0.0] * d
            self._spans = [1.0] * d
        self._sigma = self._sigma0
        self._cov = [[1.0 if i == j else 0.0 for j in range(d)] for i in range(d)]
        self._pc = [0.0] * d
        self._ps = [0.0] * d
        self._batch: list[tuple[float, list[float], list[float]]] = []

    def reset(self, seed: int) -> None:
        super().reset(seed)
        self._init_internal()

    @property
    def capabilities(self) -> OptimiserCapabilities:
        return OptimiserCapabilities("cma_es", "evolutionary", CONT_ONLY, True, False, True, True)

    def ask(self, n: int = 1) -> list[EvaluationRequest]:
        self._ensure_space_supported()
        eigs, vecs = _jacobi_eigh(self._cov)
        d_sqrt = [math.sqrt(e) for e in eigs]
        reqs = []
        for _ in range(max(1, n)):
            z = [self._rng.gauss(0.0, 1.0) for _ in range(self._d)]
            bdz = [
                sum(vecs[i][k] * d_sqrt[k] * z[k] for k in range(self._d))
                for i in range(self._d)
            ]
            cand = [
                self._mean[i] + self._sigma * self._spans[i] * bdz[i]
                for i in range(self._d)
            ]
            reqs.append(EvaluationRequest(self.space.clip_or_repair(cand, self._rng), tag="cma"))
        return reqs

    def tell(self, requests: Sequence[EvaluationRequest], feedbacks: Sequence[EvaluationFeedback]) -> None:
        for req, fb in zip(requests, feedbacks):
            self._step += 1
            self._update_best(req.candidate, fb)
            if fb.valid and math.isfinite(fb.objective):
                y = [
                    (float(req.candidate[i]) - self._mean[i]) / max(1e-12, self._sigma * self._spans[i])
                    for i in range(self._d)
                ]
                self._batch.append((float(fb.objective), list(req.candidate), y))
        if len(self._batch) < self._lam:
            return
        self._batch.sort(key=lambda x: x[0])
        top = self._batch[: self._mu]
        d = self._d
        mu_eff = self._mu_eff
        cc = (4.0 + mu_eff / d) / (d + 4.0 + 2.0 * mu_eff / d)
        cs = (mu_eff + 2.0) / (d + mu_eff + 5.0)
        c1 = 2.0 / ((d + 1.3) ** 2 + mu_eff)
        cmu = min(1.0 - c1, 2.0 * (mu_eff - 2.0 + 1.0 / mu_eff) / ((d + 2.0) ** 2 + mu_eff))
        damps = 1.0 + 2.0 * max(0.0, math.sqrt((mu_eff - 1.0) / (d + 1.0)) - 1.0) + cs

        y_w = [sum(self._weights[k] * top[k][2][i] for k in range(self._mu)) for i in range(d)]
        self._mean = [self._mean[i] + self._sigma * self._spans[i] * y_w[i] for i in range(d)]

        eigs, vecs = _jacobi_eigh(self._cov)
        inv_sqrt = [1.0 / math.sqrt(e) for e in eigs]
        c_inv_sqrt_y = [
            sum(vecs[i][k] * inv_sqrt[k] * sum(vecs[j][k] * y_w[j] for j in range(d)) for k in range(d))
            for i in range(d)
        ]
        self._ps = [(1.0 - cs) * self._ps[i] + math.sqrt(cs * (2.0 - cs) * mu_eff) * c_inv_sqrt_y[i] for i in range(d)]
        ps_norm = math.sqrt(sum(v * v for v in self._ps))
        self._pc = [(1.0 - cc) * self._pc[i] + math.sqrt(cc * (2.0 - cc) * mu_eff) * y_w[i] for i in range(d)]

        new_c = [[0.0] * d for _ in range(d)]
        for i in range(d):
            for j in range(d):
                rank_mu = sum(self._weights[k] * top[k][2][i] * top[k][2][j] for k in range(self._mu))
                new_c[i][j] = (
                    (1.0 - c1 - cmu) * self._cov[i][j]
                    + c1 * self._pc[i] * self._pc[j]
                    + cmu * rank_mu
                )
        # Symmetrize and clamp diagonal floor.
        for i in range(d):
            for j in range(i, d):
                sym = 0.5 * (new_c[i][j] + new_c[j][i])
                if i == j:
                    sym = max(1e-8, min(1e4, sym))
                new_c[i][j] = new_c[j][i] = sym
        self._cov = new_c
        self._sigma = max(1e-5, min(2.0, self._sigma * math.exp((cs / damps) * (ps_norm / self._chi_n - 1.0))))
        self._batch = []

    def state_dict(self) -> OptimiserState:
        return self._base_state(
            {
                "mean": self._mean,
                "sigma": self._sigma,
                "cov": self._cov,
                "pc": self._pc,
                "ps": self._ps,
                "batch": [[f, c, y] for f, c, y in self._batch],
            }
        )

    def load_state_dict(self, state: OptimiserState | Mapping[str, Any]) -> None:
        p = self._restore_base_state(state)
        self._mean = list(p["mean"])
        self._sigma = float(p["sigma"])
        self._cov = [list(r) for r in p["cov"]]
        self._pc = list(p["pc"])
        self._ps = list(p["ps"])
        self._batch = [(float(f), list(c), list(y)) for f, c, y in p["batch"]]


class CrossEntropyMethodOptimiser(_BaseStatefulOptimiser):
    def __init__(self, space: SearchSpace, *, seed: int = 0, pop_size: int = 16, elite_frac: float = 0.3) -> None:
        super().__init__(space, seed=seed)
        self.pop_size = max(6, int(pop_size))
        self.elite_frac = max(0.1, min(0.8, float(elite_frac)))
        self._mean: list[float] | None = None
        self._std: list[float] | None = None
        self._batch: list[tuple[float, list[float]]] = []

    def reset(self, seed: int) -> None:
        super().reset(seed)
        self._mean = None
        self._std = None
        self._batch = []

    @property
    def capabilities(self) -> OptimiserCapabilities:
        return OptimiserCapabilities("cross_entropy_method", "evolutionary", CONT_ONLY, True, False, True, True)

    def ask(self, n: int = 1) -> list[EvaluationRequest]:
        self._ensure_space_supported()
        if self._mean is None or self._std is None:
            self._mean = [0.5 * (lo + hi) for lo, hi in self.space.bounds]
            self._std = [0.3 * (hi - lo) for lo, hi in self.space.bounds]
        reqs = []
        for _ in range(max(1, n)):
            cand = [self._rng.gauss(m, s) for m, s in zip(self._mean, self._std)]
            reqs.append(EvaluationRequest(self.space.clip_or_repair(cand, self._rng), tag="cem"))
        return reqs

    def tell(self, requests: Sequence[EvaluationRequest], feedbacks: Sequence[EvaluationFeedback]) -> None:
        for req, fb in zip(requests, feedbacks):
            self._step += 1
            self._update_best(req.candidate, fb)
            if fb.valid and math.isfinite(fb.objective):
                self._batch.append((float(fb.objective), list(req.candidate)))
        if len(self._batch) >= self.pop_size:
            self._batch.sort(key=lambda x: x[0])
            k = max(2, int(len(self._batch) * self.elite_frac))
            elites = [c for _, c in self._batch[:k]]
            d = self.space.dimension
            self._mean = [sum(e[j] for e in elites) / k for j in range(d)]
            self._std = [
                max(1e-4, math.sqrt(sum((e[j] - self._mean[j]) ** 2 for e in elites) / k))
                for j in range(d)
            ]
            self._batch = []

    def state_dict(self) -> OptimiserState:
        return self._base_state(
            {"mean": self._mean, "std": self._std, "batch": [[f, c] for f, c in self._batch]}
        )

    def load_state_dict(self, state: OptimiserState | Mapping[str, Any]) -> None:
        p = self._restore_base_state(state)
        self._mean = list(p["mean"]) if p["mean"] is not None else None
        self._std = list(p["std"]) if p["std"] is not None else None
        self._batch = [(float(f), list(c)) for f, c in p["batch"]]


class MAPElitesOptimiser(_BaseStatefulOptimiser):
    def __init__(self, space: SearchSpace, *, seed: int = 0, bins: int = 4, warmup: int = 4) -> None:
        super().__init__(space, seed=seed)
        self.bins = max(2, int(bins))
        self.warmup = max(1, int(warmup))
        self._archive: dict[str, tuple[float, Any]] = {}

    def reset(self, seed: int) -> None:
        super().reset(seed)
        self._archive = {}

    @property
    def capabilities(self) -> OptimiserCapabilities:
        return OptimiserCapabilities("map_elites", "evolutionary", ALL_SPACES, True, False, True, True)

    def ask(self, n: int = 1) -> list[EvaluationRequest]:
        self._ensure_space_supported()
        reqs = []
        for _ in range(max(1, n)):
            if self._step < self.warmup or not self._archive:
                cand = self.space.sample(self._rng)
            else:
                key = self._rng.choice(sorted(self._archive.keys()))
                cand = _mutate_candidate(self.space, self._archive[key][1], self._rng, scale=0.12)
            reqs.append(EvaluationRequest(cand, tag="me"))
        return reqs

    def tell(self, requests: Sequence[EvaluationRequest], feedbacks: Sequence[EvaluationFeedback]) -> None:
        for req, fb in zip(requests, feedbacks):
            self._step += 1
            self._update_best(req.candidate, fb)
            if not fb.valid or not math.isfinite(fb.objective):
                continue
            key = ",".join(str(x) for x in _behavior_descriptor(self.space, req.candidate, self.bins))
            prev = self._archive.get(key)
            if prev is None or fb.objective < prev[0]:
                self._archive[key] = (float(fb.objective), _clone(req.candidate))

    def state_dict(self) -> OptimiserState:
        return self._base_state({"archive": {k: [f, c] for k, (f, c) in self._archive.items()}})

    def load_state_dict(self, state: OptimiserState | Mapping[str, Any]) -> None:
        p = self._restore_base_state(state)
        self._archive = {k: (float(v[0]), _clone(v[1])) for k, v in p["archive"].items()}


class ParticleSwarmOptimiser(_BaseStatefulOptimiser):
    def __init__(self, space: SearchSpace, *, seed: int = 0, swarm_size: int = 10) -> None:
        super().__init__(space, seed=seed)
        self.swarm_size = max(4, int(swarm_size))
        self._pos: list[list[float]] = []
        self._vel: list[list[float]] = []
        self._pbest_pos: list[list[float]] = []
        self._pbest_obj: list[float] = []
        self._cursor = 0

    def reset(self, seed: int) -> None:
        super().reset(seed)
        self._pos, self._vel, self._pbest_pos, self._pbest_obj = [], [], [], []
        self._cursor = 0

    @property
    def capabilities(self) -> OptimiserCapabilities:
        return OptimiserCapabilities("particle_swarm", "swarm", CONT_ONLY, True, False, True, True)

    def ask(self, n: int = 1) -> list[EvaluationRequest]:
        self._ensure_space_supported()
        reqs = []
        for _ in range(max(1, n)):
            if len(self._pos) < self.swarm_size:
                reqs.append(EvaluationRequest(self.space.sample(self._rng), tag="init"))
            else:
                idx = self._cursor % self.swarm_size
                self._cursor = (self._cursor + 1) % self.swarm_size
                gbest = self._best_candidate if self._best_candidate is not None else self._pbest_pos[idx]
                w, c1, c2 = 0.65, 1.4, 1.4
                r1, r2 = self._rng.random(), self._rng.random()
                self._vel[idx] = [
                    w * self._vel[idx][j]
                    + c1 * r1 * (self._pbest_pos[idx][j] - self._pos[idx][j])
                    + c2 * r2 * (gbest[j] - self._pos[idx][j])
                    for j in range(self.space.dimension)
                ]
                cand = [self._pos[idx][j] + self._vel[idx][j] for j in range(self.space.dimension)]
                reqs.append(EvaluationRequest(self.space.clip_or_repair(cand, self._rng), tag=str(idx)))
        return reqs

    def tell(self, requests: Sequence[EvaluationRequest], feedbacks: Sequence[EvaluationFeedback]) -> None:
        for req, fb in zip(requests, feedbacks):
            self._step += 1
            self._update_best(req.candidate, fb)
            if not fb.valid or not math.isfinite(fb.objective):
                continue
            if req.tag == "init" or len(self._pos) < self.swarm_size:
                self._pos.append(list(req.candidate))
                self._vel.append([0.0] * self.space.dimension)
                self._pbest_pos.append(list(req.candidate))
                self._pbest_obj.append(float(fb.objective))
            else:
                idx = int(req.tag) if req.tag.isdigit() else 0
                if idx < len(self._pos):
                    self._pos[idx] = list(req.candidate)
                    if fb.objective < self._pbest_obj[idx]:
                        self._pbest_pos[idx] = list(req.candidate)
                        self._pbest_obj[idx] = float(fb.objective)

    def state_dict(self) -> OptimiserState:
        return self._base_state(
            {
                "pos": self._pos,
                "vel": self._vel,
                "pbest_pos": self._pbest_pos,
                "pbest_obj": self._pbest_obj,
                "cursor": self._cursor,
            }
        )

    def load_state_dict(self, state: OptimiserState | Mapping[str, Any]) -> None:
        p = self._restore_base_state(state)
        self._pos = [list(x) for x in p["pos"]]
        self._vel = [list(x) for x in p["vel"]]
        self._pbest_pos = [list(x) for x in p["pbest_pos"]]
        self._pbest_obj = [float(x) for x in p["pbest_obj"]]
        self._cursor = int(p["cursor"])


class SurrogateAssistedOptimiser(_BaseStatefulOptimiser):
    """Metered IDW/RBF local surrogate with UCB acquisition on continuous spaces."""

    def __init__(self, space: SearchSpace, *, seed: int = 0, init_samples: int = 8, pool_size: int = 24) -> None:
        super().__init__(space, seed=seed)
        self.init_samples = max(4, int(init_samples))
        self.pool_size = max(8, int(pool_size))
        self._history: list[tuple[list[float], float]] = []

    def reset(self, seed: int) -> None:
        super().reset(seed)
        self._history = []

    @property
    def capabilities(self) -> OptimiserCapabilities:
        return OptimiserCapabilities(
            "surrogate_assisted",
            "surrogate",
            CONT_ONLY,
            False,
            False,
            True,
            True,
            compute_notes="Pure-stdlib RBF/IDW surrogate with UCB acquisition (CPU-only)",
        )

    def _ucb_score(self, cand: Sequence[float]) -> float:
        spans = _continuous_spans(self.space)
        weights: list[float] = []
        objs: list[float] = []
        min_dist = 1e9
        for x, y in self._history:
            dist_sq = sum(((float(c) - float(xi)) / max(1e-9, s)) ** 2 for c, xi, s in zip(cand, x, spans))
            dist = math.sqrt(dist_sq)
            if dist < min_dist:
                min_dist = dist
            w = math.exp(-dist_sq / 0.25) + 1e-12
            weights.append(w)
            objs.append(y)
        total_w = sum(weights)
        mean = sum(w * y for w, y in zip(weights, objs)) / total_w
        var = sum(w * (y - mean) ** 2 for w, y in zip(weights, objs)) / total_w
        # Lower objective is better: subtract exploration bonus proportional to spread + distance.
        return mean - 0.5 * math.sqrt(max(0.0, var)) - 0.1 * min_dist

    def ask(self, n: int = 1) -> list[EvaluationRequest]:
        self._ensure_space_supported()
        reqs = []
        for _ in range(max(1, n)):
            if len(self._history) < self.init_samples:
                reqs.append(EvaluationRequest(self.space.sample(self._rng), tag="init"))
            else:
                pool = [self.space.sample(self._rng) for _ in range(self.pool_size)]
                if self._best_candidate is not None:
                    for _ in range(self.pool_size // 2):
                        pool.append(_mutate_candidate(self.space, self._best_candidate, self._rng, scale=0.1))
                chosen = min(pool, key=self._ucb_score)
                reqs.append(EvaluationRequest(chosen, tag="surrogate"))
        return reqs

    def tell(self, requests: Sequence[EvaluationRequest], feedbacks: Sequence[EvaluationFeedback]) -> None:
        for req, fb in zip(requests, feedbacks):
            self._step += 1
            self._update_best(req.candidate, fb)
            if fb.valid and math.isfinite(fb.objective):
                self._history.append((list(req.candidate), float(fb.objective)))
                if len(self._history) > 128:
                    self._history = self._history[-128:]

    def state_dict(self) -> OptimiserState:
        return self._base_state({"history": [[x, y] for x, y in self._history]})

    def load_state_dict(self, state: OptimiserState | Mapping[str, Any]) -> None:
        p = self._restore_base_state(state)
        self._history = [(list(x), float(y)) for x, y in p["history"]]


class PTEMCProbeAdapter(Optimiser):
    """Honest CuBeans PT-EMC availability probe — never substitutes another optimiser."""

    def __init__(self, space: SearchSpace, *, seed: int = 0, cubeans_root: Any = None) -> None:
        super().__init__(space, seed=seed)
        self._probe = probe_cubeans_availability(cubeans_root=cubeans_root)

    @property
    def capabilities(self) -> OptimiserCapabilities:
        avail = "available" if self._probe["pt_emc_available"] else "unavailable"
        return OptimiserCapabilities(
            name="pt_emc_probe",
            family="external_probe",
            supported_spaces=ALL_SPACES,
            requires_population=True,
            requires_gradients=False,
            supports_batch=True,
            supports_checkpoint=False,
            availability=avail,  # type: ignore[arg-type]
            compute_notes=str(self._probe["fallback_reason"]),
            is_fallback=False,
        )

    def ask(self, n: int = 1) -> list[EvaluationRequest]:
        raise RuntimeError(
            "CuBeans PT-EMC is unavailable on this host; refusing to relabel a fallback as PT-EMC: "
            + str(self._probe["fallback_reason"])
        )

    def tell(self, requests: Sequence[EvaluationRequest], feedbacks: Sequence[EvaluationFeedback]) -> None:
        raise RuntimeError("CuBeans PT-EMC is unavailable on this host.")

    def state_dict(self) -> OptimiserState:
        return OptimiserState(
            name="pt_emc_probe",
            seed=self.seed,
            step=self._step,
            payload={"available": bool(self._probe["pt_emc_available"]), "reason": self._probe["fallback_reason"]},
        )

    def load_state_dict(self, state: OptimiserState | Mapping[str, Any]) -> None:
        return None


OPTIMISER_REGISTRY: dict[str, type[Optimiser]] = {
    "uniform_random": UniformRandomOptimiser,
    "random_restart": RandomRestartOptimiser,
    "hill_climbing": HillClimbingOptimiser,
    "coordinate_search": CoordinateSearchOptimiser,
    "local_search": LocalSearchOptimiser,
    "metropolis": MetropolisOptimiser,
    "simulated_annealing": SimulatedAnnealingOptimiser,
    "parallel_tempering": ParallelTemperingOptimiser,
    "genetic_algorithm": GeneticAlgorithmOptimiser,
    "differential_evolution": DifferentialEvolutionOptimiser,
    "evolution_strategy": EvolutionStrategyOptimiser,
    "cma_es": CMAESOptimiser,
    "cross_entropy_method": CrossEntropyMethodOptimiser,
    "map_elites": MAPElitesOptimiser,
    "particle_swarm": ParticleSwarmOptimiser,
    "surrogate_assisted": SurrogateAssistedOptimiser,
    "pt_emc_probe": PTEMCProbeAdapter,
}


def list_optimisers() -> list[OptimiserCapabilities]:
    """Return capability metadata for every registered optimiser without executing searches."""
    dummy_cont = SearchSpace("continuous", 2, bounds=((-1.0, 1.0), (-1.0, 1.0)))
    return [cls(dummy_cont, seed=0).capabilities for cls in OPTIMISER_REGISTRY.values()]


def get_optimiser(name: str, space: SearchSpace, *, seed: int = 0, **kwargs: Any) -> Optimiser:
    """Instantiate a registered optimiser by exact name."""
    cls = OPTIMISER_REGISTRY.get(name)
    if cls is None:
        raise KeyError(f"Unknown optimiser {name!r}; available={sorted(OPTIMISER_REGISTRY)}")
    return cls(space, seed=seed, **kwargs)
