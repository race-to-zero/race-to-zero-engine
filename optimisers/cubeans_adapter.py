# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Faithful domain-agnostic adapter wrapping upstream CuBeans `PTEMCSurrogateOptimizer`.

Binds any Race to Zero `SearchSpace` (`continuous`, `discrete`, `permutation`,
`program`, `mixed`) into CuBeans's native `EvolutionSpace` ask-tell contract
with ExtraTrees surrogate pre-filtering, mechanism-aware MAP-Elites, and exact
Liang & Wong Parallel Tempering + Evolutionary Monte Carlo replica exchange.

Never substitutes or relabels a fallback optimizer when `cubeans`, `numpy`, or
`scikit-learn` are unavailable — reports `availability="unavailable"` explicitly.
"""

from __future__ import annotations

import copy
import math
import random
from typing import Any, Sequence

from .interface import (
    EvaluationFeedback,
    EvaluationRequest,
    Optimiser,
    OptimiserCapabilities,
    SearchSpace,
    canonical_json_bytes,
    sha256_hex,
)
from .library import (
    ALL_SPACES,
    _behavior_descriptor,
    _continuous_spans,
    _crossover_candidates,
    _mutate_candidate,
)


def probe_cubeans_pt_emc_runtime() -> dict[str, Any]:
    """Return honest runtime availability for upstream CuBeans `PTEMCSurrogateOptimizer`."""
    try:
        import numpy  # type: ignore[import-not-found]
        import sklearn  # type: ignore[import-not-found]
        from cubeans.evolve.optimizers import (  # type: ignore[import-not-found]
            CandidateOutcome,
            EvolutionSpace,
            PTEMCSurrogateOptimizer,
        )
    except Exception as exc:
        return {
            "available": False,
            "reason": f"{type(exc).__name__}: {exc}",
            "optimizer": None,
            "numpy": None,
            "sklearn": None,
        }
    return {
        "available": True,
        "upstream_commit": "570a9ce2",
        "optimizer": PTEMCSurrogateOptimizer.__name__,
        "evolution_space": EvolutionSpace.__name__,
        "outcome_cls": CandidateOutcome.__name__,
        "numpy": getattr(numpy, "__version__", "unknown"),
        "sklearn": getattr(sklearn, "__version__", "unknown"),
    }


def _candidate_fingerprint(cand: Any) -> str:
    try:
        return sha256_hex(canonical_json_bytes(cand))[:24]
    except (TypeError, ValueError):
        return sha256_hex(repr(cand).encode("utf-8", errors="replace"))[:24]


def _default_features(space: SearchSpace, cand: Any) -> list[float]:
    custom = space.metadata.get("features")
    if callable(custom):
        return [float(x) for x in custom(cand)]
    if space.space_type == "continuous":
        spans = _continuous_spans(space)
        return [
            (float(v) - lo) / max(1e-9, s)
            for v, (lo, _hi), s in zip(cand, space.bounds, spans)
        ]
    if space.space_type == "permutation":
        n = max(1, len(cand))
        return [float(v) / n for v in cand]
    if space.space_type == "discrete":
        out: list[float] = []
        for val, ch in zip(cand, space.choices):
            try:
                idx = list(ch).index(val)
            except ValueError:
                idx = 0
            out.append(float(idx) / max(1, len(ch) - 1))
        return out
    return [float(b) / 255.0 for b in sha256_hex(str(cand).encode("utf-8")).encode("ascii")[:8]]


class CuBeansPTEMCOptimiser(Optimiser):
    """Genuine upstream CuBeans `PTEMCSurrogateOptimizer` adapted to RtZ `SearchSpace`."""

    def __init__(
        self,
        space: SearchSpace,
        *,
        seed: int = 0,
        f_baseline: float | None = None,
        f_target: float | None = None,
        n_replicas: int = 4,
        warmup_evals: int = 8,
        pool_size: int = 16,
        refit_every: int = 4,
    ) -> None:
        super().__init__(space, seed=seed)
        info = probe_cubeans_pt_emc_runtime()
        if not info["available"]:
            raise RuntimeError(f"CuBeans PTEMCSurrogateOptimizer unavailable: {info['reason']}")
        from cubeans.evolve.optimizers import (  # type: ignore[import-not-found]
            CandidateOutcome,
            EvolutionSpace,
            PTEMCSurrogateOptimizer,
        )

        self._outcome_cls = CandidateOutcome
        self._f_baseline = f_baseline
        self._f_target = f_target
        self._obs_min: float | None = None
        self._obs_max: float | None = None
        self._pending: dict[int, tuple[Any, str]] = {}

        init_rng = random.Random(seed)
        n_seeds = max(2, min(n_replicas, 4))
        seeds = [space.sample(init_rng) for _ in range(n_seeds)]

        def _mut(cand: Any, r: random.Random) -> Any:
            custom_m = space.metadata.get("mutator")
            if callable(custom_m):
                return space.clip_or_repair(custom_m(cand, r), r)
            return _mutate_candidate(space, cand, r, scale=0.14, rate=0.5, swap_count=1)

        def _xover(a: Any, b: Any, r: random.Random) -> Any:
            custom_x = space.metadata.get("crossover")
            if callable(custom_x):
                return space.clip_or_repair(custom_x(a, b, r), r)
            return _crossover_candidates(space, a, b, r)

        def _mech(cand: Any) -> str:
            desc = _behavior_descriptor(space, cand, bins=4)
            return f"{space.space_type}:{','.join(str(x) for x in desc[:2])}"

        cont_get = None
        cont_set = None
        if space.space_type == "continuous":
            spans = _continuous_spans(space)
            lows = [lo for lo, _hi in space.bounds]

            def _cget(cand: Any) -> list[float]:
                return [(float(v) - lo) / max(1e-9, s) for v, lo, s in zip(cand, lows, spans)]

            def _cset(base: Any, vec: Sequence[float]) -> Any:
                raw = [lo + max(0.0, min(1.0, float(u))) * s for u, lo, s in zip(vec, lows, spans)]
                return space.clip_or_repair(raw, init_rng)

            cont_get = _cget
            cont_set = _cset

        evo_space = EvolutionSpace(
            seeds=seeds,
            fingerprint_fn=_candidate_fingerprint,
            mutate_fn=_mut,
            crossover_fn=_xover,
            schedule_mutate_fn=_mut,
            mechanism_fn=_mech,
            features_fn=lambda cand: _default_features(space, cand),
            continuous_get_fn=cont_get,
            continuous_set_fn=cont_set,
        )
        self._opt = PTEMCSurrogateOptimizer(
            n_replicas=n_replicas,
            warmup_evals=warmup_evals,
            pool_size=pool_size,
            refit_every=refit_every,
            mechanism_niches=True,
            adaptive_operators=True,
            max_dup_streak=100,
        ).bind(evo_space, seed=seed)

    @property
    def capabilities(self) -> OptimiserCapabilities:
        return OptimiserCapabilities(
            name="cubeans_pt_emc",
            family="pt_emc_surrogate",
            supported_spaces=ALL_SPACES,
            requires_population=True,
            requires_gradients=False,
            supports_batch=True,
            supports_checkpoint=False,
            availability="available",
            compute_notes="Genuine upstream Chokyotager/CuBeans (570a9ce2) PTEMCSurrogateOptimizer via EvolutionSpace adapter.",
            is_fallback=False,
        )

    def _to_outcome(self, cand: Any, fb: EvaluationFeedback) -> Any:
        fp = _candidate_fingerprint(cand)
        if not fb.valid or not math.isfinite(float(fb.objective)):
            return self._outcome_cls(
                fingerprint=fp,
                fitness=0.0,
                error=5.0,
                cosine=0.0,
                feasible=False,
                trainable=False,
                mechanism="invalid",
                failed=True,
            )
        obj = float(fb.objective)
        if self._obs_min is None or obj < self._obs_min:
            self._obs_min = obj
        if self._obs_max is None or obj > self._obs_max:
            self._obs_max = obj

        if self._f_baseline is not None and self._f_target is not None and abs(self._f_baseline - self._f_target) > 1e-12:
            gap = self._f_baseline - self._f_target
            norm_err = max(0.0, min(2.0, (obj - self._f_target) / gap))
        else:
            span = max(1e-6, (self._obs_max - self._obs_min) if self._obs_max is not None and self._obs_min is not None else 1.0)
            norm_err = max(0.0, min(2.0, (obj - (self._obs_min or 0.0)) / span))

        # Smooth positive fitness mapped so CuBeans energy `-log(fitness)` equals `2.0 * norm_err`.
        fitness = math.exp(-max(0.0, min(6.0, 2.0 * norm_err)))
        desc = _behavior_descriptor(self.space, cand, bins=4)
        return self._outcome_cls(
            fingerprint=fp,
            fitness=fitness,
            error=min(1.0, norm_err),
            cosine=max(0.0, 1.0 - min(1.0, norm_err)),
            feasible=True,
            trainable=True,
            mechanism=f"{self.space.space_type}:{','.join(str(x) for x in desc[:2])}",
            failed=False,
        )

    def ask(self, n: int = 1) -> list[EvaluationRequest]:
        self._ensure_space_supported()
        reqs: list[EvaluationRequest] = []
        for _ in range(max(1, n)):
            prop = self._opt.ask()
            if prop is None:
                cand = self.space.sample(self._rng)
                tag = "pt_emc_resample"
            else:
                cand, tag = prop
            req = EvaluationRequest(copy.deepcopy(cand), tag=f"cubeans_pt_emc:{tag}")
            self._pending[id(req)] = (cand, tag)
            reqs.append(req)
        return reqs

    def tell(self, requests: Sequence[EvaluationRequest], feedbacks: Sequence[EvaluationFeedback]) -> None:
        for req, fb in zip(requests, feedbacks):
            self._step += 1
            orig = self._pending.pop(id(req), (req.candidate, "unknown"))
            if fb.valid and math.isfinite(float(fb.objective)):
                self._update_best(req.candidate, fb)
            self._opt.tell(orig[0], self._to_outcome(orig[0], fb))

    def state_dict(self) -> Any:
        raise NotImplementedError("Upstream CuBeans PTEMCSurrogateOptimizer does not expose full state serialization.")

    def load_state_dict(self, state: Any) -> None:
        raise NotImplementedError("Upstream CuBeans PTEMCSurrogateOptimizer does not expose full state restoration.")


__all__ = ["CuBeansPTEMCOptimiser", "probe_cubeans_pt_emc_runtime"]
