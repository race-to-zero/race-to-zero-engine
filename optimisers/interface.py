# SPDX-License-Identifier: Apache-2.0
"""General, optimizer-agnostic search interface with external budget tracking."""

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass, field
import hashlib
import json
import math
import random
import time
from typing import Any, Callable, Literal, Mapping, Sequence

SUPPORTED_SPACE_TYPES: frozenset[str] = frozenset(
    {"continuous", "discrete", "permutation", "mixed", "graph", "program"}
)
MAX_STATE_BYTES = 1_048_576


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(
        obj,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=True,
        allow_nan=False,
    ).encode("utf-8")


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def rng_state_to_json(rng: random.Random) -> Any:
    version, internal, gauss = rng.getstate()
    return [version, list(internal), gauss]


def rng_state_from_json(raw: Any) -> tuple[Any, ...]:
    version, internal, gauss = raw
    return (version, tuple(internal), gauss)


@dataclass
class SearchSpace:
    """Description of a candidate search space with sampling, validation, and repair."""

    space_type: str
    dimension: int
    bounds: tuple[tuple[float, float], ...] = ()
    choices: tuple[tuple[Any, ...], ...] = ()
    metadata: dict[str, Any] = field(default_factory=dict)
    sampler: Callable[[random.Random], Any] | None = None
    validator: Callable[[Any], bool] | None = None
    repairer: Callable[[Any, random.Random], Any] | None = None

    def __post_init__(self) -> None:
        if self.space_type not in SUPPORTED_SPACE_TYPES:
            raise ValueError(
                f"Unsupported space_type {self.space_type!r}; "
                f"expected one of {sorted(SUPPORTED_SPACE_TYPES)}"
            )
        if self.dimension < 1:
            raise ValueError(f"dimension must be >= 1, got {self.dimension}")
        if self.space_type == "continuous":
            if len(self.bounds) != self.dimension:
                raise ValueError(
                    f"continuous space requires {self.dimension} bounds, got {len(self.bounds)}"
                )
            for lo, hi in self.bounds:
                if not (math.isfinite(lo) and math.isfinite(hi) and lo < hi):
                    raise ValueError(f"Invalid continuous bound pair: ({lo}, {hi})")
        elif self.space_type == "discrete":
            if len(self.choices) != self.dimension:
                raise ValueError(
                    f"discrete space requires {self.dimension} choice tuples, got {len(self.choices)}"
                )
            if any(len(c) == 0 for c in self.choices):
                raise ValueError("discrete choice tuples must be non-empty")
        elif self.space_type == "mixed":
            if len(self.bounds) + len(self.choices) != self.dimension:
                raise ValueError(
                    "mixed space requires len(bounds) + len(choices) == dimension"
                )
        elif self.space_type in ("graph", "program") and self.sampler is None:
            raise ValueError(f"{self.space_type} space requires an explicit sampler callable")

    def sample(self, rng: random.Random) -> Any:
        if self.sampler is not None:
            return self.sampler(rng)
        if self.space_type == "continuous":
            return [rng.uniform(lo, hi) for lo, hi in self.bounds]
        if self.space_type == "discrete":
            return [rng.choice(c) for c in self.choices]
        if self.space_type == "permutation":
            perm = list(range(self.dimension))
            rng.shuffle(perm)
            return perm
        if self.space_type == "mixed":
            cont = [rng.uniform(lo, hi) for lo, hi in self.bounds]
            disc = [rng.choice(c) for c in self.choices]
            return cont + disc
        raise ValueError(f"No sampler configured for space_type={self.space_type!r}")

    def validate(self, candidate: Any) -> bool:
        if self.validator is not None:
            return bool(self.validator(candidate))
        if self.space_type == "continuous":
            if not isinstance(candidate, (list, tuple)) or len(candidate) != self.dimension:
                return False
            for val, (lo, hi) in zip(candidate, self.bounds):
                if isinstance(val, bool) or not isinstance(val, (int, float)):
                    return False
                if not math.isfinite(val) or not (lo <= val <= hi):
                    return False
            return True
        if self.space_type == "discrete":
            if not isinstance(candidate, (list, tuple)) or len(candidate) != self.dimension:
                return False
            return all(val in ch for val, ch in zip(candidate, self.choices))
        if self.space_type == "permutation":
            if not isinstance(candidate, (list, tuple)) or len(candidate) != self.dimension:
                return False
            if any(isinstance(v, bool) or not isinstance(v, int) for v in candidate):
                return False
            return set(candidate) == set(range(self.dimension))
        if self.space_type == "mixed":
            if not isinstance(candidate, (list, tuple)) or len(candidate) != self.dimension:
                return False
            nb = len(self.bounds)
            for val, (lo, hi) in zip(candidate[:nb], self.bounds):
                if isinstance(val, bool) or not isinstance(val, (int, float)):
                    return False
                if not math.isfinite(val) or not (lo <= val <= hi):
                    return False
            return all(val in ch for val, ch in zip(candidate[nb:], self.choices))
        return candidate is not None

    def clip_or_repair(self, candidate: Any, rng: random.Random | None = None) -> Any:
        eff_rng = rng if rng is not None else random.Random(0)
        if self.repairer is not None:
            return self.repairer(candidate, eff_rng)
        if self.space_type == "continuous":
            if not isinstance(candidate, (list, tuple)) or len(candidate) != self.dimension:
                return self.sample(eff_rng)
            out = []
            for val, (lo, hi) in zip(candidate, self.bounds):
                if isinstance(val, bool) or not isinstance(val, (int, float)) or not math.isfinite(val):
                    out.append(0.5 * (lo + hi))
                else:
                    out.append(max(lo, min(hi, float(val))))
            return out
        if self.space_type == "discrete":
            if not isinstance(candidate, (list, tuple)) or len(candidate) != self.dimension:
                return self.sample(eff_rng)
            return [val if val in ch else ch[0] for val, ch in zip(candidate, self.choices)]
        if self.space_type == "permutation":
            if not isinstance(candidate, (list, tuple)):
                return self.sample(eff_rng)
            seen: set[int] = set()
            kept: list[int] = []
            for v in candidate:
                if not isinstance(v, bool) and isinstance(v, int) and 0 <= v < self.dimension and v not in seen:
                    seen.add(v)
                    kept.append(v)
            missing = [i for i in range(self.dimension) if i not in seen]
            eff_rng.shuffle(missing)
            return kept + missing
        if self.space_type == "mixed":
            if not isinstance(candidate, (list, tuple)) or len(candidate) != self.dimension:
                return self.sample(eff_rng)
            nb = len(self.bounds)
            cont = [
                0.5 * (lo + hi)
                if (isinstance(v, bool) or not isinstance(v, (int, float)) or not math.isfinite(v))
                else max(lo, min(hi, float(v)))
                for v, (lo, hi) in zip(candidate[:nb], self.bounds)
            ]
            disc = [v if v in ch else ch[0] for v, ch in zip(candidate[nb:], self.choices)]
            return cont + disc
        return candidate if self.validate(candidate) else self.sample(eff_rng)


@dataclass(frozen=True)
class OptimiserCapabilities:
    """Explicit capability and availability metadata for an optimizer."""

    name: str
    family: str
    supported_spaces: tuple[str, ...]
    requires_population: bool
    requires_gradients: bool
    supports_batch: bool
    supports_checkpoint: bool
    availability: Literal["available", "unavailable"] = "available"
    compute_notes: str = "CPU-only pure Python stdlib"
    is_fallback: bool = False

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "family": self.family,
            "supported_spaces": list(self.supported_spaces),
            "requires_population": self.requires_population,
            "requires_gradients": self.requires_gradients,
            "supports_batch": self.supports_batch,
            "supports_checkpoint": self.supports_checkpoint,
            "availability": self.availability,
            "compute_notes": self.compute_notes,
            "is_fallback": self.is_fallback,
        }


@dataclass(frozen=True)
class EvaluationRequest:
    """Candidate proposed by an optimizer for independent evaluation."""

    candidate: Any
    tag: str = ""
    request_id: str = ""


@dataclass(frozen=True)
class EvaluationFeedback:
    """Independent evaluation feedback returned to an optimizer (lower objective is better)."""

    objective: float
    valid: bool = True
    cost_charged: int = 1
    metadata: dict[str, Any] = field(default_factory=dict)


class BudgetTracker:
    """External hard budget enforcement — limits cannot be modified by an optimizer."""

    def __init__(
        self,
        *,
        max_evals: int,
        max_wall_seconds: float = 900.0,
        max_invalid_proposals: int | None = None,
        clock: Callable[[], float] | None = None,
    ) -> None:
        if max_evals < 1:
            raise ValueError(f"max_evals must be >= 1, got {max_evals}")
        if max_wall_seconds <= 0:
            raise ValueError(f"max_wall_seconds must be > 0, got {max_wall_seconds}")
        if max_invalid_proposals is not None and max_invalid_proposals < 0:
            raise ValueError("max_invalid_proposals must be >= 0")
        self._max_evals = int(max_evals)
        self._max_wall_seconds = float(max_wall_seconds)
        self._max_invalid_proposals = max_invalid_proposals
        self._clock = clock if clock is not None else time.monotonic
        self._start_time = self._clock()
        self._evals_used = 0
        self._invalid_count = 0

    @property
    def max_evals(self) -> int:
        return self._max_evals

    @property
    def max_wall_seconds(self) -> float:
        return self._max_wall_seconds

    @property
    def max_invalid_proposals(self) -> int | None:
        return self._max_invalid_proposals

    @property
    def evals_used(self) -> int:
        return self._evals_used

    @property
    def invalid_count(self) -> int:
        return self._invalid_count

    @property
    def wall_elapsed_s(self) -> float:
        return max(0.0, self._clock() - self._start_time)

    @property
    def remaining_evals(self) -> int:
        return max(0, self._max_evals - self._evals_used)

    def charge(self, feedback: EvaluationFeedback) -> None:
        self._evals_used += max(0, int(feedback.cost_charged))
        if not feedback.valid:
            self._invalid_count += 1

    def over_budget(self) -> bool:
        if self._evals_used >= self._max_evals:
            return True
        if self.wall_elapsed_s >= self._max_wall_seconds:
            return True
        if (
            self._max_invalid_proposals is not None
            and self._invalid_count >= self._max_invalid_proposals
        ):
            return True
        return False

    def snapshot(self) -> dict[str, Any]:
        return {
            "max_evals": self._max_evals,
            "max_wall_seconds": self._max_wall_seconds,
            "max_invalid_proposals": self._max_invalid_proposals,
            "evals_used": self._evals_used,
            "invalid_count": self._invalid_count,
            "wall_elapsed_s": round(self.wall_elapsed_s, 6),
            "over_budget": self.over_budget(),
        }


@dataclass(frozen=True)
class OptimiserState:
    """Bounded, SHA-256-integrity-checked JSON-serializable optimizer checkpoint."""

    name: str
    seed: int
    step: int
    payload: dict[str, Any]
    sha256: str = ""

    def __post_init__(self) -> None:
        encoded = canonical_json_bytes(
            {"name": self.name, "seed": self.seed, "step": self.step, "payload": self.payload}
        )
        if len(encoded) > MAX_STATE_BYTES:
            raise ValueError(
                f"OptimiserState size {len(encoded)} bytes exceeds limit {MAX_STATE_BYTES}"
            )
        digest = sha256_hex(encoded)
        if self.sha256 and self.sha256 != digest:
            raise ValueError(
                f"OptimiserState SHA-256 mismatch: expected {self.sha256}, got {digest}"
            )
        object.__setattr__(self, "sha256", digest)

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "seed": self.seed,
            "step": self.step,
            "payload": self.payload,
            "sha256": self.sha256,
        }

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> "OptimiserState":
        return cls(
            name=str(data["name"]),
            seed=int(data["seed"]),
            step=int(data["step"]),
            payload=dict(data["payload"]),
            sha256=str(data.get("sha256", "")),
        )


class Optimiser(ABC):
    """Abstract base class for ask/tell optimizers across arbitrary search spaces."""

    def __init__(self, space: SearchSpace, *, seed: int = 0) -> None:
        self.space = space
        self.seed = int(seed)
        self._step = 0
        self._rng = random.Random(self.seed)
        self._best_candidate: Any = None
        self._best_objective: float | None = None

    @property
    @abstractmethod
    def capabilities(self) -> OptimiserCapabilities:
        raise NotImplementedError

    def _ensure_space_supported(self) -> None:
        if self.space.space_type not in self.capabilities.supported_spaces:
            raise ValueError(
                f"Optimizer {self.capabilities.name!r} does not support space_type "
                f"{self.space.space_type!r}; supported={self.capabilities.supported_spaces}"
            )

    def _update_best(self, candidate: Any, feedback: EvaluationFeedback) -> bool:
        if not feedback.valid or not math.isfinite(feedback.objective):
            return False
        if self._best_objective is None or feedback.objective < self._best_objective:
            self._best_candidate = candidate
            self._best_objective = float(feedback.objective)
            return True
        return False

    def reset(self, seed: int) -> None:
        self.seed = int(seed)
        self._step = 0
        self._rng = random.Random(self.seed)
        self._best_candidate = None
        self._best_objective = None

    @abstractmethod
    def ask(self, n: int = 1) -> list[EvaluationRequest]:
        raise NotImplementedError

    @abstractmethod
    def tell(
        self,
        requests: Sequence[EvaluationRequest],
        feedbacks: Sequence[EvaluationFeedback],
    ) -> None:
        raise NotImplementedError

    def best(self) -> tuple[Any, float] | None:
        if self._best_objective is None:
            return None
        return (self._best_candidate, self._best_objective)

    @abstractmethod
    def state_dict(self) -> OptimiserState:
        raise NotImplementedError

    @abstractmethod
    def load_state_dict(self, state: OptimiserState | Mapping[str, Any]) -> None:
        raise NotImplementedError
