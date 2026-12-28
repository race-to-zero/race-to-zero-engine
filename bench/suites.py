# SPDX-License-Identifier: Apache-2.0
"""Frozen pilot GPU benchmark workload definitions (metadata only; no execution).

Defines the initial BF16 pilot suites specified in Race-to-Zero-Agent.md §3:
- A01: Causal SDPA training (forward + dQ, dK, dV)
- M01: Streaming GEMV (timing only; L2 weight rotation required)
- M02: Training GEMM (forward + dX, dW; no bias)

All suites remain ``draft`` until card detection, numerical tolerances,
reviewers, and launch gates are explicitly approved. No CUDA/GPU code lives here.
"""

from __future__ import annotations

from dataclasses import dataclass
from types import MappingProxyType
from typing import Mapping


@dataclass(frozen=True)
class ShapeCase:
    """Immutable metadata describing a single workload shape case."""

    case_id: str
    dims: Mapping[str, int]
    is_held_out: bool = False
    description: str = ""

    def canonical_dims(self) -> tuple[tuple[str, int], ...]:
        """Return a hashable, order-independent representation of shape dimensions."""
        return tuple(sorted(self.dims.items()))


@dataclass(frozen=True)
class SuiteDefinition:
    """Immutable specification metadata for one benchmark suite."""

    race_id: str
    suite_id: str
    spec_version: int
    title: str
    task_type: str
    timing_only: bool
    activation_status: str
    precision: str
    accumulator_precision: str
    layout: str
    reference_impl: str
    separate_logged_backends: tuple[str, ...]
    required_outputs: tuple[str, ...]
    required_gradients: tuple[str, ...]
    required_work_components: tuple[str, ...]
    include_fwd_and_bwd: bool
    l2_weight_rotation_required: bool
    input_seed: int
    default_rtol: float
    default_atol: float
    zero_threshold: float
    dropout: float | None
    is_causal: bool | None
    work_metric: str
    shape_cases: tuple[ShapeCase, ...]
    held_out_confirmation_shapes: tuple[ShapeCase, ...]
    notes: str = ""

    @property
    def shape_case_ids(self) -> tuple[str, ...]:
        return tuple(case.case_id for case in self.shape_cases)

    @property
    def held_out_shape_case_ids(self) -> tuple[str, ...]:
        return tuple(case.case_id for case in self.held_out_confirmation_shapes)


# Unit-test sanity constants from Race-to-Zero-Agent.md §3 for N=512 causal mask.
A01_N512_VALID_CAUSAL_PAIRS_PER_HEAD = 131_328
A01_N512_TILE64_EVALUATED_TILES = 36
A01_N512_TILE64_FULL_SLOTS_PER_HEAD = 147_456


def _build_a01_suite() -> SuiteDefinition:
    tuning_cases = tuple(
        ShapeCase(
            case_id=f"a01_b2_h8_n{seq_len}_d{head_dim}",
            dims=MappingProxyType({"B": 2, "H": 8, "N": seq_len, "D": head_dim}),
            description=f"Causal SDPA BF16 B=2 H=8 N={seq_len} D={head_dim}",
        )
        for seq_len in (512, 1024, 2048)
        for head_dim in (64, 128)
    )
    held_out_cases = (
        ShapeCase(
            case_id="a01_holdout_b2_h8_n768_d64",
            dims=MappingProxyType({"B": 2, "H": 8, "N": 768, "D": 64}),
            is_held_out=True,
            description="Held-out confirmation shape N=768 D=64",
        ),
        ShapeCase(
            case_id="a01_holdout_b2_h8_n1536_d128",
            dims=MappingProxyType({"B": 2, "H": 8, "N": 1536, "D": 128}),
            is_held_out=True,
            description="Held-out confirmation shape N=1536 D=128",
        ),
        ShapeCase(
            case_id="a01_holdout_b2_h8_n513_d64",
            dims=MappingProxyType({"B": 2, "H": 8, "N": 513, "D": 64}),
            is_held_out=True,
            description="Held-out awkward tail shape N=513 D=64",
        ),
    )
    return SuiteDefinition(
        race_id="A01",
        suite_id="a01-causal-sdpa-bf16-v1",
        spec_version=1,
        title="Causal SDPA training",
        task_type="training",
        timing_only=False,
        activation_status="draft",
        precision="bf16",
        accumulator_precision="fp32",
        layout="contiguous_bhsd",
        reference_impl="torch.nn.functional.scaled_dot_product_attention+backward",
        separate_logged_backends=("flash_attention",),
        required_outputs=("Y",),
        required_gradients=("dQ", "dK", "dV"),
        required_work_components=(
            "forward",
            "dQ",
            "dK",
            "dV",
            "preparation",
            "transfers",
            "reductions",
            "setup",
        ),
        include_fwd_and_bwd=True,
        l2_weight_rotation_required=False,
        input_seed=100101,
        # Proposed pre-launch BF16 tolerances pending hardware pin and reviewer approval.
        default_rtol=1.6e-2,
        default_atol=1.6e-2,
        zero_threshold=0.0,
        dropout=0.0,
        is_causal=True,
        work_metric="scalar_mads_modeled_tile_plan",
        shape_cases=tuning_cases,
        held_out_confirmation_shapes=held_out_cases,
        notes=(
            "Contiguous BHSD, dropout=0, causal=True. Log actual PyTorch SDPA backend; "
            "report FlashAttention separately when supported. Forward-only saving must "
            "never be advertised as training performance."
        ),
    )


def _build_m01_suite() -> SuiteDefinition:
    tuning_cases = (
        ShapeCase(
            case_id="m01_4096x4096_v1",
            dims=MappingProxyType({"M": 4096, "K": 4096, "batch_vec": 1}),
            description="Streaming GEMV BF16 row-major 4096x4096 single vector",
        ),
        ShapeCase(
            case_id="m01_11008x4096_v1",
            dims=MappingProxyType({"M": 11008, "K": 4096, "batch_vec": 1}),
            description="Streaming GEMV BF16 row-major 11008x4096 single vector",
        ),
    )
    held_out_cases = (
        ShapeCase(
            case_id="m01_holdout_5120x4096_v1",
            dims=MappingProxyType({"M": 5120, "K": 4096, "batch_vec": 1}),
            is_held_out=True,
            description="Held-out confirmation shape 5120x4096 single vector",
        ),
        ShapeCase(
            case_id="m01_holdout_8192x4096_v1",
            dims=MappingProxyType({"M": 8192, "K": 4096, "batch_vec": 1}),
            is_held_out=True,
            description="Held-out confirmation shape 8192x4096 single vector",
        ),
    )
    return SuiteDefinition(
        race_id="M01",
        suite_id="m01-streaming-gemv-bf16-v1",
        spec_version=1,
        title="Streaming GEMV for decoding",
        task_type="inference_streaming",
        timing_only=True,
        activation_status="draft",
        precision="bf16",
        accumulator_precision="fp32",
        layout="row_major",
        reference_impl="torch.mv",
        separate_logged_backends=(),
        required_outputs=("y",),
        required_gradients=(),
        required_work_components=(
            "forward",
            "preparation",
            "transfers",
            "reductions",
            "setup",
            "l2_weight_rotation",
        ),
        include_fwd_and_bwd=False,
        l2_weight_rotation_required=True,
        input_seed=200101,
        default_rtol=1.6e-2,
        default_atol=1.6e-2,
        zero_threshold=0.0,
        dropout=None,
        is_causal=None,
        work_metric="timing_only_modeled_block_transfers_tbd",
        shape_cases=tuning_cases,
        held_out_confirmation_shapes=held_out_cases,
        notes=(
            "Timing only until a meaningful proof challenge exists. Rotate weights "
            "beyond L2 cache capacity for the streaming measurement."
        ),
    )


def _build_m02_suite() -> SuiteDefinition:
    tuning_cases = (
        ShapeCase(
            case_id="m02_m128_k4096_n11008",
            dims=MappingProxyType({"M": 128, "K": 4096, "N": 11008}),
            description="Training GEMM BF16 X[128,4096] * W[11008,4096]^T no bias",
        ),
        ShapeCase(
            case_id="m02_m2048_k4096_n11008",
            dims=MappingProxyType({"M": 2048, "K": 4096, "N": 11008}),
            description="Training GEMM BF16 X[2048,4096] * W[11008,4096]^T no bias",
        ),
    )
    held_out_cases = (
        ShapeCase(
            case_id="m02_holdout_m257_k4096_n11008",
            dims=MappingProxyType({"M": 257, "K": 4096, "N": 11008}),
            is_held_out=True,
            description="Held-out awkward tail shape M=257 K=4096 N=11008",
        ),
        ShapeCase(
            case_id="m02_holdout_m1024_k4096_n11008",
            dims=MappingProxyType({"M": 1024, "K": 4096, "N": 11008}),
            is_held_out=True,
            description="Held-out confirmation shape M=1024 K=4096 N=11008",
        ),
    )
    return SuiteDefinition(
        race_id="M02",
        suite_id="m02-training-gemm-bf16-v1",
        spec_version=1,
        title="Training GEMM",
        task_type="training",
        timing_only=False,
        activation_status="draft",
        precision="bf16",
        accumulator_precision="fp32",
        layout="row_major_x_mk_w_nk_transposed_no_bias",
        reference_impl="torch.nn.functional.linear(bias=None)+backward",
        separate_logged_backends=(),
        required_outputs=("Y",),
        required_gradients=("dX", "dW"),
        required_work_components=(
            "forward",
            "dX",
            "dW",
            "preparation",
            "transfers",
            "reductions",
            "setup",
        ),
        include_fwd_and_bwd=True,
        l2_weight_rotation_required=False,
        input_seed=300101,
        default_rtol=1.6e-2,
        default_atol=1.6e-2,
        zero_threshold=0.0,
        dropout=None,
        is_causal=None,
        work_metric="temporary_reads_writes_under_scratch_limit",
        shape_cases=tuning_cases,
        held_out_confirmation_shapes=held_out_cases,
        notes=(
            "X[M,4096] multiplied by W[11008,4096] transposed without bias. "
            "Must include forward Y plus backward dX and dW."
        ),
    )


FROZEN_SUITES: Mapping[str, SuiteDefinition] = MappingProxyType(
    {
        "A01": _build_a01_suite(),
        "M01": _build_m01_suite(),
        "M02": _build_m02_suite(),
    }
)


def get_suite(race_id: str) -> SuiteDefinition:
    """Return the immutable suite definition for ``race_id`` or raise KeyError."""
    if not isinstance(race_id, str) or race_id not in FROZEN_SUITES:
        raise KeyError(f"Unknown or unfrozen benchmark suite race_id: {race_id!r}")
    return FROZEN_SUITES[race_id]


def list_suite_ids() -> tuple[str, ...]:
    """Return all registered frozen pilot race IDs."""
    return tuple(FROZEN_SUITES.keys())
