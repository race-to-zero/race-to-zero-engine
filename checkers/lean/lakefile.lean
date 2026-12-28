-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

import Lake
open Lake DSL

package «race-to-zero» where
  -- Pure core Lean 4.14.0; zero external dependencies.

@[default_target]
lean_lib «RaceToZero» where
  roots := #[
    `RaceToZero,
    `RaceToZero.N03,
    `RaceToZero.A01Tutorial,
    `RaceToZero.M03,
    `RaceToZero.A01Training,
    `RaceToZero.AxiomCheck
  ]
