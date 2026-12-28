-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

import RaceToZero.N03Competitive

namespace RaceToZero.Challenges.N03V2
theorem soundness := @RaceToZero.N03Competitive.checkCase_sound
theorem baseline_1 := RaceToZero.N03Competitive.n03_v2_case1_baseline
theorem baseline_2 := RaceToZero.N03Competitive.n03_v2_case2_baseline
theorem baseline_3 := RaceToZero.N03Competitive.n03_v2_case3_baseline
theorem improved_1 := RaceToZero.N03Competitive.n03_v2_case1_improved
theorem improved_2 := RaceToZero.N03Competitive.n03_v2_case2_improved
theorem improved_3 := RaceToZero.N03Competitive.n03_v2_case3_improved
end RaceToZero.Challenges.N03V2
