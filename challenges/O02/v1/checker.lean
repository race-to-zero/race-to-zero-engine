-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

import RaceToZero.O02TopK

namespace RaceToZero.Challenges.O02V1
theorem soundness := @RaceToZero.O02TopK.checkO02Case_sound
theorem baseline_1 := RaceToZero.O02TopK.o02_v1_case1_baseline
theorem baseline_2 := RaceToZero.O02TopK.o02_v1_case2_baseline
theorem baseline_3 := RaceToZero.O02TopK.o02_v1_case3_baseline
theorem improved_1 := RaceToZero.O02TopK.o02_v1_case1_improved
theorem improved_2 := RaceToZero.O02TopK.o02_v1_case2_improved
theorem improved_3 := RaceToZero.O02TopK.o02_v1_case3_improved
end RaceToZero.Challenges.O02V1
