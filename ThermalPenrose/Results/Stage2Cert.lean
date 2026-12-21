/-
  ThermalPenrose/Results/Stage2Cert.lean

  MACHINE-CHECKED INFERENCE FROM MEASURED INTERVALS (Stage 2: H¹ Obstruction + Classical & XX+YY Controls).
  Source JSON: stage2_penrose_20261221_224842.json
  Error-bar half-width: 2.0 * SEM.

  Honesty note: Lean certifies that the verdict follows deductively from the measured rational
  intervals below; Python/hardware produced those measured intervals.
-/
import ThermalPenrose.MethodSpec

namespace ThermalPenrose.Results

def stage2Measured : Stage2Data where
  run1UncorrCirc := ⟨(-2367 / 10000 : ℚ), (-933 / 10000 : ℚ), by norm_num⟩
  run2ClassCirc := ⟨(819 / 10000 : ℚ), (2096 / 10000 : ℚ), by norm_num⟩
  swapXXYYCirc := ⟨(-1929 / 10000 : ℚ), (-1539 / 10000 : ℚ), by norm_num⟩
  run3CW_AB := ⟨(-4 / 10000 : ℚ), (2987 / 10000 : ℚ), by norm_num⟩
  run3CW_BC := ⟨(-338 / 10000 : ℚ), (870 / 10000 : ℚ), by norm_num⟩
  run3CW_CA := ⟨(-3079 / 10000 : ℚ), (-1428 / 10000 : ℚ), by norm_num⟩
  run3CCWCirc := ⟨(-1344 / 10000 : ℚ), (-109 / 10000 : ℚ), by norm_num⟩
  worstClausius := ⟨(-272 / 10000 : ℚ), (1729 / 10000 : ℚ), by norm_num⟩

theorem stage2_certified_falsified : ¬ Stage2Passes stage2Measured := by
  unfold Stage2Passes stage2Measured MeasInterval.consistentZero MeasInterval.strictlyPos
    MeasInterval.strictlyNeg MeasInterval.nonnegWithinError
  rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩, h4, h5, h6, h7, h8⟩
  norm_num at *

#print axioms ThermalPenrose.Results.stage2_certified_falsified

end ThermalPenrose.Results
