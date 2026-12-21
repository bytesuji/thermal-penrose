/-
  ThermalPenrose/Results/Stage4Cert.lean

  MACHINE-CHECKED INFERENCE FROM MEASURED INTERVALS (Stage 4: Run 4 Chiral Bargmann Holonomy).
  Source JSON: stage4_holonomy_20261221_233030.json
  Error-bar half-width: 2.0 * SEM (1e-5 rational scale).
-/
import ThermalPenrose.MethodSpec

namespace ThermalPenrose.Results

def stage4Measured : Stage4Data where
  prodRef_ReB := ⟨(420 / 100000 : ℚ), (528 / 100000 : ℚ), by norm_num⟩
  prodRef_ImB := ⟨(-255 / 100000 : ℚ), (-190 / 100000 : ℚ), by norm_num⟩
  holonomy_ReB := ⟨(590 / 100000 : ℚ), (1062 / 100000 : ℚ), by norm_num⟩
  holonomy_ImB := ⟨(-562 / 100000 : ℚ), (-53 / 100000 : ℚ), by norm_num⟩

theorem stage4_certified_falsified : ¬ Stage4Passes stage4Measured := by
  unfold Stage4Passes stage4Measured MeasInterval.consistentZero MeasInterval.strictlyPos
    MeasInterval.strictlyNeg
  rintro ⟨h1, ⟨h2a, h2b⟩, h3 | h4 | h5⟩ <;> norm_num at *

#print axioms ThermalPenrose.Results.stage4_certified_falsified

end ThermalPenrose.Results
