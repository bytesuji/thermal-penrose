/-
  ThermalPenrose/Results/Stage3Cert.lean

  MACHINE-CHECKED INFERENCE FROM MEASURED INTERVALS (Stage 3: Run 5 Sequential Relay + Ledger).
  Source JSON: stage3_relay_20261221_231637.json
  Error-bar half-width: 2.0 * SEM.
-/
import ThermalPenrose.MethodSpec

namespace ThermalPenrose.Results

def stage3Measured : Stage3Data where
  null1Edge_cBC := ⟨(-482 / 10000 : ℚ), (-276 / 10000 : ℚ), by norm_num⟩
  hop1_QAB := ⟨(410 / 10000 : ℚ), (681 / 10000 : ℚ), by norm_num⟩
  hop2_QBC := ⟨(1467 / 10000 : ℚ), (2444 / 10000 : ℚ), by norm_num⟩
  hop3_QCA := ⟨(1653 / 10000 : ℚ), (3079 / 10000 : ℚ), by norm_num⟩
  cAB_recharged := ⟨(1873 / 10000 : ℚ), (2335 / 10000 : ℚ), by norm_num⟩
  totalClausius := ⟨(5099 / 10000 : ℚ), (5703 / 10000 : ℚ), by norm_num⟩

theorem stage3_certified_falsified : ¬ Stage3Passes stage3Measured := by
  unfold Stage3Passes stage3Measured MeasInterval.consistentZero MeasInterval.strictlyPos
    MeasInterval.nonnegWithinError
  rintro ⟨⟨h1a, h1b⟩, h2, h3, h4, h5, h6⟩
  norm_num at *

#print axioms ThermalPenrose.Results.stage3_certified_falsified

end ThermalPenrose.Results
