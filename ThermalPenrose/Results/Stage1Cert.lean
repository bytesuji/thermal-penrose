/-
  ThermalPenrose/Results/Stage1Cert.lean

  MACHINE-CHECKED INFERENCE FROM MEASURED INTERVALS (Stage 1: 2x-Averaged Micadei Repeat).
  Source JSON: stage1_micadei_avg_20261221_222210.json
  Error-bar half-width: 2.0 * SEM (empirical across n_avg=2 passes).

  Honesty note: Lean certifies that the verdict `stage1_certified_falsified` follows deductively from the
  rational intervals below; the intervals themselves come from the Python hardware readout.
-/
import ThermalPenrose.MethodSpec

namespace ThermalPenrose.Results

def stage1Measured : Stage1Data where
  revPeakQA := ⟨(713 / 10000 : ℚ), (1139 / 10000 : ℚ), by norm_num⟩
  revPeakQB := ⟨(-2776 / 10000 : ℚ), (-1765 / 10000 : ℚ), by norm_num⟩
  revMinDI := ⟨(-2658 / 10000 : ℚ), (-2579 / 10000 : ℚ), by norm_num⟩
  alpha0PeakQA := ⟨(-3543 / 10000 : ℚ), (-1368 / 10000 : ℚ), by norm_num⟩
  enhPeakQA := ⟨(-2504 / 10000 : ℚ), (-2015 / 10000 : ℚ), by norm_num⟩
  worstClausius := ⟨(-2662 / 10000 : ℚ), (-1398 / 10000 : ℚ), by norm_num⟩
  worstQ3Leak := ⟨(-3200 / 10000 : ℚ), (685 / 10000 : ℚ), by norm_num⟩

theorem stage1_certified_falsified : ¬ Stage1Passes stage1Measured := by
  unfold Stage1Passes stage1Measured MeasInterval.strictlyPos MeasInterval.strictlyNeg
    MeasInterval.nonnegWithinError
  rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  norm_num at *

#print axioms ThermalPenrose.Results.stage1_certified_falsified

end ThermalPenrose.Results
