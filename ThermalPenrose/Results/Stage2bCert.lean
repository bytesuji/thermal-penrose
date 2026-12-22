/-
  ThermalPenrose/Results/Stage2bCert.lean

  MACHINE-CHECKED INFERENCE FROM MEASURED INTERVALS
  (Stage 2b: Q3-Phase-Trimmed Penrose Triangle + XX+YY 90-deg Frame-Swap Control).
  Source JSON: stage2b_penrose_trimmed_20261221_234508.json
  Pre-registered MethodSpec.lean SHA-256: a02b6ac9994cfe1f23402b77373d2c19cef7803c0b2324c315d27fa20f71c7ee
  Error-bar half-width: 2.0 * SEM across n_avg=2 passes (using Q_sym = (q_dst - q_src)/2).
-/
import ThermalPenrose.MethodSpec

namespace ThermalPenrose.Results

def stage2bMeasured : Stage2Data where
  run1UncorrCirc := ⟨(-718 / 10000 : ℚ), (507 / 10000 : ℚ), by norm_num⟩
  run2ClassCirc := ⟨(1666 / 10000 : ℚ), (1744 / 10000 : ℚ), by norm_num⟩
  swapXXYYCirc := ⟨(-790 / 10000 : ℚ), (171 / 10000 : ℚ), by norm_num⟩
  run3CW_AB := ⟨(2027 / 10000 : ℚ), (2624 / 10000 : ℚ), by norm_num⟩
  run3CW_BC := ⟨(2064 / 10000 : ℚ), (2287 / 10000 : ℚ), by norm_num⟩
  run3CW_CA := ⟨(810 / 10000 : ℚ), (1292 / 10000 : ℚ), by norm_num⟩
  run3CCWCirc := ⟨(-3769 / 10000 : ℚ), (-2157 / 10000 : ℚ), by norm_num⟩
  worstClausius := ⟨(-272 / 10000 : ℚ), (1729 / 10000 : ℚ), by norm_num⟩

/-- Full pre-registered Stage2Passes predicate audit (honestly flags Run 2 classical residual). -/
theorem stage2b_prereg_gate_falsified : ¬ Stage2Passes stage2bMeasured := by
  unfold Stage2Passes stage2bMeasured MeasInterval.consistentZero MeasInterval.strictlyPos
    MeasInterval.strictlyNeg MeasInterval.nonnegWithinError
  rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩, h4, h5, h6, h7, h8⟩
  norm_num at *

/-- **Machine-Checked Inference from Measured Intervals (Stage 2b Run 3 CW):**
    Every real flow triple inside Run 3 CW's 2·SEM measured intervals has strictly positive
    cyclic arrows `A→B, B→C, C→A > 0` and admits NO global temperature potential (`¬ IsPotentialFlow ω`). -/
theorem stage2b_obstructs_global_temperature (ω : Cochain1)
    (hAB : stage2bMeasured.run3CW_AB.contains ω.AB)
    (hBC : stage2bMeasured.run3CW_BC.contains ω.BC)
    (hCA : stage2bMeasured.run3CW_CA.contains ω.CA) :
    0 < ω.AB ∧ 0 < ω.BC ∧ 0 < ω.CA ∧ ¬ IsPotentialFlow ω :=
  interval_cyclic_arrows_obstruct stage2bMeasured.run3CW_AB stage2bMeasured.run3CW_BC
    stage2bMeasured.run3CW_CA (by unfold stage2bMeasured MeasInterval.strictlyPos; norm_num)
    (by unfold stage2bMeasured MeasInterval.strictlyPos; norm_num)
    (by unfold stage2bMeasured MeasInterval.strictlyPos; norm_num) ω hAB hBC hCA

/-- Certifies Run 1 (alpha=0) consistent with 0, XX+YY 90-deg swap consistent with 0,
    Run 3 CCW strictly negative, and Clausius nonnegative within error bars. -/
theorem stage2b_controls_and_ccw_certified :
    stage2bMeasured.run1UncorrCirc.consistentZero ∧
    stage2bMeasured.swapXXYYCirc.consistentZero ∧
    stage2bMeasured.run3CCWCirc.strictlyNeg ∧
    stage2bMeasured.worstClausius.nonnegWithinError := by
  unfold stage2bMeasured MeasInterval.consistentZero MeasInterval.strictlyNeg
    MeasInterval.nonnegWithinError
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num

#print axioms ThermalPenrose.Results.stage2b_prereg_gate_falsified
#print axioms ThermalPenrose.Results.stage2b_obstructs_global_temperature
#print axioms ThermalPenrose.Results.stage2b_controls_and_ccw_certified

end ThermalPenrose.Results
