/-
  ThermalPenrose/Results/Stage2dCert.lean

  MACHINE-CHECKED INFERENCE FROM MEASURED 95% STUDENT-t INTERVALS
  (Stage 2d: Plain Broadband Lorentzian Zero-Work GRAPE, n=8, df=7, t_95=2.36462).
  Source JSON: stage2d_broadband_n8_20261222_012615.json
  Evaluated against UNCHANGED pre-registered `Stage2cFullPasses` (commit 299c70b, MethodSpec SHA-256: f3d9fcf3...).

  Honesty note: Lean proves these conclusions follow deductively from the measured rational
  95% Student-t intervals below; Python/hardware produced the intervals. Raw Q_src, Q_dst,
  and per-edge pulse work W = Q_src + Q_dst are all exposed directly.
-/
import ThermalPenrose.MethodSpec

namespace ThermalPenrose.Results

def stage2dMeasured : Stage2cData where
  nRepeats := 8
  cw_AB_src := ⟨(-2580 / 10000 : ℚ), (-2135 / 10000 : ℚ), by norm_num⟩
  cw_AB_dst := ⟨(1034 / 10000 : ℚ), (1544 / 10000 : ℚ), by norm_num⟩
  cw_AB_work := ⟨(-1471 / 10000 : ℚ), (-666 / 10000 : ℚ), by norm_num⟩
  cw_BC_src := ⟨(-1762 / 10000 : ℚ), (-1347 / 10000 : ℚ), by norm_num⟩
  cw_BC_dst := ⟨(1643 / 10000 : ℚ), (2811 / 10000 : ℚ), by norm_num⟩
  cw_BC_work := ⟨(168 / 10000 : ℚ), (1177 / 10000 : ℚ), by norm_num⟩
  cw_CA_src := ⟨(-1090 / 10000 : ℚ), (-427 / 10000 : ℚ), by norm_num⟩
  cw_CA_dst := ⟨(480 / 10000 : ℚ), (1325 / 10000 : ℚ), by norm_num⟩
  cw_CA_work := ⟨(-456 / 10000 : ℚ), (743 / 10000 : ℚ), by norm_num⟩
  run1_CA_dst := ⟨(-1385 / 10000 : ℚ), (-127 / 10000 : ℚ), by norm_num⟩
  run2_CA_dst := ⟨(-1472 / 10000 : ℚ), (-791 / 10000 : ℚ), by norm_num⟩
  swap_AB_dst := ⟨(-283 / 10000 : ℚ), (158 / 10000 : ℚ), by norm_num⟩
  swap_BC_dst := ⟨(-792 / 10000 : ℚ), (241 / 10000 : ℚ), by norm_num⟩

theorem stage2d_cyclic_signs_certified_pass : Stage2cCyclicSignsPass stage2dMeasured := by
  unfold Stage2cCyclicSignsPass stage2dMeasured MeasInterval.strictlyPos MeasInterval.strictlyNeg
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by rintro ⟨h1, _⟩; norm_num at h1⟩

/-- Headline deductive theorem: EVERY real flow triple inside Run 3 CW's 95% Student-t CI box
    (n=8, df=7) has cyclic signs on BOTH raw Q_src < 0 AND raw Q_dst > 0, and
    refutes ANY global temperature potential Φ with ANY positive conductances (g_AB, g_BC, g_CA) > 0! -/
theorem stage2d_refutes_conductance_potential (ω_dst : Cochain1)
    (hAB : stage2dMeasured.cw_AB_dst.contains ω_dst.AB)
    (hBC : stage2dMeasured.cw_BC_dst.contains ω_dst.BC)
    (hCA : stage2dMeasured.cw_CA_dst.contains ω_dst.CA) :
    0 < ω_dst.AB ∧ 0 < ω_dst.BC ∧ 0 < ω_dst.CA ∧ ¬ IsConductancePotentialFlow ω_dst :=
  stage2c_signs_refute_conductance_potential stage2dMeasured stage2d_cyclic_signs_certified_pass
    ω_dst hAB hBC hCA

/-- Dual deductive theorem on source-spin cooling (-Q_src > 0 on all 3 edges): EVERY real source-loss
    triple inside Run 3 CW's 95% Student-t CI box also refutes IsConductancePotentialFlow! -/
theorem stage2d_src_cooling_refutes_conductance_potential (ω_src : Cochain1)
    (hAB : stage2dMeasured.cw_AB_src.contains ω_src.AB)
    (hBC : stage2dMeasured.cw_BC_src.contains ω_src.BC)
    (hCA : stage2dMeasured.cw_CA_src.contains ω_src.CA) :
    ω_src.AB < 0 ∧ ω_src.BC < 0 ∧ ω_src.CA < 0 ∧ ¬ IsConductancePotentialFlow ω_src :=
  interval_anticyclic_signs_refute_conductance_potential stage2dMeasured.cw_AB_src
    stage2dMeasured.cw_BC_src stage2dMeasured.cw_CA_src
    (by unfold stage2dMeasured MeasInterval.strictlyNeg; norm_num)
    (by unfold stage2dMeasured MeasInterval.strictlyNeg; norm_num)
    (by unfold stage2dMeasured MeasInterval.strictlyNeg; norm_num) ω_src hAB hBC hCA

theorem stage2d_energy_conserved_falsified : ¬ Stage2cEnergyConserved stage2dMeasured := by
  unfold Stage2cEnergyConserved stage2dMeasured MeasInterval.absBoundedBy
  rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩⟩
  norm_num at *

theorem stage2d_full_certified_falsified : ¬ Stage2cFullPasses stage2dMeasured :=
  fun ⟨_, hw⟩ => stage2d_energy_conserved_falsified hw

#print axioms ThermalPenrose.Results.stage2d_cyclic_signs_certified_pass
#print axioms ThermalPenrose.Results.stage2d_refutes_conductance_potential
#print axioms ThermalPenrose.Results.stage2d_src_cooling_refutes_conductance_potential
#print axioms ThermalPenrose.Results.stage2d_energy_conserved_falsified
#print axioms ThermalPenrose.Results.stage2d_full_certified_falsified

end ThermalPenrose.Results
