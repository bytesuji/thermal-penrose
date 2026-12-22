/-
  ThermalPenrose/Results/Stage2cCert.lean

  MACHINE-CHECKED INFERENCE FROM MEASURED 95% STUDENT-t INTERVALS
  (Stage 2c: Frozen-Parameter Independent Replication, n=8, df=7, t_95=2.36462).
  Source JSON: stage2c_frozen_n8_20261222_001136.json
  Pre-registration lock: commit 299c70b10bd789c1f02cc62abd473d89906cf0be
  MethodSpec.lean SHA-256: f3d9fcf3d641b13bf54c1ffc49b0c053c3e68edc8106a8382c70ea12abc2f3c2

  Honesty note: Lean proves these conclusions follow deductively from the measured rational
  95% Student-t intervals below; Python/hardware produced the intervals. Raw Q_src, Q_dst,
  and per-edge pulse work W = Q_src + Q_dst are all exposed directly (no Q_sym masking).
-/
import ThermalPenrose.MethodSpec

namespace ThermalPenrose.Results

def stage2cMeasured : Stage2cData where
  nRepeats := 8
  cw_AB_src := ⟨(-3972 / 10000 : ℚ), (-3280 / 10000 : ℚ), by norm_num⟩
  cw_AB_dst := ⟨(1665 / 10000 : ℚ), (2040 / 10000 : ℚ), by norm_num⟩
  cw_AB_work := ⟨(-2150 / 10000 : ℚ), (-1396 / 10000 : ℚ), by norm_num⟩
  cw_BC_src := ⟨(-2193 / 10000 : ℚ), (-1604 / 10000 : ℚ), by norm_num⟩
  cw_BC_dst := ⟨(1872 / 10000 : ℚ), (2681 / 10000 : ℚ), by norm_num⟩
  cw_BC_work := ⟨(-229 / 10000 : ℚ), (985 / 10000 : ℚ), by norm_num⟩
  cw_CA_src := ⟨(-837 / 10000 : ℚ), (278 / 10000 : ℚ), by norm_num⟩
  cw_CA_dst := ⟨(1253 / 10000 : ℚ), (1907 / 10000 : ℚ), by norm_num⟩
  cw_CA_work := ⟨(774 / 10000 : ℚ), (1827 / 10000 : ℚ), by norm_num⟩
  run1_CA_dst := ⟨(-1278 / 10000 : ℚ), (-382 / 10000 : ℚ), by norm_num⟩
  run2_CA_dst := ⟨(-1548 / 10000 : ℚ), (-823 / 10000 : ℚ), by norm_num⟩
  swap_AB_dst := ⟨(-945 / 10000 : ℚ), (-476 / 10000 : ℚ), by norm_num⟩
  swap_BC_dst := ⟨(-884 / 10000 : ℚ), (203 / 10000 : ℚ), by norm_num⟩

theorem stage2c_cyclic_signs_falsified : ¬ Stage2cCyclicSignsPass stage2cMeasured := by
  unfold Stage2cCyclicSignsPass stage2cMeasured MeasInterval.strictlyPos MeasInterval.strictlyNeg
  rintro ⟨hn, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  norm_num at *

/-- Destination-heating cyclic obstruction (holds even if one source spin had small Q_src). -/
theorem stage2c_dst_cyclic_refutes_conductance_potential (ω_dst : Cochain1)
    (hAB : stage2cMeasured.cw_AB_dst.contains ω_dst.AB)
    (hBC : stage2cMeasured.cw_BC_dst.contains ω_dst.BC)
    (hCA : stage2cMeasured.cw_CA_dst.contains ω_dst.CA) :
    0 < ω_dst.AB ∧ 0 < ω_dst.BC ∧ 0 < ω_dst.CA ∧ ¬ IsConductancePotentialFlow ω_dst :=
  interval_cyclic_signs_refute_conductance_potential stage2cMeasured.cw_AB_dst
    stage2cMeasured.cw_BC_dst stage2cMeasured.cw_CA_dst
    (by unfold stage2cMeasured MeasInterval.strictlyPos; norm_num)
    (by unfold stage2cMeasured MeasInterval.strictlyPos; norm_num)
    (by unfold stage2cMeasured MeasInterval.strictlyPos; norm_num) ω_dst hAB hBC hCA

/-- Explicit pulse-work audit: certifies that per-edge exchange work |Q_src + Q_dst| exceeds ±0.08. -/
theorem stage2c_energy_conserved_falsified : ¬ Stage2cEnergyConserved stage2cMeasured := by
  unfold Stage2cEnergyConserved stage2cMeasured MeasInterval.absBoundedBy
  rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩⟩
  norm_num at *

theorem stage2c_full_certified_falsified : ¬ Stage2cFullPasses stage2cMeasured :=
  fun ⟨hs, _⟩ => stage2c_cyclic_signs_falsified hs

#print axioms ThermalPenrose.Results.stage2c_cyclic_signs_falsified
#print axioms ThermalPenrose.Results.stage2c_dst_cyclic_refutes_conductance_potential
#print axioms ThermalPenrose.Results.stage2c_energy_conserved_falsified
#print axioms ThermalPenrose.Results.stage2c_full_certified_falsified

end ThermalPenrose.Results
