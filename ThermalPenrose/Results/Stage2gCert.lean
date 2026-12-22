/-
  ThermalPenrose/Results/Stage2gCert.lean

  MACHINE-CHECKED INFERENCE FROM MEASURED 95% STUDENT-t INTERVALS
  (Stage 2g: Crush-free 8 ms 3-temp prep + zero-work 8.0 ms 12° Stage 2e pulses, n=8, df=7).
  Source JSON: stage2g_hybrid_n8_20261222_191403.json
  Scope: Effective-state NMR benchmark with full T2=400 ms relaxation + control infidelity δ_c included.
-/
import ThermalPenrose.MethodSpec
import ThermalPenrose.ComarContextuality

namespace ThermalPenrose.Results

def stage2g_raw_Csym : MeasInterval := ⟨(1046 / 10000 : ℚ), (1924 / 10000 : ℚ), by norm_num⟩
def stage2g_sub_Csym : MeasInterval := ⟨(1046 / 10000 : ℚ), (1924 / 10000 : ℚ), by norm_num⟩
def stage2g_W_AB     : MeasInterval := ⟨(-672 / 10000 : ℚ), (219 / 10000 : ℚ), by norm_num⟩
def stage2g_W_BC     : MeasInterval := ⟨(-437 / 10000 : ℚ), (637 / 10000 : ℚ), by norm_num⟩
def stage2g_W_CA     : MeasInterval := ⟨(-1132 / 10000 : ℚ), (353 / 10000 : ℚ), by norm_num⟩

/-- Honest falsification: at least one raw work CI fails [-0.08, +0.08] or excludes 0. -/
theorem stage2g_work_gate_falsified :
    ¬ (stage2g_W_AB.absBoundedBy (800 / 10000) ∧ stage2g_W_AB.contains 0 ∧
       stage2g_W_BC.absBoundedBy (800 / 10000) ∧ stage2g_W_BC.contains 0 ∧
       stage2g_W_CA.absBoundedBy (800 / 10000) ∧ stage2g_W_CA.contains 0) := by
  unfold MeasInterval.absBoundedBy MeasInterval.contains stage2g_W_AB stage2g_W_BC stage2g_W_CA
  rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, ⟨h7, h8⟩, ⟨h9, h10⟩, ⟨h11, h12⟩⟩
  norm_num at *

/-- Raw Stage 2g's 95% CI clears B(T2=400ms) = 0.09278, but not B(400ms + δ_c). -/
theorem stage2g_clears_400ms_only (c : ℝ) (hc : stage2g_raw_Csym.contains c) :
    (928 : ℝ) / 10000 < c := by
  unfold MeasInterval.contains stage2g_raw_Csym at hc
  norm_num at hc ⊢
  linarith

#print axioms ThermalPenrose.Results.stage2g_work_gate_falsified
#print axioms ThermalPenrose.Results.stage2g_clears_400ms_only

end ThermalPenrose.Results
