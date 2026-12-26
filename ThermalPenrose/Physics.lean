/-
  ThermalPenrose/Physics.lean

  Exact 2D {|01⟩, |10⟩} ZQC-Block Exchange Laws, Diagonal/Classical No-Go Theorem,
  90° Frame-Swap Control (XX + YY), and Physical B0-Crush Factorization `[H₀, F_z] = 0`.

  Triaged cleanly to the exact 2D {|01⟩, |10⟩} block (where `XY - YX` is an exact Y-rotation
  and `XX + YY` is an exact X-rotation) plus explicit matrix commutator verification of
  isotropic strong-coupling B0-crush factorization.
-/
import ThermalPenrose.Obstruction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

namespace ThermalPenrose

noncomputable section

open Real

/-- Reduced 2-spin state restricted to the energy-conserving `{|01⟩, |10⟩}` zero-quantum block:
    - `p01 = ⟨01|ρ|01⟩`, `p10 = ⟨10|ρ|10⟩` (notice `⟨Z_j⟩ - ⟨Z_i⟩ = 2 (p10 - p01)`)
    - `c = ⟨01|ρ|10⟩ ∈ ℂ` (homonuclear ZQC coherence, `⟨10|ρ|01⟩ = star c`). -/
structure ZQCBlock where
  p01 : ℝ
  p10 : ℝ
  c : ℂ

/-- A ZQC block is diagonal in the energy basis (uncorrelated or purely classically correlated,
    zero discord) iff its off-diagonal ZQC coherence vanishes. -/
def ZQCBlock.IsEnergyDiagonal (ρ : ZQCBlock) : Prop :=
  ρ.c = 0

/-- Exact evolved `|01⟩` population after partial-SWAP exchange `U_XY(Θ) = exp(-i (Θ/4)(X_i Y_j - Y_i X_j))`.
    On `{|01⟩, |10⟩}`, `U_XY(Θ) = [[cos(Θ/2), -sin(Θ/2)], [sin(Θ/2), cos(Θ/2)]]`, so
    `p01'(Θ) = cos²(Θ/2) p01 + sin²(Θ/2) p10 - 2 cos(Θ/2) sin(Θ/2) Re(c)`. -/
def evolvedP01_XY (ρ : ZQCBlock) (Θ : ℝ) : ℝ :=
  Real.cos (Θ / 2) ^ 2 * ρ.p01 + Real.sin (Θ / 2) ^ 2 * ρ.p10 +
    2 * Real.cos (Θ / 2) * Real.sin (Θ / 2) * ρ.c.re

/-- Exact evolved `|10⟩` population after `U_XY(Θ)` (conserves `p01 + p10`!). -/
def evolvedP10_XY (ρ : ZQCBlock) (Θ : ℝ) : ℝ :=
  Real.sin (Θ / 2) ^ 2 * ρ.p01 + Real.cos (Θ / 2) ^ 2 * ρ.p10 -
    2 * Real.cos (Θ / 2) * Real.sin (Θ / 2) * ρ.c.re

/-- Heat flowing from spin `i` to spin `j` under `U_XY(Θ)`:
    `Q_{i→j}(Θ) = ΔE_j = p01'(Θ) - p01 = -(p10'(Θ) - p10)` (in `hν₀ = 1` units). -/
def heatFlow_XY (ρ : ZQCBlock) (Θ : ℝ) : ℝ :=
  evolvedP01_XY ρ Θ - ρ.p01

/-- **Energy Conservation (`Q_i + Q_j = 0`) on the Exchange Block:**
    `U_XY(Θ)` strictly conserves `p01 + p10`, so all energy change is pure heat (`W = 0`). -/
theorem exchange_XY_conserves_energy (ρ : ZQCBlock) (Θ : ℝ) :
    evolvedP01_XY ρ Θ + evolvedP10_XY ρ Θ = ρ.p01 + ρ.p10 := by
  unfold evolvedP01_XY evolvedP10_XY
  have h1 : Real.cos (Θ / 2) ^ 2 + Real.sin (Θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (Θ / 2)
  linear_combination (ρ.p01 + ρ.p10) * h1

/-- **Closed-Form Heat-Flow Theorem under `XY - YX`:**
    `Q_{i→j}(Θ) = ½ (1 - cos Θ) (p10 - p01) + Re(c) sin Θ`.
    (Since `p10 - p01 = ½ (p_j - p_i)`, this equals `¼ (1 - cos Θ)(p_j - p_i) + Re(c) sin Θ`.) -/
theorem heatFlow_XY_closed_form (ρ : ZQCBlock) (Θ : ℝ) :
    heatFlow_XY ρ Θ = (1 / 2) * (1 - Real.cos Θ) * (ρ.p10 - ρ.p01) + ρ.c.re * Real.sin Θ := by
  unfold heatFlow_XY evolvedP01_XY
  have hsin : Real.sin Θ = 2 * Real.sin (Θ / 2) * Real.cos (Θ / 2) := by
    have := Real.sin_two_mul (Θ / 2)
    have h2 : 2 * (Θ / 2) = Θ := by ring
    rw [h2] at this
    exact this
  have hcos : Real.cos Θ = 1 - 2 * Real.sin (Θ / 2) ^ 2 := by
    have := Real.cos_two_mul' (Θ / 2)
    have h2 : 2 * (Θ / 2) = Θ := by ring
    rw [h2] at this
    have hpy := Real.cos_sq_add_sin_sq (Θ / 2)
    linarith
  have hpy : Real.cos (Θ / 2) ^ 2 = 1 - Real.sin (Θ / 2) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq (Θ / 2)]
  rw [hsin, hcos, hpy]
  ring

/-! ### 90° Frame-Swap Control (`XX + YY`) -/

/-- Exact evolved `|01⟩` population under the 90° frame-swapped generator `H_swap ∝ (X_i X_j + Y_i Y_j)`.
    On `{|01⟩, |10⟩}`, `U_XX(Θ) = [[cos(Θ/2), -i sin(Θ/2)], [-i sin(Θ/2), cos(Θ/2)]]`, which
    couples ONLY to `Im(c)` instead of `Re(c)`. -/
def evolvedP01_XX (ρ : ZQCBlock) (Θ : ℝ) : ℝ :=
  Real.cos (Θ / 2) ^ 2 * ρ.p01 + Real.sin (Θ / 2) ^ 2 * ρ.p10 +
    2 * Real.cos (Θ / 2) * Real.sin (Θ / 2) * ρ.c.im

/-- Heat flowing from `i` to `j` under the 90° frame-swap control `XX + YY`. -/
def heatFlow_XX (ρ : ZQCBlock) (Θ : ℝ) : ℝ :=
  evolvedP01_XX ρ Θ - ρ.p01

/-- **Closed-Form Heat-Flow Theorem under `XX + YY` (Frame-Swap Control):**
    `Q_{i→j}^{XX+YY}(Θ) = ½ (1 - cos Θ)(p10 - p01) + Im(c) sin Θ`. -/
theorem heatFlow_XX_closed_form (ρ : ZQCBlock) (Θ : ℝ) :
    heatFlow_XX ρ Θ = (1 / 2) * (1 - Real.cos Θ) * (ρ.p10 - ρ.p01) + ρ.c.im * Real.sin Θ := by
  unfold heatFlow_XX evolvedP01_XX
  have hsin : Real.sin Θ = 2 * Real.sin (Θ / 2) * Real.cos (Θ / 2) := by
    have := Real.sin_two_mul (Θ / 2)
    have h2 : 2 * (Θ / 2) = Θ := by ring
    rw [h2] at this
    exact this
  have hcos : Real.cos Θ = 1 - 2 * Real.sin (Θ / 2) ^ 2 := by
    have := Real.cos_two_mul' (Θ / 2)
    have h2 : 2 * (Θ / 2) = Θ := by ring
    rw [h2] at this
    have hpy := Real.cos_sq_add_sin_sq (Θ / 2)
    linarith
  have hpy : Real.cos (Θ / 2) ^ 2 = 1 - Real.sin (Θ / 2) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq (Θ / 2)]
  rw [hsin, hcos, hpy]
  ring

/-! ### Triangle Circulation Theorems: Diagonal/Classical No-Go & Frame-Swap Collapse -/

/-- A 3-spin triangle reduced to its three marginal Z-polarizations `(pA, pB, pC)` and
    three edge ZQC coherences `(cAB, cBC, cCA)` (valid for arbitrary classical ZZ/ZZZ terms!). -/
structure TriangleData where
  pA : ℝ
  pB : ℝ
  pC : ℝ
  cAB : ℂ
  cBC : ℂ
  cCA : ℂ

/-- Heat-flow 1-cochain `ω_{XY}(Θ)` across all three edges of K₃ under `XY - YX`. -/
def triangleFlows_XY (T : TriangleData) (Θ : ℝ) : Cochain1 where
  AB := (1 / 4) * (1 - Real.cos Θ) * (T.pB - T.pA) + T.cAB.re * Real.sin Θ
  BC := (1 / 4) * (1 - Real.cos Θ) * (T.pC - T.pB) + T.cBC.re * Real.sin Θ
  CA := (1 / 4) * (1 - Real.cos Θ) * (T.pA - T.pC) + T.cCA.re * Real.sin Θ

/-- Heat-flow 1-cochain `ω_{XX}(Θ)` across all three edges under the 90° frame-swap control `XX + YY`. -/
def triangleFlows_XX (T : TriangleData) (Θ : ℝ) : Cochain1 where
  AB := (1 / 4) * (1 - Real.cos Θ) * (T.pB - T.pA) + T.cAB.im * Real.sin Θ
  BC := (1 / 4) * (1 - Real.cos Θ) * (T.pC - T.pB) + T.cBC.im * Real.sin Θ
  CA := (1 / 4) * (1 - Real.cos Θ) * (T.pA - T.pC) + T.cCA.im * Real.sin Θ

/-- **Exact Triangle Circulation Formula:**
    The marginal polarizations `(pA, pB, pC)` telescope identically to zero for ANY temperatures,
    leaving `C_Δ(Θ) = (Re c_AB + Re c_BC + Re c_CA) sin Θ`. -/
theorem triangle_circulation_XY (T : TriangleData) (Θ : ℝ) :
    circulation (triangleFlows_XY T Θ) = (T.cAB.re + T.cBC.re + T.cCA.re) * Real.sin Θ := by
  unfold circulation triangleFlows_XY
  ring

/-- **Core Classical / Energy-Diagonal No-Go Theorem (Run 1 & Run 2 Foundation):**
    For EVERY energy-diagonal 3-spin state (`cAB = cBC = cCA = 0`), regardless of how strong
    its classical `ZZ`/`ZZZ` correlations or temperature differences are, the circulation
    `C_Δ(Θ)` vanishes identically and the heat flows admit a global temperature potential. -/
theorem diagonal_state_no_obstruction (T : TriangleData) (Θ : ℝ)
    (hAB : T.cAB = 0) (hBC : T.cBC = 0) (hCA : T.cCA = 0) :
    circulation (triangleFlows_XY T Θ) = 0 ∧ IsPotentialFlow (triangleFlows_XY T Θ) := by
  have hcirc : circulation (triangleFlows_XY T Θ) = 0 := by
    rw [triangle_circulation_XY, hAB, hBC, hCA]
    simp
  exact ⟨hcirc, (isPotentialFlow_iff_circulation_zero _).mpr hcirc⟩

/-- **90° Frame-Swap Control Theorem (`XX + YY` Collapse):**
    On the *same* correlated state with real ZQC coherences (`c_ij.im = 0`), swapping each edge
    from `XY - YX` to `XX + YY` collapses `C_Δ` identically to zero (ruling out readout/calibration
    artifacts summing around the loop). -/
theorem frame_swap_XX_collapses_circulation (T : TriangleData) (Θ : ℝ)
    (hAB : T.cAB.im = 0) (hBC : T.cBC.im = 0) (hCA : T.cCA.im = 0) :
    circulation (triangleFlows_XX T Θ) = 0 ∧ IsPotentialFlow (triangleFlows_XX T Θ) := by
  have hcirc : circulation (triangleFlows_XX T Θ) = 0 := by
    unfold circulation triangleFlows_XX
    rw [hAB, hBC, hCA]
    ring
  exact ⟨hcirc, (isPotentialFlow_iff_circulation_zero _).mpr hcirc⟩

/-! ### Unequal-Angle Robustness: Diagonal & Frame-Swapped States Are Always Conductance-Potentials -/

/-- Heat-flow 1-cochain under `XY - YX` allowing **unequal** effective swap angles `(Θ_AB, Θ_BC, Θ_CA)`
    (e.g. weaker `|J_13| = 51 Hz` vs `|J_12| = 129 Hz`). -/
def triangleFlows_XY_unequal (T : TriangleData) (Θ_AB Θ_BC Θ_CA : ℝ) : Cochain1 where
  AB := (1 / 4) * (1 - Real.cos Θ_AB) * (T.pB - T.pA) + T.cAB.re * Real.sin Θ_AB
  BC := (1 / 4) * (1 - Real.cos Θ_BC) * (T.pC - T.pB) + T.cBC.re * Real.sin Θ_BC
  CA := (1 / 4) * (1 - Real.cos Θ_CA) * (T.pA - T.pC) + T.cCA.re * Real.sin Θ_CA

/-- Heat-flow 1-cochain under `XX + YY` allowing unequal effective swap angles `(Θ_AB, Θ_BC, Θ_CA)`. -/
def triangleFlows_XX_unequal (T : TriangleData) (Θ_AB Θ_BC Θ_CA : ℝ) : Cochain1 where
  AB := (1 / 4) * (1 - Real.cos Θ_AB) * (T.pB - T.pA) + T.cAB.im * Real.sin Θ_AB
  BC := (1 / 4) * (1 - Real.cos Θ_BC) * (T.pC - T.pB) + T.cBC.im * Real.sin Θ_BC
  CA := (1 / 4) * (1 - Real.cos Θ_CA) * (T.pA - T.pC) + T.cCA.im * Real.sin Θ_CA

/-- **Robust Classical/Diagonal No-Go Under Unequal Exchange Angles:**
    Even when `Θ_AB ≠ Θ_BC ≠ Θ_CA` (so raw `C_Δ` need NOT vanish!), EVERY energy-diagonal
    3-spin state (`c_AB = c_BC = c_CA = 0`, arbitrary classical `ZZ/ZZZ` correlations!)
    admits a conductance-weighted global potential (`Φ = (pA, pB, pC)`, `g_e = ¼(1 - cos Θ_e) > 0`),
    and therefore can NEVER exhibit cyclic heat signs (`A→B, B→C, C→A > 0` or all `< 0`). -/
theorem diagonal_state_conductance_potential_unequal (T : TriangleData) (Θ_AB Θ_BC Θ_CA : ℝ)
    (hAB : T.cAB = 0) (hBC : T.cBC = 0) (hCA : T.cCA = 0)
    (h1 : Real.cos Θ_AB < 1) (h2 : Real.cos Θ_BC < 1) (h3 : Real.cos Θ_CA < 1) :
    IsConductancePotentialFlow (triangleFlows_XY_unequal T Θ_AB Θ_BC Θ_CA) := by
  refine ⟨⟨T.pA, T.pB, T.pC⟩,
    (1 / 4) * (1 - Real.cos Θ_AB), (1 / 4) * (1 - Real.cos Θ_BC), (1 / 4) * (1 - Real.cos Θ_CA),
    by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · unfold triangleFlows_XY_unequal; rw [hAB]; simp
  · unfold triangleFlows_XY_unequal; rw [hBC]; simp
  · unfold triangleFlows_XY_unequal; rw [hCA]; simp

/-- Corollary: NO energy-diagonal / classically correlated state can produce cyclic heat arrows,
    regardless of unequal couplings or swap angles `Θ_AB, Θ_BC, Θ_CA`. -/
theorem diagonal_state_never_cyclic_unequal (T : TriangleData) (Θ_AB Θ_BC Θ_CA : ℝ)
    (hAB : T.cAB = 0) (hBC : T.cBC = 0) (hCA : T.cCA = 0)
    (h1 : Real.cos Θ_AB < 1) (h2 : Real.cos Θ_BC < 1) (h3 : Real.cos Θ_CA < 1) :
    let ω := triangleFlows_XY_unequal T Θ_AB Θ_BC Θ_CA
    ¬ (0 < ω.AB ∧ 0 < ω.BC ∧ 0 < ω.CA) ∧ ¬ (ω.AB < 0 ∧ ω.BC < 0 ∧ ω.CA < 0) := by
  have hpot := diagonal_state_conductance_potential_unequal T Θ_AB Θ_BC Θ_CA hAB hBC hCA h1 h2 h3
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, c⟩
    exact cyclic_signs_refute_conductance_potential _ a b c hpot
  · rintro ⟨a, b, c⟩
    exact anticyclic_signs_refute_conductance_potential _ a b c hpot

/-- Corollary: Under the 90° `XX + YY` frame swap on real ZQCs (`c_ij.im = 0`), cyclic arrows
    are impossible even with unequal exchange angles `Θ_AB, Θ_BC, Θ_CA`. -/
theorem frame_swap_XX_never_cyclic_unequal (T : TriangleData) (Θ_AB Θ_BC Θ_CA : ℝ)
    (hAB : T.cAB.im = 0) (hBC : T.cBC.im = 0) (hCA : T.cCA.im = 0)
    (h1 : Real.cos Θ_AB < 1) (h2 : Real.cos Θ_BC < 1) (h3 : Real.cos Θ_CA < 1) :
    IsConductancePotentialFlow (triangleFlows_XX_unequal T Θ_AB Θ_BC Θ_CA) := by
  refine ⟨⟨T.pA, T.pB, T.pC⟩,
    (1 / 4) * (1 - Real.cos Θ_AB), (1 / 4) * (1 - Real.cos Θ_BC), (1 / 4) * (1 - Real.cos Θ_CA),
    by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · unfold triangleFlows_XX_unequal; rw [hAB]; ring
  · unfold triangleFlows_XX_unequal; rw [hBC]; ring
  · unfold triangleFlows_XX_unequal; rw [hCA]; ring

/-! ### Method Proof: Physical `B0`-Crush Factorization (`[H₀, F_z] = 0`) -/

/-- Matrix commutator `[A, B] = A B - B A`. -/
def commutator {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  A * B - B * A

/-- Exact 4×4 diagonal `F_z = I_z1 + I_z2` matrix on two spins (`diag(1, 0, 0, -1)`). -/
def Fz2 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![1, 0, 0, -1]

/-- Exact 4×4 isotropic strong-coupling Hamiltonian `H₀ = ω₁ I_z1 + ω₂ I_z2 + J (I₁ · I₂)`
    in the computational basis `{|00⟩, |01⟩, |10⟩, |11⟩}`. -/
def H0_isotropic2 (ω1 ω2 J : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(ω1 + ω2) / 2 + J / 4, 0, 0, 0;
     0, (ω1 - ω2) / 2 - J / 4, J / 2, 0;
     0, J / 2, (ω2 - ω1) / 2 - J / 4, 0;
     0, 0, 0, -(ω1 + ω2) / 2 + J / 4]

/-- **Physical B₀-Crush Factorization Lemma (`[H₀, F_z] = 0`):**
    Even with exact strong-coupling isotropic `J(I₁ · I₂)` (`|J₁₂| = 128.9 Hz`),
    `H₀` commutes identically with total Zeeman `F_z`.
    Consequently `exp(-i (H₀ + 2π Δf F_z) T) = exp(-i 2π Δf T F_z) exp(-i H₀ T)`,
    justifying exact `exp(+i H₀ T_crush)` pre-compensation across the static `B₀(r)` crush! -/
theorem commutator_H0_Fz_eq_zero (ω1 ω2 J : ℂ) :
    commutator (H0_isotropic2 ω1 ω2 J) Fz2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [commutator, H0_isotropic2, Fz2, Matrix.diagonal_mul, Matrix.vecMul_diagonal]; try ring)

end

end ThermalPenrose
