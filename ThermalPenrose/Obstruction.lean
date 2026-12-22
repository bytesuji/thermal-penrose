/-
  ThermalPenrose/Obstruction.lean

  Coherence-Driven H¹ Obstruction to a Global Temperature on K₃,
  Gauge Invariance of the Bargmann Loop Holonomy, and the 2:1 Quantum Frustration Bound.

  Terminology note:
  We explicitly call `C_Δ ≠ 0` a *coherence-driven H¹ obstruction to a global temperature*
  (non-existence of a global 0-cochain potential Φ whose coboundary reproduces all three
  pairwise heat flows), NOT Kochen–Specker contextuality.
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

namespace ThermalPenrose

/-- Oriented 0-cochain on K₃ = {A, B, C}: one scalar potential per spin (e.g. temperature proxy). -/
structure Cochain0 where
  A : ℝ
  B : ℝ
  C : ℝ

/-- Oriented 1-cochain on the directed cycle A → B → C → A of K₃: pairwise heat flows. -/
structure Cochain1 where
  AB : ℝ
  BC : ℝ
  CA : ℝ

/-- Discrete exterior derivative / coboundary `d : C⁰(K₃) → C¹(K₃)` with `(d Φ)(i → j) = Φ(j) - Φ(i)`. -/
def coboundary (Φ : Cochain0) : Cochain1 where
  AB := Φ.B - Φ.A
  BC := Φ.C - Φ.B
  CA := Φ.A - Φ.C

/-- Circulation functional `∮ : C¹(K₃) → ℝ`, the H¹(K₃, ℝ) cohomology class representative. -/
def circulation (ω : Cochain1) : ℝ :=
  ω.AB + ω.BC + ω.CA

/-- A heat-flow 1-cochain admits a global potential (effective temperature ordering) iff `ω ∈ im(d)`. -/
def IsPotentialFlow (ω : Cochain1) : Prop :=
  ∃ Φ : Cochain0, coboundary Φ = ω

/-- Every exact 1-coboundary has identically zero circulation (`∮ ∘ d = 0`). -/
theorem circulation_coboundary (Φ : Cochain0) :
    circulation (coboundary Φ) = 0 := by
  unfold circulation coboundary
  ring

/-- **Exactness Theorem on K₃ (`im(d) = ker(∮)`):**
    A pairwise heat-flow assignment `ω` arises as the gradient of a global temperature
    potential if and only if its loop circulation `C_Δ = Q_{A→B} + Q_{B→C} + Q_{C→A}` vanishes. -/
theorem isPotentialFlow_iff_circulation_zero (ω : Cochain1) :
    IsPotentialFlow ω ↔ circulation ω = 0 := by
  constructor
  · rintro ⟨Φ, rfl⟩
    exact circulation_coboundary Φ
  · intro h
    refine ⟨⟨0, ω.AB, ω.AB + ω.BC⟩, ?_⟩
    unfold circulation at h
    unfold coboundary
    cases ω
    simp only [Cochain1.mk.injEq]
    constructor <;> [ring; constructor <;> [ring; linarith]]

/-- **Thermal Penrose Triangle Obstruction:**
    If all three pairwise flows run strictly around the cycle (`A→B > 0, B→C > 0, C→A > 0`),
    then `C_Δ > 0` and NO global temperature potential `Φ` can explain all three edges. -/
theorem penrose_cycle_no_global_potential (ω : Cochain1)
    (hAB : 0 < ω.AB) (hBC : 0 < ω.BC) (hCA : 0 < ω.CA) :
    0 < circulation ω ∧ ¬ IsPotentialFlow ω := by
  have hpos : 0 < circulation ω := by
    unfold circulation
    linarith
  refine ⟨hpos, ?_⟩
  rw [isPotentialFlow_iff_circulation_zero]
  linarith

/-- Symmetric anti-clockwise Penrose obstruction (`A←B←C←A`). -/
theorem penrose_anticycle_no_global_potential (ω : Cochain1)
    (hAB : ω.AB < 0) (hBC : ω.BC < 0) (hCA : ω.CA < 0) :
    circulation ω < 0 ∧ ¬ IsPotentialFlow ω := by
  have hneg : circulation ω < 0 := by
    unfold circulation
    linarith
  refine ⟨hneg, ?_⟩
  rw [isPotentialFlow_iff_circulation_zero]
  linarith

/-! ### Conductance-Weighted Potential Flow (Immune to Unequal Exchange Angles `Θ_ij`!) -/

/-- A pairwise heat-flow assignment `ω` admits a **conductance-weighted global potential** iff
    there exist vertex potentials `Φ` and strictly positive edge conductances `(gAB, gBC, gCA) > 0`
    such that `ω_ij = g_ij · (Φ_j - Φ_i)` on every edge.
    Every energy-diagonal (uncorrelated or classically correlated) state satisfies this EVEN when
    the three pairwise couplings / effective swap angles `Θ_AB, Θ_BC, Θ_CA` are unequal. -/
def IsConductancePotentialFlow (ω : Cochain1) : Prop :=
  ∃ (Φ : Cochain0) (gAB gBC gCA : ℝ),
    0 < gAB ∧ 0 < gBC ∧ 0 < gCA ∧
    ω.AB = gAB * (Φ.B - Φ.A) ∧
    ω.BC = gBC * (Φ.C - Φ.B) ∧
    ω.CA = gCA * (Φ.A - Φ.C)

/-- Every uniform-conductance potential flow (`ω = d Φ`) is a conductance-weighted potential flow. -/
theorem isPotentialFlow_imp_conductance (ω : Cochain1) (h : IsPotentialFlow ω) :
    IsConductancePotentialFlow ω := by
  rcases h with ⟨Φ, hΦ⟩
  refine ⟨Φ, 1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, ?_, ?_, ?_⟩
  · have := congrArg Cochain1.AB hΦ; dsimp [coboundary] at this; linarith
  · have := congrArg Cochain1.BC hΦ; dsimp [coboundary] at this; linarith
  · have := congrArg Cochain1.CA hΦ; dsimp [coboundary] at this; linarith

/-- **Headline Sign-Based Obstruction Theorem (Immune to Unequal `Θ_ij`):**
    If all three pairwise heat flows are strictly positive around the cycle
    (`A→B > 0, B→C > 0, C→A > 0`), then NO global temperature potential `Φ` and
    NO positive edge conductances `(gAB, gBC, gCA) > 0` can reproduce `ω`. -/
theorem cyclic_signs_refute_conductance_potential (ω : Cochain1)
    (hAB : 0 < ω.AB) (hBC : 0 < ω.BC) (hCA : 0 < ω.CA) :
    ¬ IsConductancePotentialFlow ω := by
  rintro ⟨Φ, gAB, gBC, gCA, hgAB, hgBC, hgCA, eAB, eBC, eCA⟩
  have h1 : 0 < Φ.B - Φ.A := by
    rw [eAB] at hAB
    nlinarith
  have h2 : 0 < Φ.C - Φ.B := by
    rw [eBC] at hBC
    nlinarith
  have h3 : 0 < Φ.A - Φ.C := by
    rw [eCA] at hCA
    nlinarith
  linarith

/-- Symmetric anti-cyclic sign obstruction (`A←B←C←A`) against any conductance-weighted potential. -/
theorem anticyclic_signs_refute_conductance_potential (ω : Cochain1)
    (hAB : ω.AB < 0) (hBC : ω.BC < 0) (hCA : ω.CA < 0) :
    ¬ IsConductancePotentialFlow ω := by
  rintro ⟨Φ, gAB, gBC, gCA, hgAB, hgBC, hgCA, eAB, eBC, eCA⟩
  have h1 : Φ.B - Φ.A < 0 := by
    rw [eAB] at hAB
    nlinarith
  have h2 : Φ.C - Φ.B < 0 := by
    rw [eBC] at hBC
    nlinarith
  have h3 : Φ.A - Φ.C < 0 := by
    rw [eCA] at hCA
    nlinarith
  linarith

/-! ### Bargmann Loop Holonomy vs. Heat-Flow H¹ Obstruction -/

/-- Edge ZQC coherences `(c_AB, c_BC, c_CA)` around the triangle. -/
structure EdgeCoherences where
  cAB : ℂ
  cBC : ℂ
  cCA : ℂ

/-- Local U(1) / Z-rotation gauge transform acting on the three vertices with unit phases `(uA, uB, uC)`. -/
def gaugeTransform (uA uB uC : ℂ) (e : EdgeCoherences) : EdgeCoherences where
  cAB := uA * star uB * e.cAB
  cBC := uB * star uC * e.cBC
  cCA := uC * star uA * e.cCA

/-- Bargmann triple product `B_Δ = c_AB · c_BC · c_CA`, whose argument is the loop holonomy `Φ_Δ`. -/
def bargmannTriple (e : EdgeCoherences) : ℂ :=
  e.cAB * e.cBC * e.cCA

/-- **Gauge Invariance of the Bargmann Loop Holonomy:**
    For any unit-modulus local Z-rotations (`u_i * star u_i = 1`), the Bargmann triple
    product `c_AB c_BC c_CA` is strictly invariant. -/
theorem bargmannTriple_gauge_invariant (uA uB uC : ℂ)
    (hA : uA * star uA = 1) (hB : uB * star uB = 1) (hC : uC * star uC = 1)
    (e : EdgeCoherences) :
    bargmannTriple (gaugeTransform uA uB uC e) = bargmannTriple e := by
  unfold bargmannTriple gaugeTransform
  calc
    (uA * star uB * e.cAB) * (uB * star uC * e.cBC) * (uC * star uA * e.cCA)
        = (uA * star uA) * (uB * star uB) * (uC * star uC) * (e.cAB * e.cBC * e.cCA) := by ring
    _ = 1 * 1 * 1 * (e.cAB * e.cBC * e.cCA) := by rw [hA, hB, hC]
    _ = e.cAB * e.cBC * e.cCA := by ring

/-- **Product-State / Pure 1-Excitation Trivial Holonomy Theorem:**
    If the three edge coherences factor as `c_AB = a · star b`, `c_BC = b · star c`,
    `c_CA = c · star a` (as holds for every local product preparation `Ry⊗Ry⊗Ry + crush`
    in the 1-excitation sector), then `B_Δ` is a nonnegative real number (holonomy `Φ_Δ = 0`),
    even when `Re(c_AB) + Re(c_BC) + Re(c_CA) > 0` drives a large H¹ heat circulation `C_Δ`. -/
theorem bargmannTriple_factorized_nonneg_real (a b c : ℂ) :
    let e : EdgeCoherences := ⟨a * star b, b * star c, c * star a⟩
    (bargmannTriple e).im = 0 ∧ 0 ≤ (bargmannTriple e).re := by
  dsimp only [bargmannTriple]
  have hmul : (a * star b) * (b * star c) * (c * star a) =
      (a * star a) * (b * star b) * (c * star c) := by ring
  rw [hmul]
  have hnorm : ∀ z : ℂ, z * star z = ((Complex.normSq z : ℝ) : ℂ) := by
    intro z
    exact Complex.mul_conj z
  rw [hnorm a, hnorm b, hnorm c]
  norm_cast
  refine ⟨rfl, ?_⟩
  exact mul_nonneg (mul_nonneg (Complex.normSq_nonneg a) (Complex.normSq_nonneg b)) (Complex.normSq_nonneg c)

/-! ### Exact 2:1 Quantum Frustration Ceiling (`Φ_Δ = 0` vs `Φ_Δ = π`) -/

/-- Quadratic form `vᵀ M(d, c) v` for the symmetric 3×3 ZQC block with diagonal `d` and
    equal real off-diagonal coherence `c` (`c > 0` gives `Φ_Δ = 0`, `c < 0` gives `Φ_Δ = π`). -/
def sym3QuadForm (d c v1 v2 v3 : ℝ) : ℝ :=
  d * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) + 2 * c * (v1 * v2 + v2 * v3 + v3 * v1)

/-- **Frustrated Antiferromagnetic Ceiling (`Φ_Δ = π`, `c < 0`):**
    If the 3×3 symmetric block `M(d, c)` is positive semidefinite (`∀ v, 0 ≤ vᵀ M v`),
    evaluating on `v = (1, 1, 1)` forces `d + 2c ≥ 0`, i.e. `-c ≤ d / 2`.
    Meanwhile `v = (1, -1, 0)` only constrains `c ≤ d` for `Φ_Δ = 0` (`c > 0`),
    yielding the exact **2:1 clockwise/counterclockwise quantum frustration bound**. -/
theorem psd_frustration_bound_two_to_one (d c : ℝ)
    (hpsd : ∀ v1 v2 v3 : ℝ, 0 ≤ sym3QuadForm d c v1 v2 v3) :
    -(d / 2) ≤ c ∧ c ≤ d := by
  have h111 := hpsd 1 1 1
  have h1m10 := hpsd 1 (-1) 0
  unfold sym3QuadForm at h111 h1m10
  constructor <;> linarith

/-- Tightness of the 2:1 bound: `M(d, c)` IS positive semidefinite for every `-(d/2) ≤ c ≤ d`. -/
theorem sym3QuadForm_nonneg_of_bounds (d c : ℝ) (hlo : -(d / 2) ≤ c) (hhi : c ≤ d)
    (v1 v2 v3 : ℝ) : 0 ≤ sym3QuadForm d c v1 v2 v3 := by
  unfold sym3QuadForm
  have hid :
      d * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) + 2 * c * (v1 * v2 + v2 * v3 + v3 * v1) =
        ((d + 2 * c) / 3) * (v1 + v2 + v3) ^ 2 +
        ((d - c) / 3) * ((v1 - v2) ^ 2 + (v2 - v3) ^ 2 + (v3 - v1) ^ 2) := by
    ring
  rw [hid]
  have h1 : 0 ≤ (d + 2 * c) / 3 := by linarith
  have h2 : 0 ≤ (d - c) / 3 := by linarith
  nlinarith [sq_nonneg (v1 + v2 + v3), sq_nonneg (v1 - v2), sq_nonneg (v2 - v3), sq_nonneg (v3 - v1)]

end ThermalPenrose
