/-
  ThermalPenrose/ComarContextuality.lean

  Formalization of Comar et al., "Contextuality in anomalous heat flow"
  (arXiv:2406.09715v3 / PRX Quantum 6, 030359 (2025)) — finite-Λ transformation-
  noncontextual ontological models — plus the Triangle Brox Contextuality analysis:

  1. `comar_theorem1_tight` & `comar_theorem1` (Theorem 1, Eq. 23):
     Under stochastic reversibility `α Γ_T + (1-α) Γ_T* = (1-p_d) δ + p_d Γ_C` on a finite
     ontic state space Λ, EVERY noncontextual ontological model obeys:
       `-a_max * p_d / α ≤ ⟨ΔA⟩ ≤ a_max * p_d / α`
     and hence Comar's published bound `-a_max * p_d / α^2 ≤ ⟨ΔA⟩ ≤ a_max * p_d / α`.

  2. `brox_triangle_unsharp_bound` & `brox_triangle_sharp_bound` (Quantitative Triangle Brox
     Inequalities):
     For three separate energy-conserving edge transformations (AB, BC, CA) each obeying
     stochastic reversibility `(α, p_d)` on a shared initial preparation μ:
     - General unsharp response (`e_i(λ) ∈ [0, a_max]`):
         `Q_AB + Q_BC + Q_CA ≤ (3/2) * (a_max * p_d / α)`   (2x tighter than 3x single-edge Comar)
     - Sharp classical ontic energies (`e_i(λ) ∈ {0, a_max}`):
         `Q_AB + Q_BC + Q_CA ≤ a_max * p_d / α`             (3x tighter than 3x single-edge Comar)

  3. `direction_aware_brox_conjecture_false` (Exact |Λ| = 6 Counterexample at Θ = 60°):
     Explicitly refutes the naive direction-only conjecture ("every energy-conserving,
     unital, Comar-stochastically-reversible transformation-NC model admits a global potential
     φ with sign(Q_ij) = sign(φ_i - φ_j)"): we exhibit an explicit 6-state doubly-stochastic,
     pointwise energy-conserving, spectator-invariant model at `α = 1/2, p_d = 1/4` (Θ = 60°)
     with `Q_AB = Q_BC = Q_CA = +1/6 > 0` (`C_Δ = +1/2`), saturating `brox_triangle_sharp_bound`.

  All theorems use ZERO `sorry` and depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import ThermalPenrose.Obstruction

namespace ThermalPenrose

open scoped BigOperators

/-- A finite-Λ transformation-noncontextual ontological model for a single observable A
    under Comar et al. Eq. (22) stochastic reversibility:
      `α Γ_T + (1 - α) Γ_Tstar = (1 - p_d) δ + p_d Γ_C`. -/
structure ComarFiniteModel (Λ K : Type) [Fintype Λ] [DecidableEq Λ] [Fintype K] where
  μ : Λ → ℝ
  hμ_nonneg : ∀ l, 0 ≤ μ l
  hμ_sum : ∑ l : Λ, μ l = 1
  Γ_T : Λ → Λ → ℝ
  Γ_Tstar : Λ → Λ → ℝ
  Γ_C : Λ → Λ → ℝ
  hT_nonneg : ∀ l' l, 0 ≤ Γ_T l' l
  hT_col : ∀ l, ∑ l' : Λ, Γ_T l' l = 1
  hTs_nonneg : ∀ l' l, 0 ≤ Γ_Tstar l' l
  hTs_col : ∀ l, ∑ l' : Λ, Γ_Tstar l' l = 1
  hC_nonneg : ∀ l' l, 0 ≤ Γ_C l' l
  hC_col : ∀ l, ∑ l' : Λ, Γ_C l' l = 1
  ξ : K → Λ → ℝ
  hξ_nonneg : ∀ k l, 0 ≤ ξ k l
  hξ_sum : ∀ l, ∑ k : K, ξ k l = 1
  a : K → ℝ
  a_max : ℝ
  ha_nonneg : ∀ k, 0 ≤ a k
  ha_le : ∀ k, a k ≤ a_max
  ha_max_nonneg : 0 ≤ a_max
  α : ℝ
  p_d : ℝ
  hα_pos : 0 < α
  hα_le : α ≤ 1
  hpd_nonneg : 0 ≤ p_d
  hpd_le : p_d ≤ 1
  h_stoch_rev : ∀ l' l,
    α * Γ_T l' l + (1 - α) * Γ_Tstar l' l =
      (1 - p_d) * (if l' = l then (1 : ℝ) else 0) + p_d * Γ_C l' l

namespace ComarFiniteModel

variable {Λ K : Type} [Fintype Λ] [DecidableEq Λ] [Fintype K]

/-- Expected value of observable A conditioned on ontic state `l`. -/
def onticExpect (M : ComarFiniteModel Λ K) (l : Λ) : ℝ :=
  ∑ k : K, M.a k * M.ξ k l

/-- Operational variation `⟨ΔA⟩ = ∑_k a_k (p(k|M,T,P) - p(k|M,P))` (Comar Eq. 18 / Eq. 67). -/
def deltaA (M : ComarFiniteModel Λ K) : ℝ :=
  ∑ k : K, M.a k *
    ((∑ l : Λ, ∑ l' : Λ, M.μ l * M.Γ_T l' l * M.ξ k l') -
     (∑ l : Λ, M.μ l * M.ξ k l))

lemma onticExpect_nonneg (M : ComarFiniteModel Λ K) (l : Λ) : 0 ≤ M.onticExpect l := by
  unfold onticExpect
  exact Finset.sum_nonneg fun k _ => mul_nonneg (M.ha_nonneg k) (M.hξ_nonneg k l)

lemma onticExpect_le_amax (M : ComarFiniteModel Λ K) (l : Λ) : M.onticExpect l ≤ M.a_max := by
  unfold onticExpect
  calc
    ∑ k : K, M.a k * M.ξ k l ≤ ∑ k : K, M.a_max * M.ξ k l :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (M.ha_le k) (M.hξ_nonneg k l)
    _ = M.a_max * ∑ k : K, M.ξ k l := by rw [← Finset.mul_sum]
    _ = M.a_max := by rw [M.hξ_sum l, mul_one]

/-- Off-diagonal transition mass `∑_{l' ≠ l} Γ_T(l'|l)` is bounded by `p_d / α`. -/
lemma offdiag_mass_le (M : ComarFiniteModel Λ K) (l : Λ) :
    ∑ l' ∈ Finset.univ.erase l, M.Γ_T l' l ≤ M.p_d / M.α := by
  have hpoint : ∀ l' ∈ Finset.univ.erase l, M.Γ_T l' l ≤ (M.p_d / M.α) * M.Γ_C l' l := by
    intro l' hl'
    have hne : l' ≠ l := (Finset.mem_erase.mp hl').1
    have hsr := M.h_stoch_rev l' l
    simp only [ite_eq_right_iff.mpr (fun h => (hne h).elim), mul_zero, zero_add] at hsr
    have hnonneg : 0 ≤ (1 - M.α) * M.Γ_Tstar l' l :=
      mul_nonneg (sub_nonneg.mpr M.hα_le) (M.hTs_nonneg l' l)
    have hmul : M.α * M.Γ_T l' l ≤ M.p_d * M.Γ_C l' l := by linarith
    have hdiv := (le_div_iff₀' M.hα_pos).mpr hmul
    simpa [div_mul_eq_mul_div] using hdiv
  calc
    ∑ l' ∈ Finset.univ.erase l, M.Γ_T l' l
        ≤ ∑ l' ∈ Finset.univ.erase l, (M.p_d / M.α) * M.Γ_C l' l := Finset.sum_le_sum hpoint
    _ = (M.p_d / M.α) * ∑ l' ∈ Finset.univ.erase l, M.Γ_C l' l := by rw [← Finset.mul_sum]
    _ ≤ (M.p_d / M.α) * ∑ l' : Λ, M.Γ_C l' l := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg M.hpd_nonneg M.hα_pos.le)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset l Finset.univ)
          (fun x _ _ => M.hC_nonneg x l)
    _ = M.p_d / M.α := by rw [M.hC_col l, mul_one]

/-- Rewrite `⟨ΔA⟩` as an off-diagonal ontic-energy jump average. -/
lemma deltaA_eq_offdiag (M : ComarFiniteModel Λ K) :
    M.deltaA =
      ∑ l : Λ, M.μ l * ∑ l' ∈ Finset.univ.erase l, M.Γ_T l' l * (M.onticExpect l' - M.onticExpect l) := by
  have h1 :
      M.deltaA =
        ∑ l : Λ, M.μ l * ((∑ l' : Λ, M.Γ_T l' l * M.onticExpect l') - M.onticExpect l) := by
    unfold deltaA onticExpect
    have hA :
        ∑ k : K, M.a k * (∑ l : Λ, ∑ l' : Λ, M.μ l * M.Γ_T l' l * M.ξ k l') =
          ∑ l : Λ, M.μ l * ∑ l' : Λ, M.Γ_T l' l * ∑ k : K, M.a k * M.ξ k l' := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro l _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro l' _
      apply Finset.sum_congr rfl; intro k _
      ring
    have hB :
        ∑ k : K, M.a k * (∑ l : Λ, M.μ l * M.ξ k l) =
          ∑ l : Λ, M.μ l * ∑ k : K, M.a k * M.ξ k l := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro l _
      apply Finset.sum_congr rfl; intro k _
      ring
    calc
      ∑ k : K, M.a k * ((∑ l : Λ, ∑ l' : Λ, M.μ l * M.Γ_T l' l * M.ξ k l') - (∑ l : Λ, M.μ l * M.ξ k l))
          = (∑ k : K, M.a k * (∑ l : Λ, ∑ l' : Λ, M.μ l * M.Γ_T l' l * M.ξ k l')) -
            (∑ k : K, M.a k * (∑ l : Λ, M.μ l * M.ξ k l)) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib]
      _ = (∑ l : Λ, M.μ l * ∑ l' : Λ, M.Γ_T l' l * ∑ k : K, M.a k * M.ξ k l') -
          (∑ l : Λ, M.μ l * ∑ k : K, M.a k * M.ξ k l) := by rw [hA, hB]
      _ = ∑ l : Λ, M.μ l * ((∑ l' : Λ, M.Γ_T l' l * ∑ k : K, M.a k * M.ξ k l') - ∑ k : K, M.a k * M.ξ k l) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro l _
          ring
  rw [h1]
  apply Finset.sum_congr rfl; intro l _
  congr 1
  have hcol := M.hT_col l
  have hsub :
      (∑ l' : Λ, M.Γ_T l' l * M.onticExpect l') - M.onticExpect l =
        ∑ l' : Λ, M.Γ_T l' l * (M.onticExpect l' - M.onticExpect l) := by
    calc
      (∑ l' : Λ, M.Γ_T l' l * M.onticExpect l') - M.onticExpect l
          = (∑ l' : Λ, M.Γ_T l' l * M.onticExpect l') - (∑ l' : Λ, M.Γ_T l' l) * M.onticExpect l := by
            rw [hcol, one_mul]
      _ = (∑ l' : Λ, M.Γ_T l' l * M.onticExpect l') - ∑ l' : Λ, M.Γ_T l' l * M.onticExpect l := by
            rw [Finset.sum_mul]
      _ = ∑ l' : Λ, M.Γ_T l' l * (M.onticExpect l' - M.onticExpect l) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro l' _
            ring
  rw [hsub]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
  simp

/-- Tight symmetric form of Comar Theorem 1 (finite-Λ):
      `-a_max * p_d / α ≤ ⟨ΔA⟩ ≤ a_max * p_d / α`. -/
theorem comar_theorem1_tight (M : ComarFiniteModel Λ K) :
    -(M.a_max * M.p_d / M.α) ≤ M.deltaA ∧ M.deltaA ≤ M.a_max * M.p_d / M.α := by
  rw [M.deltaA_eq_offdiag]
  constructor
  · have hstep : ∀ l : Λ,
        M.μ l * (-(M.a_max * (M.p_d / M.α))) ≤
          M.μ l * ∑ l' ∈ Finset.univ.erase l, M.Γ_T l' l * (M.onticExpect l' - M.onticExpect l) := by
      intro l
      apply mul_le_mul_of_nonneg_left _ (M.hμ_nonneg l)
      have h1 :
          ∑ l' ∈ Finset.univ.erase l, M.Γ_T l' l * (-M.a_max) ≤
            ∑ l' ∈ Finset.univ.erase l, M.Γ_T l' l * (M.onticExpect l' - M.onticExpect l) := by
        apply Finset.sum_le_sum; intro l' _
        apply mul_le_mul_of_nonneg_left _ (M.hT_nonneg l' l)
        have hlo := M.onticExpect_nonneg l'
        have hhi := M.onticExpect_le_amax l
        linarith
      have h2 :
          -(M.a_max * (M.p_d / M.α)) ≤ ∑ l' ∈ Finset.univ.erase l, M.Γ_T l' l * (-M.a_max) := by
        rw [← Finset.sum_mul]
        have hm := M.offdiag_mass_le l
        have hmul := mul_le_mul_of_nonneg_right hm M.ha_max_nonneg
        linarith
      exact le_trans h2 h1
    calc
      -(M.a_max * M.p_d / M.α) = (∑ l : Λ, M.μ l) * (-(M.a_max * (M.p_d / M.α))) := by
        rw [M.hμ_sum, one_mul, mul_div_assoc]
      _ = ∑ l : Λ, M.μ l * (-(M.a_max * (M.p_d / M.α))) := by rw [Finset.sum_mul]
      _ ≤ ∑ l : Λ, M.μ l * ∑ l' ∈ Finset.univ.erase l, M.Γ_T l' l * (M.onticExpect l' - M.onticExpect l) :=
        Finset.sum_le_sum fun l _ => hstep l
  · have hstep : ∀ l : Λ,
        M.μ l * ∑ l' ∈ Finset.univ.erase l, M.Γ_T l' l * (M.onticExpect l' - M.onticExpect l) ≤
          M.μ l * (M.a_max * (M.p_d / M.α)) := by
      intro l
      apply mul_le_mul_of_nonneg_left _ (M.hμ_nonneg l)
      calc
        ∑ l' ∈ Finset.univ.erase l, M.Γ_T l' l * (M.onticExpect l' - M.onticExpect l)
            ≤ ∑ l' ∈ Finset.univ.erase l, M.Γ_T l' l * M.a_max := by
              apply Finset.sum_le_sum; intro l' _
              apply mul_le_mul_of_nonneg_left _ (M.hT_nonneg l' l)
              have hlo := M.onticExpect_nonneg l
              have hhi := M.onticExpect_le_amax l'
              linarith
        _ = (∑ l' ∈ Finset.univ.erase l, M.Γ_T l' l) * M.a_max := by rw [← Finset.sum_mul]
        _ ≤ (M.p_d / M.α) * M.a_max := mul_le_mul_of_nonneg_right (M.offdiag_mass_le l) M.ha_max_nonneg
        _ = M.a_max * (M.p_d / M.α) := mul_comm _ _
    calc
      ∑ l : Λ, M.μ l * ∑ l' ∈ Finset.univ.erase l, M.Γ_T l' l * (M.onticExpect l' - M.onticExpect l)
          ≤ ∑ l : Λ, M.μ l * (M.a_max * (M.p_d / M.α)) := Finset.sum_le_sum fun l _ => hstep l
      _ = (∑ l : Λ, M.μ l) * (M.a_max * (M.p_d / M.α)) := by rw [← Finset.sum_mul]
      _ = M.a_max * M.p_d / M.α := by rw [M.hμ_sum, one_mul, mul_div_assoc]

/-- Comar et al. Theorem 1 (Eq. 23, finite-Λ):
      `-a_max * p_d / α^2 ≤ ⟨ΔA⟩ ≤ a_max * p_d / α`. -/
theorem comar_theorem1 (M : ComarFiniteModel Λ K) :
    -(M.a_max * M.p_d / M.α ^ 2) ≤ M.deltaA ∧ M.deltaA ≤ M.a_max * M.p_d / M.α := by
  obtain ⟨hlo, hhi⟩ := M.comar_theorem1_tight
  refine ⟨?_, hhi⟩
  have hsq : M.α ^ 2 ≤ M.α := by nlinarith [M.hα_pos, M.hα_le]
  have hsq_pos : 0 < M.α ^ 2 := sq_pos_of_pos M.hα_pos
  have hdiv : M.a_max * M.p_d / M.α ≤ M.a_max * M.p_d / M.α ^ 2 :=
    div_le_div_of_nonneg_left (mul_nonneg M.ha_max_nonneg M.hpd_nonneg) hsq_pos hsq
  linarith

end ComarFiniteModel

/-! ## Quantitative Triangle Brox Contextuality Inequalities & Exact `|Λ| = 6` Counterexample -/

/-- A finite-Λ transformation-noncontextual model of the 3-edge thermal triangle (AB, BC, CA)
    with shared preparation `μ`, local ontic energies `eA, eB, eC : Λ → [0, a_max]`, and three
    energy-conserving edge transformations each obeying Comar stochastic reversibility `(α, p_d)`. -/
structure TriangleNCModel (Λ : Type) [Fintype Λ] [DecidableEq Λ] where
  μ : Λ → ℝ
  hμ_nonneg : ∀ l, 0 ≤ μ l
  hμ_sum : ∑ l : Λ, μ l = 1
  a_max : ℝ
  ha_max_nonneg : 0 ≤ a_max
  eA : Λ → ℝ
  eB : Λ → ℝ
  eC : Λ → ℝ
  heA : ∀ l, 0 ≤ eA l ∧ eA l ≤ a_max
  heB : ∀ l, 0 ≤ eB l ∧ eB l ≤ a_max
  heC : ∀ l, 0 ≤ eC l ∧ eC l ≤ a_max
  α : ℝ
  p_d : ℝ
  hα_pos : 0 < α
  hα_le : α ≤ 1
  hpd_nonneg : 0 ≤ p_d
  hpd_le : p_d ≤ 1
  Γ_AB : Λ → Λ → ℝ
  Γ_AB_star : Λ → Λ → ℝ
  Γ_AB_C : Λ → Λ → ℝ
  Γ_BC : Λ → Λ → ℝ
  Γ_BC_star : Λ → Λ → ℝ
  Γ_BC_C : Λ → Λ → ℝ
  Γ_CA : Λ → Λ → ℝ
  Γ_CA_star : Λ → Λ → ℝ
  Γ_CA_C : Λ → Λ → ℝ
  hAB_nonneg : ∀ l' l, 0 ≤ Γ_AB l' l
  hAB_col : ∀ l, ∑ l' : Λ, Γ_AB l' l = 1
  hABs_nonneg : ∀ l' l, 0 ≤ Γ_AB_star l' l
  hABC_nonneg : ∀ l' l, 0 ≤ Γ_AB_C l' l
  hABC_col : ∀ l, ∑ l' : Λ, Γ_AB_C l' l = 1
  hAB_sr : ∀ l' l, α * Γ_AB l' l + (1 - α) * Γ_AB_star l' l =
    (1 - p_d) * (if l' = l then (1 : ℝ) else 0) + p_d * Γ_AB_C l' l
  hAB_cons : ∀ l, ∑ l' : Λ, Γ_AB l' l * (eA l' + eB l') = eA l + eB l
  hBC_nonneg : ∀ l' l, 0 ≤ Γ_BC l' l
  hBC_col : ∀ l, ∑ l' : Λ, Γ_BC l' l = 1
  hBCs_nonneg : ∀ l' l, 0 ≤ Γ_BC_star l' l
  hBCC_nonneg : ∀ l' l, 0 ≤ Γ_BC_C l' l
  hBCC_col : ∀ l, ∑ l' : Λ, Γ_BC_C l' l = 1
  hBC_sr : ∀ l' l, α * Γ_BC l' l + (1 - α) * Γ_BC_star l' l =
    (1 - p_d) * (if l' = l then (1 : ℝ) else 0) + p_d * Γ_BC_C l' l
  hBC_cons : ∀ l, ∑ l' : Λ, Γ_BC l' l * (eB l' + eC l') = eB l + eC l
  hCA_nonneg : ∀ l' l, 0 ≤ Γ_CA l' l
  hCA_col : ∀ l, ∑ l' : Λ, Γ_CA l' l = 1
  hCAs_nonneg : ∀ l' l, 0 ≤ Γ_CA_star l' l
  hCAC_nonneg : ∀ l' l, 0 ≤ Γ_CA_C l' l
  hCAC_col : ∀ l, ∑ l' : Λ, Γ_CA_C l' l = 1
  hCA_sr : ∀ l' l, α * Γ_CA l' l + (1 - α) * Γ_CA_star l' l =
    (1 - p_d) * (if l' = l then (1 : ℝ) else 0) + p_d * Γ_CA_C l' l
  hCA_cons : ∀ l, ∑ l' : Λ, Γ_CA l' l * (eC l' + eA l') = eC l + eA l

namespace TriangleNCModel

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

def qEdge (Γ : Λ → Λ → ℝ) (e_dst : Λ → ℝ) (l : Λ) : ℝ :=
  (∑ l' : Λ, Γ l' l * e_dst l') - e_dst l

def Q_AB (M : TriangleNCModel Λ) : ℝ := ∑ l : Λ, M.μ l * qEdge M.Γ_AB M.eB l
def Q_BC (M : TriangleNCModel Λ) : ℝ := ∑ l : Λ, M.μ l * qEdge M.Γ_BC M.eC l
def Q_CA (M : TriangleNCModel Λ) : ℝ := ∑ l : Λ, M.μ l * qEdge M.Γ_CA M.eA l
def C_delta (M : TriangleNCModel Λ) : ℝ := M.Q_AB + M.Q_BC + M.Q_CA

/-- Helper: for any energy-conserving edge `(e_src, e_dst)` obeying stochastic reversibility
    `(α, p_d)`, the per-ontic-state heat transfer obeys BOTH `q ≤ (a_max - e_dst) * (p_d / α)`
    AND `q ≤ e_src * (p_d / α)`. -/
lemma qEdge_le_min
    (Γ Γ_star Γ_C : Λ → Λ → ℝ) (e_src e_dst : Λ → ℝ) (a_max α p_d : ℝ)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hpd_nonneg : 0 ≤ p_d)
    (he_src : ∀ l, 0 ≤ e_src l ∧ e_src l ≤ a_max)
    (he_dst : ∀ l, 0 ≤ e_dst l ∧ e_dst l ≤ a_max)
    (hΓ_nonneg : ∀ l' l, 0 ≤ Γ l' l) (hΓ_col : ∀ l, ∑ l' : Λ, Γ l' l = 1)
    (hΓs_nonneg : ∀ l' l, 0 ≤ Γ_star l' l)
    (hΓC_nonneg : ∀ l' l, 0 ≤ Γ_C l' l) (hΓC_col : ∀ l, ∑ l' : Λ, Γ_C l' l = 1)
    (h_sr : ∀ l' l, α * Γ l' l + (1 - α) * Γ_star l' l =
      (1 - p_d) * (if l' = l then (1 : ℝ) else 0) + p_d * Γ_C l' l)
    (h_cons : ∀ l, ∑ l' : Λ, Γ l' l * (e_src l' + e_dst l') = e_src l + e_dst l)
    (l : Λ) :
    qEdge Γ e_dst l ≤ min (e_src l) (a_max - e_dst l) * (p_d / α) := by
  have hoff : ∑ l' ∈ Finset.univ.erase l, Γ l' l ≤ p_d / α := by
    have hpt : ∀ l' ∈ Finset.univ.erase l, Γ l' l ≤ (p_d / α) * Γ_C l' l := by
      intro l' hl'
      have hne : l' ≠ l := (Finset.mem_erase.mp hl').1
      have hs := h_sr l' l
      simp only [ite_eq_right_iff.mpr (fun h => (hne h).elim), mul_zero, zero_add] at hs
      have hnn : 0 ≤ (1 - α) * Γ_star l' l := mul_nonneg (sub_nonneg.mpr hα_le) (hΓs_nonneg l' l)
      have hmul : α * Γ l' l ≤ p_d * Γ_C l' l := by linarith
      simpa [div_mul_eq_mul_div] using (le_div_iff₀' hα_pos).mpr hmul
    calc
      ∑ l' ∈ Finset.univ.erase l, Γ l' l
          ≤ ∑ l' ∈ Finset.univ.erase l, (p_d / α) * Γ_C l' l := Finset.sum_le_sum hpt
      _ = (p_d / α) * ∑ l' ∈ Finset.univ.erase l, Γ_C l' l := by rw [← Finset.mul_sum]
      _ ≤ (p_d / α) * ∑ l' : Λ, Γ_C l' l := by
          apply mul_le_mul_of_nonneg_left _ (div_nonneg hpd_nonneg hα_pos.le)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset l Finset.univ)
            (fun x _ _ => hΓC_nonneg x l)
      _ = p_d / α := by rw [hΓC_col l, mul_one]
  have hq_dst : qEdge Γ e_dst l = ∑ l' ∈ Finset.univ.erase l, Γ l' l * (e_dst l' - e_dst l) := by
    unfold qEdge
    have hsub : (∑ l' : Λ, Γ l' l * e_dst l') - e_dst l =
        ∑ l' : Λ, Γ l' l * (e_dst l' - e_dst l) := by
      calc
        (∑ l' : Λ, Γ l' l * e_dst l') - e_dst l
            = (∑ l' : Λ, Γ l' l * e_dst l') - (∑ l' : Λ, Γ l' l) * e_dst l := by rw [hΓ_col l, one_mul]
        _ = (∑ l' : Λ, Γ l' l * e_dst l') - ∑ l' : Λ, Γ l' l * e_dst l := by rw [Finset.sum_mul]
        _ = ∑ l' : Λ, Γ l' l * (e_dst l' - e_dst l) := by
            rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro l' _; ring
    rw [hsub, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]; simp
  have hq_src : qEdge Γ e_dst l = ∑ l' ∈ Finset.univ.erase l, Γ l' l * (e_src l - e_src l') := by
    have heq : qEdge Γ e_dst l = e_src l - ∑ l' : Λ, Γ l' l * e_src l' := by
      unfold qEdge
      have hc := h_cons l
      have hsplit : ∑ l' : Λ, Γ l' l * (e_src l' + e_dst l') =
          (∑ l' : Λ, Γ l' l * e_src l') + (∑ l' : Λ, Γ l' l * e_dst l') := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro l' _; ring
      linarith
    rw [heq]
    have hsub : e_src l - ∑ l' : Λ, Γ l' l * e_src l' =
        ∑ l' : Λ, Γ l' l * (e_src l - e_src l') := by
      calc
        e_src l - ∑ l' : Λ, Γ l' l * e_src l'
            = (∑ l' : Λ, Γ l' l) * e_src l - ∑ l' : Λ, Γ l' l * e_src l' := by rw [hΓ_col l, one_mul]
        _ = (∑ l' : Λ, Γ l' l * e_src l) - ∑ l' : Λ, Γ l' l * e_src l' := by rw [Finset.sum_mul]
        _ = ∑ l' : Λ, Γ l' l * (e_src l - e_src l') := by
            rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro l' _; ring
    rw [hsub, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]; simp
  have hb1 : qEdge Γ e_dst l ≤ (a_max - e_dst l) * (p_d / α) := by
    rw [hq_dst]
    calc
      ∑ l' ∈ Finset.univ.erase l, Γ l' l * (e_dst l' - e_dst l)
          ≤ ∑ l' ∈ Finset.univ.erase l, Γ l' l * (a_max - e_dst l) := by
            apply Finset.sum_le_sum; intro l' _
            exact mul_le_mul_of_nonneg_left (sub_le_sub_right (he_dst l').2 _) (hΓ_nonneg l' l)
      _ = (∑ l' ∈ Finset.univ.erase l, Γ l' l) * (a_max - e_dst l) := by rw [← Finset.sum_mul]
      _ ≤ (p_d / α) * (a_max - e_dst l) :=
          mul_le_mul_of_nonneg_right hoff (sub_nonneg.mpr (he_dst l).2)
      _ = (a_max - e_dst l) * (p_d / α) := mul_comm _ _
  have hb2 : qEdge Γ e_dst l ≤ e_src l * (p_d / α) := by
    rw [hq_src]
    calc
      ∑ l' ∈ Finset.univ.erase l, Γ l' l * (e_src l - e_src l')
          ≤ ∑ l' ∈ Finset.univ.erase l, Γ l' l * e_src l := by
            apply Finset.sum_le_sum; intro l' _
            apply mul_le_mul_of_nonneg_left _ (hΓ_nonneg l' l)
            linarith [(he_src l').1]
      _ = (∑ l' ∈ Finset.univ.erase l, Γ l' l) * e_src l := by rw [← Finset.sum_mul]
      _ ≤ (p_d / α) * e_src l := mul_le_mul_of_nonneg_right hoff (he_src l).1
      _ = e_src l * (p_d / α) := mul_comm _ _
  have hpd_div_nn : 0 ≤ p_d / α := div_nonneg hpd_nonneg hα_pos.le
  rw [min_mul_of_nonneg _ _ hpd_div_nn]
  exact le_min hb2 hb1

/-- **Quantitative Triangle Brox Inequality (General Unsharp Responses):**
    Every finite-Λ energy-conserving transformation-NC model satisfies
      `Q_AB + Q_BC + Q_CA ≤ (3 / 2) * (a_max * p_d / α)`
    — a factor of 2x tighter than summing three single-edge Comar bounds (`3 * a_max * p_d / α`),
    via exact telescoping of local ontic energies `eA, eB, eC` around the triangle! -/
theorem brox_triangle_unsharp_bound (M : TriangleNCModel Λ) :
    M.C_delta ≤ (3 / 2) * (M.a_max * M.p_d / M.α) := by
  unfold C_delta Q_AB Q_BC Q_CA
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hpt : ∀ l : Λ,
      M.μ l * qEdge M.Γ_AB M.eB l + M.μ l * qEdge M.Γ_BC M.eC l + M.μ l * qEdge M.Γ_CA M.eA l ≤
        M.μ l * ((3 / 2) * (M.a_max * (M.p_d / M.α))) := by
    intro l
    have hAB := qEdge_le_min M.Γ_AB M.Γ_AB_star M.Γ_AB_C M.eA M.eB M.a_max M.α M.p_d
      M.hα_pos M.hα_le M.hpd_nonneg M.heA M.heB M.hAB_nonneg M.hAB_col M.hABs_nonneg
      M.hABC_nonneg M.hABC_col M.hAB_sr M.hAB_cons l
    have hBC := qEdge_le_min M.Γ_BC M.Γ_BC_star M.Γ_BC_C M.eB M.eC M.a_max M.α M.p_d
      M.hα_pos M.hα_le M.hpd_nonneg M.heB M.heC M.hBC_nonneg M.hBC_col M.hBCs_nonneg
      M.hBCC_nonneg M.hBCC_col M.hBC_sr M.hBC_cons l
    have hCA := qEdge_le_min M.Γ_CA M.Γ_CA_star M.Γ_CA_C M.eC M.eA M.a_max M.α M.p_d
      M.hα_pos M.hα_le M.hpd_nonneg M.heC M.heA M.hCA_nonneg M.hCA_col M.hCAs_nonneg
      M.hCAC_nonneg M.hCAC_col M.hCA_sr M.hCA_cons l
    have htel :
        min (M.eA l) (M.a_max - M.eB l) + min (M.eB l) (M.a_max - M.eC l) +
          min (M.eC l) (M.a_max - M.eA l) ≤ (3 / 2) * M.a_max := by
      have m1 : min (M.eA l) (M.a_max - M.eB l) ≤ (M.eA l + (M.a_max - M.eB l)) / 2 := by
        linarith [min_le_left (M.eA l) (M.a_max - M.eB l), min_le_right (M.eA l) (M.a_max - M.eB l)]
      have m2 : min (M.eB l) (M.a_max - M.eC l) ≤ (M.eB l + (M.a_max - M.eC l)) / 2 := by
        linarith [min_le_left (M.eB l) (M.a_max - M.eC l), min_le_right (M.eB l) (M.a_max - M.eC l)]
      have m3 : min (M.eC l) (M.a_max - M.eA l) ≤ (M.eC l + (M.a_max - M.eA l)) / 2 := by
        linarith [min_le_left (M.eC l) (M.a_max - M.eA l), min_le_right (M.eC l) (M.a_max - M.eA l)]
      linarith
    have hpd_nn : 0 ≤ M.p_d / M.α := div_nonneg M.hpd_nonneg M.hα_pos.le
    have hsum_q :
        qEdge M.Γ_AB M.eB l + qEdge M.Γ_BC M.eC l + qEdge M.Γ_CA M.eA l ≤
          (3 / 2) * (M.a_max * (M.p_d / M.α)) := by
      calc
        qEdge M.Γ_AB M.eB l + qEdge M.Γ_BC M.eC l + qEdge M.Γ_CA M.eA l
            ≤ (min (M.eA l) (M.a_max - M.eB l) + min (M.eB l) (M.a_max - M.eC l) +
                min (M.eC l) (M.a_max - M.eA l)) * (M.p_d / M.α) := by linarith
        _ ≤ ((3 / 2) * M.a_max) * (M.p_d / M.α) := mul_le_mul_of_nonneg_right htel hpd_nn
        _ = (3 / 2) * (M.a_max * (M.p_d / M.α)) := by ring
    have hmul := mul_le_mul_of_nonneg_left hsum_q (M.hμ_nonneg l)
    linarith
  calc
    ∑ l : Λ, (M.μ l * qEdge M.Γ_AB M.eB l + M.μ l * qEdge M.Γ_BC M.eC l + M.μ l * qEdge M.Γ_CA M.eA l)
        ≤ ∑ l : Λ, M.μ l * ((3 / 2) * (M.a_max * (M.p_d / M.α))) := Finset.sum_le_sum fun l _ => hpt l
    _ = (∑ l : Λ, M.μ l) * ((3 / 2) * (M.a_max * (M.p_d / M.α))) := by rw [← Finset.sum_mul]
    _ = (3 / 2) * (M.a_max * M.p_d / M.α) := by rw [M.hμ_sum, one_mul]; ring

/-- **Quantitative Triangle Brox Inequality (Sharp Classical Energies `e_i(λ) ∈ {0, a_max}`):**
    Because no ontic state can satisfy `eA > eB > eC > eA`, at most ONE edge can move energy
    in each ontic state `λ`, yielding a **3x tighter** bound than 3x single-edge Comar:
      `Q_AB + Q_BC + Q_CA ≤ a_max * p_d / α`. -/
theorem brox_triangle_sharp_bound (M : TriangleNCModel Λ)
    (hsharpA : ∀ l, M.eA l = 0 ∨ M.eA l = M.a_max)
    (hsharpB : ∀ l, M.eB l = 0 ∨ M.eB l = M.a_max)
    (hsharpC : ∀ l, M.eC l = 0 ∨ M.eC l = M.a_max) :
    M.C_delta ≤ M.a_max * M.p_d / M.α := by
  unfold C_delta Q_AB Q_BC Q_CA
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hpt : ∀ l : Λ,
      M.μ l * qEdge M.Γ_AB M.eB l + M.μ l * qEdge M.Γ_BC M.eC l + M.μ l * qEdge M.Γ_CA M.eA l ≤
        M.μ l * (M.a_max * (M.p_d / M.α)) := by
    intro l
    have hAB := qEdge_le_min M.Γ_AB M.Γ_AB_star M.Γ_AB_C M.eA M.eB M.a_max M.α M.p_d
      M.hα_pos M.hα_le M.hpd_nonneg M.heA M.heB M.hAB_nonneg M.hAB_col M.hABs_nonneg
      M.hABC_nonneg M.hABC_col M.hAB_sr M.hAB_cons l
    have hBC := qEdge_le_min M.Γ_BC M.Γ_BC_star M.Γ_BC_C M.eB M.eC M.a_max M.α M.p_d
      M.hα_pos M.hα_le M.hpd_nonneg M.heB M.heC M.hBC_nonneg M.hBC_col M.hBCs_nonneg
      M.hBCC_nonneg M.hBCC_col M.hBC_sr M.hBC_cons l
    have hCA := qEdge_le_min M.Γ_CA M.Γ_CA_star M.Γ_CA_C M.eC M.eA M.a_max M.α M.p_d
      M.hα_pos M.hα_le M.hpd_nonneg M.heC M.heA M.hCA_nonneg M.hCA_col M.hCAs_nonneg
      M.hCAC_nonneg M.hCAC_col M.hCA_sr M.hCA_cons l
    have h8 :
        min (M.eA l) (M.a_max - M.eB l) + min (M.eB l) (M.a_max - M.eC l) +
          min (M.eC l) (M.a_max - M.eA l) ≤ M.a_max := by
      rcases hsharpA l with hA | hA <;> rcases hsharpB l with hB | hB <;> rcases hsharpC l with hC | hC <;>
        simp [hA, hB, hC, M.ha_max_nonneg]
    have hpd_nn : 0 ≤ M.p_d / M.α := div_nonneg M.hpd_nonneg M.hα_pos.le
    have hsum_q :
        qEdge M.Γ_AB M.eB l + qEdge M.Γ_BC M.eC l + qEdge M.Γ_CA M.eA l ≤
          M.a_max * (M.p_d / M.α) := by
      calc
        qEdge M.Γ_AB M.eB l + qEdge M.Γ_BC M.eC l + qEdge M.Γ_CA M.eA l
            ≤ (min (M.eA l) (M.a_max - M.eB l) + min (M.eB l) (M.a_max - M.eC l) +
                min (M.eC l) (M.a_max - M.eA l)) * (M.p_d / M.α) := by linarith
        _ ≤ M.a_max * (M.p_d / M.α) := mul_le_mul_of_nonneg_right h8 hpd_nn
    have hmul := mul_le_mul_of_nonneg_left hsum_q (M.hμ_nonneg l)
    linarith
  calc
    ∑ l : Λ, (M.μ l * qEdge M.Γ_AB M.eB l + M.μ l * qEdge M.Γ_BC M.eC l + M.μ l * qEdge M.Γ_CA M.eA l)
        ≤ ∑ l : Λ, M.μ l * (M.a_max * (M.p_d / M.α)) := Finset.sum_le_sum fun l _ => hpt l
    _ = (∑ l : Λ, M.μ l) * (M.a_max * (M.p_d / M.α)) := by rw [← Finset.sum_mul]
    _ = M.a_max * M.p_d / M.α := by rw [M.hμ_sum, one_mul, mul_div_assoc]

end TriangleNCModel

/-! ## Exact `|Λ| = 6` Unital Counterexample Refuting the Naive Direction-Only Conjecture at Θ = 60° -/

/-- The naive direction-only Brox conjecture: every finite-Λ energy-conserving, unital
    (doubly stochastic), Comar-stochastically-reversible transformation-NC model admits a
    conductance-weighted potential flow (cannot exhibit strictly cyclic signs `Q_AB, Q_BC, Q_CA > 0`). -/
def DirectionAwareBroxConjecture : Prop :=
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] (M : TriangleNCModel Λ),
    (∀ l', ∑ l : Λ, M.Γ_AB l' l = 1) →
    (∀ l', ∑ l : Λ, M.Γ_BC l' l = 1) →
    (∀ l', ∑ l : Λ, M.Γ_CA l' l = 1) →
    ¬ (0 < M.Q_AB ∧ 0 < M.Q_BC ∧ 0 < M.Q_CA)

/-- Explicit 6-state ontic space:
      0 = (100, h=0), 1 = (010, h=0), 2 = (001, h=0),
      3 = (100, h=1), 4 = (010, h=1), 5 = (001, h=1).
    Each edge transformation swaps `(src=1,dst=0,h=0) ↔ (src=0,dst=1,h=1)` with probability `r = 1/2`
    (which is symmetric/doubly stochastic/unital, preserves exact ontic energy & spectator energy,
    and satisfies Comar stochastic reversibility with `α = 1/2, p_d = 1/4 = sin²(30°)` at `Θ = 60°`!). -/
private def swapPairMat (a b : Fin 6) (r : ℝ) (l' l : Fin 6) : ℝ :=
  if l = a then (if l' = a then 1 - r else if l' = b then r else 0)
  else if l = b then (if l' = b then 1 - r else if l' = a then r else 0)
  else if l' = l then 1 else 0

noncomputable def counterexample60 : TriangleNCModel (Fin 6) where
  μ l := if l.val < 3 then (1 : ℝ) / 3 else 0
  hμ_nonneg l := by fin_cases l <;> norm_num
  hμ_sum := by simp [Fin.sum_univ_six]; norm_num
  a_max := 1
  ha_max_nonneg := by norm_num
  eA l := if l = 0 ∨ l = 3 then 1 else 0
  eB l := if l = 1 ∨ l = 4 then 1 else 0
  eC l := if l = 2 ∨ l = 5 then 1 else 0
  heA l := by fin_cases l <;> norm_num
  heB l := by fin_cases l <;> norm_num
  heC l := by fin_cases l <;> norm_num
  α := 1 / 2
  p_d := 1 / 4
  hα_pos := by norm_num
  hα_le := by norm_num
  hpd_nonneg := by norm_num
  hpd_le := by norm_num
  Γ_AB := swapPairMat 0 4 (1 / 2)
  Γ_AB_star l' l := if l' = l then 1 else 0
  Γ_AB_C := swapPairMat 0 4 1
  Γ_BC := swapPairMat 1 5 (1 / 2)
  Γ_BC_star l' l := if l' = l then 1 else 0
  Γ_BC_C := swapPairMat 1 5 1
  Γ_CA := swapPairMat 2 3 (1 / 2)
  Γ_CA_star l' l := if l' = l then 1 else 0
  Γ_CA_C := swapPairMat 2 3 1
  hAB_nonneg l' l := by fin_cases l <;> fin_cases l' <;> simp [swapPairMat] <;> norm_num
  hAB_col l := by fin_cases l <;> simp [Fin.sum_univ_six, swapPairMat] <;> norm_num
  hABs_nonneg l' l := by fin_cases l <;> fin_cases l' <;> simp
  hABC_nonneg l' l := by fin_cases l <;> fin_cases l' <;> simp [swapPairMat]
  hABC_col l := by fin_cases l <;> simp [Fin.sum_univ_six, swapPairMat]
  hAB_sr l' l := by fin_cases l <;> fin_cases l' <;> simp [swapPairMat] <;> norm_num
  hAB_cons l := by fin_cases l <;> simp [Fin.sum_univ_six, swapPairMat] <;> norm_num
  hBC_nonneg l' l := by fin_cases l <;> fin_cases l' <;> simp [swapPairMat] <;> norm_num
  hBC_col l := by fin_cases l <;> simp [Fin.sum_univ_six, swapPairMat] <;> norm_num
  hBCs_nonneg l' l := by fin_cases l <;> fin_cases l' <;> simp
  hBCC_nonneg l' l := by fin_cases l <;> fin_cases l' <;> simp [swapPairMat]
  hBCC_col l := by fin_cases l <;> simp [Fin.sum_univ_six, swapPairMat]
  hBC_sr l' l := by fin_cases l <;> fin_cases l' <;> simp [swapPairMat] <;> norm_num
  hBC_cons l := by fin_cases l <;> simp [Fin.sum_univ_six, swapPairMat] <;> norm_num
  hCA_nonneg l' l := by fin_cases l <;> fin_cases l' <;> simp [swapPairMat] <;> norm_num
  hCA_col l := by fin_cases l <;> simp [Fin.sum_univ_six, swapPairMat] <;> norm_num
  hCAs_nonneg l' l := by fin_cases l <;> fin_cases l' <;> simp
  hCAC_nonneg l' l := by fin_cases l <;> fin_cases l' <;> simp [swapPairMat]
  hCAC_col l := by fin_cases l <;> simp [Fin.sum_univ_six, swapPairMat]
  hCA_sr l' l := by fin_cases l <;> fin_cases l' <;> simp [swapPairMat] <;> norm_num
  hCA_cons l := by fin_cases l <;> simp [Fin.sum_univ_six, swapPairMat] <;> norm_num

lemma counterexample60_flows :
    counterexample60.Q_AB = 1 / 6 ∧ counterexample60.Q_BC = 1 / 6 ∧
    counterexample60.Q_CA = 1 / 6 ∧ counterexample60.C_delta = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [TriangleNCModel.Q_AB, TriangleNCModel.qEdge, counterexample60, Fin.sum_univ_six, swapPairMat]
    norm_num
  · simp [TriangleNCModel.Q_BC, TriangleNCModel.qEdge, counterexample60, Fin.sum_univ_six, swapPairMat]
    norm_num
  · simp [TriangleNCModel.Q_CA, TriangleNCModel.qEdge, counterexample60, Fin.sum_univ_six, swapPairMat]
    norm_num
  · simp [TriangleNCModel.C_delta, TriangleNCModel.Q_AB, TriangleNCModel.Q_BC, TriangleNCModel.Q_CA,
      TriangleNCModel.qEdge, counterexample60, Fin.sum_univ_six, swapPairMat]
    norm_num

/-- **Machine-Verified Refutation of the Naive Direction-Only Brox Conjecture:**
    Even requiring exact energy conservation, unitality (doubly stochastic transitions),
    and Comar stochastic reversibility at `Θ = 60°`, an explicit 6-state transformation-NC
    model produces strict cyclic flows `Q_AB = Q_BC = Q_CA = +1/6 > 0` (`C_Δ = +1/2`),
    saturating `brox_triangle_sharp_bound`! -/
theorem direction_aware_brox_conjecture_false : ¬ DirectionAwareBroxConjecture := by
  intro hconj
  have hunAB : ∀ l', ∑ l : Fin 6, counterexample60.Γ_AB l' l = 1 := by
    intro l'; fin_cases l' <;> (simp [Fin.sum_univ_six, counterexample60, swapPairMat]; try norm_num)
  have hunBC : ∀ l', ∑ l : Fin 6, counterexample60.Γ_BC l' l = 1 := by
    intro l'; fin_cases l' <;> (simp [Fin.sum_univ_six, counterexample60, swapPairMat]; try norm_num)
  have hunCA : ∀ l', ∑ l : Fin 6, counterexample60.Γ_CA l' l = 1 := by
    intro l'; fin_cases l' <;> (simp [Fin.sum_univ_six, counterexample60, swapPairMat]; try norm_num)
  have hcyc := hconj (Fin 6) counterexample60 hunAB hunBC hunCA
  obtain ⟨hAB, hBC, hCA, _⟩ := counterexample60_flows
  exact hcyc ⟨by linarith, by linarith, by linarith⟩

#print axioms ComarFiniteModel.comar_theorem1_tight
#print axioms ComarFiniteModel.comar_theorem1
#print axioms TriangleNCModel.brox_triangle_unsharp_bound
#print axioms TriangleNCModel.brox_triangle_sharp_bound
#print axioms direction_aware_brox_conjecture_false

/-! ## Work-Tolerant Triangle Noncontextuality Inequality (Zero Ontic Energy-Conservation Assumption) -/

/-- A finite-Λ transformation-noncontextual model of the 3-edge protocol WITHOUT requiring
    ontic energy conservation on any edge: only Comar stochastic reversibility `(α, p_d)`
    and bounded local ontic energies `eA, eB, eC ∈ [0, a_max]` are assumed. -/
structure GeneralTriangleNCModel (Λ : Type) [Fintype Λ] [DecidableEq Λ] where
  μ : Λ → ℝ
  hμ_nonneg : ∀ l, 0 ≤ μ l
  hμ_sum : ∑ l : Λ, μ l = 1
  a_max : ℝ
  ha_max_nonneg : 0 ≤ a_max
  eA : Λ → ℝ
  eB : Λ → ℝ
  eC : Λ → ℝ
  heA : ∀ l, 0 ≤ eA l ∧ eA l ≤ a_max
  heB : ∀ l, 0 ≤ eB l ∧ eB l ≤ a_max
  heC : ∀ l, 0 ≤ eC l ∧ eC l ≤ a_max
  α : ℝ
  p_d : ℝ
  hα_pos : 0 < α
  hα_le : α ≤ 1
  hpd_nonneg : 0 ≤ p_d
  hpd_le : p_d ≤ 1
  Γ_AB : Λ → Λ → ℝ
  Γ_AB_star : Λ → Λ → ℝ
  Γ_AB_C : Λ → Λ → ℝ
  Γ_BC : Λ → Λ → ℝ
  Γ_BC_star : Λ → Λ → ℝ
  Γ_BC_C : Λ → Λ → ℝ
  Γ_CA : Λ → Λ → ℝ
  Γ_CA_star : Λ → Λ → ℝ
  Γ_CA_C : Λ → Λ → ℝ
  hAB_nonneg : ∀ l' l, 0 ≤ Γ_AB l' l
  hAB_col : ∀ l, ∑ l' : Λ, Γ_AB l' l = 1
  hABs_nonneg : ∀ l' l, 0 ≤ Γ_AB_star l' l
  hABC_nonneg : ∀ l' l, 0 ≤ Γ_AB_C l' l
  hABC_col : ∀ l, ∑ l' : Λ, Γ_AB_C l' l = 1
  hAB_sr : ∀ l' l, α * Γ_AB l' l + (1 - α) * Γ_AB_star l' l =
    (1 - p_d) * (if l' = l then (1 : ℝ) else 0) + p_d * Γ_AB_C l' l
  hBC_nonneg : ∀ l' l, 0 ≤ Γ_BC l' l
  hBC_col : ∀ l, ∑ l' : Λ, Γ_BC l' l = 1
  hBCs_nonneg : ∀ l' l, 0 ≤ Γ_BC_star l' l
  hBCC_nonneg : ∀ l' l, 0 ≤ Γ_BC_C l' l
  hBCC_col : ∀ l, ∑ l' : Λ, Γ_BC_C l' l = 1
  hBC_sr : ∀ l' l, α * Γ_BC l' l + (1 - α) * Γ_BC_star l' l =
    (1 - p_d) * (if l' = l then (1 : ℝ) else 0) + p_d * Γ_BC_C l' l
  hCA_nonneg : ∀ l' l, 0 ≤ Γ_CA l' l
  hCA_col : ∀ l, ∑ l' : Λ, Γ_CA l' l = 1
  hCAs_nonneg : ∀ l' l, 0 ≤ Γ_CA_star l' l
  hCAC_nonneg : ∀ l' l, 0 ≤ Γ_CA_C l' l
  hCAC_col : ∀ l, ∑ l' : Λ, Γ_CA_C l' l = 1
  hCA_sr : ∀ l' l, α * Γ_CA l' l + (1 - α) * Γ_CA_star l' l =
    (1 - p_d) * (if l' = l then (1 : ℝ) else 0) + p_d * Γ_CA_C l' l

namespace GeneralTriangleNCModel

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

def qGain (Γ : Λ → Λ → ℝ) (e : Λ → ℝ) (l : Λ) : ℝ :=
  (∑ l' : Λ, Γ l' l * e l') - e l

def qLoss (Γ : Λ → Λ → ℝ) (e : Λ → ℝ) (l : Λ) : ℝ :=
  e l - (∑ l' : Λ, Γ l' l * e l')

def C_dst (M : GeneralTriangleNCModel Λ) : ℝ :=
  (∑ l : Λ, M.μ l * qGain M.Γ_AB M.eB l) +
  (∑ l : Λ, M.μ l * qGain M.Γ_BC M.eC l) +
  (∑ l : Λ, M.μ l * qGain M.Γ_CA M.eA l)

def C_src_loss (M : GeneralTriangleNCModel Λ) : ℝ :=
  (∑ l : Λ, M.μ l * qLoss M.Γ_AB M.eA l) +
  (∑ l : Λ, M.μ l * qLoss M.Γ_BC M.eB l) +
  (∑ l : Λ, M.μ l * qLoss M.Γ_CA M.eC l)

noncomputable def C_sym (M : GeneralTriangleNCModel Λ) : ℝ :=
  (M.C_dst + M.C_src_loss) / 2

def W_tot (M : GeneralTriangleNCModel Λ) : ℝ :=
  M.C_dst - M.C_src_loss

private lemma edge_gain_and_loss_bounds
    (Γ Γ_star Γ_C : Λ → Λ → ℝ) (e_src e_dst : Λ → ℝ) (a_max α p_d : ℝ)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hpd_nonneg : 0 ≤ p_d)
    (he_src : ∀ l, 0 ≤ e_src l ∧ e_src l ≤ a_max)
    (he_dst : ∀ l, 0 ≤ e_dst l ∧ e_dst l ≤ a_max)
    (hΓ_nonneg : ∀ l' l, 0 ≤ Γ l' l) (hΓ_col : ∀ l, ∑ l' : Λ, Γ l' l = 1)
    (hΓs_nonneg : ∀ l' l, 0 ≤ Γ_star l' l)
    (hΓC_nonneg : ∀ l' l, 0 ≤ Γ_C l' l) (hΓC_col : ∀ l, ∑ l' : Λ, Γ_C l' l = 1)
    (h_sr : ∀ l' l, α * Γ l' l + (1 - α) * Γ_star l' l =
      (1 - p_d) * (if l' = l then (1 : ℝ) else 0) + p_d * Γ_C l' l)
    (l : Λ) :
    qGain Γ e_dst l ≤ (a_max - e_dst l) * (p_d / α) ∧ qLoss Γ e_src l ≤ e_src l * (p_d / α) := by
  have hoff : ∑ l' ∈ Finset.univ.erase l, Γ l' l ≤ p_d / α := by
    have hpt : ∀ l' ∈ Finset.univ.erase l, Γ l' l ≤ (p_d / α) * Γ_C l' l := by
      intro l' hl'
      have hne : l' ≠ l := (Finset.mem_erase.mp hl').1
      have hs := h_sr l' l
      simp only [ite_eq_right_iff.mpr (fun h => (hne h).elim), mul_zero, zero_add] at hs
      have hnn : 0 ≤ (1 - α) * Γ_star l' l := mul_nonneg (sub_nonneg.mpr hα_le) (hΓs_nonneg l' l)
      have hmul : α * Γ l' l ≤ p_d * Γ_C l' l := by linarith
      simpa [div_mul_eq_mul_div] using (le_div_iff₀' hα_pos).mpr hmul
    calc
      ∑ l' ∈ Finset.univ.erase l, Γ l' l
          ≤ ∑ l' ∈ Finset.univ.erase l, (p_d / α) * Γ_C l' l := Finset.sum_le_sum hpt
      _ = (p_d / α) * ∑ l' ∈ Finset.univ.erase l, Γ_C l' l := by rw [← Finset.mul_sum]
      _ ≤ (p_d / α) * ∑ l' : Λ, Γ_C l' l := by
          apply mul_le_mul_of_nonneg_left _ (div_nonneg hpd_nonneg hα_pos.le)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset l Finset.univ)
            (fun x _ _ => hΓC_nonneg x l)
      _ = p_d / α := by rw [hΓC_col l, mul_one]
  constructor
  · have hq : qGain Γ e_dst l = ∑ l' ∈ Finset.univ.erase l, Γ l' l * (e_dst l' - e_dst l) := by
      unfold qGain
      have hsub : (∑ l' : Λ, Γ l' l * e_dst l') - e_dst l =
          ∑ l' : Λ, Γ l' l * (e_dst l' - e_dst l) := by
        calc
          (∑ l' : Λ, Γ l' l * e_dst l') - e_dst l
              = (∑ l' : Λ, Γ l' l * e_dst l') - (∑ l' : Λ, Γ l' l) * e_dst l := by rw [hΓ_col l, one_mul]
          _ = (∑ l' : Λ, Γ l' l * e_dst l') - ∑ l' : Λ, Γ l' l * e_dst l := by rw [Finset.sum_mul]
          _ = ∑ l' : Λ, Γ l' l * (e_dst l' - e_dst l) := by
              rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro l' _; ring
      rw [hsub, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]; simp
    rw [hq]
    calc
      ∑ l' ∈ Finset.univ.erase l, Γ l' l * (e_dst l' - e_dst l)
          ≤ ∑ l' ∈ Finset.univ.erase l, Γ l' l * (a_max - e_dst l) := by
            apply Finset.sum_le_sum; intro l' _
            exact mul_le_mul_of_nonneg_left (sub_le_sub_right (he_dst l').2 _) (hΓ_nonneg l' l)
      _ = (∑ l' ∈ Finset.univ.erase l, Γ l' l) * (a_max - e_dst l) := by rw [← Finset.sum_mul]
      _ ≤ (p_d / α) * (a_max - e_dst l) :=
          mul_le_mul_of_nonneg_right hoff (sub_nonneg.mpr (he_dst l).2)
      _ = (a_max - e_dst l) * (p_d / α) := mul_comm _ _
  · have hq : qLoss Γ e_src l = ∑ l' ∈ Finset.univ.erase l, Γ l' l * (e_src l - e_src l') := by
      unfold qLoss
      have hsub : e_src l - (∑ l' : Λ, Γ l' l * e_src l') =
          ∑ l' : Λ, Γ l' l * (e_src l - e_src l') := by
        calc
          e_src l - (∑ l' : Λ, Γ l' l * e_src l')
              = (∑ l' : Λ, Γ l' l) * e_src l - ∑ l' : Λ, Γ l' l * e_src l' := by rw [hΓ_col l, one_mul]
          _ = (∑ l' : Λ, Γ l' l * e_src l) - ∑ l' : Λ, Γ l' l * e_src l' := by rw [Finset.sum_mul]
          _ = ∑ l' : Λ, Γ l' l * (e_src l - e_src l') := by
              rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro l' _; ring
      rw [hsub, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]; simp
    rw [hq]
    calc
      ∑ l' ∈ Finset.univ.erase l, Γ l' l * (e_src l - e_src l')
          ≤ ∑ l' ∈ Finset.univ.erase l, Γ l' l * e_src l := by
            apply Finset.sum_le_sum; intro l' _
            apply mul_le_mul_of_nonneg_left _ (hΓ_nonneg l' l)
            linarith [(he_src l').1]
      _ = (∑ l' ∈ Finset.univ.erase l, Γ l' l) * e_src l := by rw [← Finset.sum_mul]
      _ ≤ (p_d / α) * e_src l := mul_le_mul_of_nonneg_right hoff (he_src l).1
      _ = e_src l * (p_d / α) := mul_comm _ _

/-- **Work-Tolerant Triangle Noncontextuality Inequality (Zero Ontic Energy-Conservation Needed):**
    Even WITHOUT assuming energy conservation on any edge, the symmetrized loop circulation
    `C_sym = (C_dst + C_src_loss) / 2` obeys the exact telescoping bound
      `C_sym ≤ (3 / 2) * (a_max * p_d / α)`,
    equivalently `C_dst ≤ (3 / 2) * (a_max * p_d / α) + W_tot / 2`! -/
theorem triangle_nc_work_tolerant_bound (M : GeneralTriangleNCModel Λ) :
    M.C_sym ≤ (3 / 2) * (M.a_max * M.p_d / M.α) ∧
    M.C_dst ≤ (3 / 2) * (M.a_max * M.p_d / M.α) + M.W_tot / 2 := by
  have hmain : M.C_dst + M.C_src_loss ≤ 3 * (M.a_max * M.p_d / M.α) := by
    unfold C_dst C_src_loss
    have hcomb :
        ((∑ l : Λ, M.μ l * qGain M.Γ_AB M.eB l) + (∑ l : Λ, M.μ l * qGain M.Γ_BC M.eC l) +
          (∑ l : Λ, M.μ l * qGain M.Γ_CA M.eA l)) +
        ((∑ l : Λ, M.μ l * qLoss M.Γ_AB M.eA l) + (∑ l : Λ, M.μ l * qLoss M.Γ_BC M.eB l) +
          (∑ l : Λ, M.μ l * qLoss M.Γ_CA M.eC l)) =
        ∑ l : Λ, M.μ l * ((qGain M.Γ_AB M.eB l + qLoss M.Γ_AB M.eA l) +
          (qGain M.Γ_BC M.eC l + qLoss M.Γ_BC M.eB l) +
          (qGain M.Γ_CA M.eA l + qLoss M.Γ_CA M.eC l)) := by
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro l _; ring
    rw [hcomb]
    have hpt : ∀ l : Λ,
        M.μ l * ((qGain M.Γ_AB M.eB l + qLoss M.Γ_AB M.eA l) +
          (qGain M.Γ_BC M.eC l + qLoss M.Γ_BC M.eB l) +
          (qGain M.Γ_CA M.eA l + qLoss M.Γ_CA M.eC l)) ≤
        M.μ l * (3 * (M.a_max * (M.p_d / M.α))) := by
      intro l
      obtain ⟨gAB, lAB⟩ := edge_gain_and_loss_bounds M.Γ_AB M.Γ_AB_star M.Γ_AB_C M.eA M.eB
        M.a_max M.α M.p_d M.hα_pos M.hα_le M.hpd_nonneg M.heA M.heB M.hAB_nonneg M.hAB_col
        M.hABs_nonneg M.hABC_nonneg M.hABC_col M.hAB_sr l
      obtain ⟨gBC, lBC⟩ := edge_gain_and_loss_bounds M.Γ_BC M.Γ_BC_star M.Γ_BC_C M.eB M.eC
        M.a_max M.α M.p_d M.hα_pos M.hα_le M.hpd_nonneg M.heB M.heC M.hBC_nonneg M.hBC_col
        M.hBCs_nonneg M.hBCC_nonneg M.hBCC_col M.hBC_sr l
      obtain ⟨gCA, lCA⟩ := edge_gain_and_loss_bounds M.Γ_CA M.Γ_CA_star M.Γ_CA_C M.eC M.eA
        M.a_max M.α M.p_d M.hα_pos M.hα_le M.hpd_nonneg M.heC M.heA M.hCA_nonneg M.hCA_col
        M.hCAs_nonneg M.hCAC_nonneg M.hCAC_col M.hCA_sr l
      apply mul_le_mul_of_nonneg_left _ (M.hμ_nonneg l)
      linarith
    calc
      ∑ l : Λ, M.μ l * ((qGain M.Γ_AB M.eB l + qLoss M.Γ_AB M.eA l) +
          (qGain M.Γ_BC M.eC l + qLoss M.Γ_BC M.eB l) +
          (qGain M.Γ_CA M.eA l + qLoss M.Γ_CA M.eC l))
          ≤ ∑ l : Λ, M.μ l * (3 * (M.a_max * (M.p_d / M.α))) := Finset.sum_le_sum fun l _ => hpt l
      _ = (∑ l : Λ, M.μ l) * (3 * (M.a_max * (M.p_d / M.α))) := by rw [← Finset.sum_mul]
      _ = 3 * (M.a_max * M.p_d / M.α) := by rw [M.hμ_sum, one_mul]; ring
  unfold C_sym W_tot
  constructor <;> linarith

end GeneralTriangleNCModel

#print axioms GeneralTriangleNCModel.triangle_nc_work_tolerant_bound

/-! ## Explicit Physical-State Scope (`ρ` vs Deviation Matrix `Δρ`) & Purity Threshold `ε*`

  **CRITICAL PHYSICAL-STATE SCOPE NOTICE:**
  Every noncontextuality inequality in this module (`comar_theorem1`, `brox_triangle_unsharp_bound`,
  `brox_triangle_sharp_bound`, `triangle_nc_work_tolerant_bound`) applies **STRICTLY** to the full
  physical lab-frame state `ρ = (1 - ε) * (I / 8) + ε * ρ_eff` with full energy range `a_max = 1`,
  whose operational statistics `p(k | M, T, P)` are the real lab-frame measurement probabilities.
  It does **NOT** apply to the rescaled NMR deviation matrix `Δρ` (or effective state `ρ_eff` divided
  by the thermal Boltzmann polarization `ε`).

  Audit of `ThermalPenrose/Results/`:
  - `Stage1Cert`, `Stage2Cert`, `Stage2bCert`, `Stage2cCert`, `Stage2dCert`, `Stage3Cert`, `Stage4Cert`
    certify only effective deviation-matrix dynamics (`IsConductancePotentialFlow` cyclic-sign
    obstruction in `Obstruction.lean` / `MethodSpec.lean`).
  - ZERO noncontextuality theorems from `ComarContextuality.lean` have been instantiated on `Δρ`
    or on any room-temperature NMR dataset.
-/

/-- **Necessary Lab-Frame Purity Threshold `ε*` for a Work-Tolerant Triangle NC Violation:**
    For a physical lab-frame state `ρ = (1 - ε)(I / 8) + ε ρ_eff` whose unital exchange dynamics
    yield lab-frame circulation `C_sym_lab = ε * C_sym_eff` (`C_sym_eff > 0`), violating the
    work-tolerant Triangle Noncontextuality bound `(3/2) * (a_max * p_d / α)` strictly requires
      `ε > (3 / 2) * (a_max * p_d / α) / C_sym_eff`. -/
theorem lab_frame_purity_threshold_unsharp
    {ε C_sym_eff a_max p_d α : ℝ}
    (hC_pos : 0 < C_sym_eff)
    (hviol : (3 / 2) * (a_max * p_d / α) < ε * C_sym_eff) :
    ((3 / 2) * (a_max * p_d / α)) / C_sym_eff < ε := by
  exact (div_lt_iff₀ hC_pos).mpr hviol

/-- **Necessary Lab-Frame Purity Threshold `ε*_sharp` (Sharp Ontic Energies):**
    Violating the sharp-energy Triangle NC bound `a_max * p_d / α` requires
      `ε > (a_max * p_d / α) / C_eff`. -/
theorem lab_frame_purity_threshold_sharp
    {ε C_eff a_max p_d α : ℝ}
    (hC_pos : 0 < C_eff)
    (hviol : a_max * p_d / α < ε * C_eff) :
    (a_max * p_d / α) / C_eff < ε := by
  exact (div_lt_iff₀ hC_pos).mpr hviol

/-- **Contrapositive Thermal-NMR Guard:** Whenever lab-frame polarization `ε` is at or below
    the threshold `ε* = (3/2) * (a_max * p_d / α) / C_sym_eff`, the physical lab-frame circulation
    `ε * C_sym_eff` satisfies the Triangle Noncontextuality bound (no NC violation!). -/
theorem below_purity_threshold_no_nc_violation
    {ε C_sym_eff a_max p_d α : ℝ}
    (hC_pos : 0 < C_sym_eff)
    (hbelow : ε ≤ ((3 / 2) * (a_max * p_d / α)) / C_sym_eff) :
    ε * C_sym_eff ≤ (3 / 2) * (a_max * p_d / α) := by
  exact (le_div_iff₀ hC_pos).mp hbelow

#print axioms lab_frame_purity_threshold_unsharp
#print axioms lab_frame_purity_threshold_sharp
#print axioms below_purity_threshold_no_nc_violation

/-! ## `k`-Step Divisible Composition Bound, Exact `3 Θ √δ` Noise-Tolerant Optimum,
        and Lab-Frame Total-Variation / Maximal-Epistemicity Theorem -/

/-- Column-stochastic `k`-fold Markov composition `Γ^k` on finite `Λ`. -/
def matMul {Λ : Type} [Fintype Λ] (A B : Λ → Λ → ℝ) (l' l : Λ) : ℝ :=
  ∑ m : Λ, A l' m * B m l

def matPow {Λ : Type} [Fintype Λ] [DecidableEq Λ] (Γ : Λ → Λ → ℝ) : ℕ → Λ → Λ → ℝ
  | 0, l', l => if l' = l then 1 else 0
  | k + 1, l', l => matMul Γ (matPow Γ k) l' l

lemma matPow_nonneg {Λ : Type} [Fintype Λ] [DecidableEq Λ] (Γ : Λ → Λ → ℝ)
    (hΓ : ∀ l' l, 0 ≤ Γ l' l) : ∀ k l' l, 0 ≤ matPow Γ k l' l
  | 0, l', l => by simp only [matPow]; split_ifs <;> norm_num
  | k + 1, l', l => by
      simp only [matPow, matMul]
      exact Finset.sum_nonneg fun m _ => mul_nonneg (hΓ l' m) (matPow_nonneg Γ hΓ k m l)

lemma matPow_col {Λ : Type} [Fintype Λ] [DecidableEq Λ] (Γ : Λ → Λ → ℝ)
    (hcol : ∀ l, ∑ l' : Λ, Γ l' l = 1) : ∀ k l, ∑ l' : Λ, matPow Γ k l' l = 1
  | 0, l => by simp [matPow]
  | k + 1, l => by
      simp only [matPow, matMul]
      rw [Finset.sum_comm]
      calc
        ∑ m : Λ, ∑ l' : Λ, Γ l' m * matPow Γ k m l
            = ∑ m : Λ, (∑ l' : Λ, Γ l' m) * matPow Γ k m l := by
              apply Finset.sum_congr rfl; intro m _; rw [← Finset.sum_mul]
        _ = ∑ m : Λ, matPow Γ k m l := by
              apply Finset.sum_congr rfl; intro m _; rw [hcol m, one_mul]
        _ = 1 := matPow_col Γ hcol k l

lemma diag_le_one_of_col {Λ : Type} [Fintype Λ] [DecidableEq Λ] (Γ : Λ → Λ → ℝ)
    (hnn : ∀ l' l, 0 ≤ Γ l' l) (hcol : ∀ l, ∑ l' : Λ, Γ l' l = 1) (l : Λ) :
    Γ l l ≤ 1 := by
  have hsub := Finset.single_le_sum (f := fun l' => Γ l' l) (fun x _ => hnn x l) (Finset.mem_univ l)
  linarith [hcol l]

/-- **Unmeasured `k`-Step Divisible Escape Union Bound:**
    If each elementary step `Γ` has off-diagonal escape mass `1 - Γ(l|l) ≤ r` (e.g. `r = p_d_step / α`),
    then its `k`-fold unmeasured composition `Γ^k` obeys `∑_{l' ≠ l} Γ^k(l'|l) ≤ k * r` for every `l`! -/
lemma matPow_offdiag_le {Λ : Type} [Fintype Λ] [DecidableEq Λ] (Γ : Λ → Λ → ℝ)
    (hnn : ∀ l' l, 0 ≤ Γ l' l) (hcol : ∀ l, ∑ l' : Λ, Γ l' l = 1) (r : ℝ)
    (hstep : ∀ l, ∑ l' ∈ Finset.univ.erase l, Γ l' l ≤ r) :
    ∀ k l, ∑ l' ∈ Finset.univ.erase l, matPow Γ k l' l ≤ (k : ℝ) * r
  | 0, l => by
      have h0 : ∑ l' ∈ Finset.univ.erase l, matPow Γ 0 l' l = 0 := by
        apply Finset.sum_eq_zero; intro l' hl'
        have hne : l' ≠ l := (Finset.mem_erase.mp hl').1
        simp [matPow, hne]
      rw [h0]; simp
  | k + 1, l => by
      have hcol_kp1 := matPow_col Γ hcol (k + 1) l
      have hcol_k := matPow_col Γ hcol k l
      have hcol_1 := hcol l
      have hoff_kp1 : ∑ l' ∈ Finset.univ.erase l, matPow Γ (k + 1) l' l = 1 - matPow Γ (k + 1) l l := by
        have := Finset.add_sum_erase Finset.univ (fun l' => matPow Γ (k + 1) l' l) (Finset.mem_univ l)
        linarith
      have hoff_k : ∑ l' ∈ Finset.univ.erase l, matPow Γ k l' l = 1 - matPow Γ k l l := by
        have := Finset.add_sum_erase Finset.univ (fun l' => matPow Γ k l' l) (Finset.mem_univ l)
        linarith
      have hoff_1 : ∑ l' ∈ Finset.univ.erase l, Γ l' l = 1 - Γ l l := by
        have := Finset.add_sum_erase Finset.univ (fun l' => Γ l' l) (Finset.mem_univ l)
        linarith
      have hdiag_ge : Γ l l * matPow Γ k l l ≤ matPow Γ (k + 1) l l := by
        simp only [matPow, matMul]
        exact Finset.single_le_sum (f := fun m => Γ l m * matPow Γ k m l)
          (fun m _ => mul_nonneg (hnn l m) (matPow_nonneg Γ hnn k m l)) (Finset.mem_univ l)
      have hΓ_le1 : Γ l l ≤ 1 := diag_le_one_of_col Γ hnn hcol l
      have hΓ_nn : 0 ≤ Γ l l := hnn l l
      have hih : 1 - matPow Γ k l l ≤ (k : ℝ) * r := by
        rw [← hoff_k]; exact matPow_offdiag_le Γ hnn hcol r hstep k l
      have h1 : 1 - Γ l l ≤ r := by rw [← hoff_1]; exact hstep l
      have h1mk_nn : 0 ≤ 1 - matPow Γ k l l := by
        rw [← hoff_k]
        exact Finset.sum_nonneg fun x _ => matPow_nonneg Γ hnn k x l
      have hprod : Γ l l * (1 - matPow Γ k l l) ≤ 1 * ((k : ℝ) * r) :=
        mul_le_mul hΓ_le1 hih h1mk_nn (by norm_num)
      rw [hoff_kp1]
      push_cast
      nlinarith

/-- Helper: given any column-stochastic `Γ` with off-diagonal mass bounded by `R`,
    both gain and loss obey the telescoping bounds `(a_max - e_dst) * R` and `e_src * R`. -/
private lemma edge_gain_loss_of_offdiag {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (Γ : Λ → Λ → ℝ) (e_src e_dst : Λ → ℝ) (a_max R : ℝ)
    (he_src : ∀ l, 0 ≤ e_src l ∧ e_src l ≤ a_max)
    (he_dst : ∀ l, 0 ≤ e_dst l ∧ e_dst l ≤ a_max)
    (hΓ_nn : ∀ l' l, 0 ≤ Γ l' l) (hΓ_col : ∀ l, ∑ l' : Λ, Γ l' l = 1)
    (hoff : ∀ l, ∑ l' ∈ Finset.univ.erase l, Γ l' l ≤ R) (l : Λ) :
    GeneralTriangleNCModel.qGain Γ e_dst l ≤ (a_max - e_dst l) * R ∧
    GeneralTriangleNCModel.qLoss Γ e_src l ≤ e_src l * R ∧
    -(e_dst l * R) ≤ GeneralTriangleNCModel.qGain Γ e_dst l ∧
    -((a_max - e_src l) * R) ≤ GeneralTriangleNCModel.qLoss Γ e_src l := by
  have hqg : GeneralTriangleNCModel.qGain Γ e_dst l =
      ∑ l' ∈ Finset.univ.erase l, Γ l' l * (e_dst l' - e_dst l) := by
    unfold GeneralTriangleNCModel.qGain
    have hsub : (∑ l' : Λ, Γ l' l * e_dst l') - e_dst l =
        ∑ l' : Λ, Γ l' l * (e_dst l' - e_dst l) := by
      calc
        (∑ l' : Λ, Γ l' l * e_dst l') - e_dst l
            = (∑ l' : Λ, Γ l' l * e_dst l') - (∑ l' : Λ, Γ l' l) * e_dst l := by rw [hΓ_col l, one_mul]
        _ = (∑ l' : Λ, Γ l' l * e_dst l') - ∑ l' : Λ, Γ l' l * e_dst l := by rw [Finset.sum_mul]
        _ = ∑ l' : Λ, Γ l' l * (e_dst l' - e_dst l) := by
            rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro l' _; ring
    rw [hsub, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]; simp
  have hql : GeneralTriangleNCModel.qLoss Γ e_src l =
      ∑ l' ∈ Finset.univ.erase l, Γ l' l * (e_src l - e_src l') := by
    unfold GeneralTriangleNCModel.qLoss
    have hsub : e_src l - (∑ l' : Λ, Γ l' l * e_src l') =
        ∑ l' : Λ, Γ l' l * (e_src l - e_src l') := by
      calc
        e_src l - (∑ l' : Λ, Γ l' l * e_src l')
            = (∑ l' : Λ, Γ l' l) * e_src l - ∑ l' : Λ, Γ l' l * e_src l' := by rw [hΓ_col l, one_mul]
        _ = (∑ l' : Λ, Γ l' l * e_src l) - ∑ l' : Λ, Γ l' l * e_src l' := by rw [Finset.sum_mul]
        _ = ∑ l' : Λ, Γ l' l * (e_src l - e_src l') := by
            rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro l' _; ring
    rw [hsub, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hqg]
    calc
      ∑ l' ∈ Finset.univ.erase l, Γ l' l * (e_dst l' - e_dst l)
          ≤ ∑ l' ∈ Finset.univ.erase l, Γ l' l * (a_max - e_dst l) :=
            Finset.sum_le_sum fun l' _ => mul_le_mul_of_nonneg_left (sub_le_sub_right (he_dst l').2 _) (hΓ_nn l' l)
      _ = (∑ l' ∈ Finset.univ.erase l, Γ l' l) * (a_max - e_dst l) := by rw [← Finset.sum_mul]
      _ ≤ R * (a_max - e_dst l) := mul_le_mul_of_nonneg_right (hoff l) (sub_nonneg.mpr (he_dst l).2)
      _ = (a_max - e_dst l) * R := mul_comm _ _
  · rw [hql]
    calc
      ∑ l' ∈ Finset.univ.erase l, Γ l' l * (e_src l - e_src l')
          ≤ ∑ l' ∈ Finset.univ.erase l, Γ l' l * e_src l :=
            Finset.sum_le_sum fun l' _ => mul_le_mul_of_nonneg_left (by linarith [(he_src l').1]) (hΓ_nn l' l)
      _ = (∑ l' ∈ Finset.univ.erase l, Γ l' l) * e_src l := by rw [← Finset.sum_mul]
      _ ≤ R * e_src l := mul_le_mul_of_nonneg_right (hoff l) (he_src l).1
      _ = e_src l * R := mul_comm _ _
  · rw [hqg]
    have h1 : ∑ l' ∈ Finset.univ.erase l, Γ l' l * (-e_dst l) ≤
        ∑ l' ∈ Finset.univ.erase l, Γ l' l * (e_dst l' - e_dst l) :=
      Finset.sum_le_sum fun l' _ => mul_le_mul_of_nonneg_left (by linarith [(he_dst l').1]) (hΓ_nn l' l)
    have h2 : -(e_dst l * R) ≤ ∑ l' ∈ Finset.univ.erase l, Γ l' l * (-e_dst l) := by
      rw [← Finset.sum_mul]
      have hm := mul_le_mul_of_nonneg_right (hoff l) (he_dst l).1
      linarith
    exact le_trans h2 h1
  · rw [hql]
    have h1 : ∑ l' ∈ Finset.univ.erase l, Γ l' l * (-(a_max - e_src l)) ≤
        ∑ l' ∈ Finset.univ.erase l, Γ l' l * (e_src l - e_src l') :=
      Finset.sum_le_sum fun l' _ => mul_le_mul_of_nonneg_left (by linarith [(he_src l').2]) (hΓ_nn l' l)
    have h2 : -((a_max - e_src l) * R) ≤ ∑ l' ∈ Finset.univ.erase l, Γ l' l * (-(a_max - e_src l)) := by
      rw [← Finset.sum_mul]
      have hm := mul_le_mul_of_nonneg_right (hoff l) (sub_nonneg.mpr (he_src l).2)
      linarith
    exact le_trans h2 h1

/-- **Divisible `k`-Step Triangle Noncontextuality Inequality:**
    If each edge's evolution is the `k`-fold composition `Γ_e = matPow Γ_e_step k` of an
    elementary step obeying Comar stochastic reversibility `(α, p_d_step)` (so per-step escape
    `≤ p_d_step / α`), then even WITHOUT intermediate measurements or ontic energy conservation,
      `|C_sym(Γ^k)| ≤ (3 / 2) * k * (a_max * p_d_step / α)`. -/
theorem k_step_divisible_triangle_nc_bound {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (M : GeneralTriangleNCModel Λ) (k : ℕ) :
    let C_dst_k :=
      (∑ l : Λ, M.μ l * GeneralTriangleNCModel.qGain (matPow M.Γ_AB k) M.eB l) +
      (∑ l : Λ, M.μ l * GeneralTriangleNCModel.qGain (matPow M.Γ_BC k) M.eC l) +
      (∑ l : Λ, M.μ l * GeneralTriangleNCModel.qGain (matPow M.Γ_CA k) M.eA l)
    let C_src_k :=
      (∑ l : Λ, M.μ l * GeneralTriangleNCModel.qLoss (matPow M.Γ_AB k) M.eA l) +
      (∑ l : Λ, M.μ l * GeneralTriangleNCModel.qLoss (matPow M.Γ_BC k) M.eB l) +
      (∑ l : Λ, M.μ l * GeneralTriangleNCModel.qLoss (matPow M.Γ_CA k) M.eC l)
    |(C_dst_k + C_src_k) / 2| ≤ (3 / 2) * (k : ℝ) * (M.a_max * M.p_d / M.α) := by
  intro C_dst_k C_src_k
  have hoff_step : ∀ (Γ Γ_star Γ_C : Λ → Λ → ℝ),
      (∀ l' l, 0 ≤ Γ_star l' l) → (∀ l' l, 0 ≤ Γ_C l' l) → (∀ l, ∑ l' : Λ, Γ_C l' l = 1) →
      (∀ l' l, M.α * Γ l' l + (1 - M.α) * Γ_star l' l =
        (1 - M.p_d) * (if l' = l then (1 : ℝ) else 0) + M.p_d * Γ_C l' l) →
      ∀ l, ∑ l' ∈ Finset.univ.erase l, Γ l' l ≤ M.p_d / M.α := by
    intro Γ Γ_star Γ_C hsn hcn hcc hsr l
    have hpt : ∀ l' ∈ Finset.univ.erase l, Γ l' l ≤ (M.p_d / M.α) * Γ_C l' l := by
      intro l' hl'
      have hne : l' ≠ l := (Finset.mem_erase.mp hl').1
      have hs := hsr l' l
      simp only [ite_eq_right_iff.mpr (fun h => (hne h).elim), mul_zero, zero_add] at hs
      have hnn : 0 ≤ (1 - M.α) * Γ_star l' l := mul_nonneg (sub_nonneg.mpr M.hα_le) (hsn l' l)
      have hmul : M.α * Γ l' l ≤ M.p_d * Γ_C l' l := by linarith
      simpa [div_mul_eq_mul_div] using (le_div_iff₀' M.hα_pos).mpr hmul
    calc
      ∑ l' ∈ Finset.univ.erase l, Γ l' l
          ≤ ∑ l' ∈ Finset.univ.erase l, (M.p_d / M.α) * Γ_C l' l := Finset.sum_le_sum hpt
      _ = (M.p_d / M.α) * ∑ l' ∈ Finset.univ.erase l, Γ_C l' l := by rw [← Finset.mul_sum]
      _ ≤ (M.p_d / M.α) * ∑ l' : Λ, Γ_C l' l := by
          apply mul_le_mul_of_nonneg_left _ (div_nonneg M.hpd_nonneg M.hα_pos.le)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset l Finset.univ)
            (fun x _ _ => hcn x l)
      _ = M.p_d / M.α := by rw [hcc l, mul_one]
  have hoff_AB := matPow_offdiag_le M.Γ_AB M.hAB_nonneg M.hAB_col (M.p_d / M.α)
    (hoff_step M.Γ_AB M.Γ_AB_star M.Γ_AB_C M.hABs_nonneg M.hABC_nonneg M.hABC_col M.hAB_sr) k
  have hoff_BC := matPow_offdiag_le M.Γ_BC M.hBC_nonneg M.hBC_col (M.p_d / M.α)
    (hoff_step M.Γ_BC M.Γ_BC_star M.Γ_BC_C M.hBCs_nonneg M.hBCC_nonneg M.hBCC_col M.hBC_sr) k
  have hoff_CA := matPow_offdiag_le M.Γ_CA M.hCA_nonneg M.hCA_col (M.p_d / M.α)
    (hoff_step M.Γ_CA M.Γ_CA_star M.Γ_CA_C M.hCAs_nonneg M.hCAC_nonneg M.hCAC_col M.hCA_sr) k
  let R : ℝ := (k : ℝ) * (M.p_d / M.α)
  have hcomb : (C_dst_k + C_src_k) / 2 =
      ∑ l : Λ, M.μ l * (((GeneralTriangleNCModel.qGain (matPow M.Γ_AB k) M.eB l +
        GeneralTriangleNCModel.qLoss (matPow M.Γ_AB k) M.eA l) +
        (GeneralTriangleNCModel.qGain (matPow M.Γ_BC k) M.eC l +
        GeneralTriangleNCModel.qLoss (matPow M.Γ_BC k) M.eB l) +
        (GeneralTriangleNCModel.qGain (matPow M.Γ_CA k) M.eA l +
        GeneralTriangleNCModel.qLoss (matPow M.Γ_CA k) M.eC l)) / 2) := by
    dsimp only [C_dst_k, C_src_k]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl; intro l _; ring
  have hpt : ∀ l : Λ,
      |((GeneralTriangleNCModel.qGain (matPow M.Γ_AB k) M.eB l +
        GeneralTriangleNCModel.qLoss (matPow M.Γ_AB k) M.eA l) +
        (GeneralTriangleNCModel.qGain (matPow M.Γ_BC k) M.eC l +
        GeneralTriangleNCModel.qLoss (matPow M.Γ_BC k) M.eB l) +
        (GeneralTriangleNCModel.qGain (matPow M.Γ_CA k) M.eA l +
        GeneralTriangleNCModel.qLoss (matPow M.Γ_CA k) M.eC l)) / 2| ≤ (3 / 2) * M.a_max * R := by
    intro l
    obtain ⟨gABu, lABu, gABl, lABl⟩ := edge_gain_loss_of_offdiag (matPow M.Γ_AB k) M.eA M.eB M.a_max R
      M.heA M.heB (matPow_nonneg M.Γ_AB M.hAB_nonneg k) (matPow_col M.Γ_AB M.hAB_col k) hoff_AB l
    obtain ⟨gBCu, lBCu, gBCl, lBCl⟩ := edge_gain_loss_of_offdiag (matPow M.Γ_BC k) M.eB M.eC M.a_max R
      M.heB M.heC (matPow_nonneg M.Γ_BC M.hBC_nonneg k) (matPow_col M.Γ_BC M.hBC_col k) hoff_BC l
    obtain ⟨gCAu, lCAu, gCAl, lCAl⟩ := edge_gain_loss_of_offdiag (matPow M.Γ_CA k) M.eC M.eA M.a_max R
      M.heC M.heA (matPow_nonneg M.Γ_CA M.hCA_nonneg k) (matPow_col M.Γ_CA M.hCA_col k) hoff_CA l
    rw [abs_le]
    constructor <;> linarith
  rw [hcomb]
  calc
    |∑ l : Λ, M.μ l * (((GeneralTriangleNCModel.qGain (matPow M.Γ_AB k) M.eB l +
        GeneralTriangleNCModel.qLoss (matPow M.Γ_AB k) M.eA l) +
        (GeneralTriangleNCModel.qGain (matPow M.Γ_BC k) M.eC l +
        GeneralTriangleNCModel.qLoss (matPow M.Γ_BC k) M.eB l) +
        (GeneralTriangleNCModel.qGain (matPow M.Γ_CA k) M.eA l +
        GeneralTriangleNCModel.qLoss (matPow M.Γ_CA k) M.eC l)) / 2)|
        ≤ ∑ l : Λ, |M.μ l * (((GeneralTriangleNCModel.qGain (matPow M.Γ_AB k) M.eB l +
            GeneralTriangleNCModel.qLoss (matPow M.Γ_AB k) M.eA l) +
            (GeneralTriangleNCModel.qGain (matPow M.Γ_BC k) M.eC l +
            GeneralTriangleNCModel.qLoss (matPow M.Γ_BC k) M.eB l) +
            (GeneralTriangleNCModel.qGain (matPow M.Γ_CA k) M.eA l +
            GeneralTriangleNCModel.qLoss (matPow M.Γ_CA k) M.eC l)) / 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l : Λ, M.μ l * ((3 / 2) * M.a_max * R) := by
          apply Finset.sum_le_sum; intro l _
          rw [abs_mul, abs_of_nonneg (M.hμ_nonneg l)]
          exact mul_le_mul_of_nonneg_left (hpt l) (M.hμ_nonneg l)
    _ = (∑ l : Λ, M.μ l) * ((3 / 2) * M.a_max * R) := by rw [← Finset.sum_mul]
    _ = (3 / 2) * (k : ℝ) * (M.a_max * M.p_d / M.α) := by rw [M.hμ_sum, one_mul]; dsimp only [R]; ring

/-- **Exact Noise-Tolerant `k`-Step Divisible Bound Optimum (`3 Θ √δ`):**
    When each sub-step has disturbance `p_d_step = sin²(Θ / (2k)) + δ` (unitary angle `Θ / k` plus
    per-step noise `δ > 0`), the `k`-step Triangle NC bound `3 k (sin²(Θ / (2k)) + δ)` satisfies:
    1. Upper bound via `sin²(x) ≤ x²`: `3 k (sin²(Θ / (2k)) + δ) ≤ 3 k (Θ² / (4k²) + δ)`.
    2. Exact global AM-GM floor over all real `k > 0`: `3 Θ √δ ≤ 3 k (Θ² / (4k²) + δ)`,
       achieved with exact equality at `k* = Θ / (2 √δ)`.
    3. For any integer `k ≥ 1` with `Θ / (2 √δ) ≤ k ≤ Θ / (2 √δ) + 1`, the achievable integer-step
       bound satisfies `3 k (sin²(Θ / (2k)) + δ) ≤ 3 Θ √δ + 3 δ`. -/
theorem noisy_divisible_bound_optimum {Θ δ : ℝ} (hΘ : 0 ≤ Θ) (hδ : 0 < δ) :
    (∀ k : ℝ, 0 < k →
      3 * k * (Real.sin (Θ / (2 * k)) ^ 2 + δ) ≤ 3 * k * (Θ ^ 2 / (4 * k ^ 2) + δ)) ∧
    (∀ k : ℝ, 0 < k →
      3 * Θ * Real.sqrt δ ≤ 3 * k * (Θ ^ 2 / (4 * k ^ 2) + δ)) ∧
    (0 < Θ →
      let k_star := Θ / (2 * Real.sqrt δ)
      3 * k_star * (Θ ^ 2 / (4 * k_star ^ 2) + δ) = 3 * Θ * Real.sqrt δ) ∧
    (∀ k : ℝ, Θ / (2 * Real.sqrt δ) ≤ k → k ≤ Θ / (2 * Real.sqrt δ) + 1 → 0 < k →
      3 * k * (Real.sin (Θ / (2 * k)) ^ 2 + δ) ≤ 3 * Θ * Real.sqrt δ + 3 * δ) := by
  have hsq : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
  have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hsin_ub : ∀ k : ℝ, 0 < k →
      3 * k * (Real.sin (Θ / (2 * k)) ^ 2 + δ) ≤ 3 * k * (Θ ^ 2 / (4 * k ^ 2) + δ) := by
    intro k hk
    have hsin : |Real.sin (Θ / (2 * k))| ≤ |Θ / (2 * k)| := Real.abs_sin_le_abs
    have hsin2 : Real.sin (Θ / (2 * k)) ^ 2 ≤ (Θ / (2 * k)) ^ 2 := by
      have := sq_le_sq.mpr hsin
      exact this
    have heq : (Θ / (2 * k)) ^ 2 = Θ ^ 2 / (4 * k ^ 2) := by ring
    rw [heq] at hsin2
    nlinarith
  refine ⟨hsin_ub, ?_, ?_, ?_⟩
  · intro k hk
    have hne : k ≠ 0 := hk.ne'
    have hsq_nn : 0 ≤ (Θ / (2 * k) - Real.sqrt δ) ^ 2 := sq_nonneg _
    have hexp : 3 * k * (Θ ^ 2 / (4 * k ^ 2) + δ) - 3 * Θ * Real.sqrt δ =
        3 * k * (Θ / (2 * k) - Real.sqrt δ) ^ 2 := by
      field_simp [hne]
      nlinarith [hsq]
    nlinarith
  · intro hΘp
    dsimp only
    have hne : Θ ≠ 0 := hΘp.ne'
    have hne2 : Real.sqrt δ ≠ 0 := hsqrt_pos.ne'
    field_simp [hne, hne2]
    nlinarith [hsq]
  · intro k hlo hhi hk
    have h1 := hsin_ub k hk
    have hne : k ≠ 0 := hk.ne'
    have hne2 : Real.sqrt δ ≠ 0 := hsqrt_pos.ne'
    have hmul : Θ ≤ 2 * k * Real.sqrt δ := by
      have := (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt δ)).mp hlo
      linarith
    have hterm1 : 3 * Θ ^ 2 / (4 * k) ≤ (3 / 2) * Θ * Real.sqrt δ := by
      rw [div_le_iff₀ (by positivity : 0 < 4 * k)]
      nlinarith
    have hterm2 : 3 * k * δ ≤ (3 / 2) * Θ * Real.sqrt δ + 3 * δ := by
      have hmul2 : 2 * k * Real.sqrt δ ≤ Θ + 2 * Real.sqrt δ := by
        have h' : k * (2 * Real.sqrt δ) ≤ (Θ / (2 * Real.sqrt δ) + 1) * (2 * Real.sqrt δ) :=
          mul_le_mul_of_nonneg_right hhi (by positivity)
        have hsimp : (Θ / (2 * Real.sqrt δ) + 1) * (2 * Real.sqrt δ) = Θ + 2 * Real.sqrt δ := by
          field_simp [hne2]
        linarith
      have hmul3 := mul_le_mul_of_nonneg_right hmul2 hsqrt_pos.le
      nlinarith [hsq]
    have hrewrite : 3 * k * (Θ ^ 2 / (4 * k ^ 2) + δ) = 3 * Θ ^ 2 / (4 * k) + 3 * k * δ := by
      field_simp [hne]
    linarith

/-- Total variation distance `TV(μ₁, μ₂) = (1/2) ∑_λ |μ₁(λ) - μ₂(λ)|` on finite `Λ`. -/
noncomputable def totalVariation {Λ : Type} [Fintype Λ] (μ₁ μ₂ : Λ → ℝ) : ℝ :=
  (∑ l : Λ, |μ₁ l - μ₂ l|) / 2

/-- **Lab-Frame Total-Variation / Maximal-Epistemicity Triangle NC Inequality (ZERO `ρ_eff` Extrapolation!):**
    For ANY two actually-prepared distributions `μ₁, μ₂` on the same transformation-NC model
    `M` (no ontic energy-conservation assumption, no extension to unprepared pure states `ρ_eff`!),
      `|C_sym(μ₁) - C_sym(μ₂)| / 2 ≤ TV(μ₁, μ₂) * (3 / 2) * (a_max * p_d / α)`.
    Consequently, any maximally-epistemic model (`TV(μ₁, μ₂) ≤ D_op(ρ₁, ρ₂)`) satisfies
    `ε`-independent violation whenever `|C_sym_lab(ρ₁) - C_sym_lab(ρ₂)| / (2 D_op(ρ₁, ρ₂)) > (3/2)(a_max p_d / α)`. -/
theorem triangle_nc_tv_bound {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (M : GeneralTriangleNCModel Λ) (μ₁ μ₂ : Λ → ℝ) :
    let cSym (l : Λ) : ℝ :=
      ((GeneralTriangleNCModel.qGain M.Γ_AB M.eB l + GeneralTriangleNCModel.qLoss M.Γ_AB M.eA l) +
       (GeneralTriangleNCModel.qGain M.Γ_BC M.eC l + GeneralTriangleNCModel.qLoss M.Γ_BC M.eB l) +
       (GeneralTriangleNCModel.qGain M.Γ_CA M.eA l + GeneralTriangleNCModel.qLoss M.Γ_CA M.eC l)) / 2
    |((∑ l : Λ, μ₁ l * cSym l) - (∑ l : Λ, μ₂ l * cSym l))| / 2 ≤
      totalVariation μ₁ μ₂ * ((3 / 2) * (M.a_max * M.p_d / M.α)) := by
  intro cSym
  have hoff_step : ∀ (Γ Γ_star Γ_C : Λ → Λ → ℝ),
      (∀ l' l, 0 ≤ Γ_star l' l) → (∀ l' l, 0 ≤ Γ_C l' l) → (∀ l, ∑ l' : Λ, Γ_C l' l = 1) →
      (∀ l' l, M.α * Γ l' l + (1 - M.α) * Γ_star l' l =
        (1 - M.p_d) * (if l' = l then (1 : ℝ) else 0) + M.p_d * Γ_C l' l) →
      ∀ l, ∑ l' ∈ Finset.univ.erase l, Γ l' l ≤ M.p_d / M.α := by
    intro Γ Γ_star Γ_C hsn hcn hcc hsr l
    have hpt : ∀ l' ∈ Finset.univ.erase l, Γ l' l ≤ (M.p_d / M.α) * Γ_C l' l := by
      intro l' hl'
      have hne : l' ≠ l := (Finset.mem_erase.mp hl').1
      have hs := hsr l' l
      simp only [ite_eq_right_iff.mpr (fun h => (hne h).elim), mul_zero, zero_add] at hs
      have hnn : 0 ≤ (1 - M.α) * Γ_star l' l := mul_nonneg (sub_nonneg.mpr M.hα_le) (hsn l' l)
      have hmul : M.α * Γ l' l ≤ M.p_d * Γ_C l' l := by linarith
      simpa [div_mul_eq_mul_div] using (le_div_iff₀' M.hα_pos).mpr hmul
    calc
      ∑ l' ∈ Finset.univ.erase l, Γ l' l
          ≤ ∑ l' ∈ Finset.univ.erase l, (M.p_d / M.α) * Γ_C l' l := Finset.sum_le_sum hpt
      _ = (M.p_d / M.α) * ∑ l' ∈ Finset.univ.erase l, Γ_C l' l := by rw [← Finset.mul_sum]
      _ ≤ (M.p_d / M.α) * ∑ l' : Λ, Γ_C l' l := by
          apply mul_le_mul_of_nonneg_left _ (div_nonneg M.hpd_nonneg M.hα_pos.le)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset l Finset.univ)
            (fun x _ _ => hcn x l)
      _ = M.p_d / M.α := by rw [hcc l, mul_one]
  have hoff_AB := hoff_step M.Γ_AB M.Γ_AB_star M.Γ_AB_C M.hABs_nonneg M.hABC_nonneg M.hABC_col M.hAB_sr
  have hoff_BC := hoff_step M.Γ_BC M.Γ_BC_star M.Γ_BC_C M.hBCs_nonneg M.hBCC_nonneg M.hBCC_col M.hBC_sr
  have hoff_CA := hoff_step M.Γ_CA M.Γ_CA_star M.Γ_CA_C M.hCAs_nonneg M.hCAC_nonneg M.hCAC_col M.hCA_sr
  let B : ℝ := (3 / 2) * (M.a_max * M.p_d / M.α)
  have hc_bound : ∀ l : Λ, |cSym l| ≤ B := by
    intro l
    obtain ⟨gABu, lABu, gABl, lABl⟩ := edge_gain_loss_of_offdiag M.Γ_AB M.eA M.eB M.a_max (M.p_d / M.α)
      M.heA M.heB M.hAB_nonneg M.hAB_col hoff_AB l
    obtain ⟨gBCu, lBCu, gBCl, lBCl⟩ := edge_gain_loss_of_offdiag M.Γ_BC M.eB M.eC M.a_max (M.p_d / M.α)
      M.heB M.heC M.hBC_nonneg M.hBC_col hoff_BC l
    obtain ⟨gCAu, lCAu, gCAl, lCAl⟩ := edge_gain_loss_of_offdiag M.Γ_CA M.eC M.eA M.a_max (M.p_d / M.α)
      M.heC M.heA M.hCA_nonneg M.hCA_col hoff_CA l
    dsimp only [cSym, B]
    have hmul_eq : M.a_max * (M.p_d / M.α) = M.a_max * M.p_d / M.α := by ring
    rw [abs_le]
    constructor <;> linarith
  have hdiff : (∑ l : Λ, μ₁ l * cSym l) - (∑ l : Λ, μ₂ l * cSym l) =
      ∑ l : Λ, (μ₁ l - μ₂ l) * cSym l := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro l _; ring
  have hsum_le : |∑ l : Λ, (μ₁ l - μ₂ l) * cSym l| ≤ (∑ l : Λ, |μ₁ l - μ₂ l|) * B := by
    calc
      |∑ l : Λ, (μ₁ l - μ₂ l) * cSym l|
          ≤ ∑ l : Λ, |(μ₁ l - μ₂ l) * cSym l| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ l : Λ, |μ₁ l - μ₂ l| * |cSym l| := by
            apply Finset.sum_congr rfl; intro l _; exact abs_mul _ _
      _ ≤ ∑ l : Λ, |μ₁ l - μ₂ l| * B :=
            Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hc_bound l) (abs_nonneg _)
      _ = (∑ l : Λ, |μ₁ l - μ₂ l|) * B := by rw [← Finset.sum_mul]
  rw [hdiff]
  unfold totalVariation
  dsimp only [B] at hsum_le
  linarith

#print axioms matPow_offdiag_le
#print axioms k_step_divisible_triangle_nc_bound
#print axioms noisy_divisible_bound_optimum
#print axioms triangle_nc_tv_bound

end ThermalPenrose
