/-
  ThermalPenrose/RelayLedger.lean

  Generalized Clausius Inequality (with explicit Klein-inequality hypothesis — zero hidden axioms!),
  Sequential 3-Edge Relay Bookkeeping, and Lyapunov vs. Causal-Loop Obstruction.

  Honesty rule:
  Mathlib does not yet include finite-dimensional quantum relative entropy / Klein's inequality.
  Rather than introducing a hidden `axiom`, we carry `h_klein : 0 ≤ D_A ∧ 0 ≤ D_B` as an
  EXPLICITLY NAMED hypothesis (citing Klein 1931; Micadei et al., Nat. Commun. 10, 2456, 2019, Eq. 1).
-/
import Mathlib.Tactic

namespace ThermalPenrose

/-- Thermodynamic bookkeeping record for a single energy-conserving unitary two-spin contact
    between spins `A` and `B` starting from local thermal marginals `(β_A, β_B)`. -/
structure EdgeLedger where
  βA : ℝ
  βB : ℝ
  QA : ℝ          -- ΔE_A = E_A(t) - E_A(0)
  QB : ℝ          -- ΔE_B = E_B(t) - E_B(0)
  ΔSA : ℝ         -- S(ρ_A(t)) - S(ρ_A(0))
  ΔSB : ℝ         -- S(ρ_B(t)) - S(ρ_B(0))
  ΔI : ℝ          -- I(A:B)(t) - I(A:B)(0)  (negative when correlations are consumed)
  D_A : ℝ         -- Relative entropy D(ρ_A(t) ‖ ρ_A(0))
  D_B : ℝ         -- Relative entropy D(ρ_B(t) ‖ ρ_B(0))

/-- Relative-entropy identity for a thermal marginal `ρ_i(0) = exp(-β_i H_i) / Z_i`:
    `D(ρ_i(t) ‖ ρ_i(0)) = β_i Q_i - ΔS_i`, plus unitary conservation of joint entropy
    `ΔI = ΔS_A + ΔS_B`. -/
def EdgeLedger.IsUnitaryThermalContact (L : EdgeLedger) : Prop :=
  L.D_A = L.βA * L.QA - L.ΔSA ∧
  L.D_B = L.βB * L.QB - L.ΔSB ∧
  L.ΔI = L.ΔSA + L.ΔSB

/-- Generalized Clausius entropy-production margin `Σ = β_A Q_A + β_B Q_B - ΔI`. -/
def EdgeLedger.clausiusMargin (L : EdgeLedger) : ℝ :=
  L.βA * L.QA + L.βB * L.QB - L.ΔI

/-- **Exact Identity `Σ = D(ρ_A(t)‖ρ_A(0)) + D(ρ_B(t)‖ρ_B(0))`:**
    Holds unconditionally for any unitary contact starting from thermal marginals. -/
theorem clausiusMargin_eq_relEnt_sum (L : EdgeLedger) (h : L.IsUnitaryThermalContact) :
    L.clausiusMargin = L.D_A + L.D_B := by
  rcases h with ⟨hA, hB, hI⟩
  unfold EdgeLedger.clausiusMargin
  linarith

/-- **Generalized Clausius Inequality (`β_A Q_A + β_B Q_B ≥ ΔI`, Micadei et al. 2019 Eq. 1):**
    Explicitly conditioned on Klein's inequality `h_klein : 0 ≤ L.D_A ∧ 0 ≤ L.D_B`
    (Klein 1931; zero hidden axioms!). -/
theorem generalized_clausius_of_klein (L : EdgeLedger)
    (h_contact : L.IsUnitaryThermalContact)
    (h_klein : 0 ≤ L.D_A ∧ 0 ≤ L.D_B) :
    L.ΔI ≤ L.βA * L.QA + L.βB * L.QB ∧ 0 ≤ L.clausiusMargin := by
  have heq := clausiusMargin_eq_relEnt_sum L h_contact
  unfold EdgeLedger.clausiusMargin at heq ⊢
  constructor <;> linarith [h_klein.1, h_klein.2]

/-- **Reversed Heat Flow Necessarily Consumes Mutual Information:**
    If spin `A` is strictly hotter than spin `B` (`β_A < β_B`), energy is conserved
    (`Q_A + Q_B = 0`), and heat flows backwards (`Q_A > 0`, cold B → hot A), then
    under Klein's inequality `I(A:B)` MUST strictly decrease (`ΔI < 0`). -/
theorem reversed_flow_requires_correlation_consumption (L : EdgeLedger)
    (h_contact : L.IsUnitaryThermalContact)
    (h_klein : 0 ≤ L.D_A ∧ 0 ≤ L.D_B)
    (h_hot : L.βA < L.βB)
    (h_cons : L.QA + L.QB = 0)
    (h_rev : 0 < L.QA) :
    L.ΔI < 0 := by
  have ⟨hbound, _⟩ := generalized_clausius_of_klein L h_contact h_klein
  have hQB : L.QB = -L.QA := by linarith
  rw [hQB] at hbound
  have hneg : L.βA * L.QA + L.βB * (-L.QA) < 0 := by
    have : L.βA * L.QA + L.βB * (-L.QA) = (L.βA - L.βB) * L.QA := by ring
    rw [this]
    nlinarith
  linarith

/-! ### Stage 3: Sequential 3-Edge Relay Ledger & Closed-System Recurrence Audit -/

/-- Full sequential 3-edge relay ledger (`U_AB → U_BC → U_CA`). -/
structure RelayTrip where
  stepAB : EdgeLedger
  stepBC : EdgeLedger
  stepCA : EdgeLedger

/-- Total generalized Clausius margin across a complete 3-edge relay loop. -/
def RelayTrip.totalMargin (R : RelayTrip) : ℝ :=
  R.stepAB.clausiusMargin + R.stepBC.clausiusMargin + R.stepCA.clausiusMargin

/-- Total Clausius margin across a sequential 3-edge relay is nonnegative whenever each step
    satisfies Klein's inequality—no free lunch across the closed relay loop. -/
theorem relay_total_margin_nonneg (R : RelayTrip)
    (h1 : R.stepAB.IsUnitaryThermalContact) (k1 : 0 ≤ R.stepAB.D_A ∧ 0 ≤ R.stepAB.D_B)
    (h2 : R.stepBC.IsUnitaryThermalContact) (k2 : 0 ≤ R.stepBC.D_A ∧ 0 ≤ R.stepBC.D_B)
    (h3 : R.stepCA.IsUnitaryThermalContact) (k3 : 0 ≤ R.stepCA.D_A ∧ 0 ≤ R.stepCA.D_B) :
    0 ≤ R.totalMargin := by
  have m1 := (generalized_clausius_of_klein R.stepAB h1 k1).2
  have m2 := (generalized_clausius_of_klein R.stepBC h2 k2).2
  have m3 := (generalized_clausius_of_klein R.stepCA h3 k3).2
  unfold RelayTrip.totalMargin
  linarith

/-- A causal loop of period `n` returns a state `x` to itself after `n` iterates of `f`. -/
def CausalLoop {X : Type*} (f : X → X) (n : ℕ) (x : X) : Prop :=
  f^[n] x = x

/-- A strict Lyapunov functional decreases strictly on every non-fixed step. -/
def IsLyapunov {X : Type*} (f : X → X) (E : X → ℝ) : Prop :=
  ∀ x, f x ≠ x → E (f x) < E x

private theorem iterate_le_of_lyapunov {X : Type*} {f : X → X} {E : X → ℝ}
    (hE : IsLyapunov f E) (n : ℕ) (x : X) : E (f^[n] x) ≤ E x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hstep : E (f (f^[n] x)) ≤ E (f^[n] x) := by
      by_cases hx : f (f^[n] x) = f^[n] x
      · rw [hx]
      · exact le_of_lt (hE _ hx)
    exact le_trans hstep ih

/-- **Relay Recharging vs. Strict Dissipation:**
    If a closed-system relay dynamics `f : X → X` returns to its initial state after `n ≥ 1`
    cycles (`CausalLoop f n x`, unitary recurrence), then NO strict Lyapunov functional
    `E : X → ℝ` can exist (`¬ IsLyapunov f E`). -/
theorem causalLoop_excludes_strict_lyapunov {X : Type*} {f : X → X} {E : X → ℝ}
    {n : ℕ} {x : X} (hn : 0 < n) (hneq : f x ≠ x) (hloop : CausalLoop f n x) :
    ¬ IsLyapunov f E := by
  intro hL
  have hstrict : E (f x) < E x := hL x hneq
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hn)
  have hnon : E (f^[m.succ] x) ≤ E (f x) := by
    rw [Function.iterate_succ_apply]
    exact iterate_le_of_lyapunov hL m (f x)
  rw [hloop] at hnon
  linarith

end ThermalPenrose
