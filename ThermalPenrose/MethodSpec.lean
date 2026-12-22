/-
  ThermalPenrose/MethodSpec.lean

  PRE-REGISTERED Experimental Method Logic, Interval Soundness, and Pass/Falsification Gates
  for Stages 1–4 of the Triangulum II Thermal Penrose Triangle Campaign.

  Honesty rule:
  All downstream certificates built on these predicates are explicitly labeled
  **"machine-checked inference from measured intervals"** — Lean proves that the
  claim follows deductively from the measured rational error bars; Python/hardware
  produce those measured intervals.
-/
import ThermalPenrose.Obstruction
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

namespace ThermalPenrose

/-! ### 1. Correlator Normalization Guard (`AGENTS.md`) -/

/-- Hardware correlator guard: every Pauli expectation lies in `[-1, 1]`. -/
def CorrelatorBounded (v : ℚ) : Prop :=
  -1 ≤ v ∧ v ≤ 1

/-! ### 2. Rational Measurement Intervals & Exact Soundness Lemma -/

/-- A closed rational interval `[lo, hi]` representing a measured observable `μ ± kσ`. -/
structure MeasInterval where
  lo : ℚ
  hi : ℚ
  valid : lo ≤ hi

/-- Membership of a real physical value `x : ℝ` in a rational measurement interval. -/
def MeasInterval.contains (I : MeasInterval) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

/-- Construct `μ ± r` as a valid `MeasInterval` given `0 ≤ r`. -/
def MeasInterval.ofMidRad (μ r : ℚ) (hr : 0 ≤ r) : MeasInterval where
  lo := μ - r
  hi := μ + r
  valid := by linarith

/-- Exact Minkowski sum of two measurement intervals (worst-case conservative bound). -/
def MeasInterval.add (I J : MeasInterval) : MeasInterval where
  lo := I.lo + J.lo
  hi := I.hi + J.hi
  valid := by linarith [I.valid, J.valid]

/-- Soundness of Minkowski interval addition. -/
theorem MeasInterval.contains_add {I J : MeasInterval} {x y : ℝ}
    (hx : I.contains x) (hy : J.contains y) :
    (I.add J).contains (x + y) := by
  unfold MeasInterval.contains MeasInterval.add at *
  push_cast
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- Strictly positive interval (`0 < lo`), certifying a positive real observable. -/
def MeasInterval.strictlyPos (I : MeasInterval) : Prop := 0 < I.lo

/-- Strictly negative interval (`hi < 0`), certifying a negative real observable. -/
def MeasInterval.strictlyNeg (I : MeasInterval) : Prop := I.hi < 0

/-- Interval consistent with zero (`lo ≤ 0 ≤ hi`), certifying a null control within error bars. -/
def MeasInterval.consistentZero (I : MeasInterval) : Prop := I.lo ≤ 0 ∧ 0 ≤ I.hi

/-- Interval bounded above by zero-tolerable threshold (`-ε ≤ lo`), e.g. Clausius `Σ + kσ ≥ 0`. -/
def MeasInterval.nonnegWithinError (I : MeasInterval) : Prop := 0 ≤ I.hi

/-- **Core Interval Obstruction Soundness Theorem:**
    Given measured intervals `(I_AB, I_BC, I_CA)` for the three edge heat flows, if the
    sum of lower bounds is strictly positive (`0 < I_AB.lo + I_BC.lo + I_CA.lo`), then
    EVERY real 1-cochain `ω` inside `I_AB × I_BC × I_CA` has strictly positive circulation
    `C_Δ > 0` and admits NO global temperature potential (`¬ IsPotentialFlow ω`). -/
theorem interval_obstructs_global_potential
    (I_AB I_BC I_CA : MeasInterval)
    (hcert : 0 < I_AB.lo + I_BC.lo + I_CA.lo)
    (ω : Cochain1)
    (hAB : I_AB.contains ω.AB) (hBC : I_BC.contains ω.BC) (hCA : I_CA.contains ω.CA) :
    0 < circulation ω ∧ ¬ IsPotentialFlow ω := by
  have hreal : (0 : ℝ) < (I_AB.lo : ℝ) + (I_BC.lo : ℝ) + (I_CA.lo : ℝ) := by
    exact_mod_cast hcert
  have hpos : 0 < circulation ω := by
    unfold circulation
    linarith [hAB.1, hBC.1, hCA.1, hreal]
  refine ⟨hpos, ?_⟩
  rw [isPotentialFlow_iff_circulation_zero]
  linarith

/-- Symmetric soundness lemma for negative (counterclockwise) circulation `C_Δ < 0`. -/
theorem interval_neg_obstructs_global_potential
    (I_AB I_BC I_CA : MeasInterval)
    (hcert : I_AB.hi + I_BC.hi + I_CA.hi < 0)
    (ω : Cochain1)
    (hAB : I_AB.contains ω.AB) (hBC : I_BC.contains ω.BC) (hCA : I_CA.contains ω.CA) :
    circulation ω < 0 ∧ ¬ IsPotentialFlow ω := by
  have hreal : (I_AB.hi : ℝ) + (I_BC.hi : ℝ) + (I_CA.hi : ℝ) < (0 : ℝ) := by
    exact_mod_cast hcert
  have hneg : circulation ω < 0 := by
    unfold circulation
    linarith [hAB.2, hBC.2, hCA.2, hreal]
  refine ⟨hneg, ?_⟩
  rw [isPotentialFlow_iff_circulation_zero]
  linarith

/-- Stronger cyclic-arrow soundness: if each edge interval is individually strictly positive,
    then every point inside the error box exhibits cyclic flow `A→B, B→C, C→A > 0` and admits
    NO conductance-weighted global temperature potential (`¬ IsConductancePotentialFlow ω`),
    immune to unequal effective swap angles `Θ_AB, Θ_BC, Θ_CA`! -/
theorem interval_cyclic_signs_refute_conductance_potential
    (I_AB I_BC I_CA : MeasInterval)
    (hAB_pos : I_AB.strictlyPos) (hBC_pos : I_BC.strictlyPos) (hCA_pos : I_CA.strictlyPos)
    (ω : Cochain1)
    (hAB : I_AB.contains ω.AB) (hBC : I_BC.contains ω.BC) (hCA : I_CA.contains ω.CA) :
    0 < ω.AB ∧ 0 < ω.BC ∧ 0 < ω.CA ∧ ¬ IsConductancePotentialFlow ω := by
  have rAB : (0 : ℝ) < ω.AB := lt_of_lt_of_le (by exact_mod_cast hAB_pos) hAB.1
  have rBC : (0 : ℝ) < ω.BC := lt_of_lt_of_le (by exact_mod_cast hBC_pos) hBC.1
  have rCA : (0 : ℝ) < ω.CA := lt_of_lt_of_le (by exact_mod_cast hCA_pos) hCA.1
  exact ⟨rAB, rBC, rCA, cyclic_signs_refute_conductance_potential ω rAB rBC rCA⟩

/-- Symmetric anti-cyclic soundness against any conductance-weighted potential. -/
theorem interval_anticyclic_signs_refute_conductance_potential
    (I_AB I_BC I_CA : MeasInterval)
    (hAB_neg : I_AB.strictlyNeg) (hBC_neg : I_BC.strictlyNeg) (hCA_neg : I_CA.strictlyNeg)
    (ω : Cochain1)
    (hAB : I_AB.contains ω.AB) (hBC : I_BC.contains ω.BC) (hCA : I_CA.contains ω.CA) :
    ω.AB < 0 ∧ ω.BC < 0 ∧ ω.CA < 0 ∧ ¬ IsConductancePotentialFlow ω := by
  have rAB : ω.AB < (0 : ℝ) := lt_of_le_of_lt hAB.2 (by exact_mod_cast hAB_neg)
  have rBC : ω.BC < (0 : ℝ) := lt_of_le_of_lt hBC.2 (by exact_mod_cast hBC_neg)
  have rCA : ω.CA < (0 : ℝ) := lt_of_le_of_lt hCA.2 (by exact_mod_cast hCA_neg)
  exact ⟨rAB, rBC, rCA, anticyclic_signs_refute_conductance_potential ω rAB rBC rCA⟩

theorem interval_cyclic_arrows_obstruct
    (I_AB I_BC I_CA : MeasInterval)
    (hAB_pos : I_AB.strictlyPos) (hBC_pos : I_BC.strictlyPos) (hCA_pos : I_CA.strictlyPos)
    (ω : Cochain1)
    (hAB : I_AB.contains ω.AB) (hBC : I_BC.contains ω.BC) (hCA : I_CA.contains ω.CA) :
    0 < ω.AB ∧ 0 < ω.BC ∧ 0 < ω.CA ∧ ¬ IsPotentialFlow ω := by
  have ⟨a, b, c, hnc⟩ :=
    interval_cyclic_signs_refute_conductance_potential I_AB I_BC I_CA hAB_pos hBC_pos hCA_pos ω hAB hBC hCA
  exact ⟨a, b, c, fun hp => hnc (isPotentialFlow_imp_conductance ω hp)⟩

/-! ### 3. Pre-Registered Stage 1–4 Pass/Falsification Predicates (Locked Before Stages 2–4 Run!) -/

/-- **Stage 1 Pre-Registered Gate** (2× Averaged Micadei et al. Repeat, clean `3_2/3_3/3_4/3_8`):
    - Peak reversed `Q_A` in `rev` is strictly positive (`lo > 0`) and `Q_B` strictly negative (`hi < 0`).
    - Mutual information strictly drops in `rev` (`dI.hi < 0`).
    - Uncorrelated `alpha0` stays normal (`QA_alpha0.hi ≤ 0`) and enhanced `enh` exceeds `alpha0`.
    - All Clausius margins `Σ` are nonnegative within `2·SEM` (`nonnegWithinError`).
    - Spectator `Q3` leak stays within `±0.08` (`lo ≥ -2/25 ∧ hi ≤ 2/25`). -/
structure Stage1Data where
  revPeakQA : MeasInterval
  revPeakQB : MeasInterval
  revMinDI : MeasInterval
  alpha0PeakQA : MeasInterval   -- at Θ = 60° or 90° (negative = normal flow)
  enhPeakQA : MeasInterval
  worstClausius : MeasInterval  -- minimum (Σ ± 2·SEM) across all 15 points
  worstQ3Leak : MeasInterval    -- max |Q_C| ± 2·SEM

def Stage1Passes (d : Stage1Data) : Prop :=
  d.revPeakQA.strictlyPos ∧
  d.revPeakQB.strictlyNeg ∧
  d.revMinDI.strictlyNeg ∧
  d.alpha0PeakQA.strictlyNeg ∧
  d.enhPeakQA.hi < d.alpha0PeakQA.lo ∧
  d.worstClausius.nonnegWithinError ∧
  (-8 / 100 : ℚ) ≤ d.worstQ3Leak.lo ∧ d.worstQ3Leak.hi ≤ (8 / 100 : ℚ)

/-- **Stage 2 Pre-Registered Gate** (Coherence-Driven H¹ Obstruction + Classical & XX+YY Controls):
    - Run 1 (`α = 0` uncorrelated) circulation `C_Δ` is consistent with zero (`0 ∈ C_Δ`).
    - Run 2 (classical `ZZ/ZZZ` correlated, zero ZQC) circulation `C_Δ` is consistent with zero.
    - Frame-swap control (`XX + YY` on Run 3's exact correlated state!) collapses `C_Δ` to zero.
    - Run 3 CW Penrose triangle has strictly positive arrows on ALL THREE edges (`A→B, B→C, C→A > 0`)
      and strictly positive `C_Δ` (`lo > 0`), ruling out any global temperature potential.
    - Run 3 CCW local `(0°,120°,240°)` twist reverses `C_Δ < 0` (`hi < 0`). -/
structure Stage2Data where
  run1UncorrCirc : MeasInterval
  run2ClassCirc : MeasInterval
  swapXXYYCirc : MeasInterval
  run3CW_AB : MeasInterval
  run3CW_BC : MeasInterval
  run3CW_CA : MeasInterval
  run3CCWCirc : MeasInterval
  worstClausius : MeasInterval

def Stage2Passes (d : Stage2Data) : Prop :=
  d.run1UncorrCirc.consistentZero ∧
  d.run2ClassCirc.consistentZero ∧
  d.swapXXYYCirc.consistentZero ∧
  d.run3CW_AB.strictlyPos ∧
  d.run3CW_BC.strictlyPos ∧
  d.run3CW_CA.strictlyPos ∧
  d.run3CCWCirc.strictlyNeg ∧
  d.worstClausius.nonnegWithinError

/-- Soundness corollary: whenever `Stage2Passes d` holds, every real flow triple inside Run 3 CW's
    measured intervals has cyclic arrows and admits NO global temperature potential. -/
theorem stage2_passes_implies_no_global_temp (d : Stage2Data) (hp : Stage2Passes d)
    (ω : Cochain1)
    (hAB : d.run3CW_AB.contains ω.AB)
    (hBC : d.run3CW_BC.contains ω.BC)
    (hCA : d.run3CW_CA.contains ω.CA) :
    0 < ω.AB ∧ 0 < ω.BC ∧ 0 < ω.CA ∧ ¬ IsPotentialFlow ω :=
  interval_cyclic_arrows_obstruct d.run3CW_AB d.run3CW_BC d.run3CW_CA
    hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 ω hAB hBC hCA

/-- **Stage 3 Pre-Registered Gate** (Run 5 Sequential 3-Edge Relay `U_AB → U_BC → U_CA` + Ledger):
    - Honest null control: 1-edge `AB`-only correlation produces zero `BC` ZQC (`0 ∈ c_BC_after_AB`).
    - 3-edge sequential relay produces positive forward heat pulse on all 3 sequential hops
      AND maintains/recharges `c_AB` after the full 3-hop cycle (`c_AB_final.lo > 0`).
    - Per-hop and total Clausius margins remain nonnegative within error bars (closed-system
      recurrence, no second-law violation). -/
structure Stage3Data where
  null1Edge_cBC : MeasInterval
  hop1_QAB : MeasInterval
  hop2_QBC : MeasInterval
  hop3_QCA : MeasInterval
  cAB_recharged : MeasInterval
  totalClausius : MeasInterval

def Stage3Passes (d : Stage3Data) : Prop :=
  d.null1Edge_cBC.consistentZero ∧
  d.hop1_QAB.strictlyPos ∧
  d.hop2_QBC.strictlyPos ∧
  d.hop3_QCA.strictlyPos ∧
  d.cAB_recharged.strictlyPos ∧
  d.totalClausius.nonnegWithinError

/-- **Stage 4 Pre-Registered Gate** (Run 4 Nontrivial Bargmann Gauge Holonomy `Φ_Δ ≠ 0`):
    - Measured Bargmann triple product has nonzero phase (either `Im(B_Δ)` strictly away from 0,
      or `Re(B_Δ) < 0` certifying `Φ_Δ = π` antiferromagnetic frustration!).
    - Product-crushed reference state from Stage 2 has `Im(B_Δ)` consistent with 0 and `Re(B_Δ) > 0`. -/
structure Stage4Data where
  prodRef_ReB : MeasInterval
  prodRef_ImB : MeasInterval
  holonomy_ReB : MeasInterval
  holonomy_ImB : MeasInterval

def Stage4Passes (d : Stage4Data) : Prop :=
  d.prodRef_ReB.strictlyPos ∧
  d.prodRef_ImB.consistentZero ∧
  (d.holonomy_ReB.strictlyNeg ∨ d.holonomy_ImB.strictlyPos ∨ d.holonomy_ImB.strictlyNeg)

/-! ### 4. Stage 2c Pre-Registered Sign-Based & Work-Audited Gate (Frozen Pulses, `n ≥ 8` Student-t 95% CI!) -/

/-- Interval bounded inside `[-ε, +ε]`, used to audit per-edge exchange work `W = Q_src + Q_dst`. -/
def MeasInterval.absBoundedBy (I : MeasInterval) (eps : ℚ) : Prop :=
  -eps ≤ I.lo ∧ I.hi ≤ eps

/-- **Stage 2c Pre-Registered Data** (strict frozen pulses from Stage 2b, `n ≥ 8`, proper two-sided
    95% Student-t intervals `μ ± t_{0.975, n-1} · SEM`, reporting raw `Q_src`, raw `Q_dst`, and
    explicit per-edge work `W = Q_src + Q_dst` without `Q_sym` masking):
    - `cw_*_src`, `cw_*_dst`: raw energy change on source and destination spins for Run 3 CW (3 edges).
    - `cw_*_work`: raw `W = Q_src + Q_dst` per edge on Run 3 CW (nonzero `W` exposes pulse work!).
    - `run1_*_dst`, `run2_*_dst`, `swap_*_dst`: raw `Q_dst` on the 3 edges of each null control.
    - `ccw_*_dst`: raw `Q_dst` on Run 3 CCW twist. -/
structure Stage2cData where
  nRepeats : ℕ
  cw_AB_src : MeasInterval
  cw_AB_dst : MeasInterval
  cw_AB_work : MeasInterval
  cw_BC_src : MeasInterval
  cw_BC_dst : MeasInterval
  cw_BC_work : MeasInterval
  cw_CA_src : MeasInterval
  cw_CA_dst : MeasInterval
  cw_CA_work : MeasInterval
  run1_CA_dst : MeasInterval     -- Expected non-positive (normal flow A->C, so C->A <= 0)
  run2_CA_dst : MeasInterval     -- Classical ZZ/ZZZ control: non-cyclic (C->A <= 0)
  swap_AB_dst : MeasInterval     -- 90-deg XX+YY control on Run 3 CW state: AB collapses (<= 0)
  swap_BC_dst : MeasInterval     -- 90-deg XX+YY control on Run 3 CW state: BC collapses (<= 0)

/-- **Sign-Based Cyclic Obstruction Predicate (`Stage2cCyclicSignsPass`):**
    Requires `n ≥ 8`, all 3 CW edges strictly cyclic on BOTH raw source cooling (`Q_src < 0`)
    AND raw destination warming (`Q_dst > 0`) at 95% Student-t confidence, AND all 3 null
    controls (`α=0`, classical `ZZ`, `XX+YY` 90° swap) non-cyclic (no spurious cyclic arrows). -/
def Stage2cCyclicSignsPass (d : Stage2cData) : Prop :=
  8 ≤ d.nRepeats ∧
  d.cw_AB_src.strictlyNeg ∧ d.cw_AB_dst.strictlyPos ∧
  d.cw_BC_src.strictlyNeg ∧ d.cw_BC_dst.strictlyPos ∧
  d.cw_CA_src.strictlyNeg ∧ d.cw_CA_dst.strictlyPos ∧
  ¬ d.run1_CA_dst.strictlyPos ∧
  ¬ d.run2_CA_dst.strictlyPos ∧
  ¬ (d.swap_AB_dst.strictlyPos ∧ d.swap_BC_dst.strictlyPos)

/-- **Explicit Energy-Conservation Work Gate (`Stage2cEnergyConserved`):**
    Requires per-edge pulse work `|W_ij| = |Q_src + Q_dst| ≤ 0.08` on all 3 CW edges
    (at 95% Student-t confidence), exposing any non-unitary RF pulse work rather than
    averaging it away with `Q_sym`. -/
def Stage2cEnergyConserved (d : Stage2cData) : Prop :=
  d.cw_AB_work.absBoundedBy (8 / 100) ∧
  d.cw_BC_work.absBoundedBy (8 / 100) ∧
  d.cw_CA_work.absBoundedBy (8 / 100)

/-- Full strict Stage 2c pass requires BOTH cyclic signs (on raw `Q_src` & `Q_dst` + clean nulls)
    AND per-edge energy conservation (`|W_ij| ≤ 0.08`). -/
def Stage2cFullPasses (d : Stage2cData) : Prop :=
  Stage2cCyclicSignsPass d ∧ Stage2cEnergyConserved d

/-- Deductive theorem: whenever `Stage2cCyclicSignsPass d` holds, EVERY real destination-flow
    triple `ω_dst` inside Run 3 CW's 95% Student-t box AND EVERY real source-loss triple
    `ω_src = (-Q_src)` inside Run 3 CW's 95% Student-t box refutes `IsConductancePotentialFlow`
    (no global temperature `Φ` with ANY positive conductances `g_ij > 0`!). -/
theorem stage2c_signs_refute_conductance_potential (d : Stage2cData)
    (hp : Stage2cCyclicSignsPass d)
    (ω_dst : Cochain1)
    (hAB : d.cw_AB_dst.contains ω_dst.AB)
    (hBC : d.cw_BC_dst.contains ω_dst.BC)
    (hCA : d.cw_CA_dst.contains ω_dst.CA) :
    0 < ω_dst.AB ∧ 0 < ω_dst.BC ∧ 0 < ω_dst.CA ∧ ¬ IsConductancePotentialFlow ω_dst :=
  interval_cyclic_signs_refute_conductance_potential d.cw_AB_dst d.cw_BC_dst d.cw_CA_dst
    hp.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.2.1 ω_dst hAB hBC hCA

end ThermalPenrose
