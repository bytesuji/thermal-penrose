/-
  ThermalPenrose.lean

  Umbrella module for the standalone `thermal_penrose` Lean 4 formalization of the
  Triangulum II 3-Spin Coherence-Driven H¹ Thermal Obstruction, Relay Ledger,
  and Triangle Noncontextuality Campaign.

  Modules:
  1. `ThermalPenrose.Obstruction` — K₃ cochains, `im(d) = ker(∮)`, Bargmann gauge invariance,
     and the exact 2:1 quantum frustration bound (`Φ_Δ = 0` vs `Φ_Δ = π`).
  2. `ThermalPenrose.Physics` — Exact 2D {|01⟩, |10⟩} exchange law, classical/diagonal no-go,
     90° `XX + YY` frame-swap null control, and `[H₀, F_z] = 0` crush factorization.
  3. `ThermalPenrose.RelayLedger` — Generalized Clausius inequality (explicit Klein hypothesis,
     zero hidden axioms!), sequential relay ledger, and Lyapunov vs. causal-loop obstruction.
  4. `ThermalPenrose.MethodSpec` — Pre-registered Stage 1–4 pass/falsification predicates and
     interval obstruction soundness theorems ("machine-checked inference from measured intervals").
  5. `ThermalPenrose.ComarContextuality` — Comar Theorem 1, work-tolerant triangle noncontextuality,
     k-step divisible bounds, and lab-frame purity thresholds.
-/
import ThermalPenrose.Obstruction
import ThermalPenrose.Physics
import ThermalPenrose.RelayLedger
import ThermalPenrose.MethodSpec
import ThermalPenrose.ComarContextuality
