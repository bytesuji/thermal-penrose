# Thermal Penrose Triangle (Lean 4)

Standalone Lean 4 (`v4.34.0`) formalization of the 3-spin coherence-driven $H^1$ thermal obstruction, generalized Clausius relay ledger, triangle noncontextuality bounds, and pre-registered experimental certificates for the Triangulum II NMR campaign.

All headline theorems use **zero `sorry`** and depend strictly on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## Modules

- `ThermalPenrose/Obstruction.lean` — $K_3$ cochains, $\operatorname{im}(d) = \ker(\oint)$, Bargmann gauge invariance, and the 2:1 quantum frustration bound ($\Phi_\Delta = 0$ vs. $\Phi_\Delta = \pi$).
- `ThermalPenrose/Physics.lean` — 2D $\{|01\rangle, |10\rangle\}$ ZQC-block exchange laws, diagonal/classical no-go, $90^\circ$ `XX + YY` frame-swap null control, and $[H_0, F_z] = 0$ $B_0$-crush factorization.
- `ThermalPenrose/RelayLedger.lean` — Generalized Clausius inequality (explicit Klein hypothesis), sequential 3-edge relay ledger, and strict Lyapunov vs. causal-loop exclusion.
- `ThermalPenrose/MethodSpec.lean` — Pre-registered Stage 1–4 pass/falsification predicates and interval obstruction soundness theorems.
- `ThermalPenrose/ComarContextuality.lean` — Comar Theorem 1, work-tolerant triangle noncontextuality inequalities, $k$-step divisible bounds, and lab-frame purity thresholds.
- `ThermalPenrose/Results/Stage*Cert.lean` — Machine-checked certificates for experimental runs (`Stage1Cert`–`Stage4Cert`, `Stage2b`–`Stage2g`).
- `ThermalPenrose/AuditAxioms.lean` — `#print axioms` audit across all headline theorems.
- `prereg/` — Pre-registration records and frozen calibration data committed prior to hardware runs.

## Build & Verify

```bash
lake build
lake env lean ThermalPenrose/AuditAxioms.lean
```
