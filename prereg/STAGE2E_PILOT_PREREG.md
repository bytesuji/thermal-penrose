# Stage 2e Pre-Registration: 12° Low-Work Pilot (Zero-Swap Matched Control + 4-Step Phase Cycling + Interleaved t0)

- Committed BEFORE collecting any Stage 2e hardware shots.
- Script SHA-256 (`run_stage2e_work_pilot.py`): `eefb3ea7ec8d9d1fa50a2572e0578041df97a3e36f5d2a1c14d7095e84998c3b`
- Pulse manifest SHA-256 (`compiled_stage2e_12deg/manifest.json`): `5bb363c3e4fbd5149b43ece52f25fd93302f17c94a8043561ff21d0089cff12e`
- Pulses: 8.0 ms broadband (±25 Hz B0, ±5% B1, zero-work penalty) single-step `a = 1` `H_theta` at `Θ = 12°` (`AB, BC, CA`, `F_bb = 0.988–0.992`, exact 4-step `F_z` phase-cycle invariance `0.998`) + matched-RMS-power `Θ = 0°` zero-swap identity control (`ex_ID_00deg_matched_bb`, `rms = 11.25%` vs `11.02%`, `F_bb = 0.993`).
- Anti-artifact sequence (`n = 4` pilot, ~11 min):
  1. Complete 4-step RF phase cycle `phi ∈ {0°, 90°, 180°, 270°}` across passes 1..4.
  2. Alternating edge order: odd passes `FWD(ID0,AB | BC,CA)`, even passes `REV(CA,BC | AB,ID0)`.
  3. Bracketing interleaved `t0_pre, t0_mid, t0_post` (halves `t0` variance and eliminates slow drift).
- Pre-registered subtraction rule: report BOTH raw `12°` flows/work AND `ID0`-subtracted flows/work (`Q_sub = Q_12 - Q_ID0`, `W_sub = W_12 - W_ID0`), plus side-by-side comparison using the already-frozen Task 1 `step33` `Q2` scale factor (`c_B = 1.40696`, commit `2e06378`, zero re-fitting).
- Exact single-step Comar Theorem 1 Triangle Noncontextuality Bounds at `Θ = 12°` (`p_d = sin^2(6°) = 0.010926`): Sharp `<= 0.02185`, General Unsharp `<= 0.03278`.
