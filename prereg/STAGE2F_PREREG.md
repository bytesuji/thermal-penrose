# Stage 2f Pre-Registration: Crush-Free 3-Temp State + 5.0 ms 12° Broadband H_theta (n = 8)

- Committed BEFORE collecting any Stage 2f hardware shots.
- Script SHA-256 (`run_stage2f_optimal_n8.py`): `17122c4a793e3a7db823ba3eb6270b339c9ddbf52086646865329e506e830e6b`
- Pulse manifest SHA-256 (`compiled_stage2f_optimal/manifest.json`): `df1eb5b27a9fd506c763db37aab5f2e029ac2f5273a3f785e2b05a8fe8de820f`
- State prep: crush-free 8.0 ms broadband (±35 Hz) `|psi_3T_CW> = sqrt(0.45)|100> + sqrt(0.33)|010> + sqrt(0.22)|001>` (`F_bb = 0.9992`, `z = [+0.10, +0.34, +0.56]`, `T_A = 6.3*T_C`, zero 45 ms crush wait).
- Exchange pulses: 5.00 ms interaction-picture `V_Z * U_theta(12°)` (±35 Hz, linear Heisenberg `Z_q` + zero-work penalties, 4-step `[0°,90°,180°,270°]` phase-cycled) + matched-power 5.00 ms `ID0` zero-swap control.
- Protocol: `n = 8` passes (2 complete 4-step phase cycles, alternating FWD/REV edge order, bracketing `t0_pre/t0_mid/t0_post`, `relax = 6.5 s`).
- Pre-registered relaxation-included work-tolerant Triangle NC bounds (`p_d = sin^2(6°) + 5.0/T2`):
  - `T2 = 500 ms`: `B = 0.06278`
  - `T2 = 400 ms`: `B = 0.07028`
  - `T2 = 400 ms + δ_c(0.008)`: `B = 0.09428`
