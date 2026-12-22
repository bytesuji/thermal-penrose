# Stage 2g Pre-Registration: Hybrid Crush-Free 3-Temp Prep + Zero-Work 8.0 ms Stage 2e Pulses (n = 8)

- Committed BEFORE collecting any Stage 2g hardware shots.
- Script SHA-256 (`run_stage2g_hybrid_n8.py`): `082afdc0a18d4eaa44d3b7d264f16b4331974394f37b46fe258d42861b8a4986`
- Prep pulse SHA-256 (`prep_3T_chiral_cw_8ms_bb.spinq`): `c7d914dfa8a362f50cc768905249602c5e52040eb4cf435b250f4d47653c6efd`
- Exchange pulse manifest SHA-256 (`compiled_stage2e_12deg/manifest.json`): `5bb363c3e4fbd5149b43ece52f25fd93302f17c94a8043561ff21d0089cff12e`
- Protocol: `n = 8` passes (2 full `[0°, 90°, 180°, 270°]` phase cycles, alternating FWD/REV edge order, bracketing `t0_pre/t0_mid/t0_post`, matched-power 8.0 ms `ID0` control, `relax = 6.5 s`).
- Pre-registered Pass Gate:
  1. ALL THREE raw per-edge work 95% Student-t CIs (`W_AB, W_BC, W_CA`) lie inside `[-0.08, +0.08]` AND contain `0`.
  2. Raw `C_sym`'s 95% Student-t CI lower bound strictly exceeds `B(T2=400 ms + δ_c)`:
     - Strictest broadband infidelity: `B(400 ms + δ_c_bb = 0.01162) = 0.12764`
     - Nominal infidelity: `B(400 ms + δ_c_nom = 0.00400) = 0.10478`
     - Pure relaxation: `B(400 ms) = 0.09278`, `B(500 ms) = 0.08078`
  3. Report `t0 z_A, z_B, z_C` with 95% Student-t CIs (both raw and frozen Task 1 `step33` `c_B = 1.407`) and explicitly flag whether all three `t0` temperatures are strictly distinct.
- Write-up selection rule: stop hardware after Stage 2g; use Stage 2g numbers if it passes, otherwise use Stage 2e stated honestly as is.
