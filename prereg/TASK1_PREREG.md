# Task 1 Pre-Registration: Independent Thermal-State Q1/Q2/Q3 Readout Ruler

- Committed BEFORE collecting thermal-state ruler shots or re-analyzing Stage 2d.
- Script SHA-256 (`run_task1_thermal_ruler.py`): `3861372cfa458accd4b9ce20973808515a4179c694c16eac99d8882efb381721`
- Script SHA-256 (`reanalyze_stage2d_frozen_q2.py`): `e5c75360728918027cd3e183bb1ef3100f87d30ecc52301df088825f9d4d09e7`
- Protocol: `n = 6` independent repeats at `relax_s = 15.0 s` on pure Boltzmann thermal equilibrium (`z0_mode = "bare"`, zero Stage 2d data):
  1. Primary ruler: identical broadband small-angle hard read pulse (`50% x 10 us ≈ 15.0 deg`) hitting Q1, Q2, Q3 simultaneously; `c_B_hard15 = ((S_A + S_C)/2) / S_B` where `S_q = M_q / t2_step[q]`.
  2. Secondary ruler: direct Stage 2d readout pipeline (`3_2, 3_3, 3_4`, empty sequence) on pure thermal equilibrium; `c_B_step33 = ((zA_th + zC_th)/2) / zB_th`.
- Freeze rule: commit `prereg/frozen_q2_cal.json` BEFORE running `reanalyze_stage2d_frozen_q2.py`.
- Pass gate: W_AB and W_BC 95% Student-t CIs both contain 0 and lie inside `[-0.08, +0.08]`, with W_CA unchanged. If `c_B_fit` disagrees with thermal `c_B` beyond 95% CI, report residual as real RF work without tuning.
