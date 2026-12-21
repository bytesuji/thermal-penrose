/-
  ThermalPenrose/AuditAxioms.lean

  Honesty rule #1: Explicitly prints `#print axioms` for EVERY headline theorem in
  `ThermalPenrose` so that zero `sorryAx` and zero custom/hidden axioms are ever present.
-/
import ThermalPenrose

#print axioms ThermalPenrose.isPotentialFlow_iff_circulation_zero
#print axioms ThermalPenrose.penrose_cycle_no_global_potential
#print axioms ThermalPenrose.bargmannTriple_gauge_invariant
#print axioms ThermalPenrose.bargmannTriple_factorized_nonneg_real
#print axioms ThermalPenrose.psd_frustration_bound_two_to_one
#print axioms ThermalPenrose.sym3QuadForm_nonneg_of_bounds
#print axioms ThermalPenrose.heatFlow_XY_closed_form
#print axioms ThermalPenrose.heatFlow_XX_closed_form
#print axioms ThermalPenrose.diagonal_state_no_obstruction
#print axioms ThermalPenrose.frame_swap_XX_collapses_circulation
#print axioms ThermalPenrose.commutator_H0_Fz_eq_zero
#print axioms ThermalPenrose.generalized_clausius_of_klein
#print axioms ThermalPenrose.reversed_flow_requires_correlation_consumption
#print axioms ThermalPenrose.relay_total_margin_nonneg
#print axioms ThermalPenrose.causalLoop_excludes_strict_lyapunov
#print axioms ThermalPenrose.interval_obstructs_global_potential
#print axioms ThermalPenrose.stage2_passes_implies_no_global_temp
