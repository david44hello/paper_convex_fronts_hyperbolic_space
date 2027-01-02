-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ConvexFronts

/-!
# Axiom Audit for `ConvexFronts`

Prints the Lean kernel axioms for all 10 numbered main theorems/corollaries of version 2,
all unconditional core mathematical engine theorems, and all compiled non-vacuous witnesses.
Every declaration must depend solely on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

-- Part I: Main Theorems (Theorems 3.1, 4.1, 5.1, 6.1, 6.2, 7.1)
#print axioms ConvexFronts.theorem_implication
#print axioms ConvexFronts.theorem_hyperbolic
#print axioms ConvexFronts.theorem_separatetimes
#print axioms ConvexFronts.theorem_filling
#print axioms ConvexFronts.theorem_firstorder_kulkarni_nomizu_single
#print axioms ConvexFronts.theorem_firstorder_pinched
#print axioms ConvexFronts.theorem_fails

-- Part II: Main Theorems and Corollaries (Theorem 8.1, Corollary 8.2, Theorem 8.3, Corollary 8.4)
#print axioms ConvexFronts.theorem_first
#print axioms ConvexFronts.corollary_transitive
#print axioms ConvexFronts.theorem_second
#print axioms ConvexFronts.corollary_lengths

-- Core Unconditional Engine Theorems
#print axioms ConvexFronts.integral_mul_sq_le_mul_integral_sq
#print axioms ConvexFronts.integral_cauchy_schwarz_residual_eq_zero
#print axioms ConvexFronts.posSemidef_bilinear_cauchy_schwarz
#print axioms ConvexFronts.posSemidef_trace_mul_nonneg
#print axioms ConvexFronts.posSemidef_trace_mul_symm_mul_nonneg
#print axioms ConvexFronts.det_fromBlocks_le_mul_of_posDef
#print axioms ConvexFronts.det_posDef_sigma_le_prod_blocks
#print axioms ConvexFronts.pointwise_focal_density_domination
#print axioms ConvexFronts.hypC_add_hypB
#print axioms ConvexFronts.hypC_sub_hypB
#print axioms ConvexFronts.mem_ker_hypB_iff
#print axioms ConvexFronts.focal_kernels_orthog_hypEp
#print axioms ConvexFronts.hypEm_det_eq_exp_mul_hypEp_det
#print axioms ConvexFronts.hypNu_eq_sqrt_prod_det
#print axioms ConvexFronts.schouten_sigma_d_identities
#print axioms ConvexFronts.hypersurface_hyperbolic_densities
#print axioms ConvexFronts.visual_volume_product_cauchy_schwarz
#print axioms ConvexFronts.gvw_critical_implies_variance_zero
#print axioms ConvexFronts.conformal_flow_dissipation_nonneg
#print axioms ConvexFronts.focal_velocity_second_order_step
#print axioms ConvexFronts.sum_quadratic_eq_trace_HKH
#print axioms ConvexFronts.small_perturbation_energy_pos
#print axioms ConvexFronts.support_convex_interior_bound
#print axioms ConvexFronts.half_double_sum_eq_eigenCurvatureQuad
#print axioms ConvexFronts.focal_interval_subtraction
#print axioms ConvexFronts.knKappa_nonneg_of_posSemidef
#print axioms ConvexFronts.knQuad_diagonal_eq_eigenCurvatureQuad
#print axioms ConvexFronts.knQuad_nonpos_of_trace_zero
#print axioms ConvexFronts.pinchingConst_four
#print axioms ConvexFronts.pinching_factor_nonpos
#print axioms ConvexFronts.pinched_traceless_quad_nonpos
#print axioms ConvexFronts.symmetry_eta_identities
#print axioms ConvexFronts.kappa_phi_eta_sq_algebra
#print axioms ConvexFronts.kappa_eta_zeta_algebra
#print axioms ConvexFronts.free_stretching_integral_zero
#print axioms ConvexFronts.connection_variation_ibp
#print axioms ConvexFronts.dim3_E_integrand_vanishes
#print axioms ConvexFronts.sum_of_squares_identity
#print axioms ConvexFronts.sum_of_squares_coercive
#print axioms ConvexFronts.perturbation_curvature_lower_bound
#print axioms ConvexFronts.choose_sign_and_lambda_pos
#print axioms ConvexFronts.focal_poly_integral
#print axioms ConvexFronts.dim4_block_matrix_powers
#print axioms ConvexFronts.sphere2Mean_one
#print axioms ConvexFronts.sphere2Mean_x1_sq
#print axioms ConvexFronts.sphere2Mean_x3_sq
#print axioms ConvexFronts.sphere2Mean_x3_pow4
#print axioms ConvexFronts.sphere2Mean_x1_sq_x3_sq
#print axioms ConvexFronts.sphere2Mean_x1_sq_x3_pow4
#print axioms ConvexFronts.hopf_five_means
#print axioms ConvexFronts.hopf_exact_derivative_eq
#print axioms ConvexFronts.warped_product_first_integral
#print axioms ConvexFronts.hyperbolic_warped_profile
#print axioms ConvexFronts.higher_dim_nonzero_of_limit
#print axioms ConvexFronts.distortion_exp_neg_two_eq
#print axioms ConvexFronts.first_variation_ibp
#print axioms ConvexFronts.continuous_const_of_const_on_dense_orbit
#print axioms ConvexFronts.linear_drift_zero_of_bounded
#print axioms ConvexFronts.reciprocal_second_deriv_coeff
#print axioms ConvexFronts.second_variation_harmonic_algebra
#print axioms ConvexFronts.randers_volume_factor_lt_one

-- Compiled Non-Vacuous Witnesses
#print axioms ConvexFronts.implication_witness_satisfiable
#print axioms ConvexFronts.geodesic_sphere_witness_satisfiable
#print axioms ConvexFronts.small_perturbation_witness_strict_local_max
#print axioms ConvexFronts.flat_filling_witness_satisfiable
#print axioms ConvexFronts.pinched_dim4_witness_nonpos
#print axioms ConvexFronts.dim4_hopf_witness_satisfiable
#print axioms ConvexFronts.part_two_witnesses_satisfiable
