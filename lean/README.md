<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda.**

Partial formalization: all 10 numbered theorems and corollaries of version 2 (Part I: Theorems 3.1, 4.1, 5.1, 6.1, 6.2, 7.1; Part II: Theorem 8.1, Corollary 8.2, Theorem 8.3, Corollary 8.4) are formalized and checked with zero `sorry`, zero warnings, and zero custom `axiom` declarations (using only Lean's three standard axioms `propext`, `Classical.choice`, `Quot.sound`). All finite-dimensional matrix, spectral, analytic, variational, Hopf-map, spherical-integration, and topological core arguments — including multi-block Fischer's determinant inequality, curvature `-1` Jacobi & Schouten identities, hypersurface `κ_i > 1` densities, visual-volume product Cauchy--Schwarz, Kulkarni--Nomizu nonpositivity, the full `C_n`-pinching spectral inequality for every `n ≥ 4`, the free-stretching sum-of-squares coercivity, the exact `S²` Hopf derivative `-256 π² / 9 ≠ 0`, dense-orbit constancy, and the exact second-variation harmonic cancellation `n ∑_{k≥1} (λ_k - 2n) ‖a_k‖²` — are proved unconditionally from scratch, while manifold-level Riemannian-geometric, contact-geometric, PDE, and published-literature bridges enter explicitly as typed hypothesis structures (listed below).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | all Lean files compile cleanly with zero `sorry`, zero warnings, and zero custom axioms | passed |
| `leanchecker` | Lean kernel replay on the full `ConvexFronts` library | passed |
| `nanoda` | independent proof checker (`0.4.31` bundled and `0.4.32` standalone) run on all 79 exported declarations (`48,132` kernel declarations checked) | passed |
<!-- LIVE-LINKS-END -->

# The Front Inequality Holds in Hyperbolic Space, Fails in Variable Curvature from Dimension Four

Theorem numbers and labels as in version 2 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_convex_fronts_hyperbolic_space).

**Partial formalization (Lean 4 `v4.37.1`, Mathlib `v4.37.1`).** All Lean files build cleanly with zero `sorry`, zero warnings, zero custom `axiom` declarations, and depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Theorem numbers and labels refer to version 2 of the paper (830 lines, 10 numbered environments: 8 theorems and 2 corollaries).

No unconditional Lean proof of the manifold-level Riemannian-geometric, contact-geometric, or PDE theorems is claimed here. External published results (D'Ambrosio, Wu--Peng, Espinar--Gálvez--Mira, Guan--Viaclovsky--Wang, Viaclovsky, Gilbarg--Trudinger, Borel, Malcev, Deicke, Schneider, Durán, Croke--Sharafutdinov, and companion papers) and unformalized differential-geometric bridges enter explicitly as typed hypothesis structures (`MarkedLengthRigidityBridge`, `HyperbolicHorosphericalBridge`, `SmallPerturbationBridge`, `FlatFillingBridge`, `ClosingUpBridge`, `FinslerFirstVariationBridge`, `DenseOrbitRigidityBridge`, `FinslerSecondVariationBridge`, `AnosovVolumeComparisonBridge`), never as `axiom` declarations. Every printed theorem/corollary and every open bridge is documented transparently in [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv), [`WHAT_TO_READ.md`](WHAT_TO_READ.md), and [`AUDIT.md`](AUDIT.md).

## What is proved unconditionally from Lean's three standard axioms

1. **Core matrix, spectral & `S²` integration foundations (`ConvexFronts/Basic.lean`):**
   - Integral Cauchy--Schwarz inequality with exact equality residual (`integral_mul_sq_le_mul_integral_sq`, `integral_cauchy_schwarz_residual_eq_zero`).
   - Real positive-semidefinite bilinear Cauchy--Schwarz (`posSemidef_bilinear_cauchy_schwarz`) and trace nonnegativity `0 ≤ tr(PQ)` and `0 ≤ tr(PMQM)` (`posSemidef_trace_mul_nonneg`, `posSemidef_trace_mul_symm_mul_nonneg`).
   - Fischer's block matrix determinant inequality `det [[A, B], [Bᵀ, D]] ≤ det A · det D` for real positive-definite matrices (`det_fromBlocks_le_mul_of_posDef`), proved via Schur complements and spectral decomposition.
   - Spherical harmonic eigenvalue sign lemmas (`sphHarmEig_*`, `finslerSphEig_*`) and exact `S²` surface means of `1, x₁², x₃², x₃⁴, x₁² x₃², x₁² x₃⁴` (`1, 1/3, 1/3, 1/5, 1/15, 1/35`) via spherical-coordinate integration.

2. **Part I, §3 — Front inequality implies rigidity (`ConvexFronts/Implication.lean`, Theorem 3.1):**
   - Multi-block Fischer determinant inequality for any finite block partition (`det_posDef_sigma_le_prod_blocks`) and pointwise focal density domination `∏ D_i^{-1/2} σ ≤ ν` (`pointwise_focal_density_domination`).
   - Fibre integration and Liouville-average deduction of marked length rigidity (`theorem_implication`) from `MarkedLengthRigidityBridge`, plus compiled witness (`implicationWitness`).

3. **Part I, §4 — Hyperbolic space (`ConvexFronts/Hyperbolic.lean`, Theorem 4.1):**
   - Curvature `-1` Jacobi matrix algebra (`hasDerivAt_hypB`, `hasDerivAt_hypC`, `hypC_add_hypB`, `hypC_sub_hypB`, `mem_ker_hypB_iff`, `hypEp_transpose_mul_hypEm_symm`, `focal_kernels_orthog_hypEp`, `hypEm_det_eq_exp_mul_hypEp_det`, `hypNu_eq_sqrt_prod_det`).
   - Hypersurface specialization for principal curvatures `κ_i > 1`: `τ_i = artanh(1/κ_i) > 0`, `|det(C_0 ± B_0)| = ∏ (κ_i ∓ 1)`, and `ν = ∏ (κ_i² - 1)^{1/2}` (`hypersurface_hyperbolic_densities`).
   - Schouten tensor `σ_d` identities (`schouten_sigma_d_identities`), Cauchy--Schwarz visual-volume product bound (`visual_volume_product_cauchy_schwarz`), GVW criticality variance (`gvw_critical_implies_variance_zero`), conformal-flow monotonicity (`conformal_flow_dissipation_nonneg`), and **Theorem 4.1** (`theorem_hyperbolic`), witnessed on geodesic spheres (`geodesicSphereWitness`).

4. **Part I, §5 — Small perturbations of a point (`ConvexFronts/SmallPerturbation.lean`, Theorem 5.1):**
   - Second-order focal velocity cancellation (`focal_velocity_second_order_step`), orthogonal eigenbasis trace identity `∑ ⟨H w_i, K (H w_i)⟩ = tr(H K H)` (`sum_quadratic_eq_trace_HKH`), strict spectral positivity for degree `≥ 2` (`small_perturbation_energy_pos`), and **Theorem 5.1** (`theorem_separatetimes`), with compiled witness (`smallPerturbationWitness`).

5. **Part I, §6 — First variation at flat space (`ConvexFronts/FlatVariation.lean`, Theorems 6.1 & 6.2):**
   - Support-function convexity radius bound (`support_convex_interior_bound`), eigenframe quadratic form Eq. (2), exact interval subtraction Eq. (4) for both orders of `τ_i` and `t_u` (`focal_interval_subtraction`), upper bound Eq. (5), and **Theorem 6.1** (`theorem_filling`).
   - **Theorem 6.2(1):** Kulkarni--Nomizu curvature nonnegativity (`knKappa_nonneg_of_posSemidef`), eigenframe identity (`knQuad_diagonal_eq_eigenCurvatureQuad`), trace-zero nonpositivity `tr(PM) = 0 ⇒ q_{P∘Q}(M) ≤ 0` (`knQuad_nonpos_of_trace_zero`), and closure under sums, integrals, and limits (`theorem_firstorder_kulkarni_nomizu_single`).
   - **Theorem 6.2(2):** Exact pinching constants `C_n` (`C_4 = 2`, `C_5 = 12/7`), integer harmonic-mean bound (`pinching_factor_nonpos`), block pair-sum Cauchy--Schwarz bound (`block_pair_sum_le`), and full traceless spectral inequality `q(M) ≤ 0` for every `n ≥ 4` (`pinched_traceless_quad_nonpos`, `theorem_firstorder_pinched`).

6. **Part I, §7 — Counterexamples in variable negative curvature (`ConvexFronts/Counterexample.lean`, Theorem 7.1):**
   - Circle-symmetry identities Eq. (1), linearized curvature algebra Eq. (2), free-stretching integral vanishing and integration by parts Eq. (3), and dimension-3 vanishing (`dim3_E_integrand_vanishes`).
   - Exact sum-of-squares identity and explicit coercive lower bound Eq. (5) (`sum_of_squares_identity`, `sum_of_squares_coercive`), perturbation positivity Eq. (6) (`perturbation_curvature_lower_bound`, `choose_sign_and_lambda_pos`), and polynomial integration Eq. (7) (`focal_poly_integral`).
   - Dimension-4 Hopf-map block-matrix powers (`dim4_block_matrix_powers`), exact `S²` means of all five derivative terms (`16/21, 6/35, -8/35, 4/105, -6/35`), weighted sum `1/3`, and the exact nonzero derivative **`d/dα|_{α=0} E(f, ζ) = -256 π² / 9 ≠ 0`** (`hopf_exact_derivative_eq`).
   - Warped-product hyperbolic first integral and explicit profile `G(ρ) = K^{-1/2} sinh(√K (ρ + ρ₀))` (`hyperbolic_warped_profile`), higher-dimension limit (`higher_dim_nonzero_of_limit`), and **Theorem 7.1** (`theorem_fails`), witnessed by `dim4HopfWitness`.

7. **Part II, §8 — S-curvature and Busemann volume (`ConvexFronts/FinslerVolume.lean`, Theorems 8.1, 8.3 & Corollaries 8.2, 8.4):**
   - Distortion Jacobian conversion `e^{-2 τ} = ω_n² / (|B_x|² det g_v)`, geodesic-flow integration by parts, criticality equivalence, reversible test sufficiency, and gradient descent (**Theorem 8.1**, `theorem_first`).
   - Topological dense-orbit constancy (`continuous_const_of_const_on_dense_orbit`), bounded linear drift vanishing (`linear_drift_zero_of_bounded`), and all three parts of **Corollary 8.2** (`corollary_transitive`).
   - Second-order reciprocal Taylor algebra, Holmes--Thompson elimination and `k = 0` cancellation yielding `n ∑_{k≥1} (λ_k - 2n) ‖a_k‖²`, exact spectral signs, odd-generator nonnegativity, negative-curvature 1-form characterization (**Theorem 8.3**, `theorem_second`), and Randers volume decrease (`randers_volume_factor_lt_one`).
   - Anosov geodesic-flow Busemann volume comparison (**Corollary 8.4**, `corollary_lengths`), with compiled witnesses for all Part II bridges.

## Building and Checking

From the `lean/` directory with Lean `v4.37.1` installed:

```bash
lake build ConvexFronts
lake env lean PrintAxioms.lean
LEAN_NUM_THREADS=1 lake env leanchecker ConvexFronts
```

## Guide and Claim Map

- [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv): line-by-line mapping of all 10 numbered theorems and corollaries in version 2 to Lean declarations and explicit bridge hypotheses.
- [`WHAT_TO_READ.md`](WHAT_TO_READ.md): proof architecture, module guide, transparent accounting of typed bridges and external citations, and compiled non-vacuous witnesses.
- [`AUDIT.md`](AUDIT.md): automated verification record (`lake build`, `PrintAxioms.lean`, `leanchecker`, `nanoda 0.4.31` & `0.4.32`, source hygiene).
