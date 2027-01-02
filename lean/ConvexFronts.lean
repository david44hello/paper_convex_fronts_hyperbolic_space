-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ConvexFronts.Basic
public import ConvexFronts.Implication
public import ConvexFronts.Hyperbolic
public import ConvexFronts.SmallPerturbation
public import ConvexFronts.FlatVariation
public import ConvexFronts.Counterexample
public import ConvexFronts.FinslerVolume

/-!
# ConvexFronts — Root Module

Aggregates all modules of the Lean 4 formalization of
*The Front Inequality Holds in Hyperbolic Space, Fails in Variable Curvature from
Dimension Four* (version 2):

- `ConvexFronts.Basic`: Integral Cauchy--Schwarz, PSD bilinear & trace inequalities,
  Fischer's block determinant inequality, spherical harmonic eigenvalues, exact `S²` means.
- `ConvexFronts.Implication`: Multi-block Fischer inequality, pointwise focal density
  domination, and **Theorem 3.1** (`theorem_implication`).
- `ConvexFronts.Hyperbolic`: Hyperbolic Jacobi matrix algebra, hypersurface `κ_i > 1`
  densities, Schouten `σ_d` identities, visual-volume product Cauchy--Schwarz,
  **Theorem 4.1** (`theorem_hyperbolic`), and conformal flow monotonicity.
- `ConvexFronts.SmallPerturbation`: Second-order Jacobi perturbation & trace algebra,
  spectral positivity, and **Theorem 5.1** (`theorem_separatetimes`).
- `ConvexFronts.FlatVariation`: Support-function interior bound, interval-subtraction
  filling identity, **Theorem 6.1** (`theorem_filling`), Kulkarni--Nomizu algebra and
  pointwise `C_n`-pinching spectral inequality (`n ≥ 4`), and **Theorem 6.2**
  (`theorem_firstorder_kulkarni_nomizu_single`, `theorem_firstorder_pinched`).
- `ConvexFronts.Counterexample`: Circle-symmetry identities, linearized curvature formulas,
  free-stretching vanishing, exact sum-of-squares coercivity, perturbation positivity,
  Hopf-map block powers, exact `S²` derivative `-256 π² / 9 ≠ 0`, warped-product hyperbolic
  ODE, higher-dimensional limit, and **Theorem 7.1** (`theorem_fails`).
- `ConvexFronts.FinslerVolume`: Part II — **Theorem 8.1** (`theorem_first`),
  **Corollary 8.2** (`corollary_transitive`), **Theorem 8.3** (`theorem_second`), and
  **Corollary 8.4** (`corollary_lengths`).
-/
