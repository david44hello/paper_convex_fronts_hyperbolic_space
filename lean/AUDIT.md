# Automated Verification Audit — `ConvexFronts`

- **Paper:** *The Front Inequality Holds in Hyperbolic Space, Fails in Variable Curvature from Dimension Four* (version 2, Zenodo `25857464`, base commit `446fc0b34d8bb6fdc7e52322e0e36cc9877c2bb2`)
- **Lean / Mathlib toolchain:** `leanprover/lean4:v4.37.1` / `mathlib4` `v4.37.1` (`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`)
- **Library root:** `ConvexFronts` (9 Lean source files, all using the Lean 4 `module` system with `autoImplicit = false` and `relaxedAutoImplicit = false`)

## Automated Machine Checks

| Check | Command / Tool | Result | Notes |
| --- | --- | --- | --- |
| Full build | `lake build ConvexFronts` | **PASS** (exit 0) | 6,017 jobs, 0 errors, 0 warnings, 0 `sorry` |
| Axiom audit | `lake env lean PrintAxioms.lean` | **PASS** (exit 0) | 79/79 declarations depend solely on `[propext, Classical.choice, Quot.sound]`; 0 custom `axiom` declarations |
| Lean kernel replay | `LEAN_NUM_THREADS=1 lake env leanchecker ConvexFronts` | **PASS** (exit 0, 22 s) | Full module kernel replay |
| Independent checker (`nanoda` bundled) | `nanoda_bin 0.4.31` on `leanexport` of all 79 declarations (`297 MiB`, SHA-256 `8e8be6a91bd84f2ba219cf015b2365e48299674ae85b62bb9ef2b2d0b65e72ca`) | **PASS** (exit 0, 18.01 s) | `Checked 48132 declarations with no typechecker errors`; `permitted_axioms = ["propext", "Classical.choice", "Quot.sound"]`, `unpermitted_axiom_hard_error = true` |
| Independent checker (`nanoda` standalone) | `nanoda_bin 0.4.32` on the same `297 MiB` export | **PASS** (exit 0, 17.45 s) | `Checked 48132 declarations with no typechecker errors`; `permitted_axioms = ["propext", "Classical.choice", "Quot.sound"]`, `unpermitted_axiom_hard_error = true` |
| Source hygiene check | `module` headers, line-count limits, zero `sorry`, zero `axiom`, zero `native_decide`, zero `debug.skipKernelTC` | **PASS** | 9 Lean files, 0 complaints |

## Scope Summary

- **Numbered environments in version 2:** 10 of 10 mapped in `CLAIM_MAP.tsv` (Part I: Theorems 3.1, 4.1, 5.1, 6.1, 6.2, 7.1; Part II: Theorem 8.1, Corollary 8.2, Theorem 8.3, Corollary 8.4), all formalized conditional on explicit typed geometric/published-literature bridge structures (zero `axiom` declarations).
- **Unconditionally proved core engines (from Lean's 3 standard axioms):**
  - Integral Cauchy--Schwarz (with equality residual), PSD bilinear Cauchy--Schwarz, PSD trace nonnegativity `0 ≤ tr(PQ)` and `0 ≤ tr(PMQM)`, two-block and multi-block Fischer block determinant inequalities (`Basic.lean`, `Implication.lean`).
  - Pointwise focal density domination `∏ D_i^{-1/2} σ ≤ ν` (`Implication.lean`).
  - Curvature `-1` Jacobi matrix algebra, focal kernel characterization & orthogonality, exact `ν = √(|det E_+||det E_-|)` and Schouten `σ_d` identities, hypersurface `κ_i > 1` formulas from the Introduction, visual-volume product Cauchy--Schwarz, GVW criticality variance, and conformal-flow monotonicity (`Hyperbolic.lean`).
  - Second-order focal velocity cancellation, `tr(H K H)` summation, and spherical-harmonic strict positivity for degree `≥ 2` (`SmallPerturbation.lean`).
  - Support-function interior bound, eigenframe quadratic form, interval subtraction Eqs. (4)–(5) for both orders of `τ_i` and `t_u`, Kulkarni--Nomizu positivity and trace-zero nonpositivity with sum/integral/limit closure, and the full pointwise `C_n`-pinching spectral inequality for every `n ≥ 4` with `C_4 = 2` (`FlatVariation.lean`).
  - Circle-symmetry identities Eq. (1), linearized curvature formulas Eq. (2), free-stretching vanishing and IBP Eq. (3), dim-3 vanishing, exact sum-of-squares identity and explicit coercivity Eq. (5), perturbation positivity Eq. (6), polynomial integration Eq. (7), dim-4 Hopf block powers, exact `S²` surface means (`1, 1/3, 1/3, 1/5, 1/15, 1/35`), the five derivative means (`16/21, 6/35, -8/35, 4/105, -6/35`), exact nonzero derivative `-256 π² / 9 ≠ 0` Eq. (9), warped-product hyperbolic ODE conservation and explicit profile, and higher-dimension convergence (`Counterexample.lean`).
  - Distortion Jacobian conversion `e^{-2 τ} = ω_n² / (|B_x|² det g_v)`, geodesic-flow IBP, criticality & reversible test equivalence, topological dense-orbit constancy, bounded linear drift vanishing, second-order reciprocal & spherical-harmonic cancellation `n ∑_{k≥1} (λ_k - 2n) ‖a_k‖²`, spectral signs, odd-generator nonnegativity, and Randers volume decrease (`FinslerVolume.lean`).
  - Compiled non-vacuous witnesses for every bridge structure (`Implication.lean`, `Hyperbolic.lean`, `SmallPerturbation.lean`, `FlatVariation.lean`, `Counterexample.lean`, `FinslerVolume.lean`).
- **Explicit typed bridges (not `axiom`s):** `MarkedLengthRigidityBridge`, `HyperbolicHorosphericalBridge`, `SmallPerturbationBridge`, `FlatFillingBridge`, `ClosingUpBridge`, `FinslerFirstVariationBridge`, `DenseOrbitRigidityBridge`, `FinslerSecondVariationBridge`, `AnosovVolumeComparisonBridge`.
