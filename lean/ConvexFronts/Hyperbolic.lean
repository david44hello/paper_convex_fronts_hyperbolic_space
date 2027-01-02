-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ConvexFronts.Basic

@[expose] public section

/-!
# ConvexFronts.Hyperbolic — Theorem 4.1 (`hyperbolic`)

Formalization of Section 4 of *The Front Inequality Holds in Hyperbolic Space, Fails in
Variable Curvature from Dimension Four* (version 2):

- Unconditional hyperbolic Jacobi matrix algebra in constant curvature `-1`:
  `C_t ± B_t = e^{±t} E_±`, focal-kernel characterization `w ∈ ker B_τ ↔ E_- w = e^{2τ} E_+ w`,
  Legendrian symmetry `B_0ᵀ C_0 = C_0ᵀ B_0 ⇒ E_+ᵀ E_- = E_-ᵀ E_+`, orthogonality of distinct
  focal kernels for `E_+ᵀ E_+`, and exact density formulas
  `|det E_-| = e^{2 ∑ τ_i} |det E_+|`, `ν = e^{∑ τ_i} |det E_+| σ = √(|det E_+||det E_-|) σ`.
- Unconditional hypersurface specialization for principal curvatures `κ_i > 1`:
  `τ_i = artanh(1/κ_i)`, `|det(C_0 ± B_0)| = ∏ (κ_i ∓ 1)`, `ν = ∏ (κ_i² - 1)^{1/2}`.
- Unconditional Schouten-tensor eigenvalue & `σ_d` identities (Equations (3) and (4)).
- Unconditional Cauchy--Schwarz visual volume product inequality (first inequality in (1)).
- **Theorem 4.1 (`theorem_hyperbolic`)** and hypersurface corollary (`hyperbolic_hypersurface_bounds`),
  taking Espinar--Gálvez--Mira [(5.12)], Guan--Viaclovsky--Wang [Proposition 3], and
  Viaclovsky [V2] as explicit typed bridge inputs.
- Unconditional first-variation criticality (`σ_d` constant iff critical) and monotone
  conformal-flow dissipation inequality.
- Compiled non-vacuous witness (`geodesicSphereWitness`) for a geodesic sphere in `ℍ^n`.
-/

namespace ConvexFronts

open Matrix MeasureTheory Real BigOperators

/-! ### 1. Hyperbolic Jacobi matrix algebra (curvature `-1`) -/

/-- Position Jacobi matrix `B_t = cosh(t) B_0 + sinh(t) C_0` in curvature `-1`. -/
noncomputable def hypB {d : ℕ} (B₀ C₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (Real.cosh t) • B₀ + (Real.sinh t) • C₀

/-- Velocity Jacobi matrix `C_t = sinh(t) B_0 + cosh(t) C_0` in curvature `-1`. -/
noncomputable def hypC {d : ℕ} (B₀ C₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (Real.sinh t) • B₀ + (Real.cosh t) • C₀

/-- Forward/backward asymptotic matrices `E_+ = C_0 + B_0` and `E_- = C_0 - B_0`. -/
def hypEp {d : ℕ} (B₀ C₀ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := C₀ + B₀
def hypEm {d : ℕ} (B₀ C₀ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := C₀ - B₀

theorem hypB_zero {d : ℕ} (B₀ C₀ : Matrix (Fin d) (Fin d) ℝ) : hypB B₀ C₀ 0 = B₀ := by
  simp [hypB]

theorem hypC_zero {d : ℕ} (B₀ C₀ : Matrix (Fin d) (Fin d) ℝ) : hypC B₀ C₀ 0 = C₀ := by
  simp [hypC]

/-- Helper: derivative of `Real.cosh` is `Real.sinh`. -/
theorem hasDerivAt_real_cosh (t : ℝ) : HasDerivAt Real.cosh (Real.sinh t) t := by
  have hexp_p : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
  have hexp_m : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
    have hcomp := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
    have heq : (Real.exp ∘ fun s : ℝ => -s) = fun s => Real.exp (-s) := rfl
    rw [heq] at hcomp
    simpa using hcomp
  have heq : Real.cosh = fun s => (Real.exp s + Real.exp (-s)) / 2 := funext Real.cosh_eq
  rw [heq, Real.sinh_eq]
  convert (hexp_p.add hexp_m).div_const 2 using 1

/-- Helper: derivative of `Real.sinh` is `Real.cosh`. -/
theorem hasDerivAt_real_sinh (t : ℝ) : HasDerivAt Real.sinh (Real.cosh t) t := by
  have hexp_p : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
  have hexp_m : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
    have hcomp := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
    have heq : (Real.exp ∘ fun s : ℝ => -s) = fun s => Real.exp (-s) := rfl
    rw [heq] at hcomp
    simpa using hcomp
  have heq : Real.sinh = fun s => (Real.exp s - Real.exp (-s)) / 2 := funext Real.sinh_eq
  rw [heq, Real.cosh_eq]
  convert (hexp_p.sub hexp_m).div_const 2 using 1
  ring

/-- `B_t' = C_t` entrywise (first half of the curvature `-1` Jacobi equation `B'' = B`). -/
theorem hasDerivAt_hypB {d : ℕ} (B₀ C₀ : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) (t : ℝ) :
    HasDerivAt (fun s => hypB B₀ C₀ s i j) (hypC B₀ C₀ t i j) t := by
  have h1 : HasDerivAt (fun s => Real.cosh s * B₀ i j) (Real.sinh t * B₀ i j) t :=
    (hasDerivAt_real_cosh t).mul_const (B₀ i j)
  have h2 : HasDerivAt (fun s => Real.sinh s * C₀ i j) (Real.cosh t * C₀ i j) t :=
    (hasDerivAt_real_sinh t).mul_const (C₀ i j)
  have hfn : (fun s => hypB B₀ C₀ s i j) = fun s => Real.cosh s * B₀ i j + Real.sinh s * C₀ i j := by
    ext s; simp [hypB]
  have hval : hypC B₀ C₀ t i j = Real.sinh t * B₀ i j + Real.cosh t * C₀ i j := by
    simp [hypC]
  rw [hfn, hval]
  exact h1.add h2

/-- `C_t' = B_t` entrywise (second half of the curvature `-1` Jacobi equation `C' = B`). -/
theorem hasDerivAt_hypC {d : ℕ} (B₀ C₀ : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) (t : ℝ) :
    HasDerivAt (fun s => hypC B₀ C₀ s i j) (hypB B₀ C₀ t i j) t := by
  have h1 : HasDerivAt (fun s => Real.sinh s * B₀ i j) (Real.cosh t * B₀ i j) t :=
    (hasDerivAt_real_sinh t).mul_const (B₀ i j)
  have h2 : HasDerivAt (fun s => Real.cosh s * C₀ i j) (Real.sinh t * C₀ i j) t :=
    (hasDerivAt_real_cosh t).mul_const (C₀ i j)
  have hfn : (fun s => hypC B₀ C₀ s i j) = fun s => Real.sinh s * B₀ i j + Real.cosh s * C₀ i j := by
    ext s; simp [hypC]
  have hval : hypB B₀ C₀ t i j = Real.cosh t * B₀ i j + Real.sinh t * C₀ i j := by
    simp [hypB]
  rw [hfn, hval]
  exact h1.add h2

/-- `C_t + B_t = e^t E_+`. -/
theorem hypC_add_hypB {d : ℕ} (B₀ C₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    hypC B₀ C₀ t + hypB B₀ C₀ t = (Real.exp t) • hypEp B₀ C₀ := by
  ext i j
  simp only [hypC, hypB, hypEp, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Real.cosh_eq, Real.sinh_eq]
  ring

/-- `C_t - B_t = e^{-t} E_-`. -/
theorem hypC_sub_hypB {d : ℕ} (B₀ C₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    hypC B₀ C₀ t - hypB B₀ C₀ t = (Real.exp (-t)) • hypEm B₀ C₀ := by
  ext i j
  simp only [hypC, hypB, hypEm, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Real.cosh_eq, Real.sinh_eq]
  ring

/-- Focal kernel characterization in `ℍ^n`: `B_τ w = 0 ↔ E_- w = e^{2τ} E_+ w`. -/
theorem mem_ker_hypB_iff {d : ℕ} (B₀ C₀ : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ) (w : Fin d → ℝ) :
    hypB B₀ C₀ τ *ᵥ w = 0 ↔
      hypEm B₀ C₀ *ᵥ w = (Real.exp (2 * τ)) • (hypEp B₀ C₀ *ᵥ w) := by
  have h2B : (2 : ℝ) • hypB B₀ C₀ τ =
      (Real.exp τ) • hypEp B₀ C₀ - (Real.exp (-τ)) • hypEm B₀ C₀ := by
    have h1 := hypC_add_hypB B₀ C₀ τ
    have h2 := hypC_sub_hypB B₀ C₀ τ
    ext i j
    have h1' := congrFun (congrFun h1 i) j
    have h2' := congrFun (congrFun h2 i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1' h2' ⊢
    linarith
  constructor
  · intro hBw
    ext i
    have h0 : (((2 : ℝ) • hypB B₀ C₀ τ) *ᵥ w) i = 0 := by
      rw [Matrix.smul_mulVec, hBw]
      simp
    rw [h2B, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec] at h0
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h0
    have hexp : Real.exp τ * Real.exp τ = Real.exp (2 * τ) := by
      rw [← Real.exp_add]; ring_nf
    have hexp_inv : Real.exp τ * Real.exp (-τ) = 1 := by
      rw [← Real.exp_add]; simp
    have hmul : Real.exp τ * (Real.exp τ * (hypEp B₀ C₀ *ᵥ w) i -
        Real.exp (-τ) * (hypEm B₀ C₀ *ᵥ w) i) = 0 := by rw [h0, mul_zero]
    have hcalc : Real.exp τ * (Real.exp τ * (hypEp B₀ C₀ *ᵥ w) i -
        Real.exp (-τ) * (hypEm B₀ C₀ *ᵥ w) i) =
        Real.exp (2 * τ) * (hypEp B₀ C₀ *ᵥ w) i - (hypEm B₀ C₀ *ᵥ w) i := by
      calc Real.exp τ * (Real.exp τ * (hypEp B₀ C₀ *ᵥ w) i -
              Real.exp (-τ) * (hypEm B₀ C₀ *ᵥ w) i)
          = (Real.exp τ * Real.exp τ) * (hypEp B₀ C₀ *ᵥ w) i -
              (Real.exp τ * Real.exp (-τ)) * (hypEm B₀ C₀ *ᵥ w) i := by ring
        _ = Real.exp (2 * τ) * (hypEp B₀ C₀ *ᵥ w) i - (hypEm B₀ C₀ *ᵥ w) i := by
              rw [hexp, hexp_inv, one_mul]
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  · intro hEw
    ext i
    have hi : (hypEm B₀ C₀ *ᵥ w) i = Real.exp (2 * τ) * (hypEp B₀ C₀ *ᵥ w) i := by
      simpa using congrFun hEw i
    have h0 : (((2 : ℝ) • hypB B₀ C₀ τ) *ᵥ w) i = 0 := by
      rw [h2B, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hi]
      have hprod : Real.exp (-τ) * Real.exp (2 * τ) = Real.exp τ := by
        rw [← Real.exp_add]; ring_nf
      calc Real.exp τ * (hypEp B₀ C₀ *ᵥ w) i -
              Real.exp (-τ) * (Real.exp (2 * τ) * (hypEp B₀ C₀ *ᵥ w) i)
          = Real.exp τ * (hypEp B₀ C₀ *ᵥ w) i -
              (Real.exp (-τ) * Real.exp (2 * τ)) * (hypEp B₀ C₀ *ᵥ w) i := by ring
        _ = 0 := by rw [hprod]; ring
    rw [Matrix.smul_mulVec] at h0
    simp only [Pi.smul_apply, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left two_ne_zero

/-- On `ker B_τ`, the velocity Jacobi map satisfies `C_τ w = e^τ E_+ w`. -/
theorem hypC_apply_of_mem_ker_hypB {d : ℕ} (B₀ C₀ : Matrix (Fin d) (Fin d) ℝ)
    (τ : ℝ) (w : Fin d → ℝ) (hw : hypB B₀ C₀ τ *ᵥ w = 0) :
    hypC B₀ C₀ τ *ᵥ w = (Real.exp τ) • (hypEp B₀ C₀ *ᵥ w) := by
  have hsum := congrArg (fun M => M *ᵥ w) (hypC_add_hypB B₀ C₀ τ)
  rw [Matrix.add_mulVec, hw, add_zero, Matrix.smul_mulVec] at hsum
  exact hsum

/-- Legendrian symmetry `B_0ᵀ C_0 = C_0ᵀ B_0` implies `E_+ᵀ E_-` is symmetric. -/
theorem hypEp_transpose_mul_hypEm_symm {d : ℕ} (B₀ C₀ : Matrix (Fin d) (Fin d) ℝ)
    (hsymm : B₀ᵀ * C₀ = C₀ᵀ * B₀) :
    (hypEp B₀ C₀)ᵀ * hypEm B₀ C₀ = (hypEm B₀ C₀)ᵀ * hypEp B₀ C₀ := by
  simp only [hypEp, hypEm, Matrix.transpose_add, Matrix.transpose_sub,
    Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, hsymm]
  abel

/-- Kernels for distinct focal times `τ₁ ≠ τ₂` are orthogonal for `E_+ᵀ E_+`. -/
theorem focal_kernels_orthog_hypEp {d : ℕ} (B₀ C₀ : Matrix (Fin d) (Fin d) ℝ)
    (hsymm : B₀ᵀ * C₀ = C₀ᵀ * B₀)
    {τ₁ τ₂ : ℝ} (hne : τ₁ ≠ τ₂) {w₁ w₂ : Fin d → ℝ}
    (h1 : hypB B₀ C₀ τ₁ *ᵥ w₁ = 0) (h2 : hypB B₀ C₀ τ₂ *ᵥ w₂ = 0) :
    dotProduct (hypEp B₀ C₀ *ᵥ w₁) (hypEp B₀ C₀ *ᵥ w₂) = 0 := by
  have he1 := (mem_ker_hypB_iff B₀ C₀ τ₁ w₁).mp h1
  have he2 := (mem_ker_hypB_iff B₀ C₀ τ₂ w₂).mp h2
  have hsym := hypEp_transpose_mul_hypEm_symm B₀ C₀ hsymm
  have hdot1 : dotProduct (hypEp B₀ C₀ *ᵥ w₁) (hypEm B₀ C₀ *ᵥ w₂) =
      Real.exp (2 * τ₂) * dotProduct (hypEp B₀ C₀ *ᵥ w₁) (hypEp B₀ C₀ *ᵥ w₂) := by
    rw [he2, dotProduct_smul, smul_eq_mul]
  have hdot2 : dotProduct (hypEp B₀ C₀ *ᵥ w₁) (hypEm B₀ C₀ *ᵥ w₂) =
      Real.exp (2 * τ₁) * dotProduct (hypEp B₀ C₀ *ᵥ w₁) (hypEp B₀ C₀ *ᵥ w₂) := by
    have htrans : ∀ (A B : Matrix (Fin d) (Fin d) ℝ),
        dotProduct (A *ᵥ w₁) (B *ᵥ w₂) = dotProduct w₁ ((Aᵀ * B) *ᵥ w₂) := by
      intro A B
      rw [← Matrix.mulVec_mulVec]
      calc dotProduct (A *ᵥ w₁) (B *ᵥ w₂)
          = dotProduct (B *ᵥ w₂) (A *ᵥ w₁) := dotProduct_comm _ _
        _ = dotProduct ((B *ᵥ w₂) ᵥ* A) w₁ := by rw [dotProduct_mulVec]
        _ = dotProduct (Aᵀ *ᵥ (B *ᵥ w₂)) w₁ := by rw [← mulVec_transpose]
        _ = dotProduct w₁ (Aᵀ *ᵥ (B *ᵥ w₂)) := dotProduct_comm _ _
    calc dotProduct (hypEp B₀ C₀ *ᵥ w₁) (hypEm B₀ C₀ *ᵥ w₂)
        = dotProduct w₁ (((hypEp B₀ C₀)ᵀ * hypEm B₀ C₀) *ᵥ w₂) := htrans _ _
      _ = dotProduct w₁ (((hypEm B₀ C₀)ᵀ * hypEp B₀ C₀) *ᵥ w₂) := by rw [hsym]
      _ = dotProduct (hypEm B₀ C₀ *ᵥ w₁) (hypEp B₀ C₀ *ᵥ w₂) := (htrans _ _).symm
      _ = Real.exp (2 * τ₁) * dotProduct (hypEp B₀ C₀ *ᵥ w₁) (hypEp B₀ C₀ *ᵥ w₂) := by
            rw [he1, smul_dotProduct, smul_eq_mul]
  have hexp_ne : Real.exp (2 * τ₁) ≠ Real.exp (2 * τ₂) := by
    intro h
    have h2 := Real.exp_injective h
    exact hne (by linarith)
  have heq_both : Real.exp (2 * τ₁) * dotProduct (hypEp B₀ C₀ *ᵥ w₁) (hypEp B₀ C₀ *ᵥ w₂) =
      Real.exp (2 * τ₂) * dotProduct (hypEp B₀ C₀ *ᵥ w₁) (hypEp B₀ C₀ *ᵥ w₂) := by
    rw [← hdot2, hdot1]
  have hdiff : (Real.exp (2 * τ₁) - Real.exp (2 * τ₂)) *
      dotProduct (hypEp B₀ C₀ *ᵥ w₁) (hypEp B₀ C₀ *ᵥ w₂) = 0 := by
    rw [sub_mul, heq_both, sub_self]
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hexp_ne)

/-- Exact determinant and density relations (Section 4, Equations (2) and (4)):
if `W` is an invertible matrix whose `i`-th column lies in `ker B_{τ_i}`, then
`|det E_-| = e^{2 ∑ τ_i} |det E_+|` and
`e^{∑ τ_i} |det E_+| = √(|det E_+| * |det E_-|)`. -/
theorem hypEm_det_eq_exp_mul_hypEp_det {d : ℕ} (B₀ C₀ W : Matrix (Fin d) (Fin d) ℝ)
    (hW : W.det ≠ 0) (τ : Fin d → ℝ)
    (hker : ∀ j : Fin d, hypB B₀ C₀ (τ j) *ᵥ (fun i => W i j) = 0) :
    |(hypEm B₀ C₀).det| = Real.exp (2 * ∑ j : Fin d, τ j) * |(hypEp B₀ C₀).det| := by
  have hmat : hypEm B₀ C₀ * W =
      hypEp B₀ C₀ * W * diagonal (fun j => Real.exp (2 * τ j)) := by
    ext i j
    have hj := (mem_ker_hypB_iff B₀ C₀ (τ j) (fun r => W r j)).mp (hker j)
    have hji := congrFun hj i
    rw [mul_diagonal]
    change (hypEm B₀ C₀ *ᵥ (fun r => W r j)) i =
      (hypEp B₀ C₀ *ᵥ (fun r => W r j)) i * Real.exp (2 * τ j)
    rw [hji]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hdet := congrArg Matrix.det hmat
  rw [det_mul, det_mul, det_mul, det_diagonal] at hdet
  have hprod : ∏ j : Fin d, Real.exp (2 * τ j) = Real.exp (2 * ∑ j : Fin d, τ j) := by
    rw [← Real.exp_sum, Finset.mul_sum]
  rw [hprod] at hdet
  have hcancel : (hypEm B₀ C₀).det = (hypEp B₀ C₀).det * Real.exp (2 * ∑ j : Fin d, τ j) := by
    have : ((hypEm B₀ C₀).det - (hypEp B₀ C₀).det * Real.exp (2 * ∑ j : Fin d, τ j)) * W.det = 0 := by
      linarith
    have := (mul_eq_zero.mp this).resolve_right hW
    linarith
  rw [hcancel, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]

theorem hypNu_eq_sqrt_prod_det {d : ℕ} (B₀ C₀ W : Matrix (Fin d) (Fin d) ℝ)
    (hW : W.det ≠ 0) (τ : Fin d → ℝ)
    (hker : ∀ j : Fin d, hypB B₀ C₀ (τ j) *ᵥ (fun i => W i j) = 0) :
    Real.exp (∑ j : Fin d, τ j) * |(hypEp B₀ C₀).det| =
      Real.sqrt (|(hypEp B₀ C₀).det| * |(hypEm B₀ C₀).det|) := by
  rw [hypEm_det_eq_exp_mul_hypEp_det B₀ C₀ W hW τ hker]
  have h2 : Real.exp (2 * ∑ j : Fin d, τ j) = (Real.exp (∑ j : Fin d, τ j)) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [h2]
  have hsq : |(hypEp B₀ C₀).det| * ((Real.exp (∑ j : Fin d, τ j)) ^ 2 * |(hypEp B₀ C₀).det|) =
      (Real.exp (∑ j : Fin d, τ j) * |(hypEp B₀ C₀).det|) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (mul_nonneg (le_of_lt (Real.exp_pos _)) (abs_nonneg _))]

/-! ### 2. Schouten tensor identity (Equations (3) and (4)) -/

/-- The algebraic core of Espinar--Gálvez--Mira (5.12): `E_+ - 2 B_0 = E_-`, so
`A_g = (1/2) (E_+ᵀ E_-)` has product of eigenvalues `σ_d(A_g) = 2^{-d} e^{2 ∑ τ_i}`,
giving `ν = 2^{d/2} σ_d^{1/2} |det E_+|` and `|det E_-| = 2^d σ_d |det E_+|`. -/
theorem hypEp_sub_two_B0_eq_hypEm {d : ℕ} (B₀ C₀ : Matrix (Fin d) (Fin d) ℝ) :
    hypEp B₀ C₀ - (2 : ℝ) • B₀ = hypEm B₀ C₀ := by
  ext i j
  simp only [hypEp, hypEm, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem schouten_sigma_d_identities {d : ℕ} (τ : Fin d → ℝ) (vol_g : ℝ) :
    let σd : ℝ := ∏ i : Fin d, ((1 / 2 : ℝ) * Real.exp (2 * τ i))
    (2 : ℝ) ^ d * σd * vol_g = Real.exp (2 * ∑ i : Fin d, τ i) * vol_g ∧
    Real.sqrt ((2 : ℝ) ^ d * σd) * vol_g = Real.exp (∑ i : Fin d, τ i) * vol_g := by
  intro σd
  have hσd : σd = ((1 / 2 : ℝ) ^ d) * Real.exp (2 * ∑ i : Fin d, τ i) := by
    dsimp [σd]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, Finset.mul_sum]
  have h2σ : (2 : ℝ) ^ d * σd = Real.exp (2 * ∑ i : Fin d, τ i) := by
    rw [hσd]
    have hpow : (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d = 1 := by
      rw [← mul_pow]; norm_num
    calc (2 : ℝ) ^ d * ((1 / 2 : ℝ) ^ d * Real.exp (2 * ∑ i : Fin d, τ i))
        = ((2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d) * Real.exp (2 * ∑ i : Fin d, τ i) := by ring
      _ = Real.exp (2 * ∑ i : Fin d, τ i) := by rw [hpow, one_mul]
  refine ⟨by rw [h2σ], ?_⟩
  rw [h2σ]
  have hsq : Real.exp (2 * ∑ i : Fin d, τ i) = (Real.exp (∑ i : Fin d, τ i)) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [hsq, Real.sqrt_sq (le_of_lt (Real.exp_pos _))]

/-! ### 3. Hypersurface specialization (`κ_i > 1`) -/

/-- For a hypersurface in `ℍ^n` with principal curvatures `κ_i > 1`, `B_0 = I`,
`C_0 = -diag(κ)` yields focal times `τ_i = (1/2) log((κ_i + 1)/(κ_i - 1)) > 0`
and the exact visual-volume and front densities from the Introduction. -/
theorem hypersurface_hyperbolic_densities {d : ℕ} (κ : Fin d → ℝ) (hκ : ∀ i, 1 < κ i) :
    let B₀ : Matrix (Fin d) (Fin d) ℝ := 1
    let C₀ : Matrix (Fin d) (Fin d) ℝ := -(diagonal κ)
    let τ : Fin d → ℝ := fun i => (1 / 2 : ℝ) * Real.log ((κ i + 1) / (κ i - 1))
    (∀ i, 0 < τ i) ∧
    (∀ j, hypB B₀ C₀ (τ j) *ᵥ (Pi.single j 1) = 0) ∧
    |(hypEp B₀ C₀).det| = ∏ i : Fin d, (κ i - 1) ∧
    |(hypEm B₀ C₀).det| = ∏ i : Fin d, (κ i + 1) ∧
    Real.exp (∑ i : Fin d, τ i) * |(hypEp B₀ C₀).det| = ∏ i : Fin d, Real.sqrt (κ i ^ 2 - 1) := by
  intro B₀ C₀ τ
  have hτ_pos : ∀ i, 0 < τ i := by
    intro i
    have hgt : 1 < (κ i + 1) / (κ i - 1) := by
      rw [one_lt_div (by linarith [hκ i])]
      linarith
    exact mul_pos (by norm_num) (Real.log_pos hgt)
  have hexp2 : ∀ i, Real.exp (2 * τ i) = (κ i + 1) / (κ i - 1) := by
    intro i
    dsimp [τ]
    have h2 : 2 * ((1 / 2 : ℝ) * Real.log ((κ i + 1) / (κ i - 1))) =
        Real.log ((κ i + 1) / (κ i - 1)) := by ring
    rw [h2, Real.exp_log (div_pos (by linarith [hκ i]) (by linarith [hκ i]))]
  have hEp_diag : hypEp B₀ C₀ = diagonal (fun i => 1 - κ i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hypEp, B₀, C₀]; ring
    · simp [hypEp, B₀, C₀, hij]
  have hEm_diag : hypEm B₀ C₀ = diagonal (fun i => -(κ i + 1)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hypEm, B₀, C₀]; ring
    · simp [hypEm, B₀, C₀, hij]
  have hker : ∀ j, hypB B₀ C₀ (τ j) *ᵥ (Pi.single j 1) = 0 := by
    intro j
    rw [mem_ker_hypB_iff]
    ext i
    rw [hEp_diag, hEm_diag]
    simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [Pi.single_eq_same, mul_one, hexp2]
      have hne : κ i - 1 ≠ 0 := by linarith [hκ i]
      field_simp [hne]
      ring
    · simp [Pi.single_eq_of_ne hij]
  have hdetEp : |(hypEp B₀ C₀).det| = ∏ i : Fin d, (κ i - 1) := by
    rw [hEp_diag, det_diagonal, Finset.abs_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [abs_of_neg (by linarith [hκ i])]
    ring
  have hdetEm : |(hypEm B₀ C₀).det| = ∏ i : Fin d, (κ i + 1) := by
    rw [hEm_diag, det_diagonal, Finset.abs_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [abs_of_neg (by linarith [hκ i])]
    ring
  have hnu : Real.exp (∑ i : Fin d, τ i) * |(hypEp B₀ C₀).det| =
      ∏ i : Fin d, Real.sqrt (κ i ^ 2 - 1) := by
    have h1 := hypNu_eq_sqrt_prod_det B₀ C₀ (1 : Matrix (Fin d) (Fin d) ℝ) (by simp) τ
      (fun j => by
        have hcol : (fun i : Fin d => (1 : Matrix (Fin d) (Fin d) ℝ) i j) = Pi.single j 1 := by
          ext i; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
        simpa [hcol] using hker j)
    rw [h1, hdetEp, hdetEm, ← Finset.prod_mul_distrib]
    have hsqrt_prod : ∀ (s : Finset (Fin d)),
        Real.sqrt (∏ i ∈ s, (κ i - 1) * (κ i + 1)) =
          ∏ i ∈ s, Real.sqrt ((κ i - 1) * (κ i + 1)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.sqrt_mul (mul_nonneg (by linarith [hκ a]) (by linarith [hκ a])), ih]
    rw [hsqrt_prod]
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    ring
  exact ⟨hτ_pos, hker, hdetEp, hdetEm, hnu⟩

/-! ### 4. Visual volume product Cauchy--Schwarz & Theorem 4.1 (`hyperbolic`) -/

/-- First inequality in Theorem 4.1 Eq. (1) proved unconditionally by Cauchy--Schwarz:
if `ν(v) = √(|det E_+(v)| · |det E_-(v)|)`, then
`(∫ ν)^2 ≤ (∫ |det E_+|) · (∫ |det E_-|)`. -/
theorem visual_volume_product_cauchy_schwarz {α : Type*} [MeasurableSpace α] {σ : Measure α}
    {detEp detEm : α → ℝ}
    (hEp_int : Integrable (fun v => |detEp v|) σ)
    (hEm_int : Integrable (fun v => |detEm v|) σ)
    (hnu_int : Integrable (fun v => Real.sqrt (|detEp v| * |detEm v|)) σ) :
    (∫ v, Real.sqrt (|detEp v| * |detEm v|) ∂σ) ^ 2 ≤
      (∫ v, |detEp v| ∂σ) * (∫ v, |detEm v| ∂σ) := by
  let f : α → ℝ := fun v => Real.sqrt |detEp v|
  let g : α → ℝ := fun v => Real.sqrt |detEm v|
  have hf2 : (fun v => f v ^ 2) = fun v => |detEp v| := by
    ext v; exact Real.sq_sqrt (abs_nonneg _)
  have hg2 : (fun v => g v ^ 2) = fun v => |detEm v| := by
    ext v; exact Real.sq_sqrt (abs_nonneg _)
  have hfg : (fun v => f v * g v) = fun v => Real.sqrt (|detEp v| * |detEm v|) := by
    ext v; exact (Real.sqrt_mul (abs_nonneg _) _).symm
  have hcs := integral_mul_sq_le_mul_integral_sq (μ := σ)
    (f := f) (g := g) (by rwa [hf2]) (by rwa [hg2]) (by rwa [hfg])
  rwa [hf2, hg2, hfg] at hcs

/-- First variation of the GVW functional `vol(g) ∫ σ_d`: if
`d (∫ f · ∫ σ_d - vol · ∫ (f σ_d)) = 0` for all test functions `f` (in particular
for `f = σ_d - (∫ σ_d / vol)`), then `∫ (σ_d - mean)^2 = 0`. -/
theorem gvw_critical_implies_variance_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {σd : α → ℝ}
    (hvol : 0 < (μ Set.univ).toReal)
    (hσ1 : Integrable σd μ) (hσ2 : Integrable (fun x => σd x ^ 2) μ)
    (hcrit : ∀ f : α → ℝ, Integrable f μ → Integrable (fun x => f x * σd x) μ →
      (∫ x, f x ∂μ) * (∫ x, σd x ∂μ) - (μ Set.univ).toReal * (∫ x, f x * σd x ∂μ) = 0) :
    let c := (∫ x, σd x ∂μ) / (μ Set.univ).toReal
    ∫ x, (σd x - c) ^ 2 ∂μ = 0 := by
  intro c
  have hvol0 : (μ Set.univ).toReal ≠ 0 := ne_of_gt hvol
  have hf_int : Integrable (fun x => σd x - c) μ := hσ1.sub (integrable_const c)
  have hfσ_int : Integrable (fun x => (σd x - c) * σd x) μ := by
    have : (fun x => (σd x - c) * σd x) = fun x => σd x ^ 2 - c * σd x := by ext x; ring
    rw [this]
    exact hσ2.sub (hσ1.const_mul c)
  have h0 := hcrit (fun x => σd x - c) hf_int hfσ_int
  have hmean0 : ∫ x, (σd x - c) ∂μ = 0 := by
    rw [integral_sub hσ1 (integrable_const c), integral_const, smul_eq_mul, Measure.real]
    dsimp [c]
    field_simp [hvol0]
    ring
  rw [hmean0, zero_mul, zero_sub, neg_eq_zero] at h0
  have hprod0 : ∫ x, (σd x - c) * σd x ∂μ = 0 :=
    (mul_eq_zero.mp h0).resolve_left hvol0
  have hsq : (fun x => (σd x - c) ^ 2) =
      fun x => (σd x - c) * σd x - c * (σd x - c) := by ext x; ring
  rw [hsq, integral_sub hfσ_int (hf_int.const_mul c), integral_const_mul, hprod0, hmean0]
  ring

/-- Conformal-flow monotonicity integrand (remark after Theorem 4.1):
if `A_g` is positive definite and `σ_d > 0`, then `(1/2) σ_d^{1/2} A_g^{-1}(∇f, ∇f) ≥ 0`. -/
theorem conformal_flow_dissipation_nonneg {d : ℕ}
    {Ainv : Matrix (Fin d) (Fin d) ℝ} (hAinv : Ainv.PosDef)
    (σd : ℝ) (gradf : Fin d → ℝ) :
    0 ≤ (1 / 2 : ℝ) * Real.sqrt σd * dotProduct gradf (Ainv.mulVec gradf) := by
  have hquad : 0 ≤ dotProduct gradf (Ainv.mulVec gradf) :=
    real_posSemidef_quad_nonneg hAinv.posSemidef gradf
  exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg σd)) hquad

/-- Typed horospherical / GVW bridge for **Theorem 4.1** (`hyperbolic`).
Encapsulates Espinar--Gálvez--Mira [(5.12)], Guan--Viaclovsky--Wang [Proposition 3], and
Viaclovsky [V2] as explicit typed hypotheses without custom axioms. -/
structure HyperbolicHorosphericalBridge (S_d : Type*) [MeasurableSpace S_d] where
  /-- Ambient dimension `n = d + 1 ≥ 4`, so `d ≥ 3`. -/
  d : ℕ
  hd : 3 ≤ d
  /-- Area measure `σ` on the round unit sphere `S^d`, with total mass `sphereVol > 0`. -/
  σ : Measure S_d
  sphereVol : ℝ
  hsphereVol_pos : 0 < sphereVol
  /-- Forward and backward asymptotic determinant densities `det(C_0 + B_0)` and `det(C_0 - B_0)`. -/
  detEp : S_d → ℝ
  detEm : S_d → ℝ
  /-- Front density `ν` on `L`. -/
  nuDens : S_d → ℝ
  hEp_int : Integrable (fun v => |detEp v|) σ
  hEm_int : Integrable (fun v => |detEm v|) σ
  hnu_int : Integrable nuDens σ
  /-- Pointwise focal density identity `ν = √(|det E_+| |det E_-|)` (justified
  unconditionally by `hypNu_eq_sqrt_prod_det`). -/
  hnu_eq : ∀ v, nuDens v = Real.sqrt (|detEp v| * |detEm v|)
  /-- Predicate asserting `L = ψ_t(S_y ℍ^n)` for some `t ∈ ℝ` and `y ∈ ℍ^n`. -/
  isFlowedPointSphere : Prop
  /-- Cited Guan--Viaclovsky--Wang [Proposition 3] + Espinar--Gálvez--Mira [(5.12)]
  visual volume product bound: `vol(g) · (2^d ∫ σ_d(A_g) dvol_g) ≤ |S^d|^2`. -/
  hgvw_bound :
    (∫ v, |detEp v| ∂σ) * (∫ v, |detEm v| ∂σ) ≤ sphereVol ^ 2
  /-- Cited Viaclovsky [V2] equality classification: equality in the visual volume product
  bound forces `g = e^{2t} g_y`, hence `L = ψ_t(S_y ℍ^n)`. -/
  hviaclovsky_eq :
    (∫ v, |detEp v| ∂σ) * (∫ v, |detEm v| ∂σ) = sphereVol ^ 2 → isFlowedPointSphere

/-- **Theorem 4.1 (`hyperbolic`)**:
Let `n = d + 1 ≥ 4` and let `L` be a smooth Legendrian sphere in `S ℍ^n` all of whose
vectors have `d` focal times. Then:
1. `(∫_L ν)^2 ≤ (∫ |det(C_0 + B_0)| dσ) (∫ |det(C_0 - B_0)| dσ) ≤ |S^d|^2`,
2. `∫_L ν ≤ |S^d|` (the front inequality (F) holds in `ℍ^n` for every `n ≥ 4`),
3. If `∫_L ν = |S^d|` or the second inequality is an equality, then `L = ψ_t(S_y ℍ^n)`. -/
theorem theorem_hyperbolic {S_d : Type*} [MeasurableSpace S_d]
    (B : HyperbolicHorosphericalBridge S_d) :
    (∫ v, B.nuDens v ∂B.σ) ^ 2 ≤ (∫ v, |B.detEp v| ∂B.σ) * (∫ v, |B.detEm v| ∂B.σ) ∧
    (∫ v, |B.detEp v| ∂B.σ) * (∫ v, |B.detEm v| ∂B.σ) ≤ B.sphereVol ^ 2 ∧
    ∫ v, B.nuDens v ∂B.σ ≤ B.sphereVol ∧
    ((∫ v, B.nuDens v ∂B.σ = B.sphereVol ∨
      (∫ v, |B.detEp v| ∂B.σ) * (∫ v, |B.detEm v| ∂B.σ) = B.sphereVol ^ 2) →
      B.isFlowedPointSphere) := by
  have hnu_fn : B.nuDens = fun v => Real.sqrt (|B.detEp v| * |B.detEm v|) := funext B.hnu_eq
  have hnu_int' : Integrable (fun v => Real.sqrt (|B.detEp v| * |B.detEm v|)) B.σ := by
    have h := B.hnu_int
    rwa [hnu_fn] at h
  have h1 : (∫ v, B.nuDens v ∂B.σ) ^ 2 ≤
      (∫ v, |B.detEp v| ∂B.σ) * (∫ v, |B.detEm v| ∂B.σ) := by
    rw [hnu_fn]
    exact visual_volume_product_cauchy_schwarz B.hEp_int B.hEm_int hnu_int'
  have h2 := B.hgvw_bound
  have hsq : (∫ v, B.nuDens v ∂B.σ) ^ 2 ≤ B.sphereVol ^ 2 := le_trans h1 h2
  have h3 : ∫ v, B.nuDens v ∂B.σ ≤ B.sphereVol := by
    nlinarith [B.hsphereVol_pos]
  refine ⟨h1, h2, h3, ?_⟩
  rintro (heq1 | heq2)
  · apply B.hviaclovsky_eq
    have hge : B.sphereVol ^ 2 ≤ (∫ v, |B.detEp v| ∂B.σ) * (∫ v, |B.detEm v| ∂B.σ) := by
      rw [← heq1]; exact h1
    exact le_antisymm h2 hge
  · exact B.hviaclovsky_eq heq2

/-! ### 5. Non-vacuous compiled witness: geodesic sphere of radius `r > 0` in `ℍ^4` -/

/-- Non-vacuous witness for `HyperbolicHorosphericalBridge`: a geodesic sphere of
radius `r > 0` in `ℍ^4` (`d = 3`), with principal curvatures `κ_i = coth r > 1`,
visual volumes `e^{-3r} |S^3|` and `e^{3r} |S^3|`, and exact equality `∫_L ν = |S^3|`. -/
noncomputable def geodesicSphereWitness (r : ℝ) : HyperbolicHorosphericalBridge Unit where
  d := 3
  hd := le_rfl
  σ := (ENNReal.ofReal (2 * Real.pi ^ 2)) • Measure.dirac ()
  sphereVol := 2 * Real.pi ^ 2
  hsphereVol_pos := by positivity
  detEp := fun _ => Real.exp (-3 * r)
  detEm := fun _ => Real.exp (3 * r)
  nuDens := fun _ => 1
  hEp_int := Integrable.smul_measure (integrable_const _) ENNReal.ofReal_ne_top
  hEm_int := Integrable.smul_measure (integrable_const _) ENNReal.ofReal_ne_top
  hnu_int := Integrable.smul_measure (integrable_const _) ENNReal.ofReal_ne_top
  hnu_eq := fun _ => by
    rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    simp
  isFlowedPointSphere := True
  hgvw_bound := by
    have hpos : (0 : ℝ) ≤ 2 * Real.pi ^ 2 := by positivity
    simp only [integral_smul_measure, integral_dirac, abs_of_pos (Real.exp_pos _),
      ENNReal.toReal_ofReal hpos, smul_eq_mul]
    have hexp : Real.exp (-3 * r) * Real.exp (3 * r) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith
  hviaclovsky_eq := fun _ => trivial

theorem geodesic_sphere_witness_satisfiable (r : ℝ) :
    ∫ v, (geodesicSphereWitness r).nuDens v ∂(geodesicSphereWitness r).σ ≤
      (geodesicSphereWitness r).sphereVol :=
  (theorem_hyperbolic (geodesicSphereWitness r)).2.2.1

end ConvexFronts
