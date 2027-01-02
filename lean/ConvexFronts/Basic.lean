-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

/-!
# ConvexFronts.Basic

Core algebraic, matrix, spectral, and integration foundations used across both parts
of *The Front Inequality Holds in Hyperbolic Space, Fails in Variable Curvature from
Dimension Four* (version 2):

1. Quadratic discriminant and integral Cauchy--Schwarz inequality (with equality residue).
2. Real positive-semidefinite bilinear Cauchy--Schwarz and trace nonnegativity
   `0 ≤ (P * Q).trace` and `0 ≤ (P * M * Q * M).trace` for symmetric `P, Q ≥ 0`, `Mᵀ = M`.
3. Fischer's block determinant inequality `det (fromBlocks A B Bᵀ D) ≤ det A * det D`
   for real positive-definite block matrices.
4. Spherical harmonic eigenvalues `λ_ℓ(d) = ℓ (ℓ + d - 1)` and their sign properties.
5. Exact surface means of monomials on the unit two-sphere `S²` via spherical coordinates.
-/

namespace ConvexFronts

open Matrix MeasureTheory Real BigOperators

/-! ### 1. Quadratic discriminant and integral Cauchy--Schwarz -/

/-- If `A + 2 B t + C t^2 ≥ 0` for all real `t`, then `B^2 ≤ A * C`. -/
theorem quadratic_discriminant_le {A B C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 ≤ A + 2 * B * t + C * t ^ 2) : B ^ 2 ≤ A * C := by
  by_cases hC0 : C = 0
  · subst hC0
    have hB : B = 0 := by
      by_contra hB
      have h1 := h (-(A + 1) / (2 * B))
      have h2B : (2 : ℝ) * B ≠ 0 := mul_ne_zero two_ne_zero hB
      have hcalc : A + 2 * B * (-(A + 1) / (2 * B)) + 0 * (-(A + 1) / (2 * B)) ^ 2 = -1 := by
        field_simp [h2B]
        ring
      linarith
    subst hB
    simp
  · have h1 := h (-B / C)
    have hmul : 0 ≤ C * (A + 2 * B * (-B / C) + C * (-B / C) ^ 2) :=
      mul_nonneg hC h1
    have hcalc : C * (A + 2 * B * (-B / C) + C * (-B / C) ^ 2) = A * C - B ^ 2 := by
      field_simp [hC0]
      ring
    linarith

/-- Integral Cauchy--Schwarz inequality `(∫ f g)^2 ≤ (∫ f^2)(∫ g^2)` for any measure `μ`. -/
theorem integral_mul_sq_le_mul_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ}
    (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hg2 : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  have hC : 0 ≤ ∫ x, g x ^ 2 ∂μ := integral_nonneg (fun x => sq_nonneg (g x))
  apply quadratic_discriminant_le hC
  intro t
  have hint1 : Integrable (fun x => 2 * t * (f x * g x)) μ := hfg.const_mul (2 * t)
  have hint2 : Integrable (fun x => t ^ 2 * g x ^ 2) μ := hg2.const_mul (t ^ 2)
  have hnonneg : 0 ≤ ∫ x, (f x + t * g x) ^ 2 ∂μ :=
    integral_nonneg (fun x => sq_nonneg _)
  have hexp : (fun x => (f x + t * g x) ^ 2) =
      fun x => (f x ^ 2 + 2 * t * (f x * g x)) + t ^ 2 * g x ^ 2 := by
    ext x; ring
  have hsum1 : ∫ x, (f x ^ 2 + 2 * t * (f x * g x)) ∂μ =
      (∫ x, f x ^ 2 ∂μ) + ∫ x, 2 * t * (f x * g x) ∂μ :=
    integral_add hf2 hint1
  have hsum2 : ∫ x, ((f x ^ 2 + 2 * t * (f x * g x)) + t ^ 2 * g x ^ 2) ∂μ =
      (∫ x, (f x ^ 2 + 2 * t * (f x * g x)) ∂μ) + ∫ x, t ^ 2 * g x ^ 2 ∂μ :=
    integral_add (hf2.add hint1) hint2
  rw [hexp, hsum2, hsum1, integral_const_mul, integral_const_mul] at hnonneg
  linarith

/-- Exact variance/residual identity for Cauchy--Schwarz equality:
if `(∫ f g)^2 = (∫ f^2)(∫ g^2)` with `0 < ∫ g^2`, then
`∫ (f - ((∫ f g) / (∫ g^2)) g)^2 = 0`. -/
theorem integral_cauchy_schwarz_residual_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ}
    (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hg2 : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ)
    (hCpos : 0 < ∫ x, g x ^ 2 ∂μ)
    (heq : (∫ x, f x * g x ∂μ) ^ 2 = (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ)) :
    ∫ x, (f x - ((∫ y, f y * g y ∂μ) / (∫ y, g y ^ 2 ∂μ)) * g x) ^ 2 ∂μ = 0 := by
  set A := ∫ x, f x ^ 2 ∂μ
  set B := ∫ x, f x * g x ∂μ
  set C := ∫ x, g x ^ 2 ∂μ
  set c := B / C
  have hC0 : C ≠ 0 := ne_of_gt hCpos
  have hint1 : Integrable (fun x => (-2 * c) * (f x * g x)) μ := hfg.const_mul (-2 * c)
  have hint2 : Integrable (fun x => c ^ 2 * g x ^ 2) μ := hg2.const_mul (c ^ 2)
  have hexp : (fun x => (f x - c * g x) ^ 2) =
      fun x => (f x ^ 2 + (-2 * c) * (f x * g x)) + c ^ 2 * g x ^ 2 := by
    ext x; ring
  have hsum1 : ∫ x, (f x ^ 2 + (-2 * c) * (f x * g x)) ∂μ =
      (∫ x, f x ^ 2 ∂μ) + ∫ x, (-2 * c) * (f x * g x) ∂μ :=
    integral_add hf2 hint1
  have hsum2 : ∫ x, ((f x ^ 2 + (-2 * c) * (f x * g x)) + c ^ 2 * g x ^ 2) ∂μ =
      (∫ x, (f x ^ 2 + (-2 * c) * (f x * g x)) ∂μ) + ∫ x, c ^ 2 * g x ^ 2 ∂μ :=
    integral_add (hf2.add hint1) hint2
  rw [hexp, hsum2, hsum1, integral_const_mul, integral_const_mul]
  change (A + -2 * c * B) + c ^ 2 * C = 0
  have : (A + -2 * (B / C) * B) + (B / C) ^ 2 * C = (A * C - B ^ 2) / C := by
    field_simp [hC0]
    ring
  rw [this, show A * C - B ^ 2 = 0 by linarith, zero_div]

/-! ### 2. Real positive-semidefinite bilinear and trace inequalities -/

/-- For a real Hermitian matrix `P`, `Pᵀ = P`. -/
theorem real_isHermitian_transpose {n : Type*} {P : Matrix n n ℝ} (hP : P.IsHermitian) :
    Pᵀ = P := by
  simpa [conjTranspose_eq_transpose_of_trivial] using hP.eq

/-- Quadratic form nonnegativity for real positive-semidefinite matrices on `n → ℝ`. -/
theorem real_posSemidef_quad_nonneg {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} (hP : P.PosSemidef) (x : n → ℝ) :
    0 ≤ dotProduct x (P.mulVec x) := by
  simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hP).2 x

/-- Quadratic form positivity for real positive-definite matrices on `n → ℝ`. -/
theorem real_posDef_quad_pos {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} (hP : P.PosDef) {x : n → ℝ} (hx : x ≠ 0) :
    0 < dotProduct x (P.mulVec x) := by
  simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hP).2 hx

/-- Cauchy--Schwarz inequality for the bilinear form of a real positive-semidefinite matrix. -/
theorem posSemidef_bilinear_cauchy_schwarz {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} (hP : P.PosSemidef) (a b : n → ℝ) :
    (dotProduct a (P.mulVec b)) ^ 2 ≤
      (dotProduct a (P.mulVec a)) * (dotProduct b (P.mulVec b)) := by
  have hPt : Pᵀ = P := real_isHermitian_transpose hP.isHermitian
  have hsymm : dotProduct b (P.mulVec a) = dotProduct a (P.mulVec b) := by
    calc dotProduct b (P.mulVec a)
        = dotProduct (P.vecMul b) a := by rw [dotProduct_mulVec]
      _ = dotProduct (Pᵀ.mulVec b) a := by rw [← mulVec_transpose]
      _ = dotProduct (P.mulVec b) a := by rw [hPt]
      _ = dotProduct a (P.mulVec b) := dotProduct_comm _ _
  have hC : 0 ≤ dotProduct b (P.mulVec b) := real_posSemidef_quad_nonneg hP b
  apply quadratic_discriminant_le hC
  intro t
  have hquad : 0 ≤ dotProduct (a + t • b) (P.mulVec (a + t • b)) :=
    real_posSemidef_quad_nonneg hP (a + t • b)
  have hexp : dotProduct (a + t • b) (P.mulVec (a + t • b)) =
      dotProduct a (P.mulVec a) + 2 * (dotProduct a (P.mulVec b)) * t +
        (dotProduct b (P.mulVec b)) * t ^ 2 := by
    rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, hsymm]
    simp only [smul_eq_mul]
    ring
  linarith

/-- For real positive-semidefinite `P`, every diagonal entry `P i i` is nonnegative. -/
theorem posSemidef_diag_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.PosSemidef) (i : n) : 0 ≤ P i i := by
  have h := real_posSemidef_quad_nonneg hP (Pi.single i 1)
  simpa [mulVec_single, dotProduct_single] using h

/-- Congruence `Aᵀ * Q * A` of a real positive-semidefinite matrix `Q` is positive semidefinite. -/
theorem posSemidef_transpose_mul_mul {n m : Type*} [Fintype n] [Fintype m]
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (A : Matrix n m ℝ) :
    (Aᵀ * Q * A).PosSemidef := by
  have hQ' : (Aᴴ * Q * A).PosSemidef := hQ.conjTranspose_mul_mul_same A
  simpa [conjTranspose_eq_transpose_of_trivial] using hQ'

/-- Real spectral decomposition `Q = U * diag(eig) * Uᴴ` extracted cleanly to avoid
dependent rewrite issues. -/
theorem real_isHermitian_spectral {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.IsHermitian) :
    ∃ (U : Matrix n n ℝ) (eig : n → ℝ),
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      Q = U * diagonal eig * Uᴴ ∧
      (∀ i, eig i = hQ.eigenvalues i) := by
  refine ⟨(hQ.eigenvectorUnitary : Matrix n n ℝ), hQ.eigenvalues,
    (Matrix.mem_unitaryGroup_iff).mp hQ.eigenvectorUnitary.2,
    (Matrix.mem_unitaryGroup_iff').mp hQ.eigenvectorUnitary.2, ?_, fun _ => rfl⟩
  have hspec := hQ.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
    Matrix.star_eq_conjTranspose] using hspec

/-- The trace of the product of two real positive-semidefinite matrices is nonnegative. -/
theorem posSemidef_trace_mul_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace := by
  obtain ⟨U, eig, _, _, hQeq, heig_eq⟩ := real_isHermitian_spectral hQ.isHermitian
  have htr : (P * Q).trace = ((Uᴴ * P * U) * diagonal eig).trace := by
    rw [hQeq]
    calc (P * (U * diagonal eig * Uᴴ)).trace
        = ((P * U * diagonal eig) * Uᴴ).trace := by simp [Matrix.mul_assoc]
      _ = (Uᴴ * (P * U * diagonal eig)).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * P * U) * diagonal eig).trace := by simp [Matrix.mul_assoc]
  rw [htr, Matrix.trace]
  apply Finset.sum_nonneg
  intro i _
  simp only [Matrix.diag_apply, mul_diagonal]
  have hUPU : (Uᴴ * P * U).PosSemidef := hP.conjTranspose_mul_mul_same U
  have hdiag : 0 ≤ (Uᴴ * P * U) i i := posSemidef_diag_nonneg hUPU i
  have heig : 0 ≤ eig i := by rw [heig_eq]; exact hQ.eigenvalues_nonneg i
  exact mul_nonneg hdiag heig

/-- For real positive-semidefinite `P, Q` and real symmetric `M`, `0 ≤ tr(P M Q M)`. -/
theorem posSemidef_trace_mul_symm_mul_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {P Q M : Matrix n n ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hM : Mᵀ = M) :
    0 ≤ (P * M * Q * M).trace := by
  have hMQM : (M * Q * M).PosSemidef := by
    have h := posSemidef_transpose_mul_mul hQ M
    simpa [hM] using h
  have hassoc : P * M * Q * M = P * (M * Q * M) := by simp [Matrix.mul_assoc]
  rw [hassoc]
  exact posSemidef_trace_mul_nonneg hP hMQM

/-! ### 3. Fischer's block matrix determinant inequality -/

/-- For a real positive-semidefinite matrix `X`, `1 ≤ det (1 + X)`. -/
theorem one_le_det_one_add_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosSemidef) :
    1 ≤ (1 + X).det := by
  obtain ⟨U, eig, hUU, hU'U, hXeq, heig_eq⟩ := real_isHermitian_spectral hX.isHermitian
  have h1add : 1 + X = U * diagonal (fun i => 1 + eig i) * Uᴴ := by
    have hdiag : (1 : Matrix n n ℝ) + diagonal eig = diagonal (fun i => 1 + eig i) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    calc 1 + X
        = U * 1 * Uᴴ + U * diagonal eig * Uᴴ := by
            rw [Matrix.mul_one, hUU, hXeq]
      _ = U * (1 + diagonal eig) * Uᴴ := by
            rw [Matrix.mul_add, Matrix.add_mul]
      _ = U * diagonal (fun i => 1 + eig i) * Uᴴ := by
            rw [hdiag]
  have hdetU : U.det * Uᴴ.det = 1 := by
    rw [← det_mul, hUU, det_one]
  rw [h1add, det_mul, det_mul]
  have hrearr : U.det * (diagonal (fun i => 1 + eig i)).det * Uᴴ.det =
      (U.det * Uᴴ.det) * (diagonal (fun i => 1 + eig i)).det := by ring
  rw [hrearr, hdetU, one_mul, det_diagonal]
  have hprod_ge : ∀ (s : Finset n), (∀ i ∈ s, (1 : ℝ) ≤ 1 + eig i) →
      (1 : ℝ) ≤ ∏ i ∈ s, (1 + eig i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro h
      rw [Finset.prod_insert ha]
      have ha1 : (1 : ℝ) ≤ 1 + eig a := h a (Finset.mem_insert_self a s)
      have hs1 : (1 : ℝ) ≤ ∏ i ∈ s, (1 + eig i) :=
        ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      nlinarith
  exact hprod_ge Finset.univ (fun i _ => by
    have : 0 ≤ eig i := by rw [heig_eq]; exact hX.eigenvalues_nonneg i
    linarith)

/-- Monotonicity of determinant under adding a real positive-semidefinite matrix:
if `S` is positive definite and `R` is positive semidefinite, then `det S ≤ det (S + R)`. -/
theorem det_le_det_add_of_posDef_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {S R : Matrix n n ℝ} (hS : S.PosDef) (hR : R.PosSemidef) :
    S.det ≤ (S + R).det := by
  obtain ⟨U, eig, hUU, hU'U, hSeq, heig_eq⟩ := real_isHermitian_spectral hS.isHermitian
  let d : n → ℝ := fun i => (Real.sqrt (eig i))⁻¹
  let T : Matrix n n ℝ := U * diagonal d * Uᴴ
  have hT_herm : Tᴴ = T := by
    simp [T, Matrix.mul_assoc]
  have hTST : T * S * T = 1 := by
    have hd : ∀ i, d i * eig i * d i = 1 := by
      intro i
      have hpos : 0 < eig i := by rw [heig_eq]; exact hS.eigenvalues_pos i
      have hsq : Real.sqrt (eig i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      dsimp [d]
      field_simp [hsq]
      rw [Real.sq_sqrt (le_of_lt hpos)]
    calc T * S * T
        = U * (diagonal d * (Uᴴ * U) * diagonal eig * (Uᴴ * U) * diagonal d) * Uᴴ := by
            simp [T, hSeq, Matrix.mul_assoc]
      _ = U * (diagonal d * diagonal eig * diagonal d) * Uᴴ := by
            rw [hU'U, Matrix.mul_one, Matrix.mul_one]
      _ = U * diagonal (fun i => d i * eig i * d i) * Uᴴ := by
            rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      _ = U * 1 * Uᴴ := by
            have h1 : diagonal (fun i => d i * eig i * d i) = (1 : Matrix n n ℝ) := by
              ext i j
              by_cases hij : i = j
              · subst hij; simp [hd]
              · simp [hij]
            rw [h1]
      _ = 1 := by rw [Matrix.mul_one, hUU]
  have hTRT : (T * R * T).PosSemidef := by
    have h := hR.conjTranspose_mul_mul_same T
    rwa [hT_herm] at h
  have h1 : 1 ≤ (T * (S + R) * T).det := by
    have hsplit : T * (S + R) * T = 1 + T * R * T := by
      rw [Matrix.mul_add, Matrix.add_mul, hTST]
    rw [hsplit]
    exact one_le_det_one_add_of_posSemidef hTRT
  have hTdet_sq : T.det * T.det * S.det = 1 := by
    have h := congrArg Matrix.det hTST
    rw [det_mul, det_mul, det_one] at h
    linarith
  have hSpos : 0 < S.det := hS.det_pos
  have hdet_eq : (T * (S + R) * T).det = T.det * T.det * (S + R).det := by
    rw [det_mul, det_mul]; ring
  have hTsq_pos : 0 < T.det * T.det := by
    nlinarith [sq_nonneg T.det]
  rw [hdet_eq] at h1
  nlinarith

/-- Positive definiteness of the upper-left block of a positive-definite block matrix. -/
theorem posDef_fromBlocks₁₁ {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {D : Matrix κ κ ℝ}
    (hM : (fromBlocks A B Bᵀ D).PosDef) : A.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    have h := congrFun (congrFun (real_isHermitian_transpose hM.isHermitian) (Sum.inl i)) (Sum.inl j)
    simpa [conjTranspose_eq_transpose_of_trivial] using h
  · intro x hx
    have hne : Sum.elim x (0 : κ → ℝ) ≠ 0 := by
      intro h0
      apply hx
      ext i
      have := congrFun h0 (Sum.inl i)
      simpa using this
    have hpos := real_posDef_quad_pos hM hne
    simpa [star_trivial, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type] using hpos

/-- **Fischer's block matrix determinant inequality** for real positive-definite block matrices:
`det [[A, B], [Bᵀ, D]] ≤ det A * det D`. -/
theorem det_fromBlocks_le_mul_of_posDef {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {D : Matrix κ κ ℝ}
    (hM : (fromBlocks A B Bᵀ D).PosDef) :
    (fromBlocks A B Bᵀ D).det ≤ A.det * D.det := by
  have hA : A.PosDef := posDef_fromBlocks₁₁ hM
  have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (ne_of_gt hA.det_pos)
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet A hAunit
  have hschur_det : (fromBlocks A B Bᵀ D).det = A.det * (D - Bᵀ * A⁻¹ * B).det := by
    simpa [Matrix.invOf_eq_nonsing_inv] using
      Matrix.det_fromBlocks₁₁ A B Bᵀ D
  set S : Matrix κ κ ℝ := D - Bᵀ * A⁻¹ * B
  set R : Matrix κ κ ℝ := Bᵀ * A⁻¹ * B
  have hA_symm : Aᵀ = A := real_isHermitian_transpose hA.isHermitian
  have hAinv_symm : A⁻¹ᵀ = A⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hA_symm]
  have hAinv_pd : A⁻¹.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hAinv_symm
    · intro x hx
      have hAx : A⁻¹.mulVec x ≠ 0 := by
        intro h0
        apply hx
        have := congrArg (A.mulVec) h0
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAunit,
          Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact this
      have h := real_posDef_quad_pos hA hAx
      have hcalc : dotProduct x (A⁻¹.mulVec x) =
          dotProduct (A⁻¹.mulVec x) (A.mulVec (A⁻¹.mulVec x)) := by
        calc dotProduct x (A⁻¹.mulVec x)
            = dotProduct (A.mulVec (A⁻¹.mulVec x)) (A⁻¹.mulVec x) := by
                rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAunit, Matrix.one_mulVec]
          _ = dotProduct (A⁻¹.mulVec x) (A.mulVec (A⁻¹.mulVec x)) := dotProduct_comm _ _
      simpa [star_trivial, hcalc] using h
  have hR_psd : R.PosSemidef := posSemidef_transpose_mul_mul hAinv_pd.posSemidef B
  have hS_pd : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · have hD_herm : Dᵀ = D := by
        ext i j
        have h := congrFun (congrFun (real_isHermitian_transpose hM.isHermitian) (Sum.inr i)) (Sum.inr j)
        simpa using h
      have hR_herm : Rᵀ = R := real_isHermitian_transpose hR_psd.isHermitian
      change (D - R)ᴴ = D - R
      rw [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, hD_herm, hR_herm]
    · intro y hy
      let x : ι → ℝ := -(A⁻¹.mulVec (B.mulVec y))
      have hne : Sum.elim x y ≠ 0 := by
        intro h0
        apply hy
        ext j
        have := congrFun h0 (Sum.inr j)
        simpa using this
      have hpos := real_posDef_quad_pos hM hne
      have hAxB : A.mulVec x + B.mulVec y = 0 := by
        dsimp [x]
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAunit,
          Matrix.one_mulVec, neg_add_cancel]
      have hcalc : dotProduct (Sum.elim x y) ((fromBlocks A B Bᵀ D).mulVec (Sum.elim x y)) =
          dotProduct y (S.mulVec y) := by
        have hdot : dotProduct (Sum.elim x y) ((fromBlocks A B Bᵀ D).mulVec (Sum.elim x y)) =
            dotProduct x (A.mulVec x + B.mulVec y) + dotProduct y (Bᵀ.mulVec x + D.mulVec y) := by
          simp [fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
        rw [hdot, hAxB, dotProduct_zero, zero_add]
        dsimp [S, x]
        rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.mulVec_neg, dotProduct_add,
          dotProduct_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        ring
      simpa [star_trivial, hcalc] using hpos
  have hS_le_D : S.det ≤ D.det := by
    have hD_eq : S + R = D := sub_add_cancel D R
    rw [← hD_eq]
    exact det_le_det_add_of_posDef_posSemidef hS_pd hR_psd
  rw [hschur_det]
  exact mul_le_mul_of_nonneg_left hS_le_D (le_of_lt hA.det_pos)

/-! ### 4. Spherical harmonic eigenvalues -/

/-- Eigenvalue `λ_ℓ = ℓ (ℓ + d - 1)` of the Laplacian on the unit sphere `S^d`. -/
def sphHarmEig (d ℓ : ℕ) : ℝ := (ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1)

theorem sphHarmEig_zero (d : ℕ) : sphHarmEig d 0 = 0 := by
  simp [sphHarmEig]

theorem sphHarmEig_one (d : ℕ) : sphHarmEig d 1 = (d : ℝ) := by
  simp [sphHarmEig]

/-- For `d ≥ 2` and `ℓ ≥ 2`, `λ_ℓ - d > 0` (Theorem 5.1). -/
theorem sphHarmEig_sub_dim_pos {d ℓ : ℕ} (hd : 2 ≤ d) (hℓ : 2 ≤ ℓ) :
    0 < sphHarmEig d ℓ - (d : ℝ) := by
  unfold sphHarmEig
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hℓ' : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  nlinarith

/-- In dimension `n ≥ 2` (sphere `S^{n-1}`), `λ_k = k(k + n - 2)`. -/
def finslerSphEig (n k : ℕ) : ℝ := (k : ℝ) * ((k : ℝ) + (n : ℝ) - 2)

theorem finslerSphEig_zero (n : ℕ) : finslerSphEig n 0 = 0 := by
  simp [finslerSphEig]

theorem finslerSphEig_one_sub (n : ℕ) :
    finslerSphEig n 1 - 2 * (n : ℝ) = -((n : ℝ) + 1) := by
  unfold finslerSphEig; ring

theorem finslerSphEig_two_sub (n : ℕ) :
    finslerSphEig n 2 - 2 * (n : ℝ) = 0 := by
  unfold finslerSphEig; ring

theorem finslerSphEig_three_le_sub {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    (n : ℝ) + 3 ≤ finslerSphEig n k - 2 * (n : ℝ) := by
  unfold finslerSphEig
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith

/-! ### 5. Exact spherical means on `S²` -/

/-- Normalized surface mean of a function `F : ℝ × ℝ × ℝ → ℝ` over the unit sphere `S²`,
parametrized in spherical coordinates `(θ, φ) ∈ [0, π] × [0, 2π]`. -/
noncomputable def sphere2Mean (F : ℝ × ℝ × ℝ → ℝ) : ℝ :=
  (1 / (4 * Real.pi)) *
    ∫ θ in (0 : ℝ)..Real.pi,
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        F (Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ) * Real.sin θ

/-- Elementary `φ`-integral: `∫_0^{2π} 1 dφ = 2π`. -/
theorem integral_one_zero_two_pi : ∫ _φ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) = 2 * Real.pi := by
  simp

/-- Elementary `φ`-integral: `∫_0^{2π} cos² φ dφ = π`. -/
theorem integral_cos_sq_zero_two_pi :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), (Real.cos φ) ^ 2 = Real.pi := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun φ => φ / 2 + Real.sin (2 * φ) / 4) ((Real.cos x) ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun φ : ℝ => φ / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
    have h2 : HasDerivAt (fun φ : ℝ => Real.sin (2 * φ) / 4)
        (Real.cos (2 * x) * 2 / 4) x := by
      have ha : HasDerivAt (fun φ : ℝ => 2 * φ) 2 x := by
        simpa using (hasDerivAt_id x).const_mul 2
      exact (ha.sin).div_const 4
    convert h1.add h2 using 1
    rw [Real.cos_two_mul]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.pow 2).intervalIntegrable _ _)]
  have hsin4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    have : 2 * (2 * Real.pi) = ((4 : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [this, Real.sin_nat_mul_pi]
  simp [hsin4]

/-- Elementary `θ`-integral: `∫_0^π sin θ * cos^k θ dθ = (1 - (-1)^(k+1)) / (k+1)`. -/
theorem integral_sin_mul_cos_pow (k : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * (Real.cos θ) ^ k =
      (1 - (-1 : ℝ) ^ (k + 1)) / ((k : ℝ) + 1) := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun θ => -((Real.cos θ) ^ (k + 1)) / ((k : ℝ) + 1))
        (Real.sin x * (Real.cos x) ^ k) x := by
    intro x _
    have hcos : HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos x
    have h1 : HasDerivAt (fun θ => (Real.cos θ) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (Real.cos x) ^ k * (-Real.sin x)) x :=
      hcos.pow (k + 1)
    have h2 := h1.neg.div_const ((k : ℝ) + 1)
    convert h2 using 1
    have hne : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous (fun θ => Real.sin θ * (Real.cos θ) ^ k)).intervalIntegrable _ _)]
  simp only [Real.cos_pi, Real.cos_zero, one_pow]
  ring

theorem integral_sin_zero_pi : ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ = 2 := by
  have h := integral_sin_mul_cos_pow 0
  norm_num at h
  exact h

theorem integral_sin_mul_cos_sq_zero_pi :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * (Real.cos θ) ^ 2 = 2 / 3 := by
  have h := integral_sin_mul_cos_pow 2
  norm_num at h
  exact h

theorem integral_sin_mul_cos_pow4_zero_pi :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * (Real.cos θ) ^ 4 = 2 / 5 := by
  have h := integral_sin_mul_cos_pow 4
  norm_num at h
  exact h

theorem integral_sin_mul_cos_pow6_zero_pi :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * (Real.cos θ) ^ 6 = 2 / 7 := by
  have h := integral_sin_mul_cos_pow 6
  norm_num at h
  exact h

theorem integral_sin_cube_zero_pi :
    ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 3 = 4 / 3 := by
  have heq : (fun θ => (Real.sin θ) ^ 3) =
      fun θ => Real.sin θ - Real.sin θ * (Real.cos θ) ^ 2 := by
    ext θ
    calc (Real.sin θ) ^ 3 = Real.sin θ * (Real.sin θ) ^ 2 := by ring
      _ = Real.sin θ * (1 - (Real.cos θ) ^ 2) := by rw [Real.sin_sq]
      _ = Real.sin θ - Real.sin θ * (Real.cos θ) ^ 2 := by ring
  have hsub : ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ - Real.sin θ * (Real.cos θ) ^ 2) =
      (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ) -
      (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * (Real.cos θ) ^ 2) :=
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous Real.sin).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun θ => Real.sin θ * (Real.cos θ) ^ 2)).intervalIntegrable _ _)
  rw [heq, hsub, integral_sin_zero_pi, integral_sin_mul_cos_sq_zero_pi]
  norm_num

theorem integral_sin_cube_cos_sq_zero_pi :
    ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 3 * (Real.cos θ) ^ 2 = 4 / 15 := by
  have heq : (fun θ => (Real.sin θ) ^ 3 * (Real.cos θ) ^ 2) =
      fun θ => Real.sin θ * (Real.cos θ) ^ 2 - Real.sin θ * (Real.cos θ) ^ 4 := by
    ext θ
    calc (Real.sin θ) ^ 3 * (Real.cos θ) ^ 2
        = Real.sin θ * (Real.sin θ) ^ 2 * (Real.cos θ) ^ 2 := by ring
      _ = Real.sin θ * (1 - (Real.cos θ) ^ 2) * (Real.cos θ) ^ 2 := by rw [Real.sin_sq]
      _ = Real.sin θ * (Real.cos θ) ^ 2 - Real.sin θ * (Real.cos θ) ^ 4 := by ring
  have hsub : ∫ θ in (0 : ℝ)..Real.pi,
        (Real.sin θ * (Real.cos θ) ^ 2 - Real.sin θ * (Real.cos θ) ^ 4) =
      (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * (Real.cos θ) ^ 2) -
      (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * (Real.cos θ) ^ 4) :=
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous (fun θ => Real.sin θ * (Real.cos θ) ^ 2)).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun θ => Real.sin θ * (Real.cos θ) ^ 4)).intervalIntegrable _ _)
  rw [heq, hsub, integral_sin_mul_cos_sq_zero_pi, integral_sin_mul_cos_pow4_zero_pi]
  norm_num

theorem integral_sin_cube_cos_pow4_zero_pi :
    ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 3 * (Real.cos θ) ^ 4 = 4 / 35 := by
  have heq : (fun θ => (Real.sin θ) ^ 3 * (Real.cos θ) ^ 4) =
      fun θ => Real.sin θ * (Real.cos θ) ^ 4 - Real.sin θ * (Real.cos θ) ^ 6 := by
    ext θ
    calc (Real.sin θ) ^ 3 * (Real.cos θ) ^ 4
        = Real.sin θ * (Real.sin θ) ^ 2 * (Real.cos θ) ^ 4 := by ring
      _ = Real.sin θ * (1 - (Real.cos θ) ^ 2) * (Real.cos θ) ^ 4 := by rw [Real.sin_sq]
      _ = Real.sin θ * (Real.cos θ) ^ 4 - Real.sin θ * (Real.cos θ) ^ 6 := by ring
  have hsub : ∫ θ in (0 : ℝ)..Real.pi,
        (Real.sin θ * (Real.cos θ) ^ 4 - Real.sin θ * (Real.cos θ) ^ 6) =
      (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * (Real.cos θ) ^ 4) -
      (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * (Real.cos θ) ^ 6) :=
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous (fun θ => Real.sin θ * (Real.cos θ) ^ 4)).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun θ => Real.sin θ * (Real.cos θ) ^ 6)).intervalIntegrable _ _)
  rw [heq, hsub, integral_sin_mul_cos_pow4_zero_pi, integral_sin_mul_cos_pow6_zero_pi]
  norm_num

/-- Exact mean of `1` over `S²` is `1`. -/
theorem sphere2Mean_one : sphere2Mean (fun _ => 1) = 1 := by
  unfold sphere2Mean
  simp only [one_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul, integral_sin_zero_pi]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]
  norm_num

/-- Exact mean of `x₁²` over `S²` is `1/3`. -/
theorem sphere2Mean_x1_sq : sphere2Mean (fun p => p.1 ^ 2) = 1 / 3 := by
  unfold sphere2Mean
  have hinner : ∀ θ : ℝ,
      ∫ φ in (0 : ℝ)..(2 * Real.pi), (Real.sin θ * Real.cos φ) ^ 2 * Real.sin θ =
        (Real.sin θ) ^ 3 * Real.pi := by
    intro θ
    have hfn : (fun φ => (Real.sin θ * Real.cos φ) ^ 2 * Real.sin θ) =
        fun φ => (Real.sin θ) ^ 3 * (Real.cos φ) ^ 2 := by ext φ; ring
    rw [hfn, intervalIntegral.integral_const_mul, integral_cos_sq_zero_two_pi]
  simp_rw [hinner]
  rw [intervalIntegral.integral_mul_const, integral_sin_cube_zero_pi]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]

/-- Exact mean of `x₃²` over `S²` is `1/3`. -/
theorem sphere2Mean_x3_sq : sphere2Mean (fun p => p.2.2 ^ 2) = 1 / 3 := by
  unfold sphere2Mean
  have hinner : ∀ θ : ℝ,
      ∫ _φ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ 2 * Real.sin θ =
        (2 * Real.pi) * (Real.sin θ * (Real.cos θ) ^ 2) := by
    intro θ
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul, integral_sin_mul_cos_sq_zero_pi]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]
  norm_num

/-- Exact mean of `x₃⁴` over `S²` is `1/5`. -/
theorem sphere2Mean_x3_pow4 : sphere2Mean (fun p => p.2.2 ^ 4) = 1 / 5 := by
  unfold sphere2Mean
  have hinner : ∀ θ : ℝ,
      ∫ _φ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ 4 * Real.sin θ =
        (2 * Real.pi) * (Real.sin θ * (Real.cos θ) ^ 4) := by
    intro θ
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul, integral_sin_mul_cos_pow4_zero_pi]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]
  norm_num

/-- Exact mean of `x₁² x₃²` over `S²` is `1/15`. -/
theorem sphere2Mean_x1_sq_x3_sq : sphere2Mean (fun p => p.1 ^ 2 * p.2.2 ^ 2) = 1 / 15 := by
  unfold sphere2Mean
  have hinner : ∀ θ : ℝ,
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (Real.sin θ * Real.cos φ) ^ 2 * (Real.cos θ) ^ 2 * Real.sin θ =
        ((Real.sin θ) ^ 3 * (Real.cos θ) ^ 2) * Real.pi := by
    intro θ
    have hfn : (fun φ => (Real.sin θ * Real.cos φ) ^ 2 * (Real.cos θ) ^ 2 * Real.sin θ) =
        fun φ => ((Real.sin θ) ^ 3 * (Real.cos θ) ^ 2) * (Real.cos φ) ^ 2 := by ext φ; ring
    rw [hfn, intervalIntegral.integral_const_mul, integral_cos_sq_zero_two_pi]
  simp_rw [hinner]
  rw [intervalIntegral.integral_mul_const, integral_sin_cube_cos_sq_zero_pi]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]

/-- Exact mean of `x₁² x₃⁴` over `S²` is `1/35`. -/
theorem sphere2Mean_x1_sq_x3_pow4 : sphere2Mean (fun p => p.1 ^ 2 * p.2.2 ^ 4) = 1 / 35 := by
  unfold sphere2Mean
  have hinner : ∀ θ : ℝ,
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (Real.sin θ * Real.cos φ) ^ 2 * (Real.cos θ) ^ 4 * Real.sin θ =
        ((Real.sin θ) ^ 3 * (Real.cos θ) ^ 4) * Real.pi := by
    intro θ
    have hfn : (fun φ => (Real.sin θ * Real.cos φ) ^ 2 * (Real.cos θ) ^ 4 * Real.sin θ) =
        fun φ => ((Real.sin θ) ^ 3 * (Real.cos θ) ^ 4) * (Real.cos φ) ^ 2 := by ext φ; ring
    rw [hfn, intervalIntegral.integral_const_mul, integral_cos_sq_zero_two_pi]
  simp_rw [hinner]
  rw [intervalIntegral.integral_mul_const, integral_sin_cube_cos_pow4_zero_pi]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]

/-- Linearity of `sphere2Mean` for continuous functions on `ℝ × ℝ × ℝ`. -/
theorem sphere2Mean_add {F G : ℝ × ℝ × ℝ → ℝ} (hF : Continuous F) (hG : Continuous G) :
    sphere2Mean (fun p => F p + G p) = sphere2Mean F + sphere2Mean G := by
  unfold sphere2Mean
  have hmap : Continuous (fun q : ℝ × ℝ =>
      (Real.sin q.1 * Real.cos q.2, Real.sin q.1 * Real.sin q.2, Real.cos q.1)) :=
    ((Real.continuous_sin.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd)).prodMk
      (((Real.continuous_sin.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd)).prodMk
        (Real.continuous_cos.comp continuous_fst))
  have hFinner : ∀ θ : ℝ,
      Continuous (fun φ => F (Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ) * Real.sin θ) := by
    intro θ
    exact (hF.comp (hmap.comp (continuous_const.prodMk continuous_id))).mul continuous_const
  have hGinner : ∀ θ : ℝ,
      Continuous (fun φ => G (Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ) * Real.sin θ) := by
    intro θ
    exact (hG.comp (hmap.comp (continuous_const.prodMk continuous_id))).mul continuous_const
  have h1 : ∀ θ : ℝ,
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (F (Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ) +
         G (Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ)) * Real.sin θ =
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        F (Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ) * Real.sin θ) +
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        G (Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ) * Real.sin θ) := by
    intro θ
    simp_rw [add_mul]
    exact intervalIntegral.integral_add ((hFinner θ).intervalIntegrable _ _) ((hGinner θ).intervalIntegrable _ _)
  simp_rw [h1]
  have hFouter : Continuous (fun θ =>
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        F (Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ) * Real.sin θ) := by
    have hcont : Continuous (fun q : ℝ × ℝ =>
        F (Real.sin q.1 * Real.cos q.2, Real.sin q.1 * Real.sin q.2, Real.cos q.1) * Real.sin q.1) :=
      (hF.comp hmap).mul (Real.continuous_sin.comp continuous_fst)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont 0 (2 * Real.pi)
  have hGouter : Continuous (fun θ =>
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        G (Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ) * Real.sin θ) := by
    have hcont : Continuous (fun q : ℝ × ℝ =>
        G (Real.sin q.1 * Real.cos q.2, Real.sin q.1 * Real.sin q.2, Real.cos q.1) * Real.sin q.1) :=
      (hG.comp hmap).mul (Real.continuous_sin.comp continuous_fst)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont 0 (2 * Real.pi)
  rw [intervalIntegral.integral_add (hFouter.intervalIntegrable _ _) (hGouter.intervalIntegrable _ _)]
  ring

theorem sphere2Mean_const_mul (c : ℝ) (F : ℝ × ℝ × ℝ → ℝ) :
    sphere2Mean (fun p => c * F p) = c * sphere2Mean F := by
  unfold sphere2Mean
  have h1 : ∀ θ : ℝ,
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        c * F (Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ) * Real.sin θ =
      c * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        F (Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ) * Real.sin θ := by
    intro θ
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul c _
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul]
  ring

end ConvexFronts
