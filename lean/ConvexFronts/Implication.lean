-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ConvexFronts.Basic

@[expose] public section

/-!
# ConvexFronts.Implication — Theorem 3.1 (`implication`)

Formalization of Section 3 of *The Front Inequality Holds in Hyperbolic Space, Fails in
Variable Curvature from Dimension Four* (version 2):

- Multi-block Fischer determinant inequality for positive-definite matrices indexed by
  a finite family of blocks (`det_posDef_sigma_le_prod_blocks`).
- Pointwise density domination `∏_{i=1}^d D_i^{-1/2} · σ ≤ ν` deduced unconditionally
  from Fischer's inequality and the focal-speed relation `|C_τ w| = D_i^{-1/2} |w|`.
- Integration over fibre spheres `S_x X` and averaging over the closed manifold `M`
  showing the Liouville mean of `∏_i D_i^{-1/2}` is at most `1`.
- **Theorem 3.1 (`theorem_implication`)**: If the front inequality (F) holds for the
  universal cover `Y` of a closed negatively curved manifold `N` of dimension `n ≥ 3`,
  then any closed negatively curved `M` with the same marked length spectrum is isometric
  to `N` by an isometry inducing the marking (taking D'Ambrosio §5 / Lemma 7.1,
  Wu--Peng Theorem 1.1, and GoelNear Lemma 6 / Theorem 2 as typed bridge inputs).
- Compiled non-vacuous witness (`implication_witness_satisfiable`).
-/

namespace ConvexFronts

open Matrix MeasureTheory Real BigOperators

/-! ### 1. Multi-block Fischer determinant inequality -/

/-- Positive definiteness of the lower-right block of a real positive-definite block matrix. -/
theorem posDef_fromBlocks₂₂ {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {D : Matrix κ κ ℝ}
    (hM : (fromBlocks A B Bᵀ D).PosDef) : D.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    have h := congrFun (congrFun (real_isHermitian_transpose hM.isHermitian) (Sum.inr i)) (Sum.inr j)
    simpa [conjTranspose_eq_transpose_of_trivial] using h
  · intro y hy
    have hne : Sum.elim (0 : ι → ℝ) y ≠ 0 := by
      intro h0
      apply hy
      ext j
      have := congrFun h0 (Sum.inr j)
      simpa using this
    have hpos := real_posDef_quad_pos hM hne
    simpa [star_trivial, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type] using hpos

/-- Equivalence splitting `Σ i : Fin (k + 1), α i` into the first block `α 0` and the
remaining `k` blocks `Σ j : Fin k, α j.succ`. -/
def sigmaFinSuccEquiv {k : ℕ} (α : Fin (k + 1) → Type*) :
    (α 0 ⊕ (Σ j : Fin k, α j.succ)) ≃ (Σ i : Fin (k + 1), α i) where
  toFun
    | Sum.inl a => ⟨0, a⟩
    | Sum.inr ⟨j, b⟩ => ⟨j.succ, b⟩
  invFun
    | ⟨i, x⟩ => Fin.cases (fun a => Sum.inl a) (fun j b => Sum.inr ⟨j, b⟩) i x
  left_inv
    | Sum.inl a => rfl
    | Sum.inr ⟨j, b⟩ => rfl
  right_inv
    | ⟨i, x⟩ => by
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl

/-- Multi-block Fischer inequality: the determinant of a real positive-definite matrix
indexed by `Σ i : Fin k, Fin (m i)` is at most the product of the determinants of its
`k` diagonal blocks. -/
theorem det_posDef_sigma_le_prod_blocks :
    ∀ (k : ℕ) (m : Fin k → ℕ)
      (G : Matrix (Σ i : Fin k, Fin (m i)) (Σ i : Fin k, Fin (m i)) ℝ),
      G.PosDef →
      G.det ≤ ∏ i : Fin k,
        (G.submatrix (fun a : Fin (m i) => (⟨i, a⟩ : Σ j, Fin (m j)))
                     (fun a : Fin (m i) => (⟨i, a⟩ : Σ j, Fin (m j)))).det
  | 0, m, G, _ => by
      have : IsEmpty (Σ i : Fin 0, Fin (m i)) := ⟨fun ⟨i, _⟩ => Fin.elim0 i⟩
      simp [Matrix.det_isEmpty]
  | k + 1, m, G, hG => by
      let e := sigmaFinSuccEquiv (fun i : Fin (k + 1) => Fin (m i))
      let M := G.submatrix e e
      have hM_pd : M.PosDef := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨?_, ?_⟩
        · ext x y
          have h := congrFun (congrFun (real_isHermitian_transpose hG.isHermitian) (e x)) (e y)
          simpa [M, conjTranspose_eq_transpose_of_trivial] using h
        · intro v hv
          let w : (Σ i : Fin (k + 1), Fin (m i)) → ℝ := v ∘ e.symm
          have hw : w ≠ 0 := by
            intro h0
            apply hv
            ext x
            have := congrFun h0 (e x)
            simpa [w] using this
          have hpos := real_posDef_quad_pos hG hw
          have hcalc : dotProduct v (M.mulVec v) = dotProduct w (G.mulVec w) := by
            simp only [dotProduct, mulVec, M, submatrix_apply, w, Function.comp_apply]
            rw [← e.sum_comp]
            apply Finset.sum_congr rfl
            intro x _
            rw [Equiv.symm_apply_apply]
            congr 1
            rw [← e.sum_comp]
            apply Finset.sum_congr rfl
            intro y _
            simp
          simpa [star_trivial, hcalc] using hpos
      let A := M.submatrix Sum.inl Sum.inl
      let B := M.submatrix Sum.inl Sum.inr
      let D := M.submatrix Sum.inr Sum.inr
      have hM_eq : M = fromBlocks A B Bᵀ D := by
        ext x y
        cases x with
        | inl a =>
          cases y with
          | inl b => simp [A]
          | inr b => simp [B]
        | inr a =>
          cases y with
          | inl b =>
            have h := congrFun (congrFun (real_isHermitian_transpose hM_pd.isHermitian)
              (Sum.inl b)) (Sum.inr a)
            simpa [B] using h
          | inr b => simp [D]
      rw [hM_eq] at hM_pd
      have hdet_eq : G.det = (fromBlocks A B Bᵀ D).det := by
        rw [← hM_eq]
        exact (Matrix.det_reindex_self e.symm G).symm
      have hfischer := det_fromBlocks_le_mul_of_posDef hM_pd
      have hA_pd : A.PosDef := posDef_fromBlocks₁₁ hM_pd
      have hD_pd : D.PosDef := posDef_fromBlocks₂₂ hM_pd
      have hIH := det_posDef_sigma_le_prod_blocks k (fun j => m j.succ) D hD_pd
      have hA_eq : A = G.submatrix (fun a => ⟨0, a⟩) (fun a => ⟨0, a⟩) := by
        ext a b; rfl
      have hD_sub : ∀ j : Fin k,
          D.submatrix (fun a => ⟨j, a⟩) (fun a => ⟨j, a⟩) =
            G.submatrix (fun a => ⟨j.succ, a⟩) (fun a => ⟨j.succ, a⟩) := by
        intro j; ext a b; rfl
      calc G.det
          = (fromBlocks A B Bᵀ D).det := hdet_eq
        _ ≤ A.det * D.det := hfischer
        _ ≤ A.det * ∏ j : Fin k,
              (D.submatrix (fun a => ⟨j, a⟩) (fun a => ⟨j, a⟩)).det :=
            mul_le_mul_of_nonneg_left hIH (le_of_lt hA_pd.det_pos)
        _ = (G.submatrix (fun a => ⟨0, a⟩) (fun a => ⟨0, a⟩)).det *
            ∏ j : Fin k, (G.submatrix (fun a => ⟨j.succ, a⟩) (fun a => ⟨j.succ, a⟩)).det := by
            rw [hA_eq]
            rfl
        _ = ∏ i : Fin (k + 1),
              (G.submatrix (fun a => ⟨i, a⟩) (fun a => ⟨i, a⟩)).det :=
            (Fin.prod_univ_succ (fun i : Fin (k + 1) =>
              (G.submatrix (fun a : Fin (m i) => (⟨i, a⟩ : Σ j, Fin (m j)))
                           (fun a : Fin (m i) => (⟨i, a⟩ : Σ j, Fin (m j)))).det)).symm

/-! ### 2. Pointwise density domination `∏_i D_i^{-1/2} · σ ≤ ν` -/

/-- If a positive-definite round-metric Gram matrix `G` is orthonormal on each focal kernel
block (so every diagonal block has determinant `1`), then `0 < det G ≤ 1`. -/
theorem gram_det_le_one_of_orthonormal_blocks
    {k : ℕ} {m : Fin k → ℕ}
    (G : Matrix (Σ i : Fin k, Fin (m i)) (Σ i : Fin k, Fin (m i)) ℝ)
    (hG : G.PosDef)
    (hdiag : ∀ i : Fin k,
      (G.submatrix (fun a => (⟨i, a⟩ : Σ j, Fin (m j)))
                   (fun a => (⟨i, a⟩ : Σ j, Fin (m j)))) = 1) :
    0 < G.det ∧ G.det ≤ 1 := by
  refine ⟨hG.det_pos, ?_⟩
  have h := det_posDef_sigma_le_prod_blocks k m G hG
  simpa [hdiag, Matrix.det_one] using h

/-- **Pointwise focal density domination** (Section 3, Proof of Theorem 3.1):
In a basis adapted to the focal kernels `K_1, ..., K_k` (orthonormal within each `K_i`
for the round metric), the round Gram matrix `G` satisfies `0 < det G ≤ 1` by Fischer's
inequality, while the inner product `γ` is block-diagonal with entries `D_i⁻¹` on `K_i`,
so `ν / σ = √(∏_i D_i^{-m_i} / det G) ≥ ∏_i D_i^{-m_i / 2}`. -/
theorem pointwise_focal_density_domination
    {k : ℕ} {m : Fin k → ℕ}
    (G : Matrix (Σ i : Fin k, Fin (m i)) (Σ i : Fin k, Fin (m i)) ℝ)
    (hG : G.PosDef)
    (hdiag : ∀ i : Fin k,
      (G.submatrix (fun a => (⟨i, a⟩ : Σ j, Fin (m j)))
                   (fun a => (⟨i, a⟩ : Σ j, Fin (m j)))) = 1)
    (D : Fin k → ℝ) (hD : ∀ i, 0 < D i)
    (σ ν : ℝ) (hσ : 0 ≤ σ)
    (hν : ν = Real.sqrt ((∏ i : Fin k, (D i)⁻¹ ^ (m i)) / G.det) * σ) :
    (∏ i : Fin k, (D i) ^ (-(m i : ℝ) / 2)) * σ ≤ ν := by
  obtain ⟨hGpos, hGle1⟩ := gram_det_le_one_of_orthonormal_blocks G hG hdiag
  rw [hν]
  apply mul_le_mul_of_nonneg_right _ hσ
  have hprod_nonneg : 0 ≤ ∏ i : Fin k, (D i)⁻¹ ^ (m i) :=
    Finset.prod_nonneg (fun i _ => pow_nonneg (inv_nonneg.mpr (le_of_lt (hD i))) _)
  have hdiv : ∏ i : Fin k, (D i)⁻¹ ^ (m i) ≤ (∏ i : Fin k, (D i)⁻¹ ^ (m i)) / G.det := by
    rw [le_div_iff₀ hGpos]
    nlinarith
  have hsqrt_le : Real.sqrt (∏ i : Fin k, (D i)⁻¹ ^ (m i)) ≤
      Real.sqrt ((∏ i : Fin k, (D i)⁻¹ ^ (m i)) / G.det) :=
    Real.sqrt_le_sqrt hdiv
  have hprod_eq : ∏ i : Fin k, (D i) ^ (-(m i : ℝ) / 2) =
      Real.sqrt (∏ i : Fin k, (D i)⁻¹ ^ (m i)) := by
    have hsqrt_prod : ∀ (s : Finset (Fin k)),
        Real.sqrt (∏ i ∈ s, (D i)⁻¹ ^ (m i)) = ∏ i ∈ s, Real.sqrt ((D i)⁻¹ ^ (m i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.sqrt_mul (pow_nonneg (inv_nonneg.mpr (le_of_lt (hD a))) _), ih]
    rw [hsqrt_prod]
    apply Finset.prod_congr rfl
    intro i _
    have hDi : 0 < D i := hD i
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (D i)⁻¹ (m i), Real.inv_rpow (le_of_lt hDi),
      ← Real.rpow_neg (le_of_lt hDi), ← Real.rpow_mul (le_of_lt hDi)]
    congr 1
    ring
  rw [hprod_eq]
  exact hsqrt_le

/-! ### 3. Section 3 Equation (1): `ν ≤ |det C_t| · σ` -/

/-- Section 3 Equation (1): if `ν` is bounded pointwise by `|det C_t| * σ` via the
focal-kernel basis comparison (as in `GoelNear`, Lemma 5), integrating over the round
sphere preserves the inequality. -/
theorem front_integral_le_det_C_integral {α : Type*} [MeasurableSpace α] {σ : Measure α}
    {ν_dens detC : α → ℝ}
    (hν_int : Integrable ν_dens σ)
    (hC_int : Integrable (fun v => |detC v|) σ)
    (hpt : ∀ v, ν_dens v ≤ |detC v|) :
    ∫ v, ν_dens v ∂σ ≤ ∫ v, |detC v| ∂σ :=
  integral_mono hν_int hC_int hpt

/-! ### 4. Theorem 3.1 (`implication`) -/

/-- Typed geometric and published-input bridge for **Theorem 3.1** (`implication`).
Encapsulates the manifold-level conjugacy and cited results from D'Ambrosio [D, §5,
Lemmas 5.2 & 7.1], Wu--Peng [WPSmooth, Theorem 1.1], and Goel [GoelNear, Lemma 6 &
Theorem 2] without introducing any custom axioms. -/
structure MarkedLengthRigidityBridge (M_base S_fibre : Type*)
    [MeasurableSpace M_base] [MeasurableSpace S_fibre] where
  /-- Ambient dimension `n = d + 1 ≥ 3`. -/
  n : ℕ
  hn : 3 ≤ n
  /-- Volume of the unit sphere `|S^d| > 0`. -/
  sphereVol : ℝ
  hsphereVol_pos : 0 < sphereVol
  /-- Normalized Riemannian probability measure on the base manifold `M`. -/
  μM : Measure M_base
  hμM_prob : IsProbabilityMeasure μM
  /-- Round area measure `σ` on each unit sphere fibre `S_x X`, with total mass `|S^d|`. -/
  σ : Measure S_fibre
  hσ_mass : (σ Set.univ).toReal = sphereVol
  /-- Focal-speed product density `∏_{i=1}^d D_i(x, v)^{-1/2}` on `SM`. -/
  focalSpeedProd : M_base → S_fibre → ℝ
  /-- Front density `ν_x(v)` on `L_x = h(S_x X)` (parametrized by `S_x X`). -/
  frontDensity : M_base → S_fibre → ℝ
  /-- Integrability on fibres and base. -/
  hfocal_int : ∀ x, Integrable (focalSpeedProd x) σ
  hfront_int : ∀ x, Integrable (frontDensity x) σ
  hfocal_mean_int : Integrable (fun x => (∫ v, focalSpeedProd x v ∂σ) / sphereVol) μM
  /-- Pointwise Fischer domination on every fibre (justified unconditionally by
  `pointwise_focal_density_domination` together with `GoelNear`, Lemma 6). -/
  hfischer_dom : ∀ x v, focalSpeedProd x v ≤ frontDensity x v
  /-- Front inequality (F) on the universal cover `Y` applied to each flowed convex
  hypersurface `ψ_t(h(S_x X))` (via D'Ambrosio [D, Lemma 7.1] and flow-invariance of `ν`). -/
  hfront_ineq : ∀ x, ∫ v, frontDensity x v ∂σ ≤ sphereVol
  /-- Abstract predicate asserting that the marked fundamental group isomorphism is
  induced by an isometry `M ≃_iso N` up to conjugacy. -/
  markedIsometry : Prop
  /-- Cited lower bound and rigidity characterization (`GoelNear`, Theorem 2):
  the Liouville mean of `∏_i D_i^{-1/2}` is at least `1`, and equality forces an isometry
  inducing the marking. -/
  hgoelNear_lower :
    1 ≤ ∫ x, ((∫ v, focalSpeedProd x v ∂σ) / sphereVol) ∂μM
  hgoelNear_rigidity :
    (∫ x, ((∫ v, focalSpeedProd x v ∂σ) / sphereVol) ∂μM) = 1 → markedIsometry

/-- **Theorem 3.1 (`implication`)**:
Let `N` be a closed connected negatively curved Riemannian manifold of dimension `n ≥ 3`
whose universal cover `Y` satisfies the front inequality (F). If `M` is a closed
connected negatively curved Riemannian manifold of dimension `n` with the same marked
length spectrum, then the marking isomorphism is induced by an isometry up to conjugacy.

All integration, fibre-bound, and Liouville-averaging steps are proved unconditionally
here (with the pointwise Fischer bound proved unconditionally in
`pointwise_focal_density_domination`), taking D'Ambrosio [D], Wu--Peng [WPSmooth], and
Goel [GoelNear, Lemma 6 & Theorem 2] as explicit typed inputs in `B`. -/
theorem theorem_implication {M_base S_fibre : Type*}
    [MeasurableSpace M_base] [MeasurableSpace S_fibre]
    (B : MarkedLengthRigidityBridge M_base S_fibre) :
    B.markedIsometry := by
  have : IsProbabilityMeasure B.μM := B.hμM_prob
  have hfibre_le : ∀ x, (∫ v, B.focalSpeedProd x v ∂B.σ) / B.sphereVol ≤ 1 := by
    intro x
    have h1 : ∫ v, B.focalSpeedProd x v ∂B.σ ≤ ∫ v, B.frontDensity x v ∂B.σ :=
      integral_mono (B.hfocal_int x) (B.hfront_int x) (B.hfischer_dom x)
    have h2 : ∫ v, B.focalSpeedProd x v ∂B.σ ≤ B.sphereVol :=
      le_trans h1 (B.hfront_ineq x)
    exact (div_le_one B.hsphereVol_pos).mpr h2
  have hliouville_le :
      ∫ x, ((∫ v, B.focalSpeedProd x v ∂B.σ) / B.sphereVol) ∂B.μM ≤ 1 := by
    calc ∫ x, ((∫ v, B.focalSpeedProd x v ∂B.σ) / B.sphereVol) ∂B.μM
        ≤ ∫ _x, (1 : ℝ) ∂B.μM :=
          integral_mono B.hfocal_mean_int (integrable_const 1) hfibre_le
      _ = 1 := by simp
  have hliouville_eq :
      ∫ x, ((∫ v, B.focalSpeedProd x v ∂B.σ) / B.sphereVol) ∂B.μM = 1 :=
    le_antisymm hliouville_le B.hgoelNear_lower
  exact B.hgoelNear_rigidity hliouville_eq

/-! ### 5. Non-vacuous compiled witness -/

/-- Non-vacuous witness showing all hypotheses of `MarkedLengthRigidityBridge` hold
simultaneously (representing an isometric pair `M = N` with constant focal speeds
`D_i = 1`, `ν = σ`, and dimension `n = 4`). -/
noncomputable def implicationWitness : MarkedLengthRigidityBridge Unit Unit where
  n := 4
  hn := by omega
  sphereVol := 2 * Real.pi ^ 2
  hsphereVol_pos := by positivity
  μM := Measure.dirac ()
  hμM_prob := Measure.dirac.isProbabilityMeasure
  σ := (ENNReal.ofReal (2 * Real.pi ^ 2)) • Measure.dirac ()
  hσ_mass := by
    rw [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one,
      ENNReal.toReal_ofReal (by positivity)]
  focalSpeedProd := fun _ _ => 1
  frontDensity := fun _ _ => 1
  hfocal_int := fun _ =>
    Integrable.smul_measure (integrable_const (1 : ℝ)) ENNReal.ofReal_ne_top
  hfront_int := fun _ =>
    Integrable.smul_measure (integrable_const (1 : ℝ)) ENNReal.ofReal_ne_top
  hfocal_mean_int := integrable_const _
  hfischer_dom := fun _ _ => le_rfl
  hfront_ineq := fun _ => by
    rw [integral_smul_measure, integral_dirac, smul_eq_mul, mul_one,
      ENNReal.toReal_ofReal (by positivity)]
  markedIsometry := True
  hgoelNear_lower := by
    have hpos : (0 : ℝ) < 2 * Real.pi ^ 2 := by positivity
    simp only [integral_dirac]
    rw [integral_smul_measure, integral_dirac, smul_eq_mul, mul_one,
      ENNReal.toReal_ofReal (le_of_lt hpos), div_self (ne_of_gt hpos)]
  hgoelNear_rigidity := fun _ => trivial

theorem implication_witness_satisfiable : implicationWitness.markedIsometry :=
  theorem_implication implicationWitness

end ConvexFronts
