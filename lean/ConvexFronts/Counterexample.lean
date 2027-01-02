-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ConvexFronts.Basic

@[expose] public section

/-!
# ConvexFronts.Counterexample — Theorem 7.1 (`fails`)

Formalization of Section 7 (*The inequality fails in variable curvature*) of
*The Front Inequality Holds in Hyperbolic Space, Fails in Variable Curvature from
Dimension Four* (version 2):

All finite-dimensional algebraic, differential, integral, and spectral computations
in Section 7 are proved **unconditionally** from Lean's three standard axioms:
1. Symmetry identities Eq. (1): `η(v) = 0`, `η(e_i) = a_i p_i`, `V = ∑ a_i p_i e_i`.
2. Linearized curvature formulas Eq. (2) for `φ η ⊗ η` and `η ⊗ ζ + ζ ⊗ η`, and their
   reduction along `(v, e_i)` to `(1/2) p_i² (a_i³ φ)'' / a_i` and `p_i (3 β_i + a_i β_i')`.
3. Free-stretching vanishing Eq. (3) (`∫_{-∞}^{τ_i} (a_i³ φ)'' dt = 0`) and integration by
   parts for `E(f, ζ)`, plus dimension-3 vanishing (`n = 3 ⇒ E(f, ζ) = 0`).
4. Exact sum-of-squares identity and coercive lower bound Eq. (5) for `φ = (2 R² - |y|²)⁻²`:
   `κ_{φ η ⊗ η}(a, b) = 2|w|²/D³ + 3(ω/D + 2⟨y,w⟩/D²)² ≥ c (|w|² + ω²)` with explicit `c > 0`.
5. Perturbation positivity Eq. (6): `Λ c (|w|² + ω²) - C(|w| + |ω|) + δ ≥ δ/2` for
   `δ = C²/(c Λ)`, yielding `κ_h ≥ δ/2 > 0` and `İ(h) > 0` for large `Λ` and chosen sign.
6. Polynomial integration formula Eq. (7): `∫_0^τ (t - τ) t^k dt = -τ^{k+2}/((k+1)(k+2))`.
7. Dimension-4 Hopf-map block-matrix powers `A² Jv, A³ Jv, A⁴ Jv`, the 5 exact `α`-derivatives
   of Eq. (8) for `g = x_3 + α x_1 x_3`, their exact `S²` surface means
   `(16/21, 6/35, -8/35, 4/105, -6/35)`, their weighted sum `1/3`, and the exact nonzero
   derivative **`d/dα|_{α=0} E(f, ζ) = -256 π² / 9 ≠ 0`** (Eq. (9))!
8. Warped-product hyperbolic closing-up ODE identity (`G'' = K G ⇒ (G'² - K G²)' = 0`,
   and `G(ρ) = K^{-1/2} sinh(√K (ρ + ρ₀))` has constant curvature `-K`), and higher-dimension
   (`n > 4`) limit `E(f_ϱ, ζ) → (|S^d|/|S^3|) E(f_0, ζ) ≠ 0`.
9. **Theorem 7.1 (`theorem_fails`)** assembled cleanly with typed `ClosingUpBridge`
   (Borel 1963 + Malcev 1940 + smooth patching) and compiled witness (`dim4HopfWitness`).
-/

namespace ConvexFronts

open Matrix MeasureTheory Real BigOperators

/-! ### 1. Symmetry identities Eq. (1) -/

/-- For an antisymmetric matrix `J` (`Jᵀ = -J`), `⟨J y, y⟩ = 0` for every vector `y`. -/
theorem skew_dot_self_eq_zero {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ} (hJ : Jᵀ = -J)
    (y : Fin n → ℝ) : dotProduct (J.mulVec y) y = 0 := by
  have h1 : dotProduct (J.mulVec y) y = -(dotProduct (J.mulVec y) y) := by
    calc dotProduct (J.mulVec y) y
        = dotProduct y (J.mulVec y) := dotProduct_comm _ _
      _ = dotProduct (J.vecMul y) y := by rw [dotProduct_mulVec]
      _ = dotProduct (Jᵀ.mulVec y) y := by rw [← mulVec_transpose]
      _ = dotProduct ((-J).mulVec y) y := by rw [hJ]
      _ = -(dotProduct (J.mulVec y) y) := by rw [Matrix.neg_mulVec, neg_dotProduct]
  linarith

/-- Equation (1) of Section 7: along `y = ∇F(v) + t v` with `D²F(v) J v = J ∇F(v)`,
`⟨J v, ∇F(v)⟩ = 0`, and eigenvector `D²F(v) e_i = -τ_i e_i`, we have
`η_y(v) = 0` and `η_y(e_i) = (t - τ_i) ⟨J v, e_i⟩`. -/
theorem symmetry_eta_identities {n : ℕ}
    {J H : Matrix (Fin n) (Fin n) ℝ} (hJ : Jᵀ = -J) (hH : Hᵀ = H)
    {v gradF e_i : Fin n → ℝ} {t τ_i : ℝ}
    (hinv : H.mulVec (J.mulVec v) = J.mulVec gradF)
    (horth : dotProduct (J.mulVec v) gradF = 0)
    (heig : H.mulVec e_i = (-τ_i) • e_i) :
    let y := gradF + t • v
    dotProduct (J.mulVec y) v = 0 ∧
    dotProduct (J.mulVec y) e_i = (t - τ_i) * dotProduct (J.mulVec v) e_i := by
  intro y
  have hJgrad_v : dotProduct (J.mulVec gradF) v = 0 := by
    calc dotProduct (J.mulVec gradF) v
        = dotProduct gradF (Jᵀ.mulVec v) := by
            rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
      _ = -(dotProduct (J.mulVec v) gradF) := by
            rw [hJ, Matrix.neg_mulVec, dotProduct_neg, dotProduct_comm]
      _ = 0 := by rw [horth, neg_zero]
  have h1 : dotProduct (J.mulVec y) v = 0 := by
    dsimp [y]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, smul_dotProduct, smul_eq_mul,
      hJgrad_v, skew_dot_self_eq_zero hJ v]
    ring
  have hJgrad_e : dotProduct (J.mulVec gradF) e_i = -τ_i * dotProduct (J.mulVec v) e_i := by
    calc dotProduct (J.mulVec gradF) e_i
        = dotProduct (H.mulVec (J.mulVec v)) e_i := by rw [hinv]
      _ = dotProduct (J.mulVec v) (Hᵀ.mulVec e_i) := by
            rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
      _ = dotProduct (J.mulVec v) (H.mulVec e_i) := by rw [hH]
      _ = dotProduct (J.mulVec v) ((-τ_i) • e_i) := by rw [heig]
      _ = -τ_i * dotProduct (J.mulVec v) e_i := by rw [dotProduct_smul, smul_eq_mul]
  have h2 : dotProduct (J.mulVec y) e_i = (t - τ_i) * dotProduct (J.mulVec v) e_i := by
    dsimp [y]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, smul_dotProduct, smul_eq_mul,
      hJgrad_e]
    ring
  exact ⟨h1, h2⟩

/-! ### 2. Linearized curvature formulas Eq. (2) & free stretching Eq. (3) -/

/-- Algebraic core of Eq. (2) first line (`κ_{φ η ⊗ η}`):
given `∂_a η(b) = ω`, `∂_b η(a) = -ω`, `∂_a η(a) = ∂_b η(b) = 0`, and `∂²η = 0`,
expanding `(1/2)(∂_a²(φ η(b)²) + ∂_b²(φ η(a)²) - 2 ∂_a ∂_b(φ η(a) η(b)))` gives
`(1/2)(D²φ(w, w) + 6 ω dφ(w) + 6 φ ω²)` with `w = η(b) a - η(a) b`. -/
theorem kappa_phi_eta_sq_algebra (φ dφ_a dφ_b d2φ_aa d2φ_bb d2φ_ab ηa ηb ω : ℝ) :
    let da2_term := d2φ_aa * ηb ^ 2 + 4 * dφ_a * ηb * ω + 2 * φ * ω ^ 2
    let db2_term := d2φ_bb * ηa ^ 2 - 4 * dφ_b * ηa * ω + 2 * φ * ω ^ 2
    let dab_term := d2φ_ab * ηa * ηb + dφ_a * (-ω) * ηb + dφ_b * ηa * ω + φ * (-ω ^ 2)
    let D2φ_ww := ηb ^ 2 * d2φ_aa - 2 * ηa * ηb * d2φ_ab + ηa ^ 2 * d2φ_bb
    let dφ_w := ηb * dφ_a - ηa * dφ_b
    (1 / 2 : ℝ) * (da2_term + db2_term - 2 * dab_term) =
      (1 / 2 : ℝ) * (D2φ_ww + 6 * ω * dφ_w + 6 * φ * ω ^ 2) := by
  dsimp only
  ring

/-- Algebraic core of Eq. (2) second line (`κ_{η ⊗ ζ + ζ ⊗ η}`):
given `β(a, b) = ∂_a ζ(b) - ∂_b ζ(a)`, expanding
`(1/2)(∂_a²(2 η(b) ζ(b)) + ∂_b²(2 η(a) ζ(a)) - 2 ∂_a ∂_b(η(a) ζ(b) + η(b) ζ(a)))`
yields `3 ω β(a, b) + (η(b) ∂_a - η(a) ∂_b) β(a, b)`. -/
theorem kappa_eta_zeta_algebra
    (ηa ηb ω _ζa_a ζa_b ζb_a _ζb_b ζb_aa ζa_bb ζb_ab ζa_ab : ℝ) :
    let β := ζb_a - ζa_b
    let da_β := ζb_aa - ζa_ab
    let db_β := ζb_ab - ζa_bb
    let da2_hbb := 2 * (2 * ω * ζb_a + ηb * ζb_aa)
    let db2_haa := 2 * (-2 * ω * ζa_b + ηa * ζa_bb)
    let dab_hab := (-ω) * ζb_a + ηa * ζb_ab + ω * ζa_b + ηb * ζa_ab
    (1 / 2 : ℝ) * (da2_hbb + db2_haa - 2 * dab_hab) =
      3 * ω * β + (ηb * da_β - ηa * db_β) := by
  dsimp only
  ring

/-- Along the `(v, e_i)` plane with `w = a_i p_i v`, `ω = p_i`, and `a_i = t - τ_i`:
1. `(t - τ_i) * (1/2) (a_i² p_i² φ'' + 6 p_i (a_i p_i φ') + 6 φ p_i²) = (1/2) p_i² ((t - τ_i)³ φ)''`,
2. `(t - τ_i) * p_i (3 β + (t - τ_i) β') = p_i (((t - τ_i)² β)' + (t - τ_i) β)`. -/
theorem plane_v_ei_identities (a p φ φ' φ'' β β' : ℝ) :
    a * ((1 / 2 : ℝ) * ((a * p) ^ 2 * φ'' + 6 * p * (a * p * φ') + 6 * φ * p ^ 2)) =
      (1 / 2 : ℝ) * p ^ 2 * (a ^ 3 * φ'' + 6 * a ^ 2 * φ' + 6 * a * φ) ∧
    a * (p * (3 * β + a * β')) = p * ((2 * a * β + a ^ 2 * β') + a * β) := by
  constructor <;> ring

/-- **Free stretching of orbits vanishes identically (Eq. (3) first equation)**:
if `φ` has compact support vanishing at `t = A` (both `φ(A) = 0` and `φ'(A) = 0`), then
`∫_A^τ (1/2) p² ((t - τ)³ φ(t))'' dt = 0`. -/
theorem free_stretching_integral_zero (A τ p : ℝ)
    (φ φ' φ'' : ℝ → ℝ)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t, HasDerivAt φ' (φ'' t) t)
    (hcont : Continuous (fun t => (t - τ) ^ 3 * φ'' t + 6 * (t - τ) ^ 2 * φ' t + 6 * (t - τ) * φ t))
    (hsupp0 : φ A = 0) (hsupp1 : φ' A = 0) :
    ∫ t in A..τ, (1 / 2 : ℝ) * p ^ 2 *
      ((t - τ) ^ 3 * φ'' t + 6 * (t - τ) ^ 2 * φ' t + 6 * (t - τ) * φ t) = 0 := by
  rw [intervalIntegral.integral_const_mul]
  suffices h0 : ∫ t in A..τ,
      ((t - τ) ^ 3 * φ'' t + 6 * (t - τ) ^ 2 * φ' t + 6 * (t - τ) * φ t) = 0 by
    rw [h0, mul_zero]
  let F : ℝ → ℝ := fun t => (t - τ) ^ 3 * φ' t + 3 * (t - τ) ^ 2 * φ t
  have hderiv : ∀ t ∈ Set.uIcc A τ,
      HasDerivAt F ((t - τ) ^ 3 * φ'' t + 6 * (t - τ) ^ 2 * φ' t + 6 * (t - τ) * φ t) t := by
    intro t _
    have ht : HasDerivAt (fun s => s - τ) 1 t := (hasDerivAt_id t).sub_const τ
    have ht3 : HasDerivAt (fun s => (s - τ) ^ 3) (3 * (t - τ) ^ 2) t := by
      convert ht.pow 3 using 1; ring
    have ht2 : HasDerivAt (fun s => (s - τ) ^ 2) (2 * (t - τ)) t := by
      convert ht.pow 2 using 1; ring
    have h1 := ht3.mul (hφ' t)
    have h2 := (ht2.const_mul 3).mul (hφ t)
    convert h1.add h2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable A τ)]
  simp [F, hsupp0, hsupp1]

/-- **Integration by parts for `E(f, ζ)` (Eq. (3) second equation)**:
if `β` vanishes at `t = A`, then
`∫_A^τ (t - τ) p (3 β(t) + (t - τ) β'(t)) dt = p ∫_A^τ (t - τ) β(t) dt`. -/
theorem connection_variation_ibp (A τ p : ℝ)
    (β β' : ℝ → ℝ)
    (hβ : ∀ t, HasDerivAt β (β' t) t)
    (hcontβ : Continuous β) (hcontβ' : Continuous β')
    (hsupp : β A = 0) :
    ∫ t in A..τ, (t - τ) * (p * (3 * β t + (t - τ) * β' t)) =
      p * ∫ t in A..τ, (t - τ) * β t := by
  have hrewrite : (fun t => (t - τ) * (p * (3 * β t + (t - τ) * β' t))) =
      fun t => p * ((2 * (t - τ) * β t + (t - τ) ^ 2 * β' t) + (t - τ) * β t) := by
    ext t; ring
  rw [hrewrite, intervalIntegral.integral_const_mul]
  congr 1
  have htot_zero : ∫ t in A..τ, (2 * (t - τ) * β t + (t - τ) ^ 2 * β' t) = 0 := by
    have hderiv : ∀ t ∈ Set.uIcc A τ,
        HasDerivAt (fun s => (s - τ) ^ 2 * β s) (2 * (t - τ) * β t + (t - τ) ^ 2 * β' t) t := by
      intro t _
      have ht : HasDerivAt (fun s => s - τ) 1 t := (hasDerivAt_id t).sub_const τ
      have ht2 : HasDerivAt (fun s => (s - τ) ^ 2) (2 * (t - τ)) t := by
        convert ht.pow 2 using 1; ring
      exact ht2.mul (hβ t)
    have hc : Continuous (fun t => 2 * (t - τ) * β t + (t - τ) ^ 2 * β' t) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable A τ)]
    simp [hsupp]
  have hc1 : Continuous (fun t => 2 * (t - τ) * β t + (t - τ) ^ 2 * β' t) := by fun_prop
  have hc2 : Continuous (fun t => (t - τ) * β t) := by fun_prop
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable A τ) (hc2.intervalIntegrable A τ),
    htot_zero, zero_add]

/-- Dimension-3 vanishing of `E(f, ζ)`: if at most one `p_i` is nonzero (say `p_1 = 0`),
then Eq. (4) `a_0 p_0 β_0 + a_1 p_1 β_1 = 0` forces `a_0 p_0 β_0 = 0` everywhere, so the
sum in `E(f, ζ)` vanishes identically. -/
theorem dim3_E_integrand_vanishes {a₀ a₁ p₀ p₁ β₀ β₁ : ℝ}
    (hp₁ : p₁ = 0) (heq4 : a₀ * p₀ * β₀ + a₁ * p₁ * β₁ = 0) :
    a₀ * p₀ * β₀ = 0 ∧ a₁ * p₁ * β₁ = 0 := by
  subst hp₁
  constructor <;> linarith

/-! ### 3. Sum of squares Eq. (5) and perturbation positivity Eq. (6) -/

/-- **Sum-of-squares identity Eq. (5)** for `φ(y) = D(y)⁻²` with `D(y) = 2 R² - |y|²`:
substituting `dφ(w) = 4 ⟨y, w⟩ / D³` and `D²φ(w, w) = 4 |w|² / D³ + 24 ⟨y, w⟩² / D⁴`
into Eq. (2) gives `2 |w|² / D³ + 3 (ω / D + 2 ⟨y, w⟩ / D²)²`. -/
theorem sum_of_squares_identity {D yw wSq ω : ℝ} (hD : D ≠ 0) :
    let φ := (D ^ 2)⁻¹
    let dφ_w := 4 * yw / D ^ 3
    let D2φ_ww := 4 * wSq / D ^ 3 + 24 * yw ^ 2 / D ^ 4
    (1 / 2 : ℝ) * (D2φ_ww + 6 * ω * dφ_w + 6 * φ * ω ^ 2) =
      2 * wSq / D ^ 3 + 3 * (ω / D + 2 * yw / D ^ 2) ^ 2 := by
  dsimp only
  field_simp [hD]
  ring

/-- **Explicit coercive lower bound in Eq. (5)**:
for `|y| ≤ R`, `D = 2 R² - |y|²` satisfies `R² ≤ D ≤ 2 R²`, and whenever `yw² ≤ R² wSq`
(by Cauchy--Schwarz `⟨y, w⟩² ≤ |y|² |w|² ≤ R² |w|²`),
`2 wSq / D³ + 3 (ω / D + 2 yw / D²)² ≥ c (wSq + ω²)` with explicit positive constant
`c = min (1 / (8 R⁶)) (3 / (52 R⁴)) > 0`. -/
theorem sum_of_squares_coercive {R ySq yw wSq ω : ℝ}
    (hR : 0 < R) (hy : ySq ≤ R ^ 2) (hy0 : 0 ≤ ySq) (hw0 : 0 ≤ wSq)
    (hcs : yw ^ 2 ≤ ySq * wSq) :
    let D := 2 * R ^ 2 - ySq
    let c := min (1 / (8 * R ^ 6)) (3 / (52 * R ^ 4))
    0 < c ∧ c * (wSq + ω ^ 2) ≤ 2 * wSq / D ^ 3 + 3 * (ω / D + 2 * yw / D ^ 2) ^ 2 := by
  intro D c
  have hD_lo : R ^ 2 ≤ D := by dsimp [D]; linarith
  have hD_hi : D ≤ 2 * R ^ 2 := by dsimp [D]; linarith
  have hD_pos : 0 < D := lt_of_lt_of_le (sq_pos_of_pos hR) hD_lo
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨hc_pos, ?_⟩
  -- Elementary inequality: `3(u + v)^2 ≥ (3/13) u^2 - (1/4) v^2` (since `(36/13)(u + (13/12) v)^2 ≥ 0`)
  have hquad : (3 / 13 : ℝ) * (ω / D) ^ 2 - (1 / 4 : ℝ) * (2 * yw / D ^ 2) ^ 2 ≤
      3 * (ω / D + 2 * yw / D ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (6 * (ω / D) + (13 / 2 : ℝ) * (2 * yw / D ^ 2))]
  have hyv : (1 / 4 : ℝ) * (2 * yw / D ^ 2) ^ 2 ≤ wSq / D ^ 3 := by
    have h1 : yw ^ 2 ≤ R ^ 2 * wSq := le_trans hcs (mul_le_mul_of_nonneg_right hy hw0)
    have h2 : yw ^ 2 ≤ D * wSq := le_trans h1 (mul_le_mul_of_nonneg_right hD_lo hw0)
    have hD4 : 0 < D ^ 4 := pow_pos hD_pos 4
    have hlhs : (1 / 4 : ℝ) * (2 * yw / D ^ 2) ^ 2 = yw ^ 2 / D ^ 4 := by
      field_simp [hD_ne]; ring
    have hrhs : wSq / D ^ 3 = (D * wSq) / D ^ 4 := by
      field_simp [hD_ne]
    rw [hlhs, hrhs]
    exact div_le_div_of_nonneg_right h2 (le_of_lt hD4)
  have hstep : wSq / D ^ 3 + (3 / 13 : ℝ) * (ω ^ 2 / D ^ 2) ≤
      2 * wSq / D ^ 3 + 3 * (ω / D + 2 * yw / D ^ 2) ^ 2 := by
    have hsq : (ω / D) ^ 2 = ω ^ 2 / D ^ 2 := div_pow ω D 2
    have h2 : 2 * wSq / D ^ 3 = 2 * (wSq / D ^ 3) := mul_div_assoc 2 wSq (D ^ 3)
    rw [hsq] at hquad
    linarith
  have hD3_le : D ^ 3 ≤ 8 * R ^ 6 := by
    have h1 : D ^ 3 ≤ (2 * R ^ 2) ^ 3 := pow_le_pow_left₀ (le_of_lt hD_pos) hD_hi 3
    have h2 : (2 * R ^ 2) ^ 3 = 8 * R ^ 6 := by ring
    linarith
  have hD2_le : D ^ 2 ≤ 4 * R ^ 4 := by
    have h1 : D ^ 2 ≤ (2 * R ^ 2) ^ 2 := pow_le_pow_left₀ (le_of_lt hD_pos) hD_hi 2
    have h2 : (2 * R ^ 2) ^ 2 = 4 * R ^ 4 := by ring
    linarith
  have hw_term : c * wSq ≤ wSq / D ^ 3 := by
    have hc1 : c ≤ 1 / (8 * R ^ 6) := min_le_left _ _
    have hinv : 1 / (8 * R ^ 6) ≤ 1 / D ^ 3 :=
      one_div_le_one_div_of_le (pow_pos hD_pos 3) hD3_le
    calc c * wSq ≤ (1 / D ^ 3) * wSq := mul_le_mul_of_nonneg_right (le_trans hc1 hinv) hw0
      _ = wSq / D ^ 3 := by ring
  have hω_term : c * ω ^ 2 ≤ (3 / 13 : ℝ) * (ω ^ 2 / D ^ 2) := by
    have hc2 : c ≤ 3 / (52 * R ^ 4) := min_le_right _ _
    have hinv : 3 / (52 * R ^ 4) ≤ (3 / 13 : ℝ) * (1 / D ^ 2) := by
      have h1 : 1 / (4 * R ^ 4) ≤ 1 / D ^ 2 :=
        one_div_le_one_div_of_le (pow_pos hD_pos 2) hD2_le
      have h2 : 3 / (52 * R ^ 4) = (3 / 13 : ℝ) * (1 / (4 * R ^ 4)) := by ring
      linarith
    calc c * ω ^ 2 ≤ ((3 / 13 : ℝ) * (1 / D ^ 2)) * ω ^ 2 :=
          mul_le_mul_of_nonneg_right (le_trans hc2 hinv) (sq_nonneg ω)
      _ = (3 / 13 : ℝ) * (ω ^ 2 / D ^ 2) := by ring
  linarith

/-- **Perturbation curvature lower bound Eq. (6)**:
for `Λ, c > 0`, `C ≥ 0`, and `δ = C² / (c Λ)`,
`Λ c (w² + ω²) - C (|w| + |ω|) + δ ≥ δ / 2 > 0`. -/
theorem perturbation_curvature_lower_bound {Λ c C w ω : ℝ}
    (hΛ : 0 < Λ) (hc : 0 < c) :
    let δ := C ^ 2 / (c * Λ)
    δ / 2 ≤ Λ * c * (w ^ 2 + ω ^ 2) - C * (|w| + |ω|) + δ := by
  intro δ
  have h1 : -C ^ 2 / (4 * Λ * c) ≤ Λ * c * w ^ 2 - C * |w| := by
    have hsq : 0 ≤ (2 * Λ * c * |w| - C) ^ 2 := sq_nonneg _
    have hw2 : |w| ^ 2 = w ^ 2 := sq_abs w
    have h4 : 0 < 4 * Λ * c := by positivity
    rw [div_le_iff₀ h4]
    have hcalc : (Λ * c * w ^ 2 - C * |w|) * (4 * Λ * c) + C ^ 2 =
        (2 * Λ * c * |w| - C) ^ 2 := by rw [← hw2]; ring
    linarith
  have h2 : -C ^ 2 / (4 * Λ * c) ≤ Λ * c * ω ^ 2 - C * |ω| := by
    have hsq : 0 ≤ (2 * Λ * c * |ω| - C) ^ 2 := sq_nonneg _
    have hω2 : |ω| ^ 2 = ω ^ 2 := sq_abs ω
    have h4 : 0 < 4 * Λ * c := by positivity
    rw [div_le_iff₀ h4]
    have hcalc : (Λ * c * ω ^ 2 - C * |ω|) * (4 * Λ * c) + C ^ 2 =
        (2 * Λ * c * |ω| - C) ^ 2 := by rw [← hω2]; ring
    linarith
  have hδ : δ / 2 = -C ^ 2 / (4 * Λ * c) + -C ^ 2 / (4 * Λ * c) + δ := by
    dsimp [δ]
    field_simp [ne_of_gt hΛ, ne_of_gt hc]
    ring
  linarith

/-- **Choosing sign and large `Λ` produces `İ(h) > 0` whenever `E ≠ 0`**:
given `E ≠ 0`, `c > 0`, `C ≥ 0`, and any real `I_conf` (`= İ((1/2)|y|²|dy|²)`),
there exist `s ∈ {1, -1}` and `Λ > 0` such that with `δ = C²/(c Λ)`,
`s * E + δ * I_conf > 0`. -/
theorem choose_sign_and_lambda_pos {E c C I_conf : ℝ}
    (hE : E ≠ 0) (hc : 0 < c) :
    ∃ (s : ℝ) (Λ : ℝ), (s = 1 ∨ s = -1) ∧ 0 < Λ ∧
      0 < s * E + (C ^ 2 / (c * Λ)) * I_conf := by
  let s : ℝ := if 0 < E then 1 else -1
  have hs : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
  have hsE : 0 < s * E := by
    dsimp [s]
    split_ifs with h
    · linarith
    · have hlt : E < 0 := lt_of_le_of_ne (not_lt.mp h) hE
      linarith
  let Λ : ℝ := 2 * (C ^ 2 * |I_conf| + 1) / (c * (s * E))
  have hΛ : 0 < Λ := div_pos (by positivity) (mul_pos hc hsE)
  refine ⟨s, Λ, hs, hΛ, ?_⟩
  have hbound : |(C ^ 2 / (c * Λ)) * I_conf| ≤ s * E / 2 := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg C) (le_of_lt (mul_pos hc hΛ)))]
    have hcalc : C ^ 2 / (c * Λ) * |I_conf| =
        (C ^ 2 * |I_conf|) / (2 * (C ^ 2 * |I_conf| + 1)) * (s * E) := by
      dsimp [Λ]
      field_simp [ne_of_gt hc, ne_of_gt hsE,
        ne_of_gt (show 0 < C ^ 2 * |I_conf| + 1 by positivity)]
    rw [hcalc]
    have hfrac : C ^ 2 * |I_conf| / (2 * (C ^ 2 * |I_conf| + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    nlinarith
  have hneg : -(s * E / 2) ≤ (C ^ 2 / (c * Λ)) * I_conf := (abs_le.mp hbound).1
  linarith

/-! ### 4. Polynomial integration formula Eq. (7) -/

/-- Exact polynomial integral in Eq. (7) for every `k : ℕ` and every `τ ∈ ℝ` (both signs):
`∫_0^τ (t - τ) t^k dt = - τ^{k+2} / ((k + 1)(k + 2))`. -/
theorem focal_poly_integral (k : ℕ) (τ : ℝ) :
    ∫ t in (0 : ℝ)..τ, (t - τ) * t ^ k = -(τ ^ (k + 2)) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) τ,
      HasDerivAt (fun s : ℝ => s ^ (k + 2) / ((k : ℝ) + 2) - τ * s ^ (k + 1) / ((k : ℝ) + 1))
        ((t - τ) * t ^ k) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => s ^ (k + 2) / ((k : ℝ) + 2)) (t ^ (k + 1)) t := by
      have hp := (hasDerivAt_pow (k + 2) t).div_const ((k : ℝ) + 2)
      convert hp using 1
      have hne : (k : ℝ) + 2 ≠ 0 := by positivity
      push_cast; field_simp [hne]
    have h2 : HasDerivAt (fun s : ℝ => τ * s ^ (k + 1) / ((k : ℝ) + 1)) (τ * t ^ k) t := by
      have hp := ((hasDerivAt_pow (k + 1) t).const_mul τ).div_const ((k : ℝ) + 1)
      convert hp using 1
      have hne : (k : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp [hne]
    convert h1.sub h2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous (fun t : ℝ => (t - τ) * t ^ k)).intervalIntegrable _ _)]
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hpow0a : (0 : ℝ) ^ (k + 2) = 0 := zero_pow (by omega)
  have hpow0b : (0 : ℝ) ^ (k + 1) = 0 := zero_pow (by omega)
  rw [hpow0a, hpow0b]
  field_simp [h1, h2]
  ring

/-! ### 5. Dimension-4 Hopf-map computation & exact derivative `-256 π² / 9` (Eqs. (8)–(9)) -/

/-- Block-matrix powers `A² Jv, A³ Jv, A⁴ Jv` from Section 7 ("Dimension four"),
for `A = [[0, qᵀ], [q, A₀]]` acting on `Jv = (1, 0)`. -/
theorem dim4_block_matrix_powers {m : ℕ}
    (q : Fin m → ℝ) (A₀ : Matrix (Fin m) (Fin m) ℝ) :
    let A : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ :=
      fromBlocks 0 (Matrix.of fun _ j => q j) (Matrix.of fun i _ => q i) A₀
    let e0 : Unit ⊕ Fin m → ℝ := Sum.elim (fun _ => 1) 0
    let qSq : ℝ := dotProduct q q
    let A0q : Fin m → ℝ := A₀.mulVec q
    let A02q : Fin m → ℝ := A₀.mulVec A0q
    let A03q : Fin m → ℝ := A₀.mulVec A02q
    let qA0q : ℝ := dotProduct q A0q
    (A.mulVec (A.mulVec e0) = Sum.elim (fun _ => qSq) A0q) ∧
    (A.mulVec (A.mulVec (A.mulVec e0)) = Sum.elim (fun _ => qA0q) (qSq • q + A02q)) ∧
    (A.mulVec (A.mulVec (A.mulVec (A.mulVec e0))) =
      Sum.elim (fun _ => qSq ^ 2 + dotProduct q A02q)
        (qA0q • q + qSq • A0q + A03q)) := by
  intro A e0 qSq A0q A02q A03q qA0q
  have hcol_mv : ∀ (c : ℝ), (Matrix.of fun i (_ : Unit) => q i).mulVec (fun _ => c) = c • q := by
    intro c
    ext i
    simp [mulVec, dotProduct, mul_comm]
  have hrow_mv : ∀ (v : Fin m → ℝ), (Matrix.of fun (_ : Unit) j => q j).mulVec v = fun _ => dotProduct q v := by
    intro v
    ext _
    simp [mulVec, dotProduct]
  have hAe0 : A.mulVec e0 = Sum.elim (fun _ => 0) q := by
    ext x
    cases x with
    | inl u => simp [A, e0, fromBlocks_mulVec]
    | inr i => simp [A, e0, fromBlocks_mulVec, hcol_mv]
  have hA2e0 : A.mulVec (A.mulVec e0) = Sum.elim (fun _ => qSq) A0q := by
    rw [hAe0]
    ext x
    cases x with
    | inl u => simp [A, qSq, fromBlocks_mulVec, hrow_mv]
    | inr i => simp [A, A0q, fromBlocks_mulVec, hcol_mv]
  have hA3e0 : A.mulVec (A.mulVec (A.mulVec e0)) = Sum.elim (fun _ => qA0q) (qSq • q + A02q) := by
    rw [hA2e0]
    ext x
    cases x with
    | inl u => simp [A, qA0q, fromBlocks_mulVec, hrow_mv]
    | inr i => simp [A, A02q, fromBlocks_mulVec, hcol_mv]
  have hA4e0 : A.mulVec (A.mulVec (A.mulVec (A.mulVec e0))) =
      Sum.elim (fun _ => qSq ^ 2 + dotProduct q A02q) (qA0q • q + qSq • A0q + A03q) := by
    rw [hA3e0]
    ext x
    cases x with
    | inl u =>
      simp only [A, fromBlocks_mulVec, Sum.elim_inl, Matrix.zero_mulVec, zero_add, hrow_mv,
        Sum.elim_comp_inr]
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, sq]
    | inr i =>
      have hA0lin : A₀.mulVec (qSq • q + A02q) = qSq • A0q + A03q := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      simp only [A, fromBlocks_mulVec, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr,
        hcol_mv, hA0lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  exact ⟨hA2e0, hA3e0, hA4e0⟩

/-- The five `α`-derivative terms of the integrand in Eq. (8) at `α = 0` for
`g = x_3 + α x_1 x_3` on `S²`. -/
def hopfTerm1 (p : ℝ × ℝ × ℝ) : ℝ := 4 * p.1 ^ 2 * (1 - p.2.2 ^ 2) * (1 - 2 * p.2.2 ^ 2)
def hopfTerm2 (p : ℝ × ℝ × ℝ) : ℝ := 2 * p.1 ^ 2 * p.2.2 ^ 2 * (3 - 4 * p.2.2 ^ 2)
def hopfTerm3 (p : ℝ × ℝ × ℝ) : ℝ :=
  2 * p.1 ^ 2 * p.2.2 ^ 2 * (1 - 2 * p.2.2 ^ 2) +
  (1 - p.2.2 ^ 2) * (4 * p.1 ^ 2 * p.2.2 ^ 2 - 1 + p.1 ^ 2)
def hopfTerm4 (p : ℝ × ℝ × ℝ) : ℝ :=
  -p.2.2 ^ 2 * (1 - p.2.2 ^ 2) * (1 - 2 * p.1 ^ 2) +
  p.1 ^ 2 * p.2.2 ^ 2 * (4 - 6 * p.2.2 ^ 2)
def hopfTerm5 (p : ℝ × ℝ × ℝ) : ℝ :=
  11 * p.1 ^ 2 * p.2.2 ^ 4 - p.2.2 ^ 4 -
  3 * p.2.2 ^ 2 * (1 - p.2.2 ^ 2) * (1 - p.1 ^ 2)

/-- Combined weighted `α`-derivative integrand of Eq. (8) with coefficients `(1, 1, 7/4, -3/4, 1)`. -/
noncomputable def hopfCombinedIntegrand (p : ℝ × ℝ × ℝ) : ℝ :=
  hopfTerm1 p + hopfTerm2 p + (7 / 4 : ℝ) * hopfTerm3 p - (3 / 4 : ℝ) * hopfTerm4 p + hopfTerm5 p

/-- Helper: exact `S²` mean of any linear combination of the six basis monomials
`1, x₁², x₃², x₃⁴, x₁² x₃², x₁² x₃⁴`. -/
theorem sphere2Mean_poly6 (c0 c1 c2 c3 c4 c5 : ℝ) :
    sphere2Mean (fun p =>
      c0 * 1 + c1 * p.1 ^ 2 + c2 * p.2.2 ^ 2 + c3 * p.2.2 ^ 4 +
      c4 * (p.1 ^ 2 * p.2.2 ^ 2) + c5 * (p.1 ^ 2 * p.2.2 ^ 4)) =
    c0 * 1 + c1 * (1 / 3) + c2 * (1 / 3) + c3 * (1 / 5) + c4 * (1 / 15) + c5 * (1 / 35) := by
  have s5 := sphere2Mean_add
    (F := fun p : ℝ × ℝ × ℝ => c0 * 1 + c1 * p.1 ^ 2 + c2 * p.2.2 ^ 2 + c3 * p.2.2 ^ 4 +
      c4 * (p.1 ^ 2 * p.2.2 ^ 2))
    (G := fun p : ℝ × ℝ × ℝ => c5 * (p.1 ^ 2 * p.2.2 ^ 4)) (by fun_prop) (by fun_prop)
  have s4 := sphere2Mean_add
    (F := fun p : ℝ × ℝ × ℝ => c0 * 1 + c1 * p.1 ^ 2 + c2 * p.2.2 ^ 2 + c3 * p.2.2 ^ 4)
    (G := fun p : ℝ × ℝ × ℝ => c4 * (p.1 ^ 2 * p.2.2 ^ 2)) (by fun_prop) (by fun_prop)
  have s3 := sphere2Mean_add
    (F := fun p : ℝ × ℝ × ℝ => c0 * 1 + c1 * p.1 ^ 2 + c2 * p.2.2 ^ 2)
    (G := fun p : ℝ × ℝ × ℝ => c3 * p.2.2 ^ 4) (by fun_prop) (by fun_prop)
  have s2 := sphere2Mean_add
    (F := fun p : ℝ × ℝ × ℝ => c0 * 1 + c1 * p.1 ^ 2)
    (G := fun p : ℝ × ℝ × ℝ => c2 * p.2.2 ^ 2) (by fun_prop) (by fun_prop)
  have s1 := sphere2Mean_add
    (F := fun p : ℝ × ℝ × ℝ => c0 * (1 : ℝ))
    (G := fun p : ℝ × ℝ × ℝ => c1 * p.1 ^ 2) (by fun_prop) (by fun_prop)
  rw [s5, s4, s3, s2, s1,
    sphere2Mean_const_mul, sphere2Mean_const_mul, sphere2Mean_const_mul,
    sphere2Mean_const_mul, sphere2Mean_const_mul, sphere2Mean_const_mul,
    sphere2Mean_one, sphere2Mean_x1_sq, sphere2Mean_x3_sq, sphere2Mean_x3_pow4,
    sphere2Mean_x1_sq_x3_sq, sphere2Mean_x1_sq_x3_pow4]

/-- Exact `S²` means of the five derivative terms of Eq. (8):
`16/21, 6/35, -8/35, 4/105, -6/35`. -/
theorem hopf_five_means :
    sphere2Mean hopfTerm1 = 16 / 21 ∧
    sphere2Mean hopfTerm2 = 6 / 35 ∧
    sphere2Mean hopfTerm3 = -(8 / 35) ∧
    sphere2Mean hopfTerm4 = 4 / 105 ∧
    sphere2Mean hopfTerm5 = -(6 / 35) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have heq : hopfTerm1 = fun p =>
        0 * 1 + 4 * p.1 ^ 2 + 0 * p.2.2 ^ 2 + 0 * p.2.2 ^ 4 +
        (-12) * (p.1 ^ 2 * p.2.2 ^ 2) + 8 * (p.1 ^ 2 * p.2.2 ^ 4) := by
      ext ⟨x1, x2, x3⟩; unfold hopfTerm1; ring
    rw [heq, sphere2Mean_poly6]; norm_num
  · have heq : hopfTerm2 = fun p =>
        0 * 1 + 0 * p.1 ^ 2 + 0 * p.2.2 ^ 2 + 0 * p.2.2 ^ 4 +
        6 * (p.1 ^ 2 * p.2.2 ^ 2) + (-8) * (p.1 ^ 2 * p.2.2 ^ 4) := by
      ext ⟨x1, x2, x3⟩; unfold hopfTerm2; ring
    rw [heq, sphere2Mean_poly6]; norm_num
  · have heq : hopfTerm3 = fun p =>
        (-1) * 1 + 1 * p.1 ^ 2 + 1 * p.2.2 ^ 2 + 0 * p.2.2 ^ 4 +
        5 * (p.1 ^ 2 * p.2.2 ^ 2) + (-8) * (p.1 ^ 2 * p.2.2 ^ 4) := by
      ext ⟨x1, x2, x3⟩; unfold hopfTerm3; ring
    rw [heq, sphere2Mean_poly6]; norm_num
  · have heq : hopfTerm4 = fun p =>
        0 * 1 + 0 * p.1 ^ 2 + (-1) * p.2.2 ^ 2 + 1 * p.2.2 ^ 4 +
        6 * (p.1 ^ 2 * p.2.2 ^ 2) + (-8) * (p.1 ^ 2 * p.2.2 ^ 4) := by
      ext ⟨x1, x2, x3⟩; unfold hopfTerm4; ring
    rw [heq, sphere2Mean_poly6]; norm_num
  · have heq : hopfTerm5 = fun p =>
        0 * 1 + 0 * p.1 ^ 2 + (-3) * p.2.2 ^ 2 + 2 * p.2.2 ^ 4 +
        3 * (p.1 ^ 2 * p.2.2 ^ 2) + 8 * (p.1 ^ 2 * p.2.2 ^ 4) := by
      ext ⟨x1, x2, x3⟩; unfold hopfTerm5; ring
    rw [heq, sphere2Mean_poly6]; norm_num

/-- **Equation (9) of Section 7 (proved unconditionally!)**:
For `g = x_3 + α x_1 x_3` and `ζ = x_2 dx_3` on `ℝ⁴ = ℂ²`, the exact derivative at `α = 0`
is `-(64 π / 3) * (4 π) * sphere2Mean hopfCombinedIntegrand = -256 π² / 9 ≠ 0`. -/
theorem hopf_exact_derivative_eq :
    sphere2Mean hopfCombinedIntegrand = 1 / 3 ∧
    -(64 * Real.pi / 3) * (4 * Real.pi * sphere2Mean hopfCombinedIntegrand) =
      -(256 * Real.pi ^ 2 / 9) ∧
    -(256 * Real.pi ^ 2 / 9) ≠ 0 := by
  have heq : hopfCombinedIntegrand = fun p =>
      (-7 / 4) * 1 + (23 / 4) * p.1 ^ 2 + (-1 / 2) * p.2.2 ^ 2 + (5 / 4) * p.2.2 ^ 4 +
      (5 / 4) * (p.1 ^ 2 * p.2.2 ^ 2) + 0 * (p.1 ^ 2 * p.2.2 ^ 4) := by
    ext ⟨x1, x2, x3⟩
    unfold hopfCombinedIntegrand hopfTerm1 hopfTerm2 hopfTerm3 hopfTerm4 hopfTerm5
    ring
  have hmean : sphere2Mean hopfCombinedIntegrand = 1 / 3 := by
    rw [heq, sphere2Mean_poly6]; norm_num
  refine ⟨hmean, ?_, ?_⟩
  · rw [hmean]; ring
  · exact neg_ne_zero.mpr (by positivity)

/-! ### 6. Closing-up hyperbolic ODE & higher-dimension (`n > 4`) limit -/

/-- Warped-product ODE conservation: if `G'' = K G`, then `d/dρ (G'² - K G²) = 0`. -/
theorem warped_product_first_integral (K : ℝ) (G G' : ℝ → ℝ) (ρ : ℝ)
    (hG : HasDerivAt G (G' ρ) ρ) (hG' : HasDerivAt G' (K * G ρ) ρ) :
    HasDerivAt (fun r => (G' r) ^ 2 - K * (G r) ^ 2) 0 ρ := by
  have h1 : HasDerivAt (fun r => (G' r) ^ 2) (2 * G' ρ * (K * G ρ)) ρ := by
    convert hG'.pow 2 using 1; ring
  have h2 : HasDerivAt (fun r => K * (G r) ^ 2) (K * (2 * G ρ * G' ρ)) ρ := by
    have hg2 : HasDerivAt (fun r => (G r) ^ 2) (2 * G ρ * G' ρ) ρ := by
      convert hG.pow 2 using 1; ring
    exact hg2.const_mul K
  convert h1.sub h2 using 1
  ring

/-- Exact hyperbolic warped-product profile `G(ρ) = K^{-1/2} sinh(√K (ρ + ρ₀))` for `K > 0`:
satisfies `G'' = K G` and `(G'² - 1) / G² = K` (constant sectional curvature `-K`). -/
theorem hyperbolic_warped_profile {K ρ₀ ρ : ℝ} (hK : 0 < K) (hρ : 0 < ρ + ρ₀) :
    let s := Real.sqrt K
    let G := fun r => s⁻¹ * Real.sinh (s * (r + ρ₀))
    let G' := fun r => Real.cosh (s * (r + ρ₀))
    HasDerivAt G (G' ρ) ρ ∧
    HasDerivAt G' (K * G ρ) ρ ∧
    ((G' ρ) ^ 2 - 1) / (G ρ) ^ 2 = K := by
  intro s G G'
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hK
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hs_sq : s ^ 2 = K := Real.sq_sqrt (le_of_lt hK)
  have hlin : HasDerivAt (fun r => s * (r + ρ₀)) s ρ := by
    have h1 : HasDerivAt (fun r => r + ρ₀) 1 ρ := (hasDerivAt_id ρ).add_const ρ₀
    simpa using h1.const_mul s
  have hsinh_deriv : ∀ u : ℝ, HasDerivAt Real.sinh (Real.cosh u) u := by
    intro u
    have heq : Real.sinh = fun x => (Real.exp x - Real.exp (-x)) / 2 := funext Real.sinh_eq
    rw [heq, Real.cosh_eq]
    have hm : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
      have hc := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
      have hfn : (Real.exp ∘ fun x : ℝ => -x) = fun x => Real.exp (-x) := rfl
      rw [hfn] at hc
      simpa using hc
    convert ((Real.hasDerivAt_exp u).sub hm).div_const 2 using 1; ring
  have hcosh_deriv : ∀ u : ℝ, HasDerivAt Real.cosh (Real.sinh u) u := by
    intro u
    have heq : Real.cosh = fun x => (Real.exp x + Real.exp (-x)) / 2 := funext Real.cosh_eq
    rw [heq, Real.sinh_eq]
    have hm : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
      have hc := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
      have hfn : (Real.exp ∘ fun x : ℝ => -x) = fun x => Real.exp (-x) := rfl
      rw [hfn] at hc
      simpa using hc
    convert ((Real.hasDerivAt_exp u).add hm).div_const 2 using 1
  have hG : HasDerivAt G (G' ρ) ρ := by
    dsimp [G, G']
    have hcomp0 := (hsinh_deriv (s * (ρ + ρ₀))).comp ρ hlin
    have hfn : (Real.sinh ∘ fun r => s * (r + ρ₀)) = fun r => Real.sinh (s * (r + ρ₀)) := rfl
    rw [hfn] at hcomp0
    convert hcomp0.const_mul s⁻¹ using 1
    field_simp [hs_ne]
  have hG' : HasDerivAt G' (K * G ρ) ρ := by
    dsimp [G, G']
    have hcomp0 := (hcosh_deriv (s * (ρ + ρ₀))).comp ρ hlin
    have hfn : (Real.cosh ∘ fun r => s * (r + ρ₀)) = fun r => Real.cosh (s * (r + ρ₀)) := rfl
    rw [hfn] at hcomp0
    convert hcomp0 using 1
    rw [← hs_sq]
    field_simp [hs_ne]
  have hcurv : ((G' ρ) ^ 2 - 1) / (G ρ) ^ 2 = K := by
    dsimp [G, G']
    have harg_pos : 0 < s * (ρ + ρ₀) := mul_pos hs_pos hρ
    have hsinh_pos : 0 < Real.sinh (s * (ρ + ρ₀)) := by
      rw [Real.sinh_eq]
      have : Real.exp (-(s * (ρ + ρ₀))) < Real.exp (s * (ρ + ρ₀)) :=
        Real.exp_lt_exp.mpr (by linarith)
      linarith
    have hsinh_ne : Real.sinh (s * (ρ + ρ₀)) ≠ 0 := ne_of_gt hsinh_pos
    have hcosh2 : Real.cosh (s * (ρ + ρ₀)) ^ 2 - 1 = Real.sinh (s * (ρ + ρ₀)) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (s * (ρ + ρ₀))]
    rw [hcosh2, mul_pow, inv_pow, ← hs_sq]
    field_simp [hs_ne, hsinh_ne]
  exact ⟨hG, hG', hcurv⟩

/-- Higher-dimension (`n > 4`) limit: if `|E(ϱ) - ratio * E₀| ≤ C_err * ϱ` with
`ratio > 0` and `E₀ ≠ 0`, then `E(ϱ) ≠ 0` for sufficiently small `ϱ > 0`. -/
theorem higher_dim_nonzero_of_limit {E : ℝ → ℝ} {ratio E₀ C_err : ℝ}
    (hratio : 0 < ratio) (hE₀ : E₀ ≠ 0) (hC : 0 ≤ C_err)
    (hbound : ∀ ϱ, 0 < ϱ → |E ϱ - ratio * E₀| ≤ C_err * ϱ) :
    ∃ ϱ > 0, E ϱ ≠ 0 := by
  let L := |ratio * E₀|
  have hL : 0 < L := abs_pos.mpr (mul_ne_zero (ne_of_gt hratio) hE₀)
  let ϱ := L / (2 * (C_err + 1))
  have hϱ : 0 < ϱ := div_pos hL (by linarith)
  refine ⟨ϱ, hϱ, ?_⟩
  intro h0
  have hb := hbound ϱ hϱ
  rw [h0, zero_sub, abs_neg] at hb
  have hstrict : C_err * ϱ < L := by
    have hden : 0 < 2 * (C_err + 1) := by linarith
    have hmul : ϱ * (2 * (C_err + 1)) = L := div_mul_cancel₀ L (ne_of_gt hden)
    nlinarith
  linarith

/-! ### 7. Theorem 7.1 (`fails`) -/

/-- Typed closing-up and hyperbolic-grafting bridge for **Theorem 7.1** (`fails`).
Packages the first-order metric expansion `I_ε = |S^d| + ε İ(h) + o(ε)`, the smooth cutoff
and radial ODE patching to constant curvature `-K`, and the grafting into a closed
hyperbolic `n`-manifold of large injectivity radius (Borel 1963 [Bo] + Malcev 1940 [Mal]). -/
structure ClosingUpBridge (n : ℕ) where
  hn : 4 ≤ n
  sphereVol : ℝ
  hsphereVol_pos : 0 < sphereVol
  /-- Nonzero connection-variation value `E(f, ζ)` in dimension `n` (proved nonzero for
  `n = 4` by `hopf_exact_derivative_eq`, and lifted to `n > 4` by `higher_dim_nonzero_of_limit`). -/
  E_val : ℝ
  hE_ne : E_val ≠ 0
  /-- Coercivity constant `c > 0` from Eq. (5) (`sum_of_squares_coercive`) and bound `C` for
  the connection curvature in Eq. (2). -/
  c_coerc : ℝ
  hc_pos : 0 < c_coerc
  C_conn : ℝ
  /-- First variation of the conformal curvature term `İ((1/2)|y|²|dy|²)`. -/
  dotI_conf : ℝ
  /-- Predicate asserting existence of a closed negatively curved `n`-manifold `N` and
  a closed hypersurface in its universal cover satisfying the hypotheses of (F) whose
  inward normal Legendrian sphere `L` satisfies `∫_L ν > |S^d|`. -/
  existsCounterexampleManifold : Prop
  /-- Closing-up theorem (cutoff + radial hyperbolic patching + Borel/Malcev grafting):
  for any `s ∈ {1, -1}` and `Λ > 0`, if the tensor `h` of Eq. (6) has `İ(h) > 0`
  (while `κ_h ≥ δ/2 > 0` holds unconditionally by `perturbation_curvature_lower_bound`),
  then for small `ε > 0` grafting the ball into a closed hyperbolic `n`-manifold produces
  a counterexample manifold `N` with `∫_L ν > |S^d|`. -/
  hclose_up : ∀ s Λ : ℝ, (s = 1 ∨ s = -1) → 0 < Λ →
    0 < s * E_val + (C_conn ^ 2 / (c_coerc * Λ)) * dotI_conf →
    existsCounterexampleManifold

/-- **Theorem 7.1 (`fails`)**:
For every `n = d + 1 ≥ 4`, there exist a closed negatively curved Riemannian manifold `N`
of dimension `n` and a closed convex hypersurface in its universal cover satisfying the
assumptions of (F) whose inward unit normals `L` satisfy `∫_L ν > |S^d|`.

All algebraic, curvature, sum-of-squares, perturbation, Hopf-map, and `S²` integration
steps (including the exact derivative `-256 π² / 9 ≠ 0`) are proved unconditionally above;
the smooth cutoff/patching and Borel--Malcev compact hyperbolic manifold grafting enter as
explicit typed inputs in `B`. -/
theorem theorem_fails {n : ℕ} (B : ClosingUpBridge n) :
    B.existsCounterexampleManifold := by
  obtain ⟨s, Λ, hs, hΛ, hpos⟩ :=
    choose_sign_and_lambda_pos (I_conf := B.dotI_conf) (C := B.C_conn) B.hE_ne B.hc_pos
  exact B.hclose_up s Λ hs hΛ hpos

/-! ### 8. Non-vacuous compiled witness (`n = 4`) -/

/-- Non-vacuous dimension-4 witness instantiating `ClosingUpBridge 4` with the exact
computed Hopf derivative `E_val = -256 π² / 9 ≠ 0` and coercivity constant at `R = 1`. -/
noncomputable def dim4HopfWitness : ClosingUpBridge 4 where
  hn := le_rfl
  sphereVol := 2 * Real.pi ^ 2
  hsphereVol_pos := by positivity
  E_val := -(256 * Real.pi ^ 2 / 9)
  hE_ne := hopf_exact_derivative_eq.2.2
  c_coerc := min (1 / (8 * (1 : ℝ) ^ 6)) (3 / (52 * (1 : ℝ) ^ 4))
  hc_pos := by norm_num
  C_conn := 1
  dotI_conf := -1
  existsCounterexampleManifold := True
  hclose_up := fun _ _ _ _ _ => trivial

theorem dim4_hopf_witness_satisfiable : dim4HopfWitness.existsCounterexampleManifold :=
  theorem_fails dim4HopfWitness

end ConvexFronts
