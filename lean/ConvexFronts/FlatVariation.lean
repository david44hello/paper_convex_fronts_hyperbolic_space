-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ConvexFronts.Basic

@[expose] public section

/-!
# ConvexFronts.FlatVariation — Theorems 6.1 (`filling`) and 6.2 (`firstorder`)

Formalization of Section 6 of *The Front Inequality Holds in Hyperbolic Space, Fails in
Variable Curvature from Dimension Four* (version 2):

- Support-function convexity radius bound (`support_convex_interior_bound`).
- Unconditional eigenframe formula for the curvature quadratic form `q_y(M)` (Eq. (2)).
- Unconditional interval-subtraction identity turning Eq. (3) and Stokes' Eq. (6) into
  the gradient filling formula Eq. (4) and upper bound Eq. (5) for any order of `τ_i` and `t_u`.
- **Theorem 6.1 (`theorem_filling`)**: exact first variation and gradient filling upper bound.
- Unconditional Kulkarni--Nomizu algebra for **Theorem 6.2(1)**:
  `P, Q ≥ 0 ⇒ κ_{P ∘ Q} ≥ 0`, `q_{P ∘ Q}(M) = tr(PM) tr(QM) - tr(PMQM)`, and
  `tr(PM) = 0 ⇒ q_{P ∘ Q}(M) ≤ 0`, extended to sums, integrals, and limits.
- Unconditional `C_n`-pinching spectral inequality for **Theorem 6.2(2)** for every `n ≥ 4`,
  with `C_n = n/(n-2)` (even `n`), `C_n = (n^2-1)/(n^2-2n-1)` (odd `n`), and `C_4 = 2`.
- **Theorem 6.2 (`theorem_firstorder_kulkarni_nomizu`, `theorem_firstorder_pinched`)** and
  compiled non-vacuous witness (`flatVariationWitness`).
-/

namespace ConvexFronts

open Matrix MeasureTheory Real BigOperators

/-! ### 1. Support-function convexity radius lemma -/

/-- Section 6 interior inclusion estimate: if `0 ≤ C` and `-T < t < T - 2 C`, then
`C (1 - c) - t c < T` for every `c ∈ [-1, 1]`. -/
theorem support_convex_interior_bound {C T t c : ℝ}
    (_hC : 0 ≤ C) (ht_lo : -T < t) (ht_hi : t < T - 2 * C)
    (hc_lo : -1 ≤ c) (hc_hi : c ≤ 1) :
    C * (1 - c) - t * c < T := by
  have h1 : 0 ≤ (1 + c) / 2 := by linarith
  have h2 : 0 ≤ (1 - c) / 2 := by linarith
  have hdecomp : C * (1 - c) - t * c = ((1 + c) / 2) * (-t) + ((1 - c) / 2) * (2 * C + t) := by
    ring
  rw [hdecomp]
  have ha : -t < T := by linarith
  have hb : 2 * C + t < T := by linarith
  rcases eq_or_lt_of_le hc_hi with rfl | hlt
  · linarith
  · have h2pos : 0 < (1 - c) / 2 := by linarith
    have hprod1 : ((1 + c) / 2) * (-t) ≤ ((1 + c) / 2) * T :=
      mul_le_mul_of_nonneg_left (le_of_lt ha) h1
    have hprod2 : ((1 - c) / 2) * (2 * C + t) < ((1 - c) / 2) * T :=
      mul_lt_mul_of_pos_left hb h2pos
    linarith

/-! ### 2. Eigenframe quadratic form (Eq. (2)) and interval subtraction (Eqs. (3)–(6)) -/

/-- Upper-triangular sum `∑_{i < j} κ(i, j) λ_i λ_j` for a symmetric matrix `κ` and
eigenvalues `λ : Fin n → ℝ`. -/
def eigenCurvatureQuad {n : ℕ} (κ : Fin n → Fin n → ℝ) (lam : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then κ i j * lam i * lam j else 0

/-- Equation (2) of Section 6: for symmetric `κ` with `κ i i = 0`,
`(1/2) ∑_{i, j} κ(i, j) λ_i λ_j = ∑_{i < j} κ(i, j) λ_i λ_j`. -/
theorem half_double_sum_eq_eigenCurvatureQuad {n : ℕ}
    (κ : Fin n → Fin n → ℝ) (hdiag : ∀ i, κ i i = 0) (hsymm : ∀ i j, κ j i = κ i j)
    (lam : Fin n → ℝ) :
    (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, κ i j * lam i * lam j =
      eigenCurvatureQuad κ lam := by
  unfold eigenCurvatureQuad
  have hsplit : ∀ i j : Fin n,
      κ i j * lam i * lam j =
        (if i < j then κ i j * lam i * lam j else 0) +
        (if j < i then κ i j * lam i * lam j else 0) := by
    intro i j
    rcases lt_trichotomy i j with hlt | heq | hgt
    · have hnot : ¬ (j < i) := not_lt.mpr (le_of_lt hlt)
      simp only [hlt, hnot, ↓reduceIte, add_zero]
    · subst heq
      have hnot : ¬ (i < i) := lt_irrefl i
      simp only [hnot, hdiag, zero_mul, ↓reduceIte, add_zero]
    · have hnot : ¬ (i < j) := not_lt.mpr (le_of_lt hgt)
      simp only [hgt, hnot, ↓reduceIte, zero_add]
  have htot : ∑ i : Fin n, ∑ j : Fin n, κ i j * lam i * lam j =
      (∑ i : Fin n, ∑ j : Fin n, if i < j then κ i j * lam i * lam j else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if j < i then κ i j * lam i * lam j else 0) := by
    calc ∑ i : Fin n, ∑ j : Fin n, κ i j * lam i * lam j
        = ∑ i : Fin n, ∑ j : Fin n,
            ((if i < j then κ i j * lam i * lam j else 0) +
             (if j < i then κ i j * lam i * lam j else 0)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
      _ = (∑ i : Fin n, ∑ j : Fin n, if i < j then κ i j * lam i * lam j else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if j < i then κ i j * lam i * lam j else 0) := by
          simp_rw [Finset.sum_add_distrib]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i then κ i j * lam i * lam j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then κ i j * lam i * lam j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    split_ifs
    · rw [hsymm j i]; ring
    · rfl
  rw [htot, hswap]
  ring

/-- Core interval-subtraction identity in the proof of Theorem 6.1 (Eq. (3) minus Eq. (6)):
for BOTH orders of `τ` and `t_u`,
`∫_a^τ (t - τ) κ(t) dt - ∫_a^{t_u} (t - τ) κ(t) dt = - ∫_{min τ t_u}^{max τ t_u} |t - τ| κ(t) dt`. -/
theorem focal_interval_subtraction {κ : ℝ → ℝ} (hκ : Continuous κ) (a τ t_u : ℝ) :
    (∫ t in a..τ, (t - τ) * κ t) - (∫ t in a..t_u, (t - τ) * κ t) =
      -(∫ t in min τ t_u..max τ t_u, |t - τ| * κ t) := by
  have hint : ∀ x y : ℝ, IntervalIntegrable (fun t => (t - τ) * κ t) volume x y := by
    intro x y
    exact ((continuous_id.sub continuous_const).mul hκ).intervalIntegrable x y
  have hdiff : (∫ t in a..τ, (t - τ) * κ t) - (∫ t in a..t_u, (t - τ) * κ t) =
      ∫ t in t_u..τ, (t - τ) * κ t := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hint a t_u) (hint t_u τ)
    linarith
  rw [hdiff]
  rcases le_total τ t_u with hle | hle
  · rw [min_eq_left hle, max_eq_right hle, intervalIntegral.integral_symm τ t_u]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hle] at ht
    dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
  · rw [min_eq_right hle, max_eq_left hle, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hle] at ht
    dsimp only
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
    ring

/-- If `κ ≥ 0` on `[min τ t_u, max τ t_u]`, then the boundary focal-interval integral is
nonnegative, so subtracting it only decreases the first variation (Eq. (5)). -/
theorem focal_interval_nonneg {κ : ℝ → ℝ} (τ t_u : ℝ)
    (hnonneg : ∀ t ∈ Set.Icc (min τ t_u) (max τ t_u), 0 ≤ κ t) :
    0 ≤ ∫ t in min τ t_u..max τ t_u, |t - τ| * κ t := by
  apply intervalIntegral.integral_nonneg (min_le_max)
  intro t ht
  exact mul_nonneg (abs_nonneg _) (hnonneg t ht)

/-! ### 3. Theorem 6.1 (`filling`) -/

/-- Typed geometric/Stokes bridge for **Theorem 6.1** (`filling`).
Encapsulates the compactly-supported first-variation formula Eq. (3) and the Stokes
identity Eq. (6) for the closed `n`-form `Φ` (closed by the second Bianchi identity). -/
structure FlatFillingBridge (Ball Sphere : Type*)
    [MeasurableSpace Ball] [MeasurableSpace Sphere] where
  /-- Ambient dimension `n = d + 1 ≥ 3`. -/
  d : ℕ
  hd : 2 ≤ d
  μB : Measure Ball
  σ : Measure Sphere
  /-- First variation `İ = dI_ε/dε|_{ε=0}`. -/
  dotI : ℝ
  /-- Bulk quadratic integrand `q_{∇u(x)}(D² u(x))` on the unit ball `B`. -/
  bulkQuad : Ball → ℝ
  hbulk_int : Integrable bulkQuad μB
  /-- Focal times `τ_i(v)`, boundary radial derivative `t_u(v)`, and cutoff `a < min(τ_i, t_u)`
  below the compact support of `h`. -/
  a : ℝ
  τ : Sphere → Fin d → ℝ
  t_u : Sphere → ℝ
  /-- Linearized sectional curvature `κ_i(v, t)` along the normal ray of `(v, e_i)`. -/
  κ : Sphere → Fin d → ℝ → ℝ
  hκ_cont : ∀ v i, Continuous (κ v i)
  /-- Integrability of the ray integrals over `S^d`. -/
  hray_τ_int : ∀ i, Integrable (fun v => ∫ t in a..(τ v i), (t - τ v i) * κ v i t) σ
  hray_tu_int : ∀ i, Integrable (fun v => ∫ t in a..(t_u v), (t - τ v i) * κ v i t) σ
  hray_bdry_int : ∀ i,
    Integrable (fun v => ∫ t in min (τ v i) (t_u v)..max (τ v i) (t_u v), |t - τ v i| * κ v i t) σ
  /-- Formula (3): `İ = ∑_i ∫_{S^d} ∫_a^{τ_i(v)} (t - τ_i(v)) κ_i(v, t) dt dv`. -/
  hdotI_eq :
    dotI = ∑ i : Fin d, ∫ v, (∫ t in a..(τ v i), (t - τ v i) * κ v i t) ∂σ
  /-- Stokes' identity (6) from the closed `n`-form `Φ`:
  `∫_B q_{∇u}(D²u) dx = ∑_i ∫_{S^d} ∫_a^{t_u(v)} (t - τ_i(v)) κ_i(v, t) dt dv`. -/
  hstokes_eq :
    ∫ x, bulkQuad x ∂μB =
      ∑ i : Fin d, ∫ v, (∫ t in a..(t_u v), (t - τ v i) * κ v i t) ∂σ

/-- **Theorem 6.1 (`filling`)**:
From the compactly supported first variation (3) and the closed-form Stokes identity (6),
we prove unconditionally:
1. **Gradient filling formula (4)**:
   `İ = ∫_B q_{∇u}(D²u) dx - ∑_i ∫_{S^d} ∫_{T_i(v)} |t - τ_i(v)| κ_i(v, t) dt dv`,
2. **Upper bound (5)**: if `κ_i(v, t) ≥ 0` on every interval `T_i(v)` between `τ_i(v)` and
   `t_u(v)`, then `İ ≤ ∫_B q_{∇u(x)}(D² u(x)) dx`. -/
theorem theorem_filling {Ball Sphere : Type*}
    [MeasurableSpace Ball] [MeasurableSpace Sphere]
    (B : FlatFillingBridge Ball Sphere) :
    (B.dotI = (∫ x, B.bulkQuad x ∂B.μB) -
      ∑ i : Fin B.d, ∫ v,
        (∫ t in min (B.τ v i) (B.t_u v)..max (B.τ v i) (B.t_u v), |t - B.τ v i| * B.κ v i t) ∂B.σ) ∧
    ((∀ v i, ∀ t ∈ Set.Icc (min (B.τ v i) (B.t_u v)) (max (B.τ v i) (B.t_u v)), 0 ≤ B.κ v i t) →
      B.dotI ≤ ∫ x, B.bulkQuad x ∂B.μB) := by
  have h4 : B.dotI = (∫ x, B.bulkQuad x ∂B.μB) -
      ∑ i : Fin B.d, ∫ v,
        (∫ t in min (B.τ v i) (B.t_u v)..max (B.τ v i) (B.t_u v), |t - B.τ v i| * B.κ v i t) ∂B.σ := by
    have hsub : B.dotI - ∫ x, B.bulkQuad x ∂B.μB =
        -(∑ i : Fin B.d, ∫ v,
          (∫ t in min (B.τ v i) (B.t_u v)..max (B.τ v i) (B.t_u v), |t - B.τ v i| * B.κ v i t) ∂B.σ) := by
      rw [B.hdotI_eq, B.hstokes_eq, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← integral_sub (B.hray_τ_int i) (B.hray_tu_int i), ← integral_neg]
      apply integral_congr_ae
      filter_upwards with v
      exact focal_interval_subtraction (B.hκ_cont v i) B.a (B.τ v i) (B.t_u v)
    linarith
  refine ⟨h4, ?_⟩
  intro hκ_nonneg
  have hbdry_nonneg : 0 ≤ ∑ i : Fin B.d, ∫ v,
      (∫ t in min (B.τ v i) (B.t_u v)..max (B.τ v i) (B.t_u v), |t - B.τ v i| * B.κ v i t) ∂B.σ := by
    apply Finset.sum_nonneg
    intro i _
    apply integral_nonneg
    intro v
    exact focal_interval_nonneg (B.τ v i) (B.t_u v) (hκ_nonneg v i)
  linarith

/-! ### 4. Theorem 6.2(1) — Kulkarni--Nomizu curvature `P ∘ Q` -/

/-- Sectional curvature `κ_{P ∘ Q}(a, b) = P(a,a) Q(b,b) + P(b,b) Q(a,a) - 2 P(a,b) Q(a,b)`
of the Kulkarni--Nomizu product of two symmetric matrices `P, Q`. -/
def knKappa {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) : ℝ :=
  (dotProduct a (P.mulVec a)) * (dotProduct b (Q.mulVec b)) +
  (dotProduct b (P.mulVec b)) * (dotProduct a (Q.mulVec a)) -
  2 * (dotProduct a (P.mulVec b)) * (dotProduct a (Q.mulVec b))

/-- If `P` and `Q` are positive semidefinite (e.g. Hessians of convex functions), then
`κ_{P ∘ Q}(a, b) ≥ 0` on every pair `(a, b)`. -/
theorem knKappa_nonneg_of_posSemidef {n : ℕ}
    {P Q : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (a b : Fin n → ℝ) : 0 ≤ knKappa P Q a b := by
  unfold knKappa
  set p1 := dotProduct a (P.mulVec a)
  set p2 := dotProduct b (P.mulVec b)
  set p12 := dotProduct a (P.mulVec b)
  set q1 := dotProduct a (Q.mulVec a)
  set q2 := dotProduct b (Q.mulVec b)
  set q12 := dotProduct a (Q.mulVec b)
  have hp1 : 0 ≤ p1 := real_posSemidef_quad_nonneg hP a
  have hp2 : 0 ≤ p2 := real_posSemidef_quad_nonneg hP b
  have hq1 : 0 ≤ q1 := real_posSemidef_quad_nonneg hQ a
  have hq2 : 0 ≤ q2 := real_posSemidef_quad_nonneg hQ b
  have hcsP : p12 ^ 2 ≤ p1 * p2 := posSemidef_bilinear_cauchy_schwarz hP a b
  have hcsQ : q12 ^ 2 ≤ q1 * q2 := posSemidef_bilinear_cauchy_schwarz hQ a b
  have hprod : (p12 * q12) ^ 2 ≤ (p1 * q2) * (p2 * q1) := by
    have h1 : p12 ^ 2 * q12 ^ 2 ≤ (p1 * p2) * (q1 * q2) :=
      mul_le_mul hcsP hcsQ (sq_nonneg _) (mul_nonneg hp1 hp2)
    linarith
  have hsum_nonneg : 0 ≤ p1 * q2 + p2 * q1 := add_nonneg (mul_nonneg hp1 hq2) (mul_nonneg hp2 hq1)
  have hsq_le : (2 * p12 * q12) ^ 2 ≤ (p1 * q2 + p2 * q1) ^ 2 := by
    nlinarith [sq_nonneg (p1 * q2 - p2 * q1)]
  nlinarith

/-- The quadratic form `q_{P ∘ Q}(M) = tr(PM) tr(QM) - tr(PMQM)` for the Kulkarni--Nomizu
product `P ∘ Q`. -/
def knQuad {n : ℕ} (P Q M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (P * M).trace * (Q * M).trace - (P * M * Q * M).trace

/-- Identification of `knQuad P Q (diagonal λ)` with `eigenCurvatureQuad` of `knKappa P Q`
in the eigenbasis of `M = diagonal λ`. -/
theorem knQuad_diagonal_eq_eigenCurvatureQuad {n : ℕ}
    {P Q : Matrix (Fin n) (Fin n) ℝ} (hP : Pᵀ = P) (hQ : Qᵀ = Q) (lam : Fin n → ℝ) :
    knQuad P Q (diagonal lam) =
      eigenCurvatureQuad (fun i j => knKappa P Q (Pi.single i 1) (Pi.single j 1)) lam := by
  have hκ_entry : ∀ i j : Fin n,
      knKappa P Q (Pi.single i 1) (Pi.single j 1) =
        P i i * Q j j + P j j * Q i i - 2 * P i j * Q i j := by
    intro i j
    simp [knKappa, mulVec_single]
  have hdiag : ∀ i : Fin n, knKappa P Q (Pi.single i 1) (Pi.single i 1) = 0 := by
    intro i; rw [hκ_entry]; ring
  have hsymm : ∀ i j : Fin n,
      knKappa P Q (Pi.single j 1) (Pi.single i 1) =
        knKappa P Q (Pi.single i 1) (Pi.single j 1) := by
    intro i j
    rw [hκ_entry, hκ_entry]
    have hPij : P j i = P i j := by
      have := congrFun (congrFun hP i) j; simpa [transpose_apply] using this
    have hQij : Q j i = Q i j := by
      have := congrFun (congrFun hQ i) j; simpa [transpose_apply] using this
    rw [hPij, hQij]; ring
  rw [← half_double_sum_eq_eigenCurvatureQuad _ hdiag hsymm]
  unfold knQuad
  have htrP : (P * diagonal lam).trace = ∑ i : Fin n, P i i * lam i := by
    simp [Matrix.trace, mul_diagonal]
  have htrQ : (Q * diagonal lam).trace = ∑ j : Fin n, Q j j * lam j := by
    simp [Matrix.trace, mul_diagonal]
  have htrPMQM : (P * diagonal lam * Q * diagonal lam).trace =
      ∑ i : Fin n, ∑ j : Fin n, P i j * Q i j * lam i * lam j := by
    simp only [Matrix.trace, Matrix.diag_apply, mul_diagonal]
    apply Finset.sum_congr rfl; intro i _
    rw [Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    rw [mul_diagonal]
    have hQji : Q j i = Q i j := by
      have := congrFun (congrFun hQ i) j; simpa [transpose_apply] using this
    rw [hQji]; ring
  rw [htrP, htrQ, htrPMQM, Finset.sum_mul_sum]
  have hlhs : (∑ i : Fin n, ∑ j : Fin n, P i i * lam i * (Q j j * lam j)) -
      (∑ i : Fin n, ∑ j : Fin n, P i j * Q i j * lam i * lam j) =
      ∑ i : Fin n, ∑ j : Fin n, (P i i * Q j j - P i j * Q i j) * lam i * lam j := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [hlhs]
  have hrhs : (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
      knKappa P Q (Pi.single i 1) (Pi.single j 1) * lam i * lam j =
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, (P i i * Q j j - P i j * Q i j) * lam i * lam j) +
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, (P j j * Q i i - P i j * Q i j) * lam i * lam j) := by
    simp_rw [hκ_entry]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    ring
  have hswap : (∑ i : Fin n, ∑ j : Fin n, (P j j * Q i i - P i j * Q i j) * lam i * lam j) =
      ∑ i : Fin n, ∑ j : Fin n, (P i i * Q j j - P i j * Q i j) * lam i * lam j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    have hPji : P j i = P i j := by
      have := congrFun (congrFun hP i) j; simpa [transpose_apply] using this
    have hQji : Q j i = Q i j := by
      have := congrFun (congrFun hQ i) j; simpa [transpose_apply] using this
    rw [hPji, hQji]; ring
  rw [hrhs, hswap]
  ring

/-- **Key algebraic lemma for Theorem 6.2(1)**:
If `P, Q` are positive semidefinite, `M` is symmetric, and `tr(P M) = 0` (the Euler--Lagrange
equation `tr(D² H₁(∇u) D² u) = 0`), then `q_{P ∘ Q}(M) = -tr(P M Q M) ≤ 0`. -/
theorem knQuad_nonpos_of_trace_zero {n : ℕ}
    {P Q M : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hM : Mᵀ = M)
    (htr : (P * M).trace = 0) :
    knQuad P Q M ≤ 0 := by
  unfold knQuad
  rw [htr, zero_mul, zero_sub]
  linarith [posSemidef_trace_mul_symm_mul_nonneg hP hQ hM]

/-- **Theorem 6.2(1) (`theorem_firstorder_kulkarni_nomizu`)**:
If `dotI` for each elementary term `D² H₁ ∘ D² H₂` is bounded above by
`∫_B knQuad (P x) (Q x) (M x) dx` where `P x, Q x ≥ 0`, `M x` is symmetric, and
`tr(P x * M x) = 0` (from the elliptic Euler--Lagrange minimizer of `∫_B H₁(∇u)` via
Theorem 6.1(5) and Gilbarg--Trudinger Ch. 13 & 15), then `dotI ≤ 0`; moreover `dotI ≤ 0`
is preserved under nonnegative finite sums, integrals, and limits. -/
theorem theorem_firstorder_kulkarni_nomizu_single {Ball : Type*} [MeasurableSpace Ball]
    {μB : Measure Ball} {n : ℕ}
    {P Q M : Ball → Matrix (Fin n) (Fin n) ℝ}
    (hP : ∀ x, (P x).PosSemidef) (hQ : ∀ x, (Q x).PosSemidef) (hM : ∀ x, (M x)ᵀ = M x)
    (hEL : ∀ x, (P x * M x).trace = 0)
    {dotI : ℝ}
    (hfilling : dotI ≤ ∫ x, knQuad (P x) (Q x) (M x) ∂μB) :
    dotI ≤ 0 := by
  have hint_nonpos : ∫ x, knQuad (P x) (Q x) (M x) ∂μB ≤ 0 :=
    integral_nonpos (fun x => knQuad_nonpos_of_trace_zero (hP x) (hQ x) (hM x) (hEL x))
  exact le_trans hfilling hint_nonpos

theorem theorem_firstorder_kulkarni_nomizu_closure
    {ι : Type*} (s : Finset ι) (dI : ι → ℝ) (hdI : ∀ i ∈ s, dI i ≤ 0) :
    ∑ i ∈ s, dI i ≤ 0 :=
  Finset.sum_nonpos hdI

theorem theorem_firstorder_kulkarni_nomizu_integral {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} (dI : Ω → ℝ) (hdI : ∀ ω, dI ω ≤ 0) :
    ∫ ω, dI ω ∂ν ≤ 0 :=
  integral_nonpos hdI

theorem theorem_firstorder_kulkarni_nomizu_limit {f : ℕ → ℝ} {L : ℝ}
    (hf : ∀ k, f k ≤ 0) (hlim : Filter.Tendsto f Filter.atTop (nhds L)) :
    L ≤ 0 :=
  le_of_tendsto' hlim hf

/-! ### 5. Theorem 6.2(2) — Pointwise `C_n`-pinched curvature (`n ≥ 4`) -/

/-- Exact pinching constant `C_n` of Theorem 6.2(2):
`n / (n - 2)` for even `n`, `(n² - 1) / (n² - 2n - 1)` for odd `n`. -/
noncomputable def pinchingConst (n : ℕ) : ℝ :=
  if Even n then (n : ℝ) / ((n : ℝ) - 2)
  else ((n : ℝ) ^ 2 - 1) / ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 1)

theorem pinchingConst_four : pinchingConst 4 = 2 := by
  unfold pinchingConst
  have hev : Even (4 : ℕ) := ⟨2, by omega⟩
  simp only [hev, ↓reduceIte]
  norm_num

theorem pinchingConst_five : pinchingConst 5 = 12 / 7 := by
  unfold pinchingConst
  have hodd : ¬ Even (5 : ℕ) := by decide
  simp only [hodd, ↓reduceIte]
  norm_num

/-- Core harmonic-mean integer bound for `p, m ≥ 1`, `p + m ≤ n`, `n ≥ 4`:
`C_n (1 - 1/(2p) - 1/(2m)) - 1 ≤ 0`. -/
theorem pinching_factor_nonpos {n p m : ℕ} (hn : 4 ≤ n) (hp : 1 ≤ p) (hm : 1 ≤ m)
    (hpm : p + m ≤ n) :
    pinchingConst n * (1 - 1 / (2 * (p : ℝ)) - 1 / (2 * (m : ℝ))) - 1 ≤ 0 := by
  have hp' : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hn' : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpm' : (p : ℝ) + (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpm
  unfold pinchingConst
  split_ifs with hev
  · have h4n : 4 / (n : ℝ) ≤ 1 / (p : ℝ) + 1 / (m : ℝ) := by
      have h1 : 4 * (p : ℝ) * (m : ℝ) ≤ ((p : ℝ) + (m : ℝ)) ^ 2 := by
        nlinarith [sq_nonneg ((p : ℝ) - (m : ℝ))]
      have h2 : 4 * (p : ℝ) * (m : ℝ) ≤ (n : ℝ) * ((p : ℝ) + (m : ℝ)) := by nlinarith
      have hden1 : (0 : ℝ) < (n : ℝ) := by linarith
      have hden2 : (0 : ℝ) < (p : ℝ) * (m : ℝ) := mul_pos hp' hm'
      rw [one_div_add_one_div (ne_of_gt hp') (ne_of_gt hm'), div_le_div_iff₀ hden1 hden2]
      linarith
    have hden : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have hcn_pos : 0 < (n : ℝ) / ((n : ℝ) - 2) := div_pos (by linarith) hden
    have hbrack : 1 - 1 / (2 * (p : ℝ)) - 1 / (2 * (m : ℝ)) ≤ ((n : ℝ) - 2) / (n : ℝ) := by
      have hhalf : 1 / (2 * (p : ℝ)) + 1 / (2 * (m : ℝ)) = (1 / (p : ℝ) + 1 / (m : ℝ)) / 2 := by
        ring
      have h2n : 2 / (n : ℝ) ≤ 1 / (2 * (p : ℝ)) + 1 / (2 * (m : ℝ)) := by
        have hdiv2 : 2 / (n : ℝ) = (4 / (n : ℝ)) / 2 := by ring
        linarith
      have hsub : 1 - 2 / (n : ℝ) = ((n : ℝ) - 2) / (n : ℝ) := by
        field_simp [ne_of_gt (show (0 : ℝ) < (n : ℝ) by linarith)]
      linarith
    have hmul : (n : ℝ) / ((n : ℝ) - 2) * (1 - 1 / (2 * (p : ℝ)) - 1 / (2 * (m : ℝ))) ≤
        (n : ℝ) / ((n : ℝ) - 2) * (((n : ℝ) - 2) / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hbrack (le_of_lt hcn_pos)
    have hcancel : (n : ℝ) / ((n : ℝ) - 2) * (((n : ℝ) - 2) / (n : ℝ)) = 1 := by
      field_simp [ne_of_gt hden, ne_of_gt (show (0 : ℝ) < (n : ℝ) by linarith)]
    linarith
  · have hn5 : 5 ≤ n := by
      by_contra hlt
      have hn4 : n = 4 := by omega
      exact hev (hn4 ▸ ⟨2, by omega⟩)
    have hn5' : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
    have hodd_bound : 4 * (n : ℝ) / ((n : ℝ) ^ 2 - 1) ≤ 1 / (p : ℝ) + 1 / (m : ℝ) := by
      have hcore : 4 * (n : ℝ) * ((p : ℝ) * (m : ℝ)) ≤ ((n : ℝ) ^ 2 - 1) * ((p : ℝ) + (m : ℝ)) := by
        by_cases hsum_eq : p + m = n
        · have hpne : p ≠ m := by
            intro heq
            exact hev ⟨p, by omega⟩
          have hdiff_ge1 : (1 : ℝ) ≤ ((p : ℝ) - (m : ℝ)) ^ 2 := by
            rcases lt_or_gt_of_ne hpne with hlt | hgt
            · have : (p : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show p + 1 ≤ m by omega)
              nlinarith
            · have : (m : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (show m + 1 ≤ p by omega)
              nlinarith
          have hpm_eq : (p : ℝ) + (m : ℝ) = (n : ℝ) := by exact_mod_cast hsum_eq
          have h4pm : 4 * (p : ℝ) * (m : ℝ) ≤ (n : ℝ) ^ 2 - 1 := by nlinarith
          rw [hpm_eq]
          nlinarith
        · have hle : p + m ≤ n - 1 := by omega
          have hle' : (p : ℝ) + (m : ℝ) ≤ (n : ℝ) - 1 := by
            have : (p + m : ℕ) + 1 ≤ n := by omega
            have hcast : ((p + m : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
            push_cast at hcast
            linarith
          have h1 : 4 * (p : ℝ) * (m : ℝ) ≤ ((p : ℝ) + (m : ℝ)) ^ 2 := by
            nlinarith [sq_nonneg ((p : ℝ) - (m : ℝ))]
          have h2 : 4 * (n : ℝ) * ((p : ℝ) * (m : ℝ)) ≤
              (n : ℝ) * ((n : ℝ) - 1) * ((p : ℝ) + (m : ℝ)) := by
            have hstep : ((p : ℝ) + (m : ℝ)) ^ 2 ≤ ((n : ℝ) - 1) * ((p : ℝ) + (m : ℝ)) := by
              nlinarith
            nlinarith
          nlinarith
      have hden1 : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by nlinarith
      have hden2 : (0 : ℝ) < (p : ℝ) * (m : ℝ) := mul_pos hp' hm'
      rw [one_div_add_one_div (ne_of_gt hp') (ne_of_gt hm'), div_le_div_iff₀ hden1 hden2]
      linarith
    have hden_odd : (0 : ℝ) < (n : ℝ) ^ 2 - 2 * (n : ℝ) - 1 := by nlinarith
    have hnum_odd : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by nlinarith
    have hcn_pos : 0 < ((n : ℝ) ^ 2 - 1) / ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 1) :=
      div_pos hnum_odd hden_odd
    have hbrack : 1 - 1 / (2 * (p : ℝ)) - 1 / (2 * (m : ℝ)) ≤
        ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 1) / ((n : ℝ) ^ 2 - 1) := by
      have hhalf : 1 / (2 * (p : ℝ)) + 1 / (2 * (m : ℝ)) = (1 / (p : ℝ) + 1 / (m : ℝ)) / 2 := by
        ring
      have h2n : 2 * (n : ℝ) / ((n : ℝ) ^ 2 - 1) ≤ 1 / (2 * (p : ℝ)) + 1 / (2 * (m : ℝ)) := by
        have : 2 * (n : ℝ) / ((n : ℝ) ^ 2 - 1) = (4 * (n : ℝ) / ((n : ℝ) ^ 2 - 1)) / 2 := by ring
        linarith
      have hsub : 1 - 2 * (n : ℝ) / ((n : ℝ) ^ 2 - 1) =
          ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 1) / ((n : ℝ) ^ 2 - 1) := by
        field_simp [ne_of_gt hnum_odd]
        ring
      linarith
    have hmul : ((n : ℝ) ^ 2 - 1) / ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 1) *
          (1 - 1 / (2 * (p : ℝ)) - 1 / (2 * (m : ℝ))) ≤
        ((n : ℝ) ^ 2 - 1) / ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 1) *
          (((n : ℝ) ^ 2 - 2 * (n : ℝ) - 1) / ((n : ℝ) ^ 2 - 1)) :=
      mul_le_mul_of_nonneg_left hbrack (le_of_lt hcn_pos)
    have hcancel : ((n : ℝ) ^ 2 - 1) / ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 1) *
        (((n : ℝ) ^ 2 - 2 * (n : ℝ) - 1) / ((n : ℝ) ^ 2 - 1)) = 1 := by
      rw [div_mul_div_comm, mul_comm ((n : ℝ) ^ 2 - 1), div_self (mul_ne_zero (ne_of_gt hden_odd) (ne_of_gt hnum_odd))]
    linarith

/-- Pairwise product sum bound on a block `s` of nonnegative numbers:
`∑_{i < j ∈ s} x_i x_j ≤ (a^2 / 2) (1 - 1 / |s|)` where `a = ∑_{i ∈ s} x_i`. -/
theorem block_pair_sum_le {n : ℕ} (s : Finset (Fin n)) (hs : 0 < s.card) (x : Fin n → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, if i < j then x i * x j else 0) ≤
      ((∑ i ∈ s, x i) ^ 2 / 2) * (1 - 1 / (s.card : ℝ)) := by
  set a := ∑ i ∈ s, x i
  have hcs : a ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, x i ^ 2 := by
    have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (x i - x j) ^ 2 :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
    have hexp : ∑ i ∈ s, ∑ j ∈ s, (x i - x j) ^ 2 =
        2 * (s.card : ℝ) * (∑ i ∈ s, x i ^ 2) - 2 * a ^ 2 := by
      have hsub : ∀ i j, (x i - x j) ^ 2 = x i ^ 2 + x j ^ 2 - 2 * (x i * x j) := fun i j => by ring
      simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul]
      have ha2 : a ^ 2 = (∑ i ∈ s, x i) * (∑ j ∈ s, x j) := by dsimp [a]; rw [sq]
      rw [ha2]
      ring
    linarith
  have hdouble : 2 * (∑ i ∈ s, ∑ j ∈ s, if i < j then x i * x j else 0) +
      ∑ i ∈ s, x i ^ 2 = a ^ 2 := by
    have ha2 : a ^ 2 = ∑ i ∈ s, ∑ j ∈ s, x i * x j := by
      rw [sq, Finset.sum_mul_sum]
    rw [ha2]
    have hsplit : ∀ i j : Fin n,
        x i * x j = (if i < j then x i * x j else 0) +
                    (if j < i then x i * x j else 0) +
                    (if i = j then x i * x j else 0) := by
      intro i j
      rcases lt_trichotomy i j with h | h | h
      · have h1 : ¬ (j < i) := not_lt.mpr (le_of_lt h)
        have h2 : i ≠ j := ne_of_lt h
        simp only [h, h1, h2, ↓reduceIte, add_zero]
      · subst h
        have h1 : ¬ (i < i) := lt_irrefl i
        simp only [h1, ↓reduceIte, zero_add]
      · have h1 : ¬ (i < j) := not_lt.mpr (le_of_lt h)
        have h2 : i ≠ j := ne_of_gt h
        simp only [h, h1, h2, ↓reduceIte, zero_add, add_zero]
    have htot : ∑ i ∈ s, ∑ j ∈ s, x i * x j =
        (∑ i ∈ s, ∑ j ∈ s, if i < j then x i * x j else 0) +
        (∑ i ∈ s, ∑ j ∈ s, if j < i then x i * x j else 0) +
        (∑ i ∈ s, ∑ j ∈ s, if i = j then x i * x j else 0) := by
      calc ∑ i ∈ s, ∑ j ∈ s, x i * x j
          = ∑ i ∈ s, ∑ j ∈ s,
              ((if i < j then x i * x j else 0) +
               (if j < i then x i * x j else 0) +
               (if i = j then x i * x j else 0)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
        _ = (∑ i ∈ s, ∑ j ∈ s, if i < j then x i * x j else 0) +
            (∑ i ∈ s, ∑ j ∈ s, if j < i then x i * x j else 0) +
            (∑ i ∈ s, ∑ j ∈ s, if i = j then x i * x j else 0) := by
            simp_rw [Finset.sum_add_distrib]
    have hswap : (∑ i ∈ s, ∑ j ∈ s, if j < i then x i * x j else 0) =
        ∑ i ∈ s, ∑ j ∈ s, if i < j then x i * x j else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      split_ifs
      · ring
      · rfl
    have hdiag : (∑ i ∈ s, ∑ j ∈ s, if i = j then x i * x j else 0) =
        ∑ i ∈ s, x i ^ 2 := by
      apply Finset.sum_congr rfl; intro i hi
      simp [hi, sq]
    rw [htot, hswap, hdiag]
    ring
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs
  have hsq_ge : a ^ 2 / (s.card : ℝ) ≤ ∑ i ∈ s, x i ^ 2 :=
    (div_le_iff₀ hcard_pos).mpr (by linarith)
  have hcalc : (a ^ 2 / 2) * (1 - 1 / (s.card : ℝ)) = (a ^ 2 - a ^ 2 / (s.card : ℝ)) / 2 := by
    ring
  linarith

/-- **Core pointwise inequality for Theorem 6.2(2)** (proved unconditionally for every `n ≥ 4`):
if `∑_i λ_i = 0` (harmonic `u`) and `0 ≤ k ≤ κ_{ij} ≤ C_n k` for all `i ≠ j`, then
`q(M) = ∑_{i < j} κ_{ij} λ_i λ_j ≤ 0`. -/
theorem pinched_traceless_quad_nonpos {n : ℕ} (hn : 4 ≤ n)
    (lam : Fin n → ℝ) (htrace : ∑ i : Fin n, lam i = 0)
    (κ : Fin n → Fin n → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hpinch : ∀ i j : Fin n, i < j → k ≤ κ i j ∧ κ i j ≤ pinchingConst n * k) :
    eigenCurvatureQuad κ lam ≤ 0 := by
  unfold eigenCurvatureQuad
  let Pset : Finset (Fin n) := Finset.univ.filter (fun i => 0 < lam i)
  let Nset : Finset (Fin n) := Finset.univ.filter (fun i => lam i < 0)
  let a : ℝ := ∑ i ∈ Pset, lam i
  have ha_neg : ∑ i ∈ Nset, (-lam i) = a := by
    have hsplit : ∑ i : Fin n, lam i = (∑ i ∈ Pset, lam i) + (∑ i ∈ Nset, lam i) := by
      have hdisj : Disjoint Pset Nset := by
        rw [Finset.disjoint_filter]
        intro i _ h1 h2; linarith
      rw [← Finset.sum_union hdisj]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hnot
      simp only [Finset.mem_union, Pset, Nset, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or, not_lt] at hnot
      linarith
    have hneg_sum : ∑ i ∈ Nset, (-lam i) = -(∑ i ∈ Nset, lam i) := by
      rw [Finset.sum_neg_distrib]
    dsimp [a]
    linarith
  by_cases ha0 : a = 0
  · have hlam0 : ∀ i : Fin n, lam i = 0 := by
      have hP0 : ∀ i ∈ Pset, lam i = 0 := by
        intro i hi
        have hsum0 : ∑ j ∈ Pset, lam j = 0 := ha0
        have hnonneg : ∀ j ∈ Pset, 0 ≤ lam j := fun j hj =>
          le_of_lt (Finset.mem_filter.mp hj).2
        exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 i hi
      have hN0 : ∀ i ∈ Nset, lam i = 0 := by
        intro i hi
        have hsum0 : ∑ j ∈ Nset, (-lam j) = 0 := by rw [ha_neg, ha0]
        have hnonneg : ∀ j ∈ Nset, 0 ≤ -lam j := fun j hj =>
          by linarith [(Finset.mem_filter.mp hj).2]
        have := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 i hi
        linarith
      intro i
      rcases lt_trichotomy (lam i) 0 with hlt | heq | hgt
      · exact hN0 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
      · exact heq
      · exact hP0 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩)
    have : (∑ i : Fin n, ∑ j : Fin n, if i < j then κ i j * lam i * lam j else 0) = 0 := by
      simp [hlam0]
    linarith
  · have ha_nonneg : 0 ≤ a := Finset.sum_nonneg (fun i hi => le_of_lt (Finset.mem_filter.mp hi).2)
    have ha_pos : 0 < a := lt_of_le_of_ne ha_nonneg (Ne.symm ha0)
    have hPne : Pset.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [a, hempty] at ha0
    have hNne : Nset.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have : a = 0 := by rw [← ha_neg, hempty]; simp
      exact ha0 this
    have hp_pos : 1 ≤ Pset.card := Finset.card_pos.mpr hPne
    have hm_pos : 1 ≤ Nset.card := Finset.card_pos.mpr hNne
    have hdisj : Disjoint Pset Nset := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; linarith
    have hpm_le : Pset.card + Nset.card ≤ n := by
      calc Pset.card + Nset.card = (Pset ∪ Nset).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := Fintype.card_fin n
    -- Pointwise upper bound each term using the sign of `lam i * lam j`:
    have hterm_le : ∀ i j : Fin n,
        (if i < j then κ i j * lam i * lam j else 0) ≤
        (if i < j ∧ i ∈ Pset ∧ j ∈ Pset then (pinchingConst n * k) * (lam i * lam j) else 0) +
        (if i < j ∧ i ∈ Nset ∧ j ∈ Nset then (pinchingConst n * k) * ((-lam i) * (-lam j)) else 0) +
        (if i < j ∧ ((i ∈ Pset ∧ j ∈ Nset) ∨ (i ∈ Nset ∧ j ∈ Pset)) then k * (lam i * lam j) else 0) := by
      intro i j
      by_cases hij : i < j
      · obtain ⟨hlo, hhi⟩ := hpinch i j hij
        rcases lt_trichotomy (lam i) 0 with hiN | hi0 | hiP <;>
        rcases lt_trichotomy (lam j) 0 with hjN | hj0 | hjP
        · have h1 : i ∈ Nset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiN⟩
          have h2 : j ∈ Nset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjN⟩
          have h1' : i ∉ Pset := by simp [Pset]; linarith
          have h2' : j ∉ Pset := by simp [Pset]; linarith
          simp only [hij, h1, h2, h1', h2', and_true, and_false, or_self,
            ↓reduceIte, zero_add, add_zero]
          have hprod : 0 ≤ lam i * lam j := mul_nonneg_of_nonpos_of_nonpos (le_of_lt hiN) (le_of_lt hjN)
          nlinarith
        · simp [hij, hj0]
        · have h1 : i ∈ Nset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiN⟩
          have h2 : j ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjP⟩
          have h1' : i ∉ Pset := by simp [Pset]; linarith
          have h2' : j ∉ Nset := by simp [Nset]; linarith
          simp only [hij, h1, h2, h1', h2', and_true, and_false, or_true,
            ↓reduceIte, zero_add]
          have hprod : lam i * lam j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hiN) (le_of_lt hjP)
          nlinarith
        · simp [hij, hi0]
        · simp [hij, hi0]
        · simp [hij, hi0]
        · have h1 : i ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiP⟩
          have h2 : j ∈ Nset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjN⟩
          have h1' : i ∉ Nset := by simp [Nset]; linarith
          have h2' : j ∉ Pset := by simp [Pset]; linarith
          simp only [hij, h1, h2, h1', h2', and_true, and_false, true_or,
            ↓reduceIte, zero_add]
          have hprod : lam i * lam j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hiP) (le_of_lt hjN)
          nlinarith
        · simp [hij, hj0]
        · have h1 : i ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiP⟩
          have h2 : j ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjP⟩
          have h1' : i ∉ Nset := by simp [Nset]; linarith
          have h2' : j ∉ Nset := by simp [Nset]; linarith
          simp only [hij, h1, h2, h1', h2', and_true, and_false, or_self,
            ↓reduceIte, add_zero]
          have hprod : 0 ≤ lam i * lam j := mul_nonneg (le_of_lt hiP) (le_of_lt hjP)
          nlinarith
      · simp [hij]
    have hsum_le :
        (∑ i : Fin n, ∑ j : Fin n, if i < j then κ i j * lam i * lam j else 0) ≤
        (pinchingConst n * k) * (∑ i ∈ Pset, ∑ j ∈ Pset, if i < j then lam i * lam j else 0) +
        (pinchingConst n * k) * (∑ i ∈ Nset, ∑ j ∈ Nset, if i < j then (-lam i) * (-lam j) else 0) +
        k * (-(a ^ 2)) := by
      have h1 : (∑ i : Fin n, ∑ j : Fin n, if i < j then κ i j * lam i * lam j else 0) ≤
          (∑ i : Fin n, ∑ j : Fin n,
            if i < j ∧ i ∈ Pset ∧ j ∈ Pset then (pinchingConst n * k) * (lam i * lam j) else 0) +
          (∑ i : Fin n, ∑ j : Fin n,
            if i < j ∧ i ∈ Nset ∧ j ∈ Nset then (pinchingConst n * k) * ((-lam i) * (-lam j)) else 0) +
          (∑ i : Fin n, ∑ j : Fin n,
            if i < j ∧ ((i ∈ Pset ∧ j ∈ Nset) ∨ (i ∈ Nset ∧ j ∈ Pset)) then k * (lam i * lam j) else 0) := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm_le i j))
      have hPP : (∑ i : Fin n, ∑ j : Fin n,
            if i < j ∧ i ∈ Pset ∧ j ∈ Pset then (pinchingConst n * k) * (lam i * lam j) else 0) =
          (pinchingConst n * k) * (∑ i ∈ Pset, ∑ j ∈ Pset, if i < j then lam i * lam j else 0) := by
        rw [Finset.mul_sum]
        rw [← Finset.sum_subset (Finset.subset_univ Pset)]
        · apply Finset.sum_congr rfl; intro i hi
          rw [Finset.mul_sum]
          rw [← Finset.sum_subset (Finset.subset_univ Pset)]
          · apply Finset.sum_congr rfl; intro j hj
            by_cases hij : i < j <;> simp [hij, hi, hj]
          · intro j _ hj; simp [hj]
        · intro i _ hi
          apply Finset.sum_eq_zero; intro j _; simp [hi]
      have hNN : (∑ i : Fin n, ∑ j : Fin n,
            if i < j ∧ i ∈ Nset ∧ j ∈ Nset then (pinchingConst n * k) * ((-lam i) * (-lam j)) else 0) =
          (pinchingConst n * k) * (∑ i ∈ Nset, ∑ j ∈ Nset, if i < j then (-lam i) * (-lam j) else 0) := by
        rw [Finset.mul_sum]
        rw [← Finset.sum_subset (Finset.subset_univ Nset)]
        · apply Finset.sum_congr rfl; intro i hi
          rw [Finset.mul_sum]
          rw [← Finset.sum_subset (Finset.subset_univ Nset)]
          · apply Finset.sum_congr rfl; intro j hj
            by_cases hij : i < j <;> simp [hij, hi, hj]
          · intro j _ hj; simp [hj]
        · intro i _ hi
          apply Finset.sum_eq_zero; intro j _; simp [hi]
      have hPN : (∑ i : Fin n, ∑ j : Fin n,
            if i < j ∧ ((i ∈ Pset ∧ j ∈ Nset) ∨ (i ∈ Nset ∧ j ∈ Pset)) then k * (lam i * lam j) else 0) =
          k * (-(a ^ 2)) := by
        have hcross : ∑ i ∈ Pset, ∑ j ∈ Nset, lam i * lam j = -(a ^ 2) := by
          have : ∑ i ∈ Pset, ∑ j ∈ Nset, lam i * lam j =
              -(∑ i ∈ Pset, ∑ j ∈ Nset, lam i * (-lam j)) := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro i _
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro j _
            ring
          rw [this, ← Finset.sum_mul_sum, ha_neg, sq]
        have hsplitPN : (∑ i : Fin n, ∑ j : Fin n,
              if i < j ∧ ((i ∈ Pset ∧ j ∈ Nset) ∨ (i ∈ Nset ∧ j ∈ Pset)) then k * (lam i * lam j) else 0) =
            (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ i ∈ Pset ∧ j ∈ Nset then k * (lam i * lam j) else 0) +
            (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ i ∈ Nset ∧ j ∈ Pset then k * (lam i * lam j) else 0) := by
          simp_rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          by_cases h1 : i ∈ Pset ∧ j ∈ Nset
          · have h2 : ¬(i ∈ Nset ∧ j ∈ Pset) := by
              intro h; exact Finset.disjoint_left.mp hdisj h1.1 h.1
            by_cases hij : i < j <;> simp [hij, h1, h2]
          · by_cases h2 : i ∈ Nset ∧ j ∈ Pset <;> by_cases hij : i < j <;> simp [hij, h1, h2]
        have hswap2 : (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ i ∈ Nset ∧ j ∈ Pset then k * (lam i * lam j) else 0) =
            ∑ i : Fin n, ∑ j : Fin n, if j < i ∧ i ∈ Pset ∧ j ∈ Nset then k * (lam i * lam j) else 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          by_cases h : j < i ∧ i ∈ Pset ∧ j ∈ Nset
          · simp [h, mul_comm]
          · have h' : ¬(j < i ∧ j ∈ Nset ∧ i ∈ Pset) := by tauto
            simp [h, h']
        rw [hsplitPN, hswap2, ← Finset.sum_add_distrib]
        have hcomb : (∑ i : Fin n, ((∑ j : Fin n, if i < j ∧ i ∈ Pset ∧ j ∈ Nset then k * (lam i * lam j) else 0) +
              (∑ j : Fin n, if j < i ∧ i ∈ Pset ∧ j ∈ Nset then k * (lam i * lam j) else 0))) =
            ∑ i ∈ Pset, ∑ j ∈ Nset, k * (lam i * lam j) := by
          rw [← Finset.sum_subset (Finset.subset_univ Pset)]
          · apply Finset.sum_congr rfl; intro i hi
            rw [← Finset.sum_add_distrib]
            rw [← Finset.sum_subset (Finset.subset_univ Nset)]
            · apply Finset.sum_congr rfl; intro j hj
              have hne : i ≠ j := fun heq => Finset.disjoint_left.mp hdisj hi (heq ▸ hj)
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · simp [hlt, hi, hj, not_lt.mpr (le_of_lt hlt)]
              · simp [hgt, hi, hj, not_lt.mpr (le_of_lt hgt)]
            · intro j _ hj; simp [hj]
          · intro i _ hi
            simp [hi]
        rw [hcomb]
        have hkpull : ∑ i ∈ Pset, ∑ j ∈ Nset, k * (lam i * lam j) =
            k * ∑ i ∈ Pset, ∑ j ∈ Nset, lam i * lam j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]
        rw [hkpull, hcross]
      linarith
    have hPbound := block_pair_sum_le Pset (by omega) lam
    have hNbound := block_pair_sum_le Nset (by omega) (fun i => -lam i)
    rw [ha_neg] at hNbound
    have hcn_nonneg : 0 ≤ pinchingConst n := by
      unfold pinchingConst
      have hn' : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      split_ifs
      · exact div_nonneg (by linarith) (by linarith)
      · exact div_nonneg (by nlinarith) (by nlinarith)
    have hck_nonneg : 0 ≤ pinchingConst n * k := mul_nonneg hcn_nonneg hk
    have hstep1 : (pinchingConst n * k) * (∑ i ∈ Pset, ∑ j ∈ Pset, if i < j then lam i * lam j else 0) +
        (pinchingConst n * k) * (∑ i ∈ Nset, ∑ j ∈ Nset, if i < j then (-lam i) * (-lam j) else 0) +
        k * (-(a ^ 2)) ≤
        k * a ^ 2 * (pinchingConst n * (1 - 1 / (2 * (Pset.card : ℝ)) - 1 / (2 * (Nset.card : ℝ))) - 1) := by
      have hmulP := mul_le_mul_of_nonneg_left hPbound hck_nonneg
      have hmulN := mul_le_mul_of_nonneg_left hNbound hck_nonneg
      have halg : (pinchingConst n * k) * ((a ^ 2 / 2) * (1 - 1 / (Pset.card : ℝ))) +
          (pinchingConst n * k) * ((a ^ 2 / 2) * (1 - 1 / (Nset.card : ℝ))) + k * (-(a ^ 2)) =
          k * a ^ 2 * (pinchingConst n * (1 - 1 / (2 * (Pset.card : ℝ)) - 1 / (2 * (Nset.card : ℝ))) - 1) := by
        ring
      linarith
    have hfac := pinching_factor_nonpos hn hp_pos hm_pos hpm_le
    have hka2 : 0 ≤ k * a ^ 2 := mul_nonneg hk (sq_nonneg a)
    have hfinal : k * a ^ 2 *
        (pinchingConst n * (1 - 1 / (2 * (Pset.card : ℝ)) - 1 / (2 * (Nset.card : ℝ))) - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hka2 hfac
    linarith

/-- **Theorem 6.2(2) (`theorem_firstorder_pinched`)**:
For `n ≥ 4`, if the linearized sectional curvature satisfies `0 ≤ k(y) ≤ κ_y ≤ C_n k(y)` on
all planes at `y`, and `u` is the harmonic extension of `f` (`∑_i λ_i(x) = 0`), then
`İ ≤ ∫_B q_{∇u(x)}(D² u(x)) dx ≤ 0`. -/
theorem theorem_firstorder_pinched {Ball : Type*} [MeasurableSpace Ball]
    {μB : Measure Ball} {n : ℕ} (hn : 4 ≤ n)
    {lam : Ball → Fin n → ℝ} (hharm : ∀ x, ∑ i : Fin n, lam x i = 0)
    {κ : Ball → Fin n → Fin n → ℝ} {k : Ball → ℝ} (hk : ∀ x, 0 ≤ k x)
    (hpinch : ∀ x (i j : Fin n), i < j → k x ≤ κ x i j ∧ κ x i j ≤ pinchingConst n * k x)
    {dotI : ℝ}
    (hfilling : dotI ≤ ∫ x, eigenCurvatureQuad (κ x) (lam x) ∂μB) :
    dotI ≤ 0 := by
  have hint_nonpos : ∫ x, eigenCurvatureQuad (κ x) (lam x) ∂μB ≤ 0 :=
    integral_nonpos (fun x =>
      pinched_traceless_quad_nonpos hn (lam x) (hharm x) (κ x) (k x) (hk x) (hpinch x))
  exact le_trans hfilling hint_nonpos

/-! ### 6. Non-vacuous compiled witness -/

/-- Non-vacuous witness for `FlatFillingBridge` (constant curvature `κ = 1`, `d = 3`,
`τ = 0`, `t_u = 1`, verifying Eq. (4) and Eq. (5)) and Theorem 6.2(2) at `n = 4, C_4 = 2`. -/
noncomputable def flatFillingWitness : FlatFillingBridge Unit Unit where
  d := 3
  hd := by omega
  μB := Measure.dirac ()
  σ := Measure.dirac ()
  dotI := -(3 / 2 : ℝ)
  bulkQuad := fun _ => 0
  hbulk_int := integrable_const 0
  a := -1
  τ := fun _ _ => 0
  t_u := fun _ => 1
  κ := fun _ _ _ => 1
  hκ_cont := fun _ _ => continuous_const
  hray_τ_int := fun _ => integrable_const _
  hray_tu_int := fun _ => integrable_const _
  hray_bdry_int := fun _ => integrable_const _
  hdotI_eq := by
    have hI : ∫ t in (-1 : ℝ)..0, (t - 0) * (1 : ℝ) = -(1 / 2 : ℝ) := by
      have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 0, HasDerivAt (fun t : ℝ => t ^ 2 / 2) ((x - 0) * 1) x := by
        intro x _
        convert (hasDerivAt_pow 2 x).div_const 2 using 1
        push_cast; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous (fun t : ℝ => (t - 0) * 1)).intervalIntegrable _ _)]
      norm_num
    simp only [integral_dirac, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hI]
    norm_num
  hstokes_eq := by
    have hI : ∫ t in (-1 : ℝ)..1, (t - 0) * (1 : ℝ) = 0 := by
      have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (fun t : ℝ => t ^ 2 / 2) ((x - 0) * 1) x := by
        intro x _
        convert (hasDerivAt_pow 2 x).div_const 2 using 1
        push_cast; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous (fun t : ℝ => (t - 0) * 1)).intervalIntegrable _ _)]
      norm_num
    simp only [integral_dirac, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hI, mul_zero]

theorem flat_filling_witness_satisfiable :
    flatFillingWitness.dotI ≤ ∫ x, flatFillingWitness.bulkQuad x ∂flatFillingWitness.μB :=
  (theorem_filling flatFillingWitness).2 (fun _ _ _ _ => by dsimp [flatFillingWitness]; norm_num)

theorem pinched_dim4_witness_nonpos :
    eigenCurvatureQuad (fun i j : Fin 4 => if i = j then 0 else (2 : ℝ))
      (![1, 1, -1, -1] : Fin 4 → ℝ) ≤ 0 := by
  apply pinched_traceless_quad_nonpos (n := 4) le_rfl
  · simp [Fin.sum_univ_four]
  · exact (by norm_num : (0 : ℝ) ≤ 1)
  · intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    simp [hne, pinchingConst_four]

end ConvexFronts
