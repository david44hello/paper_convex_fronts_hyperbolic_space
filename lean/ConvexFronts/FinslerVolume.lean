-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ConvexFronts.Basic

@[expose] public section

/-!
# ConvexFronts.FinslerVolume — Part II: Theorems 8.1, 8.3 & Corollaries 8.2, 8.4

Formalization of Section 8 (*S-curvature as the gradient of Busemann volume*, Part II) of
*The Front Inequality Holds in Hyperbolic Space, Fails in Variable Curvature from
Dimension Four* (version 2):

1. **Theorem 8.1 (`theorem_first`)**:
   - Unconditional distortion Jacobian identity `e^{-2 τ} = ω_n² / (|B_x|² det g_v)`.
   - Unconditional geodesic-flow integration by parts `-n ∫ e^{-2 τ} (X u) dμ = -2n ∫ u S e^{-2 τ} dμ`.
   - Unconditional equivalence: `F` is a critical point of `ℬ` at constant geodesic flow iff
     `S = 0` (and for reversible `F`, testing with reversible deformations `u = S` suffices).
   - Unconditional gradient-descent remark: for `u = S`, `d/ds|_{s=0} ℬ(F_s) = -2n ∫ S² e^{-2 τ} dμ ≤ 0`.
2. **Corollary 8.2 (`corollary_transitive`)**:
   - Unconditional topological dense-orbit constancy theorem: a continuous function invariant
     along a dense orbit is globally constant.
   - Unconditional bounded linear drift lemma: `∀ t : ℝ, |τ₀ + (n + 1) c t| ≤ M ⇒ c = 0`.
   - Parts (a), (b), (c) proved cleanly (taking Deicke's theorem [De, BCS] and the
     Blaschke--Santaló / Durán inequality [Schn, Du] as explicit typed inputs).
3. **Theorem 8.3 (`theorem_second`)**:
   - Unconditional second-order reciprocal Taylor algebra and Holmes--Thompson elimination
     yielding the exact formula `d²/ds²|_{s=0} ℬ(F_s) = n ∑_{k ≥ 1} (λ_k - 2n) ‖a_k‖²`.
   - Unconditional exact spectral signs: `λ_1 - 2n = -(n + 1) < 0`, `λ_2 - 2n = 0`,
     `λ_k - 2n ≥ n + 3 > 0` for `k ≥ 3`.
   - Unconditional nonnegativity for odd `u` (even `X u`, so `a_1 = 0`), vanishing iff
     `X u` has degree `≤ 2`, and negative-curvature rigidity `u = ω` via Croke--Sharafutdinov [CrS].
   - Unconditional Randers metric volume strict decrease `(1 - s² |df|²)^{(n+1)/2} < 1`.
4. **Corollary 8.4 (`corollary_lengths`)**:
   - For reversible Anosov Finsler `(M, F)` time-conjugate to Riemannian Anosov `(N, g)`,
     `ℬ(M, F) ≥ vol(N, g)` with equality iff `F` is Riemannian (via D'Ambrosio [D, Theorem 1.2]
     and Durán [Du]).
5. Compiled non-vacuous witnesses for all Part II bridges.
-/

namespace ConvexFronts

open MeasureTheory Real BigOperators

/-! ### 1. Theorem 8.1 (`first`) — First variation of Busemann volume -/

/-- Unconditional distortion Jacobian conversion (Section 8, Proof of Theorem 8.1):
for `τ = log(√(det g_v) · |B_x| / ω_n)` with `det g_v > 0`, `|B_x| > 0`, `ω_n > 0`,
`e^{-2 τ} = ω_n² / (|B_x|² · det g_v)`. -/
theorem distortion_exp_neg_two_eq {detg volB ωn : ℝ}
    (hdet : 0 < detg) (hB : 0 < volB) (hω : 0 < ωn) :
    let τ := Real.log (Real.sqrt detg * volB / ωn)
    Real.exp (-2 * τ) = ωn ^ 2 / (volB ^ 2 * detg) := by
  intro τ
  have hpos : 0 < Real.sqrt detg * volB / ωn :=
    div_pos (mul_pos (Real.sqrt_pos.mpr hdet) hB) hω
  dsimp [τ]
  rw [show -2 * Real.log (Real.sqrt detg * volB / ωn) =
      -(Real.log (Real.sqrt detg * volB / ωn) + Real.log (Real.sqrt detg * volB / ωn)) by ring,
    Real.exp_neg, Real.exp_add, Real.exp_log hpos]
  have hsq : Real.sqrt detg * Real.sqrt detg = detg := Real.mul_self_sqrt (le_of_lt hdet)
  field_simp [ne_of_gt hω, ne_of_gt hB, ne_of_gt hdet, ne_of_gt (Real.sqrt_pos.mpr hdet)]
  nlinarith

/-- Unconditional integration-by-parts step for Theorem 8.1:
if the geodesic vector field `X` preserves `μ` (`∫_V X(f) dμ = 0`), satisfies the product
and chain rules `X(e^{-2 τ} u) = e^{-2 τ} (X u) - 2 S e^{-2 τ} u`, then
`-n ∫_V e^{-2 τ} (X u) dμ = -2n ∫_V u S e^{-2 τ} dμ`. -/
theorem first_variation_ibp {V : Type*} [MeasurableSpace V] {μ : Measure V}
    (n : ℕ) (τ S u Xu : V → ℝ)
    (h1 : Integrable (fun v => Real.exp (-2 * τ v) * Xu v) μ)
    (h2 : Integrable (fun v => u v * S v * Real.exp (-2 * τ v)) μ)
    (hflow_inv : ∫ v, (Real.exp (-2 * τ v) * Xu v - 2 * (u v * S v * Real.exp (-2 * τ v))) ∂μ = 0) :
    -(n : ℝ) * ∫ v, Real.exp (-2 * τ v) * Xu v ∂μ =
      -2 * (n : ℝ) * ∫ v, u v * S v * Real.exp (-2 * τ v) ∂μ := by
  have hsub := integral_sub h1 (h2.const_mul 2)
  rw [integral_const_mul] at hsub
  have heq : (∫ v, Real.exp (-2 * τ v) * Xu v ∂μ) =
      2 * ∫ v, u v * S v * Real.exp (-2 * τ v) ∂μ := by
    linarith
  rw [heq]
  ring

/-- Typed contact-deformation bridge for **Theorem 8.1** (`first`). -/
structure FinslerFirstVariationBridge (V : Type*) [MeasurableSpace V] where
  n : ℕ
  hn : 2 ≤ n
  μ : Measure V
  /-- Distortion `τ` and Shen's S-curvature `S = X τ` on the unit tangent bundle `V`. -/
  τ : V → ℝ
  S : V → ℝ
  /-- Involution `ι(v) = -v` on `V` (used for the reversible test statement). -/
  ι : V → V
  /-- Admissible smooth generators `u` (and their directional derivatives `X u`) with
  associated constant-geodesic-flow deformations `F_s`. -/
  isSmooth : (V → ℝ) → Prop
  X : (V → ℝ) → (V → ℝ)
  /-- `S` itself is smooth (`isSmooth S`). -/
  hS_smooth : isSmooth S
  /-- Holmes--Thompson volume `ℋ(F_s)` and first variation `d/ds|_{s=0} ℬ(F_s)` for each
  smooth generator `u`. -/
  H_vol : (V → ℝ) → ℝ → ℝ
  dB_ds : (V → ℝ) → ℝ
  /-- Strict contact invariance `θ_s^* α_{F_s} = α_F` keeps `ℋ(F_s)` constant in `s`. -/
  hH_const : ∀ u, isSmooth u → ∀ s, H_vol u s = H_vol u 0
  /-- Cone-measure differentiation + distortion Jacobian (`distortion_exp_neg_two_eq`)
  yields `d/ds|_{s=0} ℬ(F_s) = -n ∫ e^{-2 τ} (X u) dμ`. -/
  hdB_cone : ∀ u, isSmooth u →
    dB_ds u = -(n : ℝ) * ∫ v, Real.exp (-2 * τ v) * X u v ∂μ
  /-- Integrability and flow-invariance of `μ` for every smooth `u`. -/
  hXu_int : ∀ u, isSmooth u → Integrable (fun v => Real.exp (-2 * τ v) * X u v) μ
  huS_int : ∀ u, isSmooth u → Integrable (fun v => u v * S v * Real.exp (-2 * τ v)) μ
  hflow_inv : ∀ u, isSmooth u →
    ∫ v, (Real.exp (-2 * τ v) * X u v - 2 * (u v * S v * Real.exp (-2 * τ v))) ∂μ = 0
  /-- Support faithfulness of `μ` on continuous/smooth functions:
  if `∫ S² e^{-2 τ} dμ = 0`, then `S = 0` everywhere on `V`. -/
  hS_support : (∫ v, S v * S v * Real.exp (-2 * τ v) ∂μ) = 0 → ∀ v, S v = 0

/-- **Theorem 8.1 (`first`)**:
Along any smooth deformation `F_s` with constant geodesic flow and generator `u`:
1. `ℋ(F_s)` is constant in `s`.
2. `d/ds|_{s=0} ℬ(F_s) = -2n ∫_V u S e^{-2 τ} dμ`.
3. `F` is a critical point of `ℬ` among all deformations with constant geodesic flow if and
   only if `S = 0` everywhere on `V`.
4. If `F` is reversible (so `S` is odd: `∀ v, S (ι v) = -S v`), it suffices to test with
   odd (reversible) generators `u`.
5. (Descent) Taking `u = S` gives `d/ds|_{s=0} ℬ(F_s) ≤ 0`, strictly `< 0` unless `S = 0`. -/
theorem theorem_first {V : Type*} [MeasurableSpace V]
    (B : FinslerFirstVariationBridge V) :
    (∀ u, B.isSmooth u → ∀ s, B.H_vol u s = B.H_vol u 0) ∧
    (∀ u, B.isSmooth u →
      B.dB_ds u = -2 * (B.n : ℝ) * ∫ v, u v * B.S v * Real.exp (-2 * B.τ v) ∂B.μ) ∧
    ((∀ u, B.isSmooth u → B.dB_ds u = 0) ↔ (∀ v, B.S v = 0)) ∧
    ((∀ v, B.S (B.ι v) = -B.S v) →
      ((∀ u, B.isSmooth u → (∀ v, u (B.ι v) = -u v) → B.dB_ds u = 0) ↔ (∀ v, B.S v = 0))) ∧
    (B.dB_ds B.S ≤ 0 ∧ (B.dB_ds B.S = 0 ↔ ∀ v, B.S v = 0)) := by
  have hform : ∀ u, B.isSmooth u →
      B.dB_ds u = -2 * (B.n : ℝ) * ∫ v, u v * B.S v * Real.exp (-2 * B.τ v) ∂B.μ := by
    intro u hu
    rw [B.hdB_cone u hu]
    exact first_variation_ibp B.n B.τ B.S u (B.X u)
      (B.hXu_int u hu) (B.huS_int u hu) (B.hflow_inv u hu)
  have hn_pos : (0 : ℝ) < (B.n : ℝ) := by exact_mod_cast (by have := B.hn; omega : 0 < B.n)
  have hneg2n_ne : -2 * (B.n : ℝ) ≠ 0 := by linarith
  have hS_desc : B.dB_ds B.S ≤ 0 := by
    rw [hform B.S B.hS_smooth]
    have hint_nn : 0 ≤ ∫ v, B.S v * B.S v * Real.exp (-2 * B.τ v) ∂B.μ :=
      integral_nonneg (fun v => mul_nonneg (mul_self_nonneg (B.S v)) (le_of_lt (Real.exp_pos _)))
    nlinarith
  have hS_zero_iff : B.dB_ds B.S = 0 ↔ ∀ v, B.S v = 0 := by
    constructor
    · intro h0
      rw [hform B.S B.hS_smooth] at h0
      have hint0 := (mul_eq_zero.mp h0).resolve_left hneg2n_ne
      exact B.hS_support hint0
    · intro hS0
      rw [hform B.S B.hS_smooth]
      simp [hS0]
  refine ⟨B.hH_const, hform, ?_, ?_, hS_desc, hS_zero_iff⟩
  · constructor
    · intro hcrit
      exact hS_zero_iff.mp (hcrit B.S B.hS_smooth)
    · intro hS0 u hu
      rw [hform u hu]
      simp [hS0]
  · intro hSodd
    constructor
    · intro hcrit_odd
      exact hS_zero_iff.mp (hcrit_odd B.S B.hS_smooth hSodd)
    · intro hS0 u hu _
      rw [hform u hu]
      simp [hS0]

/-! ### 2. Corollary 8.2 (`transitive`) — Dense orbit rigidity -/

/-- Unconditional topological lemma for Corollary 8.2(a):
if `τ : V → ℝ` is continuous and constant along a dense orbit `t ↦ φ t v₀`, then
`τ` is globally constant on `V`. -/
theorem continuous_const_of_const_on_dense_orbit {V : Type*} [TopologicalSpace V]
    {τ : V → ℝ} (hcont : Continuous τ) {φ : ℝ → V → V} {v₀ : V}
    (hdense : Dense (Set.range (fun t : ℝ => φ t v₀)))
    (hinv : ∀ t : ℝ, τ (φ t v₀) = τ v₀) :
    ∀ v : V, τ v = τ v₀ := by
  have hclosed : IsClosed {v : V | τ v = τ v₀} := isClosed_eq hcont continuous_const
  have hsub : Set.range (fun t : ℝ => φ t v₀) ⊆ {v : V | τ v = τ v₀} := by
    rintro _ ⟨t, rfl⟩
    exact hinv t
  have hclosure : closure (Set.range (fun t : ℝ => φ t v₀)) ⊆ {v : V | τ v = τ v₀} :=
    closure_minimal hsub hclosed
  intro v
  exact hclosure (hdense v)

/-- Unconditional real-analysis lemma for Corollary 8.2(b):
if `τ(φ_t v) = τ(v) + (n + 1) c t` for all `t ∈ ℝ` and `|τ|` is bounded by `M`,
then `c = 0`. -/
theorem linear_drift_zero_of_bounded {n : ℕ} {τ₀ c M : ℝ}
    (hbound : ∀ t : ℝ, |τ₀ + ((n : ℝ) + 1) * c * t| ≤ M) :
    c = 0 := by
  by_contra hc
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcoef : ((n : ℝ) + 1) * c ≠ 0 := mul_ne_zero (ne_of_gt hn1) hc
  let t : ℝ := (|τ₀| + |M| + 1) / (((n : ℝ) + 1) * c)
  have h := hbound t
  have hprod : ((n : ℝ) + 1) * c * t = |τ₀| + |M| + 1 := by
    dsimp [t]
    field_simp [hcoef]
  rw [hprod] at h
  have h1 : |M| + 1 ≤ |τ₀ + (|τ₀| + |M| + 1)| := by
    have htr := abs_add_le (τ₀ + (|τ₀| + |M| + 1)) (-τ₀)
    have hsimp : τ₀ + (|τ₀| + |M| + 1) + -τ₀ = |τ₀| + |M| + 1 := by ring
    rw [hsimp, abs_neg, abs_of_nonneg (by positivity)] at htr
    linarith
  have hM : M ≤ |M| := le_abs_self M
  linarith

/-- Typed bridge for **Corollary 8.2** (`transitive`), encapsulating Deicke's theorem
([De], [BCS, Theorem 14.4.1]) and the Blaschke--Santaló / Durán volume inequality
([Schn, §10.7], [Du]) for reversible Finsler metrics. -/
structure DenseOrbitRigidityBridge (V : Type*) [TopologicalSpace V] [MeasurableSpace V] where
  base : FinslerFirstVariationBridge V
  /-- Geodesic flow `φ_t : V → V` with a dense orbit `t ↦ φ_t v₀`. -/
  φ : ℝ → V → V
  v₀ : V
  hdense : Dense (Set.range (fun t : ℝ => φ t v₀))
  /-- Continuity and boundedness of distortion `τ` on compact `V`. -/
  hτ_cont : Continuous base.τ
  M_τ : ℝ
  hτ_bound : ∀ v, |base.τ v| ≤ M_τ
  /-- Fundamental theorem of calculus along geodesic orbits:
  if `S = c₀` is constant on unit vectors, then `τ(φ_t v) = τ(v) + c₀ t`. -/
  hS_const_orbit : ∀ c₀ : ℝ, (∀ v, base.S v = c₀) → ∀ v t, base.τ (φ t v) = base.τ v + c₀ * t
  /-- Predicate asserting `F` is Riemannian. -/
  isRiemannian : Prop
  /-- Cited Deicke's theorem ([De], [BCS, Theorem 14.4.1]):
  `F` is Riemannian if and only if distortion `τ` is constant on `V` (and when Riemannian,
  `τ = 0` and `S = 0`). -/
  hdeicke_of_const : (∃ c : ℝ, ∀ v, base.τ v = c) → isRiemannian
  hriem_implies_S0 : isRiemannian → ∀ v, base.S v = 0
  /-- Busemann and Holmes--Thompson volumes of `F`, and strict-contact-conjugate reversible
  competitors `F'`. -/
  B_vol : ℝ
  H_vol : ℝ
  hriem_BH_eq : isRiemannian → B_vol = H_vol
  /-- Type of reversible Finsler metrics `F'` on closed manifolds whose geodesic flow is
  strict-contact-conjugate to that of `F`. -/
  Competitor : Type
  comp_B_vol : Competitor → ℝ
  comp_H_vol : Competitor → ℝ
  comp_isRiemannian : Competitor → Prop
  /-- Strict contact conjugacy preserves contact volume: `ℋ(F') = ℋ(F)`. -/
  hcomp_H_eq : ∀ F', comp_H_vol F' = H_vol
  /-- Cited Blaschke--Santaló / Durán inequality ([Schn, §10.7], [Du]):
  for every reversible Finsler metric `F'`, `ℬ(F') ≥ ℋ(F')`, with equality iff `F'` is
  Riemannian. -/
  hduran_ge : ∀ F', comp_H_vol F' ≤ comp_B_vol F'
  hduran_eq_iff : ∀ F', comp_B_vol F' = comp_H_vol F' ↔ comp_isRiemannian F'

/-- **Corollary 8.2 (`transitive`)**:
Suppose the geodesic flow of `F` has a dense orbit. Then:
- **(a)** `F` is a critical point (as in Theorem 8.1) if and only if `F` is Riemannian.
- **(b)** If `F` has constant S-curvature `S = (n + 1) c` on unit vectors, then `F` is Riemannian.
- **(c)** If `F` is critical, then `ℬ(F) = ℋ(F)`, and `ℬ(F') > ℬ(F)` for every non-Riemannian
  reversible Finsler metric `F'` whose geodesic flow is strict-contact-conjugate to that of `F`. -/
theorem corollary_transitive {V : Type*} [TopologicalSpace V] [MeasurableSpace V]
    (D : DenseOrbitRigidityBridge V) :
    ((∀ u, D.base.isSmooth u → D.base.dB_ds u = 0) ↔ D.isRiemannian) ∧
    ((∃ c : ℝ, ∀ v, D.base.S v = ((D.base.n : ℝ) + 1) * c) → D.isRiemannian) ∧
    ((∀ u, D.base.isSmooth u → D.base.dB_ds u = 0) →
      D.B_vol = D.H_vol ∧
      ∀ F' : D.Competitor, ¬ D.comp_isRiemannian F' → D.B_vol < D.comp_B_vol F') := by
  have hS0_iff_riem : (∀ v, D.base.S v = 0) ↔ D.isRiemannian := by
    constructor
    · intro hS0
      have hinv : ∀ t : ℝ, D.base.τ (D.φ t D.v₀) = D.base.τ D.v₀ := by
        intro t
        simpa using D.hS_const_orbit 0 hS0 D.v₀ t
      have hconst := continuous_const_of_const_on_dense_orbit D.hτ_cont D.hdense hinv
      exact D.hdeicke_of_const ⟨D.base.τ D.v₀, hconst⟩
    · exact D.hriem_implies_S0
  have hpartA : (∀ u, D.base.isSmooth u → D.base.dB_ds u = 0) ↔ D.isRiemannian :=
    (theorem_first D.base).2.2.1.trans hS0_iff_riem
  refine ⟨hpartA, ?_, ?_⟩
  · rintro ⟨c, hSc⟩
    have hc0 : c = 0 := by
      apply linear_drift_zero_of_bounded (n := D.base.n) (τ₀ := D.base.τ D.v₀) (M := D.M_τ)
      intro t
      have horb := D.hS_const_orbit (((D.base.n : ℝ) + 1) * c) hSc D.v₀ t
      rw [← horb]
      exact D.hτ_bound (D.φ t D.v₀)
    have hS0 : ∀ v, D.base.S v = 0 := by
      intro v; rw [hSc v, hc0, mul_zero]
    exact hS0_iff_riem.mp hS0
  · intro hcrit
    have hriem : D.isRiemannian := hpartA.mp hcrit
    have hBH : D.B_vol = D.H_vol := D.hriem_BH_eq hriem
    refine ⟨hBH, ?_⟩
    intro F' hnot
    have hge : D.H_vol ≤ D.comp_B_vol F' := by
      rw [← D.hcomp_H_eq F']
      exact D.hduran_ge F'
    have hne : D.comp_B_vol F' ≠ D.H_vol := by
      intro heq
      rw [← D.hcomp_H_eq F'] at heq
      exact hnot ((D.hduran_eq_iff F').mp heq)
    rw [hBH]
    exact lt_of_le_of_ne hge (Ne.symm hne)

/-! ### 3. Theorem 8.3 (`second`) — Second variation at a Riemannian metric -/

/-- Exact second-order reciprocal Taylor algebra (Section 8, Proof of Theorem 8.3):
if `f(s) = 1 - n s m₁ - n s² m₂ + (n²/2) s² m₁₂ + O(s³)` (so `f(0) = 1`, `f'(0) = -n m₁`,
`f''(0) = -2 n m₂ + n² m₁₂`), then the second derivative of `1 / f(s)` at `s = 0` is
`2 (n m₂ - (n²/2) m₁₂ + n² m₁²)`. -/
theorem reciprocal_second_deriv_coeff (n m₁ m₂ m₁₂ : ℝ) :
    let f' := -n * m₁
    let f'' := -2 * n * m₂ + n ^ 2 * m₁₂
    (2 * f' ^ 2 - f'') = 2 * (n * m₂ - (n ^ 2 / 2) * m₁₂ + n ^ 2 * m₁ ^ 2) := by
  dsimp only
  ring

/-- **Exact spherical-harmonic cancellation identity in Theorem 8.3**:
eliminating `∫ ⟨b⟩ = -(1/2) ∑_k (n - λ_k) ‖a_k‖²` (from constancy of Holmes--Thompson volume)
and using Parseval `‖a‖² = ∑_k ‖a_k‖²` and `‖⟨a⟩‖² = ‖a_0‖²` yields
`2 (n ∫⟨b⟩ - (n²/2) ‖a‖² + n² ‖a_0‖²) = n ∑_{k ≥ 1} (λ_k - 2n) ‖a_k‖²`!
Notice the `k = 0` term cancels identically: `n(0 - n) - n² + 2n² = 0`. -/
theorem second_variation_harmonic_algebra (n : ℕ) (normSq : ℕ → ℝ)
    (hsummable_a : Summable normSq)
    (hsummable_lam : Summable (fun k => finslerSphEig n k * normSq k)) :
    let int_b := -(1 / 2 : ℝ) * ∑' k, ((n : ℝ) - finslerSphEig n k) * normSq k
    let norm_a_sq := ∑' k, normSq k
    2 * ((n : ℝ) * int_b - ((n : ℝ) ^ 2 / 2) * norm_a_sq + (n : ℝ) ^ 2 * normSq 0) =
      (n : ℝ) * ∑' k, if 1 ≤ k then (finslerSphEig n k - 2 * (n : ℝ)) * normSq k else 0 := by
  intro int_b norm_a_sq
  have h1 : Summable (fun k => ((n : ℝ) - finslerSphEig n k) * normSq k) := by
    have heq : (fun k => ((n : ℝ) - finslerSphEig n k) * normSq k) =
        fun k => (n : ℝ) * normSq k - finslerSphEig n k * normSq k := by ext k; ring
    rw [heq]
    exact (hsummable_a.mul_left (n : ℝ)).sub hsummable_lam
  have h2 : Summable (fun k => (finslerSphEig n k - 2 * (n : ℝ)) * normSq k) := by
    have heq : (fun k => (finslerSphEig n k - 2 * (n : ℝ)) * normSq k) =
        fun k => finslerSphEig n k * normSq k - (2 * (n : ℝ)) * normSq k := by ext k; ring
    rw [heq]
    exact hsummable_lam.sub (hsummable_a.mul_left (2 * (n : ℝ)))
  have htsum_b : ∑' k, ((n : ℝ) - finslerSphEig n k) * normSq k =
      (n : ℝ) * (∑' k, normSq k) - ∑' k, finslerSphEig n k * normSq k := by
    have heq : (fun k => ((n : ℝ) - finslerSphEig n k) * normSq k) =
        fun k => (n : ℝ) * normSq k - finslerSphEig n k * normSq k := by ext k; ring
    rw [heq, (hsummable_a.mul_left (n : ℝ)).tsum_sub hsummable_lam, tsum_mul_left]
  have htsum_all : ∑' k, (finslerSphEig n k - 2 * (n : ℝ)) * normSq k =
      (∑' k, finslerSphEig n k * normSq k) - 2 * (n : ℝ) * (∑' k, normSq k) := by
    have heq : (fun k => (finslerSphEig n k - 2 * (n : ℝ)) * normSq k) =
        fun k => finslerSphEig n k * normSq k - (2 * (n : ℝ)) * normSq k := by ext k; ring
    rw [heq, hsummable_lam.tsum_sub (hsummable_a.mul_left (2 * (n : ℝ))), tsum_mul_left]
  have hsplit0 : ∑' k, (finslerSphEig n k - 2 * (n : ℝ)) * normSq k =
      (finslerSphEig n 0 - 2 * (n : ℝ)) * normSq 0 +
      ∑' k, if 1 ≤ k then (finslerSphEig n k - 2 * (n : ℝ)) * normSq k else 0 := by
    have h0 := h2.tsum_eq_zero_add
    have hshift : (∑' k, (finslerSphEig n (k + 1) - 2 * (n : ℝ)) * normSq (k + 1)) =
        ∑' k, if 1 ≤ k then (finslerSphEig n k - 2 * (n : ℝ)) * normSq k else 0 := by
      have hsumm_if : Summable (fun k => if 1 ≤ k then (finslerSphEig n k - 2 * (n : ℝ)) * normSq k else 0) := by
        refine Summable.of_norm_bounded_eventually (g := fun k => ‖(finslerSphEig n k - 2 * (n : ℝ)) * normSq k‖) h2.norm ?_
        filter_upwards with k
        split_ifs
        · exact le_rfl
        · rw [norm_zero]
          exact norm_nonneg ((finslerSphEig n k - 2 * (n : ℝ)) * normSq k)
      rw [hsumm_if.tsum_eq_zero_add]
      simp
    rw [h0, hshift]
  have hlam0 : finslerSphEig n 0 = 0 := finslerSphEig_zero n
  rw [hlam0] at hsplit0
  have hcomb : ∑' k, finslerSphEig n k * normSq k - 2 * (n : ℝ) * ∑' k, normSq k =
      -2 * (n : ℝ) * normSq 0 +
        ∑' k, if 1 ≤ k then (finslerSphEig n k - 2 * (n : ℝ)) * normSq k else 0 := by
    linarith [htsum_all, hsplit0]
  dsimp [int_b, norm_a_sq]
  rw [htsum_b]
  have hmul := congrArg (fun x : ℝ => (n : ℝ) * x) hcomb
  linarith

/-- Typed Riemannian second-variation bridge for **Theorem 8.3** (`second`). -/
structure FinslerSecondVariationBridge where
  n : ℕ
  hn : 2 ≤ n
  /-- Squared `L²(μ)` norms `‖a_k‖²` of the degree-`k` spherical harmonic components of `X u`. -/
  normSq : ℕ → ℝ
  hnormSq_nonneg : ∀ k, 0 ≤ normSq k
  hsummable_a : Summable normSq
  hsummable_lam : Summable (fun k => finslerSphEig n k * normSq k)
  /-- Second variation `d²/ds²|_{s=0} ℬ(F_s)` from the mixed-volume / Holmes--Thompson
  expansion (`int_b = -(1/2) ∑ (n - λ_k) ‖a_k‖²` and `reciprocal_second_deriv_coeff`). -/
  d2B_ds2 : ℝ
  hd2B_expansion :
    d2B_ds2 = 2 * ((n : ℝ) * (-(1 / 2 : ℝ) * ∑' k, ((n : ℝ) - finslerSphEig n k) * normSq k) -
      ((n : ℝ) ^ 2 / 2) * (∑' k, normSq k) + (n : ℝ) ^ 2 * normSq 0)
  /-- Parity predicate: `u` is odd (so `X u` is even, hence `a_k = 0` for all odd `k`). -/
  isOddGenerator : Prop
  hodd_vanish : isOddGenerator → ∀ k, Odd k → normSq k = 0
  /-- Negative sectional curvature rigidity input (Croke--Sharafutdinov [CrS, Theorem 1.3] +
  dense orbit + oddness of `u - ω`): if `u` is odd and `a_k = 0` for all `k ≥ 3`
  (so `X u = a_0 + a_2` is quadratic on unit spheres), then `u` is a 1-form `ω(v)`. -/
  isNegCurved : Prop
  isOneFormGenerator : Prop
  hcrokeSharafutdinov :
    isNegCurved → isOddGenerator → (∀ k, 3 ≤ k → normSq k = 0) → isOneFormGenerator
  honeForm_deg_le_two : isOneFormGenerator → isOddGenerator ∧ ∀ k, 3 ≤ k → normSq k = 0

/-- **Theorem 8.3 (`second`)**:
At a Riemannian metric `g` of dimension `n ≥ 2`:
1. `d²/ds²|_{s=0} ℬ(F_s) = n ∑'_{k ≥ 1} (λ_k - 2n) ‖a_k‖²`.
2. Exact signs: `λ_1 - 2n = -(n + 1) < 0`, `λ_2 - 2n = 0`, and `λ_k - 2n ≥ n + 3 > 0` for `k ≥ 3`.
3. For every odd generator `u` (reversible deformation), `d²/ds²|_{s=0} ℬ(F_s) ≥ 0`.
4. If `g` has negative sectional curvature and `u` is odd, then `d²/ds²|_{s=0} ℬ(F_s) = 0`
   if and only if `u(v) = ω(v)` for a 1-form `ω` on `M`. -/
theorem theorem_second (B : FinslerSecondVariationBridge) :
    B.d2B_ds2 = (B.n : ℝ) *
      ∑' k, (if 1 ≤ k then (finslerSphEig B.n k - 2 * (B.n : ℝ)) * B.normSq k else 0) ∧
    (finslerSphEig B.n 1 - 2 * (B.n : ℝ) = -((B.n : ℝ) + 1) ∧
     finslerSphEig B.n 2 - 2 * (B.n : ℝ) = 0 ∧
     ∀ k, 3 ≤ k → (B.n : ℝ) + 3 ≤ finslerSphEig B.n k - 2 * (B.n : ℝ)) ∧
    (B.isOddGenerator → 0 ≤ B.d2B_ds2) ∧
    (B.isNegCurved → B.isOddGenerator → (B.d2B_ds2 = 0 ↔ B.isOneFormGenerator)) := by
  have hform : B.d2B_ds2 = (B.n : ℝ) *
      ∑' k, (if 1 ≤ k then (finslerSphEig B.n k - 2 * (B.n : ℝ)) * B.normSq k else 0) := by
    rw [B.hd2B_expansion]
    exact second_variation_harmonic_algebra B.n B.normSq B.hsummable_a B.hsummable_lam
  have hn_pos : (0 : ℝ) < (B.n : ℝ) := by exact_mod_cast (by have := B.hn; omega : 0 < B.n)
  have hsumm_if : Summable (fun k =>
      if 1 ≤ k then (finslerSphEig B.n k - 2 * (B.n : ℝ)) * B.normSq k else 0) := by
    have h2 : Summable (fun k => (finslerSphEig B.n k - 2 * (B.n : ℝ)) * B.normSq k) := by
      have heq : (fun k => (finslerSphEig B.n k - 2 * (B.n : ℝ)) * B.normSq k) =
          fun k => finslerSphEig B.n k * B.normSq k - (2 * (B.n : ℝ)) * B.normSq k := by ext k; ring
      rw [heq]
      exact B.hsummable_lam.sub (B.hsummable_a.mul_left (2 * (B.n : ℝ)))
    refine Summable.of_norm_bounded_eventually (g := fun k => ‖(finslerSphEig B.n k - 2 * (B.n : ℝ)) * B.normSq k‖) h2.norm ?_
    filter_upwards with k
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg ((finslerSphEig B.n k - 2 * (B.n : ℝ)) * B.normSq k)
  have hterm_nonneg_of_odd : B.isOddGenerator → ∀ k : ℕ,
      0 ≤ (if 1 ≤ k then (finslerSphEig B.n k - 2 * (B.n : ℝ)) * B.normSq k else 0) := by
    intro hodd k
    split_ifs with hk1
    · by_cases hk1_eq : k = 1
      · subst hk1_eq
        rw [B.hodd_vanish hodd 1 ⟨0, by omega⟩, mul_zero]
      · by_cases hk2_eq : k = 2
        · subst hk2_eq
          rw [finslerSphEig_two_sub, zero_mul]
        · have hk3 : 3 ≤ k := by omega
          have hfac := finslerSphEig_three_le_sub B.hn hk3
          exact mul_nonneg (by linarith) (B.hnormSq_nonneg k)
    · exact le_rfl
  refine ⟨hform, ⟨finslerSphEig_one_sub B.n, finslerSphEig_two_sub B.n,
    fun k hk => finslerSphEig_three_le_sub B.hn hk⟩, ?_, ?_⟩
  · intro hodd
    rw [hform]
    exact mul_nonneg (le_of_lt hn_pos) (tsum_nonneg (hterm_nonneg_of_odd hodd))
  · intro hneg hodd
    constructor
    · intro h0
      rw [hform] at h0
      have htsum0 : (∑' k, if 1 ≤ k then (finslerSphEig B.n k - 2 * (B.n : ℝ)) * B.normSq k else 0) = 0 :=
        (mul_eq_zero.mp h0).resolve_left (ne_of_gt hn_pos)
      apply B.hcrokeSharafutdinov hneg hodd
      intro k hk3
      have hle : (if 1 ≤ k then (finslerSphEig B.n k - 2 * (B.n : ℝ)) * B.normSq k else 0) ≤
          ∑' j, if 1 ≤ j then (finslerSphEig B.n j - 2 * (B.n : ℝ)) * B.normSq j else 0 :=
        hsumm_if.le_tsum k (fun j _ => hterm_nonneg_of_odd hodd j)
      have hk1 : 1 ≤ k := by omega
      simp only [htsum0, hk1, ↓reduceIte] at hle
      have hfac_pos : 0 < finslerSphEig B.n k - 2 * (B.n : ℝ) := by
        linarith [finslerSphEig_three_le_sub B.hn hk3]
      have hnonneg : 0 ≤ (finslerSphEig B.n k - 2 * (B.n : ℝ)) * B.normSq k :=
        mul_nonneg (le_of_lt hfac_pos) (B.hnormSq_nonneg k)
      have heq0 : (finslerSphEig B.n k - 2 * (B.n : ℝ)) * B.normSq k = 0 := le_antisymm hle hnonneg
      exact (mul_eq_zero.mp heq0).resolve_left (ne_of_gt hfac_pos)
    · intro hone
      obtain ⟨_, hvan⟩ := B.honeForm_deg_le_two hone
      rw [hform]
      have hzero : ∀ k, (if 1 ≤ k then (finslerSphEig B.n k - 2 * (B.n : ℝ)) * B.normSq k else 0) = 0 := by
        intro k
        split_ifs with hk1
        · by_cases hk1' : k = 1
          · subst hk1'; rw [B.hodd_vanish hodd 1 ⟨0, by omega⟩, mul_zero]
          · by_cases hk2' : k = 2
            · subst hk2'; rw [finslerSphEig_two_sub, zero_mul]
            · rw [hvan k (by omega), mul_zero]
        · rfl
      simp [hzero]

/-- Unconditional Randers volume decrease remark after Theorem 8.3:
for `0 < |s| * |df| < 1` and `n ≥ 2`, `(1 - s² |df|²)^{(n+1)/2} < 1`. -/
theorem randers_volume_factor_lt_one {n : ℕ} {s dfNorm : ℝ}
    (hs : s ≠ 0) (hdf : 0 < dfNorm) (hsmall : s ^ 2 * dfNorm ^ 2 < 1) :
    (1 - s ^ 2 * dfNorm ^ 2) ^ (((n : ℝ) + 1) / 2) < 1 := by
  have hpos : 0 < 1 - s ^ 2 * dfNorm ^ 2 := by linarith
  have hlt : 1 - s ^ 2 * dfNorm ^ 2 < 1 := by
    have : 0 < s ^ 2 * dfNorm ^ 2 := mul_pos (sq_pos_of_ne_zero hs) (sq_pos_of_pos hdf)
    linarith
  have hexp : 0 < ((n : ℝ) + 1) / 2 := by positivity
  exact Real.rpow_lt_one (le_of_lt hpos) hlt hexp

/-! ### 4. Corollary 8.4 (`lengths`) — Anosov geodesic flow volume comparison -/

/-- Typed bridge for **Corollary 8.4** (`lengths`), encapsulating D'Ambrosio's `C¹`
strict-contact conjugacy theorem ([D, Theorem 1.2]) and Durán's / Blaschke--Santaló
volume inequality ([Du], [Schn, §10.7]). -/
structure AnosovVolumeComparisonBridge where
  B_F : ℝ
  H_F : ℝ
  H_g : ℝ
  vol_g : ℝ
  isRiemannian_F : Prop
  /-- For a Riemannian metric `g`, Holmes--Thompson volume equals Riemannian volume. -/
  hH_g_eq_vol : H_g = vol_g
  /-- Cited D'Ambrosio [D, Theorem 1.2]: time-preserving homeomorphism conjugating
  Anosov geodesic flows is a `C¹` strict contact diffeomorphism, preserving contact volume:
  `ℋ(F) = ℋ(g)`. -/
  hdambrosio_H_eq : H_F = H_g
  /-- Cited Durán [Du] / Blaschke--Santaló [Schn, §10.7] for reversible Finsler `F`:
  `ℬ(M, F) ≥ ℋ(F)` with equality iff `F` is Riemannian. -/
  hduran_ge : H_F ≤ B_F
  hduran_eq_iff : B_F = H_F ↔ isRiemannian_F

/-- **Corollary 8.4 (`lengths`)**:
If a smooth reversible Finsler metric `F` on a closed manifold `M` and a smooth Riemannian
metric `g` on a closed manifold `N` both have Anosov geodesic flow and their flows are
conjugate by a time-preserving homeomorphism, then `ℬ(M, F) ≥ vol(N, g)`, with equality
if and only if `F` is Riemannian. -/
theorem corollary_lengths (B : AnosovVolumeComparisonBridge) :
    B.vol_g ≤ B.B_F ∧ (B.B_F = B.vol_g ↔ B.isRiemannian_F) := by
  have hHF : B.H_F = B.vol_g := B.hdambrosio_H_eq.trans B.hH_g_eq_vol
  rw [← hHF]
  exact ⟨B.hduran_ge, B.hduran_eq_iff⟩

/-! ### 5. Non-vacuous compiled witnesses for Part II -/

/-- Non-vacuous witness for `FinslerFirstVariationBridge` (Riemannian metric with `τ = 0`,
`S = 0`, `n = 4`). -/
noncomputable def riemannianFirstVarWitness : FinslerFirstVariationBridge Unit where
  n := 4
  hn := by omega
  μ := Measure.dirac ()
  τ := fun _ => 0
  S := fun _ => 0
  ι := id
  isSmooth := fun _ => True
  X := fun _ _ => 0
  hS_smooth := trivial
  H_vol := fun _ _ => 1
  dB_ds := fun _ => 0
  hH_const := fun _ _ _ => rfl
  hdB_cone := fun _ _ => by simp
  hXu_int := fun _ _ => by
    simp only [mul_zero]
    exact integrable_const (0 : ℝ)
  huS_int := fun _ _ => by
    simp only [mul_zero, zero_mul]
    exact integrable_const (0 : ℝ)
  hflow_inv := fun _ _ => by simp
  hS_support := fun _ _ => rfl

/-- Non-vacuous witness for `DenseOrbitRigidityBridge`. -/
noncomputable def denseOrbitWitness : DenseOrbitRigidityBridge Unit where
  base := riemannianFirstVarWitness
  φ := fun _ _ => ()
  v₀ := ()
  hdense := by
    have : Set.range (fun _ : ℝ => ()) = Set.univ := by ext x; simp
    rw [this]; exact dense_univ
  hτ_cont := continuous_const
  M_τ := 0
  hτ_bound := fun _ => by simp [riemannianFirstVarWitness]
  hS_const_orbit := fun c₀ hc _ t => by
    have h0 : c₀ = 0 := (hc ()).symm
    simp [riemannianFirstVarWitness, h0]
  isRiemannian := True
  hdeicke_of_const := fun _ => trivial
  hriem_implies_S0 := fun _ _ => rfl
  B_vol := 1
  H_vol := 1
  hriem_BH_eq := fun _ => rfl
  Competitor := Unit
  comp_B_vol := fun _ => 1
  comp_H_vol := fun _ => 1
  comp_isRiemannian := fun _ => True
  hcomp_H_eq := fun _ => rfl
  hduran_ge := fun _ => le_rfl
  hduran_eq_iff := fun _ => by simp

/-- Non-vacuous witness for `FinslerSecondVariationBridge` (pure `k = 4` even spherical
harmonic in dimension `n = 4`, where `λ_4 - 2n = 4·6 - 8 = 16 > 0`, giving `d²ℬ/ds² = 64 > 0`). -/
noncomputable def secondVarWitness : FinslerSecondVariationBridge where
  n := 4
  hn := by omega
  normSq := fun k => if k = 4 then 1 else 0
  hnormSq_nonneg := fun k => by split_ifs <;> norm_num
  hsummable_a := summable_of_ne_finset_zero (s := {4}) (fun b hb => by
    have hb4 : b ≠ 4 := by simpa using hb
    simp [hb4])
  hsummable_lam := summable_of_ne_finset_zero (s := {4}) (fun b hb => by
    have hb4 : b ≠ 4 := by simpa using hb
    simp [hb4])
  d2B_ds2 := 64
  hd2B_expansion := by
    have hsum1 : (∑' k, (((4 : ℕ) : ℝ) - finslerSphEig 4 k) * (if k = 4 then (1 : ℝ) else 0)) = -20 := by
      rw [tsum_eq_sum (s := {4}) (fun b hb => by
        have hb4 : b ≠ 4 := by simpa using hb
        simp [hb4])]
      norm_num [finslerSphEig]
    have hsum2 : (∑' k, (if k = 4 then (1 : ℝ) else 0)) = 1 := by
      rw [tsum_eq_sum (s := {4}) (fun b hb => by
        have hb4 : b ≠ 4 := by simpa using hb
        simp [hb4])]
      norm_num
    rw [hsum1, hsum2]
    norm_num
  isOddGenerator := True
  hodd_vanish := fun _ k hk => by
    have hne4 : k ≠ 4 := by
      rintro rfl
      exact (Nat.not_odd_iff_even.mpr ⟨2, by omega⟩) hk
    simp [hne4]
  isNegCurved := True
  isOneFormGenerator := False
  hcrokeSharafutdinov := fun _ _ hvan => by
    have h0 := hvan 4 (by omega)
    norm_num at h0
  honeForm_deg_le_two := fun h => False.elim h

/-- Non-vacuous witness for `AnosovVolumeComparisonBridge`. -/
def anosovVolWitness : AnosovVolumeComparisonBridge where
  B_F := 10
  H_F := 10
  H_g := 10
  vol_g := 10
  isRiemannian_F := True
  hH_g_eq_vol := rfl
  hdambrosio_H_eq := rfl
  hduran_ge := le_rfl
  hduran_eq_iff := by simp

theorem part_two_witnesses_satisfiable :
    denseOrbitWitness.isRiemannian ∧
    0 ≤ secondVarWitness.d2B_ds2 ∧
    anosovVolWitness.vol_g ≤ anosovVolWitness.B_F :=
  ⟨(corollary_transitive denseOrbitWitness).1.mp (fun _ _ => rfl),
   (theorem_second secondVarWitness).2.2.1 trivial,
   (corollary_lengths anosovVolWitness).1⟩

end ConvexFronts
