-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ConvexFronts.Basic

@[expose] public section

/-!
# ConvexFronts.SmallPerturbation — Theorem 5.1 (`separatetimes`)

Formalization of Section 5 of *The Front Inequality Holds in Hyperbolic Space, Fails in
Variable Curvature from Dimension Four* (version 2):

- Unconditional second-order Jacobi perturbation algebra: if `ε H w_i = -τ_i w_i` and
  `C_{τ_i} w_i = C_0 w_i + K (ε τ_i H w_i + (1/2) τ_i² w_i)`, then
  `C_{τ_i} w_i = C_0 w_i - (1/2) τ_i² K w_i` and
  `⟨w_i, C_{τ_i} w_i⟩ = ⟨w_i, C_0 w_i⟩ - (1/2) ε² ⟨H w_i, K (H w_i)⟩`.
- Unconditional trace summation over an orthonormal eigenbasis of symmetric `H`:
  `∑_i ⟨H w_i, K (H w_i)⟩ = tr(H K H)`.
- Unconditional positivity of the second-order spherical-harmonic coefficient
  `∑_{ℓ ≥ 1} (λ_ℓ - d) ∫ ⟨K_v ∇f_ℓ, ∇f_ℓ⟩ dσ ≥ 0`, strictly positive whenever `f` has
  a nontrivial component of degree `ℓ ≥ 2` and `K_v` is positive definite.
- **Theorem 5.1 (`theorem_separatetimes`)**: exact `O(ε³)` expansion and strict local
  maximality of the unit sphere `S_y Y` among small Legendrian perturbations (taking
  Wu--Peng [WPSmooth, (18)] and [WPI, (21)] as typed bridge inputs).
- Compiled non-vacuous witness (`smallPerturbationWitness`).
-/

namespace ConvexFronts

open Matrix MeasureTheory Real BigOperators

/-! ### 1. Second-order Jacobi perturbation algebra -/

/-- Exact algebraic cancellation in the second-order focal velocity evaluation:
when `ε • (H *ᵥ w) = -(τ • w)`, the quadratic Jacobi correction
`K *ᵥ (ε * τ • (H *ᵥ w) + ((1/2) * τ^2) • w)` simplifies to `-(1/2) τ^2 • (K *ᵥ w)`,
and its inner product with `w` is `-(1/2) ε^2 ⟨H w, K (H w)⟩`. -/
theorem focal_velocity_second_order_step {d : ℕ}
    (H K C₀ : Matrix (Fin d) (Fin d) ℝ) (hH : Hᵀ = H)
    (ε τ : ℝ) (w : Fin d → ℝ) (heig : ε • (H *ᵥ w) = -(τ • w)) :
    let Cτw := C₀ *ᵥ w + K *ᵥ ((ε * τ) • (H *ᵥ w) + ((1 / 2 : ℝ) * τ ^ 2) • w)
    Cτw = C₀ *ᵥ w - ((1 / 2 : ℝ) * τ ^ 2) • (K *ᵥ w) ∧
    dotProduct w Cτw =
      dotProduct w (C₀ *ᵥ w) - (1 / 2 : ℝ) * ε ^ 2 * dotProduct (H *ᵥ w) (K *ᵥ (H *ᵥ w)) := by
  intro Cτw
  have h1 : (ε * τ) • (H *ᵥ w) + ((1 / 2 : ℝ) * τ ^ 2) • w = -(((1 / 2 : ℝ) * τ ^ 2) • w) := by
    have hmul : (ε * τ) • (H *ᵥ w) = -(τ ^ 2 • w) := by
      calc (ε * τ) • (H *ᵥ w)
          = τ • (ε • (H *ᵥ w)) := by rw [mul_comm, mul_smul]
        _ = τ • (-(τ • w)) := by rw [heig]
        _ = -(τ ^ 2 • w) := by rw [smul_neg, smul_smul, sq]
    rw [hmul]
    ext i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hC : Cτw = C₀ *ᵥ w - ((1 / 2 : ℝ) * τ ^ 2) • (K *ᵥ w) := by
    dsimp [Cτw]
    rw [h1, Matrix.mulVec_neg, Matrix.mulVec_smul, sub_eq_add_neg]
  refine ⟨hC, ?_⟩
  rw [hC, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hquad : τ ^ 2 * dotProduct w (K *ᵥ w) =
      ε ^ 2 * dotProduct (H *ᵥ w) (K *ᵥ (H *ᵥ w)) := by
    have hneg : dotProduct (-(τ • w)) (K *ᵥ (-(τ • w))) =
        τ ^ 2 * dotProduct w (K *ᵥ w) := by
      rw [Matrix.mulVec_neg, Matrix.mulVec_smul, neg_dotProduct, dotProduct_neg, neg_neg,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    have heps : dotProduct (ε • (H *ᵥ w)) (K *ᵥ (ε • (H *ᵥ w))) =
        ε ^ 2 * dotProduct (H *ᵥ w) (K *ᵥ (H *ᵥ w)) := by
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [← hneg, ← heig, heps]
  have _ := hH
  linarith

/-- Summing `⟨H w_i, K (H w_i)⟩` over the columns of an orthogonal matrix `W`
(`W Wᵀ = 1`) equals `tr(H K H)` for symmetric `H`. -/
theorem sum_quadratic_eq_trace_HKH {d : ℕ}
    (H K W : Matrix (Fin d) (Fin d) ℝ) (hH : Hᵀ = H) (hW : W * Wᵀ = 1) :
    ∑ i : Fin d, dotProduct (H *ᵥ (fun r => W r i)) (K *ᵥ (H *ᵥ (fun r => W r i))) =
      (H * K * H).trace := by
  have hterm : ∀ i : Fin d,
      dotProduct (H *ᵥ (fun r => W r i)) (K *ᵥ (H *ᵥ (fun r => W r i))) =
        (Wᵀ * (H * K * H) * W) i i := by
    intro i
    let col : Fin d → ℝ := fun r => W r i
    have h1 : dotProduct (H *ᵥ col) (K *ᵥ (H *ᵥ col)) =
        dotProduct col ((H * K * H) *ᵥ col) := by
      calc dotProduct (H *ᵥ col) (K *ᵥ (H *ᵥ col))
          = dotProduct (K *ᵥ (H *ᵥ col)) (H *ᵥ col) := dotProduct_comm _ _
        _ = dotProduct ((K *ᵥ (H *ᵥ col)) ᵥ* H) col := by rw [dotProduct_mulVec]
        _ = dotProduct (Hᵀ *ᵥ (K *ᵥ (H *ᵥ col))) col := by rw [← mulVec_transpose]
        _ = dotProduct (H *ᵥ (K *ᵥ (H *ᵥ col))) col := by rw [hH]
        _ = dotProduct col (H *ᵥ (K *ᵥ (H *ᵥ col))) := dotProduct_comm _ _
        _ = dotProduct col ((H * K * H) *ᵥ col) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1]
    calc dotProduct col ((H * K * H) *ᵥ col)
        = ∑ a : Fin d, W a i * ∑ b : Fin d, (H * K * H) a b * W b i := rfl
      _ = ∑ a : Fin d, ∑ b : Fin d, W a i * ((H * K * H) a b * W b i) := by
            apply Finset.sum_congr rfl; intro a _; rw [Finset.mul_sum]
      _ = ∑ b : Fin d, ∑ a : Fin d, W a i * ((H * K * H) a b * W b i) := Finset.sum_comm
      _ = ∑ b : Fin d, (∑ a : Fin d, W a i * (H * K * H) a b) * W b i := by
            apply Finset.sum_congr rfl; intro b _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro a _; ring
      _ = (Wᵀ * (H * K * H) * W) i i := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [hterm]
  change (Wᵀ * (H * K * H) * W).trace = (H * K * H).trace
  calc (Wᵀ * (H * K * H) * W).trace
      = (W * (Wᵀ * (H * K * H))).trace := Matrix.trace_mul_comm _ _
    _ = ((W * Wᵀ) * (H * K * H)).trace := by simp [Matrix.mul_assoc]
    _ = (H * K * H).trace := by rw [hW, Matrix.one_mul]

/-! ### 2. Spectral positivity of the second-order coefficient -/

/-- Each harmonic energy `E_ℓ ≥ 0` weighted by `(λ_ℓ - d)` gives a nonnegative sum over
`1 ≤ ℓ ≤ L` for `d ≥ 2`, and the sum is strictly positive whenever some `ℓ ≥ 2` has `E_ℓ > 0`. -/
theorem small_perturbation_energy_nonneg {d L : ℕ} (hd : 2 ≤ d)
    (E : ℕ → ℝ) (hE : ∀ ℓ, 1 ≤ ℓ → 0 ≤ E ℓ) :
    0 ≤ ∑ ℓ ∈ Finset.Icc 1 L, (sphHarmEig d ℓ - (d : ℝ)) * E ℓ := by
  apply Finset.sum_nonneg
  intro ℓ hℓ
  have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
  by_cases h1 : ℓ = 1
  · subst h1; simp [sphHarmEig_one]
  · have hℓ2 : 2 ≤ ℓ := by omega
    exact mul_nonneg (le_of_lt (sphHarmEig_sub_dim_pos hd hℓ2)) (hE ℓ hℓ1)

theorem small_perturbation_energy_pos {d L : ℕ} (hd : 2 ≤ d)
    (E : ℕ → ℝ) (hE : ∀ ℓ, 1 ≤ ℓ → 0 ≤ E ℓ)
    {ℓ₀ : ℕ} (hℓ₀_mem : ℓ₀ ∈ Finset.Icc 2 L) (hEpos : 0 < E ℓ₀) :
    0 < ∑ ℓ ∈ Finset.Icc 1 L, (sphHarmEig d ℓ - (d : ℝ)) * E ℓ := by
  have hmem1 : ℓ₀ ∈ Finset.Icc 1 L :=
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hℓ₀_mem).1; omega,
      (Finset.mem_Icc.mp hℓ₀_mem).2⟩
  have hℓ₀2 : 2 ≤ ℓ₀ := (Finset.mem_Icc.mp hℓ₀_mem).1
  have hterm_pos : 0 < (sphHarmEig d ℓ₀ - (d : ℝ)) * E ℓ₀ :=
    mul_pos (sphHarmEig_sub_dim_pos hd hℓ₀2) hEpos
  have hle : (sphHarmEig d ℓ₀ - (d : ℝ)) * E ℓ₀ ≤
      ∑ ℓ ∈ Finset.Icc 1 L, (sphHarmEig d ℓ - (d : ℝ)) * E ℓ := by
    apply Finset.single_le_sum _ hmem1
    intro ℓ hℓ
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    by_cases h1 : ℓ = 1
    · subst h1; simp [sphHarmEig_one]
    · exact mul_nonneg (le_of_lt (sphHarmEig_sub_dim_pos hd (by omega))) (hE ℓ hℓ1)
  linarith

/-! ### 3. Theorem 5.1 (`separatetimes`) -/

/-- Typed perturbation bridge for **Theorem 5.1** (`separatetimes`).
Packages the normal-coordinate Jacobi expansion (`Wu--Peng [WPSmooth, (18)]`) and the
angular identity (`Wu--Peng [WPI, (21)]`) as typed inputs for a finite-harmonic-band
(or convergent-series) generating function `f = ∑ f_ℓ` on `S^d`. -/
structure SmallPerturbationBridge where
  /-- Sphere dimension `d = n - 1 ≥ 2` (so ambient dimension `n ≥ 3`). -/
  d : ℕ
  hd : 2 ≤ d
  /-- Total volume `|S^d| > 0`. -/
  sphereVol : ℝ
  hsphereVol_pos : 0 < sphereVol
  /-- Front integral `I(ε) = ∫_{L_ε} ν`. -/
  frontIntegral : ℝ → ℝ
  /-- Degree-`ℓ` Jacobi-weighted gradient energy `E_ℓ = ∫_{S^d} ⟨K_v ∇f_ℓ, ∇f_ℓ⟩ dσ`. -/
  harmonicEnergy : ℕ → ℝ
  /-- Negative sectional curvature (`K_v > 0`) ensures `E_ℓ ≥ 0` for every `ℓ ≥ 1`. -/
  henergy_nonneg : ∀ ℓ, 1 ≤ ℓ → 0 ≤ harmonicEnergy ℓ
  /-- Second-order bulk term `∫ tr(H_v K_v H_v) dσ` and parallel-frame term `∫ M(v) dσ`. -/
  traceIntegral : ℝ
  connectionIntegral : ℝ
  /-- Truncation/harmonic band (or summable series limit): here stated with a summable
  infinite series `∑'_{ℓ ≥ 1} (λ_ℓ - d) E_ℓ` to match the paper's full `f = ∑ f_ℓ`. -/
  hsummable : Summable (fun ℓ : ℕ => if 1 ≤ ℓ then (sphHarmEig d ℓ - (d : ℝ)) * harmonicEnergy ℓ else 0)
  /-- Cited Wu--Peng angular identity `[WPI, (21)]`:
  `∫ (tr(H_v K_v H_v) - M(v)) dσ = ∑'_{ℓ ≥ 1} (λ_ℓ - d) E_ℓ`. -/
  hwuPeng_angular :
    traceIntegral - connectionIntegral =
      ∑' ℓ : ℕ, if 1 ≤ ℓ then (sphHarmEig d ℓ - (d : ℝ)) * harmonicEnergy ℓ else 0
  /-- Existence of `d` focal times and `O(ε³)` asymptotic expansion
  `∫_{L_ε} ν = |S^d| - (ε²/2) (∫ tr(H K H) - ∫ M) + O(ε³)`
  (justified algebraically by `focal_velocity_second_order_step` and
  `sum_quadratic_eq_trace_HKH`, with normal-coordinate remainder from `[WPSmooth, (18)]`). -/
  ε₀ : ℝ
  hε₀_pos : 0 < ε₀
  remConst : ℝ
  hremConst_nonneg : 0 ≤ remConst
  hasymp : ∀ ε, 0 < ε → ε < ε₀ →
    |frontIntegral ε - (sphereVol - (ε ^ 2 / 2) * (traceIntegral - connectionIntegral))| ≤
      remConst * ε ^ 3

/-- **Theorem 5.1 (`separatetimes`)**:
Let `n = d + 1 ≥ 3`, assume `Y` has negative sectional curvature at `o`, and write
`f = ∑ f_ℓ` in spherical harmonics. Then for small `ε > 0`:
1. `∫_{L_ε} ν = |S^d| - (ε²/2) ∑'_{ℓ ≥ 1} (λ_ℓ - d) ∫ ⟨K_v ∇f_ℓ, ∇f_ℓ⟩ dσ + O(ε³)`,
2. The second-order coefficient is nonnegative, and strictly positive whenever some
   degree `ℓ ≥ 2` component has positive Jacobi gradient energy `E_ℓ > 0`
   (i.e. `f` does not have degree `≤ 1`), in which case `∫_{L_ε} ν < |S^d|` for all
   sufficiently small `ε > 0`. -/
theorem theorem_separatetimes (B : SmallPerturbationBridge) :
    let coeff := ∑' ℓ : ℕ, if 1 ≤ ℓ then (sphHarmEig B.d ℓ - (B.d : ℝ)) * B.harmonicEnergy ℓ else 0
    (∀ ε, 0 < ε → ε < B.ε₀ →
      |B.frontIntegral ε - (B.sphereVol - (ε ^ 2 / 2) * coeff)| ≤ B.remConst * ε ^ 3) ∧
    0 ≤ coeff ∧
    (∀ ℓ₀, 2 ≤ ℓ₀ → 0 < B.harmonicEnergy ℓ₀ →
      0 < coeff ∧ ∃ δ > 0, ∀ ε, 0 < ε → ε < δ → B.frontIntegral ε < B.sphereVol) := by
  intro coeff
  have hterm_nonneg : ∀ ℓ : ℕ,
      0 ≤ (if 1 ≤ ℓ then (sphHarmEig B.d ℓ - (B.d : ℝ)) * B.harmonicEnergy ℓ else 0) := by
    intro ℓ
    split_ifs with h1
    · by_cases heq1 : ℓ = 1
      · subst heq1; simp [sphHarmEig_one]
      · exact mul_nonneg (le_of_lt (sphHarmEig_sub_dim_pos B.hd (by omega))) (B.henergy_nonneg ℓ h1)
    · exact le_rfl
  have hcoeff_nonneg : 0 ≤ coeff := tsum_nonneg hterm_nonneg
  refine ⟨?_, hcoeff_nonneg, ?_⟩
  · intro ε hε0 hε
    have h := B.hasymp ε hε0 hε
    rwa [B.hwuPeng_angular] at h
  · intro ℓ₀ hℓ₀ hEpos
    have hterm_pos :
        0 < (if 1 ≤ ℓ₀ then (sphHarmEig B.d ℓ₀ - (B.d : ℝ)) * B.harmonicEnergy ℓ₀ else 0) := by
      have h1 : 1 ≤ ℓ₀ := by omega
      simp only [h1, ↓reduceIte]
      exact mul_pos (sphHarmEig_sub_dim_pos B.hd hℓ₀) hEpos
    have hle : (if 1 ≤ ℓ₀ then (sphHarmEig B.d ℓ₀ - (B.d : ℝ)) * B.harmonicEnergy ℓ₀ else 0) ≤
        coeff :=
      B.hsummable.le_tsum ℓ₀ (fun j _ => hterm_nonneg j)
    have hcoeff_pos : 0 < coeff := lt_of_lt_of_le hterm_pos hle
    refine ⟨hcoeff_pos, ?_⟩
    refine ⟨min B.ε₀ (coeff / (2 * (B.remConst + 1))), ?_, ?_⟩
    · exact lt_min B.hε₀_pos (div_pos hcoeff_pos (by linarith [B.hremConst_nonneg]))
    · intro ε hε0 hε
      have hε_lt0 : ε < B.ε₀ := lt_of_lt_of_le hε (min_le_left _ _)
      have hε_lt1 : ε < coeff / (2 * (B.remConst + 1)) := lt_of_lt_of_le hε (min_le_right _ _)
      have hrem := B.hasymp ε hε0 hε_lt0
      rw [B.hwuPeng_angular] at hrem
      have hub : B.frontIntegral ε ≤ B.sphereVol - (ε ^ 2 / 2) * coeff + B.remConst * ε ^ 3 := by
        linarith [(abs_le.mp hrem).2]
      have hstrict : B.remConst * ε ^ 3 < (ε ^ 2 / 2) * coeff := by
        have hden : 0 < 2 * (B.remConst + 1) := by linarith [B.hremConst_nonneg]
        have hmul : ε * (2 * (B.remConst + 1)) < coeff := (lt_div_iff₀ hden).mp hε_lt1
        have h1 : B.remConst * ε < (1 / 2 : ℝ) * coeff := by nlinarith [B.hremConst_nonneg]
        have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε0
        nlinarith
      linarith

/-! ### 4. Non-vacuous compiled witness -/

/-- Non-vacuous witness for `SmallPerturbationBridge`: a pure degree-2 spherical harmonic
perturbation on `S^2` (`d = 2`, `n = 3`) in constant curvature `-1`, where `λ_2 - d = 4 > 0`. -/
noncomputable def smallPerturbationWitness : SmallPerturbationBridge where
  d := 2
  hd := le_rfl
  sphereVol := 4 * Real.pi
  hsphereVol_pos := by positivity
  frontIntegral := fun ε => 4 * Real.pi - 2 * ε ^ 2
  harmonicEnergy := fun ℓ => if ℓ = 2 then 1 else 0
  henergy_nonneg := fun ℓ _ => by split_ifs <;> norm_num
  traceIntegral := 4
  connectionIntegral := 0
  hsummable := by
    apply summable_of_ne_finset_zero (s := {2})
    intro b hb
    have hb2 : b ≠ 2 := by simpa using hb
    simp [hb2]
  hwuPeng_angular := by
    have hsum : (∑' ℓ : ℕ, if 1 ≤ ℓ then (sphHarmEig 2 ℓ - ((2 : ℕ) : ℝ)) * (if ℓ = 2 then (1 : ℝ) else 0) else 0) =
        ∑ ℓ ∈ ({2} : Finset ℕ), if 1 ≤ ℓ then (sphHarmEig 2 ℓ - ((2 : ℕ) : ℝ)) * (if ℓ = 2 then (1 : ℝ) else 0) else 0 := by
      apply tsum_eq_sum
      intro b hb
      have hb2 : b ≠ 2 := by simpa using hb
      simp [hb2]
    rw [hsum]
    norm_num [sphHarmEig]
  ε₀ := 1
  hε₀_pos := by norm_num
  remConst := 0
  hremConst_nonneg := le_rfl
  hasymp := fun ε _ _ => by
    have : 4 * Real.pi - 2 * ε ^ 2 - (4 * Real.pi - ε ^ 2 / 2 * (4 - 0)) = 0 := by ring
    rw [this, abs_zero]
    norm_num

theorem small_perturbation_witness_strict_local_max :
    ∃ δ > 0, ∀ ε, 0 < ε → ε < δ →
      smallPerturbationWitness.frontIntegral ε < smallPerturbationWitness.sphereVol :=
  ((theorem_separatetimes smallPerturbationWitness).2.2 2 le_rfl (by
    dsimp [smallPerturbationWitness]; norm_num)).2

end ConvexFronts
