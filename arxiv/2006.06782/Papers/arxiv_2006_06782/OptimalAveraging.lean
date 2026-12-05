/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You-Lin Chen, Sen Na, Mladen Kolar,
   "Convergence Analysis of Accelerated Stochastic Gradient Descent Under the Growth Condition",
   arXiv:2006.06782, https://arxiv.org/abs/2006.06782, DOI:
   https://doi.org/10.1287/moor.2021.0293. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2006_06782.DualAveragingRobustness
public import Papers.arxiv_2006_06782.SuffixAveraging

/-!
# Accelerated Dual Averaging (DAM+): Horizon-Free Tail Averaging (`Theorem 5.1`)

Near-optimal horizon-free convergence rates for Accelerated Dual Averaging (DAM+) under the
growth condition (Definition 1.1) for any `δ ≥ 0`, using the two-phase diminishing stepsize and
tail-averaging scheme of eq. (5.5) (`Proposition 5.1`).

## Main declarations

- **Coupled weight realization**: `adaScheduleWeight_coupled_all`.
- **Theorem 5.1 (Horizon-free tail averaging for DAM+)**: `ada_tail_averaging_nonasymptotic`,
  `ada_tail_averaging` (exact `O(exp(-k / (2 * (1 + δ) * √κ)) + (log k / k) * σ²)` simultaneously
  for all `k ≥ 1`), and `ada_tail_averaging_noiseless` (`α = 0, σ² = 0`).
- **Non-vacuity witness**: `exists_nontrivial_ada_tail_averaging`.

## Source correspondence

Read against `main.tex` (`arXiv:2006.06782v4`):

- Section 5, Theorem 5.1, eq. (5.13)–(5.14): `adaScheduleWeight_coupled_all`,
  `ada_tail_averaging_nonasymptotic`, `ada_tail_averaging`, `ada_tail_averaging_noiseless`,
  `exists_nontrivial_ada_tail_averaging`.
-/

public section
noncomputable section

open ContinuousLinearMap Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2006_06782

section AlgebraicHelpers

private lemma ada_sqrt_params {m L δ : ℝ} (hm : 0 < m) (hmL : m ≤ L) (hδ : 0 ≤ δ) :
    0 < L ∧ 0 < 1 + δ ∧ 0 < Real.sqrt (m * L) ∧ Real.sqrt (m * L) ≤ L ∧
      Real.sqrt (m * L) ≤ 2 * (1 + δ) * L ∧ 0 < 2 * (1 + δ) * L ∧
      Real.sqrt (m * L) / (2 * (1 + δ) * L) = 1 / (2 * (1 + δ) * Real.sqrt (L / m)) := by
  have hL : 0 < L := hm.trans_le hmL
  have h1δ : 0 < 1 + δ := by linarith
  have ha : 0 < Real.sqrt (m * L) := Real.sqrt_pos.mpr (mul_pos hm hL)
  have haL : Real.sqrt (m * L) ≤ L :=
    (Real.sqrt_le_sqrt (show m * L ≤ L ^ 2 by nlinarith)).trans_eq (Real.sqrt_sq hL.le)
  have hsm := (Real.sqrt_pos.mpr hm).ne'
  have hsL := (Real.sqrt_pos.mpr hL).ne'
  have hratio : Real.sqrt (m * L) / (2 * (1 + δ) * L) =
      1 / (2 * (1 + δ) * Real.sqrt (L / m)) := by
    rw [Real.sqrt_mul hm.le, Real.sqrt_div hL.le]
    have hLsq : L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt hL.le).symm
    conv_lhs => enter [2, 2]; rw [hLsq]
    field_simp [h1δ.ne', hsm, hsL]
  exact ⟨hL, h1δ, ha, haL, by nlinarith, by positivity, hratio⟩

/-- Global constructive realization of the coupled DAM+ weight sequence
`(a (k + 1) / adaWeightSum a (k + 1)) ^ 2 = m * L * (η (k + 1)) ^ 2` for all `k ≥ 1`, whenever
`0 < η (k + 1) ≤ 1 / (2 * (1 + δ) * L)` for all `k ≥ 1`. -/
theorem adaScheduleWeight_coupled_all {m L δ : ℝ} {η : ℕ → ℝ} (hm : 0 < m) (hmL : m ≤ L)
    (hδ : 0 ≤ δ)
    (hη : ∀ k ≥ 1, 0 < η (k + 1) ∧ η (k + 1) ≤ 1 / (2 * (1 + δ) * L)) :
    let a := adaScheduleWeight (fun j ↦ Real.sqrt (m * L) * η j)
    0 < a 1 ∧ (∀ k ≥ 1, 0 < a (k + 1)) ∧ (∀ i ≥ 1, 0 ≤ a i) ∧
      (∀ k ≥ 1, (a (k + 1) / adaWeightSum a (k + 1)) ^ 2 = m * L * (η (k + 1)) ^ 2) := by
  intro a
  obtain ⟨hL, -, ha_rec, haL, -, -, -⟩ := ada_sqrt_params hm hmL hδ
  have hr_bounds : ∀ i ≥ 2, 0 < Real.sqrt (m * L) * η i ∧ Real.sqrt (m * L) * η i < 1 := by
    intro i hi
    obtain ⟨hη_pos, hη_le⟩ := hη (i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at hη_pos hη_le
    have hη_le' : η i ≤ 1 / (2 * L) :=
      hη_le.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
    have hle_half : Real.sqrt (m * L) * η i ≤ 1 / 2 :=
      (mul_le_mul haL hη_le' hη_pos.le hL.le).trans_eq (by field_simp [hL.ne'])
    exact ⟨mul_pos ha_rec hη_pos, by linarith⟩
  have ha1 : 0 < a 1 := by simp [a]
  have ha_pos : ∀ k ≥ 1, 0 < a (k + 1) := fun k hk ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 1 + n + 1 = n + 2 by omega]
    exact adaScheduleWeight_pos fun i hi ↦ hr_bounds i (Finset.mem_Icc.mp hi).1
  have ha_nn : ∀ i ≥ 1, 0 ≤ a i := fun i hi ↦ by
    rcases eq_or_lt_of_le hi with rfl | hgt
    · exact ha1.le
    · simpa only [show i - 1 + 1 = i by omega] using (ha_pos (i - 1) (by omega)).le
  refine ⟨ha1, ha_pos, ha_nn, fun k hk ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hr_eq : a (n + 2) / adaWeightSum a (n + 2) = Real.sqrt (m * L) * η (n + 2) :=
    adaScheduleWeight_div_adaWeightSum fun i hi ↦ (hr_bounds i (Finset.mem_Icc.mp hi).1).2.ne
  rw [show 1 + n + 1 = n + 2 by omega, hr_eq, mul_pow, Real.sq_sqrt (mul_pos hm hL).le]

end AlgebraicHelpers

/-! ### Section 1: Global DAM+ Horizon-Free Bridge and Theorem 5.1 -/

section Theorem51

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {μ : Measure Ω} [IsFiniteMeasure μ] {𝒢 : Filtration ℕ mΩ}
  {m L m0 δ σ_sq α : ℝ} {f : E → ℝ} {g : E → E} {x_star x0 : E} {a η : ℕ → ℝ}
  {x y : ℕ → Ω → E} {ε : ℕ → E → Ω → E}

omit [CompleteSpace E] in
private lemma isMinOn_of_grad_eq_zero (hm : 0 ≤ m) (hf : StrongConvexOn univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hstar : g x_star = 0) :
    IsMinOn f univ x_star := by
  refine isMinOn_iff.mpr fun u _ ↦ ?_
  have hconv : ConvexOn ℝ univ f := strongConvexOn_convexOn hf hm
  have hdiff : Differentiable ℝ f := fun z ↦ (hsmooth.hasFDerivAt z).differentiableAt
  have hb := bregmanDivergence_nonneg_of_convexOn hconv hdiff u x_star
  rw [bregmanDivergence_eq_of_hasFDerivAt (hsmooth.hasFDerivAt x_star), innerSL_apply_apply,
    hstar, inner_zero_left, sub_zero] at hb
  linarith

private lemma ada_horizonFree_bridge (hm : 0 < m) (hmL : m ≤ L) (hm0 : 0 ≤ m0)
    (hδ : 0 ≤ δ) (hα0 : 0 ≤ α) (hα_le : α ≤ Real.sqrt (m * L))
    (hf : StrongConvexOn Set.univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hstar : g x_star = 0)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 (fun j ↦ x (j + 1)) (fun j ↦ ε (j + 1)))
    (hgc : SatisfiesAdaptedGrowthCondition μ g (fun j ↦ x (j + 2)) (fun j ↦ ε (j + 2)) δ σ_sq)
    (hx1_mem : MemLp (x 1) 2 μ) (ha1 : 0 < a 1) (ha : ∀ i ≥ 1, 0 ≤ a i)
    (hη : ∀ j ≥ 1, η (j + 1) = horizonFreeStep α (Real.sqrt (m * L)) (2 * (1 + δ) * L) j)
    (hcouple : ∀ j ≥ 1, (a (j + 1) / adaWeightSum a (j + 1)) ^ 2 = m * L * (η (j + 1)) ^ 2)
    (hx_step : ∀ j ≥ 2, ∀ s,
      x j s = (adaWeightSum a (j - 1) / adaWeightSum a j) • y (j - 1) s +
        (a j / adaWeightSum a j) • adaConjGrad m m0 a x0 (fun i ↦ x i s) j
          (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) (j - 1)))
    (hy_step : ∀ j ≥ 1, ∀ s, y j s = x j s - η j • (g (x j s) + ε j (x j s) s)) :
    let γ₁ := Real.sqrt (m * L)
    let γ₄ := 2 * (1 + δ) * L
    let e := fun j ↦ ∫ s, adaStochGap m m0 f g a x_star x0 x y ε j s ∂μ
    let s_seq := fun j ↦ ∫ s, ‖g (x (j + 1) s)‖ ^ 2 ∂μ
    (∀ j ≥ 1, 0 ≤ e j) ∧ (∀ j ≥ 1, 0 ≤ s_seq j) ∧
    (∀ j ≥ 1,
      e (j + 1) ≤ (1 - γ₁ * horizonFreeStep α γ₁ γ₄ j) * e j -
        (1 / 2) * horizonFreeStep α γ₁ γ₄ j * s_seq j +
        (L * σ_sq) * (horizonFreeStep α γ₁ γ₄ j) ^ 2) ∧
    (∀ k ≥ 1,
      Integrable (fun s ↦
        f (weightedIterateAvg (horizonFreeWeight α γ₄ k) (fun t ↦ x (t + 1) s) k) - f x_star) μ ∧
      ∫ s, (f (weightedIterateAvg (horizonFreeWeight α γ₄ k)
          (fun t ↦ x (t + 1) s) k) - f x_star) ∂μ ≤
        (1 / (2 * m)) * ((1 / horizonFreeWeightSum α γ₄ k) *
          ∑ t ∈ Finset.Icc 1 k, horizonFreeWeight α γ₄ k t * s_seq t)) := by
  intro γ₁ γ₄ e s_seq
  obtain ⟨hL, h1δ, hγ₁, -, -, hγ₄, -⟩ := ada_sqrt_params hm hmL hδ
  have hmin : IsMinOn f univ x_star := isMinOn_of_grad_eq_zero hm.le hf hsmooth hstar
  have he_nn : ∀ j ≥ 1, 0 ≤ e j := fun j hj ↦
    (integral_sub_le_adaStochGap (x_star := x_star) (x0 := x0) hj hm hm0 hf hsmooth hmin hnoise
      hx1_mem ha1 (fun i hi ↦ ha i (Finset.mem_Icc.mp hi).1)
      (fun i hi ↦ hx_step i (Finset.mem_Icc.mp hi).1)
      (fun i hi ↦ hy_step i (Finset.mem_Icc.mp hi).1)).2.2.2
  have hs_nn : ∀ j ≥ 1, 0 ≤ s_seq j := fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hrec : ∀ j ≥ 1,
      e (j + 1) ≤ (1 - γ₁ * horizonFreeStep α γ₁ γ₄ j) * e j -
        (1 / 2) * horizonFreeStep α γ₁ γ₄ j * s_seq j +
        (L * σ_sq) * (horizonFreeStep α γ₁ γ₄ j) ^ 2 := fun j hj ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
    have hη_pos : 0 < η (1 + n + 1) := by
      rw [hη (1 + n) hj]; exact horizonFreeStep_pos hγ₁ hγ₄ hj
    have hη_le : η (1 + n + 1) ≤ 1 / γ₄ := by
      rw [hη (1 + n) hj]; exact horizonFreeStep_le_inv hα_le hγ₄ (1 + n)
    have hmargin : 1 / 2 ≤ 1 - (1 + δ) * L * η (1 + n + 1) := by
      have hprod := mul_le_mul_of_nonneg_left hη_le (show 0 ≤ (1 + δ) * L by positivity)
      have hsimp : (1 + δ) * L * (1 / γ₄) = 1 / 2 := by
        dsimp only [γ₄]; field_simp [h1δ.ne', hL.ne']
      linarith
    have hraw := ada_growth_step_coupled (n := n) x_star x0 hm hm0 hf hsmooth hnoise hgc hx1_mem
      ha1 (fun i hi ↦ ha i (Finset.mem_Icc.mp hi).1)
      (by simpa only [show 1 + n + 1 = n + 2 by omega] using hcouple (1 + n) hj)
      (by simpa only [show 1 + n + 1 = n + 2 by omega] using hη_pos.le)
      (fun i hi ↦ hx_step i (Finset.mem_Icc.mp hi).1)
      (fun i hi ↦ hy_step i (Finset.mem_Icc.mp hi).1)
    rw [show n + 2 = 1 + n + 1 by omega, show n + 1 = 1 + n by omega] at hraw
    have hη_eq : η (1 + n + 1) = horizonFreeStep α γ₁ γ₄ (1 + n) := hη (1 + n) hj
    rw [hη_eq] at hraw hη_pos hmargin
    have hmul_s := mul_le_mul_of_nonneg_right
      (show (1 / 2) * horizonFreeStep α γ₁ γ₄ (1 + n) ≤
        horizonFreeStep α γ₁ γ₄ (1 + n) * (1 - (1 + δ) * L * horizonFreeStep α γ₁ γ₄ (1 + n)) by
        nlinarith)
      (hs_nn (1 + n) hj)
    dsimp only [e, s_seq, γ₁] at hraw hmul_s ⊢
    linarith
  refine ⟨he_nn, hs_nn, hrec, fun k hk ↦ ?_⟩
  have hA : ∀ j ∈ Finset.Icc 1 (k + 1), 0 < adaWeightSum a j := fun j hj ↦
    adaWeightSum_pos (Finset.mem_Icc.mp hj).1 ha1 fun i hi ↦ ha i (Finset.mem_Icc.mp hi).1
  have hM : ∀ j ∈ Finset.Icc 1 (k + 1), 0 < adaModulus m m0 a j := fun j hj ↦ by
    rw [adaModulus_apply]; linarith [mul_pos (hA j hj) hm]
  have hD : ∀ j ∈ Finset.Icc 2 (k + 1),
      adaWeightSum a j * adaModulus m m0 a j - (a j) ^ 2 * m ≠ 0 := fun j hj ↦
    ((adaImplicitDenom_eq_and_pos m m0 a j).2.1 (Finset.mem_Icc.mp hj).1 ha1
      (fun i hi ↦ ha i (Finset.mem_Icc.mp hi).1) hm hm0).ne'
  obtain ⟨hall, -, -⟩ := ada_memLp_and_gap_integrable (x_star := x_star) (k := k + 1) (by omega)
    hm.le hf hsmooth hnoise hx1_mem
    (fun i hi ↦ hx_step i (Finset.mem_Icc.mp hi).1)
    (fun i hi ↦ hy_step i (Finset.mem_Icc.mp hi).1)
    (fun j hj ↦ (hA j hj).ne') hM hD
  have hW_pos : 0 < ∑ t ∈ Finset.Icc 1 k, horizonFreeWeight α γ₄ k t := by
    rw [← horizonFreeWeightSum_def]; exact horizonFreeWeightSum_pos hα0 hγ₄ hk
  obtain ⟨hint, hjensen⟩ := integral_subopt_weightedIterateAvg_le_grad_sq hm hf hsmooth hstar
    (fun t _ ↦ horizonFreeWeight_nonneg α γ₄ k t) hW_pos
    (fun t ht ↦ (hall (t + 1) (Finset.mem_Icc.mpr ⟨by omega,
      by have := (Finset.mem_Icc.mp ht).2; omega⟩)).1.mono (𝒢.le _))
    (fun t ht ↦ (hall (t + 1) (Finset.mem_Icc.mpr ⟨by omega,
      by have := (Finset.mem_Icc.mp ht).2; omega⟩)).2.1)
  refine ⟨hint, hjensen.trans_eq ?_⟩
  rw [← horizonFreeWeightSum_def]
  have hW_ne : horizonFreeWeightSum α γ₄ k ≠ 0 := by
    rw [horizonFreeWeightSum_def]; exact hW_pos.ne'
  dsimp only [s_seq]
  field_simp [hm.ne', hW_ne]

/-- **Theorem 5.1 (Explicit Non-Asymptotic Two-Phase Bound for DAM+, `σ_sq ≥ 0`)**:
under the horizon-free schedule eq. (5.5) with `γ₁ = √(m * L)`, `γ₄ = 2 * (1 + δ) * L`, and
`0 < α ≤ √(m * L)`, letting `k₀ = ⌈2 * (1 + δ) * L / α⌉`, every horizon `k ≥ 1` simultaneously
obeys explicit Phase-1 (`α * k < γ₄`) and Phase-2 (`α * k ≥ γ₄`) suboptimality bounds. -/
theorem ada_tail_averaging_nonasymptotic (hm : 0 < m) (hmL : m ≤ L) (hm0 : 0 ≤ m0)
    (hδ : 0 ≤ δ) (hσ : 0 ≤ σ_sq) (hα0 : 0 < α) (hα_le : α ≤ Real.sqrt (m * L))
    (hf : StrongConvexOn Set.univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hstar : g x_star = 0)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 (fun j ↦ x (j + 1)) (fun j ↦ ε (j + 1)))
    (hgc : SatisfiesAdaptedGrowthCondition μ g (fun j ↦ x (j + 2)) (fun j ↦ ε (j + 2)) δ σ_sq)
    (hx1_mem : MemLp (x 1) 2 μ) (ha1 : 0 < a 1) (ha : ∀ i ≥ 1, 0 ≤ a i)
    (hη : ∀ j ≥ 1, η (j + 1) = horizonFreeStep α (Real.sqrt (m * L)) (2 * (1 + δ) * L) j)
    (hcouple : ∀ j ≥ 1, (a (j + 1) / adaWeightSum a (j + 1)) ^ 2 = m * L * (η (j + 1)) ^ 2)
    (hx_step : ∀ j ≥ 2, ∀ s,
      x j s = (adaWeightSum a (j - 1) / adaWeightSum a j) • y (j - 1) s +
        (a j / adaWeightSum a j) • adaConjGrad m m0 a x0 (fun i ↦ x i s) j
          (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) (j - 1)))
    (hy_step : ∀ j ≥ 1, ∀ s, y j s = x j s - η j • (g (x j s) + ε j (x j s) s)) :
    let γ₄ := 2 * (1 + δ) * L
    let e1 := ∫ s, adaStochGap m m0 f g a x_star x0 x y ε 1 s ∂μ
    let k₀ := Nat.ceil (γ₄ / α)
    (∀ (k : ℕ), 1 ≤ k → α * (k : ℝ) < γ₄ →
      ∫ s, (f (weightedIterateAvg (horizonFreeWeight α γ₄ k)
          (fun t ↦ x (t + 1) s) k) - f x_star) ∂μ ≤
        (2 * (1 + δ) * L / m) * e1 *
            Real.exp (-(k : ℝ) / (2 * (1 + δ) * Real.sqrt (L / m))) +
          (2 * (1 + δ) * L ^ 2 * σ_sq) / (m * Real.sqrt (m * L) * α * (k : ℝ))) ∧
    (∀ (k : ℕ), 1 ≤ k → γ₄ ≤ α * (k : ℝ) →
      ∫ s, (f (weightedIterateAvg (horizonFreeWeight α γ₄ k)
          (fun t ↦ x (t + 1) s) k) - f x_star) ∂μ ≤
        (1 / (m * ((k - k₀ + 1 : ℕ) : ℝ))) *
          ((Real.sqrt (m * L) * γ₄ / α) *
              (e1 * Real.exp (-((k₀ - 1 : ℕ) : ℝ) / (2 * (1 + δ) * Real.sqrt (L / m))) +
                L * σ_sq / (Real.sqrt (m * L) * γ₄)) +
            (L * σ_sq / Real.sqrt (m * L)) * (1 + Real.log (k : ℝ)))) := by
  intro γ₄ e1 k₀
  obtain ⟨hL, h1δ, hγ₁, -, hγ₁₄, hγ₄, hratio⟩ := ada_sqrt_params hm hmL hδ
  obtain ⟨he_nn, hs_nn, hrec, hjensen⟩ := ada_horizonFree_bridge hm hmL hm0 hδ hα0.le hα_le
    hf hsmooth hstar hnoise hgc hx1_mem ha1 ha hη hcouple hx_step hy_step
  obtain ⟨hph1, hph2⟩ := horizonFree_averaging_nonasymptotic hα0 hγ₁ hγ₁₄
    (by norm_num : (0 : ℝ) < 1 / 2) (mul_nonneg hL.le hσ) he_nn hs_nn hrec
  have hexp_id : ∀ t : ℝ,
      -Real.sqrt (m * L) * t / γ₄ = -t / (2 * (1 + δ) * Real.sqrt (L / m)) := fun t ↦ by
    have h1 : -Real.sqrt (m * L) * t / γ₄ = -(Real.sqrt (m * L) / γ₄) * t := by ring
    rw [h1, show γ₄ = 2 * (1 + δ) * L from rfl, hratio]
    ring
  refine ⟨fun k hk hk_lt ↦ ?_, fun k hk hk_ge ↦ ?_⟩
  · have h1 := (hjensen k hk).2
    have h2 := mul_le_mul_of_nonneg_left (hph1 k hk hk_lt)
      (show 0 ≤ 1 / (2 * m) by positivity)
    rw [hexp_id (k : ℝ)] at h2
    have hrhs : (1 / (2 * m)) * ((γ₄ / (1 / 2)) * e1 *
          Real.exp (-(k : ℝ) / (2 * (1 + δ) * Real.sqrt (L / m))) +
        γ₄ * (L * σ_sq) / (Real.sqrt (m * L) * (1 / 2) * α * (k : ℝ))) =
        (2 * (1 + δ) * L / m) * e1 *
          Real.exp (-(k : ℝ) / (2 * (1 + δ) * Real.sqrt (L / m))) +
        (2 * (1 + δ) * L ^ 2 * σ_sq) / (m * Real.sqrt (m * L) * α * (k : ℝ)) := by
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp only [γ₄]; field_simp [hm.ne', hγ₁.ne', hα0.ne', hkpos.ne']
    linarith
  · have h1 := (hjensen k hk).2
    have h2 := mul_le_mul_of_nonneg_left (hph2 k hk hk_ge)
      (show 0 ≤ 1 / (2 * m) by positivity)
    rw [hexp_id ((k₀ - 1 : ℕ) : ℝ)] at h2
    have hk₀_le : k₀ ≤ k := by
      rw [← not_lt, Nat.lt_ceil, lt_div_iff₀' hα0]; exact not_lt.mpr hk_ge
    have hW_pos : (0 : ℝ) < ((k - k₀ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcoef : (1 / (2 * m)) * (1 / ((1 / 2) * ((k - k₀ + 1 : ℕ) : ℝ))) =
        1 / (m * ((k - k₀ + 1 : ℕ) : ℝ)) := by
      field_simp [hm.ne', hW_pos.ne']
    refine h1.trans (h2.trans_eq ?_)
    dsimp only [γ₄, k₀] at hcoef ⊢
    rw [← mul_assoc, hcoef]

/-- **Theorem 5.1 (`\label{thm:ADA-suffix-averaging}`, eq. (5.13))**:
for DAM+ under the growth condition with `δ ≥ 0`, `σ_sq > 0`, and the horizon-free schedule
eq. (5.5) with `γ₁ = √(m * L)`, `γ₄ = 2 * (1 + δ) * L`, and any `0 < α ≤ √(m * L)`, there exists
`C > 0` such that simultaneously for ALL `k ≥ 1`,
`𝔼[f(x̄_k) - f(x_star)] ≤ C * (exp(-k / (2 * (1 + δ) * √(L / m))) + (log k / k) * σ_sq)`. -/
theorem ada_tail_averaging (hm : 0 < m) (hmL : m ≤ L) (hm0 : 0 ≤ m0)
    (hδ : 0 ≤ δ) (hσ : 0 < σ_sq) (hα0 : 0 < α) (hα_le : α ≤ Real.sqrt (m * L))
    (hf : StrongConvexOn Set.univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hstar : g x_star = 0)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 (fun j ↦ x (j + 1)) (fun j ↦ ε (j + 1)))
    (hgc : SatisfiesAdaptedGrowthCondition μ g (fun j ↦ x (j + 2)) (fun j ↦ ε (j + 2)) δ σ_sq)
    (hx1_mem : MemLp (x 1) 2 μ) (ha1 : 0 < a 1) (ha : ∀ i ≥ 1, 0 ≤ a i)
    (hη : ∀ j ≥ 1, η (j + 1) = horizonFreeStep α (Real.sqrt (m * L)) (2 * (1 + δ) * L) j)
    (hcouple : ∀ j ≥ 1, (a (j + 1) / adaWeightSum a (j + 1)) ^ 2 = m * L * (η (j + 1)) ^ 2)
    (hx_step : ∀ j ≥ 2, ∀ s,
      x j s = (adaWeightSum a (j - 1) / adaWeightSum a j) • y (j - 1) s +
        (a j / adaWeightSum a j) • adaConjGrad m m0 a x0 (fun i ↦ x i s) j
          (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) (j - 1)))
    (hy_step : ∀ j ≥ 1, ∀ s, y j s = x j s - η j • (g (x j s) + ε j (x j s) s)) :
    let γ₄ := 2 * (1 + δ) * L
    ∃ C > 0, ∀ k ≥ 1,
      ∫ s, (f (weightedIterateAvg (horizonFreeWeight α γ₄ k)
          (fun t ↦ x (t + 1) s) k) - f x_star) ∂μ ≤
        C * (Real.exp (-(k : ℝ) / (2 * (1 + δ) * Real.sqrt (L / m))) +
          (Real.log (k : ℝ) / (k : ℝ)) * σ_sq) := by
  intro γ₄
  obtain ⟨hL, -, hγ₁, -, hγ₁₄, -, hratio⟩ := ada_sqrt_params hm hmL hδ
  obtain ⟨he_nn, hs_nn, hrec, hjensen⟩ := ada_horizonFree_bridge hm hmL hm0 hδ hα0.le hα_le
    hf hsmooth hstar hnoise hgc hx1_mem ha1 ha hη hcouple hx_step hy_step
  obtain ⟨C0, hC0_pos, hC0⟩ := horizonFree_averaging_bound hα0 hγ₁ hγ₁₄
    (by norm_num : (0 : ℝ) < 1 / 2) (mul_pos hL hσ) he_nn hs_nn hrec
  refine ⟨C0 * max 1 L / (2 * m), by positivity, fun k hk ↦ ?_⟩
  have h1 := (hjensen k hk).2
  have h2 := mul_le_mul_of_nonneg_left (hC0 k hk) (show 0 ≤ 1 / (2 * m) by positivity)
  have hexp_eq : -Real.sqrt (m * L) * (k : ℝ) / γ₄ =
      -(k : ℝ) / (2 * (1 + δ) * Real.sqrt (L / m)) := by
    have h1 : -Real.sqrt (m * L) * (k : ℝ) / γ₄ = -(Real.sqrt (m * L) / γ₄) * (k : ℝ) := by ring
    rw [h1, show γ₄ = 2 * (1 + δ) * L from rfl, hratio]
    ring
  rw [hexp_eq] at h2
  have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h1_le : (1 : ℝ) ≤ max 1 L := le_max_left 1 L
  have hL_le : L ≤ max 1 L := le_max_right 1 L
  have hterm1 : Real.exp (-(k : ℝ) / (2 * (1 + δ) * Real.sqrt (L / m))) ≤
      max 1 L * Real.exp (-(k : ℝ) / (2 * (1 + δ) * Real.sqrt (L / m))) :=
    le_mul_of_one_le_left (Real.exp_pos _).le h1_le
  have hterm2 : L * σ_sq * Real.log (k : ℝ) / (k : ℝ) ≤
      max 1 L * ((Real.log (k : ℝ) / (k : ℝ)) * σ_sq) := by
    have hrew : L * σ_sq * Real.log (k : ℝ) / (k : ℝ) =
        L * ((Real.log (k : ℝ) / (k : ℝ)) * σ_sq) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hL_le (by positivity)
  have hcomb : (1 / (2 * m)) * (C0 * (Real.exp (-(k : ℝ) / (2 * (1 + δ) * Real.sqrt (L / m))) +
        L * σ_sq * Real.log (k : ℝ) / (k : ℝ))) ≤
      (C0 * max 1 L / (2 * m)) *
        (Real.exp (-(k : ℝ) / (2 * (1 + δ) * Real.sqrt (L / m))) +
          (Real.log (k : ℝ) / (k : ℝ)) * σ_sq) := by
    have hsum := mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2)
      (show 0 ≤ (1 / (2 * m)) * C0 by positivity)
    linarith [show (1 / (2 * m)) * C0 *
          (max 1 L * Real.exp (-(k : ℝ) / (2 * (1 + δ) * Real.sqrt (L / m))) +
            max 1 L * ((Real.log (k : ℝ) / (k : ℝ)) * σ_sq)) =
        (C0 * max 1 L / (2 * m)) *
          (Real.exp (-(k : ℝ) / (2 * (1 + δ) * Real.sqrt (L / m))) +
            (Real.log (k : ℝ) / (k : ℝ)) * σ_sq) by ring]
  linarith

/-- **Theorem 5.1 (Noiseless / Over-Parameterized Regime, `α = 0, σ_sq = 0`)**:
choosing `α = 0` recovers the pure exponential rate `exp(-k / (2 * (1 + δ) * √(L / m)))`
simultaneously for all `k ≥ 1`. -/
theorem ada_tail_averaging_noiseless (hm : 0 < m) (hmL : m ≤ L) (hm0 : 0 ≤ m0)
    (hδ : 0 ≤ δ)
    (hf : StrongConvexOn Set.univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hstar : g x_star = 0)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 (fun j ↦ x (j + 1)) (fun j ↦ ε (j + 1)))
    (hgc : SatisfiesAdaptedGrowthCondition μ g (fun j ↦ x (j + 2)) (fun j ↦ ε (j + 2)) δ 0)
    (hx1_mem : MemLp (x 1) 2 μ) (ha1 : 0 < a 1) (ha : ∀ i ≥ 1, 0 ≤ a i)
    (hη : ∀ j ≥ 1, η (j + 1) = horizonFreeStep 0 (Real.sqrt (m * L)) (2 * (1 + δ) * L) j)
    (hcouple : ∀ j ≥ 1, (a (j + 1) / adaWeightSum a (j + 1)) ^ 2 = m * L * (η (j + 1)) ^ 2)
    (hx_step : ∀ j ≥ 2, ∀ s,
      x j s = (adaWeightSum a (j - 1) / adaWeightSum a j) • y (j - 1) s +
        (a j / adaWeightSum a j) • adaConjGrad m m0 a x0 (fun i ↦ x i s) j
          (adaDualPoint a g (fun i ↦ x i s) (fun i ↦ ε i (x i s) s) (j - 1)))
    (hy_step : ∀ j ≥ 1, ∀ s, y j s = x j s - η j • (g (x j s) + ε j (x j s) s)) :
    let γ₄ := 2 * (1 + δ) * L
    let e1 := ∫ s, adaStochGap m m0 f g a x_star x0 x y ε 1 s ∂μ
    ∀ k ≥ 1,
      ∫ s, (f (weightedIterateAvg (horizonFreeWeight 0 γ₄ k)
          (fun t ↦ x (t + 1) s) k) - f x_star) ∂μ ≤
        (2 * (1 + δ) * L / m) * e1 *
          Real.exp (-(k : ℝ) / (2 * (1 + δ) * Real.sqrt (L / m))) := by
  intro γ₄ e1 k hk
  obtain ⟨-, -, hγ₁, -, hγ₁₄, -, hratio⟩ := ada_sqrt_params hm hmL hδ
  obtain ⟨he_nn, hs_nn, hrec, hjensen⟩ := ada_horizonFree_bridge hm hmL hm0 hδ le_rfl hγ₁.le
    hf hsmooth hstar hnoise hgc hx1_mem ha1 ha hη hcouple hx_step hy_step
  have hrec0 : ∀ j ≥ 1,
      ∫ s, adaStochGap m m0 f g a x_star x0 x y ε (j + 1) s ∂μ ≤
        (1 - Real.sqrt (m * L) * horizonFreeStep 0 (Real.sqrt (m * L)) γ₄ j) *
            ∫ s, adaStochGap m m0 f g a x_star x0 x y ε j s ∂μ -
          (1 / 2) * horizonFreeStep 0 (Real.sqrt (m * L)) γ₄ j *
            ∫ s, ‖g (x (j + 1) s)‖ ^ 2 ∂μ := fun j hj ↦ by
    simpa only [mul_zero, zero_mul, add_zero] using hrec j hj
  have hnl := horizonFree_averaging_noiseless hγ₁ hγ₁₄ (by norm_num : (0 : ℝ) < 1 / 2)
    he_nn hs_nn hrec0 k hk
  have h1 := (hjensen k hk).2
  have h2 := mul_le_mul_of_nonneg_left hnl (show 0 ≤ 1 / (2 * m) by positivity)
  have hexp_eq : -Real.sqrt (m * L) * (k : ℝ) / γ₄ =
      -(k : ℝ) / (2 * (1 + δ) * Real.sqrt (L / m)) := by
    have h1 : -Real.sqrt (m * L) * (k : ℝ) / γ₄ = -(Real.sqrt (m * L) / γ₄) * (k : ℝ) := by ring
    rw [h1, show γ₄ = 2 * (1 + δ) * L from rfl, hratio]
    ring
  rw [hexp_eq] at h2
  have hcoef : (1 / (2 * m)) * ((γ₄ / (1 / 2)) * e1 *
        Real.exp (-(k : ℝ) / (2 * (1 + δ) * Real.sqrt (L / m)))) =
      (2 * (1 + δ) * L / m) * e1 *
        Real.exp (-(k : ℝ) / (2 * (1 + δ) * Real.sqrt (L / m))) := by
    dsimp only [γ₄]; field_simp [hm.ne']
  linarith

end Theorem51

/-! ### Section 2: Non-Vacuity Witness for Theorem 5.1 -/

section Witness

private lemma bool_ind_decomp {E : Type*} [AddCommMonoid E] (h : Bool → E) :
    h = ({true} : Set Bool).indicator (fun _ ↦ h true) +
      ({false} : Set Bool).indicator (fun _ ↦ h false) := by
  ext b; cases b <;> simp

private lemma stronglyMeasurable_top_bool {E : Type*} [NormedAddCommGroup E] (h : Bool → E) :
    StronglyMeasurable[⊤] h := by
  have ht : MeasurableSet[⊤] ({true} : Set Bool) := trivial
  have hf : MeasurableSet[⊤] ({false} : Set Bool) := trivial
  exact bool_ind_decomp h ▸ (stronglyMeasurable_const.indicator ht).add
    (stronglyMeasurable_const.indicator hf)

private lemma memLp_two_bool {E : Type*} [NormedAddCommGroup E]
    (μ : @Measure Bool ⊤) [IsFiniteMeasure μ] (h : Bool → E) : MemLp h 2 μ := by
  let : MeasurableSpace Bool := ⊤
  have ht : MeasurableSet ({true} : Set Bool) := trivial
  have hf : MeasurableSet ({false} : Set Bool) := trivial
  exact bool_ind_decomp h ▸ ((memLp_const (h true)).indicator ht.nullMeasurableSet).add
    ((memLp_const (h false)).indicator hf.nullMeasurableSet)

private lemma integral_rademacher_bool {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (h : Bool → F) :
    ∫ b, h b ∂((2⁻¹ : ℝ≥0∞) • (@Measure.dirac Bool ⊤ true + @Measure.dirac Bool ⊤ false)) =
      (2⁻¹ : ℝ) • (h true + h false) := by
  let : MeasurableSpace Bool := ⊤
  rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_dirac, integral_dirac]
  simp

/-- Positive non-vacuity witness on any nontrivial real Hilbert space `E` for Theorem 5.1
(`ada_tail_averaging`): with `m = L = 1`, `δ = 0`, `α = 1 = √(m * L)`, `f = adaQuadReg 1 0`,
and Rademacher noise of variance `σ_sq = ‖v₀‖ ^ 2 > 0`, all hypotheses of `ada_tail_averaging`
hold simultaneously and produce the global horizon-free rate for all `k ≥ 1`. -/
theorem exists_nontrivial_ada_tail_averaging {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] :
    ∃ (μ : @Measure Bool ⊤) (_ : IsProbabilityMeasure μ)
      (𝒢 : Filtration ℕ (⊤ : MeasurableSpace Bool))
      (f : E → ℝ) (g : E → E) (m L δ σ_sq α : ℝ)
      (a η : ℕ → ℝ) (x y : ℕ → Bool → E) (ε : ℕ → E → Bool → E),
      0 < m ∧ m ≤ L ∧ 0 ≤ δ ∧ 0 < σ_sq ∧ 0 < α ∧ α ≤ Real.sqrt (m * L) ∧
      StrongConvexOn Set.univ m f ∧ TauCeti.HasLipschitzGrad L f g ∧ g 0 = 0 ∧
      IsFilteredZeroMeanNoise μ 𝒢 (fun j ↦ x (j + 1)) (fun j ↦ ε (j + 1)) ∧
      SatisfiesAdaptedGrowthCondition μ g (fun j ↦ x (j + 2)) (fun j ↦ ε (j + 2)) δ σ_sq ∧
      MemLp (x 1) 2 μ ∧ 0 < a 1 ∧ (∀ i ≥ 1, 0 ≤ a i) ∧
      (∀ j ≥ 1, η (j + 1) = horizonFreeStep α (Real.sqrt (m * L)) (2 * (1 + δ) * L) j) ∧
      (∀ j ≥ 1, (a (j + 1) / adaWeightSum a (j + 1)) ^ 2 = m * L * (η (j + 1)) ^ 2) ∧
      (∀ j ≥ 2, ∀ b,
        x j b = (adaWeightSum a (j - 1) / adaWeightSum a j) • y (j - 1) b +
          (a j / adaWeightSum a j) • adaConjGrad m 0 a 0 (fun i ↦ x i b) j
            (adaDualPoint a g (fun i ↦ x i b) (fun i ↦ ε i (x i b) b) (j - 1))) ∧
      (∀ j ≥ 1, ∀ b, y j b = x j b - η j • (g (x j b) + ε j (x j b) b)) ∧
      (∃ C > 0, ∀ k ≥ 1,
        ∫ b, (f (weightedIterateAvg (horizonFreeWeight α (2 * (1 + δ) * L) k)
            (fun t ↦ x (t + 1) b) k) - f 0) ∂μ ≤
          C * (Real.exp (-(k : ℝ) / (2 * (1 + δ) * Real.sqrt (L / m))) +
            (Real.log (k : ℝ) / (k : ℝ)) * σ_sq)) := by
  let : MeasurableSpace Bool := ⊤
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let μ : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)
  have hprob : IsProbabilityMeasure μ :=
    ⟨(show μ univ = 2 * 2⁻¹ by simp [μ, ← two_mul]).trans
      (ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top)⟩
  let 𝒢 : Filtration ℕ (⊤ : MeasurableSpace Bool) :=
    { seq := fun k ↦ if k ≤ 1 then ⊥ else ⊤
      mono' := fun _ _ _ ↦ by dsimp only; split_ifs <;> first | exact le_rfl | exact bot_le | omega
      le' := fun _ ↦ le_top }
  let f : E → ℝ := adaQuadReg 1 0
  let g : E → E := adaQuadRegGrad 1 0
  let η : ℕ → ℝ := fun j ↦ if j = 0 then 0 else if j = 1 then 1 / 2 else
    horizonFreeStep 1 (Real.sqrt (1 * 1)) (2 * (1 + 0) * 1) (j - 1)
  have hη_spec : ∀ j ≥ 1,
      η (j + 1) = horizonFreeStep 1 (Real.sqrt (1 * 1)) (2 * (1 + 0) * 1) j := fun j hj ↦ by
    have h0 : j + 1 ≠ 0 := by omega
    have h1 : j + 1 ≠ 1 := by omega
    simp only [η, h0, h1, ↓reduceIte, Nat.add_sub_cancel]
  have hη_bd : ∀ j ≥ 1, 0 < η (j + 1) ∧ η (j + 1) ≤ 1 / (2 * (1 + 0) * 1) := fun j hj ↦ by
    rw [hη_spec j hj]
    exact ⟨horizonFreeStep_pos (by norm_num) (by norm_num) hj,
      horizonFreeStep_le_inv (by norm_num) (by norm_num) j⟩
  let a : ℕ → ℝ := adaScheduleWeight (fun j ↦ Real.sqrt (1 * 1) * η j)
  obtain ⟨ha1, _, ha_nn, hcouple⟩ := adaScheduleWeight_coupled_all
    (m := 1) (L := 1) (δ := 0) zero_lt_one le_rfl le_rfl hη_bd
  let ε : ℕ → E → Bool → E := fun k _ b ↦ if k = 2 then (if b then v₀ else -v₀) else 0
  let stepFn : ℕ → E × E × E × E → Bool → E × E × E × E
    | 0, _, b => (v₀, v₀ - η 1 • (g v₀ + ε 1 v₀ b), -(a 1 • (g v₀ + ε 1 v₀ b)), (a 1 * 1) • v₀)
    | n + 1, p, b =>
      let k := n + 2
      let xk := (adaWeightSum a k * adaModulus 1 0 a k - (a k) ^ 2 * 1)⁻¹ •
        ((adaWeightSum a (n + 1) * adaModulus 1 0 a k) • p.2.1 + a k • (p.2.2.1 + p.2.2.2))
      (xk, xk - η k • (g xk + ε k xk b), p.2.2.1 - a k • (g xk + ε k xk b),
        p.2.2.2 + (a k * 1) • xk)
  let st : ℕ → Bool → E × E × E × E := fun k b ↦ Nat.rec (0, 0, 0, 0) (fun j p ↦ stepFn j p b) k
  let x : ℕ → Bool → E := fun k b ↦ (st k b).1
  let y : ℕ → Bool → E := fun k b ↦ (st k b).2.1
  have hst_inv : ∀ k b,
      (st k b).2.2.1 = adaDualPoint a g (fun i ↦ x i b) (fun i ↦ ε i (x i b) b) k ∧
      (st k b).2.2.2 = ∑ i ∈ Finset.Icc 1 k, (a i * 1) • x i b := fun k b ↦ by
    induction k with
    | zero => simp [st, adaDualPoint_zero]
    | succ n ih =>
      rcases n with _ | n
      · simp [st, stepFn, x, adaDualPoint_def]
      · refine ⟨?_, ?_⟩
        · rw [adaDualPoint_eq_sub_of_one_le a g _ _ (k := n + 2) (by omega),
            show n + 2 - 1 = n + 1 by omega, ← ih.1]
        · rw [Finset.sum_Icc_succ_top (by omega), ← ih.2]
  have hx_step : ∀ j ≥ 2, ∀ b,
      x j b = (adaWeightSum a (j - 1) / adaWeightSum a j) • y (j - 1) b +
        (a j / adaWeightSum a j) • adaConjGrad 1 0 a 0 (fun i ↦ x i b) j
          (adaDualPoint a g (fun i ↦ x i b) (fun i ↦ ε i (x i b) b) (j - 1)) := fun j hj b ↦ by
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j - 2, by omega⟩
    have hA : 0 < adaWeightSum a (n + 2) :=
      adaWeightSum_pos (by omega) ha1 fun i hi ↦ ha_nn i (Finset.mem_Icc.mp hi).1
    have hM : 0 < adaModulus 1 0 a (n + 2) := by rw [adaModulus_apply, add_zero, mul_one]; exact hA
    have hD : adaWeightSum a (n + 2) * adaModulus 1 0 a (n + 2) - (a (n + 2)) ^ 2 * 1 ≠ 0 :=
      ((adaImplicitDenom_eq_and_pos 1 0 a (n + 2)).2.1 (by omega) ha1
        (fun i hi ↦ ha_nn i (Finset.mem_Icc.mp hi).1) zero_lt_one le_rfl).ne'
    exact (ada_implicit_step_iff (m := 1) (m0 := 0) (a := a) (x0 := (0 : E))
      (x := fun i ↦ x i b) (y := fun i ↦ y i b)
      (z := fun i ↦ adaDualPoint a g (fun l ↦ x l b) (fun l ↦ ε l (x l b) b) i)
      (k := n + 2) (by omega) hA.ne' hM.ne' hD).mpr (by
        simp only [x, y, st, stepFn, adaExplicitStep_def, show n + 2 - 1 = n + 1 by omega,
          smul_zero, add_zero, (hst_inv (n + 1) b).1, (hst_inv (n + 1) b).2])
  have hy_step : ∀ j ≥ 1, ∀ b, y j b = x j b - η j • (g (x j b) + ε j (x j b) b) := fun j hj b ↦ by
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    cases n <;> rfl
  have hnoise : IsFilteredZeroMeanNoise μ 𝒢 (fun j ↦ x (j + 1)) (fun j ↦ ε (j + 1)) := by
    rw [isFilteredZeroMeanNoise_iff]; intro j; rcases j with _ | _ | j2
    · exact ⟨stronglyMeasurable_const, stronglyMeasurable_zero, MemLp.zero, by
        change μ[(0 : Bool → E) | 𝒢 0] =ᵐ[μ] 0; rw [condExp_zero]⟩
    · have hx2 : x 2 = fun _ ↦ x 2 true := funext fun b ↦ by cases b <;> rfl
      refine ⟨hx2 ▸ stronglyMeasurable_const, stronglyMeasurable_top_bool _,
        memLp_two_bool μ _, ?_⟩
      change μ[fun b : Bool ↦ if b then v₀ else -v₀ | ⊥] =ᵐ[μ] 0
      rw [condExp_bot, integral_rademacher_bool]; simp; rfl
    · refine ⟨?_, stronglyMeasurable_zero, MemLp.zero, by
        change μ[(0 : Bool → E) | 𝒢 (j2 + 2)] =ᵐ[μ] 0; rw [condExp_zero]⟩
      change StronglyMeasurable[𝒢 (j2 + 2)] (x (j2 + 3))
      rw [show 𝒢 (j2 + 2) = ⊤ by simp [𝒢]]
      exact stronglyMeasurable_top_bool _
  have hgc : SatisfiesAdaptedGrowthCondition μ g (fun j ↦ x (j + 2)) (fun j ↦ ε (j + 2))
      0 (‖v₀‖ ^ 2) := by
    rw [satisfiesAdaptedGrowthCondition_iff]; intro j
    refine ⟨(memLp_two_bool μ _).integrable_norm_pow two_ne_zero, ?_⟩
    rcases j with _ | j'
    · have heq : (fun b ↦ ‖ε 2 (x 2 b) b‖ ^ 2) = fun _ ↦ ‖v₀‖ ^ 2 := by
        ext b; cases b <;> simp [ε]
      rw [heq, integral_const, probReal_univ, one_smul, zero_mul, zero_add]
    · have h0 : (fun b ↦ ‖ε (j' + 3) (x (j' + 3) b) b‖ ^ 2) = fun _ ↦ 0 := by
        ext b; simp [ε]
      rw [h0, integral_zero, zero_mul, zero_add]
      exact sq_nonneg ‖v₀‖
  have hσ_pos : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀)
  have hf_sc : StrongConvexOn Set.univ 1 f := strongConvexOn_adaQuadReg 1 0
  have hf_sm : TauCeti.HasLipschitzGrad 1 f g := hasLipschitzGrad_adaQuadReg zero_le_one 0
  have hg0 : g 0 = 0 := by simp [g, adaQuadRegGrad_apply]
  have hthm := ada_tail_averaging (μ := μ) (𝒢 := 𝒢) (m := 1) (L := 1) (m0 := 0) (δ := 0)
    (σ_sq := ‖v₀‖ ^ 2) (α := 1) (x_star := (0 : E)) (x0 := (0 : E))
    zero_lt_one le_rfl le_rfl le_rfl hσ_pos zero_lt_one (by norm_num)
    hf_sc hf_sm hg0 hnoise hgc (memLp_two_bool μ (x 1)) ha1 ha_nn hη_spec hcouple hx_step hy_step
  exact ⟨μ, hprob, 𝒢, f, g, 1, 1, 0, ‖v₀‖ ^ 2, 1, a, η, x, y, ε,
    zero_lt_one, le_rfl, le_rfl, hσ_pos, zero_lt_one, by norm_num,
    hf_sc, hf_sm, hg0, hnoise, hgc, memLp_two_bool μ (x 1), ha1, ha_nn, hη_spec, hcouple,
    hx_step, hy_step, hthm⟩

end Witness

end Papers.arxiv_2006_06782

end
