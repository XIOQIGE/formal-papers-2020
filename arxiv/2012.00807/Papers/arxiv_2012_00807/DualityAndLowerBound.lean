module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Chinot, Matthias Löffler, Sara van
   de Geer, "On the robustness of minimum norm interpolators and regularized empirical risk
   minimizers", arXiv:2012.00807, https://arxiv.org/abs/2012.00807, DOI:
   https://doi.org/10.1214/22-aos2190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_00807.Defs

import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance

/-!
# Small-Ball Paley–Zygmund Lemma, Strong Duality, and Adversarial Minimax Lower Bound

Proves the three structural results of Section 2 outside the empirical-process small-ball theorem:

- **$L_4$-$L_2$ small-ball implication** (`hasSmallBall_of_l4_le_l2`,
  `hasSmallBall_of_l4_le_l2_of_nondegenerate`) via the Paley–Zygmund inequality with the sharp
  factor `(1 - κ ^ 2) ^ 2 / B ^ 4`, paired with a concrete counterexample to the un-squared
  factor `(1 - κ ^ 2) / B ^ 4` (`exists_l4_le_l2_counterexample_linear_paley`).
- **Strong Lagrangian duality** for the minimum norm noise interpolator
  (`noiseInterpolator_norm_eq_sSup`, `noiseInterpolator_norm_bounds`).
- **Adversarial minimax lower bound** (`minimax_adversarial_lower_bound`) at threshold
  `ε ^ 2 / 32`, paired with a concrete counterexample at threshold `ε ^ 2 / 16`
  (`exists_prop_lower_bd_counterexample`).

## Main declarations

- `Papers.arxiv_2012_00807.hasSmallBall_of_l4_le_l2`,
  `Papers.arxiv_2012_00807.hasSmallBall_of_l4_le_l2_of_nondegenerate`,
  `Papers.arxiv_2012_00807.exists_l4_le_l2_counterexample_linear_paley`.
- `Papers.arxiv_2012_00807.noiseInterpolator_norm_eq_sSup`,
  `Papers.arxiv_2012_00807.noiseInterpolator_norm_bounds`.
- `Papers.arxiv_2012_00807.minimax_adversarial_lower_bound`,
  `Papers.arxiv_2012_00807.exists_prop_lower_bd_counterexample`.

## Source correspondence

Corresponds to `L1Interpolation.tex` (`arXiv:2012.00807`):
-  (`lines 286–291`): `hasSmallBall_of_l4_le_l2`,
  `hasSmallBall_of_l4_le_l2_of_nondegenerate`, `exists_l4_le_l2_counterexample_linear_paley`.
-  (`lines 363–374`, proof `lines 764–805`):
  `noiseInterpolator_norm_eq_sSup`, `noiseInterpolator_norm_bounds`.
-  (`lines 431–436`, proof `lines 1216–1241`):
  `minimax_adversarial_lower_bound`, `exists_prop_lower_bd_counterexample`.

## Formalization Notes

1. In  (`L1Interpolation.tex` line 287), the small-ball probability bound
   is stated with `(1 - κ ^ 2) / B ^ 4` rather than the Paley–Zygmund factor
   `(1 - κ ^ 2) ^ 2 / B ^ 4`. `hasSmallBall_of_l4_le_l2` proves the squared bound and
   `exists_l4_le_l2_counterexample_linear_paley` refutes the un-squared factor.
2. In  (`L1Interpolation.tex` line 434), the minimax threshold is stated
   as `ε ^ 2 / 16` under `‖⟨h₁, X⟩‖_{L₂(μ)}² = ε² / 8`. Because `(a + b)² ≤ 2(a² + b²)`, the
   midpoint estimator `h̃ ≡ h₁ / 2` attains `predNormSq = ε² / 32 < ε² / 16` for both `0` and
   `h₁`. `minimax_adversarial_lower_bound` proves the lower bound `3 / 8` at threshold `ε² / 32`,
   and `exists_prop_lower_bd_counterexample` refutes threshold `ε² / 16`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2012_00807

/-! ### Lemma 2.1: $L_4$-$L_2$ Small-Ball Implication and Linear-Factor Counterexample -/
section SmallBallPaley

private lemma memLp_sq_of_memLp_four {H : Type*} [MeasurableSpace H] {μ : Measure H} {f : H → ℝ}
    (hf : MemLp f 4 μ) : MemLp (fun x ↦ f x ^ 2) 2 μ := by
  have : ENNReal.HolderTriple 4 4 2 := by
    refine ⟨?_⟩
    have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [h4, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← two_mul,
      ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  exact (hf.mul hf).ae_eq (.of_forall fun x ↦ by simp [sq])

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]

/-- **$L_4$-$L_2$ hypercontractivity implies the small-ball condition** (repaired Paley–Zygmund
bound): if `1 ≤ B`, `⟨h, ·⟩ ∈ L⁴(μ)`, and `‖⟨h, X⟩‖_{L₄(μ)} ≤ B ‖⟨h, X⟩‖_{L₂(μ)}` for all
`h : H`, then `HasSmallBall μ κ ((1 - κ ^ 2) ^ 2 / B ^ 4)` for every `κ ∈ [0, 1]`. -/
theorem hasSmallBall_of_l4_le_l2 {μ : Measure H} [IsProbabilityMeasure μ] {B : ℝ} (hB : 1 ≤ B)
    (hmem : ∀ h : H, MemLp (fun x ↦ ⟪h, x⟫_ℝ) 4 μ)
    (hl4 : ∀ h : H, l4Norm μ h ≤ B * predNorm μ h)
    {κ : ℝ} (hκ : κ ∈ Set.Icc (0 : ℝ) 1) :
    HasSmallBall μ κ ((1 - κ ^ 2) ^ 2 / B ^ 4) := by
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  rw [hasSmallBall_iff]
  intro h
  rcases eq_or_lt_of_le (predNormSq_nonneg μ h) with h0 | hpos
  · have hpred0 : predNorm μ h = 0 := by rw [predNorm_def, ← h0, Real.sqrt_zero]
    have hset : {x : H | κ * predNorm μ h ≤ |⟪x, h⟫_ℝ|} = Set.univ := by ext x; simp [hpred0]
    rw [hset, probReal_univ, div_le_one (pow_pos hBpos 4)]
    have hκ0 : 0 ≤ 1 - κ ^ 2 := by nlinarith [hκ.1, hκ.2]
    have hκ1 : 1 - κ ^ 2 ≤ 1 := by nlinarith [sq_nonneg κ]
    have hκ_le : (1 - κ ^ 2) ^ 2 ≤ 1 := by nlinarith
    exact hκ_le.trans (one_le_pow₀ hB)
  · have hZ_mem : MemLp (fun x ↦ ⟪h, x⟫_ℝ ^ 2) 2 μ := memLp_sq_of_memLp_four (hmem h)
    have hZ_nn : 0 ≤ᵐ[μ] fun x ↦ ⟪h, x⟫_ℝ ^ 2 := Filter.Eventually.of_forall fun _ ↦ sq_nonneg _
    have hpz := ProbabilityTheory.paley_zygmund_ge hZ_mem hZ_nn
      (by rwa [← predNormSq_def]) (sq_nonneg κ) (by nlinarith [hκ.1, hκ.2])
    have hset : {x : H | κ ^ 2 * ∫ y, ⟪h, y⟫_ℝ ^ 2 ∂μ ≤ ⟪h, x⟫_ℝ ^ 2} =
        {x : H | κ * predNorm μ h ≤ |⟪x, h⟫_ℝ|} := by
      ext x
      simp only [Set.mem_ofPred_eq, real_inner_comm x h]
      have hsq : κ ^ 2 * ∫ y, ⟪h, y⟫_ℝ ^ 2 ∂μ = (κ * predNorm μ h) ^ 2 := by
        rw [mul_pow, predNorm_sq, predNormSq_def]
      rw [hsq, real_inner_comm h x, ← sq_abs ⟪h, x⟫_ℝ]
      exact ⟨fun hle ↦ le_of_sq_le_sq hle (abs_nonneg _),
        fun hle ↦ pow_le_pow_left₀ (mul_nonneg hκ.1 (predNorm_nonneg μ h)) hle 2⟩
    rw [hset] at hpz
    have h4 : ∫ x, (⟪h, x⟫_ℝ ^ 2) ^ 2 ∂μ = l4Norm μ h ^ 4 := by
      rw [l4Norm_pow_four]; congr 1; ext x; ring
    have h4_le : l4Norm μ h ^ 4 ≤ B ^ 4 * (∫ x, ⟪h, x⟫_ℝ ^ 2 ∂μ) ^ 2 := by
      calc l4Norm μ h ^ 4 ≤ (B * predNorm μ h) ^ 4 :=
            pow_le_pow_left₀ (l4Norm_nonneg μ h) (hl4 h) 4
        _ = B ^ 4 * (predNorm μ h ^ 2) ^ 2 := by ring
        _ = B ^ 4 * (∫ x, ⟪h, x⟫_ℝ ^ 2 ∂μ) ^ 2 := by rw [predNorm_sq, predNormSq_def]
    have h4_pos : 0 < ∫ x, (⟪h, x⟫_ℝ ^ 2) ^ 2 ∂μ :=
      ProbabilityTheory.integral_sq_pos_of_integral_pos hZ_mem (by rwa [← predNormSq_def])
    rw [h4] at hpz h4_pos
    have hbound : (1 - κ ^ 2) ^ 2 / B ^ 4 ≤
        (1 - κ ^ 2) ^ 2 * (∫ x, ⟪h, x⟫_ℝ ^ 2 ∂μ) ^ 2 / l4Norm μ h ^ 4 := by
      rw [div_le_div_iff₀ (pow_pos hBpos 4) h4_pos]
      nlinarith [mul_le_mul_of_nonneg_left h4_le (sq_nonneg (1 - κ ^ 2))]
    exact hbound.trans hpz

/-- Whenever `μ` has at least one direction `h₀` with `0 < predNormSq μ h₀`, any `B > 0`
satisfying `l4Norm μ h₀ ≤ B * predNorm μ h₀` automatically satisfies `1 ≤ B`, so
`hasSmallBall_of_l4_le_l2` applies directly. -/
theorem hasSmallBall_of_l4_le_l2_of_nondegenerate {μ : Measure H} [IsProbabilityMeasure μ]
    {B : ℝ} (hB : 0 < B) (hmem : ∀ h : H, MemLp (fun x ↦ ⟪h, x⟫_ℝ) 4 μ)
    (hl4 : ∀ h : H, l4Norm μ h ≤ B * predNorm μ h)
    (hnondeg : ∃ h₀ : H, 0 < predNormSq μ h₀)
    {κ : ℝ} (hκ : κ ∈ Set.Icc (0 : ℝ) 1) :
    HasSmallBall μ κ ((1 - κ ^ 2) ^ 2 / B ^ 4) := by
  obtain ⟨h₀, hh₀⟩ := hnondeg
  have hZ_mem : MemLp (fun x ↦ ⟪h₀, x⟫_ℝ ^ 2) 2 μ := memLp_sq_of_memLp_four (hmem h₀)
  have hvar : 0 ≤ ∫ x, (⟪h₀, x⟫_ℝ ^ 2) ^ 2 ∂μ - (∫ x, ⟪h₀, x⟫_ℝ ^ 2 ∂μ) ^ 2 := by
    have h1 := variance_nonneg (fun x ↦ ⟪h₀, x⟫_ℝ ^ 2) μ
    rwa [variance_eq_sub hZ_mem] at h1
  have h4 : ∫ x, (⟪h₀, x⟫_ℝ ^ 2) ^ 2 ∂μ = l4Norm μ h₀ ^ 4 := by
    rw [l4Norm_pow_four]; congr 1; ext x; ring
  have h4_le : l4Norm μ h₀ ^ 4 ≤ B ^ 4 * (predNormSq μ h₀) ^ 2 := by
    calc l4Norm μ h₀ ^ 4 ≤ (B * predNorm μ h₀) ^ 4 :=
          pow_le_pow_left₀ (l4Norm_nonneg μ h₀) (hl4 h₀) 4
      _ = B ^ 4 * (predNorm μ h₀ ^ 2) ^ 2 := by ring
      _ = B ^ 4 * (predNormSq μ h₀) ^ 2 := by rw [predNorm_sq]
  have hB4 : (1 : ℝ) ≤ B ^ 4 := by
    rw [h4] at hvar; rw [predNormSq_def] at *
    have hsq_pos : 0 < (∫ x, ⟪h₀, x⟫_ℝ ^ 2 ∂μ) ^ 2 := sq_pos_of_pos hh₀
    nlinarith
  have hB1 : 1 ≤ B := by
    by_contra hlt; push Not at hlt
    have hlt2 : B ^ 2 < 1 := by nlinarith [sq_nonneg B, hB]
    have hlt4 : B ^ 4 < 1 := by nlinarith [sq_nonneg B, sq_nonneg (B ^ 2)]
    linarith
  exact hasSmallBall_of_l4_le_l2 hB1 hmem hl4 hκ

/-- **Counterexample to the un-squared Paley–Zygmund factor `(1 - κ ^ 2) / B ^ 4`** stated in
`L1Interpolation.tex` line 287: on `H = ℝ` with symmetric four-point law
`μ = 0.45 (δ₁ + δ₋₁) + 0.05 (δ_{√10} + δ_{-√10})`, `B = (1090 / 361)^(1/4) ≥ 1`, and
`κ = √(3/5)`, `μ` is non-degenerate (`0 < predNormSq μ 1`), every `h : ℝ` satisfies
`l4Norm μ h ≤ B * predNorm μ h` (and hence the repaired bound
`HasSmallBall μ κ ((1 - κ ^ 2) ^ 2 / B ^ 4)`), yet
`μ.real {x | κ * predNorm μ 1 ≤ |⟪x, 1⟫_ℝ|} = 1 / 10 < (1 - κ ^ 2) / B ^ 4 = 722 / 5450`. -/
theorem exists_l4_le_l2_counterexample_linear_paley :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (B : ℝ) (κ : ℝ),
      1 ≤ B ∧ 0 < predNormSq μ 1 ∧ κ ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ h : ℝ, MemLp (fun x : ℝ ↦ ⟪h, x⟫_ℝ) 4 μ) ∧
      (∀ h : ℝ, l4Norm μ h ≤ B * predNorm μ h) ∧
      HasSmallBall μ κ ((1 - κ ^ 2) ^ 2 / B ^ 4) ∧
      ¬ HasSmallBall μ κ ((1 - κ ^ 2) / B ^ 4) := by
  let a : ℝ := Real.sqrt 10
  have ha_sq : a ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have ha_four : a ^ 4 = 100 := by
    calc a ^ 4 = (a ^ 2) ^ 2 := by ring
      _ = 100 := by rw [ha_sq]; norm_num
  let μ : Measure ℝ :=
    ENNReal.ofReal (9 / 20) • Measure.dirac (1 : ℝ) +
    ENNReal.ofReal (9 / 20) • Measure.dirac (-1 : ℝ) +
    ENNReal.ofReal (1 / 20) • Measure.dirac a +
    ENNReal.ofReal (1 / 20) • Measure.dirac (-a)
  have hμ_prob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hint_pt : ∀ (c : ℝ) (p : ℝ) (f : ℝ → ℝ),
      Integrable f (ENNReal.ofReal c • Measure.dirac p) := fun _ _ _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint : ∀ f : ℝ → ℝ, Integrable f μ := fun f ↦
    (((hint_pt _ _ f).add_measure (hint_pt _ _ f)).add_measure
      (hint_pt _ _ f)).add_measure (hint_pt _ _ f)
  have hint_eval : ∀ f : ℝ → ℝ,
      ∫ x, f x ∂μ = (9 / 20) * f 1 + (9 / 20) * f (-1) + (1 / 20) * f a + (1 / 20) * f (-a) := by
    intro f; simp only [μ]
    rw [integral_add_measure
        (((hint_pt _ _ f).add_measure (hint_pt _ _ f)).add_measure (hint_pt _ _ f)) (hint_pt _ _ f),
      integral_add_measure ((hint_pt _ _ f).add_measure (hint_pt _ _ f)) (hint_pt _ _ f),
      integral_add_measure (hint_pt _ _ f) (hint_pt _ _ f),
      integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    simp [smul_eq_mul]
  have hpred : ∀ h : ℝ, predNormSq μ h = (19 / 10) * h ^ 2 := by
    intro h; rw [predNormSq_def, hint_eval]; simp only [RCLike.inner_apply, conj_trivial]
    nlinarith [ha_sq]
  have hl4_eval : ∀ h : ℝ, ∫ x : ℝ, ⟪h, x⟫_ℝ ^ 4 ∂μ = (109 / 10) * h ^ 4 := by
    intro h; rw [hint_eval]; simp only [RCLike.inner_apply, conj_trivial]
    have hpow : (a * h) ^ 4 = 100 * h ^ 4 := by rw [mul_pow, ha_four]
    have hpow_neg : (-a * h) ^ 4 = 100 * h ^ 4 := by
      calc (-a * h) ^ 4 = (a * h) ^ 4 := by ring
        _ = 100 * h ^ 4 := hpow
    have h1p : (1 * h) ^ 4 = h ^ 4 := by ring
    have hm1p : (-1 * h) ^ 4 = h ^ 4 := by ring
    linarith
  let B : ℝ := ((1090 : ℝ) / 361) ^ ((1 : ℝ) / 4)
  have hB_ge1 : 1 ≤ B := Real.one_le_rpow (by norm_num) (by norm_num)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
  have hB4 : B ^ 4 = 1090 / 361 := by
    dsimp [B]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1090 / 361)]
    norm_num
  have hpred1_pos : 0 < predNormSq μ 1 := by rw [hpred 1]; norm_num
  let κ : ℝ := Real.sqrt (3 / 5)
  have hκ_sq : κ ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)
  have hκ_mem : κ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, by rw [Real.sqrt_le_one]; norm_num⟩
  have hmem : ∀ h : ℝ, MemLp (fun x : ℝ ↦ ⟪h, x⟫_ℝ) 4 μ := by
    intro h
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ ⟪h, x⟫_ℝ) μ :=
      (continuous_const.inner continuous_id).aestronglyMeasurable
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hmeas]
    have hfin : Integrable (fun x : ℝ ↦ ‖⟪h, x⟫_ℝ‖ ^ (4 : ℕ)) μ := hint _
    have hfin' : ∫⁻ x : ℝ, (‖⟪h, x⟫_ℝ‖ₑ) ^ (4 : ℝ) ∂μ < ⊤ := by
      have hf := hfin.hasFiniteIntegral
      simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs, abs_pow,
        abs_abs, ENNReal.ofReal_pow (abs_nonneg _)] at hf
      simpa only [Real.eNorm_eq_ofReal_abs,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast] using hf
    simpa using hfin'
  have hl4 : ∀ h : ℝ, l4Norm μ h ≤ B * predNorm μ h := by
    intro h
    have h4_eq : l4Norm μ h ^ 4 = (B * predNorm μ h) ^ 4 := by
      rw [l4Norm_pow_four, hl4_eval, mul_pow, hB4,
        show predNorm μ h ^ 4 = (predNorm μ h ^ 2) ^ 2 by ring, predNorm_sq, hpred]; ring
    by_contra hlt; push Not at hlt
    have hstrict := pow_lt_pow_left₀ (n := 4) hlt (mul_nonneg hB_pos.le (predNorm_nonneg μ h))
      (by norm_num)
    linarith [h4_eq, hstrict]
  refine ⟨μ, hμ_prob, B, κ, hB_ge1, hpred1_pos, hκ_mem, hmem, hl4,
    hasSmallBall_of_l4_le_l2 hB_ge1 hmem hl4 hκ_mem, ?_⟩
  · intro hsb
    have h1 := (hasSmallBall_iff μ κ ((1 - κ ^ 2) / B ^ 4)).mp hsb (1 : ℝ)
    have hpred1 : predNorm μ (1 : ℝ) = Real.sqrt (19 / 10) := by
      rw [predNorm_def, hpred 1]; norm_num
    have hprod : (κ * predNorm μ (1 : ℝ)) ^ 2 = 57 / 50 := by
      rw [hpred1, mul_pow, hκ_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 19 / 10)]; norm_num
    have hnn : 0 ≤ κ * predNorm μ (1 : ℝ) := mul_nonneg (Real.sqrt_nonneg _) (predNorm_nonneg μ 1)
    have hthresh : 1 < κ * predNorm μ (1 : ℝ) := by nlinarith
    have ha_ge : κ * predNorm μ (1 : ℝ) ≤ a := by nlinarith [ha_sq, Real.sqrt_nonneg 10]
    let E : Set ℝ := {x : ℝ | κ * predNorm μ (1 : ℝ) ≤ |⟪x, (1 : ℝ)⟫_ℝ|}
    have hE_meas : MeasurableSet E :=
      measurableSet_le measurable_const
        (continuous_abs.comp (continuous_id.inner continuous_const)).measurable
    have h1_not : (1 : ℝ) ∉ E := by
      simpa [E, RCLike.inner_apply, conj_trivial] using not_le.mpr hthresh
    have hm1_not : (-1 : ℝ) ∉ E := by
      simpa [E, RCLike.inner_apply, conj_trivial] using not_le.mpr hthresh
    have ha_mem : a ∈ E := by
      simpa [E, RCLike.inner_apply, conj_trivial,
        show |a| = a from abs_of_nonneg (Real.sqrt_nonneg 10)] using ha_ge
    have hma_mem : -a ∈ E := by
      simpa [E, RCLike.inner_apply, conj_trivial,
        show |a| = a from abs_of_nonneg (Real.sqrt_nonneg 10)] using ha_ge
    have hμE : μ.real E = 1 / 10 := by
      rw [measureReal_def]
      simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        Measure.dirac_apply' _ hE_meas, Set.indicator_of_notMem h1_not,
        Set.indicator_of_notMem hm1_not, Set.indicator_of_mem ha_mem,
        Set.indicator_of_mem hma_mem, Pi.one_apply, smul_eq_mul, mul_zero, zero_add, mul_one]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    change (1 - κ ^ 2) / B ^ 4 ≤ μ.real E at h1
    rw [hμE, hκ_sq, hB4] at h1
    norm_num at h1

end SmallBallPaley

/-! ### Lemma 2.2: Strong Duality for Minimum Norm Noise Interpolation -/
section NoiseInterpolatorDuality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma linearMap_inner_surjective {n : ℕ} {X : Fin n → H}
    (hX : LinearIndependent ℝ X) :
    Function.Surjective (fun h : H ↦ (WithLp.toLp 2 (fun i : Fin n ↦ ⟪X i, h⟫_ℝ))) := by
  let A : H →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun h ↦ WithLp.toLp 2 (fun i ↦ ⟪X i, h⟫_ℝ)
      map_add' := fun h₁ h₂ ↦ by ext i; simp [inner_add_right]
      map_smul' := fun c h ↦ by ext i; simp [real_inner_smul_right] }
  change Function.Surjective A
  have hrange : LinearMap.range A = ⊤ := by
    by_contra hne
    have : (LinearMap.range A).HasOrthogonalProjection := inferInstance
    obtain ⟨y, hy_notMem⟩ := SetLike.exists_notMem_of_ne_top (LinearMap.range A) hne
    obtain ⟨w, hw_mem, hyw_orth⟩ :=
      Submodule.HasOrthogonalProjection.exists_orthogonal (K := LinearMap.range A) y
    let v := y - w
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr fun heq ↦ hy_notMem (heq ▸ hw_mem)
    have hv_orth : ∀ h : H, ⟪A h, v⟫_ℝ = 0 := fun h ↦
      (Submodule.mem_orthogonal _ v).mp hyw_orth (A h) ⟨h, rfl⟩
    have hv_zero : ∀ h : H, ⟪∑ i, v i • X i, h⟫_ℝ = 0 := by
      intro h
      have hinner : ⟪A h, v⟫_ℝ = 0 := hv_orth h
      have hsum : ⟪A h, v⟫_ℝ = ∑ i, v i * ⟪X i, h⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, A, mul_comm]
      rw [sum_inner]; simp_rw [real_inner_smul_left]; linarith
    have hlin : ∑ i, v i • X i = 0 := inner_self_eq_zero.mp (hv_zero _)
    apply hv_ne; ext i
    exact Fintype.linearIndependent_iff.mp hX v hlin i
  intro y
  have hy : y ∈ LinearMap.range A := by rw [hrange]; trivial
  exact hy

/-- **Strong duality for the minimum norm noise interpolator**: given linearly independent
covariates `X : Fin n → H`, a continuous seminorm `N`, and a minimum-norm noise interpolator
`νHat` of `ξ`,
`N νHat = sup {∑ i, v i * ξ i | dualNorm N (∑ i, v i • X i) ≤ 1}`. -/
theorem noiseInterpolator_norm_eq_sSup {n : ℕ} {N : Seminorm ℝ H} (hN_cont : Continuous N)
    {X : Fin n → H} (hX : LinearIndependent ℝ X) {ξ : Fin n → ℝ} {νHat : H}
    (hν : IsNoiseInterpolator N X ξ νHat) :
    N νHat = sSup {t : ℝ | ∃ v : Fin n → ℝ,
      dualNorm N (∑ i, v i • X i) ≤ 1 ∧
      BddAbove {s : ℝ | ∃ x : H, N x ≤ 1 ∧ s = ⟪∑ i, v i • X i, x⟫_ℝ} ∧
      t = ∑ i, v i * ξ i} := by
  rw [isNoiseInterpolator_iff, isMinNormInterpolator_iff] at hν
  let D : Set ℝ := {t : ℝ | ∃ v : Fin n → ℝ,
    dualNorm N (∑ i, v i • X i) ≤ 1 ∧
    BddAbove {s : ℝ | ∃ x : H, N x ≤ 1 ∧ s = ⟪∑ i, v i • X i, x⟫_ℝ} ∧
    t = ∑ i, v i * ξ i}
  have hD_ne : D.Nonempty := ⟨0, 0, by simp, ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩, by simp⟩
  have hweak : ∀ t ∈ D, t ≤ N νHat := by
    rintro t ⟨v, hv_dual, hv_bdd, rfl⟩
    have hsum : ∑ i, v i * ξ i = ⟪∑ i, v i • X i, νHat⟫_ℝ := by
      rw [sum_inner]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, hν.1 i]
    rw [hsum]; simpa using inner_le_mul_of_dualNorm_le hv_bdd hv_dual νHat
  have hD_bdd : BddAbove D := ⟨N νHat, hweak⟩
  have hle : sSup D ≤ N νHat := csSup_le hD_ne hweak
  suffices hge : N νHat ≤ sSup D from le_antisymm hge hle
  rcases eq_or_lt_of_le (apply_nonneg N νHat) with h0 | hm_pos
  · rw [← h0]
    exact le_csSup hD_bdd ⟨0, by simp, ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩, by simp⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let r : ℝ := N νHat - min (N νHat / 2) (ε / 2)
  have hmin_pos : 0 < min (N νHat / 2) (ε / 2) := lt_min (half_pos hm_pos) (half_pos hε)
  have hr_pos : 0 < r := by
    have hle1 : min (N νHat / 2) (ε / 2) ≤ N νHat / 2 := min_le_left _ _
    dsimp [r]; linarith
  have hr_lt : r < N νHat := by dsimp [r]; linarith
  let A : H →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun h ↦ WithLp.toLp 2 (fun i ↦ ⟪X i, h⟫_ℝ)
      map_add' := fun h₁ h₂ ↦ by ext i; simp [inner_add_right]
      map_smul' := fun c h ↦ by ext i; simp [real_inner_smul_right] }
  have hA_surj : Function.Surjective A := linearMap_inner_surjective hX
  let U : Set H := {h : H | N h < r}
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    have hx' : N x < r := hx
    have hy' : N y < r := hy
    change N (a • x + b • y) < r
    calc N (a • x + b • y) ≤ N (a • x) + N (b • y) := map_add_le_add N _ _
      _ = a * N x + b * N y := by
          rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * r + b * r := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            subst hb1; simpa using hy'
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx' ha_pos)
              (mul_le_mul_of_nonneg_left (le_of_lt hy') hb)
      _ = r := by rw [← add_mul, hab, one_mul]
  let S : Set (EuclideanSpace ℝ (Fin n)) := A '' U
  have hS_conv : Convex ℝ S := hU_conv.linear_image A
  have hS_open : IsOpen S := by
    choose e he using fun i : Fin n ↦ hA_surj (EuclideanSpace.single i 1)
    let R : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] H :=
      { toFun := fun y ↦ ∑ i, y i • e i
        map_add' := fun y₁ y₂ ↦ by simp_rw [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c y ↦ by
          simp_rw [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]; rfl }
    have hAR : ∀ y : EuclideanSpace ℝ (Fin n), A (R y) = y := by
      intro y; ext j
      have hRj : A (R y) = ∑ i, y i • A (e i) := by
        change A (∑ i, y i • e i) = ∑ i, y i • A (e i)
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul A (y i) (e i)
      rw [hRj]
      simp_rw [he, WithLp.ofLp_sum, WithLp.ofLp_smul]
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have hR_cont : Continuous R := LinearMap.continuous_of_finiteDimensional R
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨h₀, hh₀, rfl⟩
    have hh₀' : N h₀ < r := hh₀
    have hopen : IsOpen {w : H | N (h₀ + (w - R (A h₀))) < r} :=
      isOpen_lt (hN_cont.comp (continuous_const.add (continuous_id.sub continuous_const)))
        continuous_const
    have hpre : R ⁻¹' {w : H | N (h₀ + (w - R (A h₀))) < r} ∈ nhds (A h₀) :=
      (hopen.preimage hR_cont).mem_nhds (by simpa using hh₀')
    refine Filter.mem_of_superset hpre fun z hz ↦ ⟨h₀ + (R z - R (A h₀)), hz, ?_⟩
    rw [map_add, map_sub, hAR z, hAR (A h₀)]; abel
  let yξ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ξ
  have hyξ_notMem : yξ ∉ S := by
    rintro ⟨h, hh, hAh⟩
    have hh' : N h < r := hh
    have hinterp : ∀ i, ⟪X i, h⟫_ℝ = ξ i := fun i ↦ congrFun (congrArg WithLp.ofLp hAh) i
    exact not_lt_of_ge (hν.2 h hinterp) (hh'.trans hr_lt)
  obtain ⟨f, hf_sep⟩ := geometric_hahn_banach_open_point hS_conv hS_open hyξ_notMem
  let w : EuclideanSpace ℝ (Fin n) := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f
  have hf_eq : ∀ y : EuclideanSpace ℝ (Fin n), f y = ∑ i, w i * y i := by
    intro y
    have h1 := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin n)) (y := f) (x := y)
    rw [← h1, EuclideanSpace.inner_eq_star_dotProduct]; simp [w, dotProduct, mul_comm]
  have hfyξ_pos : 0 < f yξ := by
    have h0lt := hf_sep 0 ⟨0, by simpa [U] using hr_pos, map_zero A⟩
    simpa using h0lt
  let g : H := ∑ i, w i • X i
  have hg_inner : ∀ h : H, ⟪g, h⟫_ℝ = f (A h) := by
    intro h; rw [hf_eq (A h), sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left]; rfl
  have hg_bound : ∀ h : H, N h ≤ 1 → ⟪g, h⟫_ℝ ≤ f yξ / r := by
    intro h hh
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    let t : ℝ := r / (1 + δ * r / (f yξ + 1))
    have hdenom : 1 < 1 + δ * r / (f yξ + 1) := by
      have : 0 < δ * r / (f yξ + 1) := div_pos (mul_pos hδ hr_pos) (by linarith)
      linarith
    have ht_pos : 0 < t := div_pos hr_pos (by linarith)
    have ht_lt : t < r := (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
    have hth : t • h ∈ U := by
      change N (t • h) < r
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht_pos]
      calc t * N h ≤ t * 1 := mul_le_mul_of_nonneg_left hh ht_pos.le
        _ = t := mul_one t
        _ < r := ht_lt
    have hlt := hf_sep (A (t • h)) ⟨t • h, hth, rfl⟩
    rw [← hg_inner, real_inner_smul_right] at hlt
    have h1 : ⟪g, h⟫_ℝ < f yξ / t := (lt_div_iff₀' ht_pos).mpr hlt
    have h2 : f yξ / t = f yξ / r + δ * (f yξ / (f yξ + 1)) := by
      dsimp [t]; field_simp [hr_pos.ne', (by linarith : f yξ + 1 ≠ 0)]
    have h3 : f yξ / (f yξ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h4 : δ * (f yξ / (f yξ + 1)) < δ := mul_lt_of_lt_one_right hδ h3
    linarith [h1, h2, h4]
  have hg_dual_le : dualNorm N g ≤ f yξ / r :=
    dualNorm_le_of_forall_le hg_bound
  let c : ℝ := r / f yξ
  have hc_pos : 0 < c := div_pos hr_pos hfyξ_pos
  let v : Fin n → ℝ := fun i ↦ c * w i
  have hv_sum : ∑ i, v i • X i = c • g := by simp only [v, g, mul_smul, Finset.smul_sum]
  have hv_dual : dualNorm N (∑ i, v i • X i) ≤ 1 := by
    rw [hv_sum, dualNorm_smul, abs_of_pos hc_pos]
    calc c * dualNorm N g ≤ c * (f yξ / r) := mul_le_mul_of_nonneg_left hg_dual_le hc_pos.le
      _ = 1 := by dsimp [c]; field_simp [hr_pos.ne', hfyξ_pos.ne']
  have hv_bdd : BddAbove {s : ℝ | ∃ x : H, N x ≤ 1 ∧ s = ⟪∑ i, v i • X i, x⟫_ℝ} := by
    refine ⟨c * (f yξ / r), ?_⟩
    rintro s ⟨x, hx, rfl⟩
    rw [hv_sum, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (hg_bound x hx) hc_pos.le
  have hv_val : ∑ i, v i * ξ i = r := by
    have h1 : ∑ i, v i * ξ i = c * ∑ i, w i * ξ i := by
      simp only [v, mul_assoc, ← Finset.mul_sum]
    rw [h1, (hf_eq yξ).symm]
    exact div_mul_cancel₀ _ hfyξ_pos.ne'
  have hr_le : r ≤ sSup D := le_csSup hD_bdd ⟨v, hv_dual, hv_bdd, hv_val.symm⟩
  have hmin_le : min (N νHat / 2) (ε / 2) ≤ ε / 2 := min_le_right _ _
  change N νHat - min (N νHat / 2) (ε / 2) ≤ sSup D at hr_le
  linarith [hr_le, hmin_le]

/-- **Lower and upper bounds on the minimum-norm noise interpolator** (`Lemma 2.2`). -/
theorem noiseInterpolator_norm_bounds {n : ℕ} {N : Seminorm ℝ H} (hN_cont : Continuous N)
    (hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ≤ N x)
    {X : Fin n → H} (hX : LinearIndependent ℝ X) {ξ : Fin n → ℝ} {νHat : H}
    (hν : IsNoiseInterpolator N X ξ νHat) :
    (WithLp.toLp 2 ξ ≠ 0 →
      0 < dualNorm N (∑ i, (ξ i / ‖WithLp.toLp 2 ξ‖) • X i) →
      ‖WithLp.toLp 2 ξ‖ / dualNorm N (∑ i, (ξ i / ‖WithLp.toLp 2 ξ‖) • X i) ≤ N νHat) ∧
    (0 < sInf {t : ℝ | ∃ v : EuclideanSpace ℝ (Fin n),
        ‖v‖ = 1 ∧ t = dualNorm N (∑ i, v i • X i)} →
      N νHat ≤ ‖WithLp.toLp 2 ξ‖ /
        sInf {t : ℝ | ∃ v : EuclideanSpace ℝ (Fin n),
          ‖v‖ = 1 ∧ t = dualNorm N (∑ i, v i • X i)}) := by
  have heq := noiseInterpolator_norm_eq_sSup hN_cont hX hν
  rw [isNoiseInterpolator_iff, isMinNormInterpolator_iff] at hν
  let D : Set ℝ := {t : ℝ | ∃ v : Fin n → ℝ,
    dualNorm N (∑ i, v i • X i) ≤ 1 ∧
    BddAbove {s : ℝ | ∃ x : H, N x ≤ 1 ∧ s = ⟪∑ i, v i • X i, x⟫_ℝ} ∧
    t = ∑ i, v i * ξ i}
  have hD_bdd : BddAbove D := by
    refine ⟨N νHat, ?_⟩
    rintro t ⟨v, hv_dual, hv_bdd, rfl⟩
    have hsum : ∑ i, v i * ξ i = ⟪∑ i, v i • X i, νHat⟫_ℝ := by
      rw [sum_inner]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, hν.1 i]
    rw [hsum]; simpa using inner_le_mul_of_dualNorm_le hv_bdd hv_dual νHat
  constructor
  · intro hξ hd_pos
    let normξ : ℝ := ‖WithLp.toLp 2 ξ‖
    have hnormξ_pos : 0 < normξ := norm_pos_iff.mpr hξ
    let u : Fin n → ℝ := fun i ↦ ξ i / normξ
    let d : ℝ := dualNorm N (∑ i, u i • X i)
    let v : Fin n → ℝ := fun i ↦ u i / d
    have hv_sum : ∑ i, v i • X i = d⁻¹ • ∑ i, u i • X i := by
      simp only [v, div_eq_inv_mul, mul_smul, Finset.smul_sum]
    have hv_dual : dualNorm N (∑ i, v i • X i) ≤ 1 := by
      rw [hv_sum, dualNorm_smul, abs_of_pos (inv_pos.mpr hd_pos), inv_mul_cancel₀ hd_pos.ne']
    have hv_val : ∑ i, v i * ξ i = normξ / d := by
      have hsq : ∑ i, ξ i * ξ i = normξ ^ 2 := by
        rw [show normξ ^ 2 = ∑ i, ‖ξ i‖ ^ 2 from EuclideanSpace.norm_sq_eq _]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
      calc ∑ i, v i * ξ i
          = (d * normξ)⁻¹ * ∑ i, ξ i * ξ i := by
              simp only [v, u]; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hd_pos.ne', hnormξ_pos.ne']
        _ = (d * normξ)⁻¹ * normξ ^ 2 := by rw [hsq]
        _ = normξ / d := by field_simp [hd_pos.ne', hnormξ_pos.ne']
    rw [heq]
    exact le_csSup hD_bdd ⟨v, hv_dual, dualNorm_bddAbove_of_coercive hcoerc _, hv_val.symm⟩
  · intro hinf_pos
    let m : ℝ := sInf {t : ℝ | ∃ v : EuclideanSpace ℝ (Fin n),
      ‖v‖ = 1 ∧ t = dualNorm N (∑ i, v i • X i)}
    have hm_bdd : BddBelow {t : ℝ | ∃ v : EuclideanSpace ℝ (Fin n),
        ‖v‖ = 1 ∧ t = dualNorm N (∑ i, v i • X i)} :=
      ⟨0, fun _ ⟨_, _, ht⟩ ↦ ht ▸ dualNorm_nonneg N _⟩
    have hD_ne : D.Nonempty :=
      ⟨0, 0, by simp, dualNorm_bddAbove_of_coercive hcoerc _, by simp⟩
    rw [heq]
    refine csSup_le hD_ne ?_
    rintro t ⟨v, hv_dual, -, rfl⟩
    let vE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    by_cases hv0 : vE = 0
    · have hvz : ∀ i, v i = 0 := fun i ↦ congrFun (congrArg WithLp.ofLp hv0) i
      simp only [hvz, zero_mul, Finset.sum_const_zero]
      exact div_nonneg (norm_nonneg _) hinf_pos.le
    · have hv_pos : 0 < ‖vE‖ := norm_pos_iff.mpr hv0
      let uE : EuclideanSpace ℝ (Fin n) := ‖vE‖⁻¹ • vE
      have hu_norm : ‖uE‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
      have hu_ge : m ≤ dualNorm N (∑ i, uE i • X i) := csInf_le hm_bdd ⟨uE, hu_norm, rfl⟩
      have hu_sum : ∑ i, uE i • X i = ‖vE‖⁻¹ • ∑ i, v i • X i := by
        simp only [uE, PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]; rfl
      have hv_norm_le : ‖vE‖ ≤ 1 / m := by
        rw [hu_sum, dualNorm_smul, abs_of_pos (inv_pos.mpr hv_pos)] at hu_ge
        have h1 : m * ‖vE‖ ≤ dualNorm N (∑ i, v i • X i) := by
          have := mul_le_mul_of_nonneg_right hu_ge hv_pos.le
          rwa [mul_comm (‖vE‖⁻¹), mul_assoc, inv_mul_cancel₀ hv_pos.ne', mul_one] at this
        rw [le_div_iff₀ hinf_pos, mul_comm]; exact h1.trans hv_dual
      have hcs : ∑ i, v i * ξ i ≤ ‖vE‖ * ‖WithLp.toLp 2 ξ‖ := by
        rw [show ∑ i, v i * ξ i = ⟪vE, WithLp.toLp 2 ξ⟫_ℝ by
          rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [vE, dotProduct, mul_comm]]
        exact real_inner_le_norm vE (WithLp.toLp 2 ξ)
      calc ∑ i, v i * ξ i ≤ ‖vE‖ * ‖WithLp.toLp 2 ξ‖ := hcs
        _ ≤ (1 / m) * ‖WithLp.toLp 2 ξ‖ :=
            mul_le_mul_of_nonneg_right hv_norm_le (norm_nonneg _)
        _ = ‖WithLp.toLp 2 ξ‖ / m := by ring

end NoiseInterpolatorDuality

/-! ### Proposition 2.1: Adversarial Minimax Lower Bound and Threshold Counterexample -/
section AdversarialMinimaxLowerBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]

/-- **Adversarial minimax lower bound** (repaired threshold `ε² / 32`):
if `0 < ε`, `0 < n`, `0 ∈ L`, and there exists `h₁ ∈ L` with `predNormSq μ h₁ = ε² / 8` and
`Integrable (fun x ↦ ⟪h₁, x⟫_ℝ²) μ`, then for every estimator `hTilde` whose predictions have
finite second moments under `μ`, the worst-case probability over `hStar ∈ L` and adversarial
noise `ξ` satisfying `∑ i, (ξ x i)² ≤ n ε²` that
`predNormSq μ (hTilde x (fun i ↦ ⟪x i, hStar⟫_ℝ + ξ x i) - hStar) ≥ ε² / 32` is at least `3 / 8`. -/
theorem minimax_adversarial_lower_bound {μ : Measure H} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) {L : Set H}
    (h0L : (0 : H) ∈ L) {h₁ : H} (hh₁L : h₁ ∈ L)
    (hh₁_norm : predNormSq μ h₁ = ε ^ 2 / 8)
    (hh₁_int : Integrable (fun x ↦ ⟪h₁, x⟫_ℝ ^ 2) μ)
    (hTilde : (Fin n → H) → (Fin n → ℝ) → H)
    (hTilde_int : ∀ x : Fin n → H,
      Integrable (fun z ↦ ⟪hTilde x (fun i ↦ ⟪x i, h₁⟫_ℝ), z⟫_ℝ ^ 2) μ ∧
      Integrable (fun z ↦ ⟪hTilde x (fun i ↦ ⟪x i, h₁⟫_ℝ) - h₁, z⟫_ℝ ^ 2) μ) :
    (3 : ℝ) / 8 ≤ sSup {p : ℝ | ∃ hStar ∈ L, ∃ ξ : (Fin n → H) → (Fin n → ℝ),
      (∀ x, ∑ i, (ξ x i) ^ 2 ≤ (n : ℝ) * ε ^ 2) ∧
      p = (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → H | ε ^ 2 / 32 ≤
          predNormSq μ (hTilde x (fun i ↦ ⟪x i, hStar⟫_ℝ + ξ x i) - hStar)}} := by
  let P : Measure (Fin n → H) := Measure.pi fun _ : Fin n ↦ μ
  let S : Set ℝ := {p : ℝ | ∃ hStar ∈ L, ∃ ξ : (Fin n → H) → (Fin n → ℝ),
    (∀ x, ∑ i, (ξ x i) ^ 2 ≤ (n : ℝ) * ε ^ 2) ∧
    p = P.real {x : Fin n → H | ε ^ 2 / 32 ≤
      predNormSq μ (hTilde x (fun i ↦ ⟪x i, hStar⟫_ℝ + ξ x i) - hStar)}}
  have hS_bdd : BddAbove S := ⟨1, fun _ ⟨_, _, _, _, hp⟩ ↦ hp ▸ measureReal_le_one⟩
  let G : Set (Fin n → H) := {x : Fin n → H | ∑ i, ⟪x i, h₁⟫_ℝ ^ 2 ≤ (n : ℝ) * ε ^ 2}
  have hh₁_int' : Integrable (fun x : H ↦ ⟪x, h₁⟫_ℝ ^ 2) μ := by
    have hcomm : (fun x : H ↦ ⟪x, h₁⟫_ℝ ^ 2) = fun x : H ↦ ⟪h₁, x⟫_ℝ ^ 2 := by
      ext x; rw [real_inner_comm]
    rwa [hcomm]
  have hcoord_int : ∀ i : Fin n, Integrable (fun x : Fin n → H ↦ ⟪x i, h₁⟫_ℝ ^ 2) P := fun i ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) i).integrable_comp_of_integrable
      hh₁_int'
  have hsum_int : Integrable (fun x : Fin n → H ↦ ∑ i, ⟪x i, h₁⟫_ℝ ^ 2) P :=
    integrable_finsetSum _ fun i _ ↦ hcoord_int i
  have hsum_exp : ∫ x, (∑ i, ⟪x i, h₁⟫_ℝ ^ 2) ∂P = (n : ℝ) * (ε ^ 2 / 8) := by
    rw [integral_finsetSum _ fun i _ ↦ hcoord_int i]
    have heach : ∀ i : Fin n, ∫ x, ⟪x i, h₁⟫_ℝ ^ 2 ∂P = ε ^ 2 / 8 := by
      intro i
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) i
      have h1 : ∫ x, (fun z : H ↦ ⟪z, h₁⟫_ℝ ^ 2) (Function.eval i x) ∂P =
          ∫ z, ⟪z, h₁⟫_ℝ ^ 2 ∂μ := by
        have hmap : AEStronglyMeasurable (fun z : H ↦ ⟪z, h₁⟫_ℝ ^ 2)
            (Measure.map (Function.eval i) P) := by
          rw [hmp.map_eq]; exact hh₁_int'.aestronglyMeasurable
        rw [← integral_map hmp.measurable.aemeasurable hmap, hmp.map_eq]
      have hcomm : (fun z : H ↦ ⟪z, h₁⟫_ℝ ^ 2) = fun z : H ↦ ⟪h₁, z⟫_ℝ ^ 2 := by
        ext z; rw [real_inner_comm]
      change ∫ x, (fun z : H ↦ ⟪z, h₁⟫_ℝ ^ 2) (Function.eval i x) ∂P = ε ^ 2 / 8
      rw [h1, hcomm, ← predNormSq_def, hh₁_norm]
    simp [heach]
  let A₀ : Set (Fin n → H) :=
    {x : Fin n → H | ε ^ 2 / 32 ≤ predNormSq μ (hTilde x (fun i ↦ ⟪x i, h₁⟫_ℝ))}
  let A₁ : Set (Fin n → H) :=
    {x : Fin n → H | ε ^ 2 / 32 ≤ predNormSq μ (hTilde x (fun i ↦ ⟪x i, h₁⟫_ℝ) - h₁)}
  have hcover : A₀ ∪ A₁ = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true, A₀, A₁, Set.mem_ofPred_eq]
    by_contra hnot; push Not at hnot
    have heq : h₁ = hTilde x (fun i ↦ ⟪x i, h₁⟫_ℝ) +
        (h₁ - hTilde x (fun i ↦ ⟪x i, h₁⟫_ℝ)) := by abel
    have hneg_int : Integrable (fun z ↦ ⟪h₁ - hTilde x (fun i ↦ ⟪x i, h₁⟫_ℝ), z⟫_ℝ ^ 2) μ := by
      have hrew : (fun z ↦ ⟪h₁ - hTilde x (fun i ↦ ⟪x i, h₁⟫_ℝ), z⟫_ℝ ^ 2) =
          fun z ↦ ⟪hTilde x (fun i ↦ ⟪x i, h₁⟫_ℝ) - h₁, z⟫_ℝ ^ 2 := by
        ext z
        rw [show h₁ - hTilde x (fun i ↦ ⟪x i, h₁⟫_ℝ) = -(hTilde x (fun i ↦ ⟪x i, h₁⟫_ℝ) - h₁) by
          abel, inner_neg_left, neg_sq]
      rw [hrew]; exact (hTilde_int x).2
    have h12_int : Integrable (fun z ↦ ⟪hTilde x (fun i ↦ ⟪x i, h₁⟫_ℝ) +
        (h₁ - hTilde x (fun i ↦ ⟪x i, h₁⟫_ℝ)), z⟫_ℝ ^ 2) μ := by
      simpa [← heq] using hh₁_int
    have htri := predNormSq_add_le_two_mul_add (hTilde_int x).1 hneg_int h12_int
    rw [← heq, show h₁ - hTilde x (fun i ↦ ⟪x i, h₁⟫_ℝ) = -(hTilde x (fun i ↦ ⟪x i, h₁⟫_ℝ) - h₁) by
      abel, predNormSq_neg] at htri
    linarith [hh₁_norm, hnot.1, hnot.2]
  have hsum_prob : 1 ≤ P.real A₀ + P.real A₁ := by
    calc (1 : ℝ) = P.real Set.univ := probReal_univ.symm
      _ = P.real (A₀ ∪ A₁) := by rw [hcover]
      _ ≤ P.real A₀ + P.real A₁ := measureReal_union_le A₀ A₁
  classical
  let ξ₀ : (Fin n → H) → (Fin n → ℝ) := fun x i ↦ if x ∈ G then ⟪x i, h₁⟫_ℝ else 0
  have hξ₀_bdd : ∀ x, ∑ i, (ξ₀ x i) ^ 2 ≤ (n : ℝ) * ε ^ 2 := by
    intro x
    by_cases hx : x ∈ G
    · have hx' : ∑ i, ⟪x i, h₁⟫_ℝ ^ 2 ≤ (n : ℝ) * ε ^ 2 := hx
      simpa [ξ₀, hx] using hx'
    · simp only [ξ₀, hx, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero]
      positivity
  have hmem₁ : P.real A₁ ∈ S :=
    ⟨h₁, hh₁L, fun _ _ ↦ 0,
      fun _ ↦ by
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
        positivity,
      by congr 1; ext x; simp [A₁]⟩
  have hmem₀ : P.real {x | ε ^ 2 / 32 ≤
      predNormSq μ (hTilde x (fun i ↦ ⟪x i, (0 : H)⟫_ℝ + ξ₀ x i) - 0)} ∈ S :=
    ⟨0, h0L, ξ₀, hξ₀_bdd, rfl⟩
  have hA₀_sub : A₀ ∩ G ⊆ {x | ε ^ 2 / 32 ≤
      predNormSq μ (hTilde x (fun i ↦ ⟪x i, (0 : H)⟫_ℝ + ξ₀ x i) - 0)} := fun x ⟨hxA, hxG⟩ ↦ by
    simpa [A₀, ξ₀, hxG] using hxA
  have hmarkov : P.real Gᶜ ≤ 1 / 8 := by
    have hpos_ne : 0 < (n : ℝ) * ε ^ 2 := mul_pos (Nat.cast_pos.mpr hn) (sq_pos_of_pos hε)
    have hset_sub : Gᶜ ⊆ {x : Fin n → H | (n : ℝ) * ε ^ 2 ≤ ∑ i, ⟪x i, h₁⟫_ℝ ^ 2} :=
      fun _ hx ↦ le_of_lt (not_le.mp (show ¬ ∑ i, ⟪_ , h₁⟫_ℝ ^ 2 ≤ (n : ℝ) * ε ^ 2 from hx))
    have hle := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_int ((n : ℝ) * ε ^ 2)
    rw [hsum_exp] at hle
    have h1 : P.real {x : Fin n → H | (n : ℝ) * ε ^ 2 ≤ ∑ i, ⟪x i, h₁⟫_ℝ ^ 2} ≤ 1 / 8 := by
      have hle' : (n : ℝ) * ε ^ 2 *
          P.real {x : Fin n → H | (n : ℝ) * ε ^ 2 ≤ ∑ i, ⟪x i, h₁⟫_ℝ ^ 2} ≤
          (n : ℝ) * (ε ^ 2 / 8) := by
        simpa only [measureReal_def] using hle
      have hdiv := (le_div_iff₀' hpos_ne).mpr hle'
      have hrat : (n : ℝ) * (ε ^ 2 / 8) / ((n : ℝ) * ε ^ 2) = 1 / 8 := by field_simp [hpos_ne.ne']
      linarith [hdiv, hrat]
    exact (measureReal_mono hset_sub).trans h1
  have hA₀_ge : P.real A₀ - 1 / 8 ≤
      P.real {x | ε ^ 2 / 32 ≤
        predNormSq μ (hTilde x (fun i ↦ ⟪x i, (0 : H)⟫_ℝ + ξ₀ x i) - 0)} := by
    have hunion : A₀ ⊆ (A₀ ∩ G) ∪ Gᶜ := fun x hx ↦
      if hxG : x ∈ G then Or.inl ⟨hx, hxG⟩ else Or.inr hxG
    have h1 : P.real A₀ ≤ P.real (A₀ ∩ G) + P.real Gᶜ :=
      (measureReal_mono hunion).trans (measureReal_union_le _ _)
    have h2 : P.real (A₀ ∩ G) ≤ P.real {x | ε ^ 2 / 32 ≤
        predNormSq μ (hTilde x (fun i ↦ ⟪x i, (0 : H)⟫_ℝ + ξ₀ x i) - 0)} :=
      measureReal_mono hA₀_sub
    linarith
  have hle₁ : P.real A₁ ≤ sSup S := le_csSup hS_bdd hmem₁
  have hle₀ : P.real A₀ - 1 / 8 ≤ sSup S := hA₀_ge.trans (le_csSup hS_bdd hmem₀)
  rcases le_total (P.real A₀) (P.real A₁) with h | h <;> linarith

/-- **Counterexample to the stated threshold `ε² / 16` in `L1Interpolation.tex` line 434**:
on `H = ℝ` with `μ = gaussianReal 0 1`, `L = {0, ε / √8}`, and the constant estimator
`hTilde ≡ ε / (2 √8)`, both `0` and `h₁` satisfy `predNormSq μ (hTilde - hStar) = ε² / 32`,
which is `< ε² / 16`, so the minimax probability at threshold `ε² / 16` is `0 < 3 / 8`. -/
theorem exists_prop_lower_bd_counterexample {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (L : Set ℝ) (h₁ : ℝ),
      (0 : ℝ) ∈ L ∧ h₁ ∈ L ∧ predNormSq μ h₁ = ε ^ 2 / 8 ∧
      Integrable (fun x : ℝ ↦ ⟪h₁, x⟫_ℝ ^ 2) μ ∧
      ∃ hTilde : (Fin n → ℝ) → (Fin n → ℝ) → ℝ,
        sSup {p : ℝ | ∃ hStar ∈ L, ∃ ξ : (Fin n → ℝ) → (Fin n → ℝ),
          (∀ x, ∑ i, (ξ x i) ^ 2 ≤ (n : ℝ) * ε ^ 2) ∧
          p = (Measure.pi fun _ : Fin n ↦ μ).real
            {x : Fin n → ℝ | ε ^ 2 / 16 ≤
              predNormSq μ (hTilde x (fun i ↦ ⟪x i, hStar⟫_ℝ + ξ x i) - hStar)}} < 3 / 8 := by
  let μ : Measure ℝ := gaussianReal 0 1
  let h₁ : ℝ := ε / Real.sqrt 8
  let L : Set ℝ := {0, h₁}
  have hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1 := by
    have hv := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
    have hmean : ∫ x : ℝ, (id : ℝ → ℝ) x ∂μ = 0 := integral_id_gaussianReal
    have hvar1 : Var[id; μ] = 1 := by simp [μ]
    change Var[id; μ] = ∫ x : ℝ, (id : ℝ → ℝ) x ^ 2 ∂μ - (∫ x : ℝ, (id : ℝ → ℝ) x ∂μ) ^ 2 at hv
    rw [hmean, hvar1] at hv
    simp only [id_eq] at hv
    linarith [hv]
  have hpred : ∀ c : ℝ, predNormSq μ c = c ^ 2 := by
    intro c; rw [predNormSq_def]
    have heq : (fun x : ℝ ↦ ⟪c, x⟫_ℝ ^ 2) = fun x : ℝ ↦ c ^ 2 * x ^ 2 := by
      ext x; simp [mul_comm, mul_pow]
    rw [heq, integral_const_mul, hvar, mul_one]
  have hh₁_norm : predNormSq μ h₁ = ε ^ 2 / 8 := by
    rw [hpred]; dsimp [h₁]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
  have hh₁_int : Integrable (fun x : ℝ ↦ ⟪h₁, x⟫_ℝ ^ 2) μ := by
    have hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
    have heq : (fun x : ℝ ↦ ⟪h₁, x⟫_ℝ ^ 2) = fun x : ℝ ↦ h₁ ^ 2 * x ^ 2 := by
      ext x; simp [mul_comm, mul_pow]
    rw [heq]; exact hsq.const_mul _
  refine ⟨μ, inferInstance, L, h₁, by simp [L], by simp [L], hh₁_norm, hh₁_int,
    fun _ _ ↦ h₁ / 2, ?_⟩
  have hset_zero : {p : ℝ | ∃ hStar ∈ L, ∃ ξ : (Fin n → ℝ) → (Fin n → ℝ),
      (∀ x, ∑ i, (ξ x i) ^ 2 ≤ (n : ℝ) * ε ^ 2) ∧
      p = (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → ℝ | ε ^ 2 / 16 ≤ predNormSq μ (h₁ / 2 - hStar)}} ⊆ {0} := by
    rintro p ⟨hStar, hhStar, ξ, -, rfl⟩
    simp only [Set.mem_singleton_iff]
    have hval : predNormSq μ (h₁ / 2 - hStar) = ε ^ 2 / 32 := by
      rw [hpred]
      rcases hhStar with rfl | rfl
      · dsimp [h₁]; rw [sub_zero, div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]; ring
      · dsimp [h₁]
        have : ε / Real.sqrt 8 / 2 - ε / Real.sqrt 8 = -(ε / (2 * Real.sqrt 8)) := by ring
        rw [this, neg_sq, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]; ring
    have hempty : {x : Fin n → ℝ | ε ^ 2 / 16 ≤ predNormSq μ (h₁ / 2 - hStar)} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hval]
      linarith [sq_pos_of_pos hε]
    rw [hempty, measureReal_empty]
  have hne : ({p : ℝ | ∃ hStar ∈ L, ∃ ξ : (Fin n → ℝ) → (Fin n → ℝ),
      (∀ x, ∑ i, (ξ x i) ^ 2 ≤ (n : ℝ) * ε ^ 2) ∧
      p = (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → ℝ | ε ^ 2 / 16 ≤ predNormSq μ (h₁ / 2 - hStar)}}).Nonempty :=
    ⟨_, 0, by simp [L], fun _ _ ↦ 0,
      fun _ ↦ by
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
        positivity,
      rfl⟩
  have hsup_le : sSup {p : ℝ | ∃ hStar ∈ L, ∃ ξ : (Fin n → ℝ) → (Fin n → ℝ),
      (∀ x, ∑ i, (ξ x i) ^ 2 ≤ (n : ℝ) * ε ^ 2) ∧
      p = (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → ℝ | ε ^ 2 / 16 ≤ predNormSq μ (h₁ / 2 - hStar)}} ≤ 0 :=
    csSup_le hne fun p hp ↦ le_of_eq (by simpa using hset_zero hp)
  linarith

end AdversarialMinimaxLowerBound

end Papers.arxiv_2012_00807
