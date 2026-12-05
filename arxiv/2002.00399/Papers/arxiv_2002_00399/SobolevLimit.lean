/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Holmes, Rajan Puri, "Non-uniqueness
   for the ab-family of equations", arXiv:2002.00399v1, https://arxiv.org/abs/2002.00399v1
   (published in Journal of Mathematical Analysis and Applications 493 (2021), 124563,
   https://doi.org/10.1016/j.jmaa.2020.124563). Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_00399.Defs

import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# Sobolev Regularity, Parameter Continuity, and Collision Limit of Peakons

This module formalizes the Fourier transform of single peakons, their membership in the Bessel
potential Sobolev space `H^s(ℝ)` for `s < 3 / 2` (together with sharpness for `s ≥ 3 / 2`),
joint continuity of `(c, q) ↦ peakonBessel hs c q` in `H^s(ℝ)`, the `H^s(ℝ)` collision and
amplitude-vanishing limit of two-peakon superpositions as `t → T⁻`, and linear independence of
genuine two-peakon profiles from any single peakon or zero profile, for *Non-uniqueness for the
ab-family of equations* by John Holmes and Rajan Puri (`arXiv:2002.00399v1`).

## Main declarations

- `Papers.arxiv_2002_00399.fourier_peakonProfile`: explicit Fourier transform of
  `x ↦ peakonProfile c q x`.
- `Papers.arxiv_2002_00399.memSobolev_peakonProfile`,
  `Papers.arxiv_2002_00399.not_memSobolev_peakonProfile_of_ge`: membership of peakon profiles in
  `H^s(ℝ)` for `s < 3 / 2` and sharpness for `3 / 2 ≤ s` when `c ≠ 0`.
- `Papers.arxiv_2002_00399.peakonBessel`, `Papers.arxiv_2002_00399.peakonBessel_toDistr`,
  `Papers.arxiv_2002_00399.exists_memLp_peakonBessel_toDistr`,
  `Papers.arxiv_2002_00399.peakonBessel_zero_left`,
  `Papers.arxiv_2002_00399.peakonBessel_add_left`,
  `Papers.arxiv_2002_00399.peakonBessel_neg_left`,
  `Papers.arxiv_2002_00399.twoPeakonBessel_toDistr`,
  `Papers.arxiv_2002_00399.exists_memLp_twoPeakonBessel_toDistr`,
  `Papers.arxiv_2002_00399.coeFn_fourier_toLp_peakonBessel`: bundled `H^s(ℝ)` peakon elements
  (`s < 3 / 2`) and their distributional and Fourier representations.
- `Papers.arxiv_2002_00399.norm_twoPeakonBessel_sub_peakonBessel_sq`,
  `Papers.arxiv_2002_00399.continuous_peakonBessel`: explicit weighted Fourier `L²` formula for
  `H^s(ℝ)` differences of peakon combinations and joint parameter continuity
  `(c, q) ↦ peakonBessel hs c q`.
- `Papers.arxiv_2002_00399.tendsto_twoPeakonBessel_collision`,
  `Papers.arxiv_2002_00399.tendsto_twoPeakonBessel_of_pos_eq`,
  `Papers.arxiv_2002_00399.tendsto_twoPeakonBessel_of_first_zero`,
  `Papers.arxiv_2002_00399.tendsto_twoPeakonBessel_of_second_zero`,
  `Papers.arxiv_2002_00399.tendsto_twoPeakonBessel_of_both_zero`: convergence in `H^s(ℝ)`
  (`s < 3 / 2`) of a two-peakon superposition to the collision peakon as `t → T⁻` under peak
  collision or amplitude vanishing.
- `Papers.arxiv_2002_00399.twoPeakonBessel_ne_peakonBessel`,
  `Papers.arxiv_2002_00399.twoPeakonBessel_ne_zero`: distinctness in `H^s(ℝ)` of any genuine
  two-peakon superposition (`q₁ ≠ q₂`, `p₁ ≠ 0`, `p₂ ≠ 0`) from every single peakon and from `0`.

## Source correspondence

- `ab-family-illposedness_submitted.tex`:
  - Section 2.1, Eq. (19) and surrounding collision definition (lines 534–540):
    `Papers.arxiv_2002_00399.peakonBessel`, `Papers.arxiv_2002_00399.twoPeakonBessel_toDistr`,
    `Papers.arxiv_2002_00399.twoPeakonBessel_ne_peakonBessel`,
    `Papers.arxiv_2002_00399.twoPeakonBessel_ne_zero`.
  - Section 2.1, Lemma 2.4 and Fourier `H^s` calculation (lines 541–560):
    `Papers.arxiv_2002_00399.fourier_peakonProfile`,
    `Papers.arxiv_2002_00399.norm_twoPeakonBessel_sub_peakonBessel_sq`,
    `Papers.arxiv_2002_00399.continuous_peakonBessel`,
    `Papers.arxiv_2002_00399.tendsto_twoPeakonBessel_collision`,
    `Papers.arxiv_2002_00399.tendsto_twoPeakonBessel_of_pos_eq`,
    `Papers.arxiv_2002_00399.tendsto_twoPeakonBessel_of_first_zero`,
    `Papers.arxiv_2002_00399.tendsto_twoPeakonBessel_of_second_zero`,
    `Papers.arxiv_2002_00399.tendsto_twoPeakonBessel_of_both_zero`,
    `Papers.arxiv_2002_00399.not_memSobolev_peakonProfile_of_ge`.
-/

public noncomputable section

namespace Papers.arxiv_2002_00399

open MeasureTheory Filter TopologicalSpace TemperedDistribution
open scoped ENNReal Topology SchwartzMap FourierTransform Real InnerProductSpace
  BesselPotentialSpace

/-! ## 1. Integrability and Fourier Transform of a Single Peakon -/

private lemma integrable_exp_neg_mul_abs_sub (a : ℝ) (ha : 0 < a) (q : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (-(a * |x - q|))) volume :=
  (TauCeti.integrable_exp_neg_mul_abs ha).comp_sub_right q

private lemma integrable_peakonProfile (c q : ℝ) :
    Integrable (peakonProfile c q) volume := by
  have h : peakonProfile c q = fun x : ℝ ↦ c * Real.exp (-(1 * |x - q|)) := by
    ext x; rw [peakonProfile_def, one_mul]
  rw [h]
  exact (integrable_exp_neg_mul_abs_sub 1 zero_lt_one q).const_mul c

private lemma memLp_three_peakonProfile (c q : ℝ) :
    MemLp (peakonProfile c q) 3 volume := by
  have hcont : Continuous (peakonProfile c q) := by
    have h : peakonProfile c q = fun x : ℝ ↦ c * Real.exp (-|x - q|) :=
      funext (peakonProfile_def c q)
    rw [h]; fun_prop
  rw [← integrable_norm_rpow_iff hcont.aestronglyMeasurable (by norm_num) (by norm_num),
    ENNReal.toReal_ofNat]
  refine ((integrable_exp_neg_mul_abs_sub 3 (by positivity) q).const_mul (|c| ^ 3)).congr
    (.of_forall fun x ↦ ?_)
  dsimp only
  rw [peakonProfile_def, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    Real.rpow_ofNat, mul_pow, ← Real.exp_nat_mul]
  congr 2; ring

/-- The Fourier transform of `x ↦ peakonProfile c q x` in Mathlib's `exp(-2π i x ξ)` normalization
is `c * exp(-2π i q ξ) * (2 / (1 + (2π ξ)²))`. -/
theorem fourier_peakonProfile (c q ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (peakonProfile c q x : ℂ)) ξ =
      (c : ℂ) * Complex.exp (-2 * π * q * ξ * Complex.I) *
        ((2 / (1 + (2 * π * ξ) ^ 2) : ℝ) : ℂ) := by
  rw [Real.fourier_eq', ← integral_add_right_eq_self _ q]
  have hfun : (fun y : ℝ ↦ Complex.exp (↑(-2 * π * inner ℝ (y + q) ξ) * Complex.I) •
      (peakonProfile c q (y + q) : ℂ)) =
      fun y : ℝ ↦ ((c : ℂ) * Complex.exp (-2 * π * q * ξ * Complex.I)) *
        (Complex.exp (↑(-2 * π * inner ℝ y ξ) * Complex.I) •
          (Real.exp (-(1 * |y|)) : ℂ)) := by
    ext y
    rw [peakonProfile_def, add_sub_cancel_right, one_mul, smul_eq_mul, smul_eq_mul,
      inner_add_left]
    have hexp : (↑(-2 * π * (inner ℝ y ξ + inner ℝ q ξ)) * Complex.I : ℂ) =
        (-2 * π * q * ξ * Complex.I) + (↑(-2 * π * inner ℝ y ξ) * Complex.I) := by
      push_cast [RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring
    rw [hexp, Complex.exp_add]
    push_cast; ring
  rw [hfun, integral_const_mul, ← Real.fourier_eq', TauCeti.fourier_exp_neg_mul_abs zero_lt_one]
  congr 2; norm_num

/-! ## 2. Peakons in `H^s(ℝ)` (`s < 3 / 2`) and Sharpness for `3 / 2 ≤ s` -/

private def weightedFourierPeakon (s c q ξ : ℝ) : ℂ :=
  (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * 𝓕 (fun x : ℝ ↦ (peakonProfile c q x : ℂ)) ξ

private lemma weightedFourierPeakon_eq (s c q ξ : ℝ) :
    weightedFourierPeakon s c q ξ =
      (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        ((c : ℂ) * Complex.exp (-2 * π * q * ξ * Complex.I) *
          ((2 / (1 + (2 * π * ξ) ^ 2) : ℝ) : ℂ)) := by
  rw [weightedFourierPeakon, fourier_peakonProfile]

private lemma continuous_weightedFourierPeakon (s c q : ℝ) :
    Continuous (weightedFourierPeakon s c q) := by
  have h1 : Continuous fun ξ : ℝ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) :=
    (by fun_prop : Continuous fun ξ : ℝ ↦ 1 + ‖ξ‖ ^ 2).rpow_const fun _ ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖_‖ ^ 2).ne'
  have h2 : Continuous fun ξ : ℝ ↦ 2 / (1 + (2 * π * ξ) ^ 2) :=
    continuous_const.div (by fun_prop) fun _ ↦ (by positivity : (0 : ℝ) < _).ne'
  have heq : weightedFourierPeakon s c q = fun ξ : ℝ ↦
      (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        ((c : ℂ) * Complex.exp (-2 * π * q * ξ * Complex.I) *
          ((2 / (1 + (2 * π * ξ) ^ 2) : ℝ) : ℂ)) :=
    funext (weightedFourierPeakon_eq s c q)
  rw [heq]; fun_prop

private lemma norm_exp_two_pi_mul_I (a b : ℝ) :
    ‖Complex.exp (-2 * π * a * b * Complex.I)‖ = 1 := by
  have h : (-2 * π * a * b * Complex.I : ℂ) = (((-2 * π * a * b : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_weightedFourierPeakon_sq (s c q ξ : ℝ) :
    ‖weightedFourierPeakon s c q ξ‖ ^ 2 =
      c ^ 2 * 4 * ((1 + ‖ξ‖ ^ 2) ^ s / (1 + (2 * π * ξ) ^ 2) ^ 2) := by
  rw [weightedFourierPeakon_eq, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (s / 2)),
    Real.norm_eq_abs c, norm_exp_two_pi_mul_I q ξ, mul_one,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / (1 + (2 * π * ξ) ^ 2))]
  have hrpow : ((1 + ‖ξ‖ ^ 2) ^ (s / 2)) ^ 2 = (1 + ‖ξ‖ ^ 2) ^ s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; norm_num
  rw [mul_pow, mul_pow, hrpow, sq_abs, div_pow]
  ring

private lemma bessel_lorentzian_le (s ξ : ℝ) :
    (1 + ‖ξ‖ ^ 2) ^ s / (1 + (2 * π * ξ) ^ 2) ^ 2 ≤ (1 + ‖ξ‖ ^ 2) ^ (s - 2) := by
  have hpi : 1 ≤ (2 * π) ^ 2 := by nlinarith [Real.two_le_pi]
  have hden : 1 + ‖ξ‖ ^ 2 ≤ 1 + (2 * π * ξ) ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs, mul_pow]
    nlinarith [sq_nonneg ξ]
  have hsq : (1 + ‖ξ‖ ^ 2) ^ 2 ≤ (1 + (2 * π * ξ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hden 2
  calc
    (1 + ‖ξ‖ ^ 2) ^ s / (1 + (2 * π * ξ) ^ 2) ^ 2
        ≤ (1 + ‖ξ‖ ^ 2) ^ s / (1 + ‖ξ‖ ^ 2) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
    _ = (1 + ‖ξ‖ ^ 2) ^ (s - 2) := by
      rw [Real.rpow_sub (by positivity), Real.rpow_two]

private lemma integrable_one_add_norm_sq_rpow_sub_two {s : ℝ} (hs : s < 3 / 2) :
    Integrable (fun ξ : ℝ ↦ (1 + ‖ξ‖ ^ 2) ^ (s - 2)) volume := by
  have hr : (Module.finrank ℝ ℝ : ℝ) < 2 * (2 - s) := by simp; linarith
  refine (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) hr).congr
    (.of_forall fun ξ ↦ ?_)
  dsimp only
  congr 1; ring

private lemma memLp_weightedFourierPeakon {s : ℝ} (hs : s < 3 / 2) (c q : ℝ) :
    MemLp (weightedFourierPeakon s c q) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm
    (continuous_weightedFourierPeakon s c q).aestronglyMeasurable]
  refine ((integrable_one_add_norm_sq_rpow_sub_two hs).const_mul (c ^ 2 * 4)).mono'
    ((continuous_weightedFourierPeakon s c q).norm.pow 2).aestronglyMeasurable
    (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_weightedFourierPeakon_sq]
  exact mul_le_mul_of_nonneg_left (bessel_lorentzian_le s ξ) (by positivity)

private lemma smulLeftCLM_fourier_peakonProfile_apply (s c q : ℝ)
    (hu : MemLp (peakonProfile c q) 3 volume) (φ : 𝓢(ℝ, ℂ)) :
    (smulLeftCLM ℂ (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
      (𝓕 (memLpToDistr hu))) φ =
      ∫ ξ : ℝ, φ ξ • weightedFourierPeakon s c q ξ := by
  have hwg : (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  set v : Lp ℂ 3 volume := Complex.ofRealCLM.compLp (hu.toLp (peakonProfile c q))
  have hv_ae : (v : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ (peakonProfile c q x : ℂ) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (hu.toLp (peakonProfile c q)), hu.coeFn_toLp]
      with x hx1 hx2
    simp [v, hx1, hx2]
  rw [memLpToDistr_def, smulLeftCLM_apply_apply,
    Lp.fourier_toTemperedDistribution_apply (f := fun x : ℝ ↦ (peakonProfile c q x : ℂ)) v
      (integrable_peakonProfile c q).ofReal hv_ae]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply hwg, weightedFourierPeakon, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, mul_comm _ (φ ξ), mul_assoc]

private lemma besselPotential_peakonProfile_eq {s : ℝ} (hs : s < 3 / 2) (c q : ℝ)
    (hu : MemLp (peakonProfile c q) 3 volume) :
    besselPotential ℝ ℂ s (memLpToDistr hu) =
      ((𝓕⁻ ((memLp_weightedFourierPeakon hs c q).toLp (weightedFourierPeakon s c q)) :
        Lp ℂ 2 volume) : 𝓢'(ℝ, ℂ)) := by
  set W : Lp ℂ 2 volume :=
    (memLp_weightedFourierPeakon hs c q).toLp (weightedFourierPeakon s c q)
  have hfour : 𝓕 (besselPotential ℝ ℂ s (memLpToDistr hu)) = (W : 𝓢'(ℝ, ℂ)) := by
    ext φ
    rw [fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
      smulLeftCLM_fourier_peakonProfile_apply, Lp.toTemperedDistribution_apply]
    exact integral_congr_ae ((memLp_weightedFourierPeakon hs c q).coeFn_toLp.mono fun ξ hξ ↦ by
      dsimp only [W]; rw [hξ])
  have hinv := congrArg (𝓕⁻ : 𝓢'(ℝ, ℂ) → 𝓢'(ℝ, ℂ)) hfour
  rwa [FourierTransform.fourierInv_fourier_eq, Lp.fourierInv_toTemperedDistribution_eq] at hinv

/-- Every peakon profile `peakonProfile c q` belongs to the unbundled Sobolev predicate
`MemSobolev s 2` on `ℝ` for `s < 3 / 2`. -/
theorem memSobolev_peakonProfile {s : ℝ} (hs : s < 3 / 2) (c q : ℝ)
    (hu : MemLp (peakonProfile c q) 3 volume) :
    (memLpToDistr hu).MemSobolev s 2 :=
  ⟨𝓕⁻ ((memLp_weightedFourierPeakon hs c q).toLp (weightedFourierPeakon s c q)),
    besselPotential_peakonProfile_eq hs c q hu⟩

/-- Bundled element of the Bessel potential Sobolev space `H^s(ℝ)` (`s < 3 / 2`) representing the
single peakon `x ↦ c exp(-|x - q|)`. -/
def peakonBessel {s : ℝ} (hs : s < 3 / 2) (c q : ℝ) : H^{s}(ℝ) where
  toDistr := memLpToDistr (memLp_three_peakonProfile c q)
  toLp := 𝓕⁻ ((memLp_weightedFourierPeakon hs c q).toLp (weightedFourierPeakon s c q))
  bessel_toDistr_eq_toLp :=
    besselPotential_peakonProfile_eq hs c q (memLp_three_peakonProfile c q)

/-- The underlying tempered distribution of `Papers.arxiv_2002_00399.peakonBessel hs c q` agrees
with
`Papers.arxiv_2002_00399.memLpToDistr hu` for any `L³(ℝ)` proof `hu` of `peakonProfile c q`. -/
theorem peakonBessel_toDistr {s : ℝ} (hs : s < 3 / 2) (c q : ℝ)
    (hu : MemLp (peakonProfile c q) 3 volume) :
    (peakonBessel hs c q).toDistr = memLpToDistr hu :=
  memLpToDistr_congr_ae (memLp_three_peakonProfile c q) hu .rfl

/-- Existence of an `L³(ℝ)` proof witnessing `(peakonBessel hs c q).toDistr = memLpToDistr hu`. -/
theorem exists_memLp_peakonBessel_toDistr {s : ℝ} (hs : s < 3 / 2) (c q : ℝ) :
    ∃ hu : MemLp (peakonProfile c q) 3 volume, (peakonBessel hs c q).toDistr = memLpToDistr hu :=
  ⟨memLp_three_peakonProfile c q, rfl⟩

@[simp]
theorem peakonBessel_zero_left {s : ℝ} (hs : s < 3 / 2) (q : ℝ) :
    peakonBessel hs 0 q = 0 := by
  ext1
  rw [BesselPotentialSpace.toDistr_zero,
    peakonBessel_toDistr hs 0 q (memLp_three_peakonProfile 0 q),
    memLpToDistr_congr_ae _ (MemLp.zero : MemLp (0 : ℝ → ℝ) 3 volume)
      (.of_forall fun x ↦ peakonProfile_zero_left q x),
    memLpToDistr_zero]

/-- `Papers.arxiv_2002_00399.peakonBessel` is additive in the amplitude parameter `c` at fixed
center `q`. -/
theorem peakonBessel_add_left {s : ℝ} (hs : s < 3 / 2) (c₁ c₂ q : ℝ) :
    peakonBessel hs (c₁ + c₂) q = peakonBessel hs c₁ q + peakonBessel hs c₂ q := by
  ext1
  have h1 := memLp_three_peakonProfile c₁ q
  have h2 := memLp_three_peakonProfile c₂ q
  rw [BesselPotentialSpace.toDistr_add,
    peakonBessel_toDistr hs (c₁ + c₂) q (memLp_three_peakonProfile (c₁ + c₂) q),
    peakonBessel_toDistr hs c₁ q h1, peakonBessel_toDistr hs c₂ q h2, ← memLpToDistr_add]
  exact memLpToDistr_congr_ae _ _ (.of_forall fun x ↦ by
    rw [Pi.add_apply, peakonProfile_def, peakonProfile_def, peakonProfile_def, add_mul])

@[simp]
theorem peakonBessel_neg_left {s : ℝ} (hs : s < 3 / 2) (c q : ℝ) :
    peakonBessel hs (-c) q = -peakonBessel hs c q := by
  rw [eq_neg_iff_add_eq_zero, ← peakonBessel_add_left, neg_add_cancel, peakonBessel_zero_left]

/-- The sum `peakonBessel hs p₁ q₁ + peakonBessel hs p₂ q₂` in `H^s(ℝ)` has underlying tempered
distribution `memLpToDistr hu` for any `L³(ℝ)` proof `hu` of the two-peakon spatial profile. -/
theorem twoPeakonBessel_toDistr {s : ℝ} (hs : s < 3 / 2) (q₁ q₂ p₁ p₂ : ℝ)
    (hu : MemLp (fun x ↦ peakonProfile p₁ q₁ x + peakonProfile p₂ q₂ x) 3 volume) :
    (peakonBessel hs p₁ q₁ + peakonBessel hs p₂ q₂).toDistr = memLpToDistr hu := by
  have h1 := memLp_three_peakonProfile p₁ q₁
  have h2 := memLp_three_peakonProfile p₂ q₂
  rw [BesselPotentialSpace.toDistr_add, peakonBessel_toDistr hs p₁ q₁ h1,
    peakonBessel_toDistr hs p₂ q₂ h2, ← memLpToDistr_add]

/-- Existence of an `L³(ℝ)` proof witnessing
`(peakonBessel hs p₁ q₁ + peakonBessel hs p₂ q₂).toDistr = memLpToDistr hu`. -/
theorem exists_memLp_twoPeakonBessel_toDistr {s : ℝ} (hs : s < 3 / 2) (q₁ q₂ p₁ p₂ : ℝ) :
    ∃ hu : MemLp (fun x ↦ peakonProfile p₁ q₁ x + peakonProfile p₂ q₂ x) 3 volume,
      (peakonBessel hs p₁ q₁ + peakonBessel hs p₂ q₂).toDistr = memLpToDistr hu := by
  have hu : MemLp (fun x ↦ peakonProfile p₁ q₁ x + peakonProfile p₂ q₂ x) 3 volume :=
    (memLp_three_peakonProfile p₁ q₁).add (memLp_three_peakonProfile p₂ q₂)
  exact ⟨hu, twoPeakonBessel_toDistr hs q₁ q₂ p₁ p₂ hu⟩

/-- Almost-everywhere formula for `𝓕 (peakonBessel hs c q).toLp` on frequency space `ℝ`. -/
theorem coeFn_fourier_toLp_peakonBessel {s : ℝ} (hs : s < 3 / 2) (c q : ℝ) :
    ((𝓕 (peakonBessel hs c q).toLp : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        ((c : ℂ) * Complex.exp (-2 * π * q * ξ * Complex.I) *
          ((2 / (1 + (2 * π * ξ) ^ 2) : ℝ) : ℂ)) := by
  have htoLp : 𝓕 (peakonBessel hs c q).toLp =
      (memLp_weightedFourierPeakon hs c q).toLp (weightedFourierPeakon s c q) :=
    FourierTransform.fourier_fourierInv_eq _
  rw [htoLp]
  filter_upwards [(memLp_weightedFourierPeakon hs c q).coeFn_toLp] with ξ hξ
  rw [hξ, weightedFourierPeakon_eq]

/-- Sharpness of `s < 3 / 2`: for `3 / 2 ≤ s` and `c ≠ 0`, `peakonProfile c q` does not belong to
the Bessel potential Sobolev space of order `s` and integrability `2`. -/
theorem not_memSobolev_peakonProfile_of_ge {s : ℝ} (hs : 3 / 2 ≤ s) {c : ℝ} (hc : c ≠ 0)
    (q : ℝ) (hu : MemLp (peakonProfile c q) 3 volume) :
    ¬ (memLpToDistr hu).MemSobolev s 2 := by
  intro hsob
  obtain ⟨f', hf'⟩ := memSobolev_iff_exists_smulLeftCLM_fourier.mp hsob
  have hae : (f' : ℝ → ℂ) =ᵐ[volume] weightedFourierPeakon s c q := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq f'
      (continuous_weightedFourierPeakon s c q).locallyIntegrable fun φ ↦ ?_
    rw [← hf', smulLeftCLM_fourier_peakonProfile_apply]
  have hmem : MemLp (weightedFourierPeakon s c q) 2 volume := (Lp.memLp f').ae_eq hae
  have hint : Integrable (fun ξ : ℝ ↦ ‖weightedFourierPeakon s c q ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm
      (continuous_weightedFourierPeakon s c q).aestronglyMeasurable).mp hmem
  set κ : ℝ := c ^ 2 * 4 / (2 * π) ^ 4
  have hκ : 0 < κ := by
    have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    have hpi : 0 < π := Real.pi_pos
    positivity
  have hlow : ∀ ξ : ℝ, κ * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) ≤
      ‖weightedFourierPeakon s c q ξ‖ ^ 2 := by
    intro ξ
    rw [norm_weightedFourierPeakon_sq]
    have hpi : 1 ≤ (2 * π) ^ 2 := by nlinarith [Real.two_le_pi]
    have hden : 1 + (2 * π * ξ) ^ 2 ≤ (2 * π) ^ 2 * (1 + ‖ξ‖ ^ 2) := by
      rw [Real.norm_eq_abs, sq_abs, mul_pow]
      nlinarith [sq_nonneg ξ]
    have hden_sq : (1 + (2 * π * ξ) ^ 2) ^ 2 ≤ (2 * π) ^ 4 * (1 + ‖ξ‖ ^ 2) ^ 2 := by
      calc
        (1 + (2 * π * ξ) ^ 2) ^ 2 ≤ ((2 * π) ^ 2 * (1 + ‖ξ‖ ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hden 2
        _ = (2 * π) ^ 4 * (1 + ‖ξ‖ ^ 2) ^ 2 := by ring
    have hrpow : (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (s - 2) :=
      Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖ξ‖]) (by linarith)
    calc
      κ * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)
          ≤ κ * (1 + ‖ξ‖ ^ 2) ^ (s - 2) :=
        mul_le_mul_of_nonneg_left hrpow hκ.le
      _ = c ^ 2 * 4 * ((1 + ‖ξ‖ ^ 2) ^ s / ((2 * π) ^ 4 * (1 + ‖ξ‖ ^ 2) ^ 2)) := by
        rw [Real.rpow_sub (by positivity), Real.rpow_two]
        dsimp only [κ]; field_simp
      _ ≤ c ^ 2 * 4 * ((1 + ‖ξ‖ ^ 2) ^ s / (1 + (2 * π * ξ) ^ 2) ^ 2) := by
        gcongr
  have hint_crit : Integrable (fun ξ : ℝ ↦ (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) volume := by
    have hmeas : AEStronglyMeasurable
        (fun ξ : ℝ ↦ κ * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) volume := by
      refine Continuous.aestronglyMeasurable ?_
      exact continuous_const.mul ((by fun_prop : Continuous fun ξ : ℝ ↦ 1 + ‖ξ‖ ^ 2).rpow_const
        fun _ ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖_‖ ^ 2).ne')
    have hkint : Integrable (fun ξ : ℝ ↦ κ * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) volume :=
      hint.mono' hmeas (.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hlow ξ)
    simpa only [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul] using hkint.const_mul κ⁻¹
  exact TauCeti.not_integrableOn_rpow_neg_one_add_norm_sq (V := ℝ) volume (r := 1) (by simp)
    isOpen_univ (fun _ _ _ _ ↦ trivial) (ξ := (1 : ℝ)) trivial one_ne_zero hint_crit.integrableOn

/-! ## 3. Parameter Continuity in `H^s(ℝ)` and the Two-Peakon Collision Limit -/

private lemma lp_two_norm_sq_eq_integral {f : Lp ℂ 2 volume} {g : ℝ → ℂ}
    (hfg : (f : ℝ → ℂ) =ᵐ[volume] g) :
    ‖f‖ ^ 2 = ∫ ξ : ℝ, ‖g ξ‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  have hcongr : (fun ξ : ℝ ↦ inner ℂ (f ξ) (f ξ)) =ᵐ[volume]
      fun ξ : ℝ ↦ ((‖g ξ‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [hfg] with ξ hξ
    rw [hξ, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
  rw [integral_congr_ae hcongr, integral_complex_ofReal, RCLike.re_to_complex, Complex.ofReal_re]

private lemma fourier_lp_sub (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    𝓕 (f - g) = 𝓕 f - 𝓕 g :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).map_sub f g

private lemma norm_peakonBessel_sub_sq {s : ℝ} (hs : s < 3 / 2) (c₁ q₁ c₂ q₂ : ℝ) :
    ‖peakonBessel hs c₁ q₁ - peakonBessel hs c₂ q₂‖ ^ 2 =
      ∫ ξ : ℝ, 4 * ((1 + ‖ξ‖ ^ 2) ^ s / (1 + (2 * π * ξ) ^ 2) ^ 2) *
        ‖(c₁ : ℂ) * Complex.exp (-2 * π * q₁ * ξ * Complex.I) -
          (c₂ : ℂ) * Complex.exp (-2 * π * q₂ * ξ * Complex.I)‖ ^ 2 := by
  rw [← BesselPotentialSpace.norm_fourier_toLp_eq, BesselPotentialSpace.toLp_sub, fourier_lp_sub]
  have hae : (((𝓕 (peakonBessel hs c₁ q₁).toLp - 𝓕 (peakonBessel hs c₂ q₂).toLp :
      Lp ℂ 2 volume) : ℝ → ℂ)) =ᵐ[volume]
      fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) * (2 / (1 + (2 * π * ξ) ^ 2)) : ℝ) : ℂ) *
        ((c₁ : ℂ) * Complex.exp (-2 * π * q₁ * ξ * Complex.I) -
          (c₂ : ℂ) * Complex.exp (-2 * π * q₂ * ξ * Complex.I)) := by
    filter_upwards [Lp.coeFn_sub (𝓕 (peakonBessel hs c₁ q₁).toLp) (𝓕 (peakonBessel hs c₂ q₂).toLp),
      coeFn_fourier_toLp_peakonBessel hs c₁ q₁,
      coeFn_fourier_toLp_peakonBessel hs c₂ q₂] with ξ hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
    push_cast; ring
  rw [lp_two_norm_sq_eq_integral hae]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
    div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    show s / 2 * (2 : ℕ) = s by push_cast; ring]
  ring

/-- Explicit weighted Fourier `L²(ℝ)` formula for the squared `H^s(ℝ)` distance between a
two-peakon superposition `peakonBessel hs p₁ q₁ + peakonBessel hs p₂ q₂` and a single peakon
`peakonBessel hs p_star q_star`. -/
theorem norm_twoPeakonBessel_sub_peakonBessel_sq {s : ℝ} (hs : s < 3 / 2)
    (q₁ q₂ p₁ p₂ p_star q_star : ℝ) :
    ‖(peakonBessel hs p₁ q₁ + peakonBessel hs p₂ q₂) - peakonBessel hs p_star q_star‖ ^ 2 =
      4 * ∫ ξ : ℝ, ((1 + ‖ξ‖ ^ 2) ^ s / (1 + (2 * π * ξ) ^ 2) ^ 2) *
        ‖(p₁ : ℂ) * Complex.exp (-2 * π * q₁ * ξ * Complex.I) +
          (p₂ : ℂ) * Complex.exp (-2 * π * q₂ * ξ * Complex.I) -
          (p_star : ℂ) * Complex.exp (-2 * π * q_star * ξ * Complex.I)‖ ^ 2 := by
  rw [← BesselPotentialSpace.norm_fourier_toLp_eq, BesselPotentialSpace.toLp_sub,
    BesselPotentialSpace.toLp_add, fourier_lp_sub, FourierAdd.fourier_add]
  have hae : ((((𝓕 (peakonBessel hs p₁ q₁).toLp + 𝓕 (peakonBessel hs p₂ q₂).toLp) -
      𝓕 (peakonBessel hs p_star q_star).toLp : Lp ℂ 2 volume) : ℝ → ℂ)) =ᵐ[volume]
      fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) * (2 / (1 + (2 * π * ξ) ^ 2)) : ℝ) : ℂ) *
        ((p₁ : ℂ) * Complex.exp (-2 * π * q₁ * ξ * Complex.I) +
          (p₂ : ℂ) * Complex.exp (-2 * π * q₂ * ξ * Complex.I) -
          (p_star : ℂ) * Complex.exp (-2 * π * q_star * ξ * Complex.I)) := by
    filter_upwards [
      Lp.coeFn_sub (𝓕 (peakonBessel hs p₁ q₁).toLp + 𝓕 (peakonBessel hs p₂ q₂).toLp)
        (𝓕 (peakonBessel hs p_star q_star).toLp),
      Lp.coeFn_add (𝓕 (peakonBessel hs p₁ q₁).toLp) (𝓕 (peakonBessel hs p₂ q₂).toLp),
      coeFn_fourier_toLp_peakonBessel hs p₁ q₁,
      coeFn_fourier_toLp_peakonBessel hs p₂ q₂,
      coeFn_fourier_toLp_peakonBessel hs p_star q_star] with ξ hsub hadd h1 h2 h3
    rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, h1, h2, h3]
    push_cast; ring
  rw [lp_two_norm_sq_eq_integral hae, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
    div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    show s / 2 * (2 : ℕ) = s by push_cast; ring]
  ring

/-- For `s < 3 / 2`, the peakon map `(c, q) ↦ peakonBessel hs c q` is jointly continuous from
`ℝ × ℝ` into `H^s(ℝ)`. -/
theorem continuous_peakonBessel {s : ℝ} (hs : s < 3 / 2) :
    Continuous (fun p : ℝ × ℝ ↦ peakonBessel hs p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  set F : ℝ × ℝ → ℝ → ℝ := fun p ξ ↦
    4 * ((1 + ‖ξ‖ ^ 2) ^ s / (1 + (2 * π * ξ) ^ 2) ^ 2) *
      ‖(p.1 : ℂ) * Complex.exp (-2 * π * p.2 * ξ * Complex.I) -
        (p₀.1 : ℂ) * Complex.exp (-2 * π * p₀.2 * ξ * Complex.I)‖ ^ 2
  have hsq : Tendsto (fun p : ℝ × ℝ ↦ ∫ ξ : ℝ, F p ξ) (𝓝 p₀) (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ξ : ℝ ↦ 4 * (2 * |p₀.1| + 1) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (s - 2)) ?_ ?_ ?_ ?_
    · refine .of_forall fun p ↦ Continuous.aestronglyMeasurable ?_
      have h1 : Continuous fun ξ : ℝ ↦ (1 + ‖ξ‖ ^ 2) ^ s :=
        (by fun_prop : Continuous fun ξ : ℝ ↦ 1 + ‖ξ‖ ^ 2).rpow_const fun _ ↦
          Or.inl (by positivity : (0 : ℝ) < 1 + ‖_‖ ^ 2).ne'
      have h2 : Continuous fun ξ : ℝ ↦ (1 + (2 * π * ξ) ^ 2) ^ 2 := by fun_prop
      have h3 : Continuous fun ξ : ℝ ↦ 4 * ((1 + ‖ξ‖ ^ 2) ^ s / (1 + (2 * π * ξ) ^ 2) ^ 2) :=
        continuous_const.mul (h1.div h2 fun _ ↦ (by positivity : (0 : ℝ) < _).ne')
      have h4 : Continuous fun ξ : ℝ ↦
          ‖(p.1 : ℂ) * Complex.exp (-2 * π * p.2 * ξ * Complex.I) -
            (p₀.1 : ℂ) * Complex.exp (-2 * π * p₀.2 * ξ * Complex.I)‖ ^ 2 := by fun_prop
      exact h3.mul h4
    · filter_upwards [Metric.ball_mem_nhds p₀ zero_lt_one] with p hp
      refine .of_forall fun ξ ↦ ?_
      have hp1 : |p.1 - p₀.1| ≤ 1 := by
        have hdist : dist p p₀ < 1 := Metric.mem_ball.mp hp
        exact (le_max_left |p.1 - p₀.1| |p.2 - p₀.2|).trans hdist.le
      have hnorm_osc :
          ‖(p.1 : ℂ) * Complex.exp (-2 * π * p.2 * ξ * Complex.I) -
            (p₀.1 : ℂ) * Complex.exp (-2 * π * p₀.2 * ξ * Complex.I)‖ ≤ 2 * |p₀.1| + 1 := by
        calc
          ‖(p.1 : ℂ) * Complex.exp (-2 * π * p.2 * ξ * Complex.I) -
              (p₀.1 : ℂ) * Complex.exp (-2 * π * p₀.2 * ξ * Complex.I)‖
              ≤ ‖(p.1 : ℂ) * Complex.exp (-2 * π * p.2 * ξ * Complex.I)‖ +
                  ‖(p₀.1 : ℂ) * Complex.exp (-2 * π * p₀.2 * ξ * Complex.I)‖ :=
            norm_sub_le _ _
          _ = |p.1| + |p₀.1| := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs,
              norm_exp_two_pi_mul_I p.2 ξ, norm_exp_two_pi_mul_I p₀.2 ξ, mul_one, mul_one]
          _ ≤ 2 * |p₀.1| + 1 := by linarith [abs_sub_abs_le_abs_sub p.1 p₀.1]
      have hosc_sq :
          ‖(p.1 : ℂ) * Complex.exp (-2 * π * p.2 * ξ * Complex.I) -
            (p₀.1 : ℂ) * Complex.exp (-2 * π * p₀.2 * ξ * Complex.I)‖ ^ 2 ≤
            (2 * |p₀.1| + 1) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_osc 2
      rw [Real.norm_of_nonneg (by dsimp only [F]; positivity)]
      dsimp only [F]
      calc
        4 * ((1 + ‖ξ‖ ^ 2) ^ s / (1 + (2 * π * ξ) ^ 2) ^ 2) *
            ‖(p.1 : ℂ) * Complex.exp (-2 * π * p.2 * ξ * Complex.I) -
              (p₀.1 : ℂ) * Complex.exp (-2 * π * p₀.2 * ξ * Complex.I)‖ ^ 2
            ≤ 4 * (1 + ‖ξ‖ ^ 2) ^ (s - 2) * (2 * |p₀.1| + 1) ^ 2 := by
          gcongr
          exact bessel_lorentzian_le s ξ
        _ = 4 * (2 * |p₀.1| + 1) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (s - 2) := by ring
    · exact (integrable_one_add_norm_sq_rpow_sub_two hs).const_mul (4 * (2 * |p₀.1| + 1) ^ 2)
    · refine .of_forall fun ξ ↦ ?_
      have hcont_p : Continuous fun p : ℝ × ℝ ↦ F p ξ := by dsimp only [F]; fun_prop
      have hF0 : F p₀ ξ = 0 := by simp [F]
      rw [← hF0]
      exact hcont_p.tendsto p₀
  simp only [integral_zero] at hsq
  have hF_eq : (fun p : ℝ × ℝ ↦ ‖peakonBessel hs p.1 p.2 - peakonBessel hs p₀.1 p₀.2‖ ^ 2) =
      fun p ↦ ∫ ξ : ℝ, F p ξ :=
    funext fun p ↦ norm_peakonBessel_sub_sq hs p.1 p.2 p₀.1 p₀.2
  have hsq' : Tendsto
      (fun p : ℝ × ℝ ↦ ‖peakonBessel hs p.1 p.2 - peakonBessel hs p₀.1 p₀.2‖ ^ 2)
      (𝓝 p₀) (𝓝 0) := by
    rwa [hF_eq]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq'
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- As `t → T⁻`, if `q₁(t) → q₁_lim`, `q₂(t) → q₂_lim`, `p₁(t) → p₁_lim`, and `p₂(t) → p₂_lim`,
and either the two peaks collide (`q₁_lim = q₂_lim`), one of the limiting amplitudes vanishes, or
both limiting amplitudes vanish (in which case the choice of `q_star` is unconstrained), then the
two-peakon superposition converges in `H^s(ℝ)` (`s < 3 / 2`) to the single collision peakon
`peakonBessel hs p_star q_star`. -/
theorem tendsto_twoPeakonBessel_collision {s : ℝ} (hs : s < 3 / 2)
    {q₁ q₂ p₁ p₂ : ℝ → ℝ} {T q₁_lim q₂_lim p₁_lim p₂_lim p_star q_star : ℝ}
    (hq₁ : Tendsto q₁ (𝓝[<] T) (𝓝 q₁_lim))
    (hq₂ : Tendsto q₂ (𝓝[<] T) (𝓝 q₂_lim))
    (hp₁ : Tendsto p₁ (𝓝[<] T) (𝓝 p₁_lim))
    (hp₂ : Tendsto p₂ (𝓝[<] T) (𝓝 p₂_lim))
    (hcoll : (q₁_lim = q₂_lim ∧ q_star = q₁_lim ∧ p_star = p₁_lim + p₂_lim) ∨
      (p₁_lim = 0 ∧ q_star = q₂_lim ∧ p_star = p₂_lim) ∨
      (p₂_lim = 0 ∧ q_star = q₁_lim ∧ p_star = p₁_lim) ∨
      (p₁_lim = 0 ∧ p₂_lim = 0 ∧ p_star = 0)) :
    Tendsto (fun t ↦ ‖(peakonBessel hs (p₁ t) (q₁ t) + peakonBessel hs (p₂ t) (q₂ t)) -
      peakonBessel hs p_star q_star‖) (𝓝[<] T) (𝓝 0) := by
  have ht1 : Tendsto (fun t ↦ peakonBessel hs (p₁ t) (q₁ t)) (𝓝[<] T)
      (𝓝 (peakonBessel hs p₁_lim q₁_lim)) :=
    ((continuous_peakonBessel hs).tendsto (p₁_lim, q₁_lim)).comp (hp₁.prodMk_nhds hq₁)
  have ht2 : Tendsto (fun t ↦ peakonBessel hs (p₂ t) (q₂ t)) (𝓝[<] T)
      (𝓝 (peakonBessel hs p₂_lim q₂_lim)) :=
    ((continuous_peakonBessel hs).tendsto (p₂_lim, q₂_lim)).comp (hp₂.prodMk_nhds hq₂)
  have hlim_eq :
      peakonBessel hs p₁_lim q₁_lim + peakonBessel hs p₂_lim q₂_lim =
        peakonBessel hs p_star q_star := by
    rcases hcoll with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact (peakonBessel_add_left hs _ _ _).symm
    · simp
    · simp
    · simp
  exact tendsto_iff_norm_sub_tendsto_zero.mp (hlim_eq ▸ ht1.add ht2)

/-- Specialization of `Papers.arxiv_2002_00399.tendsto_twoPeakonBessel_collision` to peak
position collision
`q₁(t), q₂(t) → q_star` as `t → T⁻`, yielding `H^s(ℝ)` convergence to
`peakonBessel hs (p₁_lim + p₂_lim) q_star`. -/
theorem tendsto_twoPeakonBessel_of_pos_eq {s : ℝ} (hs : s < 3 / 2)
    {q₁ q₂ p₁ p₂ : ℝ → ℝ} {T q_star p₁_lim p₂_lim : ℝ}
    (hq₁ : Tendsto q₁ (𝓝[<] T) (𝓝 q_star))
    (hq₂ : Tendsto q₂ (𝓝[<] T) (𝓝 q_star))
    (hp₁ : Tendsto p₁ (𝓝[<] T) (𝓝 p₁_lim))
    (hp₂ : Tendsto p₂ (𝓝[<] T) (𝓝 p₂_lim)) :
    Tendsto (fun t ↦ ‖(peakonBessel hs (p₁ t) (q₁ t) + peakonBessel hs (p₂ t) (q₂ t)) -
      peakonBessel hs (p₁_lim + p₂_lim) q_star‖) (𝓝[<] T) (𝓝 0) :=
  tendsto_twoPeakonBessel_collision hs hq₁ hq₂ hp₁ hp₂ (Or.inl ⟨rfl, rfl, rfl⟩)

/-- Specialization of `Papers.arxiv_2002_00399.tendsto_twoPeakonBessel_collision` when the first
peak
amplitude vanishes (`p₁(t) → 0`) as `t → T⁻`. -/
theorem tendsto_twoPeakonBessel_of_first_zero {s : ℝ} (hs : s < 3 / 2)
    {q₁ q₂ p₁ p₂ : ℝ → ℝ} {T q₁_lim q_star p_star : ℝ}
    (hq₁ : Tendsto q₁ (𝓝[<] T) (𝓝 q₁_lim))
    (hq₂ : Tendsto q₂ (𝓝[<] T) (𝓝 q_star))
    (hp₁ : Tendsto p₁ (𝓝[<] T) (𝓝 0))
    (hp₂ : Tendsto p₂ (𝓝[<] T) (𝓝 p_star)) :
    Tendsto (fun t ↦ ‖(peakonBessel hs (p₁ t) (q₁ t) + peakonBessel hs (p₂ t) (q₂ t)) -
      peakonBessel hs p_star q_star‖) (𝓝[<] T) (𝓝 0) :=
  tendsto_twoPeakonBessel_collision hs hq₁ hq₂ hp₁ hp₂ (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

/-- Specialization of `Papers.arxiv_2002_00399.tendsto_twoPeakonBessel_collision` when the
second peak
amplitude vanishes (`p₂(t) → 0`) as `t → T⁻`. -/
theorem tendsto_twoPeakonBessel_of_second_zero {s : ℝ} (hs : s < 3 / 2)
    {q₁ q₂ p₁ p₂ : ℝ → ℝ} {T q_star q₂_lim p_star : ℝ}
    (hq₁ : Tendsto q₁ (𝓝[<] T) (𝓝 q_star))
    (hq₂ : Tendsto q₂ (𝓝[<] T) (𝓝 q₂_lim))
    (hp₁ : Tendsto p₁ (𝓝[<] T) (𝓝 p_star))
    (hp₂ : Tendsto p₂ (𝓝[<] T) (𝓝 0)) :
    Tendsto (fun t ↦ ‖(peakonBessel hs (p₁ t) (q₁ t) + peakonBessel hs (p₂ t) (q₂ t)) -
      peakonBessel hs p_star q_star‖) (𝓝[<] T) (𝓝 0) :=
  tendsto_twoPeakonBessel_collision hs hq₁ hq₂ hp₁ hp₂
    (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))

/-- Specialization of `Papers.arxiv_2002_00399.tendsto_twoPeakonBessel_collision` when both peak
amplitudes
vanish (`p₁(t) → 0` and `p₂(t) → 0`) as `t → T⁻`: the choice of center `q_star` is unconstrained
because `peakonBessel hs 0 q_star = 0`. -/
theorem tendsto_twoPeakonBessel_of_both_zero {s : ℝ} (hs : s < 3 / 2)
    {q₁ q₂ p₁ p₂ : ℝ → ℝ} {T q₁_lim q₂_lim : ℝ} (q_star : ℝ)
    (hq₁ : Tendsto q₁ (𝓝[<] T) (𝓝 q₁_lim))
    (hq₂ : Tendsto q₂ (𝓝[<] T) (𝓝 q₂_lim))
    (hp₁ : Tendsto p₁ (𝓝[<] T) (𝓝 0))
    (hp₂ : Tendsto p₂ (𝓝[<] T) (𝓝 0)) :
    Tendsto (fun t ↦ ‖(peakonBessel hs (p₁ t) (q₁ t) + peakonBessel hs (p₂ t) (q₂ t)) -
      peakonBessel hs 0 q_star‖) (𝓝[<] T) (𝓝 0) :=
  tendsto_twoPeakonBessel_collision hs hq₁ hq₂ hp₁ hp₂
    (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))

/-! ## 4. Distinctness of Genuine Two-Peakon Superpositions from Single Peakons -/

/-- A genuine two-peakon superposition in `H^s(ℝ)` (`s < 3 / 2`) with distinct centers `q₁ ≠ q₂`
and nonzero amplitudes `p₁ ≠ 0`, `p₂ ≠ 0` is never equal to any single peakon
`peakonBessel hs p_star c`. -/
theorem twoPeakonBessel_ne_peakonBessel {s : ℝ} (hs : s < 3 / 2)
    {q₁ q₂ p₁ p₂ : ℝ} (hq : q₁ ≠ q₂) (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (p_star c : ℝ) :
    peakonBessel hs p₁ q₁ + peakonBessel hs p₂ q₂ ≠ peakonBessel hs p_star c := by
  intro heq
  have hlp : 𝓕 (peakonBessel hs p₁ q₁).toLp + 𝓕 (peakonBessel hs p₂ q₂).toLp =
      𝓕 (peakonBessel hs p_star c).toLp := by
    rw [← FourierAdd.fourier_add, ← BesselPotentialSpace.toLp_add, heq]
  have hae : (fun ξ : ℝ ↦ weightedFourierPeakon s p₁ q₁ ξ + weightedFourierPeakon s p₂ q₂ ξ)
      =ᵐ[volume] weightedFourierPeakon s p_star c := by
    have h1 : (((𝓕 (peakonBessel hs p₁ q₁).toLp + 𝓕 (peakonBessel hs p₂ q₂).toLp :
        Lp ℂ 2 volume) : ℝ → ℂ)) =ᵐ[volume]
        fun ξ : ℝ ↦ weightedFourierPeakon s p₁ q₁ ξ + weightedFourierPeakon s p₂ q₂ ξ := by
      filter_upwards [
        Lp.coeFn_add (𝓕 (peakonBessel hs p₁ q₁).toLp) (𝓕 (peakonBessel hs p₂ q₂).toLp),
        coeFn_fourier_toLp_peakonBessel hs p₁ q₁,
        coeFn_fourier_toLp_peakonBessel hs p₂ q₂] with ξ hadd ha hb
      rw [hadd, Pi.add_apply, ha, hb, weightedFourierPeakon_eq, weightedFourierPeakon_eq]
    have h2 : ((𝓕 (peakonBessel hs p_star c).toLp : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
        weightedFourierPeakon s p_star c := by
      filter_upwards [coeFn_fourier_toLp_peakonBessel hs p_star c] with ξ hc
      rw [hc, weightedFourierPeakon_eq]
    exact h1.symm.trans (hlp ▸ h2)
  have hfun : (fun ξ : ℝ ↦ weightedFourierPeakon s p₁ q₁ ξ + weightedFourierPeakon s p₂ q₂ ξ) =
      weightedFourierPeakon s p_star c :=
    Continuous.ae_eq_iff_eq volume
      ((continuous_weightedFourierPeakon s p₁ q₁).add (continuous_weightedFourierPeakon s p₂ q₂))
      (continuous_weightedFourierPeakon s p_star c) |>.mp hae
  have hosc : ∀ ξ : ℝ,
      ‖(p₁ : ℂ) * Complex.exp (2 * π * (q₂ - q₁) * ξ * Complex.I) + (p₂ : ℂ)‖ = |p_star| := by
    intro ξ
    have hpt := congrFun hfun ξ
    rw [weightedFourierPeakon_eq, weightedFourierPeakon_eq, weightedFourierPeakon_eq] at hpt
    set w : ℂ := (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * ((2 / (1 + (2 * π * ξ) ^ 2) : ℝ) : ℂ)
    have hw_ne : w ≠ 0 := by
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
        (Complex.ofReal_ne_zero.mpr (by positivity))
    have hcancel : (p₁ : ℂ) * Complex.exp (-2 * π * q₁ * ξ * Complex.I) +
        (p₂ : ℂ) * Complex.exp (-2 * π * q₂ * ξ * Complex.I) =
        (p_star : ℂ) * Complex.exp (-2 * π * c * ξ * Complex.I) := by
      apply mul_left_cancel₀ hw_ne
      linear_combination hpt
    have hshift : (p₁ : ℂ) * Complex.exp (2 * π * (q₂ - q₁) * ξ * Complex.I) + (p₂ : ℂ) =
        (p_star : ℂ) * Complex.exp (2 * π * (q₂ - c) * ξ * Complex.I) := by
      have hm := congrArg (Complex.exp (2 * π * q₂ * ξ * Complex.I) * ·) hcancel
      have he1 : Complex.exp (2 * π * q₂ * ξ * Complex.I) *
          ((p₁ : ℂ) * Complex.exp (-2 * π * q₁ * ξ * Complex.I)) =
          (p₁ : ℂ) * Complex.exp (2 * π * (q₂ - q₁) * ξ * Complex.I) := by
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring
      have he2 : Complex.exp (2 * π * q₂ * ξ * Complex.I) *
          ((p₂ : ℂ) * Complex.exp (-2 * π * q₂ * ξ * Complex.I)) = (p₂ : ℂ) := by
        rw [mul_left_comm, ← Complex.exp_add, show 2 * π * q₂ * ξ * Complex.I +
          -2 * π * q₂ * ξ * Complex.I = 0 by ring, Complex.exp_zero, mul_one]
      have he3 : Complex.exp (2 * π * q₂ * ξ * Complex.I) *
          ((p_star : ℂ) * Complex.exp (-2 * π * c * ξ * Complex.I)) =
          (p_star : ℂ) * Complex.exp (2 * π * (q₂ - c) * ξ * Complex.I) := by
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring
      rw [mul_add, he1, he2, he3] at hm
      exact hm
    rw [hshift, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show (2 * π * (q₂ - c) * ξ * Complex.I : ℂ) =
        -2 * π * ((c - q₂ : ℝ) : ℂ) * ξ * Complex.I by push_cast; ring,
      norm_exp_two_pi_mul_I (c - q₂) ξ, mul_one]
  have h0 : |p₁ + p₂| = |p_star| := by
    have h := hosc 0
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  have hhalf : |p₂ - p₁| = |p_star| := by
    have hq_sub : q₂ - q₁ ≠ 0 := sub_ne_zero.mpr hq.symm
    have h := hosc (1 / (2 * (q₂ - q₁)))
    have hexp_arg : (2 * π * (q₂ - q₁) * ↑(1 / (2 * (q₂ - q₁))) * Complex.I : ℂ) =
        π * Complex.I := by
      have hq_c : (q₂ : ℂ) - q₁ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hq.symm)
      push_cast
      field_simp [hq_c]
    rw [hexp_arg, Complex.exp_pi_mul_I, mul_neg_one, neg_add_eq_sub, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  have hsq_eq : (p₁ + p₂) ^ 2 = (p₂ - p₁) ^ 2 := by
    rw [← sq_abs (p₁ + p₂), ← sq_abs (p₂ - p₁), h0, hhalf]
  have hprod : p₁ * p₂ = 0 := by linarith
  exact mul_ne_zero hp₁ hp₂ hprod

/-- A genuine two-peakon superposition in `H^s(ℝ)` (`s < 3 / 2`) with `q₁ ≠ q₂`, `p₁ ≠ 0`, and
`p₂ ≠ 0` is nonzero. -/
theorem twoPeakonBessel_ne_zero {s : ℝ} (hs : s < 3 / 2)
    {q₁ q₂ p₁ p₂ : ℝ} (hq : q₁ ≠ q₂) (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) :
    peakonBessel hs p₁ q₁ + peakonBessel hs p₂ q₂ ≠ 0 := by
  simpa using twoPeakonBessel_ne_peakonBessel hs hq hp₁ hp₂ 0 0

end Papers.arxiv_2002_00399
