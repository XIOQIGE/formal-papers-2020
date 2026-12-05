module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pankaj Jain, "Classical inequalities for
   pseudo-integral", arXiv:2006.06927v1, https://arxiv.org/abs/2006.06927. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2006_06927.PseudoAlgebra

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Pseudo-Young and Pseudo-Hölder Inequalities (Sections 3.1–3.2)

This module formalizes Sections 3.1 and 3.2 of Pankaj Jain's preprint
"Classical inequalities for pseudo-integral" (`arXiv:2006.06927v1`), together with sharp
counterexamples and non-degenerate witnesses on nonlinear generators (Section 3.3 on
pseudo-Minkowski inequalities lives in `Papers.arxiv_2006_06927.Minkowski`):

1. **Pseudo-Young inequalities (Theorems 3.1 and 3.2)**:
   * `gYoung_le_of_strictMono` / `gYoung_ge_of_strictAnti` (`1 < p < ∞` with `0_g ≤ a, b` for
     increasing `g`, and `0 ≤ g a, g b` for decreasing `g`).
   * `gYoung_reverse_ge_of_strictMono` / `gYoung_reverse_le_of_strictAnti` (`p < 1, p ≠ 0`, with
     strict positivity `0 < g a` and `0 < g b`).
   * Sharp non-totalized counterexamples showing why decreasing-generator Young and reverse Young
     require `0 ≤ g a, g b` (`0 < g a, g b` when `p < 0`) rather than `a, b ∈ ℝ_g⁺` (`0_g ≤ a, b`).
2. **Pseudo-Lebesgue functionals and Proposition 3.4**:
   * `gLpNorm`, `gWeightedLpNorm`, `gAbsWeightedLpNorm`, `gIntegrable`, and the exact identity
     `gLpNorm_eq_gInv_gWeightedLpNorm` connecting `[f]_{p, ℝ_g}^g` and `g⁻¹([g ∘ f]_{p, g, ℝ})`,
     covering both `p > 0` and `p < 0`.
3. **Pseudo-Hölder and Reverse Pseudo-Hölder inequalities (Theorems 3.5, 3.6, 3.7, 3.8)**:
   * `gHolder_le_of_strictMono` / `gHolder_ge_of_strictAnti` (Theorem 3.5).
   * `gHolder_general_le_of_strictMono` / `gHolder_general_ge_of_strictAnti` (Theorem 3.6), using
     `[h]_{q, ℝ_g}^g <_g ∞` (with a counterexample for the source typo `p'` for `q`).
   * `gLp_interpolation_le_of_strictMono` / `gLp_interpolation_ge_of_strictAnti` (Theorem 3.7).
   * `gHolder_reverse_ge_of_strictMono` / `gHolder_reverse_le_of_strictAnti` (Theorem 3.8,
     `0 < p < 1`) and `gHolder_reverse_neg_ge_of_strictMono` /
     `gHolder_reverse_neg_le_of_strictAnti` (`p < 0`), with non-vanishing a.e. domain guards.

## Main declarations

* `Papers.arxiv_2006_06927.gYoung_le_of_strictMono`,
  `Papers.arxiv_2006_06927.gYoung_ge_of_strictAnti`: Theorem 3.1.
* `Papers.arxiv_2006_06927.gYoung_reverse_ge_of_strictMono`,
  `Papers.arxiv_2006_06927.gYoung_reverse_le_of_strictAnti`: Theorem 3.2.
* `Papers.arxiv_2006_06927.gLpNorm`, `Papers.arxiv_2006_06927.gWeightedLpNorm`,
  `Papers.arxiv_2006_06927.gAbsWeightedLpNorm`, `Papers.arxiv_2006_06927.gIntegrable`,
  `Papers.arxiv_2006_06927.gLpNorm_eq_gInv_gWeightedLpNorm`: Proposition 3.4.
* `Papers.arxiv_2006_06927.gHolder_le_of_strictMono`,
  `Papers.arxiv_2006_06927.gHolder_ge_of_strictAnti`: Theorem 3.5.
* `Papers.arxiv_2006_06927.gHolder_general_le_of_strictMono`,
  `Papers.arxiv_2006_06927.gHolder_general_ge_of_strictAnti`: Theorem 3.6.
* `Papers.arxiv_2006_06927.gLp_interpolation_le_of_strictMono`,
  `Papers.arxiv_2006_06927.gLp_interpolation_ge_of_strictAnti`: Theorem 3.7.
* `Papers.arxiv_2006_06927.gHolder_reverse_ge_of_strictMono`,
  `Papers.arxiv_2006_06927.gHolder_reverse_le_of_strictAnti`,
  `Papers.arxiv_2006_06927.gHolder_reverse_neg_ge_of_strictMono`,
  `Papers.arxiv_2006_06927.gHolder_reverse_neg_le_of_strictAnti`: Theorem 3.8.

## Source correspondence

* Section 3.1 (`main.tex` lines 312–414): Theorems 3.1 and 3.2.
* Section 3.2 (`main.tex` lines 420–617): Equation (3.10), Proposition 3.4, and Theorems 3.5–3.8.

## Implementation notes

Theorems 3.1(b), 3.2(b), 3.5(b), 3.6(a)–(b), 3.7(b), and 3.8(b) use the domain conditions
`0 ≤ g x` (`0 < g x` for negative exponents) in place of `x ∈ ℝ_g⁺`, replace `g'` by `|g'|` in
decreasing-generator `L^p` functionals, or replace `p'` with `q` in Theorem 3.6(a). See
`README.md` (`## Formalization Notes`) and the verified counterexamples in this module.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2006_06927

/-! ### 1. Conjugate Exponents and Classical Real/Measure Helpers -/

section Helpers

/-- Conjugate exponent `p' = p / (p - 1)` satisfying `1 / p + 1 / p' = 1` for `p ≠ 1`. -/
noncomputable def conjExp (p : ℝ) : ℝ := p / (p - 1)

/-- Definitional expansion of `conjExp`. -/
theorem conjExp_def (p : ℝ) : conjExp p = p / (p - 1) := rfl

/-- Conjugate exponent identity `1 / p + 1 / conjExp p = 1` whenever `p ≠ 0` and `p ≠ 1`. -/
theorem one_div_add_one_div_conjExp {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    1 / p + 1 / conjExp p = 1 := by
  rw [conjExp_def]
  have hp1' : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  field_simp [hp0, hp1']
  ring

/-- `p` and `conjExp p` form a `Real.HolderConjugate` pair whenever `1 < p`. -/
theorem holderConjugate_conjExp {p : ℝ} (hp : 1 < p) : p.HolderConjugate (conjExp p) := by
  rw [Real.holderConjugate_iff]
  refine ⟨hp, ?_⟩
  simpa [one_div] using one_div_add_one_div_conjExp (zero_lt_one.trans hp).ne' hp.ne'

/-- When `0 < p < 1`, `conjExp p < 0`. -/
theorem conjExp_neg_of_Ioo {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : conjExp p < 0 := by
  rw [conjExp_def]
  exact div_neg_of_pos_of_neg hp0 (sub_neg.mpr hp1)

/-- When `p < 0`, `0 < conjExp p < 1`. -/
theorem conjExp_Ioo_of_neg {p : ℝ} (hp : p < 0) : 0 < conjExp p ∧ conjExp p < 1 := by
  rw [conjExp_def]
  have hm : p - 1 < 0 := by linarith
  refine ⟨div_pos_of_neg_of_neg hp hm, ?_⟩
  rw [div_lt_one_of_neg hm]
  linarith

/-- Involution property `conjExp (conjExp p) = p` for `p ≠ 0`, `p ≠ 1`. -/
theorem conjExp_conjExp {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    conjExp (conjExp p) = p := by
  rw [conjExp_def, conjExp_def]
  have hp1' : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  have hden : p / (p - 1) - 1 ≠ 0 := by
    have : p / (p - 1) - 1 = 1 / (p - 1) := by
      field_simp [hp1']
      ring
    rw [this]
    exact one_div_ne_zero hp1'
  field_simp [hp0, hp1', hden]
  ring

/-- Classical reverse Young inequality for `0 < p < 1` and `u, v > 0`. -/
private lemma real_reverse_young_Ioo {u v p : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hp0 : 0 < p) (hp1 : p < 1) :
    u ^ p / p + v ^ conjExp p / conjExp p ≤ u * v := by
  set r : ℝ := 1 / p
  set s : ℝ := -conjExp p / p
  have hr1 : 1 < r := one_lt_one_div hp0 hp1
  have hrs : r.HolderConjugate s := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr1, ?_⟩
    have hq : conjExp p ≠ 0 := (conjExp_neg_of_Ioo hp0 hp1).ne
    have hcp : 1 / p + 1 / conjExp p = 1 := one_div_add_one_div_conjExp hp0.ne' hp1.ne
    have h1 : (1 / p)⁻¹ + (-conjExp p / p)⁻¹ = 1 := by
      field_simp [hp0.ne', hq]
      field_simp [hp0.ne', hq] at hcp
      linarith
    simpa [r, s] using h1
  have hx : 0 ≤ (u * v) ^ p := (Real.rpow_pos_of_pos (mul_pos hu hv) p).le
  have hy : 0 ≤ v ^ (-p) := (Real.rpow_pos_of_pos hv (-p)).le
  have hyoung := Real.young_inequality_of_nonneg hx hy hrs
  have hxy : (u * v) ^ p * v ^ (-p) = u ^ p := by
    rw [Real.mul_rpow hu.le hv.le, mul_assoc, ← Real.rpow_add hv, add_neg_cancel,
      Real.rpow_zero, mul_one]
  have hxr : ((u * v) ^ p) ^ r / r = p * (u * v) := by
    rw [← Real.rpow_mul (mul_pos hu hv).le, show p * r = 1 by simp [r, hp0.ne'],
      Real.rpow_one, show r = 1 / p by rfl]
    field_simp [hp0.ne']
  have hys : (v ^ (-p)) ^ s / s = (-p / conjExp p) * v ^ conjExp p := by
    have hps : -p * s = conjExp p := by
      simp only [s]
      field_simp [hp0.ne']
    rw [← Real.rpow_mul hv.le, hps]
    have hq : conjExp p ≠ 0 := (conjExp_neg_of_Ioo hp0 hp1).ne
    simp only [s]
    field_simp [hp0.ne', hq]
  rw [hxy, hxr, hys] at hyoung
  have hlin : u ^ p - (-p / conjExp p) * v ^ conjExp p ≤ p * (u * v) := by linarith
  have hdiv := div_le_div_of_nonneg_right hlin hp0.le
  have hlhs : (u ^ p - (-p / conjExp p) * v ^ conjExp p) / p =
      u ^ p / p + v ^ conjExp p / conjExp p := by
    have hq : conjExp p ≠ 0 := (conjExp_neg_of_Ioo hp0 hp1).ne
    field_simp [hp0.ne', hq]
    ring
  have hrhs : (p * (u * v)) / p = u * v := mul_div_cancel_left₀ _ hp0.ne'
  rwa [hlhs, hrhs] at hdiv

/-- Classical reverse Young inequality for `p < 1`, `p ≠ 0`, and `u, v > 0`. -/
theorem real_reverse_young {u v p : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hp0 : p ≠ 0) (hp1 : p < 1) :
    u ^ p / p + v ^ conjExp p / conjExp p ≤ u * v := by
  rcases lt_or_gt_of_ne hp0 with hpneg | hppos
  · obtain ⟨hq0, hq1⟩ := conjExp_Ioo_of_neg hpneg
    have h := real_reverse_young_Ioo hv hu hq0 hq1
    rw [conjExp_conjExp hp0 hp1.ne] at h
    linarith [mul_comm u v]
  · exact real_reverse_young_Ioo hu hv hppos hp1

/-- Classical weighted Hölder inequality for nonnegative measurable functions on `(ℝ, w · dx)`
when `1 < p` and `w ≥ 0`. -/
private lemma integral_weighted_holder_of_nonneg {f h w : ℝ → ℝ}
    (hf_meas : Measurable f) (hh_meas : Measurable h) (hw_meas : Measurable w)
    (hf_nn : ∀ x, 0 ≤ f x) (hh_nn : ∀ x, 0 ≤ h x) (hw_nn : ∀ x, 0 ≤ w x)
    {p : ℝ} (hp : 1 < p)
    (hf_int : Integrable (fun x ↦ f x ^ p * w x) volume)
    (hh_int : Integrable (fun x ↦ h x ^ conjExp p * w x) volume) :
    Integrable (fun x ↦ f x * h x * w x) volume ∧
      ∫ x, f x * h x * w x ≤
        (∫ x, f x ^ p * w x) ^ (1 / p) * (∫ x, h x ^ conjExp p * w x) ^ (1 / conjExp p) := by
  have hpq : p.HolderConjugate (conjExp p) := holderConjugate_conjExp hp
  have h_pt : ∀ x, f x * h x * w x ≤
      (f x ^ p * w x) / p + (h x ^ conjExp p * w x) / conjExp p := fun x ↦ by
    have h1 := Real.young_inequality_of_nonneg (hf_nn x) (hh_nn x) hpq
    have h2 := mul_le_mul_of_nonneg_right h1 (hw_nn x)
    linarith [show (f x ^ p / p + h x ^ conjExp p / conjExp p) * w x =
      (f x ^ p * w x) / p + (h x ^ conjExp p * w x) / conjExp p by ring]
  have hmeas_prod : AEStronglyMeasurable (fun x ↦ f x * h x * w x) volume :=
    ((hf_meas.mul hh_meas).mul hw_meas).aestronglyMeasurable
  have hint_prod : Integrable (fun x ↦ f x * h x * w x) volume := by
    refine ((hf_int.div_const p).add (hh_int.div_const (conjExp p))).mono' hmeas_prod ?_
    refine ae_of_all _ fun x ↦ ?_
    have hnn1 : 0 ≤ f x * h x * w x := mul_nonneg (mul_nonneg (hf_nn x) (hh_nn x)) (hw_nn x)
    rw [Real.norm_of_nonneg hnn1]
    exact h_pt x
  refine ⟨hint_prod, ?_⟩
  set F : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
  set H : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (h x)
  set W : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (w x)
  set μ : Measure ℝ := volume.withDensity W
  have hW_meas : Measurable W := hw_meas.ennreal_ofReal
  have hF_meas : Measurable F := hf_meas.ennreal_ofReal
  have hH_meas : Measurable H := hh_meas.ennreal_ofReal
  have h_enn := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hF_meas.aemeasurable hH_meas.aemeasurable
  have h_lhs : ∫⁻ x, (F * H) x ∂μ = ENNReal.ofReal (∫ x, f x * h x * w x) := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hW_meas.aemeasurable
      (hF_meas.mul hH_meas).aemeasurable]
    have hmul : (fun x ↦ W x * (F * H) x) = fun x ↦ ENNReal.ofReal (f x * h x * w x) := by
      ext x
      simp only [Pi.mul_apply, F, H, W]
      rw [← ENNReal.ofReal_mul (hf_nn x), ← ENNReal.ofReal_mul (hw_nn x), mul_comm (w x)]
    change ∫⁻ x, W x * (F * H) x ∂volume = ENNReal.ofReal (∫ x, f x * h x * w x)
    rw [hmul, ← ofReal_integral_eq_lintegral_ofReal hint_prod
      (ae_of_all _ fun x ↦ mul_nonneg (mul_nonneg (hf_nn x) (hh_nn x)) (hw_nn x))]
  have h_fp : ∫⁻ x, F x ^ p ∂μ = ENNReal.ofReal (∫ x, f x ^ p * w x) := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hW_meas.aemeasurable
      (hF_meas.pow_const p).aemeasurable]
    have hmul : (fun x ↦ W x * F x ^ p) = fun x ↦ ENNReal.ofReal (f x ^ p * w x) := by
      ext x
      simp only [F, W]
      rw [ENNReal.ofReal_rpow_of_nonneg (hf_nn x) hpq.nonneg,
        ← ENNReal.ofReal_mul (hw_nn x), mul_comm (w x)]
    change ∫⁻ x, W x * F x ^ p ∂volume = ENNReal.ofReal (∫ x, f x ^ p * w x)
    rw [hmul, ← ofReal_integral_eq_lintegral_ofReal hf_int
      (ae_of_all _ fun x ↦ mul_nonneg (Real.rpow_nonneg (hf_nn x) p) (hw_nn x))]
  have h_hq : ∫⁻ x, H x ^ conjExp p ∂μ = ENNReal.ofReal (∫ x, h x ^ conjExp p * w x) := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hW_meas.aemeasurable
      (hH_meas.pow_const (conjExp p)).aemeasurable]
    have hmul : (fun x ↦ W x * H x ^ conjExp p) =
        fun x ↦ ENNReal.ofReal (h x ^ conjExp p * w x) := by
      ext x
      simp only [H, W]
      rw [ENNReal.ofReal_rpow_of_nonneg (hh_nn x) hpq.symm.nonneg,
        ← ENNReal.ofReal_mul (hw_nn x), mul_comm (w x)]
    change ∫⁻ x, W x * H x ^ conjExp p ∂volume = ENNReal.ofReal (∫ x, h x ^ conjExp p * w x)
    rw [hmul, ← ofReal_integral_eq_lintegral_ofReal hh_int
      (ae_of_all _ fun x ↦ mul_nonneg (Real.rpow_nonneg (hh_nn x) (conjExp p)) (hw_nn x))]
  rw [h_lhs, h_fp, h_hq] at h_enn
  have hIfp : 0 ≤ ∫ x, f x ^ p * w x :=
    integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (hf_nn x) p) (hw_nn x)
  have hIhq : 0 ≤ ∫ x, h x ^ conjExp p * w x :=
    integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (hh_nn x) (conjExp p)) (hw_nn x)
  have h1p_nn : 0 ≤ 1 / p := div_nonneg zero_le_one (zero_lt_one.trans hp).le
  have h1q_nn : 0 ≤ 1 / conjExp p := div_nonneg zero_le_one hpq.symm.nonneg
  rw [ENNReal.ofReal_rpow_of_nonneg hIfp h1p_nn,
    ENNReal.ofReal_rpow_of_nonneg hIhq h1q_nn,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hIfp _)] at h_enn
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hIfp _)
    (Real.rpow_nonneg hIhq _))).mp h_enn

/-- Classical reverse Hölder inequality for nonnegative real functions when `0 < p < 1` and
`g` is a.e. positive (`0 < g x`). -/
theorem integral_reverse_holder_of_nonneg {μ : Measure ℝ}
    {f g : ℝ → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_pos : ∀ᵐ x ∂μ, 0 < g x)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ)
    (hgq_int : Integrable (fun x ↦ g x ^ conjExp p) μ)
    (hfg_int : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, f x ^ p ∂μ) ^ (1 / p) * (∫ x, g x ^ conjExp p ∂μ) ^ (1 / conjExp p) ≤
      ∫ x, f x * g x ∂μ := by
  have hq_neg : conjExp p < 0 := conjExp_neg_of_Ioo hp0 hp1
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  set r : ℝ := 1 / p
  set s : ℝ := 1 / (1 - p)
  have hrs : r.HolderConjugate s := by
    rw [Real.holderConjugate_iff]
    refine ⟨one_lt_one_div hp0 hp1, ?_⟩
    simp only [r, s, one_div, inv_inv]
    ring
  have h1r : 1 / r = p := by simp [r]
  have h1s : 1 / s = 1 - p := by simp [s]
  have hq_mul : conjExp p * (1 - p) = -p := by
    rw [conjExp_def]
    have hp1' : p - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne
    field_simp [hp1']
    ring
  set F : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
  set G : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (g x)
  have hF_meas : Measurable F := hf_meas.ennreal_ofReal
  have hG_meas : Measurable G := hg_meas.ennreal_ofReal
  have hG_ne0 : ∀ᵐ x ∂μ, G x ≠ 0 := hg_pos.mono fun x hx ↦ (ENNReal.ofReal_pos.mpr hx).ne'
  have hG_netop : ∀ x, G x ≠ ⊤ := fun x ↦ ENNReal.ofReal_ne_top
  have h_pt : ∀ᵐ x ∂μ, F x ^ p = (F x * G x) ^ p * (G x ^ conjExp p) ^ (1 - p) := by
    filter_upwards [hG_ne0] with x hx0
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, hq_mul, mul_assoc,
      ← ENNReal.rpow_add _ _ hx0 (hG_netop x), add_neg_cancel, ENNReal.rpow_zero, mul_one]
  have h_holder_enn := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hrs
    ((hF_meas.mul hG_meas).pow_const p).aemeasurable
    ((hG_meas.pow_const (conjExp p)).pow_const (1 - p)).aemeasurable
  have h_int_F : ∫⁻ x, F x ^ p ∂μ ≤
      (∫⁻ x, ((F x * G x) ^ p) ^ r ∂μ) ^ (1 / r) *
        (∫⁻ x, ((G x ^ conjExp p) ^ (1 - p)) ^ s ∂μ) ^ (1 / s) := by
    calc ∫⁻ x, F x ^ p ∂μ
        = ∫⁻ x, (F x * G x) ^ p * (G x ^ conjExp p) ^ (1 - p) ∂μ := lintegral_congr_ae h_pt
      _ ≤ (∫⁻ x, ((F x * G x) ^ p) ^ r ∂μ) ^ (1 / r) *
            (∫⁻ x, ((G x ^ conjExp p) ^ (1 - p)) ^ s ∂μ) ^ (1 / s) := h_holder_enn
  have h1 : ∀ x, ((F x * G x) ^ p) ^ r = F x * G x := fun x ↦ by
    rw [← ENNReal.rpow_mul, show p * r = 1 by simp [r, hp0.ne'], ENNReal.rpow_one]
  have h2 : ∀ x, ((G x ^ conjExp p) ^ (1 - p)) ^ s = G x ^ conjExp p := fun x ↦ by
    rw [← ENNReal.rpow_mul, show (1 - p) * s = 1 by simp [s, h1p.ne'], ENNReal.rpow_one]
  simp_rw [h1, h2, h1r, h1s] at h_int_F
  have h_fp_eq : ∫⁻ x, F x ^ p ∂μ = ENNReal.ofReal (∫ x, f x ^ p ∂μ) := by
    have hnn : 0 ≤ᵐ[μ] fun x ↦ f x ^ p := ae_of_all μ fun x ↦ Real.rpow_nonneg (hf_nn x) p
    rw [ofReal_integral_eq_lintegral_ofReal hfp_int hnn]
    refine lintegral_congr_ae (ae_of_all μ fun x ↦ ?_)
    exact ENNReal.ofReal_rpow_of_nonneg (hf_nn x) hp0.le
  have h_fg_eq : ∫⁻ x, F x * G x ∂μ = ENNReal.ofReal (∫ x, f x * g x ∂μ) := by
    have hnn : 0 ≤ᵐ[μ] fun x ↦ f x * g x :=
      hg_pos.mono fun x hx ↦ mul_nonneg (hf_nn x) hx.le
    rw [ofReal_integral_eq_lintegral_ofReal hfg_int hnn]
    refine lintegral_congr_ae (hg_pos.mono fun x _ ↦ ?_)
    exact (ENNReal.ofReal_mul (hf_nn x)).symm
  have h_gq_eq : ∫⁻ x, G x ^ conjExp p ∂μ = ENNReal.ofReal (∫ x, g x ^ conjExp p ∂μ) := by
    have hnn : 0 ≤ᵐ[μ] fun x ↦ g x ^ conjExp p :=
      hg_pos.mono fun x hx ↦ (Real.rpow_pos_of_pos hx _).le
    rw [ofReal_integral_eq_lintegral_ofReal hgq_int hnn]
    refine lintegral_congr_ae (hg_pos.mono fun x hx ↦ ?_)
    exact ENNReal.ofReal_rpow_of_pos hx
  change ∫⁻ x, F x ^ p ∂μ = ENNReal.ofReal (∫ x, f x ^ p ∂μ) at h_fp_eq
  change ∫⁻ x, F x * G x ∂μ = ENNReal.ofReal (∫ x, f x * g x ∂μ) at h_fg_eq
  change ∫⁻ x, G x ^ conjExp p ∂μ = ENNReal.ofReal (∫ x, g x ^ conjExp p ∂μ) at h_gq_eq
  rw [h_fp_eq, h_fg_eq, h_gq_eq] at h_int_F
  have h_fp_nn : 0 ≤ ∫ x, f x ^ p ∂μ := integral_nonneg fun x ↦ Real.rpow_nonneg (hf_nn x) p
  have h_fg_nn : 0 ≤ ∫ x, f x * g x ∂μ := by
    refine integral_nonneg_of_ae (hg_pos.mono fun x hx ↦ mul_nonneg (hf_nn x) hx.le)
  have h_gq_nn : 0 ≤ ∫ x, g x ^ conjExp p ∂μ := by
    refine integral_nonneg_of_ae (hg_pos.mono fun x hx ↦ (Real.rpow_pos_of_pos hx _).le)
  have h_real_pow : ∫ x, f x ^ p ∂μ ≤
      (∫ x, f x * g x ∂μ) ^ p * (∫ x, g x ^ conjExp p ∂μ) ^ (1 - p) := by
    have h_enn' : ENNReal.ofReal (∫ x, f x ^ p ∂μ) ≤
        ENNReal.ofReal ((∫ x, f x * g x ∂μ) ^ p * (∫ x, g x ^ conjExp p ∂μ) ^ (1 - p)) := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg h_fg_nn p)]
      have h1_eq : ENNReal.ofReal (∫ x, f x * g x ∂μ) ^ p =
          ENNReal.ofReal ((∫ x, f x * g x ∂μ) ^ p) :=
        ENNReal.ofReal_rpow_of_nonneg h_fg_nn hp0.le
      have h2_eq : ENNReal.ofReal (∫ x, g x ^ conjExp p ∂μ) ^ (1 - p) =
          ENNReal.ofReal ((∫ x, g x ^ conjExp p ∂μ) ^ (1 - p)) :=
        ENNReal.ofReal_rpow_of_nonneg h_gq_nn h1p.le
      rw [← h1_eq, ← h2_eq]
      exact h_int_F
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_enn'
  rcases eq_or_lt_of_le h_gq_nn with hgq0 | hgq_pos
  · rw [← hgq0, Real.zero_rpow (one_div_ne_zero hq_neg.ne), mul_zero]
    exact h_fg_nn
  · have h_fp_pow : (∫ x, f x ^ p ∂μ) ^ (1 / p) ≤
        ((∫ x, f x * g x ∂μ) ^ p * (∫ x, g x ^ conjExp p ∂μ) ^ (1 - p)) ^ (1 / p) :=
      Real.rpow_le_rpow h_fp_nn h_real_pow (by positivity)
    have hgq_pow_nn : 0 ≤ (∫ x, g x ^ conjExp p ∂μ) ^ (1 - p) := Real.rpow_nonneg h_gq_nn (1 - p)
    rw [Real.mul_rpow (Real.rpow_nonneg h_fg_nn p) hgq_pow_nn,
      ← Real.rpow_mul h_fg_nn, mul_one_div_cancel hp0.ne', Real.rpow_one,
      ← Real.rpow_mul h_gq_nn] at h_fp_pow
    have hexp_neg : (1 - p) * (1 / p) = -(1 / conjExp p) := by
      rw [conjExp_def]
      field_simp [hp0.ne', h1p.ne']
      ring
    rw [hexp_neg, Real.rpow_neg h_gq_nn] at h_fp_pow
    have hpos_gq_rpow : 0 < (∫ x, g x ^ conjExp p ∂μ) ^ (1 / conjExp p) :=
      Real.rpow_pos_of_pos hgq_pos _
    calc (∫ x, f x ^ p ∂μ) ^ (1 / p) * (∫ x, g x ^ conjExp p ∂μ) ^ (1 / conjExp p)
        ≤ ((∫ x, f x * g x ∂μ) * ((∫ x, g x ^ conjExp p ∂μ) ^ (1 / conjExp p))⁻¹) *
            (∫ x, g x ^ conjExp p ∂μ) ^ (1 / conjExp p) := by gcongr
      _ = ∫ x, f x * g x ∂μ := by
          rw [mul_assoc, inv_mul_cancel₀ hpos_gq_rpow.ne', mul_one]

/-- Classical reverse Minkowski inequality for nonnegative real functions when `0 < p < 1`. -/
theorem integral_reverse_minkowski_of_nonneg {μ : Measure ℝ}
    {f h : ℝ → ℝ} (hf_meas : Measurable f) (hh_meas : Measurable h)
    (hf_nn : ∀ x, 0 ≤ f x) (hh_nn : ∀ x, 0 ≤ h x)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ)
    (hhp_int : Integrable (fun x ↦ h x ^ p) μ)
    (hsum_int : Integrable (fun x ↦ (f x + h x) ^ p) μ) :
    (∫ x, f x ^ p ∂μ) ^ (1 / p) + (∫ x, h x ^ p ∂μ) ^ (1 / p) ≤
      (∫ x, (f x + h x) ^ p ∂μ) ^ (1 / p) := by
  set S : ℝ := ∫ x, (f x + h x) ^ p ∂μ
  have hS_nn : 0 ≤ S := integral_nonneg fun x ↦ Real.rpow_nonneg (add_nonneg (hf_nn x) (hh_nn x)) p
  have hfp_le : ∫ x, f x ^ p ∂μ ≤ S := by
    refine integral_mono hfp_int hsum_int fun x ↦ ?_
    exact Real.rpow_le_rpow (hf_nn x) (le_add_of_nonneg_right (hh_nn x)) hp0.le
  have hhp_le : ∫ x, h x ^ p ∂μ ≤ S := by
    refine integral_mono hhp_int hsum_int fun x ↦ ?_
    exact Real.rpow_le_rpow (hh_nn x) (le_add_of_nonneg_left (hf_nn x)) hp0.le
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · have hfp0 : ∫ x, f x ^ p ∂μ = 0 :=
      le_antisymm (hfp_le.trans_eq hS0.symm)
        (integral_nonneg fun x ↦ Real.rpow_nonneg (hf_nn x) p)
    have hhp0 : ∫ x, h x ^ p ∂μ = 0 :=
      le_antisymm (hhp_le.trans_eq hS0.symm)
        (integral_nonneg fun x ↦ Real.rpow_nonneg (hh_nn x) p)
    rw [hfp0, hhp0, ← hS0, Real.zero_rpow (one_div_ne_zero hp0.ne'), add_zero]
  · set A : Set ℝ := {x | 0 < f x + h x}
    have hA_meas : MeasurableSet A := measurableSet_lt measurable_const (hf_meas.add hh_meas)
    set μA : Measure ℝ := μ.restrict A
    have hf_eq : ∫ x, f x ^ p ∂μ = ∫ x, f x ^ p ∂μA := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      have h0 : f x = 0 := by
        have hle : f x + h x ≤ 0 := not_lt.mp hx
        linarith [hf_nn x, hh_nn x]
      simp [h0, Real.zero_rpow hp0.ne']
    have hh_eq : ∫ x, h x ^ p ∂μ = ∫ x, h x ^ p ∂μA := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      have h0 : h x = 0 := by
        have hle : f x + h x ≤ 0 := not_lt.mp hx
        linarith [hf_nn x, hh_nn x]
      simp [h0, Real.zero_rpow hp0.ne']
    have hs_eq : ∫ x, (f x + h x) ^ p ∂μ = ∫ x, (f x + h x) ^ p ∂μA := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      have h0 : f x + h x = 0 := le_antisymm (not_lt.mp hx) (add_nonneg (hf_nn x) (hh_nn x))
      simp [h0, Real.zero_rpow hp0.ne']
    change _ ≤ (∫ x, (f x + h x) ^ p ∂μ) ^ (1 / p)
    rw [hf_eq, hh_eq, hs_eq]
    have hA_pos : ∀ᵐ x ∂μA, 0 < f x + h x := ae_restrict_mem hA_meas
    set g : ℝ → ℝ := fun x ↦ f x + h x
    have hg_meas : Measurable g := hf_meas.add hh_meas
    set G : ℝ → ℝ := fun x ↦ g x ^ (p - 1)
    have hG_meas : Measurable G := hg_meas.pow_const (p - 1)
    have hG_pos : ∀ᵐ x ∂μA, 0 < G x := hA_pos.mono fun x hx ↦ Real.rpow_pos_of_pos hx _
    have hGq_eq : ∀ᵐ x ∂μA, G x ^ conjExp p = g x ^ p := hA_pos.mono fun x hx ↦ by
      rw [← Real.rpow_mul hx.le, conjExp_def, mul_div_cancel₀ _ (sub_ne_zero.mpr hp1.ne)]
    have hGq_int : Integrable (fun x ↦ G x ^ conjExp p) μA :=
      hsum_int.restrict.congr (hGq_eq.mono fun x hx ↦ hx.symm)
    have hfG_int : Integrable (fun x ↦ f x * G x) μA := by
      refine hsum_int.restrict.mono' ((hf_meas.mul hG_meas).aestronglyMeasurable) ?_
      filter_upwards [hA_pos] with x hx
      have hle : f x ≤ g x := le_add_of_nonneg_right (hh_nn x)
      have hGnn : 0 ≤ G x := (Real.rpow_pos_of_pos hx _).le
      rw [Real.norm_of_nonneg (mul_nonneg (hf_nn x) hGnn)]
      calc f x * G x ≤ g x * g x ^ (p - 1) := mul_le_mul_of_nonneg_right hle hGnn
        _ = (f x + h x) ^ p := by
            dsimp only [g]
            rw [← Real.rpow_one_add' hx.le (by linarith : 1 + (p - 1) ≠ 0)]
            ring_nf
    have hhG_int : Integrable (fun x ↦ h x * G x) μA := by
      refine hsum_int.restrict.mono' ((hh_meas.mul hG_meas).aestronglyMeasurable) ?_
      filter_upwards [hA_pos] with x hx
      have hle : h x ≤ g x := le_add_of_nonneg_left (hf_nn x)
      have hGnn : 0 ≤ G x := (Real.rpow_pos_of_pos hx _).le
      rw [Real.norm_of_nonneg (mul_nonneg (hh_nn x) hGnn)]
      calc h x * G x ≤ g x * g x ^ (p - 1) := mul_le_mul_of_nonneg_right hle hGnn
        _ = (f x + h x) ^ p := by
            dsimp only [g]
            rw [← Real.rpow_one_add' hx.le (by linarith : 1 + (p - 1) ≠ 0)]
            ring_nf
    have hfH := integral_reverse_holder_of_nonneg hf_meas hG_meas hf_nn hG_pos hp0 hp1
      hfp_int.restrict hGq_int hfG_int
    have hhH := integral_reverse_holder_of_nonneg hh_meas hG_meas hh_nn hG_pos hp0 hp1
      hhp_int.restrict hGq_int hhG_int
    have hGq_int_eq : ∫ x, G x ^ conjExp p ∂μA = ∫ x, g x ^ p ∂μA := integral_congr_ae hGq_eq
    rw [hGq_int_eq] at hfH hhH
    have h_add_int : ∫ x, f x * G x ∂μA + ∫ x, h x * G x ∂μA = ∫ x, g x ^ p ∂μA := by
      rw [← integral_add hfG_int hhG_int]
      refine integral_congr_ae (hA_pos.mono fun x hx ↦ ?_)
      change f x * G x + h x * G x = (f x + h x) ^ p
      rw [← add_mul]
      dsimp only [G, g]
      rw [← Real.rpow_one_add' hx.le (by linarith : 1 + (p - 1) ≠ 0)]
      ring_nf
    have h_sum_eq_g : ∫ x, g x ^ p ∂μA = ∫ x, (f x + h x) ^ p ∂μA := rfl
    have h_comb : ((∫ x, f x ^ p ∂μA) ^ (1 / p) + (∫ x, h x ^ p ∂μA) ^ (1 / p)) *
        (∫ x, g x ^ p ∂μA) ^ (1 / conjExp p) ≤ ∫ x, g x ^ p ∂μA := by
      have hadd := add_le_add hfH hhH
      linarith [hadd, h_add_int, h_sum_eq_g]
    have hS_A : 0 < ∫ x, g x ^ p ∂μA := by rwa [← hs_eq]
    have h_pow_pos : 0 < (∫ x, g x ^ p ∂μA) ^ (1 / conjExp p) :=
      Real.rpow_pos_of_pos hS_A _
    have hdiv := div_le_div_of_nonneg_right h_comb h_pow_pos.le
    rw [mul_div_cancel_right₀ _ h_pow_pos.ne'] at hdiv
    have hrhs : (∫ x, g x ^ p ∂μA) / (∫ x, g x ^ p ∂μA) ^ (1 / conjExp p) =
        (∫ x, g x ^ p ∂μA) ^ (1 / p) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hS_A.le]
      conv_lhs => lhs; rw [← Real.rpow_one (∫ x, g x ^ p ∂μA)]
      rw [← Real.rpow_add hS_A]
      congr 1
      have hcp := one_div_add_one_div_conjExp hp0.ne' hp1.ne
      linarith
    rwa [hrhs] at hdiv

end Helpers

/-! ### 2. Pseudo-Young's Inequalities (Theorems 3.1 and 3.2) -/

section PseudoYoung

variable {g : ℝ → ℝ}

/-- **Pseudo-Young's inequality (increasing generator, `1 < p < ∞`)**: for `a, b ∈ ℝ_g⁺`
(`0_g ≤ a, b`), `a ⊗ b ≤_g (a^(p) ⊘ g⁻¹(p)) ⊕ (b^(p') ⊘ g⁻¹(p'))`. -/
theorem gYoung_le_of_strictMono (hg : StrictMono g) (hsurj : Function.Surjective g)
    {p : ℝ} (hp : 1 < p) {a b : ℝ} (ha : a ∈ gNonneg g) (hb : b ∈ gNonneg g) :
    gLe g (gMul g a b)
      (gAdd g (gDiv g (gRpow g a p) (gInv g p))
        (gDiv g (gRpow g b (conjExp p)) (gInv g (conjExp p)))) := by
  rw [gLe_iff_le (Or.inl hg) hsurj, gMul_def, gAdd_def, gDiv_def, gDiv_def,
    g_gInv hsurj, g_gInv hsurj, g_gRpow hsurj, g_gRpow hsurj, g_gInv hsurj, g_gInv hsurj,
    gInv_le_gInv_iff hg hsurj]
  have hga : 0 ≤ g a :=
    (gZero_le_iff_nonneg hg hsurj a).mp ((mem_gNonneg_iff (Or.inl hg) hsurj a).mp ha)
  have hgb : 0 ≤ g b :=
    (gZero_le_iff_nonneg hg hsurj b).mp ((mem_gNonneg_iff (Or.inl hg) hsurj b).mp hb)
  exact Real.young_inequality_of_nonneg hga hgb (holderConjugate_conjExp hp)

/-- **Pseudo-Young's inequality (decreasing generator, `1 < p < ∞`)**: when `g` is strictly
decreasing and `0 ≤ g a`, `0 ≤ g b` (i.e., `a, b ≤ 0_g`), the inequality holds in the reverse
direction: `(a^(p) ⊘ g⁻¹(p)) ⊕ (b^(p') ⊘ g⁻¹(p')) ≤_g a ⊗ b`. -/
theorem gYoung_ge_of_strictAnti (hg : StrictAnti g) (hsurj : Function.Surjective g)
    {p : ℝ} (hp : 1 < p) {a b : ℝ} (ha : 0 ≤ g a) (hb : 0 ≤ g b) :
    gLe g (gAdd g (gDiv g (gRpow g a p) (gInv g p))
        (gDiv g (gRpow g b (conjExp p)) (gInv g (conjExp p))))
      (gMul g a b) := by
  rw [gLe_iff_le (Or.inr hg) hsurj, gMul_def, gAdd_def, gDiv_def, gDiv_def,
    g_gInv hsurj, g_gInv hsurj, g_gRpow hsurj, g_gRpow hsurj, g_gInv hsurj, g_gInv hsurj,
    gInv_le_gInv_iff_anti hg hsurj]
  exact Real.young_inequality_of_nonneg ha hb (holderConjugate_conjExp hp)

/-- Counterexample showing that decreasing-generator Pseudo-Young fails on `ℝ_g⁺` (`0_g ≤ a, b`):
for `g(x) = -x`, `0_g = 0`, `a = 1 ∈ ℝ_g⁺`, `b = 0 = 0_g ∈ ℝ_g⁺`, `p = 3` (`p' = 3/2`), we have
`g(a) = -1 < 0` and `g(b) = 0`, so `g(a)^3 = (-1)^3 = -1` and `g(b)^(3/2) = 0`, giving
`a ⊗ b = 0 < 1 / 3 = (a^(3) ⊘ g⁻¹(3)) ⊕ (b^(3/2) ⊘ g⁻¹(3/2))`,
so the reversed inequality `RHS ≤_g LHS` fails (`¬ gLe g RHS LHS`), without relying on any
non-real fractional powers. -/
theorem gYoung_decreasing_gNonneg_counterexample :
    let g : ℝ → ℝ := fun x ↦ -x
    let a : ℝ := 1
    let b : ℝ := 0
    let p : ℝ := 3
    StrictAnti g ∧ Function.Surjective g ∧ 1 < p ∧ a ∈ gNonneg g ∧ b ∈ gNonneg g ∧
      gMul g a b < gAdd g (gDiv g (gRpow g a p) (gInv g p))
        (gDiv g (gRpow g b (conjExp p)) (gInv g (conjExp p))) ∧
      ¬ gLe g (gAdd g (gDiv g (gRpow g a p) (gInv g p))
          (gDiv g (gRpow g b (conjExp p)) (gInv g (conjExp p))))
        (gMul g a b) := by
  intro g a b p
  have hanti : StrictAnti g := fun x y hxy ↦ by simp [g]; linarith
  have hsurj : Function.Surjective g := fun y ↦ ⟨-y, by simp [g]⟩
  have hinv : gInv g = fun y ↦ -y := by
    ext y
    exact hanti.injective (by simp [g, g_gInv hsurj])
  have ha : a ∈ gNonneg g := by
    rw [mem_gNonneg_iff (Or.inr hanti) hsurj, gZero_def, hinv]
    norm_num [a]
  have hb : b ∈ gNonneg g := by
    rw [mem_gNonneg_iff (Or.inr hanti) hsurj, gZero_def, hinv]
    norm_num [b]
  have hcp : conjExp p = 3 / 2 := by norm_num [conjExp, p]
  have h1 : ((-1 : ℝ) ^ (3 : ℝ)) = -1 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hinv_app : ∀ y : ℝ, gInv g y = -y := fun y ↦ by rw [hinv]
  have hrpow1 : gRpow g a p = 1 := by
    rw [gRpow_def]
    simp only [g, a, p]
    rw [hinv_app, h1]
    norm_num
  have hrpow2 : gRpow g b (conjExp p) = 0 := by
    rw [gRpow_def, hcp]
    simp only [g, b, neg_zero]
    rw [Real.zero_rpow (by norm_num), hinv_app, neg_zero]
  have hdiv1 : gDiv g (gRpow g a p) (gInv g p) = 1 / 3 := by
    rw [gDiv_def, hrpow1, hinv_app p, hinv_app]
    simp only [g, p]
    norm_num
  have hdiv2 : gDiv g (gRpow g b (conjExp p)) (gInv g (conjExp p)) = 0 := by
    rw [gDiv_def, hrpow2, hcp, hinv_app (3 / 2 : ℝ), hinv_app]
    simp only [g]
    norm_num
  have hrhs_eq : gAdd g (gDiv g (gRpow g a p) (gInv g p))
      (gDiv g (gRpow g b (conjExp p)) (gInv g (conjExp p))) = 1 / 3 := by
    rw [gAdd_def, hdiv1, hdiv2, hinv_app]
    simp only [g]
    norm_num
  have hlhs_eq : gMul g a b = 0 := by
    simp only [gMul_def, g, a, b, neg_zero, mul_zero, hinv_app]
  refine ⟨hanti, hsurj, by norm_num [p], ha, hb, by linarith, ?_⟩
  rw [gLe_iff_le (Or.inr hanti) hsurj, hlhs_eq, hrhs_eq]
  norm_num

/-- **Reverse Pseudo-Young's inequality (increasing generator, `p < 1, p ≠ 0`)**: when `0 < g a`
and `0 < g b` (`0_g < a, b`),
`(a^(p) ⊘ g⁻¹(p)) ⊕ (b^(p') ⊘ g⁻¹(p')) ≤_g a ⊗ b`. -/
theorem gYoung_reverse_ge_of_strictMono (hg : StrictMono g) (hsurj : Function.Surjective g)
    {p : ℝ} (hp0 : p ≠ 0) (hp1 : p < 1) {a b : ℝ} (ha : 0 < g a) (hb : 0 < g b) :
    gLe g (gAdd g (gDiv g (gRpow g a p) (gInv g p))
        (gDiv g (gRpow g b (conjExp p)) (gInv g (conjExp p))))
      (gMul g a b) := by
  rw [gLe_iff_le (Or.inl hg) hsurj, gMul_def, gAdd_def, gDiv_def, gDiv_def,
    g_gInv hsurj, g_gInv hsurj, g_gRpow hsurj, g_gRpow hsurj, g_gInv hsurj, g_gInv hsurj,
    gInv_le_gInv_iff hg hsurj]
  exact real_reverse_young ha hb hp0 hp1

/-- **Reverse Pseudo-Young's inequality (decreasing generator, `p < 1, p ≠ 0`)**: when `g` is
strictly decreasing and `0 < g a, 0 < g b`,
`a ⊗ b ≤_g (a^(p) ⊘ g⁻¹(p)) ⊕ (b^(p') ⊘ g⁻¹(p'))`. -/
theorem gYoung_reverse_le_of_strictAnti (hg : StrictAnti g) (hsurj : Function.Surjective g)
    {p : ℝ} (hp0 : p ≠ 0) (hp1 : p < 1) {a b : ℝ} (ha : 0 < g a) (hb : 0 < g b) :
    gLe g (gMul g a b)
      (gAdd g (gDiv g (gRpow g a p) (gInv g p))
        (gDiv g (gRpow g b (conjExp p)) (gInv g (conjExp p)))) := by
  rw [gLe_iff_le (Or.inr hg) hsurj, gMul_def, gAdd_def, gDiv_def, gDiv_def,
    g_gInv hsurj, g_gInv hsurj, g_gRpow hsurj, g_gRpow hsurj, g_gInv hsurj, g_gInv hsurj,
    gInv_le_gInv_iff_anti hg hsurj]
  exact real_reverse_young ha hb hp0 hp1

/-- Counterexample showing that the decreasing-generator reverse Pseudo-Young inequality fails on
`ℝ_g⁺` (`0_g ≤ a, b`) without `0 < g a, 0 < g b`: for `g(x) = -x`, `p = -1` (`p' = 1/2`),
`a = 1 ∈ ℝ_g⁺` (`g(a) = -1`), and `b = 0 = 0_g ∈ ℝ_g⁺` (`g(b) = 0`), we have
`g(a)^(-1) = (-1)^(-1) = -1` (non-totalized) and `g(b)^(1/2) = 0`, so
`(a^(-1) ⊘ g⁻¹(-1)) ⊕ (b^(1/2) ⊘ g⁻¹(1/2)) = -1 < 0 = a ⊗ b`, refuting `a ⊗ b ≤_g RHS`. -/
theorem gYoung_reverse_decreasing_gNonneg_counterexample :
    let g : ℝ → ℝ := fun x ↦ -x
    let a : ℝ := 1
    let b : ℝ := 0
    let p : ℝ := -1
    StrictAnti g ∧ Function.Surjective g ∧ p < 1 ∧ p ≠ 0 ∧ a ∈ gNonneg g ∧ b ∈ gNonneg g ∧
      gAdd g (gDiv g (gRpow g a p) (gInv g p))
        (gDiv g (gRpow g b (conjExp p)) (gInv g (conjExp p))) < gMul g a b ∧
      ¬ gLe g (gMul g a b)
        (gAdd g (gDiv g (gRpow g a p) (gInv g p))
          (gDiv g (gRpow g b (conjExp p)) (gInv g (conjExp p)))) := by
  intro g a b p
  have hanti : StrictAnti g := fun _ _ hxy ↦ by simp [g]; linarith
  have hsurj : Function.Surjective g := fun y ↦ ⟨-y, by simp [g]⟩
  have hinv : gInv g = fun y ↦ -y := by
    ext y
    exact hanti.injective (by simp [g, g_gInv hsurj])
  have hinv_app : ∀ y : ℝ, gInv g y = -y := fun y ↦ by rw [hinv]
  have ha : a ∈ gNonneg g := by
    rw [mem_gNonneg_iff (Or.inr hanti) hsurj, gZero_def, hinv]
    norm_num [a]
  have hb : b ∈ gNonneg g := by
    rw [mem_gNonneg_iff (Or.inr hanti) hsurj, gZero_def, hinv]
    norm_num [b]
  have hcp : conjExp p = 1 / 2 := by norm_num [conjExp, p]
  have h1 : ((-1 : ℝ) ^ (-1 : ℝ)) = -1 := by norm_num [Real.rpow_neg_one]
  have hrpow1 : gRpow g a p = 1 := by
    rw [gRpow_def]
    simp only [g, a, p]
    rw [hinv_app, h1]
    norm_num
  have hrpow2 : gRpow g b (conjExp p) = 0 := by
    rw [gRpow_def, hcp]
    simp only [g, b, neg_zero]
    rw [Real.zero_rpow (by norm_num), hinv_app, neg_zero]
  have hdiv1 : gDiv g (gRpow g a p) (gInv g p) = -1 := by
    rw [gDiv_def, hrpow1, hinv_app p, hinv_app]
    simp only [g, p]
    norm_num
  have hdiv2 : gDiv g (gRpow g b (conjExp p)) (gInv g (conjExp p)) = 0 := by
    rw [gDiv_def, hrpow2, hcp, hinv_app (1 / 2 : ℝ), hinv_app]
    simp only [g]
    norm_num
  have hrhs_eq : gAdd g (gDiv g (gRpow g a p) (gInv g p))
      (gDiv g (gRpow g b (conjExp p)) (gInv g (conjExp p))) = -1 := by
    rw [gAdd_def, hdiv1, hdiv2, hinv_app]
    simp only [g]
    norm_num
  have hlhs_eq : gMul g a b = 0 := by
    simp only [gMul_def, g, a, b, neg_zero, mul_zero, hinv_app]
  refine ⟨hanti, hsurj, by norm_num [p], by norm_num [p], ha, hb, by linarith, ?_⟩
  rw [gLe_iff_le (Or.inr hanti) hsurj, hlhs_eq, hrhs_eq]
  norm_num

end PseudoYoung

/-! ### 3. Pseudo-Lebesgue Functionals -/

section PseudoLp

/-- The pseudo-`L^p` functional `[f]_{p, ℝ_g}^g := (∫^g_{ℝ_g} |f(x)|_g^(p) ⊗ dx)^(1/p)`
using Bochner integration over `ℝ` against Lebesgue measure. -/
noncomputable def gLpNorm (g f : ℝ → ℝ) (p : ℝ) : ℝ :=
  gRpow g (gInv g (∫ x : ℝ, g (gRpow g (gAbs g (f x)) p) * deriv g x)) (1 / p)

/-- Definitional expansion of `gLpNorm`. -/
theorem gLpNorm_def (g f : ℝ → ℝ) (p : ℝ) :
    gLpNorm g f p =
      gRpow g (gInv g (∫ x : ℝ, g (gRpow g (gAbs g (f x)) p) * deriv g x)) (1 / p) := rfl

/-- The weighted classical `L^p` functional `[f]_{p, g, ℝ} := (∫_ℝ |f(x)|^p g'(x) dx)^(1/p)`. -/
noncomputable def gWeightedLpNorm (g f : ℝ → ℝ) (p : ℝ) : ℝ :=
  (∫ x : ℝ, |f x| ^ p * deriv g x) ^ (1 / p)

/-- Definitional expansion of `gWeightedLpNorm`. -/
theorem gWeightedLpNorm_def (g f : ℝ → ℝ) (p : ℝ) :
    gWeightedLpNorm g f p = (∫ x : ℝ, |f x| ^ p * deriv g x) ^ (1 / p) := rfl

/-- Finiteness predicate `x <_g ∞` modeled cleanly as integrability of `|g(f(x))|^p * deriv g x`.
(In `ℝ`, `gLpNorm g f p` is always a real number; integrability captures genuine finiteness.) -/
def gIntegrable (g f : ℝ → ℝ) (p : ℝ) : Prop :=
  Integrable (fun x : ℝ ↦ |g (f x)| ^ p * deriv g x) volume

/-- Definitional expansion of `gIntegrable`. -/
theorem gIntegrable_def (g f : ℝ → ℝ) (p : ℝ) :
    gIntegrable g f p ↔ Integrable (fun x : ℝ ↦ |g (f x)| ^ p * deriv g x) volume := Iff.rfl

/-- The `|g'|`-weighted classical `L^p` functional `(∫_ℝ |g(f(x))|^p |g'(x)| dx)^(1/p)` lifted
back via `g⁻¹`, avoiding the negative weight `g'(x) ≤ 0` for strictly decreasing `g`. -/
noncomputable def gAbsWeightedLpNorm (g f : ℝ → ℝ) (p : ℝ) : ℝ :=
  gInv g ((∫ x : ℝ, |g (f x)| ^ p * |deriv g x|) ^ (1 / p))

/-- Definitional expansion of `gAbsWeightedLpNorm`. -/
theorem gAbsWeightedLpNorm_def (g f : ℝ → ℝ) (p : ℝ) :
    gAbsWeightedLpNorm g f p = gInv g ((∫ x : ℝ, |g (f x)| ^ p * |deriv g x|) ^ (1 / p)) := rfl

/-- Evaluation `g (gAbsWeightedLpNorm g f p)` for surjective `g`. -/
theorem g_gAbsWeightedLpNorm {g : ℝ → ℝ} (hsurj : Function.Surjective g) (f : ℝ → ℝ) (p : ℝ) :
    g (gAbsWeightedLpNorm g f p) = (∫ x : ℝ, |g (f x)| ^ p * |deriv g x|) ^ (1 / p) :=
  g_gInv hsurj _

/-- **Pseudo-Lebesgue norm bridge**: for any surjective generator `g` and any `p`,
`[f]_{p, ℝ_g}^g = g⁻¹([g ∘ f]_{p, g, ℝ})`. -/
theorem gLpNorm_eq_gInv_gWeightedLpNorm {g : ℝ → ℝ} (hsurj : Function.Surjective g)
    (f : ℝ → ℝ) (p : ℝ) :
    gLpNorm g f p = gInv g (gWeightedLpNorm g (g ∘ f) p) := by
  simp only [gLpNorm_def, gWeightedLpNorm_def, gRpow_def, g_gInv hsurj,
    g_gAbs hsurj, Function.comp_apply]

/-- Evaluation `g ([f]_{p, ℝ_g}^g) = [g ∘ f]_{p, g, ℝ}` for surjective `g`. -/
theorem g_gLpNorm {g : ℝ → ℝ} (hsurj : Function.Surjective g) (f : ℝ → ℝ) (p : ℝ) :
    g (gLpNorm g f p) = gWeightedLpNorm g (g ∘ f) p := by
  rw [gLpNorm_eq_gInv_gWeightedLpNorm hsurj, g_gInv hsurj]

/-- The unweighted real norm `gWeightedLpNorm g (g ∘ f) p` is nonnegative for any `p` whenever
`deriv g ≥ 0` (i.e., `g` is increasing). -/
theorem gWeightedLpNorm_nonneg_of_strictMono {g : ℝ → ℝ} (hg : StrictMono g)
    (f : ℝ → ℝ) (p : ℝ) : 0 ≤ gWeightedLpNorm g (g ∘ f) p := by
  rw [gWeightedLpNorm_def]
  refine Real.rpow_nonneg (integral_nonneg fun x ↦ ?_) _
  exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hg.monotone.deriv_nonneg)

/-- For strictly decreasing `g`, `∫ |g(f(x))|^p g'(x) dx ≤ 0`; thus the unweighted
`gWeightedLpNorm` involves a nonpositive weight `g'(x) ≤ 0` for decreasing generators. -/
theorem integral_abs_rpow_mul_deriv_nonpos_of_strictAnti {g : ℝ → ℝ} (hg : StrictAnti g)
    (f : ℝ → ℝ) (p : ℝ) : ∫ x : ℝ, |g (f x)| ^ p * deriv g x ≤ 0 := by
  refine integral_nonpos fun x ↦ ?_
  exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (abs_nonneg _) _)
    (hg.antitone.deriv_nonpos)

end PseudoLp

/-! ### 4. Pseudo-Hölder Inequalities -/

section PseudoHolder

variable {g : ℝ → ℝ}

private lemma strictMono_abs_weight_setup (hg : StrictMono g) (hsurj : Function.Surjective g)
    {f h : ℝ → ℝ} (hf_meas : Measurable f) (hh_meas : Measurable h) :
    Continuous g ∧ Measurable (fun x ↦ |g (f x)|) ∧ Measurable (fun x ↦ |g (h x)|) ∧
      Measurable (deriv g) ∧ (∀ x, 0 ≤ deriv g x) := by
  have hcont_g : Continuous g := (continuous_of_strictMono hg hsurj).1
  refine ⟨hcont_g, ?_, ?_, measurable_deriv g, fun _ ↦ hg.monotone.deriv_nonneg⟩
  · exact continuous_abs.measurable.comp (hcont_g.measurable.comp hf_meas)
  · exact continuous_abs.measurable.comp (hcont_g.measurable.comp hh_meas)

private lemma strictAnti_abs_weight_setup (hg : StrictAnti g) (hsurj : Function.Surjective g)
    {f h : ℝ → ℝ} (hf_meas : Measurable f) (hh_meas : Measurable h) :
    Continuous g ∧ Continuous (gInv g) ∧
      Measurable (fun x ↦ |g (f x)|) ∧ Measurable (fun x ↦ |g (h x)|) ∧
      Measurable (fun x ↦ |deriv g x|) ∧ (∀ x, 0 ≤ |deriv g x|) := by
  obtain ⟨hcont_g, hcont_inv⟩ := continuous_of_strictAnti hg hsurj
  refine ⟨hcont_g, hcont_inv, ?_, ?_, continuous_abs.measurable.comp (measurable_deriv g),
    fun _ ↦ abs_nonneg _⟩
  · exact continuous_abs.measurable.comp (hcont_g.measurable.comp hf_meas)
  · exact continuous_abs.measurable.comp (hcont_g.measurable.comp hh_meas)

private lemma withDensity_weight_bridge {w F : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_nn : ∀ x, 0 ≤ w x) (hF_int : Integrable (fun x ↦ F x * w x) volume) :
    Integrable F (volume.withDensity fun x ↦ ENNReal.ofReal (w x)) ∧
      ∫ x, F x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (w x)) = ∫ x, F x * w x := by
  have h1 : Integrable F (volume.withDensity fun x ↦ ENNReal.ofReal (w x)) := by
    rw [integrable_withDensity_iff_integrable_smul₀' hw_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simpa [ENNReal.toReal_ofReal (hw_nn _), smul_eq_mul, mul_comm] using hF_int
  have h2 : ∫ x, F x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (w x)) = ∫ x, F x * w x := by
    rw [integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1 with x
    simp [ENNReal.toReal_ofReal (hw_nn x), smul_eq_mul, mul_comm]
  exact ⟨h1, h2⟩

private lemma weighted_general_holder_of_nonneg {f h w : ℝ → ℝ}
    (hf_meas : Measurable f) (hh_meas : Measurable h) (hw_meas : Measurable w)
    (hw_nn : ∀ x, 0 ≤ w x) (hsurj : Function.Surjective g)
    (hcont_g : Continuous g) {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpqr : 1 / p + 1 / q = 1 / r)
    (hf_int : Integrable (fun x ↦ |g (f x)| ^ p * w x) volume)
    (hh_int : Integrable (fun x ↦ |g (h x)| ^ q * w x) volume) :
    Integrable (fun x ↦ |g (gMul g (f x) (h x))| ^ r * w x) volume ∧
      (∫ x, |g (gMul g (f x) (h x))| ^ r * w x) ^ (1 / r) ≤
        (∫ x, |g (f x)| ^ p * w x) ^ (1 / p) * (∫ x, |g (h x)| ^ q * w x) ^ (1 / q) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  set P : ℝ := p / r
  set Q : ℝ := q / r
  have hPQ : 1 / P + 1 / Q = 1 := by
    simp only [P, Q, one_div_div]
    field_simp [hr0.ne', hp0.ne', hq0.ne'] at hpqr ⊢
    linarith
  have hP1 : 1 < P := by
    have hPpos : 0 < P := by positivity
    have hQpos : 0 < 1 / Q := by positivity
    have hinv : 1 / P < 1 := by linarith
    rwa [div_lt_one hPpos] at hinv
  have hQ_eq : conjExp P = Q := by
    have h1 := one_div_add_one_div_conjExp (zero_lt_one.trans hP1).ne' hP1.ne'
    have h2 : (conjExp P)⁻¹ = Q⁻¹ := by
      have h3 : 1 / conjExp P = 1 / Q := by linarith
      simpa only [one_div] using h3
    exact inv_inj.mp h2
  have hgf_meas : Measurable (fun x ↦ |g (f x)| ^ r) :=
    (continuous_abs.measurable.comp (hcont_g.measurable.comp hf_meas)).pow_const r
  have hgh_meas : Measurable (fun x ↦ |g (h x)| ^ r) :=
    (continuous_abs.measurable.comp (hcont_g.measurable.comp hh_meas)).pow_const r
  have hf_int_P : Integrable (fun x ↦ (|g (f x)| ^ r) ^ P * w x) volume := by
    have heq : (fun x ↦ (|g (f x)| ^ r) ^ P * w x) = fun x ↦ |g (f x)| ^ p * w x := by
      ext x
      rw [← Real.rpow_mul (abs_nonneg _), show r * P = p by dsimp [P]; field_simp [hr0.ne']]
    rwa [heq]
  have hh_int_Q : Integrable (fun x ↦ (|g (h x)| ^ r) ^ conjExp P * w x) volume := by
    rw [hQ_eq]
    have heq : (fun x ↦ (|g (h x)| ^ r) ^ Q * w x) = fun x ↦ |g (h x)| ^ q * w x := by
      ext x
      rw [← Real.rpow_mul (abs_nonneg _), show r * Q = q by dsimp [Q]; field_simp [hr0.ne']]
    rwa [heq]
  obtain ⟨hprod_int, hholder⟩ := integral_weighted_holder_of_nonneg hgf_meas hgh_meas hw_meas
    (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r) (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r)
    hw_nn hP1 hf_int_P hh_int_Q
  have h_prod_eq : (fun x ↦ |g (gMul g (f x) (h x))| ^ r * w x) =
      fun x ↦ (|g (f x)| ^ r) * (|g (h x)| ^ r) * w x := by
    ext x
    simp [g_gMul hsurj, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have hf_int_P' : ∫ x, (|g (f x)| ^ r) ^ P * w x = ∫ x, |g (f x)| ^ p * w x := by
    congr 1 with x
    rw [← Real.rpow_mul (abs_nonneg _), show r * P = p by dsimp [P]; field_simp [hr0.ne']]
  have hh_int_Q' : ∫ x, (|g (h x)| ^ r) ^ conjExp P * w x = ∫ x, |g (h x)| ^ q * w x := by
    rw [hQ_eq]
    congr 1 with x
    rw [← Real.rpow_mul (abs_nonneg _), show r * Q = q by dsimp [Q]; field_simp [hr0.ne']]
  rw [hf_int_P', hh_int_Q'] at hholder
  have hIf_nn : 0 ≤ ∫ x, |g (f x)| ^ p * w x :=
    integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hw_nn x)
  have hIh_nn : 0 ≤ ∫ x, |g (h x)| ^ q * w x :=
    integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hw_nn x)
  have hIprod_nn : 0 ≤ ∫ x, |g (f x)| ^ r * |g (h x)| ^ r * w x :=
    integral_nonneg fun x ↦ mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)) (hw_nn x)
  have hrpow_le := Real.rpow_le_rpow hIprod_nn hholder (by positivity : 0 ≤ 1 / r)
  rw [Real.mul_rpow (Real.rpow_nonneg hIf_nn _) (Real.rpow_nonneg hIh_nn _),
    ← Real.rpow_mul hIf_nn, ← Real.rpow_mul hIh_nn] at hrpow_le
  have hexpP : (1 / P) * (1 / r) = 1 / p := by simp only [P]; field_simp [hp0.ne', hr0.ne']
  have hexpQ : (1 / conjExp P) * (1 / r) = 1 / q := by
    rw [hQ_eq]; simp only [Q]; field_simp [hq0.ne', hr0.ne']
  rw [hexpP, hexpQ] at hrpow_le
  refine ⟨by rwa [h_prod_eq], ?_⟩
  have hlhs : ∫ x, |g (gMul g (f x) (h x))| ^ r * w x =
      ∫ x, |g (f x)| ^ r * |g (h x)| ^ r * w x := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [g_gMul hsurj, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  rw [hlhs]
  exact hrpow_le

private lemma weighted_reverse_holder_of_nonneg {w f h : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_nn : ∀ x, 0 ≤ w x) (hsurj : Function.Surjective g)
    (hcont_g : Continuous g) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hf_meas : Measurable f) (hh_meas : Measurable h)
    (hh_pos : ∀ᵐ x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (w x)), 0 < |g (h x)|)
    (hf_int : Integrable (fun x ↦ |g (f x)| ^ p * w x) volume)
    (hh_int : Integrable (fun x ↦ |g (h x)| ^ conjExp p * w x) volume)
    (hfh_int : Integrable (fun x ↦ |g (gMul g (f x) (h x))| * w x) volume) :
    (∫ x, |g (f x)| ^ p * w x) ^ (1 / p) * (∫ x, |g (h x)| ^ conjExp p * w x) ^ (1 / conjExp p) ≤
      ∫ x, |g (gMul g (f x) (h x))| * w x := by
  have hgf_meas : Measurable (fun x ↦ |g (f x)|) :=
    continuous_abs.measurable.comp (hcont_g.measurable.comp hf_meas)
  have hgh_meas : Measurable (fun x ↦ |g (h x)|) :=
    continuous_abs.measurable.comp (hcont_g.measurable.comp hh_meas)
  obtain ⟨hfp_μ, hfp_eq⟩ := withDensity_weight_bridge hw_meas hw_nn hf_int
  obtain ⟨hhq_μ, hhq_eq⟩ := withDensity_weight_bridge hw_meas hw_nn hh_int
  have hfh_int' : Integrable (fun x ↦ (|g (f x)| * |g (h x)|) * w x) volume := by
    have heq : (fun x ↦ |g (gMul g (f x) (h x))| * w x) =
        fun x ↦ (|g (f x)| * |g (h x)|) * w x := by
      ext x; simp [g_gMul hsurj, abs_mul]
    rwa [heq] at hfh_int
  obtain ⟨hfh_μ, hfh_eq⟩ := withDensity_weight_bridge hw_meas hw_nn hfh_int'
  have hrev := integral_reverse_holder_of_nonneg hgf_meas hgh_meas
    (fun _ ↦ abs_nonneg _) hh_pos hp0 hp1 hfp_μ hhq_μ hfh_μ
  have hlhs : ∫ x, |g (gMul g (f x) (h x))| * w x =
      ∫ x, |g (f x)| * |g (h x)| * w x := by
    congr 1 with x; simp [g_gMul hsurj, abs_mul]
  rw [hfp_eq, hhq_eq, hfh_eq] at hrev
  simpa [hlhs] using hrev

/-- **Pseudo-Hölder inequality (increasing `g`, `1 < p < ∞`)**:
if `f, h : ℝ → ℝ_g` are measurable with `[f]_{p, ℝ_g}^g <_g ∞` and `[h]_{p', ℝ_g}^g <_g ∞`, then
`[f ⊗ h]_{1, ℝ_g}^g <_g ∞` and `[f ⊗ h]_{1, ℝ_g}^g ≤_g [f]_{p, ℝ_g}^g ⊗ [h]_{p', ℝ_g}^g`. -/
theorem gHolder_le_of_strictMono (hg : StrictMono g) (hsurj : Function.Surjective g)
    {p : ℝ} (hp : 1 < p) {f h : ℝ → ℝ} (hf_meas : Measurable f) (hh_meas : Measurable h)
    (hf_int : gIntegrable g f p) (hh_int : gIntegrable g h (conjExp p)) :
    gIntegrable g (fun x ↦ gMul g (f x) (h x)) 1 ∧
      gLe g (gLpNorm g (fun x ↦ gMul g (f x) (h x)) 1)
        (gMul g (gLpNorm g f p) (gLpNorm g h (conjExp p))) := by
  obtain ⟨_, hgf_meas, hgh_meas, hw_meas, hw_nn⟩ :=
    strictMono_abs_weight_setup hg hsurj hf_meas hh_meas
  obtain ⟨hprod_int, hholder⟩ := integral_weighted_holder_of_nonneg hgf_meas hgh_meas hw_meas
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) hw_nn hp hf_int hh_int
  have h_prod_eq : (fun x ↦ |g (gMul g (f x) (h x))| ^ (1 : ℝ) * deriv g x) =
      fun x ↦ |g (f x)| * |g (h x)| * deriv g x := by
    ext x
    simp [g_gMul hsurj, abs_mul, Real.rpow_one]
  refine ⟨?_, ?_⟩
  · rwa [gIntegrable_def, h_prod_eq]
  · rw [gLe_iff_le (Or.inl hg) hsurj, gLpNorm_eq_gInv_gWeightedLpNorm hsurj,
      gMul_def, g_gLpNorm hsurj, g_gLpNorm hsurj, gInv_le_gInv_iff hg hsurj]
    simp only [gWeightedLpNorm_def, Function.comp_apply, div_one, one_div, Real.rpow_one]
    have hlhs : ∫ x, |g (gMul g (f x) (h x))| * deriv g x =
        ∫ x, |g (f x)| * |g (h x)| * deriv g x := by
      congr 1 with x
      simp [g_gMul hsurj, abs_mul]
    rw [hlhs]
    simpa [one_div] using hholder

/-- **Pseudo-Hölder inequality (decreasing `g`, `1 < p < ∞`)**:
for strictly decreasing `g`, working with the positive weight `w = |g'|` via
`gAbsWeightedLpNorm`, the inequality reverses direction:
`[f]_{p, |g'|}^g ⊗ [h]_{p', |g'|}^g ≤_g [f ⊗ h]_{1, |g'|}^g`. -/
theorem gHolder_ge_of_strictAnti (hg : StrictAnti g) (hsurj : Function.Surjective g)
    {p : ℝ} (hp : 1 < p) {f h : ℝ → ℝ} (hf_meas : Measurable f) (hh_meas : Measurable h)
    (hf_int : Integrable (fun x ↦ |g (f x)| ^ p * |deriv g x|) volume)
    (hh_int : Integrable (fun x ↦ |g (h x)| ^ conjExp p * |deriv g x|) volume) :
    Integrable (fun x ↦ |g (gMul g (f x) (h x))| ^ (1 : ℝ) * |deriv g x|) volume ∧
      gLe g (gMul g (gAbsWeightedLpNorm g f p) (gAbsWeightedLpNorm g h (conjExp p)))
        (gAbsWeightedLpNorm g (fun x ↦ gMul g (f x) (h x)) 1) := by
  obtain ⟨_, _, hgf_meas, hgh_meas, hw_meas, hw_nn⟩ :=
    strictAnti_abs_weight_setup hg hsurj hf_meas hh_meas
  obtain ⟨hprod_int, hholder⟩ := integral_weighted_holder_of_nonneg hgf_meas hgh_meas hw_meas
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) hw_nn hp hf_int hh_int
  have h_prod_eq : (fun x ↦ |g (gMul g (f x) (h x))| ^ (1 : ℝ) * |deriv g x|) =
      fun x ↦ |g (f x)| * |g (h x)| * |deriv g x| := by
    ext x
    simp [g_gMul hsurj, abs_mul, Real.rpow_one]
  refine ⟨?_, ?_⟩
  · rwa [h_prod_eq]
  · rw [gLe_iff_le (Or.inr hg) hsurj, gMul_def, g_gAbsWeightedLpNorm hsurj,
      g_gAbsWeightedLpNorm hsurj, gAbsWeightedLpNorm_def, gInv_le_gInv_iff_anti hg hsurj]
    simp only [div_one, Real.rpow_one]
    have hlhs : ∫ x, |g (gMul g (f x) (h x))| * |deriv g x| =
        ∫ x, |g (f x)| * |g (h x)| * |deriv g x| := by
      congr 1 with x
      simp [g_gMul hsurj, abs_mul]
    rw [hlhs]
    simpa [one_div] using hholder

/-- **Three-exponent Pseudo-Hölder inequality (increasing `g`)**:
for `1 < p, q, r < ∞` with `1/p + 1/q = 1/r`, if `[f]_{p, ℝ_g}^g <_g ∞` and
`[h]_{q, ℝ_g}^g <_g ∞`, then `[f ⊗ h]_{r, ℝ_g}^g <_g ∞` and
`[f ⊗ h]_{r, ℝ_g}^g ≤_g [f]_{p, ℝ_g}^g ⊗ [h]_{q, ℝ_g}^g`. -/
theorem gHolder_general_le_of_strictMono (hg : StrictMono g) (hsurj : Function.Surjective g)
    {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) (hpqr : 1 / p + 1 / q = 1 / r)
    {f h : ℝ → ℝ} (hf_meas : Measurable f) (hh_meas : Measurable h)
    (hf_int : gIntegrable g f p) (hh_int : gIntegrable g h q) :
    gIntegrable g (fun x ↦ gMul g (f x) (h x)) r ∧
      gLe g (gLpNorm g (fun x ↦ gMul g (f x) (h x)) r)
        (gMul g (gLpNorm g f p) (gLpNorm g h q)) := by
  obtain ⟨hcont_g, _, _, hw_meas, hw_nn⟩ :=
    strictMono_abs_weight_setup hg hsurj hf_meas hh_meas
  obtain ⟨hint, hbound⟩ := weighted_general_holder_of_nonneg hf_meas hh_meas hw_meas hw_nn
    hsurj hcont_g hp hq hr hpqr hf_int hh_int
  refine ⟨hint, ?_⟩
  rw [gLe_iff_le (Or.inl hg) hsurj, gLpNorm_eq_gInv_gWeightedLpNorm hsurj,
    gMul_def, g_gLpNorm hsurj, g_gLpNorm hsurj, gInv_le_gInv_iff hg hsurj]
  simpa only [gWeightedLpNorm_def, Function.comp_apply] using hbound

/-- **Three-exponent Pseudo-Hölder inequality (decreasing `g`)**:
for strictly decreasing `g` and positive weight `|g'|`,
`[f]_{p, |g'|}^g ⊗ [h]_{q, |g'|}^g ≤_g [f ⊗ h]_{r, |g'|}^g`. -/
theorem gHolder_general_ge_of_strictAnti (hg : StrictAnti g) (hsurj : Function.Surjective g)
    {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) (hpqr : 1 / p + 1 / q = 1 / r)
    {f h : ℝ → ℝ} (hf_meas : Measurable f) (hh_meas : Measurable h)
    (hf_int : Integrable (fun x ↦ |g (f x)| ^ p * |deriv g x|) volume)
    (hh_int : Integrable (fun x ↦ |g (h x)| ^ q * |deriv g x|) volume) :
    Integrable (fun x ↦ |g (gMul g (f x) (h x))| ^ r * |deriv g x|) volume ∧
      gLe g (gMul g (gAbsWeightedLpNorm g f p) (gAbsWeightedLpNorm g h q))
        (gAbsWeightedLpNorm g (fun x ↦ gMul g (f x) (h x)) r) := by
  obtain ⟨hcont_g, _, _, _, hw_meas, hw_nn⟩ :=
    strictAnti_abs_weight_setup hg hsurj hf_meas hh_meas
  obtain ⟨hint, hbound⟩ := weighted_general_holder_of_nonneg hf_meas hh_meas hw_meas hw_nn
    hsurj hcont_g hp hq hr hpqr hf_int hh_int
  refine ⟨hint, ?_⟩
  rw [gLe_iff_le (Or.inr hg) hsurj, gMul_def, g_gAbsWeightedLpNorm hsurj,
    g_gAbsWeightedLpNorm hsurj, gAbsWeightedLpNorm_def, gInv_le_gInv_iff_anti hg hsurj]
  exact hbound

private lemma lp_interpolation_setup (hsurj : Function.Surjective g)
    (hcont_g : Continuous g) (hcont_inv : Continuous (gInv g))
    {w : ℝ → ℝ} {p q t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {f : ℝ → ℝ} (hf_meas : Measurable f) :
    let f₁ := fun x ↦ gRpow g (gAbs g (f x)) t
    let f₂ := fun x ↦ gRpow g (gAbs g (f x)) (1 - t)
    Measurable f₁ ∧ Measurable f₂ ∧
      ((fun x ↦ |g (f₁ x)| ^ (p / t) * w x) = fun x ↦ |g (f x)| ^ p * w x) ∧
      ((fun x ↦ |g (f₂ x)| ^ (q / (1 - t)) * w x) = fun x ↦ |g (f x)| ^ q * w x) ∧
      (∀ x, |g (gMul g (f₁ x) (f₂ x))| = |g (f x)|) := by
  intro f₁ f₂
  have hgf_abs_meas : Measurable (fun x ↦ |g (f x)|) :=
    continuous_abs.measurable.comp (hcont_g.measurable.comp hf_meas)
  have hf₁_meas : Measurable f₁ := by
    have h2 : f₁ = gInv g ∘ fun x ↦ |g (f x)| ^ t := by
      ext x; simp [f₁, gRpow_def, g_gAbs hsurj]
    rw [h2]; exact hcont_inv.measurable.comp (hgf_abs_meas.pow_const t)
  have hf₂_meas : Measurable f₂ := by
    have h2 : f₂ = gInv g ∘ fun x ↦ |g (f x)| ^ (1 - t) := by
      ext x; simp [f₂, gRpow_def, g_gAbs hsurj]
    rw [h2]; exact hcont_inv.measurable.comp (hgf_abs_meas.pow_const (1 - t))
  have heq1 : (fun x ↦ |g (f₁ x)| ^ (p / t) * w x) = fun x ↦ |g (f x)| ^ p * w x := by
    ext x
    have hnn : 0 ≤ |g (f x)| ^ t := Real.rpow_nonneg (abs_nonneg _) _
    simp only [f₁, g_gRpow hsurj, g_gAbs hsurj, abs_of_nonneg hnn]
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ ht0.ne']
  have heq2 : (fun x ↦ |g (f₂ x)| ^ (q / (1 - t)) * w x) = fun x ↦ |g (f x)| ^ q * w x := by
    ext x
    have hnn : 0 ≤ |g (f x)| ^ (1 - t) := Real.rpow_nonneg (abs_nonneg _) _
    simp only [f₂, g_gRpow hsurj, g_gAbs hsurj, abs_of_nonneg hnn]
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ (sub_ne_zero.mpr ht1.ne')]
  have hprod_abs : ∀ x, |g (gMul g (f₁ x) (f₂ x))| = |g (f x)| := fun x ↦ by
    simp only [g_gMul hsurj, f₁, f₂, g_gRpow hsurj, g_gAbs hsurj]
    have hnn : 0 ≤ |g (f x)| ^ t * |g (f x)| ^ (1 - t) :=
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
    rw [abs_of_nonneg hnn]
    rcases eq_or_lt_of_le (abs_nonneg (g (f x))) with hz | hpos
    · rw [← hz, Real.zero_rpow ht0.ne', zero_mul]
    · rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]
  exact ⟨hf₁_meas, hf₂_meas, heq1, heq2, hprod_abs⟩

private lemma lp_interpolation_extract (hsurj : Function.Surjective g)
    {w F : ℝ → ℝ} (hw_nn : ∀ x, 0 ≤ w x) {p q r t : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ht0 : 0 < t) (ht1 : t < 1)
    (heq1 : (fun x ↦ |g (gRpow g (gAbs g (F x)) t)| ^ (p / t) * w x) =
      fun x ↦ |g (F x)| ^ p * w x)
    (heq2 : (fun x ↦ |g (gRpow g (gAbs g (F x)) (1 - t))| ^ (q / (1 - t)) * w x) =
      fun x ↦ |g (F x)| ^ q * w x)
    (hprod_abs : ∀ x, |g (gMul g (gRpow g (gAbs g (F x)) t)
      (gRpow g (gAbs g (F x)) (1 - t)))| = |g (F x)|)
    (hbound : (∫ x, |g (gMul g (gRpow g (gAbs g (F x)) t)
        (gRpow g (gAbs g (F x)) (1 - t)))| ^ r * w x) ^ (1 / r) ≤
      (∫ x, |g (gRpow g (gAbs g (F x)) t)| ^ (p / t) * w x) ^ (1 / (p / t)) *
        (∫ x, |g (gRpow g (gAbs g (F x)) (1 - t))| ^ (q / (1 - t)) * w x) ^
          (1 / (q / (1 - t)))) :
    (∫ x, |g (F x)| ^ r * w x) ^ (1 / r) ≤
      g (gMul g (gRpow g (gInv g ((∫ x, |g (F x)| ^ p * w x) ^ (1 / p))) t)
        (gRpow g (gInv g ((∫ x, |g (F x)| ^ q * w x) ^ (1 / q))) (1 - t))) := by
  have hlhs : ∫ x, |g (gMul g (gRpow g (gAbs g (F x)) t) (gRpow g (gAbs g (F x)) (1 - t)))| ^ r *
      w x = ∫ x, |g (F x)| ^ r * w x := by congr 1 with x; rw [hprod_abs x]
  have hint1 : ∫ x, |g (gRpow g (gAbs g (F x)) t)| ^ (p / t) * w x =
      ∫ x, |g (F x)| ^ p * w x := by rw [heq1]
  have hint2 : ∫ x, |g (gRpow g (gAbs g (F x)) (1 - t))| ^ (q / (1 - t)) * w x =
      ∫ x, |g (F x)| ^ q * w x := by rw [heq2]
  rw [hlhs, hint1, hint2] at hbound
  have hp_nn : 0 ≤ ∫ x, |g (F x)| ^ p * w x :=
    integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hw_nn x)
  have hq_nn : 0 ≤ ∫ x, |g (F x)| ^ q * w x :=
    integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hw_nn x)
  have heq_p : (∫ x, |g (F x)| ^ p * w x) ^ (1 / (p / t)) =
      ((∫ x, |g (F x)| ^ p * w x) ^ (1 / p)) ^ t := by
    rw [← Real.rpow_mul hp_nn]; congr 1; field_simp [ht0.ne', hp.ne']
  have heq_q : (∫ x, |g (F x)| ^ q * w x) ^ (1 / (q / (1 - t))) =
      ((∫ x, |g (F x)| ^ q * w x) ^ (1 / q)) ^ (1 - t) := by
    rw [← Real.rpow_mul hq_nn]; congr 1; field_simp [(sub_pos.mpr ht1).ne', hq.ne']
  rw [heq_p, heq_q] at hbound
  simpa only [gMul_def, g_gRpow hsurj, g_gInv hsurj] using hbound

/-- **`g`-`L^p` log-convexity / interpolation inequality (increasing `g`)**:
for `1 < p, q, r < ∞` and `0 < t < 1` with `t/p + (1 - t)/q = 1/r`, if `[f]_{p, ℝ_g}^g <_g ∞`
and `[f]_{q, ℝ_g}^g <_g ∞`, then `[f]_{r, ℝ_g}^g <_g ∞` and
`[f]_{r, ℝ_g}^g ≤_g ([f]_{p, ℝ_g}^g)^(t) ⊗ ([f]_{q, ℝ_g}^g)^(1 - t)`. -/
theorem gLp_interpolation_le_of_strictMono (hg : StrictMono g) (hsurj : Function.Surjective g)
    {p q r t : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) (ht0 : 0 < t) (ht1 : t < 1)
    (htpqr : t / p + (1 - t) / q = 1 / r)
    {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_p : gIntegrable g f p) (hf_q : gIntegrable g f q) :
    gIntegrable g f r ∧
      gLe g (gLpNorm g f r)
        (gMul g (gRpow g (gLpNorm g f p) t) (gRpow g (gLpNorm g f q) (1 - t))) := by
  have hp_pt : 1 < p / t := (one_lt_div ht0).mpr (by linarith)
  have hq_qt : 1 < q / (1 - t) := (one_lt_div (sub_pos.mpr ht1)).mpr (by linarith)
  have hpqr : 1 / (p / t) + 1 / (q / (1 - t)) = 1 / r := by simpa [one_div_div] using htpqr
  obtain ⟨hcont_g, hcont_inv⟩ := continuous_of_strictMono hg hsurj
  obtain ⟨hf₁_meas, hf₂_meas, heq1, heq2, hprod_abs⟩ := lp_interpolation_setup hsurj hcont_g
    hcont_inv (w := deriv g) (p := p) (q := q) ht0 ht1 hf_meas
  obtain ⟨hprod_int, hholder⟩ := gHolder_general_le_of_strictMono hg hsurj hp_pt hq_qt hr hpqr
    hf₁_meas hf₂_meas (by rw [gIntegrable_def, heq1]; exact hf_p)
    (by rw [gIntegrable_def, heq2]; exact hf_q)
  have hr_int : gIntegrable g f r := by
    rw [gIntegrable_def]
    have heq : (fun x ↦ |g (f x)| ^ r * deriv g x) =
        fun x ↦ |g (gMul g (gRpow g (gAbs g (f x)) t) (gRpow g (gAbs g (f x)) (1 - t)))| ^ r *
          deriv g x := by congr 1 with x; rw [hprod_abs x]
    rwa [heq]
  refine ⟨hr_int, ?_⟩
  rw [gLe_iff_le (Or.inl hg) hsurj, gLpNorm_eq_gInv_gWeightedLpNorm hsurj,
    gMul_def, g_gRpow hsurj, g_gRpow hsurj, g_gLpNorm hsurj, g_gLpNorm hsurj,
    gInv_le_gInv_iff hg hsurj]
  rw [gLe_iff_le (Or.inl hg) hsurj, gLpNorm_eq_gInv_gWeightedLpNorm hsurj,
    gMul_def, g_gLpNorm hsurj, g_gLpNorm hsurj, gInv_le_gInv_iff hg hsurj] at hholder
  simp only [gWeightedLpNorm_def, Function.comp_apply] at hholder ⊢
  simpa only [gWeightedLpNorm_def, Function.comp_apply, gMul_def, g_gRpow hsurj, g_gInv hsurj]
    using lp_interpolation_extract hsurj (fun _ ↦ hg.monotone.deriv_nonneg)
      (zero_lt_one.trans hp) (zero_lt_one.trans hq) ht0 ht1 heq1 heq2 hprod_abs hholder

/-- **`g`-`L^p` log-convexity / interpolation inequality (decreasing `g`)**:
for strictly decreasing `g` and positive weight `|g'|`,
`([f]_{p, |g'|}^g)^(t) ⊗ ([f]_{q, |g'|}^g)^(1 - t) ≤_g [f]_{r, |g'|}^g`. -/
theorem gLp_interpolation_ge_of_strictAnti (hg : StrictAnti g) (hsurj : Function.Surjective g)
    {p q r t : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) (ht0 : 0 < t) (ht1 : t < 1)
    (htpqr : t / p + (1 - t) / q = 1 / r)
    {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_p : Integrable (fun x ↦ |g (f x)| ^ p * |deriv g x|) volume)
    (hf_q : Integrable (fun x ↦ |g (f x)| ^ q * |deriv g x|) volume) :
    Integrable (fun x ↦ |g (f x)| ^ r * |deriv g x|) volume ∧
      gLe g (gMul g (gRpow g (gAbsWeightedLpNorm g f p) t)
          (gRpow g (gAbsWeightedLpNorm g f q) (1 - t)))
        (gAbsWeightedLpNorm g f r) := by
  have hp_pt : 1 < p / t := (one_lt_div ht0).mpr (by linarith)
  have hq_qt : 1 < q / (1 - t) := (one_lt_div (sub_pos.mpr ht1)).mpr (by linarith)
  have hpqr : 1 / (p / t) + 1 / (q / (1 - t)) = 1 / r := by simpa [one_div_div] using htpqr
  obtain ⟨hcont_g, hcont_inv⟩ := continuous_of_strictAnti hg hsurj
  obtain ⟨hf₁_meas, hf₂_meas, heq1, heq2, hprod_abs⟩ := lp_interpolation_setup hsurj hcont_g
    hcont_inv (w := fun x ↦ |deriv g x|) (p := p) (q := q) ht0 ht1 hf_meas
  obtain ⟨hprod_int, hholder⟩ := gHolder_general_ge_of_strictAnti hg hsurj hp_pt hq_qt hr hpqr
    hf₁_meas hf₂_meas (by rwa [heq1]) (by rwa [heq2])
  have hr_int : Integrable (fun x ↦ |g (f x)| ^ r * |deriv g x|) volume := by
    have heq : (fun x ↦ |g (f x)| ^ r * |deriv g x|) =
        fun x ↦ |g (gMul g (gRpow g (gAbs g (f x)) t) (gRpow g (gAbs g (f x)) (1 - t)))| ^ r *
          |deriv g x| := by congr 1 with x; rw [hprod_abs x]
    rwa [heq]
  refine ⟨hr_int, ?_⟩
  rw [gLe_iff_le (Or.inr hg) hsurj, gMul_def, g_gRpow hsurj, g_gRpow hsurj,
    g_gAbsWeightedLpNorm hsurj, g_gAbsWeightedLpNorm hsurj, gAbsWeightedLpNorm_def,
    gInv_le_gInv_iff_anti hg hsurj]
  rw [gLe_iff_le (Or.inr hg) hsurj, gMul_def, g_gAbsWeightedLpNorm hsurj,
    g_gAbsWeightedLpNorm hsurj, gAbsWeightedLpNorm_def, gInv_le_gInv_iff_anti hg hsurj] at hholder
  simpa only [gMul_def, g_gRpow hsurj, g_gInv hsurj] using
    lp_interpolation_extract hsurj (fun _ ↦ abs_nonneg _) (zero_lt_one.trans hp)
      (zero_lt_one.trans hq) ht0 ht1 heq1 heq2 hprod_abs hholder

/-- **Reverse Pseudo-Hölder inequality (increasing `g`, `0 < p < 1`)**:
for measurable `f, h : ℝ → ℝ_g` with `0 < |g (h x)|` almost everywhere (with respect to
`g'(x) dx`), finite `[f]_{p, ℝ_g}^g`, `[h]_{p', ℝ_g}^g`, and `[f ⊗ h]_{1, ℝ_g}^g`,
we have `[f]_{p, ℝ_g}^g ⊗ [h]_{p', ℝ_g}^g ≤_g [f ⊗ h]_{1, ℝ_g}^g`. -/
theorem gHolder_reverse_ge_of_strictMono (hg : StrictMono g) (hsurj : Function.Surjective g)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {f h : ℝ → ℝ}
    (hf_meas : Measurable f) (hh_meas : Measurable h)
    (hh_pos : ∀ᵐ x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (deriv g x)), 0 < |g (h x)|)
    (hf_int : gIntegrable g f p) (hh_int : gIntegrable g h (conjExp p))
    (hfh_int : gIntegrable g (fun x ↦ gMul g (f x) (h x)) 1) :
    gLe g (gMul g (gLpNorm g f p) (gLpNorm g h (conjExp p)))
      (gLpNorm g (fun x ↦ gMul g (f x) (h x)) 1) := by
  obtain ⟨hcont_g, _, _, hw_meas, hw_nn⟩ :=
    strictMono_abs_weight_setup hg hsurj hf_meas hh_meas
  have hfh1 : Integrable (fun x ↦ |g (gMul g (f x) (h x))| * deriv g x) volume := by
    have heq : (fun x ↦ |g (gMul g (f x) (h x))| * deriv g x) =
        fun x ↦ |g (gMul g (f x) (h x))| ^ (1 : ℝ) * deriv g x := by
      ext x; rw [Real.rpow_one]
    rw [heq]; exact hfh_int
  have hrev := weighted_reverse_holder_of_nonneg hw_meas hw_nn hsurj hcont_g hp0 hp1
    hf_meas hh_meas hh_pos hf_int hh_int hfh1
  rw [gLe_iff_le (Or.inl hg) hsurj, gLpNorm_eq_gInv_gWeightedLpNorm hsurj,
    gLpNorm_eq_gInv_gWeightedLpNorm hsurj, gLpNorm_eq_gInv_gWeightedLpNorm hsurj,
    gMul_def, g_gInv hsurj, g_gInv hsurj, gInv_le_gInv_iff hg hsurj]
  simpa only [gWeightedLpNorm_def, Function.comp_apply, div_one, Real.rpow_one] using hrev

/-- **Reverse Pseudo-Hölder inequality (decreasing `g`, `0 < p < 1`)**:
for strictly decreasing `g` and positive weight `|g'|`, with `0 < |g (h x)|` `|g'|`-a.e.,
`[f ⊗ h]_{1, |g'|}^g ≤_g [f]_{p, |g'|}^g ⊗ [h]_{p', |g'|}^g`. -/
theorem gHolder_reverse_le_of_strictAnti (hg : StrictAnti g) (hsurj : Function.Surjective g)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {f h : ℝ → ℝ}
    (hf_meas : Measurable f) (hh_meas : Measurable h)
    (hh_pos : ∀ᵐ x ∂(volume.withDensity fun x ↦ ENNReal.ofReal |deriv g x|), 0 < |g (h x)|)
    (hf_int : Integrable (fun x ↦ |g (f x)| ^ p * |deriv g x|) volume)
    (hh_int : Integrable (fun x ↦ |g (h x)| ^ conjExp p * |deriv g x|) volume)
    (hfh_int : Integrable (fun x ↦ |g (gMul g (f x) (h x))| ^ (1 : ℝ) * |deriv g x|) volume) :
    gLe g (gAbsWeightedLpNorm g (fun x ↦ gMul g (f x) (h x)) 1)
      (gMul g (gAbsWeightedLpNorm g f p) (gAbsWeightedLpNorm g h (conjExp p))) := by
  obtain ⟨hcont_g, _, _, _, hw_meas, hw_nn⟩ :=
    strictAnti_abs_weight_setup hg hsurj hf_meas hh_meas
  have hfh1 : Integrable (fun x ↦ |g (gMul g (f x) (h x))| * |deriv g x|) volume := by
    have heq : (fun x ↦ |g (gMul g (f x) (h x))| * |deriv g x|) =
        fun x ↦ |g (gMul g (f x) (h x))| ^ (1 : ℝ) * |deriv g x| := by
      ext x; rw [Real.rpow_one]
    rw [heq]; exact hfh_int
  have hrev := weighted_reverse_holder_of_nonneg hw_meas hw_nn hsurj hcont_g hp0 hp1
    hf_meas hh_meas hh_pos hf_int hh_int hfh1
  rw [gLe_iff_le (Or.inr hg) hsurj, gMul_def, g_gAbsWeightedLpNorm hsurj,
    g_gAbsWeightedLpNorm hsurj, gAbsWeightedLpNorm_def, gInv_le_gInv_iff_anti hg hsurj]
  simpa only [div_one, Real.rpow_one] using hrev

/-- **Reverse Pseudo-Hölder inequality (`p < 0` counterpart, increasing `g`)**:
when `p < 0`, `0 < p' < 1` and `conjExp (conjExp p) = p`, so exchanging `(f, p)` and
`(h, conjExp p)` yields the reverse Pseudo-Hölder inequality whenever `0 < |g (f x)|`
`g'(x) dx`-a.e. -/
theorem gHolder_reverse_neg_ge_of_strictMono (hg : StrictMono g) (hsurj : Function.Surjective g)
    {p : ℝ} (hp : p < 0) {f h : ℝ → ℝ} (hf_meas : Measurable f) (hh_meas : Measurable h)
    (hf_pos : ∀ᵐ x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (deriv g x)), 0 < |g (f x)|)
    (hf_int : gIntegrable g f p) (hh_int : gIntegrable g h (conjExp p))
    (hfh_int : gIntegrable g (fun x ↦ gMul g (f x) (h x)) 1) :
    gLe g (gMul g (gLpNorm g f p) (gLpNorm g h (conjExp p)))
      (gLpNorm g (fun x ↦ gMul g (f x) (h x)) 1) := by
  obtain ⟨hq0, hq1⟩ := conjExp_Ioo_of_neg hp
  have hcc : conjExp (conjExp p) = p := conjExp_conjExp hp.ne (by linarith)
  have hf_int' : gIntegrable g f (conjExp (conjExp p)) := by rwa [hcc]
  have hprod_comm : (fun x ↦ gMul g (h x) (f x)) = fun x ↦ gMul g (f x) (h x) := by
    ext x; exact gMul_comm g (h x) (f x)
  have hhf_int : gIntegrable g (fun x ↦ gMul g (h x) (f x)) 1 := by
    rwa [hprod_comm]
  have res := gHolder_reverse_ge_of_strictMono hg hsurj hq0 hq1 hh_meas hf_meas hf_pos
    hh_int hf_int' hhf_int
  have hmul_comm : gMul g (gLpNorm g h (conjExp p)) (gLpNorm g f (conjExp (conjExp p))) =
      gMul g (gLpNorm g f p) (gLpNorm g h (conjExp p)) := by
    rw [hcc, gMul_comm]
  rwa [hmul_comm, hprod_comm] at res

/-- **Reverse Pseudo-Hölder inequality (`p < 0` counterpart, decreasing `g`)**:
for `p < 0` and strictly decreasing `g` with weight `|g'|` and `0 < |g (f x)|` `|g'|`-a.e.,
`[f ⊗ h]_{1, |g'|}^g ≤_g [f]_{p, |g'|}^g ⊗ [h]_{p', |g'|}^g`. -/
theorem gHolder_reverse_neg_le_of_strictAnti (hg : StrictAnti g) (hsurj : Function.Surjective g)
    {p : ℝ} (hp : p < 0) {f h : ℝ → ℝ} (hf_meas : Measurable f) (hh_meas : Measurable h)
    (hf_pos : ∀ᵐ x ∂(volume.withDensity fun x ↦ ENNReal.ofReal |deriv g x|), 0 < |g (f x)|)
    (hf_int : Integrable (fun x ↦ |g (f x)| ^ p * |deriv g x|) volume)
    (hh_int : Integrable (fun x ↦ |g (h x)| ^ conjExp p * |deriv g x|) volume)
    (hfh_int : Integrable (fun x ↦ |g (gMul g (f x) (h x))| ^ (1 : ℝ) * |deriv g x|) volume) :
    gLe g (gAbsWeightedLpNorm g (fun x ↦ gMul g (f x) (h x)) 1)
      (gMul g (gAbsWeightedLpNorm g f p) (gAbsWeightedLpNorm g h (conjExp p))) := by
  obtain ⟨hq0, hq1⟩ := conjExp_Ioo_of_neg hp
  have hcc : conjExp (conjExp p) = p := conjExp_conjExp hp.ne (by linarith)
  have hf_int' : Integrable (fun x ↦ |g (f x)| ^ conjExp (conjExp p) * |deriv g x|) volume := by
    rwa [hcc]
  have hprod_comm : (fun x ↦ gMul g (h x) (f x)) = fun x ↦ gMul g (f x) (h x) := by
    ext x; exact gMul_comm g (h x) (f x)
  have hhf_int : Integrable (fun x ↦ |g (gMul g (h x) (f x))| ^ (1 : ℝ) * |deriv g x|) volume := by
    have hfun : (fun x ↦ |g (gMul g (h x) (f x))| ^ (1 : ℝ) * |deriv g x|) =
        fun x ↦ |g (gMul g (f x) (h x))| ^ (1 : ℝ) * |deriv g x| := by
      congr 2 with x; rw [gMul_comm]
    rw [hfun]; exact hfh_int
  have res := gHolder_reverse_le_of_strictAnti hg hsurj hq0 hq1 hh_meas hf_meas hf_pos
    hh_int hf_int' hhf_int
  have hmul_comm : gMul g (gAbsWeightedLpNorm g h (conjExp p))
      (gAbsWeightedLpNorm g f (conjExp (conjExp p))) =
      gMul g (gAbsWeightedLpNorm g f p) (gAbsWeightedLpNorm g h (conjExp p)) := by
    rw [hcc, gMul_comm]
  rwa [hmul_comm, hprod_comm] at res

end PseudoHolder

/-! ### 5. Counterexamples and Nonlinear Generator Witnesses -/

section CounterexamplesAndWitnesses

/-- Counterexample showing that generalized Pseudo-Hölder (`1 < p, q, r < ∞`, `1/p + 1/q = 1/r`)
fails with `[h]_{p', ℝ_g}^g <_g ∞` in place of `[h]_{q, ℝ_g}^g <_g ∞`: for `g = id`, `p = 4`,
`q = 4`, `r = 2` (`1/p + 1/q = 1/r`, `p' = 4/3`), `f = 1_{(0, 1]}`, and
`h(x) = x^(-1/2) * 1_{(0, 1]}`, we have `f ∈ L^4` and `h ∈ L^{4/3}` (since `x^(-2/3)` is integrable
on `(0, 1]`), yet `|f ⊗ h|^2 = x^(-1)` on `(0, 1]`, so `¬ gIntegrable g (f ⊗ h) 2`. -/
theorem gHolder_general_conjExp_typo_counterexample :
    let g : ℝ → ℝ := fun x ↦ x
    let p : ℝ := 4
    let q : ℝ := 4
    let r : ℝ := 2
    let f : ℝ → ℝ := Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ 1)
    let h : ℝ → ℝ := Set.indicator (Set.Ioc (0 : ℝ) 1) (fun x ↦ x ^ (-(1 / 2 : ℝ)))
    StrictMono g ∧ Function.Surjective g ∧ 1 < p ∧ 1 < q ∧ 1 < r ∧
      1 / p + 1 / q = 1 / r ∧
      gIntegrable g f p ∧ gIntegrable g h (conjExp p) ∧
      ¬ gIntegrable g (fun x ↦ gMul g (f x) (h x)) r := by
  intro g p q r f h
  have hmono : StrictMono g := fun _ _ hxy ↦ hxy
  have hsurj : Function.Surjective g := fun y ↦ ⟨y, rfl⟩
  have hinv : gInv g = fun y ↦ y := by ext y; exact g_gInv hsurj y
  have hderiv : deriv g = fun _ ↦ (1 : ℝ) := by ext x; exact (hasDerivAt_id x).deriv
  have hcp : conjExp p = 4 / 3 := by rw [conjExp_def]; norm_num [p]
  have hf_int : gIntegrable g f p := by
    rw [gIntegrable_def]
    have heq : (fun x ↦ |g (f x)| ^ p * deriv g x) =
        Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) := by
      ext x
      by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
      · simp [g, f, hx, hderiv]
      · simp [g, f, hx, hderiv, Real.zero_rpow (by norm_num [p] : p ≠ 0)]
    rw [heq]
    exact (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  have hh_int : gIntegrable g h (conjExp p) := by
    rw [gIntegrable_def, hcp]
    have hpow_int : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(2 / 3 : ℝ))) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hpow_on : IntegrableOn (fun x : ℝ ↦ x ^ (-(2 / 3 : ℝ))) (Set.Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hpow_int
    have heq : EqOn (fun x : ℝ ↦ x ^ (-(2 / 3 : ℝ)))
        (fun x ↦ |g (h x)| ^ (4 / 3 : ℝ) * deriv g x) (Set.Ioc 0 1) := fun x hx ↦ by
      have hpos : 0 < x ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hx.1 _
      simp only [Set.indicator_of_mem hx, g, h, hderiv, mul_one, abs_of_pos hpos,
        ← Real.rpow_mul hx.1.le]
      norm_num
    have hon : IntegrableOn (fun x ↦ |g (h x)| ^ (4 / 3 : ℝ) * deriv g x) (Set.Ioc 0 1) :=
      hpow_on.congr_fun heq measurableSet_Ioc
    rw [← integrable_indicator_iff measurableSet_Ioc] at hon
    refine hon.congr (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
    · simp [hx]
    · simp only [Set.indicator_of_notMem hx, g, h, hderiv, mul_one, abs_zero]
      rw [Real.zero_rpow (by norm_num)]
  have hprod_not : ¬ gIntegrable g (fun x ↦ gMul g (f x) (h x)) r := by
    intro hbad
    rw [gIntegrable_def] at hbad
    have hinv_int : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      have hon : IntegrableOn (fun x ↦ |g (gMul g (f x) (h x))| ^ r * deriv g x)
          (Set.Ioc 0 1) := hbad.integrableOn
      refine hon.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc
      have hx_pos : 0 < x := hx.1
      have hpow_pos : 0 < x ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hx_pos _
      simp only [gMul_def, hinv, g, f, h, Set.indicator_of_mem hx, one_mul, hderiv, mul_one,
        abs_of_pos hpow_pos, ← Real.rpow_mul hx_pos.le, r]
      norm_num [Real.rpow_neg_one]
    have hbad_inv : (0 : ℝ) ∉ Set.uIcc (0 : ℝ) 1 :=
      (intervalIntegrable_inv_iff.mp hinv_int).resolve_left (by norm_num)
    exact hbad_inv Set.left_mem_uIcc
  exact ⟨hmono, hsurj, by norm_num [p], by norm_num [q], by norm_num [r],
    by norm_num [p, q, r], hf_int, hh_int, hprod_not⟩

/-- Non-degenerate intended-domain satisfiability witness for Sections 3.1–3.2 (`gYoung`,
`gHolder`, `gHolder_general`, `gLp_interpolation`) on the nonlinear smooth increasing generator
`cubicLinearGen(x) = x^3 + x` with `a = 1`, `b = 2`, and `f = h = 1_{[0, 1]}`. -/
theorem cubicLinearGen_ineq_witness :
    let g := cubicLinearGen
    gLe g (gMul g 1 2)
        (gAdd g (gDiv g (gRpow g 1 2) (gInv g 2))
          (gDiv g (gRpow g 2 (conjExp 2)) (gInv g (conjExp 2)))) ∧
      gLe g (gLpNorm g (fun x ↦ gMul g (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ 1) x)
            (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ 1) x)) 1)
        (gMul g (gLpNorm g (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ 1)) 2)
          (gLpNorm g (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ 1)) (conjExp 2))) := by
  intro g
  obtain ⟨hm, hs, _, _⟩ := cubicLinearGen_props
  have h1_nn : (1 : ℝ) ∈ gNonneg g := by
    rw [mem_gNonneg_iff (Or.inl hm) hs, gZero_le_iff_nonneg hm hs, cubicLinearGen_def]; norm_num
  have h2_nn : (2 : ℝ) ∈ gNonneg g := by
    rw [mem_gNonneg_iff (Or.inl hm) hs, gZero_le_iff_nonneg hm hs, cubicLinearGen_def]; norm_num
  have hyoung := gYoung_le_of_strictMono hm hs (by norm_num : (1 : ℝ) < 2) h1_nn h2_nn
  set f : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ 1)
  have hf_meas : Measurable f := measurable_const.indicator measurableSet_Icc
  have hderiv_eq : ∀ x, deriv g x = 3 * x ^ 2 + 1 := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 3 + t) (3 * x ^ 2 + 1) x := by
      simpa [Nat.cast_ofNat] using (hasDerivAt_pow 3 x).fun_add (hasDerivAt_id x)
    exact h1.deriv
  have hint2 : gIntegrable g f 2 := by
    rw [gIntegrable_def]
    have heq : (fun x ↦ |g (f x)| ^ (2 : ℝ) * deriv g x) =
        Set.indicator (Set.Icc (0 : ℝ) 1) (fun x ↦ 4 * (3 * x ^ 2 + 1)) := by
      ext x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · simp only [Set.indicator_of_mem hx, g, cubicLinearGen_def, f, hderiv_eq]; norm_num
      · simp only [Set.indicator_of_notMem hx, g, cubicLinearGen_def, f]; norm_num
    rw [heq]
    exact (integrable_indicator_iff measurableSet_Icc).mpr
      ((by fun_prop : Continuous fun x : ℝ ↦ 4 * (3 * x ^ 2 + 1)).continuousOn.integrableOn_Icc)
  have hcp : conjExp 2 = 2 := by rw [conjExp_def]; norm_num
  have hint2' : gIntegrable g f (conjExp 2) := by rw [hcp]; exact hint2
  have hholder := (gHolder_le_of_strictMono hm hs (by norm_num : (1 : ℝ) < 2)
    hf_meas hf_meas hint2 hint2').2
  exact ⟨hyoung, hholder⟩

/-- Non-degenerate intended-domain satisfiability witness for decreasing-generator Section 3.2
theorems (`gHolder_ge_of_strictAnti`, `gHolder_general_ge_of_strictAnti`) on
`negCubicLinearGen(x) = -(x^3 + x)` with `f = h = 1_{[0, 1]}`. -/
theorem negCubicLinearGen_ineq_witness :
    let g := negCubicLinearGen
    let f : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ 1)
    gLe g (gMul g (gAbsWeightedLpNorm g f 2) (gAbsWeightedLpNorm g f (conjExp 2)))
      (gAbsWeightedLpNorm g (fun x ↦ gMul g (f x) (f x)) 1) := by
  intro g f
  obtain ⟨ha, hs, _, _⟩ := negCubicLinearGen_props
  have hf_meas : Measurable f := measurable_const.indicator measurableSet_Icc
  have hderiv_eq : ∀ x, deriv g x = -(3 * x ^ 2 + 1) := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 3 + t) (3 * x ^ 2 + 1) x := by
      simpa [Nat.cast_ofNat] using (hasDerivAt_pow 3 x).fun_add (hasDerivAt_id x)
    exact h1.neg.deriv
  have hint2 : Integrable (fun x ↦ |g (f x)| ^ (2 : ℝ) * |deriv g x|) volume := by
    have heq : (fun x ↦ |g (f x)| ^ (2 : ℝ) * |deriv g x|) =
        Set.indicator (Set.Icc (0 : ℝ) 1) (fun x ↦ 4 * (3 * x ^ 2 + 1)) := by
      ext x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · have hpos : 0 ≤ 3 * x ^ 2 + 1 := by positivity
        have hder : |deriv g x| = 3 * x ^ 2 + 1 := by
          rw [hderiv_eq x, abs_neg, abs_of_nonneg hpos]
        simp only [Set.indicator_of_mem hx, g, negCubicLinearGen_def, f, hder]; norm_num
      · simp only [Set.indicator_of_notMem hx, g, negCubicLinearGen_def, f]; norm_num
    rw [heq]
    exact (integrable_indicator_iff measurableSet_Icc).mpr
      ((by fun_prop : Continuous fun x : ℝ ↦ 4 * (3 * x ^ 2 + 1)).continuousOn.integrableOn_Icc)
  have hcp : conjExp 2 = 2 := by rw [conjExp_def]; norm_num
  have hint2' : Integrable (fun x ↦ |g (f x)| ^ conjExp 2 * |deriv g x|) volume := by
    rw [hcp]; exact hint2
  exact (gHolder_ge_of_strictAnti ha hs (by norm_num : (1 : ℝ) < 2)
    hf_meas hf_meas hint2 hint2').2

end CounterexamplesAndWitnesses

end Papers.arxiv_2006_06927
