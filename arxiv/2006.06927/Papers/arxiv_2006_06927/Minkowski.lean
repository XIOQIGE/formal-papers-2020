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
public import Papers.arxiv_2006_06927.Inequalities

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Pseudo-Minkowski Inequalities (Section 3.3)

This module formalizes Section 3.3 ("Minkowski's inequality") of Pankaj Jain's preprint
"Classical inequalities for pseudo-integral" (`arXiv:2006.06927v1`), along with sharp
counterexamples and concrete non-degenerate witnesses on nonlinear generators:

1. **Pseudo-Minkowski inequality for `1 < p < ∞` (Theorem 3.10)**:
   * `gMinkowski_le_of_strictMono`: `[f ⊕ h]_{p, ℝ_g}^g ≤_g [f]_{p, ℝ_g}^g ⊕ [h]_{p, ℝ_g}^g`
     for increasing `g`.
   * `gMinkowski_ge_of_strictAnti`: decreasing-generator counterpart using the positive weight
     `|g'(x)| = -g'(x)` (together with `gAbsWeightedLpNorm`).
2. **Reverse Pseudo-Minkowski inequality for `p < 1, p ≠ 0` (Theorem 3.11)**:
   * `gMinkowski_reverse_ge_of_strictMono`: `[f]_{p, ℝ_g}^g ⊕ [h]_{p, ℝ_g}^g ≤_g`
     `[f ⊕ h]_{p, ℝ_g}^g` for `0 < p < 1`, increasing `g`, and `f, h : ℝ → ℝ_g⁺`.
   * `gMinkowski_reverse_le_of_strictAnti`: decreasing-generator counterpart (`0 < p < 1`)
     using `|g'(x)| = -g'(x)` and `0 ≤ g(f x), 0 ≤ g(h x)`.
   * `gMinkowski_reverse_neg_ge_of_strictMono` / `gMinkowski_reverse_neg_le_of_strictAnti`:
     `p < 0` counterparts for strictly positive functions `0 < g(f x), 0 < g(h x)`.
3. **Counterexamples and intended-domain witnesses**:
   * `gMinkowski_reverse_signed_counterexample`: reverse Minkowski fails without `f, h ∈ ℝ_g⁺`.
   * `gLpNorm_decreasing_negative_weight_counterexample`: literal `g'(x) ≤ 0` in `[f]_{p, ℝ_g}^g`
     produces a negative radicand `-1` under `(∫ |g(f)|^2 g')` and directly refutes the
     decreasing-generator reverse Hölder (`p = 1/2`, strictly positive `g ∘ f2, g ∘ h2` everywhere)
     and reverse Minkowski (`p = 1/3`) inequalities using only integer exponents `1/p, 1/p'`
     (zero fractional-power or `0^(-1)` totalization).
   * Concrete non-degenerate witnesses on `cubicLinearGen` and `negCubicLinearGen`.

## Main declarations

* `Papers.arxiv_2006_06927.gMinkowski_le_of_strictMono`,
  `Papers.arxiv_2006_06927.gMinkowski_ge_of_strictAnti`: Theorem 3.10.
* `Papers.arxiv_2006_06927.gMinkowski_reverse_ge_of_strictMono`,
  `Papers.arxiv_2006_06927.gMinkowski_reverse_le_of_strictAnti`,
  `Papers.arxiv_2006_06927.gMinkowski_reverse_neg_ge_of_strictMono`,
  `Papers.arxiv_2006_06927.gMinkowski_reverse_neg_le_of_strictAnti`: Theorem 3.11.
* `Papers.arxiv_2006_06927.gMinkowski_reverse_signed_counterexample`,
  `Papers.arxiv_2006_06927.gLpNorm_decreasing_negative_weight_counterexample`.

## Source correspondence

* Section 3.3 (`main.tex` lines 619–677): Theorem 3.10 (`gMinkowski_le_of_strictMono`,
  `gMinkowski_ge_of_strictAnti`) and Theorem 3.11 (`gMinkowski_reverse_ge_of_strictMono`,
  `gMinkowski_reverse_le_of_strictAnti`, `gMinkowski_reverse_neg_ge_of_strictMono`,
  `gMinkowski_reverse_neg_le_of_strictAnti`).
* Section 3.2/3.3 decreasing-generator weight note (`main.tex` lines 431–437, 477, 538, 576, 609,
  629, 674): `gLpNorm_decreasing_negative_weight_counterexample`.

## Implementation notes

For strictly decreasing generators `g`, `g'(x) ≤ 0` makes `∫ |g(f(x))|^p g'(x) dx ≤ 0`, producing
negative radicands for `1/p` even at `p = 2` and breaking inequalities even at integer `1/p, 1/p'`
(`p = 1/2`, `p = 1/3`). Replacing `g'` by `|g'| = -g'` yields the decreasing-generator
counterparts. Theorem 3.11 also requires `0 ≤ g(f x), 0 ≤ g(h x)`. See `README.md`
(`## Formalization Notes`).
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2006_06927

section Helpers

private lemma strictAnti_abs_weight_setup {g : ℝ → ℝ} (hg : StrictAnti g)
    (hsurj : Function.Surjective g) {f h : ℝ → ℝ} (hf_meas : Measurable f)
    (hh_meas : Measurable h) :
    Continuous g ∧ Measurable (fun x ↦ |g (f x)|) ∧ Measurable (fun x ↦ |g (h x)|) ∧
      Measurable (fun x ↦ -deriv g x) ∧ (∀ x, 0 ≤ -deriv g x) := by
  have hcont_g : Continuous g := (continuous_of_strictAnti hg hsurj).1
  refine ⟨hcont_g, ?_, ?_, (measurable_deriv g).neg,
    fun _ ↦ neg_nonneg.mpr hg.antitone.deriv_nonpos⟩
  · exact continuous_abs.measurable.comp (hcont_g.measurable.comp hf_meas)
  · exact continuous_abs.measurable.comp (hcont_g.measurable.comp hh_meas)

private lemma withDensity_neg_deriv_bridge {g : ℝ → ℝ} (hg : StrictAnti g) {F : ℝ → ℝ}
    (hF_int : Integrable (fun x ↦ F x * (-deriv g x)) volume) :
    Integrable F (volume.withDensity fun x ↦ ENNReal.ofReal (-deriv g x)) ∧
      ∫ x, F x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (-deriv g x)) =
        ∫ x, F x * (-deriv g x) := by
  have hw_meas : Measurable (fun x ↦ -deriv g x) := (measurable_deriv g).neg
  have hw_nn : ∀ x, 0 ≤ -deriv g x := fun _ ↦ neg_nonneg.mpr hg.antitone.deriv_nonpos
  have h1 : Integrable F (volume.withDensity fun x ↦ ENNReal.ofReal (-deriv g x)) := by
    rw [integrable_withDensity_iff_integrable_smul₀' hw_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simpa [ENNReal.toReal_ofReal (hw_nn _), smul_eq_mul, mul_comm] using hF_int
  have h2 : ∫ x, F x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (-deriv g x)) =
      ∫ x, F x * (-deriv g x) := by
    rw [integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1 with x
    simp [ENNReal.toReal_ofReal (hw_nn x), smul_eq_mul, mul_comm]
  exact ⟨h1, h2⟩

private lemma withDensity_deriv_bridge_mk {g : ℝ → ℝ} (hg : StrictMono g) {F : ℝ → ℝ}
    (hF_int : Integrable (fun x ↦ F x * deriv g x) volume) :
    Integrable F (volume.withDensity fun x ↦ ENNReal.ofReal (deriv g x)) ∧
      ∫ x, F x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (deriv g x)) =
        ∫ x, F x * deriv g x := by
  have hw_meas : Measurable (deriv g) := measurable_deriv g
  have hw_nn : ∀ x, 0 ≤ deriv g x := fun _ ↦ hg.monotone.deriv_nonneg
  have h1 : Integrable F (volume.withDensity fun x ↦ ENNReal.ofReal (deriv g x)) := by
    rw [integrable_withDensity_iff_integrable_smul₀' hw_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simpa [ENNReal.toReal_ofReal (hw_nn _), smul_eq_mul, mul_comm] using hF_int
  have h2 : ∫ x, F x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (deriv g x)) =
      ∫ x, F x * deriv g x := by
    rw [integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1 with x
    simp [ENNReal.toReal_ofReal (hw_nn x), smul_eq_mul, mul_comm]
  exact ⟨h1, h2⟩

end Helpers

/-! ### 2. Classical Weighted Minkowski Helper (`1 < p`) -/

section MinkowskiHelpers

/-- Classical weighted Minkowski inequality for nonnegative functions when `1 < p` and `w ≥ 0`. -/
theorem integral_weighted_minkowski_of_nonneg {f h w : ℝ → ℝ}
    (hf_meas : Measurable f) (hh_meas : Measurable h) (hw_meas : Measurable w)
    (hf_nn : ∀ x, 0 ≤ f x) (hh_nn : ∀ x, 0 ≤ h x) (hw_nn : ∀ x, 0 ≤ w x)
    {p : ℝ} (hp : 1 < p)
    (hf_int : Integrable (fun x ↦ f x ^ p * w x) volume)
    (hh_int : Integrable (fun x ↦ h x ^ p * w x) volume) :
    Integrable (fun x ↦ (f x + h x) ^ p * w x) volume ∧
      (∫ x, (f x + h x) ^ p * w x) ^ (1 / p) ≤
        (∫ x, f x ^ p * w x) ^ (1 / p) + (∫ x, h x ^ p * w x) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hsum_int : Integrable (fun x ↦ (f x + h x) ^ p * w x) volume := by
    have hpt : ∀ x, (f x + h x) ^ p * w x ≤
        2 ^ (p - 1) * (f x ^ p * w x) + 2 ^ (p - 1) * (h x ^ p * w x) := fun x ↦ by
      have hr : (f x + h x) ^ p ≤ 2 ^ (p - 1) * (f x ^ p + h x ^ p) := by
        lift f x to NNReal using hf_nn x with a ha
        lift h x to NNReal using hh_nn x with b hb
        exact mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow a b hp.le
      have hm := mul_le_mul_of_nonneg_right hr (hw_nn x)
      linarith [show 2 ^ (p - 1) * (f x ^ p + h x ^ p) * w x =
        2 ^ (p - 1) * (f x ^ p * w x) + 2 ^ (p - 1) * (h x ^ p * w x) by ring]
    refine ((hf_int.const_mul (2 ^ (p - 1))).add (hh_int.const_mul (2 ^ (p - 1)))).mono'
      ((((hf_meas.add hh_meas).pow_const p).mul hw_meas).aestronglyMeasurable) ?_
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg
      (mul_nonneg (Real.rpow_nonneg (add_nonneg (hf_nn x) (hh_nn x)) p) (hw_nn x))]
    exact hpt x
  refine ⟨hsum_int, ?_⟩
  set F : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
  set H : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (h x)
  set W : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (w x)
  set μ : Measure ℝ := volume.withDensity W
  have hW_meas : Measurable W := hw_meas.ennreal_ofReal
  have hF_meas : Measurable F := hf_meas.ennreal_ofReal
  have hH_meas : Measurable H := hh_meas.ennreal_ofReal
  have h_enn := ENNReal.lintegral_Lp_add_le (μ := μ) hF_meas.aemeasurable hH_meas.aemeasurable hp.le
  have h_sum_eq : ∫⁻ x, (F + H) x ^ p ∂μ = ENNReal.ofReal (∫ x, (f x + h x) ^ p * w x) := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hW_meas.aemeasurable
      ((hF_meas.add hH_meas).pow_const p).aemeasurable]
    have hmul : (fun x ↦ W x * (F + H) x ^ p) =
        fun x ↦ ENNReal.ofReal ((f x + h x) ^ p * w x) := by
      ext x
      simp only [Pi.add_apply, F, H, W]
      rw [← ENNReal.ofReal_add (hf_nn x) (hh_nn x),
        ENNReal.ofReal_rpow_of_nonneg (add_nonneg (hf_nn x) (hh_nn x)) hp0.le,
        ← ENNReal.ofReal_mul (hw_nn x), mul_comm (w x)]
    change ∫⁻ x, W x * (F + H) x ^ p ∂volume = ENNReal.ofReal (∫ x, (f x + h x) ^ p * w x)
    rw [hmul, ← ofReal_integral_eq_lintegral_ofReal hsum_int
      (ae_of_all _ fun x ↦
        mul_nonneg (Real.rpow_nonneg (add_nonneg (hf_nn x) (hh_nn x)) p) (hw_nn x))]
  have h_f_eq : ∫⁻ x, F x ^ p ∂μ = ENNReal.ofReal (∫ x, f x ^ p * w x) := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hW_meas.aemeasurable
      (hF_meas.pow_const p).aemeasurable]
    have hmul : (fun x ↦ W x * F x ^ p) = fun x ↦ ENNReal.ofReal (f x ^ p * w x) := by
      ext x
      simp only [F, W]
      rw [ENNReal.ofReal_rpow_of_nonneg (hf_nn x) hp0.le,
        ← ENNReal.ofReal_mul (hw_nn x), mul_comm (w x)]
    change ∫⁻ x, W x * F x ^ p ∂volume = ENNReal.ofReal (∫ x, f x ^ p * w x)
    rw [hmul, ← ofReal_integral_eq_lintegral_ofReal hf_int
      (ae_of_all _ fun x ↦ mul_nonneg (Real.rpow_nonneg (hf_nn x) p) (hw_nn x))]
  have h_h_eq : ∫⁻ x, H x ^ p ∂μ = ENNReal.ofReal (∫ x, h x ^ p * w x) := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hW_meas.aemeasurable
      (hH_meas.pow_const p).aemeasurable]
    have hmul : (fun x ↦ W x * H x ^ p) = fun x ↦ ENNReal.ofReal (h x ^ p * w x) := by
      ext x
      simp only [H, W]
      rw [ENNReal.ofReal_rpow_of_nonneg (hh_nn x) hp0.le,
        ← ENNReal.ofReal_mul (hw_nn x), mul_comm (w x)]
    change ∫⁻ x, W x * H x ^ p ∂volume = ENNReal.ofReal (∫ x, h x ^ p * w x)
    rw [hmul, ← ofReal_integral_eq_lintegral_ofReal hh_int
      (ae_of_all _ fun x ↦ mul_nonneg (Real.rpow_nonneg (hh_nn x) p) (hw_nn x))]
  rw [h_sum_eq, h_f_eq, h_h_eq] at h_enn
  have hIf : 0 ≤ ∫ x, f x ^ p * w x :=
    integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (hf_nn x) p) (hw_nn x)
  have hIh : 0 ≤ ∫ x, h x ^ p * w x :=
    integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (hh_nn x) p) (hw_nn x)
  have hIs : 0 ≤ ∫ x, (f x + h x) ^ p * w x :=
    integral_nonneg fun x ↦
      mul_nonneg (Real.rpow_nonneg (add_nonneg (hf_nn x) (hh_nn x)) p) (hw_nn x)
  have h1s : ENNReal.ofReal (∫ x, (f x + h x) ^ p * w x) ^ (1 / p) =
      ENNReal.ofReal ((∫ x, (f x + h x) ^ p * w x) ^ (1 / p)) :=
    ENNReal.ofReal_rpow_of_nonneg hIs (by positivity)
  have h1f : ENNReal.ofReal (∫ x, f x ^ p * w x) ^ (1 / p) =
      ENNReal.ofReal ((∫ x, f x ^ p * w x) ^ (1 / p)) :=
    ENNReal.ofReal_rpow_of_nonneg hIf (by positivity)
  have h1h : ENNReal.ofReal (∫ x, h x ^ p * w x) ^ (1 / p) =
      ENNReal.ofReal ((∫ x, h x ^ p * w x) ^ (1 / p)) :=
    ENNReal.ofReal_rpow_of_nonneg hIh (by positivity)
  rw [h1s, h1f, h1h, ← ENNReal.ofReal_add (Real.rpow_nonneg hIf _) (Real.rpow_nonneg hIh _)]
    at h_enn
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_enn

end MinkowskiHelpers

/-! ### 3. Pseudo-Minkowski Inequalities (Theorems 3.10 and 3.11) -/

section PseudoMinkowski

variable {g : ℝ → ℝ}

/-- **Pseudo-Minkowski inequality (increasing `g`, `1 < p < ∞`)**:
for measurable `f, h : ℝ → ℝ_g` with `[f]_{p, ℝ_g}^g <_g ∞` and `[h]_{p, ℝ_g}^g <_g ∞`, we have
`[f ⊕ h]_{p, ℝ_g}^g <_g ∞` and `[f ⊕ h]_{p, ℝ_g}^g ≤_g [f]_{p, ℝ_g}^g ⊕ [h]_{p, ℝ_g}^g`. -/
theorem gMinkowski_le_of_strictMono (hg : StrictMono g) (hsurj : Function.Surjective g)
    {p : ℝ} (hp : 1 < p) {f h : ℝ → ℝ} (hf_meas : Measurable f) (hh_meas : Measurable h)
    (hf_int : gIntegrable g f p) (hh_int : gIntegrable g h p) :
    gIntegrable g (fun x ↦ gAdd g (f x) (h x)) p ∧
      gLe g (gLpNorm g (fun x ↦ gAdd g (f x) (h x)) p)
        (gAdd g (gLpNorm g f p) (gLpNorm g h p)) := by
  have hcont_g : Continuous g := (continuous_of_strictMono hg hsurj).1
  have hgf_meas : Measurable (fun x ↦ |g (f x)|) :=
    continuous_abs.measurable.comp (hcont_g.measurable.comp hf_meas)
  have hgh_meas : Measurable (fun x ↦ |g (h x)|) :=
    continuous_abs.measurable.comp (hcont_g.measurable.comp hh_meas)
  have hw_meas : Measurable (deriv g) := measurable_deriv g
  have hw_nn : ∀ x, 0 ≤ deriv g x := fun _ ↦ hg.monotone.deriv_nonneg
  obtain ⟨hsum_int, hmink⟩ := integral_weighted_minkowski_of_nonneg hgf_meas hgh_meas hw_meas
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) hw_nn hp hf_int hh_int
  have hpt : ∀ x, |g (gAdd g (f x) (h x))| ^ p * deriv g x ≤
      (|g (f x)| + |g (h x)|) ^ p * deriv g x := fun x ↦ by
    rw [g_gAdd hsurj]
    refine mul_le_mul_of_nonneg_right ?_ (hw_nn x)
    exact Real.rpow_le_rpow (abs_nonneg _) (abs_add_le (g (f x)) (g (h x)))
      (zero_lt_one.trans hp).le
  have hfadd_meas : Measurable (fun x ↦ |g (gAdd g (f x) (h x))| ^ p * deriv g x) := by
    have h1 : (fun x ↦ |g (gAdd g (f x) (h x))| ^ p * deriv g x) =
        fun x ↦ |g (f x) + g (h x)| ^ p * deriv g x := by
      ext x; rw [g_gAdd hsurj]
    rw [h1]
    have hsum_meas : Measurable (fun x ↦ g (f x) + g (h x)) :=
      (hcont_g.measurable.comp hf_meas).add (hcont_g.measurable.comp hh_meas)
    exact ((continuous_abs.measurable.comp hsum_meas).pow_const p).mul hw_meas
  have hadd_int : gIntegrable g (fun x ↦ gAdd g (f x) (h x)) p := by
    rw [gIntegrable_def]
    refine hsum_int.mono' hfadd_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hw_nn x))]
    exact hpt x
  refine ⟨hadd_int, ?_⟩
  rw [gLe_iff_le (Or.inl hg) hsurj, gLpNorm_eq_gInv_gWeightedLpNorm hsurj,
    gAdd_def, g_gLpNorm hsurj, g_gLpNorm hsurj, gInv_le_gInv_iff hg hsurj]
  simp only [gWeightedLpNorm_def, Function.comp_apply]
  have hmono_int : (∫ x, |g (gAdd g (f x) (h x))| ^ p * deriv g x) ^ (1 / p) ≤
      (∫ x, (|g (f x)| + |g (h x)|) ^ p * deriv g x) ^ (1 / p) := by
    refine Real.rpow_le_rpow
      (integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hw_nn x))
      (integral_mono hadd_int hsum_int hpt) (by positivity)
  exact hmono_int.trans hmink

/-- **Pseudo-Minkowski inequality (decreasing `g`, `1 < p < ∞`)**:
for strictly decreasing `g` and `w = |g'| = -g'`, the `|g'|`-weighted pseudo-`L^p` functional
reverses direction: `[f]_{p, |g'|}^g ⊕ [h]_{p, |g'|}^g ≤_g [f ⊕ h]_{p, |g'|}^g`. -/
theorem gMinkowski_ge_of_strictAnti (hg : StrictAnti g) (hsurj : Function.Surjective g)
    {p : ℝ} (hp : 1 < p) {f h : ℝ → ℝ} (hf_meas : Measurable f) (hh_meas : Measurable h)
    (hf_int : Integrable (fun x ↦ |g (f x)| ^ p * |deriv g x|) volume)
    (hh_int : Integrable (fun x ↦ |g (h x)| ^ p * |deriv g x|) volume) :
    Integrable (fun x ↦ |g (gAdd g (f x) (h x))| ^ p * |deriv g x|) volume ∧
      gLe g (gAdd g (gAbsWeightedLpNorm g f p) (gAbsWeightedLpNorm g h p))
        (gAbsWeightedLpNorm g (fun x ↦ gAdd g (f x) (h x)) p) := by
  obtain ⟨hcont_g, hgf_meas, hgh_meas, hw_meas, hw_nn⟩ :=
    strictAnti_abs_weight_setup hg hsurj hf_meas hh_meas
  have habs_eq : ∀ x, |deriv g x| = -deriv g x := fun x ↦
    abs_of_nonpos hg.antitone.deriv_nonpos
  have hf_int' : Integrable (fun x ↦ |g (f x)| ^ p * (-deriv g x)) volume := by
    simpa [habs_eq] using hf_int
  have hh_int' : Integrable (fun x ↦ |g (h x)| ^ p * (-deriv g x)) volume := by
    simpa [habs_eq] using hh_int
  obtain ⟨hsum_int, hmink⟩ := integral_weighted_minkowski_of_nonneg hgf_meas hgh_meas hw_meas
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) hw_nn hp hf_int' hh_int'
  have hpt : ∀ x, |g (gAdd g (f x) (h x))| ^ p * (-deriv g x) ≤
      (|g (f x)| + |g (h x)|) ^ p * (-deriv g x) := fun x ↦ by
    rw [g_gAdd hsurj]
    refine mul_le_mul_of_nonneg_right ?_ (hw_nn x)
    exact Real.rpow_le_rpow (abs_nonneg _) (abs_add_le (g (f x)) (g (h x)))
      (zero_lt_one.trans hp).le
  have hfadd_meas : Measurable (fun x ↦ |g (gAdd g (f x) (h x))| ^ p * (-deriv g x)) := by
    have h1 : (fun x ↦ |g (gAdd g (f x) (h x))| ^ p * (-deriv g x)) =
        fun x ↦ |g (f x) + g (h x)| ^ p * (-deriv g x) := by
      ext x; rw [g_gAdd hsurj]
    rw [h1]
    have hsum_meas : Measurable (fun x ↦ g (f x) + g (h x)) :=
      (hcont_g.measurable.comp hf_meas).add (hcont_g.measurable.comp hh_meas)
    exact ((continuous_abs.measurable.comp hsum_meas).pow_const p).mul hw_meas
  have hadd_int' : Integrable (fun x ↦ |g (gAdd g (f x) (h x))| ^ p * (-deriv g x)) volume := by
    refine hsum_int.mono' hfadd_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hw_nn x))]
    exact hpt x
  refine ⟨by simpa [habs_eq] using hadd_int', ?_⟩
  rw [gLe_iff_le (Or.inr hg) hsurj, gAdd_def, g_gAbsWeightedLpNorm hsurj,
    g_gAbsWeightedLpNorm hsurj, gAbsWeightedLpNorm_def, gInv_le_gInv_iff_anti hg hsurj]
  simp_rw [habs_eq]
  have hmono_int : (∫ x, |g (gAdd g (f x) (h x))| ^ p * (-deriv g x)) ^ (1 / p) ≤
      (∫ x, (|g (f x)| + |g (h x)|) ^ p * (-deriv g x)) ^ (1 / p) := by
    refine Real.rpow_le_rpow
      (integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hw_nn x))
      (integral_mono hadd_int' hsum_int hpt) (by positivity)
  exact hmono_int.trans hmink

/-- **Reverse Pseudo-Minkowski inequality (increasing `g`, `0 < p < 1`)**:
for nonnegative measurable `f, h : ℝ → ℝ_g⁺` (`0_g ≤ f x, h x`) with `[f]_{p, ℝ_g}^g <_g ∞` and
`[h]_{p, ℝ_g}^g <_g ∞`, we have `[f]_{p, ℝ_g}^g ⊕ [h]_{p, ℝ_g}^g ≤_g [f ⊕ h]_{p, ℝ_g}^g`. -/
theorem gMinkowski_reverse_ge_of_strictMono (hg : StrictMono g) (hsurj : Function.Surjective g)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {f h : ℝ → ℝ}
    (hf_meas : Measurable f) (hh_meas : Measurable h)
    (hf_nn : ∀ x, f x ∈ gNonneg g) (hh_nn : ∀ x, h x ∈ gNonneg g)
    (hf_int : gIntegrable g f p) (hh_int : gIntegrable g h p) :
    gIntegrable g (fun x ↦ gAdd g (f x) (h x)) p ∧
      gLe g (gAdd g (gLpNorm g f p) (gLpNorm g h p))
        (gLpNorm g (fun x ↦ gAdd g (f x) (h x)) p) := by
  have hcont_g : Continuous g := (continuous_of_strictMono hg hsurj).1
  have hgf_nn : ∀ x, 0 ≤ g (f x) := fun x ↦
    (gZero_le_iff_nonneg hg hsurj (f x)).mp ((mem_gNonneg_iff (Or.inl hg) hsurj (f x)).mp (hf_nn x))
  have hgh_nn : ∀ x, 0 ≤ g (h x) := fun x ↦
    (gZero_le_iff_nonneg hg hsurj (h x)).mp ((mem_gNonneg_iff (Or.inl hg) hsurj (h x)).mp (hh_nn x))
  have hgf_meas : Measurable (fun x ↦ g (f x)) := hcont_g.measurable.comp hf_meas
  have hgh_meas : Measurable (fun x ↦ g (h x)) := hcont_g.measurable.comp hh_meas
  have hw_meas : Measurable (deriv g) := measurable_deriv g
  have hw_nn : ∀ x, 0 ≤ deriv g x := fun _ ↦ hg.monotone.deriv_nonneg
  have hf_int_pos : Integrable (fun x ↦ g (f x) ^ p * deriv g x) volume := by
    refine hf_int.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [abs_of_nonneg (hgf_nn x)]
  have hh_int_pos : Integrable (fun x ↦ g (h x) ^ p * deriv g x) volume := by
    refine hh_int.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [abs_of_nonneg (hgh_nn x)]
  have hsum_int_vol : Integrable (fun x ↦ (g (f x) + g (h x)) ^ p * deriv g x) volume := by
    have hpt : ∀ x, (g (f x) + g (h x)) ^ p * deriv g x ≤
        (g (f x) ^ p * deriv g x) + (g (h x) ^ p * deriv g x) := fun x ↦ by
      have hr := Real.rpow_add_le_add_rpow (hgf_nn x) (hgh_nn x) hp0.le hp1.le
      have hm := mul_le_mul_of_nonneg_right hr (hw_nn x)
      linarith
    refine (hf_int_pos.add hh_int_pos).mono'
      ((((hgf_meas.add hgh_meas).pow_const p).mul hw_meas).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg
      (mul_nonneg (Real.rpow_nonneg (add_nonneg (hgf_nn x) (hgh_nn x)) p) (hw_nn x))]
    exact hpt x
  have hadd_int : gIntegrable g (fun x ↦ gAdd g (f x) (h x)) p := by
    rw [gIntegrable_def]
    refine hsum_int_vol.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [g_gAdd hsurj, abs_of_nonneg (add_nonneg (hgf_nn x) (hgh_nn x))]
  obtain ⟨hf_μ, hfp_eq⟩ := withDensity_deriv_bridge_mk hg hf_int_pos
  obtain ⟨hh_μ, hhp_eq⟩ := withDensity_deriv_bridge_mk hg hh_int_pos
  obtain ⟨hs_μ, hsp_eq⟩ := withDensity_deriv_bridge_mk hg hsum_int_vol
  have hmink := integral_reverse_minkowski_of_nonneg hgf_meas hgh_meas hgf_nn hgh_nn hp0 hp1
    hf_μ hh_μ hs_μ
  have hsp_eq' : ∫ x, (g (f x) + g (h x)) ^ p ∂(volume.withDensity fun x ↦
      ENNReal.ofReal (deriv g x)) = ∫ x, (g (f x) + g (h x)) ^ p * deriv g x := hsp_eq
  rw [hfp_eq, hhp_eq, hsp_eq'] at hmink
  refine ⟨hadd_int, ?_⟩
  rw [gLe_iff_le (Or.inl hg) hsurj, gLpNorm_eq_gInv_gWeightedLpNorm hsurj,
    gLpNorm_eq_gInv_gWeightedLpNorm hsurj, gLpNorm_eq_gInv_gWeightedLpNorm hsurj,
    gAdd_def, g_gInv hsurj, g_gInv hsurj, gInv_le_gInv_iff hg hsurj]
  simp only [gWeightedLpNorm_def, Function.comp_apply]
  have h_eq1 : ∫ x, |g (f x)| ^ p * deriv g x = ∫ x, g (f x) ^ p * deriv g x := by
    congr 1 with x; rw [abs_of_nonneg (hgf_nn x)]
  have h_eq2 : ∫ x, |g (h x)| ^ p * deriv g x = ∫ x, g (h x) ^ p * deriv g x := by
    congr 1 with x; rw [abs_of_nonneg (hgh_nn x)]
  have h_eqs : ∫ x, |g (gAdd g (f x) (h x))| ^ p * deriv g x =
      ∫ x, (g (f x) + g (h x)) ^ p * deriv g x := by
    congr 1 with x; rw [g_gAdd hsurj, abs_of_nonneg (add_nonneg (hgf_nn x) (hgh_nn x))]
  rwa [h_eq1, h_eq2, h_eqs]

/-- **Reverse Pseudo-Minkowski inequality (decreasing `g`, `0 < p < 1`)**:
for strictly decreasing `g`, `0 ≤ g(f x), 0 ≤ g(h x)`, and weight `|g'| = -g'`,
`[f ⊕ h]_{p, |g'|}^g ≤_g [f]_{p, |g'|}^g ⊕ [h]_{p, |g'|}^g`. -/
theorem gMinkowski_reverse_le_of_strictAnti (hg : StrictAnti g) (hsurj : Function.Surjective g)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {f h : ℝ → ℝ}
    (hf_meas : Measurable f) (hh_meas : Measurable h)
    (hgf_nn : ∀ x, 0 ≤ g (f x)) (hgh_nn : ∀ x, 0 ≤ g (h x))
    (hf_int : Integrable (fun x ↦ |g (f x)| ^ p * |deriv g x|) volume)
    (hh_int : Integrable (fun x ↦ |g (h x)| ^ p * |deriv g x|) volume) :
    Integrable (fun x ↦ |g (gAdd g (f x) (h x))| ^ p * |deriv g x|) volume ∧
      gLe g (gAbsWeightedLpNorm g (fun x ↦ gAdd g (f x) (h x)) p)
        (gAdd g (gAbsWeightedLpNorm g f p) (gAbsWeightedLpNorm g h p)) := by
  obtain ⟨hcont_g, _, _, hw_meas, hw_nn⟩ :=
    strictAnti_abs_weight_setup hg hsurj hf_meas hh_meas
  have hgf_meas : Measurable (fun x ↦ g (f x)) := hcont_g.measurable.comp hf_meas
  have hgh_meas : Measurable (fun x ↦ g (h x)) := hcont_g.measurable.comp hh_meas
  have habs_eq : ∀ x, |deriv g x| = -deriv g x := fun x ↦
    abs_of_nonpos hg.antitone.deriv_nonpos
  have hf_int_pos : Integrable (fun x ↦ g (f x) ^ p * (-deriv g x)) volume := by
    refine hf_int.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [abs_of_nonneg (hgf_nn x), habs_eq x]
  have hh_int_pos : Integrable (fun x ↦ g (h x) ^ p * (-deriv g x)) volume := by
    refine hh_int.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [abs_of_nonneg (hgh_nn x), habs_eq x]
  have hsum_int_vol : Integrable (fun x ↦ (g (f x) + g (h x)) ^ p * (-deriv g x)) volume := by
    have hpt : ∀ x, (g (f x) + g (h x)) ^ p * (-deriv g x) ≤
        (g (f x) ^ p * (-deriv g x)) + (g (h x) ^ p * (-deriv g x)) := fun x ↦ by
      have hr := Real.rpow_add_le_add_rpow (hgf_nn x) (hgh_nn x) hp0.le hp1.le
      have hm := mul_le_mul_of_nonneg_right hr (hw_nn x)
      linarith
    refine (hf_int_pos.add hh_int_pos).mono'
      ((((hgf_meas.add hgh_meas).pow_const p).mul hw_meas).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg
      (mul_nonneg (Real.rpow_nonneg (add_nonneg (hgf_nn x) (hgh_nn x)) p) (hw_nn x))]
    exact hpt x
  have hadd_int : Integrable (fun x ↦ |g (gAdd g (f x) (h x))| ^ p * |deriv g x|) volume := by
    refine hsum_int_vol.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [g_gAdd hsurj, abs_of_nonneg (add_nonneg (hgf_nn x) (hgh_nn x)), habs_eq x]
  obtain ⟨hf_μ, hfp_eq⟩ := withDensity_neg_deriv_bridge hg hf_int_pos
  obtain ⟨hh_μ, hhp_eq⟩ := withDensity_neg_deriv_bridge hg hh_int_pos
  obtain ⟨hs_μ, hsp_eq⟩ := withDensity_neg_deriv_bridge hg hsum_int_vol
  have hmink := integral_reverse_minkowski_of_nonneg hgf_meas hgh_meas hgf_nn hgh_nn hp0 hp1
    hf_μ hh_μ hs_μ
  have hsp_eq' : ∫ x, (g (f x) + g (h x)) ^ p ∂(volume.withDensity fun x ↦
      ENNReal.ofReal (-deriv g x)) = ∫ x, (g (f x) + g (h x)) ^ p * (-deriv g x) := hsp_eq
  rw [hfp_eq, hhp_eq, hsp_eq'] at hmink
  refine ⟨hadd_int, ?_⟩
  rw [gLe_iff_le (Or.inr hg) hsurj, gAdd_def, g_gAbsWeightedLpNorm hsurj,
    g_gAbsWeightedLpNorm hsurj, gAbsWeightedLpNorm_def, gInv_le_gInv_iff_anti hg hsurj]
  simp_rw [habs_eq]
  have h_eq1 : ∫ x, |g (f x)| ^ p * (-deriv g x) = ∫ x, g (f x) ^ p * (-deriv g x) := by
    congr 1 with x; rw [abs_of_nonneg (hgf_nn x)]
  have h_eq2 : ∫ x, |g (h x)| ^ p * (-deriv g x) = ∫ x, g (h x) ^ p * (-deriv g x) := by
    congr 1 with x; rw [abs_of_nonneg (hgh_nn x)]
  have h_eqs : ∫ x, |g (gAdd g (f x) (h x))| ^ p * (-deriv g x) =
      ∫ x, (g (f x) + g (h x)) ^ p * (-deriv g x) := by
    congr 1 with x; rw [g_gAdd hsurj, abs_of_nonneg (add_nonneg (hgf_nn x) (hgh_nn x))]
  rwa [h_eq1, h_eq2, h_eqs]

/-- Classical reverse Minkowski inequality for `p < 0` when `0 < f x` and `0 < h x` everywhere:
`(∫ f^p)^(1/p) + (∫ h^p)^(1/p) ≤ (∫ (f + h)^p)^(1/p)`. -/
private lemma integral_reverse_minkowski_of_neg {μ : Measure ℝ}
    {f h : ℝ → ℝ} (hf_meas : Measurable f) (hh_meas : Measurable h)
    (hf_pos : ∀ x, 0 < f x) (hh_pos : ∀ x, 0 < h x)
    {p : ℝ} (hp : p < 0)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ)
    (hhp_int : Integrable (fun x ↦ h x ^ p) μ)
    (hsum_int : Integrable (fun x ↦ (f x + h x) ^ p) μ) :
    (∫ x, f x ^ p ∂μ) ^ (1 / p) + (∫ x, h x ^ p ∂μ) ^ (1 / p) ≤
      (∫ x, (f x + h x) ^ p ∂μ) ^ (1 / p) := by
  set S : ℝ → ℝ := fun x ↦ f x + h x
  have hS_meas : Measurable S := hf_meas.add hh_meas
  have hS_pos : ∀ x, 0 < S x := fun x ↦ add_pos (hf_pos x) (hh_pos x)
  have hS_nn : 0 ≤ ∫ x, S x ^ p ∂μ :=
    integral_nonneg fun x ↦ (Real.rpow_pos_of_pos (hS_pos x) p).le
  rcases eq_or_lt_of_le hS_nn with hS0 | hsum_pos
  · have hae : (fun x ↦ S x ^ p) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun x ↦ (Real.rpow_pos_of_pos (hS_pos x) p).le) hsum_int).mp hS0.symm
    have hfalse : ∀ᵐ x ∂μ, False := hae.mono fun x hx ↦
      (Real.rpow_pos_of_pos (hS_pos x) p).ne' hx
    have hf0 : ∫ x, f x ^ p ∂μ = 0 :=
      integral_eq_zero_of_ae (hfalse.mono fun _ h ↦ h.elim)
    have hh0 : ∫ x, h x ^ p ∂μ = 0 :=
      integral_eq_zero_of_ae (hfalse.mono fun _ h ↦ h.elim)
    rw [hf0, hh0, ← hS0, Real.zero_rpow (one_div_ne_zero hp.ne), add_zero]
  · obtain ⟨hq0, hq1⟩ := conjExp_Ioo_of_neg hp
    have hcc : conjExp (conjExp p) = p := conjExp_conjExp hp.ne (by linarith)
    set G : ℝ → ℝ := fun x ↦ S x ^ (p - 1)
    have hG_meas : Measurable G := hS_meas.pow_const (p - 1)
    have hG_nn : ∀ x, 0 ≤ G x := fun x ↦ (Real.rpow_pos_of_pos (hS_pos x) _).le
    have hGq_eq : ∀ x, G x ^ conjExp p = S x ^ p := fun x ↦ by
      rw [← Real.rpow_mul (hS_pos x).le, conjExp_def, mul_div_cancel₀ _ (by linarith : p - 1 ≠ 0)]
    have hGq_int : Integrable (fun x ↦ G x ^ conjExp p) μ := by
      simpa [hGq_eq] using hsum_int
    have hG_sum : ∀ x, f x * G x + h x * G x = S x ^ p := fun x ↦ by
      rw [← add_mul]
      change S x * S x ^ (p - 1) = S x ^ p
      rw [← Real.rpow_one_add' (hS_pos x).le (by linarith : 1 + (p - 1) ≠ 0)]
      ring_nf
    have hfG_int : Integrable (fun x ↦ f x * G x) μ := by
      refine hsum_int.mono' ((hf_meas.mul hG_meas).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
      have hnn : 0 ≤ f x * G x := mul_nonneg (hf_pos x).le (hG_nn x)
      rw [Real.norm_of_nonneg hnn]
      have hle : f x * G x ≤ f x * G x + h x * G x :=
        le_add_of_nonneg_right (mul_nonneg (hh_pos x).le (hG_nn x))
      exact hle.trans_eq (hG_sum x)
    have hhG_int : Integrable (fun x ↦ h x * G x) μ := by
      refine hsum_int.mono' ((hh_meas.mul hG_meas).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
      have hnn : 0 ≤ h x * G x := mul_nonneg (hh_pos x).le (hG_nn x)
      rw [Real.norm_of_nonneg hnn]
      have hle : h x * G x ≤ f x * G x + h x * G x :=
        le_add_of_nonneg_left (mul_nonneg (hf_pos x).le (hG_nn x))
      exact hle.trans_eq (hG_sum x)
    have hf_rev := integral_reverse_holder_of_nonneg hG_meas hf_meas hG_nn
      (ae_of_all _ hf_pos) hq0 hq1 hGq_int (by simpa [hcc] using hfp_int)
      (by simpa [mul_comm] using hfG_int)
    have hh_rev := integral_reverse_holder_of_nonneg hG_meas hh_meas hG_nn
      (ae_of_all _ hh_pos) hq0 hq1 hGq_int (by simpa [hcc] using hhp_int)
      (by simpa [mul_comm] using hhG_int)
    rw [hcc, show (fun x ↦ G x * f x) = fun x ↦ f x * G x from by ext x; ring] at hf_rev
    rw [hcc, show (fun x ↦ G x * h x) = fun x ↦ h x * G x from by ext x; ring] at hh_rev
    have hGq_int_eq : ∫ x, G x ^ conjExp p ∂μ = ∫ x, S x ^ p ∂μ := by
      congr 1 with x; exact hGq_eq x
    rw [hGq_int_eq] at hf_rev hh_rev
    have hsum_eq : ∫ x, f x * G x ∂μ + ∫ x, h x * G x ∂μ = ∫ x, S x ^ p ∂μ := by
      rw [← integral_add hfG_int hhG_int]
      congr 1 with x; exact hG_sum x
    have hcomb : (∫ x, S x ^ p ∂μ) ^ (1 / conjExp p) *
        ((∫ x, f x ^ p ∂μ) ^ (1 / p) + (∫ x, h x ^ p ∂μ) ^ (1 / p)) ≤ ∫ x, S x ^ p ∂μ := by
      have hadd := add_le_add hf_rev hh_rev
      linarith [hadd, hsum_eq]
    have hpow_pos : 0 < (∫ x, S x ^ p ∂μ) ^ (1 / conjExp p) :=
      Real.rpow_pos_of_pos hsum_pos _
    have hdiv := div_le_div_of_nonneg_right hcomb hpow_pos.le
    rw [mul_comm ((∫ x, S x ^ p ∂μ) ^ (1 / conjExp p)),
      mul_div_cancel_right₀ _ hpow_pos.ne'] at hdiv
    have hrhs : (∫ x, S x ^ p ∂μ) / (∫ x, S x ^ p ∂μ) ^ (1 / conjExp p) =
        (∫ x, S x ^ p ∂μ) ^ (1 / p) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hsum_pos.le]
      conv_lhs => lhs; rw [← Real.rpow_one (∫ x, S x ^ p ∂μ)]
      rw [← Real.rpow_add hsum_pos]
      congr 1
      have hcp := one_div_add_one_div_conjExp hp.ne (by linarith : p ≠ 1)
      linarith
    exact hdiv.trans_eq hrhs

/-- **Reverse Pseudo-Minkowski inequality (`p < 0` counterpart, increasing `g`)**:
for `p < 0` and strictly positive functions `0_g < f(x), h(x)` everywhere with
`[f]_{p, ℝ_g}^g <_g ∞` and `[h]_{p, ℝ_g}^g <_g ∞`,
`[f ⊕ h]_{p, ℝ_g}^g <_g ∞` and `[f]_{p, ℝ_g}^g ⊕ [h]_{p, ℝ_g}^g ≤_g [f ⊕ h]_{p, ℝ_g}^g`. -/
theorem gMinkowski_reverse_neg_ge_of_strictMono (hg : StrictMono g) (hsurj : Function.Surjective g)
    {p : ℝ} (hp : p < 0) {f h : ℝ → ℝ}
    (hf_meas : Measurable f) (hh_meas : Measurable h)
    (hf_pos : ∀ x, gZero g < f x) (hh_pos : ∀ x, gZero g < h x)
    (hf_int : gIntegrable g f p) (hh_int : gIntegrable g h p) :
    gIntegrable g (fun x ↦ gAdd g (f x) (h x)) p ∧
      gLe g (gAdd g (gLpNorm g f p) (gLpNorm g h p))
        (gLpNorm g (fun x ↦ gAdd g (f x) (h x)) p) := by
  have hcont_g : Continuous g := (continuous_of_strictMono hg hsurj).1
  have hgf_pos : ∀ x, 0 < g (f x) := fun x ↦ (gZero_lt_iff_pos hg hsurj (f x)).mp (hf_pos x)
  have hgh_pos : ∀ x, 0 < g (h x) := fun x ↦ (gZero_lt_iff_pos hg hsurj (h x)).mp (hh_pos x)
  have hgf_meas : Measurable (fun x ↦ g (f x)) := hcont_g.measurable.comp hf_meas
  have hgh_meas : Measurable (fun x ↦ g (h x)) := hcont_g.measurable.comp hh_meas
  have hw_meas : Measurable (deriv g) := measurable_deriv g
  have hw_nn : ∀ x, 0 ≤ deriv g x := fun _ ↦ hg.monotone.deriv_nonneg
  have hf_int_pos : Integrable (fun x ↦ g (f x) ^ p * deriv g x) volume := by
    refine hf_int.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [abs_of_pos (hgf_pos x)]
  have hh_int_pos : Integrable (fun x ↦ g (h x) ^ p * deriv g x) volume := by
    refine hh_int.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [abs_of_pos (hgh_pos x)]
  have hs_int_pos : Integrable (fun x ↦ (g (f x) + g (h x)) ^ p * deriv g x) volume := by
    refine hf_int_pos.mono'
      ((((hgf_meas.add hgh_meas).pow_const p).mul hw_meas).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    have hs_pos : 0 < g (f x) + g (h x) := add_pos (hgf_pos x) (hgh_pos x)
    have hr := Real.rpow_le_rpow_of_nonpos (hgf_pos x)
      (le_add_of_nonneg_right (hgh_pos x).le) hp.le
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos hs_pos p).le (hw_nn x))]
    exact mul_le_mul_of_nonneg_right hr (hw_nn x)
  have hs_int : gIntegrable g (fun x ↦ gAdd g (f x) (h x)) p := by
    rw [gIntegrable_def]
    refine hs_int_pos.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [g_gAdd hsurj, abs_of_pos (add_pos (hgf_pos x) (hgh_pos x))]
  obtain ⟨hf_μ, hfp_eq⟩ := withDensity_deriv_bridge_mk hg hf_int_pos
  obtain ⟨hh_μ, hhp_eq⟩ := withDensity_deriv_bridge_mk hg hh_int_pos
  obtain ⟨hs_μ, hsp_eq⟩ := withDensity_deriv_bridge_mk hg hs_int_pos
  have hIf_eq : ∫ x, |g (f x)| ^ p * deriv g x = ∫ x, g (f x) ^ p * deriv g x := by
    congr 1 with x; rw [abs_of_pos (hgf_pos x)]
  have hIh_eq : ∫ x, |g (h x)| ^ p * deriv g x = ∫ x, g (h x) ^ p * deriv g x := by
    congr 1 with x; rw [abs_of_pos (hgh_pos x)]
  have hIs_eq : ∫ x, |g (gAdd g (f x) (h x))| ^ p * deriv g x =
      ∫ x, (g (f x) + g (h x)) ^ p * deriv g x := by
    congr 1 with x; rw [g_gAdd hsurj, abs_of_pos (add_pos (hgf_pos x) (hgh_pos x))]
  have hmink := integral_reverse_minkowski_of_neg hgf_meas hgh_meas hgf_pos hgh_pos hp
    hf_μ hh_μ hs_μ
  rw [hfp_eq, hhp_eq, hsp_eq] at hmink
  refine ⟨hs_int, ?_⟩
  rw [gLe_iff_le (Or.inl hg) hsurj, gLpNorm_eq_gInv_gWeightedLpNorm hsurj,
    gLpNorm_eq_gInv_gWeightedLpNorm hsurj, gLpNorm_eq_gInv_gWeightedLpNorm hsurj,
    gAdd_def, g_gInv hsurj, g_gInv hsurj, gInv_le_gInv_iff hg hsurj]
  simp only [gWeightedLpNorm_def, Function.comp_apply]
  rwa [hIf_eq, hIh_eq, hIs_eq]

/-- **Reverse Pseudo-Minkowski inequality (`p < 0` counterpart, decreasing `g`)**:
for `p < 0`, strictly decreasing `g`, positive weight `|g'|`, and `0 < g(f x), 0 < g(h x)`,
`[f ⊕ h]_{p, |g'|}^g ≤_g [f]_{p, |g'|}^g ⊕ [h]_{p, |g'|}^g`. -/
theorem gMinkowski_reverse_neg_le_of_strictAnti (hg : StrictAnti g) (hsurj : Function.Surjective g)
    {p : ℝ} (hp : p < 0) {f h : ℝ → ℝ}
    (hf_meas : Measurable f) (hh_meas : Measurable h)
    (hgf_pos : ∀ x, 0 < g (f x)) (hgh_pos : ∀ x, 0 < g (h x))
    (hf_int : Integrable (fun x ↦ |g (f x)| ^ p * |deriv g x|) volume)
    (hh_int : Integrable (fun x ↦ |g (h x)| ^ p * |deriv g x|) volume) :
    Integrable (fun x ↦ |g (gAdd g (f x) (h x))| ^ p * |deriv g x|) volume ∧
      gLe g (gAbsWeightedLpNorm g (fun x ↦ gAdd g (f x) (h x)) p)
        (gAdd g (gAbsWeightedLpNorm g f p) (gAbsWeightedLpNorm g h p)) := by
  obtain ⟨hcont_g, _, _, hw_meas, hw_nn⟩ := strictAnti_abs_weight_setup hg hsurj hf_meas hh_meas
  have hgf_meas : Measurable (fun x ↦ g (f x)) := hcont_g.measurable.comp hf_meas
  have hgh_meas : Measurable (fun x ↦ g (h x)) := hcont_g.measurable.comp hh_meas
  have habs_eq : ∀ x, |deriv g x| = -deriv g x := fun x ↦
    abs_of_nonpos hg.antitone.deriv_nonpos
  have hf_int_pos : Integrable (fun x ↦ g (f x) ^ p * (-deriv g x)) volume := by
    refine hf_int.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [abs_of_pos (hgf_pos x), habs_eq x]
  have hh_int_pos : Integrable (fun x ↦ g (h x) ^ p * (-deriv g x)) volume := by
    refine hh_int.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [abs_of_pos (hgh_pos x), habs_eq x]
  have hs_int_pos : Integrable (fun x ↦ (g (f x) + g (h x)) ^ p * (-deriv g x)) volume := by
    refine hf_int_pos.mono'
      ((((hgf_meas.add hgh_meas).pow_const p).mul hw_meas).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    have hs_pos : 0 < g (f x) + g (h x) := add_pos (hgf_pos x) (hgh_pos x)
    have hr := Real.rpow_le_rpow_of_nonpos (hgf_pos x)
      (le_add_of_nonneg_right (hgh_pos x).le) hp.le
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos hs_pos p).le (hw_nn x))]
    exact mul_le_mul_of_nonneg_right hr (hw_nn x)
  have hs_int : Integrable (fun x ↦ |g (gAdd g (f x) (h x))| ^ p * |deriv g x|) volume := by
    refine hs_int_pos.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [g_gAdd hsurj, abs_of_pos (add_pos (hgf_pos x) (hgh_pos x)), habs_eq x]
  obtain ⟨hf_μ, hfp_eq⟩ := withDensity_neg_deriv_bridge hg hf_int_pos
  obtain ⟨hh_μ, hhp_eq⟩ := withDensity_neg_deriv_bridge hg hh_int_pos
  obtain ⟨hs_μ, hsp_eq⟩ := withDensity_neg_deriv_bridge hg hs_int_pos
  have hIf_eq : ∫ x, |g (f x)| ^ p * (-deriv g x) = ∫ x, g (f x) ^ p * (-deriv g x) := by
    congr 1 with x; rw [abs_of_pos (hgf_pos x)]
  have hIh_eq : ∫ x, |g (h x)| ^ p * (-deriv g x) = ∫ x, g (h x) ^ p * (-deriv g x) := by
    congr 1 with x; rw [abs_of_pos (hgh_pos x)]
  have hIs_eq : ∫ x, |g (gAdd g (f x) (h x))| ^ p * (-deriv g x) =
      ∫ x, (g (f x) + g (h x)) ^ p * (-deriv g x) := by
    congr 1 with x; rw [g_gAdd hsurj, abs_of_pos (add_pos (hgf_pos x) (hgh_pos x))]
  have hmink := integral_reverse_minkowski_of_neg hgf_meas hgh_meas hgf_pos hgh_pos hp
    hf_μ hh_μ hs_μ
  rw [hfp_eq, hhp_eq, hsp_eq] at hmink
  refine ⟨hs_int, ?_⟩
  rw [gLe_iff_le (Or.inr hg) hsurj, gAdd_def, g_gAbsWeightedLpNorm hsurj,
    g_gAbsWeightedLpNorm hsurj, gAbsWeightedLpNorm_def, gInv_le_gInv_iff_anti hg hsurj]
  simp_rw [habs_eq]
  rwa [hIf_eq, hIh_eq, hIs_eq]

end PseudoMinkowski

/-! ### 4. Counterexamples & Concrete Nonlinear Generator Witnesses -/

section CounterexamplesAndWitnesses

/-- Counterexample showing why reverse Pseudo-Minkowski requires nonnegativity (`f, h ∈ ℝ_g⁺`):
for `g = id`, `p = 1/2`, `f = 1_{[0, 1]}`, `h = -1_{[0, 1]}`, we have `f ⊕ h = 0`, so
`[f ⊕ h]_{1/2} = 0 < 2 = [f]_{1/2} ⊕ [h]_{1/2}`. -/
theorem gMinkowski_reverse_signed_counterexample :
    let g : ℝ → ℝ := fun x ↦ x
    let p : ℝ := 1 / 2
    let f : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ 1)
    let h : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ -1)
    StrictMono g ∧ Function.Surjective g ∧ 0 < p ∧ p < 1 ∧
      gIntegrable g f p ∧ gIntegrable g h p ∧
      gLpNorm g (fun x ↦ gAdd g (f x) (h x)) p <
        gAdd g (gLpNorm g f p) (gLpNorm g h p) := by
  intro g p f h
  have hmono : StrictMono g := fun _ _ hxy ↦ hxy
  have hsurj : Function.Surjective g := fun y ↦ ⟨y, rfl⟩
  have hinv : gInv g = fun y ↦ y := by ext y; exact g_gInv hsurj y
  have hderiv : deriv g = fun _ ↦ (1 : ℝ) := by ext x; exact (hasDerivAt_id x).deriv
  have hf_eq : (fun x ↦ |g (f x)| ^ p * deriv g x) =
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) := by
    ext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp [g, f, hx, hderiv]
    · simp [g, f, hx, hderiv, Real.zero_rpow (by norm_num [p] : p ≠ 0)]
  have hh_eq : (fun x ↦ |g (h x)| ^ p * deriv g x) =
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) := by
    ext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp [g, h, hx, hderiv]
    · simp [g, h, hx, hderiv, Real.zero_rpow (by norm_num [p] : p ≠ 0)]
  have hfh_zero : (fun x ↦ gAdd g (f x) (h x)) = fun _ ↦ 0 := by
    ext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [gAdd_def, hinv, g, f, h, hx]
  have hint_01 : Integrable (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))) volume :=
    integrable_indicator_iff measurableSet_Icc |>.mpr (integrableOn_const (by simp))
  refine ⟨hmono, hsurj, by norm_num [p], by norm_num [p], ?_, ?_, ?_⟩
  · rw [gIntegrable_def, hf_eq]; exact hint_01
  · rw [gIntegrable_def, hh_eq]; exact hint_01
  · rw [hfh_zero, gAdd_def, gLpNorm_eq_gInv_gWeightedLpNorm hsurj, g_gLpNorm hsurj,
      g_gLpNorm hsurj, hinv]
    simp only [gWeightedLpNorm_def, Function.comp_apply]
    have hlhs : ∫ x : ℝ, |g 0| ^ p * deriv g x = 0 := by
      simp [g, Real.zero_rpow (by norm_num [p] : p ≠ 0)]
    have hIf : ∫ x, |g (f x)| ^ p * deriv g x = 1 := by
      rw [hf_eq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]
      norm_num [Real.volume_real_Icc]
    have hIh : ∫ x, |g (h x)| ^ p * deriv g x = 1 := by
      rw [hh_eq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]
      norm_num [Real.volume_real_Icc]
    rw [hlhs, hIf, hIh]
    norm_num [p, Real.zero_rpow (by norm_num [p] : 1 / p ≠ 0)]

/-- Non-totalized counterexamples showing why the literal `g'(x) dx` functional `gLpNorm g f p`
breaks for strictly decreasing generators: for `g(x) = -x`,
1. With `f1 = -1_{[0, 1]}` (`0 ≤ g(f1 x)`, i.e. `f1 ≤_g 0_g`) and `p = 2`,
   `∫ |g(f1)|^2 g'(x) dx = -1 < 0`, so the classical `(-1)^(1/2)` radicand in `[f1]_{2, g, ℝ}`
   is negative.
2. With `p = 1/2` (`p' = -1`, integer `1/p = 2` and `1/p' = -1`) and strictly-positive-everywhere
   `f2(x) = -(if x ≤ 0 then 4 else 1) / (1 + x^2)^2` and `h2(x) = -(1 + x^2)` (so `0 < g(f2 x)`
   and `0 < g(h2 x)` everywhere on `ℝ`, avoiding both `0^(-1)` and negative-base fractional-power
   totalizations), all three integrals are finite with `∫ |g(f2)|^(1/2) g' = -3π/2`,
   `∫ |g(h2)|^(-1) g' = -π`, and `∫ |g(f2 ⊗ h2)|^1 g' = -5π/2`, giving
   `[f2]_{1/2}^g = -9π^2/4`, `[h2]_{-1}^g = 1/π`, `[f2]_{1/2}^g ⊗ [h2]_{-1}^g = 9π/4`, and
   `[f2 ⊗ h2]_1^g = 5π/2 > 9π/4`, refuting `[f2 ⊗ h2]_1^g ≤_g [f2]_{1/2}^g ⊗ [h2]_{-1}^g`.
3. With `p = 1/3` (`1/p = 3`), `f3 = -1_{[0, 1)}`, and `h3 = -1_{[1, 2]}` (disjoint supports,
   `0 ≤ g(f3 x), 0 ≤ g(h3 x)` matching the repaired nonnegativity hypothesis),
   `[f3]_{1/3}^g = [h3]_{1/3}^g = 1` and `[f3 ⊕ h3]_{1/3}^g = 8`, refuting
   `[f3 ⊕ h3]_{1/3}^g ≤_g [f3]_{1/3}^g ⊕ [h3]_{1/3}^g`. -/
theorem gLpNorm_decreasing_negative_weight_counterexample :
    let g : ℝ → ℝ := fun x ↦ -x
    let f1 : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ -1)
    let f2 : ℝ → ℝ := fun x ↦ -((if x ≤ 0 then (4 : ℝ) else 1) * ((1 + x ^ 2) ^ 2)⁻¹)
    let h2 : ℝ → ℝ := fun x ↦ -(1 + x ^ 2)
    let f3 : ℝ → ℝ := Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ -1)
    let h3 : ℝ → ℝ := Set.indicator (Set.Icc (1 : ℝ) 2) (fun _ ↦ -1)
    StrictAnti g ∧ Function.Surjective g ∧
      ∫ x : ℝ, |g (f1 x)| ^ (2 : ℝ) * deriv g x = -1 ∧
      (∀ x, 0 < g (f2 x) ∧ 0 < g (h2 x)) ∧
      gIntegrable g f2 (1 / 2) ∧ gIntegrable g h2 (conjExp (1 / 2)) ∧
      gIntegrable g (fun x ↦ gMul g (f2 x) (h2 x)) 1 ∧
      ¬ gLe g (gLpNorm g (fun x ↦ gMul g (f2 x) (h2 x)) 1)
          (gMul g (gLpNorm g f2 (1 / 2)) (gLpNorm g h2 (conjExp (1 / 2)))) ∧
      ¬ gLe g (gLpNorm g (fun x ↦ gAdd g (f3 x) (h3 x)) (1 / 3))
          (gAdd g (gLpNorm g f3 (1 / 3)) (gLpNorm g h3 (1 / 3))) := by
  intro g f1 f2 h2 f3 h3
  have hanti : StrictAnti g := fun _ _ hxy ↦ by simp [g]; linarith
  have hsurj : Function.Surjective g := fun y ↦ ⟨-y, by simp [g]⟩
  have hinv : gInv g = fun y ↦ -y := by
    ext y; exact hanti.injective (by simp [g, g_gInv hsurj])
  have hinv_app : ∀ y : ℝ, gInv g y = -y := fun y ↦ by rw [hinv]
  have hderiv : deriv g = fun _ ↦ (-1 : ℝ) := funext fun x ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
    exact hd.deriv
  have hI2 : ∫ x : ℝ, |g (f1 x)| ^ (2 : ℝ) * deriv g x = -1 := by
    have heq : (fun x ↦ |g (f1 x)| ^ (2 : ℝ) * deriv g x) =
        Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (-1 : ℝ)) := by
      ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [g, f1, hx]
    rw [heq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_neg_one]
    norm_num [Real.volume_real_Icc]
  have hcp : conjExp (1 / 2 : ℝ) = -1 := by rw [conjExp_def]; norm_num
  have hpos2 : ∀ x, 0 < g (f2 x) ∧ 0 < g (h2 x) := fun x ↦ by
    dsimp only [g, f2, h2]
    split_ifs <;> constructor <;> (rw [neg_neg]; positivity)
  have hpiece_int : ∀ d c : ℝ,
      Integrable (fun x : ℝ ↦ (if x ≤ 0 then d else c) * (1 + x ^ 2)⁻¹) volume := fun d c ↦ by
    have hsplit : (fun x : ℝ ↦ (if x ≤ 0 then d else c) * (1 + x ^ 2)⁻¹) =
        fun x ↦ Set.indicator (Set.Iic 0) (fun x ↦ d * (1 + x ^ 2)⁻¹) x +
          Set.indicator (Set.Ioi 0) (fun x ↦ c * (1 + x ^ 2)⁻¹) x := by
      ext x; by_cases hx : x ≤ 0 <;> simp [hx, Set.indicator]
    rw [hsplit]
    exact ((integrable_inv_one_add_sq.const_mul d).integrableOn.integrable_indicator
      measurableSet_Iic).add
      ((integrable_inv_one_add_sq.const_mul c).integrableOn.integrable_indicator measurableSet_Ioi)
  have hpiece : ∀ d c : ℝ,
      (∫ x : ℝ, (if x ≤ 0 then d else c) * (1 + x ^ 2)⁻¹) = (d + c) * (Real.pi / 2) := fun d c ↦ by
    have hsplit : (fun x : ℝ ↦ (if x ≤ 0 then d else c) * (1 + x ^ 2)⁻¹) =
        fun x ↦ Set.indicator (Set.Iic 0) (fun x ↦ d * (1 + x ^ 2)⁻¹) x +
          Set.indicator (Set.Ioi 0) (fun x ↦ c * (1 + x ^ 2)⁻¹) x := by
      ext x; by_cases hx : x ≤ 0 <;> simp [hx, Set.indicator]
    rw [hsplit, integral_add
      ((integrable_inv_one_add_sq.const_mul d).integrableOn.integrable_indicator measurableSet_Iic)
      ((integrable_inv_one_add_sq.const_mul c).integrableOn.integrable_indicator measurableSet_Ioi),
      integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioi,
      integral_const_mul, integral_const_mul, integral_Iic_inv_one_add_sq,
      integral_Ioi_inv_one_add_sq]
    simp; ring
  have hf2_fn : (fun x : ℝ ↦ |g (f2 x)| ^ (1 / 2 : ℝ) * deriv g x) =
      fun x ↦ -((if x ≤ 0 then (2 : ℝ) else 1) * (1 + x ^ 2)⁻¹) := by
    ext x
    rw [hderiv]
    dsimp only [g, f2]
    have hsq : (((1 + x ^ 2) ^ 2)⁻¹) ^ (1 / 2 : ℝ) = (1 + x ^ 2)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    split_ifs
    · rw [neg_neg, abs_of_pos (by positivity), Real.mul_rpow (by norm_num) (by positivity),
        h4, hsq]
      ring
    · rw [neg_neg, one_mul, abs_of_pos (by positivity), hsq]
      ring
  have hh2_fn : (fun x : ℝ ↦ |g (h2 x)| ^ (conjExp (1 / 2)) * deriv g x) =
      fun x ↦ -(1 + x ^ 2)⁻¹ := by
    ext x
    rw [hcp, hderiv]
    dsimp only [g, h2]
    rw [neg_neg, abs_of_pos (by positivity), Real.rpow_neg_one]
    ring
  have hfh_fn : (fun x : ℝ ↦ |g (gMul g (f2 x) (h2 x))| ^ (1 : ℝ) * deriv g x) =
      fun x ↦ -((if x ≤ 0 then (4 : ℝ) else 1) * (1 + x ^ 2)⁻¹) := by
    ext x
    rw [g_gMul hsurj, hderiv, Real.rpow_one]
    dsimp only [g, f2, h2]
    split_ifs <;> (rw [neg_neg, neg_neg, abs_of_pos (by positivity)]; field_simp)
  have hf2_gi : gIntegrable g f2 (1 / 2) := by
    rw [gIntegrable_def, hf2_fn]
    exact (hpiece_int 2 1).neg
  have hh2_gi : gIntegrable g h2 (conjExp (1 / 2)) := by
    rw [gIntegrable_def, hh2_fn]
    exact integrable_inv_one_add_sq.neg
  have hfh_gi : gIntegrable g (fun x ↦ gMul g (f2 x) (h2 x)) 1 := by
    rw [gIntegrable_def, hfh_fn]
    exact (hpiece_int 4 1).neg
  have hf2_int : ∫ x : ℝ, |g (f2 x)| ^ (1 / 2 : ℝ) * deriv g x = -(3 * Real.pi / 2) := by
    rw [hf2_fn, integral_neg, hpiece 2 1]; ring
  have hh2_int : ∫ x : ℝ, |g (h2 x)| ^ (conjExp (1 / 2)) * deriv g x = -Real.pi := by
    rw [hh2_fn, integral_neg, integral_univ_inv_one_add_sq]
  have hfh_int : ∫ x : ℝ, |g (gMul g (f2 x) (h2 x))| ^ (1 : ℝ) * deriv g x =
      -(5 * Real.pi / 2) := by
    rw [hfh_fn, integral_neg, hpiece 4 1]; ring
  have hnorm_f2 : gLpNorm g f2 (1 / 2) = -(9 * Real.pi ^ 2 / 4) := by
    rw [gLpNorm_eq_gInv_gWeightedLpNorm hsurj, gWeightedLpNorm_def]
    simp only [Function.comp_apply]
    rw [hf2_int, hinv_app, show (1 / (1 / 2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hnorm_h2 : gLpNorm g h2 (conjExp (1 / 2)) = Real.pi⁻¹ := by
    rw [gLpNorm_eq_gInv_gWeightedLpNorm hsurj, gWeightedLpNorm_def]
    simp only [Function.comp_apply]
    rw [hh2_int, hcp, hinv_app]
    norm_num [Real.rpow_neg_one]
  have hnorm_fh : gLpNorm g (fun x ↦ gMul g (f2 x) (h2 x)) 1 = 5 * Real.pi / 2 := by
    rw [gLpNorm_eq_gInv_gWeightedLpNorm hsurj, gWeightedLpNorm_def]
    simp only [Function.comp_apply, div_one, Real.rpow_one] at hfh_int ⊢
    rw [hfh_int, hinv_app]
    ring
  have hholder_fail : ¬ gLe g (gLpNorm g (fun x ↦ gMul g (f2 x) (h2 x)) 1)
      (gMul g (gLpNorm g f2 (1 / 2)) (gLpNorm g h2 (conjExp (1 / 2)))) := by
    rw [gLe_iff_le (Or.inr hanti) hsurj, hnorm_fh, gMul_def, hnorm_f2, hnorm_h2, hinv_app]
    simp only [g]
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [show -(-(9 * Real.pi ^ 2 / 4)) * -Real.pi⁻¹ = -(9 * Real.pi / 4) by
      field_simp [hpi.ne']]
    linarith
  have hf3_int : ∫ x : ℝ, |g (f3 x)| ^ (1 / 3 : ℝ) * deriv g x = -1 := by
    have heq : (fun x ↦ |g (f3 x)| ^ (1 / 3 : ℝ) * deriv g x) =
        Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (-1 : ℝ)) := by
      ext x
      by_cases hx : x ∈ Set.Ico (0 : ℝ) 1 <;> simp [g, f3, hx]
    rw [heq, integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_neg_one]
    norm_num [Real.volume_real_Ico]
  have hh3_int : ∫ x : ℝ, |g (h3 x)| ^ (1 / 3 : ℝ) * deriv g x = -1 := by
    have heq : (fun x ↦ |g (h3 x)| ^ (1 / 3 : ℝ) * deriv g x) =
        Set.indicator (Set.Icc (1 : ℝ) 2) (fun _ ↦ (-1 : ℝ)) := by
      ext x
      by_cases hx : x ∈ Set.Icc (1 : ℝ) 2 <;> simp [g, h3, hx]
    rw [heq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_neg_one]
    norm_num [Real.volume_real_Icc]
  have hf3h3_int : ∫ x : ℝ, |g (gAdd g (f3 x) (h3 x))| ^ (1 / 3 : ℝ) * deriv g x = -2 := by
    have heq : (fun x ↦ |g (gAdd g (f3 x) (h3 x))| ^ (1 / 3 : ℝ) * deriv g x) =
        Set.indicator (Set.Icc (0 : ℝ) 2) (fun _ ↦ (-1 : ℝ)) := by
      ext x
      simp only [gAdd_def, hinv_app, g, hderiv]
      by_cases hx01 : x ∈ Set.Ico (0 : ℝ) 1
      · have hx12 : x ∉ Set.Icc (1 : ℝ) 2 := fun h ↦ by linarith [hx01.2, h.1]
        have hx02 : x ∈ Set.Icc (0 : ℝ) 2 := ⟨hx01.1, by linarith [hx01.2]⟩
        simp [f3, h3, hx01, hx12, hx02]
      · by_cases hx12 : x ∈ Set.Icc (1 : ℝ) 2
        · have hx02 : x ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith [hx12.1], hx12.2⟩
          simp [f3, h3, hx01, hx12, hx02]
        · have hx02 : x ∉ Set.Icc (0 : ℝ) 2 := fun h ↦ by
            by_cases hx1 : x < 1
            · exact hx01 ⟨h.1, hx1⟩
            · exact hx12 ⟨not_lt.mp hx1, h.2⟩
          simp [f3, h3, hx01, hx12, hx02]
    rw [heq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_neg_one]
    norm_num [Real.volume_real_Icc]
  have hnorm_f3 : gLpNorm g f3 (1 / 3) = 1 := by
    rw [gLpNorm_eq_gInv_gWeightedLpNorm hsurj, gWeightedLpNorm_def]
    simp only [Function.comp_apply]
    rw [hf3_int, hinv_app, show (1 / (1 / 3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hnorm_h3 : gLpNorm g h3 (1 / 3) = 1 := by
    rw [gLpNorm_eq_gInv_gWeightedLpNorm hsurj, gWeightedLpNorm_def]
    simp only [Function.comp_apply]
    rw [hh3_int, hinv_app, show (1 / (1 / 3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hnorm_sum3 : gLpNorm g (fun x ↦ gAdd g (f3 x) (h3 x)) (1 / 3) = 8 := by
    rw [gLpNorm_eq_gInv_gWeightedLpNorm hsurj, gWeightedLpNorm_def]
    simp only [Function.comp_apply]
    rw [hf3h3_int, hinv_app, show (1 / (1 / 3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hmink_fail : ¬ gLe g (gLpNorm g (fun x ↦ gAdd g (f3 x) (h3 x)) (1 / 3))
      (gAdd g (gLpNorm g f3 (1 / 3)) (gLpNorm g h3 (1 / 3))) := by
    rw [gLe_iff_le (Or.inr hanti) hsurj, hnorm_sum3, gAdd_def, hnorm_f3, hnorm_h3, hinv_app]
    simp only [g]
    norm_num
  exact ⟨hanti, hsurj, hI2, hpos2, hf2_gi, hh2_gi, hfh_gi, hholder_fail, hmink_fail⟩

/-- Non-degenerate intended-domain satisfiability witness for `gMinkowski_le_of_strictMono` on the
nonlinear smooth increasing generator `cubicLinearGen(x) = x^3 + x` with `p = 2` and indicator
functions `f, h : ℝ → ℝ_g` on `[0, 1]`: all hypotheses hold jointly and produce a genuine
nonlinear pseudo-Minkowski bound. -/
theorem gMinkowski_cubicLinearGen_witness :
    let g := cubicLinearGen
    let p : ℝ := 2
    let f : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ 1)
    let h : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ 1)
    gIntegrable g (fun x ↦ gAdd g (f x) (h x)) p ∧
      gLe g (gLpNorm g (fun x ↦ gAdd g (f x) (h x)) p)
        (gAdd g (gLpNorm g f p) (gLpNorm g h p)) := by
  intro g p f h
  obtain ⟨hm, hs, _, _⟩ := cubicLinearGen_props
  have hf_meas : Measurable f := measurable_const.indicator measurableSet_Icc
  have hh_meas : Measurable h := measurable_const.indicator measurableSet_Icc
  have hderiv_eq : ∀ x, deriv g x = 3 * x ^ 2 + 1 := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 3 + t) (3 * x ^ 2 + 1) x := by
      simpa [Nat.cast_ofNat] using (hasDerivAt_pow 3 x).fun_add (hasDerivAt_id x)
    exact h1.deriv
  have hint_01 : gIntegrable g f p := by
    rw [gIntegrable_def]
    have heq : (fun x ↦ |g (f x)| ^ p * deriv g x) =
        Set.indicator (Set.Icc (0 : ℝ) 1) (fun x ↦ 4 * (3 * x ^ 2 + 1)) := by
      ext x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · simp only [Set.indicator_of_mem hx, g, cubicLinearGen_def, f, hderiv_eq, p]
        norm_num
      · simp only [Set.indicator_of_notMem hx, g, cubicLinearGen_def, f, p]
        norm_num
    rw [heq]
    exact (integrable_indicator_iff measurableSet_Icc).mpr
      ((by fun_prop : Continuous fun x : ℝ ↦ 4 * (3 * x ^ 2 + 1)).continuousOn.integrableOn_Icc)
  exact gMinkowski_le_of_strictMono hm hs (by norm_num [p]) hf_meas hh_meas hint_01 hint_01

/-- Non-degenerate intended-domain satisfiability witness for `gMinkowski_ge_of_strictAnti` on
the nonlinear smooth decreasing generator `negCubicLinearGen(x) = -(x^3 + x)` with `p = 2`. -/
theorem gMinkowski_negCubicLinearGen_witness :
    let g := negCubicLinearGen
    let p : ℝ := 2
    let f : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ 1)
    Integrable (fun x ↦ |g (gAdd g (f x) (f x))| ^ p * |deriv g x|) volume ∧
      gLe g (gAdd g (gAbsWeightedLpNorm g f p) (gAbsWeightedLpNorm g f p))
        (gAbsWeightedLpNorm g (fun x ↦ gAdd g (f x) (f x)) p) := by
  intro g p f
  obtain ⟨ha, hs, _, _⟩ := negCubicLinearGen_props
  have hf_meas : Measurable f := measurable_const.indicator measurableSet_Icc
  have hderiv_eq : ∀ x, deriv g x = -(3 * x ^ 2 + 1) := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 3 + t) (3 * x ^ 2 + 1) x := by
      simpa [Nat.cast_ofNat] using (hasDerivAt_pow 3 x).fun_add (hasDerivAt_id x)
    exact h1.neg.deriv
  have hint_01 : Integrable (fun x ↦ |g (f x)| ^ p * |deriv g x|) volume := by
    have heq : (fun x ↦ |g (f x)| ^ p * |deriv g x|) =
        Set.indicator (Set.Icc (0 : ℝ) 1) (fun x ↦ 4 * (3 * x ^ 2 + 1)) := by
      ext x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · have hpos : 0 ≤ 3 * x ^ 2 + 1 := by positivity
        have hder : |deriv g x| = 3 * x ^ 2 + 1 := by
          rw [hderiv_eq x, abs_neg, abs_of_nonneg hpos]
        simp only [Set.indicator_of_mem hx, g, negCubicLinearGen_def, f, hder, p]
        norm_num
      · simp only [Set.indicator_of_notMem hx, g, negCubicLinearGen_def, f, p]
        norm_num
    rw [heq]
    exact (integrable_indicator_iff measurableSet_Icc).mpr
      ((by fun_prop : Continuous fun x : ℝ ↦ 4 * (3 * x ^ 2 + 1)).continuousOn.integrableOn_Icc)
  exact gMinkowski_ge_of_strictAnti ha hs (by norm_num [p]) hf_meas hf_meas hint_01 hint_01

end CounterexamplesAndWitnesses

end Papers.arxiv_2006_06927
