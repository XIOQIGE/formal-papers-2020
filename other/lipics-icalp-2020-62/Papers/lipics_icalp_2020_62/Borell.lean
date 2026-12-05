module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami and Sai Sandeep,
   "$\boldsymbol{d}$-To-1 Hardness of Coloring $\mathbf{3}$-Colorable Graphs with $O(1)$ Colors",
   lipics-icalp-2020-62, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.62. Original paper
   copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Foundations.Probability.Gaussian.Borell
public import CslibFrontier.Foundations.Probability.Gaussian.Quadrant
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.lipics_icalp_2020_62.GaussianOU
import CslibFrontier.Foundations.Probability.Gaussian.QuadrantDeriv
import CslibFrontier.Foundations.Probability.Gaussian.Quantile
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Foundations.Probability.Gaussian.Stein
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Generalized Two-Function Borell Isoperimetric Inequality

This module proves the one-dimensional Two-Function Borell Isoperimetric Inequality via the
Mossel–Neeman heat-flow argument along the Ornstein–Uhlenbeck semigroup, generalized to pairs of
correlated Gaussians `(X, Y) ∼ N(0, [[1, s], [s, 1]])` with `|s| ≤ ρ ≤ 1`, and tensorizes it to
finite products with coordinatewise correlations `s : ι → ℝ` satisfying `∀ i, |s i| ≤ ρ`.

## Main definitions

* `Papers.lipics_icalp_2020_62.correlatedGaussianPiVec`: product of coordinatewise
  `s i`-correlated standard Gaussian pairs on `(ι → ℝ) × (ι → ℝ)`.

## Main results

* `Papers.lipics_icalp_2020_62.integral_gaussianQuadrant_le_oneDim`: one-dimensional
  generalized Two-Function Borell inequality for `0 ≤ ρ ≤ 1` and `|s| ≤ ρ`.
* `Papers.lipics_icalp_2020_62.twoFunctionBorellInequality_fin_one`: `TwoFunctionBorellInequality`
  in dimension `Fin 1` for `0 ≤ ρ ≤ 1`.
* `Papers.lipics_icalp_2020_62.integral_gaussianQuadrant_le_of_abs_le`: tensorized generalized
  Two-Function Borell inequality for `∀ i, |s i| ≤ ρ`.
* `Papers.lipics_icalp_2020_62.gaussianQuadrant_neg_le_integral_mul`: lower bound
  `Λ_{-ρ}(E f, E g) ≤ E[f(Z) g(W)]` for measurable `f, g : (ι → ℝ) → [0, 1]` under
  coordinatewise correlations `|s i| ≤ ρ`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal ENNReal

namespace Papers.lipics_icalp_2020_62

local notation "Φ" => cdf (gaussianReal 0 1)
local notation "φ" => gaussianPDFReal 0 1

/-! ### Generalized `s`-Hessian negativity for `|s| ≤ ρ` -/

private theorem generalized_s_hessian_nonpos {ρ s α β : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hs : |s| ≤ ρ)
    (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) (u v : ℝ) :
    deriv (fun a => deriv (fun a => gaussianQuadrant ρ a β) a) α * u ^ 2 +
      2 * s * deriv (fun b => deriv (fun a => gaussianQuadrant ρ a b) α) β * u * v +
      deriv (fun b => deriv (fun b => gaussianQuadrant ρ α b) b) β * v ^ 2 ≤ 0 := by
  have hρ : |ρ| < 1 := abs_lt.mpr ⟨by linarith, hρ1⟩
  have hquad := dotProduct_mulVec_rhoHessian_gaussianQuadrant_nonpos hρ0 hρ1 hα hβ ![|u|, |v|]
  have hmixed_nonneg : 0 ≤ deriv (fun b => deriv (fun a => gaussianQuadrant ρ a b) α) β := by
    rw [(hasDerivAt_gaussianQuadrant_left_right hρ hα hβ).deriv]
    have := Real.sqrt_pos.mpr (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr hρ))
    have := gaussianPDFReal_pos 0 1 (gaussianQuantile β) one_ne_zero
    have := gaussianPDFReal_pos 0 1
      ((gaussianQuantile β - ρ * gaussianQuantile α) / √(1 - ρ ^ 2)) one_ne_zero
    positivity
  have hmixed_eq : deriv (fun a => deriv (fun b => gaussianQuadrant ρ a b) β) α =
      deriv (fun b => deriv (fun a => gaussianQuadrant ρ a b) α) β := by
    rw [(hasDerivAt_gaussianQuadrant_right_left hρ hα hβ).deriv,
      (hasDerivAt_gaussianQuadrant_left_right hρ hα hβ).deriv]
    have hcomm :=
      gaussianPDFReal_mul_gaussianPDFReal_comm hρ (gaussianQuantile α) (gaussianQuantile β)
    have h1 := (gaussianPDFReal_pos 0 1 (gaussianQuantile α) one_ne_zero).ne'
    have h2 := (gaussianPDFReal_pos 0 1 (gaussianQuantile β) one_ne_zero).ne'
    field_simp [h1, h2]
    linear_combination -hcomm / √(1 - ρ ^ 2)
  have hquad_exp : deriv (fun a => deriv (fun a => gaussianQuadrant ρ a β) a) α * |u| ^ 2 +
      2 * ρ * deriv (fun b => deriv (fun a => gaussianQuadrant ρ a b) α) β * |u| * |v| +
      deriv (fun b => deriv (fun b => gaussianQuadrant ρ α b) b) β * |v| ^ 2 ≤ 0 := by
    rw [rhoHessian_def] at hquad
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one] at hquad
    rw [hmixed_eq] at hquad
    linarith
  have hcross : s * u * v ≤ ρ * |u| * |v| := by
    calc s * u * v ≤ |s * u * v| := le_abs_self _
      _ = |s| * |u| * |v| := by rw [abs_mul, abs_mul]
      _ ≤ ρ * |u| * |v| := by gcongr
  have hmid : 2 * s * deriv (fun b => deriv (fun a => gaussianQuadrant ρ a b) α) β * u * v ≤
      2 * ρ * deriv (fun b => deriv (fun a => gaussianQuadrant ρ a b) α) β * |u| * |v| := by
    have : 2 * deriv (fun b => deriv (fun a => gaussianQuadrant ρ a b) α) β * (s * u * v) ≤
        2 * deriv (fun b => deriv (fun a => gaussianQuadrant ρ a b) α) β * (ρ * |u| * |v|) :=
      mul_le_mul_of_nonneg_left hcross (by positivity)
    linarith
  rw [sq_abs, sq_abs] at hquad_exp
  linarith

/-! ### Heat-flow monotonicity and 1D generalized Two-Function Borell -/

/-- For measurable `f, g : ℝ → [δ, 1 - δ]` (`0 < δ < 1/2`), `0 < ρ < 1`, `|s| ≤ ρ`, the flow
`σ ↦ E[Λ_ρ(U_σ f(X), U_σ g(Y))]` has nonpositive derivative on `(0, 1)`. -/
private theorem hasDerivAt_flow_nonpos {ρ s δ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hs : |s| ≤ ρ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfδ : ∀ y, f y ∈ Icc δ (1 - δ)) (hgδ : ∀ y, g y ∈ Icc δ (1 - δ))
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∃ D : ℝ, D ≤ 0 ∧ HasDerivAt
      (fun r => ∫ p, gaussianQuadrant ρ (noise1D r f p.1) (noise1D r g p.2) ∂correlatedGaussian s)
      D σ := by
  have hρ : |ρ| < 1 := abs_lt.mpr ⟨by linarith, hρ1⟩
  have hs1 : |s| ≤ 1 := hs.trans hρ1.le
  have hσ : |σ| < 1 := abs_lt.mpr ⟨by linarith, hσ1⟩
  have hf01 : ∀ y, f y ∈ Icc 0 1 := fun y => ⟨by linarith [(hfδ y).1], by linarith [(hfδ y).2]⟩
  have hg01 : ∀ y, g y ∈ Icc 0 1 := fun y => ⟨by linarith [(hgδ y).1], by linarith [(hgδ y).2]⟩
  let u (r x : ℝ) := noise1D r f x
  let v (r y : ℝ) := noise1D r g y
  let ux (r x : ℝ) := noise1DDerivX r f x
  let uxx (r x : ℝ) := noise1DDerivXX r f x
  let us (r x : ℝ) := noise1DDerivSigma r f x
  let vy (r y : ℝ) := noise1DDerivX r g y
  let vyy (r y : ℝ) := noise1DDerivXX r g y
  let vs (r y : ℝ) := noise1DDerivSigma r g y
  let Λ₁ (x y : ℝ) := deriv (fun α => gaussianQuadrant ρ α y) x
  let Λ₂ (x y : ℝ) := deriv (fun β => gaussianQuadrant ρ x β) y
  let Λ₁₁ (x y : ℝ) := deriv (fun α => deriv (fun α => gaussianQuadrant ρ α y) α) x
  let Λ₁₂ (x y : ℝ) := deriv (fun β => deriv (fun α => gaussianQuadrant ρ α β) x) y
  let Λ₂₁ (x y : ℝ) := deriv (fun α => deriv (fun β => gaussianQuadrant ρ α β) y) x
  let Λ₂₂ (x y : ℝ) := deriv (fun β => deriv (fun β => gaussianQuadrant ρ x β) β) y
  have hu_Ioo (r x : ℝ) : u r x ∈ Ioo 0 1 := by
    have h := noise1D_mem_Icc (σ := r) hf hfδ x
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hv_Ioo (r y : ℝ) : v r y ∈ Ioo 0 1 := by
    have h := noise1D_mem_Icc (σ := r) hg hgδ y
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  set a := σ / 2 with ha_def
  set b := (σ + 1) / 2 with hb_def
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by rw [hb_def]; linarith
  have hb1 : b < 1 := by rw [hb_def]; linarith
  have ha_lt_σ : a < σ := by rw [ha_def]; linarith
  have hσ_lt_b : σ < b := by rw [hb_def]; linarith
  have hvb : 0 < 1 - b ^ 2 := sub_pos.mpr (by nlinarith)
  have hΛ1_le (α β : ℝ) (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) : |Λ₁ α β| ≤ 1 := by
    rw [show Λ₁ α β = Φ ((gaussianQuantile β - ρ * gaussianQuantile α) / √(1 - ρ ^ 2)) from
      deriv_gaussianQuadrant_left hρ hα hβ, abs_of_nonneg (cdf_nonneg _ _)]
    exact cdf_le_one _ _
  have hΛ2_le (α β : ℝ) (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) : |Λ₂ α β| ≤ 1 := by
    rw [show Λ₂ α β = Φ ((gaussianQuantile α - ρ * gaussianQuantile β) / √(1 - ρ ^ 2)) from
      deriv_gaussianQuadrant_right hρ hα hβ, abs_of_nonneg (cdf_nonneg _ _)]
    exact cdf_le_one _ _
  have hmp1 : MeasurePreserving Prod.fst (correlatedGaussian s) (gaussianReal 0 1) :=
    ⟨measurable_fst, correlatedGaussian_map_fst s⟩
  have hmp2 : MeasurePreserving Prod.snd (correlatedGaussian s) (gaussianReal 0 1) :=
    ⟨measurable_snd, correlatedGaussian_map_snd hs1⟩
  have hi_abs_id : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) := by
    simpa using (integrable_eval_gaussianReal (μ := 0) (v := 1) Polynomial.X).abs
  have hi_p1 : Integrable (fun p : ℝ × ℝ => |p.1|) (correlatedGaussian s) :=
    hmp1.integrable_comp_of_integrable hi_abs_id
  have hi_p2 : Integrable (fun p : ℝ × ℝ => |p.2|) (correlatedGaussian s) :=
    hmp2.integrable_comp_of_integrable hi_abs_id
  have hbound_int : Integrable
      (fun p : ℝ × ℝ => ((|p.1| + |p.2|) / √(1 - b ^ 2) + 4 / (1 - b ^ 2)) / a)
      (correlatedGaussian s) :=
    (((hi_p1.add hi_p2).div_const _).add (integrable_const _)).div_const _
  have hu_cont (r : ℝ) (hr : |r| < 1) : Continuous (u r) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_noise1D_x hr hf hf01 x).continuousAt
  have hv_cont (r : ℝ) (hr : |r| < 1) : Continuous (v r) :=
    continuous_iff_continuousAt.mpr fun y => (hasDerivAt_noise1D_x hr hg hg01 y).continuousAt
  have hux_cont (r : ℝ) (hr : |r| < 1) : Continuous (ux r) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_noise1DDerivX_x hr hf hf01 x).continuousAt
  have hvy_cont (r : ℝ) (hr : |r| < 1) : Continuous (vy r) :=
    continuous_iff_continuousAt.mpr fun y => (hasDerivAt_noise1DDerivX_x hr hg hg01 y).continuousAt
  have hderiv_pt (p : ℝ × ℝ) (r : ℝ) (hr : r ∈ Ioo a b) :
      HasDerivAt (fun r' => gaussianQuadrant ρ (u r' p.1) (v r' p.2))
        (Λ₁ (u r p.1) (v r p.2) * us r p.1 + Λ₂ (u r p.1) (v r p.2) * vs r p.2) r := by
    have hrabs : |r| < 1 := abs_lt.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hF := hasFDerivAt_gaussianQuadrant hρ (hu_Ioo r p.1) (hv_Ioo r p.2)
    have hpair : HasDerivAt (fun r' => (u r' p.1, v r' p.2)) (us r p.1, vs r p.2) r :=
      (hasDerivAt_noise1D_sigma hrabs hf hf01 p.1).prodMk
        (hasDerivAt_noise1D_sigma hrabs hg hg01 p.2)
    have hcomp := hF.comp_hasDerivAt r hpair
    refine hcomp.congr_deriv ?_
    simp only [Λ₁, Λ₂, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [deriv_gaussianQuadrant_left hρ (hu_Ioo r p.1) (hv_Ioo r p.2),
      deriv_gaussianQuadrant_right hρ (hu_Ioo r p.1) (hv_Ioo r p.2)]
  have huxx_meas : Measurable (uxx σ) := by
    have : uxx σ = deriv (ux σ) :=
      funext fun x => (hasDerivAt_noise1DDerivX_x hσ hf hf01 x).deriv.symm
    rw [this]; exact measurable_deriv (ux σ)
  have hvyy_meas : Measurable (vyy σ) := by
    have : vyy σ = deriv (vy σ) :=
      funext fun y => (hasDerivAt_noise1DDerivX_x hσ hg hg01 y).deriv.symm
    rw [this]; exact measurable_deriv (vy σ)
  have hus_meas : Measurable (us σ) := by
    have h1 : ∀ x, us σ x = (x * ux σ x - uxx σ x) / σ := fun x => by
      rw [eq_div_iff hσ0.ne', mul_comm]; exact noise1D_heat_eq hσ hf hf01 x
    rw [funext h1]
    exact ((measurable_id.mul (hux_cont σ hσ).measurable).sub huxx_meas).div_const σ
  have hvs_meas : Measurable (vs σ) := by
    have h1 : ∀ y, vs σ y = (y * vy σ y - vyy σ y) / σ := fun y => by
      rw [eq_div_iff hσ0.ne', mul_comm]; exact noise1D_heat_eq hσ hg hg01 y
    rw [funext h1]
    exact ((measurable_id.mul (hvy_cont σ hσ).measurable).sub hvyy_meas).div_const σ
  have hQ1 : ContinuousOn (fun q : ℝ × ℝ => gaussianQuantile q.1) (Ioo 0 1 ×ˢ Ioo 0 1) :=
    continuousOn_gaussianQuantile.comp continuousOn_fst fun _ h => h.1
  have hQ2 : ContinuousOn (fun q : ℝ × ℝ => gaussianQuantile q.2) (Ioo 0 1 ×ˢ Ioo 0 1) :=
    continuousOn_gaussianQuantile.comp continuousOn_snd fun _ h => h.2
  have hΛ1_cont : ContinuousOn (fun q : ℝ × ℝ => Λ₁ q.1 q.2) (Ioo 0 1 ×ˢ Ioo 0 1) :=
    ((continuous_cdf_gaussianReal 0 one_ne_zero).comp_continuousOn
      ((hQ2.sub (continuousOn_const.mul hQ1)).div_const _)).congr
      fun q hq => deriv_gaussianQuadrant_left hρ hq.1 hq.2
  have hΛ2_cont : ContinuousOn (fun q : ℝ × ℝ => Λ₂ q.1 q.2) (Ioo 0 1 ×ˢ Ioo 0 1) :=
    ((continuous_cdf_gaussianReal 0 one_ne_zero).comp_continuousOn
      ((hQ1.sub (continuousOn_const.mul hQ2)).div_const _)).congr
      fun q hq => deriv_gaussianQuadrant_right hρ hq.1 hq.2
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Ioo a b)
    (F := fun r (p : ℝ × ℝ) => gaussianQuadrant ρ (u r p.1) (v r p.2))
    (F' := fun r (p : ℝ × ℝ) =>
      Λ₁ (u r p.1) (v r p.2) * us r p.1 + Λ₂ (u r p.1) (v r p.2) * vs r p.2)
    (Ioo_mem_nhds ha_lt_σ hσ_lt_b)
    (by
      filter_upwards [Ioo_mem_nhds ha_lt_σ hσ_lt_b] with r hr
      have hrabs : |r| < 1 := abs_lt.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
      exact (Measurable.gaussianQuadrant hρ.le ((hu_cont r hrabs).measurable.comp measurable_fst)
        ((hv_cont r hrabs).measurable.comp measurable_snd)).aestronglyMeasurable)
    (Integrable.of_bound
      (Measurable.gaussianQuadrant hρ.le ((hu_cont σ hσ).measurable.comp measurable_fst)
        ((hv_cont σ hσ).measurable.comp measurable_snd)).aestronglyMeasurable 1
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (gaussianQuadrant_nonneg _ _ _)]
        exact gaussianQuadrant_le_one _ _ _))
    (by
      have h1 : Continuous fun p : ℝ × ℝ => Λ₁ (u σ p.1) (v σ p.2) :=
        hΛ1_cont.comp_continuous ((hu_cont σ hσ).prodMap (hv_cont σ hσ))
          fun p => ⟨hu_Ioo σ p.1, hv_Ioo σ p.2⟩
      have h2 : Continuous fun p : ℝ × ℝ => Λ₂ (u σ p.1) (v σ p.2) :=
        hΛ2_cont.comp_continuous ((hu_cont σ hσ).prodMap (hv_cont σ hσ))
          fun p => ⟨hu_Ioo σ p.1, hv_Ioo σ p.2⟩
      exact (h1.aestronglyMeasurable.mul (hus_meas.comp measurable_fst).aestronglyMeasurable).add
        (h2.aestronglyMeasurable.mul (hvs_meas.comp measurable_snd).aestronglyMeasurable))
    (ae_of_all _ fun p r hr => by
      have hr0 : 0 < r := ha0.trans hr.1
      have hr1 : r < 1 := hr.2.trans hb1
      have h1 := abs_noise1DDerivSigma_le hr0 hr1 hf hf01 p.1
      have h2 := abs_noise1DDerivSigma_le hr0 hr1 hg hg01 p.2
      have hvr : 1 - b ^ 2 ≤ 1 - r ^ 2 := by nlinarith [hr.2, hr0]
      have hsq : √(1 - b ^ 2) ≤ √(1 - r ^ 2) := Real.sqrt_le_sqrt hvr
      have hb1' : |us r p.1| ≤ (|p.1| / √(1 - b ^ 2) + 2 / (1 - b ^ 2)) / a := by
        refine h1.trans (div_le_div₀ (by positivity) ?_ ha0 hr.1.le)
        exact add_le_add (div_le_div_of_nonneg_left (abs_nonneg p.1) (Real.sqrt_pos.mpr hvb) hsq)
          (div_le_div_of_nonneg_left (by norm_num) hvb hvr)
      have hb2' : |vs r p.2| ≤ (|p.2| / √(1 - b ^ 2) + 2 / (1 - b ^ 2)) / a := by
        refine h2.trans (div_le_div₀ (by positivity) ?_ ha0 hr.1.le)
        exact add_le_add (div_le_div_of_nonneg_left (abs_nonneg p.2) (Real.sqrt_pos.mpr hvb) hsq)
          (div_le_div_of_nonneg_left (by norm_num) hvb hvr)
      rw [Real.norm_eq_abs]
      calc |Λ₁ (u r p.1) (v r p.2) * us r p.1 + Λ₂ (u r p.1) (v r p.2) * vs r p.2|
          ≤ |Λ₁ (u r p.1) (v r p.2) * us r p.1| + |Λ₂ (u r p.1) (v r p.2) * vs r p.2| :=
            abs_add_le _ _
        _ = |Λ₁ (u r p.1) (v r p.2)| * |us r p.1| + |Λ₂ (u r p.1) (v r p.2)| * |vs r p.2| := by
            rw [abs_mul, abs_mul]
        _ ≤ 1 * |us r p.1| + 1 * |vs r p.2| := add_le_add
            (mul_le_mul_of_nonneg_right (hΛ1_le _ _ (hu_Ioo r p.1) (hv_Ioo r p.2)) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (hΛ2_le _ _ (hu_Ioo r p.1) (hv_Ioo r p.2)) (abs_nonneg _))
        _ ≤ ((|p.1| / √(1 - b ^ 2) + 2 / (1 - b ^ 2)) / a) +
              ((|p.2| / √(1 - b ^ 2) + 2 / (1 - b ^ 2)) / a) := by linarith
        _ = ((|p.1| + |p.2|) / √(1 - b ^ 2) + 4 / (1 - b ^ 2)) / a := by ring)
    hbound_int
    (ae_of_all _ fun p r hr => hderiv_pt p r hr)
  refine ⟨∫ p, (Λ₁ (u σ p.1) (v σ p.2) * us σ p.1 + Λ₂ (u σ p.1) (v σ p.2) * vs σ p.2)
      ∂correlatedGaussian s, ?_, hdiff.2⟩
  suffices hmul : σ * ∫ p, (Λ₁ (u σ p.1) (v σ p.2) * us σ p.1 + Λ₂ (u σ p.1) (v σ p.2) * vs σ p.2)
      ∂correlatedGaussian s ≤ 0 by
    exact nonpos_of_mul_nonpos_right hmul hσ0
  have hcomp_Icc : IsCompact (Icc δ (1 - δ) ×ˢ Icc δ (1 - δ)) := isCompact_Icc.prod isCompact_Icc
  have hsub_Ioo : Icc δ (1 - δ) ×ˢ Icc δ (1 - δ) ⊆ Ioo 0 1 ×ˢ Ioo 0 1 := fun q hq =>
    ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
  have hcont_bdd (H : ℝ × ℝ → ℝ) (hH : ContinuousOn H (Ioo 0 1 ×ˢ Ioo 0 1)) :
      ∃ M : ℝ, ∀ p : ℝ × ℝ, |H (u σ p.1, v σ p.2)| ≤ M := by
    have hne : (Icc δ (1 - δ) ×ˢ Icc δ (1 - δ)).Nonempty :=
      ⟨(δ, δ), ⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
    obtain ⟨q₀, _, hq₀⟩ := hcomp_Icc.exists_isMaxOn hne ((hH.mono hsub_Ioo).norm)
    refine ⟨‖H q₀‖, fun p => ?_⟩
    exact hq₀ ⟨noise1D_mem_Icc hf hfδ p.1, noise1D_mem_Icc hg hgδ p.2⟩
  have hφQ1 : ContinuousOn (fun q : ℝ × ℝ => φ (gaussianQuantile q.1)) (Ioo 0 1 ×ˢ Ioo 0 1) :=
    (continuous_gaussianPDFReal 0 1).comp_continuousOn hQ1
  have hφQ2 : ContinuousOn (fun q : ℝ × ℝ => φ (gaussianQuantile q.2)) (Ioo 0 1 ×ˢ Ioo 0 1) :=
    (continuous_gaussianPDFReal 0 1).comp_continuousOn hQ2
  have hφ12 : ContinuousOn (fun q : ℝ × ℝ =>
      φ ((gaussianQuantile q.2 - ρ * gaussianQuantile q.1) / √(1 - ρ ^ 2)))
      (Ioo 0 1 ×ˢ Ioo 0 1) :=
    (continuous_gaussianPDFReal 0 1).comp_continuousOn
      ((hQ2.sub (continuousOn_const.mul hQ1)).div_const _)
  have hφ21 : ContinuousOn (fun q : ℝ × ℝ =>
      φ ((gaussianQuantile q.1 - ρ * gaussianQuantile q.2) / √(1 - ρ ^ 2)))
      (Ioo 0 1 ×ˢ Ioo 0 1) :=
    (continuous_gaussianPDFReal 0 1).comp_continuousOn
      ((hQ1.sub (continuousOn_const.mul hQ2)).div_const _)
  have hΛ11_cont : ContinuousOn (fun q : ℝ × ℝ => Λ₁₁ q.1 q.2) (Ioo 0 1 ×ˢ Ioo 0 1) :=
    ((continuousOn_const.mul (hφQ1.inv₀ fun _ _ =>
      (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne')).mul hφ12).congr
      fun q hq => (hasDerivAt_gaussianQuadrant_left_left hρ hq.1 hq.2).deriv
  have hΛ12_cont : ContinuousOn (fun q : ℝ × ℝ => Λ₁₂ q.1 q.2) (Ioo 0 1 ×ˢ Ioo 0 1) :=
    ((continuousOn_const.mul (hφQ2.inv₀ fun _ _ =>
      (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne')).mul hφ12).congr
      fun q hq => (hasDerivAt_gaussianQuadrant_left_right hρ hq.1 hq.2).deriv
  have hΛ21_cont : ContinuousOn (fun q : ℝ × ℝ => Λ₂₁ q.1 q.2) (Ioo 0 1 ×ˢ Ioo 0 1) :=
    ((continuousOn_const.mul (hφQ1.inv₀ fun _ _ =>
      (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne')).mul hφ21).congr
      fun q hq => (hasDerivAt_gaussianQuadrant_right_left hρ hq.1 hq.2).deriv
  have hΛ22_cont : ContinuousOn (fun q : ℝ × ℝ => Λ₂₂ q.1 q.2) (Ioo 0 1 ×ˢ Ioo 0 1) :=
    ((continuousOn_const.mul (hφQ2.inv₀ fun _ _ =>
      (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne')).mul hφ21).congr
      fun q hq => (hasDerivAt_gaussianQuadrant_right_right hρ hq.1 hq.2).deriv
  obtain ⟨M11, hM11⟩ := hcont_bdd (fun q => Λ₁₁ q.1 q.2) hΛ11_cont
  obtain ⟨M12, hM12⟩ := hcont_bdd (fun q => Λ₁₂ q.1 q.2) hΛ12_cont
  obtain ⟨M21, hM21⟩ := hcont_bdd (fun q => Λ₂₁ q.1 q.2) hΛ21_cont
  obtain ⟨M22, hM22⟩ := hcont_bdd (fun q => Λ₂₂ q.1 q.2) hΛ22_cont
  let F : ℝ × ℝ → ℝ := fun p => Λ₁ (u σ p.1) (v σ p.2) * ux σ p.1
  let F₁ : ℝ × ℝ → ℝ := fun p =>
    Λ₁₁ (u σ p.1) (v σ p.2) * ux σ p.1 ^ 2 + Λ₁ (u σ p.1) (v σ p.2) * uxx σ p.1
  let F₂ : ℝ × ℝ → ℝ := fun p => Λ₁₂ (u σ p.1) (v σ p.2) * ux σ p.1 * vy σ p.2
  let G : ℝ × ℝ → ℝ := fun p => Λ₂ (u σ p.1) (v σ p.2) * vy σ p.2
  let G₁ : ℝ × ℝ → ℝ := fun p => Λ₂₁ (u σ p.1) (v σ p.2) * ux σ p.1 * vy σ p.2
  let G₂ : ℝ × ℝ → ℝ := fun p =>
    Λ₂₂ (u σ p.1) (v σ p.2) * vy σ p.2 ^ 2 + Λ₂ (u σ p.1) (v σ p.2) * vyy σ p.2
  have hF_deriv : ∀ p, HasFDerivAt F
      (F₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + F₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    intro p
    have hL : HasFDerivAt (fun q : ℝ × ℝ => Λ₁ q.1 q.2)
        (Λ₁₁ (u σ p.1) (v σ p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          Λ₁₂ (u σ p.1) (v σ p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u σ p.1, v σ p.2) := by
      have h := hasFDerivAt_deriv_gaussianQuadrant_left hρ (hu_Ioo σ p.1) (hv_Ioo σ p.2)
      rwa [← (hasDerivAt_gaussianQuadrant_left_left hρ (hu_Ioo σ p.1) (hv_Ioo σ p.2)).deriv,
        ← (hasDerivAt_gaussianQuadrant_left_right hρ (hu_Ioo σ p.1) (hv_Ioo σ p.2)).deriv] at h
    have hp_map : HasFDerivAt (fun q : ℝ × ℝ => (u σ q.1, v σ q.2))
        ((ux σ p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (vy σ p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      ((hasDerivAt_noise1D_x hσ hf hf01 p.1).comp_hasFDerivAt p
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).prodMk
        ((hasDerivAt_noise1D_x hσ hg hg01 p.2).comp_hasFDerivAt p
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
    have hΛ1p := hL.comp p hp_map
    have huxp := (hasDerivAt_noise1DDerivX_x hσ hf hf01 p.1).comp_hasFDerivAt p
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hprod := hΛ1p.mul huxp
    have hlin : (Λ₁ (u σ p.1) (v σ p.2) • (uxx σ p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          ux σ p.1 • ((Λ₁₁ (u σ p.1) (v σ p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            Λ₁₂ (u σ p.1) (v σ p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            ((ux σ p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
              (vy σ p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)))) =
        F₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + F₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      ext <;> simp [F₁, F₂] <;> ring
    exact hlin ▸ hprod
  have hG_deriv : ∀ p, HasFDerivAt G
      (G₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + G₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    intro p
    have hL : HasFDerivAt (fun q : ℝ × ℝ => Λ₂ q.1 q.2)
        (Λ₂₁ (u σ p.1) (v σ p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          Λ₂₂ (u σ p.1) (v σ p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u σ p.1, v σ p.2) := by
      have h := hasFDerivAt_deriv_gaussianQuadrant_right hρ (hu_Ioo σ p.1) (hv_Ioo σ p.2)
      rwa [← (hasDerivAt_gaussianQuadrant_right_left hρ (hu_Ioo σ p.1) (hv_Ioo σ p.2)).deriv,
        ← (hasDerivAt_gaussianQuadrant_right_right hρ (hu_Ioo σ p.1) (hv_Ioo σ p.2)).deriv] at h
    have hp_map : HasFDerivAt (fun q : ℝ × ℝ => (u σ q.1, v σ q.2))
        ((ux σ p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (vy σ p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      ((hasDerivAt_noise1D_x hσ hf hf01 p.1).comp_hasFDerivAt p
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).prodMk
        ((hasDerivAt_noise1D_x hσ hg hg01 p.2).comp_hasFDerivAt p
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
    have hΛ2p := hL.comp p hp_map
    have hvyp := (hasDerivAt_noise1DDerivX_x hσ hg hg01 p.2).comp_hasFDerivAt p
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hprod := hΛ2p.mul hvyp
    have hlin : (Λ₂ (u σ p.1) (v σ p.2) • (vyy σ p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) +
          vy σ p.2 • ((Λ₂₁ (u σ p.1) (v σ p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            Λ₂₂ (u σ p.1) (v σ p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            ((ux σ p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
              (vy σ p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)))) =
        G₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + G₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      ext <;> simp [G₁, G₂] <;> ring
    exact hlin ▸ hprod
  have hΛ1p_cont : Continuous fun p : ℝ × ℝ => Λ₁ (u σ p.1) (v σ p.2) :=
    hΛ1_cont.comp_continuous ((hu_cont σ hσ).prodMap (hv_cont σ hσ))
      fun p => ⟨hu_Ioo σ p.1, hv_Ioo σ p.2⟩
  have hΛ2p_cont : Continuous fun p : ℝ × ℝ => Λ₂ (u σ p.1) (v σ p.2) :=
    hΛ2_cont.comp_continuous ((hu_cont σ hσ).prodMap (hv_cont σ hσ))
      fun p => ⟨hu_Ioo σ p.1, hv_Ioo σ p.2⟩
  have hΛ11p_cont : Continuous fun p : ℝ × ℝ => Λ₁₁ (u σ p.1) (v σ p.2) :=
    hΛ11_cont.comp_continuous ((hu_cont σ hσ).prodMap (hv_cont σ hσ))
      fun p => ⟨hu_Ioo σ p.1, hv_Ioo σ p.2⟩
  have hΛ12p_cont : Continuous fun p : ℝ × ℝ => Λ₁₂ (u σ p.1) (v σ p.2) :=
    hΛ12_cont.comp_continuous ((hu_cont σ hσ).prodMap (hv_cont σ hσ))
      fun p => ⟨hu_Ioo σ p.1, hv_Ioo σ p.2⟩
  have hΛ21p_cont : Continuous fun p : ℝ × ℝ => Λ₂₁ (u σ p.1) (v σ p.2) :=
    hΛ21_cont.comp_continuous ((hu_cont σ hσ).prodMap (hv_cont σ hσ))
      fun p => ⟨hu_Ioo σ p.1, hv_Ioo σ p.2⟩
  have hΛ22p_cont : Continuous fun p : ℝ × ℝ => Λ₂₂ (u σ p.1) (v σ p.2) :=
    hΛ22_cont.comp_continuous ((hu_cont σ hσ).prodMap (hv_cont σ hσ))
      fun p => ⟨hu_Ioo σ p.1, hv_Ioo σ p.2⟩
  set Bx := 1 / √(1 - σ ^ 2)
  set Bxx := 2 / (1 - σ ^ 2)
  have hBx0 : 0 ≤ Bx := by positivity
  have hFi : Integrable F (correlatedGaussian s) :=
    Integrable.of_bound (hΛ1p_cont.mul ((hux_cont σ hσ).comp continuous_fst)).aestronglyMeasurable
      Bx (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hΛ1_le _ _ (hu_Ioo σ p.1) (hv_Ioo σ p.2))
          (abs_noise1DDerivX_le hσ hf hf01 p.1) (abs_nonneg _) zero_le_one).trans (by simp [Bx]))
  have hxFi : Integrable (fun p => p.1 * F p) (correlatedGaussian s) :=
    (hi_p1.const_mul Bx).mono' (measurable_fst.aestronglyMeasurable.mul hFi.1)
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_mul, mul_comm Bx]
        have hFb : |F p| ≤ Bx := by
          rw [abs_mul]
          exact (mul_le_mul (hΛ1_le _ _ (hu_Ioo σ p.1) (hv_Ioo σ p.2))
            (abs_noise1DDerivX_le hσ hf hf01 p.1) (abs_nonneg _) zero_le_one).trans (by simp [Bx])
        exact mul_le_mul_of_nonneg_left hFb (abs_nonneg p.1))
  have hF1i : Integrable F₁ (correlatedGaussian s) :=
    Integrable.of_bound
      ((hΛ11p_cont.aestronglyMeasurable.mul
          (((hux_cont σ hσ).pow 2).comp continuous_fst).aestronglyMeasurable).add
        (hΛ1p_cont.aestronglyMeasurable.mul (huxx_meas.comp measurable_fst).aestronglyMeasurable))
      (M11 * Bx ^ 2 + Bxx) (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs]
        have h1 : |Λ₁₁ (u σ p.1) (v σ p.2) * ux σ p.1 ^ 2| ≤ M11 * Bx ^ 2 := by
          rw [abs_mul, abs_pow]
          exact mul_le_mul (hM11 p)
            (sq_le_sq' (by linarith [abs_nonneg (ux σ p.1)]) (abs_noise1DDerivX_le hσ hf hf01 p.1))
            (sq_nonneg _) ((abs_nonneg _).trans (hM11 p))
        have h2 : |Λ₁ (u σ p.1) (v σ p.2) * uxx σ p.1| ≤ Bxx := by
          rw [abs_mul]
          exact (mul_le_mul (hΛ1_le _ _ (hu_Ioo σ p.1) (hv_Ioo σ p.2))
            (abs_noise1DDerivXX_le hσ hf hf01 p.1) (abs_nonneg _) zero_le_one).trans
            (by simp [Bxx])
        exact (abs_add_le _ _).trans (add_le_add h1 h2))
  have hF2i : Integrable F₂ (correlatedGaussian s) :=
    Integrable.of_bound
      ((hΛ12p_cont.mul ((hux_cont σ hσ).comp continuous_fst)).mul
        ((hvy_cont σ hσ).comp continuous_snd)).aestronglyMeasurable
      (M12 * Bx * Bx) (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul
          (mul_le_mul (hM12 p) (abs_noise1DDerivX_le hσ hf hf01 p.1) (abs_nonneg _)
            ((abs_nonneg _).trans (hM12 p)))
          (abs_noise1DDerivX_le hσ hg hg01 p.2) (abs_nonneg _)
          (mul_nonneg ((abs_nonneg _).trans (hM12 p)) hBx0))
  have hGi : Integrable G (correlatedGaussian s) :=
    Integrable.of_bound (hΛ2p_cont.mul ((hvy_cont σ hσ).comp continuous_snd)).aestronglyMeasurable
      Bx (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hΛ2_le _ _ (hu_Ioo σ p.1) (hv_Ioo σ p.2))
          (abs_noise1DDerivX_le hσ hg hg01 p.2) (abs_nonneg _) zero_le_one).trans (by simp [Bx]))
  have hyGi : Integrable (fun p => p.2 * G p) (correlatedGaussian s) :=
    (hi_p2.const_mul Bx).mono' (measurable_snd.aestronglyMeasurable.mul hGi.1)
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_mul, mul_comm Bx]
        have hGb : |G p| ≤ Bx := by
          rw [abs_mul]
          exact (mul_le_mul (hΛ2_le _ _ (hu_Ioo σ p.1) (hv_Ioo σ p.2))
            (abs_noise1DDerivX_le hσ hg hg01 p.2) (abs_nonneg _) zero_le_one).trans (by simp [Bx])
        exact mul_le_mul_of_nonneg_left hGb (abs_nonneg p.2))
  have hG1i : Integrable G₁ (correlatedGaussian s) :=
    Integrable.of_bound
      ((hΛ21p_cont.mul ((hux_cont σ hσ).comp continuous_fst)).mul
        ((hvy_cont σ hσ).comp continuous_snd)).aestronglyMeasurable
      (M21 * Bx * Bx) (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul
          (mul_le_mul (hM21 p) (abs_noise1DDerivX_le hσ hf hf01 p.1) (abs_nonneg _)
            ((abs_nonneg _).trans (hM21 p)))
          (abs_noise1DDerivX_le hσ hg hg01 p.2) (abs_nonneg _)
          (mul_nonneg ((abs_nonneg _).trans (hM21 p)) hBx0))
  have hG2i : Integrable G₂ (correlatedGaussian s) :=
    Integrable.of_bound
      ((hΛ22p_cont.aestronglyMeasurable.mul
          (((hvy_cont σ hσ).pow 2).comp continuous_snd).aestronglyMeasurable).add
        (hΛ2p_cont.aestronglyMeasurable.mul (hvyy_meas.comp measurable_snd).aestronglyMeasurable))
      (M22 * Bx ^ 2 + Bxx) (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs]
        have h1 : |Λ₂₂ (u σ p.1) (v σ p.2) * vy σ p.2 ^ 2| ≤ M22 * Bx ^ 2 := by
          rw [abs_mul, abs_pow]
          exact mul_le_mul (hM22 p)
            (sq_le_sq' (by linarith [abs_nonneg (vy σ p.2)]) (abs_noise1DDerivX_le hσ hg hg01 p.2))
            (sq_nonneg _) ((abs_nonneg _).trans (hM22 p))
        have h2 : |Λ₂ (u σ p.1) (v σ p.2) * vyy σ p.2| ≤ Bxx := by
          rw [abs_mul]
          exact (mul_le_mul (hΛ2_le _ _ (hu_Ioo σ p.1) (hv_Ioo σ p.2))
            (abs_noise1DDerivXX_le hσ hg hg01 p.2) (abs_nonneg _) zero_le_one).trans
            (by simp [Bxx])
        exact (abs_add_le _ _).trans (add_le_add h1 h2))
  have hL1uxx_i : Integrable (fun p => Λ₁ (u σ p.1) (v σ p.2) * uxx σ p.1)
      (correlatedGaussian s) :=
    Integrable.of_bound
      (hΛ1p_cont.aestronglyMeasurable.mul (huxx_meas.comp measurable_fst).aestronglyMeasurable) Bxx
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hΛ1_le _ _ (hu_Ioo σ p.1) (hv_Ioo σ p.2))
          (abs_noise1DDerivXX_le hσ hf hf01 p.1) (abs_nonneg _) zero_le_one).trans (by simp [Bxx]))
  have hL2vyy_i : Integrable (fun p => Λ₂ (u σ p.1) (v σ p.2) * vyy σ p.2)
      (correlatedGaussian s) :=
    Integrable.of_bound
      (hΛ2p_cont.aestronglyMeasurable.mul (hvyy_meas.comp measurable_snd).aestronglyMeasurable) Bxx
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hΛ2_le _ _ (hu_Ioo σ p.1) (hv_Ioo σ p.2))
          (abs_noise1DDerivXX_le hσ hg hg01 p.2) (abs_nonneg _) zero_le_one).trans (by simp [Bxx]))
  have hstein1 := correlatedGaussian_bivariate_stein_fst hF_deriv hFi hxFi hF1i hF2i
  have hstein2 := correlatedGaussian_bivariate_stein_snd hs1 hG_deriv hGi hyGi hG1i hG2i
  have hrew : σ * ∫ p, (Λ₁ (u σ p.1) (v σ p.2) * us σ p.1 + Λ₂ (u σ p.1) (v σ p.2) * vs σ p.2)
      ∂correlatedGaussian s =
      ∫ p, (Λ₁₁ (u σ p.1) (v σ p.2) * ux σ p.1 ^ 2 +
        2 * s * Λ₁₂ (u σ p.1) (v σ p.2) * ux σ p.1 * vy σ p.2 +
        Λ₂₂ (u σ p.1) (v σ p.2) * vy σ p.2 ^ 2) ∂correlatedGaussian s := by
    rw [← integral_const_mul]
    have hsub1 : Integrable (fun p : ℝ × ℝ => p.1 * F p - Λ₁ (u σ p.1) (v σ p.2) * uxx σ p.1)
        (correlatedGaussian s) := hxFi.sub hL1uxx_i
    have hsub2 : Integrable (fun p : ℝ × ℝ => p.2 * G p - Λ₂ (u σ p.1) (v σ p.2) * vyy σ p.2)
        (correlatedGaussian s) := hyGi.sub hL2vyy_i
    have hsplit : ∫ p, σ * (Λ₁ (u σ p.1) (v σ p.2) * us σ p.1 +
        Λ₂ (u σ p.1) (v σ p.2) * vs σ p.2) ∂correlatedGaussian s =
        (∫ p, p.1 * F p ∂correlatedGaussian s) -
          (∫ p, Λ₁ (u σ p.1) (v σ p.2) * uxx σ p.1 ∂correlatedGaussian s) +
        ((∫ p, p.2 * G p ∂correlatedGaussian s) -
          (∫ p, Λ₂ (u σ p.1) (v σ p.2) * vyy σ p.2 ∂correlatedGaussian s)) := by
      rw [← integral_sub hxFi hL1uxx_i, ← integral_sub hyGi hL2vyy_i, ← integral_add hsub1 hsub2]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      have hp1 := noise1D_heat_eq hσ hf hf01 p.1
      have hp2 := noise1D_heat_eq hσ hg hg01 p.2
      simp only [F, G, us, vs, ux, uxx, vy, vyy]
      linear_combination Λ₁ (u σ p.1) (v σ p.2) * hp1 + Λ₂ (u σ p.1) (v σ p.2) * hp2
    have hF12 : Integrable (fun p : ℝ × ℝ => F₁ p + s * F₂ p) (correlatedGaussian s) :=
      hF1i.add (hF2i.const_mul s)
    have hG12 : Integrable (fun p : ℝ × ℝ => s * G₁ p + G₂ p) (correlatedGaussian s) :=
      (hG1i.const_mul s).add hG2i
    have hsub1' : Integrable
        (fun p : ℝ × ℝ => (F₁ p + s * F₂ p) - Λ₁ (u σ p.1) (v σ p.2) * uxx σ p.1)
        (correlatedGaussian s) := hF12.sub hL1uxx_i
    have hsub2' : Integrable
        (fun p : ℝ × ℝ => (s * G₁ p + G₂ p) - Λ₂ (u σ p.1) (v σ p.2) * vyy σ p.2)
        (correlatedGaussian s) := hG12.sub hL2vyy_i
    rw [hsplit, hstein1, hstein2, ← integral_sub hF12 hL1uxx_i, ← integral_sub hG12 hL2vyy_i,
      ← integral_add hsub1' hsub2']
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have hmixed : Λ₂₁ (u σ p.1) (v σ p.2) = Λ₁₂ (u σ p.1) (v σ p.2) := by
      simp only [Λ₂₁, Λ₁₂]
      rw [(hasDerivAt_gaussianQuadrant_right_left hρ (hu_Ioo σ p.1) (hv_Ioo σ p.2)).deriv,
        (hasDerivAt_gaussianQuadrant_left_right hρ (hu_Ioo σ p.1) (hv_Ioo σ p.2)).deriv]
      have hcomm := gaussianPDFReal_mul_gaussianPDFReal_comm hρ
        (gaussianQuantile (u σ p.1)) (gaussianQuantile (v σ p.2))
      have h1 := (gaussianPDFReal_pos 0 1 (gaussianQuantile (u σ p.1)) one_ne_zero).ne'
      have h2 := (gaussianPDFReal_pos 0 1 (gaussianQuantile (v σ p.2)) one_ne_zero).ne'
      field_simp [h1, h2]
      linear_combination -hcomm / √(1 - ρ ^ 2)
    simp only [F₁, F₂, G₁, G₂, hmixed]
    ring
  rw [hrew]
  exact integral_nonpos fun p =>
    generalized_s_hessian_nonpos hρ0 hρ1 hs (hu_Ioo σ p.1) (hv_Ioo σ p.2) (ux σ p.1) (vy σ p.2)

/-- **One-dimensional generalized Two-Function Borell Inequality**: for `0 ≤ ρ ≤ 1`, `|s| ≤ ρ`,
and measurable `f, g : ℝ → [0, 1]`,
`E_{(X,Y) ∼ G(s)}[Λ_ρ(f(X), g(Y))] ≤ Λ_ρ(E[f], E[g])`. -/
theorem integral_gaussianQuadrant_le_oneDim {ρ s : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hs : |s| ≤ ρ)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf01 : ∀ x, f x ∈ Icc 0 1) (hg01 : ∀ y, g y ∈ Icc 0 1) :
    ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussian s ≤
      gaussianQuadrant ρ (∫ x, f x ∂gaussianReal 0 1) (∫ y, g y ∂gaussianReal 0 1) := by
  have hs1 : |s| ≤ 1 := hs.trans hρ1
  have hρabs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, hρ1⟩
  have hfi : Integrable f (gaussianReal 0 1) :=
    Integrable.of_bound hf.aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hf01 x).1]; exact (hf01 x).2)
  have hgi : Integrable g (gaussianReal 0 1) :=
    Integrable.of_bound hg.aestronglyMeasurable 1
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hg01 y).1]; exact (hg01 y).2)
  have hEf : ∫ x, f x ∂gaussianReal 0 1 ∈ Icc 0 1 := by
    refine ⟨integral_nonneg fun x => (hf01 x).1, ?_⟩
    calc ∫ x, f x ∂gaussianReal 0 1 ≤ ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 :=
          integral_mono hfi (integrable_const 1) fun x => (hf01 x).2
      _ = 1 := by simp
  have hEg : ∫ y, g y ∂gaussianReal 0 1 ∈ Icc 0 1 := by
    refine ⟨integral_nonneg fun y => (hg01 y).1, ?_⟩
    calc ∫ y, g y ∂gaussianReal 0 1 ≤ ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 :=
          integral_mono hgi (integrable_const 1) fun y => (hg01 y).2
      _ = 1 := by simp
  rcases eq_or_lt_of_le hρ0 with rfl | hρpos
  · have hs0 : s = 0 := abs_nonpos_iff.mp hs
    subst hs0
    rw [correlatedGaussian_zero, gaussianQuadrant_zero hEf.1 hEf.2 hEg.1 hEg.2]
    have hcongr : ∫ p, gaussianQuadrant 0 (f p.1) (g p.2)
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) =
        ∫ p, f p.1 * g p.2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) :=
      integral_congr_ae (ae_of_all _ fun p =>
        gaussianQuadrant_zero (hf01 p.1).1 (hf01 p.1).2 (hg01 p.2).1 (hg01 p.2).2)
    rw [hcongr, integral_prod_mul]
  rcases eq_or_lt_of_le hρ1 with rfl | hρlt1
  · rw [gaussianQuadrant_one hEf.1 hEf.2 hEg.1]
    have hmp1 : MeasurePreserving Prod.fst (correlatedGaussian s) (gaussianReal 0 1) :=
      ⟨measurable_fst, correlatedGaussian_map_fst s⟩
    have hmp2 : MeasurePreserving Prod.snd (correlatedGaussian s) (gaussianReal 0 1) :=
      ⟨measurable_snd, correlatedGaussian_map_snd hs1⟩
    have hcongr : ∫ p, gaussianQuadrant 1 (f p.1) (g p.2) ∂correlatedGaussian s =
        ∫ p, min (f p.1) (g p.2) ∂correlatedGaussian s :=
      integral_congr_ae (ae_of_all _ fun p =>
        gaussianQuadrant_one (hf01 p.1).1 (hf01 p.1).2 (hg01 p.2).1)
    rw [hcongr]
    have hmin_i : Integrable (fun p : ℝ × ℝ => min (f p.1) (g p.2)) (correlatedGaussian s) :=
      Integrable.of_bound
        ((hf.comp measurable_fst).min (hg.comp measurable_snd)).aestronglyMeasurable 1
        (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hf01 p.1).1 (hg01 p.2).1)]
          exact (min_le_left _ _).trans (hf01 p.1).2)
    refine le_min ?_ ?_
    · calc ∫ p, min (f p.1) (g p.2) ∂correlatedGaussian s
          ≤ ∫ p, f p.1 ∂correlatedGaussian s :=
            integral_mono hmin_i (hmp1.integrable_comp_of_integrable hfi) fun p => min_le_left _ _
        _ = ∫ x, f x ∂gaussianReal 0 1 := by
            rw [← integral_map hmp1.measurable.aemeasurable
              (hmp1.map_eq.symm ▸ hfi.1), hmp1.map_eq]
    · calc ∫ p, min (f p.1) (g p.2) ∂correlatedGaussian s
          ≤ ∫ p, g p.2 ∂correlatedGaussian s :=
            integral_mono hmin_i (hmp2.integrable_comp_of_integrable hgi) fun p => min_le_right _ _
        _ = ∫ y, g y ∂gaussianReal 0 1 := by
            rw [← integral_map hmp2.measurable.aemeasurable
              (hmp2.map_eq.symm ▸ hgi.1), hmp2.map_eq]
  have hstrict : ∀ {δ : ℝ}, 0 < δ → δ < 1 / 2 →
      ∀ {f' g' : ℝ → ℝ}, Measurable f' → Measurable g' →
      (∀ x, f' x ∈ Icc δ (1 - δ)) → (∀ y, g' y ∈ Icc δ (1 - δ)) →
      ∫ p, gaussianQuadrant ρ (f' p.1) (g' p.2) ∂correlatedGaussian s ≤
        gaussianQuadrant ρ (∫ x, f' x ∂gaussianReal 0 1) (∫ y, g' y ∂gaussianReal 0 1) := by
    intro δ hδ0 hδ1 f' g' hf' hg' hf'δ hg'δ
    have hf'01 : ∀ x, f' x ∈ Icc 0 1 := fun x =>
      ⟨by linarith [(hf'δ x).1], by linarith [(hf'δ x).2]⟩
    have hg'01 : ∀ y, g' y ∈ Icc 0 1 := fun y =>
      ⟨by linarith [(hg'δ y).1], by linarith [(hg'δ y).2]⟩
    let Φ_flow (r : ℝ) : ℝ :=
      ∫ p, gaussianQuadrant ρ (noise1D r f' p.1) (noise1D r g' p.2) ∂correlatedGaussian s
    have hanti : AntitoneOn Φ_flow (Ioo 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 1) ?_ ?_ ?_
      · exact continuousOn_iff_continuous_domRestrict.mpr <|
          continuous_iff_continuousAt.mpr fun ⟨r, hr⟩ =>
            ((hasDerivAt_flow_nonpos hρpos hρlt1 hs hδ0 hδ1 hf' hg' hf'δ hg'δ
              hr.1 hr.2).choose_spec.2.continuousAt.comp continuousAt_subtype_val)
      · intro r hr
        rw [interior_Ioo] at hr
        exact (hasDerivAt_flow_nonpos hρpos hρlt1 hs hδ0 hδ1 hf' hg' hf'δ hg'δ hr.1 hr.2
          |>.choose_spec.2).differentiableAt.differentiableWithinAt
      · intro r hr
        rw [interior_Ioo] at hr
        obtain ⟨D, hDle, hD⟩ :=
          hasDerivAt_flow_nonpos hρpos hρlt1 hs hδ0 hδ1 hf' hg' hf'δ hg'δ hr.1 hr.2
        rwa [hD.deriv]
    have hlim0 : Tendsto Φ_flow (𝓝[>] 0)
        (𝓝 (gaussianQuadrant ρ (∫ x, f' x ∂gaussianReal 0 1) (∫ y, g' y ∂gaussianReal 0 1))) := by
      have hconst : gaussianQuadrant ρ (∫ x, f' x ∂gaussianReal 0 1)
          (∫ y, g' y ∂gaussianReal 0 1) =
          ∫ _ : ℝ × ℝ, gaussianQuadrant ρ (∫ x, f' x ∂gaussianReal 0 1)
            (∫ y, g' y ∂gaussianReal 0 1) ∂correlatedGaussian s := by simp
      rw [hconst]
      refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ => (1 : ℝ)) ?_ ?_
        (integrable_const 1) ?_
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with r hr
        have hrabs : |r| < 1 := abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩
        have h1 : Continuous (noise1D r f') := continuous_iff_continuousAt.mpr fun x =>
          (hasDerivAt_noise1D_x hrabs hf' hf'01 x).continuousAt
        have h2 : Continuous (noise1D r g') := continuous_iff_continuousAt.mpr fun y =>
          (hasDerivAt_noise1D_x hrabs hg' hg'01 y).continuousAt
        exact (Measurable.gaussianQuadrant hρabs (h1.measurable.comp measurable_fst)
          (h2.measurable.comp measurable_snd)).aestronglyMeasurable
      · filter_upwards with r
        refine ae_of_all _ fun p => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (gaussianQuadrant_nonneg _ _ _)]
        exact gaussianQuadrant_le_one _ _ _
      · refine ae_of_all _ fun p => ?_
        exact (continuous_gaussianQuadrant hρabs).continuousAt.tendsto.comp
          ((tendsto_noise1D_zero hf' hf'01 p.1).prodMk_nhds (tendsto_noise1D_zero hg' hg'01 p.2))
    have hlim1 : Tendsto Φ_flow (𝓝[<] 1)
        (𝓝 (∫ p, gaussianQuadrant ρ (f' p.1) (g' p.2) ∂correlatedGaussian s)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have ht1 := Metric.tendsto_nhds.mp (tendsto_integral_abs_noise1D_sub hf' hf'01) (ε / 2)
        (half_pos hε)
      have ht2 := Metric.tendsto_nhds.mp (tendsto_integral_abs_noise1D_sub hg' hg'01) (ε / 2)
        (half_pos hε)
      filter_upwards [ht1, ht2, Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr1 hr2 hr
      have hrabs : |r| < 1 := abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩
      have hmp1 : MeasurePreserving Prod.fst (correlatedGaussian s) (gaussianReal 0 1) :=
        ⟨measurable_fst, correlatedGaussian_map_fst s⟩
      have hmp2 : MeasurePreserving Prod.snd (correlatedGaussian s) (gaussianReal 0 1) :=
        ⟨measurable_snd, correlatedGaussian_map_snd hs1⟩
      have h1_cont : Continuous (noise1D r f') := continuous_iff_continuousAt.mpr fun x =>
        (hasDerivAt_noise1D_x hrabs hf' hf'01 x).continuousAt
      have h2_cont : Continuous (noise1D r g') := continuous_iff_continuousAt.mpr fun y =>
        (hasDerivAt_noise1D_x hrabs hg' hg'01 y).continuousAt
      have hint_r : Integrable (fun p : ℝ × ℝ => gaussianQuadrant ρ (noise1D r f' p.1)
          (noise1D r g' p.2)) (correlatedGaussian s) :=
        Integrable.of_bound
          (Measurable.gaussianQuadrant hρabs (h1_cont.measurable.comp measurable_fst)
            (h2_cont.measurable.comp measurable_snd)).aestronglyMeasurable 1
          (ae_of_all _ fun p => by
            rw [Real.norm_eq_abs, abs_of_nonneg (gaussianQuadrant_nonneg _ _ _)]
            exact gaussianQuadrant_le_one _ _ _)
      have hint_1 : Integrable (fun p : ℝ × ℝ => gaussianQuadrant ρ (f' p.1) (g' p.2))
          (correlatedGaussian s) :=
        Integrable.of_bound
          (Measurable.gaussianQuadrant hρabs (hf'.comp measurable_fst)
            (hg'.comp measurable_snd)).aestronglyMeasurable 1
          (ae_of_all _ fun p => by
            rw [Real.norm_eq_abs, abs_of_nonneg (gaussianQuadrant_nonneg _ _ _)]
            exact gaussianQuadrant_le_one _ _ _)
      have hi_abs1 : Integrable (fun x => |noise1D r f' x - f' x|) (gaussianReal 0 1) :=
        Integrable.of_bound
          (continuous_abs.measurable.comp (h1_cont.measurable.sub hf')).aestronglyMeasurable 1
          (ae_of_all _ fun x => by
            have h1 := noise1D_mem_Icc (σ := r) hf' hf'01 x
            rw [Real.norm_eq_abs, abs_abs, abs_le]
            constructor <;> linarith [h1.1, h1.2, (hf'01 x).1, (hf'01 x).2])
      have hi_abs2 : Integrable (fun y => |noise1D r g' y - g' y|) (gaussianReal 0 1) :=
        Integrable.of_bound
          (continuous_abs.measurable.comp (h2_cont.measurable.sub hg')).aestronglyMeasurable 1
          (ae_of_all _ fun y => by
            have h1 := noise1D_mem_Icc (σ := r) hg' hg'01 y
            rw [Real.norm_eq_abs, abs_abs, abs_le]
            constructor <;> linarith [h1.1, h1.2, (hg'01 y).1, (hg'01 y).2])
      have hi_p1 : Integrable (fun p : ℝ × ℝ => |noise1D r f' p.1 - f' p.1|)
          (correlatedGaussian s) := hmp1.integrable_comp_of_integrable hi_abs1
      have hi_p2 : Integrable (fun p : ℝ × ℝ => |noise1D r g' p.2 - g' p.2|)
          (correlatedGaussian s) := hmp2.integrable_comp_of_integrable hi_abs2
      have hmarg1 : ∫ p, |noise1D r f' p.1 - f' p.1| ∂correlatedGaussian s =
          ∫ x, |noise1D r f' x - f' x| ∂gaussianReal 0 1 := by
        have h := integral_map hmp1.measurable.aemeasurable
          (f := fun x => |noise1D r f' x - f' x|) (by rw [hmp1.map_eq]; exact hi_abs1.1)
        rw [hmp1.map_eq] at h
        exact h.symm
      have hmarg2 : ∫ p, |noise1D r g' p.2 - g' p.2| ∂correlatedGaussian s =
          ∫ y, |noise1D r g' y - g' y| ∂gaussianReal 0 1 := by
        have h := integral_map hmp2.measurable.aemeasurable
          (f := fun y => |noise1D r g' y - g' y|) (by rw [hmp2.map_eq]; exact hi_abs2.1)
        rw [hmp2.map_eq] at h
        exact h.symm
      rw [Real.dist_eq]
      calc |Φ_flow r - ∫ p, gaussianQuadrant ρ (f' p.1) (g' p.2) ∂correlatedGaussian s|
          = |∫ p, (gaussianQuadrant ρ (noise1D r f' p.1) (noise1D r g' p.2) -
              gaussianQuadrant ρ (f' p.1) (g' p.2)) ∂correlatedGaussian s| := by
            rw [← integral_sub hint_r hint_1]
        _ ≤ ∫ p, |gaussianQuadrant ρ (noise1D r f' p.1) (noise1D r g' p.2) -
              gaussianQuadrant ρ (f' p.1) (g' p.2)| ∂correlatedGaussian s :=
            abs_integral_le_integral_abs
        _ ≤ ∫ p, (|noise1D r f' p.1 - f' p.1| + |noise1D r g' p.2 - g' p.2|)
              ∂correlatedGaussian s :=
            integral_mono (hint_r.sub hint_1).abs (hi_p1.add hi_p2)
              fun p => abs_gaussianQuadrant_sub_le hρabs _ _ _ _
        _ = (∫ x, |noise1D r f' x - f' x| ∂gaussianReal 0 1) +
              (∫ y, |noise1D r g' y - g' y| ∂gaussianReal 0 1) := by
            rw [integral_add hi_p1 hi_p2, hmarg1, hmarg2]
        _ < ε / 2 + ε / 2 := by
            rw [Real.dist_eq, sub_zero,
              abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hr1 hr2
            linarith
        _ = ε := add_halves ε
    have hle_half : ∫ p, gaussianQuadrant ρ (f' p.1) (g' p.2) ∂correlatedGaussian s ≤
        Φ_flow (1 / 2) := by
      refine le_of_tendsto hlim1 ?_
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
      exact hanti ⟨by norm_num, by norm_num⟩ ⟨by linarith [hr.1], hr.2⟩ hr.1.le
    have hhalf_le : Φ_flow (1 / 2) ≤
        gaussianQuadrant ρ (∫ x, f' x ∂gaussianReal 0 1) (∫ y, g' y ∂gaussianReal 0 1) := by
      refine ge_of_tendsto hlim0 ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
      exact hanti ⟨hr.1, by linarith [hr.2]⟩ ⟨by norm_num, by norm_num⟩ hr.2.le
    exact hle_half.trans hhalf_le
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := min (ε / 16) (1 / 4)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  let fδ (x : ℝ) := (1 - 2 * δ) * f x + δ
  let gδ (y : ℝ) := (1 - 2 * δ) * g y + δ
  have hfδ : ∀ x, fδ x ∈ Icc δ (1 - δ) := fun x =>
    ⟨by nlinarith [(hf01 x).1], by nlinarith [(hf01 x).2]⟩
  have hgδ : ∀ y, gδ y ∈ Icc δ (1 - δ) := fun y =>
    ⟨by nlinarith [(hg01 y).1], by nlinarith [(hg01 y).2]⟩
  have hdiff_f (x : ℝ) : |f x - fδ x| ≤ 2 * δ := by
    have : f x - fδ x = δ * (2 * f x - 1) := by simp [fδ]; ring
    rw [this, abs_mul, abs_of_pos hδ0]
    have : |2 * f x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [(hf01 x).1], by linarith [(hf01 x).2]⟩
    nlinarith
  have hdiff_g (y : ℝ) : |g y - gδ y| ≤ 2 * δ := by
    have : g y - gδ y = δ * (2 * g y - 1) := by simp [gδ]; ring
    rw [this, abs_mul, abs_of_pos hδ0]
    have : |2 * g y - 1| ≤ 1 := abs_le.mpr ⟨by linarith [(hg01 y).1], by linarith [(hg01 y).2]⟩
    nlinarith
  have hstep := hstrict hδ0 hδ1 (by fun_prop) (by fun_prop) hfδ hgδ
  have hint_fg : Integrable (fun p : ℝ × ℝ => gaussianQuadrant ρ (f p.1) (g p.2))
      (correlatedGaussian s) :=
    Integrable.of_bound
      (Measurable.gaussianQuadrant hρabs (hf.comp measurable_fst)
        (hg.comp measurable_snd)).aestronglyMeasurable 1
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (gaussianQuadrant_nonneg _ _ _)]
        exact gaussianQuadrant_le_one _ _ _)
  have hint_fδgδ : Integrable (fun p : ℝ × ℝ => gaussianQuadrant ρ (fδ p.1) (gδ p.2))
      (correlatedGaussian s) :=
    Integrable.of_bound
      (Measurable.gaussianQuadrant hρabs ((by fun_prop : Measurable fδ).comp measurable_fst)
        ((by fun_prop : Measurable gδ).comp measurable_snd)).aestronglyMeasurable 1
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (gaussianQuadrant_nonneg _ _ _)]
        exact gaussianQuadrant_le_one _ _ _)
  have hL : ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussian s ≤
      (∫ p, gaussianQuadrant ρ (fδ p.1) (gδ p.2) ∂correlatedGaussian s) + 4 * δ := by
    have hsub : ∫ p, (gaussianQuadrant ρ (f p.1) (g p.2) -
        gaussianQuadrant ρ (fδ p.1) (gδ p.2)) ∂correlatedGaussian s ≤ 4 * δ := by
      calc ∫ p, (gaussianQuadrant ρ (f p.1) (g p.2) -
            gaussianQuadrant ρ (fδ p.1) (gδ p.2)) ∂correlatedGaussian s
          ≤ ∫ _ : ℝ × ℝ, (4 * δ) ∂correlatedGaussian s :=
            integral_mono (hint_fg.sub hint_fδgδ) (integrable_const _) fun p =>
              (le_abs_self _).trans ((abs_gaussianQuadrant_sub_le hρabs _ _ _ _).trans
                (by linarith [hdiff_f p.1, hdiff_g p.2]))
        _ = 4 * δ := by simp
    rw [integral_sub hint_fg hint_fδgδ] at hsub
    linarith
  have hEfδ : |(∫ x, fδ x ∂gaussianReal 0 1) - ∫ x, f x ∂gaussianReal 0 1| ≤ 2 * δ := by
    have hfiδ : Integrable fδ (gaussianReal 0 1) := (hfi.const_mul _).add (integrable_const _)
    rw [← integral_sub hfiδ hfi]
    calc |∫ x, (fδ x - f x) ∂gaussianReal 0 1|
        ≤ ∫ x, |fδ x - f x| ∂gaussianReal 0 1 := abs_integral_le_integral_abs
      _ ≤ ∫ _ : ℝ, (2 * δ) ∂gaussianReal 0 1 :=
          integral_mono (hfiδ.sub hfi).abs (integrable_const _) fun x => by
            rw [abs_sub_comm]; exact hdiff_f x
      _ = 2 * δ := by simp
  have hEgδ : |(∫ y, gδ y ∂gaussianReal 0 1) - ∫ y, g y ∂gaussianReal 0 1| ≤ 2 * δ := by
    have hgiδ : Integrable gδ (gaussianReal 0 1) := (hgi.const_mul _).add (integrable_const _)
    rw [← integral_sub hgiδ hgi]
    calc |∫ y, (gδ y - g y) ∂gaussianReal 0 1|
        ≤ ∫ y, |gδ y - g y| ∂gaussianReal 0 1 := abs_integral_le_integral_abs
      _ ≤ ∫ _ : ℝ, (2 * δ) ∂gaussianReal 0 1 :=
          integral_mono (hgiδ.sub hgi).abs (integrable_const _) fun y => by
            rw [abs_sub_comm]; exact hdiff_g y
      _ = 2 * δ := by simp
  have hR : gaussianQuadrant ρ (∫ x, fδ x ∂gaussianReal 0 1) (∫ y, gδ y ∂gaussianReal 0 1) ≤
      gaussianQuadrant ρ (∫ x, f x ∂gaussianReal 0 1) (∫ y, g y ∂gaussianReal 0 1) + 4 * δ := by
    have := (le_abs_self _).trans (abs_gaussianQuadrant_sub_le hρabs
      (∫ x, fδ x ∂gaussianReal 0 1) (∫ y, gδ y ∂gaussianReal 0 1)
      (∫ x, f x ∂gaussianReal 0 1) (∫ y, g y ∂gaussianReal 0 1))
    linarith
  have hδ_le : δ ≤ ε / 16 := min_le_left _ _
  linarith

/-- **One-dimensional Two-Function Borell Isoperimetric Inequality** (`Fin 1`): closes the
one-dimensional base case of `CslibFrontier.Foundations.Probability.Gaussian.Borell` for all
`ρ ∈ [0, 1]`. -/
theorem twoFunctionBorellInequality_fin_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    TwoFunctionBorellInequality ρ (Fin 1) := by
  rw [twoFunctionBorellInequality_iff]
  intro f g hf hg hf01 hg01
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp1 : MeasurePreserving e (Measure.pi fun _ : Fin 1 => gaussianReal 0 1)
      (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0
  have hmp2 : MeasurePreserving (e.prodCongr e) (correlatedGaussianPi (Fin 1) ρ)
      (correlatedGaussian ρ) := by
    refine ⟨(e.prodCongr e).measurable, ?_⟩
    rw [correlatedGaussianPi_eq_map_pi, Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : (⇑(e.prodCongr e) ∘
        fun p : Fin 1 → ℝ × ℝ => (fun i => (p i).1, fun i => (p i).2)) =
        fun p : Fin 1 → ℝ × ℝ => p 0 := by
      funext p; rfl
    rw [hcomp]
    exact (measurePreserving_eval (fun _ : Fin 1 => correlatedGaussian ρ) 0).map_eq
  have h1 := integral_gaussianQuadrant_le_oneDim hρ0 hρ1 (by rw [abs_of_nonneg hρ0])
    (hf.comp e.symm.measurable) (hg.comp e.symm.measurable)
    (fun x => hf01 (e.symm x)) (fun y => hg01 (e.symm y))
  have hL : ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussianPi (Fin 1) ρ =
      ∫ q, gaussianQuadrant ρ (f (e.symm q.1)) (g (e.symm q.2)) ∂correlatedGaussian ρ := by
    rw [← hmp2.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    change gaussianQuadrant ρ (f p.1) (g p.2) =
      gaussianQuadrant ρ (f (e.symm (e p.1))) (g (e.symm (e p.2)))
    rw [e.symm_apply_apply, e.symm_apply_apply]
  have hRf : ∫ z, f z ∂Measure.pi (fun _ : Fin 1 => gaussianReal 0 1) =
      ∫ x, f (e.symm x) ∂gaussianReal 0 1 := by
    rw [← hmp1.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [e.symm_apply_apply]
  have hRg : ∫ z, g z ∂Measure.pi (fun _ : Fin 1 => gaussianReal 0 1) =
      ∫ y, g (e.symm y) ∂gaussianReal 0 1 := by
    rw [← hmp1.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [e.symm_apply_apply]
  rw [hL, hRf, hRg]
  exact h1

/-! ### Tensorization for coordinatewise correlations `|s i| ≤ ρ` -/

/-- Product of independent coordinatewise `s i`-correlated standard Gaussian pairs on
`(ι → ℝ) × (ι → ℝ)`. -/
noncomputable def correlatedGaussianPiVec {ι : Type*} [Fintype ι] (s : ι → ℝ) :
    Measure ((ι → ℝ) × (ι → ℝ)) :=
  (Measure.pi fun i => correlatedGaussian (s i)).map fun p =>
    (fun i => (p i).1, fun i => (p i).2)

/-- Unfolding `correlatedGaussianPiVec`. -/
theorem correlatedGaussianPiVec_eq_map {ι : Type*} [Fintype ι] (s : ι → ℝ) :
    correlatedGaussianPiVec s =
      (Measure.pi fun i => correlatedGaussian (s i)).map fun p =>
        (fun i => (p i).1, fun i => (p i).2) := by
  rw [correlatedGaussianPiVec]

instance instIsProbabilityMeasureCorrelatedGaussianPiVec {ι : Type*} [Fintype ι] (s : ι → ℝ) :
    IsProbabilityMeasure (correlatedGaussianPiVec s) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- The first marginal of `correlatedGaussianPiVec s` is the standard product Gaussian `γ^ι`. -/
theorem correlatedGaussianPiVec_map_fst {ι : Type*} [Fintype ι] (s : ι → ℝ) :
    (correlatedGaussianPiVec s).map Prod.fst = Measure.pi fun _ : ι => gaussianReal 0 1 := by
  rw [correlatedGaussianPiVec, Measure.map_map measurable_fst (by fun_prop)]
  change (Measure.pi fun i => correlatedGaussian (s i)).map (fun p i => (p i).1) = _
  rw [Measure.pi_map_pi fun _ => measurable_fst.aemeasurable]
  congr 1
  funext i
  exact correlatedGaussian_map_fst (s i)

/-- The second marginal of `correlatedGaussianPiVec s` is `γ^ι` when `∀ i, |s i| ≤ 1`. -/
theorem correlatedGaussianPiVec_map_snd {ι : Type*} [Fintype ι] {s : ι → ℝ}
    (hs : ∀ i, |s i| ≤ 1) :
    (correlatedGaussianPiVec s).map Prod.snd = Measure.pi fun _ : ι => gaussianReal 0 1 := by
  rw [correlatedGaussianPiVec, Measure.map_map measurable_snd (by fun_prop)]
  change (Measure.pi fun i => correlatedGaussian (s i)).map (fun p i => (p i).2) = _
  rw [Measure.pi_map_pi fun _ => measurable_snd.aemeasurable]
  congr 1
  funext i
  exact correlatedGaussian_map_snd (hs i)

/-- Negating the second coordinate negates all coordinatewise correlations `s i`. -/
theorem correlatedGaussianPiVec_map_neg_snd {ι : Type*} [Fintype ι] (s : ι → ℝ) :
    (correlatedGaussianPiVec s).map (fun p => (p.1, -p.2)) =
      correlatedGaussianPiVec (fun i => -s i) := by
  rw [correlatedGaussianPiVec, correlatedGaussianPiVec,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have h1 : (Measure.pi fun i => correlatedGaussian (-s i)) =
      (Measure.pi fun i => correlatedGaussian (s i)).map
        (fun p i => ((p i).1, -(p i).2)) := by
    have hmap := Measure.pi_map_pi (μ := fun i => correlatedGaussian (s i))
      (f := fun _ (q : ℝ × ℝ) => (q.1, -q.2)) (fun _ => by fun_prop)
    rw [hmap]
    congr 1
    funext i
    exact (correlatedGaussian_map_neg_snd (s i)).symm
  rw [h1, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- **Tensorized Generalized Two-Function Borell Inequality**: for `0 ≤ ρ ≤ 1`, coordinatewise
correlations `s : ι → ℝ` satisfying `∀ i, |s i| ≤ ρ`, and measurable `f, g : (ι → ℝ) → [0, 1]`,
`E_{(Z,W) ∼ ∏ G(s i)}[Λ_ρ(f(Z), g(W))] ≤ Λ_ρ(E[f], E[g])`. -/
theorem integral_gaussianQuadrant_le_of_abs_le {ι : Type*} [Fintype ι]
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {s : ι → ℝ} (hs : ∀ i, |s i| ≤ ρ)
    {f g : (ι → ℝ) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf01 : ∀ z, f z ∈ Icc 0 1) (hg01 : ∀ z, g z ∈ Icc 0 1) :
    ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussianPiVec s ≤
      gaussianQuadrant ρ (∫ z, f z ∂Measure.pi fun _ : ι => gaussianReal 0 1)
        (∫ z, g z ∂Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have hρabs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, hρ1⟩
  suffices hfin : ∀ (n : ℕ) (s : Fin n → ℝ), (∀ i, |s i| ≤ ρ) →
      ∀ (f g : (Fin n → ℝ) → ℝ), Measurable f → Measurable g →
      (∀ z, f z ∈ Icc 0 1) → (∀ z, g z ∈ Icc 0 1) →
      ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussianPiVec s ≤
        gaussianQuadrant ρ (∫ z, f z ∂Measure.pi fun _ : Fin n => gaussianReal 0 1)
          (∫ z, g z ∂Measure.pi fun _ : Fin n => gaussianReal 0 1) by
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let ψ : (Fin (Fintype.card ι) → ℝ) ≃ᵐ (ι → ℝ) :=
      MeasurableEquiv.arrowCongr' e.symm (MeasurableEquiv.refl ℝ)
    have hmpγ : MeasurePreserving ψ (Measure.pi fun _ : Fin (Fintype.card ι) => gaussianReal 0 1)
        (Measure.pi fun _ : ι => gaussianReal 0 1) :=
      measurePreserving_pi_gaussianReal_comp_symm e.symm
    have hmpC : MeasurePreserving (ψ.prodCongr ψ) (correlatedGaussianPiVec (s ∘ e.symm))
        (correlatedGaussianPiVec s) := by
      refine ⟨(ψ.prodCongr ψ).measurable, ?_⟩
      rw [correlatedGaussianPiVec, correlatedGaussianPiVec,
        Measure.map_map (by fun_prop) (by fun_prop)]
      have hpi : (Measure.pi fun i : ι => correlatedGaussian (s i)) =
          (Measure.pi fun j : Fin (Fintype.card ι) => correlatedGaussian (s (e.symm j))).map
            (fun p i => p (e i)) := by
        have h1 := (measurePreserving_piCongrLeft
          (fun i : ι => correlatedGaussian (s i)) e.symm).map_eq
        have hfun : (⇑(MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ × ℝ) e.symm)) =
            fun p i => p (e i) := by
          funext p i
          simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
        rw [hfun] at h1
        exact h1.symm
      rw [hpi, Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    rw [← hmpC.integral_comp', ← hmpγ.integral_comp', ← hmpγ.integral_comp']
    exact hfin (Fintype.card ι) (s ∘ e.symm) (fun j => hs (e.symm j))
      (f ∘ ψ) (g ∘ ψ) (hf.comp ψ.measurable) (hg.comp ψ.measurable)
      (fun z => hf01 (ψ z)) (fun z => hg01 (ψ z))
  intro n
  induction n with
  | zero =>
    intro s _ f g _ _ _ _
    have hf' : f = fun _ => f default := funext fun _ => congrArg f (Subsingleton.elim _ _)
    have hg' : g = fun _ => g default := funext fun _ => congrArg g (Subsingleton.elim _ _)
    rw [hf', hg']
    simp
  | succ n ih =>
    intro s hs f g hf hg hf01 hg01
    let snocEquiv : (Fin n → ℝ) × ℝ ≃ᵐ (Fin (n + 1) → ℝ) :=
      (MeasurableEquiv.prodComm).trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm
    have hmp_pi : MeasurePreserving snocEquiv
        ((Measure.pi fun _ : Fin n => gaussianReal 0 1).prod (gaussianReal 0 1))
        (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1) :=
      (Measure.measurePreserving_swap).trans
        (measurePreserving_piFinSuccAbove
          (fun _ : Fin (n + 1) => gaussianReal 0 1) (Fin.last n)).symm
    let snocCorrEquiv : ((Fin n → ℝ) × (Fin n → ℝ)) × (ℝ × ℝ) ≃ᵐ
        (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) :=
      { toFun := fun q => (snocEquiv (q.1.1, q.2.1), snocEquiv (q.1.2, q.2.2))
        invFun := fun r => (((snocEquiv.symm r.1).1, (snocEquiv.symm r.2).1),
          ((snocEquiv.symm r.1).2, (snocEquiv.symm r.2).2))
        left_inv := fun ⟨⟨u, v⟩, ⟨a, b⟩⟩ => by simp
        right_inv := fun ⟨x, y⟩ => by simp
        measurable_toFun :=
          (snocEquiv.measurable.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
            (snocEquiv.measurable.comp (measurable_fst.snd.prodMk measurable_snd.snd))
        measurable_invFun :=
          (((snocEquiv.symm.measurable.comp measurable_fst).fst.prodMk
            (snocEquiv.symm.measurable.comp measurable_snd).fst).prodMk
            ((snocEquiv.symm.measurable.comp measurable_fst).snd.prodMk
              (snocEquiv.symm.measurable.comp measurable_snd).snd)) }
    have hmp_corr : MeasurePreserving snocCorrEquiv
        ((correlatedGaussianPiVec (Fin.init s)).prod (correlatedGaussian (s (Fin.last n))))
        (correlatedGaussianPiVec s) := by
      refine ⟨snocCorrEquiv.measurable, ?_⟩
      let snocPair : (Fin n → ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ (Fin (n + 1) → ℝ × ℝ) :=
        (MeasurableEquiv.prodComm).trans
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ × ℝ) (Fin.last n)).symm
      have hlast : (fun j : Fin n => correlatedGaussian (s ((Fin.last n).succAbove j))) =
          fun i : Fin n => correlatedGaussian (s i.castSucc) :=
        funext fun j => by simp [Fin.succAbove_last]
      have hmp_raw : MeasurePreserving snocPair
          ((Measure.pi fun i : Fin n => correlatedGaussian (s i.castSucc)).prod
            (correlatedGaussian (s (Fin.last n))))
          (Measure.pi fun i : Fin (n + 1) => correlatedGaussian (s i)) := by
        have h1 := (measurePreserving_piFinSuccAbove
          (fun i : Fin (n + 1) => correlatedGaussian (s i)) (Fin.last n)).symm
        rw [hlast] at h1
        exact (Measure.measurePreserving_swap).trans h1
      have hmp_split : MeasurePreserving
          (Prod.map (fun p : Fin n → ℝ × ℝ => (fun i => (p i).1, fun i => (p i).2))
            (id : ℝ × ℝ → ℝ × ℝ))
          ((Measure.pi fun i : Fin n => correlatedGaussian (s i.castSucc)).prod
            (correlatedGaussian (s (Fin.last n))))
          ((correlatedGaussianPiVec (Fin.init s)).prod (correlatedGaussian (s (Fin.last n)))) :=
        MeasurePreserving.prod ⟨by fun_prop, rfl⟩ (MeasurePreserving.id _)
      conv_rhs =>
        rw [correlatedGaussianPiVec, ← hmp_raw.map_eq,
          Measure.map_map (by fun_prop) snocPair.measurable]
      rw [← hmp_split.map_eq, Measure.map_map snocCorrEquiv.measurable hmp_split.measurable]
      congr 1
      funext ⟨p, q⟩
      ext i
      · refine Fin.lastCases ?_ (fun j => ?_) i <;>
          · simp [snocCorrEquiv, snocEquiv, snocPair]; rfl
      · refine Fin.lastCases ?_ (fun j => ?_) i <;>
          · simp [snocCorrEquiv, snocEquiv, snocPair]; rfl
    let F : (Fin n → ℝ) → ℝ := fun u => ∫ a, f (snocEquiv (u, a)) ∂gaussianReal 0 1
    let G : (Fin n → ℝ) → ℝ := fun u => ∫ b, g (snocEquiv (u, b)) ∂gaussianReal 0 1
    have hFm : Measurable F :=
      (hf.comp snocEquiv.measurable).stronglyMeasurable.integral_prod_right'.measurable
    have hGm : Measurable G :=
      (hg.comp snocEquiv.measurable).stronglyMeasurable.integral_prod_right'.measurable
    have hF01 (u : Fin n → ℝ) : F u ∈ Icc 0 1 := by
      have hi : Integrable (fun a => f (snocEquiv (u, a))) (gaussianReal 0 1) :=
        Integrable.of_bound
          ((hf.comp snocEquiv.measurable).comp measurable_prodMk_left).aestronglyMeasurable 1
          (ae_of_all _ fun a => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hf01 _).1]; exact (hf01 _).2)
      exact ⟨integral_nonneg fun a => (hf01 _).1,
        (integral_mono hi (integrable_const 1) fun a => (hf01 _).2).trans (by simp)⟩
    have hG01 (u : Fin n → ℝ) : G u ∈ Icc 0 1 := by
      have hi : Integrable (fun b => g (snocEquiv (u, b))) (gaussianReal 0 1) :=
        Integrable.of_bound
          ((hg.comp snocEquiv.measurable).comp measurable_prodMk_left).aestronglyMeasurable 1
          (ae_of_all _ fun b => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hg01 _).1]; exact (hg01 _).2)
      exact ⟨integral_nonneg fun b => (hg01 _).1,
        (integral_mono hi (integrable_const 1) fun b => (hg01 _).2).trans (by simp)⟩
    have hint_lhs : Integrable (fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × (ℝ × ℝ) =>
        gaussianQuadrant ρ (f (snocEquiv (q.1.1, q.2.1))) (g (snocEquiv (q.1.2, q.2.2))))
        ((correlatedGaussianPiVec (Fin.init s)).prod (correlatedGaussian (s (Fin.last n)))) :=
      Integrable.of_bound
        (Measurable.gaussianQuadrant hρabs
          ((hf.comp snocEquiv.measurable).comp (measurable_fst.fst.prodMk measurable_snd.fst))
          ((hg.comp snocEquiv.measurable).comp
            (measurable_fst.snd.prodMk measurable_snd.snd))).aestronglyMeasurable
        1 (ae_of_all _ fun q => by
          rw [Real.norm_eq_abs, abs_of_nonneg (gaussianQuadrant_nonneg _ _ _)]
          exact gaussianQuadrant_le_one _ _ _)
    have hint_mid : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        gaussianQuadrant ρ (F p.1) (G p.2)) (correlatedGaussianPiVec (Fin.init s)) :=
      Integrable.of_bound
        (Measurable.gaussianQuadrant hρabs (hFm.comp measurable_fst)
          (hGm.comp measurable_snd)).aestronglyMeasurable 1
        (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (gaussianQuadrant_nonneg _ _ _)]
          exact gaussianQuadrant_le_one _ _ _)
    have hEf_eq : ∫ z, f z ∂Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1) =
        ∫ u, F u ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1) := by
      rw [← hmp_pi.integral_comp']
      exact integral_prod _ (Integrable.of_bound
        (hf.comp snocEquiv.measurable).aestronglyMeasurable 1
        (ae_of_all _ fun q => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hf01 _).1]; exact (hf01 _).2))
    have hEg_eq : ∫ z, g z ∂Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1) =
        ∫ u, G u ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1) := by
      rw [← hmp_pi.integral_comp']
      exact integral_prod _ (Integrable.of_bound
        (hg.comp snocEquiv.measurable).aestronglyMeasurable 1
        (ae_of_all _ fun q => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg01 _).1]; exact (hg01 _).2))
    have hL_eq : ∫ p, gaussianQuadrant ρ (f p.1) (g p.2) ∂correlatedGaussianPiVec s =
        ∫ p, (∫ q, gaussianQuadrant ρ (f (snocEquiv (p.1, q.1)))
          (g (snocEquiv (p.2, q.2))) ∂correlatedGaussian (s (Fin.last n)))
          ∂correlatedGaussianPiVec (Fin.init s) := by
      rw [← hmp_corr.integral_comp']
      exact integral_prod _ hint_lhs
    rw [hL_eq, hEf_eq, hEg_eq]
    refine (integral_mono_of_nonneg
      (ae_of_all _ fun p => integral_nonneg fun _ => gaussianQuadrant_nonneg _ _ _)
      hint_mid (ae_of_all _ fun p => ?_)).trans
      (ih (Fin.init s) (fun i => hs i.castSucc) F G hFm hGm hF01 hG01)
    exact integral_gaussianQuadrant_le_oneDim hρ0 hρ1 (hs (Fin.last n))
      ((hf.comp snocEquiv.measurable).comp measurable_prodMk_left)
      ((hg.comp snocEquiv.measurable).comp measurable_prodMk_left)
      (fun a => hf01 _) (fun b => hg01 _)

/-- **Lower bound on correlated Gaussian inner products**: for `0 ≤ ρ ≤ 1`, coordinatewise
correlations `s : ι → ℝ` with `∀ i, |s i| ≤ ρ`, and measurable `f, g : (ι → ℝ) → [0, 1]`,
`Λ_{-ρ}(E[f], E[g]) ≤ E_{(Z,W) ∼ ∏ G(s i)}[f(Z) g(W)]`. -/
theorem gaussianQuadrant_neg_le_integral_mul {ι : Type*} [Fintype ι]
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {s : ι → ℝ} (hs : ∀ i, |s i| ≤ ρ)
    {f g : (ι → ℝ) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf01 : ∀ z, f z ∈ Icc 0 1) (hg01 : ∀ z, g z ∈ Icc 0 1) :
    gaussianQuadrant (-ρ) (∫ z, f z ∂Measure.pi fun _ : ι => gaussianReal 0 1)
      (∫ z, g z ∂Measure.pi fun _ : ι => gaussianReal 0 1) ≤
      ∫ p, f p.1 * g p.2 ∂correlatedGaussianPiVec s := by
  have hρabs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, hρ1⟩
  let γ := Measure.pi fun _ : ι => gaussianReal 0 1
  have hfi : Integrable f γ := Integrable.of_bound hf.aestronglyMeasurable 1
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hf01 z).1]; exact (hf01 z).2)
  have hgi : Integrable g γ := Integrable.of_bound hg.aestronglyMeasurable 1
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hg01 z).1]; exact (hg01 z).2)
  have hEf : ∫ z, f z ∂γ ∈ Icc 0 1 := ⟨integral_nonneg fun z => (hf01 z).1,
    (integral_mono hfi (integrable_const 1) fun z => (hf01 z).2).trans (by simp)⟩
  let g' : (ι → ℝ) → ℝ := fun z => 1 - g (-z)
  have hg'm : Measurable g' := measurable_const.sub (hg.comp measurable_neg)
  have hg'01 : ∀ z, g' z ∈ Icc 0 1 := fun z =>
    ⟨by linarith [(hg01 (-z)).2], by linarith [(hg01 (-z)).1]⟩
  let negEquiv : (ι → ℝ) ≃ᵐ (ι → ℝ) :=
    MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.neg ℝ
  have hneg_eq (z : ι → ℝ) : negEquiv z = -z := by ext i; rfl
  have hmp_neg : MeasurePreserving negEquiv γ γ := by
    refine ⟨negEquiv.measurable, ?_⟩
    change (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun z i => -(z i)) = _
    rw [Measure.pi_map_pi fun _ => measurable_neg.aemeasurable]
    congr 1; funext _; exact gaussianReal_zero_map_neg 1
  have hEg' : ∫ z, g' z ∂γ = 1 - ∫ z, g z ∂γ := by
    have h1 : Integrable (fun z => g (-z)) γ := hmp_neg.integrable_comp_of_integrable hgi
    have hneg_int : ∫ z, g (-z) ∂γ = ∫ z, g z ∂γ := by
      have := hmp_neg.integral_comp' (g := g)
      simpa only [hneg_eq] using this
    rw [integral_sub (integrable_const 1) h1, integral_const, hneg_int]
    simp
  have hborell := integral_gaussianQuadrant_le_of_abs_le hρ0 hρ1
    (s := fun i => -s i) (fun i => by rw [abs_neg]; exact hs i)
    hf hg'm hf01 hg'01
  rw [hEg'] at hborell
  let negSndEquiv : (ι → ℝ) × (ι → ℝ) ≃ᵐ (ι → ℝ) × (ι → ℝ) :=
    (MeasurableEquiv.refl _).prodCongr negEquiv
  have hnegSnd_eq (p : (ι → ℝ) × (ι → ℝ)) : negSndEquiv p = (p.1, -p.2) := by
    ext i <;> rfl
  have hmp_map : MeasurePreserving negSndEquiv
      (correlatedGaussianPiVec s) (correlatedGaussianPiVec (fun i => -s i)) :=
    ⟨negSndEquiv.measurable, correlatedGaussianPiVec_map_neg_snd s⟩
  have hquad_eq : ∫ p, gaussianQuadrant ρ (f p.1) (g' p.2)
        ∂correlatedGaussianPiVec (fun i => -s i) =
      ∫ p, gaussianQuadrant ρ (f p.1) (1 - g p.2) ∂correlatedGaussianPiVec s := by
    rw [← hmp_map.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    rw [hnegSnd_eq]
    simp [g']
  rw [hquad_eq] at hborell
  have hmp1 : MeasurePreserving Prod.fst (correlatedGaussianPiVec s) γ :=
    ⟨measurable_fst, correlatedGaussianPiVec_map_fst s⟩
  have hfg_i : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => f p.1 * g p.2)
      (correlatedGaussianPiVec s) :=
    Integrable.of_bound ((hf.comp measurable_fst).mul (hg.comp measurable_snd)).aestronglyMeasurable
      1 (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf01 p.1).1 (hg01 p.2).1)]
        calc f p.1 * g p.2 ≤ 1 * 1 :=
              mul_le_mul (hf01 p.1).2 (hg01 p.2).2 (hg01 p.2).1 zero_le_one
          _ = 1 := one_mul 1)
  have hf1g_i : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => f p.1 * (1 - g p.2))
      (correlatedGaussianPiVec s) :=
    Integrable.of_bound
      ((hf.comp measurable_fst).mul
        (measurable_const.sub (hg.comp measurable_snd))).aestronglyMeasurable 1
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf01 p.1).1 (by linarith [(hg01 p.2).2]))]
        calc f p.1 * (1 - g p.2) ≤ 1 * 1 :=
              mul_le_mul (hf01 p.1).2 (by linarith [(hg01 p.2).1])
                (by linarith [(hg01 p.2).2]) zero_le_one
          _ = 1 := one_mul 1)
  have hquad_i : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => gaussianQuadrant ρ (f p.1) (1 - g p.2))
      (correlatedGaussianPiVec s) :=
    Integrable.of_bound
      (Measurable.gaussianQuadrant hρabs (hf.comp measurable_fst)
        (measurable_const.sub (hg.comp measurable_snd))).aestronglyMeasurable 1
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (gaussianQuadrant_nonneg _ _ _)]
        exact gaussianQuadrant_le_one _ _ _)
  have hmul_le : ∫ p, f p.1 * (1 - g p.2) ∂correlatedGaussianPiVec s ≤
      ∫ p, gaussianQuadrant ρ (f p.1) (1 - g p.2) ∂correlatedGaussianPiVec s :=
    integral_mono hf1g_i hquad_i fun p =>
      mul_le_gaussianQuadrant hρ0 hρ1 (hf01 p.1).1 (hf01 p.1).2
        (by linarith [(hg01 p.2).2]) (by linarith [(hg01 p.2).1])
  have hsplit : ∫ p, f p.1 * (1 - g p.2) ∂correlatedGaussianPiVec s =
      (∫ z, f z ∂γ) - ∫ p, f p.1 * g p.2 ∂correlatedGaussianPiVec s := by
    have h1 : (fun p : (ι → ℝ) × (ι → ℝ) => f p.1 * (1 - g p.2)) =
        fun p => f p.1 - f p.1 * g p.2 := funext fun p => by ring
    have hf1 : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => f p.1) (correlatedGaussianPiVec s) :=
      hmp1.integrable_comp_of_integrable hfi
    rw [h1, integral_sub hf1 hfg_i]
    have hmarg : ∫ p, f p.1 ∂correlatedGaussianPiVec s = ∫ z, f z ∂γ := by
      have h := integral_map hmp1.measurable.aemeasurable
        (f := f) (by rw [hmp1.map_eq]; exact hfi.1)
      rw [hmp1.map_eq] at h
      exact h.symm
    rw [hmarg]
  rw [gaussianQuadrant_neg hρabs hEf.1 hEf.2]
  linarith

end Papers.lipics_icalp_2020_62
