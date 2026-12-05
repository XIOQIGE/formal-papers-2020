module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavlina K. Jordanova, Milan Stehlík,
   "Distribution sensitive estimators of the index of regular variation based on ratios of order
   statistics", arXiv:2007.14842v1, https://arxiv.org/abs/2007.14842, DOI:
   https://doi.org/10.1063/5.0033940. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_14842.BivariateDensity
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Independence.InfinitePi

/-!
# Beta–Gamma Ratio Representation for Log-Logistic Order Statistics

This module formalizes the exact finite-sample distributional representation of log-ratios of
order statistics from i.i.d. `Log-Logistic(α; 0, 1)` samples in terms of partial sums of i.i.d.
`Gamma(1, 1)` and `Gamma(s - 1, 1)` random vectors, used in Section 2 of Pavlina K. Jordanova and
Milan Stehlík, *"Distribution sensitive estimators of the index of regular variation based on
ratios of order statistics"* (`arXiv:2007.14842v1`, AMiTaNS '20).

## Main declarations

* `Papers.arxiv_2007_14842.logGammaRatioFun`,
  `Papers.arxiv_2007_14842.logGammaRatioFun_def`
* `Papers.arxiv_2007_14842.map_mul_logOrderStatRatio_eq_map_gamma`

## Source correspondence

Supports Section 2 (`arXiv_AMITANS_2020_April.tex`, lines 109–111, Theorem 2(v)–(vi)) of
`arXiv:2007.14842v1`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set Topology TauCeti TauCeti.Probability
  WithLp
open scoped ENNReal Function NNReal

namespace Papers.arxiv_2007_14842

/-! ### Beta–Gamma Ratio Representation for Log-Logistic Order Statistics -/

section BetaGammaRepresentation

/-- Log-ratio map `g(x₀, x₁, x₂) = log(x₀ + x₁) + log(x₁ + x₂) - log(x₀) - log(x₂)` on
`EuclideanSpace ℝ (Fin 3)`. -/
def logGammaRatioFun (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.log (x 0 + x 1) + Real.log (x 1 + x 2) - Real.log (x 0) - Real.log (x 2)

theorem logGammaRatioFun_def (x : EuclideanSpace ℝ (Fin 3)) :
    logGammaRatioFun x =
      Real.log (x 0 + x 1) + Real.log (x 1 + x 2) - Real.log (x 0) - Real.log (x 2) := by
  rfl

private lemma measurable_logGammaRatioFun : Measurable logGammaRatioFun := by
  unfold logGammaRatioFun
  have hm : ∀ j : Fin 3, Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ x j) := fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).measurable
  fun_prop

private lemma logGammaRatioFun_smul_of_pos {c : ℝ} (hc : 0 < c) {a b d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    logGammaRatioFun (c • WithLp.toLp 2 ![a, b, d]) =
      logGammaRatioFun (WithLp.toLp 2 ![a, b, d]) := by
  rw [logGammaRatioFun_def, logGammaRatioFun_def]
  simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  have hab : 0 < a + b := add_pos ha hb
  have hbd : 0 < b + d := add_pos hb hd
  rw [← mul_add, ← mul_add, Real.log_mul hc.ne' hab.ne', Real.log_mul hc.ne' hbd.ne',
    Real.log_mul hc.ne' ha.ne', Real.log_mul hc.ne' hd.ne']
  ring

private lemma logGammaRatioFun_eq_beta_ratio {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    logGammaRatioFun (WithLp.toLp 2 ![a, b, d]) =
      Real.log ((a + b) / (a + b + d)) + Real.log (1 - a / (a + b + d)) -
        Real.log (a / (a + b + d)) - Real.log (1 - (a + b) / (a + b + d)) := by
  rw [logGammaRatioFun_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  have hab : 0 < a + b := add_pos ha hb
  have hbd : 0 < b + d := add_pos hb hd
  have habd : 0 < a + b + d := add_pos hab hd
  have h1u : 1 - a / (a + b + d) = (b + d) / (a + b + d) := by field_simp [habd.ne']; ring
  have h1v : 1 - (a + b) / (a + b + d) = d / (a + b + d) := by field_simp [habd.ne']; ring
  rw [h1u, h1v, Real.log_div hab.ne' habd.ne', Real.log_div hbd.ne' habd.ne',
    Real.log_div ha.ne' habd.ne', Real.log_div hd.ne' habd.ne']
  ring

private lemma lintegral_rpow_nat_mul_exp_neg_Ioi {m : ℕ} (hm : 1 ≤ m) :
    ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ (m - 1) * Real.exp (-w)) ∂volume =
      ENNReal.ofReal ((m - 1).factorial : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let _ : IsProbabilityMeasure (gammaMeasure (m : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure hm_pos zero_lt_one
  have hprob : gammaMeasure (m : ℝ) 1 univ = 1 := measure_univ
  rw [gammaMeasure_eq_withDensity_restrict_Ioi, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at hprob
  have hgamma_eq : Real.Gamma (m : ℝ) = ((m - 1).factorial : ℝ) := by
    have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
      rw [Nat.cast_sub hm, Nat.cast_one, sub_add_cancel]
    rw [← hm1, Real.Gamma_nat_eq_factorial]
  have hgamma_pos : 0 < Real.Gamma (m : ℝ) := Real.Gamma_pos_of_pos hm_pos
  have hrew :
      (∫⁻ w in Ioi (0 : ℝ), gammaPDF (m : ℝ) 1 w ∂volume) =
        ENNReal.ofReal ((Real.Gamma (m : ℝ))⁻¹) *
          ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ (m - 1) * Real.exp (-w)) ∂volume := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
    have hw0 : 0 < w := hw
    rw [gammaPDF, gammaPDFReal_of_nonneg hw0.le, one_rpow, one_div, one_mul]
    have hexp : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hm, Nat.cast_one]
    rw [hexp, Real.rpow_natCast, mul_assoc, ENNReal.ofReal_mul (inv_nonneg.mpr hgamma_pos.le)]
  rw [hrew] at hprob
  have hmul := congrArg (ENNReal.ofReal (Real.Gamma (m : ℝ)) * ·) hprob
  rw [← mul_assoc, ← ENNReal.ofReal_mul hgamma_pos.le, mul_inv_cancel₀ hgamma_pos.ne',
    ENNReal.ofReal_one, one_mul, mul_one, hgamma_eq] at hmul
  exact hmul

private lemma lintegral_Ioi_eq_Ioo_ratio {C : ℝ} (hC : 0 < C) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi (0 : ℝ), g x ∂volume =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (C / t ^ 2) * g (C * (1 - t) / t) ∂volume := by
  let f : ℝ → ℝ := fun t ↦ C * (1 - t) / t
  let f' : ℝ → ℝ := fun t ↦ -(C / t ^ 2)
  have hf_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Ioo 0 1) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have hd1 : HasDerivAt (fun x : ℝ ↦ C * (1 - x)) (-C) t := by
      simpa using ((hasDerivAt_id t).const_sub 1).const_mul C
    refine (hd1.div (hasDerivAt_id t) ht0).hasDerivWithinAt.congr_deriv ?_
    dsimp [f']; field_simp [ht0]; ring
  have hf_anti : AntitoneOn f (Ioo (0 : ℝ) 1) := by
    intro t₁ ht₁ t₂ ht₂ h12
    dsimp [f]
    rw [div_le_div_iff₀ ht₂.1 ht₁.1]
    nlinarith [ht₁.1, ht₂.1, ht₁.2, ht₂.2]
  have hf_img : f '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi, f]
    refine ⟨fun ⟨t, ⟨ht0, ht1⟩, htx⟩ ↦
      htx ▸ div_pos (mul_pos hC (sub_pos.mpr ht1)) ht0, fun hx ↦ ?_⟩
    have hx' : 0 < x := hx
    refine ⟨C / (C + x), ⟨div_pos hC (by linarith),
      (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
    field_simp [hC.ne', (show C + x ≠ 0 by linarith)]; ring
  rw [← hf_img, lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn
    measurableSet_Ioo hf_deriv hf_anti]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  dsimp [f']; rw [neg_neg]

private lemma lintegral_gamma_triple_ratio {i s : ℕ} (hi : 1 ≤ i) (hs : 2 ≤ s)
    {φ : ℝ × ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ p : ℝ × ℝ × ℝ,
      φ (p.1 / (p.1 + p.2.1 + p.2.2), (p.1 + p.2.1) / (p.1 + p.2.1 + p.2.2))
      ∂((gammaMeasure (i : ℝ) 1).prod
        ((gammaMeasure ((i * (s - 1) : ℕ) : ℝ) 1).prod (gammaMeasure (i : ℝ) 1))) =
    ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo u 1,
      ENNReal.ofReal (bivariateOrderStatPDF i s u v) * φ (u, v) ∂volume ∂volume := by
  let a₁ : ℝ := (i : ℝ)
  let a₂ : ℝ := ((i * (s - 1) : ℕ) : ℝ)
  let a₃ : ℝ := (i : ℝ)
  have ha₁ : 0 < a₁ := Nat.cast_pos.mpr hi
  have ha₂_nat : 1 ≤ i * (s - 1) := Nat.mul_pos hi (by omega)
  have ha₂ : 0 < a₂ := Nat.cast_pos.mpr ha₂_nat
  have ha₃ : 0 < a₃ := ha₁
  let μA := gammaMeasure a₁ 1
  let μB := gammaMeasure a₂ 1
  let μC := gammaMeasure a₃ 1
  have hmeas_map : Measurable (fun p : ℝ × ℝ × ℝ ↦
      φ (p.1 / (p.1 + p.2.1 + p.2.2), (p.1 + p.2.1) / (p.1 + p.2.1 + p.2.2))) :=
    hφ.comp ((measurable_fst.div ((measurable_fst.add (measurable_fst.comp measurable_snd)).add
      (measurable_snd.comp measurable_snd))).prodMk
      ((measurable_fst.add (measurable_fst.comp measurable_snd)).div
        ((measurable_fst.add (measurable_fst.comp measurable_snd)).add
          (measurable_snd.comp measurable_snd))))
  rw [lintegral_prod _ hmeas_map.aemeasurable]
  have hprod_bc : ∀ a : ℝ,
      ∫⁻ q : ℝ × ℝ, φ (a / (a + q.1 + q.2), (a + q.1) / (a + q.1 + q.2)) ∂(μB.prod μC) =
      ∫⁻ b : ℝ, ∫⁻ c : ℝ, φ (a / (a + b + c), (a + b) / (a + b + c)) ∂μC ∂μB :=
    fun a ↦ lintegral_prod _ (hmeas_map.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have houter_bc :
      (∫⁻ a : ℝ, ∫⁻ q : ℝ × ℝ,
        φ (a / (a + q.1 + q.2), (a + q.1) / (a + q.1 + q.2)) ∂(μB.prod μC) ∂μA) =
      ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ,
        φ (a / (a + b + c), (a + b) / (a + b + c)) ∂μC ∂μB ∂μA :=
    lintegral_congr fun a ↦ hprod_bc a
  rw [houter_bc]
  let K : ℝ := (Real.Gamma a₁)⁻¹ * (Real.Gamma a₂)⁻¹ * (Real.Gamma a₃)⁻¹
  have hK_pos : 0 < K := by
    have := Real.Gamma_pos_of_pos ha₁
    have := Real.Gamma_pos_of_pos ha₂
    positivity
  have hgamma_int : ∀ (a : ℝ) (g : ℝ → ℝ≥0∞), Measurable g →
      ∫⁻ x : ℝ, g x ∂gammaMeasure a 1 = ∫⁻ x in Ioi (0 : ℝ), gammaPDF a 1 x * g x ∂volume :=
    fun a g hg ↦ by
      rw [gammaMeasure_eq_withDensity_restrict_Ioi,
        lintegral_withDensity_eq_lintegral_mul₀
          (TauCeti.Probability.measurable_gammaPDF a 1).aemeasurable hg.aemeasurable]
      simp only [Pi.mul_apply]
  have hmeas_q : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
      φ (p.1.1 / (p.1.1 + p.1.2 + p.2), (p.1.1 + p.1.2) / (p.1.1 + p.1.2 + p.2))) :=
    hφ.comp (((measurable_fst.fst.div ((measurable_fst.fst.add measurable_fst.snd).add
      measurable_snd)).prodMk
      ((measurable_fst.fst.add measurable_fst.snd).div
        ((measurable_fst.fst.add measurable_fst.snd).add measurable_snd))))
  have hm_c : Measurable (fun q : ℝ × ℝ ↦
      ∫⁻ c : ℝ, φ (q.1 / (q.1 + q.2 + c), (q.1 + q.2) / (q.1 + q.2 + c)) ∂μC) :=
    hmeas_q.lintegral_prod_right'
  have hm_b : Measurable (fun a : ℝ ↦
      ∫⁻ b : ℝ, ∫⁻ c : ℝ, φ (a / (a + b + c), (a + b) / (a + b + c)) ∂μC ∂μB) :=
    hm_c.lintegral_prod_right'
  have hrew_abc :
      (∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ,
        φ (a / (a + b + c), (a + b) / (a + b + c)) ∂μC ∂μB ∂μA) =
      ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), ∫⁻ c in Ioi (0 : ℝ),
        ENNReal.ofReal (K * a ^ (i - 1) * b ^ (i * (s - 1) - 1) * c ^ (i - 1) *
          Real.exp (-(a + b + c))) * φ (a / (a + b + c), (a + b) / (a + b + c))
        ∂volume ∂volume ∂volume := by
    rw [show ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ,
          φ (a / (a + b + c), (a + b) / (a + b + c)) ∂μC ∂μB ∂μA =
        ∫⁻ a in Ioi (0 : ℝ), gammaPDF a₁ 1 a *
          ∫⁻ b : ℝ, ∫⁻ c : ℝ, φ (a / (a + b + c), (a + b) / (a + b + c)) ∂μC ∂μB ∂volume from
      hgamma_int a₁ _ hm_b]
    refine setLIntegral_congr_fun measurableSet_Ioi fun a ha ↦ ?_
    have ha0 : 0 < a := ha
    have hm_b_a : Measurable (fun b : ℝ ↦
        gammaPDF a₂ 1 b * ∫⁻ c : ℝ, φ (a / (a + b + c), (a + b) / (a + b + c)) ∂μC) :=
      (TauCeti.Probability.measurable_gammaPDF a₂ 1).mul
        (hm_c.comp (measurable_const.prodMk measurable_id))
    rw [show ∫⁻ b : ℝ, ∫⁻ c : ℝ, φ (a / (a + b + c), (a + b) / (a + b + c)) ∂μC ∂μB =
          ∫⁻ b in Ioi (0 : ℝ), gammaPDF a₂ 1 b *
            ∫⁻ c : ℝ, φ (a / (a + b + c), (a + b) / (a + b + c)) ∂μC ∂volume from
        hgamma_int a₂ _ (hm_c.comp (measurable_const.prodMk measurable_id)),
      ← lintegral_const_mul _ hm_b_a]
    refine setLIntegral_congr_fun measurableSet_Ioi fun b hb ↦ ?_
    have hb0 : 0 < b := hb
    have hm_c_ab : Measurable (fun c : ℝ ↦
        gammaPDF a₃ 1 c * φ (a / (a + b + c), (a + b) / (a + b + c))) :=
      (TauCeti.Probability.measurable_gammaPDF a₃ 1).mul
        (hmeas_map.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    rw [show ∫⁻ c : ℝ, φ (a / (a + b + c), (a + b) / (a + b + c)) ∂μC =
          ∫⁻ c in Ioi (0 : ℝ), gammaPDF a₃ 1 c *
            φ (a / (a + b + c), (a + b) / (a + b + c)) ∂volume from
        hgamma_int a₃ _ (hmeas_map.comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_id))),
      ← lintegral_const_mul _ hm_c_ab,
      ← lintegral_const_mul _ (hm_c_ab.const_mul _)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun c hc ↦ ?_
    have hc0 : 0 < c := hc
    rw [gammaPDF, gammaPDF, gammaPDF,
      gammaPDFReal_of_nonneg ha0.le, gammaPDFReal_of_nonneg hb0.le, gammaPDFReal_of_nonneg hc0.le,
      show a₁ - 1 = ((i - 1 : ℕ) : ℝ) by dsimp [a₁]; rw [Nat.cast_sub hi, Nat.cast_one],
      show a₂ - 1 = ((i * (s - 1) - 1 : ℕ) : ℝ) by
        dsimp [a₂]; rw [Nat.cast_sub ha₂_nat, Nat.cast_one]]
    simp only [Real.rpow_natCast, Real.one_rpow, one_div, one_mul]
    rw [← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    have hexp : Real.exp (-a) * Real.exp (-b) * Real.exp (-c) = Real.exp (-(a + b + c)) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    calc (Real.Gamma a₁)⁻¹ * a ^ (i - 1) * Real.exp (-a) *
          ((Real.Gamma a₂)⁻¹ * b ^ (i * (s - 1) - 1) * Real.exp (-b)) *
          ((Real.Gamma a₃)⁻¹ * c ^ (i - 1) * Real.exp (-c))
        = K * a ^ (i - 1) * b ^ (i * (s - 1) - 1) * c ^ (i - 1) *
            (Real.exp (-a) * Real.exp (-b) * Real.exp (-c)) := by dsimp [K]; ring
      _ = K * a ^ (i - 1) * b ^ (i * (s - 1) - 1) * c ^ (i - 1) *
            Real.exp (-(a + b + c)) := by rw [hexp]
  rw [hrew_abc]
  have hstep1 :
      (∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), ∫⁻ c in Ioi (0 : ℝ),
        ENNReal.ofReal (K * a ^ (i - 1) * b ^ (i * (s - 1) - 1) * c ^ (i - 1) *
          Real.exp (-(a + b + c))) * φ (a / (a + b + c), (a + b) / (a + b + c))
        ∂volume ∂volume ∂volume) =
      ∫⁻ a in Ioi (0 : ℝ), ∫⁻ v in Ioo (0 : ℝ) 1, ∫⁻ b in Ioi (0 : ℝ),
        ENNReal.ofReal (K * a ^ (i - 1) * b ^ (i * (s - 1) - 1) *
          (a + b) ^ i * (1 - v) ^ (i - 1) / v ^ (i + 1) * Real.exp (-((a + b) / v))) *
          φ (a * v / (a + b), v) ∂volume ∂volume ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun a ha ↦ ?_
    have hsub1 : ∀ b ∈ Ioi (0 : ℝ),
        (∫⁻ c in Ioi (0 : ℝ),
          ENNReal.ofReal (K * a ^ (i - 1) * b ^ (i * (s - 1) - 1) * c ^ (i - 1) *
            Real.exp (-(a + b + c))) * φ (a / (a + b + c), (a + b) / (a + b + c)) ∂volume) =
        ∫⁻ v in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (K * a ^ (i - 1) * b ^ (i * (s - 1) - 1) *
            (a + b) ^ i * (1 - v) ^ (i - 1) / v ^ (i + 1) * Real.exp (-((a + b) / v))) *
            φ (a * v / (a + b), v) ∂volume := by
      intro b hb
      have hab : 0 < a + b := add_pos ha hb
      rw [lintegral_Ioi_eq_Ioo_ratio hab]
      refine setLIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
      have hv0 : 0 < v := hv.1
      have hv1 : 0 < 1 - v := sub_pos.mpr hv.2
      have hsum_eq : a + b + (a + b) * (1 - v) / v = (a + b) / v := by field_simp [hv0.ne']; ring
      have hc1 : a / (a + b + (a + b) * (1 - v) / v) = a * v / (a + b) := by
        rw [hsum_eq]; field_simp [hv0.ne', hab.ne']
      have hc2 : (a + b) / (a + b + (a + b) * (1 - v) / v) = v := by
        rw [hsum_eq]; field_simp [hv0.ne', hab.ne']
      rw [hc1, hc2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [div_pow, mul_pow, ← Nat.sub_add_cancel hi, pow_succ]
      field_simp [hv0.ne']
      simp only [add_sub_cancel, Nat.add_sub_cancel, mul_one, pow_succ]
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hsub1]
    refine lintegral_lintegral_swap ?_
    refine ((ENNReal.measurable_ofReal.comp (by fun_prop)).mul
      (hφ.comp (((measurable_const.mul measurable_snd).div
        (measurable_const.add measurable_fst)).prodMk measurable_snd))).aemeasurable
  rw [hstep1]
  have hstep2 :
      (∫⁻ a in Ioi (0 : ℝ), ∫⁻ v in Ioo (0 : ℝ) 1, ∫⁻ b in Ioi (0 : ℝ),
        ENNReal.ofReal (K * a ^ (i - 1) * b ^ (i * (s - 1) - 1) *
          (a + b) ^ i * (1 - v) ^ (i - 1) / v ^ (i + 1) * Real.exp (-((a + b) / v))) *
          φ (a * v / (a + b), v) ∂volume ∂volume ∂volume) =
      ∫⁻ v in Ioo (0 : ℝ) 1, ∫⁻ u in Ioo (0 : ℝ) v, ∫⁻ a in Ioi (0 : ℝ),
        ENNReal.ofReal (K * u ^ (i - 1) * (v - u) ^ (i * (s - 1) - 1) * (1 - v) ^ (i - 1) *
          (a ^ sampleSize i s / u ^ (sampleSize i s + 1) * Real.exp (-(a / u)))) *
          φ (u, v) ∂volume ∂volume ∂volume := by
    have h1 :
        (∫⁻ a in Ioi (0 : ℝ), ∫⁻ v in Ioo (0 : ℝ) 1, ∫⁻ b in Ioi (0 : ℝ),
          ENNReal.ofReal (K * a ^ (i - 1) * b ^ (i * (s - 1) - 1) *
            (a + b) ^ i * (1 - v) ^ (i - 1) / v ^ (i + 1) * Real.exp (-((a + b) / v))) *
            φ (a * v / (a + b), v) ∂volume ∂volume ∂volume) =
        ∫⁻ a in Ioi (0 : ℝ), ∫⁻ v in Ioo (0 : ℝ) 1, ∫⁻ u in Ioo (0 : ℝ) v,
          ENNReal.ofReal (K * u ^ (i - 1) * (v - u) ^ (i * (s - 1) - 1) * (1 - v) ^ (i - 1) *
            (a ^ sampleSize i s / u ^ (sampleSize i s + 1) * Real.exp (-(a / u)))) *
            φ (u, v) ∂volume ∂volume ∂volume := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun a ha ↦ ?_
      refine setLIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
      have ha0 : 0 < a := ha
      have hv0 : 0 < v := hv.1
      have hv1 : 0 < 1 - v := sub_pos.mpr hv.2
      rw [lintegral_Ioi_eq_Ioo_ratio ha0]
      let f_uv : ℝ → ℝ := fun u ↦ u / v
      have hf_deriv : ∀ u ∈ Ioo (0 : ℝ) v, HasDerivWithinAt f_uv v⁻¹ (Ioo 0 v) u := fun u _ ↦
        one_div v ▸ ((hasDerivAt_id u).div_const v).hasDerivWithinAt
      have hf_mono : MonotoneOn f_uv (Ioo (0 : ℝ) v) := fun _ _ _ _ h12 ↦
        div_le_div_of_nonneg_right h12 hv0.le
      have hf_img : f_uv '' Ioo (0 : ℝ) v = Ioo (0 : ℝ) 1 := by
        ext t
        simp only [Set.mem_image, Set.mem_Ioo, f_uv]
        exact ⟨fun ⟨u, ⟨hu0, huv⟩, hut⟩ ↦
            ⟨hut ▸ div_pos hu0 hv0, hut ▸ (div_lt_one hv0).mpr huv⟩,
          fun ⟨ht0, ht1⟩ ↦ ⟨t * v, ⟨mul_pos ht0 hv0, (mul_lt_iff_lt_one_left hv0).mpr ht1⟩,
            mul_div_cancel_right₀ t hv0.ne'⟩⟩
      rw [← hf_img, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
        measurableSet_Ioo hf_deriv hf_mono]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hu0 : 0 < u := hu.1
      have huv : 0 < v - u := sub_pos.mpr hu.2
      have harg : a * (1 - u / v) / (u / v) = a * (v - u) / u := by
        field_simp [hu0.ne', hv0.ne']
      have hsum_eq : a + a * (v - u) / u = a * v / u := by field_simp [hu0.ne']; ring
      have hcoord : a * v / (a + a * (v - u) / u) = u := by
        rw [hsum_eq]; field_simp [hu0.ne', ha0.ne', hv0.ne']
      have hexp_arg : (a + a * (v - u) / u) / v = a / u := by
        rw [hsum_eq]; field_simp [hu0.ne', hv0.ne']
      rw [harg, hcoord, hexp_arg, ← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hv0.le), ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      have hp1 : i - 1 + (i * (s - 1) - 1) + i + 1 = sampleSize i s := by
        rw [sampleSize_def]
        have : i * (s - 1) + i = i * s := by
          calc i * (s - 1) + i = i * (s - 1 + 1) := by ring
          _ = i * s := by rw [Nat.sub_add_cancel (by omega)]
        have : i * s + i = i * (s + 1) := by ring
        omega
      have hp2 : i * (s - 1) - 1 + i + 2 + (i - 1) = sampleSize i s + 1 := by omega
      have ha_pow : a ^ (i - 1) * a ^ (i * (s - 1) - 1) * a ^ i * a = a ^ sampleSize i s := by
        rw [← hp1, pow_add, pow_add, pow_add, pow_one]
      have hu_pow : u ^ (i * (s - 1) - 1) * u ^ i * u ^ 2 * u ^ (i - 1) =
          u ^ (sampleSize i s + 1) := by
        rw [← hp2, pow_add, pow_add, pow_add]
      have hv_pow : v ^ i * v = v ^ (i + 1) := by rw [pow_succ]
      dsimp only [f_uv]
      rw [hsum_eq, div_pow, div_pow, div_pow, ← ha_pow, ← hu_pow, ← hv_pow, mul_pow, mul_pow]
      field_simp [ha0.ne', hu0.ne', hv0.ne']
    rw [h1]
    let S : Set (ℝ × ℝ × ℝ) := {p | p.2.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2.2 ∈ Ioo (0 : ℝ) p.2.1}
    let Ψ : ℝ × ℝ × ℝ → ℝ≥0∞ := S.indicator fun p ↦
      ENNReal.ofReal (K * p.2.2 ^ (i - 1) * (p.2.1 - p.2.2) ^ (i * (s - 1) - 1) *
        (1 - p.2.1) ^ (i - 1) *
        (p.1 ^ sampleSize i s / p.2.2 ^ (sampleSize i s + 1) * Real.exp (-(p.1 / p.2.2)))) *
        φ (p.2.2, p.2.1)
    have hS_meas : MeasurableSet S :=
      (measurableSet_Ioo.preimage measurable_snd.fst).inter
        ((measurableSet_lt measurable_const measurable_snd.snd).inter
          (measurableSet_lt measurable_snd.snd measurable_snd.fst))
    have hΨ_meas : Measurable Ψ := Measurable.indicator
      ((ENNReal.measurable_ofReal.comp (by fun_prop)).mul
        (hφ.comp (measurable_snd.snd.prodMk measurable_snd.fst))) hS_meas
    have hΨ_mem : ∀ (a v u : ℝ), v ∈ Ioo (0 : ℝ) 1 → u ∈ Ioo (0 : ℝ) v →
        Ψ (a, v, u) =
          ENNReal.ofReal (K * u ^ (i - 1) * (v - u) ^ (i * (s - 1) - 1) * (1 - v) ^ (i - 1) *
            (a ^ sampleSize i s / u ^ (sampleSize i s + 1) * Real.exp (-(a / u)))) *
            φ (u, v) := fun a v u hv hu ↦ by
      dsimp only [Ψ]
      exact indicator_of_mem (show (a, v, u) ∈ S from ⟨hv, hu⟩) _
    have hΨ_nmem : ∀ (a v u : ℝ), ¬(v ∈ Ioo (0 : ℝ) 1 ∧ u ∈ Ioo (0 : ℝ) v) →
        Ψ (a, v, u) = 0 := fun a v u hnot ↦ by
      dsimp only [Ψ]
      exact indicator_of_notMem hnot _
    have hswap1 :
        (∫⁻ a in Ioi (0 : ℝ), ∫⁻ v in Ioo (0 : ℝ) 1, ∫⁻ u in Ioo (0 : ℝ) v,
          ENNReal.ofReal (K * u ^ (i - 1) * (v - u) ^ (i * (s - 1) - 1) * (1 - v) ^ (i - 1) *
            (a ^ sampleSize i s / u ^ (sampleSize i s + 1) * Real.exp (-(a / u)))) *
            φ (u, v) ∂volume ∂volume ∂volume) =
        ∫⁻ a in Ioi (0 : ℝ), ∫⁻ v : ℝ, ∫⁻ u : ℝ, Ψ (a, v, u) ∂volume ∂volume ∂volume := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun a _ ↦ ?_
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun v ↦ ?_
      by_cases hv : v ∈ Ioo (0 : ℝ) 1
      · rw [indicator_of_mem hv, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun u ↦ ?_
        by_cases hu : u ∈ Ioo (0 : ℝ) v
        · rw [indicator_of_mem hu, hΨ_mem a v u hv hu]
        · rw [indicator_of_notMem hu, hΨ_nmem a v u fun h ↦ hu h.2]
      · rw [indicator_of_notMem hv]
        simp_rw [fun u ↦ hΨ_nmem a v u fun h ↦ hv h.1]
        simp
    have hΨ_qu : Measurable (fun q : ℝ × ℝ ↦ ∫⁻ u : ℝ, Ψ (q.1, q.2, u) ∂volume) :=
      (hΨ_meas.comp (measurable_fst.fst.prodMk
        (measurable_fst.snd.prodMk measurable_snd))).lintegral_prod_right'
    rw [hswap1, lintegral_lintegral_swap hΨ_qu.aemeasurable,
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun v ↦ ?_
    have hΨ_v : Measurable (Function.uncurry fun a u : ℝ ↦ Ψ (a, v, u)) :=
      hΨ_meas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    rw [lintegral_lintegral_swap hΨ_v.aemeasurable]
    by_cases hv : v ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hv, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ Ioo (0 : ℝ) v
      · rw [indicator_of_mem hu]
        refine setLIntegral_congr_fun measurableSet_Ioi fun a _ ↦ hΨ_mem a v u hv hu
      · rw [indicator_of_notMem hu]
        simp_rw [fun a ↦ hΨ_nmem a v u fun h ↦ hu h.2]
        simp
    · rw [indicator_of_notMem hv]
      simp_rw [fun u a ↦ hΨ_nmem a v u fun h ↦ hv h.1]
      simp
  rw [hstep2]
  have hswap_uv :
      (∫⁻ v in Ioo (0 : ℝ) 1, ∫⁻ u in Ioo (0 : ℝ) v, ∫⁻ a in Ioi (0 : ℝ),
        ENNReal.ofReal (K * u ^ (i - 1) * (v - u) ^ (i * (s - 1) - 1) * (1 - v) ^ (i - 1) *
          (a ^ sampleSize i s / u ^ (sampleSize i s + 1) * Real.exp (-(a / u)))) *
          φ (u, v) ∂volume ∂volume ∂volume) =
      ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo u 1, ∫⁻ a in Ioi (0 : ℝ),
        ENNReal.ofReal (K * u ^ (i - 1) * (v - u) ^ (i * (s - 1) - 1) * (1 - v) ^ (i - 1) *
          (a ^ sampleSize i s / u ^ (sampleSize i s + 1) * Real.exp (-(a / u)))) *
          φ (u, v) ∂volume ∂volume ∂volume := by
    let T_uv : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ q.1 < q.2 ∧ q.2 < 1}
    let Φ : ℝ × ℝ → ℝ≥0∞ := T_uv.indicator fun q ↦
      ∫⁻ a in Ioi (0 : ℝ),
        ENNReal.ofReal (K * q.1 ^ (i - 1) * (q.2 - q.1) ^ (i * (s - 1) - 1) *
          (1 - q.2) ^ (i - 1) *
          (a ^ sampleSize i s / q.1 ^ (sampleSize i s + 1) * Real.exp (-(a / q.1)))) *
          φ (q.1, q.2)
    have hT_meas : MeasurableSet T_uv :=
      (measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_lt measurable_fst measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_const))
    have hΦ_inner_meas : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
        ENNReal.ofReal (K * p.1.1 ^ (i - 1) * (p.1.2 - p.1.1) ^ (i * (s - 1) - 1) *
          (1 - p.1.2) ^ (i - 1) *
          (p.2 ^ sampleSize i s / p.1.1 ^ (sampleSize i s + 1) * Real.exp (-(p.2 / p.1.1)))) *
          φ (p.1.1, p.1.2)) :=
      (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
        (hφ.comp (measurable_fst.fst.prodMk measurable_fst.snd))
    have hΦ_meas : Measurable Φ :=
      Measurable.indicator hΦ_inner_meas.lintegral_prod_right' hT_meas
    have hΦ_mem : ∀ (u v : ℝ), 0 < u → u < v → v < 1 →
        Φ (u, v) = ∫⁻ a in Ioi (0 : ℝ),
          ENNReal.ofReal (K * u ^ (i - 1) * (v - u) ^ (i * (s - 1) - 1) * (1 - v) ^ (i - 1) *
            (a ^ sampleSize i s / u ^ (sampleSize i s + 1) * Real.exp (-(a / u)))) *
            φ (u, v) := fun u v hu0 huv hv1 ↦ by
      dsimp only [Φ]
      exact indicator_of_mem (show (u, v) ∈ T_uv from ⟨hu0, huv, hv1⟩) _
    have hΦ_nmem : ∀ (u v : ℝ), ¬(0 < u ∧ u < v ∧ v < 1) → Φ (u, v) = 0 := fun u v hnot ↦ by
      dsimp only [Φ]
      exact indicator_of_notMem hnot _
    have hL :
        (∫⁻ v in Ioo (0 : ℝ) 1, ∫⁻ u in Ioo (0 : ℝ) v, ∫⁻ a in Ioi (0 : ℝ),
          ENNReal.ofReal (K * u ^ (i - 1) * (v - u) ^ (i * (s - 1) - 1) * (1 - v) ^ (i - 1) *
            (a ^ sampleSize i s / u ^ (sampleSize i s + 1) * Real.exp (-(a / u)))) *
            φ (u, v) ∂volume ∂volume ∂volume) =
        ∫⁻ v : ℝ, ∫⁻ u : ℝ, Φ (u, v) ∂volume ∂volume := by
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun v ↦ ?_
      by_cases hv : v ∈ Ioo (0 : ℝ) 1
      · rw [indicator_of_mem hv, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun u ↦ ?_
        by_cases hu : u ∈ Ioo (0 : ℝ) v
        · rw [indicator_of_mem hu, hΦ_mem u v hu.1 hu.2 hv.2]
        · rw [indicator_of_notMem hu, hΦ_nmem u v fun h ↦ hu ⟨h.1, h.2.1⟩]
      · rw [indicator_of_notMem hv]
        simp_rw [fun u ↦ hΦ_nmem u v fun h ↦ hv ⟨lt_trans h.1 h.2.1, h.2.2⟩]
        simp
    have hR :
        (∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo u 1, ∫⁻ a in Ioi (0 : ℝ),
          ENNReal.ofReal (K * u ^ (i - 1) * (v - u) ^ (i * (s - 1) - 1) * (1 - v) ^ (i - 1) *
            (a ^ sampleSize i s / u ^ (sampleSize i s + 1) * Real.exp (-(a / u)))) *
            φ (u, v) ∂volume ∂volume ∂volume) =
        ∫⁻ u : ℝ, ∫⁻ v : ℝ, Φ (u, v) ∂volume ∂volume := by
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ Ioo (0 : ℝ) 1
      · rw [indicator_of_mem hu, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun v ↦ ?_
        by_cases hv : v ∈ Ioo u 1
        · rw [indicator_of_mem hv, hΦ_mem u v hu.1 hv.1 hv.2]
        · rw [indicator_of_notMem hv, hΦ_nmem u v fun h ↦ hv ⟨h.2.1, h.2.2⟩]
      · rw [indicator_of_notMem hu]
        simp_rw [fun v ↦ hΦ_nmem u v fun h ↦ hu ⟨h.1, lt_trans h.2.1 h.2.2⟩]
        simp
    have hΦ_swap_meas : Measurable (Function.uncurry fun v u : ℝ ↦ Φ (u, v)) :=
      hΦ_meas.comp (measurable_snd.prodMk measurable_fst)
    rw [hL, hR, lintegral_lintegral_swap hΦ_swap_meas.aemeasurable]
  rw [hswap_uv]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  refine setLIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
  have hu0 : 0 < u := hu.1
  have huv : 0 < v - u := sub_pos.mpr hv.1
  have hv1 : 0 < 1 - v := sub_pos.mpr hv.2
  let f₃ : ℝ → ℝ := fun w ↦ w * u
  have hf₃_deriv : ∀ w ∈ Ioi (0 : ℝ), HasDerivWithinAt f₃ u (Ioi 0) w := fun w _ ↦ by
    simpa [f₃] using ((hasDerivAt_id w).mul_const u).hasDerivWithinAt
  have hf₃_mono : MonotoneOn f₃ (Ioi (0 : ℝ)) := fun _ _ _ _ h12 ↦
    mul_le_mul_of_nonneg_right h12 hu0.le
  have hf₃_img : f₃ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext a
    simp only [Set.mem_image, Set.mem_Ioi, f₃]
    exact ⟨fun ⟨w, hw, hwa⟩ ↦ hwa ▸ mul_pos hw hu0,
      fun ha ↦ ⟨a / u, div_pos ha hu0, div_mul_cancel₀ a hu0.ne'⟩⟩
  rw [← hf₃_img, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    measurableSet_Ioi hf₃_deriv hf₃_mono]
  have hrew3 :
      (∫⁻ w in Ioi (0 : ℝ),
        ENNReal.ofReal u *
          (ENNReal.ofReal (K * u ^ (i - 1) * (v - u) ^ (i * (s - 1) - 1) * (1 - v) ^ (i - 1) *
            ((w * u) ^ sampleSize i s / u ^ (sampleSize i s + 1) * Real.exp (-(w * u / u)))) *
            φ (u, v)) ∂volume) =
      ENNReal.ofReal (K * u ^ (i - 1) * (v - u) ^ (i * (s - 1) - 1) * (1 - v) ^ (i - 1)) *
        φ (u, v) *
        ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ sampleSize i s * Real.exp (-w)) ∂volume := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
    have hw0 : 0 < w := hw
    have hw_exp : -(w * u / u) = -w := by field_simp [hu0.ne']
    have hw_pow : (w * u) ^ sampleSize i s / u ^ (sampleSize i s + 1) * u = w ^ sampleSize i s := by
      rw [mul_pow, pow_succ]; field_simp [hu0.ne']
    rw [← mul_assoc, ← ENNReal.ofReal_mul hu0.le,
      mul_comm (ENNReal.ofReal (K * u ^ (i - 1) * (v - u) ^ (i * (s - 1) - 1) * (1 - v) ^ (i - 1)))
        (φ (u, v)),
      mul_assoc (φ (u, v)), ← ENNReal.ofReal_mul (by positivity), mul_comm (φ (u, v))]
    congr 2
    rw [hw_exp]
    calc u * (K * u ^ (i - 1) * (v - u) ^ (i * (s - 1) - 1) * (1 - v) ^ (i - 1) *
          ((w * u) ^ sampleSize i s / u ^ (sampleSize i s + 1) * Real.exp (-w)))
        = K * u ^ (i - 1) * (v - u) ^ (i * (s - 1) - 1) * (1 - v) ^ (i - 1) *
            ((w * u) ^ sampleSize i s / u ^ (sampleSize i s + 1) * u * Real.exp (-w)) := by ring
      _ = K * u ^ (i - 1) * (v - u) ^ (i * (s - 1) - 1) * (1 - v) ^ (i - 1) *
            (w ^ sampleSize i s * Real.exp (-w)) := by rw [hw_pow]
  rw [hrew3]
  have hfact_int := lintegral_rpow_nat_mul_exp_neg_Ioi (m := sampleSize i s + 1) (by omega)
  rw [Nat.add_sub_cancel] at hfact_int
  rw [hfact_int, mul_comm _ (ENNReal.ofReal ((sampleSize i s).factorial : ℝ)), ← mul_assoc,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 2
  have hg1 : Real.Gamma a₁ = ((i - 1).factorial : ℝ) := by
    have : ((i - 1 : ℕ) : ℝ) + 1 = a₁ := by
      dsimp [a₁]; rw [Nat.cast_sub hi, Nat.cast_one, sub_add_cancel]
    rw [← this, Real.Gamma_nat_eq_factorial]
  have hg2 : Real.Gamma a₂ = ((i * (s - 1) - 1).factorial : ℝ) := by
    have : ((i * (s - 1) - 1 : ℕ) : ℝ) + 1 = a₂ := by
      dsimp [a₂]; rw [Nat.cast_sub ha₂_nat, Nat.cast_one, sub_add_cancel]
    rw [← this, Real.Gamma_nat_eq_factorial]
  rw [bivariateOrderStatPDF_def]; dsimp [K, a₃]; rw [hg1, hg2]; ring

private abbrev gammaTripleLaw (s : ℕ) : Measure (ℝ × ℝ × ℝ) :=
  (gammaMeasure 1 1).prod ((gammaMeasure ((s - 1 : ℕ) : ℝ) 1).prod (gammaMeasure 1 1))

private def gammaSampleVec (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![p.1, p.2.1, p.2.2]

private lemma measurable_gammaSampleVec : Measurable gammaSampleVec := by
  unfold gammaSampleVec
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun j ↦ ?_)
  fin_cases j <;>
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail] <;>
    fun_prop

private lemma map_add_prod_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [AddMonoid α] [AddMonoid β] [MeasurableAdd₂ α] [MeasurableAdd₂ β]
    (μ₁ ν₁ : Measure α) (μ₂ ν₂ : Measure β)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    ((μ₁.prod μ₂).prod (ν₁.prod ν₂)).map
      (fun q : (α × β) × (α × β) ↦ (q.1.1 + q.2.1, q.1.2 + q.2.2)) =
    (μ₁ ∗ ν₁).prod (μ₂ ∗ ν₂) := by
  let f : (α × β) × (α × β) → α × β := fun q ↦ (q.1.1 + q.2.1, q.1.2 + q.2.2)
  have hf : Measurable f := (measurable_fst.fst.add measurable_snd.fst).prodMk
    (measurable_fst.snd.add measurable_snd.snd)
  have _ : IsProbabilityMeasure (((μ₁.prod μ₂).prod (ν₁.prod ν₂)).map f) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  have hfst_meas : Measurable ((f ⁻¹' (s ×ˢ t)).indicator (1 : (α × β) × (α × β) → ℝ≥0∞)) :=
    measurable_const.indicator (hf (hs.prod ht))
  have hs_meas : Measurable (fun p : α × α ↦ s.indicator (1 : α → ℝ≥0∞) (p.1 + p.2)) :=
    (measurable_const.indicator hs).comp measurable_add
  have ht_meas : Measurable (fun p : β × β ↦ t.indicator (1 : β → ℝ≥0∞) (p.1 + p.2)) :=
    (measurable_const.indicator ht).comp measurable_add
  rw [Measure.map_apply hf (hs.prod ht), ← lintegral_indicator_one (hf (hs.prod ht)),
    lintegral_prod _ hfst_meas.aemeasurable]
  have h_in : ∀ x : α × β,
      ∫⁻ y : α × β, (f ⁻¹' (s ×ˢ t)).indicator 1 (x, y) ∂(ν₁.prod ν₂) =
      (∫⁻ y₁, s.indicator 1 (x.1 + y₁) ∂ν₁) * (∫⁻ y₂, t.indicator 1 (x.2 + y₂) ∂ν₂) := fun x ↦ by
    rw [lintegral_prod (fun y : α × β ↦ (f ⁻¹' (s ×ˢ t)).indicator 1 (x, y))
      (hfst_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable]
    simp_rw [show ∀ y₁ y₂, (f ⁻¹' (s ×ˢ t)).indicator (1 : (α × β) × (α × β) → ℝ≥0∞)
        (x, (y₁, y₂)) = s.indicator 1 (x.1 + y₁) * t.indicator 1 (x.2 + y₂) from fun y₁ y₂ ↦ by
          by_cases h1 : x.1 + y₁ ∈ s <;> by_cases h2 : x.2 + y₂ ∈ t <;> simp [f, h1, h2]]
    have h1_in :
        (∫⁻ y₁ : α, ∫⁻ y₂ : β, s.indicator 1 (x.1 + y₁) * t.indicator 1 (x.2 + y₂) ∂ν₂ ∂ν₁) =
        ∫⁻ y₁ : α, s.indicator 1 (x.1 + y₁) * ∫⁻ y₂ : β, t.indicator 1 (x.2 + y₂) ∂ν₂ ∂ν₁ :=
      lintegral_congr fun y₁ ↦
        lintegral_const_mul _ (ht_meas.comp (measurable_const.prodMk measurable_id))
    have h_x1 : Measurable (fun y₁ : α ↦ s.indicator (1 : α → ℝ≥0∞) (x.1 + y₁)) :=
      hs_meas.comp (measurable_const.prodMk measurable_id)
    rw [h1_in, lintegral_mul_const _ h_x1]
  have hs_int_meas : Measurable (fun x₁ : α ↦ ∫⁻ y₁, s.indicator 1 (x₁ + y₁) ∂ν₁) :=
    hs_meas.lintegral_prod_right'
  have ht_int_meas : Measurable (fun x₂ : β ↦ ∫⁻ y₂, t.indicator 1 (x₂ + y₂) ∂ν₂) :=
    ht_meas.lintegral_prod_right'
  have hx1_meas : Measurable (fun x : α × β ↦ ∫⁻ y₁, s.indicator 1 (x.1 + y₁) ∂ν₁) :=
    hs_int_meas.comp measurable_fst
  have hx2_meas : Measurable (fun x : α × β ↦ ∫⁻ y₂, t.indicator 1 (x.2 + y₂) ∂ν₂) :=
    ht_int_meas.comp measurable_snd
  simp_rw [h_in]
  rw [lintegral_prod (fun x : α × β ↦
      (∫⁻ y₁, s.indicator 1 (x.1 + y₁) ∂ν₁) * (∫⁻ y₂, t.indicator 1 (x.2 + y₂) ∂ν₂))
    (hx1_meas.mul hx2_meas).aemeasurable]
  have h1_out :
      (∫⁻ x₁ : α, ∫⁻ x₂ : β,
        (∫⁻ y₁, s.indicator 1 (x₁ + y₁) ∂ν₁) * (∫⁻ y₂, t.indicator 1 (x₂ + y₂) ∂ν₂) ∂μ₂ ∂μ₁) =
      ∫⁻ x₁ : α,
        (∫⁻ y₁, s.indicator 1 (x₁ + y₁) ∂ν₁) * ∫⁻ x₂ : β, ∫⁻ y₂, t.indicator 1 (x₂ + y₂) ∂ν₂ ∂μ₂
        ∂μ₁ :=
    lintegral_congr fun x₁ ↦ lintegral_const_mul _ ht_int_meas
  rw [h1_out, lintegral_mul_const _ hs_int_meas, Measure.conv, Measure.conv,
    Measure.map_apply measurable_add hs, Measure.map_apply measurable_add ht,
    ← lintegral_indicator_one (measurable_add hs), ← lintegral_indicator_one (measurable_add ht),
    lintegral_prod (fun z : α × α ↦ ((fun p : α × α ↦ p.1 + p.2) ⁻¹' s).indicator 1 z)
      hs_meas.aemeasurable,
    lintegral_prod (fun z : β × β ↦ ((fun p : β × β ↦ p.1 + p.2) ⁻¹' t).indicator 1 z)
      ht_meas.aemeasurable]
  rfl

private lemma map_add_triple_prod (μ₁ μ₂ μ₃ ν₁ ν₂ ν₃ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] [IsProbabilityMeasure ν₃] :
    ((μ₁.prod (μ₂.prod μ₃)).prod (ν₁.prod (ν₂.prod ν₃))).map
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
        (q.1.1 + q.2.1, q.1.2.1 + q.2.2.1, q.1.2.2 + q.2.2.2)) =
    (μ₁ ∗ ν₁).prod ((μ₂ ∗ ν₂).prod (μ₃ ∗ ν₃)) := by
  have h23 : (μ₂.prod μ₃) ∗ (ν₂.prod ν₃) = (μ₂ ∗ ν₂).prod (μ₃ ∗ ν₃) :=
    map_add_prod_prod μ₂ ν₂ μ₃ ν₃
  have h123 : ((μ₁.prod (μ₂.prod μ₃)).prod (ν₁.prod (ν₂.prod ν₃))).map
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
          (q.1.1 + q.2.1, (q.1.2 : ℝ × ℝ) + (q.2.2 : ℝ × ℝ))) =
      (μ₁ ∗ ν₁).prod ((μ₂.prod μ₃) ∗ (ν₂.prod ν₃)) :=
    map_add_prod_prod μ₁ ν₁ (μ₂.prod μ₃) (ν₂.prod ν₃)
  rw [← h23]
  exact h123

private lemma map_sum_gammaSampleVec {i s : ℕ} (hi : 1 ≤ i) (hs : 2 ≤ s) :
    (Measure.infinitePi fun _ : ℕ ↦ gammaTripleLaw s).map
      (fun ξ : ℕ → ℝ × ℝ × ℝ ↦
        let S := ∑ k ∈ Finset.range i, gammaSampleVec (ξ k)
        (S 0, S 1, S 2)) =
    (gammaMeasure (i : ℝ) 1).prod
      ((gammaMeasure ((i * (s - 1) : ℕ) : ℝ) 1).prod (gammaMeasure (i : ℝ) 1)) := by
  let _ : IsProbabilityMeasure (gammaMeasure (1 : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  let _ : IsProbabilityMeasure (gammaMeasure ((s - 1 : ℕ) : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr (by omega)) zero_lt_one
  let _ : IsProbabilityMeasure (gammaTripleLaw s) := inferInstance
  let P_G : Measure (ℕ → ℝ × ℝ × ℝ) := Measure.infinitePi fun _ : ℕ ↦ gammaTripleLaw s
  let T : ℕ → (ℕ → ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun m ξ ↦
    (∑ k ∈ Finset.range m, (ξ k).1,
     ∑ k ∈ Finset.range m, (ξ k).2.1,
     ∑ k ∈ Finset.range m, (ξ k).2.2)
  have hsum_apply : ∀ (n : ℕ) (f : ℕ → EuclideanSpace ℝ (Fin 3)) (j : Fin 3),
      (∑ k ∈ Finset.range n, f k) j = ∑ k ∈ Finset.range n, f k j := fun n f j ↦ by
    induction n with
    | zero => simp
    | succ d ih => simp [Finset.sum_range_succ, ih]
  rw [show (fun ξ : ℕ → ℝ × ℝ × ℝ ↦
      let S := ∑ k ∈ Finset.range i, gammaSampleVec (ξ k)
      (S 0, S 1, S 2)) = T i by
    ext ξ <;> simp [T, hsum_apply, gammaSampleVec]]
  induction i, hi using Nat.le_induction with
  | base =>
    rw [show T 1 = fun ξ : ℕ → ℝ × ℝ × ℝ ↦ ξ 0 by ext ξ <;> simp [T], Nat.cast_one, one_mul]
    exact Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ gammaTripleLaw s) 0
  | succ m hm1 ih =>
    let I : Set ℕ := Set.Iio m
    have hdisj : Disjoint I ({m} : Set ℕ) := Set.disjoint_singleton_right.mpr (by simp [I])
    have hind_dom := TauCeti.Probability.indepFun_domRestrict_infinitePi
      (fun _ : ℕ ↦ gammaTripleLaw s) hdisj
    let g_fin : (I → ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun f ↦
      (∑ k ∈ (Finset.range m).attach, (f ⟨k.1, Finset.mem_range.mp k.2⟩).1,
       ∑ k ∈ (Finset.range m).attach, (f ⟨k.1, Finset.mem_range.mp k.2⟩).2.1,
       ∑ k ∈ (Finset.range m).attach, (f ⟨k.1, Finset.mem_range.mp k.2⟩).2.2)
    have hind_pair : IndepFun (T m) (fun ξ : ℕ → ℝ × ℝ × ℝ ↦ ξ m) P_G := by
      have hcomp := hind_dom.comp (by fun_prop : Measurable g_fin)
        (measurable_pi_apply (⟨m, Set.mem_singleton m⟩ : ({m} : Set ℕ)))
      have hcomp_eq : (g_fin ∘ fun ξ : ℕ → ℝ × ℝ × ℝ ↦ I.domRestrict ξ) = T m := by
        ext ξ
        · simp only [Function.comp_apply, g_fin, T, Set.domRestrict_apply]
          exact Finset.sum_attach (Finset.range m) (fun k ↦ (ξ k).1)
        · simp only [Function.comp_apply, g_fin, T, Set.domRestrict_apply]
          exact Finset.sum_attach (Finset.range m) (fun k ↦ (ξ k).2.1)
        · simp only [Function.comp_apply, g_fin, T, Set.domRestrict_apply]
          exact Finset.sum_attach (Finset.range m) (fun k ↦ (ξ k).2.2)
      rwa [hcomp_eq] at hcomp
    have hprod_map : P_G.map (fun ξ ↦ (T m ξ, ξ m)) =
        (P_G.map (T m)).prod (P_G.map (fun ξ ↦ ξ m)) :=
      (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        (by fun_prop : Measurable (T m)).aemeasurable
        (measurable_pi_apply m).aemeasurable).mp hind_pair
    have _ : IsProbabilityMeasure (gammaMeasure (m : ℝ) 1) :=
      isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hm1) zero_lt_one
    have _ : IsProbabilityMeasure (gammaMeasure ((m * (s - 1) : ℕ) : ℝ) 1) :=
      isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr (Nat.mul_pos hm1 (by omega))) zero_lt_one
    rw [show T (m + 1) = (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
          (q.1.1 + q.2.1, q.1.2.1 + q.2.2.1, q.1.2.2 + q.2.2.2)) ∘ (fun ξ ↦ (T m ξ, ξ m)) by
        ext ξ <;> simp [T, Finset.sum_range_succ],
      ← Measure.map_map (by fun_prop) (by fun_prop), hprod_map, ih,
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ gammaTripleLaw s) m,
      map_add_triple_prod,
      TauCeti.Probability.gammaMeasure_conv_gammaMeasure
        (Nat.cast_pos.mpr hm1) zero_lt_one zero_lt_one,
      TauCeti.Probability.gammaMeasure_conv_gammaMeasure
        (Nat.cast_pos.mpr (Nat.mul_pos hm1 (by omega))) (Nat.cast_pos.mpr (by omega)) zero_lt_one,
      show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by rw [Nat.cast_add, Nat.cast_one],
      show ((m * (s - 1) : ℕ) : ℝ) + ((s - 1 : ℕ) : ℝ) = (((m + 1) * (s - 1) : ℕ) : ℝ) by
        rw [← Nat.cast_add, Nat.add_mul, one_mul]]

private lemma monotoneOn_logLogisticQuantile {α : ℝ} (hα : 0 < α) :
    MonotoneOn (fun u : ℝ ↦ (u / (1 - u)) ^ (1 / α)) (Ioo (0 : ℝ) 1) := by
  intro u hu v hv huv
  refine Real.rpow_le_rpow (div_nonneg hu.1.le (sub_nonneg.mpr hu.2.le)) ?_
    (one_div_nonneg.mpr hα.le)
  rw [div_le_div_iff₀ (sub_pos.mpr hu.2) (sub_pos.mpr hv.2)]
  nlinarith [hu.1, hv.1, hu.2, hv.2]

private lemma lintegral_logOrderStatRatio_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} (hα : 0 < α)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hlaw : P.map (X 0) = logLogisticMeasure 1 α)
    {i s : ℕ} (hi : 1 ≤ i) (hs : 2 ≤ s)
    {E : Set ℝ} (hE : MeasurableSet E) :
    (∫⁻ ω, {ω | α * logOrderStatRatio i s (prefixTuple X (sampleSize i s) ω) ∈ E}.indicator
      (1 : Ω → ℝ≥0∞) ω ∂P) =
    ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo u 1,
      ENNReal.ofReal (bivariateOrderStatPDF i s u v) *
        E.indicator 1 (Real.log v + Real.log (1 - u) - Real.log u - Real.log (1 - v))
      ∂volume ∂volume := by
  let Q_LL : ℝ → ℝ := fun u ↦ (u / (1 - u)) ^ (1 / α)
  have hQ_meas : Measurable Q_LL := by fun_prop
  let g : ℝ × ℝ → ℝ≥0∞ := fun p ↦ E.indicator 1 (α * Real.log (p.2 / p.1))
  have hg : Measurable g :=
    (measurable_const.indicator hE).comp
      (measurable_const.mul (Real.measurable_log.comp (measurable_snd.div measurable_fst)))
  have hrew : ∀ ω : Ω,
      {ω | α * logOrderStatRatio i s (prefixTuple X (sampleSize i s) ω) ∈ E}.indicator
        (1 : Ω → ℝ≥0∞) ω =
      g (lowerOrderStat i s (prefixTuple X (sampleSize i s) ω),
         upperOrderStat i s (prefixTuple X (sampleSize i s) ω)) := fun ω ↦ by
    dsimp only [g]
    simp_rw [logOrderStatRatio_def]
    simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
  simp_rw [hrew]
  rw [lintegral_bivariate_quantile_orderStat hQ_meas (monotoneOn_logLogisticQuantile hα)
    (logLogisticMeasure_eq_map_uniformMeasure hα) hindep hident hmeas hlaw hi hs hg]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  refine setLIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
  congr 2
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hv0 : 0 < v := lt_trans hu0 hv.1
  have hv1 : 0 < 1 - v := sub_pos.mpr hv.2
  dsimp only [g, Q_LL]
  rw [← Real.div_rpow (div_nonneg hv0.le hv1.le) (div_nonneg hu0.le hu1.le),
    Real.log_rpow (div_pos (div_pos hv0 hv1) (div_pos hu0 hu1))]
  have h1 : α * ((1 / α) * Real.log (v / (1 - v) / (u / (1 - u)))) =
      Real.log (v / (1 - v) / (u / (1 - u))) := by field_simp [hα.ne']
  rw [h1, Real.log_div (div_pos hv0 hv1).ne' (div_pos hu0 hu1).ne',
    Real.log_div hv0.ne' hv1.ne', Real.log_div hu0.ne' hu1.ne']
  ring

private lemma lintegral_logGammaRatioFun_eq {i s : ℕ} (hi : 1 ≤ i) (hs : 2 ≤ s)
    {E : Set ℝ} (hE : MeasurableSet E) :
    (∫⁻ ξ : ℕ → ℝ × ℝ × ℝ,
      {ξ : ℕ → ℝ × ℝ × ℝ | logGammaRatioFun ((i : ℝ)⁻¹ • ∑ k ∈ Finset.range i,
        WithLp.toLp 2 ![ξ k |>.1, (ξ k).2.1, (ξ k).2.2]) ∈ E}.indicator
        (1 : (ℕ → ℝ × ℝ × ℝ) → ℝ≥0∞) ξ ∂(Measure.infinitePi fun _ : ℕ ↦ gammaTripleLaw s)) =
    ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo u 1,
      ENNReal.ofReal (bivariateOrderStatPDF i s u v) *
        E.indicator 1 (Real.log v + Real.log (1 - u) - Real.log u - Real.log (1 - v))
      ∂volume ∂volume := by
  let _ : IsProbabilityMeasure (gammaMeasure (1 : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  let _ : IsProbabilityMeasure (gammaMeasure ((s - 1 : ℕ) : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr (by omega)) zero_lt_one
  let _ : IsProbabilityMeasure (gammaMeasure (i : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hi) zero_lt_one
  let _ : IsProbabilityMeasure (gammaMeasure ((i * (s - 1) : ℕ) : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr (Nat.mul_pos hi (by omega))) zero_lt_one
  let ψ : ℝ × ℝ × ℝ → ℝ≥0∞ := fun p ↦
    E.indicator 1 (logGammaRatioFun ((i : ℝ)⁻¹ • gammaSampleVec p))
  have hψ : Measurable ψ :=
    (measurable_const.indicator hE).comp (measurable_logGammaRatioFun.comp
      ((measurable_const_smul (i : ℝ)⁻¹).comp measurable_gammaSampleVec))
  let T_i : (ℕ → ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun ξ ↦
    let S := ∑ k ∈ Finset.range i, gammaSampleVec (ξ k)
    (S 0, S 1, S 2)
  have hT_meas : Measurable T_i := by
    have hS : Measurable (fun ξ : ℕ → ℝ × ℝ × ℝ ↦ ∑ k ∈ Finset.range i, gammaSampleVec (ξ k)) :=
      Finset.measurable_sum _ fun k _ ↦ measurable_gammaSampleVec.comp (measurable_pi_apply k)
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).measurable.comp hS).prodMk
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).measurable.comp hS).prodMk
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).measurable.comp hS))
  have hrew : ∀ ξ : ℕ → ℝ × ℝ × ℝ,
      {ξ : ℕ → ℝ × ℝ × ℝ | logGammaRatioFun ((i : ℝ)⁻¹ • ∑ k ∈ Finset.range i,
        WithLp.toLp 2 ![ξ k |>.1, (ξ k).2.1, (ξ k).2.2]) ∈ E}.indicator
        (1 : (ℕ → ℝ × ℝ × ℝ) → ℝ≥0∞) ξ =
      ψ (T_i ξ) := by
    intro ξ; dsimp only [ψ, T_i, gammaSampleVec]
    have hvec : WithLp.toLp 2
        ![(∑ k ∈ Finset.range i, WithLp.toLp 2 ![ξ k |>.1, (ξ k).2.1, (ξ k).2.2]) 0,
          (∑ k ∈ Finset.range i, WithLp.toLp 2 ![ξ k |>.1, (ξ k).2.1, (ξ k).2.2]) 1,
          (∑ k ∈ Finset.range i, WithLp.toLp 2 ![ξ k |>.1, (ξ k).2.1, (ξ k).2.2]) 2] =
        ∑ k ∈ Finset.range i, WithLp.toLp 2 ![ξ k |>.1, (ξ k).2.1, (ξ k).2.2] := by
      ext j; fin_cases j <;> simp
    rw [hvec]; rfl
  simp_rw [hrew]
  rw [← lintegral_map hψ hT_meas, map_sum_gammaSampleVec hi hs]
  let μABC := (gammaMeasure (i : ℝ) 1).prod
    ((gammaMeasure ((i * (s - 1) : ℕ) : ℝ) 1).prod (gammaMeasure (i : ℝ) 1))
  let φ : ℝ × ℝ → ℝ≥0∞ := fun q ↦
    E.indicator 1 (Real.log q.2 + Real.log (1 - q.1) - Real.log q.1 - Real.log (1 - q.2))
  have hae_pos : ∀ᵐ p : ℝ × ℝ × ℝ ∂μABC, 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 := by
    have ha1 : ∀ᵐ a ∂gammaMeasure (i : ℝ) 1, 0 < a := ae_pos_gammaMeasure _ _
    have ha23 : ∀ᵐ q : ℝ × ℝ ∂((gammaMeasure ((i * (s - 1) : ℕ) : ℝ) 1).prod
        (gammaMeasure (i : ℝ) 1)), 0 < q.1 ∧ 0 < q.2 :=
      ae_mem_prod_Ioi_gammaMeasure
    rw [ae_iff] at ha1 ha23 ⊢
    have hsub : {p : ℝ × ℝ × ℝ | ¬(0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2)} ⊆
        ({a : ℝ | ¬(0 < a)} ×ˢ univ) ∪ (univ ×ˢ {q : ℝ × ℝ | ¬(0 < q.1 ∧ 0 < q.2)}) := by
      rintro ⟨a, b, c⟩ hnot
      simp only [mem_union, mem_prod, mem_ofPred_eq, mem_univ, and_true, true_and] at hnot ⊢
      by_cases ha : 0 < a
      · right; exact fun h ↦ hnot ⟨ha, h.1, h.2⟩
      · left; exact ha
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, ha1, zero_mul]
    · rw [Measure.prod_prod, ha23, mul_zero]
  have hi_pos : (0 : ℝ) < (i : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hi)
  have hae_eq :
      ψ =ᵐ[μABC] fun p : ℝ × ℝ × ℝ ↦
        φ (p.1 / (p.1 + p.2.1 + p.2.2), (p.1 + p.2.1) / (p.1 + p.2.1 + p.2.2)) := by
    filter_upwards [hae_pos] with p ⟨hp1, hp2, hp3⟩
    dsimp only [ψ, φ, gammaSampleVec]
    rw [logGammaRatioFun_smul_of_pos hi_pos hp1 hp2 hp3,
      logGammaRatioFun_eq_beta_ratio hp1 hp2 hp3]
  rw [lintegral_congr_ae hae_eq]
  exact lintegral_gamma_triple_ratio hi hs (by fun_prop)

/-- Exact finite-sample equality in distribution between `α * log(X_{(is, n)} / X_{(i, n)})` for
i.i.d. `Log-Logistic(α; 0, 1)` random variables `X` and `g(i⁻¹ • ∑_{k < i} Y_k)` where `Y_k` are
i.i.d. `Gamma(1, 1) × Gamma(s - 1, 1) × Gamma(1, 1)` random vectors in
`EuclideanSpace ℝ (Fin 3)`. -/
theorem map_mul_logOrderStatRatio_eq_map_gamma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} (hα : 0 < α)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hlaw : P.map (X 0) = logLogisticMeasure 1 α)
    {i s : ℕ} (hi : 1 ≤ i) (hs : 2 ≤ s) :
    P.map (fun ω ↦ α * logOrderStatRatio i s (prefixTuple X (sampleSize i s) ω)) =
      (Measure.infinitePi fun _ : ℕ ↦
        (gammaMeasure 1 1).prod
          ((gammaMeasure ((s - 1 : ℕ) : ℝ) 1).prod (gammaMeasure 1 1))).map
        (fun ξ : ℕ → ℝ × ℝ × ℝ ↦
          logGammaRatioFun ((i : ℝ)⁻¹ • ∑ k ∈ Finset.range i,
            WithLp.toLp 2 ![ξ k |>.1, (ξ k).2.1, (ξ k).2.2])) := by
  have hmeas_lhs : Measurable (fun ω ↦
      α * logOrderStatRatio i s (prefixTuple X (sampleSize i s) ω)) :=
    measurable_const.mul (measurable_logOrderStatRatio_prefixTuple hmeas i s)
  have hmeas_rhs : Measurable (fun ξ : ℕ → ℝ × ℝ × ℝ ↦
      logGammaRatioFun ((i : ℝ)⁻¹ • ∑ k ∈ Finset.range i,
        WithLp.toLp 2 ![ξ k |>.1, (ξ k).2.1, (ξ k).2.2])) :=
    measurable_logGammaRatioFun.comp ((measurable_const_smul (i : ℝ)⁻¹).comp
      (Finset.measurable_sum _ fun k _ ↦ measurable_gammaSampleVec.comp (measurable_pi_apply k)))
  ext E hE
  rw [Measure.map_apply hmeas_lhs hE, Measure.map_apply hmeas_rhs hE,
    ← lintegral_indicator_one (hmeas_lhs hE), ← lintegral_indicator_one (hmeas_rhs hE)]
  exact (lintegral_logOrderStatRatio_eq hα hindep hident hmeas hlaw hi hs hE).trans
    (lintegral_logGammaRatioFun_eq hi hs hE).symm

end BetaGammaRepresentation

end Papers.arxiv_2007_14842
