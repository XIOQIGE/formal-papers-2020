/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Dung Trinh, Khanh Duy Trinh, "Beta
   Laguerre processes in a high temperature regime", arXiv:2004.14613,
   https://arxiv.org/abs/2004.14613, DOI: https://doi.org/10.1016/j.spa.2021.03.002. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.DiracProba
public import Papers.arxiv_2004_14613.LimitingEquationReduction
public import Papers.arxiv_2004_14613.TricomiStieltjes

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stationary Equilibrium and Non-Vacuity Witnesses for `SatisfiesBetaLaguerreLimitingEq`

Constructs unconditional intended-domain witnesses (both stationary equilibrium and negative
counterexample witnesses) for the weak-form high-temperature $\beta$-Laguerre limiting
integro-differential equation `Papers.arxiv_2004_14613.SatisfiesBetaLaguerreLimitingEq` under
standard Lean axioms:

1. **Generator-interaction stationarity of $\nu_{\alpha, c}$ on exponential basis functions**:
   differentiating the Laplace–Volterra equation `laplace_volterra_laguerreEquilibriumMeasure` on
   $(0, \infty)$ and applying Fubini's theorem to the integral representation of `dividedDiff`
   shows `limitingEqOperator α c (laguerreEquilibriumMeasure α c hα hc) (expBasis j) = 0` for all
   $\alpha > 0$, $c > 0$, and $j \in \mathbb{N}$.
2. **Stationary equilibrium flow witness**: combining basis stationarity with the countable
   Weierstrass–cutoff reduction `satisfiesBetaLaguerreLimitingEq_of_expBasis` shows that the
   constant flow `t ↦ laguerreEquilibriumMeasure α c hα hc` satisfies
   `SatisfiesBetaLaguerreLimitingEq α c T` for every horizon $T \in \mathbb{R}$.
3. **Stationary complex Stieltjes transform differential equation on
   $\mathbb{C} \setminus \mathbb{R}$**:
   applying `hasDerivAt_resolventTransform_of_limitingEq` to the constant $\nu_{\alpha, c}$ flow
   proves that $S(z) = \int (x - z)^{-1}\,d\nu_{\alpha, c}(x)$ satisfies
   $S(z) + (2 + z - \alpha) S'(z) + z S''(z) + c (S(z)^2 + 2 z S(z) S'(z)) = 0$ for all
   $z \in \mathbb{C}$ with $\mathrm{Im}\,z \ne 0$.
4. **Sharp Dirac point-mass negative witness**: evaluating against `expBasis 0` shows that the
   constant Dirac flow `t ↦ MeasureTheory.diracProba 0` satisfies
   `SatisfiesBetaLaguerreLimitingEq α c T` ($T > 0$) if and only if $\alpha + c = 0$, and in
   particular fails to satisfy the limiting equation whenever $\alpha + c \ne 0$ (including the
   entire high-temperature parameter regime $\alpha > 0$, $c \ge 0$).

## Main declarations

* `Papers.arxiv_2004_14613.limitingEqOperator_laguerreEquilibriumMeasure_expBasis`
* `Papers.arxiv_2004_14613.satisfiesBetaLaguerreLimitingEq_const_laguerreEquilibriumMeasure`
* `Papers.arxiv_2004_14613.resolventTransform_stationary_pde_laguerreEquilibriumMeasure`
* `Papers.arxiv_2004_14613.not_satisfiesBetaLaguerreLimitingEq_const_diracProba_zero`
* `Papers.arxiv_2004_14613.satisfiesBetaLaguerreLimitingEq_const_diracProba_zero_iff`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2004.14613`), Section 1 (Equation (5), lines 219–223),
Section 3.2 (Remark 3.1 Stieltjes transform PDE, lines 399–409), and Subsection 3.4
(lines 647–688, stationarity of the equilibrium measure $\nu_{\alpha, c}$).
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2004_14613

/-! ### Section 1: Real Laplace Transform Calculus on `[0, ∞)`-Supported Probability Measures -/

section LaplaceCalculus

private def laplaceReal (ν : Measure ℝ) (s : ℝ) : ℝ :=
  ∫ x : ℝ, Real.exp (-s * x) ∂ν

private lemma integrable_exp_neg_mul_of_ae_nonneg {ν : ProbabilityMeasure ℝ}
    (hν : ∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun x : ℝ ↦ Real.exp (-s * x)) (ν : Measure ℝ) := by
  refine (integrable_const (1 : ℝ)).mono'
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable ?_
  filter_upwards [hν] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (by nlinarith)

private lemma abs_laplaceReal_le_one {ν : ProbabilityMeasure ℝ}
    (hν : ∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x) {s : ℝ} (hs : 0 ≤ s) :
    |laplaceReal (ν : Measure ℝ) s| ≤ 1 := by
  have hnn : 0 ≤ laplaceReal (ν : Measure ℝ) s :=
    integral_nonneg fun _ ↦ (Real.exp_pos _).le
  rw [abs_of_nonneg hnn]
  calc laplaceReal (ν : Measure ℝ) s
      ≤ ∫ _ : ℝ, (1 : ℝ) ∂(ν : Measure ℝ) := by
        refine integral_mono_ae (integrable_exp_neg_mul_of_ae_nonneg hν hs) (integrable_const 1) ?_
        filter_upwards [hν] with x hx
        exact Real.exp_le_one_iff.mpr (by nlinarith)
    _ = 1 := by simp [integral_const, probReal_univ]

private lemma continuousOn_laplaceReal {ν : ProbabilityMeasure ℝ}
    (hν : ∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x) :
    ContinuousOn (laplaceReal (ν : Measure ℝ)) (Ici 0) :=
  continuousOn_of_dominated (bound := fun _ ↦ (1 : ℝ))
    (fun s _ ↦ (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (fun s (hs : 0 ≤ s) ↦ by
      filter_upwards [hν] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by nlinarith))
    (integrable_const 1)
    (Filter.Eventually.of_forall fun x ↦
      (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousOn)

private lemma hasDerivAt_laplaceReal {ν : ProbabilityMeasure ℝ}
    (hν : ∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : ℝ ↦ -x * Real.exp (-s * x)) (ν : Measure ℝ) ∧
      HasDerivAt (laplaceReal (ν : Measure ℝ))
        (∫ x : ℝ, -x * Real.exp (-s * x) ∂(ν : Measure ℝ)) s ∧
      |deriv (laplaceReal (ν : Measure ℝ)) s| ≤ s⁻¹ := by
  let r : ℝ := s / 2
  have hr : 0 < r := half_pos hs
  have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (ν : Measure ℝ))
    (F := fun u x ↦ Real.exp (-u * x)) (F' := fun u x ↦ -x * Real.exp (-u * x))
    (bound := fun _ ↦ r⁻¹) (Ioi_mem_nhds (half_lt_self hs))
    (Filter.Eventually.of_forall fun u ↦ (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (integrable_exp_neg_mul_of_ae_nonneg hν hs.le)
    (continuous_id.neg.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).aestronglyMeasurable
    (by
      filter_upwards [hν] with x hx u (hu : r < u)
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hx, abs_of_pos (Real.exp_pos _)]
      exact (mul_exp_neg_le_inv (lt_trans hr hu)).trans (inv_anti₀ hr hu.le))
    (integrable_const _)
    (Filter.Eventually.of_forall fun x u _ ↦ by
      have hlin : HasDerivAt (fun w : ℝ ↦ -w * x) (-x) u := by
        simpa using (hasDerivAt_id u).neg.mul_const x
      exact hlin.exp.congr_deriv (by ring))
  have hderL : HasDerivAt (laplaceReal (ν : Measure ℝ))
      (∫ x : ℝ, -x * Real.exp (-s * x) ∂(ν : Measure ℝ)) s := hder.2
  refine ⟨hder.1, hderL, ?_⟩
  rw [hderL.deriv]
  calc |∫ x : ℝ, -x * Real.exp (-s * x) ∂(ν : Measure ℝ)|
      ≤ ∫ x : ℝ, |-x * Real.exp (-s * x)| ∂(ν : Measure ℝ) := abs_integral_le_integral_abs
    _ ≤ ∫ _ : ℝ, s⁻¹ ∂(ν : Measure ℝ) := by
        refine integral_mono_ae hder.1.abs (integrable_const _) ?_
        filter_upwards [hν] with x hx
        rw [abs_mul, abs_neg, abs_of_nonneg hx, abs_of_pos (Real.exp_pos _)]
        exact mul_exp_neg_le_inv hs
    _ = s⁻¹ := by simp [integral_const, probReal_univ]

private lemma continuousOn_deriv_laplaceReal {ν : ProbabilityMeasure ℝ}
    (hν : ∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x) :
    ContinuousOn (deriv (laplaceReal (ν : Measure ℝ))) (Ioi 0) := by
  intro s₀ (hs₀ : 0 < s₀)
  let r : ℝ := s₀ / 2
  have hr : 0 < r := half_pos hs₀
  have hcont_int : ContinuousOn
      (fun s : ℝ ↦ ∫ x : ℝ, -x * Real.exp (-s * x) ∂(ν : Measure ℝ)) (Ici r) :=
    continuousOn_of_dominated (bound := fun _ ↦ r⁻¹)
      (fun s _ ↦ (continuous_id.neg.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable)
      (fun s (hs : r ≤ s) ↦ by
        filter_upwards [hν] with x hx
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hx, abs_of_pos (Real.exp_pos _)]
        exact (mul_exp_neg_le_inv (lt_of_lt_of_le hr hs)).trans (inv_anti₀ hr hs))
      (integrable_const _)
      (Filter.Eventually.of_forall fun x ↦ (continuous_const.mul
        (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))).continuousOn)
  have hcongr : ContinuousOn (deriv (laplaceReal (ν : Measure ℝ))) (Ici r) :=
    hcont_int.congr fun s (hs : r ≤ s) ↦
      (hasDerivAt_laplaceReal hν (lt_of_lt_of_le hr hs)).2.1.deriv
  exact (hcongr.continuousAt (Ici_mem_nhds (half_lt_self hs₀))).continuousWithinAt

private lemma setIntegral_Ioo_scale {g : ℝ → ℝ} {s : ℝ} (hs : 0 < s) :
    ∫ u in Ioo (0 : ℝ) s, g u = s * ∫ θ in Ioo (0 : ℝ) 1, g (s * θ) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.le,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have h := intervalIntegral.integral_comp_mul_left g (a := 0) (b := 1) (c := s) hs.ne'
  rw [mul_zero, mul_one, smul_eq_mul] at h
  have h2 := congrArg (s * ·) h; field_simp [hs.ne'] at h2 ⊢; linarith

private lemma hasDerivAt_setIntegral_Ioo_laplaceReal {ν : ProbabilityMeasure ℝ}
    (hν : ∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s ↦ ∫ u in Ioo (0 : ℝ) s, laplaceReal (ν : Measure ℝ) u)
      (laplaceReal (ν : Measure ℝ) r) r := by
  let L := laplaceReal (ν : Measure ℝ)
  have hL_cont := continuousOn_laplaceReal hν
  have hsub : Set.uIcc 0 r ⊆ Ici 0 := by rw [Set.uIcc_of_le hr.le]; exact Icc_subset_Ici_self
  have hftc : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, L u) (L r) r :=
    intervalIntegral.integral_hasDerivAt_right (hL_cont.mono hsub).intervalIntegrable
      ((hL_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi r hr)
      (hL_cont.continuousAt (Ici_mem_nhds hr))
  refine hftc.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with s (hs : 0 < s)
  rw [intervalIntegral.integral_of_le hs.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma hasDerivAt_convolution_laplaceReal {ν : ProbabilityMeasure ℝ}
    (hν : ∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x) {r : ℝ} (hr : 0 < r) :
    let L := laplaceReal (ν : Measure ℝ)
    HasDerivAt (fun s ↦ ∫ u in Ioo (0 : ℝ) s, L u * L (s - u))
      (∫ θ in Ioo (0 : ℝ) 1, (L (r * θ) * L (r * (1 - θ)) +
        r * θ * deriv L (r * θ) * L (r * (1 - θ)) +
        r * (1 - θ) * L (r * θ) * deriv L (r * (1 - θ)))) r := by
  intro L
  have hL_cont := continuousOn_laplaceReal hν
  have hdL_cont := continuousOn_deriv_laplaceReal hν
  have hvol01 : volume (Ioo (0 : ℝ) 1) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  let r₀ : ℝ := r / 2
  have hr₀ : 0 < r₀ := half_pos hr
  have hscale_der (w τ : ℝ) (hw : 0 < w) (hτ : 0 < τ) :
      HasDerivAt (fun ζ : ℝ ↦ L (ζ * τ)) (τ * deriv L (w * τ)) w ∧
        |τ * deriv L (w * τ)| ≤ w⁻¹ := by
    obtain ⟨-, hderL, hbdL⟩ := hasDerivAt_laplaceReal hν (mul_pos hw hτ)
    have hlin : HasDerivAt (fun ζ : ℝ ↦ ζ * τ) τ w := by simpa using (hasDerivAt_id w).mul_const τ
    have hderL' : HasDerivAt L (deriv L (w * τ)) (w * τ) := by rw [hderL.deriv]; exact hderL
    have hcomp : HasDerivAt (L ∘ fun ζ : ℝ ↦ ζ * τ) (deriv L (w * τ) * τ) w := hderL'.comp w hlin
    refine ⟨hcomp.congr_deriv (mul_comm _ _), ?_⟩
    rw [abs_mul, abs_of_pos hτ]
    calc τ * |deriv L (w * τ)|
        ≤ τ * (w * τ)⁻¹ := mul_le_mul_of_nonneg_left hbdL hτ.le
      _ = w⁻¹ := by field_simp [hτ.ne', hw.ne']
  have hcL1 (w : ℝ) (hw : 0 ≤ w) : ContinuousOn (fun θ : ℝ ↦ L (w * θ)) (Ioo 0 1) :=
    hL_cont.comp (continuous_const.mul continuous_id).continuousOn
      fun θ hθ ↦ mul_nonneg hw hθ.1.le
  have hcL2 (w : ℝ) (hw : 0 ≤ w) : ContinuousOn (fun θ : ℝ ↦ L (w * (1 - θ))) (Ioo 0 1) :=
    hL_cont.comp (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
      fun θ hθ ↦ mul_nonneg hw (sub_nonneg.mpr hθ.2.le)
  have hcdL1 : ContinuousOn (fun θ : ℝ ↦ deriv L (r * θ)) (Ioo 0 1) :=
    hdL_cont.comp (continuous_const.mul continuous_id).continuousOn
      fun θ hθ ↦ mul_pos hr hθ.1
  have hcdL2 : ContinuousOn (fun θ : ℝ ↦ deriv L (r * (1 - θ))) (Ioo 0 1) :=
    hdL_cont.comp (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
      fun θ hθ ↦ mul_pos hr (sub_pos.mpr hθ.2)
  let F : ℝ → ℝ → ℝ := fun w θ ↦ L (w * θ) * L (w * (1 - θ))
  let F' : ℝ → ℝ → ℝ := fun w θ ↦
    θ * deriv L (w * θ) * L (w * (1 - θ)) + (1 - θ) * L (w * θ) * deriv L (w * (1 - θ))
  have hFr_int : Integrable (F r) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := hvol01)).mono'
      (((hcL1 r hr.le).mul (hcL2 r hr.le)).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (abs_laplaceReal_le_one hν (mul_nonneg hr.le hθ.1.le))
      (abs_laplaceReal_le_one hν (mul_nonneg hr.le (sub_nonneg.mpr hθ.2.le)))
      (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hF'_meas : AEStronglyMeasurable (F' r) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (((continuousOn_id.mul hcdL1).mul (hcL2 r hr.le)).add
      (((continuousOn_const.sub continuousOn_id).mul (hcL1 r hr.le)).mul
        hcdL2)).aestronglyMeasurable measurableSet_Ioo
  have hJ_der := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (F := F) (F' := F') (bound := fun _ ↦ 2 * r₀⁻¹)
    (Ioi_mem_nhds (half_lt_self hr))
    (by
      filter_upwards [Ioi_mem_nhds (half_lt_self hr)] with w (hw : r₀ < w)
      have hw0 : 0 ≤ w := (lt_trans hr₀ hw).le
      exact ((hcL1 w hw0).mul (hcL2 w hw0)).aestronglyMeasurable measurableSet_Ioo)
    hFr_int
    hF'_meas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ w (hw : r₀ < w)
      have hw_pos : 0 < w := lt_trans hr₀ hw
      have hb1 := ((hscale_der w θ hw_pos hθ.1).2).trans (inv_anti₀ hr₀ hw.le)
      have hb2 := ((hscale_der w (1 - θ) hw_pos (sub_pos.mpr hθ.2)).2).trans (inv_anti₀ hr₀ hw.le)
      have hL1 := abs_laplaceReal_le_one hν (mul_nonneg hw_pos.le hθ.1.le)
      have hL2 := abs_laplaceReal_le_one hν (mul_nonneg hw_pos.le (sub_nonneg.mpr hθ.2.le))
      dsimp only [F']
      rw [Real.norm_eq_abs]
      calc |θ * deriv L (w * θ) * L (w * (1 - θ)) +
              (1 - θ) * L (w * θ) * deriv L (w * (1 - θ))|
          ≤ |θ * deriv L (w * θ)| * |L (w * (1 - θ))| +
              |L (w * θ)| * |(1 - θ) * deriv L (w * (1 - θ))| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul (θ * deriv L (w * θ)),
              show (1 - θ) * L (w * θ) * deriv L (w * (1 - θ)) =
                L (w * θ) * ((1 - θ) * deriv L (w * (1 - θ))) by ring,
              abs_mul (L (w * θ))]
        _ ≤ r₀⁻¹ * 1 + 1 * r₀⁻¹ := add_le_add
            (mul_le_mul hb1 hL2 (abs_nonneg _) (by positivity))
            (mul_le_mul hL1 hb2 (abs_nonneg _) zero_le_one)
        _ = 2 * r₀⁻¹ := by ring)
    (integrableOn_const (hs := hvol01))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ w (hw : r₀ < w)
      have hw_pos : 0 < w := lt_trans hr₀ hw
      exact ((hscale_der w θ hw_pos hθ.1).1.mul
        (hscale_der w (1 - θ) hw_pos (sub_pos.mpr hθ.2)).1).congr_deriv (by dsimp [F']; ring))
  have hprod : HasDerivAt (fun s : ℝ ↦ s * ∫ θ in Ioo (0 : ℝ) 1, F s θ)
      (1 * (∫ θ in Ioo (0 : ℝ) 1, F r θ) + r * ∫ θ in Ioo (0 : ℝ) 1, F' r θ) r :=
    (hasDerivAt_id r).mul hJ_der.2
  have hsum_eq : 1 * (∫ θ in Ioo (0 : ℝ) 1, F r θ) + r * (∫ θ in Ioo (0 : ℝ) 1, F' r θ) =
      ∫ θ in Ioo (0 : ℝ) 1, (L (r * θ) * L (r * (1 - θ)) +
        r * θ * deriv L (r * θ) * L (r * (1 - θ)) +
        r * (1 - θ) * L (r * θ) * deriv L (r * (1 - θ))) := by
    rw [one_mul, ← integral_const_mul, ← integral_add hFr_int (hJ_der.1.const_mul r)]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    dsimp only [F, F']; ring
  rw [hsum_eq] at hprod
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with s (hs : 0 < s)
  rw [setIntegral_Ioo_scale (g := fun u ↦ L u * L (s - u)) hs]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
  dsimp only [F]; congr 2; ring

end LaplaceCalculus

/-! ### Section 2: Generator and Divided-Difference Identities on `expBasis` -/

section ExpBasisIdentities

private lemma linear_term_expBasis_eq {ν : ProbabilityMeasure ℝ}
    (hν : ∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x) (α : ℝ) (j : ℕ) :
    let r : ℝ := ((j + 1 : ℕ) : ℝ)
    let L := laplaceReal (ν : Measure ℝ)
    ∫ x, (α * deriv (expBasis j) x - x * deriv (expBasis j) x +
        x * deriv (deriv (expBasis j)) x) ∂(ν : Measure ℝ) =
      r * (-α * L r - (1 + r) * deriv L r) := by
  intro r L
  have hr : 0 < r := by positivity
  have hint0 := integrable_exp_neg_mul_of_ae_nonneg hν hr.le
  obtain ⟨hint1, hderL, -⟩ := hasDerivAt_laplaceReal hν hr
  have hcongr : ∫ x, (α * deriv (expBasis j) x - x * deriv (expBasis j) x +
        x * deriv (deriv (expBasis j)) x) ∂(ν : Measure ℝ) =
      ∫ x, ((-α * r) * Real.exp (-r * x) +
        (-r * (1 + r)) * (-x * Real.exp (-r * x))) ∂(ν : Measure ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [hν] with x hx
    rw [deriv_expBasis_of_nonneg hx, deriv_deriv_expBasis_of_nonneg hx]
    dsimp only [r]; ring
  rw [hcongr, integral_add (hint0.const_mul _) (hint1.const_mul _),
    integral_const_mul, integral_const_mul, ← hderL.deriv]
  change (-α * r) * L r + (-r * (1 + r)) * deriv L r = r * (-α * L r - (1 + r) * deriv L r)
  ring

private lemma interaction_term_expBasis_eq {ν : ProbabilityMeasure ℝ}
    (hν : ∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x) (j : ℕ) :
    let r : ℝ := ((j + 1 : ℕ) : ℝ)
    let L := laplaceReal (ν : Measure ℝ)
    ∫ x, ∫ y, dividedDiff (fun u ↦ u * deriv (expBasis j) u)
        (fun u ↦ u * deriv (deriv (expBasis j)) u + deriv (expBasis j) u) x y
        ∂(ν : Measure ℝ) ∂(ν : Measure ℝ) =
      -r * ∫ θ in Ioo (0 : ℝ) 1, (L (r * θ) * L (r * (1 - θ)) +
        r * θ * deriv L (r * θ) * L (r * (1 - θ)) +
        r * (1 - θ) * L (r * θ) * deriv L (r * (1 - θ))) := by
  intro r L
  have hr : 0 < r := by positivity
  rcases isBoundedC2LinearWeighted_expBasis j with ⟨hcd, -, ⟨C1, hC1⟩, -, -, ⟨Cx2, hCx2⟩⟩
  let g : ℝ → ℝ := fun u ↦ u * deriv (expBasis j) u
  have hg_cd : ContDiff ℝ 1 g :=
    contDiff_id.mul (hcd : ContDiff ℝ ((1 : ℕ) + 1) (expBasis j)).deriv'
  have hg_deriv : deriv g = fun u ↦ u * deriv (deriv (expBasis j)) u + deriv (expBasis j) u :=
    funext (deriv_mul_deriv_of_contDiff hcd)
  have hdg_cont : Continuous (deriv g) := hg_cd.continuous_deriv le_rfl
  let M : ℝ := Cx2 + C1
  have hdg_bdd (u : ℝ) : |deriv g u| ≤ M := by
    rw [hg_deriv]; exact (abs_add_le _ _).trans (add_le_add (hCx2 u) (hC1 u))
  let ρ : Measure (ℝ × ℝ) := (ν : Measure ℝ).prod (ν : Measure ℝ)
  let ν01 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have : IsFiniteMeasure ν01 :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let K : (ℝ × ℝ) → ℝ → ℝ := fun p θ ↦ deriv g (p.2 + θ * (p.1 - p.2))
  have hK_cont : Continuous (Function.uncurry K) :=
    hdg_cont.comp ((continuous_snd.comp continuous_fst).add
      (continuous_snd.mul ((continuous_fst.comp continuous_fst).sub
        (continuous_snd.comp continuous_fst))))
  have hK_int : Integrable (Function.uncurry K) (ρ.prod ν01) :=
    Integrable.of_bound hK_cont.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun _ ↦ by
        simpa [Function.uncurry, K, Real.norm_eq_abs] using hdg_bdd _)
  have hker_int : Integrable (fun p : ℝ × ℝ ↦ dividedDiff g (deriv g) p.1 p.2) ρ :=
    Integrable.of_bound (continuous_dividedDiff_of_contDiff hg_cd).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun p ↦ by
        simpa [Real.norm_eq_abs] using abs_dividedDiff_le hg_cd hdg_bdd p.1 p.2)
  have hstep1 : ∫ x, ∫ y, dividedDiff g
        (fun u ↦ u * deriv (deriv (expBasis j)) u + deriv (expBasis j) u) x y
        ∂(ν : Measure ℝ) ∂(ν : Measure ℝ) =
      ∫ θ in Ioo (0 : ℝ) 1, ∫ p : ℝ × ℝ, K p θ ∂ρ := by
    rw [← hg_deriv, ← integral_prod _ hker_int]
    have hfun : (fun p : ℝ × ℝ ↦ dividedDiff g (deriv g) p.1 p.2) =
        fun p : ℝ × ℝ ↦ ∫ θ, K p θ ∂ν01 := funext fun p ↦ by
      rw [dividedDiff_eq_integral_deriv hg_cd p.1 p.2, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [hfun]; exact integral_integral_swap hK_int
  rw [hstep1, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hrθ : 0 < r * θ := mul_pos hr hθ.1
  have hr1θ : 0 < r * (1 - θ) := mul_pos hr (sub_pos.mpr hθ.2)
  have hint_x0 := integrable_exp_neg_mul_of_ae_nonneg hν hrθ.le
  have hint_y0 := integrable_exp_neg_mul_of_ae_nonneg hν hr1θ.le
  obtain ⟨hint_x1, hder_x, -⟩ := hasDerivAt_laplaceReal hν hrθ
  obtain ⟨hint_y1, hder_y, -⟩ := hasDerivAt_laplaceReal hν hr1θ
  have hKθ_int : Integrable (fun p : ℝ × ℝ ↦ K p θ) ρ :=
    Integrable.of_bound
      (hdg_cont.comp (continuous_snd.add
        (continuous_const.mul (continuous_fst.sub continuous_snd)))).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun _ ↦ by simpa [K, Real.norm_eq_abs] using hdg_bdd _)
  rw [integral_prod _ hKθ_int]
  have dinner (x : ℝ) (hx : 0 ≤ x) :
      ∫ y, K (x, y) θ ∂(ν : Measure ℝ) =
        (-r * L (r * (1 - θ)) - r ^ 2 * (1 - θ) * deriv L (r * (1 - θ))) * Real.exp (-r * θ * x) +
          (-r ^ 2 * θ * L (r * (1 - θ))) * (-x * Real.exp (-r * θ * x)) := by
    have hy_congr : ∫ y, K (x, y) θ ∂(ν : Measure ℝ) =
        ∫ y, ((-r * Real.exp (-r * θ * x) -
            r ^ 2 * θ * (-x * Real.exp (-r * θ * x))) * Real.exp (-(r * (1 - θ)) * y) +
          (-r ^ 2 * (1 - θ) * Real.exp (-r * θ * x)) *
            (-y * Real.exp (-(r * (1 - θ)) * y))) ∂(ν : Measure ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [hν] with y hy
      have hz_nn : 0 ≤ y + θ * (x - y) := by
        rw [show y + θ * (x - y) = θ * x + (1 - θ) * y by ring]
        exact add_nonneg (mul_nonneg hθ.1.le hx) (mul_nonneg (sub_nonneg.mpr hθ.2.le) hy)
      dsimp only [K]; rw [hg_deriv]; dsimp only
      rw [deriv_expBasis_of_nonneg hz_nn, deriv_deriv_expBasis_of_nonneg hz_nn]
      have hexp : Real.exp (-((j + 1 : ℕ) : ℝ) * (y + θ * (x - y))) =
          Real.exp (-r * θ * x) * Real.exp (-(r * (1 - θ)) * y) := by
        rw [← Real.exp_add]; congr 1; dsimp only [r]; ring
      rw [hexp]; dsimp only [r]; ring
    rw [hy_congr, integral_add (hint_y0.const_mul _) (hint_y1.const_mul _),
      integral_const_mul, integral_const_mul, ← hder_y.deriv]
    change (-r * Real.exp (-r * θ * x) - r ^ 2 * θ * (-x * Real.exp (-r * θ * x))) *
        L (r * (1 - θ)) + (-r ^ 2 * (1 - θ) * Real.exp (-r * θ * x)) * deriv L (r * (1 - θ)) = _
    ring
  have hx_congr : ∫ x, (∫ y, K (x, y) θ ∂(ν : Measure ℝ)) ∂(ν : Measure ℝ) =
      ∫ x, ((-r * L (r * (1 - θ)) - r ^ 2 * (1 - θ) * deriv L (r * (1 - θ))) *
          Real.exp (-(r * θ) * x) +
        (-r ^ 2 * θ * L (r * (1 - θ))) * (-x * Real.exp (-(r * θ) * x))) ∂(ν : Measure ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [hν] with x hx
    rw [dinner x hx]; congr 2 <;> ring_nf
  rw [hx_congr, integral_add (hint_x0.const_mul _) (hint_x1.const_mul _),
    integral_const_mul, integral_const_mul, ← hder_x.deriv]
  change (-r * L (r * (1 - θ)) - r ^ 2 * (1 - θ) * deriv L (r * (1 - θ))) * L (r * θ) +
      (-r ^ 2 * θ * L (r * (1 - θ))) * deriv L (r * θ) = _
  ring

end ExpBasisIdentities

/-! ### Section 3: Main Equilibrium Stationarity, Complex PDE, and Dirac Negative Witnesses -/

/-- For every $\alpha > 0$, $c > 0$, and $j \in \mathbb{N}$, the equilibrium probability measure
`laguerreEquilibriumMeasure α c hα hc` annihilates the limiting generator-interaction operator
`limitingEqOperator` on the exponential basis function `expBasis j`. -/
theorem limitingEqOperator_laguerreEquilibriumMeasure_expBasis {α c : ℝ}
    (hα : 0 < α) (hc : 0 < c) (j : ℕ) :
    limitingEqOperator α c (laguerreEquilibriumMeasure α c hα hc) (expBasis j) = 0 := by
  let ν := laguerreEquilibriumMeasure α c hα hc
  have hν : ∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x := ae_nonneg_laguerreEquilibriumMeasure hα hc
  let L := laplaceReal (ν : Measure ℝ)
  let r : ℝ := ((j + 1 : ℕ) : ℝ)
  have hr : 0 < r := by positivity
  obtain ⟨-, hderL_r, -⟩ := hasDerivAt_laplaceReal hν hr
  have hLHS_der : HasDerivAt
      (fun s ↦ 1 - (1 + s) * L s + (1 - α) * ∫ u in Ioo (0 : ℝ) s, L u)
      (-α * L r - (1 + r) * deriv L r) r := by
    have h1s : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 r := by simpa using (hasDerivAt_id r).const_add 1
    have hderL' : HasDerivAt L (deriv L r) r := by rw [hderL_r.deriv]; exact hderL_r
    have hmul : HasDerivAt (fun s : ℝ ↦ (1 + s) * L s) (1 * L r + (1 + r) * deriv L r) r :=
      h1s.mul hderL'
    have hint := (hasDerivAt_setIntegral_Ioo_laplaceReal hν hr).const_mul (1 - α)
    exact (((hasDerivAt_const r (1 : ℝ)).sub hmul).add hint).congr_deriv (by ring)
  have hRHS_der : HasDerivAt
      (fun s ↦ c * ∫ u in Ioo (0 : ℝ) s, L u * L (s - u))
      (c * ∫ θ in Ioo (0 : ℝ) 1, (L (r * θ) * L (r * (1 - θ)) +
        r * θ * deriv L (r * θ) * L (r * (1 - θ)) +
        r * (1 - θ) * L (r * θ) * deriv L (r * (1 - θ)))) r :=
    (hasDerivAt_convolution_laplaceReal hν hr).const_mul c
  have hLHS_eq_RHS :
      (fun s ↦ 1 - (1 + s) * L s + (1 - α) * ∫ u in Ioo (0 : ℝ) s, L u) =ᶠ[𝓝 r]
        fun s ↦ c * ∫ u in Ioo (0 : ℝ) s, L u * L (s - u) := by
    filter_upwards [Ioi_mem_nhds hr] with s (hs : 0 < s)
    exact laplace_volterra_laguerreEquilibriumMeasure hα hc hs
  have hder_eq : -α * L r - (1 + r) * deriv L r =
      c * ∫ θ in Ioo (0 : ℝ) 1, (L (r * θ) * L (r * (1 - θ)) +
        r * θ * deriv L (r * θ) * L (r * (1 - θ)) +
        r * (1 - θ) * L (r * θ) * deriv L (r * (1 - θ))) :=
    (hLHS_der.congr_of_eventuallyEq hLHS_eq_RHS.symm).unique hRHS_der
  rw [limitingEqOperator_def, linear_term_expBasis_eq hν α j, interaction_term_expBasis_eq hν j]
  change r * (-α * L r - (1 + r) * deriv L r) +
      c * (-r * ∫ θ in Ioo (0 : ℝ) 1, (L (r * θ) * L (r * (1 - θ)) +
        r * θ * deriv L (r * θ) * L (r * (1 - θ)) +
        r * (1 - θ) * L (r * θ) * deriv L (r * (1 - θ)))) = 0
  linear_combination r * hder_eq

/-- For every $\alpha > 0$, $c > 0$, and $T \in \mathbb{R}$, the stationary constant curve
`t ↦ laguerreEquilibriumMeasure α c hα hc` satisfies the weak-form high-temperature
$\beta$-Laguerre limiting integro-differential equation `SatisfiesBetaLaguerreLimitingEq α c T`. -/
theorem satisfiesBetaLaguerreLimitingEq_const_laguerreEquilibriumMeasure {α c : ℝ}
    (hα : 0 < α) (hc : 0 < c) (T : ℝ) :
    SatisfiesBetaLaguerreLimitingEq α c T (fun _ ↦ laguerreEquilibriumMeasure α c hα hc) := by
  refine satisfiesBetaLaguerreLimitingEq_of_expBasis continuousOn_const
    (fun _ _ ↦ laguerreEquilibriumMeasure_Iio_zero hα hc) fun j t _ ↦ ?_
  rw [limitingEqResidual_def, sub_self,
    limitingEqOperator_laguerreEquilibriumMeasure_expBasis hα hc, intervalIntegral.integral_zero,
    sub_zero]

/-- For every $\alpha > 0$, $c > 0$, and $z \in \mathbb{C}$ off the real axis
($\mathrm{Im}\,z \ne 0$), the Stieltjes transform $S(z) = \int (x - z)^{-1}\,d\nu_{\alpha, c}(x)$
of `laguerreEquilibriumMeasure α c hα hc` satisfies the stationary complex differential equation
$S(z) + (2 + z - \alpha) S'(z) + z S''(z) + c (S(z)^2 + 2 z S(z) S'(z)) = 0$. -/
theorem resolventTransform_stationary_pde_laguerreEquilibriumMeasure {α c : ℝ}
    (hα : 0 < α) (hc : 0 < c) {z : ℂ} (hz : z.im ≠ 0) :
    let S := resolventTransform (laguerreEquilibriumMeasure α c hα hc : Measure ℝ)
    S z + (2 + z - (α : ℂ)) * deriv S z + z * deriv (deriv S) z +
      (c : ℂ) * (S z ^ 2 + 2 * z * S z * deriv S z) = 0 := by
  intro S
  have h1 := hasDerivAt_resolventTransform_of_limitingEq
    (satisfiesBetaLaguerreLimitingEq_const_laguerreEquilibriumMeasure hα hc 2) hz
    (t := 1) ⟨zero_lt_one, one_lt_two⟩
  exact h1.unique (hasDerivAt_const (1 : ℝ) (S z))

private lemma coe_diracProba_eq (x : ℝ) :
    ((MeasureTheory.diracProba x : ProbabilityMeasure ℝ) : Measure ℝ) = Measure.dirac x := by
  ext s hs; rw [MeasureTheory.diracProba_toMeasure_apply' x hs, Measure.dirac_apply' x hs]

private lemma limitingEqOperator_diracProba_zero (α c : ℝ) (f : ℝ → ℝ) :
    limitingEqOperator α c (MeasureTheory.diracProba (0 : ℝ)) f = (α + c) * deriv f 0 := by
  rw [limitingEqOperator_def, coe_diracProba_eq]; simp only [integral_dirac, dividedDiff_self]; ring

/-- Negative witness for `SatisfiesBetaLaguerreLimitingEq`: whenever $\alpha + c \ne 0$ (in
particular throughout the high-temperature regime $\alpha > 0$, $c \ge 0$) and $T > 0$, the
constant Dirac mass at zero `t ↦ MeasureTheory.diracProba 0` does not satisfy
`SatisfiesBetaLaguerreLimitingEq α c T`. -/
theorem not_satisfiesBetaLaguerreLimitingEq_const_diracProba_zero {α c T : ℝ}
    (hαc : α + c ≠ 0) (hT : 0 < T) :
    ¬ SatisfiesBetaLaguerreLimitingEq α c T (fun _ ↦ MeasureTheory.diracProba (0 : ℝ)) := by
  intro h
  have hres := (satisfiesBetaLaguerreLimitingEq_iff_residual.mp h).2.2
    (expBasis 0) (isBoundedC2LinearWeighted_expBasis 0) T ⟨hT.le, le_rfl⟩
  rw [limitingEqResidual_def, sub_self, limitingEqOperator_diracProba_zero,
    deriv_expBasis_of_nonneg le_rfl] at hres
  simp only [Nat.zero_add, Nat.cast_one, mul_zero, Real.exp_zero, mul_one,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hres
  exact mul_ne_zero hT.ne' hαc (by linarith)

/-- Exact characterization of when the constant Dirac mass at zero `t ↦ MeasureTheory.diracProba 0`
satisfies `SatisfiesBetaLaguerreLimitingEq α c T` on $[0, T]$ ($T > 0$): it holds if and only if
$\alpha + c = 0$. -/
theorem satisfiesBetaLaguerreLimitingEq_const_diracProba_zero_iff {α c T : ℝ} (hT : 0 < T) :
    SatisfiesBetaLaguerreLimitingEq α c T (fun _ ↦ MeasureTheory.diracProba (0 : ℝ)) ↔
      α + c = 0 := by
  refine ⟨fun h ↦ by_contra fun hne ↦
    not_satisfiesBetaLaguerreLimitingEq_const_diracProba_zero hne hT h, fun h0 ↦ ?_⟩
  rw [satisfiesBetaLaguerreLimitingEq_iff_residual]
  refine ⟨continuousOn_const, fun _ _ ↦ ?_, fun f _ t _ ↦ ?_⟩
  · rw [coe_diracProba_eq, Measure.dirac_apply' 0 measurableSet_Iio]; simp
  · rw [limitingEqResidual_def, sub_self, limitingEqOperator_diracProba_zero, h0, zero_mul,
      intervalIntegral.integral_zero, sub_zero]

end Papers.arxiv_2004_14613
end
end
