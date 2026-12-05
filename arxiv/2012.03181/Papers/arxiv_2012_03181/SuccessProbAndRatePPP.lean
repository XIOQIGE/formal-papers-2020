module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sanket S. Kalamkar, François Baccelli, Fuad M. Abinader Jr., Andrea S. Marcano Fani, and
Luis G. Uzeda Garcia, "Beam Management in 5G: A Stochastic Geometry Analysis",
arXiv:2012.03181 (v1), https://arxiv.org/abs/2012.03181. Original paper copyright (c) 2020 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2012_03181.MarkedPPPModel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Marked-PPP Downlink SINR Success Probability and Ergodic Shannon Rate

This module proves Lemma 1 (Equations (10)–(11), Appendix A), Lemma 2 (sub-6 GHz pure-NLOS
reduction), an integral-level disproof of the literal Equation (12) display with mismatched
thermal-noise exponent, and Theorem 1 (Equation (13), capped ergodic Shannon rate) on the genuine
marked homogeneous planar Poisson point process (PPP) downlink SINR model of Kalamkar, Baccelli,
Abinader, Marcano Fani, and Uzeda Garcia, *Beam Management in 5G: A Stochastic Geometry Analysis*
(`arXiv:2012.03181v1`), using standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_03181

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators

private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private abbrev ballR (r : ℝ) : Set MarkedBSPoint := Metric.ball (0 : R2) r ×ˢ Set.univ
private abbrev extR (r : ℝ) : Set MarkedBSPoint := {q : MarkedBSPoint | r < ‖q.1‖}

private theorem expNeg_ofReal_eq {x : ℝ} (hx : 0 ≤ x) :
    (ENNReal.expNeg (ENNReal.ofReal x) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-x)) := by
  simp [ENNReal.ofReal, ENNReal.expNeg_coe, Real.coe_toNNReal _ hx]

private theorem measurable_restrict {X : Type*} [MeasurableSpace X] {s : Set X}
    (hs : MeasurableSet s) : Measurable fun μ : Measure X ↦ μ.restrict s :=
  Measure.measurable_of_measurable_coe _ fun t ht ↦ by
    simp_rw [Measure.restrict_apply ht]; exact Measure.measurable_coe (ht.inter hs)

private theorem measurable_pathLoss (K Rc αL αN : ℝ) : Measurable (pathLoss K Rc αL αN) := by
  rw [show pathLoss K Rc αL αN = fun r ↦ if r < Rc then K * r ^ (-αL) else K * r ^ (-αN) from
    funext (pathLoss_def K Rc αL αN)]
  exact Measurable.ite measurableSet_Iio (measurable_const.mul (measurable_id.pow_const (-αL)))
    (measurable_const.mul (measurable_id.pow_const (-αN)))

private theorem measurable_exteriorInterference_prod (Ptx K Rc αL αN g₁ g₂ g₃ g₄ : ℝ) :
    Measurable fun q : ℝ × Measure MarkedBSPoint ↦
      exteriorInterference Ptx K Rc αL αN g₁ g₂ g₃ g₄ q.2 q.1 := by
  rw [show (fun q : ℝ × Measure MarkedBSPoint ↦
      exteriorInterference Ptx K Rc αL αN g₁ g₂ g₃ g₄ q.2 q.1) =
      fun q ↦ (exteriorInterferenceENNReal Ptx K Rc αL αN g₁ g₂ g₃ g₄ q.2 q.1).toReal from
    funext fun _ ↦ exteriorInterference_def _ _ _ _ _ _ _ _ _ _ _]
  exact (measurable_exteriorInterferenceENNReal_prod Ptx K Rc αL αN g₁ g₂ g₃ g₄).ennreal_toReal

private theorem measurable_downlinkSINR_prod (Ptx K Rc αL αN σSq g₁ g₂ g₃ g₄ G0 : ℝ) :
    Measurable fun q : MarkedBSPoint × Measure MarkedBSPoint ↦
      downlinkSINR Ptx G0 q.1.2.1 (pathLoss K Rc αL αN ‖q.1.1‖) σSq
        (exteriorInterference Ptx K Rc αL αN g₁ g₂ g₃ g₄ q.2 ‖q.1.1‖) := by
  have hm_norm : Measurable fun q : MarkedBSPoint × Measure MarkedBSPoint ↦ ‖q.1.1‖ :=
    continuous_norm.measurable.comp (measurable_fst.comp measurable_fst)
  have hm_ext := (measurable_exteriorInterference_prod Ptx K Rc αL αN g₁ g₂ g₃ g₄).comp
    (hm_norm.prodMk measurable_snd)
  rw [show (fun q : MarkedBSPoint × Measure MarkedBSPoint ↦
      downlinkSINR Ptx G0 q.1.2.1 (pathLoss K Rc αL αN ‖q.1.1‖) σSq
        (exteriorInterference Ptx K Rc αL αN g₁ g₂ g₃ g₄ q.2 ‖q.1.1‖)) =
      fun q ↦ Ptx * G0 * q.1.2.1 * pathLoss K Rc αL αN ‖q.1.1‖ /
        (σSq + exteriorInterference Ptx K Rc αL αN g₁ g₂ g₃ g₄ q.2 ‖q.1.1‖) from
    funext fun _ ↦ downlinkSINR_def _ _ _ _ _ _]
  exact ((measurable_const.mul (measurable_fst.comp (measurable_snd.comp measurable_fst))).mul
    ((measurable_pathLoss K Rc αL αN).comp hm_norm)).div (measurable_const.add hm_ext)

private theorem measurable_downlinkSINR_fixedR (Ptx K Rc αL αN σSq g₁ g₂ g₃ g₄ G0 r : ℝ) :
    Measurable fun q : ℝ × Measure MarkedBSPoint ↦
      downlinkSINR Ptx G0 q.1 (pathLoss K Rc αL αN r) σSq
        (exteriorInterference Ptx K Rc αL αN g₁ g₂ g₃ g₄ q.2 r) := by
  have hm_ext : Measurable fun q : ℝ × Measure MarkedBSPoint ↦
      exteriorInterference Ptx K Rc αL αN g₁ g₂ g₃ g₄ q.2 r :=
    (measurable_exteriorInterference_prod Ptx K Rc αL αN g₁ g₂ g₃ g₄).comp
      (measurable_const.prodMk measurable_snd)
  rw [show (fun q : ℝ × Measure MarkedBSPoint ↦
      downlinkSINR Ptx G0 q.1 (pathLoss K Rc αL αN r) σSq
        (exteriorInterference Ptx K Rc αL αN g₁ g₂ g₃ g₄ q.2 r)) =
      fun q ↦ Ptx * G0 * q.1 * pathLoss K Rc αL αN r /
        (σSq + exteriorInterference Ptx K Rc αL αN g₁ g₂ g₃ g₄ q.2 r) from
    funext fun _ ↦ downlinkSINR_def _ _ _ _ _ _]
  exact ((measurable_const.mul measurable_fst).mul measurable_const).div
    (measurable_const.add hm_ext)

private theorem exteriorInterferenceENNReal_add_dirac_self
    (Ptx K Rc αL αN g₁ g₂ g₃ g₄ : ℝ) (μ : Measure MarkedBSPoint) (p : MarkedBSPoint) :
    exteriorInterferenceENNReal Ptx K Rc αL αN g₁ g₂ g₃ g₄ (μ + Measure.dirac p) ‖p.1‖ =
      exteriorInterferenceENNReal Ptx K Rc αL αN g₁ g₂ g₃ g₄ μ ‖p.1‖ := by
  rw [exteriorInterferenceENNReal_def, exteriorInterferenceENNReal_def, lintegral_add_measure,
    lintegral_dirac, indicator_of_notMem (by simp), add_zero]

private theorem exteriorInterferenceENNReal_restrict
    (Ptx K Rc αL αN g₁ g₂ g₃ g₄ : ℝ) (μ : Measure MarkedBSPoint) (r : ℝ) :
    exteriorInterferenceENNReal Ptx K Rc αL αN g₁ g₂ g₃ g₄ (μ.restrict (extR r)) r =
      exteriorInterferenceENNReal Ptx K Rc αL αN g₁ g₂ g₃ g₄ μ r := by
  have hm : MeasurableSet (extR r) :=
    measurableSet_lt measurable_const (continuous_norm.measurable.comp measurable_fst)
  rw [exteriorInterferenceENNReal_def, exteriorInterferenceENNReal_def,
    lintegral_indicator hm, Measure.restrict_restrict hm, inter_self, ← lintegral_indicator hm]

private theorem integrableOn_nearestBSDistPdf_Ioi_zero {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (nearestBSDistPdf lam) (Ioi (0 : ℝ)) := by
  have hfun : (fun x ↦ -nearestBSDistSurvival lam x) =
      fun x ↦ -Real.exp (-lam * Real.pi * x ^ 2) :=
    funext fun _ ↦ by rw [nearestBSDistSurvival_def]
  have htend : Tendsto (fun x ↦ -nearestBSDistSurvival lam x) atTop (𝓝 (0 : ℝ)) := by
    rw [hfun, ← neg_zero]
    exact Tendsto.neg (Real.tendsto_exp_atBot.comp <|
      (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop (mul_pos hlam Real.pi_pos)
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))).congr fun _ ↦ by dsimp; ring)
  exact integrableOn_Ioi_deriv_of_nonneg
    (by rw [hfun]; exact (by fun_prop : Continuous fun x : ℝ ↦ _).continuousWithinAt)
    (fun r _ ↦ hasDerivAt_neg_nearestBSDistSurvival lam r)
    (fun r hr ↦ nearestBSDistPdf_nonneg hlam.le (mem_Ioi.mp hr).le) htend

private theorem condSuccessProb_mark_eval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedBSPoint} {rate : ℝ≥0} {n k : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (markedBSIntensity rate n k))
    {Rc αL αN Ptx K σSq g₁ g₂ g₃ g₄ β G0 r : ℝ}
    (hαN : 2 < αN)
    (hPtx : 0 < Ptx) (hK : 0 < K) (hσ : 0 < σSq) (hG0 : 0 < G0)
    (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) (hg₃ : 0 ≤ g₃) (hg₄ : 0 ≤ g₄) (hβ : 0 ≤ β) (hr : 0 < r) :
    ∫⁻ h, P {ω | β < downlinkSINR Ptx G0 h (pathLoss K Rc αL αN r) σSq
        (exteriorInterference Ptx K Rc αL αN g₁ g₂ g₃ g₄ (M ω) r)} ∂rayleighFadingMeasure =
      if r < Rc then
        ENNReal.ofReal (Real.exp (-(β * r ^ αL * σSq / (Ptx * K * G0))) *
          Real.exp (-(∫ w in Ioc r Rc, interferenceLaplaceIntegrand (rate : ℝ) n k
              g₁ g₂ g₃ g₄ β r αL αL w G0) -
            (∫ w in Ioi Rc, interferenceLaplaceIntegrand (rate : ℝ) n k
              g₁ g₂ g₃ g₄ β r αL αN w G0)))
      else
        ENNReal.ofReal (Real.exp (-(β * r ^ αN * σSq / (Ptx * K * G0)) -
          (∫ w in Ioi r, interferenceLaplaceIntegrand (rate : ℝ) n k
            g₁ g₂ g₃ g₄ β r αN αN w G0))) := by
  have : IsProbabilityMeasure P := hM.isProbabilityMeasure
  have : IsProbabilityMeasure rayleighFadingMeasure := isProbabilityMeasure_rayleighFadingMeasure
  let A : Set (ℝ × Ω) := {q | β < downlinkSINR Ptx G0 q.1 (pathLoss K Rc αL αN r) σSq
    (exteriorInterference Ptx K Rc αL αN g₁ g₂ g₃ g₄ (M q.2) r)}
  have hA : MeasurableSet A := measurableSet_lt measurable_const <|
    (measurable_downlinkSINR_fixedR Ptx K Rc αL αN σSq g₁ g₂ g₃ g₄ G0 r).comp
      (measurable_fst.prodMk (hM.measurable.comp measurable_snd))
  have hstep : ∀ h, P {ω | β < downlinkSINR Ptx G0 h (pathLoss K Rc αL αN r) σSq
      (exteriorInterference Ptx K Rc αL αN g₁ g₂ g₃ g₄ (M ω) r)} =
      ∫⁻ ω, A.indicator 1 (h, ω) ∂P := fun h ↦ by
    have hmA : MeasurableSet ((fun ω ↦ (h, ω)) ⁻¹' A) :=
      hA.preimage (measurable_const.prodMk measurable_id)
    change P ((fun ω ↦ (h, ω)) ⁻¹' A) = _
    rw [← lintegral_indicator_one hmA]
    exact lintegral_congr fun _ ↦ by simp [A, indicator]
  simp_rw [hstep]
  rw [lintegral_lintegral_swap (f := fun h ω ↦ A.indicator (1 : ℝ × Ω → ℝ≥0∞) (h, ω))
    (measurable_const.indicator hA).aemeasurable]
  have hα_eval : ∀ (αS : ℝ), pathLoss K Rc αL αN r = K * r ^ (-αS) →
      ∫⁻ ω, ∫⁻ h, A.indicator 1 (h, ω) ∂rayleighFadingMeasure ∂P =
        ENNReal.ofReal (Real.exp (-(β * r ^ αS * σSq / (Ptx * K * G0)))) *
          ∫⁻ ω, (ENNReal.expNeg (ENNReal.ofReal (β * r ^ αS / (Ptx * K * G0)) *
            exteriorInterferenceENNReal Ptx K Rc αL αN g₁ g₂ g₃ g₄ (M ω) r) : ℝ≥0∞) ∂P := by
    intro αS hpl
    have hrpow : 0 ≤ r ^ αS := Real.rpow_nonneg hr.le αS
    have hm_exp : Measurable fun ω ↦ (ENNReal.expNeg (ENNReal.ofReal (β * r ^ αS / (Ptx * K * G0)) *
        exteriorInterferenceENNReal Ptx K Rc αL αN g₁ g₂ g₃ g₄ (M ω) r) : ℝ≥0∞) :=
      ENNReal.continuous_coe.measurable.comp (ENNReal.measurable_expNeg.comp
        (measurable_const.mul ((measurable_exteriorInterferenceENNReal_prod
          Ptx K Rc αL αN g₁ g₂ g₃ g₄).comp (measurable_const.prodMk hM.measurable))))
    rw [← lintegral_const_mul _ hm_exp]
    refine lintegral_congr_ae ((ae_exteriorInterferenceENNReal_lt_top (Rc := Rc) (alphaL := αL) hM
      hαN hr hPtx.le hK.le hg₁ hg₂ hg₃ hg₄).mono fun ω hfin ↦ ?_)
    set I := exteriorInterference Ptx K Rc αL αN g₁ g₂ g₃ g₄ (M ω) r
    have hI_nn : 0 ≤ I := by
      rw [show I = exteriorInterference Ptx K Rc αL αN g₁ g₂ g₃ g₄ (M ω) r from rfl,
        exteriorInterference_def]
      exact ENNReal.toReal_nonneg
    have hset : ∀ h, A.indicator (1 : ℝ × Ω → ℝ≥0∞) (h, ω) =
        (Ioi (β * r ^ αS * (σSq + I) / (Ptx * K * G0))).indicator 1 h := fun h ↦ by
      have hiff : (h, ω) ∈ A ↔ β * r ^ αS * (σSq + I) / (Ptx * K * G0) < h := by
        dsimp [A]; rw [hpl]
        exact downlinkSINR_gt_iff_fading_gt hPtx hK hG0 hr (by linarith)
      by_cases hc : β * r ^ αS * (σSq + I) / (Ptx * K * G0) < h
      · rw [indicator_of_mem (hiff.mpr hc), indicator_of_mem hc]; rfl
      · rw [indicator_of_notMem (mt hiff.mp hc), indicator_of_notMem hc]
    simp_rw [hset]
    rw [lintegral_indicator_one measurableSet_Ioi,
      rayleighFadingMeasure_Ioi_of_nonneg (by positivity),
      show -(β * r ^ αS * (σSq + I) / (Ptx * K * G0)) =
          -(β * r ^ αS * σSq / (Ptx * K * G0)) + -(β * r ^ αS / (Ptx * K * G0) * I) by ring,
      Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [← expNeg_ofReal_eq (by positivity), ENNReal.ofReal_mul (by positivity),
      show ENNReal.ofReal I = exteriorInterferenceENNReal Ptx K Rc αL αN g₁ g₂ g₃ g₄ (M ω) r by
        rw [show I = exteriorInterference Ptx K Rc αL αN g₁ g₂ g₃ g₄ (M ω) r from rfl,
          exteriorInterference_def, ENNReal.ofReal_toReal hfin.ne]]
  split_ifs with hlt
  · rw [hα_eval αL (pathLoss_of_lt K Rc αL αN hlt),
      lintegral_expNeg_exteriorInterference_of_lt_Rc hM hr hlt hαN hPtx hK hG0
        hg₁ hg₂ hg₃ hg₄ hβ,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  · rw [hα_eval αN (pathLoss_of_le K Rc αL αN (le_of_not_gt hlt)),
      lintegral_expNeg_exteriorInterference_of_ge_Rc hM hr (le_of_not_gt hlt) hαN hPtx hK hG0
        hg₁ hg₂ hg₃ hg₄ hβ,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← sub_eq_add_neg]

private theorem mecke_inner_eval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedBSPoint} {rate : ℝ≥0} {n k : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (markedBSIntensity rate n k))
    {Rc αL αN Ptx K σSq g₁ g₂ g₃ g₄ β G0 : ℝ} (p : MarkedBSPoint) (hp : 0 < ‖p.1‖) :
    ∫⁻ ω, ({q : MarkedBSPoint × Measure MarkedBSPoint | q.1 ∈ nearestBSRegion q.2 ∧
        0 < ‖q.1.1‖ ∧ β < downlinkSINR Ptx G0 q.1.2.1 (pathLoss K Rc αL αN ‖q.1.1‖) σSq
          (exteriorInterference Ptx K Rc αL αN g₁ g₂ g₃ g₄ q.2 ‖q.1.1‖)}).indicator
        (1 : MarkedBSPoint × Measure MarkedBSPoint → ℝ≥0∞) (p, M ω + Measure.dirac p) ∂P =
      ENNReal.ofReal (Real.exp (-(rate : ℝ) * Real.pi * ‖p.1‖ ^ 2)) *
        P {ω | β < downlinkSINR Ptx G0 p.2.1 (pathLoss K Rc αL αN ‖p.1‖) σSq
          (exteriorInterference Ptx K Rc αL αN g₁ g₂ g₃ g₄ (M ω) ‖p.1‖)} := by
  have : IsProbabilityMeasure (bsMarkMeasure n k) := isProbabilityMeasure_bsMarkMeasure n k
  have hB : MeasurableSet (ballR ‖p.1‖) := Metric.isOpen_ball.measurableSet.prod MeasurableSet.univ
  have hC : MeasurableSet (extR ‖p.1‖) :=
    measurableSet_lt measurable_const (continuous_norm.measurable.comp measurable_fst)
  have hdisj : Disjoint (ballR ‖p.1‖) (extR ‖p.1‖) := Set.disjoint_left.mpr fun q hqB hqC ↦ by
    simp only [ballR, extR, mem_prod, Metric.mem_ball, dist_zero_right, mem_univ, and_true,
      mem_ofPred_eq] at hqB hqC; linarith
  have hnpB : p ∉ ballR ‖p.1‖ := by simp [ballR, Metric.mem_ball]
  let E₁ : Set (Measure MarkedBSPoint) := {μ | μ Set.univ = 0}
  let E₂ : Set (Measure MarkedBSPoint) := {μ | β < downlinkSINR Ptx G0 p.2.1
    (pathLoss K Rc αL αN ‖p.1‖) σSq (exteriorInterference Ptx K Rc αL αN g₁ g₂ g₃ g₄ μ ‖p.1‖)}
  have hE₁ : MeasurableSet E₁ :=
    (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton 0)
  have hE₂ : MeasurableSet E₂ := measurableSet_lt measurable_const <|
    (measurable_downlinkSINR_fixedR Ptx K Rc αL αN σSq g₁ g₂ g₃ g₄ G0 ‖p.1‖).comp
      (measurable_const.prodMk measurable_id)
  have hset : ∀ ω, ({q : MarkedBSPoint × Measure MarkedBSPoint | q.1 ∈ nearestBSRegion q.2 ∧
      0 < ‖q.1.1‖ ∧ β < downlinkSINR Ptx G0 q.1.2.1 (pathLoss K Rc αL αN ‖q.1.1‖) σSq
        (exteriorInterference Ptx K Rc αL αN g₁ g₂ g₃ g₄ q.2 ‖q.1.1‖)}).indicator
      (1 : MarkedBSPoint × Measure MarkedBSPoint → ℝ≥0∞) (p, M ω + Measure.dirac p) =
      (((fun ω ↦ (M ω).restrict (ballR ‖p.1‖)) ⁻¹' E₁) ∩
        ((fun ω ↦ (M ω).restrict (extR ‖p.1‖)) ⁻¹' E₂)).indicator 1 ω := fun ω ↦ by
    have hiff : (p ∈ nearestBSRegion (M ω + Measure.dirac p) ∧ 0 < ‖p.1‖ ∧
        β < downlinkSINR Ptx G0 p.2.1 (pathLoss K Rc αL αN ‖p.1‖) σSq
          (exteriorInterference Ptx K Rc αL αN g₁ g₂ g₃ g₄ (M ω + Measure.dirac p) ‖p.1‖)) ↔
        (M ω).restrict (ballR ‖p.1‖) ∈ E₁ ∧ (M ω).restrict (extR ‖p.1‖) ∈ E₂ := by
      simp only [E₁, E₂, nearestBSRegion_def, exteriorInterference_def, mem_ofPred_eq,
        Measure.restrict_apply_univ, add_apply, exteriorInterferenceENNReal_add_dirac_self,
        exteriorInterferenceENNReal_restrict]
      change M ω (ballR ‖p.1‖) + Measure.dirac p (ballR ‖p.1‖) = 0 ∧ _ ↔ _
      rw [Measure.dirac_apply' _ hB, indicator_of_notMem hnpB, add_zero]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hp, h3⟩⟩
    by_cases hc : (M ω).restrict (ballR ‖p.1‖) ∈ E₁ ∧ (M ω).restrict (extR ‖p.1‖) ∈ E₂
    · rw [indicator_of_mem (hiff.mpr hc), indicator_of_mem hc]; rfl
    · rw [indicator_of_notMem (mt hiff.mp hc), indicator_of_notMem hc]
  have hpre₁ : ((fun ω ↦ (M ω).restrict (ballR ‖p.1‖)) ⁻¹' E₁) = {ω | M ω (ballR ‖p.1‖) = 0} := by
    ext ω; simp [E₁]
  have hpre₂ : ((fun ω ↦ (M ω).restrict (extR ‖p.1‖)) ⁻¹' E₂) =
      {ω | β < downlinkSINR Ptx G0 p.2.1 (pathLoss K Rc αL αN ‖p.1‖) σSq
        (exteriorInterference Ptx K Rc αL αN g₁ g₂ g₃ g₄ (M ω) ‖p.1‖)} := by
    ext ω; simp [E₂, exteriorInterference_def, exteriorInterferenceENNReal_restrict]
  have hm_inter : MeasurableSet (((fun ω ↦ (M ω).restrict (ballR ‖p.1‖)) ⁻¹' E₁) ∩
      ((fun ω ↦ (M ω).restrict (extR ‖p.1‖)) ⁻¹' E₂)) :=
    (hE₁.preimage ((measurable_restrict hB).comp hM.measurable)).inter
      (hE₂.preimage ((measurable_restrict hC).comp hM.measurable))
  simp_rw [hset]
  rw [lintegral_indicator_one hm_inter,
    indepFun_iff_measure_inter_preimage_eq_mul.mp (hM.indepFun_restrict hB hC hdisj) E₁ E₂ hE₁ hE₂,
    hpre₁, hpre₂, voidProb_eq_expNeg hM hB, markedBSIntensity_def, Measure.prod_prod, smul_apply,
    smul_eq_mul, measure_univ, mul_one, EuclideanSpace.volume_ball_fin_two,
    show (rate : ℝ≥0∞) = ENNReal.ofReal (rate : ℝ) from ENNReal.ofReal_coe_nnreal.symm,
    ← ENNReal.ofReal_pow (norm_nonneg p.1), ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg rate), expNeg_ofReal_eq (by positivity)]
  congr 3; ring

/-- **Lemma 1 (Conditional Success Probability, Section III, Equation (11), Appendix A).**
For a marked homogeneous planar Poisson point process `M` of intensity `rate` with independent
Rayleigh fading and four-state interfering antenna gain marks, the probability that the downlink
SINR exceeds `beta` given serving antenna gain `G0` equals `condSuccessProb`. -/
theorem lemma_one_condSuccessProb_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedBSPoint} {rate : ℝ≥0} {n k : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (markedBSIntensity rate n k))
    {Rc alphaL alphaN Ptx K sigmaSq gMainBS gSideBS gMainMT gSideMT beta G0 : ℝ}
    (hrate : 0 < rate) (hRc : 0 ≤ Rc) (halphaN : 2 < alphaN)
    (hPtx : 0 < Ptx) (hK : 0 < K) (hsigma : 0 < sigmaSq) (hG0 : 0 < G0)
    (hgMainBS : 0 ≤ gMainBS) (hgSideBS : 0 ≤ gSideBS)
    (hgMainMT : 0 ≤ gMainMT) (hgSideMT : 0 ≤ gSideMT) (hbeta : 0 ≤ beta) :
    sinrSuccessProb P
      (fun ω ↦ pppDownlinkSINR Ptx K Rc alphaL alphaN sigmaSq
        gMainBS gSideBS gMainMT gSideMT (M ω) G0) beta =
      condSuccessProb (rate : ℝ) Rc alphaL alphaN Ptx K sigmaSq n k
        gMainBS gSideBS gMainMT gSideMT beta G0 := by
  have : IsProbabilityMeasure P := hM.isProbabilityMeasure
  have : SigmaFinite (markedBSIntensity rate n k) := sigmaFinite_markedBSIntensity rate n k
  have : IsProbabilityMeasure rayleighFadingMeasure := isProbabilityMeasure_rayleighFadingMeasure
  have : IsProbabilityMeasure (interfGainMeasure n k) := isProbabilityMeasure_interfGainMeasure n k
  have : IsProbabilityMeasure (bsMarkMeasure n k) := isProbabilityMeasure_bsMarkMeasure n k
  let S : Set (MarkedBSPoint × Measure MarkedBSPoint) :=
    {q | q.1 ∈ nearestBSRegion q.2 ∧ 0 < ‖q.1.1‖ ∧
      beta < downlinkSINR Ptx G0 q.1.2.1 (pathLoss K Rc alphaL alphaN ‖q.1.1‖) sigmaSq
        (exteriorInterference Ptx K Rc alphaL alphaN gMainBS gSideBS gMainMT gSideMT q.2 ‖q.1.1‖)}
  have hS : MeasurableSet S := measurableSet_nearestBSRegion_prod.inter
    ((measurableSet_lt measurable_const
      (continuous_norm.measurable.comp (measurable_fst.comp measurable_fst))).inter
      (measurableSet_lt measurable_const (measurable_downlinkSINR_prod Ptx K Rc alphaL alphaN
        sigmaSq gMainBS gSideBS gMainMT gSideMT G0)))
  have hE_null : NullMeasurableSet {ω | beta < pppDownlinkSINR Ptx K Rc alphaL alphaN sigmaSq
      gMainBS gSideBS gMainMT gSideMT (M ω) G0} P :=
    (aemeasurable_pppDownlinkSINR hM hrate Ptx K Rc alphaL alphaN sigmaSq
      gMainBS gSideBS gMainMT gSideMT G0).nullMeasurable measurableSet_Ioi
  have hprob_eq : P {ω | beta < pppDownlinkSINR Ptx K Rc alphaL alphaN sigmaSq
      gMainBS gSideBS gMainMT gSideMT (M ω) G0} =
      ∫⁻ ω, ∫⁻ p, S.indicator (1 : MarkedBSPoint × Measure MarkedBSPoint → ℝ≥0∞) (p, M ω)
        ∂M ω ∂P := by
    rw [← lintegral_indicator_one₀ hE_null]
    refine lintegral_congr_ae ((ae_pppDownlinkSINR_eq_at_nearest hM hrate Ptx K Rc alphaL alphaN
      sigmaSq gMainBS gSideBS gMainMT gSideMT G0).mono fun ω ⟨p₀, hp₀, hdist, _, _, _, hsinr⟩ ↦ ?_)
    have hmR : MeasurableSet (nearestBSRegion (M ω)) :=
      measurableSet_nearestBSRegion_prod.preimage (measurable_id.prodMk measurable_const)
    have hp₀_mem : p₀ ∈ nearestBSRegion (M ω) := by_contra fun hnot ↦ by
      have h0 : ((M ω).restrict (nearestBSRegion (M ω))) (nearestBSRegion (M ω))ᶜ = 0 := by
        rw [Measure.restrict_apply hmR.compl, compl_inter_self, measure_empty]
      rw [hp₀, Measure.dirac_apply' _ hmR.compl, indicator_of_mem hnot, Pi.one_apply] at h0
      exact one_ne_zero h0
    have hsplit : ∫⁻ p, S.indicator (1 : MarkedBSPoint × Measure MarkedBSPoint → ℝ≥0∞)
        (p, M ω) ∂M ω = S.indicator 1 (p₀, M ω) := by
      have hind : (fun p ↦ S.indicator (1 : MarkedBSPoint × Measure MarkedBSPoint → ℝ≥0∞)
          (p, M ω)) = (nearestBSRegion (M ω)).indicator (fun p ↦ S.indicator 1 (p, M ω)) := by
        ext p; by_cases hp : p ∈ nearestBSRegion (M ω)
        · rw [indicator_of_mem hp]
        · rw [indicator_of_notMem hp, indicator_of_notMem (by rintro ⟨h1, _⟩; exact hp h1)]
      rw [hind, lintegral_indicator hmR, hp₀, lintegral_dirac]
    dsimp only; rw [hsplit]
    have hiff : beta < pppDownlinkSINR Ptx K Rc alphaL alphaN sigmaSq
        gMainBS gSideBS gMainMT gSideMT (M ω) G0 ↔ (p₀, M ω) ∈ S := by
      rw [hsinr]; exact ⟨fun h ↦ ⟨hp₀_mem, hdist, h⟩, fun h ↦ h.2.2⟩
    by_cases hc : (p₀, M ω) ∈ S
    · rw [indicator_of_mem (hiff.mpr hc), indicator_of_mem hc]; rfl
    · rw [indicator_of_notMem (mt hiff.mp hc), indicator_of_notMem hc]
  have hmecke : P {ω | beta < pppDownlinkSINR Ptx K Rc alphaL alphaN sigmaSq
      gMainBS gSideBS gMainMT gSideMT (M ω) G0} =
      ∫⁻ p, ∫⁻ ω, S.indicator (1 : MarkedBSPoint × Measure MarkedBSPoint → ℝ≥0∞)
        (p, M ω + Measure.dirac p) ∂P ∂markedBSIntensity rate n k := by
    rw [hprob_eq]
    exact lintegral_mecke_of_isPoissonRandomMeasure hM
      (g := S.indicator (1 : MarkedBSPoint × Measure MarkedBSPoint → ℝ≥0∞))
      (measurable_const.indicator hS)
  let ψ : MarkedBSPoint → ℝ≥0∞ := fun p ↦
    ∫⁻ ω, S.indicator (1 : MarkedBSPoint × Measure MarkedBSPoint → ℝ≥0∞)
      (p, M ω + Measure.dirac p) ∂P
  have hψ_meas : Measurable ψ := Measurable.lintegral_prod_right' <|
    (measurable_const.indicator hS).comp <|
      measurable_fst.prodMk (measurable_add_dirac.comp (measurable_fst.prodMk
        (hM.measurable.comp measurable_snd)))
  let φ : R2 → ℝ≥0∞ := fun x ↦ ∫⁻ m, ψ (x, m) ∂bsMarkMeasure n k
  have hφ_meas : Measurable φ := Measurable.lintegral_prod_right' hψ_meas
  let G : ℝ → ℝ≥0∞ := fun r ↦ φ (WithLp.toLp 2 ![r, 0])
  have hG_meas : Measurable G := hφ_meas.comp <|
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp <|
      Measurable.of_eval fun i ↦ by fin_cases i <;> [exact measurable_id; exact measurable_const]
  have hφ_eval : ∀ x : R2, 0 < ‖x‖ →
      φ x = ENNReal.ofReal (Real.exp (-(rate : ℝ) * Real.pi * ‖x‖ ^ 2)) *
        (if ‖x‖ < Rc then
          ENNReal.ofReal (Real.exp (-(beta * ‖x‖ ^ alphaL * sigmaSq / (Ptx * K * G0))) *
            Real.exp (-(∫ w in Ioc ‖x‖ Rc, interferenceLaplaceIntegrand (rate : ℝ) n k
                gMainBS gSideBS gMainMT gSideMT beta ‖x‖ alphaL alphaL w G0) -
              (∫ w in Ioi Rc, interferenceLaplaceIntegrand (rate : ℝ) n k
                gMainBS gSideBS gMainMT gSideMT beta ‖x‖ alphaL alphaN w G0)))
        else
          ENNReal.ofReal (Real.exp (-(beta * ‖x‖ ^ alphaN * sigmaSq / (Ptx * K * G0)) -
            (∫ w in Ioi ‖x‖, interferenceLaplaceIntegrand (rate : ℝ) n k
              gMainBS gSideBS gMainMT gSideMT beta ‖x‖ alphaN alphaN w G0)))) := fun x hx ↦ by
    dsimp only [φ]
    rw [bsMarkMeasure_def, lintegral_prod (fun m ↦ ψ (x, m))
      (hψ_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable]
    have hinner : ∀ h : ℝ, ∫⁻ s, ψ (x, (h, s)) ∂interfGainMeasure n k =
        ENNReal.ofReal (Real.exp (-(rate : ℝ) * Real.pi * ‖x‖ ^ 2)) *
          P {ω | beta < downlinkSINR Ptx G0 h (pathLoss K Rc alphaL alphaN ‖x‖) sigmaSq
            (exteriorInterference Ptx K Rc alphaL alphaN
              gMainBS gSideBS gMainMT gSideMT (M ω) ‖x‖)} := fun h ↦ by
      simp_rw [show ∀ s : AntennaGainState, ψ (x, (h, s)) =
          ENNReal.ofReal (Real.exp (-(rate : ℝ) * Real.pi * ‖x‖ ^ 2)) *
            P {ω | beta < downlinkSINR Ptx G0 h (pathLoss K Rc alphaL alphaN ‖x‖) sigmaSq
              (exteriorInterference Ptx K Rc alphaL alphaN
                gMainBS gSideBS gMainMT gSideMT (M ω) ‖x‖)} from fun s ↦ mecke_inner_eval hM
                  (x, (h, s)) hx,
        lintegral_const, measure_univ, mul_one]
    simp_rw [hinner]
    let Ax : Set (ℝ × Ω) := {q | beta < downlinkSINR Ptx G0 q.1 (pathLoss K Rc alphaL alphaN ‖x‖)
      sigmaSq (exteriorInterference Ptx K Rc alphaL alphaN
        gMainBS gSideBS gMainMT gSideMT (M q.2) ‖x‖)}
    have hAx : MeasurableSet Ax := measurableSet_lt measurable_const <|
      (measurable_downlinkSINR_fixedR Ptx K Rc alphaL alphaN sigmaSq
        gMainBS gSideBS gMainMT gSideMT G0 ‖x‖).comp
        (measurable_fst.prodMk (hM.measurable.comp measurable_snd))
    have hm_tail : Measurable fun h : ℝ ↦
        P {ω | beta < downlinkSINR Ptx G0 h (pathLoss K Rc alphaL alphaN ‖x‖) sigmaSq
          (exteriorInterference Ptx K Rc alphaL alphaN
            gMainBS gSideBS gMainMT gSideMT (M ω) ‖x‖)} := by
      have heq : (fun h : ℝ ↦ P {ω | beta < downlinkSINR Ptx G0 h (pathLoss K Rc alphaL alphaN ‖x‖)
          sigmaSq (exteriorInterference Ptx K Rc alphaL alphaN
            gMainBS gSideBS gMainMT gSideMT (M ω) ‖x‖)}) =
          fun h ↦ ∫⁻ ω, Ax.indicator 1 (h, ω) ∂P := funext fun h ↦ by
        have hmAx : MeasurableSet ((fun ω ↦ (h, ω)) ⁻¹' Ax) :=
          hAx.preimage (measurable_const.prodMk measurable_id)
        change P ((fun ω ↦ (h, ω)) ⁻¹' Ax) = _
        rw [← lintegral_indicator_one hmAx]
        exact lintegral_congr fun _ ↦ by simp [Ax, indicator]
      rw [heq]; exact Measurable.lintegral_prod_right' (measurable_const.indicator hAx)
    rw [lintegral_const_mul _ hm_tail,
      condSuccessProb_mark_eval hM halphaN hPtx hK hsigma hG0
        hgMainBS hgSideBS hgMainMT hgSideMT hbeta hx]
  have hnorm_e : ∀ {r : ℝ}, 0 ≤ r → ‖(WithLp.toLp 2 ![r, 0] : R2)‖ = r := fun {r} hr ↦ by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, Real.sqrt_sq hr]
  have hφ_eq_G : ∀ x : R2, φ x = G ‖x‖ := fun x ↦ by
    by_cases hx : 0 < ‖x‖
    · dsimp only [G]
      rw [hφ_eval x hx, hφ_eval (WithLp.toLp 2 ![‖x‖,
        0]) (by rw [hnorm_e (norm_nonneg x)]; exact hx),
        hnorm_e (norm_nonneg x)]
    · have hx0 : x = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hx) (norm_nonneg x))
      subst hx0
      have h0 : WithLp.toLp 2 ![(0 : ℝ), 0] = (0 : R2) := by ext i; fin_cases i <;> simp
      dsimp only [G]; rw [norm_zero, h0]
  let fL : ℝ → ℝ := fun r ↦ nearestBSDistPdf (rate : ℝ) r *
    Real.exp (-(beta * r ^ alphaL * sigmaSq / (Ptx * K * G0))) *
    Real.exp (-(∫ w in Ioc r Rc, interferenceLaplaceIntegrand (rate : ℝ) n k
        gMainBS gSideBS gMainMT gSideMT beta r alphaL alphaL w G0) -
      (∫ w in Ioi Rc, interferenceLaplaceIntegrand (rate : ℝ) n k
        gMainBS gSideBS gMainMT gSideMT beta r alphaL alphaN w G0))
  let fN : ℝ → ℝ := fun r ↦ Real.exp (-(beta * r ^ alphaN * sigmaSq / (Ptx * K * G0)) -
    (∫ w in Ioi r, interferenceLaplaceIntegrand (rate : ℝ) n k
      gMainBS gSideBS gMainMT gSideMT beta r alphaN alphaN w G0)) *
    nearestBSDistPdf (rate : ℝ) r
  have hG_eval : ∀ r : ℝ, 0 < r →
      ENNReal.ofReal ((rate : ℝ) * (2 * Real.pi)) * (ENNReal.ofReal r * G r) =
        if r < Rc then ENNReal.ofReal (fL r) else ENNReal.ofReal (fN r) := fun r hr ↦ by
    dsimp only [G, fL, fN]
    rw [hφ_eval (WithLp.toLp 2 ![r, 0]) (by rw [hnorm_e hr.le]; exact hr), hnorm_e hr.le]
    split_ifs <;>
    · rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), nearestBSDistPdf_def]
      congr 1; ring
  have hrate' : (0 : ℝ) < (rate : ℝ) := NNReal.coe_pos.mpr hrate
  have hint_pdf := integrableOn_nearestBSDistPdf_Ioi_zero hrate'
  have hm_rad : Measurable fun r : ℝ ↦ ENNReal.ofReal r * G r :=
    ENNReal.measurable_ofReal.mul hG_meas
  have hm_toReal : Measurable fun r : ℝ ↦
      (ENNReal.ofReal ((rate : ℝ) * (2 * Real.pi)) * (ENNReal.ofReal r * G r)).toReal :=
    (measurable_const.mul hm_rad).ennreal_toReal
  have hfL_nn : ∀ r ∈ Ioo (0 : ℝ) Rc, 0 ≤ fL r := fun r hr ↦ by
    have := nearestBSDistPdf_nonneg hrate'.le hr.1.le; positivity
  have hfN_nn : ∀ r ∈ Ioi Rc, 0 ≤ fN r := fun r hr ↦ by
    have := nearestBSDistPdf_nonneg hrate'.le (hRc.trans (mem_Ioi.mp hr).le); positivity
  have hfL_int : IntegrableOn fL (Ioc 0 Rc) := by
    refine (hint_pdf.mono_set Ioc_subset_Ioi_self).mono' ?_ ?_
    · rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact hm_toReal.aestronglyMeasurable.congr
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ by
          dsimp only
          rw [hG_eval r hr.1, ite_eq_left_iff.mpr (fun h ↦ absurd hr.2 h),
            ENNReal.toReal_ofReal (hfL_nn r hr)])
    · rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ ?_
      rw [Real.norm_of_nonneg (hfL_nn r hr)]
      have h1 : Real.exp (-(beta * r ^ alphaL * sigmaSq / (Ptx * K * G0))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by
          have := Real.rpow_nonneg hr.1.le alphaL; positivity))
      have ha : 0 ≤ ∫ w in Ioc r Rc, interferenceLaplaceIntegrand (rate : ℝ) n k
          gMainBS gSideBS gMainMT gSideMT beta r alphaL alphaL w G0 :=
        setIntegral_nonneg (μ := volume) measurableSet_Ioc fun w hw ↦
          interferenceLaplaceIntegrand_nonneg n k hrate'.le hgMainBS hgSideBS hgMainMT
            hgSideMT hbeta hr.1.le (hr.1.le.trans hw.1.le) hG0.le
      have hb : 0 ≤ ∫ w in Ioi Rc, interferenceLaplaceIntegrand (rate : ℝ) n k
          gMainBS gSideBS gMainMT gSideMT beta r alphaL alphaN w G0 :=
        setIntegral_nonneg (μ := volume) measurableSet_Ioi fun w hw ↦
          interferenceLaplaceIntegrand_nonneg n k hrate'.le hgMainBS hgSideBS hgMainMT
            hgSideMT hbeta hr.1.le (hRc.trans (mem_Ioi.mp hw).le) hG0.le
      have h2 : Real.exp (-(∫ w in Ioc r Rc, interferenceLaplaceIntegrand (rate : ℝ) n k
          gMainBS gSideBS gMainMT gSideMT beta r alphaL alphaL w G0) -
        (∫ w in Ioi Rc, interferenceLaplaceIntegrand (rate : ℝ) n k
          gMainBS gSideBS gMainMT gSideMT beta r alphaL alphaN w G0)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      have hpdf := nearestBSDistPdf_nonneg hrate'.le hr.1.le
      calc fL r ≤ nearestBSDistPdf (rate : ℝ) r * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hpdf) h2 (Real.exp_pos _).le (by positivity)
        _ = nearestBSDistPdf (rate : ℝ) r := by ring
  have hfN_int : IntegrableOn fN (Ioi Rc) := by
    refine (hint_pdf.mono_set (Ioi_subset_Ioi hRc)).mono' ?_ ?_
    · exact hm_toReal.aestronglyMeasurable.congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ by
          dsimp only
          rw [hG_eval r (lt_of_le_of_lt hRc hr),
            ite_eq_right_iff.mpr (fun h ↦ absurd (mem_Ioi.mp hr) (not_lt.mpr h.le)),
            ENNReal.toReal_ofReal (hfN_nn r hr)])
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_
      have hr0 : 0 < r := lt_of_le_of_lt hRc hr
      rw [Real.norm_of_nonneg (hfN_nn r hr)]
      have ha : 0 ≤ beta * r ^ alphaN * sigmaSq / (Ptx * K * G0) := by
        have := Real.rpow_nonneg hr0.le alphaN; positivity
      have hb : 0 ≤ ∫ w in Ioi r, interferenceLaplaceIntegrand (rate : ℝ) n k
          gMainBS gSideBS gMainMT gSideMT beta r alphaN alphaN w G0 :=
        setIntegral_nonneg (μ := volume) measurableSet_Ioi fun w hw ↦
          interferenceLaplaceIntegrand_nonneg n k hrate'.le hgMainBS hgSideBS hgMainMT
            hgSideMT hbeta hr0.le (hr0.le.trans (mem_Ioi.mp hw).le) hG0.le
      have h1 : Real.exp (-(beta * r ^ alphaN * sigmaSq / (Ptx * K * G0)) -
          (∫ w in Ioi r, interferenceLaplaceIntegrand (rate : ℝ) n k
            gMainBS gSideBS gMainMT gSideMT beta r alphaN alphaN w G0)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      calc fN r ≤ 1 * nearestBSDistPdf (rate : ℝ) r :=
            mul_le_mul_of_nonneg_right h1 (nearestBSDistPdf_nonneg hrate'.le hr0.le)
        _ = nearestBSDistPdf (rate : ℝ) r := one_mul _
  have hlint_eq : P {ω | beta < pppDownlinkSINR Ptx K Rc alphaL alphaN sigmaSq
      gMainBS gSideBS gMainMT gSideMT (M ω) G0} =
      ENNReal.ofReal (condSuccessProb (rate : ℝ) Rc alphaL alphaN Ptx K sigmaSq n k
        gMainBS gSideBS gMainMT gSideMT beta G0) := by
    rw [hmecke, markedBSIntensity_def, lintegral_prod _ hψ_meas.aemeasurable]
    change ∫⁻ x, φ x ∂((rate : ℝ≥0∞) • volume) = _
    simp_rw [hφ_eq_G]
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_radial_fin_two hG_meas,
      show (rate : ℝ≥0∞) = ENNReal.ofReal (rate : ℝ) from ENNReal.ofReal_coe_nnreal.symm,
      ← mul_assoc, ← ENNReal.ofReal_mul (NNReal.coe_nonneg rate), ← lintegral_const_mul _ hm_rad,
      (Ioc_union_Ioi_eq_Ioi hRc).symm, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    have hL_eq : ∫⁻ r in Ioc 0 Rc,
        ENNReal.ofReal ((rate : ℝ) * (2 * Real.pi)) * (ENNReal.ofReal r * G r) =
        ENNReal.ofReal (∫ r in Ioc 0 Rc, fL r) := by
      rw [ofReal_integral_eq_lintegral_ofReal hfL_int
        (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ by
          have := nearestBSDistPdf_nonneg hrate'.le hr.1.le; positivity),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
        rw [hG_eval r hr.1, ite_eq_left_iff.mpr (fun h ↦ absurd hr.2 h)]
    have hN_eq : ∫⁻ r in Ioi Rc,
        ENNReal.ofReal ((rate : ℝ) * (2 * Real.pi)) * (ENNReal.ofReal r * G r) =
        ENNReal.ofReal (∫ r in Ioi Rc, fN r) := by
      rw [ofReal_integral_eq_lintegral_ofReal hfN_int
        (ae_restrict_of_forall_mem measurableSet_Ioi hfN_nn)]
      exact setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
        rw [hG_eval r (lt_of_le_of_lt hRc hr),
          ite_eq_right_iff.mpr (fun h ↦ absurd (mem_Ioi.mp hr) (not_lt.mpr h.le))]
    rw [hL_eq, hN_eq, ← ENNReal.ofReal_add
      (setIntegral_nonneg (μ := volume) measurableSet_Ioc fun r hr ↦ by
        have := nearestBSDistPdf_nonneg hrate'.le hr.1.le; positivity)
      (setIntegral_nonneg (μ := volume) measurableSet_Ioi hfN_nn), condSuccessProb_def]
  rw [sinrSuccessProb_def, hlint_eq,
    ENNReal.toReal_ofReal (condSuccessProb_nonneg alphaL alphaN Ptx K sigmaSq n k
      gMainBS gSideBS gMainMT gSideMT beta G0 (NNReal.coe_nonneg rate) hRc)]

private theorem servingGainMeasure_singleton (lam v tau : ℝ) (n k : ℕ) (st : AntennaGainState) :
    servingGainMeasure lam v tau n k {st} =
      ENNReal.ofReal (servingGainWeight lam v tau n k st) := by
  rw [servingGainMeasure_def]
  change (∑ s ∈ ({.mm, .ms, .sm, .ss} : Finset AntennaGainState),
    ENNReal.ofReal (servingGainWeight lam v tau n k s) • Measure.dirac s) {st} = _
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_singleton, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton st)]
  cases st <;> simp

/-- **Lemma 1 (Total Success Probability, Section III, Equation (10)).**
Averaging the marked-PPP downlink SINR over an independent four-state serving antenna gain
`S₀` with law `servingGainMeasure (rate : ℝ) v tau n k` yields `successProb`. -/
theorem lemma_one_successProb_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedBSPoint} {rate : ℝ≥0} {n k : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (markedBSIntensity rate n k))
    {S₀ : Ω → AntennaGainState} (hS₀_meas : Measurable S₀) (hIndep : IndepFun M S₀ P)
    {Rc alphaL alphaN Ptx K sigmaSq gMainBS gSideBS gMainMT gSideMT beta v tau : ℝ}
    (hS₀_law : P.map S₀ = servingGainMeasure (rate : ℝ) v tau n k)
    (hrate : 0 < rate) (hv : 0 ≤ v) (htau : 0 ≤ tau) (hRc : 0 ≤ Rc) (halphaN : 2 < alphaN)
    (hPtx : 0 < Ptx) (hK : 0 < K) (hsigma : 0 < sigmaSq)
    (hgMainBS : 0 < gMainBS) (hgSideBS : 0 < gSideBS)
    (hgMainMT : 0 < gMainMT) (hgSideMT : 0 < gSideMT) (hbeta : 0 ≤ beta) :
    sinrSuccessProb P
      (fun ω ↦ pppDownlinkSINR Ptx K Rc alphaL alphaN sigmaSq
        gMainBS gSideBS gMainMT gSideMT (M ω)
        ((S₀ ω).gain gMainBS gSideBS gMainMT gSideMT)) beta =
      successProb (rate : ℝ) v tau Rc alphaL alphaN Ptx K sigmaSq n k
        gMainBS gSideBS gMainMT gSideMT beta := by
  have : IsProbabilityMeasure P := hM.isProbabilityMeasure
  have : SigmaFinite (markedBSIntensity rate n k) := sigmaFinite_markedBSIntensity rate n k
  have hgain_pos : ∀ st : AntennaGainState,
      0 < st.gain gMainBS gSideBS gMainMT gSideMT := fun st ↦ by
    cases st <;> simp only [AntennaGainState.gain_mm, AntennaGainState.gain_ms,
      AntennaGainState.gain_sm, AntennaGainState.gain_ss] <;> positivity
  let A : AntennaGainState → Set Ω := fun st ↦
    {ω | S₀ ω = st} ∩ {ω | beta < pppDownlinkSINR Ptx K Rc alphaL alphaN sigmaSq
      gMainBS gSideBS gMainMT gSideMT (M ω) (st.gain gMainBS gSideBS gMainMT gSideMT)}
  have hU : {ω | beta < pppDownlinkSINR Ptx K Rc alphaL alphaN sigmaSq
      gMainBS gSideBS gMainMT gSideMT (M ω) ((S₀ ω).gain gMainBS gSideBS gMainMT gSideMT)} =
      ⋃ st : AntennaGainState, A st := by
    ext ω; simp only [A, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun h ↦ ⟨S₀ ω, rfl, h⟩, fun ⟨st, hst, h⟩ ↦ hst.symm ▸ h⟩
  have hdisj : Pairwise (AEDisjoint P on A) := fun s t hne ↦
    (Set.disjoint_left.mpr fun ω hs ht ↦ by
      rcases hs with ⟨h1, _⟩; rcases ht with ⟨h2, _⟩; exact hne (h1.symm.trans h2)).aedisjoint
  have hnull : ∀ st : AntennaGainState, NullMeasurableSet (A st) P := fun st ↦
    (hS₀_meas (measurableSet_singleton st)).nullMeasurableSet.inter
      ((aemeasurable_pppDownlinkSINR hM hrate Ptx K Rc alphaL alphaN sigmaSq
        gMainBS gSideBS gMainMT gSideMT
        (st.gain gMainBS gSideBS gMainMT gSideMT)).nullMeasurable measurableSet_Ioi)
  have hfac : ∀ st : AntennaGainState,
      P (A st) = ENNReal.ofReal (servingGainWeight (rate : ℝ) v tau n k st) *
        P {ω | beta < pppDownlinkSINR Ptx K Rc alphaL alphaN sigmaSq
          gMainBS gSideBS gMainMT gSideMT (M ω) (st.gain gMainBS gSideBS gMainMT gSideMT)} := by
    intro st
    have hlaw_aem := aemeasurable_pppDownlinkSINR
      (Measure.isPoissonRandomMeasure_poissonLaw (markedBSIntensity rate n k)) hrate
      Ptx K Rc alphaL alphaN sigmaSq gMainBS gSideBS gMainMT gSideMT
      (st.gain gMainBS gSideBS gMainMT gSideMT)
    let f := hlaw_aem.mk _
    have hf_meas : Measurable f := hlaw_aem.measurable_mk
    have hae_M : ∀ᵐ ω ∂P, pppDownlinkSINR Ptx K Rc alphaL alphaN sigmaSq
        gMainBS gSideBS gMainMT gSideMT (M ω) (st.gain gMainBS gSideBS gMainMT gSideMT) =
        f (M ω) :=
      ae_of_ae_map hM.measurable.aemeasurable
        (by rw [hM.hasLaw_poissonLaw.map_eq]; exact hlaw_aem.ae_eq_mk)
    have hset_ae : ({ω | beta < pppDownlinkSINR Ptx K Rc alphaL alphaN sigmaSq
        gMainBS gSideBS gMainMT gSideMT (M ω) (st.gain gMainBS gSideBS gMainMT gSideMT)} : Set Ω)
        =ᵐ[P] M ⁻¹' (f ⁻¹' Ioi beta) :=
      hae_M.mono fun ω hω ↦ by simp [hω]
    have hinter_ae : A st =ᵐ[P] M ⁻¹' (f ⁻¹' Ioi beta) ∩ S₀ ⁻¹' {st} :=
      hae_M.mono fun ω hω ↦ by simp [A, hω, and_comm]
    have hind := indepFun_iff_measure_inter_preimage_eq_mul.mp hIndep
      (f ⁻¹' Ioi beta) {st} (hf_meas measurableSet_Ioi) (measurableSet_singleton st)
    rw [measure_congr hinter_ae, hind, mul_comm, ← measure_congr hset_ae,
      ← Measure.map_apply hS₀_meas (measurableSet_singleton st), hS₀_law,
      servingGainMeasure_singleton (rate : ℝ) v tau n k st]
  rw [sinrSuccessProb_def, hU, measure_iUnion₀ hdisj hnull, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
  simp_rw [hfac, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (servingGainWeight_nonneg (NNReal.coe_nonneg rate) hv htau n k _)]
  have hcond : ∀ st : AntennaGainState,
      (P {ω | beta < pppDownlinkSINR Ptx K Rc alphaL alphaN sigmaSq
        gMainBS gSideBS gMainMT gSideMT (M ω) (st.gain gMainBS gSideBS gMainMT gSideMT)}).toReal =
        condSuccessProb (rate : ℝ) Rc alphaL alphaN Ptx K sigmaSq n k
          gMainBS gSideBS gMainMT gSideMT beta (st.gain gMainBS gSideBS gMainMT gSideMT) :=
    fun st ↦ by
      rw [← sinrSuccessProb_def]
      exact lemma_one_condSuccessProb_eq hM hrate hRc halphaN hPtx hK hsigma (hgain_pos st)
        hgMainBS.le hgSideBS.le hgMainMT.le hgSideMT.le hbeta
  simp_rw [hcond]
  change ∑ st ∈ ({.mm, .ms, .sm, .ss} : Finset AntennaGainState), _ = _
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_singleton, servingGainWeight_mm, servingGainWeight_ms,
    servingGainWeight_sm, servingGainWeight_ss, AntennaGainState.gain_mm, AntennaGainState.gain_ms,
    AntennaGainState.gain_sm, AntennaGainState.gain_ss, successProb_def, add_assoc]

/-- **Lemma 2 (Sub-6 GHz Conditional Success Probability, Section III).**
In the sub-6 GHz pure-NLOS regime (`pppSub6DownlinkSINR`), the conditional success probability
equals `sub6CondSuccessProb`. -/
theorem lemma_two_sub6CondSuccessProb_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedBSPoint} {rate : ℝ≥0} {n k : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (markedBSIntensity rate n k))
    {alphaN Ptx K sigmaSq gMainBS gSideBS gMainMT gSideMT beta G0 : ℝ}
    (hrate : 0 < rate) (halphaN : 2 < alphaN)
    (hPtx : 0 < Ptx) (hK : 0 < K) (hsigma : 0 < sigmaSq) (hG0 : 0 < G0)
    (hgMainBS : 0 ≤ gMainBS) (hgSideBS : 0 ≤ gSideBS)
    (hgMainMT : 0 ≤ gMainMT) (hgSideMT : 0 ≤ gSideMT) (hbeta : 0 ≤ beta) :
    sinrSuccessProb P
      (fun ω ↦ pppSub6DownlinkSINR Ptx K alphaN sigmaSq
        gMainBS gSideBS gMainMT gSideMT (M ω) G0) beta =
      sub6CondSuccessProb (rate : ℝ) alphaN Ptx K sigmaSq n k
        gMainBS gSideBS gMainMT gSideMT beta G0 := by
  simp_rw [pppSub6DownlinkSINR_def]
  rw [lemma_one_condSuccessProb_eq hM hrate le_rfl halphaN hPtx hK hsigma hG0
    hgMainBS hgSideBS hgMainMT hgSideMT hbeta, condSuccessProb_zero_rc_eq_sub6CondSuccessProb]

/-- **Lemma 2 (Sub-6 GHz Total Success Probability, Section III).**
In the sub-6 GHz pure-NLOS regime (`pppSub6DownlinkSINR`), averaging over an independent
four-state serving antenna gain `S₀` yields `sub6SuccessProb`. -/
theorem lemma_two_sub6SuccessProb_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedBSPoint} {rate : ℝ≥0} {n k : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (markedBSIntensity rate n k))
    {S₀ : Ω → AntennaGainState} (hS₀_meas : Measurable S₀) (hIndep : IndepFun M S₀ P)
    {alphaN Ptx K sigmaSq gMainBS gSideBS gMainMT gSideMT beta v tau : ℝ}
    (hS₀_law : P.map S₀ = servingGainMeasure (rate : ℝ) v tau n k)
    (hrate : 0 < rate) (hv : 0 ≤ v) (htau : 0 ≤ tau) (halphaN : 2 < alphaN)
    (hPtx : 0 < Ptx) (hK : 0 < K) (hsigma : 0 < sigmaSq)
    (hgMainBS : 0 < gMainBS) (hgSideBS : 0 < gSideBS)
    (hgMainMT : 0 < gMainMT) (hgSideMT : 0 < gSideMT) (hbeta : 0 ≤ beta) :
    sinrSuccessProb P
      (fun ω ↦ pppSub6DownlinkSINR Ptx K alphaN sigmaSq
        gMainBS gSideBS gMainMT gSideMT (M ω)
        ((S₀ ω).gain gMainBS gSideBS gMainMT gSideMT)) beta =
      sub6SuccessProb (rate : ℝ) v tau alphaN Ptx K sigmaSq n k
        gMainBS gSideBS gMainMT gSideMT beta := by
  simp_rw [pppSub6DownlinkSINR_def]
  rw [lemma_one_successProb_eq hM hS₀_meas hIndep hS₀_law hrate hv htau le_rfl halphaN
    hPtx hK hsigma hgMainBS hgSideBS hgMainMT hgSideMT hbeta,
    successProb_zero_rc_eq_sub6SuccessProb]

/-- **A.e.-nonnegative layer-cake expectation formula for the capped ergodic Shannon rate.**
Generalizes `integral_log_one_add_min_eq_ergodicShannonRate` from everywhere nonnegative `sinr`
to almost-everywhere nonnegative `sinr`. -/
theorem integral_log_one_add_min_eq_ergodicShannonRate_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {sinr : Ω → ℝ} (W : ℝ) {Qmax : ℝ}
    (hmeas : AEMeasurable sinr P) (hsinr : ∀ᵐ ω ∂P, 0 ≤ sinr ω) (hQ : 0 ≤ Qmax) :
    W * (∫ ω, Real.log (1 + min (sinr ω) Qmax) ∂P) =
      ergodicShannonRate W Qmax (sinrSuccessProb P sinr) := by
  let sinr' : Ω → ℝ := fun ω ↦ max (sinr ω) 0
  have hcongr_int : ∫ ω, Real.log (1 + min (sinr ω) Qmax) ∂P =
      ∫ ω, Real.log (1 + min (sinr' ω) Qmax) ∂P :=
    integral_congr_ae (hsinr.mono fun ω hω ↦ by dsimp [sinr']; rw [max_eq_left hω])
  rw [hcongr_int, integral_log_one_add_min_eq_ergodicShannonRate P W (hmeas.max aemeasurable_const)
    (fun ω ↦ le_max_right (sinr ω) 0) hQ, ergodicShannonRate_def, ergodicShannonRate_def]
  congr 1
  refine intervalIntegral.integral_congr fun z hz ↦ ?_
  rw [uIcc_of_le hQ] at hz
  have hset : {ω | z < sinr' ω} = {ω | z < sinr ω} := by
    ext ω; simp only [sinr', mem_ofPred_eq, lt_max_iff]
    exact ⟨fun h ↦ h.resolve_right (not_lt.mpr hz.1), Or.inl⟩
  rw [sinrSuccessProb_def, sinrSuccessProb_def, hset]

private theorem aemeasurable_pppDownlinkSINR_gain {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedBSPoint} {rate : ℝ≥0} {n k : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (markedBSIntensity rate n k))
    {S₀ : Ω → AntennaGainState} (hS₀_meas : Measurable S₀) (hrate : 0 < rate)
    (Ptx K Rc alphaL alphaN sigmaSq gMainBS gSideBS gMainMT gSideMT : ℝ) :
    AEMeasurable (fun ω ↦ pppDownlinkSINR Ptx K Rc alphaL alphaN sigmaSq
      gMainBS gSideBS gMainMT gSideMT (M ω)
      ((S₀ ω).gain gMainBS gSideBS gMainMT gSideMT)) P := by
  have heq : (fun ω ↦ pppDownlinkSINR Ptx K Rc alphaL alphaN sigmaSq
      gMainBS gSideBS gMainMT gSideMT (M ω) ((S₀ ω).gain gMainBS gSideBS gMainMT gSideMT)) =
      ∑ st : AntennaGainState, {ω | S₀ ω = st}.indicator
        (fun ω ↦ pppDownlinkSINR Ptx K Rc alphaL alphaN sigmaSq
          gMainBS gSideBS gMainMT gSideMT (M ω)
          (st.gain gMainBS gSideBS gMainMT gSideMT)) := funext fun ω ↦ by
    rw [Finset.sum_apply, Finset.sum_eq_single (S₀ ω)]
    · rw [indicator_of_mem rfl]
    · intro st _ hne; rw [indicator_of_notMem (Ne.symm hne)]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [heq]
  exact Finset.aemeasurable_sum _ fun st _ ↦
    (aemeasurable_pppDownlinkSINR hM hrate Ptx K Rc alphaL alphaN sigmaSq
      gMainBS gSideBS gMainMT gSideMT (st.gain gMainBS gSideBS gMainMT gSideMT)).indicator
      (hS₀_meas (measurableSet_singleton st))

private theorem ae_pppDownlinkSINR_gain_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedBSPoint} {rate : ℝ≥0} {n k : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (markedBSIntensity rate n k))
    (S₀ : Ω → AntennaGainState) (hrate : 0 < rate)
    {Ptx K sigmaSq gMainBS gSideBS gMainMT gSideMT : ℝ} (Rc alphaL alphaN : ℝ)
    (hPtx : 0 ≤ Ptx) (hK : 0 ≤ K) (hsigma : 0 ≤ sigmaSq)
    (hgMainBS : 0 ≤ gMainBS) (hgSideBS : 0 ≤ gSideBS)
    (hgMainMT : 0 ≤ gMainMT) (hgSideMT : 0 ≤ gSideMT) :
    ∀ᵐ ω ∂P, 0 ≤ pppDownlinkSINR Ptx K Rc alphaL alphaN sigmaSq
      gMainBS gSideBS gMainMT gSideMT (M ω)
      ((S₀ ω).gain gMainBS gSideBS gMainMT gSideMT) :=
  (ae_all_iff.mpr fun st : AntennaGainState ↦ ae_pppDownlinkSINR_nonneg hM hrate Rc alphaL alphaN
    gMainBS gSideBS gMainMT gSideMT hPtx hK hsigma
    (st.gain_nonneg hgMainBS hgSideBS hgMainMT hgSideMT)).mono fun ω hω ↦ hω (S₀ ω)

/-- **Theorem 1 (Marked-PPP Ergodic Shannon Rate, Section III, Equation (13)).**
For the marked homogeneous planar PPP downlink SINR with independent four-state serving antenna
gain `S₀`, carrier bandwidth `W`, and SINR cap `0 ≤ Qmax`, the expected capped Shannon rate equals
`modelErgodicShannonRate`. -/
theorem theorem_one_pppErgodicShannonRate_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedBSPoint} {rate : ℝ≥0} {n k : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (markedBSIntensity rate n k))
    {S₀ : Ω → AntennaGainState} (hS₀_meas : Measurable S₀) (hIndep : IndepFun M S₀ P)
    {W Qmax Rc alphaL alphaN Ptx K sigmaSq gMainBS gSideBS gMainMT gSideMT v tau : ℝ}
    (hS₀_law : P.map S₀ = servingGainMeasure (rate : ℝ) v tau n k)
    (hrate : 0 < rate) (hv : 0 ≤ v) (htau : 0 ≤ tau) (hRc : 0 ≤ Rc) (halphaN : 2 < alphaN)
    (hPtx : 0 < Ptx) (hK : 0 < K) (hsigma : 0 < sigmaSq)
    (hgMainBS : 0 < gMainBS) (hgSideBS : 0 < gSideBS)
    (hgMainMT : 0 < gMainMT) (hgSideMT : 0 < gSideMT) (hQ : 0 ≤ Qmax) :
    W * (∫ ω, Real.log (1 + min (pppDownlinkSINR Ptx K Rc alphaL alphaN sigmaSq
          gMainBS gSideBS gMainMT gSideMT (M ω)
          ((S₀ ω).gain gMainBS gSideBS gMainMT gSideMT)) Qmax) ∂P) =
      modelErgodicShannonRate W Qmax (rate : ℝ) v tau Rc alphaL alphaN Ptx K sigmaSq n k
        gMainBS gSideBS gMainMT gSideMT := by
  have : IsProbabilityMeasure P := hM.isProbabilityMeasure
  rw [integral_log_one_add_min_eq_ergodicShannonRate_ae P W
      (aemeasurable_pppDownlinkSINR_gain hM hS₀_meas hrate Ptx K Rc alphaL alphaN sigmaSq
        gMainBS gSideBS gMainMT gSideMT)
      (ae_pppDownlinkSINR_gain_nonneg hM S₀ hrate Rc alphaL alphaN hPtx.le hK.le hsigma.le
        hgMainBS.le hgSideBS.le hgMainMT.le hgSideMT.le) hQ,
    modelErgodicShannonRate_def, ergodicShannonRate_def, ergodicShannonRate_def]
  congr 1
  refine intervalIntegral.integral_congr fun z hz ↦ ?_
  rw [uIcc_of_le hQ] at hz
  rw [lemma_one_successProb_eq hM hS₀_meas hIndep hS₀_law hrate hv htau hRc halphaN
    hPtx hK hsigma hgMainBS hgSideBS hgMainMT hgSideMT hz.1]

/-- **Theorem 1 (Sub-6 GHz Pure-NLOS Marked-PPP Ergodic Shannon Rate, Section III).**
In the sub-6 GHz pure-NLOS regime (`pppSub6DownlinkSINR`), the expected capped Shannon rate
equals `ergodicShannonRate W Qmax (sub6SuccessProb ...)`. -/
theorem theorem_one_pppSub6ErgodicShannonRate_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedBSPoint} {rate : ℝ≥0} {n k : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (markedBSIntensity rate n k))
    {S₀ : Ω → AntennaGainState} (hS₀_meas : Measurable S₀) (hIndep : IndepFun M S₀ P)
    {W Qmax alphaN Ptx K sigmaSq gMainBS gSideBS gMainMT gSideMT v tau : ℝ}
    (hS₀_law : P.map S₀ = servingGainMeasure (rate : ℝ) v tau n k)
    (hrate : 0 < rate) (hv : 0 ≤ v) (htau : 0 ≤ tau) (halphaN : 2 < alphaN)
    (hPtx : 0 < Ptx) (hK : 0 < K) (hsigma : 0 < sigmaSq)
    (hgMainBS : 0 < gMainBS) (hgSideBS : 0 < gSideBS)
    (hgMainMT : 0 < gMainMT) (hgSideMT : 0 < gSideMT) (hQ : 0 ≤ Qmax) :
    W * (∫ ω, Real.log (1 + min (pppSub6DownlinkSINR Ptx K alphaN sigmaSq
          gMainBS gSideBS gMainMT gSideMT (M ω)
          ((S₀ ω).gain gMainBS gSideBS gMainMT gSideMT)) Qmax) ∂P) =
      ergodicShannonRate W Qmax
        (sub6SuccessProb (rate : ℝ) v tau alphaN Ptx K sigmaSq n k
          gMainBS gSideBS gMainMT gSideMT) := by
  simp_rw [pppSub6DownlinkSINR_def]
  rw [theorem_one_pppErgodicShannonRate_eq hM hS₀_meas hIndep hS₀_law hrate hv htau le_rfl
    halphaN hPtx hK hsigma hgMainBS hgSideBS hgMainMT hgSideMT hQ, modelErgodicShannonRate_def]
  congr 1; ext z; exact successProb_zero_rc_eq_sub6SuccessProb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- **Non-vacuity witness for Lemma 1, Lemma 2, and Theorem 1 on the marked planar PPP model.**
Constructs the concrete product probability space `(markedBSIntensity 1 1 1).poissonLaw ×
servingGainMeasure 1 1 1 1 1` and verifies all standing hypotheses together with the conclusions
of Lemma 1, Lemma 2, and Theorem 1 at positive physical parameters. -/
theorem exists_markedPPP_lemma_one_theorem_one_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (M : Ω → Measure MarkedBSPoint) (S₀ : Ω → AntennaGainState),
      TauCeti.Probability.IsPoissonRandomMeasure P M (markedBSIntensity 1 1 1) ∧
      Measurable S₀ ∧ IndepFun M S₀ P ∧ P.map S₀ = servingGainMeasure 1 1 1 1 1 ∧
      sinrSuccessProb P
        (fun ω ↦ pppDownlinkSINR 1 1 1 2 3 1 2 (1 / 2) 2 (1 / 2) (M ω)
          ((S₀ ω).gain 2 (1 / 2) 2 (1 / 2))) 1 =
        successProb 1 1 1 1 2 3 1 1 1 1 1 2 (1 / 2) 2 (1 / 2) 1 ∧
      sinrSuccessProb P
        (fun ω ↦ pppSub6DownlinkSINR 1 1 3 1 2 (1 / 2) 2 (1 / 2) (M ω)
          ((S₀ ω).gain 2 (1 / 2) 2 (1 / 2))) 1 =
        sub6SuccessProb 1 1 1 3 1 1 1 1 1 2 (1 / 2) 2 (1 / 2) 1 ∧
      1 * (∫ ω, Real.log (1 + min (pppDownlinkSINR 1 1 1 2 3 1 2 (1 / 2) 2 (1 / 2) (M ω)
            ((S₀ ω).gain 2 (1 / 2) 2 (1 / 2))) 1) ∂P) =
        modelErgodicShannonRate 1 1 1 1 1 1 2 3 1 1 1 1 1 2 (1 / 2) 2 (1 / 2) := by
  have : SigmaFinite (markedBSIntensity 1 1 1) := sigmaFinite_markedBSIntensity 1 1 1
  have : IsProbabilityMeasure (servingGainMeasure 1 1 1 1 1) :=
    isProbabilityMeasure_servingGainMeasure zero_le_one zero_le_one zero_le_one 1 1
  let μ₁ := (markedBSIntensity 1 1 1).poissonLaw
  let μ₂ := servingGainMeasure 1 1 1 1 1
  let P := μ₁.prod μ₂
  have hM_law : P.map Prod.fst = μ₁ := by simp [P, Measure.map_fst_prod]
  have hS_law : P.map Prod.snd = μ₂ := by simp [P, Measure.map_snd_prod]
  have hM : TauCeti.Probability.IsPoissonRandomMeasure P Prod.fst (markedBSIntensity 1 1 1) :=
    (TauCeti.Probability.isPoissonRandomMeasure_iff_hasLaw_poissonLaw measurable_fst).mpr
      ⟨measurable_fst.aemeasurable, hM_law⟩
  have hIndep : IndepFun (Prod.fst : Measure MarkedBSPoint × AntennaGainState → _) Prod.snd P :=
    indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t hs ht ↦ by
      have h1 : (Prod.fst ⁻¹' s : Set (Measure MarkedBSPoint × AntennaGainState)) =
          s ×ˢ Set.univ := by ext ⟨a, b⟩; simp
      have h2 : (Prod.snd ⁻¹' t : Set (Measure MarkedBSPoint × AntennaGainState)) =
          Set.univ ×ˢ t := by ext ⟨a, b⟩; simp
      rw [h1, h2, Set.prod_inter_prod, Set.inter_univ, Set.univ_inter,
        Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
        measure_univ, measure_univ, mul_one, one_mul]
  refine ⟨Measure MarkedBSPoint × AntennaGainState, inferInstance, P, Prod.fst, Prod.snd,
    hM, measurable_snd, hIndep, hS_law, ?_, ?_, ?_⟩
  · simpa using lemma_one_successProb_eq hM measurable_snd hIndep (by simpa using hS_law)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · simpa using lemma_two_sub6SuccessProb_eq hM measurable_snd hIndep (by simpa using hS_law)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · simpa using theorem_one_pppErgodicShannonRate_eq hM measurable_snd hIndep
      (W := 1) (Qmax := 1) (Rc := 1) (alphaL := 2) (alphaN := 3) (Ptx := 1) (K := 1)
      (sigmaSq := 1) (gMainBS := 2) (gSideBS := 1 / 2) (gMainMT := 2) (gSideMT := 1 / 2)
      (v := 1) (tau := 1) (by simpa using hS_law)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)

/-! ### Integral-Level Disproof of the Literal Equation (12) Display -/

private abbrev eq12InterfIntegrand (r w : ℝ) : ℝ :=
  interferenceLaplaceIntegrand 10 1 1 2 (1 / 2) 2 (1 / 2) 1 r 3 3 w 1

private theorem eq12InterfIntegrand_scale {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    eq12InterfIntegrand r (r * u) = r * eq12InterfIntegrand 1 u := by
  have hmul : (r * u) ^ (3 : ℝ) = r ^ (3 : ℝ) * u ^ (3 : ℝ) := Real.mul_rpow hr.le hu.le
  have hr3 : r ^ (3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr 3).ne'
  have hu3 : u ^ (3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hu 3).ne'
  have hratio : ∀ c : ℝ,
      1 * r ^ (3 : ℝ) * c / (1 * (r * u) ^ (3 : ℝ)) =
        1 * (1 : ℝ) ^ (3 : ℝ) * c / (1 * u ^ (3 : ℝ)) := fun c ↦ by
    rw [hmul, Real.one_rpow]; field_simp [hr3, hu3]
  dsimp only [eq12InterfIntegrand]
  rw [interferenceLaplaceIntegrand_def, interferenceLaplaceIntegrand_def]
  have h1 := hratio (2 * 2)
  have h2 := hratio (2 * (1 / 2))
  have h3 := hratio ((1 / 2) * 2)
  have h4 := hratio ((1 / 2) * (1 / 2))
  simp only [mul_assoc] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]
  ring

private theorem integral_eq12InterfIntegrand_eq_mul_sq {r : ℝ} (hr : 0 < r) :
    (∫ w in Ioi r, eq12InterfIntegrand r w) =
      (∫ u in Ioi (1 : ℝ), eq12InterfIntegrand 1 u) * r ^ 2 := by
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi (eq12InterfIntegrand r) (1 : ℝ) hr
  rw [mul_one, smul_eq_mul] at hcomp
  have hcongr : ∫ u in Ioi (1 : ℝ), eq12InterfIntegrand r (r * u) =
      r * ∫ u in Ioi (1 : ℝ), eq12InterfIntegrand 1 u := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦
      eq12InterfIntegrand_scale hr (lt_trans zero_lt_one (mem_Ioi.mp hu))
  rw [hcongr] at hcomp
  have hr_ne : r ≠ 0 := hr.ne'
  have hmul := congrArg (r * ·) hcomp
  rw [mul_inv_cancel_left₀ hr_ne] at hmul
  linarith [hmul.symm, show r * (r * ∫ u in Ioi (1 : ℝ), eq12InterfIntegrand 1 u) =
    (∫ u in Ioi (1 : ℝ), eq12InterfIntegrand 1 u) * r ^ 2 by ring]

private theorem eq12InterfIntegrand_one_bound {u : ℝ} (hu : 0 < u) :
    eq12InterfIntegrand 1 u ≤ 80 * Real.pi * u ^ (-(2 : ℝ)) := by
  dsimp only [eq12InterfIntegrand]
  rw [interferenceLaplaceIntegrand_eq_pos_sum 10 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) zero_le_one zero_le_one hu.le zero_le_one]
  have hu3 : 0 < u ^ (3 : ℝ) := Real.rpow_pos_of_pos hu 3
  have hstep : ∀ g : ℝ, 0 ≤ g → g ≤ 4 →
      (1 * (1 : ℝ) ^ (3 : ℝ) * g / (1 * u ^ (3 : ℝ))) /
        (1 + 1 * (1 : ℝ) ^ (3 : ℝ) * g / (1 * u ^ (3 : ℝ))) ≤ 4 / u ^ (3 : ℝ) := by
    intro g hg0 hg4
    have hx0 : 0 ≤ 1 * (1 : ℝ) ^ (3 : ℝ) * g / (1 * u ^ (3 : ℝ)) := by positivity
    calc
      (1 * (1 : ℝ) ^ (3 : ℝ) * g / (1 * u ^ (3 : ℝ))) /
          (1 + 1 * (1 : ℝ) ^ (3 : ℝ) * g / (1 * u ^ (3 : ℝ)))
        ≤ 1 * (1 : ℝ) ^ (3 : ℝ) * g / (1 * u ^ (3 : ℝ)) := div_le_self hx0 (by linarith)
      _ = g / u ^ (3 : ℝ) := by rw [Real.one_rpow]; ring
      _ ≤ 4 / u ^ (3 : ℝ) := div_le_div_of_nonneg_right hg4 hu3.le
  have hmm := hstep (2 * 2) (by norm_num) (by norm_num)
  have hms := hstep (2 * (1 / 2)) (by norm_num) (by norm_num)
  have hsm := hstep ((1 / 2) * 2) (by norm_num) (by norm_num)
  have hss := hstep ((1 / 2) * (1 / 2)) (by norm_num) (by norm_num)
  simp only [mul_assoc] at hmm hms hsm hss ⊢
  have hpMM := (interfGainProbMM_pos 1 1).le
  have hpMS := interfGainProbMS_nonneg 1 1
  have hpSM := interfGainProbSM_nonneg 1 1
  have hpSS := interfGainProbSS_nonneg 1 1
  have hsum_le :
      interfGainProbMM 1 1 *
          ((1 * ((1 : ℝ) ^ (3 : ℝ) * (2 * 2)) / (1 * u ^ (3 : ℝ))) /
            (1 + 1 * ((1 : ℝ) ^ (3 : ℝ) * (2 * 2)) / (1 * u ^ (3 : ℝ)))) +
        interfGainProbMS 1 1 *
          ((1 * ((1 : ℝ) ^ (3 : ℝ) * (2 * (1 / 2))) / (1 * u ^ (3 : ℝ))) /
            (1 + 1 * ((1 : ℝ) ^ (3 : ℝ) * (2 * (1 / 2))) / (1 * u ^ (3 : ℝ)))) +
        interfGainProbSM 1 1 *
          ((1 * ((1 : ℝ) ^ (3 : ℝ) * ((1 / 2) * 2)) / (1 * u ^ (3 : ℝ))) /
            (1 + 1 * ((1 : ℝ) ^ (3 : ℝ) * ((1 / 2) * 2)) / (1 * u ^ (3 : ℝ)))) +
        interfGainProbSS 1 1 *
          ((1 * ((1 : ℝ) ^ (3 : ℝ) * ((1 / 2) * (1 / 2))) / (1 * u ^ (3 : ℝ))) /
            (1 + 1 * ((1 : ℝ) ^ (3 : ℝ) * ((1 / 2) * (1 / 2))) / (1 * u ^ (3 : ℝ)))) ≤
        4 / u ^ (3 : ℝ) := by
    calc
      _ ≤ interfGainProbMM 1 1 * (4 / u ^ (3 : ℝ)) +
            interfGainProbMS 1 1 * (4 / u ^ (3 : ℝ)) +
            interfGainProbSM 1 1 * (4 / u ^ (3 : ℝ)) +
            interfGainProbSS 1 1 * (4 / u ^ (3 : ℝ)) := by gcongr
      _ = (interfGainProbMM 1 1 + interfGainProbMS 1 1 + interfGainProbSM 1 1 +
            interfGainProbSS 1 1) * (4 / u ^ (3 : ℝ)) := by ring
      _ = 4 / u ^ (3 : ℝ) := by rw [sum_interfGainProb 1 1, one_mul]
  have hpow_eq : (4 / u ^ (3 : ℝ)) * u = 4 * u ^ (-(2 : ℝ)) := by
    have h3 : u ^ (3 : ℝ) = u ^ (3 : ℕ) := by norm_cast
    have h2 : u ^ (-(2 : ℝ)) = (u ^ (2 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hu.le]; norm_cast
    rw [h3, h2]
    have hu_ne : u ≠ 0 := hu.ne'
    field_simp [hu_ne]
  have h20pi : 0 ≤ 2 * (Real.pi * 10) := by positivity
  calc
    2 * (Real.pi * (10 * (_ * u)))
      = (2 * (Real.pi * 10)) * (_ * u) := by ring
    _ ≤ (2 * (Real.pi * 10)) * ((4 / u ^ (3 : ℝ)) * u) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_le hu.le) h20pi
    _ = 80 * (Real.pi * u ^ (-(2 : ℝ))) := by rw [hpow_eq]; ring

private theorem integral_eq12InterfIntegrand_one_bounds :
    0 ≤ (∫ u in Ioi (1 : ℝ), eq12InterfIntegrand 1 u) ∧
      (∫ u in Ioi (1 : ℝ), eq12InterfIntegrand 1 u) ≤ 80 * Real.pi := by
  have hnn : ∀ u ∈ Ioi (1 : ℝ), 0 ≤ eq12InterfIntegrand 1 u := fun u hu ↦
    interferenceLaplaceIntegrand_nonneg 1 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) zero_le_one zero_le_one
      (lt_trans zero_lt_one (mem_Ioi.mp hu)).le zero_le_one
  refine ⟨setIntegral_nonneg measurableSet_Ioi hnn, ?_⟩
  have hdom_int : IntegrableOn (fun u : ℝ ↦ 80 * Real.pi * u ^ (-(2 : ℝ))) (Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) zero_lt_one).const_mul _
  have hmeas : Measurable (eq12InterfIntegrand 1) := by
    have heq : eq12InterfIntegrand 1 = fun w ↦
        2 * Real.pi * 10 *
          (1 - interfGainProbMM 1 1 / (1 + 1 * (1 : ℝ) ^ (3 : ℝ) * 2 * 2 / (1 * w ^ (3 : ℝ)))
             - interfGainProbMS 1 1 /
                 (1 + 1 * (1 : ℝ) ^ (3 : ℝ) * 2 * (1 / 2) / (1 * w ^ (3 : ℝ)))
             - interfGainProbSM 1 1 /
                 (1 + 1 * (1 : ℝ) ^ (3 : ℝ) * (1 / 2) * 2 / (1 * w ^ (3 : ℝ)))
             - interfGainProbSS 1 1 /
                 (1 + 1 * (1 : ℝ) ^ (3 : ℝ) * (1 / 2) * (1 / 2) / (1 * w ^ (3 : ℝ)))) * w :=
      funext fun _ ↦ interferenceLaplaceIntegrand_def ..
    rw [heq]; fun_prop
  have hF_int : IntegrableOn (eq12InterfIntegrand 1) (Ioi (1 : ℝ)) := by
    refine hdom_int.mono' hmeas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
    rw [Real.norm_of_nonneg (hnn u hu)]
    exact eq12InterfIntegrand_one_bound (lt_trans zero_lt_one (mem_Ioi.mp hu))
  calc
    ∫ u in Ioi (1 : ℝ), eq12InterfIntegrand 1 u
      ≤ ∫ u in Ioi (1 : ℝ), 80 * Real.pi * u ^ (-(2 : ℝ)) :=
        setIntegral_mono_on hF_int hdom_int measurableSet_Ioi fun u hu ↦
          eq12InterfIntegrand_one_bound (lt_trans zero_lt_one (mem_Ioi.mp hu))
    _ = 80 * Real.pi * ∫ u in Ioi (1 : ℝ), u ^ (-(2 : ℝ)) := integral_const_mul _ _
    _ = 80 * Real.pi := by
        rw [integral_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) zero_lt_one]
        norm_num

private theorem eq12_exp_tail_lt_lower :
    Real.exp (-10 * Real.pi) < (45 / 8192 : ℝ) * Real.exp (-(45 / 8 : ℝ) * Real.pi) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp13 : (8192 : ℝ) < Real.exp 13 := by
    have hpow : (2 : ℝ) ^ 13 < (Real.exp 1) ^ 13 :=
      pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    have he13 : (Real.exp 1) ^ 13 = Real.exp 13 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [he13] at hpow
    linarith [show (2 : ℝ) ^ 13 = 8192 by norm_num]
  have harg : (13 : ℝ) < (35 / 8 : ℝ) * Real.pi := by linarith
  have hbig : (8192 : ℝ) < Real.exp ((35 / 8 : ℝ) * Real.pi) :=
    lt_trans hexp13 (Real.exp_lt_exp.mpr harg)
  have hfac : (1 : ℝ) < (45 / 8192 : ℝ) * Real.exp ((35 / 8 : ℝ) * Real.pi) := by linarith
  have hmul := mul_lt_mul_of_pos_left hfac (Real.exp_pos (-10 * Real.pi))
  have hcomb : Real.exp (-10 * Real.pi) * Real.exp ((35 / 8 : ℝ) * Real.pi) =
      Real.exp (-(45 / 8 : ℝ) * Real.pi) := by
    rw [← Real.exp_add]; congr 1; ring
  linarith [show Real.exp (-10 * Real.pi) * ((45 / 8192 : ℝ) * Real.exp ((35 / 8 : ℝ) * Real.pi)) =
      (45 / 8192 : ℝ) * Real.exp (-(45 / 8 : ℝ) * Real.pi) by
    rw [← hcomb]; ring]

/-- **Integral-level disproof of the literal Equation (12) display.**
At strictly positive physical parameters (`lam = 10`, `alphaL = 2`, `alphaN = 3`, `Ptx = 1`,
`K = 1`, `sigmaSq = 1`, `n = 1`, `k = 1`, `gMainBS = 2`, `gSideBS = 1 / 2`, `gMainMT = 2`,
`gSideMT = 1 / 2`, `beta = 1`, `G0 = 1`), the literal Equation (12) integral retaining `alphaL` in
the thermal-noise exponential is strictly smaller than the pure-NLOS integral
`sub6CondSuccessProb`. -/
theorem literalSub6CondSuccessProb_lt_sub6CondSuccessProb_example :
    literalSub6CondSuccessProb 10 2 3 1 1 1 1 1 2 (1 / 2) 2 (1 / 2) 1 1 <
      sub6CondSuccessProb 10 3 1 1 1 1 1 2 (1 / 2) 2 (1 / 2) 1 1 := by
  set C : ℝ := ∫ u in Ioi (1 : ℝ), eq12InterfIntegrand 1 u
  obtain ⟨hC0, hC80⟩ := integral_eq12InterfIntegrand_one_bounds
  let fL : ℝ → ℝ := fun r ↦
    nearestBSDistPdf 10 r * Real.exp (-(r ^ 2)) * Real.exp (-(C * r ^ 2))
  let fN : ℝ → ℝ := fun r ↦
    nearestBSDistPdf 10 r * Real.exp (-(r ^ 3)) * Real.exp (-(C * r ^ 2))
  have hL_eq : literalSub6CondSuccessProb 10 2 3 1 1 1 1 1 2 (1 / 2) 2 (1 / 2) 1 1 =
      ∫ r in Ioi (0 : ℝ), fL r := by
    rw [literalSub6CondSuccessProb_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [literalSub6NoiseIntegrand_def, integral_eq12InterfIntegrand_eq_mul_sq (mem_Ioi.mp hr)]
    dsimp only [fL, C]
    have hr2 : r ^ (2 : ℝ) = r ^ (2 : ℕ) := by norm_cast
    rw [hr2]; ring_nf
  have hN_eq : sub6CondSuccessProb 10 3 1 1 1 1 1 2 (1 / 2) 2 (1 / 2) 1 1 =
      ∫ r in Ioi (0 : ℝ), fN r := by
    rw [sub6CondSuccessProb_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [integral_eq12InterfIntegrand_eq_mul_sq (mem_Ioi.mp hr)]
    dsimp only [fN, C]
    have hr3 : r ^ (3 : ℝ) = r ^ (3 : ℕ) := by norm_cast
    rw [hr3]; ring_nf
  rw [hL_eq, hN_eq]
  have hpdf_cont : Continuous (nearestBSDistPdf 10) := by
    rw [show nearestBSDistPdf 10 =
        fun r ↦ 2 * Real.pi * 10 * r * Real.exp (-10 * Real.pi * r ^ 2)
      from funext (nearestBSDistPdf_def 10)]
    fun_prop
  have hpdf_int : IntegrableOn (nearestBSDistPdf 10) (Ioi (0 : ℝ)) :=
    integrableOn_nearestBSDistPdf_Ioi_zero (by norm_num)
  have h10 : (0 : ℝ) ≤ 10 := by norm_num
  have hfL_nn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ fL r := fun r hr ↦ by
    have := nearestBSDistPdf_nonneg h10 (mem_Ioi.mp hr).le; positivity
  have hfN_nn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ fN r := fun r hr ↦ by
    have := nearestBSDistPdf_nonneg h10 (mem_Ioi.mp hr).le; positivity
  have hfL_le_pdf : ∀ r ∈ Ioi (0 : ℝ), fL r ≤ nearestBSDistPdf 10 r := fun r hr ↦ by
    have hpdf := nearestBSDistPdf_nonneg h10 (mem_Ioi.mp hr).le
    have h1 : Real.exp (-(r ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h2 : Real.exp (-(C * r ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    calc fL r ≤ nearestBSDistPdf 10 r * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hpdf) h2 (Real.exp_pos _).le (by positivity)
      _ = nearestBSDistPdf 10 r := by ring
  have hfN_le_pdf : ∀ r ∈ Ioi (0 : ℝ), fN r ≤ nearestBSDistPdf 10 r := fun r hr ↦ by
    have hr0 := (mem_Ioi.mp hr).le
    have hpdf := nearestBSDistPdf_nonneg h10 hr0
    have h1 : Real.exp (-(r ^ 3)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h2 : Real.exp (-(C * r ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    calc fN r ≤ nearestBSDistPdf 10 r * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hpdf) h2 (Real.exp_pos _).le (by positivity)
      _ = nearestBSDistPdf 10 r := by ring
  have hfL_int : IntegrableOn fL (Ioi (0 : ℝ)) :=
    hpdf_int.mono' (by fun_prop : Continuous fL).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ by
        rw [Real.norm_of_nonneg (hfL_nn r hr)]; exact hfL_le_pdf r hr)
  have hfN_int : IntegrableOn fN (Ioi (0 : ℝ)) :=
    hpdf_int.mono' (by fun_prop : Continuous fN).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ by
        rw [Real.norm_of_nonneg (hfN_nn r hr)]; exact hfN_le_pdf r hr)
  have hdiff_int : IntegrableOn (fun r ↦ fN r - fL r) (Ioi (0 : ℝ)) := hfN_int.sub hfL_int
  have hsplit : (∫ r in Ioi (0 : ℝ), (fN r - fL r)) =
      (∫ r in Ioc (0 : ℝ) 1, (fN r - fL r)) + (∫ r in Ioi (1 : ℝ), (fN r - fL r)) := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hdiff_int.mono_set Ioc_subset_Ioi_self) (hdiff_int.mono_set (Ioi_subset_Ioi zero_le_one)),
      Ioc_union_Ioi_eq_Ioi zero_le_one]
  have htail : ∫ r in Ioi (1 : ℝ), (fL r - fN r) ≤ Real.exp (-10 * Real.pi) := by
    calc
      ∫ r in Ioi (1 : ℝ), (fL r - fN r)
        ≤ ∫ r in Ioi (1 : ℝ), nearestBSDistPdf 10 r :=
          setIntegral_mono_on ((hfL_int.sub hfN_int).mono_set (Ioi_subset_Ioi zero_le_one))
            (hpdf_int.mono_set (Ioi_subset_Ioi zero_le_one)) measurableSet_Ioi fun r hr ↦ by
              have hr0 : r ∈ Ioi (0 : ℝ) := lt_trans zero_lt_one (mem_Ioi.mp hr)
              linarith [hfL_le_pdf r hr0, hfN_nn r hr0]
      _ = Real.exp (-10 * Real.pi) := by
          rw [integral_nearestBSDistPdf_Ioi (by norm_num : (0 : ℝ) < 10) zero_le_one,
            nearestBSDistSurvival_def]
          ring_nf
  have htail_neg : -Real.exp (-10 * Real.pi) ≤ ∫ r in Ioi (1 : ℝ), (fN r - fL r) := by
    have hneg : (∫ r in Ioi (1 : ℝ), (fN r - fL r)) = -(∫ r in Ioi (1 : ℝ), (fL r - fN r)) := by
      rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    linarith
  have hdiff_nn : ∀ r ∈ Ioc (0 : ℝ) 1, 0 ≤ fN r - fL r := fun r hr ↦ by
    have hpdf := nearestBSDistPdf_nonneg h10 hr.1.le
    have hpow : r ^ 3 ≤ r ^ 2 := by nlinarith [hr.1, hr.2]
    have hexp : Real.exp (-(r ^ 2)) ≤ Real.exp (-(r ^ 3)) := Real.exp_le_exp.mpr (by linarith)
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp hpdf) (Real.exp_pos (-(C * r ^ 2))).le
    dsimp only [fL, fN]; linarith
  have hsub : Icc (1 / 8 : ℝ) (1 / 4) ⊆ Ioc (0 : ℝ) 1 := fun r hr ↦
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hpoint : ∀ r ∈ Icc (1 / 8 : ℝ) (1 / 4),
      (45 / 1024 : ℝ) * Real.exp (-(45 / 8 : ℝ) * Real.pi) ≤ fN r - fL r := fun r hr ↦ by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hr2_le : r ^ 2 ≤ 1 / 16 := by nlinarith [hr.1, hr.2]
    have hpdf_lb : (15 / 2 : ℝ) * Real.exp (-(5 / 8 : ℝ) * Real.pi) ≤ nearestBSDistPdf 10 r := by
      rw [nearestBSDistPdf_def]
      have h1 : (15 / 2 : ℝ) ≤ 2 * Real.pi * 10 * r := by nlinarith [hr.1, hpi]
      have h2 : Real.exp (-(5 / 8 : ℝ) * Real.pi) ≤ Real.exp (-10 * Real.pi * r ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hr2_le])
      exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    have hC_lb : Real.exp (-(5 * Real.pi)) ≤ Real.exp (-(C * r ^ 2)) :=
      Real.exp_le_exp.mpr (by nlinarith [hr2_le, hC0, hC80, Real.pi_pos])
    have hdiff_exp : (3 / 512 : ℝ) ≤ Real.exp (-(r ^ 3)) - Real.exp (-(r ^ 2)) := by
      have hfac : Real.exp (-(r ^ 3)) - Real.exp (-(r ^ 2)) =
          Real.exp (-(r ^ 2)) * (Real.exp (r ^ 2 - r ^ 3) - 1) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      have he1 : (1 / 2 : ℝ) ≤ Real.exp (-(r ^ 2)) := by
        linarith [Real.add_one_le_exp (-(r ^ 2)), hr2_le]
      have hr23 : (3 / 256 : ℝ) ≤ r ^ 2 - r ^ 3 := by
        have h1 : (1 / 64 : ℝ) ≤ r ^ 2 := by nlinarith [hr.1]
        have h2 : (3 / 4 : ℝ) ≤ 1 - r := by linarith [hr.2]
        nlinarith [show r ^ 2 - r ^ 3 = r ^ 2 * (1 - r) by ring]
      have he2 : (3 / 256 : ℝ) ≤ Real.exp (r ^ 2 - r ^ 3) - 1 := by
        linarith [Real.add_one_le_exp (r ^ 2 - r ^ 3)]
      rw [hfac]
      nlinarith [mul_le_mul he1 he2 (by norm_num) (Real.exp_pos _).le]
    have hrewrite : fN r - fL r =
        nearestBSDistPdf 10 r * (Real.exp (-(r ^ 3)) - Real.exp (-(r ^ 2))) *
          Real.exp (-(C * r ^ 2)) := by dsimp only [fN, fL]; ring
    rw [hrewrite]
    have hpdf_nn : 0 ≤ nearestBSDistPdf 10 r := nearestBSDistPdf_nonneg h10 (by linarith [hr.1])
    have hprod1 : ((15 / 2 : ℝ) * Real.exp (-(5 / 8 : ℝ) * Real.pi)) * (3 / 512 : ℝ) ≤
        nearestBSDistPdf 10 r * (Real.exp (-(r ^ 3)) - Real.exp (-(r ^ 2))) :=
      mul_le_mul hpdf_lb hdiff_exp (by norm_num) hpdf_nn
    have hprod2 := mul_le_mul hprod1 hC_lb (Real.exp_pos _).le
      (mul_nonneg hpdf_nn (by linarith [hdiff_exp]))
    have hcomb : Real.exp (-(5 / 8 : ℝ) * Real.pi) * Real.exp (-(5 * Real.pi)) =
        Real.exp (-(45 / 8 : ℝ) * Real.pi) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith [show ((15 / 2 : ℝ) * Real.exp (-(5 / 8 : ℝ) * Real.pi)) * (3 / 512 : ℝ) *
        Real.exp (-(5 * Real.pi)) = (45 / 1024 : ℝ) * Real.exp (-(45 / 8 : ℝ) * Real.pi) by
      rw [← hcomb]; ring]
  have hlower : (45 / 8192 : ℝ) * Real.exp (-(45 / 8 : ℝ) * Real.pi) ≤
      ∫ r in Ioc (0 : ℝ) 1, (fN r - fL r) := by
    have hconst : ∫ _ in Icc (1 / 8 : ℝ) (1 / 4),
        ((45 / 1024 : ℝ) * Real.exp (-(45 / 8 : ℝ) * Real.pi)) =
        (45 / 8192 : ℝ) * Real.exp (-(45 / 8 : ℝ) * Real.pi) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by norm_num)]
      ring
    calc
      (45 / 8192 : ℝ) * Real.exp (-(45 / 8 : ℝ) * Real.pi)
        = ∫ _ in Icc (1 / 8 : ℝ) (1 / 4),
            ((45 / 1024 : ℝ) * Real.exp (-(45 / 8 : ℝ) * Real.pi)) := hconst.symm
      _ ≤ ∫ r in Icc (1 / 8 : ℝ) (1 / 4), (fN r - fL r) :=
          setIntegral_mono_on
            (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
            (hdiff_int.mono_set (hsub.trans Ioc_subset_Ioi_self)) measurableSet_Icc hpoint
      _ ≤ ∫ r in Ioc (0 : ℝ) 1, (fN r - fL r) :=
          setIntegral_mono_set (hdiff_int.mono_set Ioc_subset_Ioi_self)
            (ae_restrict_of_forall_mem measurableSet_Ioc hdiff_nn) (Eventually.of_forall hsub)
  have hpos : 0 < ∫ r in Ioi (0 : ℝ), (fN r - fL r) := by
    linarith [hsplit, htail_neg, hlower, eq12_exp_tail_lt_lower]
  rw [integral_sub hfN_int hfL_int] at hpos
  linarith

/-- **Marked-PPP disproof of the literal Equation (12) display.**
For any marked homogeneous planar Poisson point process `M` of intensity `10` with independent
Rayleigh fading and four-state antenna gain marks (`n = 1`, `k = 1`), the true sub-6 GHz pure-NLOS
downlink SINR success probability strictly differs from the literal Equation (12) integral
`literalSub6CondSuccessProb` retaining `alphaL = 2` in the thermal-noise factor while `alphaN = 3`.
-/
theorem sinrSuccessProb_pppSub6DownlinkSINR_ne_literalSub6CondSuccessProb
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure MarkedBSPoint}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (markedBSIntensity 10 1 1)) :
    sinrSuccessProb P
      (fun ω ↦ pppSub6DownlinkSINR 1 1 3 1 2 (1 / 2) 2 (1 / 2) (M ω) 1) 1 ≠
      literalSub6CondSuccessProb 10 2 3 1 1 1 1 1 2 (1 / 2) 2 (1 / 2) 1 1 := by
  have heq := lemma_two_sub6CondSuccessProb_eq hM (alphaN := 3) (Ptx := 1) (K := 1)
    (sigmaSq := 1) (gMainBS := 2) (gSideBS := 1 / 2) (gMainMT := 2) (gSideMT := 1 / 2)
    (beta := 1) (G0 := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  norm_cast at heq
  rw [heq]
  exact literalSub6CondSuccessProb_lt_sub6CondSuccessProb_example.ne'

/-- **Concrete marked-PPP counterexample witnessing the disproof of literal Equation (12).**
Instantiates `sinrSuccessProb_pppSub6DownlinkSINR_ne_literalSub6CondSuccessProb` on the canonical
Poisson law `(markedBSIntensity 10 1 1).poissonLaw`. -/
theorem exists_pppSub6_eq12_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (M : Ω → Measure MarkedBSPoint),
      TauCeti.Probability.IsPoissonRandomMeasure P M (markedBSIntensity 10 1 1) ∧
      sinrSuccessProb P
        (fun ω ↦ pppSub6DownlinkSINR 1 1 3 1 2 (1 / 2) 2 (1 / 2) (M ω) 1) 1 ≠
        literalSub6CondSuccessProb 10 2 3 1 1 1 1 1 2 (1 / 2) 2 (1 / 2) 1 1 := by
  have : SigmaFinite (markedBSIntensity 10 1 1) := sigmaFinite_markedBSIntensity 10 1 1
  have hM := Measure.isPoissonRandomMeasure_poissonLaw (markedBSIntensity 10 1 1)
  exact ⟨Measure MarkedBSPoint, inferInstance, (markedBSIntensity 10 1 1).poissonLaw, id, hM,
    sinrSuccessProb_pppSub6DownlinkSINR_ne_literalSub6CondSuccessProb hM⟩

end Papers.arxiv_2012_03181

end
