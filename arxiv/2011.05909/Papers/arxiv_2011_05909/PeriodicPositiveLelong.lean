module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhangchi Chen, "Directed harmonic currents
   near non-hyperbolic linearized singularities", arXiv:2011.05909v1,
   https://arxiv.org/abs/2011.05909, DOI: https://doi.org/10.1017/etds.2022.46. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05909.HarmonicPrimitives
public import Papers.arxiv_2011_05909.LineMass
public import Papers.arxiv_2011_05909.PeriodicityCharacterization

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Papers.arxiv_2011_05909.PeriodicHarmonicFourier
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry

/-!
# Periodic and Rational Positive Lelong Number (`λ > 0`)

This module formalizes Section 4 (`λ ∈ ℚ ∩ (0, 1]`, Lemma 4.2 `\label{lem:no-C-alpha}`, positive
Lelong number), Section 5.1 (periodic directed harmonic currents for `0 < λ ≤ 1`), and the
coordinate-swap extension to `λ ∈ ℚ ∩ (1, ∞)` of `arXiv:2011.05909v1`, completely under standard
Lean axioms:

1. Shifted upper half-plane harmonic family `shiftedUpperHarmonic`, radius lower bounds for
   `posShiftedRadiusLowerBound`, and radial Jacobian integral lower bounds on `(0, e⁻¹]`.
2. Lemma 4.2: `periodicZeroModeB0_ae_eq_zero_of_lelong_lt_top` and
   `periodicZeroModeB0_ae_eq_zero_of_trivialExtension_ddcClosed` (vanishing of `C_α` `μ`-a.e.).
3. Positive Lelong number for periodic directed harmonic currents (`0 < λ ≤ 1`) via `lineMass`
   (`lineMass_le_lelongNumberAtZero_of_periodic_of_Ioc` and
   `pos_lelongNumberAtZero_of_periodic_of_Ioc`).
4. Rational cases `λ ∈ ℚ ∩ (0, 1]` (`pos_lelongNumberAtZero_of_rat_Ioc`) and `λ ∈ ℚ ∩ (1, ∞)`
   (`pos_lelongNumberAtZero_of_rat_gt_one`).
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped Distributions Topology ENNReal Real

namespace Papers.arxiv_2011_05909

/-! ### 1. Shifted Upper Half-Plane Harmonic Family and Radius Lower Bounds -/

/-- Shifted leafwise positive harmonic function `z ↦ H_α(z + i)`, harmonic on `{Im z > -1}` when
`λ > 0`. -/
def shiftedUpperHarmonic (lam : ℝ) (T : Distribution.CurrentDim puncturedBidiscOpens 2)
    (α z : ℂ) : ℝ :=
  normalizedLeafHarmonic lam T α (z + Complex.I)

lemma shiftedUpperHarmonic_def (lam : ℝ) (T : Distribution.CurrentDim puncturedBidiscOpens 2)
    (α z : ℂ) :
    shiftedUpperHarmonic lam T α z = normalizedLeafHarmonic lam T α (z + Complex.I) := by rfl

lemma shiftedUpperHarmonic_nonneg (lam : ℝ) (T : Distribution.CurrentDim puncturedBidiscOpens 2)
    (α z : ℂ) : 0 ≤ shiftedUpperHarmonic lam T α z :=
  normalizedLeafHarmonic_nonneg lam T α (z + Complex.I)

lemma harmonicOnNhd_shiftedUpperHarmonic_of_pos {lam : ℝ} (hlam : 0 < lam)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) {α : ℂ} (hα : α ≠ 0) :
    HarmonicOnNhd (shiftedUpperHarmonic lam T α) {z : ℂ | -1 < z.im} := by
  have hpre : {z : ℂ | -1 < z.im} = (fun y : ℂ ↦ y + Complex.I) ⁻¹' {z : ℂ | 0 < z.im} := by
    ext z; simp only [mem_preimage, mem_ofPred_eq, Complex.add_im, Complex.I_im]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [show shiftedUpperHarmonic lam T α = fun z ↦ normalizedLeafHarmonic lam T α (z + Complex.I)
    from rfl, hpre]
  exact (TauCeti.harmonicOnNhd_comp_add_right_iff Complex.I).mpr
    (harmonicOnNhd_normalizedLeafHarmonic_of_pos hlam hT hfin hα)

theorem periodic_shiftedUpperHarmonic_of_pos {lam : ℝ} (hlam : 0 < lam)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) {k : ℤ}
    (hinv : currentPushforwardCLE (monodromyMap (lam : ℂ) k)
      (monodromyMap_image_puncturedBidisc lam k) T = T) :
    ∀ᵐ α ∂(leafTransMeasure lam T), ∀ z : ℂ, 0 < z.im →
      shiftedUpperHarmonic lam T α (z + 2 * (k : ℂ) * Real.pi) =
        shiftedUpperHarmonic lam T α z := by
  filter_upwards [periodic_normalizedLeafHarmonic_of_pos hlam hT hfin hinv] with α hα z hz
  rw [shiftedUpperHarmonic_def, shiftedUpperHarmonic_def, show (z + 2 * (k : ℂ) * Real.pi) +
    Complex.I = (z + Complex.I) + 2 * (k : ℂ) * Real.pi by ring]
  exact hα _ (by simp; linarith)

lemma neg_log_le_posShiftedRadiusLowerBound {lam r : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (α : ℂ) :
    -Real.log r ≤ posShiftedRadiusLowerBound lam r α := by
  have hlogr : Real.log r ≤ 0 := Real.log_nonpos hr0.le hr1
  rw [posShiftedRadiusLowerBound_def]
  split_ifs with h1 h2
  · exact le_rfl
  · have := Real.log_le_log (Real.rpow_pos_of_pos hr0 _) (not_lt.mp h1)
    rw [Real.log_rpow hr0] at this; exact (le_div_iff₀ hlam0).mpr (by nlinarith)
  · exact (le_div_iff₀ hlam0).mpr (by nlinarith)

lemma one_le_posShiftedRadiusLowerBound {lam r : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hr0 : 0 < r) (hr1 : r ≤ Real.exp (-1)) (α : ℂ) :
    1 ≤ posShiftedRadiusLowerBound lam r α := by
  have hlog : Real.log r ≤ -1 := (Real.log_le_log hr0 hr1).trans_eq (Real.log_exp (-1))
  exact (by linarith : 1 ≤ -Real.log r).trans (neg_log_le_posShiftedRadiusLowerBound hlam0 hlam1
    hr0 (hr1.trans (Real.exp_le_one_iff.mpr (by norm_num))) α)

/-! ### 2. Radial Jacobian Integral Lower Bounds on `(0, e⁻¹]` -/

private lemma lintegral_Ioi_exp_neg_mul {a v₀ : ℝ} (ha : 0 < a) :
    ENNReal.ofReal (Real.exp (-a * v₀)) ≤
      ∫⁻ v in Ioi v₀, ENNReal.ofReal (a * Real.exp (-a * v)) ∂volume := by
  let g : ℝ → ℝ := fun v ↦ a * Real.exp (-a * v)
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have h_le : ∀ R : ℝ, v₀ ≤ R → ENNReal.ofReal (Real.exp (-a * v₀) - Real.exp (-a * R)) ≤
      ∫⁻ v in Ioi v₀, ENNReal.ofReal (g v) ∂volume := fun R hR ↦ by
    have hderiv : ∀ v ∈ uIcc v₀ R, HasDerivAt (fun x : ℝ ↦ -Real.exp (-a * x)) (g v) v :=
      fun v _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ -a * x) (-a) v := by
          simpa using (hasDerivAt_id v).const_mul (-a)
        have h2 : HasDerivAt (fun x : ℝ ↦ -Real.exp (-a * x)) (-(Real.exp (-a * v) * -a)) v :=
          (h1.exp).neg
        exact h2.congr_deriv (by dsimp only [g]; ring)
    have hint : IntervalIntegrable g volume v₀ R := hg_cont.intervalIntegrable v₀ R
    have heq : ∫ v in v₀..R, g v = Real.exp (-a * v₀) - Real.exp (-a * R) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; ring
    rw [← heq, intervalIntegral.integral_of_le hR, ofReal_integral_eq_lintegral_ofReal hint.1
      (.of_forall fun _ ↦ mul_nonneg ha.le (Real.exp_pos _).le)]
    exact lintegral_mono_set Ioc_subset_Ioi_self
  exact le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp <| by
    simpa using (tendsto_const_nhds (x := Real.exp (-a * v₀))).sub
      (Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr ha)
        tendsto_id))) (eventually_atTop.mpr ⟨v₀, h_le⟩)

private lemma lintegral_Ioi_mul_exp_ge_jac {lam : ℝ} {α : ℂ} {a c v₀ : ℝ} (ha : 0 < a)
    (hc : 0 ≤ c) (hle : ∀ v : ℝ, c * (a * Real.exp (-a * v)) ≤ shiftedLeafJacobian lam α v) :
    ENNReal.ofReal (c * Real.exp (-a * v₀)) ≤
      ∫⁻ v in Ioi v₀, ENNReal.ofReal (shiftedLeafJacobian lam α v) ∂volume := by
  have hm_jac : Measurable (fun v : ℝ ↦ ENNReal.ofReal (shiftedLeafJacobian lam α v)) :=
    ((measurable_shiftedLeafJacobian lam).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hm_exp : Measurable (fun v : ℝ ↦ ENNReal.ofReal (a * Real.exp (-a * v))) :=
    (ENNReal.continuous_ofReal.comp (by fun_prop)).measurable
  calc ENNReal.ofReal (c * Real.exp (-a * v₀))
      = ENNReal.ofReal c * ENNReal.ofReal (Real.exp (-a * v₀)) := ENNReal.ofReal_mul hc
    _ ≤ ENNReal.ofReal c * ∫⁻ v in Ioi v₀, ENNReal.ofReal (a * Real.exp (-a * v)) ∂volume := by
        gcongr; exact lintegral_Ioi_exp_neg_mul ha
    _ = ∫⁻ v in Ioi v₀, ENNReal.ofReal (c * (a * Real.exp (-a * v))) ∂volume := by
        rw [← lintegral_const_mul _ hm_exp]
        exact setLIntegral_congr_fun measurableSet_Ioi fun v _ ↦ (ENNReal.ofReal_mul hc).symm
    _ ≤ _ := setLIntegral_mono hm_jac fun v _ ↦ ENNReal.ofReal_le_ofReal (hle v)

private lemma lintegral_Ioi_shiftedLeafJacobian_ge {lam r : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1) {α : ℂ} (hα : α ≠ 0) :
    ENNReal.ofReal (lam * r ^ 2) ≤
      ∫⁻ v in Ioi (posShiftedRadiusLowerBound lam r α),
        ENNReal.ofReal (shiftedLeafJacobian lam α v) ∂volume := by
  have h2lam : 0 < 2 * lam := by positivity
  rw [posShiftedRadiusLowerBound_def]; split_ifs with h1 h2
  · have hα_lt1 : ‖α‖ < 1 := h1.trans_le (Real.rpow_le_one hr0.le hr1 (sub_nonneg.mpr hlam1))
    have h_exp : 1 * Real.exp (-2 * (-Real.log r)) = r ^ 2 := by
      rw [one_mul, show -2 * (-Real.log r) = Real.log (r ^ 2) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (sq_pos_of_pos hr0)]
    refine (ENNReal.ofReal_le_ofReal (by rw [h_exp]; nlinarith [sq_nonneg r])).trans
      (lintegral_Ioi_mul_exp_ge_jac two_pos zero_le_one fun v ↦ ?_)
    rw [shiftedLeafJacobian_of_lt_one hlam0 hα_lt1 v, one_mul]
    linarith [show 0 ≤ lam ^ 2 * ‖α‖ ^ 2 * Real.exp (-2 * lam * v) by positivity]
  · have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
    have h_exp : lam * ‖α‖ ^ 2 * Real.exp (-(2 * lam) * ((Real.log ‖α‖ - Real.log r) / lam)) =
        lam * r ^ 2 := by
      have hlog : -(2 * lam) * ((Real.log ‖α‖ - Real.log r) / lam) =
          Real.log (r ^ 2 / ‖α‖ ^ 2) := by
        rw [Real.log_div (sq_pos_of_pos hr0).ne' (sq_pos_of_pos hα_pos).ne', Real.log_pow,
          Real.log_pow]; push_cast; field_simp [hlam0.ne']; ring
      rw [hlog, Real.exp_log (div_pos (sq_pos_of_pos hr0) (sq_pos_of_pos hα_pos))]
      field_simp [(sq_pos_of_pos hα_pos).ne']
    rw [← h_exp]; refine lintegral_Ioi_mul_exp_ge_jac h2lam (by positivity) fun v ↦ ?_
    rw [shiftedLeafJacobian_of_lt_one hlam0 h2 v, show -(2 * lam) * v = -2 * lam * v by ring]
    nlinarith [show 0 ≤ Real.exp (-2 * v) by positivity]
  · have h_exp : lam * Real.exp (-(2 * lam) * (-Real.log r / lam)) = lam * r ^ 2 := by
      rw [show -(2 * lam) * (-Real.log r / lam) = Real.log (r ^ 2) by
        rw [Real.log_pow]; push_cast; field_simp [hlam0.ne'], Real.exp_log (sq_pos_of_pos hr0)]
    rw [← h_exp]; refine lintegral_Ioi_mul_exp_ge_jac h2lam hlam0.le fun v ↦ ?_
    rw [shiftedLeafJacobian_of_one_le hlam0 (not_lt.mp h2) v,
      show -(2 * lam) * v = -2 * lam * v by ring]
    nlinarith [show 0 ≤ ‖α‖ ^ (-2 / lam) * Real.exp (-2 * v) by positivity]

theorem radial_c0_b0_lower_bound {lam r : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hr0 : 0 < r) (hr1 : r ≤ Real.exp (-1)) {α : ℂ} (hα : α ≠ 0)
    {c₀ b₀ : ℝ} (hc₀ : 0 ≤ c₀) (hb₀ : 0 ≤ b₀) :
    ENNReal.ofReal (lam * r ^ 2 * (c₀ + b₀ * (-Real.log r - 1))) ≤
      ∫⁻ v in Ioi (posShiftedRadiusLowerBound lam r α),
        ENNReal.ofReal ((c₀ + b₀ * (v - 1)) * shiftedLeafJacobian lam α v) ∂volume := by
  have hr_le1 : r ≤ 1 := hr1.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hlog_ge1 : 1 ≤ -Real.log r := by
    have := (Real.log_le_log hr0 hr1).trans_eq (Real.log_exp (-1)); linarith
  have hv₀_ge := neg_log_le_posShiftedRadiusLowerBound hlam0 hlam1 hr0 hr_le1 α
  have hm_jac : Measurable (fun v : ℝ ↦ ENNReal.ofReal (shiftedLeafJacobian lam α v)) :=
    ((measurable_shiftedLeafJacobian lam).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hcoeff_nn : 0 ≤ c₀ + b₀ * (-Real.log r - 1) := by
    have : 0 ≤ -Real.log r - 1 := sub_nonneg.mpr hlog_ge1; positivity
  calc ENNReal.ofReal (lam * r ^ 2 * (c₀ + b₀ * (-Real.log r - 1)))
      = ENNReal.ofReal (c₀ + b₀ * (-Real.log r - 1)) * ENNReal.ofReal (lam * r ^ 2) := by
          rw [mul_comm, ENNReal.ofReal_mul hcoeff_nn]
    _ ≤ ENNReal.ofReal (c₀ + b₀ * (-Real.log r - 1)) * ∫⁻ v in Ioi (posShiftedRadiusLowerBound
          lam r α), ENNReal.ofReal (shiftedLeafJacobian lam α v) ∂volume := by
          gcongr; exact lintegral_Ioi_shiftedLeafJacobian_ge hlam0 hlam1 hr0 hr_le1 hα
    _ = ∫⁻ v in Ioi (posShiftedRadiusLowerBound lam r α),
          ENNReal.ofReal ((c₀ + b₀ * (-Real.log r - 1)) * shiftedLeafJacobian lam α v) ∂volume := by
          rw [← lintegral_const_mul _ hm_jac]
          exact setLIntegral_congr_fun measurableSet_Ioi fun v _ ↦
            (ENNReal.ofReal_mul hcoeff_nn).symm
    _ ≤ _ := setLIntegral_mono' measurableSet_Ioi fun v hv ↦ ENNReal.ofReal_le_ofReal <|
          mul_le_mul_of_nonneg_right (by nlinarith [hv₀_ge.trans (le_of_lt hv)])
            (shiftedLeafJacobian_pos lam α v).le

theorem radial_c0_lower_bound {lam r : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hr0 : 0 < r) (hr1 : r ≤ Real.exp (-1)) {α : ℂ} (hα : α ≠ 0)
    {c₀ b₀ : ℝ} (hc₀ : 0 ≤ c₀) (hb₀ : 0 ≤ b₀) :
    ENNReal.ofReal (lam * r ^ 2 * c₀) ≤
      ∫⁻ v in Ioi (posShiftedRadiusLowerBound lam r α),
        ENNReal.ofReal ((c₀ + b₀ * (v - 1)) * shiftedLeafJacobian lam α v) ∂volume := by
  have := (Real.log_le_log hr0 hr1).trans_eq (Real.log_exp (-1))
  exact le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by nlinarith)
    (by positivity))) (radial_c0_b0_lower_bound hlam0 hlam1 hr0 hr1 hα hc₀ hb₀)

theorem radial_b0_lower_bound {lam r : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hr0 : 0 < r) (hr1 : r ≤ Real.exp (-1)) {α : ℂ} (hα : α ≠ 0)
    {c₀ b₀ : ℝ} (hc₀ : 0 ≤ c₀) (hb₀ : 0 ≤ b₀) :
    ENNReal.ofReal (lam * r ^ 2 * (b₀ * (-Real.log r - 1))) ≤
      ∫⁻ v in Ioi (posShiftedRadiusLowerBound lam r α),
        ENNReal.ofReal ((c₀ + b₀ * (v - 1)) * shiftedLeafJacobian lam α v) ∂volume :=
  le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hc₀)
    (by positivity))) (radial_c0_b0_lower_bound hlam0 hlam1 hr0 hr1 hα hc₀ hb₀)

/-! ### 3. Periodic Bidisc Mass Lower Bound via Zero-Mode Coefficients -/

private lemma measurable_setLIntegral_prod_right {β γ : Type*} [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure γ} [SFinite μ] {S : Set (β × γ)}
    (hS : MeasurableSet S) {f : β × γ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun x : β ↦ ∫⁻ y in Prod.mk x ⁻¹' S, f (x, y) ∂μ) := by
  have heq : (fun x : β ↦ ∫⁻ y in Prod.mk x ⁻¹' S, f (x, y) ∂μ) =
      fun x ↦ ∫⁻ y : γ, (S.indicator f) (x, y) ∂μ := funext fun x ↦ by
    rw [← lintegral_indicator (hS.preimage measurable_prodMk_left)]
    exact lintegral_congr fun y ↦ by by_cases hy : (x, y) ∈ S <;> simp [hy]
  rw [heq]; exact (hf.indicator hS).lintegral_prod_right'

private lemma measurable_setLIntegral_const_set {β γ : Type*} [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure γ} [SFinite μ] {s : Set γ} (hs : MeasurableSet s)
    {f : β × γ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun x : β ↦ ∫⁻ y in s, f (x, y) ∂μ) := by
  simpa using measurable_setLIntegral_prod_right (MeasurableSet.univ.prod hs) hf

private lemma continuous_normalizedLeafHarmonic_horiz {lam : ℝ} (hlam : 0 < lam)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) (α : ℂ) {v : ℝ} (hv : 0 < v) :
    Continuous (fun u : ℝ ↦ normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I)) := by
  by_cases hα : α = 0
  · have h_zero : ∀ u : ℝ, normalizedLeafHarmonic lam T 0 ((u : ℂ) + (v : ℂ) * Complex.I) = 0 :=
      fun u ↦ by
        rw [normalizedLeafHarmonic_def]
        exact leafHarmonicFn_eq_zero_of_notMem (by exact_mod_cast hlam.ne') hT hfin
          (by simp [mem_leafParamDom_iff])
    simp_rw [hα, h_zero]; exact continuous_const
  · rw [continuous_iff_continuousAt]; intro u
    have hmap : Continuous (fun u : ℝ ↦ (u : ℂ) + (v : ℂ) * Complex.I) := by fun_prop
    exact ((harmonicOnNhd_normalizedLeafHarmonic_of_pos hlam hT hfin hα _
      (by simp [hv])).1.continuousAt).comp hmap.continuousAt

private lemma lintegral_sum_Ico_two_pi (k : ℕ) (f : ℝ → ℝ≥0∞) :
    (∑ m ∈ Finset.range k,
      ∫⁻ u in Ico (2 * (m : ℝ) * Real.pi) (2 * (m : ℝ) * Real.pi + 2 * Real.pi), f u ∂volume) =
      ∫⁻ u in Ico (0 : ℝ) (2 * Real.pi * (k : ℝ)), f u ∂volume := by
  have hdisj : (Finset.range k : Set ℕ).PairwiseDisjoint
      (fun m : ℕ ↦ Ico (2 * (m : ℝ) * Real.pi) (2 * (m : ℝ) * Real.pi + 2 * Real.pi)) := by
    intro m₁ _ m₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro x h₁ h₂
    rcases lt_or_gt_of_ne hne with h | h
    · have : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast h
      nlinarith [h₁.2, h₂.1, Real.pi_pos]
    · have : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast h
      nlinarith [h₂.2, h₁.1, Real.pi_pos]
  have hunion : (⋃ m ∈ Finset.range k,
      Ico (2 * (m : ℝ) * Real.pi) (2 * (m : ℝ) * Real.pi + 2 * Real.pi)) =
      Ico (0 : ℝ) (2 * Real.pi * (k : ℝ)) := by
    ext x; simp only [mem_iUnion, Finset.mem_range, mem_Ico, exists_prop]
    refine ⟨fun ⟨m, hm, hlo, hhi⟩ ↦ ?_, fun ⟨hx0, hxk⟩ ↦ ?_⟩
    · have : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hm
      exact ⟨le_trans (by positivity) hlo, by nlinarith [Real.pi_pos]⟩
    · have h2pi : 0 < 2 * Real.pi := by positivity
      let m : ℕ := Nat.floor (x / (2 * Real.pi))
      have hm_le := Nat.floor_le (div_nonneg hx0 h2pi.le)
      have hm_lt1 := Nat.lt_floor_add_one (x / (2 * Real.pi))
      have hm_lt_k : m < k := by
        by_contra hge; push Not at hge
        have hkm : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hge
        linarith [(div_lt_iff₀ h2pi).mpr (by linarith : x < (k : ℝ) * (2 * Real.pi))]
      exact ⟨m, hm_lt_k, by nlinarith [(le_div_iff₀ h2pi).mp hm_le],
        by nlinarith [(div_lt_iff₀ h2pi).mp hm_lt1]⟩
  rw [← lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ico), hunion]

private lemma measurable_periodicZeroModeA0_shifted (lam : ℝ)
    (T : Distribution.CurrentDim puncturedBidiscOpens 2) (k : ℕ) :
    Measurable (fun α : ℂ ↦ periodicZeroModeA0 k (shiftedUpperHarmonic lam T α)) :=
  measurable_periodicZeroModeA0 k <| (measurable_normalizedLeafHarmonic lam T).comp
    (((Complex.continuous_ofReal.measurable.comp measurable_snd).add_const Complex.I).prodMk
      measurable_fst)

private lemma measurable_periodicZeroModeB0_shifted (lam : ℝ)
    (T : Distribution.CurrentDim puncturedBidiscOpens 2) (k : ℕ) :
    Measurable (fun α : ℂ ↦ periodicZeroModeB0 k (shiftedUpperHarmonic lam T α)) :=
  measurable_periodicZeroModeB0 k
    ((measurable_normalizedLeafHarmonic lam T).comp
      (((Complex.continuous_ofReal.measurable.comp measurable_snd).add_const Complex.I).prodMk
        measurable_fst))
    ((measurable_normalizedLeafHarmonic lam T).comp
      ((((Complex.continuous_ofReal.measurable.comp measurable_snd).add_const
        Complex.I).add_const Complex.I).prodMk measurable_fst))

private lemma lintegral_Ico_normalizedLeafHarmonic_eq_ofReal_zeroModes {lam : ℝ} (hlam : 0 < lam)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) {k : ℕ} (hk : 1 ≤ k) {α : ℂ} (hα : α ≠ 0)
    (hα_per : ∀ z : ℂ, 0 < z.im →
      normalizedLeafHarmonic lam T α (z + 2 * (k : ℂ) * Real.pi) =
        normalizedLeafHarmonic lam T α z) :
    0 ≤ periodicZeroModeA0 k (shiftedUpperHarmonic lam T α) ∧
      0 ≤ periodicZeroModeB0 k (shiftedUpperHarmonic lam T α) ∧
      (∀ v : ℝ, 1 ≤ v →
        ∫⁻ u in Ico (0 : ℝ) (2 * Real.pi * (k : ℝ)),
          ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I) *
            shiftedLeafJacobian lam α v) ∂volume =
          ENNReal.ofReal (2 * Real.pi * (k : ℝ)) *
            ENNReal.ofReal ((periodicZeroModeA0 k (shiftedUpperHarmonic lam T α) +
              periodicZeroModeB0 k (shiftedUpperHarmonic lam T α) * (v - 1)) *
              shiftedLeafJacobian lam α v)) := by
  let F := shiftedUpperHarmonic lam T α
  have hper_F : ∀ u v : ℝ, 0 < v →
      F (((u + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) + (v : ℂ) * Complex.I) =
        F ((u : ℂ) + (v : ℂ) * Complex.I) := fun u v _ ↦ by
    have harg : (((u + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) + (v : ℂ) * Complex.I) + Complex.I =
        ((u : ℂ) + (v : ℂ) * Complex.I + Complex.I) + 2 * (k : ℂ) * Real.pi := by push_cast; ring
    dsimp only [F]; rw [shiftedUpperHarmonic_def, shiftedUpperHarmonic_def, harg]
    exact hα_per _ (by simp; linarith)
  obtain ⟨hint, _, hnn⟩ := periodic_harmonic_upperHalfPlane_explicit hk
    (isOpen_lt continuous_const Complex.continuous_im)
    (fun z (hz : 0 ≤ z.im) ↦ show -1 < z.im by linarith)
    (harmonicOnNhd_shiftedUpperHarmonic_of_pos hlam hT hfin hα) hper_F
  obtain ⟨ha0_nn, hb0_nn⟩ := hnn fun z _ ↦ shiftedUpperHarmonic_nonneg lam T α z
  refine ⟨ha0_nn, hb0_nn, fun v hv ↦ ?_⟩
  let g : ℝ → ℝ := fun u ↦
    normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I) * shiftedLeafJacobian lam α v
  have hg_int : IntegrableOn g (Ico (0 : ℝ) (2 * Real.pi * (k : ℝ))) volume :=
    (((continuous_normalizedLeafHarmonic_horiz hlam hT hfin α (by linarith)).mul
      continuous_const).continuousOn.integrableOn_Icc).mono_set Ico_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (.of_forall fun u ↦ mul_nonneg
      (normalizedLeafHarmonic_nonneg lam T α _) (shiftedLeafJacobian_pos lam α v).le),
    MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity)]
  have hint_u : ∫ u in (0 : ℝ)..(2 * Real.pi * (k : ℝ)),
      normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I) =
      2 * Real.pi * (k : ℝ) * (periodicZeroModeA0 k F + periodicZeroModeB0 k F * (v - 1)) := by
    have hsh : (fun u : ℝ ↦ normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I)) =
        fun u : ℝ ↦ F ((u : ℂ) + ((v - 1 : ℝ) : ℂ) * Complex.I) := by
      ext u; dsimp only [F]; rw [shiftedUpperHarmonic_def]; congr 1; push_cast; ring
    rw [hsh]; exact hint (v - 1) (sub_nonneg.mpr hv)
  have hint_g : ∫ u in (0 : ℝ)..(2 * Real.pi * (k : ℝ)), g u =
      (∫ u in (0 : ℝ)..(2 * Real.pi * (k : ℝ)),
        normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I)) *
        shiftedLeafJacobian lam α v := by simp [g, intervalIntegral.integral_mul_const]
  rw [hint_g, hint_u, mul_assoc, ENNReal.ofReal_mul (by positivity)]

private lemma periodic_lelong_zeroModes_lower_bound {lam r : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) (hr0 : 0 < r) (hr1 : r ≤ Real.exp (-1))
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam0.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam0.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) (hnosep : NoSeparatrixMass T) {k : ℕ} (hk : 1 ≤ k)
    (hinv : currentPushforwardCLE (monodromyMap (lam : ℂ) k)
      (monodromyMap_image_puncturedBidisc lam k) T = T) :
    ENNReal.ofReal (2 * lam) *
        ∫⁻ α in transDom lam,
          ENNReal.ofReal (periodicZeroModeA0 k (shiftedUpperHarmonic lam T α) +
            periodicZeroModeB0 k (shiftedUpperHarmonic lam T α) * (-Real.log r - 1))
          ∂(leafTransMeasure lam T) ≤
      ENNReal.ofReal ((Real.pi * r ^ 2)⁻¹) * kahlerMass T (bidisc r) := by
  let A₀ (α : ℂ) := periodicZeroModeA0 k (shiftedUpperHarmonic lam T α)
  let B₀ (α : ℂ) := periodicZeroModeB0 k (shiftedUpperHarmonic lam T α)
  let I_modes := ∫⁻ α in transDom lam, ENNReal.ofReal (A₀ α + B₀ α * (-Real.log r - 1))
    ∂(leafTransMeasure lam T)
  have hr_le1 : r ≤ 1 := hr1.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hk_pos : (0 : ℝ≥0∞) < (k : ℝ≥0∞) := Nat.cast_pos.mpr hk
  have hk_ne_top : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
  have hm_int : Measurable (fun q : (ℂ × ℝ) × ℝ ↦ ENNReal.ofReal (normalizedLeafHarmonic lam T
      q.1.1 ((q.2 : ℂ) + (q.1.2 : ℂ) * Complex.I) * shiftedLeafJacobian lam q.1.1 q.1.2)) :=
    (((measurable_normalizedLeafHarmonic lam T).comp
      (((Complex.continuous_ofReal.measurable.comp measurable_snd).add
        ((Complex.continuous_ofReal.measurable.comp
          (measurable_snd.comp measurable_fst)).mul_const Complex.I)).prodMk
        (measurable_fst.comp measurable_fst))).mul
      ((measurable_shiftedLeafJacobian lam).comp measurable_fst)).ennreal_ofReal
  have hm_alpha : ∀ m : ℕ, Measurable (fun α : ℂ ↦
      ∫⁻ v in Ioi (posShiftedRadiusLowerBound lam r α),
        ∫⁻ u in Ico (2 * (m : ℝ) * Real.pi) (2 * (m : ℝ) * Real.pi + 2 * Real.pi),
          ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I) *
            shiftedLeafJacobian lam α v) ∂volume ∂volume) := fun _ ↦
    measurable_setLIntegral_prod_right (measurableSet_lt
      ((measurable_posShiftedRadiusLowerBound lam r).comp measurable_fst) measurable_snd)
      (measurable_setLIntegral_const_set measurableSet_Ico hm_int)
  have hmass_sum : (k : ℝ≥0∞) * kahlerMass T (bidisc r) =
      ∫⁻ α in transDom lam, ∫⁻ v in Ioi (posShiftedRadiusLowerBound lam r α),
        ∫⁻ u in Ico (0 : ℝ) (2 * Real.pi * (k : ℝ)),
          ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I) *
            shiftedLeafJacobian lam α v) ∂volume ∂volume ∂(leafTransMeasure lam T) := by
    calc (k : ℝ≥0∞) * kahlerMass T (bidisc r)
        = ∑ m ∈ Finset.range k, ∫⁻ α in transDom lam,
            ∫⁻ v in Ioi (posShiftedRadiusLowerBound lam r α),
              ∫⁻ u in Ico (2 * (m : ℝ) * Real.pi) (2 * (m : ℝ) * Real.pi + 2 * Real.pi),
                ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I) *
                  shiftedLeafJacobian lam α v) ∂volume ∂volume ∂(leafTransMeasure lam T) := by
            rw [show (k : ℝ≥0∞) * kahlerMass T (bidisc r) =
                ∑ _m ∈ Finset.range k, kahlerMass T (bidisc r) by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]]
            exact Finset.sum_congr rfl fun m _ ↦
              kahlerMass_bidisc_eq_lintegral_pos hlam0 hlam1 ⟨hr0, hr_le1⟩ hT hfin hnosep (m : ℤ)
      _ = ∫⁻ α in transDom lam, ∑ m ∈ Finset.range k,
            ∫⁻ v in Ioi (posShiftedRadiusLowerBound lam r α),
              ∫⁻ u in Ico (2 * (m : ℝ) * Real.pi) (2 * (m : ℝ) * Real.pi + 2 * Real.pi),
                ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I) *
                  shiftedLeafJacobian lam α v) ∂volume ∂volume ∂(leafTransMeasure lam T) :=
            (lintegral_finsetSum (Finset.range k) fun m _ ↦ hm_alpha m).symm
      _ = _ := by
            refine setLIntegral_congr_fun (measurableSet_transDom lam) fun α _ ↦ ?_
            have hm_v : ∀ m : ℕ, Measurable (fun v : ℝ ↦
                ∫⁻ u in Ico (2 * (m : ℝ) * Real.pi) (2 * (m : ℝ) * Real.pi + 2 * Real.pi),
                  ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I) *
                    shiftedLeafJacobian lam α v) ∂volume) := fun _ ↦
              (measurable_setLIntegral_const_set measurableSet_Ico hm_int).comp
                (measurable_const.prodMk measurable_id)
            rw [← lintegral_finsetSum (Finset.range k) fun m _ ↦ hm_v m]
            exact setLIntegral_congr_fun measurableSet_Ioi fun v _ ↦ lintegral_sum_Ico_two_pi k _
  have hm_zeroModes : Measurable (fun α : ℂ ↦ ENNReal.ofReal (A₀ α + B₀ α * (-Real.log r - 1))) :=
    ((measurable_periodicZeroModeA0_shifted lam T k).add
      ((measurable_periodicZeroModeB0_shifted lam T k).mul_const _)).ennreal_ofReal
  have h_k_le : ENNReal.ofReal (2 * Real.pi * (k : ℝ) * (lam * r ^ 2)) * I_modes ≤
      (k : ℝ≥0∞) * kahlerMass T (bidisc r) := by
    rw [hmass_sum, ← lintegral_const_mul _ hm_zeroModes]
    refine setLIntegral_mono_ae' (measurableSet_transDom lam) ?_
    filter_upwards [periodic_normalizedLeafHarmonic_of_pos hlam0 hT hfin hinv] with α hα_per hα
    have hα0 : α ≠ 0 := (mem_transDom_iff_of_pos hlam0).mp hα
    obtain ⟨ha0_nn, hb0_nn, hu_eq⟩ :=
      lintegral_Ico_normalizedLeafHarmonic_eq_ofReal_zeroModes hlam0 hT hfin hk hα0 hα_per
    have hv₀_ge1 := one_le_posShiftedRadiusLowerBound hlam0 hlam1 hr0 hr1 α
    have hm_lin : Measurable (fun v : ℝ ↦
        ENNReal.ofReal ((A₀ α + B₀ α * (v - 1)) * shiftedLeafJacobian lam α v)) :=
      (((measurable_const.add (measurable_const.mul (measurable_id.sub_const 1))).mul
        ((measurable_shiftedLeafJacobian lam).comp
          (measurable_const.prodMk measurable_id)))).ennreal_ofReal
    calc ENNReal.ofReal (2 * Real.pi * (k : ℝ) * (lam * r ^ 2)) *
          ENNReal.ofReal (A₀ α + B₀ α * (-Real.log r - 1))
        = ENNReal.ofReal (2 * Real.pi * (k : ℝ)) *
            ENNReal.ofReal (lam * r ^ 2 * (A₀ α + B₀ α * (-Real.log r - 1))) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
      _ ≤ ENNReal.ofReal (2 * Real.pi * (k : ℝ)) *
            ∫⁻ v in Ioi (posShiftedRadiusLowerBound lam r α),
              ENNReal.ofReal ((A₀ α + B₀ α * (v - 1)) * shiftedLeafJacobian lam α v) ∂volume := by
            gcongr; exact radial_c0_b0_lower_bound hlam0 hlam1 hr0 hr1 hα0 ha0_nn hb0_nn
      _ ≤ _ := by
            rw [← lintegral_const_mul _ hm_lin]
            exact setLIntegral_mono' measurableSet_Ioi fun v hv ↦
              (hu_eq v (hv₀_ge1.trans (le_of_lt hv))).ge
  have h_scaled := mul_le_mul_of_nonneg_left h_k_le
    (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal ((Real.pi * r ^ 2)⁻¹))
  have hLHS : ENNReal.ofReal ((Real.pi * r ^ 2)⁻¹) *
      (ENNReal.ofReal (2 * Real.pi * (k : ℝ) * (lam * r ^ 2)) * I_modes) =
      (k : ℝ≥0∞) * (ENNReal.ofReal (2 * lam) * I_modes) := by
    calc _ = (ENNReal.ofReal ((Real.pi * r ^ 2)⁻¹) *
          ENNReal.ofReal (2 * Real.pi * (k : ℝ) * (lam * r ^ 2))) * I_modes := by ring
      _ = ENNReal.ofReal ((k : ℝ) * (2 * lam)) * I_modes := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 2; field_simp [Real.pi_ne_zero, (sq_pos_of_pos hr0).ne']
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_assoc]
  have hRHS : ENNReal.ofReal ((Real.pi * r ^ 2)⁻¹) * ((k : ℝ≥0∞) * kahlerMass T (bidisc r)) =
      (k : ℝ≥0∞) * (ENNReal.ofReal ((Real.pi * r ^ 2)⁻¹) * kahlerMass T (bidisc r)) := by ring
  rw [hLHS, hRHS] at h_scaled
  exact (ENNReal.mul_le_mul_iff_right hk_pos.ne' hk_ne_top).mp h_scaled

/-! ### 4. Lemma 4.2 (`lem:no-C-alpha`): Vanishing of `periodicZeroModeB0` -/

/-- Lemma 4.2 (`\label{lem:no-C-alpha}`, `lelong.tex`, lines 578–588): if `0 < λ ≤ 1`,
`lelongNumberAtZero T < ⊤`, and `T` is `k`-monodromy invariant (`k ≥ 1`), then the linear-growth
zero-mode coefficient `b_0(α) = periodicZeroModeB0 k (H_α (· + i))` vanishes `μ`-a.e. -/
theorem periodicZeroModeB0_ae_eq_zero_of_lelong_lt_top {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam0.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam0.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) (hnosep : NoSeparatrixMass T)
    (hlelong : lelongNumberAtZero T < ⊤) {k : ℕ} (hk : 1 ≤ k)
    (hinv : currentPushforwardCLE (monodromyMap (lam : ℂ) k)
      (monodromyMap_image_puncturedBidisc lam k) T = T) :
    ∀ᵐ α ∂(leafTransMeasure lam T),
      periodicZeroModeB0 k (fun z ↦ normalizedLeafHarmonic lam T α (z + Complex.I)) = 0 := by
  let μ := leafTransMeasure lam T
  let B₀ : ℂ → ℝ := fun α ↦ periodicZeroModeB0 k (shiftedUpperHarmonic lam T α)
  let I_B0 : ℝ≥0∞ := ∫⁻ α in transDom lam, ENNReal.ofReal (B₀ α) ∂μ
  have hm_B0 : Measurable (fun α : ℂ ↦ ENNReal.ofReal (B₀ α)) :=
    (measurable_periodicZeroModeB0_shifted lam T k).ennreal_ofReal
  have hper_ae := periodic_normalizedLeafHarmonic_of_pos hlam0 hT hfin hinv
  have hae_T : ∀ᵐ α ∂μ, α ∈ transDom lam := by
    rw [ae_iff]; exact leafTransMeasure_compl (by exact_mod_cast hlam0.ne') hT hfin
  have hae_B0_nn : ∀ᵐ α ∂μ, 0 ≤ B₀ α := by
    filter_upwards [hae_T, hper_ae] with α hα hα_per
    exact (lintegral_Ico_normalizedLeafHarmonic_eq_ofReal_zeroModes hlam0 hT hfin hk
      ((mem_transDom_iff_of_pos hlam0).mp hα) hα_per).2.1
  have h_r_bound : ∀ {r : ℝ}, 0 < r → r ≤ Real.exp (-1) →
      ENNReal.ofReal (2 * lam * (-Real.log r - 1)) * I_B0 ≤
        ENNReal.ofReal ((Real.pi * r ^ 2)⁻¹) * kahlerMass T (bidisc r) := fun {r} hr0 hr1 ↦ by
    have hlog1_nn : 0 ≤ -Real.log r - 1 := by
      have := (Real.log_le_log hr0 hr1).trans_eq (Real.log_exp (-1)); linarith
    have h_a0_drop : ENNReal.ofReal (-Real.log r - 1) * I_B0 ≤ ∫⁻ α in transDom lam,
        ENNReal.ofReal (periodicZeroModeA0 k (shiftedUpperHarmonic lam T α) +
          B₀ α * (-Real.log r - 1)) ∂μ := by
      dsimp only [I_B0]; rw [← lintegral_const_mul _ hm_B0]
      refine setLIntegral_mono_ae' (measurableSet_transDom lam) ?_
      filter_upwards [hper_ae] with α hα_per hα
      have ha0_nn := (lintegral_Ico_normalizedLeafHarmonic_eq_ofReal_zeroModes hlam0 hT hfin hk
        ((mem_transDom_iff_of_pos hlam0).mp hα) hα_per).1
      rw [← ENNReal.ofReal_mul hlog1_nn]
      exact ENNReal.ofReal_le_ofReal (by linarith [mul_comm (-Real.log r - 1) (B₀ α)])
    calc ENNReal.ofReal (2 * lam * (-Real.log r - 1)) * I_B0
        = ENNReal.ofReal (2 * lam) * (ENNReal.ofReal (-Real.log r - 1) * I_B0) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := (mul_le_mul_of_nonneg_left h_a0_drop bot_le).trans
            (periodic_lelong_zeroModes_lower_bound hlam0 hlam1 hr0 hr1 hT hfin hnosep hk hinv)
  have hI0 : I_B0 = 0 := by
    by_contra hne0
    let C : ℝ≥0∞ := lelongNumberAtZero T + 1
    have hC_lt_top : C < ⊤ := ENNReal.add_lt_top.mpr ⟨hlelong, ENNReal.one_lt_top⟩
    have hlt_C : lelongNumberAtZero T < C := ENNReal.lt_add_right hlelong.ne one_ne_zero
    rw [lelongNumberAtZero_def] at hlt_C
    let m₀ : ℝ≥0∞ := min I_B0 1
    have hm₀_pos : 0 < m₀ := lt_min (pos_iff_ne_zero.mpr hne0) zero_lt_one
    have hm₀_ne_top : m₀ ≠ ⊤ := (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
    have hm₀_real_pos : 0 < m₀.toReal := ENNReal.toReal_pos hm₀_pos.ne' hm₀_ne_top
    let M : ℝ := (C.toReal + 1) / m₀.toReal
    have hM_pos : 0 < M := div_pos (by positivity) hm₀_real_pos
    have hev_Ioc : ∀ᶠ r in 𝓝[>] 0, r ∈ Ioc 0 (Real.exp (-(1 + M / (2 * lam)))) :=
      Ioc_mem_nhdsGT (Real.exp_pos _)
    obtain ⟨r, hr_Ioc, hr_lt⟩ := (hev_Ioc.and (eventually_lt_of_limsup_lt hlt_C)).exists
    have hr1 : r ≤ Real.exp (-1) := hr_Ioc.2.trans (Real.exp_le_exp.mpr (by
      have : 0 ≤ M / (2 * lam) := div_nonneg hM_pos.le (by positivity); linarith))
    have hM_le : M ≤ 2 * lam * (-Real.log r - 1) := by
      have hlog_le := (Real.log_le_log hr_Ioc.1 hr_Ioc.2).trans_eq (Real.log_exp _)
      have : 2 * lam * ((1 + M / (2 * lam)) - 1) = M := by field_simp [hlam0.ne']; ring
      nlinarith
    have hC_lt_M : C < ENNReal.ofReal M * I_B0 := calc
      C = ENNReal.ofReal C.toReal := (ENNReal.ofReal_toReal hC_lt_top.ne).symm
      _ < ENNReal.ofReal (C.toReal + 1) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
          (by linarith)
      _ = ENNReal.ofReal M * m₀ := by
          rw [show C.toReal + 1 = M * m₀.toReal by dsimp [M]; field_simp [hm₀_real_pos.ne'],
            ENNReal.ofReal_mul hM_pos.le, ENNReal.ofReal_toReal hm₀_ne_top]
      _ ≤ ENNReal.ofReal M * I_B0 := mul_le_mul_of_nonneg_left (min_le_left _ _) bot_le
    exact lt_irrefl C <| hC_lt_M.trans_le <| (mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal hM_le) bot_le).trans ((h_r_bound hr_Ioc.1 hr1).trans_lt hr_lt).le
  have hae_le0 : ∀ᵐ α ∂μ, B₀ α ≤ 0 := by
    have hae_res := (setLIntegral_eq_zero_iff' (measurableSet_transDom lam) hm_B0.aemeasurable).mp
      hI0
    filter_upwards [hae_res, hae_T] with α hα_zero hα_T
    exact ENNReal.ofReal_eq_zero.mp (hα_zero hα_T)
  filter_upwards [hae_B0_nn, hae_le0] with α hnn hle; exact le_antisymm hle hnn

/-- Corollary of Lemma 4.2: when the trivial extension of `T` across
`0` is `dd^c`-closed, `lelongNumberAtZero T < ⊤` by Skoda finiteness, so
`periodicZeroModeB0 k (H_α (· + i)) = 0` for `μ`-a.e. `α`. -/
theorem periodicZeroModeB0_ae_eq_zero_of_trivialExtension_ddcClosed {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam0.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam0.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) (hnosep : NoSeparatrixMass T)
    (hddc : IsDdcClosed (trivialExtension T)) {k : ℕ} (hk : 1 ≤ k)
    (hinv : currentPushforwardCLE (monodromyMap (lam : ℂ) k)
      (monodromyMap_image_puncturedBidisc lam k) T = T) :
    ∀ᵐ α ∂(leafTransMeasure lam T),
      periodicZeroModeB0 k (fun z ↦ normalizedLeafHarmonic lam T α (z + Complex.I)) = 0 :=
  periodicZeroModeB0_ae_eq_zero_of_lelong_lt_top hlam0 hlam1 hT hfin hnosep
    (lelongNumberAtZero_lt_top_of_trivialExtension
      (hT.isPositiveCurrent11_punctured (by exact_mod_cast hlam0.ne')) hfin hddc)
    hk hinv

/-! ### 5. Positive Lelong Number for Periodic (`0 < λ ≤ 1`) and Rational (`λ > 0`) Currents -/

/-- For a periodic directed harmonic current `T` with `0 < λ ≤ 1` and `NoSeparatrixMass T`, the
horizontal line mass at `v = 1` lower-bounds the Lelong number at `0` (`lelong.tex`, Sections 4
and 5.1): `(λ / π) * lineMass lam T 0 ≤ lelongNumberAtZero T`. -/
theorem lineMass_le_lelongNumberAtZero_of_periodic_of_Ioc {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam0.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam0.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) (hnosep : NoSeparatrixMass T) (hper : IsPeriodicCurrent lam T) :
    ENNReal.ofReal (lam / Real.pi) * lineMass lam T 0 ≤ lelongNumberAtZero T := by
  obtain ⟨k, hk, hinv⟩ := isPeriodicCurrent_iff.mp hper
  let μ := leafTransMeasure lam T
  let A₀ (α : ℂ) := periodicZeroModeA0 k (shiftedUpperHarmonic lam T α)
  let B₀ (α : ℂ) := periodicZeroModeB0 k (shiftedUpperHarmonic lam T α)
  have hk_pos : (0 : ℝ≥0∞) < (k : ℝ≥0∞) := Nat.cast_pos.mpr hk
  have hk_ne_top : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
  have hm_in : Measurable (fun p : ℂ × ℝ ↦
      ENNReal.ofReal (normalizedLeafHarmonic lam T p.1 ((p.2 : ℂ) + Complex.I))) :=
    ((measurable_normalizedLeafHarmonic lam T).comp
      (((Complex.continuous_ofReal.measurable.comp measurable_snd).add_const
        Complex.I).prodMk measurable_fst)).ennreal_ofReal
  have ha0_eq_lineMass :
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ α in transDom lam, ENNReal.ofReal (A₀ α) ∂μ =
        lineMass lam T 0 := by
    have ha0_pt : ∀ α : ℂ, ENNReal.ofReal (2 * Real.pi * (k : ℝ)) * ENNReal.ofReal (A₀ α) =
        ∑ m ∈ Finset.range k,
          ∫⁻ u in Ico (2 * (m : ℝ) * Real.pi) (2 * (m : ℝ) * Real.pi + 2 * Real.pi),
            ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + Complex.I)) ∂volume := by
      intro α
      rw [show A₀ α = periodicZeroModeA0 k (shiftedUpperHarmonic lam T α) from rfl,
        periodicZeroModeA0_def, ← ENNReal.ofReal_mul (by positivity),
        mul_inv_cancel_left₀ (by positivity)]
      have hint : IntegrableOn (fun u : ℝ ↦ normalizedLeafHarmonic lam T α ((u : ℂ) + Complex.I))
          (Ico (0 : ℝ) (2 * Real.pi * (k : ℝ))) volume := by
        simpa using ((continuous_normalizedLeafHarmonic_horiz hlam0 hT hfin α
          one_pos).continuousOn.integrableOn_Icc).mono_set Ico_subset_Icc_self
      rw [show (fun u : ℝ ↦ shiftedUpperHarmonic lam T α (u : ℂ)) =
          fun u : ℝ ↦ normalizedLeafHarmonic lam T α ((u : ℂ) + Complex.I) from rfl,
        intervalIntegral.integral_of_le (by positivity),
        ← MeasureTheory.integral_Ico_eq_integral_Ioc, ofReal_integral_eq_lintegral_ofReal hint
          (.of_forall fun _ ↦ normalizedLeafHarmonic_nonneg lam T α _),
        ← lintegral_sum_Ico_two_pi k]
    have hm_a0 : Measurable (fun α : ℂ ↦ ENNReal.ofReal (A₀ α)) :=
      (measurable_periodicZeroModeA0_shifted lam T k).ennreal_ofReal
    have hm_line : ∀ m : ℕ, Measurable (fun α : ℂ ↦
        ∫⁻ u in Ico (2 * (m : ℝ) * Real.pi) (2 * (m : ℝ) * Real.pi + 2 * Real.pi),
          ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + Complex.I)) ∂volume) :=
      fun _ ↦ measurable_setLIntegral_const_set measurableSet_Ico hm_in
    have hk_eq : (k : ℝ≥0∞) * (ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ α in transDom lam, ENNReal.ofReal (A₀ α) ∂μ) = (k : ℝ≥0∞) * lineMass lam T 0 := by
      calc (k : ℝ≥0∞) * (ENNReal.ofReal (2 * Real.pi) *
            ∫⁻ α in transDom lam, ENNReal.ofReal (A₀ α) ∂μ)
          = ENNReal.ofReal (2 * Real.pi * (k : ℝ)) *
              ∫⁻ α in transDom lam, ENNReal.ofReal (A₀ α) ∂μ := by
              rw [← ENNReal.ofReal_natCast k, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              congr 2; ring
        _ = ∫⁻ α in transDom lam,
              ENNReal.ofReal (2 * Real.pi * (k : ℝ)) * ENNReal.ofReal (A₀ α) ∂μ :=
            (lintegral_const_mul _ hm_a0).symm
        _ = ∑ m ∈ Finset.range k, ∫⁻ α in transDom lam,
              ∫⁻ u in Ico (2 * (m : ℝ) * Real.pi) (2 * (m : ℝ) * Real.pi + 2 * Real.pi),
                ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + Complex.I))
                ∂volume ∂μ := by
            simp_rw [ha0_pt]; exact lintegral_finsetSum (Finset.range k) fun m _ ↦ hm_line m
        _ = (k : ℝ≥0∞) * lineMass lam T 0 := by
            have h_each : ∀ m : ℕ, (∫⁻ α in transDom lam,
                ∫⁻ u in Ico (2 * (m : ℝ) * Real.pi) (2 * (m : ℝ) * Real.pi + 2 * Real.pi),
                  ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + Complex.I))
                  ∂volume ∂μ) = lineMass lam T 0 := fun m ↦ by
              simpa [μ, lineMass_def] using lineMass_eq_zero hlam0 hT hfin (m : ℤ)
            simp_rw [h_each, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact (ENNReal.mul_right_inj hk_pos.ne' hk_ne_top).mp hk_eq
  have hper_ae := periodic_normalizedLeafHarmonic_of_pos hlam0 hT hfin hinv
  have h_r_le : ∀ r : ℝ, r ∈ Ioc 0 (Real.exp (-1)) →
      ENNReal.ofReal (lam / Real.pi) * lineMass lam T 0 ≤
        ENNReal.ofReal ((Real.pi * r ^ 2)⁻¹) * kahlerMass T (bidisc r) := fun r ⟨hr0, hr1⟩ ↦ by
    have hlog_ge1 : 1 ≤ -Real.log r := by
      have := (Real.log_le_log hr0 hr1).trans_eq (Real.log_exp (-1)); linarith
    have h_drop_b0 : ∫⁻ α in transDom lam, ENNReal.ofReal (A₀ α) ∂μ ≤
        ∫⁻ α in transDom lam, ENNReal.ofReal (A₀ α + B₀ α * (-Real.log r - 1)) ∂μ := by
      refine setLIntegral_mono_ae' (measurableSet_transDom lam) ?_
      filter_upwards [hper_ae] with α hα_per hα
      have hb0_nn := (lintegral_Ico_normalizedLeafHarmonic_eq_ofReal_zeroModes hlam0 hT hfin hk
        ((mem_transDom_iff_of_pos hlam0).mp hα) hα_per).2.1
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right
        (mul_nonneg hb0_nn (sub_nonneg.mpr hlog_ge1)))
    calc ENNReal.ofReal (lam / Real.pi) * lineMass lam T 0
        = ENNReal.ofReal (lam / Real.pi) *
            (ENNReal.ofReal (2 * Real.pi) * ∫⁻ α in transDom lam, ENNReal.ofReal (A₀ α) ∂μ) := by
            rw [ha0_eq_lineMass]
      _ = ENNReal.ofReal (2 * lam) * ∫⁻ α in transDom lam, ENNReal.ofReal (A₀ α) ∂μ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2; field_simp [Real.pi_ne_zero]
      _ ≤ ENNReal.ofReal (2 * lam) *
            ∫⁻ α in transDom lam, ENNReal.ofReal (A₀ α + B₀ α * (-Real.log r - 1)) ∂μ :=
            mul_le_mul_of_nonneg_left h_drop_b0 bot_le
      _ ≤ _ := periodic_lelong_zeroModes_lower_bound hlam0 hlam1 hr0 hr1 hT hfin hnosep hk hinv
  rw [lelongNumberAtZero_def]
  refine le_limsup_of_frequently_le (Eventually.frequently ?_) (by isBoundedDefault)
  filter_upwards [Ioc_mem_nhdsGT (Real.exp_pos (-1))] with r hr
  exact h_r_le r hr

/-- Strict positivity of `lelongNumberAtZero T` for any nonzero periodic directed harmonic current
with `0 < λ ≤ 1` and `NoSeparatrixMass T`. -/
theorem pos_lelongNumberAtZero_of_periodic_of_Ioc {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam0.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam0.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) (hnosep : NoSeparatrixMass T) (hT0 : T ≠ 0)
    (hper : IsPeriodicCurrent lam T) :
    0 < lelongNumberAtZero T :=
  lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (div_pos hlam0 Real.pi_pos)).ne'
      (lineMass_pos_of_ne_zero hlam0 hT hfin hnosep hT0 0).ne')
    (lineMass_le_lelongNumberAtZero_of_periodic_of_Ioc hlam0 hlam1 hT hfin hnosep hper)

/-- Strict positivity of `lelongNumberAtZero T` for any nonzero directed harmonic current when
`λ ∈ ℚ ∩ (0, 1]` and `NoSeparatrixMass T` (`lelong.tex`, Section 4). -/
theorem pos_lelongNumberAtZero_of_rat_Ioc {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hlam_rat : ¬ Irrational lam) {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam0.ne') 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam0.ne')).symm ▸ T))
    (hfin : HasFiniteMass T) (hnosep : NoSeparatrixMass T) (hT0 : T ≠ 0) :
    0 < lelongNumberAtZero T :=
  pos_lelongNumberAtZero_of_periodic_of_Ioc hlam0 hlam1 hT hfin hnosep hT0
    (isPeriodicCurrent_of_rat hlam_rat T)

private lemma isDirectedHarmonicCurrent_cast_eq {μ₁ μ₂ : ℂ} (hμ : μ₁ = μ₂)
    (h1 : μ₁ ≠ 0) (h2 : μ₂ ≠ 0) {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation μ₁ h1 1 zero_lt_one)
      ((linearFoliation_regOpens_eq μ₁ h1).symm ▸ T)) :
    IsDirectedHarmonicCurrent (linearFoliation μ₂ h2 1 zero_lt_one)
      ((linearFoliation_regOpens_eq μ₂ h2).symm ▸ T) := by
  subst hμ; exact hT

/-- Strict positivity of `lelongNumberAtZero T` for any nonzero directed harmonic current when
`λ ∈ ℚ ∩ (1, ∞)` and `NoSeparatrixMass T`, via coordinate swap `coordSwapCLE` (`λ ↦ λ⁻¹`). -/
theorem pos_lelongNumberAtZero_of_rat_gt_one {lam : ℝ} (hlam1 : 1 < lam)
    (hlam_rat : ¬ Irrational lam) {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent
      (linearFoliation (lam : ℂ) (by exact_mod_cast (lt_trans zero_lt_one hlam1).ne') 1
        zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ)
        (by exact_mod_cast (lt_trans zero_lt_one hlam1).ne')).symm ▸ T))
    (hfin : HasFiniteMass T) (hnosep : NoSeparatrixMass T) (hT0 : T ≠ 0) :
    0 < lelongNumberAtZero T := by
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam1
  have hlamC : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam0.ne'
  have hinv0 : 0 < lam⁻¹ := inv_pos.mpr hlam0
  have hinv1 : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam1.le
  have hinv_rat : ¬ Irrational lam⁻¹ := by
    rw [Irrational, not_not] at hlam_rat ⊢
    obtain ⟨q, rfl⟩ := hlam_rat; exact ⟨q⁻¹, by push_cast; rfl⟩
  let T' := currentPushforwardCLE coordSwapCLE coordSwapCLE_image_puncturedBidisc T
  have hpos : IsPositiveCurrent11 T := hT.isPositiveCurrent11_punctured hlamC
  have hT' : IsDirectedHarmonicCurrent
      (linearFoliation ((lam⁻¹ : ℝ) : ℂ) (by exact_mod_cast hinv0.ne') 1 zero_lt_one)
      ((linearFoliation_regOpens_eq ((lam⁻¹ : ℝ) : ℂ)
        (by exact_mod_cast hinv0.ne')).symm ▸ T') :=
    isDirectedHarmonicCurrent_cast_eq (Complex.ofReal_inv lam).symm (inv_ne_zero hlamC)
      (by exact_mod_cast hinv0.ne')
      (isDirectedHarmonicCurrent_currentPushforwardCLE_coordSwap hlamC hT)
  have hlelong' : 0 < lelongNumberAtZero T' := pos_lelongNumberAtZero_of_rat_Ioc hinv0 hinv1
    hinv_rat hT' (hasFiniteMass_currentPushforwardCLE_coordSwap hpos hfin)
    (noSeparatrixMass_currentPushforwardCLE_coordSwap hpos hnosep)
    ((currentPushforwardCLE_coordSwap_ne_zero_iff T).mpr hT0)
  rwa [lelongNumberAtZero_currentPushforwardCLE_coordSwap hpos] at hlelong'

end Papers.arxiv_2011_05909
end
