module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Rocha, "Lp-improving properties of
   certain singular measures on the Heisenberg group", arXiv:2001.06936v2,
   https://arxiv.org/abs/2001.06936v2. Original paper copyright (c) 2020 Pablo Rocha, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_06936.MollifiedOperator
public import Papers.arxiv_2001_06936.SteinInterpolation

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Analytic Strip Regularity and Exponential Growth for the Mollified Operator Family

This module formalizes the linearity of $T_{w,\varepsilon,\mu}$ on box-restricted simple
functions together with the continuity on `verticalClosedStrip 0 1`, complex differentiability on
`verticalStrip 0 1`, and exponential vertical-strip growth bounds required by the damped Hadamard
three-lines theorem (`steinInterpolation_eLpNorm_le`), supporting Section 3 of Pablo Rocha,
*"$L^p$-improving properties of certain singular measures on the Heisenberg group"*
(`arXiv:2001.06936v2`).

## Main declarations

- `Papers.arxiv_2001_06936.simpleFunc_norm_le_sup`.
- `Papers.arxiv_2001_06936.mollifiedRightConv_restrict_add`,
  `Papers.arxiv_2001_06936.mollifiedRightConv_restrict_smul`.
- `Papers.arxiv_2001_06936.mollifiedRightConv_strip_data`.

## Source correspondence

- `main.tex` (`arXiv:2001.06936v2`):
  - Section 3 (`L265–L297`): analyticity and tempered strip growth of the operator family
    $T_{z,\varepsilon}$ on the interpolation strip.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open Complex.HadamardThreeLines (verticalStrip verticalClosedStrip)
open scoped ContDiff ENNReal NNReal Real FourierTransform SchwartzMap Matrix

namespace Papers.arxiv_2001_06936

section AnalyticStrip

variable {n : ℕ}

theorem simpleFunc_norm_le_sup {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (u : SimpleFunc α E) (x : α) : ‖u x‖ ≤ (u.range.sup fun c ↦ ‖c‖₊ : ℝ≥0) := by
  exact_mod_cast Finset.le_sup (f := fun c ↦ ‖c‖₊) (u.mem_range_self x)

private lemma wfn_re_im_of_closedBall {a₀ : ℝ} (ha₀ : 0 < a₀) {w₀ z : ℂ} {Rw₀ : ℝ}
    (hz : z ∈ closedBall w₀ Rw₀) :
    (-a₀ + (a₀ + 1) * w₀).re - (a₀ + 1) * Rw₀ ≤ (-a₀ + (a₀ + 1) * z).re ∧
      (-a₀ + (a₀ + 1) * z).re ≤ (-a₀ + (a₀ + 1) * w₀).re + (a₀ + 1) * Rw₀ ∧
      |(-a₀ + (a₀ + 1) * z).im| ≤ |(-a₀ + (a₀ + 1) * w₀).im| + (a₀ + 1) * Rw₀ := by
  have hdist : ‖z - w₀‖ ≤ Rw₀ := mem_closedBall_iff_norm.mp hz
  have hre := abs_le.mp (by
    simpa [Complex.sub_re] using (Complex.abs_re_le_norm (z - w₀)).trans hdist)
  have him : |z.im - w₀.im| ≤ Rw₀ := by
    simpa [Complex.sub_im] using (Complex.abs_im_le_norm (z - w₀)).trans hdist
  have hre1 : ∀ u : ℂ, (-a₀ + (a₀ + 1) * u).re = -a₀ + (a₀ + 1) * u.re := fun _ ↦ by
    simp [Complex.add_re, Complex.mul_re]
  have him1 : ∀ u : ℂ, (-a₀ + (a₀ + 1) * u).im = (a₀ + 1) * u.im := fun _ ↦ by
    simp [Complex.add_im, Complex.mul_im]
  have h2 : |z.im| ≤ |w₀.im| + Rw₀ := by linarith [abs_sub_abs_le_abs_sub z.im w₀.im]
  refine ⟨?_, ?_, ?_⟩
  · rw [hre1, hre1]; nlinarith [hre.1]
  · rw [hre1, hre1]; nlinarith [hre.2]
  · rw [him1, him1, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < a₀ + 1)]; nlinarith

private lemma mollifiedRightConv_norm_le_of_strip
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) {μ : Measure (HeisenbergGroup n)} (hμ : μ ≤ muA A)
    {ε : ℝ} (hε : 0 < ε) {f : HeisenbergGroup n → ℂ} (hf : Measurable f)
    {M : ℕ} {R Brc : ℝ} (_hR : 0 ≤ R) (_hBrc : 0 ≤ Brc)
    (hrc_van : ∀ x : EuclideanSpace ℝ (Fin (2 * n)),
      ‖x‖ ≤ M → ∀ s, R < |s| → rightConv μ f ⟨x, s⟩ = 0)
    (hrc_bnd : ∀ x : EuclideanSpace ℝ (Fin (2 * n)),
      ‖x‖ ≤ M → ∀ s, ‖rightConv μ f ⟨x, s⟩‖ ≤ Brc)
    {a₁ b₁ im₁ C₁ : ℝ} {N₁ : ℕ} (_hC₁ : 0 ≤ C₁)
    (hker₁ : ∀ w : ℂ, a₁ ≤ w.re → w.re ≤ b₁ → ∀ u : ℝ,
      ‖homKer hε w u‖ ≤ C₁ * Real.exp (Real.pi * |w.im|) * (1 + |u|) ^ N₁)
    {w : ℂ} (hre : a₁ ≤ w.re ∧ w.re ≤ b₁) (him : |w.im| ≤ im₁)
    {p : HeisenbergGroup n} (hp : p ∈ hBox n M) :
    ‖mollifiedRightConv μ hε w f p‖ ≤
      2 * R * Brc * C₁ * Real.exp (Real.pi * im₁) * (1 + (M : ℝ) + R) ^ N₁ := by
  have : SigmaFinite μ := sigmaFinite_of_le_muA A hμ
  rcases mem_hBox_iff.mp hp with ⟨hpx, hpt⟩
  have hker : ∀ s ∈ Set.Icc (-R) R,
      ‖homKer hε w (p.t - s)‖ ≤ C₁ * Real.exp (Real.pi * im₁) * (1 + (M : ℝ) + R) ^ N₁ :=
    fun s hs ↦ (hker₁ w hre.1 hre.2 (p.t - s)).trans (by
      have hts : |p.t - s| ≤ (M : ℝ) + R := (abs_sub p.t s).trans (add_le_add hpt (abs_le.mpr hs))
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left him Real.pi_pos.le)) (by positivity))
        (pow_le_pow_left₀ (by positivity) (by linarith : 1 + |p.t - s| ≤ 1 + (M : ℝ) + R) N₁)
        (by positivity) (by positivity))
  have hint_s : Integrable
      (fun s : ℝ ↦ rightConv μ f ⟨p.x, s⟩ * homKer hε w (p.t - s)) volume :=
    integrable_Icc_of_bound (measurable_rc_mul_homKer hε w hf p).stronglyMeasurable
      (R := R) (B := Brc * (C₁ * Real.exp (Real.pi * im₁) * (1 + (M : ℝ) + R) ^ N₁))
      (fun s hs ↦ by
        rw [norm_mul]; exact mul_le_mul (hrc_bnd p.x hpx s) (hker s hs) (norm_nonneg _)
          (by positivity))
      (fun s hs ↦ by rw [hrc_van p.x hpx s hs, zero_mul])
  calc ‖mollifiedRightConv μ hε w f p‖
      ≤ ∫ s : ℝ, ‖rightConv μ f ⟨p.x, s⟩ * homKer hε w (p.t - s)‖ := by
        rw [mollifiedRightConv_def]; exact norm_integral_le_integral_norm _
    _ = ∫ s in Set.Icc (-R) R, ‖rightConv μ f ⟨p.x, s⟩ * homKer hε w (p.t - s)‖ :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
          rw [hrc_van p.x hpx s (not_le.mp fun h ↦ hs (abs_le.mp h)), zero_mul, norm_zero]).symm
    _ ≤ ∫ _ in Set.Icc (-R) R,
          Brc * (C₁ * Real.exp (Real.pi * im₁) * (1 + (M : ℝ) + R) ^ N₁) :=
        setIntegral_mono_on hint_s.norm.integrableOn
          (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc fun s hs ↦ by
            rw [norm_mul]; exact mul_le_mul (hrc_bnd p.x hpx s) (hker s hs) (norm_nonneg _)
              (by positivity)
    _ = _ := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith)]; ring

theorem mollifiedRightConv_restrict_add
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) {μ : Measure (HeisenbergGroup n)} (hμ : μ ≤ muA A)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) (w : ℂ) (v₁ v₂ : SimpleFunc (HeisenbergGroup n) ℂ)
    (p : HeisenbergGroup n) :
    mollifiedRightConv μ hε w ((v₁ + v₂).restrict (hBox n N)) p =
      mollifiedRightConv μ hε w (v₁.restrict (hBox n N)) p +
        mollifiedRightConv μ hε w (v₂.restrict (hBox n N)) p := by
  have : SigmaFinite μ := sigmaFinite_of_le_muA A hμ
  obtain ⟨N₀, C₀, _, hker_grow⟩ := homKer_strip_growth hε w.re w.re
  have hres_supp : ∀ (v : SimpleFunc (HeisenbergGroup n) ℂ) q,
      q ∉ hBox n N → v.restrict (hBox n N) q = 0 := fun v q hq ↦ by
    rw [SimpleFunc.restrict_apply _ (measurableSet_hBox n N), Set.indicator_of_notMem hq]
  have hres_eq : ∀ q, ((v₁ + v₂).restrict (hBox n N)) q =
      (v₁.restrict (hBox n N)) q + (v₂.restrict (hBox n N)) q := fun q ↦ by
    by_cases hq : q ∈ hBox n N <;>
      simp [SimpleFunc.restrict_apply _ (measurableSet_hBox n N), hq]
  have hint_s : ∀ v : SimpleFunc (HeisenbergGroup n) ℂ, Integrable (fun s : ℝ ↦
      rightConv μ (v.restrict (hBox n N)) ⟨p.x, s⟩ * homKer hε w (p.t - s)) volume := fun v ↦ by
    obtain ⟨Rw, Brcw, _, _, hvan, hbnd, _, _⟩ := rightConv_vertical_support_and_bound A hμ
      (v.restrict (hBox n N)).measurable (NNReal.coe_nonneg _) (simpleFunc_norm_le_sup _)
      (hres_supp v) (Nat.ceil ‖p.x‖)
    have hxle : ‖p.x‖ ≤ (Nat.ceil ‖p.x‖ : ℝ) := Nat.le_ceil _
    let Mker : ℝ := C₀ * Real.exp (Real.pi * |w.im|) * (1 + (|p.t| + Rw)) ^ N₀
    refine integrable_Icc_of_bound (measurable_rc_mul_homKer hε w
        (v.restrict (hBox n N)).measurable p).stronglyMeasurable (R := Rw) (B := Brcw * Mker)
      (fun s hs ↦ ?_) (fun s hs ↦ by rw [hvan p.x hxle s hs, zero_mul])
    have hts : |p.t - s| ≤ |p.t| + Rw := (abs_sub p.t s).trans (by linarith [abs_le.mpr hs])
    have hker : ‖homKer hε w (p.t - s)‖ ≤ Mker :=
      (hker_grow w le_rfl le_rfl (p.t - s)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) N₀)
          (by positivity))
    rw [norm_mul]; exact mul_le_mul (hbnd p.x hxle s) hker (norm_nonneg _) (by positivity)
  have hrc_add : ∀ s, rightConv μ ((v₁ + v₂).restrict (hBox n N)) ⟨p.x, s⟩ =
      rightConv μ (v₁.restrict (hBox n N)) ⟨p.x, s⟩ +
        rightConv μ (v₂.restrict (hBox n N)) ⟨p.x, s⟩ := fun s ↦ by
    rw [rightConv_def, rightConv_def, rightConv_def,
      show (fun q : HeisenbergGroup n ↦ ((v₁ + v₂).restrict (hBox n N)) (⟨p.x, s⟩ * q⁻¹)) =
        fun q ↦ (v₁.restrict (hBox n N)) (⟨p.x, s⟩ * q⁻¹) +
          (v₂.restrict (hBox n N)) (⟨p.x, s⟩ * q⁻¹) from funext fun q ↦ hres_eq _]
    exact integral_add
      (integrable_rightConv_slice A hμ (v₁.restrict (hBox n N)).measurable
        (simpleFunc_norm_le_sup _) (hres_supp v₁) p.x s)
      (integrable_rightConv_slice A hμ (v₂.restrict (hBox n N)).measurable
        (simpleFunc_norm_le_sup _) (hres_supp v₂) p.x s)
  rw [mollifiedRightConv_def, mollifiedRightConv_def, mollifiedRightConv_def,
    show (fun s : ℝ ↦ rightConv μ ((v₁ + v₂).restrict (hBox n N)) ⟨p.x, s⟩ *
      homKer hε w (p.t - s)) = fun s ↦
        rightConv μ (v₁.restrict (hBox n N)) ⟨p.x, s⟩ * homKer hε w (p.t - s) +
        rightConv μ (v₂.restrict (hBox n N)) ⟨p.x, s⟩ * homKer hε w (p.t - s) from
      funext fun s ↦ by rw [hrc_add s, add_mul]]
  exact integral_add (hint_s v₁) (hint_s v₂)

theorem mollifiedRightConv_restrict_smul
    {μ : Measure (HeisenbergGroup n)} {ε : ℝ} (hε : 0 < ε) (N : ℕ) (w c : ℂ)
    (v : SimpleFunc (HeisenbergGroup n) ℂ) (p : HeisenbergGroup n) :
    mollifiedRightConv μ hε w ((c • v).restrict (hBox n N)) p =
      c * mollifiedRightConv μ hε w (v.restrict (hBox n N)) p := by
  have hres_eq : ∀ q : HeisenbergGroup n,
      ((c • v).restrict (hBox n N)) q = c * (v.restrict (hBox n N)) q := fun q ↦ by
    by_cases hq : q ∈ hBox n N <;>
      simp [SimpleFunc.restrict_apply _ (measurableSet_hBox n N), hq]
  have hrc_smul : ∀ s, rightConv μ ((c • v).restrict (hBox n N)) ⟨p.x, s⟩ =
      c * rightConv μ (v.restrict (hBox n N)) ⟨p.x, s⟩ := fun s ↦ by
    simp_rw [rightConv_def, hres_eq, integral_const_mul]
  simp_rw [mollifiedRightConv_def, hrc_smul, mul_assoc, integral_const_mul]

private lemma measurable_deriv_homKer {ε : ℝ} (hε : 0 < ε) :
    Measurable (fun p : ℝ × ℂ ↦ deriv (fun u : ℂ ↦ homKer hε u p.1) p.2) :=
  measurable_deriv_with_param (f := fun (u : ℝ) (z : ℂ) ↦ homKer hε z u)
    ((continuous_homKer hε).comp (continuous_snd.prodMk continuous_fst))

private lemma mollifiedRightConv_cont_point
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) {μ : Measure (HeisenbergGroup n)} (hμ : μ ≤ muA A)
    {ε : ℝ} (hε : 0 < ε) {a₀ : ℝ} (ha₀ : 0 < a₀) {f : HeisenbergGroup n → ℂ} (hf : Measurable f)
    {M : ℕ} {R Brc : ℝ} (_hR : 0 ≤ R) (_hBrc : 0 ≤ Brc)
    (hrc_van : ∀ x : EuclideanSpace ℝ (Fin (2 * n)),
      ‖x‖ ≤ M → ∀ s, R < |s| → rightConv μ f ⟨x, s⟩ = 0)
    (hrc_bnd : ∀ x : EuclideanSpace ℝ (Fin (2 * n)),
      ‖x‖ ≤ M → ∀ s, ‖rightConv μ f ⟨x, s⟩‖ ≤ Brc)
    {p : HeisenbergGroup n} (hp : p ∈ hBox n M) :
    Continuous (fun z : ℂ ↦ mollifiedRightConv μ hε (-a₀ + (a₀ + 1) * z) f p) := by
  have : SigmaFinite μ := sigmaFinite_of_le_muA A hμ
  rcases mem_hBox_iff.mp hp with ⟨hpx, hpt⟩
  let wfn : ℂ → ℂ := fun z ↦ -a₀ + (a₀ + 1) * z
  rw [continuous_iff_continuousAt]; intro w₀
  obtain ⟨N₁, C₁, _, hker₁⟩ := homKer_strip_growth hε
    ((wfn w₀).re - (a₀ + 1) * 1) ((wfn w₀).re + (a₀ + 1) * 1)
  let bound_s : ℝ → ℝ := (Set.Icc (-R) R).indicator
    (fun _ ↦ Brc * (C₁ * Real.exp (Real.pi * (|(wfn w₀).im| + (a₀ + 1) * 1)) *
      (1 + (M : ℝ) + R) ^ N₁))
  have hbound_int : Integrable bound_s volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (μ := volume) isCompact_Icc.measure_lt_top.ne)
  refine ((continuousOn_of_dominated (μ := volume) (s := ball w₀ 1) (bound := bound_s)
    (fun z _ ↦ (measurable_rc_mul_homKer (μ := μ) hε (wfn z) hf p).aestronglyMeasurable)
    (fun z hz ↦ ae_of_all _ fun s ↦ ?_) hbound_int
    (ae_of_all _ fun s ↦ (continuousOn_const.mul ((continuous_homKer hε).comp
      (((by fun_prop : Continuous wfn).prodMk (continuous_const (y := p.t - s)))
      )).continuousOn))).continuousAt
    (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).congr
    (Eventually.of_forall fun z ↦ (mollifiedRightConv_def μ hε (wfn z) f p).symm)
  obtain ⟨h1, h2, h3⟩ := wfn_re_im_of_closedBall ha₀ (ball_subset_closedBall hz)
  by_cases hs : s ∈ Set.Icc (-R) R
  · dsimp only [bound_s]; rw [Set.indicator_of_mem hs]
    have hts : |p.t - s| ≤ (M : ℝ) + R := (abs_sub p.t s).trans (add_le_add hpt (abs_le.mpr hs))
    have hker := (hker₁ (wfn z) h1 h2 (p.t - s)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left h3 Real.pi_pos.le)) (by positivity))
        (pow_le_pow_left₀ (by positivity) (by linarith : 1 + |p.t - s| ≤ 1 + (M : ℝ) + R) N₁)
        (by positivity) (by positivity))
    change ‖rightConv μ f ⟨p.x, s⟩ * homKer hε (wfn z) (p.t - s)‖ ≤ _
    rw [norm_mul]; exact mul_le_mul (hrc_bnd p.x hpx s) hker (norm_nonneg _) (by positivity)
  · dsimp only [bound_s]; rw [Set.indicator_of_notMem hs]
    change ‖rightConv μ f ⟨p.x, s⟩ * homKer hε (wfn z) (p.t - s)‖ ≤ _
    rw [hrc_van p.x hpx s (not_le.mp fun hle ↦ hs (abs_le.mp hle)), zero_mul, norm_zero]

private lemma mollifiedRightConv_hasDerivAt_point
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) {μ : Measure (HeisenbergGroup n)} (hμ : μ ≤ muA A)
    {ε : ℝ} (hε : 0 < ε) {a₀ : ℝ} (ha₀ : 0 < a₀) {f : HeisenbergGroup n → ℂ} (hf : Measurable f)
    {M : ℕ} {R Brc : ℝ} (_hR : 0 ≤ R) (_hBrc : 0 ≤ Brc)
    (hrc_van : ∀ x : EuclideanSpace ℝ (Fin (2 * n)),
      ‖x‖ ≤ M → ∀ s, R < |s| → rightConv μ f ⟨x, s⟩ = 0)
    (hrc_bnd : ∀ x : EuclideanSpace ℝ (Fin (2 * n)),
      ‖x‖ ≤ M → ∀ s, ‖rightConv μ f ⟨x, s⟩‖ ≤ Brc)
    {z₀ : ℂ} (hz₀ : z₀ ∈ verticalStrip 0 1) :
    let wfn : ℂ → ℂ := fun z ↦ -a₀ + (a₀ + 1) * z
    ∃ (r D : ℝ), 0 < r ∧ 0 ≤ D ∧ ∀ p ∈ hBox n M, ∀ z ∈ ball z₀ r,
      HasDerivAt (fun w : ℂ ↦ mollifiedRightConv μ hε (wfn w) f p)
        (∫ s : ℝ, rightConv μ f ⟨p.x, s⟩ *
          (deriv (fun u ↦ homKer hε u (p.t - s)) (wfn z) * (a₀ + 1 : ℂ))) z ∧
      ‖∫ s : ℝ, rightConv μ f ⟨p.x, s⟩ *
          (deriv (fun u ↦ homKer hε u (p.t - s)) (wfn z) * (a₀ + 1 : ℂ))‖ ≤ D := by
  intro wfn
  have : SigmaFinite μ := sigmaFinite_of_le_muA A hμ
  have hw₀_lt1 : (wfn z₀).re < 1 := by
    simp only [wfn, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.neg_re,
      Complex.add_im, Complex.ofReal_im, Complex.one_re, Complex.one_im, add_zero, zero_mul,
      sub_zero]; nlinarith [hz₀.2]
  obtain ⟨δ, D₀, hδ, _hD₀, hderiv_ker⟩ := hasDerivAt_homKer_lt_one hε hw₀_lt1
  let r : ℝ := δ / (a₀ + 1)
  refine ⟨r, 2 * R * Brc * (D₀ * (a₀ + 1)), div_pos hδ (by linarith),
    by positivity, fun p hp z hz ↦ ?_⟩
  rcases mem_hBox_iff.mp hp with ⟨hpx, hpt⟩
  have hw_ball : ∀ w ∈ ball z₀ r, wfn w ∈ ball (wfn z₀) δ := fun w hw ↦ by
    rw [mem_ball_iff_norm, show wfn w - wfn z₀ = (((a₀ + 1 : ℝ) : ℂ)) * (w - z₀) by
      dsimp [wfn]; push_cast; ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), mul_comm]
    exact (lt_div_iff₀ (by linarith : (0 : ℝ) < a₀ + 1)).mp (mem_ball_iff_norm.mp hw)
  let F : ℂ → ℝ → ℂ := fun w s ↦ rightConv μ f ⟨p.x, s⟩ * homKer hε (wfn w) (p.t - s)
  let F' : ℂ → ℝ → ℂ := fun w s ↦
    rightConv μ f ⟨p.x, s⟩ * (deriv (fun u ↦ homKer hε u (p.t - s)) (wfn w) * (a₀ + 1 : ℂ))
  have hF'_meas : AEStronglyMeasurable (F' z) volume :=
    ((measurable_rc_slice (μ := μ) hf p.x).mul (((measurable_deriv_homKer hε).comp
      ((measurable_const.sub measurable_id).prodMk measurable_const)).mul measurable_const)
      ).aestronglyMeasurable
  let bound_s : ℝ → ℝ := (Set.Icc (-R) R).indicator (fun _ ↦ Brc * (D₀ * (a₀ + 1)))
  have hbound_int : Integrable bound_s volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (μ := volume) isCompact_Icc.measure_lt_top.ne)
  have hbound_le : ∀ᵐ s ∂volume, ∀ w ∈ ball z₀ r, ‖F' w s‖ ≤ bound_s s :=
    ae_of_all _ fun s w hw ↦ by
      by_cases hs : s ∈ Set.Icc (-R) R
      · simp only [bound_s, Set.indicator_of_mem hs, F', norm_mul,
          show ‖(a₀ + 1 : ℂ)‖ = a₀ + 1 by
            rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
              Real.norm_of_nonneg (by linarith)]]
        exact mul_le_mul (hrc_bnd p.x hpx s)
          (mul_le_mul_of_nonneg_right ((hderiv_ker (wfn w) (hw_ball w hw)).2 (p.t - s))
            (by linarith)) (by positivity) (by positivity)
      · simp only [bound_s, Set.indicator_of_notMem hs, F',
          hrc_van p.x hpx s (not_le.mp fun hle ↦ hs (abs_le.mp hle)), zero_mul, norm_zero,
          le_rfl]
  have hF_int : Integrable (F z) volume := by
    obtain ⟨N₁, C₁, _, hker₁⟩ := homKer_strip_growth hε (wfn z).re (wfn z).re
    refine integrable_Icc_of_bound (measurable_rc_mul_homKer hε (wfn z) hf p).stronglyMeasurable
      (R := R) (B := Brc * (C₁ * Real.exp (Real.pi * |(wfn z).im|) * (1 + (M : ℝ) + R) ^ N₁))
      (fun s hs ↦ ?_) (fun s hs ↦ by simp only [F, hrc_van p.x hpx s hs, zero_mul])
    have hts : |p.t - s| ≤ (M : ℝ) + R := (abs_sub p.t s).trans (add_le_add hpt (abs_le.mpr hs))
    have hker := (hker₁ (wfn z) le_rfl le_rfl _).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith : 1 + |p.t - s| ≤ 1 + (M : ℝ) + R) N₁)
        (by positivity))
    dsimp only [F]; rw [norm_mul]
    exact mul_le_mul (hrc_bnd p.x hpx s) hker (norm_nonneg _) (by positivity)
  have hint_d := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_ball.mem_nhds hz)
    (Eventually.of_forall fun w ↦ (measurable_rc_mul_homKer hε (wfn w) hf p).aestronglyMeasurable)
    hF_int hF'_meas hbound_le hbound_int
    (ae_of_all _ fun s w _ ↦ ((differentiable_homKer hε (p.t - s) (wfn w)).hasDerivAt.comp w
      (by simpa [wfn] using ((hasDerivAt_id w).const_mul (a₀ + 1 : ℂ)).const_add (-a₀ : ℂ))
      ).const_mul _)).2
  refine ⟨hint_d.congr_of_eventuallyEq (Eventually.of_forall fun w ↦
    mollifiedRightConv_def μ hε (wfn w) f p), ?_⟩
  calc ‖∫ s : ℝ, F' z s‖ ≤ ∫ s : ℝ, ‖F' z s‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s : ℝ, bound_s s := integral_mono_ae
        (hbound_int.mono' hF'_meas (hbound_le.mono fun _ h ↦ h z hz)).norm hbound_int
        (hbound_le.mono fun _ h ↦ h z hz)
    _ = 2 * R * Brc * (D₀ * (a₀ + 1)) := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
          Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring

private lemma measurable_integral_deriv_homKer
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) {μ : Measure (HeisenbergGroup n)} (hμ : μ ≤ muA A)
    {ε : ℝ} (hε : 0 < ε) (a₀ : ℝ) {f : HeisenbergGroup n → ℂ} (hf : Measurable f) (w : ℂ) :
    Measurable fun q : HeisenbergGroup n ↦ ∫ s : ℝ, rightConv μ f ⟨q.x, s⟩ *
      (deriv (fun u ↦ homKer hε u (q.t - s)) w * (a₀ + 1 : ℂ)) := by
  have : SigmaFinite μ := sigmaFinite_of_le_muA A hμ
  exact (((measurable_rightConv hf).comp (HeisenbergGroup.continuous_mk.measurable.comp
    ((HeisenbergGroup.measurable_x.comp measurable_fst).prodMk measurable_snd))).mul
    (((measurable_deriv_homKer hε).comp (((HeisenbergGroup.measurable_t.comp measurable_fst).sub
      measurable_snd).prodMk measurable_const)).mul measurable_const)
    ).stronglyMeasurable.integral_prod_right'.measurable

/-- Continuity on `verticalClosedStrip 0 1`, complex differentiability on `verticalStrip 0 1`, and
exponential vertical-strip growth for the pairing of `mollifiedRightConv` against simple functions
on compact boxes `hBox`. -/
theorem mollifiedRightConv_strip_data
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) {μ : Measure (HeisenbergGroup n)} (hμ : μ ≤ muA A)
    {ε : ℝ} (hε : 0 < ε) {a₀ : ℝ} (ha₀ : 0 < a₀) (M N : ℕ)
    (v g : SimpleFunc (HeisenbergGroup n) ℂ) :
    let ν₀ : Measure (HeisenbergGroup n) := volume.restrict (hBox n M)
    let wfn : ℂ → ℂ := fun z ↦ -a₀ + (a₀ + 1) * z
    (ContinuousOn (fun z ↦ ∫ p, mollifiedRightConv μ hε (wfn z)
        (v.restrict (hBox n N)) p * g p ∂ν₀) (verticalClosedStrip 0 1) ∧
      DifferentiableOn ℂ (fun z ↦ ∫ p, mollifiedRightConv μ hε (wfn z)
        (v.restrict (hBox n N)) p * g p ∂ν₀) (verticalStrip 0 1) ∧
      ∃ C a : ℝ, 0 ≤ C ∧ 0 ≤ a ∧ ∀ z ∈ verticalClosedStrip 0 1,
        ‖∫ p, mollifiedRightConv μ hε (wfn z) (v.restrict (hBox n N)) p * g p ∂ν₀‖ ≤
          C * Real.exp (a * |z.im|)) := by
  intro ν₀ wfn
  have : SigmaFinite μ := sigmaFinite_of_le_muA A hμ
  have : IsFiniteMeasure ν₀ := isFiniteMeasure_volume_hBox n M
  let vf := v.restrict (hBox n N)
  have hres_supp : ∀ p, p ∉ hBox n N → vf p = 0 := fun p hp ↦ by
    rw [SimpleFunc.restrict_apply _ (measurableSet_hBox n N), Set.indicator_of_notMem hp]
  let Bg : ℝ := (g.range.sup fun c ↦ ‖c‖₊ : ℝ≥0)
  obtain ⟨R, Brc, hR, hBrc, hrc_van, hrc_bnd, _, _⟩ := rightConv_vertical_support_and_bound
    A hμ vf.measurable (NNReal.coe_nonneg _) (simpleFunc_norm_le_sup _) hres_supp M
  have h_moll_loc : ∀ (w₀ : ℂ) (Rw₀ : ℝ), 0 ≤ Rw₀ → ∃ Cw : ℝ, 0 ≤ Cw ∧
      ∀ z ∈ closedBall w₀ Rw₀, ∀ p ∈ hBox n M, ‖mollifiedRightConv μ hε (wfn z) vf p‖ ≤ Cw := by
    intro w₀ Rw₀ hRw₀
    obtain ⟨N₁, C₁, hC₁, hker₁⟩ := homKer_strip_growth hε
      ((wfn w₀).re - (a₀ + 1) * Rw₀) ((wfn w₀).re + (a₀ + 1) * Rw₀)
    refine ⟨2 * R * Brc * C₁ * Real.exp (Real.pi * (|(wfn w₀).im| + (a₀ + 1) * Rw₀)) *
        (1 + (M : ℝ) + R) ^ N₁, by positivity, fun z hz p hp ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := wfn_re_im_of_closedBall ha₀ hz
    exact mollifiedRightConv_norm_le_of_strip A hμ hε vf.measurable
      hR hBrc hrc_van hrc_bnd hC₁ hker₁ ⟨h1, h2⟩ h3 hp
  refine ⟨?_, ?_, ?_⟩
  · intro z₀ _
    obtain ⟨Cw, _, hCw⟩ := h_moll_loc z₀ 1 zero_le_one
    exact ((continuousOn_of_dominated (s := closedBall z₀ 1)
      (fun z _ ↦ ((measurable_mollifiedRightConv A hμ hε (wfn z)
        vf.measurable).mul g.measurable).aestronglyMeasurable.mono_measure
        Measure.restrict_le_self)
      (fun z hz ↦ ae_restrict_of_forall_mem (measurableSet_hBox n M) fun p hp ↦ by
        change ‖mollifiedRightConv μ hε (wfn z) vf p * g p‖ ≤ Cw * Bg
        rw [norm_mul]; exact mul_le_mul (hCw z hz p hp) (simpleFunc_norm_le_sup g p)
          (norm_nonneg _) (by positivity))
      (integrable_const _)
      (ae_restrict_of_forall_mem (measurableSet_hBox n M) fun p hp ↦
        ((mollifiedRightConv_cont_point A hμ hε ha₀ vf.measurable hR hBrc hrc_van hrc_bnd
          hp).mul continuous_const).continuousOn)).continuousAt
      (closedBall_mem_nhds z₀ zero_lt_one)).continuousWithinAt
  · intro z₀ hz₀
    obtain ⟨r, D, hr, _, hd_moll⟩ := mollifiedRightConv_hasDerivAt_point A hμ hε ha₀
      vf.measurable hR hBrc hrc_van hrc_bnd hz₀
    let F : ℂ → HeisenbergGroup n → ℂ := fun w p ↦
      (hBox n M).indicator (fun q ↦ mollifiedRightConv μ hε (wfn w) vf q * g q) p
    let F' : ℂ → HeisenbergGroup n → ℂ := fun w p ↦ (hBox n M).indicator (fun q ↦
      (∫ s : ℝ, rightConv μ vf ⟨q.x, s⟩ *
        (deriv (fun u ↦ homKer hε u (q.t - s)) (wfn w) * (a₀ + 1 : ℂ))) * g q) p
    have hF_meas : ∀ w, AEStronglyMeasurable (F w) ν₀ := fun w ↦
      (((measurable_mollifiedRightConv A hμ hε (wfn w) vf.measurable).mul
        g.measurable).indicator (measurableSet_hBox n M)).aestronglyMeasurable.mono_measure
        Measure.restrict_le_self
    have hF'_meas : AEStronglyMeasurable (F' z₀) ν₀ :=
      (((measurable_integral_deriv_homKer A hμ hε a₀ vf.measurable (wfn z₀)).mul
        g.measurable).indicator (measurableSet_hBox n M)).aestronglyMeasurable.mono_measure
        Measure.restrict_le_self
    obtain ⟨Cw, _, hCw⟩ := h_moll_loc z₀ r hr.le
    have hF_int : Integrable (F z₀) ν₀ := Integrable.of_bound (hF_meas z₀) (Cw * Bg)
      (ae_restrict_of_forall_mem (measurableSet_hBox n M) fun p hp ↦ by
        simp only [F, Set.indicator_of_mem hp, norm_mul]
        exact mul_le_mul (hCw z₀ (mem_closedBall_self hr.le) p hp) (simpleFunc_norm_le_sup g p)
          (norm_nonneg _) (by positivity))
    have hint_d := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_ball.mem_nhds
        (mem_ball_self hr)) (Eventually.of_forall hF_meas) hF_int hF'_meas
      (ae_restrict_of_forall_mem (measurableSet_hBox n M) fun p hp z hz ↦ by
        simp only [F', Set.indicator_of_mem hp, norm_mul]
        exact mul_le_mul (hd_moll p hp z hz).2 (simpleFunc_norm_le_sup g p) (norm_nonneg _)
          (by positivity))
      (integrable_const _)
      (ae_restrict_of_forall_mem (measurableSet_hBox n M) fun p hp z hz ↦
        ((hd_moll p hp z hz).1.mul_const (g p) |>.congr_of_eventuallyEq
          (Eventually.of_forall fun w ↦ by
            dsimp only [F, vf, wfn]; rw [Set.indicator_of_mem hp])).congr_deriv
          (by dsimp only [F', vf, wfn]; rw [Set.indicator_of_mem hp]))).2
    exact ((hint_d.congr_of_eventuallyEq (Eventually.of_forall fun w ↦
      setIntegral_congr_fun (measurableSet_hBox n M) fun p hp ↦ by
        dsimp only [F, vf]; rw [Set.indicator_of_mem hp])).differentiableAt
      ).differentiableWithinAt
  · obtain ⟨N_s, C_s, hC_s, hker_strip⟩ := homKer_strip_growth hε (-a₀) 1
    refine ⟨(2 * R * Brc * C_s * (1 + (M : ℝ) + R) ^ N_s * Bg) * (ν₀ Set.univ).toReal,
      Real.pi * (a₀ + 1), by positivity, by positivity, fun z hz ↦ ?_⟩
    have hm_bnd : ∀ p ∈ hBox n M, ‖mollifiedRightConv μ hε (wfn z) vf p * g p‖ ≤
        2 * R * Brc * C_s * Real.exp (Real.pi * (a₀ + 1) * |z.im|) *
          (1 + (M : ℝ) + R) ^ N_s * Bg := fun p hp ↦ by
      have hre : -a₀ ≤ (wfn z).re ∧ (wfn z).re ≤ 1 := by
        simp [wfn, Complex.add_re, Complex.mul_re]; constructor <;> nlinarith [hz.1, hz.2]
      have him : |(wfn z).im| ≤ (a₀ + 1) * |z.im| := by
        simp [wfn, Complex.add_im, Complex.mul_im, abs_mul, abs_of_pos (by linarith : 0 < a₀ + 1)]
      have hbd := mollifiedRightConv_norm_le_of_strip A hμ hε
        vf.measurable hR hBrc hrc_van hrc_bnd hC_s hker_strip hre him hp
      rw [norm_mul]; exact mul_le_mul (by simpa only [mul_assoc] using hbd)
        (simpleFunc_norm_le_sup g p) (norm_nonneg _) (by positivity)
    have hm_int : Integrable (fun p ↦ mollifiedRightConv μ hε (wfn z) vf p * g p) ν₀ :=
      Integrable.of_bound (((measurable_mollifiedRightConv A hμ hε (wfn z)
        vf.measurable).mul g.measurable).aestronglyMeasurable.mono_measure
        Measure.restrict_le_self) _ (ae_restrict_of_forall_mem (measurableSet_hBox n M) hm_bnd)
    calc ‖∫ p in hBox n M, mollifiedRightConv μ hε (wfn z) vf p * g p‖
        ≤ ∫ p in hBox n M, ‖mollifiedRightConv μ hε (wfn z) vf p * g p‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in hBox n M, 2 * R * Brc * C_s * Real.exp (Real.pi * (a₀ + 1) * |z.im|) *
            (1 + (M : ℝ) + R) ^ N_s * Bg :=
          integral_mono_ae (μ := ν₀) hm_int.norm (integrable_const _)
            (ae_restrict_of_forall_mem (measurableSet_hBox n M) hm_bnd)
      _ = _ := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ]; ring

end AnalyticStrip

end Papers.arxiv_2001_06936
