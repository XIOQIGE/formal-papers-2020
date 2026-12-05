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

public import Papers.arxiv_2011_05909.KernelAndStripBounds
public import Papers.arxiv_2011_05909.PeriodicityCharacterization
public import Papers.arxiv_2011_05909.StripMass

import Papers.arxiv_2011_05909.PeriodicHarmonicFourier
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry

/-!
# Vanishing Lelong Number for Negative-λ Periodic Directed Harmonic Currents

This module formalizes Section 6 and Theorem 1.5 of
`lelong.tex`, completely under standard Lean axioms:

1. `negStripZeroCoeffA`, `negStripZeroCoeffB`: explicit measurable boundary zero-mode
   coefficients reconstructed from the quarter-height and three-quarter-height horizontal
   period averages of `normalizedLeafHarmonic lam T α`, together with measurability.
2. `strip_zeroMode_affine_formula`: Lemma 6.1 applied to `normalizedLeafHarmonic lam T α`
   by interior `δ`-shifting (`δ → 0⁺`) and `PeriodicHarmonicFourier.periodic_harmonic_strip`,
   yielding nonnegativity of both coefficients and the affine zero-mode identity on
   `Ioo 0 (Real.log ‖α‖ / lam)`.
3. `bidisc_mass_eq_lintegral_negStripIntegral`: fundamental-strip integral formula expressing
   `(π r²)⁻¹ ‖T‖_{r 𝔻²}` in terms of `negStripIntegralA` and `negStripIntegralB`.
4. `tendsto_scaled_kahlerMass_zero_of_periodic_of_neg`,
   `zero_lelongNumberAtZero_of_periodic_of_neg`: Theorem 1.5
   via Lebesgue dominated convergence with the `r = 1` finite-mass bound and Lemma 6.2/6.3
   (`negStripIntegralA_pos_and_le_exp_mul_one`, `negStripIntegralB_pos_and_lt_and_le_exp_mul_one`).
5. `zero_lelongNumberAtZero_of_rat_neg`: automatic vanishing `lelongNumberAtZero T = 0` for
   all rational negative eigenvalues `λ ∈ ℚ_{< 0}`.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped Distributions Topology ENNReal Real Interval

namespace Papers.arxiv_2011_05909

/-! ### 1. Explicit Measurable Strip Zero-Mode Coefficients -/

private lemma measurable_negStripAvg (lam : ℝ) (b : ℕ)
    (T : Distribution.CurrentDim puncturedBidiscOpens 2) {h : ℂ → ℝ} (hh : Measurable h) :
    Measurable (fun α ↦ (2 * Real.pi * (b : ℝ))⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi * (b : ℝ)),
      normalizedLeafHarmonic lam T α ((u : ℂ) + (h α : ℂ) * Complex.I)) := by
  have hm : Measurable (fun p : ℂ × ℝ ↦
      normalizedLeafHarmonic lam T p.1 ((p.2 : ℂ) + (h p.1 : ℂ) * Complex.I)) :=
    (measurable_normalizedLeafHarmonic lam T).comp
      (((Complex.continuous_ofReal.measurable.comp measurable_snd).add
        ((Complex.continuous_ofReal.measurable.comp
          (hh.comp measurable_fst)).mul_const Complex.I)).prodMk measurable_fst)
  simp_rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * Real.pi * (b : ℝ) by positivity)]
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc 0 (2 * Real.pi * (b : ℝ))))).measurable.const_mul _

/-- Explicit measurable lower-boundary zero-mode coefficient `a₀(α)` reconstructed from the
`1/4`- and `3/4`-height horizontal period averages on `{0 < Im z < log ‖α‖ / lam}`. -/
def negStripZeroCoeffA (lam : ℝ) (b : ℕ)
    (T : Distribution.CurrentDim puncturedBidiscOpens 2) (α : ℂ) : ℝ :=
  let C := Real.log ‖α‖ / lam
  let I_q := (2 * Real.pi * (b : ℝ))⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi * (b : ℝ)),
    normalizedLeafHarmonic lam T α ((u : ℂ) + ((C / 4 : ℝ) : ℂ) * Complex.I)
  let I_tq := (2 * Real.pi * (b : ℝ))⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi * (b : ℝ)),
    normalizedLeafHarmonic lam T α ((u : ℂ) + ((3 * C / 4 : ℝ) : ℂ) * Complex.I)
  (3 * I_q - I_tq) / 2

lemma negStripZeroCoeffA_def (lam : ℝ) (b : ℕ)
    (T : Distribution.CurrentDim puncturedBidiscOpens 2) (α : ℂ) :
    negStripZeroCoeffA lam b T α =
      (3 * ((2 * Real.pi * (b : ℝ))⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi * (b : ℝ)),
          normalizedLeafHarmonic lam T α ((u : ℂ) + ((Real.log ‖α‖ / lam / 4 : ℝ) : ℂ) * I)) -
        (2 * Real.pi * (b : ℝ))⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi * (b : ℝ)),
          normalizedLeafHarmonic lam T α
            ((u : ℂ) + ((3 * (Real.log ‖α‖ / lam) / 4 : ℝ) : ℂ) * I)) /
        2 := by dsimp only [negStripZeroCoeffA]

/-- Explicit measurable upper-boundary zero-mode coefficient `b₀(α)` reconstructed from the
`1/4`- and `3/4`-height horizontal period averages on `{0 < Im z < log ‖α‖ / lam}`. -/
def negStripZeroCoeffB (lam : ℝ) (b : ℕ)
    (T : Distribution.CurrentDim puncturedBidiscOpens 2) (α : ℂ) : ℝ :=
  let C := Real.log ‖α‖ / lam
  let I_q := (2 * Real.pi * (b : ℝ))⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi * (b : ℝ)),
    normalizedLeafHarmonic lam T α ((u : ℂ) + ((C / 4 : ℝ) : ℂ) * Complex.I)
  let I_tq := (2 * Real.pi * (b : ℝ))⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi * (b : ℝ)),
    normalizedLeafHarmonic lam T α ((u : ℂ) + ((3 * C / 4 : ℝ) : ℂ) * Complex.I)
  (3 * I_tq - I_q) / (2 * C)

lemma negStripZeroCoeffB_def (lam : ℝ) (b : ℕ)
    (T : Distribution.CurrentDim puncturedBidiscOpens 2) (α : ℂ) :
    negStripZeroCoeffB lam b T α =
      (3 * ((2 * Real.pi * (b : ℝ))⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi * (b : ℝ)),
          normalizedLeafHarmonic lam T α
            ((u : ℂ) + ((3 * (Real.log ‖α‖ / lam) / 4 : ℝ) : ℂ) * I)) -
        (2 * Real.pi * (b : ℝ))⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi * (b : ℝ)),
          normalizedLeafHarmonic lam T α ((u : ℂ) + ((Real.log ‖α‖ / lam / 4 : ℝ) : ℂ) * I)) /
        (2 * (Real.log ‖α‖ / lam)) := by dsimp only [negStripZeroCoeffB]

/-- Measurability of `negStripZeroCoeffA lam b T`. -/
theorem measurable_negStripZeroCoeffA (lam : ℝ) (b : ℕ)
    (T : Distribution.CurrentDim puncturedBidiscOpens 2) :
    Measurable (negStripZeroCoeffA lam b T) := by
  have hC : Measurable (fun α : ℂ ↦ Real.log ‖α‖ / lam) :=
    (Real.measurable_log.comp continuous_norm.measurable).div_const lam
  exact (((measurable_negStripAvg lam b T (hC.div_const 4)).const_mul 3).sub
    (measurable_negStripAvg lam b T ((hC.const_mul 3).div_const 4))).div_const 2

/-- Measurability of `negStripZeroCoeffB lam b T`. -/
theorem measurable_negStripZeroCoeffB (lam : ℝ) (b : ℕ)
    (T : Distribution.CurrentDim puncturedBidiscOpens 2) :
    Measurable (negStripZeroCoeffB lam b T) := by
  have hC : Measurable (fun α : ℂ ↦ Real.log ‖α‖ / lam) :=
    (Real.measurable_log.comp continuous_norm.measurable).div_const lam
  exact (((measurable_negStripAvg lam b T ((hC.const_mul 3).div_const 4)).const_mul 3).sub
    (measurable_negStripAvg lam b T (hC.div_const 4))).div (hC.const_mul 2)

/-! ### 2. Lemma 6.1 Strip Application (`strip_zeroMode_affine_formula`) -/

private lemma shifted_strip_affine_at_delta {lam : ℝ} (hlam : lam < 0)
    {b : ℕ} (hb : 1 ≤ b) {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam.ne) 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam.ne)).symm ▸ T))
    (hfin : HasFiniteMass T) {α : ℂ} (hα : α ∈ transDom lam)
    (hper : ∀ z : ℂ, 0 < z.im ∧ z.im < Real.log ‖α‖ / lam →
      normalizedLeafHarmonic lam T α (z + 2 * (b : ℂ) * Real.pi) =
        normalizedLeafHarmonic lam T α z)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < (Real.log ‖α‖ / lam) / 4) :
    0 ≤ negStripZeroCoeffA lam b T α * (1 - δ / (Real.log ‖α‖ / lam)) +
        negStripZeroCoeffB lam b T α * δ ∧
      0 ≤ negStripZeroCoeffA lam b T α * (δ / (Real.log ‖α‖ / lam)) +
        negStripZeroCoeffB lam b T α * (Real.log ‖α‖ / lam - δ) ∧
      ∀ v ∈ Icc δ (Real.log ‖α‖ / lam - δ),
        ∫ u in (0 : ℝ)..(2 * Real.pi * (b : ℝ)),
          normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I) =
        2 * Real.pi * (b : ℝ) *
          (negStripZeroCoeffA lam b T α * (1 - v / (Real.log ‖α‖ / lam)) +
            negStripZeroCoeffB lam b T α * v) := by
  set C : ℝ := Real.log ‖α‖ / lam
  have hα_mem := (mem_transDom_iff_of_neg hlam).mp hα
  have hC_pos : 0 < C := div_pos_of_neg_of_neg (Real.log_neg hα_mem.1 hα_mem.2) hlam
  have hCd_pos : 0 < C - 2 * δ := by linarith
  let F : ℂ → ℝ := fun z ↦ normalizedLeafHarmonic lam T α (z + (δ : ℂ) * Complex.I)
  have hF_harm : HarmonicOnNhd F {z : ℂ | z.im ∈ Ioo (-δ) (C - δ)} := by
    have hh := harmonicOnNhd_normalizedLeafHarmonic_of_neg hlam hT hfin (norm_pos_iff.mp hα_mem.1)
    refine ((TauCeti.harmonicOnNhd_comp_add_right_iff ((δ : ℂ) * Complex.I)).mpr hh).mono
      fun z hz ↦ ?_
    simp only [mem_preimage, mem_ofPred_eq, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hF_per : ∀ u v : ℝ, v ∈ Ioo 0 (C - 2 * δ) →
      F (((u + 2 * Real.pi * (b : ℝ) : ℝ) : ℂ) + (v : ℂ) * Complex.I) =
        F ((u : ℂ) + (v : ℂ) * Complex.I) := fun u v hv ↦ by
    dsimp only [F]
    rw [show (((u + 2 * Real.pi * (b : ℝ) : ℝ) : ℂ) + (v : ℂ) * Complex.I) + (δ : ℂ) * Complex.I =
      ((u : ℂ) + (v : ℂ) * Complex.I + (δ : ℂ) * Complex.I) + 2 * (b : ℂ) * Real.pi by
      push_cast; ring]
    exact hper _ (by
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add]
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  obtain ⟨a₀, b₀, _, _, ha₀, hb₀, _, hint⟩ :=
    periodic_harmonic_strip hb hCd_pos (isOpen_Ioo.preimage Complex.continuous_im)
      (fun _ hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩) hF_harm hF_per
      (fun _ _ ↦ normalizedLeafHarmonic_nonneg lam T α _)
  have hP_pos : 0 < 2 * Real.pi * (b : ℝ) := by positivity
  let L : ℝ → ℝ := fun w ↦ a₀ * (1 - (C - 2 * δ)⁻¹ * (w - δ)) + b₀ * (w - δ)
  have hm_eq : ∀ w ∈ Icc δ (C - δ),
      ∫ u in (0 : ℝ)..(2 * Real.pi * (b : ℝ)),
        normalizedLeafHarmonic lam T α ((u : ℂ) + (w : ℂ) * Complex.I) =
      2 * Real.pi * (b : ℝ) * L w := fun w hw ↦ by
    refine Eq.trans ?_ (hint (w - δ) ⟨by linarith [hw.1], by linarith [hw.2]⟩)
    congr 1; ext u; dsimp only [F]
    rw [show (u : ℂ) + (w : ℂ) * Complex.I =
      (u : ℂ) + ((w - δ : ℝ) : ℂ) * Complex.I + (δ : ℂ) * Complex.I by push_cast; ring]
  have hIq : (2 * Real.pi * (b : ℝ))⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi * (b : ℝ)),
      normalizedLeafHarmonic lam T α ((u : ℂ) + ((C / 4 : ℝ) : ℂ) * I) = L (C / 4) := by
    rw [hm_eq _ ⟨by linarith, by linarith⟩, inv_mul_cancel_left₀ hP_pos.ne']
  have hItq : (2 * Real.pi * (b : ℝ))⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi * (b : ℝ)),
      normalizedLeafHarmonic lam T α ((u : ℂ) + ((3 * C / 4 : ℝ) : ℂ) * I) = L (3 * C / 4) := by
    rw [hm_eq _ ⟨by linarith, by linarith⟩, inv_mul_cancel_left₀ hP_pos.ne']
  have haff : ∀ w : ℝ,
      negStripZeroCoeffA lam b T α * (1 - w / C) + negStripZeroCoeffB lam b T α * w = L w :=
    fun w ↦ by
      rw [negStripZeroCoeffA_def, negStripZeroCoeffB_def,
        show Real.log ‖α‖ / lam = C from rfl, hIq, hItq]
      dsimp only [L]; field_simp [hC_pos.ne', hCd_pos.ne']; ring
  refine ⟨?_, ?_, fun v hv ↦ by rw [hm_eq v hv, haff v]⟩
  · rw [haff δ, show L δ = a₀ by dsimp [L]; ring]; exact ha₀
  · rw [show δ / C = 1 - (C - δ) / C by field_simp [hC_pos.ne']; ring, haff (C - δ),
      show L (C - δ) = b₀ * (C - 2 * δ) by
        dsimp [L]; rw [show C - δ - δ = C - 2 * δ by ring, inv_mul_cancel₀ hCd_pos.ne']; ring]
    exact mul_nonneg hb₀ hCd_pos.le

/-- Lemma 6.1 applied to `normalizedLeafHarmonic lam T α` for `μ`-a.e. `α`: both reconstructed
boundary coefficients are nonnegative and the horizontal period integral is affine on
`(0, Real.log ‖α‖ / lam)`. -/
theorem strip_zeroMode_affine_formula {lam : ℝ} (hlam : lam < 0)
    {b : ℕ} (hb : 1 ≤ b) {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam.ne) 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam.ne)).symm ▸ T))
    (hfin : HasFiniteMass T)
    (hinv : currentPushforwardCLE (monodromyMap (lam : ℂ) b)
      (monodromyMap_image_puncturedBidisc lam b) T = T) :
    ∀ᵐ α ∂(leafTransMeasure lam T),
      0 ≤ negStripZeroCoeffA lam b T α ∧
      0 ≤ negStripZeroCoeffB lam b T α ∧
      ∀ v ∈ Ioo 0 (Real.log ‖α‖ / lam),
        ∫ u in (0 : ℝ)..(2 * Real.pi * (b : ℝ)),
          normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I) =
        2 * Real.pi * (b : ℝ) *
          (negStripZeroCoeffA lam b T α * (1 - v / (Real.log ‖α‖ / lam)) +
            negStripZeroCoeffB lam b T α * v) := by
  have hae_T : ∀ᵐ α ∂(leafTransMeasure lam T), α ∈ transDom lam := by
    rw [ae_iff]; exact leafTransMeasure_compl (by exact_mod_cast hlam.ne) hT hfin
  filter_upwards [hae_T, periodic_normalizedLeafHarmonic_of_neg hlam hT hfin hinv (k := b)]
    with α hα hper
  have hα_mem := (mem_transDom_iff_of_neg hlam).mp hα
  set C : ℝ := Real.log ‖α‖ / lam
  have hC_pos : 0 < C := div_pos_of_neg_of_neg (Real.log_neg hα_mem.1 hα_mem.2) hlam
  let δn (n : ℕ) : ℝ := C / (4 * ((n : ℝ) + 2))
  have hδn : ∀ n : ℕ, 0 < δn n ∧ δn n < C / 4 := fun n ↦ ⟨by dsimp [δn]; positivity, by
    dsimp [δn]; rw [div_lt_div_iff₀ (by positivity) four_pos]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩
  have hδn_tend : Tendsto δn atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).congr fun n ↦ by simp [Nat.cast_add]; ring
    simpa [δn, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hinv.const_mul (C / 4)
  have hA_nn : 0 ≤ negStripZeroCoeffA lam b T α := ge_of_tendsto (by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub (hδn_tend.div_const C)).const_mul
      (negStripZeroCoeffA lam b T α)).add (hδn_tend.const_mul (negStripZeroCoeffB lam b T α)))
    (Eventually.of_forall fun n ↦
      (shifted_strip_affine_at_delta hlam hb hT hfin hα hper (hδn n).1 (hδn n).2).1)
  have hB_nn : 0 ≤ negStripZeroCoeffB lam b T α := nonneg_of_mul_nonneg_left (ge_of_tendsto (by
    simpa using ((hδn_tend.div_const C).const_mul (negStripZeroCoeffA lam b T α)).add
      (((tendsto_const_nhds (x := C)).sub hδn_tend).const_mul (negStripZeroCoeffB lam b T α)))
    (Eventually.of_forall fun n ↦
      (shifted_strip_affine_at_delta hlam hb hT hfin hα hper (hδn n).1 (hδn n).2).2.1))
    hC_pos
  refine ⟨hA_nn, hB_nn, fun v hv ↦ ?_⟩
  let δv : ℝ := min (min (v / 2) ((C - v) / 2)) (C / 8)
  have h1 : δv ≤ v / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : δv ≤ (C - v) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  exact (shifted_strip_affine_at_delta hlam hb hT hfin hα hper (δ := δv)
    (lt_min (lt_min (half_pos hv.1) (half_pos (sub_pos.mpr hv.2))) (by positivity))
    ((min_le_right _ _).trans_lt (by linarith))).2.2 v ⟨by linarith [hv.1], by linarith [hv.2]⟩

/-! ### 3. Strip Mass Identity via `negStripIntegralA` and `negStripIntegralB` -/

private lemma measurable_negStrip_indicator {lam r : ℝ} (hlam : lam < 0) (hr : 0 < r)
    (b : ℕ) (T : Distribution.CurrentDim puncturedBidiscOpens 2) {S : Set ℂ}
    (hS : MeasurableSet S) (hS_sub : S ⊆ {α : ℂ | 0 < ‖α‖ ∧ ‖α‖ < 1}) :
    Measurable (S.indicator fun α : ℂ ↦ ENNReal.ofReal
      (negStripZeroCoeffA lam b T α * negStripIntegralA lam ‖α‖ r +
        negStripZeroCoeffB lam b T α * negStripIntegralB lam ‖α‖ r)) := by
  let cfA : ℝ → ℝ := fun a ↦ 1 + lam * a ^ 2 * r ^ (2 * lam - 2) + (1 / (2 * Real.log a)) *
    (-2 * a ^ (-2 / lam) * r ^ (2 / lam - 2) * Real.log r +
      lam * a ^ (-2 / lam) * r ^ (2 / lam - 2) +
      2 * lam ^ 2 * a ^ 2 * r ^ (2 * lam - 2) * Real.log r - lam * a ^ 2 * r ^ (2 * lam - 2))
  let cfB : ℝ → ℝ := fun a ↦ (1 / 2 : ℝ) *
    (-(a ^ (-2 / lam) * r ^ (2 / lam - 2) * (lam + 2 * Real.log a - 2 * Real.log r) / lam) +
      a ^ 2 * r ^ (2 * lam - 2) * (1 - 2 * lam * Real.log r) - 2 * Real.log a)
  have hm_n : Measurable (fun α : ℂ ↦ ‖α‖) := continuous_norm.measurable
  have hm_log : Measurable (fun α : ℂ ↦ Real.log ‖α‖) := Real.measurable_log.comp hm_n
  have hm_rp : Measurable (fun α : ℂ ↦ ‖α‖ ^ (-2 / lam)) := hm_n.pow_const (-2 / lam)
  have hmA : Measurable (fun α : ℂ ↦ cfA ‖α‖) :=
    ((measurable_const.add ((hm_n.pow_const 2).const_mul lam |>.mul_const _)).add
      ((measurable_const.div (hm_log.const_mul 2)).mul
        ((((((hm_rp.const_mul (-2)).mul_const _).mul_const _).add
          ((hm_rp.const_mul lam).mul_const _)).add
          (((hm_n.pow_const 2).const_mul (2 * lam ^ 2)).mul_const _ |>.mul_const _)).sub
          ((hm_n.pow_const 2).const_mul lam |>.mul_const _))))
  have hmB : Measurable (fun α : ℂ ↦ cfB ‖α‖) :=
    ((((hm_rp.mul_const _).mul ((hm_log.const_mul 2).const_add lam |>.sub_const _)
        |>.div_const lam).neg.add ((hm_n.pow_const 2).mul_const _ |>.mul_const _)).sub
      (hm_log.const_mul 2)).const_mul (1 / 2 : ℝ)
  have heq : (S.indicator fun α : ℂ ↦ ENNReal.ofReal
        (negStripZeroCoeffA lam b T α * negStripIntegralA lam ‖α‖ r +
          negStripZeroCoeffB lam b T α * negStripIntegralB lam ‖α‖ r)) =
      (S.indicator fun α : ℂ ↦ ENNReal.ofReal
        (negStripZeroCoeffA lam b T α * cfA ‖α‖ + negStripZeroCoeffB lam b T α * cfB ‖α‖)) := by
    ext α; by_cases hα : α ∈ S
    · rw [indicator_of_mem hα, indicator_of_mem hα,
        negStripIntegralA_closedForm hlam (hS_sub hα) hr,
        negStripIntegralB_closedForm hlam (hS_sub hα) hr]
    · simp [hα]
  rw [heq]
  exact ((((measurable_negStripZeroCoeffA lam b T).mul hmA).add
    ((measurable_negStripZeroCoeffB lam b T).mul hmB)).ennreal_ofReal).indicator hS

private lemma measurable_setLIntegral_prod_right {β γ : Type*} [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure γ) [SFinite μ] {S : Set (β × γ)}
    (hS : MeasurableSet S) {f : β × γ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun x : β ↦ ∫⁻ y in {y : γ | (x, y) ∈ S}, f (x, y) ∂μ) := by
  have heq : (fun x : β ↦ ∫⁻ y in {y : γ | (x, y) ∈ S}, f (x, y) ∂μ) =
      fun x ↦ ∫⁻ y : γ, (S.indicator f) (x, y) ∂μ := by
    ext x
    rw [show {y : γ | (x, y) ∈ S} = Prod.mk x ⁻¹' S from rfl,
      ← lintegral_indicator (hS.preimage measurable_prodMk_left)]
    refine lintegral_congr fun y ↦ ?_; by_cases hy : (x, y) ∈ S <;> simp [hy]
  rw [heq]; exact (hf.indicator hS).lintegral_prod_right'

private def stripSliceU (j : ℕ) : Set ℝ :=
  Ico (2 * (j : ℝ) * Real.pi) (2 * (j : ℝ) * Real.pi + 2 * Real.pi)

private lemma measurable_strip_u_slice (lam : ℝ)
    (T : Distribution.CurrentDim puncturedBidiscOpens 2) (j : ℕ) :
    Measurable (fun p : ℂ × ℝ ↦ ∫⁻ u in stripSliceU j, ENNReal.ofReal
      (normalizedLeafHarmonic lam T p.1 ((u : ℂ) + (p.2 : ℂ) * Complex.I) *
        shiftedLeafJacobian lam p.1 p.2) ∂volume) :=
  measurable_setLIntegral_prod_right volume (S := {q : (ℂ × ℝ) × ℝ | q.2 ∈ stripSliceU j})
    (measurableSet_Ico.preimage measurable_snd)
    ((((measurable_normalizedLeafHarmonic lam T).comp
      (((Complex.continuous_ofReal.measurable.comp measurable_snd).add
        ((Complex.continuous_ofReal.measurable.comp
          (continuous_snd.comp continuous_fst).measurable).mul_const Complex.I)).prodMk
        (continuous_fst.comp continuous_fst).measurable)).mul
      ((measurable_shiftedLeafJacobian lam).comp measurable_fst)).ennreal_ofReal)

private lemma measurable_strip_outer_u (lam : ℝ)
    (T : Distribution.CurrentDim puncturedBidiscOpens 2) (r : ℝ) (j : ℕ) :
    Measurable (fun α : ℂ ↦
      ∫⁻ v in Ioo (-Real.log r) ((Real.log ‖α‖ - Real.log r) / lam),
        ∫⁻ u in stripSliceU j, ENNReal.ofReal
          (normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I) *
            shiftedLeafJacobian lam α v) ∂volume ∂volume) := by
  have hV_meas : MeasurableSet
      {p : ℂ × ℝ | -Real.log r < p.2 ∧ p.2 < (Real.log ‖p.1‖ - Real.log r) / lam} :=
    (isOpen_lt continuous_const continuous_snd).measurableSet.inter
      (measurableSet_lt measurable_snd
        ((((Real.measurable_log.comp continuous_norm.measurable).sub
          measurable_const).div_const lam).comp measurable_fst))
  exact measurable_setLIntegral_prod_right volume hV_meas (measurable_strip_u_slice lam T j)

private lemma lintegral_Ico_sum_period {b : ℕ} (f : ℝ → ℝ≥0∞) :
    ∑ j ∈ Finset.range b, ∫⁻ u in stripSliceU j, f u ∂volume =
      ∫⁻ u in Ico (0 : ℝ) (2 * Real.pi * (b : ℝ)), f u ∂volume := by
  have hdisj : (Finset.range b : Set ℕ).PairwiseDisjoint stripSliceU := by
    intro i _ j _ hne; rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      nlinarith [hxi.2, hxj.1, Real.pi_pos]
    · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
      nlinarith [hxj.2, hxi.1, Real.pi_pos]
  rw [← lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ico)]
  congr 2; ext x
  simp only [mem_iUnion, Finset.mem_range, exists_prop, stripSliceU, mem_Ico]
  refine ⟨fun ⟨j, hj, hlo, _⟩ ↦ ?_, fun ⟨hx0, hxb⟩ ↦ ?_⟩
  · have : (j : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hj
    exact ⟨le_trans (by positivity) hlo, by nlinarith [Real.pi_pos]⟩
  · have h2pi : 0 < 2 * Real.pi := by positivity
    refine ⟨Nat.floor (x / (2 * Real.pi)), ?_, ?_, ?_⟩
    · rw [Nat.floor_lt (div_nonneg hx0 h2pi.le), div_lt_iff₀ h2pi]; linarith
    · have := (le_div_iff₀ h2pi).mp (Nat.floor_le (div_nonneg hx0 h2pi.le)); linarith
    · have := (div_lt_iff₀ h2pi).mp (Nat.lt_floor_add_one (x / (2 * Real.pi))); linarith

private lemma negStrip_inner_lintegral_eq {lam r : ℝ} (hlam : lam < 0) (hr : r ∈ Ioc 0 1)
    {b : ℕ} {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam.ne) 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam.ne)).symm ▸ T))
    (hfin : HasFiniteMass T) {α : ℂ} (hα : α ∈ {α : ℂ | 0 < ‖α‖ ∧ ‖α‖ < r ^ (1 - lam)})
    (hA_nn : 0 ≤ negStripZeroCoeffA lam b T α) (hB_nn : 0 ≤ negStripZeroCoeffB lam b T α)
    (haff : ∀ v ∈ Ioo 0 (Real.log ‖α‖ / lam),
      ∫ u in (0 : ℝ)..(2 * Real.pi * (b : ℝ)),
        normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I) =
      2 * Real.pi * (b : ℝ) *
        (negStripZeroCoeffA lam b T α * (1 - v / (Real.log ‖α‖ / lam)) +
          negStripZeroCoeffB lam b T α * v)) :
    ∫⁻ v in Ioo (-Real.log r) ((Real.log ‖α‖ - Real.log r) / lam),
      ∫⁻ u in Ico (0 : ℝ) (2 * Real.pi * (b : ℝ)),
        ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I) *
          shiftedLeafJacobian lam α v) ∂volume ∂volume =
    ENNReal.ofReal (2 * Real.pi * (b : ℝ) * r ^ 2) *
      ENNReal.ofReal (negStripZeroCoeffA lam b T α * negStripIntegralA lam ‖α‖ r +
        negStripZeroCoeffB lam b T α * negStripIntegralB lam ‖α‖ r) := by
  have hα_lt1 : ‖α‖ < 1 := hα.2.trans_le (Real.rpow_le_one hr.1.le hr.2 (by linarith))
  have hloga_neg : Real.log ‖α‖ < 0 := Real.log_neg hα.1 hα_lt1
  set C : ℝ := Real.log ‖α‖ / lam
  set v_lo : ℝ := -Real.log r
  set v_hi : ℝ := (Real.log ‖α‖ - Real.log r) / lam
  have hv_lo_nn : 0 ≤ v_lo := neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2)
  have hv_lo_hi : v_lo < v_hi := by
    have hlog_lt := (Real.log_lt_log hα.1 hα.2).trans_eq (Real.log_rpow hr.1 (1 - lam))
    dsimp [v_lo, v_hi]; rw [lt_div_iff_of_neg hlam]; linarith
  have hv_hi_le : v_hi ≤ C := by
    have hdiff : C - v_hi = Real.log r / lam := by dsimp [C, v_hi]; field_simp [hlam.ne]; ring
    linarith [div_nonneg_of_nonpos (Real.log_nonpos hr.1.le hr.2) hlam.le]
  have hdiv : ∀ v : ℝ, v / C = lam / Real.log ‖α‖ * v := fun v ↦ by
    dsimp [C]; field_simp [hlam.ne, hloga_neg.ne]
  have h_u_eq : ∀ v ∈ Ioo v_lo v_hi,
      ∫⁻ u in Ico (0 : ℝ) (2 * Real.pi * (b : ℝ)),
        ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I) *
          shiftedLeafJacobian lam α v) ∂volume =
      ENNReal.ofReal (2 * Real.pi * (b : ℝ) *
        (negStripZeroCoeffA lam b T α * (1 - lam / Real.log ‖α‖ * v) +
          negStripZeroCoeffB lam b T α * v) *
        (2 * (Real.exp (-2 * v) + lam ^ 2 * ‖α‖ ^ 2 * Real.exp (-2 * lam * v)))) := by
    intro v hv
    have hv_0C : v ∈ Ioo 0 C := ⟨lt_of_le_of_lt hv_lo_nn hv.1, hv.2.trans_le hv_hi_le⟩
    have hg_cont : Continuous (fun u : ℝ ↦
        normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I) *
          shiftedLeafJacobian lam α v) := by
      refine Continuous.mul ?_ continuous_const
      rw [continuous_iff_continuousAt]; intro u
      have hz : ((u : ℂ) + (v : ℂ) * Complex.I) ∈ {z : ℂ | 0 < z.im ∧ z.im < C} :=
        ⟨by simpa using hv_0C.1, by simpa using hv_0C.2⟩
      have hc := (harmonicOnNhd_normalizedLeafHarmonic_of_neg hlam hT hfin
        (norm_pos_iff.mp hα.1) _ hz).1.continuousAt
      exact hc.comp (f := fun x : ℝ ↦ (x : ℂ) + (v : ℂ) * Complex.I) (by fun_prop)
    rw [← ofReal_integral_eq_lintegral_ofReal
        (hg_cont.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self)
        ((ae_restrict_mem measurableSet_Ico).mono fun u _ ↦ mul_nonneg
          (normalizedLeafHarmonic_nonneg lam T α _) (shiftedLeafJacobian_pos lam α v).le),
      MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_mul_const, haff v hv_0C, shiftedLeafJacobian_of_neg hlam α v,
      hdiv v]
  let g_v : ℝ → ℝ := fun v ↦ 2 * Real.pi * (b : ℝ) *
    (negStripZeroCoeffA lam b T α * (1 - lam / Real.log ‖α‖ * v) +
      negStripZeroCoeffB lam b T α * v) *
    (2 * (Real.exp (-2 * v) + lam ^ 2 * ‖α‖ ^ 2 * Real.exp (-2 * lam * v)))
  have hg_v_nn : ∀ v ∈ Ioo v_lo v_hi, 0 ≤ g_v v := fun v hv ↦ by
    have hv_0C : v ∈ Ioo 0 C := ⟨lt_of_le_of_lt hv_lo_nn hv.1, hv.2.trans_le hv_hi_le⟩
    have h1_nn : 0 ≤ 1 - lam / Real.log ‖α‖ * v := by
      rw [← hdiv v, sub_nonneg]; exact (div_le_one (hv_0C.1.trans hv_0C.2)).mpr hv_0C.2.le
    exact mul_nonneg (mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg hA_nn h1_nn) (mul_nonneg hB_nn hv_0C.1.le))) (by positivity)
  rw [setLIntegral_congr_fun measurableSet_Ioo h_u_eq, ← ofReal_integral_eq_lintegral_ofReal
      ((Continuous.continuousOn (by dsimp only [g_v]; fun_prop)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self) ((ae_restrict_mem measurableSet_Ioo).mono hg_v_nn),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hv_lo_hi.le]
  have hint_eq : ∫ v in v_lo..v_hi, g_v v = (2 * Real.pi * (b : ℝ) * r ^ 2) *
      (negStripZeroCoeffA lam b T α * negStripIntegralA lam ‖α‖ r +
        negStripZeroCoeffB lam b T α * negStripIntegralB lam ‖α‖ r) := by
    have hsplit : g_v = fun v : ℝ ↦ (2 * Real.pi * (b : ℝ)) *
        (negStripZeroCoeffA lam b T α * (2 * (1 - lam / Real.log ‖α‖ * v) *
          (Real.exp (-2 * v) + lam ^ 2 * ‖α‖ ^ 2 * Real.exp (-2 * lam * v))) +
        negStripZeroCoeffB lam b T α *
          (2 * v * (Real.exp (-2 * v) + lam ^ 2 * ‖α‖ ^ 2 * Real.exp (-2 * lam * v)))) := by
      ext v; dsimp only [g_v]; ring
    rw [hsplit, intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        ((Continuous.intervalIntegrable (by fun_prop) _ _).const_mul _)
        ((Continuous.intervalIntegrable (by fun_prop) _ _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      negStripIntegralA_def, negStripIntegralB_def]
    dsimp only [v_lo, v_hi]; rw [inv_pow]; field_simp [hr.1.ne']
  rw [hint_eq, ENNReal.ofReal_mul (by positivity)]

/-- Fundamental-strip mass identity for negative-`λ` periodic directed harmonic currents
(`lelong.tex`, Section 6): for `λ < 0`, `r ∈ (0, 1]`, and `b ≥ 1` with `b`-monodromy invariance,
`(π r²)⁻¹ ‖T‖_{r 𝔻²} = 2 ∫_{0 < |α| < r^{1 - λ}} (a₀(α) I_a(r) + b₀(α) I_b(r)) dμ(α)`. -/
theorem bidisc_mass_eq_lintegral_negStripIntegral {lam r : ℝ} (hlam : lam < 0) (hr : r ∈ Ioc 0 1)
    {b : ℕ} (hb : 1 ≤ b) {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam.ne) 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam.ne)).symm ▸ T))
    (hfin : HasFiniteMass T) (hnosep : NoSeparatrixMass T)
    (hinv : currentPushforwardCLE (monodromyMap (lam : ℂ) b)
      (monodromyMap_image_puncturedBidisc lam b) T = T) :
    ENNReal.ofReal ((Real.pi * r ^ 2)⁻¹) * kahlerMass T (bidisc r) =
      2 * ∫⁻ α in {α : ℂ | 0 < ‖α‖ ∧ ‖α‖ < r ^ (1 - lam)},
        ENNReal.ofReal (negStripZeroCoeffA lam b T α * negStripIntegralA lam ‖α‖ r +
          negStripZeroCoeffB lam b T α * negStripIntegralB lam ‖α‖ r)
          ∂(leafTransMeasure lam T) := by
  let μ := leafTransMeasure lam T
  let S_r : Set ℂ := {α : ℂ | 0 < ‖α‖ ∧ ‖α‖ < r ^ (1 - lam)}
  have hSr_meas : MeasurableSet S_r :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hr_pow_le1 : r ^ (1 - lam) ≤ 1 := Real.rpow_le_one hr.1.le hr.2 (by linarith)
  have hmass_sum : (b : ℝ≥0∞) * kahlerMass T (bidisc r) =
      ∫⁻ α in S_r, ∫⁻ v in Ioo (-Real.log r) ((Real.log ‖α‖ - Real.log r) / lam),
        ∫⁻ u in Ico (0 : ℝ) (2 * Real.pi * (b : ℝ)),
          ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I) *
            shiftedLeafJacobian lam α v) ∂volume ∂volume ∂μ := by
    have h1 : (b : ℝ≥0∞) * kahlerMass T (bidisc r) = ∑ j ∈ Finset.range b, ∫⁻ α in S_r,
        ∫⁻ v in Ioo (-Real.log r) ((Real.log ‖α‖ - Real.log r) / lam),
          ∫⁻ u in stripSliceU j, ENNReal.ofReal
            (normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I) *
              shiftedLeafJacobian lam α v) ∂volume ∂volume ∂μ := by
      rw [show (b : ℝ≥0∞) * kahlerMass T (bidisc r) = ∑ _j ∈ Finset.range b, kahlerMass T (bidisc r)
        from by simp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [S_r, μ, stripSliceU]
      rw [kahlerMass_bidisc_eq_lintegral_neg hlam hr hT hfin hnosep (j : ℤ)]; simp
    rw [h1, ← lintegral_finsetSum (Finset.range b) fun j _ ↦ measurable_strip_outer_u lam T r j]
    refine setLIntegral_congr_fun hSr_meas fun α _ ↦ ?_
    refine (lintegral_finsetSum (Finset.range b) fun j _ ↦
      (measurable_strip_u_slice lam T j).comp (measurable_prodMk_left (x := α))).symm.trans ?_
    exact setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ lintegral_Ico_sum_period _
  have hae_strip : ∀ᵐ α ∂(μ.restrict S_r),
      ∫⁻ v in Ioo (-Real.log r) ((Real.log ‖α‖ - Real.log r) / lam),
        ∫⁻ u in Ico (0 : ℝ) (2 * Real.pi * (b : ℝ)),
          ENNReal.ofReal (normalizedLeafHarmonic lam T α ((u : ℂ) + (v : ℂ) * Complex.I) *
            shiftedLeafJacobian lam α v) ∂volume ∂volume =
      ENNReal.ofReal (2 * Real.pi * (b : ℝ) * r ^ 2) *
        ENNReal.ofReal (negStripZeroCoeffA lam b T α * negStripIntegralA lam ‖α‖ r +
          negStripZeroCoeffB lam b T α * negStripIntegralB lam ‖α‖ r) := by
    filter_upwards [ae_restrict_mem hSr_meas,
      ae_restrict_of_ae (strip_zeroMode_affine_formula hlam hb hT hfin hinv)]
      with α hα ⟨hA_nn, hB_nn, haff⟩
    exact negStrip_inner_lintegral_eq hlam hr hT hfin hα hA_nn hB_nn haff
  let G : ℂ → ℝ≥0∞ := fun α ↦ ENNReal.ofReal
    (negStripZeroCoeffA lam b T α * negStripIntegralA lam ‖α‖ r +
      negStripZeroCoeffB lam b T α * negStripIntegralB lam ‖α‖ r)
  have hG_meas : Measurable (S_r.indicator G) := measurable_negStrip_indicator hlam hr.1 b T
    hSr_meas fun α hα ↦ ⟨hα.1, hα.2.trans_le hr_pow_le1⟩
  have h_b_mass : (b : ℝ≥0∞) * kahlerMass T (bidisc r) =
      ENNReal.ofReal (2 * Real.pi * (b : ℝ) * r ^ 2) * ∫⁻ α in S_r, G α ∂μ := by
    rw [hmass_sum, lintegral_congr_ae hae_strip, ← lintegral_indicator hSr_meas,
      ← lintegral_indicator hSr_meas, ← lintegral_const_mul _ hG_meas]
    refine lintegral_congr fun α ↦ ?_; by_cases hα : α ∈ S_r <;> simp [hα, G]
  refine (ENNReal.mul_right_inj (Nat.cast_pos.mpr hb).ne' (ENNReal.natCast_ne_top b)).mp ?_
  rw [mul_left_comm (b : ℝ≥0∞), h_b_mass, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show (Real.pi * r ^ 2)⁻¹ * (2 * Real.pi * (b : ℝ) * r ^ 2) = (b : ℝ) * 2 by
      field_simp [Real.pi_ne_zero, hr.1.ne'],
    ENNReal.ofReal_mul hb_pos.le, mul_assoc, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]

/-! ### 4. Theorem 1.5: Vanishing Lelong Number -/

/-- **Theorem 1.5**: for any negative-`λ` (`λ < 0`) periodic
directed harmonic current `T` of finite mass with `NoSeparatrixMass T`,
`(π r²)⁻¹ ‖T‖_{r 𝔻²} → 0` as `r → 0⁺`. -/
theorem tendsto_scaled_kahlerMass_zero_of_periodic_of_neg {lam : ℝ} (hlam : lam < 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam.ne) 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam.ne)).symm ▸ T))
    (hfin : HasFiniteMass T) (hnosep : NoSeparatrixMass T) (hper : IsPeriodicCurrent lam T) :
    Tendsto (fun r : ℝ ↦ ENNReal.ofReal ((Real.pi * r ^ 2)⁻¹) * kahlerMass T (bidisc r))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨b, hb, hinv⟩ := isPeriodicCurrent_iff.mp hper
  let μ := leafTransMeasure lam T
  have h1mlam : 0 < 1 - lam := by linarith
  let r₀ : ℝ := min (Real.exp (-lam ^ 2 / (2 * (1 - lam)))) (Real.exp (1 / (2 * lam * (1 - lam))))
  have hr₀_pos : 0 < r₀ := lt_min (Real.exp_pos _) (Real.exp_pos _)
  have hr₀_lt1 : r₀ < 1 := (min_le_left _ _).trans_lt (Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_neg hlam)) (by positivity)))
  let M : ℝ := max (Real.exp (lam ^ 2 / (1 - lam))) (Real.exp (1 / (-lam * (1 - lam))))
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  let S (r : ℝ) : Set ℂ := {α : ℂ | 0 < ‖α‖ ∧ ‖α‖ < r ^ (1 - lam)}
  have hS_meas : ∀ r : ℝ, MeasurableSet (S r) := fun r ↦
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  let F (r : ℝ) (α : ℂ) : ℝ≥0∞ := (S r).indicator (fun α ↦ ENNReal.ofReal
    (negStripZeroCoeffA lam b T α * negStripIntegralA lam ‖α‖ r +
      negStripZeroCoeffB lam b T α * negStripIntegralB lam ‖α‖ r)) α
  let bound (α : ℂ) : ℝ≥0∞ := ENNReal.ofReal M * F 1 α
  have hF_meas : ∀ᶠ r in 𝓝[>] 0, Measurable (F r) := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
    exact measurable_negStrip_indicator hlam hr.1 b T (hS_meas r)
      fun α hα ↦ ⟨hα.1, hα.2.trans_le (Real.rpow_le_one hr.1.le hr.2 h1mlam.le)⟩
  have hbound_fin : ∫⁻ α, bound α ∂μ ≠ ⊤ := by
    have h_mass1 : 2 * ∫⁻ α, F 1 α ∂μ < ⊤ := by
      simp_rw [F]; rw [lintegral_indicator (hS_meas 1),
        ← bidisc_mass_eq_lintegral_negStripIntegral
          hlam ⟨zero_lt_one, le_rfl⟩ hb hT hfin hnosep hinv]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (by rw [← unitBidisc_def]; exact kahlerMass_unitBidisc_lt_top_of_hasFiniteMass hfin)
    have hF1 := lt_of_le_of_lt (le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 2)) h_mass1
    dsimp only [bound]; rw [lintegral_const_mul _ (measurable_negStrip_indicator hlam one_pos b T
      (hS_meas 1) fun _ hα ↦ by simpa [S] using hα)]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF1).ne
  have h_bound : ∀ᶠ r in 𝓝[>] 0, ∀ᵐ α ∂μ, F r α ≤ bound α := by
    filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with r hr
    filter_upwards [strip_zeroMode_affine_formula hlam hb hT hfin hinv]
      with α ⟨hA_nn, hB_nn, _⟩
    by_cases hα : α ∈ S r
    · have hα_lt1 : ‖α‖ < 1 :=
        hα.2.trans_le (Real.rpow_le_one hr.1.le (hr.2.trans hr₀_lt1).le h1mlam.le)
      have hα_1 : α ∈ S 1 := ⟨hα.1, by simpa [S] using hα_lt1⟩
      have hA_bd := negStripIntegralA_pos_and_le_exp_mul_one hlam hr.1
        (hr.2.trans_le (min_le_left _ _)) hα.1 hα.2
      have hB_bd := negStripIntegralB_pos_and_lt_and_le_exp_mul_one hlam hr.1
        (hr.2.trans_le (min_le_right _ _)) hα.1 hα.2
      have h1_bd := negStripIntegral_le_inv_sq_mul_one hlam ⟨zero_lt_one, le_rfl⟩ hα.1
        (by simpa using hα_lt1)
      have hA_le : negStripIntegralA lam ‖α‖ r ≤ M * negStripIntegralA lam ‖α‖ 1 :=
        (hA_bd.2.1.le.trans hA_bd.2.2).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) h1_bd.1.le)
      have hB_le : negStripIntegralB lam ‖α‖ r ≤ M * negStripIntegralB lam ‖α‖ 1 :=
        (hB_bd.2.1.le.trans hB_bd.2.2).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) h1_bd.2.2.1.le)
      dsimp only [bound, F]
      rw [indicator_of_mem hα, indicator_of_mem hα_1, ← ENNReal.ofReal_mul hM_pos.le]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    · simp only [F, indicator_of_notMem hα, zero_le]
  have h_lim : ∀ᵐ α ∂μ, Tendsto (fun r : ℝ ↦ F r α) (𝓝[>] 0) (𝓝 0) := by
    have hrpow_tend : Tendsto (fun r : ℝ ↦ r ^ (1 - lam)) (𝓝[>] 0) (𝓝 0) := by
      have hc := Real.continuousAt_rpow_const 0 (1 - lam) (Or.inr h1mlam.le)
      simpa [Real.zero_rpow h1mlam.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [ae_iff.mpr (leafTransMeasure_compl (by exact_mod_cast hlam.ne) hT hfin)]
      with α hα
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hrpow_tend (Iio_mem_nhds ((mem_transDom_iff_of_neg hlam).mp hα).1)] with r hr_lt
    have hnot : α ∉ S r := fun hmem ↦ (not_lt_of_ge hmem.2.le) hr_lt
    simp [F, hnot]
  have h_lint : Tendsto (fun r : ℝ ↦ ∫⁻ α, F r α ∂μ) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_lintegral_filter_of_dominated_convergence bound hF_meas h_bound hbound_fin
      h_lim
  have h_scaled : Tendsto (fun r : ℝ ↦ 2 * ∫⁻ α, F r α ∂μ) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) h_lint (Or.inr (by norm_num))
  refine h_scaled.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
  rw [bidisc_mass_eq_lintegral_negStripIntegral hlam hr hb hT hfin hnosep hinv,
    ← lintegral_indicator (hS_meas r)]

/-- Corollary of Theorem 1.5: `lelongNumberAtZero T = 0` for
every periodic directed harmonic current with `λ < 0`, finite mass, and `NoSeparatrixMass T`. -/
theorem zero_lelongNumberAtZero_of_periodic_of_neg {lam : ℝ} (hlam : lam < 0)
    {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam.ne) 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam.ne)).symm ▸ T))
    (hfin : HasFiniteMass T) (hnosep : NoSeparatrixMass T) (hper : IsPeriodicCurrent lam T) :
    lelongNumberAtZero T = 0 := by
  rw [lelongNumberAtZero_def]
  exact (tendsto_scaled_kahlerMass_zero_of_periodic_of_neg hlam hT hfin hnosep hper).limsup_eq

/-! ### 5. Automatic Vanishing for Rational Negative Eigenvalues (`λ ∈ ℚ_{< 0}`) -/

/-- For every rational negative eigenvalue `λ ∈ ℚ_{< 0}`, every finite-mass directed harmonic
current `T` with `NoSeparatrixMass T` has `lelongNumberAtZero T = 0` (`lelong.tex`,
Theorem 1.5). -/
theorem zero_lelongNumberAtZero_of_rat_neg {lam : ℝ} (hlam : lam < 0)
    (hlam_rat : ¬ Irrational lam) {T : Distribution.CurrentDim puncturedBidiscOpens 2}
    (hT : IsDirectedHarmonicCurrent (linearFoliation (lam : ℂ) (by exact_mod_cast hlam.ne) 1
      zero_lt_one)
      ((linearFoliation_regOpens_eq (lam : ℂ) (by exact_mod_cast hlam.ne)).symm ▸ T))
    (hfin : HasFiniteMass T) (hnosep : NoSeparatrixMass T) :
    lelongNumberAtZero T = 0 :=
  zero_lelongNumberAtZero_of_periodic_of_neg hlam hT hfin hnosep
    (isPeriodicCurrent_of_rat hlam_rat T)

end Papers.arxiv_2011_05909
end
