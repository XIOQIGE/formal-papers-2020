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

public import Papers.arxiv_2001_06936.AnalyticStrip
public import Papers.arxiv_2001_06936.TypeSetConvexity

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Stein Complex Interpolation and Fatou Passage for the Vertical-$L^2$ Bound

This module completes the analytic-family interpolation argument of Section 3 of Pablo Rocha,
*"$L^p$-improving properties of certain singular measures on the Heisenberg group"*
(`arXiv:2001.06936v2`), applying `steinInterpolation_eLpNorm_le` on compact coordinate boxes
and passing to the limit $\varepsilon \to 0^+$ via $L^1_{\mathrm{loc}}$ convergence and Fatou's
lemma to establish `HasLpBoundWith`, `HasLpBoundedness`, and `typeSet` membership from a
vertical-$L^2$ Fourier multiplier inequality.

## Main declarations

- `Papers.arxiv_2001_06936.hasLpBoundWith_rightConv_of_verticalL2`,
  `Papers.arxiv_2001_06936.hasLpBoundWith_rightConv_of_verticalL2_concrete`,
  `Papers.arxiv_2001_06936.hasLpBoundedness_rightConv_of_verticalL2`,
  `Papers.arxiv_2001_06936.mem_typeSet_of_verticalL2`.

## Source correspondence

- `main.tex` (`arXiv:2001.06936v2`):
  - Section 3 (`L269–L297`): Stein complex interpolation of $T_z$ between $\mathrm{Re}(z) = -a_0$
    and $\mathrm{Re}(z) = 1$, followed by the $\varepsilon \to 0^+$ limit at $z = 0$.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal Real FourierTransform SchwartzMap Matrix

namespace Papers.arxiv_2001_06936

section SteinInterpolation

variable {n : ℕ}

private lemma hasLpBoundWith_rightConv_restrict_hBox
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) {μ : Measure (HeisenbergGroup n)} (hμ : μ ≤ muA A)
    {ε : ℝ} (hε : 0 < ε) {a₀ : ℝ} (ha₀ : 0 < a₀) {K : ℝ} (hK : 0 ≤ K)
    (hv2 : ∀ (u : SimpleFunc (HeisenbergGroup n) ℂ) (C : Set (HeisenbergGroup n)),
      IsCompact C → (∀ p, p ∉ C → u p = 0) → ∀ lam : ℝ, lam ≠ 0 →
        ∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)),
          ‖verticalFourier (rightConv μ u) lam x‖ₑ ^ (2 : ℝ) ≤
            ENNReal.ofReal ((K * |lam| ^ (-a₀)) ^ 2) *
              ∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)), ‖verticalFourier u lam x‖ₑ ^ (2 : ℝ))
    (M N : ℕ) {p q : ℝ≥0∞}
    (hp : p⁻¹ = ENNReal.ofReal (1 - a₀ / (a₀ + 1)) * (2 : ℝ≥0∞)⁻¹ +
      ENNReal.ofReal (a₀ / (a₀ + 1)) * (1 : ℝ≥0∞)⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - a₀ / (a₀ + 1)) * (2 : ℝ≥0∞)⁻¹)
    (u : SimpleFunc (HeisenbergGroup n) ℂ) :
    let B₀ := Real.sqrt (2 * Real.pi) *
      (Classical.choose (norm_homFactor_le_exp_strip (1 + a₀) (1 + a₀))) * K
    let B₁ := Classical.choose (norm_homFactor_le_exp_strip 1 1)
    let c₀ := Real.pi * (a₀ + 1)
    let θ := a₀ / (a₀ + 1)
    eLpNorm (mollifiedRightConv μ hε 0 (u.restrict (hBox n N))) q
        ((volume : Measure (HeisenbergGroup n)).restrict (hBox n M)) ≤
      ENNReal.ofReal ((B₀ * steinDampFactor θ c₀) ^ (1 - θ) *
        (B₁ * steinDampFactor (1 - θ) c₀) ^ θ) *
        eLpNorm (u.restrict (hBox n N)) p volume := by
  classical
  let μ₀ : Measure (HeisenbergGroup n) := volume.restrict (hBox n N)
  let ν₀ : Measure (HeisenbergGroup n) := volume.restrict (hBox n M)
  have : IsFiniteMeasure μ₀ := isFiniteMeasure_volume_hBox n N
  have : IsFiniteMeasure ν₀ := isFiniteMeasure_volume_hBox n M
  let θ : ℝ := a₀ / (a₀ + 1)
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos ha₀ (by linarith),
    (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hq' : q⁻¹ = ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (⊤ : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.inv_top, mul_zero, add_zero]; exact hq
  let B₀_raw := Classical.choose (norm_homFactor_le_exp_strip (1 + a₀) (1 + a₀))
  have hB₀_raw := Classical.choose_spec (norm_homFactor_le_exp_strip (1 + a₀) (1 + a₀))
  let B₁ := Classical.choose (norm_homFactor_le_exp_strip 1 1)
  have hB₁ := Classical.choose_spec (norm_homFactor_le_exp_strip 1 1)
  let B₀ : ℝ := Real.sqrt (2 * Real.pi) * B₀_raw * K
  let c₀ : ℝ := Real.pi * (a₀ + 1)
  have hB₀ : 0 ≤ B₀ := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hB₀_raw.1) hK
  let wfn : ℂ → ℂ := fun z ↦ -a₀ + (a₀ + 1) * z
  have hwfn_θ : wfn (θ : ℂ) = 0 := by
    dsimp [wfn, θ]; push_cast
    have hne : (a₀ : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : a₀ + 1 ≠ 0)
    field_simp [hne]; ring
  have hres_supp : ∀ (v : SimpleFunc (HeisenbergGroup n) ℂ) p,
      p ∉ hBox n N → v.restrict (hBox n N) p = 0 := fun v p hp_not ↦ by
    rw [SimpleFunc.restrict_apply _ (measurableSet_hBox n N), Set.indicator_of_notMem hp_not]
  let T : ℂ → SimpleFunc (HeisenbergGroup n) ℂ →ₗ[ℂ] (HeisenbergGroup n →ₘ[ν₀] ℂ) := fun z ↦
    { toFun := fun v ↦ AEEqFun.mk
        (mollifiedRightConv μ hε (wfn z) (v.restrict (hBox n N)))
        (measurable_mollifiedRightConv A hμ hε (wfn z)
          (v.restrict (hBox n N)).measurable).aestronglyMeasurable
      map_add' := fun v₁ v₂ ↦ by
        rw [AEEqFun.mk_add_mk]; exact AEEqFun.mk_eq_mk.mpr
          (ae_of_all ν₀ (mollifiedRightConv_restrict_add A hμ hε N (wfn z) v₁ v₂))
      map_smul' := fun c v ↦ by
        change AEEqFun.mk _ _ = c • AEEqFun.mk _ _; rw [AEEqFun.smul_mk]
        exact AEEqFun.mk_eq_mk.mpr
          (ae_of_all ν₀ (mollifiedRightConv_restrict_smul hε N (wfn z) c v)) }
  have hT_eval : ∀ z (v g : SimpleFunc (HeisenbergGroup n) ℂ), ∫ p, (T z v) p * g p ∂ν₀ =
      ∫ p in hBox n M, mollifiedRightConv μ hε (wfn z) (v.restrict (hBox n N)) p * g p := by
    intro z v g; refine integral_congr_ae ?_
    filter_upwards [AEEqFun.coeFn_mk
      (mollifiedRightConv μ hε (wfn z) (v.restrict (hBox n N)))
      (measurable_mollifiedRightConv A hμ hε (wfn z)
        (v.restrict (hBox n N)).measurable).aestronglyMeasurable] with p hp
    change (AEEqFun.mk _ _) p * g p = _; rw [hp]
  have hsrc_eq : ∀ (v : SimpleFunc (HeisenbergGroup n) ℂ) (r : ℝ≥0∞),
      eLpNorm (v.restrict (hBox n N)) r volume = eLpNorm (⇑v) r μ₀ := fun v r ↦ by
    rw [SimpleFunc.coe_restrict _ (measurableSet_hBox n N),
      eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_hBox n N).nullMeasurableSet]
  have hdst_le : ∀ (z w : ℂ) (v : SimpleFunc (HeisenbergGroup n) ℂ) (r : ℝ≥0∞), wfn z = w →
      eLpNorm (⇑(T z v)) r ν₀ ≤ eLpNorm (mollifiedRightConv μ hε w (v.restrict (hBox n N))) r
        volume := fun z w v r hzw ↦ by
    refine (le_of_eq (eLpNorm_congr_ae ?_)).trans (eLpNorm_mono_measure _ Measure.restrict_le_self)
    filter_upwards [AEEqFun.coeFn_mk (mollifiedRightConv μ hε (wfn z) (v.restrict (hBox n N)))
      (measurable_mollifiedRightConv A hμ hε (wfn z)
        (v.restrict (hBox n N)).measurable).aestronglyMeasurable] with p hp
    change (AEEqFun.mk _ _) p = _; rw [hp, hzw]
  have h_interp := steinInterpolation_eLpNorm_le (μ := μ₀) (ν := ν₀)
    (T := T) (p₀ := 2) (p₁ := 1) (p := p) (q₀ := 2) (q₁ := ⊤) (q := q)
    (c₀ := c₀) (c₁ := c₀)
    two_ne_zero one_ne_zero (by norm_num) le_top hθ hp hq' hB₀ hB₁.1
    (fun v g _ _ _ _ ↦ by simpa only [hT_eval] using
      (mollifiedRightConv_strip_data A hμ hε ha₀ M N v g).1)
    (fun v g _ _ _ _ ↦ by simpa only [hT_eval] using
      (mollifiedRightConv_strip_data A hμ hε ha₀ M N v g).2.1)
    (fun v g _ _ _ _ ↦ by simpa only [hT_eval] using
      (mollifiedRightConv_strip_data A hμ hε ha₀ M N v g).2.2)
    (fun t v ↦ ?_) (fun t v ↦ ?_) (fun v _ _ ↦ ?_) u (u.memLp_of_isFiniteMeasure p μ₀)
  · have hT_lhs : eLpNorm (⇑(T (θ : ℂ) u)) q ν₀ =
        eLpNorm (mollifiedRightConv μ hε 0 (u.restrict (hBox n N))) q ν₀ := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [AEEqFun.coeFn_mk (mollifiedRightConv μ hε (wfn θ) (u.restrict (hBox n N)))
        (measurable_mollifiedRightConv A hμ hε (wfn θ)
          (u.restrict (hBox n N)).measurable).aestronglyMeasurable] with p hp
      change (AEEqFun.mk _ _) p = _; rw [hp, hwfn_θ]
    rwa [hT_lhs, ← hsrc_eq u p] at h_interp
  · have hbd := eLpNorm_mollifiedRightConv_two_le A hμ hε ha₀ ((a₀ + 1) * t) hK
      (v.restrict (hBox n N)).measurable (NNReal.coe_nonneg _) (simpleFunc_norm_le_sup _)
      (hres_supp v) (hv2 (v.restrict (hBox n N)) (hBox n N) (isCompact_hBox n N) (hres_supp v))
    have hnorm := hB₀_raw.2 (1 + a₀ - Complex.I * (((a₀ + 1) * t : ℝ) : ℂ)) (by simp) (by simp)
    rw [show |(1 + a₀ - Complex.I * (((a₀ + 1) * t : ℝ) : ℂ)).im| = (a₀ + 1) * |t| by
      simp [abs_mul, abs_of_pos (by linarith : 0 < a₀ + 1)]] at hnorm
    change ‖homFactor (1 + a₀ - Complex.I * ↑((a₀ + 1) * t))‖ ≤
      B₀_raw * Real.exp (Real.pi * ((a₀ + 1) * |t|)) at hnorm
    have hfac : Real.sqrt (2 * Real.pi) *
        ‖homFactor (1 + a₀ - Complex.I * (((a₀ + 1) * t : ℝ) : ℂ))‖ * K ≤
        B₀ * Real.exp (c₀ * |t|) := by
      calc Real.sqrt (2 * Real.pi) *
            ‖homFactor (1 + a₀ - Complex.I * (((a₀ + 1) * t : ℝ) : ℂ))‖ * K
          ≤ Real.sqrt (2 * Real.pi) * (B₀_raw * Real.exp (Real.pi * ((a₀ + 1) * |t|))) * K := by
            gcongr
        _ = B₀ * Real.exp (c₀ * |t|) := by dsimp [B₀, c₀]; rw [← mul_assoc Real.pi]; ring
    rw [hsrc_eq v 2] at hbd
    exact (hdst_le _ _ v 2 (by dsimp [wfn]; push_cast; ring)).trans
      (hbd.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hfac) zero_le))
  · have hbd := eLpNorm_mollifiedRightConv_top_le A hμ hε ((a₀ + 1) * t)
      (v.restrict (hBox n N)).measurable (NNReal.coe_nonneg _) (simpleFunc_norm_le_sup _)
      (hres_supp v)
    have hnorm := hB₁.2 (1 + Complex.I * (((a₀ + 1) * t : ℝ) : ℂ)) (by simp) (by simp)
    rw [show |(1 + Complex.I * (((a₀ + 1) * t : ℝ) : ℂ)).im| = (a₀ + 1) * |t| by
      simp [abs_mul, abs_of_pos (by linarith : 0 < a₀ + 1)]] at hnorm
    rw [hsrc_eq v 1] at hbd
    exact (hdst_le _ _ v ⊤ (by dsimp [wfn]; push_cast; ring)).trans (hbd.trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by
        change ‖homFactor (1 + Complex.I * ↑((a₀ + 1) * t))‖ ≤ B₁ * Real.exp (c₀ * |t|)
        simpa [c₀, mul_assoc] using hnorm)) zero_le))
  · have : SigmaFinite μ := sigmaFinite_of_le_muA A hμ
    obtain ⟨_, Brc, _, _, _, hrc_bnd, _, _⟩ := rightConv_vertical_support_and_bound A hμ
      (v.restrict (hBox n N)).measurable (NNReal.coe_nonneg _) (simpleFunc_norm_le_sup _)
      (hres_supp v) M
    refine MemLp.of_bound (AEEqFun.aestronglyMeasurable _) Brc ?_
    filter_upwards [AEEqFun.coeFn_mk
      (mollifiedRightConv μ hε (wfn (θ : ℂ)) (v.restrict (hBox n N)))
      (measurable_mollifiedRightConv A hμ hε (wfn (θ : ℂ))
        (v.restrict (hBox n N)).measurable).aestronglyMeasurable,
      ae_restrict_mem (measurableSet_hBox n M)] with p hp hpm
    change ‖(AEEqFun.mk _ _) p‖ ≤ Brc; rw [hp, hwfn_θ, mollifiedRightConv_def]
    have hgauss_int : Integrable (fun s : ℝ ↦ gaussSchwartz hε (p.t - s)) volume := by
      simpa [sub_eq_add_neg, neg_add_eq_sub] using (gaussSchwartz hε).integrable.comp_sub_left p.t
    have hint_p := (hgauss_int.norm.const_mul Brc).mono'
      (measurable_rc_mul_homKer (μ := μ) hε 0
        (v.restrict (hBox n N)).measurable p).aestronglyMeasurable
      (ae_of_all volume fun s ↦ by
        rw [homKer_zero, norm_mul]
        exact mul_le_mul_of_nonneg_right (hrc_bnd p.x (mem_hBox_iff.mp hpm).1 s) (norm_nonneg _))
    calc ‖∫ s : ℝ, rightConv μ (v.restrict (hBox n N)) ⟨p.x, s⟩ * homKer hε 0 (p.t - s)‖
        ≤ ∫ s : ℝ, ‖rightConv μ (v.restrict (hBox n N)) ⟨p.x, s⟩ * homKer hε 0 (p.t - s)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ s : ℝ, Brc * ‖gaussSchwartz hε (p.t - s)‖ :=
          integral_mono hint_p.norm (hgauss_int.norm.const_mul Brc) fun s ↦ by
            rw [homKer_zero, norm_mul]
            exact mul_le_mul_of_nonneg_right (hrc_bnd p.x (mem_hBox_iff.mp hpm).1 s) (norm_nonneg _)
      _ = Brc := by rw [integral_const_mul, integral_sub_left_eq_self
          (fun s ↦ ‖gaussSchwartz hε s‖) volume p.t, integral_norm_gaussSchwartz, mul_one]

private lemma tendsto_mollifiedRightConv_zero_restrict_hBox
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) {μ : Measure (HeisenbergGroup n)} (hμ : μ ≤ muA A)
    (M N : ℕ) {f : HeisenbergGroup n → ℂ} (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B)
    (hf_bnd : ∀ p, ‖f p‖ ≤ B) (hf_supp : ∀ p, p ∉ hBox n N → f p = 0) :
    Tendsto (fun k : ℕ ↦
        eLpNorm (mollifiedRightConv μ (inv_pos.mpr (Nat.cast_add_one_pos k)) 0 f -
          rightConv μ f) 1 ((volume : Measure (HeisenbergGroup n)).restrict (hBox n M)))
        atTop (𝓝 0) := by
  have : SigmaFinite μ := sigmaFinite_of_le_muA A hμ
  let ν₀ : Measure (HeisenbergGroup n) := volume.restrict (hBox n M)
  have : IsFiniteMeasure ν₀ := isFiniteMeasure_volume_hBox n M
  obtain ⟨R, Brc, hR, hBrc, hrc_van, hrc_bnd, hrc_x_int_all, _⟩ :=
    rightConv_vertical_support_and_bound A hμ hf hB hf_bnd hf_supp M
  let Kx : Set (EuclideanSpace ℝ (Fin (2 * n))) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) M
  let μx : Measure (EuclideanSpace ℝ (Fin (2 * n))) := volume.restrict Kx
  have : IsFiniteMeasure μx :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  let δ : ℕ → EuclideanSpace ℝ (Fin (2 * n)) → ℝ → ℝ := fun k x y ↦
    ∫ t : ℝ, ‖rightConv μ f ⟨x, t - ((k : ℝ) + 1)⁻¹ * y⟩ - rightConv μ f ⟨x, t⟩‖
  have hδ_bnd : ∀ k x y, 0 ≤ δ k x y ∧ δ k x y ≤ 2 * ∫ t : ℝ, ‖rightConv μ f ⟨x, t⟩‖ :=
    fun k x y ↦ ⟨integral_nonneg fun _ ↦ norm_nonneg _, by
      have hx := hrc_x_int_all x; have htr := hx.comp_sub_right (((k : ℝ) + 1)⁻¹ * y)
      calc δ k x y ≤ ∫ t : ℝ, (‖rightConv μ f ⟨x, t - ((k : ℝ) + 1)⁻¹ * y⟩‖ +
            ‖rightConv μ f ⟨x, t⟩‖) :=
          integral_mono (htr.sub hx).norm (htr.norm.add hx.norm) fun t ↦ norm_sub_le _ _
        _ = 2 * ∫ t : ℝ, ‖rightConv μ f ⟨x, t⟩‖ := by
          rw [integral_add htr.norm hx.norm,
            integral_sub_right_eq_self (fun t ↦ ‖rightConv μ f ⟨x, t⟩‖) _]; ring⟩
  have hδ_Kx : ∀ k y, ∀ x ∈ Kx, δ k x y ≤ 2 * (2 * R * Brc) := fun k y x hx ↦ by
    have hx' : ‖x‖ ≤ M := by simpa [Kx, Metric.mem_closedBall, dist_zero_right] using hx
    have hix : ∫ t : ℝ, ‖rightConv μ f ⟨x, t⟩‖ ≤ 2 * R * Brc :=
      calc ∫ t : ℝ, ‖rightConv μ f ⟨x, t⟩‖
          = ∫ t in Set.Icc (-R) R, ‖rightConv μ f ⟨x, t⟩‖ :=
            (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
              rw [hrc_van x hx' t (not_le.mp fun h ↦ ht (abs_le.mp h)), norm_zero]).symm
        _ ≤ ∫ _ in Set.Icc (-R) R, Brc := setIntegral_mono_on (hrc_x_int_all x).norm.integrableOn
            (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc
            fun t _ ↦ hrc_bnd x hx' t
        _ = 2 * R * Brc := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith)]; ring
    exact (hδ_bnd k x y).2.trans (mul_le_mul_of_nonneg_left hix zero_le_two)
  have hδ_meas_x : ∀ k y, AEStronglyMeasurable (fun x ↦ δ k x y) μx := fun k y ↦ by
    have hrc_m : Measurable (rightConv μ f) := measurable_rightConv (μ := μ) hf
    exact ((((hrc_m.comp (HeisenbergGroup.continuous_mk.measurable.comp
      (measurable_fst.prodMk (measurable_snd.sub measurable_const)))).sub
      (hrc_m.comp (HeisenbergGroup.continuous_mk.measurable.comp
        (measurable_fst.prodMk measurable_snd)))).norm).stronglyMeasurable.integral_prod_right
      (ν := (volume : Measure ℝ))).aestronglyMeasurable.mono_measure Measure.restrict_le_self
  let Φ : ℕ → ℝ → ℝ := fun k y ↦ (∫ x in Kx, δ k x y) * ‖gaussSchwartz one_pos y‖
  let volM : ℝ := ((volume : Measure (EuclideanSpace ℝ (Fin (2 * n)))) Kx).toReal
  have hΦ_meas : ∀ k, AEStronglyMeasurable (Φ k) volume := fun k ↦
    ((continuous_of_dominated (fun y ↦ hδ_meas_x k y)
      (fun y ↦ ae_restrict_of_forall_mem measurableSet_closedBall fun x hx ↦ by
        rw [Real.norm_of_nonneg (hδ_bnd k x y).1]; exact hδ_Kx k y x hx)
      (integrable_const _) (ae_restrict_of_forall_mem measurableSet_closedBall fun x _ ↦ by
        simpa only [Function.comp_def, sub_zero, δ] using
          ((hrc_x_int_all x).continuous_integral_norm_translate_sub 0).comp
            (continuous_const_mul _))).mul (gaussSchwartz one_pos).continuous.norm
      ).aestronglyMeasurable
  have hΦ_bnd : ∀ k y, ‖Φ k y‖ ≤ (2 * (2 * R * Brc) * volM) * ‖gaussSchwartz one_pos y‖ :=
    fun k y ↦ by
      have hδ_int : Integrable (fun x ↦ δ k x y) μx := Integrable.of_bound (hδ_meas_x k y)
        (2 * (2 * R * Brc)) (ae_restrict_of_forall_mem measurableSet_closedBall fun x hx ↦ by
          rw [Real.norm_of_nonneg (hδ_bnd k x y).1]; exact hδ_Kx k y x hx)
      rw [Real.norm_of_nonneg (mul_nonneg (setIntegral_nonneg measurableSet_closedBall fun x _ ↦
        (hδ_bnd k x y).1) (norm_nonneg _))]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ∫ x in Kx, δ k x y
          ≤ ∫ _ in Kx, 2 * (2 * R * Brc) := integral_mono_ae hδ_int (integrable_const _)
            (ae_restrict_of_forall_mem measurableSet_closedBall fun x hx ↦ hδ_Kx k y x hx)
        _ = 2 * (2 * R * Brc) * volM := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
  have hΦ_int_lim : Tendsto (fun k : ℕ ↦ ∫ y : ℝ, Φ k y) atTop (𝓝 0) := by
    have hlim := tendsto_integral_of_dominated_convergence
      (fun y ↦ (2 * (2 * R * Brc) * volM) * ‖gaussSchwartz one_pos y‖) hΦ_meas
      ((gaussSchwartz one_pos).integrable.norm.const_mul _)
      (fun k ↦ ae_of_all _ (hΦ_bnd k)) (ae_of_all _ fun y ↦ by
        have hδ_lim : ∀ x, Tendsto (fun k : ℕ ↦ δ k x y) atTop (𝓝 0) := fun x ↦ by
          have h_to0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * y) atTop (𝓝 (0 : ℝ)) := by
            simpa only [zero_mul] using (tendsto_one_div_add_atTop_nhds_zero_nat.congr
              (fun k ↦ by simp [one_div])).mul_const y
          simpa only [δ, sub_zero] using
            (hrc_x_int_all x).tendsto_integral_norm_translate_sub h_to0
        simpa only [Φ, integral_zero, zero_mul] using (tendsto_integral_of_dominated_convergence
          (fun _ ↦ 2 * (2 * R * Brc)) (fun k ↦ hδ_meas_x k y) (integrable_const _)
          (fun k ↦ ae_restrict_of_forall_mem measurableSet_closedBall fun x hx ↦ by
            rw [Real.norm_of_nonneg (hδ_bnd k x y).1]; exact hδ_Kx k y x hx)
          (ae_of_all _ hδ_lim)).mul_const ‖gaussSchwartz one_pos y‖)
    rwa [integral_zero] at hlim
  have hgauss_one : ∫ y : ℝ, gaussSchwartz one_pos y = 1 := integral_gaussSchwartz one_pos
  have hbox_le : ∀ k : ℕ, eLpNorm (mollifiedRightConv μ (inv_pos.mpr (Nat.cast_add_one_pos k)) 0 f
      - rightConv μ f) 1 ν₀ ≤ ENNReal.ofReal (∫ y : ℝ, Φ k y) := fun k ↦ by
    let ε : ℝ := ((k : ℝ) + 1)⁻¹
    have hε : 0 < ε := inv_pos.mpr (Nat.cast_add_one_pos k)
    have hgauss_scale : ∀ y : ℝ, ε * gaussSchwartz hε (ε * y) = gaussSchwartz one_pos y := by
      intro y; simp only [gaussSchwartz_apply]
      have hsq : Real.sqrt (2 * Real.pi * ε ^ 2) = ε * Real.sqrt (2 * Real.pi * 1 ^ 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hε.le, mul_comm, one_pow, mul_one]
      have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
      rw [hsq]; push_cast
      rw [show -(2 * (ε : ℂ) ^ 2)⁻¹ * ((ε : ℂ) * y) ^ 2 = -(2 * (1 : ℂ) ^ 2)⁻¹ * (y : ℂ) ^ 2 by
        field_simp [hεc]]; field_simp [hεc]
    let H : (EuclideanSpace ℝ (Fin (2 * n)) × ℝ) → ℝ → ℝ := fun z y ↦
      ‖rightConv μ f ⟨z.1, z.2 - ε * y⟩ - rightConv μ f ⟨z.1, z.2⟩‖ * ‖gaussSchwartz one_pos y‖
    have hH_meas : Measurable (Function.uncurry H) := by
      have hrc_m : Measurable (rightConv μ f) := measurable_rightConv (μ := μ) hf
      exact ((hrc_m.comp (HeisenbergGroup.continuous_mk.measurable.comp
        ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).sub
          (measurable_const.mul measurable_snd))))).sub
        (hrc_m.comp (HeisenbergGroup.continuous_mk.measurable.comp measurable_fst))).norm.mul
        ((gaussSchwartz one_pos).continuous.measurable.comp measurable_snd).norm
    have hpt_enorm : ∀ p ∈ hBox n M, ‖mollifiedRightConv μ hε 0 f p - rightConv μ f p‖ₑ ≤
        ∫⁻ y : ℝ, ‖H (p.x, p.t) y‖ₑ := fun p hp ↦ by
      have hsub_int : ∫ y : ℝ, rightConv μ f ⟨p.x, p.t - ε * y⟩ * gaussSchwartz one_pos y =
          mollifiedRightConv μ hε 0 f p := by
        have hm1 : ∫ y : ℝ, rightConv μ f ⟨p.x, p.t - ε * y⟩ * gaussSchwartz one_pos y =
            ∫ u : ℝ, rightConv μ f ⟨p.x, p.t - u⟩ * gaussSchwartz hε u := by
          have hcomp := Measure.integral_comp_mul_left
            (fun u : ℝ ↦ rightConv μ f ⟨p.x, p.t - u⟩ * (ε * gaussSchwartz hε u)) ε
          rw [show (fun y ↦ rightConv μ f ⟨p.x, p.t - ε * y⟩ * gaussSchwartz one_pos y) =
              fun y ↦ rightConv μ f ⟨p.x, p.t - ε * y⟩ * (ε * gaussSchwartz hε (ε * y)) from
            funext fun y ↦ by rw [hgauss_scale y], hcomp, abs_inv, abs_of_pos hε,
            Complex.real_smul, ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
          have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
          dsimp only; push_cast; field_simp [hεc]
        rw [hm1, mollifiedRightConv_def, ← integral_sub_left_eq_self
          (fun s ↦ rightConv μ f ⟨p.x, s⟩ * homKer hε 0 (p.t - s)) volume p.t]
        exact integral_congr_ae (ae_of_all _ fun u ↦ by
          dsimp only; rw [homKer_zero, sub_sub_cancel])
      have hint1 : Integrable (fun y ↦
          rightConv μ f ⟨p.x, p.t - ε * y⟩ * gaussSchwartz one_pos y) :=
        ((gaussSchwartz one_pos).integrable.norm.const_mul Brc).mono'
          (((measurable_rightConv hf).comp (HeisenbergGroup.continuous_mk.measurable.comp
            (measurable_const.prodMk (measurable_const.sub (measurable_const.mul measurable_id))))
            ).mul (gaussSchwartz one_pos).continuous.measurable).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hrc_bnd p.x (mem_hBox_iff.mp hp).1 _)
              (norm_nonneg _))
      have hdiff_eq : mollifiedRightConv μ hε 0 f p - rightConv μ f p =
          ∫ y : ℝ, (rightConv μ f ⟨p.x, p.t - ε * y⟩ - rightConv μ f p) *
            gaussSchwartz one_pos y := by
        calc mollifiedRightConv μ hε 0 f p - rightConv μ f p
            = (∫ y : ℝ, rightConv μ f ⟨p.x, p.t - ε * y⟩ * gaussSchwartz one_pos y) -
                (∫ y : ℝ, rightConv μ f p * gaussSchwartz one_pos y) := by
              rw [hsub_int, integral_const_mul, hgauss_one, mul_one]
          _ = ∫ y : ℝ, (rightConv μ f ⟨p.x, p.t - ε * y⟩ * gaussSchwartz one_pos y -
                rightConv μ f p * gaussSchwartz one_pos y) :=
              (integral_sub hint1 ((gaussSchwartz one_pos).integrable.const_mul _)).symm
          _ = _ := integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [sub_mul])
      calc ‖mollifiedRightConv μ hε 0 f p - rightConv μ f p‖ₑ
          ≤ ∫⁻ y : ℝ, ‖(rightConv μ f ⟨p.x, p.t - ε * y⟩ - rightConv μ f p) *
              gaussSchwartz one_pos y‖ₑ := by
            rw [hdiff_eq]; exact eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ y : ℝ, ‖H (p.x, p.t) y‖ₑ := lintegral_congr fun y ↦ by
            dsimp only [H]; rw [← ofReal_norm, norm_mul,
              Real.eNorm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    have h1 : eLpNorm (mollifiedRightConv μ hε 0 f - rightConv μ f) 1 ν₀ ≤
        ∫⁻ p in hBox n M, ∫⁻ y : ℝ, ‖H (p.x, p.t) y‖ₑ := by
      rw [eLpNorm_one_eq_lintegral_eNorm (((measurable_mollifiedRightConv A hμ _ 0 hf).sub
        (measurable_rightConv hf)).aestronglyMeasurable.mono_measure Measure.restrict_le_self)]
      exact setLIntegral_mono' (measurableSet_hBox n M) hpt_enorm
    have h2 : ∫⁻ p in hBox n M, (∫⁻ y : ℝ, ‖H (p.x, p.t) y‖ₑ) ≤
        ∫⁻ z : EuclideanSpace ℝ (Fin (2 * n)) × ℝ, (∫⁻ y : ℝ, ‖H z y‖ₑ) ∂(μx.prod volume) := by
      have heq_set : hBox n M = HeisenbergGroup.measurableEquivProd ⁻¹'
          (Kx ×ˢ Set.Icc (-(M : ℝ)) M) := by
        ext p; simp only [mem_hBox_iff, Set.mem_preimage, HeisenbergGroup.measurableEquivProd_apply,
          Set.mem_prod, Kx, Metric.mem_closedBall, dist_zero_right, Set.mem_Icc]
        exact and_congr_right fun _ ↦ abs_le
      have h_mp := (HeisenbergGroup.measurableEquivProd_measurePreserving (n := n)
        ).restrict_preimage_emb HeisenbergGroup.measurableEquivProd.measurableEmbedding
        (Kx ×ˢ Set.Icc (-(M : ℝ)) M)
      have h_lhs : (∫⁻ p in hBox n M, (∫⁻ y : ℝ, ‖H (p.x, p.t) y‖ₑ)) =
          ∫⁻ z in Kx ×ˢ Set.Icc (-(M : ℝ)) M, (∫⁻ y : ℝ, ‖H z y‖ₑ) := by
        rw [show (∫⁻ p in hBox n M, ∫⁻ y : ℝ, ‖H (p.x, p.t) y‖ₑ) = ∫⁻ p,
            (fun z : EuclideanSpace ℝ (Fin (2 * n)) × ℝ ↦ ∫⁻ y : ℝ, ‖H z y‖ₑ)
              (HeisenbergGroup.measurableEquivProd p) ∂(volume.restrict (hBox n M)) by
            simp_rw [HeisenbergGroup.measurableEquivProd_apply], heq_set]
        exact h_mp.lintegral_comp_emb HeisenbergGroup.measurableEquivProd.measurableEmbedding
          (fun z : EuclideanSpace ℝ (Fin (2 * n)) × ℝ ↦ ∫⁻ y : ℝ, ‖H z y‖ₑ)
      have h_le_prod : (volume : Measure (EuclideanSpace ℝ (Fin (2 * n)) × ℝ)).restrict
            (Kx ×ˢ Set.Icc (-(M : ℝ)) M) ≤ μx.prod volume := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact Measure.prod_mono le_rfl Measure.restrict_le_self
      rw [h_lhs]; exact lintegral_mono' h_le_prod le_rfl
    have h3 : (∫⁻ z : EuclideanSpace ℝ (Fin (2 * n)) × ℝ,
          (∫⁻ y : ℝ, ‖H z y‖ₑ) ∂(μx.prod volume)) = ENNReal.ofReal (∫ y : ℝ, Φ k y) := by
      rw [lintegral_lintegral_swap hH_meas.eNorm.aemeasurable]
      have heq_y : ∀ y : ℝ, (∫⁻ z : EuclideanSpace ℝ (Fin (2 * n)) × ℝ,
            ‖H z y‖ₑ ∂(μx.prod volume)) = ENNReal.ofReal (Φ k y) := fun y ↦ by
        rw [lintegral_prod (fun w ↦ ‖H w y‖ₑ)
          ((hH_meas.comp (measurable_id.prodMk measurable_const)).eNorm.aemeasurable)]
        have heq_x : ∀ x : EuclideanSpace ℝ (Fin (2 * n)), (∫⁻ t : ℝ, ‖H (x, t) y‖ₑ) =
              ENNReal.ofReal (δ k x y * ‖gaussSchwartz one_pos y‖) := fun x ↦ by
          have h_t_int : Integrable (fun t : ℝ ↦ H (x, t) y) :=
            (((hrc_x_int_all x).comp_sub_right (ε * y)).sub (hrc_x_int_all x)).norm.mul_const _
          rw [show (∫⁻ t : ℝ, ‖H (x, t) y‖ₑ) = ∫⁻ t : ℝ, ENNReal.ofReal (H (x, t) y) from
            lintegral_congr fun t ↦ Real.eNorm_of_nonneg (mul_nonneg (norm_nonneg _)
              (norm_nonneg _)), ← ofReal_integral_eq_lintegral_ofReal h_t_int
            (ae_of_all _ fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
            show (∫ t : ℝ, H (x, t) y) = δ k x y * ‖gaussSchwartz one_pos y‖ from
              integral_mul_const _ _]
        have h_x_int : Integrable (fun x : EuclideanSpace ℝ (Fin (2 * n)) ↦
            δ k x y * ‖gaussSchwartz one_pos y‖) μx :=
          Integrable.of_bound ((hδ_meas_x k y).mul_const _)
            (2 * (2 * R * Brc) * ‖gaussSchwartz one_pos y‖)
            (ae_restrict_of_forall_mem measurableSet_closedBall fun x hx ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (hδ_bnd k x y).1 (norm_nonneg _))]
              exact mul_le_mul_of_nonneg_right (hδ_Kx k y x hx) (norm_nonneg _))
        simp_rw [heq_x]
        rw [← ofReal_integral_eq_lintegral_ofReal h_x_int
          (ae_of_all _ fun _ ↦ mul_nonneg (hδ_bnd k _ y).1 (norm_nonneg _)), integral_mul_const]
      have hΦ_int : Integrable (Φ k) volume :=
        ((gaussSchwartz one_pos).integrable.norm.const_mul (2 * (2 * R * Brc) * volM)).mono'
          (hΦ_meas k) (ae_of_all _ (hΦ_bnd k))
      simp_rw [heq_y]
      rw [← ofReal_integral_eq_lintegral_ofReal hΦ_int (ae_of_all _ fun y ↦ mul_nonneg
        (setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ (hδ_bnd k _ y).1) (norm_nonneg _))]
    exact h1.trans (h2.trans_eq h3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hbox_le
  rw [← ENNReal.ofReal_zero]; exact ENNReal.tendsto_ofReal hΦ_int_lim

private lemma eLpNorm_rightConv_le_of_verticalL2
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) {μ : Measure (HeisenbergGroup n)} (hμ : μ ≤ muA A)
    {a₀ : ℝ} (ha₀ : 0 < a₀) {K : ℝ} (hK : 0 ≤ K)
    (hv2 : ∀ (u : SimpleFunc (HeisenbergGroup n) ℂ) (C : Set (HeisenbergGroup n)),
      IsCompact C → (∀ p, p ∉ C → u p = 0) → ∀ lam : ℝ, lam ≠ 0 →
        ∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)),
          ‖verticalFourier (rightConv μ u) lam x‖ₑ ^ (2 : ℝ) ≤
            ENNReal.ofReal ((K * |lam| ^ (-a₀)) ^ 2) *
              ∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)), ‖verticalFourier u lam x‖ₑ ^ (2 : ℝ))
    {p q : ℝ≥0∞}
    (hp : p⁻¹ = ENNReal.ofReal (1 - a₀ / (a₀ + 1)) * (2 : ℝ≥0∞)⁻¹ +
      ENNReal.ofReal (a₀ / (a₀ + 1)) * (1 : ℝ≥0∞)⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - a₀ / (a₀ + 1)) * (2 : ℝ≥0∞)⁻¹)
    (s : SimpleFunc (HeisenbergGroup n) ℝ≥0) {C : Set (HeisenbergGroup n)} (hC : IsCompact C)
    (hsupp : ∀ x, x ∉ C → s x = 0) :
    let B₀ := Real.sqrt (2 * Real.pi) *
      (Classical.choose (norm_homFactor_le_exp_strip (1 + a₀) (1 + a₀))) * K
    let B₁ := Classical.choose (norm_homFactor_le_exp_strip 1 1)
    let c₀ := Real.pi * (a₀ + 1)
    let θ := a₀ / (a₀ + 1)
    eLpNorm (rightConv μ (fun x ↦ (s x : ℂ))) q volume ≤
      ENNReal.ofReal ((B₀ * steinDampFactor θ c₀) ^ (1 - θ) *
        (B₁ * steinDampFactor (1 - θ) c₀) ^ θ) *
        eLpNorm (fun x ↦ (s x : ℂ)) p volume := by
  have : SigmaFinite μ := sigmaFinite_of_le_muA A hμ
  obtain ⟨Rx, hRx⟩ := (hC.image HeisenbergGroup.continuous_x).isBounded.subset_closedBall 0
  obtain ⟨Rt, hRt⟩ := (hC.image HeisenbergGroup.continuous_t).isBounded.subset_closedBall 0
  obtain ⟨N, hN⟩ := exists_nat_ge (max Rx Rt)
  have hC_sub : C ⊆ hBox n N := fun x hx ↦ by
    have h1 : ‖x.x‖ ≤ Rx := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hRx ⟨x, hx, rfl⟩
    have h2 : |x.t| ≤ Rt := by
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hRt ⟨x, hx, rfl⟩
    exact mem_hBox_iff.mpr
      ⟨h1.trans ((le_max_left _ _).trans hN), h2.trans ((le_max_right _ _).trans hN)⟩
  let uC : SimpleFunc (HeisenbergGroup n) ℂ := s.map (fun r : ℝ≥0 ↦ (r : ℂ))
  have huC_eq : (uC.restrict (hBox n N) : HeisenbergGroup n → ℂ) = fun x ↦ (s x : ℂ) := by
    ext x; rw [SimpleFunc.coe_restrict _ (measurableSet_hBox n N)]
    by_cases hx : x ∈ hBox n N
    · simp [uC, Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hsupp x (fun h ↦ hx (hC_sub h))]
  have huC_meas : Measurable (fun x : HeisenbergGroup n ↦ (s x : ℂ)) :=
    (NNReal.continuous_coe.measurable.comp s.measurable).complex_ofReal
  have hrc_meas : Measurable (rightConv μ (fun x ↦ (s x : ℂ))) := measurable_rightConv huC_meas
  let B : ℝ := (s.range.sup fun c : ℝ≥0 ↦ c : ℝ≥0)
  have hs_bnd : ∀ x, ‖(s x : ℂ)‖ ≤ B := fun x ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast Finset.le_sup (f := fun c : ℝ≥0 ↦ c) (s.mem_range_self x)
  have hbox_res : ∀ M : ℕ,
      eLpNorm (rightConv μ (fun x ↦ (s x : ℂ))) q
          ((volume : Measure (HeisenbergGroup n)).restrict (hBox n M)) ≤
        ENNReal.ofReal
            ((Real.sqrt (2 * Real.pi) *
              Classical.choose (norm_homFactor_le_exp_strip (1 + a₀) (1 + a₀)) * K *
              steinDampFactor (a₀ / (a₀ + 1)) (Real.pi * (a₀ + 1))) ^
                (1 - a₀ / (a₀ + 1)) *
            (Classical.choose (norm_homFactor_le_exp_strip 1 1) *
              steinDampFactor (1 - a₀ / (a₀ + 1)) (Real.pi * (a₀ + 1))) ^
                (a₀ / (a₀ + 1))) *
          eLpNorm (fun x ↦ (s x : ℂ)) p volume := by
    intro M
    let ν₀ : Measure (HeisenbergGroup n) := volume.restrict (hBox n M)
    let Cconst := ENNReal.ofReal
      ((Real.sqrt (2 * Real.pi) *
        Classical.choose (norm_homFactor_le_exp_strip (1 + a₀) (1 + a₀)) * K *
        steinDampFactor (a₀ / (a₀ + 1)) (Real.pi * (a₀ + 1))) ^ (1 - a₀ / (a₀ + 1)) *
      (Classical.choose (norm_homFactor_le_exp_strip 1 1) *
        steinDampFactor (1 - a₀ / (a₀ + 1)) (Real.pi * (a₀ + 1))) ^ (a₀ / (a₀ + 1)))
    let Tm : ℕ → HeisenbergGroup n → ℂ := fun k ↦
      mollifiedRightConv μ (inv_pos.mpr (Nat.cast_add_one_pos k)) 0 (fun x ↦ (s x : ℂ))
    have hTm_le : ∀ k : ℕ, eLpNorm (Tm k) q ν₀ ≤ Cconst * eLpNorm (fun x ↦ (s x : ℂ)) p volume :=
      fun k ↦ by
      simpa only [huC_eq] using hasLpBoundWith_rightConv_restrict_hBox A hμ
        (inv_pos.mpr (Nat.cast_add_one_pos k)) ha₀ hK hv2 M N hp hq uC
    have hmeas_in := tendstoInMeasure_of_tendsto_eLpNorm (μ := ν₀) one_ne_zero
      (tendsto_mollifiedRightConv_zero_restrict_hBox A hμ M N huC_meas (NNReal.coe_nonneg _)
        hs_bnd (fun x hx ↦ by simp [hsupp x (fun hc ↦ hx (hC_sub hc))]))
    obtain ⟨ns, _, hns_ae⟩ := hmeas_in.exists_seq_tendsto_ae
    have hq0 : q ≠ 0 := by
      intro hq_zero; rw [hq_zero, ENNReal.inv_zero] at hq
      exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)) hq.symm
    rcases eq_or_ne q ⊤ with rfl | hqtop
    · rw [eLpNorm_exponent_top
        (hrc_meas.aestronglyMeasurable.mono_measure Measure.restrict_le_self)]
      refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
      have h_all : ∀ᵐ x ∂ν₀, ∀ i : ℕ,
          ‖Tm (ns i) x‖ₑ ≤ Cconst * eLpNorm (fun x ↦ (s x : ℂ)) p volume := by
        rw [ae_all_iff]; intro i
        filter_upwards [ae_le_eLpNormEssSup (f := Tm (ns i)) (μ := ν₀)] with x hx
        have h_top := hTm_le (ns i)
        rw [eLpNorm_exponent_top
          ((measurable_mollifiedRightConv A hμ _ 0 huC_meas).aestronglyMeasurable.mono_measure
            Measure.restrict_le_self)] at h_top
        exact hx.trans h_top
      filter_upwards [hns_ae, h_all] with x hlim hx
      exact le_of_tendsto hlim.eNorm (Eventually.of_forall hx)
    · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
      rw [eLpNorm_eq_eLpNorm' hq0 hqtop (hrc_meas.aestronglyMeasurable.mono_measure
          Measure.restrict_le_self), eLpNorm'_eq_lintegral_eNorm]
      have hfatou : ∫⁻ x, ‖rightConv μ (fun x ↦ (s x : ℂ)) x‖ₑ ^ q.toReal ∂ν₀ ≤
          liminf (fun i : ℕ ↦ ∫⁻ x, ‖Tm (ns i) x‖ₑ ^ q.toReal ∂ν₀) atTop := by
        rw [show (∫⁻ x, ‖rightConv μ (fun x ↦ (s x : ℂ)) x‖ₑ ^ q.toReal ∂ν₀) =
            ∫⁻ x, liminf (fun i : ℕ ↦ ‖Tm (ns i) x‖ₑ ^ q.toReal) atTop ∂ν₀ from
          lintegral_congr_ae (hns_ae.mono fun _ hlim ↦
            ((ENNReal.continuous_rpow_const.tendsto _).comp hlim.eNorm).liminf_eq.symm)]
        exact lintegral_liminf_le' fun i ↦
          ((measurable_mollifiedRightConv A hμ _ 0 huC_meas).eNorm.pow_const q.toReal).aemeasurable
      have hpow : ∫⁻ x, ‖rightConv μ (fun x ↦ (s x : ℂ)) x‖ₑ ^ q.toReal ∂ν₀ ≤
          (Cconst * eLpNorm (fun x ↦ (s x : ℂ)) p volume) ^ q.toReal :=
        hfatou.trans (Filter.liminf_le_of_frequently_le (Eventually.of_forall fun i ↦ by
          have h' := ENNReal.rpow_le_rpow (hTm_le (ns i)) hq_pos.le
          rwa [eLpNorm_eq_eLpNorm' hq0 hqtop
            ((measurable_mollifiedRightConv A hμ _ 0 huC_meas).aestronglyMeasurable.mono_measure
              Measure.restrict_le_self), eLpNorm'_eq_lintegral_eNorm, ← ENNReal.rpow_mul, one_div,
            inv_mul_cancel₀ hq_pos.ne', ENNReal.rpow_one] at h').frequently)
      exact ((ENNReal.rpow_le_rpow hpow (by positivity)).trans_eq
        (by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]))
  let g : ℕ → HeisenbergGroup n → ℝ≥0∞ := fun M x ↦
    (hBox n M).indicator (fun y ↦ ‖rightConv μ (fun z ↦ (s z : ℂ)) y‖ₑ) x
  have hg_mono : ∀ᵐ x ∂volume, Monotone (fun M ↦ g M x) := ae_of_all _ fun x M₁ M₂ hM ↦ by
    dsimp [g]
    by_cases hx₁ : x ∈ hBox n M₁
    · rw [Set.indicator_of_mem hx₁, Set.indicator_of_mem (hBox_mono n hM hx₁)]
    · rw [Set.indicator_of_notMem hx₁]; exact zero_le
  have hsup_eq : (fun x ↦ ⨆ M, g M x) = fun x ↦ ‖rightConv μ (fun z ↦ (s z : ℂ)) x‖ₑ := by
    ext x; obtain ⟨M₀, hM₀⟩ := Set.mem_iUnion.mp ((iUnion_hBox n).symm ▸ Set.mem_univ x)
    refine le_antisymm (iSup_le fun M ↦ Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le) x)
      ?_
    exact (by dsimp [g]; rw [Set.indicator_of_mem hM₀] : _ = g M₀ x).le.trans
      (le_iSup (fun M ↦ g M x) M₀)
  have h_eLp_sup := eLpNorm_iSup_eq_iSup_eLpNorm
    (fun M ↦ (hrc_meas.eNorm.indicator (measurableSet_hBox n M)).aemeasurable) hg_mono (p := q)
  rw [hsup_eq, eLpNorm_eNorm (f := rightConv μ fun z ↦ (s z : ℂ)) hrc_meas.aestronglyMeasurable]
    at h_eLp_sup
  rw [h_eLp_sup]; refine iSup_le fun M ↦ ?_
  have h_eq_res : eLpNorm (g M) q volume =
      eLpNorm (rightConv μ (fun z ↦ (s z : ℂ))) q (volume.restrict (hBox n M)) := by
    change eLpNorm ((hBox n M).indicator (fun y ↦ ‖rightConv μ (fun z ↦ (s z : ℂ)) y‖ₑ)) q volume
      = _
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_hBox n M).nullMeasurableSet,
      eLpNorm_eNorm (f := rightConv μ fun z ↦ (s z : ℂ))
        (hrc_meas.aestronglyMeasurable.mono_measure Measure.restrict_le_self)]
  rw [h_eq_res]; exact hbox_res M

/-- **Stein complex interpolation from a vertical-$L^2$ Fourier multiplier bound**:
if $\mu \le \mu_A$ and right convolution $f \mapsto f * \mu$ satisfies the weighted vertical-$L^2$
bound $\int_{\mathbb{R}^{2n}} |\widehat{f * \mu}^\lambda(x)|^2\, dx \le
K^2 |\lambda|^{-2a_0} \int_{\mathbb{R}^{2n}} |\hat{f}^\lambda(x)|^2\, dx$ for some $a_0 > 0$,
then `rightConv μ` is quantitatively bounded from $L^p(\mathbb{H}^n)$ to $L^q(\mathbb{H}^n)$
at the interpolated exponents
$1/p = \frac{1 - \theta}{2} + \theta$ and $1/q = \frac{1 - \theta}{2}$ with
$\theta = a_0 / (a_0 + 1)$. -/
theorem hasLpBoundWith_rightConv_of_verticalL2
    {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {μ : Measure (HeisenbergGroup n)} (hμ : μ ≤ muA A)
    {a₀ : ℝ} (ha₀ : 0 < a₀) {K : ℝ} (hK : 0 ≤ K)
    (hv2 : ∀ (u : SimpleFunc (HeisenbergGroup n) ℂ) (C : Set (HeisenbergGroup n)),
      IsCompact C → (∀ p, p ∉ C → u p = 0) → ∀ lam : ℝ, lam ≠ 0 →
        ∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)),
          ‖verticalFourier (rightConv μ u) lam x‖ₑ ^ (2 : ℝ) ≤
            ENNReal.ofReal ((K * |lam| ^ (-a₀)) ^ 2) *
              ∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)), ‖verticalFourier u lam x‖ₑ ^ (2 : ℝ))
    {p q : ℝ≥0∞}
    (hp : p⁻¹ = ENNReal.ofReal (1 - a₀ / (a₀ + 1)) * (2 : ℝ≥0∞)⁻¹ +
      ENNReal.ofReal (a₀ / (a₀ + 1)) * (1 : ℝ≥0∞)⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - a₀ / (a₀ + 1)) * (2 : ℝ≥0∞)⁻¹) :
    ∃ C : ℝ≥0, HasLpBoundWith n μ p q C := by
  have : IsFiniteMeasureOnCompacts μ :=
    ⟨fun _ hK_c ↦ (Measure.le_iff.1 hμ _ hK_c.measurableSet).trans_lt hK_c.measure_lt_top⟩
  have : SigmaFinite μ := sigmaFinite_of_le_muA A hμ
  have hq0 : q ≠ 0 := by
    intro hq_zero; rw [hq_zero, ENNReal.inv_zero] at hq
    exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)) hq.symm
  let B₀ := Real.sqrt (2 * Real.pi) *
    (Classical.choose (norm_homFactor_le_exp_strip (1 + a₀) (1 + a₀))) * K
  let B₁ := Classical.choose (norm_homFactor_le_exp_strip 1 1)
  let c₀ := Real.pi * (a₀ + 1)
  let θ := a₀ / (a₀ + 1)
  let Cval : ℝ := (B₀ * steinDampFactor θ c₀) ^ (1 - θ) *
    (B₁ * steinDampFactor (1 - θ) c₀) ^ θ
  have hC_nn : 0 ≤ Cval := by
    have hB₀_nn : 0 ≤ B₀ := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (Classical.choose_spec (norm_homFactor_le_exp_strip (1 + a₀) (1 + a₀))).1) hK
    have hB₁_nn : 0 ≤ B₁ := (Classical.choose_spec (norm_homFactor_le_exp_strip 1 1)).1
    exact mul_nonneg (Real.rpow_nonneg (mul_nonneg hB₀_nn
      (steinDampFactor_nonneg _ _)) _)
      (Real.rpow_nonneg (mul_nonneg hB₁_nn (steinDampFactor_nonneg _ _)) _)
  refine ⟨⟨Cval, hC_nn⟩, HasLpBoundWith.of_compact_simpleFunc hq0
    fun s K_comp hK_comp hsupp _ ↦ ?_⟩
  exact (eLpNorm_rightConv_le_of_verticalL2 A hμ ha₀ hK hv2 hp hq s hK_comp hsupp).trans_eq
    (by rw [ENNReal.ofReal_eq_coe_nnreal hC_nn]; rfl)

/-- Concrete exponent specialization of `hasLpBoundWith_rightConv_of_verticalL2`:
for $a_0 > 0$, $1/p = \frac{2a_0 + 1}{2a_0 + 2}$ and $1/q = \frac{1}{2a_0 + 2}$, so
$p = \frac{2a_0 + 2}{2a_0 + 1}$ and $q = 2a_0 + 2$. -/
theorem hasLpBoundWith_rightConv_of_verticalL2_concrete
    {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {μ : Measure (HeisenbergGroup n)} (hμ : μ ≤ muA A)
    {a₀ : ℝ} (ha₀ : 0 < a₀) {K : ℝ} (hK : 0 ≤ K)
    (hv2 : ∀ (u : SimpleFunc (HeisenbergGroup n) ℂ) (C : Set (HeisenbergGroup n)),
      IsCompact C → (∀ p, p ∉ C → u p = 0) → ∀ lam : ℝ, lam ≠ 0 →
        ∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)),
          ‖verticalFourier (rightConv μ u) lam x‖ₑ ^ (2 : ℝ) ≤
            ENNReal.ofReal ((K * |lam| ^ (-a₀)) ^ 2) *
              ∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)), ‖verticalFourier u lam x‖ₑ ^ (2 : ℝ)) :
    ∃ C : ℝ≥0, HasLpBoundWith n μ (ENNReal.ofReal ((2 * a₀ + 2) / (2 * a₀ + 1)))
      (ENNReal.ofReal (2 * a₀ + 2)) C := by
  have h2_eq : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹ : ℝ) := by
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hsub_nn : 0 ≤ 1 - a₀ / (a₀ + 1) :=
    sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  have hne : a₀ + 1 ≠ 0 := by linarith
  have h1 : (ENNReal.ofReal ((2 * a₀ + 2) / (2 * a₀ + 1)))⁻¹ =
      ENNReal.ofReal (1 - a₀ / (a₀ + 1)) * (2 : ℝ≥0∞)⁻¹ +
        ENNReal.ofReal (a₀ / (a₀ + 1)) * (1 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), h2_eq,
      show (1 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1⁻¹ : ℝ) by simp, ← ENNReal.ofReal_mul hsub_nn,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg hsub_nn (by positivity)) (by positivity)]
    congr 1; field_simp [hne]; ring
  have h2 : (ENNReal.ofReal (2 * a₀ + 2))⁻¹ =
      ENNReal.ofReal (1 - a₀ / (a₀ + 1)) * (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), h2_eq, ← ENNReal.ofReal_mul hsub_nn]
    congr 1; field_simp [hne]; ring
  exact hasLpBoundWith_rightConv_of_verticalL2 A hμ ha₀ hK hv2 h1 h2

/-- Qualitative $L^p \to L^q$ boundedness corollary of
`hasLpBoundWith_rightConv_of_verticalL2_concrete`. -/
theorem hasLpBoundedness_rightConv_of_verticalL2
    {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {μ : Measure (HeisenbergGroup n)} (hμ : μ ≤ muA A)
    {a₀ : ℝ} (ha₀ : 0 < a₀) {K : ℝ} (hK : 0 ≤ K)
    (hv2 : ∀ (u : SimpleFunc (HeisenbergGroup n) ℂ) (C : Set (HeisenbergGroup n)),
      IsCompact C → (∀ p, p ∉ C → u p = 0) → ∀ lam : ℝ, lam ≠ 0 →
        ∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)),
          ‖verticalFourier (rightConv μ u) lam x‖ₑ ^ (2 : ℝ) ≤
            ENNReal.ofReal ((K * |lam| ^ (-a₀)) ^ 2) *
              ∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)), ‖verticalFourier u lam x‖ₑ ^ (2 : ℝ)) :
    HasLpBoundedness n μ (ENNReal.ofReal ((2 * a₀ + 2) / (2 * a₀ + 1)))
      (ENNReal.ofReal (2 * a₀ + 2)) :=
  (hasLpBoundWith_rightConv_of_verticalL2_concrete A hμ ha₀ hK hv2).elim
    fun _ hC ↦ hC.hasLpBoundedness

/-- Type-set membership corollary: under the vertical-$L^2$ multiplier bound with exponent
$-a_0 < 0$, the point $\bigl(\frac{2a_0 + 1}{2a_0 + 2}, \frac{1}{2a_0 + 2}\bigr)$ lies in
$E_\mu = \mathrm{typeSet}(n, \mu)$. -/
theorem mem_typeSet_of_verticalL2
    {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {μ : Measure (HeisenbergGroup n)} (hμ : μ ≤ muA A)
    {a₀ : ℝ} (ha₀ : 0 < a₀) {K : ℝ} (hK : 0 ≤ K)
    (hv2 : ∀ (u : SimpleFunc (HeisenbergGroup n) ℂ) (C : Set (HeisenbergGroup n)),
      IsCompact C → (∀ p, p ∉ C → u p = 0) → ∀ lam : ℝ, lam ≠ 0 →
        ∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)),
          ‖verticalFourier (rightConv μ u) lam x‖ₑ ^ (2 : ℝ) ≤
            ENNReal.ofReal ((K * |lam| ^ (-a₀)) ^ 2) *
              ∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)), ‖verticalFourier u lam x‖ₑ ^ (2 : ℝ)) :
    ((2 * a₀ + 1) / (2 * a₀ + 2), 1 / (2 * a₀ + 2)) ∈ typeSet n μ := by
  rw [mem_typeSet_iff]
  refine ⟨⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩,
    ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
  have h1 : (ENNReal.ofReal ((2 * a₀ + 1) / (2 * a₀ + 2)))⁻¹ =
      ENNReal.ofReal ((2 * a₀ + 2) / (2 * a₀ + 1)) := by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]
  have h2 : (ENNReal.ofReal (1 / (2 * a₀ + 2)))⁻¹ = ENNReal.ofReal (2 * a₀ + 2) := by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), one_div, inv_inv]
  rw [h1, h2]
  exact hasLpBoundedness_rightConv_of_verticalL2 A hμ ha₀ hK hv2

end SteinInterpolation

end Papers.arxiv_2001_06936
