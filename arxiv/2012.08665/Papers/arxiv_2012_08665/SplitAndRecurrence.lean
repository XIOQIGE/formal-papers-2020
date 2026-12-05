module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Huber, "Generating from the Strauss
   Process using stitching", arXiv:2012.08665 (v1), https://arxiv.org/abs/2012.08665. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_08665.StitchingAlgorithm

/-!
# One-Step Split Acceptance–Rejection (`AR-split-once`) and Huber's Complexity Recurrence

Formalization of Section 2's one-step split acceptance–rejection algorithm `AR-split-once(h, μ, S)`
(Lemma 2, lines 165–240 of `draft-svmult.tex`) and the complexity
recurrence and universal finiteness bound from Section 2.1 (Lemma 3, lines 266–304) of Mark Huber,
*Generating from the Strauss Process using stitching* (`arXiv:2012.08665v1`).

## Main declarations

- Product density factorization: `splitProductDensity`, `integral_prod_rejectionTargetMeasure_eq`,
  `integral_splitProductDensity_eq`, `pos_factors_of_integral_splitProductDensity_pos`,
  `integral_comp_combine_eq_splitProductDensity`.
- One-step split acceptance–rejection `AR-split-once(h, μ, S)`: `arSplitOnceTrialMeasure`,
  `arSplitOnceAcceptEvent`, `arSplitOnceTrialDraws`, `arSplitOnceStreamMeasure`,
  `arSplitOnceCallCount`, `arSplitOnceTotalDraws`, `arSplitOnceOutput`,
  `arSplitOnceTrialMeasure_real_accept_eq`, `cond_arSplitOnceTrialMeasure_map_pair`,
  `ae_terminates_arSplitOnce`, `integral_arSplitOnceCallCount_eq_inv`,
  `integral_arSplitOnceTotalDraws_eq`, `arSplitOnce_local_correct`,
  `map_arSplitOnceOutput_eq_rejectionTargetMeasure`.
- Huber's complexity recurrence and universal bound: `arStitchThreshold`, `arStitchLevelBound`,
  `arStitchThreshold_pos`, `exists_arStitchThreshold`, `arStitch_recurrence_base`,
  `arStitch_recurrence_step`, `arStitch_universal_bound`.

## Source correspondence

- `draft-svmult.tex` (Section 2, lines 165–304):
  - Lines 165–183 (`AR-split-once(h, μ, S)`): `splitProductDensity`, `arSplitOnceTrialMeasure`,
    `arSplitOnceAcceptEvent`, `arSplitOnceTrialDraws`, `arSplitOnceStreamMeasure`,
    `arSplitOnceCallCount`, `arSplitOnceTotalDraws`, `arSplitOnceOutput`.
  - Lines 185–228 (Lemma 2): `integral_splitProductDensity_eq`,
    `pos_factors_of_integral_splitProductDensity_pos`, `arSplitOnceTrialMeasure_real_accept_eq`,
    `ae_terminates_arSplitOnce`, `integral_arSplitOnceCallCount_eq_inv`,
    `arSplitOnce_local_correct`, `map_arSplitOnceOutput_eq_rejectionTargetMeasure`.
  - Lines 230–240 (Section 2.1 draw comparison): `integral_arSplitOnceTotalDraws_eq`.
  - Lines 266–304 (Lemma 3 recurrence): `arStitchThreshold`, `arStitchLevelBound`,
    `arStitchThreshold_pos`, `exists_arStitchThreshold`, `arStitch_recurrence_base`,
    `arStitch_recurrence_step`, `arStitch_universal_bound`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2012_08665

/-! ### 1. Product penalty density factorization and `AR-split-once(h, μ, S)` -/

section SplitOnce

/-- Product penalty density $h_{S_1}(x_1)\,h_{S_2}(x_2)\,h_{S_1, S_2}(x_1, x_2)$ on a product
configuration space $\Omega_1 \times \Omega_2$. -/
def splitProductDensity {Ω₁ Ω₂ : Type*} (h₁ : Ω₁ → ℝ) (h₂ : Ω₂ → ℝ)
    (h₁₂ : Ω₁ → Ω₂ → ℝ) (p : Ω₁ × Ω₂) : ℝ :=
  h₁ p.1 * h₂ p.2 * h₁₂ p.1 p.2

theorem splitProductDensity_def {Ω₁ Ω₂ : Type*} (h₁ : Ω₁ → ℝ) (h₂ : Ω₂ → ℝ)
    (h₁₂ : Ω₁ → Ω₂ → ℝ) (p : Ω₁ × Ω₂) :
    splitProductDensity h₁ h₂ h₁₂ p = h₁ p.1 * h₂ p.2 * h₁₂ p.1 p.2 := rfl

theorem splitProductDensity_nonneg {Ω₁ Ω₂ : Type*} {h₁ : Ω₁ → ℝ} {h₂ : Ω₂ → ℝ}
    {h₁₂ : Ω₁ → Ω₂ → ℝ} (hh₁ : ∀ x₁, 0 ≤ h₁ x₁) (hh₂ : ∀ x₂, 0 ≤ h₂ x₂)
    (hh₁₂ : ∀ x₁ x₂, 0 ≤ h₁₂ x₁ x₂) (p : Ω₁ × Ω₂) :
    0 ≤ splitProductDensity h₁ h₂ h₁₂ p :=
  mul_nonneg (mul_nonneg (hh₁ p.1) (hh₂ p.2)) (hh₁₂ p.1 p.2)

theorem splitProductDensity_le_one {Ω₁ Ω₂ : Type*} {h₁ : Ω₁ → ℝ} {h₂ : Ω₂ → ℝ}
    {h₁₂ : Ω₁ → Ω₂ → ℝ} (hh₁0 : ∀ x₁, 0 ≤ h₁ x₁) (hh₁1 : ∀ x₁, h₁ x₁ ≤ 1)
    (hh₂0 : ∀ x₂, 0 ≤ h₂ x₂) (hh₂1 : ∀ x₂, h₂ x₂ ≤ 1) (hh₁₂1 : ∀ x₁ x₂, h₁₂ x₁ x₂ ≤ 1)
    (p : Ω₁ × Ω₂) :
    splitProductDensity h₁ h₂ h₁₂ p ≤ 1 := by
  calc h₁ p.1 * h₂ p.2 * h₁₂ p.1 p.2
      ≤ h₁ p.1 * h₂ p.2 * 1 :=
        mul_le_mul_of_nonneg_left (hh₁₂1 p.1 p.2) (mul_nonneg (hh₁0 p.1) (hh₂0 p.2))
    _ = h₁ p.1 * h₂ p.2 := mul_one _
    _ ≤ 1 * 1 := mul_le_mul (hh₁1 p.1) (hh₂1 p.2) (hh₂0 p.2) zero_le_one
    _ = 1 := one_mul 1

@[fun_prop]
theorem measurable_splitProductDensity {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {h₁ : Ω₁ → ℝ} {h₂ : Ω₂ → ℝ} {h₁₂ : Ω₁ → Ω₂ → ℝ}
    (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) (hh₁₂ : Measurable (Function.uncurry h₁₂)) :
    Measurable (splitProductDensity h₁ h₂ h₁₂) :=
  ((hh₁.comp measurable_fst).mul (hh₂.comp measurable_snd)).mul hh₁₂

private lemma integrable_of_bounds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {h : Ω → ℝ} (hh : Measurable h)
    (hh0 : ∀ ω, 0 ≤ h ω) (hh1 : ∀ ω, h ω ≤ 1) :
    Integrable h μ :=
  Integrable.of_bound hh.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hh0 ω)]; exact hh1 ω)

private lemma integral_nonneg_and_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {h : Ω → ℝ} (hh : Measurable h)
    (hh0 : ∀ ω, 0 ≤ h ω) (hh1 : ∀ ω, h ω ≤ 1) :
    0 ≤ ∫ ω, h ω ∂μ ∧ ∫ ω, h ω ∂μ ≤ 1 := by
  refine ⟨integral_nonneg hh0, ?_⟩
  calc ∫ ω, h ω ∂μ ≤ ∫ _ : Ω, (1 : ℝ) ∂μ :=
        integral_mono (integrable_of_bounds μ hh hh0 hh1) (integrable_const 1) hh1
    _ = 1 := by simp

private lemma lintegral_ofReal_eq_ofReal_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {h : Ω → ℝ} (hh : Measurable h)
    (hh0 : ∀ ω, 0 ≤ h ω) (hh1 : ∀ ω, h ω ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (h ω) ∂μ = ENNReal.ofReal (∫ ω, h ω ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_of_bounds μ hh hh0 hh1)
    (Filter.Eventually.of_forall hh0)).symm

private lemma rejectionTargetMeasure_eq_smul_withDensity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {h : Ω → ℝ} (hh : Measurable h)
    (hh0 : ∀ ω, 0 ≤ h ω) (hh1 : ∀ ω, h ω ≤ 1) :
    ProbabilityTheory.rejectionTargetMeasure μ h =
      (ENNReal.ofReal (∫ ω, h ω ∂μ))⁻¹ • μ.withDensity (fun ω ↦ ENNReal.ofReal (h ω)) := by
  ext s hs
  rw [ProbabilityTheory.rejectionTargetMeasure_apply μ h hs, smul_apply,
    withDensity_apply _ hs, smul_eq_mul]
  have habs : (fun ω ↦ ENNReal.ofReal |h ω|) = fun ω ↦ ENNReal.ofReal (h ω) :=
    funext fun ω ↦ by rw [abs_of_nonneg (hh0 ω)]
  rw [habs, lintegral_ofReal_eq_ofReal_integral μ hh hh0 hh1]

private lemma isProbabilityMeasure_rejectionTargetMeasure_of_bounds {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {h : Ω → ℝ}
    (hh : Measurable h) (hh0 : ∀ ω, 0 ≤ h ω) (hh1 : ∀ ω, h ω ≤ 1)
    (hZ : 0 < ∫ ω, h ω ∂μ) :
    IsProbabilityMeasure (ProbabilityTheory.rejectionTargetMeasure μ h) := by
  have hZ_abs : 0 < ∫ ω, |h ω| ∂μ := by
    rwa [integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ abs_of_nonneg (hh0 ω))]
  exact ProbabilityTheory.isProbabilityMeasure_rejectionTargetMeasure hh
    ⟨zero_lt_one, Filter.Eventually.of_forall fun ω ↦ by
      rw [abs_of_nonneg (hh0 ω)]; exact hh1 ω⟩ hZ_abs

/-- Lower Lebesgue integral of a measurable functional against the product of two normalized
rejection-sampling target measures `rejectionTargetMeasure μ₁ h₁` and
`rejectionTargetMeasure μ₂ h₂`. -/
lemma lintegral_prod_rejectionTargetMeasure_eq {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁]
    (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂] {h₁ : Ω₁ → ℝ} {h₂ : Ω₂ → ℝ}
    (hh₁ : Measurable h₁) (hh₁0 : ∀ x₁, 0 ≤ h₁ x₁) (hh₁1 : ∀ x₁, h₁ x₁ ≤ 1)
    (hp₁ : 0 < ∫ x₁, h₁ x₁ ∂μ₁)
    (hh₂ : Measurable h₂) (hh₂0 : ∀ x₂, 0 ≤ h₂ x₂) (hh₂1 : ∀ x₂, h₂ x₂ ≤ 1)
    (hp₂ : 0 < ∫ x₂, h₂ x₂ ∂μ₂)
    {g : Ω₁ × Ω₂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ q : Ω₁ × Ω₂, g q
        ∂((ProbabilityTheory.rejectionTargetMeasure μ₁ h₁).prod
          (ProbabilityTheory.rejectionTargetMeasure μ₂ h₂)) =
      (ENNReal.ofReal ((∫ x₁, h₁ x₁ ∂μ₁) * (∫ x₂, h₂ x₂ ∂μ₂)))⁻¹ *
        ∫⁻ q : Ω₁ × Ω₂, ENNReal.ofReal (h₁ q.1) * ENNReal.ofReal (h₂ q.2) * g q
          ∂(μ₁.prod μ₂) := by
  have : IsProbabilityMeasure (ProbabilityTheory.rejectionTargetMeasure μ₁ h₁) :=
    isProbabilityMeasure_rejectionTargetMeasure_of_bounds μ₁ hh₁ hh₁0 hh₁1 hp₁
  have : IsProbabilityMeasure (ProbabilityTheory.rejectionTargetMeasure μ₂ h₂) :=
    isProbabilityMeasure_rejectionTargetMeasure_of_bounds μ₂ hh₂ hh₂0 hh₂1 hp₂
  rw [lintegral_prod g hg.aemeasurable]
  have hinner : ∀ x₁ : Ω₁,
      (∫⁻ x₂ : Ω₂, g (x₁, x₂) ∂ProbabilityTheory.rejectionTargetMeasure μ₂ h₂) =
        (ENNReal.ofReal (∫ x₂, h₂ x₂ ∂μ₂))⁻¹ *
          ∫⁻ x₂ : Ω₂, ENNReal.ofReal (h₂ x₂) * g (x₁, x₂) ∂μ₂ := fun x₁ ↦ by
    have hg_x₁ : Measurable fun x₂ : Ω₂ ↦ g (x₁, x₂) :=
      hg.comp (measurable_const.prodMk measurable_id)
    rw [rejectionTargetMeasure_eq_smul_withDensity μ₂ hh₂ hh₂0 hh₂1,
      lintegral_smul_measure, smul_eq_mul,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg_x₁]
    simp only [Pi.mul_apply]
  simp_rw [hinner]
  have hm_uncurry : Measurable (Function.uncurry fun (x₁ : Ω₁) (x₂ : Ω₂) ↦
      ENNReal.ofReal (h₁ x₁) * (ENNReal.ofReal (h₂ x₂) * g (x₁, x₂))) :=
    (hh₁.ennreal_ofReal.comp measurable_fst).mul ((hh₂.ennreal_ofReal.comp measurable_snd).mul hg)
  have hm_inner : Measurable fun x₁ : Ω₁ ↦
      (ENNReal.ofReal (∫ x₂, h₂ x₂ ∂μ₂))⁻¹ *
        ∫⁻ x₂ : Ω₂, ENNReal.ofReal (h₂ x₂) * g (x₁, x₂) ∂μ₂ :=
    measurable_const.mul (Measurable.lintegral_prod_right
      ((hh₂.ennreal_ofReal.comp measurable_snd).mul hg))
  rw [rejectionTargetMeasure_eq_smul_withDensity μ₁ hh₁ hh₁0 hh₁1,
    lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm_inner]
  simp only [Pi.mul_apply]
  have hpull : (∫⁻ x₁ : Ω₁, ENNReal.ofReal (h₁ x₁) *
        ((ENNReal.ofReal (∫ x₂, h₂ x₂ ∂μ₂))⁻¹ *
          ∫⁻ x₂ : Ω₂, ENNReal.ofReal (h₂ x₂) * g (x₁, x₂) ∂μ₂) ∂μ₁) =
      (ENNReal.ofReal (∫ x₂, h₂ x₂ ∂μ₂))⁻¹ *
        ∫⁻ x₁ : Ω₁, ∫⁻ x₂ : Ω₂, ENNReal.ofReal (h₁ x₁) *
          (ENNReal.ofReal (h₂ x₂) * g (x₁, x₂)) ∂μ₂ ∂μ₁ := by
    have hrew : (fun x₁ : Ω₁ ↦ ENNReal.ofReal (h₁ x₁) *
          ((ENNReal.ofReal (∫ x₂, h₂ x₂ ∂μ₂))⁻¹ *
            ∫⁻ x₂ : Ω₂, ENNReal.ofReal (h₂ x₂) * g (x₁, x₂) ∂μ₂)) =
        fun x₁ : Ω₁ ↦ (ENNReal.ofReal (∫ x₂, h₂ x₂ ∂μ₂))⁻¹ *
          ∫⁻ x₂ : Ω₂, ENNReal.ofReal (h₁ x₁) * (ENNReal.ofReal (h₂ x₂) * g (x₁, x₂)) ∂μ₂ := by
      ext x₁
      have hm_x₁ : Measurable fun x₂ : Ω₂ ↦ ENNReal.ofReal (h₂ x₂) * g (x₁, x₂) :=
        hh₂.ennreal_ofReal.mul (hg.comp (measurable_const.prodMk measurable_id))
      rw [← mul_assoc, mul_comm (ENNReal.ofReal (h₁ x₁)), mul_assoc,
        ← lintegral_const_mul _ hm_x₁]
    rw [hrew, lintegral_const_mul _ (Measurable.lintegral_prod_right hm_uncurry)]
  have hprod_eq : (∫⁻ q : Ω₁ × Ω₂,
        ENNReal.ofReal (h₁ q.1) * ENNReal.ofReal (h₂ q.2) * g q ∂(μ₁.prod μ₂)) =
      ∫⁻ x₁ : Ω₁, ∫⁻ x₂ : Ω₂,
        ENNReal.ofReal (h₁ x₁) * (ENNReal.ofReal (h₂ x₂) * g (x₁, x₂)) ∂μ₂ ∂μ₁ := by
    rw [lintegral_prod
      (fun q : Ω₁ × Ω₂ ↦ ENNReal.ofReal (h₁ q.1) * ENNReal.ofReal (h₂ q.2) * g q)
      (((hh₁.ennreal_ofReal.comp measurable_fst).mul
        (hh₂.ennreal_ofReal.comp measurable_snd)).mul hg).aemeasurable]
    simp_rw [mul_assoc]
  rw [hpull, ← mul_assoc,
    ← ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hp₁).ne') (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul hp₁.le, ← hprod_eq]

/-- Integral identity on the product of accepted laws: for any bounded measurable
$g : \Omega_1 \times \Omega_2 \to [0, 1]$,
$$\int g(x_1, x_2)\,\mathrm{d}(\pi_1 \otimes \pi_2) = (p_1 p_2)^{-1}
\int h_1(x_1) h_2(x_2) g(x_1, x_2)\,\mathrm{d}(\mu_1 \otimes \mu_2).$$ -/
theorem integral_prod_rejectionTargetMeasure_eq {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁]
    (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂] {h₁ : Ω₁ → ℝ} {h₂ : Ω₂ → ℝ}
    (hh₁ : Measurable h₁) (hh₁0 : ∀ x₁, 0 ≤ h₁ x₁) (hh₁1 : ∀ x₁, h₁ x₁ ≤ 1)
    (hp₁ : 0 < ∫ x₁, h₁ x₁ ∂μ₁)
    (hh₂ : Measurable h₂) (hh₂0 : ∀ x₂, 0 ≤ h₂ x₂) (hh₂1 : ∀ x₂, h₂ x₂ ≤ 1)
    (hp₂ : 0 < ∫ x₂, h₂ x₂ ∂μ₂)
    {g : Ω₁ × Ω₂ → ℝ} (hg : Measurable g) (hg0 : ∀ q, 0 ≤ g q) (hg1 : ∀ q, g q ≤ 1) :
    ∫ q : Ω₁ × Ω₂, g q
        ∂((ProbabilityTheory.rejectionTargetMeasure μ₁ h₁).prod
          (ProbabilityTheory.rejectionTargetMeasure μ₂ h₂)) =
      ((∫ x₁, h₁ x₁ ∂μ₁) * (∫ x₂, h₂ x₂ ∂μ₂))⁻¹ *
        ∫ q : Ω₁ × Ω₂, h₁ q.1 * h₂ q.2 * g q ∂(μ₁.prod μ₂) := by
  have : IsProbabilityMeasure (ProbabilityTheory.rejectionTargetMeasure μ₁ h₁) :=
    isProbabilityMeasure_rejectionTargetMeasure_of_bounds μ₁ hh₁ hh₁0 hh₁1 hp₁
  have : IsProbabilityMeasure (ProbabilityTheory.rejectionTargetMeasure μ₂ h₂) :=
    isProbabilityMeasure_rejectionTargetMeasure_of_bounds μ₂ hh₂ hh₂0 hh₂1 hp₂
  have hprod_g : Measurable (splitProductDensity h₁ h₂ (Function.curry g)) :=
    measurable_splitProductDensity hh₁ hh₂ (by simpa using hg)
  have hprod_0 : ∀ q, 0 ≤ h₁ q.1 * h₂ q.2 * g q := fun q ↦
    splitProductDensity_nonneg hh₁0 hh₂0 (fun _ _ ↦ hg0 _) q
  have hprod_1 : ∀ q, h₁ q.1 * h₂ q.2 * g q ≤ 1 := fun q ↦
    splitProductDensity_le_one hh₁0 hh₁1 hh₂0 hh₂1 (fun _ _ ↦ hg1 _) q
  have hlint := lintegral_prod_rejectionTargetMeasure_eq μ₁ μ₂ hh₁ hh₁0 hh₁1 hp₁ hh₂ hh₂0 hh₂1 hp₂
    (g := fun q ↦ ENNReal.ofReal (g q)) (by fun_prop)
  have hof1 : ∫⁻ q, ENNReal.ofReal (g q)
      ∂((ProbabilityTheory.rejectionTargetMeasure μ₁ h₁).prod
        (ProbabilityTheory.rejectionTargetMeasure μ₂ h₂)) =
      ENNReal.ofReal (∫ q, g q
        ∂((ProbabilityTheory.rejectionTargetMeasure μ₁ h₁).prod
          (ProbabilityTheory.rejectionTargetMeasure μ₂ h₂))) :=
    lintegral_ofReal_eq_ofReal_integral _ hg hg0 hg1
  have hof2 : (∫⁻ q, ENNReal.ofReal (h₁ q.1) * ENNReal.ofReal (h₂ q.2) * ENNReal.ofReal (g q)
        ∂(μ₁.prod μ₂)) =
      ENNReal.ofReal (∫ q, h₁ q.1 * h₂ q.2 * g q ∂(μ₁.prod μ₂)) := by
    have hfun : (fun q : Ω₁ × Ω₂ ↦
          ENNReal.ofReal (h₁ q.1) * ENNReal.ofReal (h₂ q.2) * ENNReal.ofReal (g q)) =
        fun q ↦ ENNReal.ofReal (h₁ q.1 * h₂ q.2 * g q) := by
      ext q
      rw [← ENNReal.ofReal_mul (hh₁0 q.1), ← ENNReal.ofReal_mul (mul_nonneg (hh₁0 q.1) (hh₂0 q.2))]
    rw [hfun]
    exact lintegral_ofReal_eq_ofReal_integral _ hprod_g hprod_0 hprod_1
  rw [hof1, hof2] at hlint
  have hreal := congrArg ENNReal.toReal hlint
  rwa [ENNReal.toReal_ofReal (integral_nonneg hg0), ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (mul_nonneg hp₁.le hp₂.le),
    ENNReal.toReal_ofReal (integral_nonneg hprod_0)] at hreal

/-- Equation (208): when $p_1 = \int h_1\,\mathrm{d}\mu_1 > 0$ and
$p_2 = \int h_2\,\mathrm{d}\mu_2 > 0$, the total partition integral factors as
$Z_h = p_1 p_2 p_3$. -/
theorem integral_splitProductDensity_eq {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁]
    (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂] {h₁ : Ω₁ → ℝ} {h₂ : Ω₂ → ℝ}
    {h₁₂ : Ω₁ → Ω₂ → ℝ} (hh₁ : Measurable h₁) (hh₁0 : ∀ x₁, 0 ≤ h₁ x₁) (hh₁1 : ∀ x₁, h₁ x₁ ≤ 1)
    (hp₁ : 0 < ∫ x₁, h₁ x₁ ∂μ₁)
    (hh₂ : Measurable h₂) (hh₂0 : ∀ x₂, 0 ≤ h₂ x₂) (hh₂1 : ∀ x₂, h₂ x₂ ≤ 1)
    (hp₂ : 0 < ∫ x₂, h₂ x₂ ∂μ₂)
    (hh₁₂ : Measurable (Function.uncurry h₁₂))
    (hh₁₂0 : ∀ x₁ x₂, 0 ≤ h₁₂ x₁ x₂) (hh₁₂1 : ∀ x₁ x₂, h₁₂ x₁ x₂ ≤ 1) :
    ∫ q : Ω₁ × Ω₂, splitProductDensity h₁ h₂ h₁₂ q ∂(μ₁.prod μ₂) =
      (∫ x₁, h₁ x₁ ∂μ₁) * (∫ x₂, h₂ x₂ ∂μ₂) *
        ∫ q : Ω₁ × Ω₂, h₁₂ q.1 q.2
          ∂((ProbabilityTheory.rejectionTargetMeasure μ₁ h₁).prod
            (ProbabilityTheory.rejectionTargetMeasure μ₂ h₂)) := by
  have hp3 := integral_prod_rejectionTargetMeasure_eq μ₁ μ₂ hh₁ hh₁0 hh₁1 hp₁ hh₂ hh₂0 hh₂1 hp₂
    (g := Function.uncurry h₁₂) hh₁₂ (fun q ↦ hh₁₂0 q.1 q.2) (fun q ↦ hh₁₂1 q.1 q.2)
  dsimp only [Function.uncurry] at hp3
  rw [hp3, ← mul_assoc, mul_inv_cancel₀ (mul_pos hp₁ hp₂).ne', one_mul]
  simp_rw [splitProductDensity_def]

/-- Strict positivity $Z_h > 0$ implies $p_1 > 0$, $p_2 > 0$, and $p_3 > 0$ (line 197). -/
theorem pos_factors_of_integral_splitProductDensity_pos {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁]
    (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂] {h₁ : Ω₁ → ℝ} {h₂ : Ω₂ → ℝ}
    {h₁₂ : Ω₁ → Ω₂ → ℝ} (hh₁ : Measurable h₁) (hh₁0 : ∀ x₁, 0 ≤ h₁ x₁) (hh₁1 : ∀ x₁, h₁ x₁ ≤ 1)
    (hh₂ : Measurable h₂) (hh₂0 : ∀ x₂, 0 ≤ h₂ x₂) (hh₂1 : ∀ x₂, h₂ x₂ ≤ 1)
    (hh₁₂ : Measurable (Function.uncurry h₁₂))
    (hh₁₂0 : ∀ x₁ x₂, 0 ≤ h₁₂ x₁ x₂) (hh₁₂1 : ∀ x₁ x₂, h₁₂ x₁ x₂ ≤ 1)
    (hZ : 0 < ∫ q : Ω₁ × Ω₂, splitProductDensity h₁ h₂ h₁₂ q ∂(μ₁.prod μ₂)) :
    0 < (∫ x₁, h₁ x₁ ∂μ₁) ∧ 0 < (∫ x₂, h₂ x₂ ∂μ₂) ∧
      0 < ∫ q : Ω₁ × Ω₂, h₁₂ q.1 q.2
        ∂((ProbabilityTheory.rejectionTargetMeasure μ₁ h₁).prod
          (ProbabilityTheory.rejectionTargetMeasure μ₂ h₂)) := by
  have hp₁_nn : 0 ≤ ∫ x₁, h₁ x₁ ∂μ₁ := integral_nonneg hh₁0
  have hp₂_nn : 0 ≤ ∫ x₂, h₂ x₂ ∂μ₂ := integral_nonneg hh₂0
  have hp₁ : 0 < ∫ x₁, h₁ x₁ ∂μ₁ := by
    refine lt_of_le_of_ne hp₁_nn fun h0 ↦ ?_
    have hae : h₁ =ᵐ[μ₁] 0 :=
      (integral_eq_zero_iff_of_nonneg hh₁0 (integrable_of_bounds μ₁ hh₁ hh₁0 hh₁1)).mp h0.symm
    have hae1 : ∀ᵐ q : Ω₁ × Ω₂ ∂(μ₁.prod μ₂), h₁ q.1 = 0 :=
      Measure.quasiMeasurePreserving_fst.ae hae
    have hae_prod : splitProductDensity h₁ h₂ h₁₂ =ᵐ[μ₁.prod μ₂] 0 := by
      filter_upwards [hae1] with q hq
      simp [splitProductDensity_def, hq]
    rw [integral_congr_ae hae_prod] at hZ
    simp at hZ
  have hp₂ : 0 < ∫ x₂, h₂ x₂ ∂μ₂ := by
    refine lt_of_le_of_ne hp₂_nn fun h0 ↦ ?_
    have hae : h₂ =ᵐ[μ₂] 0 :=
      (integral_eq_zero_iff_of_nonneg hh₂0 (integrable_of_bounds μ₂ hh₂ hh₂0 hh₂1)).mp h0.symm
    have hae2 : ∀ᵐ q : Ω₁ × Ω₂ ∂(μ₁.prod μ₂), h₂ q.2 = 0 :=
      Measure.quasiMeasurePreserving_snd.ae hae
    have hae_prod : splitProductDensity h₁ h₂ h₁₂ =ᵐ[μ₁.prod μ₂] 0 := by
      filter_upwards [hae2] with q hq
      simp [splitProductDensity_def, hq]
    rw [integral_congr_ae hae_prod] at hZ
    simp at hZ
  have hfact := integral_splitProductDensity_eq μ₁ μ₂ hh₁ hh₁0 hh₁1 hp₁ hh₂ hh₂0 hh₂1 hp₂
    hh₁₂ hh₁₂0 hh₁₂1
  rw [hfact] at hZ
  have hp₃ : 0 < ∫ q : Ω₁ × Ω₂, h₁₂ q.1 q.2
      ∂((ProbabilityTheory.rejectionTargetMeasure μ₁ h₁).prod
        (ProbabilityTheory.rejectionTargetMeasure μ₂ h₂)) :=
    pos_of_mul_pos_right hZ (mul_pos hp₁ hp₂).le
  exact ⟨hp₁, hp₂, hp₃⟩

/-- Pushforward invariance of the normalizing integral under a measure-preserving combination map
`combine : Ω₁ → Ω₂ → Ω`. -/
theorem integral_comp_combine_eq_splitProductDensity {Ω₁ Ω₂ Ω : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {μ : Measure Ω}
    {combine : Ω₁ → Ω₂ → Ω} (hcomb : Measurable (Function.uncurry combine))
    (hmap : (μ₁.prod μ₂).map (Function.uncurry combine) = μ)
    {h : Ω → ℝ} (hh : Measurable h) {h₁ : Ω₁ → ℝ} {h₂ : Ω₂ → ℝ} {h₁₂ : Ω₁ → Ω₂ → ℝ}
    (hfac : ∀ x₁ x₂, h (combine x₁ x₂) = h₁ x₁ * h₂ x₂ * h₁₂ x₁ x₂) :
    ∫ ω, h ω ∂μ = ∫ q : Ω₁ × Ω₂, splitProductDensity h₁ h₂ h₁₂ q ∂(μ₁.prod μ₂) := by
  rw [← hmap, integral_map hcomb.aemeasurable hh.aestronglyMeasurable]
  congr 1; ext ⟨x₁, x₂⟩
  exact hfac x₁ x₂

/-- Single outer trial measure of `AR-split-once`: independent streams for the two sub-problems
together with an independent uniform draw $U \sim \mathrm{Unif}(0, 1)$. -/
def arSplitOnceTrialMeasure {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) :
    Measure ((ℕ → Ω₁ × ℝ) × ((ℕ → Ω₂ × ℝ) × ℝ)) :=
  (arStreamMeasure μ₁).prod ((arStreamMeasure μ₂).prod (TauCeti.Probability.uniformMeasure 0 1))

theorem arSplitOnceTrialMeasure_def {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) :
    arSplitOnceTrialMeasure μ₁ μ₂ =
      (arStreamMeasure μ₁).prod
        ((arStreamMeasure μ₂).prod (TauCeti.Probability.uniformMeasure 0 1)) := rfl

instance instIsProbabilityMeasureArSplitOnceTrialMeasure {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁]
    (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂] :
    IsProbabilityMeasure (arSplitOnceTrialMeasure μ₁ μ₂) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  rw [arSplitOnceTrialMeasure_def]; infer_instance

/-- Outer acceptance event $\{U \le h_{S_1, S_2}(X_1, X_2)\}$ of `AR-split-once` (Eq. 201). -/
def arSplitOnceAcceptEvent {Ω₁ Ω₂ : Type*} (d₁ : Ω₁) (d₂ : Ω₂)
    (h₁ : Ω₁ → ℝ) (h₂ : Ω₂ → ℝ) (h₁₂ : Ω₁ → Ω₂ → ℝ) :
    Set ((ℕ → Ω₁ × ℝ) × ((ℕ → Ω₂ × ℝ) × ℝ)) :=
  {q | q.2.2 ≤ h₁₂ (arOutput d₁ h₁ q.1) (arOutput d₂ h₂ q.2.1)}

theorem arSplitOnceAcceptEvent_def {Ω₁ Ω₂ : Type*} (d₁ : Ω₁) (d₂ : Ω₂)
    (h₁ : Ω₁ → ℝ) (h₂ : Ω₂ → ℝ) (h₁₂ : Ω₁ → Ω₂ → ℝ) :
    arSplitOnceAcceptEvent d₁ d₂ h₁ h₂ h₁₂ =
      {q | q.2.2 ≤ h₁₂ (arOutput d₁ h₁ q.1) (arOutput d₂ h₂ q.2.1)} := rfl

/-- Number of base draws consumed in a single outer trial of `AR-split-once`:
$N_1 + N_2$ (line 237). -/
def arSplitOnceTrialDraws {Ω₁ Ω₂ : Type*} (h₁ : Ω₁ → ℝ) (h₂ : Ω₂ → ℝ)
    (q : (ℕ → Ω₁ × ℝ) × ((ℕ → Ω₂ × ℝ) × ℝ)) : ℕ :=
  arCallCount h₁ q.1 + arCallCount h₂ q.2.1

theorem arSplitOnceTrialDraws_def {Ω₁ Ω₂ : Type*} (h₁ : Ω₁ → ℝ) (h₂ : Ω₂ → ℝ)
    (q : (ℕ → Ω₁ × ℝ) × ((ℕ → Ω₂ × ℝ) × ℝ)) :
    arSplitOnceTrialDraws h₁ h₂ q = arCallCount h₁ q.1 + arCallCount h₂ q.2.1 := rfl

/-- Infinite i.i.d. outer-trial stream measure of `AR-split-once`. -/
def arSplitOnceStreamMeasure {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) :
    Measure (ℕ → (ℕ → Ω₁ × ℝ) × ((ℕ → Ω₂ × ℝ) × ℝ)) :=
  streamMeasureOf (arSplitOnceTrialMeasure μ₁ μ₂)

/-- Number of outer recursive calls to `AR-split-once`. -/
def arSplitOnceCallCount {Ω₁ Ω₂ : Type*} (d₁ : Ω₁) (d₂ : Ω₂)
    (h₁ : Ω₁ → ℝ) (h₂ : Ω₂ → ℝ) (h₁₂ : Ω₁ → Ω₂ → ℝ)
    (s : ℕ → (ℕ → Ω₁ × ℝ) × ((ℕ → Ω₂ × ℝ) × ℝ)) : ℕ :=
  streamStopCount (arSplitOnceAcceptEvent d₁ d₂ h₁ h₂ h₁₂) s

/-- Total number of base draws of $X$ consumed by `AR-split-once` across all outer calls. -/
def arSplitOnceTotalDraws {Ω₁ Ω₂ : Type*} (d₁ : Ω₁) (d₂ : Ω₂)
    (h₁ : Ω₁ → ℝ) (h₂ : Ω₂ → ℝ) (h₁₂ : Ω₁ → Ω₂ → ℝ)
    (s : ℕ → (ℕ → Ω₁ × ℝ) × ((ℕ → Ω₂ × ℝ) × ℝ)) : ℕ :=
  streamTotalCost (arSplitOnceAcceptEvent d₁ d₂ h₁ h₂ h₁₂) (arSplitOnceTrialDraws h₁ h₂) s

/-- Output configuration `combine X₁ X₂` returned by `AR-split-once`. -/
def arSplitOnceOutput {Ω₁ Ω₂ Ω : Type*} (d₁ : Ω₁) (d₂ : Ω₂) (combine : Ω₁ → Ω₂ → Ω)
    (h₁ : Ω₁ → ℝ) (h₂ : Ω₂ → ℝ) (h₁₂ : Ω₁ → Ω₂ → ℝ)
    (s : ℕ → (ℕ → Ω₁ × ℝ) × ((ℕ → Ω₂ × ℝ) × ℝ)) : Ω :=
  streamOutput (arSplitOnceAcceptEvent d₁ d₂ h₁ h₂ h₁₂)
    (fun q ↦ combine (arOutput d₁ h₁ q.1) (arOutput d₂ h₂ q.2.1)) (combine d₁ d₂) s

private lemma measurable_arOutput_local {Ω : Type*} [MeasurableSpace Ω] (default : Ω)
    {h : Ω → ℝ} (hh : Measurable h) : Measurable (arOutput default h) := by
  have heq : arOutput default h = streamOutput (arAcceptEvent h) Prod.fst default :=
    funext (arOutput_def default h)
  rw [heq]
  exact measurable_streamOutput (measurableSet_arAcceptEvent hh) measurable_fst default

private lemma measurable_arCallCount_local {Ω : Type*} [MeasurableSpace Ω]
    {h : Ω → ℝ} (hh : Measurable h) : Measurable (arCallCount h) := by
  have heq : arCallCount h = streamStopCount (arAcceptEvent h) :=
    funext (arCallCount_def h)
  rw [heq]
  exact measurable_streamStopCount (measurableSet_arAcceptEvent hh)

theorem measurableSet_arSplitOnceAcceptEvent {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (d₁ : Ω₁) (d₂ : Ω₂)
    {h₁ : Ω₁ → ℝ} {h₂ : Ω₂ → ℝ} {h₁₂ : Ω₁ → Ω₂ → ℝ}
    (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) (hh₁₂ : Measurable (Function.uncurry h₁₂)) :
    MeasurableSet (arSplitOnceAcceptEvent d₁ d₂ h₁ h₂ h₁₂) := by
  have hm_pair : Measurable fun q : (ℕ → Ω₁ × ℝ) × ((ℕ → Ω₂ × ℝ) × ℝ) ↦
      (arOutput d₁ h₁ q.1, arOutput d₂ h₂ q.2.1) :=
    ((measurable_arOutput_local d₁ hh₁).comp measurable_fst).prodMk
      ((measurable_arOutput_local d₂ hh₂).comp (measurable_fst.comp measurable_snd))
  exact measurableSet_le (measurable_snd.comp measurable_snd) (hh₁₂.comp hm_pair)

private lemma map_pair_arSplitOnceTrialMeasure {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (d₁ : Ω₁) (d₂ : Ω₂)
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁] (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂]
    {h₁ : Ω₁ → ℝ} {h₂ : Ω₂ → ℝ}
    (hh₁ : Measurable h₁) (hh₁0 : ∀ x₁, 0 ≤ h₁ x₁) (hh₁1 : ∀ x₁, h₁ x₁ ≤ 1)
    (hp₁ : 0 < ∫ x₁, h₁ x₁ ∂μ₁)
    (hh₂ : Measurable h₂) (hh₂0 : ∀ x₂, 0 ≤ h₂ x₂) (hh₂1 : ∀ x₂, h₂ x₂ ≤ 1)
    (hp₂ : 0 < ∫ x₂, h₂ x₂ ∂μ₂) :
    (arSplitOnceTrialMeasure μ₁ μ₂).map
        (fun q : (ℕ → Ω₁ × ℝ) × ((ℕ → Ω₂ × ℝ) × ℝ) ↦
          ((arOutput d₁ h₁ q.1, arOutput d₂ h₂ q.2.1), q.2.2)) =
      ((ProbabilityTheory.rejectionTargetMeasure μ₁ h₁).prod
        (ProbabilityTheory.rejectionTargetMeasure μ₂ h₂)).prod
        (TauCeti.Probability.uniformMeasure 0 1) := by
  have : IsProbabilityMeasure (ProbabilityTheory.rejectionTargetMeasure μ₁ h₁) :=
    isProbabilityMeasure_rejectionTargetMeasure_of_bounds μ₁ hh₁ hh₁0 hh₁1 hp₁
  have : IsProbabilityMeasure (ProbabilityTheory.rejectionTargetMeasure μ₂ h₂) :=
    isProbabilityMeasure_rejectionTargetMeasure_of_bounds μ₂ hh₂ hh₂0 hh₂1 hp₂
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  let f₁ : (ℕ → Ω₁ × ℝ) → Ω₁ := arOutput d₁ h₁
  let f₂ : (ℕ → Ω₂ × ℝ) × ℝ → Ω₂ × ℝ := fun r ↦ (arOutput d₂ h₂ r.1, r.2)
  have hf₁ : Measurable f₁ := measurable_arOutput_local d₁ hh₁
  have hf₂ : Measurable f₂ :=
    ((measurable_arOutput_local d₂ hh₂).comp measurable_fst).prodMk measurable_snd
  have hassoc : (fun q : (ℕ → Ω₁ × ℝ) × ((ℕ → Ω₂ × ℝ) × ℝ) ↦
        ((arOutput d₁ h₁ q.1, arOutput d₂ h₂ q.2.1), q.2.2)) =
      (fun p : Ω₁ × (Ω₂ × ℝ) ↦ ((p.1, p.2.1), p.2.2)) ∘ Prod.map f₁ f₂ := rfl
  rw [arSplitOnceTrialMeasure_def, hassoc,
    ← Measure.map_map (by fun_prop) (hf₁.prodMap hf₂),
    ← Measure.map_prod_map (arStreamMeasure μ₁)
      ((arStreamMeasure μ₂).prod (TauCeti.Probability.uniformMeasure 0 1)) hf₁ hf₂,
    map_arOutput_arStreamMeasure d₁ hh₁ hh₁0 hh₁1 hp₁]
  have hf₂_map : ((arStreamMeasure μ₂).prod (TauCeti.Probability.uniformMeasure 0 1)).map f₂ =
      (ProbabilityTheory.rejectionTargetMeasure μ₂ h₂).prod
        (TauCeti.Probability.uniformMeasure 0 1) := by
    have hrew : f₂ = Prod.map (arOutput d₂ h₂) id := rfl
    rw [hrew, ← Measure.map_prod_map (arStreamMeasure μ₂)
        (TauCeti.Probability.uniformMeasure 0 1)
        (measurable_arOutput_local d₂ hh₂) measurable_id,
      map_arOutput_arStreamMeasure d₂ hh₂ hh₂0 hh₂1 hp₂, Measure.map_id]
  rw [hf₂_map]
  ext E hE
  rw [Measure.map_apply (by fun_prop) hE, Measure.prod_apply hE,
    Measure.prod_apply (hE.preimage (by fun_prop))]
  rw [lintegral_prod _ (measurable_measure_prodMk_left hE).aemeasurable]
  congr 1; ext x₁
  have hE1 :
      MeasurableSet (Prod.mk x₁ ⁻¹' (fun p : Ω₁ × (Ω₂ × ℝ) ↦ ((p.1, p.2.1), p.2.2)) ⁻¹' E) :=
    (hE.preimage (by fun_prop)).preimage (measurable_const.prodMk measurable_id)
  rw [Measure.prod_apply hE1]
  rfl

/-- Single-trial acceptance probability of `AR-split-once` equals $p_3$ (Eq. 208). -/
theorem arSplitOnceTrialMeasure_real_accept_eq {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (d₁ : Ω₁) (d₂ : Ω₂)
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁] (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂]
    {h₁ : Ω₁ → ℝ} {h₂ : Ω₂ → ℝ} {h₁₂ : Ω₁ → Ω₂ → ℝ}
    (hh₁ : Measurable h₁) (hh₁0 : ∀ x₁, 0 ≤ h₁ x₁) (hh₁1 : ∀ x₁, h₁ x₁ ≤ 1)
    (hp₁ : 0 < ∫ x₁, h₁ x₁ ∂μ₁)
    (hh₂ : Measurable h₂) (hh₂0 : ∀ x₂, 0 ≤ h₂ x₂) (hh₂1 : ∀ x₂, h₂ x₂ ≤ 1)
    (hp₂ : 0 < ∫ x₂, h₂ x₂ ∂μ₂)
    (hh₁₂ : Measurable (Function.uncurry h₁₂))
    (hh₁₂0 : ∀ x₁ x₂, 0 ≤ h₁₂ x₁ x₂) (hh₁₂1 : ∀ x₁ x₂, h₁₂ x₁ x₂ ≤ 1) :
    (arSplitOnceTrialMeasure μ₁ μ₂).real (arSplitOnceAcceptEvent d₁ d₂ h₁ h₂ h₁₂) =
      ∫ q : Ω₁ × Ω₂, h₁₂ q.1 q.2
        ∂((ProbabilityTheory.rejectionTargetMeasure μ₁ h₁).prod
          (ProbabilityTheory.rejectionTargetMeasure μ₂ h₂)) := by
  have : IsProbabilityMeasure (ProbabilityTheory.rejectionTargetMeasure μ₁ h₁) :=
    isProbabilityMeasure_rejectionTargetMeasure_of_bounds μ₁ hh₁ hh₁0 hh₁1 hp₁
  have : IsProbabilityMeasure (ProbabilityTheory.rejectionTargetMeasure μ₂ h₂) :=
    isProbabilityMeasure_rejectionTargetMeasure_of_bounds μ₂ hh₂ hh₂0 hh₂1 hp₂
  let π₁₂ := (ProbabilityTheory.rejectionTargetMeasure μ₁ h₁).prod
    (ProbabilityTheory.rejectionTargetMeasure μ₂ h₂)
  let Φ : (ℕ → Ω₁ × ℝ) × ((ℕ → Ω₂ × ℝ) × ℝ) → (Ω₁ × Ω₂) × ℝ :=
    fun q ↦ ((arOutput d₁ h₁ q.1, arOutput d₂ h₂ q.2.1), q.2.2)
  have hΦ : Measurable Φ :=
    (((measurable_arOutput_local d₁ hh₁).comp measurable_fst).prodMk
      ((measurable_arOutput_local d₂ hh₂).comp (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd)
  have hpre :
      arSplitOnceAcceptEvent d₁ d₂ h₁ h₂ h₁₂ = Φ ⁻¹' arAcceptEvent (Function.uncurry h₁₂) := rfl
  rw [hpre, Measure.real, ← Measure.map_apply hΦ (measurableSet_arAcceptEvent hh₁₂),
    ← Measure.real,
    map_pair_arSplitOnceTrialMeasure d₁ d₂ μ₁ μ₂ hh₁ hh₁0 hh₁1 hp₁ hh₂ hh₂0 hh₂1 hp₂]
  exact arTrialMeasure_real_accept_eq π₁₂ hh₁₂ (fun q ↦ hh₁₂0 q.1 q.2) (fun q ↦ hh₁₂1 q.1 q.2)

/-- Conditional on outer acceptance, the pair $(X_1, X_2)$ produced by `AR-split-once` has the
exact joint normalized target law
`rejectionTargetMeasure (μ₁.prod μ₂) (splitProductDensity ...)`. -/
theorem cond_arSplitOnceTrialMeasure_map_pair {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (d₁ : Ω₁) (d₂ : Ω₂)
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁] (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂]
    {h₁ : Ω₁ → ℝ} {h₂ : Ω₂ → ℝ} {h₁₂ : Ω₁ → Ω₂ → ℝ}
    (hh₁ : Measurable h₁) (hh₁0 : ∀ x₁, 0 ≤ h₁ x₁) (hh₁1 : ∀ x₁, h₁ x₁ ≤ 1)
    (hp₁ : 0 < ∫ x₁, h₁ x₁ ∂μ₁)
    (hh₂ : Measurable h₂) (hh₂0 : ∀ x₂, 0 ≤ h₂ x₂) (hh₂1 : ∀ x₂, h₂ x₂ ≤ 1)
    (hp₂ : 0 < ∫ x₂, h₂ x₂ ∂μ₂)
    (hh₁₂ : Measurable (Function.uncurry h₁₂))
    (hh₁₂0 : ∀ x₁ x₂, 0 ≤ h₁₂ x₁ x₂) (hh₁₂1 : ∀ x₁ x₂, h₁₂ x₁ x₂ ≤ 1)
    (hp₃ : 0 < ∫ q : Ω₁ × Ω₂, h₁₂ q.1 q.2
      ∂((ProbabilityTheory.rejectionTargetMeasure μ₁ h₁).prod
        (ProbabilityTheory.rejectionTargetMeasure μ₂ h₂))) :
    ((arSplitOnceTrialMeasure μ₁ μ₂)[|arSplitOnceAcceptEvent d₁ d₂ h₁ h₂ h₁₂]).map
        (fun q : (ℕ → Ω₁ × ℝ) × ((ℕ → Ω₂ × ℝ) × ℝ) ↦
          (arOutput d₁ h₁ q.1, arOutput d₂ h₂ q.2.1)) =
      ProbabilityTheory.rejectionTargetMeasure (μ₁.prod μ₂) (splitProductDensity h₁ h₂ h₁₂) := by
  have : IsProbabilityMeasure (ProbabilityTheory.rejectionTargetMeasure μ₁ h₁) :=
    isProbabilityMeasure_rejectionTargetMeasure_of_bounds μ₁ hh₁ hh₁0 hh₁1 hp₁
  have : IsProbabilityMeasure (ProbabilityTheory.rejectionTargetMeasure μ₂ h₂) :=
    isProbabilityMeasure_rejectionTargetMeasure_of_bounds μ₂ hh₂ hh₂0 hh₂1 hp₂
  have hZ_pos : 0 < ∫ q : Ω₁ × Ω₂, splitProductDensity h₁ h₂ h₁₂ q ∂(μ₁.prod μ₂) := by
    rw [integral_splitProductDensity_eq μ₁ μ₂ hh₁ hh₁0 hh₁1 hp₁ hh₂ hh₂0 hh₂1 hp₂
      hh₁₂ hh₁₂0 hh₁₂1]
    exact mul_pos (mul_pos hp₁ hp₂) hp₃
  have : IsProbabilityMeasure
      (ProbabilityTheory.rejectionTargetMeasure (μ₁.prod μ₂) (splitProductDensity h₁ h₂ h₁₂)) :=
    isProbabilityMeasure_rejectionTargetMeasure_of_bounds (μ₁.prod μ₂)
      (measurable_splitProductDensity hh₁ hh₂ hh₁₂)
      (splitProductDensity_nonneg hh₁0 hh₂0 hh₁₂0)
      (splitProductDensity_le_one hh₁0 hh₁1 hh₂0 hh₂1 hh₁₂1) hZ_pos
  let π₁₂ := (ProbabilityTheory.rejectionTargetMeasure μ₁ h₁).prod
    (ProbabilityTheory.rejectionTargetMeasure μ₂ h₂)
  let Φ : (ℕ → Ω₁ × ℝ) × ((ℕ → Ω₂ × ℝ) × ℝ) → (Ω₁ × Ω₂) × ℝ :=
    fun q ↦ ((arOutput d₁ h₁ q.1, arOutput d₂ h₂ q.2.1), q.2.2)
  have hΦ : Measurable Φ :=
    (((measurable_arOutput_local d₁ hh₁).comp measurable_fst).prodMk
      ((measurable_arOutput_local d₂ hh₂).comp (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd)
  have hpre :
      arSplitOnceAcceptEvent d₁ d₂ h₁ h₂ h₁₂ = Φ ⁻¹' arAcceptEvent (Function.uncurry h₁₂) := rfl
  have hcond_map : ((arSplitOnceTrialMeasure μ₁ μ₂)[|arSplitOnceAcceptEvent d₁ d₂ h₁ h₂ h₁₂]).map
        (fun q ↦ (arOutput d₁ h₁ q.1, arOutput d₂ h₂ q.2.1)) =
      (arTrialMeasure π₁₂)[|arAcceptEvent (Function.uncurry h₁₂)].map Prod.fst := by
    ext B hB
    have hm_pair : Measurable fun q : (ℕ → Ω₁ × ℝ) × ((ℕ → Ω₂ × ℝ) × ℝ) ↦
        (arOutput d₁ h₁ q.1, arOutput d₂ h₂ q.2.1) := measurable_fst.comp hΦ
    rw [Measure.map_apply hm_pair hB, Measure.map_apply measurable_fst hB,
      cond_apply' (hm_pair hB), cond_apply' (measurable_fst hB)]
    have hpre1 : arSplitOnceAcceptEvent d₁ d₂ h₁ h₂ h₁₂ ∩
          (fun q ↦ (arOutput d₁ h₁ q.1, arOutput d₂ h₂ q.2.1)) ⁻¹' B =
        Φ ⁻¹' (arAcceptEvent (Function.uncurry h₁₂) ∩ Prod.fst ⁻¹' B) := by ext q; simp [Φ, hpre]
    rw [hpre1, hpre, ← Measure.map_apply hΦ (measurableSet_arAcceptEvent hh₁₂),
      ← Measure.map_apply hΦ ((measurableSet_arAcceptEvent hh₁₂).inter (measurable_fst hB)),
      map_pair_arSplitOnceTrialMeasure d₁ d₂ μ₁ μ₂ hh₁ hh₁0 hh₁1 hp₁ hh₂ hh₂0 hh₂1 hp₂]
    rfl
  rw [hcond_map,
    cond_arTrialMeasure_map_fst π₁₂ hh₁₂ (fun q ↦ hh₁₂0 q.1 q.2) (fun q ↦ hh₁₂1 q.1 q.2)]
  ext B hB
  rw [ProbabilityTheory.rejectionTargetMeasure_apply π₁₂ _ hB,
    ProbabilityTheory.rejectionTargetMeasure_apply (μ₁.prod μ₂) _ hB]
  have habs_g : (fun q : Ω₁ × Ω₂ ↦ ENNReal.ofReal |Function.uncurry h₁₂ q|) =
      fun q ↦ ENNReal.ofReal (h₁₂ q.1 q.2) :=
    funext fun q ↦ by rw [Function.uncurry_apply_pair, abs_of_nonneg (hh₁₂0 q.1 q.2)]
  have habs_sp : (fun q : Ω₁ × Ω₂ ↦ ENNReal.ofReal |splitProductDensity h₁ h₂ h₁₂ q|) =
      fun q ↦ ENNReal.ofReal (h₁ q.1) * ENNReal.ofReal (h₂ q.2) * ENNReal.ofReal (h₁₂ q.1 q.2) :=
    funext fun q ↦ by
      rw [abs_of_nonneg (splitProductDensity_nonneg hh₁0 hh₂0 hh₁₂0 q), splitProductDensity_def,
        ENNReal.ofReal_mul (mul_nonneg (hh₁0 q.1) (hh₂0 q.2)), ENNReal.ofReal_mul (hh₁0 q.1)]
  rw [habs_g, habs_sp]
  have hden := lintegral_prod_rejectionTargetMeasure_eq μ₁ μ₂ hh₁ hh₁0 hh₁1 hp₁ hh₂ hh₂0 hh₂1 hp₂
    (g := fun q : Ω₁ × Ω₂ ↦ ENNReal.ofReal (h₁₂ q.1 q.2)) (by fun_prop)
  have hnum_ind : (∫⁻ q in B, ENNReal.ofReal (h₁₂ q.1 q.2) ∂π₁₂) =
      ∫⁻ q : Ω₁ × Ω₂, B.indicator (fun q ↦ ENNReal.ofReal (h₁₂ q.1 q.2)) q ∂π₁₂ :=
    (lintegral_indicator hB _).symm
  have hnum := lintegral_prod_rejectionTargetMeasure_eq μ₁ μ₂ hh₁ hh₁0 hh₁1 hp₁ hh₂ hh₂0 hh₂1 hp₂
    (g := B.indicator (fun q : Ω₁ × Ω₂ ↦ ENNReal.ofReal (h₁₂ q.1 q.2)))
    (Measurable.indicator (by fun_prop) hB)
  have hnum_rhs : (∫⁻ q : Ω₁ × Ω₂, ENNReal.ofReal (h₁ q.1) * ENNReal.ofReal (h₂ q.2) *
        B.indicator (fun q ↦ ENNReal.ofReal (h₁₂ q.1 q.2)) q ∂(μ₁.prod μ₂)) =
      ∫⁻ q in B, ENNReal.ofReal (h₁ q.1) * ENNReal.ofReal (h₂ q.2) *
        ENNReal.ofReal (h₁₂ q.1 q.2) ∂(μ₁.prod μ₂) := by
    rw [← lintegral_indicator hB]
    congr 1; ext q; by_cases hq : q ∈ B <;> simp [hq]
  rw [hden, hnum_ind, hnum, hnum_rhs]
  set c : ℝ≥0∞ := ENNReal.ofReal ((∫ x₁, h₁ x₁ ∂μ₁) * (∫ x₂, h₂ x₂ ∂μ₂))
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hp₁ hp₂)).ne'
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc_inv0 : c⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hctop
  have hc_inv_top : c⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hc0
  calc (c⁻¹ * ∫⁻ q : Ω₁ × Ω₂, ENNReal.ofReal (h₁ q.1) * ENNReal.ofReal (h₂ q.2) *
          ENNReal.ofReal (h₁₂ q.1 q.2) ∂(μ₁.prod μ₂))⁻¹ *
        (c⁻¹ * ∫⁻ q in B, ENNReal.ofReal (h₁ q.1) * ENNReal.ofReal (h₂ q.2) *
          ENNReal.ofReal (h₁₂ q.1 q.2) ∂(μ₁.prod μ₂))
      = (c * (∫⁻ q : Ω₁ × Ω₂, ENNReal.ofReal (h₁ q.1) * ENNReal.ofReal (h₂ q.2) *
          ENNReal.ofReal (h₁₂ q.1 q.2) ∂(μ₁.prod μ₂))⁻¹) *
        (c⁻¹ * ∫⁻ q in B, ENNReal.ofReal (h₁ q.1) * ENNReal.ofReal (h₂ q.2) *
          ENNReal.ofReal (h₁₂ q.1 q.2) ∂(μ₁.prod μ₂)) := by
          rw [ENNReal.mul_inv (Or.inl hc_inv0) (Or.inl hc_inv_top), inv_inv]
    _ = (c * c⁻¹) * ((∫⁻ q : Ω₁ × Ω₂, ENNReal.ofReal (h₁ q.1) * ENNReal.ofReal (h₂ q.2) *
          ENNReal.ofReal (h₁₂ q.1 q.2) ∂(μ₁.prod μ₂))⁻¹ *
        ∫⁻ q in B, ENNReal.ofReal (h₁ q.1) * ENNReal.ofReal (h₂ q.2) *
          ENNReal.ofReal (h₁₂ q.1 q.2) ∂(μ₁.prod μ₂)) := by ring
    _ = 1 * ((∫⁻ q : Ω₁ × Ω₂, ENNReal.ofReal (h₁ q.1) * ENNReal.ofReal (h₂ q.2) *
          ENNReal.ofReal (h₁₂ q.1 q.2) ∂(μ₁.prod μ₂))⁻¹ *
        ∫⁻ q in B, ENNReal.ofReal (h₁ q.1) * ENNReal.ofReal (h₂ q.2) *
          ENNReal.ofReal (h₁₂ q.1 q.2) ∂(μ₁.prod μ₂)) := by
          rw [ENNReal.mul_inv_cancel hc0 hctop]
    _ = (∫⁻ q : Ω₁ × Ω₂, ENNReal.ofReal (h₁ q.1) * ENNReal.ofReal (h₂ q.2) *
          ENNReal.ofReal (h₁₂ q.1 q.2) ∂(μ₁.prod μ₂))⁻¹ *
        ∫⁻ q in B, ENNReal.ofReal (h₁ q.1) * ENNReal.ofReal (h₂ q.2) *
          ENNReal.ofReal (h₁₂ q.1 q.2) ∂(μ₁.prod μ₂) := one_mul _

/-- Lemma 2 (termination): when $Z_h > 0$, `AR-split-once` terminates in finite time with
probability 1. -/
theorem ae_terminates_arSplitOnce {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (d₁ : Ω₁) (d₂ : Ω₂)
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁] (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂]
    {h₁ : Ω₁ → ℝ} {h₂ : Ω₂ → ℝ} {h₁₂ : Ω₁ → Ω₂ → ℝ}
    (hh₁ : Measurable h₁) (hh₁0 : ∀ x₁, 0 ≤ h₁ x₁) (hh₁1 : ∀ x₁, h₁ x₁ ≤ 1)
    (hh₂ : Measurable h₂) (hh₂0 : ∀ x₂, 0 ≤ h₂ x₂) (hh₂1 : ∀ x₂, h₂ x₂ ≤ 1)
    (hh₁₂ : Measurable (Function.uncurry h₁₂))
    (hh₁₂0 : ∀ x₁ x₂, 0 ≤ h₁₂ x₁ x₂) (hh₁₂1 : ∀ x₁ x₂, h₁₂ x₁ x₂ ≤ 1)
    (hZ : 0 < ∫ q : Ω₁ × Ω₂, splitProductDensity h₁ h₂ h₁₂ q ∂(μ₁.prod μ₂)) :
    ∀ᵐ s ∂arSplitOnceStreamMeasure μ₁ μ₂,
      ∃ k : ℕ, s k ∈ arSplitOnceAcceptEvent d₁ d₂ h₁ h₂ h₁₂ := by
  obtain ⟨hp₁, hp₂, hp₃⟩ := pos_factors_of_integral_splitProductDensity_pos μ₁ μ₂
    hh₁ hh₁0 hh₁1 hh₂ hh₂0 hh₂1 hh₁₂ hh₁₂0 hh₁₂1 hZ
  refine ae_streamTerminates (measurableSet_arSplitOnceAcceptEvent d₁ d₂ hh₁ hh₂ hh₁₂) ?_
  rwa [arSplitOnceTrialMeasure_real_accept_eq d₁ d₂ μ₁ μ₂ hh₁ hh₁0 hh₁1 hp₁ hh₂ hh₂0 hh₂1 hp₂
    hh₁₂ hh₁₂0 hh₁₂1]

/-- Lemma 2 (outer call expectation, line 197): the expected number of calls to `AR-split-once`
is $1 / p_3$. -/
theorem integral_arSplitOnceCallCount_eq_inv {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (d₁ : Ω₁) (d₂ : Ω₂)
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁] (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂]
    {h₁ : Ω₁ → ℝ} {h₂ : Ω₂ → ℝ} {h₁₂ : Ω₁ → Ω₂ → ℝ}
    (hh₁ : Measurable h₁) (hh₁0 : ∀ x₁, 0 ≤ h₁ x₁) (hh₁1 : ∀ x₁, h₁ x₁ ≤ 1)
    (hh₂ : Measurable h₂) (hh₂0 : ∀ x₂, 0 ≤ h₂ x₂) (hh₂1 : ∀ x₂, h₂ x₂ ≤ 1)
    (hh₁₂ : Measurable (Function.uncurry h₁₂))
    (hh₁₂0 : ∀ x₁ x₂, 0 ≤ h₁₂ x₁ x₂) (hh₁₂1 : ∀ x₁ x₂, h₁₂ x₁ x₂ ≤ 1)
    (hZ : 0 < ∫ q : Ω₁ × Ω₂, splitProductDensity h₁ h₂ h₁₂ q ∂(μ₁.prod μ₂)) :
    ∫ s, (arSplitOnceCallCount d₁ d₂ h₁ h₂ h₁₂ s : ℝ) ∂(arSplitOnceStreamMeasure μ₁ μ₂) =
      (∫ q : Ω₁ × Ω₂, h₁₂ q.1 q.2
        ∂((ProbabilityTheory.rejectionTargetMeasure μ₁ h₁).prod
          (ProbabilityTheory.rejectionTargetMeasure μ₂ h₂)))⁻¹ := by
  obtain ⟨hp₁, hp₂, hp₃⟩ := pos_factors_of_integral_splitProductDensity_pos μ₁ μ₂
    hh₁ hh₁0 hh₁1 hh₂ hh₂0 hh₂1 hh₁₂ hh₁₂0 hh₁₂1 hZ
  have hacc_eq := arSplitOnceTrialMeasure_real_accept_eq d₁ d₂ μ₁ μ₂
    hh₁ hh₁0 hh₁1 hp₁ hh₂ hh₂0 hh₂1 hp₂ hh₁₂ hh₁₂0 hh₁₂1
  simp_rw [arSplitOnceCallCount]
  rw [arSplitOnceStreamMeasure,
    integral_streamStopCount _ (measurableSet_arSplitOnceAcceptEvent d₁ d₂ hh₁ hh₂ hh₁₂)
      (hacc_eq.symm ▸ hp₃), hacc_eq]

/-- Equation (239) (Section 2.1): the expected total number of base draws of $X$ sampled in
`AR-split-once` equals $\left(\frac{1}{p_1} + \frac{1}{p_2}\right) \frac{1}{p_3}$. -/
theorem integral_arSplitOnceTotalDraws_eq {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (d₁ : Ω₁) (d₂ : Ω₂)
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁] (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂]
    {h₁ : Ω₁ → ℝ} {h₂ : Ω₂ → ℝ} {h₁₂ : Ω₁ → Ω₂ → ℝ}
    (hh₁ : Measurable h₁) (hh₁0 : ∀ x₁, 0 ≤ h₁ x₁) (hh₁1 : ∀ x₁, h₁ x₁ ≤ 1)
    (hh₂ : Measurable h₂) (hh₂0 : ∀ x₂, 0 ≤ h₂ x₂) (hh₂1 : ∀ x₂, h₂ x₂ ≤ 1)
    (hh₁₂ : Measurable (Function.uncurry h₁₂))
    (hh₁₂0 : ∀ x₁ x₂, 0 ≤ h₁₂ x₁ x₂) (hh₁₂1 : ∀ x₁ x₂, h₁₂ x₁ x₂ ≤ 1)
    (hZ : 0 < ∫ q : Ω₁ × Ω₂, splitProductDensity h₁ h₂ h₁₂ q ∂(μ₁.prod μ₂)) :
    ∫ s, (arSplitOnceTotalDraws d₁ d₂ h₁ h₂ h₁₂ s : ℝ) ∂(arSplitOnceStreamMeasure μ₁ μ₂) =
      ((∫ x₁, h₁ x₁ ∂μ₁)⁻¹ + (∫ x₂, h₂ x₂ ∂μ₂)⁻¹) *
        (∫ q : Ω₁ × Ω₂, h₁₂ q.1 q.2
          ∂((ProbabilityTheory.rejectionTargetMeasure μ₁ h₁).prod
            (ProbabilityTheory.rejectionTargetMeasure μ₂ h₂)))⁻¹ := by
  obtain ⟨hp₁, hp₂, hp₃⟩ := pos_factors_of_integral_splitProductDensity_pos μ₁ μ₂
    hh₁ hh₁0 hh₁1 hh₂ hh₂0 hh₂1 hh₁₂ hh₁₂0 hh₁₂1 hZ
  have hacc_eq := arSplitOnceTrialMeasure_real_accept_eq d₁ d₂ μ₁ μ₂
    hh₁ hh₁0 hh₁1 hp₁ hh₂ hh₂0 hh₂1 hp₂ hh₁₂ hh₁₂0 hh₁₂1
  have hcost_meas : Measurable (arSplitOnceTrialDraws h₁ h₂) :=
    ((measurable_arCallCount_local hh₁).comp measurable_fst).add
      ((measurable_arCallCount_local hh₂).comp (measurable_fst.comp measurable_snd))
  have hm1 : (arSplitOnceTrialMeasure μ₁ μ₂).map Prod.fst = arStreamMeasure μ₁ := by
    rw [arSplitOnceTrialMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]
  have hm2 : (arSplitOnceTrialMeasure μ₁ μ₂).map (Prod.fst ∘ Prod.snd) = arStreamMeasure μ₂ := by
    rw [arSplitOnceTrialMeasure_def, ← Measure.map_map measurable_fst measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  have hint1 : Integrable (fun q : (ℕ → Ω₁ × ℝ) × ((ℕ → Ω₂ × ℝ) × ℝ) ↦
      (arCallCount h₁ q.1 : ℝ)) (arSplitOnceTrialMeasure μ₁ μ₂) :=
    (hm1 ▸ integrable_arCallCount μ₁ hh₁ hh₁0 hh₁1 hp₁).comp_measurable measurable_fst
  have hint2 : Integrable (fun q : (ℕ → Ω₁ × ℝ) × ((ℕ → Ω₂ × ℝ) × ℝ) ↦
      (arCallCount h₂ q.2.1 : ℝ)) (arSplitOnceTrialMeasure μ₁ μ₂) :=
    (hm2 ▸ integrable_arCallCount μ₂ hh₂ hh₂0 hh₂1 hp₂).comp_measurable
      (measurable_fst.comp measurable_snd)
  have hint_draws : Integrable (fun q ↦ (arSplitOnceTrialDraws h₁ h₂ q : ℝ))
      (arSplitOnceTrialMeasure μ₁ μ₂) := by
    have hfun : (fun q ↦ (arSplitOnceTrialDraws h₁ h₂ q : ℝ)) =
        fun q ↦ (arCallCount h₁ q.1 : ℝ) + (arCallCount h₂ q.2.1 : ℝ) :=
      funext fun q ↦ by simp [arSplitOnceTrialDraws_def]
    rw [hfun]; exact hint1.add hint2
  have hcost := (integrable_and_integral_streamTotalCost (arSplitOnceTrialMeasure μ₁ μ₂)
    (measurableSet_arSplitOnceAcceptEvent d₁ d₂ hh₁ hh₂ hh₁₂) (hacc_eq.symm ▸ hp₃)
    hcost_meas hint_draws).2
  have hfun : (fun q ↦ (arSplitOnceTrialDraws h₁ h₂ q : ℝ)) =
      fun q ↦ (arCallCount h₁ q.1 : ℝ) + (arCallCount h₂ q.2.1 : ℝ) :=
    funext fun q ↦ by simp [arSplitOnceTrialDraws_def]
  have heval1 : ∫ q : (ℕ → Ω₁ × ℝ) × ((ℕ → Ω₂ × ℝ) × ℝ), (arCallCount h₁ q.1 : ℝ)
      ∂(arSplitOnceTrialMeasure μ₁ μ₂) = (∫ x₁, h₁ x₁ ∂μ₁)⁻¹ := by
    calc ∫ q : (ℕ → Ω₁ × ℝ) × ((ℕ → Ω₂ × ℝ) × ℝ), (arCallCount h₁ q.1 : ℝ)
          ∂(arSplitOnceTrialMeasure μ₁ μ₂)
        = ∫ s : ℕ → Ω₁ × ℝ, (arCallCount h₁ s : ℝ)
            ∂((arSplitOnceTrialMeasure μ₁ μ₂).map Prod.fst) :=
          (integral_map measurable_fst.aemeasurable
            ((Measurable.of_discrete (f := Nat.cast)).comp
              (measurable_arCallCount_local hh₁)).aestronglyMeasurable).symm
      _ = ∫ s : ℕ → Ω₁ × ℝ, (arCallCount h₁ s : ℝ) ∂(arStreamMeasure μ₁) := by rw [hm1]
      _ = (∫ x₁, h₁ x₁ ∂μ₁)⁻¹ := integral_arCallCount_eq_inv μ₁ hh₁ hh₁0 hh₁1 hp₁
  have heval2 : ∫ q : (ℕ → Ω₁ × ℝ) × ((ℕ → Ω₂ × ℝ) × ℝ), (arCallCount h₂ q.2.1 : ℝ)
      ∂(arSplitOnceTrialMeasure μ₁ μ₂) = (∫ x₂, h₂ x₂ ∂μ₂)⁻¹ := by
    calc ∫ q : (ℕ → Ω₁ × ℝ) × ((ℕ → Ω₂ × ℝ) × ℝ), (arCallCount h₂ q.2.1 : ℝ)
          ∂(arSplitOnceTrialMeasure μ₁ μ₂)
        = ∫ s : ℕ → Ω₂ × ℝ, (arCallCount h₂ s : ℝ)
            ∂((arSplitOnceTrialMeasure μ₁ μ₂).map (Prod.fst ∘ Prod.snd)) :=
          (integral_map (measurable_fst.comp measurable_snd).aemeasurable
            ((Measurable.of_discrete (f := Nat.cast)).comp
              (measurable_arCallCount_local hh₂)).aestronglyMeasurable).symm
      _ = ∫ s : ℕ → Ω₂ × ℝ, (arCallCount h₂ s : ℝ) ∂(arStreamMeasure μ₂) := by rw [hm2]
      _ = (∫ x₂, h₂ x₂ ∂μ₂)⁻¹ := integral_arCallCount_eq_inv μ₂ hh₂ hh₂0 hh₂1 hp₂
  simp_rw [arSplitOnceTotalDraws]
  rw [arSplitOnceStreamMeasure, hcost, hacc_eq, hfun, integral_add hint1 hint2, heval1, heval2,
    mul_comm]

/-- Lemma 2 (local correctness, Eqs. 212–227): replacing the recursive call of `AR-split-once`
with an independent oracle draw from the target law yields the exact target law. -/
theorem arSplitOnce_local_correct {Ω₁ Ω₂ Ω : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω] (d₁ : Ω₁) (d₂ : Ω₂)
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁] (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂]
    {combine : Ω₁ → Ω₂ → Ω} (hcomb : Measurable (Function.uncurry combine))
    {h₁ : Ω₁ → ℝ} {h₂ : Ω₂ → ℝ} {h₁₂ : Ω₁ → Ω₂ → ℝ}
    (hh₁ : Measurable h₁) (hh₁0 : ∀ x₁, 0 ≤ h₁ x₁) (hh₁1 : ∀ x₁, h₁ x₁ ≤ 1)
    (hh₂ : Measurable h₂) (hh₂0 : ∀ x₂, 0 ≤ h₂ x₂) (hh₂1 : ∀ x₂, h₂ x₂ ≤ 1)
    (hh₁₂ : Measurable (Function.uncurry h₁₂))
    (hh₁₂0 : ∀ x₁ x₂, 0 ≤ h₁₂ x₁ x₂) (hh₁₂1 : ∀ x₁ x₂, h₁₂ x₁ x₂ ≤ 1)
    (hZ : 0 < ∫ q : Ω₁ × Ω₂, splitProductDensity h₁ h₂ h₁₂ q ∂(μ₁.prod μ₂)) :
    let π := (ProbabilityTheory.rejectionTargetMeasure (μ₁.prod μ₂)
      (splitProductDensity h₁ h₂ h₁₂)).map (Function.uncurry combine)
    ((arSplitOnceTrialMeasure μ₁ μ₂).prod π).map
        (fun q : ((ℕ → Ω₁ × ℝ) × ((ℕ → Ω₂ × ℝ) × ℝ)) × Ω ↦
          @ite _ (q.1 ∈ arSplitOnceAcceptEvent d₁ d₂ h₁ h₂ h₁₂) (Classical.propDecidable _)
            (combine (arOutput d₁ h₁ q.1.1) (arOutput d₂ h₂ q.1.2.1)) q.2) = π := by
  intro π
  obtain ⟨hp₁, hp₂, hp₃⟩ := pos_factors_of_integral_splitProductDensity_pos μ₁ μ₂
    hh₁ hh₁0 hh₁1 hh₂ hh₂0 hh₂1 hh₁₂ hh₁₂0 hh₁₂1 hZ
  have hZ_abs : 0 < ∫ q, |splitProductDensity h₁ h₂ h₁₂ q| ∂(μ₁.prod μ₂) := by
    rwa [integral_congr_ae (Filter.Eventually.of_forall fun q ↦
      abs_of_nonneg (splitProductDensity_nonneg hh₁0 hh₂0 hh₁₂0 q))]
  have hprob_tar : IsProbabilityMeasure (ProbabilityTheory.rejectionTargetMeasure (μ₁.prod μ₂)
      (splitProductDensity h₁ h₂ h₁₂)) :=
    ProbabilityTheory.isProbabilityMeasure_rejectionTargetMeasure
      (measurable_splitProductDensity hh₁ hh₂ hh₁₂)
      ⟨zero_lt_one, Filter.Eventually.of_forall fun q ↦ by
        rw [abs_of_nonneg (splitProductDensity_nonneg hh₁0 hh₂0 hh₁₂0 q)]
        exact splitProductDensity_le_one hh₁0 hh₁1 hh₂0 hh₂1 hh₁₂1 q⟩ hZ_abs
  have : IsProbabilityMeasure π :=
    ⟨by
      dsimp only [π]
      rw [Measure.map_apply hcomb MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hm_pair : Measurable fun q : (ℕ → Ω₁ × ℝ) × ((ℕ → Ω₂ × ℝ) × ℝ) ↦
      (arOutput d₁ h₁ q.1, arOutput d₂ h₂ q.2.1) :=
    ((measurable_arOutput_local d₁ hh₁).comp measurable_fst).prodMk
      ((measurable_arOutput_local d₂ hh₂).comp (measurable_fst.comp measurable_snd))
  have hout : Measurable fun q : (ℕ → Ω₁ × ℝ) × ((ℕ → Ω₂ × ℝ) × ℝ) ↦
      combine (arOutput d₁ h₁ q.1) (arOutput d₂ h₂ q.2.1) := hcomb.comp hm_pair
  have hacc_eq := arSplitOnceTrialMeasure_real_accept_eq d₁ d₂ μ₁ μ₂
    hh₁ hh₁0 hh₁1 hp₁ hh₂ hh₂0 hh₂1 hp₂ hh₁₂ hh₁₂0 hh₁₂1
  have hπ_eq : π = ((arSplitOnceTrialMeasure μ₁ μ₂)[|arSplitOnceAcceptEvent d₁ d₂ h₁ h₂ h₁₂]).map
      (fun q ↦ combine (arOutput d₁ h₁ q.1) (arOutput d₂ h₂ q.2.1)) := by
    dsimp only [π]
    rw [← cond_arSplitOnceTrialMeasure_map_pair d₁ d₂ μ₁ μ₂ hh₁ hh₁0 hh₁1 hp₁ hh₂ hh₂0 hh₂1 hp₂
      hh₁₂ hh₁₂0 hh₁₂1 hp₃, Measure.map_map hcomb hm_pair]
    rfl
  exact stream_local_correct (arSplitOnceTrialMeasure μ₁ μ₂)
    (measurableSet_arSplitOnceAcceptEvent d₁ d₂ hh₁ hh₂ hh₁₂) (hacc_eq.symm ▸ hp₃) hout hπ_eq

/-- Lemma 2 (exact output law): when $Z_h > 0$, the output of `AR-split-once` has the exact
normalized target distribution. -/
theorem map_arSplitOnceOutput_eq_rejectionTargetMeasure {Ω₁ Ω₂ Ω : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω] (d₁ : Ω₁) (d₂ : Ω₂)
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁] (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂]
    {combine : Ω₁ → Ω₂ → Ω} (hcomb : Measurable (Function.uncurry combine))
    {h₁ : Ω₁ → ℝ} {h₂ : Ω₂ → ℝ} {h₁₂ : Ω₁ → Ω₂ → ℝ}
    (hh₁ : Measurable h₁) (hh₁0 : ∀ x₁, 0 ≤ h₁ x₁) (hh₁1 : ∀ x₁, h₁ x₁ ≤ 1)
    (hh₂ : Measurable h₂) (hh₂0 : ∀ x₂, 0 ≤ h₂ x₂) (hh₂1 : ∀ x₂, h₂ x₂ ≤ 1)
    (hh₁₂ : Measurable (Function.uncurry h₁₂))
    (hh₁₂0 : ∀ x₁ x₂, 0 ≤ h₁₂ x₁ x₂) (hh₁₂1 : ∀ x₁ x₂, h₁₂ x₁ x₂ ≤ 1)
    (hZ : 0 < ∫ q : Ω₁ × Ω₂, splitProductDensity h₁ h₂ h₁₂ q ∂(μ₁.prod μ₂)) :
    (arSplitOnceStreamMeasure μ₁ μ₂).map (arSplitOnceOutput d₁ d₂ combine h₁ h₂ h₁₂) =
      (ProbabilityTheory.rejectionTargetMeasure (μ₁.prod μ₂)
        (splitProductDensity h₁ h₂ h₁₂)).map (Function.uncurry combine) := by
  obtain ⟨hp₁, hp₂, hp₃⟩ := pos_factors_of_integral_splitProductDensity_pos μ₁ μ₂
    hh₁ hh₁0 hh₁1 hh₂ hh₂0 hh₂1 hh₁₂ hh₁₂0 hh₁₂1 hZ
  have hm_pair : Measurable fun q : (ℕ → Ω₁ × ℝ) × ((ℕ → Ω₂ × ℝ) × ℝ) ↦
      (arOutput d₁ h₁ q.1, arOutput d₂ h₂ q.2.1) :=
    ((measurable_arOutput_local d₁ hh₁).comp measurable_fst).prodMk
      ((measurable_arOutput_local d₂ hh₂).comp (measurable_fst.comp measurable_snd))
  have hout : Measurable fun q : (ℕ → Ω₁ × ℝ) × ((ℕ → Ω₂ × ℝ) × ℝ) ↦
      combine (arOutput d₁ h₁ q.1) (arOutput d₂ h₂ q.2.1) := hcomb.comp hm_pair
  have hacc_eq := arSplitOnceTrialMeasure_real_accept_eq d₁ d₂ μ₁ μ₂
    hh₁ hh₁0 hh₁1 hp₁ hh₂ hh₂0 hh₂1 hp₂ hh₁₂ hh₁₂0 hh₁₂1
  have hout_eq : arSplitOnceOutput d₁ d₂ combine h₁ h₂ h₁₂ =
      streamOutput (arSplitOnceAcceptEvent d₁ d₂ h₁ h₂ h₁₂)
        (fun q ↦ combine (arOutput d₁ h₁ q.1) (arOutput d₂ h₂ q.2.1)) (combine d₁ d₂) := rfl
  rw [arSplitOnceStreamMeasure, hout_eq,
    map_streamOutput _ (measurableSet_arSplitOnceAcceptEvent d₁ d₂ hh₁ hh₂ hh₁₂)
      (hacc_eq.symm ▸ hp₃) hout (combine d₁ d₂),
    ← cond_arSplitOnceTrialMeasure_map_pair d₁ d₂ μ₁ μ₂ hh₁ hh₁0 hh₁1 hp₁ hh₂ hh₂0 hh₂1 hp₂
      hh₁₂ hh₁₂0 hh₁₂1 hp₃, Measure.map_map hcomb hm_pair]
  rfl

end SplitOnce

/-! ### 2. Huber's complexity recurrence and universal bound (Lemma 3, lines 266–304) -/

section ComplexityRecurrence

/-- Threshold predicate $p \ge \frac{3}{4}(1 - p)^i$ from Huber's induction (line 282). -/
def arStitchThreshold (i : ℕ) (p : ℝ) : Prop :=
  (3 / 4 : ℝ) * (1 - p) ^ i ≤ p

theorem arStitchThreshold_def (i : ℕ) (p : ℝ) :
    arStitchThreshold i p = ((3 / 4 : ℝ) * (1 - p) ^ i ≤ p) := rfl

/-- Explicit uniform upper bound $M_i$ on the expected number of draws at threshold level $i$. -/
def arStitchLevelBound : ℕ → ℝ
  | 0 => 4
  | 1 => 51
  | i + 2 =>
    let c : ℝ := 3 / (4 + 3 * ((i + 2 : ℕ) : ℝ))
    max ((1 + 2 * arStitchLevelBound (i + 1)) / c) ((1 + arStitchLevelBound (i + 1)) / c ^ 2)

theorem arStitchLevelBound_zero : arStitchLevelBound 0 = 4 := rfl

theorem arStitchLevelBound_nonneg (i : ℕ) : 0 ≤ arStitchLevelBound i := by
  cases i with
  | zero => simp [arStitchLevelBound_zero]
  | succ k =>
    cases k with
    | zero => dsimp only [arStitchLevelBound]; norm_num
    | succ m =>
      have ih := arStitchLevelBound_nonneg (m + 1)
      dsimp only [arStitchLevelBound]
      have hc : 0 < (3 : ℝ) / (4 + 3 * ((m + 2 : ℕ) : ℝ)) := by positivity
      exact le_max_of_le_left (div_nonneg (by linarith) hc.le)

/-- Any $p \le 1$ satisfying $p \ge \frac{3}{4}(1 - p)^i$ is bounded below by
$c_i = \frac{3}{4 + 3i} > 0$. -/
theorem arStitchThreshold_pos {i : ℕ} {p : ℝ} (hp1 : p ≤ 1)
    (hth : arStitchThreshold i p) :
    (3 : ℝ) / (4 + 3 * (i : ℝ)) ≤ p := by
  have hbern : 1 - (i : ℝ) * p ≤ (1 - p) ^ i := by
    have h1 : (-2 : ℝ) ≤ -p := by linarith
    simpa [sub_eq_add_neg] using one_add_mul_le_pow h1 i
  have hlin : (3 / 4 : ℝ) * (1 - (i : ℝ) * p) ≤ p :=
    (mul_le_mul_of_nonneg_left hbern (by norm_num)).trans hth
  have hden : 0 < (4 + 3 * (i : ℝ)) := by positivity
  rw [div_le_iff₀ hden]
  linarith

/-- For every $p \in (0, 1]$, there exists $i \in \mathbb{N}$ such that
$p \ge \frac{3}{4}(1 - p)^i$ (line 303). -/
theorem exists_arStitchThreshold {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ i : ℕ, arStitchThreshold i p := by
  have hlt : ‖1 - p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have htend : Tendsto (fun i : ℕ ↦ (3 / 4 : ℝ) * (1 - p) ^ i) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).const_mul (3 / 4 : ℝ)
  rw [Filter.tendsto_atTop'] at htend
  obtain ⟨i, hi⟩ := htend (Set.Iio p) (Iio_mem_nhds hp0)
  exact ⟨i, (hi i le_rfl).le⟩

/-- Base case $i = 0$ (Eqs. 278–280): if $p \ge 3/4$ and $w \le 1 + (1 - p)(3w)$, then $w \le 4$. -/
theorem arStitch_recurrence_base {p w : ℝ} (hp : 3 / 4 ≤ p) (hw0 : 0 ≤ w)
    (hrec : w ≤ 1 + (1 - p) * (3 * w)) : w ≤ 4 := by
  have h1p : 1 - p ≤ 1 / 4 := by linarith
  have hmul : (1 - p) * (3 * w) ≤ (1 / 4 : ℝ) * (3 * w) :=
    mul_le_mul_of_nonneg_right h1p (by linarith)
  linarith

/-- Inductive step $i \to i + 1$ ($i \ge 1$) of Huber's recurrence (lines 284–302):
for any $p \in (0, 1]$ with $p \ge \frac{3}{4}(1 - p)^{i + 1}$, if $p(T) = p_1 p_2 p_3 \ge p$
with $p_1, p_2, p_3 \in (0, 1]$, both child bounds $r_1, r_2 \le M_{i+1}$ hold (by structural
induction on the finite tree), and any child with acceptance probability
$\ge \frac{3}{4}(1 - p)^i$ has bound $\le M_i$ (by the outer induction hypothesis), then
$r_T \le M_{i+1}$. -/
theorem arStitch_recurrence_step {i : ℕ} (hi : 1 ≤ i) {p p₁ p₂ p₃ r_T r₁ r₂ : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hp₁0 : 0 < p₁) (hp₁1 : p₁ ≤ 1) (hp₂0 : 0 < p₂) (hp₂1 : p₂ ≤ 1)
    (hp₃0 : 0 < p₃) (hp₃1 : p₃ ≤ 1)
    (hp_le : p ≤ p₁ * p₂ * p₃)
    (hth : arStitchThreshold (i + 1) p)
    (hrT0 : 0 ≤ r_T) (hr₁0 : 0 ≤ r₁) (hr₂0 : 0 ≤ r₂)
    (hr₁_tree : r₁ ≤ arStitchLevelBound (i + 1))
    (hr₂_tree : r₂ ≤ arStitchLevelBound (i + 1))
    (hrec : r_T ≤ 1 + (1 - p₁ * p₂ * p₃) * (r₁ + r₂ + (1 - p₃) * r_T))
    (hIH₁ : (3 / 4 : ℝ) * (1 - p) ^ i ≤ p₁ → r₁ ≤ arStitchLevelBound i)
    (hIH₂ : (3 / 4 : ℝ) * (1 - p) ^ i ≤ p₂ → r₂ ≤ arStitchLevelBound i) :
    r_T ≤ arStitchLevelBound (i + 1) := by
  set pT := p₁ * p₂ * p₃
  set M := arStitchLevelBound i
  set M' := arStitchLevelBound (i + 1)
  have hM0 : 0 ≤ M := arStitchLevelBound_nonneg i
  have hM'0 : 0 ≤ M' := arStitchLevelBound_nonneg (i + 1)
  have hpT0 : 0 < pT := lt_of_lt_of_le hp0 hp_le
  have hpT1 : pT ≤ 1 := by
    calc p₁ * p₂ * p₃ ≤ (1 * 1) * 1 :=
          mul_le_mul (mul_le_mul hp₁1 hp₂1 hp₂0.le zero_le_one) hp₃1 hp₃0.le (by norm_num)
      _ = 1 := by norm_num
  have hc_le_p : (3 : ℝ) / (4 + 3 * ((i + 1 : ℕ) : ℝ)) ≤ p :=
    arStitchThreshold_pos hp1 hth
  set c : ℝ := 3 / (4 + 3 * ((i + 1 : ℕ) : ℝ))
  have hc0 : 0 < c := by dsimp only [c]; positivity
  have hpT_le_p₁ : pT ≤ p₁ := by
    calc pT = p₁ * (p₂ * p₃) := mul_assoc _ _ _
      _ ≤ p₁ * 1 := mul_le_mul_of_nonneg_left
          ((mul_le_mul hp₂1 hp₃1 hp₃0.le zero_le_one).trans_eq (mul_one 1)) hp₁0.le
      _ = p₁ := mul_one p₁
  have hpT_le_p₂ : pT ≤ p₂ := by
    calc pT = p₂ * (p₁ * p₃) := by ring
      _ ≤ p₂ * 1 := mul_le_mul_of_nonneg_left
          ((mul_le_mul hp₁1 hp₃1 hp₃0.le zero_le_one).trans_eq (mul_one 1)) hp₂0.le
      _ = p₂ := mul_one p₂
  have hrec_p : r_T ≤ 1 + (1 - p) * (r₁ + r₂ + (1 - p₃) * r_T) := by
    refine hrec.trans ?_
    have hnonneg : 0 ≤ r₁ + r₂ + (1 - p₃) * r_T := by nlinarith
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) hnonneg) 1
  have hM'_eq : M' = max ((1 + 2 * M) / c) ((1 + M) / c ^ 2) := by
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    rfl
  have hcase_both : (3 / 4 : ℝ) * (1 - p) ^ i ≤ p₁ → (3 / 4 : ℝ) * (1 - p) ^ i ≤ p₂ →
      r_T ≤ M' := fun h1 h2 ↦ by
    have hr1 : r₁ ≤ M := hIH₁ h1
    have hr2 : r₂ ≤ M := hIH₂ h2
    have hp_le_p₃ : p ≤ p₃ := by
      calc p ≤ pT := hp_le
        _ = (p₁ * p₂) * p₃ := rfl
        _ ≤ 1 * p₃ := mul_le_mul_of_nonneg_right
            ((mul_le_mul hp₁1 hp₂1 hp₂0.le zero_le_one).trans_eq (mul_one 1)) hp₃0.le
        _ = p₃ := one_mul p₃
    have hstep1 : r_T ≤ 1 + (1 - p) * (2 * M + (1 - p₃) * r_T) :=
      hrec_p.trans (by gcongr; linarith)
    have hcoeff : p ≤ 1 - (1 - p) * (1 - p₃) := by
      have : 1 - (1 - p) * (1 - p₃) = p + p₃ * (1 - p) := by ring
      rw [this]; nlinarith
    have hbound : p * r_T ≤ 1 + (1 - p) * (2 * M) := by nlinarith
    have hdiv : r_T ≤ (1 + (1 - p) * (2 * M)) / p := (le_div_iff₀ hp0).mpr (by linarith)
    have hnum_le : 1 + (1 - p) * (2 * M) ≤ 1 + 2 * M := by nlinarith
    have hdiv_c : (1 + (1 - p) * (2 * M)) / p ≤ (1 + 2 * M) / c :=
      div_le_div₀ (by linarith) hnum_le hc0 hc_le_p
    rw [hM'_eq]
    exact hdiv.trans (hdiv_c.trans (le_max_left _ _))
  have hcase_single : ((r₁ ≤ M ∧ r₂ ≤ M') ∨ (r₁ ≤ M' ∧ r₂ ≤ M)) → 1 - p < p₃ →
      r_T ≤ M' := fun hsplit hp₃_gt ↦ by
    have hsum : r₁ + r₂ ≤ M + M' := by
      rcases hsplit with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    have h1p3 : 1 - p₃ ≤ p := by linarith
    have hstep : r_T ≤ 1 + (1 - p) * (M + M' + p * r_T) := by
      refine hrec_p.trans ?_
      have hsub : r₁ + r₂ + (1 - p₃) * r_T ≤ M + M' + p * r_T := by nlinarith
      exact add_le_add_right (mul_le_mul_of_nonneg_left hsub (by linarith)) 1
    have hdiv_c : (1 + (1 - p) * M) / p ^ 2 ≤ M' := by
      have hnum_le : 1 + (1 - p) * M ≤ 1 + M := by nlinarith
      have hle : (1 + (1 - p) * M) / p ^ 2 ≤ (1 + M) / c ^ 2 :=
        div_le_div₀ (by linarith) hnum_le (sq_pos_of_pos hc0)
          (sq_le_sq.mpr (by rw [abs_of_pos hc0, abs_of_pos hp0]; exact hc_le_p))
      rw [hM'_eq]; exact hle.trans (le_max_right _ _)
    have hp2M' : 1 + (1 - p) * M ≤ p ^ 2 * M' :=
      ((div_le_iff₀ (sq_pos_of_pos hp0)).mp hdiv_c).trans_eq (mul_comm M' (p ^ 2))
    have hquad_pos : 0 < 1 - p + p ^ 2 := by nlinarith
    have hquad_le : (1 - p + p ^ 2) * r_T ≤ (1 - p + p ^ 2) * M' := by
      have hlin1 : (1 - p + p ^ 2) * r_T ≤ 1 + (1 - p) * M + (1 - p) * M' := by nlinarith
      nlinarith
    exact le_of_mul_le_mul_left hquad_le hquad_pos
  by_cases h1 : (3 / 4 : ℝ) * (1 - p) ^ i ≤ p₁
  · by_cases h2 : (3 / 4 : ℝ) * (1 - p) ^ i ≤ p₂
    · exact hcase_both h1 h2
    · push Not at h2
      have hp₃_gt : 1 - p < p₃ := by
        by_contra hle; push Not at hle
        have h1p : 0 < 1 - p := by linarith
        have hmul : p₂ * p₃ < (3 / 4 : ℝ) * (1 - p) ^ (i + 1) := by
          calc p₂ * p₃ ≤ p₂ * (1 - p) := mul_le_mul_of_nonneg_left hle hp₂0.le
            _ < ((3 / 4 : ℝ) * (1 - p) ^ i) * (1 - p) := mul_lt_mul_of_pos_right h2 h1p
            _ = (3 / 4 : ℝ) * (1 - p) ^ (i + 1) := by rw [pow_succ]; ring
        have hle_pT : pT ≤ p₂ * p₃ := by
          calc pT = p₁ * (p₂ * p₃) := mul_assoc _ _ _
            _ ≤ 1 * (p₂ * p₃) := mul_le_mul_of_nonneg_right hp₁1 (mul_pos hp₂0 hp₃0).le
            _ = p₂ * p₃ := one_mul _
        linarith [show (3 / 4 : ℝ) * (1 - p) ^ (i + 1) ≤ p from hth]
      exact hcase_single (Or.inl ⟨hIH₁ h1, hr₂_tree⟩) hp₃_gt
  · push Not at h1
    have h2 : (3 / 4 : ℝ) * (1 - p) ^ i ≤ p₂ := by
      by_contra hnot2; push Not at hnot2
      have h1p0 : 0 ≤ 1 - p := by linarith
      have h1p1 : 1 - p ≤ 1 := by linarith
      have hpow_le : (1 - p) ^ (2 * i) ≤ (1 - p) ^ (i + 1) :=
        pow_le_pow_of_le_one h1p0 h1p1 (by omega)
      have hprod_lt : p₁ * p₂ < (3 / 4 : ℝ) * (1 - p) ^ (i + 1) := by
        calc p₁ * p₂
            < ((3 / 4 : ℝ) * (1 - p) ^ i) * ((3 / 4 : ℝ) * (1 - p) ^ i) :=
              mul_lt_mul'' h1 hnot2 hp₁0.le hp₂0.le
          _ = (9 / 16 : ℝ) * (1 - p) ^ (2 * i) := by rw [two_mul, pow_add]; ring
          _ ≤ (3 / 4 : ℝ) * (1 - p) ^ (2 * i) :=
              mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg h1p0 _)
          _ ≤ (3 / 4 : ℝ) * (1 - p) ^ (i + 1) :=
              mul_le_mul_of_nonneg_left hpow_le (by norm_num)
      have hle_pT : pT ≤ p₁ * p₂ := by
        calc pT = (p₁ * p₂) * p₃ := rfl
          _ ≤ (p₁ * p₂) * 1 := mul_le_mul_of_nonneg_left hp₃1 (mul_pos hp₁0 hp₂0).le
          _ = p₁ * p₂ := mul_one _
      linarith [show (3 / 4 : ℝ) * (1 - p) ^ (i + 1) ≤ p from hth]
    have hp₃_gt : 1 - p < p₃ := by
      by_contra hle; push Not at hle
      have h1p : 0 < 1 - p := by linarith
      have hmul : p₁ * p₃ < (3 / 4 : ℝ) * (1 - p) ^ (i + 1) := by
        calc p₁ * p₃ ≤ p₁ * (1 - p) := mul_le_mul_of_nonneg_left hle hp₁0.le
          _ < ((3 / 4 : ℝ) * (1 - p) ^ i) * (1 - p) := mul_lt_mul_of_pos_right h1 h1p
          _ = (3 / 4 : ℝ) * (1 - p) ^ (i + 1) := by rw [pow_succ]; ring
      have hle_pT : pT ≤ p₁ * p₃ := by
        calc pT = p₂ * (p₁ * p₃) := by ring
          _ ≤ 1 * (p₁ * p₃) := mul_le_mul_of_nonneg_right hp₂1 (mul_pos hp₁0 hp₃0).le
          _ = p₁ * p₃ := one_mul _
      linarith [show (3 / 4 : ℝ) * (1 - p) ^ (i + 1) ≤ p from hth]
    exact hcase_single (Or.inr ⟨hr₁_tree, hIH₂ h2⟩) hp₃_gt

/-- Threshold upgrade at $i = 1$: $p \ge \frac{3}{4}(1 - p)$ with $p \le 1$ implies $p \ge 3/7$,
and hence $p \ge \frac{3}{4}(1 - p)^2$. -/
theorem arStitchThreshold_two_of_one {p : ℝ} (hp1 : p ≤ 1) (h1 : arStitchThreshold 1 p) :
    arStitchThreshold 2 p := by
  dsimp only [arStitchThreshold] at h1 ⊢
  rw [pow_one] at h1
  have hp37 : 3 / 7 ≤ p := by linarith
  have h1p : 1 - p ≤ 4 / 7 := by linarith
  have h1p0 : 0 ≤ 1 - p := by linarith
  have hsq : (1 - p) ^ 2 ≤ (4 / 7 : ℝ) ^ 2 := pow_le_pow_left₀ h1p0 h1p 2
  nlinarith

private lemma arStitch_prob_le_child {p p₁ p₂ p₃ : ℝ}
    (hp₁0 : 0 < p₁) (hp₂1 : p₂ ≤ 1) (hp₃0 : 0 < p₃) (hp₃1 : p₃ ≤ 1)
    (hprod : p = p₁ * p₂ * p₃) : p ≤ p₁ := by
  calc p = p₁ * (p₂ * p₃) := by rw [hprod]; ring
    _ ≤ p₁ * 1 := mul_le_mul_of_nonneg_left
        ((mul_le_mul hp₂1 hp₃1 hp₃0.le zero_le_one).trans_eq (mul_one 1)) hp₁0.le
    _ = p₁ := mul_one _

private lemma arStitch_bound_of_step {τ : Type*} (prob : τ → ℝ) (cost : τ → ℝ)
    (split : τ → τ → τ → ℝ → Prop)
    (wf : WellFounded fun a b : τ ↦ ∃ c p₃, split b a c p₃ ∨ split b c a p₃)
    (hprob0 : ∀ t, 0 < prob t) (hprob1 : ∀ t, prob t ≤ 1)
    (hstep : ∀ t, cost t ≤ (prob t)⁻¹ ∨
      ∃ t₁ t₂ p₃, split t t₁ t₂ p₃ ∧ 0 < p₃ ∧ p₃ ≤ 1 ∧ prob t = prob t₁ * prob t₂ * p₃ ∧
        cost t ≤ 1 + (1 - prob t) * (cost t₁ + cost t₂ + (1 - p₃) * cost t))
    {thresh bound : ℝ} (hthresh0 : 0 < thresh) (hinv_bound : thresh⁻¹ ≤ bound)
    (hsplit_step : ∀ t t₁ t₂ p₃,
      thresh ≤ prob t → thresh ≤ prob t₁ → thresh ≤ prob t₂ →
      0 < p₃ → p₃ ≤ 1 → prob t = prob t₁ * prob t₂ * p₃ →
      cost t₁ ≤ bound → cost t₂ ≤ bound →
      cost t ≤ 1 + (1 - prob t) * (cost t₁ + cost t₂ + (1 - p₃) * cost t) →
      cost t ≤ bound)
    (t : τ) (ht : thresh ≤ prob t) : cost t ≤ bound := by
  induction t using wf.induction with
  | h t ih_t =>
    rcases hstep t with hleaf | ⟨t₁, t₂, p₃, hsp, hp₃0, hp₃1, hprod, hrec⟩
    · exact hleaf.trans ((inv_anti₀ hthresh0 ht).trans hinv_bound)
    · have hpT_le_t₁ : prob t ≤ prob t₁ :=
        arStitch_prob_le_child (hprob0 t₁) (hprob1 t₂) hp₃0 hp₃1 hprod
      have hpT_le_t₂ : prob t ≤ prob t₂ :=
        arStitch_prob_le_child (hprob0 t₂) (hprob1 t₁) hp₃0 hp₃1
          (by linarith [mul_comm (prob t₁) (prob t₂)])
      have ht₁ : thresh ≤ prob t₁ := ht.trans hpT_le_t₁
      have ht₂ : thresh ≤ prob t₂ := ht.trans hpT_le_t₂
      exact hsplit_step t t₁ t₂ p₃ ht ht₁ ht₂ hp₃0 hp₃1 hprod
        (ih_t t₁ ⟨t₂, p₃, Or.inl hsp⟩ ht₁) (ih_t t₂ ⟨t₁, p₃, Or.inr hsp⟩ ht₂) hrec

private lemma arStitch_two_level_step {p p₁ p₂ p₃ c c₁ c₂ thresh prev_thresh bound prev_bound : ℝ}
    (hp1 : p ≤ 1) (hp₁0 : 0 < p₁) (hp₁1 : p₁ ≤ 1) (hp₂0 : 0 < p₂) (hp₂1 : p₂ ≤ 1)
    (hc0 : 0 ≤ c) (hp₃0 : 0 < p₃) (hp₃1 : p₃ ≤ 1)
    (hprev_thresh0 : 0 < prev_thresh)
    (hbound0 : 0 ≤ bound) (hprev_bound0 : 0 ≤ prev_bound)
    (hprod : p = p₁ * p₂ * p₃) (ht : thresh ≤ p)
    (hc₁_bound : c₁ ≤ bound) (hc₂_bound : c₂ ≤ bound)
    (hprev₁ : prev_thresh ≤ p₁ → c₁ ≤ prev_bound)
    (hprev₂ : prev_thresh ≤ p₂ → c₂ ≤ prev_bound)
    (hrec : c ≤ 1 + (1 - p) * (c₁ + c₂ + (1 - p₃) * c))
    (hboth_p : prev_thresh * prev_thresh ≤ thresh)
    (hsingle_p : (thresh / prev_thresh) * prev_thresh ≤ thresh)
    (hboth_alg : c ≤ 1 + (1 - thresh) * (2 * prev_bound + c) → c ≤ bound)
    (hsingle_alg :
      c ≤ 1 + (1 - thresh) * (prev_bound + bound + (1 - thresh / prev_thresh) * c) → c ≤ bound) :
    c ≤ bound := by
  have h1p : 1 - p ≤ 1 - thresh := by linarith
  have h1p0 : 0 ≤ 1 - p := by linarith
  have hsingle_side : ∀ {pa pb ca cb : ℝ},
      0 < pa → pa ≤ 1 → 0 < pb → p = pa * pb * p₃ →
      c ≤ 1 + (1 - p) * (ca + cb + (1 - p₃) * c) →
      ¬ prev_thresh ≤ pb → prev_thresh ≤ pa → ca ≤ prev_bound → cb ≤ bound → c ≤ bound := by
    intro pa pb ca cb hpa0 hpa1 hpb0 hprod' hrec' hnb hpa hca hcb
    push Not at hnb
    have hp₃_gt : thresh / prev_thresh < p₃ := by
      by_contra hle; push Not at hle
      have hmul : pb * p₃ < thresh := by nlinarith
      have hle_p : p ≤ pb * p₃ := by
        calc p = pa * (pb * p₃) := by rw [hprod']; ring
          _ ≤ 1 * (pb * p₃) := mul_le_mul_of_nonneg_right hpa1 (mul_pos hpb0 hp₃0).le
          _ = pb * p₃ := one_mul _
      linarith
    have hsub :
        ca + cb + (1 - p₃) * c ≤ prev_bound + bound + (1 - thresh / prev_thresh) * c := by
      nlinarith
    have hdirect : c ≤ 1 + (1 - p) * (prev_bound + bound + (1 - thresh / prev_thresh) * c) :=
      hrec'.trans (add_le_add_right (mul_le_mul_of_nonneg_left hsub h1p0) 1)
    have hcoeff_nonneg : 0 ≤ prev_bound + bound + (1 - thresh / prev_thresh) * c := by
      nlinarith
    have hmono :
        1 + (1 - p) * (prev_bound + bound + (1 - thresh / prev_thresh) * c) ≤
        1 + (1 - thresh) * (prev_bound + bound + (1 - thresh / prev_thresh) * c) := by
      nlinarith
    exact hsingle_alg (hdirect.trans hmono)
  by_cases h1 : prev_thresh ≤ p₁
  · by_cases h2 : prev_thresh ≤ p₂
    · have hc₁ := hprev₁ h1
      have hc₂ := hprev₂ h2
      have h1p3 : 1 - p₃ ≤ 1 := by linarith
      have hsub : c₁ + c₂ + (1 - p₃) * c ≤ 2 * prev_bound + c := by nlinarith
      have hdirect : c ≤ 1 + (1 - p) * (2 * prev_bound + c) :=
        hrec.trans (add_le_add_right (mul_le_mul_of_nonneg_left hsub h1p0) 1)
      have hcoeff_nonneg : 0 ≤ 2 * prev_bound + c := by positivity
      have hmono :
          1 + (1 - p) * (2 * prev_bound + c) ≤ 1 + (1 - thresh) * (2 * prev_bound + c) := by
        nlinarith
      exact hboth_alg (hdirect.trans hmono)
    · exact hsingle_side hp₁0 hp₁1 hp₂0 hprod hrec h2 h1 (hprev₁ h1) hc₂_bound
  · have h2 : prev_thresh ≤ p₂ := by
      by_contra hnot2; push Not at h1 hnot2
      have hmul : p₁ * p₂ < thresh := by nlinarith
      have hle_p : p ≤ p₁ * p₂ := by
        calc p = (p₁ * p₂) * p₃ := hprod
          _ ≤ (p₁ * p₂) * 1 := mul_le_mul_of_nonneg_left hp₃1 (mul_pos hp₁0 hp₂0).le
          _ = p₁ * p₂ := mul_one _
      linarith
    have hcomm : c ≤ 1 + (1 - p) * (c₂ + c₁ + (1 - p₃) * c) := by linarith
    exact hsingle_side hp₂0 hp₂1 hp₁0
      (by linarith [mul_comm p₁ p₂]) hcomm h1 h2 (hprev₂ h2) hc₁_bound

private lemma arStitch_bound_0 {τ : Type*} (prob : τ → ℝ) (cost : τ → ℝ)
    (split : τ → τ → τ → ℝ → Prop)
    (wf : WellFounded fun a b : τ ↦ ∃ c p₃, split b a c p₃ ∨ split b c a p₃)
    (hprob0 : ∀ t, 0 < prob t) (hprob1 : ∀ t, prob t ≤ 1)
    (hcost0 : ∀ t, 0 ≤ cost t)
    (hstep : ∀ t, cost t ≤ (prob t)⁻¹ ∨
      ∃ t₁ t₂ p₃, split t t₁ t₂ p₃ ∧ 0 < p₃ ∧ p₃ ≤ 1 ∧ prob t = prob t₁ * prob t₂ * p₃ ∧
        cost t ≤ 1 + (1 - prob t) * (cost t₁ + cost t₂ + (1 - p₃) * cost t))
    (t : τ) (ht : 3 / 4 ≤ prob t) : cost t ≤ 4 :=
  arStitch_bound_of_step prob cost split wf hprob0 hprob1 hstep (by norm_num) (by norm_num)
    (fun t t₁ t₂ p₃ ht _ _ hp₃0 hp₃1 _ hc₁ hc₂ hrec ↦ by
      have hpT1 := hprob1 t
      have h1p3 : 1 - p₃ ≤ 1 := by linarith
      have h1p : 1 - prob t ≤ 1 / 4 := by linarith
      have h1p0 : 0 ≤ 1 - prob t := by linarith
      have hsub : cost t₁ + cost t₂ + (1 - p₃) * cost t ≤ 8 + cost t := by nlinarith [hcost0 t]
      have hdirect : cost t ≤ 1 + (1 - prob t) * (8 + cost t) :=
        hrec.trans (add_le_add_right (mul_le_mul_of_nonneg_left hsub h1p0) 1)
      nlinarith [hcost0 t, h1p0]) t ht

private lemma arStitch_two_level_bound {τ : Type*} (prob : τ → ℝ) (cost : τ → ℝ)
    (split : τ → τ → τ → ℝ → Prop)
    (wf : WellFounded fun a b : τ ↦ ∃ c p₃, split b a c p₃ ∨ split b c a p₃)
    (hprob0 : ∀ t, 0 < prob t) (hprob1 : ∀ t, prob t ≤ 1)
    (hcost0 : ∀ t, 0 ≤ cost t)
    (hstep : ∀ t, cost t ≤ (prob t)⁻¹ ∨
      ∃ t₁ t₂ p₃, split t t₁ t₂ p₃ ∧ 0 < p₃ ∧ p₃ ≤ 1 ∧ prob t = prob t₁ * prob t₂ * p₃ ∧
        cost t ≤ 1 + (1 - prob t) * (cost t₁ + cost t₂ + (1 - p₃) * cost t))
    {p_lo p_prev B B_prev : ℝ} (hp_lo0 : 0 < p_lo) (hbase_ok : p_lo⁻¹ ≤ B)
    (hp_prev0 : 0 < p_prev) (hB_prev0 : 0 ≤ B_prev)
    (hprev : ∀ s, p_prev ≤ prob s → cost s ≤ B_prev)
    (hboth_p : p_prev * p_prev ≤ p_lo)
    (hsingle_p : (p_lo / p_prev) * p_prev ≤ p_lo)
    (hboth_alg : ∀ c, c ≤ 1 + (1 - p_lo) * (2 * B_prev + c) → c ≤ B)
    (hsingle_alg : ∀ c,
      c ≤ 1 + (1 - p_lo) * (B_prev + B + (1 - p_lo / p_prev) * c) → c ≤ B)
    (t : τ) (ht : p_lo ≤ prob t) : cost t ≤ B :=
  arStitch_bound_of_step prob cost split wf hprob0 hprob1 hstep hp_lo0 hbase_ok
    (fun t _ _ _ ht _ _ hp₃0 hp₃1 hprod hc₁ hc₂ hrec ↦
      arStitch_two_level_step (hprob1 t) (hprob0 _) (hprob1 _) (hprob0 _) (hprob1 _)
        (hcost0 t) hp₃0 hp₃1 hp_prev0 ((inv_pos.mpr hp_lo0).le.trans hbase_ok) hB_prev0
        hprod ht hc₁ hc₂ (hprev _) (hprev _) hrec
        hboth_p hsingle_p (hboth_alg _) (hsingle_alg _)) t ht

private lemma arStitch_bound_9_16 {τ : Type*} (prob : τ → ℝ) (cost : τ → ℝ)
    (split : τ → τ → τ → ℝ → Prop)
    (wf : WellFounded fun a b : τ ↦ ∃ c p₃, split b a c p₃ ∨ split b c a p₃)
    (hprob0 : ∀ t, 0 < prob t) (hprob1 : ∀ t, prob t ≤ 1)
    (hcost0 : ∀ t, 0 ≤ cost t)
    (hstep : ∀ t, cost t ≤ (prob t)⁻¹ ∨
      ∃ t₁ t₂ p₃, split t t₁ t₂ p₃ ∧ 0 < p₃ ∧ p₃ ≤ 1 ∧ prob t = prob t₁ * prob t₂ * p₃ ∧
        cost t ≤ 1 + (1 - prob t) * (cost t₁ + cost t₂ + (1 - p₃) * cost t))
    (t : τ) (ht : 9 / 16 ≤ prob t) : cost t ≤ 8 :=
  arStitch_two_level_bound prob cost split wf hprob0 hprob1 hcost0 hstep
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (arStitch_bound_0 prob cost split wf hprob0 hprob1 hcost0 hstep)
    (by norm_num) (by norm_num) (fun _ h ↦ by linarith)
    (fun _ h ↦ by norm_num at h; linarith) t ht

private lemma arStitch_bound_half {τ : Type*} (prob : τ → ℝ) (cost : τ → ℝ)
    (split : τ → τ → τ → ℝ → Prop)
    (wf : WellFounded fun a b : τ ↦ ∃ c p₃, split b a c p₃ ∨ split b c a p₃)
    (hprob0 : ∀ t, 0 < prob t) (hprob1 : ∀ t, prob t ≤ 1)
    (hcost0 : ∀ t, 0 ≤ cost t)
    (hstep : ∀ t, cost t ≤ (prob t)⁻¹ ∨
      ∃ t₁ t₂ p₃, split t t₁ t₂ p₃ ∧ 0 < p₃ ∧ p₃ ≤ 1 ∧ prob t = prob t₁ * prob t₂ * p₃ ∧
        cost t ≤ 1 + (1 - prob t) * (cost t₁ + cost t₂ + (1 - p₃) * cost t))
    (t : τ) (ht : 1 / 2 ≤ prob t) : cost t ≤ 18 :=
  arStitch_two_level_bound prob cost split wf hprob0 hprob1 hcost0 hstep
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (arStitch_bound_9_16 prob cost split wf hprob0 hprob1 hcost0 hstep)
    (by norm_num) (by norm_num) (fun _ h ↦ by linarith)
    (fun _ h ↦ by norm_num at h; linarith) t ht

private lemma arStitch_bound_3_7 {τ : Type*} (prob : τ → ℝ) (cost : τ → ℝ)
    (split : τ → τ → τ → ℝ → Prop)
    (wf : WellFounded fun a b : τ ↦ ∃ c p₃, split b a c p₃ ∨ split b c a p₃)
    (hprob0 : ∀ t, 0 < prob t) (hprob1 : ∀ t, prob t ≤ 1)
    (hcost0 : ∀ t, 0 ≤ cost t)
    (hstep : ∀ t, cost t ≤ (prob t)⁻¹ ∨
      ∃ t₁ t₂ p₃, split t t₁ t₂ p₃ ∧ 0 < p₃ ∧ p₃ ≤ 1 ∧ prob t = prob t₁ * prob t₂ * p₃ ∧
        cost t ≤ 1 + (1 - prob t) * (cost t₁ + cost t₂ + (1 - p₃) * cost t))
    (t : τ) (ht : 3 / 7 ≤ prob t) : cost t ≤ 51 :=
  arStitch_two_level_bound prob cost split wf hprob0 hprob1 hcost0 hstep
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (arStitch_bound_half prob cost split wf hprob0 hprob1 hcost0 hstep)
    (by norm_num) (by norm_num) (fun _ h ↦ by linarith)
    (fun _ h ↦ by norm_num at h; linarith) t ht

/-- Universal uniform complexity bound (Lemma 3, lines 282–303): any family of expected draw
counts `cost : τ → ℝ` indexed by a binary split relation `split : τ → τ → τ → ℝ → Prop` (with
well-founded induction `ih`) satisfying the base bound $1 / p(t)$ and the `AR-stitch` recurrence
is uniformly bounded by `arStitchLevelBound i` whenever $p(t) \ge \frac{3}{4}(1 - p(t))^i$, and
hence finite for every $p(t) \in (0, 1]$. -/
theorem arStitch_universal_bound {τ : Type*} (prob : τ → ℝ) (cost : τ → ℝ)
    (split : τ → τ → τ → ℝ → Prop)
    (wf : WellFounded fun a b : τ ↦ ∃ c p₃, split b a c p₃ ∨ split b c a p₃)
    (hprob0 : ∀ t, 0 < prob t) (hprob1 : ∀ t, prob t ≤ 1)
    (hcost0 : ∀ t, 0 ≤ cost t)
    (hstep : ∀ t, cost t ≤ (prob t)⁻¹ ∨
      ∃ t₁ t₂ p₃, split t t₁ t₂ p₃ ∧ 0 < p₃ ∧ p₃ ≤ 1 ∧ prob t = prob t₁ * prob t₂ * p₃ ∧
        cost t ≤ 1 + (1 - prob t) * (cost t₁ + cost t₂ + (1 - p₃) * cost t)) :
    ∀ t, cost t ≤ arStitchLevelBound
      (by classical exact Nat.find (exists_arStitchThreshold (hprob0 t) (hprob1 t))) := by
  classical
  have hmain : ∀ i : ℕ, ∀ p : ℝ, 0 < p → p ≤ 1 → arStitchThreshold i p →
      ∀ t : τ, p ≤ prob t → cost t ≤ arStitchLevelBound i := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro p hp0 hp1 hth t hp_le
      cases i with
      | zero =>
        dsimp only [arStitchThreshold] at hth
        rw [pow_zero, mul_one] at hth
        exact (arStitch_bound_0 prob cost split wf hprob0 hprob1 hcost0 hstep t
          (hth.trans hp_le)).trans_eq arStitchLevelBound_zero.symm
      | succ k =>
        cases k with
        | zero =>
          dsimp only [arStitchThreshold] at hth
          rw [pow_one] at hth
          have hp37 : 3 / 7 ≤ p := by linarith
          dsimp only [arStitchLevelBound]
          exact arStitch_bound_3_7 prob cost split wf hprob0 hprob1 hcost0 hstep t
            (hp37.trans hp_le)
        | succ m =>
          induction t using wf.induction with
          | h t ih_t =>
            rcases hstep t with hleaf | ⟨t₁, t₂, p₃, hsp, hp₃0, hp₃1, hprod, hrec⟩
            · have hinv : (prob t)⁻¹ ≤ p⁻¹ := inv_anti₀ hp0 hp_le
              have hc_le : (3 : ℝ) / (4 + 3 * ((m + 2 : ℕ) : ℝ)) ≤ p :=
                arStitchThreshold_pos hp1 hth
              have hc0 : 0 < (3 : ℝ) / (4 + 3 * ((m + 2 : ℕ) : ℝ)) := by positivity
              have hp_inv : p⁻¹ ≤ ((3 : ℝ) / (4 + 3 * ((m + 2 : ℕ) : ℝ)))⁻¹ :=
                inv_anti₀ hc0 hc_le
              have h4_le : ((3 : ℝ) / (4 + 3 * ((m + 2 : ℕ) : ℝ)))⁻¹ ≤
                  arStitchLevelBound (m + 2) := by
                dsimp only [arStitchLevelBound]
                set c : ℝ := 3 / (4 + 3 * ((m + 2 : ℕ) : ℝ))
                have hc'0 : 0 < c := by dsimp only [c]; positivity
                have hMk0 : 0 ≤ arStitchLevelBound (m + 1) := arStitchLevelBound_nonneg (m + 1)
                have h1 : c⁻¹ = 1 / c := (one_div c).symm
                have h2 : 1 / c ≤ (1 + 2 * arStitchLevelBound (m + 1)) / c :=
                  div_le_div_of_nonneg_right (by linarith) hc'0.le
                exact (h1.trans_le h2).trans (le_max_left _ _)
              exact hleaf.trans (hinv.trans (hp_inv.trans h4_le))
            · have hpT_le_t₁ : prob t ≤ prob t₁ := by
                calc prob t = prob t₁ * (prob t₂ * p₃) := by rw [hprod]; ring
                  _ ≤ prob t₁ * 1 := mul_le_mul_of_nonneg_left
                      ((mul_le_mul (hprob1 t₂) hp₃1 hp₃0.le zero_le_one).trans_eq (mul_one 1))
                      (hprob0 t₁).le
                  _ = prob t₁ := mul_one _
              have hpT_le_t₂ : prob t ≤ prob t₂ := by
                calc prob t = prob t₂ * (prob t₁ * p₃) := by rw [hprod]; ring
                  _ ≤ prob t₂ * 1 := mul_le_mul_of_nonneg_left
                      ((mul_le_mul (hprob1 t₁) hp₃1 hp₃0.le zero_le_one).trans_eq (mul_one 1))
                      (hprob0 t₂).le
                  _ = prob t₂ := mul_one _
              have hr₁_tree : cost t₁ ≤ arStitchLevelBound (m + 2) :=
                ih_t t₁ ⟨t₂, p₃, Or.inl hsp⟩ (hp_le.trans hpT_le_t₁)
              have hr₂_tree : cost t₂ ≤ arStitchLevelBound (m + 2) :=
                ih_t t₂ ⟨t₁, p₃, Or.inr hsp⟩ (hp_le.trans hpT_le_t₂)
              refine arStitch_recurrence_step (by omega) hp0 hp1 (hprob0 t₁) (hprob1 t₁)
                (hprob0 t₂) (hprob1 t₂) hp₃0 hp₃1 (hp_le.trans_eq hprod) hth
                (hcost0 t) (hcost0 t₁) (hcost0 t₂) hr₁_tree hr₂_tree
                (hprod ▸ hrec) ?_ ?_
              · intro hq1
                set q := max p ((3 / 4 : ℝ) * (1 - p) ^ (m + 1))
                have hq0 : 0 < q := lt_of_lt_of_le hp0 (le_max_left _ _)
                have hq_le_t₁ : q ≤ prob t₁ := max_le (hp_le.trans hpT_le_t₁) hq1
                have hq1_le : q ≤ 1 := hq_le_t₁.trans (hprob1 t₁)
                have hth_q : arStitchThreshold (m + 1) q := by
                  dsimp only [arStitchThreshold]
                  have hpow : (1 - q) ^ (m + 1) ≤ (1 - p) ^ (m + 1) :=
                    pow_le_pow_left₀ (by linarith)
                      (by linarith [le_max_left p ((3 / 4 : ℝ) * (1 - p) ^ (m + 1))]) _
                  exact (mul_le_mul_of_nonneg_left hpow (by norm_num)).trans (le_max_right _ _)
                exact ih (m + 1) (Nat.lt_succ_self _) q hq0 hq1_le hth_q t₁ hq_le_t₁
              · intro hq2
                set q := max p ((3 / 4 : ℝ) * (1 - p) ^ (m + 1))
                have hq0 : 0 < q := lt_of_lt_of_le hp0 (le_max_left _ _)
                have hq_le_t₂ : q ≤ prob t₂ := max_le (hp_le.trans hpT_le_t₂) hq2
                have hq1_le : q ≤ 1 := hq_le_t₂.trans (hprob1 t₂)
                have hth_q : arStitchThreshold (m + 1) q := by
                  dsimp only [arStitchThreshold]
                  have hpow : (1 - q) ^ (m + 1) ≤ (1 - p) ^ (m + 1) :=
                    pow_le_pow_left₀ (by linarith)
                      (by linarith [le_max_left p ((3 / 4 : ℝ) * (1 - p) ^ (m + 1))]) _
                  exact (mul_le_mul_of_nonneg_left hpow (by norm_num)).trans (le_max_right _ _)
                exact ih (m + 1) (Nat.lt_succ_self _) q hq0 hq1_le hth_q t₂ hq_le_t₂
  intro t
  set i := Nat.find (exists_arStitchThreshold (hprob0 t) (hprob1 t))
  have hth : arStitchThreshold i (prob t) :=
    Nat.find_spec (exists_arStitchThreshold (hprob0 t) (hprob1 t))
  exact hmain i (prob t) (hprob0 t) (hprob1 t) hth t le_rfl

end ComplexityRecurrence

end Papers.arxiv_2012_08665

