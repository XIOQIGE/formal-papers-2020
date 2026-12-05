module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Linglong Yuan, "Kingman's model with random mutation probabilities: convergence and
condensation I", arXiv:2001.07033 (2020-01-20), https://arxiv.org/abs/2001.07033. Original
paper copyright (c) 2020 Linglong Yuan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2001_07033.ErgodicStationary

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

/-!
# `EReal`-Valued Expectations for Upper-Bounded Random Variables

This module defines `upperBoundedExpectation`
(`\E[f] := C - \int^- (C - f)\,d\mu \in [-\infty, C]`) for measurable real-valued functions bounded
above by `C`, used in Section 4.4.2 (`Corollary 4` and `Remark 12`) and Section 5
(`Theorem 3`, `Lemma 3`, `Corollary 5`, `Theorem 2`) of
Linglong Yuan, *Kingman's model with random mutation probabilities: convergence and condensation I*
(`arXiv:2001.07033`).

## Main declarations

- `Papers.arxiv_2001_07033.upperBoundedExpectation`
- `Papers.arxiv_2001_07033.upperBoundedExpectation_le_coe`
- `Papers.arxiv_2001_07033.upperBoundedExpectation_congr_const`
- `Papers.arxiv_2001_07033.integrable_of_bot_lt_upperBoundedExpectation`
- `Papers.arxiv_2001_07033.upperBoundedExpectation_eq_integral`
- `Papers.arxiv_2001_07033.upperBoundedExpectation_sub_integrable`
- `Papers.arxiv_2001_07033.upperBoundedExpectation_map`
- `Papers.arxiv_2001_07033.upperBoundedExpectation_le_zero_of_exp_lintegral_le_one`
- `Papers.arxiv_2001_07033.zero_le_upperBoundedExpectation_of_trunc_nonneg`

## Source correspondence

- Section 4.4.2 (`Corollary 4` part 1, `Remark 12`): `upperBoundedExpectation` and
  its invariance/linearity/monotonicity properties.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology unitInterval
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2001_07033

/-! ### `EReal`-valued expectation for upper-bounded measurable functions -/

/-- Well-defined `EReal`-valued expectation `\E[f] := C - \int^- (C - f) \, d\mu \in [-\infty, C]`
for any measurable real-valued function `f` bounded above by `C`. -/
def upperBoundedExpectation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (C : ℝ) (f : Ω → ℝ) : EReal :=
  (C : EReal) - (∫⁻ ω, ENNReal.ofReal (C - f ω) ∂μ : EReal)

lemma upperBoundedExpectation_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (C : ℝ) (f : Ω → ℝ) :
    upperBoundedExpectation μ C f =
      (C : EReal) - (∫⁻ ω, ENNReal.ofReal (C - f ω) ∂μ : EReal) := rfl

lemma upperBoundedExpectation_le_coe {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (C : ℝ) (f : Ω → ℝ) :
    upperBoundedExpectation μ C f ≤ (C : EReal) := by
  unfold upperBoundedExpectation
  by_cases htop : (∫⁻ ω, ENNReal.ofReal (C - f ω) ∂μ) = ⊤
  · simp [htop]
  · lift (∫⁻ ω, ENNReal.ofReal (C - f ω) ∂μ) to ℝ≥0 using htop with r hr
    change (C : EReal) - ((r : ℝ) : EReal) ≤ (C : EReal)
    norm_cast
    linarith [r.coe_nonneg]

lemma upperBoundedExpectation_congr_const {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {C₁ C₂ : ℝ} {f : Ω → ℝ}
    (hf₁ : ∀ ω, f ω ≤ C₁) (hf₂ : ∀ ω, f ω ≤ C₂) :
    upperBoundedExpectation μ C₁ f = upperBoundedExpectation μ C₂ f := by
  suffices hmono : ∀ {A B : ℝ}, A ≤ B → (∀ ω, f ω ≤ A) →
      upperBoundedExpectation μ A f = upperBoundedExpectation μ B f by
    rcases le_total C₁ C₂ with h12 | h21
    · exact hmono h12 hf₁
    · exact (hmono h21 hf₂).symm
  intro A B hAB hfA
  unfold upperBoundedExpectation
  have heq : (fun ω ↦ ENNReal.ofReal (B - f ω)) =
      fun ω ↦ ENNReal.ofReal (A - f ω) + ENNReal.ofReal (B - A) := by
    ext ω
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hfA ω)) (sub_nonneg.mpr hAB)]
    congr 1; ring
  rw [heq, lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  by_cases htop : (∫⁻ ω, ENNReal.ofReal (A - f ω) ∂μ) = ⊤
  · simp [htop]
  · lift (∫⁻ ω, ENNReal.ofReal (A - f ω) ∂μ) to ℝ≥0 using htop with r hr
    have hfin : (r : ℝ≥0∞) + ENNReal.ofReal (B - A) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.ofReal_ne_top⟩
    lift ((r : ℝ≥0∞) + ENNReal.ofReal (B - A)) to ℝ≥0 using hfin with q hq
    change (A : EReal) - ((r : ℝ) : EReal) = (B : EReal) - ((q : ℝ) : EReal)
    have hq_real : (q : ℝ) = (r : ℝ) + (B - A) := by
      have hq' := congrArg ENNReal.toReal hq
      simpa [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hAB)] using hq'
    norm_cast
    linarith

lemma integrable_of_bot_lt_upperBoundedExpectation {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {C : ℝ} {f : Ω → ℝ}
    (hf_meas : Measurable f) (hfC : ∀ ω, f ω ≤ C)
    (hbot : (⊥ : EReal) < upperBoundedExpectation μ C f) :
    Integrable f μ := by
  have hne_top : (∫⁻ ω, ENNReal.ofReal (C - f ω) ∂μ) ≠ ⊤ := by
    intro htop
    unfold upperBoundedExpectation at hbot
    simp [htop] at hbot
  have hint_sub : Integrable (fun ω ↦ C - f ω) μ := by
    refine ⟨(measurable_const.sub hf_meas).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω ↦ sub_nonneg.mpr (hfC ω))]
    exact lt_top_iff_ne_top.mpr hne_top
  have heq : f = fun ω ↦ C - (C - f ω) := by ext ω; ring
  rw [heq]
  exact (integrable_const C).sub hint_sub

lemma upperBoundedExpectation_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {C : ℝ} {f : Ω → ℝ}
    (hfC : ∀ ω, f ω ≤ C) (hf_int : Integrable f μ) :
    upperBoundedExpectation μ C f = ((∫ ω, f ω ∂μ : ℝ) : EReal) := by
  unfold upperBoundedExpectation
  have hint_sub : Integrable (fun ω ↦ C - f ω) μ := (integrable_const C).sub hf_int
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sub
      (Eventually.of_forall fun ω ↦ sub_nonneg.mpr (hfC ω)),
    EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg fun ω ↦ sub_nonneg.mpr (hfC ω)),
    integral_sub (integrable_const C) hf_int, integral_const, measureReal_def,
    measure_univ, ENNReal.toReal_one, one_smul]
  norm_cast
  ring

lemma upperBoundedExpectation_sub_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {C M : ℝ} {f g : Ω → ℝ}
    (hf_meas : Measurable f) (hfC : ∀ ω, f ω ≤ C)
    (hg_int : Integrable g μ) (hgM : ∀ ω, -M ≤ g ω) :
    upperBoundedExpectation μ (C + M) (fun ω ↦ f ω - g ω) =
      upperBoundedExpectation μ C f - ((∫ ω, g ω ∂μ : ℝ) : EReal) := by
  unfold upperBoundedExpectation
  have heq : (fun ω ↦ ENNReal.ofReal (C + M - (f ω - g ω))) =
      fun ω ↦ ENNReal.ofReal (C - f ω) + ENNReal.ofReal (g ω + M) := by
    ext ω
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hfC ω)) (by linarith [hgM ω])]
    congr 1; ring
  have hint_gM : Integrable (fun ω ↦ g ω + M) μ := hg_int.add (integrable_const M)
  have hmCf : Measurable (fun ω ↦ ENNReal.ofReal (C - f ω)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub hf_meas)
  rw [heq, lintegral_add_left hmCf,
    ← ofReal_integral_eq_lintegral_ofReal hint_gM
      (Eventually.of_forall fun ω ↦ (by linarith [hgM ω] : (0 : ℝ) ≤ g ω + M)),
    integral_add hg_int (integrable_const M), integral_const, measureReal_def,
    measure_univ, ENNReal.toReal_one, one_smul]
  by_cases htop : (∫⁻ ω, ENNReal.ofReal (C - f ω) ∂μ) = ⊤
  · simp [htop]
  · lift (∫⁻ ω, ENNReal.ofReal (C - f ω) ∂μ) to ℝ≥0 using htop with r hr
    have hnn : 0 ≤ (∫ ω, g ω ∂μ) + M := by
      have := integral_nonneg (μ := μ) (f := fun ω ↦ g ω + M)
        fun ω ↦ (by linarith [hgM ω] : (0 : ℝ) ≤ g ω + M)
      rwa [integral_add hg_int (integrable_const M), integral_const, measureReal_def,
        measure_univ, ENNReal.toReal_one, one_smul] at this
    have hfin : (r : ℝ≥0∞) + ENNReal.ofReal ((∫ ω, g ω ∂μ) + M) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.ofReal_ne_top⟩
    lift ((r : ℝ≥0∞) + ENNReal.ofReal ((∫ ω, g ω ∂μ) + M)) to ℝ≥0 using hfin with q hq
    change ((C + M : ℝ) : EReal) - ((q : ℝ) : EReal) =
      ((C : EReal) - ((r : ℝ) : EReal)) - ((∫ ω, g ω ∂μ : ℝ) : EReal)
    have hq_real : (q : ℝ) = (r : ℝ) + ((∫ ω, g ω ∂μ) + M) := by
      have hq' := congrArg ENNReal.toReal hq
      simpa [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hnn] using hq'
    norm_cast
    linarith

lemma upperBoundedExpectation_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {X : Ω → Ω'} (hX : AEMeasurable X μ) {C : ℝ} {φ : Ω' → ℝ}
    (hφ : Measurable φ) :
    upperBoundedExpectation (μ.map X) C φ = upperBoundedExpectation μ C (φ ∘ X) := by
  unfold upperBoundedExpectation
  congr 2
  exact lintegral_map' (ENNReal.measurable_ofReal.comp (measurable_const.sub hφ)).aemeasurable hX

lemma upperBoundedExpectation_le_zero_of_exp_lintegral_le_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {C : ℝ} {f : Ω → ℝ}
    (hf_meas : Measurable f) (hfC : ∀ ω, f ω ≤ C)
    (hexp : ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω)) ∂μ ≤ 1) :
    upperBoundedExpectation μ C f ≤ 0 := by
  rcases eq_bot_or_bot_lt (upperBoundedExpectation μ C f) with hbot | hgt
  · rw [hbot]; exact bot_le
  · have hf_int := integrable_of_bot_lt_upperBoundedExpectation hf_meas hfC hgt
    rw [upperBoundedExpectation_eq_integral hfC hf_int]
    norm_cast
    have hexp_int : Integrable (fun ω ↦ Real.exp (f ω)) μ := by
      refine Integrable.mono' (integrable_const (Real.exp C))
        (Real.measurable_exp.comp hf_meas).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (hfC ω)
    have hexp_le_one : ∫ ω, Real.exp (f ω) ∂μ ≤ 1 := by
      have h1 := ENNReal.toReal_mono ENNReal.one_ne_top hexp
      rwa [← ofReal_integral_eq_lintegral_ofReal hexp_int
        (Eventually.of_forall fun ω ↦ (Real.exp_pos _).le),
        ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ (Real.exp_pos _).le),
        ENNReal.toReal_one] at h1
    have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
      isClosed_univ (Eventually.of_forall fun _ ↦ Set.mem_univ _) hf_int hexp_int
    rw [← Real.exp_le_exp, Real.exp_zero]
    exact hjensen.trans hexp_le_one

lemma zero_le_upperBoundedExpectation_of_trunc_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {C : ℝ} {f : Ω → ℝ}
    (hf_meas : Measurable f) (hfC : ∀ ω, f ω ≤ C)
    (htrunc : ∀ M : ℝ, 0 < M → 0 ≤ ∫ ω, max (-M) (f ω) ∂μ) :
    0 ≤ upperBoundedExpectation μ C f := by
  have hC_nonneg : 0 ≤ C := by
    by_contra hlt
    push Not at hlt
    let M : ℝ := max 1 (-C + 1)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hM_ge : -C + 1 ≤ M := le_max_right 1 (-C + 1)
    have h1 := htrunc M hM_pos
    have hle : ∫ ω, max (-M) (f ω) ∂μ ≤ C := by
      calc ∫ ω, max (-M) (f ω) ∂μ
          ≤ ∫ _ : Ω, C ∂μ := by
            refine integral_mono ?_ (integrable_const C) fun ω ↦
              max_le (by linarith) (hfC ω)
            refine Integrable.mono' (integrable_const (M + |C|))
              (measurable_const.max hf_meas).aestronglyMeasurable
              (Eventually.of_forall fun ω ↦ ?_)
            rw [Real.norm_eq_abs, abs_le]
            exact ⟨by linarith [le_max_left (-M) (f ω), abs_nonneg C],
              (max_le (by linarith [abs_nonneg C]) (hfC ω)).trans (by linarith [le_abs_self C])⟩
        _ = C := by simp
    linarith
  unfold upperBoundedExpectation
  suffices hlint : ∫⁻ ω, ENNReal.ofReal (C - f ω) ∂μ ≤ ENNReal.ofReal C by
    by_cases htop : (∫⁻ ω, ENNReal.ofReal (C - f ω) ∂μ) = ⊤
    · rw [htop] at hlint; exact absurd hlint (not_le_of_gt ENNReal.ofReal_lt_top)
    · lift (∫⁻ ω, ENNReal.ofReal (C - f ω) ∂μ) to ℝ≥0 using htop with r hr
      change 0 ≤ (C : EReal) - ((r : ℝ) : EReal)
      have hr_le : (r : ℝ) ≤ C := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
        simpa [ENNReal.toReal_ofReal hC_nonneg] using h1
      norm_cast
      linarith
  let g : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (C - max (-(n + 1 : ℝ)) (f ω))
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦
    ENNReal.measurable_ofReal.comp (measurable_const.sub (measurable_const.max hf_meas))
  have hg_mono : Monotone g := fun m n hmn ω ↦ by
    apply ENNReal.ofReal_le_ofReal
    have hm : -(n + 1 : ℝ) ≤ -(m + 1 : ℝ) := by
      have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      linarith
    linarith [max_le_max_right (f ω) hm]
  have hsup : (⨆ n : ℕ, g n) = fun ω ↦ ENNReal.ofReal (C - f ω) := by
    ext ω
    simp only [iSup_apply]
    apply le_antisymm
    · refine iSup_le fun n ↦ ?_
      dsimp only [g]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_max_right (-(n + 1 : ℝ)) (f ω)])
    · obtain ⟨n, hn⟩ := exists_nat_gt (-f ω)
      refine le_iSup_of_le (f := fun n ↦ g n ω) n (ENNReal.ofReal_le_ofReal ?_)
      have hmax : max (-(n + 1 : ℝ)) (f ω) = f ω := max_eq_right (by linarith)
      rw [hmax]
  have hsup' : (∫⁻ ω, ENNReal.ofReal (C - f ω) ∂μ) = ∫⁻ ω, ⨆ n : ℕ, g n ω ∂μ :=
    congrArg (lintegral μ) (funext fun ω ↦ (congrFun hsup.symm ω).trans (iSup_apply ..))
  rw [hsup', lintegral_iSup hg_meas hg_mono]
  refine iSup_le fun n ↦ ?_
  have hint_m : Integrable (fun ω ↦ max (-(n + 1 : ℝ)) (f ω)) μ := by
    refine Integrable.mono' (integrable_const ((n + 1 : ℝ) + |C|))
      (measurable_const.max hf_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · linarith [le_max_left (-(n + 1 : ℝ)) (f ω), abs_nonneg C]
    · exact (max_le (by linarith [abs_nonneg C]) (hfC ω)).trans (by linarith [le_abs_self C])
  have hint_sub : Integrable (fun ω ↦ C - max (-(n + 1 : ℝ)) (f ω)) μ :=
    (integrable_const C).sub hint_m
  have hnonneg_sub : ∀ ω, 0 ≤ C - max (-(n + 1 : ℝ)) (f ω) := fun ω ↦
    sub_nonneg.mpr (max_le (by linarith) (hfC ω))
  change ∫⁻ ω, ENNReal.ofReal (C - max (-(n + 1 : ℝ)) (f ω)) ∂μ ≤ ENNReal.ofReal C
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sub (Eventually.of_forall hnonneg_sub)]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_sub (integrable_const C) hint_m, integral_const, measureReal_def,
    measure_univ, ENNReal.toReal_one, one_smul]
  linarith [htrunc (n + 1 : ℝ) (by positivity)]

end Papers.arxiv_2001_07033
