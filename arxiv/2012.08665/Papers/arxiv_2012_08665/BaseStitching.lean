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

public import Papers.arxiv_2012_08665.RecursiveStitching

/-!
# Base-Case Stitching (`AR-stitch-base`)

Formalization of the base-case stitching algorithm `AR-stitch-base(h, μ, S)` (Lemma 5,
lines 358–384 of `draft-svmult.tex`) of Mark Huber,
*Generating from the Strauss Process using stitching* (`arXiv:2012.08665v1`).

## Main declarations

- Base-case stitching `AR-stitch-base` (Lemma 5): `StitchBaseTree`, `StitchBaseTree.Valid`,
  `StitchTree.toBaseTree`, `StitchBaseTree.StepType`, `StitchBaseTree.stepMeasure`,
  `StitchBaseTree.stepAccept`, `StitchBaseTree.stepOutput`, `StitchBaseTree.stepDraws`,
  `StitchBaseTree.streamMeasure`, `StitchBaseTree.totalDraws`, `StitchBaseTree.output`,
  `ae_terminates_arStitchBase`, `integrable_arStitchBaseTotalDraws`,
  `integral_arStitchBaseTotalDraws_eq`, `arStitchBase_local_correct`,
  `map_arStitchBaseOutput_eq_rejectionTargetMeasure`.

## Source correspondence

- `draft-svmult.tex` (Section 2.1, lines 358–384):
  - Lines 358–384 (`AR-stitch-base(h, μ, S)`, Lemma 5): `StitchBaseTree`, `StitchBaseTree.Valid`,
    `StitchTree.toBaseTree`, `ae_terminates_arStitchBase`, `integrable_arStitchBaseTotalDraws`,
    `integral_arStitchBaseTotalDraws_eq`, `arStitchBase_local_correct`,
    `map_arStitchBaseOutput_eq_rejectionTargetMeasure`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2012_08665

/-! ### Base-case stitching `AR-stitch-base(h, μ, S)` (Lemma 5, lines 358–384) -/

section BaseStitch

universe u

/-- Inductive partition tree for `AR-stitch-base(h, μ, S)` (lines 360–376): at easy leaves
(Line 1), samples directly using `AR(h, μ, S)`; at internal split nodes (Lines 2–6), recursively
runs `AR-stitch-base` on the two child subregions and stitches via `U₂ ≤ h_{S₁, S₂}(X₁ ∪ X₂)`. -/
inductive StitchBaseTree : (Ω : Type u) → Type (u + 1)
  | leaf {Ω : Type u} (mΩ : MeasurableSpace Ω) (default : Ω) (μ : Measure Ω) (h : Ω → ℝ) :
      StitchBaseTree Ω
  | split {Ω₁ Ω₂ Ω : Type u} (mΩ : MeasurableSpace Ω)
      (default : Ω) (μ : Measure Ω) (h : Ω → ℝ)
      (left : StitchBaseTree Ω₁) (right : StitchBaseTree Ω₂)
      (combine : Ω₁ → Ω₂ → Ω) (h₁₂ : Ω₁ → Ω₂ → ℝ) : StitchBaseTree Ω

/-- Measurable space stored at the root of a `StitchBaseTree`. -/
@[instance_reducible]
def StitchBaseTree.measSpace {Ω : Type u} : StitchBaseTree Ω → MeasurableSpace Ω
  | .leaf mΩ _ _ _ => mΩ
  | .split mΩ _ _ _ _ _ _ _ => mΩ

/-- Prune a `StitchTree` at any subtree where the user-supplied base predicate `isEasy` holds
(modeling Line 1 of `AR-stitch-base(h, μ, S)`). -/
def StitchTree.toBaseTree (isEasy : ∀ {Ω : Type u}, StitchTree Ω → Bool)
    {Ω : Type u} (t : StitchTree Ω) : StitchBaseTree Ω :=
  match t with
  | .leaf mΩ d μ h => .leaf mΩ d μ h
  | .split mΩ d μ h left right combine h₁₂ =>
      if isEasy (.split mΩ d μ h left right combine h₁₂) then .leaf mΩ d μ h
      else .split mΩ d μ h (left.toBaseTree isEasy) (right.toBaseTree isEasy) combine h₁₂

/-- Fallback output element for `StitchBaseTree`. -/
def StitchBaseTree.default {Ω : Type u} : StitchBaseTree Ω → Ω
  | .leaf _ d _ _ => d
  | .split _ d _ _ _ _ _ _ => d

/-- Reference probability measure $\mu$ at the root of a `StitchBaseTree`. -/
def StitchBaseTree.refMeasure {Ω : Type u} : (t : StitchBaseTree Ω) → @Measure Ω t.measSpace
  | .leaf _ _ μ _ => μ
  | .split _ _ μ _ _ _ _ _ => μ

/-- Unnormalized penalty density $h_S$ at the root of a `StitchBaseTree`. -/
def StitchBaseTree.density {Ω : Type u} : StitchBaseTree Ω → Ω → ℝ
  | .leaf _ _ _ h => h
  | .split _ _ _ h _ _ _ _ => h

/-- Normalizing constant $Z_h = \int h_S\,\mathrm{d}\mu$ at the root of a `StitchBaseTree`. -/
def StitchBaseTree.partitionIntegral {Ω : Type u} (t : StitchBaseTree Ω) : ℝ :=
  ∫ x, t.density x ∂t.refMeasure

theorem StitchBaseTree.partitionIntegral_def {Ω : Type u} (t : StitchBaseTree Ω) :
    t.partitionIntegral = ∫ x, t.density x ∂t.refMeasure := rfl

/-- Normalized target probability measure $\pi = \mathrm{RejectionTarget}(\mu, h_S)$ at the root of
a `StitchBaseTree`. -/
def StitchBaseTree.targetMeasure {Ω : Type u} (t : StitchBaseTree Ω) : @Measure Ω t.measSpace :=
  @ProbabilityTheory.rejectionTargetMeasure Ω t.measSpace t.refMeasure t.density

theorem StitchBaseTree.targetMeasure_def {Ω : Type u} (t : StitchBaseTree Ω) :
    t.targetMeasure =
      @ProbabilityTheory.rejectionTargetMeasure Ω t.measSpace t.refMeasure t.density := rfl

/-- Validity of a `StitchBaseTree`. -/
inductive StitchBaseTree.Valid : ∀ {Ω : Type u}, StitchBaseTree Ω → Prop
  | leaf {Ω : Type u} (mΩ : MeasurableSpace Ω) (default : Ω) (μ : Measure Ω)
      [IsProbabilityMeasure μ] (h : Ω → ℝ)
      (hh : @Measurable Ω ℝ mΩ _ h) (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1) :
      StitchBaseTree.Valid (.leaf mΩ default μ h)
  | split {Ω₁ Ω₂ Ω : Type u} (mΩ : MeasurableSpace Ω)
      (default : Ω) (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Ω → ℝ)
      (hh : @Measurable Ω ℝ mΩ _ h) (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1)
      (left : StitchBaseTree Ω₁) (right : StitchBaseTree Ω₂)
      (hleft : StitchBaseTree.Valid left) (hright : StitchBaseTree.Valid right)
      (combine : Ω₁ → Ω₂ → Ω)
      (hcomb : @Measurable (Ω₁ × Ω₂) Ω
        (@Prod.instMeasurableSpace Ω₁ Ω₂ left.measSpace right.measSpace)
        mΩ (Function.uncurry combine))
      (hmap : @Measure.map (Ω₁ × Ω₂) Ω
        (@Prod.instMeasurableSpace Ω₁ Ω₂ left.measSpace right.measSpace) mΩ
        (Function.uncurry combine)
        (@Measure.prod Ω₁ Ω₂ left.measSpace right.measSpace
          left.refMeasure right.refMeasure) = μ)
      (h₁₂ : Ω₁ → Ω₂ → ℝ)
      (hh₁₂ : @Measurable (Ω₁ × Ω₂) ℝ
        (@Prod.instMeasurableSpace Ω₁ Ω₂ left.measSpace right.measSpace)
        _ (Function.uncurry h₁₂))
      (hh₁₂0 : ∀ x₁ x₂, 0 ≤ h₁₂ x₁ x₂) (hh₁₂1 : ∀ x₁ x₂, h₁₂ x₁ x₂ ≤ 1)
      (hfac : ∀ x₁ x₂, h (combine x₁ x₂) = left.density x₁ * right.density x₂ * h₁₂ x₁ x₂) :
      StitchBaseTree.Valid (.split mΩ default μ h left right combine h₁₂)

theorem StitchTree.toBaseTree_measSpace
    (isEasy : ∀ {Ω : Type u}, StitchTree Ω → Bool)
    {Ω : Type u} (t : StitchTree Ω) :
    (t.toBaseTree isEasy).measSpace = t.measSpace := by
  cases t with
  | leaf => rfl
  | split mΩ d μ h left right combine h₁₂ =>
    dsimp only [StitchTree.toBaseTree]; split_ifs <;> rfl

theorem StitchTree.toBaseTree_refMeasure
    (isEasy : ∀ {Ω : Type u}, StitchTree Ω → Bool)
    {Ω : Type u} (t : StitchTree Ω) :
    (t.toBaseTree isEasy).refMeasure ≍ t.refMeasure := by
  cases t with
  | leaf => rfl
  | split mΩ d μ h left right combine h₁₂ =>
    change (if isEasy (split mΩ d μ h left right combine h₁₂) = true
      then StitchBaseTree.leaf mΩ d μ h
      else StitchBaseTree.split mΩ d μ h (left.toBaseTree isEasy) (right.toBaseTree isEasy)
        combine h₁₂).refMeasure ≍ μ
    cases isEasy (split mΩ d μ h left right combine h₁₂) <;> rfl

theorem StitchTree.toBaseTree_density
    (isEasy : ∀ {Ω : Type u}, StitchTree Ω → Bool)
    {Ω : Type u} (t : StitchTree Ω) :
    (t.toBaseTree isEasy).density = t.density := by
  cases t with
  | leaf => rfl
  | split mΩ d μ h left right combine h₁₂ =>
    simp only [StitchTree.toBaseTree]; split_ifs <;> rfl

theorem StitchTree.Valid.toBaseTree
    {isEasy : ∀ {Ω : Type u}, StitchTree Ω → Bool}
    {Ω : Type u} {t : StitchTree Ω} (hv : t.Valid) :
    (t.toBaseTree isEasy).Valid := by
  induction hv with
  | leaf mΩ d μ h hh hh0 hh1 =>
    exact .leaf mΩ d μ h hh hh0 hh1
  | split mΩ d μ h hh hh0 hh1 left right _ _ combine hcomb hmap h₁₂ hh₁₂ hh₁₂0 hh₁₂1 hfac
      ihL ihR =>
    dsimp only [StitchTree.toBaseTree]
    split_ifs
    · exact .leaf mΩ d μ h hh hh0 hh1
    · have hmL := StitchTree.toBaseTree_measSpace isEasy left
      have hmR := StitchTree.toBaseTree_measSpace isEasy right
      have hrL := StitchTree.toBaseTree_refMeasure isEasy left
      have hrR := StitchTree.toBaseTree_refMeasure isEasy right
      have hdL := StitchTree.toBaseTree_density isEasy left
      have hdR := StitchTree.toBaseTree_density isEasy right
      have hcomb' : @Measurable _ _
          (@Prod.instMeasurableSpace _ _ (left.toBaseTree isEasy).measSpace
            (right.toBaseTree isEasy).measSpace)
          mΩ (Function.uncurry combine) := by
        convert hcomb using 2
      have hmap' : @Measure.map _ _
          (@Prod.instMeasurableSpace _ _ (left.toBaseTree isEasy).measSpace
            (right.toBaseTree isEasy).measSpace) mΩ
          (Function.uncurry combine)
          (@Measure.prod _ _ (left.toBaseTree isEasy).measSpace
            (right.toBaseTree isEasy).measSpace
            (left.toBaseTree isEasy).refMeasure (right.toBaseTree isEasy).refMeasure) = μ := by
        convert hmap using 2
        · rw [hmL, hmR]
        · congr 1
      have hh₁₂' : @Measurable _ ℝ
          (@Prod.instMeasurableSpace _ _ (left.toBaseTree isEasy).measSpace
            (right.toBaseTree isEasy).measSpace)
          _ (Function.uncurry h₁₂) := by
        convert hh₁₂ using 2
      exact .split mΩ d μ h hh hh0 hh1 (left.toBaseTree isEasy) (right.toBaseTree isEasy)
        ihL ihR combine hcomb' hmap'
        h₁₂ hh₁₂' hh₁₂0 hh₁₂1
        (by simpa [hdL, hdR] using hfac)

theorem StitchTree.toBaseTree_partitionIntegral
    (isEasy : ∀ {Ω : Type u}, StitchTree Ω → Bool)
    {Ω : Type u} (t : StitchTree Ω) :
    (t.toBaseTree isEasy).partitionIntegral = t.partitionIntegral := by
  rw [StitchBaseTree.partitionIntegral_def, StitchTree.partitionIntegral_def]
  have _ := StitchTree.toBaseTree_measSpace isEasy t
  have _ := StitchTree.toBaseTree_refMeasure isEasy t
  have _ := StitchTree.toBaseTree_density isEasy t
  congr 1

theorem StitchTree.toBaseTree_targetMeasure
    (isEasy : ∀ {Ω : Type u}, StitchTree Ω → Bool)
    {Ω : Type u} (t : StitchTree Ω) :
    (t.toBaseTree isEasy).targetMeasure ≍ t.targetMeasure := by
  rw [StitchBaseTree.targetMeasure_def, StitchTree.targetMeasure_def]
  have _ := StitchTree.toBaseTree_measSpace isEasy t
  have _ := StitchTree.toBaseTree_refMeasure isEasy t
  have _ := StitchTree.toBaseTree_density isEasy t
  congr 1

theorem StitchBaseTree.Valid.isProbabilityMeasure {Ω : Type u}
    {t : StitchBaseTree Ω} (hv : t.Valid) : IsProbabilityMeasure t.refMeasure := by
  cases hv with
  | leaf _ _ μ h => exact ‹IsProbabilityMeasure μ›
  | split _ _ μ h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact ‹IsProbabilityMeasure μ›

theorem StitchBaseTree.Valid.measurable_density {Ω : Type u}
    {t : StitchBaseTree Ω} (hv : t.Valid) :
    @Measurable Ω ℝ t.measSpace _ t.density := by
  cases hv with
  | leaf _ _ _ _ hh _ _ => exact hh
  | split _ _ _ _ hh _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hh

theorem StitchBaseTree.Valid.density_nonneg {Ω : Type u}
    {t : StitchBaseTree Ω} (hv : t.Valid) (x : Ω) : 0 ≤ t.density x := by
  cases hv with
  | leaf _ _ _ _ _ hh0 _ => exact hh0 x
  | split _ _ _ _ _ hh0 _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hh0 x

theorem StitchBaseTree.Valid.density_le_one {Ω : Type u}
    {t : StitchBaseTree Ω} (hv : t.Valid) (x : Ω) : t.density x ≤ 1 := by
  cases hv with
  | leaf _ _ _ _ _ _ hh1 => exact hh1 x
  | split _ _ _ _ _ _ hh1 _ _ _ _ _ _ _ _ _ _ _ _ => exact hh1 x

/-- Single-outer-step sample space of `AR-stitch-base`: at easy leaves, a single `AR` pair
$(Z, U_1) \in \Omega \times \mathbb{R}$; at internal splits, recursive streams for `left` and
`right` together with $U_2 \in \mathbb{R}$. -/
def StitchBaseTree.StepType {Ω : Type u} : StitchBaseTree Ω → Type u
  | .leaf _ _ _ _ => Ω × ℝ
  | .split _ _ _ _ left right _ _ =>
      (ℕ → left.StepType) × ((ℕ → right.StepType) × ℝ)

/-- Measurable space structure on `t.StepType` for `StitchBaseTree`. -/
@[instance_reducible]
def StitchBaseTree.measSpaceStep {Ω : Type u} :
    (t : StitchBaseTree Ω) → MeasurableSpace t.StepType
  | .leaf mΩ _ _ _ =>
      let _ := mΩ
      inferInstanceAs (MeasurableSpace (Ω × ℝ))
  | .split _ _ _ _ left right _ _ =>
      let _ := left.measSpaceStep
      let _ := right.measSpaceStep
      inferInstanceAs (MeasurableSpace ((ℕ → left.StepType) × ((ℕ → right.StepType) × ℝ)))

instance instMeasurableSpaceBaseStepType {Ω : Type u} (t : StitchBaseTree Ω) :
    MeasurableSpace t.StepType :=
  t.measSpaceStep

/-- Single-outer-step probability measure of `AR-stitch-base`. -/
def StitchBaseTree.stepMeasure {Ω : Type u} : (t : StitchBaseTree Ω) → Measure t.StepType
  | .leaf mΩ _ μ _ =>
      let _ := mΩ
      arTrialMeasure μ
  | .split _ _ _ _ left right _ _ =>
      (streamMeasureOf left.stepMeasure).prod
        ((streamMeasureOf right.stepMeasure).prod (TauCeti.Probability.uniformMeasure 0 1))

theorem StitchBaseTree.Valid.isProbabilityMeasure_stepMeasure {Ω : Type u}
    {t : StitchBaseTree Ω} (hv : t.Valid) : IsProbabilityMeasure t.stepMeasure := by
  induction hv with
  | leaf mΩ default μ h _ _ _ =>
    let _ := mΩ
    exact inferInstanceAs (IsProbabilityMeasure (arTrialMeasure μ))
  | split mΩ default μ h _ _ _ left right _ _ _ _ _ _ _ _ _ _ ihL ihR =>
    have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
    exact inferInstanceAs (IsProbabilityMeasure
      ((streamMeasureOf left.stepMeasure).prod
        ((streamMeasureOf right.stepMeasure).prod (TauCeti.Probability.uniformMeasure 0 1))))

/-- Infinite i.i.d. outer-step stream measure of `AR-stitch-base`. -/
def StitchBaseTree.streamMeasure {Ω : Type u} (t : StitchBaseTree Ω) :
    Measure (ℕ → t.StepType) :=
  streamMeasureOf t.stepMeasure

theorem StitchBaseTree.Valid.isProbabilityMeasure_streamMeasure {Ω : Type u}
    {t : StitchBaseTree Ω} (hv : t.Valid) : IsProbabilityMeasure t.streamMeasure := by
  have := hv.isProbabilityMeasure_stepMeasure
  dsimp only [StitchBaseTree.streamMeasure]; infer_instance

/-- Paired single-outer-step acceptance event and output function of `AR-stitch-base`. -/
def StitchBaseTree.stepAcceptAndOutput {Ω : Type u} :
    (t : StitchBaseTree Ω) → Set t.StepType × (t.StepType → Ω)
  | .leaf _ _ _ h => (arAcceptEvent h, Prod.fst)
  | .split _ _ _ _ left right combine h₁₂ =>
      let recL := left.stepAcceptAndOutput
      let recR := right.stepAcceptAndOutput
      ({r | r.2.2 ≤ h₁₂
        (streamOutput recL.1 recL.2 left.default r.1)
        (streamOutput recR.1 recR.2 right.default r.2.1)},
       fun r ↦ combine
        (streamOutput recL.1 recL.2 left.default r.1)
        (streamOutput recR.1 recR.2 right.default r.2.1))

/-- Single-outer-step acceptance event of `AR-stitch-base`. -/
def StitchBaseTree.stepAccept {Ω : Type u} (t : StitchBaseTree Ω) : Set t.StepType :=
  t.stepAcceptAndOutput.1

/-- Output returned by a single outer iteration of `AR-stitch-base`. -/
def StitchBaseTree.stepOutput {Ω : Type u} (t : StitchBaseTree Ω) : t.StepType → Ω :=
  t.stepAcceptAndOutput.2

/-- Base draws consumed in a single outer iteration of `AR-stitch-base`. -/
def StitchBaseTree.stepDraws {Ω : Type u} : (t : StitchBaseTree Ω) → t.StepType → ℕ
  | .leaf _ _ _ _ => fun _ ↦ 1
  | .split _ _ _ _ left right _ _ => fun r ↦
      streamTotalCost left.stepAccept left.stepDraws r.1 +
        streamTotalCost right.stepAccept right.stepDraws r.2.1

/-- Total number of base draws of $X$ consumed by `AR-stitch-base`. -/
def StitchBaseTree.totalDraws {Ω : Type u} (t : StitchBaseTree Ω) (s : ℕ → t.StepType) : ℕ :=
  streamTotalCost t.stepAccept t.stepDraws s

/-- Output configuration returned by `AR-stitch-base`. -/
def StitchBaseTree.output {Ω : Type u} (t : StitchBaseTree Ω) (s : ℕ → t.StepType) : Ω :=
  streamOutput t.stepAccept t.stepOutput t.default s

theorem StitchBaseTree.Valid.measurableSet_stepAccept_and_measurable_step {Ω : Type u}
    {t : StitchBaseTree Ω} (hv : t.Valid) :
    MeasurableSet t.stepAccept ∧
      @Measurable t.StepType Ω t.measSpaceStep t.measSpace t.stepOutput ∧
      Measurable t.stepDraws := by
  induction hv with
  | leaf mΩ default μ h hh _ _ =>
    let _ := mΩ
    exact ⟨measurableSet_arAcceptEvent hh, measurable_fst, measurable_const⟩
  | split mΩ default μ h hh _ _ left right hleft hright combine hcomb _ h₁₂ hh₁₂ _ _ _ ihL ihR =>
    let _ := mΩ
    let _ := left.measSpace
    let _ := right.measSpace
    have hm_outL : Measurable (streamOutput left.stepAccept left.stepOutput left.default) :=
      measurable_streamOutput ihL.1 ihL.2.1 left.default
    have hm_outR : Measurable (streamOutput right.stepAccept right.stepOutput right.default) :=
      measurable_streamOutput ihR.1 ihR.2.1 right.default
    have hm_pair : Measurable fun r : (ℕ → left.StepType) × ((ℕ → right.StepType) × ℝ) ↦
        (streamOutput left.stepAccept left.stepOutput left.default r.1,
         streamOutput right.stepAccept right.stepOutput right.default r.2.1) :=
      (hm_outL.comp measurable_fst).prodMk
        (hm_outR.comp (measurable_fst.comp measurable_snd))
    have hm_drawsL : Measurable (streamTotalCost left.stepAccept left.stepDraws) :=
      measurable_streamTotalCost ihL.1 ihL.2.2
    have hm_drawsR : Measurable (streamTotalCost right.stepAccept right.stepDraws) :=
      measurable_streamTotalCost ihR.1 ihR.2.2
    exact ⟨measurableSet_le (measurable_snd.comp measurable_snd) (hh₁₂.comp hm_pair),
      hcomb.comp hm_pair,
      (hm_drawsL.comp measurable_fst).add
        (hm_drawsR.comp (measurable_fst.comp measurable_snd))⟩

/-- Structural induction establishing Lemma 5 (lines 378–384) for `AR-stitch-base(h, μ, S)`:
a.s. finite termination, exact target distribution, integrability of base draws, and exact
expected draw recurrence $r_{\mathrm{base}}(T) = (r_{\mathrm{base}}(T_1) + r_{\mathrm{base}}(T_2))
/ p_3$. -/
theorem arStitchBase_structural_properties {Ω : Type u}
    {t : StitchBaseTree Ω} (hv : t.Valid) (hZ : 0 < t.partitionIntegral) :
    (∀ᵐ s ∂t.streamMeasure, ∃ k : ℕ, s k ∈ t.stepAccept) ∧
    (@Measure.map (ℕ → t.StepType) Ω _ t.measSpace t.output t.streamMeasure = t.targetMeasure) ∧
    Integrable (fun s ↦ (t.totalDraws s : ℝ)) t.streamMeasure ∧
    (match t with
     | .leaf _ _ _ _ =>
         ∫ s, (t.totalDraws s : ℝ) ∂t.streamMeasure = (t.partitionIntegral)⁻¹
     | .split _ _ _ _ left right _ h₁₂ =>
         let p₃ := ∫ q : _ × _, h₁₂ q.1 q.2
           ∂(@Measure.prod _ _ left.measSpace right.measSpace
             left.targetMeasure right.targetMeasure)
         0 < left.partitionIntegral ∧ 0 < right.partitionIntegral ∧ 0 < p₃ ∧
         ∫ s, (t.totalDraws s : ℝ) ∂t.streamMeasure =
           p₃⁻¹ * ((∫ s, (left.totalDraws s : ℝ) ∂left.streamMeasure) +
             (∫ s, (right.totalDraws s : ℝ) ∂right.streamMeasure))) := by
  induction hv with
  | leaf mΩ default μ h hh hh0 hh1 =>
    let _ := mΩ
    dsimp only [StitchBaseTree.StepType, StitchBaseTree.partitionIntegral, StitchBaseTree.density,
      StitchBaseTree.refMeasure, StitchBaseTree.streamMeasure, StitchBaseTree.totalDraws,
      StitchBaseTree.stepMeasure, StitchBaseTree.stepAccept, StitchBaseTree.stepDraws,
      StitchBaseTree.output, StitchBaseTree.stepAcceptAndOutput, StitchBaseTree.targetMeasure,
      StitchBaseTree.default] at hZ ⊢
    have hcost_eq :
        (fun s : ℕ → _ × ℝ ↦ (streamTotalCost (arAcceptEvent h) (fun _ ↦ 1) s : ℝ)) =
          fun s ↦ (arCallCount h s : ℝ) :=
      funext fun s ↦ by
        rw [streamTotalCost_def, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        rfl
    rw [hcost_eq]
    exact ⟨ae_terminates_ar hh hh0 hh1 hZ,
      map_arOutput_arStreamMeasure default hh hh0 hh1 hZ,
      integrable_arCallCount μ hh hh0 hh1 hZ,
      integral_arCallCount_eq_inv μ hh hh0 hh1 hZ⟩
  | split mΩ default μ h hh hh0 hh1 left right hleft hright combine hcomb hmap h₁₂ hh₁₂
      hh₁₂0 hh₁₂1 hfac ihL ihR =>
    let _ := mΩ
    let _ := left.measSpace
    let _ := right.measSpace
    let t0 : StitchBaseTree _ := .split mΩ default μ h left right combine h₁₂
    have hv0 : t0.Valid := .split mΩ default μ h hh hh0 hh1 left right hleft hright
      combine hcomb hmap h₁₂ hh₁₂ hh₁₂0 hh₁₂1 hfac
    have hZ_split : 0 < ∫ q : _ × _,
        splitProductDensity left.density right.density h₁₂ q
          ∂(left.refMeasure.prod right.refMeasure) := by
      have heq := integral_comp_combine_eq_splitProductDensity hcomb hmap hh hfac
      exact heq ▸ hZ
    have := hleft.isProbabilityMeasure
    have := hright.isProbabilityMeasure
    obtain ⟨hp₁, hp₂, hp₃⟩ := pos_factors_of_integral_splitProductDensity_pos
      left.refMeasure right.refMeasure
      hleft.measurable_density hleft.density_nonneg hleft.density_le_one
      hright.measurable_density hright.density_nonneg hright.density_le_one
      hh₁₂ hh₁₂0 hh₁₂1 hZ_split
    obtain ⟨htermL, hmapL, hintL, _⟩ := ihL hp₁
    obtain ⟨htermR, hmapR, hintR, _⟩ := ihR hp₂
    set p₃ : ℝ := ∫ q : _ × _, h₁₂ q.1 q.2
      ∂(left.targetMeasure.prod right.targetMeasure)
    have : IsProbabilityMeasure left.targetMeasure := by
      have hZ_abs : 0 < ∫ x, |left.density x| ∂left.refMeasure := by
        rwa [integral_congr_ae (Filter.Eventually.of_forall fun x ↦
          abs_of_nonneg (hleft.density_nonneg x))]
      exact ProbabilityTheory.isProbabilityMeasure_rejectionTargetMeasure
        hleft.measurable_density
        ⟨zero_lt_one, Filter.Eventually.of_forall fun x ↦ by
          rw [abs_of_nonneg (hleft.density_nonneg x)]; exact hleft.density_le_one x⟩ hZ_abs
    have : IsProbabilityMeasure right.targetMeasure := by
      have hZ_abs : 0 < ∫ x, |right.density x| ∂right.refMeasure := by
        rwa [integral_congr_ae (Filter.Eventually.of_forall fun x ↦
          abs_of_nonneg (hright.density_nonneg x))]
      exact ProbabilityTheory.isProbabilityMeasure_rejectionTargetMeasure
        hright.measurable_density
        ⟨zero_lt_one, Filter.Eventually.of_forall fun x ↦ by
          rw [abs_of_nonneg (hright.density_nonneg x)]; exact hright.density_le_one x⟩ hZ_abs
    have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
    have : IsProbabilityMeasure left.streamMeasure := hleft.isProbabilityMeasure_streamMeasure
    have : IsProbabilityMeasure right.streamMeasure := hright.isProbabilityMeasure_streamMeasure
    have hmL_meas := hleft.measurableSet_stepAccept_and_measurable_step
    have hmR_meas := hright.measurableSet_stepAccept_and_measurable_step
    have hm0_meas := hv0.measurableSet_stepAccept_and_measurable_step
    have hm_outL : Measurable left.output :=
      measurable_streamOutput hmL_meas.1 hmL_meas.2.1 left.default
    have hm_outR : Measurable right.output :=
      measurable_streamOutput hmR_meas.1 hmR_meas.2.1 right.default
    let Φ : t0.StepType → (_ × _) × ℝ :=
      fun r ↦ ((left.output r.1, right.output r.2.1), r.2.2)
    have hΦ : Measurable Φ :=
      ((hm_outL.comp measurable_fst).prodMk
        (hm_outR.comp (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_snd)
    let ν_sub : Measure ((ℕ → left.StepType) × ((ℕ → right.StepType) × ℝ)) :=
      left.streamMeasure.prod
        (right.streamMeasure.prod (TauCeti.Probability.uniformMeasure 0 1))
    have hΦ_map : t0.stepMeasure.map Φ =
        (left.targetMeasure.prod right.targetMeasure).prod
          (TauCeti.Probability.uniformMeasure 0 1) := by
      let Φ' : (ℕ → left.StepType) × ((ℕ → right.StepType) × ℝ) → (_ × _) × ℝ :=
        fun r ↦ ((left.output r.1, right.output r.2.1), r.2.2)
      change ν_sub.map Φ' = _
      have hrew : Φ' = (fun q : _ × (_ × ℝ) ↦ ((q.1, q.2.1), q.2.2)) ∘
          Prod.map left.output (Prod.map right.output id) := rfl
      dsimp only [ν_sub]
      rw [hrew, ← Measure.map_map (by fun_prop)
          (hm_outL.prodMap (hm_outR.prodMap measurable_id)),
        ← Measure.map_prod_map left.streamMeasure
          (right.streamMeasure.prod (TauCeti.Probability.uniformMeasure 0 1))
          hm_outL (hm_outR.prodMap measurable_id),
        ← Measure.map_prod_map right.streamMeasure
          (TauCeti.Probability.uniformMeasure 0 1) hm_outR measurable_id,
        hmapL, hmapR, Measure.map_id]
      ext E hE
      rw [Measure.map_apply (by fun_prop) hE, Measure.prod_apply hE,
        Measure.prod_apply (hE.preimage (by fun_prop))]
      rw [lintegral_prod _ (measurable_measure_prodMk_left hE).aemeasurable]
      congr 1; ext x₁
      have hE1 :
          MeasurableSet (Prod.mk x₁ ⁻¹' (fun p : _ × (_ × ℝ) ↦ ((p.1, p.2.1), p.2.2)) ⁻¹' E) :=
        (hE.preimage (by fun_prop)).preimage (measurable_const.prodMk measurable_id)
      rw [Measure.prod_apply hE1]
      rfl
    have hacc_pre : t0.stepAccept = Φ ⁻¹' arAcceptEvent (Function.uncurry h₁₂) := by
      ext r
      simp only [mem_preimage]
      dsimp only [t0, StitchBaseTree.stepAccept, StitchBaseTree.stepAcceptAndOutput,
        StitchBaseTree.output, Φ]
      rfl
    have hacc_real : t0.stepMeasure.real t0.stepAccept = p₃ := by
      rw [hacc_pre, Measure.real, ← Measure.map_apply hΦ (measurableSet_arAcceptEvent hh₁₂),
        ← Measure.real, hΦ_map]
      exact arTrialMeasure_real_accept_eq _ hh₁₂ (fun q ↦ hh₁₂0 q.1 q.2) (fun q ↦ hh₁₂1 q.1 q.2)
    have : IsProbabilityMeasure t0.stepMeasure := hv0.isProbabilityMeasure_stepMeasure
    have hcond_step : (t0.stepMeasure[|t0.stepAccept]).map t0.stepOutput = t0.targetMeasure := by
      have hPAcc_pos : 0 < t0.stepMeasure t0.stepAccept := by
        rw [Measure.real] at hacc_real
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_pos.mpr (hacc_real.symm ▸ hp₃)
      ext B hB
      rw [Measure.map_apply hm0_meas.2.1 hB, cond_apply hm0_meas.1]
      have hset : t0.stepAccept ∩ t0.stepOutput ⁻¹' B =
          Φ ⁻¹' (arAcceptEvent (Function.uncurry h₁₂) ∩
            (Function.uncurry combine ∘ Prod.fst) ⁻¹' B) := by
        ext r
        simp only [mem_inter_iff, mem_preimage, Function.comp_apply]
        dsimp only [t0, StitchBaseTree.stepAccept, StitchBaseTree.stepOutput,
          StitchBaseTree.stepAcceptAndOutput, StitchBaseTree.output, Φ]
        rfl
      have hpre_prod : arAcceptEvent (Function.uncurry h₁₂) ∩
            (Function.uncurry combine ∘ Prod.fst) ⁻¹' B =
          arAcceptEvent (Function.uncurry h₁₂) ∩
            Prod.fst ⁻¹' (Function.uncurry combine ⁻¹' B) := by ext q; simp
      rw [hset, ← Measure.map_apply hΦ
          ((measurableSet_arAcceptEvent hh₁₂).inter ((hcomb.comp measurable_fst) hB)),
        hΦ_map, hpre_prod]
      change (t0.stepMeasure t0.stepAccept)⁻¹ *
          ((arTrialMeasure (left.targetMeasure.prod right.targetMeasure))
            (arAcceptEvent (Function.uncurry h₁₂) ∩
              Prod.fst ⁻¹' (Function.uncurry combine ⁻¹' B))) =
        t0.targetMeasure B
      rw [arTrialMeasure_accept_inter_fst (left.targetMeasure.prod right.targetMeasure) hh₁₂
        (fun q ↦ hh₁₂0 q.1 q.2) (fun q ↦ hh₁₂1 q.1 q.2) hp₃ (hcomb hB)]
      have hacc_enn : t0.stepMeasure t0.stepAccept = ENNReal.ofReal p₃ := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real, hacc_real]
      rw [hacc_enn, ← mul_assoc]
      change (ENNReal.ofReal p₃)⁻¹ * ENNReal.ofReal p₃ * _ = _
      rw [ENNReal.inv_mul_cancel (a := ENNReal.ofReal p₃)
        (ENNReal.ofReal_pos.mpr hp₃).ne' ENNReal.ofReal_ne_top, one_mul]
      dsimp only [t0, StitchBaseTree.targetMeasure, StitchBaseTree.refMeasure,
        StitchBaseTree.density]
      rw [ProbabilityTheory.rejectionTargetMeasure_apply _ _ (hcomb hB),
        ProbabilityTheory.rejectionTargetMeasure_apply μ h hB]
      have habs_g : (fun q : _ × _ ↦ ENNReal.ofReal |Function.uncurry h₁₂ q|) =
          fun q ↦ ENNReal.ofReal (h₁₂ q.1 q.2) :=
        funext fun q ↦ by rw [Function.uncurry_apply_pair, abs_of_nonneg (hh₁₂0 q.1 q.2)]
      have habs_h : (fun x : _ ↦ ENNReal.ofReal |h x|) = fun x ↦ ENNReal.ofReal (h x) :=
        funext fun x ↦ by rw [abs_of_nonneg (hh0 x)]
      rw [habs_g, habs_h]
      have hden_eq : (∫⁻ q : _ × _, ENNReal.ofReal (h₁₂ q.1 q.2)
            ∂(left.targetMeasure.prod right.targetMeasure)) = ENNReal.ofReal p₃ := by
        have hint_g : Integrable (fun q : _ × _ ↦ h₁₂ q.1 q.2)
            (left.targetMeasure.prod right.targetMeasure) :=
          Integrable.of_bound hh₁₂.aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun q ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hh₁₂0 q.1 q.2)]
              exact hh₁₂1 q.1 q.2)
        exact (ofReal_integral_eq_lintegral_ofReal hint_g
          (Filter.Eventually.of_forall fun q ↦ hh₁₂0 q.1 q.2)).symm
      have hp_prod : (∫ x, h x ∂μ) = left.partitionIntegral * right.partitionIntegral * p₃ := by
        rw [integral_comp_combine_eq_splitProductDensity hcomb hmap hh hfac]
        exact integral_splitProductDensity_eq left.refMeasure right.refMeasure
          hleft.measurable_density hleft.density_nonneg hleft.density_le_one hp₁
          hright.measurable_density hright.density_nonneg hright.density_le_one hp₂
          hh₁₂ hh₁₂0 hh₁₂1
      have hnum_eq : (∫⁻ q in Function.uncurry combine ⁻¹' B, ENNReal.ofReal (h₁₂ q.1 q.2)
            ∂(left.targetMeasure.prod right.targetMeasure)) =
          (ENNReal.ofReal (left.partitionIntegral * right.partitionIntegral))⁻¹ *
            ∫⁻ x in B, ENNReal.ofReal (h x) ∂μ := by
        rw [← lintegral_indicator (hcomb hB)]
        have hlint := lintegral_prod_rejectionTargetMeasure_eq left.refMeasure right.refMeasure
          hleft.measurable_density hleft.density_nonneg hleft.density_le_one hp₁
          hright.measurable_density hright.density_nonneg hright.density_le_one hp₂
          (g := (Function.uncurry combine ⁻¹' B).indicator
            (fun q : _ × _ ↦ ENNReal.ofReal (h₁₂ q.1 q.2)))
          (Measurable.indicator (by fun_prop) (hcomb hB))
        change ∫⁻ a, (Function.uncurry combine ⁻¹' B).indicator
            (fun q ↦ ENNReal.ofReal (h₁₂ q.1 q.2)) a
            ∂(rejectionTargetMeasure left.refMeasure left.density).prod
              (rejectionTargetMeasure right.refMeasure right.density) =
          (ENNReal.ofReal ((∫ x₁, left.density x₁ ∂left.refMeasure) *
            ∫ x₂, right.density x₂ ∂right.refMeasure))⁻¹ *
            ∫⁻ x in B, ENNReal.ofReal (h x) ∂μ
        rw [hlint]
        congr 1
        rw [← hmap]
        change ∫⁻ (q : _ × _),
            ENNReal.ofReal (left.density q.1) * ENNReal.ofReal (right.density q.2) *
              (Function.uncurry combine ⁻¹' B).indicator (fun q ↦ ENNReal.ofReal (h₁₂ q.1 q.2)) q
            ∂left.refMeasure.prod right.refMeasure =
          ∫⁻ y in B, (ENNReal.ofReal ∘ h) y
            ∂Measure.map (Function.uncurry combine) (left.refMeasure.prod right.refMeasure)
        rw [setLIntegral_map hB (ENNReal.measurable_ofReal.comp hh) hcomb,
          ← lintegral_indicator (hcomb hB)]
        congr 1; ext q
        by_cases hq : combine q.1 q.2 ∈ B
        · have hq' : q ∈ Function.uncurry combine ⁻¹' B := hq
          simp only [Set.indicator_of_mem hq', Function.comp_apply]
          dsimp only [Function.uncurry]
          rw [hfac q.1 q.2,
            ENNReal.ofReal_mul (mul_nonneg (hleft.density_nonneg q.1) (hright.density_nonneg q.2)),
            ENNReal.ofReal_mul (hleft.density_nonneg q.1)]
        · have hq' : q ∉ Function.uncurry combine ⁻¹' B := hq
          simp [Set.indicator_of_notMem hq']
      change (∫⁻ q, ENNReal.ofReal (h₁₂ q.1 q.2) ∂(left.targetMeasure.prod right.targetMeasure))⁻¹ *
          (∫⁻ q in Function.uncurry combine ⁻¹' B, ENNReal.ofReal (h₁₂ q.1 q.2)
            ∂(left.targetMeasure.prod right.targetMeasure)) =
        (∫⁻ x, ENNReal.ofReal (h x) ∂μ)⁻¹ * ∫⁻ x in B, ENNReal.ofReal (h x) ∂μ
      rw [hden_eq, hnum_eq]
      have hZ_lint : (∫⁻ x, ENNReal.ofReal (h x) ∂μ) = ENNReal.ofReal (∫ x, h x ∂μ) := by
        have hint_h : Integrable h μ :=
          Integrable.of_bound hh.aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hh0 x)]; exact hh1 x)
        exact (ofReal_integral_eq_lintegral_ofReal hint_h
          (Filter.Eventually.of_forall hh0)).symm
      have hZ12 : 0 ≤ left.partitionIntegral * right.partitionIntegral := mul_nonneg hp₁.le hp₂.le
      rw [hZ_lint, hp_prod,
        ENNReal.ofReal_mul (p := left.partitionIntegral * right.partitionIntegral) (q := p₃) hZ12,
        ENNReal.mul_inv
          (a := ENNReal.ofReal (left.partitionIntegral * right.partitionIntegral))
          (b := ENNReal.ofReal p₃)
          (Or.inl (ENNReal.ofReal_pos.mpr (mul_pos hp₁ hp₂)).ne')
          (Or.inl ENNReal.ofReal_ne_top)]
      ac_rfl
    have hm_drawsL : Measurable (fun s ↦ (left.totalDraws s : ℝ)) :=
      (Measurable.of_discrete (f := Nat.cast)).comp
        (measurable_streamTotalCost hmL_meas.1 hmL_meas.2.2)
    have hm_drawsR : Measurable (fun s ↦ (right.totalDraws s : ℝ)) :=
      (Measurable.of_discrete (f := Nat.cast)).comp
        (measurable_streamTotalCost hmR_meas.1 hmR_meas.2.2)
    let ν_sub : Measure ((ℕ → left.StepType) × ((ℕ → right.StepType) × ℝ)) :=
      left.streamMeasure.prod
        (right.streamMeasure.prod (TauCeti.Probability.uniformMeasure 0 1))
    have hm1 : t0.stepMeasure.map Prod.fst = left.streamMeasure := by
      change ν_sub.map Prod.fst = left.streamMeasure
      dsimp only [ν_sub]; rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hm2 : t0.stepMeasure.map (Prod.fst ∘ Prod.snd) = right.streamMeasure := by
      change ν_sub.map (Prod.fst ∘ Prod.snd) = right.streamMeasure
      dsimp only [ν_sub]
      rw [← Measure.map_map measurable_fst measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul,
        Measure.map_fst_prod, measure_univ, one_smul]
    have h1_int : Integrable (fun r : t0.StepType ↦ (left.totalDraws r.1 : ℝ)) t0.stepMeasure :=
      (hm1 ▸ hintL).comp_measurable measurable_fst
    have h2_int :
        Integrable (fun r : t0.StepType ↦ (right.totalDraws r.2.1 : ℝ)) t0.stepMeasure :=
      (hm2 ▸ hintR).comp_measurable (measurable_fst.comp measurable_snd)
    have : IsProbabilityMeasure t0.stepMeasure := hv0.isProbabilityMeasure_stepMeasure
    have hint_stepDraws : Integrable (fun r ↦ (t0.stepDraws r : ℝ)) t0.stepMeasure := by
      have hfun : (fun r : t0.StepType ↦ (t0.stepDraws r : ℝ)) =
          fun r ↦ (left.totalDraws r.1 : ℝ) + (right.totalDraws r.2.1 : ℝ) :=
        funext fun r ↦ by simp [t0, StitchBaseTree.stepDraws, StitchBaseTree.totalDraws]
      rw [hfun]; exact h1_int.add h2_int
    have hcost_pair := integrable_and_integral_streamTotalCost t0.stepMeasure hm0_meas.1
      (hacc_real.symm ▸ hp₃) hm0_meas.2.2 hint_stepDraws
    have heval1 : ∫ r, (left.totalDraws r.1 : ℝ) ∂t0.stepMeasure =
        ∫ s, (left.totalDraws s : ℝ) ∂left.streamMeasure := by
      have h := integral_map (μ := t0.stepMeasure) (φ := Prod.fst)
        (f := fun s ↦ (left.totalDraws s : ℝ))
        measurable_fst.aemeasurable hm_drawsL.aestronglyMeasurable
      have hm1' : Measure.map Prod.fst t0.stepMeasure = left.streamMeasure := by
        convert hm1
      exact h.symm.trans (congrArg (fun ν ↦ ∫ s, (left.totalDraws s : ℝ) ∂ν) hm1')
    have heval2 : ∫ r, (right.totalDraws r.2.1 : ℝ) ∂t0.stepMeasure =
        ∫ s, (right.totalDraws s : ℝ) ∂right.streamMeasure := by
      have h := integral_map (μ := t0.stepMeasure) (φ := Prod.fst ∘ Prod.snd)
        (f := fun s ↦ (right.totalDraws s : ℝ))
        (measurable_fst.comp measurable_snd).aemeasurable hm_drawsR.aestronglyMeasurable
      have hm2' : Measure.map (Prod.fst ∘ Prod.snd) t0.stepMeasure = right.streamMeasure := by
        convert hm2
      exact h.symm.trans (congrArg (fun ν ↦ ∫ s, (right.totalDraws s : ℝ) ∂ν) hm2')
    refine ⟨ae_streamTerminates hm0_meas.1 (hacc_real.symm ▸ hp₃),
      map_streamOutput t0.stepMeasure hm0_meas.1 (hacc_real.symm ▸ hp₃)
        hm0_meas.2.1 default |>.trans hcond_step,
      hcost_pair.1, hp₁, hp₂, hp₃, ?_⟩
    have hfun : (fun r : t0.StepType ↦ (t0.stepDraws r : ℝ)) =
        fun r ↦ (left.totalDraws r.1 : ℝ) + (right.totalDraws r.2.1 : ℝ) :=
      funext fun r ↦ by simp [t0, StitchBaseTree.stepDraws, StitchBaseTree.totalDraws]
    have hrec := hcost_pair.2
    rw [hacc_real, hfun, integral_add h1_int h2_int, heval1, heval2] at hrec
    exact hrec

/-- Lemma 5 (termination, lines 378–380): when $Z_h > 0$, `AR-stitch-base(h, μ, S)` terminates
in finite time with probability 1. -/
theorem ae_terminates_arStitchBase {Ω : Type u}
    {t : StitchBaseTree Ω} (hv : t.Valid) (hZ : 0 < t.partitionIntegral) :
    ∀ᵐ s ∂t.streamMeasure, ∃ k : ℕ, s k ∈ t.stepAccept :=
  (arStitchBase_structural_properties hv hZ).1

/-- Lemma 5 (integrability of base draw count): when $Z_h > 0$, the total number of base draws
sampled by `AR-stitch-base` is integrable. -/
theorem integrable_arStitchBaseTotalDraws {Ω : Type u}
    {t : StitchBaseTree Ω} (hv : t.Valid) (hZ : 0 < t.partitionIntegral) :
    Integrable (fun s ↦ (t.totalDraws s : ℝ)) t.streamMeasure :=
  (arStitchBase_structural_properties hv hZ).2.2.1

/-- Lemma 5 (one-step local correctness / FTPS oracle invariance): replacing the tail recursive
call of `AR-stitch-base` with an independent oracle draw from the target law yields the exact
target law `t.targetMeasure`. -/
theorem arStitchBase_local_correct {Ω : Type u}
    {t : StitchBaseTree Ω} (hv : t.Valid) (hZ : 0 < t.partitionIntegral) :
    let _ := t.measSpace
    (t.stepMeasure.prod t.targetMeasure).map
        (fun q : t.StepType × Ω ↦
          @ite _ (q.1 ∈ t.stepAccept) (Classical.propDecidable _) (t.stepOutput q.1) q.2) =
      t.targetMeasure := by
  let _ := t.measSpace
  have := hv.isProbabilityMeasure
  have := hv.isProbabilityMeasure_stepMeasure
  have := hv.isProbabilityMeasure_streamMeasure
  have hZ_abs : 0 < ∫ x, |t.density x| ∂t.refMeasure := by
    rwa [integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      abs_of_nonneg (hv.density_nonneg x))]
  have : IsProbabilityMeasure t.targetMeasure :=
    ProbabilityTheory.isProbabilityMeasure_rejectionTargetMeasure hv.measurable_density
      ⟨zero_lt_one, Filter.Eventually.of_forall fun x ↦ by
        rw [abs_of_nonneg (hv.density_nonneg x)]; exact hv.density_le_one x⟩ hZ_abs
  have hm := hv.measurableSet_stepAccept_and_measurable_step
  have hmap_out := (arStitchBase_structural_properties hv hZ).2.1
  have hpos_acc : 0 < t.stepMeasure.real t.stepAccept := by
    have hterm : t.streamMeasure {s : ℕ → t.StepType | ∃ k : ℕ, s k ∈ t.stepAccept}ᶜ = 0 :=
      ae_iff.mp (ae_terminates_arStitchBase hv hZ)
    by_contra hle; push Not at hle
    have h0 : t.stepMeasure t.stepAccept = 0 := by
      have hnonneg : 0 ≤ t.stepMeasure.real t.stepAccept := measureReal_nonneg
      have hreal0 : t.stepMeasure.real t.stepAccept = 0 := le_antisymm hle hnonneg
      rw [Measure.real] at hreal0
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), hreal0, ENNReal.ofReal_zero]
    have hsub : {s : ℕ → t.StepType | ∃ k : ℕ, s k ∈ t.stepAccept} ⊆
        ⋃ k : ℕ, (fun s : ℕ → t.StepType ↦ s k) ⁻¹' t.stepAccept :=
      fun s ⟨k, hk⟩ ↦ mem_iUnion.mpr ⟨k, hk⟩
    have hnull : t.streamMeasure {s : ℕ → t.StepType | ∃ k : ℕ, s k ∈ t.stepAccept} = 0 := by
      refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
      have hpi : (fun s : ℕ → t.StepType ↦ s k) ⁻¹' t.stepAccept =
          (↑({k} : Finset ℕ) : Set ℕ).pi (fun _ ↦ t.stepAccept) := by ext s; simp
      rw [hpi, StitchBaseTree.streamMeasure, streamMeasureOf_def,
        Measure.infinitePi_pi _ (fun _ _ ↦ hm.1)]
      simp [h0]
    have huniv : t.streamMeasure (univ : Set (ℕ → t.StepType)) = 0 := by
      rw [← Set.union_compl_self {s : ℕ → t.StepType | ∃ k : ℕ, s k ∈ t.stepAccept}]
      exact le_antisymm ((measure_union_le _ _).trans_eq (by rw [hnull, hterm, add_zero])) bot_le
    simp at huniv
  have hπ_eq : t.targetMeasure = (t.stepMeasure[|t.stepAccept]).map t.stepOutput :=
    hmap_out.symm.trans (map_streamOutput t.stepMeasure hm.1 hpos_acc hm.2.1 t.default)
  exact stream_local_correct t.stepMeasure hm.1 hpos_acc hm.2.1 hπ_eq

/-- Lemma 5 (exact output distribution, lines 378–384): when $Z_h > 0$, `AR-stitch-base(h, μ, S)`
produces an output distributed according to the exact normalized target measure
`t.targetMeasure`. -/
theorem map_arStitchBaseOutput_eq_rejectionTargetMeasure {Ω : Type u}
    {t : StitchBaseTree Ω} (hv : t.Valid) (hZ : 0 < t.partitionIntegral) :
    @Measure.map (ℕ → t.StepType) Ω _ t.measSpace t.output t.streamMeasure = t.targetMeasure :=
  (arStitchBase_structural_properties hv hZ).2.1

/-- Lemma 5 (expected draw recurrence, lines 381–384): at any internal split node of a valid
`StitchBaseTree` with $Z_h > 0$, the expected total number of base draws satisfies
$r_{\mathrm{base}}(T) = (r_{\mathrm{base}}(T_1) + r_{\mathrm{base}}(T_2)) / p_3$. -/
theorem integral_arStitchBaseTotalDraws_eq {Ω₁ Ω₂ Ω : Type u}
    {mΩ : MeasurableSpace Ω}
    {default : Ω} {μ : Measure Ω} {h : Ω → ℝ}
    {left : StitchBaseTree Ω₁} {right : StitchBaseTree Ω₂}
    {combine : Ω₁ → Ω₂ → Ω} {h₁₂ : Ω₁ → Ω₂ → ℝ}
    (hv : (StitchBaseTree.split mΩ default μ h left right combine h₁₂).Valid)
    (hZ : 0 < (StitchBaseTree.split mΩ default μ h left right combine h₁₂).partitionIntegral) :
    let t := StitchBaseTree.split mΩ default μ h left right combine h₁₂
    let p₃ := ∫ q : Ω₁ × Ω₂, h₁₂ q.1 q.2
      ∂(@Measure.prod Ω₁ Ω₂ left.measSpace right.measSpace
        left.targetMeasure right.targetMeasure)
    ∫ s, (t.totalDraws s : ℝ) ∂t.streamMeasure =
      p₃⁻¹ * ((∫ s, (left.totalDraws s : ℝ) ∂left.streamMeasure) +
        (∫ s, (right.totalDraws s : ℝ) ∂right.streamMeasure)) :=
  (arStitchBase_structural_properties hv hZ).2.2.2.2.2.2

end BaseStitch

end Papers.arxiv_2012_08665
