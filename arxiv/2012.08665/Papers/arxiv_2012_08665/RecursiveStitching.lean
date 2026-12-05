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

public import Papers.arxiv_2012_08665.SplitAndRecurrence

/-!
# Recursive Stitching (`AR-stitch`)

Formalization of the recursive stitching algorithm `AR-stitch(h, μ, S)` (Lemmas 3 and 4,
lines 244–356 of `draft-svmult.tex`) of Mark Huber,
*Generating from the Strauss Process using stitching* (`arXiv:2012.08665v1`).

## Main declarations

- Recursive partition tree & `AR-stitch`: `StitchTree`, `StitchTree.Valid`,
  `StitchTree.StepType`, `StitchTree.stepMeasure`, `StitchTree.stepAccept`,
  `StitchTree.stepOutput`, `StitchTree.stepDraws`, `StitchTree.streamMeasure`,
  `StitchTree.totalDraws`, `StitchTree.output`.
- Lemma 3 (Equation (6) recurrence, finite expected draws, and a.s. termination):
  `integral_arStitchTotalDraws_eq`, `integrable_arStitchTotalDraws`,
  `expected_draws_arStitch_le`, `ae_terminates_arStitch`.
- Lemma 4 (FTPS local correctness Equations (10)–(12) and exact target law):
  `arStitch_local_correct`, `map_arStitchOutput_eq_rejectionTargetMeasure`.

## Source correspondence

- `draft-svmult.tex` (Section 2.1, lines 244–356):
  - Lines 244–258 (`AR-stitch(h, μ, S)`): `StitchTree`, `StitchTree.stepMeasure`,
    `StitchTree.stepAccept`, `StitchTree.stepOutput`, `StitchTree.stepDraws`,
    `StitchTree.streamMeasure`, `StitchTree.totalDraws`, `StitchTree.output`.
  - Lines 262–304 (Lemma 3, Equation (6)): `integral_arStitchTotalDraws_eq`,
    `integrable_arStitchTotalDraws`, `expected_draws_arStitch_le`, `ae_terminates_arStitch`.
  - Lines 306–356 (Lemma 4, Equations (10)–(12)): `arStitch_local_correct`,
    `map_arStitchOutput_eq_rejectionTargetMeasure`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2012_08665

/-! ### 1. Recursive binary partition tree and `AR-stitch(h, μ, S)` -/

section RecursiveStitch

universe u

/-- Inductive binary partition tree encoding a recursive splitting strategy for `AR-stitch`:
each node carries a measurable space, fallback element, reference measure `μ`, unnormalized density
`h`, and at internal `split` nodes a pair of child trees together with a combination map `combine`
and cross-boundary penalty factor `h₁₂`. -/
inductive StitchTree : (Ω : Type u) → Type (u + 1)
  | leaf {Ω : Type u} (mΩ : MeasurableSpace Ω) (default : Ω) (μ : Measure Ω) (h : Ω → ℝ) :
      StitchTree Ω
  | split {Ω₁ Ω₂ Ω : Type u} (mΩ : MeasurableSpace Ω)
      (default : Ω) (μ : Measure Ω) (h : Ω → ℝ)
      (left : StitchTree Ω₁) (right : StitchTree Ω₂)
      (combine : Ω₁ → Ω₂ → Ω) (h₁₂ : Ω₁ → Ω₂ → ℝ) : StitchTree Ω

/-- Measurable space stored at the root of a `StitchTree`. -/
@[instance_reducible]
def StitchTree.measSpace {Ω : Type u} : StitchTree Ω → MeasurableSpace Ω
  | .leaf mΩ _ _ _ => mΩ
  | .split mΩ _ _ _ _ _ _ _ => mΩ

/-- Fallback output element on the null non-terminating event. -/
def StitchTree.default {Ω : Type u} : StitchTree Ω → Ω
  | .leaf _ d _ _ => d
  | .split _ d _ _ _ _ _ _ => d

/-- Reference probability measure $\mu$ at the root of a `StitchTree`. -/
def StitchTree.refMeasure {Ω : Type u} : (t : StitchTree Ω) → @Measure Ω t.measSpace
  | .leaf _ _ μ _ => μ
  | .split _ _ μ _ _ _ _ _ => μ

/-- Unnormalized penalty density $h_S : \Omega \to [0, 1]$ at the root of a `StitchTree`. -/
def StitchTree.density {Ω : Type u} : StitchTree Ω → Ω → ℝ
  | .leaf _ _ _ h => h
  | .split _ _ _ h _ _ _ _ => h

/-- Normalizing constant $Z_h = \int h_S\,\mathrm{d}\mu$ at the root of a `StitchTree`. -/
def StitchTree.partitionIntegral {Ω : Type u} (t : StitchTree Ω) : ℝ :=
  ∫ x, t.density x ∂t.refMeasure

theorem StitchTree.partitionIntegral_def {Ω : Type u} (t : StitchTree Ω) :
    t.partitionIntegral = ∫ x, t.density x ∂t.refMeasure := rfl

/-- Normalized target probability measure $\pi = \mathrm{RejectionTarget}(\mu, h_S)$ at the root of
a `StitchTree`. -/
def StitchTree.targetMeasure {Ω : Type u} (t : StitchTree Ω) : @Measure Ω t.measSpace :=
  @ProbabilityTheory.rejectionTargetMeasure Ω t.measSpace t.refMeasure t.density

theorem StitchTree.targetMeasure_def {Ω : Type u} (t : StitchTree Ω) :
    t.targetMeasure =
      @ProbabilityTheory.rejectionTargetMeasure Ω t.measSpace t.refMeasure t.density := rfl

/-- Structural and measure-theoretic validity of a recursive partition tree `StitchTree`: every
node carries a probability measure and measurable $[0, 1]$-valued density, and every internal split
preserves the product reference measure and factorizes $h(x_1 \cup x_2) = h_1(x_1) h_2(x_2)
h_{12}(x_1, x_2)$. -/
inductive StitchTree.Valid : ∀ {Ω : Type u}, StitchTree Ω → Prop
  | leaf {Ω : Type u} (mΩ : MeasurableSpace Ω) (default : Ω) (μ : Measure Ω)
      [IsProbabilityMeasure μ] (h : Ω → ℝ)
      (hh : @Measurable Ω ℝ mΩ _ h) (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1) :
      StitchTree.Valid (.leaf mΩ default μ h)
  | split {Ω₁ Ω₂ Ω : Type u} (mΩ : MeasurableSpace Ω)
      (default : Ω) (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Ω → ℝ)
      (hh : @Measurable Ω ℝ mΩ _ h) (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1)
      (left : StitchTree Ω₁) (right : StitchTree Ω₂)
      (hleft : StitchTree.Valid left) (hright : StitchTree.Valid right)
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
      StitchTree.Valid (.split mΩ default μ h left right combine h₁₂)

theorem StitchTree.Valid.isProbabilityMeasure {Ω : Type u}
    {t : StitchTree Ω} (hv : t.Valid) : IsProbabilityMeasure t.refMeasure := by
  cases hv with
  | leaf _ _ μ h => exact ‹IsProbabilityMeasure μ›
  | split _ _ μ h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact ‹IsProbabilityMeasure μ›

theorem StitchTree.Valid.measurable_density {Ω : Type u}
    {t : StitchTree Ω} (hv : t.Valid) :
    @Measurable Ω ℝ t.measSpace _ t.density := by
  cases hv with
  | leaf _ _ _ _ hh _ _ => exact hh
  | split _ _ _ _ hh _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hh

theorem StitchTree.Valid.density_nonneg {Ω : Type u}
    {t : StitchTree Ω} (hv : t.Valid) (x : Ω) : 0 ≤ t.density x := by
  cases hv with
  | leaf _ _ _ _ _ hh0 _ => exact hh0 x
  | split _ _ _ _ _ hh0 _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hh0 x

theorem StitchTree.Valid.density_le_one {Ω : Type u}
    {t : StitchTree Ω} (hv : t.Valid) (x : Ω) : t.density x ≤ 1 := by
  cases hv with
  | leaf _ _ _ _ _ _ hh1 => exact hh1 x
  | split _ _ _ _ _ _ hh1 _ _ _ _ _ _ _ _ _ _ _ _ => exact hh1 x

theorem StitchTree.Valid.partitionIntegral_le_one {Ω : Type u}
    {t : StitchTree Ω} (hv : t.Valid) : t.partitionIntegral ≤ 1 := by
  let _ := t.measSpace
  have := hv.isProbabilityMeasure
  have hint : Integrable t.density t.refMeasure :=
    Integrable.of_bound hv.measurable_density.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hv.density_nonneg x)]
        exact hv.density_le_one x)
  calc t.partitionIntegral ≤ ∫ _ : Ω, (1 : ℝ) ∂t.refMeasure :=
        integral_mono hint (integrable_const 1) hv.density_le_one
    _ = 1 := by simp

/-- Sample space of a single outer iteration of `AR-stitch` on `t`: at a leaf, a single pair
$(Z, U_1) \in \Omega \times \mathbb{R}$; at an internal split, $(Z, U_1)$ together with
independent recursive execution streams for `left` and `right` and $U_2 \in \mathbb{R}$. -/
def StitchTree.StepType {Ω : Type u} : StitchTree Ω → Type u
  | .leaf _ _ _ _ => Ω × ℝ
  | .split _ _ _ _ left right _ _ =>
      (Ω × ℝ) × ((ℕ → left.StepType) × ((ℕ → right.StepType) × ℝ))

/-- Measurable space structure on `t.StepType`. -/
@[instance_reducible]
def StitchTree.measSpaceStep {Ω : Type u} : (t : StitchTree Ω) → MeasurableSpace t.StepType
  | .leaf mΩ _ _ _ =>
      let _ := mΩ
      inferInstanceAs (MeasurableSpace (Ω × ℝ))
  | .split mΩ _ _ _ left right _ _ =>
      let _ := mΩ
      let _ := left.measSpaceStep
      let _ := right.measSpaceStep
      inferInstanceAs (MeasurableSpace
        ((Ω × ℝ) × ((ℕ → left.StepType) × ((ℕ → right.StepType) × ℝ))))

instance instMeasurableSpaceStepType {Ω : Type u} (t : StitchTree Ω) :
    MeasurableSpace t.StepType :=
  t.measSpaceStep

/-- Single-outer-step probability measure of `AR-stitch` on `t`. -/
def StitchTree.stepMeasure {Ω : Type u} : (t : StitchTree Ω) → Measure t.StepType
  | .leaf mΩ _ μ _ =>
      let _ := mΩ
      arTrialMeasure μ
  | .split mΩ _ μ _ left right _ _ =>
      let _ := mΩ
      (arTrialMeasure μ).prod
        ((streamMeasureOf left.stepMeasure).prod
          ((streamMeasureOf right.stepMeasure).prod (TauCeti.Probability.uniformMeasure 0 1)))

theorem StitchTree.Valid.isProbabilityMeasure_stepMeasure {Ω : Type u}
    {t : StitchTree Ω} (hv : t.Valid) : IsProbabilityMeasure t.stepMeasure := by
  induction hv with
  | leaf mΩ default μ h _ _ _ =>
    let _ := mΩ
    exact inferInstanceAs (IsProbabilityMeasure (arTrialMeasure μ))
  | split mΩ default μ h _ _ _ left right _ _ _ _ _ _ _ _ _ _ ihL ihR =>
    let _ := mΩ
    have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
    exact inferInstanceAs (IsProbabilityMeasure
      ((arTrialMeasure μ).prod
        ((streamMeasureOf left.stepMeasure).prod
          ((streamMeasureOf right.stepMeasure).prod (TauCeti.Probability.uniformMeasure 0 1)))))

/-- Infinite i.i.d. outer-step stream measure of `AR-stitch` on `t`. -/
def StitchTree.streamMeasure {Ω : Type u} (t : StitchTree Ω) : Measure (ℕ → t.StepType) :=
  streamMeasureOf t.stepMeasure

theorem StitchTree.Valid.isProbabilityMeasure_streamMeasure {Ω : Type u}
    {t : StitchTree Ω} (hv : t.Valid) : IsProbabilityMeasure t.streamMeasure := by
  have := hv.isProbabilityMeasure_stepMeasure
  dsimp only [StitchTree.streamMeasure]
  infer_instance

/-- Joint pair `(t.stepAccept, t.stepOutput)` defined by structural recursion on `t`. -/
def StitchTree.stepAcceptAndOutput {Ω : Type u} :
    (t : StitchTree Ω) → Set t.StepType × (t.StepType → Ω)
  | .leaf _ _ _ h => (arAcceptEvent h, Prod.fst)
  | .split _ _ _ h left right combine h₁₂ =>
      let accL := left.stepAcceptAndOutput.1
      let outL := left.stepAcceptAndOutput.2
      let accR := right.stepAcceptAndOutput.1
      let outR := right.stepAcceptAndOutput.2
      ({q | q.1.2 ≤ h q.1.1 ∨
        (h q.1.1 < q.1.2 ∧
          q.2.2.2 ≤ h₁₂
            (streamOutput accL outL left.default q.2.1)
            (streamOutput accR outR right.default q.2.2.1))},
       fun q ↦ if q.1.2 ≤ h q.1.1 then q.1.1
        else combine
          (streamOutput accL outL left.default q.2.1)
          (streamOutput accR outR right.default q.2.2.1))

/-- Single-outer-step acceptance event of `AR-stitch`: either $U_1 \le h_S(Z)$ at Line 1, or
$U_1 > h_S(Z)$ and $U_2 \le h_{S_1, S_2}(X_1 \cup X_2)$ at Line 5. -/
def StitchTree.stepAccept {Ω : Type u} (t : StitchTree Ω) : Set t.StepType :=
  t.stepAcceptAndOutput.1

/-- Output configuration returned by a single outer iteration of `AR-stitch` (Lines 1 and 5). -/
def StitchTree.stepOutput {Ω : Type u} (t : StitchTree Ω) : t.StepType → Ω :=
  t.stepAcceptAndOutput.2

/-- Number of base draws of $X$ consumed in a single outer iteration of `AR-stitch`: $1$ draw if
accepted at Line 1, and $1 + N(T_1) + N(T_2)$ draws otherwise (line 271). -/
def StitchTree.stepDraws {Ω : Type u} : (t : StitchTree Ω) → t.StepType → ℕ
  | .leaf _ _ _ _ => fun _ ↦ 1
  | .split _ _ _ h left right _ _ => fun q ↦
      if q.1.2 ≤ h q.1.1 then 1
      else 1 +
        streamTotalCost left.stepAccept left.stepDraws q.2.1 +
        streamTotalCost right.stepAccept right.stepDraws q.2.2.1

/-- Number of outer recursive calls to `AR-stitch` on `t` (Line 6 tail loop). -/
def StitchTree.outerCallCount {Ω : Type u} (t : StitchTree Ω) (s : ℕ → t.StepType) : ℕ :=
  streamStopCount t.stepAccept s

/-- Total number of base draws of $X$ consumed by `AR-stitch` across all outer calls. -/
def StitchTree.totalDraws {Ω : Type u} (t : StitchTree Ω) (s : ℕ → t.StepType) : ℕ :=
  streamTotalCost t.stepAccept t.stepDraws s

/-- Sample returned by `AR-stitch` along `s` (falling back to `t.default` on the null
non-terminating set). -/
def StitchTree.output {Ω : Type u} (t : StitchTree Ω) (s : ℕ → t.StepType) : Ω :=
  streamOutput t.stepAccept t.stepOutput t.default s

theorem StitchTree.Valid.measurableSet_stepAccept_and_measurable_step {Ω : Type u}
    {t : StitchTree Ω} (hv : t.Valid) :
    MeasurableSet t.stepAccept ∧
      @Measurable t.StepType Ω t.measSpaceStep t.measSpace t.stepOutput ∧
      Measurable t.stepDraws := by
  induction hv with
  | leaf mΩ default μ h hh _ _ =>
    let _ := mΩ
    refine ⟨measurableSet_arAcceptEvent hh, measurable_fst, measurable_const⟩
  | @split Ω₁ Ω₂ Ω' mΩ default μ _ h hh _ _ left right hleft hright combine hcomb _
      h₁₂ hh₁₂ _ _ _ ihL ihR =>
    let _ := mΩ
    let _ := left.measSpace
    let _ := right.measSpace
    have hm_outL : Measurable (streamOutput left.stepAccept left.stepOutput left.default) :=
      measurable_streamOutput ihL.1 ihL.2.1 left.default
    have hm_outR : Measurable (streamOutput right.stepAccept right.stepOutput right.default) :=
      measurable_streamOutput ihR.1 ihR.2.1 right.default
    have hm_pair :
        Measurable fun q : (Ω' × ℝ) × ((ℕ → left.StepType) × ((ℕ → right.StepType) × ℝ)) ↦
          (streamOutput left.stepAccept left.stepOutput left.default q.2.1,
           streamOutput right.stepAccept right.stepOutput right.default q.2.2.1) :=
      (hm_outL.comp (measurable_fst.comp measurable_snd)).prodMk
        (hm_outR.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    have hm_line1 : MeasurableSet
        {q : (Ω' × ℝ) × ((ℕ → left.StepType) × ((ℕ → right.StepType) × ℝ)) |
          q.1.2 ≤ h q.1.1} :=
      measurableSet_le (measurable_snd.comp measurable_fst)
        (hh.comp (measurable_fst.comp measurable_fst))
    have hm_line5 : MeasurableSet
        {q : (Ω' × ℝ) × ((ℕ → left.StepType) × ((ℕ → right.StepType) × ℝ)) |
          q.2.2.2 ≤ h₁₂
            (streamOutput left.stepAccept left.stepOutput left.default q.2.1)
            (streamOutput right.stepAccept right.stepOutput right.default q.2.2.1)} :=
      measurableSet_le (measurable_snd.comp (measurable_snd.comp measurable_snd))
        (hh₁₂.comp hm_pair)
    have hset_eq :
        (StitchTree.split mΩ default μ h left right combine h₁₂).stepAccept =
          {q : (Ω' × ℝ) × ((ℕ → left.StepType) × ((ℕ → right.StepType) × ℝ)) |
            q.1.2 ≤ h q.1.1} ∪
            ({q : (Ω' × ℝ) × ((ℕ → left.StepType) × ((ℕ → right.StepType) × ℝ)) |
              q.1.2 ≤ h q.1.1}ᶜ ∩
              {q : (Ω' × ℝ) × ((ℕ → left.StepType) × ((ℕ → right.StepType) × ℝ)) |
                q.2.2.2 ≤ h₁₂
                  (streamOutput left.stepAccept left.stepOutput left.default q.2.1)
                  (streamOutput right.stepAccept right.stepOutput right.default q.2.2.1)}) := by
      dsimp only [StitchTree.StepType, StitchTree.stepAccept, StitchTree.stepOutput,
        StitchTree.stepAcceptAndOutput]
      ext q
      simp only [mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
      by_cases hq : q.1.2 ≤ h q.1.1
      · simp [hq]
      · have hlt : h q.1.1 < q.1.2 := not_le.mp hq
        simp [hq, hlt]
    refine ⟨?_, ?_, ?_⟩
    · rw [hset_eq]; exact hm_line1.union (hm_line1.compl.inter hm_line5)
    · exact (measurable_fst.comp measurable_fst).ite hm_line1 (hcomb.comp hm_pair)
    · have hm_drawsL : Measurable (streamTotalCost left.stepAccept left.stepDraws) :=
        measurable_streamTotalCost ihL.1 ihL.2.2
      have hm_drawsR : Measurable (streamTotalCost right.stepAccept right.stepDraws) :=
        measurable_streamTotalCost ihR.1 ihR.2.2
      have hm_sum : Measurable
          fun q : (Ω' × ℝ) × ((ℕ → left.StepType) × ((ℕ → right.StepType) × ℝ)) ↦
            1 + streamTotalCost left.stepAccept left.stepDraws q.2.1 +
              streamTotalCost right.stepAccept right.stepDraws q.2.2.1 :=
        (measurable_const.add (hm_drawsL.comp (measurable_fst.comp measurable_snd))).add
          (hm_drawsR.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
      exact measurable_const.ite hm_line1 hm_sum

/-! ### 2. Structural induction: Equation (6), Lemma 3, and Lemma 4 -/

/-- Joint acceptance-and-event measure identity for a single `AR(h, μ, S)` trial:
`(μ ⊗ Unif(0, 1))(A_h ∩ (B × ℝ)) = Z_h · RejectionTarget(μ, h)(B)`. -/
lemma arTrialMeasure_accept_inter_fst {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {h : Ω → ℝ}
    (hh : Measurable h) (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1)
    (hZ : 0 < ∫ x, h x ∂μ) {B : Set Ω} (hB : MeasurableSet B) :
    (arTrialMeasure μ) (arAcceptEvent h ∩ Prod.fst ⁻¹' B) =
      ENNReal.ofReal (∫ x, h x ∂μ) * ProbabilityTheory.rejectionTargetMeasure μ h B := by
  have hZ_abs : 0 < ∫ x, |h x| ∂μ := by
    rwa [integral_congr_ae (Filter.Eventually.of_forall fun x ↦ abs_of_nonneg (hh0 x))]
  have : IsProbabilityMeasure (ProbabilityTheory.rejectionTargetMeasure μ h) :=
    ProbabilityTheory.isProbabilityMeasure_rejectionTargetMeasure hh
      ⟨zero_lt_one, Filter.Eventually.of_forall fun x ↦ by
        rw [abs_of_nonneg (hh0 x)]; exact hh1 x⟩ hZ_abs
  have hacc_eq := arTrialMeasure_real_accept_eq μ hh hh0 hh1
  have hpos_acc : 0 < (arTrialMeasure μ).real (arAcceptEvent h) := hacc_eq.symm ▸ hZ
  have hPAcc_pos : 0 < (arTrialMeasure μ) (arAcceptEvent h) := by
    rw [Measure.real] at hpos_acc
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_pos.mpr hpos_acc
  have hcond := congrArg (fun ν : Measure Ω ↦ ν B) (cond_arTrialMeasure_map_fst μ hh hh0 hh1)
  rw [Measure.map_apply measurable_fst hB, cond_apply (measurableSet_arAcceptEvent hh)] at hcond
  have hmul := congrArg ((arTrialMeasure μ) (arAcceptEvent h) * ·) hcond
  rw [← mul_assoc, ENNReal.mul_inv_cancel hPAcc_pos.ne' (measure_ne_top _ _), one_mul] at hmul
  rw [hmul, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real, hacc_eq]

private lemma arTrialMeasure_real_compl_accept_eq {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {h : Ω → ℝ}
    (hh : Measurable h) (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1) :
    (arTrialMeasure μ).real {p : Ω × ℝ | h p.1 < p.2} = 1 - ∫ x, h x ∂μ := by
  have hcompl : {p : Ω × ℝ | h p.1 < p.2} = (arAcceptEvent h)ᶜ := by
    ext p; rw [mem_compl_iff, arAcceptEvent_def]; simp
  rw [hcompl, Measure.real, measure_compl (measurableSet_arAcceptEvent hh) (measure_ne_top _ _),
    measure_univ, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
    ← Measure.real, arTrialMeasure_real_accept_eq μ hh hh0 hh1]

/-- Simultaneous structural induction establishing for every valid `StitchTree` with $Z_h > 0$:
1. a.s. finite termination of `AR-stitch`,
2. exact output law `(t.streamMeasure).map t.output = t.targetMeasure`,
3. integrability of the total draw count `t.totalDraws`, and
4. the base expectation $1/p$ at leaves and Equation (6) at internal splits. -/
theorem arStitch_structural_properties {Ω : Type u}
    {t : StitchTree Ω} (hv : t.Valid) (hZ : 0 < t.partitionIntegral) :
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
         0 < left.partitionIntegral ∧ 0 < right.partitionIntegral ∧
         0 < p₃ ∧ p₃ ≤ 1 ∧
         t.partitionIntegral = left.partitionIntegral * right.partitionIntegral * p₃ ∧
         ∫ s, (t.totalDraws s : ℝ) ∂t.streamMeasure =
           1 + (1 - t.partitionIntegral) *
             ((∫ s, (left.totalDraws s : ℝ) ∂left.streamMeasure) +
              (∫ s, (right.totalDraws s : ℝ) ∂right.streamMeasure) +
              (1 - p₃) * (∫ s, (t.totalDraws s : ℝ) ∂t.streamMeasure))) := by
  induction hv with
  | leaf mΩ default μ h hh hh0 hh1 =>
    let _ := mΩ
    dsimp only [StitchTree.StepType, StitchTree.partitionIntegral, StitchTree.density,
      StitchTree.refMeasure, StitchTree.streamMeasure, StitchTree.totalDraws,
      StitchTree.stepMeasure, StitchTree.stepAccept, StitchTree.stepDraws,
      StitchTree.stepAcceptAndOutput, StitchTree.output, StitchTree.targetMeasure,
      StitchTree.default] at hZ ⊢
    have hcost_eq : (fun s : ℕ → _ × ℝ ↦ (streamTotalCost (arAcceptEvent h) (fun _ ↦ 1) s : ℝ)) =
        fun s ↦ (arCallCount h s : ℝ) := funext fun s ↦ by
      rw [streamTotalCost_def, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]; rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ae_terminates_ar hh hh0 hh1 hZ
    · exact map_arOutput_arStreamMeasure default hh hh0 hh1 hZ
    · rw [hcost_eq]; exact integrable_arCallCount μ hh hh0 hh1 hZ
    · rw [hcost_eq]; exact integral_arCallCount_eq_inv μ hh hh0 hh1 hZ
  | split mΩ default μ h hh hh0 hh1 left right hleft hright combine hcomb hmap h₁₂ hh₁₂
      hh₁₂0 hh₁₂1 hfac ihL ihR =>
    let _ := mΩ
    let _ := left.measSpace
    let _ := right.measSpace
    let t0 : StitchTree _ := .split mΩ default μ h left right combine h₁₂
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
    set p : ℝ := ∫ x, h x ∂μ
    set p₃ : ℝ := ∫ q : _ × _, h₁₂ q.1 q.2
      ∂(left.targetMeasure.prod right.targetMeasure)
    have hp_prod : p = left.partitionIntegral * right.partitionIntegral * p₃ := by
      rw [show p = ∫ x, h x ∂μ from rfl,
        integral_comp_combine_eq_splitProductDensity hcomb hmap hh hfac]
      exact integral_splitProductDensity_eq left.refMeasure right.refMeasure
        hleft.measurable_density hleft.density_nonneg hleft.density_le_one hp₁
        hright.measurable_density hright.density_nonneg hright.density_le_one hp₂
        hh₁₂ hh₁₂0 hh₁₂1
    have hp_le1 : p ≤ 1 := hv0.partitionIntegral_le_one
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
    have hp₃_le1 : p₃ ≤ 1 := by
      have hint_h₁₂ : Integrable (fun q : _ × _ ↦ h₁₂ q.1 q.2)
          (left.targetMeasure.prod right.targetMeasure) :=
        Integrable.of_bound hh₁₂.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun q ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hh₁₂0 q.1 q.2)]
            exact hh₁₂1 q.1 q.2)
      calc p₃ ≤ ∫ _ : _ × _, (1 : ℝ) ∂(left.targetMeasure.prod right.targetMeasure) :=
            integral_mono hint_h₁₂ (integrable_const 1) (fun q ↦ hh₁₂1 q.1 q.2)
        _ = 1 := by simp
    have hmL_meas := hleft.measurableSet_stepAccept_and_measurable_step
    have hmR_meas := hright.measurableSet_stepAccept_and_measurable_step
    have hm0_meas := hv0.measurableSet_stepAccept_and_measurable_step
    have hm_outL : Measurable left.output :=
      measurable_streamOutput hmL_meas.1 hmL_meas.2.1 left.default
    have hm_outR : Measurable right.output :=
      measurable_streamOutput hmR_meas.1 hmR_meas.2.1 right.default
    let ν_sub : Measure ((ℕ → left.StepType) × ((ℕ → right.StepType) × ℝ)) :=
      left.streamMeasure.prod
        (right.streamMeasure.prod (TauCeti.Probability.uniformMeasure 0 1))
    let Φ_sub : (ℕ → left.StepType) × ((ℕ → right.StepType) × ℝ) → (_ × _) × ℝ :=
      fun r ↦ ((left.output r.1, right.output r.2.1), r.2.2)
    have hΦ_sub : Measurable Φ_sub :=
      ((hm_outL.comp measurable_fst).prodMk
        (hm_outR.comp (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_snd)
    have hΦ_sub_map : ν_sub.map Φ_sub =
        (left.targetMeasure.prod right.targetMeasure).prod
          (TauCeti.Probability.uniformMeasure 0 1) := by
      have hrew : Φ_sub = (fun q : _ × (_ × ℝ) ↦ ((q.1, q.2.1), q.2.2)) ∘
          Prod.map left.output (Prod.map right.output id) := rfl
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
    let E₂_sub : Set ((ℕ → left.StepType) × ((ℕ → right.StepType) × ℝ)) :=
      {r | r.2.2 ≤ h₁₂ (left.output r.1) (right.output r.2.1)}
    have hE₂_sub_pre : E₂_sub = Φ_sub ⁻¹' arAcceptEvent (Function.uncurry h₁₂) := rfl
    have hE₂_sub_meas : MeasurableSet E₂_sub := by
      rw [hE₂_sub_pre]; exact (measurableSet_arAcceptEvent hh₁₂).preimage hΦ_sub
    have hE₂_sub_real : ν_sub.real E₂_sub = p₃ := by
      rw [hE₂_sub_pre, Measure.real, ← Measure.map_apply hΦ_sub (measurableSet_arAcceptEvent hh₁₂),
        ← Measure.real, hΦ_sub_map]
      exact arTrialMeasure_real_accept_eq (left.targetMeasure.prod right.targetMeasure) hh₁₂
        (fun q : _ × _ ↦ hh₁₂0 q.1 q.2) (fun q : _ × _ ↦ hh₁₂1 q.1 q.2)
    have : IsProbabilityMeasure t0.stepMeasure := hv0.isProbabilityMeasure_stepMeasure
    let E₁ : Set ((_ × ℝ) × ((ℕ → left.StepType) × ((ℕ → right.StepType) × ℝ))) :=
      {q | q.1.2 ≤ h q.1.1}
    let E₂ : Set ((_ × ℝ) × ((ℕ → left.StepType) × ((ℕ → right.StepType) × ℝ))) :=
      {p : _ × ℝ | h p.1 < p.2} ×ˢ E₂_sub
    have hE₁_meas : MeasurableSet E₁ :=
      measurableSet_le (measurable_snd.comp measurable_fst)
        (hh.comp (measurable_fst.comp measurable_fst))
    have hE₂_meas : MeasurableSet E₂ :=
      (measurableSet_lt (hh.comp measurable_fst) measurable_snd).prod hE₂_sub_meas
    have hacc_union : t0.stepAccept = E₁ ∪ E₂ := by
      dsimp only [t0, StitchTree.StepType, StitchTree.stepAccept, StitchTree.stepOutput,
        StitchTree.stepAcceptAndOutput, StitchTree.output, E₁, E₂, E₂_sub]
      ext q
      simp only [mem_union, mem_ofPred_eq, mem_prod]
    have hacc_disj : Disjoint E₁ E₂ := by
      rw [Set.disjoint_left]; intro q h1 h2
      have hlt : h q.1.1 < q.1.2 := (Set.mem_prod.mp h2).1
      exact (not_lt.mpr h1) hlt
    have hE₁_pre : E₁ = arAcceptEvent h ×ˢ univ := by
      ext q; rw [arAcceptEvent_def]; simp [E₁]
    have hE₁_real : ((arTrialMeasure μ).prod ν_sub).real E₁ = p := by
      rw [hE₁_pre, Measure.real, Measure.prod_prod, measure_univ, mul_one, ← Measure.real]
      exact arTrialMeasure_real_accept_eq μ hh hh0 hh1
    have hE₂_real : ((arTrialMeasure μ).prod ν_sub).real E₂ = (1 - p) * p₃ := by
      rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real, ← Measure.real,
        arTrialMeasure_real_compl_accept_eq μ hh hh0 hh1, hE₂_sub_real]
    have hacc_real : t0.stepMeasure.real t0.stepAccept = p + (1 - p) * p₃ := by
      have h1 : t0.stepMeasure t0.stepAccept = ((arTrialMeasure μ).prod ν_sub) (E₁ ∪ E₂) := by
        rw [hacc_union]; rfl
      rw [Measure.real, h1, measure_union hacc_disj hE₂_meas,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ← Measure.real, ← Measure.real, hE₁_real, hE₂_real]
    have hacc_pos : 0 < t0.stepMeasure.real t0.stepAccept := by
      have hp_pos : 0 < p := by rw [hp_prod]; exact mul_pos (mul_pos hp₁ hp₂) hp₃
      have hp₃_pos : 0 < p₃ := hp₃
      rw [hacc_real]; nlinarith
    have hE₂_sub_inter : ∀ {B : Set _} (hB : MeasurableSet B),
        ν_sub (E₂_sub ∩ (fun r ↦ combine (left.output r.1) (right.output r.2.1)) ⁻¹' B) =
          ENNReal.ofReal p₃ * t0.targetMeasure B := by
      intro B hB
      have hset : E₂_sub ∩ (fun r ↦ combine (left.output r.1) (right.output r.2.1)) ⁻¹' B =
          Φ_sub ⁻¹' (arAcceptEvent (Function.uncurry h₁₂) ∩
            (Function.uncurry combine ∘ Prod.fst) ⁻¹' B) := by
        ext r; simp [E₂_sub, Φ_sub]
      rw [hset, ← Measure.map_apply hΦ_sub
          ((measurableSet_arAcceptEvent hh₁₂).inter ((hcomb.comp measurable_fst) hB)),
        hΦ_sub_map]
      have hpre_prod : arAcceptEvent (Function.uncurry h₁₂) ∩
            (Function.uncurry combine ∘ Prod.fst) ⁻¹' B =
          arAcceptEvent (Function.uncurry h₁₂) ∩
            Prod.fst ⁻¹' (Function.uncurry combine ⁻¹' B) := by ext q; simp
      rw [hpre_prod]
      change (arTrialMeasure (left.targetMeasure.prod right.targetMeasure))
          (arAcceptEvent (Function.uncurry h₁₂) ∩ Prod.fst ⁻¹' (Function.uncurry combine ⁻¹' B)) =
        ENNReal.ofReal p₃ * t0.targetMeasure B
      rw [arTrialMeasure_accept_inter_fst (left.targetMeasure.prod right.targetMeasure) hh₁₂
        (fun q ↦ hh₁₂0 q.1 q.2) (fun q ↦ hh₁₂1 q.1 q.2) hp₃ (hcomb hB)]
      congr 1
      dsimp only [t0, StitchTree.targetMeasure, StitchTree.refMeasure, StitchTree.density]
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
      have hZ_lint : (∫⁻ x, ENNReal.ofReal (h x) ∂μ) = ENNReal.ofReal p := by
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
    have hstep_meas : t0.stepMeasure = (arTrialMeasure μ).prod ν_sub := rfl
    have : IsFiniteMeasure ((arTrialMeasure μ).prod ν_sub) :=
      hstep_meas ▸ (inferInstance : IsFiniteMeasure t0.stepMeasure)
    have hcond_step : (t0.stepMeasure[|t0.stepAccept]).map t0.stepOutput = t0.targetMeasure := by
      have hPAcc_pos : 0 < t0.stepMeasure t0.stepAccept := by
        rw [Measure.real] at hacc_pos
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_pos.mpr hacc_pos
      ext B hB
      rw [Measure.map_apply hm0_meas.2.1 hB, cond_apply hm0_meas.1]
      let stepOutProd : (_ × ℝ) × ((ℕ → left.StepType) × ((ℕ → right.StepType) × ℝ)) → _ :=
        fun q ↦ if q.1.2 ≤ h q.1.1 then q.1.1 else
          combine (left.output q.2.1) (right.output q.2.2.1)
      have hset_prod : t0.stepAccept ∩ t0.stepOutput ⁻¹' B =
          (E₁ ∩ stepOutProd ⁻¹' B) ∪ (E₂ ∩ stepOutProd ⁻¹' B) := by
        ext q
        change (q.1.2 ≤ h q.1.1 ∨
            h q.1.1 < q.1.2 ∧ q.2.2.2 ≤ h₁₂ (left.output q.2.1) (right.output q.2.2.1)) ∧
            (if q.1.2 ≤ h q.1.1 then q.1.1
              else combine (left.output q.2.1) (right.output q.2.2.1)) ∈ B ↔
          (q.1.2 ≤ h q.1.1 ∧
            (if q.1.2 ≤ h q.1.1 then q.1.1
              else combine (left.output q.2.1) (right.output q.2.2.1)) ∈ B) ∨
          ((h q.1.1 < q.1.2 ∧ q.2.2.2 ≤ h₁₂ (left.output q.2.1) (right.output q.2.2.1)) ∧
            (if q.1.2 ≤ h q.1.1 then q.1.1
              else combine (left.output q.2.1) (right.output q.2.2.1)) ∈ B)
        by_cases hq : q.1.2 ≤ h q.1.1
        · simp [hq]
        · have hlt : h q.1.1 < q.1.2 := not_le.mp hq
          simp [hq, hlt]
      have hdisj_inter : Disjoint (E₁ ∩ stepOutProd ⁻¹' B) (E₂ ∩ stepOutProd ⁻¹' B) :=
        hacc_disj.mono inter_subset_left inter_subset_left
      have hE₁_inter_eq :
          E₁ ∩ stepOutProd ⁻¹' B = (arAcceptEvent h ∩ Prod.fst ⁻¹' B) ×ˢ univ := by
        ext q; rw [arAcceptEvent_def]
        simp only [mem_inter_iff, E₁, stepOutProd, mem_preimage, mem_prod, mem_univ,
          and_true, mem_ofPred_eq]
        refine ⟨fun ⟨h1, hB1⟩ ↦ ⟨h1, by simpa [h1] using hB1⟩,
          fun ⟨h1, hB1⟩ ↦ ⟨h1, by simpa [h1] using hB1⟩⟩
      have hE₂_inter_eq : E₂ ∩ stepOutProd ⁻¹' B =
          {q : _ × ℝ | h q.1 < q.2} ×ˢ
            (E₂_sub ∩ (fun r ↦ combine (left.output r.1) (right.output r.2.1)) ⁻¹' B) := by
        ext q; simp only [mem_inter_iff, E₂, mem_prod, mem_ofPred_eq, stepOutProd, mem_preimage]
        refine ⟨fun ⟨⟨h1, h2⟩, hB2⟩ ↦ ⟨h1, h2, by simpa [not_le.mpr h1] using hB2⟩,
          fun ⟨h1, h2, hB2⟩ ↦ ⟨⟨h1, h2⟩, by simpa [not_le.mpr h1] using hB2⟩⟩
      have hE₂_inter_meas : MeasurableSet (E₂ ∩ stepOutProd ⁻¹' B) := by
        have hcompl_set : {q : _ × ℝ | h q.1 < q.2} = (arAcceptEvent h)ᶜ := by
          ext q; rw [mem_compl_iff, arAcceptEvent_def]; simp
        rw [hE₂_inter_eq, hcompl_set]
        exact (measurableSet_arAcceptEvent hh).compl.prod
          (hE₂_sub_meas.inter ((hcomb.comp ((hm_outL.comp measurable_fst).prodMk
            (hm_outR.comp (measurable_fst.comp measurable_snd)))) hB))
      have hnum_step : t0.stepMeasure (t0.stepAccept ∩ t0.stepOutput ⁻¹' B) =
          ((arTrialMeasure μ).prod ν_sub)
            ((E₁ ∩ stepOutProd ⁻¹' B) ∪ (E₂ ∩ stepOutProd ⁻¹' B)) := by
        rw [hset_prod]; rfl
      rw [hnum_step, measure_union hdisj_inter hE₂_inter_meas,
        hE₁_inter_eq, hE₂_inter_eq, Measure.prod_prod, Measure.prod_prod,
        measure_univ, mul_one, arTrialMeasure_accept_inter_fst μ hh hh0 hh1 hZ hB,
        hE₂_sub_inter hB]
      have hcompl_enn : (arTrialMeasure μ) {q : _ × ℝ | h q.1 < q.2} = ENNReal.ofReal (1 - p) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real,
          arTrialMeasure_real_compl_accept_eq μ hh hh0 hh1]
      rw [hcompl_enn, ← mul_assoc, ← ENNReal.ofReal_mul (by linarith)]
      change (t0.stepMeasure t0.stepAccept)⁻¹ *
          (ENNReal.ofReal p * t0.targetMeasure B +
            ENNReal.ofReal ((1 - p) * p₃) * t0.targetMeasure B) = t0.targetMeasure B
      have hp0 : 0 ≤ p := integral_nonneg hh0
      rw [← add_mul,
        ← ENNReal.ofReal_add (p := p) (q := (1 - p) * p₃) hp0
          (mul_nonneg (sub_nonneg.mpr hp_le1) hp₃.le),
        ← ENNReal.ofReal_toReal (measure_ne_top t0.stepMeasure t0.stepAccept),
        ← Measure.real, hacc_real, ← mul_assoc,
        ENNReal.inv_mul_cancel
          ((ENNReal.ofReal_pos (p := p + (1 - p) * p₃)).mpr
            (by rw [← hacc_real]; exact hacc_pos)).ne'
          ENNReal.ofReal_ne_top, one_mul]
    have hm_drawsL : Measurable (fun s ↦ (left.totalDraws s : ℝ)) :=
      (Measurable.of_discrete (f := Nat.cast)).comp
        (measurable_streamTotalCost hmL_meas.1 hmL_meas.2.2)
    have hm_drawsR : Measurable (fun s ↦ (right.totalDraws s : ℝ)) :=
      (Measurable.of_discrete (f := Nat.cast)).comp
        (measurable_streamTotalCost hmR_meas.1 hmR_meas.2.2)
    let g_sub : (ℕ → left.StepType) × ((ℕ → right.StepType) × ℝ) → ℝ :=
      fun r ↦ (left.totalDraws r.1 : ℝ) + (right.totalDraws r.2.1 : ℝ)
    have hm1_sub : ν_sub.map Prod.fst = left.streamMeasure := by
      dsimp only [ν_sub]; rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hm2_sub : ν_sub.map (Prod.fst ∘ Prod.snd) = right.streamMeasure := by
      dsimp only [ν_sub]
      rw [← Measure.map_map measurable_fst measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul,
        Measure.map_fst_prod, measure_univ, one_smul]
    have h1_int : Integrable (fun r : (ℕ → left.StepType) × ((ℕ → right.StepType) × ℝ) ↦
        (left.totalDraws r.1 : ℝ)) ν_sub :=
      (hm1_sub ▸ hintL).comp_measurable measurable_fst
    have h2_int : Integrable (fun r : (ℕ → left.StepType) × ((ℕ → right.StepType) × ℝ) ↦
        (right.totalDraws r.2.1 : ℝ)) ν_sub :=
      (hm2_sub ▸ hintR).comp_measurable (measurable_fst.comp measurable_snd)
    have hint_sub : Integrable g_sub ν_sub := h1_int.add h2_int
    have heval_sub : ∫ r, g_sub r ∂ν_sub =
        (∫ s, (left.totalDraws s : ℝ) ∂left.streamMeasure) +
          (∫ s, (right.totalDraws s : ℝ) ∂right.streamMeasure) := by
      have h1 : ∫ r, (left.totalDraws r.1 : ℝ) ∂ν_sub =
          ∫ s, (left.totalDraws s : ℝ) ∂left.streamMeasure := by
        rw [← hm1_sub, integral_map measurable_fst.aemeasurable hm_drawsL.aestronglyMeasurable]
      have h2 : ∫ r, (right.totalDraws r.2.1 : ℝ) ∂ν_sub =
          ∫ s, (right.totalDraws s : ℝ) ∂right.streamMeasure := by
        rw [← hm2_sub, integral_map (measurable_fst.comp measurable_snd).aemeasurable
          hm_drawsR.aestronglyMeasurable]
        rfl
      rw [integral_add h1_int h2_int, h1, h2]
    let ind_rej : _ × ℝ → ℝ := ({p : _ × ℝ | h p.1 < p.2}).indicator (fun _ ↦ (1 : ℝ))
    have hind_set : {p : _ × ℝ | h p.1 < p.2} = (arAcceptEvent h)ᶜ := by
      ext q; rw [mem_compl_iff, arAcceptEvent_def]; simp
    have hint_ind : Integrable ind_rej (arTrialMeasure μ) :=
      (integrable_const (1 : ℝ)).indicator (hind_set ▸ (measurableSet_arAcceptEvent hh).compl)
    let stepProj : t0.StepType → (_ × ℝ) × ((ℕ → left.StepType) × ((ℕ → right.StepType) × ℝ)) := id
    have hfun : (fun q : t0.StepType ↦ (t0.stepDraws q : ℝ)) =
        fun q : t0.StepType ↦ (1 : ℝ) + ind_rej (stepProj q).1 * g_sub (stepProj q).2 := by
      dsimp only [t0, StitchTree.StepType, StitchTree.stepDraws, StitchTree.totalDraws,
        stepProj, id, ind_rej, g_sub]
      ext q
      by_cases hq : q.1.2 ≤ h q.1.1
      · simp [hq]
      · have hlt : h q.1.1 < q.1.2 := not_le.mp hq
        simp [hq, hlt, Nat.cast_add, add_assoc]
    have hint_prod : Integrable
        (fun q : (_ × ℝ) × ((ℕ → left.StepType) × ((ℕ → right.StepType) × ℝ)) ↦
          (1 : ℝ) + ind_rej q.1 * g_sub q.2) ((arTrialMeasure μ).prod ν_sub) :=
      (integrable_const (1 : ℝ)).add (hint_ind.mul_prod hint_sub)
    have heval_prod : ∫ q : (_ × ℝ) × ((ℕ → left.StepType) × ((ℕ → right.StepType) × ℝ)),
        ((1 : ℝ) + ind_rej q.1 * g_sub q.2) ∂((arTrialMeasure μ).prod ν_sub) =
        1 + (1 - p) *
          ((∫ s, (left.totalDraws s : ℝ) ∂left.streamMeasure) +
           (∫ s, (right.totalDraws s : ℝ) ∂right.streamMeasure)) := by
      rw [integral_add (integrable_const (1 : ℝ)) (hint_ind.mul_prod hint_sub),
        integral_const, probReal_univ, one_smul, integral_prod_mul,
        heval_sub]
      congr 1
      have hind_eq : ∫ x, ind_rej x ∂arTrialMeasure μ = 1 - p := by
        rw [integral_indicator (hind_set ▸ (measurableSet_arAcceptEvent hh).compl), integral_const,
          Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_one, ← Measure.real,
          arTrialMeasure_real_compl_accept_eq μ hh hh0 hh1]
      rw [hind_eq]
    have hint_stepDraws : Integrable (fun q ↦ (t0.stepDraws q : ℝ)) t0.stepMeasure := by
      rw [hfun]; exact hint_prod
    have hcost_pair := integrable_and_integral_streamTotalCost t0.stepMeasure hm0_meas.1
      hacc_pos hm0_meas.2.2 hint_stepDraws
    have heval_stepDraws : ∫ q, (t0.stepDraws q : ℝ) ∂t0.stepMeasure =
        1 + (1 - p) *
          ((∫ s, (left.totalDraws s : ℝ) ∂left.streamMeasure) +
           (∫ s, (right.totalDraws s : ℝ) ∂right.streamMeasure)) := by
      rw [hfun]; exact heval_prod
    refine ⟨ae_streamTerminates hm0_meas.1 hacc_pos,
      map_streamOutput t0.stepMeasure hm0_meas.1 hacc_pos hm0_meas.2.1 default |>.trans hcond_step,
      hcost_pair.1, ?_⟩
    refine ⟨hp₁, hp₂, hp₃, hp₃_le1, hp_prod, ?_⟩
    have hrec_raw : ∫ s, (t0.totalDraws s : ℝ) ∂t0.streamMeasure =
        (p + (1 - p) * p₃)⁻¹ *
          (1 + (1 - p) *
            ((∫ s, (left.totalDraws s : ℝ) ∂left.streamMeasure) +
             (∫ s, (right.totalDraws s : ℝ) ∂right.streamMeasure))) := by
      have h1 := hcost_pair.2
      rw [hacc_real, heval_stepDraws] at h1
      exact h1
    have hden_ne : p + (1 - p) * p₃ ≠ 0 := (by nlinarith : 0 < p + (1 - p) * p₃).ne'
    calc ∫ s, (t0.totalDraws s : ℝ) ∂t0.streamMeasure
        = (p + (1 - p) * p₃)⁻¹ *
            (1 + (1 - p) *
              ((∫ s, (left.totalDraws s : ℝ) ∂left.streamMeasure) +
               (∫ s, (right.totalDraws s : ℝ) ∂right.streamMeasure))) := hrec_raw
      _ = 1 + (1 - p) *
            ((∫ s, (left.totalDraws s : ℝ) ∂left.streamMeasure) +
             (∫ s, (right.totalDraws s : ℝ) ∂right.streamMeasure) +
             (1 - p₃) *
               ((p + (1 - p) * p₃)⁻¹ *
                 (1 + (1 - p) *
                   ((∫ s, (left.totalDraws s : ℝ) ∂left.streamMeasure) +
                    (∫ s, (right.totalDraws s : ℝ) ∂right.streamMeasure))))) := by
            field_simp [hden_ne]
            ring
      _ = 1 + (1 - p) *
            ((∫ s, (left.totalDraws s : ℝ) ∂left.streamMeasure) +
             (∫ s, (right.totalDraws s : ℝ) ∂right.streamMeasure) +
             (1 - p₃) * (∫ s, (t0.totalDraws s : ℝ) ∂t0.streamMeasure)) := by
            rw [← hrec_raw]

/-- Equation (6) (Section 2.1): at any internal split node of a valid `StitchTree` with
$Z_h > 0$, the expected total number of base draws $r(T)$ satisfies
$$r(T) = 1 + (1 - p)\bigl[r(T_1) + r(T_2) + (1 - p_3) r(T)\bigr].$$ -/
theorem integral_arStitchTotalDraws_eq {Ω₁ Ω₂ Ω : Type u}
    {mΩ : MeasurableSpace Ω}
    {default : Ω} {μ : Measure Ω} {h : Ω → ℝ}
    {left : StitchTree Ω₁} {right : StitchTree Ω₂}
    {combine : Ω₁ → Ω₂ → Ω} {h₁₂ : Ω₁ → Ω₂ → ℝ}
    (hv : (StitchTree.split mΩ default μ h left right combine h₁₂).Valid)
    (hZ : 0 < (StitchTree.split mΩ default μ h left right combine h₁₂).partitionIntegral) :
    let t := StitchTree.split mΩ default μ h left right combine h₁₂
    let p₃ := ∫ q : Ω₁ × Ω₂, h₁₂ q.1 q.2
      ∂(@Measure.prod Ω₁ Ω₂ left.measSpace right.measSpace
        left.targetMeasure right.targetMeasure)
    ∫ s, (t.totalDraws s : ℝ) ∂t.streamMeasure =
      1 + (1 - t.partitionIntegral) *
        ((∫ s, (left.totalDraws s : ℝ) ∂left.streamMeasure) +
         (∫ s, (right.totalDraws s : ℝ) ∂right.streamMeasure) +
         (1 - p₃) * (∫ s, (t.totalDraws s : ℝ) ∂t.streamMeasure)) :=
  (arStitch_structural_properties hv hZ).2.2.2.2.2.2.2.2

/-- Lemma 3 (integrability of base draw count): when $Z_h > 0$, the total number of base draws
sampled by `AR-stitch` is integrable (in particular, has finite expectation). -/
theorem integrable_arStitchTotalDraws {Ω : Type u}
    {t : StitchTree Ω} (hv : t.Valid) (hZ : 0 < t.partitionIntegral) :
    Integrable (fun s ↦ (t.totalDraws s : ℝ)) t.streamMeasure :=
  (arStitch_structural_properties hv hZ).2.2.1

private def StitchTree.size {Ω : Type u} : StitchTree Ω → ℕ
  | .leaf _ _ _ _ => 1
  | .split _ _ _ _ left right _ _ => 1 + left.size + right.size

private structure ValidPositiveTree : Type (u + 1) where
  Ω : Type u
  tree : StitchTree Ω
  valid : tree.Valid
  pos : 0 < tree.partitionIntegral

/-- Lemma 3 (uniform complexity bound, lines 282–303): when $Z_h > 0$, the expected number of
base draws of $X$ sampled by `AR-stitch` is uniformly bounded by `arStitchLevelBound i`, where
$i$ is the smallest integer with $p \ge \frac{3}{4}(1 - p)^i$. -/
theorem expected_draws_arStitch_le {Ω : Type u}
    {t : StitchTree Ω} (hv : t.Valid) (hZ : 0 < t.partitionIntegral) :
    ∫ s, (t.totalDraws s : ℝ) ∂t.streamMeasure ≤
      arStitchLevelBound
        (by classical
            exact Nat.find (exists_arStitchThreshold hZ hv.partitionIntegral_le_one)) := by
  let prob : ValidPositiveTree.{u} → ℝ := fun x ↦ x.tree.partitionIntegral
  let cost : ValidPositiveTree.{u} → ℝ := fun x ↦
    ∫ s, (x.tree.totalDraws s : ℝ) ∂x.tree.streamMeasure
  let splitRel : ValidPositiveTree.{u} → ValidPositiveTree.{u} → ValidPositiveTree.{u} → ℝ → Prop :=
    fun x y z p₃ ↦
      ∃ (d : x.Ω) (μ : @Measure x.Ω x.tree.measSpace) (h : x.Ω → ℝ)
        (comb : y.Ω → z.Ω → x.Ω) (h₁₂ : y.Ω → z.Ω → ℝ),
        x.tree = StitchTree.split x.tree.measSpace d μ h y.tree z.tree comb h₁₂ ∧
        p₃ = ∫ q : y.Ω × z.Ω, h₁₂ q.1 q.2
          ∂(@Measure.prod y.Ω z.Ω y.tree.measSpace z.tree.measSpace
            y.tree.targetMeasure z.tree.targetMeasure)
  have hwf : WellFounded
      (fun a b : ValidPositiveTree.{u} ↦ ∃ c p₃, splitRel b a c p₃ ∨ splitRel b c a p₃) := by
    refine Subrelation.wf (r := InvImage (· < ·) fun x : ValidPositiveTree.{u} ↦ x.tree.size)
      ?_ (measure fun x : ValidPositiveTree.{u} ↦ x.tree.size).wf
    intro a b ⟨c, p₃, hsp⟩
    rcases hsp with ⟨d, μ, h, comb, h₁₂, heq, _⟩ | ⟨d, μ, h, comb, h₁₂, heq, _⟩
    · change a.tree.size < b.tree.size
      rw [heq, StitchTree.size]; omega
    · change a.tree.size < b.tree.size
      rw [heq, StitchTree.size]; omega
  have huniv := arStitch_universal_bound prob cost splitRel hwf
    (fun x ↦ x.pos) (fun x ↦ x.valid.partitionIntegral_le_one)
    (fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _)
    (fun x ↦ by
      have hprop := arStitch_structural_properties x.valid x.pos
      rcases x with ⟨Ω₀, tr, hv₀, hZ₀⟩
      cases tr with
      | leaf m' d μ h =>
        exact Or.inl hprop.2.2.2.le
      | split m' d μ h left right comb h₁₂ =>
        obtain ⟨hp₁, hp₂, hp₃0, hp₃1, hp_prod, hrec⟩ := hprop.2.2.2
        cases hv₀ with
        | split _ _ _ _ _ _ _ _ _ hleft hright _ _ _ _ _ _ _ _ =>
          let y : ValidPositiveTree.{u} := ⟨_, left, hleft, hp₁⟩
          let z : ValidPositiveTree.{u} := ⟨_, right, hright, hp₂⟩
          refine Or.inr ⟨y, z, _, ⟨d, μ, h, comb, h₁₂, rfl, rfl⟩,
            hp₃0, hp₃1, hp_prod, hrec.le⟩)
  exact huniv ⟨Ω, t, hv, hZ⟩

/-- Lemma 3 (termination, lines 262–264): when $Z_h > 0$, `AR-stitch(h, μ, S)` terminates in
finite time with probability 1 regardless of the partition tree `t`. -/
theorem ae_terminates_arStitch {Ω : Type u}
    {t : StitchTree Ω} (hv : t.Valid) (hZ : 0 < t.partitionIntegral) :
    ∀ᵐ s ∂t.streamMeasure, ∃ k : ℕ, s k ∈ t.stepAccept :=
  (arStitch_structural_properties hv hZ).1

/-- Lemma 4 (one-step local correctness / FTPS oracle invariance, Equations (10)–(12)):
replacing the
tail recursive call (Line 6) of `AR-stitch` with an independent oracle draw from the target law
yields the exact target law `t.targetMeasure`. -/
theorem arStitch_local_correct {Ω : Type u}
    {t : StitchTree Ω} (hv : t.Valid) (hZ : 0 < t.partitionIntegral) :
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
  have hmap_out := (arStitch_structural_properties hv hZ).2.1
  have hpos_acc : 0 < t.stepMeasure.real t.stepAccept := by
    have hterm : t.streamMeasure {s : ℕ → t.StepType | ∃ k : ℕ, s k ∈ t.stepAccept}ᶜ = 0 :=
      ae_iff.mp (ae_terminates_arStitch hv hZ)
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
      rw [hpi, StitchTree.streamMeasure, streamMeasureOf_def,
        Measure.infinitePi_pi _ (fun _ _ ↦ hm.1)]
      simp [h0]
    have huniv : t.streamMeasure (univ : Set (ℕ → t.StepType)) = 0 := by
      rw [← Set.union_compl_self {s : ℕ → t.StepType | ∃ k : ℕ, s k ∈ t.stepAccept}]
      exact le_antisymm ((measure_union_le _ _).trans_eq (by rw [hnull, hterm, add_zero])) bot_le
    simp at huniv
  have hπ_eq : t.targetMeasure = (t.stepMeasure[|t.stepAccept]).map t.stepOutput :=
    hmap_out.symm.trans (map_streamOutput t.stepMeasure hm.1 hpos_acc hm.2.1 t.default)
  exact stream_local_correct t.stepMeasure hm.1 hpos_acc hm.2.1 hπ_eq

/-- Lemma 4 (exact output distribution, lines 306–356): when $Z_h > 0$, `AR-stitch(h, μ, S)`
produces an output distributed according to the exact normalized target measure
`t.targetMeasure`. -/
theorem map_arStitchOutput_eq_rejectionTargetMeasure {Ω : Type u}
    {t : StitchTree Ω} (hv : t.Valid) (hZ : 0 < t.partitionIntegral) :
    @Measure.map (ℕ → t.StepType) Ω _ t.measSpace t.output t.streamMeasure = t.targetMeasure :=
  (arStitch_structural_properties hv hZ).2.1

end RecursiveStitch

end Papers.arxiv_2012_08665
