module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Cockayne, Ilse C. F. Ipsen, Chris J.
   Oates, Tim W. Reid, "Probabilistic Iterative Methods for Linear Systems", arXiv:2012.12615
   (v1), https://arxiv.org/abs/2012.12615v1. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.PositiveDefinite.Kernel.MeanEmbedding

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Maximum Mean Discrepancy and Two-Sample Goodness-of-Fit Testing

This module formalizes Section 4.2 (and the bootstrap tail statistic of Section 5) of
Cockayne, Ipsen, Oates, and Reid (2020), *Probabilistic Iterative Methods for Linear Systems*
(`arXiv:2012.12615v1`), under standard Lean axioms:

1. **Integral Probability Metric (`mmd`)**: integrability-guarded MMD and pseudometric
   properties (`mmd_self`, `mmd_nonneg_of_zero_mem`, `mmd_symm`, `mmd_triangle`).
2. **RKHS Representation and Mean Embeddings**: `sSup_inner_closedBall_one`, Kolmogorov RKHS
   integrability and evaluation (`integrable_kolmogorovEval`, `integral_kolmogorovEval`,
   `kolmogorov_kernelMeanEmbedding_apply`), MMD norm and kernel double-integral identities
   (`mmd_kolmogorovUnitBall_eq_norm_sub`, `mmd_kolmogorovUnitBall_sq_eq`,
   `mmd_kolmogorovUnitBall_eq_zero_iff_eq_measure`), bounded-diagonal and compact-space
   constructors (`integrable_kolmogorovFeature_of_continuous_of_diag_le`,
   `mmd_kolmogorovUnitBall_sq_eq_of_compact`), and direct Bochner-integral counterparts for
   complete `RKHS ℝ H E ℝ` spaces (`integral_rkhs_eval`, `mmd_rkhs_closedBall_eq_norm_sub`,
   `mmd_rkhs_closedBall_sq_eq`).
3. **Unbiased U-Statistic Estimator & Bootstrap p-Value**: `empiricalMMDTerm`, `empiricalMMDSq`,
   `sum_card_erase_fin`, probability-space unbiasedness (`integral_empiricalMMDSq_of_indep`,
   `integral_empiricalMMDSq_eq_mmd_sq`, `integral_empiricalMMDSq_eq_norm_sq`,
   `integral_empiricalMMDSq_eq_zero_of_indep`), canonical product-measure unbiasedness
   (`integral_empiricalMMDSq_pi_prod`, `integral_empiricalMMDSq_pi_prod_of_bdd`), and
   `bootstrapPValue` (`bootstrapPValue_nonneg`, `bootstrapPValue_le_one`).
-/

public section

namespace Papers.arxiv_2012_12615

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

/-! ### Integral Probability Metric Definition and Pseudometric Properties -/

section MMD

variable {E : Type*} [MeasurableSpace E]

/-- The maximum mean discrepancy (MMD) between measures `μ` and `ν` on `E` with respect to the
`μ`- and `ν`-integrable functions in a class `F` of real-valued test functions:
`sSup ((fun f ↦ ∫ v, f v ∂μ - ∫ v, f v ∂ν) '' {f ∈ F | Integrable f μ ∧ Integrable f ν})`. -/
noncomputable def mmd (F : Set (E → ℝ)) (μ ν : Measure E) : ℝ :=
  sSup ((fun f : E → ℝ ↦ ∫ v, f v ∂μ - ∫ v, f v ∂ν) ''
    {f ∈ F | Integrable f μ ∧ Integrable f ν})

theorem mmd_def (F : Set (E → ℝ)) (μ ν : Measure E) :
    mmd F μ ν =
      sSup ((fun f : E → ℝ ↦ ∫ v, f v ∂μ - ∫ v, f v ∂ν) ''
        {f ∈ F | Integrable f μ ∧ Integrable f ν}) := by
  rfl

/-- The maximum mean discrepancy between any measure `μ` and itself over a function class `F`
containing at least one `μ`-integrable function is zero. -/
theorem mmd_self {F : Set (E → ℝ)} (μ : Measure E) (hF : ∃ f ∈ F, Integrable f μ) :
    mmd F μ μ = 0 := by
  rw [mmd_def]
  have himg :
      ((fun f : E → ℝ ↦ ∫ v, f v ∂μ - ∫ v, f v ∂μ) ''
        {f ∈ F | Integrable f μ ∧ Integrable f μ}) = {0} := by
    ext y
    simp only [sub_self, Set.mem_image, Set.mem_sep_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, rfl⟩
      rfl
    · rintro rfl
      obtain ⟨f, hf, hfi⟩ := hF
      exact ⟨f, ⟨hf, hfi, hfi⟩, rfl⟩
  rw [himg, csSup_singleton]

/-- If the zero function belongs to `F` and the mean differences over `(μ, ν)`-integrable
functions in `F` are bounded above, then `mmd F μ ν` is nonnegative. -/
theorem mmd_nonneg_of_zero_mem {F : Set (E → ℝ)} (h0 : (0 : E → ℝ) ∈ F) (μ ν : Measure E)
    (hbdd : BddAbove ((fun f : E → ℝ ↦ ∫ v, f v ∂μ - ∫ v, f v ∂ν) ''
      {f ∈ F | Integrable f μ ∧ Integrable f ν})) :
    0 ≤ mmd F μ ν := by
  rw [mmd_def]
  refine le_csSup hbdd ⟨0, ⟨h0, integrable_zero E ℝ μ, integrable_zero E ℝ ν⟩, ?_⟩
  simp

/-- If the test function class `F` is symmetric under negation (`∀ f ∈ F, -f ∈ F`), then
`mmd F μ ν = mmd F ν μ`. -/
theorem mmd_symm {F : Set (E → ℝ)} (hneg : ∀ f ∈ F, -f ∈ F) (μ ν : Measure E) :
    mmd F μ ν = mmd F ν μ := by
  rw [mmd_def, mmd_def]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_sep_iff]
  constructor
  · rintro ⟨f, ⟨hf, hμ, hν⟩, rfl⟩
    refine ⟨-f, ⟨hneg f hf, hν.neg, hμ.neg⟩, ?_⟩
    simp only [Pi.neg_apply, integral_neg]
    ring
  · rintro ⟨f, ⟨hf, hν, hμ⟩, rfl⟩
    refine ⟨-f, ⟨hneg f hf, hμ.neg, hν.neg⟩, ?_⟩
    simp only [Pi.neg_apply, integral_neg]
    ring

/-- Triangle inequality for maximum mean discrepancy over a function class `F` containing a
`(μ₁, μ₃)`-integrable function, provided every `(μ₁, μ₃)`-integrable function in `F` is also
`μ₂`-integrable and the intermediate mean-difference sets are bounded above. -/
theorem mmd_triangle {F : Set (E → ℝ)} (μ₁ μ₂ μ₃ : Measure E)
    (hF : ∃ f ∈ F, Integrable f μ₁ ∧ Integrable f μ₃)
    (hint₂ : ∀ f ∈ F, Integrable f μ₁ → Integrable f μ₃ → Integrable f μ₂)
    (hbdd₁₂ : BddAbove ((fun f : E → ℝ ↦ ∫ v, f v ∂μ₁ - ∫ v, f v ∂μ₂) ''
      {f ∈ F | Integrable f μ₁ ∧ Integrable f μ₂}))
    (hbdd₂₃ : BddAbove ((fun f : E → ℝ ↦ ∫ v, f v ∂μ₂ - ∫ v, f v ∂μ₃) ''
      {f ∈ F | Integrable f μ₂ ∧ Integrable f μ₃})) :
    mmd F μ₁ μ₃ ≤ mmd F μ₁ μ₂ + mmd F μ₂ μ₃ := by
  rw [mmd_def, mmd_def, mmd_def]
  have hne : {f ∈ F | Integrable f μ₁ ∧ Integrable f μ₃}.Nonempty := by
    obtain ⟨f, hf, hf₁, hf₃⟩ := hF
    exact ⟨f, hf, hf₁, hf₃⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨f, ⟨hf, hf₁, hf₃⟩, rfl⟩
  dsimp only
  have hf₂ : Integrable f μ₂ := hint₂ f hf hf₁ hf₃
  have hdecomp :
      (∫ v, f v ∂μ₁ - ∫ v, f v ∂μ₃) =
        (∫ v, f v ∂μ₁ - ∫ v, f v ∂μ₂) + (∫ v, f v ∂μ₂ - ∫ v, f v ∂μ₃) := by
    ring
  rw [hdecomp]
  exact add_le_add (le_csSup hbdd₁₂ ⟨f, ⟨hf, hf₁, hf₂⟩, rfl⟩)
    (le_csSup hbdd₂₃ ⟨f, ⟨hf, hf₂, hf₃⟩, rfl⟩)

end MMD

/-! ### Reproducing Kernel Hilbert Space Representation and Mean Embeddings -/

section RKHSRepresentation

/-- In any real inner product space `H`, the supremum of the linear functional `f ↦ ⟪f, h⟫_ℝ` over
the closed unit ball `Metric.closedBall 0 1` equals the norm `‖h‖`. -/
theorem sSup_inner_closedBall_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (h : H) :
    sSup ((fun f : H ↦ inner ℝ f h) '' Metric.closedBall (0 : H) 1) = ‖h‖ := by
  let S : Set ℝ := (fun f : H ↦ inner ℝ f h) '' Metric.closedBall (0 : H) 1
  have h0_mem : (0 : H) ∈ Metric.closedBall (0 : H) 1 := by
    simp [Metric.mem_closedBall]
  have hS_ne : S.Nonempty := ⟨inner ℝ (0 : H) h, 0, h0_mem, rfl⟩
  have hupper : ∀ y ∈ S, y ≤ ‖h‖ := by
    rintro _ ⟨f, hf, rfl⟩
    have hf_norm : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hf
    calc
      inner ℝ f h ≤ ‖f‖ * ‖h‖ := real_inner_le_norm f h
      _ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right hf_norm (norm_nonneg h)
      _ = ‖h‖ := one_mul ‖h‖
  have hbdd : BddAbove S := ⟨‖h‖, hupper⟩
  refine le_antisymm (csSup_le hS_ne hupper) ?_
  by_cases hh : h = 0
  · subst hh
    refine le_csSup hbdd ⟨0, h0_mem, ?_⟩
    simp
  · have hnorm_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
    let f : H := ‖h‖⁻¹ • h
    have hf_ball : f ∈ Metric.closedBall (0 : H) 1 := by
      simp only [Metric.mem_closedBall, dist_zero_right, f, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_norm, inv_mul_cancel₀ (ne_of_gt hnorm_pos), le_refl]
    refine le_csSup hbdd ⟨f, hf_ball, ?_⟩
    simp only [f, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [ne_of_gt hnorm_pos]

/-- If the canonical feature map `hk.kolmogorovFeature` is `μ`-integrable, then every function `f`
in the Kolmogorov RKHS `hk.KolmogorovSpace` is `μ`-integrable. -/
theorem integrable_kolmogorovEval {E : Type*} [MeasurableSpace E] {k : E → E → ℝ}
    (hk : Matrix.PosSemidef k) {μ : Measure E} (hμ : Integrable hk.kolmogorovFeature μ)
    (f : hk.KolmogorovSpace) :
    let : RKHS ℝ hk.KolmogorovSpace E ℝ := hk.rkhs
    Integrable (fun v : E ↦ f v) μ := by
  intro
  have hint : Integrable (fun v : E ↦ inner ℝ f (hk.kolmogorovFeature v)) μ :=
    (innerSL ℝ f).integrable_comp hμ
  have heq : (fun v : E ↦ f v) = fun v : E ↦ inner ℝ f (hk.kolmogorovFeature v) := by
    funext v
    rw [hk.rkhs_apply, real_inner_comm]
  rwa [heq]

/-- If `hk.kolmogorovFeature` is `μ`-integrable, integrating any function `f` in the Kolmogorov
RKHS `hk.KolmogorovSpace` against `μ` yields the inner product with `hk.kernelMeanEmbedding μ`. -/
theorem integral_kolmogorovEval {E : Type*} [MeasurableSpace E] {k : E → E → ℝ}
    (hk : Matrix.PosSemidef k) {μ : Measure E} (hμ : Integrable hk.kolmogorovFeature μ)
    (f : hk.KolmogorovSpace) :
    let : RKHS ℝ hk.KolmogorovSpace E ℝ := hk.rkhs
    ∫ v, f v ∂μ = inner ℝ f (hk.kernelMeanEmbedding μ) := by
  intro
  have heq : (fun v : E ↦ f v) = fun v : E ↦ innerSL ℝ f (hk.kolmogorovFeature v) := by
    funext v
    rw [hk.rkhs_apply, real_inner_comm, innerSL_apply_apply]
  rw [heq, (innerSL ℝ f).integral_comp_comm hμ, ← hk.kernelMeanEmbedding_def,
    innerSL_apply_apply]

/-- Pointwise evaluation of the kernel mean embedding `hk.kernelMeanEmbedding μ` in the
Kolmogorov RKHS `hk.rkhs` equals the integral of the kernel section `∫ y, k x y ∂μ`. -/
theorem kolmogorov_kernelMeanEmbedding_apply {E : Type*} [MeasurableSpace E] {k : E → E → ℝ}
    (hk : Matrix.PosSemidef k) {μ : Measure E} (hμ : Integrable hk.kolmogorovFeature μ) (x : E) :
    let : RKHS ℝ hk.KolmogorovSpace E ℝ := hk.rkhs
    (hk.kernelMeanEmbedding μ) x = ∫ y, k x y ∂μ := by
  intro
  rw [hk.rkhs_apply, hk.inner_kolmogorovFeature_kernelMeanEmbedding hμ x]

/-- Reproducing-kernel Hilbert space norm representation of maximum mean discrepancy: for any
positive-semidefinite kernel `k` whose Kolmogorov feature map is `μ`- and `ν`-integrable, the MMD
over the closed unit ball of `hk.KolmogorovSpace` equals
`‖hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν‖`. -/
theorem mmd_kolmogorovUnitBall_eq_norm_sub {E : Type*} [MeasurableSpace E] {k : E → E → ℝ}
    (hk : Matrix.PosSemidef k) {μ ν : Measure E}
    (hμ : Integrable hk.kolmogorovFeature μ) (hν : Integrable hk.kolmogorovFeature ν) :
    mmd (let : RKHS ℝ hk.KolmogorovSpace E ℝ := hk.rkhs
      (fun f : hk.KolmogorovSpace ↦ (f : E → ℝ)) '' Metric.closedBall 0 1) μ ν =
      ‖hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν‖ := by
  let : RKHS ℝ hk.KolmogorovSpace E ℝ := hk.rkhs
  let F : Set (E → ℝ) := (fun f : hk.KolmogorovSpace ↦ (f : E → ℝ)) '' Metric.closedBall 0 1
  have hsep : {g ∈ F | Integrable g μ ∧ Integrable g ν} = F := by
    refine Set.sep_eq_self_iff_mem_true.mpr ?_
    rintro g ⟨f, _, rfl⟩
    exact ⟨integrable_kolmogorovEval hk hμ f, integrable_kolmogorovEval hk hν f⟩
  rw [mmd_def, hsep, ← Set.image_comp]
  have hcomp :
      ((fun g : E → ℝ ↦ ∫ v, g v ∂μ - ∫ v, g v ∂ν) ∘
          fun f : hk.KolmogorovSpace ↦ (f : E → ℝ)) =
        fun f : hk.KolmogorovSpace ↦
          inner ℝ f (hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν) := by
    funext f
    simp only [Function.comp_apply, integral_kolmogorovEval hk hμ f,
      integral_kolmogorovEval hk hν f, inner_sub_right]
  rw [hcomp]
  exact sSup_inner_closedBall_one (hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν)

/-- Nonnegativity of unit-ball Kolmogorov RKHS maximum mean discrepancy. -/
theorem mmd_kolmogorovUnitBall_nonneg {E : Type*} [MeasurableSpace E] {k : E → E → ℝ}
    (hk : Matrix.PosSemidef k) {μ ν : Measure E}
    (hμ : Integrable hk.kolmogorovFeature μ) (hν : Integrable hk.kolmogorovFeature ν) :
    0 ≤ mmd (let : RKHS ℝ hk.KolmogorovSpace E ℝ := hk.rkhs
      (fun f : hk.KolmogorovSpace ↦ (f : E → ℝ)) '' Metric.closedBall 0 1) μ ν := by
  rw [mmd_kolmogorovUnitBall_eq_norm_sub hk hμ hν]
  exact norm_nonneg _

/-- Unit-ball Kolmogorov RKHS maximum mean discrepancy vanishes if and only if the kernel mean
embeddings `hk.kernelMeanEmbedding μ` and `hk.kernelMeanEmbedding ν` coincide. -/
theorem mmd_kolmogorovUnitBall_eq_zero_iff {E : Type*} [MeasurableSpace E] {k : E → E → ℝ}
    (hk : Matrix.PosSemidef k) {μ ν : Measure E}
    (hμ : Integrable hk.kolmogorovFeature μ) (hν : Integrable hk.kolmogorovFeature ν) :
    mmd (let : RKHS ℝ hk.KolmogorovSpace E ℝ := hk.rkhs
      (fun f : hk.KolmogorovSpace ↦ (f : E → ℝ)) '' Metric.closedBall 0 1) μ ν = 0 ↔
      hk.kernelMeanEmbedding μ = hk.kernelMeanEmbedding ν := by
  rw [mmd_kolmogorovUnitBall_eq_norm_sub hk hμ hν, norm_eq_zero, sub_eq_zero]

/-- Squared unit-ball Kolmogorov RKHS maximum mean discrepancy equals the kernel double-integral
formula `∫ y, ∫ x, k x y ∂μ ∂μ - 2 * ∫ y, ∫ x, k x y ∂μ ∂ν + ∫ y, ∫ x, k x y ∂ν ∂ν`. -/
theorem mmd_kolmogorovUnitBall_sq_eq {E : Type*} [MeasurableSpace E] {k : E → E → ℝ}
    (hk : Matrix.PosSemidef k) {μ ν : Measure E}
    (hμ : Integrable hk.kolmogorovFeature μ) (hν : Integrable hk.kolmogorovFeature ν) :
    mmd (let : RKHS ℝ hk.KolmogorovSpace E ℝ := hk.rkhs
      (fun f : hk.KolmogorovSpace ↦ (f : E → ℝ)) '' Metric.closedBall 0 1) μ ν ^ 2 =
      ∫ y, ∫ x, k x y ∂μ ∂μ - 2 * ∫ y, ∫ x, k x y ∂μ ∂ν + ∫ y, ∫ x, k x y ∂ν ∂ν := by
  rw [mmd_kolmogorovUnitBall_eq_norm_sub hk hμ hν, hk.norm_kernelMeanEmbedding_sub_sq hμ hν]

/-- Automatic integrability of the Kolmogorov feature map for a jointly continuous
positive-semidefinite kernel with uniformly bounded diagonal `k x x ≤ C` under any finite measure
on a second-countable opens-measurable space (such as `EuclideanSpace ℝ (Fin d)` or `ℝ`). -/
theorem integrable_kolmogorovFeature_of_continuous_of_diag_le {E : Type*} [MeasurableSpace E]
    [TopologicalSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E] {k : E → E → ℝ}
    (hk : Matrix.PosSemidef k) (hkc : Continuous (Function.uncurry k))
    {C : ℝ} (hdiag : ∀ x : E, k x x ≤ C) (μ : Measure E) [IsFiniteMeasure μ] :
    Integrable hk.kolmogorovFeature μ := by
  refine Integrable.of_bound
    (hk.continuous_kolmogorovFeature hkc).stronglyMeasurable.aestronglyMeasurable
    (Real.sqrt C) (Filter.Eventually.of_forall fun x ↦ ?_)
  have hsq : ‖hk.kolmogorovFeature x‖ ^ 2 = k x x := by
    simp [hk.norm_kolmogorovFeature_sq x]
  rw [← Real.sqrt_sq (norm_nonneg (hk.kolmogorovFeature x)), hsq]
  exact Real.sqrt_le_sqrt (hdiag x)

/-- Unit-ball Kolmogorov RKHS MMD representation for continuous positive-semidefinite kernels with
bounded diagonal under finite measures on a second-countable opens-measurable space. -/
theorem mmd_kolmogorovUnitBall_eq_norm_sub_of_continuous_of_diag_le {E : Type*}
    [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {k : E → E → ℝ} (hk : Matrix.PosSemidef k) (hkc : Continuous (Function.uncurry k))
    {C : ℝ} (hdiag : ∀ x : E, k x x ≤ C) (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    mmd (let : RKHS ℝ hk.KolmogorovSpace E ℝ := hk.rkhs
      (fun f : hk.KolmogorovSpace ↦ (f : E → ℝ)) '' Metric.closedBall 0 1) μ ν =
      ‖hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν‖ :=
  mmd_kolmogorovUnitBall_eq_norm_sub hk
    (integrable_kolmogorovFeature_of_continuous_of_diag_le hk hkc hdiag μ)
    (integrable_kolmogorovFeature_of_continuous_of_diag_le hk hkc hdiag ν)

/-- On a compact opens-measurable space, the squared unit-ball Kolmogorov RKHS MMD of any jointly
continuous positive-semidefinite kernel equals its double-integral discrepancy formula for all
finite measures `μ, ν`. -/
theorem mmd_kolmogorovUnitBall_sq_eq_of_compact {E : Type*} [MeasurableSpace E]
    [TopologicalSpace E] [CompactSpace E] [OpensMeasurableSpace E]
    {k : E → E → ℝ} (hk : Matrix.PosSemidef k) (hkc : Continuous (Function.uncurry k))
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    mmd (let : RKHS ℝ hk.KolmogorovSpace E ℝ := hk.rkhs
      (fun f : hk.KolmogorovSpace ↦ (f : E → ℝ)) '' Metric.closedBall 0 1) μ ν ^ 2 =
      ∫ y, ∫ x, k x y ∂μ ∂μ - 2 * ∫ y, ∫ x, k x y ∂μ ∂ν + ∫ y, ∫ x, k x y ∂ν ∂ν :=
  mmd_kolmogorovUnitBall_sq_eq hk
    (hk.integrable_kolmogorovFeature hkc μ) (hk.integrable_kolmogorovFeature hkc ν)

/-- On a compact metrizable space, for a jointly continuous universal positive-definite kernel,
unit-ball Kolmogorov RKHS MMD separates finite Borel measures. -/
theorem mmd_kolmogorovUnitBall_eq_zero_iff_eq_measure {E : Type*} [MeasurableSpace E]
    [TopologicalSpace E] [CompactSpace E] [BorelSpace E] [HasOuterApproxClosed E]
    {k : E → E → ℝ} (hk : Matrix.PosSemidef k) (hkc : Continuous (Function.uncurry k))
    (hku : TauCeti.IsUniversalKernel k) (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    mmd (let : RKHS ℝ hk.KolmogorovSpace E ℝ := hk.rkhs
      (fun f : hk.KolmogorovSpace ↦ (f : E → ℝ)) '' Metric.closedBall 0 1) μ ν = 0 ↔
      μ = ν := by
  rw [mmd_kolmogorovUnitBall_eq_zero_iff hk
    (hk.integrable_kolmogorovFeature hkc μ) (hk.integrable_kolmogorovFeature hkc ν),
    hk.kernelMeanEmbedding_inj hkc hku]

/-- In any complete real-valued `RKHS ℝ H E ℝ`, if `x ↦ RKHS.kerFun H x 1` is `μ`-integrable,
every `f : H` is `μ`-integrable and `∫ v, f v ∂μ = ⟪f, ∫ x, RKHS.kerFun H x 1 ∂μ⟫_ℝ`. -/
theorem integral_rkhs_eval {E H : Type*} [MeasurableSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H E ℝ]
    {μ : Measure E} (hμ : Integrable (fun x : E ↦ RKHS.kerFun H x 1) μ) (f : H) :
    Integrable (fun v : E ↦ f v) μ ∧
      ∫ v, f v ∂μ = inner ℝ f (∫ x : E, RKHS.kerFun H x 1 ∂μ) := by
  have heq : (fun v : E ↦ f v) = fun v : E ↦ innerSL ℝ f (RKHS.kerFun H v 1) := by
    funext v; simp [innerSL_apply_apply, RKHS.inner_kerFun]
  exact ⟨heq ▸ (innerSL ℝ f).integrable_comp hμ,
    by rw [heq, (innerSL ℝ f).integral_comp_comm hμ, innerSL_apply_apply]⟩

/-- In any complete real-valued `RKHS ℝ H E ℝ`, if `x ↦ RKHS.kerFun H x 1` is `μ`- and
`ν`-integrable, then the unit-ball MMD equals the norm of the difference of Bochner-integral
mean embeddings. -/
theorem mmd_rkhs_closedBall_eq_norm_sub {E H : Type*} [MeasurableSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H E ℝ]
    {μ ν : Measure E}
    (hμ : Integrable (fun x : E ↦ RKHS.kerFun H x 1) μ)
    (hν : Integrable (fun x : E ↦ RKHS.kerFun H x 1) ν) :
    mmd ((fun f : H ↦ (f : E → ℝ)) '' Metric.closedBall 0 1) μ ν =
      ‖(∫ x : E, RKHS.kerFun H x 1 ∂μ) - (∫ x : E, RKHS.kerFun H x 1 ∂ν)‖ := by
  let F : Set (E → ℝ) := (fun f : H ↦ (f : E → ℝ)) '' Metric.closedBall 0 1
  have hsep : {g ∈ F | Integrable g μ ∧ Integrable g ν} = F :=
    Set.sep_eq_self_iff_mem_true.mpr fun _ ⟨f, _, hf⟩ ↦
      hf ▸ ⟨(integral_rkhs_eval hμ f).1, (integral_rkhs_eval hν f).1⟩
  rw [mmd_def, hsep, ← Set.image_comp]
  have hcomp :
      ((fun g : E → ℝ ↦ ∫ v, g v ∂μ - ∫ v, g v ∂ν) ∘ fun f : H ↦ (f : E → ℝ)) =
        fun f : H ↦ inner ℝ f ((∫ x : E, RKHS.kerFun H x 1 ∂μ) -
          (∫ x : E, RKHS.kerFun H x 1 ∂ν)) := by
    funext f
    simp only [Function.comp_apply, (integral_rkhs_eval hμ f).2, (integral_rkhs_eval hν f).2,
      inner_sub_right]
  rw [hcomp]
  exact sSup_inner_closedBall_one _

/-- In any complete real-valued `RKHS ℝ H E ℝ`, the squared unit-ball MMD equals the
double-integral kernel discrepancy of `RKHS.kernel H x y 1`. -/
theorem mmd_rkhs_closedBall_sq_eq {E H : Type*} [MeasurableSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H E ℝ]
    {μ ν : Measure E}
    (hμ : Integrable (fun x : E ↦ RKHS.kerFun H x 1) μ)
    (hν : Integrable (fun x : E ↦ RKHS.kerFun H x 1) ν) :
    mmd ((fun f : H ↦ (f : E → ℝ)) '' Metric.closedBall 0 1) μ ν ^ 2 =
      ∫ y, ∫ x, RKHS.kernel H x y 1 ∂μ ∂μ -
        2 * ∫ y, ∫ x, RKHS.kernel H x y 1 ∂μ ∂ν +
        ∫ y, ∫ x, RKHS.kernel H x y 1 ∂ν ∂ν := by
  have hinner : ∀ {ρ₁ ρ₂ : Measure E}
      (h₁ : Integrable (fun x : E ↦ RKHS.kerFun H x 1) ρ₁)
      (h₂ : Integrable (fun x : E ↦ RKHS.kerFun H x 1) ρ₂),
      inner ℝ (∫ x : E, RKHS.kerFun H x 1 ∂ρ₁) (∫ y : E, RKHS.kerFun H y 1 ∂ρ₂) =
        ∫ y, ∫ x, RKHS.kernel H x y 1 ∂ρ₁ ∂ρ₂ := by
    intro ρ₁ ρ₂ h₁ h₂
    rw [← integral_inner h₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [real_inner_comm, ← integral_inner h₁]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [real_inner_comm, RKHS.kerFun_inner, RKHS.kerFun_apply]
    simp
  rw [mmd_rkhs_closedBall_eq_norm_sub hμ hν, norm_sub_sq_real,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    hinner hμ hμ, hinner hμ hν, hinner hν hν]

end RKHSRepresentation

/-! ### Unbiased Two-Sample U-Statistic Estimator and Bootstrap Tail Probability -/

section EmpiricalMMD

/-- The `(i, j)` summand of the unbiased two-sample U-statistic estimator for squared MMD:
`k (X i) (X j) + k (Y i) (Y j) - k (X i) (Y i) - k (Y i) (X j)`. -/
def empiricalMMDTerm {E : Type*} (k : E → E → ℝ) {N : ℕ} (X Y : Fin N → E) (i j : Fin N) : ℝ :=
  k (X i) (X j) + k (Y i) (Y j) - k (X i) (Y i) - k (Y i) (X j)

theorem empiricalMMDTerm_def {E : Type*} (k : E → E → ℝ) {N : ℕ} (X Y : Fin N → E)
    (i j : Fin N) :
    empiricalMMDTerm k X Y i j =
      k (X i) (X j) + k (Y i) (Y j) - k (X i) (Y i) - k (Y i) (X j) := by
  rfl

/-- The two-sample U-statistic estimator of squared MMD for samples `X, Y : Fin N → E`:
`(1 / (N * (N - 1))) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, empiricalMMDTerm k X Y i j`. -/
noncomputable def empiricalMMDSq {E : Type*} (k : E → E → ℝ) {N : ℕ} (X Y : Fin N → E) : ℝ :=
  (1 / ((N : ℝ) * ((N : ℝ) - 1))) *
    ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, empiricalMMDTerm k X Y i j

theorem empiricalMMDSq_def {E : Type*} (k : E → E → ℝ) {N : ℕ} (X Y : Fin N → E) :
    empiricalMMDSq k X Y =
      (1 / ((N : ℝ) * ((N : ℝ) - 1))) *
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, empiricalMMDTerm k X Y i j := by
  rfl

/-- The number of ordered off-diagonal pairs `(i, j)` in `Fin N` with `j ≠ i`, cast to `ℝ`, equals
`N * (N - 1)`. -/
theorem sum_card_erase_fin (N : ℕ) :
    (∑ i : Fin N, ((Finset.univ.erase i).card : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) := by
  cases N with
  | zero => simp
  | succ n =>
    have hcard : ∀ i : Fin (n + 1), ((Finset.univ.erase i).card : ℝ) = (n : ℝ) := by
      intro i
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      simp
    simp_rw [hcard, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      add_sub_cancel_right]

private theorem integral_empiricalMMDSq_of_pairwise_eq {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (k : E → E → ℝ) {N : ℕ} (hN : 2 ≤ N) (X Y : Ω → Fin N → E)
    (μXX μYY μXY : ℝ)
    (hintXX : ∀ (i : Fin N), ∀ j ∈ Finset.univ.erase i,
      Integrable (fun ω ↦ k (X ω i) (X ω j)) P)
    (hintYY : ∀ (i : Fin N), ∀ j ∈ Finset.univ.erase i,
      Integrable (fun ω ↦ k (Y ω i) (Y ω j)) P)
    (hintXY₁ : ∀ (i : Fin N), ∀ _j ∈ Finset.univ.erase i,
      Integrable (fun ω ↦ k (X ω i) (Y ω i)) P)
    (hintXY₂ : ∀ (i : Fin N), ∀ j ∈ Finset.univ.erase i,
      Integrable (fun ω ↦ k (Y ω i) (X ω j)) P)
    (hXX : ∀ (i : Fin N), ∀ j ∈ Finset.univ.erase i,
      ∫ ω, k (X ω i) (X ω j) ∂P = μXX)
    (hYY : ∀ (i : Fin N), ∀ j ∈ Finset.univ.erase i,
      ∫ ω, k (Y ω i) (Y ω j) ∂P = μYY)
    (hXY₁ : ∀ (i : Fin N), ∀ _j ∈ Finset.univ.erase i,
      ∫ ω, k (X ω i) (Y ω i) ∂P = μXY)
    (hXY₂ : ∀ (i : Fin N), ∀ j ∈ Finset.univ.erase i,
      ∫ ω, k (Y ω i) (X ω j) ∂P = μXY) :
    ∫ ω, empiricalMMDSq k (X ω) (Y ω) ∂P = μXX - 2 * μXY + μYY := by
  have hTerm_int : ∀ (i : Fin N), ∀ j ∈ Finset.univ.erase i,
      Integrable (fun ω ↦ empiricalMMDTerm k (X ω) (Y ω) i j) P := by
    intro i j hj
    exact (((hintXX i j hj).add (hintYY i j hj)).sub (hintXY₁ i j hj)).sub (hintXY₂ i j hj)
  have hTerm_eq : ∀ (i : Fin N), ∀ j ∈ Finset.univ.erase i,
      ∫ ω, empiricalMMDTerm k (X ω) (Y ω) i j ∂P = μXX - 2 * μXY + μYY := by
    intro i j hj
    have h12 : Integrable (fun ω ↦ k (X ω i) (X ω j) + k (Y ω i) (Y ω j)) P :=
      (hintXX i j hj).add (hintYY i j hj)
    have h123 :
        Integrable (fun ω ↦ k (X ω i) (X ω j) + k (Y ω i) (Y ω j) - k (X ω i) (Y ω i)) P :=
      h12.sub (hintXY₁ i j hj)
    simp only [empiricalMMDTerm_def]
    rw [integral_sub h123 (hintXY₂ i j hj),
      integral_sub h12 (hintXY₁ i j hj),
      integral_add (hintXX i j hj) (hintYY i j hj),
      hXX i j hj, hYY i j hj, hXY₁ i j hj, hXY₂ i j hj]
    ring
  simp only [empiricalMMDSq_def]
  rw [integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum (Finset.univ.erase i) fun j hj ↦ hTerm_int i j hj]
  have hinner : ∀ i : Fin N,
      (∫ ω, ∑ j ∈ Finset.univ.erase i, empiricalMMDTerm k (X ω) (Y ω) i j ∂P) =
        ((Finset.univ.erase i).card : ℝ) * (μXX - 2 * μXY + μYY) := by
    intro i
    rw [integral_finsetSum (Finset.univ.erase i) fun j hj ↦ hTerm_int i j hj,
      Finset.sum_congr rfl fun j hj ↦ hTerm_eq i j hj,
      Finset.sum_const, nsmul_eq_mul]
  simp_rw [hinner, ← Finset.sum_mul, sum_card_erase_fin]
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_ne : (N : ℝ) ≠ 0 := by linarith
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hN_ne, hN1_ne]

private theorem integrable_and_integral_pair_of_indep {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    {μ ν : Measure E} [SFinite μ] [SFinite ν]
    {k : E → E → ℝ} (hk_int : Integrable (Function.uncurry k) (μ.prod ν))
    {U V : Ω → E} (hU_meas : Measurable U) (hV_meas : Measurable V)
    (hU_law : P.map U = μ) (hV_law : P.map V = ν)
    (hUV_indep : IndepFun U V P) :
    Integrable (fun ω ↦ k (U ω) (V ω)) P ∧
      ∫ ω, k (U ω) (V ω) ∂P = ∫ y, ∫ x, k x y ∂μ ∂ν := by
  have hmap : P.map (fun ω ↦ (U ω, V ω)) = μ.prod ν := by
    rw [hUV_indep.map_prod_eq_prod_map_map hU_meas.aemeasurable hV_meas.aemeasurable,
      hU_law, hV_law]
  have hφ_meas : AEMeasurable (fun ω ↦ (U ω, V ω)) P := (hU_meas.prodMk hV_meas).aemeasurable
  have hk_map : Integrable (Function.uncurry k) (P.map (fun ω ↦ (U ω, V ω))) := by
    rwa [hmap]
  have hint : Integrable (fun ω ↦ k (U ω) (V ω)) P :=
    (integrable_map_measure hk_map.aestronglyMeasurable hφ_meas).mp hk_map
  have hint_eq : ∫ ω, k (U ω) (V ω) ∂P = ∫ y, ∫ x, k x y ∂μ ∂ν := by
    change ∫ ω, Function.uncurry k (U ω, V ω) ∂P = ∫ y, ∫ x, k x y ∂μ ∂ν
    rw [← integral_map hφ_meas hk_map.aestronglyMeasurable, hmap, integral_prod_symm _ hk_int]
    rfl
  exact ⟨hint, hint_eq⟩

/-- Unbiasedness of the two-sample U-statistic estimator `empiricalMMDSq`: for `2 ≤ N`, a
symmetric kernel `k : E → E → ℝ` integrable on `μ.prod μ`, `ν.prod ν`, and `μ.prod ν`,
independent samples `X ω 0, …, X ω (N - 1)` with marginal law `μ`, independent samples
`Y ω 0, …, Y ω (N - 1)` with marginal law `ν`, and joint sample independence `IndepFun X Y P`,
the expectation of `empiricalMMDSq k (X ω) (Y ω)` under `P` equals the double-integral kernel
discrepancy `∫ y, ∫ x, k x y ∂μ ∂μ - 2 * ∫ y, ∫ x, k x y ∂μ ∂ν + ∫ y, ∫ x, k x y ∂ν ∂ν`. -/
theorem integral_empiricalMMDSq_of_indep {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ ν : Measure E) (k : E → E → ℝ) (hk_symm : ∀ x y : E, k x y = k y x)
    {N : ℕ} (hN : 2 ≤ N) (X Y : Ω → Fin N → E)
    (hX_meas : ∀ i : Fin N, Measurable (fun ω ↦ X ω i))
    (hY_meas : ∀ i : Fin N, Measurable (fun ω ↦ Y ω i))
    (hX_law : ∀ i : Fin N, P.map (fun ω ↦ X ω i) = μ)
    (hY_law : ∀ i : Fin N, P.map (fun ω ↦ Y ω i) = ν)
    (hX_indep : iIndepFun (fun i ω ↦ X ω i) P)
    (hY_indep : iIndepFun (fun i ω ↦ Y ω i) P)
    (hXY_indep : IndepFun X Y P)
    (hk_μμ : Integrable (Function.uncurry k) (μ.prod μ))
    (hk_νν : Integrable (Function.uncurry k) (ν.prod ν))
    (hk_μν : Integrable (Function.uncurry k) (μ.prod ν)) :
    ∫ ω, empiricalMMDSq k (X ω) (Y ω) ∂P =
      ∫ y, ∫ x, k x y ∂μ ∂μ - 2 * ∫ y, ∫ x, k x y ∂μ ∂ν + ∫ y, ∫ x, k x y ∂ν ∂ν := by
  let i₀ : Fin N := ⟨0, by omega⟩
  have hμ_prob : IsProbabilityMeasure μ := by
    rw [← hX_law i₀]
    exact (Measure.isProbabilityMeasure_map_iff (hX_meas i₀).aemeasurable).mpr inferInstance
  have hν_prob : IsProbabilityMeasure ν := by
    rw [← hY_law i₀]
    exact (Measure.isProbabilityMeasure_map_iff (hY_meas i₀).aemeasurable).mpr inferInstance
  have hXX := fun (i : Fin N) j (hj : j ∈ Finset.univ.erase i) ↦
    integrable_and_integral_pair_of_indep P hk_μμ (hX_meas i) (hX_meas j)
      (hX_law i) (hX_law j) (hX_indep.indepFun (Finset.ne_of_mem_erase hj).symm)
  have hYY := fun (i : Fin N) j (hj : j ∈ Finset.univ.erase i) ↦
    integrable_and_integral_pair_of_indep P hk_νν (hY_meas i) (hY_meas j)
      (hY_law i) (hY_law j) (hY_indep.indepFun (Finset.ne_of_mem_erase hj).symm)
  have hXY₁ := fun (i : Fin N) (_j : Fin N) (_ : _j ∈ Finset.univ.erase i) ↦
    integrable_and_integral_pair_of_indep P hk_μν (hX_meas i) (hY_meas i)
      (hX_law i) (hY_law i) (hXY_indep.comp (measurable_pi_apply i) (measurable_pi_apply i))
  have hXY₂ : ∀ (i : Fin N), ∀ j ∈ Finset.univ.erase i,
      Integrable (fun ω ↦ k (Y ω i) (X ω j)) P ∧
        ∫ ω, k (Y ω i) (X ω j) ∂P = ∫ y, ∫ x, k x y ∂μ ∂ν := by
    intro i j _
    have hswap := integrable_and_integral_pair_of_indep P hk_μν (hX_meas j) (hY_meas i)
      (hX_law j) (hY_law i) (hXY_indep.comp (measurable_pi_apply j) (measurable_pi_apply i))
    have hfun : (fun ω ↦ k (Y ω i) (X ω j)) = fun ω ↦ k (X ω j) (Y ω i) := by
      funext ω; exact hk_symm (Y ω i) (X ω j)
    rwa [hfun]
  exact integral_empiricalMMDSq_of_pairwise_eq P k hN X Y
    (∫ y, ∫ x, k x y ∂μ ∂μ) (∫ y, ∫ x, k x y ∂ν ∂ν) (∫ y, ∫ x, k x y ∂μ ∂ν)
    (fun i j hj ↦ (hXX i j hj).1) (fun i j hj ↦ (hYY i j hj).1)
    (fun i j hj ↦ (hXY₁ i j hj).1) (fun i j hj ↦ (hXY₂ i j hj).1)
    (fun i j hj ↦ (hXX i j hj).2) (fun i j hj ↦ (hYY i j hj).2)
    (fun i j hj ↦ (hXY₁ i j hj).2) (fun i j hj ↦ (hXY₂ i j hj).2)

/-- For a positive-semidefinite kernel `k` with integrable Kolmogorov feature map under `μ` and
`ν`, the expected value of `empiricalMMDSq k (X ω) (Y ω)` equals the squared unit-ball
Kolmogorov RKHS MMD. -/
theorem integral_empiricalMMDSq_eq_mmd_sq {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ ν : Measure E) {k : E → E → ℝ} (hk : Matrix.PosSemidef k)
    (hμ : Integrable hk.kolmogorovFeature μ) (hν : Integrable hk.kolmogorovFeature ν)
    {N : ℕ} (hN : 2 ≤ N) (X Y : Ω → Fin N → E)
    (hX_meas : ∀ i : Fin N, Measurable (fun ω ↦ X ω i))
    (hY_meas : ∀ i : Fin N, Measurable (fun ω ↦ Y ω i))
    (hX_law : ∀ i : Fin N, P.map (fun ω ↦ X ω i) = μ)
    (hY_law : ∀ i : Fin N, P.map (fun ω ↦ Y ω i) = ν)
    (hX_indep : iIndepFun (fun i ω ↦ X ω i) P)
    (hY_indep : iIndepFun (fun i ω ↦ Y ω i) P)
    (hXY_indep : IndepFun X Y P)
    (hk_μμ : Integrable (Function.uncurry k) (μ.prod μ))
    (hk_νν : Integrable (Function.uncurry k) (ν.prod ν))
    (hk_μν : Integrable (Function.uncurry k) (μ.prod ν)) :
    ∫ ω, empiricalMMDSq k (X ω) (Y ω) ∂P =
      mmd (let : RKHS ℝ hk.KolmogorovSpace E ℝ := hk.rkhs
        (fun f : hk.KolmogorovSpace ↦ (f : E → ℝ)) '' Metric.closedBall 0 1) μ ν ^ 2 := by
  have hk_symm : ∀ x y : E, k x y = k y x := fun x y ↦ by
    simpa using (hk.isHermitian.apply x y).symm
  rw [integral_empiricalMMDSq_of_indep P μ ν k hk_symm hN X Y hX_meas hY_meas hX_law hY_law
    hX_indep hY_indep hXY_indep hk_μμ hk_νν hk_μν, mmd_kolmogorovUnitBall_sq_eq hk hμ hν]

/-- Under the hypotheses of `integral_empiricalMMDSq_eq_mmd_sq`, the expectation of
`empiricalMMDSq k (X ω) (Y ω)` equals `‖hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν‖ ^ 2`.
-/
theorem integral_empiricalMMDSq_eq_norm_sq {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ ν : Measure E) {k : E → E → ℝ} (hk : Matrix.PosSemidef k)
    (hμ : Integrable hk.kolmogorovFeature μ) (hν : Integrable hk.kolmogorovFeature ν)
    {N : ℕ} (hN : 2 ≤ N) (X Y : Ω → Fin N → E)
    (hX_meas : ∀ i : Fin N, Measurable (fun ω ↦ X ω i))
    (hY_meas : ∀ i : Fin N, Measurable (fun ω ↦ Y ω i))
    (hX_law : ∀ i : Fin N, P.map (fun ω ↦ X ω i) = μ)
    (hY_law : ∀ i : Fin N, P.map (fun ω ↦ Y ω i) = ν)
    (hX_indep : iIndepFun (fun i ω ↦ X ω i) P)
    (hY_indep : iIndepFun (fun i ω ↦ Y ω i) P)
    (hXY_indep : IndepFun X Y P)
    (hk_μμ : Integrable (Function.uncurry k) (μ.prod μ))
    (hk_νν : Integrable (Function.uncurry k) (ν.prod ν))
    (hk_μν : Integrable (Function.uncurry k) (μ.prod ν)) :
    ∫ ω, empiricalMMDSq k (X ω) (Y ω) ∂P =
      ‖hk.kernelMeanEmbedding μ - hk.kernelMeanEmbedding ν‖ ^ 2 := by
  rw [integral_empiricalMMDSq_eq_mmd_sq P μ ν hk hμ hν hN X Y hX_meas hY_meas hX_law hY_law
    hX_indep hY_indep hXY_indep hk_μμ hk_νν hk_μν, mmd_kolmogorovUnitBall_eq_norm_sub hk hμ hν]

/-- Under the null hypothesis (both independent samples drawn from the same distribution `μ`),
the expected value of `empiricalMMDSq k (X ω) (Y ω)` is zero. -/
theorem integral_empiricalMMDSq_eq_zero_of_indep {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure E) (k : E → E → ℝ)
    {N : ℕ} (hN : 2 ≤ N) (X Y : Ω → Fin N → E)
    (hX_meas : ∀ i : Fin N, Measurable (fun ω ↦ X ω i))
    (hY_meas : ∀ i : Fin N, Measurable (fun ω ↦ Y ω i))
    (hX_law : ∀ i : Fin N, P.map (fun ω ↦ X ω i) = μ)
    (hY_law : ∀ i : Fin N, P.map (fun ω ↦ Y ω i) = μ)
    (hX_indep : iIndepFun (fun i ω ↦ X ω i) P)
    (hY_indep : iIndepFun (fun i ω ↦ Y ω i) P)
    (hXY_indep : IndepFun X Y P)
    (hk_μμ : Integrable (Function.uncurry k) (μ.prod μ)) :
    ∫ ω, empiricalMMDSq k (X ω) (Y ω) ∂P = 0 := by
  let i₀ : Fin N := ⟨0, by omega⟩
  have hμ_prob : IsProbabilityMeasure μ := by
    rw [← hX_law i₀]
    exact (Measure.isProbabilityMeasure_map_iff (hX_meas i₀).aemeasurable).mpr inferInstance
  have hXX := fun (i : Fin N) j (hj : j ∈ Finset.univ.erase i) ↦
    integrable_and_integral_pair_of_indep P hk_μμ (hX_meas i) (hX_meas j)
      (hX_law i) (hX_law j) (hX_indep.indepFun (Finset.ne_of_mem_erase hj).symm)
  have hYY := fun (i : Fin N) j (hj : j ∈ Finset.univ.erase i) ↦
    integrable_and_integral_pair_of_indep P hk_μμ (hY_meas i) (hY_meas j)
      (hY_law i) (hY_law j) (hY_indep.indepFun (Finset.ne_of_mem_erase hj).symm)
  have hXY₁ := fun (i : Fin N) (_j : Fin N) (_ : _j ∈ Finset.univ.erase i) ↦
    integrable_and_integral_pair_of_indep P hk_μμ (hX_meas i) (hY_meas i)
      (hX_law i) (hY_law i) (hXY_indep.comp (measurable_pi_apply i) (measurable_pi_apply i))
  have hXY₂ := fun (i j : Fin N) (_ : j ∈ Finset.univ.erase i) ↦
    integrable_and_integral_pair_of_indep P hk_μμ (hY_meas i) (hX_meas j)
      (hY_law i) (hX_law j) (hXY_indep.symm.comp (measurable_pi_apply i) (measurable_pi_apply j))
  have heq := integral_empiricalMMDSq_of_pairwise_eq P k hN X Y
    (∫ y, ∫ x, k x y ∂μ ∂μ) (∫ y, ∫ x, k x y ∂μ ∂μ) (∫ y, ∫ x, k x y ∂μ ∂μ)
    (fun i j hj ↦ (hXX i j hj).1) (fun i j hj ↦ (hYY i j hj).1)
    (fun i j hj ↦ (hXY₁ i j hj).1) (fun i j hj ↦ (hXY₂ i j hj).1)
    (fun i j hj ↦ (hXX i j hj).2) (fun i j hj ↦ (hYY i j hj).2)
    (fun i j hj ↦ (hXY₁ i j hj).2) (fun i j hj ↦ (hXY₂ i j hj).2)
  rw [heq]
  ring

/-- Canonical two-sample product-space specialization: on the product probability measure
`(Measure.pi fun _ : Fin N ↦ μ).prod (Measure.pi fun _ : Fin N ↦ ν)` for `2 ≤ N`, `empiricalMMDSq`
is an unbiased estimator of the double-integral kernel discrepancy. -/
theorem integral_empiricalMMDSq_pi_prod {E : Type*} [MeasurableSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (k : E → E → ℝ) (hk_symm : ∀ x y : E, k x y = k y x) {N : ℕ} (hN : 2 ≤ N)
    (hk_μμ : Integrable (Function.uncurry k) (μ.prod μ))
    (hk_νν : Integrable (Function.uncurry k) (ν.prod ν))
    (hk_μν : Integrable (Function.uncurry k) (μ.prod ν)) :
    ∫ p, empiricalMMDSq k p.1 p.2
      ∂((Measure.pi fun _ : Fin N ↦ μ).prod (Measure.pi fun _ : Fin N ↦ ν)) =
        ∫ y, ∫ x, k x y ∂μ ∂μ - 2 * ∫ y, ∫ x, k x y ∂μ ∂ν + ∫ y, ∫ x, k x y ∂ν ∂ν := by
  let P := (Measure.pi fun _ : Fin N ↦ μ).prod (Measure.pi fun _ : Fin N ↦ ν)
  have hX_meas : ∀ i : Fin N, Measurable (fun p : (Fin N → E) × (Fin N → E) ↦ p.1 i) :=
    fun i ↦ (measurable_pi_apply i).comp measurable_fst
  have hY_meas : ∀ i : Fin N, Measurable (fun p : (Fin N → E) × (Fin N → E) ↦ p.2 i) :=
    fun i ↦ (measurable_pi_apply i).comp measurable_snd
  have hX_law : ∀ i : Fin N, P.map (fun p ↦ p.1 i) = μ := fun i ↦
    ((measurePreserving_eval (fun _ : Fin N ↦ μ) i).comp measurePreserving_fst).map_eq
  have hY_law : ∀ i : Fin N, P.map (fun p ↦ p.2 i) = ν := fun i ↦
    ((measurePreserving_eval (fun _ : Fin N ↦ ν) i).comp measurePreserving_snd).map_eq
  have hX_indep : iIndepFun (fun i (p : (Fin N → E) × (Fin N → E)) ↦ p.1 i) P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hX_meas i).aemeasurable)]
    simp_rw [hX_law]; exact measurePreserving_fst.map_eq
  have hY_indep : iIndepFun (fun i (p : (Fin N → E) × (Fin N → E)) ↦ p.2 i) P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hY_meas i).aemeasurable)]
    simp_rw [hY_law]; exact measurePreserving_snd.map_eq
  exact integral_empiricalMMDSq_of_indep P μ ν k hk_symm hN Prod.fst Prod.snd
    hX_meas hY_meas hX_law hY_law hX_indep hY_indep
    (indepFun_prod (X := id) (Y := id) measurable_id measurable_id) hk_μμ hk_νν hk_μν

/-- For any bounded measurable symmetric kernel `k` (`∀ x y, |k x y| ≤ C`) and probability
measures `μ, ν` on `E` with `2 ≤ N`, `empiricalMMDSq` is integrable and unbiased for the
double-integral kernel discrepancy on the canonical two-sample product measure. -/
theorem integral_empiricalMMDSq_pi_prod_of_bdd {E : Type*} [MeasurableSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (k : E → E → ℝ) (hk_symm : ∀ x y : E, k x y = k y x)
    (hk_meas : Measurable (Function.uncurry k)) {C : ℝ} (hk_bdd : ∀ x y : E, |k x y| ≤ C)
    {N : ℕ} (hN : 2 ≤ N) :
    ∫ p, empiricalMMDSq k p.1 p.2
      ∂((Measure.pi fun _ : Fin N ↦ μ).prod (Measure.pi fun _ : Fin N ↦ ν)) =
        ∫ y, ∫ x, k x y ∂μ ∂μ - 2 * ∫ y, ∫ x, k x y ∂μ ∂ν + ∫ y, ∫ x, k x y ∂ν ∂ν := by
  have hint {ρ₁ ρ₂ : Measure E} [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] :
      Integrable (Function.uncurry k) (ρ₁.prod ρ₂) :=
    Integrable.of_bound hk_meas.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ⟨x, y⟩ ↦ by simpa [Real.norm_eq_abs] using hk_bdd x y)
  exact integral_empiricalMMDSq_pi_prod μ ν k hk_symm hN hint hint hint

/-- The empirical bootstrap tail probability `q = 1 - q'` for an observed MMD test statistic
`stat` relative to `M` bootstrap samples `bootSamples : Fin M → ℝ`, where `q'` is the empirical
fraction of bootstrap samples less than or equal to `stat`. -/
noncomputable def bootstrapPValue (stat : ℝ) {M : ℕ} (bootSamples : Fin M → ℝ) : ℝ :=
  1 - ((Finset.univ.filter fun i : Fin M ↦ bootSamples i ≤ stat).card : ℝ) / (M : ℝ)

theorem bootstrapPValue_def (stat : ℝ) {M : ℕ} (bootSamples : Fin M → ℝ) :
    bootstrapPValue stat bootSamples =
      1 - ((Finset.univ.filter fun i : Fin M ↦ bootSamples i ≤ stat).card : ℝ) / (M : ℝ) := by
  rfl

/-- The empirical bootstrap tail statistic `bootstrapPValue` is nonnegative. -/
theorem bootstrapPValue_nonneg (stat : ℝ) {M : ℕ} (bootSamples : Fin M → ℝ) :
    0 ≤ bootstrapPValue stat bootSamples := by
  rw [bootstrapPValue_def, sub_nonneg]
  by_cases hM : M = 0
  · subst hM; simp
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM))]
    exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin M))
      (fun i : Fin M ↦ bootSamples i ≤ stat)).trans_eq (Finset.card_fin M)

/-- The empirical bootstrap tail statistic `bootstrapPValue` is at most `1`. -/
theorem bootstrapPValue_le_one (stat : ℝ) {M : ℕ} (bootSamples : Fin M → ℝ) :
    bootstrapPValue stat bootSamples ≤ 1 := by
  rw [bootstrapPValue_def, sub_le_self_iff]
  positivity

end EmpiricalMMD

end Papers.arxiv_2012_12615
