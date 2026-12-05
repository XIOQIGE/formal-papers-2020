module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Müller, Tobias Glasmachers, "Non-local
   Optimization: Imposing Structure on Optimization Problems by Relaxation", arXiv:2011.06064,
   https://arxiv.org/abs/2011.06064. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2011_06064.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Weak Convexity of Stochastic Relaxations and Hessian Bridges

This module formalizes the core weak-convexity definitions, Lebesgue density scaling, convexity
preservation under translation families, second-order coordinate-Hessian strong-convexity bridges,
and the one-dimensional Gaussian expectation of `x ↦ x ^ 2 + x cos x` for Nils Müller and Tobias
Glasmachers, *Non-local Optimization: Imposing Structure on Optimization Problems by Relaxation*
(`arXiv:2011.06064v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2011.06064».IsWeaklyConvex`, `Papers.«arxiv-2011.06064».IsStrictlyWeaklyConvex`,
  and `Papers.«arxiv-2011.06064».IsStronglyWeaklyConvex`: weak, strict weak, and `m`-strong weak
  convexity of an objective `f : EuclideanSpace ℝ (Fin n) → ℝ` with respect to a base probability
  measure `P₀` via scaled-translation relaxations `θ ↦ ∫ x, f x ∂(scaledTranslatedMeasure P₀ θ σ)`.
* `Papers.«arxiv-2011.06064».hasMeasureDensity_scaledTranslatedMeasure` and
  `Papers.«arxiv-2011.06064».scaledTranslatedMeasure_apply_eq_ofReal_integral`: Lebesgue density
  `x ↦ (σ ^ n)⁻¹ * k₀ (σ⁻¹ • (x - θ))` and explicit set-integral identity for
  `scaledTranslatedMeasure P₀ θ σ`.
* `Papers.«arxiv-2011.06064».strongConvexOn_stochasticRelaxation`,
  `Papers.«arxiv-2011.06064».convexOn_stochasticRelaxation`, and
  `Papers.«arxiv-2011.06064».strictConvexOn_stochasticRelaxation`: preservation of `m`-strong,
  ordinary, and strict convexity under translation-family stochastic relaxations.
* `Papers.«arxiv-2011.06064».strongConvexOn_of_contDiff_two_lineDeriv_le` and
  `Papers.«arxiv-2011.06064».strongConvexOn_add_of_contDiff_two_lineDeriv_le`: quantitative bridge
  from uniform `C²` coordinate second-derivative bounds `|∂_{ij} G(θ)| ≤ ε` to strong convexity
  with modulus `-(ε * n ^ 2)` and additive perturbation stability `m - ε * n ^ 2 ≥ mStar`.
* `Papers.«arxiv-2011.06064».unboundedCosineDisturbance`,
  `Papers.«arxiv-2011.06064».quadraticPlusUnboundedCosine`,
  `Papers.«arxiv-2011.06064».stochasticRelaxation_scaledStdGaussian_unboundedCosineDisturbance`, and
  `Papers.«arxiv-2011.06064».not_convexOn_stochasticRelaxation_quadraticPlusUnboundedCosine`:
  exact Gaussian expectation and midpoint non-convexity of `x ↦ x ^ 2 + x cos x` at every positive
  scale `σ > 0`.

## Source correspondence

* Section 5, Definition 5.1 (`\label{def:Weak Convexity}`, `writing/theory.tex`, lines 573–584):
  `IsWeaklyConvex`, `IsStrictlyWeaklyConvex`, `IsStronglyWeaklyConvex`, and monotonicity/hierarchy
  lemmas.
* Section 5, Lemma 5.1 (`writing/theory.tex`, lines 586–603):
  `hasMeasureDensity_scaledTranslatedMeasure`, `scaledTranslatedMeasure_apply_eq_ofReal_integral`.
* Section 5, Theorem 5.1 (`\label{thm:strongconv}`, `writing/theory.tex`, lines 606–674) and
  Remark 5.1 (lines 675–677): `strongConvexOn_stochasticRelaxation`,
  `convexOn_stochasticRelaxation`, `strictConvexOn_stochasticRelaxation`.
* Section 5, proof of Theorem 5.2 (`\label{thm:fourier}`, `writing/theory.tex`, lines 788–812):
  `strongConvexOn_of_contDiff_two_lineDeriv_le`, `strongConvexOn_add_of_contDiff_two_lineDeriv_le`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Pointwise Topology RealInnerProductSpace

namespace Papers.arxiv_2011_06064

/-! ### Weak Convexity Definitions and Hierarchy -/

section WeakConvexityDefs

/-- An objective `f : EuclideanSpace ℝ (Fin n) → ℝ` is `P₀`-weakly convex if `P₀` is a probability
measure and there exists a threshold `σStar > 0` above which every scaled-translation family
`θ ↦ scaledTranslatedMeasure P₀ θ σ` integrates `f` and produces a convex stochastic relaxation on
`Set.univ`. -/
def IsWeaklyConvex {n : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsProbabilityMeasure P₀ ∧
    ∃ σStar > 0, ∀ σ > σStar,
      (∀ θ, Integrable f (scaledTranslatedMeasure P₀ θ σ)) ∧
        ConvexOn ℝ Set.univ (stochasticRelaxation (fun θ ↦ scaledTranslatedMeasure P₀ θ σ) f)

/-- Explicit unfolding of `IsWeaklyConvex`. -/
theorem isWeaklyConvex_def {n : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsWeaklyConvex P₀ f =
      (IsProbabilityMeasure P₀ ∧
        ∃ σStar > 0, ∀ σ > σStar,
          (∀ θ, Integrable f (scaledTranslatedMeasure P₀ θ σ)) ∧
            ConvexOn ℝ Set.univ
              (stochasticRelaxation (fun θ ↦ scaledTranslatedMeasure P₀ θ σ) f)) := by
  rfl

/-- Characterization of `IsWeaklyConvex`. -/
@[simp, grind =]
theorem isWeaklyConvex_iff {n : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsWeaklyConvex P₀ f ↔
      IsProbabilityMeasure P₀ ∧
        ∃ σStar > 0, ∀ σ > σStar,
          (∀ θ, Integrable f (scaledTranslatedMeasure P₀ θ σ)) ∧
            ConvexOn ℝ Set.univ
              (stochasticRelaxation (fun θ ↦ scaledTranslatedMeasure P₀ θ σ) f) := by
  rfl

/-- An objective `f : EuclideanSpace ℝ (Fin n) → ℝ` is strictly `P₀`-weakly convex if `P₀` is a
probability measure and there exists `σStar > 0` above which every scaled-translation family
integrates `f` and yields a strictly convex stochastic relaxation on `Set.univ`. -/
def IsStrictlyWeaklyConvex {n : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsProbabilityMeasure P₀ ∧
    ∃ σStar > 0, ∀ σ > σStar,
      (∀ θ, Integrable f (scaledTranslatedMeasure P₀ θ σ)) ∧
        StrictConvexOn ℝ Set.univ
          (stochasticRelaxation (fun θ ↦ scaledTranslatedMeasure P₀ θ σ) f)

/-- Explicit unfolding of `IsStrictlyWeaklyConvex`. -/
theorem isStrictlyWeaklyConvex_def {n : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsStrictlyWeaklyConvex P₀ f =
      (IsProbabilityMeasure P₀ ∧
        ∃ σStar > 0, ∀ σ > σStar,
          (∀ θ, Integrable f (scaledTranslatedMeasure P₀ θ σ)) ∧
            StrictConvexOn ℝ Set.univ
              (stochasticRelaxation (fun θ ↦ scaledTranslatedMeasure P₀ θ σ) f)) := by
  rfl

/-- Characterization of `IsStrictlyWeaklyConvex`. -/
@[simp, grind =]
theorem isStrictlyWeaklyConvex_iff {n : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStrictlyWeaklyConvex P₀ f ↔
      IsProbabilityMeasure P₀ ∧
        ∃ σStar > 0, ∀ σ > σStar,
          (∀ θ, Integrable f (scaledTranslatedMeasure P₀ θ σ)) ∧
            StrictConvexOn ℝ Set.univ
              (stochasticRelaxation (fun θ ↦ scaledTranslatedMeasure P₀ θ σ) f) := by
  rfl

/-- An objective `f : EuclideanSpace ℝ (Fin n) → ℝ` is `m`-strongly `P₀`-weakly convex if `P₀` is a
probability measure and there exists `σStar > 0` above which every scaled-translation family
integrates `f` and yields an `m`-strongly convex stochastic relaxation on `Set.univ`. -/
def IsStronglyWeaklyConvex {n : ℕ} (m : ℝ) (P₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsProbabilityMeasure P₀ ∧
    ∃ σStar > 0, ∀ σ > σStar,
      (∀ θ, Integrable f (scaledTranslatedMeasure P₀ θ σ)) ∧
        StrongConvexOn Set.univ m
          (stochasticRelaxation (fun θ ↦ scaledTranslatedMeasure P₀ θ σ) f)

/-- Explicit unfolding of `IsStronglyWeaklyConvex`. -/
theorem isStronglyWeaklyConvex_def {n : ℕ} (m : ℝ) (P₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsStronglyWeaklyConvex m P₀ f =
      (IsProbabilityMeasure P₀ ∧
        ∃ σStar > 0, ∀ σ > σStar,
          (∀ θ, Integrable f (scaledTranslatedMeasure P₀ θ σ)) ∧
            StrongConvexOn Set.univ m
              (stochasticRelaxation (fun θ ↦ scaledTranslatedMeasure P₀ θ σ) f)) := by
  rfl

/-- Characterization of `IsStronglyWeaklyConvex`. -/
@[simp, grind =]
theorem isStronglyWeaklyConvex_iff {n : ℕ} {m : ℝ} {P₀ : Measure (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStronglyWeaklyConvex m P₀ f ↔
      IsProbabilityMeasure P₀ ∧
        ∃ σStar > 0, ∀ σ > σStar,
          (∀ θ, Integrable f (scaledTranslatedMeasure P₀ θ σ)) ∧
            StrongConvexOn Set.univ m
              (stochasticRelaxation (fun θ ↦ scaledTranslatedMeasure P₀ θ σ) f) := by
  rfl

/-- Strong weak convexity with modulus `0` coincides with ordinary weak convexity. -/
theorem isStronglyWeaklyConvex_zero_iff {n : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStronglyWeaklyConvex 0 P₀ f ↔ IsWeaklyConvex P₀ f := by
  simp [isStronglyWeaklyConvex_iff, isWeaklyConvex_iff]

/-- Monotonicity of `IsStronglyWeaklyConvex` in the strong-convexity modulus: if `m₁ ≤ m₂`, then
`m₂`-strong weak convexity implies `m₁`-strong weak convexity. -/
theorem IsStronglyWeaklyConvex.mono {n : ℕ} {m₁ m₂ : ℝ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : m₁ ≤ m₂) (h : IsStronglyWeaklyConvex m₂ P₀ f) :
    IsStronglyWeaklyConvex m₁ P₀ f := by
  rcases h with ⟨hP₀, σStar, hσStar, hσ⟩
  exact ⟨hP₀, σStar, hσStar, fun σ hgt ↦ ⟨(hσ σ hgt).1, (hσ σ hgt).2.mono hm⟩⟩

/-- Strict weak convexity implies weak convexity. -/
theorem IsStrictlyWeaklyConvex.isWeaklyConvex {n : ℕ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsStrictlyWeaklyConvex P₀ f) :
    IsWeaklyConvex P₀ f := by
  rcases h with ⟨hP₀, σStar, hσStar, hσ⟩
  exact ⟨hP₀, σStar, hσStar, fun σ hgt ↦ ⟨(hσ σ hgt).1, (hσ σ hgt).2.convexOn⟩⟩

/-- Strong weak convexity with strictly positive modulus `0 < m` implies strict weak convexity. -/
theorem IsStronglyWeaklyConvex.isStrictlyWeaklyConvex {n : ℕ} {m : ℝ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsStronglyWeaklyConvex m P₀ f) (hm : 0 < m) :
    IsStrictlyWeaklyConvex P₀ f := by
  rcases h with ⟨hP₀, σStar, hσStar, hσ⟩
  exact ⟨hP₀, σStar, hσStar, fun σ hgt ↦ ⟨(hσ σ hgt).1, (hσ σ hgt).2.strictConvexOn hm⟩⟩

/-- Strong weak convexity with nonnegative modulus `0 ≤ m` implies weak convexity. -/
theorem IsStronglyWeaklyConvex.isWeaklyConvex {n : ℕ} {m : ℝ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsStronglyWeaklyConvex m P₀ f) (hm : 0 ≤ m) :
    IsWeaklyConvex P₀ f :=
  isStronglyWeaklyConvex_zero_iff.mp (h.mono hm)

end WeakConvexityDefs

/-! ### Lebesgue Density of Scaled-Translated Measures -/

section ScaledTranslatedDensity

/-- If `P₀` admits a Lebesgue density `k₀` on `EuclideanSpace ℝ (Fin n)`, then for every `θ` and
`σ > 0`, `scaledTranslatedMeasure P₀ θ σ` admits the Lebesgue density
`x ↦ (σ ^ n)⁻¹ * k₀ (σ⁻¹ • (x - θ))`. -/
theorem hasMeasureDensity_scaledTranslatedMeasure {n : ℕ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin n))} {k₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (θ : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ)
    (hk₀ : HasMeasureDensity P₀ volume k₀) :
    HasMeasureDensity (scaledTranslatedMeasure P₀ θ σ) volume
      (fun x ↦ (σ ^ n)⁻¹ * k₀ (σ⁻¹ • (x - θ))) := by
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ σ⁻¹ • (x - θ)
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hσ_inv_ne : σ⁻¹ ≠ 0 := inv_ne_zero hσ_ne
  have hg_meas : Measurable g := by fun_prop
  have hmap_vol :
      Measure.map g (volume : Measure (EuclideanSpace ℝ (Fin n))) =
        ENNReal.ofReal (σ ^ n) • (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    have hcomp : g = (fun y : EuclideanSpace ℝ (Fin n) ↦ σ⁻¹ • y) ∘ fun x ↦ x + (-θ) := by
      ext x i
      simp [g, sub_eq_add_neg]
    rw [hcomp, ← Measure.map_map (measurable_const_smul σ⁻¹) (measurable_add_const (-θ)),
      map_add_right_eq_self, Measure.map_addHaar_smul volume hσ_inv_ne, finrank_euclideanSpace_fin,
      inv_pow, inv_inv, abs_of_pos (pow_pos hσ n)]
  have hg_qmp : QuasiMeasurePreserving g volume volume := by
    refine ⟨hg_meas.aemeasurable, ?_⟩
    rw [hmap_vol]
    exact Measure.smul_absolutelyContinuous
  have hk_aemeas : AEMeasurable (fun x ↦ (σ ^ n)⁻¹ * k₀ (g x)) volume :=
    aemeasurable_const.mul (hk₀.aemeasurable.comp_quasiMeasurePreserving hg_qmp)
  have hk_nonneg : 0 ≤ᵐ[volume] fun x ↦ (σ ^ n)⁻¹ * k₀ (g x) := by
    filter_upwards [hg_qmp.ae hk₀.ae_nonneg] with x hx
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hσ.le n)) hx
  rw [hasMeasureDensity_iff]
  refine ⟨hk_aemeas, hk_nonneg, ?_⟩
  ext A hA
  rw [scaledTranslatedMeasure_apply P₀ θ σ hA, hk₀.measure_apply ((by fun_prop : Measurable _) hA),
    withDensity_apply _ hA]
  have hpre : (fun x ↦ σ • x + θ) ⁻¹' A = g '' A := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, g]
    constructor
    · intro hx
      refine ⟨σ • x + θ, hx, ?_⟩
      simp [add_sub_cancel_right, inv_smul_smul₀ hσ_ne]
    · rintro ⟨y, hy, rfl⟩
      simpa [smul_inv_smul₀ hσ_ne] using hy
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    (Homeomorph.addRight (-θ)).trans (Homeomorph.smulOfNeZero σ⁻¹ hσ_inv_ne)
  have he_coe : (e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = g := by
    ext x i
    simp [e, g, sub_eq_add_neg]
  have hg_emb : MeasurableEmbedding g := he_coe ▸ e.measurableEmbedding
  have hg_inj : Function.Injective g := he_coe ▸ e.injective
  have hrestr :
      (Measure.map g (volume : Measure (EuclideanSpace ℝ (Fin n)))).restrict (g '' A) =
        Measure.map g ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict A) := by
    rw [hg_emb.restrict_map, Set.preimage_image_eq A hg_inj]
  calc
    ∫⁻ x in (fun x ↦ σ • x + θ) ⁻¹' A, ENNReal.ofReal (k₀ x) ∂volume
      = ENNReal.ofReal (σ ^ n)⁻¹ *
          ∫⁻ x in g '' A, ENNReal.ofReal (k₀ x) ∂(Measure.map g volume) := by
        rw [hpre, hmap_vol, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hσ.le n)),
          inv_mul_cancel₀ (pow_ne_zero n hσ_ne), ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal (σ ^ n)⁻¹ *
          ∫⁻ x in A, ENNReal.ofReal (k₀ (g x)) ∂volume := by
        rw [hrestr, hg_emb.lintegral_map]
    _ = ∫⁻ x in A, ENNReal.ofReal ((σ ^ n)⁻¹ * k₀ (g x)) ∂volume := by
        have hae : AEMeasurable (fun x ↦ ENNReal.ofReal (k₀ (g x))) (volume.restrict A) :=
          (hk₀.aemeasurable.comp_quasiMeasurePreserving hg_qmp).ennreal_ofReal.restrict
        rw [← lintegral_const_mul'' (ENNReal.ofReal (σ ^ n)⁻¹) hae]
        refine setLIntegral_congr_fun hA fun x _ ↦ ?_
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hσ.le n))]

/-- Explicit Lebesgue set-integral formula for `scaledTranslatedMeasure P₀ θ σ A` when `P₀` is a
probability measure with Lebesgue density `k₀` and `σ > 0`. -/
theorem scaledTranslatedMeasure_apply_eq_ofReal_integral {n : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P₀]
    {k₀ : EuclideanSpace ℝ (Fin n) → ℝ} (θ : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ)
    (hk₀ : HasMeasureDensity P₀ volume k₀) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) :
    scaledTranslatedMeasure P₀ θ σ A =
      ENNReal.ofReal (∫ x in A, (σ ^ n)⁻¹ * k₀ (σ⁻¹ • (x - θ))) :=
  (hasMeasureDensity_scaledTranslatedMeasure θ hσ hk₀).measure_apply_eq_ofReal_integral hA

end ScaledTranslatedDensity

/-! ### Preservation of Convexity under Translation Families -/

section PreservingConvexity

/-- Translation-family stochastic relaxations preserve `m`-strong convexity on `Set.univ`. -/
theorem strongConvexOn_stochasticRelaxation {n : ℕ}
    {P : EuclideanSpace ℝ (Fin n) → Measure (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℝ}
    (hrel : IsStochasticRelaxation P f) (htrans : IsTranslationFamily P)
    (hf : StrongConvexOn Set.univ m f) :
    StrongConvexOn Set.univ m (stochasticRelaxation P f) := by
  have := hrel.isProbabilityMeasure 0
  refine ⟨convex_univ, fun v _ w _ a b ha hb hab ↦ ?_⟩
  have hint_v : Integrable (fun x ↦ f (x + v)) (P 0) :=
    (integrable_of_isTranslationFamily_iff htrans).mp (hrel.integrable v)
  have hint_w : Integrable (fun x ↦ f (x + w)) (P 0) :=
    (integrable_of_isTranslationFamily_iff htrans).mp (hrel.integrable w)
  have hint_comb : Integrable (fun x ↦ f (x + (a • v + b • w))) (P 0) :=
    (integrable_of_isTranslationFamily_iff htrans).mp (hrel.integrable (a • v + b • w))
  let c : ℝ := a * b * (m / 2 * ‖v - w‖ ^ 2)
  have hint_av : Integrable (fun x ↦ a * f (x + v)) (P 0) := hint_v.const_mul a
  have hint_bw : Integrable (fun x ↦ b * f (x + w)) (P 0) := hint_w.const_mul b
  have hint_sum : Integrable (fun x ↦ a * f (x + v) + b * f (x + w)) (P 0) :=
    hint_av.add hint_bw
  have hint_rhs :
      Integrable (fun x ↦ a * f (x + v) + b * f (x + w) - c) (P 0) :=
    hint_sum.sub (integrable_const c)
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      f (x + (a • v + b • w)) ≤ a * f (x + v) + b * f (x + w) - c := by
    intro x
    have hcomb : x + (a • v + b • w) = a • (x + v) + b • (x + w) := by
      calc
        x + (a • v + b • w) = (a + b) • x + (a • v + b • w) := by rw [hab, one_smul]
        _ = a • (x + v) + b • (x + w) := by simp [add_smul, smul_add, add_add_add_comm]
    have hdiff : (x + v) - (x + w) = v - w := add_sub_add_left_eq_sub v w x
    have hineq := hf.2 (mem_univ (x + v)) (mem_univ (x + w)) ha hb hab
    simpa only [hcomb, hdiff, smul_eq_mul, c] using hineq
  rw [stochasticRelaxation_of_isTranslationFamily htrans f (a • v + b • w),
    stochasticRelaxation_of_isTranslationFamily htrans f v,
    stochasticRelaxation_of_isTranslationFamily htrans f w]
  calc
    ∫ x, f (x + (a • v + b • w)) ∂(P 0)
      ≤ ∫ x, (a * f (x + v) + b * f (x + w) - c) ∂(P 0) :=
        integral_mono hint_comb hint_rhs hpt
    _ = a • ∫ x, f (x + v) ∂(P 0) + b • ∫ x, f (x + w) ∂(P 0) - c := by
        rw [integral_sub hint_sum (integrable_const c),
          integral_add hint_av hint_bw,
          integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
          smul_eq_mul, smul_eq_mul]

/-- Translation-family stochastic relaxations preserve convexity on `Set.univ`. -/
theorem convexOn_stochasticRelaxation {n : ℕ}
    {P : EuclideanSpace ℝ (Fin n) → Measure (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hrel : IsStochasticRelaxation P f) (htrans : IsTranslationFamily P)
    (hf : ConvexOn ℝ Set.univ f) :
    ConvexOn ℝ Set.univ (stochasticRelaxation P f) := by
  rw [← strongConvexOn_zero] at hf ⊢
  exact strongConvexOn_stochasticRelaxation hrel htrans hf

/-- Translation-family stochastic relaxations preserve strict convexity on `Set.univ`. -/
theorem strictConvexOn_stochasticRelaxation {n : ℕ}
    {P : EuclideanSpace ℝ (Fin n) → Measure (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hrel : IsStochasticRelaxation P f) (htrans : IsTranslationFamily P)
    (hf : StrictConvexOn ℝ Set.univ f) :
    StrictConvexOn ℝ Set.univ (stochasticRelaxation P f) := by
  have := hrel.isProbabilityMeasure 0
  refine ⟨convex_univ, fun v _ w _ hvw a b ha hb hab ↦ ?_⟩
  have hint_v : Integrable (fun x ↦ f (x + v)) (P 0) :=
    (integrable_of_isTranslationFamily_iff htrans).mp (hrel.integrable v)
  have hint_w : Integrable (fun x ↦ f (x + w)) (P 0) :=
    (integrable_of_isTranslationFamily_iff htrans).mp (hrel.integrable w)
  have hint_comb : Integrable (fun x ↦ f (x + (a • v + b • w))) (P 0) :=
    (integrable_of_isTranslationFamily_iff htrans).mp (hrel.integrable (a • v + b • w))
  have hint_av : Integrable (fun x ↦ a * f (x + v)) (P 0) := hint_v.const_mul a
  have hint_bw : Integrable (fun x ↦ b * f (x + w)) (P 0) := hint_w.const_mul b
  have hint_sum : Integrable (fun x ↦ a * f (x + v) + b * f (x + w)) (P 0) :=
    hint_av.add hint_bw
  let h : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ a * f (x + v) + b * f (x + w) - f (x + (a • v + b • w))
  have hh_int : Integrable h (P 0) := hint_sum.sub hint_comb
  have hh_pos : ∀ x, 0 < h x := by
    intro x
    have hcomb : x + (a • v + b • w) = a • (x + v) + b • (x + w) := by
      calc
        x + (a • v + b • w) = (a + b) • x + (a • v + b • w) := by rw [hab, one_smul]
        _ = a • (x + v) + b • (x + w) := by simp [add_smul, smul_add, add_add_add_comm]
    have hxvw : x + v ≠ x + w := fun heq ↦ hvw (add_left_cancel heq)
    have hlt := hf.2 (mem_univ (x + v)) (mem_univ (x + w)) hxvw ha hb hab
    dsimp only [h]
    rw [hcomb]
    simpa only [smul_eq_mul, sub_pos] using hlt
  have hh_nonneg : 0 ≤ h := fun x ↦ (hh_pos x).le
  have hint_pos : 0 < ∫ x, h x ∂(P 0) := by
    have hnonneg : 0 ≤ ∫ x, h x ∂(P 0) := integral_nonneg hh_nonneg
    refine lt_of_le_of_ne hnonneg ?_
    intro hzero
    have hae : h =ᵐ[P 0] 0 :=
      (integral_eq_zero_iff_of_nonneg hh_nonneg hh_int).mp hzero.symm
    have hmem : ∀ᵐ x ∂(P 0), False := by
      filter_upwards [hae] with x hx
      exact (hh_pos x).ne' hx
    rw [ae_iff] at hmem
    simp at hmem
  have hint_eq :
      ∫ x, h x ∂(P 0) =
        a • stochasticRelaxation P f v + b • stochasticRelaxation P f w -
          stochasticRelaxation P f (a • v + b • w) := by
    dsimp only [h]
    rw [integral_sub hint_sum hint_comb, integral_add hint_av hint_bw,
      integral_const_mul, integral_const_mul,
      stochasticRelaxation_of_isTranslationFamily htrans f v,
      stochasticRelaxation_of_isTranslationFamily htrans f w,
      stochasticRelaxation_of_isTranslationFamily htrans f (a • v + b • w),
      smul_eq_mul, smul_eq_mul]
  linarith

end PreservingConvexity

/-! ### Second-Order Coordinate Hessian Bound to Strong Convexity -/

section HessianStrongConvexityBridge

private theorem euclideanSpace_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i 1 := by
  ext j
  simp [Pi.single_apply]

private theorem l1_sq_le_card_mul_norm_sq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, |v i|) ^ 2 ≤ (n : ℝ) * ‖v‖ ^ 2 := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin n ↦ |v i|)
  simpa [EuclideanSpace.real_norm_sq_eq, sq_abs] using hcs

private theorem l1_sq_le_card_sq_mul_norm_sq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, |v i|) ^ 2 ≤ (n : ℝ) ^ 2 * ‖v‖ ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Subsingleton.elim v 0]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    exact (l1_sq_le_card_mul_norm_sq v).trans
      (mul_le_mul_of_nonneg_right hnsq (sq_nonneg ‖v‖))

/-- If `G : EuclideanSpace ℝ (Fin n) → ℝ` is `C²` and all its second coordinate directional
derivatives satisfy `|∂_{ij} G(θ)| ≤ ε` with `0 ≤ ε`, then `G` is `(-(ε * n ^ 2))`-strongly convex
on `Set.univ`. -/
theorem strongConvexOn_of_contDiff_two_lineDeriv_le {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ}
    (hG : ContDiff ℝ 2 G) (hε : 0 ≤ ε)
    (hbound : ∀ (θ : EuclideanSpace ℝ (Fin n)) (i j : Fin n),
      |lineDeriv ℝ (fun s ↦ lineDeriv ℝ G s (EuclideanSpace.single j 1)) θ
        (EuclideanSpace.single i 1)| ≤ ε) :
    StrongConvexOn Set.univ (-(ε * (n : ℝ) ^ 2)) G := by
  rw [strongConvexOn_iff_convex]
  let c : ℝ := ε * (n : ℝ) ^ 2
  have hc_nonneg : 0 ≤ c := mul_nonneg hε (sq_nonneg (n : ℝ))
  let H : EuclideanSpace ℝ (Fin n) → ℝ := fun θ ↦ G θ - (-(c)) / 2 * ‖θ‖ ^ 2
  change ConvexOn ℝ Set.univ H
  have hH_eq : ∀ θ, H θ = G θ + (c / 2) * ‖θ‖ ^ 2 := fun θ ↦ by ring
  have hG_diff1 : Differentiable ℝ G := hG.differentiable (by decide)
  have hfderiv_cd : ContDiff ℝ 1 (fderiv ℝ G) :=
    hG.fderiv_right (m := 1) (by norm_num)
  have hfderiv_diff : Differentiable ℝ (fderiv ℝ G) :=
    hfderiv_cd.differentiable (by decide)
  have hpartial_eq : ∀ (θ : EuclideanSpace ℝ (Fin n)) (i j : Fin n),
      ((fderiv ℝ (fderiv ℝ G) θ) (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1) =
        lineDeriv ℝ (fun s ↦ lineDeriv ℝ G s (EuclideanSpace.single j 1)) θ
          (EuclideanSpace.single i 1) := by
    intro θ i j
    have hfun : (fun s ↦ lineDeriv ℝ G s (EuclideanSpace.single j 1)) =
        fun s ↦ (fderiv ℝ G s) (EuclideanSpace.single j 1) := by
      ext s
      exact (hG_diff1 s).lineDeriv_eq_fderiv
    rw [hfun]
    have hclm : HasFDerivAt (fun s ↦ (fderiv ℝ G s) (EuclideanSpace.single j 1))
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
          (fderiv ℝ (fderiv ℝ G) θ)) θ := by
      exact ContinuousLinearMap.hasFDerivAt
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) |>.comp θ
        (hfderiv_diff θ).hasFDerivAt
    exact (hclm.hasLineDerivAt (EuclideanSpace.single i 1)).lineDeriv.symm
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin n) := x - y
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ y + t • v
  let φ : ℝ → ℝ := fun t ↦ H (γ t)
  let φ' : ℝ → ℝ := fun t ↦ (fderiv ℝ G (γ t)) v + c * ⟪γ t, v⟫
  let φ'' : ℝ → ℝ :=
    fun t ↦ ((fderiv ℝ (fderiv ℝ G) (γ t)) v) v + c * ‖v‖ ^ 2
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := by
    intro t
    have hid : HasDerivAt (fun s : ℝ ↦ s • v) ((1 : ℝ) • v) t :=
      (hasDerivAt_id t).smul_const v
    have hadd := (hasDerivAt_const t y).add hid
    change HasDerivAt γ (0 + (1 : ℝ) • v) t at hadd
    simpa using hadd
  have hφ_deriv1 : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    have h1 : HasDerivAt (fun s ↦ G (γ s)) ((fderiv ℝ G (γ t)) v) t :=
      (hG_diff1 (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have h2 : HasDerivAt (fun s ↦ (c / 2) * ‖γ s‖ ^ 2) ((c / 2) * (2 * ⟪γ t, v⟫)) t :=
      (hγ_deriv t).norm_sq.const_mul (c / 2)
    have hsum := h1.add h2
    change HasDerivAt (fun s ↦ G (γ s) + (c / 2) * ‖γ s‖ ^ 2)
      ((fderiv ℝ G (γ t)) v + (c / 2) * (2 * ⟪γ t, v⟫)) t at hsum
    have hcongr : (fun s ↦ G (γ s) + (c / 2) * ‖γ s‖ ^ 2) = φ := by
      ext s
      exact (hH_eq (γ s)).symm
    have hval : (fderiv ℝ G (γ t)) v + (c / 2) * (2 * ⟪γ t, v⟫) = φ' t := by
      dsimp [φ']
      ring
    rwa [hcongr, hval] at hsum
  have hφ_deriv2 : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t := by
    intro t
    have hfd_t : HasDerivAt (fun s ↦ fderiv ℝ G (γ s)) ((fderiv ℝ (fderiv ℝ G) (γ t)) v) t :=
      (hfderiv_diff (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have h1 : HasDerivAt (fun s ↦ (fderiv ℝ G (γ s)) v)
        (((fderiv ℝ (fderiv ℝ G) (γ t)) v) v) t :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t hfd_t
    have hinner :
        HasDerivAt (fun s ↦ ⟪γ s, v⟫) (⟪γ t, (0 : EuclideanSpace ℝ (Fin n))⟫ + ⟪v, v⟫) t :=
      (hγ_deriv t).inner ℝ (hasDerivAt_const t v)
    have h2 : HasDerivAt (fun s ↦ c * ⟪γ s, v⟫) (c * ‖v‖ ^ 2) t := by
      simpa [real_inner_self_eq_norm_sq] using hinner.const_mul c
    have hsum := h1.add h2
    change HasDerivAt φ' (φ'' t) t at hsum
    exact hsum
  have hφ''_nonneg : ∀ t : ℝ, 0 ≤ φ'' t := by
    intro t
    have hv_sum : v = ∑ i : Fin n, v i • EuclideanSpace.single i 1 :=
      euclideanSpace_eq_sum_single v
    let B := fderiv ℝ (fderiv ℝ G) (γ t)
    have hB_expand :
        (B v) v = ∑ i : Fin n, ∑ j : Fin n,
          v i * v j * (B (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1) := by
      calc
        (B v) v = (B (∑ i : Fin n, v i • EuclideanSpace.single i 1)) v :=
            congrArg (fun u ↦ (B u) v) hv_sum
        _ = (∑ i : Fin n, v i • B (EuclideanSpace.single i 1)) v := by
            simp_rw [map_sum, map_smul]
        _ = ∑ i : Fin n, v i * (B (EuclideanSpace.single i 1)) v := by
            rw [sum_apply]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp
        _ = ∑ i : Fin n, v i *
              (B (EuclideanSpace.single i 1))
                (∑ j : Fin n, v j • EuclideanSpace.single j 1) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact congrArg (fun u ↦ v i * (B (EuclideanSpace.single i 1)) u) hv_sum
        _ = ∑ i : Fin n, ∑ j : Fin n,
              v i * v j * (B (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_smul, smul_eq_mul]
            ring
    have habs_B : |(B v) v| ≤ ε * (∑ i : Fin n, |v i|) ^ 2 := by
      rw [hB_expand]
      calc
        |∑ i : Fin n, ∑ j : Fin n,
            v i * v j * (B (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)|
          ≤ ∑ i : Fin n, |∑ j : Fin n,
              v i * v j * (B (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n,
              |v i * v j * (B (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)| :=
            Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, |v i| * |v j| * ε := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul, hpartial_eq (γ t) i j]
            exact mul_le_mul_of_nonneg_left (hbound (γ t) i j)
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = ε * (∑ i : Fin n, |v i|) ^ 2 := by
            rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
    have habs_c : |(B v) v| ≤ c * ‖v‖ ^ 2 := by
      calc
        |(B v) v| ≤ ε * (∑ i : Fin n, |v i|) ^ 2 := habs_B
        _ ≤ ε * ((n : ℝ) ^ 2 * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (l1_sq_le_card_sq_mul_norm_sq v) hε
        _ = c * ‖v‖ ^ 2 := by ring
    have hlow : -(c * ‖v‖ ^ 2) ≤ (B v) v := (abs_le.mp habs_c).1
    dsimp [φ'', B]
    linarith
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ
      (fun t _ ↦ (hφ_deriv1 t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hφ_deriv1 t).hasDerivWithinAt)
      (fun t _ ↦ (hφ_deriv2 t).hasDerivWithinAt)
      (fun t _ ↦ hφ''_nonneg t)
  have h10 := hφ_conv.2 (mem_univ (1 : ℝ)) (mem_univ (0 : ℝ)) ha hb hab
  have hγa : γ (a • (1 : ℝ) + b • (0 : ℝ)) = a • x + b • y := by
    have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
    simp only [γ, v, smul_eq_mul, mul_one, mul_zero, add_zero, hb_eq]
    ext i
    simp
    ring
  have hγ1 : γ 1 = x := by simp [γ, v]
  have hγ0 : γ 0 = y := by simp [γ]
  simpa only [φ, hγa, hγ1, hγ0] using h10

/-- Perturbation stability of strong convexity: if `R` is `m`-strongly convex, `G` is `C²` with all
coordinate second directional derivatives bounded by `ε ≥ 0`, and `ε * n ^ 2 ≤ m - mStar`, then
`θ ↦ R θ + G θ` is `mStar`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_add_of_contDiff_two_lineDeriv_le {n : ℕ}
    {R G : EuclideanSpace ℝ (Fin n) → ℝ} {m mStar ε : ℝ}
    (hR : StrongConvexOn Set.univ m R) (hG : ContDiff ℝ 2 G)
    (hε : 0 ≤ ε) (hm : ε * (n : ℝ) ^ 2 ≤ m - mStar)
    (hbound : ∀ (θ : EuclideanSpace ℝ (Fin n)) (i j : Fin n),
      |lineDeriv ℝ (fun s ↦ lineDeriv ℝ G s (EuclideanSpace.single j 1)) θ
        (EuclideanSpace.single i 1)| ≤ ε) :
    StrongConvexOn Set.univ mStar (fun θ ↦ R θ + G θ) := by
  have hG_sc : StrongConvexOn Set.univ (-(ε * (n : ℝ) ^ 2)) G :=
    strongConvexOn_of_contDiff_two_lineDeriv_le hG hε hbound
  have hsum :
      UniformConvexOn Set.univ
        ((fun r ↦ m / 2 * r ^ 2) + fun r ↦ (-(ε * (n : ℝ) ^ 2)) / 2 * r ^ 2)
        (R + G) :=
    UniformConvexOn.add hR hG_sc
  have hsum_sc : StrongConvexOn Set.univ (m - ε * (n : ℝ) ^ 2) (fun θ ↦ R θ + G θ) := by
    refine hsum.mono fun r ↦ ?_
    simp only [Pi.add_apply]
    linarith [sq_nonneg r]
  exact hsum_sc.mono (by linarith)

end HessianStrongConvexityBridge

/-! ### One-Dimensional Unbounded Cosine Disturbance under Standard Gaussian Smoothing -/

section UnboundedCosineCounterexample

/-- The one-dimensional unbounded cosine disturbance `x ↦ (x 0) * cos (x 0)` on
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def unboundedCosineDisturbance (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  x 0 * Real.cos (x 0)

/-- Explicit formula for `unboundedCosineDisturbance`. -/
theorem unboundedCosineDisturbance_def (x : EuclideanSpace ℝ (Fin 1)) :
    unboundedCosineDisturbance x = x 0 * Real.cos (x 0) := by
  rfl

/-- The one-dimensional perturbed quadratic `x ↦ ‖x‖ ^ 2 + (x 0) * cos (x 0)` on
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def quadraticPlusUnboundedCosine (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ‖x‖ ^ 2 + unboundedCosineDisturbance x

/-- Explicit formula for `quadraticPlusUnboundedCosine`. -/
theorem quadraticPlusUnboundedCosine_def (x : EuclideanSpace ℝ (Fin 1)) :
    quadraticPlusUnboundedCosine x = ‖x‖ ^ 2 + unboundedCosineDisturbance x := by
  rfl

/-- The squared Euclidean norm `x ↦ ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin 1)` is `2`-strongly convex on
`Set.univ`. -/
theorem strongConvexOn_norm_sq_two :
    StrongConvexOn Set.univ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  have hzero :
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 - (2 : ℝ) / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
    ext x
    ring
  rw [hzero]
  exact convexOn_const 0 convex_univ

private noncomputable def evalZeroHomeomorph : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ where
  toFun x := x 0
  invFun r := EuclideanSpace.single 0 r
  left_inv x := by
    ext i
    rw [Fin.eq_zero i]
    simp
  right_inv r := by simp
  continuous_toFun := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  continuous_invFun := (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) |>
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)).continuous.congr fun r ↦ by
      ext i
      simp

private theorem measurableEmbedding_eval_zero :
    MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
  evalZeroHomeomorph.measurableEmbedding

private theorem measurePreserving_eval_zero_stdGaussian :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1)))
      (gaussianReal 0 1) := by
  have hmp :=
    ProbabilityTheory.measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 1)))
      (S := ((1 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (Matrix.PosSemidef.one.smul (sq_nonneg 1)) (i := 0)
  simpa [isotropicGaussian_def, isotropicGaussian_zero_one] using hmp

private theorem integrable_abs_id_gaussianReal_zero_one :
    Integrable (fun z : ℝ ↦ |z|) (gaussianReal 0 1) := by
  simpa [Real.norm_eq_abs] using
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm

private theorem integral_odd_gaussianReal_zero_one {g : ℝ → ℝ}
    (hodd : ∀ z : ℝ, g (-z) = -g z) :
    ∫ z, g z ∂(gaussianReal 0 1) = 0 := by
  have hmap : (gaussianReal (0 : ℝ) 1).map (fun z ↦ -z) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
  have heq : ∫ z, g z ∂(gaussianReal 0 1) = -∫ z, g z ∂(gaussianReal 0 1) := by
    calc
      ∫ z, g z ∂(gaussianReal 0 1)
        = ∫ z, g z ∂((gaussianReal 0 1).map (fun x ↦ -x)) := by rw [hmap]
      _ = ∫ z, g (-z) ∂(gaussianReal 0 1) :=
          (Homeomorph.neg ℝ).measurableEmbedding.integral_map g
      _ = ∫ z, -g z ∂(gaussianReal 0 1) := by simp_rw [hodd]
      _ = -∫ z, g z ∂(gaussianReal 0 1) := integral_neg g
  linarith

private theorem integral_cos_mul_gaussianReal_zero_one (s : ℝ) :
    ∫ z, Real.cos (s * z) ∂(gaussianReal 0 1) = Real.exp (-(s ^ 2 / 2)) := by
  have hcf := congrArg Complex.re (charFun_gaussianReal (μ := (0 : ℝ)) (v := 1) s)
  rw [charFun_apply_real] at hcf
  have hint_cexp :
      Integrable (fun z : ℝ ↦ Complex.exp (↑s * ↑z * Complex.I)) (gaussianReal 0 1) := by
    refine Integrable.of_bound ?_ 1 ?_
    · fun_prop
    · filter_upwards with z
      have hmul : (↑s * ↑z * Complex.I : ℂ) = ↑(s * z) * Complex.I := by push_cast; ring
      rw [hmul, Complex.norm_exp_ofReal_mul_I]
  have hre_int :
      (∫ z : ℝ, Complex.exp (↑s * ↑z * Complex.I) ∂(gaussianReal 0 1)).re =
        ∫ z : ℝ, (Complex.exp (↑s * ↑z * Complex.I)).re ∂(gaussianReal 0 1) :=
    (Complex.reCLM.integral_comp_comm hint_cexp).symm
  rw [hre_int] at hcf
  have hre_lhs :
      (fun z : ℝ ↦ (Complex.exp (↑s * ↑z * Complex.I)).re) = fun z ↦ Real.cos (s * z) := by
    ext z
    have hmul : (↑s * ↑z * Complex.I : ℂ) = ↑(s * z) * Complex.I := by push_cast; ring
    rw [hmul, Complex.exp_ofReal_mul_I_re]
  have hre_rhs :
      (Complex.exp (↑s * ↑(0 : ℝ) * Complex.I - ↑(1 : ℝ≥0) * (↑s : ℂ) ^ 2 / 2)).re =
        Real.exp (-(s ^ 2 / 2)) := by
    have harg :
        (↑s * ↑(0 : ℝ) * Complex.I - ↑(1 : ℝ≥0) * (↑s : ℂ) ^ 2 / 2 : ℂ) =
          ((( -(s ^ 2 / 2) : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [hre_lhs, hre_rhs] at hcf
  exact hcf

private theorem integral_mul_sin_gaussianReal_zero_one (σ : ℝ) :
    ∫ z, z * Real.sin (σ * z) ∂(gaussianReal 0 1) = σ * Real.exp (-(σ ^ 2 / 2)) := by
  let F : ℝ → ℝ → ℝ := fun s z ↦ -Real.cos (s * z)
  let F' : ℝ → ℝ → ℝ := fun s z ↦ z * Real.sin (s * z)
  have hid_int : Integrable (fun z : ℝ ↦ |z|) (gaussianReal 0 1) :=
    integrable_abs_id_gaussianReal_zero_one
  have hF_int : Integrable (F σ) (gaussianReal 0 1) := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards with z
    simp [F, Real.abs_cos_le_one]
  have hderiv_int :
      HasDerivAt (fun s ↦ ∫ z, F s z ∂(gaussianReal 0 1))
        (∫ z, F' σ z ∂(gaussianReal 0 1)) σ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Set.univ) (bound := fun z : ℝ ↦ |z|) univ_mem ?_ hF_int (by fun_prop) ?_ hid_int ?_).2
    · exact Eventually.of_forall fun s ↦ (by fun_prop : Continuous (F s)).aestronglyMeasurable
    · filter_upwards with z s _
      simp only [F', Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg z) (Real.abs_sin_le_one _)
    · filter_upwards with z s _
      have hlin : HasDerivAt (fun t : ℝ ↦ t * z) z s := by
        simpa using (hasDerivAt_id s).mul_const z
      have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (t * z)) (-Real.sin (s * z) * z) s :=
        hlin.cos
      have hneg := hcos.neg
      change HasDerivAt (fun t ↦ -Real.cos (t * z)) (-(-Real.sin (s * z) * z)) s at hneg
      convert hneg using 1
      dsimp [F']
      ring
  have hfun_eq : (fun s : ℝ ↦ ∫ z, F s z ∂(gaussianReal 0 1)) =
      fun s ↦ -Real.exp (-(s ^ 2 / 2)) := by
    ext s
    dsimp [F]
    rw [integral_neg, integral_cos_mul_gaussianReal_zero_one]
  rw [hfun_eq] at hderiv_int
  have hrhs_deriv :
      HasDerivAt (fun s : ℝ ↦ -Real.exp (-(s ^ 2 / 2))) (σ * Real.exp (-(σ ^ 2 / 2))) σ := by
    have hinner : HasDerivAt (fun s : ℝ ↦ -(s ^ 2 / 2)) (-σ) σ := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * σ) σ := by
        simpa using hasDerivAt_pow 2 σ
      have hd := (hp.div_const 2).neg
      change HasDerivAt (fun s : ℝ ↦ -(s ^ 2 / 2)) (-(2 * σ / 2)) σ at hd
      convert hd using 1
      ring
    have hexp := (hinner.exp).neg
    change HasDerivAt (fun s : ℝ ↦ -Real.exp (-(s ^ 2 / 2)))
      (-(Real.exp (-(σ ^ 2 / 2)) * (-σ))) σ at hexp
    convert hexp using 1
    ring
  exact hderiv_int.unique hrhs_deriv

private theorem integral_sq_gaussianReal_zero_one :
    ∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hvar := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  simpa using hvar

/-- Under any scaled-translated standard Gaussian measure on `EuclideanSpace ℝ (Fin 1)`,
`unboundedCosineDisturbance` is Bochner integrable. -/
theorem integrable_unboundedCosineDisturbance_scaledStdGaussian
    (θ : EuclideanSpace ℝ (Fin 1)) (σ : ℝ) :
    Integrable unboundedCosineDisturbance
      (scaledTranslatedMeasure (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1))) θ σ) := by
  rw [integrable_scaledTranslatedMeasure_iff]
  have hmp := measurePreserving_eval_zero_stdGaussian
  have hg_int :
      Integrable (fun z : ℝ ↦ (σ * z + θ 0) * Real.cos (σ * z + θ 0)) (gaussianReal 0 1) := by
    refine Integrable.mono'
      ((integrable_abs_id_gaussianReal_zero_one.const_mul |σ|).add (integrable_const |θ 0|))
      (by fun_prop) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |σ * z + θ 0| * |Real.cos (σ * z + θ 0)|
        ≤ |σ * z + θ 0| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = |σ * z + θ 0| := mul_one _
      _ ≤ |σ * z| + |θ 0| := abs_add_le _ _
      _ = |σ| * |z| + |θ 0| := by rw [abs_mul]
  exact hmp.integrable_comp_of_integrable hg_int

/-- Exact Gaussian expectation of `unboundedCosineDisturbance`: for every `σ : ℝ` and
`θ : EuclideanSpace ℝ (Fin 1)`,
`E_{θ, σ}(x cos x) = ((θ 0) cos(θ 0) - σ ^ 2 sin(θ 0)) exp(-σ ^ 2 / 2)`. -/
theorem stochasticRelaxation_scaledStdGaussian_unboundedCosineDisturbance
    (θ : EuclideanSpace ℝ (Fin 1)) (σ : ℝ) :
    stochasticRelaxation
        (fun θ' ↦ scaledTranslatedMeasure
          (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1))) θ' σ)
        unboundedCosineDisturbance θ =
      (θ 0 * Real.cos (θ 0) - σ ^ 2 * Real.sin (θ 0)) * Real.exp (-(σ ^ 2 / 2)) := by
  rw [stochasticRelaxation_scaledTranslatedMeasure]
  let y : ℝ := θ 0
  have hmp := measurePreserving_eval_zero_stdGaussian
  have hcomp_int :
      ∫ x : EuclideanSpace ℝ (Fin 1), unboundedCosineDisturbance (σ • x + θ)
          ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1))) =
        ∫ z : ℝ, (y + σ * z) * Real.cos (y + σ * z) ∂(gaussianReal 0 1) := by
    have hfun :
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ unboundedCosineDisturbance (σ • x + θ)) =
          fun x ↦ (fun z : ℝ ↦ (y + σ * z) * Real.cos (y + σ * z)) (x 0) := by
      ext x
      simp [unboundedCosineDisturbance, y, add_comm]
    rw [hfun]
    exact MeasurePreserving.integral_comp hmp measurableEmbedding_eval_zero
      (fun z : ℝ ↦ (y + σ * z) * Real.cos (y + σ * z))
  rw [hcomp_int]
  have hexpand :
      (fun z : ℝ ↦ (y + σ * z) * Real.cos (y + σ * z)) =
        fun z : ℝ ↦
          (y * Real.cos y * Real.cos (σ * z) - y * Real.sin y * Real.sin (σ * z)) +
            (σ * Real.cos y * (z * Real.cos (σ * z)) -
              σ * Real.sin y * (z * Real.sin (σ * z))) := by
    ext z
    rw [Real.cos_add]
    ring
  have hint_z : Integrable (fun z : ℝ ↦ |z|) (gaussianReal 0 1) :=
    integrable_abs_id_gaussianReal_zero_one
  have hint1 : Integrable (fun z : ℝ ↦ y * Real.cos y * Real.cos (σ * z)) (gaussianReal 0 1) := by
    refine (Integrable.of_bound (by fun_prop) 1 ?_).const_mul (y * Real.cos y)
    filter_upwards with z
    simp [Real.abs_cos_le_one]
  have hint2 : Integrable (fun z : ℝ ↦ y * Real.sin y * Real.sin (σ * z)) (gaussianReal 0 1) := by
    refine (Integrable.of_bound (by fun_prop) 1 ?_).const_mul (y * Real.sin y)
    filter_upwards with z
    simp [Real.abs_sin_le_one]
  have hint3 :
      Integrable (fun z : ℝ ↦ σ * Real.cos y * (z * Real.cos (σ * z))) (gaussianReal 0 1) := by
    refine (Integrable.mono' hint_z (by fun_prop) ?_).const_mul (σ * Real.cos y)
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg z) (Real.abs_cos_le_one _)
  have hint4 :
      Integrable (fun z : ℝ ↦ σ * Real.sin y * (z * Real.sin (σ * z))) (gaussianReal 0 1) := by
    refine (Integrable.mono' hint_z (by fun_prop) ?_).const_mul (σ * Real.sin y)
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg z) (Real.abs_sin_le_one _)
  have hint12 :
      Integrable (fun z : ℝ ↦ y * Real.cos y * Real.cos (σ * z) -
        y * Real.sin y * Real.sin (σ * z)) (gaussianReal 0 1) := hint1.sub hint2
  have hint34 :
      Integrable (fun z : ℝ ↦ σ * Real.cos y * (z * Real.cos (σ * z)) -
        σ * Real.sin y * (z * Real.sin (σ * z))) (gaussianReal 0 1) := hint3.sub hint4
  have hodd_sin : ∫ z : ℝ, Real.sin (σ * z) ∂(gaussianReal 0 1) = 0 :=
    integral_odd_gaussianReal_zero_one fun z ↦ by simp [mul_neg, Real.sin_neg]
  have hodd_zcos : ∫ z : ℝ, z * Real.cos (σ * z) ∂(gaussianReal 0 1) = 0 :=
    integral_odd_gaussianReal_zero_one fun z ↦ by simp [mul_neg, Real.cos_neg]
  rw [hexpand, integral_add hint12 hint34,
    integral_sub hint1 hint2, integral_sub hint3 hint4,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_cos_mul_gaussianReal_zero_one, hodd_sin, hodd_zcos,
    integral_mul_sin_gaussianReal_zero_one]
  dsimp [y]
  ring

private theorem integrable_norm_sq_scaledStdGaussian
    (θ : EuclideanSpace ℝ (Fin 1)) (σ : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2)
      (scaledTranslatedMeasure (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1))) θ σ) := by
  rw [integrable_scaledTranslatedMeasure_iff]
  have hmp := measurePreserving_eval_zero_stdGaussian
  have hg_int : Integrable (fun z : ℝ ↦ (σ * z + θ 0) ^ 2) (gaussianReal 0 1) := by
    have hz1 : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
    have hz2 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
    have hsq_eq :
        (fun z : ℝ ↦ (σ * z + θ 0) ^ 2) =
          fun z ↦ σ ^ 2 * z ^ 2 + 2 * σ * θ 0 * z + (θ 0) ^ 2 := by
      ext z
      ring
    rw [hsq_eq]
    exact ((hz2.const_mul (σ ^ 2)).add (hz1.const_mul (2 * σ * θ 0))).add
      (integrable_const ((θ 0) ^ 2))
  have hcomp_eq :
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖σ • x + θ‖ ^ 2) =
        (fun z : ℝ ↦ (σ * z + θ 0) ^ 2) ∘ fun x ↦ x 0 := by
    ext x
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    simp
  rw [hcomp_eq]
  exact hmp.integrable_comp_of_integrable hg_int

/-- Under any scaled-translated standard Gaussian measure on `EuclideanSpace ℝ (Fin 1)`,
`quadraticPlusUnboundedCosine` is Bochner integrable. -/
theorem integrable_quadraticPlusUnboundedCosine_scaledStdGaussian
    (θ : EuclideanSpace ℝ (Fin 1)) (σ : ℝ) :
    Integrable quadraticPlusUnboundedCosine
      (scaledTranslatedMeasure (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1))) θ σ) :=
  (integrable_norm_sq_scaledStdGaussian θ σ).add
    (integrable_unboundedCosineDisturbance_scaledStdGaussian θ σ)

/-- Exact Gaussian expectation of `quadraticPlusUnboundedCosine` for every `σ : ℝ`:
`E_{θ, σ}(‖x‖ ^ 2 + x cos x)` equals
`(θ 0) ^ 2 + σ ^ 2 + ((θ 0) cos(θ 0) - σ ^ 2 sin(θ 0)) exp(-σ ^ 2 / 2)`. -/
theorem stochasticRelaxation_scaledStdGaussian_quadraticPlusUnboundedCosine
    (θ : EuclideanSpace ℝ (Fin 1)) (σ : ℝ) :
    stochasticRelaxation
        (fun θ' ↦ scaledTranslatedMeasure
          (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1))) θ' σ)
        quadraticPlusUnboundedCosine θ =
      (θ 0) ^ 2 + σ ^ 2 +
        (θ 0 * Real.cos (θ 0) - σ ^ 2 * Real.sin (θ 0)) * Real.exp (-(σ ^ 2 / 2)) := by
  have hint_sq := integrable_norm_sq_scaledStdGaussian θ σ
  have hint_cos := integrable_unboundedCosineDisturbance_scaledStdGaussian θ σ
  have hsplit :
      stochasticRelaxation
          (fun θ' ↦ scaledTranslatedMeasure
            (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1))) θ' σ)
          quadraticPlusUnboundedCosine θ =
        stochasticRelaxation
          (fun θ' ↦ scaledTranslatedMeasure
            (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1))) θ' σ)
          (fun x ↦ ‖x‖ ^ 2) θ +
        stochasticRelaxation
          (fun θ' ↦ scaledTranslatedMeasure
            (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1))) θ' σ)
          unboundedCosineDisturbance θ :=
    stochasticRelaxation_add hint_sq hint_cos
  rw [hsplit, stochasticRelaxation_scaledStdGaussian_unboundedCosineDisturbance θ σ]
  suffices hsq :
      stochasticRelaxation
          (fun θ' ↦ scaledTranslatedMeasure
            (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1))) θ' σ)
          (fun x ↦ ‖x‖ ^ 2) θ = (θ 0) ^ 2 + σ ^ 2 by
    rw [hsq]
  rw [stochasticRelaxation_scaledTranslatedMeasure]
  have hmp := measurePreserving_eval_zero_stdGaussian
  have hcomp_int :
      ∫ x : EuclideanSpace ℝ (Fin 1), ‖σ • x + θ‖ ^ 2
          ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1))) =
        ∫ z : ℝ, ((θ 0) ^ 2 + 2 * σ * θ 0 * z + σ ^ 2 * z ^ 2) ∂(gaussianReal 0 1) := by
    have hfun :
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖σ • x + θ‖ ^ 2) =
          fun x ↦ (fun z : ℝ ↦ (θ 0) ^ 2 + 2 * σ * θ 0 * z + σ ^ 2 * z ^ 2) (x 0) := by
      ext x
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hfun]
    exact MeasurePreserving.integral_comp hmp measurableEmbedding_eval_zero
      (fun z : ℝ ↦ (θ 0) ^ 2 + 2 * σ * θ 0 * z + σ ^ 2 * z ^ 2)
  rw [hcomp_int]
  have hint_c : Integrable (fun _ : ℝ ↦ (θ 0) ^ 2) (gaussianReal 0 1) := integrable_const _
  have hint_z1 : Integrable (fun z : ℝ ↦ 2 * σ * θ 0 * z) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).const_mul _
  have hint_cz1 : Integrable (fun z : ℝ ↦ (θ 0) ^ 2 + 2 * σ * θ 0 * z) (gaussianReal 0 1) :=
    hint_c.add hint_z1
  have hint_z2 : Integrable (fun z : ℝ ↦ σ ^ 2 * z ^ 2) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq).const_mul (σ ^ 2)
  rw [integral_add hint_cz1 hint_z2, integral_add hint_c hint_z1,
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_id_gaussianReal,
    integral_const_mul, integral_sq_gaussianReal_zero_one]
  ring

/-- For every scale `σ : ℝ` and real bound `M`, the smoothed disturbance
`θ ↦ |E_{θ, σ}(x cos x)|` exceeds `M` at some parameter `θ : EuclideanSpace ℝ (Fin 1)`. -/
theorem not_bddAbove_abs_stochasticRelaxation_unboundedCosineDisturbance
    (σ : ℝ) (M : ℝ) :
    ∃ θ : EuclideanSpace ℝ (Fin 1),
      M < |stochasticRelaxation
        (fun θ' ↦ scaledTranslatedMeasure
          (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1))) θ' σ)
        unboundedCosineDisturbance θ| := by
  have hexp_pos : 0 < Real.exp (-(σ ^ 2 / 2)) := Real.exp_pos _
  have hstep_pos : 0 < 2 * Real.pi * Real.exp (-(σ ^ 2 / 2)) := by
    positivity [Real.pi_pos, hexp_pos]
  obtain ⟨k, hk⟩ := exists_nat_gt (max M 0 / (2 * Real.pi * Real.exp (-(σ ^ 2 / 2))))
  let θ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (2 * Real.pi * (k : ℝ))
  refine ⟨θ, ?_⟩
  have hθ0 : θ 0 = 2 * Real.pi * (k : ℝ) := by simp [θ]
  have hcos : Real.cos (θ 0) = 1 := by
    rw [hθ0, show 2 * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) by ring]
    exact Real.cos_nat_mul_two_pi k
  have hsin : Real.sin (θ 0) = 0 := by
    rw [hθ0, show 2 * Real.pi * (k : ℝ) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi (2 * k)
  rw [stochasticRelaxation_scaledStdGaussian_unboundedCosineDisturbance θ σ, hcos, hsin]
  have hval :
      (θ 0 * 1 - σ ^ 2 * 0) * Real.exp (-(σ ^ 2 / 2)) =
        (k : ℝ) * (2 * Real.pi * Real.exp (-(σ ^ 2 / 2))) := by
    rw [hθ0]
    ring
  rw [hval, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hstep_pos.le)]
  have hM : max M 0 < (k : ℝ) * (2 * Real.pi * Real.exp (-(σ ^ 2 / 2))) :=
    (div_lt_iff₀ hstep_pos).mp hk
  exact (le_max_left M 0).trans_lt hM

/-- For every scale `σ : ℝ`, the Gaussian-smoothed objective
`θ ↦ E_{θ, σ}(‖x‖ ^ 2 + x cos x)` on `EuclideanSpace ℝ (Fin 1)` is not convex on `Set.univ`. -/
theorem not_convexOn_stochasticRelaxation_quadraticPlusUnboundedCosine
    (σ : ℝ) :
    ¬ ConvexOn ℝ Set.univ
      (stochasticRelaxation
        (fun θ' ↦ scaledTranslatedMeasure
          (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1))) θ' σ)
        quadraticPlusUnboundedCosine) := by
  intro hconv
  let F :=
    stochasticRelaxation
      (fun θ' ↦ scaledTranslatedMeasure
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1))) θ' σ)
      quadraticPlusUnboundedCosine
  have hexp_pos : 0 < Real.exp (-(σ ^ 2 / 2)) := Real.exp_pos _
  have hstep_pos : 0 < 2 * Real.pi * Real.exp (-(σ ^ 2 / 2)) := by
    positivity [Real.pi_pos, hexp_pos]
  obtain ⟨k, hk⟩ := exists_nat_gt ((Real.pi ^ 2 / 4) / (2 * Real.pi * Real.exp (-(σ ^ 2 / 2))))
  let t₀ : ℝ := 2 * Real.pi * (k : ℝ)
  let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (t₀ - Real.pi / 2)
  let w : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (t₀ + Real.pi / 2)
  let mid : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w
  have hv0 : v 0 = t₀ - Real.pi / 2 := by simp [v]
  have hw0 : w 0 = t₀ + Real.pi / 2 := by simp [w]
  have hmid0 : mid 0 = t₀ := by
    simp only [mid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv0, hw0]
    ring
  have hcos_t0 : Real.cos t₀ = 1 := by
    dsimp [t₀]
    rw [show 2 * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) by ring]
    exact Real.cos_nat_mul_two_pi k
  have hsin_t0 : Real.sin t₀ = 0 := by
    dsimp [t₀]
    rw [show 2 * Real.pi * (k : ℝ) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi (2 * k)
  have hcos_v : Real.cos (v 0) = 0 := by
    rw [hv0, Real.cos_sub_pi_div_two, hsin_t0]
  have hsin_v : Real.sin (v 0) = -1 := by
    rw [hv0, Real.sin_sub_pi_div_two, hcos_t0]
  have hcos_w : Real.cos (w 0) = 0 := by
    rw [hw0, Real.cos_add_pi_div_two, hsin_t0, neg_zero]
  have hsin_w : Real.sin (w 0) = 1 := by
    rw [hw0, Real.sin_add_pi_div_two, hcos_t0]
  have hFv :
      F v = (t₀ - Real.pi / 2) ^ 2 + σ ^ 2 + σ ^ 2 * Real.exp (-(σ ^ 2 / 2)) := by
    dsimp [F]
    rw [stochasticRelaxation_scaledStdGaussian_quadraticPlusUnboundedCosine v σ,
      hcos_v, hsin_v, hv0]
    ring
  have hFw :
      F w = (t₀ + Real.pi / 2) ^ 2 + σ ^ 2 - σ ^ 2 * Real.exp (-(σ ^ 2 / 2)) := by
    dsimp [F]
    rw [stochasticRelaxation_scaledStdGaussian_quadraticPlusUnboundedCosine w σ,
      hcos_w, hsin_w, hw0]
    ring
  have hFmid :
      F mid = t₀ ^ 2 + σ ^ 2 + t₀ * Real.exp (-(σ ^ 2 / 2)) := by
    dsimp [F]
    rw [stochasticRelaxation_scaledStdGaussian_quadraticPlusUnboundedCosine mid σ,
      hmid0, hcos_t0, hsin_t0]
    ring
  have ha_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hab : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hmid_ineq :=
    hconv.2 (mem_univ v) (mem_univ w) ha_nonneg ha_nonneg hab
  change F mid ≤ (1 / 2 : ℝ) * F v + (1 / 2 : ℝ) * F w at hmid_ineq
  rw [hFmid, hFv, hFw] at hmid_ineq
  have hk_gt : Real.pi ^ 2 / 4 < t₀ * Real.exp (-(σ ^ 2 / 2)) := by
    have hmul := (div_lt_iff₀ hstep_pos).mp hk
    dsimp [t₀]
    linarith
  linarith

/-- The one-dimensional objective `quadraticPlusUnboundedCosine` (`x ↦ ‖x‖ ^ 2 + x cos x`) is not
weakly convex with respect to the standard Gaussian measure on `EuclideanSpace ℝ (Fin 1)`. -/
theorem not_isWeaklyConvex_stdGaussian_quadraticPlusUnboundedCosine :
    ¬ IsWeaklyConvex (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1)))
      quadraticPlusUnboundedCosine := by
  rintro ⟨_, σStar, _, hσ⟩
  have hgt : σStar < σStar + 1 := lt_add_of_pos_right σStar zero_lt_one
  exact not_convexOn_stochasticRelaxation_quadraticPlusUnboundedCosine (σStar + 1)
    (hσ (σStar + 1) hgt).2

/-- For every `mStar ≥ 0`, `quadraticPlusUnboundedCosine` is not `mStar`-strongly weakly convex
with respect to the standard Gaussian measure on `EuclideanSpace ℝ (Fin 1)`. -/
theorem not_isStronglyWeaklyConvex_stdGaussian_quadraticPlusUnboundedCosine
    {mStar : ℝ} (hm : 0 ≤ mStar) :
    ¬ IsStronglyWeaklyConvex mStar (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1)))
      quadraticPlusUnboundedCosine := by
  intro hsc
  exact not_isWeaklyConvex_stdGaussian_quadraticPlusUnboundedCosine (hsc.isWeaklyConvex hm)

end UnboundedCosineCounterexample

end Papers.arxiv_2011_06064
