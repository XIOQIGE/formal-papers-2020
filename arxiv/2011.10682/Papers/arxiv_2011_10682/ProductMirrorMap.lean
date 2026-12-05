module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bolin Gao, Lacra Pavel, "Continuous-Time
   Convergence Rates in Potential and Monotone Games", arXiv:2011.10682v3,
   https://arxiv.org/abs/2011.10682, DOI: https://doi.org/10.1137/20m1381873. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10682.MirrorBregmanAndSteepness

/-!
# Product Mirror Regularizers, Scaled Conjugates, and Mirror Maps on `PiLp 2 E`

This module constructs stacked multi-player regularizers `productRegularizer ϑ` and product mirror
maps `productMirrorMap Ω ε ϑ` on `PiLp 2 E` from per-player regularizers `ϑ p` on `Ω p`, proving
their additive conjugate and Bregman divergence decompositions, Lipschitz continuity, Riesz
gradient formulas, and finite-dimensional steep interiority properties.

## Main declarations

- `Papers.arxiv_2011_10682.productRegularizer`, `Papers.arxiv_2011_10682.productMirrorMap`,
  `Papers.arxiv_2011_10682.productMirrorMap_mem`: product sum regularizer and stacked mirror map
  on `PiLp 2 E`.
- `Papers.arxiv_2011_10682.isMirrorRegularizerOn_productRegularizer`,
  `Papers.arxiv_2011_10682.productMirrorMap_eq_mirrorMap`,
  `Papers.arxiv_2011_10682.mirrorConj_productRegularizer_eq_sum`,
  `Papers.arxiv_2011_10682.lipschitzWith_productMirrorMap`,
  `Papers.arxiv_2011_10682.continuous_productMirrorMap`: joint regularizer, conjugate additive
  decomposition, and Lipschitz regularity.
- `Papers.arxiv_2011_10682.hasGradientAt_productRegularizer`,
  `Papers.arxiv_2011_10682.gradient_productRegularizer`,
  `Papers.arxiv_2011_10682.bregmanDivergence_productRegularizer_eq_sum`,
  `Papers.arxiv_2011_10682.bregmanDivergence_mirrorConj_productRegularizer_eq_sum`,
  `Papers.arxiv_2011_10682.productMirrorMap_mem_intrinsicInterior_of_isSteepRegularizerOn`:
  additive primal/dual Bregman decompositions and finite-dimensional steep interiority.

## Source correspondence

Anchored to `Continuous_Time_Rates_In_Potential_Monotone_Game.tex`:

- Section 3, Equation (MD), Theorem 4.4, and Remark 4.5: stacked product
  regularizer `h(x) = \sum_{p} \vartheta^p(x^p)` and product mirror map
  `C_\epsilon(z) = (C^p_\epsilon(z^p))_{p \in \mathcal{N}}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2011_10682

open GameTheory Set

/-! ### Product Regularizers, Conjugates, and Mirror Maps on `PiLp 2 E` -/

section ProductRegularizerDefs

variable {ι : Type*} {E : ι → Type*}

/-- Sum regularizer `h(x) = ∑ p, ϑ p (x p)` on `PiLp 2 E`. -/
def productRegularizer [Fintype ι] (ϑ : ∀ p, E p → ℝ) (x : PiLp 2 E) : ℝ :=
  ∑ p, ϑ p (x p)

/-- Definitional equality for `Papers.arxiv_2011_10682.productRegularizer`. -/
theorem productRegularizer_def [Fintype ι] (ϑ : ∀ p, E p → ℝ) (x : PiLp 2 E) :
    productRegularizer ϑ x = ∑ p, ϑ p (x p) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2011_10682.productRegularizer`. -/
@[simp, grind =]
theorem productRegularizer_apply [Fintype ι] (ϑ : ∀ p, E p → ℝ) (x : PiLp 2 E) :
    productRegularizer ϑ x = ∑ p, ϑ p (x p) := rfl

section MirrorMapBase

variable [∀ p, NormedAddCommGroup (E p)] [∀ p, InnerProductSpace ℝ (E p)]

/-- Product mirror map `C_ε(z) = (C_ε^p(z^p))_p` assembled in `PiLp 2 E`. -/
noncomputable def productMirrorMap (Ω : ∀ p, Set (E p)) (ε : ℝ) (ϑ : ∀ p, E p → ℝ)
    (z : PiLp 2 E) : PiLp 2 E :=
  WithLp.toLp 2 (fun p ↦ mirrorMap (Ω p) ε (ϑ p) (z p))

/-- Definitional equality for `Papers.arxiv_2011_10682.productMirrorMap`. -/
theorem productMirrorMap_def (Ω : ∀ p, Set (E p)) (ε : ℝ) (ϑ : ∀ p, E p → ℝ) (z : PiLp 2 E) :
    productMirrorMap Ω ε ϑ z = WithLp.toLp 2 (fun p ↦ mirrorMap (Ω p) ε (ϑ p) (z p)) := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2011_10682.productMirrorMap`. -/
@[simp, grind =]
theorem productMirrorMap_apply (Ω : ∀ p, Set (E p)) (ε : ℝ) (ϑ : ∀ p, E p → ℝ)
    (z : PiLp 2 E) (p : ι) :
    productMirrorMap Ω ε ϑ z p = mirrorMap (Ω p) ε (ϑ p) (z p) := rfl

/-- `productMirrorMap Ω ε ϑ z` always lies in `piLpStrategySet Ω`. -/
theorem productMirrorMap_mem {Ω : ∀ p, Set (E p)} {ρ ε : ℝ} {ϑ : ∀ p, E p → ℝ}
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hε : 0 < ε) (z : PiLp 2 E) :
    productMirrorMap Ω ε ϑ z ∈ piLpStrategySet Ω :=
  mem_piLpStrategySet_iff.mpr fun p ↦ mirrorMap_mem (hϑ p) hε (z p)

end MirrorMapBase

end ProductRegularizerDefs

section ProductMirrorMapCalculus

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ p, NormedAddCommGroup (E p)] [∀ p, InnerProductSpace ℝ (E p)]
  {Ω : ∀ p, Set (E p)} {ρ ε : ℝ} {ϑ : ∀ p, E p → ℝ}

/-- `productRegularizer ϑ` is a `ρ`-strongly convex mirror regularizer on `piLpStrategySet Ω`. -/
theorem isMirrorRegularizerOn_productRegularizer
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ) :
    IsMirrorRegularizerOn (piLpStrategySet Ω) ρ (productRegularizer ϑ) := by
  rw [isMirrorRegularizerOn_iff]
  refine ⟨nonempty_piLpStrategySet fun p ↦ (hϑ p).nonempty,
    isCompact_piLpStrategySet fun p ↦ (hϑ p).isCompact,
    convex_piLpStrategySet fun p ↦ (hϑ p).convex, hρ, ?_, ?_⟩
  · have hlsc : ∀ p ∈ (Finset.univ : Finset ι),
        LowerSemicontinuousOn (fun x : PiLp 2 E ↦ ϑ p (x p)) (piLpStrategySet Ω) := fun p _ ↦
      (hϑ p).lowerSemicontinuousOn.comp (PiLp.continuous_apply 2 E p).continuousOn
        fun x hx ↦ mem_piLpStrategySet_iff.mp hx p
    simpa only [funext (productRegularizer_def ϑ)] using lowerSemicontinuousOn_sum hlsc
  · refine ⟨convex_piLpStrategySet fun p ↦ (hϑ p).convex, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ by
      simpa only [smul_eq_mul] using (hϑ p).strongConvexOn.2
        (mem_piLpStrategySet_iff.mp hx p) (mem_piLpStrategySet_iff.mp hy p) ha hb hab
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, smul_eq_mul,
      PiLp.norm_sq_eq_of_L2, PiLp.sub_apply] at hsum ⊢
    exact hsum

/-- `productMirrorMap Ω ε ϑ` equals the joint `mirrorMap` of `productRegularizer ϑ`. -/
theorem productMirrorMap_eq_mirrorMap (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p))
    (hρ : 0 < ρ) (hε : 0 < ε) (z : PiLp 2 E) :
    productMirrorMap Ω ε ϑ z = mirrorMap (piLpStrategySet Ω) ε (productRegularizer ϑ) z := by
  refine ((mirrorMap_eq_iff (isMirrorRegularizerOn_productRegularizer hϑ hρ) hε).mpr
    ⟨productMirrorMap_mem hϑ hε z, fun y hy ↦ ?_⟩).symm
  change inner ℝ y z - ε * productRegularizer ϑ y ≤
    inner ℝ (productMirrorMap Ω ε ϑ z) z - ε * productRegularizer ϑ (productMirrorMap Ω ε ϑ z)
  rw [PiLp.inner_apply, PiLp.inner_apply, productRegularizer_apply, productRegularizer_apply,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hm := isMaxOn_mirrorMap (hϑ p) hε (z p) (mem_piLpStrategySet_iff.mp hy p)
  change inner ℝ (y p) (z p) - ε * ϑ p (y p) ≤ inner ℝ (mirrorMap (Ω p) ε (ϑ p) (z p)) (z p) -
    ε * ϑ p (mirrorMap (Ω p) ε (ϑ p) (z p)) at hm
  exact hm

/-- Additive decomposition of the joint scaled conjugate on `piLpStrategySet Ω`. -/
theorem mirrorConj_productRegularizer_eq_sum (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p))
    (hρ : 0 < ρ) (hε : 0 < ε) (z : PiLp 2 E) :
    mirrorConj (piLpStrategySet Ω) ε (productRegularizer ϑ) z =
      ∑ p, mirrorConj (Ω p) ε (ϑ p) (z p) := by
  rw [mirrorConj_eq (isMirrorRegularizerOn_productRegularizer hϑ hρ) hε z,
    ← productMirrorMap_eq_mirrorMap hϑ hρ hε z, PiLp.inner_apply, productRegularizer_apply,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [productMirrorMap_apply, ← mirrorConj_eq (hϑ p) hε (z p)]

/-- `(ε * ρ)⁻¹`-Lipschitz continuity of `productMirrorMap Ω ε ϑ`. -/
theorem lipschitzWith_productMirrorMap (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p))
    (hρ : 0 < ρ) (hε : 0 < ε) :
    LipschitzWith (Real.toNNReal (ε * ρ)⁻¹) (productMirrorMap Ω ε ϑ) := by
  rw [show productMirrorMap Ω ε ϑ = mirrorMap (piLpStrategySet Ω) ε (productRegularizer ϑ) from
    funext (productMirrorMap_eq_mirrorMap hϑ hρ hε)]
  exact lipschitzWith_mirrorMap (isMirrorRegularizerOn_productRegularizer hϑ hρ) hε

/-- Fréchet derivative of `productRegularizer ϑ` at `x`. -/
theorem hasFDerivAt_productRegularizer {x : PiLp 2 E}
    (hdiff : ∀ p, DifferentiableAt ℝ (ϑ p) (x p)) :
    HasFDerivAt (productRegularizer ϑ)
      (∑ p, (fderiv ℝ (ϑ p) (x p)).comp (PiLp.proj 2 E p)) x := by
  have hterm : ∀ p ∈ (Finset.univ : Finset ι), HasFDerivAt (fun y : PiLp 2 E ↦ ϑ p (y p))
      ((fderiv ℝ (ϑ p) (x p)).comp (PiLp.proj 2 E p)) x :=
    fun p _ ↦ (hdiff p).hasFDerivAt.comp x (PiLp.proj 2 E p).hasFDerivAt
  simpa only [funext (productRegularizer_def ϑ)] using HasFDerivAt.fun_sum hterm

/-- Fréchet differentiability of `productRegularizer ϑ` at `x`. -/
theorem differentiableAt_productRegularizer {x : PiLp 2 E}
    (hdiff : ∀ p, DifferentiableAt ℝ (ϑ p) (x p)) : DifferentiableAt ℝ (productRegularizer ϑ) x :=
  (hasFDerivAt_productRegularizer hdiff).differentiableAt

/-- Additive Bregman divergence decomposition for `productRegularizer ϑ`. -/
theorem bregmanDivergence_productRegularizer_eq_sum {x y : PiLp 2 E}
    (hdiff : ∀ p, DifferentiableAt ℝ (ϑ p) (y p)) :
    bregmanDivergence (productRegularizer ϑ) x y = ∑ p, bregmanDivergence (ϑ p) (x p) (y p) := by
  rw [(hasFDerivAt_productRegularizer hdiff).bregmanDivergence_eq x,
    productRegularizer_apply, productRegularizer_apply, sum_apply]
  simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply, PiLp.sub_apply,
    bregmanDivergence_def, Finset.sum_sub_distrib]

end ProductMirrorMapCalculus

section ProductMirrorMapFiniteAndComplete

/-- Global continuity of `productMirrorMap Ω ε ϑ`. -/
theorem continuous_productMirrorMap {ι : Type*} [Finite ι] {E : ι → Type*}
    [∀ p, NormedAddCommGroup (E p)] [∀ p, InnerProductSpace ℝ (E p)]
    {Ω : ∀ p, Set (E p)} {ρ ε : ℝ} {ϑ : ∀ p, E p → ℝ}
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ) (hε : 0 < ε) :
    Continuous (productMirrorMap Ω ε ϑ) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  exact (lipschitzWith_productMirrorMap hϑ hρ hε).continuous

section Complete

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ p, NormedAddCommGroup (E p)] [∀ p, InnerProductSpace ℝ (E p)] [∀ p, CompleteSpace (E p)]
  {Ω : ∀ p, Set (E p)} {ρ ε : ℝ} {ϑ : ∀ p, E p → ℝ}

/-- Riesz gradient of `productRegularizer ϑ` at `x`. -/
theorem hasGradientAt_productRegularizer {x : PiLp 2 E}
    (hdiff : ∀ p, DifferentiableAt ℝ (ϑ p) (x p)) :
    HasGradientAt (productRegularizer ϑ) (WithLp.toLp 2 (fun p ↦ gradient (ϑ p) (x p))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]; convert hasFDerivAt_productRegularizer hdiff using 1
  ext v; rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, sum_apply]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [PiLp.toLp_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
      ← InnerProductSpace.toDual_apply_apply, (hdiff p).hasGradientAt.hasFDerivAt.fderiv]

/-- Gradient identity for `productRegularizer ϑ`. -/
theorem gradient_productRegularizer {x : PiLp 2 E}
    (hdiff : ∀ p, DifferentiableAt ℝ (ϑ p) (x p)) :
    gradient (productRegularizer ϑ) x = WithLp.toLp 2 (fun p ↦ gradient (ϑ p) (x p)) :=
  (hasGradientAt_productRegularizer hdiff).gradient

/-- Additive dual Bregman divergence decomposition for `mirrorConj` of `productRegularizer ϑ`. -/
theorem bregmanDivergence_mirrorConj_productRegularizer_eq_sum
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ) (hε : 0 < ε)
    (z zStar : PiLp 2 E) :
    bregmanDivergence (mirrorConj (piLpStrategySet Ω) ε (productRegularizer ϑ)) z zStar =
      ∑ p, bregmanDivergence (mirrorConj (Ω p) ε (ϑ p)) (z p) (zStar p) := by
  have hreg := isMirrorRegularizerOn_productRegularizer hϑ hρ
  rw [bregmanDivergence_eq_inner_gradient (differentiable_mirrorConj hreg hε zStar) z,
    gradient_mirrorConj hreg hε zStar, ← productMirrorMap_eq_mirrorMap hϑ hρ hε zStar,
    mirrorConj_productRegularizer_eq_sum hϑ hρ hε z,
    mirrorConj_productRegularizer_eq_sum hϑ hρ hε zStar, PiLp.inner_apply]
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [bregmanDivergence_eq_inner_gradient (differentiable_mirrorConj (hϑ p) hε (zStar p)) (z p),
      gradient_mirrorConj (hϑ p) hε (zStar p), productMirrorMap_apply, PiLp.sub_apply]

end Complete

/-- Gradient inversion for `productMirrorMap`. -/
theorem exists_productMirrorMap_eq_of_differentiableAt {ι : Type*} {E : ι → Type*}
    [∀ p, NormedAddCommGroup (E p)] [∀ p, InnerProductSpace ℝ (E p)] [∀ p, CompleteSpace (E p)]
    {Ω : ∀ p, Set (E p)} {ρ ε : ℝ} {ϑ : ∀ p, E p → ℝ}
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hε : 0 < ε)
    {x : PiLp 2 E} (hx : x ∈ piLpStrategySet Ω) (hdiff : ∀ p, DifferentiableAt ℝ (ϑ p) (x p)) :
    ∃ z : PiLp 2 E, x = productMirrorMap Ω ε ϑ z := by
  refine ⟨WithLp.toLp 2 (fun p ↦ ε • gradient (ϑ p) (x p)), ?_⟩; ext p
  rw [productMirrorMap_apply, PiLp.toLp_apply,
    mirrorMap_smul_gradient (hϑ p) hε (mem_piLpStrategySet_iff.mp hx p) (hdiff p)]

section SteepGeometry

variable {ι : Type*} [Finite ι] {E : ι → Type*} [∀ p, NormedAddCommGroup (E p)]
  [∀ p, InnerProductSpace ℝ (E p)] [∀ p, FiniteDimensional ℝ (E p)]
  {Ω : ∀ p, Set (E p)} {ρ ε : ℝ} {ϑ : ∀ p, E p → ℝ}

/-- In finite dimensions, steep regularizers map into `intrinsicInterior ℝ (piLpStrategySet Ω)`. -/
theorem productMirrorMap_mem_intrinsicInterior_of_isSteepRegularizerOn
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hε : 0 < ε)
    (hsteep : ∀ p, IsSteepRegularizerOn (Ω p) (ϑ p)) (z : PiLp 2 E) :
    productMirrorMap Ω ε ϑ z ∈ intrinsicInterior ℝ (piLpStrategySet Ω) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [intrinsicInterior_piLpStrategySet, mem_piLpStrategySet_iff]; intro p
  rw [productMirrorMap_apply, ← range_mirrorMap_eq_intrinsicInterior_of_isSteepRegularizerOn
    (hϑ p) hε (hsteep p)]
  exact mem_range_self (z p)

/-- In finite dimensions, steep regularizers are Fréchet differentiable at `productMirrorMap`. -/
theorem differentiableAt_productRegularizer_mirrorMap_of_isSteepRegularizerOn
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hε : 0 < ε)
    (hsteep : ∀ p, IsSteepRegularizerOn (Ω p) (ϑ p)) (z : PiLp 2 E) (p : ι) :
    DifferentiableAt ℝ (ϑ p) (productMirrorMap Ω ε ϑ z p) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hmem := productMirrorMap_mem_intrinsicInterior_of_isSteepRegularizerOn hϑ hε hsteep z
  rw [intrinsicInterior_piLpStrategySet, mem_piLpStrategySet_iff] at hmem
  exact (hsteep p).1 _ (hmem p)

end SteepGeometry

end ProductMirrorMapFiniteAndComplete

end Papers.arxiv_2011_10682

end
