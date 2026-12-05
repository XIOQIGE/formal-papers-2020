module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannes Vandecasteele, Giovanni Samaey,
   "A micro-macro Markov chain Monte Carlo method for molecular dynamics using reaction coordinate
   proposals I: direct reconstruction", arXiv:2002.09324 (v1), https://arxiv.org/abs/2002.09324.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.MeasureTheory.Function.Coarea.Integral
import TauCeti.MeasureTheory.Function.Coarea.Real

/-!
# Gibbs Measures, Reaction Coordinates, and the Co-Area Formula

This module formalizes Gibbs probability measures and the Federer co-area disintegration for
reaction coordinates on `EuclideanSpace ℝ (Fin d)` from `arXiv:2002.09324v1`:

1. **Gibbs measures**: unnormalized Boltzmann weights `gibbsUnnormDensity`, partition function
   `gibbsPartitionFun`, normalized real density `gibbsDensity`, and probability measure
   `gibbsMeasure`, together with positivity, normalization, and mutual absolute continuity with
   respect to Lebesgue measure.
2. **Reaction coordinates, Gram matrices, and the co-area formula**: image `rcImage`, level sets
   `rcLevelSet`, Gram matrix `rcGramMatrix`, determinant identity
   $\sqrt{\det G(x)} = \|(\mathrm{D}\xi(x))^\dagger\|_{\det}$, normalized Hausdorff surface measure
   `rcSurfaceMeasure`, co-area measure `rcCoareaMeasure`, regular reaction coordinates
   `IsRegularReactionCoord`, concrete submersion witnesses, and Lebesgue/Bochner co-area formulas.

## Main declarations

* `Papers.«arxiv-2002.09324».gibbsUnnormDensity`, `Papers.«arxiv-2002.09324».gibbsPartitionFun`,
  `Papers.«arxiv-2002.09324».gibbsDensity`, `Papers.«arxiv-2002.09324».gibbsMeasure`,
  `Papers.«arxiv-2002.09324».isProbabilityMeasure_gibbsMeasure`,
  `Papers.«arxiv-2002.09324».gibbsMeasure_eq_withDensity`,
  `Papers.«arxiv-2002.09324».integral_gibbsDensity_eq_one`,
  `Papers.«arxiv-2002.09324».gibbsMeasure_pos_iff`.
* `Papers.«arxiv-2002.09324».rcImage`, `Papers.«arxiv-2002.09324».rcLevelSet`,
  `Papers.«arxiv-2002.09324».rcGramMatrix`, `Papers.«arxiv-2002.09324».rcSurfaceMeasure`,
  `Papers.«arxiv-2002.09324».rcCoareaMeasure`,
  `Papers.«arxiv-2002.09324».IsRegularReactionCoord`,
  `Papers.«arxiv-2002.09324».sqrt_det_rcGramMatrix_eq_normDet`,
  `Papers.«arxiv-2002.09324».lintegral_eq_lintegral_rcCoareaMeasure`,
  `Papers.«arxiv-2002.09324».integral_eq_integral_rcCoareaMeasure`.

## Source correspondence

* `main.tex`:
  * `\label{eq:overdamped_langevin}`, `\label{eq:mu}`: `gibbsUnnormDensity`, `gibbsPartitionFun`,
    `gibbsDensity`, `gibbsMeasure`.
  * `\label{eq:rc}`, `\label{eq:coarea}`: `rcImage`, `rcLevelSet`, `rcGramMatrix`,
    `rcSurfaceMeasure`, `rcCoareaMeasure`, `IsRegularReactionCoord`,
    `lintegral_eq_lintegral_rcCoareaMeasure`, `integral_eq_integral_rcCoareaMeasure`.
-/

@[expose] public section

namespace Papers.arxiv_2002_09324

open MeasureTheory Measure Set Filter Module ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Gradient

section GibbsMeasure

variable {d : ℕ}

/-- Unnormalized Gibbs density $x \mapsto \exp(-\beta V(x))$ on $\mathbb{R}^d$ at inverse
temperature $\beta$. -/
noncomputable def gibbsUnnormDensity (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-β * V x))

theorem gibbsUnnormDensity_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    gibbsUnnormDensity β V = fun x ↦ ENNReal.ofReal (Real.exp (-β * V x)) := rfl

@[simp, grind =]
theorem gibbsUnnormDensity_apply (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gibbsUnnormDensity β V x = ENNReal.ofReal (Real.exp (-β * V x)) := rfl

/-- Partition function $Z_V = \int_{\mathbb{R}^d} \exp(-\beta V(x))\,\mathrm{d}x$. -/
noncomputable def gibbsPartitionFun (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, gibbsUnnormDensity β V x

theorem gibbsPartitionFun_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    gibbsPartitionFun β V = ∫⁻ x, gibbsUnnormDensity β V x := rfl

/-- Normalized real-valued Gibbs density $Z_V^{-1} \exp(-\beta V(x))$ on $\mathbb{R}^d$. -/
noncomputable def gibbsDensity (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (gibbsPartitionFun β V).toReal⁻¹ * Real.exp (-β * V x)

theorem gibbsDensity_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    gibbsDensity β V = fun x ↦ (gibbsPartitionFun β V).toReal⁻¹ * Real.exp (-β * V x) := rfl

@[simp, grind =]
theorem gibbsDensity_apply (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gibbsDensity β V x = (gibbsPartitionFun β V).toReal⁻¹ * Real.exp (-β * V x) := rfl

/-- The normalized Gibbs probability measure $\mu(dx) = Z_V^{-1} \exp(-\beta V(x))\,dx$ on
$\mathbb{R}^d$. -/
noncomputable def gibbsMeasure (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.normalizedDensityMeasure volume (gibbsUnnormDensity β V)

theorem gibbsMeasure_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    gibbsMeasure β V =
      ProbabilityTheory.normalizedDensityMeasure volume (gibbsUnnormDensity β V) := rfl

@[simp, grind =]
theorem gibbsMeasure_apply (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) :
    gibbsMeasure β V s = (gibbsPartitionFun β V)⁻¹ * ∫⁻ x in s, gibbsUnnormDensity β V x := by
  rw [gibbsMeasure_def, ProbabilityTheory.normalizedDensityMeasure_apply _ _ hs,
    gibbsPartitionFun_def]

theorem gibbsUnnormDensity_pos (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < gibbsUnnormDensity β V x := by
  rw [gibbsUnnormDensity_apply]
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

theorem gibbsUnnormDensity_ne_zero (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : gibbsUnnormDensity β V x ≠ 0 :=
  (gibbsUnnormDensity_pos β V x).ne'

theorem gibbsUnnormDensity_ne_top (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : gibbsUnnormDensity β V x ≠ ⊤ := by
  rw [gibbsUnnormDensity_apply]
  exact ENNReal.ofReal_ne_top

@[grind =]
theorem gibbsUnnormDensity_toReal (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (gibbsUnnormDensity β V x).toReal = Real.exp (-β * V x) := by
  rw [gibbsUnnormDensity_apply, ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem measurable_gibbsUnnormDensity (β : ℝ) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Measurable V) : Measurable (gibbsUnnormDensity β V) := by
  rw [gibbsUnnormDensity_def]
  fun_prop

theorem measurable_gibbsDensity (β : ℝ) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Measurable V) : Measurable (gibbsDensity β V) := by
  rw [gibbsDensity_def]
  fun_prop

theorem gibbsDensity_nonneg (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ gibbsDensity β V x := by
  rw [gibbsDensity_apply]
  exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (Real.exp_pos _).le

theorem gibbsDensity_pos {β : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hZpos : 0 < gibbsPartitionFun β V) (hZtop : gibbsPartitionFun β V ≠ ⊤)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < gibbsDensity β V x := by
  rw [gibbsDensity_apply]
  exact mul_pos (inv_pos.mpr (ENNReal.toReal_pos hZpos.ne' hZtop)) (Real.exp_pos _)

theorem gibbsPartitionFun_pos (β : ℝ) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Measurable V) : 0 < gibbsPartitionFun β V := by
  rw [pos_iff_ne_zero]
  intro h0
  rw [gibbsPartitionFun_def, lintegral_eq_zero_iff (measurable_gibbsUnnormDensity β hV)] at h0
  have hzero : volume (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
    refine measure_mono_null (fun x _ ↦ ?_) (ae_iff.mp h0)
    exact gibbsUnnormDensity_ne_zero β V x
  exact (isOpen_univ.measure_pos volume univ_nonempty).ne' hzero

theorem isProbabilityMeasure_gibbsMeasure {β : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hZpos : 0 < gibbsPartitionFun β V) (hZtop : gibbsPartitionFun β V ≠ ⊤) :
    IsProbabilityMeasure (gibbsMeasure β V) :=
  ProbabilityTheory.isProbabilityMeasure_normalizedDensityMeasure hZpos hZtop

theorem gibbsMeasure_eq_withDensity {β : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hZpos : 0 < gibbsPartitionFun β V) :
    gibbsMeasure β V = volume.withDensity (fun x ↦ ENNReal.ofReal (gibbsDensity β V x)) := by
  rw [gibbsMeasure_def, ProbabilityTheory.normalizedDensityMeasure_def, ← gibbsPartitionFun_def,
    ← withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr hZpos.ne')]
  congr 1
  funext x
  rcases eq_or_ne (gibbsPartitionFun β V) ⊤ with htop | hfin
  · simp [htop, gibbsDensity_apply]
  · simp only [Pi.smul_apply, smul_eq_mul, gibbsDensity_apply, gibbsUnnormDensity_apply]
    have hZreal : (gibbsPartitionFun β V)⁻¹ = ENNReal.ofReal (gibbsPartitionFun β V).toReal⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hZpos.ne' hfin),
        ENNReal.ofReal_toReal hfin]
    rw [hZreal, ← ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg)]

theorem integral_gibbsDensity_eq_one {β : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Measurable V) (hZtop : gibbsPartitionFun β V ≠ ⊤) :
    ∫ x, gibbsDensity β V x = 1 := by
  have hZpos : 0 < gibbsPartitionFun β V := gibbsPartitionFun_pos β hV
  have hlint : ∫⁻ x, ENNReal.ofReal (gibbsDensity β V x) = 1 := by
    have hZreal : (gibbsPartitionFun β V)⁻¹ = ENNReal.ofReal (gibbsPartitionFun β V).toReal⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hZpos.ne' hZtop),
        ENNReal.ofReal_toReal hZtop]
    simp_rw [gibbsDensity_apply, ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
      ← hZreal, ← gibbsUnnormDensity_apply]
    rw [lintegral_const_mul _ (measurable_gibbsUnnormDensity β hV), ← gibbsPartitionFun_def,
      ENNReal.inv_mul_cancel hZpos.ne' hZtop]
  have hint : Integrable (gibbsDensity β V) volume := by
    refine ⟨(measurable_gibbsDensity β hV).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (fun x ↦ ‖gibbsDensity β V x‖ₑ) =
        fun x ↦ ENNReal.ofReal (gibbsDensity β V x) := by
      funext x
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (gibbsDensity_nonneg β V x)]
    rw [hnorm, hlint]
    exact ENNReal.one_lt_top
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (gibbsDensity_nonneg β V))
    hint.aestronglyMeasurable, hlint, ENNReal.toReal_one]

theorem gibbsMeasure_absolutelyContinuous (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    gibbsMeasure β V ≪ volume := by
  rw [gibbsMeasure_def, ProbabilityTheory.normalizedDensityMeasure_def]
  exact ((withDensity_absolutelyContinuous volume (gibbsUnnormDensity β V)).trans
    (Measure.AbsolutelyContinuous.rfl)).smul_left _

theorem volume_absolutelyContinuous_gibbsMeasure {β : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Measurable V) (hZtop : gibbsPartitionFun β V ≠ ⊤) :
    volume ≪ gibbsMeasure β V := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  rw [gibbsMeasure_def, ProbabilityTheory.normalizedDensityMeasure_def, ← gibbsPartitionFun_def,
    smul_apply, smul_eq_mul, mul_eq_zero] at hs
  rcases hs with hinv | hwd
  · exact absurd (ENNReal.inv_eq_zero.mp hinv) hZtop
  · rw [withDensity_apply_eq_zero (measurable_gibbsUnnormDensity β hV)] at hwd
    have hset : {x | gibbsUnnormDensity β V x ≠ 0} ∩ s = s := by
      ext x
      simp [Real.exp_pos]
    rwa [hset] at hwd

theorem gibbsMeasure_pos_iff {β : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Measurable V) (hZtop : gibbsPartitionFun β V ≠ ⊤) (A : Set (EuclideanSpace ℝ (Fin d))) :
    0 < gibbsMeasure β V A ↔ 0 < volume A := by
  simp_rw [pos_iff_ne_zero, not_iff_not]
  exact ⟨fun h ↦ volume_absolutelyContinuous_gibbsMeasure hV hZtop h,
    fun h ↦ gibbsMeasure_absolutelyContinuous β V h⟩

end GibbsMeasure

section ReactionCoordinates

variable {d n : ℕ}

/-- The image $H = \mathrm{range}(\xi) \subseteq \mathbb{R}^n$ of a reaction coordinate
$\xi : \mathbb{R}^d \to \mathbb{R}^n$. -/
def rcImage (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Set.range ξ

theorem rcImage_def (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    rcImage ξ = Set.range ξ := rfl

@[simp, grind =]
theorem mem_rcImage_iff (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) : z ∈ rcImage ξ ↔ ∃ x, ξ x = z := Iff.rfl

/-- The level set $\Sigma(z) = \xi^{-1}(\{z\}) \subseteq \mathbb{R}^d$ at reaction coordinate
value $z \in \mathbb{R}^n$. -/
def rcLevelSet (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin d)) :=
  ξ ⁻¹' {z}

theorem rcLevelSet_def (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) : rcLevelSet ξ z = ξ ⁻¹' {z} := rfl

@[simp, grind =]
theorem mem_rcLevelSet_iff (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ rcLevelSet ξ z ↔ ξ x = z := Iff.rfl

theorem measurableSet_rcLevelSet {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hξ : Measurable ξ) (z : EuclideanSpace ℝ (Fin n)) : MeasurableSet (rcLevelSet ξ z) :=
  hξ (measurableSet_singleton z)

/-- The Gram matrix $G(x)$ of a reaction coordinate $\xi : \mathbb{R}^d \to \mathbb{R}^n$, with
$(i, j)$-entry $\langle (\mathrm{D}\xi(x))^\dagger e_i, (\mathrm{D}\xi(x))^\dagger e_j \rangle$. -/
noncomputable def rcGramMatrix (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    inner ℝ ((fderiv ℝ ξ x).adjoint (EuclideanSpace.single i 1))
      ((fderiv ℝ ξ x).adjoint (EuclideanSpace.single j 1))

theorem rcGramMatrix_def (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) :
    rcGramMatrix ξ x = Matrix.of fun i j ↦
      inner ℝ ((fderiv ℝ ξ x).adjoint (EuclideanSpace.single i 1))
        ((fderiv ℝ ξ x).adjoint (EuclideanSpace.single j 1)) := rfl

@[simp, grind =]
theorem rcGramMatrix_apply (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    rcGramMatrix ξ x i j =
      inner ℝ ((fderiv ℝ ξ x).adjoint (EuclideanSpace.single i 1))
        ((fderiv ℝ ξ x).adjoint (EuclideanSpace.single j 1)) := rfl

theorem fderiv_adjoint_single_eq_gradient {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin d)} (hd : DifferentiableAt ℝ ξ x) (i : Fin n) :
    (fderiv ℝ ξ x).adjoint (EuclideanSpace.single i 1) = gradient (fun y ↦ ξ y i) x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  have hcomp : HasFDerivAt (fun y ↦ ξ y i)
      ((EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin n))).comp (fderiv ℝ ξ x)) x :=
    (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin n))).hasFDerivAt.comp x
      hd.hasFDerivAt
  rw [ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_single_left,
    RCLike.conj_to_real, one_mul, hcomp.hasGradientAt.gradient,
    InnerProductSpace.toDual_symm_apply]
  simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj]

theorem rcGramMatrix_apply_eq_inner_gradient
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin d)} (hd : DifferentiableAt ℝ ξ x) (i j : Fin n) :
    rcGramMatrix ξ x i j =
      inner ℝ (gradient (fun y ↦ ξ y i) x) (gradient (fun y ↦ ξ y j) x) := by
  rw [rcGramMatrix_apply, fderiv_adjoint_single_eq_gradient hd i,
    fderiv_adjoint_single_eq_gradient hd j]

theorem rcGramMatrix_det_eq_norm_gradient_sq
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 1)) (x : EuclideanSpace ℝ (Fin d)) :
    (rcGramMatrix ξ x).det = ‖gradient (fun y ↦ ξ y 0) x‖ ^ 2 := by
  by_cases hd : DifferentiableAt ℝ ξ x
  · rw [Matrix.det_unique, show (default : Fin 1) = 0 from Subsingleton.elim _ _,
      rcGramMatrix_apply_eq_inner_gradient hd 0 0, real_inner_self_eq_norm_sq]
  · have hnd : ¬ DifferentiableAt ℝ (fun y ↦ ξ y 0) x := by
      intro hd0
      apply hd
      have hξ : ξ = fun y ↦ (ξ y 0) • EuclideanSpace.single (0 : Fin 1) 1 := by
        funext y; ext i; fin_cases i; simp
      rw [hξ]
      exact hd0.smul_const (EuclideanSpace.single (0 : Fin 1) 1)
    rw [rcGramMatrix_def, fderiv_zero_of_not_differentiableAt hd, map_zero,
      gradient_eq_zero_of_not_differentiableAt hnd, norm_zero, zero_pow two_ne_zero]
    simp [Matrix.det_unique]

theorem rcGramMatrix_eq_gram (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) :
    rcGramMatrix ξ x = Matrix.gram ℝ
      (fun i : Fin n ↦ (fderiv ℝ ξ x).adjoint (EuclideanSpace.basisFun (Fin n) ℝ i)) := by
  ext i j
  simp [rcGramMatrix_apply, Matrix.gram_apply, EuclideanSpace.basisFun_apply]

theorem rcGramMatrix_det_eq_normDet_sq (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) :
    (rcGramMatrix ξ x).det = ((fderiv ℝ ξ x).adjoint.normDet) ^ 2 := by
  rw [rcGramMatrix_eq_gram]
  have h := ((fderiv ℝ ξ x).adjoint : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin d)).normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin n) ℝ)
  simpa using h.symm

theorem rcGramMatrix_det_nonneg (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ (rcGramMatrix ξ x).det := by
  rw [rcGramMatrix_det_eq_normDet_sq]
  exact sq_nonneg _

theorem sqrt_det_rcGramMatrix_eq_normDet (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) :
    Real.sqrt (rcGramMatrix ξ x).det = (fderiv ℝ ξ x).adjoint.normDet := by
  rw [rcGramMatrix_det_eq_normDet_sq, Real.sqrt_sq (LinearMap.normDet_nonneg _)]

theorem measurable_sqrt_det_rcGramMatrix
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    Measurable (fun x ↦ Real.sqrt (rcGramMatrix ξ x).det) := by
  simp_rw [sqrt_det_rcGramMatrix_eq_normDet]
  exact ContinuousLinearMap.continuous_normDet.measurable.comp
    (ContinuousLinearMap.adjoint.continuous.measurable.comp (measurable_fderiv ℝ ξ))

/-- Normalized Euclidean Hausdorff surface measure $d\sigma_{\Sigma(z)}$ on the level set
$\Sigma(z) = \xi^{-1}(\{z\})$. -/
noncomputable def rcSurfaceMeasure (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (μHE[d - n]).restrict (rcLevelSet ξ z)

theorem rcSurfaceMeasure_def (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    rcSurfaceMeasure ξ z = (μHE[d - n]).restrict (rcLevelSet ξ z) := rfl

@[simp, grind =]
theorem rcSurfaceMeasure_apply (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) :
    rcSurfaceMeasure ξ z s = μHE[d - n] (s ∩ rcLevelSet ξ z) := by
  rw [rcSurfaceMeasure_def, Measure.restrict_apply hs]

/-- Co-area fiber measure $\delta_{\xi(x) - z}(dx) = (\det G(x))^{-1/2}\,d\sigma_{\Sigma(z)}(x)$
on $\Sigma(z)$. -/
noncomputable def rcCoareaMeasure (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (rcSurfaceMeasure ξ z).withDensity
    (fun x ↦ ENNReal.ofReal ((Real.sqrt (rcGramMatrix ξ x).det)⁻¹))

theorem rcCoareaMeasure_def (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    rcCoareaMeasure ξ z = (rcSurfaceMeasure ξ z).withDensity
      (fun x ↦ ENNReal.ofReal ((Real.sqrt (rcGramMatrix ξ x).det)⁻¹)) := rfl

@[simp, grind =]
theorem rcCoareaMeasure_apply (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) :
    rcCoareaMeasure ξ z s =
      ∫⁻ x in s, ENNReal.ofReal ((Real.sqrt (rcGramMatrix ξ x).det)⁻¹)
        ∂(rcSurfaceMeasure ξ z) := by
  rw [rcCoareaMeasure_def, withDensity_apply _ hs]

theorem lintegral_rcCoareaMeasure (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(rcCoareaMeasure ξ z) =
      ∫⁻ x in rcLevelSet ξ z,
        ENNReal.ofReal ((Real.sqrt (rcGramMatrix ξ x).det)⁻¹) * f x ∂μHE[d - n] := by
  have hw : Measurable (fun x ↦ ENNReal.ofReal ((Real.sqrt (rcGramMatrix ξ x).det)⁻¹)) :=
    ENNReal.measurable_ofReal.comp (measurable_sqrt_det_rcGramMatrix ξ).inv
  rw [rcCoareaMeasure_def, lintegral_withDensity_eq_lintegral_mul _ hw hf, rcSurfaceMeasure_def]
  simp only [Pi.mul_apply]

theorem rcCoareaMeasure_eq_zero_of_notMem_rcImage
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∉ rcImage ξ) : rcCoareaMeasure ξ z = 0 := by
  have hlevel : rcLevelSet ξ z = ∅ := by
    ext x
    simp only [mem_rcLevelSet_iff, mem_empty_iff_false, iff_false]
    exact fun hx ↦ hz ⟨x, hx⟩
  rw [rcCoareaMeasure_def, rcSurfaceMeasure_def, hlevel, Measure.restrict_empty]
  ext s hs
  simp

theorem rcCoareaMeasure_compl_rcLevelSet
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : Measurable ξ)
    (z : EuclideanSpace ℝ (Fin n)) : rcCoareaMeasure ξ z (rcLevelSet ξ z)ᶜ = 0 := by
  rw [rcCoareaMeasure_def]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [rcSurfaceMeasure_def, Measure.restrict_apply (measurableSet_rcLevelSet hξ z).compl,
    compl_inter_self, measure_empty]

theorem ae_rcCoareaMeasure_eq {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hξ : Measurable ξ) (z : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ x ∂(rcCoareaMeasure ξ z), ξ x = z := by
  rw [ae_iff]
  exact rcCoareaMeasure_compl_rcLevelSet hξ z

/-- A reaction coordinate $\xi : \mathbb{R}^d \to \mathbb{R}^n$ is *regular* if it is measurable
and is differentiable with surjective Fréchet derivative on a measurable set of full Lebesgue
measure. -/
def IsRegularReactionCoord (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) : Prop :=
  Measurable ξ ∧ ∃ U : Set (EuclideanSpace ℝ (Fin d)),
    MeasurableSet U ∧ volume Uᶜ = 0 ∧
    ∀ x ∈ U, DifferentiableAt ℝ ξ x ∧ Function.Surjective (fderiv ℝ ξ x)

theorem isRegularReactionCoord_def (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    IsRegularReactionCoord ξ ↔ Measurable ξ ∧ ∃ U : Set (EuclideanSpace ℝ (Fin d)),
      MeasurableSet U ∧ volume Uᶜ = 0 ∧
      ∀ x ∈ U, DifferentiableAt ℝ ξ x ∧ Function.Surjective (fderiv ℝ ξ x) := Iff.rfl

@[simp, grind =]
theorem isRegularReactionCoord_iff (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    IsRegularReactionCoord ξ ↔ Measurable ξ ∧ ∃ U : Set (EuclideanSpace ℝ (Fin d)),
      MeasurableSet U ∧ volume Uᶜ = 0 ∧
      ∀ x ∈ U, DifferentiableAt ℝ ξ x ∧ Function.Surjective (fderiv ℝ ξ x) := Iff.rfl

theorem IsRegularReactionCoord.of_differentiable_surjective
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hd : ∀ x, DifferentiableAt ℝ ξ x) (hsurj : ∀ x, Function.Surjective (fderiv ℝ ξ x)) :
    IsRegularReactionCoord ξ := by
  have hcont : Continuous ξ := continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt
  refine ⟨hcont.measurable, Set.univ, MeasurableSet.univ, by simp, fun x _ ↦ ⟨hd x, hsurj x⟩⟩

theorem isRegularReactionCoord_proj (hnd : n ≤ d) :
    IsRegularReactionCoord (fun x : EuclideanSpace ℝ (Fin d) ↦
      WithLp.toLp 2 fun i : Fin n ↦ x (Fin.castLE hnd i)) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin n ↦ x (Fin.castLE hnd i)
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp
      cont := by fun_prop }
  refine IsRegularReactionCoord.of_differentiable_surjective
    (fun _ ↦ L.differentiableAt) fun _ z ↦ ?_
  change ∃ a, (fderiv ℝ L _) a = z
  rw [L.hasFDerivAt.fderiv]
  refine ⟨WithLp.toLp 2 fun j : Fin d ↦ if hj : (j : ℕ) < n then z ⟨j, hj⟩ else 0, ?_⟩
  ext i
  simp [L]

private theorem volume_hyperplane_eq_zero (i : Fin d) (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | x i = c} = 0 := by
  let p : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := LinearMap.ker (EuclideanSpace.projₗ i)
  have hp_proper : p ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈ p := htop ▸ Submodule.mem_top
    simp [p, LinearMap.mem_ker] at hmem
  have hp_null : volume (p : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
    Measure.addHaar_submodule volume p hp_proper
  have hpre : {x : EuclideanSpace ℝ (Fin d) | x i = c} =
      (fun x ↦ x + (-EuclideanSpace.single i c)) ⁻¹' (p : Set (EuclideanSpace ℝ (Fin d))) := by
    ext x
    change x i = c ↔ (x - EuclideanSpace.single i c) i = 0
    simp [sub_eq_zero]
  rw [hpre, measure_preimage_add_right]
  exact hp_null

theorem isRegularReactionCoord_sin :
    IsRegularReactionCoord (fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 fun _ : Fin 1 ↦ Real.sin (x 0)) := by
  let ξ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ Real.sin (x 0)
  have hmeas : Measurable ξ :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
      Real.continuous_sin.comp (EuclideanSpace.proj 0).continuous)).measurable
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | Real.cos (x 0) ≠ 0}
  have hU_meas : MeasurableSet U :=
    (isClosed_singleton.preimage (Real.continuous_cos.comp
      (EuclideanSpace.proj 0).continuous)).isOpen_compl.measurableSet
  have hU_compl : volume Uᶜ = 0 := by
    have hsub : Uᶜ = ⋃ k : ℤ, {x : EuclideanSpace ℝ (Fin 2) | x 0 = (2 * k + 1) * Real.pi / 2} := by
      ext x
      simp only [U, mem_compl_iff, mem_ofPred_eq, not_not, mem_iUnion]
      exact Real.cos_eq_zero_iff
    rw [hsub, measure_iUnion_null_iff]
    intro k
    exact volume_hyperplane_eq_zero 0 _
  refine ⟨hmeas, U, hU_meas, hU_compl, fun x hx ↦ ?_⟩
  have hsin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (y 0))
      ((Real.cos (x 0)) • (EuclideanSpace.proj 0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))) x :=
    (EuclideanSpace.proj 0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt.sin
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        (Real.cos (x 0)) • (EuclideanSpace.proj 0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))))
  have hD : HasFDerivAt ξ D x := by
    change HasFDerivAt
      ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv ∘
        fun (y : EuclideanSpace ℝ (Fin 2)) (_ : Fin 1) ↦ Real.sin (y 0)) D x
    exact (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp x
      (hasFDerivAt_pi.mpr fun _ ↦ hsin)
  refine ⟨hD.differentiableAt, ?_⟩
  rw [hD.fderiv]
  intro z
  refine ⟨EuclideanSpace.single 0 ((Real.cos (x 0))⁻¹ * z 0), ?_⟩
  ext i
  fin_cases i
  have hcos : Real.cos (x 0) ≠ 0 := hx
  change Real.cos (x 0) * ((EuclideanSpace.single (0 : Fin 2) ((Real.cos (x 0))⁻¹ * z 0)) 0) =
    z 0
  simp [mul_inv_cancel_left₀ hcos]

private def regularLocus (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | 0 < (fderiv ℝ ξ x).adjoint.normDet}

private theorem measurableSet_regularLocus
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    MeasurableSet (regularLocus ξ) := by
  have hm : Measurable fun x ↦ (fderiv ℝ ξ x).adjoint.normDet :=
    ContinuousLinearMap.continuous_normDet.measurable.comp
      (ContinuousLinearMap.adjoint.continuous.measurable.comp (measurable_fderiv ℝ ξ))
  exact measurableSet_Ioi.preimage hm

private theorem regularLocus_properties
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hξ : IsRegularReactionCoord ξ) :
    volume (regularLocus ξ)ᶜ = 0 ∧
      (∀ x ∈ regularLocus ξ, DifferentiableAt ℝ ξ x ∧ Function.Surjective (fderiv ℝ ξ x)) ∧
      (∀ x ∉ regularLocus ξ, (fderiv ℝ ξ x).adjoint.normDet = 0) := by
  rcases hξ with ⟨_, U, _, hUc, hU⟩
  have hsub : U ⊆ regularLocus ξ := fun x hx ↦
    LinearMap.normDet_adjoint_pos_iff.mpr (hU x hx).2
  refine ⟨measure_mono_null (compl_subset_compl.mpr hsub) hUc, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hsurj : Function.Surjective (fderiv ℝ ξ x) := LinearMap.normDet_adjoint_pos_iff.mp hx
    refine ⟨?_, hsurj⟩
    rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin n)) with _ | _
    · have hconst : ξ = fun _ ↦ 0 := funext fun y ↦ Subsingleton.elim _ _
      rw [hconst]
      exact differentiableAt_const 0
    · apply TauCeti.differentiableAt_of_fderiv_ne_zero
      intro h0
      have hsurj0 : Function.Surjective (0 : EuclideanSpace ℝ (Fin d) →L[ℝ]
          EuclideanSpace ℝ (Fin n)) := h0 ▸ hsurj
      rcases exists_ne (0 : EuclideanSpace ℝ (Fin n)) with ⟨w, hw⟩
      obtain ⟨_, hv⟩ := hsurj0 w
      exact hw (by simpa using hv.symm)
  · exact le_antisymm (not_lt.mp hx) (LinearMap.normDet_nonneg _)

private theorem setLIntegral_regularLocus_fiber_eq_rcCoareaMeasure
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f)
    (z : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ x in regularLocus ξ ∩ rcLevelSet ξ z,
        ENNReal.ofReal ((Real.sqrt (rcGramMatrix ξ x).det)⁻¹) * f x ∂μHE[d - n] =
      ∫⁻ x, f x ∂(rcCoareaMeasure ξ z) := by
  let R := regularLocus ξ
  have hR := measurableSet_regularLocus ξ
  obtain ⟨_, _, hR_zero⟩ := regularLocus_properties hξ
  let w : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal ((Real.sqrt (rcGramMatrix ξ x).det)⁻¹) * f x
  rw [lintegral_rcCoareaMeasure ξ z hf]
  have hsplit : rcLevelSet ξ z = (R ∩ rcLevelSet ξ z) ∪ (Rᶜ ∩ rcLevelSet ξ z) := by
    ext x; by_cases hx : x ∈ R <;> simp [hx]
  have hdisj : Disjoint (R ∩ rcLevelSet ξ z) (Rᶜ ∩ rcLevelSet ξ z) :=
    disjoint_left.mpr fun x h1 h2 ↦ h2.1 h1.1
  have hm2 : MeasurableSet (Rᶜ ∩ rcLevelSet ξ z) := hR.compl.inter (measurableSet_rcLevelSet hξ.1 z)
  conv_rhs => rw [hsplit, lintegral_union hm2 hdisj]
  have hcompl_zero : ∫⁻ x in Rᶜ ∩ rcLevelSet ξ z, w x ∂μHE[d - n] = 0 := by
    refine (setLIntegral_congr_fun hm2 fun x hx ↦ ?_).trans lintegral_zero
    simp [w, sqrt_det_rcGramMatrix_eq_normDet, hR_zero x hx.1]
  rw [hcompl_zero, add_zero]

theorem setLIntegral_eq_lintegral_of_eq_zero_notMem {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} {g : α → ℝ≥0∞} (hg : ∀ x ∉ s, g x = 0) :
    ∫⁻ x in s, g x ∂μ = ∫⁻ x, g x ∂μ := by
  refine le_antisymm (setLIntegral_le_lintegral s g) ?_
  have hind : s.indicator g = g := by
    funext x
    by_cases hx : x ∈ s
    · exact indicator_of_mem hx g
    · exact (indicator_of_notMem hx g).trans (hg x hx).symm
  calc ∫⁻ x, g x ∂μ
      = ∫⁻ x, s.indicator g x ∂μ := by rw [hind]
    _ ≤ ∫⁻ x in s, g x ∂μ := lintegral_indicator_le g s

theorem setIntegral_eq_integral_of_eq_zero_notMem {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} {g : α → ℝ} (hint : Integrable g μ)
    (hg : ∀ x ∉ s, g x = 0) :
    ∫ x in s, g x ∂μ = ∫ x, g x ∂μ := by
  let gp : α → ℝ := fun x ↦ max (g x) 0
  let gm : α → ℝ := fun x ↦ max (-g x) 0
  have hgp_nn : ∀ x, 0 ≤ gp x := fun x ↦ le_max_right _ _
  have hgm_nn : ∀ x, 0 ≤ gm x := fun x ↦ le_max_right _ _
  have hgp_int : Integrable gp μ := hint.pos_part
  have hgm_int : Integrable gm μ := hint.neg_part
  have hsplit : g = fun x ↦ gp x - gm x := funext fun x ↦ by
    simp [gp, gm, max_zero_sub_max_neg_zero_eq_self]
  have hIp : ∫ x in s, gp x ∂μ = ∫ x, gp x ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hgp_nn)
        hgp_int.restrict.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hgp_nn)
        hgp_int.aestronglyMeasurable,
      setLIntegral_eq_lintegral_of_eq_zero_notMem fun x hx ↦ by simp [gp, hg x hx]]
  have hIm : ∫ x in s, gm x ∂μ = ∫ x, gm x ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hgm_nn)
        hgm_int.restrict.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hgm_nn)
        hgm_int.aestronglyMeasurable,
      setLIntegral_eq_lintegral_of_eq_zero_notMem fun x hx ↦ by simp [gm, hg x hx]]
  rw [hsplit, integral_sub hgp_int.restrict hgm_int.restrict,
    integral_sub hgp_int hgm_int, hIp, hIm]

theorem aemeasurable_lintegral_rcCoareaMeasure
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    AEMeasurable (fun z ↦ ∫⁻ x, f x ∂(rcCoareaMeasure ξ z)) volume := by
  let R := regularLocus ξ
  have hR := measurableSet_regularLocus ξ
  obtain ⟨_, hR_diff, _⟩ := regularLocus_properties hξ
  let w : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal ((Real.sqrt (rcGramMatrix ξ x).det)⁻¹) * f x
  have hw : Measurable w :=
    (ENNReal.measurable_ofReal.comp (measurable_sqrt_det_rcGramMatrix ξ).inv).mul hf
  have hdw : ∀ x ∈ R, HasFDerivWithinAt ξ (fderiv ℝ ξ x) R x := fun x hx ↦
    (hR_diff x hx).1.hasFDerivAt.hasFDerivWithinAt
  have hae := aemeasurable_setLIntegral_fiber_of_hasFDerivWithinAt
    (volume : Measure (EuclideanSpace ℝ (Fin n))) hR.nullMeasurableSet hdw hw
  simp only [finrank_euclideanSpace_fin] at hae
  exact hae.congr (Eventually.of_forall fun z ↦
    setLIntegral_regularLocus_fiber_eq_rcCoareaMeasure hξ hf z)

theorem lintegral_eq_lintegral_rcCoareaMeasure
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ z, ∫⁻ x, f x ∂(rcCoareaMeasure ξ z) := by
  let R := regularLocus ξ
  have hR := measurableSet_regularLocus ξ
  obtain ⟨hRc, hR_ds, _⟩ := regularLocus_properties hξ
  let w : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal ((Real.sqrt (rcGramMatrix ξ x).det)⁻¹) * f x
  have hw : Measurable w :=
    (ENNReal.measurable_ofReal.comp (measurable_sqrt_det_rcGramMatrix ξ).inv).mul hf
  have hcoarea := lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
    hR.nullMeasurableSet (fun x hx ↦ (hR_ds x hx).1) (fun x hx ↦ (hR_ds x hx).2) hw
  simp only [finrank_euclideanSpace_fin] at hcoarea
  have hlhs : ∫⁻ x in R, ENNReal.ofReal (fderiv ℝ ξ x).adjoint.normDet * w x = ∫⁻ x, f x := by
    have hcongr : ∫⁻ x in R, ENNReal.ofReal (fderiv ℝ ξ x).adjoint.normDet * w x =
        ∫⁻ x in R, f x := by
      refine setLIntegral_congr_fun hR fun x hx ↦ ?_
      have hpos : 0 < (fderiv ℝ ξ x).adjoint.normDet := hx
      simp only [w, sqrt_det_rcGramMatrix_eq_normDet]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (LinearMap.normDet_nonneg _),
        mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one, one_mul]
    rw [hcongr]
    have hR_ae : (R : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume] Set.univ := by
      rw [ae_eq_univ]
      exact hRc
    rw [setLIntegral_congr hR_ae, setLIntegral_univ]
  rw [hlhs] at hcoarea
  rw [hcoarea]
  exact lintegral_congr fun z ↦ setLIntegral_regularLocus_fiber_eq_rcCoareaMeasure hξ hf z

theorem lintegral_eq_setLIntegral_rcImage_rcCoareaMeasure
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ z in rcImage ξ, ∫⁻ x, f x ∂(rcCoareaMeasure ξ z) := by
  rw [lintegral_eq_lintegral_rcCoareaMeasure hξ hf]
  symm
  exact setLIntegral_eq_lintegral_of_eq_zero_notMem fun z hz ↦ by
    simp [rcCoareaMeasure_eq_zero_of_notMem_rcImage hz]

theorem setLIntegral_preimage_eq_setLIntegral_rcCoareaMeasure
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in ξ ⁻¹' B, f x = ∫⁻ z in B, ∫⁻ x, f x ∂(rcCoareaMeasure ξ z) := by
  have hpre : MeasurableSet (ξ ⁻¹' B) := hξ.1 hB
  rw [← lintegral_indicator hpre,
    lintegral_eq_lintegral_rcCoareaMeasure hξ (hf.indicator hpre)]
  have hpt : (fun z ↦ ∫⁻ x, (ξ ⁻¹' B).indicator f x ∂(rcCoareaMeasure ξ z)) =
      B.indicator (fun z ↦ ∫⁻ x, f x ∂(rcCoareaMeasure ξ z)) := by
    funext z
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz]
      refine lintegral_congr_ae ((ae_rcCoareaMeasure_eq hξ.1 z).mono fun x hx ↦ ?_)
      rw [indicator_of_mem (by simpa [hx] using hz)]
    · rw [indicator_of_notMem hz]
      refine (lintegral_congr_ae ((ae_rcCoareaMeasure_eq hξ.1 z).mono fun x hx ↦ ?_)).trans
        lintegral_zero
      rw [indicator_of_notMem (by simpa [hx] using hz)]
  rw [hpt, lintegral_indicator hB]

private theorem ae_rcCoareaMeasure_eq_zero_of_volume_eq_zero
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {N : Set (EuclideanSpace ℝ (Fin d))} (hN : volume N = 0) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), rcCoareaMeasure ξ z N = 0 := by
  obtain ⟨N₀, hNsub, hN0meas, hN0⟩ := exists_measurable_superset_of_null hN
  have h1 : (fun z ↦ rcCoareaMeasure ξ z N₀) =
      fun z ↦ ∫⁻ x, N₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂(rcCoareaMeasure ξ z) := by
    funext z
    rw [lintegral_indicator hN0meas, setLIntegral_one]
  have hint0 : ∫⁻ z, rcCoareaMeasure ξ z N₀ = 0 := by
    rw [h1, ← lintegral_eq_lintegral_rcCoareaMeasure hξ (measurable_const.indicator hN0meas),
      lintegral_indicator hN0meas, setLIntegral_one, hN0]
  have hm : AEMeasurable (fun z ↦ rcCoareaMeasure ξ z N₀) volume := by
    rw [h1]
    exact aemeasurable_lintegral_rcCoareaMeasure hξ (measurable_const.indicator hN0meas)
  have hae := (lintegral_eq_zero_iff' hm).mp hint0
  filter_upwards [hae] with z hz
  exact measure_mono_null hNsub hz

private theorem integrable_and_integral_rcCoareaMeasure_nonneg
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_m : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g volume) :
    Integrable (fun z ↦ ∫ x, g x ∂(rcCoareaMeasure ξ z)) volume ∧
      ∫ z, ∫ x, g x ∂(rcCoareaMeasure ξ z) = ∫ x, g x := by
  have hg_lint : ∫⁻ z, ∫⁻ x, ENNReal.ofReal (g x) ∂(rcCoareaMeasure ξ z) ≠ ⊤ := by
    rw [← lintegral_eq_lintegral_rcCoareaMeasure hξ hg_m.ennreal_ofReal]
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hg_int.2)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nn x)]
  have hI_ae := aemeasurable_lintegral_rcCoareaMeasure hξ hg_m.ennreal_ofReal
  have hI_int : Integrable
      (fun z ↦ (∫⁻ x, ENNReal.ofReal (g x) ∂(rcCoareaMeasure ξ z)).toReal) volume :=
    integrable_toReal_of_lintegral_ne_top hI_ae hg_lint
  have hae_fin : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ∫⁻ x, ENNReal.ofReal (g x) ∂(rcCoareaMeasure ξ z) < ⊤ :=
    ae_lt_top' hI_ae hg_lint
  have hae_eq : (fun z ↦ ∫ x, g x ∂(rcCoareaMeasure ξ z)) =ᵐ[volume]
      fun z ↦ (∫⁻ x, ENNReal.ofReal (g x) ∂(rcCoareaMeasure ξ z)).toReal := by
    filter_upwards [hae_fin] with z _
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nn) hg_m.aestronglyMeasurable]
  have hInt : Integrable (fun z ↦ ∫ x, g x ∂(rcCoareaMeasure ξ z)) volume :=
    hI_int.congr hae_eq.symm
  refine ⟨hInt, ?_⟩
  rw [integral_congr_ae hae_eq,
    integral_toReal hI_ae hae_fin,
    ← lintegral_eq_lintegral_rcCoareaMeasure hξ hg_m.ennreal_ofReal,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nn) hg_m.aestronglyMeasurable]

theorem ae_integrable_rcCoareaMeasure_of_integrable
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f volume) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), Integrable f (rcCoareaMeasure ξ z) := by
  let f₀ := hf.aestronglyMeasurable.mk f
  have hf₀_meas : Measurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae_eq : f =ᵐ[volume] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hae_null := ae_rcCoareaMeasure_eq_zero_of_volume_eq_zero hξ (ae_iff.mp hae_eq)
  have hnorm_fin : ∫⁻ z, ∫⁻ x, ‖f₀ x‖ₑ ∂(rcCoareaMeasure ξ z) < ⊤ := by
    rw [← lintegral_eq_lintegral_rcCoareaMeasure hξ hf₀_meas.eNorm]
    exact (hf.congr hae_eq).2
  have hae_fin := ae_lt_top' (aemeasurable_lintegral_rcCoareaMeasure hξ hf₀_meas.eNorm)
    hnorm_fin.ne
  filter_upwards [hae_null, hae_fin] with z hz_null hz_fin
  have hf₀_int : Integrable f₀ (rcCoareaMeasure ξ z) := ⟨hf₀_meas.aestronglyMeasurable, hz_fin⟩
  have hz_ae : f₀ =ᵐ[rcCoareaMeasure ξ z] f := by
    rw [Filter.EventuallyEq, ae_iff]
    convert hz_null using 2
    ext x
    simp [eq_comm]
  exact hf₀_int.congr hz_ae

theorem integrable_integral_rcCoareaMeasure
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f volume) :
    Integrable (fun z ↦ ∫ x, f x ∂(rcCoareaMeasure ξ z)) volume := by
  let f₀ := hf.aestronglyMeasurable.mk f
  have hf₀_meas : Measurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae_eq : f =ᵐ[volume] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hf₀_int : Integrable f₀ volume := hf.congr hae_eq
  have hae_null := ae_rcCoareaMeasure_eq_zero_of_volume_eq_zero hξ (ae_iff.mp hae_eq)
  have hae_int := ae_integrable_rcCoareaMeasure_of_integrable hξ hf₀_int
  have hIp := (integrable_and_integral_rcCoareaMeasure_nonneg hξ
    (hf₀_meas.max measurable_const) (fun _ ↦ le_max_right _ _) hf₀_int.pos_part).1
  have hIm := (integrable_and_integral_rcCoareaMeasure_nonneg hξ
    (hf₀_meas.neg.max measurable_const) (fun _ ↦ le_max_right _ _) hf₀_int.neg_part).1
  refine (hIp.sub hIm).congr ?_
  filter_upwards [hae_null, hae_int] with z hz_null hz_int
  have hz_ae : f =ᵐ[rcCoareaMeasure ξ z] f₀ := ae_iff.mpr hz_null
  have hsub := integral_sub hz_int.pos_part hz_int.neg_part
  have hsplit : (fun x ↦ max (f₀ x) 0 - max (-f₀ x) 0) = f₀ :=
    funext fun x ↦ max_zero_sub_max_neg_zero_eq_self (f₀ x)
  rw [hsplit] at hsub
  change (∫ x, max (f₀ x) 0 ∂(rcCoareaMeasure ξ z)) -
      ∫ x, max (-f₀ x) 0 ∂(rcCoareaMeasure ξ z) =
    ∫ x, f x ∂(rcCoareaMeasure ξ z)
  rw [← hsub, integral_congr_ae hz_ae]

theorem integral_eq_integral_rcCoareaMeasure
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f volume) :
    ∫ x, f x = ∫ z, ∫ x, f x ∂(rcCoareaMeasure ξ z) := by
  let f₀ := hf.aestronglyMeasurable.mk f
  have hf₀_meas : Measurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae_eq : f =ᵐ[volume] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hf₀_int : Integrable f₀ volume := hf.congr hae_eq
  have hae_null := ae_rcCoareaMeasure_eq_zero_of_volume_eq_zero hξ (ae_iff.mp hae_eq)
  have hae_int := ae_integrable_rcCoareaMeasure_of_integrable hξ hf₀_int
  obtain ⟨hIp, houter_p⟩ := integrable_and_integral_rcCoareaMeasure_nonneg hξ
    (hf₀_meas.max measurable_const) (fun _ ↦ le_max_right _ _) hf₀_int.pos_part
  obtain ⟨hIm, houter_m⟩ := integrable_and_integral_rcCoareaMeasure_nonneg hξ
    (hf₀_meas.neg.max measurable_const) (fun _ ↦ le_max_right _ _) hf₀_int.neg_part
  have hsplit : (fun x ↦ max (f₀ x) 0 - max (-f₀ x) 0) = f₀ :=
    funext fun x ↦ max_zero_sub_max_neg_zero_eq_self (f₀ x)
  have hrhs_eq : (fun z ↦ ∫ x, f x ∂(rcCoareaMeasure ξ z)) =ᵐ[volume]
      fun z ↦ (∫ x, max (f₀ x) 0 ∂(rcCoareaMeasure ξ z)) -
        ∫ x, max (-f₀ x) 0 ∂(rcCoareaMeasure ξ z) := by
    filter_upwards [hae_null, hae_int] with z hz_null hz_int
    have hsub := integral_sub hz_int.pos_part hz_int.neg_part
    rw [hsplit] at hsub
    rw [integral_congr_ae (ae_iff.mpr hz_null), ← hsub]
  have houter_m' : (∫ z, ∫ x, max (-f₀ x) 0 ∂(rcCoareaMeasure ξ z)) =
      ∫ x, max (-f₀ x) 0 := houter_m
  have hsub_full := integral_sub hf₀_int.pos_part hf₀_int.neg_part
  rw [hsplit] at hsub_full
  have hIm' : Integrable (fun z ↦ ∫ x, max (-f₀ x) 0 ∂(rcCoareaMeasure ξ z)) volume := hIm
  rw [integral_congr_ae hae_eq, integral_congr_ae hrhs_eq, integral_sub hIp hIm', houter_p,
    houter_m', ← hsub_full]

theorem integral_eq_setIntegral_rcImage_rcCoareaMeasure
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f volume) :
    ∫ x, f x = ∫ z in rcImage ξ, ∫ x, f x ∂(rcCoareaMeasure ξ z) := by
  rw [integral_eq_integral_rcCoareaMeasure hξ hf]
  symm
  exact setIntegral_eq_integral_of_eq_zero_notMem (integrable_integral_rcCoareaMeasure hξ hf)
    fun z hz ↦ by simp [rcCoareaMeasure_eq_zero_of_notMem_rcImage hz]

end ReactionCoordinates

end Papers.arxiv_2002_09324
