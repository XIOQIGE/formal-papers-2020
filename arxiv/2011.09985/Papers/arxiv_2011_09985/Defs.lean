module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peng Chen and Omar Ghattas, "Taylor approximation for chance constrained optimization problems
governed by partial differential equations with high-dimensional random parameters",
arXiv:2011.09985 (v1), https://arxiv.org/abs/2011.09985v1. Original paper copyright (c) 2020 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.ChanceConstrained.Basic
public import PaperLib.Probability.Distributions.HilbertGaussian
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Foundations for Taylor Approximation of PDE-Constrained Chance Optimization

Core mathematical definitions and foundational theorems for chance-constrained optimization
governed by PDEs with high-dimensional random parameters, following Chen and Ghattas
(`arXiv:2011.09985v1`):

1. **Duality and mixed Fréchet derivative adjointness**: partial Fréchet derivatives
   `partialFst`, `partialSnd`, mixed second Fréchet derivatives `mixedFstSnd`, `mixedSndFst`,
   and symmetry/adjointness `mixedFstSnd_eq_mixedSndFst` for `C²` maps on products of real
   Banach spaces.
2. **Abstract PDE weak form, objective, and chance constraint**: strong PDE residual
   `R : U → M → Z → StrongDual ℝ V`, weak residual `weakResidual`, reduced map `reducedMap`,
   cost functional `costFunctional`, exceedance indicator `nonnegIndicator`, exceedance
   probability `exceedanceProb`, feasible set `chanceFeasibleSet`, minimizer predicate
   `IsChanceOptMinimizer`, and exact bridge to `ChanceConstrained.IsMeasureJCCFeasible`.
3. **Sample Average Approximation (SAA)**: sample mean `saaMean`, sample chance probability
   `saaChance`, unbiasedness under finite product probability measures, and the exact
   `O(n⁻¹)` variance identity `variance_saaMean_pi`.
4. **Fréchet Taylor expansion and Gaussian expectations**: general `K`-th order Fréchet Taylor
   polynomial `taylorPoly` on real Banach spaces, explicit expansions for `K = 0, 1, 2, 3`,
   exact Gaussian expectations on second-countable complete real Hilbert spaces under
   `ProbabilityTheory.hilbertGaussian mBar C` (including trace formulas and vanishing of the
   centered cubic moment by Gaussian reflection symmetry), and SAA-Taylor chance approximation
   `saaTaylorChance`.
5. **Low-rank generalized eigenpair approximation**: generalized eigenpair predicate
   `IsGenEigenpair`, `C⁻¹`-orthonormality `IsCInvOrthonormal`, low-rank quadratic Taylor
   approximation `taylorLowRankQuad`, Hilbert-space equivalence between generalized eigenpairs
   of `(H, C⁻¹)` and eigenpairs of `C^{1/2} H C^{1/2}`, and orthogonality of generalized
   eigenvectors with distinct eigenvalues.

## Main declarations

- `Papers.arxiv_2011_09985.partialFst`, `Papers.arxiv_2011_09985.partialSnd`,
  `Papers.arxiv_2011_09985.mixedFstSnd`, `Papers.arxiv_2011_09985.mixedSndFst`,
  `Papers.arxiv_2011_09985.mixedFstSnd_eq_mixedSndFst`.
- `Papers.arxiv_2011_09985.weakResidual`, `Papers.arxiv_2011_09985.weakResidual_linear_snd`,
  `Papers.arxiv_2011_09985.strong_eq_zero_iff_weakResidual_eq_zero`,
  `Papers.arxiv_2011_09985.reducedMap`, `Papers.arxiv_2011_09985.costFunctional`,
  `Papers.arxiv_2011_09985.nonnegIndicator`, `Papers.arxiv_2011_09985.exceedanceProb`,
  `Papers.arxiv_2011_09985.exceedanceProb_eq_measureReal`,
  `Papers.arxiv_2011_09985.chanceFeasibleSet`, `Papers.arxiv_2011_09985.IsChanceOptMinimizer`,
  `Papers.arxiv_2011_09985.IsPDEChanceOptMinimizer`,
  `Papers.arxiv_2011_09985.mem_chanceFeasibleSet_iff_isMeasureJCCFeasible`.
- `Papers.arxiv_2011_09985.saaMean`, `Papers.arxiv_2011_09985.saaChance`,
  `Papers.arxiv_2011_09985.integral_saaMean_pi`,
  `Papers.arxiv_2011_09985.integral_saaChance_pi`,
  `Papers.arxiv_2011_09985.variance_saaMean_pi`.
- `Papers.arxiv_2011_09985.taylorPoly`, `Papers.arxiv_2011_09985.taylorPoly_zero`,
  `Papers.arxiv_2011_09985.taylorPoly_one`, `Papers.arxiv_2011_09985.taylorPoly_two`,
  `Papers.arxiv_2011_09985.taylorPoly_three`,
  `Papers.arxiv_2011_09985.integral_taylorPoly_zero_hilbertGaussian`,
  `Papers.arxiv_2011_09985.integral_taylorPoly_one_hilbertGaussian`,
  `Papers.arxiv_2011_09985.integral_taylorPoly_two_hilbertGaussian`,
  `Papers.arxiv_2011_09985.integral_taylorPoly_two_hilbertGaussian_sqrt`,
  `Papers.arxiv_2011_09985.hilbertGaussian_map_reflect`,
  `Papers.arxiv_2011_09985.integral_taylorPoly_three_hilbertGaussian`,
  `Papers.arxiv_2011_09985.integral_taylorPoly_three_hilbertGaussian_sqrt`,
  `Papers.arxiv_2011_09985.operatorTrace_eq_tsum_eigenvalues_of_hilbertBasis`,
  `Papers.arxiv_2011_09985.saaTaylorChance`.
- `Papers.arxiv_2011_09985.IsGenEigenpair`, `Papers.arxiv_2011_09985.IsCInvOrthonormal`,
  `Papers.arxiv_2011_09985.taylorLowRankQuad`,
  `Papers.arxiv_2011_09985.isGenEigenpair_iff_preconditioned`,
  `Papers.arxiv_2011_09985.isCInvOrthonormal_iff_preconditioned_orthonormal`,
  `Papers.arxiv_2011_09985.cInv_ortho_of_isGenEigenpair_ne`.

## Source correspondence

Anchored to `arXiv:2011.09985v1` (`article.tex`) under standard Lean axioms:
- Notations: `partialFst`, `partialSnd`, `mixedFstSnd`,
  `mixedSndFst`, `mixedFstSnd_eq_mixedSndFst`.
- Section 2: `weakResidual`, `strong_eq_zero_iff_weakResidual_eq_zero`,
  `reducedMap`, `costFunctional`, `nonnegIndicator`, `exceedanceProb`,
  `exceedanceProb_eq_measureReal`, `chanceFeasibleSet`, `IsChanceOptMinimizer`,
  `IsPDEChanceOptMinimizer`, `mem_chanceFeasibleSet_iff_isMeasureJCCFeasible`.
- Section 3.1: `saaMean`, `saaChance`,
  `integral_saaMean_pi`, `integral_saaChance_pi`, `variance_saaMean_pi`.
- Section 3.2:
  `taylorPoly`, `taylorPoly_zero`, `taylorPoly_one`, `taylorPoly_two`, `taylorPoly_three`,
  `integral_taylorPoly_zero_hilbertGaussian`, `integral_taylorPoly_one_hilbertGaussian`,
  `integral_taylorPoly_two_hilbertGaussian`, `integral_taylorPoly_two_hilbertGaussian_sqrt`,
  `hilbertGaussian_map_reflect`, `integral_taylorPoly_three_hilbertGaussian`,
  `integral_taylorPoly_three_hilbertGaussian_sqrt`, `saaTaylorChance`.
- Section 3.3: `operatorTrace_eq_tsum_eigenvalues_of_hilbertBasis`,
  `IsGenEigenpair`, `IsCInvOrthonormal`, `taylorLowRankQuad`,
  `isGenEigenpair_iff_preconditioned`, `isCInvOrthonormal_iff_preconditioned_orthonormal`,
  `cInv_ortho_of_isGenEigenpair_ne`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set InnerProductSpace ContinuousLinearMap
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2011_09985

/-! ### 1. Duality and mixed Fréchet derivative adjointness -/

section PartialFst

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Partial Fréchet derivative of `f : X × Y → ℝ` with respect to its first variable at `(x, y)`. -/
noncomputable def partialFst (f : X × Y → ℝ) (x : X) (y : Y) : StrongDual ℝ X :=
  fderiv ℝ (fun x' ↦ f (x', y)) x

theorem partialFst_def (f : X × Y → ℝ) (x : X) (y : Y) :
    partialFst f x y = fderiv ℝ (fun x' ↦ f (x', y)) x := by rfl

@[simp, grind =]
theorem partialFst_apply (f : X × Y → ℝ) (x : X) (y : Y) (xTilde : X) :
    partialFst f x y xTilde = fderiv ℝ (fun x' ↦ f (x', y)) x xTilde := by rfl

end PartialFst

section PartialSnd

variable {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Partial Fréchet derivative of `f : X × Y → ℝ` with respect to its second variable at
`(x, y)`. -/
noncomputable def partialSnd (f : X × Y → ℝ) (x : X) (y : Y) : StrongDual ℝ Y :=
  fderiv ℝ (fun y' ↦ f (x, y')) y

theorem partialSnd_def (f : X × Y → ℝ) (x : X) (y : Y) :
    partialSnd f x y = fderiv ℝ (fun y' ↦ f (x, y')) y := by rfl

@[simp, grind =]
theorem partialSnd_apply (f : X × Y → ℝ) (x : X) (y : Y) (yHat : Y) :
    partialSnd f x y yHat = fderiv ℝ (fun y' ↦ f (x, y')) y yHat := by rfl

end PartialSnd

section MixedFrechet

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Mixed second Fréchet derivative `∂_{xy} f (x, y) : Y →L[ℝ] X'`, obtained by differentiating
`y' ↦ partialFst f x y'` at `y`. -/
noncomputable def mixedFstSnd (f : X × Y → ℝ) (x : X) (y : Y) : Y →L[ℝ] StrongDual ℝ X :=
  fderiv ℝ (fun y' ↦ partialFst f x y') y

theorem mixedFstSnd_def (f : X × Y → ℝ) (x : X) (y : Y) :
    mixedFstSnd f x y = fderiv ℝ (fun y' ↦ partialFst f x y') y := by rfl

@[simp, grind =]
theorem mixedFstSnd_apply (f : X × Y → ℝ) (x : X) (y : Y) (yHat : Y) :
    mixedFstSnd f x y yHat = fderiv ℝ (fun y' ↦ partialFst f x y') y yHat := by rfl

/-- Mixed second Fréchet derivative `∂_{yx} f (x, y) : X →L[ℝ] Y'`, obtained by differentiating
`x' ↦ partialSnd f x' y` at `x`. -/
noncomputable def mixedSndFst (f : X × Y → ℝ) (x : X) (y : Y) : X →L[ℝ] StrongDual ℝ Y :=
  fderiv ℝ (fun x' ↦ partialSnd f x' y) x

theorem mixedSndFst_def (f : X × Y → ℝ) (x : X) (y : Y) :
    mixedSndFst f x y = fderiv ℝ (fun x' ↦ partialSnd f x' y) x := by rfl

@[simp, grind =]
theorem mixedSndFst_apply (f : X × Y → ℝ) (x : X) (y : Y) (xTilde : X) :
    mixedSndFst f x y xTilde = fderiv ℝ (fun x' ↦ partialSnd f x' y) x xTilde := by rfl

/-- Evaluation of `mixedFstSnd f x y yHat xTilde` as the total second Fréchet derivative
`fderiv ℝ (fderiv ℝ f) (x, y) (0, yHat) (xTilde, 0)` for `C²` maps. -/
theorem mixedFstSnd_eq_fderiv_fderiv {f : X × Y → ℝ} {x : X} {y : Y}
    (hf : ContDiffAt ℝ 2 f (x, y)) (yHat : Y) (xTilde : X) :
    mixedFstSnd f x y yHat xTilde =
      fderiv ℝ (fderiv ℝ f) (x, y) (0, yHat) (xTilde, 0) := by
  have hev : (fun y' : Y ↦ partialFst f x y') =ᶠ[𝓝 y]
      fun y' : Y ↦ (fderiv ℝ f (x, y')).comp (ContinuousLinearMap.inl ℝ X Y) := by
    have hdiff : ∀ᶠ p : X × Y in 𝓝 (x, y), DifferentiableAt ℝ f p :=
      ((hf.of_le (by norm_num)).eventually (by norm_num)).mono fun _ hp ↦
        hp.differentiableAt one_ne_zero
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hdiff] with y' hy'
    exact TauCeti.fderiv_slice_left hy'
  have hcomp : HasFDerivAt
      (fun y' : Y ↦ (fderiv ℝ f (x, y')).comp (ContinuousLinearMap.inl ℝ X Y))
      (((ContinuousLinearMap.compL ℝ X (X × Y) ℝ).flip (ContinuousLinearMap.inl ℝ X Y)).comp
        ((fderiv ℝ (fderiv ℝ f) (x, y)).comp (ContinuousLinearMap.inr ℝ X Y))) y := by
    have h1 : HasFDerivAt (fun y' : Y ↦ fderiv ℝ f (x, y'))
        ((fderiv ℝ (fderiv ℝ f) (x, y)).comp (ContinuousLinearMap.inr ℝ X Y)) y :=
      (hf.hasFDerivAt_fderiv le_rfl).comp y (hasFDerivAt_prodMk_right x y)
    exact (((ContinuousLinearMap.compL ℝ X (X × Y) ℝ).flip
      (ContinuousLinearMap.inl ℝ X Y)).hasFDerivAt).comp y h1
  rw [mixedFstSnd_def, hev.fderiv_eq, hcomp.fderiv]
  simp

/-- Evaluation of `mixedSndFst f x y xTilde yHat` as the total second Fréchet derivative
`fderiv ℝ (fderiv ℝ f) (x, y) (xTilde, 0) (0, yHat)` for `C²` maps. -/
theorem mixedSndFst_eq_fderiv_fderiv {f : X × Y → ℝ} {x : X} {y : Y}
    (hf : ContDiffAt ℝ 2 f (x, y)) (xTilde : X) (yHat : Y) :
    mixedSndFst f x y xTilde yHat =
      fderiv ℝ (fderiv ℝ f) (x, y) (xTilde, 0) (0, yHat) := by
  have hev : (fun x' : X ↦ partialSnd f x' y) =ᶠ[𝓝 x]
      fun x' : X ↦ (fderiv ℝ f (x', y)).comp (ContinuousLinearMap.inr ℝ X Y) := by
    have hdiff : ∀ᶠ p : X × Y in 𝓝 (x, y), DifferentiableAt ℝ f p :=
      ((hf.of_le (by norm_num)).eventually (by norm_num)).mono fun _ hp ↦
        hp.differentiableAt one_ne_zero
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hdiff] with x' hx'
    exact TauCeti.fderiv_slice_right hx'
  have hcomp : HasFDerivAt
      (fun x' : X ↦ (fderiv ℝ f (x', y)).comp (ContinuousLinearMap.inr ℝ X Y))
      (((ContinuousLinearMap.compL ℝ Y (X × Y) ℝ).flip (ContinuousLinearMap.inr ℝ X Y)).comp
        ((fderiv ℝ (fderiv ℝ f) (x, y)).comp (ContinuousLinearMap.inl ℝ X Y))) x := by
    have h1 : HasFDerivAt (fun x' : X ↦ fderiv ℝ f (x', y))
        ((fderiv ℝ (fderiv ℝ f) (x, y)).comp (ContinuousLinearMap.inl ℝ X Y)) x :=
      (hf.hasFDerivAt_fderiv le_rfl).comp x (hasFDerivAt_prodMk_left x y)
    exact (((ContinuousLinearMap.compL ℝ Y (X × Y) ℝ).flip
      (ContinuousLinearMap.inr ℝ X Y)).hasFDerivAt).comp x h1
  rw [mixedSndFst_def, hev.fderiv_eq, hcomp.fderiv]
  simp

/-- **Adjointness (Schwarz symmetry) of mixed Fréchet derivatives.** For a map `f : X × Y → ℝ`
that is `C²` at `(x, y)`, `mixedFstSnd f x y yHat xTilde = mixedSndFst f x y xTilde yHat` for all
`xTilde : X` and `yHat : Y`. -/
theorem mixedFstSnd_eq_mixedSndFst {f : X × Y → ℝ} {x : X} {y : Y}
    (hf : ContDiffAt ℝ 2 f (x, y)) (yHat : Y) (xTilde : X) :
    mixedFstSnd f x y yHat xTilde = mixedSndFst f x y xTilde yHat := by
  rw [mixedFstSnd_eq_fderiv_fderiv hf, mixedSndFst_eq_fderiv_fderiv hf]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (0, yHat) (xTilde, 0)

end MixedFrechet

/-! ### 2. Abstract PDE weak form, objective, chance constraint, and optimization problem -/

section AbstractPDE

variable {U V M Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Weak residual form `r(u, v, m, z) := ⟨v, R(u, m, z)⟩` associated to a strong PDE residual
operator `R : U → M → Z → StrongDual ℝ V`. -/
def weakResidual (R : U → M → Z → StrongDual ℝ V) (u : U) (v : V) (m : M) (z : Z) : ℝ :=
  R u m z v

theorem weakResidual_def (R : U → M → Z → StrongDual ℝ V) (u : U) (v : V) (m : M) (z : Z) :
    weakResidual R u v m z = R u m z v := by rfl

@[simp, grind =]
theorem weakResidual_add (R : U → M → Z → StrongDual ℝ V) (u : U) (v₁ v₂ : V) (m : M) (z : Z) :
    weakResidual R u (v₁ + v₂) m z = weakResidual R u v₁ m z + weakResidual R u v₂ m z :=
  map_add (R u m z) v₁ v₂

@[simp, grind =]
theorem weakResidual_smul (R : U → M → Z → StrongDual ℝ V) (u : U) (c : ℝ) (v : V) (m : M)
    (z : Z) : weakResidual R u (c • v) m z = c * weakResidual R u v m z :=
  map_smul (R u m z) c v

@[simp, grind =]
theorem weakResidual_zero (R : U → M → Z → StrongDual ℝ V) (u : U) (m : M) (z : Z) :
    weakResidual R u 0 m z = 0 :=
  map_zero (R u m z)

/-- The weak residual `v ↦ weakResidual R u v m z` is continuous and linear in the test variable
`v`, agreeing with `R u m z`. -/
theorem weakResidual_linear_snd (R : U → M → Z → StrongDual ℝ V) (u : U) (m : M) (z : Z) :
    IsLinearMap ℝ (fun v : V ↦ weakResidual R u v m z) :=
  ⟨fun v₁ v₂ ↦ weakResidual_add R u v₁ v₂ m z, fun c v ↦ weakResidual_smul R u c v m z⟩

/-- Equivalence between the strong PDE equation `R u m z = 0` in `StrongDual ℝ V` and the weak
formulation `∀ v : V, weakResidual R u v m z = 0`. -/
theorem strong_eq_zero_iff_weakResidual_eq_zero (R : U → M → Z → StrongDual ℝ V) (u : U) (m : M)
    (z : Z) : R u m z = 0 ↔ ∀ v : V, weakResidual R u v m z = 0 := by
  constructor
  · intro h v; simp [weakResidual_def, h]
  · intro h; ext v; exact h v

end AbstractPDE

section ReducedMap

variable {U M Z : Type*}

/-- Reduced objective or constraint functional `(m, z) ↦ q (uSol m z) m z` obtained by substituting
a parameter-to-state map `uSol : M → Z → U`. -/
def reducedMap (q : U → M → Z → ℝ) (uSol : M → Z → U) (m : M) (z : Z) : ℝ :=
  q (uSol m z) m z

theorem reducedMap_def (q : U → M → Z → ℝ) (uSol : M → Z → U) (m : M) (z : Z) :
    reducedMap q uSol m z = q (uSol m z) m z := by rfl

@[simp, grind =]
theorem reducedMap_apply (q : U → M → Z → ℝ) (uSol : M → Z → U) (m : M) (z : Z) :
    reducedMap q uSol m z = q (uSol m z) m z := by rfl

end ReducedMap

section NonnegIndicator

/-- Failure indicator `1_{[0, ∞)}(x)` equal to `1` if `0 ≤ x` and `0` if `x < 0`. -/
noncomputable def nonnegIndicator (x : ℝ) : ℝ :=
  Set.indicator (Set.Ici (0 : ℝ)) 1 x

theorem nonnegIndicator_def (x : ℝ) :
    nonnegIndicator x = Set.indicator (Set.Ici (0 : ℝ)) 1 x := by rfl

@[simp, grind =]
theorem nonnegIndicator_of_nonneg {x : ℝ} (hx : 0 ≤ x) : nonnegIndicator x = 1 :=
  Set.indicator_of_mem hx 1

@[simp, grind =]
theorem nonnegIndicator_of_neg {x : ℝ} (hx : x < 0) : nonnegIndicator x = 0 :=
  Set.indicator_of_notMem (not_le.mpr hx) 1

/-- Nonnegativity of `nonnegIndicator`. -/
@[simp]
theorem nonnegIndicator_nonneg (x : ℝ) : 0 ≤ nonnegIndicator x :=
  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

/-- Upper bound `nonnegIndicator x ≤ 1`. -/
@[simp]
theorem nonnegIndicator_le_one (x : ℝ) : nonnegIndicator x ≤ 1 := by
  by_cases hx : 0 ≤ x
  · simp [hx]
  · simp [not_le.mp hx]

/-- Measurability of `nonnegIndicator`. -/
theorem measurable_nonnegIndicator : Measurable nonnegIndicator :=
  measurable_const.indicator measurableSet_Ici

end NonnegIndicator

section ChanceConstraint

variable {M Z : Type*} [MeasurableSpace M]

/-- Expected-value plus regularization cost functional `J(z) = ∫ m, q m z ∂μ + P z`. -/
noncomputable def costFunctional (μ : Measure M) (q : M → Z → ℝ) (P : Z → ℝ) (z : Z) : ℝ :=
  (∫ m, q m z ∂μ) + P z

theorem costFunctional_def (μ : Measure M) (q : M → Z → ℝ) (P : Z → ℝ) (z : Z) :
    costFunctional μ q P z = (∫ m, q m z ∂μ) + P z := by rfl

/-- Exceedance probability `P(f(·, z) ≥ 0) = ∫ m, 1_{[0, ∞)}(f m z) ∂μ`. -/
noncomputable def exceedanceProb (μ : Measure M) (f : M → Z → ℝ) (z : Z) : ℝ :=
  ∫ m, nonnegIndicator (f m z) ∂μ

theorem exceedanceProb_def (μ : Measure M) (f : M → Z → ℝ) (z : Z) :
    exceedanceProb μ f z = ∫ m, nonnegIndicator (f m z) ∂μ := by rfl

/-- For a measurable exceedance event `{m | 0 ≤ f m z}`, `exceedanceProb μ f z` equals the real
measure `μ.real {m | 0 ≤ f m z}`. -/
theorem exceedanceProb_eq_measureReal (μ : Measure M) (f : M → Z → ℝ) (z : Z)
    (hm : MeasurableSet {m : M | 0 ≤ f m z}) :
    exceedanceProb μ f z = μ.real {m : M | 0 ≤ f m z} := by
  have hfun : (fun m : M ↦ nonnegIndicator (f m z)) =
      Set.indicator {m : M | 0 ≤ f m z} (1 : M → ℝ) := by
    ext m
    by_cases h : 0 ≤ f m z
    · simp [h]
    · simp [not_le.mp h, h]
  rw [exceedanceProb_def, hfun, integral_indicator_one hm]

/-- Nonnegativity of `exceedanceProb`. -/
theorem exceedanceProb_nonneg (μ : Measure M) (f : M → Z → ℝ) (z : Z) :
    0 ≤ exceedanceProb μ f z :=
  integral_nonneg fun m ↦ nonnegIndicator_nonneg (f m z)

/-- Upper bound `exceedanceProb μ f z ≤ 1` for any probability measure `μ` and measurable
exceedance event `{m | 0 ≤ f m z}`. -/
theorem exceedanceProb_le_one (μ : Measure M) [IsProbabilityMeasure μ] (f : M → Z → ℝ) (z : Z)
    (hm : MeasurableSet {m : M | 0 ≤ f m z}) :
    exceedanceProb μ f z ≤ 1 := by
  rw [exceedanceProb_eq_measureReal μ f z hm]
  exact measureReal_le_one

/-- Feasible set `{z : Z | exceedanceProb μ f z ≤ α}` for the chance constraint
`P(f(·, z) ≥ 0) ≤ α`. -/
def chanceFeasibleSet (μ : Measure M) (f : M → Z → ℝ) (α : ℝ) : Set Z :=
  {z | exceedanceProb μ f z ≤ α}

theorem chanceFeasibleSet_def (μ : Measure M) (f : M → Z → ℝ) (α : ℝ) :
    chanceFeasibleSet μ f α = {z | exceedanceProb μ f z ≤ α} := by rfl

@[simp, grind =]
theorem mem_chanceFeasibleSet_iff {μ : Measure M} {f : M → Z → ℝ} {α : ℝ} {z : Z} :
    z ∈ chanceFeasibleSet μ f α ↔ exceedanceProb μ f z ≤ α := Iff.rfl

/-- Bridge connecting `chanceFeasibleSet` (using failure event `0 ≤ f m z`) to
`ChanceConstrained.IsMeasureJCCFeasible` (using safety event `g 0 z m ≤ 0`): under a probability
measure `μ`, when the exceedance event `{m | 0 ≤ f m z}` is measurable and `{m | f m z = 0}` has
measure zero, `z ∈ chanceFeasibleSet μ f α` holds if and only if
`ChanceConstrained.IsMeasureJCCFeasible μ (fun _ z' m ↦ f m z') α z`. -/
theorem mem_chanceFeasibleSet_iff_isMeasureJCCFeasible {μ : Measure M} [IsProbabilityMeasure μ]
    {f : M → Z → ℝ} {α : ℝ} {z : Z} (hm : MeasurableSet {m : M | 0 ≤ f m z})
    (hzero : μ {m : M | f m z = 0} = 0) :
    z ∈ chanceFeasibleSet μ f α ↔
      ChanceConstrained.IsMeasureJCCFeasible μ (fun (_ : Fin 1) z' m ↦ f m z') α z := by
  rw [mem_chanceFeasibleSet_iff, exceedanceProb_eq_measureReal μ f z hm,
    ChanceConstrained.isMeasureJCCFeasible_fin_one_iff]
  have hcompl : {m : M | f m z < 0} = {m : M | 0 ≤ f m z}ᶜ := by
    ext m; simp [not_le]
  have hsub : {m : M | f m z < 0} ⊆ {m : M | f m z ≤ 0} := fun _ h ↦ by
    simp only [Set.mem_ofPred_eq] at h ⊢
    exact le_of_lt h
  have hdiff : {m : M | f m z ≤ 0} \ {m : M | f m z < 0} = {m : M | f m z = 0} := by
    ext m
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
    exact le_antisymm_iff.symm
  have hlt_le : μ {m : M | f m z < 0} = μ {m : M | f m z ≤ 0} := by
    have hunion : {m : M | f m z ≤ 0} = {m : M | f m z < 0} ∪ {m : M | f m z = 0} := by
      rw [← hdiff, Set.union_sdiff_cancel hsub]
    refine le_antisymm (measure_mono hsub) ?_
    calc μ {m : M | f m z ≤ 0}
        ≤ μ {m : M | f m z < 0} + μ {m : M | f m z = 0} := by
          rw [hunion]; exact measure_union_le _ _
      _ = μ {m : M | f m z < 0} := by rw [hzero, add_zero]
  have hreal_eq : μ.real {m : M | f m z ≤ 0} = 1 - μ.real {m : M | 0 ≤ f m z} := by
    rw [Measure.real, ← hlt_le, hcompl, ← Measure.real, probReal_compl_eq_one_sub hm]
  rw [hreal_eq]
  constructor <;> intro h <;> linarith

/-- Global minimizer predicate for the chance-constrained optimization problem: `zStar` minimizes
`costFunctional μ q P` over `chanceFeasibleSet μ f α`. -/
def IsChanceOptMinimizer (μ : Measure M) (q : M → Z → ℝ) (P : Z → ℝ) (f : M → Z → ℝ)
    (α : ℝ) (zStar : Z) : Prop :=
  IsMinOn (costFunctional μ q P) (chanceFeasibleSet μ f α) zStar

theorem isChanceOptMinimizer_def (μ : Measure M) (q : M → Z → ℝ) (P : Z → ℝ) (f : M → Z → ℝ)
    (α : ℝ) (zStar : Z) :
    IsChanceOptMinimizer μ q P f α zStar ↔
      IsMinOn (costFunctional μ q P) (chanceFeasibleSet μ f α) zStar := Iff.rfl

@[simp, grind =]
theorem isChanceOptMinimizer_iff {μ : Measure M} {q : M → Z → ℝ} {P : Z → ℝ} {f : M → Z → ℝ}
    {α : ℝ} {zStar : Z} :
    IsChanceOptMinimizer μ q P f α zStar ↔
      IsMinOn (costFunctional μ q P) (chanceFeasibleSet μ f α) zStar := Iff.rfl

/-- Global minimizer predicate for the coupled PDE- and chance-constrained optimization problem:
`uSol : M → Z → U` solves the weak state PDE `∀ m z v, weakResidual R (uSol m z) v m z = 0` and
`zStar` minimizes `costFunctional μ (reducedMap q uSol) P` over
`chanceFeasibleSet μ (reducedMap f uSol) α`. -/
def IsPDEChanceOptMinimizer {U V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure M) (R : U → M → Z → StrongDual ℝ V) (q f : U → M → Z → ℝ) (P : Z → ℝ)
    (α : ℝ) (uSol : M → Z → U) (zStar : Z) : Prop :=
  (∀ m z v, weakResidual R (uSol m z) v m z = 0) ∧
    IsChanceOptMinimizer μ (reducedMap q uSol) P (reducedMap f uSol) α zStar

theorem isPDEChanceOptMinimizer_def {U V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure M) (R : U → M → Z → StrongDual ℝ V) (q f : U → M → Z → ℝ) (P : Z → ℝ)
    (α : ℝ) (uSol : M → Z → U) (zStar : Z) :
    IsPDEChanceOptMinimizer μ R q f P α uSol zStar ↔
      (∀ m z v, weakResidual R (uSol m z) v m z = 0) ∧
        IsChanceOptMinimizer μ (reducedMap q uSol) P (reducedMap f uSol) α zStar := Iff.rfl

@[simp, grind =]
theorem isPDEChanceOptMinimizer_iff {U V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure M} {R : U → M → Z → StrongDual ℝ V} {q f : U → M → Z → ℝ} {P : Z → ℝ}
    {α : ℝ} {uSol : M → Z → U} {zStar : Z} :
    IsPDEChanceOptMinimizer μ R q f P α uSol zStar ↔
      (∀ m z v, weakResidual R (uSol m z) v m z = 0) ∧
        IsChanceOptMinimizer μ (reducedMap q uSol) P (reducedMap f uSol) α zStar := Iff.rfl

/-- Equivalence between the weak-form and strong-form PDE constraints in
`IsPDEChanceOptMinimizer`. -/
theorem isPDEChanceOptMinimizer_iff_strong {U V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure M} {R : U → M → Z → StrongDual ℝ V} {q f : U → M → Z → ℝ} {P : Z → ℝ}
    {α : ℝ} {uSol : M → Z → U} {zStar : Z} :
    IsPDEChanceOptMinimizer μ R q f P α uSol zStar ↔
      (∀ m z, R (uSol m z) m z = 0) ∧
        IsChanceOptMinimizer μ (reducedMap q uSol) P (reducedMap f uSol) α zStar := by
  rw [isPDEChanceOptMinimizer_iff]
  refine and_congr ?_ Iff.rfl
  exact forall₂_congr fun m z ↦ (strong_eq_zero_iff_weakResidual_eq_zero R (uSol m z) m z).symm

end ChanceConstraint

/-! ### 3. Sample Average Approximation (SAA) -/

section SAA

/-- Sample Average Approximation (SAA) empirical mean `(n : ℝ)⁻¹ * ∑ i : Fin n, φ (samples i)`. -/
noncomputable def saaMean {M : Type*} {n : ℕ} (samples : Fin n → M) (φ : M → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, φ (samples i)

theorem saaMean_def {M : Type*} {n : ℕ} (samples : Fin n → M) (φ : M → ℝ) :
    saaMean samples φ = (n : ℝ)⁻¹ * ∑ i : Fin n, φ (samples i) := by rfl

@[simp, grind =]
theorem saaMean_zero {M : Type*} (samples : Fin 0 → M) (φ : M → ℝ) :
    saaMean samples φ = 0 := by
  simp [saaMean_def]

/-- Sample average of a constant function equals that constant whenever `n ≠ 0`. -/
@[simp]
theorem saaMean_const {M : Type*} {n : ℕ} (hn : n ≠ 0) (samples : Fin n → M) (c : ℝ) :
    saaMean samples (fun _ ↦ c) = c := by
  rw [saaMean_def, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), one_mul]

/-- Sample Average Approximation (SAA) of the exceedance probability
`P(g ≥ 0) ≈ (n : ℝ)⁻¹ * ∑ i, 1_{[0, ∞)}(g (samples i))`. -/
noncomputable def saaChance {M : Type*} {n : ℕ} (samples : Fin n → M) (g : M → ℝ) : ℝ :=
  saaMean samples (fun m ↦ nonnegIndicator (g m))

theorem saaChance_def {M : Type*} {n : ℕ} (samples : Fin n → M) (g : M → ℝ) :
    saaChance samples g = saaMean samples (fun m ↦ nonnegIndicator (g m)) := by rfl

/-- Nonnegativity of `saaChance`. -/
@[simp]
theorem saaChance_nonneg {M : Type*} {n : ℕ} (samples : Fin n → M) (g : M → ℝ) :
    0 ≤ saaChance samples g :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ nonnegIndicator_nonneg (g (samples i)))

/-- Upper bound `saaChance samples g ≤ 1`. -/
@[simp]
theorem saaChance_le_one {M : Type*} {n : ℕ} (samples : Fin n → M) (g : M → ℝ) :
    saaChance samples g ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [saaChance_def]
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [saaChance_def, saaMean_def]
    refine (mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum fun i _ ↦ nonnegIndicator_le_one (g (samples i))).trans_eq
        (by simp)) (inv_nonneg.mpr hn'.le)).trans_eq (inv_mul_cancel₀ hn'.ne')

section SAAStats

variable {M : Type*} [MeasurableSpace M]

/-- Unbiasedness of `saaMean` under the i.i.d. product probability measure `Measure.pi (fun _ ↦ μ)`
for `n ≠ 0` and integrable `φ`. -/
theorem integral_saaMean_pi {μ : Measure M} [IsProbabilityMeasure μ] {n : ℕ} (hn : n ≠ 0)
    {φ : M → ℝ} (hφ : Integrable φ μ) :
    ∫ ω : Fin n → M, saaMean ω φ ∂(Measure.pi fun _ : Fin n ↦ μ) = ∫ m, φ m ∂μ := by
  simp_rw [saaMean_def]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ integrable_comp_eval hφ]
  have hterm (i : Fin n) :
      ∫ ω : Fin n → M, φ (ω i) ∂(Measure.pi fun _ : Fin n ↦ μ) = ∫ m, φ m ∂μ :=
    integral_comp_eval (μ := fun _ : Fin n ↦ μ) (i := i) hφ.aestronglyMeasurable
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), one_mul]

/-- Unbiasedness of `saaChance` under the i.i.d. product probability measure for `n ≠ 0` and
measurable exceedance set `{m | 0 ≤ g m}`. -/
theorem integral_saaChance_pi {μ : Measure M} [IsProbabilityMeasure μ] {n : ℕ} (hn : n ≠ 0)
    {g : M → ℝ} (hg : MeasurableSet {m : M | 0 ≤ g m}) :
    ∫ ω : Fin n → M, saaChance ω g ∂(Measure.pi fun _ : Fin n ↦ μ) =
      ∫ m, nonnegIndicator (g m) ∂μ := by
  have hfun : (fun m : M ↦ nonnegIndicator (g m)) =
      Set.indicator {m : M | 0 ≤ g m} (1 : M → ℝ) := by
    ext m
    by_cases h : 0 ≤ g m
    · simp [h]
    · simp [not_le.mp h, h]
  have hint : Integrable (fun m : M ↦ nonnegIndicator (g m)) μ := by
    rw [hfun]; exact (integrable_const (1 : ℝ)).indicator hg
  exact integral_saaMean_pi hn hint

/-- Exact variance identity for `saaMean` under the i.i.d. product probability measure:
`Var[ω ↦ saaMean ω φ; Measure.pi (fun _ : Fin n ↦ μ)] = Var[φ; μ] / n` for `MemLp φ 2 μ`
and `n ≠ 0`. -/
theorem variance_saaMean_pi {μ : Measure M} [IsProbabilityMeasure μ] {n : ℕ} (hn : n ≠ 0)
    {φ : M → ℝ} (hφ : MemLp φ 2 μ) :
    Var[fun ω : Fin n → M ↦ saaMean ω φ; Measure.pi fun _ : Fin n ↦ μ] =
      Var[φ; μ] / (n : ℝ) := by
  have hfun : (fun ω : Fin n → M ↦ saaMean ω φ) =
      ∑ i : Fin n, fun ω : Fin n → M ↦ (n : ℝ)⁻¹ * φ (ω i) := by
    ext ω
    simp [saaMean_def, Finset.mul_sum]
  have hX : ∀ _ : Fin n, MemLp (fun m : M ↦ (n : ℝ)⁻¹ * φ m) 2 μ :=
    fun _ ↦ hφ.const_mul (n : ℝ)⁻¹
  rw [hfun, variance_sum_pi hX, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, variance_const_mul]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp [hn']

end SAAStats

end SAA

/-! ### 4. Fréchet Taylor expansion and Gaussian expectations -/

section TaylorPoly

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- `K`-th order Fréchet Taylor polynomial of `φ : M → ℝ` centered at `mBar : M`:
`T_K φ(m) = ∑ k ∈ range (K + 1), (k!)⁻¹ * iteratedFDeriv ℝ k φ mBar (fun _ : Fin k ↦ m - mBar)`.
-/
noncomputable def taylorPoly (φ : M → ℝ) (mBar : M) (K : ℕ) (m : M) : ℝ :=
  ∑ k ∈ Finset.range (K + 1),
    (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k φ mBar (fun _ : Fin k ↦ m - mBar)

theorem taylorPoly_def (φ : M → ℝ) (mBar : M) (K : ℕ) (m : M) :
    taylorPoly φ mBar K m =
      ∑ k ∈ Finset.range (K + 1),
        (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k φ mBar (fun _ : Fin k ↦ m - mBar) := by rfl

/-- Zeroth-order Taylor polynomial: `taylorPoly φ mBar 0 m = φ mBar`. -/
@[simp]
theorem taylorPoly_zero (φ : M → ℝ) (mBar m : M) :
    taylorPoly φ mBar 0 m = φ mBar := by
  simp [taylorPoly_def, iteratedFDeriv_zero_apply]

/-- First-order (linear) Taylor polynomial:
`taylorPoly φ mBar 1 m = φ mBar + fderiv ℝ φ mBar (m - mBar)`. -/
theorem taylorPoly_one (φ : M → ℝ) (mBar m : M) :
    taylorPoly φ mBar 1 m = φ mBar + fderiv ℝ φ mBar (m - mBar) := by
  simp [taylorPoly_def, Finset.sum_range_succ, iteratedFDeriv_zero_apply,
    iteratedFDeriv_one_apply]

/-- Second-order (quadratic) Taylor polynomial:
`taylorPoly φ mBar 2 m = φ mBar + fderiv ℝ φ mBar (m - mBar) + (1/2) * D²φ(mBar)(m - mBar)²`. -/
theorem taylorPoly_two (φ : M → ℝ) (mBar m : M) :
    taylorPoly φ mBar 2 m =
      φ mBar + fderiv ℝ φ mBar (m - mBar) +
        (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 φ mBar (fun _ : Fin 2 ↦ m - mBar) := by
  simp [taylorPoly_def, Finset.sum_range_succ, iteratedFDeriv_zero_apply,
    iteratedFDeriv_one_apply, Nat.factorial]

/-- Third-order (cubic) Taylor polynomial:
`taylorPoly φ mBar 3 m = taylorPoly φ mBar 2 m + (1/6) * D³φ(mBar)(m - mBar)³`. -/
theorem taylorPoly_three (φ : M → ℝ) (mBar m : M) :
    taylorPoly φ mBar 3 m =
      taylorPoly φ mBar 2 m +
        (1 / 6 : ℝ) * iteratedFDeriv ℝ 3 φ mBar (fun _ : Fin 3 ↦ m - mBar) := by
  rw [taylorPoly_def, Finset.sum_range_succ, ← taylorPoly_def]
  norm_num [Nat.factorial]

/-- SAA of the chance constraint using the `K`-th order Fréchet Taylor approximation `taylorPoly`.
-/
noncomputable def saaTaylorChance {n : ℕ} (samples : Fin n → M) (φ : M → ℝ) (mBar : M)
    (K : ℕ) : ℝ :=
  saaChance samples (taylorPoly φ mBar K)

theorem saaTaylorChance_def {n : ℕ} (samples : Fin n → M) (φ : M → ℝ) (mBar : M) (K : ℕ) :
    saaTaylorChance samples φ mBar K = saaChance samples (taylorPoly φ mBar K) := by rfl

end TaylorPoly

section HilbertBasisCountable

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SecondCountableTopology H]

private lemma countable_hilbertBasis_index {ι : Type*} (b : HilbertBasis ι ℝ H) :
    Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (b i) (2⁻¹ : ℝ)) ?_
    (fun _ ↦ Metric.isOpen_ball) (fun i ↦ ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  refine Metric.ball_disjoint_ball ?_
  have hsq : dist (b i) (b j) ^ 2 = 2 := by
    rw [dist_eq_norm, @norm_sub_sq ℝ, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij]
    norm_num
  nlinarith [dist_nonneg (x := b i) (y := b j)]

end HilbertBasisCountable

section GaussianTaylorExpectation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- **Gaussian reflection invariance around the mean.** On a second-countable complete real
Hilbert space `H`, reflecting around `mBar` (`m ↦ 2 • mBar - m`) leaves
`ProbabilityTheory.hilbertGaussian mBar C` invariant. -/
theorem hilbertGaussian_map_reflect (mBar : H) (C : H →L[ℝ] H) :
    (hilbertGaussian mBar C).map (fun m : H ↦ (2 : ℝ) • mBar - m) = hilbertGaussian mBar C := by
  let μ : Measure H := hilbertGaussian mBar C
  have hmeas : Measurable (fun m : H ↦ (2 : ℝ) • mBar - m) := by fun_prop
  have : IsProbabilityMeasure (μ.map (fun m : H ↦ (2 : ℝ) • mBar - m)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hchar_map : charFun (μ.map (fun m : H ↦ (2 : ℝ) • mBar - m)) t =
      Complex.exp (((⟪t, (2 : ℝ) • mBar⟫_ℝ : ℝ) : ℂ) * Complex.I) * charFun μ (-t) := by
    rw [charFun_apply, charFun_apply, integral_map hmeas.aemeasurable (by fun_prop),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun m ↦ ?_)
    dsimp only
    rw [← Complex.exp_add]
    congr 1
    rw [inner_sub_left, real_inner_comm t ((2 : ℝ) • mBar), inner_neg_right]
    push_cast
    ring
  rw [hchar_map, IsGaussian.charFun_inner_eq, IsGaussian.charFun_inner_eq,
    integral_id_hilbertGaussian, ← Complex.exp_add]
  congr 1
  simp only [inner_smul_right, inner_neg_left, map_neg, inner_neg_right, neg_neg]
  push_cast
  ring

/-- **Zeroth-order Gaussian Taylor expectation:** `∫ m, taylorPoly φ mBar 0 m ∂μ = φ mBar`. -/
theorem integral_taylorPoly_zero_hilbertGaussian (φ : H → ℝ) (mBar : H) (C : H →L[ℝ] H) :
    ∫ m, taylorPoly φ mBar 0 m ∂(hilbertGaussian mBar C) = φ mBar := by
  simp

/-- **First-order Gaussian Taylor expectation:** `∫ m, taylorPoly φ mBar 1 m ∂μ = φ mBar`. -/
theorem integral_taylorPoly_one_hilbertGaussian (φ : H → ℝ) (mBar : H) (C : H →L[ℝ] H) :
    ∫ m, taylorPoly φ mBar 1 m ∂(hilbertGaussian mBar C) = φ mBar := by
  let μ : Measure H := hilbertGaussian mBar C
  let L : H →L[ℝ] ℝ := fderiv ℝ φ mBar
  have hid_int : Integrable (fun m : H ↦ m) μ := IsGaussian.integrable_id (μ := μ)
  have hsub : Integrable (fun m : H ↦ m - mBar) μ :=
    hid_int.sub (integrable_const mBar)
  have hlin_int : Integrable (fun m : H ↦ L (m - mBar)) μ := L.integrable_comp hsub
  have hmean_sub : ∫ m : H, m - mBar ∂μ = 0 := by
    rw [integral_sub hid_int (integrable_const mBar)]
    have hid : ∫ m : H, m ∂μ = mBar := integral_id_hilbertGaussian mBar C
    rw [hid, integral_const, probReal_univ, one_smul, sub_self]
  simp_rw [taylorPoly_one]
  rw [integral_add (integrable_const (φ mBar)) hlin_int, integral_const, probReal_univ, one_smul,
    L.integral_comp_comm hsub, hmean_sub, map_zero, add_zero]

private lemma integrable_inner_apply_sub_hilbertGaussian (mBar : H) (C A : H →L[ℝ] H) :
    Integrable (fun m : H ↦ ⟪A (m - mBar), m - mBar⟫_ℝ) (hilbertGaussian mBar C) := by
  let μ : Measure H := hilbertGaussian mBar C
  have hLp2 : MemLp id 2 μ := IsGaussian.memLp_two_id (μ := μ)
  have hsub2 : MemLp (fun m : H ↦ m - mBar) 2 μ := hLp2.sub (memLp_const mBar)
  have hdom : Integrable (fun m : H ↦ ‖A‖ * ‖m - mBar‖ ^ 2) μ :=
    (hsub2.integrable_norm_pow two_ne_zero).const_mul ‖A‖
  have hcont : Continuous (fun m : H ↦ ⟪A (m - mBar), m - mBar⟫_ℝ) :=
    (A.continuous.comp (continuous_id.sub continuous_const)).inner
      (continuous_id.sub continuous_const)
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun m ↦ ?_)
  calc ‖⟪A (m - mBar), m - mBar⟫_ℝ‖
      ≤ ‖A (m - mBar)‖ * ‖m - mBar‖ := norm_inner_le_norm _ _
    _ ≤ (‖A‖ * ‖m - mBar‖) * ‖m - mBar‖ :=
      mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)
    _ = ‖A‖ * ‖m - mBar‖ ^ 2 := by ring

/-- **Gaussian expectation of a bounded quadratic form.** For a positive trace-class covariance
`C : H →L[ℝ] H` and any bounded linear operator `A : H →L[ℝ] H` on a second-countable complete
real Hilbert space `H`,
`∫ m, ⟪A (m - mBar), m - mBar⟫_ℝ ∂(hilbertGaussian mBar C) = (C.comp A).operatorTrace`. -/
theorem integral_inner_apply_sub_hilbertGaussian (mBar : H) {C : H →L[ℝ] H}
    (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (A : H →L[ℝ] H) :
    ∫ m, ⟪A (m - mBar), m - mBar⟫_ℝ ∂(hilbertGaussian mBar C) =
      (C.comp A).operatorTrace := by
  let μ : Measure H := hilbertGaussian mBar C
  have hLp2 : MemLp id 2 μ := IsGaussian.memLp_two_id (μ := μ)
  have hsub2 : MemLp (fun m : H ↦ m - mBar) 2 μ := hLp2.sub (memLp_const mBar)
  have hC_fin : C.nuclearENorm < ∞ := by
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass] at htc
  have hCA_tc : C.comp A ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule :=
    comp_right_mem_traceClass_of_nuclearENorm_lt_top hC_fin A
  have hC_cov : centeredCovarianceOperator μ = C :=
    centeredCovarianceOperator_hilbertGaussian mBar hpos htc
  have hmean : μ[id] = mBar := integral_id_hilbertGaussian mBar C
  obtain ⟨ι, b, lam, hb_coe, hev⟩ := exists_hilbertBasis_forall_hasEigenvector
    (C.isCompactOperator_of_nuclearENorm_ne_top hC_fin.ne) hpos.isSymmetric
  have : Countable ι := countable_hilbertBasis_index b
  have hC_eig (i : ι) : C (b i) = lam i • b i :=
    congrFun hb_coe i ▸ (hev i).apply_eq_smul
  have hlam_nn (i : ι) : 0 ≤ lam i := by
    have hi := hpos.re_inner_nonneg_right (b i)
    rw [RCLike.re_to_real, hC_eig i, inner_smul_right, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i] at hi
    linarith
  have hlam_sum : Summable lam := .of_norm <|
    (summable_norm_inner_apply_of_mem_traceClass htc b).congr fun i ↦ by
      rw [hC_eig i, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow,
        mul_one]
  let F : ι → H → ℝ := fun i m ↦ ⟪b i, m - mBar⟫_ℝ * ⟪b i, A (m - mBar)⟫_ℝ
  have hsub2_inner (i : ι) : MemLp (fun m : H ↦ ⟪b i, m - mBar⟫_ℝ) 2 μ :=
    (innerSL ℝ (b i)).comp_memLp' hsub2
  have hA_inner (i : ι) : MemLp (fun m : H ↦ ⟪b i, A (m - mBar)⟫_ℝ) 2 μ :=
    (innerSL ℝ (b i)).comp_memLp' (A.comp_memLp' hsub2)
  have hF_int (i : ι) : Integrable (F i) μ :=
    (hsub2_inner i).integrable_mul (hA_inner i)
  have hF_pointwise (m : H) : ∑' i : ι, F i m = ⟪A (m - mBar), m - mBar⟫_ℝ := by
    have hsum := b.tsum_inner_mul_inner (m - mBar) (A (m - mBar))
    rw [real_inner_comm (m - mBar) (A (m - mBar))]
    refine (tsum_congr fun i ↦ ?_).trans hsum
    simp only [F, real_inner_comm (b i) (m - mBar)]
  have h1_sq_eq (i : ι) : ∫ m, ⟪b i, m - mBar⟫_ℝ ^ 2 ∂μ = lam i := by
    have hcov := inner_centeredCovarianceOperator_eq_integral hLp2 (b i) (b i)
    rw [hC_cov, hmean, hC_eig i, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one] at hcov
    rw [hcov]
    exact integral_congr_ae (ae_of_all _ fun m ↦ by
      dsimp only; rw [real_inner_comm (b i) (m - mBar), sq])
  have h2_sq_eq (i : ι) :
      ∫ m, ⟪b i, A (m - mBar)⟫_ℝ ^ 2 ∂μ = ⟪C (adjoint A (b i)), adjoint A (b i)⟫_ℝ := by
    have hcov :=
      inner_centeredCovarianceOperator_eq_integral hLp2 (adjoint A (b i)) (adjoint A (b i))
    rw [hC_cov, hmean] at hcov
    rw [hcov]
    exact integral_congr_ae (ae_of_all _ fun m ↦ by
      dsimp only
      rw [sq, real_inner_comm (A (m - mBar)) (b i), ← adjoint_inner_right A (m - mBar) (b i)])
  have hF_norm_le (i : ι) :
      ∫ m, ‖F i m‖ ∂μ ≤ (1 / 2 : ℝ) * (lam i + ∫ m, ⟪b i, A (m - mBar)⟫_ℝ ^ 2 ∂μ) := by
    have h1_sq : Integrable (fun m : H ↦ ⟪b i, m - mBar⟫_ℝ ^ 2) μ := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (hsub2_inner i).integrable_norm_pow two_ne_zero
    have h2_sq : Integrable (fun m : H ↦ ⟪b i, A (m - mBar)⟫_ℝ ^ 2) μ := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (hA_inner i).integrable_norm_pow two_ne_zero
    have hdom_int : Integrable
        (fun m : H ↦ (1 / 2 : ℝ) * (⟪b i, m - mBar⟫_ℝ ^ 2 + ⟪b i, A (m - mBar)⟫_ℝ ^ 2)) μ :=
      (h1_sq.add h2_sq).const_mul (1 / 2)
    have hle : ∫ m, ‖F i m‖ ∂μ ≤
        ∫ m, (1 / 2 : ℝ) * (⟪b i, m - mBar⟫_ℝ ^ 2 + ⟪b i, A (m - mBar)⟫_ℝ ^ 2) ∂μ := by
      refine integral_mono (hF_int i).norm hdom_int fun m ↦ ?_
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul]
      have hsq := sq_nonneg (|⟪b i, m - mBar⟫_ℝ| - |⟪b i, A (m - mBar)⟫_ℝ|)
      rw [sub_sq, sq_abs, sq_abs] at hsq
      linarith
    rw [integral_const_mul, integral_add h1_sq h2_sq, h1_sq_eq i] at hle
    exact hle
  have h2_sq_sum : Summable fun i : ι ↦ ∫ m, ⟪b i, A (m - mBar)⟫_ℝ ^ 2 ∂μ := by
    have hC_A_tc : A.comp (C.comp (adjoint A)) ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
      have h1 : (C.comp (adjoint A)).nuclearENorm < ∞ := by
        simpa [TauCeti.OperatorGauge.mem_finiteSubmodule,
          TauCeti.OperatorIdealFamily.operatorGauge_apply,
          TauCeti.OperatorIdealFamily.gauge_traceClass] using
          comp_right_mem_traceClass_of_nuclearENorm_lt_top hC_fin (adjoint A)
      exact comp_left_mem_traceClass_of_nuclearENorm_lt_top h1 A
    refine .of_norm <|
      (summable_norm_inner_apply_of_mem_traceClass hC_A_tc b).congr fun i ↦ ?_
    rw [h2_sq_eq i]
    congr 1
    simp only [comp_apply, adjoint_inner_right]
    rw [real_inner_comm]
  have hF_norm_sum : Summable fun i : ι ↦ ∫ m, ‖F i m‖ ∂μ :=
    Summable.of_nonneg_of_le (fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      hF_norm_le ((hlam_sum.add h2_sq_sum).mul_left (1 / 2))
  have hAC_tc : A.comp C ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule :=
    comp_left_mem_traceClass_of_nuclearENorm_lt_top hC_fin A
  have htsum_eq := integral_tsum_of_summable_integral_norm hF_int hF_norm_sum
  simp_rw [hF_pointwise] at htsum_eq
  rw [← htsum_eq, ← operatorTrace_comp_comm hC_fin A,
    ← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hAC_tc b]
  refine tsum_congr fun i ↦ ?_
  have hterm : ∫ m, F i m ∂μ = ⟪C (b i), adjoint A (b i)⟫_ℝ := by
    have hcov := inner_centeredCovarianceOperator_eq_integral hLp2 (b i) (adjoint A (b i))
    rw [hC_cov, hmean] at hcov
    rw [hcov]
    exact integral_congr_ae (ae_of_all _ fun m ↦ by
      dsimp only [F]
      congr 1
      · rw [real_inner_comm]
      · rw [real_inner_comm (A (m - mBar)) (b i), ← adjoint_inner_right A (m - mBar) (b i)])
  rw [hterm, comp_apply, adjoint_inner_right, real_inner_comm]

/-- **Second-order Gaussian Taylor expectation (operator form).** Under
`μ = hilbertGaussian mBar C` with `C` positive and trace-class, if `H_φ : H →L[ℝ] H` is the Riesz
Hessian operator representing `iteratedFDeriv ℝ 2 φ mBar` (i.e.,
`⟪H_φ x, y⟫_ℝ = iteratedFDeriv ℝ 2 φ mBar ![x, y]`), then
`∫ m, taylorPoly φ mBar 2 m ∂μ = φ mBar + (1 / 2) * (C.comp H_φ).operatorTrace`. -/
theorem integral_taylorPoly_two_hilbertGaussian (φ : H → ℝ) (mBar : H) {C : H →L[ℝ] H}
    (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    {H_φ : H →L[ℝ] H} (hH : ∀ x y : H, ⟪H_φ x, y⟫_ℝ = iteratedFDeriv ℝ 2 φ mBar ![x, y]) :
    ∫ m, taylorPoly φ mBar 2 m ∂(hilbertGaussian mBar C) =
      φ mBar + (1 / 2 : ℝ) * (C.comp H_φ).operatorTrace := by
  let μ : Measure H := hilbertGaussian mBar C
  have hsub1 : Integrable (fun m : H ↦ m - mBar) μ :=
    (IsGaussian.integrable_id (μ := μ)).sub (integrable_const mBar)
  have hquad_eq (m : H) :
      iteratedFDeriv ℝ 2 φ mBar (fun _ : Fin 2 ↦ m - mBar) =
        ⟪H_φ (m - mBar), m - mBar⟫_ℝ := by
    have hvec : (fun _ : Fin 2 ↦ m - mBar) = ![m - mBar, m - mBar] := by
      ext i; fin_cases i <;> rfl
    rw [hvec, ← hH]
  have hquad_int : Integrable (fun m : H ↦ ⟪H_φ (m - mBar), m - mBar⟫_ℝ) μ :=
    integrable_inner_apply_sub_hilbertGaussian mBar C H_φ
  have h1_int : Integrable (fun m : H ↦ taylorPoly φ mBar 1 m) μ := by
    simp_rw [taylorPoly_one]
    exact (integrable_const (φ mBar)).add ((fderiv ℝ φ mBar).integrable_comp hsub1)
  have h2_eq (m : H) :
      taylorPoly φ mBar 2 m =
        taylorPoly φ mBar 1 m + (1 / 2 : ℝ) * ⟪H_φ (m - mBar), m - mBar⟫_ℝ := by
    rw [taylorPoly_two, taylorPoly_one, hquad_eq]
  simp_rw [h2_eq]
  rw [integral_add h1_int (hquad_int.const_mul (1 / 2)), integral_taylorPoly_one_hilbertGaussian,
    integral_const_mul, integral_inner_apply_sub_hilbertGaussian mBar hpos htc H_φ]

omit [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
private lemma operatorTrace_comp_eq_sqrt_conj {C C_half : H →L[ℝ] H}
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hsa : IsSelfAdjoint C_half) (hsqrt : C_half.comp C_half = C) (A : H →L[ℝ] H) :
    (C.comp A).operatorTrace = (C_half.comp (A.comp C_half)).operatorTrace := by
  have hCh_hs : C_half.IsHilbertSchmidt := by
    let b₀ := (exists_hilbertBasis ℝ H).choose_spec.choose
    rw [C_half.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b₀,
      C_half.hilbertSchmidtEnergy_ne_top_iff_summable b₀]
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa
    have hsum := summable_norm_inner_apply_of_mem_traceClass htc b₀
    refine hsum.congr fun i ↦ ?_
    have hinner : ⟪b₀ i, C (b₀ i)⟫_ℝ = ‖C_half (b₀ i)‖ ^ 2 := by
      rw [← hsqrt, comp_apply]
      have hsym' := hsym (b₀ i) (C_half (b₀ i))
      change ⟪C_half (b₀ i), C_half (b₀ i)⟫_ℝ = ⟪b₀ i, C_half (C_half (b₀ i))⟫_ℝ at hsym'
      rw [← hsym', real_inner_self_eq_norm_sq]
    rw [hinner, Real.norm_of_nonneg (sq_nonneg _)]
  calc (C.comp A).operatorTrace
      = ((C_half.comp C_half).comp A).operatorTrace := by rw [hsqrt]
    _ = (C_half.comp (C_half.comp A)).operatorTrace := by rw [comp_assoc]
    _ = ((C_half.comp A).comp C_half).operatorTrace :=
        hCh_hs.operatorTrace_comp_comm (hCh_hs.comp_right A)
    _ = (C_half.comp (A.comp C_half)).operatorTrace := by rw [comp_assoc]

/-- **Second-order Gaussian Taylor expectation (covariance-preconditioned form).** If in addition
`C_half : H →L[ℝ] H` is a self-adjoint square root of `C` (`C_half.comp C_half = C`), then
`∫ m, taylorPoly φ mBar 2 m ∂μ = φ mBar + (1 / 2) * (C_half.comp (H_φ.comp C_half)).operatorTrace`.
-/
theorem integral_taylorPoly_two_hilbertGaussian_sqrt (φ : H → ℝ) (mBar : H) {C C_half : H →L[ℝ] H}
    (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hsa : IsSelfAdjoint C_half) (hsqrt : C_half.comp C_half = C)
    {H_φ : H →L[ℝ] H} (hH : ∀ x y : H, ⟪H_φ x, y⟫_ℝ = iteratedFDeriv ℝ 2 φ mBar ![x, y]) :
    ∫ m, taylorPoly φ mBar 2 m ∂(hilbertGaussian mBar C) =
      φ mBar + (1 / 2 : ℝ) * (C_half.comp (H_φ.comp C_half)).operatorTrace := by
  rw [integral_taylorPoly_two_hilbertGaussian φ mBar hpos htc hH,
    operatorTrace_comp_eq_sqrt_conj htc hsa hsqrt H_φ]

/-- **Vanishing of the centered cubic Gaussian moment.** For any continuous trilinear map
`T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ H) ℝ`,
`∫ m, T (fun _ ↦ m - mBar) ∂(hilbertGaussian mBar C) = 0`. -/
theorem integral_trilinear_sub_hilbertGaussian (mBar : H) (C : H →L[ℝ] H)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ H) ℝ) :
    ∫ m, T (fun _ : Fin 3 ↦ m - mBar) ∂(hilbertGaussian mBar C) = 0 := by
  let f : H → ℝ := fun m ↦ T (fun _ : Fin 3 ↦ m - mBar)
  have hmeas : Measurable (fun m : H ↦ (2 : ℝ) • mBar - m) := by fun_prop
  have hf_cont : Continuous f := by
    have hpi : Continuous (fun m : H ↦ (fun _ : Fin 3 ↦ m - mBar)) :=
      continuous_pi fun _ ↦ continuous_id.sub continuous_const
    exact T.cont.comp hpi
  have h_eq : ∫ m, f m ∂(hilbertGaussian mBar C) =
      ∫ m, f ((2 : ℝ) • mBar - m) ∂(hilbertGaussian mBar C) := by
    conv_lhs => rw [← hilbertGaussian_map_reflect mBar C]
    exact integral_map hmeas.aemeasurable hf_cont.aestronglyMeasurable
  have h_odd (m : H) : f ((2 : ℝ) • mBar - m) = -f m := by
    have hdiff : (2 : ℝ) • mBar - m - mBar = -(m - mBar) := by
      rw [two_smul]; abel
    have hvec : (fun _ : Fin 3 ↦ (2 : ℝ) • mBar - m - mBar) =
        fun _ : Fin 3 ↦ (-1 : ℝ) • (m - mBar) := by
      ext _; rw [hdiff, neg_one_smul]
    simp only [f, hvec]
    rw [T.map_smul_univ]
    norm_num
  have h_neg : ∫ m, f m ∂(hilbertGaussian mBar C) = -∫ m, f m ∂(hilbertGaussian mBar C) := by
    calc ∫ m, f m ∂(hilbertGaussian mBar C)
        = ∫ m, f ((2 : ℝ) • mBar - m) ∂(hilbertGaussian mBar C) := h_eq
      _ = ∫ m, -f m ∂(hilbertGaussian mBar C) := integral_congr_ae (ae_of_all _ h_odd)
      _ = -∫ m, f m ∂(hilbertGaussian mBar C) := integral_neg f
  linarith

/-- **Third-order Gaussian Taylor expectation (operator form).** Since the centered cubic Gaussian
moment vanishes, `∫ m, taylorPoly φ mBar 3 m ∂μ = φ mBar + (1 / 2) * (C.comp H_φ).operatorTrace`.
-/
theorem integral_taylorPoly_three_hilbertGaussian (φ : H → ℝ) (mBar : H) {C : H →L[ℝ] H}
    (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    {H_φ : H →L[ℝ] H} (hH : ∀ x y : H, ⟪H_φ x, y⟫_ℝ = iteratedFDeriv ℝ 2 φ mBar ![x, y]) :
    ∫ m, taylorPoly φ mBar 3 m ∂(hilbertGaussian mBar C) =
      φ mBar + (1 / 2 : ℝ) * (C.comp H_φ).operatorTrace := by
  let μ : Measure H := hilbertGaussian mBar C
  have hLp3 : MemLp id 3 μ := IsGaussian.memLp_id μ 3 (by simp)
  have hsub3 : MemLp (fun m : H ↦ m - mBar) 3 μ := hLp3.sub (memLp_const mBar)
  have hsub1 : Integrable (fun m : H ↦ m - mBar) μ :=
    (IsGaussian.integrable_id (μ := μ)).sub (integrable_const mBar)
  have h2_int : Integrable (fun m : H ↦ taylorPoly φ mBar 2 m) μ := by
    have hquad_eq (m : H) :
        iteratedFDeriv ℝ 2 φ mBar (fun _ : Fin 2 ↦ m - mBar) =
          ⟪H_φ (m - mBar), m - mBar⟫_ℝ := by
      have hvec : (fun _ : Fin 2 ↦ m - mBar) = ![m - mBar, m - mBar] := by
        ext i; fin_cases i <;> rfl
      rw [hvec, ← hH]
    simp_rw [taylorPoly_two, hquad_eq]
    exact ((integrable_const (φ mBar)).add ((fderiv ℝ φ mBar).integrable_comp hsub1)).add
      ((integrable_inner_apply_sub_hilbertGaussian mBar C H_φ).const_mul (1 / 2))
  have h3_int : Integrable
      (fun m : H ↦ (1 / 6 : ℝ) * iteratedFDeriv ℝ 3 φ mBar (fun _ : Fin 3 ↦ m - mBar)) μ := by
    let T := iteratedFDeriv ℝ 3 φ mBar
    have hT_cont : Continuous (fun m : H ↦ T (fun _ : Fin 3 ↦ m - mBar)) :=
      T.cont.comp (continuous_pi fun _ ↦ continuous_id.sub continuous_const)
    have hdom : Integrable (fun m : H ↦ ‖T‖ * ‖m - mBar‖ ^ 3) μ :=
      (hsub3.integrable_norm_pow (by norm_num)).const_mul ‖T‖
    have hT_int : Integrable (fun m : H ↦ T (fun _ : Fin 3 ↦ m - mBar)) μ :=
      hdom.mono' hT_cont.aestronglyMeasurable (ae_of_all _ fun m ↦ by
        refine (T.le_opNorm (fun _ : Fin 3 ↦ m - mBar)).trans_eq ?_
        simp [pow_succ])
    exact hT_int.const_mul (1 / 6)
  simp_rw [taylorPoly_three]
  rw [integral_add h2_int h3_int, integral_const_mul,
    integral_trilinear_sub_hilbertGaussian mBar C (iteratedFDeriv ℝ 3 φ mBar), mul_zero, add_zero,
    integral_taylorPoly_two_hilbertGaussian φ mBar hpos htc hH]

/-- **Third-order Gaussian Taylor expectation (covariance-preconditioned form).** For any
self-adjoint square root `C_half : H →L[ℝ] H` with `C_half.comp C_half = C`,
`∫ m, taylorPoly φ mBar 3 m ∂μ = φ mBar + (1 / 2) * (C_half.comp (H_φ.comp C_half)).operatorTrace`.
-/
theorem integral_taylorPoly_three_hilbertGaussian_sqrt (φ : H → ℝ) (mBar : H)
    {C C_half : H →L[ℝ] H} (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hsa : IsSelfAdjoint C_half) (hsqrt : C_half.comp C_half = C)
    {H_φ : H →L[ℝ] H} (hH : ∀ x y : H, ⟪H_φ x, y⟫_ℝ = iteratedFDeriv ℝ 2 φ mBar ![x, y]) :
    ∫ m, taylorPoly φ mBar 3 m ∂(hilbertGaussian mBar C) =
      φ mBar + (1 / 2 : ℝ) * (C_half.comp (H_φ.comp C_half)).operatorTrace := by
  rw [integral_taylorPoly_three_hilbertGaussian φ mBar hpos htc hH,
    operatorTrace_comp_eq_sqrt_conj htc hsa hsqrt H_φ]

end GaussianTaylorExpectation

/-! ### 5. Low-rank generalized eigenpair approximation -/

section LowRank

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- Generalized eigenpair `(lam, ψ)` of `(H, Cinv)` on a Banach space `M`:
`H ψ = lam • Cinv ψ` in `StrongDual ℝ M`. -/
def IsGenEigenpair (H Cinv : M →L[ℝ] StrongDual ℝ M) (lam : ℝ) (ψ : M) : Prop :=
  H ψ = lam • Cinv ψ

theorem isGenEigenpair_def (H Cinv : M →L[ℝ] StrongDual ℝ M) (lam : ℝ) (ψ : M) :
    IsGenEigenpair H Cinv lam ψ ↔ H ψ = lam • Cinv ψ := Iff.rfl

@[simp, grind =]
theorem isGenEigenpair_iff {H Cinv : M →L[ℝ] StrongDual ℝ M} {lam : ℝ} {ψ : M} :
    IsGenEigenpair H Cinv lam ψ ↔ H ψ = lam • Cinv ψ := Iff.rfl

/-- `C⁻¹`-orthonormality of a finite family `ψ : Fin N → M`:
`Cinv (ψ j) (ψ i) = if i = j then 1 else 0` for all `i, j : Fin N`. -/
def IsCInvOrthonormal {N : ℕ} (Cinv : M →L[ℝ] StrongDual ℝ M) (ψ : Fin N → M) : Prop :=
  ∀ i j : Fin N, Cinv (ψ j) (ψ i) = if i = j then 1 else 0

theorem isCInvOrthonormal_def {N : ℕ} (Cinv : M →L[ℝ] StrongDual ℝ M) (ψ : Fin N → M) :
    IsCInvOrthonormal Cinv ψ ↔ ∀ i j : Fin N, Cinv (ψ j) (ψ i) = if i = j then 1 else 0 :=
  Iff.rfl

@[simp, grind =]
theorem isCInvOrthonormal_iff {N : ℕ} {Cinv : M →L[ℝ] StrongDual ℝ M} {ψ : Fin N → M} :
    IsCInvOrthonormal Cinv ψ ↔ ∀ i j : Fin N, Cinv (ψ j) (ψ i) = if i = j then 1 else 0 :=
  Iff.rfl

/-- Low-rank quadratic Taylor approximation `T_2^{LR}`:
`f0 + g (m - mBar) + (1 / 2) * ∑ n : Fin N, lam n * (Cinv (ψ n) (m - mBar)) ^ 2`. -/
noncomputable def taylorLowRankQuad {N : ℕ} (f0 : ℝ) (g : StrongDual ℝ M)
    (Cinv : M →L[ℝ] StrongDual ℝ M) (lam : Fin N → ℝ) (ψ : Fin N → M) (mBar m : M) : ℝ :=
  f0 + g (m - mBar) + (1 / 2 : ℝ) * ∑ n : Fin N, lam n * (Cinv (ψ n) (m - mBar)) ^ 2

theorem taylorLowRankQuad_def {N : ℕ} (f0 : ℝ) (g : StrongDual ℝ M)
    (Cinv : M →L[ℝ] StrongDual ℝ M) (lam : Fin N → ℝ) (ψ : Fin N → M) (mBar m : M) :
    taylorLowRankQuad f0 g Cinv lam ψ mBar m =
      f0 + g (m - mBar) + (1 / 2 : ℝ) * ∑ n : Fin N, lam n * (Cinv (ψ n) (m - mBar)) ^ 2 := by rfl

@[simp]
theorem taylorLowRankQuad_self {N : ℕ} (f0 : ℝ) (g : StrongDual ℝ M)
    (Cinv : M →L[ℝ] StrongDual ℝ M) (lam : Fin N → ℝ) (ψ : Fin N → M) (mBar : M) :
    taylorLowRankQuad f0 g Cinv lam ψ mBar mBar = f0 := by
  simp [taylorLowRankQuad_def]

/-- **Orthogonality of generalized eigenvectors with distinct eigenvalues.** If `H` and `Cinv`
define symmetric bilinear pairings and `(lam₁, ψ₁)`, `(lam₂, ψ₂)` are generalized eigenpairs of
`(H, Cinv)` with `lam₁ ≠ lam₂`, then `Cinv ψ₂ ψ₁ = 0`. -/
theorem cInv_ortho_of_isGenEigenpair_ne {H Cinv : M →L[ℝ] StrongDual ℝ M}
    (hH : ∀ u v, H u v = H v u) (hC : ∀ u v, Cinv u v = Cinv v u)
    {lam₁ lam₂ : ℝ} {ψ₁ ψ₂ : M} (h₁ : IsGenEigenpair H Cinv lam₁ ψ₁)
    (h₂ : IsGenEigenpair H Cinv lam₂ ψ₂) (hne : lam₁ ≠ lam₂) :
    Cinv ψ₂ ψ₁ = 0 := by
  have heq₁ : H ψ₁ ψ₂ = lam₁ * Cinv ψ₁ ψ₂ := by
    rw [isGenEigenpair_iff] at h₁; simp [h₁]
  have heq₂ : H ψ₂ ψ₁ = lam₂ * Cinv ψ₂ ψ₁ := by
    rw [isGenEigenpair_iff] at h₂; simp [h₂]
  have hmul : (lam₁ - lam₂) * Cinv ψ₂ ψ₁ = 0 := by
    rw [sub_mul, ← hC ψ₁ ψ₂, ← heq₁, hH ψ₁ ψ₂, hC ψ₁ ψ₂, heq₂, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

end LowRank

section LowRankHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Hilbert-space equivalence between generalized eigenpairs and preconditioned eigenpairs.**
Let `H_op : H →L[ℝ] H` be a bounded operator and `C_half : H ≃L[ℝ] H` an invertible bounded
operator with `C_inv := C_half.symm.toContinuousLinearMap ∘L C_half.symm.toContinuousLinearMap`.
Under the Riesz identification `toDual ℝ H`, `(lam, ψ)` is a generalized eigenpair of
`(toDual ∘ H_op, toDual ∘ C_inv)` if and only if `u := C_half.symm ψ` is an eigenvector of the
covariance-preconditioned operator `C_half ∘L H_op ∘L C_half` with eigenvalue `lam`. -/
theorem isGenEigenpair_iff_preconditioned (H_op : H →L[ℝ] H) (C_half : H ≃L[ℝ] H)
    (lam : ℝ) (ψ : H) :
    IsGenEigenpair
        ((InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap.comp H_op)
        ((InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((C_half.symm : H →L[ℝ] H).comp (C_half.symm : H →L[ℝ] H)))
        lam ψ ↔
      ((C_half : H →L[ℝ] H).comp (H_op.comp (C_half : H →L[ℝ] H))) (C_half.symm ψ) =
        lam • C_half.symm ψ := by
  rw [isGenEigenpair_iff]
  constructor
  · intro h
    have h' : H_op ψ = lam • C_half.symm (C_half.symm ψ) := by
      apply (InnerProductSpace.toDual ℝ H).injective
      simpa [map_smul] using h
    calc ((C_half : H →L[ℝ] H).comp (H_op.comp (C_half : H →L[ℝ] H))) (C_half.symm ψ)
        = C_half (H_op (C_half (C_half.symm ψ))) := rfl
      _ = C_half (H_op ψ) := by simp
      _ = C_half (lam • C_half.symm (C_half.symm ψ)) := by rw [h']
      _ = lam • C_half (C_half.symm (C_half.symm ψ)) := map_smul C_half _ _
      _ = lam • C_half.symm ψ := by simp
  · intro h
    have h' : H_op ψ = lam • C_half.symm (C_half.symm ψ) := by
      have h1 : C_half (H_op ψ) = lam • C_half.symm ψ := by simpa using h
      have h2 := congrArg C_half.symm h1
      simpa [map_smul] using h2
    ext v
    change ⟪H_op ψ, v⟫_ℝ = lam * ⟪C_half.symm (C_half.symm ψ), v⟫_ℝ
    rw [h', inner_smul_left, RCLike.conj_to_real]

/-- **Equivalence between `C⁻¹`-orthonormality and standard Hilbert orthonormality under
`C_half.symm`.** For a self-adjoint invertible `C_half : H ≃L[ℝ] H`, a family `ψ : Fin N → H` is
`C⁻¹`-orthonormal if and only if `i ↦ C_half.symm (ψ i)` is orthonormal in `H`. -/
theorem isCInvOrthonormal_iff_preconditioned_orthonormal {N : ℕ} (C_half : H ≃L[ℝ] H)
    (hC_sa : IsSelfAdjoint (C_half : H →L[ℝ] H)) (ψ : Fin N → H) :
    IsCInvOrthonormal
        ((InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((C_half.symm : H →L[ℝ] H).comp (C_half.symm : H →L[ℝ] H))) ψ ↔
      Orthonormal ℝ (fun i : Fin N ↦ C_half.symm (ψ i)) := by
  have hsym_inv (x y : H) : ⟪C_half.symm x, y⟫_ℝ = ⟪x, C_half.symm y⟫_ℝ := by
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hC_sa
    have h1 := hsym (C_half.symm x) (C_half.symm y)
    simpa using h1.symm
  have hpair (i j : Fin N) :
      ((InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((C_half.symm : H →L[ℝ] H).comp (C_half.symm : H →L[ℝ] H))) (ψ j) (ψ i) =
      ⟪C_half.symm (ψ i), C_half.symm (ψ j)⟫_ℝ := by
    change ⟪C_half.symm (C_half.symm (ψ j)), ψ i⟫_ℝ = ⟪C_half.symm (ψ i), C_half.symm (ψ j)⟫_ℝ
    rw [hsym_inv (C_half.symm (ψ j)) (ψ i), real_inner_comm]
  rw [isCInvOrthonormal_iff, orthonormal_iff_ite]
  exact forall₂_congr fun i j ↦ by rw [hpair]

/-- **Infinite-dimensional spectral trace formula.** If `T : H →L[ℝ] H` is trace-class on a
complete real Hilbert space `H` and diagonalized by a Hilbert basis `b : HilbertBasis ι ℝ H` with
eigenvalues `lam : ι → ℝ` (`∀ i, T (b i) = lam i • b i`), then `lam` is summable and
`T.operatorTrace = ∑' i, lam i`. -/
theorem operatorTrace_eq_tsum_eigenvalues_of_hilbertBasis {ι : Type*} {T : H →L[ℝ] H}
    (htc : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (heig : ∀ i : ι, T (b i) = lam i • b i) :
    Summable lam ∧ T.operatorTrace = ∑' i : ι, lam i := by
  have hinner (i : ι) : ⟪b i, T (b i)⟫_ℝ = lam i := by
    rw [heig i, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
  have hsum : Summable lam := .of_norm <|
    (summable_norm_inner_apply_of_mem_traceClass htc b).congr fun i ↦ by rw [hinner i]
  refine ⟨hsum, ?_⟩
  rw [← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass htc b]
  exact tsum_congr hinner

end LowRankHilbert

end Papers.arxiv_2011_09985
