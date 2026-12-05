module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peng Chen and Omar Ghattas, "Taylor approximation for chance constrained optimization problems
governed by partial differential equations with high-dimensional random parameters",
arXiv:2011.09985 (v1), https://arxiv.org/abs/2011.09985v1. Original paper copyright (c) 2020 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.PDE.NeumannSemigroup.Basic
public import PaperLib.Analysis.Spectral.NeumannSpectrum.ConvexCounting
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Papers.arxiv_2011_09985.CostGradient
public import Papers.arxiv_2011_09985.DarcyFlow
public import Papers.arxiv_2011_09985.RandomizedEigen
public import Papers.arxiv_2011_09985.SmoothingPenalty
public import TauCeti.Analysis.Sobolev.W1p.Restriction

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Darcy Flow Optimization Benchmark, Elliptic Matérn Prior, and Method Bridges

Optimization functionals, elliptic Matérn covariance operator, continuous parameter-to-state
bridges, and concrete numerical benchmark verification from Section 5 of Peng Chen and Omar
Ghattas (`arXiv:2011.09985v1`) under standard Lean axioms.

## Main declarations

* `darcyObjective`, `darcyPenalty`, `darcyROIValueL`, `darcyConstraint`, `darcyConstraintDeriv`,
  `darcyConstraintDeriv₂`: target extraction objective `q(z) = L⁻¹ ∑_ℓ (z_ℓ - z̄_ℓ)²`, Tikhonov
  regularization `P(z) = (η / 2) ‖z‖²`, restriction `H¹₀(D) →L[ℝ] L²(D_o)`, aquifer pressure
  constraint `f(u) = ∫_{D_o} u(x)² dx - f_c`, convexity, and first/second Fréchet derivatives.
* `maternEllipticForm`, `isCoercive_maternEllipticForm`, `maternInverseW1p`, `maternInverseOp`,
  `isCompactOperator_maternInverseOp`, `isPositive_maternInverseOp`, `maternCovOp`,
  `isCompactOperator_maternCovOp`, `isPositive_maternCovOp`, `matern_sample_iff`:
  homogeneous-Neumann elliptic bilinear form `a_cov(u, v) = ∫_D (η ⟪∇u, ∇v⟫ + δ u v) dx` on
  `H¹(D)`, `L²(D) → H¹(D)` weak Neumann resolvent `maternInverseW1p`, compact injective
  self-adjoint positive `L²(D)` resolvent `maternInverseOp = (-η Δ + δ I)⁻¹` built on
  `TauCeti.PDE.neumannResolventL2`, elliptic Matérn covariance
  `C = (-η Δ + δ I)⁻² = maternInverseOp ∘L maternInverseOp` on `L²(D)`, and white-noise PDE
  sampling characterization around mean `mBar`.
* `darcyReducedConstraint`, `continuous_darcyWeakSolution_param`,
  `continuous_darcyWeakSolution_control`, `continuous_darcyReducedConstraint_param`,
  `continuous_darcyReducedConstraint_control`, `darcySAASmoothChanceGap`,
  `continuous_darcySAASmoothChanceGap`, `darcyCostFunctional`, `darcyCostFunctional_eq`,
  `darcyChanceFeasible_iff_isMeasureJCCFeasible`, `darcyIsPDEChanceOptMinimizer_iff`: wiring of
  the Darcy benchmark to `reducedMap`, `costFunctional`, `chanceFeasibleSet`,
  `IsPDEChanceOptMinimizer`, and `ChanceConstrained.IsMeasureJCCFeasible`.
* `darcyPaperWells`, `darcyBetaSchedule`, `darcyGammaSchedule`, `darcyPaperBenchmark_wellPosed`,
  `darcyPaperContinuationSchedule`, `darcyPaperExteriorPenalty_convergence`,
  `darcyPaperExteriorPenalty_concrete_convergence`: `5 × 5` well grid in `D = (0, 1)²` (`L = 25`),
  joint well-posedness at the benchmark parameters (`μ = 1`, `ε = 1/10`, `η_reg = 10⁻⁵`, `f_c = 2`,
  `α = 1/20`, `z_min = 0`, `z_max = 36`, `z̄_ℓ = 18`, `η_cov = 1/10`, `δ_cov = 10`) including strict
  constraint feasibility at `z = 0`, continuation schedule `(β_n, γ_n) = (2^{n+2}, 10^{n+2})` for
  `n = 1, 2, 3, 4`, concrete and abstract exterior-penalty cluster-point optimality, and both the
  nominal (`56`, speedup `2048 / 56 ∈ (36, 37)`) and Erratum 3 actual (`86`, speedup
  `2048 / 86 ∈ (23, 24)`) PDE solve counts.

## Source correspondence

* Target extraction objective `q(z)`, Tikhonov penalty `P(z)`, and aquifer pressure constraint
  `f(u)`: Section 5 (`sec:numerics`, `article.tex` lines 1034--1044).
* Elliptic Matérn covariance `C = (-η Δ + δ I)⁻²` (`eq:cov`) and homogeneous-Neumann white-noise
  sampling equation `-η Δ m + δ m = Ẇ`: Section 5 (`article.tex` lines 1053--1061).
* Benchmark parameters (`L = 25`, `[z_min, z_max] = [0, 36]`, `z̄ = (18, …, 18)`, `ε = 0.1`,
  `μ = 1`, `η = 10⁻⁵`, `f_c = 2`, `α = 0.05`, `η_cov = 0.1`, `δ_cov = 10`), four-step continuation
  schedule `(β, γ) = (2^{n+2}, 10^{n+2})`, `1024`-sample SAA vs nominal `56` (actual `86`) PDE
  solves: Section 5 (`article.tex` lines 1014--1044, 1061, 1071, 1076--1077, 1105, 1115).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2011_09985

open Filter MeasureTheory Set TopologicalSpace BoundedContinuousFunction ContinuousLinearMap
open scoped ENNReal InnerProductSpace Matrix Topology

attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p
  TauCeti.PDE.instNormedSpaceW1p

/-- Canonical Borel measurable-space instance on `darcyDomain →ᵇ ℝ`. -/
scoped instance instMeasurableSpaceDarcyParam : MeasurableSpace (darcyDomain →ᵇ ℝ) :=
  borel (darcyDomain →ᵇ ℝ)

/-- Canonical `BorelSpace` instance on `darcyDomain →ᵇ ℝ`. -/
scoped instance instBorelSpaceDarcyParam : BorelSpace (darcyDomain →ᵇ ℝ) := ⟨rfl⟩

/-! ### 1. Darcy objective `q(z)`, Tikhonov regularization `P(z)`, and pressure constraint `f(u)` -/

/-- Target groundwater extraction objective `q(z) = L⁻¹ ∑_ℓ (z_ℓ - z̄_ℓ)²`. -/
def darcyObjective {L : ℕ} (zBar z : EuclideanSpace ℝ (Fin L)) : ℝ :=
  (L : ℝ)⁻¹ * ∑ l : Fin L, (z l - zBar l) ^ 2

theorem darcyObjective_def {L : ℕ} (zBar z : EuclideanSpace ℝ (Fin L)) :
    darcyObjective zBar z = (L : ℝ)⁻¹ * ∑ l : Fin L, (z l - zBar l) ^ 2 := by rfl

/-- `darcyObjective` rewritten in terms of the squared Euclidean norm `L⁻¹ ‖z - z̄‖²`. -/
theorem darcyObjective_eq_inv_mul_norm_sq {L : ℕ} (zBar z : EuclideanSpace ℝ (Fin L)) :
    darcyObjective zBar z = (L : ℝ)⁻¹ * ‖z - zBar‖ ^ 2 := by
  rw [darcyObjective_def, EuclideanSpace.norm_sq_eq]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

/-- `darcyObjective` vanishes at the target extraction rate `z = z̄`. -/
@[simp] theorem darcyObjective_self {L : ℕ} (zBar : EuclideanSpace ℝ (Fin L)) :
    darcyObjective zBar zBar = 0 := by simp [darcyObjective_def]

/-- `darcyObjective` is everywhere nonnegative. -/
theorem darcyObjective_nonneg {L : ℕ} (zBar z : EuclideanSpace ℝ (Fin L)) :
    0 ≤ darcyObjective zBar z := by rw [darcyObjective_eq_inv_mul_norm_sq]; positivity

/-- Tikhonov extraction cost regularization `P(z) = (η / 2) ‖z‖²`. -/
def darcyPenalty (η : ℝ) {L : ℕ} (z : EuclideanSpace ℝ (Fin L)) : ℝ := (η / 2) * ‖z‖ ^ 2

theorem darcyPenalty_def (η : ℝ) {L : ℕ} (z : EuclideanSpace ℝ (Fin L)) :
    darcyPenalty η z = (η / 2) * ‖z‖ ^ 2 := by rfl

/-- `darcyPenalty` vanishes at zero extraction `z = 0`. -/
@[simp] theorem darcyPenalty_zero (η : ℝ) {L : ℕ} :
    darcyPenalty η (0 : EuclideanSpace ℝ (Fin L)) = 0 := by simp [darcyPenalty_def]

/-- `darcyPenalty η` is nonnegative whenever `0 ≤ η`. -/
theorem darcyPenalty_nonneg {η : ℝ} (hη : 0 ≤ η) {L : ℕ} (z : EuclideanSpace ℝ (Fin L)) :
    0 ≤ darcyPenalty η z := by rw [darcyPenalty_def]; exact mul_nonneg (by linarith) (sq_nonneg _)

/-- Continuous linear map restricting the `L²(D)` value of `u ∈ H¹₀(D)` to `L²(D_o)`. -/
def darcyROIValueL :
    TauCeti.W1p0 volume darcyDomainOpens 2 →L[ℝ] Lp ℝ 2 (volume.restrict darcyROI) :=
  (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) (by simp)
    (by rw [coe_darcyROIOpens, one_smul])).comp
    ((TauCeti.W1p.valueL (mu := volume) (Omega := darcyROIOpens) (p := 2)).comp
      ((TauCeti.W1p.restrictL darcyROIOpens_le_darcyDomainOpens).comp
        (TauCeti.w1p0Submodule volume darcyDomainOpens 2).toSubmodule.subtypeL))

theorem darcyROIValueL_def :
    darcyROIValueL =
      (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) (by simp)
        (by rw [coe_darcyROIOpens, one_smul])).comp
        ((TauCeti.W1p.valueL (mu := volume) (Omega := darcyROIOpens) (p := 2)).comp
          ((TauCeti.W1p.restrictL darcyROIOpens_le_darcyDomainOpens).comp
            (TauCeti.w1p0Submodule volume darcyDomainOpens 2).toSubmodule.subtypeL)) := by rfl

/-- Evaluation formula for `darcyROIValueL` via Sobolev restriction `TauCeti.W1p.restrictL`. -/
theorem darcyROIValueL_apply (u : TauCeti.W1p0 volume darcyDomainOpens 2) :
    darcyROIValueL u =
      Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) (by simp)
        (by rw [coe_darcyROIOpens, one_smul])
        (TauCeti.W1p.value (TauCeti.W1p.restrictL darcyROIOpens_le_darcyDomainOpens
          (u : TauCeti.W1p volume darcyDomainOpens 2))) := by
  simp only [darcyROIValueL_def, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    TauCeti.W1p.valueL_apply]

/-- `darcyROIValueL u` agrees almost everywhere on `D_o` with `TauCeti.W1p.value u`. -/
theorem darcyROIValueL_ae_eq (u : TauCeti.W1p0 volume darcyDomainOpens 2) :
    (darcyROIValueL u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict darcyROI]
      TauCeti.W1p.value (u : TauCeti.W1p volume darcyDomainOpens 2) := by
  rw [darcyROIValueL_apply]
  have h1 := Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) (by simp)
    (by rw [coe_darcyROIOpens, one_smul])
    (TauCeti.W1p.value (TauCeti.W1p.restrictL darcyROIOpens_le_darcyDomainOpens
      (u : TauCeti.W1p volume darcyDomainOpens 2)))
  have h2 := TauCeti.W1p.value_restrictL_ae darcyROIOpens_le_darcyDomainOpens
    (u : TauCeti.W1p volume darcyDomainOpens 2)
  have hμ_eq : volume.restrict (darcyROIOpens : Set (EuclideanSpace ℝ (Fin 2))) =
      volume.restrict darcyROI := by rw [coe_darcyROIOpens]
  exact h1.trans (hμ_eq ▸ h2)

private theorem inner_lp_roi_eq (f g : Lp ℝ 2 (volume.restrict darcyROI)) :
    ⟪f, g⟫_ℝ = ∫ x in darcyROI, f x * g x := by
  rw [L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

/-- Aquifer pressure constraint `f(u) = ∫_{D_o} u(x)² dx - f_c` on `H¹₀(D)`. -/
def darcyConstraint (f_c : ℝ) (u : TauCeti.W1p0 volume darcyDomainOpens 2) : ℝ :=
  (∫ x in darcyROI, (TauCeti.W1p.value (u : TauCeti.W1p volume darcyDomainOpens 2) x) ^ 2) - f_c

theorem darcyConstraint_def (f_c : ℝ) (u : TauCeti.W1p0 volume darcyDomainOpens 2) :
    darcyConstraint f_c u =
      (∫ x in darcyROI, (TauCeti.W1p.value (u : TauCeti.W1p volume darcyDomainOpens 2) x) ^ 2) -
        f_c := by rfl

/-- `darcyConstraint` rewritten in terms of `‖darcyROIValueL u‖² - f_c`. -/
theorem darcyConstraint_eq_norm_sq_sub (f_c : ℝ) (u : TauCeti.W1p0 volume darcyDomainOpens 2) :
    darcyConstraint f_c u = ‖darcyROIValueL u‖ ^ 2 - f_c := by
  rw [darcyConstraint_def, ← Lp.integral_norm_sq_eq_norm_sq (darcyROIValueL u)]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [darcyROIValueL_ae_eq u] with x hx
  rw [Real.norm_eq_abs, sq_abs, hx]

/-- At zero pressure `u = 0`, `darcyConstraint f_c 0 = -f_c`. -/
@[simp] theorem darcyConstraint_zero (f_c : ℝ) :
    darcyConstraint f_c (0 : TauCeti.W1p0 volume darcyDomainOpens 2) = -f_c := by
  rw [darcyConstraint_eq_norm_sq_sub, map_zero, norm_zero, zero_pow two_ne_zero, zero_sub]

/-- Exact Fréchet derivative of `darcyObjective`: `D q(z)[z̃] = (2 / L) ⟪z - z̄, z̃⟫`. -/
theorem hasFDerivAt_darcyObjective {L : ℕ} (zBar z : EuclideanSpace ℝ (Fin L)) :
    HasFDerivAt (darcyObjective zBar) ((2 * (L : ℝ)⁻¹) • innerSL ℝ (z - zBar)) z := by
  rw [funext (darcyObjective_eq_inv_mul_norm_sq zBar)]
  have hsub : HasFDerivAt (fun z' : EuclideanSpace ℝ (Fin L) => z' - zBar)
      (ContinuousLinearMap.id ℝ _) z := (hasFDerivAt_id z).sub_const zBar
  convert hsub.norm_sq.const_mul (L : ℝ)⁻¹ using 1; ext w
  simp only [smul_apply, ContinuousLinearMap.comp_id, nsmul_eq_mul, smul_eq_mul,
    innerSL_apply_apply, Nat.cast_ofNat]
  ring

/-- `darcyObjective zBar` is continuous on `ℝ^L`. -/
theorem continuous_darcyObjective {L : ℕ} (zBar : EuclideanSpace ℝ (Fin L)) :
    Continuous (darcyObjective zBar) :=
  continuous_iff_continuousAt.mpr fun z => (hasFDerivAt_darcyObjective zBar z).continuousAt

/-- Exact Fréchet derivative of `darcyPenalty`: `D P(z)[z̃] = η ⟪z, z̃⟫`. -/
theorem hasFDerivAt_darcyPenalty (η : ℝ) {L : ℕ} (z : EuclideanSpace ℝ (Fin L)) :
    HasFDerivAt (darcyPenalty η) (η • innerSL ℝ z) z := by
  rw [funext (darcyPenalty_def η)]
  have hmul := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt (𝕜 := ℝ)).const_mul (η / 2)
  convert hmul using 1; ext w
  simp only [smul_apply, nsmul_eq_mul, smul_eq_mul, innerSL_apply_apply, Nat.cast_ofNat]; ring

/-- `darcyPenalty η` is continuous on `ℝ^L`. -/
theorem continuous_darcyPenalty (η : ℝ) {L : ℕ} : Continuous (darcyPenalty η (L := L)) :=
  continuous_iff_continuousAt.mpr fun z => (hasFDerivAt_darcyPenalty η z).continuousAt

/-- First-order Fréchet derivative operator `D f(u)[ũ] = 2 ∫_{D_o} u(x) ũ(x) dx`. -/
def darcyConstraintDeriv (u : TauCeti.W1p0 volume darcyDomainOpens 2) :
    TauCeti.W1p0 volume darcyDomainOpens 2 →L[ℝ] ℝ :=
  (2 : ℝ) • (innerSL ℝ (darcyROIValueL u)).comp darcyROIValueL

theorem darcyConstraintDeriv_def (u : TauCeti.W1p0 volume darcyDomainOpens 2) :
    darcyConstraintDeriv u = (2 : ℝ) • (innerSL ℝ (darcyROIValueL u)).comp darcyROIValueL := by rfl

/-- Integral evaluation formula for `darcyConstraintDeriv u ũ = 2 ∫_{D_o} u(x) ũ(x) dx`. -/
@[simp] theorem darcyConstraintDeriv_apply (u du : TauCeti.W1p0 volume darcyDomainOpens 2) :
    darcyConstraintDeriv u du =
      2 * ∫ x in darcyROI,
        TauCeti.W1p.value (u : TauCeti.W1p volume darcyDomainOpens 2) x *
        TauCeti.W1p.value (du : TauCeti.W1p volume darcyDomainOpens 2) x := by
  have h1 : darcyConstraintDeriv u du = 2 * ⟪darcyROIValueL u, darcyROIValueL du⟫_ℝ := rfl
  rw [h1, inner_lp_roi_eq]; congr 1; refine integral_congr_ae ?_
  filter_upwards [darcyROIValueL_ae_eq u, darcyROIValueL_ae_eq du] with x hu hdu; rw [hu, hdu]

/-- Second-order Fréchet derivative operator `D² f(u)[u₁, u₂] = 2 ∫_{D_o} u₁(x) u₂(x) dx`. -/
def darcyConstraintDeriv₂ :
    TauCeti.W1p0 volume darcyDomainOpens 2 →L[ℝ]
      TauCeti.W1p0 volume darcyDomainOpens 2 →L[ℝ] ℝ :=
  (2 : ℝ) • (innerSL ℝ (E := Lp ℝ 2 (volume.restrict darcyROI))).bilinearComp
    darcyROIValueL darcyROIValueL

theorem darcyConstraintDeriv₂_def :
    darcyConstraintDeriv₂ =
      (2 : ℝ) • (innerSL ℝ (E := Lp ℝ 2 (volume.restrict darcyROI))).bilinearComp
        darcyROIValueL darcyROIValueL := by rfl

/-- Integral evaluation formula for `darcyConstraintDeriv₂ u₁ u₂ = 2 ∫_{D_o} u₁(x) u₂(x) dx`. -/
@[simp] theorem darcyConstraintDeriv₂_apply (u₁ u₂ : TauCeti.W1p0 volume darcyDomainOpens 2) :
    darcyConstraintDeriv₂ u₁ u₂ =
      2 * ∫ x in darcyROI,
        TauCeti.W1p.value (u₁ : TauCeti.W1p volume darcyDomainOpens 2) x *
        TauCeti.W1p.value (u₂ : TauCeti.W1p volume darcyDomainOpens 2) x := by
  have h1 : darcyConstraintDeriv₂ u₁ u₂ = 2 * ⟪darcyROIValueL u₁, darcyROIValueL u₂⟫_ℝ := rfl
  rw [h1, inner_lp_roi_eq]; congr 1; refine integral_congr_ae ?_
  filter_upwards [darcyROIValueL_ae_eq u₁, darcyROIValueL_ae_eq u₂] with x h1 h2; rw [h1, h2]

/-- Exact first-order Fréchet derivative of `darcyConstraint f_c` at `u ∈ H¹₀(D)`. -/
theorem hasFDerivAt_darcyConstraint (f_c : ℝ) (u : TauCeti.W1p0 volume darcyDomainOpens 2) :
    HasFDerivAt (darcyConstraint f_c) (darcyConstraintDeriv u) u := by
  rw [funext (darcyConstraint_eq_norm_sq_sub f_c), darcyConstraintDeriv_def]
  have hsq : HasFDerivAt (fun y : Lp ℝ 2 (volume.restrict darcyROI) => ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (darcyROIValueL u)) (darcyROIValueL u) := by
    convert (hasStrictFDerivAt_norm_sq (darcyROIValueL u)).hasFDerivAt (𝕜 := ℝ) using 1
    ext w; simp [nsmul_eq_mul, smul_eq_mul]
  exact (hsq.comp u darcyROIValueL.hasFDerivAt).sub_const f_c

/-- `darcyConstraint f_c` is continuous on `H¹₀(D)`. -/
theorem continuous_darcyConstraint (f_c : ℝ) : Continuous (darcyConstraint f_c) :=
  continuous_iff_continuousAt.mpr fun u => (hasFDerivAt_darcyConstraint f_c u).continuousAt

private theorem hasFDerivAt_of_ext_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f₁ : E → (E →L[ℝ] F)) (f₂ : E →L[ℝ] (E →L[ℝ] F))
    (heq : ∀ w dw, f₁ w dw = f₂ w dw) (u : E) : HasFDerivAt f₁ f₂ u := by
  have hfun : f₁ = fun w => f₂ w := by ext w dw; exact heq w dw
  rw [hfun]; exact f₂.hasFDerivAt

/-- Exact second-order Fréchet derivative of `darcyConstraint` at `u ∈ H¹₀(D)`. -/
theorem hasFDerivAt_darcyConstraintDeriv (u : TauCeti.W1p0 volume darcyDomainOpens 2) :
    HasFDerivAt darcyConstraintDeriv darcyConstraintDeriv₂ u :=
  hasFDerivAt_of_ext_eq darcyConstraintDeriv darcyConstraintDeriv₂ (fun _ _ => rfl) u

private theorem norm_sq_convex_comb {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
    (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq1 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 := by
    nlinarith [norm_nonneg (a • x + b • y), mul_nonneg ha (norm_nonneg x),
      mul_nonneg hb (norm_nonneg y)]
  have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 = a * b * (‖x‖ - ‖y‖) ^ 2 := by
    rw [← one_mul (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2), ← hab]; ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]

/-- `darcyObjective zBar` is convex on `ℝ^L`. -/
theorem convexOn_darcyObjective {L : ℕ} (zBar : EuclideanSpace ℝ (Fin L)) :
    ConvexOn ℝ Set.univ (darcyObjective zBar) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab => ?_⟩
  simp only [darcyObjective_eq_inv_mul_norm_sq, smul_eq_mul]
  have hrew : a • z₁ + b • z₂ - zBar = a • (z₁ - zBar) + b • (z₂ - zBar) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  rw [hrew]
  exact (mul_le_mul_of_nonneg_left (norm_sq_convex_comb (z₁ - zBar) (z₂ - zBar) ha hb hab)
    (by positivity)).trans_eq (by ring)

/-- `darcyPenalty η` is convex on `ℝ^L` whenever `0 ≤ η`. -/
theorem convexOn_darcyPenalty {η : ℝ} (hη : 0 ≤ η) {L : ℕ} :
    ConvexOn ℝ Set.univ (darcyPenalty η (L := L)) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab => ?_⟩
  simp only [darcyPenalty_def, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (norm_sq_convex_comb z₁ z₂ ha hb hab) (by linarith)).trans_eq
    (by ring)

/-- `darcyConstraint f_c` is convex on `H¹₀(D)` for every critical threshold `f_c : ℝ`. -/
theorem convexOn_darcyConstraint (f_c : ℝ) : ConvexOn ℝ Set.univ (darcyConstraint f_c) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab => ?_⟩
  simp only [darcyConstraint_eq_norm_sq_sub, map_add, map_smul, smul_eq_mul]
  have hnorm := norm_sq_convex_comb (darcyROIValueL u₁) (darcyROIValueL u₂) ha hb hab
  have hfc : f_c = a * f_c + b * f_c := by rw [← add_mul, hab, one_mul]
  linarith

/-! ### 2. Elliptic Matérn covariance operator `C = (-η Δ + δ I)⁻²` on `L²(D)` -/

/-- Essential boundedness of the constant elliptic Matérn operator coefficients
`a = η I₂`, `b = 0`, `c = δ` on `D`. -/
theorem memLp_maternEnergyIntegrand {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    MemLp (fun x => TauCeti.PDE.energyIntegrand
      ((fun _ : EuclideanSpace ℝ (Fin 2) => η • (1 : Matrix (Fin 2) (Fin 2) ℝ)) x)
      ((0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x)
      ((fun _ : EuclideanSpace ℝ (Fin 2) => δ) x)) ⊤
      (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hell := TauCeti.PDE.uniformlyEllipticOn_const_smul_one_self (n := Fin 2)
    (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2))) hη
  exact TauCeti.PDE.memLp_energyIntegrand_of_bounds (Omega := darcyDomainOpens) (beta := 0)
    (gamma := δ) hell.upper_nonneg aestronglyMeasurable_const aestronglyMeasurable_const
    aestronglyMeasurable_const (fun _ hx p q => hell.upper_bound hx p q)
    (fun _ _ => by simp) (fun _ _ => by simp [Real.norm_eq_abs, abs_of_pos hδ])

/-- The elliptic Matérn bilinear form `a_cov(u, v) = ∫_D (η ⟪∇ u, ∇ v⟫ + δ u v) dx` on `H¹(D)`
carrying the natural homogeneous Neumann boundary condition of `-η Δ m + δ m = Ẇ`. -/
def maternEllipticForm {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    TauCeti.W1p volume darcyDomainOpens 2 →L[ℝ]
      TauCeti.W1p volume darcyDomainOpens 2 →L[ℝ] ℝ :=
  TauCeti.PDE.energyFormH1L (a := fun _ => η • 1) (b := 0) (c := fun _ => δ)
    (memLp_maternEnergyIntegrand hη hδ)

theorem maternEllipticForm_def {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    maternEllipticForm hη hδ =
      TauCeti.PDE.energyFormH1L (a := fun _ => η • 1) (b := 0) (c := fun _ => δ)
        (memLp_maternEnergyIntegrand hη hδ) := by rfl

/-- Inner-product decomposition `maternEllipticForm hη hδ u v = η ⟪∇u, ∇v⟫_{L²} + δ ⟪u, v⟫_{L²}`. -/
theorem maternEllipticForm_apply_eq_inner {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (u v : TauCeti.W1p volume darcyDomainOpens 2) :
    maternEllipticForm hη hδ u v =
      η * ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient v⟫_ℝ +
      δ * ⟪TauCeti.W1p.value u, TauCeti.W1p.value v⟫_ℝ := by
  have heq : maternEllipticForm hη hδ u v =
      TauCeti.PDE.energyFormH1 (fun _ => η • 1) 0 (fun _ => δ) u v :=
    TauCeti.PDE.energyFormH1L_apply (memLp_maternEnergyIntegrand hη hδ) u v
  rw [heq, TauCeti.PDE.energyFormH1_def, L2.inner_def, L2.inner_def, ← integral_const_mul,
    ← integral_const_mul]
  have h1 : Integrable (fun x => η * ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ)
      (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (L2.integrable_inner (𝕜 := ℝ) (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient v)).const_mul η
  have h2 : Integrable (fun x => δ * ⟪TauCeti.W1p.value u x, TauCeti.W1p.value v x⟫_ℝ)
      (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (L2.integrable_inner (𝕜 := ℝ) (TauCeti.W1p.value u) (TauCeti.W1p.value v)).const_mul δ
  rw [← integral_add h1 h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply,
    TauCeti.PDE.matrixBilinearForm_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
    TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply, Pi.zero_apply, inner_zero_left,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_smul, smul_eq_mul,
    RCLike.inner_apply, conj_trivial]
  ring

/-- Identification of `maternEllipticForm hη hδ` with the scaled canonical Neumann form
`η * neumannForm D (δ / η)`. -/
theorem maternEllipticForm_eq_smul_neumannForm {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (u v : TauCeti.W1p volume darcyDomainOpens 2) :
    maternEllipticForm hη hδ u v =
      η * TauCeti.PDE.neumannForm darcyDomainOpens (δ / η) u v := by
  rw [maternEllipticForm_apply_eq_inner hη hδ, TauCeti.PDE.neumannForm_apply, mul_add, ← mul_assoc,
    mul_div_cancel₀ _ hη.ne']

/-- `maternEllipticForm` is symmetric on `H¹(D)`. -/
theorem maternEllipticForm_symm {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (u v : TauCeti.W1p volume darcyDomainOpens 2) :
    maternEllipticForm hη hδ u v = maternEllipticForm hη hδ v u := by
  rw [maternEllipticForm_eq_smul_neumannForm hη hδ,
    TauCeti.PDE.neumannForm_symm darcyDomainOpens (δ / η),
    ← maternEllipticForm_eq_smul_neumannForm hη hδ]

/-- `maternEllipticForm` is coercive on `H¹(D)` with explicit constant `min η δ > 0`. -/
theorem isCoercive_maternEllipticForm {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    IsCoercive (maternEllipticForm hη hδ) := by
  refine ⟨min η δ, lt_min hη hδ, fun u => ?_⟩
  have hmul : min η δ * ‖u‖ * ‖u‖ = min η δ * ‖u‖ ^ 2 := by ring
  rw [hmul, maternEllipticForm_apply_eq_inner, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u,
    mul_add]
  have h1 : min η δ * ‖TauCeti.W1p.gradient u‖ ^ 2 ≤ η * ‖TauCeti.W1p.gradient u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have h2 : min η δ * ‖TauCeti.W1p.value u‖ ^ 2 ≤ δ * ‖TauCeti.W1p.value u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  linarith

section MaternCovariance

private theorem convex_darcyDomain : Convex ℝ darcyDomain := by
  intro x hx y hy a b ha hb hab
  rw [mem_darcyDomain] at hx hy ⊢
  intro i
  have hxi := hx i
  have hyi := hy i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor
  · by_cases ha0 : a = 0
    · subst ha0; rw [zero_add] at hab; subst hab; simpa using hyi.1
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  · have : a * x i + b * y i < a * 1 + b * 1 := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_add] at hab; subst hab; linarith [hyi.2]
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · rw [add_zero] at hab; subst hab; linarith [hxi.2]
        · exact add_lt_add (mul_lt_mul_of_pos_left hxi.2 ha_pos)
            (mul_lt_mul_of_pos_left hyi.2 hb_pos)
    linarith

private theorem isBounded_darcyDomain : Bornology.IsBounded darcyDomain :=
  Metric.isBounded_ball.subset darcyDomain_subset_ball

/-- Rellich--Kondrachov compactness of `W^{1,2}(D) → L²(D)` on `D = (0, 1)²`. -/
theorem isCompactOperator_darcyValueL :
    IsCompactOperator (TauCeti.W1p.valueL (mu := volume) (Omega := darcyDomainOpens) (p := 2)) :=
  TauCeti.PDE.isCompactOperator_valueL_of_convex (n := 2) (by norm_num)
    (by rw [coe_darcyDomainOpens]; exact convex_darcyDomain)
    (by rw [coe_darcyDomainOpens]; exact isBounded_darcyDomain)

/-- Weak Neumann elliptic resolvent `A⁻¹_{H¹} : L²(D) →L[ℝ] H¹(D)` solving
`a_cov(A⁻¹_{H¹} f, v) = ⟪f, v⟫_{L²(D)}` for all `v ∈ H¹(D)`. -/
def maternInverseW1p {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    Lp ℝ 2 (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2)))) →L[ℝ]
      TauCeti.W1p volume darcyDomainOpens 2 :=
  η⁻¹ • TauCeti.PDE.neumannResolventW1p darcyDomainOpens (div_pos hδ hη)

theorem maternInverseW1p_def {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    maternInverseW1p hη hδ =
      η⁻¹ • TauCeti.PDE.neumannResolventW1p darcyDomainOpens (div_pos hδ hη) := by rfl

/-- Defining variational identity `a_cov(A⁻¹_{H¹} f, v) = ⟪f, v⟫_{L²(D)}`. -/
@[simp] theorem maternEllipticForm_maternInverseW1p {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (f : Lp ℝ 2 (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2)))))
    (v : TauCeti.W1p volume darcyDomainOpens 2) :
    maternEllipticForm hη hδ (maternInverseW1p hη hδ f) v = ⟪f, TauCeti.W1p.value v⟫_ℝ := by
  rw [maternInverseW1p_def, smul_apply, map_smul, smul_apply,
    maternEllipticForm_eq_smul_neumannForm hη hδ, smul_eq_mul,
    TauCeti.PDE.neumannForm_neumannResolventW1p, ← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul]

/-- The bounded `L²(D)` inverse operator `A⁻¹ = (-η Δ_N + δ I)⁻¹ : L²(D) →L[ℝ] L²(D)` built
from `TauCeti.PDE.neumannResolventL2`. -/
def maternInverseOp {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    Lp ℝ 2 (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2)))) :=
  η⁻¹ • TauCeti.PDE.neumannResolventL2 darcyDomainOpens (div_pos hδ hη)

theorem maternInverseOp_def {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    maternInverseOp hη hδ =
      η⁻¹ • TauCeti.PDE.neumannResolventL2 darcyDomainOpens (div_pos hδ hη) := by rfl

/-- `maternInverseOp` equals the `L²(D)` value of `maternInverseW1p`. -/
@[simp] theorem maternInverseOp_apply {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (f : Lp ℝ 2 (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2))))) :
    maternInverseOp hη hδ f = TauCeti.W1p.value (maternInverseW1p hη hδ f) := by
  simp only [maternInverseOp_def, maternInverseW1p_def, smul_apply,
    TauCeti.PDE.neumannResolventL2_apply, ← TauCeti.W1p.valueL_apply, map_smul]

/-- Factorization `maternInverseOp = valueL ∘L maternInverseW1p`. -/
theorem maternInverseOp_eq_valueL_comp {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    maternInverseOp hη hδ =
      (TauCeti.W1p.valueL (mu := volume) (Omega := darcyDomainOpens) (p := 2)).comp
        (maternInverseW1p hη hδ) := by
  ext1 f
  simp only [maternInverseOp_apply, ContinuousLinearMap.comp_apply, TauCeti.W1p.valueL_apply]

/-- Compactness of `A⁻¹ = (-η Δ_N + δ I)⁻¹` on `L²(D)` by Rellich--Kondrachov. -/
theorem isCompactOperator_maternInverseOp {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    IsCompactOperator (maternInverseOp hη hδ) := by
  rw [maternInverseOp_eq_valueL_comp]
  exact isCompactOperator_darcyValueL.comp_clm (maternInverseW1p hη hδ)

/-- Injectivity of `A⁻¹ = (-η Δ_N + δ I)⁻¹` on `L²(D)`. -/
theorem maternInverseOp_injective {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    Function.Injective (maternInverseOp hη hδ) := fun f g hfg => by
  have h1 : η⁻¹ • TauCeti.PDE.neumannResolventL2 darcyDomainOpens (div_pos hδ hη) f =
      η⁻¹ • TauCeti.PDE.neumannResolventL2 darcyDomainOpens (div_pos hδ hη) g := hfg
  exact TauCeti.PDE.neumannResolventL2_injective darcyDomainOpens (div_pos hδ hη)
    (smul_right_injective _ (inv_ne_zero hη.ne') h1)

/-- Operator-norm contraction bound `‖A⁻¹ f‖_{L²} ≤ δ⁻¹ ‖f‖_{L²}`. -/
theorem norm_maternInverseOp_le {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (f : Lp ℝ 2 (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2))))) :
    ‖maternInverseOp hη hδ f‖ ≤ δ⁻¹ * ‖f‖ := by
  rw [maternInverseOp_def, smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hη.le)]
  calc η⁻¹ * ‖TauCeti.PDE.neumannResolventL2 darcyDomainOpens (div_pos hδ hη) f‖
      ≤ η⁻¹ * ((δ / η)⁻¹ * ‖f‖) :=
        mul_le_mul_of_nonneg_left
          (TauCeti.PDE.norm_neumannResolventL2_le darcyDomainOpens (div_pos hδ hη) f)
          (inv_nonneg.mpr hη.le)
    _ = δ⁻¹ * ‖f‖ := by field_simp

/-- Order positivity (maximum principle): if `0 ≤ f` in `L²(D)`, then `0 ≤ A⁻¹ f`. -/
theorem maternInverseOp_nonneg {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    {f : Lp ℝ 2 (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2))))}
    (hf : 0 ≤ f) : 0 ≤ maternInverseOp hη hδ f :=
  smul_nonneg (inv_nonneg.mpr hη.le)
    (TauCeti.PDE.neumannResolventL2_nonneg darcyDomainOpens (div_pos hδ hη) hf)

/-- `A⁻¹ = (-η Δ_N + δ I)⁻¹` is symmetric on `L²(D)`. -/
theorem isSymmetric_maternInverseOp {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    (maternInverseOp hη hδ :
      Lp ℝ 2 (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2)))) →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2))))).IsSymmetric :=
  fun f g => by
    simp only [coe_coe, maternInverseOp_def, smul_apply, real_inner_smul_left,
      real_inner_smul_right, TauCeti.PDE.neumannResolventL2_symm]

/-- `A⁻¹ = (-η Δ_N + δ I)⁻¹` is self-adjoint on `L²(D)`. -/
theorem isSelfAdjoint_maternInverseOp {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    IsSelfAdjoint (maternInverseOp hη hδ) :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mpr (isSymmetric_maternInverseOp hη hδ)

/-- `A⁻¹ = (-η Δ_N + δ I)⁻¹` is positive semidefinite: `0 ≤ ⟪A⁻¹ f, f⟫_{L²}`. -/
theorem inner_maternInverseOp_nonneg {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (f : Lp ℝ 2 (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2))))) :
    0 ≤ ⟪maternInverseOp hη hδ f, f⟫_ℝ := by
  rw [real_inner_comm, maternInverseOp_apply,
    ← maternEllipticForm_maternInverseW1p hη hδ f (maternInverseW1p hη hδ f)]
  exact (isCoercive_maternEllipticForm hη hδ).apply_self_nonneg _

/-- Strict positivity `0 < ⟪A⁻¹ f, f⟫_{L²}` for every nonzero `f ∈ L²(D)`. -/
theorem inner_maternInverseOp_pos {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    {f : Lp ℝ 2 (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2))))}
    (hf : f ≠ 0) : 0 < ⟪maternInverseOp hη hδ f, f⟫_ℝ := by
  have hinv_ne : maternInverseOp hη hδ f ≠ 0 := fun h0 =>
    hf (maternInverseOp_injective hη hδ (h0.trans (map_zero _).symm))
  have hw_ne : maternInverseW1p hη hδ f ≠ 0 := fun h0 =>
    hinv_ne (by rw [maternInverseOp_apply, h0, ← TauCeti.W1p.valueL_apply, map_zero])
  rw [real_inner_comm, maternInverseOp_apply,
    ← maternEllipticForm_maternInverseW1p hη hδ f (maternInverseW1p hη hδ f)]
  obtain ⟨C, hC, hle⟩ := isCoercive_maternEllipticForm hη hδ
  exact (mul_pos (mul_pos hC (norm_pos_iff.mpr hw_ne)) (norm_pos_iff.mpr hw_ne)).trans_le (hle _)

/-- `maternInverseOp` is a positive continuous linear operator on `L²(D)`. -/
theorem isPositive_maternInverseOp {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    (maternInverseOp hη hδ).IsPositive :=
  (ContinuousLinearMap.isPositive_iff (maternInverseOp hη hδ)).mpr
    ⟨isSymmetric_maternInverseOp hη hδ, inner_maternInverseOp_nonneg hη hδ⟩

/-- The elliptic Matérn covariance operator `C = (-η Δ_N + δ I)⁻² = A⁻¹ ∘L A⁻¹` on `L²(D)`. -/
def maternCovOp {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    Lp ℝ 2 (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (maternInverseOp hη hδ).comp (maternInverseOp hη hδ)

theorem maternCovOp_def {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    maternCovOp hη hδ = (maternInverseOp hη hδ).comp (maternInverseOp hη hδ) := by rfl

/-- Evaluation of `maternCovOp` as two successive applications of `maternInverseOp`. -/
@[simp] theorem maternCovOp_apply {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (f : Lp ℝ 2 (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2))))) :
    maternCovOp hη hδ f = maternInverseOp hη hδ (maternInverseOp hη hδ f) := by rfl

/-- Compactness of `C = (-η Δ_N + δ I)⁻²` on `L²(D)`. -/
theorem isCompactOperator_maternCovOp {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    IsCompactOperator (maternCovOp hη hδ) :=
  (isCompactOperator_maternInverseOp hη hδ).comp_clm (maternInverseOp hη hδ)

/-- Injectivity of `C = (-η Δ_N + δ I)⁻²` on `L²(D)`. -/
theorem maternCovOp_injective {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    Function.Injective (maternCovOp hη hδ) :=
  (maternInverseOp_injective hη hδ).comp (maternInverseOp_injective hη hδ)

/-- Operator-norm bound `‖C f‖_{L²} ≤ δ⁻² ‖f‖_{L²}`. -/
theorem norm_maternCovOp_le {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (f : Lp ℝ 2 (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2))))) :
    ‖maternCovOp hη hδ f‖ ≤ δ⁻¹ ^ 2 * ‖f‖ := by
  calc ‖maternCovOp hη hδ f‖
      ≤ δ⁻¹ * ‖maternInverseOp hη hδ f‖ := norm_maternInverseOp_le hη hδ _
    _ ≤ δ⁻¹ * (δ⁻¹ * ‖f‖) := mul_le_mul_of_nonneg_left (norm_maternInverseOp_le hη hδ f)
        (inv_nonneg.mpr hδ.le)
    _ = δ⁻¹ ^ 2 * ‖f‖ := by ring

/-- `C = (-η Δ_N + δ I)⁻²` is symmetric on `L²(D)`. -/
theorem isSymmetric_maternCovOp {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    (maternCovOp hη hδ :
      Lp ℝ 2 (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2)))) →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2))))).IsSymmetric :=
  fun f g => by
    have hsym := isSymmetric_maternInverseOp hη hδ
    exact (hsym _ _).trans (hsym _ _)

/-- `C = (-η Δ_N + δ I)⁻²` is self-adjoint on `L²(D)`. -/
theorem isSelfAdjoint_maternCovOp {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    IsSelfAdjoint (maternCovOp hη hδ) :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mpr (isSymmetric_maternCovOp hη hδ)

/-- Quadratic form identity `⟪C f, f⟫_{L²} = ‖A⁻¹ f‖²_{L²}`. -/
theorem inner_maternCovOp_eq_norm_sq {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (f : Lp ℝ 2 (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2))))) :
    ⟪maternCovOp hη hδ f, f⟫_ℝ = ‖maternInverseOp hη hδ f‖ ^ 2 :=
  (isSymmetric_maternInverseOp hη hδ _ _).trans (real_inner_self_eq_norm_sq _)

/-- `C = (-η Δ_N + δ I)⁻²` is positive semidefinite: `0 ≤ ⟪C f, f⟫_{L²}`. -/
theorem inner_maternCovOp_nonneg {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (f : Lp ℝ 2 (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2))))) :
    0 ≤ ⟪maternCovOp hη hδ f, f⟫_ℝ := by rw [inner_maternCovOp_eq_norm_sq]; exact sq_nonneg _

/-- `C = (-η Δ_N + δ I)⁻²` is strictly positive: `0 < ⟪C f, f⟫_{L²}` for nonzero `f ∈ L²(D)`. -/
theorem inner_maternCovOp_pos {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    {f : Lp ℝ 2 (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2))))}
    (hf : f ≠ 0) : 0 < ⟪maternCovOp hη hδ f, f⟫_ℝ := by
  rw [inner_maternCovOp_eq_norm_sq]
  have hinv_ne : maternInverseOp hη hδ f ≠ 0 := fun h0 =>
    hf (maternInverseOp_injective hη hδ (h0.trans (map_zero _).symm))
  exact pow_pos (norm_pos_iff.mpr hinv_ne) 2

/-- `maternCovOp` is a positive continuous linear operator on `L²(D)`. -/
theorem isPositive_maternCovOp {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    (maternCovOp hη hδ).IsPositive :=
  (ContinuousLinearMap.isPositive_iff (maternCovOp hη hδ)).mpr
    ⟨isSymmetric_maternCovOp hη hδ, inner_maternCovOp_nonneg hη hδ⟩

/-- Variational sampling equivalence for the homogeneous-Neumann elliptic Matérn equation
`-η Δ (m - mBar) + δ (m - mBar) = w` with `w ∈ L²(D)`: `a_cov(m - mBar, v) = ⟪w, v⟫_{L²(D)}`
holds for all `v ∈ H¹(D)` if and only if `m = mBar + maternInverseW1p hη hδ w` (with `L²` value
`W1p.value m = W1p.value mBar + maternInverseOp hη hδ w`). -/
theorem matern_sample_iff {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (m mBar : TauCeti.W1p volume darcyDomainOpens 2)
    (w : Lp ℝ 2 (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2))))) :
    (∀ v : TauCeti.W1p volume darcyDomainOpens 2,
      maternEllipticForm hη hδ (m - mBar) v = ⟪w, TauCeti.W1p.value v⟫_ℝ) ↔
      m = mBar + maternInverseW1p hη hδ w := by
  constructor
  · intro h
    have hsol : m - mBar =
        TauCeti.PDE.neumannResolventW1p darcyDomainOpens (div_pos hδ hη) (η⁻¹ • w) := by
      refine TauCeti.PDE.eq_neumannResolventW1p darcyDomainOpens (div_pos hδ hη) fun v => ?_
      have hv := h v
      rw [maternEllipticForm_eq_smul_neumannForm hη hδ] at hv
      have hv' : TauCeti.PDE.neumannForm darcyDomainOpens (δ / η) (m - mBar) v =
          η⁻¹ * ⟪w, TauCeti.W1p.value v⟫_ℝ :=
        (eq_inv_mul_iff_mul_eq₀ hη.ne').mpr hv
      simpa only [real_inner_smul_left] using hv'
    have hrhs : TauCeti.PDE.neumannResolventW1p darcyDomainOpens (div_pos hδ hη) (η⁻¹ • w) =
        maternInverseW1p hη hδ w := by
      rw [maternInverseW1p_def, smul_apply, map_smul]
    exact eq_add_of_sub_eq' (hsol.trans hrhs)
  · intro hm v
    rw [sub_eq_of_eq_add' hm, maternEllipticForm_maternInverseW1p]

end MaternCovariance

/-! ### 3. Continuous dependence, chance-constraint bridges, and benchmark verification -/

/-- Reduced Darcy aquifer pressure constraint `(m, z) ↦ f(u(m, z))` defined via `reducedMap`. -/
def darcyReducedConstraint {L : ℕ} {μ : ℝ} (hμ : 0 < μ) (ε : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2)) (f_c : ℝ) (m : darcyDomain →ᵇ ℝ)
    (z : EuclideanSpace ℝ (Fin L)) : ℝ :=
  reducedMap
    (fun u (_ : darcyDomain →ᵇ ℝ) (_ : EuclideanSpace ℝ (Fin L)) => darcyConstraint f_c u)
    (fun m' z' => darcyWeakSolution hμ ε wells (aestronglyMeasurable_extendParam m')
      (fun x _ => abs_extendParam_le m' x) z') m z

theorem darcyReducedConstraint_def {L : ℕ} {μ : ℝ} (hμ : 0 < μ) (ε : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2)) (f_c : ℝ) (m : darcyDomain →ᵇ ℝ)
    (z : EuclideanSpace ℝ (Fin L)) :
    darcyReducedConstraint hμ ε wells f_c m z =
      reducedMap
        (fun u (_ : darcyDomain →ᵇ ℝ) (_ : EuclideanSpace ℝ (Fin L)) => darcyConstraint f_c u)
        (fun m' z' => darcyWeakSolution hμ ε wells (aestronglyMeasurable_extendParam m')
          (fun x _ => abs_extendParam_le m' x) z') m z := by rfl

/-- Evaluation of `darcyReducedConstraint` on the Darcy weak solution `u(m, z)`. -/
@[simp] theorem darcyReducedConstraint_apply {L : ℕ} {μ : ℝ} (hμ : 0 < μ) (ε : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2)) (f_c : ℝ) (m : darcyDomain →ᵇ ℝ)
    (z : EuclideanSpace ℝ (Fin L)) :
    darcyReducedConstraint hμ ε wells f_c m z =
      darcyConstraint f_c (darcyWeakSolution hμ ε wells (aestronglyMeasurable_extendParam m)
        (fun x _ => abs_extendParam_le m x) z) := by
  rw [darcyReducedConstraint_def, reducedMap_apply]

private theorem abs_exp_extendParam_sub_le {μ : ℝ} (hμ : 0 < μ)
    {m m₀ : darcyDomain →ᵇ ℝ} (hdist : ‖m - m₀‖ ≤ 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ darcyDomain) :
    |(Real.exp (extendParam m₀ x) - Real.exp (extendParam m x)) / μ| ≤
      (2 * Real.exp ‖m₀‖ / μ) * ‖m - m₀‖ := by
  rw [extendParam_of_mem m₀ hx, extendParam_of_mem m hx, abs_div, abs_of_pos hμ]
  set t := m ⟨x, hx⟩ - m₀ ⟨x, hx⟩
  have ht_le : |t| ≤ ‖m - m₀‖ := by rw [← Real.norm_eq_abs]; exact norm_coe_le_norm (m - m₀) ⟨x, hx⟩
  have hexp_rem := Real.abs_exp_sub_one_sub_id_le (ht_le.trans hdist)
  have hexp_t : |Real.exp t - 1| ≤ 2 * |t| := by
    have hsq : t ^ 2 ≤ |t| := by rw [← sq_abs]; nlinarith [abs_nonneg t]
    have htri : |Real.exp t - 1| ≤ |Real.exp t - 1 - t| + |t| := by
      simpa only [sub_add_cancel] using abs_add_le (Real.exp t - 1 - t) t
    linarith
  have hsub_exp : Real.exp (m₀ ⟨x, hx⟩) - Real.exp (m ⟨x, hx⟩) =
      -(Real.exp (m₀ ⟨x, hx⟩) * (Real.exp t - 1)) := by
    have hm_eq : m ⟨x, hx⟩ = m₀ ⟨x, hx⟩ + t := by ring
    rw [hm_eq, Real.exp_add]; ring
  have hm₀_le : Real.exp (m₀ ⟨x, hx⟩) ≤ Real.exp ‖m₀‖ :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans (by
      rw [← Real.norm_eq_abs]; exact norm_coe_le_norm m₀ ⟨x, hx⟩))
  have hnum : |Real.exp (m₀ ⟨x, hx⟩) - Real.exp (m ⟨x, hx⟩)| ≤
      2 * Real.exp ‖m₀‖ * ‖m - m₀‖ := by
    rw [hsub_exp, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (m₀ ⟨x, hx⟩) * |Real.exp t - 1|
        ≤ Real.exp ‖m₀‖ * (2 * |t|) := mul_le_mul hm₀_le hexp_t (abs_nonneg _) (Real.exp_pos _).le
      _ = (2 * Real.exp ‖m₀‖) * |t| := by ring
      _ ≤ 2 * Real.exp ‖m₀‖ * ‖m - m₀‖ := mul_le_mul_of_nonneg_left ht_le (by positivity)
  exact (div_le_div_of_nonneg_right hnum hμ.le).trans_eq (by ring)

private theorem integral_gradInner_le (u v : TauCeti.W1p0 volume darcyDomainOpens 2) :
    ∫ x in darcyDomain,
      |⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume darcyDomainOpens 2) x,
        TauCeti.W1p.gradient (v : TauCeti.W1p volume darcyDomainOpens 2) x⟫_ℝ| ≤ ‖u‖ * ‖v‖ := by
  set gu := TauCeti.W1p.gradient (u : TauCeti.W1p volume darcyDomainOpens 2)
  set gv := TauCeti.W1p.gradient (v : TauCeti.W1p volume darcyDomainOpens 2)
  have hgu_dom : MemLp gu 2 (volume.restrict darcyDomain) := by
    rw [← coe_darcyDomainOpens]; exact Lp.memLp gu
  have hgv_dom : MemLp gv 2 (volume.restrict darcyDomain) := by
    rw [← coe_darcyDomainOpens]; exact Lp.memLp gv
  have hint : Integrable (fun x => ⟪gu x, gv x⟫_ℝ) (volume.restrict darcyDomain) := by
    rw [← coe_darcyDomainOpens]; exact L2.integrable_inner (𝕜 := ℝ) gu gv
  have hmono := integral_mono hint.abs (hgu_dom.norm.integrable_mul hgv_dom.norm)
    (fun _ => abs_real_inner_le_norm _ _)
  have hholder : ∫ x in darcyDomain, ‖gu x‖ * ‖gv x‖ ≤
      √(∫ x in darcyDomain, ‖gu x‖ ^ 2) * √(∫ x in darcyDomain, ‖gv x‖ ^ 2) := by
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using
      integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
        (by simpa using hgu_dom : MemLp gu (ENNReal.ofReal (2 : ℝ)) _)
        (by simpa using hgv_dom : MemLp gv (ENNReal.ofReal (2 : ℝ)) _)
  have hgu_sq : ∫ x in darcyDomain, ‖gu x‖ ^ 2 = ‖gu‖ ^ 2 := by
    rw [← coe_darcyDomainOpens]
    exact TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq _
  have hgv_sq : ∫ x in darcyDomain, ‖gv x‖ ^ 2 = ‖gv‖ ^ 2 := by
    rw [← coe_darcyDomainOpens]
    exact TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq _
  rw [hgu_sq, hgv_sq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hholder
  exact (hmono.trans hholder).trans (mul_le_mul
    ((TauCeti.W1p.norm_gradient_le _).trans_eq (Submodule.norm_coe u))
    ((TauCeti.W1p.norm_gradient_le _).trans_eq (Submodule.norm_coe v))
    (norm_nonneg _) (norm_nonneg _))

private theorem integrable_darcyStiffness_integrand {μ : ℝ} (hμ : 0 < μ) (p : darcyDomain →ᵇ ℝ)
    (u w : TauCeti.W1p0 volume darcyDomainOpens 2) :
    Integrable (fun x => (Real.exp (extendParam p x) / μ) *
      ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume darcyDomainOpens 2) x,
        TauCeti.W1p.gradient (w : TauCeti.W1p volume darcyDomainOpens 2) x⟫_ℝ)
      (volume.restrict darcyDomain) := by
  have hint_g : Integrable (fun x =>
      ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume darcyDomainOpens 2) x,
        TauCeti.W1p.gradient (w : TauCeti.W1p volume darcyDomainOpens 2) x⟫_ℝ)
      (volume.restrict darcyDomain) := by
    rw [← coe_darcyDomainOpens]
    exact L2.integrable_inner (𝕜 := ℝ)
      (TauCeti.W1p.gradient (u : TauCeti.W1p volume darcyDomainOpens 2))
      (TauCeti.W1p.gradient (w : TauCeti.W1p volume darcyDomainOpens 2))
  exact hint_g.bdd_mul ((Real.continuous_exp.div_const μ).comp_aestronglyMeasurable
    (aestronglyMeasurable_extendParam p)) (c := Real.exp ‖p‖ / μ)
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hμ]
      exact div_le_div_of_nonneg_right
        (Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_extendParam_le p x))) hμ.le)

private theorem norm_integral_darcyGrad_weighted_le {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {B : ℝ} (hB : 0 ≤ B)
    (hφ : ∀ᵐ x ∂volume.restrict darcyDomain, |φ x| ≤ B)
    (u w : TauCeti.W1p0 volume darcyDomainOpens 2) :
    ‖∫ x in darcyDomain, φ x *
      ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume darcyDomainOpens 2) x,
        TauCeti.W1p.gradient (w : TauCeti.W1p volume darcyDomainOpens 2) x⟫_ℝ‖ ≤
      B * (‖u‖ * ‖w‖) := by
  have hint_abs : Integrable (fun x =>
      |⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume darcyDomainOpens 2) x,
        TauCeti.W1p.gradient (w : TauCeti.W1p volume darcyDomainOpens 2) x⟫_ℝ|)
      (volume.restrict darcyDomain) := by
    rw [← coe_darcyDomainOpens]
    exact (L2.integrable_inner (𝕜 := ℝ)
      (TauCeti.W1p.gradient (u : TauCeti.W1p volume darcyDomainOpens 2))
      (TauCeti.W1p.gradient (w : TauCeti.W1p volume darcyDomainOpens 2))).abs
  have hpt : ∀ᵐ x ∂volume.restrict darcyDomain,
      ‖φ x * ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume darcyDomainOpens 2) x,
        TauCeti.W1p.gradient (w : TauCeti.W1p volume darcyDomainOpens 2) x⟫_ℝ‖ ≤
        B * |⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume darcyDomainOpens 2) x,
          TauCeti.W1p.gradient (w : TauCeti.W1p volume darcyDomainOpens 2) x⟫_ℝ| := by
    filter_upwards [hφ] with x hx
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  calc ‖∫ x in darcyDomain, φ x *
        ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume darcyDomainOpens 2) x,
          TauCeti.W1p.gradient (w : TauCeti.W1p volume darcyDomainOpens 2) x⟫_ℝ‖
      ≤ ∫ x in darcyDomain, ‖φ x *
          ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume darcyDomainOpens 2) x,
            TauCeti.W1p.gradient (w : TauCeti.W1p volume darcyDomainOpens 2) x⟫_ℝ‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in darcyDomain, B *
          |⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume darcyDomainOpens 2) x,
            TauCeti.W1p.gradient (w : TauCeti.W1p volume darcyDomainOpens 2) x⟫_ℝ| :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (hint_abs.const_mul B) hpt
    _ = B * ∫ x in darcyDomain,
          |⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume darcyDomainOpens 2) x,
            TauCeti.W1p.gradient (w : TauCeti.W1p volume darcyDomainOpens 2) x⟫_ℝ| :=
        integral_const_mul B _
    _ ≤ B * (‖u‖ * ‖w‖) := mul_le_mul_of_nonneg_left (integral_gradInner_le u w) hB

private theorem darcyStiffness_sub_le {μ : ℝ} (hμ : 0 < μ)
    {m₀ m : darcyDomain →ᵇ ℝ} (hm1 : ‖m - m₀‖ ≤ 1)
    (u w : TauCeti.W1p0 volume darcyDomainOpens 2) :
    darcyStiffness μ u w m₀ - darcyStiffness μ u w m ≤
      (2 * Real.exp ‖m₀‖ / μ) * ‖m - m₀‖ * (‖u‖ * ‖w‖) := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x =>
    ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume darcyDomainOpens 2) x,
      TauCeti.W1p.gradient (w : TauCeti.W1p volume darcyDomainOpens 2) x⟫_ℝ
  have h0 : Integrable (fun x => (Real.exp (extendParam m₀ x) / μ) * g x)
      (volume.restrict darcyDomain) := integrable_darcyStiffness_integrand hμ m₀ u w
  have h1 : Integrable (fun x => (Real.exp (extendParam m x) / μ) * g x)
      (volume.restrict darcyDomain) := integrable_darcyStiffness_integrand hμ m u w
  have hsub_eq : darcyStiffness μ u w m₀ - darcyStiffness μ u w m =
      ∫ x in darcyDomain, ((Real.exp (extendParam m₀ x) - Real.exp (extendParam m x)) / μ) *
        g x := by
    rw [darcyStiffness_eq_setIntegral μ u w m₀, darcyStiffness_eq_setIntegral μ u w m]
    change (∫ x in darcyDomain, (Real.exp (extendParam m₀ x) / μ) * g x) -
      (∫ x in darcyDomain, (Real.exp (extendParam m x) / μ) * g x) = _
    rw [← integral_sub h0 h1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
  rw [hsub_eq]
  have hpt_bd : ∀ᵐ x ∂volume.restrict darcyDomain,
      |(Real.exp (extendParam m₀ x) - Real.exp (extendParam m x)) / μ| ≤
        (2 * Real.exp ‖m₀‖ / μ) * ‖m - m₀‖ := by
    filter_upwards [ae_restrict_mem isOpen_darcyDomain.measurableSet] with x hx
    exact abs_exp_extendParam_sub_le hμ hm1 hx
  have hnorm_le := norm_integral_darcyGrad_weighted_le
    (φ := fun x => (Real.exp (extendParam m₀ x) - Real.exp (extendParam m x)) / μ)
    (B := (2 * Real.exp ‖m₀‖ / μ) * ‖m - m₀‖) (by positivity) hpt_bd u w
  rw [Real.norm_eq_abs] at hnorm_le
  exact (le_abs_self _).trans hnorm_le

private theorem norm_darcyWeakSolution_sub_le {L : ℕ} {μ : ℝ} (hμ : 0 < μ) (ε : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin L))
    {m₀ m : darcyDomain →ᵇ ℝ} (hm1 : ‖m - m₀‖ ≤ 1) :
    ‖darcyWeakSolution hμ ε wells (aestronglyMeasurable_extendParam m)
        (fun x _ => abs_extendParam_le m x) z -
      darcyWeakSolution hμ ε wells (aestronglyMeasurable_extendParam m₀)
        (fun x _ => abs_extendParam_le m₀ x) z‖ ≤
      ((2 * Real.exp ‖m₀‖ / μ) * (17 * μ * Real.exp (‖m₀‖ + 1) * ‖darcySourceLp ε wells z‖) /
        (Real.exp (-‖m₀‖) / (17 * μ))) * ‖m - m₀‖ := by
  let u := darcyWeakSolution hμ ε wells (aestronglyMeasurable_extendParam m)
    (fun x _ => abs_extendParam_le m x) z
  let u₀ := darcyWeakSolution hμ ε wells (aestronglyMeasurable_extendParam m₀)
    (fun x _ => abs_extendParam_le m₀ x) z
  let w : TauCeti.W1p0 volume darcyDomainOpens 2 := u - u₀
  let C : ℝ := Real.exp (-‖m₀‖) / (17 * μ)
  have hC_pos : 0 < C := div_pos (Real.exp_pos _) (by positivity)
  have hm_norm : ‖m‖ ≤ ‖m₀‖ + 1 := by
    simpa only [add_sub_cancel] using (norm_add_le m₀ (m - m₀)).trans (by linarith)
  have hu_norm : ‖u‖ ≤ 17 * μ * Real.exp (‖m₀‖ + 1) * ‖darcySourceLp ε wells z‖ :=
    (norm_darcyWeakSolution_le hμ ε wells (aestronglyMeasurable_extendParam m)
      (fun x _ => abs_extendParam_le m x) z).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hm_norm) (by positivity)) (norm_nonneg _))
  have hC_le : (C * ‖w‖) * ‖w‖ ≤ darcyStiffness μ w w m₀ := by
    have hc := darcy_coercivity_lower_bound hμ (aestronglyMeasurable_extendParam m₀)
      (fun x _ => abs_extendParam_le m₀ x) w
    rw [darcyEnergyForm_eq_setIntegral, ← darcyStiffness_eq_setIntegral] at hc
    exact (by ring : (C * ‖w‖) * ‖w‖ = C * ‖w‖ ^ 2).trans_le hc
  have hres (p : darcyDomain →ᵇ ℝ)
      (up : TauCeti.W1p0 volume darcyDomainOpens 2)
      (hup : TauCeti.PDE.IsWeakSolutionDirichlet (darcyDiffusivity μ (extendParam p)) 0 0
        (darcySourceLp ε wells z) up) :
      darcyStiffness μ up w p = TauCeti.PDE.dirichletForcing (darcySourceLp ε wells z) w := by
    have h0 := (darcyWeakResidual_eq_zero_iff_isWeakSolutionDirichlet μ ε wells up p z).mpr hup w
    rwa [darcyWeakResidual_def, sub_eq_zero] at h0
  have hbilin : darcyStiffness μ w w m₀ = darcyStiffness μ u w m₀ - darcyStiffness μ u w m := by
    have hw_eq : w = u + (-1 : ℝ) • u₀ := by simp [w, sub_eq_add_neg]
    have hadd := darcyStiffness_add_left hμ u ((-1 : ℝ) • u₀) w m₀
    rw [← hw_eq, darcyStiffness_smul_left] at hadd
    have h0 := hres m₀ u₀ (isWeakSolutionDirichlet_darcyWeakSolution hμ ε wells
      (aestronglyMeasurable_extendParam m₀) (fun x _ => abs_extendParam_le m₀ x) z)
    have h1 := hres m u (isWeakSolutionDirichlet_darcyWeakSolution hμ ε wells
      (aestronglyMeasurable_extendParam m) (fun x _ => abs_extendParam_le m x) z)
    linarith
  have hdiff_le : darcyStiffness μ w w m₀ ≤
      (2 * Real.exp ‖m₀‖ / μ) * ‖m - m₀‖ *
        ((17 * μ * Real.exp (‖m₀‖ + 1) * ‖darcySourceLp ε wells z‖) * ‖w‖) :=
    hbilin.symm ▸ (darcyStiffness_sub_le hμ hm1 u w).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu_norm (norm_nonneg _))
        (by positivity))
  by_cases hw0 : ‖w‖ = 0
  · change ‖w‖ ≤ _; rw [hw0]; positivity
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
    have h1 : (‖w‖ * C) * ‖w‖ ≤
        ((2 * Real.exp ‖m₀‖ / μ) * (17 * μ * Real.exp (‖m₀‖ + 1) * ‖darcySourceLp ε wells z‖) *
          ‖m - m₀‖) * ‖w‖ :=
      (by ring : (‖w‖ * C) * ‖w‖ = (C * ‖w‖) * ‖w‖).trans_le
        (hC_le.trans (hdiff_le.trans_eq (by ring)))
    have h2 : ‖w‖ ≤
        ((2 * Real.exp ‖m₀‖ / μ) * (17 * μ * Real.exp (‖m₀‖ + 1) * ‖darcySourceLp ε wells z‖) *
          ‖m - m₀‖) / C :=
      (le_div_iff₀ hC_pos).mpr (le_of_mul_le_mul_right h1 hw_pos)
    exact h2.trans_eq (by simp only [C, div_mul_eq_mul_div])

/-- Continuous dependence of the Darcy weak solution `m ↦ u(m, z)` from `D →ᵇ ℝ` into `H¹₀(D)`. -/
theorem continuous_darcyWeakSolution_param {L : ℕ} {μ : ℝ} (hμ : 0 < μ) (ε : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin L)) :
    Continuous (fun m : darcyDomain →ᵇ ℝ =>
      darcyWeakSolution hμ ε wells (aestronglyMeasurable_extendParam m)
        (fun x _ => abs_extendParam_le m x) z) := by
  rw [continuous_iff_continuousAt]
  intro m₀
  rw [Metric.continuousAt_iff]
  intro ε_tol hε_tol
  let L_lip : ℝ := (2 * Real.exp ‖m₀‖ / μ) *
    (17 * μ * Real.exp (‖m₀‖ + 1) * ‖darcySourceLp ε wells z‖) / (Real.exp (-‖m₀‖) / (17 * μ))
  refine ⟨min 1 (ε_tol / (L_lip + 1)),
    lt_min zero_lt_one (div_pos hε_tol (by positivity)), fun {m} hm_dist => ?_⟩
  rw [dist_eq_norm] at hm_dist ⊢
  have hm1 : ‖m - m₀‖ ≤ 1 := hm_dist.le.trans (min_le_left _ _)
  have hw_le : ‖darcyWeakSolution hμ ε wells (aestronglyMeasurable_extendParam m)
      (fun x _ => abs_extendParam_le m x) z -
    darcyWeakSolution hμ ε wells (aestronglyMeasurable_extendParam m₀)
      (fun x _ => abs_extendParam_le m₀ x) z‖ ≤ L_lip * ‖m - m₀‖ :=
    norm_darcyWeakSolution_sub_le hμ ε wells z hm1
  have hmul_lt : L_lip * ‖m - m₀‖ + ‖m - m₀‖ < ε_tol := by
    have hlt :=
      (lt_div_iff₀' (by positivity : 0 < L_lip + 1)).mp (hm_dist.trans_le (min_le_right _ _))
    linarith
  linarith [norm_nonneg (m - m₀)]

/-- Continuous dependence of `m ↦ darcyReducedConstraint hμ ε wells f_c m z` on `D →ᵇ ℝ`. -/
theorem continuous_darcyReducedConstraint_param {L : ℕ} {μ : ℝ} (hμ : 0 < μ) (ε : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2)) (f_c : ℝ) (z : EuclideanSpace ℝ (Fin L)) :
    Continuous (fun m : darcyDomain →ᵇ ℝ => darcyReducedConstraint hμ ε wells f_c m z) := by
  rw [funext fun m => darcyReducedConstraint_apply hμ ε wells f_c m z]
  exact (continuous_darcyConstraint f_c).comp (continuous_darcyWeakSolution_param hμ ε wells z)

/-- Borel measurability of the Darcy exceedance event `{m | 0 ≤ darcyReducedConstraint ... m z}`. -/
theorem measurableSet_darcyExceedance {L : ℕ} {μ : ℝ} (hμ : 0 < μ) (ε : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2)) (f_c : ℝ) (z : EuclideanSpace ℝ (Fin L)) :
    MeasurableSet {m : darcyDomain →ᵇ ℝ | 0 ≤ darcyReducedConstraint hμ ε wells f_c m z} :=
  (isClosed_le continuous_const
    (continuous_darcyReducedConstraint_param hμ ε wells f_c z)).measurableSet

/-- Expected-value plus regularization Darcy cost functional instantiated via `costFunctional` and
`reducedMap`. -/
def darcyCostFunctional {L : ℕ} (μ_prob : Measure (darcyDomain →ᵇ ℝ)) {μ : ℝ} (hμ : 0 < μ)
    (ε : ℝ) (wells : Fin L → EuclideanSpace ℝ (Fin 2)) (zBar : EuclideanSpace ℝ (Fin L)) (η : ℝ)
    (z : EuclideanSpace ℝ (Fin L)) : ℝ :=
  costFunctional μ_prob
    (reducedMap
      (fun (_ : TauCeti.W1p0 volume darcyDomainOpens 2) (_ : darcyDomain →ᵇ ℝ) z' =>
        darcyObjective zBar z')
      (fun m' z' => darcyWeakSolution hμ ε wells (aestronglyMeasurable_extendParam m')
        (fun x _ => abs_extendParam_le m' x) z'))
    (darcyPenalty η) z

theorem darcyCostFunctional_def {L : ℕ} (μ_prob : Measure (darcyDomain →ᵇ ℝ)) {μ : ℝ}
    (hμ : 0 < μ) (ε : ℝ) (wells : Fin L → EuclideanSpace ℝ (Fin 2))
    (zBar : EuclideanSpace ℝ (Fin L)) (η : ℝ) (z : EuclideanSpace ℝ (Fin L)) :
    darcyCostFunctional μ_prob hμ ε wells zBar η z =
      costFunctional μ_prob
        (reducedMap
          (fun (_ : TauCeti.W1p0 volume darcyDomainOpens 2) (_ : darcyDomain →ᵇ ℝ) z' =>
            darcyObjective zBar z')
          (fun m' z' => darcyWeakSolution hμ ε wells (aestronglyMeasurable_extendParam m')
            (fun x _ => abs_extendParam_le m' x) z'))
        (darcyPenalty η) z := by rfl

/-- Because `darcyObjective` is parameter-independent, under any probability measure `μ_prob` on
`D →ᵇ ℝ`, `darcyCostFunctional` reduces to `darcyObjective zBar z + darcyPenalty η z`. -/
theorem darcyCostFunctional_eq {L : ℕ} (μ_prob : Measure (darcyDomain →ᵇ ℝ))
    [IsProbabilityMeasure μ_prob] {μ : ℝ} (hμ : 0 < μ) (ε : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2)) (zBar : EuclideanSpace ℝ (Fin L)) (η : ℝ)
    (z : EuclideanSpace ℝ (Fin L)) :
    darcyCostFunctional μ_prob hμ ε wells zBar η z =
      darcyObjective zBar z + darcyPenalty η z := by
  rw [darcyCostFunctional_def, costFunctional_def]
  simp only [reducedMap_apply, integral_const, probReal_univ, one_smul]

/-- Bridge identifying Darcy chance feasibility `z ∈ chanceFeasibleSet` with
`ChanceConstrained.IsMeasureJCCFeasible` for any Borel probability measure `μ_prob` on `D →ᵇ ℝ`
whose critical boundary `{m | darcyReducedConstraint ... m z = 0}` is `μ_prob`-null. -/
theorem darcyChanceFeasible_iff_isMeasureJCCFeasible {L : ℕ} (μ_prob : Measure (darcyDomain →ᵇ ℝ))
    [IsProbabilityMeasure μ_prob] {μ : ℝ} (hμ : 0 < μ) (ε : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2)) (f_c α : ℝ) (z : EuclideanSpace ℝ (Fin L))
    (hzero : μ_prob {m : darcyDomain →ᵇ ℝ | darcyReducedConstraint hμ ε wells f_c m z = 0} = 0) :
    z ∈ chanceFeasibleSet μ_prob (darcyReducedConstraint hμ ε wells f_c) α ↔
      ChanceConstrained.IsMeasureJCCFeasible μ_prob
        (fun (_ : Fin 1) z' m => darcyReducedConstraint hμ ε wells f_c m z') α z :=
  mem_chanceFeasibleSet_iff_isMeasureJCCFeasible
    (measurableSet_darcyExceedance hμ ε wells f_c z) hzero

/-- Specialization of `IsPDEChanceOptMinimizer` to the steady-state Darcy PDE benchmark,
discharging the state weak-residual constraint unconditionally via Lax--Milgram. -/
theorem darcyIsPDEChanceOptMinimizer_iff {L : ℕ} (μ_prob : Measure (darcyDomain →ᵇ ℝ))
    [IsProbabilityMeasure μ_prob] {μ : ℝ} (hμ : 0 < μ) (ε : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2)) (zBar : EuclideanSpace ℝ (Fin L)) (η f_c α : ℝ)
    (zStar : EuclideanSpace ℝ (Fin L)) :
    IsPDEChanceOptMinimizer μ_prob (darcyWeakResidualTestCLM hμ ε wells)
      (fun (_ : TauCeti.W1p0 volume darcyDomainOpens 2) (_ : darcyDomain →ᵇ ℝ) z =>
        darcyObjective zBar z)
      (fun u (_ : darcyDomain →ᵇ ℝ) (_ : EuclideanSpace ℝ (Fin L)) => darcyConstraint f_c u)
      (darcyPenalty η) α
      (fun m z => darcyWeakSolution hμ ε wells (aestronglyMeasurable_extendParam m)
        (fun x _ => abs_extendParam_le m x) z) zStar ↔
      IsMinOn (fun z => darcyObjective zBar z + darcyPenalty η z)
        (chanceFeasibleSet μ_prob (darcyReducedConstraint hμ ε wells f_c) α) zStar := by
  rw [isPDEChanceOptMinimizer_iff, isChanceOptMinimizer_iff]
  have hpde : ∀ (m : darcyDomain →ᵇ ℝ) (z : EuclideanSpace ℝ (Fin L))
      (v : TauCeti.W1p0 volume darcyDomainOpens 2),
      weakResidual (darcyWeakResidualTestCLM hμ ε wells)
        (darcyWeakSolution hμ ε wells (aestronglyMeasurable_extendParam m)
          (fun x _ => abs_extendParam_le m x) z) v m z = 0 := fun m z v => by
    rw [← darcyWeakResidual_eq_defs_weakResidual hμ]
    exact (darcyWeakResidual_eq_zero_iff_isWeakSolutionDirichlet μ ε wells _ m z).mpr
      (isWeakSolutionDirichlet_darcyWeakSolution hμ ε wells
        (aestronglyMeasurable_extendParam m) (fun x _ => abs_extendParam_le m x) z) v
  have hcost : costFunctional μ_prob
      (reducedMap
        (fun (_ : TauCeti.W1p0 volume darcyDomainOpens 2) (_ : darcyDomain →ᵇ ℝ) z =>
          darcyObjective zBar z)
        (fun m z => darcyWeakSolution hμ ε wells (aestronglyMeasurable_extendParam m)
          (fun x _ => abs_extendParam_le m x) z))
      (darcyPenalty η) = fun z => darcyObjective zBar z + darcyPenalty η z :=
    funext (darcyCostFunctional_eq μ_prob hμ ε wells zBar η)
  have hred : reducedMap
      (fun u (_ : darcyDomain →ᵇ ℝ) (_ : EuclideanSpace ℝ (Fin L)) => darcyConstraint f_c u)
      (fun m z => darcyWeakSolution hμ ε wells (aestronglyMeasurable_extendParam m)
        (fun x _ => abs_extendParam_le m x) z) = darcyReducedConstraint hμ ε wells f_c := rfl
  rw [hcost, hred]
  exact ⟨fun h => h.2, fun h => ⟨hpde, h⟩⟩

private theorem norm_darcySourceLp_le {L : ℕ} (ε : ℝ) (wells : Fin L → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin L)) :
    ‖darcySourceLp ε wells z‖ ≤ √L * √(volume.real darcyDomain) * ‖z‖ := by
  have hcs : ∑ l : Fin L, ‖z l‖ ≤ √L * ‖z‖ := by
    have h := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin L))
      (fun _ : Fin L => (1 : ℝ)) (fun l : Fin L => ‖z l‖) Real.HolderConjugate.two_two
    have hL : (∑ _ : Fin L, |(1 : ℝ)| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = √L := by
      simp [Real.sqrt_eq_rpow]
    have hz : (∑ l : Fin L, |‖z l‖| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ‖z‖ := by
      have hs : (∑ l : Fin L, |‖z l‖| ^ (2 : ℝ)) = ‖z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [abs_of_nonneg (norm_nonneg _), Real.rpow_two, Real.norm_eq_abs, sq_abs]
      rw [hs, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg z)]
    have h1 : ∑ l : Fin L, 1 * ‖z l‖ = ∑ l : Fin L, ‖z l‖ :=
      Finset.sum_congr rfl fun _ _ => one_mul _
    rwa [h1, hL, hz] at h
  have hbd_dom : ∀ᵐ x ∂volume.restrict darcyDomain, ‖darcySource ε wells z x‖ ≤ √L * ‖z‖ :=
    Filter.Eventually.of_forall fun x => (norm_darcySource_le ε wells z x).trans hcs
  have hbd_opens : ∀ᵐ x ∂volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2))),
      ‖(darcySourceLp ε wells z : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ≤ √L * ‖z‖ := by
    filter_upwards [darcySourceLp_ae_eq ε wells z] with x hx
    rw [hx]
    exact (norm_darcySource_le ε wells z x).trans hcs
  have hfin : IsFiniteMeasure
      (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2)))) := inferInstance
  have hnorm := Lp.norm_le_of_ae_bound (by positivity : 0 ≤ √L * ‖z‖) hbd_opens
  have hvol : ((MeasureTheory.measureUnivNNReal
      (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2)))) : NNReal) : ℝ) =
      volume.real darcyDomain := by
    rw [← ENNReal.coe_toReal, MeasureTheory.coe_measureUnivNNReal,
      Measure.restrict_apply_univ, coe_darcyDomainOpens, Measure.real_def]
  have hpow :
      ((MeasureTheory.measureUnivNNReal
        (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2)))) : ℝ) ^
          (2 : ENNReal).toReal⁻¹) = √(volume.real darcyDomain) := by
    rw [hvol, show ((2 : ENNReal).toReal)⁻¹ = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]
  have hnorm' : ‖darcySourceLp ε wells z‖ ≤
      ((MeasureTheory.measureUnivNNReal
        (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2)))) : ℝ) ^
          (2 : ENNReal).toReal⁻¹) * (√L * ‖z‖) := by
    simpa only [NNReal.coe_rpow] using hnorm
  exact hnorm'.trans_eq (by rw [hpow]; ring)

/-- `z ↦ darcySourceLp ε wells z` as a continuous linear map from `ℝ^L` into `L²(D)`. -/
def darcySourceLpCLM {L : ℕ} (ε : ℝ) (wells : Fin L → EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin L) →L[ℝ]
      Lp ℝ 2 (volume.restrict (darcyDomainOpens : Set (EuclideanSpace ℝ (Fin 2)))) :=
  LinearMap.mkContinuous
    { toFun := darcySourceLp ε wells
      map_add' := darcySourceLp_add ε wells
      map_smul' := darcySourceLp_smul ε wells }
    (√L * √(volume.real darcyDomain))
    (fun z => norm_darcySourceLp_le ε wells z)

/-- Control Lipschitz bound `‖u(m, z₁) - u(m, z₂)‖_{H¹} ≤ C ‖z₁ - z₂‖`. -/
private theorem norm_darcyWeakSolution_control_sub_le {L : ℕ} {μ : ℝ} (hμ : 0 < μ) (ε : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2)) (m : darcyDomain →ᵇ ℝ)
    (z₁ z₂ : EuclideanSpace ℝ (Fin L)) :
    ‖darcyWeakSolution hμ ε wells (aestronglyMeasurable_extendParam m)
        (fun x _ => abs_extendParam_le m x) z₁ -
      darcyWeakSolution hμ ε wells (aestronglyMeasurable_extendParam m)
        (fun x _ => abs_extendParam_le m x) z₂‖ ≤
      17 * μ * Real.exp ‖m‖ * (√L * √(volume.real darcyDomain) * ‖z₁ - z₂‖) := by
  let u₁ := darcyWeakSolution hμ ε wells (aestronglyMeasurable_extendParam m)
    (fun x _ => abs_extendParam_le m x) z₁
  let u₂ := darcyWeakSolution hμ ε wells (aestronglyMeasurable_extendParam m)
    (fun x _ => abs_extendParam_le m x) z₂
  let uz := darcyWeakSolution hμ ε wells (aestronglyMeasurable_extendParam m)
    (fun x _ => abs_extendParam_le m x) (z₁ - z₂)
  have hdiff : TauCeti.PDE.IsWeakSolutionDirichlet (darcyDiffusivity μ (extendParam m)) 0 0
      (darcySourceLp ε wells (z₁ - z₂)) (u₁ - u₂) := by
    rw [← darcyWeakResidual_eq_zero_iff_isWeakSolutionDirichlet]
    intro v
    have h1 := (darcyWeakResidual_eq_zero_iff_isWeakSolutionDirichlet μ ε wells u₁ m z₁).mpr
      (isWeakSolutionDirichlet_darcyWeakSolution hμ ε wells
        (aestronglyMeasurable_extendParam m) (fun x _ => abs_extendParam_le m x) z₁) v
    have h2 := (darcyWeakResidual_eq_zero_iff_isWeakSolutionDirichlet μ ε wells u₂ m z₂).mpr
      (isWeakSolutionDirichlet_darcyWeakSolution hμ ε wells
        (aestronglyMeasurable_extendParam m) (fun x _ => abs_extendParam_le m x) z₂) v
    have hst : darcyStiffness μ (u₁ - u₂) v m =
        darcyStiffness μ u₁ v m - darcyStiffness μ u₂ v m := by
      have hu_sub : u₁ - u₂ = u₁ + (-1 : ℝ) • u₂ := by simp [sub_eq_add_neg]
      rw [hu_sub, darcyStiffness_add_left hμ, darcyStiffness_smul_left]; ring
    have hfor : TauCeti.PDE.dirichletForcing (darcySourceLp ε wells (z₁ - z₂)) v =
        TauCeti.PDE.dirichletForcing (darcySourceLp ε wells z₁) v -
        TauCeti.PDE.dirichletForcing (darcySourceLp ε wells z₂) v := by
      rw [← darcyForcingControlCLM_apply, ← darcyForcingControlCLM_apply,
        ← darcyForcingControlCLM_apply]
      exact (darcyForcingControlCLM ε wells v).map_sub z₁ z₂
    rw [darcyWeakResidual_def, hst, hfor]
    rw [darcyWeakResidual_def] at h1 h2
    linarith
  have heq : u₁ - u₂ = uz :=
    eq_darcyWeakSolution hμ ε wells (aestronglyMeasurable_extendParam m)
      (fun x _ => abs_extendParam_le m x) hdiff
  rw [heq]
  have hnorm := norm_darcyWeakSolution_le hμ ε wells (aestronglyMeasurable_extendParam m)
    (fun x _ => abs_extendParam_le m x) (z₁ - z₂)
  exact hnorm.trans (mul_le_mul_of_nonneg_left (norm_darcySourceLp_le ε wells (z₁ - z₂))
    (by positivity))

/-- Continuous (Lipschitz) dependence of the Darcy weak solution `z ↦ u(m, z)` from `ℝ^L` into
`H¹₀(D)`. -/
theorem continuous_darcyWeakSolution_control {L : ℕ} {μ : ℝ} (hμ : 0 < μ) (ε : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2)) (m : darcyDomain →ᵇ ℝ) :
    Continuous (fun z : EuclideanSpace ℝ (Fin L) =>
      darcyWeakSolution hμ ε wells (aestronglyMeasurable_extendParam m)
        (fun x _ => abs_extendParam_le m x) z) := by
  let K : NNReal :=
    ⟨17 * μ * Real.exp ‖m‖ * (√L * √(volume.real darcyDomain)), by positivity⟩
  refine LipschitzWith.continuous (K := K) (lipschitzWith_iff_norm_sub_le.mpr fun z₁ z₂ => ?_)
  exact (norm_darcyWeakSolution_control_sub_le hμ ε wells m z₁ z₂).trans_eq (by
    change 17 * μ * Real.exp ‖m‖ * (√L * √(volume.real darcyDomain) * ‖z₁ - z₂‖) =
      (17 * μ * Real.exp ‖m‖ * (√L * √(volume.real darcyDomain))) * ‖z₁ - z₂‖
    ring)

/-- Continuous dependence of `z ↦ darcyReducedConstraint hμ ε wells f_c m z` on `ℝ^L`. -/
theorem continuous_darcyReducedConstraint_control {L : ℕ} {μ : ℝ} (hμ : 0 < μ) (ε : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2)) (f_c : ℝ) (m : darcyDomain →ᵇ ℝ) :
    Continuous (fun z : EuclideanSpace ℝ (Fin L) => darcyReducedConstraint hμ ε wells f_c m z) := by
  rw [funext fun z => darcyReducedConstraint_apply hμ ε wells f_c m z]
  exact (continuous_darcyConstraint f_c).comp (continuous_darcyWeakSolution_control hμ ε wells m)

/-- Concrete Darcy smoothed SAA constraint gap `(Mf : ℝ)⁻¹ ∑ i, ℓ_β(f(u(m_i, z))) - α`. -/
def darcySAASmoothChanceGap {L Mf : ℕ} {μ : ℝ} (hμ : 0 < μ) (ε f_c : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2)) (mSamples : Fin Mf → darcyDomain →ᵇ ℝ)
    (β α : ℝ) (z : EuclideanSpace ℝ (Fin L)) : ℝ :=
  saaSmoothChanceGap
    (fun (p : TauCeti.W1p0 volume darcyDomainOpens 2 × (darcyDomain →ᵇ ℝ) ×
        EuclideanSpace ℝ (Fin L)) => darcyConstraint f_c p.1)
    mSamples β α
    (fun i => darcyWeakSolution hμ ε wells (aestronglyMeasurable_extendParam (mSamples i))
      (fun x _ => abs_extendParam_le (mSamples i) x) z)
    z

theorem darcySAASmoothChanceGap_def {L Mf : ℕ} {μ : ℝ} (hμ : 0 < μ) (ε f_c : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2)) (mSamples : Fin Mf → darcyDomain →ᵇ ℝ)
    (β α : ℝ) (z : EuclideanSpace ℝ (Fin L)) :
    darcySAASmoothChanceGap hμ ε f_c wells mSamples β α z =
      (Mf : ℝ)⁻¹ * ∑ i : Fin Mf,
        logisticSmooth β (darcyReducedConstraint hμ ε wells f_c (mSamples i) z) - α := by
  rw [darcySAASmoothChanceGap, saaSmoothChanceGap_def, saaMean_def]
  simp only [id_eq, darcyReducedConstraint_apply]

/-- Continuity of the concrete Darcy smoothed SAA constraint gap `z ↦ g_{β,M_f}(z) - α` on `ℝ^L`. -/
theorem continuous_darcySAASmoothChanceGap {L Mf : ℕ} {μ : ℝ} (hμ : 0 < μ) (ε f_c : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2)) (mSamples : Fin Mf → darcyDomain →ᵇ ℝ)
    (β α : ℝ) :
    Continuous (darcySAASmoothChanceGap hμ ε f_c wells mSamples β α) := by
  rw [funext (darcySAASmoothChanceGap_def hμ ε f_c wells mSamples β α)]
  have hsum : ∀ s : Finset (Fin Mf), Continuous fun z : EuclideanSpace ℝ (Fin L) =>
      ∑ i ∈ s, logisticSmooth β (darcyReducedConstraint hμ ε wells f_c (mSamples i) z) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((contDiff_logisticSmooth β).continuous.comp
        (continuous_darcyReducedConstraint_control hμ ε wells f_c (mSamples a))).add ih
  exact (continuous_const.mul (hsum Finset.univ)).sub continuous_const

/-- At zero control `z = 0`, the unique weak solution of the Darcy PDE is `0`. -/
@[simp] theorem darcyWeakSolution_zero {L : ℕ} {μ : ℝ} (hμ : 0 < μ) (ε : ℝ)
    (wells : Fin L → EuclideanSpace ℝ (Fin 2)) (m : darcyDomain →ᵇ ℝ) :
    darcyWeakSolution hμ ε wells (aestronglyMeasurable_extendParam m)
      (fun x _ => abs_extendParam_le m x) 0 = 0 := by
  refine (eq_darcyWeakSolution hμ ε wells (aestronglyMeasurable_extendParam m)
    (fun x _ => abs_extendParam_le m x) ?_).symm
  rw [← darcyWeakResidual_eq_zero_iff_isWeakSolutionDirichlet]
  intro v
  have h1 : darcyStiffness μ 0 v m = 0 := by
    have hsm := darcyStiffness_smul_left μ 0 0 v m
    rwa [zero_smul, zero_mul] at hsm
  have h2 : TauCeti.PDE.dirichletForcing (darcySourceLp ε wells 0) v = 0 := by
    rw [← darcyForcingControlCLM_apply]
    exact (darcyForcingControlCLM ε wells v).map_zero
  rw [darcyWeakResidual_def, h1, h2, sub_zero]

/-- Concrete well positions on a `5 × 5` lattice in `D = (0, 1)²` (`L = 25`). -/
def darcyPaperWells : Fin 25 → EuclideanSpace ℝ (Fin 2) := fun l =>
  WithLp.toLp 2 (fun i : Fin 2 =>
    if i = 0 then ((l.val / 5 : ℕ) + 1 : ℝ) / 6 else ((l.val % 5 : ℕ) + 1 : ℝ) / 6)

theorem darcyPaperWells_def (l : Fin 25) :
    darcyPaperWells l = WithLp.toLp 2 (fun i : Fin 2 =>
      if i = 0 then ((l.val / 5 : ℕ) + 1 : ℝ) / 6 else ((l.val % 5 : ℕ) + 1 : ℝ) / 6) := by rfl

/-- Every well of the `5 × 5` grid lies strictly inside `darcyDomain = (0, 1)²`. -/
theorem darcyPaperWells_mem_darcyDomain (l : Fin 25) : darcyPaperWells l ∈ darcyDomain := by
  rw [mem_darcyDomain]; intro i
  simp only [darcyPaperWells_def, WithLp.ofLp_toLp]
  have hq : l.val / 5 < 5 := Nat.div_lt_of_lt_mul l.isLt
  have hr : l.val % 5 < 5 := Nat.mod_lt _ (by omega)
  split_ifs
  · have hq' : ((l.val / 5 : ℕ) : ℝ) < 5 := by exact_mod_cast hq
    have hq0 : (0 : ℝ) ≤ (l.val / 5 : ℕ) := Nat.cast_nonneg _
    constructor <;> linarith
  · have hr' : ((l.val % 5 : ℕ) : ℝ) < 5 := by exact_mod_cast hr
    have hr0 : (0 : ℝ) ≤ (l.val % 5 : ℕ) := Nat.cast_nonneg _
    constructor <;> linarith

/-- Geometric logistic-smoothing parameter schedule `β_n = 2^{n+2}` used in the Darcy benchmark. -/
def darcyBetaSchedule (n : ℕ) : ℝ := (2 : ℝ) ^ (n + 2)

theorem darcyBetaSchedule_def : darcyBetaSchedule = fun n : ℕ => (2 : ℝ) ^ (n + 2) := by rfl

@[simp] theorem darcyBetaSchedule_apply (n : ℕ) : darcyBetaSchedule n = (2 : ℝ) ^ (n + 2) := by rfl

/-- Geometric quadratic-penalty parameter schedule `γ_n = 10^{n+2}` used in the Darcy benchmark. -/
def darcyGammaSchedule (n : ℕ) : ℝ := (10 : ℝ) ^ (n + 2)

theorem darcyGammaSchedule_def : darcyGammaSchedule = fun n : ℕ => (10 : ℝ) ^ (n + 2) := by rfl

@[simp] theorem darcyGammaSchedule_apply (n : ℕ) : darcyGammaSchedule n = (10 : ℝ) ^ (n + 2) := by
  rfl

/-- Joint well-posedness of the Darcy flow benchmark at the concrete numerical parameters `L = 25`,
`μ = 1`, `ε = 1 / 10`, `η_reg = 10⁻⁵`, `f_c = 2`, `α = 1 / 20`, box `[z_min, z_max] = [0, 36]`,
target `z̄_ℓ = 18`, and elliptic Matérn prior parameters `η_cov = 1 / 10`, `δ_cov = 10`, including
strict constraint feasibility `darcyReducedConstraint ... m0 0 = -2 < 0` at `z = 0 ∈ [0, 36]²⁵`,
compactness, injectivity, and positivity of the `L²(D)` Matérn covariance operator `maternCovOp`. -/
theorem darcyPaperBenchmark_wellPosed :
    let zBar : EuclideanSpace ℝ (Fin 25) := WithLp.toLp 2 (fun _ => (18 : ℝ))
    let m0 : darcyDomain →ᵇ ℝ := 0
    (∀ l : Fin 25, darcyPaperWells l ∈ darcyDomain ∧ zBar l ∈ Set.Icc (0 : ℝ) 36) ∧
      (∃! u : TauCeti.W1p0 volume darcyDomainOpens 2,
        TauCeti.PDE.IsWeakSolutionDirichlet (darcyDiffusivity 1 (extendParam m0)) 0 0
          (darcySourceLp (1 / 10) darcyPaperWells zBar) u) ∧
      darcyObjective zBar zBar = 0 ∧
      0 < darcyPenalty ((10 : ℝ) ^ (-5 : ℤ)) zBar ∧
      (darcyReducedConstraint zero_lt_one (1 / 10) darcyPaperWells 2 m0 0 = -2 ∧
        darcyReducedConstraint zero_lt_one (1 / 10) darcyPaperWells 2 m0 0 < 0 ∧
        (1 / 20 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) ∧
      ((maternCovOp (by norm_num : (0 : ℝ) < 1 / 10)
        (by norm_num : (0 : ℝ) < 10)).IsPositive ∧
        IsCompactOperator (maternCovOp (by norm_num : (0 : ℝ) < 1 / 10)
          (by norm_num : (0 : ℝ) < 10))) := by
  refine ⟨fun l => ⟨darcyPaperWells_mem_darcyDomain l, by simp; norm_num⟩,
    ?_, darcyObjective_self _, ?_, ?_,
    ⟨isPositive_maternCovOp _ _, isCompactOperator_maternCovOp _ _⟩⟩
  · exact existsUnique_darcyWeakSolution (M := 0) zero_lt_one (1 / 10) darcyPaperWells
      (aestronglyMeasurable_extendParam 0)
      (fun x _ => (abs_extendParam_le 0 x).trans_eq norm_zero) _
  · rw [darcyPenalty_def]
    have hpos : 0 < ‖(WithLp.toLp 2 (fun _ : Fin 25 => (18 : ℝ)) :
        EuclideanSpace ℝ (Fin 25))‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; norm_num
    exact mul_pos (by norm_num : (0 : ℝ) < (10 : ℝ) ^ (-5 : ℤ) / 2) hpos
  · have hred : darcyReducedConstraint zero_lt_one (1 / 10) darcyPaperWells 2 0 0 = -2 := by
      rw [darcyReducedConstraint_apply, darcyWeakSolution_zero, darcyConstraint_zero]
    refine ⟨hred, by linarith, by simp [Set.mem_Ioo]; norm_num⟩

/-- Verification of the four-step continuation parameters `(β_n, γ_n) = (2^{n+2}, 10^{n+2})` for
`n = 1, 2, 3, 4`, strict monotonicity and divergence to `+∞`, nominal PDE solve count `56`
(speedup `2048 / 56 ∈ (36, 37)`), and Erratum 3 actual linearized PDE solve count `86` (speedup
`2048 / 86 ∈ (23, 24)`). -/
theorem darcyPaperContinuationSchedule :
    ((darcyBetaSchedule 1, darcyGammaSchedule 1) = (8, 1000) ∧
      (darcyBetaSchedule 2, darcyGammaSchedule 2) = (16, 10000) ∧
      (darcyBetaSchedule 3, darcyGammaSchedule 3) = (32, 100000) ∧
      (darcyBetaSchedule 4, darcyGammaSchedule 4) = (64, 1000000)) ∧
      (StrictMono darcyBetaSchedule ∧ StrictMono darcyGammaSchedule) ∧
      (Tendsto darcyBetaSchedule atTop atTop ∧ Tendsto darcyGammaSchedule atTop atTop) ∧
      saaTotalPDESolves 0 1024 = 2048 ∧
      (1 + (doublePassHessianActions 10 5 + 2 + taylorGradLinearizedPDESolves 0 10) = 56 ∧
        (36 : ℝ) <
          (saaTotalPDESolves 0 1024 : ℝ) /
            (1 + (doublePassHessianActions 10 5 + 2 + taylorGradLinearizedPDESolves 0 10) : ℝ) ∧
        (saaTotalPDESolves 0 1024 : ℝ) /
            (1 + (doublePassHessianActions 10 5 + 2 + taylorGradLinearizedPDESolves 0 10) : ℝ) <
          37) ∧
      (1 + (doublePassLinearizedPDESolves 10 5 + 2 + taylorGradLinearizedPDESolves 0 10) = 86 ∧
        (23 : ℝ) <
          (saaTotalPDESolves 0 1024 : ℝ) /
            (1 + (doublePassLinearizedPDESolves 10 5 + 2 + taylorGradLinearizedPDESolves 0 10) :
              ℝ) ∧
        (saaTotalPDESolves 0 1024 : ℝ) /
            (1 + (doublePassLinearizedPDESolves 10 5 + 2 + taylorGradLinearizedPDESolves 0 10) :
              ℝ) <
          24) := by
  refine ⟨by norm_num [darcyBetaSchedule_apply, darcyGammaSchedule_apply],
    ⟨fun a b hab => pow_lt_pow_right₀ (by norm_num) (by omega),
     fun a b hab => pow_lt_pow_right₀ (by norm_num) (by omega)⟩,
    ⟨(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
       (tendsto_add_atTop_nat 2),
     (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 10)).comp
       (tendsto_add_atTop_nat 2)⟩,
    by rw [saaTotalPDESolves_def],
    ⟨by rw [doublePassHessianActions_def, taylorGradLinearizedPDESolves_eq],
     by rw [saaTotalPDESolves_def, doublePassHessianActions_def,
          taylorGradLinearizedPDESolves_eq]; norm_num,
     by rw [saaTotalPDESolves_def, doublePassHessianActions_def,
          taylorGradLinearizedPDESolves_eq]; norm_num⟩,
    ⟨by rw [doublePassLinearizedPDESolves_eq, taylorGradLinearizedPDESolves_eq],
     by rw [saaTotalPDESolves_def, doublePassLinearizedPDESolves_eq,
          taylorGradLinearizedPDESolves_eq]; norm_num,
     by rw [saaTotalPDESolves_def, doublePassLinearizedPDESolves_eq,
          taylorGradLinearizedPDESolves_eq]; norm_num⟩⟩

/-- Cluster-point optimality on the closed control box `[zMin, zMax]^L` for exterior-penalty
minimizers of `darcyObjective zBar z + darcyPenalty η z + quadPenalty (darcyGammaSchedule k) (c z)`
along `darcyGammaSchedule`. -/
theorem darcyPaperExteriorPenalty_convergence {L : ℕ} (zBar : EuclideanSpace ℝ (Fin L))
    (η zMin zMax : ℝ) {c : EuclideanSpace ℝ (Fin L) → ℝ} (hc : Continuous c)
    {zSeq : ℕ → EuclideanSpace ℝ (Fin L)} {zStar : EuclideanSpace ℝ (Fin L)}
    (hz_box : ∀ k l, zSeq k l ∈ Set.Icc zMin zMax)
    (hmin : ∀ k, IsMinOn
      (penalizedObj (fun z => darcyObjective zBar z + darcyPenalty η z) c (darcyGammaSchedule k))
      {z : EuclideanSpace ℝ (Fin L) | ∀ l : Fin L, z l ∈ Set.Icc zMin zMax} (zSeq k))
    (hfeas : ∃ z : EuclideanSpace ℝ (Fin L),
      (∀ l : Fin L, z l ∈ Set.Icc zMin zMax) ∧ c z ≤ 0)
    (htend : Tendsto zSeq atTop (𝓝 zStar)) :
    IsMinOn (fun z => darcyObjective zBar z + darcyPenalty η z)
        {z : EuclideanSpace ℝ (Fin L) | (∀ l : Fin L, z l ∈ Set.Icc zMin zMax) ∧ c z ≤ 0} zStar ∧
      Tendsto (fun k => penalizedObj (fun z => darcyObjective zBar z + darcyPenalty η z) c
        (darcyGammaSchedule k) (zSeq k)) atTop
        (𝓝 (darcyObjective zBar zStar + darcyPenalty η zStar)) := by
  have hK : IsClosed {z : EuclideanSpace ℝ (Fin L) | ∀ l : Fin L, z l ∈ Set.Icc zMin zMax} := by
    have heq : {z : EuclideanSpace ℝ (Fin L) | ∀ l : Fin L, z l ∈ Set.Icc zMin zMax} =
        ⋂ l : Fin L, (EuclideanSpace.proj l) ⁻¹' Set.Icc zMin zMax := by ext z; simp
    exact heq ▸ isClosed_iInter fun l => isClosed_Icc.preimage (EuclideanSpace.proj l).continuous
  have hJ : Continuous (fun z : EuclideanSpace ℝ (Fin L) =>
      darcyObjective zBar z + darcyPenalty η z) :=
    (continuous_darcyObjective zBar).add (continuous_darcyPenalty η)
  have hγ_pos : ∀ k, 0 < darcyGammaSchedule k := fun k => by
    rw [darcyGammaSchedule_apply]; positivity
  have hγ_top : Tendsto darcyGammaSchedule atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 10)).comp (tendsto_add_atTop_nat 2)
  exact limit_isMinOn_of_penalty_minimizers hK hJ hc hγ_pos hγ_top hz_box hmin hfeas htend

/-- Concrete Darcy exterior-penalty convergence theorem instantiated directly on the smoothed
Darcy SAA chance-constraint gap `darcySAASmoothChanceGap hμ ε f_c wells mSamples β α`, proving
continuity in `z` automatically via `continuous_darcySAASmoothChanceGap`. -/
theorem darcyPaperExteriorPenalty_concrete_convergence {L Mf : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (ε f_c : ℝ) (wells : Fin L → EuclideanSpace ℝ (Fin 2))
    (mSamples : Fin Mf → darcyDomain →ᵇ ℝ) (zBar : EuclideanSpace ℝ (Fin L))
    (η zMin zMax β α : ℝ) {zSeq : ℕ → EuclideanSpace ℝ (Fin L)}
    {zStar : EuclideanSpace ℝ (Fin L)}
    (hz_box : ∀ k l, zSeq k l ∈ Set.Icc zMin zMax)
    (hmin : ∀ k, IsMinOn
      (penalizedObj (fun z => darcyObjective zBar z + darcyPenalty η z)
        (darcySAASmoothChanceGap hμ ε f_c wells mSamples β α) (darcyGammaSchedule k))
      {z : EuclideanSpace ℝ (Fin L) | ∀ l : Fin L, z l ∈ Set.Icc zMin zMax} (zSeq k))
    (hfeas : ∃ z : EuclideanSpace ℝ (Fin L),
      (∀ l : Fin L, z l ∈ Set.Icc zMin zMax) ∧
        darcySAASmoothChanceGap hμ ε f_c wells mSamples β α z ≤ 0)
    (htend : Tendsto zSeq atTop (𝓝 zStar)) :
    IsMinOn (fun z => darcyObjective zBar z + darcyPenalty η z)
        {z : EuclideanSpace ℝ (Fin L) |
          (∀ l : Fin L, z l ∈ Set.Icc zMin zMax) ∧
            darcySAASmoothChanceGap hμ ε f_c wells mSamples β α z ≤ 0} zStar ∧
      Tendsto (fun k =>
        penalizedObj (fun z => darcyObjective zBar z + darcyPenalty η z)
          (darcySAASmoothChanceGap hμ ε f_c wells mSamples β α)
          (darcyGammaSchedule k) (zSeq k)) atTop
        (𝓝 (darcyObjective zBar zStar + darcyPenalty η zStar)) :=
  darcyPaperExteriorPenalty_convergence zBar η zMin zMax
    (continuous_darcySAASmoothChanceGap hμ ε f_c wells mSamples β α)
    hz_box hmin hfeas htend

end Papers.arxiv_2011_09985

end
