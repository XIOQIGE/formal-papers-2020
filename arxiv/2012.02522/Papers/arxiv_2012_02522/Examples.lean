module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-pei Lee, "Accelerating Inexact
   Successive Quadratic Approximation for Regularized Optimization Through Manifold
   Identification", arXiv:2012.02522 (v5), https://arxiv.org/abs/2012.02522v5, DOI:
   https://doi.org/10.1007/s10107-022-01916-2. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ManifoldIdentification
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2012_02522.Defs
public import Papers.arxiv_2012_02522.LogisticRegressionExample
public import Papers.arxiv_2012_02522.ManifoldIdentification

import Papers.arxiv_2012_02522.SubproblemBounds

/-!
# Concrete Examples: Two-Dimensional $\ell_1$-Regularized Quadratic Example

Concrete 2D $\ell_1$-regularized quadratic example from `arXiv:2012.02522` (`v5`) on genuine
Euclidean carriers, proved under standard Lean axioms.

## Main declarations

- `ex1Smooth`, `ex1Grad`, `ex1Reg`, `ex1Sol`, `ex1Manifold`, `isEmbeddedPartlySmoothAt_ex1Reg`,
  `solutionSet_ex1`, `satisfiesSharpness_ex1`, `satisfiesNondegeneracy_ex1`,
  `ex1_quadApproxMinimizer_twoId`, `ex1_quadApproxReal_twoId`, `ex1_quadApproxMinimizer_id`,
  `ex1_conv_twoId`, `ex1_conv_id`: 2D $\ell_1$-regularized quadratic example showing subproblem
  error can vanish arbitrarily fast while iterates remain outside the active manifold and
  subproblem subgradient residuals stay bounded away from zero.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_02522

open Filter Set Topology
open scoped InnerProductSpace

/-! ### Section 2: Example 1 (`ex:conv`) on $\mathbb{R}^2$ -/

section Example1

/-- Smooth quadratic term `f(x) = (x_1 - 5/2)^2 + (x_2 - 3/10)^2` of Example 1. -/
def ex1Smooth (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0 - 5 / 2) ^ 2 + (x 1 - 3 / 10) ^ 2

/-- Defining formula for `ex1Smooth`. -/
theorem ex1Smooth_def :
    ex1Smooth = fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 - 5 / 2) ^ 2 + (x 1 - 3 / 10) ^ 2 :=
  (rfl)

/-- Pointwise evaluation of `ex1Smooth`. -/
@[simp]
theorem ex1Smooth_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex1Smooth x = (x 0 - 5 / 2) ^ 2 + (x 1 - 3 / 10) ^ 2 :=
  (rfl)

/-- Gradient `∇f(x) = (2(x_1 - 5/2), 2(x_2 - 3/10))` of `ex1Smooth`. -/
def ex1Grad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 * (x 0 - 5 / 2), 2 * (x 1 - 3 / 10)]

/-- Defining formula for `ex1Grad`. -/
theorem ex1Grad_def :
    ex1Grad = fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![2 * (x 0 - 5 / 2), 2 * (x 1 - 3 / 10)] :=
  (rfl)

/-- Pointwise evaluation of `ex1Grad`. -/
@[simp]
theorem ex1Grad_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex1Grad x = WithLp.toLp 2 ![2 * (x 0 - 5 / 2), 2 * (x 1 - 3 / 10)] :=
  (rfl)

/-- Nonsmooth $\ell_1$ regularizer `Ψ(x) = |x_1| + |x_2|` of Example 1. -/
def ex1Reg (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  ((|x 0| + |x 1| : ℝ) : EReal)

/-- Defining formula for `ex1Reg`. -/
theorem ex1Reg_def :
    ex1Reg = fun x : EuclideanSpace ℝ (Fin 2) ↦ ((|x 0| + |x 1| : ℝ) : EReal) :=
  (rfl)

/-- Pointwise evaluation of `ex1Reg`. -/
@[simp]
theorem ex1Reg_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex1Reg x = ((|x 0| + |x 1| : ℝ) : EReal) :=
  (rfl)

/-- `ex1Reg` coincides with `l1NormReg 1` on `ℝ^2`. -/
theorem ex1Reg_eq_l1NormReg : ex1Reg = l1NormReg (d := 2) 1 := by
  ext x; simp [ex1Reg_apply, l1NormReg_apply, Fin.sum_univ_two]

/-- Unique minimizer `x̂ = (2, 0)` of Example 1. -/
def ex1Sol : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2, 0]

/-- Defining formula for `ex1Sol`. -/
theorem ex1Sol_def : ex1Sol = WithLp.toLp 2 ![2, 0] := (rfl)

/-- Active manifold `M = {x ∈ ℝ^2 | x_2 = 0}` of Example 1. -/
def ex1Manifold : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 1 = 0}

/-- Defining formula for `ex1Manifold`. -/
theorem ex1Manifold_def : ex1Manifold = {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} := (rfl)

/-- Membership characterization for `ex1Manifold`. -/
@[simp]
theorem mem_ex1Manifold_iff {x : EuclideanSpace ℝ (Fin 2)} : x ∈ ex1Manifold ↔ x 1 = 0 :=
  Iff.rfl

/-- `ex1Manifold` coincides with `l1ActiveManifold ex1Sol`. -/
theorem ex1Manifold_eq_l1ActiveManifold : ex1Manifold = l1ActiveManifold ex1Sol := by
  ext x
  simp only [mem_ex1Manifold_iff, mem_l1ActiveManifold_iff, Fin.forall_fin_two, ex1Sol_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- Fréchet derivative of `ex1Smooth` is `innerSL ℝ (ex1Grad x)`. -/
theorem hasFDerivAt_ex1Smooth (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt ex1Smooth (innerSL ℝ (ex1Grad x)) x := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0 - 5 / 2) ^ 2)
      ((2 * (x 0 - 5 / 2)) • p0) x := by
    have hd : HasDerivAt (fun t : ℝ ↦ (t - 5 / 2) ^ 2) (2 * (x 0 - 5 / 2)) (x 0) := by
      have h := ((hasDerivAt_id (x 0)).sub_const (5 / 2 : ℝ)).pow 2
      convert h using 1
      · ext t; simp
      · simp
    exact hd.comp_hasFDerivAt x p0.hasFDerivAt
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 1 - 3 / 10) ^ 2)
      ((2 * (x 1 - 3 / 10)) • p1) x := by
    have hd : HasDerivAt (fun t : ℝ ↦ (t - 3 / 10) ^ 2) (2 * (x 1 - 3 / 10)) (x 1) := by
      have h := ((hasDerivAt_id (x 1)).sub_const (3 / 10 : ℝ)).pow 2
      convert h using 1
      · ext t; simp
      · simp
    exact hd.comp_hasFDerivAt x p1.hasFDerivAt
  have hsum := h0.add h1
  have hlin : (2 * (x 0 - 5 / 2)) • p0 + (2 * (x 1 - 3 / 10)) • p1 =
      innerSL ℝ (ex1Grad x) := by
    ext v
    simp only [p0, p1, add_apply, smul_apply, PiLp.proj_apply, innerSL_apply_apply,
      PiLp.inner_apply, Fin.sum_univ_two, ex1Grad_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial, smul_eq_mul]
    ring
  rw [ex1Smooth_def, ← hlin]
  exact hsum

/-- `ex1Smooth` is globally `2`-smooth with gradient `ex1Grad`. -/
theorem hasLipschitzGrad_ex1Smooth : TauCeti.HasLipschitzGrad 2 ex1Smooth ex1Grad := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by norm_num, hasFDerivAt_ex1Smooth, fun x y ↦ ?_⟩
  have hdiff : ex1Grad x - ex1Grad y = (2 : ℝ) • (x - y) := by
    ext i; fin_cases i <;> simp [ex1Grad_apply] <;> ring
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-- `ex1Smooth` is convex on `ℝ^2`. -/
theorem convexOn_ex1Smooth : ConvexOn ℝ Set.univ ex1Smooth := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [ex1Smooth_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h0 : (a * x 0 + b * y 0 - 5 / 2) ^ 2 ≤
      a * (x 0 - 5 / 2) ^ 2 + b * (y 0 - 5 / 2) ^ 2 := by
    have hsplit : a * x 0 + b * y 0 - 5 / 2 = a * (x 0 - 5 / 2) + b * (y 0 - 5 / 2) := by
      have : (5 / 2 : ℝ) = (a + b) * (5 / 2) := by rw [hab, one_mul]
      linarith
    rw [hsplit]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((x 0 - 5 / 2) - (y 0 - 5 / 2)))]
  have h1 : (a * x 1 + b * y 1 - 3 / 10) ^ 2 ≤
      a * (x 1 - 3 / 10) ^ 2 + b * (y 1 - 3 / 10) ^ 2 := by
    have hsplit : a * x 1 + b * y 1 - 3 / 10 = a * (x 1 - 3 / 10) + b * (y 1 - 3 / 10) := by
      have : (3 / 10 : ℝ) = (a + b) * (3 / 10) := by rw [hab, one_mul]
      linarith
    rw [hsplit]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((x 1 - 3 / 10) - (y 1 - 3 / 10)))]
  linarith

/-- `ex1Reg` belongs to `Γ₀`. -/
theorem isGammaZero_ex1Reg : IsGammaZero ex1Reg := by
  rw [ex1Reg_eq_l1NormReg]; exact isGammaZero_l1NormReg zero_le_one

/-- `ex1Reg` is partly smooth at `ex1Sol = (2, 0)` relative to `ex1Manifold`. -/
theorem isEmbeddedPartlySmoothAt_ex1Reg :
    VariationalAnalysis.IsEmbeddedPartlySmoothAt ex1Reg ex1Manifold ex1Sol := by
  rw [ex1Reg_eq_l1NormReg, ex1Manifold_eq_l1ActiveManifold]
  exact isEmbeddedPartlySmoothAt_l1NormReg zero_lt_one ex1Sol

/-- Exact quadratic lower bound for the composite objective of Example 1 around `ex1Sol`. -/
theorem ex1_compositeObj_sub_ge_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x - ex1Sol‖ ^ 2 ≤
      TauCeti.compositeObj ex1Smooth ex1Reg x - TauCeti.compositeObj ex1Smooth ex1Reg ex1Sol := by
  have hnorm : ‖x - ex1Sol‖ ^ 2 = (x 0 - 2) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [ex1Sol_def, Real.norm_eq_abs, sq_abs]
  rw [hnorm, TauCeti.compositeObj_def, TauCeti.compositeObj_def]
  simp only [ex1Smooth_apply, ex1Reg_apply, EReal.toReal_coe, ex1Sol_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num
  have h0 : x 0 ≤ |x 0| := le_abs_self (x 0)
  have h1 : x 1 ≤ |x 1| := le_abs_self (x 1)
  have h1' : -x 1 ≤ |x 1| := neg_le_abs (x 1)
  nlinarith

/-- `ex1Sol = (2, 0)` is the unique minimizer of Example 1. -/
theorem solutionSet_ex1 : solutionSet ex1Smooth ex1Reg = {ex1Sol} := by
  ext x
  rw [mem_solutionSet_iff, mem_singleton_iff]
  constructor
  · intro hx
    have hle : TauCeti.erealCompositeObj ex1Smooth ex1Reg x ≤
        TauCeti.erealCompositeObj ex1Smooth ex1Reg ex1Sol := hx (mem_univ ex1Sol)
    simp only [TauCeti.erealCompositeObj_def, ex1Reg_apply, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hle
    have hsq := ex1_compositeObj_sub_ge_norm_sq x
    simp only [TauCeti.compositeObj_def, ex1Reg_apply, EReal.toReal_coe] at hsq
    have hzero : ‖x - ex1Sol‖ = 0 := by nlinarith [norm_nonneg (x - ex1Sol)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  · rintro rfl y _
    change TauCeti.erealCompositeObj ex1Smooth ex1Reg ex1Sol ≤
      TauCeti.erealCompositeObj ex1Smooth ex1Reg y
    simp only [TauCeti.erealCompositeObj_def, ex1Reg_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hsq := ex1_compositeObj_sub_ge_norm_sq y
    simp only [TauCeti.compositeObj_def, ex1Reg_apply, EReal.toReal_coe] at hsq
    nlinarith [sq_nonneg ‖y - ex1Sol‖]

/-- Example 1 satisfies global quadratic sharpness (`θ = 1/2`, `ζ = 1`) on every level set. -/
theorem satisfiesSharpness_ex1 {ξ : ℝ} (hξ : 0 < ξ) :
    SatisfiesSharpness ex1Smooth ex1Reg 1 ξ (1 / 2) := by
  rw [satisfiesSharpness_iff]
  refine ⟨zero_lt_one, hξ, fun x _ ↦ ?_⟩
  rw [solutionSet_ex1, Metric.infDist_singleton, dist_eq_norm, objGap_apply,
    compositeMinVal_eq_of_mem_solutionSet isGammaZero_ex1Reg (by rw [solutionSet_ex1]; rfl)]
  have hsq := ex1_compositeObj_sub_ge_norm_sq x
  rw [one_mul, ← Real.sqrt_eq_rpow]
  exact (Real.sqrt_sq (norm_nonneg (x - ex1Sol))).symm.le.trans (Real.sqrt_le_sqrt hsq)

/-- Nondegeneracy holds at `ex1Sol = (2, 0)`: `-∇f(2, 0) = (1, 3/5) ∈ ri(∂‖·‖_1(2, 0))`. -/
theorem satisfiesNondegeneracy_ex1 : SatisfiesNondegeneracy ex1Grad ex1Reg ex1Sol := by
  rw [satisfiesNondegeneracy_iff_neg_grad_mem_intrinsicInterior, mem_intrinsicInterior]
  let S := TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) ex1Reg ex1Sol
  have hS : ∀ v : EuclideanSpace ℝ (Fin 2), v ∈ S ↔ v 0 = 1 ∧ |v 1| ≤ 1 := fun v ↦ by
    change v ∈ TauCeti.subdifferential (innerₗ _) ex1Reg ex1Sol ↔ _
    rw [ex1Reg_eq_l1NormReg, mem_subdifferential_l1NormReg_iff zero_le_one]
    simp only [Fin.forall_fin_two, ex1Sol_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    constructor
    · intro h; exact ⟨h.1.1 (by norm_num), h.2.2.2 trivial⟩
    · intro h
      refine ⟨⟨fun _ ↦ h.1, fun hlt ↦ by linarith, fun heq ↦ by norm_num at heq⟩,
        ⟨fun hgt ↦ by linarith, fun hlt ↦ by linarith, fun _ ↦ h.2⟩⟩
  have hneg : -ex1Grad ex1Sol = WithLp.toLp 2 ![1, 3 / 5] := by
    ext i; fin_cases i <;> simp [ex1Grad_apply, ex1Sol_def] <;> norm_num
  have hmem_S : -ex1Grad ex1Sol ∈ S := by
    rw [hS, hneg]; norm_num
  have hspan : ∀ v : EuclideanSpace ℝ (Fin 2), v ∈ affineSpan ℝ S → v 0 = 1 := by
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    have hsub : affineSpan ℝ S ≤
        AffineSubspace.mk' (WithLp.toLp 2 ![1, 0]) (LinearMap.ker p0.toLinearMap) := by
      rw [affineSpan_le]
      intro v hv
      change v ∈ AffineSubspace.mk' (WithLp.toLp 2 ![1, 0]) (LinearMap.ker p0.toLinearMap)
      rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker]
      simp [p0, (hS v).mp hv]
    intro v hv
    have hv' : v ∈ AffineSubspace.mk' (WithLp.toLp 2 ![1, 0]) (LinearMap.ker p0.toLinearMap) :=
      hsub hv
    rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker] at hv'
    simp only [p0, ContinuousLinearMap.coe_coe, PiLp.proj_apply, PiLp.sub_apply,
      Matrix.cons_val_zero] at hv'
    linarith
  refine ⟨⟨-ex1Grad ex1Sol, subset_affineSpan ℝ S hmem_S⟩, ?_, rfl⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨2 / 5, by norm_num, fun y hy ↦ ?_⟩
  rw [mem_preimage, hS]
  have hy0 : (y : EuclideanSpace ℝ (Fin 2)) 0 = 1 := hspan y.1 y.2
  have hdist : dist y.1 (-ex1Grad ex1Sol) < 2 / 5 := hy
  rw [dist_eq_norm, hneg] at hdist
  have hcoord1 : |y.1 1 - 3 / 5| < 2 / 5 := by
    have hle : |y.1 1 - 3 / 5| ≤ ‖y.1 - WithLp.toLp 2 ![1, 3 / 5]‖ := by
      have h := PiLp.norm_apply_le (y.1 - WithLp.toLp 2 ![1, 3 / 5]) (1 : Fin 2)
      simpa [Real.norm_eq_abs, PiLp.sub_apply] using h
    exact lt_of_le_of_lt hle hdist
  exact ⟨hy0, abs_le.mpr ⟨by linarith [(abs_lt.mp hcoord1).1],
    by linarith [(abs_lt.mp hcoord1).2]⟩⟩

/-- With the exact Hessian `H = 2 I`, the quadratic model `Q_{2I}(p; x)` equals `F(x + p) - F(x)`
and its unique minimizer is `ex1Sol - x` for every `x ∈ ℝ^2`. -/
theorem ex1_quadApproxMinimizer_twoId (x : EuclideanSpace ℝ (Fin 2)) :
    quadApproxMinimizer ex1Grad ex1Reg ((2 : ℝ) • ContinuousLinearMap.id ℝ _) x = ex1Sol - x := by
  have hH : MonotoneOperator.IsMetricOperator
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 2 2 :=
    isMetricOperator_smul_id (by norm_num : (0 : ℝ) < 2)
  symm
  rw [eq_quadApproxMinimizer_iff isGammaZero_ex1Reg hH, add_sub_cancel, ex1Reg_eq_l1NormReg,
    mem_subdifferential_l1NormReg_iff zero_le_one, Fin.forall_fin_two]
  constructor
  · simp [ex1Grad_apply, ex1Sol_def]; ring
  · refine ⟨fun h ↦ by simp [ex1Sol_def] at h, fun h ↦ by simp [ex1Sol_def] at h, fun _ ↦ ?_⟩
    have hval : (-(ex1Grad x + ((2 : ℝ) • ContinuousLinearMap.id ℝ _) (ex1Sol - x))) 1 = 3 / 5 := by
      simp [ex1Grad_apply, ex1Sol_def]; ring
    rw [hval]; norm_num

/-- Identity `Q_{2I}(p; x) = F(x + p) - F(x)` for Example 1. -/
theorem ex1_quadApproxReal_twoId (x p : EuclideanSpace ℝ (Fin 2)) :
    quadApproxReal ex1Grad ex1Reg ((2 : ℝ) • ContinuousLinearMap.id ℝ _) x p =
      TauCeti.compositeObj ex1Smooth ex1Reg (x + p) -
        TauCeti.compositeObj ex1Smooth ex1Reg x := by
  rw [quadApproxReal_def, TauCeti.compositeObj_def, TauCeti.compositeObj_def]
  simp only [smul_apply, ContinuousLinearMap.id_apply, ex1Smooth_apply, ex1Reg_apply,
    ex1Grad_apply, EReal.toReal_coe, PiLp.inner_apply, Fin.sum_univ_two, PiLp.add_apply,
    PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    RCLike.inner_apply, conj_trivial, smul_eq_mul]
  ring

/-- For `H = I` and `x = (2 + a, a)` with `0 < a ≤ 8/5`, the exact quadratic subproblem minimizer
is `p* = (-2a, -a)` (so `x + p* = (2 - a, 0)`). -/
theorem ex1_quadApproxMinimizer_id {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 8 / 5) :
    quadApproxMinimizer ex1Grad ex1Reg (ContinuousLinearMap.id ℝ _)
      (WithLp.toLp 2 ![2 + a, a]) = WithLp.toLp 2 ![-2 * a, -a] := by
  symm
  rw [eq_quadApproxMinimizer_iff isGammaZero_ex1Reg MonotoneOperator.isMetricOperator_id,
    ex1Reg_eq_l1NormReg, mem_subdifferential_l1NormReg_iff zero_le_one, Fin.forall_fin_two]
  constructor
  · refine ⟨fun _ ↦ ?_, fun hlt ↦ ?_, fun heq ↦ ?_⟩
    · simp [ex1Grad_apply]; ring
    · simp at hlt; linarith
    · simp at heq; linarith
  · refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_, fun _ ↦ ?_⟩
    · simp at hgt
    · simp at hlt
    · simp only [PiLp.neg_apply, PiLp.add_apply, ContinuousLinearMap.id_apply, ex1Grad_apply,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [abs_le]; constructor <;> linarith

/-- Subdifferential of `ex1Reg` at any point in the strictly positive orthant is `{(1, 1)}`. -/
private lemma ex1Reg_subdiff_pos {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 < x 0) (hx1 : 0 < x 1) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) ex1Reg x =
      {WithLp.toLp 2 ![1, 1]} := by
  ext v
  rw [ex1Reg_eq_l1NormReg, mem_subdifferential_l1NormReg_iff zero_le_one, mem_singleton_iff,
    Fin.forall_fin_two]
  constructor
  · intro hv
    ext i; fin_cases i
    · simpa using hv.1.1 hx0
    · simpa using hv.2.1 hx1
  · rintro rfl
    exact ⟨⟨fun _ ↦ rfl, fun h ↦ by linarith, fun h ↦ by linarith⟩,
      ⟨fun _ ↦ rfl, fun h ↦ by linarith, fun h ↦ by linarith⟩⟩

/-- Qualitative conclusion of Example 1 (`ex:conv`) with the exact Hessian `H_t = 2 I`:
for any positive `a_t → 0` and `x^t = (2 + a_t, a_t)`, `p^t = x^{t+1} - x^t`, the exact
subproblem minimizer is `p^{t*} = x̂ - x^t`, both `‖p^t - p^{t*}‖ → 0` and
`Q(p^t; x^t) - Q(p^{t*}; x^t) → 0`, yet `x^t ∉ M` for all `t` and the unique subproblem
subgradient `r^t` satisfies `‖r^t‖ → 2/5`. -/
theorem ex1_conv_twoId {a : ℕ → ℝ} (ha_pos : ∀ t, 0 < a t) (ha_lim : Tendsto a atTop (𝓝 0)) :
    let H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (2 : ℝ) • ContinuousLinearMap.id ℝ _
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![2 + a t, a t]
    let p : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x (t + 1) - x t
    let pStar : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ quadApproxMinimizer ex1Grad ex1Reg H (x t)
    (∀ t, x t ∉ ex1Manifold) ∧
    (∀ t, pStar t = ex1Sol - x t) ∧
    Tendsto (fun t ↦ ‖p t - pStar t‖) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ quadApproxReal ex1Grad ex1Reg H (x t) (p t) -
      quadApproxMinVal ex1Grad ex1Reg H (x t)) atTop (𝓝 0) ∧
    ∃ r : ℕ → EuclideanSpace ℝ (Fin 2),
      (∀ t, quadApproxSubdiff ex1Grad ex1Reg H (x t) (p t) = {r t}) ∧
      Tendsto (fun t ↦ ‖r t‖) atTop (𝓝 (2 / 5 : ℝ)) := by
  intro H x p pStar
  have hH : MonotoneOperator.IsMetricOperator H 2 2 :=
    isMetricOperator_smul_id (by norm_num : (0 : ℝ) < 2)
  have hx_notM : ∀ t, x t ∉ ex1Manifold := fun t ht ↦ by
    simp only [mem_ex1Manifold_iff, x, Matrix.cons_val_one, Matrix.cons_val_fin_one] at ht
    linarith [ha_pos t]
  have hpStar : ∀ t, pStar t = ex1Sol - x t := fun t ↦ ex1_quadApproxMinimizer_twoId (x t)
  have hx_tend : Tendsto x atTop (𝓝 ex1Sol) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm : ∀ t, ‖x t - ex1Sol‖ = Real.sqrt 2 * a t := fun t ↦ by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [x, ex1Sol_def, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, add_sub_cancel_left, sub_zero]
      rw [show a t ^ 2 + a t ^ 2 = 2 * a t ^ 2 by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (ha_pos t).le]
    simpa [hnorm] using ha_lim.const_mul (Real.sqrt 2)
  have hp_diff_tend : Tendsto (fun t ↦ ‖p t - pStar t‖) atTop (𝓝 0) := by
    have heq : ∀ t, ‖p t - pStar t‖ = ‖x (t + 1) - ex1Sol‖ := fun t ↦ by
      congr 1; rw [hpStar t]; simp only [p]; abel
    have h := (tendsto_iff_norm_sub_tendsto_zero.mp hx_tend).comp (tendsto_add_atTop_nat 1)
    exact h.congr fun t ↦ (heq t).symm
  have hQ_tend : Tendsto (fun t ↦ quadApproxReal ex1Grad ex1Reg H (x t) (p t) -
      quadApproxMinVal ex1Grad ex1Reg H (x t)) atTop (𝓝 0) := by
    have hformula : ∀ t, quadApproxReal ex1Grad ex1Reg H (x t) (p t) -
        quadApproxMinVal ex1Grad ex1Reg H (x t) =
        2 * a (t + 1) ^ 2 + (2 / 5 : ℝ) * a (t + 1) := fun t ↦ by
      rw [quadApproxMinVal_def, ex1_quadApproxReal_twoId, ex1_quadApproxReal_twoId,
        ex1_quadApproxMinimizer_twoId, add_sub_cancel, sub_sub_sub_cancel_right]
      simp only [add_sub_cancel, TauCeti.compositeObj_def, ex1Smooth_apply, ex1Reg_apply,
        EReal.toReal_coe, x, ex1Sol_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [abs_of_pos (by linarith [ha_pos (t + 1)] : 0 < 2 + a (t + 1)),
        abs_of_pos (ha_pos (t + 1))]
      norm_num; ring
    have ha1 := ha_lim.comp (tendsto_add_atTop_nat 1)
    have hlim : Tendsto (fun t ↦ 2 * a (t + 1) ^ 2 + (2 / 5 : ℝ) * a (t + 1)) atTop (𝓝 0) := by
      simpa using ((ha1.pow 2).const_mul (2 : ℝ)).add (ha1.const_mul (2 / 5 : ℝ))
    exact hlim.congr fun t ↦ (hformula t).symm
  let r : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 ![2 * a (t + 1), 2 * a (t + 1) + 2 / 5]
  have hr_sub : ∀ t, quadApproxSubdiff ex1Grad ex1Reg H (x t) (p t) = {r t} := fun t ↦ by
    ext v
    rw [mem_quadApproxSubdiff_iff isGammaZero_ex1Reg hH, mem_singleton_iff]
    have hxp : x t + p t = x (t + 1) := by simp only [p, add_sub_cancel]
    rw [hxp, ex1Reg_subdiff_pos (by simp [x]; linarith [ha_pos (t + 1)])
      (by simpa [x] using ha_pos (t + 1)), mem_singleton_iff]
    constructor
    · intro hv
      ext i; fin_cases i
      · have h0 := congr_fun (congr_arg WithLp.ofLp hv) 0
        simp [ex1Grad_apply, p, x, H] at h0
        simp [r]; linarith
      · have h1 := congr_fun (congr_arg WithLp.ofLp hv) 1
        simp [ex1Grad_apply, p, x, H] at h1
        simp [r]; linarith
    · rintro rfl
      ext i; fin_cases i <;> simp [ex1Grad_apply, p, x, H, r] <;> ring
  have hr_tend : Tendsto (fun t ↦ ‖r t‖) atTop (𝓝 (2 / 5 : ℝ)) := by
    have hnorm : ∀ t, ‖r t‖ = Real.sqrt ((2 * a (t + 1)) ^ 2 + (2 * a (t + 1) + 2 / 5) ^ 2) :=
      fun t ↦ by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [r, Real.norm_eq_abs, sq_abs, abs_of_pos (ha_pos (t + 1))]
    have ha1 := ha_lim.comp (tendsto_add_atTop_nat 1)
    have hsq : Tendsto (fun t ↦ (2 * a (t + 1)) ^ 2 + (2 * a (t + 1) + 2 / 5) ^ 2) atTop
        (𝓝 ((2 / 5 : ℝ) ^ 2)) := by
      simpa using ((ha1.const_mul (2 : ℝ)).pow 2).add
        (((ha1.const_mul (2 : ℝ)).add tendsto_const_nhds).pow 2)
    have hrt := (Real.continuous_sqrt.tendsto _).comp hsq
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 5)] at hrt
    exact hrt.congr fun t ↦ (hnorm t).symm
  exact ⟨hx_notM, hpStar, hp_diff_tend, hQ_tend, r, hr_sub, hr_tend⟩

/-- Qualitative conclusion of Example 1 (`ex:conv`) with the printed identity metric `H_t = I`:
for any positive `a_t → 0` and `x^t = (2 + a_t, a_t)`, `p^t = x^{t+1} - x^t`, eventually
`x^t + p^{t*} = (2 - a_t, 0)`, both `‖p^t - p^{t*}‖ → 0` and
`Q_I(p^t; x^t) - Q_I(p^{t*}; x^t) → 0`, yet `x^t ∉ M` for all `t` and the unique subproblem
subgradient `r^t` satisfies `‖r^t‖ → 2/5`. -/
theorem ex1_conv_id {a : ℕ → ℝ} (ha_pos : ∀ t, 0 < a t) (ha_lim : Tendsto a atTop (𝓝 0)) :
    let H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.id ℝ _
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![2 + a t, a t]
    let p : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x (t + 1) - x t
    let pStar : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ quadApproxMinimizer ex1Grad ex1Reg H (x t)
    (∀ t, x t ∉ ex1Manifold) ∧
    (∀ᶠ t in atTop, x t + pStar t = WithLp.toLp 2 ![2 - a t, 0]) ∧
    Tendsto (fun t ↦ ‖p t - pStar t‖) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ quadApproxReal ex1Grad ex1Reg H (x t) (p t) -
      quadApproxMinVal ex1Grad ex1Reg H (x t)) atTop (𝓝 0) ∧
    ∃ r : ℕ → EuclideanSpace ℝ (Fin 2),
      (∀ t, quadApproxSubdiff ex1Grad ex1Reg H (x t) (p t) = {r t}) ∧
      Tendsto (fun t ↦ ‖r t‖) atTop (𝓝 (2 / 5 : ℝ)) := by
  intro H x p pStar
  have hx_notM : ∀ t, x t ∉ ex1Manifold := fun t ht ↦ by
    simp only [mem_ex1Manifold_iff, x, Matrix.cons_val_one, Matrix.cons_val_fin_one] at ht
    linarith [ha_pos t]
  have ha_small : ∀ᶠ t in atTop, a t ≤ 8 / 5 :=
    (ha_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 8 / 5))).mono fun _ h ↦ h.le
  have hpStar_ev : ∀ᶠ t in atTop, pStar t = WithLp.toLp 2 ![-2 * a t, -a t] :=
    ha_small.mono fun t ht ↦ ex1_quadApproxMinimizer_id (ha_pos t) ht
  have hx_add_pStar : ∀ᶠ t in atTop, x t + pStar t = WithLp.toLp 2 ![2 - a t, 0] :=
    hpStar_ev.mono fun t ht ↦ by
      rw [ht]; ext i; fin_cases i <;> simp [x]; ring
  have ha1 := ha_lim.comp (tendsto_add_atTop_nat 1)
  have hp_diff_tend : Tendsto (fun t ↦ ‖p t - pStar t‖) atTop (𝓝 0) := by
    have hnorm_ev : ∀ᶠ t in atTop,
        ‖p t - pStar t‖ = Real.sqrt ((a (t + 1) + a t) ^ 2 + (a (t + 1)) ^ 2) :=
      hpStar_ev.mono fun t ht ↦ by
        rw [ht, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [p, x, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
        congr 1; ring
    have hlim : Tendsto (fun t ↦ Real.sqrt ((a (t + 1) + a t) ^ 2 + (a (t + 1)) ^ 2)) atTop
        (𝓝 0) := by
      have hsq : Tendsto (fun t ↦ (a (t + 1) + a t) ^ 2 + (a (t + 1)) ^ 2) atTop (𝓝 0) := by
        simpa using ((ha1.add ha_lim).pow 2).add (ha1.pow 2)
      have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq
      rw [Real.sqrt_zero] at hrt
      exact hrt.congr fun _ ↦ rfl
    exact hlim.congr' (hnorm_ev.mono fun _ h ↦ h.symm)
  have hQ_tend : Tendsto (fun t ↦ quadApproxReal ex1Grad ex1Reg H (x t) (p t) -
      quadApproxMinVal ex1Grad ex1Reg H (x t)) atTop (𝓝 0) := by
    have hformula_ev : ∀ᶠ t in atTop,
        quadApproxReal ex1Grad ex1Reg H (x t) (p t) -
          quadApproxMinVal ex1Grad ex1Reg H (x t) =
        (1 / 2 : ℝ) * (a (t + 1) + a t) ^ 2 +
          (1 / 2 : ℝ) * (a (t + 1)) ^ 2 + (2 / 5 + a t) * a (t + 1) :=
      ha_small.mono fun t ht ↦ by
        have hps := ex1_quadApproxMinimizer_id (ha_pos t) ht
        rw [quadApproxMinVal_def, hps, quadApproxReal_def, quadApproxReal_def]
        simp only [p, x, H, ContinuousLinearMap.id_apply, ex1Grad_apply, ex1Reg_apply,
          EReal.toReal_coe, PiLp.inner_apply, Fin.sum_univ_two, PiLp.add_apply, PiLp.sub_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply,
          conj_trivial]
        rw [abs_of_pos (by linarith [ha_pos (t + 1)] : 0 < 2 + a t + (2 + a (t + 1) - (2 + a t))),
          abs_of_pos (by linarith [ha_pos (t + 1)] : 0 < a t + (a (t + 1) - a t)),
          abs_of_pos (by linarith [ha_pos t] : 0 < 2 + a t + -2 * a t),
          show a t + -a t = 0 by ring, abs_zero]
        ring
    have hlim : Tendsto (fun t ↦ (1 / 2 : ℝ) * (a (t + 1) + a t) ^ 2 +
        (1 / 2 : ℝ) * (a (t + 1)) ^ 2 + (2 / 5 + a t) * a (t + 1)) atTop (𝓝 0) := by
      have h1 := ((ha1.add ha_lim).pow 2).const_mul (1 / 2 : ℝ)
      have h2 := (ha1.pow 2).const_mul (1 / 2 : ℝ)
      have h3 := (tendsto_const_nhds (x := (2 / 5 : ℝ)).add ha_lim).mul ha1
      simpa using (h1.add h2).add h3
    exact hlim.congr' (hformula_ev.mono fun _ h ↦ h.symm)
  let r : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 ![a t + a (t + 1), a t + a (t + 1) + 2 / 5]
  have hr_sub : ∀ t, quadApproxSubdiff ex1Grad ex1Reg H (x t) (p t) = {r t} := fun t ↦ by
    ext v
    rw [mem_quadApproxSubdiff_iff isGammaZero_ex1Reg MonotoneOperator.isMetricOperator_id,
      mem_singleton_iff]
    have hxp : x t + p t = x (t + 1) := by simp only [p, add_sub_cancel]
    rw [hxp, ex1Reg_subdiff_pos (by simp [x]; linarith [ha_pos (t + 1)])
      (by simpa [x] using ha_pos (t + 1)), mem_singleton_iff]
    constructor
    · intro hv
      ext i; fin_cases i
      · have h0 := congr_fun (congr_arg WithLp.ofLp hv) 0
        simp [ex1Grad_apply, p, x] at h0
        simp [r]; linarith
      · have h1 := congr_fun (congr_arg WithLp.ofLp hv) 1
        simp [ex1Grad_apply, p, x] at h1
        simp [r]; linarith
    · rintro rfl
      ext i; fin_cases i <;> simp [ex1Grad_apply, p, x, r] <;> ring
  have hr_tend : Tendsto (fun t ↦ ‖r t‖) atTop (𝓝 (2 / 5 : ℝ)) := by
    have hnorm : ∀ t, ‖r t‖ =
        Real.sqrt ((a t + a (t + 1)) ^ 2 + (a t + a (t + 1) + 2 / 5) ^ 2) := fun t ↦ by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [r, Real.norm_eq_abs, sq_abs]
    have hsq : Tendsto (fun t ↦ (a t + a (t + 1)) ^ 2 + (a t + a (t + 1) + 2 / 5) ^ 2) atTop
        (𝓝 ((2 / 5 : ℝ) ^ 2)) := by
      simpa using ((ha_lim.add ha1).pow 2).add (((ha_lim.add ha1).add tendsto_const_nhds).pow 2)
    have hrt := (Real.continuous_sqrt.tendsto _).comp hsq
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 5)] at hrt
    exact hrt.congr fun t ↦ (hnorm t).symm
  exact ⟨hx_notM, hx_add_pStar, hp_diff_tend, hQ_tend, r, hr_sub, hr_tend⟩

end Example1

end Papers.arxiv_2012_02522
