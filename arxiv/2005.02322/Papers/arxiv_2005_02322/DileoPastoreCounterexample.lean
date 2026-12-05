module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dibakar Dey, "Almost Kenmotsu metric as
   Ricci-Yamabe soliton", arXiv:2005.02322, https://arxiv.org/abs/2005.02322. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Contact.AlmostKenmotsuNullity
public import PaperLib.Geometry.DifferentialGeometry.RicciYamabeSoliton
public import Papers.arxiv_2005_02322.Defs
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import PaperLib.Geometry.Riemannian.KillingFlow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Coercive
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
import TauCeti.Geometry.Manifold.Riemannian.Scaling
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Dileo–Pastore `(-5, -2)'` Counterexample and Proper Ricci–Yamabe Soliton (`arXiv:2005.02322`)

Constructs the `3`-dimensional Dileo–Pastore `(-5, -2)'`-almost Kenmotsu manifold
`(DileoPastoreSpace, dt² + e^{6t} dx² + e^{-2t} dy²)` on `ℝ³`, computes its Levi-Civita
connection, curvature, Ricci tensor, and scalar curvature `r = -14`, verifies `h' ≠ 0`, exhibits
`(α, β)`-Ricci–Yamabe solitons on `2λ - β r = 4 n k α` (including a proper expanding `(2, 1)`
soliton with `λ = -27`), and refutes local isometry to `ℍ²(-4) × ℝ¹` (`r = -14 ≠ -8`),
witnessing Theorem 3.3 sharpness (see `README.md`, `## Formalization Notes`) under standard Lean
axioms.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TopologicalSpace VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold TauCeti Topology

noncomputable section

namespace Papers.arxiv_2005_02322

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Base Metric `dt² + exp (6 t) dx² + exp (-2 t) dy²` and `DileoPastoreSpace` -/

section MetricAndSpace

private def dpVec (a b c : ℝ) : E₃ := WithLp.toLp 2 ![a, b, c]
@[simp] private theorem dpVec_zero (a b c : ℝ) : dpVec a b c 0 = a := rfl
@[simp] private theorem dpVec_one (a b c : ℝ) : dpVec a b c 1 = b := rfl
@[simp] private theorem dpVec_two (a b c : ℝ) : dpVec a b c 2 = c := rfl

private theorem dp_exp6 (t : ℝ) : Real.exp (6 * t) = Real.exp t ^ 6 := by
  simpa using Real.exp_nat_mul t 6
private theorem dp_exp4 (t : ℝ) : Real.exp (4 * t) = Real.exp t ^ 4 := by
  simpa using Real.exp_nat_mul t 4
private theorem dp_exp2 (t : ℝ) : Real.exp (2 * t) = Real.exp t ^ 2 := by
  simpa using Real.exp_nat_mul t 2
private theorem dp_expm2 (t : ℝ) : Real.exp (-2 * t) = (Real.exp t ^ 2)⁻¹ := by
  rw [neg_mul, Real.exp_neg, dp_exp2]
private theorem dp_expm2' (t : ℝ) : Real.exp (-(2 * t)) = (Real.exp t ^ 2)⁻¹ := by
  rw [Real.exp_neg, dp_exp2]
private theorem dp_expm3 (t : ℝ) : Real.exp (-3 * t) = (Real.exp t ^ 3)⁻¹ := by
  rw [neg_mul, Real.exp_neg]; simpa using congrArg Inv.inv (Real.exp_nat_mul t 3)
private theorem dp_expm3' (t : ℝ) : Real.exp (-(3 * t)) = (Real.exp t ^ 3)⁻¹ := by
  rw [← neg_mul, dp_expm3]
private theorem dp_expm4 (t : ℝ) : Real.exp (-4 * t) = (Real.exp t ^ 4)⁻¹ := by
  rw [neg_mul, Real.exp_neg, dp_exp4]
private theorem dp_expm4' (t : ℝ) : Real.exp (-(4 * t)) = (Real.exp t ^ 4)⁻¹ := by
  rw [Real.exp_neg, dp_exp4]

private def dpCoordL (i : Fin 3) : E₃ →L[ℝ] ℝ := EuclideanSpace.proj i

private def dpForm (p : E₃) : E₃ →L[ℝ] E₃ →L[ℝ] ℝ :=
  (dpCoordL 0).smulRight (dpCoordL 0) +
    (Real.exp (6 * p 0) • dpCoordL 1).smulRight (dpCoordL 1) +
    (Real.exp (-2 * p 0) • dpCoordL 2).smulRight (dpCoordL 2)

private theorem dpForm_apply (p u v : E₃) : dpForm p u v =
    u 0 * v 0 + Real.exp (6 * p 0) * (u 1 * v 1) + Real.exp (-2 * p 0) * (u 2 * v 2) := by
  simp only [dpForm, dpCoordL, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    smul_eq_mul]
  change (u 0 * v 0) + (Real.exp (6 * p 0) * u 1) * v 1 + (Real.exp (-2 * p 0) * u 2) * v 2 = _
  ring

private theorem contDiff_dpForm : ContDiff ℝ ∞ dpForm := by
  have ht : ContDiff ℝ ∞ (fun p : E₃ ↦ p 0) := (dpCoordL 0).contDiff
  have hc (i : Fin 3) : ContDiff ℝ ∞ (fun _ : E₃ ↦ dpCoordL i) := contDiff_const
  exact ((contDiff_const : ContDiff ℝ ∞ (fun _ : E₃ ↦ (dpCoordL 0).smulRight (dpCoordL 0))).add
    (((Real.contDiff_exp.comp (contDiff_const.mul ht)).smul (hc 1)).smulRight (hc 1))).add
    (((Real.contDiff_exp.comp (contDiff_const.mul ht)).smul (hc 2)).smulRight (hc 2))

private theorem isCoercive_dpForm (p : E₃) : IsCoercive (dpForm p) := by
  refine ⟨Real.exp (-6 * |p 0|), Real.exp_pos _, fun v ↦ ?_⟩
  have h0 : Real.exp (-6 * |p 0|) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [abs_nonneg (p 0)])
  have h1 : Real.exp (-6 * |p 0|) ≤ Real.exp (6 * p 0) :=
    Real.exp_le_exp.2 (by linarith [neg_abs_le (p 0)])
  have h2 : Real.exp (-6 * |p 0|) ≤ Real.exp (-2 * p 0) :=
    Real.exp_le_exp.2 (by linarith [le_abs_self (p 0), abs_nonneg (p 0)])
  have hv : ‖v‖ * ‖v‖ = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := by
    have hsq := EuclideanSpace.norm_sq_eq v
    rw [Fin.sum_univ_three] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
    nlinarith [sq ‖v‖, sq (v 0), sq (v 1), sq (v 2)]
  rw [dpForm_apply, mul_assoc, hv]
  nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2),
    Real.exp_pos (-6 * |p 0|)]

/-- The smooth Dileo–Pastore metric `dt² + exp (6 t) dx² + exp (-2 t) dy²` on `ℝ³`. -/
def dileoPastoreMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun p : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :=
  coerciveRiemannianMetric dpForm contDiff_dpForm
    (fun _ _ _ ↦ by rw [dpForm_apply, dpForm_apply]; ring) isCoercive_dpForm

/-- The `3`-dimensional Dileo–Pastore manifold `ℝ³` (`dt² + exp (6 t) dx² + exp (-2 t) dy²`). -/
abbrev DileoPastoreSpace : Type := WithMetric dileoPastoreMetric

/-- `DileoPastoreSpace` is Hausdorff. -/
instance instT2SpaceDileoPastoreSpace : T2Space DileoPastoreSpace :=
  (WithMetric.homeomorph dileoPastoreMetric).isEmbedding.t2Space

/-- Pointwise evaluation of `dileoPastoreMetric`. -/
theorem dileoPastoreMetric_inner (p : EuclideanSpace ℝ (Fin 3))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    let a := tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p u
    let b := tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p v
    dileoPastoreMetric.inner p u v =
      a 0 * b 0 + Real.exp (6 * p 0) * (a 1 * b 1) + Real.exp (-2 * p 0) * (a 2 * b 2) :=
  (coerciveRiemannianMetric_inner dpForm contDiff_dpForm
    (fun _ _ _ ↦ by rw [dpForm_apply, dpForm_apply]; ring) isCoercive_dpForm p u v).trans
    (dpForm_apply p _ _)

/-- Inner product on `DileoPastoreSpace`. -/
@[simp] theorem dileoPastore_inner_def (p : DileoPastoreSpace)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    let a := tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p u
    let b := tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p v
    let t := p.ofWithMetric 0
    inner ℝ u v =
      a 0 * b 0 + Real.exp (6 * t) * (a 1 * b 1) + Real.exp (-2 * t) * (a 2 * b 2) := by
  rw [WithMetric.inner_def, dileoPastoreMetric_inner]
  simp only [WithMetric.mfderiv_ofWithMetric_apply]; rfl

end MetricAndSpace

/-! ### 2. Coordinate Vector Fields, Orthonormal Frame, Levi-Civita Connection & Curvature -/

section ConnectionAndCurvature

private def dpConstField (v : E₃) (p : DileoPastoreSpace) : TangentSpace (𝓡 3) p :=
  (tangentSpaceCastModel (𝓡 3) p).symm v

@[simp] private theorem dpConstField_apply (v : E₃) (p : DileoPastoreSpace) :
    dpConstField v p = (tangentSpaceCastModel (𝓡 3) p).symm v := rfl

private theorem dpConstField_eq_mpullback (v : E₃) :
    dpConstField v = VectorField.mpullback (𝓡 3) (𝓡 3) WithMetric.ofWithMetric
      (fun y : E₃ ↦ (tangentSpaceCastModel (𝓡 3) y).symm v) := by
  funext p; rw [VectorField.mpullback_apply, WithMetric.mfderiv_ofWithMetric]
  exact congrArg (fun L : E₃ →L[ℝ] E₃ ↦ L v) ContinuousLinearMap.inverse_id.symm

private theorem contMDiff_dpConstField (v : E₃) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (T% (dpConstField v)) := by
  have hinv : ∀ p : DileoPastoreSpace, (mfderiv (𝓡 3) (𝓡 3)
      (WithMetric.ofWithMetric : DileoPastoreSpace → E₃) p).IsInvertible := fun p ↦ by
    rw [WithMetric.mfderiv_ofWithMetric]
    exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ E₃)
  rw [dpConstField_eq_mpullback]
  exact ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := fun _ : E₃ ↦ v)).2
    contDiff_const).mpullback_vectorField (WithMetric.contMDiff_ofWithMetric (k := ω)) hinv
    (by simp)

private theorem mdifferentiableAt_dpConstField (v : E₃) (p : DileoPastoreSpace) :
    MDifferentiableAt (𝓡 3) (𝓡 3).tangent (T% (dpConstField v)) p :=
  (contMDiff_dpConstField v p).mdifferentiableAt (by simp)

@[simp] private theorem mlieBracket_dpConstField (u v : E₃) (p : DileoPastoreSpace) :
    mlieBracket (𝓡 3) (dpConstField u) (dpConstField v) p = 0 := by
  have hbase (w : E₃) : MDifferentiableAt (𝓡 3) (𝓡 3).tangent
      (T% fun y : E₃ ↦ (tangentSpaceCastModel (𝓡 3) y).symm w) p.ofWithMetric :=
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := fun _ : E₃ ↦ w)).2
      contDiff_const p.ofWithMetric).mdifferentiableAt (by simp)
  have hzero : mlieBracket (𝓡 3) (fun y : E₃ ↦ (tangentSpaceCastModel (𝓡 3) y).symm u)
      (fun y : E₃ ↦ (tangentSpaceCastModel (𝓡 3) y).symm v) p.ofWithMetric = 0 :=
    VectorField.mlieBracket_const_model_space u v p.ofWithMetric
  have hpull := VectorField.mpullback_mlieBracket (I := 𝓡 3) (I' := 𝓡 3)
    (f := (WithMetric.ofWithMetric : DileoPastoreSpace → E₃)) (n := ∞)
    (hbase u) (hbase v) (WithMetric.contMDiff_ofWithMetric (k := ∞) p) (by simp)
  rw [← dpConstField_eq_mpullback u, ← dpConstField_eq_mpullback v,
    VectorField.mpullback_apply, hzero, map_zero] at hpull
  exact hpull.symm

private theorem contMDiff_dpCoord (i : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun p : DileoPastoreSpace ↦ p.ofWithMetric i) :=
  (dpCoordL i).contDiff.contMDiff.comp (WithMetric.contMDiff_ofWithMetric (k := ∞))

private theorem contMDiff_dpExp (c : ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun p : DileoPastoreSpace ↦ Real.exp (c * p.ofWithMetric 0)) :=
  Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul (contMDiff_dpCoord 0))

private theorem mvfderiv_const_mul_dpCoord (c : ℝ) (i : Fin 3) (p : DileoPastoreSpace) (w : E₃) :
    mvfderiv (𝓡 3) (fun q : DileoPastoreSpace ↦ c * q.ofWithMetric i) p (dpConstField w p) =
      c * w i := by
  rw [show (fun q : DileoPastoreSpace ↦ c * q.ofWithMetric i) =
      c • ((fun y : E₃ ↦ dpCoordL i y) ∘ WithMetric.ofWithMetric) from rfl,
    mvfderiv_const_smul_field, smul_apply, WithMetric.mvfderiv_comp_ofWithMetric_apply,
    WithMetric.mfderiv_ofWithMetric_apply, dpConstField_apply, mvfderiv_eq_fderiv,
    (dpCoordL i).fderiv]; rfl

private theorem mvfderiv_const_mul_dpExp (a c : ℝ) (p : DileoPastoreSpace) (w : E₃) :
    mvfderiv (𝓡 3) (fun q : DileoPastoreSpace ↦ a * Real.exp (c * q.ofWithMetric 0)) p
        (dpConstField w p) = a * c * Real.exp (c * p.ofWithMetric 0) * w 0 := by
  have hfd : HasFDerivAt (fun y : E₃ ↦ Real.exp (c * y 0))
      (Real.exp (c * p.ofWithMetric 0) • (c • dpCoordL 0)) p.ofWithMetric :=
    ((dpCoordL 0).hasFDerivAt.const_mul c).exp
  rw [show (fun q : DileoPastoreSpace ↦ a * Real.exp (c * q.ofWithMetric 0)) =
      a • ((fun y : E₃ ↦ Real.exp (c * y 0)) ∘ WithMetric.ofWithMetric) from rfl,
    mvfderiv_const_smul_field, smul_apply, WithMetric.mvfderiv_comp_ofWithMetric_apply,
    WithMetric.mfderiv_ofWithMetric_apply, dpConstField_apply]
  change a • mvfderiv (𝓡 3) (fun y : E₃ ↦ Real.exp (c * y 0)) p.ofWithMetric w = _
  rw [mvfderiv_eq_fderiv, hfd.fderiv]
  change a • ((Real.exp (c * p.ofWithMetric 0) • (c • dpCoordL 0)) w) = _
  simp only [smul_apply, smul_eq_mul]; change a * (Real.exp _ * (c * w 0)) = _; ring

private theorem contMDiff_dpField_coord {X : Π p : DileoPastoreSpace, TangentSpace (𝓡 3) p}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (T% X)) (i : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun p ↦ tangentSpaceCastModel (𝓡 3) p (X p) i) := by
  have hin (v : E₃) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞
      (fun p : DileoPastoreSpace ↦ inner ℝ (X p) (dpConstField v p)) :=
    ContMDiff.inner_bundle (IB := 𝓡 3) (F := E₃)
      (E := fun y : DileoPastoreSpace ↦ TangentSpace (𝓡 3) y) hX (contMDiff_dpConstField v)
  fin_cases i
  · exact (hin (dpVec 1 0 0)).congr fun p ↦ by simp [dileoPastore_inner_def]
  · exact ((contMDiff_dpExp (-6)).mul (hin (dpVec 0 1 0))).congr fun p ↦ by
      simp [dileoPastore_inner_def, ← mul_assoc, ← Real.exp_add]
  · exact ((contMDiff_dpExp 2).mul (hin (dpVec 0 0 1))).congr fun p ↦ by
      simp [dileoPastore_inner_def, ← mul_assoc, ← Real.exp_add]

private theorem dpField_decomp (X : Π p : DileoPastoreSpace, TangentSpace (𝓡 3) p) :
    X = (fun p ↦ tangentSpaceCastModel (𝓡 3) p (X p) 0) • dpConstField (dpVec 1 0 0) +
      ((fun p ↦ tangentSpaceCastModel (𝓡 3) p (X p) 1) • dpConstField (dpVec 0 1 0) +
        (fun p ↦ tangentSpaceCastModel (𝓡 3) p (X p) 2) • dpConstField (dpVec 0 0 1)) := by
  funext p; apply (tangentSpaceCastModel (𝓡 3) p).injective; ext i; fin_cases i <;> simp

/-- Global orthonormal frame `(e₀, e₁, e₂)`: `e₀ = ∂_t`, `e₁ = exp (-3 t) ∂_x`,
`e₂ = exp t ∂_y`. -/
def dpFrame (i : Fin 3) (p : DileoPastoreSpace) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p :=
  match i with
  | 0 => dpConstField (dpVec 1 0 0) p
  | 1 => Real.exp (-3 * p.ofWithMetric 0) • dpConstField (dpVec 0 1 0) p
  | 2 => Real.exp (p.ofWithMetric 0) • dpConstField (dpVec 0 0 1) p

/-- Frame element `dpFrame 0 p = ∂_t`. -/
theorem dpFrame_zero (p : DileoPastoreSpace) : dpFrame 0 p =
    (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p).symm (WithLp.toLp 2 ![1, 0, 0]) := by
  simp [dpFrame, dpConstField, dpVec]

/-- Frame element `dpFrame 1 p = exp (-3 t) ∂_x`. -/
theorem dpFrame_one (p : DileoPastoreSpace) : dpFrame 1 p = Real.exp (-3 * p.ofWithMetric 0) •
    (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p).symm (WithLp.toLp 2 ![0, 1, 0]) := by
  simp [dpFrame, dpConstField, dpVec]

/-- Frame element `dpFrame 2 p = exp t ∂_y`. -/
theorem dpFrame_two (p : DileoPastoreSpace) : dpFrame 2 p = Real.exp (p.ofWithMetric 0) •
    (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p).symm (WithLp.toLp 2 ![0, 0, 1]) := by
  simp [dpFrame, dpConstField, dpVec]

/-- Each frame field `dpFrame i` is smooth. -/
theorem contMDiff_dpFrame (i : Fin 3) : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))).tangent ∞ (T% (dpFrame i)) := by
  match i with
  | 0 => exact contMDiff_dpConstField _
  | 1 => exact (contMDiff_dpExp (-3)).smul_section (contMDiff_dpConstField _)
  | 2 =>
    rw [show dpFrame 2 = (fun p : DileoPastoreSpace ↦ Real.exp (1 * p.ofWithMetric 0)) •
      dpConstField (dpVec 0 0 1) from funext fun p ↦ by simp [dpFrame]]
    exact (contMDiff_dpExp 1).smul_section (contMDiff_dpConstField _)

/-- Orthonormality of `dpFrame` at every point `p : DileoPastoreSpace`. -/
theorem orthonormal_dpFrame (p : DileoPastoreSpace) :
    Orthonormal ℝ (fun i : Fin 3 ↦ dpFrame i p) := by
  rw [orthonormal_iff_ite]; intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [dpFrame, dileoPastore_inner_def, dpConstField_apply, map_smul,
      ContinuousLinearEquiv.apply_symm_apply, PiLp.smul_apply, smul_eq_mul, dpVec_zero, dpVec_one,
      dpVec_two] <;>
    norm_num <;>
    (simp only [← Real.exp_add]; ring_nf; simp)

/-- The global orthonormal basis `dpOrthonormalBasis p` of `T_p DileoPastoreSpace`. -/
def dpOrthonormalBasis (p : DileoPastoreSpace) :
    OrthonormalBasis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :=
  (basisOfLinearIndependentOfCardEqFinrank (orthonormal_dpFrame p).linearIndependent (by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin,
      Fintype.card_fin])).toOrthonormalBasis
    (by convert orthonormal_dpFrame p using 1; ext i; simp)

@[simp] theorem dpOrthonormalBasis_apply (p : DileoPastoreSpace) (i : Fin 3) :
    dpOrthonormalBasis p i = dpFrame i p := by simp [dpOrthonormalBasis]

private theorem mvfderiv_inner_dpConstField (u v w : E₃) (p : DileoPastoreSpace) :
    mvfderiv (𝓡 3) (fun q ↦ inner ℝ (dpConstField u q) (dpConstField v q)) p (dpConstField w p) =
      6 * Real.exp (6 * p.ofWithMetric 0) * w 0 * u 1 * v 1 -
        2 * Real.exp (-2 * p.ofWithMetric 0) * w 0 * u 2 * v 2 := by
  let f1 : DileoPastoreSpace → ℝ := fun q ↦ (u 1 * v 1) * Real.exp (6 * q.ofWithMetric 0)
  let f2 : DileoPastoreSpace → ℝ := fun q ↦ (u 2 * v 2) * Real.exp (-2 * q.ofWithMetric 0)
  have hd1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ) f1 p :=
    ((contMDiff_const.mul (contMDiff_dpExp 6)) p).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ) f2 p :=
    ((contMDiff_const.mul (contMDiff_dpExp (-2))) p).mdifferentiableAt (by simp)
  rw [show (fun q ↦ inner ℝ (dpConstField u q) (dpConstField v q)) =
      (fun _ : DileoPastoreSpace ↦ u 0 * v 0) + (f1 + f2) from
      funext fun q ↦ by simp [f1, f2, dileoPastore_inner_def]; ring,
    mvfderiv_add mdifferentiableAt_const (hd1.add hd2), add_apply, mvfderiv_const, zero_apply,
    zero_add, mvfderiv_add hd1 hd2, add_apply, mvfderiv_const_mul_dpExp, mvfderiv_const_mul_dpExp]
  ring

private def dpConnVec (t : ℝ) (u v : E₃) : E₃ :=
  dpVec (-3 * Real.exp (6 * t) * (u 1 * v 1) + Real.exp (-2 * t) * (u 2 * v 2))
    (3 * (u 0 * v 1 + v 0 * u 1)) (-(u 0 * v 2 + v 0 * u 2))

private theorem leviCivitaConnection_dpConstField (p : DileoPastoreSpace) (u v : E₃) :
    leviCivitaConnection (𝓡 3) DileoPastoreSpace (dpConstField v) p (dpConstField u p) =
      dpConstField (dpConnVec (p.ofWithMetric 0) u v) p := by
  apply ext_inner_right ℝ; intro w
  obtain ⟨w, rfl⟩ := (tangentSpaceCastModel (𝓡 3) p).symm.surjective w
  have h := two_inner_leviCivitaConnection_eq_koszul (I := 𝓡 3) (M := DileoPastoreSpace)
    (mdifferentiableAt_dpConstField u p) (mdifferentiableAt_dpConstField v p)
    (mdifferentiableAt_dpConstField w p)
  rw [TauCeti.Manifold.koszul_apply] at h
  simp only [mlieBracket_dpConstField, inner_zero_left, mvfderiv_inner_dpConstField] at h
  change inner ℝ _ (dpConstField w p) =
    inner ℝ (dpConstField (dpConnVec _ u v) p) (dpConstField w p)
  simp only [dileoPastore_inner_def, dpConstField_apply, ContinuousLinearEquiv.apply_symm_apply,
    dpConnVec, dpVec_zero, dpVec_one, dpVec_two] at h ⊢
  linear_combination h / 2

private theorem leviCivitaConnection_smul_dpConstField {f : DileoPastoreSpace → ℝ}
    (p : DileoPastoreSpace) (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ) f p) (v u : E₃) :
    leviCivitaConnection (𝓡 3) DileoPastoreSpace (f • dpConstField v) p (dpConstField u p) =
      f p • dpConstField (dpConnVec (p.ofWithMetric 0) u v) p +
        mvfderiv (𝓡 3) f p (dpConstField u p) • dpConstField v p := by
  have hcov := (leviCivitaConnection (𝓡 3) DileoPastoreSpace).isCovariantDerivativeOnUniv
  rw [hcov.leibniz (mdifferentiableAt_dpConstField v p) hf (Set.mem_univ p),
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, leviCivitaConnection_dpConstField]

/-- Levi-Civita connection identities on `(e₀, e₁, e₂)`:
`∇_{e₀} e_j = 0`, `∇_{e₁} e₀ = 3 e₁`, `∇_{e₁} e₁ = -3 e₀`, `∇_{e₁} e₂ = 0`,
`∇_{e₂} e₀ = -e₂`, `∇_{e₂} e₁ = 0`, and `∇_{e₂} e₂ = e₀`. -/
theorem leviCivitaConnection_dpFrame (p : DileoPastoreSpace) :
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) DileoPastoreSpace
      (dpFrame 0) p (dpFrame 0 p) = 0 ∧
     leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) DileoPastoreSpace
      (dpFrame 1) p (dpFrame 0 p) = 0 ∧
     leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) DileoPastoreSpace
      (dpFrame 2) p (dpFrame 0 p) = 0) ∧
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) DileoPastoreSpace
      (dpFrame 0) p (dpFrame 1 p) = (3 : ℝ) • dpFrame 1 p ∧
     leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) DileoPastoreSpace
      (dpFrame 1) p (dpFrame 1 p) = (-3 : ℝ) • dpFrame 0 p ∧
     leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) DileoPastoreSpace
      (dpFrame 2) p (dpFrame 1 p) = 0) ∧
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) DileoPastoreSpace
      (dpFrame 0) p (dpFrame 2 p) = -dpFrame 2 p ∧
     leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) DileoPastoreSpace
      (dpFrame 1) p (dpFrame 2 p) = 0 ∧
     leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) DileoPastoreSpace
      (dpFrame 2) p (dpFrame 2 p) = dpFrame 0 p) := by
  have hf (k : ℝ) : MDifferentiableAt (𝓡 3) 𝓘(ℝ)
      (fun q : DileoPastoreSpace ↦ (1 : ℝ) * Real.exp (k * q.ofWithMetric 0)) p :=
    ((contMDiff_const.mul (contMDiff_dpExp k)) p).mdifferentiableAt (by simp)
  have hL (k₁ k₂ : ℝ) (v u : E₃) :
      tangentSpaceCastModel (𝓡 3) p (leviCivitaConnection (𝓡 3) DileoPastoreSpace
        ((fun q : DileoPastoreSpace ↦ (1 : ℝ) * Real.exp (k₁ * q.ofWithMetric 0)) •
          dpConstField v) p
        (((fun q : DileoPastoreSpace ↦ (1 : ℝ) * Real.exp (k₂ * q.ofWithMetric 0)) •
          dpConstField u) p)) =
        Real.exp (k₂ * p.ofWithMetric 0) •
          (Real.exp (k₁ * p.ofWithMetric 0) • dpConnVec (p.ofWithMetric 0) u v +
            (k₁ * Real.exp (k₁ * p.ofWithMetric 0) * u 0) • v) := by
    change tangentSpaceCastModel (𝓡 3) p (leviCivitaConnection (𝓡 3) DileoPastoreSpace
      ((fun q : DileoPastoreSpace ↦ (1 : ℝ) * Real.exp (k₁ * q.ofWithMetric 0)) • dpConstField v)
      p (((1 : ℝ) * Real.exp (k₂ * p.ofWithMetric 0)) • dpConstField u p)) = _
    rw [map_smul, leviCivitaConnection_smul_dpConstField p (hf k₁),
      mvfderiv_const_mul_dpExp]
    simp [dpConstField_apply]
  have h0 : dpFrame 0 = (fun q : DileoPastoreSpace ↦ (1 : ℝ) * Real.exp (0 * q.ofWithMetric 0)) •
      dpConstField (dpVec 1 0 0) := funext fun q ↦ by simp [dpFrame]
  have h1 : dpFrame 1 = (fun q : DileoPastoreSpace ↦ (1 : ℝ) * Real.exp (-3 * q.ofWithMetric 0)) •
      dpConstField (dpVec 0 1 0) := funext fun q ↦ by simp [dpFrame]
  have h2 : dpFrame 2 = (fun q : DileoPastoreSpace ↦ (1 : ℝ) * Real.exp (1 * q.ofWithMetric 0)) •
      dpConstField (dpVec 0 0 1) := funext fun q ↦ by simp [dpFrame]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    (apply (tangentSpaceCastModel (𝓡 3) p).injective
     try rw [h0]
     try rw [h1]
     try rw [h2]
     simp only [map_smul, map_neg, map_zero, hL]
     ext i; fin_cases i <;>
       simp only [Pi.smul_apply', map_smul, dpConstField_apply, dpConnVec, dpVec_zero, dpVec_one,
         dpVec_two, ContinuousLinearEquiv.apply_symm_apply, PiLp.smul_apply, PiLp.add_apply,
         PiLp.neg_apply, PiLp.zero_apply, smul_eq_mul, zero_mul, Real.exp_zero, mul_one,
         one_mul, mul_zero, add_zero, zero_add, neg_zero, neg_mul, Fin.isValue, Fin.zero_eta,
         Fin.mk_one, Fin.reduceFinMk])
  · ring
  · ring
  · ring
  · have h : Real.exp (-(3 * p.ofWithMetric 0)) *
        (Real.exp (-(3 * p.ofWithMetric 0)) * Real.exp (6 * p.ofWithMetric 0)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add,
        show -(3 * p.ofWithMetric 0) + (-(3 * p.ofWithMetric 0) + 6 * p.ofWithMetric 0) = 0 by
          ring,
        Real.exp_zero]
    calc
      Real.exp (-(3 * p.ofWithMetric 0)) *
          (Real.exp (-(3 * p.ofWithMetric 0)) * -(3 * Real.exp (6 * p.ofWithMetric 0)))
        = -3 * (Real.exp (-(3 * p.ofWithMetric 0)) *
            (Real.exp (-(3 * p.ofWithMetric 0)) * Real.exp (6 * p.ofWithMetric 0))) := by ring
      _ = -3 * 1 := by rw [h]
      _ = -3 := by ring
  · ring
  · rw [← Real.exp_add, ← Real.exp_add,
      show p.ofWithMetric 0 + (p.ofWithMetric 0 + -(2 * p.ofWithMetric 0)) = 0 by ring,
      Real.exp_zero]

private theorem dp_second_connection_const (p : DileoPastoreSpace) (u v w : E₃) :
    tangentSpaceCastModel (𝓡 3) p
      (leviCivitaConnection (𝓡 3) DileoPastoreSpace
        (fun q ↦
          leviCivitaConnection (𝓡 3) DileoPastoreSpace (dpConstField w) q (dpConstField v q))
        p (dpConstField u p)) =
      dpVec
        (-18 * Real.exp (6 * p.ofWithMetric 0) * u 0 * v 1 * w 1 -
          2 * Real.exp (-2 * p.ofWithMetric 0) * u 0 * v 2 * w 2 -
          9 * Real.exp (6 * p.ofWithMetric 0) * u 1 * (v 0 * w 1 + w 0 * v 1) -
          Real.exp (-2 * p.ofWithMetric 0) * u 2 * (v 0 * w 2 + w 0 * v 2))
        (9 * u 0 * (v 0 * w 1 + w 0 * v 1) +
          3 * u 1 * (-3 * Real.exp (6 * p.ofWithMetric 0) * v 1 * w 1 +
            Real.exp (-2 * p.ofWithMetric 0) * v 2 * w 2))
        (u 0 * (v 0 * w 2 + w 0 * v 2) -
          u 2 * (-3 * Real.exp (6 * p.ofWithMetric 0) * v 1 * w 1 +
            Real.exp (-2 * p.ofWithMetric 0) * v 2 * w 2)) := by
  let hv : E₃ := dpVec 0 (3 * (v 0 * w 1 + w 0 * v 1)) (-(v 0 * w 2 + w 0 * v 2))
  have hf (c : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞
      (fun q : DileoPastoreSpace ↦ (1 : ℝ) * Real.exp (c * q.ofWithMetric 0)) :=
    contMDiff_const.mul (contMDiff_dpExp c)
  have hd (c : ℝ) (z : E₃) : MDifferentiableAt (𝓡 3) (𝓡 3).tangent
      (T% ((fun q : DileoPastoreSpace ↦ (1 : ℝ) * Real.exp (c * q.ofWithMetric 0)) •
        dpConstField z)) p := ((hf c).smul_section (contMDiff_dpConstField z) p).mdifferentiableAt
      (by simp)
  have hcov := (leviCivitaConnection (𝓡 3) DileoPastoreSpace).isCovariantDerivativeOnUniv
  rw [show (fun q : DileoPastoreSpace ↦
        leviCivitaConnection (𝓡 3) DileoPastoreSpace (dpConstField w) q (dpConstField v q)) =
      dpConstField hv +
        (fun q : DileoPastoreSpace ↦ (1 : ℝ) * Real.exp (6 * q.ofWithMetric 0)) •
          dpConstField (dpVec (-3 * (v 1 * w 1)) 0 0) +
        (fun q : DileoPastoreSpace ↦ (1 : ℝ) * Real.exp (-2 * q.ofWithMetric 0)) •
          dpConstField (dpVec (v 2 * w 2) 0 0) from funext fun q ↦ by
        apply (tangentSpaceCastModel (𝓡 3) q).injective
        rw [leviCivitaConnection_dpConstField]; ext i; fin_cases i <;> simp [dpConnVec, hv]; ring,
    hcov.add (mdifferentiableAt_add_section (mdifferentiableAt_dpConstField _ p) (hd _ _))
      (hd _ _) (Set.mem_univ p),
    hcov.add (mdifferentiableAt_dpConstField _ p) (hd _ _) (Set.mem_univ p),
    add_apply, add_apply, leviCivitaConnection_dpConstField,
    leviCivitaConnection_smul_dpConstField p ((hf 6 p).mdifferentiableAt (by simp)),
    leviCivitaConnection_smul_dpConstField p ((hf (-2) p).mdifferentiableAt (by simp)),
    mvfderiv_const_mul_dpExp, mvfderiv_const_mul_dpExp]
  simp only [map_add, map_smul, dpConstField_apply, ContinuousLinearEquiv.apply_symm_apply]
  ext i; fin_cases i <;> simp [dpConnVec, hv] <;> ring

/-- Explicit formula for the Riemann curvature tensor `R(a, b) c` of `DileoPastoreSpace`. -/
theorem curvatureTensor_dileoPastore (p : DileoPastoreSpace)
    (a b c : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    let u := tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p a
    let v := tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p b
    let w := tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p c
    let t := p.ofWithMetric 0
    tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p
        ((leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          DileoPastoreSpace).curvatureTensor p a b c) =
      WithLp.toLp 2 ![
        -9 * Real.exp (6 * t) * w 1 * (u 0 * v 1 - v 0 * u 1) -
          Real.exp (-2 * t) * w 2 * (u 0 * v 2 - v 0 * u 2),
        9 * w 0 * (u 0 * v 1 - v 0 * u 1) +
          3 * Real.exp (-2 * t) * w 2 * (u 1 * v 2 - v 1 * u 2),
        w 0 * (u 0 * v 2 - v 0 * u 2) -
          3 * Real.exp (6 * t) * w 1 * (u 1 * v 2 - v 1 * u 2)] := by
  obtain ⟨u, rfl⟩ := (tangentSpaceCastModel (𝓡 3) p).symm.surjective a
  obtain ⟨v, rfl⟩ := (tangentSpaceCastModel (𝓡 3) p).symm.surjective b
  obtain ⟨w, rfl⟩ := (tangentSpaceCastModel (𝓡 3) p).symm.surjective c
  dsimp only; simp only [ContinuousLinearEquiv.apply_symm_apply]
  rw [← dpConstField_apply, ← dpConstField_apply, ← dpConstField_apply]
  let cov := leviCivitaConnection (𝓡 3) DileoPastoreSpace
  rw [cov.curvatureTensor_apply p (contMDiff_dpConstField u) (contMDiff_dpConstField v)
      (contMDiff_dpConstField w), cov.curvatureOperator_apply, mlieBracket_dpConstField,
    map_zero, sub_zero, map_sub, dp_second_connection_const, dp_second_connection_const]
  ext i; fin_cases i <;> simp <;> ring

/-- Explicit formula for the Ricci tensor `S(u, v)` of `DileoPastoreSpace`. -/
theorem ricciTensor_dileoPastore (p : DileoPastoreSpace)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    let a := tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p u
    let b := tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p v
    let t := p.ofWithMetric 0
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) DileoPastoreSpace).ricciTensor p u v =
      -10 * (a 0 * b 0) - 6 * Real.exp (6 * t) * (a 1 * b 1) +
        2 * Real.exp (-2 * t) * (a 2 * b 2) := by
  let bas := (PiLp.basisFun 2 ℝ (Fin 3)).map (tangentSpaceCastModel (𝓡 3) p).symm.toLinearEquiv
  rw [(leviCivitaConnection (𝓡 3) DileoPastoreSpace).ricciTensor_eq_sum p bas, Fin.sum_univ_three]
  simp [bas, Module.Basis.map_repr, PiLp.basisFun_apply, PiLp.basisFun_repr,
    curvatureTensor_dileoPastore]
  ring

/-- Orthonormal frame values of the Ricci tensor: `S(e₀,e₀)=-10`, `S(e₁,e₁)=-6`,
`S(e₂,e₂)=2`, and `0` off-diagonal. -/
theorem ricciTensor_dpFrame (p : DileoPastoreSpace) (i j : Fin 3) :
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) DileoPastoreSpace).ricciTensor p
        (dpFrame i p) (dpFrame j p) =
      if i = j then (if i = 0 then -10 else if i = 1 then -6 else 2) else 0 := by
  fin_cases i <;> fin_cases j <;>
    rw [ricciTensor_dileoPastore] <;>
    simp only [dpFrame, dpConstField_apply, map_smul, ContinuousLinearEquiv.apply_symm_apply,
      PiLp.smul_apply, smul_eq_mul, dpVec_zero, dpVec_one, dpVec_two] <;>
    norm_num <;>
    (simp only [← Real.exp_add]; ring_nf; simp;
      simp only [← Real.exp_add, add_neg_cancel, neg_add_cancel, Real.exp_zero])

/-- `DileoPastoreSpace` has constant scalar curvature `r = -14`. -/
@[simp] theorem scalarCurvature_dileoPastore (p : DileoPastoreSpace) :
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      DileoPastoreSpace).scalarCurvature p = -14 := by
  rw [(leviCivitaConnection (𝓡 3) DileoPastoreSpace).scalarCurvature_eq_sum p
      (dpOrthonormalBasis p), Fin.sum_univ_three]
  simp only [dpOrthonormalBasis_apply, ricciTensor_dpFrame]; norm_num

end ConnectionAndCurvature

/-! ### 3. Almost Kenmotsu `(-5, -2)'` Structure on `DileoPastoreSpace` -/

section AlmostKenmotsuStructure

private def dpPhiLin (t : ℝ) : E₃ →ₗ[ℝ] E₃ where
  toFun v := dpVec 0 (-Real.exp (-4 * t) * v 2) (Real.exp (4 * t) * v 1)
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring

@[simp] private theorem dpPhiLin_apply_zero (t : ℝ) (v : E₃) : dpPhiLin t v 0 = 0 := rfl
@[simp] private theorem dpPhiLin_apply_one (t : ℝ) (v : E₃) :
    dpPhiLin t v 1 = -Real.exp (-4 * t) * v 2 := rfl
@[simp] private theorem dpPhiLin_apply_two (t : ℝ) (v : E₃) :
    dpPhiLin t v 2 = Real.exp (4 * t) * v 1 := rfl

private def dpEtaLin : E₃ →ₗ[ℝ] ℝ where
  toFun v := v 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] private theorem dpEtaLin_apply (v : E₃) : dpEtaLin v = v 0 := rfl

/-- The canonical `(-5, -2)'`-almost Kenmotsu structure `(φ, ξ, η)` on `DileoPastoreSpace`. -/
def dileoPastoreKenmotsuStructure :
    AlmostContactMetricStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) DileoPastoreSpace where
  toAlmostContact p :=
    let e := tangentSpaceCastModel (𝓡 3) p
    { φ := e.symm.toLinearMap.comp ((dpPhiLin (p.ofWithMetric 0)).comp e.toLinearMap)
      ξ := dpConstField (dpVec 1 0 0) p
      η := dpEtaLin.comp e.toLinearMap
      η_ξ := by simp [e, dpConstField_apply]
      φ_apply_φ v := by
        apply e.injective
        ext i; fin_cases i <;> simp [e, ← mul_assoc, ← Real.exp_add] }
  contMDiff_ξ := contMDiff_dpConstField _
  contMDiff_φ_apply X hX := by
    have hs1 := (((contMDiff_dpExp (-4)).neg).mul (contMDiff_dpField_coord hX 2)).smul_section
      (contMDiff_dpConstField (dpVec 0 1 0))
    have hs2 := ((contMDiff_dpExp 4).mul (contMDiff_dpField_coord hX 1)).smul_section
      (contMDiff_dpConstField (dpVec 0 0 1))
    refine (hs1.add_section hs2).congr fun p ↦ congrArg (TotalSpace.mk' E₃ p) ?_
    apply (tangentSpaceCastModel (𝓡 3) p).injective; ext i; fin_cases i <;> simp [dpPhiLin]
  inner_φ_φ p u v := by
    simp only [dileoPastore_inner_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.apply_symm_apply,
      dpPhiLin_apply_zero, dpPhiLin_apply_one, dpPhiLin_apply_two, dpEtaLin_apply,
      dp_exp6, dp_exp4, dp_expm2, dp_expm4]
    field_simp [Real.exp_ne_zero _]; ring

@[simp] theorem dileoPastoreKenmotsuStructure_ξ (p : DileoPastoreSpace) :
    dileoPastoreKenmotsuStructure.ξ p = (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      p).symm (WithLp.toLp 2 ![1, 0, 0]) := by
  simp [AlmostContactMetricStructure.ξ_def, dileoPastoreKenmotsuStructure, dpConstField, dpVec]

@[simp] theorem dileoPastoreKenmotsuStructure_η (p : DileoPastoreSpace)
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    dileoPastoreKenmotsuStructure.η p u =
      tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p u 0 := by
  simp [AlmostContactMetricStructure.η_def, dileoPastoreKenmotsuStructure]

@[simp] theorem dileoPastoreKenmotsuStructure_φ (p : DileoPastoreSpace)
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    let a := tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p u
    let t := p.ofWithMetric 0
    tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p
        (dileoPastoreKenmotsuStructure.φ p u) =
      WithLp.toLp 2 ![0, -Real.exp (-4 * t) * a 2, Real.exp (4 * t) * a 1] := by
  simp only [AlmostContactMetricStructure.φ_def, dileoPastoreKenmotsuStructure,
    LinearMap.comp_apply, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
    ContinuousLinearEquiv.apply_symm_apply]
  ext i; fin_cases i <;> simp

private theorem dp_covDerivPhi_const (u v : E₃) (p : DileoPastoreSpace) :
    tangentSpaceCastModel (𝓡 3) p
        (dileoPastoreKenmotsuStructure.covDerivPhi (dpConstField u) (dpConstField v) p) =
      dpVec (3 * Real.exp (2 * p.ofWithMetric 0) * u 1 * v 2 +
          Real.exp (2 * p.ofWithMetric 0) * u 2 * v 1)
        (-Real.exp (-4 * p.ofWithMetric 0) * v 0 * u 2)
        (-3 * Real.exp (4 * p.ofWithMetric 0) * v 0 * u 1) := by
  have hcov := (leviCivitaConnection (𝓡 3) DileoPastoreSpace).isCovariantDerivativeOnUniv
  let f1 : DileoPastoreSpace → ℝ := fun q ↦ (-v 2) * Real.exp (-4 * q.ofWithMetric 0)
  let f2 : DileoPastoreSpace → ℝ := fun q ↦ v 1 * Real.exp (4 * q.ofWithMetric 0)
  have hf1 : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f1 := contMDiff_const.mul (contMDiff_dpExp (-4))
  have hf2 : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f2 := contMDiff_const.mul (contMDiff_dpExp 4)
  rw [AlmostContactMetricStructure.covDerivPhi_def,
    show (fun q : DileoPastoreSpace ↦ dileoPastoreKenmotsuStructure.φ q (dpConstField v q)) =
        f1 • dpConstField (dpVec 0 1 0) + f2 • dpConstField (dpVec 0 0 1) from funext fun q ↦ by
      apply (tangentSpaceCastModel (𝓡 3) q).injective
      ext i; fin_cases i <;> simp [f1, f2, Pi.add_apply] <;> ring,
    hcov.add (((hf1.smul_section (contMDiff_dpConstField _)) p).mdifferentiableAt (by simp))
      (((hf2.smul_section (contMDiff_dpConstField _)) p).mdifferentiableAt (by simp))
      (Set.mem_univ p),
    add_apply, leviCivitaConnection_smul_dpConstField p ((hf1 p).mdifferentiableAt (by simp)),
    leviCivitaConnection_smul_dpConstField p ((hf2 p).mdifferentiableAt (by simp)),
    mvfderiv_const_mul_dpExp, mvfderiv_const_mul_dpExp, leviCivitaConnection_dpConstField]
  simp only [map_sub, map_add, map_smul, dileoPastoreKenmotsuStructure_φ, dpConstField_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  ext i; fin_cases i <;>
    simp [f1, f2, dpConnVec, dp_exp6, dp_exp4, dp_exp2, dp_expm2', dp_expm4'] <;>
    field_simp [Real.exp_ne_zero _] <;> ring

private theorem dp_covDerivPhi_eq {X Y : Π p : DileoPastoreSpace, TangentSpace (𝓡 3) p}
    (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (T% Y)) (p : DileoPastoreSpace) :
    let u := tangentSpaceCastModel (𝓡 3) p (X p)
    let v := tangentSpaceCastModel (𝓡 3) p (Y p)
    let t := p.ofWithMetric 0
    tangentSpaceCastModel (𝓡 3) p (dileoPastoreKenmotsuStructure.covDerivPhi X Y p) =
      dpVec (3 * Real.exp (2 * t) * u 1 * v 2 + Real.exp (2 * t) * u 2 * v 1)
        (-Real.exp (-4 * t) * v 0 * u 2) (-3 * Real.exp (4 * t) * v 0 * u 1) := by
  let S := dileoPastoreKenmotsuStructure; let u := tangentSpaceCastModel (𝓡 3) p (X p)
  have hXeq : S.covDerivPhi X Y p = S.covDerivPhi (dpConstField u) Y p := by
    simp only [AlmostContactMetricStructure.covDerivPhi_def,
      show X p = dpConstField u p by simp [u]]
  let f (i : Fin 3) := fun q : DileoPastoreSpace ↦ tangentSpaceCastModel (𝓡 3) q (Y q) i
  have hf (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (f i) := contMDiff_dpField_coord hY i
  have hs0 := (hf 0).smul_section (contMDiff_dpConstField (dpVec 1 0 0))
  have hs1 := (hf 1).smul_section (contMDiff_dpConstField (dpVec 0 1 0))
  have hs2 := (hf 2).smul_section (contMDiff_dpConstField (dpVec 0 0 1))
  rw [hXeq, show Y = f 0 • dpConstField (dpVec 1 0 0) +
      (f 1 • dpConstField (dpVec 0 1 0) + f 2 • dpConstField (dpVec 0 0 1)) from dpField_decomp Y,
    S.covDerivPhi_add_right _ hs0 (hs1.add_section hs2) p, S.covDerivPhi_add_right _ hs1 hs2 p,
    S.covDerivPhi_smul_right _ (hf 0) (contMDiff_dpConstField _) p,
    S.covDerivPhi_smul_right _ (hf 1) (contMDiff_dpConstField _) p,
    S.covDerivPhi_smul_right _ (hf 2) (contMDiff_dpConstField _) p,
    map_add, map_add, map_smul, map_smul, map_smul,
    dp_covDerivPhi_const, dp_covDerivPhi_const, dp_covDerivPhi_const]
  ext i; fin_cases i <;> simp [f, u] <;> ring

/-- `dileoPastoreKenmotsuStructure` is an almost Kenmotsu structure (`dη = 0`, `dΦ = 2 η ∧ Φ`). -/
theorem isAlmostKenmotsu_dileoPastore : dileoPastoreKenmotsuStructure.IsAlmostKenmotsu := by
  let S := dileoPastoreKenmotsuStructure
  refine ⟨fun X Y hX hY p ↦ ?_, fun X Y Z hX hY hZ p ↦ ?_⟩
  · have hcov (A : Π q : DileoPastoreSpace, TangentSpace (𝓡 3) q)
        {B : Π q : DileoPastoreSpace, TangentSpace (𝓡 3) q}
        (hB : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (T% B)) : S.covDerivEta A B p =
          3 * Real.exp (6 * p.ofWithMetric 0) * tangentSpaceCastModel (𝓡 3) p (A p) 1 *
            tangentSpaceCastModel (𝓡 3) p (B p) 1 - Real.exp (-2 * p.ofWithMetric 0) *
            tangentSpaceCastModel (𝓡 3) p (A p) 2 * tangentSpaceCastModel (𝓡 3) p (B p) 2 := by
      rw [S.covDerivEta_eq_inner_covDeriv_ξ A hB p,
        show S.ξ = dpConstField (dpVec 1 0 0) from funext fun q ↦ by
          simp [S, dileoPastoreKenmotsuStructure_ξ, dpVec],
        show A p = dpConstField (tangentSpaceCastModel (𝓡 3) p (A p)) p by simp,
        leviCivitaConnection_dpConstField, dileoPastore_inner_def]
      simp [dpConnVec]; ring
    rw [S.extDerivEta_eq_covDerivEta hX hY p, hcov X hY, hcov Y hX]; ring
  · rw [S.extDerivPhi_eq_covDerivPhi hX hY hZ p, dileoPastore_inner_def, dileoPastore_inner_def,
      dileoPastore_inner_def, dp_covDerivPhi_eq hZ p, dp_covDerivPhi_eq hX p,
      dp_covDerivPhi_eq hY p, AlmostContactMetricStructure.etaWedgePhi_def]
    simp only [AlmostContactMetricStructure.fundamentalForm_def, dileoPastore_inner_def,
      dileoPastoreKenmotsuStructure_η, dileoPastoreKenmotsuStructure_φ, dpVec_zero, dpVec_one,
      dpVec_two, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, dp_exp6, dp_exp4, dp_exp2, dp_expm2, dp_expm4]
    field_simp [Real.exp_ne_zero _]; ring

/-- Explicit formula for `h'` on `DileoPastoreSpace`: `h'(u₀, u₁, u₂) = (0, 2 u₁, -2 u₂)`. -/
theorem hPrime_dileoPastore (p : DileoPastoreSpace)
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) :
    let a := tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p u
    tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p
        (dileoPastoreKenmotsuStructure.hPrime p u) = WithLp.toLp 2 ![0, 2 * a 1, -2 * a 2] := by
  have hcov := isAlmostKenmotsu_dileoPastore.covDeriv_ξ_eq_hPrime p u
  let a := tangentSpaceCastModel (𝓡 3) p u
  have hu : u = dpConstField a p := by simp [a]
  rw [show dileoPastoreKenmotsuStructure.ξ = dpConstField (dpVec 1 0 0) from funext fun q ↦ by
      simp [dileoPastoreKenmotsuStructure_ξ, dpVec],
    hu, leviCivitaConnection_dpConstField, ← hu] at hcov
  have hh' : dileoPastoreKenmotsuStructure.hPrime p u =
      dpConstField (dpConnVec (p.ofWithMetric 0) a (dpVec 1 0 0)) p - u +
        dileoPastoreKenmotsuStructure.η p u • dpConstField (dpVec 1 0 0) p := by
    linear_combination (norm := module) hcov.symm
  rw [hh']; ext i; fin_cases i <;>
    simp [dpConnVec, a, dileoPastoreKenmotsuStructure_η] <;> ring

/-- Frame values of `h'` on `(e₀, e₁, e₂)`. -/
theorem hPrime_dpFrame (p : DileoPastoreSpace) :
    dileoPastoreKenmotsuStructure.hPrime p (dpFrame 0 p) = 0 ∧
      dileoPastoreKenmotsuStructure.hPrime p (dpFrame 1 p) = (2 : ℝ) • dpFrame 1 p ∧
      dileoPastoreKenmotsuStructure.hPrime p (dpFrame 2 p) = (-2 : ℝ) • dpFrame 2 p := by
  refine ⟨?_, ?_, ?_⟩ <;> apply (tangentSpaceCastModel (𝓡 3) p).injective <;>
    simp only [hPrime_dileoPastore, map_zero, map_smul, dpFrame_zero, dpFrame_one, dpFrame_two,
      ContinuousLinearEquiv.apply_symm_apply] <;> ext i <;> fin_cases i <;> simp <;> ring

/-- `h' ≠ 0` everywhere on `DileoPastoreSpace`. -/
theorem dileoPastore_hPrime_ne_zero (p : DileoPastoreSpace) :
    dileoPastoreKenmotsuStructure.hPrime p ≠ 0 := by
  intro h0; have h1 := congrArg (fun T ↦ T (dpFrame 1 p)) h0
  rw [(hPrime_dpFrame p).2.1, LinearMap.zero_apply] at h1
  have hn := congrArg norm h1
  rw [norm_smul, (orthonormal_dpFrame p).norm_eq_one 1, norm_zero] at hn; norm_num at hn

/-- `dileoPastoreKenmotsuStructure` is a `(-5, -2)'`-almost Kenmotsu structure. -/
theorem isKappaMuPrimeAlmostKenmotsu_dileoPastore :
    dileoPastoreKenmotsuStructure.IsKappaMuPrimeAlmostKenmotsu (-5) (-2) := by
  rw [AlmostContactMetricStructure.isKappaMuPrimeAlmostKenmotsu_iff]
  refine ⟨isAlmostKenmotsu_dileoPastore, fun p u v ↦ ?_⟩
  apply (tangentSpaceCastModel (𝓡 3) p).injective; rw [curvatureTensor_dileoPastore]
  simp only [map_add, map_sub, map_smul, dileoPastoreKenmotsuStructure_ξ,
    dileoPastoreKenmotsuStructure_η, hPrime_dileoPastore, ContinuousLinearEquiv.apply_symm_apply]
  ext i; fin_cases i <;> simp <;> ring

end AlmostKenmotsuStructure

/-! ### 4. Proper `(α, β)`-Ricci–Yamabe Solitons on `2λ - β r = 4 n k α` -/

section SolitonWitness

/-- The smooth soliton vector field `V_α(t, x, y) = -4 α x ∂_x - 12 α y ∂_y`. -/
def dileoPastoreSolitonField (alpha : ℝ) (p : DileoPastoreSpace) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p :=
  (-4 * alpha * p.ofWithMetric 1) • dpConstField (dpVec 0 1 0) p +
    (-12 * alpha * p.ofWithMetric 2) • dpConstField (dpVec 0 0 1) p

/-- Smoothness of `dileoPastoreSolitonField alpha`. -/
theorem contMDiff_dileoPastoreSolitonField (alpha : ℝ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))).tangent ∞ (T% (dileoPastoreSolitonField alpha)) :=
  ((contMDiff_const.mul (contMDiff_dpCoord 1)).smul_section
      (contMDiff_dpConstField (dpVec 0 1 0))).add_section
    ((contMDiff_const.mul (contMDiff_dpCoord 2)).smul_section
      (contMDiff_dpConstField (dpVec 0 0 1)))

private theorem leviCivitaConnection_dileoPastoreSolitonField (alpha : ℝ) (p : DileoPastoreSpace)
    (u : TangentSpace (𝓡 3) p) :
    let a := tangentSpaceCastModel (𝓡 3) p u
    let t := p.ofWithMetric 0
    tangentSpaceCastModel (𝓡 3) p
        (leviCivitaConnection (𝓡 3) DileoPastoreSpace (dileoPastoreSolitonField alpha) p u) =
      WithLp.toLp 2 ![
        12 * alpha * p.ofWithMetric 1 * Real.exp (6 * t) * a 1 -
          12 * alpha * p.ofWithMetric 2 * Real.exp (-2 * t) * a 2,
        -4 * alpha * a 1 - 12 * alpha * p.ofWithMetric 1 * a 0,
        -12 * alpha * a 2 + 12 * alpha * p.ofWithMetric 2 * a 0] := by
  have hcov := (leviCivitaConnection (𝓡 3) DileoPastoreSpace).isCovariantDerivativeOnUniv
  let f1 : DileoPastoreSpace → ℝ := fun q ↦ -4 * alpha * q.ofWithMetric 1
  let f2 : DileoPastoreSpace → ℝ := fun q ↦ -12 * alpha * q.ofWithMetric 2
  have hf1 : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f1 := contMDiff_const.mul (contMDiff_dpCoord 1)
  have hf2 : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f2 := contMDiff_const.mul (contMDiff_dpCoord 2)
  let a := tangentSpaceCastModel (𝓡 3) p u
  rw [show dileoPastoreSolitonField alpha =
      f1 • dpConstField (dpVec 0 1 0) + f2 • dpConstField (dpVec 0 0 1) from rfl,
    hcov.add (((hf1.smul_section (contMDiff_dpConstField _)) p).mdifferentiableAt (by simp))
      (((hf2.smul_section (contMDiff_dpConstField _)) p).mdifferentiableAt (by simp))
      (Set.mem_univ p),
    add_apply, show u = dpConstField a p by simp [a],
    leviCivitaConnection_smul_dpConstField p ((hf1 p).mdifferentiableAt (by simp)),
    leviCivitaConnection_smul_dpConstField p ((hf2 p).mdifferentiableAt (by simp)),
    mvfderiv_const_mul_dpCoord (-4 * alpha) 1 p a,
    mvfderiv_const_mul_dpCoord (-12 * alpha) 2 p a]
  ext i; fin_cases i <;> simp [f1, f2, dpConnVec, a] <;> ring

private theorem lieDerivMetric_dileoPastoreSolitonField (alpha : ℝ) (p : DileoPastoreSpace)
    (u v : TangentSpace (𝓡 3) p) :
    let a := tangentSpaceCastModel (𝓡 3) p u
    let b := tangentSpaceCastModel (𝓡 3) p v
    let t := p.ofWithMetric 0
    lieDerivMetric (𝓡 3) (dileoPastoreSolitonField alpha) p u v =
      -8 * alpha * Real.exp (6 * t) * (a 1 * b 1) -
        24 * alpha * Real.exp (-2 * t) * (a 2 * b 2) := by
  rw [lieDerivMetric_apply, dileoPastore_inner_def, dileoPastore_inner_def,
    leviCivitaConnection_dileoPastoreSolitonField, leviCivitaConnection_dileoPastoreSolitonField]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; ring

/-- Explicit `(α, β)`-Ricci–Yamabe solitons on `DileoPastoreSpace` with `λ = -10 α - 7 β`
(solving `𝓛_V g + 2α S = (2λ - β r) g` on `2λ - β r = 4 n k α`). -/
theorem isRicciYamabeSoliton_dileoPastore (alpha beta : ℝ) :
    IsRicciYamabeSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (dileoPastoreSolitonField alpha) (-10 * alpha - 7 * beta) alpha beta := by
  refine ⟨contMDiff_dileoPastoreSolitonField alpha, fun p u v ↦ ?_⟩
  rw [lieDerivMetric_dileoPastoreSolitonField, ricciTensor_dileoPastore,
    scalarCurvature_dileoPastore, dileoPastore_inner_def]; ring

/-- Concrete proper expanding `(2, 1)`-Ricci–Yamabe soliton (`λ = -27`) on `DileoPastoreSpace`. -/
theorem isRicciYamabeSoliton_dileoPastore_proper :
    IsRicciYamabeSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (dileoPastoreSolitonField 2) (-27) 2 1 ∧
      IsProperRicciYamabeSoliton 2 ∧ IsExpandingRYS (-27) := by
  refine ⟨?_, ⟨by norm_num, by norm_num⟩, by norm_num [isExpandingRYS_iff]⟩
  rw [show (-27 : ℝ) = -10 * 2 - 7 * 1 by norm_num]; exact isRicciYamabeSoliton_dileoPastore 2 1

end SolitonWitness

/-! ### 5. Scalar Curvature of `ℍ²(-4) × ℝ¹`, Non-Isometry, and Theorem 3.3 Sharpness -/

section NonIsometryAndSharpness

/-- Scalar curvature of the `3`-dimensional model product `ℍ²(-4) × ℝ¹` equals `-8`. -/
theorem scalarCurvature_hypNegFourProdEuclideanModel_one (q : HypNegFourProdEuclideanModel 1) :
    let _ : T2Space (HypNegFourModel 1) :=
      (WithMetric.homeomorph
        (hyperbolicModelMetric 1 (by norm_num : (-4 : ℝ) < 0))).isEmbedding.t2Space
    (leviCivitaConnection (𝓘(ℝ, HypNegFourModelVec 1).prod (𝓡 1))
      (HypNegFourProdEuclideanModel 1)).scalarCurvature q = -8 := by
  intro _
  let gH := hyperbolicModelMetric 1 (by norm_num : (-4 : ℝ) < 0)
  let g0 := (UpperHalfSpace.riemannianMetric (E := EuclideanSpace ℝ (Fin 1))).ofLE (m := ∞) le_top
  have hg0_scal : g0.scalarCurvature q.1.ofWithMetric = -2 := by
    rw [g0.scalarCurvature_eq_scalarCurvature_leviCivitaConnection
      (ContMDiffRiemannianMetric.toRiemannianMetric_ofLE _ _).symm q.1.ofWithMetric]
    have hric : (leviCivitaConnection 𝓘(ℝ, HypNegFourModelVec 1)
        (UpperHalfSpace (EuclideanSpace ℝ (Fin 1)))).ricciTensor q.1.ofWithMetric =
        (-1 : ℝ) • innerₗ (TangentSpace 𝓘(ℝ, HypNegFourModelVec 1) q.1.ofWithMetric) := by
      ext u v; rw [UpperHalfSpace.ricciTensor_eq]; simp
    rw [scalarCurvature_eq_of_ricciTensor_eq_smul_inner _ q.1.ofWithMetric (-1) hric,
      TauCeti.finrank_tangentSpace,
      (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 1) × ℝ)).finrank_eq,
      Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]; norm_num
  let _ : RiemannianBundle (fun x : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) ↦
      TangentSpace 𝓘(ℝ, HypNegFourModelVec 1) x) := ⟨gH.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, HypNegFourModelVec 1) ∞ (HypNegFourModelVec 1)
      (fun x : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) ↦
        TangentSpace 𝓘(ℝ, HypNegFourModelVec 1) x) := Bundle.instIsContMDiffRiemannianBundle gH
  let Φ : RiemannianIsometry 𝓘(ℝ, HypNegFourModelVec 1) 𝓘(ℝ, HypNegFourModelVec 1)
      (HypNegFourModel 1) (UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) :=
    { toDiffeomorph := WithMetric.diffeomorph gH ∞
      inner_mfderiv' := fun x v w ↦ by
        rw [show ⇑(WithMetric.diffeomorph gH ∞) = WithMetric.ofWithMetric from
          WithMetric.coe_diffeomorph ∞, WithMetric.inner_def]; rfl }
  have hprod := scalarCurvature_leviCivitaConnection_prod
    (I := 𝓘(ℝ, HypNegFourModelVec 1)) (J := 𝓡 1) q
  have hflat : (leviCivitaConnection (𝓡 1) (EuclideanSpace ℝ (Fin 1))).scalarCurvature q.2 = 0 :=
    scalarCurvature_leviCivitaConnection_model_space q.2
  have hisom := Φ.isLocalRiemannianIsometry.scalarCurvature_map q.1
  have hof : (Φ q.1 : UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) = q.1.ofWithMetric :=
    congrFun (WithMetric.coe_diffeomorph (g := gH) ∞) q.1
  rw [hof] at hisom
  have hgH_scal : gH.scalarCurvature q.1.ofWithMetric = -8 := by
    have hresc := Bundle.ContMDiffRiemannianMetric.scalarCurvature_rescale_const g0
      (by norm_num : 0 < (-(-4 : ℝ))⁻¹) q.1.ofWithMetric
    change gH.scalarCurvature q.1.ofWithMetric = ((-(-4 : ℝ))⁻¹)⁻¹ * g0.scalarCurvature _ at hresc
    rw [hresc, hg0_scal]; norm_num
  have hdef : (leviCivitaConnection 𝓘(ℝ, HypNegFourModelVec 1)
      (UpperHalfSpace (EuclideanSpace ℝ (Fin 1)))).scalarCurvature q.1.ofWithMetric =
      gH.scalarCurvature q.1.ofWithMetric := (gH.scalarCurvature_def q.1.ofWithMetric).symm
  linarith [hprod, hflat, hisom, hdef, hgH_scal]

/-- `DileoPastoreSpace` is **not** locally isometric to `ℍ²(-4) × ℝ¹` (`r = -14 ≠ -8`). -/
theorem not_isLocallyIsometricToHypNegFourProdEuclidean_dileoPastore :
    ¬ IsLocallyIsometricToHypNegFourProdEuclidean 1
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) DileoPastoreSpace := by
  intro hiso; rw [isLocallyIsometricToHypNegFourProdEuclidean_def] at hiso
  let _ : T2Space (HypNegFourModel 1) :=
    (WithMetric.homeomorph
      (hyperbolicModelMetric 1 (by norm_num : (-4 : ℝ) < 0))).isEmbedding.t2Space
  let p₀ : DileoPastoreSpace := WithMetric.toWithMetric dileoPastoreMetric 0
  obtain ⟨U, hp₀, W, ⟨Φ⟩⟩ := hiso p₀
  let u₀ : U := ⟨p₀, hp₀⟩; let w₀ : W := Φ u₀
  have h1 := (isLocalRiemannianIsometry_subtypeVal (I := 𝓡 3) U).scalarCurvature_map u₀
  have h2 := Φ.isLocalRiemannianIsometry.scalarCurvature_map u₀
  have h3 := (isLocalRiemannianIsometry_subtypeVal
    (I := 𝓘(ℝ, HypNegFourModelVec 1).prod (𝓡 1)) W).scalarCurvature_map w₀
  have hdp := scalarCurvature_dileoPastore p₀
  have hmod := scalarCurvature_hypNegFourProdEuclideanModel_one w₀.1
  change (leviCivitaConnection (𝓡 3) DileoPastoreSpace).scalarCurvature p₀ = _ at h1
  change (leviCivitaConnection (𝓘(ℝ, HypNegFourModelVec 1).prod (𝓡 1)) W).scalarCurvature w₀ =
    (leviCivitaConnection (𝓡 3) U).scalarCurvature u₀ at h2
  change (leviCivitaConnection (𝓘(ℝ, HypNegFourModelVec 1).prod (𝓡 1))
    (HypNegFourProdEuclideanModel 1)).scalarCurvature w₀.1 = _ at h3
  linarith

/-- **Theorem 3.3 sharpness witness**: `DileoPastoreSpace` is a `3`-dimensional (`n = 1`)
`(-5, -2)'`-almost Kenmotsu manifold with `h' ≠ 0` admitting explicit `(α, β)`-Ricci–Yamabe
solitons on `2λ - β r = 4 n k α`, not locally isometric to `ℍ²(-4) × ℝ¹`. -/
theorem dileoPastore_theorem3_3_sharpness (alpha beta : ℝ) :
    let lam := -10 * alpha - 7 * beta
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 * 1 + 1 ∧
      dileoPastoreKenmotsuStructure.IsKappaMuPrimeAlmostKenmotsu (-5) (-2) ∧
      (∀ p : DileoPastoreSpace, dileoPastoreKenmotsuStructure.hPrime p ≠ 0) ∧
      IsRicciYamabeSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (dileoPastoreSolitonField alpha) lam alpha beta ∧
      (∀ p : DileoPastoreSpace,
        2 * lam - beta * (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          DileoPastoreSpace).scalarCurvature p = 4 * (1 : ℝ) * (-5) * alpha) ∧
      ¬ IsLocallyIsometricToHypNegFourProdEuclidean 1
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) DileoPastoreSpace := by
  refine ⟨by simp, isKappaMuPrimeAlmostKenmotsu_dileoPastore, dileoPastore_hPrime_ne_zero,
    isRicciYamabeSoliton_dileoPastore alpha beta, fun p ↦ ?_,
    not_isLocallyIsometricToHypNegFourProdEuclidean_dileoPastore⟩
  rw [scalarCurvature_dileoPastore]; ring

/-- Existential sharpness witness for Theorem 3.3 (`main.tex` lines 226–228). -/
theorem exists_kappaMuPrime_proper_rys_not_locallyIsometric :
    ∃ (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : T2Space M) (_ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M)
      (_ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x))
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (EuclideanSpace ℝ (Fin 3))
        (fun x : M ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x))
      (S : AlmostContactMetricStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
      (V : Π x : M, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x)
      (k μ lam alpha beta : ℝ),
      S.IsKappaMuPrimeAlmostKenmotsu k μ ∧ (∀ x : M, S.hPrime x ≠ 0) ∧
      IsRicciYamabeSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) V lam alpha beta ∧
      IsProperRicciYamabeSoliton alpha ∧ IsExpandingRYS lam ∧
      (∀ x : M, 2 * lam - beta *
        (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M).scalarCurvature x =
        4 * (1 : ℝ) * k * alpha) ∧
      ¬ IsLocallyIsometricToHypNegFourProdEuclidean 1
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M := by
  have hsh := dileoPastore_theorem3_3_sharpness 2 1
  refine ⟨DileoPastoreSpace, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, dileoPastoreKenmotsuStructure, dileoPastoreSolitonField 2,
    -5, -2, -27, 2, 1, hsh.2.1, hsh.2.2.1, ?_, ⟨by norm_num, by norm_num⟩,
    by norm_num [isExpandingRYS_iff], ?_, hsh.2.2.2.2.2⟩
  · rw [show (-27 : ℝ) = -10 * 2 - 7 * 1 by norm_num]; exact hsh.2.2.2.1
  · intro x; rw [show (-27 : ℝ) = -10 * 2 - 7 * 1 by norm_num]
    simpa [mul_assoc] using hsh.2.2.2.2.1 x

/-- **Corollary 3.7 non-vacuity witness**: on `DileoPastoreSpace` (`k = -5 ≠ -2`, `h' ≠ 0`),
the constant potential `f = 0` gives a gradient `(0, 1)`-Ricci–Yamabe soliton with `λ = -7`. -/
theorem isGradientRicciYamabeSoliton_dileoPastore_zero :
    IsGradientRicciYamabeSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun _ : DileoPastoreSpace ↦ (0 : ℝ)) (-7) 0 1 := by
  rw [grys_iff_rys_mgradient contMDiff_const, mgradient_const]
  have h0 : dileoPastoreSolitonField 0 = 0 := by
    funext p
    simp [dileoPastoreSolitonField]
  have h := isRicciYamabeSoliton_dileoPastore 0 1
  rw [h0] at h
  simpa using h

end NonIsometryAndSharpness

end Papers.arxiv_2005_02322

end
