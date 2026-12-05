module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adem Kaya, "Application of adapted-bubbles
   to the Helmholtz equation with large wave numbers in 2d", arXiv:2011.11021,
   https://arxiv.org/abs/2011.11021, DOI: https://doi.org/10.4208/nmtma.OA-2022-0083. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.AEDisjoint
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-!
# Planar Triangles, Two-Dimensional Lebesgue Integration & Barycentric $\mathbb{P}_1$ Elements

This module develops the genuine two-dimensional calculus, planar triangle geometry,
change-of-variables Lebesgue integration, and $\mathbb{P}_1$ barycentric basis theory needed for
the two-dimensional residual-free bubble and hexagonal finite-element analysis of Adem Kaya,
*Application of adapted-bubbles to the Helmholtz equation with large wave numbers in 2d*
(`arXiv:2011.11021v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2011_11021.partialDeriv2D`, `grad2D`, `dot2D`, `laplacian2D`, `helmholtzOp2D`:
  iterated partial derivatives, spatial gradient, Euclidean dot product, Laplacian, and Helmholtz
  differential operator $-\Delta u - c^2 u$ on `ℝ × ℝ`.
- `Papers.arxiv_2011_11021.planeWave2DSinCos`, `planeWave2DCosSin`: exact smooth plane-wave
  solutions of the homogeneous two-dimensional Helmholtz equation.
- `Papers.arxiv_2011_11021.paperDomainVertices`, `paperEquilateralDomain`, `stdEquilateralTri`,
  `IsEquilateralTri`: planar triangular domains and metric equilateral triangles of side length $h$.
- `Papers.arxiv_2011_11021.triSignedArea`, `triSet`, `triCentroid`, `triMap`, `refTriSet`,
  `integral_triSet_eq_iterated`, `volume_real_triSet`: affine reference chart and genuine 2D
  Lebesgue Jacobian change-of-variables formula onto iterated interval integrals.
- `Papers.arxiv_2011_11021.triBarycentric`: affine $\mathbb{P}_1$ barycentric basis functions on
  arbitrary non-degenerate triangles, with exact 2D Lebesgue stiffness and mass integrals on
  equilateral elements.

## Source correspondence

- Two-dimensional Helmholtz boundary value problem and plane-wave solutions:
  Section 4, Eq. (17) (lines 557–566, 655).
- Printed domain vertex coordinates (`arXiv:2011.11021v2`, Section 4, line 557): the prose lists
  vertices $(0,0)$, $(0,1)$, and $(0.5, \sqrt{3}/2)$, which fail equilaterality on the third edge
  (`not_isEquilateralTri_paperDomainVertices`), whereas `stdEquilateralTri (0, 0) 1` forms a unit
  equilateral triangle (`isEquilateralTri_stdEquilateralTri`).
-/

public section

open scoped Topology
open MeasureTheory

namespace Papers.arxiv_2011_11021

/-! ### 1. Two-Dimensional Calculus, Helmholtz Operator & Plane Waves -/

/-- Mixed partial derivative $\partial_x^p \partial_y^q u(z)$ on $\mathbb{R} \times \mathbb{R}$,
defined via iterated one-dimensional `iteratedDeriv`. -/
noncomputable def partialDeriv2D (p q : ℕ) (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  iteratedDeriv p (fun x ↦ iteratedDeriv q (fun y ↦ u (x, y)) z.2) z.1

theorem partialDeriv2D_def (p q : ℕ) (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    partialDeriv2D p q u z =
      iteratedDeriv p (fun x ↦ iteratedDeriv q (fun y ↦ u (x, y)) z.2) z.1 := by
  rfl

@[simp, grind =]
theorem partialDeriv2D_zero_zero (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    partialDeriv2D 0 0 u z = u z := by
  simp [partialDeriv2D]

@[simp, grind =]
theorem partialDeriv2D_one_zero (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    partialDeriv2D 1 0 u z = deriv (fun x ↦ u (x, z.2)) z.1 := by
  simp [partialDeriv2D]

@[simp, grind =]
theorem partialDeriv2D_zero_one (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    partialDeriv2D 0 1 u z = deriv (fun y ↦ u (z.1, y)) z.2 := by
  simp [partialDeriv2D]

theorem partialDeriv2D_succ_left (p q : ℕ) (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    partialDeriv2D (p + 1) q u z = deriv (fun x ↦ partialDeriv2D p q u (x, z.2)) z.1 := by
  rw [partialDeriv2D_def, iteratedDeriv_succ]; rfl

theorem partialDeriv2D_zero_succ (q : ℕ) (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    partialDeriv2D 0 (q + 1) u z = deriv (fun y ↦ partialDeriv2D 0 q u (z.1, y)) z.2 := by
  rw [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_succ]; rfl

theorem partialDeriv2D_two_zero (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    partialDeriv2D 2 0 u z = deriv (fun x ↦ deriv (fun x' ↦ u (x', z.2)) x) z.1 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, partialDeriv2D_succ_left]; simp

theorem partialDeriv2D_zero_two (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    partialDeriv2D 0 2 u z = deriv (fun y ↦ deriv (fun y' ↦ u (z.1, y')) y) z.2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, partialDeriv2D_zero_succ]; simp

/-- Spatial gradient $(\partial_x u(z), \partial_y u(z))$ on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def grad2D (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (partialDeriv2D 1 0 u z, partialDeriv2D 0 1 u z)

theorem grad2D_def (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    grad2D u z = (partialDeriv2D 1 0 u z, partialDeriv2D 0 1 u z) := by rfl

@[simp, grind =]
theorem grad2D_fst (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    (grad2D u z).1 = partialDeriv2D 1 0 u z := by rfl

@[simp, grind =]
theorem grad2D_snd (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    (grad2D u z).2 = partialDeriv2D 0 1 u z := by rfl

theorem grad2D_eq_of_eventuallyEq {u v : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (h : u =ᶠ[𝓝 z] v) :
    grad2D u z = grad2D v z := by
  have hx : (fun x ↦ u (x, z.2)) =ᶠ[𝓝 z.1] (fun x ↦ v (x, z.2)) :=
    ((continuous_id.prodMk continuous_const : Continuous fun x : ℝ ↦ (x, z.2))).continuousAt
      |>.eventually h
  have hy : (fun y ↦ u (z.1, y)) =ᶠ[𝓝 z.2] (fun y ↦ v (z.1, y)) :=
    ((continuous_const.prodMk continuous_id : Continuous fun y : ℝ ↦ (z.1, y))).continuousAt
      |>.eventually h
  ext <;> simp [hx.deriv_eq, hy.deriv_eq]

/-- Euclidean dot product $v_1 w_1 + v_2 w_2$ on $\mathbb{R} \times \mathbb{R}$. -/
def dot2D (v w : ℝ × ℝ) : ℝ :=
  v.1 * w.1 + v.2 * w.2

theorem dot2D_def (v w : ℝ × ℝ) : dot2D v w = v.1 * w.1 + v.2 * w.2 := by rfl

@[simp, grind =]
theorem dot2D_apply (v w : ℝ × ℝ) : dot2D v w = v.1 * w.1 + v.2 * w.2 := by rfl

theorem dot2D_comm (v w : ℝ × ℝ) : dot2D v w = dot2D w v := by simp [mul_comm]

theorem dot2D_zero_left (w : ℝ × ℝ) : dot2D 0 w = 0 := by simp

theorem dot2D_zero_right (v : ℝ × ℝ) : dot2D v 0 = 0 := by simp

theorem dot2D_add_left (u v w : ℝ × ℝ) : dot2D (u + v) w = dot2D u w + dot2D v w := by
  simp [add_mul, add_add_add_comm]

theorem dot2D_add_right (u v w : ℝ × ℝ) : dot2D u (v + w) = dot2D u v + dot2D u w := by
  simp [mul_add, add_add_add_comm]

theorem dot2D_smul_left (a : ℝ) (v w : ℝ × ℝ) : dot2D (a • v) w = a * dot2D v w := by
  simp [mul_add, mul_assoc]

theorem dot2D_smul_right (a : ℝ) (v w : ℝ × ℝ) : dot2D v (a • w) = a * dot2D v w := by
  simp [mul_add, mul_left_comm]

theorem dot2D_self_nonneg (v : ℝ × ℝ) : 0 ≤ dot2D v v := by
  rw [dot2D_apply]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- Two-dimensional Laplacian $\partial_x^2 u(z) + \partial_y^2 u(z)$. -/
noncomputable def laplacian2D (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  partialDeriv2D 2 0 u z + partialDeriv2D 0 2 u z

theorem laplacian2D_def (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    laplacian2D u z = partialDeriv2D 2 0 u z + partialDeriv2D 0 2 u z := by rfl

@[simp, grind =]
theorem laplacian2D_apply (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    laplacian2D u z = partialDeriv2D 2 0 u z + partialDeriv2D 0 2 u z := by rfl

/-- Homogeneous two-dimensional Helmholtz differential operator $-\Delta u(z) - c^2 u(z)$. -/
noncomputable def helmholtzOp2D (c : ℝ) (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  -laplacian2D u z - c ^ 2 * u z

theorem helmholtzOp2D_def (c : ℝ) (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    helmholtzOp2D c u z = -laplacian2D u z - c ^ 2 * u z := by rfl

@[simp, grind =]
theorem helmholtzOp2D_apply (c : ℝ) (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    helmholtzOp2D c u z = -laplacian2D u z - c ^ 2 * u z := by rfl

/-- Exact plane-wave solution $\sin(c x \sin \theta + c y \cos \theta)$ of the 2D Helmholtz
equation. -/
noncomputable def planeWave2DSinCos (c θ : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.sin (c * z.1 * Real.sin θ + c * z.2 * Real.cos θ)

theorem planeWave2DSinCos_def (c θ : ℝ) (z : ℝ × ℝ) :
    planeWave2DSinCos c θ z = Real.sin (c * z.1 * Real.sin θ + c * z.2 * Real.cos θ) := by rfl

@[simp, grind =]
theorem planeWave2DSinCos_apply (c θ : ℝ) (z : ℝ × ℝ) :
    planeWave2DSinCos c θ z = Real.sin (c * z.1 * Real.sin θ + c * z.2 * Real.cos θ) := by rfl

/-- Exact plane-wave solution $\sin(c \cos \theta \, x + c \sin \theta \, y)$ of the 2D Helmholtz
equation. -/
noncomputable def planeWave2DCosSin (c θ : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2)

theorem planeWave2DCosSin_def (c θ : ℝ) (z : ℝ × ℝ) :
    planeWave2DCosSin c θ z = Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2) := by rfl

@[simp, grind =]
theorem planeWave2DCosSin_apply (c θ : ℝ) (z : ℝ × ℝ) :
    planeWave2DCosSin c θ z = Real.sin (c * Real.cos θ * z.1 + c * Real.sin θ * z.2) := by rfl

/-- Any general plane-wave linear combination $A \cos(k_1 x + k_2 y) + B \sin(k_1 x + k_2 y)$ with
$k_1^2 + k_2^2 = c^2$ satisfies $-\Delta u - c^2 u = 0$ everywhere on
$\mathbb{R} \times \mathbb{R}$. -/
theorem helmholtzOp2D_linearComb_cos_sin {c k₁ k₂ : ℝ} (hk : k₁ ^ 2 + k₂ ^ 2 = c ^ 2)
    (A B : ℝ) (z : ℝ × ℝ) :
    helmholtzOp2D c
      (fun w : ℝ × ℝ ↦ A * Real.cos (k₁ * w.1 + k₂ * w.2) + B * Real.sin (k₁ * w.1 + k₂ * w.2))
      z = 0 := by
  have hx1 : ∀ x : ℝ,
      deriv (fun x' ↦ A * Real.cos (k₁ * x' + k₂ * z.2) + B * Real.sin (k₁ * x' + k₂ * z.2)) x =
        (-A * k₁) * Real.sin (k₁ * x + k₂ * z.2) + (B * k₁) * Real.cos (k₁ * x + k₂ * z.2) := by
    intro x
    have hφ : HasDerivAt (fun x' : ℝ ↦ k₁ * x' + k₂ * z.2) k₁ x := by
      simpa using ((hasDerivAt_id x).const_mul k₁).add_const (k₂ * z.2)
    have h : HasDerivAt
        (fun x' ↦ A * Real.cos (k₁ * x' + k₂ * z.2) + B * Real.sin (k₁ * x' + k₂ * z.2))
        (A * (-Real.sin (k₁ * x + k₂ * z.2) * k₁) +
          B * (Real.cos (k₁ * x + k₂ * z.2) * k₁)) x :=
      (hφ.cos.const_mul A).add (hφ.sin.const_mul B)
    rw [h.deriv]; ring
  have hx2 :
      deriv (fun x ↦ (-A * k₁) * Real.sin (k₁ * x + k₂ * z.2) +
        (B * k₁) * Real.cos (k₁ * x + k₂ * z.2)) z.1 =
        -(k₁ ^ 2) *
          (A * Real.cos (k₁ * z.1 + k₂ * z.2) + B * Real.sin (k₁ * z.1 + k₂ * z.2)) := by
    have hφ : HasDerivAt (fun x' : ℝ ↦ k₁ * x' + k₂ * z.2) k₁ z.1 := by
      simpa using ((hasDerivAt_id z.1).const_mul k₁).add_const (k₂ * z.2)
    have h : HasDerivAt
        (fun x ↦ (-A * k₁) * Real.sin (k₁ * x + k₂ * z.2) +
          (B * k₁) * Real.cos (k₁ * x + k₂ * z.2))
        ((-A * k₁) * (Real.cos (k₁ * z.1 + k₂ * z.2) * k₁) +
          (B * k₁) * (-Real.sin (k₁ * z.1 + k₂ * z.2) * k₁)) z.1 :=
      (hφ.sin.const_mul (-A * k₁)).add (hφ.cos.const_mul (B * k₁))
    rw [h.deriv]; ring
  have hy1 : ∀ y : ℝ,
      deriv (fun y' ↦ A * Real.cos (k₁ * z.1 + k₂ * y') + B * Real.sin (k₁ * z.1 + k₂ * y')) y =
        (-A * k₂) * Real.sin (k₁ * z.1 + k₂ * y) + (B * k₂) * Real.cos (k₁ * z.1 + k₂ * y) := by
    intro y
    have hφ : HasDerivAt (fun y' : ℝ ↦ k₁ * z.1 + k₂ * y') k₂ y := by
      simpa using ((hasDerivAt_id y).const_mul k₂).const_add (k₁ * z.1)
    have h : HasDerivAt
        (fun y' ↦ A * Real.cos (k₁ * z.1 + k₂ * y') + B * Real.sin (k₁ * z.1 + k₂ * y'))
        (A * (-Real.sin (k₁ * z.1 + k₂ * y) * k₂) +
          B * (Real.cos (k₁ * z.1 + k₂ * y) * k₂)) y :=
      (hφ.cos.const_mul A).add (hφ.sin.const_mul B)
    rw [h.deriv]; ring
  have hy2 :
      deriv (fun y ↦ (-A * k₂) * Real.sin (k₁ * z.1 + k₂ * y) +
        (B * k₂) * Real.cos (k₁ * z.1 + k₂ * y)) z.2 =
        -(k₂ ^ 2) *
          (A * Real.cos (k₁ * z.1 + k₂ * z.2) + B * Real.sin (k₁ * z.1 + k₂ * z.2)) := by
    have hφ : HasDerivAt (fun y' : ℝ ↦ k₁ * z.1 + k₂ * y') k₂ z.2 := by
      simpa using ((hasDerivAt_id z.2).const_mul k₂).const_add (k₁ * z.1)
    have h : HasDerivAt
        (fun y ↦ (-A * k₂) * Real.sin (k₁ * z.1 + k₂ * y) +
          (B * k₂) * Real.cos (k₁ * z.1 + k₂ * y))
        ((-A * k₂) * (Real.cos (k₁ * z.1 + k₂ * z.2) * k₂) +
          (B * k₂) * (-Real.sin (k₁ * z.1 + k₂ * z.2) * k₂)) z.2 :=
      (hφ.sin.const_mul (-A * k₂)).add (hφ.cos.const_mul (B * k₂))
    rw [h.deriv]; ring
  rw [helmholtzOp2D_def, laplacian2D_def, partialDeriv2D_two_zero, partialDeriv2D_zero_two]
  simp only [hx1, hx2, hy1, hy2]
  linear_combination
    (A * Real.cos (k₁ * z.1 + k₂ * z.2) + B * Real.sin (k₁ * z.1 + k₂ * z.2)) * hk

theorem contDiff_planeWave2DSinCos (c θ : ℝ) : ContDiff ℝ ⊤ (planeWave2DSinCos c θ) := by
  unfold planeWave2DSinCos; fun_prop

theorem contDiff_planeWave2DCosSin (c θ : ℝ) : ContDiff ℝ ⊤ (planeWave2DCosSin c θ) := by
  unfold planeWave2DCosSin; fun_prop

@[grind =]
theorem helmholtzOp2D_planeWave2DSinCos (c θ : ℝ) (z : ℝ × ℝ) :
    helmholtzOp2D c (planeWave2DSinCos c θ) z = 0 := by
  have hk : (c * Real.sin θ) ^ 2 + (c * Real.cos θ) ^ 2 = c ^ 2 := by
    calc (c * Real.sin θ) ^ 2 + (c * Real.cos θ) ^ 2
        = c ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = c ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have hfn : planeWave2DSinCos c θ =
      fun w : ℝ × ℝ ↦ 0 * Real.cos ((c * Real.sin θ) * w.1 + (c * Real.cos θ) * w.2) +
        1 * Real.sin ((c * Real.sin θ) * w.1 + (c * Real.cos θ) * w.2) := by
    ext w; simp [mul_right_comm]
  rw [hfn]
  exact helmholtzOp2D_linearComb_cos_sin hk 0 1 z

@[grind =]
theorem helmholtzOp2D_planeWave2DCosSin (c θ : ℝ) (z : ℝ × ℝ) :
    helmholtzOp2D c (planeWave2DCosSin c θ) z = 0 := by
  have hk : (c * Real.cos θ) ^ 2 + (c * Real.sin θ) ^ 2 = c ^ 2 := by
    calc (c * Real.cos θ) ^ 2 + (c * Real.sin θ) ^ 2
        = c ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = c ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hfn : planeWave2DCosSin c θ =
      fun w : ℝ × ℝ ↦ 0 * Real.cos ((c * Real.cos θ) * w.1 + (c * Real.sin θ) * w.2) +
        1 * Real.sin ((c * Real.cos θ) * w.1 + (c * Real.sin θ) * w.2) := by
    ext w; simp
  rw [hfn]
  exact helmholtzOp2D_linearComb_cos_sin hk 0 1 z

/-! ### 2. Planar Triangles, Lebesgue Jacobian Formula & Barycentric $\mathbb{P}_1$ Basis -/

/-- Signed area $\frac{1}{2}((x_1 - x_0)(y_2 - y_0) - (x_2 - x_0)(y_1 - y_0))$ of a planar
triangle with vertices $V_0, V_1, V_2 \in \mathbb{R} \times \mathbb{R}$. -/
noncomputable def triSignedArea (V : Fin 3 → ℝ × ℝ) : ℝ :=
  (((V 1).1 - (V 0).1) * ((V 2).2 - (V 0).2) -
    ((V 2).1 - (V 0).1) * ((V 1).2 - (V 0).2)) / 2

theorem triSignedArea_def (V : Fin 3 → ℝ × ℝ) :
    triSignedArea V =
      (((V 1).1 - (V 0).1) * ((V 2).2 - (V 0).2) -
        ((V 2).1 - (V 0).1) * ((V 1).2 - (V 0).2)) / 2 := by rfl

/-- Closed planar triangle $\mathrm{conv}\{V_0, V_1, V_2\} \subseteq
\mathbb{R} \times \mathbb{R}$. -/
def triSet (V : Fin 3 → ℝ × ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ (Set.range V)

theorem triSet_def (V : Fin 3 → ℝ × ℝ) : triSet V = convexHull ℝ (Set.range V) := by rfl

/-- Centroid $\frac{1}{3}(V_0 + V_1 + V_2)$ of a planar triangle. -/
noncomputable def triCentroid (V : Fin 3 → ℝ × ℝ) : ℝ × ℝ :=
  (1 / 3 : ℝ) • V 0 + (1 / 3 : ℝ) • V 1 + (1 / 3 : ℝ) • V 2

theorem triCentroid_def (V : Fin 3 → ℝ × ℝ) :
    triCentroid V = (1 / 3 : ℝ) • V 0 + (1 / 3 : ℝ) • V 1 + (1 / 3 : ℝ) • V 2 := by rfl

@[simp, grind =]
theorem triCentroid_fst (V : Fin 3 → ℝ × ℝ) :
    (triCentroid V).1 = ((V 0).1 + (V 1).1 + (V 2).1) / 3 := by
  simp [triCentroid]; ring

@[simp, grind =]
theorem triCentroid_snd (V : Fin 3 → ℝ × ℝ) :
    (triCentroid V).2 = ((V 0).2 + (V 1).2 + (V 2).2) / 3 := by
  simp [triCentroid]; ring

/-- Reference right-triangle simplex $\{(s, t) \in \mathbb{R}^2 \mid s \ge 0,\; t \ge 0,\;
s + t \le 1\}$. -/
def refTriSet : Set (ℝ × ℝ) :=
  {st : ℝ × ℝ | 0 ≤ st.1 ∧ 0 ≤ st.2 ∧ st.1 + st.2 ≤ 1}

theorem refTriSet_def : refTriSet = {st : ℝ × ℝ | 0 ≤ st.1 ∧ 0 ≤ st.2 ∧ st.1 + st.2 ≤ 1} := by rfl

@[simp, grind =]
theorem mem_refTriSet {st : ℝ × ℝ} :
    st ∈ refTriSet ↔ 0 ≤ st.1 ∧ 0 ≤ st.2 ∧ st.1 + st.2 ≤ 1 := by rfl

/-- Affine reference chart $(s, t) \mapsto V_0 + s (V_1 - V_0) + t (V_2 - V_0)$ mapping
`refTriSet` onto `triSet V`. -/
def triMap (V : Fin 3 → ℝ × ℝ) (st : ℝ × ℝ) : ℝ × ℝ :=
  V 0 + st.1 • (V 1 - V 0) + st.2 • (V 2 - V 0)

theorem triMap_def (V : Fin 3 → ℝ × ℝ) (st : ℝ × ℝ) :
    triMap V st = V 0 + st.1 • (V 1 - V 0) + st.2 • (V 2 - V 0) := by rfl

@[simp, grind =]
theorem triMap_fst (V : Fin 3 → ℝ × ℝ) (st : ℝ × ℝ) :
    (triMap V st).1 =
      (V 0).1 + st.1 * ((V 1).1 - (V 0).1) + st.2 * ((V 2).1 - (V 0).1) := by rfl

@[simp, grind =]
theorem triMap_snd (V : Fin 3 → ℝ × ℝ) (st : ℝ × ℝ) :
    (triMap V st).2 =
      (V 0).2 + st.1 * ((V 1).2 - (V 0).2) + st.2 * ((V 2).2 - (V 0).2) := by rfl

@[simp]
theorem triMap_zero_zero (V : Fin 3 → ℝ × ℝ) : triMap V (0, 0) = V 0 := by ext <;> simp

@[simp]
theorem triMap_one_zero (V : Fin 3 → ℝ × ℝ) : triMap V (1, 0) = V 1 := by ext <;> simp

@[simp]
theorem triMap_zero_one (V : Fin 3 → ℝ × ℝ) : triMap V (0, 1) = V 2 := by ext <;> simp

theorem isClosed_refTriSet : IsClosed refTriSet :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

theorem measurableSet_refTriSet : MeasurableSet refTriSet :=
  isClosed_refTriSet.measurableSet

theorem isCompact_refTriSet : IsCompact refTriSet := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_refTriSet ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
  refine ⟨1, fun st ⟨hs, ht, hst1⟩ ↦ ?_⟩
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
  simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_0_eq_abs]
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem continuous_triMap (V : Fin 3 → ℝ × ℝ) : Continuous (triMap V) := by
  unfold triMap; fun_prop

theorem image_triMap_refTriSet (V : Fin 3 → ℝ × ℝ) :
    triMap V '' refTriSet = triSet V := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, rfl⟩
    rw [triSet_def]
    refine mem_convexHull_of_exists_fintype ![1 - s - t, s, t] V ?_ ?_ (fun i ↦ ⟨i, rfl⟩) ?_
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three]; ring
    · ext <;> simp [Fin.sum_univ_three] <;> ring
  · rw [triSet_def]
    refine convexHull_min ?_ ?_
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ⟨(0, 0), by simp [refTriSet], triMap_zero_zero V⟩
      · exact ⟨(1, 0), by simp [refTriSet], triMap_one_zero V⟩
      · exact ⟨(0, 1), by simp [refTriSet], triMap_zero_one V⟩
    · rintro _ ⟨x, ⟨hx1, hx2, hx3⟩, rfl⟩ _ ⟨y, ⟨hy1, hy2, hy3⟩, rfl⟩ a b ha hb hab
      refine ⟨a • x + b • y, ⟨add_nonneg (mul_nonneg ha hx1) (mul_nonneg hb hy1),
        add_nonneg (mul_nonneg ha hx2) (mul_nonneg hb hy2), ?_⟩, ?_⟩
      · calc (a • x + b • y).1 + (a • x + b • y).2
            = a * (x.1 + x.2) + b * (y.1 + y.2) := by simp; ring
          _ ≤ a * 1 + b * 1 := by gcongr
          _ = 1 := by linarith
      · ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul, triMap_fst, triMap_snd]
        · linear_combination -(V 0).1 * hab
        · linear_combination -(V 0).2 * hab

theorem isCompact_triSet (V : Fin 3 → ℝ × ℝ) : IsCompact (triSet V) := by
  rw [← image_triMap_refTriSet]
  exact isCompact_refTriSet.image (continuous_triMap V)

theorem isClosed_triSet (V : Fin 3 → ℝ × ℝ) : IsClosed (triSet V) :=
  (isCompact_triSet V).isClosed

theorem measurableSet_triSet (V : Fin 3 → ℝ × ℝ) : MeasurableSet (triSet V) :=
  (isClosed_triSet V).measurableSet

theorem convex_triSet (V : Fin 3 → ℝ × ℝ) : Convex ℝ (triSet V) :=
  convex_convexHull ℝ (Set.range V)

private theorem isAddHaarMeasure_volume_prod2 :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod]
  infer_instance

/-- The boundary `triSet W \ interior (triSet W)` of any planar triangle has two-dimensional
Lebesgue measure zero. -/
theorem volume_triSet_sdiff_interior (W : Fin 3 → ℝ × ℝ) :
    volume (triSet W \ interior (triSet W)) = 0 := by
  have := isAddHaarMeasure_volume_prod2
  refine measure_mono_null ?_ ((convex_triSet W).addHaar_frontier volume)
  intro z ⟨hz, hzi⟩
  exact ⟨subset_closure hz, hzi⟩

theorem interior_triSet_ae_eq (W : Fin 3 → ℝ × ℝ) :
    (interior (triSet W) : Set (ℝ × ℝ)) =ᵐ[volume] triSet W := by
  rw [ae_eq_set]
  exact ⟨by simp [Set.sdiff_eq_empty.mpr interior_subset], volume_triSet_sdiff_interior W⟩

/-- Vertex $V_i$ belongs to `triSet V`. -/
theorem vertex_mem_triSet (V : Fin 3 → ℝ × ℝ) (i : Fin 3) : V i ∈ triSet V :=
  subset_convexHull ℝ (Set.range V) ⟨i, rfl⟩

/-- The centroid belongs to `triSet V`. -/
theorem triCentroid_mem_triSet (V : Fin 3 → ℝ × ℝ) : triCentroid V ∈ triSet V := by
  rw [← image_triMap_refTriSet]
  refine ⟨(1 / 3, 1 / 3), ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
  ext <;> simp <;> ring

/-- Affine barycentric basis functions $\psi_0, \psi_1, \psi_2$ of a planar triangle $V$. -/
noncomputable def triBarycentric (V : Fin 3 → ℝ × ℝ) (i : Fin 3) (z : ℝ × ℝ) : ℝ :=
  match i with
  | ⟨1, _⟩ =>
      ((z.1 - (V 0).1) * ((V 2).2 - (V 0).2) - (z.2 - (V 0).2) * ((V 2).1 - (V 0).1)) /
        (2 * triSignedArea V)
  | ⟨2, _⟩ =>
      (((V 1).1 - (V 0).1) * (z.2 - (V 0).2) - ((V 1).2 - (V 0).2) * (z.1 - (V 0).1)) /
        (2 * triSignedArea V)
  | ⟨0, _⟩ =>
      1 -
        ((z.1 - (V 0).1) * ((V 2).2 - (V 0).2) - (z.2 - (V 0).2) * ((V 2).1 - (V 0).1)) /
          (2 * triSignedArea V) -
        (((V 1).1 - (V 0).1) * (z.2 - (V 0).2) - ((V 1).2 - (V 0).2) * (z.1 - (V 0).1)) /
          (2 * triSignedArea V)

theorem triBarycentric_one_def (V : Fin 3 → ℝ × ℝ) (z : ℝ × ℝ) :
    triBarycentric V 1 z =
      ((z.1 - (V 0).1) * ((V 2).2 - (V 0).2) - (z.2 - (V 0).2) * ((V 2).1 - (V 0).1)) /
        (2 * triSignedArea V) := by rfl

theorem triBarycentric_two_def (V : Fin 3 → ℝ × ℝ) (z : ℝ × ℝ) :
    triBarycentric V 2 z =
      (((V 1).1 - (V 0).1) * (z.2 - (V 0).2) - ((V 1).2 - (V 0).2) * (z.1 - (V 0).1)) /
        (2 * triSignedArea V) := by rfl

theorem triBarycentric_zero_def (V : Fin 3 → ℝ × ℝ) (z : ℝ × ℝ) :
    triBarycentric V 0 z = 1 - triBarycentric V 1 z - triBarycentric V 2 z := by rfl

theorem continuous_triBarycentric (V : Fin 3 → ℝ × ℝ) (i : Fin 3) :
    Continuous (triBarycentric V i) := by
  have hc1 : Continuous (triBarycentric V 1) := by
    change Continuous (fun z : ℝ × ℝ ↦
      ((z.1 - (V 0).1) * ((V 2).2 - (V 0).2) - (z.2 - (V 0).2) * ((V 2).1 - (V 0).1)) /
        (2 * triSignedArea V))
    fun_prop
  have hc2 : Continuous (triBarycentric V 2) := by
    change Continuous (fun z : ℝ × ℝ ↦
      (((V 1).1 - (V 0).1) * (z.2 - (V 0).2) - ((V 1).2 - (V 0).2) * (z.1 - (V 0).1)) /
        (2 * triSignedArea V))
    fun_prop
  fin_cases i
  · change Continuous (fun z : ℝ × ℝ ↦ 1 - triBarycentric V 1 z - triBarycentric V 2 z)
    exact (continuous_const.sub hc1).sub hc2
  · exact hc1
  · exact hc2

theorem differentiableAt_triBarycentric_fst (V : Fin 3 → ℝ × ℝ) (i : Fin 3)
    (z : ℝ × ℝ) : DifferentiableAt ℝ (fun x ↦ triBarycentric V i (x, z.2)) z.1 := by
  have hd1 : DifferentiableAt ℝ (fun x ↦ triBarycentric V 1 (x, z.2)) z.1 := by
    change DifferentiableAt ℝ (fun x : ℝ ↦
      ((x - (V 0).1) * ((V 2).2 - (V 0).2) - (z.2 - (V 0).2) * ((V 2).1 - (V 0).1)) /
        (2 * triSignedArea V)) z.1
    fun_prop
  have hd2 : DifferentiableAt ℝ (fun x ↦ triBarycentric V 2 (x, z.2)) z.1 := by
    change DifferentiableAt ℝ (fun x : ℝ ↦
      (((V 1).1 - (V 0).1) * (z.2 - (V 0).2) - ((V 1).2 - (V 0).2) * (x - (V 0).1)) /
        (2 * triSignedArea V)) z.1
    fun_prop
  fin_cases i
  · change DifferentiableAt ℝ
      (fun x ↦ 1 - triBarycentric V 1 (x, z.2) - triBarycentric V 2 (x, z.2)) z.1
    exact ((differentiableAt_const (1 : ℝ)).sub hd1).sub hd2
  · exact hd1
  · exact hd2

theorem differentiableAt_triBarycentric_snd (V : Fin 3 → ℝ × ℝ) (i : Fin 3)
    (z : ℝ × ℝ) : DifferentiableAt ℝ (fun y ↦ triBarycentric V i (z.1, y)) z.2 := by
  have hd1 : DifferentiableAt ℝ (fun y ↦ triBarycentric V 1 (z.1, y)) z.2 := by
    change DifferentiableAt ℝ (fun y : ℝ ↦
      ((z.1 - (V 0).1) * ((V 2).2 - (V 0).2) - (y - (V 0).2) * ((V 2).1 - (V 0).1)) /
        (2 * triSignedArea V)) z.2
    fun_prop
  have hd2 : DifferentiableAt ℝ (fun y ↦ triBarycentric V 2 (z.1, y)) z.2 := by
    change DifferentiableAt ℝ (fun y : ℝ ↦
      (((V 1).1 - (V 0).1) * (y - (V 0).2) - ((V 1).2 - (V 0).2) * (z.1 - (V 0).1)) /
        (2 * triSignedArea V)) z.2
    fun_prop
  fin_cases i
  · change DifferentiableAt ℝ
      (fun y ↦ 1 - triBarycentric V 1 (z.1, y) - triBarycentric V 2 (z.1, y)) z.2
    exact ((differentiableAt_const (1 : ℝ)).sub hd1).sub hd2
  · exact hd1
  · exact hd2

/-- Partition of unity $\sum_{i=0}^2 \psi_i(z) = 1$ holds identically on $\mathbb{R}^2$. -/
@[simp]
theorem sum_triBarycentric (V : Fin 3 → ℝ × ℝ) (z : ℝ × ℝ) :
    ∑ i : Fin 3, triBarycentric V i z = 1 := by
  rw [Fin.sum_univ_three, triBarycentric_zero_def]; ring

@[simp, grind =]
theorem triBarycentric_triMap_one {V : Fin 3 → ℝ × ℝ} (hV : triSignedArea V ≠ 0) (s t : ℝ) :
    triBarycentric V 1 (triMap V (s, t)) = s := by
  rw [triBarycentric_one_def, triMap_fst, triMap_snd,
    div_eq_iff (mul_ne_zero two_ne_zero hV), triSignedArea_def]
  ring

@[simp, grind =]
theorem triBarycentric_triMap_two {V : Fin 3 → ℝ × ℝ} (hV : triSignedArea V ≠ 0) (s t : ℝ) :
    triBarycentric V 2 (triMap V (s, t)) = t := by
  rw [triBarycentric_two_def, triMap_fst, triMap_snd,
    div_eq_iff (mul_ne_zero two_ne_zero hV), triSignedArea_def]
  ring

@[simp, grind =]
theorem triBarycentric_triMap_zero {V : Fin 3 → ℝ × ℝ} (hV : triSignedArea V ≠ 0) (s t : ℝ) :
    triBarycentric V 0 (triMap V (s, t)) = 1 - s - t := by
  rw [triBarycentric_zero_def, triBarycentric_triMap_one hV, triBarycentric_triMap_two hV]

theorem triMap_triBarycentric {V : Fin 3 → ℝ × ℝ} (hV : triSignedArea V ≠ 0) (z : ℝ × ℝ) :
    triMap V (triBarycentric V 1 z, triBarycentric V 2 z) = z := by
  have h2J : 2 * triSignedArea V ≠ 0 := mul_ne_zero two_ne_zero hV
  have hd : 2 * triSignedArea V =
      ((V 1).1 - (V 0).1) * ((V 2).2 - (V 0).2) - ((V 2).1 - (V 0).1) * ((V 1).2 - (V 0).2) := by
    rw [triSignedArea_def]; ring
  ext
  · rw [triMap_fst, triBarycentric_one_def, triBarycentric_two_def, eq_comm, ← sub_eq_zero]
    field_simp [h2J]
    linear_combination (z.1 - (V 0).1) * hd
  · rw [triMap_snd, triBarycentric_one_def, triBarycentric_two_def, eq_comm, ← sub_eq_zero]
    field_simp [h2J]
    linear_combination (z.2 - (V 0).2) * hd

theorem injective_triMap {V : Fin 3 → ℝ × ℝ} (hV : triSignedArea V ≠ 0) :
    Function.Injective (triMap V) := by
  intro ⟨s₁, t₁⟩ ⟨s₂, t₂⟩ h
  have hs := congr_arg (triBarycentric V 1) h
  have ht := congr_arg (triBarycentric V 2) h
  rw [triBarycentric_triMap_one hV, triBarycentric_triMap_one hV] at hs
  rw [triBarycentric_triMap_two hV, triBarycentric_triMap_two hV] at ht
  exact Prod.ext hs ht

/-- Kronecker delta property $\psi_i(V_j) = \delta_{ij}$ on a non-degenerate triangle. -/
theorem triBarycentric_vertex {V : Fin 3 → ℝ × ℝ} (hV : triSignedArea V ≠ 0) (i j : Fin 3) :
    triBarycentric V i (V j) = if i = j then 1 else 0 := by
  fin_cases j
  · fin_cases i
    · simp only [Fin.zero_eta, ↓reduceIte]
      rw [← triMap_zero_zero V, triBarycentric_triMap_zero hV]; ring
    · simp only [Fin.mk_one, Fin.zero_eta, Fin.reduceEq, ↓reduceIte]
      rw [← triMap_zero_zero V, triBarycentric_triMap_one hV]
    · simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.reduceEq, ↓reduceIte]
      rw [← triMap_zero_zero V, triBarycentric_triMap_two hV]
  · fin_cases i
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte]
      rw [← triMap_one_zero V, triBarycentric_triMap_zero hV]; ring
    · simp only [Fin.mk_one, ↓reduceIte]
      rw [← triMap_one_zero V, triBarycentric_triMap_one hV]
    · simp only [Fin.reduceFinMk, Fin.mk_one, Fin.reduceEq, ↓reduceIte]
      rw [← triMap_one_zero V, triBarycentric_triMap_two hV]
  · fin_cases i
    · simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
      rw [← triMap_zero_one V, triBarycentric_triMap_zero hV]; ring
    · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
      rw [← triMap_zero_one V, triBarycentric_triMap_one hV]
    · simp only [Fin.reduceFinMk, ↓reduceIte]
      rw [← triMap_zero_one V, triBarycentric_triMap_two hV]

/-- Affine reproduction $z = \sum_{i=0}^2 \psi_i(z) V_i$ on a non-degenerate triangle. -/
theorem sum_triBarycentric_smul {V : Fin 3 → ℝ × ℝ} (hV : triSignedArea V ≠ 0) (z : ℝ × ℝ) :
    ∑ i : Fin 3, triBarycentric V i z • V i = z := by
  conv_rhs => rw [← triMap_triBarycentric hV z]
  rw [Fin.sum_univ_three, triBarycentric_zero_def]
  ext <;> simp <;> ring

/-- Each barycentric coordinate equals $1/3$ at the triangle centroid. -/
@[simp, grind =]
theorem triBarycentric_centroid {V : Fin 3 → ℝ × ℝ} (hV : triSignedArea V ≠ 0) (i : Fin 3) :
    triBarycentric V i (triCentroid V) = 1 / 3 := by
  have hc : triCentroid V = triMap V (1 / 3, 1 / 3) := by ext <;> simp <;> ring
  rw [hc]
  fin_cases i
  · simp [hV]; ring
  · simp [hV]
  · simp [hV]

/-- Point membership in `triSet V` is equivalent to nonnegativity of all three barycentric
coordinates when `triSignedArea V ≠ 0`. -/
theorem mem_triSet_iff_triBarycentric_nonneg {V : Fin 3 → ℝ × ℝ} (hV : triSignedArea V ≠ 0)
    (z : ℝ × ℝ) :
    z ∈ triSet V ↔ ∀ i : Fin 3, 0 ≤ triBarycentric V i z := by
  rw [← image_triMap_refTriSet]
  constructor
  · rintro ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, rfl⟩ i
    fin_cases i <;> simp [hV] <;> linarith
  · intro hz
    refine ⟨(triBarycentric V 1 z, triBarycentric V 2 z), ?_, triMap_triBarycentric hV z⟩
    have h0 := hz 0
    rw [triBarycentric_zero_def] at h0
    exact ⟨hz 1, hz 2, by linarith⟩

/-- Point membership in `interior (triSet V)` is equivalent to strict positivity of all three
barycentric coordinates when `triSignedArea V ≠ 0`. -/
theorem mem_interior_triSet_iff_triBarycentric_pos {V : Fin 3 → ℝ × ℝ}
    (hV : triSignedArea V ≠ 0) (z : ℝ × ℝ) :
    z ∈ interior (triSet V) ↔ ∀ i : Fin 3, 0 < triBarycentric V i z := by
  constructor
  · intro hz i
    have hge : 0 ≤ triBarycentric V i z :=
      (mem_triSet_iff_triBarycentric_nonneg hV z).mp (interior_subset hz) i
    refine lt_of_le_of_ne hge fun h0 ↦ ?_
    have hnhds : (triMap V) ⁻¹' interior (triSet V) ∈
        𝓝 (triBarycentric V 1 z, triBarycentric V 2 z) := by
      refine (continuous_triMap V).continuousAt.preimage_mem_nhds ?_
      rw [triMap_triBarycentric hV z]
      exact isOpen_interior.mem_nhds hz
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    set s := triBarycentric V 1 z
    set t := triBarycentric V 2 z
    fin_cases i
    · have hst0 : 1 - s - t = 0 := by simpa [triBarycentric_zero_def, s, t] using h0.symm
      have hp_mem : (s + δ / 2, t + δ / 2) ∈ Metric.ball (s, t) δ := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        have hd1 : dist (s + δ / 2) s = δ / 2 := by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
        have hd2 : dist (t + δ / 2) t = δ / 2 := by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
        rw [hd1, hd2]; exact ⟨by linarith, by linarith⟩
      have hnonneg := (mem_triSet_iff_triBarycentric_nonneg hV _).mp
        (interior_subset (hball hp_mem)) 0
      rw [triBarycentric_triMap_zero hV] at hnonneg
      linarith
    · have hs0 : s = 0 := by simpa [s] using h0.symm
      have hp_mem : (-δ / 2, t) ∈ Metric.ball (s, t) δ := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, hs0, dist_self]
        have hd : dist (-δ / 2) 0 = δ / 2 := by
          rw [Real.dist_0_eq_abs, abs_eq_neg_self.mpr (by linarith)]; ring
        rw [hd]; exact ⟨by linarith, hδ⟩
      have hnonneg := (mem_triSet_iff_triBarycentric_nonneg hV _).mp
        (interior_subset (hball hp_mem)) 1
      rw [triBarycentric_triMap_one hV] at hnonneg
      linarith
    · have ht0 : t = 0 := by simpa [t] using h0.symm
      have hp_mem : (s, -δ / 2) ∈ Metric.ball (s, t) δ := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, ht0, dist_self]
        have hd : dist (-δ / 2) 0 = δ / 2 := by
          rw [Real.dist_0_eq_abs, abs_eq_neg_self.mpr (by linarith)]; ring
        rw [hd]; exact ⟨hδ, by linarith⟩
      have hnonneg := (mem_triSet_iff_triBarycentric_nonneg hV _).mp
        (interior_subset (hball hp_mem)) 2
      rw [triBarycentric_triMap_two hV] at hnonneg
      linarith
  · intro hz
    let U : Set (ℝ × ℝ) := ⋂ i : Fin 3, (triBarycentric V i) ⁻¹' Set.Ioi 0
    have hU_open : IsOpen U :=
      isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_triBarycentric V i)
    have hU_sub : U ⊆ triSet V := fun w hw ↦
      (mem_triSet_iff_triBarycentric_nonneg hV w).mpr fun i ↦ le_of_lt (Set.mem_iInter.mp hw i)
    exact interior_maximal hU_sub hU_open (Set.mem_iInter.mpr hz)

/-- Continuous linear part $(s, t) \mapsto s(V_1 - V_0) + t(V_2 - V_0)$ of `triMap V`. -/
private def triLinearMap (V : Fin 3 → ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (V 1 - V 0) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (V 2 - V 0)

private theorem hasFDerivAt_triMap (V : Fin 3 → ℝ × ℝ) (st : ℝ × ℝ) :
    HasFDerivAt (triMap V) (triLinearMap V) st := by
  have hconst : HasFDerivAt (fun _ : ℝ × ℝ ↦ V 0) (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) st :=
    hasFDerivAt_const (V 0) st
  have hsum := hconst.add (triLinearMap V).hasFDerivAt
  simp only [zero_add] at hsum
  convert hsum using 1
  ext ⟨s, t⟩ <;> simp [triLinearMap, add_assoc]

private noncomputable def stdBasisProd2 : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
  Module.Basis.ofEquivFun
    { toFun := fun z ↦ ![z.1, z.2]
      invFun := fun f ↦ (f 0, f 1)
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp
      left_inv := fun z ↦ by simp
      right_inv := fun f ↦ by ext i; fin_cases i <;> simp }

private theorem det_triLinearMap (V : Fin 3 → ℝ × ℝ) :
    (triLinearMap V).det = 2 * triSignedArea V := by
  change LinearMap.det (triLinearMap V).toLinearMap = 2 * triSignedArea V
  rw [← LinearMap.det_toMatrix stdBasisProd2, Matrix.det_fin_two]
  have hm00 : LinearMap.toMatrix stdBasisProd2 stdBasisProd2 (triLinearMap V).toLinearMap 0 0 =
      (V 1).1 - (V 0).1 := by simp [LinearMap.toMatrix_apply, stdBasisProd2, triLinearMap]
  have hm10 : LinearMap.toMatrix stdBasisProd2 stdBasisProd2 (triLinearMap V).toLinearMap 1 0 =
      (V 1).2 - (V 0).2 := by simp [LinearMap.toMatrix_apply, stdBasisProd2, triLinearMap]
  have hm01 : LinearMap.toMatrix stdBasisProd2 stdBasisProd2 (triLinearMap V).toLinearMap 0 1 =
      (V 2).1 - (V 0).1 := by simp [LinearMap.toMatrix_apply, stdBasisProd2, triLinearMap]
  have hm11 : LinearMap.toMatrix stdBasisProd2 stdBasisProd2 (triLinearMap V).toLinearMap 1 1 =
      (V 2).2 - (V 0).2 := by simp [LinearMap.toMatrix_apply, stdBasisProd2, triLinearMap]
  rw [hm00, hm01, hm10, hm11, triSignedArea_def]
  ring

private theorem integral_refTriSet_eq_iterated {g : ℝ × ℝ → ℝ}
    (hg : IntegrableOn g refTriSet volume) :
    ∫ st in refTriSet, g st = ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s), g (s, t) := by
  have hind : Integrable (refTriSet.indicator g) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hg.integrable_indicator measurableSet_refTriSet
  rw [← MeasureTheory.integral_indicator measurableSet_refTriSet, Measure.volume_eq_prod ℝ ℝ,
    MeasureTheory.integral_prod _ hind]
  have houter : (fun s : ℝ ↦ ∫ t : ℝ, refTriSet.indicator g (s, t)) =
      (Set.Icc (0 : ℝ) 1).indicator (fun s : ℝ ↦ ∫ t : ℝ, refTriSet.indicator g (s, t)) := by
    ext s
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · simp [hs]
    · rw [Set.indicator_of_notMem hs]
      have hzero : (fun t : ℝ ↦ refTriSet.indicator g (s, t)) = 0 := by
        ext t
        have hnot : (s, t) ∉ refTriSet := fun ⟨hs0, ht0, hst⟩ ↦ hs ⟨hs0, by linarith⟩
        simp [hnot]
      simp [hzero]
  rw [houter, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hslice : (fun t : ℝ ↦ refTriSet.indicator g (s, t)) =
      (Set.Icc (0 : ℝ) (1 - s)).indicator (fun t : ℝ ↦ g (s, t)) := by
    ext t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) (1 - s)
    · have hmem : (s, t) ∈ refTriSet := ⟨hs.1.le, ht.1, by linarith [ht.2]⟩
      simp [ht, hmem]
    · have hnot : (s, t) ∉ refTriSet := fun ⟨_, ht0, hst⟩ ↦ ht ⟨ht0, by linarith⟩
      simp [ht, hnot]
  rw [hslice, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (sub_nonneg.mpr hs.2)]

/-- Genuine 2D Lebesgue Jacobian formula on a non-degenerate triangle `triSet V`, transforming the
planar Bochner set integral into an iterated interval integral over the reference simplex. -/
theorem integral_triSet_eq_iterated_of_integrableOn {V : Fin 3 → ℝ × ℝ}
    (hV : triSignedArea V ≠ 0) {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (triSet V) volume) :
    ∫ z in triSet V, f z =
      |2 * triSignedArea V| * ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s), f (triMap V (s, t)) := by
  have := isAddHaarMeasure_volume_prod2
  have hf' : ∀ st ∈ refTriSet, HasFDerivWithinAt (triMap V) (triLinearMap V) refTriSet st :=
    fun st _ ↦ (hasFDerivAt_triMap V st).hasFDerivWithinAt
  have hinj : Set.InjOn (triMap V) refTriSet := (injective_triMap hV).injOn
  have himg := image_triMap_refTriSet V
  have hint_smul : IntegrableOn
      (fun st ↦ |(triLinearMap V).det| • f (triMap V st)) refTriSet volume := by
    rw [← integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      measurableSet_refTriSet hf' hinj f, himg]
    exact hf
  rw [det_triLinearMap] at hint_smul
  have hJpos : |2 * triSignedArea V| ≠ 0 := abs_ne_zero.mpr (mul_ne_zero two_ne_zero hV)
  have hint_comp : IntegrableOn (fun st ↦ f (triMap V st)) refTriSet volume := by
    have hmul : IntegrableOn (fun st ↦ |2 * triSignedArea V|⁻¹ *
        (|2 * triSignedArea V| • f (triMap V st))) refTriSet volume :=
      Integrable.const_mul hint_smul (|2 * triSignedArea V|⁻¹)
    refine hmul.congr_fun (fun st _ ↦ ?_) measurableSet_refTriSet
    dsimp only
    rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hJpos, one_mul]
  rw [← himg, integral_image_eq_integral_abs_det_fderiv_smul volume
    measurableSet_refTriSet hf' hinj f]
  simp only [det_triLinearMap, smul_eq_mul]
  rw [MeasureTheory.integral_const_mul, integral_refTriSet_eq_iterated hint_comp]

/-- Genuine 2D Lebesgue Jacobian formula on `triSet V` for any continuous integrand. -/
theorem integral_triSet_eq_iterated {V : Fin 3 → ℝ × ℝ} (hV : triSignedArea V ≠ 0)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (triSet V)) :
    ∫ z in triSet V, f z =
      |2 * triSignedArea V| * ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s), f (triMap V (s, t)) :=
  integral_triSet_eq_iterated_of_integrableOn hV (hf.integrableOn_compact (isCompact_triSet V))

/-- Two-dimensional Lebesgue real measure of any planar triangle `triSet V` equals
`|triSignedArea V|`. -/
@[simp, grind =]
theorem volume_real_triSet (V : Fin 3 → ℝ × ℝ) :
    volume.real (triSet V) = |triSignedArea V| := by
  have := isAddHaarMeasure_volume_prod2
  by_cases hV : triSignedArea V = 0
  · have hdet : LinearMap.det (triLinearMap V).toLinearMap = 0 := by
      have := det_triLinearMap V; simpa [hV] using this
    let A : AffineSubspace ℝ (ℝ × ℝ) :=
      AffineSubspace.mk' (V 0) (LinearMap.range (triLinearMap V).toLinearMap)
    have hsub : triSet V ⊆ (A : Set (ℝ × ℝ)) := by
      rw [← image_triMap_refTriSet]
      rintro _ ⟨st, _, rfl⟩
      change triMap V st -ᵥ V 0 ∈ LinearMap.range (triLinearMap V).toLinearMap
      refine ⟨st, ?_⟩
      ext <;> simp [triLinearMap, vsub_eq_sub, triMap] <;> ring
    have hne : A ≠ ⊤ := by
      intro htop
      have hdir := congr_arg AffineSubspace.direction htop
      rw [AffineSubspace.direction_mk', AffineSubspace.direction_top] at hdir
      exact (LinearMap.range_lt_top_of_det_eq_zero hdet).ne hdir
    have hnull : volume (triSet V) = 0 :=
      measure_mono_null hsub (Measure.addHaar_affineSubspace volume A hne)
    simp [Measure.real, hnull, hV]
  · have h1 := integral_triSet_eq_iterated hV
      (continuousOn_const : ContinuousOn (fun _ ↦ (1 : ℝ)) _)
    simp only [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
      intervalIntegral.integral_const, sub_zero] at h1
    have hiter : ∫ s in (0 : ℝ)..1, (1 - s) = (1 / 2 : ℝ) := by
      have hftc : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - x) x := fun x _ ↦ by
        have h : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - (↑2 * x ^ (2 - 1) / 2)) x :=
          (hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)
        convert h using 1; ring
      have hint : IntervalIntegrable (fun s : ℝ ↦ 1 - s) volume 0 1 :=
        (by fun_prop : Continuous fun s : ℝ ↦ 1 - s).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint]
      norm_num
    rw [hiter, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    linarith

/-- Explicit constant gradient of the $i$-th barycentric basis function $\psi_i$. -/
theorem grad2D_triBarycentric (V : Fin 3 → ℝ × ℝ) (i : Fin 3) (z : ℝ × ℝ) :
    grad2D (triBarycentric V i) z =
      (((V (i + 1)).2 - (V (i + 2)).2) / (2 * triSignedArea V),
        ((V (i + 2)).1 - (V (i + 1)).1) / (2 * triSignedArea V)) := by
  have had_x (a b : ℝ) : deriv (fun x : ℝ ↦ a * x + b) z.1 = a := by
    have h : HasDerivAt (fun x : ℝ ↦ a * x + b) a z.1 := by
      simpa using ((hasDerivAt_id z.1).const_mul a).add_const b
    exact h.deriv
  have had_y (a b : ℝ) : deriv (fun y : ℝ ↦ a * y + b) z.2 = a := by
    have h : HasDerivAt (fun y : ℝ ↦ a * y + b) a z.2 := by
      simpa using ((hasDerivAt_id z.2).const_mul a).add_const b
    exact h.deriv
  set J := 2 * triSignedArea V
  fin_cases i
  · have hx : (fun x ↦ triBarycentric V 0 (x, z.2)) =
        fun x ↦ (((V 1).2 - (V 2).2) / J) * x +
          (1 - ((-(V 0).1) * ((V 2).2 - (V 0).2) - (z.2 - (V 0).2) * ((V 2).1 - (V 0).1)) / J -
            (((V 1).1 - (V 0).1) * (z.2 - (V 0).2) -
              ((V 1).2 - (V 0).2) * (-(V 0).1)) / J) := by
      ext x
      simp only [triBarycentric_zero_def, triBarycentric_one_def, triBarycentric_two_def, J]
      ring
    have hy : (fun y ↦ triBarycentric V 0 (z.1, y)) =
        fun y ↦ (((V 2).1 - (V 1).1) / J) * y +
          (1 - ((z.1 - (V 0).1) * ((V 2).2 - (V 0).2) - (-(V 0).2) * ((V 2).1 - (V 0).1)) / J -
            (((V 1).1 - (V 0).1) * (-(V 0).2) -
              ((V 1).2 - (V 0).2) * (z.1 - (V 0).1)) / J) := by
      ext y
      simp only [triBarycentric_zero_def, triBarycentric_one_def, triBarycentric_two_def, J]
      ring
    ext <;> simp [Fin.zero_eta, Fin.isValue, hx, hy, had_x, had_y, J]
  · have hx : (fun x ↦ triBarycentric V 1 (x, z.2)) =
        fun x ↦ (((V 2).2 - (V 0).2) / J) * x +
          (((-(V 0).1) * ((V 2).2 - (V 0).2) - (z.2 - (V 0).2) * ((V 2).1 - (V 0).1)) / J) := by
      ext x; simp only [triBarycentric_one_def, J]; ring
    have hy : (fun y ↦ triBarycentric V 1 (z.1, y)) =
        fun y ↦ (((V 0).1 - (V 2).1) / J) * y +
          (((z.1 - (V 0).1) * ((V 2).2 - (V 0).2) - (-(V 0).2) * ((V 2).1 - (V 0).1)) / J) := by
      ext y; simp only [triBarycentric_one_def, J]; ring
    ext <;> simp [Fin.mk_one, Fin.isValue, hx, hy, had_x, had_y, J]
  · have hx : (fun x ↦ triBarycentric V 2 (x, z.2)) =
        fun x ↦ (((V 0).2 - (V 1).2) / J) * x +
          ((((V 1).1 - (V 0).1) * (z.2 - (V 0).2) - ((V 1).2 - (V 0).2) * (-(V 0).1)) / J) := by
      ext x; simp only [triBarycentric_two_def, J]; ring
    have hy : (fun y ↦ triBarycentric V 2 (z.1, y)) =
        fun y ↦ (((V 1).1 - (V 0).1) / J) * y +
          ((((V 1).1 - (V 0).1) * (-(V 0).2) - ((V 1).2 - (V 0).2) * (z.1 - (V 0).1)) / J) := by
      ext y; simp only [triBarycentric_two_def, J]; ring
    ext <;> simp [Fin.reduceFinMk, Fin.isValue, hx, hy, had_x, had_y, J]

/-- Sum of the three constant barycentric gradients vanishes identically. -/
theorem sum_grad2D_triBarycentric (V : Fin 3 → ℝ × ℝ) (z : ℝ × ℝ) :
    ∑ i : Fin 3, grad2D (triBarycentric V i) z = 0 := by
  rw [Fin.sum_univ_three]
  simp only [grad2D_triBarycentric, Fin.isValue]
  ext <;> simp <;> ring

/-- Every affine barycentric basis function $\psi_i$ is harmonic ($\Delta \psi_i = 0$). -/
@[grind =]
theorem laplacian2D_triBarycentric (V : Fin 3 → ℝ × ℝ) (i : Fin 3) (z : ℝ × ℝ) :
    laplacian2D (triBarycentric V i) z = 0 := by
  have hx : ∀ x : ℝ, deriv (fun x' ↦ triBarycentric V i (x', z.2)) x =
      ((V (i + 1)).2 - (V (i + 2)).2) / (2 * triSignedArea V) := fun x ↦ by
    simpa using congr_arg Prod.fst (grad2D_triBarycentric V i (x, z.2))
  have hy : ∀ y : ℝ, deriv (fun y' ↦ triBarycentric V i (z.1, y')) y =
      ((V (i + 2)).1 - (V (i + 1)).1) / (2 * triSignedArea V) := fun y ↦ by
    simpa using congr_arg Prod.snd (grad2D_triBarycentric V i (z.1, y))
  rw [laplacian2D_def, partialDeriv2D_two_zero, partialDeriv2D_zero_two]
  simp [hx, hy]

/-- Applying $-\Delta - c^2$ to an affine basis function $\psi_i$ yields $-c^2 \psi_i$, giving the
right-hand side $c^2 \psi_i$ of the element RFB sub-problem. -/
@[grind =]
theorem helmholtzOp2D_triBarycentric (c : ℝ) (V : Fin 3 → ℝ × ℝ) (i : Fin 3) (z : ℝ × ℝ) :
    helmholtzOp2D c (triBarycentric V i) z = -c ^ 2 * triBarycentric V i z := by
  rw [helmholtzOp2D_def, laplacian2D_triBarycentric, neg_zero, zero_sub, neg_mul]

/-- Metric predicate asserting that $V : \mathrm{Fin}\,3 \to \mathbb{R} \times \mathbb{R}$ is an
equilateral planar triangle of positive Euclidean side length $h$. -/
def IsEquilateralTri (V : Fin 3 → ℝ × ℝ) (h : ℝ) : Prop :=
  0 < h ∧ ∀ i j : Fin 3, i ≠ j →
    ((V i).1 - (V j).1) ^ 2 + ((V i).2 - (V j).2) ^ 2 = h ^ 2

theorem isEquilateralTri_def (V : Fin 3 → ℝ × ℝ) (h : ℝ) :
    IsEquilateralTri V h ↔
      0 < h ∧ ∀ i j : Fin 3, i ≠ j →
        ((V i).1 - (V j).1) ^ 2 + ((V i).2 - (V j).2) ^ 2 = h ^ 2 := by rfl

/-- Standard positively oriented equilateral triangle with base vertex $z_0$ and horizontal side
length $h$. -/
noncomputable def stdEquilateralTri (z₀ : ℝ × ℝ) (h : ℝ) : Fin 3 → ℝ × ℝ :=
  ![z₀, (z₀.1 + h, z₀.2), (z₀.1 + h / 2, z₀.2 + Real.sqrt 3 / 2 * h)]

theorem stdEquilateralTri_def (z₀ : ℝ × ℝ) (h : ℝ) :
    stdEquilateralTri z₀ h =
      ![z₀, (z₀.1 + h, z₀.2), (z₀.1 + h / 2, z₀.2 + Real.sqrt 3 / 2 * h)] := by rfl

@[simp, grind =]
theorem stdEquilateralTri_zero (z₀ : ℝ × ℝ) (h : ℝ) :
    stdEquilateralTri z₀ h 0 = z₀ := by rfl

@[simp, grind =]
theorem stdEquilateralTri_one (z₀ : ℝ × ℝ) (h : ℝ) :
    stdEquilateralTri z₀ h 1 = (z₀.1 + h, z₀.2) := by rfl

@[simp, grind =]
theorem stdEquilateralTri_two (z₀ : ℝ × ℝ) (h : ℝ) :
    stdEquilateralTri z₀ h 2 = (z₀.1 + h / 2, z₀.2 + Real.sqrt 3 / 2 * h) := by rfl

theorem isEquilateralTri_stdEquilateralTri (z₀ : ℝ × ℝ) {h : ℝ} (hh : 0 < h) :
    IsEquilateralTri (stdEquilateralTri z₀ h) h := by
  refine ⟨hh, fun i j hij ↦ ?_⟩
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp
  · simp; linear_combination (h ^ 2 / 4) * hsq
  · simp
  · exact absurd rfl hij
  · simp
    linear_combination (h ^ 2 / 4) * hsq
  · simp
    linear_combination (h ^ 2 / 4) * hsq
  · simp; linear_combination (h ^ 2 / 4) * hsq
  · exact absurd rfl hij

/-- Domain vertices $(0, 0)$, $(0, 1)$, $(1/2, \sqrt{3}/2)$ printed in the source text. -/
noncomputable def paperDomainVertices : Fin 3 → ℝ × ℝ :=
  ![(0, 0), (0, 1), (1 / 2, Real.sqrt 3 / 2)]

theorem paperDomainVertices_def :
    paperDomainVertices = ![(0, 0), (0, 1), (1 / 2, Real.sqrt 3 / 2)] := by rfl

@[simp, grind =]
theorem paperDomainVertices_zero : paperDomainVertices 0 = (0, 0) := by rfl

@[simp, grind =]
theorem paperDomainVertices_one : paperDomainVertices 1 = (0, 1) := by rfl

@[simp, grind =]
theorem paperDomainVertices_two : paperDomainVertices 2 = (1 / 2, Real.sqrt 3 / 2) := by rfl

/-- Convex hull of `paperDomainVertices`. -/
noncomputable def paperEquilateralDomain : Set (ℝ × ℝ) :=
  convexHull ℝ (Set.range paperDomainVertices)

theorem paperEquilateralDomain_def :
    paperEquilateralDomain = convexHull ℝ (Set.range paperDomainVertices) := by rfl

@[simp, grind =]
theorem triSignedArea_paperDomainVertices :
    triSignedArea paperDomainVertices = -1 / 4 := by
  simp [triSignedArea_def]; ring

theorem triSignedArea_paperDomainVertices_ne_zero :
    triSignedArea paperDomainVertices ≠ 0 := by
  rw [triSignedArea_paperDomainVertices]; norm_num

theorem midpoint_mem_paperEquilateralDomain :
    (1 / 4, Real.sqrt 3 / 4) ∈ paperEquilateralDomain := by
  rw [paperEquilateralDomain_def, ← triSet_def, ← image_triMap_refTriSet]
  refine ⟨(0, 1 / 2), ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
  ext <;> simp <;> ring

theorem centroid_mem_paperEquilateralDomain :
    (1 / 6, (1 + Real.sqrt 3 / 2) / 3) ∈ paperEquilateralDomain := by
  have hc : (1 / 6, (1 + Real.sqrt 3 / 2) / 3) = triCentroid paperDomainVertices := by
    ext
    · simp; norm_num
    · simp
  rw [paperEquilateralDomain_def, ← triSet_def, hc]
  exact triCentroid_mem_triSet paperDomainVertices

theorem not_isEquilateralTri_paperDomainVertices :
    ¬ IsEquilateralTri paperDomainVertices 1 := by
  intro ⟨_, hedge⟩
  have h12 := hedge 1 2 (by decide)
  simp only [paperDomainVertices_one, paperDomainVertices_two] at h12
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hval : Real.sqrt 3 = 1 := by linear_combination (1 / 4) * hsq - h12
  have : (3 : ℝ) = 1 := by linear_combination -hsq + (Real.sqrt 3 + 1) * hval
  norm_num at this

theorem midpoint_mem_stdEquilateralTri_one :
    (1 / 4, Real.sqrt 3 / 4) ∈ triSet (stdEquilateralTri (0, 0) 1) := by
  rw [← image_triMap_refTriSet]
  refine ⟨(0, 1 / 2), ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
  ext <;> simp <;> ring

/-- Every equilateral triangle of side length $h$ has absolute area $\frac{\sqrt{3}}{4} h^2$. -/
theorem IsEquilateralTri.abs_triSignedArea {V : Fin 3 → ℝ × ℝ} {h : ℝ}
    (hV : IsEquilateralTri V h) :
    |triSignedArea V| = Real.sqrt 3 / 4 * h ^ 2 := by
  rcases hV with ⟨hh, hedge⟩
  have h10 := hedge 1 0 (by decide)
  have h20 := hedge 2 0 (by decide)
  have h12 := hedge 1 2 (by decide)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have harea_sq : triSignedArea V ^ 2 = (Real.sqrt 3 / 4 * h ^ 2) ^ 2 := by
    rw [triSignedArea_def]
    set u₁ := (V 1).1 - (V 0).1
    set u₂ := (V 1).2 - (V 0).2
    set v₁ := (V 2).1 - (V 0).1
    set v₂ := (V 2).2 - (V 0).2
    have he1 : u₁ ^ 2 + u₂ ^ 2 = h ^ 2 := h10
    have he2 : v₁ ^ 2 + v₂ ^ 2 = h ^ 2 := h20
    have he3 : (u₁ - v₁) ^ 2 + (u₂ - v₂) ^ 2 = h ^ 2 := by convert h12 using 1; ring
    have hdot : u₁ * v₁ + u₂ * v₂ = h ^ 2 / 2 := by
      linear_combination (1 / 2) * he1 + (1 / 2) * he2 - (1 / 2) * he3
    linear_combination
      (1 / 4) * (v₁ ^ 2 + v₂ ^ 2) * he1 + (1 / 4) * h ^ 2 * he2 -
        (1 / 4) * (u₁ * v₁ + u₂ * v₂ + h ^ 2 / 2) * hdot - (h ^ 4 / 16) * hsq3
  have hrhs_nonneg : 0 ≤ Real.sqrt 3 / 4 * h ^ 2 := by positivity
  rw [← abs_of_nonneg hrhs_nonneg, ← sq_eq_sq_iff_abs_eq_abs]
  exact harea_sq

theorem IsEquilateralTri.triSignedArea_ne_zero {V : Fin 3 → ℝ × ℝ} {h : ℝ}
    (hV : IsEquilateralTri V h) :
    triSignedArea V ≠ 0 := by
  have habs := hV.abs_triSignedArea
  have hpos : 0 < Real.sqrt 3 / 4 * h ^ 2 := by have hh := hV.1; positivity
  intro h0; rw [h0, abs_zero] at habs; linarith

/-- Pointwise gradient dot product of $\mathbb{P}_1$ barycentric basis functions on an equilateral
triangle of side length $h$. -/
theorem IsEquilateralTri.dot2D_grad2D_triBarycentric {V : Fin 3 → ℝ × ℝ} {h : ℝ}
    (hV : IsEquilateralTri V h) (i j : Fin 3) (z : ℝ × ℝ) :
    dot2D (grad2D (triBarycentric V i) z) (grad2D (triBarycentric V j) z) =
      if i = j then 4 / (3 * h ^ 2) else -2 / (3 * h ^ 2) := by
  have hh : h ≠ 0 := hV.1.ne'
  have hJ_sq : (2 * triSignedArea V) ^ 2 = 3 * h ^ 4 / 4 := by
    have hsq : |triSignedArea V| ^ 2 = (Real.sqrt 3 / 4 * h ^ 2) ^ 2 := by
      rw [hV.abs_triSignedArea]
    rw [sq_abs] at hsq
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination 4 * hsq + (h ^ 4 / 4) * hsq3
  rw [grad2D_triBarycentric, grad2D_triBarycentric, dot2D_apply]
  have hnum : (((V (i + 1)).2 - (V (i + 2)).2) * ((V (j + 1)).2 - (V (j + 2)).2) +
      ((V (i + 2)).1 - (V (i + 1)).1) * ((V (j + 2)).1 - (V (j + 1)).1)) =
      if i = j then h ^ 2 else -(h ^ 2 / 2) := by
    rcases hV with ⟨_, hedge⟩
    have h01 := hedge 0 1 (by decide)
    have h12 := hedge 1 2 (by decide)
    have h20 := hedge 2 0 (by decide)
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd,
        ↓reduceIte, Fin.reduceEq]
    · linear_combination h12
    · linear_combination (1 / 2) * h01 - (1 / 2) * h12 - (1 / 2) * h20
    · linear_combination (1 / 2) * h20 - (1 / 2) * h12 - (1 / 2) * h01
    · linear_combination (1 / 2) * h01 - (1 / 2) * h12 - (1 / 2) * h20
    · linear_combination h20
    · linear_combination (1 / 2) * h12 - (1 / 2) * h20 - (1 / 2) * h01
    · linear_combination (1 / 2) * h20 - (1 / 2) * h12 - (1 / 2) * h01
    · linear_combination (1 / 2) * h12 - (1 / 2) * h20 - (1 / 2) * h01
    · linear_combination h01
  have hdiv :
      ((V (i + 1)).2 - (V (i + 2)).2) / (2 * triSignedArea V) *
          (((V (j + 1)).2 - (V (j + 2)).2) / (2 * triSignedArea V)) +
        ((V (i + 2)).1 - (V (i + 1)).1) / (2 * triSignedArea V) *
          (((V (j + 2)).1 - (V (j + 1)).1) / (2 * triSignedArea V)) =
      (((V (i + 1)).2 - (V (i + 2)).2) * ((V (j + 1)).2 - (V (j + 2)).2) +
        ((V (i + 2)).1 - (V (i + 1)).1) * ((V (j + 2)).1 - (V (j + 1)).1)) /
        (2 * triSignedArea V) ^ 2 := by ring
  rw [hdiv, hnum, hJ_sq]
  split_ifs
  · field_simp [hh]
  · field_simp [hh]; ring

/-- Exact 2D Lebesgue stiffness matrix integral $\int_K \nabla \psi_i \cdot \nabla \psi_j \,
\mathrm{d}S$ on any equilateral triangle of side length $h$. -/
theorem IsEquilateralTri.integral_grad_triBarycentric {V : Fin 3 → ℝ × ℝ} {h : ℝ}
    (hV : IsEquilateralTri V h) (i j : Fin 3) :
    ∫ z in triSet V, dot2D (grad2D (triBarycentric V i) z) (grad2D (triBarycentric V j) z) =
      if i = j then 1 / Real.sqrt 3 else -1 / (2 * Real.sqrt 3) := by
  have hh : h ≠ 0 := hV.1.ne'
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  simp_rw [hV.dot2D_grad2D_triBarycentric i j]
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, volume_real_triSet, hV.abs_triSignedArea]
  split_ifs <;> field_simp [hh, hrt3] <;> nlinarith [hsq3]

private theorem intervalIntegral_quad (c₀ c₁ c₂ a : ℝ) :
    ∫ t in (0 : ℝ)..a, (c₀ + c₁ * t + c₂ * t ^ 2) =
      c₀ * a + c₁ * a ^ 2 / 2 + c₂ * a ^ 3 / 3 := by
  have hftc : ∀ x ∈ Set.uIcc (0 : ℝ) a,
      HasDerivAt (fun t : ℝ ↦ c₀ * t + c₁ * t ^ 2 / 2 + c₂ * t ^ 3 / 3)
        (c₀ + c₁ * x + c₂ * x ^ 2) x := fun x _ ↦ by
    have h0 : HasDerivAt (fun t : ℝ ↦ c₀ * t) c₀ x := by
      simpa using (hasDerivAt_id x).const_mul c₀
    have h1 := ((hasDerivAt_pow 2 x).const_mul c₁).div_const 2
    have h2 := ((hasDerivAt_pow 3 x).const_mul c₂).div_const 3
    have hsum := (h0.add h1).add h2
    convert hsum using 1; ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2) volume 0 a :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2).intervalIntegrable 0 a
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint]
  ring

private theorem intervalIntegral_cubic_unit (c₀ c₁ c₂ c₃ : ℝ) :
    ∫ s in (0 : ℝ)..1, (c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3) =
      c₀ + c₁ / 2 + c₂ / 3 + c₃ / 4 := by
  have hftc : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ c₀ * s + c₁ * s ^ 2 / 2 + c₂ * s ^ 3 / 3 + c₃ * s ^ 4 / 4)
        (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) x := fun x _ ↦ by
    have h0 : HasDerivAt (fun s : ℝ ↦ c₀ * s) c₀ x := by
      simpa using (hasDerivAt_id x).const_mul c₀
    have h1 := ((hasDerivAt_pow 2 x).const_mul c₁).div_const 2
    have h2 := ((hasDerivAt_pow 3 x).const_mul c₂).div_const 3
    have h3 := ((hasDerivAt_pow 4 x).const_mul c₃).div_const 4
    have hsum := ((h0.add h1).add h2).add h3
    convert hsum using 1; ring
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3) volume 0 1 :=
    (by fun_prop : Continuous fun s : ℝ ↦ c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3)
      |>.intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint]
  ring

/-- Exact 2D Lebesgue mass matrix integral $\int_K \psi_i \psi_j \, \mathrm{d}S$ on any
non-degenerate planar triangle $V$. -/
theorem integral_mul_triBarycentric {V : Fin 3 → ℝ × ℝ} (hV : triSignedArea V ≠ 0)
    (i j : Fin 3) :
    ∫ z in triSet V, triBarycentric V i z * triBarycentric V j z =
      |triSignedArea V| * if i = j then 1 / 6 else 1 / 12 := by
  have hcont : ContinuousOn (fun z ↦ triBarycentric V i z * triBarycentric V j z) (triSet V) :=
    ((continuous_triBarycentric V i).mul (continuous_triBarycentric V j)).continuousOn
  rw [integral_triSet_eq_iterated hV hcont, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h00 : ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s), (1 - s - t) * (1 - s - t) = 1 / 12 := by
    have hin : ∀ s : ℝ, ∫ t in (0 : ℝ)..(1 - s), (1 - s - t) * (1 - s - t) =
        (1 / 3 : ℝ) + (-1 : ℝ) * s + 1 * s ^ 2 + (-1 / 3 : ℝ) * s ^ 3 := fun s ↦ by
      have hp : (fun t : ℝ ↦ (1 - s - t) * (1 - s - t)) =
          fun t ↦ (1 - s) ^ 2 + (-2 * (1 - s)) * t + 1 * t ^ 2 := by ext t; ring
      rw [hp, intervalIntegral_quad]; ring
    simp_rw [hin]; rw [intervalIntegral_cubic_unit]; ring
  have h01 : ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s), (1 - s - t) * s = 1 / 24 := by
    have hin : ∀ s : ℝ, ∫ t in (0 : ℝ)..(1 - s), (1 - s - t) * s =
        (0 : ℝ) + (1 / 2 : ℝ) * s + (-1 : ℝ) * s ^ 2 + (1 / 2 : ℝ) * s ^ 3 := fun s ↦ by
      have hp : (fun t : ℝ ↦ (1 - s - t) * s) =
          fun t ↦ (1 - s) * s + (-s) * t + 0 * t ^ 2 := by ext t; ring
      rw [hp, intervalIntegral_quad]; ring
    simp_rw [hin]; rw [intervalIntegral_cubic_unit]; ring
  have h02 : ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s), (1 - s - t) * t = 1 / 24 := by
    have hin : ∀ s : ℝ, ∫ t in (0 : ℝ)..(1 - s), (1 - s - t) * t =
        (1 / 6 : ℝ) + (-1 / 2 : ℝ) * s + (1 / 2 : ℝ) * s ^ 2 + (-1 / 6 : ℝ) * s ^ 3 := fun s ↦ by
      have hp : (fun t : ℝ ↦ (1 - s - t) * t) =
          fun t ↦ 0 + (1 - s) * t + (-1) * t ^ 2 := by ext t; ring
      rw [hp, intervalIntegral_quad]; ring
    simp_rw [hin]; rw [intervalIntegral_cubic_unit]; ring
  have h10 : ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s), s * (1 - s - t) = 1 / 24 := by
    have hswap : ∀ s t : ℝ, s * (1 - s - t) = (1 - s - t) * s := fun s t ↦ mul_comm _ _
    simp_rw [hswap]; exact h01
  have h20 : ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s), t * (1 - s - t) = 1 / 24 := by
    have hswap : ∀ s t : ℝ, t * (1 - s - t) = (1 - s - t) * t := fun s t ↦ mul_comm _ _
    simp_rw [hswap]; exact h02
  have h11 : ∫ s in (0 : ℝ)..1, ∫ _t in (0 : ℝ)..(1 - s), s * s = 1 / 12 := by
    have hin : ∀ s : ℝ, ∫ _t in (0 : ℝ)..(1 - s), s * s =
        (0 : ℝ) + 0 * s + 1 * s ^ 2 + (-1 : ℝ) * s ^ 3 := fun s ↦ by
      have hp : (fun _t : ℝ ↦ s * s) = fun t ↦ s ^ 2 + 0 * t + 0 * t ^ 2 := by ext t; ring
      rw [hp, intervalIntegral_quad]; ring
    simp_rw [hin]; rw [intervalIntegral_cubic_unit]; ring
  have h12 : ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s), s * t = 1 / 24 := by
    have hin : ∀ s : ℝ, ∫ t in (0 : ℝ)..(1 - s), s * t =
        (0 : ℝ) + (1 / 2 : ℝ) * s + (-1 : ℝ) * s ^ 2 + (1 / 2 : ℝ) * s ^ 3 := fun s ↦ by
      have hp : (fun t : ℝ ↦ s * t) = fun t ↦ 0 + s * t + 0 * t ^ 2 := by ext t; ring
      rw [hp, intervalIntegral_quad]; ring
    simp_rw [hin]; rw [intervalIntegral_cubic_unit]; ring
  have h22 : ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s), t * t = 1 / 12 := by
    have hin : ∀ s : ℝ, ∫ t in (0 : ℝ)..(1 - s), t * t =
        (1 / 3 : ℝ) + (-1 : ℝ) * s + 1 * s ^ 2 + (-1 / 3 : ℝ) * s ^ 3 := fun s ↦ by
      have hp : (fun t : ℝ ↦ t * t) = fun t ↦ 0 + 0 * t + 1 * t ^ 2 := by ext t; ring
      rw [hp, intervalIntegral_quad]; ring
    simp_rw [hin]; rw [intervalIntegral_cubic_unit]; ring
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      triBarycentric_triMap_zero hV, triBarycentric_triMap_one hV, triBarycentric_triMap_two hV]
  · rw [h00]; ring
  · rw [h01]; ring
  · rw [h02]; ring
  · rw [h10]; ring
  · rw [h11]; ring
  · rw [h12]; ring
  · rw [h20]; ring
  · simp_rw [mul_comm]; rw [h12]; ring
  · rw [h22]; ring

/-- Exact 2D Lebesgue mass matrix integral $\int_K \psi_i \psi_j \, \mathrm{d}S$ on any equilateral
triangle of side length $h$. -/
theorem IsEquilateralTri.integral_mul_triBarycentric {V : Fin 3 → ℝ × ℝ} {h : ℝ}
    (hV : IsEquilateralTri V h) (i j : Fin 3) :
    ∫ z in triSet V, triBarycentric V i z * triBarycentric V j z =
      if i = j then Real.sqrt 3 / 24 * h ^ 2 else Real.sqrt 3 / 48 * h ^ 2 := by
  rw [Papers.arxiv_2011_11021.integral_mul_triBarycentric hV.triSignedArea_ne_zero,
    hV.abs_triSignedArea]
  split_ifs <;> ring

end Papers.arxiv_2011_11021
