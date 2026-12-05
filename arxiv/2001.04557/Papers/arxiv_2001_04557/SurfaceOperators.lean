module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn P. Drake, Grady B. Wright, "A
   stable algorithm for divergence-free radial basis functions in the flat limit",
   arXiv:2001.04557 (v2), https://arxiv.org/abs/2001.04557, DOI:
   https://doi.org/10.1016/j.jcp.2020.109595. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.TangentialCalculus.Divergence
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Extrinsic Surface-Curl Operator, Sphere Tangent Frames, and Target Stream Field

This module formalizes the extrinsic differential and geometric foundations on the unit sphere
$\mathbb{S}^2 \subset \mathbb{R}^3$ together with the smooth benchmark stream function and surface
divergence-free velocity field from Kathryn P. Drake and Grady B. Wright, *A stable algorithm for
divergence-free radial basis functions in the flat limit* (`arXiv:2001.04557v2`).

1. **Extrinsic surface-curl (`rot`) operator (`TangentialCalculus`)**: The Cartesian surface-curl
   operator $\mathbf{L}_{\mathbf{x}} \psi = Q(\mathbf{x})\,\nabla_{\mathbf{x}} \psi =
   \mathbf{x} \times \nabla \psi(\mathbf{x})$ built from `TauCeti.crossProductMatrix` and
   `TangentialCalculus.ambientGrad`, its linearity and tangency laws, cross-product duality with
   `TangentialCalculus.scalarTangentialGrad`, exact pointwise surface divergence-freeness
   $\mathrm{div}_{\mathbb{S}^2}(\mathbf{L}\psi) = 0$ for $C^2$ scalar potentials via symmetry of
   second Fréchet derivatives, and uniqueness of the stream function up to an additive constant on
   $\mathbb{S}^2$ along great-circle arcs.
2. **Orthonormal sphere tangent frames (`TangentialCalculus`)**: Orthonormal tangent frames
   $(\mathbf{y}, \mathbf{a}, \mathbf{b})$ with $\mathbf{a} = \mathbf{y} \times \mathbf{b}$, the
   $3 \times 2$ frame matrix $[\mathbf{a}\ \mathbf{b}]$ satisfying
   $[\mathbf{a}\ \mathbf{b}]^\mathrm{T}[\mathbf{a}\ \mathbf{b}] = I_2$ and
   $[\mathbf{a}\ \mathbf{b}][\mathbf{a}\ \mathbf{b}]^\mathrm{T} = P(\mathbf{y})$, two-component
   coordinate representation of tangent vectors, and the explicit Cartesian meridional and zonal
   basis vectors extended across the poles $[0, 0, \pm 1]$.
3. **Target stream function and divergence-free benchmark field (`RadialBasis`)**: The concrete
   smooth stream function $\psi$ of five superposed zonal and Gaussian features, the induced
   velocity field $\mathbf{u} = \mathbf{L}\psi$, its $C^\infty$ smoothness, tangency, exact surface
   divergence-freeness on $\mathbb{S}^2$, nontriviality on $\mathbb{S}^2$, and the degree-`42`
   (`T42`) vector spherical harmonic node count $42 \cdot (42 + 2) / 2 = 924$.

## Main declarations

* `TangentialCalculus.isUnitNormal_ofLp_mem_sphere`,
  `TangentialCalculus.mem_sphere_toLp_iff_isUnitNormal`: bridge between
  `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` and `TangentialCalculus.IsUnitNormal`.
* `TangentialCalculus.surfaceCurl`, `TangentialCalculus.surfaceCurl_eq_cross`,
  `TangentialCalculus.dotProduct_self_surfaceCurl`,
  `TangentialCalculus.crossProduct_scalarTangentialGrad_eq_surfaceCurl`,
  `TangentialCalculus.neg_crossProduct_surfaceCurl_eq_scalarTangentialGrad`,
  `TangentialCalculus.surfaceCurl_eq_zero_iff_scalarTangentialGrad_eq_zero`,
  `TangentialCalculus.contDiff_surfaceCurl`, `TangentialCalculus.contDiff_top_surfaceCurl`:
  extrinsic surface-curl operator, tangency, smoothness, and duality with `scalarTangentialGrad`.
* `TangentialCalculus.vecSurfaceDiv_surfaceCurl`,
  `TangentialCalculus.vecSurfaceDiv_sphereUnitNormal_surfaceCurl`,
  `TangentialCalculus.vecSurfaceDiv_surfaceCurl_of_contDiff`,
  `TangentialCalculus.vecSurfaceDiv_surfaceCurl_of_contDiff_top`,
  `TangentialCalculus.vecSurfaceDiv_surfaceCurl_sphere`: exact surface divergence-freeness of
  `surfaceCurl ψ`.
* `TangentialCalculus.surfaceCurl_eq_on_sphere_iff_sub_eq_const`,
  `TangentialCalculus.exists_const_sub_eq_of_surfaceCurl_eq_on_sphere`: characterization of equal
  surface curls on $\mathbb{S}^2$ up to an additive constant.
* `TangentialCalculus.IsSphereTangentFrame`, `TangentialCalculus.tangentBasisMatrix`,
  `TangentialCalculus.meridionalVec`, `TangentialCalculus.zonalVec`,
  `TangentialCalculus.isSphereTangentFrame_meridional_zonal`: orthonormal sphere tangent frames,
  projector factorization, and explicit meridional/zonal tangent vectors.
* `RadialBasis.targetStreamFunction`, `RadialBasis.targetDivFreeField`,
  `RadialBasis.contDiff_targetStreamFunction`, `RadialBasis.contDiff_targetDivFreeField`,
  `RadialBasis.vecSurfaceDiv_targetDivFreeField_sphere`,
  `RadialBasis.exists_targetDivFreeField_sphere_ne_zero`, `RadialBasis.t42_node_count`: concrete
  benchmark stream function, velocity field, and `T42` node count.

## Source correspondence

* `vector_rbf_qr_short_arxiv.tex` (`arXiv:2001.04557v2`):
  * Section 2.1, Eq. (1):
    `TangentialCalculus.surfaceCurl`, exact surface divergence-freeness, and stream function
    uniqueness up to a constant on $\mathbb{S}^2$.
  * Section 2.2, Eq. (6):
    `TangentialCalculus.IsSphereTangentFrame`, `TangentialCalculus.tangentBasisMatrix`,
    `TangentialCalculus.meridionalVec`, `TangentialCalculus.zonalVec`, and two-degree-of-freedom
    tangent vector coordinates.
  * Section 4, Eq. (28):
    `RadialBasis.targetStreamFunction`, `RadialBasis.targetDivFreeField`, and
    `RadialBasis.t42_node_count`.

## Formalization notes

* Section 4, Eq. (28) (`vector_rbf_qr_short_arxiv.tex`, line 1249) prints
  $8(z + 0.21^2)$ instead of $8(z + 0.21)^2$ in the final Gaussian exponent; `targetStreamFunction`
  formalizes the compiled source expression verbatim.
-/

public section

namespace Papers.arxiv_2001_04557
open _root_.TangentialCalculus


open Matrix

namespace TangentialCalculus

/-! ### Unit sphere membership and `TauCeti.crossProductMatrix` identities -/

section SphereAndCrossMatrix

/-- A vector `v : Fin 3 → ℝ` defines a point of the Euclidean unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` via `WithLp.toLp 2` if and only if
`IsUnitNormal v` holds. -/
theorem mem_sphere_toLp_iff_isUnitNormal (v : Fin 3 → ℝ) :
    WithLp.toLp 2 v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ IsUnitNormal v := by
  rw [mem_sphere_zero_iff_norm, isUnitNormal_def]
  have hsq : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = dotProduct v v := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    simp [dotProduct, Real.norm_eq_abs, sq]
  constructor
  · intro hn
    rw [← hsq, hn, one_pow]
  · intro hd
    have hnn : 0 ≤ ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3))‖ := norm_nonneg _
    nlinarith

/-- Every point `x` on the Euclidean unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`
has underlying coordinate vector `x.1.ofLp` satisfying `IsUnitNormal`. -/
theorem isUnitNormal_ofLp_mem_sphere (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsUnitNormal x.1.ofLp :=
  (mem_sphere_toLp_iff_isUnitNormal x.1.ofLp).mp x.2

@[simp, grind =]
theorem dotProduct_ofLp_mem_sphere_self (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    dotProduct x.1.ofLp x.1.ofLp = 1 :=
  (isUnitNormal_ofLp_mem_sphere x).dotProduct_self

/-- Self-annihilation of the hat matrix: `Q(x) x = 0`. -/
theorem crossProductMatrix_mulVec_self (x : Fin 3 → ℝ) :
    TauCeti.crossProductMatrix ℝ x *ᵥ x = 0 := by
  rw [TauCeti.crossProductMatrix_mulVec, cross_self]

/-- Skew-symmetry of `TauCeti.crossProductMatrix ℝ x` with respect to `dotProduct`. -/
theorem dotProduct_crossProductMatrix_mulVec (x u v : Fin 3 → ℝ) :
    dotProduct u (TauCeti.crossProductMatrix ℝ x *ᵥ v) =
      -dotProduct (TauCeti.crossProductMatrix ℝ x *ᵥ u) v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, TauCeti.transpose_crossProductMatrix, neg_mulVec,
    neg_dotProduct]

/-- For a unit normal `x`, the square of the hat matrix `Q(x)` equals `-tangentProj x`. -/
theorem crossProductMatrix_mul_crossProductMatrix {x : Fin 3 → ℝ} (hx : IsUnitNormal x) :
    TauCeti.crossProductMatrix ℝ x * TauCeti.crossProductMatrix ℝ x = -tangentProj x := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
  simp only [toLin'_apply, ← mulVec_mulVec, TauCeti.crossProductMatrix_mulVec,
    cross_cross_eq_smul_sub_smul', hx.dotProduct_self, one_smul, neg_mulVec, tangentProj_mulVec,
    neg_sub]

/-- For a unit normal `x`, `Q(x)ᵀ * Q(x) = tangentProj x`. -/
theorem transpose_crossProductMatrix_mul_self {x : Fin 3 → ℝ} (hx : IsUnitNormal x) :
    (TauCeti.crossProductMatrix ℝ x)ᵀ * TauCeti.crossProductMatrix ℝ x = tangentProj x := by
  rw [TauCeti.transpose_crossProductMatrix, Matrix.neg_mul,
    crossProductMatrix_mul_crossProductMatrix hx, neg_neg]

end SphereAndCrossMatrix

/-! ### Extrinsic surface-curl (`rot`) operator -/

section SurfaceCurl

/-- The extrinsic Cartesian surface-curl (`rot`) operator `L_x ψ = Q(x) ∇ψ(x)` mapping an ambient
scalar function `ψ : (Fin 3 → ℝ) → ℝ` to `TauCeti.crossProductMatrix ℝ x *ᵥ ambientGrad ψ x`. -/
noncomputable def surfaceCurl (ψ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  TauCeti.crossProductMatrix ℝ x *ᵥ ambientGrad ψ x

/-- Definitional unfolding of `surfaceCurl`. -/
theorem surfaceCurl_def (ψ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    surfaceCurl ψ x = TauCeti.crossProductMatrix ℝ x *ᵥ ambientGrad ψ x := by
  rfl

/-- The extrinsic surface-curl equals the cross product `x × ∇ψ(x)`. -/
@[grind =]
theorem surfaceCurl_eq_cross (ψ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    surfaceCurl ψ x = crossProduct x (ambientGrad ψ x) := by
  rw [surfaceCurl_def, TauCeti.crossProductMatrix_mulVec]

/-- Local germ invariance of `surfaceCurl`. -/
theorem surfaceCurl_eq_of_eventuallyEq {ψ₁ ψ₂ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (h : ψ₁ =ᶠ[nhds x] ψ₂) :
    surfaceCurl ψ₁ x = surfaceCurl ψ₂ x := by
  rw [surfaceCurl_def, surfaceCurl_def, ambientGrad_eq_of_eventuallyEq h]

/-- Constant scalar functions are annihilated by `surfaceCurl`. -/
@[simp]
theorem surfaceCurl_const (c : ℝ) (x : Fin 3 → ℝ) :
    surfaceCurl (fun _ ↦ c) x = 0 := by
  rw [surfaceCurl_def, ambientGrad_const, mulVec_zero]

/-- Negation commutes with `surfaceCurl`. -/
@[simp]
theorem surfaceCurl_neg (ψ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    surfaceCurl (fun y ↦ -ψ y) x = -surfaceCurl ψ x := by
  have hgrad : ambientGrad (fun y ↦ -ψ y) x = -ambientGrad ψ x := by
    ext i
    change fderiv ℝ (-ψ) x (Pi.single i 1) = -fderiv ℝ ψ x (Pi.single i 1)
    rw [fderiv_neg, neg_apply]
  rw [surfaceCurl_def, surfaceCurl_def, hgrad, mulVec_neg]

/-- Constant scalar multiplication commutes with `surfaceCurl`. -/
theorem surfaceCurl_const_smul (c : ℝ) (ψ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    surfaceCurl (fun y ↦ c * ψ y) x = c • surfaceCurl ψ x := by
  have hgrad : ambientGrad (fun y ↦ c * ψ y) x = c • ambientGrad ψ x := by
    by_cases hc : c = 0
    · subst hc; simp
    · by_cases hψ : DifferentiableAt ℝ ψ x
      · exact ambientGrad_smul c hψ
      · have hnc : ¬ DifferentiableAt ℝ (fun y ↦ c * ψ y) x := fun hd ↦ by
          have heq : ψ = fun y ↦ c⁻¹ * (c * ψ y) := by
            funext y; field_simp [hc]
          rw [heq] at hψ
          exact hψ (hd.const_mul c⁻¹)
        ext i
        simp [ambientGrad_apply, fderiv_zero_of_not_differentiableAt hψ,
          fderiv_zero_of_not_differentiableAt hnc]
  rw [surfaceCurl_def, surfaceCurl_def, hgrad, mulVec_smul]

/-- Adding an ambient constant leaves `surfaceCurl` unchanged. -/
@[simp]
theorem surfaceCurl_add_const (ψ : (Fin 3 → ℝ) → ℝ) (c : ℝ) (x : Fin 3 → ℝ) :
    surfaceCurl (fun y ↦ ψ y + c) x = surfaceCurl ψ x := by
  have hgrad : ambientGrad (fun y ↦ ψ y + c) x = ambientGrad ψ x := by
    ext i
    simp [ambientGrad_apply, fderiv_add_const]
  rw [surfaceCurl_def, surfaceCurl_def, hgrad]

/-- Subtracting an ambient constant leaves `surfaceCurl` unchanged. -/
@[simp]
theorem surfaceCurl_sub_const (ψ : (Fin 3 → ℝ) → ℝ) (c : ℝ) (x : Fin 3 → ℝ) :
    surfaceCurl (fun y ↦ ψ y - c) x = surfaceCurl ψ x := by
  simpa only [sub_eq_add_neg] using surfaceCurl_add_const ψ (-c) x

/-- Additivity of `surfaceCurl` for functions differentiable at `x`. -/
theorem surfaceCurl_add {ψ₁ ψ₂ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (h₁ : DifferentiableAt ℝ ψ₁ x) (h₂ : DifferentiableAt ℝ ψ₂ x) :
    surfaceCurl (fun y ↦ ψ₁ y + ψ₂ y) x = surfaceCurl ψ₁ x + surfaceCurl ψ₂ x := by
  rw [surfaceCurl_def, ambientGrad_add h₁ h₂, mulVec_add, ← surfaceCurl_def, ← surfaceCurl_def]

/-- Subtraction rule for `surfaceCurl` for functions differentiable at `x`. -/
theorem surfaceCurl_sub {ψ₁ ψ₂ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (h₁ : DifferentiableAt ℝ ψ₁ x) (h₂ : DifferentiableAt ℝ ψ₂ x) :
    surfaceCurl (fun y ↦ ψ₁ y - ψ₂ y) x = surfaceCurl ψ₁ x - surfaceCurl ψ₂ x := by
  rw [surfaceCurl_def, ambientGrad_sub h₁ h₂, mulVec_sub, ← surfaceCurl_def, ← surfaceCurl_def]

/-- Tangency of `surfaceCurl`: `x ⬝ᵥ surfaceCurl ψ x = 0` for every `x : Fin 3 → ℝ`. -/
@[simp, grind =]
theorem dotProduct_self_surfaceCurl (ψ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    dotProduct x (surfaceCurl ψ x) = 0 := by
  rw [surfaceCurl_eq_cross, dot_self_cross]

@[simp, grind =]
theorem dotProduct_surfaceCurl_self (ψ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    dotProduct (surfaceCurl ψ x) x = 0 := by
  rw [dotProduct_comm, dotProduct_self_surfaceCurl]

/-- `surfaceCurl ψ x` is tangential to `x` in the sense of `IsTangentialVec`. -/
theorem isTangentialVec_surfaceCurl (ψ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    IsTangentialVec x (surfaceCurl ψ x) :=
  dotProduct_self_surfaceCurl ψ x

/-- Tangency of `surfaceCurl` specialized to `x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`.
-/
theorem dotProduct_ofLp_surfaceCurl (ψ : (Fin 3 → ℝ) → ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    dotProduct x.1.ofLp (surfaceCurl ψ x.1.ofLp) = 0 :=
  dotProduct_self_surfaceCurl ψ x.1.ofLp

/-- Symmetric tangency of `surfaceCurl` specialized to
`x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
theorem dotProduct_surfaceCurl_ofLp (ψ : (Fin 3 → ℝ) → ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    dotProduct (surfaceCurl ψ x.1.ofLp) x.1.ofLp = 0 :=
  dotProduct_surfaceCurl_self ψ x.1.ofLp

/-- Crossing `x` with `scalarTangentialGrad x ψ x` recovers `surfaceCurl ψ x`. -/
theorem crossProduct_scalarTangentialGrad_eq_surfaceCurl (ψ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    crossProduct x (scalarTangentialGrad x ψ x) = surfaceCurl ψ x := by
  rw [scalarTangentialGrad_def, tangentProj_mulVec, map_sub, map_smul, cross_self, smul_zero,
    sub_zero, ← surfaceCurl_eq_cross]

/-- For a unit normal `x`, `-(x × surfaceCurl ψ x)` recovers `scalarTangentialGrad x ψ x`. -/
theorem neg_crossProduct_surfaceCurl_eq_scalarTangentialGrad {x : Fin 3 → ℝ} (hx : IsUnitNormal x)
    (ψ : (Fin 3 → ℝ) → ℝ) :
    -crossProduct x (surfaceCurl ψ x) = scalarTangentialGrad x ψ x := by
  rw [surfaceCurl_eq_cross, cross_cross_eq_smul_sub_smul', hx.dotProduct_self, one_smul, neg_sub,
    scalarTangentialGrad_def, tangentProj_mulVec]

/-- For a unit normal `x`, `surfaceCurl ψ x` vanishes if and only if `scalarTangentialGrad x ψ x`
vanishes. -/
theorem surfaceCurl_eq_zero_iff_scalarTangentialGrad_eq_zero {x : Fin 3 → ℝ} (hx : IsUnitNormal x)
    (ψ : (Fin 3 → ℝ) → ℝ) :
    surfaceCurl ψ x = 0 ↔ scalarTangentialGrad x ψ x = 0 := by
  constructor
  · intro h0
    rw [← neg_crossProduct_surfaceCurl_eq_scalarTangentialGrad hx, h0, map_zero, neg_zero]
  · intro h0
    rw [← crossProduct_scalarTangentialGrad_eq_surfaceCurl, h0, map_zero]

/-- Smoothness of `surfaceCurl`: if `ψ` is `C^n` on `ℝ³` and `m + 1 ≤ n`, then `surfaceCurl ψ` is
`C^m` on `ℝ³`. -/
theorem contDiff_surfaceCurl {ψ : (Fin 3 → ℝ) → ℝ} {m n : WithTop ℕ∞} (hψ : ContDiff ℝ n ψ)
    (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (surfaceCurl ψ) := by
  have hf : ContDiff ℝ m (fderiv ℝ ψ) := hψ.fderiv_right hmn
  have hgrad : ∀ k : Fin 3, ContDiff ℝ m (fun x ↦ ambientGrad ψ x k) := fun k ↦ by
    let ev : ((Fin 3 → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))
    exact ev.contDiff.comp hf
  have hcoord : ∀ a : Fin 3, ContDiff ℝ m (fun x : Fin 3 → ℝ ↦ x a) := fun a ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a).contDiff
  rw [contDiff_pi]
  intro i
  fin_cases i
  · have heq : (fun x ↦ surfaceCurl ψ x 0) =
        fun x ↦ x 1 * ambientGrad ψ x 2 - x 2 * ambientGrad ψ x 1 := by
      funext x; simp [surfaceCurl_eq_cross, cross_apply]
    rw [Fin.zero_eta, heq]
    exact ((hcoord 1).mul (hgrad 2)).sub ((hcoord 2).mul (hgrad 1))
  · have heq : (fun x ↦ surfaceCurl ψ x 1) =
        fun x ↦ x 2 * ambientGrad ψ x 0 - x 0 * ambientGrad ψ x 2 := by
      funext x; simp [surfaceCurl_eq_cross, cross_apply]
    rw [Fin.mk_one, heq]
    exact ((hcoord 2).mul (hgrad 0)).sub ((hcoord 0).mul (hgrad 2))
  · have heq : (fun x ↦ surfaceCurl ψ x 2) =
        fun x ↦ x 0 * ambientGrad ψ x 1 - x 1 * ambientGrad ψ x 0 := by
      funext x; simp [surfaceCurl_eq_cross, cross_apply]
    change ContDiff ℝ m (fun x ↦ surfaceCurl ψ x 2)
    rw [heq]
    exact ((hcoord 0).mul (hgrad 1)).sub ((hcoord 1).mul (hgrad 0))

/-- Smooth (`C^∞`) functions on `ℝ³` are mapped by `surfaceCurl` to smooth (`C^∞`) vector fields. -/
theorem contDiff_top_surfaceCurl {ψ : (Fin 3 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (surfaceCurl ψ) :=
  contDiff_surfaceCurl hψ (by simp)

end SurfaceCurl

/-! ### Exact surface divergence-freeness of `surfaceCurl` -/

section SurfaceDivFree

private lemma differentiableAt_ambientGrad_coord {ψ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) (k : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ ambientGrad ψ y k) x := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  let ev : ((Fin 3 → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))
  exact (ev.hasFDerivAt.comp x hdf.hasFDerivAt).differentiableAt

private lemma fderiv_ambientGrad_symm {ψ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) (j k : Fin 3) :
    fderiv ℝ (fun y ↦ ambientGrad ψ y j) x (Pi.single k 1) =
      fderiv ℝ (fun y ↦ ambientGrad ψ y k) x (Pi.single j 1) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have happ : ∀ i : Fin 3,
      fderiv ℝ (fun y ↦ ambientGrad ψ y i) x =
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ)) :
          ((Fin 3 → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ).comp (fderiv ℝ (fderiv ℝ ψ) x) :=
    fun i ↦ by
      let ev : ((Fin 3 → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))
      exact (ev.hasFDerivAt.comp x hdf.hasFDerivAt).fderiv
  rw [happ j, happ k, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.apply_apply]
  exact (hψ.isSymmSndFDerivAt (by simp)).eq (Pi.single k 1) (Pi.single j 1)

private lemma fderiv_coord_mul_ambientGrad {ψ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) (a k j : Fin 3) :
    fderiv ℝ (fun y ↦ y a * ambientGrad ψ y k) x (Pi.single j 1) =
      x a * fderiv ℝ (fun y ↦ ambientGrad ψ y k) x (Pi.single j 1) +
        ambientGrad ψ x k * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) a := by
  let pa : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a
  have hya : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y a) x := pa.differentiableAt
  have hgk : DifferentiableAt ℝ (fun y ↦ ambientGrad ψ y k) x :=
    differentiableAt_ambientGrad_coord hψ k
  have hmul := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1)) (fderiv_fun_mul hya hgk)
  have hproj : fderiv ℝ (fun y : Fin 3 → ℝ ↦ y a) x = pa := pa.fderiv
  simpa [pa, hproj, smul_eq_mul, add_comm] using hmul

/-- **Exact surface divergence-freeness of the extrinsic surface-curl**: if `ψ` is `C^2` at `x`,
then `vecSurfaceDiv x (surfaceCurl ψ) x = 0`. Both the ambient trace of `∇(x × ∇ψ)` and its radial
quadratic form vanish identically by symmetry of the second Fréchet derivative of `ψ`. -/
theorem vecSurfaceDiv_surfaceCurl {ψ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) :
    vecSurfaceDiv x (surfaceCurl ψ) x = 0 := by
  have hg : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ ambientGrad ψ y k) x :=
    differentiableAt_ambientGrad_coord hψ
  have hy : ∀ a : Fin 3, DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y a) x :=
    fun a ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a).differentiableAt
  have hc0 : ∀ j : Fin 3,
      ambientGrad (fun y ↦ surfaceCurl ψ y 0) x j =
        (x 1 * fderiv ℝ (fun y ↦ ambientGrad ψ y 2) x (Pi.single j 1) +
          ambientGrad ψ x 2 * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) 1) -
        (x 2 * fderiv ℝ (fun y ↦ ambientGrad ψ y 1) x (Pi.single j 1) +
          ambientGrad ψ x 1 * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) 2) := by
    intro j
    have heq : (fun y ↦ surfaceCurl ψ y 0) =
        fun y ↦ y 1 * ambientGrad ψ y 2 - y 2 * ambientGrad ψ y 1 := by
      funext y; simp [surfaceCurl_eq_cross, cross_apply]
    rw [ambientGrad_apply, heq, fderiv_fun_sub ((hy 1).fun_mul (hg 2)) ((hy 2).fun_mul (hg 1)),
      sub_apply, fderiv_coord_mul_ambientGrad hψ,
      fderiv_coord_mul_ambientGrad hψ]
  have hc1 : ∀ j : Fin 3,
      ambientGrad (fun y ↦ surfaceCurl ψ y 1) x j =
        (x 2 * fderiv ℝ (fun y ↦ ambientGrad ψ y 0) x (Pi.single j 1) +
          ambientGrad ψ x 0 * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) 2) -
        (x 0 * fderiv ℝ (fun y ↦ ambientGrad ψ y 2) x (Pi.single j 1) +
          ambientGrad ψ x 2 * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) 0) := by
    intro j
    have heq : (fun y ↦ surfaceCurl ψ y 1) =
        fun y ↦ y 2 * ambientGrad ψ y 0 - y 0 * ambientGrad ψ y 2 := by
      funext y; simp [surfaceCurl_eq_cross, cross_apply]
    rw [ambientGrad_apply, heq, fderiv_fun_sub ((hy 2).fun_mul (hg 0)) ((hy 0).fun_mul (hg 2)),
      sub_apply, fderiv_coord_mul_ambientGrad hψ,
      fderiv_coord_mul_ambientGrad hψ]
  have hc2 : ∀ j : Fin 3,
      ambientGrad (fun y ↦ surfaceCurl ψ y 2) x j =
        (x 0 * fderiv ℝ (fun y ↦ ambientGrad ψ y 1) x (Pi.single j 1) +
          ambientGrad ψ x 1 * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) 0) -
        (x 1 * fderiv ℝ (fun y ↦ ambientGrad ψ y 0) x (Pi.single j 1) +
          ambientGrad ψ x 0 * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) 1) := by
    intro j
    have heq : (fun y ↦ surfaceCurl ψ y 2) =
        fun y ↦ y 0 * ambientGrad ψ y 1 - y 1 * ambientGrad ψ y 0 := by
      funext y; simp [surfaceCurl_eq_cross, cross_apply]
    rw [ambientGrad_apply, heq, fderiv_fun_sub ((hy 0).fun_mul (hg 1)) ((hy 1).fun_mul (hg 0)),
      sub_apply, fderiv_coord_mul_ambientGrad hψ,
      fderiv_coord_mul_ambientGrad hψ]
  have hs01 := fderiv_ambientGrad_symm hψ 1 0
  have hs02 := fderiv_ambientGrad_symm hψ 2 0
  have hs12 := fderiv_ambientGrad_symm hψ 2 1
  rw [vecSurfaceDiv_eq_sum_scalarTangentialGrad, Fin.sum_univ_three]
  simp only [scalarTangentialGrad_def, mulVec, dotProduct, Fin.sum_univ_three, tangentProj_apply,
    Matrix.one_apply, hc0, hc1, hc2, hs01, hs02, hs12, Pi.single_apply, Fin.isValue, one_ne_zero,
    Fin.reduceEq, ↓reduceIte]
  ring

/-- At any unit normal point `x`, `surfaceCurl ψ` has zero surface divergence with respect to the
normalized sphere normal `sphereUnitNormal x` whenever `ψ` is `C^2` at `x`. -/
theorem vecSurfaceDiv_sphereUnitNormal_surfaceCurl {ψ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) (hx : IsUnitNormal x) :
    vecSurfaceDiv (sphereUnitNormal x) (surfaceCurl ψ) x = 0 := by
  rw [sphereUnitNormal_eq_self hx]
  exact vecSurfaceDiv_surfaceCurl hψ

/-- Global `C^2` corollary of `vecSurfaceDiv_surfaceCurl`. -/
theorem vecSurfaceDiv_surfaceCurl_of_contDiff {ψ : (Fin 3 → ℝ) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (x : Fin 3 → ℝ) :
    vecSurfaceDiv x (surfaceCurl ψ) x = 0 :=
  vecSurfaceDiv_surfaceCurl hψ.contDiffAt

/-- Smooth (`C^∞`) corollary of `vecSurfaceDiv_surfaceCurl`. -/
theorem vecSurfaceDiv_surfaceCurl_of_contDiff_top {ψ : (Fin 3 → ℝ) → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (x : Fin 3 → ℝ) :
    vecSurfaceDiv x (surfaceCurl ψ) x = 0 :=
  vecSurfaceDiv_surfaceCurl (hψ.of_le (by simp)).contDiffAt

/-- Pointwise surface divergence-freeness of `surfaceCurl ψ` on the Euclidean unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` for `ψ` of class `C^2` at `x.1.ofLp`. -/
theorem vecSurfaceDiv_surfaceCurl_sphere {ψ : (Fin 3 → ℝ) → ℝ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hψ : ContDiffAt ℝ 2 ψ x.1.ofLp) :
    vecSurfaceDiv x.1.ofLp (surfaceCurl ψ) x.1.ofLp = 0 :=
  vecSurfaceDiv_surfaceCurl hψ

/-- Global `C^2` specialization of `vecSurfaceDiv_surfaceCurl` on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
theorem vecSurfaceDiv_surfaceCurl_sphere_of_contDiff {ψ : (Fin 3 → ℝ) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    vecSurfaceDiv x.1.ofLp (surfaceCurl ψ) x.1.ofLp = 0 :=
  vecSurfaceDiv_surfaceCurl_of_contDiff hψ x.1.ofLp

/-- Smooth (`C^∞`) specialization of `vecSurfaceDiv_surfaceCurl` on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
theorem vecSurfaceDiv_surfaceCurl_sphere_of_contDiff_top {ψ : (Fin 3 → ℝ) → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    vecSurfaceDiv x.1.ofLp (surfaceCurl ψ) x.1.ofLp = 0 :=
  vecSurfaceDiv_surfaceCurl_of_contDiff_top hψ x.1.ofLp

end SurfaceDivFree

/-! ### Stream function uniqueness up to an additive constant on `𝕊²` -/

section StreamFunctionUniqueness

private noncomputable def greatCircle (p u : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  Real.cos t • p + Real.sin t • u

private lemma isUnitNormal_greatCircle {p u : Fin 3 → ℝ}
    (hp : IsUnitNormal p) (hu : IsUnitNormal u) (hpu : dotProduct p u = 0) (t : ℝ) :
    IsUnitNormal (greatCircle p u t) := by
  have hup : dotProduct u p = 0 := by rw [dotProduct_comm, hpu]
  rw [isUnitNormal_def, greatCircle, add_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, hp.dotProduct_self, hu.dotProduct_self,
    hpu, hup]
  simp only [smul_eq_mul, mul_zero, mul_one, add_zero, zero_add]
  simpa only [sq] using Real.cos_sq_add_sin_sq t

private lemma hasDerivAt_greatCircle (p u : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (greatCircle p u) ((-Real.sin t) • p + Real.cos t • u) t :=
  ((Real.hasDerivAt_cos t).smul_const p).add ((Real.hasDerivAt_sin t).smul_const u)

private lemma dotProduct_greatCircle_deriv {p u : Fin 3 → ℝ}
    (hp : IsUnitNormal p) (hu : IsUnitNormal u) (hpu : dotProduct p u = 0) (t : ℝ) :
    dotProduct (greatCircle p u t) ((-Real.sin t) • p + Real.cos t • u) = 0 := by
  have hup : dotProduct u p = 0 := by rw [dotProduct_comm, hpu]
  rw [greatCircle, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
    smul_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
    dotProduct_smul, dotProduct_smul, hp.dotProduct_self, hu.dotProduct_self, hpu, hup]
  simp only [smul_eq_mul]
  ring

private lemma apply_eq_along_greatCircle {φ : (Fin 3 → ℝ) → ℝ} {p u : Fin 3 → ℝ}
    (hp : IsUnitNormal p) (hu : IsUnitNormal u) (hpu : dotProduct p u = 0)
    (hdiff : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      DifferentiableAt ℝ φ x.1.ofLp)
    (hgrad : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      scalarTangentialGrad x.1.ofLp φ x.1.ofLp = 0) (t : ℝ) :
    φ (greatCircle p u t) = φ p := by
  have hderiv : ∀ s : ℝ, HasDerivAt (φ ∘ greatCircle p u) 0 s := by
    intro s
    let qs : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨WithLp.toLp 2 (greatCircle p u s),
        (mem_sphere_toLp_iff_isUnitNormal _).mpr (isUnitNormal_greatCircle hp hu hpu s)⟩
    have hφs : DifferentiableAt ℝ φ (greatCircle p u s) := hdiff qs
    have hcomp := hφs.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_greatCircle p u s)
    have hval : fderiv ℝ φ (greatCircle p u s) ((-Real.sin s) • p + Real.cos s • u) = 0 := by
      have horth : IsTangentialVec (greatCircle p u s) ((-Real.sin s) • p + Real.cos s • u) :=
        dotProduct_greatCircle_deriv hp hu hpu s
      rw [fderiv_apply_eq_dotProduct_ambientGrad, ← tangentProj_mulVec_eq_self horth,
        dotProduct_tangentProj_mulVec, ← scalarTangentialGrad_def]
      have hz : scalarTangentialGrad (greatCircle p u s) φ (greatCircle p u s) = 0 := hgrad qs
      rw [hz, zero_dotProduct]
    rwa [hval] at hcomp
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hderiv s).differentiableAt) (fun s ↦ (hderiv s).deriv) t 0
  have hg0 : greatCircle p u 0 = p := by
    ext i; simp [greatCircle]
  simpa [Function.comp_def, hg0] using hconst

private lemma isUnitNormal_e0 : IsUnitNormal (![1, 0, 0] : Fin 3 → ℝ) := by
  rw [isUnitNormal_def]
  simp [Fin.sum_univ_three, dotProduct]

private lemma exists_orth_greatCircle_eq {q : Fin 3 → ℝ} (hq : IsUnitNormal q) :
    ∃ (u : Fin 3 → ℝ) (t : ℝ),
      IsUnitNormal u ∧ dotProduct (![1, 0, 0] : Fin 3 → ℝ) u = 0 ∧
        greatCircle (![1, 0, 0] : Fin 3 → ℝ) u t = q := by
  have hsum : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1 := by
    have h := hq.dotProduct_self
    simp only [dotProduct, Fin.sum_univ_three] at h
    linarith [sq (q 0), sq (q 1), sq (q 2)]
  have hq0_sq : q 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (q 1), sq_nonneg (q 2)]
  have hq0_abs : |q 0| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
  have hq0_bounds : -1 ≤ q 0 ∧ q 0 ≤ 1 := abs_le.mp hq0_abs
  let t : ℝ := Real.arccos (q 0)
  have hcos : Real.cos t = q 0 := Real.cos_arccos hq0_bounds.1 hq0_bounds.2
  have hsin : Real.sin t = Real.sqrt (q 1 ^ 2 + q 2 ^ 2) := by
    rw [Real.sin_arccos]
    congr 1
    linarith
  by_cases h12 : q 1 = 0 ∧ q 2 = 0
  · refine ⟨![0, 1, 0], t, ?_, ?_, ?_⟩
    · rw [isUnitNormal_def]; simp [dotProduct, Fin.sum_univ_three]
    · simp [dotProduct, Fin.sum_univ_three]
    · have hsin0 : Real.sin t = 0 := by rw [hsin, h12.1, h12.2]; simp
      ext i
      fin_cases i <;> simp [greatCircle, hcos, hsin0, h12.1, h12.2]
  · have hpos : 0 < q 1 ^ 2 + q 2 ^ 2 := by
      by_contra hle
      push Not at hle
      have h1 : q 1 = 0 := by nlinarith [sq_nonneg (q 1), sq_nonneg (q 2)]
      have h2 : q 2 = 0 := by nlinarith [sq_nonneg (q 1), sq_nonneg (q 2)]
      exact h12 ⟨h1, h2⟩
    let r : ℝ := Real.sqrt (q 1 ^ 2 + q 2 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hr_sq : r * r = q 1 ^ 2 + q 2 ^ 2 := Real.mul_self_sqrt hpos.le
    refine ⟨r⁻¹ • ![0, q 1, q 2], t, ?_, ?_, ?_⟩
    · rw [isUnitNormal_def]
      simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      calc r⁻¹ * 0 * (r⁻¹ * 0) + r⁻¹ * q 1 * (r⁻¹ * q 1) + r⁻¹ * q 2 * (r⁻¹ * q 2)
          = r⁻¹ * r⁻¹ * (q 1 ^ 2 + q 2 ^ 2) := by ring
        _ = r⁻¹ * r⁻¹ * (r * r) := by rw [hr_sq]
        _ = 1 := by field_simp [hr_ne]
    · simp [dotProduct, Fin.sum_univ_three]
    · ext i
      have hsr : Real.sin t = r := hsin
      fin_cases i <;> simp [greatCircle, hcos, hsr, hr_ne]

private lemma scalarTangentialGrad_eq_zero_of_const_on_sphere {φ : (Fin 3 → ℝ) → ℝ} {c : ℝ}
    (hconst : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, φ x.1.ofLp = c)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hφ : DifferentiableAt ℝ φ x.1.ofLp) :
    scalarTangentialGrad x.1.ofLp φ x.1.ofLp = 0 := by
  have hx : IsUnitNormal x.1.ofLp := isUnitNormal_ofLp_mem_sphere x
  by_contra hne
  let v : Fin 3 → ℝ := scalarTangentialGrad x.1.ofLp φ x.1.ofLp
  have hv_pos : 0 < dotProduct v v :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))
      fun h0 ↦ hne (dotProduct_self_eq_zero.mp h0.symm)
  let s : ℝ := Real.sqrt (dotProduct v v)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
  have hs_sq : s * s = dotProduct v v := Real.mul_self_sqrt hv_pos.le
  let u : Fin 3 → ℝ := s⁻¹ • v
  have hu : IsUnitNormal u := by
    rw [isUnitNormal_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hs_sq]
    field_simp [hs_ne]
  have hxu : dotProduct x.1.ofLp u = 0 := by
    rw [dotProduct_smul, isTangentialVec_scalarTangentialGrad hx φ x.1.ofLp, smul_zero]
  have hγ_const : ∀ t : ℝ, (φ ∘ greatCircle x.1.ofLp u) t = c := fun t ↦
    hconst ⟨WithLp.toLp 2 (greatCircle x.1.ofLp u t),
      (mem_sphere_toLp_iff_isUnitNormal _).mpr (isUnitNormal_greatCircle hx hu hxu t)⟩
  have hd1 : HasDerivAt (φ ∘ greatCircle x.1.ofLp u) 0 0 := by
    rw [funext hγ_const]
    exact hasDerivAt_const 0 c
  have hγ0 : greatCircle x.1.ofLp u 0 = x.1.ofLp := by ext i; simp [greatCircle]
  have hγ'0 : (-Real.sin 0) • x.1.ofLp + Real.cos 0 • u = u := by ext i; simp
  have hd2 : HasDerivAt (φ ∘ greatCircle x.1.ofLp u) (fderiv ℝ φ x.1.ofLp u) 0 := by
    have hc := (hγ0 ▸ hφ).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_greatCircle x.1.ofLp u 0)
    rwa [hγ0, hγ'0] at hc
  have hfu : fderiv ℝ φ x.1.ofLp u = 0 := hd2.unique hd1
  rw [fderiv_apply_eq_dotProduct_ambientGrad, dotProduct_smul, smul_eq_mul] at hfu
  have hgv : dotProduct (ambientGrad φ x.1.ofLp) v = 0 :=
    (mul_eq_zero.mp hfu).resolve_left (inv_ne_zero hs_ne)
  have hvv : dotProduct v v = 0 := by
    calc dotProduct v v
        = dotProduct (tangentProj x.1.ofLp *ᵥ ambientGrad φ x.1.ofLp) v := rfl
      _ = dotProduct (ambientGrad φ x.1.ofLp) (tangentProj x.1.ofLp *ᵥ v) := by
            rw [dotProduct_tangentProj_mulVec]
      _ = dotProduct (ambientGrad φ x.1.ofLp) v := by
            rw [tangentProj_mulVec_eq_self (isTangentialVec_scalarTangentialGrad hx φ x.1.ofLp)]
      _ = 0 := hgv
  exact hv_pos.ne' hvv

/-- A scalar function differentiable at every point of `𝕊²` has vanishing `surfaceCurl` on `𝕊²` if
and only if its restriction to `𝕊²` is constant. -/
theorem surfaceCurl_eq_zero_on_sphere_iff_eq_const {ψ : (Fin 3 → ℝ) → ℝ}
    (hψ : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, DifferentiableAt ℝ ψ x.1.ofLp) :
    (∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, surfaceCurl ψ x.1.ofLp = 0) ↔
      ∃ c : ℝ, ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ψ x.1.ofLp = c := by
  constructor
  · intro hcurl
    refine ⟨ψ ![1, 0, 0], fun x ↦ ?_⟩
    have hgrad : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        scalarTangentialGrad z.1.ofLp ψ z.1.ofLp = 0 := fun z ↦
      (surfaceCurl_eq_zero_iff_scalarTangentialGrad_eq_zero (isUnitNormal_ofLp_mem_sphere z)
        ψ).mp (hcurl z)
    obtain ⟨u, t, hu, hpu, hγ⟩ := exists_orth_greatCircle_eq (isUnitNormal_ofLp_mem_sphere x)
    rw [← hγ]
    exact apply_eq_along_greatCircle isUnitNormal_e0 hu hpu hψ hgrad t
  · rintro ⟨c, hc⟩ x
    rw [surfaceCurl_eq_zero_iff_scalarTangentialGrad_eq_zero (isUnitNormal_ofLp_mem_sphere x)]
    exact scalarTangentialGrad_eq_zero_of_const_on_sphere hc x (hψ x)

/-- **Stream function uniqueness up to an additive constant on `𝕊²` (iff form)**: two ambient
functions `ψ₁, ψ₂` differentiable at every point of `𝕊²` have the same `surfaceCurl` on `𝕊²` if and
only if their difference `ψ₁ - ψ₂` is constant on `𝕊²`. -/
theorem surfaceCurl_eq_on_sphere_iff_sub_eq_const {ψ₁ ψ₂ : (Fin 3 → ℝ) → ℝ}
    (h₁ : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, DifferentiableAt ℝ ψ₁ x.1.ofLp)
    (h₂ : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, DifferentiableAt ℝ ψ₂ x.1.ofLp) :
    (∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      surfaceCurl ψ₁ x.1.ofLp = surfaceCurl ψ₂ x.1.ofLp) ↔
      ∃ c : ℝ, ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ψ₁ x.1.ofLp - ψ₂ x.1.ofLp = c := by
  have hsub_diff : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      DifferentiableAt ℝ (fun y ↦ ψ₁ y - ψ₂ y) x.1.ofLp := fun x ↦ (h₁ x).sub (h₂ x)
  have hcurl_iff :
      (∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        surfaceCurl ψ₁ x.1.ofLp = surfaceCurl ψ₂ x.1.ofLp) ↔
      (∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        surfaceCurl (fun y ↦ ψ₁ y - ψ₂ y) x.1.ofLp = 0) := by
    refine forall_congr' fun x ↦ ?_
    rw [surfaceCurl_sub (h₁ x) (h₂ x), sub_eq_zero]
  rw [hcurl_iff]
  exact surfaceCurl_eq_zero_on_sphere_iff_eq_const hsub_diff

/-- **Stream function uniqueness up to a constant on `𝕊²`**: if `ψ₁` and `ψ₂` are differentiable at
every point of `𝕊²` and satisfy `surfaceCurl ψ₁ = surfaceCurl ψ₂` on `𝕊²`, then `ψ₁ - ψ₂` is
constant on `𝕊²`. -/
theorem exists_const_sub_eq_of_surfaceCurl_eq_on_sphere {ψ₁ ψ₂ : (Fin 3 → ℝ) → ℝ}
    (h₁ : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, DifferentiableAt ℝ ψ₁ x.1.ofLp)
    (h₂ : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, DifferentiableAt ℝ ψ₂ x.1.ofLp)
    (hcurl : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      surfaceCurl ψ₁ x.1.ofLp = surfaceCurl ψ₂ x.1.ofLp) :
    ∃ c : ℝ, ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ψ₁ x.1.ofLp - ψ₂ x.1.ofLp = c :=
  (surfaceCurl_eq_on_sphere_iff_sub_eq_const h₁ h₂).mp hcurl

end StreamFunctionUniqueness

/-! ### Orthonormal sphere tangent frames and meridional/zonal basis vectors -/

section SphereTangentFrame

/-- `(y, a, b)` is an oriented orthonormal sphere tangent frame at `y` if `y` is a unit normal, `b`
is a unit vector orthogonal to `y`, and `a = y × b`. -/
def IsSphereTangentFrame (y a b : Fin 3 → ℝ) : Prop :=
  IsUnitNormal y ∧ IsUnitNormal b ∧ dotProduct y b = 0 ∧ a = crossProduct y b

theorem isSphereTangentFrame_def (y a b : Fin 3 → ℝ) :
    IsSphereTangentFrame y a b ↔
      IsUnitNormal y ∧ IsUnitNormal b ∧ dotProduct y b = 0 ∧ a = crossProduct y b :=
  Iff.rfl

@[simp, grind =]
theorem isSphereTangentFrame_iff (y a b : Fin 3 → ℝ) :
    IsSphereTangentFrame y a b ↔
      IsUnitNormal y ∧ IsUnitNormal b ∧ dotProduct y b = 0 ∧ a = crossProduct y b :=
  Iff.rfl

/-- In an orthonormal sphere tangent frame `(y, a, b)`, `y` is a unit normal. -/
theorem IsSphereTangentFrame.isUnitNormal_normal {y a b : Fin 3 → ℝ}
    (h : IsSphereTangentFrame y a b) : IsUnitNormal y :=
  h.1

/-- In an orthonormal sphere tangent frame `(y, a, b)`, the second tangent vector `b` has unit
Euclidean length. -/
theorem IsSphereTangentFrame.isUnitNormal_second {y a b : Fin 3 → ℝ}
    (h : IsSphereTangentFrame y a b) : IsUnitNormal b :=
  h.2.1

/-- In an orthonormal sphere tangent frame `(y, a, b)`, `y ⬝ᵥ b = 0`. -/
theorem IsSphereTangentFrame.dotProduct_normal_second {y a b : Fin 3 → ℝ}
    (h : IsSphereTangentFrame y a b) : dotProduct y b = 0 :=
  h.2.2.1

/-- In an orthonormal sphere tangent frame `(y, a, b)`, `b ⬝ᵥ y = 0`. -/
theorem IsSphereTangentFrame.dotProduct_second_normal {y a b : Fin 3 → ℝ}
    (h : IsSphereTangentFrame y a b) : dotProduct b y = 0 := by
  rw [dotProduct_comm, h.dotProduct_normal_second]

/-- In an orthonormal sphere tangent frame `(y, a, b)`, `a = y × b`. -/
theorem IsSphereTangentFrame.first_eq_cross {y a b : Fin 3 → ℝ}
    (h : IsSphereTangentFrame y a b) : a = crossProduct y b :=
  h.2.2.2

/-- In an orthonormal sphere tangent frame `(y, a, b)`, the first tangent vector `a` has unit
Euclidean length. -/
theorem IsSphereTangentFrame.isUnitNormal_first {y a b : Fin 3 → ℝ}
    (h : IsSphereTangentFrame y a b) : IsUnitNormal a := by
  rw [h.first_eq_cross, ← conormal_def]
  exact isUnitNormal_conormal h.isUnitNormal_normal h.isUnitNormal_second h.dotProduct_normal_second

/-- In an orthonormal sphere tangent frame `(y, a, b)`, `y ⬝ᵥ a = 0`. -/
theorem IsSphereTangentFrame.dotProduct_normal_first {y a b : Fin 3 → ℝ}
    (h : IsSphereTangentFrame y a b) : dotProduct y a = 0 := by
  rw [h.first_eq_cross, dot_self_cross]

/-- In an orthonormal sphere tangent frame `(y, a, b)`, `a ⬝ᵥ y = 0`. -/
theorem IsSphereTangentFrame.dotProduct_first_normal {y a b : Fin 3 → ℝ}
    (h : IsSphereTangentFrame y a b) : dotProduct a y = 0 := by
  rw [dotProduct_comm, h.dotProduct_normal_first]

/-- In an orthonormal sphere tangent frame `(y, a, b)`, `a ⬝ᵥ b = 0`. -/
theorem IsSphereTangentFrame.dotProduct_first_second {y a b : Fin 3 → ℝ}
    (h : IsSphereTangentFrame y a b) : dotProduct a b = 0 := by
  rw [h.first_eq_cross, dotProduct_comm, dot_cross_self]

/-- In an orthonormal sphere tangent frame `(y, a, b)`, `b ⬝ᵥ a = 0`. -/
theorem IsSphereTangentFrame.dotProduct_second_first {y a b : Fin 3 → ℝ}
    (h : IsSphereTangentFrame y a b) : dotProduct b a = 0 := by
  rw [dotProduct_comm, h.dotProduct_first_second]

/-- Cross-product relation `b × a = y` in an orthonormal sphere tangent frame `(y, a, b)`. -/
theorem IsSphereTangentFrame.crossProduct_second_first {y a b : Fin 3 → ℝ}
    (h : IsSphereTangentFrame y a b) : crossProduct b a = y := by
  rw [h.first_eq_cross, cross_cross_eq_smul_sub_smul', h.dotProduct_normal_second,
    h.isUnitNormal_second.dotProduct_self, one_smul, zero_smul, sub_zero]

/-- Cross-product relation `a × b = -y` in an orthonormal sphere tangent frame `(y, a, b)`. -/
theorem IsSphereTangentFrame.crossProduct_first_second {y a b : Fin 3 → ℝ}
    (h : IsSphereTangentFrame y a b) : crossProduct a b = -y := by
  rw [← cross_anticomm, h.crossProduct_second_first]

/-- Cross-product relation `a × y = b` in an orthonormal sphere tangent frame `(y, a, b)`. -/
theorem IsSphereTangentFrame.crossProduct_first_normal {y a b : Fin 3 → ℝ}
    (h : IsSphereTangentFrame y a b) : crossProduct a y = b := by
  rw [h.first_eq_cross, cross_cross_eq_smul_sub_smul, h.isUnitNormal_normal.dotProduct_self,
    h.dotProduct_second_normal, one_smul, zero_smul, sub_zero]

/-- Cross-product relation `y × a = -b` in an orthonormal sphere tangent frame `(y, a, b)`. -/
theorem IsSphereTangentFrame.crossProduct_normal_first {y a b : Fin 3 → ℝ}
    (h : IsSphereTangentFrame y a b) : crossProduct y a = -b := by
  rw [← cross_anticomm, h.crossProduct_first_normal]

/-- Cross-product relation `b × y = -a` in an orthonormal sphere tangent frame `(y, a, b)`. -/
theorem IsSphereTangentFrame.crossProduct_second_normal {y a b : Fin 3 → ℝ}
    (h : IsSphereTangentFrame y a b) : crossProduct b y = -a := by
  rw [h.first_eq_cross, ← cross_anticomm]

/-- The `3 × 2` tangent frame matrix `[a  b]` whose columns are `a` and `b`. -/
def tangentBasisMatrix (a b : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ Fin.cases (a i) (fun _ ↦ b i) j

theorem tangentBasisMatrix_def (a b : Fin 3 → ℝ) :
    tangentBasisMatrix a b = Matrix.of fun i j ↦ Fin.cases (a i) (fun _ ↦ b i) j := by
  rfl

@[simp, grind =]
theorem tangentBasisMatrix_apply_zero (a b : Fin 3 → ℝ) (i : Fin 3) :
    tangentBasisMatrix a b i 0 = a i := by
  rfl

@[simp, grind =]
theorem tangentBasisMatrix_apply_one (a b : Fin 3 → ℝ) (i : Fin 3) :
    tangentBasisMatrix a b i 1 = b i := by
  rfl

/-- Right multiplication of `[a  b]` by `v : Fin 2 → ℝ` forms the linear combination
`v 0 • a + v 1 • b`. -/
@[simp, grind =]
theorem tangentBasisMatrix_mulVec (a b : Fin 3 → ℝ) (v : Fin 2 → ℝ) :
    tangentBasisMatrix a b *ᵥ v = v 0 • a + v 1 • b := by
  ext i
  simp [mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

/-- Left action of `[a  b]ᵀ` extracts the tangent coordinates `![a ⬝ᵥ c, b ⬝ᵥ c]`. -/
@[simp, grind =]
theorem transpose_tangentBasisMatrix_mulVec (a b c : Fin 3 → ℝ) :
    (tangentBasisMatrix a b)ᵀ *ᵥ c = ![dotProduct a c, dotProduct b c] := by
  ext j
  fin_cases j <;> simp [mulVec, dotProduct]

/-- For an orthonormal sphere tangent frame `(y, a, b)`, the columns of `tangentBasisMatrix a b`
are orthonormal: `(tangentBasisMatrix a b)ᵀ * tangentBasisMatrix a b = 1`. -/
theorem IsSphereTangentFrame.transpose_tangentBasisMatrix_mul_self {y a b : Fin 3 → ℝ}
    (h : IsSphereTangentFrame y a b) :
    (tangentBasisMatrix a b)ᵀ * tangentBasisMatrix a b = 1 := by
  ext j k
  fin_cases j <;> fin_cases k
  · simpa [Matrix.mul_apply, dotProduct] using h.isUnitNormal_first.dotProduct_self
  · simpa [Matrix.mul_apply, dotProduct] using h.dotProduct_first_second
  · simpa [Matrix.mul_apply, dotProduct] using h.dotProduct_second_first
  · simpa [Matrix.mul_apply, dotProduct] using h.isUnitNormal_second.dotProduct_self

/-- For an orthonormal sphere tangent frame `(y, a, b)`,
`tangentBasisMatrix a b * (tangentBasisMatrix a b)ᵀ = tangentProj y`. -/
theorem IsSphereTangentFrame.tangentBasisMatrix_mul_transpose_self {y a b : Fin 3 → ℝ}
    (h : IsSphereTangentFrame y a b) :
    tangentBasisMatrix a b * (tangentBasisMatrix a b)ᵀ = tangentProj y := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
  simp only [toLin'_apply, ← mulVec_mulVec, transpose_tangentBasisMatrix_mulVec,
    tangentBasisMatrix_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, tangentProj_mulVec]
  have htriad := orthonormal_triad_expansion h.isUnitNormal_normal h.isUnitNormal_second
    h.dotProduct_normal_second v
  rw [conormal_def, ← h.first_eq_cross, dotProduct_comm v b, dotProduct_comm v a,
    dotProduct_comm v y] at htriad
  ext i
  have hi := congrFun htriad i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  linarith

/-- **Two-degree-of-freedom characterization of tangent vectors**: in an orthonormal sphere tangent
frame `(y, a, b)`, a vector `c : Fin 3 → ℝ` is orthogonal to `y` if and only if
`(a ⬝ᵥ c) • a + (b ⬝ᵥ c) • b = c`. -/
theorem IsSphereTangentFrame.dotProduct_eq_zero_iff_expansion {y a b : Fin 3 → ℝ}
    (h : IsSphereTangentFrame y a b) (c : Fin 3 → ℝ) :
    dotProduct y c = 0 ↔ (dotProduct a c) • a + (dotProduct b c) • b = c := by
  have hexp : tangentProj y *ᵥ c = (dotProduct a c) • a + (dotProduct b c) • b := by
    rw [← h.tangentBasisMatrix_mul_transpose_self, ← mulVec_mulVec,
      transpose_tangentBasisMatrix_mulVec, tangentBasisMatrix_mulVec]
    rfl
  rw [← isTangentialVec_def, isTangentialVec_iff_tangentProj_mulVec_eq_self h.isUnitNormal_normal,
    hexp]

/-- **Uniqueness of tangent frame coordinates**: if `α • a + β • b = c` for an orthonormal sphere
tangent frame `(y, a, b)`, then `α = a ⬝ᵥ c` and `β = b ⬝ᵥ c`. -/
theorem IsSphereTangentFrame.coeff_eq_dotProduct {y a b c : Fin 3 → ℝ} {α β : ℝ}
    (h : IsSphereTangentFrame y a b) (hc : α • a + β • b = c) :
    α = dotProduct a c ∧ β = dotProduct b c := by
  constructor
  · have ha := congrArg (dotProduct a) hc
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, h.isUnitNormal_first.dotProduct_self,
      h.dotProduct_first_second, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero] at ha
    exact ha
  · have hb := congrArg (dotProduct b) hc
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, h.dotProduct_second_first,
      h.isUnitNormal_second.dotProduct_self, smul_eq_mul, smul_eq_mul, mul_zero, mul_one,
      zero_add] at hb
    exact hb

/-- The standard Cartesian meridional tangent vector `a(y)` on `𝕊²`, defined by
`(1 / √(1 - y₂²)) • ![-y₂ * y₀, -y₂ * y₁, 1 - y₂²]` away from the poles `y₀ = 0 ∧ y₁ = 0` and by
`y × ![0, 1, 0]` at the poles. -/
noncomputable def meridionalVec (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if y 0 = 0 ∧ y 1 = 0 then
    crossProduct y ![0, 1, 0]
  else
    (1 / Real.sqrt (1 - y 2 ^ 2)) • ![-y 2 * y 0, -y 2 * y 1, 1 - y 2 ^ 2]

/-- The standard Cartesian zonal tangent vector `b(y)` on `𝕊²`, defined by
`(1 / √(1 - y₂²)) • ![-y₁, y₀, 0]` away from the poles `y₀ = 0 ∧ y₁ = 0` and by `![0, 1, 0]` at
the poles. -/
noncomputable def zonalVec (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if y 0 = 0 ∧ y 1 = 0 then
    ![0, 1, 0]
  else
    (1 / Real.sqrt (1 - y 2 ^ 2)) • ![-y 1, y 0, 0]

theorem meridionalVec_def (y : Fin 3 → ℝ) :
    meridionalVec y =
      if y 0 = 0 ∧ y 1 = 0 then
        crossProduct y ![0, 1, 0]
      else
        (1 / Real.sqrt (1 - y 2 ^ 2)) • ![-y 2 * y 0, -y 2 * y 1, 1 - y 2 ^ 2] := by
  rfl

theorem zonalVec_def (y : Fin 3 → ℝ) :
    zonalVec y =
      if y 0 = 0 ∧ y 1 = 0 then
        ![0, 1, 0]
      else
        (1 / Real.sqrt (1 - y 2 ^ 2)) • ![-y 1, y 0, 0] := by
  rfl

@[simp, grind =]
theorem meridionalVec_of_pole {y : Fin 3 → ℝ} (h0 : y 0 = 0) (h1 : y 1 = 0) :
    meridionalVec y = crossProduct y ![0, 1, 0] := by
  simp only [meridionalVec_def, h0, h1, and_self, ↓reduceIte]

@[simp, grind =]
theorem zonalVec_of_pole {y : Fin 3 → ℝ} (h0 : y 0 = 0) (h1 : y 1 = 0) :
    zonalVec y = ![0, 1, 0] := by
  simp only [zonalVec_def, h0, h1, and_self, ↓reduceIte]

/-- For a unit normal `y`, `y 2 ^ 2 < 1` holds if and only if `y` is not on the polar axis
`y 0 = 0 ∧ y 1 = 0`. -/
theorem sq_apply_two_lt_one_iff {y : Fin 3 → ℝ} (hy : IsUnitNormal y) :
    y 2 ^ 2 < 1 ↔ ¬ (y 0 = 0 ∧ y 1 = 0) := by
  have hsum : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
    have h := hy.dotProduct_self
    simp only [dotProduct, Fin.sum_univ_three] at h
    linarith [sq (y 0), sq (y 1), sq (y 2)]
  constructor
  · rintro hz ⟨h0, h1⟩
    rw [h0, h1] at hsum
    linarith
  · intro hnp
    by_contra hge
    push Not at hge
    have h0 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    have h1 : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    exact hnp ⟨h0, h1⟩

/-- Non-polar Cartesian formula for `meridionalVec y` when `IsUnitNormal y` and `y 2 ^ 2 < 1`. -/
theorem meridionalVec_of_sq_lt_one {y : Fin 3 → ℝ} (hy : IsUnitNormal y) (hz : y 2 ^ 2 < 1) :
    meridionalVec y =
      (1 / Real.sqrt (1 - y 2 ^ 2)) • ![-y 2 * y 0, -y 2 * y 1, 1 - y 2 ^ 2] := by
  have hnp : ¬ (y 0 = 0 ∧ y 1 = 0) := (sq_apply_two_lt_one_iff hy).mp hz
  simp only [meridionalVec_def, hnp, ↓reduceIte]

/-- Non-polar Cartesian formula for `zonalVec y` when `IsUnitNormal y` and `y 2 ^ 2 < 1`. -/
theorem zonalVec_of_sq_lt_one {y : Fin 3 → ℝ} (hy : IsUnitNormal y) (hz : y 2 ^ 2 < 1) :
    zonalVec y = (1 / Real.sqrt (1 - y 2 ^ 2)) • ![-y 1, y 0, 0] := by
  have hnp : ¬ (y 0 = 0 ∧ y 1 = 0) := (sq_apply_two_lt_one_iff hy).mp hz
  simp only [zonalVec_def, hnp, ↓reduceIte]

private lemma vec3_zero (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl
private lemma vec3_one (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl
private lemma vec3_two (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

/-- **Global orthonormal sphere tangent frame**: for every `y : Fin 3 → ℝ` satisfying
`IsUnitNormal y` (including the north and south poles), `(y, meridionalVec y, zonalVec y)` is an
orthonormal sphere tangent frame. -/
theorem isSphereTangentFrame_meridional_zonal {y : Fin 3 → ℝ} (hy : IsUnitNormal y) :
    IsSphereTangentFrame y (meridionalVec y) (zonalVec y) := by
  by_cases hpole : y 0 = 0 ∧ y 1 = 0
  · rw [meridionalVec_of_pole hpole.1 hpole.2, zonalVec_of_pole hpole.1 hpole.2]
    refine ⟨hy, ?_, ?_, rfl⟩
    · rw [isUnitNormal_def]; simp [dotProduct, Fin.sum_univ_three]
    · simp [dotProduct, Fin.sum_univ_three, hpole.2]
  · have hz : y 2 ^ 2 < 1 := (sq_apply_two_lt_one_iff hy).mpr hpole
    rw [meridionalVec_of_sq_lt_one hy hz, zonalVec_of_sq_lt_one hy hz]
    have hsum : y 0 ^ 2 + y 1 ^ 2 = 1 - y 2 ^ 2 := by
      have h := hy.dotProduct_self
      simp only [dotProduct, Fin.sum_univ_three] at h
      linarith [sq (y 0), sq (y 1), sq (y 2)]
    have hpos : 0 < 1 - y 2 ^ 2 := sub_pos.mpr hz
    let s : ℝ := Real.sqrt (1 - y 2 ^ 2)
    have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hs_sq : s * s = 1 - y 2 ^ 2 := Real.mul_self_sqrt hpos.le
    refine ⟨hy, ?_, ?_, ?_⟩
    · rw [isUnitNormal_def]
      change dotProduct ((1 / s) • ![-y 1, y 0, 0]) ((1 / s) • ![-y 1, y 0, 0]) = 1
      simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
        vec3_zero, vec3_one, vec3_two]
      calc 1 / s * -y 1 * (1 / s * -y 1) + 1 / s * y 0 * (1 / s * y 0) +
            1 / s * 0 * (1 / s * 0)
          = (1 / s) * (1 / s) * (y 0 ^ 2 + y 1 ^ 2) := by ring
        _ = (1 / s) * (1 / s) * (s * s) := by rw [hsum, hs_sq]
        _ = 1 := by field_simp [hs_ne]
    · simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
        vec3_zero, vec3_one, vec3_two]
      ring
    · rw [map_smul]
      congr 1
      ext i
      fin_cases i
      · simp [cross_apply]
      · simp [cross_apply]
      · simp only [Fin.reduceFinMk, cross_apply, vec3_zero, vec3_one, vec3_two]
        linarith [sq (y 0), sq (y 1)]

/-- Specialization of `isSphereTangentFrame_meridional_zonal` to points of
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
theorem isSphereTangentFrame_meridional_zonal_sphere
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsSphereTangentFrame y.1.ofLp (meridionalVec y.1.ofLp) (zonalVec y.1.ofLp) :=
  isSphereTangentFrame_meridional_zonal (isUnitNormal_ofLp_mem_sphere y)

end SphereTangentFrame

end TangentialCalculus

/-! ### Concrete target stream function and divergence-free benchmark field -/

namespace RadialBasis

/-- The concrete smooth target stream function `ψ : (Fin 3 → ℝ) → ℝ` from the numerical benchmark
(combining a linear zonal stream `-3 z` with four localized Gaussian stream perturbations). -/
noncomputable def targetStreamFunction (x : Fin 3 → ℝ) : ℝ :=
  -3 * x 2 +
    2 * Real.exp (-(3 / 2 : ℝ) * ((x 0 - 9 / 10) ^ 2 + (x 1 + 1 / 10) ^ 2) -
      8 * (x 2 - 1 / 5) ^ 2) +
    3 * Real.exp (-2 * ((x 0 + 7 / 10) ^ 2 + (x 1 - 1 / 5) ^ 2) -
      8 * (x 2 - 1 / 4) ^ 2) -
    (5 / 2 : ℝ) * Real.exp (-(11 / 10 : ℝ) * ((x 0 + 1 / 5) ^ 2 + (x 1 - 4 / 5) ^ 2) -
      8 * (x 2 + 19 / 100) ^ 2) -
    2 * Real.exp (-(11 / 5 : ℝ) * ((x 0 + 1 / 5) ^ 2 + (x 1 + 1) ^ 2) -
      8 * (x 2 + (21 / 100 : ℝ) ^ 2))

theorem targetStreamFunction_def (x : Fin 3 → ℝ) :
    targetStreamFunction x =
      -3 * x 2 +
        2 * Real.exp (-(3 / 2 : ℝ) * ((x 0 - 9 / 10) ^ 2 + (x 1 + 1 / 10) ^ 2) -
          8 * (x 2 - 1 / 5) ^ 2) +
        3 * Real.exp (-2 * ((x 0 + 7 / 10) ^ 2 + (x 1 - 1 / 5) ^ 2) -
          8 * (x 2 - 1 / 4) ^ 2) -
        (5 / 2 : ℝ) * Real.exp (-(11 / 10 : ℝ) * ((x 0 + 1 / 5) ^ 2 + (x 1 - 4 / 5) ^ 2) -
          8 * (x 2 + 19 / 100) ^ 2) -
        2 * Real.exp (-(11 / 5 : ℝ) * ((x 0 + 1 / 5) ^ 2 + (x 1 + 1) ^ 2) -
          8 * (x 2 + (21 / 100 : ℝ) ^ 2)) := by
  rfl

/-- The concrete target surface divergence-free velocity field
`u(x) = surfaceCurl targetStreamFunction x`. -/
noncomputable def targetDivFreeField (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  TangentialCalculus.surfaceCurl targetStreamFunction x

theorem targetDivFreeField_def (x : Fin 3 → ℝ) :
    targetDivFreeField x = TangentialCalculus.surfaceCurl targetStreamFunction x := by
  rfl

@[simp, grind =]
theorem dotProduct_self_targetDivFreeField (x : Fin 3 → ℝ) :
    dotProduct x (targetDivFreeField x) = 0 :=
  TangentialCalculus.dotProduct_self_surfaceCurl targetStreamFunction x

/-- `targetDivFreeField` is tangent to the Euclidean unit sphere at every `x ∈ 𝕊²`. -/
theorem dotProduct_ofLp_targetDivFreeField (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    dotProduct x.1.ofLp (targetDivFreeField x.1.ofLp) = 0 :=
  dotProduct_self_targetDivFreeField x.1.ofLp

/-- `targetStreamFunction` is smooth (`C^∞`) on `ℝ³`. -/
theorem contDiff_targetStreamFunction : ContDiff ℝ (⊤ : ℕ∞) targetStreamFunction := by
  have hx0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 3 → ℝ ↦ x 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff
  have hx1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 3 → ℝ ↦ x 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).contDiff
  have hx2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 3 → ℝ ↦ x 2) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).contDiff
  have he1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 3 → ℝ ↦
      2 * Real.exp (-(3 / 2 : ℝ) * ((x 0 - 9 / 10) ^ 2 + (x 1 + 1 / 10) ^ 2) -
        8 * (x 2 - 1 / 5) ^ 2)) :=
    contDiff_const.mul <| Real.contDiff_exp.comp <|
      (contDiff_const.mul (((hx0.sub contDiff_const).pow 2).add
        ((hx1.add contDiff_const).pow 2))).sub
        (contDiff_const.mul ((hx2.sub contDiff_const).pow 2))
  have he2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 3 → ℝ ↦
      3 * Real.exp (-2 * ((x 0 + 7 / 10) ^ 2 + (x 1 - 1 / 5) ^ 2) -
        8 * (x 2 - 1 / 4) ^ 2)) :=
    contDiff_const.mul <| Real.contDiff_exp.comp <|
      (contDiff_const.mul (((hx0.add contDiff_const).pow 2).add
        ((hx1.sub contDiff_const).pow 2))).sub
        (contDiff_const.mul ((hx2.sub contDiff_const).pow 2))
  have he3 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 3 → ℝ ↦
      (5 / 2 : ℝ) * Real.exp (-(11 / 10 : ℝ) * ((x 0 + 1 / 5) ^ 2 + (x 1 - 4 / 5) ^ 2) -
        8 * (x 2 + 19 / 100) ^ 2)) :=
    contDiff_const.mul <| Real.contDiff_exp.comp <|
      (contDiff_const.mul (((hx0.add contDiff_const).pow 2).add
        ((hx1.sub contDiff_const).pow 2))).sub
        (contDiff_const.mul ((hx2.add contDiff_const).pow 2))
  have he4 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 3 → ℝ ↦
      2 * Real.exp (-(11 / 5 : ℝ) * ((x 0 + 1 / 5) ^ 2 + (x 1 + 1) ^ 2) -
        8 * (x 2 + (21 / 100 : ℝ) ^ 2))) :=
    contDiff_const.mul <| Real.contDiff_exp.comp <|
      (contDiff_const.mul (((hx0.add contDiff_const).pow 2).add
        ((hx1.add contDiff_const).pow 2))).sub
        (contDiff_const.mul (hx2.add contDiff_const))
  exact ((((contDiff_const.mul hx2).add he1).add he2).sub he3).sub he4

/-- `targetDivFreeField` is smooth (`C^∞`) on `ℝ³`. -/
theorem contDiff_targetDivFreeField : ContDiff ℝ (⊤ : ℕ∞) targetDivFreeField :=
  TangentialCalculus.contDiff_top_surfaceCurl contDiff_targetStreamFunction

/-- `targetDivFreeField` has identically zero surface divergence at every point of
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
@[simp, grind =]
theorem vecSurfaceDiv_targetDivFreeField_sphere
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    TangentialCalculus.vecSurfaceDiv x.1.ofLp targetDivFreeField x.1.ofLp = 0 :=
  TangentialCalculus.vecSurfaceDiv_surfaceCurl_sphere_of_contDiff_top
    contDiff_targetStreamFunction x

private lemma rvec3_zero (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl
private lemma rvec3_one (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl
private lemma rvec3_two (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

private lemma targetStreamFunction_poles_ne :
    targetStreamFunction ![0, 0, 1] ≠ targetStreamFunction ![0, 0, -1] := by
  have hnorth : -(15 / 2 : ℝ) < targetStreamFunction ![0, 0, 1] := by
    rw [targetStreamFunction_def]
    simp only [rvec3_zero, rvec3_one, rvec3_two]
    have hp1 : 0 < Real.exp (-(3 / 2 : ℝ) * ((0 - 9 / 10) ^ 2 + (0 + 1 / 10) ^ 2) -
        8 * (1 - 1 / 5) ^ 2) := Real.exp_pos _
    have hp2 : 0 < Real.exp (-2 * ((0 + 7 / 10) ^ 2 + (0 - 1 / 5) ^ 2) -
        8 * (1 - 1 / 4) ^ 2) := Real.exp_pos _
    have hu3 : Real.exp (-(11 / 10 : ℝ) * ((0 + 1 / 5) ^ 2 + (0 - 4 / 5) ^ 2) -
        8 * (1 + 19 / 100) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by norm_num)
    have hu4 : Real.exp (-(11 / 5 : ℝ) * ((0 + 1 / 5) ^ 2 + (0 + 1) ^ 2) -
        8 * (1 + (21 / 100 : ℝ) ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have hsouth : targetStreamFunction ![0, 0, -1] < -10 := by
    rw [targetStreamFunction_def]
    simp only [rvec3_zero, rvec3_one, rvec3_two]
    have hu1 : Real.exp (-(3 / 2 : ℝ) * ((0 - 9 / 10) ^ 2 + (0 + 1 / 10) ^ 2) -
        8 * (-1 - 1 / 5) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by norm_num)
    have hu2 : Real.exp (-2 * ((0 + 7 / 10) ^ 2 + (0 - 1 / 5) ^ 2) -
        8 * (-1 - 1 / 4) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by norm_num)
    have hp3 : 0 < Real.exp (-(11 / 10 : ℝ) * ((0 + 1 / 5) ^ 2 + (0 - 4 / 5) ^ 2) -
        8 * (-1 + 19 / 100) ^ 2) := Real.exp_pos _
    let a : ℝ := -(11 / 5 : ℝ) * ((0 + 1 / 5) ^ 2 + (0 + 1) ^ 2) -
      8 * (-1 + (21 / 100 : ℝ) ^ 2)
    have ha_ge : 5 ≤ a := by norm_num [a]
    have hexp_half : (7 / 2 : ℝ) ≤ Real.exp (a / 2) := by
      have h1 := Real.add_one_le_exp (a / 2)
      linarith
    have hexp_a : (49 / 4 : ℝ) ≤ Real.exp a := by
      have hmul : (7 / 2 : ℝ) * (7 / 2) ≤ Real.exp (a / 2) * Real.exp (a / 2) :=
        mul_self_le_mul_self (by norm_num) hexp_half
      rw [← Real.exp_add, add_halves] at hmul
      linarith
    linarith
  linarith

/-- Nontriviality of `targetDivFreeField` on `𝕊²`: there exists a point on the Euclidean unit
sphere at which `targetDivFreeField` is nonzero. -/
theorem exists_targetDivFreeField_sphere_ne_zero :
    ∃ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, targetDivFreeField x.1.ofLp ≠ 0 := by
  by_contra hall
  push Not at hall
  have hdiff : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      DifferentiableAt ℝ targetStreamFunction x.1.ofLp := fun x ↦
    (contDiff_targetStreamFunction.differentiable (by simp)).differentiableAt
  obtain ⟨c, hc⟩ :=
    (TangentialCalculus.surfaceCurl_eq_zero_on_sphere_iff_eq_const hdiff).mp hall
  let pN : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨WithLp.toLp 2 ![0, 0, 1],
      (TangentialCalculus.mem_sphere_toLp_iff_isUnitNormal _).mpr
        (by rw [TangentialCalculus.isUnitNormal_def]; simp [dotProduct, Fin.sum_univ_three])⟩
  let pS : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨WithLp.toLp 2 ![0, 0, -1],
      (TangentialCalculus.mem_sphere_toLp_iff_isUnitNormal _).mpr
        (by rw [TangentialCalculus.isUnitNormal_def]; simp [dotProduct, Fin.sum_univ_three])⟩
  have hN : targetStreamFunction ![0, 0, 1] = c := hc pN
  have hS : targetStreamFunction ![0, 0, -1] = c := hc pS
  exact targetStreamFunction_poles_ne (hN.trans hS.symm)

/-- The `T42` truncation degree `μ₀ = 42` corresponds to `42 * (42 + 2) / 2 = 924` scattered
interpolation nodes on `𝕊²`. -/
theorem t42_node_count : 42 * (42 + 2) / 2 = 924 := by
  decide

end RadialBasis

end Papers.arxiv_2001_04557
