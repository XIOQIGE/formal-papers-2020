module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dibakar Dey, Pradip Majhi, "Almost Kenmotsu
   metric as quasi Yamabe soliton", arXiv:2005.01552v1, https://arxiv.org/abs/2005.01552v1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_01552.AlmostKenmotsu
public import TauCeti.Geometry.Manifold.Riemannian.Coercive
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# 5-Dimensional `(k, μ)'`-Almost Kenmotsu Example: Metric, Frame, and Connection

This module constructs the explicit `5`-dimensional `(k, μ)'`-almost Kenmotsu manifold `M₅` with
`k = -2` and `μ = -2` studied in Section 4 of Dibakar Dey and Pradip Majhi, *Almost Kenmotsu
metric as quasi Yamabe soliton* (`arXiv:2005.01552`), computes the Lie brackets and Levi-Civita
connection on the global orthonormal frame, and proves `IsAlmostKenmotsu S₅`. Curvature, scalar
curvature, Lie derivatives, and the Section 4 quasi-Yamabe soliton disproof and witnesses live in
`Papers.arxiv_2005_01552.Example5DCurvature`.

## Source correspondence

- `main.tex` (`arXiv:2005.01552`, Section 4):
  - Metric and manifold: `E₅`, `g₅Fun`, `exampleMetric5D`, `g₅`, `M₅`, `exampleManifold5D`.
  - Orthonormal frame and Lie brackets: `frame5D`, `frameBasis5D`, `orthonormal_frame5D`,
    `mlieBracket_frame5D`.
  - Almost contact metric and almost Kenmotsu structure: `exampleStructure5D`, `S₅`,
    `leviCivitaConnection_frame5D`, `covDerivPhi_frame5D`, `isAlmostKenmotsu_S₅`.
-/

public section

open Bundle CovariantDerivative FiberBundle TauCeti TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_2005_01552

/-! ### 1. Five-dimensional metric `g₅` and manifold `M₅` -/

/-- The 5-dimensional Euclidean model space `ℝ⁵`. -/
abbrev E₅ : Type := EuclideanSpace ℝ (Fin 5)

private def coordProj (i : Fin 5) : E₅ →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private def diagForm (i : Fin 5) : E₅ →L[ℝ] E₅ →L[ℝ] ℝ :=
  (coordProj i).smulRight (coordProj i)

@[simp]
private theorem diagForm_apply (i : Fin 5) (u v : E₅) : diagForm i u v = u i * v i := by
  simp [diagForm, coordProj]

/-- Pointwise bilinear form `dx₀² + e^{4 x₀} (dx₁² + dx₂²) + dx₃² + dx₄²` on `ℝ⁵`. -/
def g₅Fun (x : E₅) : E₅ →L[ℝ] E₅ →L[ℝ] ℝ :=
  diagForm 0 + (Real.exp (4 * x 0) • coordProj 1).smulRight (coordProj 1) +
    (Real.exp (4 * x 0) • coordProj 2).smulRight (coordProj 2) + diagForm 3 + diagForm 4

/-- Explicit coordinate formula for `g₅Fun`. -/
@[simp]
theorem g₅Fun_apply (x u v : E₅) :
    g₅Fun x u v =
      u 0 * v 0 + Real.exp (4 * x 0) * (u 1 * v 1 + u 2 * v 2) + u 3 * v 3 + u 4 * v 4 := by
  simp only [g₅Fun, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    diagForm_apply, coordProj, PiLp.proj_apply, smul_eq_mul]
  ring

private theorem contDiff_g₅Fun : ContDiff ℝ ∞ g₅Fun := by
  have hexp : ContDiff ℝ ∞ (fun x : E₅ ↦ Real.exp (4 * x 0)) :=
    Real.contDiff_exp.comp (contDiff_const.mul (coordProj 0).contDiff)
  have h1 :
      ContDiff ℝ ∞ (fun x : E₅ ↦ (Real.exp (4 * x 0) • coordProj 1).smulRight (coordProj 1)) :=
    (hexp.smul_const (coordProj 1)).smulRight contDiff_const
  have h2 :
      ContDiff ℝ ∞ (fun x : E₅ ↦ (Real.exp (4 * x 0) • coordProj 2).smulRight (coordProj 2)) :=
    (hexp.smul_const (coordProj 2)).smulRight contDiff_const
  unfold g₅Fun
  exact (((contDiff_const.add h1).add h2).add contDiff_const).add contDiff_const

private theorem g₅Fun_symm (x u v : E₅) : g₅Fun x u v = g₅Fun x v u := by
  rw [g₅Fun_apply, g₅Fun_apply]
  ring

private theorem isCoercive_g₅Fun (x : E₅) : IsCoercive (g₅Fun x) := by
  refine ⟨min 1 (Real.exp (4 * x 0)), lt_min one_pos (Real.exp_pos _), fun v ↦ ?_⟩
  have h1 : min 1 (Real.exp (4 * x 0)) ≤ 1 := min_le_left _ _
  have h2 : min 1 (Real.exp (4 * x 0)) ≤ Real.exp (4 * x 0) := min_le_right _ _
  have hnorm : ‖v‖ * ‖v‖ = v 0 * v 0 + (v 1 * v 1 + v 2 * v 2) + v 3 * v 3 + v 4 * v 4 := by
    have hsq := PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin 5 ↦ ℝ) v
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_five] at hsq
    linarith [show ‖v‖ * ‖v‖ = ‖v‖ ^ 2 by ring]
  rw [g₅Fun_apply, mul_assoc, hnorm]
  nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2),
    mul_self_nonneg (v 3), mul_self_nonneg (v 4)]

/-- Smooth Riemannian metric `dx₀² + e^{4 x₀} (dx₁² + dx₂²) + dx₃² + dx₄²` on `ℝ⁵`. -/
def exampleMetric5D :
    ContMDiffRiemannianMetric 𝓘(ℝ, E₅) ∞ E₅ (fun x : E₅ ↦ TangentSpace 𝓘(ℝ, E₅) x) :=
  TauCeti.coerciveRiemannianMetric g₅Fun contDiff_g₅Fun g₅Fun_symm isCoercive_g₅Fun

/-- Alias for `exampleMetric5D`. -/
abbrev g₅ : ContMDiffRiemannianMetric 𝓘(ℝ, E₅) ∞ E₅ (fun x : E₅ ↦ TangentSpace 𝓘(ℝ, E₅) x) :=
  exampleMetric5D

/-- Explicit inner-product formula for `exampleMetric5D`. -/
@[simp]
theorem exampleMetric5D_inner (x : E₅) (u v : TangentSpace 𝓘(ℝ, E₅) x) :
    exampleMetric5D.inner x u v =
      g₅Fun x (tangentSpaceCastModel 𝓘(ℝ, E₅) x u) (tangentSpaceCastModel 𝓘(ℝ, E₅) x v) :=
  TauCeti.coerciveRiemannianMetric_inner g₅Fun contDiff_g₅Fun g₅Fun_symm isCoercive_g₅Fun x u v

/-- The 5-dimensional manifold `(ℝ⁵, g₅)` realized via `TauCeti.WithMetric`. -/
abbrev M₅ : Type := TauCeti.WithMetric exampleMetric5D

/-- Alias for `M₅`. -/
abbrev exampleManifold5D : Type := M₅

/-- The `5`-dimensional warped-product manifold `M₅` is Hausdorff (`T2Space`). -/
scoped instance instT2SpaceM₅ : T2Space M₅ :=
  (TauCeti.WithMetric.homeomorph exampleMetric5D).isEmbedding.t2Space

/-- Inner-product evaluation on `M₅` in terms of `g₅Fun`. -/
theorem inner_M₅ (x : M₅) (u v : TangentSpace 𝓘(ℝ, E₅) x) :
    inner ℝ u v =
      g₅Fun x.ofWithMetric
        (tangentSpaceCastModel 𝓘(ℝ, E₅) x u) (tangentSpaceCastModel 𝓘(ℝ, E₅) x v) := by
  rw [WithMetric.inner_def, exampleMetric5D_inner, WithMetric.mfderiv_ofWithMetric_apply,
    WithMetric.mfderiv_ofWithMetric_apply]
  rfl

/-! ### 2. Global orthonormal frame, Lie brackets, and almost contact structure `S₅` -/

private def frame5DVec (i : Fin 5) (y : E₅) : E₅ :=
  match i with
  | 0 => EuclideanSpace.single 0 1
  | 1 => Real.exp (-2 * y 0) • EuclideanSpace.single 1 1
  | 2 => Real.exp (-2 * y 0) • EuclideanSpace.single 2 1
  | 3 => EuclideanSpace.single 3 1
  | 4 => EuclideanSpace.single 4 1

private def frame5DModel (i : Fin 5) (y : E₅) : TangentSpace 𝓘(ℝ, E₅) y :=
  (tangentSpaceCastModel 𝓘(ℝ, E₅) y).symm (frame5DVec i y)

private theorem contDiff_frame5DVec (i : Fin 5) : ContDiff ℝ ∞ (frame5DVec i) := by
  have hexp : ContDiff ℝ ∞ (fun y : E₅ ↦ Real.exp (-2 * y 0)) :=
    Real.contDiff_exp.comp (contDiff_const.mul (coordProj 0).contDiff)
  fin_cases i
  · exact contDiff_const
  · exact hexp.smul contDiff_const
  · exact hexp.smul contDiff_const
  · exact contDiff_const
  · exact contDiff_const

private theorem contMDiff_frame5DModel (i : Fin 5) :
    ContMDiff 𝓘(ℝ, E₅) 𝓘(ℝ, E₅).tangent ∞ (T% (frame5DModel i)) :=
  (contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := frame5DVec i)).2 (contDiff_frame5DVec i)

/-- Global orthonormal frame `{ξ, e₂, e₃, e₄, e₅}` on `M₅`, indexed by `Fin 5`:
`0 ↦ ξ`, `1 ↦ e₂`, `2 ↦ e₃`, `3 ↦ e₄`, `4 ↦ e₅`. -/
def frame5D (i : Fin 5) (x : M₅) : TangentSpace 𝓘(ℝ, E₅) x :=
  (tangentSpaceCastModel 𝓘(ℝ, E₅) x).symm (frame5DVec i x.ofWithMetric)

/-- Evaluating `tangentSpaceCastModel` on `frame5D`. -/
@[simp]
theorem tangentSpaceCastModel_frame5D (i : Fin 5) (x : M₅) :
    tangentSpaceCastModel 𝓘(ℝ, E₅) x (frame5D i x) =
      match i with
      | 0 => EuclideanSpace.single 0 1
      | 1 => Real.exp (-2 * x.ofWithMetric 0) • EuclideanSpace.single 1 1
      | 2 => Real.exp (-2 * x.ofWithMetric 0) • EuclideanSpace.single 2 1
      | 3 => EuclideanSpace.single 3 1
      | 4 => EuclideanSpace.single 4 1 := by
  rw [frame5D, ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- Unfolding lemma for `frame5D` via `tangentSpaceCastModel`. -/
theorem frame5D_def (i : Fin 5) (x : M₅) :
    frame5D i x = (tangentSpaceCastModel 𝓘(ℝ, E₅) x).symm
      (match i with
      | 0 => EuclideanSpace.single 0 1
      | 1 => Real.exp (-2 * x.ofWithMetric 0) • EuclideanSpace.single 1 1
      | 2 => Real.exp (-2 * x.ofWithMetric 0) • EuclideanSpace.single 2 1
      | 3 => EuclideanSpace.single 3 1
      | 4 => EuclideanSpace.single 4 1) := by
  rfl

private theorem isInvertible_mfderiv_ofWithMetric (x : M₅) :
    (mfderiv 𝓘(ℝ, E₅) 𝓘(ℝ, E₅) WithMetric.ofWithMetric x).IsInvertible := by
  rw [WithMetric.mfderiv_ofWithMetric]
  exact ⟨ContinuousLinearEquiv.refl ℝ (TangentSpace 𝓘(ℝ, E₅) x), rfl⟩

private theorem frame5D_eq_mpullback (i : Fin 5) :
    frame5D i =
      VectorField.mpullback 𝓘(ℝ, E₅) 𝓘(ℝ, E₅) WithMetric.ofWithMetric (frame5DModel i) := by
  funext x
  rw [VectorField.mpullback_apply]
  exact ((isInvertible_mfderiv_ofWithMetric x).inverse_apply_eq.mpr
    (WithMetric.mfderiv_ofWithMetric_apply x (frame5D i x)).symm).symm

/-- Smoothness of each frame field `frame5D i`. -/
theorem contMDiff_frame5D (i : Fin 5) :
    ContMDiff 𝓘(ℝ, E₅) 𝓘(ℝ, E₅).tangent ∞ (T% (frame5D i)) := by
  rw [frame5D_eq_mpullback i]
  exact ContMDiff.mpullback_vectorField (n := ∞) (contMDiff_frame5DModel i)
    WithMetric.contMDiff_ofWithMetric isInvertible_mfderiv_ofWithMetric (by simp)

/-- Orthonormality pairings of `frame5D`: `⟪frame5D i x, frame5D j x⟫ = if i = j then 1 else 0`. -/
@[simp]
theorem inner_frame5D (i j : Fin 5) (x : M₅) :
    inner ℝ (frame5D i x) (frame5D j x) = if i = j then 1 else 0 := by
  rw [inner_M₅, g₅Fun_apply, tangentSpaceCastModel_frame5D, tangentSpaceCastModel_frame5D]
  have hexp : Real.exp (4 * x.ofWithMetric 0) *
      (Real.exp (-(2 * x.ofWithMetric 0)) * Real.exp (-(2 * x.ofWithMetric 0))) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  fin_cases i <;> fin_cases j <;> simp [hexp]

/-- The frame `frame5D` is orthonormal at every point of `M₅`. -/
theorem orthonormal_frame5D (x : M₅) : Orthonormal ℝ (fun i ↦ frame5D i x) :=
  orthonormal_iff_ite.2 fun i j ↦ inner_frame5D i j x

/-- Orthonormal basis of `T_x M₅` formed by `frame5D`. -/
def frameBasis5D (x : M₅) : OrthonormalBasis (Fin 5) ℝ (TangentSpace 𝓘(ℝ, E₅) x) :=
  let horth := orthonormal_frame5D x
  let hfin : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E₅) x) = 5 := by
    change Module.finrank ℝ E₅ = 5
    simp [E₅]
  let bas := basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent (by simp [hfin])
  have hbas : (bas : Fin 5 → TangentSpace 𝓘(ℝ, E₅) x) = fun i ↦ frame5D i x := by
    ext i; simp [bas]
  bas.toOrthonormalBasis (hbas.symm ▸ horth)

@[simp]
theorem frameBasis5D_apply (x : M₅) (i : Fin 5) : frameBasis5D x i = frame5D i x := by
  simp [frameBasis5D]

private theorem frameBasis5D_ext {x : M₅} {u v : TangentSpace 𝓘(ℝ, E₅) x}
    (h : ∀ i : Fin 5, inner ℝ u (frame5D i x) = inner ℝ v (frame5D i x)) : u = v := by
  have hu := (frameBasis5D x).sum_repr' u
  have hv := (frameBasis5D x).sum_repr' v
  rw [← hu, ← hv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frameBasis5D_apply, real_inner_comm u (frame5D i x), real_inner_comm v (frame5D i x), h i]

private theorem hasFDerivAt_frame5DVec (i : Fin 5) (y : E₅) :
    HasFDerivAt (frame5DVec i)
      (match i with
      | 1 => (((-2 : ℝ) * Real.exp (-2 * y 0)) • coordProj 0).smulRight
          (EuclideanSpace.single 1 1)
      | 2 => (((-2 : ℝ) * Real.exp (-2 * y 0)) • coordProj 0).smulRight
          (EuclideanSpace.single 2 1)
      | _ => 0) y := by
  have hexp : HasFDerivAt (fun z : E₅ ↦ Real.exp (-2 * z 0))
      (Real.exp (-2 * y 0) • ((-2 : ℝ) • coordProj 0)) y :=
    ((coordProj 0).hasFDerivAt.const_mul (-2)).exp
  have hexp' : HasFDerivAt (fun z : E₅ ↦ Real.exp (-2 * z 0))
      (((-2 : ℝ) * Real.exp (-2 * y 0)) • coordProj 0) y := by
    convert hexp using 1
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring
  fin_cases i
  · exact hasFDerivAt_const _ y
  · exact hexp'.smul_const (EuclideanSpace.single 1 1)
  · exact hexp'.smul_const (EuclideanSpace.single 2 1)
  · exact hasFDerivAt_const _ y
  · exact hasFDerivAt_const _ y

private theorem fderiv_frame5DVec_apply (i : Fin 5) (y v : E₅) :
    fderiv ℝ (frame5DVec i) y v =
      match i with
      | 1 => (-2 * Real.exp (-2 * y 0) * v 0) • EuclideanSpace.single 1 1
      | 2 => (-2 * Real.exp (-2 * y 0) * v 0) • EuclideanSpace.single 2 1
      | _ => 0 := by
  rw [(hasFDerivAt_frame5DVec i y).fderiv]
  fin_cases i <;>
    simp [coordProj, ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_assoc]

/-- Manifold Lie brackets `[frame5D i, frame5D j]` on `M₅`:
`[ξ, e₂] = -2 • e₂`, `[ξ, e₃] = -2 • e₃`, and all other pairs with `i ≤ j` vanish. -/
@[simp]
theorem mlieBracket_frame5D (i j : Fin 5) (x : M₅) :
    mlieBracket 𝓘(ℝ, E₅) (frame5D i) (frame5D j) x =
      match i, j with
      | 0, 1 => (-2 : ℝ) • frame5D 1 x
      | 1, 0 => (2 : ℝ) • frame5D 1 x
      | 0, 2 => (-2 : ℝ) • frame5D 2 x
      | 2, 0 => (2 : ℝ) • frame5D 2 x
      | _, _ => 0 := by
  have hmi :
      MDifferentiableAt 𝓘(ℝ, E₅) 𝓘(ℝ, E₅).tangent (T% (frame5DModel i)) x.ofWithMetric :=
    (contMDiff_frame5DModel i).contMDiffAt.mdifferentiableAt (by simp)
  have hmj :
      MDifferentiableAt 𝓘(ℝ, E₅) 𝓘(ℝ, E₅).tangent (T% (frame5DModel j)) x.ofWithMetric :=
    (contMDiff_frame5DModel j).contMDiffAt.mdifferentiableAt (by simp)
  have hof : ContMDiffAt 𝓘(ℝ, E₅) 𝓘(ℝ, E₅) ∞ WithMetric.ofWithMetric x :=
    WithMetric.contMDiff_ofWithMetric x
  have hmp : mlieBracket 𝓘(ℝ, E₅) (frame5D i) (frame5D j) x =
      VectorField.mpullback 𝓘(ℝ, E₅) 𝓘(ℝ, E₅) WithMetric.ofWithMetric
        (mlieBracket 𝓘(ℝ, E₅) (frame5DModel i) (frame5DModel j)) x := by
    rw [frame5D_eq_mpullback i, frame5D_eq_mpullback j]
    exact (mpullback_mlieBracket hmi hmj hof (by simp)).symm
  rw [hmp, VectorField.mpullback_apply]
  have hbr_model : mlieBracket 𝓘(ℝ, E₅) (frame5DModel i) (frame5DModel j) x.ofWithMetric =
      VectorField.lieBracket ℝ (frame5DVec i) (frame5DVec j) x.ofWithMetric := by
    rw [VectorField.mlieBracket_eq_lieBracket]
    rfl
  apply (tangentSpaceCastModel 𝓘(ℝ, E₅) x).injective
  have hinv := isInvertible_mfderiv_ofWithMetric x
  have hcast_mp : ∀ w : TangentSpace 𝓘(ℝ, E₅) x.ofWithMetric,
      tangentSpaceCastModel 𝓘(ℝ, E₅) x
        ((mfderiv 𝓘(ℝ, E₅) 𝓘(ℝ, E₅) WithMetric.ofWithMetric x).inverse w) =
        tangentSpaceCastModel 𝓘(ℝ, E₅) x.ofWithMetric w := by
    intro w
    have heq := hinv.self_apply_inverse w
    rw [WithMetric.mfderiv_ofWithMetric_apply] at heq
    exact congrArg (tangentSpaceCastModel 𝓘(ℝ, E₅) x.ofWithMetric) heq
  rw [hcast_mp, hbr_model]
  change fderiv ℝ (frame5DVec j) x.ofWithMetric (frame5DVec i x.ofWithMetric) -
      fderiv ℝ (frame5DVec i) x.ofWithMetric (frame5DVec j x.ofWithMetric) = _
  rw [fderiv_frame5DVec_apply, fderiv_frame5DVec_apply]
  fin_cases i <;> fin_cases j <;>
    simp [frame5DVec, tangentSpaceCastModel_frame5D, neg_smul, smul_smul]

private def phi5D (x : M₅) : TangentSpace 𝓘(ℝ, E₅) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E₅) x where
  toFun u :=
    (-inner ℝ u (frame5D 3 x)) • frame5D 1 x +
      (-inner ℝ u (frame5D 4 x)) • frame5D 2 x +
      inner ℝ u (frame5D 1 x) • frame5D 3 x +
      inner ℝ u (frame5D 2 x) • frame5D 4 x
  map_add' u v := by simp only [inner_add_left, neg_add_rev, add_smul]; module
  map_smul' c u := by simp only [real_inner_smul_left, RingHom.id_apply]; module

private def eta5D (x : M₅) : Module.Dual ℝ (TangentSpace 𝓘(ℝ, E₅) x) :=
  (coordProj 0).toLinearMap.comp (tangentSpaceCastModel 𝓘(ℝ, E₅) x).toLinearEquiv.toLinearMap

private theorem eta5D_apply (x : M₅) (u : TangentSpace 𝓘(ℝ, E₅) x) :
    eta5D x u = (tangentSpaceCastModel 𝓘(ℝ, E₅) x u) 0 := rfl

private theorem eta5D_eq_inner (x : M₅) (u : TangentSpace 𝓘(ℝ, E₅) x) :
    eta5D x u = inner ℝ u (frame5D 0 x) := by
  rw [inner_M₅, g₅Fun_apply, tangentSpaceCastModel_frame5D, eta5D_apply]
  simp

private theorem inner_phi5D_frame5D (x : M₅) (u : TangentSpace 𝓘(ℝ, E₅) x) (i : Fin 5) :
    inner ℝ (phi5D x u) (frame5D i x) =
      match i with
      | 0 => 0
      | 1 => -inner ℝ u (frame5D 3 x)
      | 2 => -inner ℝ u (frame5D 4 x)
      | 3 => inner ℝ u (frame5D 1 x)
      | 4 => inner ℝ u (frame5D 2 x) := by
  simp only [phi5D, LinearMap.coe_mk, AddHom.coe_mk, inner_add_left, real_inner_smul_left]
  fin_cases i <;> simp only [inner_frame5D] <;> norm_num

/-- Smooth almost contact metric structure `(φ, ξ, η, g₅)` on `M₅`:
`ξ = frame5D 0`, `η(u) = (toModel u) 0`, and `φ` acts on the frame by
`e₂ ↦ e₄ ↦ -e₂`, `e₃ ↦ e₅ ↦ -e₃`, `ξ ↦ 0`. -/
def exampleStructure5D : AlmostContactMetricStructure 𝓘(ℝ, E₅) M₅ where
  toAlmostContact x :=
    { φ := phi5D x
      ξ := frame5D 0 x
      η := eta5D x
      η_ξ := by simp [eta5D_apply]
      φ_apply_φ u := by
        apply frameBasis5D_ext
        intro i
        rw [inner_add_left, inner_neg_left, real_inner_smul_left, eta5D_eq_inner]
        fin_cases i <;> simp only [inner_phi5D_frame5D, inner_frame5D] <;> norm_num }
  contMDiff_ξ := contMDiff_frame5D 0
  contMDiff_φ_apply X hX := by
    have hcoeff : ∀ i : Fin 5,
        ContMDiff 𝓘(ℝ, E₅) 𝓘(ℝ) ∞ (fun y : M₅ ↦ inner ℝ (X y) (frame5D i y)) :=
      fun i ↦ ContMDiff.inner_bundle (IB := 𝓘(ℝ, E₅)) (F := E₅)
        (E := fun y : M₅ ↦ TangentSpace 𝓘(ℝ, E₅) y) hX (contMDiff_frame5D i)
    have h1 := (hcoeff 3).neg.smul_section (contMDiff_frame5D 1)
    have h2 := (hcoeff 4).neg.smul_section (contMDiff_frame5D 2)
    have h3 := (hcoeff 1).smul_section (contMDiff_frame5D 3)
    have h4 := (hcoeff 2).smul_section (contMDiff_frame5D 4)
    exact (((h1.add_section h2).add_section h3).add_section h4).congr fun y ↦ rfl
  inner_φ_φ x u v := by
    have hsum (a b : TangentSpace 𝓘(ℝ, E₅) x) :
        inner ℝ a b = ∑ i : Fin 5, inner ℝ a (frame5D i x) * inner ℝ b (frame5D i x) := by
      have h := (frameBasis5D x).sum_inner_mul_inner a b
      simpa only [frameBasis5D_apply, real_inner_comm (frame5D _ x) b] using h.symm
    change inner ℝ (phi5D x u) (phi5D x v) = inner ℝ u v - eta5D x u * eta5D x v
    rw [hsum (phi5D x u) (phi5D x v), hsum u v, Fin.sum_univ_five, Fin.sum_univ_five]
    simp only [inner_phi5D_frame5D, eta5D_eq_inner]
    ring

/-- Alias for `exampleStructure5D`. -/
abbrev S₅ : AlmostContactMetricStructure 𝓘(ℝ, E₅) M₅ := exampleStructure5D

/-- Explicit formula for `S₅.ξ`. -/
@[simp]
theorem exampleStructure5D_ξ (x : M₅) : exampleStructure5D.ξ x = frame5D 0 x := by rfl

/-- Explicit formula for `S₅.η`. -/
@[simp]
theorem exampleStructure5D_η (x : M₅) (u : TangentSpace 𝓘(ℝ, E₅) x) :
    exampleStructure5D.η x u = (tangentSpaceCastModel 𝓘(ℝ, E₅) x u) 0 := by rfl

/-- Inner-product duality `S₅.η x u = ⟪u, frame5D 0 x⟫`. -/
theorem exampleStructure5D_η_eq_inner (x : M₅) (u : TangentSpace 𝓘(ℝ, E₅) x) :
    exampleStructure5D.η x u = inner ℝ u (frame5D 0 x) :=
  eta5D_eq_inner x u

/-- Explicit coordinate formula for `S₅.φ`. -/
@[simp]
theorem tangentSpaceCastModel_exampleStructure5D_φ (x : M₅) (u : TangentSpace 𝓘(ℝ, E₅) x) :
    tangentSpaceCastModel 𝓘(ℝ, E₅) x (exampleStructure5D.φ x u) =
      let m := tangentSpaceCastModel 𝓘(ℝ, E₅) x u
      let t := x.ofWithMetric 0
      (-(Real.exp (-2 * t) * m 3)) • EuclideanSpace.single 1 1 +
        (-(Real.exp (-2 * t) * m 4)) • EuclideanSpace.single 2 1 +
        (Real.exp (2 * t) * m 1) • EuclideanSpace.single 3 1 +
        (Real.exp (2 * t) * m 2) • EuclideanSpace.single 4 1 := by
  change tangentSpaceCastModel 𝓘(ℝ, E₅) x (phi5D x u) = _
  have h1 : inner ℝ u (frame5D 1 x) =
      Real.exp (2 * x.ofWithMetric 0) * (tangentSpaceCastModel 𝓘(ℝ, E₅) x u) 1 := by
    rw [inner_M₅, g₅Fun_apply, tangentSpaceCastModel_frame5D]
    have hexp : Real.exp (4 * x.ofWithMetric 0) * Real.exp (-(2 * x.ofWithMetric 0)) =
        Real.exp (2 * x.ofWithMetric 0) := by
      rw [← Real.exp_add]; ring_nf
    simp only [Fin.isValue, neg_mul, PiLp.smul_apply, ne_eq, zero_ne_one, not_false_eq_true,
      PiLp.single_eq_of_ne, smul_eq_mul, mul_zero, PiLp.single_eq_same, mul_one, Fin.reduceEq,
      add_zero, zero_add]
    rw [mul_left_comm, hexp, mul_comm]
  have h2 : inner ℝ u (frame5D 2 x) =
      Real.exp (2 * x.ofWithMetric 0) * (tangentSpaceCastModel 𝓘(ℝ, E₅) x u) 2 := by
    rw [inner_M₅, g₅Fun_apply, tangentSpaceCastModel_frame5D]
    have hexp : Real.exp (4 * x.ofWithMetric 0) * Real.exp (-(2 * x.ofWithMetric 0)) =
        Real.exp (2 * x.ofWithMetric 0) := by
      rw [← Real.exp_add]; ring_nf
    simp only [Fin.isValue, neg_mul, PiLp.smul_apply, ne_eq, Fin.reduceEq, not_false_eq_true,
      PiLp.single_eq_of_ne, smul_eq_mul, mul_zero, PiLp.single_eq_same, mul_one, zero_add,
      add_zero]
    rw [mul_left_comm, hexp, mul_comm]
  have h3 : inner ℝ u (frame5D 3 x) = (tangentSpaceCastModel 𝓘(ℝ, E₅) x u) 3 := by
    rw [inner_M₅, g₅Fun_apply, tangentSpaceCastModel_frame5D]; simp
  have h4 : inner ℝ u (frame5D 4 x) = (tangentSpaceCastModel 𝓘(ℝ, E₅) x u) 4 := by
    rw [inner_M₅, g₅Fun_apply, tangentSpaceCastModel_frame5D]; simp
  simp only [phi5D, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, h1, h2, h3, h4,
    tangentSpaceCastModel_frame5D]
  simp only [smul_smul, neg_mul]
  congr 1; congr 1; congr 1 <;> ring_nf

/-- Action of `S₅.φ` on the orthonormal frame `frame5D`. -/
@[simp]
theorem exampleStructure5D_φ_frame5D (x : M₅) (i : Fin 5) :
    exampleStructure5D.φ x (frame5D i x) =
      match i with
      | 0 => 0
      | 1 => frame5D 3 x
      | 2 => frame5D 4 x
      | 3 => -frame5D 1 x
      | 4 => -frame5D 2 x := by
  change phi5D x (frame5D i x) = _
  fin_cases i <;>
    simp only [Fin.reduceFinMk, phi5D, LinearMap.coe_mk, AddHom.coe_mk, inner_frame5D,
      Fin.reduceEq, ↓reduceIte, neg_zero, zero_smul, one_smul, neg_one_smul, add_zero, zero_add]

/-- Inner product of `S₅.φ x u` against a frame vector `frame5D i x`. -/
@[simp]
theorem inner_exampleStructure5D_φ_frame5D (x : M₅) (u : TangentSpace 𝓘(ℝ, E₅) x) (i : Fin 5) :
    inner ℝ (exampleStructure5D.φ x u) (frame5D i x) =
      match i with
      | 0 => 0
      | 1 => -inner ℝ u (frame5D 3 x)
      | 2 => -inner ℝ u (frame5D 4 x)
      | 3 => inner ℝ u (frame5D 1 x)
      | 4 => inner ℝ u (frame5D 2 x) :=
  inner_phi5D_frame5D x u i

/-- Expansion of `u ∈ T_x M₅` in the global orthonormal frame `frame5D`. -/
theorem eq_sum_inner_frame5D (x : M₅) (u : TangentSpace 𝓘(ℝ, E₅) x) :
    u = ∑ i : Fin 5, inner ℝ u (frame5D i x) • frame5D i x := by
  have hu := (frameBasis5D x).sum_repr' u
  nth_rw 1 [← hu]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frameBasis5D_apply, real_inner_comm u (frame5D i x)]

/-- Extensionality on `T_x M₅` against the global orthonormal frame `frame5D`. -/
theorem frame5D_ext {x : M₅} {u v : TangentSpace 𝓘(ℝ, E₅) x}
    (h : ∀ i : Fin 5, inner ℝ u (frame5D i x) = inner ℝ v (frame5D i x)) : u = v :=
  frameBasis5D_ext h

/-- Smoothness of the frame coordinate `x ↦ ⟪X x, frame5D i x⟫` of a smooth vector field. -/
theorem contMDiff_inner_frame5D {X : Π x : M₅, TangentSpace 𝓘(ℝ, E₅) x}
    (hX : ContMDiff 𝓘(ℝ, E₅) 𝓘(ℝ, E₅).tangent ∞ (T% X)) (i : Fin 5) :
    ContMDiff 𝓘(ℝ, E₅) 𝓘(ℝ) ∞ (fun x : M₅ ↦ inner ℝ (X x) (frame5D i x)) :=
  ContMDiff.inner_bundle (IB := 𝓘(ℝ, E₅)) (F := E₅)
    (E := fun y : M₅ ↦ TangentSpace 𝓘(ℝ, E₅) y) hX (contMDiff_frame5D i)

/-- Coordinate formula for the fundamental 2-form `S₅.fundamentalForm` in the frame `frame5D`. -/
theorem fundamentalForm_S₅_eq (x : M₅) (u v : TangentSpace 𝓘(ℝ, E₅) x) :
    S₅.fundamentalForm x u v =
      -(inner ℝ u (frame5D 1 x) * inner ℝ v (frame5D 3 x)) -
        inner ℝ u (frame5D 2 x) * inner ℝ v (frame5D 4 x) +
        inner ℝ u (frame5D 3 x) * inner ℝ v (frame5D 1 x) +
        inner ℝ u (frame5D 4 x) * inner ℝ v (frame5D 2 x) := by
  rw [AlmostContactMetricStructure.fundamentalForm_def]
  conv_lhs => rw [eq_sum_inner_frame5D x u, sum_inner]
  simp only [real_inner_smul_left, Fin.sum_univ_five]
  simp only [S₅.inner_φ_right, exampleStructure5D_φ_frame5D, inner_zero_left, inner_neg_left,
    neg_zero, mul_zero, zero_add, real_inner_comm (frame5D _ x) v]
  ring

/-! ### 3. Levi-Civita connection and almost Kenmotsu verification -/

private def bracketCoeff (i j k : Fin 5) : ℤ :=
  match i, j with
  | 0, 1 => if k = 1 then -2 else 0
  | 1, 0 => if k = 1 then 2 else 0
  | 0, 2 => if k = 2 then -2 else 0
  | 2, 0 => if k = 2 then 2 else 0
  | _, _ => 0

private def lcCoeff (i j k : Fin 5) : ℤ :=
  match i, j with
  | 1, 0 => if k = 1 then 2 else 0
  | 2, 0 => if k = 2 then 2 else 0
  | 1, 1 => if k = 0 then -2 else 0
  | 2, 2 => if k = 0 then -2 else 0
  | _, _ => 0

private def lcFrame5D (i j : Fin 5) (x : M₅) : TangentSpace 𝓘(ℝ, E₅) x :=
  match i, j with
  | 1, 0 => (2 : ℝ) • frame5D 1 x
  | 2, 0 => (2 : ℝ) • frame5D 2 x
  | 1, 1 => (-2 : ℝ) • frame5D 0 x
  | 2, 2 => (-2 : ℝ) • frame5D 0 x
  | _, _ => 0

private theorem inner_mlieBracket_frame5D (i j k : Fin 5) (x : M₅) :
    inner ℝ (mlieBracket 𝓘(ℝ, E₅) (frame5D i) (frame5D j) x) (frame5D k x) =
      (bracketCoeff i j k : ℝ) := by
  rw [mlieBracket_frame5D]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.reduceFinMk, bracketCoeff, inner_zero_left, real_inner_smul_left,
      inner_frame5D] <;>
    fin_cases k <;>
    simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
      Int.cast_ofNat, Int.cast_neg, Int.cast_zero]

private theorem inner_lcFrame5D (i j k : Fin 5) (x : M₅) :
    inner ℝ (lcFrame5D i j x) (frame5D k x) = (lcCoeff i j k : ℝ) := by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.reduceFinMk, lcFrame5D, lcCoeff, inner_zero_left, real_inner_smul_left,
      inner_frame5D] <;>
    fin_cases k <;>
    simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
      Int.cast_ofNat, Int.cast_neg, Int.cast_zero]

/-- Levi-Civita connection `∇_{frame5D i} (frame5D j)` on `M₅`:
`∇_{e₂} ξ = 2 e₂`, `∇_{e₃} ξ = 2 e₃`, `∇_{e₂} e₂ = -2 ξ`, `∇_{e₃} e₃ = -2 ξ`, and all other
frame covariant derivatives vanish. -/
@[simp]
theorem leviCivitaConnection_frame5D (i j : Fin 5) (x : M₅) :
    leviCivitaConnection 𝓘(ℝ, E₅) M₅ (frame5D j) x (frame5D i x) =
      match i, j with
      | 1, 0 => (2 : ℝ) • frame5D 1 x
      | 2, 0 => (2 : ℝ) • frame5D 2 x
      | 1, 1 => (-2 : ℝ) • frame5D 0 x
      | 2, 2 => (-2 : ℝ) • frame5D 0 x
      | _, _ => 0 := by
  change _ = lcFrame5D i j x
  apply frameBasis5D_ext
  intro k
  have hmd (m : Fin 5) : MDifferentiableAt 𝓘(ℝ, E₅) 𝓘(ℝ, E₅).tangent (T% (frame5D m)) x :=
    (contMDiff_frame5D m).contMDiffAt.mdifferentiableAt (by simp)
  have hkos := CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul
    (I := 𝓘(ℝ, E₅)) (M := M₅) (hmd i) (hmd j) (hmd k)
  have hconst (a b : Fin 5) :
      mvfderiv 𝓘(ℝ, E₅) (fun y : M₅ ↦ inner ℝ (frame5D a y) (frame5D b y)) x = 0 := by
    have hfun : (fun y : M₅ ↦ inner ℝ (frame5D a y) (frame5D b y)) =
        fun _ : M₅ ↦ if a = b then (1 : ℝ) else 0 := funext fun y ↦ inner_frame5D a b y
    rw [hfun, mvfderiv_const]
  rw [TauCeti.Manifold.koszul_apply, hconst j k, hconst k i, hconst i j] at hkos
  simp only [zero_apply, add_zero, sub_zero, zero_add] at hkos
  have hdec : ∀ a b c : Fin 5,
      2 * lcCoeff a b c = bracketCoeff a b c - bracketCoeff a c b - bracketCoeff b c a := by
    decide
  have hreal := congrArg (Int.cast (R := ℝ)) (hdec i j k)
  push_cast at hreal
  rw [← inner_lcFrame5D i j k x, ← inner_mlieBracket_frame5D i j k x,
    ← inner_mlieBracket_frame5D i k j x, ← inner_mlieBracket_frame5D j k i x] at hreal
  linarith

/-- Covariant derivative `∇_u (S₅.ξ)` at any tangent vector `u ∈ T_x M₅`. -/
theorem leviCivitaConnection_ξ_eq (x : M₅) (u : TangentSpace 𝓘(ℝ, E₅) x) :
    leviCivitaConnection 𝓘(ℝ, E₅) M₅ S₅.ξ x u =
      (2 : ℝ) • (inner ℝ u (frame5D 1 x) • frame5D 1 x +
        inner ℝ u (frame5D 2 x) • frame5D 2 x) := by
  have hξ : S₅.ξ = frame5D 0 := funext exampleStructure5D_ξ
  rw [hξ]
  conv_lhs => rw [eq_sum_inner_frame5D x u, map_sum]
  simp only [map_smul, leviCivitaConnection_frame5D, Fin.sum_univ_five, Fin.isValue,
    smul_zero, zero_add, add_zero]
  module

/-- Covariant derivative `(∇_{frame5D i} φ)(frame5D j)` on `M₅`. -/
@[simp]
theorem covDerivPhi_frame5D (i j : Fin 5) (x : M₅) :
    S₅.covDerivPhi (frame5D i) (frame5D j) x =
      match i, j with
      | 1, 0 => (-2 : ℝ) • frame5D 3 x
      | 1, 3 => (2 : ℝ) • frame5D 0 x
      | 2, 0 => (-2 : ℝ) • frame5D 4 x
      | 2, 4 => (2 : ℝ) • frame5D 0 x
      | _, _ => 0 := by
  let cov := leviCivitaConnection 𝓘(ℝ, E₅) M₅
  have hcov := cov.isCovariantDerivativeOnUniv
  rw [AlmostContactMetricStructure.covDerivPhi_def]
  have hφ : (fun y ↦ S₅.φ y (frame5D j y)) =
      match j with
      | 0 => 0
      | 1 => frame5D 3
      | 2 => frame5D 4
      | 3 => -frame5D 1
      | 4 => -frame5D 2 := by
    funext y
    fin_cases j <;> simp [exampleStructure5D_φ_frame5D]
  have hmd (m : Fin 5) : MDifferentiableAt 𝓘(ℝ, E₅) 𝓘(ℝ, E₅).tangent (T% (frame5D m)) x :=
    (contMDiff_frame5D m).contMDiffAt.mdifferentiableAt (by simp)
  fin_cases j
  · rw [hφ, cov.zero]
    fin_cases i <;> simp [leviCivitaConnection_frame5D]
  · rw [hφ]; fin_cases i <;> simp [leviCivitaConnection_frame5D]
  · rw [hφ]; fin_cases i <;> simp [leviCivitaConnection_frame5D]
  · rw [hφ, hcov.neg (hmd 1) (Set.mem_univ x), neg_apply]
    dsimp only [cov]
    fin_cases i <;> simp [leviCivitaConnection_frame5D]
  · rw [hφ, hcov.neg (hmd 2) (Set.mem_univ x), neg_apply]
    dsimp only [cov]
    fin_cases i <;> simp [leviCivitaConnection_frame5D]

private theorem inner_covDerivPhi_S₅
    {X Y : Π x : M₅, TangentSpace 𝓘(ℝ, E₅) x}
    (hY : ContMDiff 𝓘(ℝ, E₅) 𝓘(ℝ, E₅).tangent ∞ (T% Y)) (x : M₅)
    (u : TangentSpace 𝓘(ℝ, E₅) x) :
    inner ℝ u (S₅.covDerivPhi X Y x) =
      -(2 * inner ℝ (X x) (frame5D 1 x) * inner ℝ (Y x) (frame5D 0 x) *
          inner ℝ u (frame5D 3 x)) +
        2 * inner ℝ (X x) (frame5D 1 x) * inner ℝ (Y x) (frame5D 3 x) *
          inner ℝ u (frame5D 0 x) -
        2 * inner ℝ (X x) (frame5D 2 x) * inner ℝ (Y x) (frame5D 0 x) *
          inner ℝ u (frame5D 4 x) +
        2 * inner ℝ (X x) (frame5D 2 x) * inner ℝ (Y x) (frame5D 4 x) *
          inner ℝ u (frame5D 0 x) := by
  let f (j : Fin 5) (y : M₅) : ℝ := inner ℝ (Y y) (frame5D j y)
  have hf (j : Fin 5) : ContMDiff 𝓘(ℝ, E₅) 𝓘(ℝ) ∞ (f j) := contMDiff_inner_frame5D hY j
  have hs (j : Fin 5) : ContMDiff 𝓘(ℝ, E₅) 𝓘(ℝ, E₅).tangent ∞ (T% (f j • frame5D j)) :=
    (hf j).smul_section (contMDiff_frame5D j)
  have hY_eq : Y =
      f 0 • frame5D 0 + (f 1 • frame5D 1 +
        (f 2 • frame5D 2 + (f 3 • frame5D 3 + f 4 • frame5D 4))) := by
    funext y
    simpa only [Fin.sum_univ_five, Pi.add_apply, Pi.smul_apply', add_assoc] using
      eq_sum_inner_frame5D y (Y y)
  have hsumY : S₅.covDerivPhi X Y x =
      ∑ j : Fin 5, f j x • S₅.covDerivPhi X (frame5D j) x := by
    rw [hY_eq,
      S₅.covDerivPhi_add_right X (hs 0)
        ((hs 1).add_section ((hs 2).add_section ((hs 3).add_section (hs 4)))) x,
      S₅.covDerivPhi_add_right X (hs 1)
        ((hs 2).add_section ((hs 3).add_section (hs 4))) x,
      S₅.covDerivPhi_add_right X (hs 2) ((hs 3).add_section (hs 4)) x,
      S₅.covDerivPhi_add_right X (hs 3) (hs 4) x,
      S₅.covDerivPhi_smul_right X (hf 0) (contMDiff_frame5D 0) x,
      S₅.covDerivPhi_smul_right X (hf 1) (contMDiff_frame5D 1) x,
      S₅.covDerivPhi_smul_right X (hf 2) (contMDiff_frame5D 2) x,
      S₅.covDerivPhi_smul_right X (hf 3) (contMDiff_frame5D 3) x,
      S₅.covDerivPhi_smul_right X (hf 4) (contMDiff_frame5D 4) x,
      Fin.sum_univ_five]
    module
  have hsumX (j : Fin 5) : S₅.covDerivPhi X (frame5D j) x =
      ∑ i : Fin 5, inner ℝ (X x) (frame5D i x) • S₅.covDerivPhi (frame5D i) (frame5D j) x := by
    conv_lhs => rw [AlmostContactMetricStructure.covDerivPhi_def, eq_sum_inner_frame5D x (X x)]
    simp only [map_sum, map_smul, ← Finset.sum_sub_distrib, ← smul_sub,
      ← AlmostContactMetricStructure.covDerivPhi_def]
  rw [hsumY, inner_sum]
  simp only [real_inner_smul_right, hsumX, inner_sum, covDerivPhi_frame5D]
  simp only [Fin.sum_univ_five, inner_zero_right, real_inner_smul_right, mul_zero, add_zero,
    zero_add]
  dsimp only [f]
  ring

/-- The structure `S₅ = exampleStructure5D` on `M₅` is almost Kenmotsu
(`dη = 0` and `dΦ = 2 η ∧ Φ`). -/
theorem isAlmostKenmotsu_S₅ : IsAlmostKenmotsu S₅ where
  twoDEta_eq_zero X Y hX hY x := by
    rw [S₅.twoDEta_eq_covDerivEta hX hY x, S₅.covDerivEta_eq_inner_covDeriv_ξ X hY x,
      S₅.covDerivEta_eq_inner_covDeriv_ξ Y hX x, leviCivitaConnection_ξ_eq,
      leviCivitaConnection_ξ_eq]
    simp only [real_inner_smul_left, inner_add_left, real_inner_comm (frame5D _ x)]
    ring
  threeDPhi_eq_two_mul X Y Z hX hY hZ x := by
    rw [threeDPhi_eq_sum_covDerivPhi S₅ hX hY hZ x,
      inner_covDerivPhi_S₅ hZ x (Y x), inner_covDerivPhi_S₅ hX x (Z x),
      inner_covDerivPhi_S₅ hY x (X x), threeEtaWedgePhi_def,
      exampleStructure5D_η_eq_inner, exampleStructure5D_η_eq_inner,
      exampleStructure5D_η_eq_inner, fundamentalForm_S₅_eq, fundamentalForm_S₅_eq,
      fundamentalForm_S₅_eq]
    ring

end Papers.arxiv_2005_01552
