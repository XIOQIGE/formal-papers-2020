module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Punam Gupta, Sanjay Kumar Singh, "Second
   Order parallel tensor on generalized f.pk-space form and hypersurfaces of generalized
   f.pk-space form", arXiv:2010.05548 (v1), https://arxiv.org/abs/2010.05548. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.HarmonicCurvature
public import Papers.arxiv_2010_05548.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WarpedProd
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LocallySymmetric
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd.Horizontal
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd.Vanishing
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd.Vertical
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.WarpedProd
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Geometry.Sphere.Connected

/-!
# Explicit Warped-Cone Counterexample to Corollary 3.12 Without Harmonic Curvature

Constructs the smooth connected `4`-dimensional warped cone `(0, ∞) ×_{2t} S³` and proves that
it satisfies every hypothesis of Corollary 3.12 of `arXiv:2010.05548v1` (it is a smooth connected
generalized `f.pk`-space form of rank `s = 2` with `F 1 1 p ≠ 0`, and is pseudo-Ricci-symmetric
with `α(a ∂_t, v) = -a / t ≠ 0`), while failing `HasHarmonicCurvature` (`div R = 0`) and
failing the conclusion of Corollary 3.12 (`Ric ≠ 0`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

namespace Papers.arxiv_2010_05548

open Bundle CovariantDerivative FiberBundle FramedGeometry Metric Module Set TauCeti.Manifold
  Topology VectorField
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti

/-! ### 1. Base Manifolds and Warped Cone Metric `(0, ∞) ×_{2t} S³` -/

section BaseAndMetric
attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- The open positive half-line `(0, ∞)` as an open subset of `ℝ`. -/
abbrev posRealOpens : TopologicalSpace.Opens ℝ := ⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩

/-- The open positive half-line `(0, ∞) ⊆ ℝ` as a smooth `1`-manifold. -/
abbrev PosReal : Type := posRealOpens

/-- `PosReal` is connected (convex open ray in `ℝ`). -/
theorem connectedSpace_posReal : ConnectedSpace PosReal :=
  Subtype.connectedSpace (isConnected_Ioi (a := (0 : ℝ)))

/-- The unit `3`-sphere `S³ ⊆ ℝ⁴`. -/
abbrev Sphere3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The base product manifold `(0, ∞) × S³`. -/
abbrev ConeBase : Type := PosReal × Sphere3

/-- The standard Euclidean metric on `ℝ` restricted to `PosReal`. -/
def posRealMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ (fun t : PosReal ↦ TangentSpace 𝓘(ℝ, ℝ) t) :=
  ((riemannianMetricVectorSpace ℝ).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)).restrictOpenTangentSpace
    posRealOpens

/-- Unfolding lemma for `posRealMetric`. -/
theorem posRealMetric_def :
    posRealMetric =
      ((riemannianMetricVectorSpace ℝ).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)).restrictOpenTangentSpace
        posRealOpens := by rw [posRealMetric]

/-- Fiberwise inner product of `posRealMetric`. -/
@[simp]
theorem posRealMetric_inner (t : PosReal) (v w : TangentSpace 𝓘(ℝ, ℝ) t) :
    posRealMetric.inner t v w =
      inner ℝ (tangentSpaceCastModel 𝓘(ℝ, ℝ) t v) (tangentSpaceCastModel 𝓘(ℝ, ℝ) t w) := by
  simp only [posRealMetric_def, Bundle.ContMDiffRiemannianMetric.restrictOpenTangentSpace_inner,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply, Bundle.ContMDiffRiemannianMetric.ofLE_inner]
  rfl

/-- The smooth warped-product cone metric `dt² + (2t)² g_{S³}` on `(0, ∞) × S³`. -/
def warpedConeMetric :
    ContMDiffRiemannianMetric (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (ℝ × EuclideanSpace ℝ (Fin 3))
      (fun p : ConeBase ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :=
  posRealMetric.warpedProdTangentSpace (fun t : PosReal ↦ 2 * (t : ℝ))
    (contMDiff_const.mul contMDiff_subtype_val) (fun t ↦ mul_ne_zero two_ne_zero t.2.ne')
    ((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).ofLE
      (le_top : (∞ : ℕ∞ω) ≤ ω))

/-- Unfolding lemma for `warpedConeMetric`. -/
theorem warpedConeMetric_def :
    warpedConeMetric =
      posRealMetric.warpedProdTangentSpace (fun t : PosReal ↦ 2 * (t : ℝ))
        (contMDiff_const.mul contMDiff_subtype_val) (fun t ↦ mul_ne_zero two_ne_zero t.2.ne')
        ((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).ofLE
          (le_top : (∞ : ℕ∞ω) ≤ ω)) := by rw [warpedConeMetric]

/-- Fiberwise inner product of `warpedConeMetric`. -/
@[simp]
theorem warpedConeMetric_inner (p : ConeBase)
    (v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    warpedConeMetric.inner p v w =
      inner ℝ (tangentSpaceCastModel 𝓘(ℝ, ℝ) p.1 (tangentSpaceProdEquiv p v).1)
          (tangentSpaceCastModel 𝓘(ℝ, ℝ) p.1 (tangentSpaceProdEquiv p w).1) +
        (2 * (p.1 : ℝ)) ^ 2 *
          inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 := by
  rw [warpedConeMetric_def, Bundle.ContMDiffRiemannianMetric.warpedProdTangentSpace_inner,
    posRealMetric_inner, Bundle.ContMDiffRiemannianMetric.ofLE_inner]; rfl

/-- The `4`-dimensional warped cone `(0, ∞) ×_{2t} S³` equipped with `warpedConeMetric`. -/
abbrev ConeManifold : Type := TauCeti.WithMetric warpedConeMetric

/-- `ConeManifold` is Hausdorff. -/
scoped instance instT2SpaceConeManifold : T2Space ConeManifold :=
  (TauCeti.WithMetric.homeomorph warpedConeMetric).symm.t2Space

/-- `ConeManifold` is connected. -/
theorem connectedSpace_coneManifold : ConnectedSpace ConeManifold := by
  have : ConnectedSpace PosReal := connectedSpace_posReal
  have : ConnectedSpace Sphere3 := TauCeti.connectedSpace_euclideanSphere (m := 4) (by omega)
  exact (TauCeti.WithMetric.homeomorph warpedConeMetric).symm.connectedSpace_iff.mp inferInstance

end BaseAndMetric

/-! ### 2. Warped-Product Calculus and Generalized `f.pk`-Space Form Structure (`s = 2, n = 1`) -/

section ConeHelpers
attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]

private def coneWarp (t : PosReal) : ℝ := 2 * (t : ℝ)
private lemma coneWarp_def (t : PosReal) : coneWarp t = 2 * (t : ℝ) := rfl
private lemma coneWarp_ne_zero (t : PosReal) : coneWarp t ≠ 0 := mul_ne_zero two_ne_zero t.2.ne'
private theorem contMDiff_coneWarp : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ coneWarp :=
  contMDiff_const.mul contMDiff_subtype_val

private def posRealTangentEquiv (t : PosReal) : TangentSpace 𝓘(ℝ, ℝ) t ≃L[ℝ] ℝ :=
  (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t).trans (NormedSpace.fromTangentSpace (t : ℝ))
private lemma posRealTangentEquiv_def (t : PosReal) :
    posRealTangentEquiv t =
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t).trans (NormedSpace.fromTangentSpace (t : ℝ)) := by
  rw [posRealTangentEquiv]
private lemma posRealTangentEquiv_eq_cast (t : PosReal) (v : TangentSpace 𝓘(ℝ, ℝ) t) :
    posRealTangentEquiv t v = tangentSpaceCastModel 𝓘(ℝ, ℝ) t v := by
  rw [posRealTangentEquiv_def, ContinuousLinearEquiv.trans_apply,
    NormedSpace.fromTangentSpace_apply, tangentSpaceOpenEquiv_apply]; rfl
private def posRealUnitVec (t : PosReal) : TangentSpace 𝓘(ℝ, ℝ) t := (posRealTangentEquiv t).symm 1
private lemma smul_posRealUnitVec_eq (t : PosReal) (v : TangentSpace 𝓘(ℝ, ℝ) t) :
    posRealTangentEquiv t v • posRealUnitVec t = v := by
  apply (posRealTangentEquiv t).injective
  rw [map_smul, smul_eq_mul, posRealUnitVec, (posRealTangentEquiv t).apply_symm_apply, mul_one]

private theorem instIsContMDiffRiemannianBundlePosReal :
    IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ) ∞ ℝ (fun t : PosReal ↦ TangentSpace 𝓘(ℝ, ℝ) t) :=
  IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
private theorem instIsContMDiffRiemannianBundlePosReal_one :
    IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ) 1 ℝ (fun t : PosReal ↦ TangentSpace 𝓘(ℝ, ℝ) t) :=
  IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
private theorem instIsContMDiffRiemannianBundleSphere3_infty :
    IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun q : Sphere3 ↦ TangentSpace (𝓡 3) q) := IsContMDiffRiemannianBundle.of_le le_top
private theorem instIsContMDiffRiemannianBundleSphere3_one :
    IsContMDiffRiemannianBundle (𝓡 3) 1 (EuclideanSpace ℝ (Fin 3))
      (fun q : Sphere3 ↦ TangentSpace (𝓡 3) q) := IsContMDiffRiemannianBundle.of_le le_top
@[instance_reducible] private def instRiemannianBundleConeProd :
    RiemannianBundle (fun p : PosReal × Sphere3 ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :=
  ⟨warpedConeMetric.toRiemannianMetric⟩
attribute [local instance 2000] instIsContMDiffRiemannianBundlePosReal
  instIsContMDiffRiemannianBundlePosReal_one instIsContMDiffRiemannianBundleSphere3_infty
  instIsContMDiffRiemannianBundleSphere3_one instRiemannianBundleConeProd
private theorem instIsContMDiffRiemannianBundleConeProd :
    IsContMDiffRiemannianBundle (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (ℝ × EuclideanSpace ℝ (Fin 3))
      (fun p : PosReal × Sphere3 ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :=
  Bundle.instIsContMDiffRiemannianBundle warpedConeMetric
attribute [local instance 2000] instIsContMDiffRiemannianBundleConeProd
private theorem instIsContMDiffRiemannianBundleConeProd_two :
    IsContMDiffRiemannianBundle (𝓘(ℝ, ℝ).prod (𝓡 3)) 2 (ℝ × EuclideanSpace ℝ (Fin 3))
      (fun p : PosReal × Sphere3 ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
private theorem instIsContMDiffRiemannianBundleConeProd_one :
    IsContMDiffRiemannianBundle (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 (ℝ × EuclideanSpace ℝ (Fin 3))
      (fun p : PosReal × Sphere3 ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
attribute [local instance 2000] instIsContMDiffRiemannianBundleConeProd_two
  instIsContMDiffRiemannianBundleConeProd_one

private lemma inner_posReal (t : PosReal) (u v : TangentSpace 𝓘(ℝ, ℝ) t) :
    inner ℝ u v = posRealTangentEquiv t u * posRealTangentEquiv t v := by
  rw [inner_tangentSpace_open]
  change inner ℝ (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t u)
    (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t v) = _
  rw [inner_tangentSpace_vectorSpace, RCLike.inner_apply, conj_trivial, mul_comm,
    posRealTangentEquiv_def]; rfl
private theorem isLocalRiemannianIsometry_posRealVal :
    TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : PosReal → ℝ) :=
  { contMDiff := contMDiff_subtype_val
    isInvertible_mfderiv := fun t ↦
      ⟨tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t, (mfderiv_subtype_val t).symm⟩
    inner_mfderiv := fun t u v ↦ by
      change inner ℝ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : PosReal → ℝ) t u)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : PosReal → ℝ) t v) = inner ℝ u v
      rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, inner_tangentSpace_vectorSpace,
        RCLike.inner_apply, conj_trivial, mul_comm, inner_posReal, posRealTangentEquiv_def]; rfl }
private theorem mpullback_const_eq_smul_posRealUnitVec (c : ℝ) :
    VectorField.mpullback 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : PosReal → ℝ)
        (fun x : ℝ ↦ (NormedSpace.fromTangentSpace x).symm c) =
      fun t : PosReal ↦ c • posRealUnitVec t := by
  funext t; rw [isLocalRiemannianIsometry_posRealVal.mpullback_apply_eq_iff]
  apply (NormedSpace.fromTangentSpace (t : ℝ)).injective
  rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  change c = (posRealTangentEquiv t) (c • posRealUnitVec t)
  rw [map_smul, smul_eq_mul, posRealUnitVec, (posRealTangentEquiv t).apply_symm_apply, mul_one]
private theorem contMDiff_posRealUnitVec :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞ (T% posRealUnitVec) := by
  have h1 : posRealUnitVec = VectorField.mpullback 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : PosReal → ℝ)
      (fun x : ℝ ↦ (NormedSpace.fromTangentSpace x).symm (1 : ℝ)) := by
    rw [mpullback_const_eq_smul_posRealUnitVec]; funext t; simp
  rw [h1]
  exact isLocalRiemannianIsometry_posRealVal.contMDiff_mpullback
    ((contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞)).2 contDiff_const)
private theorem mvfderiv_coneWarp_apply (t : PosReal) (u : TangentSpace 𝓘(ℝ, ℝ) t) :
    mvfderiv 𝓘(ℝ, ℝ) coneWarp t u = 2 * posRealTangentEquiv t u := by
  rw [show coneWarp = (2 : ℝ) • (Subtype.val : PosReal → ℝ) from rfl,
    TauCeti.mvfderiv_const_smul_field _ t 2, smul_apply, smul_eq_mul,
    mvfderiv_apply_eq_mfderiv_apply, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    posRealTangentEquiv_def, ContinuousLinearEquiv.trans_apply, NormedSpace.fromTangentSpace_apply]
private theorem mgradient_coneWarp (t : PosReal) :
    mgradient 𝓘(ℝ, ℝ) coneWarp t = (2 : ℝ) • posRealUnitVec t := by
  refine (eq_mgradient_iff.mpr fun v ↦ ?_).symm
  rw [inner_posReal, map_smul, smul_eq_mul, mvfderiv_coneWarp_apply, posRealUnitVec,
    (posRealTangentEquiv t).apply_symm_apply, mul_one]
private theorem norm_sq_mgradient_coneWarp (t : PosReal) :
    ‖mgradient 𝓘(ℝ, ℝ) coneWarp t‖ ^ 2 = 4 := by
  rw [← real_inner_self_eq_norm_sq, mgradient_coneWarp, inner_posReal, map_smul, smul_eq_mul,
    posRealUnitVec, (posRealTangentEquiv t).apply_symm_apply, mul_one]; norm_num
private theorem hessian_coneWarp (t : PosReal) (u v : TangentSpace 𝓘(ℝ, ℝ) t) :
    hessian 𝓘(ℝ, ℝ) coneWarp t u v = 0 := by
  let twoR : Π x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x := fun x ↦ (NormedSpace.fromTangentSpace x).symm 2
  have h2 : MDiffAt (T% twoR) (t : ℝ) := ((contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞)
    (V := twoR)).2 contDiff_const).contMDiffAt.mdifferentiableAt (by simp)
  have hlc := isLocalRiemannianIsometry_posRealVal.mfderiv_leviCivitaConnection_mpullback (x := t)
    h2 u
  rw [show VectorField.mpullback 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : PosReal → ℝ) twoR =
      mgradient 𝓘(ℝ, ℝ) coneWarp by
    rw [mpullback_const_eq_smul_posRealUnitVec]; exact (funext mgradient_coneWarp).symm] at hlc
  let w := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : PosReal → ℝ) t u
  have hflat := leviCivitaConnection_eq_fderiv_model_space (F := ℝ) (x := (t : ℝ)) (V := twoR)
    (differentiableAt_const (2 : ℝ)) (tangentSpaceCastModel 𝓘(ℝ, ℝ) (t : ℝ) w)
  have h0 : leviCivitaConnection 𝓘(ℝ, ℝ) ℝ twoR (t : ℝ) w = 0 := by
    apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) (t : ℝ)).injective
    rw [ContinuousLinearEquiv.symm_apply_apply] at hflat
    rw [hflat, show (twoR : ℝ → ℝ) = Function.const ℝ (2 : ℝ) from rfl, fderiv_const,
      Pi.zero_apply, map_zero]; rfl
  rw [hessian_def, isLocalRiemannianIsometry_posRealVal.mfderiv_injective t
    ((hlc.trans h0).trans (map_zero _).symm), inner_zero_left]
private theorem laplaceBeltrami_coneWarp (t : PosReal) :
    laplaceBeltrami 𝓘(ℝ, ℝ) coneWarp t = 0 := by
  rw [laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, ℝ) coneWarp t (stdOrthonormalBasis ℝ _)]
  simp [hessian_coneWarp]
private theorem isWarpedProduct_coneProd : IsWarpedProduct 𝓘(ℝ, ℝ) (𝓡 3) Sphere3 coneWarp :=
  ⟨fun p v w ↦ by
    change warpedConeMetric.inner p v w = _
    rw [warpedConeMetric_inner, inner_posReal, RCLike.inner_apply, conj_trivial, mul_comm,
      posRealTangentEquiv_eq_cast, posRealTangentEquiv_eq_cast]; rfl⟩
private theorem isLocalRiemannianIsometry_ofWithMetric :
    TauCeti.IsLocalRiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (TauCeti.WithMetric.ofWithMetric : ConeManifold → PosReal × Sphere3) :=
  ⟨TauCeti.WithMetric.contMDiff_ofWithMetric, fun p ↦ by
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩,
   fun p a b ↦ (TauCeti.WithMetric.inner_def p a b).symm⟩
private theorem isLocalRiemannianIsometry_toWithMetric :
    TauCeti.IsLocalRiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (TauCeti.WithMetric.toWithMetric warpedConeMetric : PosReal × Sphere3 → ConeManifold) :=
  ⟨TauCeti.WithMetric.contMDiff_toWithMetric, fun q ↦ by
    rw [TauCeti.WithMetric.mfderiv_toWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩,
   fun q a b ↦ by
     rw [TauCeti.WithMetric.inner_def, TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
       TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]; rfl⟩
private def coneTangentCast (p : ConeManifold) :
    TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p ≃L[ℝ]
      TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) (p.ofWithMetric : PosReal × Sphere3) :=
  { toLinearMap := mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (TauCeti.WithMetric.ofWithMetric : ConeManifold → PosReal × Sphere3) p
    invFun := mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (TauCeti.WithMetric.toWithMetric warpedConeMetric : PosReal × Sphere3 → ConeManifold)
      p.ofWithMetric
    left_inv := TauCeti.WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric p
    right_inv := TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric p.ofWithMetric
    continuous_toFun := ContinuousLinearMap.continuous _
    continuous_invFun := ContinuousLinearMap.continuous _ }
private def coneProdEquiv (p : ConeManifold) :
    TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p ≃L[ℝ]
      TangentSpace 𝓘(ℝ, ℝ) p.ofWithMetric.1 × TangentSpace (𝓡 3) p.ofWithMetric.2 :=
  (coneTangentCast p).trans
    (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) (p.ofWithMetric : PosReal × Sphere3))
private lemma coneProdEquiv_ofWithMetric (p : ConeManifold)
    (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) p.ofWithMetric v = coneProdEquiv p v :=
  congrArg (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) p.ofWithMetric)
    (TauCeti.WithMetric.mfderiv_ofWithMetric_apply p v).symm
private lemma coneManifold_inner (p : ConeManifold)
    (v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    inner ℝ v w =
      posRealTangentEquiv p.ofWithMetric.1 (coneProdEquiv p v).1 *
          posRealTangentEquiv p.ofWithMetric.1 (coneProdEquiv p w).1 +
        (2 * (p.ofWithMetric.1 : ℝ)) ^ 2 * inner ℝ (coneProdEquiv p v).2 (coneProdEquiv p w).2 := by
  rw [TauCeti.WithMetric.inner_def]
  change warpedConeMetric.inner p.ofWithMetric (coneTangentCast p v) (coneTangentCast p w) = _
  rw [warpedConeMetric_inner, RCLike.inner_apply, conj_trivial, mul_comm,
    ← posRealTangentEquiv_eq_cast, ← posRealTangentEquiv_eq_cast]; rfl
private def conePhi (p : ConeManifold) :
    TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p →ₗ[ℝ] TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p :=
  (coneProdEquiv p).symm.toLinearMap.comp
    ((LinearMap.prodMap 0 ((stdSphereFPK 1).φ p.ofWithMetric.2)).comp
      (coneProdEquiv p).toLinearMap)
private lemma conePhi_apply (p : ConeManifold) (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    coneProdEquiv p (conePhi p v) =
      (0, (stdSphereFPK 1).φ p.ofWithMetric.2 (coneProdEquiv p v).2) := by simp [conePhi]
private def coneXi (p : ConeManifold) (i : Fin 2) : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p :=
  if i = 0 then (coneProdEquiv p).symm (posRealUnitVec p.ofWithMetric.1, 0)
  else (coneProdEquiv p).symm
    (0, (2 * (p.ofWithMetric.1 : ℝ))⁻¹ • (stdSphereFPK 1).ξ 0 p.ofWithMetric.2)
private lemma coneXi_zero (p : ConeManifold) :
    coneProdEquiv p (coneXi p 0) = (posRealUnitVec p.ofWithMetric.1, 0) := by
  simp only [coneXi, ↓reduceIte, ContinuousLinearEquiv.apply_symm_apply]
private lemma coneXi_one (p : ConeManifold) :
    coneProdEquiv p (coneXi p 1) =
      (0, (2 * (p.ofWithMetric.1 : ℝ))⁻¹ • (stdSphereFPK 1).ξ 0 p.ofWithMetric.2) := by
  simp only [coneXi, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
    ContinuousLinearEquiv.apply_symm_apply]
private def coneEta (p : ConeManifold) (i : Fin 2) :
    Module.Dual ℝ (TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :=
  if i = 0 then
    (posRealTangentEquiv p.ofWithMetric.1).toLinearMap.comp
      ((LinearMap.fst ℝ (TangentSpace 𝓘(ℝ, ℝ) p.ofWithMetric.1)
          (TangentSpace (𝓡 3) p.ofWithMetric.2)).comp (coneProdEquiv p).toLinearEquiv.toLinearMap)
  else
    (2 * (p.ofWithMetric.1 : ℝ)) • (((stdSphereFPK 1).η 0 p.ofWithMetric.2).comp
      ((LinearMap.snd ℝ (TangentSpace 𝓘(ℝ, ℝ) p.ofWithMetric.1)
          (TangentSpace (𝓡 3) p.ofWithMetric.2)).comp (coneProdEquiv p).toLinearEquiv.toLinearMap))
private lemma coneEta_zero (p : ConeManifold) (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    coneEta p 0 v = posRealTangentEquiv p.ofWithMetric.1 (coneProdEquiv p v).1 := rfl
private lemma coneEta_one (p : ConeManifold) (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    coneEta p 1 v =
      2 * (p.ofWithMetric.1 : ℝ) * (stdSphereFPK 1).η 0 p.ofWithMetric.2 (coneProdEquiv p v).2 :=
  rfl

private theorem contMDiff_coneXi (i : Fin 2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)).tangent ∞
      (T% fun p : ConeManifold ↦ coneXi p i) := by
  have hof := isLocalRiemannianIsometry_ofWithMetric
  rcases fin2_cases i with rfl | rfl
  · have hprod := contMDiff_prodVectorField contMDiff_posRealUnitVec
      (contMDiff_zeroSection ℝ (TangentSpace (𝓡 3)) :
        ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (T% (0 : Π q : Sphere3, TangentSpace (𝓡 3) q)))
    have hpull : VectorField.mpullback (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
        (TauCeti.WithMetric.ofWithMetric : ConeManifold → PosReal × Sphere3)
        (prodVectorField posRealUnitVec (0 : Π q : Sphere3, TangentSpace (𝓡 3) q)) =
        fun p ↦ coneXi p 0 := by
      funext p; apply hof.mfderiv_injective p; rw [hof.mfderiv_apply_mpullback]
      apply (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) p.ofWithMetric).injective
      rw [tangentSpaceProdEquiv_prodVectorField]; exact (coneXi_zero p).symm
    exact (hof.contMDiff_mpullback hprod).congr fun p ↦
      congrArg (TotalSpace.mk' (ℝ × EuclideanSpace ℝ (Fin 3)) p) (congrFun hpull p).symm
  · have hprod := contMDiff_prodVectorField
      (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ)) :
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞ (T% (0 : Π t : PosReal, TangentSpace 𝓘(ℝ, ℝ) t)))
      ((stdSphereFPK 1).contMDiff_ξ' 0)
    have hpull : VectorField.mpullback (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
        (TauCeti.WithMetric.ofWithMetric : ConeManifold → PosReal × Sphere3)
        (prodVectorField (0 : Π t : PosReal, TangentSpace 𝓘(ℝ, ℝ) t) ((stdSphereFPK 1).ξ 0)) =
        fun p ↦ (coneProdEquiv p).symm (0, (stdSphereFPK 1).ξ 0 p.ofWithMetric.2) := by
      funext p; apply hof.mfderiv_injective p; rw [hof.mfderiv_apply_mpullback]
      apply (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) p.ofWithMetric).injective
      rw [tangentSpaceProdEquiv_prodVectorField]; exact ((coneProdEquiv p).apply_symm_apply _).symm
    have hbase := (hof.contMDiff_mpullback hprod).congr fun p ↦
      congrArg (TotalSpace.mk' (ℝ × EuclideanSpace ℝ (Fin 3)) p) (congrFun hpull p).symm
    have hwt : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
        (fun p : ConeManifold ↦ (2 * (p.ofWithMetric.1 : ℝ))⁻¹) :=
      (contMDiff_coneWarp.comp (contMDiff_fst.comp
        TauCeti.WithMetric.contMDiff_ofWithMetric)).inv₀ fun p ↦ coneWarp_ne_zero p.ofWithMetric.1
    refine (hwt.smul_section hbase).congr fun p ↦ congrArg
      (TotalSpace.mk' (ℝ × EuclideanSpace ℝ (Fin 3)) p) ((coneProdEquiv p).injective ?_)
    rw [coneXi_one]
    change (0, _) = coneProdEquiv p ((2 * (p.ofWithMetric.1 : ℝ))⁻¹ •
      (coneProdEquiv p).symm (0, (stdSphereFPK 1).ξ 0 p.ofWithMetric.2))
    rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, Prod.smul_mk, smul_zero]

private theorem contMDiff_conePhi_apply
    {X : Π p : ConeManifold, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)).tangent ∞ (T% X)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)).tangent ∞
      (T% fun p : ConeManifold ↦ conePhi p (X p)) := by
  let S3 := stdSphereFPK 1
  let Y : Π y : PosReal × Sphere3, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) y :=
    VectorField.mpullback (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (TauCeti.WithMetric.toWithMetric warpedConeMetric) X
  have hA : ContMDiff (𝓡 3)
      ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) ∞
      (fun q : Sphere3 ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        q (S3.φ q).toContinuousLinearMap) :=
    (TauCeti.Manifold.contMDiff_hom_iff
      (A := fun q : Sphere3 ↦ (S3.φ q).toContinuousLinearMap)).2
      fun _ hW ↦ by simpa only [LinearMap.coe_toContinuousLinearMap'] using S3.contMDiff_φ_apply' hW
  have hY2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3).tangent ∞
      (fun y : PosReal × Sphere3 ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) y.2
        (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) y (Y y)).2) :=
    (contMDiff_snd.comp ((contMDiff_equivTangentBundleProd (I := 𝓘(ℝ, ℝ)) (M := PosReal)
      (I' := 𝓡 3) (M' := Sphere3)).comp
      (isLocalRiemannianIsometry_toWithMetric.contMDiff_mpullback hX))).congr
      fun y ↦ by dsimp only [Y]; simp [equivTangentBundleProd_apply]
  let B (y : PosReal × Sphere3) : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) y :=
    (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) y).symm
      (0, S3.φ y.2 (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) y (Y y)).2)
  have hZ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)).tangent ∞ (T% B) := by
    refine ((contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := PosReal)
      (I' := 𝓡 3) (M' := Sphere3)).comp
      ((contMDiff_tangentBundle_mk_zero contMDiff_fst : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3))
        𝓘(ℝ, ℝ).tangent ∞ fun y : PosReal × Sphere3 ↦ TotalSpace.mk' ℝ y.1
        (0 : TangentSpace 𝓘(ℝ, ℝ) y.1)).prodMk
        ((hA.comp contMDiff_snd).clm_bundle_apply hY2))).congr fun ⟨y₁, y₂⟩ ↦ ?_
    simp only [equivTangentBundleProd, Equiv.coe_fn_symm_mk, B]
    rw [tangentSpaceProdEquiv_symm_apply]; rfl
  have hpull : VectorField.mpullback (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (TauCeti.WithMetric.ofWithMetric : ConeManifold → PosReal × Sphere3) B =
      fun p ↦ conePhi p (X p) := by
    funext p; apply isLocalRiemannianIsometry_ofWithMetric.mfderiv_injective p
    rw [isLocalRiemannianIsometry_ofWithMetric.mfderiv_apply_mpullback]
    have hYp : Y p.ofWithMetric = coneTangentCast p (X p) := by
      have h1 := isLocalRiemannianIsometry_toWithMetric.mfderiv_apply_mpullback X p.ofWithMetric
      change (coneTangentCast p).symm (Y p.ofWithMetric) =
        X (TauCeti.WithMetric.toWithMetric warpedConeMetric p.ofWithMetric) at h1
      rw [TauCeti.WithMetric.toWithMetric_ofWithMetric] at h1
      exact (coneTangentCast p).symm.injective (by simpa using h1)
    apply (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) p.ofWithMetric).injective
    change tangentSpaceProdEquiv _ (B p.ofWithMetric) = coneProdEquiv p (conePhi p (X p))
    rw [conePhi_apply]; simp only [B, ContinuousLinearEquiv.apply_symm_apply, hYp]; rfl
  exact (isLocalRiemannianIsometry_ofWithMetric.contMDiff_mpullback hZ).congr fun p ↦
    congrArg (TotalSpace.mk' (ℝ × EuclideanSpace ℝ (Fin 3)) p) (congrFun hpull p).symm

private lemma curvatureTensor_coneProd_hvv (p : PosReal × Sphere3)
    (a : TangentSpace 𝓘(ℝ, ℝ) p.1) (b c : TangentSpace (𝓡 3) p.2) :
    (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3)) (PosReal × Sphere3)).curvatureTensor p
      ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) p).symm (a, 0))
      ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) p).symm (0, b))
      ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) p).symm (0, c)) = 0 := by
  let e := tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) p
  refine ext_inner_right ℝ fun z ↦ ?_
  have hz : z = e.symm ((e z).1, 0) + e.symm (0, (e z).2) := e.injective <| by
    rw [map_add, e.apply_symm_apply, e.apply_symm_apply, Prod.mk_add_mk, add_zero, zero_add]
  have h1 := isWarpedProduct_coneProd.inner_curvatureTensor_horizontal_vertical_vertical_horizontal
    contMDiff_coneWarp p a (e z).1 b c
  rw [hessian_coneWarp] at h1
  have hmc := isMetricCompatible_leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3)) (M := PosReal × Sphere3)
  have ht := torsion_leviCivitaConnection_eq_zero (𝓘(ℝ, ℝ).prod (𝓡 3)) (M := PosReal × Sphere3)
  have h2 := hmc.inner_curvatureTensor_swap_pairs ht p
    (e.symm (a, 0)) (e.symm (0, b)) (e.symm (0, c)) (e.symm (0, (e z).2))
  have hvvh : (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3)) (PosReal × Sphere3)).curvatureTensor p
      (e.symm (0, c)) (e.symm (0, (e z).2)) (e.symm (a, 0)) = 0 := by
    dsimp only [e]; simp only [tangentSpaceProdEquiv_symm_apply]
    exact isWarpedProduct_coneProd.curvatureTensor_vertical_vertical_horizontal
      (contMDiff_coneWarp.of_le (by simp)) p (coneWarp_ne_zero p.1) c (e z).2 a
  dsimp only [e] at h1 h2 hvvh hz
  rw [hz, inner_add_right, h1, h2, hvvh, inner_zero_left, inner_zero_left]; ring
private lemma trilinear_split_add {V : Type*} [AddCommGroup V] [Module ℝ V]
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) (u₁ u₂ v₁ v₂ w₁ w₂ : V) (h111 : R u₁ v₁ w₁ = 0)
    (h112 : R u₁ v₁ w₂ = 0) (h121 : R u₁ v₂ w₁ = 0) (h122 : R u₁ v₂ w₂ = 0)
    (h211 : R u₂ v₁ w₁ = 0) (h212 : R u₂ v₁ w₂ = 0) (h221 : R u₂ v₂ w₁ = 0) :
    R (u₁ + u₂) (v₁ + v₂) (w₁ + w₂) = R u₂ v₂ w₂ := by
  simp only [map_add, LinearMap.add_apply, h111, h112, h121, h122, h211, h212, h221,
    add_zero, zero_add]
private lemma curvatureTensor_coneProd_vvv (p : PosReal × Sphere3)
    (u₂ v₂ w₂ : TangentSpace (𝓡 3) p.2) :
    tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) p
        ((leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3)) (PosReal × Sphere3)).curvatureTensor p
          ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) p).symm (0, u₂))
          ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) p).symm (0, v₂))
          ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) p).symm (0, w₂))) =
      (0, (-3 : ℝ) • (inner ℝ v₂ w₂ • u₂ - inner ℝ u₂ w₂ • v₂)) := by
  rw [isWarpedProduct_coneProd.tangentSpaceProdEquiv_curvatureTensor_vertical
      contMDiff_coneWarp p, TauCeti.curvatureTensor_sphere, norm_sq_mgradient_coneWarp]
  congr 1; module
private theorem cone_curvatureTensor_eq (p : ConeManifold)
    (u v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    coneProdEquiv p
        ((leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3)) ConeManifold).curvatureTensor p u v w) =
      (0, (-3 : ℝ) •
        (inner ℝ (coneProdEquiv p v).2 (coneProdEquiv p w).2 • (coneProdEquiv p u).2 -
          inner ℝ (coneProdEquiv p u).2 (coneProdEquiv p w).2 • (coneProdEquiv p v).2)) := by
  have hwarp := isWarpedProduct_coneProd
  let e := tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) (p.ofWithMetric : PosReal × Sphere3)
  let T₁ := TangentSpace 𝓘(ℝ, ℝ) p.ofWithMetric.1; let T₂ := TangentSpace (𝓡 3) p.ofWithMetric.2
  let u₁ := (coneProdEquiv p u).1; let u₂ := (coneProdEquiv p u).2
  let v₁ := (coneProdEquiv p v).1; let v₂ := (coneProdEquiv p v).2
  let w₁ := (coneProdEquiv p w).1; let w₂ := (coneProdEquiv p w).2
  let Rprod := (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3)) (PosReal × Sphere3)).curvatureTensor
    p.ofWithMetric
  have hnat : coneProdEquiv p
      ((leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3)) ConeManifold).curvatureTensor p u v w) =
      e (Rprod (e.symm (u₁, u₂)) (e.symm (v₁, v₂)) (e.symm (w₁, w₂))) := by
    have hm := isLocalRiemannianIsometry_ofWithMetric.mfderiv_curvatureTensor p u v w
    simp only [TauCeti.WithMetric.mfderiv_ofWithMetric_apply] at hm
    have hc (x : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
        x = e.symm ((coneProdEquiv p x).1, (coneProdEquiv p x).2) := by
      rw [← coneProdEquiv_ofWithMetric]; exact (e.symm_apply_apply x).symm
    rw [← coneProdEquiv_ofWithMetric, hm]; conv_lhs => rw [hc u, hc v, hc w]
  have hsplit (a : T₁) (b : T₂) : e.symm (a, b) = e.symm (a, 0) + e.symm (0, b) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have anti (x y z) : Rprod x y z = -Rprod y x z := by
    rw [(leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3)) (PosReal × Sphere3)).curvatureTensor_antisymm,
      LinearMap.neg_apply]
  have hR_hhh (a b c : T₁) : Rprod (e.symm (a, 0)) (e.symm (b, 0)) (e.symm (c, 0)) = 0 := by
    apply e.injective
    rw [hwarp.tangentSpaceProdEquiv_curvatureTensor_horizontal
        (contMDiff_coneWarp.mdifferentiable (by simp)) p.ofWithMetric a b c,
      (leviCivitaConnection 𝓘(ℝ, ℝ) PosReal).curvatureTensor_eq_zero_of_finrank_le_one
        p.ofWithMetric.1 (by rw [TauCeti.finrank_tangentSpace, Module.finrank_self])]
    simp only [LinearMap.zero_apply, map_zero]; rfl
  have hR_hhv (a b : T₁) (c : T₂) : Rprod (e.symm (a, 0)) (e.symm (b, 0)) (e.symm (0, c)) = 0 := by
    dsimp only [Rprod, e]; simp only [tangentSpaceProdEquiv_symm_apply]
    exact hwarp.curvatureTensor_horizontal_horizontal_vertical
      (contMDiff_coneWarp.of_le (by simp)) p.ofWithMetric (coneWarp_ne_zero p.ofWithMetric.1)
      a b c
  have hR_vvh (a b : T₂) (c : T₁) : Rprod (e.symm (0, a)) (e.symm (0, b)) (e.symm (c, 0)) = 0 := by
    dsimp only [Rprod, e]; simp only [tangentSpaceProdEquiv_symm_apply]
    exact hwarp.curvatureTensor_vertical_vertical_horizontal
      (contMDiff_coneWarp.of_le (by simp)) p.ofWithMetric (coneWarp_ne_zero p.ofWithMetric.1)
      a b c
  have hR_hvh (a c : T₁) (b : T₂) : Rprod (e.symm (a, 0)) (e.symm (0, b)) (e.symm (c, 0)) = 0 := by
    apply e.injective
    rw [hwarp.tangentSpaceProdEquiv_curvatureTensor_horizontal_vertical_horizontal
        contMDiff_coneWarp p.ofWithMetric a c b, hessian_coneWarp]
    simp only [zero_div, zero_smul, map_zero]; rfl
  have hR_vhh (a c : T₁) (b : T₂) : Rprod (e.symm (0, b)) (e.symm (a, 0)) (e.symm (c, 0)) = 0 := by
    rw [anti, hR_hvh, neg_zero]
  have hR_hvv (a : T₁) (b c : T₂) : Rprod (e.symm (a, 0)) (e.symm (0, b)) (e.symm (0, c)) = 0 :=
    curvatureTensor_coneProd_hvv p.ofWithMetric a b c
  have hR_vhv (a : T₁) (b c : T₂) : Rprod (e.symm (0, b)) (e.symm (a, 0)) (e.symm (0, c)) = 0 := by
    rw [anti, hR_hvv, neg_zero]
  rw [hnat, hsplit u₁ u₂, hsplit v₁ v₂, hsplit w₁ w₂, trilinear_split_add Rprod _ _ _ _ _ _
    (hR_hhh u₁ v₁ w₁) (hR_hhv u₁ v₁ w₂) (hR_hvh u₁ w₁ v₂) (hR_hvv u₁ v₂ w₂)
    (hR_vhh v₁ w₁ u₂) (hR_vhv v₁ u₂ w₂) (hR_vvh u₂ v₂ w₁)]
  exact curvatureTensor_coneProd_vvv p.ofWithMetric u₂ v₂ w₂
private theorem ricciTensor_coneProd (p : PosReal × Sphere3)
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3)) (PosReal × Sphere3)).ricciTensor p u v =
      -6 * inner ℝ (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) p u).2
        (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) p v).2 := by
  rw [isWarpedProduct_coneProd.ricciTensor_eq contMDiff_coneWarp p u v,
    (leviCivitaConnection 𝓘(ℝ, ℝ) PosReal).ricciTensor_eq_zero_of_finrank_le_one p.1 (by simp),
    LinearMap.zero_apply, hessian_coneWarp, laplaceBeltrami_coneWarp, norm_sq_mgradient_coneWarp,
    TauCeti.ricciTensor_sphere, finrank_euclideanSpace_fin]; norm_num; ring
private theorem cone_ricciTensor_eq_neg_six (p : ConeManifold)
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3)) ConeManifold).ricciTensor p u v =
      -6 * inner ℝ (coneProdEquiv p u).2 (coneProdEquiv p v).2 := by
  have hric := isLocalRiemannianIsometry_ofWithMetric.ricciTensor_mfderiv p u v
  change (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3)) (PosReal × Sphere3)).ricciTensor
      p.ofWithMetric (coneTangentCast p u) (coneTangentCast p v) = _ at hric
  rw [ricciTensor_coneProd] at hric; exact hric.symm

private lemma ricciTensor_coneProd_symm (p : PosReal × Sphere3)
    (a b : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3)) (PosReal × Sphere3)).ricciTensor p a b =
      (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3)) (PosReal × Sphere3)).ricciTensor p b a := by
  rw [ricciTensor_coneProd, ricciTensor_coneProd, real_inner_comm]
private lemma ricciTensor_coneProd_covDeriv (p : PosReal × Sphere3)
    (u w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p)
    {V₁ : Π y : PosReal, TangentSpace 𝓘(ℝ, ℝ) y}
    {V₂ : Π y : Sphere3, TangentSpace (𝓡 3) y}
    (hV₁ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent (T% V₁) p.1)
    (hV₂ : MDifferentiableAt (𝓡 3) (𝓡 3).tangent (T% V₂) p.2) :
    (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3)) (PosReal × Sphere3)).ricciTensor p
        ((leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3)) (PosReal × Sphere3))
          (prodVectorField (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) V₁ V₂) p u) w =
      -6 * (inner ℝ (leviCivitaConnection (𝓡 3) Sphere3 V₂ p.2 (tangentSpaceProdEquiv p u).2)
          (tangentSpaceProdEquiv p w).2 +
        (posRealTangentEquiv p.1 (tangentSpaceProdEquiv p u).1 / (p.1 : ℝ)) *
          inner ℝ (V₂ p.2) (tangentSpaceProdEquiv p w).2 +
        (posRealTangentEquiv p.1 (V₁ p.1) / (p.1 : ℝ)) *
          inner ℝ (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p w).2) := by
  have hcw := contMDiff_coneWarp.mdifferentiableAt (x := p.1) (n := ∞) (by simp)
  have hdiv (x : ℝ) : 2 * x / (2 * (p.1 : ℝ)) = x / (p.1 : ℝ) := by
    have ht : (p.1 : ℝ) ≠ 0 := p.1.2.ne'; field_simp [ht]
  rw [ricciTensor_coneProd,
    isWarpedProduct_coneProd.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
      hcw hV₁ hV₂ u]
  simp only [mvfderiv_coneWarp_apply, coneWarp_def, inner_add_left, real_inner_smul_left, hdiv]
private lemma derivRicci_alg (t u₁ v₁ w₁ ivw iuw iuv A B : ℝ) :
    -6 * (A + B) - -6 * (A + u₁ / t * ivw + v₁ / t * iuw) -
        -6 * (B + u₁ / t * ivw + w₁ / t * iuv) =
      2 * (-(1 / t) * u₁) * (-6 * ivw) + (-(1 / t) * v₁) * (-6 * iuw) +
        (-(1 / t) * w₁) * (-6 * iuv) := by ring
private theorem derivRicciTensor_coneProd (p : PosReal × Sphere3)
    (u v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3)) (PosReal × Sphere3)).derivRicciTensor p v w u =
      2 * (-(1 / (p.1 : ℝ)) *
          posRealTangentEquiv p.1 (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) p u).1) *
          (-6 * inner ℝ (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) p v).2
            (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) p w).2) +
        (-(1 / (p.1 : ℝ)) *
          posRealTangentEquiv p.1 (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) p v).1) *
          (-6 * inner ℝ (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) p u).2
            (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) p w).2) +
        (-(1 / (p.1 : ℝ)) *
          posRealTangentEquiv p.1 (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) p w).1) *
          (-6 * inner ℝ (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) p u).2
            (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) p v).2) := by
  let e := tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) p
  let R₁ := leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3)) (PosReal × Sphere3)
  obtain ⟨U₂, _, hU₂p⟩ := exists_contMDiff_section_eq (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e u).2
  obtain ⟨V₁, hV₁, hV₁p⟩ := exists_contMDiff_section_eq 𝓘(ℝ, ℝ) ℝ ∞ (e v).1
  obtain ⟨V₂, hV₂, hV₂p⟩ := exists_contMDiff_section_eq (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e v).2
  obtain ⟨W₁, hW₁, hW₁p⟩ := exists_contMDiff_section_eq 𝓘(ℝ, ℝ) ℝ ∞ (e w).1
  obtain ⟨W₂, hW₂, hW₂p⟩ := exists_contMDiff_section_eq (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w).2
  have hVp : prodVectorField (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) V₁ V₂ p = v :=
    e.injective <| by rw [tangentSpaceProdEquiv_prodVectorField, hV₁p, hV₂p]
  have hWp : prodVectorField (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) W₁ W₂ p = w :=
    e.injective <| by rw [tangentSpaceProdEquiv_prodVectorField, hW₁p, hW₂p]
  dsimp only [e] at hU₂p hV₁p hV₂p hW₁p hW₂p
  have hdrv := R₁.derivRicciTensor_apply
    ((contMDiff_prodVectorField hV₁ hV₂).contMDiffAt.mdifferentiableAt (by simp))
    ((contMDiff_prodVectorField hW₁ hW₂).contMDiffAt.mdifferentiableAt (by simp)) u
  rw [hVp, hWp] at hdrv
  have hfn : (fun y : PosReal × Sphere3 ↦ R₁.ricciTensor y
      (prodVectorField (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) V₁ V₂ y)
      (prodVectorField (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) W₁ W₂ y)) =
      (fun q : Sphere3 ↦ (-6 : ℝ) * inner ℝ (V₂ q) (W₂ q)) ∘ Prod.snd := by
    funext y; simp only [R₁, Function.comp_apply, ricciTensor_coneProd,
      tangentSpaceProdEquiv_prodVectorField]
  have hV₂md := hV₂.mdifferentiable (by simp) p.2
  have hW₂md := hW₂.mdifferentiable (by simp) p.2
  have hd1 : mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun y : PosReal × Sphere3 ↦ R₁.ricciTensor y
        (prodVectorField (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) V₁ V₂ y)
        (prodVectorField (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) W₁ W₂ y)) p u =
      -6 * (inner ℝ (leviCivitaConnection (𝓡 3) Sphere3 V₂ p.2 (e u).2) (e w).2 +
        inner ℝ (leviCivitaConnection (𝓡 3) Sphere3 W₂ p.2 (e u).2) (e v).2) := by
    rw [hfn, TauCeti.mvfderiv_comp_snd_apply,
      show u.2 = (e u).2 from (tangentSpaceProdEquiv_apply p u).symm ▸ rfl]
    change mvfderiv (𝓡 3) ((-6 : ℝ) • fun q : Sphere3 ↦ inner ℝ (V₂ q) (W₂ q)) p.2 (e u).2 = _
    rw [TauCeti.mvfderiv_const_smul_field _ p.2 (-6 : ℝ), smul_apply, smul_eq_mul, ← hU₂p,
      (isMetricCompatible_leviCivitaConnection (I := 𝓡 3) (M := Sphere3)).mvfderiv_inner_eq
        U₂ hV₂md hW₂md]; dsimp only [e]
    rw [hU₂p, hV₂p, hW₂p, real_inner_comm _ ((tangentSpaceProdEquiv p v).2)]
  have hricV := ricciTensor_coneProd_covDeriv p u w (hV₁.mdifferentiable (by simp) p.1) hV₂md
  have hricW := (ricciTensor_coneProd_symm p v _).trans
    (ricciTensor_coneProd_covDeriv p u v (hW₁.mdifferentiable (by simp) p.1) hW₂md)
  rw [hV₁p, hV₂p] at hricV
  rw [hW₁p, hW₂p,
    real_inner_comm ((tangentSpaceProdEquiv p v).2) ((tangentSpaceProdEquiv p w).2)] at hricW
  dsimp only [R₁, e] at hdrv hd1; rw [hdrv, hd1, hricV, hricW]
  exact derivRicci_alg (p.1 : ℝ) (posRealTangentEquiv p.1 (e u).1)
    (posRealTangentEquiv p.1 (e v).1) (posRealTangentEquiv p.1 (e w).1)
    (inner ℝ (e v).2 (e w).2) (inner ℝ (e u).2 (e w).2) (inner ℝ (e u).2 (e v).2) _ _

private theorem cone_derivRicciTensor_eq (p : ConeManifold)
    (u v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3)) ConeManifold).derivRicciTensor p v w u =
      2 * (-(1 / (p.ofWithMetric.1 : ℝ)) *
          posRealTangentEquiv p.ofWithMetric.1 (coneProdEquiv p u).1) *
          (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3)) ConeManifold).ricciTensor p v w +
        (-(1 / (p.ofWithMetric.1 : ℝ)) *
          posRealTangentEquiv p.ofWithMetric.1 (coneProdEquiv p v).1) *
          (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3)) ConeManifold).ricciTensor p u w +
        (-(1 / (p.ofWithMetric.1 : ℝ)) *
          posRealTangentEquiv p.ofWithMetric.1 (coneProdEquiv p w).1) *
          (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3)) ConeManifold).ricciTensor p u v := by
  have hdrv := isLocalRiemannianIsometry_ofWithMetric.derivRicciTensor_mfderiv p v w u
  change (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3)) (PosReal × Sphere3)).derivRicciTensor
      p.ofWithMetric (coneTangentCast p v) (coneTangentCast p w) (coneTangentCast p u) = _ at hdrv
  rw [derivRicciTensor_coneProd] at hdrv
  rw [← hdrv, cone_ricciTensor_eq_neg_six, cone_ricciTensor_eq_neg_six,
    cone_ricciTensor_eq_neg_six]; rfl
private lemma cone_eta_xi (p : ConeManifold) (i j : Fin 2) :
    coneEta p i (coneXi p j) = if i = j then 1 else 0 := by
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
  · rw [coneEta_zero, coneXi_zero]; dsimp only
    rw [posRealUnitVec, (posRealTangentEquiv _).apply_symm_apply]; simp
  · rw [coneEta_zero, coneXi_one, map_zero]; simp
  · rw [coneEta_one, coneXi_zero, map_zero, mul_zero]; simp
  · rw [coneEta_one, coneXi_one, map_smul, smul_eq_mul, (stdSphereFPK 1).η_ξ]; simp
    have ht := p.ofWithMetric.1.2.ne'; field_simp [ht]
private lemma cone_phi_apply_phi (p : ConeManifold) (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    conePhi p (conePhi p v) = -v + ∑ i : Fin 2, coneEta p i v • coneXi p i := by
  apply (coneProdEquiv p).injective
  rw [Fin.sum_univ_two (fun i ↦ coneEta p i v • coneXi p i), conePhi_apply, conePhi_apply,
    (stdSphereFPK 1).φ_apply_φ, Fin.sum_univ_one]
  simp only [map_add, map_neg, map_smul, coneEta_zero, coneEta_one, coneXi_zero, coneXi_one,
    Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add]
  apply Prod.ext
  · rw [Prod.fst_add, Prod.fst_neg, smul_posRealUnitVec_eq, neg_add_cancel]
  · rw [Prod.snd_add]; have ht : (p.ofWithMetric.1 : ℝ) ≠ 0 := p.ofWithMetric.1.2.ne'
    change _ = -(coneProdEquiv p v).2 +
      (2 * (p.ofWithMetric.1 : ℝ) * (stdSphereFPK 1).η 0 p.ofWithMetric.2 (coneProdEquiv p v).2) •
        ((2 * (p.ofWithMetric.1 : ℝ))⁻¹ • (stdSphereFPK 1).ξ 0 p.ofWithMetric.2)
    rw [smul_smul]; field_simp [ht]
private lemma cone_phi_xi (p : ConeManifold) (i : Fin 2) : conePhi p (coneXi p i) = 0 := by
  apply (coneProdEquiv p).injective; rcases fin2_cases i with rfl | rfl
  · rw [conePhi_apply, coneXi_zero, map_zero, map_zero]; rfl
  · rw [conePhi_apply, coneXi_one, map_smul, (stdSphereFPK 1).φ_ξ, smul_zero, map_zero]; rfl
private lemma cone_inner_phi_phi (p : ConeManifold)
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    inner ℝ (conePhi p u) (conePhi p v) =
      inner ℝ u v - ∑ i : Fin 2, coneEta p i u * coneEta p i v := by
  rw [coneManifold_inner, coneManifold_inner, conePhi_apply, conePhi_apply, map_zero, zero_mul,
    zero_add, (stdSphereFPK 1).inner_φ_φ, Fin.sum_univ_one, Fin.sum_univ_two, coneEta_zero,
    coneEta_zero, coneEta_one, coneEta_one]; ring
end ConeHelpers

section SpaceFormAndStructure
attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- The canonical rank-`2` smooth metric `f.pk`-structure on `(0, ∞) ×_{2t} S³`. -/
def coneFPK : MetricFPKStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) ConeManifold 2 where
  toPointwise p :=
    { φ := conePhi p, ξ := coneXi p, η := coneEta p, η_ξ := cone_eta_xi p,
      φ_apply_φ := cone_phi_apply_phi p, φ_ξ := cone_phi_xi p,
      inner_φ_φ := cone_inner_phi_phi p }
  contMDiff_ξ := contMDiff_coneXi
  contMDiff_φ_apply _ hX := contMDiff_conePhi_apply hX

/-- Component evaluation of `coneFPK.φ`. -/
theorem coneFPK_φ (p : ConeManifold) (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) p.ofWithMetric (coneFPK.φ p v) =
      (0, (stdSphereFPK 1).φ p.ofWithMetric.2
        (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) p.ofWithMetric v).2) := by
  rw [coneProdEquiv_ofWithMetric, MetricFPKStructure.φ_def]; exact (conePhi_apply p v).trans
    (congrArg (fun z ↦ (0, (stdSphereFPK 1).φ p.ofWithMetric.2 z))
      (congrArg Prod.snd (coneProdEquiv_ofWithMetric p v).symm))

/-- Component evaluation of `coneFPK.ξ 0`. -/
theorem coneFPK_ξ_zero (p : ConeManifold) :
    tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) p.ofWithMetric (coneFPK.ξ 0 p) =
      ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.ofWithMetric.1).symm
        ((NormedSpace.fromTangentSpace (p.ofWithMetric.1 : ℝ)).symm 1), 0) := by
  rw [coneProdEquiv_ofWithMetric, MetricFPKStructure.ξ_def]; change coneProdEquiv p (coneXi p 0) = _
  rw [coneXi_zero, posRealUnitVec, posRealTangentEquiv_def, ContinuousLinearEquiv.symm_trans_apply]

/-- Component evaluation of `coneFPK.ξ 1`. -/
theorem coneFPK_ξ_one (p : ConeManifold) :
    tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) p.ofWithMetric (coneFPK.ξ 1 p) =
      (0, (2 * (p.ofWithMetric.1 : ℝ))⁻¹ • (stdSphereFPK 1).ξ 0 p.ofWithMetric.2) := by
  rw [coneProdEquiv_ofWithMetric, MetricFPKStructure.ξ_def]; exact coneXi_one p
private lemma coneEta_zero_eq (p : ConeManifold) (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    coneFPK.η 0 p v = posRealTangentEquiv p.ofWithMetric.1 (coneProdEquiv p v).1 := by
  rw [MetricFPKStructure.η_def]; exact coneEta_zero p v
private lemma coneEta_one_eq (p : ConeManifold) (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    coneFPK.η 1 p v =
      2 * (p.ofWithMetric.1 : ℝ) * (stdSphereFPK 1).η 0 p.ofWithMetric.2 (coneProdEquiv p v).2 := by
  rw [MetricFPKStructure.η_def]; exact coneEta_one p v

/-- Evaluation of `coneFPK.η 0`. -/
theorem coneFPK_η_zero (p : ConeManifold) (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    coneFPK.η 0 p v =
      NormedSpace.fromTangentSpace (p.ofWithMetric.1 : ℝ)
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.ofWithMetric.1
          (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) p.ofWithMetric v).1) := by
  rw [coneEta_zero_eq, congrArg Prod.fst (coneProdEquiv_ofWithMetric p v).symm,
    posRealTangentEquiv_def]; rfl

/-- Evaluation of `coneFPK.η 1`. -/
theorem coneFPK_η_one (p : ConeManifold) (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    coneFPK.η 1 p v =
      2 * (p.ofWithMetric.1 : ℝ) * (stdSphereFPK 1).η 0 p.ofWithMetric.2
        (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) p.ofWithMetric v).2 := by
  rw [coneEta_one_eq, congrArg Prod.snd (coneProdEquiv_ofWithMetric p v).symm]

/-- The first generalized `f.pk`-space form structure function `F₁(t, q) = -3 / (4 t²)`. -/
def coneF₁ (p : ConeManifold) : ℝ := -(3 : ℝ) / (4 * (p.ofWithMetric.1 : ℝ) ^ 2)

/-- Unfolding lemma for `coneF₁`. -/
theorem coneF₁_def (p : ConeManifold) :
    coneF₁ p = -(3 : ℝ) / (4 * (p.ofWithMetric.1 : ℝ) ^ 2) := by rw [coneF₁]

/-- The second generalized `f.pk`-space form structure function `F₂ = 0`. -/
def coneF₂ (_ : ConeManifold) : ℝ := 0

/-- Unfolding lemma for `coneF₂`. -/
theorem coneF₂_def (p : ConeManifold) : coneF₂ p = 0 := by rw [coneF₂]

/-- The `2 × 2` structure matrix `F` on `ConeManifold`, with `F 1 1 = -3 / (4 t²)` and all other
entries `0`. -/
def coneF (i j : Fin 2) (p : ConeManifold) : ℝ :=
  if i = 1 ∧ j = 1 then -(3 : ℝ) / (4 * (p.ofWithMetric.1 : ℝ) ^ 2) else 0

/-- Unfolding lemma for `coneF`. -/
theorem coneF_def (i j : Fin 2) (p : ConeManifold) :
    coneF i j p = if i = 1 ∧ j = 1 then -(3 : ℝ) / (4 * (p.ofWithMetric.1 : ℝ) ^ 2) else 0 := by
  rw [coneF]

/-- The matrix coefficient `coneF 1 1 p` is nonzero everywhere on `ConeManifold`. -/
theorem coneF_1_1_ne_zero (p : ConeManifold) : coneF 1 1 p ≠ 0 := by
  rw [coneF_def]; simp only [and_self, ↓reduceIte, neg_div, ne_eq, neg_eq_zero]
  exact div_ne_zero three_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 p.ofWithMetric.1.2.ne'))

private theorem contMDiff_negThreeDivFourTSq :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      (fun p : ConeManifold ↦ -(3 : ℝ) * (4 * (p.ofWithMetric.1 : ℝ) ^ 2)⁻¹) := by
  have hr : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      (fun p : ConeManifold ↦ (p.ofWithMetric.1 : ℝ)) :=
    contMDiff_subtype_val.comp (contMDiff_fst.comp TauCeti.WithMetric.contMDiff_ofWithMetric)
  exact (contMDiff_const (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (c := -(3 : ℝ))).mul
    ((contMDiff_const.mul (hr.pow 2)).inv₀ fun p ↦
      mul_ne_zero (by norm_num) (pow_ne_zero 2 p.ofWithMetric.1.2.ne'))

/-- The warped cone `(0, ∞) ×_{2t} S³` is a generalized `f.pk`-space form of rank `s = 2`
(`n = 1`) with `F₁(t, q) = -3 / (4 t²)`, `F₂ = 0`, `F 1 1 (t, q) = -3 / (4 t²)`, and all
remaining `F i j = 0`. -/
theorem cone_isGeneralizedFPKSpaceForm :
    IsGeneralizedFPKSpaceForm coneFPK coneF₁ coneF₂ coneF where
  contMDiff_F₁ := contMDiff_negThreeDivFourTSq.congr fun p ↦ by rw [coneF₁_def, div_eq_mul_inv]
  contMDiff_F₂ := contMDiff_const.congr fun p ↦ coneF₂_def p
  contMDiff_F i j := by
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · exact (contMDiff_const (c := (0 : ℝ))).congr fun p ↦ by simp [coneF_def]
    · exact (contMDiff_const (c := (0 : ℝ))).congr fun p ↦ by simp [coneF_def]
    · exact (contMDiff_const (c := (0 : ℝ))).congr fun p ↦ by simp [coneF_def]
    · exact contMDiff_negThreeDivFourTSq.congr fun p ↦ by simp [coneF_def, div_eq_mul_inv]
  curvatureTensor_eq p u v w := by
    apply (coneProdEquiv p).injective; rw [cone_curvatureTensor_eq]
    let t : ℝ := p.ofWithMetric.1; have ht : t ≠ 0 := p.ofWithMetric.1.2.ne'
    let S3 := stdSphereFPK 1
    have hφ (z : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) : coneProdEquiv p (coneFPK.φ p z) =
        (0, S3.φ p.ofWithMetric.2 (coneProdEquiv p z).2) := by
      rw [MetricFPKStructure.φ_def]; exact conePhi_apply p z
    have hφ2 (z : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
        coneProdEquiv p (coneFPK.φ p (coneFPK.φ p z)) = (0, -(coneProdEquiv p z).2 +
          S3.η 0 p.ofWithMetric.2 (coneProdEquiv p z).2 • S3.ξ 0 p.ofWithMetric.2) := by
      rw [hφ, hφ, S3.φ_apply_φ, Fin.sum_univ_one]
    have hξ1 : coneProdEquiv p (coneFPK.ξ 1 p) = (0, (2 * t)⁻¹ • S3.ξ 0 p.ofWithMetric.2) := by
      rw [MetricFPKStructure.ξ_def]; exact coneXi_one p
    have hinner_φ (a b : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
        inner ℝ (coneFPK.φ p a) (coneFPK.φ p b) = 4 * t ^ 2 *
          (inner ℝ (coneProdEquiv p a).2 (coneProdEquiv p b).2 -
            S3.η 0 p.ofWithMetric.2 (coneProdEquiv p a).2 *
              S3.η 0 p.ofWithMetric.2 (coneProdEquiv p b).2) := by
      rw [coneManifold_inner, hφ, hφ, map_zero, zero_mul, zero_add, S3.inner_φ_φ,
        Fin.sum_univ_one]; ring
    have hF (i j : Fin 2) (h : ¬(i = 1 ∧ j = 1)) : coneF i j p = 0 := by simp [coneF_def, h]
    have hF11 : coneF 1 1 p = -(3 : ℝ) / (4 * t ^ 2) := by simp [coneF_def, t]
    simp only [coneF₁_def, coneF₂_def, Fin.sum_univ_two, hF 0 0 (by decide), hF 0 1 (by decide),
      hF 1 0 (by decide), hF11, zero_smul, add_zero, zero_add, map_add, map_sub, map_smul, hφ2,
      hξ1, coneEta_one_eq, hinner_φ, Prod.smul_mk, smul_zero, Prod.mk_sub_mk, sub_zero,
      Prod.mk_add_mk]
    refine Prod.ext rfl ?_
    let ηu := S3.η 0 p.ofWithMetric.2 (coneProdEquiv p u).2
    let ηv := S3.η 0 p.ofWithMetric.2 (coneProdEquiv p v).2
    let ηw := S3.η 0 p.ofWithMetric.2 (coneProdEquiv p w).2
    let iu := inner ℝ (coneProdEquiv p u).2 (coneProdEquiv p w).2
    let iv := inner ℝ (coneProdEquiv p v).2 (coneProdEquiv p w).2
    let u₂ := (coneProdEquiv p u).2; let v₂ := (coneProdEquiv p v).2
    let ξS := S3.ξ 0 p.ofWithMetric.2; let c : ℝ := 4 * t ^ 2
    have hmul_η (a b : ℝ) : 2 * t * a * (2 * t * b) = c * (a * b) := by dsimp [c]; ring
    have hmul_ξ : (c * (iv - ηv * ηw) * (2 * t * ηu) - c * (iu - ηu * ηw) * (2 * t * ηv)) •
        ((2 * t)⁻¹ • ξS) = (c * ((iv - ηv * ηw) * ηu - (iu - ηu * ηw) * ηv)) • ξS := by
      rw [smul_smul]; congr 1; dsimp [c]; field_simp [ht]
    have hc_cancel (x : ℝ) (z : TangentSpace (𝓡 3) p.ofWithMetric.2) :
        (-(3 : ℝ) / c) • ((c * x) • z) = (-3 * x) • z := by
      rw [smul_smul]; congr 1; dsimp [c]; field_simp [ht]
    change (-3 : ℝ) • (iv • u₂ - iu • v₂) =
      (-(3 : ℝ) / c) • ((c * (iu - ηu * ηw)) • (-v₂ + ηv • ξS) -
        (c * (iv - ηv * ηw)) • (-u₂ + ηu • ξS)) + (-(3 : ℝ) / c) •
        ((2 * t * ηu * (2 * t * ηw)) • (-v₂ + ηv • ξS) - (2 * t * ηv * (2 * t * ηw)) •
          (-u₂ + ηu • ξS) + (c * (iv - ηv * ηw) * (2 * t * ηu) -
            c * (iu - ηu * ηw) * (2 * t * ηv)) • ((2 * t)⁻¹ • ξS))
    rw [hmul_ξ, hmul_η ηu ηw, hmul_η ηv ηw]
    simp only [smul_add, smul_sub, smul_neg, hc_cancel]; module
end SpaceFormAndStructure

/-! ### 3. Ricci Tensor, Pseudo-Ricci-Symmetry, and Refutation of Corollary 3.12 -/

section RicciAndRefutation
attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- Explicit Ricci tensor formula on the warped cone `(0, ∞) ×_{2t} S³`:
`Ric_p(u, v) = -(3 / (2 t²)) * (⟪u, v⟫ - η₀(u) η₀(v)) = -6 ⟪u₂, v₂⟫_{S³}`. -/
theorem cone_ricciTensor_eq (p : ConeManifold) (u v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3)) ConeManifold).ricciTensor p u v =
      -(3 / (2 * (p.ofWithMetric.1 : ℝ) ^ 2)) *
        (inner ℝ u v - coneFPK.η 0 p u * coneFPK.η 0 p v) := by
  rw [cone_ricciTensor_eq_neg_six, coneManifold_inner, coneEta_zero_eq, coneEta_zero_eq]
  have ht : (p.ofWithMetric.1 : ℝ) ≠ 0 := p.ofWithMetric.1.2.ne'; field_simp [ht]; ring

/-- The nowhere-vanishing associated `1`-form `α(a ∂_t, v) = -a / t` on `ConeManifold`. -/
def coneAlpha (p : ConeManifold) : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p →L[ℝ] ℝ :=
  (-(1 / (p.ofWithMetric.1 : ℝ))) •
    ((posRealTangentEquiv p.ofWithMetric.1).toContinuousLinearMap.comp
      ((ContinuousLinearMap.fst ℝ (TangentSpace 𝓘(ℝ, ℝ) p.ofWithMetric.1)
          (TangentSpace (𝓡 3) p.ofWithMetric.2)).comp
        (coneProdEquiv p).toContinuousLinearMap))

/-- Evaluation of `coneAlpha` in terms of `coneFPK.η 0`. -/
theorem coneAlpha_apply (p : ConeManifold) (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    coneAlpha p v = -(1 / (p.ofWithMetric.1 : ℝ)) * coneFPK.η 0 p v := by rw [coneEta_zero_eq]; rfl

/-- `coneAlpha` is nonzero at every point of `ConeManifold`. -/
theorem coneAlpha_ne_zero (p : ConeManifold) : coneAlpha p ≠ 0 := by
  intro h0
  have hv := congrArg (fun f : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p →L[ℝ] ℝ ↦
    f (coneFPK.ξ 0 p)) h0
  rw [zero_apply, coneAlpha_apply, coneFPK.η_ξ] at hv
  simp only [↓reduceIte, mul_one, neg_eq_zero, one_div, inv_eq_zero] at hv
  exact p.ofWithMetric.1.2.ne' hv

/-- The warped cone `(0, ∞) ×_{2t} S³` is **pseudo-Ricci-symmetric** with associated
nowhere-vanishing `1`-form `coneAlpha`. -/
theorem cone_isPseudoRicciSymmetric :
    IsPseudoRicciSymmetric (𝓘(ℝ, ℝ).prod (𝓡 3)) ConeManifold coneAlpha := by
  rw [isPseudoRicciSymmetric_iff]
  let p₀ : ConeManifold := TauCeti.WithMetric.toWithMetric warpedConeMetric
    (⟨1, zero_lt_one⟩, ⟨EuclideanSpace.single (0 : Fin 4) (1 : ℝ), by simp [PiLp.norm_single]⟩)
  have hdimS : Module.finrank ℝ (TangentSpace (𝓡 3) p₀.ofWithMetric.2) = 3 := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 3) p₀.ofWithMetric.2)
  let i₀ : Fin (Module.finrank ℝ (TangentSpace (𝓡 3) p₀.ofWithMetric.2)) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℝ (TangentSpace (𝓡 3) p₀.ofWithMetric.2)) := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁]
  let e₀ : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p₀ := (coneProdEquiv p₀).symm (0, b i₀)
  let e₁ : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p₀ := (coneProdEquiv p₀).symm (0, b i₁)
  have hb0 : (coneProdEquiv p₀ e₀).2 = b i₀ := by simp [e₀]
  have hb1 : (coneProdEquiv p₀ e₁).2 = b i₁ := by simp [e₁]
  refine ⟨⟨p₀, ?_⟩, ⟨p₀, ?_⟩, ⟨p₀, coneAlpha_ne_zero p₀⟩, ?_⟩
  · intro hR0
    have htan := congrArg (coneProdEquiv p₀) (congrArg (fun R ↦ R e₀ e₁ e₁) hR0)
    rw [LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply, cone_curvatureTensor_eq,
      map_zero] at htan
    simp only [hb0, hb1, b.inner_eq_one, b.inner_eq_zero hne, one_smul, zero_smul, sub_zero] at htan
    have hnorm := congrArg (fun x ↦ ‖x.2‖) htan
    rw [Prod.snd_zero, norm_smul, b.norm_eq_one, norm_zero] at hnorm; norm_num at hnorm
  · intro hRic0
    have hval := congrArg (fun Ric ↦ Ric e₀ e₀) hRic0
    rw [cone_ricciTensor_eq_neg_six, hb0, b.inner_eq_one, LinearMap.zero_apply,
      LinearMap.zero_apply] at hval; norm_num at hval
  · rw [satisfiesPseudoRicciSymmEq_iff]
    intro p u v w; rw [cone_derivRicciTensor_eq]; simp only [coneAlpha_apply, coneEta_zero_eq]

/-- By Arslan–Deszcz–Ezentaş–Murathan–Özgür (2001, Theorem 2.2), `ConeManifold` cannot have
harmonic curvature (`div R = 0`). -/
theorem cone_not_hasHarmonicCurvature :
    ¬ TauCeti.Manifold.HasHarmonicCurvature (𝓘(ℝ, ℝ).prod (𝓡 3)) ConeManifold :=
  fun hharm ↦
    not_isPseudoRicciSymmetric_of_hasHarmonicCurvature_of_forall_ne_zero
      hharm coneAlpha_ne_zero cone_isPseudoRicciSymmetric

/-- **Refutation of Corollary 3.12 (`arXiv:2010.05548v1`, `main.tex:310-315`) without `div R = 0`**:
the smooth connected `4`-dimensional warped cone `(0, ∞) ×_{2t} S³` satisfies every remaining
hypothesis of Corollary 3.12 (`IsGeneralizedFPKSpaceForm` of rank `s = 2` with `F 1 1 p ≠ 0`,
and `IsPseudoRicciSymmetric` with `coneAlpha p ≠ 0`), while `¬ HasHarmonicCurvature` and
`∃ p, ricciTensor p ≠ 0`. -/
theorem cor_3_12_counterexample_without_harmonic_curvature :
    ConnectedSpace ConeManifold ∧
      IsGeneralizedFPKSpaceForm coneFPK coneF₁ coneF₂ coneF ∧
      (∀ p : ConeManifold, coneF 1 1 p ≠ 0) ∧
      IsPseudoRicciSymmetric (𝓘(ℝ, ℝ).prod (𝓡 3)) ConeManifold coneAlpha ∧
      ¬ TauCeti.Manifold.HasHarmonicCurvature (𝓘(ℝ, ℝ).prod (𝓡 3)) ConeManifold ∧
      (∃ p : ConeManifold,
        (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 3)) ConeManifold).ricciTensor p ≠ 0) :=
  ⟨connectedSpace_coneManifold, cone_isGeneralizedFPKSpaceForm, coneF_1_1_ne_zero,
   cone_isPseudoRicciSymmetric, cone_not_hasHarmonicCurvature,
   ((isPseudoRicciSymmetric_iff (𝓘(ℝ, ℝ).prod (𝓡 3)) ConeManifold coneAlpha).mp
     cone_isPseudoRicciSymmetric).2.1⟩

end RicciAndRefutation
end Papers.arxiv_2010_05548
end
