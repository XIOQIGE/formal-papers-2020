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

public import Papers.arxiv_2005_02322.Defs
public import PaperLib.Geometry.Contact.AlmostKenmotsuNullity
public import PaperLib.Geometry.DifferentialGeometry.RicciYamabeSoliton
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.LinearAlgebra.CrossProduct
import PaperLib.Geometry.Riemannian.KillingFlow
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.Riemannian.WarpedProd
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.WarpedProd
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# Warped-Sphere Kenmotsu Counterexample `ℝ ×_{e^t} S²` (`arXiv:2005.02322`)

Constructs the `3`-dimensional warped product `ℝ ×_{e^t} S²` (`WarpedSphereSpace`) with its
canonical smooth Kenmotsu (`(-1, 0)`-nullity, hence `(-1, -2)'`-nullity with `h = h' = 0`)
structure `warpedSphereKenmotsuStructure` and establishes source-note counterexamples for Dibakar
Dey, *"Almost Kenmotsu metric as Ricci-Yamabe soliton"* (`arXiv:2005.02322v1`), under standard
Lean axioms:

1. **Section 4 scalar curvature** (`main.tex` line 467): `r(t, x) = 2 e^{-2t} - 6`, so at `t = 0`
   it equals `-4 ≠ -6 = -2n(2n + 1)` (`n = 1`), refuting `r = -2n(2n + 1)`.
2. **Theorem 3.3 and Corollary 3.7(1) without `h' ≠ 0`** (`main.tex` lines 227, 411):
   `V(t, x) = -e^{-2t} ξ(t, x) = grad((1/2) e^{-2t})` is a steady proper `(3, -2)`-RYS/GRYS with
   `2λ - β r = 4 e^{-2t} - 12 ≠ -12 = 4nkα`, `k = -1 ≠ -2`, `V` not a constant multiple of `ξ`,
   and `ℝ ×_{e^t} S²` not locally isometric to `ℍ²(-4) × ℝ¹` (`r = -8`).

## Main declarations
- `Papers.«arxiv-2005.02322».warpedSphereMetric`, `WarpedSphereSpace`,
  `warpedSphereTangentEquiv`
- `Papers.«arxiv-2005.02322».warpedSphereKenmotsuStructure`, `isKenmotsu_warpedSphere`,
  `isKappaMuAlmostKenmotsu_warpedSphere`, `isKappaMuPrimeAlmostKenmotsu_warpedSphere`
- `Papers.«arxiv-2005.02322».scalarCurvature_warpedSphere`, `exists_scalarCurvature_ne_neg_six`
- `Papers.«arxiv-2005.02322».warpedSphereSolitonField`, `isRicciYamabeSoliton_warpedSphere`,
  `not_isLocallyIsometricToHypNegFourProdEuclidean_warpedSphere`,
  `warpedSphere_theorem3_3_and_cor3_7_without_hPrime`
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Matrix Metric Module Set
open TopologicalSpace VectorField TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2005_02322

private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)
private abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private abbrev M₀ : Type := ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private abbrev eProd (p : M₀) :
    TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p ≃L[ℝ]
      TangentSpace 𝓘(ℝ, ℝ) p.1 × TangentSpace (𝓡 2) p.2 :=
  tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) p

private lemma exp_neg_two_mul_exp_sq (t : ℝ) : Real.exp (-2 * t) * Real.exp t ^ 2 = 1 := by
  rw [← Real.exp_nat_mul]; push_cast; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero

/-! ### 1. Warped-Sphere Metric `ℝ ×_{e^t} S²` and Isometry Transport -/

section MetricAndSpace

/-- The smooth warped-product Riemannian metric `dt² + e^{2t} g_{S²}` on `ℝ × S²`. -/
@[expose] def warpedSphereMetric :
    ContMDiffRiemannianMetric (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (ℝ × EuclideanSpace ℝ (Fin 2))
      (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p) :=
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  ((riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top).warpedProdTangentSpace
    Real.exp (Real.contDiff_exp (n := ∞)).contMDiff Real.exp_ne_zero
    ((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).ofLE (m := ∞) le_top)

/-- Unfolding lemma for `warpedSphereMetric`. -/
theorem warpedSphereMetric_def :
    warpedSphereMetric =
      let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
        ⟨finrank_euclideanSpace_fin⟩
      ((riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top).warpedProdTangentSpace
        Real.exp (Real.contDiff_exp (n := ∞)).contMDiff Real.exp_ne_zero
        ((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).ofLE
          (m := ∞) le_top) := rfl

/-- Inner-product evaluation formula for `warpedSphereMetric`. -/
@[simp]
theorem warpedSphereMetric_inner (p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    warpedSphereMetric.inner p v w =
      inner ℝ (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 +
        Real.exp p.1 ^ 2 *
          inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 := by
  dsimp only
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  rw [warpedSphereMetric_def, Bundle.ContMDiffRiemannianMetric.warpedProdTangentSpace_inner,
    Bundle.ContMDiffRiemannianMetric.ofLE_inner, Bundle.ContMDiffRiemannianMetric.ofLE_inner]
  rfl

/-- The warped sphere manifold `ℝ ×_{e^t} S²`, equipped globally with `warpedSphereMetric`. -/
abbrev WarpedSphereSpace : Type := WithMetric warpedSphereMetric

/-- `WarpedSphereSpace` is Hausdorff because it is homeomorphic to `ℝ × S²`. -/
instance instT2SpaceWarpedSphereSpace : T2Space WarpedSphereSpace :=
  (WithMetric.homeomorph warpedSphereMetric).isEmbedding.t2Space

/-- Canonical tangent-space splitting of `WarpedSphereSpace` into `T_t ℝ × T_x S²`, transported
through `mfderiv ... WithMetric.ofWithMetric`. -/
def warpedSphereTangentEquiv (p : WarpedSphereSpace) :
    TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p ≃L[ℝ]
      TangentSpace 𝓘(ℝ, ℝ) p.ofWithMetric.1 × TangentSpace (𝓡 2) p.ofWithMetric.2 where
  toFun v := tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) p.ofWithMetric
    (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) WithMetric.ofWithMetric p v)
  invFun v := mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2))
    (WithMetric.toWithMetric warpedSphereMetric) p.ofWithMetric
    ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) p.ofWithMetric).symm v)
  left_inv v := by
    dsimp only
    rw [ContinuousLinearEquiv.symm_apply_apply,
      WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric]
  right_inv v := by
    dsimp only
    rw [WithMetric.mfderiv_ofWithMetric_apply, WithMetric.mfderiv_toWithMetric_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  map_add' _ _ := by simp only [map_add]
  map_smul' _ _ := by simp only [map_smul, RingHom.id_apply]
  continuous_toFun := (eProd p.ofWithMetric).continuous.comp (ContinuousLinearMap.continuous _)
  continuous_invFun :=
    (ContinuousLinearMap.continuous _).comp (eProd p.ofWithMetric).symm.continuous

/-- Evaluation formula for `warpedSphereTangentEquiv`. -/
theorem warpedSphereTangentEquiv_apply (p : WarpedSphereSpace)
    (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p) :
    warpedSphereTangentEquiv p v =
      tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) p.ofWithMetric
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) WithMetric.ofWithMetric p v) := by
  dsimp [warpedSphereTangentEquiv]

private abbrev eWS := warpedSphereTangentEquiv

private def withMetricRiemannianIsometryLocal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    RiemannianIsometry I I (WithMetric g) M :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  { toDiffeomorph := WithMetric.diffeomorph g ∞
    inner_mfderiv' := fun x v w ↦ by
      rw [show ⇑(WithMetric.diffeomorph g ∞) = WithMetric.ofWithMetric from
        WithMetric.coe_diffeomorph ∞, WithMetric.inner_def]; rfl }

private theorem isWarpedProduct_warpedSphere :
    let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    let _ : RiemannianBundle (fun p : M₀ ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p) :=
      ⟨warpedSphereMetric.toRiemannianMetric⟩
    IsWarpedProduct 𝓘(ℝ, ℝ) (𝓡 2) S2 Real.exp := by
  intro _ _; exact ⟨fun p v w ↦ warpedSphereMetric_inner p v w⟩

private theorem inner_warpedSphereSpace (p : WarpedSphereSpace)
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p) :
    let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    inner ℝ u v =
      inner ℝ (eWS p u).1 (eWS p v).1 +
        Real.exp p.ofWithMetric.1 ^ 2 * inner ℝ (eWS p u).2 (eWS p v).2 := by
  dsimp only; rw [WithMetric.inner_def]; exact warpedSphereMetric_inner p.ofWithMetric _ _

private lemma isLocalRiemannianIsometry_ofWithMetric :
    let _ : RiemannianBundle (fun q : M₀ ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) q) :=
      ⟨warpedSphereMetric.toRiemannianMetric⟩
    IsLocalRiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2))
      (WithMetric.ofWithMetric : WarpedSphereSpace → M₀) := by
  intro _
  have h := (withMetricRiemannianIsometryLocal warpedSphereMetric).isLocalRiemannianIsometry
  rwa [show ⇑(withMetricRiemannianIsometryLocal warpedSphereMetric) = WithMetric.ofWithMetric from
    WithMetric.coe_diffeomorph ∞] at h

private lemma mpullback_ofWithMetric_apply
    (Y : Π q : M₀, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) q) (p : WarpedSphereSpace) :
    mpullback (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) WithMetric.ofWithMetric Y p =
      Y p.ofWithMetric := by
  rw [VectorField.mpullback_apply, WithMetric.mfderiv_ofWithMetric]
  exact congrArg (fun L : (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin 2)) ↦
    L (Y p.ofWithMetric)) ContinuousLinearMap.inverse_id

end MetricAndSpace

/-! ### 2. Complex Structure `J` on `S²` via Cross Product and Smooth Height Gradients -/

section SphereComplexStructure

private def crossR3Lin (a : R3) : R3 →ₗ[ℝ] R3 where
  toFun b := WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp)
  map_add' b₁ b₂ := (WithLp.equiv 2 (Fin 3 → ℝ)).injective <| by
    simp only [WithLp.equiv_apply, WithLp.ofLp_add]; exact map_add _ _ _
  map_smul' c b := (WithLp.equiv 2 (Fin 3 → ℝ)).injective <| by
    simp only [WithLp.equiv_apply, WithLp.ofLp_smul, RingHom.id_apply]; exact map_smul _ _ _

private def crossR3 : R3 →L[ℝ] R3 →L[ℝ] R3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ (crossR3Lin a).toContinuousLinearMap
      map_add' := fun a₁ a₂ ↦ ContinuousLinearMap.ext fun b ↦
        (WithLp.equiv 2 (Fin 3 → ℝ)).injective <| by
          simp only [LinearMap.coe_toContinuousLinearMap', add_apply, crossR3Lin,
            LinearMap.coe_mk, AddHom.coe_mk, WithLp.equiv_apply, WithLp.ofLp_add, map_add,
            LinearMap.add_apply]
      map_smul' := fun c a ↦ ContinuousLinearMap.ext fun b ↦
        (WithLp.equiv 2 (Fin 3 → ℝ)).injective <| by
          simp only [LinearMap.coe_toContinuousLinearMap', smul_apply, crossR3Lin,
            LinearMap.coe_mk, AddHom.coe_mk, WithLp.equiv_apply, WithLp.ofLp_smul,
            RingHom.id_apply, map_smul, LinearMap.smul_apply] }

private lemma crossR3_apply_ofLp (a b : R3) : (crossR3 a b).ofLp = a.ofLp ⨯₃ b.ofLp := by
  simp [crossR3, crossR3Lin]

private lemma inner_r3_eq_dotProduct (a b : R3) : inner ℝ a b = a.ofLp ⬝ᵥ b.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm]

private lemma sphere_dot_self (x : S2) : (x : R3).ofLp ⬝ᵥ (x : R3).ofLp = 1 := by
  rw [← inner_r3_eq_dotProduct, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]

private lemma inner_crossR3_self_left (a b : R3) : inner ℝ a (crossR3 a b) = 0 := by
  rw [inner_r3_eq_dotProduct, crossR3_apply_ofLp, dot_self_cross]

private lemma crossR3_crossR3_of_orthogonal (x : S2) {w : R3} (hw : inner ℝ (x : R3) w = 0) :
    crossR3 (x : R3) (crossR3 (x : R3) w) = -w := by
  have hxw : (x : R3).ofLp ⬝ᵥ w.ofLp = 0 := by rwa [← inner_r3_eq_dotProduct]
  apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
  simp only [WithLp.equiv_apply, crossR3_apply_ofLp, cross_cross_eq_smul_sub_smul', hxw,
    sphere_dot_self x, zero_smul, one_smul, zero_sub, WithLp.ofLp_neg]

private lemma inner_crossR3_crossR3_of_orthogonal (x : S2) {u v : R3}
    (hu : inner ℝ (x : R3) u = 0) (hv : inner ℝ (x : R3) v = 0) :
    inner ℝ (crossR3 (x : R3) u) (crossR3 (x : R3) v) = inner ℝ u v := by
  have hxu : u.ofLp ⬝ᵥ (x : R3).ofLp = 0 := by
    rw [dotProduct_comm, ← inner_r3_eq_dotProduct]; exact hu
  have hxv : (x : R3).ofLp ⬝ᵥ v.ofLp = 0 := by rwa [← inner_r3_eq_dotProduct]
  simp only [inner_r3_eq_dotProduct, crossR3_apply_ofLp, cross_dot_cross, sphere_dot_self x, hxu,
    hxv, one_mul, mul_zero, sub_zero]

private lemma inner_crossR3_left_comm (x a b : R3) :
    inner ℝ (crossR3 x a) b = -inner ℝ a (crossR3 x b) := by
  simp only [inner_r3_eq_dotProduct, crossR3_apply_ofLp]
  rw [dotProduct_comm (x.ofLp ⨯₃ a.ofLp) b.ofLp, triple_product_permutation,
    triple_product_permutation, ← neg_cross, dotProduct_neg]

private lemma inner_crossR3_of_orthogonal_zero (x : S2) {a b w : R3}
    (ha : inner ℝ (x : R3) a = 0) (hb : inner ℝ (x : R3) b = 0) (hw : inner ℝ (x : R3) w = 0) :
    inner ℝ (crossR3 a b) w = 0 := by
  have hxa : (x : R3).ofLp ⬝ᵥ a.ofLp = 0 := by rwa [← inner_r3_eq_dotProduct]
  have hxb : (x : R3).ofLp ⬝ᵥ b.ofLp = 0 := by rwa [← inner_r3_eq_dotProduct]
  have hxw : (x : R3).ofLp ⬝ᵥ w.ofLp = 0 := by rwa [← inner_r3_eq_dotProduct]
  have hcross0 : (x : R3).ofLp ⨯₃ (a.ofLp ⨯₃ b.ofLp) = 0 := by
    simp [cross_cross_eq_smul_sub_smul', hxb, dotProduct_comm a.ofLp _, hxa]
  have h1 := cross_cross_eq_smul_sub_smul' (x : R3).ofLp (x : R3).ofLp (a.ofLp ⨯₃ b.ofLp)
  rw [hcross0, map_zero, sphere_dot_self x, one_smul] at h1
  have hab : a.ofLp ⨯₃ b.ofLp = ((x : R3).ofLp ⬝ᵥ (a.ofLp ⨯₃ b.ofLp)) • (x : R3).ofLp :=
    (sub_eq_zero.mp h1.symm).symm
  rw [inner_r3_eq_dotProduct, crossR3_apply_ofLp, hab, smul_dotProduct, smul_eq_mul, hxw, mul_zero]

private def sphereJ (x : S2) : TangentSpace (𝓡 2) x →ₗ[ℝ] TangentSpace (𝓡 2) x :=
  let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  { toFun := fun v ↦ (sphereTangentEquiv x).symm
      ⟨crossR3 (x : R3) (sphereTangentEquiv x v : R3),
        Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (inner_crossR3_self_left _ _)⟩
    map_add' := fun u v ↦ (sphereTangentEquiv x).injective <| Subtype.ext <| by
      simp only [LinearIsometryEquiv.apply_symm_apply, map_add, Submodule.coe_add]
    map_smul' := fun c v ↦ (sphereTangentEquiv x).injective <| Subtype.ext <| by
      simp only [LinearIsometryEquiv.apply_symm_apply, map_smul, SetLike.val_smul,
        RingHom.id_apply] }

private lemma mvfderiv_coe_sphereJ (x : S2) (v : TangentSpace (𝓡 2) x) :
    mvfderiv (𝓡 2) ((↑) : S2 → R3) x (sphereJ x v) =
      crossR3 (x : R3) (mvfderiv (𝓡 2) ((↑) : S2 → R3) x v) := by
  let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply,
    ← coe_sphereTangentEquiv_apply, ← coe_sphereTangentEquiv_apply]
  dsimp [sphereJ]; rw [LinearIsometryEquiv.apply_symm_apply]

private lemma sphereJ_sphereJ (x : S2) (v : TangentSpace (𝓡 2) x) :
    sphereJ x (sphereJ x v) = -v := by
  let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  apply injective_mvfderiv_subtypeVal_sphere x
  rw [mvfderiv_coe_sphereJ, mvfderiv_coe_sphereJ, map_neg,
    crossR3_crossR3_of_orthogonal x (inner_coe_mvfderiv_subtypeVal_sphere x v)]

private lemma inner_sphereJ_sphereJ (x : S2) (u v : TangentSpace (𝓡 2) x) :
    let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    inner ℝ (sphereJ x u) (sphereJ x v) = inner ℝ u v := by
  dsimp only
  let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [inner_tangentSpace_sphere, inner_tangentSpace_sphere, mvfderiv_coe_sphereJ,
    mvfderiv_coe_sphereJ]
  exact inner_crossR3_crossR3_of_orthogonal x
    (inner_coe_mvfderiv_subtypeVal_sphere x u) (inner_coe_mvfderiv_subtypeVal_sphere x v)

private lemma inner_sphereJ_left (x : S2) (u v : TangentSpace (𝓡 2) x) :
    let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    inner ℝ (sphereJ x u) v = -inner ℝ u (sphereJ x v) := by
  dsimp only
  have h := inner_sphereJ_sphereJ x u (sphereJ x v)
  rw [sphereJ_sphereJ, inner_neg_right] at h; linarith

private def sphereHeightGrad (k : Fin 3) (x : S2) : TangentSpace (𝓡 2) x :=
  let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  mgradient (𝓡 2) (fun q : S2 ↦ inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ k) (q : R3)) x

private lemma contMDiff_sphereHeightGrad (k : Fin 3) :
    ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun x : S2 ↦ (⟨x, sphereHeightGrad k x⟩ : TangentBundle (𝓡 2) S2)) := by
  let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact Manifold.contMDiff_mgradient (((innerSL ℝ (EuclideanSpace.basisFun (Fin 3) ℝ k)).contDiff
    |>.contMDiff.comp (contMDiff_coe_sphere (E := R3) (n := 2) (m := ω))).of_le le_top)

private lemma sphereTangent_eq_sum_heightGrad (x : S2) (w : TangentSpace (𝓡 2) x) :
    let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    w = ∑ k : Fin 3, inner ℝ (sphereHeightGrad k x) w • sphereHeightGrad k x := by
  dsimp only
  let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let u := mvfderiv (𝓡 2) ((↑) : S2 → R3) x w
  apply injective_mvfderiv_subtypeVal_sphere x
  rw [map_sum]
  have hsingle (k : Fin 3) : mvfderiv (𝓡 2) ((↑) : S2 → R3) x (sphereHeightGrad k x) =
      b k - inner ℝ (b k) (x : R3) • (x : R3) := mvfderiv_coe_mgradient_inner_coe_sphere _ x
  have hcoeff (k : Fin 3) : inner ℝ (sphereHeightGrad k x) w = inner ℝ u (b k) := by
    rw [sphereHeightGrad, Manifold.inner_mgradient, mvfderiv_inner_coe_sphere, real_inner_comm]
  simp_rw [map_smul, hsingle, hcoeff, smul_sub, Finset.sum_sub_distrib, smul_smul,
    ← Finset.sum_smul]
  have hrepr : ∑ k : Fin 3, inner ℝ u (b k) • b k = u := by
    conv_lhs => arg 2; ext k; rw [real_inner_comm]
    exact b.sum_repr' u
  rw [hrepr, b.sum_inner_mul_inner u (x : R3), real_inner_comm,
    inner_coe_mvfderiv_subtypeVal_sphere, zero_smul, sub_zero]

private lemma sphereJ_eq_sum_heightGrad (x : S2) (w : TangentSpace (𝓡 2) x) :
    let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    sphereJ x w = ∑ k : Fin 3,
      (∑ j : Fin 3, (crossR3 (EuclideanSpace.basisFun (Fin 3) ℝ k) (x : R3)).ofLp j *
        inner ℝ (sphereHeightGrad j x) w) • sphereHeightGrad k x := by
  dsimp only
  let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  conv_lhs => rw [sphereTangent_eq_sum_heightGrad x (sphereJ x w)]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (· • sphereHeightGrad k x) ?_
  have hj (j : Fin 3) :
      inner ℝ (sphereHeightGrad j x) w = (mvfderiv (𝓡 2) ((↑) : S2 → R3) x w).ofLp j := by
    rw [sphereHeightGrad, Manifold.inner_mgradient, mvfderiv_inner_coe_sphere,
      EuclideanSpace.basisFun_inner]
  simp_rw [hj]
  rw [sphereHeightGrad, Manifold.inner_mgradient, mvfderiv_inner_coe_sphere, mvfderiv_coe_sphereJ,
    inner_r3_eq_dotProduct, crossR3_apply_ofLp, triple_product_permutation,
    triple_product_permutation, dotProduct_comm]
  simp [dotProduct, crossR3_apply_ofLp]

private lemma contMDiff_sphereJ_apply {Y : Π x : S2, TangentSpace (𝓡 2) x}
    (hY : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun x : S2 ↦ (⟨x, Y x⟩ : TangentBundle (𝓡 2) S2))) :
    ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun x : S2 ↦ (⟨x, sphereJ x (Y x)⟩ : TangentBundle (𝓡 2) S2)) := by
  let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hcoe : ContMDiff (𝓡 2) 𝓘(ℝ, R3) ∞ (fun x : S2 ↦ (x : R3)) :=
    contMDiff_coe_sphere (E := R3) (n := 2) (m := ∞)
  let W : Fin 3 → Π x : S2, TangentSpace (𝓡 2) x := fun k x ↦
    (∑ j : Fin 3, (crossR3 (b k) (x : R3)).ofLp j * inner ℝ (sphereHeightGrad j x) (Y x)) •
      sphereHeightGrad k x
  have hW (k : Fin 3) : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun x ↦ (⟨x, W k x⟩ : TangentBundle (𝓡 2) S2)) :=
    (contMDiff_finsetSum fun j _ ↦
      (((EuclideanSpace.proj j).comp (crossR3 (b k))).contDiff.contMDiff.comp hcoe).mul
        (ContMDiff.inner_bundle (IB := 𝓡 2) (F := EuclideanSpace ℝ (Fin 2))
          (E := fun y : S2 ↦ TangentSpace (𝓡 2) y)
          (contMDiff_sphereHeightGrad j) hY)).smul_section (contMDiff_sphereHeightGrad k)
  exact (((hW 0).add_section (hW 1)).add_section (hW 2)).congr fun x ↦
    congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x)
      (by rw [sphereJ_eq_sum_heightGrad x (Y x), Fin.sum_univ_three]; rfl)

private lemma mvfderiv_crossR3_comp {F₁ F₂ : S2 → R3} {x : S2}
    (hF₁ : MDifferentiableAt (𝓡 2) 𝓘(ℝ, R3) F₁ x)
    (hF₂ : MDifferentiableAt (𝓡 2) 𝓘(ℝ, R3) F₂ x) (v : TangentSpace (𝓡 2) x) :
    mvfderiv (𝓡 2) (fun y ↦ crossR3 (F₁ y) (F₂ y)) x v =
      crossR3 (mvfderiv (𝓡 2) F₁ x v) (F₂ x) + crossR3 (F₁ x) (mvfderiv (𝓡 2) F₂ x v) := by
  have hk : MDifferentiableAt (𝓡 2) 𝓘(ℝ, R3 × R3) (fun y ↦ (F₁ y, F₂ y)) x :=
    hF₁.prodMk_space hF₂
  have hfst := (ContinuousLinearMap.fst ℝ R3 R3).mvfderiv_comp_apply hk v
  have hsnd := (ContinuousLinearMap.snd ℝ R3 R3).mvfderiv_comp_apply hk v
  have hc := mvfderiv_comp_apply_of_differentiableAt (φ := fun p : R3 × R3 ↦ crossR3 p.1 p.2)
    (g := fun y ↦ (F₁ y, F₂ y)) (crossR3.isBoundedBilinearMap.differentiableAt (F₁ x, F₂ x)) hk v
  rw [crossR3.isBoundedBilinearMap.fderiv, IsBoundedBilinearMap.deriv_apply] at hc
  simp only [Function.comp_def, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd'] at hfst hsnd hc
  rw [hc, hfst, hsnd, add_comm]

private lemma leviCivitaConnection_sphereJ_apply {x : S2}
    {Y : Π y : S2, TangentSpace (𝓡 2) y}
    (hY : MDifferentiableAt (𝓡 2) (𝓡 2).tangent
      (fun y : S2 ↦ (⟨y, Y y⟩ : TangentBundle (𝓡 2) S2)) x)
    (hJY : MDifferentiableAt (𝓡 2) (𝓡 2).tangent
      (fun y : S2 ↦ (⟨y, sphereJ y (Y y)⟩ : TangentBundle (𝓡 2) S2)) x)
    (u : TangentSpace (𝓡 2) x) :
    let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    leviCivitaConnection (𝓡 2) S2 (fun y ↦ sphereJ y (Y y)) x u =
      sphereJ x (leviCivitaConnection (𝓡 2) S2 Y x u) := by
  dsimp only
  let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let ι : S2 → R3 := (↑)
  have hι2 : ContMDiffAt (𝓡 2) 𝓘(ℝ, R3) 2 ι x := contMDiff_coe_sphere (m := 2) x
  have hU := FiberBundle.mdifferentiableAt_extend (𝓡 2) (EuclideanSpace ℝ (Fin 2)) u
  have hself : FiberBundle.extend (EuclideanSpace ℝ (Fin 2)) u x = u :=
    FiberBundle.extend_apply_self _ _
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [show u = FiberBundle.extend (EuclideanSpace ℝ (Fin 2)) u x from hself.symm]
  rw [(isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 2)).inner_apply_eq_inner_mvfderiv
      hι2 inner_tangentSpace_sphere hU hJY w, inner_sphereJ_left,
    (isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 2)).inner_apply_eq_inner_mvfderiv
      hι2 inner_tangentSpace_sphere hU hY (sphereJ x w)]
  simp only [FiberBundle.extend_apply_self]
  have heq : (fun y : S2 ↦ mvfderiv (𝓡 2) ι y (sphereJ y (Y y))) =
      fun y : S2 ↦ crossR3 (y : R3) (mvfderiv (𝓡 2) ι y (Y y)) :=
    funext fun y ↦ mvfderiv_coe_sphereJ y (Y y)
  have hι1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, R3) ι x :=
    (contMDiff_coe_sphere (m := 1) x).mdifferentiableAt one_ne_zero
  rw [heq, mvfderiv_crossR3_comp hι1 (TauCeti.mdifferentiableAt_mvfderiv_apply hι2 (by simp) hY) u,
    inner_add_left, inner_crossR3_of_orthogonal_zero x (inner_coe_mvfderiv_subtypeVal_sphere x u)
    (inner_coe_mvfderiv_subtypeVal_sphere x (Y x)) (inner_coe_mvfderiv_subtypeVal_sphere x w),
    zero_add, inner_crossR3_left_comm, ← mvfderiv_coe_sphereJ]

end SphereComplexStructure

/-! ### 3. Almost Contact Metric Structure on `WarpedSphereSpace` and Kenmotsu Proof -/

section AlmostContactAndKenmotsu

private def xiWS (p : WarpedSphereSpace) : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p :=
  (eWS p).symm ((NormedSpace.fromTangentSpace p.ofWithMetric.1).symm 1, 0)

private def etaWS (p : WarpedSphereSpace) :
    Module.Dual ℝ (TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p) where
  toFun v := NormedSpace.fromTangentSpace p.ofWithMetric.1 (eWS p v).1
  map_add' _ _ := by simp only [map_add, Prod.fst_add]
  map_smul' _ _ := by simp [map_smul]

private def phiWS (p : WarpedSphereSpace) :
    TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p →ₗ[ℝ] TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p where
  toFun v := (eWS p).symm (0, sphereJ p.ofWithMetric.2 (eWS p v).2)
  map_add' _ _ := (eWS p).injective <| by
    simp only [map_add, ContinuousLinearEquiv.apply_symm_apply, Prod.snd_add, Prod.mk_add_mk,
      add_zero]
  map_smul' c v := (eWS p).injective <| by
    simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply, RingHom.id_apply]
    exact Prod.ext (smul_zero c).symm (map_smul (sphereJ _) c (eWS p v).2)

private def liftWS (w : ℝ → ℝ) (Z : Π y : S2, TangentSpace (𝓡 2) y) :
    Π p : WarpedSphereSpace, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p :=
  fun p ↦ (eWS p).symm
    ((NormedSpace.fromTangentSpace p.ofWithMetric.1).symm (w p.ofWithMetric.1), Z p.ofWithMetric.2)

private lemma liftWS_eq_mpullback (w : ℝ → ℝ) (Z : Π y : S2, TangentSpace (𝓡 2) y) :
    liftWS w Z = mpullback (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) WithMetric.ofWithMetric
      (prodVectorField (fun t : ℝ ↦ (NormedSpace.fromTangentSpace t).symm (w t)) Z) := by
  funext p
  rw [mpullback_ofWithMetric_apply, liftWS]
  apply (eProd p.ofWithMetric).injective
  have he : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) WithMetric.ofWithMetric p
      ((eWS p).symm ((NormedSpace.fromTangentSpace p.ofWithMetric.1).symm (w p.ofWithMetric.1),
        Z p.ofWithMetric.2)) =
      (eProd p.ofWithMetric).symm
        ((NormedSpace.fromTangentSpace p.ofWithMetric.1).symm (w p.ofWithMetric.1),
          Z p.ofWithMetric.2) := by
    apply (eProd p.ofWithMetric).injective
    rw [← warpedSphereTangentEquiv_apply, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [WithMetric.mfderiv_ofWithMetric_apply] at he
  rw [he, tangentSpaceProdEquiv_prodVectorField, ContinuousLinearEquiv.apply_symm_apply]

private lemma contMDiff_liftWS {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    {Z : Π y : S2, TangentSpace (𝓡 2) y}
    (hZ : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun y : S2 ↦ (⟨y, Z y⟩ : TangentBundle (𝓡 2) S2))) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)).tangent ∞
      (fun p : WarpedSphereSpace ↦
        (⟨p, liftWS w Z p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod (𝓡 2)) WarpedSphereSpace)) := by
  let _ : RiemannianBundle (fun q : M₀ ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) q) :=
    ⟨warpedSphereMetric.toRiemannianMetric⟩
  rw [liftWS_eq_mpullback]
  have hW : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (T% fun t : ℝ ↦ (NormedSpace.fromTangentSpace t).symm (w t)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := w)).2 hw
  exact isLocalRiemannianIsometry_ofWithMetric.contMDiff_mpullback (contMDiff_prodVectorField hW hZ)

private def heightLiftWS (k : Fin 3) :
    Π p : WarpedSphereSpace, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p :=
  liftWS 0 (sphereHeightGrad k)

private lemma contMDiff_heightLiftWS (k : Fin 3) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)).tangent ∞
      (fun p : WarpedSphereSpace ↦
        (⟨p, heightLiftWS k p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod (𝓡 2)) WarpedSphereSpace)) :=
  contMDiff_liftWS contDiff_const (contMDiff_sphereHeightGrad k)

private lemma inner_heightLiftWS (k : Fin 3) (p : WarpedSphereSpace)
    (u : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p) :
    let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    Real.exp (-2 * p.ofWithMetric.1) * inner ℝ (heightLiftWS k p) u =
      inner ℝ (sphereHeightGrad k p.ofWithMetric.2) (eWS p u).2 := by
  dsimp only; rw [inner_warpedSphereSpace]
  simp only [heightLiftWS, liftWS, ContinuousLinearEquiv.apply_symm_apply, Pi.zero_apply, map_zero,
    inner_zero_left, zero_add]
  rw [← mul_assoc, exp_neg_two_mul_exp_sq, one_mul]

private lemma contMDiff_phiWS_apply
    {X : Π p : WarpedSphereSpace, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)).tangent ∞ (T% X)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)).tangent ∞
      (T% fun p ↦ phiWS p (X p)) := by
  let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hcoe : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, R3) ∞
      (fun p : WarpedSphereSpace ↦ (p.ofWithMetric.2 : R3)) :=
    (contMDiff_coe_sphere (E := R3) (n := 2) (m := ∞)).comp
      (contMDiff_snd.comp (WithMetric.contMDiff_ofWithMetric (k := ∞)))
  have hexp : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ) ∞
      (fun p : WarpedSphereSpace ↦ Real.exp (-2 * p.ofWithMetric.1)) :=
    (Real.contDiff_exp (n := ∞)).contMDiff.comp
      (contMDiff_const.mul (contMDiff_fst.comp (WithMetric.contMDiff_ofWithMetric (k := ∞))))
  let W : Fin 3 → Π p : WarpedSphereSpace, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p :=
    fun k p ↦ (∑ j : Fin 3, (crossR3 (b k) (p.ofWithMetric.2 : R3)).ofLp j *
      (Real.exp (-2 * p.ofWithMetric.1) * inner ℝ (heightLiftWS j p) (X p))) •
      heightLiftWS k p
  have hW (k : Fin 3) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)).tangent ∞
      (fun p ↦ (⟨p, W k p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod (𝓡 2)) WarpedSphereSpace)) :=
    (contMDiff_finsetSum fun j _ ↦
      (((EuclideanSpace.proj j).comp (crossR3 (b k))).contDiff.contMDiff.comp hcoe).mul
        (hexp.mul (ContMDiff.inner_bundle (IB := 𝓘(ℝ, ℝ).prod (𝓡 2))
          (F := ℝ × EuclideanSpace ℝ (Fin 2))
          (E := fun q : WarpedSphereSpace ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) q)
          (contMDiff_heightLiftWS j) hX))).smul_section (contMDiff_heightLiftWS k)
  refine (((hW 0).add_section (hW 1)).add_section (hW 2)).congr fun p ↦
    congrArg (TotalSpace.mk' (ℝ × EuclideanSpace ℝ (Fin 2)) p) ?_
  apply (eWS p).injective
  have hs := sphereJ_eq_sum_heightGrad p.ofWithMetric.2 (eWS p (X p)).2
  rw [Fin.sum_univ_three] at hs
  simp only [Pi.add_apply, W]
  simp_rw [inner_heightLiftWS _ p (X p)]
  simp only [map_add, map_smul, heightLiftWS, liftWS, ContinuousLinearEquiv.apply_symm_apply,
    phiWS, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, map_zero, Prod.smul_mk, smul_zero,
    Prod.mk_add_mk, add_zero]
  exact Prod.ext rfl hs

private lemma inner_phiWS_phiWS (p : WarpedSphereSpace)
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p) :
    inner ℝ (phiWS p u) (phiWS p v) = inner ℝ u v - etaWS p u * etaWS p v := by
  let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [inner_warpedSphereSpace, inner_warpedSphereSpace]
  simp only [phiWS, etaWS, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, zero_add, inner_sphereJ_sphereJ,
    inner_tangentSpace_vectorSpace, RCLike.inner_apply, conj_trivial]
  ring

/-- The smooth Kenmotsu almost contact metric structure `(φ, ξ, η)` on `WarpedSphereSpace`
(`ℝ ×_{e^t} S²`), with `ξ = ∂_t`, `η = dt`, and `φ(v₁, v₂) = (0, x × v₂)`. -/
def warpedSphereKenmotsuStructure :
    AlmostContactMetricStructure (𝓘(ℝ, ℝ).prod (𝓡 2)) WarpedSphereSpace where
  toAlmostContact p :=
    { φ := phiWS p
      ξ := xiWS p
      η := etaWS p
      η_ξ := by
        dsimp [etaWS, xiWS]
        rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
      φ_apply_φ v := by
        apply (eWS p).injective
        simp only [phiWS, etaWS, xiWS, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_neg,
          ContinuousLinearEquiv.apply_symm_apply, sphereJ_sphereJ, Prod.smul_mk, smul_zero,
          ← map_smul, smul_eq_mul, mul_one, ContinuousLinearEquiv.symm_apply_apply]
        exact Prod.ext (by simp) (by simp) }
  contMDiff_ξ := by
    have h0 : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
        (fun y : S2 ↦ (⟨y, (0 : TangentSpace (𝓡 2) y)⟩ : TangentBundle (𝓡 2) S2)) :=
      contMDiff_zeroSection ℝ _
    exact (contMDiff_liftWS (contDiff_const (c := (1 : ℝ))) h0).congr fun p ↦
      congrArg (TotalSpace.mk' (ℝ × EuclideanSpace ℝ (Fin 2)) p) rfl
  contMDiff_φ_apply _ hX := contMDiff_phiWS_apply hX
  inner_φ_φ := inner_phiWS_phiWS

/-- Evaluation of the Reeb vector field `ξ` of `warpedSphereKenmotsuStructure`. -/
@[simp]
theorem warpedSphereKenmotsuStructure_ξ (p : WarpedSphereSpace) :
    warpedSphereTangentEquiv p (warpedSphereKenmotsuStructure.ξ p) =
      ((NormedSpace.fromTangentSpace p.ofWithMetric.1).symm 1, 0) := by
  change eWS p (xiWS p) = _; simp [xiWS]

/-- Evaluation of the `1`-form `η` of `warpedSphereKenmotsuStructure`. -/
@[simp]
theorem warpedSphereKenmotsuStructure_η (p : WarpedSphereSpace)
    (u : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p) :
    warpedSphereKenmotsuStructure.η p u =
      NormedSpace.fromTangentSpace p.ofWithMetric.1 (warpedSphereTangentEquiv p u).1 := by
  dsimp [warpedSphereKenmotsuStructure, etaWS]; rfl

/-- Evaluation of the `(1, 1)`-tensor `φ` of `warpedSphereKenmotsuStructure`. -/
theorem warpedSphereKenmotsuStructure_φ (p : WarpedSphereSpace)
    (u : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p) :
    warpedSphereTangentEquiv p (warpedSphereKenmotsuStructure.φ p u) =
      (0, (warpedSphereTangentEquiv p (warpedSphereKenmotsuStructure.φ p u)).2) := by
  change eWS p (phiWS p u) = (0, (eWS p (phiWS p u)).2); simp [phiWS]

private lemma mvfderiv_exp_apply (t : ℝ) (u : TangentSpace 𝓘(ℝ, ℝ) t) :
    mvfderiv 𝓘(ℝ, ℝ) Real.exp t u = Real.exp t * NormedSpace.fromTangentSpace t u := by
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    (Real.hasDerivAt_exp t).hasFDerivAt.fderiv]
  simp [mul_comm]

private lemma mgradient_exp (t : ℝ) :
    mgradient 𝓘(ℝ, ℝ) Real.exp t = (NormedSpace.fromTangentSpace t).symm (Real.exp t) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [Manifold.inner_mgradient, mvfderiv_exp_apply, inner_tangentSpace_vectorSpace,
    ContinuousLinearEquiv.apply_symm_apply, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma norm_mgradient_exp (t : ℝ) : ‖mgradient 𝓘(ℝ, ℝ) Real.exp t‖ = Real.exp t := by
  rw [mgradient_exp, norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply,
    Real.norm_of_nonneg (Real.exp_pos t).le]

private abbrev warpedM₀RB :
    RiemannianBundle (fun z : M₀ ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) z) :=
  ⟨warpedSphereMetric.toRiemannianMetric⟩

private lemma warpedM₀CM :
    let _ := warpedM₀RB
    IsContMDiffRiemannianBundle (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (ℝ × EuclideanSpace ℝ (Fin 2))
      (fun z : M₀ ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) z) :=
  Bundle.instIsContMDiffRiemannianBundle warpedSphereMetric

private lemma warpedM₀CM1 :
    let _ := warpedM₀RB
    IsContMDiffRiemannianBundle (𝓘(ℝ, ℝ).prod (𝓡 2)) 1 (ℝ × EuclideanSpace ℝ (Fin 2))
      (fun z : M₀ ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) z) := by
  dsimp only
  let _ := warpedM₀RB
  have _ : IsContMDiffRiemannianBundle (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (ℝ × EuclideanSpace ℝ (Fin 2))
      (fun z : M₀ ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) z) := warpedM₀CM
  exact IsContMDiffRiemannianBundle.of_le (n := ∞) (by norm_num : (1 : ℕ∞ω) ≤ ∞)

private lemma leviCivitaConnection_liftWS_nat {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    {Z : Π y : S2, TangentSpace (𝓡 2) y}
    (hZ : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun y : S2 ↦ (⟨y, Z y⟩ : TangentBundle (𝓡 2) S2)))
    (p : WarpedSphereSpace) (u : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p) :
    let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    let _ := warpedM₀RB
    let _ := warpedM₀CM
    let _ := warpedM₀CM1
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) WithMetric.ofWithMetric p
        (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 2)) WarpedSphereSpace (liftWS w Z) p u) =
      leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 2)) M₀
        (prodVectorField (fun t ↦ (NormedSpace.fromTangentSpace t).symm (w t)) Z) p.ofWithMetric
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) WithMetric.ofWithMetric p u) := by
  dsimp only
  let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let _ := warpedM₀RB; let _ := warpedM₀CM; let _ := warpedM₀CM1
  let W : Π t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t := fun t ↦ (NormedSpace.fromTangentSpace t).symm (w t)
  have hWcmd : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞ (T% W) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := w)).2 hw
  have hY₀ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)).tangent
      (fun q : M₀ ↦ (⟨q, prodVectorField W Z q⟩ : TangentBundle (𝓘(ℝ, ℝ).prod (𝓡 2)) M₀))
      p.ofWithMetric :=
    (contMDiff_prodVectorField hWcmd hZ).mdifferentiableAt (by simp)
  have hnat := isLocalRiemannianIsometry_ofWithMetric.mfderiv_leviCivitaConnection_mpullback hY₀ u
  dsimp only [W] at hnat
  rwa [← liftWS_eq_mpullback] at hnat

private lemma leviCivitaConnection_liftWS_raw {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    {Z : Π y : S2, TangentSpace (𝓡 2) y}
    (hZ : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun y : S2 ↦ (⟨y, Z y⟩ : TangentBundle (𝓡 2) S2)))
    (p : WarpedSphereSpace) (u : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p) :
    let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    eWS p (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 2)) WarpedSphereSpace (liftWS w Z) p u) =
      (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ (fun t ↦ (NormedSpace.fromTangentSpace t).symm (w t))
          p.ofWithMetric.1 (eWS p u).1 -
        (Real.exp p.ofWithMetric.1 * inner ℝ (eWS p u).2 (Z p.ofWithMetric.2)) •
          mgradient 𝓘(ℝ, ℝ) Real.exp p.ofWithMetric.1,
      leviCivitaConnection (𝓡 2) S2 Z p.ofWithMetric.2 (eWS p u).2 +
        (mvfderiv 𝓘(ℝ, ℝ) Real.exp p.ofWithMetric.1 (eWS p u).1 / Real.exp p.ofWithMetric.1) •
          Z p.ofWithMetric.2 +
        (mvfderiv 𝓘(ℝ, ℝ) Real.exp p.ofWithMetric.1
            ((NormedSpace.fromTangentSpace p.ofWithMetric.1).symm (w p.ofWithMetric.1)) /
          Real.exp p.ofWithMetric.1) • (eWS p u).2) := by
  dsimp only
  let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let _ := warpedM₀RB; let _ := warpedM₀CM; let _ := warpedM₀CM1
  let W : Π t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t := fun t ↦ (NormedSpace.fromTangentSpace t).symm (w t)
  have hWcmd : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞ (T% W) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := w)).2 hw
  have hwp :=
    isWarpedProduct_warpedSphere.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
    ((Real.contDiff_exp (n := ∞)).contMDiff.mdifferentiable (by simp) p.ofWithMetric.1)
    (hWcmd.mdifferentiable (by simp) p.ofWithMetric.1)
    (hZ.mdifferentiable (by simp) p.ofWithMetric.2)
    (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) WithMetric.ofWithMetric p u)
  dsimp only [W] at hwp
  rw [warpedSphereTangentEquiv_apply, leviCivitaConnection_liftWS_nat hw hZ p u]
  refine hwp.trans ?_
  rw [← warpedSphereTangentEquiv_apply p u]

private lemma leviCivitaConnection_liftWS {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    {Z : Π y : S2, TangentSpace (𝓡 2) y}
    (hZ : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun y : S2 ↦ (⟨y, Z y⟩ : TangentBundle (𝓡 2) S2)))
    (p : WarpedSphereSpace) (u : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p) :
    let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    eWS p (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 2)) WarpedSphereSpace (liftWS w Z) p u) =
      ((NormedSpace.fromTangentSpace p.ofWithMetric.1).symm
          (deriv w p.ofWithMetric.1 *
            NormedSpace.fromTangentSpace p.ofWithMetric.1 (eWS p u).1 -
            Real.exp p.ofWithMetric.1 ^ 2 * inner ℝ (eWS p u).2 (Z p.ofWithMetric.2)),
        leviCivitaConnection (𝓡 2) S2 Z p.ofWithMetric.2 (eWS p u).2 +
          NormedSpace.fromTangentSpace p.ofWithMetric.1 (eWS p u).1 • Z p.ofWithMetric.2 +
          w p.ofWithMetric.1 • (eWS p u).2) := by
  dsimp only
  let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine (leviCivitaConnection_liftWS_raw hw hZ p u).trans (Prod.ext ?_ ?_)
  · dsimp only
    set ip := inner ℝ (eWS p u).2 (Z p.ofWithMetric.2)
    set u1 := NormedSpace.fromTangentSpace p.ofWithMetric.1 (eWS p u).1
    rw [mgradient_exp]
    have hWeq :
        (fun t : ℝ ↦ ((NormedSpace.fromTangentSpace t).symm (w t) : TangentSpace 𝓘(ℝ, ℝ) t)) =
          w := rfl
    have hcast :
        (NormedSpace.fromTangentSpace p.ofWithMetric.1 :
          TangentSpace 𝓘(ℝ, ℝ) p.ofWithMetric.1 → ℝ) =
          tangentSpaceCastModel 𝓘(ℝ, ℝ) p.ofWithMetric.1 := rfl
    have hfd := leviCivitaConnection_eq_fderiv_model_space (F := ℝ) (V := w)
      (hw.differentiable (by simp) p.ofWithMetric.1)
      (tangentSpaceCastModel 𝓘(ℝ, ℝ) p.ofWithMetric.1 (eWS p u).1)
    rw [ContinuousLinearEquiv.symm_apply_apply] at hfd
    apply (NormedSpace.fromTangentSpace p.ofWithMetric.1).injective
    rw [map_sub, map_smul, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, hWeq, hcast, hfd, fderiv_eq_smul_deriv,
      smul_eq_mul, mul_comm, smul_eq_mul]
    dsimp only [u1]; rw [hcast]
    ring
  · dsimp only
    rw [mvfderiv_exp_apply, mvfderiv_exp_apply, ContinuousLinearEquiv.apply_symm_apply,
      mul_div_cancel_left₀ _ (Real.exp_ne_zero _),
      mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]

private lemma covDerivPhi_snd_cancel {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a b c d : V) :
    a + b + (0 : ℝ) • d - (a + b + c) = -c := by
  simp only [zero_smul, add_zero]
  abel

private lemma phi_liftWS (w : ℝ → ℝ) (Z : Π y : S2, TangentSpace (𝓡 2) y) :
    (fun z ↦ warpedSphereKenmotsuStructure.φ z (liftWS w Z z)) =
      liftWS (fun _ ↦ (0 : ℝ)) (fun y ↦ sphereJ y (Z y)) := by
  funext z; apply (eWS z).injective
  change eWS z (phiWS z (liftWS w Z z)) = eWS z (liftWS (fun _ ↦ (0 : ℝ)) _ z)
  simp [phiWS, liftWS]

private lemma eWS_covDeriv_phi_liftWS {w : ℝ → ℝ}
    {Z : Π y : S2, TangentSpace (𝓡 2) y}
    (hZ : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun y : S2 ↦ (⟨y, Z y⟩ : TangentBundle (𝓡 2) S2)))
    {X : Π p : WarpedSphereSpace, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p}
    (q : WarpedSphereSpace) :
    let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    eWS q (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 2)) WarpedSphereSpace
        (fun z ↦ warpedSphereKenmotsuStructure.φ z (liftWS w Z z)) q (X q)) =
      (-(NormedSpace.fromTangentSpace q.ofWithMetric.1).symm
          (Real.exp q.ofWithMetric.1 ^ 2 *
            inner ℝ (eWS q (X q)).2 (sphereJ q.ofWithMetric.2 (Z q.ofWithMetric.2))),
        sphereJ q.ofWithMetric.2 (leviCivitaConnection (𝓡 2) S2 Z q.ofWithMetric.2
            (eWS q (X q)).2) +
          NormedSpace.fromTangentSpace q.ofWithMetric.1 (eWS q (X q)).1 •
            sphereJ q.ofWithMetric.2 (Z q.ofWithMetric.2) +
          (0 : ℝ) • (eWS q (X q)).2) := by
  dsimp only
  let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hJV := contMDiff_sphereJ_apply hZ
  refine (congrArg (fun S ↦ eWS q (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 2))
    WarpedSphereSpace S q (X q))) (phi_liftWS w Z)).trans ?_
  refine (leviCivitaConnection_liftWS (contDiff_const (c := (0 : ℝ))) hJV q (X q)).trans ?_
  have hJdiff := leviCivitaConnection_sphereJ_apply
    (hZ.mdifferentiable (by simp) q.ofWithMetric.2)
    (hJV.mdifferentiable (by simp) q.ofWithMetric.2) (eWS q (X q)).2
  refine Prod.ext ?_ ?_
  · rw [deriv_const', zero_mul, zero_sub, map_neg]
  · rw [hJdiff]

private lemma eWS_phi_covDeriv_liftWS {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    {Z : Π y : S2, TangentSpace (𝓡 2) y}
    (hZ : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun y : S2 ↦ (⟨y, Z y⟩ : TangentBundle (𝓡 2) S2)))
    {X : Π p : WarpedSphereSpace, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p}
    (q : WarpedSphereSpace) :
    let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    eWS q (warpedSphereKenmotsuStructure.φ q
        (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 2)) WarpedSphereSpace (liftWS w Z) q (X q))) =
      (0, sphereJ q.ofWithMetric.2 (leviCivitaConnection (𝓡 2) S2 Z q.ofWithMetric.2
            (eWS q (X q)).2) +
          NormedSpace.fromTangentSpace q.ofWithMetric.1 (eWS q (X q)).1 •
            sphereJ q.ofWithMetric.2 (Z q.ofWithMetric.2) +
          w q.ofWithMetric.1 • sphereJ q.ofWithMetric.2 (eWS q (X q)).2) := by
  dsimp only
  let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h0 : eWS q (warpedSphereKenmotsuStructure.φ q
      (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 2)) WarpedSphereSpace (liftWS w Z) q (X q))) =
      (0, sphereJ q.ofWithMetric.2 (eWS q (leviCivitaConnection
        (𝓘(ℝ, ℝ).prod (𝓡 2)) WarpedSphereSpace (liftWS w Z) q (X q))).2) := by
    change eWS q (phiWS q _) = _; simp [phiWS]
  rw [h0, leviCivitaConnection_liftWS hw hZ q (X q)]
  refine Prod.ext rfl ?_
  rw [map_add, map_add, map_smul, map_smul]

private lemma covDerivPhi_liftWS_lhs {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    {Z : Π y : S2, TangentSpace (𝓡 2) y}
    (hZ : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun y : S2 ↦ (⟨y, Z y⟩ : TangentBundle (𝓡 2) S2)))
    {X : Π p : WarpedSphereSpace, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p}
    (q : WarpedSphereSpace) :
    let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    eWS q (warpedSphereKenmotsuStructure.covDerivPhi X (liftWS w Z) q) =
      (-(NormedSpace.fromTangentSpace q.ofWithMetric.1).symm
          (Real.exp q.ofWithMetric.1 ^ 2 *
            inner ℝ (eWS q (X q)).2 (sphereJ q.ofWithMetric.2 (Z q.ofWithMetric.2))),
        -(w q.ofWithMetric.1 • sphereJ q.ofWithMetric.2 (eWS q (X q)).2)) := by
  dsimp only
  let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [AlmostContactMetricStructure.covDerivPhi_def, map_sub,
    eWS_covDeriv_phi_liftWS hZ q, eWS_phi_covDeriv_liftWS hw hZ q, Prod.mk_sub_mk]
  exact Prod.ext (sub_zero _) (covDerivPhi_snd_cancel _ _ _ _)

private lemma covDerivPhi_liftWS {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    {Z : Π y : S2, TangentSpace (𝓡 2) y}
    (hZ : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun y : S2 ↦ (⟨y, Z y⟩ : TangentBundle (𝓡 2) S2)))
    {X : Π p : WarpedSphereSpace, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p}
    (q : WarpedSphereSpace) :
    warpedSphereKenmotsuStructure.covDerivPhi X (liftWS w Z) q =
      inner ℝ (warpedSphereKenmotsuStructure.φ q (X q)) (liftWS w Z q) •
          warpedSphereKenmotsuStructure.ξ q -
        warpedSphereKenmotsuStructure.η q (liftWS w Z q) •
          warpedSphereKenmotsuStructure.φ q (X q) := by
  let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have heta : warpedSphereKenmotsuStructure.η q (liftWS w Z q) = w q.ofWithMetric.1 := by
    rw [warpedSphereKenmotsuStructure_η]; simp [liftWS, ContinuousLinearEquiv.apply_symm_apply]
  have hφX : eWS q (warpedSphereKenmotsuStructure.φ q (X q)) =
      (0, sphereJ q.ofWithMetric.2 (eWS q (X q)).2) := by
    change eWS q (phiWS q (X q)) = _; simp [phiWS]
  have hinn : inner ℝ (warpedSphereKenmotsuStructure.φ q (X q)) (liftWS w Z q) =
      -(Real.exp q.ofWithMetric.1 ^ 2 *
        inner ℝ (eWS q (X q)).2 (sphereJ q.ofWithMetric.2 (Z q.ofWithMetric.2))) := by
    rw [inner_warpedSphereSpace, hφX]
    simp only [liftWS, ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, zero_add]
    rw [inner_sphereJ_left]; ring
  apply (eWS q).injective
  rw [covDerivPhi_liftWS_lhs hw hZ q, heta, hinn, map_sub, map_smul, map_smul,
    warpedSphereKenmotsuStructure_ξ, hφX, Prod.smul_mk, Prod.smul_mk, Prod.mk_sub_mk]
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [smul_zero, sub_zero, neg_smul, ← map_smul, smul_eq_mul, mul_one]
  · dsimp only
    rw [smul_zero, zero_sub]

private lemma warpedSphere_field_decomp
    (Y : Π q : WarpedSphereSpace, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) q) :
    let f₀ : WarpedSphereSpace → ℝ := fun q ↦ inner ℝ (Y q) (warpedSphereKenmotsuStructure.ξ q)
    let g : Fin 3 → WarpedSphereSpace → ℝ := fun k q ↦
      Real.exp (-2 * q.ofWithMetric.1) * inner ℝ (Y q) (heightLiftWS k q)
    let W : Fin 3 → Π q : WarpedSphereSpace, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) q :=
      fun k q ↦ g k q • heightLiftWS k q
    Y = f₀ • warpedSphereKenmotsuStructure.ξ + (W 0 + W 1 + W 2) := by
  let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  dsimp only
  funext q; apply (eWS q).injective
  have hf₀_val : inner ℝ (Y q) (warpedSphereKenmotsuStructure.ξ q) =
      NormedSpace.fromTangentSpace q.ofWithMetric.1 (eWS q (Y q)).1 := by
    rw [warpedSphereKenmotsuStructure.inner_ξ_right q (Y q)]; rfl
  have hg_val (k : Fin 3) :
      Real.exp (-2 * q.ofWithMetric.1) * inner ℝ (Y q) (heightLiftWS k q) =
        inner ℝ (sphereHeightGrad k q.ofWithMetric.2) (eWS q (Y q)).2 := by
    rw [real_inner_comm (heightLiftWS k q) (Y q), inner_heightLiftWS k q (Y q)]
  have hs := sphereTangent_eq_sum_heightGrad q.ofWithMetric.2 (eWS q (Y q)).2
  rw [Fin.sum_univ_three] at hs
  have hfx :
      ((fun q ↦ inner ℝ (Y q) (warpedSphereKenmotsuStructure.ξ q)) •
          warpedSphereKenmotsuStructure.ξ) q =
        inner ℝ (Y q) (warpedSphereKenmotsuStructure.ξ q) •
          warpedSphereKenmotsuStructure.ξ q := rfl
  have hh (k : Fin 3) : eWS q (heightLiftWS k q) = (0, sphereHeightGrad k q.ofWithMetric.2) := by
    simp [heightLiftWS, liftWS]
  simp only [Pi.add_apply, hfx, map_add, map_smul, warpedSphereKenmotsuStructure_ξ, hh,
    hf₀_val, hg_val]
  refine Prod.ext ?_ ?_
  · simp [← map_smul]
  · simp only [Prod.snd_add, Prod.smul_mk, smul_zero, zero_add]
    exact hs

private lemma covDerivPhi_warpedSphere_decomp
    (X Y : Π q : WarpedSphereSpace, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) q)
    (hY : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)).tangent ∞ (T% Y))
    (p : WarpedSphereSpace) :
    let f₀ : WarpedSphereSpace → ℝ := fun q ↦ inner ℝ (Y q) (warpedSphereKenmotsuStructure.ξ q)
    let g : Fin 3 → WarpedSphereSpace → ℝ := fun k q ↦
      Real.exp (-2 * q.ofWithMetric.1) * inner ℝ (Y q) (heightLiftWS k q)
    warpedSphereKenmotsuStructure.covDerivPhi X Y p =
      f₀ p • warpedSphereKenmotsuStructure.covDerivPhi X warpedSphereKenmotsuStructure.ξ p +
        (g 0 p • warpedSphereKenmotsuStructure.covDerivPhi X (heightLiftWS 0) p +
          g 1 p • warpedSphereKenmotsuStructure.covDerivPhi X (heightLiftWS 1) p +
          g 2 p • warpedSphereKenmotsuStructure.covDerivPhi X (heightLiftWS 2) p) := by
  let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  dsimp only
  let f₀ : WarpedSphereSpace → ℝ := fun q ↦ inner ℝ (Y q) (warpedSphereKenmotsuStructure.ξ q)
  let g : Fin 3 → WarpedSphereSpace → ℝ := fun k q ↦
    Real.exp (-2 * q.ofWithMetric.1) * inner ℝ (Y q) (heightLiftWS k q)
  let W : Fin 3 → Π q : WarpedSphereSpace, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) q :=
    fun k ↦ g k • heightLiftWS k
  have hξc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)).tangent ∞
      (T% warpedSphereKenmotsuStructure.ξ) := warpedSphereKenmotsuStructure.contMDiff_ξ
  have hf₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ) ∞ f₀ :=
    ContMDiff.inner_bundle (IB := 𝓘(ℝ, ℝ).prod (𝓡 2)) (F := ℝ × EuclideanSpace ℝ (Fin 2))
      (E := fun q : WarpedSphereSpace ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) q) hY hξc
  have hexp : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ) ∞
      (fun q : WarpedSphereSpace ↦ Real.exp (-2 * q.ofWithMetric.1)) :=
    (Real.contDiff_exp (n := ∞)).contMDiff.comp
      (contMDiff_const.mul (contMDiff_fst.comp (WithMetric.contMDiff_ofWithMetric (k := ∞))))
  have hg (k : Fin 3) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ) ∞ (g k) :=
    hexp.mul (ContMDiff.inner_bundle (IB := 𝓘(ℝ, ℝ).prod (𝓡 2))
      (F := ℝ × EuclideanSpace ℝ (Fin 2))
      (E := fun q : WarpedSphereSpace ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) q)
      hY (contMDiff_heightLiftWS k))
  have hWk (k : Fin 3) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)).tangent ∞
      (T% (g k • heightLiftWS k)) := (hg k).smul_section (contMDiff_heightLiftWS k)
  have hfξ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)).tangent ∞
      (T% (f₀ • warpedSphereKenmotsuStructure.ξ)) := hf₀.smul_section hξc
  have hW01 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)).tangent ∞
      (T% (W 0 + W 1)) := (hWk 0).add_section (hWk 1)
  have hW012 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)).tangent ∞
      (T% (W 0 + W 1 + W 2)) := hW01.add_section (hWk 2)
  have hYeq : Y = f₀ • warpedSphereKenmotsuStructure.ξ + (W 0 + W 1 + W 2) :=
    warpedSphere_field_decomp Y
  conv_lhs => rw [hYeq]
  rw [warpedSphereKenmotsuStructure.covDerivPhi_add_right X hfξ hW012 p,
    warpedSphereKenmotsuStructure.covDerivPhi_add_right X hW01 (hWk 2) p,
    warpedSphereKenmotsuStructure.covDerivPhi_add_right X (hWk 0) (hWk 1) p,
    warpedSphereKenmotsuStructure.covDerivPhi_smul_right X hf₀ hξc p,
    warpedSphereKenmotsuStructure.covDerivPhi_smul_right X (hg 0) (contMDiff_heightLiftWS 0) p,
    warpedSphereKenmotsuStructure.covDerivPhi_smul_right X (hg 1) (contMDiff_heightLiftWS 1) p,
    warpedSphereKenmotsuStructure.covDerivPhi_smul_right X (hg 2) (contMDiff_heightLiftWS 2) p]

private lemma module_lincomb_four {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ : ℝ) (u v : V) :
    a₀ • (b₀ • u - c₀ • v) + (a₁ • (b₁ • u - c₁ • v) + a₂ • (b₂ • u - c₂ • v) +
      a₃ • (b₃ • u - c₃ • v)) =
      (a₀ * b₀ + (a₁ * b₁ + a₂ * b₂ + a₃ * b₃)) • u -
        (a₀ * c₀ + (a₁ * c₁ + a₂ * c₂ + a₃ * c₃)) • v := by
  module

/-- `warpedSphereKenmotsuStructure` is `1`-Kenmotsu (`IsBetaKenmotsu (fun _ ↦ 1)`). -/
theorem isBetaKenmotsu_one_warpedSphere :
    warpedSphereKenmotsuStructure.IsBetaKenmotsu (fun _ ↦ 1) := by
  let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [AlmostContactMetricStructure.isBetaKenmotsu_iff]
  refine ⟨contMDiff_const, fun X Y _ hY p ↦ ?_⟩
  let f₀ : WarpedSphereSpace → ℝ := fun q ↦ inner ℝ (Y q) (warpedSphereKenmotsuStructure.ξ q)
  let g : Fin 3 → WarpedSphereSpace → ℝ := fun k q ↦
    Real.exp (-2 * q.ofWithMetric.1) * inner ℝ (Y q) (heightLiftWS k q)
  have hξeq : warpedSphereKenmotsuStructure.ξ = liftWS (fun _ ↦ 1) (fun _ ↦ 0) := by
    funext q; apply (eWS q).injective; simp [liftWS]
  have hcd0 : warpedSphereKenmotsuStructure.covDerivPhi X warpedSphereKenmotsuStructure.ξ p =
      inner ℝ (warpedSphereKenmotsuStructure.φ p (X p)) (warpedSphereKenmotsuStructure.ξ p) •
          warpedSphereKenmotsuStructure.ξ p -
        warpedSphereKenmotsuStructure.η p (warpedSphereKenmotsuStructure.ξ p) •
          warpedSphereKenmotsuStructure.φ p (X p) := by
    rw [hξeq]
    exact covDerivPhi_liftWS (contDiff_const (c := (1 : ℝ)))
      (contMDiff_zeroSection ℝ (TangentSpace (𝓡 2))) p
  have hcdK (k : Fin 3) : warpedSphereKenmotsuStructure.covDerivPhi X (heightLiftWS k) p =
      inner ℝ (warpedSphereKenmotsuStructure.φ p (X p)) (heightLiftWS k p) •
          warpedSphereKenmotsuStructure.ξ p -
        warpedSphereKenmotsuStructure.η p (heightLiftWS k p) •
          warpedSphereKenmotsuStructure.φ p (X p) :=
    covDerivPhi_liftWS contDiff_const (contMDiff_sphereHeightGrad k) p
  have hlhs := covDerivPhi_warpedSphere_decomp X Y hY p
  have hYp : Y p = f₀ p • warpedSphereKenmotsuStructure.ξ p +
      (g 0 p • heightLiftWS 0 p + g 1 p • heightLiftWS 1 p + g 2 p • heightLiftWS 2 p) :=
    congrFun (warpedSphere_field_decomp Y) p
  rw [hlhs, hcd0, hcdK 0, hcdK 1, hcdK 2]
  conv_rhs => rw [hYp]
  rw [one_smul]
  simp only [inner_add_right, real_inner_smul_right, map_add, map_smul, smul_eq_mul]
  exact module_lincomb_four _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- `ℝ ×_{e^t} S²` with `warpedSphereKenmotsuStructure` is a smooth Kenmotsu manifold. -/
theorem isKenmotsu_warpedSphere : warpedSphereKenmotsuStructure.IsKenmotsu :=
  warpedSphereKenmotsuStructure.isKenmotsu_iff_isBetaKenmotsu_one.mpr
    isBetaKenmotsu_one_warpedSphere

/-- `ℝ ×_{e^t} S²` with `warpedSphereKenmotsuStructure` is almost Kenmotsu. -/
theorem isAlmostKenmotsu_warpedSphere : warpedSphereKenmotsuStructure.IsAlmostKenmotsu :=
  isKenmotsu_warpedSphere.1

/-- On `ℝ ×_{e^t} S²`, `∇_u ξ = u - η(u) ξ`. -/
theorem covDeriv_ξ_warpedSphere (p : WarpedSphereSpace)
    (u : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p) :
    leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 2)) WarpedSphereSpace
        warpedSphereKenmotsuStructure.ξ p u =
      u - warpedSphereKenmotsuStructure.η p u • warpedSphereKenmotsuStructure.ξ p :=
  isKenmotsu_warpedSphere.covDeriv_ξ p u

/-- On `ℝ ×_{e^t} S²`, `h = 0` everywhere. -/
theorem hOp_warpedSphere_eq_zero (p : WarpedSphereSpace) :
    warpedSphereKenmotsuStructure.hOp p = 0 :=
  (isAlmostKenmotsu_warpedSphere.covDeriv_ξ_eq_iff_hOp_eq_zero p).mp (covDeriv_ξ_warpedSphere p)

/-- On `ℝ ×_{e^t} S²`, `h' = 0` everywhere. -/
theorem hPrime_warpedSphere_eq_zero (p : WarpedSphereSpace) :
    warpedSphereKenmotsuStructure.hPrime p = 0 :=
  (isAlmostKenmotsu_warpedSphere.hOp_eq_zero_iff_hPrime_eq_zero p).mp
    (hOp_warpedSphere_eq_zero p)

/-- On `ℝ ×_{e^t} S²`, `R(u, v) ξ = -(η(v) u - η(u) v)`. -/
theorem curvatureTensor_ξ_warpedSphere (p : WarpedSphereSpace)
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p) :
    (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 2)) WarpedSphereSpace).curvatureTensor p u v
        (warpedSphereKenmotsuStructure.ξ p) =
      -(warpedSphereKenmotsuStructure.η p v • u - warpedSphereKenmotsuStructure.η p u • v) := by
  have hcd (a b : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p) :
      covDerivEndo warpedSphereKenmotsuStructure.hPrime p a b = 0 := by
    obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq
      (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × EuclideanSpace ℝ (Fin 2)) ∞ b
    have h0 := covDerivEndo_of_apply_eq_zero
      (fun _ hX ↦ warpedSphereKenmotsuStructure.contMDiff_hPrime_apply hX) hU
      (fun y ↦ by simp [hPrime_warpedSphere_eq_zero y]) p a
    simpa [hPrime_warpedSphere_eq_zero p] using h0
  rw [isAlmostKenmotsu_warpedSphere.curvatureTensor_ξ_hPrime, hcd u v, hcd v u,
    hPrime_warpedSphere_eq_zero p]
  simp only [LinearMap.zero_apply, add_zero, sub_zero]; abel

/-- `ℝ ×_{e^t} S²` is a `(-1, 0)`-almost Kenmotsu manifold. -/
theorem isKappaMuAlmostKenmotsu_warpedSphere :
    warpedSphereKenmotsuStructure.IsKappaMuAlmostKenmotsu (-1) 0 := by
  rw [AlmostContactMetricStructure.isKappaMuAlmostKenmotsu_iff]
  refine ⟨isAlmostKenmotsu_warpedSphere, fun p u v ↦ ?_⟩
  rw [curvatureTensor_ξ_warpedSphere, hOp_warpedSphere_eq_zero]; simp

open AlmostContactMetricStructure in
/-- `ℝ ×_{e^t} S²` is a `(-1, -2)'`-almost Kenmotsu manifold (with `h = h' = 0`). -/
theorem isKappaMuPrimeAlmostKenmotsu_warpedSphere :
    warpedSphereKenmotsuStructure.IsKappaMuPrimeAlmostKenmotsu (-1) (-2) :=
  (isKappaMuAlmostKenmotsu_iff_isKappaMuPrimeAlmostKenmotsu_of_hOp_eq_zero
    hOp_warpedSphere_eq_zero (-1) 0 (-2)).mp isKappaMuAlmostKenmotsu_warpedSphere

end AlmostContactAndKenmotsu

/-! ### 4. Scalar Curvature of `ℝ ×_{e^t} S²` and Section 4 Counterexample -/

section ScalarCurvatureAndCounterexample

private lemma hessian_exp (t : ℝ) (u v : TangentSpace 𝓘(ℝ, ℝ) t) :
    hessian 𝓘(ℝ, ℝ) Real.exp t u v = Real.exp t * inner ℝ u v := by
  rw [hessian_def]
  let V : ℝ → ℝ := Real.exp
  have hm : mgradient 𝓘(ℝ, ℝ) Real.exp = V := by funext y; rw [mgradient_exp]; rfl
  rw [hm]
  have hc := leviCivitaConnection_eq_fderiv_model_space (F := ℝ) (V := V)
    (Real.differentiableAt_exp (x := t)) (tangentSpaceCastModel 𝓘(ℝ, ℝ) t u)
  rw [ContinuousLinearEquiv.symm_apply_apply] at hc
  simp_rw [inner_tangentSpace_vectorSpace]
  change inner ℝ (tangentSpaceCastModel 𝓘(ℝ, ℝ) t _) _ = _
  rw [hc, (Real.hasDerivAt_exp t).hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    RCLike.inner_apply, conj_trivial]
  change NormedSpace.fromTangentSpace t v *
      (NormedSpace.fromTangentSpace t u * Real.exp t) =
    Real.exp t * (NormedSpace.fromTangentSpace t v * NormedSpace.fromTangentSpace t u)
  ring

private lemma laplaceBeltrami_exp (t : ℝ) :
    laplaceBeltrami 𝓘(ℝ, ℝ) Real.exp t = Real.exp t := by
  rw [laplaceBeltrami_eq_finrank_mul_of_hessian_eq_mul_inner (fun u v ↦ hessian_exp t u v),
    Module.finrank_self, Nat.cast_one, one_mul]

/-- The scalar curvature of `ℝ ×_{e^t} S²` is `r(t, x) = 2 e^{-2t} - 6`. -/
theorem scalarCurvature_warpedSphere (p : WarpedSphereSpace) :
    (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 2)) WarpedSphereSpace).scalarCurvature p =
      2 * Real.exp (-2 * p.ofWithMetric.1) - 6 := by
  let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let _ := warpedM₀RB; let _ := warpedM₀CM
  rw [← isLocalRiemannianIsometry_ofWithMetric.scalarCurvature_map p,
    isWarpedProduct_warpedSphere.scalarCurvature
      (Real.contDiff_exp (n := ∞)).contMDiff p.ofWithMetric (Real.exp_ne_zero _),
    scalarCurvature_leviCivitaConnection_model_space, TauCeti.scalarCurvature_sphere,
    laplaceBeltrami_exp, norm_mgradient_exp, finrank_euclideanSpace_fin]
  have hexp : Real.exp (-2 * p.ofWithMetric.1) = (Real.exp p.ofWithMetric.1 ^ 2)⁻¹ := by
    rw [← Real.exp_nat_mul]; push_cast; rw [← Real.exp_neg]; congr 1; ring
  rw [hexp]; have hne : Real.exp p.ofWithMetric.1 ≠ 0 := Real.exp_ne_zero _
  field_simp; norm_num; ring

/-- At `t = 0`, the scalar curvature of `ℝ ×_{e^t} S²` is `-4`. -/
theorem scalarCurvature_warpedSphere_at_zero (p : WarpedSphereSpace)
    (ht : p.ofWithMetric.1 = 0) :
    (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 2)) WarpedSphereSpace).scalarCurvature p = -4 := by
  rw [scalarCurvature_warpedSphere, ht, mul_zero, Real.exp_zero]; norm_num

/-- **Section 4 scalar-curvature witness** (`main.tex` line 467): `ℝ ×_{e^t} S²` is a
`3`-dimensional (`n = 1`) `(-1, 0)`-almost Kenmotsu manifold whose scalar curvature at `t = 0` is
`-4 ≠ -6 = -2n(2n + 1)`. -/
theorem exists_scalarCurvature_ne_neg_six :
    ∃ p : WarpedSphereSpace,
      (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 2)) WarpedSphereSpace).scalarCurvature p ≠
        -2 * (1 : ℝ) * (2 * 1 + 1) := by
  let x₀ : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  refine ⟨WithMetric.toWithMetric warpedSphereMetric (0, x₀), ?_⟩
  rw [scalarCurvature_warpedSphere_at_zero _ rfl]; norm_num

end ScalarCurvatureAndCounterexample

/-! ### 5. Ricci Tensor & Steady Proper `(3, -2)`-RYS Counterexample (No `h' ≠ 0`) -/

section RicciAndSoliton

private lemma ricciTensor_warpedSphere_raw (p : WarpedSphereSpace)
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p) :
    let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 2)) WarpedSphereSpace).ricciTensor p u v =
      (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).ricciTensor p.ofWithMetric.1 (eWS p u).1 (eWS p v).1 -
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / Real.exp p.ofWithMetric.1 *
          hessian 𝓘(ℝ, ℝ) Real.exp p.ofWithMetric.1 (eWS p u).1 (eWS p v).1 +
      (leviCivitaConnection (𝓡 2) S2).ricciTensor p.ofWithMetric.2 (eWS p u).2 (eWS p v).2 -
        (Real.exp p.ofWithMetric.1 * laplaceBeltrami 𝓘(ℝ, ℝ) Real.exp p.ofWithMetric.1 +
          ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) *
            ‖mgradient 𝓘(ℝ, ℝ) Real.exp p.ofWithMetric.1‖ ^ 2) *
          inner ℝ (eWS p u).2 (eWS p v).2 := by
  dsimp only
  let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let _ := warpedM₀RB; let _ := warpedM₀CM
  have hnat := isLocalRiemannianIsometry_ofWithMetric.ricciTensor_mfderiv p u v
  have hwp := isWarpedProduct_warpedSphere.ricciTensor_eq
    (Real.contDiff_exp (n := ∞)).contMDiff p.ofWithMetric
    (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) WithMetric.ofWithMetric p u)
    (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) WithMetric.ofWithMetric p v)
  rw [← hnat]
  refine hwp.trans ?_
  rw [← warpedSphereTangentEquiv_apply p u, ← warpedSphereTangentEquiv_apply p v]

/-- Explicit Ricci tensor formula on `ℝ ×_{e^t} S²`:
`Ric((u₁, u₂), (v₁, v₂)) = -2 u₁ v₁ + (1 - 2 e^{2t}) ⟪u₂, v₂⟫_{S²}`. -/
theorem ricciTensor_warpedSphere (p : WarpedSphereSpace)
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 2)) WarpedSphereSpace).ricciTensor p u v =
      -2 * NormedSpace.fromTangentSpace p.ofWithMetric.1 (warpedSphereTangentEquiv p u).1 *
          NormedSpace.fromTangentSpace p.ofWithMetric.1 (warpedSphereTangentEquiv p v).1 +
        (1 - 2 * Real.exp p.ofWithMetric.1 ^ 2) *
          inner ℝ (warpedSphereTangentEquiv p u).2 (warpedSphereTangentEquiv p v).2 := by
  dsimp only
  let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine (ricciTensor_warpedSphere_raw p u v).trans ?_
  rw [ricciTensor_leviCivitaConnection_model_space, LinearMap.zero_apply, LinearMap.zero_apply,
    TauCeti.ricciTensor_sphere (E := R3) (n := 2), hessian_exp, laplaceBeltrami_exp,
    norm_mgradient_exp, finrank_euclideanSpace_fin (n := 2), inner_tangentSpace_vectorSpace]
  simp only [RCLike.inner_apply, conj_trivial]
  have hne : Real.exp p.ofWithMetric.1 ≠ 0 := Real.exp_ne_zero _
  field_simp; norm_num; ring

/-- The soliton potential vector field `V(t, x) = -e^{-2t} ξ(t, x)` on `ℝ ×_{e^t} S²`
(counterexample to Theorem 3.3 when `h' ≠ 0` is omitted). -/
@[expose] def warpedSphereSolitonField :
    Π p : WarpedSphereSpace, TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p :=
  fun p ↦ -(Real.exp (-2 * p.ofWithMetric.1)) • warpedSphereKenmotsuStructure.ξ p

/-- Unfolding lemma for `warpedSphereSolitonField`. -/
theorem warpedSphereSolitonField_def (p : WarpedSphereSpace) :
    warpedSphereSolitonField p =
      -(Real.exp (-2 * p.ofWithMetric.1)) • warpedSphereKenmotsuStructure.ξ p :=
  rfl

/-- Evaluation of `warpedSphereSolitonField` in product tangent coordinates. -/
@[simp]
theorem warpedSphereSolitonField_apply (p : WarpedSphereSpace) :
    warpedSphereTangentEquiv p (warpedSphereSolitonField p) =
      ((NormedSpace.fromTangentSpace p.ofWithMetric.1).symm
        (-(Real.exp (-2 * p.ofWithMetric.1))), 0) := by
  rw [warpedSphereSolitonField_def, map_smul, warpedSphereKenmotsuStructure_ξ]
  exact Prod.ext (by simp [← map_smul]) (smul_zero _)

private lemma contMDiff_warpedSphereSolitonField :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)).tangent ∞
      (fun p : WarpedSphereSpace ↦ (⟨p, warpedSphereSolitonField p⟩ :
        TangentBundle (𝓘(ℝ, ℝ).prod (𝓡 2)) WarpedSphereSpace)) :=
  (((Real.contDiff_exp (n := ∞)).contMDiff.comp
    (contMDiff_const.mul (contMDiff_fst.comp (WithMetric.contMDiff_ofWithMetric (k := ∞))))).neg
    ).smul_section warpedSphereKenmotsuStructure.contMDiff_ξ

private lemma rys_soliton_alg_aux (e2 e u1 v1 uv : ℝ) (he : e2 * e ^ 2 = 1) :
    v1 * (2 * e2 * u1) + e ^ 2 * (-e2 * uv) + ((2 * e2 * v1) * u1 + e ^ 2 * (-e2 * uv)) =
      4 * e2 * u1 * v1 - 2 * uv := by
  linear_combination -2 * uv * he

private lemma covDeriv_warpedSphereSolitonField (p : WarpedSphereSpace)
    (w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p) :
    let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    eWS p (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 2))
        WarpedSphereSpace warpedSphereSolitonField p w) =
      ((NormedSpace.fromTangentSpace p.ofWithMetric.1).symm
          (2 * Real.exp (-2 * p.ofWithMetric.1) *
            NormedSpace.fromTangentSpace p.ofWithMetric.1 (eWS p w).1),
        -(Real.exp (-2 * p.ofWithMetric.1)) • (eWS p w).2) := by
  dsimp only
  let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let _ : IsManifold (𝓡 2) ∞ S2 := IsManifold.of_le (n := ω) le_top
  let W : ℝ → ℝ := fun t ↦ -Real.exp (-2 * t)
  have hW : ContDiff ℝ ∞ W :=
    ((Real.contDiff_exp (n := ∞)).comp (contDiff_const.mul contDiff_id)).neg
  have hVeq : warpedSphereSolitonField = liftWS W (fun _ ↦ 0) := by
    funext q; apply (eWS q).injective
    rw [warpedSphereSolitonField_apply]; simp [liftWS, W]
  rw [hVeq, leviCivitaConnection_liftWS hW (contMDiff_zeroSection ℝ (TangentSpace (𝓡 2))) p w]
  have hd : HasDerivAt W (-(Real.exp (-2 * p.ofWithMetric.1) * (-2 * 1))) p.ofWithMetric.1 :=
    ((Real.hasDerivAt_exp _).comp p.ofWithMetric.1
      ((hasDerivAt_id p.ofWithMetric.1).const_mul (-2 : ℝ))).neg
  have h0 : (fun y : S2 ↦ (0 : TangentSpace (𝓡 2) y)) = 0 := rfl
  rw [hd.deriv, h0, (leviCivitaConnection (𝓡 2) S2).isCovariantDerivativeOnUniv.zero
      (Set.mem_univ _), zero_apply, zero_add, smul_zero, zero_add]
  refine Prod.ext ?_ ?_
  · dsimp only
    congr 1
    simp only [inner_zero_right, mul_zero, sub_zero]
    ring
  · dsimp only [W]

private lemma lieDerivMetric_warpedSphereSolitonField (p : WarpedSphereSpace)
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p) :
    let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    lieDerivMetric (𝓘(ℝ, ℝ).prod (𝓡 2)) warpedSphereSolitonField p u v =
      4 * Real.exp (-2 * p.ofWithMetric.1) *
          NormedSpace.fromTangentSpace p.ofWithMetric.1 (eWS p u).1 *
          NormedSpace.fromTangentSpace p.ofWithMetric.1 (eWS p v).1 -
        2 * inner ℝ (eWS p u).2 (eWS p v).2 := by
  dsimp only
  let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [lieDerivMetric_apply, inner_warpedSphereSpace, inner_warpedSphereSpace,
    covDeriv_warpedSphereSolitonField p u, covDeriv_warpedSphereSolitonField p v]
  simp only [inner_tangentSpace_vectorSpace, real_inner_smul_left, real_inner_smul_right,
    RCLike.inner_apply, conj_trivial]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  exact rys_soliton_alg_aux _ _ _ _ _ (exp_neg_two_mul_exp_sq p.ofWithMetric.1)

/-- **Theorem 3.3 counterexample witness (`h' = 0`)**:
`(WarpedSphereSpace, warpedSphereSolitonField, 0, 3, -2)` is a steady proper
`(3, -2)`-Ricci–Yamabe soliton on `ℝ ×_{e^t} S²`. -/
theorem isRicciYamabeSoliton_warpedSphere :
    IsRicciYamabeSoliton (𝓘(ℝ, ℝ).prod (𝓡 2)) warpedSphereSolitonField 0 3 (-2) := by
  rw [isRicciYamabeSoliton_iff]
  refine ⟨contMDiff_warpedSphereSolitonField, fun p u v ↦ ?_⟩
  let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [lieDerivMetric_warpedSphereSolitonField, ricciTensor_warpedSphere,
    scalarCurvature_warpedSphere, inner_warpedSphereSpace, inner_tangentSpace_vectorSpace]
  simp only [RCLike.inner_apply, conj_trivial]
  linear_combination -4 * inner ℝ (eWS p u).2 (eWS p v).2 *
    exp_neg_two_mul_exp_sq p.ofWithMetric.1

/-- The `(3, -2)`-RYS on `ℝ ×_{e^t} S²` is steady (`λ = 0`) and proper (`α = 3`). -/
theorem isSteady_and_proper_warpedSphereSoliton :
    IsSteadyRYS 0 ∧ IsProperRicciYamabeSoliton 3 :=
  ⟨(isSteadyRYS_iff 0).mpr rfl, (isProperRicciYamabeSoliton_iff 3).mpr ⟨by norm_num, by norm_num⟩⟩

/-- On `ℝ ×_{e^t} S²`, `2λ - β r = 4 e^{-2t} - 12 ≠ -12 = 4nkα` at every point (`n = 1`,
`k = -1`, `α = 3`, `β = -2`, `λ = 0`). -/
theorem two_mul_lam_sub_beta_mul_scalarCurvature_ne_warpedSphere (p : WarpedSphereSpace) :
    2 * (0 : ℝ) - (-2 : ℝ) *
        (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 2)) WarpedSphereSpace).scalarCurvature p ≠
      4 * 1 * (-1 : ℝ) * 3 := by
  rw [scalarCurvature_warpedSphere]
  have hpos : 0 < Real.exp (-2 * p.ofWithMetric.1) := Real.exp_pos _
  linarith

private lemma mgradient_warpedSpherePotential :
    mgradient (𝓘(ℝ, ℝ).prod (𝓡 2))
        (fun p : WarpedSphereSpace ↦ (1 / 2 : ℝ) * Real.exp (-2 * p.ofWithMetric.1)) =
      warpedSphereSolitonField := by
  funext p
  let f₀ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * Real.exp (-2 * t)
  have hf₀ : ∀ t : ℝ, HasDerivAt f₀ (-Real.exp (-2 * t)) t := fun t ↦ by
    have h1 := ((Real.hasDerivAt_exp (-2 * t)).comp t
      ((hasDerivAt_id t).const_mul (-2 : ℝ))).const_mul (1 / 2 : ℝ)
    convert h1 using 1
    · funext y; simp [f₀, mul_comm]
    · ring
  have hof : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2))
      WithMetric.ofWithMetric p :=
    (WithMetric.contMDiff_ofWithMetric (k := ∞) p).mdifferentiableAt (by simp)
  have hf₀d : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ) (f₀ ∘ Prod.fst) p.ofWithMetric :=
    ((contMDiff_const.mul ((Real.contDiff_exp (n := ∞)).contMDiff.comp
      (contMDiff_const.mul contMDiff_fst))) p.ofWithMetric).mdifferentiableAt (by simp)
  refine (TauCeti.Manifold.eq_mgradient_iff.2 fun v ↦ ?_).symm
  let _ : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [inner_warpedSphereSpace, warpedSphereSolitonField_apply, inner_zero_left, mul_zero,
    add_zero, inner_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply,
    RCLike.inner_apply, conj_trivial]
  change NormedSpace.fromTangentSpace p.ofWithMetric.1 (eWS p v).1 *
      (-Real.exp (-2 * p.ofWithMetric.1)) =
    mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) ((f₀ ∘ Prod.fst) ∘ WithMetric.ofWithMetric) p v
  rw [mvfderiv_comp_apply p hf₀d hof, (hf₀ p.ofWithMetric.1).mvfderiv_comp_fst_apply,
    warpedSphereTangentEquiv_apply]
  simp only [Manifold.tangentSpaceProdEquiv_apply, smul_eq_mul]

/-- **Gradient witness (`h' = 0` omission in Section 3.2)**:
`(WarpedSphereSpace, f(t, x) = (1/2) e^{-2t}, 0, 3, -2)` is a GRYS on a `(-1, -2)'`-almost
Kenmotsu manifold with `k = -1 ≠ -2`, whose gradient `-e^{-2t} ξ` is not a constant multiple of
`ξ` (counterexample to Corollary 3.7(1) if `h' ≠ 0` is omitted). -/
theorem isGradientRicciYamabeSoliton_warpedSphere :
    IsGradientRicciYamabeSoliton (𝓘(ℝ, ℝ).prod (𝓡 2))
      (fun p : WarpedSphereSpace ↦ (1 / 2 : ℝ) * Real.exp (-2 * p.ofWithMetric.1)) 0 3 (-2) := by
  have hf_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ) ∞
      (fun p : WarpedSphereSpace ↦ (1 / 2 : ℝ) * Real.exp (-2 * p.ofWithMetric.1)) :=
    contMDiff_const.mul ((Real.contDiff_exp (n := ∞)).contMDiff.comp
      (contMDiff_const.mul (contMDiff_fst.comp (WithMetric.contMDiff_ofWithMetric (k := ∞)))))
  rw [isGradientRicciYamabeSoliton_iff_isRicciYamabeSoliton_mgradient hf_sm,
    mgradient_warpedSpherePotential]
  exact isRicciYamabeSoliton_warpedSphere

/-- On `ℝ ×_{e^t} S²`, `mgradient ((1/2) e^{-2t}) = -e^{-2t} ξ` is not a constant multiple of
`ξ`, refuting Corollary 3.7(1) when `h' = 0` (`k = -1 ≠ -2`). -/
theorem not_const_smul_ξ_warpedSphereSoliton :
    ¬ ∃ c : ℝ, ∀ p : WarpedSphereSpace,
      mgradient (𝓘(ℝ, ℝ).prod (𝓡 2))
          (fun q : WarpedSphereSpace ↦ (1 / 2 : ℝ) * Real.exp (-2 * q.ofWithMetric.1)) p =
        c • warpedSphereKenmotsuStructure.ξ p := by
  rintro ⟨c, hc⟩
  let x₀ : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let p₀ : WarpedSphereSpace := WithMetric.toWithMetric warpedSphereMetric (0, x₀)
  let p₁ : WarpedSphereSpace := WithMetric.toWithMetric warpedSphereMetric (1, x₀)
  have h0 := congrArg (warpedSphereKenmotsuStructure.η p₀) (hc p₀)
  have h1 := congrArg (warpedSphereKenmotsuStructure.η p₁) (hc p₁)
  rw [mgradient_warpedSpherePotential, warpedSphereSolitonField_def, map_smul, map_smul,
    warpedSphereKenmotsuStructure.η_ξ, smul_eq_mul, smul_eq_mul] at h0 h1
  have hp₀ : p₀.ofWithMetric.1 = 0 := rfl
  have hp₁ : p₁.ofWithMetric.1 = 1 := rfl
  rw [hp₀] at h0
  rw [hp₁] at h1
  simp only [mul_zero, Real.exp_zero, mul_one] at h0 h1
  have hexp : Real.exp (-2 : ℝ) = 1 := by linarith
  have hlt : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

end RicciAndSoliton

/-! ### 6. Scalar Curvature of `ℍ²(-4) × ℝ¹` and Refutation of Local Isometry -/

section LocalIsometryRefutation

open scoped TauCeti in
private lemma curvatureTensor_hypNegFourModel (n : ℕ) [T2Space (HypNegFourModel n)]
    (x : HypNegFourModel n) (u v w : TangentSpace 𝓘(ℝ, HypNegFourModelVec n) x) :
    (leviCivitaConnection 𝓘(ℝ, HypNegFourModelVec n) (HypNegFourModel n)).curvatureTensor x u v w =
      (-4 : ℝ) • (inner ℝ v w • u - inner ℝ u w • v) := by
  let gH := hyperbolicModelMetric n (by norm_num : (-4 : ℝ) < 0)
  let _ : RiemannianBundle (fun y : UpperHalfSpace (EuclideanSpace ℝ (Fin n)) ↦
      TangentSpace 𝓘(ℝ, HypNegFourModelVec n) y) := ⟨gH.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, HypNegFourModelVec n) ∞ (HypNegFourModelVec n)
      (fun y : UpperHalfSpace (EuclideanSpace ℝ (Fin n)) ↦
        TangentSpace 𝓘(ℝ, HypNegFourModelVec n) y) := Bundle.instIsContMDiffRiemannianBundle gH
  let Φ := withMetricRiemannianIsometryLocal gH
  have hK : (leviCivitaConnection 𝓘(ℝ, HypNegFourModelVec n)
      (HypNegFourModel n)).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, HypNegFourModelVec n)) (-4) :=
    (Φ.hasConstantSectionalCurvature_iff (-4)).1
      (hasConstantSectionalCurvature_hyperbolicModel n (by norm_num : (-4 : ℝ) < 0))
  exact (hK.hasSectionalCurvatureAt x).curvatureTensor_eq_smul_inner_sub
    (torsion_leviCivitaConnection_eq_zero _) u v w

open scoped TauCeti in
private lemma scalarCurvature_hypNegFourProdEuclideanModel_one
    (q : HypNegFourProdEuclideanModel 1) :
    (let _ : T2Space (HypNegFourModel 1) :=
        (WithMetric.homeomorph
          (hyperbolicModelMetric 1 (by norm_num : (-4 : ℝ) < 0))).isEmbedding.t2Space
     (leviCivitaConnection (𝓘(ℝ, HypNegFourModelVec 1).prod (𝓡 1))
       (HypNegFourProdEuclideanModel 1)).scalarCurvature q) = -8 := by
  let _ : T2Space (HypNegFourModel 1) :=
    (WithMetric.homeomorph
      (hyperbolicModelMetric 1 (by norm_num : (-4 : ℝ) < 0))).isEmbedding.t2Space
  let _ : IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ TangentSpace (𝓡 1) x) :=
    IsContMDiffRiemannianBundle.of_le le_top
  rw [scalarCurvature_leviCivitaConnection_prod, scalarCurvature_leviCivitaConnection_model_space]
  have hH : (leviCivitaConnection 𝓘(ℝ, HypNegFourModelVec 1)
      (HypNegFourModel 1)).scalarCurvature q.1 = -8 := by
    rw [(leviCivitaConnection 𝓘(ℝ, HypNegFourModelVec 1)
        (HypNegFourModel 1)).scalarCurvature_eq_of_curvatureTensor_eq_smul_inner_sub q.1 (-4)
        (fun w u v ↦ curvatureTensor_hypNegFourModel 1 q.1 w u v)]
    have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, HypNegFourModelVec 1) q.1) = 2 := by
      change Module.finrank ℝ (HypNegFourModelVec 1) = 2
      rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 1) × ℝ)).finrank_eq,
        Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
    rw [hdim]; norm_num
  rw [hH, add_zero]

open scoped TauCeti in
/-- **Theorem 3.3 counterexample conclusion (`h' = 0`)**: `ℝ ×_{e^t} S²` is not locally
isometric to `ℍ²(-4) × ℝ¹` (since at `t = 0` its scalar curvature is `-4 ≠ -8`). -/
theorem not_isLocallyIsometricToHypNegFourProdEuclidean_warpedSphere :
    ¬ IsLocallyIsometricToHypNegFourProdEuclidean 1 (𝓘(ℝ, ℝ).prod (𝓡 2)) WarpedSphereSpace := by
  intro hloc
  rw [isLocallyIsometricToHypNegFourProdEuclidean_def] at hloc
  let x₀ : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let p₀ : WarpedSphereSpace := WithMetric.toWithMetric warpedSphereMetric (0, x₀)
  obtain ⟨U, hp₀U, W, ⟨Ψ⟩⟩ := hloc p₀
  let _ : T2Space (HypNegFourModel 1) :=
    (WithMetric.homeomorph
      (hyperbolicModelMetric 1 (by norm_num : (-4 : ℝ) < 0))).isEmbedding.t2Space
  let _ : IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ TangentSpace (𝓡 1) x) :=
    IsContMDiffRiemannianBundle.of_le le_top
  have h1 := (isLocalRiemannianIsometry_subtypeVal (I := 𝓘(ℝ, ℝ).prod (𝓡 2)) U).scalarCurvature_map
    ⟨p₀, hp₀U⟩
  have h2 := Ψ.isLocalRiemannianIsometry.scalarCurvature_map ⟨p₀, hp₀U⟩
  have h3 := (isLocalRiemannianIsometry_subtypeVal
    (I := 𝓘(ℝ, HypNegFourModelVec 1).prod (𝓡 1)) W).scalarCurvature_map (Ψ ⟨p₀, hp₀U⟩)
  have hws := scalarCurvature_warpedSphere_at_zero p₀ rfl
  have hmod := scalarCurvature_hypNegFourProdEuclideanModel_one (Ψ ⟨p₀, hp₀U⟩).1
  linarith

/-- **Packaged counterexample when `h' ≠ 0` is omitted** (literal Theorem 3.3 and Corollary
3.7(1)): `WarpedSphereSpace` (`dim = 3`, `n = 1`) is `(-1, -2)'`-almost Kenmotsu (`k = -1 ≠ -2`),
admits a steady proper `(3, -2)`-RYS/GRYS `V = grad((1/2) e^{-2t}) = -e^{-2t} ξ` with
`2λ - β r ≠ 4nkα` everywhere, fails local isometry to `ℍ²(-4) × ℝ¹`, and `∇f ≠ c ξ`. -/
theorem warpedSphere_theorem3_3_and_cor3_7_without_hPrime :
    warpedSphereKenmotsuStructure.IsKappaMuPrimeAlmostKenmotsu (-1) (-2) ∧
      IsRicciYamabeSoliton (𝓘(ℝ, ℝ).prod (𝓡 2)) warpedSphereSolitonField 0 3 (-2) ∧
      (∀ p : WarpedSphereSpace, 2 * (0 : ℝ) - (-2 : ℝ) *
        (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 2)) WarpedSphereSpace).scalarCurvature p ≠
          4 * 1 * (-1 : ℝ) * 3) ∧
      ¬ IsLocallyIsometricToHypNegFourProdEuclidean 1 (𝓘(ℝ, ℝ).prod (𝓡 2)) WarpedSphereSpace ∧
      IsGradientRicciYamabeSoliton (𝓘(ℝ, ℝ).prod (𝓡 2))
        (fun p : WarpedSphereSpace ↦ (1 / 2 : ℝ) * Real.exp (-2 * p.ofWithMetric.1)) 0 3 (-2) ∧
      ¬ ∃ c : ℝ, ∀ p : WarpedSphereSpace, mgradient (𝓘(ℝ, ℝ).prod (𝓡 2))
        (fun q : WarpedSphereSpace ↦ (1 / 2 : ℝ) * Real.exp (-2 * q.ofWithMetric.1)) p =
          c • warpedSphereKenmotsuStructure.ξ p :=
  ⟨isKappaMuPrimeAlmostKenmotsu_warpedSphere, isRicciYamabeSoliton_warpedSphere,
    two_mul_lam_sub_beta_mul_scalarCurvature_ne_warpedSphere,
    not_isLocallyIsometricToHypNegFourProdEuclidean_warpedSphere,
    isGradientRicciYamabeSoliton_warpedSphere, not_const_smul_ξ_warpedSphereSoliton⟩

end LocalIsometryRefutation
end Papers.arxiv_2005_02322
end
