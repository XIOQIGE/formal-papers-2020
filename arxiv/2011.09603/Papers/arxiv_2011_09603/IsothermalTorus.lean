module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir A. Sharafutdinov, "Killing tensor
   fields of third rank on a two-dimensional Riemannian torus", arXiv:2011.09603v1,
   https://arxiv.org/abs/2011.09603. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Papers.arxiv_2011_09603.KillingTensors
public import Papers.arxiv_2011_09603.LatticeFourier
public import TauCeti.Algebra.Module.ZLattice.Quotient
public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Descent
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Laplacian
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.WithMetric
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Conformal
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Isothermal Riemannian Tori, Covering Descent, and Conformal Coordinate Formulas

This module constructs `(ℂ / Γ, λ |dz|²)` and `(ℂ, λ |dz|²)` on canonical `TauCeti` Riemannian
manifold carriers (`arXiv:2011.09603v1`, Sections 1–2), proved under standard Lean axioms, together
with covering pullback/descent for symmetric tensor fields and Killing fields, 2D isothermal
formulas for `leviCivitaConnection`, `innerDeriv`, `hessian`, `laplaceBeltrami`, and Eq. (2.1),
and Killing vector fields and reducible rank-`3` Killing tensors for 1D profiles
Eqs. (1.3)/(1.9).

## Main declarations

* `Torus2D`, `euclideanPlaneMetric`, `isothermalPlaneMetric`, `IsothermalPlane`,
  `isothermalTorusMetric`, `IsothermalRiemannianTorus`, `IsLiouvilleFactor`
  (Eqs. (1.2), (1.4)).
* `torusCover`, `isLocalRiemannianIsometry_torusCover`, `IsPeriodicSymmetricTensorField`,
  `IsPeriodicVectorField`, `pullbackSymmetricTensor`, `descendSymmetricTensor`,
  `exists_nonzero_killingTensor_torus_iff_periodic_plane`,
  `exists_nonzero_killingField_torus_iff_periodic_plane`.
* `partialX`, `partialY`, `conformalChristoffel`, `conformalAccel`,
  `leviCivitaConnection_isothermalPlane_apply`, `innerDeriv_isothermalPlane_diag`,
  `hessian_isothermalPlane_apply`, `laplaceBeltrami_isothermalPlane_apply`,
  `tracelessHessianPlane`, `sourceTensorTc`, `tracelessHessianPlane_eq_sourceTensorTc_iff`
  (Section 2, Eq. (2.1)).
* `exists_nonzero_killingField_of_isOneDimensionalPeriodic`,
  `exists_reducible_rank3_killingTensor_of_isOneDimensionalPeriodic` (Eqs. (1.3), (1.9)).

## Source correspondence

Eqs. (1.2), (1.3), (1.4), (1.9), Section 2, and Eq. (2.1)
of `arXiv:2011.09603v1` match the declarations listed above.
-/

public section
noncomputable section

open Bundle CovariantDerivative Function Manifold Module Set TauCeti TauCeti.Manifold
open TauCeti.WithMetric VectorField
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2011_09603

/-- A metric-indexed copy `TauCeti.WithMetric g` of a Hausdorff manifold is Hausdorff. -/
scoped instance instT2SpaceWithMetric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] [T2Space M] {n : ℕ∞ω}
    {g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)} :
    T2Space (TauCeti.WithMetric g) :=
  T2Space.of_injective_continuous ofWithMetric_injective continuous_ofWithMetric

/-! ### Part 1: Isothermal plane and 2-torus Riemannian carriers -/

/-- The smooth two-dimensional torus `ℂ / Γ` obtained as the orbit space of `Γ` acting on `ℂ`. -/
abbrev Torus2D (Γ : Submodule ℤ ℂ) : Type := AddAction.orbitRel.Quotient Γ ℂ
/-- The standard flat Euclidean metric `|dz|² = dx² + dy²` on `ℂ` at `C^∞` regularity. -/
def euclideanPlaneMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun x : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
  (riemannianMetricVectorSpace ℂ).ofLE (by simp)
/-- The smooth isothermal Riemannian metric `λ(z) |dz|²` on `ℂ`. -/
def isothermalPlaneMetric {lam : ℂ → ℝ} (hlam : ContDiff ℝ ∞ lam) (hpos : ∀ z, 0 < lam z) :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun x : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
  euclideanPlaneMetric.rescale lam (contMDiff_iff_contDiff.mpr hlam) hpos
/-- The plane `ℂ` equipped with the isothermal Riemannian metric `λ(z) |dz|²`. -/
abbrev IsothermalPlane {lam : ℂ → ℝ} (hlam : ContDiff ℝ ∞ lam) (hpos : ∀ z, 0 < lam z) : Type :=
  TauCeti.WithMetric (isothermalPlaneMetric hlam hpos)

section PlaneBase

variable {lam : ℂ → ℝ} {hlam : ContDiff ℝ ∞ lam} {hpos : ∀ z, 0 < lam z}

/-- Canonical linear equivalence identifying `T_x (IsothermalPlane hlam hpos)` with `ℂ`. -/
def planeTangentEquiv (x : IsothermalPlane hlam hpos) : TangentSpace 𝓘(ℝ, ℂ) x ≃L[ℝ] ℂ where
  toLinearMap := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.ofWithMetric).toLinearMap.comp
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ofWithMetric x).toLinearMap
  invFun v := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toWithMetric _) x.ofWithMetric
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x.ofWithMetric).symm v)
  left_inv v := by
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toWithMetric _) x.ofWithMetric
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x.ofWithMetric).symm
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.ofWithMetric
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ofWithMetric x v))) = v
    simp
  right_inv v := by
    change NormedSpace.fromTangentSpace (𝕜 := ℝ) x.ofWithMetric
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ofWithMetric x (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toWithMetric _)
        x.ofWithMetric ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x.ofWithMetric).symm v))) = v
    rw [mfderiv_ofWithMetric_apply, mfderiv_toWithMetric_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  continuous_toFun := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.ofWithMetric).continuous.comp
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ofWithMetric x).continuous
  continuous_invFun := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toWithMetric _) x.ofWithMetric).continuous.comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.ofWithMetric).symm.continuous
theorem planeTangentEquiv_apply (x : IsothermalPlane hlam hpos) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    planeTangentEquiv x v = NormedSpace.fromTangentSpace (𝕜 := ℝ) x.ofWithMetric
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ofWithMetric x v) := by rfl
theorem planeTangentEquiv_symm_apply (x : IsothermalPlane hlam hpos) (v : ℂ) :
    (planeTangentEquiv x).symm v = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toWithMetric _) x.ofWithMetric
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x.ofWithMetric).symm v) := by rfl

/-- Inner product formula on `IsothermalPlane hlam hpos`: `⟪v, w⟫ = λ(x) ⟪v, w⟫_eucl`. -/
theorem inner_isothermalPlane (x : IsothermalPlane hlam hpos) (v w : TangentSpace 𝓘(ℝ, ℂ) x) :
    inner ℝ v w = lam x.ofWithMetric * inner ℝ (planeTangentEquiv x v) (planeTangentEquiv x w) := by
  rw [WithMetric.inner_def]; dsimp only [isothermalPlaneMetric, euclideanPlaneMetric]
  rw [ContMDiffRiemannianMetric.rescale_inner, ContMDiffRiemannianMetric.ofLE_inner]; rfl
@[simp] theorem inner_planeTangentEquiv_symm (x : IsothermalPlane hlam hpos) (u w : ℂ) :
    inner ℝ ((planeTangentEquiv x).symm u) ((planeTangentEquiv x).symm w) =
      lam x.ofWithMetric * inner ℝ u w := by
  rw [inner_isothermalPlane, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Smoothness of a vector field on `IsothermalPlane` is equivalent to `ContDiff ℝ ∞` of its
coordinate representation through `planeTangentEquiv`. -/
theorem contMDiff_planeVectorField_iff
    (Y : Π x : IsothermalPlane hlam hpos, TangentSpace 𝓘(ℝ, ℂ) x) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞ (T% Y) ↔
      ContDiff ℝ ∞ (fun z : ℂ ↦ planeTangentEquiv (toWithMetric _ z) (Y (toWithMetric _ z))) := by
  have htriv (x y : IsothermalPlane hlam hpos) :
      (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x ⟨y, Y y⟩).2 = planeTangentEquiv y (Y y) := by
    rw [WithMetric.trivializationAt_apply_snd, planeTangentEquiv_apply, mfderiv_ofWithMetric_apply,
      trivializationAt_model_space_apply]
    exact (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) y.ofWithMetric (Y y)).symm
  refine ⟨fun hY ↦ contMDiff_iff_contDiff.mp fun z ↦ ?_, fun hY x ↦ ?_⟩
  · simpa only [comp_def, htriv] using (Bundle.contMDiffAt_totalSpace_iff.mp
      ((hY (toWithMetric _ z)).comp z contMDiff_toWithMetric.contMDiffAt)).2
  · rw [Bundle.contMDiffAt_totalSpace_iff]; refine ⟨contMDiffAt_id, ?_⟩
    simpa only [htriv, comp_def, toWithMetric_ofWithMetric] using
      ((contMDiff_iff_contDiff.mpr hY).comp contMDiff_ofWithMetric) x

end PlaneBase

private theorem mfderiv_vadd_complex_apply {Γ : Submodule ℤ ℂ} (γ : Γ) (z : ℂ)
    (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ +ᵥ z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (γ +ᵥ · : ℂ → ℂ) z v) =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) z v := by
  have hhas : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (γ +ᵥ · : ℂ → ℂ) z
      (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) z)) :=
    ((hasFDerivAt_id z).const_add (γ : ℂ)).hasMFDerivAt
  rw [hhas.mfderiv]; rfl

private theorem isothermalPlaneMetric_compat (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ]
    {lam : ℂ → ℝ} (hlam : ContDiff ℝ ∞ lam) (hpos : ∀ z, 0 < lam z)
    (hper : IsLatticePeriodic Γ lam) (z z' : ℂ) (v w : TangentSpace 𝓘(ℝ, ℂ) z)
    (v' w' : TangentSpace 𝓘(ℝ, ℂ) z')
    (hz : Quotient.mk (AddAction.orbitRel Γ ℂ) z = Quotient.mk (AddAction.orbitRel Γ ℂ) z')
    (hv : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Quotient.mk (AddAction.orbitRel Γ ℂ)) z v =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Quotient.mk (AddAction.orbitRel Γ ℂ)) z' v')
    (hw : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Quotient.mk (AddAction.orbitRel Γ ℂ)) z w =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Quotient.mk (AddAction.orbitRel Γ ℂ)) z' w') :
    (isothermalPlaneMetric hlam hpos).inner z v w =
      (isothermalPlaneMetric hlam hpos).inner z' v' w' := by
  obtain ⟨γ, hγ⟩ := Quotient.exact hz.symm; dsimp only at hγ; subst hγ
  have hq := TauCeti.isLocalDiffeomorph_addQuotientMk (I := 𝓘(ℝ, ℂ)) (n := (1 : ℕ∞ω)) (G := Γ)
    (M := ℂ)
  have h1 : (1 : ℕ∞ω) ≠ 0 := by simp
  have hmap (u : TangentSpace 𝓘(ℝ, ℂ) z) (u' : TangentSpace 𝓘(ℝ, ℂ) (γ +ᵥ z))
      (hu : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Quotient.mk (AddAction.orbitRel Γ ℂ)) z u =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Quotient.mk (AddAction.orbitRel Γ ℂ)) (γ +ᵥ z) u') :
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ +ᵥ z) u' =
        NormedSpace.fromTangentSpace (𝕜 := ℝ) z u := by
    have heq : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (γ +ᵥ · : ℂ → ℂ) z u = u' :=
      (hq.isInvertible_mfderiv h1 (γ +ᵥ z)).injective <| by
        rw [TauCeti.mfderiv_addQuotientMk_vadd_apply h1 ((hq (γ +ᵥ z)).mdifferentiableAt h1), hu]
    rw [← heq, mfderiv_vadd_complex_apply]
  have hlam_eq : lam (γ +ᵥ z) = lam z := by
    change lam ((γ : ℂ) + z) = lam z; rw [add_comm]; exact (isLatticePeriodic_iff.mp hper) γ γ.2 z
  dsimp only [isothermalPlaneMetric, euclideanPlaneMetric]
  simp only [ContMDiffRiemannianMetric.rescale_inner, ContMDiffRiemannianMetric.ofLE_inner, hlam_eq]
  change lam z * inner ℝ (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v)
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z w) =
    lam z * inner ℝ (NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ +ᵥ z) v')
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ +ᵥ z) w')
  rw [hmap v v' hv, hmap w w' hw]

/-- The smooth isothermal Riemannian metric on `Torus2D Γ = ℂ / Γ` descended from `λ(z) |dz|²`. -/
def isothermalTorusMetric (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ]
    {lam : ℂ → ℝ} (hlam : ContDiff ℝ ∞ lam) (hpos : ∀ z, 0 < lam z)
    (hper : IsLatticePeriodic Γ lam) :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun x : Torus2D Γ ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
  (isothermalPlaneMetric hlam hpos).descend
    (by
      simpa using TauCeti.isLocalDiffeomorph_addQuotientMk
        (I := 𝓘(ℝ, ℂ)) (n := (∞ : ℕ∞ω)) (G := Γ) (M := ℂ))
    Quotient.mk_surjective (isothermalPlaneMetric_compat Γ hlam hpos hper)

/-- The two-dimensional isothermal Riemannian torus `(ℂ / Γ, λ |dz|²)`. -/
abbrev IsothermalRiemannianTorus (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ]
    {lam : ℂ → ℝ} (hlam : ContDiff ℝ ∞ lam) (hpos : ∀ z, 0 < lam z)
    (hper : IsLatticePeriodic Γ lam) : Type :=
  TauCeti.WithMetric (isothermalTorusMetric Γ hlam hpos hper)

/-- A conformal factor `λ : ℂ → ℝ` is a Liouville factor if `λ(x + i y) = μ(x) + ν(y)` for smooth
non-constant `μ, ν : ℝ → ℝ`. -/
def IsLiouvilleFactor (lam : ℂ → ℝ) : Prop :=
  ∃ μ ν : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ ContDiff ℝ ∞ ν ∧
    (∃ x₁ x₂, μ x₁ ≠ μ x₂) ∧ (∃ y₁ y₂, ν y₁ ≠ ν y₂) ∧ ∀ z : ℂ, lam z = μ z.re + ν z.im
theorem isLiouvilleFactor_def (lam : ℂ → ℝ) :
    IsLiouvilleFactor lam = (∃ μ ν : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ ContDiff ℝ ∞ ν ∧
      (∃ x₁ x₂, μ x₁ ≠ μ x₂) ∧ (∃ y₁ y₂, ν y₁ ≠ ν y₂) ∧ ∀ z : ℂ, lam z = μ z.re + ν z.im) := by rfl
@[simp] theorem isLiouvilleFactor_iff {lam : ℂ → ℝ} :
    IsLiouvilleFactor lam ↔ ∃ μ ν : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ ContDiff ℝ ∞ ν ∧
      (∃ x₁ x₂, μ x₁ ≠ μ x₂) ∧ (∃ y₁ y₂, ν y₁ ≠ ν y₂) ∧ ∀ z : ℂ, lam z = μ z.re + ν z.im := by rfl

/-! ### Part 2: Covering projection, global framing, and pullback/descent -/

section PeriodicityDefs

variable {lam : ℂ → ℝ} {hlam : ContDiff ℝ ∞ lam} {hpos : ∀ z, 0 < lam z}

/-- A symmetric tensor field on `IsothermalPlane` is `Γ`-periodic if its coordinate components in
`planeTangentEquiv` are invariant under all `γ ∈ Γ`. -/
def IsPeriodicSymmetricTensorField (Γ : Submodule ℤ ℂ) {m : ℕ}
    (f : SymmetricTensorField 𝓘(ℝ, ℂ) (IsothermalPlane hlam hpos) m) : Prop :=
  ∀ γ ∈ Γ, ∀ (z : ℂ) (v : Fin m → ℂ),
    f (toWithMetric _ (z + γ)) (fun i ↦ (planeTangentEquiv _).symm (v i)) =
      f (toWithMetric _ z) (fun i ↦ (planeTangentEquiv _).symm (v i))
theorem isPeriodicSymmetricTensorField_def (Γ : Submodule ℤ ℂ) {m : ℕ}
    (f : SymmetricTensorField 𝓘(ℝ, ℂ) (IsothermalPlane hlam hpos) m) :
    IsPeriodicSymmetricTensorField Γ f = (∀ γ ∈ Γ, ∀ (z : ℂ) (v : Fin m → ℂ),
      f (toWithMetric _ (z + γ)) (fun i ↦ (planeTangentEquiv _).symm (v i)) =
        f (toWithMetric _ z) (fun i ↦ (planeTangentEquiv _).symm (v i))) := by rfl
@[simp] theorem isPeriodicSymmetricTensorField_iff {Γ : Submodule ℤ ℂ} {m : ℕ}
    {f : SymmetricTensorField 𝓘(ℝ, ℂ) (IsothermalPlane hlam hpos) m} :
    IsPeriodicSymmetricTensorField Γ f ↔ ∀ γ ∈ Γ, ∀ (z : ℂ) (v : Fin m → ℂ),
      f (toWithMetric _ (z + γ)) (fun i ↦ (planeTangentEquiv _).symm (v i)) =
        f (toWithMetric _ z) (fun i ↦ (planeTangentEquiv _).symm (v i)) := by rfl

/-- A vector field on `IsothermalPlane` is `Γ`-periodic if its coordinate representation is. -/
def IsPeriodicVectorField (Γ : Submodule ℤ ℂ)
    (X : Π x : IsothermalPlane hlam hpos, TangentSpace 𝓘(ℝ, ℂ) x) : Prop :=
  ∀ γ ∈ Γ, ∀ z : ℂ, planeTangentEquiv (toWithMetric _ (z + γ)) (X (toWithMetric _ (z + γ))) =
    planeTangentEquiv (toWithMetric _ z) (X (toWithMetric _ z))
theorem isPeriodicVectorField_def (Γ : Submodule ℤ ℂ)
    (X : Π x : IsothermalPlane hlam hpos, TangentSpace 𝓘(ℝ, ℂ) x) :
    IsPeriodicVectorField Γ X = (∀ γ ∈ Γ, ∀ z : ℂ,
      planeTangentEquiv (toWithMetric _ (z + γ)) (X (toWithMetric _ (z + γ))) =
        planeTangentEquiv (toWithMetric _ z) (X (toWithMetric _ z))) := by rfl
@[simp] theorem isPeriodicVectorField_iff {Γ : Submodule ℤ ℂ}
    {X : Π x : IsothermalPlane hlam hpos, TangentSpace 𝓘(ℝ, ℂ) x} :
    IsPeriodicVectorField Γ X ↔ ∀ γ ∈ Γ, ∀ z : ℂ,
      planeTangentEquiv (toWithMetric _ (z + γ)) (X (toWithMetric _ (z + γ))) =
        planeTangentEquiv (toWithMetric _ z) (X (toWithMetric _ z)) := by rfl

/-- The constant vector field with coordinate value `v ∈ ℂ` on `IsothermalPlane hlam hpos`. -/
def planeConstField (hlam : ContDiff ℝ ∞ lam) (hpos : ∀ z, 0 < lam z) (v : ℂ) :
    Π x : IsothermalPlane hlam hpos, TangentSpace 𝓘(ℝ, ℂ) x :=
  fun x ↦ (planeTangentEquiv x).symm v
@[simp] theorem planeTangentEquiv_planeConstField (v : ℂ) (x : IsothermalPlane hlam hpos) :
    planeTangentEquiv x (planeConstField hlam hpos v x) = v :=
  (planeTangentEquiv x).apply_symm_apply v
theorem contMDiff_planeConstField (v : ℂ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞ (T% (planeConstField hlam hpos v)) := by
  rw [contMDiff_planeVectorField_iff]
  simpa only [planeTangentEquiv_planeConstField] using contDiff_const
theorem isPeriodic_planeConstField (Γ : Submodule ℤ ℂ) (v : ℂ) :
    IsPeriodicVectorField Γ (planeConstField hlam hpos v) := fun _ _ _ ↦ by
  simp only [planeTangentEquiv_planeConstField]

private theorem contMDiff_planeMultilinear_eval {m : ℕ}
    (T : Π x : IsothermalPlane hlam hpos,
      ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ TangentSpace 𝓘(ℝ, ℂ) x) ℝ)
    (hbasis : ∀ p : Fin m → Fin 2, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞
      (fun x ↦ T x (fun i ↦ (planeTangentEquiv x).symm ((![1, Complex.I] : Fin 2 → ℂ) (p i)))))
    (Y : Fin m → Π x : IsothermalPlane hlam hpos, TangentSpace 𝓘(ℝ, ℂ) x)
    (hY : ∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞ (T% (Y i))) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (fun x ↦ T x (fun i ↦ Y i x)) := by
  let e : Fin 2 → ℂ := ![1, Complex.I]
  let coeff (i : Fin m) (j : Fin 2) (x : IsothermalPlane hlam hpos) : ℝ :=
    if j = 0 then (planeTangentEquiv x (Y i x)).re else (planeTangentEquiv x (Y i x)).im
  have hcoeff (i : Fin m) (j : Fin 2) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (coeff i j) := by
    have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun x ↦ planeTangentEquiv x (Y i x)) :=
      (contMDiff_iff_contDiff.mpr ((contMDiff_planeVectorField_iff (Y i)).mp (hY i))).comp
        contMDiff_ofWithMetric
    fin_cases j
    · exact (contMDiff_iff_contDiff.mpr Complex.reCLM.contDiff).comp hc
    · exact (contMDiff_iff_contDiff.mpr Complex.imCLM.contDiff).comp hc
  have hfun : (fun x ↦ T x (fun i ↦ Y i x)) = fun x ↦ ∑ p : Fin m → Fin 2,
      (∏ i : Fin m, coeff i (p i) x) * T x (fun i ↦ (planeTangentEquiv x).symm (e (p i))) :=
    funext fun x ↦ by
      have h1 : (fun i ↦ Y i x) = fun i ↦ ∑ j ∈ (Finset.univ : Finset (Fin 2)),
          coeff i j x • (planeTangentEquiv x).symm (e j) := funext fun i ↦
        (planeTangentEquiv x).injective <| by
          rw [Fin.sum_univ_two, map_add, map_smul, map_smul, ContinuousLinearEquiv.apply_symm_apply,
            ContinuousLinearEquiv.apply_symm_apply]
          apply Complex.ext <;> simp [coeff, e, Complex.real_smul]
      rw [h1, ContinuousMultilinearMap.map_sum_finset]
      refine Finset.sum_congr (by ext p; simp) fun p _ ↦ ?_
      rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  rw [hfun]; exact ContMDiff.sum fun p _ ↦ (ContMDiff.prod fun i _ ↦ hcoeff i (p i)).mul (hbasis p)

end PeriodicityDefs

section CoverMap

variable (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ]
  {lam : ℂ → ℝ} (hlam : ContDiff ℝ ∞ lam) (hpos : ∀ z, 0 < lam z) (hper : IsLatticePeriodic Γ lam)

/-- The universal Riemannian covering projection from `(ℂ, λ |dz|²)` onto `(ℂ / Γ, λ |dz|²)`. -/
def torusCover : IsothermalPlane hlam hpos → IsothermalRiemannianTorus Γ hlam hpos hper :=
  toWithMetric (isothermalTorusMetric Γ hlam hpos hper) ∘
    Quotient.mk (AddAction.orbitRel Γ ℂ) ∘ ofWithMetric
theorem torusCover_surjective : Surjective (torusCover Γ hlam hpos hper) := fun y ↦ by
  obtain ⟨z, hz⟩ := Quotient.mk_surjective y.ofWithMetric
  exact ⟨toWithMetric _ z, by simp only [torusCover, comp_apply, hz, toWithMetric_ofWithMetric]⟩
theorem torusCover_add {γ : ℂ} (hγ : γ ∈ Γ) (z : ℂ) :
    torusCover Γ hlam hpos hper (toWithMetric _ (z + γ)) =
      torusCover Γ hlam hpos hper (toWithMetric _ z) := by
  simp only [torusCover, comp_apply]; exact congrArg _ (Quotient.sound ⟨⟨γ, hγ⟩, add_comm γ z⟩)

theorem isLocalDiffeomorph_torusCover :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (torusCover Γ hlam hpos hper) := fun x ↦ by
  have h1 : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ofWithMetric : IsothermalPlane hlam hpos → ℂ) :=
    by simpa only [WithMetric.coe_diffeomorph] using
      (WithMetric.diffeomorph (isothermalPlaneMetric hlam hpos) ∞).isLocalDiffeomorph
  have h2 : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (toWithMetric (isothermalTorusMetric Γ hlam hpos hper)) := by
    simpa only [WithMetric.coe_diffeomorph_symm] using
      (WithMetric.diffeomorph (isothermalTorusMetric Γ hlam hpos hper) ∞).symm.isLocalDiffeomorph
  exact IsLocalDiffeomorphAt.comp (hf := h1 x) (hg := IsLocalDiffeomorphAt.comp
    (hf := TauCeti.isLocalDiffeomorph_addQuotientMk (I := 𝓘(ℝ, ℂ)) (n := (∞ : ℕ∞ω)) (G := Γ)
      (M := ℂ) x.ofWithMetric) (hg := h2 _))

private theorem mfderiv_ofWithMetric_mfderiv_torusCover (x : IsothermalPlane hlam hpos)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ofWithMetric (torusCover Γ hlam hpos hper x)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusCover Γ hlam hpos hper) x v) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Quotient.mk (AddAction.orbitRel Γ ℂ)) x.ofWithMetric
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ofWithMetric x v) := by
  have h1 := (hasMFDerivAt_ofWithMetric x).mdifferentiableAt
  have h2 := (TauCeti.isLocalDiffeomorph_addQuotientMk (I := 𝓘(ℝ, ℂ)) (n := (∞ : ℕ∞ω)) (G := Γ)
    (M := ℂ) x.ofWithMetric).mdifferentiableAt (by simp)
  have h3 := (hasMFDerivAt_toWithMetric (g := isothermalTorusMetric Γ hlam hpos hper)
    (Quotient.mk (AddAction.orbitRel Γ ℂ) x.ofWithMetric)).mdifferentiableAt
  change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ofWithMetric (toWithMetric _ _) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
    (toWithMetric _ ∘ (Quotient.mk (AddAction.orbitRel Γ ℂ) ∘ ofWithMetric)) x v) = _
  rw [mfderiv_comp_apply x h3 (h2.comp x h1), comp_apply, mfderiv_ofWithMetric_mfderiv_toWithMetric,
    mfderiv_comp_apply x h2 h1]

/-- The covering projection `torusCover` is a local Riemannian isometry. -/
theorem isLocalRiemannianIsometry_torusCover :
    TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusCover Γ hlam hpos hper) where
  contMDiff := (isLocalDiffeomorph_torusCover Γ hlam hpos hper).contMDiff
  isInvertible_mfderiv x :=
    (isLocalDiffeomorph_torusCover Γ hlam hpos hper).isInvertible_mfderiv (by simp) x
  inner_mfderiv x v w := by
    rw [WithMetric.inner_def, mfderiv_ofWithMetric_mfderiv_torusCover,
      mfderiv_ofWithMetric_mfderiv_torusCover]
    change (isothermalTorusMetric Γ hlam hpos hper).inner
      (Quotient.mk (AddAction.orbitRel Γ ℂ) x.ofWithMetric) _ _ = _
    rw [isothermalTorusMetric, ContMDiffRiemannianMetric.descend_inner_mfderiv,
      ← WithMetric.inner_def]

end CoverMap

section CoveringTheory

variable {Γ : Submodule ℤ ℂ} [DiscreteTopology Γ]
  {lam : ℂ → ℝ} {hlam : ContDiff ℝ ∞ lam} {hpos : ∀ z, 0 < lam z} {hper : IsLatticePeriodic Γ lam}

private theorem exists_lattice_shift_of_torusCover_eq {x₁ x₂ : IsothermalPlane hlam hpos}
    (h : torusCover Γ hlam hpos hper x₁ = torusCover Γ hlam hpos hper x₂) :
    ∃ γ ∈ Γ, x₁ = toWithMetric (isothermalPlaneMetric hlam hpos) (x₂.ofWithMetric + γ) := by
  obtain ⟨γ, hγ⟩ := Quotient.exact (toWithMetric_injective _ h)
  change (γ : ℂ) + x₂.ofWithMetric = x₁.ofWithMetric at hγ
  exact ⟨γ, γ.2, ofWithMetric_injective (by rw [ofWithMetric_toWithMetric, add_comm, hγ])⟩
private theorem eqRec_cle_apply {α : Type*} {P : α → Type*} [∀ a, TopologicalSpace (P a)]
    [∀ a, AddCommMonoid (P a)] [∀ a, Module ℝ (P a)] {V : Type*} [TopologicalSpace V]
    [AddCommMonoid V] [Module ℝ V] {a b : α} (h : a = b) (e : V ≃L[ℝ] P a) (v : V) :
    (h ▸ e : V ≃L[ℝ] P b) v = h ▸ (e v) := by cases h; rfl
private theorem mfderiv_ofWithMetric_eqRec {y₁ y₂ : IsothermalRiemannianTorus Γ hlam hpos hper}
    (h : y₁ = y₂) (v : TangentSpace 𝓘(ℝ, ℂ) y₁) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ofWithMetric y₂ (h ▸ v) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ofWithMetric y₁ v := by cases h; rfl

/-- Canonical global framing `T_y (IsothermalRiemannianTorus Γ hlam hpos hper) ≃L[ℝ] ℂ`
descending `planeTangentEquiv` along `torusCover`. -/
def torusTangentEquiv (y : IsothermalRiemannianTorus Γ hlam hpos hper) :
    TangentSpace 𝓘(ℝ, ℂ) y ≃L[ℝ] ℂ :=
  let x := surjInv (torusCover_surjective Γ hlam hpos hper) y
  let hx := surjInv_eq (torusCover_surjective Γ hlam hpos hper) y
  let e := ((isLocalRiemannianIsometry_torusCover Γ hlam hpos hper).isInvertible_mfderiv x).choose
  (hx ▸ e).symm.trans (planeTangentEquiv x)

theorem torusTangentEquiv_symm_torusCover (x : IsothermalPlane hlam hpos) (u : ℂ) :
    (torusTangentEquiv (torusCover Γ hlam hpos hper x)).symm u =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusCover Γ hlam hpos hper) x ((planeTangentEquiv x).symm u) := by
  let cov := torusCover Γ hlam hpos hper
  let x' := surjInv (torusCover_surjective Γ hlam hpos hper) (cov x)
  have hx' : torusCover Γ hlam hpos hper x' = torusCover Γ hlam hpos hper x :=
    surjInv_eq (torusCover_surjective Γ hlam hpos hper) (cov x)
  have hinv := (isLocalRiemannianIsometry_torusCover Γ hlam hpos hper).isInvertible_mfderiv x'
  have hinj : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ofWithMetric (cov x)) := fun a b hab ↦ by
    simpa only [mfderiv_toWithMetric_mfderiv_ofWithMetric] using congrArg
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toWithMetric (isothermalTorusMetric Γ hlam hpos hper))
        (cov x).ofWithMetric) hab
  apply hinj
  have hspec (w : TangentSpace 𝓘(ℝ, ℂ) x') : hinv.choose w = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) cov x' w := by
    rw [← ContinuousLinearEquiv.coe_coe, hinv.choose_spec]
  change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ofWithMetric (cov x)
      ((hx' ▸ hinv.choose) ((planeTangentEquiv x').symm u)) = _
  rw [eqRec_cle_apply, mfderiv_ofWithMetric_eqRec, hspec,
    mfderiv_ofWithMetric_mfderiv_torusCover, mfderiv_ofWithMetric_mfderiv_torusCover]
  obtain ⟨γ, hγ⟩ := Quotient.exact (toWithMetric_injective _ hx'); dsimp only at hγ
  have hstep (y : IsothermalPlane hlam hpos) :
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ofWithMetric y ((planeTangentEquiv y).symm u) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y.ofWithMetric).symm u := by
    rw [planeTangentEquiv_symm_apply, mfderiv_ofWithMetric_apply, mfderiv_toWithMetric_apply]
  rw [hstep x', hstep x]
  have hvadd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (γ +ᵥ · : ℂ → ℂ) x.ofWithMetric
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x.ofWithMetric).symm u) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ +ᵥ x.ofWithMetric)).symm u :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ +ᵥ x.ofWithMetric)).injective <| by
      rw [mfderiv_vadd_complex_apply, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply]
  have hq := TauCeti.isLocalDiffeomorph_addQuotientMk (I := 𝓘(ℝ, ℂ)) (n := (1 : ℕ∞ω)) (G := Γ)
    (M := ℂ)
  have htrans := TauCeti.mfderiv_addQuotientMk_vadd_apply (by simp : (1 : ℕ∞ω) ≠ 0)
    ((hq (γ +ᵥ x.ofWithMetric)).mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x.ofWithMetric).symm u)
  rw [hvadd] at htrans; exact hγ ▸ htrans

@[simp] theorem torusTangentEquiv_mfderiv (x : IsothermalPlane hlam hpos)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    torusTangentEquiv (torusCover Γ hlam hpos hper x)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusCover Γ hlam hpos hper) x v) = planeTangentEquiv x v := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply] using
    (congrArg (torusTangentEquiv (torusCover Γ hlam hpos hper x))
      (torusTangentEquiv_symm_torusCover (hper := hper) x (planeTangentEquiv x v))).symm

/-- Descent of a `Γ`-periodic vector field on `IsothermalPlane` to `IsothermalRiemannianTorus`. -/
def descendVectorField (hper : IsLatticePeriodic Γ lam)
    (X : Π x : IsothermalPlane hlam hpos, TangentSpace 𝓘(ℝ, ℂ) x) :
    Π y : IsothermalRiemannianTorus Γ hlam hpos hper, TangentSpace 𝓘(ℝ, ℂ) y :=
  fun y ↦ (torusTangentEquiv y).symm (planeTangentEquiv
    (surjInv (torusCover_surjective Γ hlam hpos hper) y)
    (X (surjInv (torusCover_surjective Γ hlam hpos hper) y)))
theorem descendVectorField_torusCover
    {X : Π x : IsothermalPlane hlam hpos, TangentSpace 𝓘(ℝ, ℂ) x}
    (hperX : IsPeriodicVectorField Γ X) (x : IsothermalPlane hlam hpos) :
    descendVectorField hper X (torusCover Γ hlam hpos hper x) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusCover Γ hlam hpos hper) x (X x) := by
  obtain ⟨γ, hγ, hx'⟩ := exists_lattice_shift_of_torusCover_eq
    (surjInv_eq (torusCover_surjective Γ hlam hpos hper) (torusCover Γ hlam hpos hper x))
  have hcoord : planeTangentEquiv _ (X (surjInv (torusCover_surjective Γ hlam hpos hper)
      (torusCover Γ hlam hpos hper x))) = planeTangentEquiv x (X x) := by
    rw [hx']; simpa only [toWithMetric_ofWithMetric] using
      (isPeriodicVectorField_iff.mp hperX) γ hγ x.ofWithMetric
  change (torusTangentEquiv (torusCover Γ hlam hpos hper x)).symm _ = _
  rw [hcoord, torusTangentEquiv_symm_torusCover, ContinuousLinearEquiv.symm_apply_apply]
theorem mpullback_descendVectorField
    {X : Π x : IsothermalPlane hlam hpos, TangentSpace 𝓘(ℝ, ℂ) x}
    (hperX : IsPeriodicVectorField Γ X) :
    mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusCover Γ hlam hpos hper)
      (descendVectorField hper X) = X := funext fun x ↦
  ((isLocalRiemannianIsometry_torusCover Γ hlam hpos hper).mpullback_apply_eq_iff _ _).mpr
    (descendVectorField_torusCover hperX x)
theorem isPeriodic_mpullback_torusCover
    (Y : Π y : IsothermalRiemannianTorus Γ hlam hpos hper, TangentSpace 𝓘(ℝ, ℂ) y) :
    IsPeriodicVectorField Γ (mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusCover Γ hlam hpos hper) Y) := by
  intro γ hγ z
  have hiso := isLocalRiemannianIsometry_torusCover Γ hlam hpos hper
  have h1 := torusTangentEquiv_mfderiv (hper := hper) (toWithMetric _ (z + γ))
    (mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusCover Γ hlam hpos hper) Y (toWithMetric _ (z + γ)))
  have h2 := torusTangentEquiv_mfderiv (hper := hper) (toWithMetric _ z)
    (mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusCover Γ hlam hpos hper) Y (toWithMetric _ z))
  rw [hiso.mfderiv_apply_mpullback] at h1 h2
  rw [← h1, ← h2, torusCover_add Γ hlam hpos hper hγ z]
theorem descendVectorField_mpullback
    (Y : Π y : IsothermalRiemannianTorus Γ hlam hpos hper, TangentSpace 𝓘(ℝ, ℂ) y) :
    descendVectorField hper
      (mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusCover Γ hlam hpos hper) Y) = Y := funext fun y ↦ by
  obtain ⟨x, rfl⟩ := torusCover_surjective Γ hlam hpos hper y
  rw [descendVectorField_torusCover (isPeriodic_mpullback_torusCover Y) x,
    (isLocalRiemannianIsometry_torusCover Γ hlam hpos hper).mfderiv_apply_mpullback]
theorem contMDiff_descendVectorField
    {X : Π x : IsothermalPlane hlam hpos, TangentSpace 𝓘(ℝ, ℂ) x}
    (hX : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞ (T% X)) (hperX : IsPeriodicVectorField Γ X) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞ (T% (descendVectorField hper X)) := by
  rw [← (isLocalDiffeomorph_torusCover Γ hlam hpos hper).contMDiff_comp_iff
    (torusCover_surjective Γ hlam hpos hper) le_rfl]
  have hcomp : (T% (descendVectorField hper X)) ∘ torusCover Γ hlam hpos hper =
      tangentMap 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusCover Γ hlam hpos hper) ∘ (T% X) := funext fun x ↦ by
    change TotalSpace.mk' ℂ (torusCover Γ hlam hpos hper x) _ =
      TotalSpace.mk' ℂ (torusCover Γ hlam hpos hper x) _
    rw [descendVectorField_torusCover hperX x]
  rw [hcomp]
  exact ((isLocalRiemannianIsometry_torusCover Γ hlam hpos hper).contMDiff.contMDiff_tangentMap
    (by simp)).comp hX

/-- The global smooth constant-direction vector field on `IsothermalRiemannianTorus`. -/
def torusConstField (hlam : ContDiff ℝ ∞ lam) (hpos : ∀ z, 0 < lam z)
    (hper : IsLatticePeriodic Γ lam) (v : ℂ) :
    Π y : IsothermalRiemannianTorus Γ hlam hpos hper, TangentSpace 𝓘(ℝ, ℂ) y :=
  fun y ↦ (torusTangentEquiv y).symm v
theorem contMDiff_torusConstField (v : ℂ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞ (T% (torusConstField hlam hpos hper v)) := by
  have heq : torusConstField hlam hpos hper v =
      descendVectorField hper (planeConstField hlam hpos v) := funext fun _ ↦ by
    simp only [torusConstField, descendVectorField, planeTangentEquiv_planeConstField]
  rw [heq]
  exact contMDiff_descendVectorField (contMDiff_planeConstField v) (isPeriodic_planeConstField Γ v)
theorem torusConstField_torusCover (v : ℂ) (x : IsothermalPlane hlam hpos) :
    torusConstField hlam hpos hper v (torusCover Γ hlam hpos hper x) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusCover Γ hlam hpos hper) x ((planeTangentEquiv x).symm v) :=
  torusTangentEquiv_symm_torusCover x v

/-- Pullback of a symmetric tensor field on `IsothermalRiemannianTorus` along `torusCover`. -/
def pullbackSymmetricTensor {m : ℕ}
    (F : SymmetricTensorField 𝓘(ℝ, ℂ) (IsothermalRiemannianTorus Γ hlam hpos hper) m) :
    SymmetricTensorField 𝓘(ℝ, ℂ) (IsothermalPlane hlam hpos) m where
  toFun x := (F (torusCover Γ hlam hpos hper x)).compContinuousLinearMap
    (fun _ ↦ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusCover Γ hlam hpos hper) x)
  isSymm x σ v := by
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    exact F.map_comp_perm (torusCover Γ hlam hpos hper x) σ
      (fun i ↦ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusCover Γ hlam hpos hper) x (v i))
  contMDiff_eval Y hY := contMDiff_planeMultilinear_eval
    (fun x ↦ (F (torusCover Γ hlam hpos hper x)).compContinuousLinearMap
      (fun _ ↦ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusCover Γ hlam hpos hper) x))
    (fun p ↦ by
      have h : (fun x ↦ (F (torusCover Γ hlam hpos hper x)).compContinuousLinearMap
            (fun _ ↦ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusCover Γ hlam hpos hper) x)
            (fun i ↦ (planeTangentEquiv x).symm ((![1, Complex.I] : Fin 2 → ℂ) (p i)))) =
          (fun y ↦ F y (fun i ↦ torusConstField hlam hpos hper
            ((![1, Complex.I] : Fin 2 → ℂ) (p i)) y)) ∘ torusCover Γ hlam hpos hper :=
        funext fun x ↦ by
          simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, comp_apply,
            torusConstField_torusCover]
      rw [h]
      exact (F.contMDiff_eval _ fun i ↦ contMDiff_torusConstField _).comp
        (isLocalRiemannianIsometry_torusCover Γ hlam hpos hper).contMDiff) Y hY
@[simp] theorem pullbackSymmetricTensor_apply {m : ℕ}
    (F : SymmetricTensorField 𝓘(ℝ, ℂ) (IsothermalRiemannianTorus Γ hlam hpos hper) m)
    (x : IsothermalPlane hlam hpos) (v : Fin m → TangentSpace 𝓘(ℝ, ℂ) x) :
    pullbackSymmetricTensor F x v = F (torusCover Γ hlam hpos hper x)
      (fun i ↦ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusCover Γ hlam hpos hper) x (v i)) := by rfl
theorem pullbackSymmetricTensor_eq_zero_iff {m : ℕ}
    (F : SymmetricTensorField 𝓘(ℝ, ℂ) (IsothermalRiemannianTorus Γ hlam hpos hper) m) :
    pullbackSymmetricTensor F = 0 ↔ F = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; ext x v; simp [pullbackSymmetricTensor_apply]⟩
  ext y v; obtain ⟨x, rfl⟩ := torusCover_surjective Γ hlam hpos hper y
  simpa only [pullbackSymmetricTensor_apply, ← torusConstField_torusCover, torusConstField,
    ContinuousLinearEquiv.symm_apply_apply, SymmetricTensorField.zero_apply, _root_.zero_apply]
    using congrArg (fun G ↦ G x (fun i ↦ (planeTangentEquiv x).symm
      (torusTangentEquiv (torusCover Γ hlam hpos hper x) (v i)))) h
theorem isPeriodic_pullbackSymmetricTensor {m : ℕ}
    (F : SymmetricTensorField 𝓘(ℝ, ℂ) (IsothermalRiemannianTorus Γ hlam hpos hper) m) :
    IsPeriodicSymmetricTensorField Γ (pullbackSymmetricTensor F) := by
  intro γ hγ z v; rw [pullbackSymmetricTensor_apply, pullbackSymmetricTensor_apply]
  simp_rw [← torusConstField_torusCover]
  have h := torusCover_add Γ hlam hpos hper hγ z
  generalize torusCover Γ hlam hpos hper (toWithMetric _ (z + γ)) = y₁ at h ⊢; subst h; rfl

/-- Descent of a `Γ`-periodic symmetric tensor field on `IsothermalPlane` to
`IsothermalRiemannianTorus`. -/
def descendSymmetricTensor (hper : IsLatticePeriodic Γ lam) {m : ℕ}
    (f : SymmetricTensorField 𝓘(ℝ, ℂ) (IsothermalPlane hlam hpos) m)
    (hf : IsPeriodicSymmetricTensorField Γ f) :
    SymmetricTensorField 𝓘(ℝ, ℂ) (IsothermalRiemannianTorus Γ hlam hpos hper) m where
  toFun y :=
    let x := surjInv (torusCover_surjective Γ hlam hpos hper) y
    (f x).compContinuousLinearMap (fun _ ↦ (planeTangentEquiv x).symm.toContinuousLinearMap.comp
      (torusTangentEquiv y).toContinuousLinearMap)
  isSymm y σ v := by
    let x := surjInv (torusCover_surjective Γ hlam hpos hper) y
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    exact f.map_comp_perm x σ (fun i ↦ ((planeTangentEquiv x).symm.toContinuousLinearMap.comp
      (torusTangentEquiv y).toContinuousLinearMap) (v i))
  contMDiff_eval Y hY := by
    have hiso := isLocalRiemannianIsometry_torusCover Γ hlam hpos hper
    rw [← (isLocalDiffeomorph_torusCover Γ hlam hpos hper).contMDiff_comp_iff
      (torusCover_surjective Γ hlam hpos hper) le_rfl]
    have hcomp : (fun x ↦ (f (surjInv (torusCover_surjective Γ hlam hpos hper)
          (torusCover Γ hlam hpos hper x)))
          (fun i ↦ (planeTangentEquiv _).symm (torusTangentEquiv
            (torusCover Γ hlam hpos hper x) (Y i (torusCover Γ hlam hpos hper x))))) =
        fun x ↦ f x (fun i ↦ mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusCover Γ hlam hpos hper) (Y i) x) :=
      funext fun x ↦ by
        obtain ⟨γ, hγ, hx'⟩ := exists_lattice_shift_of_torusCover_eq
          (surjInv_eq (torusCover_surjective Γ hlam hpos hper) (torusCover Γ hlam hpos hper x))
        have hcoord (i : Fin m) : torusTangentEquiv (torusCover Γ hlam hpos hper x)
              (Y i (torusCover Γ hlam hpos hper x)) =
            planeTangentEquiv x (mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusCover Γ hlam hpos hper)
              (Y i) x) := by
          rw [← hiso.mfderiv_apply_mpullback (Y i) x, torusTangentEquiv_mfderiv]
        simp_rw [hcoord]
        have hper_eq := (isPeriodicSymmetricTensorField_iff.mp hf) γ hγ x.ofWithMetric
          (fun i ↦ planeTangentEquiv x (mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
            (torusCover Γ hlam hpos hper) (Y i) x))
        rw [← hx'] at hper_eq
        simpa only [toWithMetric_ofWithMetric, ContinuousLinearEquiv.symm_apply_apply] using hper_eq
    simpa only [comp_def, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      SymmetricTensorField.toFun_eq_coe, hcomp] using
      f.contMDiff_eval (fun i ↦ mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusCover Γ hlam hpos hper) (Y i))
        (fun i ↦ hiso.contMDiff_mpullback (hY i))
theorem pullback_descendSymmetricTensor {m : ℕ}
    (f : SymmetricTensorField 𝓘(ℝ, ℂ) (IsothermalPlane hlam hpos) m)
    (hf : IsPeriodicSymmetricTensorField Γ f) :
    pullbackSymmetricTensor (descendSymmetricTensor hper f hf) = f := by
  ext x v
  obtain ⟨γ, hγ, hx'⟩ := exists_lattice_shift_of_torusCover_eq
    (surjInv_eq (torusCover_surjective Γ hlam hpos hper) (torusCover Γ hlam hpos hper x))
  have hper_eq := (isPeriodicSymmetricTensorField_iff.mp hf) γ hγ x.ofWithMetric
    (fun i ↦ planeTangentEquiv x (v i))
  rw [← hx'] at hper_eq
  change (f _) (fun i ↦ (planeTangentEquiv _).symm (torusTangentEquiv
    (torusCover Γ hlam hpos hper x)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusCover Γ hlam hpos hper) x (v i)))) = _
  simp_rw [torusTangentEquiv_mfderiv]
  simpa only [toWithMetric_ofWithMetric, ContinuousLinearEquiv.symm_apply_apply] using hper_eq
theorem descend_pullbackSymmetricTensor {m : ℕ}
    (F : SymmetricTensorField 𝓘(ℝ, ℂ) (IsothermalRiemannianTorus Γ hlam hpos hper) m) :
    descendSymmetricTensor hper (pullbackSymmetricTensor F) (isPeriodic_pullbackSymmetricTensor F) =
      F := by
  ext y v; obtain ⟨x, rfl⟩ := torusCover_surjective Γ hlam hpos hper y
  simpa only [pullbackSymmetricTensor_apply, ← torusConstField_torusCover, torusConstField,
    ContinuousLinearEquiv.symm_apply_apply] using congrArg (fun G ↦ G x (fun i ↦
      (planeTangentEquiv x).symm (torusTangentEquiv (torusCover Γ hlam hpos hper x) (v i))))
      (pullback_descendSymmetricTensor (hper := hper) (pullbackSymmetricTensor F)
        (isPeriodic_pullbackSymmetricTensor F))

/-- Pulling back symmetric tensor fields along `torusCover` commutes with `innerDeriv`. -/
theorem innerDeriv_pullbackSymmetricTensor {m : ℕ}
    (F : SymmetricTensorField 𝓘(ℝ, ℂ) (IsothermalRiemannianTorus Γ hlam hpos hper) m) :
    innerDeriv (pullbackSymmetricTensor F) = pullbackSymmetricTensor (innerDeriv F) := by
  have hiso := isLocalRiemannianIsometry_torusCover Γ hlam hpos hper
  refine SymmetricTensorField.ext_diag.mpr fun x v ↦ ?_
  obtain ⟨Y, hY, hYx, -⟩ := hiso.exists_contMDiff_mpullback_apply_eq v
  rw [← hYx, innerDeriv_diag _ (hiso.contMDiff_mpullback hY) x, pullbackSymmetricTensor_apply]
  have hmb (y) : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusCover Γ hlam hpos hper) y
      (mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusCover Γ hlam hpos hper) Y y) =
      Y (torusCover Γ hlam hpos hper y) := hiso.mfderiv_apply_mpullback Y y
  simp_rw [hmb]; rw [innerDeriv_diag F hY (torusCover Γ hlam hpos hper x)]
  have hscalar : (fun y ↦ pullbackSymmetricTensor F y
        (fun _ ↦ mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusCover Γ hlam hpos hper) Y y)) =
      (fun z ↦ F z (fun _ ↦ Y z)) ∘ torusCover Γ hlam hpos hper :=
    funext fun y ↦ by
      simp only [pullbackSymmetricTensor_apply, comp_apply, hmb]
  have hdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ) (fun z ↦ F z (fun _ ↦ Y z))
      (torusCover Γ hlam hpos hper x) :=
    (F.contMDiff_eval (fun _ ↦ Y) (fun _ ↦ hY)).mdifferentiableAt (by simp)
  have hmv : mvfderiv 𝓘(ℝ, ℂ) (fun y ↦ pullbackSymmetricTensor F y
        (fun _ ↦ mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusCover Γ hlam hpos hper) Y y)) x
        (mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusCover Γ hlam hpos hper) Y x) =
      mvfderiv 𝓘(ℝ, ℂ) (fun z ↦ F z (fun _ ↦ Y z))
        (torusCover Γ hlam hpos hper x) (Y (torusCover Γ hlam hpos hper x)) := by
    rw [hscalar, mvfderiv, mfderiv_comp x hdiff (hiso.mdifferentiableAt x)]
    change mvfderiv 𝓘(ℝ, ℂ) (fun z ↦ F z (fun _ ↦ Y z)) _ (mfderiv _ _ _ x _) = _
    rw [hmb]
  rw [hmv]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pullbackSymmetricTensor_apply]; congr 1; funext j
  by_cases hji : j = i
  · subst hji; simp only [Function.update_self]
    rw [hiso.mfderiv_leviCivitaConnection_mpullback (hY.mdifferentiable (by simp) _), hmb]
  · simp only [Function.update_of_ne hji, hmb]
theorem isKillingTensor_pullbackSymmetricTensor_iff {m : ℕ}
    (F : SymmetricTensorField 𝓘(ℝ, ℂ) (IsothermalRiemannianTorus Γ hlam hpos hper) m) :
    IsKillingTensor (pullbackSymmetricTensor F) ↔ IsKillingTensor F := by
  rw [isKillingTensor_def, isKillingTensor_def, innerDeriv_pullbackSymmetricTensor,
    pullbackSymmetricTensor_eq_zero_iff]
theorem isKillingTensor_descendSymmetricTensor_iff {m : ℕ}
    (f : SymmetricTensorField 𝓘(ℝ, ℂ) (IsothermalPlane hlam hpos) m)
    (hf : IsPeriodicSymmetricTensorField Γ f) :
    IsKillingTensor (descendSymmetricTensor hper f hf) ↔ IsKillingTensor f := by
  rw [← isKillingTensor_pullbackSymmetricTensor_iff, pullback_descendSymmetricTensor]

/-- Pulling back a vector field along `torusCover` preserves and reflects `IsKillingField`. -/
theorem isKillingField_mpullback_torusCover_iff
    (Y : Π y : IsothermalRiemannianTorus Γ hlam hpos hper, TangentSpace 𝓘(ℝ, ℂ) y) :
    IsKillingField 𝓘(ℝ, ℂ) (mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusCover Γ hlam hpos hper) Y) ↔
      IsKillingField 𝓘(ℝ, ℂ) Y := by
  have hiso := isLocalRiemannianIsometry_torusCover Γ hlam hpos hper
  rw [(isMetricCompatible_leviCivitaConnection (M := IsothermalPlane hlam hpos)
        𝓘(ℝ, ℂ)).isKillingField_iff_inner_self
      (torsion_leviCivitaConnection_eq_zero (M := IsothermalPlane hlam hpos) 𝓘(ℝ, ℂ)),
    (isMetricCompatible_leviCivitaConnection
        (M := IsothermalRiemannianTorus Γ hlam hpos hper) 𝓘(ℝ, ℂ)).isKillingField_iff_inner_self
      (torsion_leviCivitaConnection_eq_zero
        (M := IsothermalRiemannianTorus Γ hlam hpos hper) 𝓘(ℝ, ℂ))]
  refine ⟨fun ⟨hsm, heq⟩ ↦ ?_, fun ⟨hY, heq⟩ ↦ ⟨hiso.contMDiff_mpullback hY, fun x v ↦ ?_⟩⟩
  · have hY : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞ (T% Y) := by
      rw [← descendVectorField_mpullback Y]
      exact contMDiff_descendVectorField hsm (isPeriodic_mpullback_torusCover Y)
    refine ⟨hY, fun y w ↦ ?_⟩
    obtain ⟨x, rfl⟩ := torusCover_surjective Γ hlam hpos hper y
    obtain ⟨v, rfl⟩ := hiso.mfderiv_surjective x w
    have h1 := heq x v
    rwa [← hiso.inner_mfderiv x,
      hiso.mfderiv_leviCivitaConnection_mpullback (hY.mdifferentiable (by simp) _)] at h1
  · rw [← hiso.inner_mfderiv x,
      hiso.mfderiv_leviCivitaConnection_mpullback (hY.mdifferentiable (by simp) _)]
    exact heq (torusCover Γ hlam hpos hper x) _

end CoveringTheory

/-- **Covering equivalence for Killing tensor fields**: `(ℂ / Γ, λ |dz|²)` admits a non-zero
rank-`m` Killing tensor field iff `(ℂ, λ |dz|²)` admits a non-zero `Γ`-periodic one. -/
theorem exists_nonzero_killingTensor_torus_iff_periodic_plane (Γ : Submodule ℤ ℂ)
    [DiscreteTopology Γ] {lam : ℂ → ℝ} (hlam : ContDiff ℝ ∞ lam)
    (hpos : ∀ z, 0 < lam z) (hper : IsLatticePeriodic Γ lam) (m : ℕ) :
    (∃ F : SymmetricTensorField 𝓘(ℝ, ℂ) (IsothermalRiemannianTorus Γ hlam hpos hper) m,
      IsKillingTensor F ∧ F ≠ 0) ↔
    (∃ f : SymmetricTensorField 𝓘(ℝ, ℂ) (IsothermalPlane hlam hpos) m,
      IsPeriodicSymmetricTensorField Γ f ∧ IsKillingTensor f ∧ f ≠ 0) :=
  ⟨fun ⟨F, hK, hne⟩ ↦ ⟨pullbackSymmetricTensor F, isPeriodic_pullbackSymmetricTensor F,
      (isKillingTensor_pullbackSymmetricTensor_iff F).mpr hK,
      mt (pullbackSymmetricTensor_eq_zero_iff F).mp hne⟩,
    fun ⟨f, hperF, hK, hne⟩ ↦ ⟨descendSymmetricTensor hper f hperF,
      (isKillingTensor_descendSymmetricTensor_iff f hperF).mpr hK, fun h0 ↦ hne <| by
        rw [← pullback_descendSymmetricTensor (hper := hper) f hperF, h0]
        exact (pullbackSymmetricTensor_eq_zero_iff _).mpr rfl⟩⟩

/-- **Covering equivalence for Killing vector fields**: `(ℂ / Γ, λ |dz|²)` admits a non-zero
Killing vector field iff `(ℂ, λ |dz|²)` admits a non-zero `Γ`-periodic Killing vector field. -/
theorem exists_nonzero_killingField_torus_iff_periodic_plane (Γ : Submodule ℤ ℂ)
    [DiscreteTopology Γ] {lam : ℂ → ℝ} (hlam : ContDiff ℝ ∞ lam)
    (hpos : ∀ z, 0 < lam z) (hper : IsLatticePeriodic Γ lam) :
    (∃ Y : Π y : IsothermalRiemannianTorus Γ hlam hpos hper, TangentSpace 𝓘(ℝ, ℂ) y,
      IsKillingField 𝓘(ℝ, ℂ) Y ∧ Y ≠ 0) ↔
    (∃ X : Π x : IsothermalPlane hlam hpos, TangentSpace 𝓘(ℝ, ℂ) x,
      IsPeriodicVectorField Γ X ∧ IsKillingField 𝓘(ℝ, ℂ) X ∧ X ≠ 0) :=
  ⟨fun ⟨Y, hK, hne⟩ ↦ ⟨mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusCover Γ hlam hpos hper) Y,
      isPeriodic_mpullback_torusCover Y, (isKillingField_mpullback_torusCover_iff Y).mpr hK,
      fun h0 ↦ hne <| funext fun y ↦ by
        obtain ⟨x, rfl⟩ := torusCover_surjective Γ hlam hpos hper y
        rw [← (isLocalRiemannianIsometry_torusCover Γ hlam hpos hper).mfderiv_apply_mpullback Y x,
          congrFun h0 x, Pi.zero_apply, map_zero, Pi.zero_apply]⟩,
    fun ⟨X, hperX, hK, hne⟩ ↦ ⟨descendVectorField hper X,
      (isKillingField_mpullback_torusCover_iff _).mp
        (by rwa [mpullback_descendVectorField hperX]), fun h0 ↦ hne <| by
        rw [← mpullback_descendVectorField (hper := hper) hperX, h0]; funext x; simp [mpullback]⟩⟩

/-! ### Part 3: Explicit 2D isothermal coordinate formulas on `IsothermalPlane` -/

/-- Partial derivative `∂f/∂x` of a real-valued function on `ℂ`. -/
def partialX (f : ℂ → ℝ) (z : ℂ) : ℝ := _root_.fderiv ℝ f z 1
/-- Partial derivative `∂f/∂y` of a real-valued function on `ℂ`. -/
def partialY (f : ℂ → ℝ) (z : ℂ) : ℝ := _root_.fderiv ℝ f z Complex.I

theorem partialX_def (f : ℂ → ℝ) (z : ℂ) : partialX f z = _root_.fderiv ℝ f z 1 := by rfl
theorem partialY_def (f : ℂ → ℝ) (z : ℂ) : partialY f z = _root_.fderiv ℝ f z Complex.I := by rfl

theorem fderiv_eq_partialX_partialY (f : ℂ → ℝ) (z v : ℂ) :
    _root_.fderiv ℝ f z v = v.re * partialX f z + v.im * partialY f z := by
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul, partialX_def, partialY_def]

theorem contDiff_partialX {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (partialX f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
theorem contDiff_partialY {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (partialY f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
theorem IsLatticePeriodic.partialX {Γ : Submodule ℤ ℂ} {f : ℂ → ℝ}
    (hf : IsLatticePeriodic Γ f) : IsLatticePeriodic Γ (partialX f) := hf.fderiv 1
theorem IsLatticePeriodic.partialY {Γ : Submodule ℤ ℂ} {f : ℂ → ℝ}
    (hf : IsLatticePeriodic Γ f) : IsLatticePeriodic Γ (partialY f) := hf.fderiv Complex.I

private theorem iteratedFDeriv_two_eq_partial {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z)
    (v w : ℂ) :
    iteratedFDeriv ℝ 2 u z ![v, w] = _root_.fderiv ℝ (fun y ↦ _root_.fderiv ℝ u y w) z v := by
  have hd : DifferentiableAt ℝ (_root_.fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  rw [iteratedFDeriv_two_apply]
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, _root_.add_apply,
    ContinuousLinearMap.comp_apply, _root_.zero_apply, map_zero, zero_add,
    ContinuousLinearMap.flip_apply] using (congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v)
      (hd.hasFDerivAt.clm_apply (hasFDerivAt_const w z)).fderiv).symm

/-- Symmetry of mixed second partial derivatives `∂_x ∂_y f = ∂_y ∂_x f` for `C²` functions. -/
theorem partialX_partialY_comm {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    partialX (partialY f) z = partialY (partialX f) z := by
  rw [show partialX (partialY f) z = iteratedFDeriv ℝ 2 f z ![1, Complex.I] from
      (iteratedFDeriv_two_eq_partial hf 1 Complex.I).symm,
    show partialY (partialX f) z = iteratedFDeriv ℝ 2 f z ![Complex.I, 1] from
      (iteratedFDeriv_two_eq_partial hf Complex.I 1).symm,
    iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  exact hf.isSymmSndFDerivAt (by norm_num) 1 Complex.I

/-- Explicit Euclidean gradient on `ℂ`: `gradient f z = f_x(z) + i f_y(z)`. -/
theorem gradient_eq_partialX_partialY (f : ℂ → ℝ) (z : ℂ) :
    gradient f z = (partialX f z : ℂ) + (partialY f z : ℂ) * Complex.I := by
  apply ext_inner_right ℝ; intro v; rw [inner_gradient_left, fderiv_eq_partialX_partialY]
  simp only [Complex.inner, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.add_im, Complex.mul_im]
  ring

/-- The bilinear conformal Christoffel correction `A(v, w) = (2 λ)⁻¹ (dλ(w) v + dλ(v) w -
⟪v, w⟫ ∇λ)` for `λ |dz|²`. -/
def conformalChristoffel (lam : ℂ → ℝ) (z v w : ℂ) : ℂ :=
  (2 * lam z)⁻¹ • (_root_.fderiv ℝ lam z w • v + _root_.fderiv ℝ lam z v • w -
    inner ℝ v w • ((partialX lam z : ℂ) + (partialY lam z : ℂ) * Complex.I))

/-- The diagonal conformal acceleration `A(v, v) = (2 λ)⁻¹ (2 dλ(v) v - ‖v‖² ∇λ)`. -/
def conformalAccel (lam : ℂ → ℝ) (z v : ℂ) : ℂ :=
  (2 * lam z)⁻¹ • ((2 * _root_.fderiv ℝ lam z v) • v -
    ‖v‖ ^ 2 • ((partialX lam z : ℂ) + (partialY lam z : ℂ) * Complex.I))

theorem conformalChristoffel_self (lam : ℂ → ℝ) (z v : ℂ) :
    conformalChristoffel lam z v v = conformalAccel lam z v := by
  simp only [conformalChristoffel, conformalAccel, real_inner_self_eq_norm_sq, two_mul, add_smul]

private theorem of_euclideanPlaneMetric
    (P : ∀ [RiemannianBundle (fun x : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) 1 ℂ (fun x : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x)], Prop)
    (h : let _ : RiemannianBundle (fun x : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
        ⟨(riemannianMetricVectorSpace ℂ).toRiemannianMetric⟩
      ∀ [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) 1 ℂ (fun x : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x)], P) :
    let _ : RiemannianBundle (fun x : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
      ⟨euclideanPlaneMetric.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) 1 ℂ (fun x : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
      IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)
    P := by
  have haux : ∀ [inst : RiemannianBundle (fun x : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) 1 ℂ (fun x : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x)],
      RiemannianBundle.g = (riemannianMetricVectorSpace ℂ).toRiemannianMetric → P := by
    intro inst _ hEq; obtain ⟨_⟩ := inst; subst hEq; exact h
  let _ : RiemannianBundle (fun x : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
    ⟨euclideanPlaneMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) 1 ℂ (fun x : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
    IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)
  exact haux (ContMDiffRiemannianMetric.toRiemannianMetric_ofLE _ _)
private theorem fromTangentSpace_eq (z v : ℂ) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) z v = v := rfl
private theorem leviCivitaConnection_euclideanPlane
    {Y : Π z : ℂ, TangentSpace 𝓘(ℝ, ℂ) z} {z : ℂ} (hY : DifferentiableAt ℝ Y z) (v : ℂ) :
    (let _ : RiemannianBundle (fun x : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
        ⟨euclideanPlaneMetric.toRiemannianMetric⟩;
      let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) 1 ℂ (fun x : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
        IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp);
      NormedSpace.fromTangentSpace (𝕜 := ℝ) z (leviCivitaConnection 𝓘(ℝ, ℂ) ℂ Y z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v))) = _root_.fderiv ℝ Y z v :=
  of_euclideanPlaneMetric (P := fun [RiemannianBundle _]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) 1 ℂ _] ↦
      NormedSpace.fromTangentSpace (𝕜 := ℝ) z (leviCivitaConnection 𝓘(ℝ, ℂ) ℂ Y z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) = _root_.fderiv ℝ Y z v)
    (leviCivitaConnection_eq_fderiv_model_space hY v)
private theorem hessian_euclideanPlane {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) (v w : ℂ) :
    (let _ : RiemannianBundle (fun x : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
        ⟨euclideanPlaneMetric.toRiemannianMetric⟩;
      let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) 1 ℂ (fun x : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
        IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp);
      hessian 𝓘(ℝ, ℂ) u z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w)) = iteratedFDeriv ℝ 2 u z ![v, w] :=
  of_euclideanPlaneMetric (P := fun [RiemannianBundle _]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) 1 ℂ _] ↦
      hessian 𝓘(ℝ, ℂ) u z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w) = iteratedFDeriv ℝ 2 u z ![v, w])
    (by
      intro _ _
      have hgrad : DifferentiableAt ℝ (gradient u) z :=
        (InnerProductSpace.toDual ℝ ℂ).symm.differentiableAt.comp z
          ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using
        hessian_eq_iteratedFDeriv_model_space hgrad
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w))
private theorem inner_euclideanPlane (z : ℂ) (a b : TangentSpace 𝓘(ℝ, ℂ) z) :
    (let _ : RiemannianBundle (fun x : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
        ⟨euclideanPlaneMetric.toRiemannianMetric⟩; inner ℝ a b) =
      inner ℝ (NormedSpace.fromTangentSpace (𝕜 := ℝ) z a)
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z b) := by
  change euclideanPlaneMetric.inner z a b = _
  rw [euclideanPlaneMetric, ContMDiffRiemannianMetric.ofLE_inner]; rfl

section PlaneFormulas

variable {lam : ℂ → ℝ} {hlam : ContDiff ℝ ∞ lam} {hpos : ∀ z, 0 < lam z}

/-- **Coordinate formula for the Levi-Civita connection on `IsothermalPlane hlam hpos`**. -/
theorem leviCivitaConnection_isothermalPlane_apply
    {Y : Π x : IsothermalPlane hlam hpos, TangentSpace 𝓘(ℝ, ℂ) x}
    (hY : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞ (T% Y)) (z v : ℂ) :
    planeTangentEquiv (toWithMetric _ z)
        (leviCivitaConnection 𝓘(ℝ, ℂ) (IsothermalPlane hlam hpos) Y (toWithMetric _ z)
          ((planeTangentEquiv (toWithMetric _ z)).symm v)) =
      _root_.fderiv ℝ (fun y ↦ planeTangentEquiv (toWithMetric _ y) (Y (toWithMetric _ y))) z v +
        conformalChristoffel lam z
          (planeTangentEquiv (toWithMetric _ z) (Y (toWithMetric _ z))) v := by
  let g := isothermalPlaneMetric hlam hpos
  let Yc : Π y : ℂ, TangentSpace 𝓘(ℝ, ℂ) y := fun y ↦
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
      (planeTangentEquiv (toWithMetric g y) (Y (toWithMetric g y)))
  have hYc_diff : DifferentiableAt ℝ Yc z :=
    ((contMDiff_planeVectorField_iff Y).mp hY).differentiable (by simp) z
  have hYc_mdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent (T% Yc) z :=
    mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr hYc_diff
  have hnat : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ofWithMetric (toWithMetric g z)
        (leviCivitaConnection 𝓘(ℝ, ℂ) (IsothermalPlane hlam hpos) Y (toWithMetric g z)
          ((planeTangentEquiv (toWithMetric g z)).symm v)) =
      (let _ : RiemannianBundle (fun x : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
          ⟨(euclideanPlaneMetric.rescale lam (contMDiff_iff_contDiff.mpr hlam)
            hpos).toRiemannianMetric⟩;
        let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) 1 ℂ (fun x : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
          IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp);
        leviCivitaConnection 𝓘(ℝ, ℂ) ℂ Yc z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) := by
    let _ : RiemannianBundle (fun x : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) 1 ℂ (fun x : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
      IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)
    have hiso : IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
        (ofWithMetric : IsothermalPlane hlam hpos → ℂ) :=
      ⟨contMDiff_ofWithMetric,
        fun x ↦ by rw [mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩,
        fun x a b ↦ (WithMetric.inner_def x a b).symm⟩
    have hpb : mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ofWithMetric : IsothermalPlane hlam hpos → ℂ) Yc = Y :=
      funext fun x ↦ (hiso.mpullback_apply_eq_iff _ _).mpr <|
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.ofWithMetric).injective <| by
          simp only [Yc, ContinuousLinearEquiv.apply_symm_apply, planeTangentEquiv_apply]
          rw [toWithMetric_ofWithMetric _ x]
    have h1 := hiso.mfderiv_leviCivitaConnection_mpullback hYc_mdiff
      ((planeTangentEquiv (toWithMetric g z)).symm v)
    rwa [hpb, planeTangentEquiv_symm_apply, ofWithMetric_toWithMetric,
      mfderiv_ofWithMetric_mfderiv_toWithMetric] at h1
  rw [planeTangentEquiv_apply, ofWithMetric_toWithMetric, hnat,
    euclideanPlaneMetric.leviCivitaConnection_rescale_apply (by simp)
      (contMDiff_iff_contDiff.mpr hlam) hpos hYc_mdiff
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v), map_add]
  congr 1
  · exact leviCivitaConnection_euclideanPlane hYc_diff v
  · let _ : RiemannianBundle (fun x : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
      ⟨euclideanPlaneMetric.toRiemannianMetric⟩
    have hg := ContMDiffRiemannianMetric.toRiemannianMetric_ofLE
      (riemannianMetricVectorSpace ℂ) (by simp : (∞ : ℕ∞ω) ≤ ω)
    rw [conformalConnectionTensor_apply, map_smul, map_sub, map_add, map_smul, map_smul, map_smul,
      mgradient_eq_gradient_of_eq hg, fromTangentSpace_eq, gradient_eq_partialX_partialY,
      inner_euclideanPlane, mvfderiv_eq_fderiv]
    simp only [Yc, conformalChristoffel, ContinuousLinearEquiv.apply_symm_apply]; rfl

/-- Construct a `SymmetricTensorField` on `IsothermalPlane` from a smooth family of symmetric
continuous multilinear forms on `ℂ`. -/
def mkPlaneSymmetricTensorField {m : ℕ}
    (T : ℂ → ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ ℂ) ℝ)
    (hsymm : ∀ (z : ℂ) (σ : Equiv.Perm (Fin m)) (v : Fin m → ℂ), T z (v ∘ σ) = T z v)
    (hsm : ∀ v : Fin m → ℂ, ContDiff ℝ ∞ (fun z ↦ T z v)) :
    SymmetricTensorField 𝓘(ℝ, ℂ) (IsothermalPlane hlam hpos) m where
  toFun x := (T x.ofWithMetric).compContinuousLinearMap
    (fun _ ↦ (planeTangentEquiv x).toContinuousLinearMap)
  isSymm x σ v := by
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    exact hsymm x.ofWithMetric σ (fun i ↦ planeTangentEquiv x (v i))
  contMDiff_eval Y hY := contMDiff_planeMultilinear_eval
    (fun x ↦ (T x.ofWithMetric).compContinuousLinearMap
      (fun _ ↦ (planeTangentEquiv x).toContinuousLinearMap))
    (fun p ↦ by
      have h : (fun x : IsothermalPlane hlam hpos ↦ (T x.ofWithMetric).compContinuousLinearMap
            (fun _ ↦ (planeTangentEquiv x).toContinuousLinearMap)
            (fun i ↦ (planeTangentEquiv x).symm ((![1, Complex.I] : Fin 2 → ℂ) (p i)))) =
          (fun z ↦ T z (fun i ↦ (![1, Complex.I] : Fin 2 → ℂ) (p i))) ∘ ofWithMetric :=
        funext fun x ↦ by simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, comp_apply]
      rw [h]; exact (contMDiff_iff_contDiff.mpr (hsm _)).comp contMDiff_ofWithMetric) Y hY
@[simp] theorem mkPlaneSymmetricTensorField_apply {m : ℕ}
    (T : ℂ → ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ ℂ) ℝ)
    (hsymm : ∀ (z : ℂ) (σ : Equiv.Perm (Fin m)) (v : Fin m → ℂ), T z (v ∘ σ) = T z v)
    (hsm : ∀ v : Fin m → ℂ, ContDiff ℝ ∞ (fun z ↦ T z v))
    (x : IsothermalPlane hlam hpos) (v : Fin m → TangentSpace 𝓘(ℝ, ℂ) x) :
    mkPlaneSymmetricTensorField (hlam := hlam) (hpos := hpos) T hsymm hsm x v =
      T x.ofWithMetric (fun i ↦ planeTangentEquiv x (v i)) := by rfl

private theorem perm_fin2_cases (σ : Equiv.Perm (Fin 2)) :
    (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
  have hne : σ 0 ≠ σ 1 := σ.injective.ne Fin.zero_ne_one
  generalize h0 : σ 0 = a at hne; generalize h1 : σ 1 = b at hne
  fin_cases a <;> fin_cases b <;> simp_all

/-- Construct a rank-`2` symmetric tensor field on `IsothermalPlane` from smooth coordinate
functions `t₁₁, t₁₂, t₂₂ : ℂ → ℝ`. -/
def mkPlaneSymmetricTensorField₂ {t₁₁ t₁₂ t₂₂ : ℂ → ℝ}
    (h11 : ContDiff ℝ ∞ t₁₁) (h12 : ContDiff ℝ ∞ t₁₂) (h22 : ContDiff ℝ ∞ t₂₂) :
    SymmetricTensorField 𝓘(ℝ, ℂ) (IsothermalPlane hlam hpos) 2 :=
  let form (z : ℂ) : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ ℂ) ℝ :=
    let M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 ↦ ℂ) ℝ :=
      { toFun := fun v ↦ t₁₁ z * (v 0).re * (v 1).re +
          t₁₂ z * ((v 0).re * (v 1).im + (v 0).im * (v 1).re) + t₂₂ z * (v 0).im * (v 1).im
        map_update_add' := fun v i a b ↦ by fin_cases i <;> simp <;> ring
        map_update_smul' := fun v i c a ↦ by fin_cases i <;> simp <;> ring }
    { M with cont := M.continuous_of_finiteDimensional }
  mkPlaneSymmetricTensorField form
    (fun z σ v ↦ by
      change t₁₁ z * (v (σ 0)).re * (v (σ 1)).re + t₁₂ z * ((v (σ 0)).re * (v (σ 1)).im +
          (v (σ 0)).im * (v (σ 1)).re) + t₂₂ z * (v (σ 0)).im * (v (σ 1)).im =
        t₁₁ z * (v 0).re * (v 1).re + t₁₂ z * ((v 0).re * (v 1).im + (v 0).im * (v 1).re) +
          t₂₂ z * (v 0).im * (v 1).im
      rcases perm_fin2_cases σ with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> [rw [h0, h1]; (rw [h0, h1]; ring)])
    (fun v ↦ ((h11.mul contDiff_const).mul contDiff_const).add
      (h12.mul contDiff_const) |>.add ((h22.mul contDiff_const).mul contDiff_const))
@[simp] theorem mkPlaneSymmetricTensorField₂_apply {t₁₁ t₁₂ t₂₂ : ℂ → ℝ}
    (h11 : ContDiff ℝ ∞ t₁₁) (h12 : ContDiff ℝ ∞ t₁₂) (h22 : ContDiff ℝ ∞ t₂₂)
    (x : IsothermalPlane hlam hpos) (v : Fin 2 → TangentSpace 𝓘(ℝ, ℂ) x) :
    mkPlaneSymmetricTensorField₂ (hlam := hlam) (hpos := hpos) h11 h12 h22 x v =
      t₁₁ x.ofWithMetric * (planeTangentEquiv x (v 0)).re * (planeTangentEquiv x (v 1)).re +
        t₁₂ x.ofWithMetric * ((planeTangentEquiv x (v 0)).re * (planeTangentEquiv x (v 1)).im +
          (planeTangentEquiv x (v 0)).im * (planeTangentEquiv x (v 1)).re) +
        t₂₂ x.ofWithMetric * (planeTangentEquiv x (v 0)).im * (planeTangentEquiv x (v 1)).im := by
  rfl

private theorem mvfderiv_comp_ofWithMetric_planeConst (φ : ℂ → ℝ) (z v : ℂ) :
    mvfderiv 𝓘(ℝ, ℂ) (φ ∘ (ofWithMetric : IsothermalPlane hlam hpos → ℂ)) (toWithMetric _ z)
        (planeConstField hlam hpos v (toWithMetric _ z)) = _root_.fderiv ℝ φ z v := by
  rw [mvfderiv_comp_ofWithMetric_apply, mvfderiv_eq_fderiv]
  change _root_.fderiv ℝ φ z (NormedSpace.fromTangentSpace (𝕜 := ℝ) z
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ofWithMetric (toWithMetric _ z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toWithMetric _) z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)))) = _
  rw [mfderiv_ofWithMetric_apply, mfderiv_toWithMetric_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Diagonal coordinate formula for `innerDeriv` of a rank-`0` tensor field on `IsothermalPlane`. -/
theorem innerDeriv_isothermalPlane_diag_zero
    (f : SymmetricTensorField 𝓘(ℝ, ℂ) (IsothermalPlane hlam hpos) 0) (z v : ℂ) :
    innerDeriv f (toWithMetric _ z) (fun _ ↦ (planeTangentEquiv _).symm v) =
      _root_.fderiv ℝ (fun y ↦ f (toWithMetric _ y) Fin.elim0) z v := by
  change innerDeriv f (toWithMetric _ z) (fun _ ↦ planeConstField hlam hpos v _) = _
  rw [innerDeriv_diag f (contMDiff_planeConstField v) (toWithMetric _ z)]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  have hfun : (fun y : IsothermalPlane hlam hpos ↦ f y (fun _ ↦ planeConstField hlam hpos v y)) =
      (fun y : ℂ ↦ f (toWithMetric _ y) Fin.elim0) ∘ ofWithMetric :=
    funext fun y ↦ by simp only [comp_apply]; congr 1; funext i; exact i.elim0
  rw [hfun, mvfderiv_comp_ofWithMetric_planeConst]
/-- Diagonal coordinate formula for `innerDeriv` of a rank-`(m + 1)` tensor field on
`IsothermalPlane`. -/
theorem innerDeriv_isothermalPlane_diag_succ {m : ℕ}
    (f : SymmetricTensorField 𝓘(ℝ, ℂ) (IsothermalPlane hlam hpos) (m + 1)) (z v : ℂ) :
    innerDeriv f (toWithMetric _ z) (fun _ ↦ (planeTangentEquiv _).symm v) =
      _root_.fderiv ℝ (fun y ↦ f (toWithMetric _ y) (fun _ ↦ (planeTangentEquiv _).symm v)) z v -
        (m + 1 : ℝ) * f (toWithMetric _ z)
          (Function.update (fun _ ↦ (planeTangentEquiv _).symm v) 0
            ((planeTangentEquiv _).symm (conformalAccel lam z v))) := by
  change innerDeriv f (toWithMetric _ z) (fun _ ↦ planeConstField hlam hpos v _) = _
  rw [innerDeriv_diag_update_zero f (contMDiff_planeConstField v) (toWithMetric _ z)]
  have hfun : (fun y : IsothermalPlane hlam hpos ↦ f y (fun _ ↦ planeConstField hlam hpos v y)) =
      (fun y : ℂ ↦ f (toWithMetric _ y) (fun _ ↦ (planeTangentEquiv _).symm v)) ∘ ofWithMetric :=
    funext fun y ↦ by simp only [comp_apply, planeConstField]
  have hlc : leviCivitaConnection 𝓘(ℝ, ℂ) (IsothermalPlane hlam hpos)
      (planeConstField hlam hpos v) (toWithMetric _ z)
      (planeConstField hlam hpos v (toWithMetric _ z)) =
      (planeTangentEquiv (toWithMetric _ z)).symm (conformalAccel lam z v) :=
    (planeTangentEquiv (toWithMetric _ z)).injective <| by
      rw [ContinuousLinearEquiv.apply_symm_apply]
      change planeTangentEquiv (toWithMetric _ z) (leviCivitaConnection 𝓘(ℝ, ℂ) _
        (planeConstField hlam hpos v) (toWithMetric _ z) ((planeTangentEquiv _).symm v)) = _
      simpa only [planeTangentEquiv_planeConstField, fderiv_const_apply, _root_.zero_apply,
        zero_add, conformalChristoffel_self] using
        leviCivitaConnection_isothermalPlane_apply (hlam := hlam) (hpos := hpos)
          (contMDiff_planeConstField v) z v
  rw [hfun, mvfderiv_comp_ofWithMetric_planeConst, hlc]; rfl
/-- Diagonal coordinate formula for `innerDeriv` of a positive-rank tensor field on
`IsothermalPlane`. -/
theorem innerDeriv_isothermalPlane_diag {m : ℕ} (hm : 0 < m)
    (f : SymmetricTensorField 𝓘(ℝ, ℂ) (IsothermalPlane hlam hpos) m) (z v : ℂ) :
    innerDeriv f (toWithMetric _ z) (fun _ ↦ (planeTangentEquiv _).symm v) =
      _root_.fderiv ℝ (fun y ↦ f (toWithMetric _ y) (fun _ ↦ (planeTangentEquiv _).symm v)) z v -
        (m : ℝ) * f (toWithMetric _ z)
          (Function.update (fun _ ↦ (planeTangentEquiv _).symm v) ⟨0, hm⟩
            ((planeTangentEquiv _).symm (conformalAccel lam z v))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simpa only [Nat.cast_succ, Fin.mk_zero] using innerDeriv_isothermalPlane_diag_succ f z v

/-- **Coordinate formula for the Riemannian Hessian on `IsothermalPlane hlam hpos`**. -/
theorem hessian_isothermalPlane_apply {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) (v w : ℂ) :
    hessian 𝓘(ℝ, ℂ) (u ∘ ofWithMetric) (toWithMetric (isothermalPlaneMetric hlam hpos) z)
        ((planeTangentEquiv _).symm v) ((planeTangentEquiv _).symm w) =
      iteratedFDeriv ℝ 2 u z ![v, w] -
        (2 * lam z)⁻¹ * (_root_.fderiv ℝ lam z v * _root_.fderiv ℝ u z w +
          _root_.fderiv ℝ lam z w * _root_.fderiv ℝ u z v -
          (partialX lam z * partialX u z + partialY lam z * partialY u z) * inner ℝ v w) := by
  have hresc := TauCeti.WithMetric.hessian_rescale (g := euclideanPlaneMetric) (by simp)
    (contMDiff_iff_contDiff.mpr hlam) hpos (contMDiffAt_iff_contDiffAt.mpr hu)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w)
  rw [planeTangentEquiv_symm_apply, planeTangentEquiv_symm_apply, ofWithMetric_toWithMetric]
  refine hresc.trans ?_
  rw [TauCeti.WithMetric.hessian_comp_ofWithMetric (by simp) (contMDiffAt_iff_contDiffAt.mpr hu)]
  let _ : RiemannianBundle (fun x : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
    ⟨euclideanPlaneMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) 1 ℂ (fun x : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
    IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)
  have hg := ContMDiffRiemannianMetric.toRiemannianMetric_ofLE
    (riemannianMetricVectorSpace ℂ) (by simp : (∞ : ℕ∞ω) ≤ ω)
  have hgi : inner ℝ (mgradient 𝓘(ℝ, ℂ) lam z) (mgradient 𝓘(ℝ, ℂ) u z) =
      partialX lam z * partialX u z + partialY lam z * partialY u z := by
    rw [inner_euclideanPlane, mgradient_eq_gradient_of_eq hg, mgradient_eq_gradient_of_eq hg,
      fromTangentSpace_eq, fromTangentSpace_eq, gradient_eq_partialX_partialY,
      gradient_eq_partialX_partialY]
    simp only [Complex.inner, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.add_im, Complex.mul_im]
    ring
  rw [hessian_euclideanPlane hu v w, hgi, inner_euclideanPlane, mvfderiv_eq_fderiv,
    mvfderiv_eq_fderiv]
  simp only [ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
theorem hessian_isothermalPlane_one_one {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    hessian 𝓘(ℝ, ℂ) (u ∘ ofWithMetric) (toWithMetric (isothermalPlaneMetric hlam hpos) z)
        ((planeTangentEquiv _).symm 1) ((planeTangentEquiv _).symm 1) =
      partialX (partialX u) z -
        (2 * lam z)⁻¹ * (partialX lam z * partialX u z - partialY lam z * partialY u z) := by
  rw [hessian_isothermalPlane_apply hu 1 1, iteratedFDeriv_two_eq_partial hu 1 1,
    show _root_.fderiv ℝ (fun y ↦ _root_.fderiv ℝ u y 1) z 1 = partialX (partialX u) z from rfl,
    real_inner_self_eq_norm_sq, norm_one, one_pow, mul_one, ← partialX_def, ← partialX_def]; ring
theorem hessian_isothermalPlane_I_I {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    hessian 𝓘(ℝ, ℂ) (u ∘ ofWithMetric) (toWithMetric (isothermalPlaneMetric hlam hpos) z)
        ((planeTangentEquiv _).symm Complex.I) ((planeTangentEquiv _).symm Complex.I) =
      partialY (partialY u) z -
        (2 * lam z)⁻¹ * (partialY lam z * partialY u z - partialX lam z * partialX u z) := by
  rw [hessian_isothermalPlane_apply hu Complex.I Complex.I,
    iteratedFDeriv_two_eq_partial hu Complex.I Complex.I,
    show _root_.fderiv ℝ (fun y ↦ _root_.fderiv ℝ u y Complex.I) z Complex.I =
      partialY (partialY u) z from rfl,
    real_inner_self_eq_norm_sq, Complex.norm_I, one_pow, mul_one, ← partialY_def, ← partialY_def]
  ring
theorem hessian_isothermalPlane_one_I {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    hessian 𝓘(ℝ, ℂ) (u ∘ ofWithMetric) (toWithMetric (isothermalPlaneMetric hlam hpos) z)
        ((planeTangentEquiv _).symm 1) ((planeTangentEquiv _).symm Complex.I) =
      partialX (partialY u) z -
        (2 * lam z)⁻¹ * (partialX lam z * partialY u z + partialY lam z * partialX u z) := by
  rw [hessian_isothermalPlane_apply hu 1 Complex.I, iteratedFDeriv_two_eq_partial hu 1 Complex.I,
    show _root_.fderiv ℝ (fun y ↦ _root_.fderiv ℝ u y Complex.I) z 1 =
      partialX (partialY u) z from rfl,
    show inner ℝ (1 : ℂ) Complex.I = 0 by simp [Complex.inner], mul_zero, sub_zero,
    ← partialX_def, ← partialX_def, ← partialY_def, ← partialY_def]

/-- **Coordinate formula for the Laplace–Beltrami operator on `IsothermalPlane hlam hpos`**:
`Δ_g u = λ⁻¹ (u_xx + u_yy)`. -/
theorem laplaceBeltrami_isothermalPlane_apply {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    laplaceBeltrami 𝓘(ℝ, ℂ) (u ∘ ofWithMetric)
        (toWithMetric (isothermalPlaneMetric hlam hpos) z) =
      (lam z)⁻¹ * (partialX (partialX u) z + partialY (partialY u) z) := by
  set x := toWithMetric (isothermalPlaneMetric hlam hpos) z
  have hsq : Real.sqrt (lam z) ≠ 0 := (Real.sqrt_pos.mpr (hpos z)).ne'
  have hinv_sq : (Real.sqrt (lam z))⁻¹ * (Real.sqrt (lam z))⁻¹ = (lam z)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (hpos z).le]
  let eLin : ℂ ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) x :=
    { toFun := fun a ↦ (Real.sqrt (lam z))⁻¹ • (planeTangentEquiv x).symm a
      invFun := fun v ↦ Real.sqrt (lam z) • planeTangentEquiv x v
      map_add' := fun a b ↦ by simp only [map_add, smul_add]
      map_smul' := fun r a ↦ by rw [map_smul, smul_comm]; rfl
      left_inv := fun a ↦ by
        simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul,
          mul_inv_cancel₀ hsq, one_smul]
      right_inv := fun v ↦ by
        simp only [map_smul, ContinuousLinearEquiv.symm_apply_apply, smul_smul,
          inv_mul_cancel₀ hsq, one_smul] }
  let e : ℂ ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, ℂ) x := eLin.isometryOfInner fun a b ↦ by
    change inner ℝ ((Real.sqrt (lam z))⁻¹ • (planeTangentEquiv x).symm a)
        ((Real.sqrt (lam z))⁻¹ • (planeTangentEquiv x).symm b) = inner ℝ a b
    rw [real_inner_smul_left, real_inner_smul_right, inner_planeTangentEquiv_symm]
    have hmul : (Real.sqrt (lam z))⁻¹ * ((Real.sqrt (lam z))⁻¹ * lam z) = 1 := by
      rw [← mul_assoc, hinv_sq, inv_mul_cancel₀ (hpos z).ne']
    change (Real.sqrt (lam z))⁻¹ * ((Real.sqrt (lam z))⁻¹ * (lam z * inner ℝ a b)) = _
    linear_combination inner ℝ a b * hmul
  let b := Complex.orthonormalBasisOneI.map e
  rw [laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, ℂ) (u ∘ ofWithMetric) x b, Fin.sum_univ_two]
  have hb0 : b 0 = (Real.sqrt (lam z))⁻¹ • (planeTangentEquiv x).symm 1 := by
    rw [OrthonormalBasis.map_apply]; simp [e, eLin, Complex.coe_orthonormalBasisOneI]
  have hb1 : b 1 = (Real.sqrt (lam z))⁻¹ • (planeTangentEquiv x).symm Complex.I := by
    rw [OrthonormalBasis.map_apply]; simp [e, eLin, Complex.coe_orthonormalBasisOneI]
  rw [hb0, hb1, hessian_smul_left, hessian_smul_right, hessian_smul_left, hessian_smul_right,
    hessian_isothermalPlane_one_one hu, hessian_isothermalPlane_I_I hu]
  linear_combination (partialX (partialX u) z + partialY (partialY u) z) * hinv_sq

/-! ### Part 4: The traceless Hessian tensor and Proposition 2.1 source tensor `T^c` -/

private theorem tracelessHessian_coord_eq {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u)
    (x : IsothermalPlane hlam hpos) (v₀ v₁ : TangentSpace 𝓘(ℝ, ℂ) x) :
    hessian 𝓘(ℝ, ℂ) (u ∘ ofWithMetric) x v₀ v₁ -
        (1 / 2 : ℝ) * laplaceBeltrami 𝓘(ℝ, ℂ) (u ∘ ofWithMetric) x * inner ℝ v₀ v₁ =
      (1 / 2 : ℝ) * (partialX (partialX u) x.ofWithMetric - partialY (partialY u) x.ofWithMetric -
          (lam x.ofWithMetric)⁻¹ * partialX lam x.ofWithMetric * partialX u x.ofWithMetric +
          (lam x.ofWithMetric)⁻¹ * partialY lam x.ofWithMetric * partialY u x.ofWithMetric) *
        ((planeTangentEquiv x v₀).re * (planeTangentEquiv x v₁).re -
          (planeTangentEquiv x v₀).im * (planeTangentEquiv x v₁).im) +
      (1 / 2 : ℝ) * (2 * partialX (partialY u) x.ofWithMetric -
          (lam x.ofWithMetric)⁻¹ * partialY lam x.ofWithMetric * partialX u x.ofWithMetric -
          (lam x.ofWithMetric)⁻¹ * partialX lam x.ofWithMetric * partialY u x.ofWithMetric) *
        ((planeTangentEquiv x v₀).re * (planeTangentEquiv x v₁).im +
          (planeTangentEquiv x v₀).im * (planeTangentEquiv x v₁).re) := by
  obtain ⟨z, rfl⟩ : ∃ z, x = toWithMetric _ z :=
    ⟨x.ofWithMetric, (toWithMetric_ofWithMetric _ x).symm⟩
  have hu2 : ContDiffAt ℝ 2 u z := (hu.of_le (by simp)).contDiffAt
  have huM2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) 2 (u ∘ ofWithMetric : IsothermalPlane hlam hpos → ℝ) _ :=
    (contMDiffAt_iff_contDiffAt.mpr hu2).comp _ contMDiff_ofWithMetric.contMDiffAt
  set e₁ := (planeTangentEquiv (toWithMetric (isothermalPlaneMetric hlam hpos) z)).symm 1
  set e₂ := (planeTangentEquiv (toWithMetric (isothermalPlaneMetric hlam hpos) z)).symm Complex.I
  have hdec (w : TangentSpace 𝓘(ℝ, ℂ) (toWithMetric (isothermalPlaneMetric hlam hpos) z)) :
      w = (planeTangentEquiv _ w).re • e₁ + (planeTangentEquiv _ w).im • e₂ :=
    (planeTangentEquiv _).injective <| by
      simp only [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply, e₁, e₂]
      apply Complex.ext <;> simp [Complex.real_smul]
  have h21 := hessian_symm _ huM2 e₂ e₁
  conv_lhs => rw [hdec v₀, hdec v₁]
  simp only [hessian_add_left, hessian_add_right, hessian_smul_left, hessian_smul_right,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h21,
    real_inner_comm e₂ e₁]
  rw [hessian_isothermalPlane_one_one hu2, hessian_isothermalPlane_I_I hu2,
    hessian_isothermalPlane_one_I hu2, laplaceBeltrami_isothermalPlane_apply hu2,
    inner_planeTangentEquiv_symm, inner_planeTangentEquiv_symm, inner_planeTangentEquiv_symm]
  have hI1 : inner ℝ Complex.I (1 : ℂ) = 0 := by simp [Complex.inner]
  simp only [real_inner_self_eq_norm_sq, norm_one, Complex.norm_I, one_pow, mul_one, hI1, mul_zero]
  field_simp [(hpos z).ne']; ring

private def tracelessHessianAt (u : ℂ → ℝ) (x : IsothermalPlane hlam hpos) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ TangentSpace 𝓘(ℝ, ℂ) x) ℝ :=
  let M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 ↦ TangentSpace 𝓘(ℝ, ℂ) x) ℝ :=
    { toFun := fun v ↦ hessian 𝓘(ℝ, ℂ) (u ∘ ofWithMetric) x (v 0) (v 1) -
        (1 / 2 : ℝ) * laplaceBeltrami 𝓘(ℝ, ℂ) (u ∘ ofWithMetric) x * inner ℝ (v 0) (v 1)
      map_update_add' := fun v i a b ↦ by
        rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
          [simp only [Function.update_self, Function.update_of_ne Fin.zero_ne_one.symm,
              hessian_add_left, inner_add_left];
           simp only [Function.update_self, Function.update_of_ne Fin.zero_ne_one,
              hessian_add_right, inner_add_right]] <;> ring
      map_update_smul' := fun v i c a ↦ by
        rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
          [simp only [Function.update_self, Function.update_of_ne Fin.zero_ne_one.symm,
              hessian_smul_left, real_inner_smul_left, smul_eq_mul, RingHom.id_apply];
           simp only [Function.update_self, Function.update_of_ne Fin.zero_ne_one,
              hessian_smul_right, real_inner_smul_right, smul_eq_mul, RingHom.id_apply]] <;> ring }
  have _ : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℂ) x) :=
    Module.Finite.equiv (planeTangentEquiv x).symm.toLinearEquiv
  { M with cont := M.continuous_of_finiteDimensional }
private theorem tracelessHessianAt_apply (u : ℂ → ℝ) (x : IsothermalPlane hlam hpos)
    (v : Fin 2 → TangentSpace 𝓘(ℝ, ℂ) x) :
    tracelessHessianAt u x v = hessian 𝓘(ℝ, ℂ) (u ∘ ofWithMetric) x (v 0) (v 1) -
      (1 / 2 : ℝ) * laplaceBeltrami 𝓘(ℝ, ℂ) (u ∘ ofWithMetric) x * inner ℝ (v 0) (v 1) := rfl

/-- The traceless Hessian tensor field `∇∇ u - (1 / 2) (Δ_g u) g` of a smooth function `u : ℂ → ℝ`
on `IsothermalPlane hlam hpos`. -/
def tracelessHessianPlane {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) :
    SymmetricTensorField 𝓘(ℝ, ℂ) (IsothermalPlane hlam hpos) 2 where
  toFun := tracelessHessianAt u
  isSymm x σ v := by
    rw [tracelessHessianAt_apply, tracelessHessianAt_apply, comp_apply, comp_apply]
    rcases perm_fin2_cases σ with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
    · rw [h0, h1, hessian_symm x ((contMDiffAt_iff_contDiffAt.mpr
        ((hu.of_le (by simp)).contDiffAt)).comp x contMDiff_ofWithMetric.contMDiffAt) (v 1) (v 0),
        real_inner_comm (v 1) (v 0)]
  contMDiff_eval Y hY := by
    have hlinv : ContDiff ℝ ∞ (fun z ↦ (lam z)⁻¹) := hlam.inv fun z ↦ (hpos z).ne'
    have hA : ContDiff ℝ ∞ (fun z ↦ (1 / 2 : ℝ) * (partialX (partialX u) z -
        partialY (partialY u) z - (lam z)⁻¹ * partialX lam z * partialX u z +
        (lam z)⁻¹ * partialY lam z * partialY u z)) :=
      contDiff_const.mul (((contDiff_partialX (contDiff_partialX hu)).sub
        (contDiff_partialY (contDiff_partialY hu))).sub
          ((hlinv.mul (contDiff_partialX hlam)).mul (contDiff_partialX hu)) |>.add
            ((hlinv.mul (contDiff_partialY hlam)).mul (contDiff_partialY hu)))
    have hB : ContDiff ℝ ∞ (fun z ↦ (1 / 2 : ℝ) * (2 * partialX (partialY u) z -
        (lam z)⁻¹ * partialY lam z * partialX u z -
        (lam z)⁻¹ * partialX lam z * partialY u z)) :=
      contDiff_const.mul (((contDiff_const.mul (contDiff_partialX (contDiff_partialY hu))).sub
        ((hlinv.mul (contDiff_partialY hlam)).mul (contDiff_partialX hu))).sub
          ((hlinv.mul (contDiff_partialX hlam)).mul (contDiff_partialY hu)))
    have heq : (fun x : IsothermalPlane hlam hpos ↦ tracelessHessianAt u x (fun i ↦ Y i x)) =
        fun x ↦ mkPlaneSymmetricTensorField₂ (hlam := hlam) (hpos := hpos) hA hB hA.neg x
          (fun i ↦ Y i x) := funext fun x ↦ by
      rw [tracelessHessianAt_apply, tracelessHessian_coord_eq hu,
        mkPlaneSymmetricTensorField₂_apply]; ring
    rw [heq]
    exact (mkPlaneSymmetricTensorField₂ (hlam := hlam) (hpos := hpos) hA hB hA.neg).contMDiff_eval
      Y hY
@[simp] theorem tracelessHessianPlane_apply {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u)
    (x : IsothermalPlane hlam hpos) (v : Fin 2 → TangentSpace 𝓘(ℝ, ℂ) x) :
    tracelessHessianPlane (hlam := hlam) (hpos := hpos) hu x v =
      hessian 𝓘(ℝ, ℂ) (u ∘ ofWithMetric) x (v 0) (v 1) -
        (1 / 2 : ℝ) * laplaceBeltrami 𝓘(ℝ, ℂ) (u ∘ ofWithMetric) x * inner ℝ (v 0) (v 1) := by rfl
theorem tracelessHessianPlane_one_one {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (z : ℂ) :
    tracelessHessianPlane (hlam := hlam) (hpos := hpos) hu (toWithMetric _ z)
        (fun _ ↦ (planeTangentEquiv _).symm 1) =
      (1 / 2 : ℝ) * (partialX (partialX u) z - partialY (partialY u) z -
        (lam z)⁻¹ * partialX lam z * partialX u z +
        (lam z)⁻¹ * partialY lam z * partialY u z) := by
  rw [tracelessHessianPlane_apply, tracelessHessian_coord_eq hu]; simp
theorem tracelessHessianPlane_I_I {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (z : ℂ) :
    tracelessHessianPlane (hlam := hlam) (hpos := hpos) hu (toWithMetric _ z)
        (fun _ ↦ (planeTangentEquiv _).symm Complex.I) =
      -(1 / 2 : ℝ) * (partialX (partialX u) z - partialY (partialY u) z -
        (lam z)⁻¹ * partialX lam z * partialX u z +
        (lam z)⁻¹ * partialY lam z * partialY u z) := by
  rw [tracelessHessianPlane_apply, tracelessHessian_coord_eq hu]; simp
theorem tracelessHessianPlane_one_I {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (z : ℂ) :
    tracelessHessianPlane (hlam := hlam) (hpos := hpos) hu (toWithMetric _ z)
        ![(planeTangentEquiv _).symm 1, (planeTangentEquiv _).symm Complex.I] =
      (1 / 2 : ℝ) * (2 * partialX (partialY u) z -
        (lam z)⁻¹ * partialY lam z * partialX u z -
        (lam z)⁻¹ * partialX lam z * partialY u z) := by
  rw [tracelessHessianPlane_apply, tracelessHessian_coord_eq hu]; simp
/-- The traceless source symmetric `2`-tensor `T^c` associated to `(c₁, c₂) ∈ ℝ²`:
`T^c_{11} = -T^c_{22} = (1 / 2) λ (-c₂ λ_x + c₁ λ_y)` and
`T^c_{12} = (1 / 2) λ (c₁ λ_x + c₂ λ_y)`. -/
def sourceTensorTc (hlam : ContDiff ℝ ∞ lam) (hpos : ∀ z, 0 < lam z) (c₁ c₂ : ℝ) :
    SymmetricTensorField 𝓘(ℝ, ℂ) (IsothermalPlane hlam hpos) 2 :=
  let hlin (a b : ℝ) : ContDiff ℝ ∞ (fun z ↦ (1 / 2 : ℝ) * lam z *
      (a * partialX lam z + b * partialY lam z)) :=
    (contDiff_const.mul hlam).mul
      ((contDiff_const.mul (contDiff_partialX hlam)).add
        (contDiff_const.mul (contDiff_partialY hlam)))
  mkPlaneSymmetricTensorField₂ (hlin (-c₂) c₁) (hlin c₁ c₂)
    (by simpa only [neg_mul] using (hlin (-c₂) c₁).neg)
@[simp] theorem sourceTensorTc_one_one (c₁ c₂ : ℝ) (z : ℂ) :
    sourceTensorTc hlam hpos c₁ c₂ (toWithMetric _ z) (fun _ ↦ (planeTangentEquiv _).symm 1) =
      (1 / 2 : ℝ) * lam z * (-c₂ * partialX lam z + c₁ * partialY lam z) := by simp [sourceTensorTc]
@[simp] theorem sourceTensorTc_I_I (c₁ c₂ : ℝ) (z : ℂ) :
    sourceTensorTc hlam hpos c₁ c₂ (toWithMetric _ z)
        (fun _ ↦ (planeTangentEquiv _).symm Complex.I) =
      -(1 / 2 : ℝ) * lam z * (-c₂ * partialX lam z + c₁ * partialY lam z) := by
  simp [sourceTensorTc]
@[simp] theorem sourceTensorTc_one_I (c₁ c₂ : ℝ) (z : ℂ) :
    sourceTensorTc hlam hpos c₁ c₂ (toWithMetric _ z)
        ![(planeTangentEquiv _).symm 1, (planeTangentEquiv _).symm Complex.I] =
      (1 / 2 : ℝ) * lam z * (c₁ * partialX lam z + c₂ * partialY lam z) := by simp [sourceTensorTc]
theorem isPeriodic_sourceTensorTc {Γ : Submodule ℤ ℂ} (hper : IsLatticePeriodic Γ lam)
    (c₁ c₂ : ℝ) : IsPeriodicSymmetricTensorField Γ (sourceTensorTc hlam hpos c₁ c₂) :=
  fun γ hγ z _ ↦ by
    simp [sourceTensorTc, (isLatticePeriodic_iff.mp hper) γ hγ z,
      (isLatticePeriodic_iff.mp hper.partialX) γ hγ z,
      (isLatticePeriodic_iff.mp hper.partialY) γ hγ z]
theorem isPeriodic_tracelessHessianPlane {Γ : Submodule ℤ ℂ} {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hper : IsLatticePeriodic Γ lam)
    (hux : IsLatticePeriodic Γ (partialX u)) (huy : IsLatticePeriodic Γ (partialY u)) :
    IsPeriodicSymmetricTensorField Γ (tracelessHessianPlane (hlam := hlam) (hpos := hpos) hu) := by
  intro γ hγ z v
  rw [tracelessHessianPlane_apply, tracelessHessianPlane_apply,
    tracelessHessian_coord_eq hu, tracelessHessian_coord_eq hu]
  simp only [ContinuousLinearEquiv.apply_symm_apply, (isLatticePeriodic_iff.mp hper) γ hγ z,
    (isLatticePeriodic_iff.mp hper.partialX) γ hγ z,
    (isLatticePeriodic_iff.mp hper.partialY) γ hγ z, (isLatticePeriodic_iff.mp hux) γ hγ z,
    (isLatticePeriodic_iff.mp huy) γ hγ z, (isLatticePeriodic_iff.mp hux.partialX) γ hγ z,
    (isLatticePeriodic_iff.mp huy.partialY) γ hγ z, (isLatticePeriodic_iff.mp huy.partialX) γ hγ z]
/-- Coordinate equivalence of the traceless Hessian equation: `∇∇ u - (1 / 2) (Δ_g u) g = T^c`
holds on `IsothermalPlane hlam hpos` if and only if
`u_xx - u_yy - λ⁻¹ λ_x u_x + λ⁻¹ λ_y u_y = λ(-c₂ λ_x + c₁ λ_y)` and
`2 u_xy - λ⁻¹ λ_y u_x - λ⁻¹ λ_x u_y = λ(c₁ λ_x + c₂ λ_y)` everywhere on `ℂ`. -/
theorem tracelessHessianPlane_eq_sourceTensorTc_iff {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u)
    (c₁ c₂ : ℝ) :
    tracelessHessianPlane (hlam := hlam) (hpos := hpos) hu = sourceTensorTc hlam hpos c₁ c₂ ↔
      ∀ z : ℂ,
        (partialX (partialX u) z - partialY (partialY u) z -
            (lam z)⁻¹ * partialX lam z * partialX u z +
            (lam z)⁻¹ * partialY lam z * partialY u z =
          lam z * (-c₂ * partialX lam z + c₁ * partialY lam z)) ∧
        (2 * partialX (partialY u) z -
            (lam z)⁻¹ * partialY lam z * partialX u z -
            (lam z)⁻¹ * partialX lam z * partialY u z =
          lam z * (c₁ * partialX lam z + c₂ * partialY lam z)) := by
  refine ⟨fun h z ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrArg (fun T ↦ T (toWithMetric _ z) (fun _ ↦ (planeTangentEquiv _).symm 1)) h
    have h2 := congrArg (fun T ↦ T (toWithMetric _ z)
      ![(planeTangentEquiv _).symm 1, (planeTangentEquiv _).symm Complex.I]) h
    rw [tracelessHessianPlane_one_one hu z, sourceTensorTc_one_one] at h1
    rw [tracelessHessianPlane_one_I hu z, sourceTensorTc_one_I] at h2
    exact ⟨by linarith, by linarith⟩
  · ext x v
    rw [tracelessHessianPlane_apply, tracelessHessian_coord_eq hu, sourceTensorTc,
      mkPlaneSymmetricTensorField₂_apply]
    obtain ⟨h1, h2⟩ := h x.ofWithMetric; rw [h1, h2]; ring
/-! ### Part 5: One-dimensional profiles, Killing fields, and reducible rank-3 Killing tensors -/
/-- A constant-direction vector field on `IsothermalPlane hlam hpos` is Killing if and only if `λ`
has vanishing directional derivative along `c₀`. -/
theorem isKillingField_planeConstField_iff (c₀ : ℂ) :
    IsKillingField 𝓘(ℝ, ℂ) (planeConstField hlam hpos c₀) ↔
      ∀ z : ℂ, _root_.fderiv ℝ lam z c₀ = 0 := by
  rw [(isMetricCompatible_leviCivitaConnection (M := IsothermalPlane hlam hpos)
        𝓘(ℝ, ℂ)).isKillingField_iff_inner_self
      (torsion_leviCivitaConnection_eq_zero (M := IsothermalPlane hlam hpos) 𝓘(ℝ, ℂ))]
  have hinner (z v : ℂ) :
      inner ℝ (leviCivitaConnection 𝓘(ℝ, ℂ) (IsothermalPlane hlam hpos)
          (planeConstField hlam hpos c₀) (toWithMetric _ z) ((planeTangentEquiv _).symm v))
        ((planeTangentEquiv _).symm v) =
        (1 / 2 : ℝ) * _root_.fderiv ℝ lam z c₀ * ‖v‖ ^ 2 := by
    rw [inner_isothermalPlane, ContinuousLinearEquiv.apply_symm_apply,
      leviCivitaConnection_isothermalPlane_apply (contMDiff_planeConstField c₀) z v]
    simp only [planeTangentEquiv_planeConstField, fderiv_const_apply, _root_.zero_apply, zero_add,
      conformalChristoffel, real_inner_smul_left, inner_sub_left]
    have hgv : inner ℝ ((partialX lam z : ℂ) + (partialY lam z : ℂ) * Complex.I) v =
        _root_.fderiv ℝ lam z v := by rw [← gradient_eq_partialX_partialY, inner_gradient_left]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hgv]
    field_simp [(hpos z).ne']; ring
  refine ⟨fun ⟨_, h⟩ z ↦ ?_, fun h ↦ ⟨contMDiff_planeConstField c₀, fun x u ↦ ?_⟩⟩
  · have h1 := h (toWithMetric _ z) ((planeTangentEquiv _).symm 1)
    rw [hinner z 1, norm_one, one_pow, mul_one] at h1; linarith
  · obtain ⟨z, rfl⟩ : ∃ z, x = toWithMetric _ z :=
      ⟨x.ofWithMetric, (toWithMetric_ofWithMetric _ x).symm⟩
    rw [← (planeTangentEquiv _).symm_apply_apply u, hinner z, h z]; ring
end PlaneFormulas
section OneDimensionalProfiles
variable {Γ : Submodule ℤ ℂ} [DiscreteTopology Γ]
  {lam : ℂ → ℝ} {hlam : ContDiff ℝ ∞ lam} {hpos : ∀ z, 0 < lam z} {hper : IsLatticePeriodic Γ lam}
/-- Every smooth positive `Γ`-periodic one-dimensional conformal factor `λ(z) = μ(α x + β y)`
gives an isothermal Riemannian torus `(ℂ / Γ, λ |dz|²)` admitting a non-zero Killing vector field.
-/
theorem exists_nonzero_killingField_of_isOneDimensionalPeriodic
    (h1D : IsOneDimensionalPeriodic Γ lam) :
    ∃ X : Π y : IsothermalRiemannianTorus Γ hlam hpos hper, TangentSpace 𝓘(ℝ, ℂ) y,
      IsKillingField 𝓘(ℝ, ℂ) X ∧ X ≠ 0 := by
  rw [exists_nonzero_killingField_torus_iff_periodic_plane]
  obtain ⟨-, μ, α, β, -, hlam_eq⟩ := isOneDimensionalPeriodic_iff.mp h1D
  let c₀ : ℂ := if α = 0 ∧ β = 0 then 1 else (-β : ℂ) + Complex.I * α
  have hc₀_ne : c₀ ≠ 0 := by
    dsimp only [c₀]; split_ifs with h0
    · exact one_ne_zero
    · exact fun hEq ↦ h0 ⟨by simpa using congrArg Complex.im hEq,
        neg_eq_zero.mp (by simpa using congrArg Complex.re hEq)⟩
  have hderiv (z : ℂ) : _root_.fderiv ℝ lam z c₀ = 0 := by
    have hconst : (fun t : ℝ ↦ lam (z + t • c₀)) = fun _ ↦ lam z := funext fun t ↦ by
      rw [hlam_eq, hlam_eq]; congr 1; dsimp only [c₀]; split_ifs with h0
      · simp [h0.1, h0.2]
      · simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
          Complex.I_re, Complex.I_im]; ring
    have hf : HasFDerivAt lam (_root_.fderiv ℝ lam z) (z + (0 : ℝ) • c₀) := by
      simpa using (hlam.differentiable (by simp) z).hasFDerivAt
    have hd : HasDerivAt (fun t : ℝ ↦ lam (z + t • c₀)) (_root_.fderiv ℝ lam z c₀) 0 := by
      simpa only [comp_def, id_eq, one_smul] using
        hf.comp_hasDerivAt (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const c₀).const_add z)
    rw [hconst] at hd; exact hd.unique (hasDerivAt_const 0 (lam z))
  refine ⟨planeConstField hlam hpos c₀, isPeriodic_planeConstField Γ c₀,
    (isKillingField_planeConstField_iff c₀).mpr hderiv, fun h0 ↦ hc₀_ne ?_⟩
  simpa only [planeTangentEquiv_planeConstField, Pi.zero_apply, map_zero] using
    congrArg (planeTangentEquiv (toWithMetric _ (0 : ℂ))) (congrFun h0 (toWithMetric _ 0))
/-- Every smooth positive `Γ`-periodic one-dimensional conformal factor produces a non-zero
reducible rank-`3` Killing tensor field on `(ℂ / Γ, λ |dz|²)` as the symmetric cube of the dual
`1`-form of a non-zero Killing vector field. -/
theorem exists_reducible_rank3_killingTensor_of_isOneDimensionalPeriodic
    (h1D : IsOneDimensionalPeriodic Γ lam) :
    ∃ f : SymmetricTensorField 𝓘(ℝ, ℂ) (IsothermalRiemannianTorus Γ hlam hpos hper) 3,
      IsKillingTensor f ∧ f ≠ 0 ∧ ¬ IsIrreducibleKillingTensor f := by
  obtain ⟨X, hXK, hXne⟩ := exists_nonzero_killingField_of_isOneDimensionalPeriodic
    (hlam := hlam) (hpos := hpos) (hper := hper) h1D
  let α := oneFormOfVectorField X hXK.contMDiff
  have hαK : IsKillingTensor α :=
    (isKillingTensor_oneFormOfVectorField_iff hXK.contMDiff).mpr hXK
  exact ⟨symmCubeOneForm α, hαK.symmCubeOneForm,
    symmCubeOneForm_ne_zero ((oneFormOfVectorField_ne_zero_iff hXK.contMDiff).mpr hXne),
    not_isIrreducibleKillingTensor_symmCubeOneForm α hαK⟩
end OneDimensionalProfiles
end Papers.arxiv_2011_09603
end
