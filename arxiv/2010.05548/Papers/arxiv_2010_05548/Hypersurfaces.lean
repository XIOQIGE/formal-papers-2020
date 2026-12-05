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

public import PaperLib.Geometry.Riemannian.BiharmonicMap
public import PaperLib.Geometry.Riemannian.CodimOneGauss
public import PaperLib.Geometry.Riemannian.IsometricEmbedding
public import PaperLib.Geometry.Riemannian.PullbackConnection
public import Papers.arxiv_2010_05548.Defs

import PaperLib.Geometry.Riemannian.SubmanifoldGeometry
import TauCeti.Geometry.Lie.IntegralCurve
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Nil.Connection
import TauCeti.Geometry.Manifold.Riemannian.Nil.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# Hypersurfaces of Generalized `f.pk`-Space Forms for `arXiv:2010.05548v1`

Formalizes Section 4 (`main.tex:345-451`) of Punam Gupta and
Sanjay Kumar Singh, *"Second Order parallel tensor on generalized f.pk-space form and hypersurfaces
of generalized f.pk-space form"* (`arXiv:2010.05548v1`): tangential hypersurfaces and Eq. `(4.1)`,
Theorem 4.1 (`n = 1` counterexample on `TauCeti.Nil` and `1 < n` repair), Remark 4.2, and the
Case-2 refutation of Theorem 4.3 on `S⁵` and `S⁵ × ℝ` with Clifford-torus non-vacuity witnesses.
See `README.md#formalization-notes`.
-/

public noncomputable section

namespace Papers.arxiv_2010_05548

open Bundle FiberBundle FramedGeometry Metric Module TauCeti TauCeti.Manifold
open CovariantDerivative (leviCivitaConnection)
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti

/-! ### Section 4.1: Tangential Hypersurfaces, Parallelness, and Eq. `(4.1)` -/

section HypersurfacePrelims
variable {E_M H_M M E_N H_N N : Type*}
  [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [TopologicalSpace H_M]
  (I_M : ModelWithCorners ℝ E_M H_M) [TopologicalSpace M] [ChartedSpace H_M M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [TopologicalSpace H_N]
  {I_N : ModelWithCorners ℝ E_N H_N} [TopologicalSpace N] [ChartedSpace H_N N]
  [IsManifold I_N ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]

/-- Smooth codimension-1 isometric immersion `φ : M → N` tangent to every `S.ξ i`. -/
def IsTangentialHypersurface {s : ℕ} (S : MetricFPKStructure I_N N s) (φ : M → N) : Prop :=
  IsIsometricImmersion I_M I_N ∞ φ ∧ Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1 ∧
    ∀ (i : Fin s) (x : M), S.ξ i (φ x) ∈ LinearMap.range (mfderiv I_M I_N φ x).toLinearMap

/-- Unfolding lemma for `IsTangentialHypersurface`. -/
theorem isTangentialHypersurface_def {s : ℕ} (S : MetricFPKStructure I_N N s) (φ : M → N) :
    IsTangentialHypersurface I_M S φ ↔ IsIsometricImmersion I_M I_N ∞ φ ∧
      Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1 ∧ ∀ (i : Fin s) (x : M),
        S.ξ i (φ x) ∈ LinearMap.range (mfderiv I_M I_N φ x).toLinearMap := Iff.rfl

/-- Characterization of `IsTangentialHypersurface`. -/
@[simp, grind =]
theorem isTangentialHypersurface_iff {s : ℕ} (S : MetricFPKStructure I_N N s) (φ : M → N) :
    IsTangentialHypersurface I_M S φ ↔ IsIsometricImmersion I_M I_N ∞ φ ∧
      Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1 ∧ ∀ (i : Fin s) (x : M),
        S.ξ i (φ x) ∈ LinearMap.range (mfderiv I_M I_N φ x).toLinearMap := Iff.rfl
end HypersurfacePrelims

section HypersurfaceSecondForm
variable {E_M H_M M E_N H_N N : Type*}
  [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M] [TopologicalSpace H_M]
  (I_M : ModelWithCorners ℝ E_M H_M) [TopologicalSpace M] [ChartedSpace H_M M]
  [IsManifold I_M ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N] [TopologicalSpace H_N]
  (I_N : ModelWithCorners ℝ E_N H_N) [TopologicalSpace N] [ChartedSpace H_N N]
  [IsManifold I_N ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

/-- Hypersurface scalar second fundamental form `h(u, v) = ⟪II_φ(x)(u, v), ν⟫`. -/
def hypersurfaceSecondForm (φ : M → N) (x : M) (ν : TangentSpace I_N (φ x))
    (u v : TangentSpace I_M x) : ℝ :=
  inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x u v) ν

/-- Unfolding lemma for `hypersurfaceSecondForm`. -/
theorem hypersurfaceSecondForm_def (φ : M → N) (x : M) (ν : TangentSpace I_N (φ x))
    (u v : TangentSpace I_M x) : hypersurfaceSecondForm I_M I_N φ x ν u v =
      inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x u v) ν := by rfl

/-- Relation to `scalarSecondFundamentalForm`: `h_ν(u, v) = -A_ν(u, v)`. -/
theorem hypersurfaceSecondForm_eq_neg_scalarSecondFundamentalForm (φ : M → N) (x : M)
    (ν : TangentSpace I_N (φ x)) (u v : TangentSpace I_M x) : hypersurfaceSecondForm
      I_M I_N φ x ν u v = -scalarSecondFundamentalForm I_M I_N φ x ν u v := by
  have : IsManifold I_N 2 N := .of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
    .of_le (n := ∞) (by simp)
  rw [hypersurfaceSecondForm_def, scalarSecondFundamentalForm_def, neg_neg]

/-- Relation to `immersionShapeOperator`: `h_ν(u, v) = ⟪S_ν u, v⟫`. -/
theorem hypersurfaceSecondForm_eq_inner_immersionShapeOperator [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x) (ν : TangentSpace I_N (φ x))
    (u v : TangentSpace I_M x) : hypersurfaceSecondForm I_M I_N φ x ν u v =
      inner ℝ (immersionShapeOperator I_M I_N φ x ν u) v := by
  rw [hypersurfaceSecondForm_def, inner_immersionShapeOperator_apply hφ]

/-- Parallel hypersurface predicate `∇̃ h = 0` (`covDerivSecondFundamentalForm = 0`). -/
def IsParallelHypersurface (φ : C^∞⟮I_M, M; I_N, N⟯) : Prop :=
  ∀ ⦃X Y Z : Π y : M, TangentSpace I_M y⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
    CMDiff ∞ (T% Z) → ∀ x : M, covDerivSecondFundamentalForm I_M I_N φ X Y Z x = 0

/-- Unfolding lemma for `IsParallelHypersurface`. -/
theorem isParallelHypersurface_def (φ : C^∞⟮I_M, M; I_N, N⟯) :
    IsParallelHypersurface I_M I_N φ ↔ ∀ ⦃X Y Z : Π y : M, TangentSpace I_M y⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ∀ x : M,
        covDerivSecondFundamentalForm I_M I_N φ X Y Z x = 0 := Iff.rfl

/-- Characterization of `IsParallelHypersurface`. -/
@[simp, grind =]
theorem isParallelHypersurface_iff (φ : C^∞⟮I_M, M; I_N, N⟯) :
    IsParallelHypersurface I_M I_N φ ↔ ∀ ⦃X Y Z : Π y : M, TangentSpace I_M y⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ∀ x : M,
        covDerivSecondFundamentalForm I_M I_N φ X Y Z x = 0 := Iff.rfl
end HypersurfaceSecondForm

section TangentPullback
variable {E_M H_M M E_N H_N N : Type*}
  [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M] [TopologicalSpace H_M]
  (I_M : ModelWithCorners ℝ E_M H_M) [TopologicalSpace M] [ChartedSpace H_M M]
  [IsManifold I_M ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [TopologicalSpace H_N]
  (I_N : ModelWithCorners ℝ E_N H_N) [TopologicalSpace N] [ChartedSpace H_N N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]

/-- Pullback of `v ∈ T_{φ x} N` to `T_x M` via Riesz duality of `w ↦ ⟪v, dφ_x w⟫`. -/
def ambientTangentPullback (φ : M → N) (x : M) (v : TangentSpace I_N (φ x)) :
    TangentSpace I_M x :=
  let _ := VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
  Riemannian.Tensor.rieszDual (I := I_M) x ((innerSL ℝ v).comp (mfderiv I_M I_N φ x))

/-- Unfolding lemma for `ambientTangentPullback`. -/
theorem ambientTangentPullback_def (φ : M → N) (x : M) (v : TangentSpace I_N (φ x)) :
    ambientTangentPullback I_M I_N φ x v =
      let _ := VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
      Riemannian.Tensor.rieszDual (I := I_M) x ((innerSL ℝ v).comp (mfderiv I_M I_N φ x)) := by rfl

/-- Defining inner-product property of `ambientTangentPullback`. -/
theorem inner_ambientTangentPullback (φ : M → N) (x : M) (v : TangentSpace I_N (φ x))
    (w : TangentSpace I_M x) :
    inner ℝ (ambientTangentPullback I_M I_N φ x v) w = inner ℝ v (mfderiv I_M I_N φ x w) := by
  let _ := VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
  rw [ambientTangentPullback_def, Riemannian.Tensor.inner_rieszDual]; rfl

/-- For an isometric immersion, `ambientTangentPullback` is a left inverse to `mfderiv φ x`. -/
theorem ambientTangentPullback_mfderiv {r : ℕ∞ω} {φ : M → N}
    (hφ : IsIsometricImmersion I_M I_N r φ) (x : M) (w : TangentSpace I_M x) :
    ambientTangentPullback I_M I_N φ x (mfderiv I_M I_N φ x w) = w := by
  refine ext_inner_right ℝ fun z ↦ ?_; rw [inner_ambientTangentPullback, hφ.inner_mfderiv]

/-- For an isometric immersion, `dφ_x (ambientTangentPullback x v)` is the orthogonal projection
of `v` onto `range (dφ_x)`. -/
theorem mfderiv_ambientTangentPullback {r : ℕ∞ω} {φ : M → N}
    (hφ : IsIsometricImmersion I_M I_N r φ) (x : M) (v : TangentSpace I_N (φ x)) :
    mfderiv I_M I_N φ x (ambientTangentPullback I_M I_N φ x v) =
      (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap).starProjection v := by
  symm; refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (LinearMap.mem_range_self _ _) ?_
  rintro _ ⟨w, rfl⟩
  change inner ℝ (v - mfderiv I_M I_N φ x (ambientTangentPullback I_M I_N φ x v))
    (mfderiv I_M I_N φ x w) = 0
  rw [inner_sub_left, ← inner_ambientTangentPullback, ← hφ.inner_mfderiv, sub_self]
end TangentPullback

section SemiParallelDef
variable {E_M H_M M E_N H_N N : Type*}
  [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M] [TopologicalSpace H_M]
  (I_M : ModelWithCorners ℝ E_M H_M) [TopologicalSpace M] [ChartedSpace H_M M]
  [IsManifold I_M ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N] [TopologicalSpace H_N]
  (I_N : ModelWithCorners ℝ E_N H_N) [TopologicalSpace N] [ChartedSpace H_N N] [T2Space N]
  [IsManifold I_N ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

/-- Eq. `(4.1)` (`\label{eq-hy}`, `main.tex:361`):
`(R̃.h)(u, v, w, z) = -h((R̃(dφ u, dφ v) dφ w)ᵀ, z) - h(w, (R̃(dφ u, dφ v) dφ z)ᵀ)`. -/
def semiParallelSecondFormTensor (φ : M → N) (x : M) (ν : TangentSpace I_N (φ x))
    (u v w z : TangentSpace I_M x) : ℝ :=
  let R := (leviCivitaConnection I_N N).curvatureTensor (φ x)
    (mfderiv I_M I_N φ x u) (mfderiv I_M I_N φ x v);
  -hypersurfaceSecondForm I_M I_N φ x ν
      (ambientTangentPullback I_M I_N φ x (R (mfderiv I_M I_N φ x w))) z -
    hypersurfaceSecondForm I_M I_N φ x ν w
      (ambientTangentPullback I_M I_N φ x (R (mfderiv I_M I_N φ x z)))

/-- Unfolding lemma for `semiParallelSecondFormTensor`. -/
theorem semiParallelSecondFormTensor_def (φ : M → N) (x : M) (ν : TangentSpace I_N (φ x))
    (u v w z : TangentSpace I_M x) : semiParallelSecondFormTensor I_M I_N φ x ν u v w z =
      -hypersurfaceSecondForm I_M I_N φ x ν (ambientTangentPullback I_M I_N φ x
          ((leviCivitaConnection I_N N).curvatureTensor (φ x)
            (mfderiv I_M I_N φ x u) (mfderiv I_M I_N φ x v) (mfderiv I_M I_N φ x w))) z -
        hypersurfaceSecondForm I_M I_N φ x ν w (ambientTangentPullback I_M I_N φ x
          ((leviCivitaConnection I_N N).curvatureTensor (φ x)
            (mfderiv I_M I_N φ x u) (mfderiv I_M I_N φ x v) (mfderiv I_M I_N φ x z))) := by rfl

/-- Evaluation of `semiParallelSecondFormTensor` when both curvature values lie in `range dφ`. -/
theorem semiParallelSecondFormTensor_eq_of_mem_range {r : ℕ∞ω} {φ : M → N}
    (hφ : IsIsometricImmersion I_M I_N r φ) (x : M) (ν : TangentSpace I_N (φ x))
    {u v w z w' z' : TangentSpace I_M x}
    (hw : (leviCivitaConnection I_N N).curvatureTensor (φ x) (mfderiv I_M I_N φ x u)
        (mfderiv I_M I_N φ x v) (mfderiv I_M I_N φ x w) = mfderiv I_M I_N φ x w')
    (hz : (leviCivitaConnection I_N N).curvatureTensor (φ x) (mfderiv I_M I_N φ x u)
        (mfderiv I_M I_N φ x v) (mfderiv I_M I_N φ x z) = mfderiv I_M I_N φ x z') :
    semiParallelSecondFormTensor I_M I_N φ x ν u v w z =
      -hypersurfaceSecondForm I_M I_N φ x ν w' z - hypersurfaceSecondForm I_M I_N φ x ν w z' := by
  rw [semiParallelSecondFormTensor_def, hw, hz, ambientTangentPullback_mfderiv I_M I_N hφ x w',
    ambientTangentPullback_mfderiv I_M I_N hφ x z']

/-- A hypersurface is *semi-parallel* under Eq. `(4.1)` if `(R̃.h)(u, v, w, z) = 0` everywhere. -/
def IsSemiParallelHypersurface (φ : M → N) : Prop :=
  ∀ (x : M) (ν : TangentSpace I_N (φ x)),
    ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ → ‖ν‖ = 1 →
      ∀ u v w z : TangentSpace I_M x, semiParallelSecondFormTensor I_M I_N φ x ν u v w z = 0

/-- Unfolding lemma for `IsSemiParallelHypersurface`. -/
theorem isSemiParallelHypersurface_def (φ : M → N) : IsSemiParallelHypersurface I_M I_N φ ↔
    ∀ (x : M) (ν : TangentSpace I_N (φ x)), ν ∈ (LinearMap.range
      (mfderiv I_M I_N φ x).toLinearMap)ᗮ → ‖ν‖ = 1 → ∀ u v w z : TangentSpace I_M x,
        semiParallelSecondFormTensor I_M I_N φ x ν u v w z = 0 := Iff.rfl

/-- Characterization of `IsSemiParallelHypersurface`. -/
@[simp, grind =]
theorem isSemiParallelHypersurface_iff (φ : M → N) : IsSemiParallelHypersurface I_M I_N φ ↔
    ∀ (x : M) (ν : TangentSpace I_N (φ x)), ν ∈ (LinearMap.range
      (mfderiv I_M I_N φ x).toLinearMap)ᗮ → ‖ν‖ = 1 → ∀ u v w z : TangentSpace I_M x,
        semiParallelSecondFormTensor I_M I_N φ x ν u v w z = 0 := Iff.rfl
end SemiParallelDef

/-! ### Section 4.2: Theorem 4.1 Counterexample for `n = 1` on `TauCeti.Nil` -/

section NilCounterexample

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev R3 := ℝ × ℝ × ℝ
private abbrev nilLie (a : R3) : GroupLieAlgebra 𝓘(ℝ, R3) Nil :=
  (tangentSpaceCastModel 𝓘(ℝ, R3) (1 : Nil)).symm a
private local instance instIsManifoldInftyNil : IsManifold 𝓘(ℝ, R3) ∞ Nil :=
  .of_le (n := ω) (by simp)
private local instance instIsContMDiffRiemannianBundleInftyNil :
    IsContMDiffRiemannianBundle 𝓘(ℝ, R3) ∞ R3 (fun p : Nil ↦ TangentSpace 𝓘(ℝ, R3) p) :=
  .of_le (n := ω) (by simp)

private local instance instLieGroupInftyNil : LieGroup 𝓘(ℝ, R3) ∞ Nil := by
  let φ := Nil.toProdDiffeomorph
  let _ : ContMDiffMul 𝓘(ℝ, R3) ∞ Nil := ⟨by
    rw [show (fun p : Nil × Nil ↦ p.1 * p.2) = φ.symm ∘ (fun r : R3 × R3 ↦
        (r.1.1 + r.2.1, r.1.2.1 + r.2.2.1, r.1.2.2 + r.2.2.2 + r.1.1 * r.2.2.1)) ∘
        fun q ↦ (φ q.1, φ q.2) from funext fun ⟨p, q⟩ ↦ by apply Nil.ext <;> simp [φ]]
    exact φ.symm.contMDiff.comp ((by fun_prop : ContDiff ℝ ∞ fun r : R3 × R3 ↦
        (r.1.1 + r.2.1, r.1.2.1 + r.2.2.1, r.1.2.2 + r.2.2.2 + r.1.1 * r.2.2.1)).contMDiff.comp
      ((φ.contMDiff.comp contMDiff_fst).prodMk_space (φ.contMDiff.comp contMDiff_snd)))⟩
  refine { contMDiff_inv := ?_ }
  rw [show (fun p : Nil ↦ p⁻¹) = φ.symm ∘ (fun r : R3 ↦ (-r.1, -r.2.1, -r.2.2 + r.1 * r.2.1)) ∘
      φ from funext fun p ↦ by apply Nil.ext <;> simp [φ]]
  exact φ.symm.contMDiff.comp ((by fun_prop : ContDiff ℝ ∞ fun r : R3 ↦
    (-r.1, -r.2.1, -r.2.2 + r.1 * r.2.1)).contMDiff.comp φ.contMDiff)

private local instance instLieGroupMin3Nil : LieGroup 𝓘(ℝ, R3) (minSmoothness ℝ 3) Nil :=
  let _ : ContMDiffMul 𝓘(ℝ, R3) (minSmoothness ℝ 3) Nil :=
    ⟨instLieGroupInftyNil.contMDiff_mul.of_le (by simp)⟩
  { contMDiff_inv := instLieGroupInftyNil.contMDiff_inv.of_le (by simp) }

private abbrev nilFrame (a : R3) : Π p : Nil, TangentSpace 𝓘(ℝ, R3) p :=
  mulInvariantVectorField (I := 𝓘(ℝ, R3)) (G := Nil) (nilLie a)
private theorem nilFrame_eq (a : R3) :
    nilFrame a = mulInvariantVectorField (I := 𝓘(ℝ, R3)) (G := Nil) a := rfl
private theorem contMDiff_nilFrame (a : R3) :
    ContMDiff 𝓘(ℝ, R3) 𝓘(ℝ, R3).tangent ∞ (T% (nilFrame a)) :=
  contMDiff_mulInvariantVectorField_infty (I := 𝓘(ℝ, R3)) (G := Nil) (nilLie a)
private def nilGamma (a : R3) (t : ℝ) : Nil :=
  mulInvariantIntegralCurve (I := 𝓘(ℝ, R3)) (G := Nil) (nilLie a) (1 : Nil) t
private theorem nilGamma_zero (a : R3) : nilGamma a 0 = 1 :=
  mulInvariantIntegralCurve_zero (nilLie a) (1 : Nil)
private theorem nilGamma_add (a : R3) (s t : ℝ) :
    nilGamma a (s + t) = nilGamma a s * nilGamma a t := mulInvariantIntegralCurve_add (nilLie a) s t
private theorem contMDiff_nilGamma (a : R3) : ContMDiff 𝓘(ℝ) 𝓘(ℝ, R3) ∞ (nilGamma a) :=
  contMDiff_mulInvariantIntegralCurve (nilLie a) (1 : Nil)

private theorem orthogonalToIsom_comp_nilGamma (g : Matrix.orthogonalGroup (Fin 2) ℝ) (a b : R3)
    (hb : mfderiv 𝓘(ℝ, R3) 𝓘(ℝ, R3) (Nil.orthogonalToIsom g) (1 : Nil) (nilLie a) = nilLie b)
    (t : ℝ) : Nil.orthogonalToIsom g (nilGamma a t) = nilGamma b t := by
  let Φ := Nil.orthogonalToIsom g
  have hΦ_one : Φ 1 = 1 := by simp [Φ, Nil.orthogonalToIsom_apply]
  refine congrArg (fun f : ℝ → Nil ↦ f t) <| eq_mulInvariantIntegralCurve (nilLie b)
    (1 : Nil) (γ := fun s ↦ Φ (nilGamma a s)) (by rw [nilGamma_zero, hΦ_one]) fun s ↦ ?_
  refine (((Φ.mdifferentiableAt (nilGamma a s)).hasMFDerivAt).comp s
    (isMIntegralCurve_mulInvariantIntegralCurve (nilLie a) (1 : Nil) s)).congr_mfderiv ?_; ext
  have hL : MDifferentiableAt 𝓘(ℝ, R3) 𝓘(ℝ, R3) (fun q : Nil ↦ nilGamma a s * q) 1 :=
    (contMDiff_const.mul (contMDiff_id (n := ∞))).mdifferentiableAt (by simp)
  have hM : MDifferentiableAt 𝓘(ℝ, R3) 𝓘(ℝ, R3) (fun q : Nil ↦ Φ (nilGamma a s) * q) (Φ 1) := by
    rw [hΦ_one]; exact (contMDiff_const.mul (contMDiff_id (n := ∞))).mdifferentiableAt (by simp)
  have h1 := DFunLike.congr_fun (mfderiv_comp 1 (Φ.mdifferentiableAt _) hL) (nilLie a)
  have h2 := DFunLike.congr_fun (mfderiv_comp 1 hM (Φ.mdifferentiableAt 1)) (nilLie a)
  have h12 := congrArg (fun f : Nil → Nil ↦ mfderiv 𝓘(ℝ, R3) 𝓘(ℝ, R3) f 1 (nilLie a))
    (funext fun q ↦ by simp [Φ, Nil.orthogonalToIsom_apply] :
      (Φ ∘ fun q : Nil ↦ nilGamma a s * q) = (fun q : Nil ↦ Φ (nilGamma a s) * q) ∘ Φ)
  change mfderiv 𝓘(ℝ, R3) 𝓘(ℝ, R3) Φ (nilGamma a s) ((1 : ℝ) • nilFrame a (nilGamma a s)) =
    (1 : ℝ) • nilFrame b (Φ (nilGamma a s))
  dsimp only [nilFrame]; rw [one_smul, one_smul, GroupLieAlgebra.mulInvariantVectorField_apply,
    GroupLieAlgebra.mulInvariantVectorField_apply]
  rw [ContinuousLinearMap.comp_apply, mul_one] at h1
  rw [ContinuousLinearMap.comp_apply, hΦ_one] at h2
  exact h1.symm.trans (h12.trans (h2.trans (congrArg _ hb)))

private def diagOrth (a b : ℝ) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨!![a, 0; 0, b], by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ← sq, ha, hb]⟩

private theorem nilGamma_fixed_diag (a b : ℝ) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (v : R3)
    (hfix : (a * v.1, b * v.2.1, (a * b) * v.2.2) = v) (t : ℝ) :
    Nil.orthogonalToIsom (diagOrth a b ha hb) (nilGamma v t) = nilGamma v t := by
  refine orthogonalToIsom_comp_nilGamma (diagOrth a b ha hb) v v ?_ t
  refine (tangentSpaceCastModel 𝓘(ℝ, R3) (1 : Nil)).injective ?_
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change tangentSpaceCastModel 𝓘(ℝ, R3) (Nil.orthogonalToIsom (diagOrth a b ha hb) (1 : Nil))
    (mfderiv 𝓘(ℝ, R3) 𝓘(ℝ, R3) (Nil.orthogonalToIsom (diagOrth a b ha hb)) (1 : Nil) (nilLie v)) =
    v
  rw [Nil.tangentSpaceCastModel_mfderiv_orthogonalToIsom_one]; simpa [diagOrth] using hfix

private theorem nilGamma_e2_x_eq_zero (t : ℝ) : (nilGamma (0, 1, 0) t).x = 0 := by
  have hx := congrArg Nil.x
    (nilGamma_fixed_diag (-1) 1 (by norm_num) (by norm_num) (0, 1, 0) (by norm_num) t)
  simp [Nil.orthogonalToIsom_apply, Nil.x_orthogonalMulAut, diagOrth] at hx; linarith

private theorem nilGamma_e3_xy_eq_zero (s : ℝ) :
    (nilGamma (0, 0, 1) s).x = 0 ∧ (nilGamma (0, 0, 1) s).y = 0 := by
  have hfix := nilGamma_fixed_diag (-1) (-1) (by norm_num) (by norm_num) (0, 0, 1) (by norm_num) s
  have hx := congrArg Nil.x hfix; have hy := congrArg Nil.y hfix
  simp [Nil.orthogonalToIsom_apply, Nil.x_orthogonalMulAut, Nil.y_orthogonalMulAut,
    diagOrth] at hx hy; exact ⟨by linarith, by linarith⟩

private theorem nilGamma_e3_comm (p : Nil) (s : ℝ) :
    p * nilGamma (0, 0, 1) s = nilGamma (0, 0, 1) s * p := by
  obtain ⟨hx, hy⟩ := nilGamma_e3_xy_eq_zero s
  apply Nil.ext <;> simp [Nil.x_mul, Nil.y_mul, Nil.z_mul, hx, hy]; ring

private def nilHyperplaneFun (x : E2) : Nil := nilGamma (0, 1, 0) (x 0) * nilGamma (0, 0, 1) (x 1)

/-- The smooth coordinate hyperplane `{x = 0}` in Thurston's Heisenberg manifold `TauCeti.Nil`. -/
def nilHyperplaneMap : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2);
      𝓘(ℝ, ℝ × ℝ × ℝ), TauCeti.Nil⟯ :=
  ⟨nilHyperplaneFun, ((contMDiff_nilGamma (0, 1, 0)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contMDiff).mul
    ((contMDiff_nilGamma (0, 0, 1)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contMDiff)⟩

/-- The image of `nilHyperplaneMap` lies in `{p : Nil | p.x = 0}`. -/
theorem nilHyperplaneMap_x (x : EuclideanSpace ℝ (Fin 2)) : (nilHyperplaneMap x).x = 0 := by
  change (nilGamma (0, 1, 0) (x 0) * nilGamma (0, 0, 1) (x 1)).x = 0
  rw [Nil.x_mul, nilGamma_e2_x_eq_zero (x 0), (nilGamma_e3_xy_eq_zero (x 1)).1, add_zero]

private theorem tangentSpaceCastModel_mfderiv_comp_one {E₁ E₂ H₁ H₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₁] [TopologicalSpace H₂]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    {f : M₁ → M₂} {c : ℝ → M₁} (hf : MDifferentiableAt I₁ I₂ f (c 0))
    {v : TangentSpace I₁ (c 0)} (hc : HasMFDerivAt 𝓘(ℝ) I₁ c 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v)) :
    tangentSpaceCastModel I₂ (f (c 0)) (mfderiv 𝓘(ℝ) I₂ (f ∘ c) 0 (1 : ℝ)) =
      tangentSpaceCastModel I₂ (f (c 0)) (mfderiv I₁ I₂ f (c 0) v) := by
  rw [(hf.hasMFDerivAt.comp 0 hc).mfderiv]
  change tangentSpaceCastModel I₂ (f (c 0)) (mfderiv I₁ I₂ f (c 0) (((1 : ℝ →L[ℝ] ℝ) 1) • v)) = _
  rw [show ((1 : ℝ →L[ℝ] ℝ) (1 : ℝ) : ℝ) = 1 from rfl, one_smul]

private theorem mfderiv_nilHyperplaneMap (x : E2) (v : TangentSpace 𝓘(ℝ, E2) x) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, R3) nilHyperplaneMap x v = nilFrame (0,
      (tangentSpaceCastModel 𝓘(ℝ, E2) x v) 0, (tangentSpaceCastModel 𝓘(ℝ, E2) x v) 1)
      (nilHyperplaneMap x) := by
  let cast2 := tangentSpaceCastModel 𝓘(ℝ, E2) x
  have hstep (k : Fin 2) (a : R3) (hshift : ∀ t : ℝ, nilHyperplaneMap
      (x + t • EuclideanSpace.single k (1 : ℝ)) = nilHyperplaneMap x * nilGamma a t) :
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, R3) nilHyperplaneMap x
          (cast2.symm (EuclideanSpace.single k (1 : ℝ))) = nilFrame a (nilHyperplaneMap x) := by
    let e : E2 := EuclideanSpace.single k (1 : ℝ); let c : ℝ → E2 := fun t ↦ x + t • e
    have hc : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, E2) c 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((tangentSpaceCastModel 𝓘(ℝ, E2) (c 0)).symm e)) :=
      (by simpa [c] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x :
        HasDerivAt c e 0).hasFDerivAt.hasMFDerivAt
    have hL1 := (tangentSpaceCastModel_mfderiv_comp_one
      (nilHyperplaneMap.contMDiff.mdifferentiableAt (by simp)) hc).trans
      (congrArg (fun y : E2 ↦ tangentSpaceCastModel 𝓘(ℝ, R3) (nilHyperplaneMap y)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, R3) nilHyperplaneMap y
          ((tangentSpaceCastModel 𝓘(ℝ, E2) y).symm e))) (by simp [c] : c 0 = x))
    have hR1 : tangentSpaceCastModel 𝓘(ℝ, R3) (nilHyperplaneMap x * nilGamma a 0)
          (mfderiv 𝓘(ℝ) 𝓘(ℝ, R3) (fun t ↦ nilHyperplaneMap x * nilGamma a t) 0 1) =
        tangentSpaceCastModel 𝓘(ℝ, R3) (nilHyperplaneMap x) (nilFrame a (nilHyperplaneMap x)) := by
      have hc' : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, R3) (nilGamma a) 0
          ((1 : ℝ →L[ℝ] ℝ).smulRight (nilFrame a (nilGamma a 0))) :=
        isMIntegralCurve_mulInvariantIntegralCurve (nilLie a) (1 : Nil) 0
      have h := tangentSpaceCastModel_mfderiv_comp_one (f := fun q' : Nil ↦ nilHyperplaneMap x * q')
        ((contMDiff_const.mul (contMDiff_id (n := ∞))).mdifferentiableAt (by simp)) hc'
      dsimp only [nilFrame] at h; rw [mfderiv_mul_left_mulInvariantVectorField] at h
      exact h.trans (congrArg (fun g ↦ tangentSpaceCastModel 𝓘(ℝ, R3) g (nilFrame a g))
        (by rw [nilGamma_zero, mul_one]))
    exact (tangentSpaceCastModel 𝓘(ℝ, R3) (nilHyperplaneMap x)).injective
      (hL1.symm.trans ((congrArg (fun f : ℝ → Nil ↦ tangentSpaceCastModel 𝓘(ℝ, R3) (f 0)
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, R3) f 0 1)) (funext hshift)).trans hR1))
  have he0 := hstep 0 (0, 1, 0) fun t ↦ by
    change nilHyperplaneFun (x + t • (EuclideanSpace.single 0 1 : E2)) =
      nilHyperplaneFun x * nilGamma (0, 1, 0) t
    simp only [nilHyperplaneFun, (by simp : (x + t • (EuclideanSpace.single 0 1 : E2)) 0 = x 0 + t),
      (by simp : (x + t • (EuclideanSpace.single 0 1 : E2)) 1 = x 1), nilGamma_add, mul_assoc]
    rw [← nilGamma_e3_comm (nilGamma (0, 1, 0) t) (x 1)]
  have he1 := hstep 1 (0, 0, 1) fun s ↦ by
    change nilHyperplaneFun (x + s • (EuclideanSpace.single 1 1 : E2)) =
      nilHyperplaneFun x * nilGamma (0, 0, 1) s
    simp only [nilHyperplaneFun, (by simp : (x + s • (EuclideanSpace.single 1 1 : E2)) 0 = x 0),
      (by simp : (x + s • (EuclideanSpace.single 1 1 : E2)) 1 = x 1 + s), nilGamma_add, mul_assoc]
  conv_lhs => rw [show v = (cast2 v) 0 • cast2.symm (EuclideanSpace.single 0 1) +
      (cast2 v) 1 • cast2.symm (EuclideanSpace.single 1 1) from
    cast2.injective (by ext i; fin_cases i <;> simp)]
  rw [map_add, map_smul, map_smul, he0, he1]
  apply (tangentSpaceCastModel 𝓘(ℝ, R3) (nilHyperplaneMap x)).injective
  simp only [map_add, map_smul, nilFrame_eq, Nil.tangentSpaceCastModel_mulInvariantVectorField,
    Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

private theorem tangentSpaceCastModel_mfderiv_nilHyperplaneMap (x : E2)
    (v : TangentSpace 𝓘(ℝ, E2) x) : tangentSpaceCastModel 𝓘(ℝ, R3) (nilHyperplaneMap x)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, R3) nilHyperplaneMap x v) =
      (0, (tangentSpaceCastModel 𝓘(ℝ, E2) x v) 0, (tangentSpaceCastModel 𝓘(ℝ, E2) x v) 1) := by
  rw [mfderiv_nilHyperplaneMap, nilFrame_eq, Nil.tangentSpaceCastModel_mulInvariantVectorField,
    nilHyperplaneMap_x]; exact Prod.ext rfl (Prod.ext rfl (by ring))

private theorem nilFrame_leviCivita_at_x0 (a b : R3) {p : Nil} (hx : p.x = 0) :
    tangentSpaceCastModel 𝓘(ℝ, R3) p
      (leviCivitaConnection 𝓘(ℝ, R3) Nil (nilFrame b) p (nilFrame a p)) =
    ((a.2.1 * b.2.2 + b.2.1 * a.2.2) / 2, -(a.1 * b.2.2 + b.1 * a.2.2) / 2,
      (a.1 * b.2.1 - a.2.1 * b.1) / 2) := by
  rw [nilFrame_eq, nilFrame_eq, Nil.leviCivitaConnection_mulInvariantVectorField,
    Nil.tangentSpaceCastModel_mulInvariantVectorField, hx]
  exact Prod.ext rfl (Prod.ext rfl (by ring))

private theorem nilFPK_xi_coord (p : Nil) :
    (tangentSpaceCastModel 𝓘(ℝ, R3) p (nilFPK.ξ 0 p)).1 = 0 ∧
      (tangentSpaceCastModel 𝓘(ℝ, R3) p (nilFPK.ξ 0 p)).2.1 = 0 := by
  rw [← Nil.ricciTensor_eq_half_inner_iff]; intro v
  obtain ⟨b, hb2, hφ0, hφ1, hφ2⟩ :=
    nilSasakianStructure.exists_phiOrthonormalBasis (by simp [finrank_prod]) p
  have hφ0' : nilFPK.φ p (b 0) = b 1 := by simpa [nilFPK_def] using hφ0
  have hφ1' : nilFPK.φ p (b 1) = -b 0 := by simpa [nilFPK_def] using hφ1
  have hφ2' : nilFPK.φ p (b 2) = 0 := by simpa [nilFPK_def] using hφ2
  have hb2' : b 2 = nilFPK.ξ 0 p := by simpa [nilFPK_def] using hb2
  have hcurv (i : Fin 3) : inner ℝ (b i)
      ((leviCivitaConnection 𝓘(ℝ, R3) Nil).curvatureTensor p (b i) (nilFPK.ξ 0 p) v) =
      -(1 / 4 : ℝ) * (inner ℝ (b 2) v * inner ℝ (b i) (nilFPK.φ p (nilFPK.φ p (b i))) +
        inner ℝ (nilFPK.φ p (b i)) (nilFPK.φ p v) * inner ℝ (b 2) (b i)) := by
    rw [real_inner_comm (b i), nil_isGeneralizedFPKSpaceForm.curvatureTensor_ξ_right p 0 (b i) v]
    simp only [Fin.sum_univ_one, inner_neg_right, inner_add_right, real_inner_smul_right,
      ← nilFPK.inner_ξ_left p 0 v, ← hb2', real_inner_comm (nilFPK.φ p (nilFPK.φ p (b i))) (b i)]
    ring
  have hi0 : inner ℝ (b 0) (nilFPK.φ p (nilFPK.φ p (b 0))) = -1 := by
    rw [hφ0', hφ1', inner_neg_right, real_inner_self_eq_norm_sq, b.norm_eq_one]; norm_num
  have hi1 : inner ℝ (b 1) (nilFPK.φ p (nilFPK.φ p (b 1))) = -1 := by
    rw [hφ1', map_neg, hφ0', inner_neg_right, real_inner_self_eq_norm_sq, b.norm_eq_one]; norm_num
  have hi2 : inner ℝ (b 2) (nilFPK.φ p (nilFPK.φ p (b 2))) = 0 := by
    rw [hφ2', map_zero, inner_zero_right]
  rw [(leviCivitaConnection 𝓘(ℝ, R3) Nil).ricciTensor_eq_sum_inner p b (nilFPK.ξ 0 p) v,
    Fin.sum_univ_three, hcurv 0, hcurv 1, hcurv 2, hi0, hi1, hi2, hφ2', inner_zero_left,
    b.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0),
    b.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1), ← hb2']; ring

/-- `nilHyperplaneMap` is a smooth tangential hypersurface in `(TauCeti.Nil, nilFPK)`. -/
theorem nilHyperplane_isTangentialHypersurface :
    IsTangentialHypersurface 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) nilFPK nilHyperplaneMap := by
  refine ⟨?_, by simp [finrank_prod], ?_⟩
  · rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
    refine ⟨nilHyperplaneMap.contMDiff, fun x v w ↦ ?_⟩
    rw [Nil.inner_def, tangentSpaceCastModel_mfderiv_nilHyperplaneMap,
      tangentSpaceCastModel_mfderiv_nilHyperplaneMap, nilHyperplaneMap_x,
      show inner ℝ v w = inner ℝ (tangentSpaceCastModel 𝓘(ℝ, E2) x v)
        (tangentSpaceCastModel 𝓘(ℝ, E2) x w) from rfl,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]
  · intro i x; fin_cases i
    obtain ⟨h1, _⟩ := nilFPK_xi_coord (nilHyperplaneMap x)
    set ξv := tangentSpaceCastModel 𝓘(ℝ, R3) (nilHyperplaneMap x) (nilFPK.ξ 0 (nilHyperplaneMap x))
    refine ⟨(tangentSpaceCastModel 𝓘(ℝ, E2) x).symm (WithLp.toLp 2 ![ξv.2.1, ξv.2.2]), ?_⟩
    apply (tangentSpaceCastModel 𝓘(ℝ, R3) (nilHyperplaneMap x)).injective
    change tangentSpaceCastModel 𝓘(ℝ, R3) (nilHyperplaneMap x)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, R3) nilHyperplaneMap x _) = _
    rw [tangentSpaceCastModel_mfderiv_nilHyperplaneMap, ContinuousLinearEquiv.apply_symm_apply]
    exact Prod.ext h1.symm (Prod.ext rfl rfl)

private theorem nilHyperplane_normal_mem_orthogonal (x : E2) :
    nilFrame (1, 0, 0) (nilHyperplaneMap x) ∈
      (LinearMap.range (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, R3) nilHyperplaneMap x).toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal]; rintro _ ⟨w, rfl⟩
  change inner ℝ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, R3) nilHyperplaneMap x w)
    (nilFrame (1, 0, 0) (nilHyperplaneMap x)) = 0
  rw [Nil.inner_def, tangentSpaceCastModel_mfderiv_nilHyperplaneMap, nilHyperplaneMap_x,
    nilFrame_eq, Nil.tangentSpaceCastModel_mulInvariantVectorField]; ring

private theorem nilHyperplane_secondFundamentalForm_eq (x : E2) (u v : TangentSpace 𝓘(ℝ, E2) x) :
    manifoldSecondFundamentalForm 𝓘(ℝ, E2) 𝓘(ℝ, R3) nilHyperplaneMap x u v =
      (((tangentSpaceCastModel 𝓘(ℝ, E2) x u) 0 * (tangentSpaceCastModel 𝓘(ℝ, E2) x v) 1 +
          (tangentSpaceCastModel 𝓘(ℝ, E2) x v) 0 * (tangentSpaceCastModel 𝓘(ℝ, E2) x u) 1) / 2) •
        nilFrame (1, 0, 0) (nilHyperplaneMap x) := by
  let v₀ : E2 := tangentSpaceCastModel 𝓘(ℝ, E2) x v
  let V : Π q : E2, TangentSpace 𝓘(ℝ, E2) q := fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, E2) q).symm v₀
  have hnablaV : leviCivitaConnection 𝓘(ℝ, E2) E2 V x u = 0 := by
    apply (tangentSpaceCastModel 𝓘(ℝ, E2) x).injective
    have hu := leviCivitaConnection_eq_fderiv_model_space (F := E2) (V := V) (x := x)
      (differentiableAt_const (c := v₀)) (tangentSpaceCastModel 𝓘(ℝ, E2) x u)
    rw [show fderiv ℝ V x = fderiv ℝ (fun _ : E2 ↦ v₀) x from rfl, fderiv_const_apply] at hu
    simpa using hu
  have hgauss := pullback_leviCivitaConnection_mfderiv_eq_add_manifoldSecondFundamentalForm
    (nilHyperplane_isTangentialHypersurface.1.of_le (by simp))
    (((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := V)).2
      contDiff_const).contMDiffAt.mdifferentiableAt (by simp)) u
  rw [show V x = v from ContinuousLinearEquiv.symm_apply_apply _ _, hnablaV, map_zero, zero_add]
    at hgauss
  let a : R3 := (0, v₀ 0, v₀ 1)
  rw [pullbackCovDeriv_def, show (fun q : E2 ↦ mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, R3) nilHyperplaneMap q (V q)) =
      fun q : E2 ↦ nilFrame a (nilHyperplaneMap q) from
      funext fun q ↦ by rw [mfderiv_nilHyperplaneMap]; rfl,
    CovariantDerivative.pullback_comp_apply (leviCivitaConnection 𝓘(ℝ, R3) Nil)
      nilHyperplaneMap (nilHyperplaneMap.contMDiff.mdifferentiableAt (by simp))
      ((contMDiff_nilFrame a).contMDiffAt.mdifferentiableAt (by simp)) u,
    mfderiv_nilHyperplaneMap] at hgauss
  apply (tangentSpaceCastModel 𝓘(ℝ, R3) (nilHyperplaneMap x)).injective
  rw [← hgauss, nilFrame_leviCivita_at_x0 _ _ (nilHyperplaneMap_x x), map_smul, nilFrame_eq,
    Nil.tangentSpaceCastModel_mulInvariantVectorField, nilHyperplaneMap_x]
  exact Prod.ext (by simp [a, v₀]) (Prod.ext (by simp [a]) (by simp [a]))

/-- The second fundamental form of `nilHyperplaneMap` does not vanish at `0`. -/
theorem nilHyperplane_secondFundamentalForm_ne_zero :
    manifoldSecondFundamentalForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ × ℝ × ℝ)
      nilHyperplaneMap (0 : EuclideanSpace ℝ (Fin 2))
      ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (0 : EuclideanSpace ℝ (Fin 2))).symm (EuclideanSpace.single 0 1))
      ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (0 : EuclideanSpace ℝ (Fin 2))).symm (EuclideanSpace.single 1 1)) ≠ 0 := by
  intro h0
  have h := congrArg (fun w ↦ (tangentSpaceCastModel 𝓘(ℝ, R3) (nilHyperplaneMap (0 : E2)) w).1) h0
  rw [nilHyperplane_secondFundamentalForm_eq] at h
  simp [nilFrame_eq, Nil.tangentSpaceCastModel_mulInvariantVectorField] at h

/-- The hyperplane `nilHyperplaneMap` in `TauCeti.Nil` has parallel second fundamental form. -/
theorem nilHyperplane_isParallelHypersurface :
    IsParallelHypersurface 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ × ℝ × ℝ) nilHyperplaneMap := by
  intro X Y Z _hX hY hZ x
  let e1 : Π p : Nil, TangentSpace 𝓘(ℝ, R3) p := nilFrame (1, 0, 0)
  have he1 := contMDiff_nilFrame (1, 0, 0)
  let cW (W : Π q : E2, TangentSpace 𝓘(ℝ, E2) q) (q : E2) : E2 :=
    tangentSpaceCastModel 𝓘(ℝ, E2) q (W q)
  have hcd {W : Π q : E2, TangentSpace 𝓘(ℝ, E2) q}
      (hW : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent ∞ (T% W)) : ContDiff ℝ ∞ (cW W) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := W)).1 hW
  have hder {W : Π q : E2, TangentSpace 𝓘(ℝ, E2) q}
      (hW : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent ∞ (T% W)) (k : Fin 2) :
      HasFDerivAt (fun q ↦ cW W q k)
        ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ (cW W) x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp x
      ((hcd hW).differentiable (by simp) x).hasFDerivAt
  let f : E2 → ℝ := fun q ↦ (1 / 2 : ℝ) • (cW Y q 0 * cW Z q 1 + cW Z q 0 * cW Y q 1)
  have hf_der : HasFDerivAt f ((1 / 2 : ℝ) •
      ((cW Y x 0 • ((EuclideanSpace.proj (𝕜 := ℝ) 1).comp (fderiv ℝ (cW Z) x)) +
        cW Z x 1 • ((EuclideanSpace.proj (𝕜 := ℝ) 0).comp (fderiv ℝ (cW Y) x))) +
       (cW Z x 0 • ((EuclideanSpace.proj (𝕜 := ℝ) 1).comp (fderiv ℝ (cW Y) x)) +
        cW Y x 1 • ((EuclideanSpace.proj (𝕜 := ℝ) 0).comp (fderiv ℝ (cW Z) x))))) x :=
    (((hder hY 0).mul (hder hZ 1)).add ((hder hZ 0).mul (hder hY 1))).const_smul (1 / 2 : ℝ)
  let cov := (leviCivitaConnection 𝓘(ℝ, R3) Nil).pullback 𝓘(ℝ, E2) nilHyperplaneMap
  let e1_pb : Π q : E2, (nilHyperplaneMap *ᵖ (TangentSpace 𝓘(ℝ, R3))) q :=
    fun q ↦ e1 (nilHyperplaneMap q)
  have he1_pb : MDifferentiableAt 𝓘(ℝ, E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, R3))
      (fun q : E2 ↦ TotalSpace.mk' R3
        (E := (nilHyperplaneMap : E2 → Nil) *ᵖ (TangentSpace 𝓘(ℝ, R3))) q (e1_pb q)) x :=
    ((Bundle.Pullback.contMDiffAt_iff (I' := 𝓘(ℝ, E2)) (I := 𝓘(ℝ, R3)) (IX := 𝓘(ℝ, E2))
        (F := R3) nilHyperplaneMap (nilHyperplaneMap.contMDiff.contMDiffAt (x := x))).2
      ⟨contMDiffAt_id, he1.contMDiffAt.comp x nilHyperplaneMap.contMDiff.contMDiffAt⟩
      ).mdifferentiableAt (by simp)
  have hpb_e1 : cov e1_pb x (X x) ∈
      LinearMap.range (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, R3) nilHyperplaneMap x).toLinearMap := by
    let u := cW X x
    refine ⟨(tangentSpaceCastModel 𝓘(ℝ, E2) x).symm (WithLp.toLp 2 ![-u 1 / 2, -u 0 / 2]), ?_⟩
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, R3) nilHyperplaneMap x _ = cov e1_pb x (X x)
    apply (tangentSpaceCastModel 𝓘(ℝ, R3) (nilHyperplaneMap x)).injective
    rw [tangentSpaceCastModel_mfderiv_nilHyperplaneMap, ContinuousLinearEquiv.apply_symm_apply,
      show cov e1_pb x (X x) = _ from CovariantDerivative.pullback_comp_apply
        (leviCivitaConnection 𝓘(ℝ, R3) Nil) nilHyperplaneMap
        (nilHyperplaneMap.contMDiff.mdifferentiableAt (by simp))
        (he1.contMDiffAt.mdifferentiableAt (by simp)) (X x), mfderiv_nilHyperplaneMap]
    dsimp only [e1]; rw [nilFrame_leviCivita_at_x0 _ _ (nilHyperplaneMap_x x)]
    exact Prod.ext (by simp) (Prod.ext (by simp [u, cW]) (by simp [u, cW]))
  have hnorm_deriv : normalCovDeriv 𝓘(ℝ, E2) 𝓘(ℝ, R3) nilHyperplaneMap
      (fun q ↦ manifoldSecondFundamentalForm 𝓘(ℝ, E2) 𝓘(ℝ, R3) nilHyperplaneMap q (Y q) (Z q))
      x (X x) = mvfderiv 𝓘(ℝ, E2) f x (X x) • e1 (nilHyperplaneMap x) := by
    let v_cov : TangentSpace 𝓘(ℝ, R3) (nilHyperplaneMap x) := cov e1_pb x (X x)
    let v_cov' : TangentSpace 𝓘(ℝ, R3) (nilHyperplaneMap x) := cov (f • e1_pb) x (X x)
    have hcov_eq' : v_cov' =
        f x • v_cov + mvfderiv 𝓘(ℝ, E2) f x (X x) • e1 (nilHyperplaneMap x) :=
      DFunLike.congr_fun (cov.isCovariantDerivativeOnUniv.leibniz (σ := e1_pb) (g := f) he1_pb
        hf_der.differentiableAt.mdifferentiableAt) (X x)
    rw [normalCovDeriv_def, pullbackCovDeriv_def, show (fun q ↦ manifoldSecondFundamentalForm
        𝓘(ℝ, E2) 𝓘(ℝ, R3) nilHyperplaneMap q (Y q) (Z q)) = f • e1_pb from funext fun q ↦ by
      rw [nilHyperplane_secondFundamentalForm_eq q (Y q) (Z q)]
      simp only [f, smul_eq_mul, cW]; congr 1; ring]
    exact Submodule.eq_starProjection_of_mem_orthogonal'
      (Submodule.smul_mem _ _ (nilHyperplane_normal_mem_orthogonal x))
      (Submodule.le_orthogonal_orthogonal _ (Submodule.smul_mem _ (f x) hpb_e1))
      (hcov_eq'.trans (add_comm _ _))
  have hnabla {W : Π q : E2, TangentSpace 𝓘(ℝ, E2) q}
      (hW : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent ∞ (T% W)) :
      tangentSpaceCastModel 𝓘(ℝ, E2) x (leviCivitaConnection 𝓘(ℝ, E2) E2 W x (X x)) =
        fderiv ℝ (cW W) x (cW X x) :=
    leviCivitaConnection_eq_fderiv_model_space (F := E2) (V := W)
      ((hcd hW).differentiable (by simp) x) (cW X x)
  rw [covDerivSecondFundamentalForm_def, hnorm_deriv,
    nilHyperplane_secondFundamentalForm_eq x (leviCivitaConnection 𝓘(ℝ, E2) E2 Y x (X x)) (Z x),
    nilHyperplane_secondFundamentalForm_eq x (Y x) (leviCivitaConnection 𝓘(ℝ, E2) E2 Z x (X x)),
    hnabla hY, hnabla hZ,
    (by rw [mvfderiv_eq_fderiv_apply]; rfl : mvfderiv 𝓘(ℝ, E2) f x (X x) = fderiv ℝ f x (cW X x)),
    hf_der.fderiv]
  dsimp only [e1]; rw [← sub_smul, ← sub_smul]; refine smul_eq_zero_of_left ?_ _
  have hproj (k : Fin 2) (u : E2) : EuclideanSpace.proj (𝕜 := ℝ) k u = u k := rfl
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, hproj, smul_eq_mul, cW]; ring

/-- **Theorem 4.1 (`n = 1` counterexample)**: For `n = 1` (`2n + s = 3`), `F₂ ≠ 0` alone does not
rule out parallel tangential hypersurfaces (`nilHyperplaneMap` in `TauCeti.Nil` has `F₂ = -1/4`). -/
theorem nilHyperplane_isParallelHypersurface_counterexample :
    IsGeneralizedFPKSpaceForm nilFPK (fun _ ↦ 0) (fun _ ↦ -(1 / 4 : ℝ)) (fun _ _ _ ↦ 1 / 4) ∧
      (∃ _p : TauCeti.Nil, -(1 / 4 : ℝ) ≠ 0) ∧
      IsTangentialHypersurface 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) nilFPK nilHyperplaneMap ∧
      IsParallelHypersurface 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ × ℝ × ℝ) nilHyperplaneMap ∧
      ∃ (x : EuclideanSpace ℝ (Fin 2)) (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x),
        manifoldSecondFundamentalForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ × ℝ × ℝ)
          nilHyperplaneMap x u v ≠ 0 :=
  ⟨nil_isGeneralizedFPKSpaceForm, ⟨TauCeti.Nil.mk 0 0 0, by norm_num⟩,
    nilHyperplane_isTangentialHypersurface, nilHyperplane_isParallelHypersurface,
    ⟨0, _, _, nilHyperplane_secondFundamentalForm_ne_zero⟩⟩

end NilCounterexample

/-! ### Section 4.3: Repaired Theorem 4.1 (`1 < n`) and Remark 4.2 -/

section RepairedAndRefuted

private theorem exists_unit_normal_and_W {E_M H_M M E_N H_N N : Type*}
    [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M] [TopologicalSpace H_M]
    {I_M : ModelWithCorners ℝ E_M H_M} [TopologicalSpace M] [ChartedSpace H_M M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
    [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N] [TopologicalSpace H_N]
    {I_N : ModelWithCorners ℝ E_N H_N} [TopologicalSpace N] [ChartedSpace H_N N]
    [IsManifold I_N ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
    {s : ℕ} {S : MetricFPKStructure I_N N s} {φ : M → N} (hTan : IsTangentialHypersurface I_M S φ)
    (x : M) : ∃ (ν : TangentSpace I_N (φ x)) (w : TangentSpace I_M x),
      ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ ∧ ‖ν‖ = 1 ∧
      (∀ y ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ, y = inner ℝ y ν • ν) ∧
      (∀ z : TangentSpace I_N (φ x),
        inner ℝ z ν = 0 → z ∈ LinearMap.range (mfderiv I_M I_N φ x).toLinearMap) ∧
      mfderiv I_M I_N φ x w = -S.φ (φ x) ν ∧ S.φ (φ x) (mfderiv I_M I_N φ x w) = ν := by
  rcases hTan with ⟨hφ, hcodim, hξ⟩
  obtain ⟨ν, hν_mem, hν_norm, hν_span⟩ := exists_smul_eq_of_finrank_orthogonal_eq_one
    ((finrank_orthogonal_range_mfderiv_eq_one_iff hφ x).2 hcodim)
  have hν_span' y (hy : y ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ) :
      y = inner ℝ y ν • ν := by rw [real_inner_comm, ← hν_span y hy]
  have hη_ν (i : Fin s) : S.η i (φ x) ν = 0 := by
    rw [← S.inner_ξ_left]; exact Submodule.inner_right_of_mem_orthogonal (hξ i x) hν_mem
  have hmem (z : TangentSpace I_N (φ x)) (hz : inner ℝ z ν = 0) :
      z ∈ LinearMap.range (mfderiv I_M I_N φ x).toLinearMap := by
    rw [real_inner_comm] at hz
    rw [← Submodule.orthogonal_orthogonal (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap),
      Submodule.mem_orthogonal]; intro y hy; rw [hν_span' y hy, real_inner_smul_left, hz, mul_zero]
  obtain ⟨w, hw⟩ := hmem (-S.φ (φ x) ν) (by rw [inner_neg_left, S.inner_φ_self, neg_zero])
  have hw' : mfderiv I_M I_N φ x w = -S.φ (φ x) ν := hw
  refine ⟨ν, w, hν_mem, hν_norm, hν_span', hmem, hw', ?_⟩
  rw [hw', map_neg, S.φ_apply_φ]; simp [hη_ν]

private theorem curvatureTensor_normal_inner {E_N H_N N : Type*}
    [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N] [TopologicalSpace H_N]
    {I_N : ModelWithCorners ℝ E_N H_N} [TopologicalSpace N] [ChartedSpace H_N N] [T2Space N]
    [IsManifold I_N ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
    [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]
    {s : ℕ} {S : MetricFPKStructure I_N N s} {F₁ F₂ : N → ℝ} {F : Fin s → Fin s → N → ℝ}
    (hSpace : IsGeneralizedFPKSpaceForm S F₁ F₂ F) {y : N} {U V W ν : TangentSpace I_N y}
    (hξν : ∀ i : Fin s, inner ℝ (S.ξ i y) ν = 0)
    (hUν : inner ℝ U ν = 0) (hVν : inner ℝ V ν = 0) (hφW : S.φ y W = ν) (hν : ‖ν‖ = 1) :
    inner ℝ ((leviCivitaConnection I_N N).curvatureTensor y U V W) ν =
      F₂ y * (2 * inner ℝ U (S.φ y V)) := by
  have horth_φ2 (Z : TangentSpace I_N y) (hZν : inner ℝ Z ν = 0) :
      inner ℝ (S.φ y (S.φ y Z)) ν = 0 := by
    rw [S.φ_apply_φ, inner_add_left, inner_neg_left, hZν, neg_zero, zero_add, sum_inner]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [real_inner_smul_left, hξν i, mul_zero]
  have horth_Wφ (Z : TangentSpace I_N y) (hZν : inner ℝ Z ν = 0) :
      inner ℝ W (S.φ y Z) = 0 := by rw [S.inner_φ_right, hφW, real_inner_comm, hZν, neg_zero]
  rw [hSpace.curvatureTensor_eq y U V W]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, sum_inner, horth_φ2 V hVν,
    horth_φ2 U hUν, horth_Wφ V hVν, horth_Wφ U hUν, hφW, real_inner_self_eq_norm_sq, hν, hξν,
    mul_zero, sub_zero, zero_add, add_zero, one_pow, mul_one, Finset.sum_const_zero]; ring

section GeneralAmbient
variable {E_M H_M M E_N H_N N : Type*}
  [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M] [TopologicalSpace H_M]
  (I_M : ModelWithCorners ℝ E_M H_M) [TopologicalSpace M] [ChartedSpace H_M M]
  [I_M.Boundaryless] [T2Space M] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N] [TopologicalSpace H_N]
  {I_N : ModelWithCorners ℝ E_N H_N} [TopologicalSpace N] [ChartedSpace H_N N] [T2Space N]
  [IsManifold I_N ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

/-- **Theorem 4.1 (repaired for `1 < n`, i.e., `s + 3 ≤ finrank E_N`)**
(`main.tex:367-419`): on a generalized `f.pk`-space form of
dimension `2n + s` with `1 < n`, no tangential hypersurface with `F₂ ≠ 0` at some point is
parallel. -/
theorem thm_4_1_repaired {s : ℕ} {S : MetricFPKStructure I_N N s} {F₁ F₂ : N → ℝ}
    {F : Fin s → Fin s → N → ℝ} (hSpace : IsGeneralizedFPKSpaceForm S F₁ F₂ F)
    {φ : C^∞⟮I_M, M; I_N, N⟯} (hTan : IsTangentialHypersurface I_M S φ)
    (hn : s + 3 ≤ Module.finrank ℝ E_N) (hF₂ : ∃ x : M, F₂ (φ x) ≠ 0) :
    ¬ IsParallelHypersurface I_M I_N φ := by
  classical
  intro hPar; obtain ⟨x, hF₂x⟩ := hF₂
  obtain ⟨ν, w, hν_mem, hν_norm, hν_span, hmem_range_of_inner, _, hφW⟩ :=
    exists_unit_normal_and_W hTan x
  rcases hTan with ⟨hφ, _, hξ⟩
  have hinner_φ_tan (u v : TangentSpace I_M x) :
      inner ℝ (mfderiv I_M I_N φ x u) (S.φ (φ x) (mfderiv I_M I_N φ x v)) = 0 := by
    obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I_M E_M ∞ u
    obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq I_M E_M ∞ v
    obtain ⟨Z, hZ, hZw⟩ := FiberBundle.exists_contMDiff_section_eq I_M E_M ∞ w
    have hcod := inner_curvatureTensor_eq_inner_codazzi hφ isOpen_univ (Set.mem_univ x)
      hX.contMDiffOn hY.contMDiffOn hZ.contMDiffOn hν_mem
    rw [hXu, hYv, hZw, hPar hX hY hZ x, hPar hY hX hZ x, sub_self, inner_zero_left] at hcod
    have hmemν (z : TangentSpace I_M x) : inner ℝ (mfderiv I_M I_N φ x z) ν = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (LinearMap.mem_range_self (mfderiv I_M I_N φ x).toLinearMap z) hν_mem
    rw [curvatureTensor_normal_inner hSpace (fun i ↦ Submodule.inner_right_of_mem_orthogonal
      (hξ i x) hν_mem) (hmemν u) (hmemν v) hφW hν_norm] at hcod
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hcod).resolve_left hF₂x)).resolve_left two_ne_zero
  let spanSet : Finset (TangentSpace I_N (φ x)) := {ν, S.φ (φ x) ν}
  have hrange_le : LinearMap.range (S.φ (φ x)) ≤ Submodule.span ℝ (spanSet : Set _) := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨v, hv⟩ := hmem_range_of_inner (z - inner ℝ z ν • ν) (by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm]; ring)
    have hφv : S.φ (φ x) (mfderiv I_M I_N φ x v) ∈ Submodule.span ℝ (spanSet : Set _) := by
      rw [hν_span (S.φ (φ x) (mfderiv I_M I_N φ x v))
        ((Submodule.mem_orthogonal _ _).mpr (by rintro _ ⟨u, rfl⟩; exact hinner_φ_tan u v))]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [spanSet]))
    have hv' : mfderiv I_M I_N φ x v = z - inner ℝ z ν • ν := hv
    rw [show z = mfderiv I_M I_N φ x v + inner ℝ z ν • ν by rw [hv']; abel, map_add, map_smul]
    exact Submodule.add_mem _ hφv
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [spanSet])))
  have hfin_range : finrank ℝ (LinearMap.range (S.φ (φ x))) ≤ 2 :=
    (Submodule.finrank_mono hrange_le).trans
      ((finrank_span_finset_le_card spanSet).trans Finset.card_le_two)
  have hξ_eq : (fun i ↦ S.ξ i (φ x)) = (S.toPointwise (φ x)).ξ := funext fun i ↦ S.ξ_def i (φ x)
  have hker_eq : LinearMap.ker (S.φ (φ x)) = Submodule.span ℝ (Set.range (S.ξ · (φ x))) := by
    rw [S.φ_def, hξ_eq]; exact (S.toPointwise (φ x)).ker_φ_eq_span_ξ
  have hrank_null := LinearMap.finrank_range_add_finrank_ker (S.φ (φ x))
  rw [hker_eq, finrank_span_eq_card (hξ_eq ▸ (S.toPointwise (φ x)).linearIndependent_ξ),
    Fintype.card_fin, finrank_tangentSpace] at hrank_null; omega

/-- Specialization of `thm_4_1_repaired` phrased via `2 * 1 + s < finrank E_N` (`n > 1`). -/
theorem thm_4_1_repaired_n_gt_one {s : ℕ} {S : MetricFPKStructure I_N N s} {F₁ F₂ : N → ℝ}
    {F : Fin s → Fin s → N → ℝ} (hSpace : IsGeneralizedFPKSpaceForm S F₁ F₂ F)
    {φ : C^∞⟮I_M, M; I_N, N⟯} (hTan : IsTangentialHypersurface I_M S φ)
    (hn : 2 * 1 + s < Module.finrank ℝ E_N) (hF₂ : ∃ x : M, F₂ (φ x) ≠ 0) :
    ¬ IsParallelHypersurface I_M I_N φ := thm_4_1_repaired I_M hSpace hTan (by omega) hF₂

/-- **Remark 4.2 (`S`-space form case)** (`main.tex:421-424`): no tangential hypersurface of an
`S`-space form of dimension `2n + s` with `1 < n` and `c ≠ s` at some image point is parallel. -/
theorem remark_4_2_sSpaceForm {s : ℕ} {S : MetricFPKStructure I_N N s} {c : N → ℝ}
    (hS : IsSSpaceForm S c) {φ : C^∞⟮I_M, M; I_N, N⟯} (hTan : IsTangentialHypersurface I_M S φ)
    (hn : s + 3 ≤ Module.finrank ℝ E_N) (hc : ∃ x : M, c (φ x) ≠ (s : ℝ)) :
    ¬ IsParallelHypersurface I_M I_N φ :=
  let ⟨x, hx⟩ := hc
  thm_4_1_repaired I_M ((isSSpaceForm_def S c).mp hS).2 hTan hn ⟨x, fun h0 ↦ hx (by linarith)⟩

/-- **Remark 4.2 (generalized Sasakian case, `s = 1`)**: no tangential hypersurface of a rank-`1`
generalized `f.pk`-space form of dimension `≥ 4` (`1 < n`) with `F₂ ≠ 0` is parallel. -/
theorem remark_4_2_genSasakian {S : MetricFPKStructure I_N N 1} {F₁ F₂ : N → ℝ}
    {F : Fin 1 → Fin 1 → N → ℝ} (hSpace : IsGeneralizedFPKSpaceForm S F₁ F₂ F)
    {φ : C^∞⟮I_M, M; I_N, N⟯} (hTan : IsTangentialHypersurface I_M S φ)
    (hn : 4 ≤ Module.finrank ℝ E_N) (hF₂ : ∃ x : M, F₂ (φ x) ≠ 0) :
    ¬ IsParallelHypersurface I_M I_N φ := thm_4_1_repaired I_M hSpace hTan (by omega) hF₂

/-! ### Section 4.4: Case-2 Refutation of Theorem 4.3 on `S⁵` and `S⁵ × ℝ` -/

/-- Core semi-parallelness obstruction under Eq. `(4.1)`: if `F k k (φ x) ≠ 0` and
`∇_v ξₖ = -φ v` at `φ x`, then no tangential hypersurface `φ` can be semi-parallel. -/
theorem not_isSemiParallelHypersurface_of_covDeriv_xi {s : ℕ}
    {S : MetricFPKStructure I_N N s} {F₁ F₂ : N → ℝ} {F : Fin s → Fin s → N → ℝ}
    (hSpace : IsGeneralizedFPKSpaceForm S F₁ F₂ F)
    {φ : C^∞⟮I_M, M; I_N, N⟯} (hTan : IsTangentialHypersurface I_M S φ)
    (k : Fin s) (x : M) (hF : F k k (φ x) ≠ 0)
    (hcov : ∀ v : TangentSpace I_N (φ x),
      leviCivitaConnection I_N N (S.ξ k) (φ x) v = -S.φ (φ x) v) :
    ¬ IsSemiParallelHypersurface I_M I_N φ := by
  intro hSemi
  obtain ⟨ν, w, hν_mem, hν_norm, _, _, hw', hφW⟩ := exists_unit_normal_and_W hTan x
  rcases hTan with ⟨hφ, _, hξ⟩
  let Ξ₀ : Π y : M, TangentSpace I_M y := fun y ↦ ambientTangentPullback I_M I_N φ y (S.ξ k (φ y))
  have hdφΞ (y : M) : mfderiv I_M I_N φ y (Ξ₀ y) = S.ξ k (φ y) := by
    rw [mfderiv_ambientTangentPullback I_M I_N hφ y,
      Submodule.starProjection_eq_self_iff.mpr (hξ k y)]
  have hΞ_diff : MDiffAt (T% Ξ₀) x := by
    have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
    let _ (y : M) : FiniteDimensional ℝ (TangentSpace I_M y) :=
      VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) y
    have hΦ (j : Fin (finrank ℝ E_M)) : ContMDiffAt I_M 𝓘(ℝ) ∞ (fun y ↦
        ((innerSL ℝ (S.ξ k (φ y))).comp (mfderiv I_M I_N φ y))
          (Riemannian.Tensor.chartLocalFrame (I := I_M) x j y)) x :=
      ContMDiffAt.inner_bundle (IB := I_N) (F := E_N) (E := fun y : N ↦ TangentSpace I_N y)
        (b := φ) ((S.contMDiff_ξ' k).contMDiffAt.comp x φ.contMDiff.contMDiffAt)
        (((φ.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffAt.comp x
          (((Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I_M) (n := ∞) x j) x
            (mem_chart_source H_M x)).contMDiffAt
            ((chartAt H_M x).open_source.mem_nhds (mem_chart_source H_M x)))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl))
    rw [show (fun y ↦ TotalSpace.mk' E_M y (Ξ₀ y)) = fun y ↦ TotalSpace.mk' E_M y
        (Riemannian.Tensor.rieszDual (I := I_M) y ((innerSL ℝ (S.ξ k (φ y))).comp
          (mfderiv I_M I_N φ y))) from
      funext fun y ↦ congrArg (TotalSpace.mk' E_M y) (ambientTangentPullback_def I_M I_N φ y _)]
    exact (Riemannian.Tensor.contMDiffAt_rieszDual (I := I_M) x
      (mem_chart_source H_M x) hΦ).mdifferentiableAt (by simp)
  have hgauss := pullback_leviCivitaConnection_mfderiv_eq_add_manifoldSecondFundamentalForm
    (hφ.of_le (by simp)) hΞ_diff w
  rw [show (fun y : M ↦ mfderiv I_M I_N φ y (Ξ₀ y)) = fun y : M ↦ S.ξ k (φ y) from funext hdφΞ,
    pullbackCovDeriv_def, CovariantDerivative.pullback_comp_apply (leviCivitaConnection I_N N) φ
      (φ.contMDiff.mdifferentiableAt (by simp))
      ((S.contMDiff_ξ' k).contMDiffAt.mdifferentiableAt (by simp)) w, hcov, hφW] at hgauss
  have hh_val : hypersurfaceSecondForm I_M I_N φ x ν w (Ξ₀ x) = -1 := by
    have hin := congrArg (fun z ↦ inner ℝ z ν) hgauss
    have h0 : inner ℝ (mfderiv I_M I_N φ x (leviCivitaConnection I_M M Ξ₀ x w)) ν = 0 :=
      Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range.mpr ⟨_, rfl⟩) hν_mem
    rw [inner_add_left, h0, zero_add, inner_neg_left, real_inner_self_eq_norm_sq, hν_norm,
      one_pow] at hin; rw [hypersurfaceSecondForm_def, ← hin]
  have hcurv : (leviCivitaConnection I_N N).curvatureTensor (φ x) (mfderiv I_M I_N φ x w)
      (mfderiv I_M I_N φ x (Ξ₀ x)) (mfderiv I_M I_N φ x (Ξ₀ x)) =
      mfderiv I_M I_N φ x (F k k (φ x) • w) := by
    rw [hdφΞ x, hSpace.curvatureTensor_ξ_ξ, hφW, map_smul, hw', smul_neg, neg_smul]
  have hR_val := semiParallelSecondFormTensor_eq_of_mem_range I_M I_N hφ x ν hcurv hcurv
  have hφ2 : ContMDiffAt I_M I_N 2 φ x := hφ.contMDiff.contMDiffAt.of_le (by simp)
  rw [hSemi x ν hν_mem hν_norm w (Ξ₀ x) (Ξ₀ x) (Ξ₀ x), hypersurfaceSecondForm_def,
    hypersurfaceSecondForm_def, manifoldSecondFundamentalForm_smul_left hφ2,
    manifoldSecondFundamentalForm_smul_right hφ2, real_inner_smul_left, real_inner_smul_left,
    ← hypersurfaceSecondForm_def, ← hypersurfaceSecondForm_def, hh_val, show
      hypersurfaceSecondForm I_M I_N φ x ν (Ξ₀ x) w = -1 from by
      rw [hypersurfaceSecondForm_def, manifoldSecondFundamentalForm_symm hφ2,
        ← hypersurfaceSecondForm_def, hh_val]] at hR_val; exact hF (by linarith)

end GeneralAmbient

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private abbrev S5 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1
private abbrev E1 := EuclideanSpace ℝ (Fin 1)

/-- **Theorem 4.3 (Case-2 refutation on `S⁵`)** (`main.tex:426-447`): no smooth nonempty tangential
hypersurface `φ : M → S⁵` in `(S⁵, stdSphereFPK 2)` is semi-parallel. -/
theorem sphere5_not_exists_semiParallel_tangential_hypersurface
    {E_M H_M M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M} [TopologicalSpace M]
    [ChartedSpace H_M M] [I_M.Boundaryless] [T2Space M] [IsManifold I_M ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)] [Nonempty M]
    (φ : C^∞⟮I_M, M; 𝓡 5, Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1⟯)
    (hTan : IsTangentialHypersurface I_M (stdSphereFPK 2) φ) :
    ¬ IsSemiParallelHypersurface I_M (𝓡 5) φ := by
  obtain ⟨x⟩ := ‹Nonempty M›
  refine not_isSemiParallelHypersurface_of_covDeriv_xi I_M
    stdSphere5_isGeneralizedFPKSpaceForm hTan 0 x one_ne_zero fun v ↦ ?_
  rw [show (stdSphereFPK 2).ξ 0 = (stdSphereSasakianStructure 2).ξ from funext fun _ ↦ by
      rw [stdSphereFPK_def, MetricFPKStructure.ofAlmostContactMetric_ξ],
    covDeriv_ξ_stdSphereSasakianStructure 2 (φ x) v, stdSphereFPK_def,
    MetricFPKStructure.ofAlmostContactMetric_φ]

private theorem covDeriv_xi_stdSphere5ProdR (p : S5 × E1)
    (v : TangentSpace ((𝓡 5).prod 𝓘(ℝ, E1)) p) :
    leviCivitaConnection ((𝓡 5).prod 𝓘(ℝ, E1)) (S5 × E1) (stdSphere5ProdRFPK.ξ 0) p v =
      -stdSphere5ProdRFPK.φ p v := by
  let z0 : Π y : E1, TangentSpace 𝓘(ℝ, E1) y := 0
  have hξ_eq : stdSphere5ProdRFPK.ξ 0 = prodVectorField (stdSphereSasakianStructure 2).ξ z0 := by
    funext q; apply (tangentSpaceProdEquiv q).injective
    rw [stdSphere5ProdRFPK_def, show (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) from rfl,
      MetricFPKStructure.prodEuclidean_ξ_castAdd, tangentSpaceProdEquiv_prodVectorField,
      stdSphereFPK_def, MetricFPKStructure.ofAlmostContactMetric_ξ]; rfl
  have h0_cov : leviCivitaConnection 𝓘(ℝ, E1) E1 z0 p.2 (tangentSpaceProdEquiv p v).2 = 0 := by
    apply (tangentSpaceCastModel 𝓘(ℝ, E1) p.2).injective
    have hu := leviCivitaConnection_eq_fderiv_model_space (F := E1) (V := z0) (x := p.2)
      (differentiableAt_const (c := (0 : E1)))
      (tangentSpaceCastModel 𝓘(ℝ, E1) p.2 (tangentSpaceProdEquiv p v).2)
    rw [show fderiv ℝ z0 p.2 = fderiv ℝ (fun _ : E1 ↦ (0 : E1)) p.2 from rfl, fderiv_const_apply]
      at hu; simpa using hu
  have hz0_md : MDifferentiableAt 𝓘(ℝ, E1) 𝓘(ℝ, E1).tangent (T% z0) p.2 :=
    (contMDiff_zeroSection (n := ∞) ℝ _).contMDiffAt.mdifferentiableAt (by simp)
  have hcov_prod := tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
    (I := 𝓡 5) (J := 𝓘(ℝ, E1)) ((stdSphereSasakianStructure 2).mdifferentiableAt_ξ p.1) hz0_md v
  have h1 := covDeriv_ξ_stdSphereSasakianStructure 2 p.1 (tangentSpaceProdEquiv p v).1
  apply (tangentSpaceProdEquiv p).injective
  rw [hξ_eq, hcov_prod, h0_cov, map_neg, stdSphere5ProdRFPK_def, MetricFPKStructure.prodEuclidean_φ,
    stdSphereFPK_def, MetricFPKStructure.ofAlmostContactMetric_φ, Prod.neg_mk]
  exact Prod.ext (by simpa using h1) (by simp)

/-- **Theorem 4.3 (Case-2 refutation on `S⁵ × ℝ`, rank `s = 2`)**: no smooth nonempty tangential
hypersurface `φ : M → S⁵ × ℝ` in `(S⁵ × ℝ, stdSphere5ProdRFPK)` is semi-parallel. -/
theorem sphere5ProdR_not_exists_semiParallel_tangential_hypersurface
    {E_M H_M M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M} [TopologicalSpace M]
    [ChartedSpace H_M M] [I_M.Boundaryless] [T2Space M] [IsManifold I_M ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)] [Nonempty M]
    (φ : C^∞⟮I_M, M; (𝓡 5).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)),
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1 × EuclideanSpace ℝ (Fin 1)⟯)
    (hTan : IsTangentialHypersurface I_M stdSphere5ProdRFPK φ) :
    ¬ IsSemiParallelHypersurface I_M ((𝓡 5).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) φ := by
  obtain ⟨x⟩ := ‹Nonempty M›
  refine not_isSemiParallelHypersurface_of_covDeriv_xi I_M
    stdSphere5ProdR_isGeneralizedFPKSpaceForm hTan 0 x ?_ (covDeriv_xi_stdSphere5ProdR (φ x))
  rw [show (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) from rfl, padMatrixProd_castAdd_castAdd]
  exact one_ne_zero

end RepairedAndRefuted

/-! ### Section 4.5: Non-Vacuity Witnesses via the Clifford Torus `S¹(1/√2) × S³(1/√2)` -/

section CliffordTorusWitnesses

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev E6 := EuclideanSpace ℝ (Fin 6)
private abbrev S1 := Metric.sphere (0 : E2) 1
private abbrev S3 := Metric.sphere (0 : E4) 1
private abbrev E13 := E1 × EuclideanSpace ℝ (Fin 3)
private abbrev H13 := ModelProd E1 (EuclideanSpace ℝ (Fin 3))
private abbrev I13 := (𝓡 1).prod (𝓡 3)

private def cliffordLinear : E2 × E4 →L[ℝ] E6 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ WithLp.toLp 2 fun i : Fin 6 ↦
        if hi : i.1 < 2 then (Real.sqrt 2)⁻¹ * q.1 ⟨i.1, hi⟩
        else (Real.sqrt 2)⁻¹ * q.2 ⟨i.1 - 2, by omega⟩
      map_add' := fun _ _ ↦ by ext i; dsimp; split_ifs <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; dsimp; split_ifs <;> simp [mul_left_comm] }

private theorem cliffordLinear_apply (q : E2 × E4) (i : Fin 6) :
    cliffordLinear q i = if hi : i.1 < 2 then (Real.sqrt 2)⁻¹ * q.1 ⟨i.1, hi⟩
      else (Real.sqrt 2)⁻¹ * q.2 ⟨i.1 - 2, by omega⟩ := rfl

private theorem norm_sq_cliffordLinear (u : E2) (v : E4) :
    ‖cliffordLinear (u, v)‖ ^ 2 = (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_six,
    Fin.sum_univ_two, Fin.sum_univ_four, cliffordLinear_apply]
  dsimp; norm_num [mul_pow, inv_pow]; ring

private theorem cliffordLinear_injective : Function.Injective cliffordLinear := fun a b hab ↦ by
  have hn := norm_sq_cliffordLinear (a - b).1 (a - b).2
  rw [show ((a - b).1, (a - b).2) = a - b from rfl, map_sub, hab, sub_self, norm_zero,
    zero_pow two_ne_zero] at hn; simp only [Prod.fst_sub, Prod.snd_sub] at hn
  have ha : ‖a.1 - b.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖a.1 - b.1‖, sq_nonneg ‖a.2 - b.2‖]
  have hb : ‖a.2 - b.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖a.1 - b.1‖, sq_nonneg ‖a.2 - b.2‖]
  exact Prod.ext (sub_eq_zero.mp <| norm_eq_zero.mp <| sq_eq_zero_iff.mp ha)
    (sub_eq_zero.mp <| norm_eq_zero.mp <| sq_eq_zero_iff.mp hb)

private def cliffordMap (q : S1 × S3) : S5 :=
  ⟨cliffordLinear (q.1, q.2), by
    rw [mem_sphere_zero_iff_norm]
    have hn := norm_sq_cliffordLinear q.1 q.2
    rw [mem_sphere_zero_iff_norm.mp q.1.2, mem_sphere_zero_iff_norm.mp q.2.2] at hn
    norm_num at hn; exact hn.resolve_right (by linarith [norm_nonneg (cliffordLinear (q.1, q.2))])⟩

private theorem contMDiff_cliffordMap : ContMDiff I13 (𝓡 5) ∞ cliffordMap :=
  ContMDiff.codRestrict_sphere (cliffordLinear.contDiff.contMDiff.comp
    ((contMDiff_coe_sphere.comp contMDiff_fst).prodMk_space
      (contMDiff_coe_sphere.comp contMDiff_snd))) _

private theorem mvfderiv_coe_cliffordMap (q : S1 × S3) (w : TangentSpace I13 q) :
    mvfderiv (𝓡 5) ((↑) : S5 → E6) (cliffordMap q) (mfderiv I13 (𝓡 5) cliffordMap q w) =
      cliffordLinear (mvfderiv (𝓡 1) ((↑) : S1 → E2) q.1 (tangentSpaceProdEquiv q w).1,
        mvfderiv (𝓡 3) ((↑) : S3 → E4) q.2 (tangentSpaceProdEquiv q w).2) := by
  let cL1 := cliffordLinear.comp (ContinuousLinearMap.inl ℝ E2 E4)
  let cL2 := cliffordLinear.comp (ContinuousLinearMap.inr ℝ E2 E4)
  have hmd1 : MDifferentiableAt I13 𝓘(ℝ, E2) (fun p : S1 × S3 ↦ (p.1 : E2)) q :=
    ((contMDiff_coe_sphere (m := ∞)).comp contMDiff_fst).mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt I13 𝓘(ℝ, E4) (fun p : S1 × S3 ↦ (p.2 : E4)) q :=
    ((contMDiff_coe_sphere (m := ∞)).comp contMDiff_snd).mdifferentiableAt (by simp)
  have hsum1 : MDifferentiableAt I13 𝓘(ℝ, E6) (fun p : S1 × S3 ↦ cL1 p.1) q :=
    ((cL1.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)).comp q hmd1
  have hsum2 : MDifferentiableAt I13 𝓘(ℝ, E6) (fun p : S1 × S3 ↦ cL2 p.2) q :=
    ((cL2.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)).comp q hmd2
  have hlhs := mvfderiv_comp q
    ((contMDiff_coe_sphere (E := E6) (n := 5) (m := ∞)).mdifferentiableAt (by simp))
    (contMDiff_cliffordMap.mdifferentiableAt (by simp))
  rw [← ContinuousLinearMap.comp_apply, ← DFunLike.congr_fun hlhs w,
    show ((↑) ∘ cliffordMap) = (fun p : S1 × S3 ↦ cL1 p.1) + fun p : S1 × S3 ↦ cL2 p.2 from
      funext fun p ↦ by
        change cliffordLinear (p.1, p.2) = cliffordLinear (p.1, 0) + cliffordLinear (0, p.2)
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add],
    mvfderiv_add hsum1 hsum2, add_apply,
    show mvfderiv I13 (fun p : S1 × S3 ↦ cL1 p.1) q w = cL1 (mvfderiv (𝓡 1) ((↑) : S1 → E2) q.1
        (tangentSpaceProdEquiv q w).1) from by
      rw [show (fun p : S1 × S3 ↦ cL1 p.1) = cL1 ∘ (fun p : S1 × S3 ↦ (p.1 : E2)) from rfl,
        cL1.mvfderiv_comp_apply hmd1,
        show (fun p : S1 × S3 ↦ (p.1 : E2)) = ((↑) : S1 → E2) ∘ Prod.fst from rfl,
        mvfderiv_comp_fst_apply, tangentSpaceProdEquiv_apply],
    show mvfderiv I13 (fun p : S1 × S3 ↦ cL2 p.2) q w = cL2 (mvfderiv (𝓡 3) ((↑) : S3 → E4) q.2
        (tangentSpaceProdEquiv q w).2) from by
      rw [show (fun p : S1 × S3 ↦ cL2 p.2) = cL2 ∘ (fun p : S1 × S3 ↦ (p.2 : E4)) from rfl,
        cL2.mvfderiv_comp_apply hmd2,
        show (fun p : S1 × S3 ↦ (p.2 : E4)) = ((↑) : S3 → E4) ∘ Prod.snd from rfl,
        mvfderiv_comp_snd_apply, tangentSpaceProdEquiv_apply]]
  dsimp [cL1, cL2]; rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

private theorem injective_mfderiv_cliffordMap (q : S1 × S3) :
    Function.Injective (mfderiv I13 (𝓡 5) cliffordMap q) := fun w₁ w₂ h ↦ by
  have hm := congrArg (mvfderiv (𝓡 5) ((↑) : S5 → E6) (cliffordMap q)) h
  rw [mvfderiv_coe_cliffordMap, mvfderiv_coe_cliffordMap] at hm
  have hp := cliffordLinear_injective hm
  exact (tangentSpaceProdEquiv q).injective (Prod.ext
    (injective_mvfderiv_subtypeVal_sphere q.1 (congrArg Prod.fst hp))
    (injective_mvfderiv_subtypeVal_sphere q.2 (congrArg Prod.snd hp)))

private def cliffordMetric :
    ContMDiffRiemannianMetric I13 ∞ E13 (fun q : S1 × S3 ↦ TangentSpace I13 q) :=
  ((sphereRoundMetric (E := E6) (n := 5)).ofLE le_top).pullback
    cliffordMap (contMDiff_cliffordMap.of_le (by simp)) injective_mfderiv_cliffordMap

private abbrev CliffordTorus := WithMetric cliffordMetric

private def cliffordImmersion : C^∞⟮I13, CliffordTorus; 𝓡 5, S5⟯ :=
  ⟨cliffordMap ∘ WithMetric.ofWithMetric,
    contMDiff_cliffordMap.comp WithMetric.contMDiff_ofWithMetric⟩

private local instance instT2SpaceClifford : T2Space CliffordTorus :=
  (WithMetric.homeomorph cliffordMetric).symm.t2Space

private theorem cliffordImmersion_isTangential :
    IsTangentialHypersurface I13 (stdSphereFPK 2) cliffordImmersion := by
  refine ⟨?_, by simp [finrank_prod], fun i x ↦ ?_⟩
  · rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
    refine ⟨cliffordImmersion.contMDiff, fun x v w ↦ ?_⟩
    change inner ℝ (mfderiv I13 (𝓡 5) (cliffordMap ∘ WithMetric.ofWithMetric) x v)
        (mfderiv I13 (𝓡 5) (cliffordMap ∘ WithMetric.ofWithMetric) x w) = inner ℝ v w
    rw [WithMetric.mfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, WithMetric.inner_def]
    dsimp only [cliffordMetric]
    rw [ContMDiffRiemannianMetric.pullback_inner, ContMDiffRiemannianMetric.ofLE_inner]; rfl
  · fin_cases i; let q := x.ofWithMetric
    let v : TangentSpace I13 x := (tangentSpaceProdEquiv (I := 𝓡 1) (J := 𝓡 3) q).symm
      ((stdSphereSasakianStructure 0).ξ q.1, (stdSphereSasakianStructure 1).ξ q.2)
    refine ⟨v, injective_mvfderiv_subtypeVal_sphere (cliffordImmersion x) ?_⟩
    change mvfderiv (𝓡 5) ((↑) : S5 → E6) (cliffordMap q)
        (mfderiv I13 (𝓡 5) (cliffordMap ∘ WithMetric.ofWithMetric) x v) = _
    rw [WithMetric.mfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_apply,
      WithMetric.mfderiv_ofWithMetric_apply, mvfderiv_coe_cliffordMap,
      ContinuousLinearEquiv.apply_symm_apply]; dsimp only
    have hξ {m : ℕ} (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1) :
        mvfderiv (𝓡 (2 * m + 1)) ((↑) : _ → _) p ((stdSphereSasakianStructure m).ξ p) =
          -standardComplexStructure m p := by
      rw [stdSphereSasakianStructure_def]; exact mvfderiv_coe_sphereSasakianStructure_ξ _ _ _
    rw [hξ (m := 0) q.1, hξ (m := 1) q.2, stdSphereFPK_def,
      MetricFPKStructure.ofAlmostContactMetric_ξ, hξ (m := 2) (cliffordImmersion x),
      show (cliffordImmersion x : E6) = cliffordLinear (q.1, q.2) from rfl]
    ext k; fin_cases k <;> simp [standardComplexStructure_apply, cliffordLinear_apply]

private theorem nonempty_cliffordTorus : Nonempty CliffordTorus :=
  let pt {k : ℕ} : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1,
      mem_sphere_zero_iff_norm.mpr (EuclideanSpace.orthonormal_single.1 0)⟩
  ⟨WithMetric.toWithMetric cliffordMetric (pt, pt)⟩

private def cliffordImmersionProd :
    C^∞⟮I13.prod 𝓘(ℝ, E1), CliffordTorus × E1; (𝓡 5).prod 𝓘(ℝ, E1), S5 × E1⟯ :=
  ⟨Prod.map cliffordImmersion id, cliffordImmersion.contMDiff.prodMap contMDiff_id⟩

private theorem cliffordImmersionProd_isIsometricImmersion :
    IsIsometricImmersion (I13.prod 𝓘(ℝ, E1)) ((𝓡 5).prod 𝓘(ℝ, E1)) ∞ cliffordImmersionProd := by
  rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
  refine ⟨cliffordImmersionProd.contMDiff, fun p v w ↦ ?_⟩
  let q : S5 × E1 := (cliffordImmersion p.1, id p.2)
  have heval (u : TangentSpace (I13.prod 𝓘(ℝ, E1)) p) :
      (mfderiv (I13.prod 𝓘(ℝ, E1)) ((𝓡 5).prod 𝓘(ℝ, E1)) cliffordImmersionProd p u :
        TangentSpace ((𝓡 5).prod 𝓘(ℝ, E1)) q) = (tangentSpaceProdEquiv q).symm
        (mfderiv I13 (𝓡 5) cliffordImmersion p.1 (tangentSpaceProdEquiv p u).1,
          mfderiv 𝓘(ℝ, E1) 𝓘(ℝ, E1) id p.2 (tangentSpaceProdEquiv p u).2) := by
    have hu := mfderiv_prodMap_apply (cliffordImmersion.contMDiff.mdifferentiableAt (by simp))
      mdifferentiableAt_id (tangentSpaceProdEquiv p u)
    rw [ContinuousLinearEquiv.symm_apply_apply] at hu; exact hu
  change inner ℝ (_ : TangentSpace ((𝓡 5).prod 𝓘(ℝ, E1)) q)
    (_ : TangentSpace ((𝓡 5).prod 𝓘(ℝ, E1)) q) = inner ℝ v w
  rw [heval v, heval w, inner_tangentSpace_prod, inner_tangentSpace_prod,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
    cliffordImmersion_isTangential.1.inner_mfderiv]
  simp only [mfderiv_id, ContinuousLinearMap.id_apply]

private theorem cliffordImmersionProd_isTangential :
    IsTangentialHypersurface (I13.prod 𝓘(ℝ, E1)) stdSphere5ProdRFPK cliffordImmersionProd := by
  refine ⟨cliffordImmersionProd_isIsometricImmersion, by simp [finrank_prod], fun i p ↦ ?_⟩
  have hmap (u1 : TangentSpace I13 p.1) (u2 : TangentSpace 𝓘(ℝ, E1) p.2) :
      tangentSpaceProdEquiv (cliffordImmersionProd p) ((mfderiv (I13.prod 𝓘(ℝ, E1))
        ((𝓡 5).prod 𝓘(ℝ, E1)) cliffordImmersionProd p).toLinearMap
        ((tangentSpaceProdEquiv p).symm (u1, u2))) =
        (mfderiv I13 (𝓡 5) cliffordImmersion p.1 u1, u2) := by
    change tangentSpaceProdEquiv _ (mfderiv _ _ (Prod.map cliffordImmersion id) p _) = _
    rw [mfderiv_prodMap_apply (cliffordImmersion.contMDiff.mdifferentiableAt (by simp))
      mdifferentiableAt_id (u1, u2)]
    dsimp only [Prod.map]; simp [mfderiv_id]
  fin_cases i
  · obtain ⟨v1, hv1⟩ := cliffordImmersion_isTangential.2.2 0 p.1
    refine ⟨(tangentSpaceProdEquiv p).symm (v1, 0), (tangentSpaceProdEquiv _).injective ?_⟩
    rw [hmap, stdSphere5ProdRFPK_def]
    change _ = (tangentSpaceProdEquiv (cliffordImmersionProd p))
      (((stdSphereFPK 2).prodEuclidean 1).ξ (Fin.castAdd 1 (0 : Fin 1))
        (cliffordImmersionProd p))
    rw [MetricFPKStructure.prodEuclidean_ξ_castAdd]
    exact Prod.ext (hv1 : mfderiv I13 (𝓡 5) cliffordImmersion p.1 v1 = _) rfl
  · let e0 := (tangentSpaceCastModel 𝓘(ℝ, E1) p.2).symm (EuclideanSpace.single 0 (1 : ℝ))
    refine ⟨(tangentSpaceProdEquiv p).symm (0, e0), (tangentSpaceProdEquiv _).injective ?_⟩
    rw [hmap, stdSphere5ProdRFPK_def]
    change _ = (tangentSpaceProdEquiv (cliffordImmersionProd p))
      (((stdSphereFPK 2).prodEuclidean 1).ξ (Fin.natAdd 1 (0 : Fin 1))
        (cliffordImmersionProd p))
    rw [MetricFPKStructure.prodEuclidean_ξ_natAdd,
      (mfderiv I13 (𝓡 5) cliffordImmersion p.1).map_zero]
    rfl

/-- **Non-vacuity witness on `S⁵`**: the Clifford torus `S¹(1/√2) × S³(1/√2) ↪ S⁵` is a smooth
nonempty tangential hypersurface in `(S⁵, stdSphereFPK 2)`. -/
theorem exists_tangentialHypersurface_sphere5 :
    ∃ (E_M H_M M : Type) (_ : NormedAddCommGroup E_M) (_ : NormedSpace ℝ E_M)
      (_ : FiniteDimensional ℝ E_M) (_ : TopologicalSpace H_M) (I_M : ModelWithCorners ℝ E_M H_M)
      (_ : TopologicalSpace M) (_ : ChartedSpace H_M M) (_ : I_M.Boundaryless) (_ : T2Space M)
      (_ : IsManifold I_M ∞ M) (_ : RiemannianBundle (fun x : M ↦ TangentSpace I_M x))
      (_ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)) (_ : Nonempty M)
      (φ : C^∞⟮I_M, M; 𝓡 5, Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1⟯),
      IsTangentialHypersurface I_M (stdSphereFPK 2) φ :=
  ⟨E13, H13, CliffordTorus, inferInstance, inferInstance, inferInstance, inferInstance, I13,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, nonempty_cliffordTorus, cliffordImmersion, cliffordImmersion_isTangential⟩

/-- **Non-vacuity witness on `S⁵ × ℝ`**: the stabilized Clifford torus
`(S¹(1/√2) × S³(1/√2)) × ℝ ↪ S⁵ × ℝ` is a smooth nonempty tangential hypersurface in
`(S⁵ × ℝ, stdSphere5ProdRFPK)`. -/
theorem exists_tangentialHypersurface_sphere5ProdR :
    ∃ (E_M H_M M : Type) (_ : NormedAddCommGroup E_M) (_ : NormedSpace ℝ E_M)
      (_ : FiniteDimensional ℝ E_M) (_ : TopologicalSpace H_M) (I_M : ModelWithCorners ℝ E_M H_M)
      (_ : TopologicalSpace M) (_ : ChartedSpace H_M M) (_ : I_M.Boundaryless) (_ : T2Space M)
      (_ : IsManifold I_M ∞ M) (_ : RiemannianBundle (fun x : M ↦ TangentSpace I_M x))
      (_ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)) (_ : Nonempty M)
      (φ : C^∞⟮I_M, M; (𝓡 5).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)),
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1 × EuclideanSpace ℝ (Fin 1)⟯),
      IsTangentialHypersurface I_M stdSphere5ProdRFPK φ :=
  ⟨E13 × E1, ModelProd H13 E1, CliffordTorus × E1, inferInstance, inferInstance, inferInstance,
    inferInstance, I13.prod 𝓘(ℝ, E1), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, instIsContMDiffRiemannianBundleProd,
    ⟨(nonempty_cliffordTorus.some, 0)⟩, cliffordImmersionProd, cliffordImmersionProd_isTangential⟩

end CliffordTorusWitnesses

end Papers.arxiv_2010_05548

end
