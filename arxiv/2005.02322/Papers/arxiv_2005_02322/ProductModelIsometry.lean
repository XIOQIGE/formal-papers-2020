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

public import Papers.arxiv_2005_02322.LocalModelIsometry
public import Papers.arxiv_2005_02322.ParallelSplittingJacobi

import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Basic
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-!
# Product Model `ℍ^{n+1}(-4) × ℝ^n` and Parallel-Splitting Local Isometry (`arXiv:2005.02322`)

Proves `isLocallyIsometricToHypNegFourProdEuclidean_of_parallelSplitting`: any smooth Riemannian
manifold `(M, g)` admitting orthogonal complementary parallel subbundles `D₁` (rank `n + 1`,
constant sectional curvature `-4`) and `D₂` (rank `n`, flat) is locally isometric to
`ℍ^{n+1}(-4) × ℝ^n`, used in Section 3 (Theorems 3.3 and 3.5) of Dibakar Dey, *"Almost Kenmotsu
metric as Ricci-Yamabe soliton"* (`arXiv:2005.02322`), under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2005.02322».isLocallyIsometricToHypNegFourProdEuclidean_of_parallelSplitting`:
  parallel-splitting local model isometry to `ℍ^{n+1}(-4) × ℝ^n`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set
open TopologicalSpace VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2005_02322

section ProductModel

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
        WithMetric.coe_diffeomorph ∞, WithMetric.inner_def]
      rfl }

private theorem curvatureTensor_hypNegFourModel (n : ℕ) [T2Space (HypNegFourModel n)]
    (x : HypNegFourModel n) (u v w : TangentSpace 𝓘(ℝ, HypNegFourModelVec n) x) :
    (leviCivitaConnection 𝓘(ℝ, HypNegFourModelVec n) (HypNegFourModel n)).curvatureTensor x u v w =
      (-4 : ℝ) • (inner ℝ v w • u - inner ℝ u w • v) := by
  let gH := hyperbolicModelMetric n (by norm_num : (-4 : ℝ) < 0)
  let _ : RiemannianBundle (fun y : UpperHalfSpace (EuclideanSpace ℝ (Fin n)) ↦
      TangentSpace 𝓘(ℝ, HypNegFourModelVec n) y) := ⟨gH.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, HypNegFourModelVec n) ∞ (HypNegFourModelVec n)
      (fun y : UpperHalfSpace (EuclideanSpace ℝ (Fin n)) ↦
        TangentSpace 𝓘(ℝ, HypNegFourModelVec n) y) :=
    Bundle.instIsContMDiffRiemannianBundle gH
  let Φ := withMetricRiemannianIsometryLocal gH
  have hK : (leviCivitaConnection 𝓘(ℝ, HypNegFourModelVec n)
      (HypNegFourModel n)).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, HypNegFourModelVec n)) (-4) :=
    (Φ.hasConstantSectionalCurvature_iff (-4)).1
      (hasConstantSectionalCurvature_hyperbolicModel n (by norm_num : (-4 : ℝ) < 0))
  exact (hK.hasSectionalCurvatureAt x).curvatureTensor_eq_smul_inner_sub
    (torsion_leviCivitaConnection_eq_zero _) u v w

private def prodFactorOneSubbundle (n : ℕ) (p : HypNegFourProdEuclideanModel n) :
    Submodule ℝ (TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) p) :=
  LinearMap.ker (ContinuousLinearMap.snd ℝ (TangentSpace 𝓘(ℝ, HypNegFourModelVec n) p.1)
    (TangentSpace (𝓡 n) p.2) ∘L (tangentSpaceProdEquiv p).toContinuousLinearMap).toLinearMap

private def prodFactorTwoSubbundle (n : ℕ) (p : HypNegFourProdEuclideanModel n) :
    Submodule ℝ (TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) p) :=
  LinearMap.ker (ContinuousLinearMap.fst ℝ (TangentSpace 𝓘(ℝ, HypNegFourModelVec n) p.1)
    (TangentSpace (𝓡 n) p.2) ∘L (tangentSpaceProdEquiv p).toContinuousLinearMap).toLinearMap

private theorem mem_prodFactorOneSubbundle {n : ℕ} {p : HypNegFourProdEuclideanModel n}
    {u : TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) p} :
    u ∈ prodFactorOneSubbundle n p ↔ (tangentSpaceProdEquiv p u).2 = 0 := Iff.rfl

private theorem mem_prodFactorTwoSubbundle {n : ℕ} {p : HypNegFourProdEuclideanModel n}
    {u : TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) p} :
    u ∈ prodFactorTwoSubbundle n p ↔ (tangentSpaceProdEquiv p u).1 = 0 := Iff.rfl

private theorem isParallelSubbundle_prodFactorOne (n : ℕ) :
    IsParallelSubbundle (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
      (prodFactorOneSubbundle n) (n + 1) := by
  let gH := hyperbolicModelMetric n (by norm_num : (-4 : ℝ) < 0)
  have hfin₁ : Module.finrank ℝ (HypNegFourModelVec n) = n + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n) × ℝ)).finrank_eq,
      Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  let b₁ : OrthonormalBasis (Fin (n + 1)) ℝ (HypNegFourModelVec n) :=
    (stdOrthonormalBasis ℝ (HypNegFourModelVec n)).reindex (finCongr hfin₁)
  let Y₁ : Fin (n + 1) → Π x₁ : HypNegFourModel n,
      TangentSpace 𝓘(ℝ, HypNegFourModelVec n) x₁ :=
    fun i ↦ VectorField.mpullback 𝓘(ℝ, HypNegFourModelVec n) 𝓘(ℝ, HypNegFourModelVec n)
      WithMetric.ofWithMetric (UpperHalfSpace.constantField (b₁ i))
  have hY₁_sm (i : Fin (n + 1)) :
      ContMDiff 𝓘(ℝ, HypNegFourModelVec n) 𝓘(ℝ, HypNegFourModelVec n).tangent ∞ (T% (Y₁ i)) := by
    have hinv (x : HypNegFourModel n) :
        (mfderiv 𝓘(ℝ, HypNegFourModelVec n) 𝓘(ℝ, HypNegFourModelVec n)
          (WithMetric.ofWithMetric : HypNegFourModel n →
            UpperHalfSpace (EuclideanSpace ℝ (Fin n))) x).IsInvertible := by
      rw [WithMetric.mfderiv_ofWithMetric]
      exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ _)
    exact (UpperHalfSpace.contMDiff_constantField (b₁ i)).mpullback_vectorField
      (WithMetric.contMDiff_ofWithMetric (k := ω)) hinv (by simp)
  have hh_sm : ContMDiff 𝓘(ℝ, HypNegFourModelVec n) 𝓘(ℝ) ∞
      (fun x₁ : HypNegFourModel n ↦ 2 * UpperHalfSpace.height x₁.ofWithMetric) := by
    have heq : (fun x₁ : HypNegFourModel n ↦ UpperHalfSpace.height x₁.ofWithMetric) =
        (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ) ∘
          (UpperHalfSpace.coe ∘ WithMetric.ofWithMetric) :=
      funext fun x₁ ↦ (UpperHalfSpace.snd_coe x₁.ofWithMetric).symm
    have hht : ContMDiff 𝓘(ℝ, HypNegFourModelVec n) 𝓘(ℝ) ∞
        (fun x₁ : HypNegFourModel n ↦ UpperHalfSpace.height x₁.ofWithMetric) := by
      rw [heq]
      exact ((WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).contDiff.contMDiff.comp
        (UpperHalfSpace.contMDiff_coe.comp
          (WithMetric.contMDiff_ofWithMetric (k := ω)))).of_le le_top
    exact contMDiff_const.mul hht
  let E₁ : Fin (n + 1) → Π x₁ : HypNegFourModel n,
      TangentSpace 𝓘(ℝ, HypNegFourModelVec n) x₁ :=
    fun i x₁ ↦ (2 * UpperHalfSpace.height x₁.ofWithMetric) • Y₁ i x₁
  have hE₁_sm (i : Fin (n + 1)) :
      ContMDiff 𝓘(ℝ, HypNegFourModelVec n) 𝓘(ℝ, HypNegFourModelVec n).tangent ∞ (T% (E₁ i)) := by
    rw [← contMDiffOn_univ]
    exact (hh_sm.contMDiffOn).smul_totalSpace ((hY₁_sm i).contMDiffOn)
  have hY₁_mf (i : Fin (n + 1)) (x₁ : HypNegFourModel n) :
      mfderiv 𝓘(ℝ, HypNegFourModelVec n) 𝓘(ℝ, HypNegFourModelVec n)
          WithMetric.ofWithMetric x₁ (Y₁ i x₁) =
        UpperHalfSpace.constantField (b₁ i) x₁.ofWithMetric := by
    dsimp only [Y₁]
    rw [VectorField.mpullback_apply, WithMetric.mfderiv_ofWithMetric]
    exact congrArg (fun L : HypNegFourModelVec n →L[ℝ] HypNegFourModelVec n ↦
      (ContinuousLinearMap.id ℝ (HypNegFourModelVec n)) (L _)) ContinuousLinearMap.inverse_id
  have hgH_inner (y : UpperHalfSpace (EuclideanSpace ℝ (Fin n)))
      (u v : TangentSpace 𝓘(ℝ, HypNegFourModelVec n) y) :
      gH.inner y u v = (- -4 : ℝ)⁻¹ *
        (UpperHalfSpace.riemannianMetric (E := EuclideanSpace ℝ (Fin n))).inner y u v := by
    simp only [gH]
    rw [hyperbolicModelMetric_def, ContMDiffRiemannianMetric.rescale_inner,
      ContMDiffRiemannianMetric.ofLE_inner]
  have hE₁_orth (x₁ : HypNegFourModel n) : Orthonormal ℝ (fun i ↦ E₁ i x₁) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [WithMetric.inner_def]
    change (gH.inner x₁.ofWithMetric)
      (mfderiv 𝓘(ℝ, HypNegFourModelVec n) 𝓘(ℝ, HypNegFourModelVec n)
        WithMetric.ofWithMetric x₁ (E₁ i x₁))
      (mfderiv 𝓘(ℝ, HypNegFourModelVec n) 𝓘(ℝ, HypNegFourModelVec n)
        WithMetric.ofWithMetric x₁ (E₁ j x₁)) = _
    rw [hgH_inner]
    simp only [E₁, map_smul, smul_apply, smul_eq_mul, hY₁_mf]
    have hinner_uhs : (UpperHalfSpace.riemannianMetric
        (E := EuclideanSpace ℝ (Fin n))).inner x₁.ofWithMetric
        (UpperHalfSpace.constantField (b₁ i) x₁.ofWithMetric)
        (UpperHalfSpace.constantField (b₁ j) x₁.ofWithMetric) =
        inner ℝ (b₁ i) (b₁ j) / UpperHalfSpace.height x₁.ofWithMetric ^ 2 := by
      rw [UpperHalfSpace.riemannianMetric_inner, UpperHalfSpace.constantField_apply,
        UpperHalfSpace.constantField_apply]
      simp
    rw [hinner_uhs]
    have hhne : UpperHalfSpace.height x₁.ofWithMetric ≠ 0 :=
      (UpperHalfSpace.height_pos x₁.ofWithMetric).ne'
    have hbij : inner ℝ (b₁ i) (b₁ j) = if i = j then 1 else 0 :=
      (orthonormal_iff_ite.1 b₁.orthonormal) i j
    rw [hbij]
    field_simp [hhne]
    split_ifs <;> ring
  let V₁ : Fin (n + 1) → Π p : HypNegFourProdEuclideanModel n,
      TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) p := fun i ↦ prodVectorField (E₁ i) 0
  intro p
  refine ⟨Set.univ, V₁, isOpen_univ, mem_univ p,
    fun i ↦ contMDiff_prodVectorField (hE₁_sm i) (contMDiff_zeroSection ℝ _), fun q _ ↦ ?_⟩
  have hV₁_orth : Orthonormal ℝ (fun i ↦ V₁ i q) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_tangentSpace_prod]
    simp only [V₁, tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply, inner_zero_left, add_zero]
    exact (orthonormal_iff_ite.1 (hE₁_orth q.1)) i j
  have hV₁_mem (i : Fin (n + 1)) : V₁ i q ∈ prodFactorOneSubbundle n q := by
    rw [mem_prodFactorOneSubbundle]
    simp [V₁]
  have hV₁_span : Submodule.span ℝ (Set.range (fun i ↦ V₁ i q)) = prodFactorOneSubbundle n q := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.2 (Set.range_subset_iff.2 hV₁_mem)) ?_
    rw [finrank_span_eq_card hV₁_orth.linearIndependent, Fintype.card_fin]
    have hker_iso : prodFactorOneSubbundle n q ≃ₗ[ℝ]
        TangentSpace 𝓘(ℝ, HypNegFourModelVec n) q.1 :=
      { toFun := fun v ↦ (tangentSpaceProdEquiv q v.1).1
        invFun := fun v₁ ↦ ⟨(tangentSpaceProdEquiv q).symm (v₁, 0), by
          rw [mem_prodFactorOneSubbundle, ContinuousLinearEquiv.apply_symm_apply]⟩
        left_inv := fun ⟨v, hv⟩ ↦ by
          ext
          apply (tangentSpaceProdEquiv q).injective
          rw [ContinuousLinearEquiv.apply_symm_apply]
          exact Prod.ext rfl (mem_prodFactorOneSubbundle.1 hv).symm
        right_inv := fun v₁ ↦ by
          dsimp only; rw [ContinuousLinearEquiv.apply_symm_apply]
        map_add' := fun u v ↦ by simp only [tangentSpaceProdEquiv_apply]; rfl
        map_smul' := fun c u ↦ by simp only [tangentSpaceProdEquiv_apply]; rfl }
    rw [hker_iso.finrank_eq, TauCeti.finrank_tangentSpace, hfin₁]
  refine ⟨hV₁_orth, hV₁_span, fun i w ↦ ?_⟩
  dsimp only [V₁]
  rw [mem_prodFactorOneSubbundle]
  change ((tangentSpaceProdEquiv q)
    ((leviCivitaConnection _ _ (prodVectorField (E₁ i) (fun _ ↦ 0)) q) w)).2 = 0
  rw [tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
    ((hE₁_sm i q.1).mdifferentiableAt (by simp))
    ((contMDiff_zeroSection (n := ∞) ℝ (TangentSpace (𝓡 n)) q.2).mdifferentiableAt (by simp))]
  simp only [show (fun y : EuclideanSpace ℝ (Fin n) ↦ (0 : TangentSpace (𝓡 n) y)) = 0 from rfl,
    CovariantDerivative.zero, Pi.zero_apply, zero_apply]

private theorem isParallelSubbundle_prodFactorTwo (n : ℕ) :
    IsParallelSubbundle (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
      (prodFactorTwoSubbundle n) n := by
  let b₂ : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))).reindex
      (finCongr finrank_euclideanSpace_fin)
  let E₂ : Fin n → Π x₂ : EuclideanSpace ℝ (Fin n), TangentSpace (𝓡 n) x₂ :=
    fun j x₂ ↦ (tangentSpaceCastModel (𝓡 n) x₂).symm (b₂ j)
  have hE₂_sm (j : Fin n) : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (T% (E₂ j)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  let V₂ : Fin n → Π p : HypNegFourProdEuclideanModel n,
      TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) p := fun j ↦ prodVectorField 0 (E₂ j)
  intro p
  refine ⟨Set.univ, V₂, isOpen_univ, mem_univ p,
    fun j ↦ contMDiff_prodVectorField (contMDiff_zeroSection ℝ _) (hE₂_sm j), fun q _ ↦ ?_⟩
  have hV₂_orth : Orthonormal ℝ (fun j ↦ V₂ j q) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_tangentSpace_prod]
    simp only [V₂, tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply, inner_zero_left, zero_add]
    exact (orthonormal_iff_ite.1 b₂.orthonormal) i j
  have hV₂_mem (j : Fin n) : V₂ j q ∈ prodFactorTwoSubbundle n q := by
    rw [mem_prodFactorTwoSubbundle]
    simp [V₂]
  have hV₂_span : Submodule.span ℝ (Set.range (fun j ↦ V₂ j q)) = prodFactorTwoSubbundle n q := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.2 (Set.range_subset_iff.2 hV₂_mem)) ?_
    rw [finrank_span_eq_card hV₂_orth.linearIndependent, Fintype.card_fin]
    have hker_iso : prodFactorTwoSubbundle n q ≃ₗ[ℝ] TangentSpace (𝓡 n) q.2 :=
      { toFun := fun v ↦ (tangentSpaceProdEquiv q v.1).2
        invFun := fun v₂ ↦ ⟨(tangentSpaceProdEquiv q).symm (0, v₂), by
          rw [mem_prodFactorTwoSubbundle, ContinuousLinearEquiv.apply_symm_apply]⟩
        left_inv := fun ⟨v, hv⟩ ↦ by
          ext
          apply (tangentSpaceProdEquiv q).injective
          rw [ContinuousLinearEquiv.apply_symm_apply]
          exact Prod.ext (mem_prodFactorTwoSubbundle.1 hv).symm rfl
        right_inv := fun v₂ ↦ by
          dsimp only; rw [ContinuousLinearEquiv.apply_symm_apply]
        map_add' := fun u v ↦ by simp only [tangentSpaceProdEquiv_apply]; rfl
        map_smul' := fun c u ↦ by simp only [tangentSpaceProdEquiv_apply]; rfl }
    rw [hker_iso.finrank_eq, TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  refine ⟨hV₂_orth, hV₂_span, fun j w ↦ ?_⟩
  dsimp only [V₂]
  rw [mem_prodFactorTwoSubbundle]
  change ((tangentSpaceProdEquiv q)
    ((leviCivitaConnection _ _ (prodVectorField (fun _ ↦ 0) (E₂ j)) q) w)).1 = 0
  rw [tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
    ((contMDiff_zeroSection (n := ∞) ℝ (TangentSpace 𝓘(ℝ, HypNegFourModelVec n))
      q.1).mdifferentiableAt (by simp))
    ((hE₂_sm j q.2).mdifferentiableAt (by simp))]
  simp only [show (fun x : HypNegFourModel n ↦ (0 : TangentSpace 𝓘(ℝ, HypNegFourModelVec n) x)) = 0
      from rfl, CovariantDerivative.zero, Pi.zero_apply, zero_apply]

private theorem horth_prodModel (n : ℕ) (q : HypNegFourProdEuclideanModel n)
    {u v : TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q}
    (hu : u ∈ prodFactorOneSubbundle n q) (hv : v ∈ prodFactorTwoSubbundle n q) :
    inner ℝ u v = 0 := by
  rw [inner_tangentSpace_prod, mem_prodFactorOneSubbundle.1 hu,
    mem_prodFactorTwoSubbundle.1 hv]
  simp

private theorem hsup_prodModel (n : ℕ) (q : HypNegFourProdEuclideanModel n) :
    prodFactorOneSubbundle n q ⊔ prodFactorTwoSubbundle n q = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro u
  refine Submodule.mem_sup.2 ⟨(tangentSpaceProdEquiv q).symm ((tangentSpaceProdEquiv q u).1, 0),
    by rw [mem_prodFactorOneSubbundle, ContinuousLinearEquiv.apply_symm_apply],
    (tangentSpaceProdEquiv q).symm (0, (tangentSpaceProdEquiv q u).2),
    by rw [mem_prodFactorTwoSubbundle, ContinuousLinearEquiv.apply_symm_apply], ?_⟩
  apply (tangentSpaceProdEquiv q).injective
  simp only [map_add, ContinuousLinearEquiv.apply_symm_apply, tangentSpaceProdEquiv_apply]
  exact Prod.ext (add_zero _) (zero_add _)

private theorem hR₁_prodModel (n : ℕ) [T2Space (HypNegFourModel n)]
    (q : HypNegFourProdEuclideanModel n)
    {u v w : TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q}
    (hu : u ∈ prodFactorOneSubbundle n q) (hv : v ∈ prodFactorOneSubbundle n q)
    (hw : w ∈ prodFactorOneSubbundle n q) :
    (leviCivitaConnection (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
      (HypNegFourProdEuclideanModel n)).curvatureTensor q u v w =
      (-4 : ℝ) • (inner ℝ v w • u - inner ℝ u w • v) := by
  have hu2 : (tangentSpaceProdEquiv q u).2 = 0 := mem_prodFactorOneSubbundle.1 hu
  have hv2 : (tangentSpaceProdEquiv q v).2 = 0 := mem_prodFactorOneSubbundle.1 hv
  have hw2 : (tangentSpaceProdEquiv q w).2 = 0 := mem_prodFactorOneSubbundle.1 hw
  apply (tangentSpaceProdEquiv q).injective
  rw [tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod,
    curvatureTensor_hypNegFourModel, map_smul, map_sub, map_smul, map_smul, hu2, hv2, hw2]
  simp only [map_zero, inner_tangentSpace_prod, hu2, hv2, hw2, inner_zero_left, add_zero]
  exact Prod.ext rfl (by
    have hsub : ∀ a b : TangentSpace 𝓘(ℝ, HypNegFourModelVec n) q.1 ×
        TangentSpace (𝓡 n) q.2, (a - b).2 = a.2 - b.2 := fun _ _ ↦ rfl
    have hsmul : ∀ (c : ℝ) (a : TangentSpace 𝓘(ℝ, HypNegFourModelVec n) q.1 ×
        TangentSpace (𝓡 n) q.2), (c • a).2 = c • a.2 := fun _ _ ↦ rfl
    dsimp only
    rw [hsmul, hsub, hsmul, hsmul, hu2, hv2]
    simp only [smul_zero, sub_self])

private theorem hR₂_prodModel (n : ℕ) [T2Space (HypNegFourModel n)]
    (q : HypNegFourProdEuclideanModel n)
    {u v w : TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q}
    (hu : u ∈ prodFactorTwoSubbundle n q) (hv : v ∈ prodFactorTwoSubbundle n q)
    (hw : w ∈ prodFactorTwoSubbundle n q) :
    (leviCivitaConnection (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
      (HypNegFourProdEuclideanModel n)).curvatureTensor q u v w = 0 := by
  apply (tangentSpaceProdEquiv q).injective
  rw [tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod,
    mem_prodFactorTwoSubbundle.1 hu, mem_prodFactorTwoSubbundle.1 hv,
    mem_prodFactorTwoSubbundle.1 hw]
  simp only [map_zero, LinearMap.zero_apply, curvatureTensor_leviCivitaConnection_model_space]
  exact Prod.ext (by simp) rfl

private theorem orthogonal_eq_of_orth_sup {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {U₁ U₂ : Submodule ℝ V}
    (horth : ∀ u ∈ U₁, ∀ v ∈ U₂, inner ℝ u v = 0) (hsup : U₁ ⊔ U₂ = ⊤) :
    U₁ᗮ = U₂ := by
  ext z
  refine ⟨fun hz ↦ ?_, fun hz u hu ↦ horth u hu z hz⟩
  have hmem : z ∈ U₁ ⊔ U₂ := hsup.symm ▸ Submodule.mem_top
  obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.1 hmem
  have hz₁_orth : z₁ ∈ U₁ᗮ := by
    simpa only [add_sub_cancel_right] using U₁ᗮ.sub_mem hz fun u hu ↦ horth u hu z₂ hz₂
  have hz₁_zero : z₁ = 0 := by
    have hinf : z₁ ∈ U₁ ⊓ U₁ᗮ := ⟨hz₁, hz₁_orth⟩
    rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hinf
  simpa only [hz₁_zero, zero_add] using hz₂

private theorem exists_parallelSplittingEquiv {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {U₁ U₂ : Submodule ℝ V} {W₁ W₂ : Submodule ℝ W}
    (hUorth : ∀ u ∈ U₁, ∀ v ∈ U₂, inner ℝ u v = 0) (hUsup : U₁ ⊔ U₂ = ⊤)
    (hWorth : ∀ u ∈ W₁, ∀ v ∈ W₂, inner ℝ u v = 0) (hWsup : W₁ ⊔ W₂ = ⊤)
    (A₁ : U₁ ≃ₗᵢ[ℝ] W₁) (A₂ : U₂ ≃ₗᵢ[ℝ] W₂) :
    ∃ A : V ≃ₗᵢ[ℝ] W,
      (∀ u, W₁.starProjection (A u) = A (U₁.starProjection u)) ∧
      (∀ u, W₂.starProjection (A u) = A (U₂.starProjection u)) := by
  have hU2 : U₂ = U₁ᗮ := (orthogonal_eq_of_orth_sup hUorth hUsup).symm
  have hW2 : W₂ = W₁ᗮ := (orthogonal_eq_of_orth_sup hWorth hWsup).symm
  let P₁ : V →ₗ[ℝ] U₁ := U₁.starProjection.toLinearMap.codRestrict U₁
    (fun u ↦ Submodule.starProjection_apply_mem _ _)
  let P₂ : V →ₗ[ℝ] U₂ := U₂.starProjection.toLinearMap.codRestrict U₂
    (fun u ↦ Submodule.starProjection_apply_mem _ _)
  let Afun : V →ₗ[ℝ] W :=
    W₁.subtype.comp (A₁.toLinearEquiv.toLinearMap.comp P₁) +
    W₂.subtype.comp (A₂.toLinearEquiv.toLinearMap.comp P₂)
  have hA_map₁ {u : V} (hu : u ∈ U₁) : Afun u = (A₁ ⟨u, hu⟩ : W) := by
    have h0 : U₂.starProjection u = 0 :=
      starProjection_eq_zero_of_mem_orthogonal U₂
        (by rw [hU2, Submodule.orthogonal_orthogonal]; exact hu)
    have hp1 : P₁ u = ⟨u, hu⟩ := Subtype.ext (U₁.starProjection_eq_self_iff.mpr hu)
    have hp2 : P₂ u = 0 := Subtype.ext h0
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, hp1, hp2, map_zero, map_zero, add_zero]
    rfl
  have hA_map₂ {u : V} (hu : u ∈ U₂) : Afun u = (A₂ ⟨u, hu⟩ : W) := by
    have h0 : U₁.starProjection u = 0 :=
      starProjection_eq_zero_of_mem_orthogonal U₁ (hU2 ▸ hu)
    have hp1 : P₁ u = 0 := Subtype.ext h0
    have hp2 : P₂ u = ⟨u, hu⟩ := Subtype.ext (U₂.starProjection_eq_self_iff.mpr hu)
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, hp1, hp2, map_zero, map_zero, zero_add]
    rfl
  have hA_norm (u : V) : ‖Afun u‖ = ‖u‖ := by
    set u₁ := U₁.starProjection u
    set u₂ := U₂.starProjection u
    have hu_sum : u = u₁ + u₂ := by
      dsimp only [u₁, u₂]; rw [hU2]
      exact (U₁.starProjection_add_starProjection_orthogonal u).symm
    have hu₁ : u₁ ∈ U₁ := Submodule.starProjection_apply_mem _ _
    have hu₂ : u₂ ∈ U₂ := Submodule.starProjection_apply_mem _ _
    have hAu₁ : Afun u₁ = (A₁ ⟨u₁, hu₁⟩ : W) := hA_map₁ hu₁
    have hAu₂ : Afun u₂ = (A₂ ⟨u₂, hu₂⟩ : W) := hA_map₂ hu₂
    have hoW : inner ℝ (Afun u₁) (Afun u₂) = 0 :=
      hWorth _ (hAu₁.symm ▸ (A₁ ⟨u₁, hu₁⟩).2) _ (hAu₂.symm ▸ (A₂ ⟨u₂, hu₂⟩).2)
    have hoV : inner ℝ u₁ u₂ = 0 := hUorth u₁ hu₁ u₂ hu₂
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hu_sum, map_add, norm_add_sq_real,
      norm_add_sq_real, hoW, hoV, hAu₁, hAu₂]
    simp only [Submodule.norm_coe, LinearIsometryEquiv.norm_map]
    rw [← Submodule.norm_coe ⟨u₁, hu₁⟩, ← Submodule.norm_coe ⟨u₂, hu₂⟩]
  have hA_bi : Function.Bijective Afun := by
    have hfin_eq : Module.finrank ℝ V = Module.finrank ℝ W := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
      have hinf1 : U₁ ⊓ U₂ = ⊥ := by rw [hU2]; exact Submodule.inf_orthogonal_eq_bot _
      have hinf2 : W₁ ⊓ W₂ = ⊥ := by rw [hW2]; exact Submodule.inf_orthogonal_eq_bot _
      rw [hUsup, hinf1, finrank_top, finrank_bot, add_zero] at h1
      rw [hWsup, hinf2, finrank_top, finrank_bot, add_zero] at h2
      rw [h1, h2, A₁.toLinearEquiv.finrank_eq, A₂.toLinearEquiv.finrank_eq]
    have hinj : Function.Injective Afun :=
      (injective_iff_map_eq_zero Afun).2 fun u hu ↦ by
        rw [← norm_eq_zero, ← hA_norm, hu, norm_zero]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).1 hinj⟩
  let A : V ≃ₗᵢ[ℝ] W := { LinearEquiv.ofBijective Afun hA_bi with norm_map' := hA_norm }
  have hproj₁ (u : V) : W₁.starProjection (A u) = A (U₁.starProjection u) := by
    set u₁ := U₁.starProjection u
    set u₂ := U₂.starProjection u
    have hu_sum : u = u₁ + u₂ := by
      dsimp only [u₁, u₂]; rw [hU2]
      exact (U₁.starProjection_add_starProjection_orthogonal u).symm
    have hAu₁ : A u₁ ∈ W₁ := by
      change Afun u₁ ∈ W₁; rw [hA_map₁ (Submodule.starProjection_apply_mem _ _)]; exact (A₁ _).2
    have hAu₂ : A u₂ ∈ W₂ := by
      change Afun u₂ ∈ W₂; rw [hA_map₂ (Submodule.starProjection_apply_mem _ _)]; exact (A₂ _).2
    have hAu₂_orth : A u₂ ∈ W₁ᗮ := by rw [← hW2]; exact hAu₂
    conv_lhs => rw [hu_sum, map_add, map_add, W₁.starProjection_eq_self_iff.mpr hAu₁,
      starProjection_eq_zero_of_mem_orthogonal W₁ hAu₂_orth, add_zero]
  refine ⟨A, hproj₁, fun u ↦ ?_⟩
  rw [hU2, hW2, Submodule.starProjection_orthogonal, Submodule.starProjection_orthogonal]
  simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub, hproj₁ u]

private theorem inner_parallelSplitting_eq_of_equiv {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (U₁ U₂ : Submodule ℝ V) (W₁ W₂ : Submodule ℝ W) (A : V ≃ₗᵢ[ℝ] W)
    (h₁ : ∀ u, W₁.starProjection (A u) = A (U₁.starProjection u))
    (h₂ : ∀ u, W₂.starProjection (A u) = A (U₂.starProjection u))
    (κ₁ κ₂ : ℝ) (v w z : V) :
    let v₁ := W₁.starProjection (A v)
    let w₁ := W₁.starProjection (A w)
    let z₁ := W₁.starProjection (A z)
    let v₂ := W₂.starProjection (A v)
    let w₂ := W₂.starProjection (A w)
    let z₂ := W₂.starProjection (A z)
    let v₁' := U₁.starProjection v
    let w₁' := U₁.starProjection w
    let z₁' := U₁.starProjection z
    let v₂' := U₂.starProjection v
    let w₂' := U₂.starProjection w
    let z₂' := U₂.starProjection z
    (inner ℝ ((ℝ ∙ v₁).starProjection w₁) ((ℝ ∙ v₁).starProjection z₁) +
      curvatureSine (κ₁ * ‖v₁‖ ^ 2) 1 ^ 2 *
        inner ℝ (w₁ - (ℝ ∙ v₁).starProjection w₁) (z₁ - (ℝ ∙ v₁).starProjection z₁)) +
    (inner ℝ ((ℝ ∙ v₂).starProjection w₂) ((ℝ ∙ v₂).starProjection z₂) +
      curvatureSine (κ₂ * ‖v₂‖ ^ 2) 1 ^ 2 *
        inner ℝ (w₂ - (ℝ ∙ v₂).starProjection w₂) (z₂ - (ℝ ∙ v₂).starProjection z₂)) =
    (inner ℝ ((ℝ ∙ v₁').starProjection w₁') ((ℝ ∙ v₁').starProjection z₁') +
      curvatureSine (κ₁ * ‖v₁'‖ ^ 2) 1 ^ 2 *
        inner ℝ (w₁' - (ℝ ∙ v₁').starProjection w₁') (z₁' - (ℝ ∙ v₁').starProjection z₁')) +
    (inner ℝ ((ℝ ∙ v₂').starProjection w₂') ((ℝ ∙ v₂').starProjection z₂') +
      curvatureSine (κ₂ * ‖v₂'‖ ^ 2) 1 ^ 2 *
        inner ℝ (w₂' - (ℝ ∙ v₂').starProjection w₂') (z₂' - (ℝ ∙ v₂').starProjection z₂')) := by
  intro v₁ w₁ z₁ v₂ w₂ z₂ v₁' w₁' z₁' v₂' w₂' z₂'
  have hpart {v₀' w₀' z₀' : W} {v₀ w₀ z₀ : V}
      (hv : v₀' = A v₀) (hw : w₀' = A w₀) (hz : z₀' = A z₀) (κ : ℝ) :
      inner ℝ ((ℝ ∙ v₀').starProjection w₀') ((ℝ ∙ v₀').starProjection z₀') +
        curvatureSine (κ * ‖v₀'‖ ^ 2) 1 ^ 2 *
          inner ℝ (w₀' - (ℝ ∙ v₀').starProjection w₀')
            (z₀' - (ℝ ∙ v₀').starProjection z₀') =
      inner ℝ ((ℝ ∙ v₀).starProjection w₀) ((ℝ ∙ v₀).starProjection z₀) +
        curvatureSine (κ * ‖v₀‖ ^ 2) 1 ^ 2 *
          inner ℝ (w₀ - (ℝ ∙ v₀).starProjection w₀)
            (z₀ - (ℝ ∙ v₀).starProjection z₀) := by
    cases hv; cases hw; cases hz
    simp only [Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id_eq,
      ← map_smul, ← map_sub, A.inner_map_map, A.norm_map, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
  change _ = _
  dsimp only [v₁, w₁, z₁, v₂, w₂, z₂, v₁', w₁', z₁', v₂', w₂', z₂']
  exact congrArg₂ (· + ·)
    (hpart (h₁ v) (h₁ w) (h₁ z) κ₁) (hpart (h₂ v) (h₂ w) (h₂ z) κ₂)

private def prodModelOrigin (n : ℕ) : HypNegFourProdEuclideanModel n :=
  (WithMetric.toWithMetric _ (upperHalfSpaceOrigin (EuclideanSpace ℝ (Fin n))), 0)

private theorem prodModel_inner_mfderiv_riemannianExp (n : ℕ) [T2Space (HypNegFourModel n)]
    {v : TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) (prodModelOrigin n)}
    (hv : v ∈ expDomain (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
      (HypNegFourProdEuclideanModel n) (prodModelOrigin n))
    (w z : TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) (prodModelOrigin n)) :
    let q₀ := prodModelOrigin n
    let D₁' := prodFactorOneSubbundle n
    let D₂' := prodFactorTwoSubbundle n
    let v₁ := (D₁' q₀).starProjection v
    let w₁ := (D₁' q₀).starProjection w
    let z₁ := (D₁' q₀).starProjection z
    let v₂ := (D₂' q₀).starProjection v
    let w₂ := (D₂' q₀).starProjection w
    let z₂ := (D₂' q₀).starProjection z
    inner ℝ (mfderiv 𝓘(ℝ, TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q₀)
        (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
        (riemannianExp (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
          (HypNegFourProdEuclideanModel n) q₀) v w)
      (mfderiv 𝓘(ℝ, TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q₀)
        (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
        (riemannianExp (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
          (HypNegFourProdEuclideanModel n) q₀) v z) =
      (inner ℝ ((ℝ ∙ v₁).starProjection w₁) ((ℝ ∙ v₁).starProjection z₁) +
        curvatureSine ((-4 : ℝ) * ‖v₁‖ ^ 2) 1 ^ 2 *
          inner ℝ (w₁ - (ℝ ∙ v₁).starProjection w₁) (z₁ - (ℝ ∙ v₁).starProjection z₁)) +
      (inner ℝ ((ℝ ∙ v₂).starProjection w₂) ((ℝ ∙ v₂).starProjection z₂) +
        curvatureSine ((0 : ℝ) * ‖v₂‖ ^ 2) 1 ^ 2 *
          inner ℝ (w₂ - (ℝ ∙ v₂).starProjection w₂) (z₂ - (ℝ ∙ v₂).starProjection z₂)) := by
  have hR₂'' : ∀ (q : HypNegFourProdEuclideanModel n)
      {u a b : TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q},
      u ∈ prodFactorTwoSubbundle n q → a ∈ prodFactorTwoSubbundle n q →
      b ∈ prodFactorTwoSubbundle n q →
      (leviCivitaConnection (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
        (HypNegFourProdEuclideanModel n)).curvatureTensor q u a b =
        (0 : ℝ) • (inner ℝ a b • u - inner ℝ u b • a) := fun q {u a b} hu ha hb ↦ by
    simpa only [zero_smul] using hR₂_prodModel n q hu ha hb
  exact inner_mfderiv_riemannianExp_of_parallelSplitting
    (isParallelSubbundle_prodFactorOne n) (isParallelSubbundle_prodFactorTwo n)
    (horth_prodModel n) (hsup_prodModel n) (-4) 0 (hR₁_prodModel n) hR₂'' hv w z

/-- **Theorems 3.3 and 3.5 (parallel-splitting local model isometry)**: any smooth Riemannian
manifold `(M, g)` admitting orthogonal complementary parallel subbundles `D₁` (rank `n + 1`,
constant sectional curvature `-4`) and `D₂` (rank `n`, flat) is locally isometric to
`ℍ^{n+1}(-4) × ℝ^n` (`main.tex` lines 227, 334). -/
theorem isLocallyIsometricToHypNegFourProdEuclidean_of_parallelSplitting
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} (D₁ D₂ : ∀ x : M, Submodule ℝ (TangentSpace I x))
    (hD₁ : TauCeti.Manifold.IsParallelSubbundle I D₁ (n + 1))
    (hD₂ : TauCeti.Manifold.IsParallelSubbundle I D₂ n)
    (horth : ∀ (x : M) {u v : TangentSpace I x}, u ∈ D₁ x → v ∈ D₂ x → inner ℝ u v = 0)
    (hsup : ∀ x : M, D₁ x ⊔ D₂ x = ⊤)
    (hR₁ : ∀ (x : M) {u v w : TangentSpace I x}, u ∈ D₁ x → v ∈ D₁ x → w ∈ D₁ x →
      (leviCivitaConnection I M).curvatureTensor x u v w =
        (-4 : ℝ) • (inner ℝ v w • u - inner ℝ u w • v))
    (hR₂ : ∀ (x : M) {u v w : TangentSpace I x}, u ∈ D₂ x → v ∈ D₂ x → w ∈ D₂ x →
      (leviCivitaConnection I M).curvatureTensor x u v w = 0) :
    IsLocallyIsometricToHypNegFourProdEuclidean n I M := by
  have _ : T3Space (HypNegFourModel n) :=
    (WithMetric.homeomorph
      (hyperbolicModelMetric n (by norm_num : (-4 : ℝ) < 0))).isEmbedding.t3Space
  let J := 𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)
  let N := HypNegFourProdEuclideanModel n
  let q₀ : N := prodModelOrigin n
  let D₁' := prodFactorOneSubbundle n
  let D₂' := prodFactorTwoSubbundle n
  have hD₁' : IsParallelSubbundle J D₁' (n + 1) := isParallelSubbundle_prodFactorOne n
  have hD₂' : IsParallelSubbundle J D₂' n := isParallelSubbundle_prodFactorTwo n
  rw [isLocallyIsometricToHypNegFourProdEuclidean_def]
  intro p
  obtain ⟨r₁, hr₁, hM₁⟩ := exists_isNormalDomain_ball (I := I) p
  obtain ⟨r₂, hr₂, hN₂⟩ := exists_isNormalDomain_ball (I := J) q₀
  set r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hM : IsNormalDomain I M p (Metric.ball 0 r) :=
    hM₁.ball (Metric.ball_subset_ball (min_le_left _ _)) hr
  have hN : IsNormalDomain J N q₀ (Metric.ball 0 r) :=
    hN₂.ball (Metric.ball_subset_ball (min_le_right _ _)) hr
  let bM₁ := (stdOrthonormalBasis ℝ (D₁ p)).reindex (finCongr (hD₁.finrank_eq p))
  let bM₂ := (stdOrthonormalBasis ℝ (D₂ p)).reindex (finCongr (hD₂.finrank_eq p))
  let bN₁ := (stdOrthonormalBasis ℝ (D₁' q₀)).reindex (finCongr (hD₁'.finrank_eq q₀))
  let bN₂ := (stdOrthonormalBasis ℝ (D₂' q₀)).reindex (finCongr (hD₂'.finrank_eq q₀))
  obtain ⟨A, hA_proj₁, hA_proj₂⟩ := exists_parallelSplittingEquiv
    (fun _ hu _ hv ↦ horth_prodModel n q₀ hu hv) (hsup_prodModel n q₀)
    (fun _ hu _ hv ↦ horth p hu hv) (hsup p)
    (bN₁.repr.trans bM₁.repr.symm) (bN₂.repr.trans bM₂.repr.symm)
  refine exists_riemannianIsometry_opens_of_isNormalDomain hr hM hN A fun v hv w z ↦ ?_
  have hAv_mem : A v ∈ expDomain I M p :=
    hM.subset_expDomain (by simpa [mem_ball_zero_iff, A.norm_map] using mem_ball_zero_iff.1 hv)
  have hv_mem : v ∈ expDomain J N q₀ := hN.subset_expDomain hv
  have hR₂'0 : ∀ (x : M) {u v w : TangentSpace I x}, u ∈ D₂ x → v ∈ D₂ x → w ∈ D₂ x →
      (leviCivitaConnection I M).curvatureTensor x u v w =
        (0 : ℝ) • (inner ℝ v w • u - inner ℝ u w • v) := fun x {u v w} hu hv hw ↦ by
    simpa only [zero_smul] using hR₂ x hu hv hw
  exact (inner_mfderiv_riemannianExp_of_parallelSplitting
      hD₁ hD₂ horth hsup (-4) 0 hR₁ hR₂'0 hAv_mem (A w) (A z)).trans
    ((inner_parallelSplitting_eq_of_equiv (D₁' q₀) (D₂' q₀) (D₁ p) (D₂ p) A
        hA_proj₁ hA_proj₂ (-4) 0 v w z).trans
      (prodModel_inner_mfderiv_riemannianExp n hv_mem w z).symm)

end ProductModel

end Papers.arxiv_2005_02322

end
