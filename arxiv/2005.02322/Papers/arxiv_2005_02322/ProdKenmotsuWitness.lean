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

public import Papers.arxiv_2005_02322.ProdKenmotsuStructure

import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# Proper GRYS/RYS Witness on `ℍ^{n+1}(-4) × ℝ^n` (`arXiv:2005.02322`)

Exhibits explicit proper gradient and non-collinear Ricci–Yamabe solitons on the canonical
`(-2, -2)'`-almost Kenmotsu manifold `(ℍ^{n+1}(-4) × ℝ^n, prodKenmotsuStructure n)`, proving
non-vacuity of the `k = -2` branch of Theorems 3.3 and 3.5 in Dibakar Dey, *"Almost Kenmotsu
metric as Ricci-Yamabe soliton"* (`arXiv:2005.02322`), under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2005.02322».isGradientRicciYamabeSoliton_prodKenmotsuStructure`,
  `isRicciYamabeSoliton_prodKenmotsuStructure`: explicit GRYS/RYS witnesses on `ℍ^{n+1}(-4) × ℝ^n`.
- `Papers.«arxiv-2005.02322».not_isPointwiseCollinear_mgradient_prodKenmotsuStructure`:
  non-collinearity witness showing `∇f` is not pointwise collinear with `ξ`.
-/

public section

open Bundle CovariantDerivative FiberBundle InnerProductSpace Manifold Set VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti

noncomputable section

namespace Papers.arxiv_2005_02322

section ProductModelSolitonWitness

private lemma prodVecY_eq {n : ℕ} (q : HypNegFourProdEuclideanModel n)
    (v : TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q) :
    prodVecY q v = tangentSpaceCastModel (𝓡 n) q.2 (tangentSpaceProdEquiv q v).2 := by
  let w₁ := tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) q.1 (tangentSpaceProdEquiv q v).1
  have hv : v = mkProdVec q w₁.ofLp.1 w₁.ofLp.2
      (tangentSpaceCastModel (𝓡 n) q.2 (tangentSpaceProdEquiv q v).2) := by
    apply (tangentSpaceProdEquiv q).injective
    rw [tangentSpaceProdEquiv_mkProdVec]
    apply Prod.ext
    · dsimp only
      apply (tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) q.1).injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
    · simp
  conv_lhs => rw [hv, prodVecY_mkProdVec]

private lemma inner_prodModel_snd {n : ℕ} (q : HypNegFourProdEuclideanModel n)
    (vy : EuclideanSpace ℝ (Fin n))
    (v : TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q) :
    inner ℝ (mkProdVec q 0 0 vy) v = inner ℝ vy (prodVecY q v) := by
  rw [inner_tangentSpace_prod]
  have h1 : (tangentSpaceProdEquiv q (mkProdVec q 0 0 vy)).1 = 0 := by
    rw [tangentSpaceProdEquiv_mkProdVec]
    exact map_zero _
  have h2 : (tangentSpaceProdEquiv q (mkProdVec q 0 0 vy)).2 =
      (tangentSpaceCastModel (𝓡 n) q.2).symm vy := by
    rw [tangentSpaceProdEquiv_mkProdVec]
  have heq (w : TangentSpace (𝓡 n) q.2) :
      NormedSpace.fromTangentSpace q.2 w = tangentSpaceCastModel (𝓡 n) q.2 w := rfl
  rw [h1, inner_zero_left, zero_add, h2, TauCeti.Manifold.inner_tangentSpace_vectorSpace,
    heq, heq, ContinuousLinearEquiv.apply_symm_apply, prodVecY_eq]

private lemma curvatureTensor_hypNegFourModel (n : ℕ) [T2Space (HypNegFourModel n)]
    (x₁ : HypNegFourModel n) (u v w : TangentSpace 𝓘(ℝ, HypNegFourModelVec n) x₁) :
    (leviCivitaConnection 𝓘(ℝ, HypNegFourModelVec n) (HypNegFourModel n)).curvatureTensor
        x₁ u v w =
      (-4 : ℝ) • (inner ℝ v w • u - inner ℝ u w • v) := by
  let gH := hyperbolicModelMetric n (by norm_num : (-4 : ℝ) < 0)
  let _ : RiemannianBundle (fun y : UpperHalfSpace (EuclideanSpace ℝ (Fin n)) ↦
      TangentSpace 𝓘(ℝ, HypNegFourModelVec n) y) := ⟨gH.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, HypNegFourModelVec n) ∞ (HypNegFourModelVec n)
      (fun y : UpperHalfSpace (EuclideanSpace ℝ (Fin n)) ↦
        TangentSpace 𝓘(ℝ, HypNegFourModelVec n) y) :=
    Bundle.instIsContMDiffRiemannianBundle gH
  let Φ : RiemannianIsometry 𝓘(ℝ, HypNegFourModelVec n) 𝓘(ℝ, HypNegFourModelVec n)
      (HypNegFourModel n) (UpperHalfSpace (EuclideanSpace ℝ (Fin n))) :=
    { toDiffeomorph := WithMetric.diffeomorph gH ∞
      inner_mfderiv' := fun x a b ↦ by
        rw [show ⇑(WithMetric.diffeomorph gH ∞) = WithMetric.ofWithMetric from
          WithMetric.coe_diffeomorph ∞, WithMetric.inner_def]
        rfl }
  have hK : (leviCivitaConnection 𝓘(ℝ, HypNegFourModelVec n)
      (HypNegFourModel n)).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, HypNegFourModelVec n)) (-4) :=
    (Φ.hasConstantSectionalCurvature_iff (-4)).1
      (hasConstantSectionalCurvature_hyperbolicModel n (by norm_num : (-4 : ℝ) < 0))
  exact (hK.hasSectionalCurvatureAt x₁).curvatureTensor_eq_smul_inner_sub
    (torsion_leviCivitaConnection_eq_zero _) u v w

private lemma ricciTensor_prodModel (n : ℕ) [T2Space (HypNegFourModel n)]
    (q : HypNegFourProdEuclideanModel n)
    (u v : TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q) :
    (leviCivitaConnection (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
        (HypNegFourProdEuclideanModel n)).ricciTensor q u v =
      -(4 * (n : ℝ)) * inner ℝ (tangentSpaceProdEquiv q u).1 (tangentSpaceProdEquiv q v).1 := by
  rw [ricciTensor_leviCivitaConnection_prod, ricciTensor_leviCivitaConnection_model_space]
  simp only [LinearMap.zero_apply, add_zero]
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, HypNegFourModelVec n) q.1) = n + 1 := by
    rw [TauCeti.finrank_tangentSpace,
      (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n) × ℝ)).finrank_eq,
      Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  have h := (leviCivitaConnection 𝓘(ℝ, HypNegFourModelVec n)
      (HypNegFourModel n)).ricciTensor_eq_of_curvatureTensor_eq_smul_sub q.1
    ((-4 : ℝ) • innerₗ (TangentSpace 𝓘(ℝ, HypNegFourModelVec n) q.1)) fun w a b ↦ by
      rw [curvatureTensor_hypNegFourModel]
      simp only [LinearMap.smul_apply, innerₗ_apply_apply, smul_sub, smul_smul, smul_eq_mul]
  rw [h]
  simp only [hdim, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, LinearMap.smul_apply,
    innerₗ_apply_apply, smul_eq_mul]
  ring

private lemma scalarCurvature_prodModel (n : ℕ) [T2Space (HypNegFourModel n)]
    (q : HypNegFourProdEuclideanModel n) :
    (leviCivitaConnection (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
        (HypNegFourProdEuclideanModel n)).scalarCurvature q =
      -(4 * (n : ℝ) * ((n : ℝ) + 1)) := by
  rw [scalarCurvature_leviCivitaConnection_prod, scalarCurvature_leviCivitaConnection_model_space,
    add_zero]
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, HypNegFourModelVec n) q.1) = n + 1 := by
    rw [TauCeti.finrank_tangentSpace,
      (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n) × ℝ)).finrank_eq,
      Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  let b := (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, HypNegFourModelVec n) q.1)).reindex
    (finCongr hdim)
  rw [(leviCivitaConnection 𝓘(ℝ, HypNegFourModelVec n)
      (HypNegFourModel n)).scalarCurvature_eq_sum q.1 b]
  have hric : ∀ i : Fin (n + 1),
      (leviCivitaConnection 𝓘(ℝ, HypNegFourModelVec n) (HypNegFourModel n)).ricciTensor
        q.1 (b i) (b i) = -(4 * (n : ℝ)) := fun i ↦ by
    have h := (leviCivitaConnection 𝓘(ℝ, HypNegFourModelVec n)
        (HypNegFourModel n)).ricciTensor_eq_of_curvatureTensor_eq_smul_sub q.1
      ((-4 : ℝ) • innerₗ (TangentSpace 𝓘(ℝ, HypNegFourModelVec n) q.1)) fun w x y ↦ by
        rw [curvatureTensor_hypNegFourModel]
        simp only [LinearMap.smul_apply, innerₗ_apply_apply, smul_sub, smul_smul, smul_eq_mul]
    rw [h]
    simp only [hdim, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, LinearMap.smul_apply,
      innerₗ_apply_apply, b.inner_eq_one, mul_one, smul_eq_mul]
    ring
  simp only [hric, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  ring

private lemma mgradient_prodSolitonPotential (n : ℕ) (α : ℝ)
    (q : HypNegFourProdEuclideanModel n) :
    mgradient (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
        (fun z : HypNegFourProdEuclideanModel n ↦ -(2 * (n : ℝ) * α) * ‖z.2‖ ^ 2) q =
      mkProdVec q 0 0 (-(4 * (n : ℝ) * α) • q.2) := by
  refine (eq_mgradient_iff.2 fun v ↦ ?_).symm
  rw [inner_prodModel_snd, real_inner_smul_left]
  let g₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ -(2 * (n : ℝ) * α) * ‖y‖ ^ 2
  have hcomp : (fun z : HypNegFourProdEuclideanModel n ↦ -(2 * (n : ℝ) * α) * ‖z.2‖ ^ 2) =
      g₂ ∘ Prod.snd := rfl
  rw [hcomp, TauCeti.mvfderiv_comp_snd_apply, mvfderiv_eq_fderiv]
  have hd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) q.2 :=
    ((contDiff_norm_sq ℝ (n := 1)).contDiffAt).differentiableAt one_ne_zero
  have hv₂ : (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.2) v.2 = prodVecY q v := by
    rw [← congrArg Prod.snd (tangentSpaceProdEquiv_apply q v)]
    exact (prodVecY_eq q v).symm
  change -(4 * (n : ℝ) * α) * inner ℝ q.2 (prodVecY q v) =
    (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ -(2 * (n : ℝ) * α) * ‖y‖ ^ 2) q.2)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q.2) v.2)
  rw [hv₂, fderiv_const_mul hd, smul_apply, fderiv_norm_sq_apply,
    smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- **GRYS witness on `ℍ^{n+1}(-4) × ℝ^n`**: for every `n : ℕ` and `α, β : ℝ`, the potential
`f(x₁, y) = -2nα ‖y‖²` and `λ = -4nα - 2n(n + 1)β` form a gradient Ricci–Yamabe soliton. -/
theorem isGradientRicciYamabeSoliton_prodKenmotsuStructure (n : ℕ) (α β : ℝ) :
    let _ : T2Space (HypNegFourModel n) :=
      (WithMetric.homeomorph (hyperbolicModelMetric n
        (by norm_num : (-4 : ℝ) < 0))).isEmbedding.t2Space
    IsGradientRicciYamabeSoliton (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
      (fun q : HypNegFourProdEuclideanModel n ↦ -(2 * (n : ℝ) * α) * ‖q.2‖ ^ 2)
      (-4 * (n : ℝ) * α - 2 * (n : ℝ) * ((n : ℝ) + 1) * β) α β := by
  let _ : T2Space (HypNegFourModel n) :=
    (WithMetric.homeomorph (hyperbolicModelMetric n
      (by norm_num : (-4 : ℝ) < 0))).isEmbedding.t2Space
  let J := 𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)
  let N := HypNegFourProdEuclideanModel n
  let f : N → ℝ := fun q ↦ -(2 * (n : ℝ) * α) * ‖q.2‖ ^ 2
  have hf_sm : ContMDiff J 𝓘(ℝ) ∞ f :=
    contMDiff_const.mul ((contDiff_norm_sq ℝ (n := ∞)).contMDiff.comp contMDiff_snd)
  rw [isGradientRicciYamabeSoliton_iff]
  refine ⟨hf_sm, fun q u v ↦ ?_⟩
  let L₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    -(4 * (n : ℝ) * α) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  let Y₂ : Π y : EuclideanSpace ℝ (Fin n), TangentSpace (𝓡 n) y := fun y ↦ L₂ y
  have hgrad : mgradient J f = prodVectorField 0 Y₂ := by
    funext z
    apply (tangentSpaceProdEquiv z).injective
    rw [mgradient_prodSolitonPotential, tangentSpaceProdEquiv_prodVectorField,
      tangentSpaceProdEquiv_mkProdVec]
    refine Prod.ext (map_zero _) ?_
    exact NormedSpace.fromTangentSpace_symm_apply z.2 _
  have hY₂_d : MDifferentiableAt (𝓡 n) (𝓡 n).tangent (T% Y₂) q.2 :=
    (mdifferentiableAt_vectorSpace_iff_differentiableAt (E := EuclideanSpace ℝ (Fin n))).2
      L₂.differentiableAt
  have h0_d : MDifferentiableAt 𝓘(ℝ, HypNegFourModelVec n)
      𝓘(ℝ, HypNegFourModelVec n).tangent
      (T% (0 : Π x₁ : HypNegFourModel n, TangentSpace 𝓘(ℝ, HypNegFourModelVec n) x₁)) q.1 :=
    (contMDiff_zeroSection (n := ∞) ℝ _ q.1).mdifferentiableAt (by simp)
  have hY₂_lc : leviCivitaConnection (𝓡 n) (EuclideanSpace ℝ (Fin n)) Y₂ q.2
      (tangentSpaceProdEquiv q u).2 =
      (tangentSpaceCastModel (𝓡 n) q.2).symm (-(4 * (n : ℝ) * α) • prodVecY q u) := by
    apply (tangentSpaceCastModel (𝓡 n) q.2).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    have hlc := leviCivitaConnection_eq_fderiv_model_space (V := Y₂) (x := q.2)
      L₂.differentiableAt (tangentSpaceCastModel (𝓡 n) q.2 (tangentSpaceProdEquiv q u).2)
    rw [ContinuousLinearEquiv.symm_apply_apply] at hlc
    rw [hlc]
    change (fderiv ℝ (⇑L₂) q.2) (tangentSpaceCastModel (𝓡 n) q.2 (tangentSpaceProdEquiv q u).2) = _
    rw [L₂.fderiv, ← prodVecY_eq]
    rfl
  have hhess : hessian J f q u v =
      -(4 * (n : ℝ) * α) * inner ℝ (prodVecY q u) (prodVecY q v) := by
    rw [hessian_def, hgrad]
    have hder : leviCivitaConnection J N (prodVectorField 0 Y₂) q u =
        mkProdVec q 0 0 (-(4 * (n : ℝ) * α) • prodVecY q u) := by
      apply (tangentSpaceProdEquiv q).injective
      rw [tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField h0_d hY₂_d,
        tangentSpaceProdEquiv_apply]
      have hcov := (leviCivitaConnection 𝓘(ℝ, HypNegFourModelVec n)
        (HypNegFourModel n)).isCovariantDerivativeOnUniv
      rw [hcov.zero (mem_univ q.1), zero_apply,
        ← congrArg Prod.snd (tangentSpaceProdEquiv_apply q u), hY₂_lc,
        tangentSpaceProdEquiv_mkProdVec]
      exact Prod.ext (map_zero _).symm rfl
    rw [hder, inner_prodModel_snd, real_inner_smul_left]
  rw [hhess, ricciTensor_prodModel, scalarCurvature_prodModel, inner_tangentSpace_prod]
  have hprod : inner ℝ (tangentSpaceProdEquiv q u).2 (tangentSpaceProdEquiv q v).2 =
      inner ℝ (prodVecY q u) (prodVecY q v) := by
    have heq (w : TangentSpace (𝓡 n) q.2) :
        NormedSpace.fromTangentSpace q.2 w = tangentSpaceCastModel (𝓡 n) q.2 w := rfl
    rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace, heq, heq, prodVecY_eq, prodVecY_eq]
  rw [hprod]
  ring

/-- **RYS witness on `ℍ^{n+1}(-4) × ℝ^n`**: the gradient field `∇f` of
`f(x₁, y) = -2nα ‖y‖²` solves the Ricci–Yamabe soliton equation with
`λ = -4nα - 2n(n + 1)β` for all `α, β : ℝ` (proper whenever `α ∉ {0, 1}`). -/
theorem isRicciYamabeSoliton_prodKenmotsuStructure (n : ℕ) (α β : ℝ) :
    let _ : T2Space (HypNegFourModel n) :=
      (WithMetric.homeomorph (hyperbolicModelMetric n
        (by norm_num : (-4 : ℝ) < 0))).isEmbedding.t2Space
    IsRicciYamabeSoliton (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
      (mgradient (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
        (fun q : HypNegFourProdEuclideanModel n ↦ -(2 * (n : ℝ) * α) * ‖q.2‖ ^ 2))
      (-4 * (n : ℝ) * α - 2 * (n : ℝ) * ((n : ℝ) + 1) * β) α β := by
  let _ : T2Space (HypNegFourModel n) :=
    (WithMetric.homeomorph (hyperbolicModelMetric n
      (by norm_num : (-4 : ℝ) < 0))).isEmbedding.t2Space
  have hf_sm : ContMDiff (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) 𝓘(ℝ) ∞
      (fun q : HypNegFourProdEuclideanModel n ↦ -(2 * (n : ℝ) * α) * ‖q.2‖ ^ 2) :=
    contMDiff_const.mul ((contDiff_norm_sq ℝ (n := ∞)).contMDiff.comp contMDiff_snd)
  exact (grys_iff_rys_mgradient hf_sm).1
    (isGradientRicciYamabeSoliton_prodKenmotsuStructure n α β)

/-- **Non-collinearity witness (`k = -2` branch of Theorems 3.3 and 3.5)**: for `n ≥ 1` and
`α ≠ 0`, the soliton gradient field `∇f` on `ℍ^{n+1}(-4) × ℝ^n` is not pointwise collinear with
`ξ`. -/
theorem not_isPointwiseCollinear_mgradient_prodKenmotsuStructure (n : ℕ) (hn : 1 ≤ n)
    {α : ℝ} (hα : α ≠ 0) :
    ¬ IsPointwiseCollinear
        (mgradient (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
          (fun q : HypNegFourProdEuclideanModel n ↦ -(2 * (n : ℝ) * α) * ‖q.2‖ ^ 2))
        (prodKenmotsuStructure n).ξ := by
  intro hcol
  rw [isPointwiseCollinear_iff] at hcol
  let y₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  let q₀ : HypNegFourProdEuclideanModel n :=
    (WithMetric.toWithMetric _ (upperHalfSpaceOrigin (EuclideanSpace ℝ (Fin n))), y₀)
  obtain ⟨b, hb⟩ := hcol q₀
  have hy := congrArg (prodVecY q₀) hb
  have hξy : prodVecY q₀ ((prodKenmotsuStructure n).ξ q₀) = 0 := by
    rw [prodKenmotsuStructure_ξ_eq, prodVecY_mkProdVec]
  rw [mgradient_prodSolitonPotential, map_smul, prodVecY_mkProdVec, hξy, smul_zero] at hy
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp ⟨0, hn⟩) hy
  have h1 : (-(4 * (n : ℝ) * α) • y₀).ofLp ⟨0, hn⟩ = -(4 * (n : ℝ) * α) := by
    simp [y₀]
  have h0 : (0 : EuclideanSpace ℝ (Fin n)).ofLp ⟨0, hn⟩ = 0 := rfl
  change (-(4 * (n : ℝ) * α) • y₀).ofLp ⟨0, hn⟩ =
    (0 : EuclideanSpace ℝ (Fin n)).ofLp ⟨0, hn⟩ at hc
  rw [h1, h0] at hc
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact absurd hc (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hn0) hα))

/-- **Remark 3.4 steady-condition typo witness** (`main.tex` line 322): on `ℍ²(-4) × ℝ¹`
(`n = 1`, `k = -2`), taking `α = 1`, `β = -2` satisfies the paper's printed steady condition
`nβ(k - 2n) + 2nkα = -2nkα` (`4 = 4`), yet the resulting soliton has `λ = 4 ≠ 0` (shrinking,
not steady), confirming the sign/term typo for `nβ(k - 2n) + 2nkα = 0`. -/
theorem not_steadyRYS_of_remark3_4_typo_witness :
    let _ : T2Space (HypNegFourModel 1) :=
      (WithMetric.homeomorph (hyperbolicModelMetric 1
        (by norm_num : (-4 : ℝ) < 0))).isEmbedding.t2Space
    (1 : ℝ) * (-2) * ((-2 : ℝ) - 2 * 1) + 2 * 1 * (-2) * 1 = -2 * 1 * (-2) * 1 ∧
      IsRicciYamabeSoliton (𝓘(ℝ, HypNegFourModelVec 1).prod (𝓡 1))
        (mgradient (𝓘(ℝ, HypNegFourModelVec 1).prod (𝓡 1))
          (fun q : HypNegFourProdEuclideanModel 1 ↦ -(2 * (1 : ℝ) * 1) * ‖q.2‖ ^ 2))
        4 1 (-2) ∧
      ¬ IsSteadyRYS 4 := by
  let _ : T2Space (HypNegFourModel 1) :=
    (WithMetric.homeomorph (hyperbolicModelMetric 1
      (by norm_num : (-4 : ℝ) < 0))).isEmbedding.t2Space
  refine ⟨by norm_num, ?_, by norm_num [isSteadyRYS_iff]⟩
  have h := isRicciYamabeSoliton_prodKenmotsuStructure 1 1 (-2)
  have h1 :
      -4 * ((1 : ℕ) : ℝ) * 1 - 2 * ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) * (-2) = (4 : ℝ) := by
    norm_num
  have h2 : (fun q : HypNegFourProdEuclideanModel 1 ↦ -(2 * ((1 : ℕ) : ℝ) * 1) * ‖q.2‖ ^ 2) =
      fun q : HypNegFourProdEuclideanModel 1 ↦ -(2 * (1 : ℝ) * 1) * ‖q.2‖ ^ 2 := by
    simp only [Nat.cast_one]
  rwa [h1, h2] at h

end ProductModelSolitonWitness

end Papers.arxiv_2005_02322

end
