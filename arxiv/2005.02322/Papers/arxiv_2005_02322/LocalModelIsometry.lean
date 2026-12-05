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

import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric

/-!
# Local Model Isometry to Hyperbolic Space `ℍ^{2n+1}(-1)` (`arXiv:2005.02322`)

Proves the shared normal-ball local Riemannian isometry criterion and the constant sectional
curvature `-1` local model isometry theorem
(`isLocallyIsometricToHypNegOne_of_hasConstantSectionalCurvature`) used in Section 4 (Theorem 4.2)
of Dibakar Dey, *"Almost Kenmotsu metric as Ricci-Yamabe soliton"* (`arXiv:2005.02322`), under
standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2005.02322».exists_riemannianIsometry_opens_of_isNormalDomain`:
  normal-ball metric-matching criterion for local Riemannian isometry.
- `Papers.«arxiv-2005.02322».isLocallyIsometricToHypNegOne_of_hasConstantSectionalCurvature`:
  any `(2n + 1)`-dimensional Riemannian manifold of constant sectional curvature `-1` is locally
  isometric to `ℍ^{2n+1}(-1)`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set
open TopologicalSpace VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2005_02322

section NormalBallIsometry

private lemma open_inner {X EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X]
    [ChartedSpace HX X] [RiemannianBundle (fun y : X ↦ TangentSpace IX y)]
    (V : Opens X) (y : V) {y' : X} (hy : (y : X) = y')
    (a b : TangentSpace IX y) {a' b' : TangentSpace IX y'}
    (ha : tangentSpaceOpenEquiv (I := IX) y a = a')
    (hb : tangentSpaceOpenEquiv (I := IX) y b = b') :
    @inner ℝ (TangentSpace IX y) _ a b = @inner ℝ (TangentSpace IX y') _ a' b' := by
  rw [inner_tangentSpace_open]
  cases hy; cases ha; cases hb; rfl

/-- Given normal balls of the same radius `r > 0` around `p : M` and `q : N` and a linear
isometry `A : T_q N ≃ₗᵢ T_p M` whose composition with `exp_p` matches the pullback metric
induced by `exp_q`, there exist open neighborhoods `U` of `p` and `W` in `N` that are
Riemannian-isometric. -/
theorem exists_riemannianIsometry_opens_of_isNormalDomain
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    {p : M} {q : N} {r : ℝ} (hr : 0 < r)
    (hM : IsNormalDomain I M p (Metric.ball 0 r))
    (hN : IsNormalDomain J N q (Metric.ball 0 r))
    (A : TangentSpace J q ≃ₗᵢ[ℝ] TangentSpace I p)
    (hinner : ∀ v ∈ Metric.ball (0 : TangentSpace J q) r, ∀ w z : TangentSpace J q,
      inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (A v) (A w))
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (A v) (A z)) =
      inner ℝ (mfderiv 𝓘(ℝ, TangentSpace J q) J (riemannianExp J N q) v w)
        (mfderiv 𝓘(ℝ, TangentSpace J q) J (riemannianExp J N q) v z)) :
    ∃ (U : Opens M) (_ : p ∈ U) (W : Opens N), Nonempty (RiemannianIsometry I J U W) := by
  have hAmaps : MapsTo A.toContinuousLinearEquiv (Metric.ball (0 : TangentSpace J q) r)
      (Metric.ball 0 r) := fun v hv ↦ by
    simpa [mem_ball_zero_iff, A.norm_map] using mem_ball_zero_iff.1 hv
  obtain ⟨ΦM, hΦM_src, hΦM_coe⟩ := hM.exists_partialDiffeomorph_riemannianExp_comp
    A.toContinuousLinearEquiv Metric.isOpen_ball hAmaps
  obtain ⟨ΦN, hΦN_src, hΦN_coe⟩ := hN.exists_partialDiffeomorph_riemannianExp_comp
    (ContinuousLinearEquiv.refl ℝ (TangentSpace J q)) Metric.isOpen_ball (mapsTo_id _)
  let Ψ : PartialDiffeomorph I J M N ∞ := ΦM.symm.trans ΦN
  have h0_srcM : (0 : TangentSpace J q) ∈ ΦM.source := hΦM_src ▸ Metric.mem_ball_self hr
  have hΦM0 : ΦM 0 = p := by
    rw [hΦM_coe]
    simp [riemannianExp_zero]
  have hp_tgtM : p ∈ ΦM.target := hΦM0 ▸ ΦM.map_source h0_srcM
  have hsymm_p : ΦM.symm p = 0 := by
    rw [← hΦM0]
    exact ΦM.left_inv h0_srcM
  have hp_src : p ∈ Ψ.source := by
    refine ⟨hp_tgtM, ?_⟩
    change ΦM.symm p ∈ ΦN.source
    rw [hsymm_p, hΦN_src]
    exact Metric.mem_ball_self hr
  let U : Opens M := ⟨Ψ.source, Ψ.open_source⟩
  let W : Opens N := ⟨Ψ.target, Ψ.open_target⟩
  refine ⟨U, hp_src, W, ⟨⟨Ψ.toDiffeomorphSourceTarget, fun x u w ↦ ?_⟩⟩⟩
  have hx_src : (x : M) ∈ Ψ.source := x.2
  have hx_tgtM : (x : M) ∈ ΦM.target := hx_src.1
  set v₀ : TangentSpace J q := ΦM.symm (x : M)
  have hv₀_ball : v₀ ∈ Metric.ball (0 : TangentSpace J q) r := by
    rw [← hΦN_src]
    exact hx_src.2
  have hv₀_srcM : v₀ ∈ ΦM.source := hΦM_src ▸ hv₀_ball
  have hv₀_srcN : v₀ ∈ ΦN.source := hΦN_src ▸ hv₀_ball
  have hΦM_diff : MDifferentiableAt 𝓘(ℝ, TangentSpace J q) I ΦM v₀ :=
    (ΦM.contMDiffOn v₀ hv₀_srcM).mdifferentiableWithinAt (by simp) |>.mdifferentiableAt
      (ΦM.open_source.mem_nhds hv₀_srcM)
  have hΦN_diff : MDifferentiableAt 𝓘(ℝ, TangentSpace J q) J ΦN v₀ :=
    (ΦN.contMDiffOn v₀ hv₀_srcN).mdifferentiableWithinAt (by simp) |>.mdifferentiableAt
      (ΦN.open_source.mem_nhds hv₀_srcN)
  have hΦMsymm_diff : MDifferentiableAt I 𝓘(ℝ, TangentSpace J q) ΦM.symm (x : M) :=
    (ΦM.symm.contMDiffOn (x : M) hx_tgtM).mdifferentiableWithinAt (by simp) |>.mdifferentiableAt
      (ΦM.open_target.mem_nhds hx_tgtM)
  have hΨ_eq : Ψ = ΦN ∘ ΦM.symm := rfl
  have hΨ_diff (z : TangentSpace I x) :
      mfderiv I J Ψ.toDiffeomorphSourceTarget x z =
        mfderiv 𝓘(ℝ, TangentSpace J q) J ΦN v₀
          (mfderiv I 𝓘(ℝ, TangentSpace J q) ΦM.symm (x : M) z) := by
    rw [← mfderiv_subtype_val_comp_apply (U := W) (f := Ψ.toDiffeomorphSourceTarget) z]
    have hcomp : (Subtype.val : W → N) ∘ Ψ.toDiffeomorphSourceTarget =
        Ψ ∘ (Subtype.val : U → M) :=
      funext fun y ↦ Ψ.toDiffeomorphSourceTarget_apply_coe y
    rw [hcomp, mfderiv_comp_subtype_val_apply, hΨ_eq]
    exact DFunLike.congr_fun (mfderiv_comp (x : M) hΦN_diff hΦMsymm_diff) z
  have hΦM_inv (z : TangentSpace I x) :
      mfderiv 𝓘(ℝ, TangentSpace J q) I ΦM v₀
          (mfderiv I 𝓘(ℝ, TangentSpace J q) ΦM.symm (x : M) z) =
        z := by
    have hev : ΦM ∘ ΦM.symm =ᶠ[𝓝 (x : M)] id := by
      filter_upwards [ΦM.open_target.mem_nhds hx_tgtM] with y hy
      exact ΦM.right_inv hy
    have hcomp : mfderiv I I (ΦM ∘ ΦM.symm) (x : M) =
        (mfderiv 𝓘(ℝ, TangentSpace J q) I ΦM v₀).comp
          (mfderiv I 𝓘(ℝ, TangentSpace J q) ΦM.symm (x : M)) :=
      mfderiv_comp (x : M) hΦM_diff hΦMsymm_diff
    have hid : mfderiv I I (ΦM ∘ ΦM.symm) (x : M) =
        ContinuousLinearMap.id ℝ (TangentSpace I (x : M)) :=
      ((hasMFDerivAt_id (x : M)).congr_of_eventuallyEq_abuse hev).mfderiv
    have hz := DFunLike.congr_fun (hid.symm.trans hcomp) z
    exact hz.symm
  have hΦM_deriv (y : TangentSpace J q) :
      mfderiv 𝓘(ℝ, TangentSpace J q) I ΦM v₀ y =
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (A v₀) (A y) := by
    have hAdiff : MDifferentiableAt 𝓘(ℝ, TangentSpace J q) 𝓘(ℝ, TangentSpace I p)
        A.toContinuousLinearEquiv v₀ :=
      ((A.toContinuousLinearEquiv :
        TangentSpace J q →L[ℝ] TangentSpace I p).contMDiff (n := ∞)).mdifferentiableAt (by simp)
    have hexp_diff : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p)
        (A.toContinuousLinearEquiv v₀) :=
      (contMDiffAt_riemannianExp (hM.subset_expDomain (hAmaps hv₀_ball))).mdifferentiableAt
        (by simp)
    have hcomp := mfderiv_comp v₀ hexp_diff hAdiff
    have hA_eq : mfderiv 𝓘(ℝ, TangentSpace J q) 𝓘(ℝ, TangentSpace I p)
        (A.toContinuousLinearEquiv : TangentSpace J q → TangentSpace I p) v₀ =
        (A.toContinuousLinearEquiv : TangentSpace J q →L[ℝ] TangentSpace I p) :=
      A.toContinuousLinearEquiv.mfderiv_eq
    have hy_eq : ((mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (A v₀)).comp
        (mfderiv 𝓘(ℝ, TangentSpace J q) 𝓘(ℝ, TangentSpace I p)
          A.toContinuousLinearEquiv v₀)) y =
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (A v₀) (A y) := by
      change (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (A v₀))
        (mfderiv 𝓘(ℝ, TangentSpace J q) 𝓘(ℝ, TangentSpace I p)
          A.toContinuousLinearEquiv v₀ y) = _
      rw [hA_eq]; rfl
    rw [hΦM_coe]
    exact (DFunLike.congr_fun hcomp y).trans hy_eq
  have hΦN_deriv (y : TangentSpace J q) :
      mfderiv 𝓘(ℝ, TangentSpace J q) J ΦN v₀ y =
        mfderiv 𝓘(ℝ, TangentSpace J q) J (riemannianExp J N q) v₀ y := by
    rw [hΦN_coe]; rfl
  have hx_M : (x : M) = riemannianExp I M p (A v₀) := by
    calc (x : M) = ΦM (ΦM.symm (x : M)) := (ΦM.right_inv hx_tgtM).symm
      _ = riemannianExp I M p (A v₀) := by rw [hΦM_coe]; rfl
  have hx_N : (Ψ.toDiffeomorphSourceTarget x : N) = riemannianExp J N q v₀ := by
    rw [Ψ.toDiffeomorphSourceTarget_apply_coe]
    calc Ψ (x : M) = ΦN v₀ := rfl
      _ = riemannianExp J N q v₀ := by rw [hΦN_coe]; rfl
  set u₀ := mfderiv I 𝓘(ℝ, TangentSpace J q) ΦM.symm (x : M) u
  set w₀ := mfderiv I 𝓘(ℝ, TangentSpace J q) ΦM.symm (x : M) w
  have hL_u : tangentSpaceOpenEquiv (I := J) (Ψ.toDiffeomorphSourceTarget x)
        (mfderiv I J Ψ.toDiffeomorphSourceTarget x u) =
      mfderiv 𝓘(ℝ, TangentSpace J q) J (riemannianExp J N q) v₀ u₀ :=
    (tangentSpaceOpenEquiv_apply _ _).trans ((hΨ_diff u).trans (hΦN_deriv u₀))
  have hL_w : tangentSpaceOpenEquiv (I := J) (Ψ.toDiffeomorphSourceTarget x)
        (mfderiv I J Ψ.toDiffeomorphSourceTarget x w) =
      mfderiv 𝓘(ℝ, TangentSpace J q) J (riemannianExp J N q) v₀ w₀ :=
    (tangentSpaceOpenEquiv_apply _ _).trans ((hΨ_diff w).trans (hΦN_deriv w₀))
  have hR_u : tangentSpaceOpenEquiv (I := I) x u =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (A v₀) (A u₀) :=
    (tangentSpaceOpenEquiv_apply _ _).trans ((hΦM_inv u).symm.trans (hΦM_deriv u₀))
  have hR_w : tangentSpaceOpenEquiv (I := I) x w =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (A v₀) (A w₀) :=
    (tangentSpaceOpenEquiv_apply _ _).trans ((hΦM_inv w).symm.trans (hΦM_deriv w₀))
  rw [open_inner (IX := J) W _ hx_N _ _ hL_u hL_w,
    open_inner (IX := I) U x hx_M u w hR_u hR_w]
  exact (hinner v₀ hv₀_ball u₀ w₀).symm

/-- **Theorem 4.2 (constant-curvature `-1` local model isometry)**: a `(2n + 1)`-dimensional
Riemannian manifold of constant sectional curvature `-1` is locally isometric to `ℍ^{2n+1}(-1)`
(`main.tex` line 515). -/
theorem isLocallyIsometricToHypNegOne_of_hasConstantSectionalCurvature
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (-1)) :
    IsLocallyIsometricToHypNegOne n I M := by
  rw [isLocallyIsometricToHypNegOne_def]
  intro p
  obtain ⟨r, hr, hM⟩ := exists_isNormalDomain_ball (I := I) p
  let p₀ : HypNegOneModel n := upperHalfSpaceOrigin (EuclideanSpace ℝ (Fin (2 * n)))
  have hN : IsNormalDomain 𝓘(ℝ, HypNegOneModelVec n) (HypNegOneModel n) p₀
      (Metric.ball 0 r) :=
    isNormalDomain_ball_upperHalfSpace (E := EuclideanSpace ℝ (Fin (2 * n))) hr
  have hfinM : Module.finrank ℝ (TangentSpace I p) = 2 * n + 1 := by
    rw [TauCeti.finrank_tangentSpace, hdim]
  have hfinN : Module.finrank ℝ (TangentSpace 𝓘(ℝ, HypNegOneModelVec n) p₀) = 2 * n + 1 := by
    rw [TauCeti.finrank_tangentSpace,
      (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (2 * n)) × ℝ)).finrank_eq,
      Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  let bM := (stdOrthonormalBasis ℝ (TangentSpace I p)).reindex (finCongr hfinM)
  let bN := (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, HypNegOneModelVec n) p₀)).reindex
    (finCongr hfinN)
  let A : TangentSpace 𝓘(ℝ, HypNegOneModelVec n) p₀ ≃ₗᵢ[ℝ] TangentSpace I p :=
    bN.repr.trans bM.repr.symm
  refine exists_riemannianIsometry_opens_of_isNormalDomain hr hM hN A fun v hv w z ↦ ?_
  have hAv_mem : A v ∈ expDomain I M p :=
    hM.subset_expDomain (by simpa [mem_ball_zero_iff, A.norm_map] using mem_ball_zero_iff.1 hv)
  have hv_mem : v ∈ expDomain 𝓘(ℝ, HypNegOneModelVec n) (HypNegOneModel n) p₀ :=
    hN.subset_expDomain hv
  rw [inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt hAv_mem
      (fun t _ ↦ hK.hasSectionalCurvatureAt _),
    inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt hv_mem
      (fun t _ ↦ UpperHalfSpace.hasConstantSectionalCurvature.hasSectionalCurvatureAt _)]
  simp only [Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id_eq,
    A.inner_map_map, A.norm_map, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]

end NormalBallIsometry

end Papers.arxiv_2005_02322

end
