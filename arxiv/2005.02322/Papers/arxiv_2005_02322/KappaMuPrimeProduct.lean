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

public import Papers.arxiv_2005_02322.KappaMuPrimeRicci
public import Papers.arxiv_2005_02322.ProductModelIsometry

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# `k = -2` Parallel Splitting and Local Product Isometry (`arXiv:2005.02322`)

Formalizes the `k = -2` geometric conclusion of Section 3 (`main.tex` lines 313–319) on
`(2n + 1)`-dimensional `(-2, μ)'`-almost Kenmotsu manifolds with `h' ≠ 0` from Dibakar Dey,
*"Almost Kenmotsu metric as Ricci-Yamabe soliton"* (`arXiv:2005.02322`), under standard Lean
axioms.

## Main declarations
- `Papers.«arxiv-2005.02322».isParallelSubbundle_xi_sup_hPrimePos`,
  `isParallelSubbundle_hPrimeNeg`: parallel subbundles `(ℝ ∙ ξ) ⊔ [1]'` (rank `n + 1`) and
  `[-1]'` (rank `n`) at `k = -2`.
- `Papers.«arxiv-2005.02322».curvatureTensor_xi_sup_hPrimePos`,
  `curvatureTensor_hPrimeNeg_eq_zero`: constant curvature `-4` on `(ℝ ∙ ξ) ⊔ [1]'` and flatness on
  `[-1]'` at `k = -2`.
- `Papers.«arxiv-2005.02322».isLocallyIsometricToHypNegFourProdEuclidean_of_kappa_eq_neg_two`:
  every `(2n + 1)`-dimensional `(-2, μ)'`-almost Kenmotsu manifold with `h' ≠ 0` is locally
  isometric to `ℍ^{n+1}(-4) × ℝ^n`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function InnerProductSpace Manifold Metric
open Module Set TopologicalSpace VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2005_02322

/-! ### 1. Parallel Splitting and Curvature at `k = -2` -/

section ParallelSplittingNegTwo

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma contMDiffAt_inner_tangent
    {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : CMDiffAt ∞ (T% X) x) (hY : CMDiffAt ∞ (T% Y) x) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (X y) (Y y)) x :=
  ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) hX hY

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma contMDiffAt_gramSchmidt_tangent
    {m : ℕ} {W : Fin m → Π y : M, TangentSpace I y} {x : M}
    (hW : ∀ i, CMDiffAt ∞ (T% (W i)) x) (hli : LinearIndependent ℝ (fun i ↦ W i x)) (j : Fin m) :
    CMDiffAt ∞ (T% (fun y ↦ gramSchmidt ℝ (fun i ↦ W i y) j)) x := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hg (i : Fin m) (hi : i < j) := ih i hi
    have hc (i : Fin m) (hi : i < j) :
        ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (gramSchmidt ℝ (fun k ↦ W k y) i) (W j y) /
          inner ℝ (gramSchmidt ℝ (fun k ↦ W k y) i) (gramSchmidt ℝ (fun k ↦ W k y) i)) x :=
      ((contMDiffAt_inner_tangent (hg i hi) (hW j)).div₀
        (contMDiffAt_inner_tangent (hg i hi) (hg i hi))
        (inner_self_ne_zero.mpr (gramSchmidt_ne_zero i hli)))
    have hformula : (fun y ↦ gramSchmidt ℝ (fun i ↦ W i y) j) =
        W j - ∑ i ∈ Finset.Iio j,
          (fun y ↦ inner ℝ (gramSchmidt ℝ (fun k ↦ W k y) i) (W j y) /
            inner ℝ (gramSchmidt ℝ (fun k ↦ W k y) i)
              (gramSchmidt ℝ (fun k ↦ W k y) i)) •
            (fun y ↦ gramSchmidt ℝ (fun k ↦ W k y) i) := by
      funext y
      simp only [Pi.sub_apply, Finset.sum_apply, real_inner_self_eq_norm_sq]
      exact eq_sub_of_add_eq (gramSchmidt_def'' ℝ (fun i ↦ W i y) j).symm
    have hs := (hW j).sub_section (.sum_section fun i hi ↦
      (hc i (Finset.mem_Iio.mp hi)).smul_section (hg i (Finset.mem_Iio.mp hi)))
    refine hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    apply congrArg (TotalSpace.mk' E y)
    simpa only [Pi.sub_apply, Finset.sum_apply] using congrFun hformula y

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma contMDiffAt_gramSchmidtNormed_tangent
    {m : ℕ} {W : Fin m → Π y : M, TangentSpace I y} {x : M}
    (hW : ∀ i, CMDiffAt ∞ (T% (W i)) x) (hli : LinearIndependent ℝ (fun i ↦ W i x)) (j : Fin m) :
    CMDiffAt ∞ (T% (fun y ↦ gramSchmidtNormed ℝ (fun i ↦ W i y) j)) x := by
  have hg := contMDiffAt_gramSchmidt_tangent hW hli j
  have hh := contMDiffAt_inner_tangent hg hg
  have hn : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ ‖gramSchmidt ℝ (fun i ↦ W i y) j‖) x := by
    have hr : ContDiffAt ℝ ∞ Real.sqrt (inner ℝ (gramSchmidt ℝ (fun i ↦ W i x) j)
        (gramSchmidt ℝ (fun i ↦ W i x) j)) :=
      Real.contDiffAt_sqrt (inner_self_ne_zero.mpr (gramSchmidt_ne_zero j hli))
    simpa only [Function.comp_def, ← norm_eq_sqrt_real_inner] using
      hr.comp_contMDiffAt (I := I)
        (f := fun y ↦ inner ℝ (gramSchmidt ℝ (fun i ↦ W i y) j)
          (gramSchmidt ℝ (fun i ↦ W i y) j)) hh
  exact (hn.inv₀ (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero j hli))).smul_section hg

private theorem isParallelSubbundle_of_exists_sections
    (D : ∀ x : M, Submodule ℝ (TangentSpace I x)) (m : ℕ)
    (hfin : ∀ y : M, Module.finrank ℝ (D y) = m)
    (hsec : ∀ x : M, ∃ W : Fin m → Π y : M, TangentSpace I y,
      (∀ i, CMDiff ∞ (T% (W i))) ∧ (∀ y i, W i y ∈ D y) ∧
        Orthonormal ℝ (fun i ↦ W i x) ∧
        (∀ (y : M) (i : Fin m) (w : TangentSpace I y),
          leviCivitaConnection I M (W i) y w ∈ D y)) :
    IsParallelSubbundle I D m := by
  intro x
  obtain ⟨W, hW_sm, hW_mem, hW_orth, hW_cov⟩ := hsec x
  let G : M → ℝ := fun y ↦ (Matrix.gram ℝ (fun i ↦ W i y)).det
  have hG_cont : Continuous G := by
    let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hEntry (i j : Fin m) : Continuous (fun y ↦ inner ℝ (W i y) (W j y)) :=
      continuous_iff_continuousAt.mpr fun y ↦
        (mdifferentiableAt_inner ((hW_sm i).contMDiffAt.mdifferentiableAt (by simp))
          ((hW_sm j).contMDiffAt.mdifferentiableAt (by simp))).continuousAt
    have hMat : Continuous (fun y ↦ Matrix.gram ℝ (fun i ↦ W i y)) :=
      continuous_matrix fun i j ↦ by simpa [Matrix.gram_apply] using hEntry i j
    exact hMat.matrix_det
  let U₀ : Set M := {y : M | G y ≠ 0}
  have hU₀_open : IsOpen U₀ := isOpen_ne.preimage hG_cont
  have hxU₀ : x ∈ U₀ := by
    simpa [U₀, G, Matrix.det_gram_ne_zero_iff_linearIndependent] using hW_orth.linearIndependent
  have hU₀_li : ∀ y ∈ U₀, LinearIndependent ℝ (fun i ↦ W i y) := fun y hy ↦
    (Matrix.det_gram_ne_zero_iff_linearIndependent).1 hy
  obtain ⟨f, hf_tsupp⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) (c := x)).mem_iff.mp
      (hU₀_open.mem_nhds hxU₀)
  let gs : Fin m → Π y : M, TangentSpace I y :=
    fun i y ↦ gramSchmidt ℝ (fun j ↦ W j y) i
  let gsn : Fin m → Π y : M, TangentSpace I y :=
    fun i y ↦ gramSchmidtNormed ℝ (fun j ↦ W j y) i
  let V : Fin m → Π y : M, TangentSpace I y := fun i y ↦ f y • gsn i y
  have hV_sm (i : Fin m) : CMDiff ∞ (T% (V i)) := by
    intro y
    by_cases hy : y ∈ U₀
    · have hgsn : CMDiffAt ∞ (T% (gsn i)) y :=
        contMDiffAt_gramSchmidtNormed_tangent (fun j ↦ (hW_sm j).contMDiffAt) (hU₀_li y hy) i
      exact (f.contMDiffAt.smul_section hgsn).contMDiffWithinAt
    · have hy_supp : y ∉ tsupport f := fun hmem ↦ hy (hf_tsupp.2 hmem)
      have hz : ContMDiffAt I I.tangent ∞
          (T% ((fun _ : M ↦ (0 : ℝ)) • W i)) y :=
        ((contMDiff_const (c := (0 : ℝ))).smul_section (hW_sm i)).contMDiffAt
      refine (hz.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hy_supp] with z hz'
      have hfz : f z = 0 := notMem_support.mp fun hs ↦ hz' (subset_tsupport f hs)
      simp [V, hfz]
  have hgs_mem (y : M) (i : Fin m) : gs i y ∈ D y := by
    have hsp : gs i y ∈ Submodule.span ℝ (Set.range (fun j ↦ W j y)) :=
      Submodule.span_mono (Set.image_subset_range _ _)
        (InnerProductSpace.gramSchmidt_mem_span ℝ (fun j ↦ W j y) (le_refl i))
    exact (Submodule.span_le.2 (Set.range_subset_iff.2 (hW_mem y))) hsp
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOnUniv
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hgs_cov : ∀ (y : M) (_ : y ∈ U₀) (i : Fin m) (w : TangentSpace I y),
      leviCivitaConnection I M (gs i) y w ∈ D y := by
    intro y hy i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro w
      have hc_diff (k : Fin m) (hk : k < i) :
          MDiffAt (fun z ↦ inner ℝ (gs k z) (W i z) / inner ℝ (gs k z) (gs k z)) y := by
        have hgsk : CMDiffAt ∞ (T% (gs k)) y :=
          contMDiffAt_gramSchmidt_tangent (fun j ↦ (hW_sm j).contMDiffAt) (hU₀_li y hy) k
        have hmdk : MDiffAt (T% (gs k)) y := hgsk.mdifferentiableAt (by simp)
        have hmdi : MDiffAt (T% (W i)) y := (hW_sm i).contMDiffAt.mdifferentiableAt (by simp)
        exact (mdifferentiableAt_inner hmdk hmdi).div (mdifferentiableAt_inner hmdk hmdk)
          (inner_self_ne_zero.mpr (gramSchmidt_ne_zero k (hU₀_li y hy)))
      have hterm_diff (k : Fin m) (hk : k < i) :
          MDiffAt (T% ((fun z ↦ inner ℝ (gs k z) (W i z) /
            inner ℝ (gs k z) (gs k z)) • gs k)) y := by
        have hgsk : CMDiffAt ∞ (T% (gs k)) y :=
          contMDiffAt_gramSchmidt_tangent (fun j ↦ (hW_sm j).contMDiffAt) (hU₀_li y hy) k
        exact (hc_diff k hk).smul_section (hgsk.mdifferentiableAt (by simp))
      have hsum_diff :
          MDiffAt (T% (∑ k ∈ Finset.Iio i,
            (fun z ↦ inner ℝ (gs k z) (W i z) / inner ℝ (gs k z) (gs k z)) • gs k)) y := by
        simpa only [Finset.sum_apply] using
          MDifferentiableAt.sum_section (s := Finset.Iio i)
            fun k hk ↦ hterm_diff k (Finset.mem_Iio.1 hk)
      have hformula : gs i = W i - ∑ k ∈ Finset.Iio i,
          (fun z ↦ inner ℝ (gs k z) (W i z) / inner ℝ (gs k z) (gs k z)) • gs k := by
        funext z
        simp only [gs, Pi.sub_apply, Finset.sum_apply, real_inner_self_eq_norm_sq]
        exact eq_sub_of_add_eq (gramSchmidt_def'' ℝ (fun j ↦ W j z) i).symm
      rw [hformula, hcov.sub ((hW_sm i).contMDiffAt.mdifferentiableAt (by simp))
        hsum_diff (mem_univ y), sub_apply]
      refine Submodule.sub_mem (D y) (hW_cov y i w) ?_
      have hsum_val := congrArg (fun L : TangentSpace I y →L[ℝ] TangentSpace I y ↦ L w)
        (TauCeti.Manifold.covariantDerivative_sum (s := Finset.Iio i) hcov (mem_univ y)
          fun k hk ↦ hterm_diff k (Finset.mem_Iio.1 hk))
      simp only [FunLike.coe_sum, Finset.sum_apply] at hsum_val
      rw [hsum_val]
      refine Submodule.sum_mem (D y) fun k hk ↦ ?_
      have hk' := Finset.mem_Iio.1 hk
      have hgsk : CMDiffAt ∞ (T% (gs k)) y :=
        contMDiffAt_gramSchmidt_tangent (fun j ↦ (hW_sm j).contMDiffAt) (hU₀_li y hy) k
      have hlw := congrArg (fun L : TangentSpace I y →L[ℝ] TangentSpace I y ↦ L w)
        (hcov.leibniz (hgsk.mdifferentiableAt (by simp)) (hc_diff k hk'))
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hlw
      rw [hlw]
      exact Submodule.add_mem (D y) (Submodule.smul_mem (D y) _ (ih k hk' w))
        (Submodule.smul_mem (D y) _ (hgs_mem y k))
  have hgsn_cov (y : M) (hy : y ∈ U₀) (i : Fin m) (w : TangentSpace I y) :
      leviCivitaConnection I M (gsn i) y w ∈ D y := by
    have hgsi : CMDiffAt ∞ (T% (gs i)) y :=
      contMDiffAt_gramSchmidt_tangent (fun j ↦ (hW_sm j).contMDiffAt) (hU₀_li y hy) i
    have hgsid : MDiffAt (T% (gs i)) y := hgsi.mdifferentiableAt (by simp)
    have hnorm_diff : MDiffAt (fun z ↦ ‖gs i z‖) y := by
      have hr : DifferentiableAt ℝ Real.sqrt (inner ℝ (gs i y) (gs i y)) :=
        (Real.contDiffAt_sqrt (n := 1)
          (inner_self_ne_zero.mpr (gramSchmidt_ne_zero i (hU₀_li y hy)))).differentiableAt
          one_ne_zero
      simpa only [Function.comp_def, ← norm_eq_sqrt_real_inner] using
        hr.mdifferentiableAt.comp y (mdifferentiableAt_inner hgsid hgsid)
    have hinv_diff : MDiffAt (fun z ↦ ‖gs i z‖⁻¹) y :=
      hnorm_diff.inv (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i (hU₀_li y hy)))
    have heq : gsn i = (fun z ↦ ‖gs i z‖⁻¹) • gs i := by
      funext z
      dsimp only [gsn, gs, gramSchmidtNormed]
      rfl
    rw [heq]
    have hlw := congrArg (fun L : TangentSpace I y →L[ℝ] TangentSpace I y ↦ L w)
      (hcov.leibniz hgsid hinv_diff)
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hlw
    rw [hlw]
    exact Submodule.add_mem (D y) (Submodule.smul_mem (D y) _ (hgs_cov y hy i w))
      (Submodule.smul_mem (D y) _ (hgs_mem y i))
  obtain ⟨U₁, hU₁_sub, hU₁_open, hxU₁⟩ := mem_nhds_iff.1 f.eventuallyEq_one
  refine ⟨U₁ ∩ U₀, V, hU₁_open.inter hU₀_open, ⟨hxU₁, hxU₀⟩, hV_sm, fun y hy ↦ ?_⟩
  have hfy : f y = 1 := hU₁_sub hy.1
  have hVy (i : Fin m) : V i y = gsn i y := by simp [V, hfy]
  have horth : Orthonormal ℝ (fun i ↦ V i y) := by
    simpa only [hVy] using gramSchmidtNormed_orthonormal (hU₀_li y hy.2)
  have hspan : Submodule.span ℝ (Set.range (fun i ↦ V i y)) = D y := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦ ?_)) ?_
    · rw [hVy]
      have hmem : gsn i y ∈ Submodule.span ℝ (Set.range (fun j ↦ gsn j y)) :=
        Submodule.subset_span ⟨i, rfl⟩
      rw [show Set.range (fun j ↦ gsn j y) = Set.range (gramSchmidtNormed ℝ (fun j ↦ W j y)) from
          rfl,
        InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt] at hmem
      exact (Submodule.span_le.2 (Set.range_subset_iff.2 (hW_mem y))) hmem
    · rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin, hfin y]
  refine ⟨horth, hspan, fun i w ↦ ?_⟩
  have hev : V i =ᶠ[𝓝 y] gsn i := by
    filter_upwards [hU₁_open.mem_nhds hy.1] with z hz
    have hfz : f z = 1 := hU₁_sub hz
    dsimp only [V]
    rw [hfz, one_smul]
  have hV_diff : MDiffAt (T% (V i)) y := (hV_sm i).contMDiffAt.mdifferentiableAt (by simp)
  have hgsn_diff : MDiffAt (T% (gsn i)) y :=
    (contMDiffAt_gramSchmidtNormed_tangent (fun j ↦ (hW_sm j).contMDiffAt)
      (hU₀_li y hy.2) i).mdifferentiableAt (by simp)
  rw [hcov.congr_of_eventuallyEq hV_diff hgsn_diff Filter.univ_mem hev]
  exact hgsn_cov y hy.2 i w

private lemma deltaOf_neg_two : deltaOf (-2) = 1 := by
  rw [deltaOf_def]
  norm_num

private lemma covDeriv_hPrimeEigenspace_ξ
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y))
    {σ : ℝ} (hσ : σ ≠ 0) (hYmem : ∀ y : M, Y y ∈ hPrimeEigenspace S σ y) (x : M) :
    leviCivitaConnection I M Y x (S.ξ x) ∈ hPrimeEigenspace S σ x := by
  have hμ : μ = -2 := mu_eq_neg_two_of_hPrime_ne_zero hKM hne
  have h0 : covDerivEndo S.hPrime x (S.ξ x) (Y x) = 0 := by
    rw [hKM.covDerivEndo_hPrime_ξ, hμ]
    norm_num
  have hT : ∀ ⦃Z : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% Z) → CMDiff ∞ (T% fun y ↦ S.hPrime y (Z y)) :=
    fun _ hZ ↦ S.contMDiff_hPrime_apply hZ
  have hYd : MDiffAt (T% Y) x := hY.contMDiffAt.mdifferentiableAt (by simp)
  rw [covDerivEndo_apply hT hYd (S.ξ x)] at h0
  have hfun : (fun y ↦ S.hPrime y (Y y)) = (fun _ : M ↦ σ) • Y := funext fun y ↦
    ((mem_hPrimeEigenspace S σ y (Y y)).mp (hYmem y)).2
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOnUniv
  have hleib := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L (S.ξ x))
    (hcov.leibniz hYd (mdifferentiableAt_const (c := σ)) (mem_univ x))
  rw [mvfderiv_const] at hleib
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, zero_apply, zero_smul,
    add_zero] at hleib
  rw [hfun, hleib, sub_eq_zero] at h0
  exact (mem_hPrimeEigenspace_iff_of_ne_zero hKM.isAlmostKenmotsu hσ x _).mpr h0.symm

private lemma mem_xi_sup_hPrimePos_of_orth_neg
    {S : AlmostContactMetricStructure I M} {μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu (-2) μ) {x : M} {v : TangentSpace I x}
    (hv : ∀ w ∈ hPrimeEigenspace S (-1) x, inner ℝ v w = 0) :
    v ∈ (ℝ ∙ S.ξ x) ⊔ hPrimeEigenspace S 1 x := by
  have hk : (-2 : ℝ) < -1 := by norm_num
  let vPos := hPrimeProjPos S (-2) x v
  let vNeg := hPrimeProjNeg S (-2) x v
  have hvPos : vPos ∈ hPrimeEigenspace S 1 x := by
    simpa only [deltaOf_neg_two] using hPrimeProjPos_mem_hPrimeEigenspace hKM hk x v
  have hvNeg : vNeg ∈ hPrimeEigenspace S (-1) x := by
    simpa only [deltaOf_neg_two] using hPrimeProjNeg_mem_hPrimeEigenspace hKM hk x v
  have hv_dec : v = S.η x v • S.ξ x + vPos + vNeg :=
    eq_smul_ξ_add_hPrimeProjPos_add_hPrimeProjNeg S (-2) x v
  have horth : inner ℝ v vNeg = 0 := hv vNeg hvNeg
  have hvNeg_η : S.η x vNeg = 0 := ((mem_hPrimeEigenspace S (-1) x vNeg).mp hvNeg).1
  have hvPosNeg : inner ℝ vPos vNeg = 0 := by
    simpa only [deltaOf_neg_two] using inner_hPrimeProjPos_hPrimeProjNeg hKM hk x v v
  have hvNeg0 : vNeg = 0 := by
    have hsq : inner ℝ vNeg vNeg = 0 := by
      conv_lhs =>
        rw [show inner ℝ vNeg vNeg = inner ℝ (S.η x v • S.ξ x + vPos + vNeg) vNeg by
          simp only [inner_add_left, real_inner_smul_left, S.inner_ξ_left, hvNeg_η, hvPosNeg,
            mul_zero, zero_add]]
      rw [← hv_dec, horth]
    exact inner_self_eq_zero.mp hsq
  rw [hv_dec, hvNeg0, add_zero]
  exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) hvPos

private lemma mem_hPrimeNeg_of_orth_pos_of_eta_zero
    {S : AlmostContactMetricStructure I M} {μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu (-2) μ) {x : M} {v : TangentSpace I x}
    (hη : S.η x v = 0) (hv : ∀ w ∈ hPrimeEigenspace S 1 x, inner ℝ v w = 0) :
    v ∈ hPrimeEigenspace S (-1) x := by
  have hk : (-2 : ℝ) < -1 := by norm_num
  let vPos := hPrimeProjPos S (-2) x v
  let vNeg := hPrimeProjNeg S (-2) x v
  have hvPos : vPos ∈ hPrimeEigenspace S 1 x := by
    simpa only [deltaOf_neg_two] using hPrimeProjPos_mem_hPrimeEigenspace hKM hk x v
  have hvNeg : vNeg ∈ hPrimeEigenspace S (-1) x := by
    simpa only [deltaOf_neg_two] using hPrimeProjNeg_mem_hPrimeEigenspace hKM hk x v
  have hv_dec : v = vPos + vNeg := by
    have hd := eq_smul_ξ_add_hPrimeProjPos_add_hPrimeProjNeg S (-2) x v
    rwa [hη, zero_smul, zero_add] at hd
  have hvPosNeg : inner ℝ vNeg vPos = 0 := by
    rw [real_inner_comm]
    simpa only [deltaOf_neg_two] using inner_hPrimeProjPos_hPrimeProjNeg hKM hk x v v
  have hvPos0 : vPos = 0 := by
    have hsq : inner ℝ vPos vPos = 0 := by
      conv_lhs =>
        rw [show inner ℝ vPos vPos = inner ℝ (vPos + vNeg) vPos by
          simp only [inner_add_left, hvPosNeg, add_zero]]
      rw [← hv_dec]
      exact hv vPos hvPos
    exact inner_self_eq_zero.mp hsq
  rwa [hv_dec, hvPos0, zero_add]

private lemma finrank_xi_sup_hPrimePos
    {S : AlmostContactMetricStructure I M} {μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu (-2) μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) :
    Module.finrank ℝ ↥((ℝ ∙ S.ξ x) ⊔ hPrimeEigenspace S 1 x) = n + 1 := by
  have hk : (-2 : ℝ) < -1 := by norm_num
  have h1 : Module.finrank ℝ (hPrimeEigenspace S 1 x) = n := by
    have h := finrank_hPrimeEigenspace_pos hKM hk hdim x
    rwa [deltaOf_neg_two] at h
  have hξ_ne : S.ξ x ≠ 0 := by
    intro h0
    have hn := S.norm_ξ x
    rw [h0, norm_zero] at hn
    norm_num at hn
  have h0 : Module.finrank ℝ (ℝ ∙ S.ξ x) = 1 :=
    finrank_span_singleton (K := ℝ) (V := TangentSpace I x) hξ_ne
  have hinf : (ℝ ∙ S.ξ x) ⊓ hPrimeEigenspace S 1 x = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf, Submodule.mem_span_singleton] at hv
    obtain ⟨⟨c, rfl⟩, hv1⟩ := hv
    have hη := ((mem_hPrimeEigenspace S 1 x (c • S.ξ x)).mp hv1).1
    simp only [map_smul, S.η_ξ, smul_eq_mul, mul_one] at hη
    rw [hη, zero_smul, Submodule.mem_bot]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ S.ξ x) (hPrimeEigenspace S 1 x)
  rw [h0, h1, hinf, finrank_bot, add_zero] at hsum
  omega

/-- For a `(2n + 1)`-dimensional `(-2, μ)'`-almost Kenmotsu manifold with `h' ≠ 0`, the subbundle
`(ℝ ∙ ξ) ⊔ [1]'` of rank `n + 1` is parallel (`main.tex` line 318). -/
theorem isParallelSubbundle_xi_sup_hPrimePos
    {S : AlmostContactMetricStructure I M} {μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu (-2) μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0) :
    IsParallelSubbundle I (fun x ↦ (ℝ ∙ S.ξ x) ⊔ hPrimeEigenspace S 1 x) (n + 1) := by
  have hk : (-2 : ℝ) < -1 := by norm_num
  refine isParallelSubbundle_of_exists_sections _ (n + 1) (finrank_xi_sup_hPrimePos hKM hdim) ?_
  intro x
  have hfin1 : Module.finrank ℝ (hPrimeEigenspace S 1 x) = n := by
    have h := finrank_hPrimeEigenspace_pos hKM hk hdim x
    rwa [deltaOf_neg_two] at h
  let b1 : OrthonormalBasis (Fin n) ℝ (hPrimeEigenspace S 1 x) :=
    (stdOrthonormalBasis ℝ (hPrimeEigenspace S 1 x)).reindex (finCongr hfin1)
  let E₁ : Fin n → Π y : M, TangentSpace I y := fun i ↦
    (FiberBundle.exists_contMDiff_section_eq I E ∞ (b1 i : TangentSpace I x)).choose
  have hE₁_sm (i : Fin n) : CMDiff ∞ (T% (E₁ i)) :=
    (FiberBundle.exists_contMDiff_section_eq I E ∞ (b1 i : TangentSpace I x)).choose_spec.1
  have hE₁_x (i : Fin n) : E₁ i x = (b1 i : TangentSpace I x) :=
    (FiberBundle.exists_contMDiff_section_eq I E ∞ (b1 i : TangentSpace I x)).choose_spec.2
  let P₁ : Fin n → Π y : M, TangentSpace I y := fun i y ↦ hPrimeProjPos S (-2) y (E₁ i y)
  have hP₁_sm (i : Fin n) : CMDiff ∞ (T% (P₁ i)) :=
    contMDiff_hPrimeProjPos_apply S (-2) (hE₁_sm i)
  have hP₁_mem (y : M) (i : Fin n) : P₁ i y ∈ hPrimeEigenspace S 1 y := by
    simpa only [deltaOf_neg_two] using hPrimeProjPos_mem_hPrimeEigenspace hKM hk y (E₁ i y)
  have hP₁_x (i : Fin n) : P₁ i x = (b1 i : TangentSpace I x) := by
    dsimp only [P₁]
    rw [hE₁_x i]
    have hb : (b1 i : TangentSpace I x) ∈ hPrimeEigenspace S (deltaOf (-2)) x := by
      rw [deltaOf_neg_two]; exact (b1 i).2
    exact hPrimeProjPos_eq_self hk hb
  let W : Fin (n + 1) → Π y : M, TangentSpace I y := Fin.cases S.ξ P₁
  have hW_sm (i : Fin (n + 1)) : CMDiff ∞ (T% (W i)) :=
    Fin.cases S.contMDiff_ξ hP₁_sm i
  have hW_mem (y : M) (i : Fin (n + 1)) : W i y ∈ (ℝ ∙ S.ξ y) ⊔ hPrimeEigenspace S 1 y := by
    refine Fin.cases (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) (fun j ↦ ?_) i
    exact Submodule.mem_sup_right (hP₁_mem y j)
  have hW_orth : Orthonormal ℝ (fun i ↦ W i x) := by
    rw [orthonormal_iff_ite]
    refine Fin.cases ?_ (fun i ↦ ?_)
    · refine Fin.cases ?_ (fun j ↦ ?_)
      · simp [W]
      · simp [W, hP₁_x j, S.inner_ξ_left, ((mem_hPrimeEigenspace S 1 x _).mp (b1 j).2).1,
          (Fin.succ_ne_zero j).symm]
    · refine Fin.cases ?_ (fun j ↦ ?_)
      · simp [W, hP₁_x i, S.inner_ξ_right, ((mem_hPrimeEigenspace S 1 x _).mp (b1 i).2).1,
          Fin.succ_ne_zero i]
      · simp only [W, Fin.cases_succ, hP₁_x, Fin.succ_inj]
        change inner ℝ (b1 i) (b1 j) = if i = j then 1 else 0
        exact b1.inner_eq_ite i j
  have hW_cov (y : M) (i : Fin (n + 1)) (w : TangentSpace I y) :
      leviCivitaConnection I M (W i) y w ∈ (ℝ ∙ S.ξ y) ⊔ hPrimeEigenspace S 1 y := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · dsimp only [W, Fin.cases_zero]
      rw [hKM.isAlmostKenmotsu.covDeriv_ξ_eq_hPrime]
      have hw_dec := eq_smul_ξ_add_hPrimeProjPos_add_hPrimeProjNeg S (-2) y w
      set wPos := hPrimeProjPos S (-2) y w
      set wNeg := hPrimeProjNeg S (-2) y w
      have hwPos : wPos ∈ hPrimeEigenspace S 1 y := by
        simpa only [deltaOf_neg_two] using hPrimeProjPos_mem_hPrimeEigenspace hKM hk y w
      have hwNeg : wNeg ∈ hPrimeEigenspace S (-1) y := by
        simpa only [deltaOf_neg_two] using hPrimeProjNeg_mem_hPrimeEigenspace hKM hk y w
      have h1 : w - S.η y w • S.ξ y + S.hPrime y w = (2 : ℝ) • wPos := by
        conv_lhs => rw [hw_dec]
        simp only [map_add, map_smul, S.hPrime_ξ, S.η_ξ, smul_eq_mul, mul_one, smul_zero,
          zero_add, add_zero, ((mem_hPrimeEigenspace S 1 y wPos).mp hwPos).1,
          ((mem_hPrimeEigenspace S 1 y wPos).mp hwPos).2,
          ((mem_hPrimeEigenspace S (-1) y wNeg).mp hwNeg).1,
          ((mem_hPrimeEigenspace S (-1) y wNeg).mp hwNeg).2]
        module
      rw [h1]
      exact Submodule.mem_sup_right ((hPrimeEigenspace S 1 y).smul_mem 2 hwPos)
    · dsimp only [W, Fin.cases_succ]
      have hw_dec := eq_smul_ξ_add_hPrimeProjPos_add_hPrimeProjNeg S (-2) y w
      set wPos := hPrimeProjPos S (-2) y w
      set wNeg := hPrimeProjNeg S (-2) y w
      have hwPos : wPos ∈ hPrimeEigenspace S 1 y := by
        simpa only [deltaOf_neg_two] using hPrimeProjPos_mem_hPrimeEigenspace hKM hk y w
      have hwNeg : wNeg ∈ hPrimeEigenspace S (-1) y := by
        simpa only [deltaOf_neg_two] using hPrimeProjNeg_mem_hPrimeEigenspace hKM hk y w
      rw [hw_dec, map_add, map_add, map_smul]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.mem_sup_right
          (covDeriv_hPrimeEigenspace_ξ hKM hne (hP₁_sm j) one_ne_zero (fun z ↦ hP₁_mem z j) y))
      · refine mem_xi_sup_hPrimePos_of_orth_neg hKM fun z hz ↦ ?_
        have hP₁_mem' : ∀ a : M, P₁ j a ∈ hPrimeEigenspace S (deltaOf (-2)) a := fun a ↦ by
          rw [deltaOf_neg_two]; exact hP₁_mem a j
        have hwPos' : wPos ∈ hPrimeEigenspace S (deltaOf (-2)) y := by
          rw [deltaOf_neg_two]; exact hwPos
        have hz' : z ∈ hPrimeEigenspace S (-deltaOf (-2)) y := by
          rw [deltaOf_neg_two]; exact hz
        exact inner_leviCivitaConnection_hPrimePos_hPrimeNeg_eq_zero hKM hne (hP₁_sm j)
          hP₁_mem' hwPos' hz'
      · refine Submodule.mem_sup_right ?_
        have hP₁_mem' : ∀ a : M, P₁ j a ∈ hPrimeEigenspace S (deltaOf (-2)) a := fun a ↦ by
          rw [deltaOf_neg_two]; exact hP₁_mem a j
        have hwNeg' : wNeg ∈ hPrimeEigenspace S (-deltaOf (-2)) y := by
          rw [deltaOf_neg_two]; exact hwNeg
        simpa only [deltaOf_neg_two] using
          leviCivitaConnection_hPrimeNeg_hPrimePos_mem hKM hne (hP₁_sm j) hP₁_mem' hwNeg'
  exact ⟨W, hW_sm, hW_mem, hW_orth, hW_cov⟩

/-- For a `(2n + 1)`-dimensional `(-2, μ)'`-almost Kenmotsu manifold with `h' ≠ 0`, the negative
eigenspace `[-1]'` of rank `n` is a parallel subbundle (`main.tex` line 318). -/
theorem isParallelSubbundle_hPrimeNeg
    {S : AlmostContactMetricStructure I M} {μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu (-2) μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0) :
    IsParallelSubbundle I (fun x ↦ hPrimeEigenspace S (-1) x) n := by
  have hk : (-2 : ℝ) < -1 := by norm_num
  have hfin : ∀ y : M, Module.finrank ℝ (hPrimeEigenspace S (-1) y) = n := fun y ↦ by
    have h := finrank_hPrimeEigenspace_neg hKM hk hdim y
    rwa [deltaOf_neg_two] at h
  refine isParallelSubbundle_of_exists_sections _ n hfin ?_
  intro x
  let b2 : OrthonormalBasis (Fin n) ℝ (hPrimeEigenspace S (-1) x) :=
    (stdOrthonormalBasis ℝ (hPrimeEigenspace S (-1) x)).reindex (finCongr (hfin x))
  let E₂ : Fin n → Π y : M, TangentSpace I y := fun i ↦
    (FiberBundle.exists_contMDiff_section_eq I E ∞ (b2 i : TangentSpace I x)).choose
  have hE₂_sm (i : Fin n) : CMDiff ∞ (T% (E₂ i)) :=
    (FiberBundle.exists_contMDiff_section_eq I E ∞ (b2 i : TangentSpace I x)).choose_spec.1
  have hE₂_x (i : Fin n) : E₂ i x = (b2 i : TangentSpace I x) :=
    (FiberBundle.exists_contMDiff_section_eq I E ∞ (b2 i : TangentSpace I x)).choose_spec.2
  let W : Fin n → Π y : M, TangentSpace I y := fun i y ↦ hPrimeProjNeg S (-2) y (E₂ i y)
  have hW_sm (i : Fin n) : CMDiff ∞ (T% (W i)) :=
    contMDiff_hPrimeProjNeg_apply S (-2) (hE₂_sm i)
  have hW_mem (y : M) (i : Fin n) : W i y ∈ hPrimeEigenspace S (-1) y := by
    simpa only [deltaOf_neg_two] using hPrimeProjNeg_mem_hPrimeEigenspace hKM hk y (E₂ i y)
  have hW_x (i : Fin n) : W i x = (b2 i : TangentSpace I x) := by
    dsimp only [W]
    rw [hE₂_x i]
    have hb : (b2 i : TangentSpace I x) ∈ hPrimeEigenspace S (-deltaOf (-2)) x := by
      rw [deltaOf_neg_two]; exact (b2 i).2
    exact hPrimeProjNeg_eq_self hk hb
  have hW_orth : Orthonormal ℝ (fun i ↦ W i x) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hW_x i, hW_x j]
    exact b2.inner_eq_ite i j
  have hW_cov (y : M) (i : Fin n) (w : TangentSpace I y) :
      leviCivitaConnection I M (W i) y w ∈ hPrimeEigenspace S (-1) y := by
    have hw_dec := eq_smul_ξ_add_hPrimeProjPos_add_hPrimeProjNeg S (-2) y w
    set wPos := hPrimeProjPos S (-2) y w
    set wNeg := hPrimeProjNeg S (-2) y w
    have hwPos : wPos ∈ hPrimeEigenspace S 1 y := by
      simpa only [deltaOf_neg_two] using hPrimeProjPos_mem_hPrimeEigenspace hKM hk y w
    have hwNeg : wNeg ∈ hPrimeEigenspace S (-1) y := by
      simpa only [deltaOf_neg_two] using hPrimeProjNeg_mem_hPrimeEigenspace hKM hk y w
    have hW_mem' : ∀ a : M, W i a ∈ hPrimeEigenspace S (-deltaOf (-2)) a := fun a ↦ by
      rw [deltaOf_neg_two]; exact hW_mem a i
    have hwPos' : wPos ∈ hPrimeEigenspace S (deltaOf (-2)) y := by
      rw [deltaOf_neg_two]; exact hwPos
    have hwNeg' : wNeg ∈ hPrimeEigenspace S (-deltaOf (-2)) y := by
      rw [deltaOf_neg_two]; exact hwNeg
    rw [hw_dec, map_add, map_add, map_smul]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _
        (covDeriv_hPrimeEigenspace_ξ hKM hne (hW_sm i) (by norm_num) (fun z ↦ hW_mem z i) y)
    · simpa only [deltaOf_neg_two] using
        leviCivitaConnection_hPrimePos_hPrimeNeg_mem hKM hne (hW_sm i) hW_mem' hwPos'
    · refine mem_hPrimeNeg_of_orth_pos_of_eta_zero hKM ?_ fun z hz ↦ ?_
      · have hη := eta_leviCivitaConnection_hPrimeNeg hKM hne (hW_sm i) hW_mem' hwNeg'
        rw [deltaOf_neg_two] at hη
        linarith
      · have hz' : z ∈ hPrimeEigenspace S (deltaOf (-2)) y := by
          rw [deltaOf_neg_two]; exact hz
        exact inner_leviCivitaConnection_hPrimeNeg_hPrimePos_eq_zero hKM hne (hW_sm i) hW_mem'
          hwNeg' hz'
  exact ⟨W, hW_sm, hW_mem, hW_orth, hW_cov⟩

/-- On a `(-2, μ)'`-almost Kenmotsu manifold with `h' ≠ 0`, the parallel subbundle `(ℝ ∙ ξ) ⊔ [1]'`
has constant sectional curvature `-4` (`main.tex` line 316). -/
theorem curvatureTensor_xi_sup_hPrimePos
    {S : AlmostContactMetricStructure I M} {μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu (-2) μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    (x : M) {u v w : TangentSpace I x}
    (hu : u ∈ (ℝ ∙ S.ξ x) ⊔ hPrimeEigenspace S 1 x)
    (hv : v ∈ (ℝ ∙ S.ξ x) ⊔ hPrimeEigenspace S 1 x)
    (hw : w ∈ (ℝ ∙ S.ξ x) ⊔ hPrimeEigenspace S 1 x) :
    (leviCivitaConnection I M).curvatureTensor x u v w =
      (-4 : ℝ) • (inner ℝ v w • u - inner ℝ u w • v) := by
  have hdecomp : ∀ {a : TangentSpace I x}, a ∈ (ℝ ∙ S.ξ x) ⊔ hPrimeEigenspace S 1 x →
      a - S.η x a • S.ξ x ∈ hPrimeEigenspace S 1 x := by
    intro a ha
    rw [Submodule.mem_sup] at ha
    obtain ⟨a₀, ha₀, a₁, ha₁, rfl⟩ := ha
    rw [Submodule.mem_span_singleton] at ha₀
    obtain ⟨c, rfl⟩ := ha₀
    have ha₁η : S.η x a₁ = 0 := ((mem_hPrimeEigenspace S 1 x a₁).mp ha₁).1
    have hdiff : c • S.ξ x + a₁ - S.η x (c • S.ξ x + a₁) • S.ξ x = a₁ := by
      simp only [map_add, map_smul, S.η_ξ, ha₁η, smul_eq_mul, mul_one, add_zero]
      module
    rwa [hdiff]
  let u₁ := u - S.η x u • S.ξ x
  let v₁ := v - S.η x v • S.ξ x
  let w₁ := w - S.η x w • S.ξ x
  have hu₁ : u₁ ∈ hPrimeEigenspace S 1 x := hdecomp hu
  have hv₁ : v₁ ∈ hPrimeEigenspace S 1 x := hdecomp hv
  have hw₁ : w₁ ∈ hPrimeEigenspace S 1 x := hdecomp hw
  have hu₁' : u₁ ∈ hPrimeEigenspace S (deltaOf (-2)) x := by rw [deltaOf_neg_two]; exact hu₁
  have hv₁' : v₁ ∈ hPrimeEigenspace S (deltaOf (-2)) x := by rw [deltaOf_neg_two]; exact hv₁
  have hw₁' : w₁ ∈ hPrimeEigenspace S (deltaOf (-2)) x := by rw [deltaOf_neg_two]; exact hw₁
  have hu_eq : u = S.η x u • S.ξ x + u₁ := by simp [u₁]
  have hv_eq : v = S.η x v • S.ξ x + v₁ := by simp [v₁]
  have hw_eq : w = S.η x w • S.ξ x + w₁ := by simp [w₁]
  have hRu : S.hPrime x u = u₁ := by
    conv_lhs => rw [hu_eq]
    rw [map_add, map_smul, S.hPrime_ξ, smul_zero, zero_add,
      ((mem_hPrimeEigenspace S 1 x u₁).mp hu₁).2, one_smul]
  have hRv : S.hPrime x v = v₁ := by
    conv_lhs => rw [hv_eq]
    rw [map_add, map_smul, S.hPrime_ξ, smul_zero, zero_add,
      ((mem_hPrimeEigenspace S 1 x v₁).mp hv₁).2, one_smul]
  have hRξ : (leviCivitaConnection I M).curvatureTensor x u v (S.ξ x) =
      (-4 : ℝ) • (S.η x v • u - S.η x u • v) := by
    rw [curvatureTensor_ξ_eq_neg_two hKM hne, hRu, hRv]
    simp only [u₁, v₁]
    module
  have hRξ_left (z : TangentSpace I x) (hz : z ∈ hPrimeEigenspace S 1 x) :
      (leviCivitaConnection I M).curvatureTensor x (S.ξ x) z w₁ =
        (-4 : ℝ) • (inner ℝ z w₁ • S.ξ x) := by
    rw [curvatureTensor_ξ_left_eq_neg_two hKM hne]
    have hz_h : S.hPrime x z = z := by
      rw [((mem_hPrimeEigenspace S 1 x z).mp hz).2, one_smul]
    have hw₁_η : S.η x w₁ = 0 := ((mem_hPrimeEigenspace S 1 x w₁).mp hw₁).1
    rw [hz_h, hw₁_η, zero_smul, sub_zero]
    module
  have hR_w₁ : (leviCivitaConnection I M).curvatureTensor x u v w₁ =
      (-4 : ℝ) • (inner ℝ v w₁ • u - inner ℝ u w₁ • v) := by
    have h1 : (leviCivitaConnection I M).curvatureTensor x (S.ξ x) (S.ξ x) w₁ = 0 := by
      rw [(leviCivitaConnection I M).curvatureTensor_self x (S.ξ x), LinearMap.zero_apply]
    have h2 : (leviCivitaConnection I M).curvatureTensor x (S.ξ x) v₁ w₁ =
        (-4 : ℝ) • (inner ℝ v₁ w₁ • S.ξ x) := hRξ_left v₁ hv₁
    have h3 : (leviCivitaConnection I M).curvatureTensor x u₁ (S.ξ x) w₁ =
        (4 : ℝ) • (inner ℝ u₁ w₁ • S.ξ x) := by
      rw [(leviCivitaConnection I M).curvatureTensor_antisymm x u₁ (S.ξ x), LinearMap.neg_apply,
        hRξ_left u₁ hu₁]
      module
    have h4 : (leviCivitaConnection I M).curvatureTensor x u₁ v₁ w₁ =
        (-4 : ℝ) • (inner ℝ v₁ w₁ • u₁ - inner ℝ u₁ w₁ • v₁) := by
      rw [curvatureTensor_hPrimePos hKM hne hu₁' hv₁' hw₁', deltaOf_neg_two]
      norm_num
    have huw : inner ℝ u w₁ = inner ℝ u₁ w₁ := by
      rw [hu_eq, inner_add_left, real_inner_smul_left, S.inner_ξ_left,
        ((mem_hPrimeEigenspace S 1 x w₁).mp hw₁).1, mul_zero, zero_add]
    have hvw : inner ℝ v w₁ = inner ℝ v₁ w₁ := by
      rw [hv_eq, inner_add_left, real_inner_smul_left, S.inner_ξ_left,
        ((mem_hPrimeEigenspace S 1 x w₁).mp hw₁).1, mul_zero, zero_add]
    conv_lhs => rw [hu_eq, hv_eq]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h1, h2, h3, h4]
    rw [huw, hvw]
    conv_rhs => rw [hu_eq, hv_eq]
    module
  conv_lhs => rw [hw_eq, map_add, map_smul, hRξ, hR_w₁]
  have huw : inner ℝ u w = S.η x u * S.η x w + inner ℝ u w₁ := by
    conv_lhs => rw [hw_eq]
    rw [inner_add_right, real_inner_smul_right, S.inner_ξ_right, mul_comm]
  have hvw : inner ℝ v w = S.η x v * S.η x w + inner ℝ v w₁ := by
    conv_lhs => rw [hw_eq]
    rw [inner_add_right, real_inner_smul_right, S.inner_ξ_right, mul_comm]
  rw [huw, hvw]
  module

/-- On a `(-2, μ)'`-almost Kenmotsu manifold with `h' ≠ 0`, the parallel subbundle `[-1]'` is flat
(`main.tex` line 315). -/
theorem curvatureTensor_hPrimeNeg_eq_zero
    {S : AlmostContactMetricStructure I M} {μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu (-2) μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    (x : M) {u v w : TangentSpace I x}
    (hu : u ∈ hPrimeEigenspace S (-1) x)
    (hv : v ∈ hPrimeEigenspace S (-1) x)
    (hw : w ∈ hPrimeEigenspace S (-1) x) :
    (leviCivitaConnection I M).curvatureTensor x u v w = 0 := by
  have hu' : u ∈ hPrimeEigenspace S (-deltaOf (-2)) x := by rw [deltaOf_neg_two]; exact hu
  have hv' : v ∈ hPrimeEigenspace S (-deltaOf (-2)) x := by rw [deltaOf_neg_two]; exact hv
  have hw' : w ∈ hPrimeEigenspace S (-deltaOf (-2)) x := by rw [deltaOf_neg_two]; exact hw
  rw [curvatureTensor_hPrimeNeg hKM hne hu' hv' hw', deltaOf_neg_two]
  norm_num

/-! ### 2. Main `k = -2` Local Product Isometry (`ℍ^{n+1}(-4) × ℝ^n`) -/

/-- **Section 3 (`k = -2`) local product isometry** (`main.tex` lines 313–319): any
`(2n + 1)`-dimensional `(-2, μ)'`-almost Kenmotsu manifold with `h' ≠ 0` is locally isometric to
`ℍ^{n+1}(-4) × ℝ^n`. -/
theorem isLocallyIsometricToHypNegFourProdEuclidean_of_kappa_eq_neg_two
    [I.Boundaryless] {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hk : k = -2) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0) :
    IsLocallyIsometricToHypNegFourProdEuclidean n I M := by
  subst hk
  have hklt : (-2 : ℝ) < -1 := by norm_num
  refine isLocallyIsometricToHypNegFourProdEuclidean_of_parallelSplitting
    (fun x ↦ (ℝ ∙ S.ξ x) ⊔ hPrimeEigenspace S 1 x) (fun x ↦ hPrimeEigenspace S (-1) x)
    (isParallelSubbundle_xi_sup_hPrimePos hKM hdim hne)
    (isParallelSubbundle_hPrimeNeg hKM hdim hne) ?_ ?_
    (fun x {u v w} hu hv hw ↦ curvatureTensor_xi_sup_hPrimePos hKM hne x hu hv hw)
    (fun x {u v w} hu hv hw ↦ curvatureTensor_hPrimeNeg_eq_zero hKM hne x hu hv hw)
  · intro x u v hu hv
    rw [Submodule.mem_sup] at hu
    obtain ⟨u₀, hu₀, u₁, hu₁, rfl⟩ := hu
    rw [Submodule.mem_span_singleton] at hu₀
    obtain ⟨c, rfl⟩ := hu₀
    rw [inner_add_left, real_inner_smul_left, S.inner_ξ_left,
      ((mem_hPrimeEigenspace S (-1) x v).mp hv).1, mul_zero, zero_add]
    have hu₁' : u₁ ∈ hPrimeEigenspace S (deltaOf (-2)) x := by rw [deltaOf_neg_two]; exact hu₁
    have hv' : v ∈ hPrimeEigenspace S (-deltaOf (-2)) x := by rw [deltaOf_neg_two]; exact hv
    exact inner_eq_zero_of_mem_hPrimeEigenspace_pos_neg hKM hklt hu₁' hv'
  · intro x
    rw [Submodule.eq_top_iff']
    intro u
    have hu_dec := eq_smul_ξ_add_hPrimeProjPos_add_hPrimeProjNeg S (-2) x u
    have hu₁ : hPrimeProjPos S (-2) x u ∈ hPrimeEigenspace S 1 x := by
      simpa only [deltaOf_neg_two] using hPrimeProjPos_mem_hPrimeEigenspace hKM hklt x u
    have hu₂ : hPrimeProjNeg S (-2) x u ∈ hPrimeEigenspace S (-1) x := by
      simpa only [deltaOf_neg_two] using hPrimeProjNeg_mem_hPrimeEigenspace hKM hklt x u
    refine Submodule.mem_sup.2 ⟨S.η x u • S.ξ x + hPrimeProjPos S (-2) x u,
      Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) hu₁,
      hPrimeProjNeg S (-2) x u, hu₂, hu_dec.symm⟩

end ParallelSplittingNegTwo

end Papers.arxiv_2005_02322

end
