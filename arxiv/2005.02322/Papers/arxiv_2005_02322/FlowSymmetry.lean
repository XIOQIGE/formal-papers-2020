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

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.LinearAlgebra.Dimension.Free
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Flow Symmetry Characterization of Vanishing Lie Derivative (`arXiv:2005.02322`, Remark 3.8)

Formalizes **Remark 3.8** (`main.tex` lines 442–444) of Dibakar Dey, *"Almost Kenmotsu metric as
Ricci-Yamabe soliton"* (`arXiv:2005.02322`), under standard Lean axioms: for any smooth vector
field `V` and smooth `(1, 1)`-tensor field `T` on a boundaryless smooth Riemannian manifold `M`,
`𝓛_V T = 0` if and only if the local maximal flow `flowOf V t` is a symmetric transformation for
`T` (`IsFlowSymmetricEndo V T`), without assuming completeness of `V`.

## Main declarations
- `Papers.«arxiv-2005.02322».lieDerivEndo_eq_zero_of_isFlowSymmetricEndo`: local flow symmetry
  implies `𝓛_V T = 0`.
- `Papers.«arxiv-2005.02322».isFlowSymmetricEndo_of_lieDerivEndo_eq_zero`: `𝓛_V T = 0` implies
  local flow symmetry along every maximal flow interval.
- `Papers.«arxiv-2005.02322».isFlowSymmetricEndo_iff_lieDerivEndo_eq_zero`: the full Remark 3.8
  equivalence.
-/

public section

open Bundle FiberBundle Filter Function Manifold Set TopologicalSpace VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2005_02322

section FlowCalculusHelpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

private lemma mdifferentiableAt_flowOf_space
    {V : Π x : M, TangentSpace I x} (hV : CMDiff 1 (T% V))
    {t : ℝ} {x : M} (ht : (t, x) ∈ flowDomain V) :
    MDifferentiableAt I I (flowOf V t) x :=
  (contMDiffAt_flowOf_comp le_rfl hV contMDiffAt_const contMDiffAt_id ht).mdifferentiableAt
    one_ne_zero

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
private lemma mfderiv_flowOf_zero (V : Π x : M, TangentSpace I x) (x : M) :
    mfderiv I I (flowOf V 0) x = ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  rw [show flowOf V 0 = id from funext (flowOf_zero V), mfderiv_id]

private lemma flowOf_neg_comp_flowOf_eventuallyEq
    {V : Π x : M, TangentSpace I x} (hV : CMDiff 1 (T% V))
    {t : ℝ} {x : M} (ht : (t, x) ∈ flowDomain V) :
    flowOf V (-t) ∘ flowOf V t =ᶠ[𝓝 x] id := by
  have ht' : ∀ᶠ z in 𝓝 x, (t, z) ∈ flowDomain V :=
    ((isOpen_flowDomain hV).preimage (continuous_const.prodMk continuous_id)).mem_nhds ht
  filter_upwards [ht'] with z hz
  exact flowOf_neg_flowOf hV hz

private lemma mfderiv_flowOf_neg_comp_mfderiv_flowOf
    {V : Π x : M, TangentSpace I x} (hV : CMDiff 1 (T% V))
    {t : ℝ} {x : M} (ht : (t, x) ∈ flowDomain V) :
    (mfderiv I I (flowOf V (-t)) (flowOf V t x)).comp (mfderiv I I (flowOf V t) x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  have h1 := mdifferentiableAt_flowOf_space hV ht
  have h2 := mdifferentiableAt_flowOf_space hV (neg_mem_flowDomain_flowOf hV ht)
  have hid := (hasMFDerivAt_id (I := I) x).congr_of_eventuallyEq_abuse
    (flowOf_neg_comp_flowOf_eventuallyEq hV ht)
  rw [← mfderiv_comp x h2 h1, hid.mfderiv]

private lemma mfderiv_flowOf_comp_mfderiv_flowOf_neg
    {V : Π x : M, TangentSpace I x} (hV : CMDiff 1 (T% V))
    {t : ℝ} {x : M} (ht : (t, x) ∈ flowDomain V) :
    (mfderiv I I (flowOf V t) x).comp (mfderiv I I (flowOf V (-t)) (flowOf V t x)) =
      ContinuousLinearMap.id ℝ (TangentSpace I (flowOf V t x)) := by
  have h := mfderiv_flowOf_neg_comp_mfderiv_flowOf hV (neg_mem_flowDomain_flowOf hV ht)
  have h1 : @Eq (E →L[ℝ] E)
      (mfderiv I I (flowOf V (- -t)) (flowOf V (-t) (flowOf V t x)))
      (mfderiv I I (flowOf V t) x) :=
    (mfderiv_congr (by rw [neg_neg])).trans (mfderiv_congr_point (flowOf_neg_flowOf hV ht))
  exact (congrArg
    (fun L : E →L[ℝ] E ↦ L.comp (mfderiv I I (flowOf V (-t)) (flowOf V t x))) h1.symm).trans h

private lemma mfderiv_flowOf_add_of_mem
    {V : Π x : M, TangentSpace I x} (hV : CMDiff 1 (T% V))
    {s h : ℝ} {x : M} (hs : (s, x) ∈ flowDomain V)
    (hh : (h, flowOf V s x) ∈ flowDomain V) :
    mfderiv I I (flowOf V (s + h)) x =
      (mfderiv I I (flowOf V h) (flowOf V s x)).comp (mfderiv I I (flowOf V s) x) := by
  have hopen := isOpen_flowDomain hV
  have h1 : MDifferentiableAt I I (flowOf V s) x := mdifferentiableAt_flowOf_space hV hs
  have h2 : MDifferentiableAt I I (flowOf V h) (flowOf V s x) :=
    mdifferentiableAt_flowOf_space hV hh
  have hs_nhds : ∀ᶠ z in 𝓝 x, (s, z) ∈ flowDomain V :=
    (hopen.preimage (continuous_const.prodMk continuous_id)).mem_nhds hs
  have hh_nhds : ∀ᶠ z in 𝓝 x, (h, flowOf V s z) ∈ flowDomain V :=
    (continuousAt_const.prodMk h1.continuousAt).preimage_mem_nhds (hopen.mem_nhds hh)
  have heq : flowOf V (s + h) =ᶠ[𝓝 x] flowOf V h ∘ flowOf V s := by
    filter_upwards [hs_nhds, hh_nhds] with z hzs hzh
    exact (flowOf_add hV hzs hzh).2.symm
  exact ((h2.hasMFDerivAt.comp x h1.hasMFDerivAt).congr_of_eventuallyEq_abuse heq).mfderiv

private lemma mfderiv_flowOf_neg_add_of_mem
    {V : Π x : M, TangentSpace I x} (hV : CMDiff 1 (T% V))
    {s h : ℝ} {x : M} (hs : (s, x) ∈ flowDomain V)
    (hh : (h, flowOf V s x) ∈ flowDomain V) :
    mfderiv I I (flowOf V (-(s + h))) (flowOf V (s + h) x) =
      (mfderiv I I (flowOf V (-s)) (flowOf V s x)).comp
        (mfderiv I I (flowOf V (-h)) (flowOf V (s + h) x)) := by
  have hopen := isOpen_flowDomain hV
  set y := flowOf V s x
  set z := flowOf V (s + h) x
  have hzy : z = flowOf V h y := (flowOf_add hV hs hh).2.symm
  have h_nh : (-h, z) ∈ flowDomain V := by
    rw [hzy]
    exact neg_mem_flowDomain_flowOf hV hh
  have h_ns : (-s, y) ∈ flowDomain V := neg_mem_flowDomain_flowOf hV hs
  have h_neg_h_y : flowOf V (-h) z = y := by
    rw [hzy]
    exact flowOf_neg_flowOf hV hh
  have h1 : MDifferentiableAt I I (flowOf V (-h)) z := mdifferentiableAt_flowOf_space hV h_nh
  have h2 : MDifferentiableAt I I (flowOf V (-s)) (flowOf V (-h) z) := by
    rw [h_neg_h_y]
    exact mdifferentiableAt_flowOf_space hV h_ns
  have hnh_nhds : ∀ᶠ w in 𝓝 z, (-h, w) ∈ flowDomain V :=
    (hopen.preimage (continuous_const.prodMk continuous_id)).mem_nhds h_nh
  have hns_nhds : ∀ᶠ w in 𝓝 z, (-s, flowOf V (-h) w) ∈ flowDomain V :=
    (continuousAt_const.prodMk h1.continuousAt).preimage_mem_nhds
      (hopen.mem_nhds (by rwa [h_neg_h_y]))
  have heq : flowOf V (-(s + h)) =ᶠ[𝓝 z] flowOf V (-s) ∘ flowOf V (-h) := by
    filter_upwards [hnh_nhds, hns_nhds] with w hwh hws
    have hadd := (flowOf_add hV hwh hws).2
    rw [show -h + -s = -(s + h) by ring] at hadd
    exact hadd.symm
  have hm := ((h2.hasMFDerivAt.comp z h1.hasMFDerivAt).congr_of_eventuallyEq_abuse heq).mfderiv
  have hcongr : @Eq (E →L[ℝ] E) (mfderiv I I (flowOf V (-s)) (flowOf V (-h) z))
      (mfderiv I I (flowOf V (-s)) y) := mfderiv_congr_point h_neg_h_y
  exact hm.trans (congrArg (fun L : E →L[ℝ] E ↦ L.comp (mfderiv I I (flowOf V (-h)) z)) hcongr)

private lemma hasDerivAt_mfderiv_flowOf_neg_apply
    {V W : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hW : CMDiff ∞ (T% W)) (y : M) :
    HasDerivAt (F := E)
      (fun h : ℝ ↦ (mfderiv I I (flowOf V (-h)) (flowOf V h y) (W (flowOf V h y)) : E))
      (mlieBracket I V W y) 0 := by
  have hV1 : CMDiff 1 (T% V) := hV.of_le (by simp)
  have hV2 : CMDiff (2 : ℕ∞) (T% V) := hV.of_le (by simp)
  let e := extChartAt I y
  let z₀ : E := e y
  let G : ℝ → E → E := fun h z ↦ e (flowOf V h (e.symm z))
  let V' : E → E := VectorField.mpullback 𝓘(ℝ, E) I e.symm V
  let W' : E → E := VectorField.mpullback 𝓘(ℝ, E) I e.symm W
  have hy_dom : ((0 : ℝ), y) ∈ flowDomain V := mem_flowDomain_zero hV1 y
  have hGsmooth : ContDiffAt ℝ 2 (uncurry G) (0, z₀) := by
    have hflow := (contMDiffOn_flowOf (n := 2) (by norm_num) hV2).contMDiffAt
      ((isOpen_flowDomain hV1).mem_nhds hy_dom)
    have hcomp : ContMDiffAt (𝓘(ℝ).prod I) I 2 (uncurry (flowOf V)) (0, y) := hflow
    exact TauCeti.Manifold.contDiffAt_extChartAt_family (flowOf_zero V y) hcomp
  have hG0_nhds : G 0 =ᶠ[𝓝 z₀] id :=
    TauCeti.Manifold.eventuallyEq_extChartAt_family_of_eq_id
      (Eventually.of_forall (flowOf_zero V))
  have hG0_fderiv : fderiv ℝ (G 0) z₀ = ContinuousLinearMap.id ℝ E := by
    rw [hG0_nhds.fderiv_eq, fderiv_id]
  have hvel : ∀ᶠ x in 𝓝 y, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ flowOf V u x) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V (flowOf V 0 x))) := by
    filter_upwards with x
    have hopen : {s | (s, x) ∈ flowDomain V} ∈ 𝓝 (0 : ℝ) :=
      ((isOpen_flowDomain hV1).preimage (continuous_id.prodMk continuous_const)).mem_nhds
        (mem_flowDomain_zero hV1 x)
    exact ((isMIntegralCurveOn_flowOf hV1 x).isMIntegralCurveAt hopen).hasMFDerivAt
  have hvel' : ∀ᶠ z in 𝓝 z₀, HasDerivAt (fun h ↦ G h z) (V' z) 0 := by
    have h := TauCeti.eventually_hasDerivAt_extChartAt_family
      (Eventually.of_forall (flowOf_zero V)) hvel
    simpa only [I.range_eq_univ, VectorField.mpullbackWithin_univ] using h
  have hA : HasDerivAt (fun h ↦ fderiv ℝ (G h) z₀) (fderiv ℝ V' z₀) 0 :=
    ContDiffAt.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt (G := uncurry G)
      (by simpa only [minSmoothness_of_isRCLikeNormedField] using hGsmooth) hvel'
  have hW'_diff : DifferentiableAt ℝ W' z₀ := by
    have hWd := ((hW.contMDiffAt (x := y)).mdifferentiableAt (by simp)).mdifferentiableWithinAt
      (s := univ)
    have h := hWd.differentiableWithinAt_mpullbackWithin_extChartAt_symm
    simp only [preimage_univ, I.range_eq_univ, univ_inter, VectorField.mpullbackWithin_univ] at h
    exact differentiableWithinAt_univ.mp h
  have hG0_z0 : G 0 z₀ = z₀ := by simp [G, z₀, e]
  have hw : HasDerivAt (fun h ↦ W' (G h z₀)) (fderiv ℝ W' z₀ (V' z₀)) 0 := by
    have hW'_diff' : DifferentiableAt ℝ W' (G 0 z₀) := by rwa [hG0_z0]
    have hw0 := hW'_diff'.hasFDerivAt.comp_hasDerivAt 0 hvel'.self_of_nhds
    rw [hG0_z0] at hw0
    exact hw0
  have hid_inv : (ContinuousLinearMap.id ℝ E).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
  have hderiv_coord : HasDerivAt (fun h ↦ (fderiv ℝ (G h) z₀).inverse (W' (G h z₀)))
      (fderiv ℝ W' z₀ (V' z₀) - fderiv ℝ V' z₀ (W' z₀)) 0 := by
    have h := HasDerivAt.clm_inverse_apply_of_completeSpace hA
      (by rw [hG0_fderiv]; exact hid_inv) hw
    simpa only [hG0_fderiv, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply,
      hG0_z0] using h
  have heq : (fun h ↦ (fderiv ℝ (G h) z₀).inverse (W' (G h z₀))) =ᶠ[𝓝 (0 : ℝ)]
      (fun h : ℝ ↦ (mfderiv I I (flowOf V (-h)) (flowOf V h y) (W (flowOf V h y)) : E)) := by
    have h_dom : ∀ᶠ h in 𝓝 (0 : ℝ), (h, y) ∈ flowDomain V :=
      ((isOpen_flowDomain hV1).preimage (continuous_id.prodMk continuous_const)).mem_nhds hy_dom
    have h_src : ∀ᶠ h in 𝓝 (0 : ℝ), flowOf V h y ∈ e.source := by
      have hcont : ContinuousAt (fun h ↦ flowOf V h y) 0 :=
        (mdifferentiableAt_flowOf hV1 hy_dom).continuousAt
      exact hcont.preimage_mem_nhds
        (by rw [flowOf_zero]; exact extChartAt_source_mem_nhds (I := I) y)
    filter_upwards [h_dom, h_src] with h hh_dom hh_src
    set yh := flowOf V h y
    set wh := e yh
    have hnh_dom : (-h, yh) ∈ flowDomain V := neg_mem_flowDomain_flowOf hV1 hh_dom
    have h_back : flowOf V (-h) yh = y := flowOf_neg_flowOf hV1 hh_dom
    have hwh_eq : G h z₀ = wh := by simp [G, z₀, yh, wh, e]
    have hy_src : y ∈ e.source := mem_extChartAt_source (I := I) y
    have hwh_tgt : wh ∈ e.target := e.map_source hh_src
    have hz0_tgt : z₀ ∈ e.target := mem_extChartAt_target (I := I) y
    have he_symm_z0 : MDifferentiableAt 𝓘(ℝ, E) I e.symm z₀ := by
      have h := mdifferentiableWithinAt_extChartAt_symm hz0_tgt
      rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at h
    have he_symm_wh : MDifferentiableAt 𝓘(ℝ, E) I e.symm wh := by
      have h := mdifferentiableWithinAt_extChartAt_symm hwh_tgt
      rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at h
    have he_y : MDifferentiableAt I 𝓘(ℝ, E) e y :=
      mdifferentiableAt_extChartAt (I := I) (by rwa [extChartAt_source (I := I)] at hy_src)
    have he_yh : MDifferentiableAt I 𝓘(ℝ, E) e yh :=
      mdifferentiableAt_extChartAt (I := I) (by rwa [extChartAt_source (I := I)] at hh_src)
    have hf_pos : MDifferentiableAt I I (flowOf V h) y :=
      mdifferentiableAt_flowOf_space hV1 hh_dom
    have hf_neg : MDifferentiableAt I I (flowOf V (-h)) yh :=
      mdifferentiableAt_flowOf_space hV1 hnh_dom
    have hGh_diff : DifferentiableAt ℝ (G h) z₀ :=
      mdifferentiableAt_iff_differentiableAt.mp
        (MDifferentiableAt.comp_of_eq z₀ he_yh
          (MDifferentiableAt.comp_of_eq z₀ hf_pos he_symm_z0 (extChartAt_to_inv (I := I) y))
          (congrArg (flowOf V h) (extChartAt_to_inv (I := I) y)))
    have hGnh_diff : DifferentiableAt ℝ (G (-h)) wh :=
      mdifferentiableAt_iff_differentiableAt.mp
        (MDifferentiableAt.comp_of_eq wh he_y
          (MDifferentiableAt.comp_of_eq wh hf_neg he_symm_wh (e.left_inv hh_src))
          (by rw [e.left_inv hh_src, h_back]))
    have h_open := isOpen_flowDomain hV1
    have hcomp_L : G (-h) ∘ G h =ᶠ[𝓝 z₀] id := by
      have h1 : ∀ᶠ z in 𝓝 z₀, z ∈ e.target := extChartAt_target_mem_nhds (I := I) y
      have h2 : ∀ᶠ z in 𝓝 z₀, (h, e.symm z) ∈ flowDomain V :=
        (continuousAt_const.prodMk (continuousAt_extChartAt_symm (I := I) y)).preimage_mem_nhds
          (h_open.mem_nhds (by rwa [extChartAt_to_inv (I := I)]))
      have h3 : ∀ᶠ z in 𝓝 z₀, flowOf V h (e.symm z) ∈ e.source :=
        (hf_pos.continuousAt.comp_of_eq (continuousAt_extChartAt_symm (I := I) y)
          (extChartAt_to_inv (I := I) y)).preimage_mem_nhds
            (by rw [comp_apply, extChartAt_to_inv (I := I)]
                exact extChartAt_source_mem_nhds' (I := I) hh_src)
      filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
      simp only [comp_apply, id_eq, G]
      rw [e.left_inv hz3, flowOf_neg_flowOf hV1 hz2, e.right_inv hz1]
    have hcomp_R : G h ∘ G (-h) =ᶠ[𝓝 wh] id := by
      have h1 : ∀ᶠ w in 𝓝 wh, w ∈ e.target :=
        (isOpen_extChartAt_target (I := I) y).mem_nhds hwh_tgt
      have h_esymm_cont : ContinuousAt e.symm wh :=
        (continuousAt_extChartAt_symm'' (I := I) hwh_tgt)
      have h2 : ∀ᶠ w in 𝓝 wh, (-h, e.symm w) ∈ flowDomain V :=
        (continuousAt_const.prodMk h_esymm_cont).preimage_mem_nhds
          (h_open.mem_nhds (by rwa [e.left_inv hh_src]))
      have h3 : ∀ᶠ w in 𝓝 wh, flowOf V (-h) (e.symm w) ∈ e.source :=
        (hf_neg.continuousAt.comp_of_eq h_esymm_cont (e.left_inv hh_src)).preimage_mem_nhds
          (by rw [Function.comp_apply, e.left_inv hh_src, h_back]
              exact extChartAt_source_mem_nhds (I := I) y)
      filter_upwards [h1, h2, h3] with w hw1 hw2 hw3
      simp only [comp_apply, id_eq, G]
      rw [e.left_inv hw3]
      have hback_w := flowOf_neg_flowOf hV1 hw2
      rw [neg_neg] at hback_w
      rw [hback_w, e.right_inv hw1]
    have hz0_eq : G (-h) wh = z₀ := by
      dsimp only [G, z₀, wh]
      rw [e.left_inv hh_src, h_back]
    have h_inv_L : (fderiv ℝ (G (-h)) wh).comp (fderiv ℝ (G h) z₀) =
        ContinuousLinearMap.id ℝ E := by
      have hGnh_diff' : DifferentiableAt ℝ (G (-h)) (G h z₀) := hwh_eq.symm ▸ hGnh_diff
      rw [← hwh_eq, ← fderiv_comp z₀ hGnh_diff' hGh_diff, hcomp_L.fderiv_eq, fderiv_id]
    have h_inv_R : (fderiv ℝ (G h) z₀).comp (fderiv ℝ (G (-h)) wh) =
        ContinuousLinearMap.id ℝ E := by
      have hGh_diff' : DifferentiableAt ℝ (G h) (G (-h) wh) := hz0_eq.symm ▸ hGh_diff
      rw [← hz0_eq, ← fderiv_comp wh hGh_diff' hGnh_diff, hcomp_R.fderiv_eq, fderiv_id]
    have h_inv_eq : (fderiv ℝ (G h) z₀).inverse = fderiv ℝ (G (-h)) wh :=
      ContinuousLinearMap.inverse_eq h_inv_R h_inv_L
    have he_esymm_wh : MDifferentiableAt I 𝓘(ℝ, E) e (e.symm wh) := by
      rw [e.left_inv hh_src]
      exact he_yh
    have h_ee_symm : e ∘ e.symm =ᶠ[𝓝 wh] id := by
      filter_upwards [(isOpen_extChartAt_target (I := I) y).mem_nhds hwh_tgt] with _ hw
      exact e.right_inv hw
    have h_esymm_e : e.symm ∘ e =ᶠ[𝓝 (e.symm wh)] id := by
      rw [e.left_inv hh_src]
      filter_upwards [extChartAt_source_mem_nhds' (I := I) hh_src] with _ hz
      exact e.left_inv hz
    have h_RL : (mfderiv I 𝓘(ℝ, E) e (e.symm wh)).comp (mfderiv 𝓘(ℝ, E) I e.symm wh) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) wh) := by
      have hid :=
        ((hasMFDerivAt_id (I := 𝓘(ℝ, E)) wh).congr_of_eventuallyEq_abuse h_ee_symm).mfderiv
      rw [← mfderiv_comp_of_eq he_esymm_wh he_symm_wh rfl, hid]
    have h_LR : (mfderiv 𝓘(ℝ, E) I e.symm wh).comp (mfderiv I 𝓘(ℝ, E) e (e.symm wh)) =
        ContinuousLinearMap.id ℝ (TangentSpace I (e.symm wh)) := by
      have hid := ((hasMFDerivAt_id (I := I) (e.symm wh)).congr_of_eventuallyEq_abuse
        h_esymm_e).mfderiv
      have he_symm_e_wh : MDifferentiableAt 𝓘(ℝ, E) I e.symm (e (e.symm wh)) := by
        rw [e.right_inv hwh_tgt]
        exact he_symm_wh
      have hm := mfderiv_comp_of_eq he_symm_e_wh he_esymm_wh rfl
      have hcongr : @Eq (E →L[ℝ] E) (mfderiv 𝓘(ℝ, E) I e.symm (e (e.symm wh)))
          (mfderiv 𝓘(ℝ, E) I e.symm wh) :=
        mfderiv_congr_point (e.right_inv hwh_tgt)
      exact (congrArg (fun L : E →L[ℝ] E ↦ L.comp (mfderiv I 𝓘(ℝ, E) e (e.symm wh)))
        hcongr.symm).trans (hm.symm.trans hid)
    have hL_inv : (mfderiv 𝓘(ℝ, E) I e.symm wh).IsInvertible :=
      ContinuousLinearMap.IsInvertible.of_inverse h_LR h_RL
    have hGnh_mfderiv : @Eq (E →L[ℝ] E) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (G (-h)) wh)
        ((mfderiv I 𝓘(ℝ, E) e y).comp
          ((mfderiv I I (flowOf V (-h)) (e.symm wh)).comp (mfderiv 𝓘(ℝ, E) I e.symm wh))) := by
      have hf_neg' : MDifferentiableAt I I (flowOf V (-h)) (e.symm wh) := by
        rw [e.left_inv hh_src]
        exact hf_neg
      have hcomp1 : MDifferentiableAt 𝓘(ℝ, E) I (flowOf V (-h) ∘ e.symm) wh :=
        MDifferentiableAt.comp_of_eq wh hf_neg' he_symm_wh rfl
      have h_back' : (flowOf V (-h) ∘ e.symm) wh = y := by
        dsimp only [comp_apply]
        rw [e.left_inv hh_src, h_back]
      have he_comp1 : MDifferentiableAt I 𝓘(ℝ, E) e ((flowOf V (-h) ∘ e.symm) wh) := by
        rw [h_back']
        exact he_y
      have hm1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e ∘ (flowOf V (-h) ∘ e.symm)) wh =
          (mfderiv I 𝓘(ℝ, E) e ((flowOf V (-h) ∘ e.symm) wh)).comp
            (mfderiv 𝓘(ℝ, E) I (flowOf V (-h) ∘ e.symm) wh) :=
        mfderiv_comp_of_eq he_comp1 hcomp1 rfl
      have hm2 : mfderiv 𝓘(ℝ, E) I (flowOf V (-h) ∘ e.symm) wh =
          (mfderiv I I (flowOf V (-h)) (e.symm wh)).comp (mfderiv 𝓘(ℝ, E) I e.symm wh) :=
        mfderiv_comp_of_eq hf_neg' he_symm_wh rfl
      have hcongr_e : @Eq (E →L[ℝ] E) (mfderiv I 𝓘(ℝ, E) e ((flowOf V (-h) ∘ e.symm) wh))
          (mfderiv I 𝓘(ℝ, E) e y) :=
        mfderiv_congr_point h_back'
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e ∘ (flowOf V (-h) ∘ e.symm)) wh = _
      rw [hm1, hm2]
      exact congrArg (fun L : E →L[ℝ] E ↦
        L.comp ((mfderiv I I (flowOf V (-h)) (e.symm wh)).comp (mfderiv 𝓘(ℝ, E) I e.symm wh)))
        hcongr_e
    have hfderiv_eq_mfderiv (v : E) :
        fderiv ℝ (G (-h)) wh v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (G (-h)) wh v := by
      rw [mfderiv_eq_fderiv]
      rfl
    have hW'_wh : W' wh = (mfderiv 𝓘(ℝ, E) I e.symm wh).inverse (W (e.symm wh)) :=
      VectorField.mpullback_apply
    have h_mf_apply (v : E) : fderiv ℝ (G (-h)) wh v =
        (mfderiv I 𝓘(ℝ, E) e y) ((mfderiv I I (flowOf V (-h)) (e.symm wh))
          ((mfderiv 𝓘(ℝ, E) I e.symm wh) v)) := by
      rw [hfderiv_eq_mfderiv]
      exact DFunLike.congr_fun hGnh_mfderiv v
    rw [h_inv_eq, hwh_eq, h_mf_apply, hW'_wh]
    have hcancel : (mfderiv 𝓘(ℝ, E) I e.symm wh)
        ((mfderiv 𝓘(ℝ, E) I e.symm wh).inverse (W (e.symm wh))) = W (e.symm wh) := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
        DFunLike.congr_fun hL_inv.self_comp_inverse (W (e.symm wh))
    have h_step : ∀ {a b : M}, a = b →
        @Eq E (mfderiv I I (flowOf V (-h)) a (W a)) (mfderiv I I (flowOf V (-h)) b (W b)) := by
      rintro a b rfl
      rfl
    rw [hcancel, h_step (e.left_inv hh_src), TauCeti.mfderiv_extChartAt_eq_id y]
    rfl
  have hlie : fderiv ℝ W' z₀ (V' z₀) - fderiv ℝ V' z₀ (W' z₀) = mlieBracket I V W y := by
    have h := VectorField.lieBracketWithin_mpullbackWithin_extChartAt_symm V W Set.univ y
    simp only [I.range_eq_univ, VectorField.mpullbackWithin_univ, Set.preimage_univ,
      Set.univ_inter, VectorField.mlieBracketWithin_univ] at h
    change VectorField.lieBracketWithin ℝ V' W' Set.univ z₀ = mlieBracket I V W y at h
    rw [VectorField.lieBracketWithin_univ, VectorField.lieBracket_eq] at h
    exact h
  rw [← hlie]
  exact hderiv_coord.congr_of_eventuallyEq heq.symm

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
private lemma mfderiv_flowOf_neg_zero_apply (V : Π x : M, TangentSpace I x) (x : M) (v : E) :
    @Eq E (mfderiv I I (flowOf V (-(0 : ℝ))) (flowOf V 0 x) v) v := by
  have h : @Eq (E →L[ℝ] E) (mfderiv I I (flowOf V (-(0 : ℝ))) (flowOf V 0 x))
      (ContinuousLinearMap.id ℝ E) :=
    (mfderiv_congr (by rw [neg_zero])).trans
      ((mfderiv_congr_point (flowOf_zero V x)).trans (mfderiv_flowOf_zero V x))
  exact DFunLike.congr_fun h v

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
private lemma mfderiv_flowOf_zero_apply_val (V : Π x : M, TangentSpace I x) (x : M) (v : E) :
    @Eq E (mfderiv I I (flowOf V 0) x v) v :=
  DFunLike.congr_fun (mfderiv_flowOf_zero V x) v

private lemma mfderiv_flowOf_comp_mfderiv_flowOf_neg_apply
    {V : Π x : M, TangentSpace I x} (hV : CMDiff 1 (T% V))
    {t : ℝ} {x : M} (ht : (t, x) ∈ flowDomain V) (v : E) :
    @Eq E (mfderiv I I (flowOf V t) x (mfderiv I I (flowOf V (-t)) (flowOf V t x) v)) v :=
  DFunLike.congr_fun (mfderiv_flowOf_comp_mfderiv_flowOf_neg hV ht) v

end FlowCalculusHelpers

section Remark38

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma endomorphism_congr_base {T : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    {a b : M} (hab : a = b) (v : E) : @Eq E (T a v) (T b v) := by
  subst hab
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma section_congr_base {W : Π x : M, TangentSpace I x}
    {a b : M} (hab : a = b) : @Eq E (W a) (W b) := by
  subst hab
  rfl

/-- **Remark 3.8 (`main.tex` lines 442–444), forward direction**: if the local `1`-parameter flow
`flowOf V t` generated by a smooth vector field `V` is a symmetric transformation for a smooth
`(1, 1)`-tensor field `T`, then the Lie derivative `𝓛_V T` vanishes everywhere. -/
theorem lieDerivEndo_eq_zero_of_isFlowSymmetricEndo
    {V : Π x : M, TangentSpace I x} {T : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hV : CMDiff ∞ (T% V))
    (hT : ∀ ⦃Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% Y) → CMDiff ∞ (T% fun x ↦ T x (Y x)))
    (hsym : IsFlowSymmetricEndo V T) :
    ∀ (x : M) (u : TangentSpace I x), lieDerivEndo V T x u = 0 := by
  intro x u
  obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have hV1 : CMDiff 1 (T% V) := hV.of_le (by simp)
  have hTW : CMDiff ∞ (T% fun y ↦ T y (W y)) := hT hW
  have hdW := hasDerivAt_mfderiv_flowOf_neg_apply hV hW x
  have hdTW := hasDerivAt_mfderiv_flowOf_neg_apply hV hTW x
  let TxLM : E →ₗ[ℝ] E :=
    { toFun := fun v ↦ T x v
      map_add' := fun u v ↦ (T x).map_add u v
      map_smul' := fun c v ↦ (T x).map_smul c v }
  let TxL : E →L[ℝ] E := TxLM.toContinuousLinearMap
  have hdTW' : HasDerivAt
      (fun h : ℝ ↦ (T x (mfderiv I I (flowOf V (-h)) (flowOf V h x) (W (flowOf V h x))) : E))
      (T x (mlieBracket I V W x)) 0 :=
    TxL.hasFDerivAt.comp_hasDerivAt 0 hdW
  have h_dom : ∀ᶠ h in 𝓝 (0 : ℝ), (h, x) ∈ flowDomain V :=
    ((isOpen_flowDomain hV1).preimage (continuous_id.prodMk continuous_const)).mem_nhds
      (mem_flowDomain_zero hV1 x)
  have heq : (fun h : ℝ ↦
      (mfderiv I I (flowOf V (-h)) (flowOf V h x)
        (T (flowOf V h x) (W (flowOf V h x))) : E)) =ᶠ[𝓝 0]
      (fun h : ℝ ↦
      (T x (mfderiv I I (flowOf V (-h)) (flowOf V h x) (W (flowOf V h x))) : E)) := by
    filter_upwards [h_dom] with h hh
    have h1 := (isFlowSymmetricEndo_def V T).mp hsym (-h) (flowOf V h x)
      (neg_mem_flowDomain_flowOf hV1 hh) (W (flowOf V h x))
    exact h1.trans (endomorphism_congr_base (E := E) (flowOf_neg_flowOf hV1 hh) _)
  have hbr : mlieBracket I V (fun y ↦ T y (W y)) x = T x (mlieBracket I V W x) :=
    hdTW.unique (hdTW'.congr_of_eventuallyEq heq)
  rw [lieDerivEndo_eq_mlieBracket hT hV hW x, hbr, sub_self]

/-- **Remark 3.8 (`main.tex` lines 442–444), converse direction**: if the Lie derivative `𝓛_V T`
of a smooth `(1, 1)`-tensor field `T` along a smooth vector field `V` vanishes everywhere, then
the local maximal flow `flowOf V t` is a symmetric transformation for `T` on its entire maximal
domain `flowDomain V`, without assuming completeness of `V`. -/
theorem isFlowSymmetricEndo_of_lieDerivEndo_eq_zero
    {V : Π x : M, TangentSpace I x} {T : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hV : CMDiff ∞ (T% V))
    (hT : ∀ ⦃Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% Y) → CMDiff ∞ (T% fun x ↦ T x (Y x)))
    (hlie : ∀ (x : M) (u : TangentSpace I x), lieDerivEndo V T x u = 0) :
    IsFlowSymmetricEndo V T := by
  rw [isFlowSymmetricEndo_def]
  intro t x ht u
  have hV1 : CMDiff 1 (T% V) := hV.of_le (by simp)
  let J : Set ℝ := maximalIntegralCurveInterval V x
  let F : ℝ → E := fun s ↦
    mfderiv I I (flowOf V (-s)) (flowOf V s x) (T (flowOf V s x) (mfderiv I I (flowOf V s) x u))
  have hF_deriv : ∀ s₀ ∈ J, HasDerivAt F 0 s₀ := by
    intro s₀ hs₀
    have hs₀_dom : (s₀, x) ∈ flowDomain V := mem_flowDomain.mpr hs₀
    set y₀ : M := flowOf V s₀ x
    let u₀ : E := mfderiv I I (flowOf V s₀) x u
    let b := Module.finBasis ℝ E
    have hW_ex : ∀ i, ∃ W : Π y : M, TangentSpace I y, CMDiff ∞ (T% W) ∧ W y₀ = b i :=
      fun i ↦
        FiberBundle.exists_contMDiff_section_eq I E ∞ (V := TangentSpace I) (x := y₀) (b i)
    choose W hW_sm hW_at using hW_ex
    let TyLM : E →ₗ[ℝ] E :=
      { toFun := fun v ↦ T y₀ v
        map_add' := fun v₁ v₂ ↦ (T y₀).map_add v₁ v₂
        map_smul' := fun r v ↦ (T y₀).map_smul r v }
    let fM : Fin (Module.finrank ℝ E) → ℝ → E :=
      fun i h ↦ mfderiv I I (flowOf V (-h)) (flowOf V h y₀) (W i (flowOf V h y₀))
    let fN : Fin (Module.finrank ℝ E) → ℝ → E :=
      fun i h ↦
        mfderiv I I (flowOf V (-h)) (flowOf V h y₀) (T (flowOf V h y₀) (W i (flowOf V h y₀)))
    let vM : Fin (Module.finrank ℝ E) → E := fun i ↦ mlieBracket I V (W i) y₀
    let vN : Fin (Module.finrank ℝ E) → E := fun i ↦ mlieBracket I V (fun y ↦ T y (W i y)) y₀
    let Mmap : ℝ → E →L[ℝ] E := fun h ↦
      ∑ i, (b.coord i).toContinuousLinearMap.smulRight (fM i h)
    let Nmap : ℝ → E →L[ℝ] E := fun h ↦
      ∑ i, (b.coord i).toContinuousLinearMap.smulRight (fN i h)
    let M' : E →L[ℝ] E :=
      ∑ i, (b.coord i).toContinuousLinearMap.smulRight (vM i)
    let N' : E →L[ℝ] E :=
      ∑ i, (b.coord i).toContinuousLinearMap.smulRight (vN i)
    have hM0 : Mmap 0 = ContinuousLinearMap.id ℝ E := by
      ext v
      have hterm : ∀ i, fM i 0 = b i := fun i ↦
        (mfderiv_flowOf_neg_zero_apply V y₀ _).trans
          ((section_congr_base (flowOf_zero V y₀)).trans (hW_at i))
      simp only [Mmap, sum_apply, ContinuousLinearMap.smulRight_apply,
        LinearMap.coe_toContinuousLinearMap', hterm, ContinuousLinearMap.id_apply]
      simpa only [b.coord_apply] using b.sum_repr v
    have hN0 : ∀ v : E, Nmap 0 v = TyLM v := by
      intro v
      have hterm : ∀ i, fN i 0 = TyLM (b i) := fun i ↦
        (mfderiv_flowOf_neg_zero_apply V y₀ _).trans
          ((endomorphism_congr_base (E := E) (flowOf_zero V y₀) _).trans
            (congrArg TyLM ((section_congr_base (flowOf_zero V y₀)).trans (hW_at i))))
      simp only [Nmap, sum_apply, ContinuousLinearMap.smulRight_apply,
        LinearMap.coe_toContinuousLinearMap', hterm]
      calc ∑ i, b.coord i v • TyLM (b i)
          = ∑ i, TyLM (b.coord i v • b i) := by simp only [map_smul]
        _ = TyLM (∑ i, b.coord i v • b i) := (map_sum TyLM _ _).symm
        _ = TyLM v := by simpa only [b.coord_apply] using congrArg TyLM (b.sum_repr v)
    have hM_deriv : HasDerivAt Mmap M' 0 := by
      rw [TauCeti.hasDerivAt_clm_apply]
      intro v
      simp only [Mmap, M', sum_apply, ContinuousLinearMap.smulRight_apply,
        LinearMap.coe_toContinuousLinearMap']
      exact HasDerivAt.fun_sum fun i _ ↦
        (hasDerivAt_mfderiv_flowOf_neg_apply hV (hW_sm i) y₀).const_smul (b.coord i v)
    have hN_deriv : HasDerivAt Nmap N' 0 := by
      rw [TauCeti.hasDerivAt_clm_apply]
      intro v
      simp only [Nmap, N', sum_apply, ContinuousLinearMap.smulRight_apply,
        LinearMap.coe_toContinuousLinearMap']
      exact HasDerivAt.fun_sum fun i _ ↦
        (hasDerivAt_mfderiv_flowOf_neg_apply hV (hT (hW_sm i)) y₀).const_smul (b.coord i v)
    have hM0_inv : (Mmap 0).IsInvertible := by
      rw [hM0]
      exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
    have hM_inv : ∀ᶠ h in 𝓝 (0 : ℝ), (Mmap h).IsInvertible :=
      hM_deriv.continuousAt.eventually hM0_inv.eventually_nhds
    have hh_dom : ∀ᶠ h in 𝓝 (0 : ℝ), (h, y₀) ∈ flowDomain V :=
      ((isOpen_flowDomain hV1).preimage (continuous_id.prodMk continuous_const)).mem_nhds
        (mem_flowDomain_zero hV1 y₀)
    have hF_local : (fun h ↦ F (s₀ + h)) =ᶠ[𝓝 (0 : ℝ)]
        (fun h ↦ mfderiv I I (flowOf V (-s₀)) y₀ (Nmap h ((Mmap h).inverse u₀))) := by
      filter_upwards [hM_inv, hh_dom] with h hMh hh
      set c : E := (Mmap h).inverse u₀
      have hc_eq : Mmap h c = u₀ := by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
          DFunLike.congr_fun hMh.self_comp_inverse u₀
      have hsum_neg : (mfderiv I I (flowOf V (-h)) (flowOf V h y₀)
          (∑ i, b.coord i c • W i (flowOf V h y₀)) : E) = u₀ := by
        have hs := hc_eq
        simp only [Mmap, sum_apply, ContinuousLinearMap.smulRight_apply,
          LinearMap.coe_toContinuousLinearMap'] at hs
        have h1 : @Eq E (mfderiv I I (flowOf V (-h)) (flowOf V h y₀)
            (∑ i, b.coord i c • W i (flowOf V h y₀))) (∑ i, b.coord i c • fM i h) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul]
          rfl
        exact h1.trans hs
      have h_u0_exp : mfderiv I I (flowOf V h) y₀ u₀ =
          ∑ i, b.coord i c • W i (flowOf V h y₀) := by
        have hcomp := congrArg (mfderiv I I (flowOf V h) y₀) hsum_neg
        have hid := mfderiv_flowOf_comp_mfderiv_flowOf_neg_apply hV1 hh
          (∑ i, b.coord i c • W i (flowOf V h y₀))
        exact hcomp.symm.trans hid
      have h_add := flowOf_add hV1 hs₀_dom hh
      have h_mf_add := mfderiv_flowOf_add_of_mem hV1 hs₀_dom hh
      have h_mf_neg_add := mfderiv_flowOf_neg_add_of_mem hV1 hs₀_dom hh
      have h_du_add : @Eq E (mfderiv I I (flowOf V (s₀ + h)) x u)
          (∑ i, b.coord i c • W i (flowOf V h y₀)) := by
        have hu1 : @Eq E (mfderiv I I (flowOf V (s₀ + h)) x u)
            (mfderiv I I (flowOf V h) y₀ u₀) := DFunLike.congr_fun h_mf_add u
        exact hu1.trans h_u0_exp
      have h_T_exp : (T (flowOf V (s₀ + h) x) (mfderiv I I (flowOf V (s₀ + h)) x u) : E) =
          (∑ i, b.coord i c • T (flowOf V h y₀) (W i (flowOf V h y₀)) :
            TangentSpace I (flowOf V h y₀)) := by
        have h1 := endomorphism_congr_base (T := T) h_add.2.symm
          (mfderiv I I (flowOf V (s₀ + h)) x u)
        have h2 : @Eq E (T (flowOf V h y₀) (mfderiv I I (flowOf V (s₀ + h)) x u))
            (T (flowOf V h y₀) (∑ i, b.coord i c • W i (flowOf V h y₀))) :=
          congrArg (T (flowOf V h y₀)) h_du_add
        have h3 : (T (flowOf V h y₀) (∑ i, b.coord i c • W i (flowOf V h y₀)) :
              TangentSpace I (flowOf V h y₀)) =
            ∑ i, b.coord i c • T (flowOf V h y₀) (W i (flowOf V h y₀)) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ map_smul (T (flowOf V h y₀)) _ _
        exact h1.trans (h2.trans h3)
      have h_mf_neg_h_congr : @Eq (E →L[ℝ] E)
          (mfderiv I I (flowOf V (-h)) (flowOf V (s₀ + h) x))
          (mfderiv I I (flowOf V (-h)) (flowOf V h y₀)) :=
        mfderiv_congr_point h_add.2.symm
      have h_N_c : (mfderiv I I (flowOf V (-h)) (flowOf V (s₀ + h) x)
          (T (flowOf V (s₀ + h) x) (mfderiv I I (flowOf V (s₀ + h)) x u)) : E) = Nmap h c := by
        have h1 := DFunLike.congr_fun h_mf_neg_h_congr
          (T (flowOf V (s₀ + h) x) (mfderiv I I (flowOf V (s₀ + h)) x u))
        have h2 : @Eq E
            (mfderiv I I (flowOf V (-h)) (flowOf V h y₀)
              (T (flowOf V (s₀ + h) x) (mfderiv I I (flowOf V (s₀ + h)) x u)))
            (mfderiv I I (flowOf V (-h)) (flowOf V h y₀)
              (∑ i, b.coord i c • T (flowOf V h y₀) (W i (flowOf V h y₀)))) :=
          congrArg (mfderiv I I (flowOf V (-h)) (flowOf V h y₀)) h_T_exp
        have h3 : (mfderiv I I (flowOf V (-h)) (flowOf V h y₀)
            (∑ i, b.coord i c • T (flowOf V h y₀) (W i (flowOf V h y₀))) : E) =
            Nmap h c := by
          have h3a : @Eq E (mfderiv I I (flowOf V (-h)) (flowOf V h y₀)
              (∑ i, b.coord i c • T (flowOf V h y₀) (W i (flowOf V h y₀))))
              (∑ i, b.coord i c • fN i h) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul]
            rfl
          have h3b : Nmap h c = ∑ i, b.coord i c • fN i h := by
            simp only [Nmap, sum_apply, ContinuousLinearMap.smulRight_apply,
              LinearMap.coe_toContinuousLinearMap']
          exact h3a.trans h3b.symm
        exact h1.trans (h2.trans h3)
      have h_res := DFunLike.congr_fun h_mf_neg_add
        (T (flowOf V (s₀ + h) x) (mfderiv I I (flowOf V (s₀ + h)) x u))
      exact h_res.trans (congrArg (mfderiv I I (flowOf V (-s₀)) y₀) h_N_c)
    have h_inv_u0 : HasDerivAt (fun h ↦ (Mmap h).inverse u₀) (-M' u₀) 0 := by
      have h := HasDerivAt.clm_inverse_apply_of_completeSpace hM_deriv hM0_inv
        (hasDerivAt_const 0 u₀)
      simpa only [hM0, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply,
        map_zero, zero_sub] using h
    have h_NMinv : HasDerivAt (fun h ↦ Nmap h ((Mmap h).inverse u₀))
        (N' u₀ + TyLM (-M' u₀)) 0 := by
      have h := hN_deriv.clm_apply h_inv_u0
      rw [hM0, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply, hN0 (-M' u₀)] at h
      exact h
    have h_zero_deriv : N' u₀ + TyLM (-M' u₀) = 0 := by
      simp only [N', M', sum_apply, ContinuousLinearMap.smulRight_apply,
        LinearMap.coe_toContinuousLinearMap', map_neg, map_sum, map_smul]
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← smul_sub]
      have hbr : vN i - TyLM (vM i) = 0 := by
        change mlieBracket I V (fun y ↦ T y (W i y)) y₀ - T y₀ (mlieBracket I V (W i) y₀) = 0
        rw [← lieDerivEndo_eq_mlieBracket hT hV (hW_sm i) y₀, hlie y₀ (W i y₀)]
      rw [hbr, smul_zero]
    rw [h_zero_deriv] at h_NMinv
    let Lns0LM : E →ₗ[ℝ] E :=
      { toFun := fun v ↦ mfderiv I I (flowOf V (-s₀)) y₀ v
        map_add' := fun v₁ v₂ ↦ (mfderiv I I (flowOf V (-s₀)) y₀).map_add v₁ v₂
        map_smul' := fun r v ↦ (mfderiv I I (flowOf V (-s₀)) y₀).map_smul r v }
    let Lns0 : E →L[ℝ] E := Lns0LM.toContinuousLinearMap
    have h_comp := Lns0.hasFDerivAt.comp_hasDerivAt 0 h_NMinv
    rw [map_zero] at h_comp
    have h_shift : HasDerivAt (fun h ↦ F (s₀ + h)) 0 0 :=
      h_comp.congr_of_eventuallyEq hF_local
    have h_sub := (hasDerivAt_id s₀).sub_const s₀
    have h_shift' : HasDerivAt (fun h ↦ F (s₀ + h)) 0 (s₀ - s₀) := by
      simpa only [sub_self] using h_shift
    have h_comp_s := HasDerivAt.scomp (h := fun s ↦ id s - s₀) s₀ h_shift' h_sub
    simpa only [Function.comp_def, id_eq, add_sub_cancel, smul_zero] using h_comp_s
  have hF_const : F t = F 0 := IsOpen.is_const_of_deriv_eq_zero
    isOpen_maximalIntegralCurveInterval isPreconnected_maximalIntegralCurveInterval
    (fun s hs ↦ (hF_deriv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hF_deriv s hs).deriv)
    (mem_flowDomain.mp ht) (mem_flowDomain.mp (mem_flowDomain_zero hV1 x))
  have hF0 : F 0 = T x u :=
    (mfderiv_flowOf_neg_zero_apply V x _).trans
      ((endomorphism_congr_base (E := E) (flowOf_zero V x) _).trans
        (congrArg (T x) (mfderiv_flowOf_zero_apply_val V x u)))
  have hFt : F t = T x u := hF_const.trans hF0
  have hcomp := congrArg (mfderiv I I (flowOf V t) x) hFt
  have hid := mfderiv_flowOf_comp_mfderiv_flowOf_neg_apply hV1 ht
    (T (flowOf V t x) (mfderiv I I (flowOf V t) x u))
  exact ((hid.symm.trans hcomp)).symm

/-- **Remark 3.8 (`main.tex` lines 442–444)**: on a smooth Riemannian manifold, a smooth
`(1, 1)`-tensor field `T` has vanishing Lie derivative `𝓛_V T = 0` along a smooth vector field `V`
if and only if the local maximal flow `flowOf V t` is a symmetric transformation for `T`
(`IsFlowSymmetricEndo V T`). -/
theorem isFlowSymmetricEndo_iff_lieDerivEndo_eq_zero
    {V : Π x : M, TangentSpace I x} {T : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hV : CMDiff ∞ (T% V))
    (hT : ∀ ⦃Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% Y) → CMDiff ∞ (T% fun x ↦ T x (Y x))) :
    IsFlowSymmetricEndo V T ↔ ∀ (x : M) (u : TangentSpace I x), lieDerivEndo V T x u = 0 :=
  ⟨lieDerivEndo_eq_zero_of_isFlowSymmetricEndo hV hT,
    isFlowSymmetricEndo_of_lieDerivEndo_eq_zero hV hT⟩

/-- **Remark 3.8 (`main.tex` lines 442–444), specialized to `h'`**: for any smooth almost contact
metric manifold `S` and smooth vector field `V`, `flowOf V t` is a symmetric transformation for
`S.hPrime` if and only if `𝓛_V h' = 0`. -/
theorem isFlowSymmetricEndo_hPrime_iff_lieDerivEndo_eq_zero
    (S : AlmostContactMetricStructure I M) {V : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) :
    IsFlowSymmetricEndo V S.hPrime ↔
      ∀ (x : M) (u : TangentSpace I x), lieDerivEndo V S.hPrime x u = 0 :=
  isFlowSymmetricEndo_iff_lieDerivEndo_eq_zero hV fun _ hY ↦ S.contMDiff_hPrime_apply hY

end Remark38

end Papers.arxiv_2005_02322

end
