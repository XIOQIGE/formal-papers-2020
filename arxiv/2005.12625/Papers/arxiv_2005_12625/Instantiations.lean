module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Kolar, Markus Schöberl, "Linearized
   Controllability Analysis of Semilinear Partial Differential Equations", arXiv:2005.12625
   (v1), https://arxiv.org/abs/2005.12625, DOI: https://doi.org/10.1016/j.ifacol.2021.06.093.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2005_12625.Defs
public import TauCeti.Analysis.Semigroups.Identity

import PaperLib.Probability.SPDE.StochasticWave.Gronwall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.Contracting
import Papers.arxiv_2005_12625.ExactControllability
import Papers.arxiv_2005_12625.FrechetControllability

/-!
# Concrete Non-Degenerate Semilinear Controllability Instantiations

Concrete finite-dimensional (`ℝ`) and infinite-dimensional Hilbert-space (`ℓ²(ℕ; ℝ)`) witness
systems verifying that all standing hypotheses of Theorem 10 in
`Papers.arxiv_2005_12625.FrechetControllability` hold jointly on genuine semilinear evolution
systems.

## Main declarations

* `Papers.arxiv_2005_12625.exists_locallyExactlyControllableOn_semilinear_real`: joint witness
  for `X = U = ℝ`, `τ = 1`, `S = StronglyContinuousSemigroup.id ℝ`,
  `B = ContinuousLinearMap.id ℝ ℝ`, and `f x = Real.sin x - x`.
* `Papers.arxiv_2005_12625.exists_locallyExactlyControllableOn_semilinear_lp`: joint witness
  for `X = U = lp (fun _ : ℕ ↦ ℝ) 2`, `τ = 1`, `S = StronglyContinuousSemigroup.id X`,
  `B = ContinuousLinearMap.id ℝ X`, and
  `f x = Real.sin (⟪x, e₀⟫_ℝ) • e₀ - ⟪x, e₀⟫_ℝ • e₀`.

## Source correspondence

* `MTNS2020_sub.tex` (`arXiv:2005.12625v1`; compiled under `ifacconf.cls` shared `thm` counter):
  - Section 4 Theorem 10 (`MTNS2020_sub.tex:1149-1160`) — joint hypothesis realization on
    finite- and infinite-dimensional Hilbert state spaces.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti.Semigroups
open PaperLib
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2005_12625

section Instantiations

private lemma integrableOn_Ioc_of_cont {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {τ : ℝ} (hg : ContinuousOn g (Icc 0 τ)) : IntegrableOn g (Ioc 0 τ) volume :=
  hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private lemma gronwall_bound_at_tau {φ : ℝ → ℝ} {τ C K : ℝ}
    (hφ : ContinuousOn φ (Icc 0 τ)) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hgron : ∀ r ∈ Icc 0 τ, φ r ≤ C + K * ∫ s in (0 : ℝ)..r, φ s)
    {t : ℝ} (ht : t ∈ Icc 0 τ) : φ t ≤ C * Real.exp (K * τ) :=
  (ProbabilityTheory.le_mul_exp_of_continuousOn_integral_gronwall hφ hK hgron t ht).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK)) hC)

private noncomputable def scalarSinSub (t : ℝ) : ℝ := Real.sin t - t

private lemma hasDerivAt_scalarSinSub (t : ℝ) : HasDerivAt scalarSinSub (Real.cos t - 1) t :=
  (Real.hasDerivAt_sin t).sub (hasDerivAt_id t)

private lemma lipschitzWith_scalarSinSub : LipschitzWith 2 scalarSinSub :=
  LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    refine convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun s _ ↦ (hasDerivAt_scalarSinSub s).differentiableAt) (fun s _ ↦ ?_)
      (trivial : t₂ ∈ univ) (trivial : t₁ ∈ univ)
    rw [(hasDerivAt_scalarSinSub s).deriv]
    have hcos : ‖Real.cos s‖ ≤ 1 := by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one s
    have h1 : ‖Real.cos s - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by simp only [norm_one]; linarith)
    simpa using h1

private lemma remainder_scalarSinSub (t₁ t₂ : ℝ) :
    ‖scalarSinSub t₁ - scalarSinSub t₂ - (Real.cos t₂ - 1) * (t₁ - t₂)‖ ≤
      1 * ‖t₁ - t₂‖ ^ (1 + 1 : ℝ) := by
  let ψ : ℝ → ℝ := fun t ↦ scalarSinSub t - (Real.cos t₂ - 1) * (t - t₂)
  have hψ_deriv : ∀ t, HasDerivAt ψ ((Real.cos t - 1) - (Real.cos t₂ - 1)) t := fun t ↦
    (hasDerivAt_scalarSinSub t).sub
      (by simpa using ((hasDerivAt_id t).sub_const t₂).const_mul (Real.cos t₂ - 1))
  have hbound : ∀ t ∈ uIcc t₂ t₁, ‖deriv ψ t‖ ≤ ‖t₁ - t₂‖ := by
    intro t ht
    rw [(hψ_deriv t).deriv, show (Real.cos t - 1) - (Real.cos t₂ - 1) =
      Real.cos t - Real.cos t₂ by ring]
    have hcos_lip : ‖Real.cos t - Real.cos t₂‖ ≤ ‖t - t₂‖ := by
      simpa [dist_eq_norm] using Real.lipschitzWith_cos.norm_sub_le t t₂
    have ht_le : ‖t - t₂‖ ≤ ‖t₁ - t₂‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      rcases le_total t₂ t₁ with h12 | h21
      · rw [uIcc_of_le h12] at ht
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg (sub_nonneg.mpr h12)]
        linarith [ht.2]
      · rw [uIcc_of_ge h21] at ht
        rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonpos (sub_nonpos.mpr h21)]
        linarith [ht.1]
    exact hcos_lip.trans ht_le
  have hmv := (convex_uIcc t₂ t₁).norm_image_sub_le_of_norm_deriv_le
    (fun s _ ↦ (hψ_deriv s).differentiableAt) hbound left_mem_uIcc right_mem_uIcc
  rw [sub_right_comm] at hmv
  simp only [ψ, sub_self, mul_zero, sub_zero] at hmv
  exact hmv.trans_eq (by rw [one_mul, Real.rpow_add_one' (norm_nonneg _) (by norm_num),
    Real.rpow_one])

private lemma idSemigroup_realOperator_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (r : ℝ) (y : X) : (StronglyContinuousSemigroup.id X).realOperator r y = y := by
  simp [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.id_apply]

private def clampUnit (s : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨max 0 (min s 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private lemma continuous_clampUnit : Continuous clampUnit :=
  Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _

private lemma clampUnit_of_mem {s : ℝ} (hs : s ∈ Icc 0 1) : clampUnit s = ⟨s, hs⟩ := by
  ext; simp [clampUnit, min_eq_left hs.2, max_eq_right hs.1]

private noncomputable def bieleckiOpUnit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {f : X → X} (hf_lip : LipschitzWith 2 f)
    (u : Lp X 2 (volume.restrict (Ioc (0 : ℝ) 1))) (y : C(Icc (0 : ℝ) 1, X)) :
    C(Icc (0 : ℝ) 1, X) :=
  ⟨fun t ↦ Real.exp (-5 * t.1) • ∫ s in (0 : ℝ)..t.1,
      (f (Real.exp (5 * s) • y (clampUnit s)) + u s),
    by
      have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
      have hforcing : IntegrableOn
          (fun s ↦ f (Real.exp (5 * s) • y (clampUnit s)) + u s) (Ioc (0 : ℝ) 1) volume :=
        (integrableOn_Ioc_of_cont (hf_lip.continuous.comp
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
            (y.continuous.comp continuous_clampUnit))).continuousOn).add
          ((Lp.memLp u).integrable one_le_two)
      have hduhamel : ContinuousOn
          (fun t ↦ ∫ s in (0 : ℝ)..t, (f (Real.exp (5 * s) • y (clampUnit s)) + u s))
          (Icc (0 : ℝ) 1) :=
        (SemilinearControl.continuousOn_duhamelIntegral
          (StronglyContinuousSemigroup.id X) hforcing).congr fun t _ ↦ by
          simp [idSemigroup_realOperator_apply]
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
        hduhamel).comp_continuous continuous_subtype_val fun t ↦ t.2⟩

private lemma exists_unique_ctrl_unit_of_lipschitz {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {f : X → X} (hf_lip : LipschitzWith 2 f) :
    HasUniqueCtrlMildSolutionsOn
      (StronglyContinuousSemigroup.id X) (ContinuousLinearMap.id ℝ X) f 1 univ := by
  refine ⟨isOpen_univ, trivial, fun u _ ↦ ?_⟩
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have hcontr : ContractingWith (2 / 5 : ℝ≥0) (bieleckiOpUnit hf_lip u) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun ⟨t, ht⟩ ↦ ?_
    have hf_int : ∀ y : C(Icc (0 : ℝ) 1, X), IntegrableOn
        (fun s ↦ f (Real.exp (5 * s) • y (clampUnit s)) + u s) (Ioc (0 : ℝ) t) volume :=
      fun y ↦ ((integrableOn_Ioc_of_cont (hf_lip.continuous.comp
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
          (y.continuous.comp continuous_clampUnit))).continuousOn).add
        ((Lp.memLp u).integrable one_le_two)).mono_set (Ioc_subset_Ioc_right ht.2)
    have hsub : bieleckiOpUnit hf_lip u y₁ ⟨t, ht⟩ - bieleckiOpUnit hf_lip u y₂ ⟨t, ht⟩ =
        Real.exp (-5 * t) • ∫ s in Ioc (0 : ℝ) t,
          (f (Real.exp (5 * s) • y₁ (clampUnit s)) -
            f (Real.exp (5 * s) • y₂ (clampUnit s))) := by
      dsimp only [bieleckiOpUnit, ContinuousMap.coe_mk]
      rw [← smul_sub, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        ← integral_sub (hf_int y₁) (hf_int y₂)]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by abel
    rw [ContinuousMap.sub_apply, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hexp_int : IntegrableOn (fun s ↦ Real.exp (5 * s)) (Ioc (0 : ℝ) t) volume :=
      (integrableOn_Ioc_of_cont
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mono_set
        (Ioc_subset_Ioc_right ht.2)
    have hnorm_int : ‖∫ s in Ioc (0 : ℝ) t, (f (Real.exp (5 * s) • y₁ (clampUnit s)) -
        f (Real.exp (5 * s) • y₂ (clampUnit s)))‖ ≤
        2 * ‖y₁ - y₂‖ * ∫ s in Ioc (0 : ℝ) t, Real.exp (5 * s) :=
      (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
        (((hf_int y₁).sub (hf_int y₂) |>.congr_fun
          (fun s _ ↦ add_sub_add_right_eq_sub _ _ _) measurableSet_Ioc).norm)
        (hexp_int.const_mul (2 * ‖y₁ - y₂‖)) measurableSet_Ioc
        fun s _ ↦ by
          have hlip' := hf_lip.norm_sub_le
            (Real.exp (5 * s) • y₁ (clampUnit s)) (Real.exp (5 * s) • y₂ (clampUnit s))
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hlip'
          push_cast at hlip'
          have hy_le : ‖y₁ (clampUnit s) - y₂ (clampUnit s)‖ ≤ ‖y₁ - y₂‖ :=
            ContinuousMap.norm_coe_le_norm (y₁ - y₂) (clampUnit s)
          nlinarith [Real.exp_nonneg (5 * s)]).trans_eq (integral_const_mul _ _))
    have hint_exp : ∫ s in Ioc (0 : ℝ) t, Real.exp (5 * s) ≤ Real.exp (5 * t) / 5 := by
      rw [← intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ by
          convert ((hasDerivAt_id s).const_mul 5).exp.div_const 5 using 1
          dsimp only [id_eq]; field_simp)
        ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (5 * s)).intervalIntegrable 0 t)]
      dsimp only [id_eq]
      have h0 : 0 ≤ Real.exp (5 * 0) / 5 := by positivity
      linarith
    have hexp1 : Real.exp (-(5 * t)) * Real.exp (5 * t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc Real.exp (-5 * t) * ‖∫ s in Ioc (0 : ℝ) t, _‖
        ≤ Real.exp (-5 * t) * (2 * ‖y₁ - y₂‖ * (Real.exp (5 * t) / 5)) :=
          mul_le_mul_of_nonneg_left
            (hnorm_int.trans (mul_le_mul_of_nonneg_left hint_exp (by positivity)))
            (Real.exp_nonneg _)
      _ = ((2 / 5 : ℝ≥0) : ℝ) * ‖y₁ - y₂‖ := by
          norm_num; linear_combination (2 / 5 : ℝ) * ‖y₁ - y₂‖ * hexp1
  obtain ⟨yStar, hyStar_fp, _, _⟩ := hcontr.exists_fixedPoint 0 (edist_ne_top 0 _)
  let xStar : ℝ → X := fun s ↦ Real.exp (5 * s) • yStar (clampUnit s)
  have hxStar : IsSemilinearCtrlMildSolution
      (StronglyContinuousSemigroup.id X) (ContinuousLinearMap.id ℝ X) f 1 u xStar :=
    isSemilinearCtrlMildSolution_iff.mpr
      ⟨((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
        (yStar.continuous.comp continuous_clampUnit)).continuousOn, fun t ht ↦ by
        have hfp_t := congrArg (fun z : C(Icc (0 : ℝ) 1, X) ↦ z ⟨t, ht⟩) hyStar_fp.symm
        dsimp only [xStar]; rw [clampUnit_of_mem ht, hfp_t]
        dsimp only [bieleckiOpUnit, ContinuousMap.coe_mk]
        rw [smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul]
        exact intervalIntegral.integral_congr fun s _ ↦
          by simp [idSemigroup_realOperator_apply]⟩
  refine ⟨xStar, hxStar, fun w hw t ht ↦ ?_⟩
  have hdiff : ∀ q ∈ Icc (0 : ℝ) 1,
      ‖w q - xStar q‖ ≤ 0 + 2 * ∫ s in (0 : ℝ)..q, ‖w s - xStar s‖ := by
    intro q hq
    have hw_int : IntegrableOn
        (fun s ↦ (StronglyContinuousSemigroup.id X).realOperator (q - s)
          (f (w s) + (ContinuousLinearMap.id ℝ X) (u s))) (Ioc (0 : ℝ) q) volume :=
      SemilinearControl.integrableOn_semigroup_apply (StronglyContinuousSemigroup.id X)
        ((integrableOn_Ioc_of_cont (hf_lip.continuous.comp_continuousOn hw.continuousOn)).add
          ((Lp.memLp u).integrable one_le_two)) hq
    have hx_int : IntegrableOn
        (fun s ↦ (StronglyContinuousSemigroup.id X).realOperator (q - s)
          (f (xStar s) + (ContinuousLinearMap.id ℝ X) (u s))) (Ioc (0 : ℝ) q) volume :=
      SemilinearControl.integrableOn_semigroup_apply (StronglyContinuousSemigroup.id X)
        ((integrableOn_Ioc_of_cont (hf_lip.continuous.comp_continuousOn hxStar.continuousOn)).add
          ((Lp.memLp u).integrable one_le_two)) hq
    rw [zero_add, hw.eq_integral hq, hxStar.eq_integral hq,
      intervalIntegral.integral_of_le hq.1, intervalIntegral.integral_of_le hq.1,
      intervalIntegral.integral_of_le hq.1, ← integral_sub hw_int hx_int]
    refine ((norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
      (hw_int.sub hx_int).norm
      (((integrableOn_Ioc_of_cont (hw.continuousOn.sub hxStar.continuousOn).norm).mono_set
        (Ioc_subset_Ioc_right hq.2)).const_mul 2) measurableSet_Ioc fun s _ ↦ by
        simp only [idSemigroup_realOperator_apply, ContinuousLinearMap.id_apply,
          add_sub_add_right_eq_sub, Pi.sub_apply]
        exact (hf_lip.norm_sub_le _ _).trans_eq (by norm_num)).trans_eq
      (integral_const_mul _ _))).trans_eq (by simp only [Pi.sub_apply])
  have h0 := gronwall_bound_at_tau (hw.continuousOn.sub hxStar.continuousOn).norm
    le_rfl zero_le_two hdiff ht
  rw [zero_mul] at h0
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

private lemma isLinearlyExactlyControllableOn_id_unit {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] :
    IsLinearlyExactlyControllableOn
      (StronglyContinuousSemigroup.id X) (ContinuousLinearMap.id ℝ X) 1 := by
  intro x₁
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have hu : MemLp (fun _ : ℝ ↦ x₁) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := memLp_const x₁
  refine ⟨hu.toLp (fun _ ↦ x₁), ?_⟩
  rw [SemilinearControl.linearReachMap_toLp _ _ _ zero_le_one hu]
  simp [idSemigroup_realOperator_apply]

private lemma rankOne_sinSub_hypotheses {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ℓ : X →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) (e₀ : X) (he₀ : ‖e₀‖ ≤ 1) :
    let f : X → X := fun x ↦ scalarSinSub (ℓ x) • e₀
    IsContFrechetDifferentiable f ∧ f 0 = 0 ∧ fderiv ℝ f 0 = 0 ∧
      HasPowerRemainderBound f ∧ HasLocallyLipschitzFDeriv f ∧ LipschitzWith 2 f := by
  intro f
  let g : ℝ →L[ℝ] X := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e₀
  have hg_norm : ‖g‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by
    change ‖t • e₀‖ ≤ 1 * ‖t‖; rw [norm_smul, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg t) he₀
  have hf_cd : ContDiff ℝ ⊤ f := by
    have : f = g ∘ scalarSinSub ∘ ℓ := by ext x; simp [f, g]
    rw [this]; exact g.contDiff.comp ((Real.contDiff_sin.sub contDiff_id).comp ℓ.contDiff)
  have hfderiv : ∀ x : X,
      HasFDerivAt f (g.comp (((Real.cos (ℓ x) - 1) • ContinuousLinearMap.id ℝ ℝ).comp ℓ)) x := by
    intro x
    have h1 : HasFDerivAt scalarSinSub
        ((Real.cos (ℓ x) - 1) • ContinuousLinearMap.id ℝ ℝ) (ℓ x) := by
      convert (hasDerivAt_scalarSinSub (ℓ x)).hasFDerivAt using 1
      exact ContinuousLinearMap.ext fun y ↦ by simp [mul_comm]
    exact g.hasFDerivAt.comp x (h1.comp x ℓ.hasFDerivAt)
  have hℓ_lip : ∀ x₁ x₂ : X, ‖ℓ x₁ - ℓ x₂‖ ≤ ‖x₁ - x₂‖ := fun x₁ x₂ ↦ by
    rw [← map_sub]
    exact (ℓ.le_opNorm (x₁ - x₂)).trans (mul_le_of_le_one_left (norm_nonneg (x₁ - x₂)) hℓ)
  refine ⟨isContFrechetDifferentiable_iff_contDiff.mpr (hf_cd.of_le le_top),
    by simp [f, scalarSinSub], by rw [(hfderiv 0).fderiv]; simp, ?_, ?_, ?_⟩
  · refine fun _ _ ↦ ⟨1, 1, zero_lt_one, zero_lt_one, fun x₁ _ x₂ _ ↦ ?_⟩
    rw [(hfderiv x₂).fderiv]
    have hvec : f x₁ - f x₂ -
        g.comp (((Real.cos (ℓ x₂) - 1) • ContinuousLinearMap.id ℝ ℝ).comp ℓ) (x₁ - x₂) =
        (scalarSinSub (ℓ x₁) - scalarSinSub (ℓ x₂) - (Real.cos (ℓ x₂) - 1) * (ℓ x₁ - ℓ x₂)) •
          e₀ := by
      simp only [f, g, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
        map_sub, smul_eq_mul]
      module
    rw [hvec, norm_smul]
    exact (mul_le_mul (remainder_scalarSinSub (ℓ x₁) (ℓ x₂)) he₀ (norm_nonneg _)
      (by positivity)).trans ((mul_one _).trans_le (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (hℓ_lip x₁ x₂) (by norm_num)) zero_le_one))
  · refine LipschitzWith.locallyLipschitz (K := 1) (LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_)
    rw [dist_eq_norm, dist_eq_norm, (hfderiv x₁).fderiv, (hfderiv x₂).fderiv,
      show g.comp (((Real.cos (ℓ x₁) - 1) • ContinuousLinearMap.id ℝ ℝ).comp ℓ) -
        g.comp (((Real.cos (ℓ x₂) - 1) • ContinuousLinearMap.id ℝ ℝ).comp ℓ) =
        g.comp (((Real.cos (ℓ x₁) - Real.cos (ℓ x₂)) • ContinuousLinearMap.id ℝ ℝ).comp ℓ) by
        ext; simp [g, sub_smul]]
    have hcos_lip : ‖Real.cos (ℓ x₁) - Real.cos (ℓ x₂)‖ ≤ ‖ℓ x₁ - ℓ x₂‖ := by
      simpa [dist_eq_norm] using Real.lipschitzWith_cos.norm_sub_le (ℓ x₁) (ℓ x₂)
    have hcos : ‖Real.cos (ℓ x₁) - Real.cos (ℓ x₂)‖ ≤ ‖x₁ - x₂‖ := hcos_lip.trans (hℓ_lip x₁ x₂)
    calc ‖g.comp (((Real.cos (ℓ x₁) - Real.cos (ℓ x₂)) • ContinuousLinearMap.id ℝ ℝ).comp ℓ)‖
        ≤ ‖g‖ * (‖(Real.cos (ℓ x₁) - Real.cos (ℓ x₂)) • ContinuousLinearMap.id ℝ ℝ‖ * ‖ℓ‖) :=
          (g.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * ((‖Real.cos (ℓ x₁) - Real.cos (ℓ x₂)‖ * 1) * 1) := by
          gcongr
          exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left
            ContinuousLinearMap.norm_id_le (norm_nonneg _))
      _ ≤ (1 : ℝ≥0) * ‖x₁ - x₂‖ := by simp only [Real.norm_eq_abs] at hcos; norm_num; linarith
  · refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, show f x₁ - f x₂ =
      (scalarSinSub (ℓ x₁) - scalarSinSub (ℓ x₂)) • e₀ by simp [f, sub_smul], norm_smul]
    have h1 : ‖scalarSinSub (ℓ x₁) - scalarSinSub (ℓ x₂)‖ ≤ 2 * ‖ℓ x₁ - ℓ x₂‖ := by
      simpa [dist_eq_norm] using lipschitzWith_scalarSinSub.norm_sub_le (ℓ x₁) (ℓ x₂)
    exact (mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left (hℓ_lip x₁ x₂) zero_le_two))
      he₀ (norm_nonneg _) (by positivity)).trans_eq (by norm_num)

/-- **Concrete finite-dimensional instantiation (anti-vacuity witness)**: on `X = U = ℝ`, `τ = 1`,
`S = StronglyContinuousSemigroup.id ℝ`, `B = ContinuousLinearMap.id ℝ ℝ`, and
`f x = Real.sin x - x`, all hypotheses of Theorem 10 hold jointly and yield local exact
controllability on `[0, 1]`. -/
theorem exists_locallyExactlyControllableOn_semilinear_real :
    let f : ℝ → ℝ := fun x ↦ Real.sin x - x
    IsContFrechetDifferentiable f ∧ f 0 = 0 ∧ fderiv ℝ f 0 = 0 ∧
      HasPowerRemainderBound f ∧ HasLocallyLipschitzFDeriv f ∧
      HasUniqueCtrlMildSolutionsOn
        (StronglyContinuousSemigroup.id ℝ) (ContinuousLinearMap.id ℝ ℝ) f 1 univ ∧
      IsLinearlyExactlyControllableOn
        (StronglyContinuousSemigroup.id ℝ) (ContinuousLinearMap.id ℝ ℝ) 1 ∧
      IsLocallyExactlyControllableOn
        (StronglyContinuousSemigroup.id ℝ) (ContinuousLinearMap.id ℝ ℝ) f 1 univ := by
  rw [show (fun x : ℝ ↦ Real.sin x - x) = (fun x : ℝ ↦ scalarSinSub x • (1 : ℝ)) by
    ext x; simp [scalarSinSub]]
  obtain ⟨hf_diff, hf0, hdf0, hB1, hB2, hf_lip⟩ := rankOne_sinSub_hypotheses
    (ContinuousLinearMap.id ℝ ℝ) ContinuousLinearMap.norm_id_le (1 : ℝ) (by simp)
  have hU := exists_unique_ctrl_unit_of_lipschitz hf_lip
  have hlin := isLinearlyExactlyControllableOn_id_unit (X := ℝ)
  exact ⟨hf_diff, hf0, hdf0, hB1, hB2, hU, hlin,
    locallyExactlyControllableOn_of_linearlyExactlyControllableOn
      zero_le_one hU hf_diff hf0 hdf0 hB1 hB2 hlin⟩

/-- **Concrete infinite-dimensional Hilbert-space instantiation (anti-vacuity witness)**: on
`X = U = lp (fun _ : ℕ ↦ ℝ) 2`, `τ = 1`, `S = StronglyContinuousSemigroup.id X`,
`B = ContinuousLinearMap.id ℝ X`, and `f x = Real.sin (⟪x, e₀⟫_ℝ) • e₀ - ⟪x, e₀⟫_ℝ • e₀` with
`e₀ = lp.single 2 0 (1 : ℝ)`, all hypotheses of Theorem 10 hold jointly on a genuine
infinite-dimensional Hilbert space and yield local exact controllability on `[0, 1]`. -/
theorem exists_locallyExactlyControllableOn_semilinear_lp :
    let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    let f : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 :=
      fun x ↦ Real.sin (⟪x, e₀⟫_ℝ) • e₀ - ⟪x, e₀⟫_ℝ • e₀
    IsContFrechetDifferentiable f ∧ f 0 = 0 ∧ fderiv ℝ f 0 = 0 ∧
      HasPowerRemainderBound f ∧ HasLocallyLipschitzFDeriv f ∧
      HasUniqueCtrlMildSolutionsOn
        (StronglyContinuousSemigroup.id (lp (fun _ : ℕ ↦ ℝ) 2))
        (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) f 1 univ ∧
      IsLinearlyExactlyControllableOn
        (StronglyContinuousSemigroup.id (lp (fun _ : ℕ ↦ ℝ) 2))
        (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) 1 ∧
      IsLocallyExactlyControllableOn
        (StronglyContinuousSemigroup.id (lp (fun _ : ℕ ↦ ℝ) 2))
        (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) f 1 univ := by
  intro e₀ f
  have he₀ : ‖e₀‖ ≤ 1 := by dsimp [e₀]; rw [lp.norm_single (by norm_num)]; simp
  have hℓ : ‖(innerSL ℝ e₀ : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [innerSL_apply_apply, one_mul, real_inner_comm, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm x _).trans (mul_le_of_le_one_right (norm_nonneg x) he₀)
  have hf_eq : f = (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ scalarSinSub ((innerSL ℝ e₀) x) • e₀) := by
    funext x; dsimp [f]; rw [real_inner_comm]; simp [scalarSinSub, sub_smul]
  rw [hf_eq]
  obtain ⟨hf_diff, hf0, hdf0, hB1, hB2, hf_lip⟩ := rankOne_sinSub_hypotheses
    (innerSL ℝ e₀) hℓ e₀ he₀
  have hU := exists_unique_ctrl_unit_of_lipschitz hf_lip
  have hlin := isLinearlyExactlyControllableOn_id_unit (X := lp (fun _ : ℕ ↦ ℝ) 2)
  exact ⟨hf_diff, hf0, hdf0, hB1, hB2, hU, hlin,
    locallyExactlyControllableOn_of_linearlyExactlyControllableOn
      zero_le_one hU hf_diff hf0 hdf0 hB1 hB2 hlin⟩

end Instantiations

end Papers.arxiv_2005_12625
