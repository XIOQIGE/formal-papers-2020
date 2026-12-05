module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun-hua Weng, Tao Chen, Nan-jing Huang,
   Donal O'Regan, "A new class of fractional impulsive differential hemivariational inequalities
   with an application", arXiv:2011.07789v1, https://arxiv.org/abs/2011.07789. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_07789.Defs

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Existence and Uniqueness for Fractional Impulsive Differential Hemivariational Inequalities

This module formalizes Section 3 (`\label{sec.3}`, lines 364–520 of `main.tex`) of
Weng–Chen–Huang–O'Regan (`arXiv:2011.07789v1`), establishing unique solvability, Lipschitz
dependence, and joint `(t, g)` continuity for the parametric hemivariational inclusion
(`\label{l3.3rf,e1.sd2}`) under `(HA)`, `(HN)`, `(HJ)`, `(Hg)`, `(HO)` alone, and proving
existence and uniqueness of mild and regularized Caputo differential solutions to Problem 2.1
(`\label{hv+zxdl}`).

## Main declarations

* `Papers.«arxiv-2011.07789».loadInclusionSol`,
  `Papers.«arxiv-2011.07789».continuousOn_loadInclusionSol`: dual-load hemivariational solution
  operator `(t, g_val) ↦ y_t` and its joint continuity on `[0, T] × Z₂^*`.
* `Papers.«arxiv-2011.07789».existsUnique_hemivariational_inclusion_pointwise`: unique pointwise
  solvability of `A(t, y_t) + N^* ∂_C J(t, N y_t) ∋ g(t, z_t)` for fixed `(t, z_t) ∈ [0, T] × Z₁`.
* `Papers.«arxiv-2011.07789».hemivariational_inclusion_lipschitz_pointwise`: Lipschitz estimate
  `‖y₁ - y₂‖ ≤ (m_g / (m_A - c_J ‖N‖²)) ‖z₁ - z₂‖` (`\label{e3.04a}`).
* `Papers.«arxiv-2011.07789».pointwiseInclusionSol`,
  `Papers.«arxiv-2011.07789».continuousOn_pointwiseInclusionSol_of_continuousOn`,
  `Papers.«arxiv-2011.07789».inclusionSolOp`,
  `Papers.«arxiv-2011.07789».existsUnique_hemivariational_inclusion`: Lemma 3.1
  (`\label{l3.3rf,e1.sd2}`) in `ImpulsiveCont`.
* `Papers.«arxiv-2011.07789».existsUnique_fidhvi`,
  `Papers.«arxiv-2011.07789».existsUnique_fidhvi_diff`,
  `Papers.«arxiv-2011.07789».existsUnique_fidhvi_of_strong`: Theorem 3.1 (`\label{hv+zxdl}`).

## Source correspondence

* `main.tex` (`arXiv:2011.07789v1`, Section 3 `\label{sec.3}`):
  - Lemma 3.1 (`\label{l3.3rf}`, `\label{e1.sd2}`, `\label{e3.04a}`):
    `existsUnique_hemivariational_inclusion_pointwise`,
    `hemivariational_inclusion_lipschitz_pointwise`, `existsUnique_hemivariational_inclusion`.
  - Theorem 3.1 (`\label{hv+zxdl}`): `existsUnique_fidhvi`, `existsUnique_fidhvi_diff`,
    `existsUnique_fidhvi_of_strong`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti Topology VariationalAnalysis
open scoped ENNReal NNReal

namespace Papers.arxiv_2011_07789

/-! ### 1. Auxiliary Retraction and Dual-Load Inclusion Operator -/

section Helpers

private def radialRetract {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (R : ℝ) (v : Y) : Y :=
  if ‖v‖ ≤ R then v else (R / ‖v‖) • v

private lemma radialRetract_eq_self {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : ℝ} {v : Y} (hv : ‖v‖ ≤ R) : radialRetract R v = v := by
  simp [radialRetract, hv]

private lemma radialRetract_norm_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : ℝ} (hR : 0 < R) (v : Y) : ‖radialRetract R v‖ ≤ R := by
  unfold radialRetract
  split_ifs with hv
  · exact hv
  · have hv_pos : 0 < ‖v‖ := hR.trans (not_le.mp hv)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hv_pos.le),
      div_mul_cancel₀ R hv_pos.ne']

private lemma radialRetract_eq_smul {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : ℝ} (hR : 0 < R) (v : Y) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ radialRetract R v = α • v := by
  unfold radialRetract
  split_ifs with hv
  · exact ⟨1, zero_lt_one, le_rfl, (one_smul ℝ v).symm⟩
  · have hv_gt : R < ‖v‖ := not_le.mp hv
    have hv_pos : 0 < ‖v‖ := hR.trans hv_gt
    exact ⟨R / ‖v‖, div_pos hR hv_pos, (div_le_one hv_pos).mpr hv_gt.le, rfl⟩

private lemma continuous_radialRetract {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : ℝ} (hR : 0 < R) : Continuous (radialRetract R : Y → Y) := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : ‖v‖ < R
  · have hev : radialRetract R =ᶠ[𝓝 v] id := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hv] with w hw
      exact radialRetract_eq_self hw.le
    exact continuousAt_id.congr hev.symm
  · have hv_gt : R / 2 < ‖v‖ := by linarith [not_lt.mp hv]
    let f : Y → Y := fun w ↦ min (1 : ℝ) (R / ‖w‖) • w
    have hf_cont : ContinuousAt f v := by
      have hne : ‖v‖ ≠ 0 := by linarith
      exact (continuousAt_const.min (continuousAt_const.div continuous_norm.continuousAt hne)).smul
        continuousAt_id
    have hev : radialRetract R =ᶠ[𝓝 v] f := by
      have hopen : IsOpen {w : Y | R / 2 < ‖w‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hv_gt] with w hw
      have hw_pos : 0 < ‖w‖ := by linarith
      dsimp only [f, radialRetract]
      split_ifs with hwR
      · rw [min_eq_left ((one_le_div hw_pos).mpr hwR), one_smul]
      · rw [min_eq_right ((div_le_one hw_pos).mpr (not_le.mp hwR).le)]
    exact hf_cont.congr hev.symm

private lemma abs_sub_le_of_hypJ {m : ℕ} {g : ImpulseGrid m}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {m_J c_J : ℝ} {J : ℝ → Y → ℝ} (hJ : HypJ g m_J c_J J)
    {t : ℝ} (ht : t ∈ Icc 0 g.T) {R : ℝ} (a b : Y)
    (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    |J t a - J t b| ≤ m_J * (R + 1) * ‖a - b‖ := by
  obtain ⟨hmJ, _, _, hJ_lip, hJ_growth, _⟩ := (hypJ_iff g).mp hJ
  rcases eq_or_ne a b with rfl | hab
  · simp
  · obtain ⟨τ, ⟨hτ0, hτ1⟩, ζ, hζ_mem, hζ_eq⟩ :=
      lebourg_mvt isOpen_univ (hJ_lip t ht) (subset_univ _) hab.symm
    have hmid_eq : b + τ • (a - b) = (1 - τ) • b + τ • a := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hmid_norm : ‖b + τ • (a - b)‖ ≤ R := by
      rw [hmid_eq]
      calc ‖(1 - τ) • b + τ • a‖
          ≤ ‖(1 - τ) • b‖ + ‖τ • a‖ := norm_add_le _ _
        _ = (1 - τ) * ‖b‖ + τ * ‖a‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hτ1.le),
              Real.norm_of_nonneg hτ0.le]
        _ ≤ (1 - τ) * R + τ * R := add_le_add
            (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hτ1.le))
            (mul_le_mul_of_nonneg_left ha hτ0.le)
        _ = R := by ring
    have hζ_norm : ‖ζ‖ ≤ m_J * (R + 1) :=
      (hJ_growth t ht _ ζ hζ_mem).trans (mul_le_mul_of_nonneg_left (by linarith) hmJ.le)
    rw [hζ_eq, ← Real.norm_eq_abs]
    calc ‖ζ (a - b)‖ ≤ ‖ζ‖ * ‖a - b‖ := ζ.le_opNorm (a - b)
      _ ≤ m_J * (R + 1) * ‖a - b‖ := mul_le_mul_of_nonneg_right hζ_norm (norm_nonneg _)

/-- Pointwise dual-load Lipschitz bound for `A(t, y) + N^* ∂_C J(t, N y) ∋ g_val`. -/
theorem loadInclusion_lipschitz_pointwise {m : ℕ} {g : ImpulseGrid m}
    {Z₂ Y : Type*} [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {m_A m_J c_J : ℝ}
    {A : ℝ → Z₂ → StrongDual ℝ Z₂} {N : Z₂ →L[ℝ] Y} {J : ℝ → Y → ℝ}
    (hA : HypA g m_A A) (hJ : HypJ g m_J c_J J)
    (hsmall : c_J * ‖N‖ ^ 2 < m_A)
    {t : ℝ} (ht : t ∈ Icc 0 g.T) {g₁ g₂ : StrongDual ℝ Z₂} {y₁ y₂ : Z₂}
    (hy₁ : ∃ η₁ ∈ (ContinuousLinearMap.precomp ℝ N) '' clarkeSubdiff (J t) (N y₁),
      A t y₁ + η₁ = g₁)
    (hy₂ : ∃ η₂ ∈ (ContinuousLinearMap.precomp ℝ N) '' clarkeSubdiff (J t) (N y₂),
      A t y₂ + η₂ = g₂) :
    ‖y₁ - y₂‖ ≤ (1 / (m_A - c_J * ‖N‖ ^ 2)) * ‖g₁ - g₂‖ := by
  rcases hy₁ with ⟨_, ⟨θ₁, hθ₁, rfl⟩, heq₁⟩
  rcases hy₂ with ⟨_, ⟨θ₂, hθ₂, rfl⟩, heq₂⟩
  obtain ⟨_, _, hAt_all⟩ := (hypA_iff g).mp hA
  obtain ⟨_, hcJ, _, _, _, hJ_relax⟩ := (hypJ_iff g).mp hJ
  have hAt_strong := (hAt_all t ht).2.2
  have hrelax := hJ_relax t ht (N y₁) (N y₂) θ₁ hθ₁ θ₂ hθ₂
  have hgap : 0 < m_A - c_J * ‖N‖ ^ 2 := sub_pos.mpr hsmall
  have hpair_eq :
      (A t y₁ - A t y₂) (y₁ - y₂) + (θ₁ - θ₂) (N y₁ - N y₂) = (g₁ - g₂) (y₁ - y₂) := by
    have hdiff : (A t y₁ - A t y₂) + ContinuousLinearMap.precomp ℝ N (θ₁ - θ₂) = g₁ - g₂ := by
      ext v
      have h1 := DFunLike.congr_fun heq₁ v
      have h2 := DFunLike.congr_fun heq₂ v
      simp only [add_apply, sub_apply,
        ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, map_sub] at h1 h2 ⊢
      linarith
    have hd := DFunLike.congr_fun hdiff (y₁ - y₂)
    simp only [add_apply, ContinuousLinearMap.precomp_apply,
      ContinuousLinearMap.comp_apply] at hd
    rwa [N.map_sub] at hd
  have hN_sq : ‖N y₁ - N y₂‖ ^ 2 ≤ ‖N‖ ^ 2 * ‖y₁ - y₂‖ ^ 2 := by
    calc ‖N y₁ - N y₂‖ ^ 2 = ‖N (y₁ - y₂)‖ ^ 2 := by rw [map_sub]
      _ ≤ (‖N‖ * ‖y₁ - y₂‖) ^ 2 := by gcongr; exact N.le_opNorm (y₁ - y₂)
      _ = ‖N‖ ^ 2 * ‖y₁ - y₂‖ ^ 2 := by ring
  have hlow_J : -c_J * ‖N‖ ^ 2 * ‖y₁ - y₂‖ ^ 2 ≤ (θ₁ - θ₂) (N y₁ - N y₂) := by nlinarith
  have hlow_A : m_A * ‖y₁ - y₂‖ ^ 2 ≤ (A t y₁ - A t y₂) (y₁ - y₂) := hAt_strong.2 y₁ y₂
  have hrhs : (g₁ - g₂) (y₁ - y₂) ≤ ‖g₁ - g₂‖ * ‖y₁ - y₂‖ :=
    (Real.le_norm_self _).trans ((g₁ - g₂).le_opNorm _)
  have hquad : (m_A - c_J * ‖N‖ ^ 2) * ‖y₁ - y₂‖ ^ 2 ≤ ‖g₁ - g₂‖ * ‖y₁ - y₂‖ := by linarith
  rcases (norm_nonneg (y₁ - y₂)).eq_or_lt with hy_zero | hy_pos
  · rw [← hy_zero]
    positivity
  · have hlin : (m_A - c_J * ‖N‖ ^ 2) * ‖y₁ - y₂‖ ≤ ‖g₁ - g₂‖ := by nlinarith
    rw [one_div_mul_eq_div, le_div_iff₀' hgap]
    exact hlin

private lemma exists_loadInclusion_pointwise_of_retract {m : ℕ} {g : ImpulseGrid m}
    {Z₂ Y : Type*} [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂] [TopologicalSpace.SeparableSpace Z₂]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hrefl₂ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z₂))
    (hreflY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {m_A m_J c_J : ℝ}
    {A : ℝ → Z₂ → StrongDual ℝ Z₂} {N : Z₂ →L[ℝ] Y} {J : ℝ → Y → ℝ}
    (hA : HypA g m_A A) (hN : HypN N) (hJ : HypJ g m_J c_J J)
    (hsmall : c_J * ‖N‖ ^ 2 < m_A)
    {t : ℝ} (ht : t ∈ Icc 0 g.T) (g_val : StrongDual ℝ Z₂) :
    ∃ y_t : Z₂, ∃ η ∈ (ContinuousLinearMap.precomp ℝ N) '' clarkeSubdiff (J t) (N y_t),
      A t y_t + η = g_val := by
  obtain ⟨hmA, _, hAt_all⟩ := (hypA_iff g).mp hA
  obtain ⟨hAt_bdd, hAt_demi, hAt_strong⟩ := hAt_all t ht
  obtain ⟨hmJ, hcJ, _, hJt_lip, hJt_growth, hJt_relax⟩ := (hypJ_iff g).mp hJ
  have hT_pseudo : IsPseudomonotoneDual (A t) :=
    hAt_strong.isPseudomonotoneDual_of_isBounded_of_isDemicontinuous hAt_bdd hAt_demi
  have hgap : 0 < m_A - c_J * ‖N‖ ^ 2 := sub_pos.mpr hsmall
  let R₀ : ℝ := (‖g_val‖ + ‖A t 0‖ + m_J * ‖N‖) / (m_A - c_J * ‖N‖ ^ 2)
  have hR₀_nn : 0 ≤ R₀ := div_nonneg (by positivity) hgap.le
  let RY : ℝ := ‖N‖ * R₀ + 1
  have hRY : 0 < RY := by positivity
  let π : Y → Y := radialRetract RY
  have hπ_cont : Continuous π := continuous_radialRetract hRY
  let G_R : Z₂ → Set (StrongDual ℝ Z₂) :=
    fun u ↦ (ContinuousLinearMap.precomp ℝ N) '' clarkeSubdiff (J t) (π (N u))
  have hG_R_growth : ∀ u : Z₂, ∀ η ∈ G_R u, ‖η‖ ≤ 0 * ‖u‖ + m_J * (RY + 1) * ‖N‖ := by
    rintro u _ ⟨θ, hθ, rfl⟩
    have hθ_bd : ‖θ‖ ≤ m_J * (‖π (N u)‖ + 1) := hJt_growth t ht (π (N u)) θ hθ
    calc ‖ContinuousLinearMap.precomp ℝ N θ‖ = ‖θ.comp N‖ := rfl
      _ ≤ ‖θ‖ * ‖N‖ := θ.opNorm_comp_le N
      _ ≤ (m_J * (‖π (N u)‖ + 1)) * ‖N‖ := mul_le_mul_of_nonneg_right hθ_bd (norm_nonneg N)
      _ ≤ (m_J * (RY + 1)) * ‖N‖ := by
          gcongr
          exact radialRetract_norm_le hRY (N u)
      _ = 0 * ‖u‖ + m_J * (RY + 1) * ‖N‖ := by ring
  have hclosed_lift : ∀ {u : ℕ → Z₂} {x : Z₂} {ξ : ℕ → StrongDual ℝ Z₂} {η : StrongDual ℝ Z₂},
      Tendsto (fun n ↦ N (u n)) atTop (𝓝 (N x)) → (∀ n, ξ n ∈ G_R (u n)) →
      (∀ v : Z₂, Tendsto (fun n ↦ ξ n v) atTop (𝓝 (η v))) → η ∈ G_R x := by
    intro u x ξ η hNu hξ hξ_eval
    choose θ hθ_mem hθ_eq using hξ
    have hθ_bdd : ∀ n, ‖θ n‖ ≤ m_J * (RY + 1) := fun n ↦
      (hJt_growth t ht _ (θ n) (hθ_mem n)).trans <|
        mul_le_mul_of_nonneg_left (add_le_add_left (radialRetract_norm_le hRY _) 1) hmJ.le
    obtain ⟨θ₀, -, σ, hσ, hθ₀_lim⟩ := exists_subseq_weak_dual_of_bounded hreflY hθ_bdd
    have hπNu : Tendsto (fun n ↦ π (N (u n))) atTop (𝓝 (π (N x))) :=
      (hπ_cont.tendsto (N x)).comp hNu
    have hθ₀_mem : θ₀ ∈ clarkeSubdiff (J t) (π (N x)) :=
      mem_clarkeSubdiff_of_tendsto_of_tendsto_eval (hJt_lip t ht) (hπNu.comp hσ.tendsto_atTop)
        (fun k ↦ hθ_mem (σ k)) (fun w ↦ tendsto_eval_of_tendsto_toWeakSpace_dual hθ₀_lim w)
    refine ⟨θ₀, hθ₀_mem, ContinuousLinearMap.ext fun v ↦ ?_⟩
    have h1 : Tendsto (fun k ↦ θ (σ k) (N v)) atTop (𝓝 (θ₀ (N v))) :=
      tendsto_eval_of_tendsto_toWeakSpace_dual hθ₀_lim (N v)
    have h2 : Tendsto (fun k ↦ ξ (σ k) v) atTop (𝓝 (η v)) :=
      (hξ_eval v).comp hσ.tendsto_atTop
    have heq : (fun k ↦ θ (σ k) (N v)) = (fun k ↦ ξ (σ k) v) := by
      ext k
      simpa [ContinuousLinearMap.precomp_apply] using DFunLike.congr_fun (hθ_eq (σ k)) v
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hG_R_pseudo : IsSetPseudomonotoneDual G_R := by
    refine ⟨?_, ?_, ?_⟩
    · intro u
      refine ⟨(nonempty_clarkeSubdiff isOpen_univ (hJt_lip t ht) (mem_univ (π (N u)))).image _, ?_,
        isBounded_iff_forall_norm_le.mpr ⟨m_J * (RY + 1) * ‖N‖, fun η hη ↦ by
          simpa using hG_R_growth u η hη⟩,
        (convex_clarkeSubdiff (J t) (π (N u))).linear_image
          (ContinuousLinearMap.precomp ℝ N).toLinearMap⟩
      rw [← isSeqClosed_iff_isClosed]
      exact fun ξ η hξ_mem hξ_lim ↦ hclosed_lift (u := fun _ ↦ u) (x := u) tendsto_const_nhds
        hξ_mem fun v ↦ ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto η).comp hξ_lim
    · intro F _ u x ξ η hu hξ_mem hξ_eval
      exact hclosed_lift ((N.continuous.tendsto (x : Z₂)).comp
        ((F.subtypeL.continuous.tendsto x).comp hu)) hξ_mem hξ_eval
    · intro u x ξ hξ_mem hu _ y
      have hNu : Tendsto (fun n ↦ N (u n)) atTop (𝓝 (N x)) :=
        IsCompactOperator.tendsto_of_tendsto_toWeakSpace (hypN_iff.mp hN) hu
      have hπNu : Tendsto (fun n ↦ π (N (u n))) atTop (𝓝 (π (N x))) :=
        (hπ_cont.tendsto (N x)).comp hNu
      obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ :=
        exists_mem_clarkeSubdiff_apply_eq isOpen_univ (hJt_lip t ht) (mem_univ (π (N x)))
          (N (y - x))
      refine ⟨ContinuousLinearMap.precomp ℝ N θ₀, mem_image_of_mem _ hθ₀_mem, fun ε hε ↦ ?_⟩
      choose θ hθ_mem hθ_eq using hξ_mem
      let Cθ : ℝ := m_J * (RY + 1)
      have hθ_bdd : ∀ n, ‖θ n‖ ≤ Cθ := fun n ↦
        (hJt_growth t ht _ (θ n) (hθ_mem n)).trans <|
          mul_le_mul_of_nonneg_left (add_le_add_left (radialRetract_norm_le hRY _) 1) hmJ.le
      have hterm1 : ∀ᶠ n in atTop, -(ε / 2) ≤ θ n (N (u n) - N x) := by
        have hdist : Tendsto (fun n ↦ ‖N (u n) - N x‖) atTop (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp hNu
        have hprod : Tendsto (fun n ↦ Cθ * ‖N (u n) - N x‖) atTop (𝓝 0) := by
          simpa using hdist.const_mul Cθ
        filter_upwards [hprod.eventually (gt_mem_nhds (half_pos hε))] with n hn
        have hle : |θ n (N (u n) - N x)| ≤ Cθ * ‖N (u n) - N x‖ := by
          calc |θ n (N (u n) - N x)| = ‖θ n (N (u n) - N x)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖θ n‖ * ‖N (u n) - N x‖ := (θ n).le_opNorm _
            _ ≤ Cθ * ‖N (u n) - N x‖ := mul_le_mul_of_nonneg_right (hθ_bdd n) (norm_nonneg _)
        linarith [(abs_le.mp hle).1]
      have hterm2 : ∀ᶠ n in atTop,
          clarkeDirDeriv (J t) (π (N (u n))) (N (y - x)) ≤
            clarkeDirDeriv (J t) (π (N x)) (N (y - x)) + ε / 2 := by
        have hlt : clarkeDirDeriv (J t) (π (N x)) (N (y - x)) <
            clarkeDirDeriv (J t) (π (N x)) (N (y - x)) + ε / 2 :=
          lt_add_of_pos_right _ (half_pos hε)
        have husc := upperSemicontinuousOn_clarkeDirDeriv_left isOpen_univ (hJt_lip t ht)
          (N (y - x)) (π (N x)) (mem_univ _) _ hlt
        rw [nhdsWithin_univ] at husc
        exact (hπNu.eventually husc).mono fun _ hn ↦ hn.le
      filter_upwards [hterm1, hterm2] with n hn1 hn2
      have hξn : ξ n (u n - y) = θ n (N (u n) - N x) - θ n (N (y - x)) := by
        have heq := DFunLike.congr_fun (hθ_eq n) (u n - y)
        rw [← heq, ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
          show u n - y = (u n - x) - (y - x) by abel, N.map_sub, (θ n).map_sub, N.map_sub]
      have hη_val : ContinuousLinearMap.precomp ℝ N θ₀ (x - y) =
          -clarkeDirDeriv (J t) (π (N x)) (N (y - x)) := by
        rw [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
          show x - y = -(y - x) by abel, map_neg, map_neg, hθ₀_eq]
      have hθn_le : θ n (N (y - x)) ≤ clarkeDirDeriv (J t) (π (N (u n))) (N (y - x)) :=
        hθ_mem n (N (y - x))
      linarith
  obtain ⟨y_t, η, ⟨θ, hθ, rfl⟩, heq⟩ :=
    browderHess_surjective hrefl₂ le_rfl (by positivity) hT_pseudo hAt_strong hG_R_pseudo
      hG_R_growth hmA g_val
  obtain ⟨θ₀, hθ₀⟩ := nonempty_clarkeSubdiff isOpen_univ (hJt_lip t ht) (mem_univ (0 : Y))
  obtain ⟨α, hα_pos, hα_le, hπ_eq⟩ := radialRetract_eq_smul hRY (N y_t)
  have hrelax := hJt_relax t ht (π (N y_t)) 0 θ hθ θ₀ hθ₀
  dsimp only [π] at hrelax
  rw [sub_zero, hπ_eq, norm_smul, Real.norm_of_nonneg hα_pos.le, map_smul, smul_eq_mul] at hrelax
  have hlow_J : -c_J * ‖N‖ ^ 2 * ‖y_t‖ ^ 2 ≤ (θ - θ₀) (N y_t) := by
    have ha_sq : α ^ 2 ≤ α := by nlinarith
    have hc_nn : 0 ≤ c_J * ‖N y_t‖ ^ 2 := by positivity
    have h1 : -c_J * ‖N y_t‖ ^ 2 ≤ (θ - θ₀) (N y_t) := by
      have hmul : α * (-c_J * ‖N y_t‖ ^ 2) ≤ α * ((θ - θ₀) (N y_t)) := by nlinarith
      exact le_of_mul_le_mul_left hmul hα_pos
    have h2 : ‖N y_t‖ ^ 2 ≤ ‖N‖ ^ 2 * ‖y_t‖ ^ 2 := by
      calc ‖N y_t‖ ^ 2 ≤ (‖N‖ * ‖y_t‖) ^ 2 := by gcongr; exact N.le_opNorm y_t
        _ = ‖N‖ ^ 2 * ‖y_t‖ ^ 2 := by ring
    nlinarith
  have hlow_A : m_A * ‖y_t‖ ^ 2 ≤ (A t y_t - A t 0) y_t := by
    simpa [sub_zero] using hAt_strong.2 y_t 0
  have hpair_y :
      (A t y_t - A t 0) y_t + (θ - θ₀) (N y_t) =
        (g_val - A t 0 - ContinuousLinearMap.precomp ℝ N θ₀) y_t := by
    have h1 := DFunLike.congr_fun heq y_t
    simp only [add_apply, sub_apply,
      ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply] at h1 ⊢
    linarith
  have hθ₀_bd : ‖ContinuousLinearMap.precomp ℝ N θ₀‖ ≤ m_J * ‖N‖ := by
    calc ‖ContinuousLinearMap.precomp ℝ N θ₀‖ = ‖θ₀.comp N‖ := rfl
      _ ≤ ‖θ₀‖ * ‖N‖ := θ₀.opNorm_comp_le N
      _ ≤ (m_J * (‖(0 : Y)‖ + 1)) * ‖N‖ :=
          mul_le_mul_of_nonneg_right (hJt_growth t ht 0 θ₀ hθ₀) (norm_nonneg N)
      _ = m_J * ‖N‖ := by simp
  have hrhs_y :
      (g_val - A t 0 - ContinuousLinearMap.precomp ℝ N θ₀) y_t ≤
        (‖g_val‖ + ‖A t 0‖ + m_J * ‖N‖) * ‖y_t‖ := by
    have hnorm : ‖g_val - A t 0 - ContinuousLinearMap.precomp ℝ N θ₀‖ ≤
        ‖g_val‖ + ‖A t 0‖ + m_J * ‖N‖ := by
      linarith [norm_sub_le (g_val - A t 0) (ContinuousLinearMap.precomp ℝ N θ₀),
        norm_sub_le g_val (A t 0), hθ₀_bd]
    calc (g_val - A t 0 - ContinuousLinearMap.precomp ℝ N θ₀) y_t
        ≤ ‖(g_val - A t 0 - ContinuousLinearMap.precomp ℝ N θ₀) y_t‖ := Real.le_norm_self _
      _ ≤ ‖g_val - A t 0 - ContinuousLinearMap.precomp ℝ N θ₀‖ * ‖y_t‖ :=
          (g_val - A t 0 - ContinuousLinearMap.precomp ℝ N θ₀).le_opNorm y_t
      _ ≤ (‖g_val‖ + ‖A t 0‖ + m_J * ‖N‖) * ‖y_t‖ :=
          mul_le_mul_of_nonneg_right hnorm (norm_nonneg y_t)
  have hy_norm : ‖y_t‖ ≤ R₀ := by
    rcases (norm_nonneg y_t).eq_or_lt with hy0 | hypos
    · rw [← hy0]; exact hR₀_nn
    · rw [le_div_iff₀' hgap]
      nlinarith
  have hNy_le : ‖N y_t‖ ≤ RY := by
    calc ‖N y_t‖ ≤ ‖N‖ * ‖y_t‖ := N.le_opNorm y_t
      _ ≤ ‖N‖ * R₀ := mul_le_mul_of_nonneg_left hy_norm (norm_nonneg N)
      _ ≤ RY := by dsimp only [RY]; linarith
  have hθ_actual : θ ∈ clarkeSubdiff (J t) (N y_t) := by
    rwa [← radialRetract_eq_self hNy_le]
  exact ⟨y_t, ContinuousLinearMap.precomp ℝ N θ, mem_image_of_mem _ hθ_actual, heq⟩

/-- Pointwise unique solvability of `A(t, y_t) + N^* ∂_C J(t, N y_t) ∋ g_val` for any dual load
`g_val : StrongDual ℝ Z₂` at `t ∈ [0, T]`. -/
theorem existsUnique_loadInclusion_pointwise {m : ℕ} {g : ImpulseGrid m}
    {Z₂ Y : Type*} [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂] [TopologicalSpace.SeparableSpace Z₂]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hrefl₂ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z₂))
    (hreflY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {m_A m_J c_J : ℝ}
    {A : ℝ → Z₂ → StrongDual ℝ Z₂} {N : Z₂ →L[ℝ] Y} {J : ℝ → Y → ℝ}
    (hA : HypA g m_A A) (hN : HypN N) (hJ : HypJ g m_J c_J J)
    (hsmall : c_J * ‖N‖ ^ 2 < m_A)
    {t : ℝ} (ht : t ∈ Icc 0 g.T) (g_val : StrongDual ℝ Z₂) :
    ∃! y_t : Z₂, ∃ η ∈ (ContinuousLinearMap.precomp ℝ N) '' clarkeSubdiff (J t) (N y_t),
      A t y_t + η = g_val := by
  have hex : ∃ y_t : Z₂, ∃ η ∈ (ContinuousLinearMap.precomp ℝ N) '' clarkeSubdiff (J t) (N y_t),
      A t y_t + η = g_val := by
    by_cases hJ_small : m_J * ‖N‖ ^ 2 < m_A
    · obtain ⟨hmA, _, hAt_all⟩ := (hypA_iff g).mp hA
      obtain ⟨hAt_bdd, hAt_demi, hAt_strong⟩ := hAt_all t ht
      obtain ⟨hmJ, _, _, hJt_lip, hJt_growth, _⟩ := (hypJ_iff g).mp hJ
      have hgrowth' : ∀ w : Y, ∀ ζ ∈ clarkeSubdiff (J t) w, ‖ζ‖ ≤ m_J * (1 + ‖w‖) :=
        fun w ζ hζ ↦ by linarith [hJt_growth t ht w ζ hζ]
      exact browderHess_surjective hrefl₂ (mul_nonneg hmJ.le (sq_nonneg _))
        (mul_nonneg hmJ.le (norm_nonneg N))
        (hAt_strong.isPseudomonotoneDual_of_isBounded_of_isDemicontinuous hAt_bdd hAt_demi)
        hAt_strong
        (clarkeComposition_pseudomonotone hreflY (hypN_iff.mp hN) (hJt_lip t ht) hmJ.le hgrowth')
        (fun u η hη ↦ norm_le_of_mem_comp_clarkeSubdiff N hmJ.le hgrowth' u hη)
        hJ_small g_val
    · exact exists_loadInclusion_pointwise_of_retract hrefl₂ hreflY hA hN hJ hsmall ht g_val
  obtain ⟨y_t, hy_t⟩ := hex
  refine ⟨y_t, hy_t, fun y' hy' ↦ ?_⟩
  have hlip := loadInclusion_lipschitz_pointwise hA hJ hsmall ht hy' hy_t
  rw [sub_self, norm_zero, mul_zero] at hlip
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hlip)

/-- Pointwise dual-load solution operator `(t, g_val) ↦ y_t` of
`A(t, y_t) + N^* ∂_C J(t, N y_t) ∋ g_val`, extended by `0` outside `[0, T]`. -/
def loadInclusionSol {m : ℕ} {g : ImpulseGrid m}
    {Z₂ Y : Type*} [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂] [TopologicalSpace.SeparableSpace Z₂]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hrefl₂ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z₂))
    (hreflY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {m_A m_J c_J : ℝ}
    {A : ℝ → Z₂ → StrongDual ℝ Z₂} {N : Z₂ →L[ℝ] Y} {J : ℝ → Y → ℝ}
    (hA : HypA g m_A A) (hN : HypN N) (hJ : HypJ g m_J c_J J)
    (hsmall : c_J * ‖N‖ ^ 2 < m_A)
    (t : ℝ) (g_val : StrongDual ℝ Z₂) : Z₂ :=
  if ht : t ∈ Icc 0 g.T then
    (existsUnique_loadInclusion_pointwise hrefl₂ hreflY hA hN hJ hsmall ht g_val).choose
  else 0

/-- Specification of `loadInclusionSol` on `[0, T]`. -/
theorem loadInclusionSol_spec {m : ℕ} {g : ImpulseGrid m}
    {Z₂ Y : Type*} [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂] [TopologicalSpace.SeparableSpace Z₂]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hrefl₂ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z₂))
    (hreflY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {m_A m_J c_J : ℝ}
    {A : ℝ → Z₂ → StrongDual ℝ Z₂} {N : Z₂ →L[ℝ] Y} {J : ℝ → Y → ℝ}
    (hA : HypA g m_A A) (hN : HypN N) (hJ : HypJ g m_J c_J J)
    (hsmall : c_J * ‖N‖ ^ 2 < m_A)
    {t : ℝ} (ht : t ∈ Icc 0 g.T) (g_val : StrongDual ℝ Z₂) :
    ∃ η ∈ (ContinuousLinearMap.precomp ℝ N) ''
      clarkeSubdiff (J t) (N (loadInclusionSol hrefl₂ hreflY hA hN hJ hsmall t g_val)),
      A t (loadInclusionSol hrefl₂ hreflY hA hN hJ hsmall t g_val) + η = g_val := by
  simp only [loadInclusionSol, ht, ↓reduceDIte]
  exact (existsUnique_loadInclusion_pointwise hrefl₂ hreflY hA hN hJ hsmall ht g_val).choose_spec.1

/-- Uniqueness characterization of `loadInclusionSol` on `[0, T]`. -/
theorem loadInclusionSol_eq_of_spec {m : ℕ} {g : ImpulseGrid m}
    {Z₂ Y : Type*} [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂] [TopologicalSpace.SeparableSpace Z₂]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hrefl₂ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z₂))
    (hreflY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {m_A m_J c_J : ℝ}
    {A : ℝ → Z₂ → StrongDual ℝ Z₂} {N : Z₂ →L[ℝ] Y} {J : ℝ → Y → ℝ}
    (hA : HypA g m_A A) (hN : HypN N) (hJ : HypJ g m_J c_J J)
    (hsmall : c_J * ‖N‖ ^ 2 < m_A)
    {t : ℝ} (ht : t ∈ Icc 0 g.T) {g_val : StrongDual ℝ Z₂} {y_t : Z₂}
    (hy : ∃ η ∈ (ContinuousLinearMap.precomp ℝ N) '' clarkeSubdiff (J t) (N y_t),
      A t y_t + η = g_val) :
    y_t = loadInclusionSol hrefl₂ hreflY hA hN hJ hsmall t g_val := by
  simp only [loadInclusionSol, ht, ↓reduceDIte]
  exact (existsUnique_loadInclusion_pointwise hrefl₂ hreflY hA hN hJ hsmall ht
    g_val).choose_spec.2 y_t hy

/-- Pointwise Lipschitz bound for `loadInclusionSol` in `g_val`. -/
theorem loadInclusionSol_lipschitz {m : ℕ} {g : ImpulseGrid m}
    {Z₂ Y : Type*} [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂] [TopologicalSpace.SeparableSpace Z₂]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hrefl₂ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z₂))
    (hreflY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {m_A m_J c_J : ℝ}
    {A : ℝ → Z₂ → StrongDual ℝ Z₂} {N : Z₂ →L[ℝ] Y} {J : ℝ → Y → ℝ}
    (hA : HypA g m_A A) (hN : HypN N) (hJ : HypJ g m_J c_J J)
    (hsmall : c_J * ‖N‖ ^ 2 < m_A)
    {t : ℝ} (ht : t ∈ Icc 0 g.T) (g₁ g₂ : StrongDual ℝ Z₂) :
    ‖loadInclusionSol hrefl₂ hreflY hA hN hJ hsmall t g₁ -
      loadInclusionSol hrefl₂ hreflY hA hN hJ hsmall t g₂‖ ≤
      (1 / (m_A - c_J * ‖N‖ ^ 2)) * ‖g₁ - g₂‖ :=
  loadInclusion_lipschitz_pointwise hA hJ hsmall ht
    (loadInclusionSol_spec hrefl₂ hreflY hA hN hJ hsmall ht g₁)
    (loadInclusionSol_spec hrefl₂ hreflY hA hN hJ hsmall ht g₂)

/-- Joint `(t, g)` continuity of `loadInclusionSol` on `[0, T] × Z₂^*`, proved directly from
`(HA)`, `(HN)`, `(HJ)`, and `c_J ‖N‖² < m_A` via weak sequential compactness, compact embedding,
proximal relaxed-monotonicity passage to the Clarke subdifferential, and Minty's trick. -/
theorem continuousOn_loadInclusionSol {m : ℕ} {g : ImpulseGrid m}
    {Z₂ Y : Type*} [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂] [TopologicalSpace.SeparableSpace Z₂]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hrefl₂ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z₂))
    (hreflY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {m_A m_J c_J : ℝ}
    {A : ℝ → Z₂ → StrongDual ℝ Z₂} {N : Z₂ →L[ℝ] Y} {J : ℝ → Y → ℝ}
    (hA : HypA g m_A A) (hN : HypN N) (hJ : HypJ g m_J c_J J)
    (hsmall : c_J * ‖N‖ ^ 2 < m_A) :
    ContinuousOn
      (fun p : ℝ × StrongDual ℝ Z₂ ↦
        loadInclusionSol hrefl₂ hreflY hA hN hJ hsmall p.1 p.2)
      (Icc 0 g.T ×ˢ Set.univ) := by
  let L := loadInclusionSol hrefl₂ hreflY hA hN hJ hsmall
  obtain ⟨hmA, hA_cont, hA_all⟩ := (hypA_iff g).mp hA
  obtain ⟨hmJ, hcJ, hJ_cont, hJ_lip, hJ_growth, hJ_relax⟩ := (hypJ_iff g).mp hJ
  have hgap : 0 < m_A - c_J * ‖N‖ ^ 2 := sub_pos.mpr hsmall
  rintro ⟨t₀, g₀⟩ ⟨ht₀, -⟩
  rw [Metric.continuousWithinAt_iff]
  by_contra! hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  choose p hp_mem hp_dist hp_far using
    fun n : ℕ ↦ hbad (1 / ((n : ℝ) + 1)) (by positivity)
  have ht_mem : ∀ n : ℕ, (p n).1 ∈ Icc 0 g.T := fun n ↦ (hp_mem n).1
  have hp_lim : Tendsto p atTop (𝓝 (t₀, g₀)) := by
    rw [Metric.tendsto_nhds]
    intro r hr
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hinv.eventually (gt_mem_nhds hr)] with n hn
    exact (hp_dist n).trans hn
  have ht_lim : Tendsto (fun n ↦ (p n).1) atTop (𝓝 t₀) :=
    (continuous_fst.tendsto (t₀, g₀)).comp hp_lim
  have ht_lim_Icc : Tendsto (fun n ↦ (p n).1) atTop (𝓝[Icc 0 g.T] t₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_lim
      (Eventually.of_forall ht_mem)
  have hg_lim : Tendsto (fun n ↦ (p n).2) atTop (𝓝 g₀) :=
    (continuous_snd.tendsto (t₀, g₀)).comp hp_lim
  let y : ℕ → Z₂ := fun n ↦ L (p n).1 (p n).2
  let y₀ : Z₂ := L t₀ g₀
  have hfar : ∀ n : ℕ, ε ≤ ‖y n - y₀‖ := fun n ↦ by
    simpa [dist_eq_norm, y, y₀, L] using hp_far n
  have hy_spec : ∀ n : ℕ,
      ∃ θ ∈ clarkeSubdiff (J (p n).1) (N (y n)),
        A (p n).1 (y n) + ContinuousLinearMap.precomp ℝ N θ = (p n).2 := fun n ↦ by
    rcases loadInclusionSol_spec hrefl₂ hreflY hA hN hJ hsmall (ht_mem n) (p n).2 with
      ⟨_, ⟨θ, hθ, rfl⟩, heq⟩
    exact ⟨θ, hθ, heq⟩
  choose θ hθ_mem hθ_eq using hy_spec
  obtain ⟨C_A0, hC_A0⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA_cont 0)
  obtain ⟨C_g, hC_g⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_range_of_tendsto (fun n ↦ (p n).2) hg_lim)
  have hCA0_nn : 0 ≤ C_A0 := (norm_nonneg (A 0 0)).trans (hC_A0 0 ⟨le_rfl, g.pos_T.le⟩)
  have hCg_nn : 0 ≤ C_g := (norm_nonneg (p 0).2).trans (hC_g _ (mem_range_self 0))
  let R_y : ℝ := (C_g + C_A0 + m_J * ‖N‖) / (m_A - c_J * ‖N‖ ^ 2)
  have hRy_nn : 0 ≤ R_y := div_nonneg (by positivity) hgap.le
  have hy_norm : ∀ n : ℕ, ‖y n‖ ≤ R_y := by
    intro n
    obtain ⟨θ₀, hθ₀⟩ :=
      nonempty_clarkeSubdiff isOpen_univ (hJ_lip (p n).1 (ht_mem n)) (mem_univ (0 : Y))
    have hrelax := hJ_relax (p n).1 (ht_mem n) (N (y n)) 0 (θ n) (hθ_mem n) θ₀ hθ₀
    rw [sub_zero] at hrelax
    have hN_sq : ‖N (y n)‖ ^ 2 ≤ ‖N‖ ^ 2 * ‖y n‖ ^ 2 := by
      calc ‖N (y n)‖ ^ 2 ≤ (‖N‖ * ‖y n‖) ^ 2 := by gcongr; exact N.le_opNorm (y n)
        _ = ‖N‖ ^ 2 * ‖y n‖ ^ 2 := by ring
    have hlow_J : -c_J * ‖N‖ ^ 2 * ‖y n‖ ^ 2 ≤ (θ n - θ₀) (N (y n)) := by nlinarith
    have hlow_A : m_A * ‖y n‖ ^ 2 ≤ (A (p n).1 (y n) - A (p n).1 0) (y n) := by
      simpa [sub_zero] using (hA_all (p n).1 (ht_mem n)).2.2.2 (y n) 0
    have hpair_y :
        (A (p n).1 (y n) - A (p n).1 0) (y n) + (θ n - θ₀) (N (y n)) =
          ((p n).2 - A (p n).1 0 - ContinuousLinearMap.precomp ℝ N θ₀) (y n) := by
      have h1 := DFunLike.congr_fun (hθ_eq n) (y n)
      simp only [add_apply, sub_apply,
        ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply] at h1 ⊢
      linarith
    have hθ₀_bd : ‖ContinuousLinearMap.precomp ℝ N θ₀‖ ≤ m_J * ‖N‖ := by
      calc ‖ContinuousLinearMap.precomp ℝ N θ₀‖ = ‖θ₀.comp N‖ := rfl
        _ ≤ ‖θ₀‖ * ‖N‖ := θ₀.opNorm_comp_le N
        _ ≤ (m_J * (‖(0 : Y)‖ + 1)) * ‖N‖ :=
            mul_le_mul_of_nonneg_right (hJ_growth (p n).1 (ht_mem n) 0 θ₀ hθ₀) (norm_nonneg N)
        _ = m_J * ‖N‖ := by simp
    have hnorm : ‖(p n).2 - A (p n).1 0 - ContinuousLinearMap.precomp ℝ N θ₀‖ ≤
        C_g + C_A0 + m_J * ‖N‖ := by
      linarith [norm_sub_le ((p n).2 - A (p n).1 0) (ContinuousLinearMap.precomp ℝ N θ₀),
        norm_sub_le (p n).2 (A (p n).1 0), hC_g _ (mem_range_self n),
        hC_A0 (p n).1 (ht_mem n), hθ₀_bd]
    have hrhs :
        ((p n).2 - A (p n).1 0 - ContinuousLinearMap.precomp ℝ N θ₀) (y n) ≤
          (C_g + C_A0 + m_J * ‖N‖) * ‖y n‖ :=
      (Real.le_norm_self _).trans
        ((((p n).2 - A (p n).1 0 - ContinuousLinearMap.precomp ℝ N θ₀).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)))
    rcases (norm_nonneg (y n)).eq_or_lt with hy0 | hypos
    · rw [← hy0]; exact hRy_nn
    · dsimp only [R_y]; rw [le_div_iff₀' hgap]; nlinarith
  let R_θ : ℝ := m_J * (‖N‖ * R_y + 1)
  have hRθ_nn : 0 ≤ R_θ := by positivity
  have hθ_norm : ∀ n : ℕ, ‖θ n‖ ≤ R_θ := fun n ↦ by
    have hNy : ‖N (y n)‖ ≤ ‖N‖ * R_y :=
      (N.le_opNorm (y n)).trans (mul_le_mul_of_nonneg_left (hy_norm n) (norm_nonneg N))
    exact (hJ_growth (p n).1 (ht_mem n) (N (y n)) (θ n) (hθ_mem n)).trans
      (mul_le_mul_of_nonneg_left (by linarith) hmJ.le)
  have hseq_y : IsSeqCompact (toWeakSpace ℝ Z₂ '' closedBall (0 : Z₂) R_y) :=
    isSeqCompact_toWeakSpace_of_isCompact (isCompact_toWeakSpace_closedBall hrefl₂ 0 R_y)
  obtain ⟨-, ⟨y_bar, -, rfl⟩, φ₁, hφ₁, hy_weak₁⟩ :=
    hseq_y (fun n ↦ mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (hy_norm n)))
  obtain ⟨θ_bar, -, φ₂, hφ₂, hθ_weak₂⟩ :=
    exists_subseq_weak_dual_of_bounded hreflY (fun k ↦ hθ_norm (φ₁ k))
  let σ : ℕ → ℕ := φ₁ ∘ φ₂
  have hσ : StrictMono σ := hφ₁.comp hφ₂
  have hy_weak : Tendsto (fun k ↦ toWeakSpace ℝ Z₂ (y (σ k))) atTop
      (𝓝 (toWeakSpace ℝ Z₂ y_bar)) := hy_weak₁.comp hφ₂.tendsto_atTop
  have hθ_weak : Tendsto (fun k ↦ toWeakSpace ℝ (StrongDual ℝ Y) (θ (σ k))) atTop
      (𝓝 (toWeakSpace ℝ (StrongDual ℝ Y) θ_bar)) := hθ_weak₂
  have hNy_lim : Tendsto (fun k ↦ N (y (σ k))) atTop (𝓝 (N y_bar)) :=
    IsCompactOperator.tendsto_of_tendsto_toWeakSpace (hypN_iff.mp hN) hy_weak
  have ht_σ : Tendsto (fun k ↦ (p (σ k)).1) atTop (𝓝[Icc 0 g.T] t₀) :=
    ht_lim_Icc.comp hσ.tendsto_atTop
  have hg_σ : Tendsto (fun k ↦ (p (σ k)).2) atTop (𝓝 g₀) :=
    hg_lim.comp hσ.tendsto_atTop
  have hJ_seq_lim : ∀ {v : ℕ → Y} {v₀ : Y}, Tendsto v atTop (𝓝 v₀) →
      Tendsto (fun k ↦ J (p (σ k)).1 (v k)) atTop (𝓝 (J t₀ v₀)) := by
    intro v v₀ hv_lim
    obtain ⟨R_v, hR_v⟩ := isBounded_iff_forall_norm_le.mp (isBounded_range_of_tendsto v hv_lim)
    let R_all : ℝ := max R_v ‖v₀‖
    have hRv0 : ‖v₀‖ ≤ R_all := le_max_right _ _
    have hRvk : ∀ k : ℕ, ‖v k‖ ≤ R_all := fun k ↦
      (hR_v _ (mem_range_self k)).trans (le_max_left _ _)
    have h1 : Tendsto (fun k ↦ J (p (σ k)).1 (v k) - J (p (σ k)).1 v₀) atTop (𝓝 0) := by
      have hd : Tendsto (fun k ↦ (m_J * (R_all + 1)) * ‖v k - v₀‖) atTop (𝓝 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hv_lim).const_mul (m_J * (R_all + 1))
      refine squeeze_zero_norm (fun k ↦ ?_) hd
      rw [Real.norm_eq_abs]
      exact abs_sub_le_of_hypJ hJ (ht_mem (σ k)) (v k) v₀ (hRvk k) hRv0
    have h2 : Tendsto (fun k ↦ J (p (σ k)).1 v₀) atTop (𝓝 (J t₀ v₀)) :=
      (hJ_cont v₀ t₀ ht₀).tendsto.comp ht_σ
    simpa using h1.add h2
  have hθ_bar_mem : θ_bar ∈ clarkeSubdiff (J t₀) (N y_bar) := by
    intro w
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hlt_cd : clarkeDirDeriv (J t₀) (N y_bar) w <
        clarkeDirDeriv (J t₀) (N y_bar) w + δ / 2 := lt_add_of_pos_right _ (half_pos hδ)
    have hev_prod := Filter.eventually_lt_of_limsup_lt hlt_cd
      (isBoundedUnder_le_clarkeDirDeriv isOpen_univ (hJ_lip t₀ ht₀) (mem_univ (N y_bar)) w)
    have hslice : Tendsto (fun lam : ℝ ↦ (N y_bar, lam)) (𝓝[>] (0 : ℝ))
        (𝓝 (N y_bar) ×ˢ 𝓝[>] (0 : ℝ)) := tendsto_const_nhds.prodMk tendsto_id
    let lam_max : ℝ := min 1 (δ / (2 * (c_J * ‖w‖ ^ 2 + 1)))
    have hlam_max : 0 < lam_max := lt_min zero_lt_one (div_pos hδ (by positivity))
    have hev_lam : ∀ᶠ lam : ℝ in 𝓝[>] (0 : ℝ),
        lam ∈ Ioo 0 lam_max ∧
          (J t₀ (N y_bar + lam • w) - J t₀ (N y_bar)) / lam <
            clarkeDirDeriv (J t₀) (N y_bar) w + δ / 2 :=
      (Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT hlam_max)).and (hslice.eventually hev_prod)
    obtain ⟨lam, ⟨hlam0, hlam_lt⟩, hquot_lt⟩ := hev_lam.exists
    have hquad_lt : c_J * lam * ‖w‖ ^ 2 < δ / 2 := by
      have hle_div : lam < δ / (2 * (c_J * ‖w‖ ^ 2 + 1)) :=
        hlam_lt.trans_le (min_le_right _ _)
      have hmul := (lt_div_iff₀' (by positivity : (0 : ℝ) < 2 * (c_J * ‖w‖ ^ 2 + 1))).mp hle_div
      nlinarith [sq_nonneg ‖w‖]
    have hstep_k : ∀ k : ℕ,
        θ (σ k) w ≤
          (J (p (σ k)).1 (N (y (σ k)) + lam • w) - J (p (σ k)).1 (N (y (σ k)))) / lam +
            c_J * lam * ‖w‖ ^ 2 := by
      intro k
      have hprox := le_sub_add_sq_of_mem_clarkeSubdiff_of_relaxedMonotone
        (hJ_lip (p (σ k)).1 (ht_mem (σ k))) hcJ.le (hJ_relax (p (σ k)).1 (ht_mem (σ k)))
        (hθ_mem (σ k)) (N (y (σ k)) + lam • w)
      rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul,
        Real.norm_of_nonneg hlam0.le, mul_pow] at hprox
      have hdiv : θ (σ k) w ≤
          (J (p (σ k)).1 (N (y (σ k)) + lam • w) - J (p (σ k)).1 (N (y (σ k))) +
            c_J * (lam ^ 2 * ‖w‖ ^ 2)) / lam :=
        (le_div_iff₀' hlam0).mpr hprox
      refine hdiv.trans_eq ?_
      field_simp [hlam0.ne']
    have hrhs_lim : Tendsto
        (fun k ↦ (J (p (σ k)).1 (N (y (σ k)) + lam • w) - J (p (σ k)).1 (N (y (σ k)))) / lam +
          c_J * lam * ‖w‖ ^ 2)
        atTop
        (𝓝 ((J t₀ (N y_bar + lam • w) - J t₀ (N y_bar)) / lam + c_J * lam * ‖w‖ ^ 2)) :=
      (((hJ_seq_lim (hNy_lim.add_const (lam • w))).sub (hJ_seq_lim hNy_lim)).div_const lam).add
        tendsto_const_nhds
    have hθ_lim_w : Tendsto (fun k ↦ θ (σ k) w) atTop (𝓝 (θ_bar w)) :=
      tendsto_eval_of_tendsto_toWeakSpace_dual hθ_weak w
    have hle_lim := le_of_tendsto_of_tendsto hθ_lim_w hrhs_lim (Eventually.of_forall hstep_k)
    linarith
  have hy_norm_lim : Tendsto (fun k ↦ y (σ k)) atTop (𝓝 y_bar) := by
    let C_diff : ℝ := R_y + ‖y_bar‖
    have hdiff_bd : ∀ k : ℕ, ‖y (σ k) - y_bar‖ ≤ C_diff := fun k ↦
      (norm_sub_le _ _).trans (add_le_add (hy_norm (σ k)) le_rfl)
    have ht1 : Tendsto (fun k ↦ ((p (σ k)).2 - g₀) (y (σ k) - y_bar)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_)
        (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hg_σ).mul_const C_diff)
      exact (((p (σ k)).2 - g₀).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hdiff_bd k) (norm_nonneg _))
    have ht2 : Tendsto (fun k ↦ g₀ (y (σ k) - y_bar)) atTop (𝓝 0) := by
      simpa [map_sub, sub_self] using
        (tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hy_weak g₀).sub_const (g₀ y_bar)
    have ht3 : Tendsto (fun k ↦ θ (σ k) (N (y (σ k)) - N y_bar)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_)
        (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hNy_lim).const_mul R_θ)
      exact ((θ (σ k)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hθ_norm (σ k)) (norm_nonneg _))
    have hAy_lim : Tendsto (fun k ↦ A (p (σ k)).1 y_bar) atTop (𝓝 (A t₀ y_bar)) :=
      (hA_cont y_bar t₀ ht₀).tendsto.comp ht_σ
    have ht4 : Tendsto (fun k ↦ (A (p (σ k)).1 y_bar - A t₀ y_bar) (y (σ k) - y_bar))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_)
        (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hAy_lim).mul_const C_diff)
      exact ((A (p (σ k)).1 y_bar - A t₀ y_bar).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hdiff_bd k) (norm_nonneg _))
    have ht5 : Tendsto (fun k ↦ A t₀ y_bar (y (σ k) - y_bar)) atTop (𝓝 0) := by
      simpa [map_sub, sub_self] using
        (tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hy_weak (A t₀ y_bar)).sub_const
          (A t₀ y_bar y_bar)
    have hrhs_zero : Tendsto (fun k ↦
        (1 / m_A) * (((p (σ k)).2 - g₀) (y (σ k) - y_bar) + g₀ (y (σ k) - y_bar) -
          θ (σ k) (N (y (σ k)) - N y_bar) -
          (A (p (σ k)).1 y_bar - A t₀ y_bar) (y (σ k) - y_bar) -
          A t₀ y_bar (y (σ k) - y_bar))) atTop (𝓝 0) := by
      simpa using (((((ht1.add ht2).sub ht3).sub ht4).sub ht5).const_mul (1 / m_A))
    have hsq_zero : Tendsto (fun k ↦ ‖y (σ k) - y_bar‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_zero
        (fun k ↦ sq_nonneg _) fun k ↦ ?_
      have hmon := (hA_all (p (σ k)).1 (ht_mem (σ k))).2.2.2 (y (σ k)) y_bar
      have heq_k := DFunLike.congr_fun (hθ_eq (σ k)) (y (σ k) - y_bar)
      simp only [add_apply, ContinuousLinearMap.precomp_apply,
        ContinuousLinearMap.comp_apply, N.map_sub] at heq_k
      have halg : (A (p (σ k)).1 (y (σ k)) - A (p (σ k)).1 y_bar) (y (σ k) - y_bar) =
          ((p (σ k)).2 - g₀) (y (σ k) - y_bar) + g₀ (y (σ k) - y_bar) -
            θ (σ k) (N (y (σ k)) - N y_bar) -
            (A (p (σ k)).1 y_bar - A t₀ y_bar) (y (σ k) - y_bar) -
            A t₀ y_bar (y (σ k) - y_bar) := by
        simp only [sub_apply]
        linarith
      rw [halg] at hmon
      exact (le_div_iff₀' hmA).mpr hmon |>.trans_eq (one_div_mul_eq_div _ _).symm
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    rw [Real.sqrt_zero] at hsqrt
    exact tendsto_iff_norm_sub_tendsto_zero.mpr <|
      hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hminty : ∀ z : Z₂,
      0 ≤ (g₀ - ContinuousLinearMap.precomp ℝ N θ_bar - A t₀ z) (y_bar - z) := by
    intro z
    have hstep_z : ∀ k : ℕ,
        0 ≤ ((p (σ k)).2 - A (p (σ k)).1 z) (y (σ k) - z) -
          θ (σ k) (N (y (σ k)) - N y_bar) - θ (σ k) (N y_bar - N z) := by
      intro k
      have hmon : 0 ≤ (A (p (σ k)).1 (y (σ k)) - A (p (σ k)).1 z) (y (σ k) - z) :=
        (hA_all (p (σ k)).1 (ht_mem (σ k))).2.2.isMonotoneDual (y (σ k)) z
      have heq_z := DFunLike.congr_fun (hθ_eq (σ k)) (y (σ k) - z)
      simp only [add_apply, ContinuousLinearMap.precomp_apply,
        ContinuousLinearMap.comp_apply] at heq_z
      have hN_split : θ (σ k) (N (y (σ k) - z)) =
          θ (σ k) (N (y (σ k)) - N y_bar) + θ (σ k) (N y_bar - N z) := by
        rw [show N (y (σ k) - z) = (N (y (σ k)) - N y_bar) + (N y_bar - N z) by
          rw [N.map_sub]; abel, map_add]
      simp only [sub_apply] at hmon ⊢
      linarith
    have hAz_lim : Tendsto (fun k ↦ A (p (σ k)).1 z) atTop (𝓝 (A t₀ z)) :=
      (hA_cont z t₀ ht₀).tendsto.comp ht_σ
    have hl1 : Tendsto (fun k ↦ ((p (σ k)).2 - A (p (σ k)).1 z) (y (σ k) - z)) atTop
        (𝓝 ((g₀ - A t₀ z) (y_bar - z))) :=
      (isBoundedBilinearMap_apply.continuous.tendsto (g₀ - A t₀ z, y_bar - z)).comp
        ((hg_σ.sub hAz_lim).prodMk_nhds (hy_norm_lim.sub_const z))
    have hl2 : Tendsto (fun k ↦ θ (σ k) (N (y (σ k)) - N y_bar)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_)
        (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hNy_lim).const_mul R_θ)
      exact ((θ (σ k)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hθ_norm (σ k)) (norm_nonneg _))
    have hl3 : Tendsto (fun k ↦ θ (σ k) (N y_bar - N z)) atTop
        (𝓝 (θ_bar (N y_bar - N z))) :=
      tendsto_eval_of_tendsto_toWeakSpace_dual hθ_weak (N y_bar - N z)
    have hlim_tot := (hl1.sub hl2).sub hl3
    have hge := ge_of_tendsto hlim_tot (Eventually.of_forall hstep_z)
    simp only [sub_zero, sub_apply, ContinuousLinearMap.precomp_apply,
      ContinuousLinearMap.comp_apply, N.map_sub] at hge ⊢
    linarith
  have heq_bar : A t₀ y_bar + ContinuousLinearMap.precomp ℝ N θ_bar = g₀ := by
    have hineq : ∀ v : Z₂,
        A t₀ y_bar v ≤ (g₀ - ContinuousLinearMap.precomp ℝ N θ_bar) v := by
      intro v
      let zseq : ℕ → Z₂ := fun j ↦ y_bar - (1 / ((j : ℝ) + 1)) • v
      have hcoef : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hz_lim : Tendsto zseq atTop (𝓝 y_bar) := by
        have h0 : Tendsto (fun j : ℕ ↦ y_bar - (1 / ((j : ℝ) + 1)) • v) atTop
            (𝓝 (y_bar - (0 : ℝ) • v)) :=
          tendsto_const_nhds.sub (hcoef.smul_const v)
        simpa [zseq] using h0
      have hdemi_lim : Tendsto (fun j ↦ A t₀ (zseq j) v) atTop (𝓝 (A t₀ y_bar v)) :=
        (hA_all t₀ ht₀).2.1 zseq y_bar hz_lim v
      refine le_of_tendsto hdemi_lim (Eventually.of_forall fun j ↦ ?_)
      have hj_pos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      have hm := hminty (zseq j)
      have hsub_z : y_bar - zseq j = (1 / ((j : ℝ) + 1)) • v := by simp [zseq]
      rw [hsub_z, map_smul, smul_eq_mul] at hm
      have hnonneg : 0 ≤ (g₀ - ContinuousLinearMap.precomp ℝ N θ_bar - A t₀ (zseq j)) v :=
        nonneg_of_mul_nonneg_right hm hj_pos
      simp only [sub_apply] at hnonneg ⊢
      linarith
    ext v
    have hpos := hineq v
    have hneg := hineq (-v)
    simp only [map_neg, sub_apply, add_apply] at hpos hneg ⊢
    linarith
  have hy_eq : y_bar = y₀ :=
    loadInclusionSol_eq_of_spec hrefl₂ hreflY hA hN hJ hsmall ht₀
      ⟨ContinuousLinearMap.precomp ℝ N θ_bar, mem_image_of_mem _ hθ_bar_mem, heq_bar⟩
  rw [hy_eq] at hy_norm_lim
  obtain ⟨K, hK⟩ :=
    ((tendsto_iff_norm_sub_tendsto_zero.mp hy_norm_lim).eventually (gt_mem_nhds hε)).exists
  exact not_lt_of_ge (hfar (σ K)) hK

end Helpers

/-! ### 2. Lemma 3.1: Parametric Hemivariational Inclusion (`\label{l3.3rf,e1.sd2}`) -/

section Lemma31

variable {m : ℕ} {g : ImpulseGrid m}
variable {Z₁ Z₂ Y : Type*}
variable [NormedAddCommGroup Z₁]
variable [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Lipschitz dependence for the pointwise hemivariational inclusion (`\label{e3.04a}`)**:
if `y₁, y₂ ∈ Z₂` solve `A(t, yᵢ) + N^* ∂_C J(t, N yᵢ) ∋ g(t, zᵢ)` for `i = 1, 2` at `t ∈ [0, T]`,
then `‖y₁ - y₂‖ ≤ (m_g / (m_A - c_J ‖N‖²)) ‖z₁ - z₂‖`. -/
theorem hemivariational_inclusion_lipschitz_pointwise
    {m_A m_J c_J m_g : ℝ}
    {A : ℝ → Z₂ → StrongDual ℝ Z₂} {N : Z₂ →L[ℝ] Y}
    {J : ℝ → Y → ℝ} {gOp : ℝ → Z₁ → StrongDual ℝ Z₂}
    (hA : HypA g m_A A) (hJ : HypJ g m_J c_J J) (hg : Hypg g m_g gOp)
    (hsmall : c_J * ‖N‖ ^ 2 < m_A)
    {t : ℝ} (ht : t ∈ Icc 0 g.T) {z₁ z₂ : Z₁} {y₁ y₂ : Z₂}
    (hy₁ : ∃ η₁ ∈ (ContinuousLinearMap.precomp ℝ N) '' clarkeSubdiff (J t) (N y₁),
      A t y₁ + η₁ = gOp t z₁)
    (hy₂ : ∃ η₂ ∈ (ContinuousLinearMap.precomp ℝ N) '' clarkeSubdiff (J t) (N y₂),
      A t y₂ + η₂ = gOp t z₂) :
    ‖y₁ - y₂‖ ≤ (m_g / (m_A - c_J * ‖N‖ ^ 2)) * ‖z₁ - z₂‖ := by
  have h1 := loadInclusion_lipschitz_pointwise hA hJ hsmall ht hy₁ hy₂
  have h2 := ((hypg_iff g).mp hg).2.2 t ht z₁ z₂
  have hgap : 0 < m_A - c_J * ‖N‖ ^ 2 := sub_pos.mpr hsmall
  calc ‖y₁ - y₂‖ ≤ (1 / (m_A - c_J * ‖N‖ ^ 2)) * ‖gOp t z₁ - gOp t z₂‖ := h1
    _ ≤ (1 / (m_A - c_J * ‖N‖ ^ 2)) * (m_g * ‖z₁ - z₂‖) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (m_g / (m_A - c_J * ‖N‖ ^ 2)) * ‖z₁ - z₂‖ := by ring

/-- **Pointwise unique solvability of the parametric hemivariational inclusion**:
for each fixed `t ∈ [0, T]` and `z_t : Z₁`, there exists a unique `y_t : Z₂` satisfying
`A(t, y_t) + N^* ∂_C J(t, N y_t) ∋ g(t, z_t)`. -/
theorem existsUnique_hemivariational_inclusion_pointwise
    [TopologicalSpace.SeparableSpace Z₂]
    (hrefl₂ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z₂))
    (hreflY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {m_A m_J c_J m_g : ℝ}
    {A : ℝ → Z₂ → StrongDual ℝ Z₂} {N : Z₂ →L[ℝ] Y}
    {J : ℝ → Y → ℝ} {gOp : ℝ → Z₁ → StrongDual ℝ Z₂}
    (hA : HypA g m_A A) (hN : HypN N) (hJ : HypJ g m_J c_J J) (_hg : Hypg g m_g gOp)
    (hsmall : c_J * ‖N‖ ^ 2 < m_A)
    {t : ℝ} (ht : t ∈ Icc 0 g.T) (z_t : Z₁) :
    ∃! y_t : Z₂, ∃ η ∈ (ContinuousLinearMap.precomp ℝ N) '' clarkeSubdiff (J t) (N y_t),
      A t y_t + η = gOp t z_t :=
  existsUnique_loadInclusion_pointwise hrefl₂ hreflY hA hN hJ hsmall ht (gOp t z_t)

/-- Pointwise solution operator `(t, z_t) ↦ y_t` of the parametric hemivariational inclusion
`A(t, y_t) + N^* ∂_C J(t, N y_t) ∋ g(t, z_t)`, extended by `0` outside `[0, T]`. -/
def pointwiseInclusionSol
    [TopologicalSpace.SeparableSpace Z₂]
    (hrefl₂ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z₂))
    (hreflY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {m_A m_J c_J m_g : ℝ}
    {A : ℝ → Z₂ → StrongDual ℝ Z₂} {N : Z₂ →L[ℝ] Y}
    {J : ℝ → Y → ℝ} {gOp : ℝ → Z₁ → StrongDual ℝ Z₂}
    (hA : HypA g m_A A) (hN : HypN N) (hJ : HypJ g m_J c_J J) (_hg : Hypg g m_g gOp)
    (hsmall : c_J * ‖N‖ ^ 2 < m_A)
    (t : ℝ) (z_t : Z₁) : Z₂ :=
  loadInclusionSol hrefl₂ hreflY hA hN hJ hsmall t (gOp t z_t)

/-- Specification of `pointwiseInclusionSol` on `[0, T]`. -/
theorem pointwiseInclusionSol_spec
    [TopologicalSpace.SeparableSpace Z₂]
    (hrefl₂ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z₂))
    (hreflY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {m_A m_J c_J m_g : ℝ}
    {A : ℝ → Z₂ → StrongDual ℝ Z₂} {N : Z₂ →L[ℝ] Y}
    {J : ℝ → Y → ℝ} {gOp : ℝ → Z₁ → StrongDual ℝ Z₂}
    (hA : HypA g m_A A) (hN : HypN N) (hJ : HypJ g m_J c_J J) (hg : Hypg g m_g gOp)
    (hsmall : c_J * ‖N‖ ^ 2 < m_A)
    {t : ℝ} (ht : t ∈ Icc 0 g.T) (z_t : Z₁) :
    ∃ η ∈ (ContinuousLinearMap.precomp ℝ N) ''
      clarkeSubdiff (J t) (N (pointwiseInclusionSol hrefl₂ hreflY hA hN hJ hg hsmall t z_t)),
      A t (pointwiseInclusionSol hrefl₂ hreflY hA hN hJ hg hsmall t z_t) + η = gOp t z_t :=
  loadInclusionSol_spec hrefl₂ hreflY hA hN hJ hsmall ht (gOp t z_t)

/-- Uniqueness characterization of `pointwiseInclusionSol` on `[0, T]`. -/
theorem pointwiseInclusionSol_eq_of_spec
    [TopologicalSpace.SeparableSpace Z₂]
    (hrefl₂ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z₂))
    (hreflY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {m_A m_J c_J m_g : ℝ}
    {A : ℝ → Z₂ → StrongDual ℝ Z₂} {N : Z₂ →L[ℝ] Y}
    {J : ℝ → Y → ℝ} {gOp : ℝ → Z₁ → StrongDual ℝ Z₂}
    (hA : HypA g m_A A) (hN : HypN N) (hJ : HypJ g m_J c_J J) (hg : Hypg g m_g gOp)
    (hsmall : c_J * ‖N‖ ^ 2 < m_A)
    {t : ℝ} (ht : t ∈ Icc 0 g.T) {z_t : Z₁} {y_t : Z₂}
    (hy : ∃ η ∈ (ContinuousLinearMap.precomp ℝ N) '' clarkeSubdiff (J t) (N y_t),
      A t y_t + η = gOp t z_t) :
    y_t = pointwiseInclusionSol hrefl₂ hreflY hA hN hJ hg hsmall t z_t :=
  loadInclusionSol_eq_of_spec hrefl₂ hreflY hA hN hJ hsmall ht hy

/-- Pointwise Lipschitz estimate for `pointwiseInclusionSol` in `z_t`. -/
theorem pointwiseInclusionSol_lipschitz
    [TopologicalSpace.SeparableSpace Z₂]
    (hrefl₂ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z₂))
    (hreflY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {m_A m_J c_J m_g : ℝ}
    {A : ℝ → Z₂ → StrongDual ℝ Z₂} {N : Z₂ →L[ℝ] Y}
    {J : ℝ → Y → ℝ} {gOp : ℝ → Z₁ → StrongDual ℝ Z₂}
    (hA : HypA g m_A A) (hN : HypN N) (hJ : HypJ g m_J c_J J) (hg : Hypg g m_g gOp)
    (hsmall : c_J * ‖N‖ ^ 2 < m_A)
    {t : ℝ} (ht : t ∈ Icc 0 g.T) (z₁ z₂ : Z₁) :
    ‖pointwiseInclusionSol hrefl₂ hreflY hA hN hJ hg hsmall t z₁ -
      pointwiseInclusionSol hrefl₂ hreflY hA hN hJ hg hsmall t z₂‖ ≤
      (m_g / (m_A - c_J * ‖N‖ ^ 2)) * ‖z₁ - z₂‖ :=
  hemivariational_inclusion_lipschitz_pointwise hA hJ hg hsmall ht
    (pointwiseInclusionSol_spec hrefl₂ hreflY hA hN hJ hg hsmall ht z₁)
    (pointwiseInclusionSol_spec hrefl₂ hreflY hA hN hJ hg hsmall ht z₂)

/-- Continuity of `t ↦ pointwiseInclusionSol ... t (u t)` along any subset `s ⊆ [0, T]` on which
`u : ℝ → Z₁` is continuous, proved directly under `(HA)`, `(HN)`, `(HJ)`, `(Hg)` and
`c_J ‖N‖² < m_A`. -/
theorem continuousOn_pointwiseInclusionSol_of_continuousOn
    [TopologicalSpace.SeparableSpace Z₂]
    (hrefl₂ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z₂))
    (hreflY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {m_A m_J c_J m_g : ℝ}
    {A : ℝ → Z₂ → StrongDual ℝ Z₂} {N : Z₂ →L[ℝ] Y}
    {J : ℝ → Y → ℝ} {gOp : ℝ → Z₁ → StrongDual ℝ Z₂}
    (hA : HypA g m_A A) (hN : HypN N) (hJ : HypJ g m_J c_J J) (hg : Hypg g m_g gOp)
    (hsmall : c_J * ‖N‖ ^ 2 < m_A)
    {s : Set ℝ} (hs : s ⊆ Icc 0 g.T) {u : ℝ → Z₁} (hu : ContinuousOn u s) :
    ContinuousOn
      (fun t ↦ pointwiseInclusionSol hrefl₂ hreflY hA hN hJ hg hsmall t (u t)) s := by
  obtain ⟨hmg, hg_cont, hg_lip⟩ := (hypg_iff g).mp hg
  have hg_s : ContinuousOn (fun t ↦ gOp t (u t)) s := by
    intro t₀ ht₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have h1 : ∀ᶠ t in 𝓝[s] t₀, dist (gOp t (u t₀)) (gOp t₀ (u t₀)) < ε / 2 :=
      ((hg_cont (u t₀)).mono hs t₀ ht₀).eventually (Metric.ball_mem_nhds _ (half_pos hε))
    have h2 : ∀ᶠ t in 𝓝[s] t₀, m_g * dist (u t) (u t₀) < ε / 2 := by
      filter_upwards [(hu t₀ ht₀).eventually
        (Metric.ball_mem_nhds _ (div_pos (half_pos hε) hmg))] with t ht
      exact (lt_div_iff₀' hmg).mp ht
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (h1.and h2)
    refine ⟨δ, hδ_pos, fun t ht_s hdist ↦ ?_⟩
    obtain ⟨ha1, ha2⟩ := hδ ⟨hdist, ht_s⟩
    have hlip : dist (gOp t (u t)) (gOp t (u t₀)) ≤ m_g * dist (u t) (u t₀) := by
      simpa [dist_eq_norm] using hg_lip t (hs ht_s) (u t) (u t₀)
    calc dist (gOp t (u t)) (gOp t₀ (u t₀))
        ≤ dist (gOp t (u t)) (gOp t (u t₀)) + dist (gOp t (u t₀)) (gOp t₀ (u t₀)) :=
          dist_triangle _ _ _
      _ ≤ m_g * dist (u t) (u t₀) + dist (gOp t (u t₀)) (gOp t₀ (u t₀)) := by gcongr
      _ < ε / 2 + ε / 2 := add_lt_add ha2 ha1
      _ = ε := add_halves ε
  exact (continuousOn_loadInclusionSol hrefl₂ hreflY hA hN hJ hsmall).comp
    (continuousOn_id.prodMk hg_s) (fun t ht ↦ ⟨hs ht, mem_univ _⟩)

/-- Solution operator `ImpulsiveCont g Z₁ → ImpulsiveCont g Z₂` mapping `z` to the unique
impulsive-continuous solution `y` of
`A(t, y(t)) + N^* ∂_C J(t, N y(t)) ∋ g(t, z(t))` on `[0, T]`. -/
def inclusionSolOp
    [TopologicalSpace.SeparableSpace Z₂]
    (hrefl₂ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z₂))
    (hreflY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {m_A m_J c_J m_g : ℝ}
    {A : ℝ → Z₂ → StrongDual ℝ Z₂} {N : Z₂ →L[ℝ] Y}
    {J : ℝ → Y → ℝ} {gOp : ℝ → Z₁ → StrongDual ℝ Z₂}
    (hA : HypA g m_A A) (hN : HypN N) (hJ : HypJ g m_J c_J J) (hg : Hypg g m_g gOp)
    (hsmall : c_J * ‖N‖ ^ 2 < m_A)
    (z : ImpulsiveCont g Z₁) : ImpulsiveCont g Z₂ :=
  z.compOfContinuousOnLipschitz
    (pointwiseInclusionSol hrefl₂ hreflY hA hN hJ hg hsmall)
    (div_nonneg ((hypg_iff g).mp hg).1.le (sub_pos.mpr hsmall).le)
    (fun _ ↦ continuousOn_pointwiseInclusionSol_of_continuousOn hrefl₂ hreflY hA hN hJ hg
      hsmall Subset.rfl continuousOn_const)
    (fun _ ht x₁ x₂ ↦ pointwiseInclusionSol_lipschitz hrefl₂ hreflY hA hN hJ hg hsmall ht x₁ x₂)

/-- Pointwise evaluation formula for `inclusionSolOp` on `[0, T]`. -/
theorem inclusionSolOp_apply
    [TopologicalSpace.SeparableSpace Z₂]
    (hrefl₂ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z₂))
    (hreflY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {m_A m_J c_J m_g : ℝ}
    {A : ℝ → Z₂ → StrongDual ℝ Z₂} {N : Z₂ →L[ℝ] Y}
    {J : ℝ → Y → ℝ} {gOp : ℝ → Z₁ → StrongDual ℝ Z₂}
    (hA : HypA g m_A A) (hN : HypN N) (hJ : HypJ g m_J c_J J) (hg : Hypg g m_g gOp)
    (hsmall : c_J * ‖N‖ ^ 2 < m_A)
    (z : ImpulsiveCont g Z₁) {t : ℝ} (ht : t ∈ Icc 0 g.T) :
    inclusionSolOp hrefl₂ hreflY hA hN hJ hg hsmall z t =
      pointwiseInclusionSol hrefl₂ hreflY hA hN hJ hg hsmall t (z t) :=
  z.compOfContinuousOnLipschitz_apply _ _ _ _ ht

/-- Specification of `inclusionSolOp`: `inclusionSolOp ... z` solves the hemivariational inclusion
at every `t ∈ [0, T]`. -/
theorem inclusionSolOp_spec
    [TopologicalSpace.SeparableSpace Z₂]
    (hrefl₂ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z₂))
    (hreflY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {m_A m_J c_J m_g : ℝ}
    {A : ℝ → Z₂ → StrongDual ℝ Z₂} {N : Z₂ →L[ℝ] Y}
    {J : ℝ → Y → ℝ} {gOp : ℝ → Z₁ → StrongDual ℝ Z₂}
    (hA : HypA g m_A A) (hN : HypN N) (hJ : HypJ g m_J c_J J) (hg : Hypg g m_g gOp)
    (hsmall : c_J * ‖N‖ ^ 2 < m_A)
    (z : ImpulsiveCont g Z₁) {t : ℝ} (ht : t ∈ Icc 0 g.T) :
    ∃ η ∈ (ContinuousLinearMap.precomp ℝ N) ''
      clarkeSubdiff (J t) (N (inclusionSolOp hrefl₂ hreflY hA hN hJ hg hsmall z t)),
      A t (inclusionSolOp hrefl₂ hreflY hA hN hJ hg hsmall z t) + η = gOp t (z t) := by
  rw [inclusionSolOp_apply hrefl₂ hreflY hA hN hJ hg hsmall z ht]
  exact pointwiseInclusionSol_spec hrefl₂ hreflY hA hN hJ hg hsmall ht (z t)

/-- **Lemma 3.1 (`\label{l3.3rf,e1.sd2}`)**: for any `z : ImpulsiveCont g Z₁`, there exists a
unique `y : ImpulsiveCont g Z₂` solving `A(t, y(t)) + N^* ∂_C J(t, N y(t)) ∋ g(t, z(t))` for all
`t ∈ [0, T]`, and solutions `y₁, y₂` corresponding to `z₁, z₂` satisfy
`‖y₁(t) - y₂(t)‖ ≤ (m_g / (m_A - c_J ‖N‖²)) ‖z₁(t) - z₂(t)‖` for all `t ∈ [0, T]`. -/
theorem existsUnique_hemivariational_inclusion
    [TopologicalSpace.SeparableSpace Z₂]
    (hrefl₂ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z₂))
    (hreflY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {m_A m_J c_J m_g : ℝ}
    {A : ℝ → Z₂ → StrongDual ℝ Z₂} {N : Z₂ →L[ℝ] Y}
    {J : ℝ → Y → ℝ} {gOp : ℝ → Z₁ → StrongDual ℝ Z₂}
    (hA : HypA g m_A A) (hN : HypN N) (hJ : HypJ g m_J c_J J) (hg : Hypg g m_g gOp)
    (hsmall : c_J * ‖N‖ ^ 2 < m_A) :
    (∀ z : ImpulsiveCont g Z₁,
      ∃! y : ImpulsiveCont g Z₂, ∀ t ∈ Icc 0 g.T,
        ∃ η ∈ (ContinuousLinearMap.precomp ℝ N) '' clarkeSubdiff (J t) (N (y t)),
          A t (y t) + η = gOp t (z t)) ∧
    (∀ z₁ z₂ : ImpulsiveCont g Z₁, ∀ y₁ y₂ : ImpulsiveCont g Z₂,
      (∀ t ∈ Icc 0 g.T,
        ∃ η₁ ∈ (ContinuousLinearMap.precomp ℝ N) '' clarkeSubdiff (J t) (N (y₁ t)),
          A t (y₁ t) + η₁ = gOp t (z₁ t)) →
      (∀ t ∈ Icc 0 g.T,
        ∃ η₂ ∈ (ContinuousLinearMap.precomp ℝ N) '' clarkeSubdiff (J t) (N (y₂ t)),
          A t (y₂ t) + η₂ = gOp t (z₂ t)) →
      ∀ t ∈ Icc 0 g.T, ‖y₁ t - y₂ t‖ ≤ (m_g / (m_A - c_J * ‖N‖ ^ 2)) * ‖z₁ t - z₂ t‖) := by
  refine ⟨fun z ↦ ⟨inclusionSolOp hrefl₂ hreflY hA hN hJ hg hsmall z,
    fun t ht ↦ inclusionSolOp_spec hrefl₂ hreflY hA hN hJ hg hsmall z ht,
    fun y' hy' ↦ ImpulsiveCont.ext_Icc fun t ht ↦ ?_⟩,
    fun z₁ z₂ y₁ y₂ hy₁ hy₂ t ht ↦
      hemivariational_inclusion_lipschitz_pointwise hA hJ hg hsmall ht (hy₁ t ht) (hy₂ t ht)⟩
  rw [inclusionSolOp_apply hrefl₂ hreflY hA hN hJ hg hsmall z ht]
  exact pointwiseInclusionSol_eq_of_spec hrefl₂ hreflY hA hN hJ hg hsmall ht (hy' t ht)

end Lemma31

/-! ### 3. Theorem 3.1: Existence and Uniqueness for FIDHVI (`\label{hv+zxdl}`) -/

section Theorem31

variable {m : ℕ} {g : ImpulseGrid m}
variable {Z₁ Z₂ Y : Type*}
variable [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [CompleteSpace Z₁]
variable [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂] [TopologicalSpace.SeparableSpace Z₂]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Theorem 3.1 (`\label{hv+zxdl}`, mild integral-inclusion formulation)**: under hypotheses
`(HA)`, `(Hf)`, `(HN)`, `(HJ)`, `(Hg)`, `(HO)`, for any initial state `z₀ : Z₁` and impulse maps
`Θ : Fin m → Z₁ → Z₁`, Problem 2.1 admits a unique mild solution
`(z, y) : ImpulsiveCont g Z₁ × ImpulsiveCont g Z₂`. -/
theorem existsUnique_fidhvi
    (hrefl₂ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z₂))
    (hreflY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {κ p M₁ m_A m_J c_J m_g : ℝ} {φ : ℝ → ℝ}
    {f : ℝ → Z₁ → Z₂ → Z₁} {A : ℝ → Z₂ → StrongDual ℝ Z₂}
    {N : Z₂ →L[ℝ] Y} {J : ℝ → Y → ℝ} {gOp : ℝ → Z₁ → StrongDual ℝ Z₂}
    (hA : HypA g m_A A) (hf : Hypf g κ p M₁ φ f) (hN : HypN N)
    (hJ : HypJ g m_J c_J J) (hg : Hypg g m_g gOp) (hO : HypO g κ M₁ m_A c_J m_g N)
    (Θ : Fin m → Z₁ → Z₁) (z₀ : Z₁) :
    ∃! sol : ImpulsiveCont g Z₁ × ImpulsiveCont g Z₂,
      IsFIDHVIMildSolution κ z₀ Θ f A N J gOp sol.1 sol.2 := by
  obtain ⟨hsmall, _⟩ := (hypO_iff g).mp hO
  obtain ⟨hmg, _, _⟩ := (hypg_iff g).mp hg
  obtain ⟨hp, hpκ, hκ1, hM₁, hf_cont, hf_lip, hφ_mem, hφ_nn, hf_dom⟩ := (hypf_iff g).mp hf
  let S := pointwiseInclusionSol hrefl₂ hreflY hA hN hJ hg hsmall
  let L_S : ℝ := m_g / (m_A - c_J * ‖N‖ ^ 2)
  have hLS_nn : 0 ≤ L_S := div_nonneg hmg.le (sub_pos.mpr hsmall).le
  let F_red : ℝ → Z₁ → Z₁ := fun s x ↦ f s x (S s x)
  let L_red : ℝ := M₁ * (1 + L_S)
  have hL_red : 0 ≤ L_red := mul_nonneg hM₁.le (by linarith)
  have hS_cont : ∀ x : Z₁, ContinuousOn (fun s ↦ S s x) (Icc 0 g.T) := fun x ↦
    continuousOn_pointwiseInclusionSol_of_continuousOn hrefl₂ hreflY hA hN hJ hg hsmall
      Subset.rfl continuousOn_const
  have hF_cont : ∀ x : Z₁, ContinuousOn (fun s ↦ F_red s x) (Icc 0 g.T) := by
    intro x t₀ ht₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let δ_tol : ℝ := ε / (2 * M₁)
    have hδ_tol : 0 < δ_tol := div_pos hε (by positivity)
    have h1 : ∀ᶠ t in 𝓝[Icc 0 g.T] t₀, ‖f t x (S t₀ x) - f t₀ x (S t₀ x)‖ < ε / 2 := by
      simpa only [dist_eq_norm] using
        Metric.tendsto_nhds.mp (hf_cont x (S t₀ x) t₀ ht₀) (ε / 2) (half_pos hε)
    have h2 : ∀ᶠ t in 𝓝[Icc 0 g.T] t₀, M₁ * ‖S t x - S t₀ x‖ < ε / 2 := by
      filter_upwards [Metric.tendsto_nhds.mp (hS_cont x t₀ ht₀) δ_tol hδ_tol] with t ht
      rw [dist_eq_norm] at ht
      have hmul : M₁ * ‖S t x - S t₀ x‖ < M₁ * δ_tol := mul_lt_mul_of_pos_left ht hM₁
      have hsimp : M₁ * δ_tol = ε / 2 := by dsimp only [δ_tol]; field_simp
      linarith
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (h1.and h2)
    refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
    obtain ⟨ht1, ht2⟩ := hδ ⟨hdist, ht⟩
    rw [dist_eq_norm]
    have hlip : ‖f t x (S t x) - f t x (S t₀ x)‖ ≤ M₁ * ‖S t x - S t₀ x‖ := by
      simpa using hf_lip t ht x x (S t x) (S t₀ x)
    have heq_f : F_red t x - F_red t₀ x =
        (f t x (S t x) - f t x (S t₀ x)) + (f t x (S t₀ x) - f t₀ x (S t₀ x)) := by
      dsimp only [F_red]; abel
    calc ‖F_red t x - F_red t₀ x‖
        ≤ ‖f t x (S t x) - f t x (S t₀ x)‖ + ‖f t x (S t₀ x) - f t₀ x (S t₀ x)‖ := by
          rw [heq_f]; exact norm_add_le _ _
      _ ≤ M₁ * ‖S t x - S t₀ x‖ + ‖f t x (S t₀ x) - f t₀ x (S t₀ x)‖ := by gcongr
      _ < ε / 2 + ε / 2 := add_lt_add ht2 ht1
      _ = ε := add_halves ε
  have hF_lip : ∀ t ∈ Icc 0 g.T, ∀ x₁ x₂ : Z₁, ‖F_red t x₁ - F_red t x₂‖ ≤ L_red * ‖x₁ - x₂‖ := by
    intro t ht x₁ x₂
    have h1 := hf_lip t ht x₁ x₂ (S t x₁) (S t x₂)
    have h2 := pointwiseInclusionSol_lipschitz hrefl₂ hreflY hA hN hJ hg hsmall ht x₁ x₂
    have hm1 : 0 ≤ M₁ := hM₁.le
    calc ‖F_red t x₁ - F_red t x₂‖
        ≤ M₁ * (‖x₁ - x₂‖ + ‖S t x₁ - S t x₂‖) := h1
      _ ≤ M₁ * (‖x₁ - x₂‖ + L_S * ‖x₁ - x₂‖) := by gcongr
      _ = L_red * ‖x₁ - x₂‖ := by dsimp only [L_red]; ring
  have hF_dom : ∀ t ∈ Icc 0 g.T, ∀ x : Z₁, ‖F_red t x‖ ≤ φ t := fun t ht x ↦
    hf_dom t ht x (S t x)
  obtain ⟨z_sol, hz_eq, hz_uniq⟩ := existsUnique_impulsive_fractional_volterra
    hp hpκ hκ1 hL_red hφ_mem hφ_nn hF_cont hF_lip hF_dom
    (z₀ := z₀) (Θ := Θ)
  let y_sol : ImpulsiveCont g Z₂ := inclusionSolOp hrefl₂ hreflY hA hN hJ hg hsmall z_sol
  refine ⟨(z_sol, y_sol), (isFIDHVIMildSolution_iff _ _ _ _ _ _ _ _ _ _).mpr
      ⟨fun t ht ↦ ?_, fun t ht ↦
        inclusionSolOp_spec hrefl₂ hreflY hA hN hJ hg hsmall z_sol ht⟩, ?_⟩
  · have hy_eq : ∀ s ∈ Icc 0 g.T, y_sol s = S s (z_sol s) := fun s hs ↦
      inclusionSolOp_apply hrefl₂ hreflY hA hN hJ hg hsmall z_sol hs
    have hrl : riemannLiouvilleIntegral κ 0 (fun s ↦ f s (z_sol s) (y_sol s)) t =
        riemannLiouvilleIntegral κ 0 (fun s ↦ F_red s (z_sol s)) t :=
      riemannLiouvilleIntegral_congr fun s hs ↦ by
        have hs' : s ∈ Icc 0 g.T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        simp [F_red, hy_eq s hs']
    rw [hrl]
    exact hz_eq t ht
  · intro sol' hsol'
    rcases sol' with ⟨z', y'⟩
    obtain ⟨hz'_int, hy'_incl⟩ := (isFIDHVIMildSolution_iff _ _ _ _ _ _ _ _ _ _).mp hsol'
    have hy'_eq : ∀ s ∈ Icc 0 g.T, y' s = S s (z' s) := fun s hs ↦
      pointwiseInclusionSol_eq_of_spec hrefl₂ hreflY hA hN hJ hg hsmall hs (hy'_incl s hs)
    have hz'_red : ∀ t ∈ Icc 0 g.T,
        z' t = z₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), Θ i (z' (g.node i)) +
          riemannLiouvilleIntegral κ 0 (fun s ↦ F_red s (z' s)) t := by
      intro t ht
      have hrl : riemannLiouvilleIntegral κ 0 (fun s ↦ f s (z' s) (y' s)) t =
          riemannLiouvilleIntegral κ 0 (fun s ↦ F_red s (z' s)) t :=
        riemannLiouvilleIntegral_congr fun s hs ↦ by
          have hs' : s ∈ Icc 0 g.T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
          simp [F_red, hy'_eq s hs']
      rw [← hrl]
      exact hz'_int t ht
    have hz'_eq : z' = z_sol := hz_uniq z' hz'_red
    have hy'_imp : y' = y_sol := ImpulsiveCont.ext_Icc fun t ht ↦ by
      rw [hy'_eq t ht, hz'_eq, inclusionSolOp_apply hrefl₂ hreflY hA hN hJ hg hsmall z_sol ht]
    exact Prod.ext hz'_eq hy'_imp

/-- **Theorem 3.1 (`\label{hv+zxdl}`) under literal printed `(HN)` (`HypNStrong`)**:
immediate specialization of `existsUnique_fidhvi` when `N` is both compact and surjective. -/
theorem existsUnique_fidhvi_of_strong
    (hrefl₂ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z₂))
    (hreflY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {κ p M₁ m_A m_J c_J m_g : ℝ} {φ : ℝ → ℝ}
    {f : ℝ → Z₁ → Z₂ → Z₁} {A : ℝ → Z₂ → StrongDual ℝ Z₂}
    {N : Z₂ →L[ℝ] Y} {J : ℝ → Y → ℝ} {gOp : ℝ → Z₁ → StrongDual ℝ Z₂}
    (hA : HypA g m_A A) (hf : Hypf g κ p M₁ φ f) (hN : HypNStrong N)
    (hJ : HypJ g m_J c_J J) (hg : Hypg g m_g gOp) (hO : HypO g κ M₁ m_A c_J m_g N)
    (Θ : Fin m → Z₁ → Z₁) (z₀ : Z₁) :
    ∃! sol : ImpulsiveCont g Z₁ × ImpulsiveCont g Z₂,
      IsFIDHVIMildSolution κ z₀ Θ f A N J gOp sol.1 sol.2 :=
  existsUnique_fidhvi hrefl₂ hreflY hA hf (hypN_iff.mpr (hypNStrong_iff.mp hN).1) hJ hg hO Θ z₀

/-- **Theorem 3.1 (`\label{hv+zxdl}`) in regularized Caputo differential form
(`IsFIDHVIDiffSolution`)**: under `(HA)`, `(Hf)`, `(HN)`, `(HJ)`, `(Hg)`, `(HO)` alone, for any
initial state `z₀ : Z₁` and impulse maps `Θ : Fin m → Z₁ → Z₁`, Problem 2.1 admits a unique
regularized Caputo differential solution `(z, y) : ImpulsiveCont g Z₁ × ImpulsiveCont g Z₂`. -/
theorem existsUnique_fidhvi_diff
    (hrefl₂ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z₂))
    (hreflY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {κ p M₁ m_A m_J c_J m_g : ℝ} {φ : ℝ → ℝ}
    {f : ℝ → Z₁ → Z₂ → Z₁} {A : ℝ → Z₂ → StrongDual ℝ Z₂}
    {N : Z₂ →L[ℝ] Y} {J : ℝ → Y → ℝ} {gOp : ℝ → Z₁ → StrongDual ℝ Z₂}
    (hA : HypA g m_A A) (hf : Hypf g κ p M₁ φ f) (hN : HypN N)
    (hJ : HypJ g m_J c_J J) (hg : Hypg g m_g gOp) (hO : HypO g κ M₁ m_A c_J m_g N)
    (Θ : Fin m → Z₁ → Z₁) (z₀ : Z₁) :
    ∃! sol : ImpulsiveCont g Z₁ × ImpulsiveCont g Z₂,
      IsFIDHVIDiffSolution κ z₀ Θ f A N J gOp sol.1 sol.2 := by
  obtain ⟨hp, hpκ, hκ1, _, _, _, _, _, _⟩ := (hypf_iff g).mp hf
  obtain ⟨_, _, _, hJ_lip, _, _⟩ := (hypJ_iff g).mp hJ
  have hequiv : ∀ sol : ImpulsiveCont g Z₁ × ImpulsiveCont g Z₂,
      IsFIDHVIDiffSolution κ z₀ Θ f A N J gOp sol.1 sol.2 ↔
        IsFIDHVIMildSolution κ z₀ Θ f A N J gOp sol.1 sol.2 := fun sol ↦
    isFIDHVIDiffSolution_iff_isFIDHVIMildSolution (hp.trans hpκ) hκ1
      (hf.isImpulsiveCont_comp sol.1 sol.2) hJ_lip
  obtain ⟨sol, hsol, huniq⟩ := existsUnique_fidhvi hrefl₂ hreflY hA hf hN hJ hg hO Θ z₀
  exact ⟨sol, (hequiv sol).mpr hsol, fun sol' hsol' ↦ huniq sol' ((hequiv sol').mp hsol')⟩

end Theorem31

end Papers.arxiv_2011_07789
