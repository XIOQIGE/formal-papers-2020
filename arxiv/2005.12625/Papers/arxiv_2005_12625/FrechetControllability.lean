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

public import Papers.arxiv_2005_12625.Defs
public import Papers.arxiv_2005_12625.LinearizedSystem

import PaperLib.Probability.SPDE.StochasticWave.Gronwall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Papers.arxiv_2005_12625.ExactControllability
import TauCeti.Analysis.Calculus.FDeriv.Remainder

/-!
# Fréchet Differentiability of the Controllability Map and Main Theorem (Theorem 10)

Formalization of Section 4 (Lemma 7, Theorem 8, Theorem 9, and Theorem 10) of Bernd Kolar and
Markus Schöberl, *Linearized Controllability Analysis of Semilinear Partial Differential Equations*
(`arXiv:2005.12625v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2005_12625.exists_ball_controllabilityMap_bound`: a priori uniform trajectory
  bound `‖S_t(u)‖ ≤ δ` on a small control ball `Metric.ball 0 r ⊆ U_set`.
* `Papers.arxiv_2005_12625.controllabilityMap_lipschitzOn_of_traj_bound`,
  `Papers.arxiv_2005_12625.exists_ball_controllabilityMap_lipschitz_at`, and
  `Papers.arxiv_2005_12625.exists_ball_controllabilityMap_lipschitz`: Lemma 7
  (`lem:SolutionMapContinuous`), local Lipschitz continuity of `u ↦ S_t(u)` in `L²` around every
  reference control `\bar{u} ∈ U_set` and on any uniformly bounded trajectory subset.
* `Papers.arxiv_2005_12625.hasFDerivAt_controllabilityMap` and
  `Papers.arxiv_2005_12625.fderiv_controllabilityMap_eq`: Theorem 8 (`thm:FrechetDerivative`),
  Fréchet differentiability of `u ↦ S_t(u)` at every `\bar{u} ∈ U_set` with derivative equal to
  the linearized controllability map `L_t(\bar{u})`.
* `Papers.arxiv_2005_12625.exists_ball_fderiv_controllabilityMap_lipschitz` and
  `Papers.arxiv_2005_12625.isContFrechetDifferentiableOn_controllabilityMap`: Theorem 9
  (`thm:ContinuousFrechet`), local Lipschitz continuity of `u ↦ DS_t(u)` around every
  `\bar{u} ∈ U_set` and continuous Fréchet differentiability of `u ↦ S_t(u)` on all of `U_set`.
* `Papers.arxiv_2005_12625.locallyExactlyControllableOn_of_linearlyExactlyControllableOn`:
  Theorem 10 (Main Theorem), local exact controllability of the semilinear system under `(B1)`
  and `(B2)` from exact controllability of its linearization at the origin.

## Source correspondence

* `MTNS2020_sub.tex` (`arXiv:2005.12625v1`; compiled under `ifacconf.cls` shared `thm` counter):
  - Section 4 Lemma 7 (`lem:SolutionMapContinuous`, `MTNS2020_sub.tex:668-760`) —
    `exists_ball_controllabilityMap_bound`, `controllabilityMap_lipschitzOn_of_traj_bound`,
    `exists_ball_controllabilityMap_lipschitz_at`, `exists_ball_controllabilityMap_lipschitz`.
  - Section 4 Theorem 8 (`thm:FrechetDerivative`, `MTNS2020_sub.tex:768-958`) —
    `hasFDerivAt_controllabilityMap`, `fderiv_controllabilityMap_eq`.
  - Section 4 Theorem 9 (`thm:ContinuousFrechet`, `MTNS2020_sub.tex:1070-1146`) —
    `exists_ball_fderiv_controllabilityMap_lipschitz`,
    `isContFrechetDifferentiableOn_controllabilityMap`.
  - Section 4 Theorem 10 (Main Theorem, `MTNS2020_sub.tex:1149-1160`) —
    `locallyExactlyControllableOn_of_linearlyExactlyControllableOn`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open PaperLib
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2005_12625

/-! ### Private analytic, compactness-tube, and integral helpers -/

section Helpers

variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup U] [NormedSpace ℝ U]

private lemma integrableOn_Ioc_of_cont {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {τ : ℝ} (hg : ContinuousOn g (Icc 0 τ)) : IntegrableOn g (Ioc 0 τ) volume :=
  hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self

omit [CompleteSpace X] [NormedSpace ℝ U] in
private lemma setIntegral_norm_le_sqrt_mul_norm_of_le {τ t : ℝ} (ht : t ∈ Icc 0 τ)
    (u : Lp U 2 (volume.restrict (Ioc 0 τ))) : ∫ s in Ioc 0 t, ‖u s‖ ≤ Real.sqrt τ * ‖u‖ := by
  have hτ : 0 ≤ τ := ht.1.trans ht.2
  have : IsFiniteMeasure (volume.restrict (Ioc 0 τ)) := ⟨by simp⟩
  have hu1 : Integrable (u : ℝ → U) (volume.restrict (Ioc 0 τ)) :=
    (Lp.memLp u).integrable one_le_two
  have h1 : ENNReal.ofReal (∫ s in Ioc 0 τ, ‖u s‖) ≤ ENNReal.ofReal (Real.sqrt τ * ‖u‖) := by
    rw [ofReal_integral_norm_eq_lintegral_eNorm hu1,
      ← eLpNorm_one_eq_lintegral_eNorm hu1.aestronglyMeasurable]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos one_le_two zero_lt_one).trans ?_
    rw [Lp.norm_def, ENNReal.ofReal_mul (Real.sqrt_nonneg τ),
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u), Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hτ (by norm_num), mul_comm]
  exact (setIntegral_mono_set hu1.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
    (Ioc_subset_Ioc_right ht.2).eventuallySubset).trans
    ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg τ) (norm_nonneg u))).mp h1)

omit [CompleteSpace X] in
private lemma norm_fderiv_le_on_closedBall {f : X → X} {δ : ℝ} {L₀ : ℝ≥0}
    (hδ : 0 ≤ δ) (hlip : LipschitzOnWith L₀ (fderiv ℝ f) (Metric.closedBall (0 : X) δ))
    {x : X} (hx : x ∈ Metric.closedBall (0 : X) δ) :
    ‖fderiv ℝ f x‖ ≤ L₀ * δ + ‖fderiv ℝ f 0‖ := by
  have h1 := hlip.norm_sub_le hx (Metric.mem_closedBall_self hδ); rw [sub_zero] at h1
  exact ((norm_le_insert (fderiv ℝ f 0) (fderiv ℝ f x)).trans_eq (add_comm _ _)).trans
    (add_le_add_left ((norm_sub_rev _ _).trans_le (h1.trans (mul_le_mul_of_nonneg_left
      (by simpa [dist_eq_norm] using hx) L₀.coe_nonneg))) ‖fderiv ℝ f 0‖)

omit [CompleteSpace X] in
private lemma norm_sub_le_on_closedBall {f : X → X} {δ L₀ : ℝ}
    (hf : IsContFrechetDifferentiable f) (hδ : 0 ≤ δ) (hL₀ : 0 ≤ L₀)
    (hlip : LipschitzOnWith ⟨L₀, hL₀⟩ (fderiv ℝ f) (Metric.closedBall (0 : X) δ))
    {x₁ x₂ : X} (hx₁ : x₁ ∈ Metric.closedBall (0 : X) δ)
    (hx₂ : x₂ ∈ Metric.closedBall (0 : X) δ) :
    ‖f x₁ - f x₂‖ ≤ (L₀ * δ + ‖fderiv ℝ f 0‖) * ‖x₁ - x₂‖ :=
  (convex_closedBall (0 : X) δ).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ isFrechetDifferentiableAt_iff_differentiableAt.mp (hf.1 y))
    (fun _ hy ↦ norm_fderiv_le_on_closedBall hδ hlip hy) hx₂ hx₁

omit [CompleteSpace X] in
private lemma exists_tube_lipschitz_of_contFrechet {f : X → X} {x : ℝ → X} {τ : ℝ}
    (hτ : 0 ≤ τ) (hf : IsContFrechetDifferentiable f) (hx : ContinuousOn x (Icc 0 τ)) :
    ∃ (ε L_f : ℝ), 0 < ε ∧ 0 ≤ L_f ∧
      (∀ s ∈ Icc 0 τ, ∀ y ∈ Metric.closedBall (x s) ε, ‖fderiv ℝ f y‖ ≤ L_f) ∧
      ∀ s ∈ Icc 0 τ, ∀ y₁ ∈ Metric.closedBall (x s) ε, ∀ y₂ ∈ Metric.closedBall (x s) ε,
        ‖f y₁ - f y₂‖ ≤ L_f * ‖y₁ - y₂‖ := by
  let K : Set X := x '' Icc 0 τ
  have hK_comp : IsCompact K := isCompact_Icc.image_of_continuousOn hx
  have hK_ne : K.Nonempty := ⟨x 0, 0, ⟨le_rfl, hτ⟩, rfl⟩
  have hrad : ∀ p : K, ∃ r : ℝ, 0 < r ∧
      ∀ y ∈ Metric.ball p.1 (2 * r), ‖fderiv ℝ f y‖ ≤ ‖fderiv ℝ f p.1‖ + 1 := fun p ↦ by
    obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp (hf.2.continuousAt (x := p.1)) 1 zero_lt_one
    refine ⟨δ / 2, half_pos hδ, fun y hy ↦ ?_⟩
    have hy' : dist y p.1 < δ := by
      have h2 : 2 * (δ / 2) = δ := by ring
      simpa [Metric.mem_ball, h2] using hy
    have h1 : ‖fderiv ℝ f y - fderiv ℝ f p.1‖ < 1 := by
      simpa [dist_eq_norm] using hdist hy'
    have h2 := norm_sub_norm_le (fderiv ℝ f y) (fderiv ℝ f p.1)
    linarith
  choose r hr_pos hr_bound using hrad
  obtain ⟨F, hF_cov⟩ := hK_comp.elim_finite_subcover (fun p : K ↦ Metric.ball p.1 (r p))
    (fun _ ↦ Metric.isOpen_ball)
    (fun p hp ↦ Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hr_pos _)⟩)
  have hF_ne : F.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hK_ne
    have hmem := hF_cov hp₀
    simp only [mem_iUnion] at hmem
    obtain ⟨q, hqF, _⟩ := hmem
    exact ⟨q, hqF⟩
  let ε : ℝ := F.inf' hF_ne r
  let L_f : ℝ := F.sup' hF_ne (fun p ↦ ‖fderiv ℝ f p.1‖ + 1)
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hF_ne).mpr fun p _ ↦ hr_pos p
  have hLf_nonneg : 0 ≤ L_f := by
    obtain ⟨p₀, hp₀⟩ := hF_ne
    exact (by positivity : (0 : ℝ) ≤ ‖fderiv ℝ f p₀.1‖ + 1).trans
      (Finset.le_sup' (f := fun p : K ↦ ‖fderiv ℝ f p.1‖ + 1) hp₀)
  have hDf_le : ∀ s ∈ Icc 0 τ, ∀ y ∈ Metric.closedBall (x s) ε, ‖fderiv ℝ f y‖ ≤ L_f := by
    intro s hs y hy
    have hmem := hF_cov ⟨s, hs, rfl⟩
    simp only [mem_iUnion] at hmem
    obtain ⟨p, hpF, hxs_ball⟩ := hmem
    have hε_le : ε ≤ r p := Finset.inf'_le r hpF
    have hy_ball : y ∈ Metric.ball p.1 (2 * r p) := by
      rw [Metric.mem_ball] at hxs_ball ⊢
      rw [Metric.mem_closedBall] at hy
      have htri := dist_triangle y (x s) p.1
      linarith
    exact (hr_bound p y hy_ball).trans
      (Finset.le_sup' (f := fun q : K ↦ ‖fderiv ℝ f q.1‖ + 1) hpF)
  refine ⟨ε, L_f, hε_pos, hLf_nonneg, hDf_le, fun s hs y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  exact (convex_closedBall (x s) ε).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ isFrechetDifferentiableAt_iff_differentiableAt.mp (hf.1 y))
    (fun y hy ↦ hDf_le s hs y hy) hy₂ hy₁

omit [CompleteSpace X] in
private lemma exists_tube_fderiv_lipschitz_of_locallyLipschitz {f : X → X} {x : ℝ → X} {τ : ℝ}
    (hτ : 0 ≤ τ) (hf : IsContFrechetDifferentiable f) (hB2 : HasLocallyLipschitzFDeriv f)
    (hx : ContinuousOn x (Icc 0 τ)) :
    ∃ (ε : ℝ) (L₀ : ℝ≥0) (c₁ : ℝ), 0 < ε ∧ 0 ≤ c₁ ∧
      (∀ s ∈ Icc 0 τ, ∀ y ∈ Metric.closedBall (x s) ε, ‖fderiv ℝ f y‖ ≤ c₁) ∧
      (∀ s ∈ Icc 0 τ, LipschitzOnWith L₀ (fderiv ℝ f) (Metric.closedBall (x s) ε)) ∧
      (∀ s ∈ Icc 0 τ, ∀ y₁ ∈ Metric.closedBall (x s) ε, ∀ y₂ ∈ Metric.closedBall (x s) ε,
        ‖f y₁ - f y₂‖ ≤ c₁ * ‖y₁ - y₂‖) := by
  let K : Set X := x '' Icc 0 τ
  have hK_comp : IsCompact K := isCompact_Icc.image_of_continuousOn hx
  have hK_ne : K.Nonempty := ⟨x 0, 0, ⟨le_rfl, hτ⟩, rfl⟩
  have hloc : ∀ p : K, ∃ (r : ℝ) (K_p : ℝ≥0), 0 < r ∧
      LipschitzOnWith K_p (fderiv ℝ f) (Metric.ball p.1 (2 * r)) := fun p ↦ by
    obtain ⟨K_p, s_p, hs_p, hlip_p⟩ := hB2 p.1
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hs_p
    refine ⟨δ / 2, K_p, half_pos hδ, hlip_p.mono ?_⟩
    have h2 : 2 * (δ / 2) = δ := by ring
    simpa [h2] using hsub
  choose r Kp hr_pos hlip_p using hloc
  obtain ⟨F, hF_cov⟩ := hK_comp.elim_finite_subcover (fun p : K ↦ Metric.ball p.1 (r p))
    (fun _ ↦ Metric.isOpen_ball)
    (fun p hp ↦ Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hr_pos _)⟩)
  have hF_ne : F.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hK_ne
    have hmem := hF_cov hp₀
    simp only [mem_iUnion] at hmem
    obtain ⟨q, hqF, _⟩ := hmem
    exact ⟨q, hqF⟩
  let ε : ℝ := F.inf' hF_ne r
  let L₀nn : ℝ≥0 := F.sup' hF_ne Kp
  let c₁ : ℝ := F.sup' hF_ne (fun p ↦ ‖fderiv ℝ f p.1‖ + (Kp p : ℝ) * (2 * r p))
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hF_ne).mpr fun p _ ↦ hr_pos p
  have hc₁_nonneg : 0 ≤ c₁ := by
    obtain ⟨p₀, hp₀⟩ := hF_ne
    have hterm : 0 ≤ ‖fderiv ℝ f p₀.1‖ + (Kp p₀ : ℝ) * (2 * r p₀) := by
      have := hr_pos p₀; positivity
    exact hterm.trans
      (Finset.le_sup' (f := fun p : K ↦ ‖fderiv ℝ f p.1‖ + (Kp p : ℝ) * (2 * r p)) hp₀)
  have hsub_ball : ∀ s ∈ Icc 0 τ, ∃ p ∈ F,
      Metric.closedBall (x s) ε ⊆ Metric.ball p.1 (2 * r p) := by
    intro s hs
    have hmem := hF_cov ⟨s, hs, rfl⟩
    simp only [mem_iUnion] at hmem
    obtain ⟨p, hpF, hxs_ball⟩ := hmem
    refine ⟨p, hpF, fun y hy ↦ ?_⟩
    have hε_le : ε ≤ r p := Finset.inf'_le r hpF
    rw [Metric.mem_ball] at hxs_ball ⊢
    rw [Metric.mem_closedBall] at hy
    have htri := dist_triangle y (x s) p.1
    linarith
  have hDf_le : ∀ s ∈ Icc 0 τ, ∀ y ∈ Metric.closedBall (x s) ε, ‖fderiv ℝ f y‖ ≤ c₁ := by
    intro s hs y hy
    obtain ⟨p, hpF, hsub⟩ := hsub_ball s hs
    have hy_ball : y ∈ Metric.ball p.1 (2 * r p) := hsub hy
    have hp_ball : p.1 ∈ Metric.ball p.1 (2 * r p) :=
      Metric.mem_ball_self (by linarith [hr_pos p])
    have hdiff : ‖fderiv ℝ f y - fderiv ℝ f p.1‖ ≤ (Kp p : ℝ) * (2 * r p) := by
      have h1 := (hlip_p p).norm_sub_le hy_ball hp_ball
      have hy_dist : ‖y - p.1‖ < 2 * r p := by
        simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
      exact h1.trans (mul_le_mul_of_nonneg_left hy_dist.le (Kp p).coe_nonneg)
    have h2 := norm_sub_norm_le (fderiv ℝ f y) (fderiv ℝ f p.1)
    have h3 : ‖fderiv ℝ f y‖ ≤ ‖fderiv ℝ f p.1‖ + (Kp p : ℝ) * (2 * r p) := by linarith
    exact h3.trans
      (Finset.le_sup' (f := fun q : K ↦ ‖fderiv ℝ f q.1‖ + (Kp q : ℝ) * (2 * r q)) hpF)
  have hDf_lip : ∀ s ∈ Icc 0 τ, LipschitzOnWith L₀nn (fderiv ℝ f) (Metric.closedBall (x s) ε) := by
    intro s hs
    obtain ⟨p, hpF, hsub⟩ := hsub_ball s hs
    exact ((hlip_p p).mono hsub).weaken (Finset.le_sup' Kp hpF)
  refine ⟨ε, L₀nn, c₁, hε_pos, hc₁_nonneg, hDf_le, hDf_lip, fun s hs y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  exact (convex_closedBall (x s) ε).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ isFrechetDifferentiableAt_iff_differentiableAt.mp (hf.1 y))
    (fun y hy ↦ hDf_le s hs y hy) hy₂ hy₁

omit [CompleteSpace X] in
private lemma integrableOn_ctrlForcing {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X}
    {f : X → X} {τ : ℝ} {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))}
    (hU : HasUniqueCtrlMildSolutionsOn S B f τ U_set) (hf : IsContFrechetDifferentiable f)
    {u : Lp U 2 (volume.restrict (Ioc 0 τ))} (hu : u ∈ U_set) :
    IntegrableOn (fun s ↦ f (controllabilityMap S B f τ s u) + B (u s)) (Ioc 0 τ) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioc 0 τ)) := ⟨by simp⟩
  exact (integrableOn_Ioc_of_cont ((isFrechetDifferentiable_iff_differentiable.mp
    hf.1).continuous.comp_continuousOn (continuousOn_controllabilityMap_time hU hu))).add
    (B.integrable_comp ((Lp.memLp u).integrable one_le_two))

private lemma integrableOn_linForcing {S : StronglyContinuousSemigroup X}
    {B : U →L[ℝ] X} {f : X → X} {τ : ℝ} {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))}
    (hτ : 0 ≤ τ) (hf : IsContFrechetDifferentiable f)
    (hU : HasUniqueCtrlMildSolutionsOn S B f τ U_set)
    {u_bar : Lp U 2 (volume.restrict (Ioc 0 τ))} (hu_bar : u_bar ∈ U_set)
    (Δu : Lp U 2 (volume.restrict (Ioc 0 τ))) :
    IntegrableOn (fun s ↦ fderiv ℝ f (controllabilityMap S B f τ s u_bar)
      (linearizedControllabilityMap S B f τ u_bar s Δu) + B (Δu s)) (Ioc 0 τ) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioc 0 τ)) := ⟨by simp⟩
  exact (integrableOn_Ioc_of_cont
    ((hf.2.comp_continuousOn (continuousOn_controllabilityMap_time hU hu_bar)).clm_apply
      (isTimeVariantLinearMildSolution_linearizedControllabilityMap
        hτ hf hU hu_bar Δu).continuousOn)).add
    (B.integrable_comp ((Lp.memLp Δu).integrable one_le_two))

private lemma controllabilityMap_sub_eq_integral {S : StronglyContinuousSemigroup X}
    {B : U →L[ℝ] X} {f : X → X} {τ q : ℝ} {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))}
    (hU : HasUniqueCtrlMildSolutionsOn S B f τ U_set) (hf : IsContFrechetDifferentiable f)
    {u₁ u₂ : Lp U 2 (volume.restrict (Ioc 0 τ))} (hu₁ : u₁ ∈ U_set) (hu₂ : u₂ ∈ U_set)
    (hq : q ∈ Icc 0 τ) :
    controllabilityMap S B f τ q u₁ - controllabilityMap S B f τ q u₂ =
      ∫ s in Ioc 0 q, S.realOperator (q - s)
        ((f (controllabilityMap S B f τ s u₁) - f (controllabilityMap S B f τ s u₂)) +
          B ((u₁ - u₂ : Lp U 2 (volume.restrict (Ioc 0 τ))) s)) := by
  rw [controllabilityMap_eq_integral hU hu₁ hq, controllabilityMap_eq_integral hU hu₂ hq,
    intervalIntegral.integral_of_le hq.1, intervalIntegral.integral_of_le hq.1, ← integral_sub
      (SemilinearControl.integrableOn_semigroup_apply S (integrableOn_ctrlForcing hU hf hu₁) hq)
      (SemilinearControl.integrableOn_semigroup_apply S (integrableOn_ctrlForcing hU hf hu₂) hq)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hq.2)
    (Lp.coeFn_sub u₁ u₂)] with s hs
  rw [hs, Pi.sub_apply, ← map_sub, map_sub B]; congr 1; abel

private lemma linearizedControllabilityMap_sub_eq_integral
    {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {f : X → X} {τ q : ℝ}
    {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))}
    (hτ : 0 ≤ τ) (hf : IsContFrechetDifferentiable f)
    (hU : HasUniqueCtrlMildSolutionsOn S B f τ U_set)
    {u₁ u₂ : Lp U 2 (volume.restrict (Ioc 0 τ))} (hu₁ : u₁ ∈ U_set) (hu₂ : u₂ ∈ U_set)
    (Δu : Lp U 2 (volume.restrict (Ioc 0 τ))) (hq : q ∈ Icc 0 τ) :
    linearizedControllabilityMap S B f τ u₁ q Δu - linearizedControllabilityMap S B f τ u₂ q Δu =
      ∫ s in Ioc 0 q, S.realOperator (q - s)
        (fderiv ℝ f (controllabilityMap S B f τ s u₁)
            (linearizedControllabilityMap S B f τ u₁ s Δu -
              linearizedControllabilityMap S B f τ u₂ s Δu) +
          (fderiv ℝ f (controllabilityMap S B f τ s u₁) -
            fderiv ℝ f (controllabilityMap S B f τ s u₂))
            (linearizedControllabilityMap S B f τ u₂ s Δu)) := by
  rw [linearizedControllabilityMap_eq_integral hτ hf hU hu₁ Δu hq,
    linearizedControllabilityMap_eq_integral hτ hf hU hu₂ Δu hq,
    intervalIntegral.integral_of_le hq.1, intervalIntegral.integral_of_le hq.1, ← integral_sub
      (SemilinearControl.integrableOn_semigroup_apply S
        (integrableOn_linForcing hτ hf hU hu₁ Δu) hq)
      (SemilinearControl.integrableOn_semigroup_apply S
        (integrableOn_linForcing hτ hf hU hu₂ Δu) hq)]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  rw [← map_sub, add_sub_add_right_eq_sub, sub_apply, map_sub (fderiv ℝ f _)]; congr 1; abel

private lemma integral_semigroup_norm_le {S : StronglyContinuousSemigroup X} {g : ℝ → X}
    {b : ℝ → ℝ} {τ q M : ℝ} (hq : q ∈ Icc 0 τ) (hM : 0 ≤ M)
    (hS : ∀ s ∈ Icc 0 τ, ‖S.realOperator s‖ ≤ M)
    (hg_int : IntegrableOn g (Ioc 0 τ) volume) (hb_int : IntegrableOn b (Ioc 0 q) volume)
    (hgb : ∀ s ∈ Ioc 0 q, ‖g s‖ ≤ b s) :
    ‖∫ s in Ioc 0 q, S.realOperator (q - s) (g s)‖ ≤ M * ∫ s in Ioc 0 q, b s :=
  (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
    (SemilinearControl.integrableOn_semigroup_apply S hg_int hq).norm
    (hb_int.const_mul M) measurableSet_Ioc fun s hs ↦
      ((S.realOperator (q - s)).le_opNorm _).trans (mul_le_mul
        (hS (q - s) ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, hq.2]⟩)
        (hgb s hs) (norm_nonneg _) hM)).trans_eq (integral_const_mul M b))

private lemma integral_semigroup_add_const_le {S : StronglyContinuousSemigroup X} {g : ℝ → X}
    {φ : ℝ → ℝ} {τ q M a b : ℝ} (hq : q ∈ Icc 0 τ) (hM : 0 ≤ M) (hb : 0 ≤ b)
    (hS : ∀ s ∈ Icc 0 τ, ‖S.realOperator s‖ ≤ M)
    (hg_int : IntegrableOn g (Ioc 0 τ) volume) (hφ_cont : ContinuousOn φ (Icc 0 τ))
    (hgb : ∀ s ∈ Ioc 0 q, ‖g s‖ ≤ a * φ s + b) :
    ‖∫ s in Ioc 0 q, S.realOperator (q - s) (g s)‖ ≤
      M * b * τ + (M * a) * ∫ s in (0 : ℝ)..q, φ s := by
  have : IsFiniteMeasure (volume.restrict (Ioc 0 q)) := ⟨by simp⟩
  have hφ_int : IntegrableOn φ (Ioc 0 q) volume :=
    (integrableOn_Ioc_of_cont hφ_cont).mono_set (Ioc_subset_Ioc_right hq.2)
  have hint := integral_semigroup_norm_le hq hM hS hg_int
    ((hφ_int.const_mul a).add (integrableOn_const (hs := measure_Ioc_lt_top.ne))) hgb
  simp only [Pi.add_apply] at hint
  rw [integral_add (hφ_int.const_mul a) (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
    integral_const_mul, setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hq.1, smul_eq_mul] at hint
  rw [intervalIntegral.integral_of_le hq.1]
  have hqb : q * b ≤ τ * b := mul_le_mul_of_nonneg_right hq.2 hb
  nlinarith

private lemma gronwall_bound_at_tau {φ : ℝ → ℝ} {τ C K : ℝ}
    (hφ : ContinuousOn φ (Icc 0 τ)) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hgron : ∀ r ∈ Icc 0 τ, φ r ≤ C + K * ∫ s in (0 : ℝ)..r, φ s)
    {t : ℝ} (ht : t ∈ Icc 0 τ) : φ t ≤ C * Real.exp (K * τ) :=
  (ProbabilityTheory.le_mul_exp_of_continuousOn_integral_gronwall hφ hK hgron t ht).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK)) hC)

private lemma controllabilityMap_sub_le_on_tube
    {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {f : X → X}
    {τ t_end M L_f ε : ℝ} {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))}
    (hU : HasUniqueCtrlMildSolutionsOn S B f τ U_set) (hf : IsContFrechetDifferentiable f)
    (ht_end : t_end ∈ Icc 0 τ) (hM0 : 0 ≤ M)
    (hM : ∀ s ∈ Icc 0 τ, ‖S.realOperator s‖ ≤ M) (hLf0 : 0 ≤ L_f)
    {u_bar u₁ u₂ : Lp U 2 (volume.restrict (Ioc 0 τ))}
    (hu₁ : u₁ ∈ U_set) (hu₂ : u₂ ∈ U_set)
    (hlip_tube : ∀ s ∈ Icc 0 τ,
      ∀ y₁ ∈ Metric.closedBall (controllabilityMap S B f τ s u_bar) ε,
      ∀ y₂ ∈ Metric.closedBall (controllabilityMap S B f τ s u_bar) ε,
      ‖f y₁ - f y₂‖ ≤ L_f * ‖y₁ - y₂‖)
    (htube₁ : ∀ s ∈ Icc 0 t_end,
      controllabilityMap S B f τ s u₁ ∈ Metric.closedBall (controllabilityMap S B f τ s u_bar) ε)
    (htube₂ : ∀ s ∈ Icc 0 t_end,
      controllabilityMap S B f τ s u₂ ∈ Metric.closedBall (controllabilityMap S B f τ s u_bar) ε)
    {t : ℝ} (ht : t ∈ Icc 0 t_end) :
    ‖controllabilityMap S B f τ t u₁ - controllabilityMap S B f τ t u₂‖ ≤
      (M * ‖B‖ * Real.sqrt τ * Real.exp (M * L_f * τ)) * ‖u₁ - u₂‖ := by
  let d : ℝ → ℝ := fun r ↦ ‖controllabilityMap S B f τ r u₁ - controllabilityMap S B f τ r u₂‖
  have hd_cont : ContinuousOn d (Icc 0 τ) :=
    ((continuousOn_controllabilityMap_time hU hu₁).sub
      (continuousOn_controllabilityMap_time hU hu₂)).norm
  have : IsFiniteMeasure (volume.restrict (Ioc 0 τ)) := ⟨by simp⟩
  have hdiff_int : IntegrableOn
      (fun s ↦ (f (controllabilityMap S B f τ s u₁) - f (controllabilityMap S B f τ s u₂)) +
        B ((u₁ - u₂ : Lp U 2 (volume.restrict (Ioc 0 τ))) s)) (Ioc 0 τ) volume :=
    (integrableOn_Ioc_of_cont
      (((isFrechetDifferentiable_iff_differentiable.mp hf.1).continuous.comp_continuousOn
        (continuousOn_controllabilityMap_time hU hu₁)).sub
        ((isFrechetDifferentiable_iff_differentiable.mp hf.1).continuous.comp_continuousOn
          (continuousOn_controllabilityMap_time hU hu₂)))).add
      (B.integrable_comp ((Lp.memLp (u₁ - u₂)).integrable one_le_two))
  have hgron : ∀ r ∈ Icc 0 t_end,
      d r ≤ (M * ‖B‖ * Real.sqrt τ * ‖u₁ - u₂‖) + (M * L_f) * ∫ s in (0 : ℝ)..r, d s := by
    intro r hr
    have hrτ : r ∈ Icc 0 τ := ⟨hr.1, hr.2.trans ht_end.2⟩
    have hdr_int : IntegrableOn d (Ioc 0 r) volume :=
      (integrableOn_Ioc_of_cont hd_cont).mono_set (Ioc_subset_Ioc_right hrτ.2)
    have hur_int : IntegrableOn
        (fun s ↦ ‖(u₁ - u₂ : Lp U 2 (volume.restrict (Ioc 0 τ))) s‖) (Ioc 0 r) volume :=
      ((Lp.memLp (u₁ - u₂)).integrable one_le_two).norm.mono_measure
        (Measure.restrict_mono (Ioc_subset_Ioc_right hrτ.2) le_rfl)
    have hint : d r ≤ M * ∫ s in Ioc 0 r,
        (L_f * d s + ‖B‖ * ‖(u₁ - u₂ : Lp U 2 (volume.restrict (Ioc 0 τ))) s‖) := by
      dsimp only [d]; rw [controllabilityMap_sub_eq_integral hU hf hu₁ hu₂ hrτ]
      refine integral_semigroup_norm_le hrτ hM0 hM hdiff_int
        ((hdr_int.const_mul L_f).add (hur_int.const_mul ‖B‖)) fun s hs ↦ ?_
      have hs_end : s ∈ Icc 0 t_end := ⟨hs.1.le, hs.2.trans hr.2⟩
      have hs_τ : s ∈ Icc 0 τ := ⟨hs.1.le, hs_end.2.trans ht_end.2⟩
      exact (norm_add_le _ _).trans (add_le_add
        (hlip_tube s hs_τ _ (htube₁ s hs_end) _ (htube₂ s hs_end)) (B.le_opNorm _))
    rw [integral_add (hdr_int.const_mul L_f) (hur_int.const_mul ‖B‖),
      integral_const_mul, integral_const_mul] at hint
    rw [intervalIntegral.integral_of_le hr.1]
    have hu_bound := setIntegral_norm_le_sqrt_mul_norm_of_le hrτ (u₁ - u₂)
    nlinarith [mul_nonneg hM0 (norm_nonneg B)]
  have hstep := ProbabilityTheory.le_mul_exp_of_continuousOn_integral_gronwall
    (hd_cont.mono (Icc_subset_Icc_right ht_end.2)) (mul_nonneg hM0 hLf0) hgron t ht
  have hexp : Real.exp (M * L_f * t) ≤ Real.exp (M * L_f * τ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans ht_end.2) (mul_nonneg hM0 hLf0))
  exact (hstep.trans (mul_le_mul_of_nonneg_left hexp (by positivity))).trans_eq (by ring)

private lemma exists_ball_tube_and_lipschitz_at
    {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {f : X → X} {τ ε L_f : ℝ}
    {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))}
    (hτ : 0 ≤ τ) (hU : HasUniqueCtrlMildSolutionsOn S B f τ U_set)
    (hf : IsContFrechetDifferentiable f)
    {u_bar : Lp U 2 (volume.restrict (Ioc 0 τ))} (hu_bar : u_bar ∈ U_set)
    (hε : 0 < ε) (hLf0 : 0 ≤ L_f)
    (hlip_tube : ∀ s ∈ Icc 0 τ,
      ∀ y₁ ∈ Metric.closedBall (controllabilityMap S B f τ s u_bar) ε,
      ∀ y₂ ∈ Metric.closedBall (controllabilityMap S B f τ s u_bar) ε,
      ‖f y₁ - f y₂‖ ≤ L_f * ‖y₁ - y₂‖) :
    ∃ (ρ c : ℝ), 0 < ρ ∧ 0 ≤ c ∧
      Metric.ball u_bar ρ ⊆ U_set ∧
      (∀ u ∈ Metric.ball u_bar ρ, ∀ s ∈ Icc 0 τ,
        controllabilityMap S B f τ s u ∈
          Metric.closedBall (controllabilityMap S B f τ s u_bar) ε) ∧
      ∀ t ∈ Icc 0 τ, ∀ u₁ ∈ Metric.ball u_bar ρ, ∀ u₂ ∈ Metric.ball u_bar ρ,
        ‖controllabilityMap S B f τ t u₁ - controllabilityMap S B f τ t u₂‖ ≤ c * ‖u₁ - u₂‖ := by
  obtain ⟨M, hM1, hM⟩ := SemilinearControl.exists_norm_realOperator_le_on_Icc S τ
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  let c : ℝ := M * ‖B‖ * Real.sqrt τ * Real.exp (M * L_f * τ)
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hU.isOpen u_bar hu_bar
  let ρ : ℝ := min r₁ (ε / (2 * (c + 1)))
  have hρ : 0 < ρ := lt_min hr₁ (by positivity)
  have hball_sub : Metric.ball u_bar ρ ⊆ U_set :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁
  have htube : ∀ u ∈ Metric.ball u_bar ρ, ∀ s ∈ Icc 0 τ,
      controllabilityMap S B f τ s u ∈
        Metric.closedBall (controllabilityMap S B f τ s u_bar) ε := by
    intro u hu s hs
    have huU : u ∈ U_set := hball_sub hu
    have hcu_lt : c * ‖u - u_bar‖ < ε := by
      have hu_lt : ‖u - u_bar‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hu
      have h1 : c * ‖u - u_bar‖ ≤ (c + 1) * ρ := by
        nlinarith [norm_nonneg (u - u_bar)]
      have h2 : (c + 1) * ρ ≤ (c + 1) * (ε / (2 * (c + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      have h3 : (c + 1) * (ε / (2 * (c + 1))) = ε / 2 := by field_simp
      linarith
    rw [Metric.mem_closedBall, dist_eq_norm]
    let d : ℝ → ℝ := fun r ↦ ‖controllabilityMap S B f τ r u - controllabilityMap S B f τ r u_bar‖
    have hd_cont : ContinuousOn d (Icc 0 τ) :=
      ((continuousOn_controllabilityMap_time hU huU).sub
        (continuousOn_controllabilityMap_time hU hu_bar)).norm
    by_contra! hgt
    let E : Set ℝ := {r ∈ Icc 0 τ | ε ≤ d r}
    have hE_bdd : BddBelow E := ⟨0, fun _ hr ↦ hr.1.1⟩
    have hE_closed : IsClosed E := by
      rw [show E = Subtype.val '' {y : Icc (0 : ℝ) τ | ε ≤ d y.1} by ext r; simp [E, and_comm]]
      exact (isClosed_Icc.isClosedEmbedding_subtypeVal).isClosedMap _
        (isClosed_Ici.preimage hd_cont.domRestrict)
    set tStar : ℝ := sInf E
    have htStar_mem : tStar ∈ E := hE_closed.csInf_mem ⟨s, hs, hgt.le⟩ hE_bdd
    have htStar_pos : 0 < tStar := by
      rcases eq_or_lt_of_le htStar_mem.1.1 with h0 | hpos
      · exfalso
        have hle := htStar_mem.2
        simp only [← h0, d, controllabilityMap_zero_time hU hτ huU,
          controllabilityMap_zero_time hU hτ hu_bar, sub_self, norm_zero] at hle
        linarith
      · exact hpos
    have hd_lt : ∀ r ∈ Ico 0 tStar, d r < ε := fun r hr ↦ by
      by_contra! hle
      exact not_lt_of_ge (csInf_le hE_bdd ⟨⟨hr.1, hr.2.le.trans htStar_mem.1.2⟩, hle⟩) hr.2
    have hd_eq : d tStar = ε := le_antisymm (isClosed_Iic.mem_of_tendsto
      ((hd_cont tStar htStar_mem.1).tendsto.mono_left
        (nhdsWithin_le_of_mem (Filter.mem_of_superset (Ico_mem_nhdsLT htStar_pos)
          fun _ hr ↦ ⟨hr.1, hr.2.le.trans htStar_mem.1.2⟩)))
      (Filter.eventually_of_mem (Ico_mem_nhdsLT htStar_pos) fun r hr ↦ (hd_lt r hr).le))
      htStar_mem.2
    have htube_u : ∀ r ∈ Icc 0 tStar,
        controllabilityMap S B f τ r u ∈
          Metric.closedBall (controllabilityMap S B f τ r u_bar) ε := fun r hr ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      rcases eq_or_lt_of_le hr.2 with rfl | hlt
      · exact hd_eq.le
      · exact (hd_lt r ⟨hr.1, hlt⟩).le
    have hbound := controllabilityMap_sub_le_on_tube hU hf htStar_mem.1 hM0 hM hLf0
      huU hu_bar hlip_tube htube_u (fun _ _ ↦ Metric.mem_closedBall_self hε.le)
      ⟨htStar_mem.1.1, le_rfl⟩
    change d tStar ≤ c * ‖u - u_bar‖ at hbound
    linarith
  refine ⟨ρ, c, hρ, hc0, hball_sub, htube, fun t ht u₁ hu₁ u₂ hu₂ ↦ ?_⟩
  exact controllabilityMap_sub_le_on_tube hU hf ⟨hτ, le_rfl⟩ hM0 hM hLf0
    (hball_sub hu₁) (hball_sub hu₂) hlip_tube (htube u₁ hu₁) (htube u₂ hu₂) ht

end Helpers

/-! ### A priori small-control ball bound and Lemma 7 -/

section Lemma7

variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- **A priori small-control trajectory bound**: if `0 ≤ τ`, `f 0 = 0`, `fderiv ℝ f 0 = 0`, and
`fderiv ℝ f` is locally Lipschitz, there exist `r > 0`, `δ > 0`, and `L₀ ≥ 0` such that
`Metric.ball 0 r ⊆ U_set`, `fderiv ℝ f` is `L₀`-Lipschitz on `Metric.closedBall 0 δ`, and every
control `u ∈ Metric.ball 0 r` produces a trajectory satisfying `‖S_t(u)‖ ≤ δ` for all
`t ∈ [0, τ]`. -/
theorem exists_ball_controllabilityMap_bound
    {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {f : X → X} {τ : ℝ}
    {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))}
    (hτ : 0 ≤ τ) (hU : HasUniqueCtrlMildSolutionsOn S B f τ U_set)
    (hf : IsContFrechetDifferentiable f) (hf0 : f 0 = 0) (hdf0 : fderiv ℝ f 0 = 0)
    (hB2 : HasLocallyLipschitzFDeriv f) :
    ∃ (r δ L₀ : ℝ) (hL₀ : 0 ≤ L₀), 0 < r ∧ 0 < δ ∧
      Metric.ball (0 : Lp U 2 (volume.restrict (Ioc 0 τ))) r ⊆ U_set ∧
      LipschitzOnWith ⟨L₀, hL₀⟩ (fderiv ℝ f) (Metric.closedBall (0 : X) δ) ∧
      ∀ u ∈ Metric.ball (0 : Lp U 2 (volume.restrict (Ioc 0 τ))) r,
        ∀ t ∈ Icc 0 τ, ‖controllabilityMap S B f τ t u‖ ≤ δ := by
  obtain ⟨M, hM1, hM⟩ := SemilinearControl.exists_norm_realOperator_le_on_Icc S τ
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  obtain ⟨K₁, s₁, hs₁, hlip₁⟩ := hB2 0
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs₁
  let L₀ : ℝ := K₁; have hL₀ : 0 ≤ L₀ := K₁.coe_nonneg
  let δ : ℝ := min δ₁ (1 / (2 * (L₀ + 1) * M * (τ + 1)))
  have hδ : 0 < δ := lt_min hδ₁ (by positivity)
  have hlipδ : LipschitzOnWith ⟨L₀, hL₀⟩ (fderiv ℝ f) (Metric.closedBall (0 : X) δ) :=
    (hlip₁.mono hsub₁).mono (Metric.closedBall_subset_closedBall (min_le_left _ _))
  have hLδMτ : L₀ * δ * M * τ ≤ 1 / 2 :=
    (by nlinarith [mul_nonneg hL₀ hδ.le, mul_nonneg hMpos.le hτ] :
      L₀ * δ * M * τ ≤ ((L₀ + 1) * M * (τ + 1)) * δ).trans
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq (by field_simp))
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hU.isOpen 0 hU.zero_mem
  let r : ℝ := min r₁ (δ / (3 * M * (‖B‖ + 1) * (Real.sqrt τ + 1)))
  have hr : 0 < r := lt_min hr₁ (by positivity)
  have hball_sub : Metric.ball (0 : Lp U 2 (volume.restrict (Ioc 0 τ))) r ⊆ U_set :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁
  refine ⟨r, δ, L₀, hL₀, hr, hδ, hball_sub, hlipδ, fun u hu t ht ↦ ?_⟩
  have huU : u ∈ U_set := hball_sub hu
  have hu_le : ‖u‖ ≤ r := by rw [Metric.mem_ball, dist_zero_right] at hu; exact hu.le
  have hBu_lt : M * ‖B‖ * Real.sqrt τ * ‖u‖ < δ / 2 := by
    have ha : M * ‖B‖ * Real.sqrt τ ≤ M * (‖B‖ + 1) * (Real.sqrt τ + 1) := by
      nlinarith [norm_nonneg B, Real.sqrt_nonneg τ]
    have h1 := (mul_le_mul_of_nonneg_right ha (norm_nonneg u)).trans
      (mul_le_mul_of_nonneg_left hu_le (by positivity))
    have h2 := (mul_le_mul_of_nonneg_left (min_le_right r₁ _) (by positivity)).trans_eq
      (by field_simp : (M * (‖B‖ + 1) * (Real.sqrt τ + 1)) *
        (δ / (3 * M * (‖B‖ + 1) * (Real.sqrt τ + 1))) = δ / 3)
    linarith
  let φ : ℝ → ℝ := fun s ↦ ‖controllabilityMap S B f τ s u‖
  have hφ_cont : ContinuousOn φ (Icc 0 τ) := (continuousOn_controllabilityMap_time hU huU).norm
  by_contra! hgt
  let E : Set ℝ := {s ∈ Icc 0 τ | δ ≤ φ s}
  have hE_bdd : BddBelow E := ⟨0, fun _ hs ↦ hs.1.1⟩
  have hE_closed : IsClosed E := by
    rw [show E = Subtype.val '' {y : Icc (0 : ℝ) τ | δ ≤ φ y.1} by ext s; simp [E, and_comm]]
    exact (isClosed_Icc.isClosedEmbedding_subtypeVal).isClosedMap _
      (isClosed_Ici.preimage hφ_cont.domRestrict)
  set tStar : ℝ := sInf E
  have htStar_mem : tStar ∈ E := hE_closed.csInf_mem ⟨t, ht, hgt.le⟩ hE_bdd
  have htStar_pos : 0 < tStar := by
    rcases eq_or_lt_of_le htStar_mem.1.1 with h0 | hpos
    · exfalso; have := htStar_mem.2
      simp only [← h0, φ, controllabilityMap_zero_time hU hτ huU, norm_zero] at this; linarith
    · exact hpos
  have hφ_lt : ∀ s ∈ Ico 0 tStar, φ s < δ := fun s hs ↦ by
    by_contra! hle
    exact not_lt_of_ge (csInf_le hE_bdd ⟨⟨hs.1, hs.2.le.trans htStar_mem.1.2⟩, hle⟩) hs.2
  have hφ_eq : φ tStar = δ := le_antisymm (isClosed_Iic.mem_of_tendsto
    ((hφ_cont tStar htStar_mem.1).tendsto.mono_left
      (nhdsWithin_le_of_mem (Filter.mem_of_superset (Ico_mem_nhdsLT htStar_pos)
        fun _ hs ↦ ⟨hs.1, hs.2.le.trans htStar_mem.1.2⟩)))
    (Filter.eventually_of_mem (Ico_mem_nhdsLT htStar_pos) fun s hs ↦ (hφ_lt s hs).le))
    htStar_mem.2
  have : IsFiniteMeasure (volume.restrict (Ioc 0 tStar)) := ⟨by simp⟩
  have hu1 : IntegrableOn (fun s ↦ ‖u s‖) (Ioc 0 tStar) volume :=
    ((Lp.memLp u).integrable one_le_two).norm.mono_measure
      (Measure.restrict_mono (Ioc_subset_Ioc_right htStar_mem.1.2) le_rfl)
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ L₀ * δ * δ) (Ioc 0 tStar) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hint_le : δ ≤ M * ∫ s in Ioc 0 tStar, ((L₀ * δ) * δ + ‖B‖ * ‖u s‖) := by
    nth_rw 1 [← hφ_eq]; dsimp only [φ]
    rw [controllabilityMap_eq_integral hU huU htStar_mem.1,
      intervalIntegral.integral_of_le htStar_mem.1.1]
    refine integral_semigroup_norm_le htStar_mem.1 hMpos.le hM (integrableOn_ctrlForcing hU hf huU)
      (hconst_int.add (hu1.const_mul ‖B‖)) fun s hs ↦ ?_
    have hxs_le : ‖controllabilityMap S B f τ s u‖ ≤ δ := by
      rcases eq_or_lt_of_le (Ioc_subset_Icc_self hs).2 with rfl | hlt
      · exact hφ_eq.le
      · exact (hφ_lt s ⟨hs.1.le, hlt⟩).le
    have hfx := norm_sub_le_on_closedBall hf hδ.le hL₀ hlipδ
      (by simpa [dist_eq_norm] using hxs_le) (Metric.mem_closedBall_self hδ.le)
    rw [hf0, sub_zero, hdf0, norm_zero, add_zero, sub_zero] at hfx
    exact (norm_add_le _ _).trans (add_le_add
      (hfx.trans (mul_le_mul_of_nonneg_left hxs_le (mul_nonneg hL₀ hδ.le))) (B.le_opNorm _))
  rw [integral_add hconst_int (hu1.const_mul ‖B‖),
    setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal htStar_mem.1.1, smul_eq_mul, integral_const_mul] at hint_le
  have h1 : M * (tStar * ((L₀ * δ) * δ)) ≤ (1 / 2) * δ :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htStar_mem.1.2 (by positivity))
      hMpos.le).trans ((by ring : M * (τ * ((L₀ * δ) * δ)) = (L₀ * δ * M * τ) * δ).trans_le
        (mul_le_mul_of_nonneg_right hLδMτ hδ.le))
  have h2 : M * (‖B‖ * ∫ s in Ioc 0 tStar, ‖u s‖) < δ / 2 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (setIntegral_norm_le_sqrt_mul_norm_of_le htStar_mem.1 u) (norm_nonneg B)) hMpos.le).trans_lt
      ((by ring : M * (‖B‖ * (Real.sqrt τ * ‖u‖)) = M * ‖B‖ * Real.sqrt τ * ‖u‖).trans_lt
        hBu_lt)
  rw [mul_add] at hint_le
  have hsum : δ < (1 / 2) * δ + δ / 2 := hint_le.trans_lt (add_lt_add_of_le_of_lt h1 h2)
  linarith

/-- **Lemma 7 (Lipschitz continuity from uniform trajectory bound)**
(`lem:SolutionMapContinuous`, `MTNS2020_sub.tex:668-760`): on any subset `V ⊆ U_set` where
trajectories stay in `Metric.closedBall 0 δ` and `fderiv ℝ f` is `L₀`-Lipschitz on
`Metric.closedBall 0 δ`, the controllability map `u ↦ S_t(u)` is uniformly Lipschitz in
`L²(0, τ; U)` for all `t ∈ [0, τ]`. -/
theorem controllabilityMap_lipschitzOn_of_traj_bound
    {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {f : X → X} {τ δ L₀ : ℝ}
    {U_set V : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))}
    (hU : HasUniqueCtrlMildSolutionsOn S B f τ U_set)
    (hf : IsContFrechetDifferentiable f) (hV : V ⊆ U_set) (hδ : 0 ≤ δ) (hL₀ : 0 ≤ L₀)
    (hlip : LipschitzOnWith ⟨L₀, hL₀⟩ (fderiv ℝ f) (Metric.closedBall (0 : X) δ))
    (hbound : ∀ u ∈ V, ∀ t ∈ Icc 0 τ, ‖controllabilityMap S B f τ t u‖ ≤ δ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t ∈ Icc 0 τ, ∀ u₁ ∈ V, ∀ u₂ ∈ V,
      ‖controllabilityMap S B f τ t u₁ - controllabilityMap S B f τ t u₂‖ ≤ c * ‖u₁ - u₂‖ := by
  obtain ⟨M, hM1, hM⟩ := SemilinearControl.exists_norm_realOperator_le_on_Icc S τ
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  let L_f : ℝ := L₀ * δ + ‖fderiv ℝ f 0‖; have hLf0 : 0 ≤ L_f := by positivity
  refine ⟨M * ‖B‖ * Real.sqrt τ * Real.exp (M * L_f * τ), by positivity,
    fun t ht u₁ hu₁ u₂ hu₂ ↦ ?_⟩
  let d : ℝ → ℝ := fun r ↦ ‖controllabilityMap S B f τ r u₁ - controllabilityMap S B f τ r u₂‖
  have hd_cont : ContinuousOn d (Icc 0 τ) :=
    ((continuousOn_controllabilityMap_time hU (hV hu₁)).sub
      (continuousOn_controllabilityMap_time hU (hV hu₂))).norm
  have : IsFiniteMeasure (volume.restrict (Ioc 0 τ)) := ⟨by simp⟩
  have hdiff_int : IntegrableOn
      (fun s ↦ (f (controllabilityMap S B f τ s u₁) - f (controllabilityMap S B f τ s u₂)) +
        B ((u₁ - u₂ : Lp U 2 (volume.restrict (Ioc 0 τ))) s)) (Ioc 0 τ) volume :=
    (integrableOn_Ioc_of_cont
      (((isFrechetDifferentiable_iff_differentiable.mp hf.1).continuous.comp_continuousOn
        (continuousOn_controllabilityMap_time hU (hV hu₁))).sub
        ((isFrechetDifferentiable_iff_differentiable.mp hf.1).continuous.comp_continuousOn
          (continuousOn_controllabilityMap_time hU (hV hu₂))))).add
      (B.integrable_comp ((Lp.memLp (u₁ - u₂)).integrable one_le_two))
  have hgron : ∀ r ∈ Icc 0 τ,
      d r ≤ (M * ‖B‖ * Real.sqrt τ * ‖u₁ - u₂‖) + (M * L_f) * ∫ s in (0 : ℝ)..r, d s := by
    intro r hr
    have hdr_int : IntegrableOn d (Ioc 0 r) volume :=
      (integrableOn_Ioc_of_cont hd_cont).mono_set (Ioc_subset_Ioc_right hr.2)
    have hur_int : IntegrableOn
        (fun s ↦ ‖(u₁ - u₂ : Lp U 2 (volume.restrict (Ioc 0 τ))) s‖) (Ioc 0 r) volume :=
      ((Lp.memLp (u₁ - u₂)).integrable one_le_two).norm.mono_measure
        (Measure.restrict_mono (Ioc_subset_Ioc_right hr.2) le_rfl)
    have hint : d r ≤ M * ∫ s in Ioc 0 r,
        (L_f * d s + ‖B‖ * ‖(u₁ - u₂ : Lp U 2 (volume.restrict (Ioc 0 τ))) s‖) := by
      dsimp only [d]; rw [controllabilityMap_sub_eq_integral hU hf (hV hu₁) (hV hu₂) hr]
      refine integral_semigroup_norm_le hr hM0 hM hdiff_int
        ((hdr_int.const_mul L_f).add (hur_int.const_mul ‖B‖)) fun s hs ↦ ?_
      have hs_icc : s ∈ Icc 0 τ := ⟨hs.1.le, hs.2.trans hr.2⟩
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le_on_closedBall hf hδ hL₀ hlip
        (by simpa [dist_eq_norm] using hbound u₁ hu₁ s hs_icc)
        (by simpa [dist_eq_norm] using hbound u₂ hu₂ s hs_icc)) (B.le_opNorm _))
    rw [integral_add (hdr_int.const_mul L_f) (hur_int.const_mul ‖B‖),
      integral_const_mul, integral_const_mul] at hint
    rw [intervalIntegral.integral_of_le hr.1]
    have hu_bound := setIntegral_norm_le_sqrt_mul_norm_of_le hr (u₁ - u₂)
    nlinarith [mul_nonneg hM0 (norm_nonneg B)]
  exact (gronwall_bound_at_tau hd_cont (by positivity) (mul_nonneg hM0 hLf0) hgron ht).trans_eq
    (by ring)

/-- **Lemma 7 (Local Lipschitz continuity of the controllability map around every
`\bar{u} ∈ U_set`)** (`lem:SolutionMapContinuous`, `MTNS2020_sub.tex:668-760`): for every reference
control `\bar{u} ∈ U_set`, there exist `r > 0` and `c ≥ 0` such that `Metric.ball \bar{u} r ⊆ U_set`
and `‖S_t(u₁) - S_t(u₂)‖ ≤ c * ‖u₁ - u₂‖` for all `t ∈ [0, τ]` and
`u₁, u₂ ∈ Metric.ball \bar{u} r`. -/
theorem exists_ball_controllabilityMap_lipschitz_at
    {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {f : X → X} {τ : ℝ}
    {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))}
    (hτ : 0 ≤ τ) (hU : HasUniqueCtrlMildSolutionsOn S B f τ U_set)
    (hf : IsContFrechetDifferentiable f)
    {u_bar : Lp U 2 (volume.restrict (Ioc 0 τ))} (hu_bar : u_bar ∈ U_set) :
    ∃ r c : ℝ, 0 < r ∧ 0 ≤ c ∧
      Metric.ball u_bar r ⊆ U_set ∧
      ∀ t ∈ Icc 0 τ, ∀ u₁ ∈ Metric.ball u_bar r, ∀ u₂ ∈ Metric.ball u_bar r,
        ‖controllabilityMap S B f τ t u₁ - controllabilityMap S B f τ t u₂‖ ≤ c * ‖u₁ - u₂‖ := by
  obtain ⟨ε, L_f, hε, hLf0, _, hlip_tube⟩ :=
    exists_tube_lipschitz_of_contFrechet hτ hf (continuousOn_controllabilityMap_time hU hu_bar)
  obtain ⟨ρ, c, hρ, hc0, hsub, _, hlip_map⟩ :=
    exists_ball_tube_and_lipschitz_at hτ hU hf hu_bar hε hLf0 hlip_tube
  exact ⟨ρ, c, hρ, hc0, hsub, hlip_map⟩

/-- **Lemma 7 (Local Lipschitz continuity of the controllability map around `0`)**
(`lem:SolutionMapContinuous`, `MTNS2020_sub.tex:668-760`): there exist `r > 0` and `c ≥ 0` such
that `Metric.ball 0 r ⊆ U_set` and `‖S_t(u₁) - S_t(u₂)‖ ≤ c * ‖u₁ - u₂‖` for all `t ∈ [0, τ]` and
`u₁, u₂ ∈ Metric.ball 0 r`. -/
theorem exists_ball_controllabilityMap_lipschitz
    {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {f : X → X} {τ : ℝ}
    {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))}
    (hτ : 0 ≤ τ) (hU : HasUniqueCtrlMildSolutionsOn S B f τ U_set)
    (hf : IsContFrechetDifferentiable f) :
    ∃ r c : ℝ, 0 < r ∧ 0 ≤ c ∧
      Metric.ball (0 : Lp U 2 (volume.restrict (Ioc 0 τ))) r ⊆ U_set ∧
      ∀ t ∈ Icc 0 τ, ∀ u₁ ∈ Metric.ball (0 : Lp U 2 (volume.restrict (Ioc 0 τ))) r,
        ∀ u₂ ∈ Metric.ball (0 : Lp U 2 (volume.restrict (Ioc 0 τ))) r,
        ‖controllabilityMap S B f τ t u₁ - controllabilityMap S B f τ t u₂‖ ≤ c * ‖u₁ - u₂‖ :=
  exists_ball_controllabilityMap_lipschitz_at hτ hU hf hU.zero_mem

end Lemma7

/-! ### Theorems 8 and 9: Fréchet and continuous Fréchet differentiability on `U_set` -/

section Theorems8And9

variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- **Theorem 8 (`thm:FrechetDerivative`, `MTNS2020_sub.tex:768-958`)**: under standing
well-posedness `HasUniqueCtrlMildSolutionsOn`, continuous Fréchet differentiability of `f`, and
`(B1)`, for every `\bar{u} ∈ U_set` and `t ∈ [0, τ]`, the controllability map `u ↦ S_t(u)` is
Fréchet differentiable at `\bar{u}` with Fréchet derivative given by the linearized
controllability map `linearizedControllabilityMap S B f τ u_bar t`. -/
theorem hasFDerivAt_controllabilityMap
    {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {f : X → X} {τ : ℝ}
    {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))}
    (hτ : 0 ≤ τ) (hU : HasUniqueCtrlMildSolutionsOn S B f τ U_set)
    (hf : IsContFrechetDifferentiable f) (hB1 : HasPowerRemainderBound f)
    {u_bar : Lp U 2 (volume.restrict (Ioc 0 τ))} (hu_bar : u_bar ∈ U_set)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    HasFDerivAt (controllabilityMap S B f τ t)
      (linearizedControllabilityMap S B f τ u_bar t) u_bar := by
  rw [TauCeti.hasFDerivAt_iff_tendsto_norm_div_nhdsNE]
  obtain ⟨M, hM1, hM⟩ := SemilinearControl.exists_norm_realOperator_le_on_Icc S τ
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hcont_bar := continuousOn_controllabilityMap_time hU hu_bar
  obtain ⟨ε, c₁, hε, hc₁, hDf_le, hlip_tube⟩ :=
    exists_tube_lipschitz_of_contFrechet hτ hf hcont_bar
  obtain ⟨ρ, c, hρ, hc, hsub, htube, hlip_map⟩ :=
    exists_ball_tube_and_lipschitz_at hτ hU hf hu_bar hε hc₁ hlip_tube
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_bar.norm
  let R : ℝ := max R₀ 0 + ε
  obtain ⟨α, γ, hα, hγ, hrem_bound⟩ := hB1.exists_bound_on_closedBall 0 R
  have hin_ball : ∀ u ∈ Metric.ball u_bar ρ, ∀ s ∈ Icc 0 τ,
      controllabilityMap S B f τ s u ∈ Metric.closedBall (0 : X) R := fun u hu s hs ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖controllabilityMap S B f τ s u - controllabilityMap S B f τ s u_bar‖ ≤ ε := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using htube u hu s hs
    have h2 : ‖controllabilityMap S B f τ s u_bar‖ ≤ max R₀ 0 :=
      (by simpa using hR₀ s hs : ‖controllabilityMap S B f τ s u_bar‖ ≤ R₀).trans (le_max_left _ _)
    have h3 := norm_sub_norm_le (controllabilityMap S B f τ s u)
      (controllabilityMap S B f τ s u_bar)
    linarith
  let K : ℝ := M * α * c ^ (1 + γ) * τ * Real.exp (M * c₁ * t)
  have hf_cont : Continuous f := (isFrechetDifferentiable_iff_differentiable.mp hf.1).continuous
  have hest : ∀ᶠ Δu in 𝓝[≠] (0 : Lp U 2 (volume.restrict (Ioc 0 τ))),
      ‖controllabilityMap S B f τ t (u_bar + Δu) - controllabilityMap S B f τ t u_bar -
        linearizedControllabilityMap S B f τ u_bar t Δu‖ / ‖Δu‖ ≤ K * ‖Δu‖ ^ γ := by
    filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds 0 hρ)] with Δu ⟨hΔu_ne, hΔu_ball⟩
    have hΔu_norm : ‖Δu‖ < ρ := by simpa [dist_eq_norm] using hΔu_ball
    have hu_pert : u_bar + Δu ∈ Metric.ball u_bar ρ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hΔu_norm
    have hu_bar_ball : u_bar ∈ Metric.ball u_bar ρ := Metric.mem_ball_self hρ
    let rem : ℝ → X := fun s ↦
      f (controllabilityMap S B f τ s (u_bar + Δu)) - f (controllabilityMap S B f τ s u_bar) -
        fderiv ℝ f (controllabilityMap S B f τ s u_bar)
          (controllabilityMap S B f τ s (u_bar + Δu) - controllabilityMap S B f τ s u_bar)
    let σ : ℝ → X := fun s ↦
      controllabilityMap S B f τ s (u_bar + Δu) - controllabilityMap S B f τ s u_bar -
        linearizedControllabilityMap S B f τ u_bar s Δu
    have hσ_cont : ContinuousOn σ (Icc 0 τ) :=
      ((continuousOn_controllabilityMap_time hU (hsub hu_pert)).sub hcont_bar).sub
        (isTimeVariantLinearMildSolution_linearizedControllabilityMap
          hτ hf hU hu_bar Δu).continuousOn
    have hgron : ∀ q ∈ Icc 0 τ, ‖σ q‖ ≤
        M * (α * (c * ‖Δu‖) ^ (1 + γ)) * τ + (M * c₁) * ∫ s in (0 : ℝ)..q, ‖σ s‖ := by
      intro q hq
      have hσ_eq : σ q = ∫ s in Ioc 0 q, S.realOperator (q - s)
          (fderiv ℝ f (controllabilityMap S B f τ s u_bar) (σ s) + rem s) := by
        dsimp only [σ]
        have : IsFiniteMeasure (volume.restrict (Ioc 0 τ)) := ⟨by simp⟩
        have hdiff_sub : IntegrableOn
            (fun s ↦ (f (controllabilityMap S B f τ s (u_bar + Δu)) -
              f (controllabilityMap S B f τ s u_bar)) +
              B ((u_bar + Δu - u_bar : Lp U 2 (volume.restrict (Ioc 0 τ))) s))
            (Ioc 0 τ) volume :=
          (integrableOn_Ioc_of_cont
            ((hf_cont.comp_continuousOn
                (continuousOn_controllabilityMap_time hU (hsub hu_pert))).sub
              (hf_cont.comp_continuousOn hcont_bar))).add
            (B.integrable_comp ((Lp.memLp (u_bar + Δu - u_bar)).integrable one_le_two))
        rw [controllabilityMap_sub_eq_integral hU hf (hsub hu_pert) hu_bar hq,
          linearizedControllabilityMap_eq_integral hτ hf hU hu_bar Δu hq,
          intervalIntegral.integral_of_le hq.1, ← integral_sub
            (SemilinearControl.integrableOn_semigroup_apply S hdiff_sub hq)
            (SemilinearControl.integrableOn_semigroup_apply S
              (integrableOn_linForcing hτ hf hU hu_bar Δu) hq)]
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        dsimp only [rem]
        rw [← map_sub, map_sub (fderiv ℝ f _)]
        congr 1; abel
      have hA_cont := hf.2.comp_continuousOn hcont_bar
      have hrem_cont : ContinuousOn rem (Icc 0 τ) :=
        ((hf_cont.comp_continuousOn (continuousOn_controllabilityMap_time hU (hsub hu_pert))).sub
          (hf_cont.comp_continuousOn hcont_bar)).sub
          (hA_cont.clm_apply ((continuousOn_controllabilityMap_time hU (hsub hu_pert)).sub
            hcont_bar))
      have hrhs_int : IntegrableOn
          (fun s ↦ fderiv ℝ f (controllabilityMap S B f τ s u_bar) (σ s) + rem s)
          (Ioc 0 τ) volume :=
        (integrableOn_Ioc_of_cont (hA_cont.clm_apply hσ_cont)).add
          (integrableOn_Ioc_of_cont hrem_cont)
      rw [hσ_eq]
      refine integral_semigroup_add_const_le hq hM0 (by positivity) hM hrhs_int hσ_cont.norm
        fun s hs ↦ ?_
      have hs_icc : s ∈ Icc 0 τ := ⟨hs.1.le, hs.2.trans hq.2⟩
      have hx₁ : controllabilityMap S B f τ s (u_bar + Δu) ∈ Metric.closedBall (0 : X) R :=
        hin_ball (u_bar + Δu) hu_pert s hs_icc
      have hx₂ : controllabilityMap S B f τ s u_bar ∈ Metric.closedBall (0 : X) R :=
        hin_ball u_bar hu_bar_ball s hs_icc
      have hdx : ‖controllabilityMap S B f τ s (u_bar + Δu) -
          controllabilityMap S B f τ s u_bar‖ ≤ c * ‖Δu‖ := by
        simpa only [add_sub_cancel_left] using
          hlip_map s hs_icc (u_bar + Δu) hu_pert u_bar hu_bar_ball
      exact (norm_add_le _ _).trans (add_le_add
        (((fderiv ℝ f _).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right
            (hDf_le s hs_icc _ (Metric.mem_closedBall_self hε.le)) (norm_nonneg _)))
        ((hrem_bound _ hx₁ _ hx₂).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hdx (by linarith)) hα.le)))
    have hσt := ProbabilityTheory.le_mul_exp_of_continuousOn_integral_gronwall
      hσ_cont.norm (mul_nonneg hM0 hc₁) hgron t ht
    have hΔu_pos : 0 < ‖Δu‖ := norm_pos_iff.mpr hΔu_ne
    have hrpow : (c * ‖Δu‖) ^ (1 + γ) / ‖Δu‖ = c ^ (1 + γ) * ‖Δu‖ ^ γ := by
      rw [Real.mul_rpow hc (norm_nonneg Δu), Real.rpow_add hΔu_pos, Real.rpow_one]; field_simp
    calc ‖σ t‖ / ‖Δu‖
        ≤ ((M * (α * (c * ‖Δu‖) ^ (1 + γ)) * τ) * Real.exp (M * c₁ * t)) / ‖Δu‖ :=
          div_le_div_of_nonneg_right hσt hΔu_pos.le
      _ = K * ‖Δu‖ ^ γ := by
          rw [show ((M * (α * (c * ‖Δu‖) ^ (1 + γ)) * τ) * Real.exp (M * c₁ * t)) / ‖Δu‖ =
            M * α * ((c * ‖Δu‖) ^ (1 + γ) / ‖Δu‖) * τ * Real.exp (M * c₁ * t) by ring, hrpow]
          dsimp only [K]; ring
  have hlim_rhs : Tendsto (fun Δu : Lp U 2 (volume.restrict (Ioc 0 τ)) ↦ K * ‖Δu‖ ^ γ)
      (𝓝[≠] 0) (𝓝 0) :=
    (by simpa [Real.zero_rpow hγ.ne'] using
      ((Real.continuous_rpow_const hγ.le).tendsto 0).const_mul K :
      Tendsto (fun r : ℝ ↦ K * r ^ γ) (𝓝 0) (𝓝 0)).comp
      (tendsto_norm_zero.mono_left nhdsWithin_le_nhds)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)) hest

/-- **Theorem 8 (Explicit Fréchet derivative formula)** (`thm:FrechetDerivative`,
`MTNS2020_sub.tex:768-958`): for every `\bar{u} ∈ U_set` and `t ∈ [0, τ]`,
`fderiv ℝ (controllabilityMap S B f τ t) u_bar = linearizedControllabilityMap S B f τ u_bar t`. -/
theorem fderiv_controllabilityMap_eq
    {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {f : X → X} {τ : ℝ}
    {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))}
    (hτ : 0 ≤ τ) (hU : HasUniqueCtrlMildSolutionsOn S B f τ U_set)
    (hf : IsContFrechetDifferentiable f) (hB1 : HasPowerRemainderBound f)
    {u_bar : Lp U 2 (volume.restrict (Ioc 0 τ))} (hu_bar : u_bar ∈ U_set)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    fderiv ℝ (controllabilityMap S B f τ t) u_bar =
      linearizedControllabilityMap S B f τ u_bar t :=
  (hasFDerivAt_controllabilityMap hτ hU hf hB1 hu_bar ht).fderiv

/-- **Theorem 9 (Local Lipschitz continuity of the Fréchet derivative)**
(`thm:ContinuousFrechet`, `MTNS2020_sub.tex:1070-1146`): under `(B1)` and `(B2)`, around every
`\bar{u} ∈ U_set` there is an open ball `Metric.ball \bar{u} ρ ⊆ U_set` on which the Fréchet
derivative `u ↦ fderiv ℝ (controllabilityMap S B f τ t) u` is Lipschitz continuous for every
`t ∈ [0, τ]`. -/
theorem exists_ball_fderiv_controllabilityMap_lipschitz
    {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {f : X → X} {τ : ℝ}
    {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))}
    (hτ : 0 ≤ τ) (hU : HasUniqueCtrlMildSolutionsOn S B f τ U_set)
    (hf : IsContFrechetDifferentiable f) (hB1 : HasPowerRemainderBound f)
    (hB2 : HasLocallyLipschitzFDeriv f)
    {u_bar : Lp U 2 (volume.restrict (Ioc 0 τ))} (hu_bar : u_bar ∈ U_set)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    ∃ (ρ : ℝ) (L_D : ℝ≥0), 0 < ρ ∧
      Metric.ball u_bar ρ ⊆ U_set ∧
      LipschitzOnWith L_D (fderiv ℝ (controllabilityMap S B f τ t)) (Metric.ball u_bar ρ) := by
  obtain ⟨M, hM1, hM⟩ := SemilinearControl.exists_norm_realOperator_le_on_Icc S τ
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  obtain ⟨ε, L₀, c₁, hε, hc₁, hDf_le, hDf_lip, hlip_tube⟩ :=
    exists_tube_fderiv_lipschitz_of_locallyLipschitz hτ hf hB2
      (continuousOn_controllabilityMap_time hU hu_bar)
  obtain ⟨ρ, c, hρ, hc, hsub, htube, hlip_map⟩ :=
    exists_ball_tube_and_lipschitz_at hτ hU hf hu_bar hε hc₁ hlip_tube
  let c₂ : ℝ := M * ‖B‖ * Real.sqrt τ * Real.exp (M * c₁ * τ); have hc₂ : 0 ≤ c₂ := by positivity
  let K_D : ℝ := M * (L₀ : ℝ) * c * c₂ * τ * Real.exp (M * c₁ * τ)
  have hKD : 0 ≤ K_D := by positivity
  refine ⟨ρ, ⟨K_D, hKD⟩, hρ, hsub, LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm,
    fderiv_controllabilityMap_eq hτ hU hf hB1 (hsub hu₁) ht,
    fderiv_controllabilityMap_eq hτ hU hf hB1 (hsub hu₂) ht]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hKD (norm_nonneg _)) fun Δu ↦ ?_
  let z₁ : ℝ → X := fun s ↦ linearizedControllabilityMap S B f τ u₁ s Δu
  let z₂ : ℝ → X := fun s ↦ linearizedControllabilityMap S B f τ u₂ s Δu
  let d : ℝ → ℝ := fun s ↦ ‖z₁ s - z₂ s‖
  have hd_cont : ContinuousOn d (Icc 0 τ) :=
    ((isTimeVariantLinearMildSolution_linearizedControllabilityMap
      hτ hf hU (hsub hu₁) Δu).continuousOn.sub
      (isTimeVariantLinearMildSolution_linearizedControllabilityMap
        hτ hf hU (hsub hu₂) Δu).continuousOn).norm
  have hgron : ∀ q ∈ Icc 0 τ,
      d q ≤ M * (((L₀ : ℝ) * c * ‖u₁ - u₂‖) * (c₂ * ‖Δu‖)) * τ +
        (M * c₁) * ∫ s in (0 : ℝ)..q, d s := by
    intro q hq
    have hA1 := hf.2.comp_continuousOn (continuousOn_controllabilityMap_time hU (hsub hu₁))
    have hA2 := hf.2.comp_continuousOn (continuousOn_controllabilityMap_time hU (hsub hu₂))
    have hz1 := (isTimeVariantLinearMildSolution_linearizedControllabilityMap
      hτ hf hU (hsub hu₁) Δu).continuousOn
    have hz2 := (isTimeVariantLinearMildSolution_linearizedControllabilityMap
      hτ hf hU (hsub hu₂) Δu).continuousOn
    have hrhs_int : IntegrableOn (fun s ↦
        fderiv ℝ f (controllabilityMap S B f τ s u₁) (z₁ s - z₂ s) +
          (fderiv ℝ f (controllabilityMap S B f τ s u₁) -
            fderiv ℝ f (controllabilityMap S B f τ s u₂)) (z₂ s)) (Ioc 0 τ) volume :=
      (integrableOn_Ioc_of_cont (hA1.clm_apply (hz1.sub hz2))).add
        (integrableOn_Ioc_of_cont ((hA1.sub hA2).clm_apply hz2))
    dsimp only [d]
    rw [linearizedControllabilityMap_sub_eq_integral hτ hf hU (hsub hu₁) (hsub hu₂) Δu hq]
    refine integral_semigroup_add_const_le hq hM0 (by positivity) hM hrhs_int hd_cont
      fun s hs ↦ ?_
    have hs_icc : s ∈ Icc 0 τ := ⟨hs.1.le, hs.2.trans hq.2⟩
    have hx₁ := htube u₁ hu₁ s hs_icc
    have hx₂ := htube u₂ hu₂ s hs_icc
    have hA_diff := ((hDf_lip s hs_icc).norm_sub_le hx₁ hx₂).trans
      ((mul_le_mul_of_nonneg_left (hlip_map s hs_icc u₁ hu₁ u₂ hu₂) L₀.coe_nonneg).trans_eq
        (mul_assoc _ _ _).symm)
    have hz₂_le : ‖z₂ s‖ ≤ c₂ * ‖Δu‖ :=
      ((linearizedControllabilityMap S B f τ u₂ s).le_opNorm Δu).trans
        (mul_le_mul_of_nonneg_right ((norm_linearizedControllabilityMap_le hτ hf hU (hsub hu₂)
          hM hc₁ (fun r hr ↦ hDf_le r hr _ (htube u₂ hu₂ r hr)) hs_icc).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hs_icc.2 (mul_nonneg hM0 hc₁))) (by positivity)))
          (norm_nonneg Δu))
    exact (norm_add_le _ _).trans (add_le_add
      (((fderiv ℝ f _).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hDf_le s hs_icc _ hx₁) (norm_nonneg _)))
      (((fderiv ℝ f _ - fderiv ℝ f _).le_opNorm _).trans
        (mul_le_mul hA_diff hz₂_le (norm_nonneg _) (by positivity))))
  have hres := gronwall_bound_at_tau hd_cont (by positivity) (mul_nonneg hM0 hc₁) hgron ht
  change d t ≤ (⟨K_D, hKD⟩ : ℝ≥0) * ‖u₁ - u₂‖ * ‖Δu‖
  dsimp only [K_D]
  exact hres.trans_eq (by ring)

/-- **Theorem 9 (Continuous Fréchet differentiability of the controllability map on `U_set`)**
(`thm:ContinuousFrechet`, `MTNS2020_sub.tex:1070-1146`): under standing well-posedness
`HasUniqueCtrlMildSolutionsOn`, continuous Fréchet differentiability of `f`, `(B1)`, and `(B2)`,
the map `u ↦ controllabilityMap S B f τ t u` is continuously Fréchet differentiable on all of
`U_set` for every `t ∈ [0, τ]`. -/
theorem isContFrechetDifferentiableOn_controllabilityMap
    {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {f : X → X} {τ : ℝ}
    {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))}
    (hτ : 0 ≤ τ) (hU : HasUniqueCtrlMildSolutionsOn S B f τ U_set)
    (hf : IsContFrechetDifferentiable f) (hB1 : HasPowerRemainderBound f)
    (hB2 : HasLocallyLipschitzFDeriv f)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    IsContFrechetDifferentiableOn (controllabilityMap S B f τ t) U_set := by
  refine ⟨fun u hu ↦ isFrechetDifferentiableAt_iff_hasFDerivAt.mpr
    ⟨_, hasFDerivAt_controllabilityMap hτ hU hf hB1 hu ht⟩, fun u hu ↦ ?_⟩
  obtain ⟨ρ, _, hρ, _, hlipD⟩ :=
    exists_ball_fderiv_controllabilityMap_lipschitz hτ hU hf hB1 hB2 hu ht
  exact (hlipD.continuousOn.continuousAt (Metric.ball_mem_nhds u hρ)).continuousWithinAt

end Theorems8And9

/-! ### Theorem 10 (Main Theorem) -/

section Theorem10

variable {X U : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- **Theorem 10 (Main Theorem)** (`MTNS2020_sub.tex:1149-1160`): consider an autonomous semilinear
control system `x'(t) = A x(t) + f(x(t)) + B u(t)` with `f 0 = 0`, `Df(0) = 0`, and unique mild
solutions on an open neighborhood `U_set` of `0` in `L²(0, τ; U)` (`0 ≤ τ`). If `f` satisfies
`(B1)` and `(B2)` and the linearized system `Δx'(t) = A Δx(t) + B Δu(t)` is exactly controllable
on `[0, τ]`, then the semilinear system is locally exactly controllable on `[0, τ]` within
`U_set`. -/
theorem locallyExactlyControllableOn_of_linearlyExactlyControllableOn
    {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {f : X → X} {τ : ℝ}
    {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))}
    (hτ : 0 ≤ τ) (hU : HasUniqueCtrlMildSolutionsOn S B f τ U_set)
    (hf : IsContFrechetDifferentiable f) (hf0 : f 0 = 0) (hdf0 : fderiv ℝ f 0 = 0)
    (hB1 : HasPowerRemainderBound f) (hB2 : HasLocallyLipschitzFDeriv f)
    (hlin : IsLinearlyExactlyControllableOn S B τ) :
    IsLocallyExactlyControllableOn S B f τ U_set := by
  have htτ : τ ∈ Icc 0 τ := ⟨hτ, le_rfl⟩
  have hA1 := isContFrechetDifferentiableOn_controllabilityMap hτ hU hf hB1 hB2 htτ
  have hA2 : fderiv ℝ (controllabilityMap S B f τ τ) 0 =
      SemilinearControl.linearReachMap S B (ContinuousLinearMap.id ℝ X) τ := by
    rw [fderiv_controllabilityMap_eq hτ hU hf hB1 hU.zero_mem htτ,
      linearizedControllabilityMap_zero_control_eq_linearReachMap hτ hU hf0 hdf0]
  exact locallyExactlyControllableOn_of_contDiffOn hU hf0 hτ
    ⟨U_set, hU.isOpen, hU.zero_mem, Subset.rfl, hA1⟩ hA2 hlin

end Theorem10

end Papers.arxiv_2005_12625
