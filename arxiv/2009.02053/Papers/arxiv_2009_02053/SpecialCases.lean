module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vartika Singh, Veeraruna Kavitha,
   "Asymmetric Information Acquisition Games", arXiv:2009.02053v1,
   https://arxiv.org/abs/2009.02053. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_02053.ReducedGame

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Symmetric Large-Horizon Asymptotics, Monotone-Reward Solutions, and Non-Vacuity

This module formalizes the special-case analyses (`ReducedGame.tex:339-435`) of Vartika Singh and
Veeraruna Kavitha, *"Asymmetric Information Acquisition Games"* (`arXiv:2009.02053v1`), entirely
under standard Lean axioms:

## Main declarations

- **Symmetric $n$-player, $M$-lock game and large-$T$ asymptotics** (`symGameParams`,
  `asymptoticUpsilon`, `symStoppingBound`, `asymptoticSymLockZeroThreshold`):
  exact two-lock formulas (`thetaOptPost_symGameParams_two`, `barUpsilon_symGameParams_two`),
  equivalence between the backward continuation limit and the stopping-index representation
  (`asymptoticUpsilon_eq_sum_sub`), pointwise large-$T$ convergence
  (`tendsto_barUpsilon_symGameParams`), and unique symmetric equilibrium thresholds converging as
  $T \to \infty$ (`symLockZeroThreshold`, `symLockZeroThreshold_fixedPoint`,
  `symLockZeroThreshold_unique`, `symLockZeroThreshold_isReducedGameNashEquilibrium`,
  `symLockZeroThreshold_isFullGameNashEquilibrium`, `tendsto_symLockZeroThreshold`).
- **Asymmetric monotone-reward closed form and exact single-lock solution**
  (`monotoneLockZeroThreshold`, `monotoneLockZeroThresholdTop`, `monotoneLockZeroProfile`):
  stepwise difference and monotonicity (`monotoneLockZeroThreshold_step`,
  `monotoneLockZeroThreshold_antitone`), exact single-lock fixed-point, reduced-game Nash
  equilibrium, and full-game Nash equilibrium verification (`monotoneLockZeroProfile_fixedPoint`,
  `monotoneLockZeroProfile_isReducedGameNashEquilibrium`,
  `monotoneLockZeroProfile_isFullGameNashEquilibrium`), plus multi-lock large-$T$ post-lock-1
  convergence under $c_k^i > \nu$ (`thetaOptPost_eq_horizon_of_gt_tradeoff`,
  `tendsto_barUpsilon_of_gt_tradeoff`).
- **Concrete intended-domain non-vacuity witness** (`concreteTwoLockAsymmetricGame`,
  `isValidGameParams_concreteTwoLockAsymmetricGame`,
  `concreteTwoLockAsymmetricGame_nondegenerate`): a concrete two-player, two-lock asymmetric game
  jointly satisfying validity and strict non-degeneracy hypotheses.

## Source correspondence
- `ReducedGame.tex:342-378` — symmetric $M = 2$ closed forms, general-$M$ stopping-index limit
  $M_k^o$, and large-$T$ equilibrium threshold $\theta_1^*$.
- `ReducedGame.tex:381-433`, Eq. (20) — monotone-reward large-$T$ post-lock-1 limits,
  backward-recursive $\theta_1^{m*}$ formula, monotonicity, and exactness for $M = 1$.

## Implementation notes
- In Eq. (20) (`ReducedGame.tex:427-430`), setting $i = n - 1$ (player $1$, zero-indexed $m = 0$)
  yields a zero denominator $(n - i - 1)\beta = 0$. As proved in
  `monotoneLockZeroProfile_fixedPoint`, the exact single-lock equilibrium threshold for player $0$
  is $T$ when $c_1^0 > c_1^1$ and $\theta_1^{1*}$ when $c_1^0 = c_1^1$; see `README.md`
  (`## Formalization Notes`) and `Errata.lean`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology Interval

namespace Papers.arxiv_2009_02053

/-! ### Helper Lemmas on Thresholds, Exponential Integrals, and Fixed Points -/

private lemma continuousOn_sum_real {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (S : Set ℝ) (hf : ∀ m ∈ s, ContinuousOn (f m) S) :
    ContinuousOn (fun t ↦ ∑ m ∈ s, f m t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have hfun : (fun t ↦ ∑ m ∈ insert a s, f m t) = fun t ↦ f a t + ∑ m ∈ s, f m t := by
      ext t; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm))

private lemma integral_exp_neg_rate (β a b : ℝ) :
    ∫ s in a..b, β * Real.exp (-β * (s - a)) = 1 - Real.exp (-β * (b - a)) := by
  have hderiv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun u : ℝ ↦ -Real.exp (-β * (u - a))) (β * Real.exp (-β * (s - a))) s :=
    fun s _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ -β * (u - a)) (-β) s := by
        simpa using ((hasDerivAt_id s).sub_const a).const_mul (-β)
      convert h1.exp.neg using 1
      ring
  have hcont : Continuous (fun s : ℝ ↦ β * Real.exp (-β * (s - a))) :=
    continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.continuousOn.intervalIntegrable]
  simp only [sub_self, mul_zero, Real.exp_zero]
  ring

private lemma optimalStageThreshold_const (c ν T : ℝ) (hT : 0 ≤ T) :
    optimalStageThreshold (fun _ ↦ c) ν T = if ν < c then T else 0 := by
  rw [optimalStageThreshold_def]
  split_ifs with hlt
  · have hset : { t ∈ Set.Icc 0 T | c ≤ ν } ∪ {T} = {T} := by
      ext t
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.elim (fun h' ↦ absurd h'.2 (not_le.mpr hlt)) id, Or.inr⟩
    rw [hset, csInf_singleton]
  · have h0_mem : (0 : ℝ) ∈ { t ∈ Set.Icc 0 T | c ≤ ν } ∪ {T} :=
      Or.inl ⟨⟨le_rfl, hT⟩, not_lt.mp hlt⟩
    have hbdd : BddBelow ({ t ∈ Set.Icc 0 T | c ≤ ν } ∪ {T}) :=
      ⟨0, fun _ ht ↦ ht.elim (fun h' ↦ h'.1.1) (fun h' ↦ h' ▸ hT)⟩
    exact le_antisymm (csInf_le hbdd h0_mem)
      (le_csInf ⟨0, h0_mem⟩ fun _ ht ↦ ht.elim (fun h' ↦ h'.1.1) (fun h' ↦ h' ▸ hT))

private lemma closedFormReducedValue_const (c ν β T t : ℝ) (hT : 0 ≤ T) (ht : t ∈ Set.Icc 0 T) :
    closedFormReducedValue (fun _ ↦ c) ν β T t =
      if ν < c then (c - ν) * (1 - Real.exp (-β * (T - t))) else 0 := by
  split_ifs with hlt
  · have hth : optimalStageThreshold (fun _ ↦ c) ν T = T := by
      rw [optimalStageThreshold_const c ν T hT, ite_eq_left hlt]
    have ht_le : t ≤ optimalStageThreshold (fun _ ↦ c) ν T := by rw [hth]; exact ht.2
    rw [closedFormReducedValue_eq_integral_shift ht_le, hth]
    have hpull : ∫ s in t..T, (c - ν) * β * Real.exp (-β * (s - t)) =
        (c - ν) * ∫ s in t..T, β * Real.exp (-β * (s - t)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hpull, integral_exp_neg_rate β t T]
  · have hth : optimalStageThreshold (fun _ ↦ c) ν T = 0 := by
      rw [optimalStageThreshold_const c ν T hT, ite_eq_right hlt]
    have hle_t : optimalStageThreshold (fun _ ↦ c) ν T ≤ t := by rw [hth]; exact ht.1
    exact closedFormReducedValue_of_le hle_t

private lemma optimalStageThreshold_ge_of_forall_gt {h : ℝ → ℝ} {ν T R : ℝ}
    (hRT : R ≤ T) (hgt : ∀ s ∈ Set.Icc 0 R, ν < h s) :
    R ≤ optimalStageThreshold h ν T :=
  le_csInf ⟨T, Or.inr rfl⟩ fun t ht ↦ ht.elim
    (fun ⟨ht', hle⟩ ↦ by_contra fun hlt_R ↦
      not_le.mpr (hgt t ⟨ht'.1, (not_le.mp hlt_R).le⟩) hle)
    (fun hEq ↦ hEq ▸ hRT)

private lemma optimalStageThreshold_ge_of_forall_lt {h : ℝ → ℝ} {ν T R : ℝ}
    (hRT : R ≤ T) (hgt : ∀ s ∈ Set.Ico 0 R, ν < h s) :
    R ≤ optimalStageThreshold h ν T :=
  le_csInf ⟨T, Or.inr rfl⟩ fun t ht ↦ ht.elim
    (fun ⟨ht', hle⟩ ↦ by_contra fun hlt_R ↦
      not_le.mpr (hgt t ⟨ht'.1, not_le.mp hlt_R⟩) hle)
    (fun hEq ↦ hEq ▸ hRT)

private lemma optimalStageThreshold_le_of_le {h : ℝ → ℝ} {ν T θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Set.Icc 0 T) (hle : h θ₀ ≤ ν) :
    optimalStageThreshold h ν T ≤ θ₀ :=
  csInf_le ⟨0, fun _ ht ↦ ht.elim (fun h' ↦ h'.1.1) (fun h' ↦ h' ▸ hθ₀.1.trans hθ₀.2)⟩
    (Or.inl ⟨hθ₀, hle⟩)

private lemma optimalStageThreshold_eq_of_eq_of_strictAnti {h : ℝ → ℝ} {ν T θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Set.Icc 0 T) (hstrict : StrictAntiOn h (Set.Icc 0 θ₀)) (heq : h θ₀ = ν) :
    optimalStageThreshold h ν T = θ₀ :=
  le_antisymm (optimalStageThreshold_le_of_le hθ₀ heq.le)
    (optimalStageThreshold_ge_of_forall_lt hθ₀.2 fun _ hs ↦
      heq ▸ hstrict ⟨hs.1, hs.2.le⟩ ⟨hθ₀.1, le_rfl⟩ hs.2)

private lemma optimalStageThreshold_eq_horizon_of_gt {h : ℝ → ℝ} {ν T : ℝ}
    (hT : 0 ≤ T) (hgt : ∀ t ∈ Set.Icc 0 T, ν < h t) :
    optimalStageThreshold h ν T = T :=
  le_antisymm (optimalStageThreshold_mem_Icc hT).2
    (optimalStageThreshold_ge_of_forall_gt le_rfl hgt)

private lemma closedFormReducedValue_le_max_sub {h : ℝ → ℝ} {ν β T s B : ℝ}
    (hs0 : 0 ≤ s) (hsT : s ≤ T) (hβ : 0 < β) (hB : ∀ t ∈ Set.Icc 0 T, h t ≤ B) :
    closedFormReducedValue h ν β T s ≤ max 0 (B - ν) := by
  have hT0 : 0 ≤ T := hs0.trans hsT
  set θ := optimalStageThreshold h ν T
  have hθT : θ ≤ T := (optimalStageThreshold_mem_Icc hT0).2
  by_cases hlt : s < θ
  · rw [closedFormReducedValue_eq_integral_shift hlt.le]
    have hexp_cont : Continuous (fun t : ℝ ↦ max 0 (B - ν) * β * Real.exp (-β * (t - s))) :=
      continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
    have hint2 : IntervalIntegrable
        (fun t ↦ max 0 (B - ν) * β * Real.exp (-β * (t - s))) volume s θ :=
      hexp_cont.continuousOn.intervalIntegrable
    have hle_int : ∫ t in s..θ, (h t - ν) * β * Real.exp (-β * (t - s)) ≤
        ∫ t in s..θ, max 0 (B - ν) * β * Real.exp (-β * (t - s)) := by
      by_cases hint1 : IntervalIntegrable
          (fun t ↦ (h t - ν) * β * Real.exp (-β * (t - s))) volume s θ
      · refine intervalIntegral.integral_mono_on hlt.le hint1 hint2 fun t ht ↦ ?_
        have hht : h t - ν ≤ max 0 (B - ν) :=
          (sub_le_sub_right (hB t ⟨hs0.trans ht.1, ht.2.trans hθT⟩) ν).trans (le_max_right _ _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hht hβ.le) (Real.exp_pos _).le
      · rw [intervalIntegral.integral_undef hint1]
        exact intervalIntegral.integral_nonneg hlt.le fun t _ ↦
          mul_nonneg (mul_nonneg (le_max_left _ _) hβ.le) (Real.exp_pos _).le
    have hval : ∫ t in s..θ, max 0 (B - ν) * β * Real.exp (-β * (t - s)) =
        max 0 (B - ν) * (1 - Real.exp (-β * (θ - s))) := by
      have hpull : ∫ t in s..θ, max 0 (B - ν) * β * Real.exp (-β * (t - s)) =
          max 0 (B - ν) * ∫ t in s..θ, β * Real.exp (-β * (t - s)) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [hpull, integral_exp_neg_rate β s θ]
    have h1 : 1 - Real.exp (-β * (θ - s)) ≤ 1 := by linarith [Real.exp_pos (-β * (θ - s))]
    calc ∫ t in s..θ, (h t - ν) * β * Real.exp (-β * (t - s))
        ≤ max 0 (B - ν) * (1 - Real.exp (-β * (θ - s))) := hle_int.trans_eq hval
      _ ≤ max 0 (B - ν) * 1 := mul_le_mul_of_nonneg_left h1 (le_max_left _ _)
      _ = max 0 (B - ν) := mul_one _
  · rw [closedFormReducedValue_of_le (not_lt.mp hlt)]
    exact le_max_left _ _

private lemma closedFormReducedValue_ge_of_lower {h : ℝ → ℝ} {ν β T t R L : ℝ}
    (ht0 : 0 ≤ t) (htR : t ≤ R) (hRT : R ≤ T) (hβ : 0 < β)
    (hh : ContinuousOn h (Set.Icc 0 T)) (hL : 0 < L)
    (hlow : ∀ s ∈ Set.Icc 0 R, ν + L ≤ h s) :
    L * (1 - Real.exp (-β * (R - t))) ≤ closedFormReducedValue h ν β T t := by
  have hT0 : 0 ≤ T := ht0.trans (htR.trans hRT)
  set θ := optimalStageThreshold h ν T
  have hRθ : R ≤ θ := optimalStageThreshold_ge_of_forall_gt hRT fun s hs ↦ by
    linarith [hlow s hs]
  have hθT : θ ≤ T := (optimalStageThreshold_mem_Icc hT0).2
  rw [closedFormReducedValue_eq_integral_shift (htR.trans hRθ)]
  have hcont_f : ContinuousOn (fun s ↦ (h s - ν) * β * Real.exp (-β * (s - t))) (Set.Icc t θ) :=
    (((hh.mono (Set.Icc_subset_Icc ht0 hθT)).sub continuousOn_const).mul continuousOn_const).mul
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
  have hint1 : IntervalIntegrable (fun s ↦ (h s - ν) * β * Real.exp (-β * (s - t))) volume t R :=
    (hcont_f.mono (Set.Icc_subset_Icc_right hRθ)).intervalIntegrable_of_Icc htR
  have hint2 : IntervalIntegrable (fun s ↦ (h s - ν) * β * Real.exp (-β * (s - t))) volume R θ :=
    (hcont_f.mono (Set.Icc_subset_Icc_left htR)).intervalIntegrable_of_Icc hRθ
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have htail_nn : 0 ≤ ∫ s in R..θ, (h s - ν) * β * Real.exp (-β * (s - t)) := by
    rw [intervalIntegral.integral_of_le hRθ]
    refine setIntegral_nonneg_ae measurableSet_Ioc ?_
    filter_upwards [ae_iff.2 (by simp : volume {s : ℝ | ¬s ≠ θ} = 0)] with s hs_ne hs_mem
    have hmem : s ∈ Set.Icc 0 T := ⟨(ht0.trans htR).trans hs_mem.1.le, hs_mem.2.trans hθT⟩
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr
      (lt_of_lt_optimalStageThreshold hmem (hs_mem.2.lt_of_ne hs_ne)).le) hβ.le) (Real.exp_pos _).le
  have hconst_cont : Continuous (fun s : ℝ ↦ L * β * Real.exp (-β * (s - t))) :=
    continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
  have hhead_ge : ∫ s in t..R, L * β * Real.exp (-β * (s - t)) ≤
      ∫ s in t..R, (h s - ν) * β * Real.exp (-β * (s - t)) :=
    intervalIntegral.integral_mono_on htR hconst_cont.continuousOn.intervalIntegrable hint1
      fun s hs ↦ mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith [hlow s ⟨ht0.trans hs.1, hs.2⟩]) hβ.le)
        (Real.exp_pos _).le
  have hval : ∫ s in t..R, L * β * Real.exp (-β * (s - t)) = L * (1 - Real.exp (-β * (R - t))) := by
    have hpull : ∫ s in t..R, L * β * Real.exp (-β * (s - t)) =
        L * ∫ s in t..R, β * Real.exp (-β * (s - t)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hpull, integral_exp_neg_rate β t R]
  linarith

private lemma isReducedGameNashEquilibrium_of_fixedPoint {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) {θ₁ : Fin p.numPlayers → ℝ}
    (hfp : ∀ i, θ₁ i =
      optimalStageThreshold
        (fun t ↦ (p.reward i ⟨0, hp.numLocks_pos⟩ + upsilonOptimal p i t) *
          Real.exp (-∑ m ∈ Finset.univ.erase i, p.maxRate m * min t (θ₁ m)))
        p.tradeoff p.horizon) :
    IsReducedGameNashEquilibrium p
      (fun i k ↦ if k.1 = 0 then θ₁ i else thetaOptPost p i k.1) := by
  let θ : Fin p.numPlayers → Fin p.numLocks → ℝ :=
    fun i k ↦ if k.1 = 0 then θ₁ i else thetaOptPost p i k.1
  have hθ₁_mem : ∀ i, θ₁ i ∈ Set.Icc 0 p.horizon := fun i ↦
    hfp i ▸ optimalStageThreshold_mem_Icc hp.horizon_nonneg
  have hθ_mem : ∀ i, θ i ∈ reducedStrategySet p i := fun i k ↦ by
    dsimp only [θ]
    split_ifs
    · exact hθ₁_mem i
    · exact thetaOptPost_mem_Icc hp i k.1
  rw [isReducedGameNashEquilibrium_iff_forall_bestResponse]
  intro i
  refine (isReducedGameBestResponse_of_oneDim hp i hθ_mem (hθ₁_mem i)).mpr fun θ₁' hθ₁' ↦ ?_
  let h : ℝ → ℝ := fun t ↦ (p.reward i ⟨0, hp.numLocks_pos⟩ + upsilonOptimal p i t) *
    Real.exp (-∑ m ∈ Finset.univ.erase i, p.maxRate m * min t (θ₁ m))
  have hθ_zero : (fun m ↦ θ m ⟨0, hp.numLocks_pos⟩) = θ₁ := by ext m; simp [θ]
  have hu_eq : ∀ t ∈ Set.Icc 0 p.horizon, upsilonOptimal p i t = barUpsilon p i 1 t :=
    fun _ ht ↦ Thm_Upsilon_two_part2 hp i ht
  have hu_cont : ContinuousOn (upsilonOptimal p i) (Set.Icc 0 p.horizon) :=
    (continuousOn_barUpsilon hp i 1).congr hu_eq
  have hu_anti : AntitoneOn (upsilonOptimal p i) (Set.Icc 0 p.horizon) := fun x hx y hy hxy ↦ by
    rw [hu_eq x hx, hu_eq y hy]; exact antitoneOn_barUpsilon hp i 1 hx hy hxy
  have hu_nn : ∀ t ∈ Set.Icc 0 p.horizon, 0 ≤ upsilonOptimal p i t := fun t ht ↦ by
    rw [hu_eq t ht]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp.numLocks_pos) with h1 | hgt1
    · rw [barUpsilon_def, ← h1, Nat.sub_self, barUpsilonAux_zero]
    · exact (Thm_Upsilon_two_part1 hp i hgt1).2.2 t ht
  have hexp_cont : ContinuousOn
      (fun t ↦ Real.exp (-∑ m ∈ Finset.univ.erase i, p.maxRate m * min t (θ₁ m)))
      (Set.Icc 0 p.horizon) :=
    Real.continuous_exp.comp_continuousOn (ContinuousOn.neg (continuousOn_sum_real _ _ _ fun _ _ ↦
      continuousOn_const.mul (continuousOn_id.inf continuousOn_const)))
  have hexp_anti : AntitoneOn
      (fun t ↦ Real.exp (-∑ m ∈ Finset.univ.erase i, p.maxRate m * min t (θ₁ m)))
      (Set.Icc 0 p.horizon) := fun _ _ _ _ hxy ↦
    Real.exp_le_exp.mpr (neg_le_neg (Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonneg_left (min_le_min_right _ hxy) (hp.maxRate_pos m).le))
  have hh_cont : ContinuousOn h (Set.Icc 0 p.horizon) :=
    (continuousOn_const.add hu_cont).mul hexp_cont
  have hh_anti : AntitoneOn h (Set.Icc 0 p.horizon) := fun x hx y hy hxy ↦
    mul_le_mul (add_le_add le_rfl (hu_anti hx hy hxy)) (hexp_anti hx hy hxy)
      (Real.exp_pos _).le (add_nonneg (hp.reward_nonneg i _) (hu_nn x hx))
  rw [hθ_zero, reducedOneDimPayoff_def, reducedOneDimPayoff_def,
    dite_eq_left hp.numLocks_pos, dite_eq_left hp.numLocks_pos]
  change reducedStageIntegral h p.tradeoff (p.maxRate i) 0 θ₁' ≤
    reducedStageIntegral h p.tradeoff (p.maxRate i) 0 (θ₁ i)
  rw [hfp i, reducedStageIntegral_optimalStageThreshold le_rfl hp.horizon_nonneg
    (hp.maxRate_pos i).le hh_cont]
  exact reducedStageIntegral_le_closedFormReducedValue le_rfl hp.horizon_nonneg hθ₁'.2
    (hp.maxRate_pos i).le hh_cont hh_anti

/-! ### Part 1: Symmetric Case and Large-$T$ Asymptotics (`ReducedGame.tex:342-378`) -/

/-- Symmetric $n$-player, $M$-lock acquisition game with uniform rate `β`, effort trade-off `ν`,
common stage rewards `c : Fin M → ℝ`, and terminal horizon `T`. -/
def symGameParams (n M : ℕ) (β ν : ℝ) (c : Fin M → ℝ) (T : ℝ) : AcquisitionGameParams where
  numPlayers := n
  numLocks := M
  horizon := T
  tradeoff := ν
  maxRate := fun _ ↦ β
  reward := fun _ k ↦ c k

/-- Definitional unfolding of `symGameParams`. -/
theorem symGameParams_def (n M : ℕ) (β ν : ℝ) (c : Fin M → ℝ) (T : ℝ) :
    symGameParams n M β ν c T = ⟨n, M, T, ν, fun _ ↦ β, fun _ k ↦ c k⟩ :=
  rfl

@[simp]
theorem symGameParams_numPlayers (n M : ℕ) (β ν : ℝ) (c : Fin M → ℝ) (T : ℝ) :
    (symGameParams n M β ν c T).numPlayers = n :=
  rfl

@[simp]
theorem symGameParams_numLocks (n M : ℕ) (β ν : ℝ) (c : Fin M → ℝ) (T : ℝ) :
    (symGameParams n M β ν c T).numLocks = M :=
  rfl

@[simp]
theorem symGameParams_horizon (n M : ℕ) (β ν : ℝ) (c : Fin M → ℝ) (T : ℝ) :
    (symGameParams n M β ν c T).horizon = T :=
  rfl

@[simp]
theorem symGameParams_tradeoff (n M : ℕ) (β ν : ℝ) (c : Fin M → ℝ) (T : ℝ) :
    (symGameParams n M β ν c T).tradeoff = ν :=
  rfl

@[simp]
theorem symGameParams_maxRate (n M : ℕ) (β ν : ℝ) (c : Fin M → ℝ) (T : ℝ) (i : Fin n) :
    (symGameParams n M β ν c T).maxRate i = β :=
  rfl

@[simp]
theorem symGameParams_reward (n M : ℕ) (β ν : ℝ) (c : Fin M → ℝ) (T : ℝ)
    (i : Fin n) (k : Fin M) :
    (symGameParams n M β ν c T).reward i k = c k :=
  rfl

/-- Validity of `symGameParams` under standard positivity and nonnegativity assumptions. -/
theorem isValidGameParams_symGameParams {n M : ℕ} {β ν T : ℝ} {c : Fin M → ℝ}
    (hn : 0 < n) (hM : 0 < M) (hT : 0 < T) (hν : 0 < ν) (hβ : 0 < β) (hc : ∀ k, 0 ≤ c k) :
    IsValidGameParams (symGameParams n M β ν c T) :=
  ⟨hn, hM, hT, hν, fun _ ↦ hβ, fun _ k ↦ hc k⟩

/-- Exact second-stage threshold $\theta_2^* = T \mathbf{1}_{\{c_1 > \nu\}}$ for a symmetric
two-lock game on positive horizon $T > 0$. -/
theorem thetaOptPost_symGameParams_two {n : ℕ} {β ν T : ℝ} {c : Fin 2 → ℝ}
    (hT : 0 < T) (i : Fin n) :
    thetaOptPost (symGameParams n 2 β ν c T) i 1 = if ν < c 1 then T else 0 := by
  let p := symGameParams n 2 β ν c T
  let ip : Fin p.numPlayers := i
  change thetaOptPost p ip 1 = if ν < c 1 then T else 0
  rw [thetaOptPost_def]
  have h12 : 1 < p.numLocks := by dsimp only [p, symGameParams]; decide
  have hfn : (fun s ↦ lockReward p ip 1 + barUpsilon p ip 2 s) = fun _ ↦ c 1 := by
    ext s
    rw [lockReward_of_lt p ip h12, barUpsilon_def]
    dsimp only [p, ip, symGameParams]
    rw [Nat.sub_self, barUpsilonAux_zero, add_zero]
    rfl
  rw [hfn]
  exact optimalStageThreshold_const (c 1) ν T hT.le

/-- Exact second-stage continuation value
$\Upsilon_2^*(t) = (c_1 - \nu)(1 - e^{-\beta(T - t)})\mathbf{1}_{\{c_1 > \nu\}}$ for a symmetric
two-lock game at $t \in [0, T]$ with $T > 0$. -/
theorem barUpsilon_symGameParams_two {n : ℕ} {β ν T t : ℝ} {c : Fin 2 → ℝ}
    (hT : 0 < T) (i : Fin n) (ht : t ∈ Set.Icc 0 T) :
    barUpsilon (symGameParams n 2 β ν c T) i 1 t =
      if ν < c 1 then (c 1 - ν) * (1 - Real.exp (-β * (T - t))) else 0 := by
  let p := symGameParams n 2 β ν c T
  let ip : Fin p.numPlayers := i
  change barUpsilon p ip 1 t = _
  rw [barUpsilon_def]
  have hsub : p.numLocks - 1 = 1 := rfl
  have h12 : 1 < p.numLocks := by dsimp only [p, symGameParams]; decide
  rw [hsub, barUpsilonAux_succ]
  have hfn : (fun s ↦ lockReward p ip (p.numLocks - 1) + barUpsilonAux p ip 0 s) = fun _ ↦ c 1 := by
    ext s
    rw [hsub, lockReward_of_lt p ip h12, barUpsilonAux_zero, add_zero]
    rfl
  rw [hfn]
  exact closedFormReducedValue_const (c 1) ν β T t hT.le ht

/-- Backward-recursive large-$T$ asymptotic continuation value parameterized by remaining stages
`rem = M - k`. -/
noncomputable def asymptoticUpsilonAux {M : ℕ} (ν : ℝ) (c : Fin M → ℝ) : ℕ → ℝ
  | 0 => 0
  | rem + 1 =>
    max 0 ((if hk : M - (rem + 1) < M then c ⟨M - (rem + 1), hk⟩ else 0) +
      asymptoticUpsilonAux ν c rem - ν)

@[simp]
theorem asymptoticUpsilonAux_zero {M : ℕ} (ν : ℝ) (c : Fin M → ℝ) :
    asymptoticUpsilonAux ν c 0 = 0 :=
  rfl

theorem asymptoticUpsilonAux_succ {M : ℕ} (ν : ℝ) (c : Fin M → ℝ) (rem : ℕ) :
    asymptoticUpsilonAux ν c (rem + 1) =
      max 0 ((if hk : M - (rem + 1) < M then c ⟨M - (rem + 1), hk⟩ else 0) +
        asymptoticUpsilonAux ν c rem - ν) :=
  rfl

/-- Large-horizon asymptotic continuation value $\Upsilon_k^\infty$ at 0-indexed stage `k`. -/
noncomputable def asymptoticUpsilon (M : ℕ) (ν : ℝ) (c : Fin M → ℝ) (k : ℕ) : ℝ :=
  asymptoticUpsilonAux ν c (M - k)

/-- Definitional unfolding of `asymptoticUpsilon`. -/
theorem asymptoticUpsilon_def (M : ℕ) (ν : ℝ) (c : Fin M → ℝ) (k : ℕ) :
    asymptoticUpsilon M ν c k = asymptoticUpsilonAux ν c (M - k) :=
  rfl

/-- Backward-recursive upper exclusive stopping bound $L_k \in [k, M]$ parameterized by
`rem = M - k`, so that `Finset.Ico k L_k` captures the profitable suffix of stages from `k`. -/
noncomputable def symStoppingBoundAux {M : ℕ} (ν : ℝ) (c : Fin M → ℝ) : ℕ → ℕ
  | 0 => M
  | rem + 1 =>
    let k := M - (rem + 1)
    let L' := symStoppingBoundAux ν c rem
    if (L' - k : ℝ) * ν ≤ ∑ l ∈ Finset.Ico k L', (if hl : l < M then c ⟨l, hl⟩ else 0)
    then L' else k

/-- Exclusive stopping index $L_k \in [k, M]$: the active suffix of stages summed in
`asymptoticUpsilon M ν c k` is `Finset.Ico k L_k` (empty when $L_k = k$). -/
noncomputable def symStoppingBound (M : ℕ) (ν : ℝ) (c : Fin M → ℝ) (k : ℕ) : ℕ :=
  symStoppingBoundAux ν c (M - k)

/-- Definitional unfolding of `symStoppingBound`. -/
theorem symStoppingBound_def (M : ℕ) (ν : ℝ) (c : Fin M → ℝ) (k : ℕ) :
    symStoppingBound M ν c k = symStoppingBoundAux ν c (M - k) :=
  rfl

private lemma symStoppingBoundAux_spec {M : ℕ} (ν : ℝ) (c : Fin M → ℝ) :
    ∀ rem ≤ M,
      let k := M - rem
      let L := symStoppingBoundAux ν c rem
      k ≤ L ∧ L ≤ M ∧
      asymptoticUpsilonAux ν c rem =
        (∑ l ∈ Finset.Ico k L, if hl : l < M then c ⟨l, hl⟩ else 0) -
          ((L - k : ℕ) : ℝ) * ν := by
  intro rem
  induction rem with
  | zero => intro _; simp [symStoppingBoundAux]
  | succ rem ih =>
    intro hrem
    have ih' := ih (Nat.le_of_succ_le hrem)
    set k := M - (rem + 1)
    set L' := symStoppingBoundAux ν c rem
    let rew : ℕ → ℝ := fun l ↦ if hl : l < M then c ⟨l, hl⟩ else 0
    have hk_lt : k < M := by dsimp only [k]; omega
    have hk_succ : k + 1 = M - rem := by dsimp only [k]; omega
    have hk1_le : k + 1 ≤ L' := hk_succ ▸ ih'.1
    have hsum_split : ∑ l ∈ Finset.Ico k L', rew l =
        rew k + ∑ l ∈ Finset.Ico (k + 1) L', rew l := by
      rw [← Finset.sum_eq_sum_Ico_succ_bot (by omega : k < L')]
    have hcast_diff : ((L' - k : ℕ) : ℝ) = 1 + ((L' - (k + 1) : ℕ) : ℝ) := by
      have hnat : L' - k = 1 + (L' - (k + 1)) := by omega
      rw [hnat, Nat.cast_add, Nat.cast_one]
    have hval_eq : rew k + asymptoticUpsilonAux ν c rem - ν =
        (∑ l ∈ Finset.Ico k L', rew l) - ((L' - k : ℕ) : ℝ) * ν := by
      have hih_eq : asymptoticUpsilonAux ν c rem =
          (∑ l ∈ Finset.Ico (k + 1) L', rew l) - ((L' - (k + 1) : ℕ) : ℝ) * ν := by
        rw [hk_succ]; exact ih'.2.2
      rw [hih_eq, hsum_split, hcast_diff]
      ring
    have hcast_sub : (L' - k : ℝ) = ((L' - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : k ≤ L')]
    dsimp only [symStoppingBoundAux]
    change k ≤ (if (L' - k : ℝ) * ν ≤ ∑ l ∈ Finset.Ico k L', rew l then L' else k) ∧
      (if (L' - k : ℝ) * ν ≤ ∑ l ∈ Finset.Ico k L', rew l then L' else k) ≤ M ∧
      asymptoticUpsilonAux ν c (rem + 1) = _
    rw [asymptoticUpsilonAux_succ]
    change _ ∧ _ ∧ max 0 (rew k + asymptoticUpsilonAux ν c rem - ν) = _
    rw [hval_eq, hcast_sub]
    split_ifs with hcond
    · exact ⟨by omega, ih'.2.1, max_eq_right (sub_nonneg.mpr hcond)⟩
    · refine ⟨le_rfl, hk_lt.le, ?_⟩
      rw [Finset.Ico_self, Finset.sum_empty, Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero]
      exact max_eq_left (sub_nonpos.mpr (le_of_not_ge hcond))

/-- Exact algebraic equivalence between `asymptoticUpsilon M ν c k` and the stopping-index net
reward sum $\sum_{l=k}^{L_k-1} c_l - (L_k - k)\nu$ for `k ≤ M`. -/
theorem asymptoticUpsilon_eq_sum_sub {M : ℕ} (ν : ℝ) (c : Fin M → ℝ) {k : ℕ} (hk : k ≤ M) :
    k ≤ symStoppingBound M ν c k ∧ symStoppingBound M ν c k ≤ M ∧
      asymptoticUpsilon M ν c k =
        (∑ l ∈ Finset.Ico k (symStoppingBound M ν c k),
          if hl : l < M then c ⟨l, hl⟩ else 0) -
          ((symStoppingBound M ν c k - k : ℕ) : ℝ) * ν := by
  have hspec := symStoppingBoundAux_spec ν c (M - k) (Nat.sub_le M k)
  rwa [Nat.sub_sub_self hk] at hspec

private lemma barUpsilonAux_le_asymptotic_gen {p : AcquisitionGameParams}
    (i : Fin p.numPlayers) (hβ : 0 < p.maxRate i) :
    ∀ (rem : ℕ) (s : ℝ), s ∈ Set.Icc 0 p.horizon →
      barUpsilonAux p i rem s ≤ asymptoticUpsilonAux p.tradeoff (p.reward i) rem := by
  intro rem
  induction rem with
  | zero => intro _ _; simp
  | succ rem ih =>
    intro s hs
    rw [barUpsilonAux_succ, asymptoticUpsilonAux_succ]
    refine closedFormReducedValue_le_max_sub hs.1 hs.2 hβ fun u hu ↦ ?_
    rw [lockReward_def]
    exact add_le_add le_rfl (ih u hu)

private lemma tendsto_barUpsilonAux_gen {n M : ℕ} {β : Fin n → ℝ} {ν : ℝ}
    {c : Fin n → Fin M → ℝ}
    (hn : 0 < n) (hM : 0 < M) (hν : 0 < ν) (hβ : ∀ j, 0 < β j) (hc : ∀ j k, 0 ≤ c j k)
    (i : Fin n) :
    ∀ (rem : ℕ), rem ≤ M → ∀ (t : ℝ), 0 ≤ t →
      Tendsto (fun T : ℝ ↦ barUpsilonAux ⟨n, M, T, ν, β, c⟩ i rem t)
        atTop (𝓝 (asymptoticUpsilonAux ν (c i) rem)) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp
  | succ rem ih =>
    intro hrem t ht0
    have hrem_le : rem ≤ M := Nat.le_of_succ_le hrem
    set ck := if hk : M - (rem + 1) < M then c i ⟨M - (rem + 1), hk⟩ else 0
    set V := asymptoticUpsilonAux ν (c i) rem
    set A := ck + V - ν
    have hgoal_val : asymptoticUpsilonAux ν (c i) (rem + 1) = max 0 A := rfl
    rw [hgoal_val]
    rcases le_or_gt A 0 with hA_le | hA_pos
    · rw [max_eq_left hA_le]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (max t 1)] with T hT
      have hT_pos : 0 < T := lt_of_lt_of_le one_pos ((le_max_right t 1).trans hT)
      let pT : AcquisitionGameParams := ⟨n, M, T, ν, β, c⟩
      have hnn : 0 ≤ barUpsilonAux pT i (rem + 1) t :=
        barUpsilonAux_succ pT i rem t ▸ closedFormReducedValue_nonneg hT_pos.le (hβ i).le ht0
      have hup := barUpsilonAux_le_asymptotic_gen (p := pT) i (hβ i) (rem + 1) t
        ⟨ht0, (le_max_left t 1).trans hT⟩
      dsimp only [pT] at hup
      rw [hgoal_val, max_eq_left hA_le] at hup
      exact (le_antisymm hup hnn).symm
    · rw [max_eq_right hA_pos.le, Metric.tendsto_atTop]
      intro ε hε
      set δ := min (A / 2) (ε / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hA_pos) (half_pos hε)
      have hδ_lt_A : δ < A := (min_le_left _ _).trans_lt (half_lt_self hA_pos)
      have hδ_le_eps : δ ≤ ε / 2 := min_le_right _ _
      have hexp_lim : Tendsto (fun R : ℝ ↦ (A - δ) * (1 - Real.exp (-(β i) * (R - t))))
          atTop (𝓝 (A - δ)) := by
        have hlin : Tendsto (fun R : ℝ ↦ -(β i) * (R - t)) atTop atBot :=
          (tendsto_neg_atTop_atBot.comp ((tendsto_atTop_add_const_right atTop (-t)
            tendsto_id).const_mul_atTop (hβ i))).congr fun R ↦ by dsimp [Function.comp]; ring
        have hexp0 : Tendsto (fun R : ℝ ↦ Real.exp (-(β i) * (R - t))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp hlin
        simpa only [sub_zero, mul_one] using
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0).const_mul (A - δ)
      obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp hexp_lim) (ε / 2) (half_pos hε)
      set R := max (max R₀ (t + 1)) 1
      have hR_ge_R₀ : R₀ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
      have htR : t ≤ R := by linarith [(le_max_right R₀ (t + 1)).trans (le_max_left _ 1)]
      have hR_ge_one : 1 ≤ R := le_max_right _ _
      have hR0_nn : 0 ≤ R := zero_le_one.trans hR_ge_one
      have hR_low : A - ε < (A - δ) * (1 - Real.exp (-(β i) * (R - t))) := by
        have hdist := hR₀ R hR_ge_R₀; rw [Real.dist_eq, abs_lt] at hdist; linarith
      obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp (ih hrem_le R hR0_nn) δ hδ_pos
      refine ⟨max T₁ (R + 1), fun T hT ↦ ?_⟩
      have hT_ge_T₁ : T₁ ≤ T := (le_max_left _ _).trans hT
      have hRT : R ≤ T := by linarith [(le_max_right T₁ (R + 1)).trans hT]
      have hT_pos : 0 < T := lt_of_lt_of_le one_pos (hR_ge_one.trans hRT)
      let pT : AcquisitionGameParams := ⟨n, M, T, ν, β, c⟩
      have hp : IsValidGameParams pT := ⟨hn, hM, hT_pos, hν, hβ, hc⟩
      have hupper : barUpsilonAux pT i (rem + 1) t ≤ A := by
        have hup := barUpsilonAux_le_asymptotic_gen (p := pT) i (hβ i) (rem + 1) t
          ⟨ht0, htR.trans hRT⟩
        dsimp only [pT] at hup; rwa [hgoal_val, max_eq_right hA_pos.le] at hup
      have hR_close : V - δ < barUpsilonAux pT i rem R := by
        have hdist := hT₁ T hT_ge_T₁; rw [Real.dist_eq, abs_lt] at hdist; linarith
      have hbar_eq : barUpsilon pT i (M - rem) = barUpsilonAux pT i rem := by
        ext s; rw [barUpsilon_def]; dsimp only [pT]; rw [Nat.sub_sub_self hrem_le]
      have hanti : AntitoneOn (barUpsilonAux pT i rem) (Set.Icc 0 T) :=
        hbar_eq ▸ antitoneOn_barUpsilon hp i (M - rem)
      have hcont : ContinuousOn (barUpsilonAux pT i rem) (Set.Icc 0 T) :=
        hbar_eq ▸ continuousOn_barUpsilon hp i (M - rem)
      have hlow : (A - δ) * (1 - Real.exp (-(β i) * (R - t))) ≤
          barUpsilonAux pT i (rem + 1) t := by
        rw [barUpsilonAux_succ]
        refine closedFormReducedValue_ge_of_lower ht0 htR hRT (hβ i)
          (continuousOn_const.add hcont) (sub_pos.mpr hδ_lt_A) fun s hs ↦ ?_
        have hmono := hanti ⟨hs.1, hs.2.trans hRT⟩ ⟨hR0_nn, hRT⟩ hs.2
        have hrew : lockReward pT i (pT.numLocks - (rem + 1)) = ck := by rw [lockReward_def]
        change ν + (A - δ) ≤ lockReward pT i (pT.numLocks - (rem + 1)) + barUpsilonAux pT i rem s
        rw [hrew]; linarith
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- **Pointwise Large-Horizon Convergence of Continuation Values**:
for `n, M > 0`, `ν, β > 0`, nonnegative rewards `c`, every `i : Fin n`, `k : ℕ`, and fixed
`t ≥ 0`, `barUpsilon (symGameParams n M β ν c T) i k t → asymptoticUpsilon M ν c k` as
`T → ∞`. -/
theorem tendsto_barUpsilon_symGameParams {n M : ℕ} {β ν : ℝ} {c : Fin M → ℝ}
    (hn : 0 < n) (hM : 0 < M) (hν : 0 < ν) (hβ : 0 < β) (hc : ∀ k, 0 ≤ c k)
    (i : Fin n) (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) :
    Tendsto (fun T : ℝ ↦ barUpsilon (symGameParams n M β ν c T) i k t)
      atTop (𝓝 (asymptoticUpsilon M ν c k)) :=
  tendsto_barUpsilonAux_gen hn hM hν (fun _ ↦ hβ) (fun _ k' ↦ hc k') i (M - k) (Nat.sub_le M k) t
    ht0

/-- Large-horizon asymptotic symmetric lock-1 equilibrium threshold
$\max\{0, -\frac{1}{(n-1)\beta}\log(\frac{\nu}{c_0 + \Upsilon_1^\infty})\}$. -/
noncomputable def asymptoticSymLockZeroThreshold (n M : ℕ) (β ν : ℝ) (c : Fin M → ℝ) : ℝ :=
  if hM : 0 < M then
    if c ⟨0, hM⟩ + asymptoticUpsilon M ν c 1 ≤ ν then 0
    else -(1 / ((n - 1 : ℝ) * β)) * Real.log (ν / (c ⟨0, hM⟩ + asymptoticUpsilon M ν c 1))
  else 0

/-- Definitional unfolding of `asymptoticSymLockZeroThreshold`. -/
theorem asymptoticSymLockZeroThreshold_def (n M : ℕ) (β ν : ℝ) (c : Fin M → ℝ) :
    asymptoticSymLockZeroThreshold n M β ν c =
      if hM : 0 < M then
        if c ⟨0, hM⟩ + asymptoticUpsilon M ν c 1 ≤ ν then 0
        else -(1 / ((n - 1 : ℝ) * β)) * Real.log (ν / (c ⟨0, hM⟩ + asymptoticUpsilon M ν c 1))
      else 0 := rfl

/-- Exact symmetric lock-1 equilibrium threshold $\theta_1^*(T) \in [0, T]$ for the finite-horizon
symmetric game `symGameParams n M β ν c T`. -/
noncomputable def symLockZeroThreshold (n M : ℕ) (β ν : ℝ) (c : Fin M → ℝ) (T : ℝ) : ℝ :=
  if h0 : 0 < n ∧ 0 < M then
    optimalStageThreshold
      (fun t ↦ (c ⟨0, h0.2⟩ + barUpsilon (symGameParams n M β ν c T) ⟨0, h0.1⟩ 1 t) *
        Real.exp (-((n - 1 : ℝ) * β * t))) ν T
  else 0

/-- Definitional unfolding of `symLockZeroThreshold`. -/
theorem symLockZeroThreshold_def (n M : ℕ) (β ν : ℝ) (c : Fin M → ℝ) (T : ℝ) :
    symLockZeroThreshold n M β ν c T =
      if h0 : 0 < n ∧ 0 < M then
        optimalStageThreshold
          (fun t ↦ (c ⟨0, h0.2⟩ + barUpsilon (symGameParams n M β ν c T) ⟨0, h0.1⟩ 1 t) *
            Real.exp (-((n - 1 : ℝ) * β * t))) ν T
      else 0 := rfl

private lemma barUpsilonAux_symGameParams_player_indep {n M : ℕ} {β ν T : ℝ} {c : Fin M → ℝ}
    (i j : Fin n) :
    ∀ rem t, barUpsilonAux (symGameParams n M β ν c T) i rem t =
      barUpsilonAux (symGameParams n M β ν c T) j rem t := by
  let p := symGameParams n M β ν c T
  let ip : Fin p.numPlayers := i; let jp : Fin p.numPlayers := j
  change ∀ rem t, barUpsilonAux p ip rem t = barUpsilonAux p jp rem t
  intro rem; induction rem with
  | zero => intro _; rfl
  | succ rem ih =>
    intro t; rw [barUpsilonAux_succ, barUpsilonAux_succ]; congr 1; ext s
    have hrew : lockReward p ip (p.numLocks - (rem + 1)) =
        lockReward p jp (p.numLocks - (rem + 1)) := by rw [lockReward_def, lockReward_def]; rfl
    rw [hrew, ih s]

private lemma barUpsilon_symGameParams_player_indep {n M : ℕ} {β ν T : ℝ} {c : Fin M → ℝ}
    (i j : Fin n) (k : ℕ) (t : ℝ) :
    barUpsilon (symGameParams n M β ν c T) i k t =
      barUpsilon (symGameParams n M β ν c T) j k t :=
  barUpsilonAux_symGameParams_player_indep i j (M - k) t

private lemma thetaOptPost_symGameParams_player_indep {n M : ℕ} {β ν T : ℝ} {c : Fin M → ℝ}
    (i j : Fin n) (k : ℕ) :
    thetaOptPost (symGameParams n M β ν c T) i k =
      thetaOptPost (symGameParams n M β ν c T) j k := by
  let p := symGameParams n M β ν c T
  let ip : Fin p.numPlayers := i; let jp : Fin p.numPlayers := j
  change thetaOptPost p ip k = thetaOptPost p jp k
  rw [thetaOptPost_def, thetaOptPost_def]; congr 1; ext s
  have hrew : lockReward p ip k = lockReward p jp k := by rw [lockReward_def, lockReward_def]; rfl
  rw [hrew]; congr 1; exact barUpsilon_symGameParams_player_indep i j (k + 1) s

/-- The symmetric threshold `symLockZeroThreshold n M β ν c T` lies in $[0, T]$. -/
theorem symLockZeroThreshold_mem_Icc {n M : ℕ} {β ν T : ℝ} {c : Fin M → ℝ}
    (hn : 0 < n) (hM : 0 < M) (hT : 0 ≤ T) :
    symLockZeroThreshold n M β ν c T ∈ Set.Icc 0 T := by
  rw [symLockZeroThreshold_def, dite_eq_left ⟨hn, hM⟩]
  exact optimalStageThreshold_mem_Icc hT

private lemma sum_erase_symGameParams_maxRate {n M : ℕ} {β ν T x : ℝ} {c : Fin M → ℝ}
    (hn : 1 ≤ n) (i : Fin (symGameParams n M β ν c T).numPlayers) :
    ∑ m ∈ Finset.univ.erase i, (symGameParams n M β ν c T).maxRate m * x =
      (n - 1 : ℝ) * β * x := by
  have hcard : ((Finset.univ : Finset (Fin (symGameParams n M β ν c T).numPlayers)).erase i).card =
      n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; rfl
  have hcongr : ∑ m ∈ Finset.univ.erase i, (symGameParams n M β ν c T).maxRate m * x =
      ∑ _m ∈ Finset.univ.erase i, (β * x) := Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hcongr, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]; ring

private lemma optimalStageThreshold_eq_of_congr_upto {h g : ℝ → ℝ} {ν T θ : ℝ}
    (hT : 0 < T) (hθ : θ ∈ Set.Icc 0 T) (hθ_eq : θ = optimalStageThreshold g ν T)
    (hg_cont : ContinuousOn g (Set.Icc 0 T)) (h_eq : ∀ t ∈ Set.Icc 0 θ, h t = g t) :
    θ = optimalStageThreshold h ν T := by
  symm
  rcases eq_or_lt_of_le hθ.2 with hEqT | hltT
  · refine le_antisymm ?_ (optimalStageThreshold_ge_of_forall_lt hθ.2 fun t ht ↦ ?_)
    · rw [hEqT]; exact (optimalStageThreshold_mem_Icc hT.le).2
    · rw [h_eq t ⟨ht.1, ht.2.le⟩]
      exact lt_of_lt_optimalStageThreshold ⟨ht.1, ht.2.le.trans hθ.2⟩ (hθ_eq ▸ ht.2)
  · have h_at : h θ ≤ ν := by
      rw [h_eq θ ⟨hθ.1, le_rfl⟩, hθ_eq]
      exact optimalStageThreshold_spec_of_lt hT.le hg_cont (hθ_eq ▸ hltT)
    refine le_antisymm (optimalStageThreshold_le_of_le hθ h_at)
      (optimalStageThreshold_ge_of_forall_lt hθ.2 fun t ht ↦ ?_)
    rw [h_eq t ⟨ht.1, ht.2.le⟩]
    exact lt_of_lt_optimalStageThreshold ⟨ht.1, ht.2.le.trans hθ.2⟩ (hθ_eq ▸ ht.2)

/-- **Symmetric Fixed-Point Equation**:
for `2 ≤ n`, `0 < M`, `0 < T`, `0 < ν`, `0 < β`, nonnegative `c`, and every player `i : Fin n`,
`symLockZeroThreshold n M β ν c T` satisfies the coupled stage-0 optimal-threshold fixed-point
equation against identical opponent thresholds. -/
theorem symLockZeroThreshold_fixedPoint {n M : ℕ} {β ν T : ℝ} {c : Fin M → ℝ}
    (hn : 2 ≤ n) (hM : 0 < M) (hT : 0 < T) (hν : 0 < ν) (hβ : 0 < β) (hc : ∀ k, 0 ≤ c k)
    (i : Fin n) :
    let p := symGameParams n M β ν c T
    let θ₀ := symLockZeroThreshold n M β ν c T
    θ₀ = optimalStageThreshold
      (fun t ↦ (p.reward i ⟨0, hM⟩ + upsilonOptimal p i t) *
        Real.exp (-∑ m ∈ Finset.univ.erase i, p.maxRate m * min t θ₀))
      p.tradeoff p.horizon := by
  intro p θ₀
  have hn_pos : 0 < n := by omega
  have hp := isValidGameParams_symGameParams hn_pos hM hT hν hβ hc
  have hθ₀_mem : θ₀ ∈ Set.Icc 0 T := symLockZeroThreshold_mem_Icc hn_pos hM hT.le
  let i0 : Fin p.numPlayers := ⟨0, hn_pos⟩
  let ip : Fin p.numPlayers := i
  let g : ℝ → ℝ := fun t ↦ (c ⟨0, hM⟩ + barUpsilon p i0 1 t) * Real.exp (-((n - 1 : ℝ) * β * t))
  let h : ℝ → ℝ := fun t ↦ (p.reward ip ⟨0, hM⟩ + upsilonOptimal p ip t) *
    Real.exp (-∑ m ∈ Finset.univ.erase ip, p.maxRate m * min t θ₀)
  have hθ₀_def : θ₀ = optimalStageThreshold g ν T := by
    dsimp only [θ₀]; rw [symLockZeroThreshold_def, dite_eq_left ⟨hn_pos, hM⟩]
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    (continuousOn_const.add (continuousOn_barUpsilon hp i0 1)).mul
      (Real.continuous_exp.comp_continuousOn
        (ContinuousOn.neg (continuousOn_const.mul continuousOn_id)))
  change θ₀ = optimalStageThreshold h ν T
  refine optimalStageThreshold_eq_of_congr_upto hT hθ₀_mem hθ₀_def hg_cont fun t ht ↦ ?_
  dsimp only [h, g]
  rw [Thm_Upsilon_two_part2 hp ip ⟨ht.1, ht.2.trans hθ₀_mem.2⟩,
    sum_erase_symGameParams_maxRate (by omega) ip, min_eq_left ht.2]
  change (c ⟨0, hM⟩ + barUpsilon (symGameParams n M β ν c T) i 1 t) * _ = _
  rw [barUpsilon_symGameParams_player_indep i ⟨0, hn_pos⟩ 1 t]; rfl

/-- **Uniqueness of the Symmetric Fixed-Point Scalar**:
for `2 ≤ n`, `0 < M`, `0 < T`, `0 < ν`, `0 < β`, and nonnegative `c`, any scalar
`θ ∈ [0, T]` satisfying the symmetric stage-0 fixed-point equation coincides with
`symLockZeroThreshold n M β ν c T`. -/
theorem symLockZeroThreshold_unique {n M : ℕ} {β ν T θ : ℝ} {c : Fin M → ℝ}
    (hn : 2 ≤ n) (hM : 0 < M) (hT : 0 < T) (hν : 0 < ν) (hβ : 0 < β) (hc : ∀ k, 0 ≤ c k)
    (hθ_mem : θ ∈ Set.Icc 0 T)
    (hfp : θ = optimalStageThreshold
      (fun t ↦ (c ⟨0, hM⟩ +
          upsilonOptimal (symGameParams n M β ν c T) ⟨0, Nat.lt_of_lt_of_le zero_lt_two hn⟩ t) *
        Real.exp (-∑ m ∈ Finset.univ.erase ⟨0, Nat.lt_of_lt_of_le zero_lt_two hn⟩,
          (symGameParams n M β ν c T).maxRate m * min t θ))
      ν T) :
    θ = symLockZeroThreshold n M β ν c T := by
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le zero_lt_two hn
  have hp := isValidGameParams_symGameParams hn_pos hM hT hν hβ hc
  let p := symGameParams n M β ν c T
  let i0 : Fin p.numPlayers := ⟨0, hn_pos⟩
  let g : ℝ → ℝ := fun t ↦ (c ⟨0, hM⟩ + barUpsilon p i0 1 t) * Real.exp (-((n - 1 : ℝ) * β * t))
  let h : ℝ → ℝ := fun t ↦ (c ⟨0, hM⟩ + upsilonOptimal p i0 t) *
    Real.exp (-∑ m ∈ Finset.univ.erase i0, p.maxRate m * min t θ)
  have hh_cont : ContinuousOn h (Set.Icc 0 T) :=
    (continuousOn_const.add
      ((continuousOn_barUpsilon hp i0 1).congr fun _ ht ↦ Thm_Upsilon_two_part2 hp i0 ht)).mul
      (Real.continuous_exp.comp_continuousOn (ContinuousOn.neg (continuousOn_sum_real _ _ _
        fun _ _ ↦ continuousOn_const.mul (continuousOn_id.inf continuousOn_const))))
  rw [symLockZeroThreshold_def, dite_eq_left ⟨hn_pos, hM⟩]
  change θ = optimalStageThreshold g ν T
  refine optimalStageThreshold_eq_of_congr_upto hT hθ_mem hfp hh_cont fun t ht ↦ ?_
  dsimp only [h, g]
  rw [Thm_Upsilon_two_part2 hp i0 ⟨ht.1, ht.2.trans hθ_mem.2⟩,
    sum_erase_symGameParams_maxRate (by omega) i0, min_eq_left ht.2]

/-- The symmetric profile using `symLockZeroThreshold` at lock 1 and `thetaOptPost` at locks
$k \ge 1$ is a pure Nash equilibrium of the reduced game $G$. -/
theorem symLockZeroThreshold_isReducedGameNashEquilibrium {n M : ℕ} {β ν T : ℝ} {c : Fin M → ℝ}
    (hn : 2 ≤ n) (hM : 0 < M) (hT : 0 < T) (hν : 0 < ν) (hβ : 0 < β) (hc : ∀ k, 0 ≤ c k) :
    let p := symGameParams n M β ν c T
    IsReducedGameNashEquilibrium p
      (fun _ k ↦ if k.1 = 0 then symLockZeroThreshold n M β ν c T
        else thetaOptPost p ⟨0, Nat.lt_of_lt_of_le zero_lt_two hn⟩ k.1) := by
  intro p
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le zero_lt_two hn
  have hp := isValidGameParams_symGameParams hn_pos hM hT hν hβ hc
  have hne := isReducedGameNashEquilibrium_of_fixedPoint hp
    (θ₁ := fun _ ↦ symLockZeroThreshold n M β ν c T)
    (fun i ↦ symLockZeroThreshold_fixedPoint hn hM hT hν hβ hc i)
  have hprof : (fun (i : Fin p.numPlayers) (k : Fin p.numLocks) ↦
        if k.1 = 0 then symLockZeroThreshold n M β ν c T else thetaOptPost p i k.1) =
      (fun _ k ↦ if k.1 = 0 then symLockZeroThreshold n M β ν c T
        else thetaOptPost p ⟨0, hn_pos⟩ k.1) := by
    ext i k; split_ifs; · rfl
    · exact thetaOptPost_symGameParams_player_indep i ⟨0, hn_pos⟩ k.1
  change IsReducedGameNashEquilibrium p _ at hne; rwa [hprof] at hne

/-- The $MT$-strategy profile induced by `symLockZeroThreshold` and `thetaOptPost` is a pure Nash
equilibrium of the full infinite-dimensional stochastic game. -/
theorem symLockZeroThreshold_isFullGameNashEquilibrium {n M : ℕ} {β ν T : ℝ} {c : Fin M → ℝ}
    (hn : 2 ≤ n) (hM : 0 < M) (hT : 0 < T) (hν : 0 < ν) (hβ : 0 < β) (hc : ∀ k, 0 ≤ c k) :
    let p := symGameParams n M β ν c T
    let θ : Fin p.numPlayers → Fin p.numLocks → ℝ :=
      fun _ k ↦ if k.1 = 0 then symLockZeroThreshold n M β ν c T
        else thetaOptPost p ⟨0, Nat.lt_of_lt_of_le zero_lt_two hn⟩ k.1
    IsFullGameNashEquilibrium p (fun m ↦ mtStrategy p m (θ m)) := by
  intro p θ
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le zero_lt_two hn
  have hp := isValidGameParams_symGameParams hn_pos hM hT hν hβ hc
  have hθ_mem : ∀ m, θ m ∈ reducedStrategySet p m := fun _ k ↦ by
    dsimp only [θ]; split_ifs
    · exact symLockZeroThreshold_mem_Icc hn_pos hM hT.le
    · exact thetaOptPost_mem_Icc hp ⟨0, hn_pos⟩ k.1
  exact (isFullGameNashEquilibrium_mtStrategy_iff_reduced hp hθ_mem).mpr
    (symLockZeroThreshold_isReducedGameNashEquilibrium hn hM hT hν hβ hc)

/-- **Large-Horizon Convergence of the Symmetric Equilibrium Threshold**:
for `2 ≤ n`, `0 < M`, `0 < ν`, `0 < β`, and nonnegative `c`, as $T \to \infty$,
`symLockZeroThreshold n M β ν c T` converges to `asymptoticSymLockZeroThreshold n M β ν c`. -/
theorem tendsto_symLockZeroThreshold {n M : ℕ} {β ν : ℝ} {c : Fin M → ℝ}
    (hn : 2 ≤ n) (hM : 0 < M) (hν : 0 < ν) (hβ : 0 < β) (hc : ∀ k, 0 ≤ c k) :
    Tendsto (fun T : ℝ ↦ symLockZeroThreshold n M β ν c T)
      atTop (𝓝 (asymptoticSymLockZeroThreshold n M β ν c)) := by
  have hn_pos : 0 < n := by omega
  set i0 : Fin n := ⟨0, hn_pos⟩
  set C₀ : ℝ := c ⟨0, hM⟩ + asymptoticUpsilon M ν c 1
  have hn1_pos : (0 : ℝ) < (n - 1 : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn1_β_pos : (0 : ℝ) < (n - 1 : ℝ) * β := mul_pos hn1_pos hβ
  rw [asymptoticSymLockZeroThreshold_def, dite_eq_left hM]
  split_ifs with hC_le
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hT_pos : 0 < T := lt_of_lt_of_le one_pos hT
    rw [symLockZeroThreshold_def, dite_eq_left ⟨hn_pos, hM⟩]; symm
    have hle0 : (c ⟨0, hM⟩ + barUpsilon (symGameParams n M β ν c T) i0 1 0) *
        Real.exp (-((n - 1 : ℝ) * β * 0)) ≤ ν := by
      have hup : barUpsilon (symGameParams n M β ν c T) i0 1 0 ≤ asymptoticUpsilon M ν c 1 :=
        barUpsilonAux_le_asymptotic_gen (p := symGameParams n M β ν c T) i0 hβ (M - 1) 0
          ⟨le_rfl, hT_pos.le⟩
      simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]; linarith
    exact le_antisymm (optimalStageThreshold_le_of_le ⟨le_rfl, hT_pos.le⟩ hle0)
      (optimalStageThreshold_mem_Icc hT_pos.le).1
  · push Not at hC_le
    set θ_inf : ℝ := -(1 / ((n - 1 : ℝ) * β)) * Real.log (ν / C₀)
    have hC₀_pos : 0 < C₀ := hν.trans hC_le
    have hθ_inf_pos : 0 < θ_inf := by
      have hlog_neg : Real.log (ν / C₀) < 0 :=
        Real.log_neg (div_pos hν hC₀_pos) ((div_lt_one hC₀_pos).mpr hC_le)
      have hinv : 0 < 1 / ((n - 1 : ℝ) * β) := one_div_pos.mpr hn1_β_pos
      dsimp only [θ_inf]; nlinarith
    have hexp_θ : C₀ * Real.exp (-((n - 1 : ℝ) * β * θ_inf)) = ν := by
      have harg : -((n - 1 : ℝ) * β * θ_inf) = Real.log (ν / C₀) := by
        dsimp only [θ_inf]
        calc -((n - 1 : ℝ) * β * (-(1 / ((n - 1 : ℝ) * β)) * Real.log (ν / C₀)))
            = (((n - 1 : ℝ) * β) / ((n - 1 : ℝ) * β)) * Real.log (ν / C₀) := by ring
          _ = Real.log (ν / C₀) := by rw [div_self hn1_β_pos.ne', one_mul]
      rw [harg, Real.exp_log (div_pos hν hC₀_pos), mul_div_cancel₀ _ hC₀_pos.ne']
    rw [Metric.tendsto_atTop]; intro ε hε
    set δ := min (ε / 2) (θ_inf / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hθ_inf_pos)
    have hδ_le_eps : δ ≤ ε / 2 := min_le_left _ _
    have hδ_lt_θ : δ < θ_inf := (min_le_right _ _).trans_lt (half_lt_self hθ_inf_pos)
    set t_lo := θ_inf - δ; set t_hi := θ_inf + δ
    have ht_lo_pos : 0 < t_lo := sub_pos.mpr hδ_lt_θ
    have hexp_hi_lt : C₀ * Real.exp (-((n - 1 : ℝ) * β * t_hi)) < ν :=
      hexp_θ ▸ mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by dsimp only [t_hi]; nlinarith))
        hC₀_pos
    have hexp_lo_gt : ν < C₀ * Real.exp (-((n - 1 : ℝ) * β * t_lo)) :=
      hexp_θ ▸ mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by dsimp only [t_lo]; nlinarith))
        hC₀_pos
    have hconv_prod : Tendsto (fun T : ℝ ↦
        (c ⟨0, hM⟩ + barUpsilon (symGameParams n M β ν c T) i0 1 t_lo) *
          Real.exp (-((n - 1 : ℝ) * β * t_lo)))
        atTop (𝓝 (C₀ * Real.exp (-((n - 1 : ℝ) * β * t_lo)))) :=
      (tendsto_const_nhds.add
        (tendsto_barUpsilon_symGameParams hn_pos hM hν hβ hc i0 1 ht_lo_pos.le)).mul_const _
    obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (hconv_prod.eventually (Ioi_mem_nhds hexp_lo_gt))
    refine ⟨max T₀ (t_hi + 1), fun T hT ↦ ?_⟩
    have hT_ge_T₀ : T₀ ≤ T := (le_max_left _ _).trans hT
    have ht_hi_lt_T : t_hi < T := by linarith [(le_max_right T₀ (t_hi + 1)).trans hT]
    have hT_pos : 0 < T := by linarith
    let pT := symGameParams n M β ν c T
    let i0p : Fin pT.numPlayers := i0
    have hp : IsValidGameParams pT := isValidGameParams_symGameParams hn_pos hM hT_pos hν hβ hc
    let gT : ℝ → ℝ := fun t ↦ (c ⟨0, hM⟩ + barUpsilon pT i0p 1 t) *
      Real.exp (-((n - 1 : ℝ) * β * t))
    have hθT_eq : symLockZeroThreshold n M β ν c T = optimalStageThreshold gT ν T := by
      rw [symLockZeroThreshold_def, dite_eq_left ⟨hn_pos, hM⟩]; rfl
    have hle_hi : optimalStageThreshold gT ν T ≤ t_hi := by
      refine optimalStageThreshold_le_of_le ⟨by linarith, ht_hi_lt_T.le⟩ ?_
      have hup : barUpsilon pT i0p 1 t_hi ≤ asymptoticUpsilon M ν c 1 :=
        barUpsilonAux_le_asymptotic_gen (p := pT) i0p hβ (M - 1) t_hi ⟨by linarith, ht_hi_lt_T.le⟩
      exact (mul_le_mul_of_nonneg_right (by dsimp only [C₀]; linarith)
        (Real.exp_pos _).le).trans hexp_hi_lt.le
    have hge_lo : t_lo ≤ optimalStageThreshold gT ν T := by
      have hanti_b := antitoneOn_barUpsilon hp i0p 1
      have hnn_b : ∀ s ∈ Set.Icc 0 T, 0 ≤ barUpsilon pT i0p 1 s := fun s hs ↦ by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hM) with h1 | hgt1
        · rw [barUpsilon_def]; change 0 ≤ barUpsilonAux pT i0p (M - 1) s
          rw [← h1, Nat.sub_self, barUpsilonAux_zero]
        · exact (Thm_Upsilon_two_part1 hp i0p hgt1).2.2 s hs
      have hgt_lo : ν < gT t_lo := hT₀ T hT_ge_T₀
      refine optimalStageThreshold_ge_of_forall_gt (by linarith : t_lo ≤ T) fun s hs ↦ ?_
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, by linarith [hs.2]⟩
      have htloT : t_lo ∈ Set.Icc 0 pT.horizon := ⟨ht_lo_pos.le, by change t_lo ≤ T; linarith⟩
      exact hgt_lo.trans_le (mul_le_mul
        (add_le_add le_rfl (hanti_b hsT htloT hs.2))
        (Real.exp_le_exp.mpr (by nlinarith [hs.2]))
        (Real.exp_pos _).le (add_nonneg (hc ⟨0, hM⟩) (hnn_b s hsT)))
    rw [hθT_eq, Real.dist_eq, abs_lt]; constructor <;> linarith

/-! ### Part 2: Asymmetric Monotone Rewards and Exact $M = 1$ Solution (`ReducedGame.tex:381-433`)
-/

/-- Auxiliary backward recursion for monotone-reward stage-0 thresholds indexed by
`k = n - 1 - m` (starting at `k = 0`, corresponding to bottom player `m = n - 1`, up to
`k = n - 2`, corresponding to player `m = 1`). -/
noncomputable def monotoneThresholdRec {n : ℕ} (β ν : ℝ) (C : Fin n → ℝ) : ℕ → ℝ
  | k =>
    if hlt : k + 1 < n then
      let m := n - 1 - k
      (-Real.log (ν / C ⟨m, by omega⟩) -
        β * ∑ j ∈ (Finset.range k).attach, monotoneThresholdRec β ν C j.1) / ((m : ℝ) * β)
    else 0
termination_by k => k
decreasing_by exact Finset.mem_range.mp j.2

/-- Unfolding lemma for `monotoneThresholdRec`. -/
theorem monotoneThresholdRec_eq {n : ℕ} (β ν : ℝ) (C : Fin n → ℝ) (k : ℕ) :
    monotoneThresholdRec β ν C k =
      if hlt : k + 1 < n then
        let m := n - 1 - k
        (-Real.log (ν / C ⟨m, by omega⟩) -
          β * ∑ j ∈ Finset.range k, monotoneThresholdRec β ν C j) / ((m : ℝ) * β)
      else 0 := by
  rw [monotoneThresholdRec]
  split_ifs with hlt
  · dsimp only; rw [Finset.sum_attach (Finset.range k) (fun j ↦ monotoneThresholdRec β ν C j)]
  · rfl

/-- Closed-form monotone-reward equilibrium threshold $\theta_1^{m*}$ for player `m` with
`1 ≤ m < n` (in 0-indexed `Fin n`, where player `0` has the largest reward and player `n - 1`
has the smallest reward). -/
noncomputable def monotoneLockZeroThreshold {n : ℕ} (β ν : ℝ) (C : Fin n → ℝ) (m : Fin n) : ℝ :=
  monotoneThresholdRec β ν C (n - 1 - m.1)

/-- Definitional unfolding of `monotoneLockZeroThreshold`. -/
theorem monotoneLockZeroThreshold_def {n : ℕ} (β ν : ℝ) (C : Fin n → ℝ) (m : Fin n) :
    monotoneLockZeroThreshold β ν C m = monotoneThresholdRec β ν C (n - 1 - m.1) := rfl

private lemma sum_range_monotoneThresholdRec_eq_sum_Ioi {n : ℕ} (β ν : ℝ) (C : Fin n → ℝ)
    (m : Fin n) :
    ∑ j ∈ Finset.range (n - 1 - m.1), monotoneThresholdRec β ν C j =
      ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ m < r), monotoneLockZeroThreshold β ν C r := by
  have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) m.2
  refine Finset.sum_nbij (fun j ↦ (⟨n - 1 - j, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
  · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have hval : n - 1 - j₁ = n - 1 - j₂ := congrArg Fin.val heq; omega
  · intro r hr; rw [Finset.mem_coe, Finset.mem_filter] at hr
    have hmr : m.1 < r.1 := hr.2; have hr_lt : r.1 < n := r.2
    refine ⟨n - 1 - r.1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
    apply Fin.ext; dsimp only; omega
  · intro j hj; rw [Finset.mem_range] at hj; rw [monotoneLockZeroThreshold_def]
    congr 1; dsimp only; omega

/-- **Explicit Backward-Recursion Identity**:
for every player `m : Fin n` with `1 ≤ m.1`,
$$\theta_1^{m*} = \frac{-\log(\nu / C_m) - \beta \sum_{r > m} \theta_1^{r*}}{m \cdot \beta}.$$ -/
theorem monotoneLockZeroThreshold_eq {n : ℕ} (β ν : ℝ) (C : Fin n → ℝ) {m : Fin n}
    (hm : 1 ≤ m.1) :
    monotoneLockZeroThreshold β ν C m =
      (-Real.log (ν / C m) -
        β * ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ m < r),
          monotoneLockZeroThreshold β ν C r) / ((m.1 : ℝ) * β) := by
  have hm_lt : m.1 < n := m.2
  rw [monotoneLockZeroThreshold_def, monotoneThresholdRec_eq]
  have hlt : (n - 1 - m.1) + 1 < n := by omega
  rw [dite_eq_left hlt]; dsimp only
  have hm_eq : n - 1 - (n - 1 - m.1) = m.1 := by omega
  have hfin : (⟨n - 1 - (n - 1 - m.1), by omega⟩ : Fin n) = m := Fin.ext hm_eq
  rw [hfin, hm_eq, sum_range_monotoneThresholdRec_eq_sum_Ioi]

/-- **Cumulative Linear Equation**:
for every `1 ≤ m.1 < n` and `0 < β`,
$$m \beta \theta_1^{m*} + \beta \sum_{r > m} \theta_1^{r*} = -\log(\nu / C_m).$$ -/
theorem monotoneLockZeroThreshold_linear_eq {n : ℕ} {β ν : ℝ} {C : Fin n → ℝ}
    (hβ : 0 < β) {m : Fin n} (hm : 1 ≤ m.1) :
    (m.1 : ℝ) * β * monotoneLockZeroThreshold β ν C m +
      β * ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ m < r),
        monotoneLockZeroThreshold β ν C r = -Real.log (ν / C m) := by
  have hm_pos : (0 : ℝ) < (m.1 : ℝ) * β := mul_pos (Nat.cast_pos.mpr (by omega)) hβ
  rw [monotoneLockZeroThreshold_eq β ν C hm, mul_div_cancel₀ _ hm_pos.ne']; ring

/-- **Adjacent Step Difference Identity**:
for every $1 \le m$ with $m + 1 < n$ and positive rewards $C_m, C_{m+1} > 0$,
$$m \beta (\theta_1^{m*} - \theta_1^{(m+1)*}) = \log(C_m / C_{m+1}).$$ -/
theorem monotoneLockZeroThreshold_step {n : ℕ} {β ν : ℝ} {C : Fin n → ℝ}
    (hβ : 0 < β) (hν : 0 < ν) {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m + 1 < n)
    (hCm : 0 < C ⟨m, by omega⟩) (hCm1 : 0 < C ⟨m + 1, hm2⟩) :
    (m : ℝ) * β *
      (monotoneLockZeroThreshold β ν C ⟨m, by omega⟩ -
        monotoneLockZeroThreshold β ν C ⟨m + 1, hm2⟩) =
      Real.log (C ⟨m, by omega⟩ / C ⟨m + 1, hm2⟩) := by
  set fm : Fin n := ⟨m, by omega⟩; set fm1 : Fin n := ⟨m + 1, hm2⟩
  have h1 := monotoneLockZeroThreshold_linear_eq (C := C) (ν := ν) hβ (m := fm) hm1
  have h2 := monotoneLockZeroThreshold_linear_eq (C := C) (ν := ν) hβ (m := fm1)
    (show 1 ≤ fm1.1 from by dsimp only [fm1]; omega)
  have hfilter : Finset.univ.filter (fun r : Fin n ↦ fm < r) =
      insert fm1 (Finset.univ.filter (fun r : Fin n ↦ fm1 < r)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff, fm, fm1]
    omega
  have hnotmem : fm1 ∉ Finset.univ.filter (fun r : Fin n ↦ fm1 < r) := by
    rw [Finset.mem_filter]; exact fun h ↦ lt_irrefl fm1 h.2
  rw [hfilter, Finset.sum_insert hnotmem] at h1
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  dsimp only [fm, fm1] at h1 h2; rw [hcast] at h2
  have hlog_diff : -Real.log (ν / C fm) - (-Real.log (ν / C fm1)) =
      Real.log (C fm / C fm1) := by
    rw [Real.log_div hν.ne' hCm.ne', Real.log_div hν.ne' hCm1.ne',
      Real.log_div hCm.ne' hCm1.ne']; ring
  linarith

/-- **Positivity and Monotonicity of Monotone-Reward Thresholds**:
when $C_0 \ge C_1 \ge \dots \ge C_{n-1} > \nu > 0$ and $\beta > 0$ with $n \ge 2$, we have
$0 < \theta_1^{(n-1)*} \le \dots \le \theta_1^{1*}$. -/
theorem monotoneLockZeroThreshold_antitone {n : ℕ} {β ν : ℝ} {C : Fin n → ℝ}
    (hn : 2 ≤ n) (hβ : 0 < β) (hν : 0 < ν)
    (hanti : Antitone C) (hbot : ν < C ⟨n - 1, by omega⟩) :
    0 < monotoneLockZeroThreshold β ν C ⟨n - 1, by omega⟩ ∧
      ∀ m₁ m₂ : Fin n, 1 ≤ m₁.1 → m₁ ≤ m₂ →
        monotoneLockZeroThreshold β ν C m₂ ≤ monotoneLockZeroThreshold β ν C m₁ := by
  have hpos_C : ∀ r : Fin n, 0 < C r := fun r ↦
    hν.trans (hbot.trans_le (hanti (show r ≤ ⟨n - 1, by omega⟩ from by
      change r.1 ≤ n - 1; have := r.2; omega)))
  have hbot_pos : 0 < monotoneLockZeroThreshold β ν C ⟨n - 1, by omega⟩ := by
    have hlin := monotoneLockZeroThreshold_linear_eq (C := C) (ν := ν) hβ
      (m := ⟨n - 1, by omega⟩) (show 1 ≤ n - 1 by omega)
    have hempty : Finset.univ.filter (fun r : Fin n ↦ (⟨n - 1, by omega⟩ : Fin n) < r) = ∅ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
        Finset.notMem_empty, iff_false]; have := r.2; omega
    rw [hempty, Finset.sum_empty, mul_zero, add_zero] at hlin
    have hlog_neg : Real.log (ν / C ⟨n - 1, by omega⟩) < 0 :=
      Real.log_neg (div_pos hν (hpos_C _)) ((div_lt_one (hpos_C _)).mpr hbot)
    have hfac_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) * β := mul_pos (Nat.cast_pos.mpr (by omega)) hβ
    dsimp only at hlin; nlinarith
  refine ⟨hbot_pos, ?_⟩
  have hstep_le : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m + 1 < n),
      monotoneLockZeroThreshold β ν C ⟨m + 1, hm2⟩ ≤
        monotoneLockZeroThreshold β ν C ⟨m, by omega⟩ := fun m hm1 hm2 ↦ by
    have hstep := monotoneLockZeroThreshold_step hβ hν hm1 hm2 (hpos_C _) (hpos_C _)
    have hlog_nn : 0 ≤ Real.log (C ⟨m, by omega⟩ / C ⟨m + 1, hm2⟩) :=
      Real.log_nonneg ((one_le_div (hpos_C _)).mpr (hanti (by change m ≤ m + 1; omega)))
    have hfac_pos : (0 : ℝ) < (m : ℝ) * β := mul_pos (Nat.cast_pos.mpr (by omega)) hβ
    nlinarith
  intro m₁ m₂ hm₁ hle
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show m₁.1 ≤ m₂.1 from hle)
  have hind : ∀ (d : ℕ) (hbound : m₁.1 + d < n),
      monotoneLockZeroThreshold β ν C ⟨m₁.1 + d, hbound⟩ ≤
        monotoneLockZeroThreshold β ν C m₁ := fun d ↦ by
    induction d with
    | zero => intro hbound; rw [show (⟨m₁.1 + 0, hbound⟩ : Fin n) = m₁ from Fin.ext (by simp)]
    | succ d ih => intro hbound; exact (hstep_le (m₁.1 + d) (by omega) hbound).trans (ih (by omega))
  rw [show m₂ = ⟨m₁.1 + d, hd ▸ m₂.2⟩ from Fin.ext hd]; exact hind d (hd ▸ m₂.2)

/-- Top-player equilibrium threshold $\theta_1^{0*}$ for the monotone single-lock game: equals $T$
when $C_0 > C_1$ and $\theta_1^{1*}$ when $C_0 = C_1$. -/
noncomputable def monotoneLockZeroThresholdTop {n : ℕ} (hn : 2 ≤ n) (β ν T : ℝ)
    (C : Fin n → ℝ) : ℝ :=
  if C ⟨1, by omega⟩ < C ⟨0, by omega⟩ then T
  else monotoneLockZeroThreshold β ν C ⟨1, by omega⟩

/-- Complete lock-1 equilibrium threshold profile $\theta_1^*$ for the monotone single-lock game
combining `monotoneLockZeroThresholdTop` at player `0` and `monotoneLockZeroThreshold` at players
`1 ≤ m < n`. -/
noncomputable def monotoneLockZeroProfile {n : ℕ} (hn : 2 ≤ n) (β ν T : ℝ)
    (C : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i.1 = 0 then monotoneLockZeroThresholdTop hn β ν T C
  else monotoneLockZeroThreshold β ν C i

/-- Definitional unfolding of `monotoneLockZeroProfile`. -/
theorem monotoneLockZeroProfile_def {n : ℕ} (hn : 2 ≤ n) (β ν T : ℝ)
    (C : Fin n → ℝ) (i : Fin n) :
    monotoneLockZeroProfile hn β ν T C i =
      if i.1 = 0 then monotoneLockZeroThresholdTop hn β ν T C
      else monotoneLockZeroThreshold β ν C i := rfl

/-- **Exact Single-Lock Fixed-Point Solution**:
for any valid single-lock ($M = 1$), $n \ge 2$ game with uniform rate $\beta > 0$, monotone
rewards $c_1^0 \ge c_1^1 \ge \dots \ge c_1^{n-1} > \nu > 0$, and horizon
$T \ge \theta_1^{1*}$, `monotoneLockZeroProfile` satisfies the coupled stage-0 fixed-point
equation for every player `i`. -/
theorem monotoneLockZeroProfile_fixedPoint {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (hn : 2 ≤ p.numPlayers) (hM : p.numLocks = 1)
    {β : ℝ} (hβ_eq : ∀ i, p.maxRate i = β)
    (hanti : Antitone (fun i ↦ p.reward i ⟨0, hp.numLocks_pos⟩))
    (hbot : p.tradeoff < p.reward ⟨p.numPlayers - 1, by omega⟩ ⟨0, hp.numLocks_pos⟩)
    (hT_ge : monotoneLockZeroThreshold β p.tradeoff
      (fun i ↦ p.reward i ⟨0, hp.numLocks_pos⟩) ⟨1, by omega⟩ ≤ p.horizon) :
    let C : Fin p.numPlayers → ℝ := fun i ↦ p.reward i ⟨0, hp.numLocks_pos⟩
    let θ₁ := monotoneLockZeroProfile hn β p.tradeoff p.horizon C
    ∀ i : Fin p.numPlayers,
      θ₁ i = optimalStageThreshold
        (fun t ↦ (p.reward i ⟨0, hp.numLocks_pos⟩ + upsilonOptimal p i t) *
          Real.exp (-∑ m ∈ Finset.univ.erase i, p.maxRate m * min t (θ₁ m)))
        p.tradeoff p.horizon := by
  intro C θ₁ i
  have hβ_pos : 0 < β := hβ_eq ⟨0, by omega⟩ ▸ hp.maxRate_pos ⟨0, by omega⟩
  have hν_pos : 0 < p.tradeoff := hp.tradeoff_pos
  have hmono := monotoneLockZeroThreshold_antitone hn hβ_pos hν_pos hanti hbot
  have hpos_C : ∀ r : Fin p.numPlayers, 0 < C r := fun r ↦
    hν_pos.trans (hbot.trans_le (hanti (show r ≤ ⟨p.numPlayers - 1, by omega⟩ from by
      change r.1 ≤ p.numPlayers - 1; have := r.2; omega)))
  have hθ_pos : ∀ r : Fin p.numPlayers, 1 ≤ r.1 → 0 < monotoneLockZeroThreshold β p.tradeoff C r :=
    fun r hr ↦ hmono.1.trans_le (hmono.2 r ⟨p.numPlayers - 1, by omega⟩ hr (by
      change r.1 ≤ p.numPlayers - 1; have := r.2; omega))
  have hθ_le_top : ∀ r : Fin p.numPlayers, 1 ≤ r.1 →
      monotoneLockZeroThreshold β p.tradeoff C r ≤
        monotoneLockZeroThreshold β p.tradeoff C ⟨1, by omega⟩ := fun r hr ↦
    hmono.2 ⟨1, by omega⟩ r le_rfl (by change 1 ≤ r.1; omega)
  have htop_ge_1 : monotoneLockZeroThreshold β p.tradeoff C ⟨1, by omega⟩ ≤
      monotoneLockZeroThresholdTop hn β p.tradeoff p.horizon C := by
    dsimp only [monotoneLockZeroThresholdTop]; split_ifs
    · exact hT_ge
    · exact le_rfl
  have hθ₁_anti : Antitone θ₁ := fun a b hab ↦ by
    dsimp only [θ₁]; rw [monotoneLockZeroProfile_def, monotoneLockZeroProfile_def]
    by_cases ha0 : a.1 = 0
    · rw [ite_eq_left ha0]
      by_cases hb0 : b.1 = 0
      · rw [ite_eq_left hb0]
      · rw [ite_eq_right hb0]; exact (hθ_le_top b (by omega)).trans htop_ge_1
    · have hb0 : b.1 ≠ 0 := by have : a.1 ≤ b.1 := hab; omega
      rw [ite_eq_right ha0, ite_eq_right hb0]; exact hmono.2 a b (by omega) hab
  have hu_zero : ∀ t ∈ Set.Icc 0 p.horizon, upsilonOptimal p i t = 0 := fun t ht ↦ by
    rw [Thm_Upsilon_two_part2 hp i ht, barUpsilon_def, hM, Nat.sub_self, barUpsilonAux_zero]
  let h : ℝ → ℝ := fun t ↦ (p.reward i ⟨0, hp.numLocks_pos⟩ + upsilonOptimal p i t) *
    Real.exp (-∑ m ∈ Finset.univ.erase i, p.maxRate m * min t (θ₁ m))
  have hh_eq : ∀ t ∈ Set.Icc 0 p.horizon,
      h t = C i * Real.exp (-(β * ∑ m ∈ Finset.univ.erase i, min t (θ₁ m))) := fun t ht ↦ by
    dsimp only [h, C]; rw [hu_zero t ht, add_zero]; congr 2
    rw [neg_inj, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by rw [hβ_eq m]
  change θ₁ i = optimalStageThreshold h p.tradeoff p.horizon
  by_cases hi0 : i.1 = 0
  · have hi_eq0 : i = ⟨0, by omega⟩ := Fin.ext hi0
    have hθ₁_0 : θ₁ i = monotoneLockZeroThresholdTop hn β p.tradeoff p.horizon C := by
      dsimp only [θ₁]; rw [monotoneLockZeroProfile_def, ite_eq_left hi0]
    have hsum_all : β * ∑ m ∈ Finset.univ.erase i, θ₁ m =
        -Real.log (p.tradeoff / C ⟨1, by omega⟩) := by
      have h1 := monotoneLockZeroThreshold_linear_eq (C := C) (ν := p.tradeoff) hβ_pos
        (m := ⟨1, by omega⟩) (show 1 ≤ (⟨1, by omega⟩ : Fin p.numPlayers).1 from le_rfl)
      have hsplit : Finset.univ.erase i =
          insert ⟨1, by omega⟩ (Finset.univ.filter (fun r : Fin p.numPlayers ↦
            (⟨1, by omega⟩ : Fin p.numPlayers) < r)) := by
        ext r; simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_insert,
          Finset.mem_filter, Fin.ext_iff, Fin.lt_def, hi_eq0]; have := r.2; omega
      have hnotmem : (⟨1, by omega⟩ : Fin p.numPlayers) ∉
          Finset.univ.filter (fun r : Fin p.numPlayers ↦
            (⟨1, by omega⟩ : Fin p.numPlayers) < r) := by
        rw [Finset.mem_filter]; exact fun h' ↦ lt_irrefl _ h'.2
      rw [hsplit, Finset.sum_insert hnotmem]
      have hcongr_tail : ∑ r ∈ Finset.univ.filter (fun r : Fin p.numPlayers ↦
            (⟨1, by omega⟩ : Fin p.numPlayers) < r), θ₁ r =
          ∑ r ∈ Finset.univ.filter (fun r : Fin p.numPlayers ↦
            (⟨1, by omega⟩ : Fin p.numPlayers) < r), monotoneLockZeroThreshold β p.tradeoff C r :=
        Finset.sum_congr rfl fun r hr ↦ by
          rw [Finset.mem_filter] at hr
          have hr_ne : r.1 ≠ 0 := by have : 1 < r.1 := hr.2; omega
          dsimp only [θ₁]; rw [monotoneLockZeroProfile_def, ite_eq_right hr_ne]
      have hθ1_eq : θ₁ ⟨1, by omega⟩ =
          monotoneLockZeroThreshold β p.tradeoff C ⟨1, by omega⟩ := by
        dsimp only [θ₁]; rw [monotoneLockZeroProfile_def, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
      rw [hθ1_eq, hcongr_tail, mul_add]; simpa using h1
    dsimp only [monotoneLockZeroThresholdTop] at hθ₁_0
    split_ifs at hθ₁_0 with hstrict_top
    · rw [hθ₁_0]; symm
      refine optimalStageThreshold_eq_horizon_of_gt hp.horizon_nonneg fun t ht ↦ ?_
      rw [hh_eq t ht]
      have hexp_ge : Real.exp (-(β * ∑ m ∈ Finset.univ.erase i, θ₁ m)) ≤
          Real.exp (-(β * ∑ m ∈ Finset.univ.erase i, min t (θ₁ m))) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun _ _ ↦ min_le_right _ _) hβ_pos.le))
      have hval : C i * Real.exp (-(β * ∑ m ∈ Finset.univ.erase i, θ₁ m)) =
          C ⟨0, by omega⟩ * (p.tradeoff / C ⟨1, by omega⟩) := by
        rw [hsum_all, neg_neg, Real.exp_log (div_pos hν_pos (hpos_C _)), hi_eq0]
      have hgt_ν : p.tradeoff < C ⟨0, by omega⟩ * (p.tradeoff / C ⟨1, by omega⟩) := by
        rw [mul_div_assoc', lt_div_iff₀ (hpos_C _)]; nlinarith
      exact hgt_ν.trans_le (hval ▸ mul_le_mul_of_nonneg_left hexp_ge (hpos_C i).le)
    · have hC0_eq : C ⟨0, by omega⟩ = C ⟨1, by omega⟩ :=
        le_antisymm (not_lt.mp hstrict_top) (hanti (by change 0 ≤ 1; omega))
      set θ₁_1 := monotoneLockZeroThreshold β p.tradeoff C ⟨1, by omega⟩
      have hθ₁_1_mem : θ₁_1 ∈ Set.Icc 0 p.horizon := ⟨(hθ_pos ⟨1, by omega⟩ le_rfl).le, hT_ge⟩
      rw [hθ₁_0]; symm
      refine optimalStageThreshold_eq_of_eq_of_strictAnti hθ₁_1_mem ?_ ?_
      · intro x hx y hy hxy
        rw [hh_eq x ⟨hx.1, hx.2.trans hT_ge⟩, hh_eq y ⟨hy.1, hy.2.trans hT_ge⟩]
        refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg
          (mul_lt_mul_of_pos_left ?_ hβ_pos))) (hpos_C i)
        refine Finset.sum_lt_sum (fun _ _ ↦ min_le_min_right _ hxy.le) ?_
        have h1_ne : (⟨1, by omega⟩ : Fin p.numPlayers) ≠ i := fun heq ↦ by
          have := congrArg Fin.val heq; dsimp only at this; omega
        refine ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨h1_ne, Finset.mem_univ _⟩, ?_⟩
        have hθ1_eq : θ₁ ⟨1, by omega⟩ = θ₁_1 := by
          dsimp only [θ₁, θ₁_1]
          rw [monotoneLockZeroProfile_def, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
        rw [hθ1_eq, min_eq_left hx.2, min_eq_left hy.2]; exact hxy
      · rw [hh_eq θ₁_1 hθ₁_1_mem]
        have hmin_eq : ∑ m ∈ Finset.univ.erase i, min θ₁_1 (θ₁ m) =
            ∑ m ∈ Finset.univ.erase i, θ₁ m :=
          Finset.sum_congr rfl fun m hm ↦ by
            have hm0 : m.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hm).1 (Fin.ext (by rw [hi0, h0]))
            refine min_eq_right ?_
            dsimp only [θ₁, θ₁_1]; rw [monotoneLockZeroProfile_def, ite_eq_right hm0]
            exact hθ_le_top m (by omega)
        rw [hmin_eq, hsum_all, neg_neg, Real.exp_log (div_pos hν_pos (hpos_C _)), hi_eq0, hC0_eq,
          mul_div_cancel₀ _ (hpos_C _).ne']
  · have hi1 : 1 ≤ i.1 := by omega
    have hθ₁_i : θ₁ i = monotoneLockZeroThreshold β p.tradeoff C i := by
      dsimp only [θ₁]; rw [monotoneLockZeroProfile_def, ite_eq_right hi0]
    have hθ₁_i_mem : θ₁ i ∈ Set.Icc 0 p.horizon :=
      ⟨hθ₁_i ▸ (hθ_pos i hi1).le, hθ₁_i ▸ (hθ_le_top i hi1).trans hT_ge⟩
    symm
    refine optimalStageThreshold_eq_of_eq_of_strictAnti hθ₁_i_mem ?_ ?_
    · intro x hx y hy hxy
      rw [hh_eq x ⟨hx.1, hx.2.trans hθ₁_i_mem.2⟩, hh_eq y ⟨hy.1, hy.2.trans hθ₁_i_mem.2⟩]
      refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg
        (mul_lt_mul_of_pos_left ?_ hβ_pos))) (hpos_C i)
      refine Finset.sum_lt_sum (fun _ _ ↦ min_le_min_right _ hxy.le) ?_
      refine ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨fun heq ↦ hi0 (by rw [← heq]),
        Finset.mem_univ _⟩, ?_⟩
      have hle0 : θ₁ i ≤ θ₁ ⟨0, by omega⟩ := hθ₁_anti (by change 0 ≤ i.1; omega)
      rw [min_eq_left (hx.2.trans hle0), min_eq_left (hy.2.trans hle0)]; exact hxy
    · rw [hh_eq (θ₁ i) hθ₁_i_mem]
      have hpart : Finset.univ.erase i =
          Finset.univ.filter (fun m : Fin p.numPlayers ↦ m < i) ∪
          Finset.univ.filter (fun m : Fin p.numPlayers ↦ i < m) := by
        ext m; simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_union,
          Finset.mem_filter]
        exact ⟨fun hne ↦ lt_or_gt_of_ne hne, fun h' ↦ h'.elim ne_of_lt ne_of_gt⟩
      have hdisj : Disjoint
          (Finset.univ.filter (fun m : Fin p.numPlayers ↦ m < i))
          (Finset.univ.filter (fun m : Fin p.numPlayers ↦ i < m)) :=
        Finset.disjoint_filter.mpr fun m _ h1 h2 ↦ absurd (h1.trans h2) (lt_irrefl m)
      have hsum_split : ∑ m ∈ Finset.univ.erase i, min (θ₁ i) (θ₁ m) =
          (i.1 : ℝ) * θ₁ i +
            ∑ m ∈ Finset.univ.filter (fun m : Fin p.numPlayers ↦ i < m),
              monotoneLockZeroThreshold β p.tradeoff C m := by
        rw [hpart, Finset.sum_union hdisj]; congr 1
        · have hcongr1 : ∑ m ∈ Finset.univ.filter (fun m : Fin p.numPlayers ↦ m < i),
              min (θ₁ i) (θ₁ m) =
              ∑ _m ∈ Finset.univ.filter (fun m : Fin p.numPlayers ↦ m < i), θ₁ i :=
            Finset.sum_congr rfl fun m hm ↦ by
              rw [Finset.mem_filter] at hm; exact min_eq_left (hθ₁_anti hm.2.le)
          have hcard : (Finset.univ.filter (fun m : Fin p.numPlayers ↦ m < i)).card = i.1 := by
            have hbi : Finset.univ.filter (fun m : Fin p.numPlayers ↦ m < i) =
                (Finset.range i.1).attach.image
                  (fun x ↦ ⟨x.1, (Finset.mem_range.mp x.2).trans i.2⟩) := by
              ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.lt_def, Fin.ext_iff]
              exact ⟨fun h' ↦ ⟨m.1, h', rfl⟩, fun ⟨_, hx, hEq⟩ ↦ hEq ▸ hx⟩
            rw [hbi, Finset.card_image_of_injective _ (fun _ _ hab ↦
              Subtype.ext (congrArg Fin.val hab)), Finset.card_attach, Finset.card_range]
          rw [hcongr1, Finset.sum_const, hcard, nsmul_eq_mul]
        · refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.mem_filter] at hm; rw [min_eq_right (hθ₁_anti hm.2.le)]
          have hm0 : m.1 ≠ 0 := by have : i.1 < m.1 := hm.2; omega
          dsimp only [θ₁]; rw [monotoneLockZeroProfile_def, ite_eq_right hm0]
      have hlin := monotoneLockZeroThreshold_linear_eq (C := C) (ν := p.tradeoff) hβ_pos hi1
      have harg : -(β * ∑ m ∈ Finset.univ.erase i, min (θ₁ i) (θ₁ m)) =
          Real.log (p.tradeoff / C i) := by rw [hsum_split, hθ₁_i]; linarith
      rw [harg, Real.exp_log (div_pos hν_pos (hpos_C i)), mul_div_cancel₀ _ (hpos_C i).ne']

/-- **Exact Single-Lock Reduced-Game Nash Equilibrium**:
for any valid single-lock game with uniform rate $\beta$, monotone rewards
$c_1^0 \ge \dots \ge c_1^{n-1} > \nu$, and horizon $T \ge \theta_1^{1*}$,
`monotoneLockZeroProfile` defines a pure Nash equilibrium of the reduced game $G$. -/
theorem monotoneLockZeroProfile_isReducedGameNashEquilibrium {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (hn : 2 ≤ p.numPlayers) (hM : p.numLocks = 1)
    {β : ℝ} (hβ_eq : ∀ i, p.maxRate i = β)
    (hanti : Antitone (fun i ↦ p.reward i ⟨0, hp.numLocks_pos⟩))
    (hbot : p.tradeoff < p.reward ⟨p.numPlayers - 1, by omega⟩ ⟨0, hp.numLocks_pos⟩)
    (hT_ge : monotoneLockZeroThreshold β p.tradeoff
      (fun i ↦ p.reward i ⟨0, hp.numLocks_pos⟩) ⟨1, by omega⟩ ≤ p.horizon) :
    let C : Fin p.numPlayers → ℝ := fun i ↦ p.reward i ⟨0, hp.numLocks_pos⟩
    let θ₁ := monotoneLockZeroProfile hn β p.tradeoff p.horizon C
    IsReducedGameNashEquilibrium p (fun i _ ↦ θ₁ i) := by
  intro C θ₁
  have hne := isReducedGameNashEquilibrium_of_fixedPoint hp
    (monotoneLockZeroProfile_fixedPoint hp hn hM hβ_eq hanti hbot hT_ge)
  have hprof : (fun (i : Fin p.numPlayers) (k : Fin p.numLocks) ↦
      if k.1 = 0 then θ₁ i else thetaOptPost p i k.1) = fun i _ ↦ θ₁ i := by
    ext i k; rw [ite_eq_left (show k.1 = 0 by have := k.2; omega)]
  rwa [hprof] at hne

/-- **Exact Single-Lock Full-Game Nash Equilibrium**:
under the hypotheses of `monotoneLockZeroProfile_isReducedGameNashEquilibrium`, the induced
$MT$-strategy profile is a pure Nash equilibrium of the full infinite-dimensional stochastic
game. -/
theorem monotoneLockZeroProfile_isFullGameNashEquilibrium {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (hn : 2 ≤ p.numPlayers) (hM : p.numLocks = 1)
    {β : ℝ} (hβ_eq : ∀ i, p.maxRate i = β)
    (hanti : Antitone (fun i ↦ p.reward i ⟨0, hp.numLocks_pos⟩))
    (hbot : p.tradeoff < p.reward ⟨p.numPlayers - 1, by omega⟩ ⟨0, hp.numLocks_pos⟩)
    (hT_ge : monotoneLockZeroThreshold β p.tradeoff
      (fun i ↦ p.reward i ⟨0, hp.numLocks_pos⟩) ⟨1, by omega⟩ ≤ p.horizon) :
    let C : Fin p.numPlayers → ℝ := fun i ↦ p.reward i ⟨0, hp.numLocks_pos⟩
    let θ₁ := monotoneLockZeroProfile hn β p.tradeoff p.horizon C
    IsFullGameNashEquilibrium p (fun m ↦ mtStrategy p m (fun _ ↦ θ₁ m)) := by
  intro C θ₁
  have hfp := monotoneLockZeroProfile_fixedPoint hp hn hM hβ_eq hanti hbot hT_ge
  have hθ_mem : ∀ m, (fun _ : Fin p.numLocks ↦ θ₁ m) ∈ reducedStrategySet p m := fun m _ ↦ by
    change θ₁ m ∈ Set.Icc 0 p.horizon
    have hfp_m : θ₁ m = optimalStageThreshold
        (fun t ↦ (p.reward m ⟨0, hp.numLocks_pos⟩ + upsilonOptimal p m t) *
          Real.exp (-∑ j ∈ Finset.univ.erase m, p.maxRate j * min t (θ₁ j)))
        p.tradeoff p.horizon := hfp m
    rw [hfp_m]; exact optimalStageThreshold_mem_Icc hp.horizon_nonneg
  exact (isFullGameNashEquilibrium_mtStrategy_iff_reduced hp hθ_mem).mpr
    (monotoneLockZeroProfile_isReducedGameNashEquilibrium hp hn hM hβ_eq hanti hbot hT_ge)

/-- **Multi-Lock Post-Lock-1 Exactness**:
whenever player $i$'s stage rewards satisfy $c_k^i > \nu$ for all $k \ge 1$, every optimal
post-lock-1 threshold equals the horizon: $\theta_k^{i*} = T$ for `1 ≤ k < p.numLocks`. -/
theorem thetaOptPost_eq_horizon_of_gt_tradeoff {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers)
    (hgt : ∀ k : Fin p.numLocks, 1 ≤ k.1 → p.tradeoff < p.reward i k)
    {k : ℕ} (hk1 : 1 ≤ k) (hkM : k < p.numLocks) :
    thetaOptPost p i k = p.horizon := by
  rw [thetaOptPost_def]
  refine optimalStageThreshold_eq_horizon_of_gt hp.horizon_nonneg fun s hs ↦ ?_
  rw [lockReward_of_lt p i hkM]
  have hnn : 0 ≤ barUpsilon p i (k + 1) s := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkM) with hEq | hlt
    · rw [barUpsilon_def, ← hEq, Nat.sub_self, barUpsilonAux_zero]
    · exact (Thm_Upsilon_two_part1 hp i hlt).2.2 s hs
  linarith [hgt ⟨k, hkM⟩ hk1]

/-- **Multi-Lock Large-Horizon Post-Lock-1 Continuation Limit**:
when $c_l^i \ge \nu$ for all $l \ge k$, as $T \to \infty$ we have
$$\bar{\Upsilon}_k^i(t) \to \Big(\sum_{l=k}^{M-1} c_l^i\Big) - (M - k)\nu$$
for every fixed $t \ge 0$. -/
theorem tendsto_barUpsilon_of_gt_tradeoff {n M : ℕ} {β : Fin n → ℝ} {ν : ℝ}
    {c : Fin n → Fin M → ℝ}
    (hn : 0 < n) (hM : 0 < M) (hν : 0 < ν) (hβ : ∀ j, 0 < β j) (hc : ∀ j k, 0 ≤ c j k)
    (i : Fin n) {k : ℕ} (hkM : k ≤ M)
    (hge : ∀ l : Fin M, k ≤ l.1 → ν ≤ c i l) {t : ℝ} (ht0 : 0 ≤ t) :
    Tendsto (fun T : ℝ ↦ barUpsilon ⟨n, M, T, ν, β, c⟩ i k t)
      atTop (𝓝 ((∑ l ∈ Finset.Ico k M, if hl : l < M then c i ⟨l, hl⟩ else 0) -
        ((M - k : ℕ) : ℝ) * ν)) := by
  let rew : ℕ → ℝ := fun l ↦ if hl : l < M then c i ⟨l, hl⟩ else 0
  have hlim_eq : asymptoticUpsilon M ν (c i) k =
      (∑ l ∈ Finset.Ico k M, rew l) - ((M - k : ℕ) : ℝ) * ν := by
    have haux : ∀ (rem : ℕ), rem ≤ M - k →
        asymptoticUpsilonAux ν (c i) rem = (∑ l ∈ Finset.Ico (M - rem) M, rew l) - (rem : ℝ) * ν :=
      fun rem ↦ by
        induction rem with
        | zero => intro _; simp
        | succ rem ih =>
          intro hrem
          have hm_lt : M - (rem + 1) < M := by omega
          have hm_ge : k ≤ M - (rem + 1) := by omega
          rw [asymptoticUpsilonAux_succ, dite_eq_left hm_lt, ih (Nat.le_of_succ_le hrem)]
          have hsum_split : ∑ l ∈ Finset.Ico (M - (rem + 1)) M, rew l =
              c i ⟨M - (rem + 1), hm_lt⟩ + ∑ l ∈ Finset.Ico (M - rem) M, rew l := by
            rw [Finset.sum_eq_sum_Ico_succ_bot hm_lt, show M - (rem + 1) + 1 = M - rem by omega]
            dsimp only [rew]; rw [dite_eq_left hm_lt]
          have hnn_sum : 0 ≤ (∑ l ∈ Finset.Ico (M - (rem + 1)) M, rew l) -
              ((rem + 1 : ℕ) : ℝ) * ν := by
            have hcard : (Finset.Ico (M - (rem + 1)) M).card = rem + 1 := by
              rw [Nat.card_Ico]; omega
            rw [show ((rem + 1 : ℕ) : ℝ) * ν = ∑ _l ∈ Finset.Ico (M - (rem + 1)) M, ν by
              rw [Finset.sum_const, hcard, nsmul_eq_mul], sub_nonneg]
            refine Finset.sum_le_sum fun l hl ↦ ?_
            rw [Finset.mem_Ico] at hl; dsimp only [rew]; rw [dite_eq_left hl.2]
            exact hge ⟨l, hl.2⟩ (hm_ge.trans hl.1)
          have hval : c i ⟨M - (rem + 1), hm_lt⟩ +
              ((∑ l ∈ Finset.Ico (M - rem) M, rew l) - (rem : ℝ) * ν) - ν =
              (∑ l ∈ Finset.Ico (M - (rem + 1)) M, rew l) - ((rem + 1 : ℕ) : ℝ) * ν := by
            rw [hsum_split]; push_cast; ring
          rw [hval, max_eq_right hnn_sum]
    have hfull := haux (M - k) le_rfl; rwa [Nat.sub_sub_self hkM] at hfull
  change Tendsto _ atTop (𝓝 ((∑ l ∈ Finset.Ico k M, rew l) - ((M - k : ℕ) : ℝ) * ν))
  rw [← hlim_eq]; exact tendsto_barUpsilonAux_gen hn hM hν hβ hc i (M - k) (Nat.sub_le M k) t ht0

/-! ### Part 3: Concrete Intended-Domain Non-Vacuity Witness -/

/-- Concrete two-player, two-lock asymmetric acquisition game ($n = 2$, $M = 2$, $T = 5$,
$\nu = 1$, $\beta^0 = 1$, $\beta^1 = 2$, $c^0 = (3, 2)$, $c^1 = (2, 2)$) witnessing joint
satisfiability of all validity and strict non-degeneracy hypotheses on the intended asymmetric
multi-lock domain. -/
def concreteTwoLockAsymmetricGame : AcquisitionGameParams where
  numPlayers := 2
  numLocks := 2
  horizon := 5
  tradeoff := 1
  maxRate := fun i ↦ if i.1 = 0 then 1 else 2
  reward := fun i k ↦ if i.1 = 0 ∧ k.1 = 0 then 3 else 2

/-- Definitional unfolding of `concreteTwoLockAsymmetricGame`. -/
theorem concreteTwoLockAsymmetricGame_def :
    concreteTwoLockAsymmetricGame =
      ⟨2, 2, 5, 1, fun i ↦ if i.1 = 0 then 1 else 2,
        fun i k ↦ if i.1 = 0 ∧ k.1 = 0 then 3 else 2⟩ := rfl

/-- Validity of `concreteTwoLockAsymmetricGame`. -/
theorem isValidGameParams_concreteTwoLockAsymmetricGame :
    IsValidGameParams concreteTwoLockAsymmetricGame := by
  refine ⟨by decide, by decide, ?_, ?_, fun i ↦ ?_, fun i k ↦ ?_⟩ <;>
    dsimp only [concreteTwoLockAsymmetricGame] <;> (try split_ifs) <;> norm_num

/-- Strict asymmetry, multi-lock, and post-lock-1 / stage-0 non-degeneracy of
`concreteTwoLockAsymmetricGame`, certifying non-vacuity of all multi-lock and uniqueness theorems
on a genuine asymmetric game. -/
theorem concreteTwoLockAsymmetricGame_nondegenerate :
    1 < concreteTwoLockAsymmetricGame.numLocks ∧
      concreteTwoLockAsymmetricGame.maxRate ⟨0, by decide⟩ ≠
        concreteTwoLockAsymmetricGame.maxRate ⟨1, by decide⟩ ∧
      (∀ i : Fin concreteTwoLockAsymmetricGame.numPlayers,
        concreteTwoLockAsymmetricGame.tradeoff <
          lockReward concreteTwoLockAsymmetricGame i 1 ∧
        thetaOptPost concreteTwoLockAsymmetricGame i 1 =
          concreteTwoLockAsymmetricGame.horizon ∧
        concreteTwoLockAsymmetricGame.tradeoff <
          concreteTwoLockAsymmetricGame.reward i ⟨0, by decide⟩ +
            upsilonOptimal concreteTwoLockAsymmetricGame i 0) := by
  have hp := isValidGameParams_concreteTwoLockAsymmetricGame
  refine ⟨by decide, by dsimp only [concreteTwoLockAsymmetricGame]; norm_num, fun i ↦ ?_⟩
  have hrew1 : lockReward concreteTwoLockAsymmetricGame i 1 = 2 := by
    rw [lockReward_of_lt _ i (by decide : 1 < 2)]; dsimp only [concreteTwoLockAsymmetricGame]
    norm_num
  have hgt_all : ∀ k : Fin concreteTwoLockAsymmetricGame.numLocks, 1 ≤ k.1 →
      concreteTwoLockAsymmetricGame.tradeoff < concreteTwoLockAsymmetricGame.reward i k := by
    intro k hk1; dsimp only [concreteTwoLockAsymmetricGame]
    rw [ite_eq_right (by omega : ¬(i.1 = 0 ∧ k.1 = 0))]; norm_num
  have hth1 := thetaOptPost_eq_horizon_of_gt_tradeoff hp i hgt_all le_rfl (by decide)
  have hu0_nn : 0 ≤ upsilonOptimal concreteTwoLockAsymmetricGame i 0 := by
    rw [Thm_Upsilon_two_part2 hp i ⟨le_rfl, hp.horizon_nonneg⟩]
    exact (Thm_Upsilon_two_part1 hp i (by decide)).2.2 0 ⟨le_rfl, hp.horizon_nonneg⟩
  have hrew0 : (2 : ℝ) ≤ concreteTwoLockAsymmetricGame.reward i ⟨0, by decide⟩ := by
    dsimp only [concreteTwoLockAsymmetricGame]; split_ifs <;> norm_num
  have htr : concreteTwoLockAsymmetricGame.tradeoff = 1 := rfl
  exact ⟨by rw [hrew1, htr]; norm_num, hth1, by linarith⟩

end Papers.arxiv_2009_02053

end
