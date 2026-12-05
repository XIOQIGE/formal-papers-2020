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

public import Papers.arxiv_2009_02053.BestResponseDP

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.ProjIcc

/-!
# Reduced $M$-Thresholds Game, Continuation Value $\Upsilon_2^*$, and Post-Lock-1 Reduction

This module formalizes the finite-dimensional reduced game $G$, full-game strategic equivalence,
backward-recursive post-lock-1 optimal thresholds, and 1-dimensional stage-0 payoff reduction for
`arXiv:2009.02053v1`.

## Main declarations

- **Reduced game $G = (N, ([0, T]^M)^n, (\gamma^i)_{i=1}^n)$**:
  `reducedStrategySet`, `reducedPayoff`, `IsReducedGameBestResponse`,
  `IsReducedGameNashEquilibrium`, and bidirectional equivalence to full-game best responses and
  Nash equilibria (`isFullGameBestResponse_mtStrategy_iff_reduced`,
  `isFullGameNashEquilibrium_mtStrategy_iff_reduced`).
- **Closed-form trajectory payoff & 1-dimensional reduction**:
  `reducedStageIntegral`, `reducedSuffixAux` ($\gamma_k$), `upsilonOptimal` ($\Upsilon_2^{i*}(t)$),
  `reducedOneDimPayoff` ($\gamma^i(\theta_1^i; \theta_1^{-i})$),
  `reducedPayoff_le_reducedOneDimPayoff`, and `reducedPayoff_eq_reducedOneDimPayoff_of_post`.
- **Backward-recursive post-lock-1 optimal values & thresholds**:
  `thetaOptPost` ($\theta_{k+1}^{i*}$ for 0-indexed `k ≥ 1`), `barUpsilon`
  ($\bar{\Upsilon}_{k+1}^i(t)$), strict decrease on $[0, \theta_{k+1}^{i*}]$
  (`Thm_Upsilon_two_part1`), attainment `upsilonOptimal = barUpsilon` (`Thm_Upsilon_two_part2`),
  and sharp non-degeneracy uniqueness (`Thm_Upsilon_two_unique`).

## Source correspondence

- `ReducedGame.tex:46-138` and `Appendix_2M_locks.tex:470-548`: reduced game equivalence,
  1-dimensional payoff reduction (Eqs. (15)–(16)), and Theorem 6 (Eq. (17)).

## Implementation notes

See `README.md` (`## Formalization Notes`) and `Errata.lean` for boundary non-uniqueness in
`Thm_Upsilon_two_unique` at $c_{k+1}^i = \nu$ or $t \ge \theta_{k+1}^{i*}$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped Topology Interval NNReal ENNReal

namespace Papers.arxiv_2009_02053

/-! ### Reduced Game $G$ on $[0, T]^M$ and Equivalence to Full Game -/

/-- Feasible threshold vector set $[0, T]^M$ of player `i` in the reduced game $G$. -/
def reducedStrategySet (p : AcquisitionGameParams) (_i : Fin p.numPlayers) :
    Set (Fin p.numLocks → ℝ) :=
  { θ | ∀ k, θ k ∈ Set.Icc 0 p.horizon }

@[simp]
theorem mem_reducedStrategySet_iff (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (θ : Fin p.numLocks → ℝ) :
    θ ∈ reducedStrategySet p i ↔ ∀ k, θ k ∈ Set.Icc 0 p.horizon :=
  Iff.rfl

/-- Reduced-game expected payoff $\gamma^i(\theta^i; \theta^{-i})$ induced by $MT$-strategies. -/
noncomputable def reducedPayoff (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (θ : Fin p.numPlayers → Fin p.numLocks → ℝ) : ℝ :=
  acquisitionGamePayoff p i (fun m ↦ mtStrategy p m (θ m))

/-- Definitional unfolding of `reducedPayoff`. -/
theorem reducedPayoff_def (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (θ : Fin p.numPlayers → Fin p.numLocks → ℝ) :
    reducedPayoff p i θ = acquisitionGamePayoff p i (fun m ↦ mtStrategy p m (θ m)) :=
  rfl

/-- Best-response predicate in the reduced game $G$. -/
def IsReducedGameBestResponse (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (θ : Fin p.numPlayers → Fin p.numLocks → ℝ) (θi : Fin p.numLocks → ℝ) : Prop :=
  GameTheory.IsBestResponseOn (reducedStrategySet p) (reducedPayoff p) i θ θi

/-- Pure Nash equilibrium predicate in the reduced game $G$. -/
def IsReducedGameNashEquilibrium (p : AcquisitionGameParams)
    (θ : Fin p.numPlayers → Fin p.numLocks → ℝ) : Prop :=
  GameTheory.IsNashEquilibriumOn (reducedStrategySet p) (reducedPayoff p) θ

theorem isReducedGameNashEquilibrium_iff_forall_bestResponse
    (p : AcquisitionGameParams) (θ : Fin p.numPlayers → Fin p.numLocks → ℝ) :
    IsReducedGameNashEquilibrium p θ ↔ ∀ i, IsReducedGameBestResponse p i θ (θ i) :=
  GameTheory.isNashEquilibriumOn_iff_forall_isBestResponseOn

private lemma update_mtStrategy_eq (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (θ : Fin p.numPlayers → Fin p.numLocks → ℝ) (θi : Fin p.numLocks → ℝ) :
    Function.update (fun m ↦ mtStrategy p m (θ m)) i (mtStrategy p i θi) =
      fun m ↦ mtStrategy p m (Function.update θ i θi m) := by
  ext m
  by_cases hm : m = i
  · subst hm; simp
  · simp [hm]

/-- Bidirectional equivalence between full-game best responses and reduced-game best responses
for $MT$-strategies. -/
theorem isFullGameBestResponse_mtStrategy_iff_reduced {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers)
    {θ : Fin p.numPlayers → Fin p.numLocks → ℝ}
    (hθ : ∀ m, θ m ∈ reducedStrategySet p m)
    {θi : Fin p.numLocks → ℝ} (hθi : θi ∈ reducedStrategySet p i) :
    IsFullGameBestResponse p i (fun m ↦ mtStrategy p m (θ m)) (mtStrategy p i θi) ↔
      IsReducedGameBestResponse p i θ θi := by
  have hadm_θi : IsAdmissibleStrategy p i (mtStrategy p i θi) :=
    IsMTStrategy.isAdmissibleStrategy hp ⟨θi, hθi, rfl⟩
  constructor
  · intro hbr
    refine ⟨hθi, fun θ' hθ' ↦ ?_⟩
    have hadm_θ' : IsAdmissibleStrategy p i (mtStrategy p i θ') :=
      IsMTStrategy.isAdmissibleStrategy hp ⟨θ', hθ', rfl⟩
    rw [reducedPayoff_def, reducedPayoff_def, ← update_mtStrategy_eq, ← update_mtStrategy_eq]
    exact hbr.2 (mtStrategy p i θ') hadm_θ'
  · intro hbr
    refine ⟨hadm_θi, fun σ hσ ↦ ?_⟩
    have hπ : ∀ m, IsAdmissibleStrategy p m (mtStrategy p m (θ m)) :=
      fun m ↦ IsMTStrategy.isAdmissibleStrategy hp ⟨θ m, hθ m, rfl⟩
    obtain ⟨σ_mt, ⟨θ_mt, hθ_mt, rfl⟩, hbr_mt⟩ := thm_monotonocity_of_thrshold hp i hπ
    have h1 := hbr_mt.2 σ hσ
    have h2 : reducedPayoff p i (Function.update θ i θ_mt) ≤
        reducedPayoff p i (Function.update θ i θi) := hbr.2 θ_mt hθ_mt
    rw [reducedPayoff_def, reducedPayoff_def, ← update_mtStrategy_eq, ← update_mtStrategy_eq] at h2
    exact h1.trans h2

/-- Bidirectional equivalence between full-game Nash equilibria and reduced-game Nash equilibria
for $MT$-strategy profiles. -/
theorem isFullGameNashEquilibrium_mtStrategy_iff_reduced {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) {θ : Fin p.numPlayers → Fin p.numLocks → ℝ}
    (hθ : ∀ m, θ m ∈ reducedStrategySet p m) :
    IsFullGameNashEquilibrium p (fun m ↦ mtStrategy p m (θ m)) ↔
      IsReducedGameNashEquilibrium p θ := by
  rw [isFullGameNashEquilibrium_iff_forall_isFullGameBestResponse,
    isReducedGameNashEquilibrium_iff_forall_bestResponse]
  exact forall_congr' fun i ↦ isFullGameBestResponse_mtStrategy_iff_reduced hp i hθ (hθ i)

/-! ### Closed-Form Reduced Stage Integral and Continuation Payoffs -/

/-- Closed-form single-stage expected payoff starting at time $\tau$ under threshold $\theta$:
$$\int_\tau^\theta (h(t) - \nu)\,\beta e^{-\beta(t - \tau)}\,dt \quad (\tau < \theta),$$
and $0$ for $\tau \ge \theta$. -/
noncomputable def reducedStageIntegral (h : ℝ → ℝ) (ν β τ θ : ℝ) : ℝ :=
  if τ < θ then
    ∫ t in τ..θ, (h t - ν) * β * Real.exp (-β * (t - τ))
  else
    0

/-- Definitional unfolding of `reducedStageIntegral`. -/
theorem reducedStageIntegral_def (h : ℝ → ℝ) (ν β τ θ : ℝ) :
    reducedStageIntegral h ν β τ θ =
      if τ < θ then
        ∫ t in τ..θ, (h t - ν) * β * Real.exp (-β * (t - τ))
      else
        0 :=
  rfl

theorem reducedStageIntegral_of_le {h : ℝ → ℝ} {ν β τ θ : ℝ} (hθτ : θ ≤ τ) :
    reducedStageIntegral h ν β τ θ = 0 := by
  rw [reducedStageIntegral_def, ite_eq_right (not_lt.mpr hθτ)]

theorem reducedStageIntegral_eq_stageControlObjective {h : ℝ → ℝ} {ν β τ T θ : ℝ}
    (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) (hθT : θ ≤ T) (hβ : 0 ≤ β)
    (hh : ContinuousOn h (Set.Icc 0 T)) :
    reducedStageIntegral h ν β τ θ =
      stageControlObjective h ν β τ T 0 (thresholdControl β τ θ) := by
  have hadm := isStageAdmissibleControl_thresholdControl (s := τ) (T := T) hβ θ
  rw [stageControlObjective_zero_eq hτT hβ (hh.mono (Set.Icc_subset_Icc_left hτ0)) hadm,
    reducedStageIntegral_def]
  rcases lt_or_ge τ θ with hlt | hle
  · rw [ite_eq_left hlt]
    have hint_all : IntervalIntegrable
        (fun t ↦ (h t - ν) * thresholdControl β τ θ t *
          Real.exp (-cumRate (thresholdControl β τ θ) τ t)) volume τ T := by
      have hbase := intervalIntegrable_exp_neg_cumRate_mul_stage hτT hadm
      have hc : ContinuousOn (fun t ↦ h t - ν) (Set.uIcc τ T) := by
        rw [Set.uIcc_of_le hτT]
        exact (hh.mono (Set.Icc_subset_Icc_left hτ0)).sub continuousOn_const
      exact (intervalIntegrable_congr fun t _ ↦ by ring).mp (hbase.continuousOn_mul hc)
    have hint1 := hint_all.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hlt.le hθT))
    have hint2 := hint_all.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hlt.le hθT))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hzero : ∫ t in θ..T, (h t - ν) * thresholdControl β τ θ t *
        Real.exp (-cumRate (thresholdControl β τ θ) τ t) = 0 := by
      rw [intervalIntegral.integral_of_le hθT]
      have hfn : EqOn (fun t ↦ (h t - ν) * thresholdControl β τ θ t *
          Real.exp (-cumRate (thresholdControl β τ θ) τ t))
          (fun _ ↦ 0) (Set.Ioc θ T) := fun t ht ↦ by
        dsimp only
        rw [thresholdControl_apply, ite_eq_right (fun hmem ↦ not_le.mpr ht.1 hmem.2)]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioc hfn, integral_zero]
    have hfirst : ∫ t in τ..θ, (h t - ν) * thresholdControl β τ θ t *
        Real.exp (-cumRate (thresholdControl β τ θ) τ t) =
        ∫ t in τ..θ, (h t - ν) * β * Real.exp (-β * (t - τ)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hlt.le] at ht
      rw [thresholdControl_apply, ite_eq_left ⟨ht.1, ht.2⟩,
        cumRate_thresholdControl_of_le ht.1 hlt.le, min_eq_left ht.2, neg_mul]
    rw [← hsplit, hzero, add_zero, hfirst]
  · rw [ite_eq_right (not_lt.mpr hle), intervalIntegral.integral_of_le hτT]
    have hfn : EqOn (fun t ↦ (h t - ν) * thresholdControl β τ θ t *
        Real.exp (-cumRate (thresholdControl β τ θ) τ t))
        (fun _ ↦ 0) (Set.Ioc τ T) := fun t ht ↦ by
      dsimp only
      rw [thresholdControl_apply, ite_eq_right (fun hmem ↦ not_le.mpr (hle.trans_lt ht.1) hmem.2)]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc hfn, integral_zero]

theorem reducedStageIntegral_le_closedFormReducedValue {h : ℝ → ℝ} {ν β τ T θ : ℝ}
    (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) (hθT : θ ≤ T) (hβ : 0 ≤ β)
    (hh : ContinuousOn h (Set.Icc 0 T)) (hanti : AntitoneOn h (Set.Icc 0 T)) :
    reducedStageIntegral h ν β τ θ ≤ closedFormReducedValue h ν β T τ := by
  rw [reducedStageIntegral_eq_stageControlObjective hτ0 hτT hθT hβ hh]
  exact stageControlObjective_zero_le_closedForm hτ0 hτT hβ hh hanti
    (isStageAdmissibleControl_thresholdControl hβ θ)

theorem reducedStageIntegral_optimalStageThreshold {h : ℝ → ℝ} {ν β τ T : ℝ}
    (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) (hβ : 0 ≤ β) (hh : ContinuousOn h (Set.Icc 0 T)) :
    reducedStageIntegral h ν β τ (optimalStageThreshold h ν T) =
      closedFormReducedValue h ν β T τ := by
  rw [reducedStageIntegral_eq_stageControlObjective hτ0 hτT
      (optimalStageThreshold_mem_Icc (hτ0.trans hτT)).2 hβ hh,
    stageControlObjective_thresholdControl_eq hτ0 hτT hβ hh]

theorem reducedStageIntegral_mono_integrand {g h : ℝ → ℝ} {ν β τ T θ : ℝ}
    (hτ0 : 0 ≤ τ) (hθT : θ ≤ T) (hβ : 0 ≤ β)
    (hg : ContinuousOn g (Set.Icc 0 T)) (hh : ContinuousOn h (Set.Icc 0 T))
    (hle : ∀ s ∈ Set.Icc 0 T, g s ≤ h s) :
    reducedStageIntegral g ν β τ θ ≤ reducedStageIntegral h ν β τ θ := by
  rw [reducedStageIntegral_def, reducedStageIntegral_def]
  split_ifs with hlt
  · have hg_int : IntervalIntegrable (fun s ↦ (g s - ν) * β * Real.exp (-β * (s - τ)))
        volume τ θ := by
      refine (((hg.mono (Set.Icc_subset_Icc hτ0 hθT)).sub continuousOn_const).mul
        continuousOn_const |>.mul ?_).intervalIntegrable_of_Icc hlt.le
      exact Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have hh_int : IntervalIntegrable (fun s ↦ (h s - ν) * β * Real.exp (-β * (s - τ)))
        volume τ θ := by
      refine (((hh.mono (Set.Icc_subset_Icc hτ0 hθT)).sub continuousOn_const).mul
        continuousOn_const |>.mul ?_).intervalIntegrable_of_Icc hlt.le
      exact Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    refine intervalIntegral.integral_mono_on hlt.le hg_int hh_int fun s hs ↦ ?_
    have hs_mem : s ∈ Set.Icc 0 T := ⟨hτ0.trans hs.1, hs.2.trans hθT⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_sub_right (hle s hs_mem) ν) hβ)
      (Real.exp_pos _).le
  · exact le_rfl

theorem continuousOn_reducedStageIntegral {h : ℝ → ℝ} {ν β T θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 T) (hh : ContinuousOn h (Set.Icc 0 T)) :
    ContinuousOn (fun τ ↦ reducedStageIntegral h ν β τ θ) (Set.Icc 0 T) := by
  let F : ℝ → ℝ := fun τ ↦
    Real.exp (β * τ) * ∫ t in τ..θ, (h t - ν) * β * Real.exp (-β * t)
  have hT0 : 0 ≤ T := hθ.1.trans hθ.2
  have hf_intOn : IntegrableOn (fun t ↦ (h t - ν) * β * Real.exp (-β * t)) (Set.uIcc 0 T)
      volume := by
    rw [Set.uIcc_of_le hT0]
    refine (((hh.sub continuousOn_const).mul continuousOn_const).mul ?_).integrableOn_Icc
    exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)
  have hint_cont : ContinuousOn (fun τ ↦ ∫ t in τ..θ, (h t - ν) * β * Real.exp (-β * t))
      (Set.Icc 0 T) := by
    have hrev : (fun τ ↦ ∫ t in τ..θ, (h t - ν) * β * Real.exp (-β * t)) =
        fun τ ↦ -(∫ t in θ..τ, (h t - ν) * β * Real.exp (-β * t)) := by
      ext τ
      rw [intervalIntegral.integral_symm]
    rw [hrev]
    refine ContinuousOn.neg ?_
    have hprim := intervalIntegral.continuousOn_primitive_interval' hf_intOn.intervalIntegrable
      (by rwa [Set.uIcc_of_le hT0])
    rwa [Set.uIcc_of_le hT0] at hprim
  have hF_cont : ContinuousOn F (Set.Icc 0 T) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)).mul hint_cont
  have hpiece : ∀ τ ∈ Set.Icc 0 T,
      reducedStageIntegral h ν β τ θ = if τ ≤ θ then F τ else 0 := by
    intro τ _
    rw [reducedStageIntegral_def]
    rcases lt_trichotomy τ θ with hlt | rfl | hgt
    · rw [ite_eq_left hlt, ite_eq_left hlt.le]
      dsimp only [F]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hexp : Real.exp (-β * (t - τ)) = Real.exp (β * τ) * Real.exp (-β * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    · simp [F]
    · rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_right (not_le.mpr hgt)]
  have hclosed1 : IsClosed (Set.Icc 0 T ∩ Set.Iic θ) := isClosed_Icc.inter isClosed_Iic
  have hclosed2 : IsClosed (Set.Icc 0 T ∩ Set.Ici θ) := isClosed_Icc.inter isClosed_Ici
  have hunion : Set.Icc 0 T = (Set.Icc 0 T ∩ Set.Iic θ) ∪ (Set.Icc 0 T ∩ Set.Ici θ) := by
    ext τ
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici]
    exact ⟨fun h ↦ (le_total τ θ).elim (fun h1 ↦ Or.inl ⟨h, h1⟩) (fun h2 ↦ Or.inr ⟨h, h2⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hite_cont : ContinuousOn (fun τ ↦ if τ ≤ θ then F τ else 0) (Set.Icc 0 T) := by
    rw [hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hclosed1 hclosed2
    · exact (hF_cont.mono Set.inter_subset_left).congr fun τ hτ ↦ ite_eq_left hτ.2
    · refine (continuousOn_const (c := 0)).congr fun τ hτ ↦ ?_
      rcases eq_or_lt_of_le hτ.2 with rfl | hgt
      · simp [F]
      · exact ite_eq_right (not_le.mpr hgt)
  exact hite_cont.congr hpiece

/-- Backward-recursive conditional continuation payoff
$\gamma_k(\theta_k, \dots, \theta_{M-1}; \tau)$ for `rem = p.numLocks - k` remaining locks. -/
noncomputable def reducedSuffixAux (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (θ : Fin p.numLocks → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | rem + 1, τ =>
    if hk : p.numLocks - (rem + 1) < p.numLocks then
      let k : Fin p.numLocks := ⟨p.numLocks - (rem + 1), hk⟩
      reducedStageIntegral (fun t ↦ p.reward i k + reducedSuffixAux p i θ rem t)
        p.tradeoff (p.maxRate i) τ (θ k)
    else
      0

@[simp]
theorem reducedSuffixAux_zero (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (θ : Fin p.numLocks → ℝ) (τ : ℝ) :
    reducedSuffixAux p i θ 0 τ = 0 :=
  rfl

theorem reducedSuffixAux_succ (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (θ : Fin p.numLocks → ℝ) (rem : ℕ) (τ : ℝ) :
    reducedSuffixAux p i θ (rem + 1) τ =
      if hk : p.numLocks - (rem + 1) < p.numLocks then
        let k : Fin p.numLocks := ⟨p.numLocks - (rem + 1), hk⟩
        reducedStageIntegral (fun t ↦ p.reward i k + reducedSuffixAux p i θ rem t)
          p.tradeoff (p.maxRate i) τ (θ k)
      else
        0 :=
  rfl

/-- Optimal continuation payoff $\Upsilon_2^{i*}(t)$ after winning lock 1 at epoch $t$:
equals $0$ when $M = 1$ and $\sup_{\theta \in [0, T]^M} \gamma_2(\theta_2, \dots, \theta_M; t)$
when $M \ge 2$. -/
noncomputable def upsilonOptimal (p : AcquisitionGameParams) (i : Fin p.numPlayers) (t : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ θ ∈ reducedStrategySet p i,
    r = reducedSuffixAux p i θ (p.numLocks - 1) t }

/-- Definitional unfolding of `upsilonOptimal`. -/
theorem upsilonOptimal_def (p : AcquisitionGameParams) (i : Fin p.numPlayers) (t : ℝ) :
    upsilonOptimal p i t =
      sSup { r : ℝ | ∃ θ ∈ reducedStrategySet p i,
        r = reducedSuffixAux p i θ (p.numLocks - 1) t } :=
  rfl

/-- One-dimensional reduced-game payoff $\gamma^i(\theta_1^i; \theta_1^{-i})$:
$$\gamma^i(\theta_1^i; \theta_1^{-i}) = \int_0^{\theta_1^i}
  \Big((c_1^i + \Upsilon_2^{i*}(t))\,e^{-\sum_{m \ne i} \beta^m (t \wedge \theta_1^m)} - \nu\Big)
  \beta^i e^{-\beta^i t}\,dt.$$ -/
noncomputable def reducedOneDimPayoff (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (θ₁ : ℝ) (θ_opp : Fin p.numPlayers → ℝ) : ℝ :=
  if h0 : 0 < p.numLocks then
    reducedStageIntegral
      (fun t ↦ (p.reward i ⟨0, h0⟩ + upsilonOptimal p i t) *
        Real.exp (-∑ m ∈ Finset.univ.erase i, p.maxRate m * min t (θ_opp m)))
      p.tradeoff (p.maxRate i) 0 θ₁
  else
    0

/-- Definitional unfolding of `reducedOneDimPayoff`. -/
theorem reducedOneDimPayoff_def (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (θ₁ : ℝ) (θ_opp : Fin p.numPlayers → ℝ) :
    reducedOneDimPayoff p i θ₁ θ_opp =
      if h0 : 0 < p.numLocks then
        reducedStageIntegral
          (fun t ↦ (p.reward i ⟨0, h0⟩ + upsilonOptimal p i t) *
            Real.exp (-∑ m ∈ Finset.univ.erase i, p.maxRate m * min t (θ_opp m)))
          p.tradeoff (p.maxRate i) 0 θ₁
      else
        0 :=
  rfl

/-! ### Backward-Recursive Post-Lock-1 Continuation Value and Optimal Thresholds -/

/-- Backward-recursive optimal continuation value parameterized by remaining locks
`rem = p.numLocks - k`. -/
noncomputable def barUpsilonAux (p : AcquisitionGameParams) (i : Fin p.numPlayers) :
    ℕ → ℝ → ℝ
  | 0, _ => 0
  | rem + 1, t =>
    let k := p.numLocks - (rem + 1)
    closedFormReducedValue (fun s ↦ lockReward p i k + barUpsilonAux p i rem s)
      p.tradeoff (p.maxRate i) p.horizon t

@[simp]
theorem barUpsilonAux_zero (p : AcquisitionGameParams) (i : Fin p.numPlayers) (t : ℝ) :
    barUpsilonAux p i 0 t = 0 :=
  rfl

theorem barUpsilonAux_succ (p : AcquisitionGameParams) (i : Fin p.numPlayers) (rem : ℕ) (t : ℝ) :
    barUpsilonAux p i (rem + 1) t =
      closedFormReducedValue
        (fun s ↦ lockReward p i (p.numLocks - (rem + 1)) + barUpsilonAux p i rem s)
        p.tradeoff (p.maxRate i) p.horizon t :=
  rfl

/-- Optimal continuation value $\bar{\Upsilon}_k^i(t)$ at stage $k \ge 1$. -/
noncomputable def barUpsilon (p : AcquisitionGameParams) (i : Fin p.numPlayers) (k : ℕ)
    (t : ℝ) : ℝ :=
  barUpsilonAux p i (p.numLocks - k) t

theorem barUpsilon_def (p : AcquisitionGameParams) (i : Fin p.numPlayers) (k : ℕ) (t : ℝ) :
    barUpsilon p i k t = barUpsilonAux p i (p.numLocks - k) t :=
  rfl

/-- Optimal post-lock-1 threshold $\theta_k^{i*}$ for $k \ge 1$. -/
noncomputable def thetaOptPost (p : AcquisitionGameParams) (i : Fin p.numPlayers) (k : ℕ) : ℝ :=
  optimalStageThreshold (fun s ↦ lockReward p i k + barUpsilon p i (k + 1) s)
    p.tradeoff p.horizon

theorem thetaOptPost_def (p : AcquisitionGameParams) (i : Fin p.numPlayers) (k : ℕ) :
    thetaOptPost p i k =
      optimalStageThreshold (fun s ↦ lockReward p i k + barUpsilon p i (k + 1) s)
        p.tradeoff p.horizon :=
  rfl

theorem barUpsilon_eq_dpStageValue {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) (π : Fin p.numPlayers → PlayerStrategy p.numLocks)
    {rem : ℕ} (hrem : rem < p.numLocks) {t : ℝ} (ht0 : 0 ≤ t) :
    barUpsilonAux p i rem t = dpStageValue p i π rem t := by
  induction rem generalizing t with
  | zero => rfl
  | succ rem ih =>
    have hrem' : rem < p.numLocks := Nat.lt_of_succ_lt hrem
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p.numLocks - (rem + 1) ≠ 0)
    rw [barUpsilonAux_succ, dpStageValue_succ]
    refine closedFormReducedValue_congr hp.horizon_nonneg (fun s hs ↦ ?_) ht0
    rw [hm, opponentSurvival_succ p i m π s, mul_one, ih hrem' hs.1]

private lemma barUpsilonAux_props {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) (rem : ℕ) :
    (∀ t ∈ Set.Icc 0 p.horizon, 0 ≤ barUpsilonAux p i rem t) ∧
      AntitoneOn (barUpsilonAux p i rem) (Set.Icc 0 p.horizon) ∧
      ContinuousOn (barUpsilonAux p i rem) (Set.Icc 0 p.horizon) ∧
      (∀ (k : ℕ), rem < p.numLocks → p.numLocks - (rem + 1) = k →
        StrictAntiOn (barUpsilonAux p i (rem + 1)) (Set.Icc 0 (thetaOptPost p i k)) ∧
          ∀ t ∈ Set.Icc (thetaOptPost p i k) p.horizon, barUpsilonAux p i (rem + 1) t = 0) := by
  induction rem with
  | zero =>
    refine ⟨fun _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl, continuousOn_const, fun k _ hk ↦ ?_⟩
    have hθ_eq : thetaOptPost p i k =
        optimalStageThreshold (fun s ↦ lockReward p i k + barUpsilonAux p i 0 s)
          p.tradeoff p.horizon := by
      dsimp only [thetaOptPost, barUpsilon]
      have hsub0 : p.numLocks - (k + 1) = 0 := by omega
      rw [hsub0]
    have hh_cont : ContinuousOn (fun s ↦ lockReward p i k + barUpsilonAux p i 0 s)
        (Set.Icc 0 p.horizon) := continuousOn_const.add continuousOn_const
    have hh_anti : AntitoneOn (fun s ↦ lockReward p i k + barUpsilonAux p i 0 s)
        (Set.Icc 0 p.horizon) := fun _ _ _ _ _ ↦ le_rfl
    refine ⟨?_, fun t ht ↦ ?_⟩
    · have hfn : barUpsilonAux p i 1 =
          closedFormReducedValue (fun s ↦ lockReward p i k + barUpsilonAux p i 0 s)
            p.tradeoff (p.maxRate i) p.horizon := by
        ext s; rw [barUpsilonAux_succ, hk]
      rw [hfn, hθ_eq]
      exact closedFormReducedValue_strictAntiOn hp.horizon_nonneg (hp.maxRate_pos i)
        hh_cont hh_anti
    · rw [barUpsilonAux_succ, hk]
      exact closedFormReducedValue_of_le (hθ_eq ▸ ht.1)
  | succ rem ih =>
    set k0 := p.numLocks - (rem + 1)
    have hh_cont : ContinuousOn (fun s ↦ lockReward p i k0 + barUpsilonAux p i rem s)
        (Set.Icc 0 p.horizon) := continuousOn_const.add ih.2.2.1
    have hh_anti : AntitoneOn (fun s ↦ lockReward p i k0 + barUpsilonAux p i rem s)
        (Set.Icc 0 p.horizon) := fun x hx y hy hxy ↦ add_le_add le_rfl (ih.2.1 hx hy hxy)
    have h1_nn : ∀ t ∈ Set.Icc 0 p.horizon, 0 ≤ barUpsilonAux p i (rem + 1) t := fun t ht ↦ by
      rw [barUpsilonAux_succ]
      exact closedFormReducedValue_nonneg hp.horizon_nonneg (hp.maxRate_pos i).le ht.1
    have h1_anti : AntitoneOn (barUpsilonAux p i (rem + 1)) (Set.Icc 0 p.horizon) :=
      fun x hx y hy hxy ↦ by
        rw [barUpsilonAux_succ, barUpsilonAux_succ]
        exact closedFormReducedValue_antitoneOn hp.horizon_nonneg (hp.maxRate_pos i).le
          hh_cont hh_anti hx.1 hy.1 hxy
    have h1_cont : ContinuousOn (barUpsilonAux p i (rem + 1)) (Set.Icc 0 p.horizon) := by
      obtain ⟨K, hK⟩ := lipschitzOnWith_closedFormReducedValue
        (ν := p.tradeoff) hp.horizon_nonneg (hp.maxRate_pos i).le hh_cont
      exact hK.continuousOn
    refine ⟨h1_nn, h1_anti, h1_cont, fun k hrem_lt hk ↦ ?_⟩
    have hθ_eq : thetaOptPost p i k =
        optimalStageThreshold (fun s ↦ lockReward p i k + barUpsilonAux p i (rem + 1) s)
          p.tradeoff p.horizon := by
      dsimp only [thetaOptPost, barUpsilon]
      have hsub_eq : p.numLocks - (k + 1) = rem + 1 := by omega
      rw [hsub_eq]
    have hh2_cont : ContinuousOn (fun s ↦ lockReward p i k + barUpsilonAux p i (rem + 1) s)
        (Set.Icc 0 p.horizon) := continuousOn_const.add h1_cont
    have hh2_anti : AntitoneOn (fun s ↦ lockReward p i k + barUpsilonAux p i (rem + 1) s)
        (Set.Icc 0 p.horizon) := fun x hx y hy hxy ↦ add_le_add le_rfl (h1_anti hx hy hxy)
    refine ⟨?_, fun t ht ↦ ?_⟩
    · have hfn : barUpsilonAux p i (rem + 1 + 1) =
          closedFormReducedValue (fun s ↦ lockReward p i k + barUpsilonAux p i (rem + 1) s)
            p.tradeoff (p.maxRate i) p.horizon := by
        ext s; rw [barUpsilonAux_succ, hk]
      rw [hfn, hθ_eq]
      exact closedFormReducedValue_strictAntiOn hp.horizon_nonneg (hp.maxRate_pos i)
        hh2_cont hh2_anti
    · rw [barUpsilonAux_succ, hk]
      exact closedFormReducedValue_of_le (hθ_eq ▸ ht.1)

theorem thetaOptPost_mem_Icc {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) (k : ℕ) :
    thetaOptPost p i k ∈ Set.Icc 0 p.horizon :=
  optimalStageThreshold_mem_Icc hp.horizon_nonneg

theorem continuousOn_barUpsilon {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) (k : ℕ) :
    ContinuousOn (barUpsilon p i k) (Set.Icc 0 p.horizon) :=
  (barUpsilonAux_props hp i (p.numLocks - k)).2.2.1

theorem antitoneOn_barUpsilon {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) (k : ℕ) :
    AntitoneOn (barUpsilon p i k) (Set.Icc 0 p.horizon) :=
  (barUpsilonAux_props hp i (p.numLocks - k)).2.1

/-- Monotonicity and vanishing of backward-recursive continuation values: for every 0-indexed
stage `k < p.numLocks`, `barUpsilon p i k` is strictly decreasing on `[0, thetaOptPost p i k]`,
vanishes on `[thetaOptPost p i k, p.horizon]`, and is nonnegative on `[0, p.horizon]`. -/
theorem Thm_Upsilon_two_part1 {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) {k : ℕ} (hk : k < p.numLocks) :
    StrictAntiOn (barUpsilon p i k) (Set.Icc 0 (thetaOptPost p i k)) ∧
      (∀ t ∈ Set.Icc (thetaOptPost p i k) p.horizon, barUpsilon p i k t = 0) ∧
      (∀ t ∈ Set.Icc 0 p.horizon, 0 ≤ barUpsilon p i k t) := by
  set rem := p.numLocks - (k + 1)
  have hrem_lt : rem < p.numLocks := by omega
  have hsub1 : p.numLocks - k = rem + 1 := by omega
  have hsub2 : p.numLocks - (rem + 1) = k := by omega
  have hprops := barUpsilonAux_props hp i rem
  refine ⟨?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hfn : barUpsilon p i k = barUpsilonAux p i (rem + 1) := by
      ext s; rw [barUpsilon_def, hsub1]
    rw [hfn]
    exact (hprops.2.2.2 k hrem_lt hsub2).1
  · rw [barUpsilon_def, hsub1]
    exact (hprops.2.2.2 k hrem_lt hsub2).2 t ht
  · rw [barUpsilon_def]
    exact (barUpsilonAux_props hp i (p.numLocks - k)).1 t ht

private lemma reducedSuffixAux_props {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) {θ : Fin p.numLocks → ℝ} (hθ : θ ∈ reducedStrategySet p i)
    {rem : ℕ} (hrem : rem < p.numLocks) :
    ContinuousOn (reducedSuffixAux p i θ rem) (Set.Icc 0 p.horizon) ∧
      (∀ t ∈ Set.Icc 0 p.horizon, reducedSuffixAux p i θ rem t ≤ barUpsilonAux p i rem t) ∧
      ((∀ k : Fin p.numLocks, 1 ≤ k.1 → θ k = thetaOptPost p i k.1) →
        ∀ t ∈ Set.Icc 0 p.horizon, reducedSuffixAux p i θ rem t = barUpsilonAux p i rem t) := by
  induction rem with
  | zero => exact ⟨continuousOn_const, fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl⟩
  | succ rem ih =>
    have hrem' : rem < p.numLocks := Nat.lt_of_succ_lt hrem
    have ih' := ih hrem'
    have hk : p.numLocks - (rem + 1) < p.numLocks := by omega
    set k : Fin p.numLocks := ⟨p.numLocks - (rem + 1), hk⟩
    let g : ℝ → ℝ := fun s ↦ p.reward i k + reducedSuffixAux p i θ rem s
    let h : ℝ → ℝ := fun s ↦ lockReward p i k.1 + barUpsilonAux p i rem s
    have hgh_eq : ∀ _ : ℝ, p.reward i k = lockReward p i k.1 :=
      fun _ ↦ (lockReward_of_lt p i hk).symm
    have hg_cont : ContinuousOn g (Set.Icc 0 p.horizon) := continuousOn_const.add ih'.1
    have hprops := barUpsilonAux_props hp i rem
    have hh_cont : ContinuousOn h (Set.Icc 0 p.horizon) := continuousOn_const.add hprops.2.2.1
    have hh_anti : AntitoneOn h (Set.Icc 0 p.horizon) :=
      fun x hx y hy hxy ↦ add_le_add le_rfl (hprops.2.1 hx hy hxy)
    have hcont_succ : ContinuousOn (reducedSuffixAux p i θ (rem + 1)) (Set.Icc 0 p.horizon) :=
      (continuousOn_reducedStageIntegral (hθ k) hg_cont).congr fun t _ ↦ by
        rw [reducedSuffixAux_succ, dite_eq_left hk]
    refine ⟨hcont_succ, fun t ht ↦ ?_, fun hopt t ht ↦ ?_⟩
    · rw [reducedSuffixAux_succ, dite_eq_left hk, barUpsilonAux_succ]
      calc reducedStageIntegral g p.tradeoff (p.maxRate i) t (θ k)
          ≤ reducedStageIntegral h p.tradeoff (p.maxRate i) t (θ k) :=
            reducedStageIntegral_mono_integrand ht.1 (hθ k).2 (hp.maxRate_pos i).le
              hg_cont hh_cont fun s hs ↦ by
                dsimp only [g, h]; rw [hgh_eq s]; exact add_le_add le_rfl (ih'.2.1 s hs)
        _ ≤ closedFormReducedValue h p.tradeoff (p.maxRate i) p.horizon t :=
            reducedStageIntegral_le_closedFormReducedValue ht.1 ht.2 (hθ k).2
              (hp.maxRate_pos i).le hh_cont hh_anti
    · have hk1 : 1 ≤ k.1 := by dsimp only [k]; omega
      rw [reducedSuffixAux_succ, dite_eq_left hk, barUpsilonAux_succ]
      dsimp only
      change reducedStageIntegral g p.tradeoff (p.maxRate i) t (θ k) =
        closedFormReducedValue h p.tradeoff (p.maxRate i) p.horizon t
      rw [hopt k hk1]
      have hcongr : reducedStageIntegral g p.tradeoff (p.maxRate i) t (thetaOptPost p i k.1) =
          reducedStageIntegral h p.tradeoff (p.maxRate i) t (thetaOptPost p i k.1) := by
        rw [reducedStageIntegral_def, reducedStageIntegral_def]
        split_ifs with hlt
        · refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [Set.uIcc_of_le hlt.le] at hs
          have hs_mem : s ∈ Set.Icc 0 p.horizon :=
            ⟨ht.1.trans hs.1, hs.2.trans (thetaOptPost_mem_Icc hp i k.1).2⟩
          dsimp only [g, h]
          rw [hgh_eq s, ih'.2.2 hopt s hs_mem]
        · rfl
      have hth_eq : thetaOptPost p i k.1 = optimalStageThreshold h p.tradeoff p.horizon := by
        dsimp only [thetaOptPost, barUpsilon, h]
        have hsub : p.numLocks - (k.1 + 1) = rem := by dsimp only [k]; omega
        rw [hsub]
      rw [hcongr, hth_eq]
      exact reducedStageIntegral_optimalStageThreshold ht.1 ht.2 (hp.maxRate_pos i).le hh_cont

/-- Post-lock-1 continuation value attainment: for every $t \in [0, T]$, the backward-recursive
value `barUpsilon p i 1 t` ($\bar{\Upsilon}_2^i(t)$ in 1-indexed notation) equals the supremum
`upsilonOptimal p i t` ($\Upsilon_2^{i*}(t)$) and is attained by the backward optimal thresholds
`thetaOptPost p i k.1` ($1 \le k < M$). -/
theorem Thm_Upsilon_two_part2 {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) {t : ℝ} (ht : t ∈ Set.Icc 0 p.horizon) :
    upsilonOptimal p i t = barUpsilon p i 1 t := by
  have hrem : p.numLocks - 1 < p.numLocks := by have := hp.numLocks_pos; omega
  let θ_opt : Fin p.numLocks → ℝ := fun k ↦ thetaOptPost p i k.1
  have hθ_opt_mem : θ_opt ∈ reducedStrategySet p i := fun k ↦ thetaOptPost_mem_Icc hp i k.1
  have hθ_opt_val : reducedSuffixAux p i θ_opt (p.numLocks - 1) t = barUpsilon p i 1 t :=
    (reducedSuffixAux_props hp i hθ_opt_mem hrem).2.2 (fun _ _ ↦ rfl) t ht
  rw [upsilonOptimal_def]
  apply le_antisymm
  · refine csSup_le ⟨barUpsilon p i 1 t, ⟨θ_opt, hθ_opt_mem, hθ_opt_val.symm⟩⟩ ?_
    rintro r ⟨θ, hθ, rfl⟩
    exact (reducedSuffixAux_props hp i hθ hrem).2.1 t ht
  · refine le_csSup ⟨barUpsilon p i 1 t, ?_⟩ ⟨θ_opt, hθ_opt_mem, hθ_opt_val.symm⟩
    rintro r ⟨θ, hθ, rfl⟩
    exact (reducedSuffixAux_props hp i hθ hrem).2.1 t ht

private lemma reducedStageIntegral_eq_closedForm_imp_eq {h : ℝ → ℝ} {ν β T s θ₀ : ℝ}
    (hs0 : 0 ≤ s) (hθ₀ : θ₀ ∈ Set.Icc 0 T) (hβ : 0 < β)
    (hh_cont : ContinuousOn h (Set.Icc 0 T)) (hh_anti : AntitoneOn h (Set.Icc 0 T))
    (hs_lt : s < optimalStageThreshold h ν T)
    (hpos_th : 0 < optimalStageThreshold h ν T)
    (hflat : ∀ u ∈ Set.Ioo (optimalStageThreshold h ν T) θ₀, h u = ν → False)
    (heq : reducedStageIntegral h ν β s θ₀ = closedFormReducedValue h ν β T s) :
    θ₀ = optimalStageThreshold h ν T := by
  set θ_star := optimalStageThreshold h ν T
  have hT0 : 0 ≤ T := hθ₀.1.trans hθ₀.2
  have hθ_starT : θ_star ≤ T := (optimalStageThreshold_mem_Icc hT0).2
  rcases lt_trichotomy θ₀ θ_star with hlt | rfl | hgt
  · exfalso
    have hpos_s : 0 < closedFormReducedValue h ν β T s := by
      have h0 := closedFormReducedValue_of_le (h := h) (ν := ν) (β := β) (T := T) (le_refl θ_star)
      rw [← h0]
      exact closedFormReducedValue_strictAntiOn hT0 hβ hh_cont hh_anti
        ⟨hs0, hs_lt.le⟩ ⟨hpos_th.le, le_rfl⟩ hs_lt
    rcases le_or_gt θ₀ s with hle_s | hgt_s
    · rw [reducedStageIntegral_of_le hle_s] at heq
      linarith
    · have hpos_θ₀ : 0 < closedFormReducedValue h ν β T θ₀ := by
        have h0 := closedFormReducedValue_of_le (h := h) (ν := ν) (β := β) (T := T) (le_refl θ_star)
        rw [← h0]
        exact closedFormReducedValue_strictAntiOn hT0 hβ hh_cont hh_anti
          ⟨hθ₀.1, hlt.le⟩ ⟨hpos_th.le, le_rfl⟩ hlt
      have hint_sub : IntervalIntegrable (fun u ↦ (h u - ν) * β * Real.exp (-β * (u - s)))
          volume s θ₀ := by
        refine (((hh_cont.mono (Set.Icc_subset_Icc hs0 (hlt.le.trans hθ_starT))).sub
          continuousOn_const).mul continuousOn_const |>.mul ?_).intervalIntegrable_of_Icc hgt_s.le
        exact Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
      have hint_tail : IntervalIntegrable (fun u ↦ (h u - ν) * β * Real.exp (-β * (u - s)))
          volume θ₀ θ_star := by
        refine (((hh_cont.mono (Set.Icc_subset_Icc hθ₀.1 hθ_starT)).sub
          continuousOn_const).mul continuousOn_const |>.mul ?_).intervalIntegrable_of_Icc hlt.le
        exact Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_sub hint_tail
      have hcf_s : closedFormReducedValue h ν β T s =
          ∫ u in s..θ_star, (h u - ν) * β * Real.exp (-β * (u - s)) := by
        rw [closedFormReducedValue_def, ite_eq_left hs_lt, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        have hexp : Real.exp (-β * (u - s)) = Real.exp (β * s) * Real.exp (-β * u) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      have hcf_θ₀ : closedFormReducedValue h ν β T θ₀ =
          ∫ u in θ₀..θ_star, (h u - ν) * β * Real.exp (-β * (u - θ₀)) := by
        rw [closedFormReducedValue_def, ite_eq_left hlt, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        have hexp : Real.exp (-β * (u - θ₀)) = Real.exp (β * θ₀) * Real.exp (-β * u) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      have htail_eq : (∫ u in θ₀..θ_star, (h u - ν) * β * Real.exp (-β * (u - s))) =
          Real.exp (-β * (θ₀ - s)) * closedFormReducedValue h ν β T θ₀ := by
        rw [hcf_θ₀, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        have hexp : Real.exp (-β * (u - s)) =
            Real.exp (-β * (θ₀ - s)) * Real.exp (-β * (u - θ₀)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      rw [reducedStageIntegral_def, ite_eq_left hgt_s, hcf_s, ← hsplit, htail_eq] at heq
      have hmul_pos : 0 < Real.exp (-β * (θ₀ - s)) * closedFormReducedValue h ν β T θ₀ :=
        mul_pos (Real.exp_pos _) hpos_θ₀
      linarith
  · rfl
  · exfalso
    have hθ_starT' : θ_star < T := hgt.trans_le hθ₀.2
    have h_at_θ_star : h θ_star = ν :=
      eq_of_pos_of_lt_optimalStageThreshold hT0 hh_cont hpos_th hθ_starT'
    have hcf_s : closedFormReducedValue h ν β T s =
        ∫ u in s..θ_star, (h u - ν) * β * Real.exp (-β * (u - s)) := by
      rw [closedFormReducedValue_def, ite_eq_left hs_lt, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have hexp : Real.exp (-β * (u - s)) = Real.exp (β * s) * Real.exp (-β * u) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    have hint1 : IntervalIntegrable (fun u ↦ (h u - ν) * β * Real.exp (-β * (u - s)))
        volume s θ_star := by
      refine (((hh_cont.mono (Set.Icc_subset_Icc hs0 hθ_starT)).sub
        continuousOn_const).mul continuousOn_const |>.mul ?_).intervalIntegrable_of_Icc hs_lt.le
      exact Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have hint2 : IntervalIntegrable (fun u ↦ (h u - ν) * β * Real.exp (-β * (u - s)))
        volume θ_star θ₀ := by
      refine (((hh_cont.mono (Set.Icc_subset_Icc hpos_th.le hθ₀.2)).sub
        continuousOn_const).mul continuousOn_const |>.mul ?_).intervalIntegrable_of_Icc hgt.le
      exact Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    rw [reducedStageIntegral_def, ite_eq_left (hs_lt.trans hgt), hcf_s, ← hsplit] at heq
    have hint_zero : ∫ u in θ_star..θ₀, (h u - ν) * β * Real.exp (-β * (u - s)) = 0 := by linarith
    have hneg_zero : ∫ u in θ_star..θ₀, (ν - h u) * β * Real.exp (-β * (u - s)) = 0 := by
      have hcongr : (∫ u in θ_star..θ₀, (ν - h u) * β * Real.exp (-β * (u - s))) =
          -(∫ u in θ_star..θ₀, (h u - ν) * β * Real.exp (-β * (u - s))) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun u _ ↦ by ring
      rw [hcongr, hint_zero, neg_zero]
    rw [intervalIntegral.integral_of_le hgt.le] at hneg_zero
    have hcont_pos : ContinuousOn (fun u ↦ (ν - h u) * β * Real.exp (-β * (u - s)))
        (Set.Icc θ_star θ₀) := by
      refine (((continuousOn_const.sub (hh_cont.mono (Set.Icc_subset_Icc hpos_th.le hθ₀.2))).mul
        continuousOn_const).mul ?_)
      exact Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have hnonneg : ∀ u ∈ Set.Icc θ_star θ₀, 0 ≤ (ν - h u) * β * Real.exp (-β * (u - s)) := by
      intro u hu
      have hhu : h u ≤ ν := by
        rw [← h_at_θ_star]
        exact hh_anti (optimalStageThreshold_mem_Icc hT0)
          ⟨hpos_th.le.trans hu.1, hu.2.trans hθ₀.2⟩ hu.1
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hhu) hβ.le) (Real.exp_pos _).le
    have hzero_on := (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
        hnonneg u (Set.Ioc_subset_Icc_self hu))
      (hcont_pos.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)).mp hneg_zero
    have hne_bot : (ae (volume.restrict (Set.Ioo θ_star θ₀))).NeBot := by
      rw [ae_neBot]
      simp [Real.volume_Ioo, hgt]
    have hae_sub : ∀ᵐ u ∂volume.restrict (Set.Ioo θ_star θ₀),
        (ν - h u) * β * Real.exp (-β * (u - s)) = 0 :=
      ae_mono (Measure.restrict_mono Set.Ioo_subset_Ioc_self le_rfl) hzero_on
    obtain ⟨u, hu_zero, hu_mem⟩ := (hae_sub.and (ae_restrict_mem measurableSet_Ioo)).exists
    have hsub_zero : ν - h u = 0 := by
      rcases mul_eq_zero.mp hu_zero with h1 | h2
      · rcases mul_eq_zero.mp h1 with h1a | h1b
        · exact h1a
        · exact absurd h1b hβ.ne'
      · exact absurd h2 (Real.exp_ne_zero _)
    exact hflat u hu_mem (by linarith)

/-- Post-lock-1 optimizer uniqueness: under the non-degeneracy condition `t < thetaOptPost p i k`
and `lockReward p i k ≠ p.tradeoff` for every 0-indexed post-lock-1 stage `1 ≤ k < p.numLocks`
(with `0 ≤ t`), any feasible threshold vector attaining `barUpsilon p i 1 t` coincides with
`thetaOptPost p i k.1` on all coordinates `1 ≤ k.1`. -/
theorem Thm_Upsilon_two_unique {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) {t : ℝ} (ht0 : 0 ≤ t)
    (hnd : ∀ k : ℕ, 1 ≤ k → k < p.numLocks →
      t < thetaOptPost p i k ∧ lockReward p i k ≠ p.tradeoff)
    {θ : Fin p.numLocks → ℝ} (hθ : θ ∈ reducedStrategySet p i)
    (heq : reducedSuffixAux p i θ (p.numLocks - 1) t = barUpsilon p i 1 t) :
    ∀ k : Fin p.numLocks, 1 ≤ k.1 → θ k = thetaOptPost p i k.1 := by
  have hgen : ∀ (rem : ℕ) (hrem : rem < p.numLocks),
      reducedSuffixAux p i θ rem t = barUpsilonAux p i rem t →
      ∀ k : Fin p.numLocks, p.numLocks - rem ≤ k.1 → θ k = thetaOptPost p i k.1 := by
    intro rem
    induction rem with
    | zero =>
      intro _ _ k hk
      omega
    | succ rem ih =>
      intro hrem heq_t
      have hrem' : rem < p.numLocks := Nat.lt_of_succ_lt hrem
      set k₀ : ℕ := p.numLocks - (rem + 1)
      have hk₀_lt : k₀ < p.numLocks := by dsimp only [k₀]; omega
      set kf : Fin p.numLocks := ⟨k₀, hk₀_lt⟩
      let g : ℝ → ℝ := fun u ↦ p.reward i kf + reducedSuffixAux p i θ rem u
      let h : ℝ → ℝ := fun u ↦ lockReward p i k₀ + barUpsilonAux p i rem u
      have hgh_eq : ∀ _ : ℝ, p.reward i kf = lockReward p i k₀ :=
        fun _ ↦ (lockReward_of_lt p i hk₀_lt).symm
      have hg_cont : ContinuousOn g (Set.Icc 0 p.horizon) :=
        continuousOn_const.add (reducedSuffixAux_props hp i hθ hrem').1
      have hprops := barUpsilonAux_props hp i rem
      have hh_cont : ContinuousOn h (Set.Icc 0 p.horizon) := continuousOn_const.add hprops.2.2.1
      have hh_anti : AntitoneOn h (Set.Icc 0 p.horizon) :=
        fun x hx y hy hxy ↦ add_le_add le_rfl (hprops.2.1 hx hy hxy)
      have hth_eq : optimalStageThreshold h p.tradeoff p.horizon = thetaOptPost p i k₀ := by
        dsimp only [thetaOptPost, barUpsilon]
        have hsub : p.numLocks - (k₀ + 1) = rem := by dsimp only [k₀]; omega
        rw [hsub]
      intro k hk
      by_cases hk1 : 1 ≤ k.1
      · have hnd_k₀ := hnd k₀ (by dsimp only [k₀] at hk1 ⊢; omega) hk₀_lt
        have htT : t ≤ p.horizon := hnd_k₀.1.le.trans (thetaOptPost_mem_Icc hp i k₀).2
        have hle1 : reducedStageIntegral g p.tradeoff (p.maxRate i) t (θ kf) ≤
            reducedStageIntegral h p.tradeoff (p.maxRate i) t (θ kf) :=
          reducedStageIntegral_mono_integrand ht0 (hθ kf).2 (hp.maxRate_pos i).le
            hg_cont hh_cont fun u hu ↦ by
              dsimp only [g, h]; rw [hgh_eq u]
              exact add_le_add le_rfl ((reducedSuffixAux_props hp i hθ hrem').2.1 u hu)
        have hle2 : reducedStageIntegral h p.tradeoff (p.maxRate i) t (θ kf) ≤
            closedFormReducedValue h p.tradeoff (p.maxRate i) p.horizon t :=
          reducedStageIntegral_le_closedFormReducedValue ht0 htT (hθ kf).2
            (hp.maxRate_pos i).le hh_cont hh_anti
        rw [reducedSuffixAux_succ, dite_eq_left hk₀_lt, barUpsilonAux_succ] at heq_t
        dsimp only at heq_t
        change reducedStageIntegral g p.tradeoff (p.maxRate i) t (θ kf) =
          closedFormReducedValue h p.tradeoff (p.maxRate i) p.horizon t at heq_t
        have heq1 : reducedStageIntegral g p.tradeoff (p.maxRate i) t (θ kf) =
            reducedStageIntegral h p.tradeoff (p.maxRate i) t (θ kf) := by linarith
        have heq2 : reducedStageIntegral h p.tradeoff (p.maxRate i) t (θ kf) =
            closedFormReducedValue h p.tradeoff (p.maxRate i) p.horizon t := by linarith
        have hflat : ∀ u ∈ Set.Ioo (optimalStageThreshold h p.tradeoff p.horizon) (θ kf),
            h u = p.tradeoff → False := by
          rw [hth_eq]
          intro u hu hhu
          have h_at_θ_star : h (thetaOptPost p i k₀) = p.tradeoff := by
            rw [← hth_eq]
            exact eq_of_pos_of_lt_optimalStageThreshold hp.horizon_nonneg hh_cont
              (by rw [hth_eq]; exact ht0.trans_lt hnd_k₀.1)
              (by rw [hth_eq]; exact (hu.1.trans hu.2).trans_le (hθ kf).2)
          cases rem with
          | zero =>
            dsimp only [h] at hhu
            rw [barUpsilonAux_zero, add_zero] at hhu
            exact hnd_k₀.2 hhu
          | succ rem' =>
            have hprops' := (barUpsilonAux_props hp i rem').2.2.2 (k₀ + 1)
              (Nat.lt_of_succ_lt hrem') (by dsimp only [k₀]; omega)
            by_cases hlt_th : thetaOptPost p i k₀ < thetaOptPost p i (k₀ + 1)
            · set w := min u (thetaOptPost p i (k₀ + 1))
              have hθ_star_w : thetaOptPost p i k₀ < w := lt_min hu.1 hlt_th
              have hw_mem : w ∈ Set.Icc 0 (thetaOptPost p i (k₀ + 1)) :=
                ⟨(thetaOptPost_mem_Icc hp i k₀).1.trans hθ_star_w.le, min_le_right _ _⟩
              have hθ_star_mem : thetaOptPost p i k₀ ∈ Set.Icc 0 (thetaOptPost p i (k₀ + 1)) :=
                ⟨(thetaOptPost_mem_Icc hp i k₀).1, hlt_th.le⟩
              have hstrict := hprops'.1 hθ_star_mem hw_mem hθ_star_w
              have hwu : barUpsilonAux p i (rem' + 1) u ≤ barUpsilonAux p i (rem' + 1) w :=
                (barUpsilonAux_props hp i (rem' + 1)).2.1
                  ⟨hw_mem.1, hw_mem.2.trans (thetaOptPost_mem_Icc hp i (k₀ + 1)).2⟩
                  ⟨(thetaOptPost_mem_Icc hp i k₀).1.trans hu.1.le, hu.2.le.trans (hθ kf).2⟩
                  (min_le_left _ _)
              dsimp only [h] at hhu h_at_θ_star
              linarith
            · push Not at hlt_th
              have hu_mem : u ∈ Set.Icc (thetaOptPost p i (k₀ + 1)) p.horizon :=
                ⟨hlt_th.trans hu.1.le, hu.2.le.trans (hθ kf).2⟩
              have hbar0 : barUpsilonAux p i (rem' + 1) u = 0 := hprops'.2 u hu_mem
              dsimp only [h] at hhu
              rw [hbar0, add_zero] at hhu
              exact hnd_k₀.2 hhu
        have hkf_eq : θ kf = thetaOptPost p i k₀ := by
          rw [← hth_eq]
          exact reducedStageIntegral_eq_closedForm_imp_eq ht0 (hθ kf) (hp.maxRate_pos i)
            hh_cont hh_anti (by rw [hth_eq]; exact hnd_k₀.1)
            (by rw [hth_eq]; exact ht0.trans_lt hnd_k₀.1) hflat heq2
        by_cases hkk₀ : k = kf
        · subst hkk₀; exact hkf_eq
        · have hk_gt : p.numLocks - rem ≤ k.1 := by
            have hne : k.1 ≠ kf.1 := fun hne ↦ hkk₀ (Fin.ext hne)
            dsimp only [kf, k₀] at hk hne; omega
          have hrem_eq : reducedSuffixAux p i θ rem t = barUpsilonAux p i rem t := by
            rw [hkf_eq] at heq1
            have hθ_starT : thetaOptPost p i k₀ ≤ p.horizon := (thetaOptPost_mem_Icc hp i k₀).2
            have hint_diff : ∫ u in t..thetaOptPost p i k₀,
                (h u - g u) * p.maxRate i * Real.exp (-p.maxRate i * (u - t)) = 0 := by
              have hsub_int : (∫ u in t..thetaOptPost p i k₀,
                    (h u - g u) * p.maxRate i * Real.exp (-p.maxRate i * (u - t))) =
                  reducedStageIntegral h p.tradeoff (p.maxRate i) t (thetaOptPost p i k₀) -
                    reducedStageIntegral g p.tradeoff (p.maxRate i) t (thetaOptPost p i k₀) := by
                rw [reducedStageIntegral_def, reducedStageIntegral_def, ite_eq_left hnd_k₀.1,
                  ite_eq_left hnd_k₀.1, ← intervalIntegral.integral_sub]
                · refine intervalIntegral.integral_congr fun u _ ↦ by ring
                · refine (((hh_cont.mono (Set.Icc_subset_Icc ht0 hθ_starT)).sub
                    continuousOn_const).mul continuousOn_const |>.mul ?_
                    ).intervalIntegrable_of_Icc hnd_k₀.1.le
                  exact Real.continuous_exp.comp_continuousOn
                    (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
                · refine (((hg_cont.mono (Set.Icc_subset_Icc ht0 hθ_starT)).sub
                    continuousOn_const).mul continuousOn_const |>.mul ?_
                    ).intervalIntegrable_of_Icc hnd_k₀.1.le
                  exact Real.continuous_exp.comp_continuousOn
                    (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
              linarith
            have hcont_diff : ContinuousOn (fun u ↦
                (h u - g u) * p.maxRate i * Real.exp (-p.maxRate i * (u - t)))
                (Set.Icc t (thetaOptPost p i k₀)) := by
              refine ((((hh_cont.mono (Set.Icc_subset_Icc ht0 hθ_starT)).sub
                (hg_cont.mono (Set.Icc_subset_Icc ht0 hθ_starT))).mul continuousOn_const).mul ?_)
              exact Real.continuous_exp.comp_continuousOn
                (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
            have hnonneg_diff : ∀ u ∈ Set.Icc t (thetaOptPost p i k₀),
                0 ≤ (h u - g u) * p.maxRate i * Real.exp (-p.maxRate i * (u - t)) := by
              intro u hu
              have hu_mem : u ∈ Set.Icc 0 p.horizon := ⟨ht0.trans hu.1, hu.2.trans hθ_starT⟩
              have hle_u : g u ≤ h u := by
                dsimp only [g, h]; rw [hgh_eq u]
                exact add_le_add le_rfl ((reducedSuffixAux_props hp i hθ hrem').2.1 u hu_mem)
              exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hle_u) (hp.maxRate_pos i).le)
                (Real.exp_pos _).le
            by_contra hne_t
            have hgt_t : g t < h t := lt_of_le_of_ne
              ((reducedSuffixAux_props hp i hθ hrem').2.1 t ⟨ht0, htT⟩ |> fun hle ↦ by
                dsimp only [g, h]; rw [hgh_eq t]; exact add_le_add le_rfl hle)
              (by dsimp only [g, h]; rw [hgh_eq t]; intro heq_add; exact hne_t (by linarith))
            have hpos_t : 0 < (h t - g t) * p.maxRate i * Real.exp (-p.maxRate i * (t - t)) :=
              mul_pos (mul_pos (sub_pos.mpr hgt_t) (hp.maxRate_pos i)) (Real.exp_pos _)
            set val_t := (h t - g t) * p.maxRate i * Real.exp (-p.maxRate i * (t - t))
            have hε_pos : 0 < val_t / 2 := half_pos hpos_t
            have ht_mem_Icc : t ∈ Set.Icc t (thetaOptPost p i k₀) := ⟨le_rfl, hnd_k₀.1.le⟩
            obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
              Metric.continuousOn_iff.mp hcont_diff t ht_mem_Icc (val_t / 2) hε_pos
            set r := min (t + δ / 2) (thetaOptPost p i k₀)
            have htr : t < r := lt_min (by linarith) hnd_k₀.1
            have hr_le : r ≤ thetaOptPost p i k₀ := min_le_right _ _
            have hint1 : IntervalIntegrable
                (fun u ↦ (h u - g u) * p.maxRate i * Real.exp (-p.maxRate i * (u - t)))
                volume t r :=
              (hcont_diff.mono (Set.Icc_subset_Icc_right hr_le)).intervalIntegrable_of_Icc htr.le
            have hint2 : IntervalIntegrable
                (fun u ↦ (h u - g u) * p.maxRate i * Real.exp (-p.maxRate i * (u - t)))
                volume r (thetaOptPost p i k₀) :=
              (hcont_diff.mono (Set.Icc_subset_Icc_left htr.le)).intervalIntegrable_of_Icc hr_le
            have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
            have hpos1 : (val_t / 2) * (r - t) ≤ ∫ u in t..r,
                (h u - g u) * p.maxRate i * Real.exp (-p.maxRate i * (u - t)) := by
              have hconst : (val_t / 2) * (r - t) = ∫ _ in t..r, (val_t / 2) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]; ring
              rw [hconst]
              refine intervalIntegral.integral_mono_on htr.le intervalIntegrable_const hint1
                fun u hu ↦ ?_
              have hu_Icc : u ∈ Set.Icc t (thetaOptPost p i k₀) := ⟨hu.1, hu.2.trans hr_le⟩
              have hdist : dist u t < δ := by
                rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
                have hur : u ≤ t + δ / 2 := hu.2.trans (min_le_left _ _)
                linarith
              have hball := hδ_ball u hu_Icc hdist
              rw [Real.dist_eq] at hball
              linarith [(abs_lt.mp hball).1]
            have hnn2 : 0 ≤ ∫ u in r..thetaOptPost p i k₀,
                (h u - g u) * p.maxRate i * Real.exp (-p.maxRate i * (u - t)) :=
              intervalIntegral.integral_nonneg hr_le fun u hu ↦
                hnonneg_diff u ⟨htr.le.trans hu.1, hu.2⟩
            have hprod_pos : 0 < (val_t / 2) * (r - t) := mul_pos hε_pos (sub_pos.mpr htr)
            linarith
          exact ih hrem' hrem_eq k hk_gt
      · omega
  intro k hk1
  have hrem : p.numLocks - 1 < p.numLocks := by have := hp.numLocks_pos; omega
  exact hgen (p.numLocks - 1) hrem heq k (by omega)

/-! ### One-Dimensional Payoff Reduction and Attainment -/

private lemma dpWeight_zero_mtStrategy_eq {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) {θ : Fin p.numPlayers → Fin p.numLocks → ℝ}
    (hθ : ∀ m, θ m ∈ reducedStrategySet p m) {t : ℝ} (ht : t ∈ Set.Icc 0 p.horizon) :
    dpWeight p i 0 (fun m ↦ mtStrategy p m (θ m)) t =
      (p.reward i ⟨0, hp.numLocks_pos⟩ + upsilonOptimal p i t) *
        Real.exp (-∑ m ∈ Finset.univ.erase i,
          p.maxRate m * min t (θ m ⟨0, hp.numLocks_pos⟩)) := by
  let π := fun m ↦ mtStrategy p m (θ m)
  have hrem : p.numLocks - 1 < p.numLocks := by have := hp.numLocks_pos; omega
  rw [dpWeight_def, lockReward_of_lt p i hp.numLocks_pos,
    dpValueFun_true_of_mem i 1 ht π,
    ← barUpsilon_eq_dpStageValue hp i π hrem ht.1, ← barUpsilon_def,
    ← Thm_Upsilon_two_part2 hp i ht,
    opponentSurvival_mtStrategy hp i θ (fun m k ↦ (hθ m k).1) ht.1]

private lemma suffix_dp_bellman_mtStrategy {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) {θ : Fin p.numPlayers → Fin p.numLocks → ℝ}
    (hθ : ∀ m, θ m ∈ reducedStrategySet p m) :
    let π := fun m ↦ mtStrategy p m (θ m)
    (∑ k ∈ Finset.Ico 1 p.numLocks,
        if hk : k < p.numLocks then
          ∫ ω, realizedStagePayoff p i ⟨k, hk⟩ π ω ∂(gameMeasure p.numPlayers p.numLocks)
        else 0) ≤
      (∫ ω, dpValueFun p i 1 (decisionStateProcess p i π 1 ω) π
        ∂(gameMeasure p.numPlayers p.numLocks)) ∧
    ((∀ k : Fin p.numLocks, 1 ≤ k.1 → θ i k = thetaOptPost p i k.1) →
      (∑ k ∈ Finset.Ico 1 p.numLocks,
          if hk : k < p.numLocks then
            ∫ ω, realizedStagePayoff p i ⟨k, hk⟩ π ω ∂(gameMeasure p.numPlayers p.numLocks)
          else 0) =
        ∫ ω, dpValueFun p i 1 (decisionStateProcess p i π 1 ω) π
          ∂(gameMeasure p.numPlayers p.numLocks)) := by
  intro π
  have hπ : ∀ m, IsAdmissibleStrategy p m (π m) :=
    fun m ↦ IsMTStrategy.isAdmissibleStrategy hp ⟨θ m, hθ m, rfl⟩
  have hσ : IsAdmissibleStrategy p i (π i) := hπ i
  have hupd : Function.update π i (π i) = π := Function.update_eq_self i π
  have _ : IsProbabilityMeasure (gameMeasure p.numPlayers p.numLocks) :=
    instIsProbabilityMeasureGameMeasure p.numPlayers p.numLocks
  have hrec : ∀ (n : ℕ) (hn : n + 1 ≤ p.numLocks),
      (∑ k ∈ Finset.Ico 1 (n + 1),
          if hk : k < p.numLocks then
            ∫ ω, realizedStagePayoff p i ⟨k, hk⟩ π ω ∂(gameMeasure p.numPlayers p.numLocks)
          else 0) +
        (∫ ω, dpValueFun p i (n + 1) (decisionStateProcess p i π (n + 1) ω) π
          ∂(gameMeasure p.numPlayers p.numLocks)) ≤
        (∫ ω, dpValueFun p i 1 (decisionStateProcess p i π 1 ω) π
          ∂(gameMeasure p.numPlayers p.numLocks)) ∧
      ((∀ k : Fin p.numLocks, 1 ≤ k.1 → θ i k = thetaOptPost p i k.1) →
        (∑ k ∈ Finset.Ico 1 (n + 1),
            if hk : k < p.numLocks then
              ∫ ω, realizedStagePayoff p i ⟨k, hk⟩ π ω ∂(gameMeasure p.numPlayers p.numLocks)
            else 0) +
          (∫ ω, dpValueFun p i (n + 1) (decisionStateProcess p i π (n + 1) ω) π
            ∂(gameMeasure p.numPlayers p.numLocks)) =
          ∫ ω, dpValueFun p i 1 (decisionStateProcess p i π 1 ω) π
            ∂(gameMeasure p.numPlayers p.numLocks)) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [zero_add, Finset.Ico_self, Finset.sum_empty, zero_add]
      exact ⟨le_rfl, fun _ ↦ rfl⟩
    | succ m ih =>
      intro hn
      have hm_lt : m + 1 < p.numLocks := by omega
      have ih' := ih (by omega)
      have hstep := single_stage_dp_bellman_succ hp i m hm_lt hπ hσ
      rw [hupd] at hstep
      dsimp only at hstep
      have hint_pay : Integrable (realizedStagePayoff p i ⟨m + 1, hm_lt⟩ π)
          (gameMeasure p.numPlayers p.numLocks) := by
        have h := measurable_and_bound_realizedStagePayoff hp i ⟨m + 1, hm_lt⟩ hπ
        exact Integrable.of_bound h.1.aestronglyMeasurable _ (ae_of_all _ h.2)
      have hint_dp : Integrable (fun ω ↦ dpValueFun p i (m + 2)
          (decisionStateProcess p i π (m + 2) ω) π)
          (gameMeasure p.numPlayers p.numLocks) := by
        obtain ⟨hm, B, hB⟩ := measurable_and_bound_dpValueProcess hp i hπ hπ (m + 2)
        exact Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ hB)
      rw [integral_add hint_pay hint_dp] at hstep
      have hsum_step : (∑ k ∈ Finset.Ico 1 (m + 1 + 1),
          if hk : k < p.numLocks then
            ∫ ω, realizedStagePayoff p i ⟨k, hk⟩ π ω ∂(gameMeasure p.numPlayers p.numLocks)
          else 0) =
          (∑ k ∈ Finset.Ico 1 (m + 1),
            if hk : k < p.numLocks then
              ∫ ω, realizedStagePayoff p i ⟨k, hk⟩ π ω ∂(gameMeasure p.numPlayers p.numLocks)
            else 0) +
          ∫ ω, realizedStagePayoff p i ⟨m + 1, hm_lt⟩ π ω
            ∂(gameMeasure p.numPlayers p.numLocks) := by
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), dite_eq_left hm_lt]
      rw [hsum_step]
      refine ⟨by linarith [hstep.1, ih'.1], fun hpost ↦ ?_⟩
      have hopt_m : ∀ s ∈ Set.Icc 0 p.horizon,
          IsOptimalStageControl (dpWeight p i (m + 1) π) p.tradeoff (p.maxRate i) s p.horizon 0
            (π i ⟨m + 1, hm_lt⟩ ⟨true, s⟩) := by
        intro s hs
        have hth_eq : optimalStageThreshold (dpWeight p i (m + 1) π) p.tradeoff p.horizon =
            thetaOptPost p i (m + 1) := by
          dsimp only [thetaOptPost, barUpsilon]
          refine optimalStageThreshold_congr fun u hu ↦ ?_
          have hrem : p.numLocks - (m + 1 + 1) < p.numLocks := by omega
          rw [dpWeight_def, opponentSurvival_succ p i m π u, mul_one,
            dpValueFun_true_of_mem i (m + 1 + 1) hu π,
            ← barUpsilon_eq_dpStageValue hp i π hrem hu.1]
        have hpost_m := hpost ⟨m + 1, hm_lt⟩ (by dsimp only; omega)
        dsimp only [π]
        rw [mtStrategy_apply, ite_eq_left rfl, hpost_m, ← hth_eq]
        exact isOptimalStageControl_thresholdControl hs.1 hs.2 (hp.maxRate_pos i).le
          (continuousOn_dpWeight hp i (m + 1) hπ) (antitoneOn_dpWeight hp i (m + 1) hπ) 0
      linarith [hstep.2 hopt_m, ih'.2 hpost]
  have hfull := hrec (p.numLocks - 1) (by have := hp.numLocks_pos; omega)
  have htop : p.numLocks - 1 + 1 = p.numLocks := by have := hp.numLocks_pos; omega
  rw [htop] at hfull
  simp only [dpValueFun_of_ge p i le_rfl, integral_zero, add_zero] at hfull
  exact hfull

private lemma stage0_plus_dp1_eq_reducedOneDimPayoff {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers)
    {θ : Fin p.numPlayers → Fin p.numLocks → ℝ}
    (hθ : ∀ m, θ m ∈ reducedStrategySet p m) :
    let π := fun m ↦ mtStrategy p m (θ m)
    (∫ ω, realizedStagePayoff p i ⟨0, hp.numLocks_pos⟩ π ω
        ∂(gameMeasure p.numPlayers p.numLocks)) +
      (∫ ω, dpValueFun p i 1 (decisionStateProcess p i π 1 ω) π
        ∂(gameMeasure p.numPlayers p.numLocks)) =
      reducedOneDimPayoff p i (θ i ⟨0, hp.numLocks_pos⟩)
        (fun m ↦ θ m ⟨0, hp.numLocks_pos⟩) := by
  intro π
  have _ : IsProbabilityMeasure (gameMeasure p.numPlayers p.numLocks) :=
    instIsProbabilityMeasureGameMeasure p.numPlayers p.numLocks
  have hπ : ∀ m, IsAdmissibleStrategy p m (π m) :=
    fun m ↦ IsMTStrategy.isAdmissibleStrategy hp ⟨θ m, hθ m, rfl⟩
  have hint0 : Integrable (realizedStagePayoff p i ⟨0, hp.numLocks_pos⟩ π)
      (gameMeasure p.numPlayers p.numLocks) := by
    have h := measurable_and_bound_realizedStagePayoff hp i ⟨0, hp.numLocks_pos⟩ hπ
    exact Integrable.of_bound h.1.aestronglyMeasurable _ (ae_of_all _ h.2)
  have hint1 : Integrable (fun ω ↦ dpValueFun p i 1 (decisionStateProcess p i π 1 ω) π)
      (gameMeasure p.numPlayers p.numLocks) := by
    obtain ⟨hm, B, hB⟩ := measurable_and_bound_dpValueProcess hp i hπ hπ 1
    exact Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ hB)
  have hbell := stage_zero_bellman_identity hp i hπ (hπ i)
  rw [Function.update_eq_self i π] at hbell
  dsimp only at hbell
  rw [← integral_add hint0 hint1, hbell, reducedOneDimPayoff_def, dite_eq_left hp.numLocks_pos,
    reducedStageIntegral_eq_stageControlObjective le_rfl hp.horizon_nonneg
      (hθ i ⟨0, hp.numLocks_pos⟩).2 (hp.maxRate_pos i).le
      (continuousOn_dpWeight hp i 0 hπ |>.congr fun t ht ↦
        (dpWeight_zero_mtStrategy_eq hp i hθ ht).symm)]
  have ha0_eq : π i ⟨0, hp.numLocks_pos⟩ initialState =
      thresholdControl (p.maxRate i) 0 (θ i ⟨0, hp.numLocks_pos⟩) := by
    dsimp only [π]
    rw [mtStrategy_apply, ite_eq_left initialState_successful, initialState_prevContact]
  rw [ha0_eq, stageControlObjective_zero_eq hp.horizon_nonneg (hp.maxRate_pos i).le
      (continuousOn_dpWeight hp i 0 hπ)
      (isStageAdmissibleControl_thresholdControl (hp.maxRate_pos i).le _),
    stageControlObjective_zero_eq hp.horizon_nonneg (hp.maxRate_pos i).le
      ((continuousOn_dpWeight hp i 0 hπ).congr fun t ht ↦
        (dpWeight_zero_mtStrategy_eq hp i hθ ht).symm)
      (isStageAdmissibleControl_thresholdControl (hp.maxRate_pos i).le _)]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hp.horizon_nonneg] at ht
  rw [dpWeight_zero_mtStrategy_eq hp i hθ ht]

private lemma reducedPayoff_split_zero {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) {θ : Fin p.numPlayers → Fin p.numLocks → ℝ}
    (hθ : ∀ m, θ m ∈ reducedStrategySet p m) :
    let π := fun m ↦ mtStrategy p m (θ m)
    reducedPayoff p i θ =
      (∫ ω, realizedStagePayoff p i ⟨0, hp.numLocks_pos⟩ π ω
        ∂(gameMeasure p.numPlayers p.numLocks)) +
      (∑ k ∈ Finset.Ico 1 p.numLocks,
        if hk : k < p.numLocks then
          ∫ ω, realizedStagePayoff p i ⟨k, hk⟩ π ω ∂(gameMeasure p.numPlayers p.numLocks)
        else 0) := by
  intro π
  have _ : IsProbabilityMeasure (gameMeasure p.numPlayers p.numLocks) :=
    instIsProbabilityMeasureGameMeasure p.numPlayers p.numLocks
  have hπ : ∀ m, IsAdmissibleStrategy p m (π m) :=
    fun m ↦ IsMTStrategy.isAdmissibleStrategy hp ⟨θ m, hθ m, rfl⟩
  rw [reducedPayoff_def, acquisitionGamePayoff_def, integral_finsetSum,
    Finset.sum_fin_eq_sum_range (β := ℝ)]
  · have h0_mem : 0 ∈ Finset.range p.numLocks := Finset.mem_range.mpr hp.numLocks_pos
    rw [← Finset.add_sum_erase _ _ h0_mem, dite_eq_left hp.numLocks_pos]
    congr 1
    have herase : (Finset.range p.numLocks).erase 0 = Finset.Ico 1 p.numLocks := by
      ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
    rw [herase]
  · intro k _
    have h := measurable_and_bound_realizedStagePayoff hp i k hπ
    exact Integrable.of_bound h.1.aestronglyMeasurable _ (ae_of_all _ h.2)

/-- **Reduced-Game Upper Bound by One-Dimensional Payoff**:
for every reduced strategy profile $\theta \in ([0, T]^M)^n$,
$$\gamma^i(\theta^i; \theta^{-i}) \le \gamma^i(\theta_1^i; \theta_1^{-i}).$$ -/
theorem reducedPayoff_le_reducedOneDimPayoff {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) {θ : Fin p.numPlayers → Fin p.numLocks → ℝ}
    (hθ : ∀ m, θ m ∈ reducedStrategySet p m) :
    reducedPayoff p i θ ≤
      reducedOneDimPayoff p i (θ i ⟨0, hp.numLocks_pos⟩)
        (fun m ↦ θ m ⟨0, hp.numLocks_pos⟩) := by
  have hsplit := reducedPayoff_split_zero hp i hθ
  have htail := (suffix_dp_bellman_mtStrategy hp i hθ).1
  have h0 := stage0_plus_dp1_eq_reducedOneDimPayoff hp i hθ
  linarith

/-- **One-Dimensional Payoff Attainment under Optimal Post-Lock-1 Thresholds**:
if $\theta_k^i = \theta_k^{i*}$ for all $k \ge 1$, then
$$\gamma^i(\theta^i; \theta^{-i}) = \gamma^i(\theta_1^i; \theta_1^{-i}).$$ -/
theorem reducedPayoff_eq_reducedOneDimPayoff_of_post {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers)
    {θ : Fin p.numPlayers → Fin p.numLocks → ℝ}
    (hθ : ∀ m, θ m ∈ reducedStrategySet p m)
    (hpost : ∀ k : Fin p.numLocks, 1 ≤ k.1 → θ i k = thetaOptPost p i k.1) :
    reducedPayoff p i θ =
      reducedOneDimPayoff p i (θ i ⟨0, hp.numLocks_pos⟩)
        (fun m ↦ θ m ⟨0, hp.numLocks_pos⟩) := by
  have hsplit := reducedPayoff_split_zero hp i hθ
  have htail := (suffix_dp_bellman_mtStrategy hp i hθ).2 hpost
  have h0 := stage0_plus_dp1_eq_reducedOneDimPayoff hp i hθ
  linarith

/-- Extending a lock-1 threshold $\theta_1^i \in [0, T]$ by the optimal post-lock-1 thresholds
$\theta_k^{i*}$ ($k \ge 1$) yields a best response in the reduced game $G$ if and only if
$\theta_1^i$ maximizes the 1D reduced payoff $\gamma^i(\cdot; \theta_1^{-i})$ on $[0, T]$. -/
theorem isReducedGameBestResponse_of_oneDim {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers)
    {θ : Fin p.numPlayers → Fin p.numLocks → ℝ}
    (hθ : ∀ m, θ m ∈ reducedStrategySet p m)
    {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Set.Icc 0 p.horizon) :
    let θi : Fin p.numLocks → ℝ := fun k ↦ if k.1 = 0 then θ₁ else thetaOptPost p i k.1
    IsReducedGameBestResponse p i θ θi ↔
      ∀ θ₁' ∈ Set.Icc 0 p.horizon,
        reducedOneDimPayoff p i θ₁' (fun m ↦ θ m ⟨0, hp.numLocks_pos⟩) ≤
          reducedOneDimPayoff p i θ₁ (fun m ↦ θ m ⟨0, hp.numLocks_pos⟩) := by
  intro θi
  have hθi_mem : θi ∈ reducedStrategySet p i := fun k ↦ by
    dsimp only [θi]
    split_ifs
    · exact hθ₁
    · exact thetaOptPost_mem_Icc hp i k.1
  have hθi_post : ∀ k : Fin p.numLocks, 1 ≤ k.1 → θi k = thetaOptPost p i k.1 := fun k hk ↦ by
    dsimp only [θi]
    exact ite_eq_right (by omega)
  have hθi_zero : θi ⟨0, hp.numLocks_pos⟩ = θ₁ := by
    dsimp only [θi]; exact ite_eq_left rfl
  have hupd_mem : ∀ {v : Fin p.numLocks → ℝ}, v ∈ reducedStrategySet p i →
      ∀ m, Function.update θ i v m ∈ reducedStrategySet p m := fun hv m ↦ by
    by_cases hm : m = i
    · subst hm; simpa using hv
    · simpa [hm] using hθ m
  have h1d_congr : ∀ (x y : ℝ),
      reducedOneDimPayoff p i x
        (fun m ↦ Function.update θ i (fun k ↦ if k.1 = 0 then y else thetaOptPost p i k.1)
          m ⟨0, hp.numLocks_pos⟩) =
        reducedOneDimPayoff p i x (fun m ↦ θ m ⟨0, hp.numLocks_pos⟩) := by
    intro x y
    rw [reducedOneDimPayoff_def, reducedOneDimPayoff_def, dite_eq_left hp.numLocks_pos,
      dite_eq_left hp.numLocks_pos]
    congr 1
    ext t
    congr 2
    rw [neg_inj]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
    simp [hmi]
  constructor
  · intro hbr θ₁' hθ₁'
    let θi' : Fin p.numLocks → ℝ := fun k ↦ if k.1 = 0 then θ₁' else thetaOptPost p i k.1
    have hθi'_mem : θi' ∈ reducedStrategySet p i := fun k ↦ by
      dsimp only [θi']
      split_ifs
      · exact hθ₁'
      · exact thetaOptPost_mem_Icc hp i k.1
    have hle := hbr.2 θi' hθi'_mem
    have heq_lhs := reducedPayoff_eq_reducedOneDimPayoff_of_post hp i (hupd_mem hθi'_mem)
      (fun k hk ↦ by simp [θi', show k.1 ≠ 0 by omega])
    have heq_rhs := reducedPayoff_eq_reducedOneDimPayoff_of_post hp i (hupd_mem hθi_mem)
      (fun k hk ↦ by simp [θi, show k.1 ≠ 0 by omega])
    simp only [Function.update_self, hθi_zero] at heq_lhs heq_rhs
    have hθi'_zero : θi' ⟨0, hp.numLocks_pos⟩ = θ₁' := by simp [θi']
    rw [hθi'_zero] at heq_lhs
    rw [heq_lhs, heq_rhs, h1d_congr θ₁' θ₁', h1d_congr θ₁ θ₁] at hle
    exact hle
  · intro hmax
    refine ⟨hθi_mem, fun θ' hθ' ↦ ?_⟩
    have hle1 := reducedPayoff_le_reducedOneDimPayoff hp i (hupd_mem hθ')
    have heq2 := reducedPayoff_eq_reducedOneDimPayoff_of_post hp i (hupd_mem hθi_mem)
      (fun k hk ↦ by simp [θi, show k.1 ≠ 0 by omega])
    simp only [Function.update_self, hθi_zero] at hle1 heq2
    have h1d_θ' : reducedOneDimPayoff p i (θ' ⟨0, hp.numLocks_pos⟩)
        (fun m ↦ Function.update θ i θ' m ⟨0, hp.numLocks_pos⟩) =
        reducedOneDimPayoff p i (θ' ⟨0, hp.numLocks_pos⟩)
          (fun m ↦ θ m ⟨0, hp.numLocks_pos⟩) := by
      rw [reducedOneDimPayoff_def, reducedOneDimPayoff_def, dite_eq_left hp.numLocks_pos,
        dite_eq_left hp.numLocks_pos]
      congr 1; ext t; congr 2; rw [neg_inj]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      simp [(Finset.mem_erase.mp hm).1]
    rw [h1d_θ'] at hle1
    rw [heq2, h1d_congr θ₁ θ₁]
    exact hle1.trans (hmax _ (hθ' ⟨0, hp.numLocks_pos⟩))

end Papers.arxiv_2009_02053

end

