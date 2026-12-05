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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.RealVectorSpace

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Asymmetric Information Acquisition Games: Problem Setup and Stochastic Model

This module formalizes Section 2 (`CDC_Partial_2M_Locks.tex:124-265`) of Vartika Singh and
Veeraruna Kavitha, *"Asymmetric Information Acquisition Games"* (`arXiv:2009.02053v1`):

## Main declarations

- **Game parameters and decision states**: `AcquisitionGameParams`, `IsValidGameParams`,
  `lockReward`, and `DecisionState` ($z_k^i = (l_k^i, \tau_{k-1}^i)$ with initial state
  `initialState = ⟨true, 0⟩`). Locks are 0-indexed by `k : Fin p.numLocks` (with `k = 0`
  denoting the first lock, where all players compete simultaneously, and `k ≥ p.numLocks`
  representing post-completion stages with zero continuation value).
- **Open-loop policies and strategies**: `OpenLoopPolicy`, `PlayerStrategy`,
  `IsAdmissibleControl`, `IsAdmissibleStrategy`, threshold controls `thresholdControl`
  ($\Gamma_{\theta; s}$), state-dependent threshold strategies `thresholdStrategy`
  (`IsThresholdStrategy`, $T$-strategies), and $M$-thresholds strategies `mtStrategy`
  (`IsMTStrategy`, $MT$-strategies).
- **Cumulative rates, survival probabilities, costs, and utilities**: `cumRate` ($\bar{a}_k^i$),
  `opponentSurvival` ($\eta_k^i$), `successProb` ($P_k^i$), `expectedCost` (and its closed-form
  evaluation `expectedCost_eq_one_sub_exp`), and `stageUtility` ($r_k^i$, together with its
  simplified integral form `stageUtility_eq_integral`).

## Source correspondence

- `CDC_Partial_2M_Locks.tex:124-265` (Eqs. (1)–(7)): game model, policies, costs, and
  conditional stage utilities.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology Interval NNReal ENNReal

namespace Papers.arxiv_2009_02053

/-! ### Section 1: Game Parameters and Decision States -/

/-- Parameters of an $n$-player, $M$-lock asymmetric information acquisition game over horizon
`horizon` ($T > 0$) with effort-cost trade-off `tradeoff` ($\nu > 0$), player rate bounds
`maxRate` ($\beta^i > 0$), and stage prizes `reward` ($c_k^i \ge 0$). -/
structure AcquisitionGameParams where
  /-- Number $n$ of competing agents. -/
  numPlayers : ℕ
  /-- Number $M$ of ordered locks/opportunities. -/
  numLocks : ℕ
  /-- Terminal deadline $T$ of the acquisition game. -/
  horizon : ℝ
  /-- Trade-off factor $\nu$ between reward and acceleration cost. -/
  tradeoff : ℝ
  /-- Maximum Poisson contact rate $\beta^i$ of each player $i$. -/
  maxRate : Fin numPlayers → ℝ
  /-- Stage reward $c_k^i$ received by player $i$ upon successful acquisition of lock $k$. -/
  reward : Fin numPlayers → Fin numLocks → ℝ

/-- Positivity and nonnegativity conditions on `AcquisitionGameParams`. -/
def IsValidGameParams (p : AcquisitionGameParams) : Prop :=
  0 < p.numPlayers ∧ 0 < p.numLocks ∧ 0 < p.horizon ∧ 0 < p.tradeoff ∧
    (∀ i, 0 < p.maxRate i) ∧ (∀ i k, 0 ≤ p.reward i k)

/-- Definitional unfolding of `IsValidGameParams`. -/
theorem isValidGameParams_def (p : AcquisitionGameParams) :
    IsValidGameParams p =
      (0 < p.numPlayers ∧ 0 < p.numLocks ∧ 0 < p.horizon ∧ 0 < p.tradeoff ∧
        (∀ i, 0 < p.maxRate i) ∧ (∀ i k, 0 ≤ p.reward i k)) :=
  rfl

namespace IsValidGameParams

theorem numPlayers_pos {p : AcquisitionGameParams} (hp : IsValidGameParams p) :
    0 < p.numPlayers :=
  hp.1

theorem numLocks_pos {p : AcquisitionGameParams} (hp : IsValidGameParams p) :
    0 < p.numLocks :=
  hp.2.1

theorem horizon_pos {p : AcquisitionGameParams} (hp : IsValidGameParams p) :
    0 < p.horizon :=
  hp.2.2.1

theorem horizon_nonneg {p : AcquisitionGameParams} (hp : IsValidGameParams p) :
    0 ≤ p.horizon :=
  hp.horizon_pos.le

theorem tradeoff_pos {p : AcquisitionGameParams} (hp : IsValidGameParams p) :
    0 < p.tradeoff :=
  hp.2.2.2.1

theorem maxRate_pos {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) : 0 < p.maxRate i :=
  hp.2.2.2.2.1 i

theorem reward_nonneg {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) (k : Fin p.numLocks) : 0 ≤ p.reward i k :=
  hp.2.2.2.2.2 i k

theorem nonemptyPlayers {p : AcquisitionGameParams} (hp : IsValidGameParams p) :
    Nonempty (Fin p.numPlayers) :=
  ⟨⟨0, hp.numPlayers_pos⟩⟩

theorem nonemptyLocks {p : AcquisitionGameParams} (hp : IsValidGameParams p) :
    Nonempty (Fin p.numLocks) :=
  ⟨⟨0, hp.numLocks_pos⟩⟩

end IsValidGameParams

/-- Reward obtained by player `i` upon successfully contacting lock `k` (extended by `0` for
stages `k ≥ p.numLocks`). -/
def lockReward (p : AcquisitionGameParams) (i : Fin p.numPlayers) (k : ℕ) : ℝ :=
  if hk : k < p.numLocks then p.reward i ⟨k, hk⟩ else 0

/-- Definitional unfolding of `lockReward`. -/
theorem lockReward_def (p : AcquisitionGameParams) (i : Fin p.numPlayers) (k : ℕ) :
    lockReward p i k = if hk : k < p.numLocks then p.reward i ⟨k, hk⟩ else 0 :=
  rfl

@[simp, grind =]
theorem lockReward_of_lt (p : AcquisitionGameParams) (i : Fin p.numPlayers) {k : ℕ}
    (hk : k < p.numLocks) : lockReward p i k = p.reward i ⟨k, hk⟩ :=
  dite_eq_left hk

@[simp, grind =]
theorem lockReward_of_ge (p : AcquisitionGameParams) (i : Fin p.numPlayers) {k : ℕ}
    (hk : p.numLocks ≤ k) : lockReward p i k = 0 :=
  dite_eq_right (not_lt.mpr hk)

theorem lockReward_nonneg {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) (k : ℕ) : 0 ≤ lockReward p i k := by
  by_cases hk : k < p.numLocks
  · rw [lockReward_of_lt p i hk]
    exact hp.reward_nonneg i ⟨k, hk⟩
  · rw [lockReward_of_ge p i (not_lt.mp hk)]

/-- Local information state $z_k^i = (l_k^i, \tau_{k-1}^i)$ of an agent at the start of stage $k$:
`successful` records whether all previous contacts succeeded ($l_k^i \in \{0, 1\}$), and
`prevContact` records the previous contact time $\tau_{k-1}^i$. -/
@[ext]
structure DecisionState where
  /-- Indicator $l_k^i$ of whether all previous contacts succeeded. -/
  successful : Bool
  /-- Time $\tau_{k-1}^i$ of the previous lock contact. -/
  prevContact : ℝ

/-- Initial decision state $z_1^i = (1, 0)$ at the start of lock $0$. -/
def initialState : DecisionState :=
  ⟨true, 0⟩

/-- Definitional unfolding of `initialState`. -/
theorem initialState_def : initialState = ⟨true, 0⟩ :=
  rfl

@[simp]
theorem initialState_successful : initialState.successful = true :=
  rfl

@[simp]
theorem initialState_prevContact : initialState.prevContact = 0 :=
  rfl

/-! ### Section 2: Open-Loop Controls, Strategies, and Threshold Policies -/

/-- Open-loop contact rate policy $a : \mathbb{R} \to \mathbb{R}$ chosen at a decision epoch. -/
abbrev OpenLoopPolicy := ℝ → ℝ

/-- Complete strategy $\pi^i = \{a_k^i(\cdot; z_k^i)\}$ of a player across all $M$ locks and
all possible local decision states. -/
abbrev PlayerStrategy (M : ℕ) := Fin M → DecisionState → OpenLoopPolicy

/-- Admissibility of an open-loop control $a$ for player `i` starting from epoch `s`:
measurability together with $[0, \beta^i]$-boundedness on $[s, T]$. -/
def IsAdmissibleControl (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (s : ℝ) (a : OpenLoopPolicy) : Prop :=
  Measurable a ∧ ∀ t ∈ Set.Icc s p.horizon, a t ∈ Set.Icc 0 (p.maxRate i)

/-- Definitional unfolding of `IsAdmissibleControl`. -/
theorem isAdmissibleControl_def (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (s : ℝ) (a : OpenLoopPolicy) :
    IsAdmissibleControl p i s a =
      (Measurable a ∧ ∀ t ∈ Set.Icc s p.horizon, a t ∈ Set.Icc 0 (p.maxRate i)) :=
  rfl

namespace IsAdmissibleControl

theorem measurable {p : AcquisitionGameParams} {i : Fin p.numPlayers} {s : ℝ}
    {a : OpenLoopPolicy} (ha : IsAdmissibleControl p i s a) : Measurable a :=
  ha.1

theorem nonneg {p : AcquisitionGameParams} {i : Fin p.numPlayers} {s t : ℝ}
    {a : OpenLoopPolicy} (ha : IsAdmissibleControl p i s a) (ht : t ∈ Set.Icc s p.horizon) :
    0 ≤ a t :=
  (ha.2 t ht).1

theorem le_maxRate {p : AcquisitionGameParams} {i : Fin p.numPlayers} {s t : ℝ}
    {a : OpenLoopPolicy} (ha : IsAdmissibleControl p i s a) (ht : t ∈ Set.Icc s p.horizon) :
    a t ≤ p.maxRate i :=
  (ha.2 t ht).2

theorem mono_start {p : AcquisitionGameParams} {i : Fin p.numPlayers} {s₁ s₂ : ℝ}
    {a : OpenLoopPolicy} (hs : s₁ ≤ s₂) (ha : IsAdmissibleControl p i s₁ a) :
    IsAdmissibleControl p i s₂ a :=
  ⟨ha.1, fun t ht ↦ ha.2 t ⟨hs.trans ht.1, ht.2⟩⟩

theorem intervalIntegrable {p : AcquisitionGameParams} {i : Fin p.numPlayers} {s t₁ t₂ : ℝ}
    {a : OpenLoopPolicy} (ha : IsAdmissibleControl p i s a)
    (ht₁ : s ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ p.horizon) :
    IntervalIntegrable a volume t₁ t₂ := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht₁₂]
  refine IntegrableOn.of_bound measure_Icc_lt_top ha.1.aestronglyMeasurable (p.maxRate i) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hmem : t ∈ Set.Icc s p.horizon := ⟨ht₁.trans ht.1, ht.2.trans ht₂⟩
  rw [Real.norm_of_nonneg (ha.nonneg hmem)]
  exact ha.le_maxRate hmem

theorem piecewise {p : AcquisitionGameParams} {i : Fin p.numPlayers} {s τ : ℝ}
    {a₁ a₂ : OpenLoopPolicy}
    (ha₁ : IsAdmissibleControl p i s a₁) (ha₂ : IsAdmissibleControl p i τ a₂) :
    IsAdmissibleControl p i s (fun t ↦ if t ≤ τ then a₁ t else a₂ t) := by
  refine ⟨Measurable.ite measurableSet_Iic ha₁.1 ha₂.1, fun t ht ↦ ?_⟩
  dsimp only
  split_ifs with hle
  · exact ha₁.2 t ht
  · exact ha₂.2 t ⟨(not_le.mp hle).le, ht.2⟩

end IsAdmissibleControl

/-- Admissibility of a player strategy $\pi^i$: for every lock $k$ and state $z$, $\pi^i_k(z)$ is
an admissible open-loop control starting from `z.prevContact`, and $(s, t) \mapsto \pi^i_k(b, s)(t)$
is jointly measurable in the decision epoch and time variable. -/
def IsAdmissibleStrategy (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (π : PlayerStrategy p.numLocks) : Prop :=
  (∀ (k : Fin p.numLocks) (z : DecisionState), IsAdmissibleControl p i z.prevContact (π k z)) ∧
    ∀ (k : Fin p.numLocks) (b : Bool), Measurable (fun q : ℝ × ℝ ↦ π k ⟨b, q.1⟩ q.2)

/-- Definitional unfolding of `IsAdmissibleStrategy`. -/
theorem isAdmissibleStrategy_def (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (π : PlayerStrategy p.numLocks) :
    IsAdmissibleStrategy p i π =
      ((∀ (k : Fin p.numLocks) (z : DecisionState), IsAdmissibleControl p i z.prevContact (π k z)) ∧
        ∀ (k : Fin p.numLocks) (b : Bool), Measurable (fun q : ℝ × ℝ ↦ π k ⟨b, q.1⟩ q.2)) :=
  rfl

namespace IsAdmissibleStrategy

theorem control {p : AcquisitionGameParams} {i : Fin p.numPlayers}
    {π : PlayerStrategy p.numLocks} (hπ : IsAdmissibleStrategy p i π)
    (k : Fin p.numLocks) (z : DecisionState) :
    IsAdmissibleControl p i z.prevContact (π k z) :=
  hπ.1 k z

theorem measurable_uncurry {p : AcquisitionGameParams} {i : Fin p.numPlayers}
    {π : PlayerStrategy p.numLocks} (hπ : IsAdmissibleStrategy p i π)
    (k : Fin p.numLocks) (b : Bool) :
    Measurable (fun q : ℝ × ℝ ↦ π k ⟨b, q.1⟩ q.2) :=
  hπ.2 k b

end IsAdmissibleStrategy

/-- Feasible strategy set $S^i$ of player `i` in the full stochastic game. -/
def admissibleStrategySet (p : AcquisitionGameParams) (i : Fin p.numPlayers) :
    Set (PlayerStrategy p.numLocks) :=
  { π | IsAdmissibleStrategy p i π }

@[simp]
theorem mem_admissibleStrategySet_iff (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (π : PlayerStrategy p.numLocks) :
    π ∈ admissibleStrategySet p i ↔ IsAdmissibleStrategy p i π :=
  Iff.rfl

/-- Threshold open-loop policy $\Gamma_{\theta; s}$: applies full rate $\beta$ on $[s, \theta]$ and
$0$ elsewhere (in particular $0$ everywhere when $s > \theta$). -/
noncomputable def thresholdControl (β s θ t : ℝ) : ℝ :=
  if s ≤ t ∧ t ≤ θ then β else 0

/-- Definitional unfolding of `thresholdControl`. -/
theorem thresholdControl_def (β s θ t : ℝ) :
    thresholdControl β s θ t = if s ≤ t ∧ t ≤ θ then β else 0 :=
  rfl

@[simp, grind =]
theorem thresholdControl_apply (β s θ t : ℝ) :
    thresholdControl β s θ t = if s ≤ t ∧ t ≤ θ then β else 0 :=
  rfl

theorem thresholdControl_eq_zero_of_lt {β s θ t : ℝ} (h : θ < s) :
    thresholdControl β s θ t = 0 := by
  rw [thresholdControl_apply, ite_eq_right]
  rintro ⟨hst, htθ⟩
  linarith

theorem measurable_thresholdControl (β s θ : ℝ) : Measurable (thresholdControl β s θ) := by
  have hset : MeasurableSet { t : ℝ | s ≤ t ∧ t ≤ θ } :=
    (measurableSet_le measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)
  exact Measurable.ite hset measurable_const measurable_const

theorem isAdmissibleControl_thresholdControl {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers) (s θ : ℝ) :
    IsAdmissibleControl p i s (thresholdControl (p.maxRate i) s θ) := by
  refine ⟨measurable_thresholdControl (p.maxRate i) s θ, fun t _ ↦ ?_⟩
  rw [thresholdControl_apply]
  split_ifs
  · exact ⟨(hp.maxRate_pos i).le, le_rfl⟩
  · exact ⟨le_rfl, (hp.maxRate_pos i).le⟩

/-- Threshold ($T$-) strategy generated by state-dependent threshold functions
$\theta_k : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def thresholdStrategy (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (θ : Fin p.numLocks → ℝ → ℝ) : PlayerStrategy p.numLocks :=
  fun k z ↦
    if z.successful then thresholdControl (p.maxRate i) z.prevContact (θ k z.prevContact)
    else fun _ ↦ 0

/-- Predicate characterizing measurable threshold ($T$-) strategies. -/
def IsThresholdStrategy (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (π : PlayerStrategy p.numLocks) : Prop :=
  ∃ θ : Fin p.numLocks → ℝ → ℝ, (∀ k, Measurable (θ k)) ∧
    (∀ k s, θ k s ∈ Set.Icc 0 p.horizon) ∧ π = thresholdStrategy p i θ

/-- $M$-thresholds ($MT$-) strategy generated by constant lock thresholds
$(\theta_1, \dots, \theta_M)$. -/
noncomputable def mtStrategy (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (θ : Fin p.numLocks → ℝ) : PlayerStrategy p.numLocks :=
  fun k z ↦
    if z.successful then thresholdControl (p.maxRate i) z.prevContact (θ k)
    else fun _ ↦ 0

/-- Definitional unfolding of `mtStrategy`. -/
theorem mtStrategy_def (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (θ : Fin p.numLocks → ℝ) :
    mtStrategy p i θ = fun k z ↦
      if z.successful then thresholdControl (p.maxRate i) z.prevContact (θ k)
      else fun _ ↦ 0 :=
  rfl

@[simp]
theorem mtStrategy_apply (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (θ : Fin p.numLocks → ℝ) (k : Fin p.numLocks) (z : DecisionState) :
    mtStrategy p i θ k z =
      if z.successful then thresholdControl (p.maxRate i) z.prevContact (θ k)
      else fun _ ↦ 0 :=
  rfl

/-- Predicate characterizing $M$-thresholds ($MT$-) strategies. -/
def IsMTStrategy (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (π : PlayerStrategy p.numLocks) : Prop :=
  ∃ θ : Fin p.numLocks → ℝ, (∀ k, θ k ∈ Set.Icc 0 p.horizon) ∧
    π = mtStrategy p i θ

theorem IsMTStrategy.isThresholdStrategy {p : AcquisitionGameParams} {i : Fin p.numPlayers}
    {π : PlayerStrategy p.numLocks} (hπ : IsMTStrategy p i π) :
    IsThresholdStrategy p i π := by
  rcases hπ with ⟨θ, hθ, rfl⟩
  exact ⟨fun k _ ↦ θ k, fun _ ↦ measurable_const, fun k _ ↦ hθ k, rfl⟩

theorem IsThresholdStrategy.isAdmissibleStrategy {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) {i : Fin p.numPlayers} {π : PlayerStrategy p.numLocks}
    (hπ : IsThresholdStrategy p i π) :
    IsAdmissibleStrategy p i π := by
  rcases hπ with ⟨θ, hθm, _, rfl⟩
  refine ⟨fun k z ↦ ?_, fun k b ↦ ?_⟩
  · dsimp only [thresholdStrategy]
    split_ifs
    · exact isAdmissibleControl_thresholdControl hp i z.prevContact (θ k z.prevContact)
    · exact ⟨measurable_const, fun _ _ ↦ ⟨le_rfl, (hp.maxRate_pos i).le⟩⟩
  · cases b
    · exact measurable_const
    · have hset : MeasurableSet { q : ℝ × ℝ | q.1 ≤ q.2 ∧ q.2 ≤ θ k q.1 } :=
        (measurableSet_le measurable_fst measurable_snd).inter
          (measurableSet_le measurable_snd ((hθm k).comp measurable_fst))
      exact Measurable.ite hset measurable_const measurable_const

theorem IsMTStrategy.isAdmissibleStrategy {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) {i : Fin p.numPlayers} {π : PlayerStrategy p.numLocks}
    (hπ : IsMTStrategy p i π) :
    IsAdmissibleStrategy p i π :=
  hπ.isThresholdStrategy.isAdmissibleStrategy hp

/-! ### Section 3: Cumulative Rates, Survival, Acceleration Cost, and Stage Utilities -/

/-- Cumulative contact rate $\bar{a}(t) := \int_s^t a(u)\,du$ starting from epoch `s`. -/
noncomputable def cumRate (a : OpenLoopPolicy) (s t : ℝ) : ℝ :=
  ∫ u in s..t, a u

/-- Definitional unfolding of `cumRate`. -/
theorem cumRate_def (a : OpenLoopPolicy) (s t : ℝ) :
    cumRate a s t = ∫ u in s..t, a u :=
  rfl

@[simp]
theorem cumRate_self (a : OpenLoopPolicy) (s : ℝ) : cumRate a s s = 0 := by
  rw [cumRate_def, intervalIntegral.integral_same]

theorem cumRate_add {a : OpenLoopPolicy} {s t r : ℝ}
    (hst : IntervalIntegrable a volume s t) (htr : IntervalIntegrable a volume t r) :
    cumRate a s t + cumRate a t r = cumRate a s r :=
  intervalIntegral.integral_add_adjacent_intervals hst htr

theorem cumRate_nonneg {a : OpenLoopPolicy} {s t : ℝ} (hst : s ≤ t)
    (ha : ∀ u ∈ Set.Icc s t, 0 ≤ a u) : 0 ≤ cumRate a s t := by
  rw [cumRate_def]
  exact intervalIntegral.integral_nonneg hst ha

theorem cumRate_mono {a : OpenLoopPolicy} {s t₁ t₂ : ℝ} (hst₁ : s ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (hint : IntervalIntegrable a volume s t₂) (ha : ∀ u ∈ Set.Icc t₁ t₂, 0 ≤ a u) :
    cumRate a s t₁ ≤ cumRate a s t₂ := by
  have hint₁ : IntervalIntegrable a volume s t₁ :=
    hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hst₁ ht₁₂))
  have hint₂ : IntervalIntegrable a volume t₁ t₂ :=
    hint.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hst₁ ht₁₂))
  rw [← cumRate_add hint₁ hint₂]
  exact le_add_of_nonneg_right (cumRate_nonneg ht₁₂ ha)

theorem cumRate_sub_le {a : OpenLoopPolicy} {s t₁ t₂ β : ℝ}
    (hst₁ : s ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (hint : IntervalIntegrable a volume s t₂)
    (ha : ∀ u ∈ Set.Icc t₁ t₂, a u ≤ β) :
    cumRate a s t₂ - cumRate a s t₁ ≤ β * (t₂ - t₁) := by
  have hint₁ : IntervalIntegrable a volume s t₁ :=
    hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hst₁ ht₁₂))
  have hint₂ : IntervalIntegrable a volume t₁ t₂ :=
    hint.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hst₁ ht₁₂))
  rw [← cumRate_add hint₁ hint₂, add_sub_cancel_left, cumRate_def,
    intervalIntegral.integral_of_le ht₁₂]
  have hconst : ∫ _ in Set.Ioc t₁ t₂, β = β * (t₂ - t₁) := by
    simp [max_eq_left (sub_nonneg.mpr ht₁₂), mul_comm]
  rw [← hconst]
  refine setIntegral_mono_on hint₂.1 (integrableOn_const (C := β) (hs := measure_Ioc_lt_top.ne))
    measurableSet_Ioc fun u hu ↦ ha u ⟨hu.1.le, hu.2⟩

theorem lipschitzOnWith_cumRate {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    {i : Fin p.numPlayers} {s : ℝ} {a : OpenLoopPolicy}
    (ha : IsAdmissibleControl p i s a) (hs : s ≤ p.horizon) :
    LipschitzOnWith (Real.toNNReal (p.maxRate i))
      (cumRate a s) (Set.Icc s p.horizon) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hint : IntervalIntegrable a volume s p.horizon := ha.intervalIntegrable le_rfl hs le_rfl
  rcases le_total x y with hxy | hxy
  · have hinty : IntervalIntegrable a volume s y :=
      hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hy.1 hy.2))
    have hmono := cumRate_mono hx.1 hxy hinty fun u hu ↦
      ha.nonneg ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩
    have hsub := cumRate_sub_le hx.1 hxy hinty fun u hu ↦
      ha.le_maxRate ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono), Real.dist_eq,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy), Real.coe_toNNReal _ (hp.maxRate_pos i).le]
    exact hsub
  · have hintx : IntervalIntegrable a volume s x :=
      hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hx.1 hx.2))
    have hmono := cumRate_mono hy.1 hxy hintx fun u hu ↦
      ha.nonneg ⟨hy.1.trans hu.1, hu.2.trans hx.2⟩
    have hsub := cumRate_sub_le hy.1 hxy hintx fun u hu ↦
      ha.le_maxRate ⟨hy.1.trans hu.1, hu.2.trans hx.2⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hmono), Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hxy), Real.coe_toNNReal _ (hp.maxRate_pos i).le]
    exact hsub

theorem continuousOn_cumRate {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    {i : Fin p.numPlayers} {s : ℝ} {a : OpenLoopPolicy}
    (ha : IsAdmissibleControl p i s a) (hs : s ≤ p.horizon) :
    ContinuousOn (cumRate a s) (Set.Icc s p.horizon) :=
  (lipschitzOnWith_cumRate hp ha hs).continuousOn

private lemma abs_exp_neg_sub_exp_neg_le_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  have hderiv : ∀ t ∈ Set.Icc x y,
      HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := fun t _ ↦ by
    simpa only [Pi.neg_apply, id_eq, mul_neg, mul_one] using (hasDerivAt_id t).neg.exp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ Real.exp (-u))
    (fun u ↦ -Real.exp (-u)) hlt (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht))
  have hsub : Real.exp (-y) - Real.exp (-x) = -Real.exp (-c) * (y - x) := by
    have hne : y - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
    calc Real.exp (-y) - Real.exp (-x)
        = (Real.exp (-y) - Real.exp (-x)) / (y - x) * (y - x) := (div_mul_cancel₀ _ hne).symm
      _ = -Real.exp (-c) * (y - x) := by rw [hslope]
  have habs_eq : |Real.exp (-x) - Real.exp (-y)| = Real.exp (-c) * (y - x) := by
    rw [abs_sub_comm, hsub, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
      abs_of_pos (sub_pos.mpr hlt)]
  have hc_nn : 0 ≤ c := hx.trans hc.1.le
  rw [habs_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
  exact mul_le_of_le_one_left (sub_nonneg.mpr hlt.le)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc_nn))

private lemma abs_exp_neg_sub_exp_neg_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  rcases le_total x y with hxy | hxy
  · exact abs_exp_neg_sub_exp_neg_le_of_le hx hxy
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact abs_exp_neg_sub_exp_neg_le_of_le hy hxy

/-- Absolute continuity of `t ↦ exp (-cumRate a s t)` on `[s, T]`. -/
theorem ac_exp_neg_cumRate {p : AcquisitionGameParams}
    {i : Fin p.numPlayers} {s : ℝ} (hs : s ≤ p.horizon) {a : OpenLoopPolicy}
    (ha : IsAdmissibleControl p i s a) :
    AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (-cumRate a s t)) s p.horizon := by
  have hint : IntervalIntegrable a volume s p.horizon := ha.intervalIntegrable le_rfl hs le_rfl
  have hac_cum : AbsolutelyContinuousOnInterval (cumRate a s) s p.horizon :=
    hint.absolutelyContinuousOnInterval_intervalIntegral (c := s) (by simp)
  have hlip_exp : LipschitzOnWith (1 : ℝ≥0) (fun y : ℝ ↦ Real.exp (-y))
      (cumRate a s '' Set.uIcc s p.horizon) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro y₁ hy₁ y₂ hy₂
    rcases hy₁ with ⟨t₁, ht₁, rfl⟩
    have ht₁' : t₁ ∈ Set.Icc s p.horizon := by rwa [Set.uIcc_of_le hs] at ht₁
    have hy₁_nn : 0 ≤ cumRate a s t₁ :=
      cumRate_nonneg ht₁'.1 fun u hu ↦ ha.nonneg ⟨hu.1, hu.2.trans ht₁'.2⟩
    rcases hy₂ with ⟨t₂, ht₂, rfl⟩
    have ht₂' : t₂ ∈ Set.Icc s p.horizon := by rwa [Set.uIcc_of_le hs] at ht₂
    have hy₂_nn : 0 ≤ cumRate a s t₂ :=
      cumRate_nonneg ht₂'.1 fun u hu ↦ ha.nonneg ⟨hu.1, hu.2.trans ht₂'.2⟩
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_exp_neg_sub_exp_neg_le hy₁_nn hy₂_nn
  exact hlip_exp.comp_absolutelyContinuousOnInterval (Set.mapsTo_image _ _) hac_cum

/-- Almost-everywhere derivative of `t ↦ exp (-cumRate a s t)` on `(s, T]`. -/
theorem ae_hasDerivAt_exp_neg_cumRate {p : AcquisitionGameParams}
    {i : Fin p.numPlayers} {s : ℝ} (hs : s ≤ p.horizon) {a : OpenLoopPolicy}
    (ha : IsAdmissibleControl p i s a) :
    ∀ᵐ t, t ∈ Set.uIoc s p.horizon →
      HasDerivAt (fun u ↦ Real.exp (-cumRate a s u)) (-(Real.exp (-cumRate a s t) * a t)) t := by
  have hint : IntervalIntegrable a volume s p.horizon := ha.intervalIntegrable le_rfl hs le_rfl
  filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hint] with t ht htmem
  have ht' : HasDerivAt (cumRate a s) (a t) t :=
    ht (Set.uIoc_subset_uIcc htmem) s left_mem_uIcc
  have hcomp : HasDerivAt (fun u ↦ Real.exp (-cumRate a s u))
      (Real.exp (-cumRate a s t) * -a t) t :=
    ht'.neg.exp
  convert hcomp using 1
  ring

theorem integral_exp_neg_cumRate_mul {p : AcquisitionGameParams}
    {i : Fin p.numPlayers} {s : ℝ} (hs : s ≤ p.horizon) {a : OpenLoopPolicy}
    (ha : IsAdmissibleControl p i s a) :
    ∫ t in s..p.horizon, Real.exp (-cumRate a s t) * a t =
      1 - Real.exp (-cumRate a s p.horizon) := by
  have hae : ∀ᵐ t, t ∈ Set.uIoc s p.horizon →
      deriv (fun u ↦ Real.exp (-cumRate a s u)) t = -(Real.exp (-cumRate a s t) * a t) := by
    filter_upwards [ae_hasDerivAt_exp_neg_cumRate hs ha] with t ht htmem
    exact (ht htmem).deriv
  have hftc := (ac_exp_neg_cumRate hs ha).integral_deriv_eq_sub
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_neg, cumRate_self,
    neg_zero, Real.exp_zero] at hftc
  linarith

theorem cumRate_thresholdControl_eq {β s θ t : ℝ} (hst : s ≤ t) :
    cumRate (thresholdControl β s θ) s t = β * (max s (min t θ) - s) := by
  rw [cumRate_def, intervalIntegral.integral_of_le hst]
  by_cases hθs : θ ≤ s
  · have hzero : EqOn (thresholdControl β s θ) (fun _ ↦ 0) (Set.Ioc s t) := by
      intro u hu
      rw [thresholdControl_apply, ite_eq_right]
      rintro ⟨_, huθ⟩
      linarith [hu.1]
    rw [setIntegral_congr_fun measurableSet_Ioc hzero, integral_zero]
    have hmax : max s (min t θ) = s := max_eq_left (min_le_of_right_le hθs)
    rw [hmax, sub_self, mul_zero]
  · have hsθ : s < θ := not_le.mp hθs
    set m := min t θ
    have hsm : s ≤ m := le_min hst hsθ.le
    have hmt : m ≤ t := min_le_left t θ
    have h1 : EqOn (thresholdControl β s θ) (fun _ ↦ β) (Set.Ioc s m) := by
      intro u hu
      rw [thresholdControl_apply, ite_eq_left ⟨hu.1.le, hu.2.trans (min_le_right t θ)⟩]
    have h2 : EqOn (thresholdControl β s θ) (fun _ ↦ 0) (Set.Ioc m t) := by
      intro u hu
      rw [thresholdControl_apply, ite_eq_right]
      rintro ⟨_, huθ⟩
      have hut : u ≤ t := hu.2
      have hmu : m < u := hu.1
      rcases le_total t θ with htθ | hθt
      · have hm : m = t := min_eq_left htθ
        linarith
      · have hm : m = θ := min_eq_right hθt
        linarith
    have hsplit : Set.Ioc s t = Set.Ioc s m ∪ Set.Ioc m t :=
      (Set.Ioc_union_Ioc_eq_Ioc hsm hmt).symm
    rw [hsplit, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
    · rw [setIntegral_congr_fun measurableSet_Ioc h1,
        setIntegral_congr_fun measurableSet_Ioc h2, integral_zero, add_zero]
      simp [max_eq_left (sub_nonneg.mpr hsm), mul_comm, max_eq_right hsm]
    · exact (integrableOn_const (C := β)
        (hs := Real.volume_Ioc ▸ ENNReal.ofReal_ne_top)).congr_fun h1.symm measurableSet_Ioc
    · exact (integrableOn_const (C := (0 : ℝ))
        (hs := Real.volume_Ioc ▸ ENNReal.ofReal_ne_top)).congr_fun h2.symm measurableSet_Ioc

theorem cumRate_thresholdControl_of_le {β s θ t : ℝ} (hst : s ≤ t) (hsθ : s ≤ θ) :
    cumRate (thresholdControl β s θ) s t = β * (min t θ - s) := by
  rw [cumRate_thresholdControl_eq hst, max_eq_right (le_min hst hsθ)]

/-- Opponent survival probability $\eta_k^i(t; \pi^j)$: for stage `k = 0` (first lock), the
probability that no opponent contacts lock `0` by time `t`; for `k ≥ 1`, `1`. -/
noncomputable def opponentSurvival (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (k : ℕ) (π : Fin p.numPlayers → PlayerStrategy p.numLocks) (t : ℝ) : ℝ :=
  if k = 0 then
    Real.exp (- ∑ m ∈ Finset.univ.erase i,
      cumRate (if h0 : 0 < p.numLocks then π m ⟨0, h0⟩ initialState else fun _ ↦ 0) 0 t)
  else
    1

/-- Definitional unfolding of `opponentSurvival`. -/
theorem opponentSurvival_def (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (k : ℕ) (π : Fin p.numPlayers → PlayerStrategy p.numLocks) (t : ℝ) :
    opponentSurvival p i k π t =
      if k = 0 then
        Real.exp (- ∑ m ∈ Finset.univ.erase i,
          cumRate (if h0 : 0 < p.numLocks then π m ⟨0, h0⟩ initialState else fun _ ↦ 0) 0 t)
      else
        1 :=
  rfl

@[simp, grind =]
theorem opponentSurvival_succ (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (k : ℕ) (π : Fin p.numPlayers → PlayerStrategy p.numLocks) (t : ℝ) :
    opponentSurvival p i (k + 1) π t = 1 :=
  ite_eq_right fun h ↦ absurd h (Nat.succ_ne_zero k)

theorem opponentSurvival_pos (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (k : ℕ) (π : Fin p.numPlayers → PlayerStrategy p.numLocks) (t : ℝ) :
    0 < opponentSurvival p i k π t := by
  rw [opponentSurvival_def]
  by_cases hk : k = 0
  · rw [ite_eq_left hk]
    exact Real.exp_pos _
  · rw [ite_eq_right hk]
    exact zero_lt_one

theorem opponentSurvival_le_one {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) (k : ℕ) {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m)) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ p.horizon) :
    opponentSurvival p i k π t ≤ 1 := by
  rw [opponentSurvival_def]
  by_cases hk : k = 0
  · rw [ite_eq_left hk, Real.exp_le_one_iff, neg_nonpos]
    refine Finset.sum_nonneg fun m _ ↦ cumRate_nonneg ht0 fun u hu ↦ ?_
    rw [dite_eq_left hp.numLocks_pos]
    exact ((hπ m).control ⟨0, hp.numLocks_pos⟩ initialState).nonneg ⟨hu.1, hu.2.trans htT⟩
  · rw [ite_eq_right hk]

theorem opponentSurvival_antitone {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) (k : ℕ) {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m)) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ p.horizon) :
    opponentSurvival p i k π t₂ ≤ opponentSurvival p i k π t₁ := by
  rw [opponentSurvival_def, opponentSurvival_def]
  by_cases hk : k = 0
  · simp only [ite_eq_left hk, dite_eq_left hp.numLocks_pos, Real.exp_le_exp, neg_le_neg_iff]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have ha := (hπ m).control ⟨0, hp.numLocks_pos⟩ initialState
    have hint := ha.intervalIntegrable le_rfl (ht₁.trans ht₁₂) ht₂
    exact cumRate_mono ht₁ ht₁₂ hint fun u hu ↦ ha.nonneg ⟨ht₁.trans hu.1, hu.2.trans ht₂⟩
  · simp only [ite_eq_right hk, le_rfl]

theorem lipschitzOnWith_opponentSurvival {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) (k : ℕ) {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m)) :
    ∃ K : ℝ≥0, LipschitzOnWith K (opponentSurvival p i k π) (Set.Icc 0 p.horizon) := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨∑ m ∈ Finset.univ.erase i, Real.toNNReal (p.maxRate m), ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro t₁ ht₁ t₂ ht₂
    simp only [opponentSurvival_def, dite_eq_left hp.numLocks_pos]
    set S : ℝ → ℝ := fun t ↦ ∑ m ∈ Finset.univ.erase i,
      cumRate (π m ⟨0, hp.numLocks_pos⟩ initialState) 0 t
    have hS1 : 0 ≤ S t₁ := Finset.sum_nonneg fun m _ ↦ cumRate_nonneg ht₁.1 fun u hu ↦
      ((hπ m).control ⟨0, hp.numLocks_pos⟩ initialState).nonneg ⟨hu.1, hu.2.trans ht₁.2⟩
    have hS2 : 0 ≤ S t₂ := Finset.sum_nonneg fun m _ ↦ cumRate_nonneg ht₂.1 fun u hu ↦
      ((hπ m).control ⟨0, hp.numLocks_pos⟩ initialState).nonneg ⟨hu.1, hu.2.trans ht₂.2⟩
    have hexp : dist (Real.exp (-S t₁)) (Real.exp (-S t₂)) ≤ dist (S t₁) (S t₂) := by
      rw [Real.dist_eq, Real.dist_eq]
      exact abs_exp_neg_sub_exp_neg_le hS1 hS2
    refine hexp.trans ?_
    rw [Real.dist_eq, NNReal.coe_sum]
    simp_rw [Real.coe_toNNReal _ (hp.maxRate_pos _).le]
    rw [Finset.sum_mul]
    have hsub : S t₁ - S t₂ = ∑ m ∈ Finset.univ.erase i,
        (cumRate (π m ⟨0, hp.numLocks_pos⟩ initialState) 0 t₁ -
         cumRate (π m ⟨0, hp.numLocks_pos⟩ initialState) 0 t₂) := by
      simp only [S, Finset.sum_sub_distrib]
    rw [hsub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    have hlip_m := lipschitzOnWith_cumRate hp
      ((hπ m).control ⟨0, hp.numLocks_pos⟩ initialState) hp.horizon_nonneg
    rw [lipschitzOnWith_iff_dist_le_mul] at hlip_m
    simpa [Real.dist_eq, max_eq_left (hp.maxRate_pos m).le] using hlip_m t₁ ht₁ t₂ ht₂
  · refine ⟨0, ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro t₁ _ t₂ _
    simp [opponentSurvival_def, hk]

theorem continuousOn_opponentSurvival {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) (k : ℕ) {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m)) :
    ContinuousOn (opponentSurvival p i k π) (Set.Icc 0 p.horizon) := by
  obtain ⟨K, hK⟩ := lipschitzOnWith_opponentSurvival hp i k hπ
  exact hK.continuousOn

theorem opponentSurvival_mtStrategy {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) (θ : Fin p.numPlayers → Fin p.numLocks → ℝ)
    (hθ : ∀ m k, 0 ≤ θ m k) {t : ℝ} (ht : 0 ≤ t) :
    opponentSurvival p i 0 (fun m ↦ mtStrategy p m (θ m)) t =
      Real.exp (- ∑ m ∈ Finset.univ.erase i,
        p.maxRate m * min t (θ m ⟨0, hp.numLocks_pos⟩)) := by
  rw [opponentSurvival_def, ite_eq_left rfl]
  congr 2
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [dite_eq_left hp.numLocks_pos]
  dsimp only [mtStrategy, initialState]
  rw [ite_eq_left rfl]
  rw [cumRate_thresholdControl_of_le ht (hθ m ⟨0, hp.numLocks_pos⟩), sub_zero]

/-- Probability $P_k^i(z_k^i; a_k^i; \pi^j)$ of successfully contacting lock $k$ before horizon $T$
when starting at epoch $s = \tau_{k-1}^i$. -/
noncomputable def successProb (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (k : ℕ) (s : ℝ) (a : OpenLoopPolicy)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks) : ℝ :=
  ∫ t in s..p.horizon, opponentSurvival p i k π t * Real.exp (-cumRate a s t) * a t

/-- Definitional unfolding of `successProb`. -/
theorem successProb_def (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (k : ℕ) (s : ℝ) (a : OpenLoopPolicy)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks) :
    successProb p i k s a π =
      ∫ t in s..p.horizon, opponentSurvival p i k π t * Real.exp (-cumRate a s t) * a t :=
  rfl

/-- Expected acceleration effort cost $\mathbb{E}[\bar{a}_k^i(T \wedge \tau_k^i) \mid z_k^i]$
on $[s, T]$. -/
noncomputable def expectedCost (p : AcquisitionGameParams) (s : ℝ) (a : OpenLoopPolicy) : ℝ :=
  cumRate a s p.horizon * Real.exp (-cumRate a s p.horizon) +
    ∫ t in s..p.horizon, cumRate a s t * Real.exp (-cumRate a s t) * a t

/-- Definitional unfolding of `expectedCost`. -/
theorem expectedCost_def (p : AcquisitionGameParams) (s : ℝ) (a : OpenLoopPolicy) :
    expectedCost p s a =
      cumRate a s p.horizon * Real.exp (-cumRate a s p.horizon) +
        ∫ t in s..p.horizon, cumRate a s t * Real.exp (-cumRate a s t) * a t :=
  rfl

/-- Closed-form evaluation of `expectedCost`: for any admissible policy on $[s, T]$,
$\mathbb{E}[\bar{a}(T \wedge \tau)] = 1 - e^{-\bar{a}(T)}$. -/
theorem expectedCost_eq_one_sub_exp {p : AcquisitionGameParams}
    {i : Fin p.numPlayers} {s : ℝ} (hs : s ≤ p.horizon) {a : OpenLoopPolicy}
    (ha : IsAdmissibleControl p i s a) :
    expectedCost p s a = 1 - Real.exp (-cumRate a s p.horizon) := by
  have hint : IntervalIntegrable a volume s p.horizon := ha.intervalIntegrable le_rfl hs le_rfl
  have hac_cum : AbsolutelyContinuousOnInterval (cumRate a s) s p.horizon :=
    hint.absolutelyContinuousOnInterval_intervalIntegral (c := s) (by simp)
  have hac_one : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (1 : ℝ)) s p.horizon :=
    (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hac_prod : AbsolutelyContinuousOnInterval
      (fun t ↦ (cumRate a s t + 1) * Real.exp (-cumRate a s t)) s p.horizon :=
    (hac_cum.fun_add hac_one).fun_mul (ac_exp_neg_cumRate hs ha)
  have hae_deriv : ∀ᵐ t, t ∈ Set.uIoc s p.horizon →
      deriv (fun u ↦ (cumRate a s u + 1) * Real.exp (-cumRate a s u)) t =
        -(cumRate a s t * Real.exp (-cumRate a s t) * a t) := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hint,
      ae_hasDerivAt_exp_neg_cumRate hs ha] with t ht₁ ht₂ htmem
    have hprod_d : HasDerivAt (fun u ↦ (cumRate a s u + 1) * Real.exp (-cumRate a s u))
        (a t * Real.exp (-cumRate a s t) +
          (cumRate a s t + 1) * -(Real.exp (-cumRate a s t) * a t)) t :=
      ((ht₁ (Set.uIoc_subset_uIcc htmem) s left_mem_uIcc).add_const 1).mul (ht₂ htmem)
    rw [hprod_d.deriv]
    ring
  have hftc := hac_prod.integral_deriv_eq_sub
  rw [intervalIntegral.integral_congr_ae hae_deriv, intervalIntegral.integral_neg] at hftc
  have hsub : ∫ t in s..p.horizon, cumRate a s t * Real.exp (-cumRate a s t) * a t =
      1 - (cumRate a s p.horizon + 1) * Real.exp (-cumRate a s p.horizon) := by
    have h0 : (cumRate a s s + 1) * Real.exp (-cumRate a s s) = 1 := by simp
    linarith
  rw [expectedCost_def, hsub]
  ring

/-- Expected (immediate) utility $r_k^i(z_k^i, a_k^i; \pi^j)$ at stage `k` (zero if
`¬ z.successful` or `p.horizon ≤ z.prevContact`). -/
noncomputable def stageUtility (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (k : ℕ) (z : DecisionState) (a : OpenLoopPolicy)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks) : ℝ :=
  if z.successful ∧ z.prevContact < p.horizon then
    lockReward p i k * successProb p i k z.prevContact a π -
      p.tradeoff * expectedCost p z.prevContact a
  else
    0

/-- Definitional unfolding of `stageUtility`. -/
theorem stageUtility_def (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (k : ℕ) (z : DecisionState) (a : OpenLoopPolicy)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks) :
    stageUtility p i k z a π =
      if z.successful ∧ z.prevContact < p.horizon then
        lockReward p i k * successProb p i k z.prevContact a π -
          p.tradeoff * expectedCost p z.prevContact a
      else
        0 :=
  rfl

@[simp]
theorem stageUtility_of_false (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (k : ℕ) (s : ℝ) (a : OpenLoopPolicy)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks) :
    stageUtility p i k ⟨false, s⟩ a π = 0 := by
  rw [stageUtility_def, ite_eq_right]
  rintro ⟨h, _⟩
  exact Bool.false_ne_true h

theorem stageUtility_of_horizon_le (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (k : ℕ) (z : DecisionState) (hz : p.horizon ≤ z.prevContact) (a : OpenLoopPolicy)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks) :
    stageUtility p i k z a π = 0 := by
  rw [stageUtility_def, ite_eq_right]
  rintro ⟨_, hlt⟩
  linarith

theorem intervalIntegrable_exp_neg_cumRate_mul {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) {i : Fin p.numPlayers} {s : ℝ} (hs : s ≤ p.horizon)
    {a : OpenLoopPolicy} (ha : IsAdmissibleControl p i s a) :
    IntervalIntegrable (fun t ↦ Real.exp (-cumRate a s t) * a t) volume s p.horizon := by
  have hint : IntervalIntegrable a volume s p.horizon := ha.intervalIntegrable le_rfl hs le_rfl
  have hcont : ContinuousOn (fun t ↦ Real.exp (-cumRate a s t)) (Set.Icc s p.horizon) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_cumRate hp ha hs).neg
  rw [← Set.uIcc_of_le hs] at hcont
  exact hint.continuousOn_mul hcont

theorem intervalIntegrable_weight_mul_exp_neg_cumRate_mul {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) {i : Fin p.numPlayers} {s : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ p.horizon)
    {a : OpenLoopPolicy} (ha : IsAdmissibleControl p i s a)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 p.horizon)) :
    IntervalIntegrable (fun t ↦ w t * Real.exp (-cumRate a s t) * a t) volume s p.horizon := by
  have hint := intervalIntegrable_exp_neg_cumRate_mul hp hsT ha
  have hw' : ContinuousOn w (Set.uIcc s p.horizon) := by
    rw [Set.uIcc_of_le hsT]
    exact hw.mono (Set.Icc_subset_Icc_left hs0)
  simpa [mul_assoc] using hint.continuousOn_mul hw'

/-- Simplified integral representation of `stageUtility` when `z = ⟨true, s⟩` with `0 ≤ s < T`:
$$r_k^i((1, s), a; \pi^j) = \int_s^T \big(c_k^i \eta_k^i(t; \pi^j) - \nu\big)
  a(t) e^{-\bar{a}(t)}\,dt.$$ -/
theorem stageUtility_eq_integral {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < p.horizon)
    {a : OpenLoopPolicy} (ha : IsAdmissibleControl p i s a)
    {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m)) :
    stageUtility p i k ⟨true, s⟩ a π =
      ∫ t in s..p.horizon,
        (lockReward p i k * opponentSurvival p i k π t - p.tradeoff) *
          Real.exp (-cumRate a s t) * a t := by
  rw [stageUtility_def, ite_eq_left ⟨rfl, hs⟩, successProb_def,
    expectedCost_eq_one_sub_exp hs.le ha, ← integral_exp_neg_cumRate_mul hs.le ha,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub]
  · refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  · exact (intervalIntegrable_weight_mul_exp_neg_cumRate_mul hp hs0 hs.le ha
      (continuousOn_opponentSurvival hp i k hπ)).const_mul (lockReward p i k)
  · exact (intervalIntegrable_exp_neg_cumRate_mul hp hs.le ha).const_mul p.tradeoff

end Papers.arxiv_2009_02053

end
