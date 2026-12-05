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

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2009_02053.ReducedGame

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Boundary Counterexamples and Formalization Notes for Reduced-Game Statements

This module constructs explicit multi-player acquisition games (`AcquisitionGameParams`
satisfying `IsValidGameParams`) under standard Lean axioms documenting four statement
discrepancies in Section 4 (`ReducedGame.tex`) of Vartika Singh and Veeraruna Kavitha,
*"Asymmetric Information Acquisition Games"* (`arXiv:2009.02053v1`):

## Main declarations

- **Post-lock-1 optimizer uniqueness boundaries (Theorem 6, `ReducedGame.tex:116-138`)**:
  - `erratumThm6CriticalGame` and `erratum_thm6_nonunique_at_critical_reward`: when a post-lock-1
    stage reward equals the trade-off parameter ($c_2^i = \nu$), the stage integrand vanishes
    identically and every threshold $\theta_2 \in [0, T]$ attains $\Upsilon_2^{i*}(0) = 0$.
  - `erratumThm6PastThresholdGame` and `erratum_thm6_nonunique_past_threshold`: even when
    $c_2^i \ne \nu$ ($c_2^i < \nu$, so $\theta_2^{i*} = 0$), at any epoch $t \in (0, T]$ every
    threshold $\theta_2 \in [0, t]$ satisfies $\theta_2 \le t$ and therefore attains
    $\Upsilon_2^{i*}(t) = 0$.
- **Non-concavity of $\gamma^i$ when $c_1^i + \Upsilon_2^{i*}(0) < \nu$
  (Eq. (18), `ReducedGame.tex:322-326`)**:
  - `erratumNonConcaveGame`, `erratum_nonConcaveGame_deriv_strictMonoOn`, and
    `erratum_reducedOneDimPayoff_not_concaveOn`: multiplying a negative marginal net reward by
    the strictly decreasing factor $\beta^i e^{-\beta^i \theta_1^i}$ produces a strictly
    increasing derivative, making $\theta_1^i \mapsto \gamma^i(\theta_1^i; \theta_1^{-i})$
    strictly convex rather than concave on $[0, T]$.
- **Multiple pure Nash equilibria in the reduced and full games
  (Theorem 7 and Eq. (19), `ReducedGame.tex:327-337`)**:
  - `erratumMultipleNEGame`, `symNEProfile`, `asymNEProfile`, and
    `erratum_thm7_multiple_reduced_and_full_NE`: on a symmetric 2-player, 1-lock game with
    $c_1 = 2$, $\nu = 1$, $\beta = 1$, and $T = 5$, both the symmetric fixed-point profile
    $(\log 2, \log 2)$ and the asymmetric profile $(\log 2, 5)$ are distinct pure Nash
    equilibria of the reduced game $G$ and induce distinct pure Nash equilibria of the full
    stochastic game, because player 2's marginal payoff integrand vanishes on $[\log 2, 5]$ once
    player 1 stops at $\log 2$.
- **Top-player zero-denominator boundary in the monotone-reward recursion
  (Eq. (20), `ReducedGame.tex:427-433`)**:
  - `erratumMonotoneTopPlayerGame`, `monotoneTopNEProfile`, and
    `erratum_eqn_NE_large_T_top_player_zero_denom`: at the highest-reward player ($i = n - 1$ in
    Eq. (20)), the formula denominator $(n - i - 1)\beta$ vanishes while the
    numerator $\log(c_1^1 / c_1^2)$ is strictly positive whenever $c_1^1 > c_1^2 > \nu$; the
    true unique reduced-game Nash equilibrium saturates the horizon bound $\theta_1^{1*} = T$.

## Source correspondence

- Theorem 6 (`ReducedGame.tex:116-138`):
  `erratum_thm6_nonunique_at_critical_reward`, `erratum_thm6_nonunique_past_threshold`.
- Eq. (18) (`ReducedGame.tex:322-326`): `erratum_reducedOneDimPayoff_not_concaveOn`.
- Theorem 7 and Eq. (19) (`ReducedGame.tex:327-337`):
  `erratum_thm7_multiple_reduced_and_full_NE`.
- Eq. (20) (`ReducedGame.tex:427-433`):
  `erratum_eqn_NE_large_T_top_player_zero_denom`.

## Implementation notes

See `README.md` (`## Formalization Notes`) for full discussion of the boundary hypotheses needed
for post-lock-1 optimizer uniqueness, one-dimensional payoff concavity, reduced-game Nash
equilibrium uniqueness, and the top-player case of the monotone-reward formula.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology Interval

namespace Papers.arxiv_2009_02053

/-! ### Elementary Calculus and Two-Player One-Lock Reduction Helpers -/

private lemma hasDerivAt_integral_zero_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, f t) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (μ := volume) 0 x)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private lemma continuous_integral_zero_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun u ↦ ∫ t in (0 : ℝ)..u, f t) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_integral_zero_of_continuous hf x).continuousAt

private lemma strictMonoOn_integral_zero {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hpos : ∀ x ∈ Set.Ioo a b, 0 < f x) :
    StrictMonoOn (fun u ↦ ∫ t in (0 : ℝ)..u, f t) (Set.Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b)
    (continuous_integral_zero_of_continuous hf).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_integral_zero_of_continuous hf x).deriv]
  exact hpos x hx

private lemma strictAntiOn_integral_zero {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hneg : ∀ x ∈ Set.Ioo a b, f x < 0) :
    StrictAntiOn (fun u ↦ ∫ t in (0 : ℝ)..u, f t) (Set.Icc a b) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc a b)
    (continuous_integral_zero_of_continuous hf).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_integral_zero_of_continuous hf x).deriv]
  exact hneg x hx

private lemma continuous_oneLockIntegrand (c y : ℝ) :
    Continuous (fun t : ℝ ↦ (c * Real.exp (-min t y) - 1) * Real.exp (-t)) :=
  ((continuous_const.mul (Real.continuous_exp.comp
    (continuous_id.min continuous_const).neg)).sub continuous_const).mul
    (Real.continuous_exp.comp continuous_neg)

private lemma reducedStageIntegral_zero_eq_integral {h : ℝ → ℝ} {ν β x : ℝ} (hx : 0 ≤ x) :
    reducedStageIntegral h ν β 0 x = ∫ t in (0 : ℝ)..x, (h t - ν) * β * Real.exp (-β * t) := by
  rw [reducedStageIntegral_def]
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · rw [ite_eq_left hpos]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [sub_zero]

private lemma upsilonOptimal_eq_zero_of_numLocks_eq_one {p : AcquisitionGameParams}
    (hT : 0 ≤ p.horizon) (hM : p.numLocks = 1) (i : Fin p.numPlayers) (t : ℝ) :
    upsilonOptimal p i t = 0 := by
  have hsub : p.numLocks - 1 = 0 := by omega
  rw [upsilonOptimal_def]
  have h0_mem : (fun _ : Fin p.numLocks ↦ (0 : ℝ)) ∈ reducedStrategySet p i :=
    fun _ ↦ ⟨le_rfl, hT⟩
  have h0_val : reducedSuffixAux p i (fun _ ↦ 0) (p.numLocks - 1) t = 0 := by
    rw [hsub, reducedSuffixAux_zero]
  apply le_antisymm
  · refine csSup_le ⟨0, ⟨fun _ ↦ 0, h0_mem, h0_val.symm⟩⟩ ?_
    rintro r ⟨θ, -, rfl⟩
    rw [hsub, reducedSuffixAux_zero]
  · refine le_csSup ⟨0, ?_⟩ ⟨fun _ ↦ 0, h0_mem, h0_val.symm⟩
    rintro r ⟨θ, -, rfl⟩
    rw [hsub, reducedSuffixAux_zero]

private lemma fin2_erase_zero :
    (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by
  ext m
  fin_cases m <;> simp

private lemma fin2_erase_one :
    (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by
  ext m
  fin_cases m <;> simp

private lemma log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

private lemma log_two_lt_two : Real.log 2 < 2 := by
  have hexp : (2 : ℝ) < Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  calc Real.log 2 < Real.log (Real.exp 2) := Real.log_lt_log (by norm_num) hexp
    _ = 2 := Real.log_exp 2

private lemma log_two_lt_five : Real.log 2 < 5 :=
  log_two_lt_two.trans (by norm_num)

private lemma log_three_pos : 0 < Real.log 3 :=
  Real.log_pos (by norm_num)

private lemma log_three_lt_five : Real.log 3 < 5 := by
  have hexp : (3 : ℝ) < Real.exp 5 := by linarith [Real.add_one_le_exp (5 : ℝ)]
  calc Real.log 3 < Real.log (Real.exp 5) := Real.log_lt_log (by norm_num) hexp
    _ = 5 := Real.log_exp 5

private lemma log_two_lt_log_three : Real.log 2 < Real.log 3 :=
  Real.log_lt_log (by norm_num) (by norm_num)

private lemma two_mul_exp_neg_log_two : 2 * Real.exp (-Real.log 2) = 1 := by
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

private lemma three_mul_exp_neg_log_three : 3 * Real.exp (-Real.log 3) = 1 := by
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  norm_num

/-! ### Counterexample 1: Post-Lock-1 Optimizer Uniqueness Boundaries (`Thm_Upsilon_two`) -/

/-- Valid 2-player, 2-lock game with critical second-stage reward
$c_2^i = 1 = \nu$, $c_1^i = 2$, $\beta^i = 1$, and horizon $T = 2$. -/
abbrev erratumThm6CriticalGame : AcquisitionGameParams where
  numPlayers := 2
  numLocks := 2
  horizon := 2
  tradeoff := 1
  maxRate := fun _ ↦ 1
  reward := fun _ k ↦ if k.1 = 0 then 2 else 1

/-- Validity of `erratumThm6CriticalGame`. -/
theorem isValidGameParams_erratumThm6CriticalGame :
    IsValidGameParams erratumThm6CriticalGame := by
  refine ⟨by decide, by decide, by norm_num, by norm_num, fun _ ↦ by norm_num, fun _ k ↦ ?_⟩
  dsimp only [erratumThm6CriticalGame]
  split_ifs <;> norm_num

/-- At the critical reward $c_2^0 = \nu = 1$, the recursive post-lock-1 threshold is
$\theta_2^{0*} = 0$, yet **every** threshold $\theta_2 \in [0, T]$ attains the optimal
post-lock-1 continuation value $\Upsilon_2^{0*}(0) = 0$ at $t = 0$. -/
theorem erratum_thm6_nonunique_at_critical_reward :
    IsValidGameParams erratumThm6CriticalGame ∧
      lockReward erratumThm6CriticalGame 0 1 = erratumThm6CriticalGame.tradeoff ∧
      thetaOptPost erratumThm6CriticalGame 0 1 = 0 ∧
      upsilonOptimal erratumThm6CriticalGame 0 0 = 0 ∧
      (∀ θ₂ ∈ Set.Icc 0 erratumThm6CriticalGame.horizon,
        (fun k : Fin erratumThm6CriticalGame.numLocks ↦ if k.1 = 0 then 0 else θ₂) ∈
          reducedStrategySet erratumThm6CriticalGame 0 ∧
        reducedSuffixAux erratumThm6CriticalGame 0
          (fun k ↦ if k.1 = 0 then 0 else θ₂) 1 0 =
          upsilonOptimal erratumThm6CriticalGame 0 0) ∧
      ∃ θ ∈ reducedStrategySet erratumThm6CriticalGame 0,
        reducedSuffixAux erratumThm6CriticalGame 0 θ 1 0 =
          upsilonOptimal erratumThm6CriticalGame 0 0 ∧
        θ ⟨1, by decide⟩ ≠ thetaOptPost erratumThm6CriticalGame 0 1 := by
  have hp := isValidGameParams_erratumThm6CriticalGame
  have hrew : lockReward erratumThm6CriticalGame 0 1 = erratumThm6CriticalGame.tradeoff := by
    rw [lockReward_of_lt _ _ (by decide : 1 < erratumThm6CriticalGame.numLocks)]
    norm_num
  have hth : thetaOptPost erratumThm6CriticalGame 0 1 = 0 := by
    apply le_antisymm
    · rw [thetaOptPost_def, optimalStageThreshold_def]
      refine csInf_le ⟨0, ?_⟩ (Or.inl ⟨⟨le_rfl, by norm_num⟩, ?_⟩)
      · rintro t (ht | rfl)
        · exact ht.1.1
        · norm_num
      · rw [hrew, barUpsilon_def]
        change erratumThm6CriticalGame.tradeoff + barUpsilonAux erratumThm6CriticalGame 0 0 0 ≤
          erratumThm6CriticalGame.tradeoff
        simp
    · exact (thetaOptPost_mem_Icc hp 0 1).1
  have hups : upsilonOptimal erratumThm6CriticalGame 0 0 = 0 := by
    rw [Thm_Upsilon_two_part2 hp 0 ⟨le_rfl, hp.horizon_nonneg⟩]
    exact (Thm_Upsilon_two_part1 hp 0 (by decide : 1 < erratumThm6CriticalGame.numLocks)).2.1 0
      ⟨hth.le, hp.horizon_nonneg⟩
  have hall : ∀ θ₂ ∈ Set.Icc 0 erratumThm6CriticalGame.horizon,
      (fun k : Fin erratumThm6CriticalGame.numLocks ↦ if k.1 = 0 then 0 else θ₂) ∈
        reducedStrategySet erratumThm6CriticalGame 0 ∧
      reducedSuffixAux erratumThm6CriticalGame 0
        (fun k ↦ if k.1 = 0 then 0 else θ₂) 1 0 =
        upsilonOptimal erratumThm6CriticalGame 0 0 := by
    intro θ₂ hθ₂
    refine ⟨fun k ↦ ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact ⟨le_rfl, hp.horizon_nonneg⟩
      · exact hθ₂
    · rw [hups, reducedSuffixAux_succ,
        dite_eq_left (by decide : erratumThm6CriticalGame.numLocks - (0 + 1) < 2)]
      change reducedStageIntegral (fun _ ↦ 1 + 0) 1 1 0 θ₂ = 0
      rw [reducedStageIntegral_def]
      split_ifs with hpos
      · simp
      · rfl
  refine ⟨hp, hrew, hth, hups, hall, ?_⟩
  have h2_mem : (2 : ℝ) ∈ Set.Icc 0 erratumThm6CriticalGame.horizon := ⟨by norm_num, le_rfl⟩
  refine ⟨fun k ↦ if k.1 = 0 then 0 else 2, (hall 2 h2_mem).1, (hall 2 h2_mem).2, ?_⟩
  rw [hth]
  norm_num

/-- Valid 2-player, 2-lock game with strictly sub-critical second-stage reward
$c_2^i = 1 < 2 = \nu$, $c_1^i = 3$, $\beta^i = 1$, and horizon $T = 4$. -/
abbrev erratumThm6PastThresholdGame : AcquisitionGameParams where
  numPlayers := 2
  numLocks := 2
  horizon := 4
  tradeoff := 2
  maxRate := fun _ ↦ 1
  reward := fun _ k ↦ if k.1 = 0 then 3 else 1

/-- Validity of `erratumThm6PastThresholdGame`. -/
theorem isValidGameParams_erratumThm6PastThresholdGame :
    IsValidGameParams erratumThm6PastThresholdGame := by
  refine ⟨by decide, by decide, by norm_num, by norm_num, fun _ ↦ by norm_num, fun _ k ↦ ?_⟩
  dsimp only [erratumThm6PastThresholdGame]
  split_ifs <;> norm_num

/-- Even when $c_2^0 \ne \nu$ ($c_2^0 = 1 < 2 = \nu$, so $\theta_2^{0*} = 0$), at any strictly
positive epoch $t \in (0, T]$ (such as $t = 1 > \theta_2^{0*}$) every threshold
$\theta_2 \in [0, t]$ satisfies $\theta_2 \le t$ and attains $\Upsilon_2^{0*}(t) = 0$, showing
that post-lock-1 optimizer uniqueness fails without the hypothesis $t < \theta_2^{i*}$. -/
theorem erratum_thm6_nonunique_past_threshold :
    IsValidGameParams erratumThm6PastThresholdGame ∧
      lockReward erratumThm6PastThresholdGame 0 1 ≠ erratumThm6PastThresholdGame.tradeoff ∧
      thetaOptPost erratumThm6PastThresholdGame 0 1 = 0 ∧
      (∀ t ∈ Set.Ioc 0 erratumThm6PastThresholdGame.horizon,
        ∀ θ₂ ∈ Set.Icc 0 t,
          (fun k : Fin erratumThm6PastThresholdGame.numLocks ↦ if k.1 = 0 then 0 else θ₂) ∈
            reducedStrategySet erratumThm6PastThresholdGame 0 ∧
          reducedSuffixAux erratumThm6PastThresholdGame 0
            (fun k ↦ if k.1 = 0 then 0 else θ₂) 1 t =
            upsilonOptimal erratumThm6PastThresholdGame 0 t) ∧
      ∃ θ ∈ reducedStrategySet erratumThm6PastThresholdGame 0,
        reducedSuffixAux erratumThm6PastThresholdGame 0 θ 1 1 =
          upsilonOptimal erratumThm6PastThresholdGame 0 1 ∧
        θ ⟨1, by decide⟩ ≠ thetaOptPost erratumThm6PastThresholdGame 0 1 := by
  have hp := isValidGameParams_erratumThm6PastThresholdGame
  have hrew_val : lockReward erratumThm6PastThresholdGame 0 1 = 1 := by
    rw [lockReward_of_lt _ _ (by decide : 1 < erratumThm6PastThresholdGame.numLocks)]
    norm_num
  have hrew_ne :
      lockReward erratumThm6PastThresholdGame 0 1 ≠ erratumThm6PastThresholdGame.tradeoff := by
    rw [hrew_val]
    norm_num
  have hth : thetaOptPost erratumThm6PastThresholdGame 0 1 = 0 := by
    apply le_antisymm
    · rw [thetaOptPost_def, optimalStageThreshold_def]
      refine csInf_le ⟨0, ?_⟩ (Or.inl ⟨⟨le_rfl, by norm_num⟩, ?_⟩)
      · rintro t (ht | rfl)
        · exact ht.1.1
        · norm_num
      · rw [hrew_val, barUpsilon_def]
        change (1 : ℝ) + barUpsilonAux erratumThm6PastThresholdGame 0 0 0 ≤ 2
        norm_num
    · exact (thetaOptPost_mem_Icc hp 0 1).1
  have hall : ∀ t ∈ Set.Ioc 0 erratumThm6PastThresholdGame.horizon,
      ∀ θ₂ ∈ Set.Icc 0 t,
        (fun k : Fin erratumThm6PastThresholdGame.numLocks ↦ if k.1 = 0 then 0 else θ₂) ∈
          reducedStrategySet erratumThm6PastThresholdGame 0 ∧
        reducedSuffixAux erratumThm6PastThresholdGame 0
          (fun k ↦ if k.1 = 0 then 0 else θ₂) 1 t =
          upsilonOptimal erratumThm6PastThresholdGame 0 t := by
    intro t ht θ₂ hθ₂
    have ht_Icc : t ∈ Set.Icc 0 erratumThm6PastThresholdGame.horizon := ⟨ht.1.le, ht.2⟩
    have hups_t : upsilonOptimal erratumThm6PastThresholdGame 0 t = 0 := by
      rw [Thm_Upsilon_two_part2 hp 0 ht_Icc]
      exact (Thm_Upsilon_two_part1 hp 0
        (by decide : 1 < erratumThm6PastThresholdGame.numLocks)).2.1 t ⟨hth ▸ ht.1.le, ht.2⟩
    refine ⟨fun k ↦ ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact ⟨le_rfl, hp.horizon_nonneg⟩
      · exact ⟨hθ₂.1, hθ₂.2.trans ht.2⟩
    · rw [hups_t, reducedSuffixAux_succ,
        dite_eq_left (by decide : erratumThm6PastThresholdGame.numLocks - (0 + 1) < 2)]
      change reducedStageIntegral _ _ _ t θ₂ = 0
      exact reducedStageIntegral_of_le hθ₂.2
  refine ⟨hp, hrew_ne, hth, hall, ?_⟩
  have h1_mem : (1 : ℝ) ∈ Set.Ioc 0 erratumThm6PastThresholdGame.horizon := by norm_num
  refine ⟨fun k ↦ if k.1 = 0 then 0 else 1,
    (hall 1 h1_mem 1 ⟨zero_le_one, le_rfl⟩).1,
    (hall 1 h1_mem 1 ⟨zero_le_one, le_rfl⟩).2, ?_⟩
  rw [hth]
  norm_num

/-! ### Counterexample 2: Non-Concavity of $\gamma^i$ When $c_1^i + \Upsilon_2^{i*}(0) < \nu$ -/

/-- Valid 2-player, 1-lock game with $c_1^i = 1 < 2 = \nu$, $\beta^i = 1$, and horizon $T = 2$. -/
abbrev erratumNonConcaveGame : AcquisitionGameParams where
  numPlayers := 2
  numLocks := 1
  horizon := 2
  tradeoff := 2
  maxRate := fun _ ↦ 1
  reward := fun _ _ ↦ 1

/-- Validity of `erratumNonConcaveGame`. -/
theorem isValidGameParams_erratumNonConcaveGame :
    IsValidGameParams erratumNonConcaveGame :=
  ⟨by decide, by decide, by norm_num, by norm_num, fun _ ↦ by norm_num, fun _ _ ↦ by norm_num⟩

/-- Closed-form evaluation $\gamma^0(\theta_1; 0) = e^{-\theta_1} - 1$ for $\theta_1 \ge 0$ in
`erratumNonConcaveGame`. -/
theorem reducedOneDimPayoff_erratumNonConcaveGame_eq {θ₁ : ℝ} (hθ₁ : 0 ≤ θ₁) :
    reducedOneDimPayoff erratumNonConcaveGame 0 θ₁ (fun _ ↦ 0) = Real.exp (-θ₁) - 1 := by
  rw [reducedOneDimPayoff_def, dite_eq_left (by decide : 0 < erratumNonConcaveGame.numLocks),
    reducedStageIntegral_zero_eq_integral hθ₁]
  have hcongr : ∫ t in (0 : ℝ)..θ₁,
      ((erratumNonConcaveGame.reward 0 ⟨0, by decide⟩ +
          upsilonOptimal erratumNonConcaveGame 0 t) *
        Real.exp (-∑ m ∈ Finset.univ.erase (0 : Fin 2),
          erratumNonConcaveGame.maxRate m * min t 0) -
        erratumNonConcaveGame.tradeoff) *
      erratumNonConcaveGame.maxRate 0 * Real.exp (-erratumNonConcaveGame.maxRate 0 * t) =
      ∫ t in (0 : ℝ)..θ₁, -Real.exp (-t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hθ₁] at ht
    rw [upsilonOptimal_eq_zero_of_numLocks_eq_one (by norm_num) rfl 0 t,
      fin2_erase_zero, Finset.sum_singleton, min_eq_right ht.1]
    norm_num
  rw [hcongr]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) θ₁,
      HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t :=
    fun t _ ↦ by simpa using (hasDerivAt_id t).neg.exp
  have hint : IntervalIntegrable (fun t : ℝ ↦ -Real.exp (-t)) volume 0 θ₁ :=
    (Real.continuous_exp.comp continuous_neg).neg.intervalIntegrable (μ := volume) 0 θ₁
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, neg_zero, Real.exp_zero]

/-- On `erratumNonConcaveGame` against $\theta_{\mathrm{opp}} = 0$, the marginal derivative
$\theta_1 \mapsto -e^{-\theta_1}$ of $\gamma^0(\theta_1; 0)$ is **strictly increasing** (rather
than strictly decreasing) on $[0, T]$. -/
theorem erratum_nonConcaveGame_deriv_strictMonoOn :
    (∀ θ₁ ∈ Set.Ioo 0 erratumNonConcaveGame.horizon,
      HasDerivAt (fun x ↦ reducedOneDimPayoff erratumNonConcaveGame 0 x (fun _ ↦ 0))
        (-Real.exp (-θ₁)) θ₁) ∧
      StrictMonoOn (fun θ₁ ↦ -Real.exp (-θ₁)) (Set.Icc 0 erratumNonConcaveGame.horizon) := by
  refine ⟨fun θ₁ hθ₁ ↦ ?_, ?_⟩
  · have hderiv : HasDerivAt (fun x : ℝ ↦ Real.exp (-x) - 1) (-Real.exp (-θ₁)) θ₁ := by
      simpa using ((hasDerivAt_id θ₁).neg.exp).sub_const 1
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hθ₁.1 hθ₁.2] with x hx
    exact reducedOneDimPayoff_erratumNonConcaveGame_eq hx.1.le
  · intro x _ y _ hxy
    have hexp : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (neg_lt_neg hxy)
    linarith

/-- On the valid game `erratumNonConcaveGame`, the one-dimensional reduced payoff
$\theta_1 \mapsto \gamma^0(\theta_1; 0)$ is **not** concave on $[0, T]$. -/
theorem erratum_reducedOneDimPayoff_not_concaveOn :
    ¬ ConcaveOn ℝ (Set.Icc 0 erratumNonConcaveGame.horizon)
      (fun θ₁ ↦ reducedOneDimPayoff erratumNonConcaveGame 0 θ₁ (fun _ ↦ 0)) := by
  intro hc
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 erratumNonConcaveGame.horizon := ⟨le_rfl, by norm_num⟩
  have h2_mem : (2 : ℝ) ∈ Set.Icc 0 erratumNonConcaveGame.horizon := ⟨by norm_num, le_rfl⟩
  have hmid := (concaveOn_iff_forall_pos.mp hc).2 h0_mem h2_mem
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have hcomb : (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 2 = 1 := by norm_num
  rw [hcomb, reducedOneDimPayoff_erratumNonConcaveGame_eq le_rfl,
    reducedOneDimPayoff_erratumNonConcaveGame_eq (by norm_num : (0 : ℝ) ≤ 2),
    reducedOneDimPayoff_erratumNonConcaveGame_eq zero_le_one, neg_zero, Real.exp_zero,
    sub_self, mul_zero, zero_add] at hmid
  have hexp2 : Real.exp (-2 : ℝ) = Real.exp (-1) ^ 2 := by
    rw [sq, ← Real.exp_add]
    norm_num
  have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  rw [hexp2] at hmid
  have hsq_pos : 0 < (Real.exp (-1 : ℝ) - 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
  nlinarith

/-! ### Counterexample 3: Multiple Pure Nash Equilibria in $G$ and Full Game (`thm_unique_NE`) -/

/-- Valid symmetric 2-player, 1-lock game with $c_1^i = 2$, $\nu = 1$, $\beta^i = 1$, and
horizon $T = 5$. -/
abbrev erratumMultipleNEGame : AcquisitionGameParams where
  numPlayers := 2
  numLocks := 1
  horizon := 5
  tradeoff := 1
  maxRate := fun _ ↦ 1
  reward := fun _ _ ↦ 2

/-- Validity of `erratumMultipleNEGame`. -/
theorem isValidGameParams_erratumMultipleNEGame :
    IsValidGameParams erratumMultipleNEGame :=
  ⟨by decide, by decide, by norm_num, by norm_num, fun _ ↦ by norm_num, fun _ _ ↦ by norm_num⟩

/-- Symmetric pure Nash equilibrium threshold profile $(\log 2, \log 2)$ of
`erratumMultipleNEGame`. -/
noncomputable def symNEProfile : Fin 2 → Fin 1 → ℝ :=
  fun _ _ ↦ Real.log 2

/-- Definitional unfolding of `symNEProfile`. -/
theorem symNEProfile_def : symNEProfile = fun _ _ ↦ Real.log 2 :=
  rfl

@[simp, grind =]
theorem symNEProfile_apply (i : Fin 2) (k : Fin 1) :
    symNEProfile i k = Real.log 2 :=
  rfl

/-- Asymmetric pure Nash equilibrium threshold profile $(\log 2, 5)$ of
`erratumMultipleNEGame`. -/
noncomputable def asymNEProfile : Fin 2 → Fin 1 → ℝ :=
  fun i _ ↦ if i = 0 then Real.log 2 else 5

/-- Definitional unfolding of `asymNEProfile`. -/
theorem asymNEProfile_def : asymNEProfile = fun i _ ↦ if i = 0 then Real.log 2 else 5 :=
  rfl

@[simp, grind =]
theorem asymNEProfile_apply (i : Fin 2) (k : Fin 1) :
    asymNEProfile i k = if i = 0 then Real.log 2 else 5 :=
  rfl

private lemma symNEProfile_mem (i : Fin 2) :
    symNEProfile i ∈ reducedStrategySet erratumMultipleNEGame i :=
  fun _ ↦ ⟨log_two_pos.le, log_two_lt_five.le⟩

private lemma asymNEProfile_mem (i : Fin 2) :
    asymNEProfile i ∈ reducedStrategySet erratumMultipleNEGame i := fun _ ↦ by
  dsimp only [asymNEProfile]
  split_ifs
  · exact ⟨log_two_pos.le, log_two_lt_five.le⟩
  · norm_num

private lemma reducedOneDimPayoff_erratumMultipleNEGame_eq
    (i : Fin 2) {θ₁ : ℝ} (hθ₁ : 0 ≤ θ₁) (θ_opp : Fin 2 → ℝ) :
    let j : Fin 2 := if i = 0 then 1 else 0
    reducedOneDimPayoff erratumMultipleNEGame i θ₁ θ_opp =
      ∫ t in (0 : ℝ)..θ₁, (2 * Real.exp (-min t (θ_opp j)) - 1) * Real.exp (-t) := by
  intro j
  rw [reducedOneDimPayoff_def, dite_eq_left (by decide : 0 < erratumMultipleNEGame.numLocks),
    reducedStageIntegral_zero_eq_integral hθ₁]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [upsilonOptimal_eq_zero_of_numLocks_eq_one (p := erratumMultipleNEGame) (by norm_num) rfl i t]
  fin_cases i
  · change ((2 + 0) * Real.exp (-∑ m ∈ Finset.univ.erase (0 : Fin 2), 1 * min t (θ_opp m)) - 1) *
        1 * Real.exp (-1 * t) =
      (2 * Real.exp (-min t (θ_opp 1)) - 1) * Real.exp (-t)
    rw [fin2_erase_zero, Finset.sum_singleton]
    ring_nf
  · change ((2 + 0) * Real.exp (-∑ m ∈ Finset.univ.erase (1 : Fin 2), 1 * min t (θ_opp m)) - 1) *
        1 * Real.exp (-1 * t) =
      (2 * Real.exp (-min t (θ_opp 0)) - 1) * Real.exp (-t)
    rw [fin2_erase_one, Finset.sum_singleton]
    ring_nf

private lemma multipleNE_integrand_strictMono_below {y : ℝ} (hy : Real.log 2 ≤ y) :
    StrictMonoOn (fun x ↦ ∫ t in (0 : ℝ)..x, (2 * Real.exp (-min t y) - 1) * Real.exp (-t))
      (Set.Icc 0 (Real.log 2)) := by
  refine strictMonoOn_integral_zero (continuous_oneLockIntegrand 2 y) fun t ht ↦ ?_
  rw [min_eq_left (ht.2.le.trans hy)]
  have hgt : 1 < 2 * Real.exp (-t) := by
    rw [← two_mul_exp_neg_log_two]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg ht.2)) (by norm_num)
  exact mul_pos (sub_pos.mpr hgt) (Real.exp_pos _)

private lemma multipleNE_integral_const_above_log_two {x : ℝ} (hx : Real.log 2 ≤ x) :
    (∫ t in (0 : ℝ)..x, (2 * Real.exp (-min t (Real.log 2)) - 1) * Real.exp (-t)) =
      ∫ t in (0 : ℝ)..Real.log 2,
        (2 * Real.exp (-min t (Real.log 2)) - 1) * Real.exp (-t) := by
  let f : ℝ → ℝ := fun t ↦ (2 * Real.exp (-min t (Real.log 2)) - 1) * Real.exp (-t)
  have hf_cont : Continuous f := continuous_oneLockIntegrand 2 (Real.log 2)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := volume) 0 (Real.log 2))
    (hf_cont.intervalIntegrable (μ := volume) (Real.log 2) x)
  have htail : ∫ t in Real.log 2..x, f t = 0 := by
    have hcongr : ∫ t in Real.log 2..x, f t = ∫ _ in Real.log 2..x, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hx] at ht
      dsimp only [f]
      rw [min_eq_right ht.1, two_mul_exp_neg_log_two, sub_self, zero_mul]
    rw [hcongr, intervalIntegral.integral_zero]
  linarith

private lemma multipleNE_integral_le_at_log_two {y x : ℝ} (hy : Real.log 2 ≤ y)
    (hx : x ∈ Set.Icc (0 : ℝ) 5) :
    (∫ t in (0 : ℝ)..x, (2 * Real.exp (-min t y) - 1) * Real.exp (-t)) ≤
      ∫ t in (0 : ℝ)..Real.log 2, (2 * Real.exp (-min t y) - 1) * Real.exp (-t) := by
  let f : ℝ → ℝ := fun t ↦ (2 * Real.exp (-min t y) - 1) * Real.exp (-t)
  have hf_cont : Continuous f := continuous_oneLockIntegrand 2 y
  rcases le_or_gt x (Real.log 2) with hle | hgt
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (multipleNE_integrand_strictMono_below hy ⟨hx.1, hle⟩
        ⟨log_two_pos.le, le_rfl⟩ hlt).le
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) 0 (Real.log 2))
      (hf_cont.intervalIntegrable (μ := volume) (Real.log 2) x)
    have htail_np : ∫ t in Real.log 2..x, f t ≤ 0 := by
      have hneg_nn : 0 ≤ ∫ t in Real.log 2..x, -f t := by
        refine intervalIntegral.integral_nonneg hgt.le fun t ht ↦ ?_
        dsimp only [f]
        have hmin : Real.log 2 ≤ min t y := le_min ht.1 hy
        have hle1 : 2 * Real.exp (-min t y) ≤ 1 := by
          rw [← two_mul_exp_neg_log_two]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hmin)) (by norm_num)
        have hnp : (2 * Real.exp (-min t y) - 1) * Real.exp (-t) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle1) (Real.exp_pos _).le
        linarith
      rw [intervalIntegral.integral_neg] at hneg_nn
      linarith
    linarith

private lemma isReducedGameBestResponse_oneLock {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (hM : p.numLocks = 1) (i : Fin p.numPlayers)
    {θ : Fin p.numPlayers → Fin p.numLocks → ℝ} (hθ : ∀ m, θ m ∈ reducedStrategySet p m)
    (hmax : ∀ x ∈ Set.Icc 0 p.horizon,
      reducedOneDimPayoff p i x (fun m ↦ θ m ⟨0, hp.numLocks_pos⟩) ≤
        reducedOneDimPayoff p i (θ i ⟨0, hp.numLocks_pos⟩)
          (fun m ↦ θ m ⟨0, hp.numLocks_pos⟩)) :
    IsReducedGameBestResponse p i θ (θ i) := by
  have hθi0 : θ i ⟨0, hp.numLocks_pos⟩ ∈ Set.Icc 0 p.horizon := hθ i ⟨0, hp.numLocks_pos⟩
  have hbr := (isReducedGameBestResponse_of_oneDim hp i hθ hθi0).mpr hmax
  have heq : (fun k : Fin p.numLocks ↦
      if k.1 = 0 then θ i ⟨0, hp.numLocks_pos⟩ else thetaOptPost p i k.1) = θ i := by
    ext k
    have hk0 : k.1 = 0 := by omega
    have hk_eq : k = ⟨0, hp.numLocks_pos⟩ := Fin.ext hk0
    rw [hk_eq, ite_eq_left rfl]
  rwa [heq] at hbr

/-- On the valid symmetric game `erratumMultipleNEGame`, `symNEProfile` $(\log 2, \log 2)$ and
`asymNEProfile` $(\log 2, 5)$ are distinct pure Nash equilibria of the reduced game $G$ that
induce distinct pure Nash equilibria of the full stochastic acquisition game, while
`asymNEProfile` violates the fixed-point equation for player 2 (`optimalStageThreshold` equals
$\log 2 \ne 5$). -/
theorem erratum_thm7_multiple_reduced_and_full_NE :
    IsValidGameParams erratumMultipleNEGame ∧
      symNEProfile ≠ asymNEProfile ∧
      IsReducedGameNashEquilibrium erratumMultipleNEGame symNEProfile ∧
      IsReducedGameNashEquilibrium erratumMultipleNEGame asymNEProfile ∧
      (fun i ↦ mtStrategy erratumMultipleNEGame i (symNEProfile i)) ≠
        (fun i ↦ mtStrategy erratumMultipleNEGame i (asymNEProfile i)) ∧
      IsFullGameNashEquilibrium erratumMultipleNEGame
        (fun i ↦ mtStrategy erratumMultipleNEGame i (symNEProfile i)) ∧
      IsFullGameNashEquilibrium erratumMultipleNEGame
        (fun i ↦ mtStrategy erratumMultipleNEGame i (asymNEProfile i)) ∧
      optimalStageThreshold
          (fun t ↦ (erratumMultipleNEGame.reward 1 0 +
              upsilonOptimal erratumMultipleNEGame 1 t) *
            Real.exp (-∑ m ∈ Finset.univ.erase (1 : Fin 2),
              erratumMultipleNEGame.maxRate m * min t (asymNEProfile m 0)))
          erratumMultipleNEGame.tradeoff erratumMultipleNEGame.horizon ≠
        asymNEProfile 1 0 := by
  have hp := isValidGameParams_erratumMultipleNEGame
  have hne_prof : symNEProfile ≠ asymNEProfile := by
    intro heq
    have hval := congr_fun (congr_fun heq 1) 0
    dsimp only [symNEProfile, asymNEProfile] at hval
    simp only [one_ne_zero, ↓reduceIte] at hval
    linarith [log_two_lt_five]
  have hsym_ne : IsReducedGameNashEquilibrium erratumMultipleNEGame symNEProfile := by
    rw [isReducedGameNashEquilibrium_iff_forall_bestResponse]
    intro i
    refine isReducedGameBestResponse_oneLock hp rfl i symNEProfile_mem fun x hx ↦ ?_
    have hs : symNEProfile i ⟨0, hp.numLocks_pos⟩ = Real.log 2 := rfl
    rw [hs, reducedOneDimPayoff_erratumMultipleNEGame_eq i hx.1,
      reducedOneDimPayoff_erratumMultipleNEGame_eq i log_two_pos.le]
    exact multipleNE_integral_le_at_log_two le_rfl hx
  have hasym_ne : IsReducedGameNashEquilibrium erratumMultipleNEGame asymNEProfile := by
    rw [isReducedGameNashEquilibrium_iff_forall_bestResponse]
    intro i
    refine isReducedGameBestResponse_oneLock hp rfl i asymNEProfile_mem fun x hx ↦ ?_
    by_cases hi : i = 0
    · subst hi
      have ha0 : asymNEProfile 0 ⟨0, hp.numLocks_pos⟩ = Real.log 2 := rfl
      rw [ha0, reducedOneDimPayoff_erratumMultipleNEGame_eq 0 hx.1,
        reducedOneDimPayoff_erratumMultipleNEGame_eq 0 log_two_pos.le]
      exact multipleNE_integral_le_at_log_two log_two_lt_five.le hx
    · have hi1 : i = 1 := by fin_cases i <;> simp_all
      subst hi1
      have ha1 : asymNEProfile 1 ⟨0, hp.numLocks_pos⟩ = 5 := rfl
      rw [ha1, reducedOneDimPayoff_erratumMultipleNEGame_eq 1 hx.1,
        reducedOneDimPayoff_erratumMultipleNEGame_eq 1 (by norm_num)]
      have hopp : asymNEProfile (if (1 : Fin 2) = 0 then 1 else 0) ⟨0, hp.numLocks_pos⟩ =
          Real.log 2 := rfl
      rw [hopp, multipleNE_integral_const_above_log_two log_two_lt_five.le]
      exact multipleNE_integral_le_at_log_two le_rfl hx
  have hne_mt : (fun i ↦ mtStrategy erratumMultipleNEGame i (symNEProfile i)) ≠
      (fun i ↦ mtStrategy erratumMultipleNEGame i (asymNEProfile i)) := by
    intro heq
    have hval := congr_fun (congr_fun (congr_fun (congr_fun heq 1) 0) initialState) 2
    rw [mtStrategy_apply, mtStrategy_apply, ite_eq_left initialState_successful,
      ite_eq_left initialState_successful, initialState_prevContact, thresholdControl_apply,
      thresholdControl_apply] at hval
    have hsym10 : symNEProfile 1 0 = Real.log 2 := rfl
    have hasym10 : asymNEProfile 1 0 = 5 := rfl
    rw [hsym10, hasym10] at hval
    have hnot : ¬ ((0 : ℝ) ≤ 2 ∧ 2 ≤ Real.log 2) := fun h ↦ not_lt.mpr h.2 log_two_lt_two
    have hyes : (0 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 5 := ⟨by norm_num, by norm_num⟩
    rw [ite_eq_right hnot, ite_eq_left hyes] at hval
    norm_num at hval
  have hfull_sym : IsFullGameNashEquilibrium erratumMultipleNEGame
      (fun i ↦ mtStrategy erratumMultipleNEGame i (symNEProfile i)) :=
    (isFullGameNashEquilibrium_mtStrategy_iff_reduced hp symNEProfile_mem).mpr hsym_ne
  have hfull_asym : IsFullGameNashEquilibrium erratumMultipleNEGame
      (fun i ↦ mtStrategy erratumMultipleNEGame i (asymNEProfile i)) :=
    (isFullGameNashEquilibrium_mtStrategy_iff_reduced hp asymNEProfile_mem).mpr hasym_ne
  have hopt_ne : optimalStageThreshold
        (fun t ↦ (erratumMultipleNEGame.reward 1 0 +
            upsilonOptimal erratumMultipleNEGame 1 t) *
          Real.exp (-∑ m ∈ Finset.univ.erase (1 : Fin 2),
            erratumMultipleNEGame.maxRate m * min t (asymNEProfile m 0)))
        erratumMultipleNEGame.tradeoff erratumMultipleNEGame.horizon ≠
      asymNEProfile 1 0 := by
    have hle : optimalStageThreshold
        (fun t ↦ (erratumMultipleNEGame.reward 1 0 +
            upsilonOptimal erratumMultipleNEGame 1 t) *
          Real.exp (-∑ m ∈ Finset.univ.erase (1 : Fin 2),
            erratumMultipleNEGame.maxRate m * min t (asymNEProfile m 0)))
        erratumMultipleNEGame.tradeoff erratumMultipleNEGame.horizon ≤ Real.log 2 := by
      rw [optimalStageThreshold_def]
      refine csInf_le ⟨0, ?_⟩ (Or.inl ⟨⟨log_two_pos.le, log_two_lt_five.le⟩, ?_⟩)
      · rintro t (ht | rfl)
        · exact ht.1.1
        · norm_num
      · rw [upsilonOptimal_eq_zero_of_numLocks_eq_one (by norm_num) rfl 1 (Real.log 2),
          fin2_erase_one, Finset.sum_singleton]
        dsimp only [erratumMultipleNEGame, asymNEProfile]
        simp only [add_zero, ↓reduceIte, one_mul, min_self, two_mul_exp_neg_log_two, le_rfl]
    have hrhs : asymNEProfile 1 0 = 5 := rfl
    rw [hrhs]
    linarith [log_two_lt_five]
  exact ⟨hp, hne_prof, hsym_ne, hasym_ne, hne_mt, hfull_sym, hfull_asym, hopt_ne⟩

/-! ### Counterexample 4: Monotone-Reward Top-Player Zero Denominator (`Eqn_NE_large_T`) -/

/-- Valid strictly monotone 2-player, 1-lock game with $c_1^0 = 3 > c_1^1 = 2 > \nu = 1$,
$\beta^i = 1$, and horizon $T = 5$. -/
abbrev erratumMonotoneTopPlayerGame : AcquisitionGameParams where
  numPlayers := 2
  numLocks := 1
  horizon := 5
  tradeoff := 1
  maxRate := fun _ ↦ 1
  reward := fun i _ ↦ if i.1 = 0 then 3 else 2

/-- Validity of `erratumMonotoneTopPlayerGame`. -/
theorem isValidGameParams_erratumMonotoneTopPlayerGame :
    IsValidGameParams erratumMonotoneTopPlayerGame := by
  refine ⟨by decide, by decide, by norm_num, by norm_num, fun _ ↦ by norm_num, fun i _ ↦ ?_⟩
  dsimp only [erratumMonotoneTopPlayerGame]
  split_ifs <;> norm_num

/-- True unique reduced-game Nash equilibrium $(5, \log 2)$ of
`erratumMonotoneTopPlayerGame`. -/
noncomputable def monotoneTopNEProfile : Fin 2 → Fin 1 → ℝ :=
  fun i _ ↦ if i = 0 then 5 else Real.log 2

/-- Definitional unfolding of `monotoneTopNEProfile`. -/
theorem monotoneTopNEProfile_def :
    monotoneTopNEProfile = fun i _ ↦ if i = 0 then 5 else Real.log 2 :=
  rfl

@[simp, grind =]
theorem monotoneTopNEProfile_apply (i : Fin 2) (k : Fin 1) :
    monotoneTopNEProfile i k = if i = 0 then 5 else Real.log 2 :=
  rfl

private lemma monotoneTopNEProfile_mem (i : Fin 2) :
    monotoneTopNEProfile i ∈ reducedStrategySet erratumMonotoneTopPlayerGame i := fun _ ↦ by
  dsimp only [monotoneTopNEProfile]
  split_ifs
  · norm_num
  · exact ⟨log_two_pos.le, log_two_lt_five.le⟩

private lemma reducedOneDimPayoff_monotoneGame_player0 {θ₁ : ℝ} (hθ₁ : 0 ≤ θ₁)
    (θ_opp : Fin 2 → ℝ) :
    reducedOneDimPayoff erratumMonotoneTopPlayerGame 0 θ₁ θ_opp =
      ∫ t in (0 : ℝ)..θ₁, (3 * Real.exp (-min t (θ_opp 1)) - 1) * Real.exp (-t) := by
  rw [reducedOneDimPayoff_def,
    dite_eq_left (by decide : 0 < erratumMonotoneTopPlayerGame.numLocks),
    reducedStageIntegral_zero_eq_integral hθ₁]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [upsilonOptimal_eq_zero_of_numLocks_eq_one (by norm_num) rfl 0 t]
  change ((3 + 0) * Real.exp (-∑ m ∈ Finset.univ.erase (0 : Fin 2), 1 * min t (θ_opp m)) - 1) *
      1 * Real.exp (-1 * t) =
    (3 * Real.exp (-min t (θ_opp 1)) - 1) * Real.exp (-t)
  rw [fin2_erase_zero, Finset.sum_singleton]
  ring_nf

private lemma reducedOneDimPayoff_monotoneGame_player1 {θ₁ : ℝ} (hθ₁ : 0 ≤ θ₁)
    (θ_opp : Fin 2 → ℝ) :
    reducedOneDimPayoff erratumMonotoneTopPlayerGame 1 θ₁ θ_opp =
      ∫ t in (0 : ℝ)..θ₁, (2 * Real.exp (-min t (θ_opp 0)) - 1) * Real.exp (-t) := by
  rw [reducedOneDimPayoff_def,
    dite_eq_left (by decide : 0 < erratumMonotoneTopPlayerGame.numLocks),
    reducedStageIntegral_zero_eq_integral hθ₁]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [upsilonOptimal_eq_zero_of_numLocks_eq_one (by norm_num) rfl 1 t]
  change ((2 + 0) * Real.exp (-∑ m ∈ Finset.univ.erase (1 : Fin 2), 1 * min t (θ_opp m)) - 1) *
      1 * Real.exp (-1 * t) =
    (2 * Real.exp (-min t (θ_opp 0)) - 1) * Real.exp (-t)
  rw [fin2_erase_one, Finset.sum_singleton]
  ring_nf

private lemma monotoneGame_player0_strictMono_vs_log_two :
    StrictMonoOn
      (fun x ↦ ∫ t in (0 : ℝ)..x, (3 * Real.exp (-min t (Real.log 2)) - 1) * Real.exp (-t))
      (Set.Icc 0 5) := by
  refine strictMonoOn_integral_zero (continuous_oneLockIntegrand 3 (Real.log 2)) fun t _ ↦ ?_
  have hle : Real.exp (-Real.log 2) ≤ Real.exp (-min t (Real.log 2)) :=
    Real.exp_le_exp.mpr (neg_le_neg (min_le_right t (Real.log 2)))
  have hval : 3 * Real.exp (-Real.log 2) = 3 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hgt : 1 < 3 * Real.exp (-min t (Real.log 2)) := by linarith
  exact mul_pos (sub_pos.mpr hgt) (Real.exp_pos _)

private lemma monotoneGame_player0_strictMono_below_log_three (y₁ : ℝ) :
    StrictMonoOn
      (fun x ↦ ∫ t in (0 : ℝ)..x, (3 * Real.exp (-min t y₁) - 1) * Real.exp (-t))
      (Set.Icc 0 (Real.log 3)) := by
  refine strictMonoOn_integral_zero (continuous_oneLockIntegrand 3 y₁) fun t ht ↦ ?_
  have hlt : min t y₁ < Real.log 3 := (min_le_left t y₁).trans_lt ht.2
  have hgt : 1 < 3 * Real.exp (-min t y₁) := by
    rw [← three_mul_exp_neg_log_three]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg hlt)) (by norm_num)
  exact mul_pos (sub_pos.mpr hgt) (Real.exp_pos _)

private lemma monotoneGame_player1_strictAnti_above_log_two {y₀ : ℝ} (hy₀ : Real.log 2 < y₀) :
    StrictAntiOn
      (fun x ↦ ∫ t in (0 : ℝ)..x, (2 * Real.exp (-min t y₀) - 1) * Real.exp (-t))
      (Set.Icc (Real.log 2) 5) := by
  refine strictAntiOn_integral_zero (continuous_oneLockIntegrand 2 y₀) fun t ht ↦ ?_
  have hgt_min : Real.log 2 < min t y₀ := lt_min ht.1 hy₀
  have hlt1 : 2 * Real.exp (-min t y₀) < 1 := by
    rw [← two_mul_exp_neg_log_two]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg hgt_min)) (by norm_num)
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt1) (Real.exp_pos _)

/-- On the strictly monotone 2-player, 1-lock game `erratumMonotoneTopPlayerGame`
($n = 2$, $M = 1$, $T = 5$, $\nu = 1$, $\beta = 1$, $c_1^0 = 3 > c_1^1 = 2 > \nu$),
evaluating the recursive monotone-reward formula at the top-reward player ($i = n - 1 = 1$,
corresponding to 0-indexed player `0`) yields denominator $(n - i - 1)\beta = 0$ and strictly
positive numerator $-\log(\nu / c_1^0) - \beta \log(c_1^1 / \nu) = \log(3 / 2) > 0$, whereas
the game admits the **unique** reduced-game Nash equilibrium `monotoneTopNEProfile` with
$\theta_1^1 = \log 2$ and $\theta_1^0 = 5 = T$. -/
theorem erratum_eqn_NE_large_T_top_player_zero_denom :
    IsValidGameParams erratumMonotoneTopPlayerGame ∧
      ((erratumMonotoneTopPlayerGame.numPlayers : ℝ) - 1 - 1) *
        erratumMonotoneTopPlayerGame.maxRate 0 = 0 ∧
      -Real.log (erratumMonotoneTopPlayerGame.tradeoff /
          erratumMonotoneTopPlayerGame.reward 0 0) -
        erratumMonotoneTopPlayerGame.maxRate 0 *
          Real.log (erratumMonotoneTopPlayerGame.reward 1 0 /
            erratumMonotoneTopPlayerGame.tradeoff) = Real.log (3 / 2) ∧
      0 < Real.log (3 / 2) ∧
      IsReducedGameNashEquilibrium erratumMonotoneTopPlayerGame monotoneTopNEProfile ∧
      ∀ θ : Fin 2 → Fin 1 → ℝ,
        IsReducedGameNashEquilibrium erratumMonotoneTopPlayerGame θ →
        θ = monotoneTopNEProfile := by
  have hp := isValidGameParams_erratumMonotoneTopPlayerGame
  have hdenom : ((erratumMonotoneTopPlayerGame.numPlayers : ℝ) - 1 - 1) *
      erratumMonotoneTopPlayerGame.maxRate 0 = 0 := by
    norm_num
  have hnum : -Real.log (erratumMonotoneTopPlayerGame.tradeoff /
        erratumMonotoneTopPlayerGame.reward 0 0) -
      erratumMonotoneTopPlayerGame.maxRate 0 *
        Real.log (erratumMonotoneTopPlayerGame.reward 1 0 /
          erratumMonotoneTopPlayerGame.tradeoff) = Real.log (3 / 2) := by
    have hr0 : erratumMonotoneTopPlayerGame.reward 0 0 = 3 := rfl
    have hr1 : erratumMonotoneTopPlayerGame.reward 1 0 = 2 := rfl
    have ht0 : erratumMonotoneTopPlayerGame.tradeoff = 1 := rfl
    have hm0 : erratumMonotoneTopPlayerGame.maxRate 0 = 1 := rfl
    rw [hr0, hr1, ht0, hm0, div_one, one_mul, Real.log_div one_ne_zero (by norm_num),
      Real.log_one, zero_sub, neg_neg, ← Real.log_div (by norm_num) (by norm_num)]
  have hnum_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hne_exists :
      IsReducedGameNashEquilibrium erratumMonotoneTopPlayerGame monotoneTopNEProfile := by
    rw [isReducedGameNashEquilibrium_iff_forall_bestResponse]
    intro i
    refine isReducedGameBestResponse_oneLock hp rfl i monotoneTopNEProfile_mem fun x hx ↦ ?_
    by_cases hi : i = 0
    · subst hi
      have hm0 : monotoneTopNEProfile 0 ⟨0, hp.numLocks_pos⟩ = 5 := rfl
      have hm1 : monotoneTopNEProfile 1 ⟨0, hp.numLocks_pos⟩ = Real.log 2 := rfl
      rw [hm0, reducedOneDimPayoff_monotoneGame_player0 hx.1,
        reducedOneDimPayoff_monotoneGame_player0 (by norm_num), hm1]
      rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · exact le_rfl
      · exact (monotoneGame_player0_strictMono_vs_log_two hx ⟨by norm_num, le_rfl⟩ hlt).le
    · have hi1 : i = 1 := by fin_cases i <;> simp_all
      subst hi1
      have hm0 : monotoneTopNEProfile 0 ⟨0, hp.numLocks_pos⟩ = 5 := rfl
      have hm1 : monotoneTopNEProfile 1 ⟨0, hp.numLocks_pos⟩ = Real.log 2 := rfl
      rw [hm1, reducedOneDimPayoff_monotoneGame_player1 hx.1,
        reducedOneDimPayoff_monotoneGame_player1 log_two_pos.le, hm0]
      exact multipleNE_integral_le_at_log_two log_two_lt_five.le hx
  refine ⟨hp, hdenom, hnum, hnum_pos, hne_exists, fun θ hθ_ne ↦ ?_⟩
  rw [isReducedGameNashEquilibrium_iff_forall_bestResponse] at hθ_ne
  have hθ_mem : ∀ m, θ m ∈ reducedStrategySet erratumMonotoneTopPlayerGame m :=
    fun m ↦ (hθ_ne m).1
  have hbr0 : ∀ x ∈ Set.Icc (0 : ℝ) 5,
      reducedOneDimPayoff erratumMonotoneTopPlayerGame 0 x (fun m ↦ θ m 0) ≤
        reducedOneDimPayoff erratumMonotoneTopPlayerGame 0 (θ 0 0) (fun m ↦ θ m 0) := by
    have h0_eq : (fun k : Fin 1 ↦
        if k.1 = 0 then θ 0 0 else thetaOptPost erratumMonotoneTopPlayerGame 0 k.1) = θ 0 := by
      ext k; fin_cases k; rfl
    have hbr := hθ_ne 0
    rw [← h0_eq] at hbr
    exact (isReducedGameBestResponse_of_oneDim hp 0 hθ_mem (hθ_mem 0 0)).mp hbr
  have hbr1 : ∀ x ∈ Set.Icc (0 : ℝ) 5,
      reducedOneDimPayoff erratumMonotoneTopPlayerGame 1 x (fun m ↦ θ m 0) ≤
        reducedOneDimPayoff erratumMonotoneTopPlayerGame 1 (θ 1 0) (fun m ↦ θ m 0) := by
    have h1_eq : (fun k : Fin 1 ↦
        if k.1 = 0 then θ 1 0 else thetaOptPost erratumMonotoneTopPlayerGame 1 k.1) = θ 1 := by
      ext k; fin_cases k; rfl
    have hbr := hθ_ne 1
    rw [← h1_eq] at hbr
    exact (isReducedGameBestResponse_of_oneDim hp 1 hθ_mem (hθ_mem 1 0)).mp hbr
  have hθ0_mem : θ 0 0 ∈ Set.Icc (0 : ℝ) 5 := hθ_mem 0 0
  have hθ1_mem : θ 1 0 ∈ Set.Icc (0 : ℝ) 5 := hθ_mem 1 0
  have hθ0_ge_log3 : Real.log 3 ≤ θ 0 0 := by
    by_contra hlt_not
    have hlt : θ 0 0 < Real.log 3 := not_le.mp hlt_not
    have hle := hbr0 (Real.log 3) ⟨log_three_pos.le, log_three_lt_five.le⟩
    rw [reducedOneDimPayoff_monotoneGame_player0 log_three_pos.le,
      reducedOneDimPayoff_monotoneGame_player0 hθ0_mem.1] at hle
    have hstrict := monotoneGame_player0_strictMono_below_log_three (θ 1 0)
      ⟨hθ0_mem.1, hlt.le⟩ ⟨log_three_pos.le, le_rfl⟩ hlt
    linarith
  have hθ0_gt_log2 : Real.log 2 < θ 0 0 := log_two_lt_log_three.trans_le hθ0_ge_log3
  have hθ1_eq : θ 1 0 = Real.log 2 := by
    have hle := hbr1 (Real.log 2) ⟨log_two_pos.le, log_two_lt_five.le⟩
    rw [reducedOneDimPayoff_monotoneGame_player1 log_two_pos.le,
      reducedOneDimPayoff_monotoneGame_player1 hθ1_mem.1] at hle
    rcases lt_trichotomy (θ 1 0) (Real.log 2) with hlt | heq | hgt
    · have hstrict := multipleNE_integrand_strictMono_below hθ0_gt_log2.le
        ⟨hθ1_mem.1, hlt.le⟩ ⟨log_two_pos.le, le_rfl⟩ hlt
      linarith
    · exact heq
    · have hstrict := monotoneGame_player1_strictAnti_above_log_two hθ0_gt_log2
        ⟨le_rfl, log_two_lt_five.le⟩ ⟨hgt.le, hθ1_mem.2⟩ hgt
      linarith
  have hθ0_eq : θ 0 0 = 5 := by
    have hle := hbr0 5 ⟨by norm_num, le_rfl⟩
    rw [reducedOneDimPayoff_monotoneGame_player0 (by norm_num),
      reducedOneDimPayoff_monotoneGame_player0 hθ0_mem.1, hθ1_eq] at hle
    rcases eq_or_lt_of_le hθ0_mem.2 with heq | hlt
    · exact heq
    · have hstrict := monotoneGame_player0_strictMono_vs_log_two hθ0_mem ⟨by norm_num, le_rfl⟩ hlt
      linarith
  ext i k
  fin_cases k
  fin_cases i
  · simpa [monotoneTopNEProfile] using hθ0_eq
  · simpa [monotoneTopNEProfile] using hθ1_eq

end Papers.arxiv_2009_02053

end
