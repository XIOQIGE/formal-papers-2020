module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guidan Yao, Ahmed M. Bedewy, Ness B.
   Shroff, "Battle between Rate and Error in Minimizing Age of Information", arXiv:2012.09351
   (v1), https://arxiv.org/abs/2012.09351. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_09351.CostEquivalence

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Discounted MDP Optimality Equation, Value Iteration, Monotonicity, and Threshold Structure

This module formalizes the infinite-horizon $\alpha$-discounted cost MDP for two-rate status
updating, proving Proposition 1 (`DISC_EXIST`), Lemma 5 (`mono`), and Lemma 2 (`THRESHOLD`) of
Guidan Yao, Ahmed M. Bedewy, and Ness B. Shroff, *"Battle between Rate and Error in Minimizing Age
of Information"* (`arXiv:2012.09351v1`).

## Main declarations

- `discCostFrom`, `optDiscCost`: total expected $\alpha$-discounted cost $V^\alpha(a; \pi)$ and
  optimal $\alpha$-discounted value function $V^\alpha(a) = \inf_\pi V^\alpha(a; \pi)$.
- `weightFun`, `qVal`, `bellmanOp`, `valIter`: weighted-norm weight $w(a) = \max(a d_1 + d_1^2/2,
  1)$, Bellman Q-factor $Q^\alpha(a, u)$, Bellman operator $T^\alpha$, and value iteration
  $V_n^\alpha$ initialized at $V_0^\alpha(a) = \frac{d_1 - d_2}{\alpha(p_2 - p_1)} a$.
- `optDiscCost_bellman`, `stationary_disc_optimal`, `tendsto_valIter_optDiscCost`: Proposition 1
  (`DISC_EXIST` (a)–(c)), establishing the Bellman optimality equation, optimality of the greedy
  stationary deterministic policy, and convergence of value iteration.
- `optDiscCost_monotone`: Lemma 5 (`mono`), proving $a_1 \le a_2 \implies V^\alpha(a_1) \le
  V^\alpha(a_2)$.
- `qVal_diff_antitone_of_le`, `qVal_diff_monotone_of_ge`, `discOptPolicyLowAfter_antitone`,
  `discOptPolicyHighAfter_monotone`: Lemma 2 (`THRESHOLD` (i)–(ii)), establishing submodularity /
  supermodularity of $Q^\alpha(a, u)$ and threshold structure of the $\alpha$-discounted optimal
  policy.

## Source correspondence

- `structure_algo.tex` (Section 4.1.2 `\label{proof}`, Proposition `DISC_EXIST`, Lemma `THRESHOLD`).
- `appendix1.tex` (Appendix B `\label{proposition}`, Proof of
  Proposition `DISC_EXIST`).
- `appendix2.tex` (Appendix C `\label{discount_threshold}`, Proof of
  Lemma `THRESHOLD`).
- `appendix3.tex` (Appendix E `\label{app1}`, Lemma `mono`).
-/

@[expose] public section

namespace Papers.arxiv_2012_09351

open MeasureTheory Filter Topology ProbabilityTheory

section DiscountedMDP

/-- Total expected $\alpha$-discounted cost $V^\alpha(a_0; \pi)$ under a causal policy $\pi$. -/
noncomputable def discCostFrom (d₁ d₂ p₁ p₂ : ℝ) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (π : CausalPolicy d₁ d₂)
    (a₀ : AgeState d₁ d₂) (β α : ℝ) : ℝ :=
  Filter.limsup (fun n : ℕ ↦
    ∑ i ∈ Finset.range n, α ^ i *
      ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β
        ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀)) Filter.atTop

/-- Optimal total expected $\alpha$-discounted cost
$V^\alpha(a_0) = \inf_\pi V^\alpha(a_0; \pi)$. -/
noncomputable def optDiscCost (d₁ d₂ p₁ p₂ : ℝ) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (a₀ : AgeState d₁ d₂) (β α : ℝ) : ℝ :=
  ⨅ π : CausalPolicy d₁ d₂, discCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ β α

/-- Lyapunov weight function $w(a) = \max(a d_1 + \frac{1}{2} d_1^2, 1)$ on $\mathcal{S}$. -/
noncomputable def weightFun (d₁ : ℝ) {d₂ : ℝ} (a : AgeState d₁ d₂) : ℝ :=
  max ((a : ℝ) * d₁ + 1 / 2 * d₁ ^ 2) 1

lemma weightFun_def (d₁ : ℝ) {d₂ : ℝ} (a : AgeState d₁ d₂) :
    weightFun d₁ a = max ((a : ℝ) * d₁ + 1 / 2 * d₁ ^ 2) 1 := rfl

lemma one_le_weightFun (d₁ : ℝ) {d₂ : ℝ} (a : AgeState d₁ d₂) : 1 ≤ weightFun d₁ a :=
  le_max_right _ _

lemma weightFun_pos (d₁ : ℝ) {d₂ : ℝ} (a : AgeState d₁ d₂) : 0 < weightFun d₁ a :=
  lt_of_lt_of_le zero_lt_one (one_le_weightFun d₁ a)

lemma weightFun_monotone {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) {a₁ a₂ : AgeState d₁ d₂}
    (h : a₁ ≤ a₂) : weightFun d₁ a₁ ≤ weightFun d₁ a₂ :=
  max_le_max (add_le_add (mul_le_mul_of_nonneg_right (h : (a₁ : ℝ) ≤ a₂) hd₁) le_rfl) le_rfl

lemma abs_instCost_le_weight {d₁ d₂ : ℝ} (hd₂ : 0 ≤ d₂) (hd₁₂ : d₂ ≤ d₁)
    (a : AgeState d₁ d₂) (u : Fin 2) (β : ℝ) :
    |instCost d₁ d₂ a u β| ≤ (1 + max (d₁ * |β|) 1) * weightFun d₁ a := by
  have hd₁ : 0 ≤ d₁ := hd₂.trans hd₁₂
  have ha_nn := AgeState.nonneg hd₁ hd₂ a
  have hd_nn := delay_nonneg hd₁ hd₂ u
  have hd_le := delay_le_left hd₁₂ u
  have hw_ge1 := one_le_weightFun d₁ a
  have hw_ge_lin : (a : ℝ) * d₁ + 1 / 2 * d₁ ^ 2 ≤ weightFun d₁ a := le_max_left _ _
  have hμ_ge1 : 1 ≤ max (d₁ * |β|) 1 := le_max_right _ _
  have hμ_ge_b : d₁ * |β| ≤ max (d₁ * |β|) 1 := le_max_left _ _
  rw [instCost_def, abs_le]
  constructor
  · have h1 : -(d₁ * |β|) ≤ -β * delay d₁ d₂ u := by
      have hmul : β * delay d₁ d₂ u ≤ d₁ * |β| :=
        calc β * delay d₁ d₂ u ≤ |β * delay d₁ d₂ u| := le_abs_self _
          _ = |β| * |delay d₁ d₂ u| := abs_mul _ _
          _ = |β| * delay d₁ d₂ u := by rw [abs_of_nonneg hd_nn]
          _ ≤ |β| * d₁ := mul_le_mul_of_nonneg_left hd_le (abs_nonneg β)
          _ = d₁ * |β| := mul_comm _ _
      linarith
    have h2 : -((1 + max (d₁ * |β|) 1) * weightFun d₁ a) ≤ -(d₁ * |β|) := by
      have hmul : d₁ * |β| ≤ (1 + max (d₁ * |β|) 1) * weightFun d₁ a :=
        calc d₁ * |β| = (d₁ * |β|) * 1 := (mul_one _).symm
          _ ≤ (1 + max (d₁ * |β|) 1) * weightFun d₁ a :=
            mul_le_mul (by linarith) hw_ge1 zero_le_one (by positivity)
      linarith
    have h3 : 0 ≤ (a : ℝ) * delay d₁ d₂ u + 1 / 2 * (delay d₁ d₂ u) ^ 2 := by positivity
    linarith
  · have h1 : ((a : ℝ) - β) * delay d₁ d₂ u + 1 / 2 * (delay d₁ d₂ u) ^ 2 ≤
        ((a : ℝ) * d₁ + 1 / 2 * d₁ ^ 2) + d₁ * |β| := by
      have had : (a : ℝ) * delay d₁ d₂ u ≤ (a : ℝ) * d₁ :=
        mul_le_mul_of_nonneg_left hd_le ha_nn
      have hsq : (delay d₁ d₂ u) ^ 2 ≤ d₁ ^ 2 :=
        sq_le_sq' (by linarith) hd_le
      have hbd : -β * delay d₁ d₂ u ≤ d₁ * |β| :=
        (le_abs_self _).trans (by
          rw [abs_mul, abs_neg, abs_of_nonneg hd_nn]
          exact (mul_le_mul_of_nonneg_left hd_le (abs_nonneg β)).trans_eq (mul_comm _ _))
      linarith
    have h2 : d₁ * |β| ≤ max (d₁ * |β|) 1 * weightFun d₁ a :=
      calc d₁ * |β| = (d₁ * |β|) * 1 := (mul_one _).symm
        _ ≤ max (d₁ * |β|) 1 * weightFun d₁ a :=
          mul_le_mul hμ_ge_b hw_ge1 zero_le_one (le_trans zero_le_one hμ_ge1)
    have h3 : ((a : ℝ) * d₁ + 1 / 2 * d₁ ^ 2) + d₁ * |β| ≤
        (1 + max (d₁ * |β|) 1) * weightFun d₁ a := by
      have heq : (1 + max (d₁ * |β|) 1) * weightFun d₁ a =
          weightFun d₁ a + max (d₁ * |β|) 1 * weightFun d₁ a := by ring
      linarith
    exact h1.trans h3

lemma weightFun_add_nat_mul_le {d₁ d₂ : ℝ} (hd₂ : 0 ≤ d₂) (hd₁₂ : d₂ ≤ d₁)
    (a : AgeState d₁ d₂) (l : ℕ) :
    max (((a : ℝ) + l * d₁) * d₁ + 1 / 2 * d₁ ^ 2) 1 ≤
      (2 * (l : ℝ) + 1 + l * d₁ ^ 2) * weightFun d₁ a := by
  have hd₁ : 0 ≤ d₁ := hd₂.trans hd₁₂
  have ha_nn := AgeState.nonneg hd₁ hd₂ a
  have hw_ge1 := one_le_weightFun d₁ a
  have hw_lin : (a : ℝ) * d₁ + 1 / 2 * d₁ ^ 2 ≤ weightFun d₁ a := le_max_left _ _
  have hpos_extra : 0 ≤ 2 * (l : ℝ) + l * d₁ ^ 2 := by positivity
  refine max_le ?_ (by nlinarith)
  by_cases h1 : (a : ℝ) * d₁ + 1 / 2 * d₁ ^ 2 ≤ 1
  · have had : (a : ℝ) * d₁ ≤ 1 - 1 / 2 * d₁ ^ 2 := by linarith
    calc ((a : ℝ) + l * d₁) * d₁ + 1 / 2 * d₁ ^ 2
      _ = (a : ℝ) * d₁ + l * d₁ ^ 2 + 1 / 2 * d₁ ^ 2 := by ring
      _ ≤ (1 - 1 / 2 * d₁ ^ 2) + l * d₁ ^ 2 + 1 / 2 * d₁ ^ 2 := by linarith
      _ = 1 + l * d₁ ^ 2 := by ring
      _ ≤ 2 * (l : ℝ) + 1 + l * d₁ ^ 2 := by linarith [show (0 : ℝ) ≤ 2 * l by positivity]
      _ = (2 * (l : ℝ) + 1 + l * d₁ ^ 2) * 1 := (mul_one _).symm
      _ ≤ (2 * (l : ℝ) + 1 + l * d₁ ^ 2) * weightFun d₁ a :=
        mul_le_mul_of_nonneg_left hw_ge1 (by positivity)
  · push Not at h1
    have hdiff : ((a : ℝ) + l * d₁) * d₁ + 1 / 2 * d₁ ^ 2 ≤
        (2 * (l : ℝ) + 1 + l * d₁ ^ 2) * ((a : ℝ) * d₁ + 1 / 2 * d₁ ^ 2) := by
      have hextra : 0 ≤ 2 * (l : ℝ) * (a : ℝ) * d₁ + l * (a : ℝ) * d₁ ^ 3 +
          1 / 2 * l * d₁ ^ 4 := by positivity
      linarith
    exact hdiff.trans (mul_le_mul_of_nonneg_left hw_lin (by positivity))

/-- Bellman Q-factor $Q^\alpha(a, u)$ for value function `f : AgeState d₁ d₂ → ℝ`. -/
noncomputable def qVal (d₁ d₂ p₁ p₂ β α : ℝ)
    (f : AgeState d₁ d₂ → ℝ) (a : AgeState d₁ d₂) (u : Fin 2) : ℝ :=
  instCost d₁ d₂ a u β +
    α * errProb p₁ p₂ u * f (AgeState.addDelay d₁ d₂ a u) +
    α * (1 - errProb p₁ p₂ u) * f (AgeState.ofDelay d₁ d₂ u)

lemma qVal_def (d₁ d₂ p₁ p₂ β α : ℝ) (f : AgeState d₁ d₂ → ℝ) (a : AgeState d₁ d₂) (u : Fin 2) :
    qVal d₁ d₂ p₁ p₂ β α f a u =
      instCost d₁ d₂ a u β +
        α * errProb p₁ p₂ u * f (AgeState.addDelay d₁ d₂ a u) +
        α * (1 - errProb p₁ p₂ u) * f (AgeState.ofDelay d₁ d₂ u) := rfl

/-- Bellman optimality operator $(T^\alpha f)(a) = \min_{u \in \mathrm{Fin}\,2} Q^\alpha(a, u)$. -/
noncomputable def bellmanOp (d₁ d₂ p₁ p₂ β α : ℝ)
    (f : AgeState d₁ d₂ → ℝ) (a : AgeState d₁ d₂) : ℝ :=
  min (qVal d₁ d₂ p₁ p₂ β α f a 0) (qVal d₁ d₂ p₁ p₂ β α f a 1)

lemma bellmanOp_def (d₁ d₂ p₁ p₂ β α : ℝ) (f : AgeState d₁ d₂ → ℝ) (a : AgeState d₁ d₂) :
    bellmanOp d₁ d₂ p₁ p₂ β α f a =
      min (qVal d₁ d₂ p₁ p₂ β α f a 0) (qVal d₁ d₂ p₁ p₂ β α f a 1) := rfl

/-- Fixed-policy Bellman operator $(T_\zeta^\alpha f)(a) = Q^\alpha(a, \zeta(a))$. -/
noncomputable def policyBellmanOp (d₁ d₂ p₁ p₂ β α : ℝ) (ζ : StationaryPolicy d₁ d₂)
    (f : AgeState d₁ d₂ → ℝ) (a : AgeState d₁ d₂) : ℝ :=
  qVal d₁ d₂ p₁ p₂ β α f a (ζ a)

lemma bellmanOp_le_qVal (d₁ d₂ p₁ p₂ β α : ℝ) (f : AgeState d₁ d₂ → ℝ)
    (a : AgeState d₁ d₂) (u : Fin 2) :
    bellmanOp d₁ d₂ p₁ p₂ β α f a ≤ qVal d₁ d₂ p₁ p₂ β α f a u := by
  fin_cases u
  · exact min_le_left _ _
  · exact min_le_right _ _

lemma qVal_monotone {d₁ d₂ p₁ p₂ β α : ℝ} (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hα₀ : 0 ≤ α)
    {f g : AgeState d₁ d₂ → ℝ} (hfg : ∀ a, f a ≤ g a) (a : AgeState d₁ d₂) (u : Fin 2) :
    qVal d₁ d₂ p₁ p₂ β α f a u ≤ qVal d₁ d₂ p₁ p₂ β α g a u := by
  have hp₀ := errProb_nonneg hp₁₀ hp₂₀ u
  have hp₁ := errProb_le_one hp₁₁ hp₂₁ u
  have h1 : α * errProb p₁ p₂ u * f (AgeState.addDelay d₁ d₂ a u) ≤
      α * errProb p₁ p₂ u * g (AgeState.addDelay d₁ d₂ a u) :=
    mul_le_mul_of_nonneg_left (hfg _) (mul_nonneg hα₀ hp₀)
  have h2 : α * (1 - errProb p₁ p₂ u) * f (AgeState.ofDelay d₁ d₂ u) ≤
      α * (1 - errProb p₁ p₂ u) * g (AgeState.ofDelay d₁ d₂ u) :=
    mul_le_mul_of_nonneg_left (hfg _) (mul_nonneg hα₀ (sub_nonneg.mpr hp₁))
  dsimp only [qVal]
  linarith

lemma bellmanOp_monotone {d₁ d₂ p₁ p₂ β α : ℝ} (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hα₀ : 0 ≤ α)
    {f g : AgeState d₁ d₂ → ℝ} (hfg : ∀ a, f a ≤ g a) (a : AgeState d₁ d₂) :
    bellmanOp d₁ d₂ p₁ p₂ β α f a ≤ bellmanOp d₁ d₂ p₁ p₂ β α g a :=
  min_le_min (qVal_monotone hp₁₀ hp₁₁ hp₂₀ hp₂₁ hα₀ hfg a 0)
    (qVal_monotone hp₁₀ hp₁₁ hp₂₀ hp₂₁ hα₀ hfg a 1)

private lemma abs_sub_bellmanOp_iterate_le {d₁ d₂ p₁ p₂ β α : ℝ}
    (hd₂ : 0 ≤ d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hα₀ : 0 ≤ α)
    {f g : AgeState d₁ d₂ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hfg : ∀ a, |f a - g a| ≤ C * weightFun d₁ a) (m : ℕ) (a : AgeState d₁ d₂) :
    |(bellmanOp d₁ d₂ p₁ p₂ β α)^[m] f a - (bellmanOp d₁ d₂ p₁ p₂ β α)^[m] g a| ≤
      α ^ m * C * max (((a : ℝ) + m * d₁) * d₁ + 1 / 2 * d₁ ^ 2) 1 := by
  have hd₁ : 0 ≤ d₁ := hd₂.trans hd₁₂
  induction m generalizing a with
  | zero => simpa [weightFun] using hfg a
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hq : ∀ u : Fin 2,
        |qVal d₁ d₂ p₁ p₂ β α ((bellmanOp d₁ d₂ p₁ p₂ β α)^[m] f) a u -
         qVal d₁ d₂ p₁ p₂ β α ((bellmanOp d₁ d₂ p₁ p₂ β α)^[m] g) a u| ≤
        α ^ (m + 1) * C * max (((a : ℝ) + (m + 1 : ℕ) * d₁) * d₁ + 1 / 2 * d₁ ^ 2) 1 := by
      intro u
      set F := (bellmanOp d₁ d₂ p₁ p₂ β α)^[m] f
      set G := (bellmanOp d₁ d₂ p₁ p₂ β α)^[m] g
      set p := errProb p₁ p₂ u
      have hp₀ := errProb_nonneg hp₁₀ hp₂₀ u
      have hp₁ := errProb_le_one hp₁₁ hp₂₁ u
      have ha_nn := AgeState.nonneg hd₁ hd₂ a
      have hd_le := delay_le_left hd₁₂ u
      set W := max (((a : ℝ) + (m + 1 : ℕ) * d₁) * d₁ + 1 / 2 * d₁ ^ 2) 1
      have hcoe1 : ((AgeState.addDelay d₁ d₂ a u : AgeState d₁ d₂) : ℝ) + m * d₁ ≤
          (a : ℝ) + (m + 1 : ℕ) * d₁ := by
        simp only [AgeState.coe_addDelay, Nat.cast_add, Nat.cast_one]; linarith
      have h1 : |F (AgeState.addDelay d₁ d₂ a u) - G (AgeState.addDelay d₁ d₂ a u)| ≤
          α ^ m * C * W :=
        (ih (AgeState.addDelay d₁ d₂ a u)).trans (mul_le_mul_of_nonneg_left
          (max_le_max (add_le_add (mul_le_mul_of_nonneg_right hcoe1 hd₁) le_rfl) le_rfl)
          (mul_nonneg (pow_nonneg hα₀ m) hC))
      have hcoe2 : ((AgeState.ofDelay d₁ d₂ u : AgeState d₁ d₂) : ℝ) + m * d₁ ≤
          (a : ℝ) + (m + 1 : ℕ) * d₁ := by
        simp only [AgeState.coe_ofDelay, Nat.cast_add, Nat.cast_one]; linarith
      have h2 : |F (AgeState.ofDelay d₁ d₂ u) - G (AgeState.ofDelay d₁ d₂ u)| ≤
          α ^ m * C * W :=
        (ih (AgeState.ofDelay d₁ d₂ u)).trans (mul_le_mul_of_nonneg_left
          (max_le_max (add_le_add (mul_le_mul_of_nonneg_right hcoe2 hd₁) le_rfl) le_rfl)
          (mul_nonneg (pow_nonneg hα₀ m) hC))
      have hdiff : qVal d₁ d₂ p₁ p₂ β α F a u - qVal d₁ d₂ p₁ p₂ β α G a u =
          α * (p * (F (AgeState.addDelay d₁ d₂ a u) - G (AgeState.addDelay d₁ d₂ a u)) +
            (1 - p) * (F (AgeState.ofDelay d₁ d₂ u) - G (AgeState.ofDelay d₁ d₂ u))) := by
        dsimp only [qVal, p]; ring
      rw [hdiff, abs_mul, abs_of_nonneg hα₀]
      calc α * |p * (F (AgeState.addDelay d₁ d₂ a u) - G (AgeState.addDelay d₁ d₂ a u)) +
            (1 - p) * (F (AgeState.ofDelay d₁ d₂ u) - G (AgeState.ofDelay d₁ d₂ u))|
        _ ≤ α * (|p * (F (AgeState.addDelay d₁ d₂ a u) - G (AgeState.addDelay d₁ d₂ a u))| +
            |(1 - p) * (F (AgeState.ofDelay d₁ d₂ u) - G (AgeState.ofDelay d₁ d₂ u))|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) hα₀
        _ = α * (p * |F (AgeState.addDelay d₁ d₂ a u) - G (AgeState.addDelay d₁ d₂ a u)| +
            (1 - p) * |F (AgeState.ofDelay d₁ d₂ u) - G (AgeState.ofDelay d₁ d₂ u)|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hp₀, abs_of_nonneg (sub_nonneg.mpr hp₁)]
        _ ≤ α * (p * (α ^ m * C * W) + (1 - p) * (α ^ m * C * W)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left h1 hp₀)
            (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hp₁))) hα₀
        _ = α ^ (m + 1) * C * W := by rw [pow_succ']; ring
    rw [bellmanOp, bellmanOp]
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (hq 0) (hq 1))

private lemma summable_alpha_mul_poly (d₁ α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    Summable (fun k : ℕ ↦ α ^ k * (2 * (k : ℝ) + 1 + k * d₁ ^ 2)) := by
  have hnorm : ‖α‖ < 1 := by rw [Real.norm_of_nonneg hα₀]; exact hα₁
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.mul_left (2 + d₁ ^ 2)
  have h2 := summable_geometric_of_lt_one hα₀ hα₁
  have hrew : (fun k : ℕ ↦ α ^ k * (2 * (k : ℝ) + 1 + k * d₁ ^ 2)) =
      fun k : ℕ ↦ (2 + d₁ ^ 2) * ((k : ℝ) * α ^ k) + α ^ k := by
    ext k; ring
  rw [hrew]
  exact h1.add h2

private lemma bellmanOp_cauchy_and_fixedPoint {d₁ d₂ p₁ p₂ β α : ℝ}
    (hd₂ : 0 ≤ d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    ∃ V : AgeState d₁ d₂ → ℝ, ∃ K : ℝ, 0 ≤ K ∧
      (∀ a, |V a| ≤ K * weightFun d₁ a) ∧
      (∀ a, bellmanOp d₁ d₂ p₁ p₂ β α V a = V a) ∧
      (∀ (f₀ : AgeState d₁ d₂ → ℝ) (C₀ : ℝ), 0 ≤ C₀ →
        (∀ a, |f₀ a| ≤ C₀ * weightFun d₁ a) →
        ∀ a, Tendsto (fun n : ℕ ↦ (bellmanOp d₁ d₂ p₁ p₂ β α)^[n] f₀ a)
          Filter.atTop (𝓝 (V a))) := by
  set T := bellmanOp d₁ d₂ p₁ p₂ β α
  set μ := 1 + max (d₁ * |β|) 1
  have hμ_nn : 0 ≤ μ := by positivity
  have hT0 : ∀ a, |T 0 a - (0 : AgeState d₁ d₂ → ℝ) a| ≤ μ * weightFun d₁ a := by
    intro a
    dsimp only [T, bellmanOp]
    rw [Pi.zero_apply, sub_zero]
    have hq : ∀ u : Fin 2, |qVal d₁ d₂ p₁ p₂ β α 0 a u| ≤ μ * weightFun d₁ a := fun u ↦ by
      simpa [qVal, μ] using abs_instCost_le_weight hd₂ hd₁₂ a u β
    rcases min_cases (qVal d₁ d₂ p₁ p₂ β α 0 a 0) (qVal d₁ d₂ p₁ p₂ β α 0 a 1) with
      ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmin] <;> exact hq _
  set c : ℕ → ℝ := fun k ↦ μ * (α ^ k * (2 * (k : ℝ) + 1 + k * d₁ ^ 2))
  have hc_sum : Summable c := (summable_alpha_mul_poly d₁ α hα₀ hα₁).mul_left μ
  have hstep : ∀ k : ℕ, ∀ a, |T^[k + 1] 0 a - T^[k] 0 a| ≤ c k * weightFun d₁ a := by
    intro k a
    have heq : T^[k + 1] 0 a = T^[k] (T 0) a := Function.iterate_succ_apply T k 0 ▸ rfl
    rw [heq]
    calc |T^[k] (T 0) a - T^[k] 0 a|
      _ ≤ α ^ k * μ * max (((a : ℝ) + k * d₁) * d₁ + 1 / 2 * d₁ ^ 2) 1 :=
        abs_sub_bellmanOp_iterate_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hα₀ hμ_nn hT0 k a
      _ ≤ α ^ k * μ * ((2 * (k : ℝ) + 1 + k * d₁ ^ 2) * weightFun d₁ a) :=
        mul_le_mul_of_nonneg_left (weightFun_add_nat_mul_le hd₂ hd₁₂ a k)
          (mul_nonneg (pow_nonneg hα₀ k) hμ_nn)
      _ = c k * weightFun d₁ a := by dsimp only [c]; ring
  have hsum_diff : ∀ a, Summable (fun k : ℕ ↦ T^[k + 1] 0 a - T^[k] 0 a) := fun a ↦
    Summable.of_norm_bounded (hc_sum.mul_right (weightFun d₁ a))
      (fun k ↦ by simpa [Real.norm_eq_abs] using hstep k a)
  let V : AgeState d₁ d₂ → ℝ := fun a ↦ ∑' k : ℕ, (T^[k + 1] 0 a - T^[k] 0 a)
  have hconv0 : ∀ a, Tendsto (fun n : ℕ ↦ T^[n] 0 a) Filter.atTop (𝓝 (V a)) := by
    intro a
    have ht := (hsum_diff a).hasSum.tendsto_sum_nat
    have htele : (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (T^[k + 1] 0 a - T^[k] 0 a)) =
        fun n : ℕ ↦ T^[n] 0 a := by
      ext n
      rw [Finset.sum_range_sub (fun k ↦ T^[k] 0 a) n]
      simp
    rwa [htele] at ht
  refine ⟨V, ∑' k : ℕ, c k, tsum_nonneg (fun k ↦ by positivity), ?_, ?_, ?_⟩
  · intro a
    calc |V a| = ‖∑' k : ℕ, (T^[k + 1] 0 a - T^[k] 0 a)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖T^[k + 1] 0 a - T^[k] 0 a‖ := norm_tsum_le_tsum_norm (hsum_diff a).norm
      _ ≤ ∑' k : ℕ, c k * weightFun d₁ a :=
        (hsum_diff a).norm.tsum_le_tsum (fun k ↦ by simpa [Real.norm_eq_abs] using hstep k a)
          (hc_sum.mul_right (weightFun d₁ a))
      _ = (∑' k : ℕ, c k) * weightFun d₁ a := tsum_mul_right
  · intro a
    have hq_lim : ∀ u : Fin 2,
        Tendsto (fun n : ℕ ↦ qVal d₁ d₂ p₁ p₂ β α (T^[n] 0) a u) Filter.atTop
          (𝓝 (qVal d₁ d₂ p₁ p₂ β α V a u)) := fun u ↦ by
      dsimp only [qVal]
      exact (tendsto_const_nhds.add
        ((hconv0 (AgeState.addDelay d₁ d₂ a u)).const_mul _)).add
        ((hconv0 (AgeState.ofDelay d₁ d₂ u)).const_mul _)
    have hT_lim : Tendsto (fun n : ℕ ↦ T (T^[n] 0) a) Filter.atTop (𝓝 (T V a)) :=
      (hq_lim 0).min (hq_lim 1)
    have hshift : Tendsto (fun n : ℕ ↦ T^[n + 1] 0 a) Filter.atTop (𝓝 (V a)) :=
      (hconv0 a).comp (tendsto_add_atTop_nat 1)
    have hT_eq : (fun n : ℕ ↦ T (T^[n] 0) a) = fun n : ℕ ↦ T^[n + 1] 0 a := by
      ext n; exact (Function.iterate_succ_apply' T n 0 ▸ rfl)
    rw [hT_eq] at hT_lim
    exact tendsto_nhds_unique hT_lim hshift
  · intro f₀ C₀ hC₀ hf₀ a
    set K := ∑' k : ℕ, c k
    have hK_nn : 0 ≤ K := tsum_nonneg (fun k ↦ by positivity)
    have hV_bound : ∀ x, |V x| ≤ K * weightFun d₁ x := by
      intro x
      calc |V x| = ‖∑' k : ℕ, (T^[k + 1] 0 x - T^[k] 0 x)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' k : ℕ, ‖T^[k + 1] 0 x - T^[k] 0 x‖ := norm_tsum_le_tsum_norm (hsum_diff x).norm
        _ ≤ ∑' k : ℕ, c k * weightFun d₁ x :=
          (hsum_diff x).norm.tsum_le_tsum (fun k ↦ by simpa [Real.norm_eq_abs] using hstep k x)
            (hc_sum.mul_right (weightFun d₁ x))
        _ = K * weightFun d₁ x := tsum_mul_right
    have hTV : ∀ n : ℕ, T^[n] V = V := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih]
        ext x
        have hq_lim : ∀ u : Fin 2,
            Tendsto (fun m : ℕ ↦ qVal d₁ d₂ p₁ p₂ β α (T^[m] 0) x u) Filter.atTop
              (𝓝 (qVal d₁ d₂ p₁ p₂ β α V x u)) := fun u ↦ by
          dsimp only [qVal]
          exact (tendsto_const_nhds.add
            ((hconv0 (AgeState.addDelay d₁ d₂ x u)).const_mul _)).add
            ((hconv0 (AgeState.ofDelay d₁ d₂ u)).const_mul _)
        have h1 : Tendsto (fun m : ℕ ↦ bellmanOp d₁ d₂ p₁ p₂ β α (T^[m] 0) x) Filter.atTop
            (𝓝 (bellmanOp d₁ d₂ p₁ p₂ β α V x)) := (hq_lim 0).min (hq_lim 1)
        have h2 := (hconv0 x).comp (tendsto_add_atTop_nat 1)
        have heq : (fun m : ℕ ↦ bellmanOp d₁ d₂ p₁ p₂ β α (T^[m] 0) x) =
            fun m : ℕ ↦ T^[m + 1] 0 x := by
          ext m; exact (Function.iterate_succ_apply' T m 0 ▸ rfl)
        rw [heq] at h1
        exact tendsto_nhds_unique h1 h2
    have hdiff0 : ∀ x, |f₀ x - V x| ≤ (C₀ + K) * weightFun d₁ x := fun x ↦
      (abs_sub _ _).trans (by rw [add_mul]; exact add_le_add (hf₀ x) (hV_bound x))
    have hbound : ∀ n : ℕ, |T^[n] f₀ a - V a| ≤
        (C₀ + K) * weightFun d₁ a * (α ^ n * (2 * (n : ℝ) + 1 + n * d₁ ^ 2)) := fun n ↦ by
      calc |T^[n] f₀ a - V a| = |T^[n] f₀ a - T^[n] V a| := by rw [hTV n]
        _ ≤ α ^ n * (C₀ + K) * max (((a : ℝ) + n * d₁) * d₁ + 1 / 2 * d₁ ^ 2) 1 :=
          abs_sub_bellmanOp_iterate_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hα₀
            (add_nonneg hC₀ hK_nn) hdiff0 n a
        _ ≤ α ^ n * (C₀ + K) * ((2 * (n : ℝ) + 1 + n * d₁ ^ 2) * weightFun d₁ a) :=
          mul_le_mul_of_nonneg_left (weightFun_add_nat_mul_le hd₂ hd₁₂ a n)
            (mul_nonneg (pow_nonneg hα₀ n) (add_nonneg hC₀ hK_nn))
        _ = (C₀ + K) * weightFun d₁ a * (α ^ n * (2 * (n : ℝ) + 1 + n * d₁ ^ 2)) := by ring
    have ht_zero : Tendsto
        (fun n : ℕ ↦ (C₀ + K) * weightFun d₁ a * (α ^ n * (2 * (n : ℝ) + 1 + n * d₁ ^ 2)))
        Filter.atTop (𝓝 0) := by
      simpa using (summable_alpha_mul_poly d₁ α hα₀ hα₁).tendsto_atTop_zero.const_mul
        ((C₀ + K) * weightFun d₁ a)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using tendsto_const_nhds.sub ht_zero)
      (by simpa using ht_zero.const_add (V a))
      (Filter.Eventually.of_forall fun n ↦ by linarith [(abs_le.mp (hbound n)).1])
      (Filter.Eventually.of_forall fun n ↦ by linarith [(abs_le.mp (hbound n)).2])

private lemma stage_cost_upper_bound {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) (β : ℝ) (i : ℕ) :
    ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β
      ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) ≤
      ((a₀ : ℝ) + d₁ / (1 - p₂) + |β|) * d₁ + 1 / 2 * d₁ ^ 2 := by
  let μ := pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀
  have hd₁ : 0 ≤ d₁ := hd₂.le.trans hd₁₂
  have hi_c := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ i
    (fun p ↦ instCost d₁ d₂ p.1 p.2 β)
  have hi_a := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ i (fun p ↦ (p.1 : ℝ))
  have hpt : ∀ ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2,
      instCost d₁ d₂ (ω i).1 (ω i).2 β ≤
        ((ω i).1 : ℝ) * d₁ + (|β| * d₁ + 1 / 2 * d₁ ^ 2) := fun ω ↦ by
    rw [instCost_def]
    have ha_nn := AgeState.nonneg hd₁ hd₂.le (ω i).1
    have hd_nn := delay_nonneg hd₁ hd₂.le (ω i).2
    have hd_le := delay_le_left hd₁₂ (ω i).2
    have h1 : ((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 ≤ ((ω i).1 : ℝ) * d₁ :=
      mul_le_mul_of_nonneg_left hd_le ha_nn
    have h2 : -β * delay d₁ d₂ (ω i).2 ≤ |β| * d₁ :=
      (le_abs_self _).trans (by
        rw [abs_mul, abs_neg, abs_of_nonneg hd_nn]
        exact mul_le_mul_of_nonneg_left hd_le (abs_nonneg β))
    have h3 : 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2 ≤ 1 / 2 * d₁ ^ 2 :=
      mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hd_le) (by norm_num)
    linarith
  have hmono := integral_mono hi_c ((hi_a.mul_const d₁).add (integrable_const _)) hpt
  have h1 : ∫ ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2, ((ω i).1 : ℝ) * d₁ ∂μ =
      (∫ ω, ((ω i).1 : ℝ) ∂μ) * d₁ :=
    integral_mul_const d₁ (fun ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2 ↦ ((ω i).1 : ℝ))
  have h2 : ∫ _ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2,
      (|β| * d₁ + 1 / 2 * d₁ ^ 2 : ℝ) ∂μ = |β| * d₁ + 1 / 2 * d₁ ^ 2 := by
    rw [integral_const, probReal_univ, one_smul]
  have hrhs : ∫ ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2,
      (((ω i).1 : ℝ) * d₁ + (|β| * d₁ + 1 / 2 * d₁ ^ 2)) ∂μ =
      (∫ ω, ((ω i).1 : ℝ) ∂μ) * d₁ + (|β| * d₁ + 1 / 2 * d₁ ^ 2) := by
    rw [integral_add (hi_a.mul_const d₁) (integrable_const _), h1, h2]
  change ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ ≤
    ∫ ω, (((ω i).1 : ℝ) * d₁ + (|β| * d₁ + 1 / 2 * d₁ ^ 2)) ∂μ at hmono
  rw [hrhs] at hmono
  have hage := integral_age_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π a₀ i
  have hmul := mul_le_mul_of_nonneg_right hage hd₁
  linarith

private lemma telescoping_bellman_bound {d₁ d₂ p₁ p₂ β α : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {f : AgeState d₁ d₂ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hf_bound : ∀ a, |f a| ≤ K * weightFun d₁ a)
    (hf_le : ∀ a, f a ≤ bellmanOp d₁ d₂ p₁ p₂ β α f a)
    (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) :
    f a₀ ≤ discCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ β α := by
  let μ := pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀
  have hstep : ∀ i : ℕ,
      ∫ ω, f (ω i).1 ∂μ ≤
        ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ + α * ∫ ω, f (ω (i + 1)).1 ∂μ := fun i ↦ by
    rw [integral_state_next_step hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ i f]
    have hpt : ∀ ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2,
        f (ω i).1 ≤ instCost d₁ d₂ (ω i).1 (ω i).2 β +
          α * ((1 - errProb p₁ p₂ (ω i).2) * f (AgeState.ofDelay d₁ d₂ (ω i).2) +
            errProb p₁ p₂ (ω i).2 * f (AgeState.addDelay d₁ d₂ (ω i).1 (ω i).2)) := fun ω ↦ by
      have h1 := (hf_le (ω i).1).trans (bellmanOp_le_qVal d₁ d₂ p₁ p₂ β α f (ω i).1 (ω i).2)
      dsimp only [qVal] at h1
      linarith
    have hi_f := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ i (fun p ↦ f p.1)
    have hi_c := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ i
      (fun p ↦ instCost d₁ d₂ p.1 p.2 β)
    have hi_n := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ i
      (fun p ↦ (1 - errProb p₁ p₂ p.2) * f (AgeState.ofDelay d₁ d₂ p.2) +
        errProb p₁ p₂ p.2 * f (AgeState.addDelay d₁ d₂ p.1 p.2))
    have hmono := integral_mono hi_f (hi_c.add (hi_n.const_mul α)) hpt
    have hadd : ∫ ω, (instCost d₁ d₂ (ω i).1 (ω i).2 β +
        α * ((1 - errProb p₁ p₂ (ω i).2) * f (AgeState.ofDelay d₁ d₂ (ω i).2) +
          errProb p₁ p₂ (ω i).2 * f (AgeState.addDelay d₁ d₂ (ω i).1 (ω i).2))) ∂μ =
        ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ +
        α * ∫ ω, ((1 - errProb p₁ p₂ (ω i).2) * f (AgeState.ofDelay d₁ d₂ (ω i).2) +
          errProb p₁ p₂ (ω i).2 * f (AgeState.addDelay d₁ d₂ (ω i).1 (ω i).2)) ∂μ := by
      rw [integral_add hi_c (hi_n.const_mul α), integral_const_mul]
    exact hmono.trans_eq hadd
  have htele : ∀ n : ℕ,
      f a₀ - α ^ n * ∫ ω, f (ω n).1 ∂μ ≤
        ∑ i ∈ Finset.range n, α ^ i * ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ := by
    intro n
    induction n with
    | zero =>
      rw [integral_init_step hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ (fun p ↦ f p.1)]
      have hsum : (∑ u : Fin 2, ((π.initRule a₀) u).toReal) = 1 := by
        have hts := (π.initRule a₀).tsum_coe
        rw [tsum_fintype, Fin.sum_univ_two] at hts
        rw [Fin.sum_univ_two, ← ENNReal.toReal_add (PMF.apply_ne_top _ 0)
          (PMF.apply_ne_top _ 1), hts, ENNReal.toReal_one]
      have heq : ∑ u : Fin 2, ((π.initRule a₀) u).toReal * f (a₀, u).1 = f a₀ := by
        simp_rw [← Finset.sum_mul, hsum, one_mul]
      simp [heq]
    | succ n ih =>
      have hmul := mul_le_mul_of_nonneg_left (hstep n) (pow_nonneg hα₀ n)
      rw [Finset.sum_range_succ]
      have hpow : α ^ n * (α * ∫ ω, f (ω (n + 1)).1 ∂μ) =
          α ^ (n + 1) * ∫ ω, f (ω (n + 1)).1 ∂μ := by
        rw [pow_succ']; ring
      linarith
  have hd₁ : 0 ≤ d₁ := hd₂.le.trans hd₁₂
  have hf_lin : ∀ a : AgeState d₁ d₂, |f a| ≤ K * (d₁ * (a : ℝ) + (1 / 2 * d₁ ^ 2 + 1)) := by
    intro a
    refine (hf_bound a).trans (mul_le_mul_of_nonneg_left ?_ hK)
    rw [weightFun_def]
    have hda : 0 ≤ d₁ * (a : ℝ) := mul_nonneg hd₁ (AgeState.nonneg hd₁ hd₂.le a)
    exact max_le (by linarith) (by linarith [sq_nonneg d₁])
  have htail_bound : ∀ n : ℕ,
      |α ^ n * ∫ ω, f (ω n).1 ∂μ| ≤
        α ^ n * (K * (d₁ * ((a₀ : ℝ) + d₁ / (1 - p₂)) + (1 / 2 * d₁ ^ 2 + 1))) := by
    intro n
    rw [abs_mul, abs_of_nonneg (pow_nonneg hα₀ n)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hα₀ n)
    have hint_f : Integrable (fun ω ↦ f (ω n).1) μ :=
      integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ n (fun p ↦ f p.1)
    have hint_a : Integrable (fun ω ↦ ((ω n).1 : ℝ)) μ :=
      integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ n (fun p ↦ (p.1 : ℝ))
    have hage : ∫ ω, ((ω n).1 : ℝ) ∂μ ≤ (a₀ : ℝ) + d₁ / (1 - p₂) :=
      integral_age_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π a₀ n
    calc |∫ ω, f (ω n).1 ∂μ|
      _ = ‖∫ ω, f (ω n).1 ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ ω, ‖f (ω n).1‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, K * (d₁ * ((ω n).1 : ℝ) + (1 / 2 * d₁ ^ 2 + 1)) ∂μ := by
        refine integral_mono hint_f.norm
          ((hint_a.const_mul d₁ |>.add (integrable_const _)).const_mul K)
          (fun ω ↦ by simpa [Real.norm_eq_abs] using hf_lin (ω n).1)
      _ = K * (d₁ * (∫ ω, ((ω n).1 : ℝ) ∂μ) + (1 / 2 * d₁ ^ 2 + 1)) := by
        have h1 : ∫ _ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2, (1 / 2 * d₁ ^ 2 + 1 : ℝ) ∂μ =
            1 / 2 * d₁ ^ 2 + 1 := by
          rw [integral_const, probReal_univ, one_smul]
        rw [integral_const_mul, integral_add (hint_a.const_mul d₁) (integrable_const _),
          integral_const_mul, h1]
      _ ≤ K * (d₁ * ((a₀ : ℝ) + d₁ / (1 - p₂)) + (1 / 2 * d₁ ^ 2 + 1)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hage hd₁) le_rfl) hK
  have htail_zero : Tendsto (fun n : ℕ ↦ α ^ n * ∫ ω, f (ω n).1 ∂μ) Filter.atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ ↦
        α ^ n * (K * (d₁ * ((a₀ : ℝ) + d₁ / (1 - p₂)) + (1 / 2 * d₁ ^ 2 + 1))))
        Filter.atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα₀ hα₁).mul_const _
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using ht.neg) (by simpa using ht)
      (Filter.Eventually.of_forall fun n ↦ (abs_le.mp (htail_bound n)).1)
      (Filter.Eventually.of_forall fun n ↦ (abs_le.mp (htail_bound n)).2)
  have hlim_lhs : Tendsto (fun n : ℕ ↦ f a₀ - α ^ n * ∫ ω, f (ω n).1 ∂μ)
      Filter.atTop (𝓝 (f a₀)) := by
    simpa using tendsto_const_nhds.sub htail_zero
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ ∑ i ∈ Finset.range n, α ^ i * ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ) := by
    let M := max (((a₀ : ℝ) + d₁ / (1 - p₂) + |β|) * d₁ + 1 / 2 * d₁ ^ 2) 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    refine Filter.isBoundedUnder_of_eventually_le (a := M / (1 - α))
      (Filter.Eventually.of_forall fun n ↦ ?_)
    calc ∑ i ∈ Finset.range n, α ^ i * ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ
      _ ≤ ∑ i ∈ Finset.range n, α ^ i * M :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          ((stage_cost_upper_bound hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π a₀ β i).trans
            (le_max_left _ _)) (pow_nonneg hα₀ i)
      _ = (∑ i ∈ Finset.range n, α ^ i) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 / (1 - α)) * M := by
        refine mul_le_mul_of_nonneg_right ?_ hM_nn
        rw [geom_sum_eq hα₁.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
        exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hα₀ n)) (sub_pos.mpr hα₁).le
      _ = M / (1 - α) := by ring
  refine Filter.le_limsup_of_le hbdd fun b hb ↦ ?_
  exact le_of_tendsto hlim_lhs (hb.mono fun n hn ↦ (htele n).trans hn)

private lemma telescoping_stationary_eq {d₁ d₂ p₁ p₂ β α : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {f : AgeState d₁ d₂ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hf_bound : ∀ a, |f a| ≤ K * weightFun d₁ a)
    (ζ : StationaryPolicy d₁ d₂)
    (hf_eq : ∀ a, qVal d₁ d₂ p₁ p₂ β α f a (ζ a) = f a) (a₀ : AgeState d₁ d₂) :
    discCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀ β α = f a₀ := by
  let μ := pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀
  have hstep : ∀ i : ℕ,
      ∫ ω, f (ω i).1 ∂μ =
        ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ + α * ∫ ω, f (ω (i + 1)).1 ∂μ := fun i ↦ by
    rw [integral_state_next_step hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀ i f]
    have hae : (fun ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2 ↦ f (ω i).1) =ᵐ[μ]
        fun ω ↦ instCost d₁ d₂ (ω i).1 (ω i).2 β +
          α * ((1 - errProb p₁ p₂ (ω i).2) * f (AgeState.ofDelay d₁ d₂ (ω i).2) +
            errProb p₁ p₂ (ω i).2 * f (AgeState.addDelay d₁ d₂ (ω i).1 (ω i).2)) := by
      filter_upwards [ae_stationary_action_eq hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ a₀] with ω hω
      have h1 := (hf_eq (ω i).1).symm
      rw [hω i]
      dsimp only [qVal] at h1
      linarith
    have hi_c := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀ i
      (fun p ↦ instCost d₁ d₂ p.1 p.2 β)
    have hi_n := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀ i
      (fun p ↦ (1 - errProb p₁ p₂ p.2) * f (AgeState.ofDelay d₁ d₂ p.2) +
        errProb p₁ p₂ p.2 * f (AgeState.addDelay d₁ d₂ p.1 p.2))
    rw [integral_congr_ae hae, integral_add hi_c (hi_n.const_mul α), integral_const_mul]
  have htele : ∀ n : ℕ,
      ∑ i ∈ Finset.range n, α ^ i * ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ =
        f a₀ - α ^ n * ∫ ω, f (ω n).1 ∂μ := by
    intro n
    induction n with
    | zero =>
      rw [integral_init_step hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀ (fun p ↦ f p.1)]
      rcases Fin.exists_fin_two.mp ⟨ζ a₀, rfl⟩ with h | h <;> simp [h]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hmul := congrArg (α ^ n * ·) (hstep n)
      have hpow : α ^ n * (α * ∫ ω, f (ω (n + 1)).1 ∂μ) =
          α ^ (n + 1) * ∫ ω, f (ω (n + 1)).1 ∂μ := by
        rw [pow_succ']; ring
      linarith
  have hd₁ : 0 ≤ d₁ := hd₂.le.trans hd₁₂
  have hf_lin : ∀ a : AgeState d₁ d₂, |f a| ≤ K * (d₁ * (a : ℝ) + (1 / 2 * d₁ ^ 2 + 1)) := by
    intro a
    refine (hf_bound a).trans (mul_le_mul_of_nonneg_left ?_ hK)
    rw [weightFun_def]
    have hda : 0 ≤ d₁ * (a : ℝ) := mul_nonneg hd₁ (AgeState.nonneg hd₁ hd₂.le a)
    exact max_le (by linarith) (by linarith [sq_nonneg d₁])
  have htail_bound : ∀ n : ℕ,
      |α ^ n * ∫ ω, f (ω n).1 ∂μ| ≤
        α ^ n * (K * (d₁ * ((a₀ : ℝ) + d₁ / (1 - p₂)) + (1 / 2 * d₁ ^ 2 + 1))) := by
    intro n
    rw [abs_mul, abs_of_nonneg (pow_nonneg hα₀ n)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hα₀ n)
    have hint_f : Integrable (fun ω ↦ f (ω n).1) μ :=
      integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀ n (fun p ↦ f p.1)
    have hint_a : Integrable (fun ω ↦ ((ω n).1 : ℝ)) μ :=
      integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀ n (fun p ↦ (p.1 : ℝ))
    have hage : ∫ ω, ((ω n).1 : ℝ) ∂μ ≤ (a₀ : ℝ) + d₁ / (1 - p₂) :=
      integral_age_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt ζ.toCausalPolicy a₀ n
    calc |∫ ω, f (ω n).1 ∂μ|
      _ = ‖∫ ω, f (ω n).1 ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ ω, ‖f (ω n).1‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, K * (d₁ * ((ω n).1 : ℝ) + (1 / 2 * d₁ ^ 2 + 1)) ∂μ := by
        refine integral_mono hint_f.norm
          ((hint_a.const_mul d₁ |>.add (integrable_const _)).const_mul K)
          (fun ω ↦ by simpa [Real.norm_eq_abs] using hf_lin (ω n).1)
      _ = K * (d₁ * (∫ ω, ((ω n).1 : ℝ) ∂μ) + (1 / 2 * d₁ ^ 2 + 1)) := by
        rw [integral_const_mul, integral_add (hint_a.const_mul d₁) (integrable_const _),
          integral_const_mul, integral_const]
        simp
      _ ≤ K * (d₁ * ((a₀ : ℝ) + d₁ / (1 - p₂)) + (1 / 2 * d₁ ^ 2 + 1)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hage hd₁) le_rfl) hK
  have htail_zero : Tendsto (fun n : ℕ ↦ α ^ n * ∫ ω, f (ω n).1 ∂μ) Filter.atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ ↦
        α ^ n * (K * (d₁ * ((a₀ : ℝ) + d₁ / (1 - p₂)) + (1 / 2 * d₁ ^ 2 + 1))))
        Filter.atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα₀ hα₁).mul_const _
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using ht.neg) (by simpa using ht)
      (Filter.Eventually.of_forall fun n ↦ (abs_le.mp (htail_bound n)).1)
      (Filter.Eventually.of_forall fun n ↦ (abs_le.mp (htail_bound n)).2)
  have htend : Tendsto
      (fun n : ℕ ↦ ∑ i ∈ Finset.range n, α ^ i * ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ)
      Filter.atTop (𝓝 (f a₀)) := by
    simp_rw [htele]
    simpa using tendsto_const_nhds.sub htail_zero
  exact htend.limsup_eq

/-- Bellman optimality equation for the $\alpha$-discounted value function:
$V^\alpha(a) = \min_{u \in \mathrm{Fin}\,2} Q^\alpha(a, u)$ for every age state
$a \in \mathcal{S}$. -/
theorem optDiscCost_bellman {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (β : ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (a : AgeState d₁ d₂) :
    optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a β α =
      bellmanOp d₁ d₂ p₁ p₂ β α
        (fun x ↦ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ x β α) a := by
  obtain ⟨V, K, hK, hV_bound, hV_fix, _⟩ :=
    bellmanOp_cauchy_and_fixedPoint hd₂.le hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hα₀ hα₁
  let ζ : StationaryPolicy d₁ d₂ := fun x ↦
    if qVal d₁ d₂ p₁ p₂ β α V x 1 ≤ qVal d₁ d₂ p₁ p₂ β α V x 0 then 1 else 0
  have hζ_eq : ∀ x, qVal d₁ d₂ p₁ p₂ β α V x (ζ x) = V x := by
    intro x
    dsimp only [ζ]
    split_ifs with h
    · exact (min_eq_right h).symm.trans (hV_fix x)
    · exact (min_eq_left (not_le.mp h).le).symm.trans (hV_fix x)
  have hV_eq_opt : ∀ x, optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ x β α = V x := by
    intro x
    have hlo : ∀ π : CausalPolicy d₁ d₂,
        V x ≤ discCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π x β α := fun π ↦
      telescoping_bellman_bound hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt hα₀ hα₁
        hK hV_bound (fun y ↦ (hV_fix y).symm.le) π x
    have hhi : discCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy x β α = V x :=
      telescoping_stationary_eq hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt hα₀ hα₁
        hK hV_bound ζ hζ_eq x
    exact le_antisymm
      (hhi ▸ ciInf_le ⟨V x, by rintro _ ⟨π, rfl⟩; exact hlo π⟩ ζ.toCausalPolicy)
      (le_ciInf hlo)
  have hfun : (fun x ↦ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ x β α) = V :=
    funext hV_eq_opt
  rw [hfun, hV_fix a]
  exact hV_eq_opt a

/-- Any stationary deterministic greedy policy with respect to $V^\alpha$ achieves optimal
$\alpha$-discounted cost from every initial state $a_0 \in \mathcal{S}$. -/
theorem stationary_disc_optimal {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (β : ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (ζ : StationaryPolicy d₁ d₂)
    (hgreedy : ∀ a,
      qVal d₁ d₂ p₁ p₂ β α
        (fun x ↦ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ x β α) a (ζ a) =
      optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a β α)
    (a₀ : AgeState d₁ d₂) :
    discCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀ β α =
      optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a₀ β α := by
  obtain ⟨V, K, hK, hV_bound, hV_fix, _⟩ :=
    bellmanOp_cauchy_and_fixedPoint hd₂.le hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hα₀ hα₁
  have hV_pt : ∀ x, optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ x β α = V x := by
    intro x
    let ζ₀ : StationaryPolicy d₁ d₂ := fun y ↦
      if qVal d₁ d₂ p₁ p₂ β α V y 1 ≤ qVal d₁ d₂ p₁ p₂ β α V y 0 then 1 else 0
    have hζ₀ : ∀ y, qVal d₁ d₂ p₁ p₂ β α V y (ζ₀ y) = V y := fun y ↦ by
      dsimp only [ζ₀]
      split_ifs with h
      · exact (min_eq_right h).symm.trans (hV_fix y)
      · exact (min_eq_left (not_le.mp h).le).symm.trans (hV_fix y)
    have hlo : ∀ π : CausalPolicy d₁ d₂,
        V x ≤ discCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π x β α := fun π ↦
      telescoping_bellman_bound hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt hα₀ hα₁
        hK hV_bound (fun y ↦ (hV_fix y).symm.le) π x
    have hhi := telescoping_stationary_eq hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt hα₀ hα₁
      hK hV_bound ζ₀ hζ₀ x
    exact le_antisymm
      (hhi ▸ ciInf_le ⟨V x, by rintro _ ⟨π, rfl⟩; exact hlo π⟩ ζ₀.toCausalPolicy)
      (le_ciInf hlo)
  have hV_eq : (fun x ↦ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ x β α) = V := funext hV_pt
  simp_rw [hV_pt] at hgreedy
  rw [hV_pt a₀]
  exact telescoping_stationary_eq hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt hα₀ hα₁
    hK hV_bound ζ hgreedy a₀

/-- Linear initial value function $V_0^\alpha(a) = \frac{d_1 - d_2}{\alpha(p_2 - p_1)} a$ for
discounted value iteration. -/
noncomputable def valIterInit (d₁ d₂ p₁ p₂ α : ℝ) (a : AgeState d₁ d₂) : ℝ :=
  (d₁ - d₂) / (α * (p₂ - p₁)) * (a : ℝ)

lemma valIterInit_def (d₁ d₂ p₁ p₂ α : ℝ) (a : AgeState d₁ d₂) :
    valIterInit d₁ d₂ p₁ p₂ α a = (d₁ - d₂) / (α * (p₂ - p₁)) * (a : ℝ) := rfl

/-- Value iteration sequence $V_n^\alpha$ starting from $V_0^\alpha$. -/
noncomputable def valIter (d₁ d₂ p₁ p₂ β α : ℝ) (n : ℕ) : AgeState d₁ d₂ → ℝ :=
  (bellmanOp d₁ d₂ p₁ p₂ β α)^[n] (valIterInit d₁ d₂ p₁ p₂ α)

/-- Stage-$(n+1)$ Q-factor $Q_{n+1}^\alpha(a, u)$ in value iteration. -/
noncomputable def qIter (d₁ d₂ p₁ p₂ β α : ℝ) (n : ℕ)
    (a : AgeState d₁ d₂) (u : Fin 2) : ℝ :=
  qVal d₁ d₂ p₁ p₂ β α (valIter d₁ d₂ p₁ p₂ β α n) a u

@[simp] lemma valIter_zero (d₁ d₂ p₁ p₂ β α : ℝ) (a : AgeState d₁ d₂) :
    valIter d₁ d₂ p₁ p₂ β α 0 a = valIterInit d₁ d₂ p₁ p₂ α a := rfl

lemma valIter_succ (d₁ d₂ p₁ p₂ β α : ℝ) (n : ℕ) (a : AgeState d₁ d₂) :
    valIter d₁ d₂ p₁ p₂ β α (n + 1) a =
      min (qIter d₁ d₂ p₁ p₂ β α n a 0) (qIter d₁ d₂ p₁ p₂ β α n a 1) :=
  congrFun (Function.iterate_succ_apply' (bellmanOp d₁ d₂ p₁ p₂ β α) n
    (valIterInit d₁ d₂ p₁ p₂ α)) a

private theorem tendsto_valIter_optDiscCost_of_le {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂)
    (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (β : ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (a : AgeState d₁ d₂) :
    Tendsto (fun n : ℕ ↦ valIter d₁ d₂ p₁ p₂ β α n a) Filter.atTop
      (𝓝 (optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a β α)) := by
  obtain ⟨V, K, hK, hV_bound, hV_fix, hconv⟩ :=
    bellmanOp_cauchy_and_fixedPoint hd₂.le hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hα₀ hα₁
  have hV_eq : optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a β α = V a := by
    let ζ₀ : StationaryPolicy d₁ d₂ := fun y ↦
      if qVal d₁ d₂ p₁ p₂ β α V y 1 ≤ qVal d₁ d₂ p₁ p₂ β α V y 0 then 1 else 0
    have hζ₀ : ∀ y, qVal d₁ d₂ p₁ p₂ β α V y (ζ₀ y) = V y := fun y ↦ by
      dsimp only [ζ₀]
      split_ifs with h
      · exact (min_eq_right h).symm.trans (hV_fix y)
      · exact (min_eq_left (not_le.mp h).le).symm.trans (hV_fix y)
    have hlo : ∀ π : CausalPolicy d₁ d₂,
        V a ≤ discCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a β α := fun π ↦
      telescoping_bellman_bound hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt hα₀ hα₁
        hK hV_bound (fun y ↦ (hV_fix y).symm.le) π a
    have hhi := telescoping_stationary_eq hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt hα₀ hα₁
      hK hV_bound ζ₀ hζ₀ a
    exact le_antisymm
      (hhi ▸ ciInf_le ⟨V a, by rintro _ ⟨π, rfl⟩; exact hlo π⟩ ζ₀.toCausalPolicy)
      (le_ciInf hlo)
  rw [hV_eq]
  set c := |(d₁ - d₂) / (α * (p₂ - p₁))|
  have hd₁_pos : 0 < d₁ := hd₂.trans_le hd₁₂
  refine hconv (valIterInit d₁ d₂ p₁ p₂ α) (c / d₁) (div_nonneg (abs_nonneg _) hd₁_pos.le)
    (fun x ↦ ?_) a
  rw [valIterInit_def, abs_mul, abs_of_nonneg (AgeState.nonneg hd₁_pos.le hd₂.le x)]
  have hx_le : c * (x : ℝ) ≤ (c / d₁) * ((x : ℝ) * d₁ + 1 / 2 * d₁ ^ 2) := by
    have h1 : c * (x : ℝ) = (c / d₁) * ((x : ℝ) * d₁) := by field_simp [hd₁_pos.ne']
    have h2 : 0 ≤ (c / d₁) * (1 / 2 * d₁ ^ 2) := by positivity
    linarith
  exact hx_le.trans (mul_le_mul_of_nonneg_left (le_max_left _ _)
    (div_nonneg (abs_nonneg _) hd₁_pos.le))

/-- Pointwise convergence of value iteration: for $p_1 < p_2$ and $0 < \alpha < 1$,
$V_n^\alpha(a)$ initialized at $V_0^\alpha(a) = \frac{d_1 - d_2}{\alpha(p_2 - p_1)} a$ converges
to $V^\alpha(a)$ as $n \to \infty$. -/
theorem tendsto_valIter_optDiscCost {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ < p₂) (hp₂_lt : p₂ < 1) (β : ℝ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (a : AgeState d₁ d₂) :
    Tendsto (fun n : ℕ ↦ valIter d₁ d₂ p₁ p₂ β α n a) Filter.atTop
      (𝓝 (optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a β α)) :=
  tendsto_valIter_optDiscCost_of_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂.le hp₂_lt β hα₀.le hα₁ a

private theorem valIter_monotone_of_le {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₂₀ : 0 ≤ p₂) (hp₁₂ : p₁ ≤ p₂) (β : ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (n : ℕ)
    {a₁ a₂ : AgeState d₁ d₂} (ha : a₁ ≤ a₂) :
    valIter d₁ d₂ p₁ p₂ β α n a₁ ≤ valIter d₁ d₂ p₁ p₂ β α n a₂ := by
  induction n generalizing a₁ a₂ with
  | zero =>
    simp only [valIter_zero, valIterInit_def]
    have hcoef : 0 ≤ (d₁ - d₂) / (α * (p₂ - p₁)) :=
      div_nonneg (sub_nonneg.mpr hd₁₂) (mul_nonneg hα₀ (sub_nonneg.mpr hp₁₂))
    exact mul_le_mul_of_nonneg_left ha hcoef
  | succ n ih =>
    rw [valIter_succ, valIter_succ]
    have ha' : (a₁ : ℝ) ≤ a₂ := ha
    refine min_le_min ?_ ?_
    · dsimp only [qIter, qVal]
      have hcost : instCost d₁ d₂ a₁ 0 β ≤ instCost d₁ d₂ a₂ 0 β := by
        simp only [instCost_def]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (sub_le_sub_right ha' β)
            (delay_nonneg (hd₂.le.trans hd₁₂) hd₂.le 0)) le_rfl
      have hle : AgeState.addDelay d₁ d₂ a₁ 0 ≤ AgeState.addDelay d₁ d₂ a₂ 0 := by
        change ((AgeState.addDelay d₁ d₂ a₁ 0 : AgeState d₁ d₂) : ℝ) ≤
          (AgeState.addDelay d₁ d₂ a₂ 0 : ℝ)
        simp [ha]
      have hadd : α * errProb p₁ p₂ 0 * valIter d₁ d₂ p₁ p₂ β α n (AgeState.addDelay d₁ d₂ a₁ 0) ≤
          α * errProb p₁ p₂ 0 * valIter d₁ d₂ p₁ p₂ β α n (AgeState.addDelay d₁ d₂ a₂ 0) :=
        mul_le_mul_of_nonneg_left (ih hle)
          (mul_nonneg hα₀ (errProb_nonneg hp₁₀ hp₂₀ 0))
      linarith
    · dsimp only [qIter, qVal]
      have hcost : instCost d₁ d₂ a₁ 1 β ≤ instCost d₁ d₂ a₂ 1 β := by
        simp only [instCost_def]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (sub_le_sub_right ha' β)
            (delay_nonneg (hd₂.le.trans hd₁₂) hd₂.le 1)) le_rfl
      have hle : AgeState.addDelay d₁ d₂ a₁ 1 ≤ AgeState.addDelay d₁ d₂ a₂ 1 := by
        change ((AgeState.addDelay d₁ d₂ a₁ 1 : AgeState d₁ d₂) : ℝ) ≤
          (AgeState.addDelay d₁ d₂ a₂ 1 : ℝ)
        simp [ha]
      have hadd : α * errProb p₁ p₂ 1 * valIter d₁ d₂ p₁ p₂ β α n (AgeState.addDelay d₁ d₂ a₁ 1) ≤
          α * errProb p₁ p₂ 1 * valIter d₁ d₂ p₁ p₂ β α n (AgeState.addDelay d₁ d₂ a₂ 1) :=
        mul_le_mul_of_nonneg_left (ih hle)
          (mul_nonneg hα₀ (errProb_nonneg hp₁₀ hp₂₀ 1))
      linarith

/-- For $p_1 < p_2$ and $0 < \alpha$, each value-iteration stage $V_n^\alpha(a)$ is non-decreasing
in age $a$. -/
theorem valIter_monotone {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₂₀ : 0 ≤ p₂) (hp₁₂ : p₁ < p₂) (β : ℝ) {α : ℝ} (hα₀ : 0 < α) (n : ℕ)
    {a₁ a₂ : AgeState d₁ d₂} (ha : a₁ ≤ a₂) :
    valIter d₁ d₂ p₁ p₂ β α n a₁ ≤ valIter d₁ d₂ p₁ p₂ β α n a₂ :=
  valIter_monotone_of_le hd₂ hd₁₂ hp₁₀ hp₂₀ hp₁₂.le β hα₀.le n ha

/-- The optimal $\alpha$-discounted value function $V^\alpha(a)$ is non-decreasing in age
$a \in \mathcal{S}$. -/
theorem optDiscCost_monotone {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (β : ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {a₁ a₂ : AgeState d₁ d₂} (ha : a₁ ≤ a₂) :
    optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a₁ β α ≤
      optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a₂ β α :=
  le_of_tendsto_of_tendsto'
    (tendsto_valIter_optDiscCost_of_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β hα₀ hα₁ a₁)
    (tendsto_valIter_optDiscCost_of_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β hα₀ hα₁ a₂)
    (fun n ↦ valIter_monotone_of_le hd₂ hd₁₂ hp₁₀ hp₂₀ hp₁₂ β hα₀ n ha)

private lemma qIter_diff_step {d₁ d₂ p₁ p₂ : ℝ} (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (β : ℝ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hcond : (1 - α * p₂) * d₁ ≤ (1 - α * p₁) * d₂) :
    ∀ n : ℕ, ∀ {a₁ a₂ : AgeState d₁ d₂}, a₂ ≤ a₁ →
      qIter d₁ d₂ p₁ p₂ β α n a₁ 0 - qIter d₁ d₂ p₁ p₂ β α n a₁ 1 ≤
        qIter d₁ d₂ p₁ p₂ β α n a₂ 0 - qIter d₁ d₂ p₁ p₂ β α n a₂ 1 := by
  intro n
  induction n with
  | zero =>
    intro a₁ a₂ ha
    simp only [qIter, qVal, valIter_zero, valIterInit_def, instCost_def, delay_zero, delay_one,
      errProb_zero, errProb_one, AgeState.coe_addDelay, AgeState.coe_ofDelay]
    by_cases hp_eq : p₁ = p₂
    · subst hp_eq
      have h1p : 0 < 1 - α * p₁ := sub_pos.mpr (by nlinarith)
      have hd_le : d₁ ≤ d₂ := le_of_mul_le_mul_left hcond h1p
      have hd_eq : d₁ = d₂ := le_antisymm hd_le hd₁₂
      simp [hd_eq]
    · have hp_ne : p₂ - p₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hp_eq)
      have hα_ne : α ≠ 0 := hα₀.ne'
      have heq : (((a₁ : ℝ) - β) * d₁ + 1 / 2 * d₁ ^ 2 +
          α * p₁ * ((d₁ - d₂) / (α * (p₂ - p₁)) * ((a₁ : ℝ) + d₁)) +
          α * (1 - p₁) * ((d₁ - d₂) / (α * (p₂ - p₁)) * d₁) -
          (((a₁ : ℝ) - β) * d₂ + 1 / 2 * d₂ ^ 2 +
            α * p₂ * ((d₁ - d₂) / (α * (p₂ - p₁)) * ((a₁ : ℝ) + d₂)) +
            α * (1 - p₂) * ((d₁ - d₂) / (α * (p₂ - p₁)) * d₂))) -
          (((a₂ : ℝ) - β) * d₁ + 1 / 2 * d₁ ^ 2 +
            α * p₁ * ((d₁ - d₂) / (α * (p₂ - p₁)) * ((a₂ : ℝ) + d₁)) +
            α * (1 - p₁) * ((d₁ - d₂) / (α * (p₂ - p₁)) * d₁) -
            (((a₂ : ℝ) - β) * d₂ + 1 / 2 * d₂ ^ 2 +
              α * p₂ * ((d₁ - d₂) / (α * (p₂ - p₁)) * ((a₂ : ℝ) + d₂)) +
              α * (1 - p₂) * ((d₁ - d₂) / (α * (p₂ - p₁)) * d₂))) = 0 := by
        field_simp [hα_ne, hp_ne]; ring
      linarith
  | succ n ih =>
    intro a₁ a₂ ha
    set V := valIter d₁ d₂ p₁ p₂ β α (n + 1)
    set Q := qIter d₁ d₂ p₁ p₂ β α n
    let u₁ : Fin 2 := if Q (AgeState.addDelay d₁ d₂ a₁ 0) 1 ≤ Q (AgeState.addDelay d₁ d₂ a₁ 0) 0
      then 1 else 0
    let u₂ : Fin 2 := if Q (AgeState.addDelay d₁ d₂ a₂ 0) 1 ≤ Q (AgeState.addDelay d₁ d₂ a₂ 0) 0
      then 1 else 0
    let u₃ : Fin 2 := if Q (AgeState.addDelay d₁ d₂ a₂ 1) 1 ≤ Q (AgeState.addDelay d₁ d₂ a₂ 1) 0
      then 1 else 0
    let u₄ : Fin 2 := if Q (AgeState.addDelay d₁ d₂ a₁ 1) 1 ≤ Q (AgeState.addDelay d₁ d₂ a₁ 1) 0
      then 1 else 0
    have hV1 : V (AgeState.addDelay d₁ d₂ a₁ 0) = Q (AgeState.addDelay d₁ d₂ a₁ 0) u₁ := by
      dsimp only [V, u₁]; rw [valIter_succ]
      change min (Q _ 0) (Q _ 1) = _
      split_ifs with h
      · exact min_eq_right h
      · exact min_eq_left (not_le.mp h).le
    have hV2 : V (AgeState.addDelay d₁ d₂ a₂ 0) = Q (AgeState.addDelay d₁ d₂ a₂ 0) u₂ := by
      dsimp only [V, u₂]; rw [valIter_succ]
      change min (Q _ 0) (Q _ 1) = _
      split_ifs with h
      · exact min_eq_right h
      · exact min_eq_left (not_le.mp h).le
    have hV3 : V (AgeState.addDelay d₁ d₂ a₂ 1) = Q (AgeState.addDelay d₁ d₂ a₂ 1) u₃ := by
      dsimp only [V, u₃]; rw [valIter_succ]
      change min (Q _ 0) (Q _ 1) = _
      split_ifs with h
      · exact min_eq_right h
      · exact min_eq_left (not_le.mp h).le
    have hV4 : V (AgeState.addDelay d₁ d₂ a₁ 1) = Q (AgeState.addDelay d₁ d₂ a₁ 1) u₄ := by
      dsimp only [V, u₄]; rw [valIter_succ]
      change min (Q _ 0) (Q _ 1) = _
      split_ifs with h
      · exact min_eq_right h
      · exact min_eq_left (not_le.mp h).le
    have hopt1 : Q (AgeState.addDelay d₁ d₂ a₁ 0) u₁ ≤ Q (AgeState.addDelay d₁ d₂ a₁ 0) u₂ := by
      dsimp only [V] at hV1; rw [← hV1, valIter_succ]
      change min (Q _ 0) (Q _ 1) ≤ _
      rcases Fin.exists_fin_two.mp ⟨u₂, rfl⟩ with h | h
      · exact (min_le_left _ _).trans_eq (congrArg (Q (AgeState.addDelay d₁ d₂ a₁ 0)) h).symm
      · exact (min_le_right _ _).trans_eq (congrArg (Q (AgeState.addDelay d₁ d₂ a₁ 0)) h).symm
    have hopt3 : Q (AgeState.addDelay d₁ d₂ a₂ 1) u₃ ≤ Q (AgeState.addDelay d₁ d₂ a₂ 1) u₄ := by
      dsimp only [V] at hV3; rw [← hV3, valIter_succ]
      change min (Q _ 0) (Q _ 1) ≤ _
      rcases Fin.exists_fin_two.mp ⟨u₄, rfl⟩ with h | h
      · exact (min_le_left _ _).trans_eq (congrArg (Q (AgeState.addDelay d₁ d₂ a₂ 1)) h).symm
      · exact (min_le_right _ _).trans_eq (congrArg (Q (AgeState.addDelay d₁ d₂ a₂ 1)) h).symm
    have hA_ge : ((a₂ : ℝ) - a₁) * d₂ +
        α * p₂ * (valIter d₁ d₂ p₁ p₂ β α n
          (AgeState.addDelay d₁ d₂ (AgeState.addDelay d₁ d₂ a₂ 0) 1) -
          valIter d₁ d₂ p₁ p₂ β α n
          (AgeState.addDelay d₁ d₂ (AgeState.addDelay d₁ d₂ a₁ 0) 1)) ≤
        Q (AgeState.addDelay d₁ d₂ a₂ 0) u₂ - Q (AgeState.addDelay d₁ d₂ a₁ 0) u₂ := by
      rcases Fin.exists_fin_two.mp ⟨u₂, rfl⟩ with hu₂ | hu₂
      · rw [congrArg (Q (AgeState.addDelay d₁ d₂ a₂ 0)) hu₂,
          congrArg (Q (AgeState.addDelay d₁ d₂ a₁ 0)) hu₂]
        have hle : AgeState.addDelay d₁ d₂ a₂ 0 ≤ AgeState.addDelay d₁ d₂ a₁ 0 := by
          change ((AgeState.addDelay d₁ d₂ a₂ 0 : AgeState d₁ d₂) : ℝ) ≤
            (AgeState.addDelay d₁ d₂ a₁ 0 : ℝ)
          simp [ha]
        have hih := ih hle
        have hdiff_q : Q (AgeState.addDelay d₁ d₂ a₂ 0) 1 - Q (AgeState.addDelay d₁ d₂ a₁ 0) 1 ≤
            Q (AgeState.addDelay d₁ d₂ a₂ 0) 0 - Q (AgeState.addDelay d₁ d₂ a₁ 0) 0 := by linarith
        refine le_trans (le_of_eq ?_) hdiff_q
        dsimp only [Q, qIter, qVal, instCost_def, delay_one, errProb_one, AgeState.coe_addDelay]
        ring
      · rw [congrArg (Q (AgeState.addDelay d₁ d₂ a₂ 0)) hu₂,
          congrArg (Q (AgeState.addDelay d₁ d₂ a₁ 0)) hu₂]
        refine le_of_eq ?_
        dsimp only [Q, qIter, qVal, instCost_def, delay_one, errProb_one, AgeState.coe_addDelay]
        ring
    have hB_le : Q (AgeState.addDelay d₁ d₂ a₂ 1) u₄ - Q (AgeState.addDelay d₁ d₂ a₁ 1) u₄ ≤
        ((a₂ : ℝ) - a₁) * d₁ +
        α * p₁ * (valIter d₁ d₂ p₁ p₂ β α n
          (AgeState.addDelay d₁ d₂ (AgeState.addDelay d₁ d₂ a₂ 1) 0) -
          valIter d₁ d₂ p₁ p₂ β α n
          (AgeState.addDelay d₁ d₂ (AgeState.addDelay d₁ d₂ a₁ 1) 0)) := by
      rcases Fin.exists_fin_two.mp ⟨u₄, rfl⟩ with hu₄ | hu₄
      · rw [congrArg (Q (AgeState.addDelay d₁ d₂ a₂ 1)) hu₄,
          congrArg (Q (AgeState.addDelay d₁ d₂ a₁ 1)) hu₄]
        refine le_of_eq ?_
        dsimp only [Q, qIter, qVal, instCost_def, delay_zero, errProb_zero, AgeState.coe_addDelay]
        ring
      · rw [congrArg (Q (AgeState.addDelay d₁ d₂ a₂ 1)) hu₄,
          congrArg (Q (AgeState.addDelay d₁ d₂ a₁ 1)) hu₄]
        have hle : AgeState.addDelay d₁ d₂ a₂ 1 ≤ AgeState.addDelay d₁ d₂ a₁ 1 := by
          change ((AgeState.addDelay d₁ d₂ a₂ 1 : AgeState d₁ d₂) : ℝ) ≤
            (AgeState.addDelay d₁ d₂ a₁ 1 : ℝ)
          simp [ha]
        have hih := ih hle
        have hdiff_q : Q (AgeState.addDelay d₁ d₂ a₂ 1) 1 - Q (AgeState.addDelay d₁ d₂ a₁ 1) 1 ≤
            Q (AgeState.addDelay d₁ d₂ a₂ 1) 0 - Q (AgeState.addDelay d₁ d₂ a₁ 1) 0 := by linarith
        refine hdiff_q.trans (le_of_eq ?_)
        dsimp only [Q, qIter, qVal, instCost_def, delay_zero, errProb_zero, AgeState.coe_addDelay]
        ring
    have hcomm1 : AgeState.addDelay d₁ d₂ (AgeState.addDelay d₁ d₂ a₂ 0) 1 =
        AgeState.addDelay d₁ d₂ (AgeState.addDelay d₁ d₂ a₂ 1) 0 := by
      ext; simp [AgeState.coe_addDelay]; ring
    have hcomm2 : AgeState.addDelay d₁ d₂ (AgeState.addDelay d₁ d₂ a₁ 0) 1 =
        AgeState.addDelay d₁ d₂ (AgeState.addDelay d₁ d₂ a₁ 1) 0 := by
      ext; simp [AgeState.coe_addDelay]; ring
    have h1 : 0 ≤ α * p₁ * (Q (AgeState.addDelay d₁ d₂ a₁ 0) u₂ -
        Q (AgeState.addDelay d₁ d₂ a₁ 0) u₁) :=
      mul_nonneg (mul_nonneg hα₀.le hp₁₀) (sub_nonneg.mpr hopt1)
    have h2 : 0 ≤ α * p₂ * (Q (AgeState.addDelay d₁ d₂ a₂ 1) u₄ -
        Q (AgeState.addDelay d₁ d₂ a₂ 1) u₃) :=
      mul_nonneg (mul_nonneg hα₀.le hp₂₀) (sub_nonneg.mpr hopt3)
    have h3 : α * p₁ * (Q (AgeState.addDelay d₁ d₂ a₂ 0) u₂ -
        Q (AgeState.addDelay d₁ d₂ a₁ 0) u₂) ≥
        α * p₁ * (((a₂ : ℝ) - a₁) * d₂ +
          α * p₂ * (valIter d₁ d₂ p₁ p₂ β α n
            (AgeState.addDelay d₁ d₂ (AgeState.addDelay d₁ d₂ a₂ 1) 0) -
            valIter d₁ d₂ p₁ p₂ β α n
            (AgeState.addDelay d₁ d₂ (AgeState.addDelay d₁ d₂ a₁ 1) 0))) := by
      rw [← hcomm1, ← hcomm2]
      exact mul_le_mul_of_nonneg_left hA_ge (mul_nonneg hα₀.le hp₁₀)
    have h4 : α * p₂ * (Q (AgeState.addDelay d₁ d₂ a₂ 1) u₄ -
        Q (AgeState.addDelay d₁ d₂ a₁ 1) u₄) ≤
        α * p₂ * (((a₂ : ℝ) - a₁) * d₁ +
          α * p₁ * (valIter d₁ d₂ p₁ p₂ β α n
            (AgeState.addDelay d₁ d₂ (AgeState.addDelay d₁ d₂ a₂ 1) 0) -
            valIter d₁ d₂ p₁ p₂ β α n
            (AgeState.addDelay d₁ d₂ (AgeState.addDelay d₁ d₂ a₁ 1) 0))) :=
      mul_le_mul_of_nonneg_left hB_le (mul_nonneg hα₀.le hp₂₀)
    have hmain : 0 ≤ ((a₂ : ℝ) - a₁) * ((1 - α * p₂) * d₁ - (1 - α * p₁) * d₂) :=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ha) (sub_nonpos.mpr hcond)
    have h_next' : qIter d₁ d₂ p₁ p₂ β α (n + 1) a₁ 0 - qIter d₁ d₂ p₁ p₂ β α (n + 1) a₁ 1 =
        ((a₁ : ℝ) - β) * d₁ + 1 / 2 * d₁ ^ 2 +
          α * p₁ * V (AgeState.addDelay d₁ d₂ a₁ 0) + α * (1 - p₁) * V (AgeState.ofDelay d₁ d₂ 0) -
        (((a₁ : ℝ) - β) * d₂ + 1 / 2 * d₂ ^ 2 +
          α * p₂ * V (AgeState.addDelay d₁ d₂ a₁ 1) +
            α * (1 - p₂) * V (AgeState.ofDelay d₁ d₂ 1)) := by
      dsimp only [V, qIter, qVal, instCost_def, delay_zero, delay_one, errProb_zero, errProb_one]
    have h_next'' : qIter d₁ d₂ p₁ p₂ β α (n + 1) a₂ 0 - qIter d₁ d₂ p₁ p₂ β α (n + 1) a₂ 1 =
        ((a₂ : ℝ) - β) * d₁ + 1 / 2 * d₁ ^ 2 +
          α * p₁ * V (AgeState.addDelay d₁ d₂ a₂ 0) + α * (1 - p₁) * V (AgeState.ofDelay d₁ d₂ 0) -
        (((a₂ : ℝ) - β) * d₂ + 1 / 2 * d₂ ^ 2 +
          α * p₂ * V (AgeState.addDelay d₁ d₂ a₂ 1) +
            α * (1 - p₂) * V (AgeState.ofDelay d₁ d₂ 1)) := by
      dsimp only [V, qIter, qVal, instCost_def, delay_zero, delay_one, errProb_zero, errProb_one]
    rw [hV1, hV4] at h_next'
    rw [hV2, hV3] at h_next''
    linarith

private lemma qIter_diff_step_ge {d₁ d₂ p₁ p₂ : ℝ} (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (β : ℝ) {α : ℝ} (hα₀ : 0 < α)
    (hcond : (1 - α * p₁) * d₂ ≤ (1 - α * p₂) * d₁) :
    ∀ n : ℕ, ∀ {a₁ a₂ : AgeState d₁ d₂}, a₂ ≤ a₁ →
      qIter d₁ d₂ p₁ p₂ β α n a₂ 0 - qIter d₁ d₂ p₁ p₂ β α n a₂ 1 ≤
        qIter d₁ d₂ p₁ p₂ β α n a₁ 0 - qIter d₁ d₂ p₁ p₂ β α n a₁ 1 := by
  intro n
  induction n with
  | zero =>
    intro a₁ a₂ ha
    simp only [qIter, qVal, valIter_zero, valIterInit_def, instCost_def, delay_zero, delay_one,
      errProb_zero, errProb_one, AgeState.coe_addDelay, AgeState.coe_ofDelay]
    by_cases hp_eq : p₁ = p₂
    · subst hp_eq
      simp only [sub_self, mul_zero, div_zero, zero_mul, add_zero]
      have hprod : 0 ≤ ((a₁ : ℝ) - a₂) * (d₁ - d₂) :=
        mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hd₁₂)
      linarith
    · have hp_ne : p₂ - p₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hp_eq)
      have hα_ne : α ≠ 0 := hα₀.ne'
      have heq : (((a₁ : ℝ) - β) * d₁ + 1 / 2 * d₁ ^ 2 +
          α * p₁ * ((d₁ - d₂) / (α * (p₂ - p₁)) * ((a₁ : ℝ) + d₁)) +
          α * (1 - p₁) * ((d₁ - d₂) / (α * (p₂ - p₁)) * d₁) -
          (((a₁ : ℝ) - β) * d₂ + 1 / 2 * d₂ ^ 2 +
            α * p₂ * ((d₁ - d₂) / (α * (p₂ - p₁)) * ((a₁ : ℝ) + d₂)) +
            α * (1 - p₂) * ((d₁ - d₂) / (α * (p₂ - p₁)) * d₂))) -
          (((a₂ : ℝ) - β) * d₁ + 1 / 2 * d₁ ^ 2 +
            α * p₁ * ((d₁ - d₂) / (α * (p₂ - p₁)) * ((a₂ : ℝ) + d₁)) +
            α * (1 - p₁) * ((d₁ - d₂) / (α * (p₂ - p₁)) * d₁) -
            (((a₂ : ℝ) - β) * d₂ + 1 / 2 * d₂ ^ 2 +
              α * p₂ * ((d₁ - d₂) / (α * (p₂ - p₁)) * ((a₂ : ℝ) + d₂)) +
              α * (1 - p₂) * ((d₁ - d₂) / (α * (p₂ - p₁)) * d₂))) = 0 := by
        field_simp [hα_ne, hp_ne]; ring
      linarith
  | succ n ih =>
    intro a₁ a₂ ha
    set V := valIter d₁ d₂ p₁ p₂ β α (n + 1)
    set Q := qIter d₁ d₂ p₁ p₂ β α n
    let u₁ : Fin 2 := if Q (AgeState.addDelay d₁ d₂ a₁ 0) 1 ≤ Q (AgeState.addDelay d₁ d₂ a₁ 0) 0
      then 1 else 0
    let u₂ : Fin 2 := if Q (AgeState.addDelay d₁ d₂ a₂ 0) 1 ≤ Q (AgeState.addDelay d₁ d₂ a₂ 0) 0
      then 1 else 0
    let u₃ : Fin 2 := if Q (AgeState.addDelay d₁ d₂ a₂ 1) 1 ≤ Q (AgeState.addDelay d₁ d₂ a₂ 1) 0
      then 1 else 0
    let u₄ : Fin 2 := if Q (AgeState.addDelay d₁ d₂ a₁ 1) 1 ≤ Q (AgeState.addDelay d₁ d₂ a₁ 1) 0
      then 1 else 0
    have hV1 : V (AgeState.addDelay d₁ d₂ a₁ 0) = Q (AgeState.addDelay d₁ d₂ a₁ 0) u₁ := by
      dsimp only [V, u₁]; rw [valIter_succ]
      change min (Q _ 0) (Q _ 1) = _
      split_ifs with h
      · exact min_eq_right h
      · exact min_eq_left (not_le.mp h).le
    have hV2 : V (AgeState.addDelay d₁ d₂ a₂ 0) = Q (AgeState.addDelay d₁ d₂ a₂ 0) u₂ := by
      dsimp only [V, u₂]; rw [valIter_succ]
      change min (Q _ 0) (Q _ 1) = _
      split_ifs with h
      · exact min_eq_right h
      · exact min_eq_left (not_le.mp h).le
    have hV3 : V (AgeState.addDelay d₁ d₂ a₂ 1) = Q (AgeState.addDelay d₁ d₂ a₂ 1) u₃ := by
      dsimp only [V, u₃]; rw [valIter_succ]
      change min (Q _ 0) (Q _ 1) = _
      split_ifs with h
      · exact min_eq_right h
      · exact min_eq_left (not_le.mp h).le
    have hV4 : V (AgeState.addDelay d₁ d₂ a₁ 1) = Q (AgeState.addDelay d₁ d₂ a₁ 1) u₄ := by
      dsimp only [V, u₄]; rw [valIter_succ]
      change min (Q _ 0) (Q _ 1) = _
      split_ifs with h
      · exact min_eq_right h
      · exact min_eq_left (not_le.mp h).le
    have hopt2 : Q (AgeState.addDelay d₁ d₂ a₂ 0) u₂ ≤ Q (AgeState.addDelay d₁ d₂ a₂ 0) u₁ := by
      dsimp only [V] at hV2; rw [← hV2, valIter_succ]
      change min (Q _ 0) (Q _ 1) ≤ _
      rcases Fin.exists_fin_two.mp ⟨u₁, rfl⟩ with h | h
      · exact (min_le_left _ _).trans_eq (congrArg (Q (AgeState.addDelay d₁ d₂ a₂ 0)) h).symm
      · exact (min_le_right _ _).trans_eq (congrArg (Q (AgeState.addDelay d₁ d₂ a₂ 0)) h).symm
    have hopt4 : Q (AgeState.addDelay d₁ d₂ a₁ 1) u₄ ≤ Q (AgeState.addDelay d₁ d₂ a₁ 1) u₃ := by
      dsimp only [V] at hV4; rw [← hV4, valIter_succ]
      change min (Q _ 0) (Q _ 1) ≤ _
      rcases Fin.exists_fin_two.mp ⟨u₃, rfl⟩ with h | h
      · exact (min_le_left _ _).trans_eq (congrArg (Q (AgeState.addDelay d₁ d₂ a₁ 1)) h).symm
      · exact (min_le_right _ _).trans_eq (congrArg (Q (AgeState.addDelay d₁ d₂ a₁ 1)) h).symm
    have hA_le : Q (AgeState.addDelay d₁ d₂ a₂ 0) u₁ - Q (AgeState.addDelay d₁ d₂ a₁ 0) u₁ ≤
        ((a₂ : ℝ) - a₁) * d₂ +
        α * p₂ * (valIter d₁ d₂ p₁ p₂ β α n
          (AgeState.addDelay d₁ d₂ (AgeState.addDelay d₁ d₂ a₂ 0) 1) -
          valIter d₁ d₂ p₁ p₂ β α n
          (AgeState.addDelay d₁ d₂ (AgeState.addDelay d₁ d₂ a₁ 0) 1)) := by
      rcases Fin.exists_fin_two.mp ⟨u₁, rfl⟩ with hu₁ | hu₁
      · rw [congrArg (Q (AgeState.addDelay d₁ d₂ a₂ 0)) hu₁,
          congrArg (Q (AgeState.addDelay d₁ d₂ a₁ 0)) hu₁]
        have hle : AgeState.addDelay d₁ d₂ a₂ 0 ≤ AgeState.addDelay d₁ d₂ a₁ 0 := by
          change ((AgeState.addDelay d₁ d₂ a₂ 0 : AgeState d₁ d₂) : ℝ) ≤
            (AgeState.addDelay d₁ d₂ a₁ 0 : ℝ)
          simp [ha]
        have hih := ih hle
        have hdiff_q : Q (AgeState.addDelay d₁ d₂ a₂ 0) 0 - Q (AgeState.addDelay d₁ d₂ a₁ 0) 0 ≤
            Q (AgeState.addDelay d₁ d₂ a₂ 0) 1 - Q (AgeState.addDelay d₁ d₂ a₁ 0) 1 := by linarith
        refine hdiff_q.trans (le_of_eq ?_)
        dsimp only [Q, qIter, qVal, instCost_def, delay_one, errProb_one, AgeState.coe_addDelay]
        ring
      · rw [congrArg (Q (AgeState.addDelay d₁ d₂ a₂ 0)) hu₁,
          congrArg (Q (AgeState.addDelay d₁ d₂ a₁ 0)) hu₁]
        refine le_of_eq ?_
        dsimp only [Q, qIter, qVal, instCost_def, delay_one, errProb_one, AgeState.coe_addDelay]
        ring
    have hB_ge : ((a₂ : ℝ) - a₁) * d₁ +
        α * p₁ * (valIter d₁ d₂ p₁ p₂ β α n
          (AgeState.addDelay d₁ d₂ (AgeState.addDelay d₁ d₂ a₂ 1) 0) -
          valIter d₁ d₂ p₁ p₂ β α n
          (AgeState.addDelay d₁ d₂ (AgeState.addDelay d₁ d₂ a₁ 1) 0)) ≤
        Q (AgeState.addDelay d₁ d₂ a₂ 1) u₃ - Q (AgeState.addDelay d₁ d₂ a₁ 1) u₃ := by
      rcases Fin.exists_fin_two.mp ⟨u₃, rfl⟩ with hu₃ | hu₃
      · rw [congrArg (Q (AgeState.addDelay d₁ d₂ a₂ 1)) hu₃,
          congrArg (Q (AgeState.addDelay d₁ d₂ a₁ 1)) hu₃]
        refine le_of_eq ?_
        dsimp only [Q, qIter, qVal, instCost_def, delay_zero, errProb_zero, AgeState.coe_addDelay]
        ring
      · rw [congrArg (Q (AgeState.addDelay d₁ d₂ a₂ 1)) hu₃,
          congrArg (Q (AgeState.addDelay d₁ d₂ a₁ 1)) hu₃]
        have hle : AgeState.addDelay d₁ d₂ a₂ 1 ≤ AgeState.addDelay d₁ d₂ a₁ 1 := by
          change ((AgeState.addDelay d₁ d₂ a₂ 1 : AgeState d₁ d₂) : ℝ) ≤
            (AgeState.addDelay d₁ d₂ a₁ 1 : ℝ)
          simp [ha]
        have hih := ih hle
        have hdiff_q : Q (AgeState.addDelay d₁ d₂ a₂ 1) 0 - Q (AgeState.addDelay d₁ d₂ a₁ 1) 0 ≤
            Q (AgeState.addDelay d₁ d₂ a₂ 1) 1 - Q (AgeState.addDelay d₁ d₂ a₁ 1) 1 := by linarith
        refine le_trans (le_of_eq ?_) hdiff_q
        dsimp only [Q, qIter, qVal, instCost_def, delay_zero, errProb_zero, AgeState.coe_addDelay]
        ring
    have hcomm1 : AgeState.addDelay d₁ d₂ (AgeState.addDelay d₁ d₂ a₂ 0) 1 =
        AgeState.addDelay d₁ d₂ (AgeState.addDelay d₁ d₂ a₂ 1) 0 := by
      ext; simp [AgeState.coe_addDelay]; ring
    have hcomm2 : AgeState.addDelay d₁ d₂ (AgeState.addDelay d₁ d₂ a₁ 0) 1 =
        AgeState.addDelay d₁ d₂ (AgeState.addDelay d₁ d₂ a₁ 1) 0 := by
      ext; simp [AgeState.coe_addDelay]; ring
    have h1 : 0 ≤ α * p₁ * (Q (AgeState.addDelay d₁ d₂ a₂ 0) u₁ -
        Q (AgeState.addDelay d₁ d₂ a₂ 0) u₂) :=
      mul_nonneg (mul_nonneg hα₀.le hp₁₀) (sub_nonneg.mpr hopt2)
    have h2 : 0 ≤ α * p₂ * (Q (AgeState.addDelay d₁ d₂ a₁ 1) u₃ -
        Q (AgeState.addDelay d₁ d₂ a₁ 1) u₄) :=
      mul_nonneg (mul_nonneg hα₀.le hp₂₀) (sub_nonneg.mpr hopt4)
    have h3 : α * p₁ * (Q (AgeState.addDelay d₁ d₂ a₂ 0) u₁ -
        Q (AgeState.addDelay d₁ d₂ a₁ 0) u₁) ≤
        α * p₁ * (((a₂ : ℝ) - a₁) * d₂ +
          α * p₂ * (valIter d₁ d₂ p₁ p₂ β α n
            (AgeState.addDelay d₁ d₂ (AgeState.addDelay d₁ d₂ a₂ 1) 0) -
            valIter d₁ d₂ p₁ p₂ β α n
            (AgeState.addDelay d₁ d₂ (AgeState.addDelay d₁ d₂ a₁ 1) 0))) := by
      rw [← hcomm1, ← hcomm2]
      exact mul_le_mul_of_nonneg_left hA_le (mul_nonneg hα₀.le hp₁₀)
    have h4 : α * p₂ * (((a₂ : ℝ) - a₁) * d₁ +
        α * p₁ * (valIter d₁ d₂ p₁ p₂ β α n
          (AgeState.addDelay d₁ d₂ (AgeState.addDelay d₁ d₂ a₂ 1) 0) -
          valIter d₁ d₂ p₁ p₂ β α n
          (AgeState.addDelay d₁ d₂ (AgeState.addDelay d₁ d₂ a₁ 1) 0))) ≤
        α * p₂ * (Q (AgeState.addDelay d₁ d₂ a₂ 1) u₃ -
          Q (AgeState.addDelay d₁ d₂ a₁ 1) u₃) :=
      mul_le_mul_of_nonneg_left hB_ge (mul_nonneg hα₀.le hp₂₀)
    have hmain : ((a₂ : ℝ) - a₁) * ((1 - α * p₂) * d₁ - (1 - α * p₁) * d₂) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) (sub_nonneg.mpr hcond)
    have h_next' : qIter d₁ d₂ p₁ p₂ β α (n + 1) a₁ 0 - qIter d₁ d₂ p₁ p₂ β α (n + 1) a₁ 1 =
        ((a₁ : ℝ) - β) * d₁ + 1 / 2 * d₁ ^ 2 +
          α * p₁ * V (AgeState.addDelay d₁ d₂ a₁ 0) + α * (1 - p₁) * V (AgeState.ofDelay d₁ d₂ 0) -
        (((a₁ : ℝ) - β) * d₂ + 1 / 2 * d₂ ^ 2 +
          α * p₂ * V (AgeState.addDelay d₁ d₂ a₁ 1) +
            α * (1 - p₂) * V (AgeState.ofDelay d₁ d₂ 1)) := by
      dsimp only [V, qIter, qVal, instCost_def, delay_zero, delay_one, errProb_zero, errProb_one]
    have h_next'' : qIter d₁ d₂ p₁ p₂ β α (n + 1) a₂ 0 - qIter d₁ d₂ p₁ p₂ β α (n + 1) a₂ 1 =
        ((a₂ : ℝ) - β) * d₁ + 1 / 2 * d₁ ^ 2 +
          α * p₁ * V (AgeState.addDelay d₁ d₂ a₂ 0) + α * (1 - p₁) * V (AgeState.ofDelay d₁ d₂ 0) -
        (((a₂ : ℝ) - β) * d₂ + 1 / 2 * d₂ ^ 2 +
          α * p₂ * V (AgeState.addDelay d₁ d₂ a₂ 1) +
            α * (1 - p₂) * V (AgeState.ofDelay d₁ d₂ 1)) := by
      dsimp only [V, qIter, qVal, instCost_def, delay_zero, delay_one, errProb_zero, errProb_one]
    rw [hV1, hV4] at h_next'
    rw [hV2, hV3] at h_next''
    linarith

/-- If $(1 - \alpha p_2) d_1 \le (1 - \alpha p_1) d_2$, then the Q-factor difference
$Q^\alpha(a, 0) - Q^\alpha(a, 1)$ is antitone (non-increasing) in age $a$. -/
theorem qVal_diff_antitone_of_le {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (β : ℝ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hcond : (1 - α * p₂) * d₁ ≤ (1 - α * p₁) * d₂)
    {a₁ a₂ : AgeState d₁ d₂} (ha : a₂ ≤ a₁) :
    qVal d₁ d₂ p₁ p₂ β α (fun x ↦ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ x β α) a₁ 0 -
      qVal d₁ d₂ p₁ p₂ β α (fun x ↦ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ x β α) a₁ 1 ≤
    qVal d₁ d₂ p₁ p₂ β α (fun x ↦ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ x β α) a₂ 0 -
      qVal d₁ d₂ p₁ p₂ β α (fun x ↦ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ x β α) a₂ 1 := by
  have hlim : ∀ x, Tendsto
      (fun n : ℕ ↦ qIter d₁ d₂ p₁ p₂ β α n x 0 - qIter d₁ d₂ p₁ p₂ β α n x 1) Filter.atTop
      (𝓝 (qVal d₁ d₂ p₁ p₂ β α
        (fun y ↦ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ y β α) x 0 -
        qVal d₁ d₂ p₁ p₂ β α
        (fun y ↦ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ y β α) x 1)) := fun x ↦ by
    have hq : ∀ u : Fin 2, Tendsto (fun n : ℕ ↦ qIter d₁ d₂ p₁ p₂ β α n x u) Filter.atTop
        (𝓝 (qVal d₁ d₂ p₁ p₂ β α
          (fun y ↦ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ y β α) x u)) := fun u ↦ by
      dsimp only [qIter, qVal]
      exact (tendsto_const_nhds.add ((tendsto_valIter_optDiscCost_of_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
        hp₁₂ hp₂_lt β hα₀.le hα₁ _).const_mul _)).add
        ((tendsto_valIter_optDiscCost_of_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
          hp₁₂ hp₂_lt β hα₀.le hα₁ _).const_mul _)
    exact (hq 0).sub (hq 1)
  exact le_of_tendsto_of_tendsto' (hlim a₁) (hlim a₂)
    (fun n ↦ qIter_diff_step hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ β hα₀ hα₁ hcond n ha)

/-- If $(1 - \alpha p_1) d_2 \le (1 - \alpha p_2) d_1$, then the Q-factor difference
$Q^\alpha(a, 0) - Q^\alpha(a, 1)$ is monotone (non-decreasing) in age $a$. -/
theorem qVal_diff_monotone_of_ge {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (β : ℝ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hcond : (1 - α * p₁) * d₂ ≤ (1 - α * p₂) * d₁)
    {a₁ a₂ : AgeState d₁ d₂} (ha : a₂ ≤ a₁) :
    qVal d₁ d₂ p₁ p₂ β α (fun x ↦ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ x β α) a₂ 0 -
      qVal d₁ d₂ p₁ p₂ β α (fun x ↦ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ x β α) a₂ 1 ≤
    qVal d₁ d₂ p₁ p₂ β α (fun x ↦ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ x β α) a₁ 0 -
      qVal d₁ d₂ p₁ p₂ β α (fun x ↦ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ x β α) a₁ 1 := by
  have hlim : ∀ x, Tendsto
      (fun n : ℕ ↦ qIter d₁ d₂ p₁ p₂ β α n x 0 - qIter d₁ d₂ p₁ p₂ β α n x 1) Filter.atTop
      (𝓝 (qVal d₁ d₂ p₁ p₂ β α
        (fun y ↦ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ y β α) x 0 -
        qVal d₁ d₂ p₁ p₂ β α
        (fun y ↦ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ y β α) x 1)) := fun x ↦ by
    have hq : ∀ u : Fin 2, Tendsto (fun n : ℕ ↦ qIter d₁ d₂ p₁ p₂ β α n x u) Filter.atTop
        (𝓝 (qVal d₁ d₂ p₁ p₂ β α
          (fun y ↦ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ y β α) x u)) := fun u ↦ by
      dsimp only [qIter, qVal]
      exact (tendsto_const_nhds.add ((tendsto_valIter_optDiscCost_of_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
        hp₁₂ hp₂_lt β hα₀.le hα₁ _).const_mul _)).add
        ((tendsto_valIter_optDiscCost_of_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
          hp₁₂ hp₂_lt β hα₀.le hα₁ _).const_mul _)
    exact (hq 0).sub (hq 1)
  exact le_of_tendsto_of_tendsto' (hlim a₂) (hlim a₁)
    (fun n ↦ qIter_diff_step_ge hd₁₂ hp₁₀ hp₂₀ hp₂₁ hp₁₂ β hα₀ hcond n ha)

/-- Canonical greedy stationary policy choosing high rate (`1`) whenever $Q^\alpha(a, 1) \le
Q^\alpha(a, 0)$ (low-after-threshold tie-breaking). -/
noncomputable def discOptPolicyLowAfter (d₁ d₂ p₁ p₂ : ℝ) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (β α : ℝ) : StationaryPolicy d₁ d₂ := fun a ↦
  if qVal d₁ d₂ p₁ p₂ β α
      (fun x ↦ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ x β α) a 1 ≤
    qVal d₁ d₂ p₁ p₂ β α
      (fun x ↦ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ x β α) a 0
  then 1 else 0

/-- Canonical greedy stationary policy choosing low rate (`0`) whenever $Q^\alpha(a, 0) \le
Q^\alpha(a, 1)$ (high-after-threshold tie-breaking). -/
noncomputable def discOptPolicyHighAfter (d₁ d₂ p₁ p₂ : ℝ) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (β α : ℝ) : StationaryPolicy d₁ d₂ := fun a ↦
  if qVal d₁ d₂ p₁ p₂ β α
      (fun x ↦ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ x β α) a 0 ≤
    qVal d₁ d₂ p₁ p₂ β α
      (fun x ↦ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ x β α) a 1
  then 0 else 1

/-- Discounted optimality of `discOptPolicyLowAfter` from every initial state. -/
theorem discOptPolicyLowAfter_optimal {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (β : ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (a₀ : AgeState d₁ d₂) :
    discCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      (discOptPolicyLowAfter d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β α).toCausalPolicy a₀ β α =
      optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a₀ β α := by
  refine stationary_disc_optimal hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β hα₀ hα₁ _ ?_ a₀
  intro a
  rw [optDiscCost_bellman hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β hα₀ hα₁ a, bellmanOp]
  dsimp only [discOptPolicyLowAfter]
  split_ifs with h
  · exact (min_eq_right h).symm
  · exact (min_eq_left (not_le.mp h).le).symm

/-- Discounted optimality of `discOptPolicyHighAfter` from every initial state. -/
theorem discOptPolicyHighAfter_optimal {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (β : ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (a₀ : AgeState d₁ d₂) :
    discCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      (discOptPolicyHighAfter d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β α).toCausalPolicy a₀ β α =
      optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a₀ β α := by
  refine stationary_disc_optimal hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β hα₀ hα₁ _ ?_ a₀
  intro a
  rw [optDiscCost_bellman hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β hα₀ hα₁ a, bellmanOp]
  dsimp only [discOptPolicyHighAfter]
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (not_le.mp h).le).symm

/-- If $(1 - \alpha p_2) d_1 \le (1 - \alpha p_1) d_2$, then `discOptPolicyLowAfter` is antitone
(non-increasing) in age $a$. -/
theorem discOptPolicyLowAfter_antitone {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (β : ℝ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hcond : (1 - α * p₂) * d₁ ≤ (1 - α * p₁) * d₂) :
    Antitone (discOptPolicyLowAfter d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β α) := by
  intro a₂ a₁ ha
  have hdiff := qVal_diff_antitone_of_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β hα₀ hα₁
    hcond ha
  dsimp only [discOptPolicyLowAfter]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (by linarith : qVal d₁ d₂ p₁ p₂ β α
      (fun x ↦ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ x β α) a₂ 1 ≤
      qVal d₁ d₂ p₁ p₂ β α
      (fun x ↦ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ x β α) a₂ 0) h2
  · decide
  · exact le_rfl

/-- If $(1 - \alpha p_1) d_2 \le (1 - \alpha p_2) d_1$, then `discOptPolicyHighAfter` is monotone
(non-decreasing) in age $a$. -/
theorem discOptPolicyHighAfter_monotone {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (β : ℝ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hcond : (1 - α * p₁) * d₂ ≤ (1 - α * p₂) * d₁) :
    Monotone (discOptPolicyHighAfter d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β α) := by
  intro a₂ a₁ ha
  have hdiff := qVal_diff_monotone_of_ge hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β hα₀ hα₁
    hcond ha
  dsimp only [discOptPolicyHighAfter]
  split_ifs with h1 h2
  · exact le_rfl
  · decide
  · exact absurd (by linarith : qVal d₁ d₂ p₁ p₂ β α
      (fun x ↦ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ x β α) a₂ 0 ≤
      qVal d₁ d₂ p₁ p₂ β α
      (fun x ↦ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ x β α) a₂ 1) h1
  · exact le_rfl

end DiscountedMDP

end Papers.arxiv_2012_09351
