module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi B. Boppana, Joel Brewster Lewis, "The
   tree search game for two players", arXiv:2008.11543, https://arxiv.org/abs/2008.11543.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.OrderClosed

/-!
# Closed-Form Sequences for the Tree Search Game on Paths

This module formalizes, under standard Lean axioms, the closed-form real sequences $p_n$
(`pathOptFirstSeq`) and $q_n$ (`pathOptSecondSeq`) that govern optimal first-player and
second-player winning probabilities against a uniformly random opponent in the two-player tree
search game on path graphs.

For $n = 0$, both sequences take the convenient boundary value $1 / 2$. For $n \ge 1$, they are
defined in terms of the truncated exponential series $\sum_{j = 0}^n (-2)^j / j!$ by
$$p_n = \frac{1}{2} - \frac{1}{n} \cdot \frac{(-2)^n}{n!}
  + \frac{n + 2}{2n} \sum_{j = 0}^n \frac{(-2)^j}{j!},$$
$$q_n = \frac{n - 1}{2n} - \frac{1}{n} \cdot \frac{(-2)^n}{n!}
  + \frac{n + 3}{2n} \sum_{j = 0}^n \frac{(-2)^j}{j!}.$$

We establish their exact rational values for $1 \le n \le 7$, convergence of both sequences to
$(1 + e^{-2}) / 2$, the endpoint recurrence expressing $p_n$ via $q_{n - 1}$, the quadratic
difference and averaging recurrences expressing $q_n$ via $p_0, \dots, p_{n - 1}$, sharp linear
bounds on $n q_n$ via alternating Taylor series estimates for $e^{-2}$, non-monotonicity on
$[1, \infty)$ together with strict monotonicity on $[3, \infty)$, superadditivity of $n \mapsto
n q_n$ on $\mathbb{N}$, the maximum recurrence expressing $p_n$ over all vertex splits, and
probability range bounds in $[0, 1]$.

## Main declarations

* `Papers.arxiv_2008_11543.pathOptFirstSeq`: the sequence $p_n$ for $n \in \mathbb{N}$.
* `Papers.arxiv_2008_11543.pathOptSecondSeq`: the sequence $q_n$ for $n \in \mathbb{N}$.
* `Papers.arxiv_2008_11543.hasSum_neg_two_pow_div_factorial`: convergence of
  $\sum_{j = 0}^\infty (-2)^j / j!$ to $e^{-2}$.
* `Papers.arxiv_2008_11543.tendsto_pathOptFirstSeq`,
  `Papers.arxiv_2008_11543.tendsto_pathOptSecondSeq`: convergence of $p_n$ and $q_n$ to
  $(1 + e^{-2}) / 2$.
* `Papers.arxiv_2008_11543.pathOptFirstSeq_eq_endpoint`: endpoint recurrence
  $p_n = \frac{1}{n} + \frac{n - 1}{n} q_{n - 1}$ for $n \ge 1$.
* `Papers.arxiv_2008_11543.pathOptSecondSeq_eq_avg_Icc`,
  `Papers.arxiv_2008_11543.pathOptSecondSeq_eq_avg_fin`: averaging recurrences for $q_n$.
* `Papers.arxiv_2008_11543.mul_pathOptSecondSeq_le_sub_one_eighth`,
  `Papers.arxiv_2008_11543.sub_three_eighths_le_mul_pathOptSecondSeq`,
  `Papers.arxiv_2008_11543.mul_pathOptSecondSeq_le_sub_one_fourth`,
  `Papers.arxiv_2008_11543.mul_pathOptSecondSeq_bounds_of_three_le`: linear bounds on $n q_n$.
* `Papers.arxiv_2008_11543.not_monotoneOn_pathOptSecondSeq_Ici_one`,
  `Papers.arxiv_2008_11543.strictMonoOn_pathOptSecondSeq_Ici_three`: monotonicity properties of
  $q_n$.
* `Papers.arxiv_2008_11543.superadditive_mul_pathOptSecondSeq`: superadditivity
  $m q_m + n q_n \le (m + n) q_{m + n}$ for all $m, n \in \mathbb{N}$.
* `Papers.arxiv_2008_11543.pathOptFirstSeq_eq_sup'_Icc`,
  `Papers.arxiv_2008_11543.pathOptFirstSeq_eq_sup'_fin`: maximum recurrences for $p_n$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2008.11543`):
* Section 4.2, definitions of $p_n, q_n$ (lines 698–704 and 727):
  `pathOptFirstSeq`, `pathOptSecondSeq`, `pathOptFirstSeq_def`, `pathOptSecondSeq_def`,
  `pathOptFirstSeq_zero`, `pathOptSecondSeq_zero`, `pathOptFirstSeq_of_pos`,
  `pathOptSecondSeq_of_pos`.
* Section 4.2, asymptotic limits (`main.tex`, lines 713–714):
  `hasSum_neg_two_pow_div_factorial`, `tendsto_pathOptFirstSeq`, `tendsto_pathOptSecondSeq`.
* Table 1 (, `main.tex`, lines 716–726):
  `pathOptFirstSeq_one` through `pathOptFirstSeq_seven`, `pathOptSecondSeq_one` through
  `pathOptSecondSeq_seven`, `pathOptFirstSeq_table_values`, `pathOptSecondSeq_table_values`.
* Lemma 4.3 (, `main.tex`, lines 731–753):
  `pathOptFirstSeq_eq_endpoint`.
* Lemma 4.4 (, `main.tex`, lines 757–785):
  `sq_mul_pathOptSecondSeq_sub_eq`, `sq_mul_pathOptSecondSeq_eq_two_mul_sum_range`,
  `pathOptSecondSeq_eq_avg_Icc`, `pathOptSecondSeq_eq_avg_fin`.
* Lemma 4.5 (, `main.tex`, lines 789–827):
  `abs_sum_neg_two_pow_div_factorial_sub_exp_le`, `abs_mul_pathOptSecondSeq_sub_linear_le`,
  `mul_pathOptSecondSeq_le_sub_one_eighth`, `sub_three_eighths_le_mul_pathOptSecondSeq`,
  `mul_pathOptSecondSeq_le_sub_one_fourth`, `mul_pathOptSecondSeq_bounds_of_three_le`.
* Section 4.2, monotonicity remarks (`main.tex`, lines 829–831):
  `pathOptSecondSeq_three_lt_two`, `not_monotoneOn_pathOptSecondSeq_Ici_one`,
  `strictMonoOn_pathOptSecondSeq_Ici_three`.
* Lemma 4.6 and Table 2 (, ,
  `main.tex`, lines 835–870): `superadditive_mul_pathOptSecondSeq_small_cases`,
  `superadditive_mul_pathOptSecondSeq`.
* Lemma 4.7 (, `main.tex`, lines 875–895):
  `pathOptFirstSeq_eq_sup'_Icc`, `pathOptFirstSeq_eq_sup'_fin`,
  `pathOptFirstSeq_eq_sup'_fin_of_neZero`.
-/

public section

namespace Papers.arxiv_2008_11543

/-! ### Definitions and Basic Unfolding API -/

/-- Closed-form sequence $p_n$ giving the optimal first-player win probability on a path with $n$
vertices (with boundary convention $p_0 = 1 / 2$). -/
noncomputable def pathOptFirstSeq (n : ℕ) : ℝ :=
  if n = 0 then
    1 / 2
  else
    1 / 2 - 1 / (n : ℝ) * ((-2 : ℝ) ^ n / (n.factorial : ℝ)) +
      ((n : ℝ) + 2) / (2 * (n : ℝ)) *
        ∑ j ∈ Finset.range (n + 1), (-2 : ℝ) ^ j / (j.factorial : ℝ)

/-- Closed-form sequence $q_n$ giving the optimal second-player win probability on a path with $n$
vertices (with boundary convention $q_0 = 1 / 2$). -/
noncomputable def pathOptSecondSeq (n : ℕ) : ℝ :=
  if n = 0 then
    1 / 2
  else
    ((n : ℝ) - 1) / (2 * (n : ℝ)) - 1 / (n : ℝ) * ((-2 : ℝ) ^ n / (n.factorial : ℝ)) +
      ((n : ℝ) + 3) / (2 * (n : ℝ)) *
        ∑ j ∈ Finset.range (n + 1), (-2 : ℝ) ^ j / (j.factorial : ℝ)

/-- Definitional unfolding of `pathOptFirstSeq`. -/
theorem pathOptFirstSeq_def (n : ℕ) :
    pathOptFirstSeq n =
      if n = 0 then
        1 / 2
      else
        1 / 2 - 1 / (n : ℝ) * ((-2 : ℝ) ^ n / (n.factorial : ℝ)) +
          ((n : ℝ) + 2) / (2 * (n : ℝ)) *
            ∑ j ∈ Finset.range (n + 1), (-2 : ℝ) ^ j / (j.factorial : ℝ) := by
  rfl

/-- Definitional unfolding of `pathOptSecondSeq`. -/
theorem pathOptSecondSeq_def (n : ℕ) :
    pathOptSecondSeq n =
      if n = 0 then
        1 / 2
      else
        ((n : ℝ) - 1) / (2 * (n : ℝ)) - 1 / (n : ℝ) * ((-2 : ℝ) ^ n / (n.factorial : ℝ)) +
          ((n : ℝ) + 3) / (2 * (n : ℝ)) *
            ∑ j ∈ Finset.range (n + 1), (-2 : ℝ) ^ j / (j.factorial : ℝ) := by
  rfl

@[simp, grind =] theorem pathOptFirstSeq_zero : pathOptFirstSeq 0 = 1 / 2 := by
  simp [pathOptFirstSeq]

@[simp, grind =] theorem pathOptSecondSeq_zero : pathOptSecondSeq 0 = 1 / 2 := by
  simp [pathOptSecondSeq]

/-- Explicit formula for `pathOptFirstSeq n` when $n > 0$. -/
theorem pathOptFirstSeq_of_pos {n : ℕ} (hn : 0 < n) :
    pathOptFirstSeq n =
      1 / 2 - 1 / (n : ℝ) * ((-2 : ℝ) ^ n / (n.factorial : ℝ)) +
        ((n : ℝ) + 2) / (2 * (n : ℝ)) *
          ∑ j ∈ Finset.range (n + 1), (-2 : ℝ) ^ j / (j.factorial : ℝ) := by
  simp [pathOptFirstSeq, hn.ne']

/-- Explicit formula for `pathOptSecondSeq n` when $n > 0$. -/
theorem pathOptSecondSeq_of_pos {n : ℕ} (hn : 0 < n) :
    pathOptSecondSeq n =
      ((n : ℝ) - 1) / (2 * (n : ℝ)) - 1 / (n : ℝ) * ((-2 : ℝ) ^ n / (n.factorial : ℝ)) +
        ((n : ℝ) + 3) / (2 * (n : ℝ)) *
          ∑ j ∈ Finset.range (n + 1), (-2 : ℝ) ^ j / (j.factorial : ℝ) := by
  simp [pathOptSecondSeq, hn.ne']

/-! ### Internal Partial-Sum Helpers and Small Exact Values -/

private noncomputable def expNegTwoTerm (j : ℕ) : ℝ := (-2 : ℝ) ^ j / (j.factorial : ℝ)

private noncomputable def expNegTwoPartialSum (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (-2 : ℝ) ^ j / (j.factorial : ℝ)

private lemma expNegTwoPartialSum_zero : expNegTwoPartialSum 0 = 1 := by simp [expNegTwoPartialSum]

private lemma expNegTwoPartialSum_succ (n : ℕ) :
    expNegTwoPartialSum (n + 1) = expNegTwoPartialSum n + expNegTwoTerm (n + 1) := by
  simp [expNegTwoPartialSum, expNegTwoTerm, Finset.sum_range_succ]

private lemma expNegTwoTerm_succ_mul (k : ℕ) :
    ((k : ℝ) + 1) * expNegTwoTerm (k + 1) = -2 * expNegTwoTerm k := by
  have hkfac : ((k.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  simp only [expNegTwoTerm, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  field_simp [hkfac, hk1]

private lemma pathOptFirstSeq_eq_partialSum {n : ℕ} (hn : 0 < n) :
    pathOptFirstSeq n = 1 / 2 - 1 / (n : ℝ) * expNegTwoTerm n +
      ((n : ℝ) + 2) / (2 * (n : ℝ)) * expNegTwoPartialSum n :=
  pathOptFirstSeq_of_pos hn

private lemma pathOptSecondSeq_eq_partialSum {n : ℕ} (hn : 0 < n) :
    pathOptSecondSeq n = ((n : ℝ) - 1) / (2 * (n : ℝ)) - 1 / (n : ℝ) * expNegTwoTerm n +
      ((n : ℝ) + 3) / (2 * (n : ℝ)) * expNegTwoPartialSum n :=
  pathOptSecondSeq_of_pos hn

private lemma expNegTwoPartialSum_small :
    expNegTwoPartialSum 1 = -1 ∧ expNegTwoPartialSum 2 = 1 ∧
      expNegTwoPartialSum 3 = -1 / 3 ∧ expNegTwoPartialSum 4 = 1 / 3 ∧
      expNegTwoPartialSum 5 = 1 / 15 ∧ expNegTwoPartialSum 6 = 7 / 45 ∧
      expNegTwoPartialSum 7 = 41 / 315 ∧ expNegTwoPartialSum 8 = 43 / 315 ∧
      expNegTwoPartialSum 9 = 383 / 2835 := by
  have h1 : expNegTwoPartialSum 1 = -1 := by
    rw [expNegTwoPartialSum_succ, expNegTwoPartialSum_zero, expNegTwoTerm]; norm_num
  have h2 : expNegTwoPartialSum 2 = 1 := by
    rw [expNegTwoPartialSum_succ, h1, expNegTwoTerm]; norm_num [Nat.factorial]
  have h3 : expNegTwoPartialSum 3 = -1 / 3 := by
    rw [expNegTwoPartialSum_succ, h2, expNegTwoTerm]; norm_num [Nat.factorial]
  have h4 : expNegTwoPartialSum 4 = 1 / 3 := by
    rw [expNegTwoPartialSum_succ, h3, expNegTwoTerm]; norm_num [Nat.factorial]
  have h5 : expNegTwoPartialSum 5 = 1 / 15 := by
    rw [expNegTwoPartialSum_succ, h4, expNegTwoTerm]; norm_num [Nat.factorial]
  have h6 : expNegTwoPartialSum 6 = 7 / 45 := by
    rw [expNegTwoPartialSum_succ, h5, expNegTwoTerm]; norm_num [Nat.factorial]
  have h7 : expNegTwoPartialSum 7 = 41 / 315 := by
    rw [expNegTwoPartialSum_succ, h6, expNegTwoTerm]; norm_num [Nat.factorial]
  have h8 : expNegTwoPartialSum 8 = 43 / 315 := by
    rw [expNegTwoPartialSum_succ, h7, expNegTwoTerm]; norm_num [Nat.factorial]
  have h9 : expNegTwoPartialSum 9 = 383 / 2835 := by
    rw [expNegTwoPartialSum_succ, h8, expNegTwoTerm]; norm_num [Nat.factorial]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

@[simp, grind =] theorem pathOptFirstSeq_one : pathOptFirstSeq 1 = 1 := by
  rw [pathOptFirstSeq_eq_partialSum (by decide), expNegTwoPartialSum_small.1, expNegTwoTerm]
  norm_num

@[simp, grind =] theorem pathOptFirstSeq_two : pathOptFirstSeq 2 = 1 / 2 := by
  rw [pathOptFirstSeq_eq_partialSum (by decide), expNegTwoPartialSum_small.2.1, expNegTwoTerm]
  norm_num [Nat.factorial]

@[simp, grind =] theorem pathOptFirstSeq_three : pathOptFirstSeq 3 = 2 / 3 := by
  rw [pathOptFirstSeq_eq_partialSum (by decide), expNegTwoPartialSum_small.2.2.1,
    expNegTwoTerm]
  norm_num [Nat.factorial]

@[simp, grind =] theorem pathOptFirstSeq_four : pathOptFirstSeq 4 = 7 / 12 := by
  rw [pathOptFirstSeq_eq_partialSum (by decide), expNegTwoPartialSum_small.2.2.2.1,
    expNegTwoTerm]
  norm_num [Nat.factorial]

@[simp, grind =] theorem pathOptFirstSeq_five : pathOptFirstSeq 5 = 3 / 5 := by
  rw [pathOptFirstSeq_eq_partialSum (by decide), expNegTwoPartialSum_small.2.2.2.2.1,
    expNegTwoTerm]
  norm_num [Nat.factorial]

@[simp, grind =] theorem pathOptFirstSeq_six : pathOptFirstSeq 6 = 53 / 90 := by
  rw [pathOptFirstSeq_eq_partialSum (by decide), expNegTwoPartialSum_small.2.2.2.2.2.1,
    expNegTwoTerm]
  norm_num [Nat.factorial]

@[simp, grind =] theorem pathOptFirstSeq_seven : pathOptFirstSeq 7 = 37 / 63 := by
  rw [pathOptFirstSeq_eq_partialSum (by decide), expNegTwoPartialSum_small.2.2.2.2.2.2.1,
    expNegTwoTerm]
  norm_num [Nat.factorial]

@[simp, grind =] theorem pathOptSecondSeq_one : pathOptSecondSeq 1 = 0 := by
  rw [pathOptSecondSeq_eq_partialSum (by decide), expNegTwoPartialSum_small.1, expNegTwoTerm]
  norm_num

@[simp, grind =] theorem pathOptSecondSeq_two : pathOptSecondSeq 2 = 1 / 2 := by
  rw [pathOptSecondSeq_eq_partialSum (by decide), expNegTwoPartialSum_small.2.1, expNegTwoTerm]
  norm_num [Nat.factorial]

@[simp, grind =] theorem pathOptSecondSeq_three : pathOptSecondSeq 3 = 4 / 9 := by
  rw [pathOptSecondSeq_eq_partialSum (by decide), expNegTwoPartialSum_small.2.2.1,
    expNegTwoTerm]
  norm_num [Nat.factorial]

@[simp, grind =] theorem pathOptSecondSeq_four : pathOptSecondSeq 4 = 1 / 2 := by
  rw [pathOptSecondSeq_eq_partialSum (by decide), expNegTwoPartialSum_small.2.2.2.1,
    expNegTwoTerm]
  norm_num [Nat.factorial]

@[simp, grind =] theorem pathOptSecondSeq_five : pathOptSecondSeq 5 = 38 / 75 := by
  rw [pathOptSecondSeq_eq_partialSum (by decide), expNegTwoPartialSum_small.2.2.2.2.1,
    expNegTwoTerm]
  norm_num [Nat.factorial]

@[simp, grind =] theorem pathOptSecondSeq_six : pathOptSecondSeq 6 = 14 / 27 := by
  rw [pathOptSecondSeq_eq_partialSum (by decide), expNegTwoPartialSum_small.2.2.2.2.2.1,
    expNegTwoTerm]
  norm_num [Nat.factorial]

@[simp, grind =] theorem pathOptSecondSeq_seven : pathOptSecondSeq 7 = 386 / 735 := by
  rw [pathOptSecondSeq_eq_partialSum (by decide), expNegTwoPartialSum_small.2.2.2.2.2.2.1,
    expNegTwoTerm]
  norm_num [Nat.factorial]

private lemma pathOptSecondSeq_eight : pathOptSecondSeq 8 = 191 / 360 := by
  rw [pathOptSecondSeq_eq_partialSum (by decide), expNegTwoPartialSum_small.2.2.2.2.2.2.2.1,
    expNegTwoTerm]
  norm_num [Nat.factorial]

/-- Exact rational values of `pathOptFirstSeq n` for $1 \le n \le 7$. -/
theorem pathOptFirstSeq_table_values :
    pathOptFirstSeq 1 = 1 ∧ pathOptFirstSeq 2 = 1 / 2 ∧ pathOptFirstSeq 3 = 2 / 3 ∧
      pathOptFirstSeq 4 = 7 / 12 ∧ pathOptFirstSeq 5 = 3 / 5 ∧
      pathOptFirstSeq 6 = 53 / 90 ∧ pathOptFirstSeq 7 = 37 / 63 := by
  simp

/-- Exact rational values of `pathOptSecondSeq n` for $1 \le n \le 7$. -/
theorem pathOptSecondSeq_table_values :
    pathOptSecondSeq 1 = 0 ∧ pathOptSecondSeq 2 = 1 / 2 ∧ pathOptSecondSeq 3 = 4 / 9 ∧
      pathOptSecondSeq 4 = 1 / 2 ∧ pathOptSecondSeq 5 = 38 / 75 ∧
      pathOptSecondSeq 6 = 14 / 27 ∧ pathOptSecondSeq 7 = 386 / 735 := by
  simp

/-! ### Asymptotic Convergence -/

/-- The exponential power series $\sum_{j = 0}^\infty (-2)^j / j!$ sums to $e^{-2}$. -/
theorem hasSum_neg_two_pow_div_factorial :
    HasSum (fun j : ℕ ↦ (-2 : ℝ) ^ j / (j.factorial : ℝ)) (Real.exp (-2)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp (-2 : ℝ)

private lemma tendsto_expNegTwoPartialSum :
    Filter.Tendsto expNegTwoPartialSum Filter.atTop (nhds (Real.exp (-2))) := by
  change Filter.Tendsto
    ((fun m : ℕ ↦ ∑ j ∈ Finset.range m, (-2 : ℝ) ^ j / (j.factorial : ℝ)) ∘ fun n ↦ n + 1)
    Filter.atTop (nhds (Real.exp (-2)))
  exact hasSum_neg_two_pow_div_factorial.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)

private lemma tendsto_expNegTwoTerm_zero :
    Filter.Tendsto expNegTwoTerm Filter.atTop (nhds 0) :=
  hasSum_neg_two_pow_div_factorial.summable.tendsto_atTop_zero

/-- The sequence $p_n$ converges to $(1 + e^{-2}) / 2$ as $n \to \infty$. -/
theorem tendsto_pathOptFirstSeq :
    Filter.Tendsto pathOptFirstSeq Filter.atTop (nhds ((1 + Real.exp (-2)) / 2)) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hmain : Filter.Tendsto
      (fun n : ℕ ↦ 1 / 2 - (1 / (n : ℝ)) * expNegTwoTerm n +
        (1 / 2 + 1 / (n : ℝ)) * expNegTwoPartialSum n)
      Filter.atTop
      (nhds (1 / 2 - 0 * 0 + (1 / 2 + 0) * Real.exp (-2))) :=
    ((tendsto_const_nhds.sub (hinv.mul tendsto_expNegTwoTerm_zero)).add
      ((tendsto_const_nhds.add hinv).mul tendsto_expNegTwoPartialSum))
  have hlim : (1 / 2 - 0 * 0 + (1 / 2 + 0) * Real.exp (-2) : ℝ) = (1 + Real.exp (-2)) / 2 := by
    ring
  rw [hlim] at hmain
  refine hmain.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : 0 < n := hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  rw [pathOptFirstSeq_eq_partialSum hn_pos]
  field_simp [hn_ne]

/-- The sequence $q_n$ converges to $(1 + e^{-2}) / 2$ as $n \to \infty$. -/
theorem tendsto_pathOptSecondSeq :
    Filter.Tendsto pathOptSecondSeq Filter.atTop (nhds ((1 + Real.exp (-2)) / 2)) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hmain : Filter.Tendsto
      (fun n : ℕ ↦ (1 / 2 - 1 / 2 * (1 / (n : ℝ))) - (1 / (n : ℝ)) * expNegTwoTerm n +
        (1 / 2 + 3 / 2 * (1 / (n : ℝ))) * expNegTwoPartialSum n)
      Filter.atTop
      (nhds ((1 / 2 - 1 / 2 * 0) - 0 * 0 + (1 / 2 + 3 / 2 * 0) * Real.exp (-2))) :=
    (((tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)).sub
      (hinv.mul tendsto_expNegTwoTerm_zero)).add
      ((tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).mul tendsto_expNegTwoPartialSum))
  have hlim : ((1 / 2 - 1 / 2 * 0) - 0 * 0 + (1 / 2 + 3 / 2 * 0) * Real.exp (-2) : ℝ) =
      (1 + Real.exp (-2)) / 2 := by
    ring
  rw [hlim] at hmain
  refine hmain.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : 0 < n := hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  rw [pathOptSecondSeq_eq_partialSum hn_pos]
  field_simp [hn_ne]

/-! ### Endpoint and Averaging Recurrences -/

private lemma mul_pathOptFirstSeq_of_pos {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * pathOptFirstSeq n =
      (n : ℝ) / 2 - expNegTwoTerm n + ((n : ℝ) + 2) / 2 * expNegTwoPartialSum n := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [pathOptFirstSeq_eq_partialSum hn]
  field_simp [hn_ne]

private lemma mul_pathOptSecondSeq_of_pos {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * pathOptSecondSeq n =
      ((n : ℝ) - 1) / 2 - expNegTwoTerm n + ((n : ℝ) + 3) / 2 * expNegTwoPartialSum n := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [pathOptSecondSeq_eq_partialSum hn]
  field_simp [hn_ne]

/-- Endpoint recurrence expressing $p_n$ in terms of $q_{n - 1}$ for every positive integer $n$. -/
theorem pathOptFirstSeq_eq_endpoint {n : ℕ} (hn : 0 < n) :
    pathOptFirstSeq n =
      1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) * pathOptSecondSeq (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rcases m with _ | k
  · norm_num
  · change pathOptFirstSeq (k + 2) =
      1 / ((k + 2 : ℕ) : ℝ) +
        (((k + 2 : ℕ) : ℝ) - 1) / ((k + 2 : ℕ) : ℝ) * pathOptSecondSeq (k + 1)
    have hm_pos : 0 < k + 1 := Nat.succ_pos k
    have hn_pos : 0 < k + 2 := Nat.succ_pos (k + 1)
    have hn_ne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmul : ((k + 2 : ℕ) : ℝ) * pathOptFirstSeq (k + 2) =
        1 + ((k + 1 : ℕ) : ℝ) * pathOptSecondSeq (k + 1) := by
      rw [mul_pathOptFirstSeq_of_pos hn_pos, mul_pathOptSecondSeq_of_pos hm_pos,
        expNegTwoPartialSum_succ (k + 1)]
      have hterm := expNegTwoTerm_succ_mul (k + 1)
      have hk2 : k + 1 + 1 = k + 2 := rfl
      rw [hk2] at hterm
      push_cast at hterm ⊢
      linarith
    have hgoal : pathOptFirstSeq (k + 2) * ((k + 2 : ℕ) : ℝ) =
        (1 / ((k + 2 : ℕ) : ℝ) +
          (((k + 2 : ℕ) : ℝ) - 1) / ((k + 2 : ℕ) : ℝ) * pathOptSecondSeq (k + 1)) *
          ((k + 2 : ℕ) : ℝ) := by
      field_simp [hn_ne]
      push_cast at hmul ⊢
      linarith
    exact mul_right_cancel₀ hn_ne hgoal

/-- Quadratic difference identity $(k + 1)^2 q_{k + 1} - k^2 q_k = 2 k p_k$ for all $k \in
\mathbb{N}$. -/
theorem sq_mul_pathOptSecondSeq_sub_eq (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) ^ 2 * pathOptSecondSeq (k + 1) - (k : ℝ) ^ 2 * pathOptSecondSeq k =
      2 * (k : ℝ) * pathOptFirstSeq k := by
  rcases k with _ | m
  · simp
  · change ((m + 2 : ℕ) : ℝ) ^ 2 * pathOptSecondSeq (m + 2) -
        ((m + 1 : ℕ) : ℝ) ^ 2 * pathOptSecondSeq (m + 1) =
      2 * ((m + 1 : ℕ) : ℝ) * pathOptFirstSeq (m + 1)
    have hm_pos : 0 < m + 1 := Nat.succ_pos m
    have hm1_pos : 0 < m + 2 := Nat.succ_pos (m + 1)
    have hq1 : ((m + 2 : ℕ) : ℝ) ^ 2 * pathOptSecondSeq (m + 2) =
        ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) * pathOptSecondSeq (m + 2)) := by ring
    have hq0 : ((m + 1 : ℕ) : ℝ) ^ 2 * pathOptSecondSeq (m + 1) =
        ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * pathOptSecondSeq (m + 1)) := by ring
    have hp0 : 2 * ((m + 1 : ℕ) : ℝ) * pathOptFirstSeq (m + 1) =
        2 * (((m + 1 : ℕ) : ℝ) * pathOptFirstSeq (m + 1)) := by ring
    rw [hq1, hq0, hp0, mul_pathOptSecondSeq_of_pos hm1_pos, mul_pathOptSecondSeq_of_pos hm_pos,
      mul_pathOptFirstSeq_of_pos hm_pos, expNegTwoPartialSum_succ (m + 1)]
    have hterm := expNegTwoTerm_succ_mul (m + 1)
    have hm2 : m + 1 + 1 = m + 2 := rfl
    rw [hm2] at hterm
    push_cast at hterm ⊢
    linear_combination (((m : ℝ) + 3) / 2) * hterm

/-- Telescoped identity $n^2 q_n = 2 \sum_{k = 0}^{n - 1} k p_k$ for all $n \in \mathbb{N}$. -/
theorem sq_mul_pathOptSecondSeq_eq_two_mul_sum_range (n : ℕ) :
    (n : ℝ) ^ 2 * pathOptSecondSeq n =
      2 * ∑ k ∈ Finset.range n, (k : ℝ) * pathOptFirstSeq k := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hdiff := sq_mul_pathOptSecondSeq_sub_eq k
    linarith

/-- Averaging recurrence for $q_n$ indexed over `Fin n`, expressing $q_n$ as the uniform average
over all $n$ vertex splits of a path on $n$ vertices. -/
theorem pathOptSecondSeq_eq_avg_fin {n : ℕ} (hn : 0 < n) :
    pathOptSecondSeq n =
      1 / (n : ℝ) * ∑ i : Fin n,
        (((i : ℕ) : ℝ) / (n : ℝ) * pathOptFirstSeq (i : ℕ) +
          ((n : ℝ) - 1 - ((i : ℕ) : ℝ)) / (n : ℝ) * pathOptFirstSeq (n - 1 - (i : ℕ))) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Finset.sum_add_distrib]
  have hleft :
      (∑ i : Fin n, ((i : ℕ) : ℝ) / (n : ℝ) * pathOptFirstSeq (i : ℕ)) =
        1 / (n : ℝ) * ∑ j ∈ Finset.range n, (j : ℝ) * pathOptFirstSeq j := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (j : ℝ) / (n : ℝ) * pathOptFirstSeq j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hright :
      (∑ i : Fin n, ((n : ℝ) - 1 - ((i : ℕ) : ℝ)) / (n : ℝ) *
          pathOptFirstSeq (n - 1 - (i : ℕ))) =
        1 / (n : ℝ) * ∑ j ∈ Finset.range n, (j : ℝ) * pathOptFirstSeq j := by
    have hcast :
        (∑ i : Fin n, ((n : ℝ) - 1 - ((i : ℕ) : ℝ)) / (n : ℝ) *
            pathOptFirstSeq (n - 1 - (i : ℕ))) =
          ∑ j ∈ Finset.range n,
            (((n - 1 - j : ℕ) : ℝ) / (n : ℝ) * pathOptFirstSeq (n - 1 - j)) := by
      rw [← Fin.sum_univ_eq_sum_range
        (fun j ↦ ((n - 1 - j : ℕ) : ℝ) / (n : ℝ) * pathOptFirstSeq (n - 1 - j))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi1 : (i : ℕ) ≤ n - 1 := Nat.le_pred_of_lt i.isLt
      have hn1 : 1 ≤ n := hn
      rw [Nat.cast_sub hi1, Nat.cast_sub hn1, Nat.cast_one]
    rw [hcast, Finset.sum_range_reflect
      (fun j ↦ (j : ℝ) / (n : ℝ) * pathOptFirstSeq j) n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hleft, hright]
  have hsq := sq_mul_pathOptSecondSeq_eq_two_mul_sum_range n
  have hgoal : pathOptSecondSeq n * (n : ℝ) ^ 2 =
      (1 / (n : ℝ) *
        (1 / (n : ℝ) * ∑ j ∈ Finset.range n, (j : ℝ) * pathOptFirstSeq j +
          1 / (n : ℝ) * ∑ j ∈ Finset.range n, (j : ℝ) * pathOptFirstSeq j)) * (n : ℝ) ^ 2 := by
    field_simp [hn_ne]
    linarith
  exact mul_right_cancel₀ (pow_ne_zero 2 hn_ne) hgoal

/-- Averaging recurrence expressing $q_n$ over $1 \le k \le n$ in terms of $p_0, \dots,
p_{n - 1}$. -/
theorem pathOptSecondSeq_eq_avg_Icc {n : ℕ} (hn : 0 < n) :
    pathOptSecondSeq n =
      1 / (n : ℝ) * ∑ k ∈ Finset.Icc 1 n,
        (((k : ℝ) - 1) / (n : ℝ) * pathOptFirstSeq (k - 1) +
          ((n : ℝ) - (k : ℝ)) / (n : ℝ) * pathOptFirstSeq (n - k)) := by
  rw [pathOptSecondSeq_eq_avg_fin hn]
  congr 1
  refine Finset.sum_bij (fun (i : Fin n) _ ↦ (i : ℕ) + 1) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), i.isLt⟩
  · intro i₁ _ i₂ _ h
    exact Fin.ext (Nat.add_right_cancel h)
  · intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    refine ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    exact Nat.sub_add_cancel hk1
  · intro i _
    have hsub : n - ((i : ℕ) + 1) = n - 1 - (i : ℕ) := by omega
    rw [Nat.add_sub_cancel, hsub]
    push_cast
    ring

/-! ### Alternating Series Remainder and Linear Bounds on $n q_n$ -/

private noncomputable def absExpTerm (j : ℕ) : ℝ := (2 : ℝ) ^ j / (j.factorial : ℝ)

private lemma absExpTerm_nonneg (j : ℕ) : 0 ≤ absExpTerm j := by unfold absExpTerm; positivity

private lemma absExpTerm_succ_le {j : ℕ} (hj : 1 ≤ j) : absExpTerm (j + 1) ≤ absExpTerm j := by
  have hfac : (j.factorial : ℝ) > 0 := Nat.cast_pos.mpr (Nat.factorial_pos j)
  have hj1 : (2 : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hj
  have hrel : absExpTerm (j + 1) = (2 / ((j : ℝ) + 1)) * absExpTerm j := by
    simp only [absExpTerm, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    field_simp [hfac.ne']
  rw [hrel]
  have hdiv : 2 / ((j : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr hj1
  nlinarith [absExpTerm_nonneg j]

private lemma expNegTwoTerm_even (k : ℕ) : expNegTwoTerm (2 * k) = absExpTerm (2 * k) := by
  simp only [expNegTwoTerm, absExpTerm, pow_mul]; norm_num

private lemma expNegTwoTerm_odd (k : ℕ) :
    expNegTwoTerm (2 * k + 1) = -absExpTerm (2 * k + 1) := by
  simp only [expNegTwoTerm, absExpTerm, pow_add, pow_mul, pow_one]; norm_num; ring

private lemma antitone_expNegTwoPartialSum_even :
    Antitone (fun k : ℕ ↦ expNegTwoPartialSum (2 * k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hstep : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
  rw [hstep, expNegTwoPartialSum_succ (2 * k + 1), expNegTwoPartialSum_succ (2 * k)]
  have he : expNegTwoTerm (2 * k + 1 + 1) = absExpTerm (2 * (k + 1)) := by
    rw [← hstep, expNegTwoTerm_even]
  have hle : absExpTerm (2 * (k + 1)) ≤ absExpTerm (2 * k + 1) := by
    have hk : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hk]; exact absExpTerm_succ_le (by omega)
  rw [expNegTwoTerm_odd, he]; linarith

private lemma monotone_expNegTwoPartialSum_odd :
    Monotone (fun k : ℕ ↦ expNegTwoPartialSum (2 * k + 1)) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have hstep : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
  have hstep' : 2 * k + 2 = (2 * k + 1) + 1 := by omega
  rw [hstep, expNegTwoPartialSum_succ (2 * k + 2), hstep', expNegTwoPartialSum_succ (2 * k + 1)]
  have he : expNegTwoTerm (2 * k + 1 + 1) = absExpTerm (2 * (k + 1)) := by
    have hk2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [hk2, expNegTwoTerm_even]
  have ho : expNegTwoTerm (2 * k + 1 + 1 + 1) = -absExpTerm (2 * (k + 1) + 1) := by
    have hk3 : 2 * k + 1 + 1 + 1 = 2 * (k + 1) + 1 := by omega
    rw [hk3, expNegTwoTerm_odd]
  rw [he, ho]; linarith [absExpTerm_succ_le (by omega : 1 ≤ 2 * (k + 1))]

private lemma exp_neg_two_le_partialSum_even (k : ℕ) :
    Real.exp (-2) ≤ expNegTwoPartialSum (2 * k) :=
  le_of_tendsto (tendsto_expNegTwoPartialSum.comp
    (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a hab ↦ by omega⟩))
    (Filter.eventually_atTop.mpr ⟨k, fun _ hkm ↦ antitone_expNegTwoPartialSum_even hkm⟩)

private lemma partialSum_odd_le_exp_neg_two (k : ℕ) :
    expNegTwoPartialSum (2 * k + 1) ≤ Real.exp (-2) :=
  ge_of_tendsto (tendsto_expNegTwoPartialSum.comp
    (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a hab ↦ by omega⟩))
    (Filter.eventually_atTop.mpr ⟨k, fun _ hkm ↦ monotone_expNegTwoPartialSum_odd hkm⟩)

private lemma exp_neg_two_rational_bounds :
    (383 : ℝ) / 2835 ≤ Real.exp (-2) ∧ Real.exp (-2) ≤ (43 : ℝ) / 315 := by
  have hlow : expNegTwoPartialSum 9 ≤ Real.exp (-2) := by
    simpa using partialSum_odd_le_exp_neg_two 4
  have hhigh : Real.exp (-2) ≤ expNegTwoPartialSum 8 := by
    simpa using exp_neg_two_le_partialSum_even 4
  rw [expNegTwoPartialSum_small.2.2.2.2.2.2.2.2] at hlow
  rw [expNegTwoPartialSum_small.2.2.2.2.2.2.2.1] at hhigh
  exact ⟨hlow, hhigh⟩

/-- Alternating-series remainder estimate
$\left|\sum_{j = 0}^n (-2)^j / j! - e^{-2}\right| \le 2^{n + 1} / (n + 1)!$ for all $n \in
\mathbb{N}$. -/
theorem abs_sum_neg_two_pow_div_factorial_sub_exp_le (n : ℕ) :
    |∑ j ∈ Finset.range (n + 1), (-2 : ℝ) ^ j / (j.factorial : ℝ) - Real.exp (-2)| ≤
      (2 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  change |expNegTwoPartialSum n - Real.exp (-2)| ≤ absExpTerm (n + 1)
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h1 := exp_neg_two_le_partialSum_even k
    have h2 := partialSum_odd_le_exp_neg_two k
    rw [expNegTwoPartialSum_succ (2 * k), expNegTwoTerm_odd] at h2
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · have h1 := partialSum_odd_le_exp_neg_two k
    have h2 := exp_neg_two_le_partialSum_even (k + 1)
    have hk : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hk, expNegTwoPartialSum_succ (2 * k + 1), ← hk, expNegTwoTerm_even, hk] at h2
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Error bound relating $n q_n$ to its asymptotic linear approximation
$\frac{1 + e^{-2}}{2} n - \frac{1 - 3 e^{-2}}{2}$ for all positive integers $n$. -/
theorem abs_mul_pathOptSecondSeq_sub_linear_le {n : ℕ} (hn : 0 < n) :
    |(n : ℝ) * pathOptSecondSeq n - (1 + Real.exp (-2)) / 2 * (n : ℝ) +
        (1 - 3 * Real.exp (-2)) / 2| ≤
      ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hident : (n : ℝ) * pathOptSecondSeq n - (1 + Real.exp (-2)) / 2 * (n : ℝ) +
      (1 - 3 * Real.exp (-2)) / 2 =
    -expNegTwoTerm n + ((n : ℝ) + 3) / 2 * (expNegTwoPartialSum n - Real.exp (-2)) := by
    rw [mul_pathOptSecondSeq_of_pos hn]; ring
  rw [hident]
  have htri := abs_add_le (-expNegTwoTerm n)
    (((n : ℝ) + 3) / 2 * (expNegTwoPartialSum n - Real.exp (-2)))
  have habs_term : |-expNegTwoTerm n| = absExpTerm n := by
    have hfac : (0 : ℝ) ≤ (n.factorial : ℝ) := by positivity
    rw [abs_neg, expNegTwoTerm, abs_div, abs_pow, abs_of_nonneg hfac]
    norm_num; rfl
  have hn3_pos : (0 : ℝ) ≤ ((n : ℝ) + 3) / 2 := by positivity
  have habs_rem : |((n : ℝ) + 3) / 2 * (expNegTwoPartialSum n - Real.exp (-2))| ≤
      ((n : ℝ) + 3) / 2 * absExpTerm (n + 1) := by
    rw [abs_mul, abs_of_nonneg hn3_pos]
    exact mul_le_mul_of_nonneg_left (abs_sum_neg_two_pow_div_factorial_sub_exp_le n) hn3_pos
  have hcomb : absExpTerm n + ((n : ℝ) + 3) / 2 * absExpTerm (n + 1) =
      ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [absExpTerm, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    field_simp [hfac, hn1]; ring
  linarith

private noncomputable def scaledRemainderBound (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)

private lemma scaledRemainderBound_le_eight_div_sixty_three {n : ℕ} (hn : 8 ≤ n) :
    scaledRemainderBound n ≤ 8 / 63 := by
  induction n, hn using Nat.le_induction with
  | base => unfold scaledRemainderBound; norm_num [Nat.factorial]
  | succ m hm ih =>
    have hfac : ((m + 1).factorial : ℝ) > 0 := Nat.cast_pos.mpr (Nat.factorial_pos (m + 1))
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hstep : scaledRemainderBound (m + 1) =
        (2 * ((m : ℝ) + 3) / (((m : ℝ) + 1) * ((m : ℝ) + 2))) * scaledRemainderBound m := by
      unfold scaledRemainderBound
      rw [Nat.factorial_succ (m + 1), pow_succ (2 : ℝ) (m + 1)]; push_cast
      field_simp [hfac.ne', hm1.ne', hm2.ne']; ring
    have hratio : 2 * ((m : ℝ) + 3) / (((m : ℝ) + 1) * ((m : ℝ) + 2)) ≤ 1 := by
      rw [div_le_one (mul_pos hm1 hm2)]
      have hm8 : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    have hnonneg : 0 ≤ scaledRemainderBound m := by unfold scaledRemainderBound; positivity
    rw [hstep]; nlinarith

private lemma linearRemainderBound_le_one_div_twenty_five {n : ℕ} (hn : 8 ≤ n) :
    ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ 1 / 25 := by
  have hscaled := scaledRemainderBound_le_eight_div_sixty_three hn
  have hn8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (9 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hpos : (0 : ℝ) ≤ ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    positivity
  have hsc_eq : scaledRemainderBound n =
      ((n : ℝ) + 1) * (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
    unfold scaledRemainderBound; ring
  have hmul := mul_le_mul_of_nonneg_right hn1 hpos
  linarith

/-- Lower linear bound $\frac{1 + e^{-2}}{2} n - \frac{3}{8} \le n q_n$ for all $n \ge 3$. -/
theorem sub_three_eighths_le_mul_pathOptSecondSeq {n : ℕ} (hn : 3 ≤ n) :
    (1 + Real.exp (-2)) / 2 * (n : ℝ) - 3 / 8 ≤ (n : ℝ) * pathOptSecondSeq n := by
  rcases exp_neg_two_rational_bounds with ⟨hexp_lo, hexp_hi⟩
  by_cases h7 : n ≤ 7
  · interval_cases n
    · rw [pathOptSecondSeq_three]; linarith
    · rw [pathOptSecondSeq_four]; linarith
    · rw [pathOptSecondSeq_five]; linarith
    · rw [pathOptSecondSeq_six]; linarith
    · rw [pathOptSecondSeq_seven]; linarith
  · have hrem := linearRemainderBound_le_one_div_twenty_five (by omega : 8 ≤ n)
    have hlow := (abs_le.mp (abs_mul_pathOptSecondSeq_sub_linear_le (by omega : 0 < n))).1
    linarith

/-- Upper linear bound $n q_n \le \frac{1 + e^{-2}}{2} n - \frac{1}{4}$ for all $n \ge 3$. -/
theorem mul_pathOptSecondSeq_le_sub_one_fourth {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) * pathOptSecondSeq n ≤ (1 + Real.exp (-2)) / 2 * (n : ℝ) - 1 / 4 := by
  rcases exp_neg_two_rational_bounds with ⟨hexp_lo, hexp_hi⟩
  by_cases h7 : n ≤ 7
  · interval_cases n
    · rw [pathOptSecondSeq_three]; linarith
    · rw [pathOptSecondSeq_four]; linarith
    · rw [pathOptSecondSeq_five]; linarith
    · rw [pathOptSecondSeq_six]; linarith
    · rw [pathOptSecondSeq_seven]; linarith
  · have hrem := linearRemainderBound_le_one_div_twenty_five (by omega : 8 ≤ n)
    have hhigh := (abs_le.mp (abs_mul_pathOptSecondSeq_sub_linear_le (by omega : 0 < n))).2
    linarith

/-- Combined two-sided linear bounds
$\frac{1 + e^{-2}}{2} n - \frac{3}{8} \le n q_n \le \frac{1 + e^{-2}}{2} n - \frac{1}{4}$ for
all $n \ge 3$. -/
theorem mul_pathOptSecondSeq_bounds_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (1 + Real.exp (-2)) / 2 * (n : ℝ) - 3 / 8 ≤ (n : ℝ) * pathOptSecondSeq n ∧
      (n : ℝ) * pathOptSecondSeq n ≤ (1 + Real.exp (-2)) / 2 * (n : ℝ) - 1 / 4 := by
  exact ⟨sub_three_eighths_le_mul_pathOptSecondSeq hn,
    mul_pathOptSecondSeq_le_sub_one_fourth hn⟩

/-- Global upper linear bound $n q_n \le \frac{1 + e^{-2}}{2} n - \frac{1}{8}$ for all positive
integers $n$. -/
theorem mul_pathOptSecondSeq_le_sub_one_eighth {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * pathOptSecondSeq n ≤ (1 + Real.exp (-2)) / 2 * (n : ℝ) - 1 / 8 := by
  by_cases hn3 : 3 ≤ n
  · linarith [mul_pathOptSecondSeq_le_sub_one_fourth hn3]
  · rcases exp_neg_two_rational_bounds with ⟨hexp_lo, _⟩
    interval_cases n
    · rw [pathOptSecondSeq_one]; linarith
    · rw [pathOptSecondSeq_two]; linarith

/-! ### Monotonicity Properties of $q_n$ -/

/-- Strict decrease between $n = 2$ and $n = 3$: $q_3 = 4 / 9 < 1 / 2 = q_2$. -/
theorem pathOptSecondSeq_three_lt_two : pathOptSecondSeq 3 < pathOptSecondSeq 2 := by
  rw [pathOptSecondSeq_three, pathOptSecondSeq_two]; norm_num

/-- The sequence $\{q_n\}_{n \ge 1}$ is not monotone increasing on $[1, \infty)$. -/
theorem not_monotoneOn_pathOptSecondSeq_Ici_one :
    ¬MonotoneOn pathOptSecondSeq (Set.Ici 1) := by
  intro hmono
  have hle := hmono (by decide : (2 : ℕ) ∈ Set.Ici 1) (by decide : (3 : ℕ) ∈ Set.Ici 1)
    (by decide : 2 ≤ 3)
  linarith [pathOptSecondSeq_three_lt_two]

private lemma pathOptSecondSeq_lt_succ_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    pathOptSecondSeq n < pathOptSecondSeq (n + 1) := by
  by_cases h7 : n ≤ 7
  · interval_cases n
    · rw [pathOptSecondSeq_three, pathOptSecondSeq_four]; norm_num
    · rw [pathOptSecondSeq_four, pathOptSecondSeq_five]; norm_num
    · rw [pathOptSecondSeq_five, pathOptSecondSeq_six]; norm_num
    · rw [pathOptSecondSeq_six, pathOptSecondSeq_seven]; norm_num
    · rw [pathOptSecondSeq_seven, pathOptSecondSeq_eight]; norm_num
  · have hn8 : 8 ≤ n := by omega
    rcases exp_neg_two_rational_bounds with ⟨_, hexp_hi⟩
    let b : ℕ → ℝ := fun m ↦ ((m : ℝ) + 2) * (2 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)
    have hqn_hi : (n : ℝ) * pathOptSecondSeq n ≤
        (1 + Real.exp (-2)) / 2 * (n : ℝ) - (1 - 3 * Real.exp (-2)) / 2 + b n := by
      have h := (abs_le.mp (abs_mul_pathOptSecondSeq_sub_linear_le (by omega : 0 < n))).2
      dsimp [b]; linarith
    have hqn1_lo :
        (1 + Real.exp (-2)) / 2 * ((n + 1 : ℕ) : ℝ) - (1 - 3 * Real.exp (-2)) / 2 - b (n + 1) ≤
          ((n + 1 : ℕ) : ℝ) * pathOptSecondSeq (n + 1) := by
      have h := (abs_le.mp (abs_mul_pathOptSecondSeq_sub_linear_le (by omega : 0 < n + 1))).1
      dsimp [b]; linarith
    have hbn : ((n : ℝ) + 1) * b n ≤ 8 / 63 := by
      have hsc := scaledRemainderBound_le_eight_div_sixty_three hn8
      have heq : ((n : ℝ) + 1) * b n = scaledRemainderBound n := by
        dsimp [b, scaledRemainderBound]; ring
      linarith
    have hbn1 : (n : ℝ) * b (n + 1) ≤ 8 / 63 := by
      have hsc := scaledRemainderBound_le_eight_div_sixty_three (Nat.le_succ_of_le hn8)
      have hb_nonneg : 0 ≤ b (n + 1) := by dsimp [b]; positivity
      have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
      have hmul := mul_le_mul_of_nonneg_right hn_le hb_nonneg
      have heq : (((n + 1 : ℕ) : ℝ) + 1) * b (n + 1) = scaledRemainderBound (n + 1) := by
        dsimp [b, scaledRemainderBound]; push_cast; ring
      linarith
    have hn_rpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1_rpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hprod_diff :
        0 < ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) * (pathOptSecondSeq (n + 1) - pathOptSecondSeq n) := by
      have hmul1 := mul_le_mul_of_nonneg_left hqn1_lo hn_rpos.le
      have hmul2 := mul_le_mul_of_nonneg_left hqn_hi hn1_rpos.le
      have hfactor : (n : ℝ) * (((n + 1 : ℕ) : ℝ) * pathOptSecondSeq (n + 1)) -
          ((n + 1 : ℕ) : ℝ) * ((n : ℝ) * pathOptSecondSeq n) =
        ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) * (pathOptSecondSeq (n + 1) - pathOptSecondSeq n) := by
        ring
      push_cast at hmul1 hmul2 hbn1 hfactor ⊢; linarith
    have hsub_pos := pos_of_mul_pos_right hprod_diff (mul_pos hn_rpos hn1_rpos).le
    linarith

/-- The sequence $\{q_n\}_{n \ge 3}$ is strictly increasing on $[3, \infty)$. -/
theorem strictMonoOn_pathOptSecondSeq_Ici_three :
    StrictMonoOn pathOptSecondSeq (Set.Ici 3) := by
  intro a ha b hb hab
  clear hb
  have ha3 : 3 ≤ a := ha
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  clear hab
  induction d with
  | zero => exact pathOptSecondSeq_lt_succ_of_three_le ha3
  | succ k ih =>
    have hak : 3 ≤ a + k + 1 := by omega
    have hstep := pathOptSecondSeq_lt_succ_of_three_le hak
    have hadd : a + (k + 1) + 1 = (a + k + 1) + 1 := by omega
    rw [hadd]
    exact ih.trans hstep

/-! ### Superadditivity and Maximum Recurrence -/

/-- Exact verification of the small cases $(m, n) \in \{(1, 1), (1, 2), (2, 2)\}$ for
superadditivity of $n \mapsto n q_n$. -/
theorem superadditive_mul_pathOptSecondSeq_small_cases :
    ((1 : ℝ) * pathOptSecondSeq 1 + (1 : ℝ) * pathOptSecondSeq 1 = 0 ∧
        (2 : ℝ) * pathOptSecondSeq 2 = 1) ∧
      ((1 : ℝ) * pathOptSecondSeq 1 + (2 : ℝ) * pathOptSecondSeq 2 = 1 ∧
        (3 : ℝ) * pathOptSecondSeq 3 = 4 / 3) ∧
      ((2 : ℝ) * pathOptSecondSeq 2 + (2 : ℝ) * pathOptSecondSeq 2 = 2 ∧
        (4 : ℝ) * pathOptSecondSeq 4 = 2) := by
  rw [pathOptSecondSeq_one, pathOptSecondSeq_two, pathOptSecondSeq_three, pathOptSecondSeq_four]
  norm_num

private lemma superadditive_mul_pathOptSecondSeq_of_le {m n : ℕ} (hmn : m ≤ n) :
    (m : ℝ) * pathOptSecondSeq m + (n : ℝ) * pathOptSecondSeq n ≤
      ((m + n : ℕ) : ℝ) * pathOptSecondSeq (m + n) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    by_cases hn2 : n ≤ 2
    · interval_cases n
      · omega
      · have hm1 : m = 1 := by omega
        subst hm1; rw [pathOptSecondSeq_one, pathOptSecondSeq_two]; norm_num
      · interval_cases m
        · rw [pathOptSecondSeq_one, pathOptSecondSeq_two, pathOptSecondSeq_three]; norm_num
        · rw [pathOptSecondSeq_two, pathOptSecondSeq_four]; norm_num
    · have hn3 : 3 ≤ n := by omega
      have hmn3 : 3 ≤ m + n := by omega
      have hm_ub := mul_pathOptSecondSeq_le_sub_one_eighth hm_pos
      have hn_ub := mul_pathOptSecondSeq_le_sub_one_fourth hn3
      have hmn_lb := sub_three_eighths_le_mul_pathOptSecondSeq hmn3
      push_cast at hmn_lb ⊢; linarith

/-- Superadditivity of $n \mapsto n q_n$: for all $m, n \in \mathbb{N}$,
$m q_m + n q_n \le (m + n) q_{m + n}$. -/
theorem superadditive_mul_pathOptSecondSeq (m n : ℕ) :
    (m : ℝ) * pathOptSecondSeq m + (n : ℝ) * pathOptSecondSeq n ≤
      ((m + n : ℕ) : ℝ) * pathOptSecondSeq (m + n) := by
  rcases le_total m n with hmn | hnm
  · exact superadditive_mul_pathOptSecondSeq_of_le hmn
  · rw [add_comm ((m : ℝ) * pathOptSecondSeq m), Nat.add_comm m n]
    exact superadditive_mul_pathOptSecondSeq_of_le hnm

/-- Maximum recurrence expressing $p_n$ as the maximum over all $1 \le k \le n$ of
$\frac{1}{n} + \frac{k - 1}{n} q_{k - 1} + \frac{n - k}{n} q_{n - k}$. -/
theorem pathOptFirstSeq_eq_sup'_Icc {n : ℕ} (hn : 0 < n) :
    pathOptFirstSeq n =
      (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) fun k ↦
        1 / (n : ℝ) + ((k : ℝ) - 1) / (n : ℝ) * pathOptSecondSeq (k - 1) +
          ((n : ℝ) - (k : ℝ)) / (n : ℝ) * pathOptSecondSeq (n - k) := by
  apply le_antisymm
  · have hmem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
    refine le_trans ?_ (Finset.le_sup'
      (fun k : ℕ ↦ 1 / (n : ℝ) + ((k : ℝ) - 1) / (n : ℝ) * pathOptSecondSeq (k - 1) +
        ((n : ℝ) - (k : ℝ)) / (n : ℝ) * pathOptSecondSeq (n - k)) hmem)
    rw [pathOptFirstSeq_eq_endpoint hn]; norm_num
  · refine Finset.sup'_le _ _ fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsplit : (k - 1) + (n - k) = n - 1 := by omega
    have hsup := superadditive_mul_pathOptSecondSeq (k - 1) (n - k)
    rw [hsplit, Nat.cast_sub hk1, Nat.cast_one, Nat.cast_sub hkn, Nat.cast_sub hn,
      Nat.cast_one] at hsup
    have hdiv := div_le_div_of_nonneg_right hsup hn_rpos.le
    rw [pathOptFirstSeq_eq_endpoint hn]
    have hlhs : 1 / (n : ℝ) + ((k : ℝ) - 1) / (n : ℝ) * pathOptSecondSeq (k - 1) +
        ((n : ℝ) - (k : ℝ)) / (n : ℝ) * pathOptSecondSeq (n - k) =
      1 / (n : ℝ) + (((k : ℝ) - 1) * pathOptSecondSeq (k - 1) +
        ((n : ℝ) - (k : ℝ)) * pathOptSecondSeq (n - k)) / (n : ℝ) := by ring
    have hrhs : 1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) * pathOptSecondSeq (n - 1) =
      1 / (n : ℝ) + ((n : ℝ) - 1) * pathOptSecondSeq (n - 1) / (n : ℝ) := by ring
    linarith

/-- Maximum recurrence for $p_n$ indexed over `Fin n`, matching vertex choices on a path graph
with $n$ vertices. -/
theorem pathOptFirstSeq_eq_sup'_fin {n : ℕ} (hn : 0 < n) :
    pathOptFirstSeq n =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        fun i : Fin n ↦ 1 / (n : ℝ) + ((i : ℕ) : ℝ) / (n : ℝ) * pathOptSecondSeq (i : ℕ) +
          ((n : ℝ) - 1 - ((i : ℕ) : ℝ)) / (n : ℝ) * pathOptSecondSeq (n - 1 - (i : ℕ)) := by
  rw [pathOptFirstSeq_eq_sup'_Icc hn]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    let i : Fin n := ⟨k - 1, by omega⟩
    refine le_trans ?_ (Finset.le_sup'
      (fun j : Fin n ↦ 1 / (n : ℝ) + ((j : ℕ) : ℝ) / (n : ℝ) * pathOptSecondSeq (j : ℕ) +
        ((n : ℝ) - 1 - ((j : ℕ) : ℝ)) / (n : ℝ) * pathOptSecondSeq (n - 1 - (j : ℕ)))
      (Finset.mem_univ i))
    have hi_val : (i : ℕ) = k - 1 := rfl
    have hsub : n - 1 - (k - 1) = n - k := by omega
    rw [hi_val, hsub, Nat.cast_sub hk1, Nat.cast_one]
    exact le_of_eq (by ring)
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hmem : (i : ℕ) + 1 ∈ Finset.Icc 1 n :=
      Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), i.isLt⟩
    refine le_trans ?_ (Finset.le_sup'
      (fun k : ℕ ↦ 1 / (n : ℝ) + ((k : ℝ) - 1) / (n : ℝ) * pathOptSecondSeq (k - 1) +
        ((n : ℝ) - (k : ℝ)) / (n : ℝ) * pathOptSecondSeq (n - k)) hmem)
    have hsub : n - ((i : ℕ) + 1) = n - 1 - (i : ℕ) := by omega
    rw [Nat.add_sub_cancel, hsub]; push_cast
    exact le_of_eq (by ring)

/-- `NeZero`-indexed variant of `pathOptFirstSeq_eq_sup'_fin` over `Fin n`. -/
theorem pathOptFirstSeq_eq_sup'_fin_of_neZero {n : ℕ} [NeZero n] :
    pathOptFirstSeq n =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
        1 / (n : ℝ) + ((i : ℕ) : ℝ) / (n : ℝ) * pathOptSecondSeq (i : ℕ) +
          ((n : ℝ) - 1 - ((i : ℕ) : ℝ)) / (n : ℝ) * pathOptSecondSeq (n - 1 - (i : ℕ)) := by
  exact pathOptFirstSeq_eq_sup'_fin (NeZero.pos n)

/-! ### Probability Interval Bounds -/

/-- Every entry $q_n$ is nonnegative. -/
theorem pathOptSecondSeq_nonneg (n : ℕ) : 0 ≤ pathOptSecondSeq n := by
  by_cases hn3 : 3 ≤ n
  · rcases exp_neg_two_rational_bounds with ⟨hexp_lo, _⟩
    have hlb := sub_three_eighths_le_mul_pathOptSecondSeq hn3
    have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hmul_pos : 0 ≤ (n : ℝ) * pathOptSecondSeq n := by nlinarith
    exact nonneg_of_mul_nonneg_right hmul_pos (by linarith)
  · interval_cases n
    · rw [pathOptSecondSeq_zero]; norm_num
    · rw [pathOptSecondSeq_one]
    · rw [pathOptSecondSeq_two]; norm_num

/-- Every entry $q_n$ is at most $1$. -/
theorem pathOptSecondSeq_le_one (n : ℕ) : pathOptSecondSeq n ≤ 1 := by
  by_cases hn3 : 3 ≤ n
  · rcases exp_neg_two_rational_bounds with ⟨_, hexp_hi⟩
    have hub := mul_pathOptSecondSeq_le_sub_one_fourth hn3
    have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hmul_le : (n : ℝ) * pathOptSecondSeq n ≤ (n : ℝ) * 1 := by nlinarith
    exact le_of_mul_le_mul_left hmul_le (by linarith)
  · interval_cases n
    · rw [pathOptSecondSeq_zero]; norm_num
    · rw [pathOptSecondSeq_one]; norm_num
    · rw [pathOptSecondSeq_two]; norm_num

/-- Every entry $p_n$ is strictly positive. -/
theorem pathOptFirstSeq_pos (n : ℕ) : 0 < pathOptFirstSeq n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [pathOptFirstSeq_zero]; norm_num
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    rw [pathOptFirstSeq_eq_endpoint hn]
    have hq := pathOptSecondSeq_nonneg (n - 1)
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn1 : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := div_nonneg (by linarith) (by positivity)
    have hinv : 0 < 1 / (n : ℝ) := by positivity
    nlinarith

/-- Every entry $p_n$ is nonnegative. -/
theorem pathOptFirstSeq_nonneg (n : ℕ) : 0 ≤ pathOptFirstSeq n := by
  exact (pathOptFirstSeq_pos n).le

/-- Every entry $p_n$ is at most $1$. -/
theorem pathOptFirstSeq_le_one (n : ℕ) : pathOptFirstSeq n ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [pathOptFirstSeq_zero]; norm_num
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    rw [pathOptFirstSeq_eq_endpoint hn]
    have hq := pathOptSecondSeq_le_one (n - 1)
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn1 : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := div_nonneg (by linarith) (by positivity)
    have hprod := mul_le_mul_of_nonneg_left hq hn1
    have hsum : 1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) * 1 = 1 := by field_simp [hn_ne]; ring
    linarith

end Papers.arxiv_2008_11543
