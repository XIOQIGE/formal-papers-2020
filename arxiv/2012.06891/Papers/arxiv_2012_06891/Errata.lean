module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Reza Rastegar, "Fixed
   points of a random restricted growth sequence", arXiv:2012.06891v2,
   https://arxiv.org/abs/2012.06891v2. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_06891.BivariateEGF
public import Papers.arxiv_2012_06891.Distribution

import Mathlib.Algebra.BigOperators.Field

/-!
# Compiled-Source Discrepancy Counterexamples, Repairs, and Sanity Checks

This module formalizes genuine-carrier counterexamples and sharp repairs for compiled
discrepancies in Toufik Mansour and Reza Rastegar, *Fixed points of a random restricted growth
sequence* (`arXiv:2012.06891v2`), together with concrete non-vacuity checks at $n = 1, 2, 3$,
proved under standard Lean axioms:

1. **Secondary display in Equation (3) (`main.tex:236`)**: the secondary right-hand side
   omits $q^{\mathcal{F}_n}$ in favor of $\mathcal{F}_n$, drops the $k = 0$ term, and writes
   $B_n$ in place of $S_{n,k}$. We formalize `errata236LiteralRHS`, prove failure at $x = 0$
   ($1 \neq 0$), establish strict $q$-dependence of `egfFixedPoints 1 1 q` and
   $B_2 = 2 \neq 1 = S_{2,1}$, and prove the repaired identity `egfFixedPoints_repaired_eq`.
2. **Nonemptiness of $\mathcal{R}_{0,0}$ (`main.tex:249`) and omitted $1 / n!$ in $R_m(x, y)$
   (`main.tex:251`)**: we prove `rgsWithBlocks 0 0 = {constZeroRGS 0}` (so `main.tex:249` holds
   only for $n \ge 1$), formalize `errata251LiteralTerm`, prove it is not summable at
   $m = 1, x = 1, y = 1$, and prove summability of the repaired EGF series with $1 / n!$.
3. **Concrete domain sanity checks (`n = 1, 2, 3`)**: we verify exact values of
   `expectedFixedPoints` at $n = 1, 2, 3$ and `fixedPointCountPMF 3 j` at $j = 1, 2, 3$,
   exercising Theorem 1.4 (including $1 < 2 < 3$) and Corollary 1.3 on non-trivial instances.

## Source correspondence

Source file: `main.tex` (`arXiv:2012.06891v2`):
- Line 236 (Equation (3)): secondary display for $R(x, y; q)$.
- Line 249: claim that $\mathcal{R}_{n,0} = \emptyset$ for $n \ge 0$.
- Line 251: definition of $R_m(x, y)$ omitting $1 / n!$.
- Lines 268–304 (Corollary 1.3, Theorem 1.4): concrete evaluations at $n = 1, 2, 3$.
-/

public section

open scoped Finset Nat ENNReal

namespace Papers.arxiv_2012_06891

open Combinatorics

/-! ### Erratum 1: Secondary Display in Equation (3) -/

/-- Conditional expectation $E(\mathcal{F}_n \mid \pi_{(n)} \in \mathcal{R}_{n,k})$, defaulting
to `0` when $\mathcal{R}_{n,k} = \emptyset$. -/
noncomputable def condExpFixedPoints (n k : ℕ) : ℝ :=
  if (rgsWithBlocks n k).Nonempty then
    (∑ π ∈ rgsWithBlocks n k, (numFixedPoints π : ℝ)) / (n.stirlingSecond k : ℝ)
  else 0

/-- Definitional unfolding of `condExpFixedPoints`. -/
theorem condExpFixedPoints_def (n k : ℕ) :
    condExpFixedPoints n k =
      if (rgsWithBlocks n k).Nonempty then
        (∑ π ∈ rgsWithBlocks n k, (numFixedPoints π : ℝ)) / (n.stirlingSecond k : ℝ)
      else 0 := by
  rfl

/-- Multiplication by the Stirling number $S_{n,k}$ clears the denominator in
`condExpFixedPoints n k`. -/
theorem stirling_mul_condExpFixedPoints (n k : ℕ) :
    (n.stirlingSecond k : ℝ) * condExpFixedPoints n k =
      ∑ π ∈ rgsWithBlocks n k, (numFixedPoints π : ℝ) := by
  rw [condExpFixedPoints_def]
  split_ifs with hne
  · have hpos : (n.stirlingSecond k : ℝ) ≠ 0 := by
      rw [← card_rgsWithBlocks]
      exact Nat.cast_ne_zero.2 hne.card_pos.ne'
    exact mul_div_cancel₀ _ hpos
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hs0 : n.stirlingSecond k = 0 := by rw [← card_rgsWithBlocks, hne, Finset.card_empty]
    simp [hne, hs0]

/-- When $\mathcal{R}_{n,k}$ is nonempty, `condExpFixedPoints n k` equals the expectation
$E(\mathcal{F}_\pi)$ under `uniformRGSBlockPMF n k h`. -/
theorem condExpFixedPoints_eq_expectation {n k : ℕ} (h : (rgsWithBlocks n k).Nonempty) :
    condExpFixedPoints n k =
      ∑ π : RestrictedGrowthSeq n,
        (uniformRGSBlockPMF n k h π).toReal * (numFixedPoints π : ℝ) := by
  rw [condExpFixedPoints_def, ite_eq_left_iff.2 fun hne ↦ absurd h hne,
    Finset.sum_div, ← Finset.sum_subset (Finset.subset_univ (rgsWithBlocks n k))]
  · refine Finset.sum_congr rfl fun π hπ ↦ ?_
    rw [toReal_uniformRGSBlockPMF_of_mem h hπ, one_div, inv_mul_eq_div]
  · intro π _ hπ
    rw [uniformRGSBlockPMF_apply, ite_eq_right_iff.2 fun hmem ↦ absurd hmem hπ]
    simp

/-- When $\mathcal{R}_{n,k}$ is nonempty, `condExpFixedPoints n k` equals the conditional
expectation $E(\mathcal{F}_n \mid \pi_{(n)} \in \mathcal{R}_{n,k})$ under `uniformRGSPMF`. -/
theorem condExpFixedPoints_eq_cond_uniformRGSPMF {n k : ℕ} (h : (rgsWithBlocks n k).Nonempty) :
    condExpFixedPoints n k =
      (∑ π ∈ rgsWithBlocks n k, (uniformRGSPMF n π).toReal * (numFixedPoints π : ℝ)) /
        (∑ π ∈ rgsWithBlocks n k, (uniformRGSPMF n π).toReal) := by
  rw [condExpFixedPoints_def, ite_eq_left_iff.2 fun hne ↦ absurd h hne]
  simp_rw [toReal_uniformRGSPMF_apply, ← Finset.mul_sum, Finset.sum_const, card_rgsWithBlocks,
    nsmul_eq_mul]
  have hb : (n.bell : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (bell_pos n).ne'
  have hs : (n.stirlingSecond k : ℝ) ≠ 0 := by
    rw [← card_rgsWithBlocks]
    exact Nat.cast_ne_zero.2 h.card_pos.ne'
  field_simp [hb, hs]

/-- For `1 ≤ k`, the block slice $\mathcal{R}_{0,k}$ is empty, so `condExpFixedPoints 0 k = 0`. -/
theorem condExpFixedPoints_zero_of_pos {k : ℕ} (hk : 1 ≤ k) :
    condExpFixedPoints 0 k = 0 := by
  rw [condExpFixedPoints_def, rgsWithBlocks_eq_empty_of_lt hk]
  simp

/-- Literal secondary right-hand side of Equation (3): drops `k = 0`, omits
`q ^ numFixedPoints π` in favor of `numFixedPoints π`, and writes `n.bell` instead of
`n.stirlingSecond k`. -/
noncomputable def errata236LiteralRHS (x y : ℝ) : ℝ :=
  ∑' k : ℕ, if k = 0 then 0 else
    y ^ k * ∑' n : ℕ, (x ^ n / (n ! : ℝ)) * (n.bell : ℝ) * condExpFixedPoints n k

/-- Definitional unfolding of `errata236LiteralRHS`. -/
theorem errata236LiteralRHS_def (x y : ℝ) :
    errata236LiteralRHS x y =
      ∑' k : ℕ, if k = 0 then 0 else
        y ^ k * ∑' n : ℕ, (x ^ n / (n ! : ℝ)) * (n.bell : ℝ) * condExpFixedPoints n k := by
  rfl

/-- At `x = 0`, `errata236LiteralRHS 0 y` vanishes identically because `k = 0` is omitted and
$\mathcal{R}_{0,k} = \emptyset$ for all `k ≥ 1`. -/
@[simp]
theorem errata236LiteralRHS_zero_left (y : ℝ) : errata236LiteralRHS 0 y = 0 := by
  rw [errata236LiteralRHS_def]
  have houter :
      (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else
        y ^ k * ∑' n : ℕ, ((0 : ℝ) ^ n / (n ! : ℝ)) * (n.bell : ℝ) * condExpFixedPoints n k) =
      fun _ ↦ 0 := by
    ext k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hinner_fn :
          (fun n : ℕ ↦ ((0 : ℝ) ^ n / (n ! : ℝ)) * (n.bell : ℝ) * condExpFixedPoints n k) =
          fun _ ↦ 0 := by
        ext n
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · rw [condExpFixedPoints_zero_of_pos hk, mul_zero]
        · simp [zero_pow hn.ne']
      simp [hk.ne', hinner_fn]
  rw [houter, tsum_zero]

/-- Counterexample at `x = 0`: `egfFixedPoints 0 1 2 = 1 ≠ 0 = errata236LiteralRHS 0 1`. -/
theorem errata236_counterexample_zero : egfFixedPoints 0 1 2 ≠ errata236LiteralRHS 0 1 := by
  rw [egfFixedPoints_zero_left, errata236LiteralRHS_zero_left]
  exact one_ne_zero

/-- Strict `q`-dependence of `egfFixedPoints 1 1 q` (`q = 2` vs `q = 3`), whereas
`errata236LiteralRHS` has no `q`-dependence. -/
theorem errata236_q_dependence : egfFixedPoints 1 1 2 ≠ egfFixedPoints 1 1 3 := by
  refine ne_of_lt ?_
  rw [egfFixedPoints_eq_tsum_rgs, egfFixedPoints_eq_tsum_rgs]
  refine Summable.tsum_lt_tsum (i := 1) ?_ ?_
    (summable_egfFixedPoints 1 1 2) (summable_egfFixedPoints 1 1 3)
  · intro n
    refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun π _ ↦ ?_) (by positivity)
    simp only [one_pow, one_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) (numFixedPoints π)
  · simp only [one_pow, one_mul, Nat.factorial_one, Nat.cast_one, div_one, mul_one]
    refine Finset.sum_lt_sum (fun π _ ↦ pow_le_pow_left₀ (by norm_num) (by norm_num) _) ?_
    refine ⟨constZeroRGS 1, Finset.mem_univ _, ?_⟩
    have h1 : numFixedPoints (constZeroRGS 1) = 1 :=
      le_antisymm (numFixedPoints_le _) (one_le_numFixedPoints (le_refl 1) _)
    rw [h1]
    norm_num

/-- Non-constancy in `q`: no `q`-independent expression can agree with `egfFixedPoints 1 1 q`
for all `q : ℝ`. -/
theorem errata236_not_constant_in_q : ¬ ∃ c : ℝ, ∀ q : ℝ, egfFixedPoints 1 1 q = c := by
  rintro ⟨c, hc⟩
  exact errata236_q_dependence ((hc 2).trans (hc 3).symm)

/-- Separation between `Nat.bell 2` and `Nat.stirlingSecond 2 1` ($B_2 = 2 \neq 1 = S_{2,1}$). -/
theorem bell_two_ne_stirlingSecond_two_one : Nat.bell 2 ≠ Nat.stirlingSecond 2 1 := by
  have hb : Nat.bell 2 = 2 := by
    simp [Nat.bell_succ, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ]
  have hs : Nat.stirlingSecond 2 1 = 1 := by
    simp [Nat.stirlingSecond_succ_succ]
  rw [hb, hs]
  omega

/-- Sharp repair of the secondary display in Equation (3): retaining `k = 0`, using
$S_{n,k}$ instead of $B_n$, and keeping $q^{\mathcal{F}_n}$ inside the conditional expectation
recovers `egfFixedPoints x y q`. -/
theorem egfFixedPoints_repaired_eq (x y q : ℝ) :
    egfFixedPoints x y q =
      ∑' n : ℕ,
        (∑ k ∈ Finset.range (n + 1),
          ((n.stirlingSecond k : ℂ) * condExpPowFixedPoints n k (q : ℂ)).re * y ^ k) *
          (x ^ n / (n ! : ℝ)) := by
  rw [egfFixedPoints_def]
  refine tsum_congr fun n ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [stirling_mul_condExpPowFixedPoints]
  congr 1
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  norm_cast

/-- At `(n, k) = (0, 0)`, the `k = 0` factor in `egfFixedPoints_repaired_eq` equals `1`. -/
theorem egfFixedPoints_repaired_zero_zero (q : ℝ) :
    ((Nat.stirlingSecond 0 0 : ℂ) * condExpPowFixedPoints 0 0 (q : ℂ)).re = 1 := by
  rw [stirling_mul_condExpPowFixedPoints]
  have hrgs : rgsWithBlocks 0 0 = {constZeroRGS 0} := by
    ext π
    simp only [mem_rgsWithBlocks, RestrictedGrowthSeq.numBlocks_zero, Finset.mem_singleton,
      true_iff]
    exact DFunLike.ext _ _ fun i ↦ Fin.elim0 i
  simp [hrgs]

/-- At `n = 0`, the coefficient of $x^0 / 0!$ in `egfFixedPoints_repaired_eq` is `1`, arising
from the `k = 0` term. -/
theorem egfFixedPoints_repaired_term_zero (y q : ℝ) :
    (∑ k ∈ Finset.range (0 + 1),
      ((Nat.stirlingSecond 0 k : ℂ) * condExpPowFixedPoints 0 k (q : ℂ)).re * y ^ k) = 1 := by
  rw [Nat.zero_add, Finset.sum_range_one, pow_zero, mul_one, egfFixedPoints_repaired_zero_zero]

/-! ### Erratum 2: Nonemptiness of $\mathcal{R}_{0,0}$ and Missing $1 / n!$ in $R_m(x, y)$ -/

/-- At `n = 0` and `k = 0`, $\mathcal{R}_{0,0}$ is the singleton `{constZeroRGS 0}`, showing
$\mathcal{R}_{n,0} = \emptyset$ holds only for `1 ≤ n` (`rgsWithBlocks_zero_right_of_pos`). -/
theorem rgsWithBlocks_zero_zero_eq_singleton : rgsWithBlocks 0 0 = {constZeroRGS 0} := by
  ext π
  simp only [mem_rgsWithBlocks, RestrictedGrowthSeq.numBlocks_zero, Finset.mem_singleton,
    true_iff]
  exact DFunLike.ext _ _ fun i ↦ Fin.elim0 i

/-- $\mathcal{R}_{0,0}$ is nonempty. -/
theorem rgsWithBlocks_zero_zero_nonempty : (rgsWithBlocks 0 0).Nonempty := by
  rw [rgsWithBlocks_zero_zero_eq_singleton]
  exact Finset.singleton_nonempty _

/-- Cardinality $|\mathcal{R}_{0,0}| = 1$. -/
theorem card_rgsWithBlocks_zero_zero : #(rgsWithBlocks 0 0) = 1 := by
  rw [rgsWithBlocks_zero_zero_eq_singleton, Finset.card_singleton]

/-- Exact characterization of when $\mathcal{R}_{n,0}$ is empty: `rgsWithBlocks n 0 = ∅` iff
`1 ≤ n`. -/
theorem rgsWithBlocks_zero_right_eq_empty_iff {n : ℕ} : rgsWithBlocks n 0 = ∅ ↔ 1 ≤ n := by
  refine ⟨fun h ↦ ?_, rgsWithBlocks_zero_right_of_pos⟩
  by_contra hn
  have hn0 : n = 0 := by omega
  subst hn0
  exact rgsWithBlocks_zero_zero_nonempty.ne_empty h

/-- Literal `n`-th term of the printed definition of $R_m(x, y)$, omitting `1 / n!`. -/
noncomputable def errata251LiteralTerm (m : ℕ) (x y : ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1),
    ∑ _π ∈ (rgsWithBlocks n k).filter (fun π ↦ numFixedPoints π = m), y ^ k) * x ^ n

/-- Definitional unfolding of `errata251LiteralTerm`. -/
theorem errata251LiteralTerm_def (m : ℕ) (x y : ℝ) (n : ℕ) :
    errata251LiteralTerm m x y n =
      (∑ k ∈ Finset.range (n + 1),
        ∑ _π ∈ (rgsWithBlocks n k).filter (fun π ↦ numFixedPoints π = m), y ^ k) * x ^ n := by
  rfl

/-- For `1 ≤ n`, the constant-zero sequence `constZeroRGS n` has `1` fixed point. -/
theorem numFixedPoints_constZeroRGS {n : ℕ} (hn : 1 ≤ n) :
    numFixedPoints (constZeroRGS n) = 1 := by
  rw [numFixedPoints_def, fixedPoints_def]
  have hset :
      (Finset.univ.filter fun i : Fin n ↦ constZeroRGS n i = i.1) = {(⟨0, hn⟩ : Fin n)} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, constZeroRGS_apply, true_and,
      Finset.mem_singleton]
    exact ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by subst h; rfl⟩
  rw [hset, Finset.card_singleton]

/-- For `1 ≤ n`, the constant-zero sequence `constZeroRGS n` has `1` block. -/
theorem numBlocks_constZeroRGS {n : ℕ} (hn : 1 ≤ n) : (constZeroRGS n).numBlocks = 1 := by
  rw [RestrictedGrowthSeq.numBlocks_def]
  have himg : Finset.univ.image (constZeroRGS n) = {0} := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, constZeroRGS_apply, true_and,
      Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨⟨0, hn⟩, h.symm⟩⟩
  rw [himg, Finset.card_singleton]

/-- For `1 ≤ n`, `constZeroRGS n` belongs to $\mathcal{R}_{n,1}$. -/
theorem constZeroRGS_mem_rgsWithBlocks_one {n : ℕ} (hn : 1 ≤ n) :
    constZeroRGS n ∈ rgsWithBlocks n 1 :=
  mem_rgsWithBlocks.2 (numBlocks_constZeroRGS hn)

/-- Every term `n ≥ 1` of `errata251LiteralTerm 1 1 1` is at least `1`. -/
theorem one_le_errata251LiteralTerm_one {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ errata251LiteralTerm 1 1 1 n := by
  rw [errata251LiteralTerm_def]
  simp only [one_pow, mul_one, Finset.sum_const, nsmul_eq_mul]
  have hle : (#((rgsWithBlocks n 1).filter fun π ↦ numFixedPoints π = 1) : ℝ) ≤
      ∑ k ∈ Finset.range (n + 1),
        (#((rgsWithBlocks n k).filter fun π ↦ numFixedPoints π = 1) : ℝ) :=
    Finset.single_le_sum
      (f := fun k ↦ (#((rgsWithBlocks n k).filter fun π ↦ numFixedPoints π = 1) : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  have hmem : constZeroRGS n ∈ (rgsWithBlocks n 1).filter fun π ↦ numFixedPoints π = 1 :=
    Finset.mem_filter.2 ⟨constZeroRGS_mem_rgsWithBlocks_one hn, numFixedPoints_constZeroRGS hn⟩
  have hpos : (1 : ℝ) ≤ (#((rgsWithBlocks n 1).filter fun π ↦ numFixedPoints π = 1) : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨constZeroRGS n, hmem⟩
  exact hpos.trans hle

/-- Without `1 / n!`, the literal `R_1(1, 1)` series from `main.tex:251` is not summable. -/
theorem errata251_literal_not_summable : ¬ Summable (errata251LiteralTerm 1 1 1) := by
  intro hs
  have ht := Metric.tendsto_atTop.1 hs.tendsto_atTop_zero (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := ht
  have hbd := hN (max N 1) (le_max_left _ _)
  have h1 := one_le_errata251LiteralTerm_one (le_max_right N 1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)] at hbd
  linarith

/-- Repaired `n`-th term of the exponential generating function $R_m(x, y)$, including
`1 / n!`. -/
noncomputable def errata251RepairedTerm (m : ℕ) (x y : ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1),
    ∑ _π ∈ (rgsWithBlocks n k).filter (fun π ↦ numFixedPoints π = m), y ^ k) *
    (x ^ n / (n ! : ℝ))

/-- Definitional unfolding of `errata251RepairedTerm`. -/
theorem errata251RepairedTerm_def (m : ℕ) (x y : ℝ) (n : ℕ) :
    errata251RepairedTerm m x y n =
      (∑ k ∈ Finset.range (n + 1),
        ∑ _π ∈ (rgsWithBlocks n k).filter (fun π ↦ numFixedPoints π = m), y ^ k) *
        (x ^ n / (n ! : ℝ)) := by
  rfl

/-- Repaired summability: with `1 / n!`, the $R_m(x, y)$ series is unconditionally summable for
all `m : ℕ` and `x, y : ℝ`. -/
theorem summable_errata251RepairedTerm (m : ℕ) (x y : ℝ) :
    Summable (errata251RepairedTerm m x y) := by
  let M : ℝ := max 1 |y|
  refine Summable.of_norm_bounded (summable_egfFixedPoints |x| M 1) fun n ↦ ?_
  rw [errata251RepairedTerm_def, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
    abs_of_nonneg (a := (n ! : ℝ)) (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h1 : |∑ k ∈ Finset.range (n + 1),
      ∑ _π ∈ (rgsWithBlocks n k).filter (fun π ↦ numFixedPoints π = m), y ^ k| ≤
      ∑ k ∈ Finset.range (n + 1),
        ∑ _π ∈ (rgsWithBlocks n k).filter (fun π ↦ numFixedPoints π = m), M ^ k := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ ?_)
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg y) (le_max_right 1 |y|) k
  have h2 : (∑ k ∈ Finset.range (n + 1),
      ∑ _π ∈ (rgsWithBlocks n k).filter (fun π ↦ numFixedPoints π = m), M ^ k) ≤
      ∑ k ∈ Finset.range (n + 1), ∑ _π ∈ rgsWithBlocks n k, M ^ k :=
    Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
  have h3 : (∑ k ∈ Finset.range (n + 1), ∑ _π ∈ rgsWithBlocks n k, M ^ k) =
      ∑ π : RestrictedGrowthSeq n, M ^ π.numBlocks * (1 : ℝ) ^ numFixedPoints π := by
    symm
    have hpart := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (RestrictedGrowthSeq n)))
      (t := Finset.range (n + 1)) (g := RestrictedGrowthSeq.numBlocks)
      (fun π _ ↦ Finset.mem_range.2 (Nat.lt_succ_of_le π.numBlocks_le))
      (fun π ↦ M ^ π.numBlocks * (1 : ℝ) ^ numFixedPoints π)
    rw [← hpart]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← rgsWithBlocks_def]
    refine Finset.sum_congr rfl fun π hπ ↦ ?_
    rw [mem_rgsWithBlocks.1 hπ, one_pow, mul_one]
  exact (h1.trans h2).trans_eq h3

/-- At `m = 1, x = 1, y = 1`, the repaired series including `1 / n!` is summable. -/
theorem errata251_repaired_summable :
    Summable fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1),
        ∑ _π ∈ (rgsWithBlocks n k).filter (fun π ↦ numFixedPoints π = 1), (1 : ℝ) ^ k) *
        ((1 : ℝ) ^ n / (n ! : ℝ)) :=
  summable_errata251RepairedTerm 1 1 1

/-! ### Concrete Intended-Domain Sanity Checks (`n = 1, 2, 3`) -/

private lemma bell_two_eq : Nat.bell 2 = 2 := by
  simp [Nat.bell_succ, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ]

private lemma bell_three_eq : Nat.bell 3 = 5 := by
  simp [Nat.bell_succ, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ]

/-- Exact evaluation $E(\mathcal{F}_1) = 1$. -/
theorem expectedFixedPoints_one : expectedFixedPoints 1 = 1 := by
  rw [expectedFixedPoints_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul,
    toReal_fixedPointCountPMF_one (le_refl 1), Nat.sub_self, Nat.bell_zero, Nat.bell_one]
  norm_num

/-- Exact evaluation $E(\mathcal{F}_2) = 3 / 2$. -/
theorem expectedFixedPoints_two : expectedFixedPoints 2 = 3 / 2 := by
  rw [expectedFixedPoints_eq_thetaBell_sum (le_refl 2),
    show Finset.Ico 1 2 = {1} by ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega,
    Finset.sum_singleton, Nat.cast_one, one_pow, one_mul, show 2 - 1 - 1 = 0 by omega,
    thetaBell_one_right, Nat.bell_one, bell_two_eq]
  norm_num

/-- Exact evaluation $P(\mathcal{F}_3 = 1) = 2 / 5$. -/
theorem toReal_fixedPointCountPMF_three_one : (fixedPointCountPMF 3 1).toReal = 2 / 5 := by
  rw [toReal_fixedPointCountPMF_one (by omega : 1 ≤ 3), show 3 - 1 = 2 by omega, bell_two_eq,
    bell_three_eq]
  norm_num

/-- Exact evaluation $P(\mathcal{F}_3 = 2) = 2 / 5$ (middle regime $1 < j < n$ of Theorem 1.4). -/
theorem toReal_fixedPointCountPMF_three_two : (fixedPointCountPMF 3 2).toReal = 2 / 5 := by
  rw [toReal_fixedPointCountPMF_of_lt (by omega : 1 < 2) (by omega : 2 < 3),
    show 3 - 2 - 1 = 0 by omega, thetaBell_eq_sum_choose_bell, Finset.range_one,
    Finset.sum_singleton, bell_three_eq]
  norm_num

/-- Exact evaluation $P(\mathcal{F}_3 = 3) = 1 / 5$. -/
theorem toReal_fixedPointCountPMF_three_three : (fixedPointCountPMF 3 3).toReal = 1 / 5 := by
  rw [toReal_fixedPointCountPMF_self (by omega : 1 ≤ 3), bell_three_eq]
  norm_num

/-- Exact evaluation $E(\mathcal{F}_3) = 9 / 5$. -/
theorem expectedFixedPoints_three : expectedFixedPoints 3 = 9 / 5 := by
  have hico : Finset.Ico 1 3 = {1, 2} := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [expectedFixedPoints_eq_thetaBell_sum (by omega : 2 ≤ 3), hico,
    Finset.sum_pair (by omega), show 3 - 1 - 1 = 1 by omega, show 3 - 2 - 1 = 0 by omega,
    thetaBell_one_right, thetaBell_eq_sum_choose_bell, Finset.range_one, Finset.sum_singleton,
    bell_two_eq, bell_three_eq]
  norm_num

/-- Direct evaluation of Corollary 1.3's alternating triple sum at `n = 3` to `9 / 5`. -/
theorem alternating_sum_three_eq :
    (1 / ((3 : ℕ).bell : ℝ)) * ∑ i ∈ Finset.Icc (1 : ℕ) 3, ∑ j ∈ Finset.Icc 1 i,
      ∑ l ∈ Finset.Icc j i, (-1 : ℝ) ^ ((l : ℤ) - (i : ℤ)) * (l : ℝ) ^ (3 - j) /
        (((l - j).factorial : ℝ) * ((i - l).factorial : ℝ)) = 9 / 5 := by
  rw [bell_three_eq]
  simp only [Nat.reduceLeDiff, Finset.sum_Icc_succ_top, Finset.Icc_self, Finset.sum_singleton]
  norm_num [Nat.factorial]

/-- Joint concrete distribution and expectation witness at `n = 1, 2, 3`, exercising all branches
of Theorem 1.4 (including `1 < 2 < 3`) and Corollary 1.3 on non-trivial domain instances. -/
theorem concrete_rgs_distribution_witness :
    expectedFixedPoints 1 = 1 ∧
      expectedFixedPoints 2 = 3 / 2 ∧
      expectedFixedPoints 3 = 9 / 5 ∧
      (fixedPointCountPMF 3 1).toReal = 2 / 5 ∧
      (fixedPointCountPMF 3 2).toReal = 2 / 5 ∧
      (fixedPointCountPMF 3 3).toReal = 1 / 5 :=
  ⟨expectedFixedPoints_one, expectedFixedPoints_two, expectedFixedPoints_three,
    toReal_fixedPointCountPMF_three_one, toReal_fixedPointCountPMF_three_two,
    toReal_fixedPointCountPMF_three_three⟩

end Papers.arxiv_2012_06891
