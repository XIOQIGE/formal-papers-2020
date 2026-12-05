module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbert Fokkink, Symeon Papavassiliou,
   Christos Pelekis, "On the monotonicity of tail probabilities" (arXiv metadata title: "Some
   inequalities on Binomial and Poisson probabilities"), arXiv:2011.11795 (arXiv:2011.11795v2),
   https://arxiv.org/abs/2011.11795. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_11795.GeneralTailComparison
public import Mathlib.Probability.Distributions.Binomial

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Binomial.Tail

/-!
# Monotonicity of Binomial Tail Probabilities, Simmons' Inequality, and Left-Loadedness

This module formalizes the binomial results from Fokkink, Papavassiliou, and Pelekis
(`arXiv:2011.11795v2`) unconditionally under standard Lean axioms, including an affirmative
resolution of their binomial left-loadedness conjecture and a self-contained one-variable calculus
proof of the Jogdeo–Samuels binomial tail monotonicity theorem for all positive integer parameters
`1 ≤ m ≤ n`.

## Main declarations

* `Papers.«arxiv-2011.11795».hasLaw_sum_range_binomial`: partial sums of independent `Bin(n, p)`
  random variables have law `Bin(n * r, p)`.
* `Papers.«arxiv-2011.11795».isUnimodalWithMode_of_hasLaw_binomial`: unimodality of
  `Bin(n * k, m / n)` with mode `k * m` for `1 ≤ m ≤ n`.
* `Papers.«arxiv-2011.11795».isRightSkewedWithMode_of_hasLaw_binomial`: right-skewness of
  `Bin(n * k, m / n)` with mode `k * m` when `1 ≤ m`, `2 * m ≤ n`, and `1 ≤ k`.
* `Papers.«arxiv-2011.11795».measureReal_ge_add_one_lt_le_sub_one_of_hasLaw_binomial`:
  Simmons' strict tail inequality `P(X ≥ m + 1) < P(X ≤ m - 1)` for `X ~ Bin(n, m / n)` when
  `1 ≤ m` and `2 * m < n`.
* `Papers.«arxiv-2011.11795».isLeftLoadedL1_of_hasLaw_binomial` and
  `Papers.«arxiv-2011.11795».isLeftLoadedL2_of_hasLaw_binomial`: affirmative proof of both
  left-loadedness conditions `(L_1)` and `(L_2)` for `X ~ Bin(n, m / n)` when `1 ≤ m` and
  `2 * m < n`.
* `Papers.«arxiv-2011.11795».isLeftLoadedWithMean_of_hasLaw_binomial`: combined left-loadedness
  with integer mean `m` for `X ~ Bin(n, m / n)` across the full range `2 * m ≤ n`.
* `Papers.«arxiv-2011.11795».measureReal_sum_ge_le_of_two_mul_le_of_iIndepFun_binomial`: the
  `2 * m ≤ n` case of binomial tail monotonicity proved directly from the general tail comparison
  framework (`measureReal_add_ge_le_of_rightSkewed_of_leftLoaded`).
* `Papers.«arxiv-2011.11795».measureReal_sum_ge_le_of_iIndepFun_binomial`: the full
  Jogdeo–Samuels binomial tail monotonicity inequality for all `1 ≤ m ≤ n` and `1 ≤ k`.
* `Papers.«arxiv-2011.11795».binomial_tail_inv_antitone`: the Chaundy–Bullard inequality (`m = 1`).
* `Papers.«arxiv-2011.11795».witness_binomial_five_two_tail_and_skewness` and
  `Papers.«arxiv-2011.11795».witness_binomial_three_two_tail_monotone`: concrete infinite-product
  probability space witnesses instantiating both regimes (`n = 5, m = 2` and `n = 3, m = 2`).

## Source correspondence

* Equation (1) (Chaundy–Bullard): `binomial_tail_inv_antitone`.
* Theorem 4.1 (Eq. (8), Jogdeo–Samuels):
  `measureReal_sum_ge_le_of_iIndepFun_binomial`.
* Section 4 right-skewness remark (line 434): `isRightSkewedWithMode_of_hasLaw_binomial`.
* Section 4 framework application (`2 * m ≤ n`, lines 438–443):
  `measureReal_sum_ge_le_of_two_mul_le_of_iIndepFun_binomial`.
* Conjecture 4.2 and Simmons' inequality (lines 445–450):
  `isLeftLoadedL1_of_hasLaw_binomial`, `isLeftLoadedL2_of_hasLaw_binomial`,
  `measureReal_ge_add_one_lt_le_sub_one_of_hasLaw_binomial`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2011_11795

/-! ### 1. Binomial sums, unimodality, and right-skewness -/

/-- The partial sum `∑ i ∈ Finset.range r, X i` of independent `Bin(n, p)` random variables has
distribution `Bin(n * r, p)`. -/
theorem hasLaw_sum_range_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {p : unitInterval} {X : ℕ → Ω → ℕ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (binomial n p) P) (r : ℕ) :
    HasLaw (fun ω ↦ ∑ i ∈ Finset.range r, X i ω) (binomial (n * r) p) P := by
  have hprob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hae : ∀ i, AEMeasurable (X i) P := fun i ↦ (hX i).aemeasurable
  induction r with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, binomial_zero]
    exact hasLaw_dirac_of_ae_eq (ae_of_all P fun _ ↦ rfl)
  | succ r ih =>
    have hind : IndepFun (fun ω ↦ ∑ i ∈ Finset.range r, X i ω) (X r) P := by
      have hsum_fn : (fun ω ↦ ∑ i ∈ Finset.range r, X i ω) = ∑ i ∈ Finset.range r, X i := by
        ext ω; simp
      rw [hsum_fn]
      exact hindep.indepFun_finsetSum_of_notMem₀ hae Finset.notMem_range_self
    have hsum := hind.hasLaw_add ih (hX r)
    rw [TauCeti.Probability.binomial_conv_binomial] at hsum
    have hfn : (fun ω ↦ ∑ i ∈ Finset.range (r + 1), X i ω) =
        (fun ω ↦ ∑ i ∈ Finset.range r, X i ω) + X r := by
      ext ω; exact Finset.sum_range_succ (fun i ↦ X i ω) r
    have hmul : n * (r + 1) = n * r + n := Nat.mul_succ n r
    rwa [hfn, hmul]

private lemma nat_mono_of_step_le {f : ℕ → ℝ} {s : ℕ}
    (h : ∀ j, j + 1 ≤ s → f j ≤ f (j + 1)) : MonotoneOn f (Set.Iic s) := by
  intro i hi j hj hij
  clear hi
  rw [Set.mem_Iic] at hj
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact (ih (by omega)).trans (h _ hj)

private lemma nat_anti_of_step_le {f : ℕ → ℝ} {s : ℕ}
    (h : ∀ j, s ≤ j → f (j + 1) ≤ f j) : AntitoneOn f (Set.Ici s) := by
  intro i hi j hj hij
  clear hj
  rw [Set.mem_Ici] at hi
  induction hij with
  | refl => exact le_rfl
  | step hle ih => exact (h _ (hi.trans hle)).trans ih

private lemma binomial_real_singleton_eq_adj {N j m n : ℕ} (hmn : m ≤ n) (hn : 1 ≤ n)
    (hj : j + 1 ≤ N) {p : unitInterval} (hp : (p : ℝ) = (m : ℝ) / n) :
    (binomial N p).real {j} * ((N - j : ℕ) : ℝ) * (m : ℝ) =
      (binomial N p).real {j + 1} * ((j + 1 : ℕ) : ℝ) * ((n - m : ℕ) : ℝ) := by
  rw [binomial_real_singleton, binomial_real_singleton]
  have h1p : (1 : ℝ) - (p : ℝ) = ((n - m : ℕ) : ℝ) / n := by
    rw [hp, Nat.cast_sub hmn]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hpow_sub : (1 - (p : ℝ)) ^ (N - j) = (1 - (p : ℝ)) ^ (N - (j + 1)) * (1 - (p : ℝ)) := by
    have hsub : N - j = (N - (j + 1)) + 1 := by omega
    rw [hsub, pow_succ]
  have hchoose : (N.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
      (N.choose j : ℝ) * ((N - j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq N j
  rw [hpow_sub, pow_succ]
  calc
    (N.choose j : ℝ) * (p : ℝ) ^ j * ((1 - (p : ℝ)) ^ (N - (j + 1)) * (1 - (p : ℝ))) *
        ((N - j : ℕ) : ℝ) * (m : ℝ)
      = ((N.choose j : ℝ) * ((N - j : ℕ) : ℝ)) * (p : ℝ) ^ j *
          (1 - (p : ℝ)) ^ (N - (j + 1)) * ((1 - (p : ℝ)) * (m : ℝ)) := by ring
    _ = ((N.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) * (p : ℝ) ^ j *
          (1 - (p : ℝ)) ^ (N - (j + 1)) * ((p : ℝ) * ((n - m : ℕ) : ℝ)) := by
        rw [hchoose, h1p, hp]; ring
    _ = (N.choose (j + 1) : ℝ) * ((p : ℝ) ^ j * (p : ℝ)) * (1 - (p : ℝ)) ^ (N - (j + 1)) *
          ((j + 1 : ℕ) : ℝ) * ((n - m : ℕ) : ℝ) := by ring

private lemma binomial_real_singleton_pos {N j m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) (hj : j ≤ N)
    {p : unitInterval} (hp : (p : ℝ) = (m : ℝ) / n) :
    0 < (binomial N p).real {j} := by
  rw [binomial_real_singleton]
  have hn : 0 < n := by omega
  have hp_pos : 0 < (p : ℝ) := by rw [hp]; positivity
  have h1p_pos : 0 < 1 - (p : ℝ) := by
    rw [hp, sub_pos, div_lt_one (by exact_mod_cast hn)]
    exact_mod_cast hmn
  have hc_pos : (0 : ℝ) < N.choose j := by exact_mod_cast Nat.choose_pos hj
  positivity

private lemma isUnimodalWithMode_binomial_id {n m k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {p : unitInterval} (hp : (p : ℝ) = (m : ℝ) / n) :
    IsUnimodalWithMode (binomial (n * k) p) id (k * m) := by
  rw [isUnimodalWithMode_iff]
  have hset : ∀ j : ℕ, {ω : ℕ | id ω = j} = {j} := fun _ ↦ rfl
  simp only [hset]
  have hn : 1 ≤ n := by omega
  rcases eq_or_lt_of_le hmn with rfl | hmn_lt
  · have hp1 : (p : ℝ) = 1 := by
      rw [hp]; exact div_self (Nat.cast_ne_zero.mpr (by omega))
    have hmass : ∀ j : ℕ, (binomial (m * k) p).real {j} = if j = m * k then 1 else 0 := fun j ↦ by
      rw [binomial_real_singleton, hp1, sub_self, one_pow, mul_one]
      by_cases hj : j = m * k
      · subst hj; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · simp [zero_pow (by omega : m * k - j ≠ 0)]
        · rw [Nat.choose_eq_zero_of_lt hgt]; simp
    have hmul_comm : k * m = m * k := Nat.mul_comm k m
    refine ⟨nat_mono_of_step_le fun j hj ↦ ?_, nat_anti_of_step_le fun j hj ↦ ?_⟩
    · rw [hmass j, hmass (j + 1)]; split_ifs <;> linarith
    · rw [hmass (j + 1), hmass j]
      have hj1 : j + 1 ≠ m * k := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj1]
      split_ifs <;> linarith
  · refine ⟨nat_mono_of_step_le fun j hj ↦ ?_, nat_anti_of_step_le fun j hj ↦ ?_⟩
    · have hjN : j + 1 ≤ n * k := by nlinarith
      have hjN' : j ≤ n * k := by omega
      have heq := binomial_real_singleton_eq_adj hmn hn hjN hp
      have hpos_coeff : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) * ((n - m : ℕ) : ℝ) := by
        have hnm : 0 < n - m := by omega
        positivity
      have hle_real : ((j + 1 : ℕ) : ℝ) * ((n - m : ℕ) : ℝ) ≤
          ((n * k - j : ℕ) : ℝ) * (m : ℝ) := by
        have h1 : (j + 1) * n ≤ (k * m) * n := Nat.mul_le_mul_right n hj
        exact_mod_cast (by zify [hjN', hmn]; nlinarith : (j + 1) * (n - m) ≤ (n * k - j) * m)
      nlinarith [measureReal_nonneg (μ := binomial (n * k) p) (s := {j})]
    · by_cases hjN : j + 1 ≤ n * k
      · have hjN' : j ≤ n * k := by omega
        have heq := binomial_real_singleton_eq_adj hmn hn hjN hp
        have hpos_coeff : (0 : ℝ) < ((n * k - j : ℕ) : ℝ) * (m : ℝ) := by
          have hnj : 0 < n * k - j := by omega
          positivity
        have hle_real : ((n * k - j : ℕ) : ℝ) * (m : ℝ) ≤
            ((j + 1 : ℕ) : ℝ) * ((n - m : ℕ) : ℝ) := by
          have h1 : (k * m + 1) * n ≤ (j + 1) * n := Nat.mul_le_mul_right n (by omega)
          exact_mod_cast (by zify [hjN', hmn]; nlinarith : (n * k - j) * m ≤ (j + 1) * (n - m))
        nlinarith [measureReal_nonneg (μ := binomial (n * k) p) (s := {j + 1})]
      · rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt (by omega : n * k < j + 1)]
        simp [measureReal_nonneg]

/-- A binomial random variable `Bin(n * k, m / n)` with `1 ≤ m ≤ n` is unimodal with mode
`k * m`. -/
theorem isUnimodalWithMode_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℕ} {n m k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hS : HasLaw S (binomial (n * k) ⟨(m : ℝ) / n,
      div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n),
      div_le_one_of_le₀ (Nat.cast_le.mpr hmn) (Nat.cast_nonneg n)⟩) P) :
    IsUnimodalWithMode P S (k * m) :=
  (isUnimodalWithMode_id_iff_of_hasLaw hS).mp (isUnimodalWithMode_binomial_id hm hmn rfl)

private lemma isRightSkewedWithMode_binomial_id {n m k : ℕ} (hm : 1 ≤ m) (h2m : 2 * m ≤ n)
    (hk : 1 ≤ k) {p : unitInterval} (hp : (p : ℝ) = (m : ℝ) / n) :
    IsRightSkewedWithMode (binomial (n * k) p) id (k * m) := by
  have hmn : m ≤ n := by omega
  have hmn_lt : m < n := by omega
  have hn : 1 ≤ n := by omega
  have huni := isUnimodalWithMode_binomial_id (k := k) hm hmn hp
  rw [isRightSkewedWithMode_iff]
  refine ⟨huni, fun i hi ↦ ?_⟩
  rw [Finset.mem_Icc] at hi
  have hset : ∀ j : ℕ, {ω : ℕ | id ω = j} = {j} := fun _ ↦ rfl
  simp only [hset]
  let N := n * k
  let s := k * m
  let q := N - s
  have hs_pos : 1 ≤ s := Nat.mul_pos hk hm
  have hsq : s ≤ q := by
    have hNk : 2 * s ≤ N := by dsimp [N, s]; nlinarith
    omega
  have hmq_s : (s : ℝ) * ((n - m : ℕ) : ℝ) = (m : ℝ) * (q : ℝ) := by
    have hq_eq : q = k * (n - m) := by
      dsimp [q, N, s]; rw [Nat.mul_sub_left_distrib, Nat.mul_comm n k]
    rw [hq_eq]; dsimp [s]; push_cast; ring
  let β : ℕ → ℝ := fun j ↦ (binomial N p).real {s - j} / (binomial N p).real {s + j - 1}
  have hβ1 : β 1 ≤ 1 := by
    have hpos_s : 0 < (binomial N p).real {s} :=
      binomial_real_singleton_pos hm hmn_lt (by omega) hp
    have hle := huni.mono_le (i := s - 1) (j := s) (by omega) le_rfl
    dsimp [β]
    simpa [hset, Nat.add_sub_cancel] using (div_le_one hpos_s).mpr hle
  have hβ_anti : ∀ j, 1 ≤ j → j + 1 ≤ s → β (j + 1) ≤ β j := by
    intro j hj1 hjs
    have hpos_sj1 : 0 < (binomial N p).real {s + j - 1} :=
      binomial_real_singleton_pos hm hmn_lt (by omega) hp
    have hpos_sj : 0 < (binomial N p).real {s + j} :=
      binomial_real_singleton_pos hm hmn_lt (by omega) hp
    have heq_left := binomial_real_singleton_eq_adj hmn hn (j := s - (j + 1)) (N := N)
      (by omega) hp
    have heq_right := binomial_real_singleton_eq_adj hmn hn (j := s + j - 1) (N := N)
      (by omega) hp
    have hsub1 : s - (j + 1) + 1 = s - j := by omega
    have hsub2 : N - (s - (j + 1)) = q + j + 1 := by omega
    have hsub3 : s + j - 1 + 1 = s + j := by omega
    have hsub4 : N - (s + j - 1) = q - j + 1 := by omega
    rw [hsub1, hsub2] at heq_left
    rw [hsub3, hsub4] at heq_right
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : (binomial N p).real {s - (j + 1)} * ((q : ℝ) + (j : ℝ) + 1) * (s : ℝ) =
        (binomial N p).real {s - j} * ((s : ℝ) - (j : ℝ)) * (q : ℝ) := by
      have hc : ((q + j + 1 : ℕ) : ℝ) = (q : ℝ) + (j : ℝ) + 1 := by push_cast; ring
      have hc2 : ((s - j : ℕ) : ℝ) = (s : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
      rw [hc, hc2] at heq_left
      apply mul_right_cancel₀ hm_ne
      linear_combination (s : ℝ) * heq_left +
        (binomial N p).real {s - j} * ((s : ℝ) - (j : ℝ)) * hmq_s
    have h2 : (binomial N p).real {s + j - 1} * ((q : ℝ) - (j : ℝ) + 1) * (s : ℝ) =
        (binomial N p).real {s + j} * ((s : ℝ) + (j : ℝ)) * (q : ℝ) := by
      have hc : ((q - j + 1 : ℕ) : ℝ) = (q : ℝ) - (j : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
      have hc2 : ((s + j : ℕ) : ℝ) = (s : ℝ) + (j : ℝ) := by push_cast; ring
      rw [hc, hc2] at heq_right
      apply mul_right_cancel₀ hm_ne
      linear_combination (s : ℝ) * heq_right +
        (binomial N p).real {s + j} * ((s : ℝ) + (j : ℝ)) * hmq_s
    have hden_pos :
        0 < ((q : ℝ) + (j : ℝ) + 1) * (s : ℝ) * (((q : ℝ) - (j : ℝ) + 1) * (s : ℝ)) := by
      have hqj : (j : ℝ) ≤ q := Nat.cast_le.mpr (by omega)
      positivity
    have hnum_le : ((s : ℝ) ^ 2 - (j : ℝ) ^ 2) * (q : ℝ) ^ 2 ≤
        (s : ℝ) ^ 2 * (((q : ℝ) + 1) ^ 2 - (j : ℝ) ^ 2) := by
      have hsq_r : (s : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hsq
      have hdiff : (s : ℝ) ^ 2 * (((q : ℝ) + 1) ^ 2 - (j : ℝ) ^ 2) -
          ((s : ℝ) ^ 2 - (j : ℝ) ^ 2) * (q : ℝ) ^ 2 =
          (s : ℝ) ^ 2 * (2 * (q : ℝ) + 1) + (j : ℝ) ^ 2 * ((q : ℝ) ^ 2 - (s : ℝ) ^ 2) := by ring
      have hq_sq : 0 ≤ (q : ℝ) ^ 2 - (s : ℝ) ^ 2 := by nlinarith
      linarith [show 0 ≤ (s : ℝ) ^ 2 * (2 * (q : ℝ) + 1) +
        (j : ℝ) ^ 2 * ((q : ℝ) ^ 2 - (s : ℝ) ^ 2) by positivity]
    have hdiff_id : ((q : ℝ) + (j : ℝ) + 1) * (s : ℝ) * (((q : ℝ) - (j : ℝ) + 1) * (s : ℝ)) =
        (s : ℝ) ^ 2 * (((q : ℝ) + 1) ^ 2 - (j : ℝ) ^ 2) := by ring
    have hprod_le : (binomial N p).real {s - (j + 1)} * (binomial N p).real {s + j - 1} *
        (((q : ℝ) + (j : ℝ) + 1) * (s : ℝ) * (((q : ℝ) - (j : ℝ) + 1) * (s : ℝ))) ≤
        (binomial N p).real {s - j} * (binomial N p).real {s + j} *
          (((q : ℝ) + (j : ℝ) + 1) * (s : ℝ) * (((q : ℝ) - (j : ℝ) + 1) * (s : ℝ))) := by
      have h1_nonneg : 0 ≤ (binomial N p).real {s - j} * (binomial N p).real {s + j} :=
        mul_nonneg measureReal_nonneg measureReal_nonneg
      calc
        (binomial N p).real {s - (j + 1)} * (binomial N p).real {s + j - 1} *
            (((q : ℝ) + (j : ℝ) + 1) * (s : ℝ) * (((q : ℝ) - (j : ℝ) + 1) * (s : ℝ)))
          = ((binomial N p).real {s - (j + 1)} * ((q : ℝ) + (j : ℝ) + 1) * (s : ℝ)) *
              ((binomial N p).real {s + j - 1} * ((q : ℝ) - (j : ℝ) + 1) * (s : ℝ)) := by ring
        _ = (binomial N p).real {s - j} * (binomial N p).real {s + j} *
              (((s : ℝ) ^ 2 - (j : ℝ) ^ 2) * (q : ℝ) ^ 2) := by rw [h1, h2]; ring
        _ ≤ (binomial N p).real {s - j} * (binomial N p).real {s + j} *
              ((s : ℝ) ^ 2 * (((q : ℝ) + 1) ^ 2 - (j : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hnum_le h1_nonneg
        _ = _ := by rw [hdiff_id]
    have hmul_le := le_of_mul_le_mul_right hprod_le hden_pos
    dsimp [β]
    rw [div_le_div_iff₀ hpos_sj hpos_sj1]
    exact hmul_le
  have hβi_le : β i ≤ β 1 := by
    have hstep : ∀ t, 1 ≤ t →
        (if t + 1 ≤ s then β (t + 1) else 0) ≤ (if t ≤ s then β t else 0) := fun t ht ↦ by
      split_ifs with h1 h2
      · exact hβ_anti t ht h1
      · omega
      · exact div_nonneg measureReal_nonneg measureReal_nonneg
      · exact le_rfl
    have hmono := nat_anti_of_step_le (f := fun t ↦ if t ≤ s then β t else 0) (s := 1) hstep
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hi.1) hi.1
    have his : i ≤ s := hi.2
    simpa [his, hs_pos] using hmono
  have hpos_den : 0 < (binomial N p).real {s + i - 1} :=
    binomial_real_singleton_pos hm hmn_lt (by omega) hp
  exact (div_le_one hpos_den).mp (hβi_le.trans hβ1)

/-- For `1 ≤ m`, `2 * m ≤ n`, and `1 ≤ k`, a random variable with law `Bin(n * k, m / n)` is
right-skewed with mode `k * m`. -/
theorem isRightSkewedWithMode_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℕ} {n m k : ℕ} (hm : 1 ≤ m) (h2m : 2 * m ≤ n) (hk : 1 ≤ k)
    (hS : HasLaw S (binomial (n * k) ⟨(m : ℝ) / n,
      div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n),
      div_le_one_of_le₀ (by exact_mod_cast (by omega : m ≤ n)) (Nat.cast_nonneg n)⟩) P) :
    IsRightSkewedWithMode P S (k * m) :=
  (isRightSkewedWithMode_id_iff_of_hasLaw hS).mp
    (isRightSkewedWithMode_binomial_id hm h2m hk rfl)

/-! ### 2. Simmons' inequality and left-loadedness -/

private lemma integral_natCast_binomial {n m : ℕ} (hn : 1 ≤ n) {p : unitInterval}
    (hp : (p : ℝ) = (m : ℝ) / n) :
    ∫ x : ℕ, (x : ℝ) ∂binomial n p = (m : ℝ) := by
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) (binomial n p |>.map Nat.cast) (binomial n p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hint := integral_of_hasLaw_binomial hcast
  change ∫ x : ℕ, (x : ℝ) ∂binomial n p = (p : ℝ) * n at hint
  rw [hint, hp]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

private lemma binomial_simmons_and_l1_id {n m : ℕ} (hm : 1 ≤ m) (h2m : 2 * m < n)
    {p : unitInterval} (hp : (p : ℝ) = (m : ℝ) / n) :
    (binomial n p).real {k : ℕ | m + 1 ≤ id k} < (binomial n p).real {k : ℕ | id k ≤ m - 1} ∧
      IsLeftLoadedL1 (binomial n p) id m ∧ IsLeftLoadedL2 (binomial n p) id m := by
  have hmn : m < n := by omega
  have hn : 1 ≤ n := by omega
  have h_int : Integrable (fun k : ℕ ↦ (id k : ℝ)) (binomial n p) := integrable_binomial _
  have h_exp : ∫ k : ℕ, (id k : ℝ) ∂binomial n p = (m : ℝ) := integral_natCast_binomial hn hp
  have hpos_tail : 0 < (binomial n p).real {k : ℕ | 2 * m + 1 ≤ id k} := by
    have hsub : ({n} : Set ℕ) ⊆ {k : ℕ | 2 * m + 1 ≤ id k} := by
      intro k hk; simp only [Set.mem_singleton_iff] at hk; subst hk
      simp only [Set.mem_ofPred_eq, id_eq]; omega
    have hself : 0 < (binomial n p).real {n} := by rw [binomial_real_self, hp]; positivity
    exact lt_of_lt_of_le hself (measureReal_mono hsub)
  have hpmf_pos : ∀ i ∈ Finset.Icc 1 m, 0 < (binomial n p).real {k : ℕ | id k = m - i} := by
    intro i hi; rw [Finset.mem_Icc] at hi
    change 0 < (binomial n p).real {m - i}
    exact binomial_real_singleton_pos hm hmn (by omega) hp
  refine tailBalanceTerm_one_pos_and_isLeftLoadedL1_of_uShaped_ratio hm h_int h_exp hpos_tail
    hpmf_pos (fun _ ↦ ?_)
  let q := n - m
  have hmq_lt : m < q := by omega
  have hset : ∀ j : ℕ, {k : ℕ | id k = j} = {j} := fun _ ↦ rfl
  simp only [hset]
  refine ⟨?_, (m : ℝ) * (q : ℝ) / (n : ℝ), fun i hi1 him ↦ ?_⟩
  · have hpos_m1 : 0 < (binomial n p).real {m - 1} :=
      binomial_real_singleton_pos hm hmn (by omega) hp
    have h1 := binomial_real_singleton_eq_adj hmn.le hn (j := m - 1) (N := n) (by omega) hp
    have h2 := binomial_real_singleton_eq_adj hmn.le hn (j := m) (N := n) (by omega) hp
    have hsub1 : m - 1 + 1 = m := by omega
    have hsub2 : n - (m - 1) = q + 1 := by omega
    rw [hsub1, hsub2] at h1
    have hm_pos : (0 : ℝ) < m := by positivity
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have heq1 : (binomial n p).real {m - 1} * ((q : ℝ) + 1) =
        (binomial n p).real {m} * (q : ℝ) := by
      have hc : ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 := by push_cast; ring
      rw [hc] at h1; nlinarith [hm_pos]
    have heq2 : (binomial n p).real {m} * (m : ℝ) =
        (binomial n p).real {m + 1} * ((m : ℝ) + 1) := by
      have hc : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hc] at h2; nlinarith [hq_pos]
    have hlt_coeff : (m : ℝ) * ((q : ℝ) + 1) < ((m : ℝ) + 1) * (q : ℝ) := by
      have hmq_r : (m : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hmq_lt
      linarith
    have hprod_lt : (binomial n p).real {m + 1} * (((m : ℝ) + 1) * (q : ℝ)) <
        (binomial n p).real {m - 1} * (((m : ℝ) + 1) * (q : ℝ)) := by
      calc
        (binomial n p).real {m + 1} * (((m : ℝ) + 1) * (q : ℝ))
          = (binomial n p).real {m} * (m : ℝ) * (q : ℝ) := by nlinarith [heq2]
        _ = (binomial n p).real {m - 1} * ((q : ℝ) + 1) * (m : ℝ) := by nlinarith [heq1]
        _ < (binomial n p).real {m - 1} * (((m : ℝ) + 1) * (q : ℝ)) := by
            nlinarith [hpos_m1, hlt_coeff]
    exact lt_of_mul_lt_mul_right hprod_lt (by positivity)
  · have hpos_mi : 0 < (binomial n p).real {m - i} :=
      binomial_real_singleton_pos hm hmn (by omega) hp
    have hpos_mi1 : 0 < (binomial n p).real {m - (i + 1)} :=
      binomial_real_singleton_pos hm hmn (by omega) hp
    have hpos_mpi : 0 < (binomial n p).real {m + i} :=
      binomial_real_singleton_pos hm hmn (by omega) hp
    have h1 := binomial_real_singleton_eq_adj hmn.le hn (j := m - (i + 1)) (N := n) (by omega) hp
    have h2 := binomial_real_singleton_eq_adj hmn.le hn (j := m + i) (N := n) (by omega) hp
    have hsub1 : m - (i + 1) + 1 = m - i := by omega
    have hsub2 : n - (m - (i + 1)) = q + i + 1 := by omega
    have hsub3 : n - (m + i) = q - i := by omega
    rw [hsub1, hsub2] at h1
    rw [hsub3] at h2
    have hm_r : ((m - i : ℕ) : ℝ) = (m : ℝ) - (i : ℝ) := Nat.cast_sub (by omega)
    have hq_r : ((q - i : ℕ) : ℝ) = (q : ℝ) - (i : ℝ) := Nat.cast_sub (by omega)
    have hc1 : ((q + i + 1 : ℕ) : ℝ) = (q : ℝ) + (i : ℝ) + 1 := by push_cast; ring
    have hc2 : ((m + i + 1 : ℕ) : ℝ) = (m : ℝ) + (i : ℝ) + 1 := by push_cast; ring
    rw [hc1, hm_r] at h1
    rw [hc2, hq_r] at h2
    have hmi_pos : 0 < (m : ℝ) - (i : ℝ) := by
      have : (i : ℝ) < m := Nat.cast_lt.mpr (by omega)
      linarith
    have hqi_pos : 0 < (q : ℝ) - (i : ℝ) := by
      have : (i : ℝ) < q := Nat.cast_lt.mpr (by omega)
      linarith
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hden_pos : 0 < (q : ℝ) ^ 2 * ((m : ℝ) - (i : ℝ)) * ((m : ℝ) + (i : ℝ) + 1) := by
      positivity
    have hstep_div :
        (binomial n p).real {m + (i + 1)} / (binomial n p).real {m - (i + 1)} =
          (binomial n p).real {m + i} / (binomial n p).real {m - i} *
            (((m : ℝ) ^ 2 * ((q : ℝ) - (i : ℝ)) * ((q : ℝ) + (i : ℝ) + 1)) /
              ((q : ℝ) ^ 2 * ((m : ℝ) - (i : ℝ)) * ((m : ℝ) + (i : ℝ) + 1))) := by
      have heq_mi : (binomial n p).real {m - (i + 1)} * (((q : ℝ) + (i : ℝ) + 1) * (m : ℝ)) =
          (binomial n p).real {m - i} * (((m : ℝ) - (i : ℝ)) * (q : ℝ)) := by linear_combination h1
      have heq_mpi : (binomial n p).real {m + i} * (((q : ℝ) - (i : ℝ)) * (m : ℝ)) =
          (binomial n p).real {m + (i + 1)} * (((m : ℝ) + (i : ℝ) + 1) * (q : ℝ)) := by
        linear_combination h2
      rw [div_mul_div_comm, div_eq_div_iff hpos_mi1.ne' (mul_ne_zero hpos_mi.ne' hden_pos.ne')]
      calc
        (binomial n p).real {m + (i + 1)} *
            ((binomial n p).real {m - i} * ((q : ℝ) ^ 2 * ((m : ℝ) - (i : ℝ)) *
              ((m : ℝ) + (i : ℝ) + 1)))
          = ((binomial n p).real {m + (i + 1)} * (((m : ℝ) + (i : ℝ) + 1) * (q : ℝ))) *
              ((binomial n p).real {m - i} * (((m : ℝ) - (i : ℝ)) * (q : ℝ))) := by ring
        _ = ((binomial n p).real {m + i} * (((q : ℝ) - (i : ℝ)) * (m : ℝ))) *
              ((binomial n p).real {m - (i + 1)} * (((q : ℝ) + (i : ℝ) + 1) * (m : ℝ))) := by
            rw [← heq_mpi, ← heq_mi]
        _ = (binomial n p).real {m + i} *
              ((m : ℝ) ^ 2 * ((q : ℝ) - (i : ℝ)) * ((q : ℝ) + (i : ℝ) + 1)) *
              (binomial n p).real {m - (i + 1)} := by ring
    have hβ_pos : 0 < (binomial n p).real {m + i} / (binomial n p).real {m - i} :=
      div_pos hpos_mpi hpos_mi
    have hiff_ratio :
        (binomial n p).real {m + i} / (binomial n p).real {m - i} ≤
            (binomial n p).real {m + (i + 1)} / (binomial n p).real {m - (i + 1)} ↔
          (q : ℝ) ^ 2 * ((m : ℝ) - (i : ℝ)) * ((m : ℝ) + (i : ℝ) + 1) ≤
            (m : ℝ) ^ 2 * ((q : ℝ) - (i : ℝ)) * ((q : ℝ) + (i : ℝ) + 1) := by
      rw [hstep_div, le_mul_iff_one_le_right hβ_pos, one_le_div hden_pos]
    have hdiff_id :
        (m : ℝ) ^ 2 * ((q : ℝ) - (i : ℝ)) * ((q : ℝ) + (i : ℝ) + 1) -
            (q : ℝ) ^ 2 * ((m : ℝ) - (i : ℝ)) * ((m : ℝ) + (i : ℝ) + 1) =
          ((q : ℝ) - (m : ℝ)) * (((q : ℝ) + (m : ℝ)) * ((i : ℝ) ^ 2 + (i : ℝ)) -
            (m : ℝ) * (q : ℝ)) := by ring
    have hqm_pos : 0 < (q : ℝ) - (m : ℝ) := by
      have : (m : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hmq_lt
      linarith
    have hqn_eq : (q : ℝ) + (m : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : q + m = n)
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [hiff_ratio, ← sub_nonneg, hdiff_id, mul_nonneg_iff_of_pos_left hqm_pos, sub_nonneg,
      hqn_eq, div_le_iff₀ hn_pos, mul_comm ((i : ℝ) ^ 2 + (i : ℝ)) (n : ℝ),
      mul_comm (m : ℝ) (q : ℝ)]

/-- Simmons' strict tail inequality for binomial laws: for `1 ≤ m` and `2 * m < n`, if
`X ~ Bin(n, m / n)`, then `P(X ≥ m + 1) < P(X ≤ m - 1)`. -/
theorem measureReal_ge_add_one_lt_le_sub_one_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {n m : ℕ} (hm : 1 ≤ m) (h2m : 2 * m < n)
    (hX : HasLaw X (binomial n ⟨(m : ℝ) / n,
      div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n),
      div_le_one_of_le₀ (by exact_mod_cast (by omega : m ≤ n)) (Nat.cast_nonneg n)⟩) P) :
    P.real {ω | m + 1 ≤ X ω} < P.real {ω | X ω ≤ m - 1} := by
  have hm1 : MeasurableSet {k : ℕ | m + 1 ≤ k} := measurableSet_Ici
  have hm2 : MeasurableSet {k : ℕ | k ≤ m - 1} := measurableSet_Iic
  rw [hX.measureReal_eq hm1, hX.measureReal_eq hm2]
  exact (binomial_simmons_and_l1_id hm h2m rfl).1

/-- Sign-change left-loadedness `(L_1)` for `X ~ Bin(n, m / n)` when `1 ≤ m` and `2 * m < n`. -/
theorem isLeftLoadedL1_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {n m : ℕ} (hm : 1 ≤ m) (h2m : 2 * m < n)
    (hX : HasLaw X (binomial n ⟨(m : ℝ) / n,
      div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n),
      div_le_one_of_le₀ (by exact_mod_cast (by omega : m ≤ n)) (Nat.cast_nonneg n)⟩) P) :
    IsLeftLoadedL1 P X m :=
  (isLeftLoadedL1_id_iff_of_hasLaw hX).mp (binomial_simmons_and_l1_id hm h2m rfl).2.1

/-- Partial-sum left-loadedness `(L_2)` for `X ~ Bin(n, m / n)` when `1 ≤ m` and `2 * m < n`. -/
theorem isLeftLoadedL2_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {n m : ℕ} (hm : 1 ≤ m) (h2m : 2 * m < n)
    (hX : HasLaw X (binomial n ⟨(m : ℝ) / n,
      div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n),
      div_le_one_of_le₀ (by exact_mod_cast (by omega : m ≤ n)) (Nat.cast_nonneg n)⟩) P) :
    IsLeftLoadedL2 P X m :=
  (isLeftLoadedL2_id_iff_of_hasLaw hX).mp (binomial_simmons_and_l1_id hm h2m rfl).2.2

private lemma tailBalanceTerm_binomial_half {m i : ℕ} {p : unitInterval}
    (hp : (p : ℝ) = (m : ℝ) / (2 * m : ℕ)) (hm : 1 ≤ m) (hi : i ∈ Finset.Icc 1 m) :
    tailBalanceTerm (binomial (2 * m) p) id m i = 0 := by
  rw [Finset.mem_Icc] at hi
  have hp_half : (p : ℝ) = 1 / 2 := by
    rw [hp]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp
  have hsymm_pt : ∀ k ≤ 2 * m,
      (binomial (2 * m) p).real {k} = (binomial (2 * m) p).real {2 * m - k} := fun k hk ↦ by
    rw [binomial_real_singleton, binomial_real_singleton, hp_half, Nat.choose_symm hk]
    have hsub : 2 * m - (2 * m - k) = k := by omega
    rw [hsub]; ring
  have hae := ae_le_of_hasLaw_binomial (HasLaw.id (μ := binomial (2 * m) p))
  have hlow_eq : (binomial (2 * m) p).real {k : ℕ | id k ≤ m - i} =
      ∑ k ∈ Finset.Iic (m - i), (binomial (2 * m) p).real {k} := by
    have hset : {k : ℕ | id k ≤ m - i} = ↑(Finset.Iic (m - i)) := by ext k; simp
    rw [hset, sum_measureReal_singleton]
  have hhigh_eq : (binomial (2 * m) p).real {k : ℕ | m + i ≤ id k} =
      (binomial (2 * m) p).real (↑(Finset.Icc (m + i) (2 * m)) : Set ℕ) := by
    refine measureReal_congr ?_
    filter_upwards [hae] with k hk
    simp only [Finset.mem_coe, Finset.mem_Icc, id_eq]
    exact ⟨fun h ↦ ⟨h, hk⟩, fun h ↦ h.1⟩
  have hhigh_sum : (binomial (2 * m) p).real {k : ℕ | m + i ≤ id k} =
      ∑ k ∈ Finset.Icc (m + i) (2 * m), (binomial (2 * m) p).real {k} := by
    rw [hhigh_eq, sum_measureReal_singleton]
  have hbij : ∑ k ∈ Finset.Iic (m - i), (binomial (2 * m) p).real {k} =
      ∑ k ∈ Finset.Icc (m + i) (2 * m), (binomial (2 * m) p).real {k} := by
    refine Finset.sum_bij (fun k _ ↦ 2 * m - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Iic] at hk; simp only [Finset.mem_Icc]; omega
    · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Iic] at hk₁ hk₂; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk
      exact ⟨2 * m - k, Finset.mem_Iic.mpr (by omega), by omega⟩
    · intro k hk; simp only [Finset.mem_Iic] at hk; exact hsymm_pt k (by omega)
  rw [tailBalanceTerm_def, hlow_eq, hhigh_sum, hbij, sub_self]

/-- Left-loadedness with integer mean `m` for `X ~ Bin(n, m / n)` across the full range
`1 ≤ m` and `2 * m ≤ n`. -/
theorem isLeftLoadedWithMean_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {n m : ℕ} (hm : 1 ≤ m) (h2m : 2 * m ≤ n)
    (hX : HasLaw X (binomial n ⟨(m : ℝ) / n,
      div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n),
      div_le_one_of_le₀ (by exact_mod_cast (by omega : m ≤ n)) (Nat.cast_nonneg n)⟩) P) :
    IsLeftLoadedWithMean P X m := by
  let p : unitInterval := ⟨(m : ℝ) / n,
    div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n),
    div_le_one_of_le₀ (by exact_mod_cast (by omega : m ≤ n)) (Nat.cast_nonneg n)⟩
  change HasLaw X (binomial n p) P at hX
  refine (isLeftLoadedWithMean_id_iff_of_hasLaw hX).mp ?_
  have hn : 1 ≤ n := by omega
  have h_int : Integrable (fun k : ℕ ↦ (id k : ℝ)) (binomial n p) := integrable_binomial _
  have h_exp : ∫ k : ℕ, (id k : ℝ) ∂binomial n p = (m : ℝ) := integral_natCast_binomial hn rfl
  rcases eq_or_lt_of_le h2m with h_eq | h_lt
  · subst h_eq
    refine IsLeftLoadedWithMean.of_l2 h_int h_exp ?_
    rw [isLeftLoadedL2_iff]
    intro k hk
    have hsum : ∑ i ∈ Finset.Icc 1 k, tailBalanceTerm (binomial (2 * m) p) id m i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi hk
      exact tailBalanceTerm_binomial_half rfl hm (Finset.mem_Icc.mpr ⟨hi.1, hi.2.trans hk.2⟩)
    rw [hsum]
  · exact IsLeftLoadedWithMean.of_l1 h_int h_exp (binomial_simmons_and_l1_id hm h_lt rfl).2.1

/-- Binomial tail monotonicity in the regime `2 * m ≤ n`, derived directly from the general
right-skewed / left-loaded tail comparison framework. -/
theorem measureReal_sum_ge_le_of_two_mul_le_of_iIndepFun_binomial
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m : ℕ} (hm : 1 ≤ m) (h2m : 2 * m ≤ n)
    {X : ℕ → Ω → ℕ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (binomial n ⟨(m : ℝ) / n,
      div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n),
      div_le_one_of_le₀ (by exact_mod_cast (by omega : m ≤ n)) (Nat.cast_nonneg n)⟩) P)
    {k : ℕ} (hk : 1 ≤ k) :
    P.real {ω | (k + 1) * m ≤ ∑ i ∈ Finset.range (k + 1), X i ω} ≤
      P.real {ω | k * m ≤ ∑ i ∈ Finset.range k, X i ω} := by
  have hprob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let S : Ω → ℕ := fun ω ↦ ∑ i ∈ Finset.range k, X i ω
  have hS_law := hasLaw_sum_range_binomial hindep hX k
  have hS_skew : IsRightSkewedWithMode P S (k * m) :=
    isRightSkewedWithMode_of_hasLaw_binomial hm h2m hk hS_law
  have hX_load : IsLeftLoadedWithMean P (X k) m :=
    isLeftLoadedWithMean_of_hasLaw_binomial hm h2m (hX k)
  have hind : IndepFun S (X k) P := by
    have hsum_fn : S = ∑ i ∈ Finset.range k, X i := by ext ω; simp [S]
    rw [hsum_fn]
    exact hindep.indepFun_finsetSum_of_notMem₀
      (fun i ↦ (hX i).aemeasurable) Finset.notMem_range_self
  have hcmp := measureReal_add_ge_le_of_rightSkewed_of_leftLoaded
    hm (Nat.le_mul_of_pos_left m hk) hS_law.aemeasurable hind hS_skew hX_load
  have hsum_eq : ∀ ω, S ω + X k ω = ∑ i ∈ Finset.range (k + 1), X i ω := fun ω ↦
    (Finset.sum_range_succ (fun i ↦ X i ω) k).symm
  have hmul_eq : k * m + m = (k + 1) * m := by ring
  simpa only [S, hsum_eq, hmul_eq] using hcmp

/-! ### 3. General Jogdeo–Samuels binomial tail monotonicity (`1 ≤ m ≤ n`) -/

private noncomputable def xLeft (p d : ℝ) : ℝ :=
  (Real.exp (p * d) - 1) / (Real.exp d - 1)

private noncomputable def xRight (p d : ℝ) : ℝ :=
  Real.exp ((1 - p) * d) * xLeft p d

private lemma xRight_eq_one_sub_xLeft (p d : ℝ) (hd : 0 < d) :
    xRight p d = 1 - xLeft (1 - p) d := by
  have hden : Real.exp d - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hd)).ne'
  have hexp : Real.exp ((1 - p) * d) * Real.exp (p * d) = Real.exp d := by
    rw [← Real.exp_add]; congr 1; ring
  dsimp [xRight, xLeft]
  field_simp [hden]
  linarith [hexp]

private lemma one_sub_xRight (p d : ℝ) (hd : 0 < d) :
    1 - xRight p d = xLeft (1 - p) d := by
  rw [xRight_eq_one_sub_xLeft p d hd, sub_sub_cancel]

private lemma one_sub_xLeft (p d : ℝ) (hd : 0 < d) :
    1 - xLeft p d = Real.exp (p * d) * (1 - xRight p d) := by
  rw [one_sub_xRight p d hd]
  have h := xRight_eq_one_sub_xLeft (1 - p) d hd
  rw [sub_sub_cancel] at h
  dsimp [xRight] at h
  rw [← h]; ring_nf

private lemma xLeft_pos {p d : ℝ} (hp0 : 0 < p) (hd : 0 < d) : 0 < xLeft p d :=
  div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hp0 hd)))
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr hd))

private lemma xLeft_lt {p d : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hd : 0 < d) : xLeft p d < p := by
  have hden : 0 < Real.exp d - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hd)
  have hconv := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ d) hd.ne
    (sub_pos.mpr hp1) hp0 (sub_add_cancel 1 p)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  rw [xLeft, div_lt_iff₀ hden]
  linarith

private lemma xRight_gt {p d : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hd : 0 < d) : p < xRight p d := by
  have h := xLeft_lt (sub_pos.mpr hp1) (sub_lt_self 1 hp0) hd
  rw [← one_sub_xRight p d hd] at h; linarith

private lemma xRight_lt_one {p d : ℝ} (hp1 : p < 1) (hd : 0 < d) : xRight p d < 1 := by
  have h := xLeft_pos (sub_pos.mpr hp1) hd
  rw [← one_sub_xRight p d hd] at h; linarith

private lemma hasDerivAt_xLeft (p : ℝ) {d : ℝ} (hd : 0 < d) :
    HasDerivAt (xLeft p) (-Real.exp (p * d) * (xRight p d - p) / (Real.exp d - 1)) d := by
  have hden : Real.exp d - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hd)).ne'
  have hnum_d : HasDerivAt (fun t ↦ Real.exp (p * t) - 1) (p * Real.exp (p * d)) d := by
    have h1 := ((hasDerivAt_id d).const_mul p).exp.sub_const 1
    simpa [mul_comm] using h1
  have hden_d : HasDerivAt (fun t ↦ Real.exp t - 1) (Real.exp d) d :=
    (Real.hasDerivAt_exp d).sub_const 1
  refine (hnum_d.div hden_d hden).congr_deriv ?_
  have hexp_sub : Real.exp ((1 - p) * d) = Real.exp d / Real.exp (p * d) := by
    rw [← Real.exp_sub]; congr 1; ring
  dsimp [xRight, xLeft]
  rw [hexp_sub]
  field_simp [hden, (Real.exp_pos (p * d)).ne']
  ring

private lemma hasDerivAt_xRight (p : ℝ) {d : ℝ} (hd : 0 < d) :
    HasDerivAt (xRight p) (Real.exp ((1 - p) * d) * (p - xLeft p d) / (Real.exp d - 1)) d := by
  have h1 := (hasDerivAt_xLeft (1 - p) hd).const_sub 1
  have heq : xRight p =ᶠ[𝓝 d] (fun t ↦ 1 - xLeft (1 - p) t) := by
    filter_upwards [Ioi_mem_nhds hd] with t ht
    exact xRight_eq_one_sub_xLeft p t ht
  refine (h1.congr_of_eventuallyEq heq).congr_deriv ?_
  have hx := xRight_eq_one_sub_xLeft (1 - p) d hd
  rw [sub_sub_cancel] at hx
  rw [hx]; ring

private lemma tendsto_xLeft_nhdsGT (p : ℝ) : Tendsto (xLeft p) (𝓝[>] 0) (𝓝 p) := by
  have h1 : HasDerivAt (fun t ↦ Real.exp (p * t)) p 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul p).exp
  have h2 : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
  rw [hasDerivAt_iff_tendsto_slope] at h1 h2
  have hdiv := h1.div h2 one_ne_zero
  have hcongr : (slope (fun s ↦ Real.exp (p * s)) 0 / slope Real.exp 0) =ᶠ[𝓝[>] 0] xLeft p := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [Pi.div_apply, slope_def_field, sub_zero, mul_zero, Real.exp_zero, xLeft]
    field_simp [ht.ne']
  simpa only [div_one] using (hdiv.mono_left (nhdsGT_le_nhdsNE 0)).congr' hcongr

private lemma tendsto_xRight_nhdsGT (p : ℝ) : Tendsto (xRight p) (𝓝[>] 0) (𝓝 p) := by
  have hcongr : (fun t ↦ 1 - xLeft (1 - p) t) =ᶠ[𝓝[>] 0] xRight p := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (xRight_eq_one_sub_xLeft p t ht).symm
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_xLeft_nhdsGT (1 - p))
  rw [sub_sub_cancel] at ht
  exact ht.congr' hcongr

private lemma tendsto_xLeft_atTop {p : ℝ} (hp1 : p < 1) : Tendsto (xLeft p) atTop (𝓝 0) := by
  have h1 : Tendsto (fun d : ℝ ↦ Real.exp ((p - 1) * d)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hp1))
  have h2 : Tendsto (fun d : ℝ ↦ Real.exp (-d)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hlim : Tendsto (fun d : ℝ ↦ (Real.exp ((p - 1) * d) - Real.exp (-d)) /
      (1 - Real.exp (-d))) atTop (𝓝 ((0 - 0) / (1 - 0))) :=
    (h1.sub h2).div ((tendsto_const_nhds (x := (1 : ℝ))).sub h2) (by norm_num)
  norm_num at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
  have hden : Real.exp d - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hd)).ne'
  have hexp1 : Real.exp (p * d) = Real.exp ((p - 1) * d) * Real.exp d := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-d) = (Real.exp d)⁻¹ := Real.exp_neg d
  have h1d : 1 - Real.exp (-d) ≠ 0 := by
    have : Real.exp (-d) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd)
    linarith
  dsimp [xLeft]
  rw [hexp1, hexp2]
  field_simp [hden, h1d, (Real.exp_pos d).ne']

private lemma tendsto_xRight_atTop {p : ℝ} (hp0 : 0 < p) : Tendsto (xRight p) atTop (𝓝 1) := by
  have hcongr : (fun d ↦ 1 - xLeft (1 - p) d) =ᶠ[atTop] xRight p := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
    exact (xRight_eq_one_sub_xLeft p d hd).symm
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_xLeft_atTop (sub_lt_self 1 hp0))
  rw [sub_zero] at ht
  exact ht.congr' hcongr

private lemma g_xRight_eq_g_xLeft {m q : ℕ} {d : ℝ} (hd : 0 < d) :
    let p : ℝ := (m : ℝ) / ((m + q : ℕ) : ℝ)
    xRight p d ^ m * (1 - xRight p d) ^ q = xLeft p d ^ m * (1 - xLeft p d) ^ q := by
  intro p
  have h1 : 1 - xRight p d = Real.exp (-(p * d)) * (1 - xLeft p d) := by
    rw [one_sub_xLeft p d hd, Real.exp_neg, ← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne',
      one_mul]
  have hpow1 : xRight p d ^ m = Real.exp (m * ((1 - p) * d)) * xLeft p d ^ m := by
    dsimp [xRight]; rw [mul_pow, ← Real.exp_nat_mul]
  have hpow2 : (1 - xRight p d) ^ q = Real.exp (q * (-(p * d))) * (1 - xLeft p d) ^ q := by
    rw [h1, mul_pow, ← Real.exp_nat_mul]
  rw [hpow1, hpow2]
  have hzero : (m : ℝ) * ((1 - p) * d) + (q : ℝ) * (-(p * d)) = 0 := by
    dsimp [p]
    by_cases hmq : ((m + q : ℕ) : ℝ) = 0
    · have hmq0 : m + q = 0 := Nat.cast_eq_zero.mp hmq
      have hm0 : m = 0 := by omega
      have hq0 : q = 0 := by omega
      simp [hm0, hq0]
    · push_cast at hmq ⊢; field_simp [hmq]; ring
  calc
    Real.exp ((m : ℝ) * ((1 - p) * d)) * xLeft p d ^ m *
        (Real.exp ((q : ℝ) * (-(p * d))) * (1 - xLeft p d) ^ q)
      = Real.exp ((m : ℝ) * ((1 - p) * d) + (q : ℝ) * (-(p * d))) *
          (xLeft p d ^ m * (1 - xLeft p d) ^ q) := by rw [Real.exp_add]; ring
    _ = xLeft p d ^ m * (1 - xLeft p d) ^ q := by rw [hzero, Real.exp_zero, one_mul]

private noncomputable def logOddDiff (p π z : ℝ) : ℝ :=
  p * Real.log (π / z) - Real.log ((1 + π) / (1 + z))

private noncomputable def quadCmp (p π z : ℝ) : ℝ :=
  logOddDiff p π z - (1 / (2 * π + 2)) * ((z - π) ^ 2 / (z * (1 + z)))

private lemma hasDerivAt_logOddDiff {p π z : ℝ} (hπ : 0 < π) (hp_eq : p = π / (1 + π))
    (hz : 0 < z) :
    HasDerivAt (logOddDiff p π) ((1 / (1 + π)) * ((z - π) / (z * (1 + z)))) z := by
  have hz1 : 0 < 1 + z := by linarith
  have hπ1 : 0 < 1 + π := by linarith
  have hlog1 : HasDerivAt (fun t ↦ p * Real.log (π / t)) (-p / z) z := by
    have h := ((Real.hasDerivAt_log hz.ne').neg.const_add (Real.log π)).const_mul p
    have heq : (fun t ↦ p * Real.log (π / t)) =ᶠ[𝓝 z]
        (fun t ↦ p * (Real.log π + -Real.log t)) := by
      filter_upwards [Ioi_mem_nhds hz] with t (ht : 0 < t)
      rw [Real.log_div hπ.ne' ht.ne']; ring
    refine (h.congr_of_eventuallyEq heq).congr_deriv ?_; ring
  have hlog2 : HasDerivAt (fun t ↦ Real.log ((1 + π) / (1 + t))) (-1 / (1 + z)) z := by
    have ht1 : HasDerivAt (fun t ↦ 1 + t) 1 z := (hasDerivAt_id z).const_add 1
    have h := (Real.hasDerivAt_log hz1.ne').comp z ht1 |>.neg.const_add (Real.log (1 + π))
    have heq : (fun t ↦ Real.log ((1 + π) / (1 + t))) =ᶠ[𝓝 z]
        (fun t ↦ Real.log (1 + π) + -Real.log (1 + t)) := by
      filter_upwards [Ioi_mem_nhds hz] with t (ht : 0 < t)
      rw [Real.log_div hπ1.ne' (by linarith : (1 + t : ℝ) ≠ 0)]; ring
    refine (h.congr_of_eventuallyEq heq).congr_deriv ?_; ring
  refine (hlog1.sub hlog2).congr_deriv ?_
  rw [hp_eq]; field_simp [hπ1.ne', hz.ne', hz1.ne']; ring

private lemma hasDerivAt_quadCmp {p π z : ℝ} (hπ : 0 < π) (hp_eq : p = π / (1 + π))
    (hz : 0 < z) :
    HasDerivAt (quadCmp p π)
      ((z - π) ^ 2 * (2 * z + 1) / (2 * (1 + π) * z ^ 2 * (1 + z) ^ 2)) z := by
  have hz1 : 0 < 1 + z := by linarith
  have hπ1 : 0 < 1 + π := by linarith
  have hL := hasDerivAt_logOddDiff hπ hp_eq hz
  have hR : HasDerivAt (fun t ↦ (t - π) ^ 2 / (t * (1 + t)))
      ((z - π) * ((1 + 2 * π) * z + π) / (z ^ 2 * (1 + z) ^ 2)) z := by
    have hnum : HasDerivAt (fun t ↦ (t - π) ^ 2) (2 * (z - π)) z := by
      have h := ((hasDerivAt_id z).sub_const π).fun_pow 2
      refine h.congr_deriv ?_; simp only [id_eq]; ring
    have hden : HasDerivAt (fun t ↦ t * (1 + t)) (1 + 2 * z) z := by
      have h := (hasDerivAt_id z).fun_mul ((hasDerivAt_id z).const_add 1)
      refine h.congr_deriv ?_; simp only [id_eq]; ring
    refine (hnum.div hden (mul_pos hz hz1).ne').congr_deriv ?_
    field_simp [hz.ne', hz1.ne']; ring
  refine (hL.sub (hR.const_mul (1 / (2 * π + 2)))).congr_deriv ?_
  field_simp [hπ1.ne', hz.ne', hz1.ne']; ring

private lemma quadCmp_strictMonoOn_Ioc {p π : ℝ} (hπ : 0 < π) (hp_eq : p = π / (1 + π)) :
    StrictMonoOn (quadCmp p π) (Ioc 0 π) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioc 0 π)
    (f' := fun z ↦ (z - π) ^ 2 * (2 * z + 1) / (2 * (1 + π) * z ^ 2 * (1 + z) ^ 2))
    (fun z hz ↦ (hasDerivAt_quadCmp hπ hp_eq hz.1).continuousAt.continuousWithinAt)
    (fun z hz ↦ by
      rw [interior_Ioc] at hz; exact (hasDerivAt_quadCmp hπ hp_eq hz.1).hasDerivWithinAt)
    (fun z hz ↦ ?_)
  rw [interior_Ioc] at hz
  have hz_pos : 0 < z := hz.1
  have hne : z - π ≠ 0 := sub_ne_zero.mpr hz.2.ne
  have hπ1 : 0 < 1 + π := by linarith
  positivity

private lemma quadCmp_strictMonoOn_Ici {p π : ℝ} (hπ : 0 < π) (hp_eq : p = π / (1 + π)) :
    StrictMonoOn (quadCmp p π) (Ici π) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici π)
    (f' := fun z ↦ (z - π) ^ 2 * (2 * z + 1) / (2 * (1 + π) * z ^ 2 * (1 + z) ^ 2))
    (fun z hz ↦
      (hasDerivAt_quadCmp hπ hp_eq (lt_of_lt_of_le hπ hz)).continuousAt.continuousWithinAt)
    (fun z hz ↦ by
      rw [interior_Ici] at hz; exact (hasDerivAt_quadCmp hπ hp_eq (hπ.trans hz)).hasDerivWithinAt)
    (fun z hz ↦ ?_)
  rw [interior_Ici] at hz
  have hz_pos : 0 < z := hπ.trans hz
  have hne : z - π ≠ 0 := sub_ne_zero.mpr hz.ne'
  have hπ1 : 0 < 1 + π := by linarith
  positivity

private lemma logOddDiff_xLeft_eq_xRight {m q : ℕ} (hq : 1 ≤ q) {d : ℝ} (hd : 0 < d) :
    let p : ℝ := (m : ℝ) / ((m + q : ℕ) : ℝ)
    let π : ℝ := p / (1 - p)
    let z₁ := xLeft p d / (1 - xLeft p d)
    let z₂ := xRight p d / (1 - xRight p d)
    0 < m → logOddDiff p π z₁ = logOddDiff p π z₂ := by
  intro p π z₁ z₂ hm
  have hmq_pos : (0 : ℝ) < ((m + q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + q)
  have hp0 : 0 < p := by dsimp [p]; positivity
  have hp1 : p < 1 := by dsimp [p]; rw [div_lt_one hmq_pos]; exact_mod_cast (by omega : m < m + q)
  have h1p0 : 0 < 1 - p := sub_pos.mpr hp1
  have hπ : 0 < π := div_pos hp0 h1p0
  have hπ1_pos : 0 < 1 + π := by linarith
  have h1x1_pos : 0 < 1 - xLeft p d := by linarith [xLeft_lt hp0 hp1 hd]
  have h1x2_pos : 0 < 1 - xRight p d := by linarith [xRight_lt_one hp1 hd]
  have hz1_pos : 0 < z₁ := div_pos (xLeft_pos hp0 hd) h1x1_pos
  have hz2_pos : 0 < z₂ := div_pos (hp0.trans (xRight_gt hp0 hp1 hd)) h1x2_pos
  have hx1_odds : xLeft p d = z₁ / (1 + z₁) ∧ 1 - xLeft p d = 1 / (1 + z₁) := by
    dsimp [z₁]; constructor <;> field_simp [h1x1_pos.ne'] <;> ring
  have hx2_odds : xRight p d = z₂ / (1 + z₂) ∧ 1 - xRight p d = 1 / (1 + z₂) := by
    dsimp [z₂]; constructor <;> field_simp [h1x2_pos.ne'] <;> ring
  have hg_eq : z₁ ^ m / (1 + z₁) ^ (m + q) = z₂ ^ m / (1 + z₂) ^ (m + q) := by
    have hg := g_xRight_eq_g_xLeft (m := m) (q := q) hd
    change xRight p d ^ m * (1 - xRight p d) ^ q = xLeft p d ^ m * (1 - xLeft p d) ^ q at hg
    rw [hx1_odds.2, hx1_odds.1, hx2_odds.2, hx2_odds.1] at hg
    have hpow_rewrite : ∀ a b : ℝ, b ≠ 0 → (a / b) ^ m * (1 / b) ^ q = a ^ m / b ^ (m + q) :=
      fun a b hb ↦ by rw [div_pow, div_pow, one_pow, pow_add]; field_simp [hb]
    rw [hpow_rewrite z₁ (1 + z₁) (by linarith), hpow_rewrite z₂ (1 + z₂) (by linarith)] at hg
    exact hg.symm
  have hlog_eq := congrArg Real.log hg_eq
  have h1z1_pos : 0 < 1 + z₁ := by linarith
  have h1z2_pos : 0 < 1 + z₂ := by linarith
  rw [Real.log_div (pow_pos hz1_pos m).ne' (pow_pos h1z1_pos _).ne',
    Real.log_div (pow_pos hz2_pos m).ne' (pow_pos h1z2_pos _).ne',
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog_eq
  have hscaled : p * Real.log z₁ - Real.log (1 + z₁) = p * Real.log z₂ - Real.log (1 + z₂) := by
    dsimp [p]; push_cast at hlog_eq ⊢
    calc
      (m : ℝ) / ((m : ℝ) + q) * Real.log z₁ - Real.log (1 + z₁)
        = ((m : ℝ) * Real.log z₁ - ((m : ℝ) + q) * Real.log (1 + z₁)) / ((m : ℝ) + q) := by
          field_simp [hmq_pos.ne']
      _ = ((m : ℝ) * Real.log z₂ - ((m : ℝ) + q) * Real.log (1 + z₂)) / ((m : ℝ) + q) := by
          rw [hlog_eq]
      _ = (m : ℝ) / ((m : ℝ) + q) * Real.log z₂ - Real.log (1 + z₂) := by
          field_simp [hmq_pos.ne']
  dsimp [logOddDiff]
  rw [Real.log_div hπ.ne' hz1_pos.ne', Real.log_div hπ1_pos.ne' h1z1_pos.ne',
    Real.log_div hπ.ne' hz2_pos.ne', Real.log_div hπ1_pos.ne' h1z2_pos.ne']
  linarith

private lemma oddsRatio_strictAntiOn {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    let p : ℝ := (m : ℝ) / ((m + q : ℕ) : ℝ)
    let x₁' : ℝ → ℝ := fun d ↦ -Real.exp (p * d) * (xRight p d - p) / (Real.exp d - 1)
    let x₂' : ℝ → ℝ := fun d ↦ Real.exp ((1 - p) * d) * (p - xLeft p d) / (Real.exp d - 1)
    StrictAntiOn (fun d ↦ (x₂' d / xRight p d) / ((-x₁' d) / xLeft p d)) (Ioi 0) := by
  intro p x₁' x₂'
  have hmq_pos : (0 : ℝ) < ((m + q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + q)
  have hp0 : 0 < p := by dsimp [p]; positivity
  have hp1 : p < 1 := by dsimp [p]; rw [div_lt_one hmq_pos]; exact_mod_cast (by omega : m < m + q)
  have h1p0 : 0 < 1 - p := sub_pos.mpr hp1
  let π : ℝ := p / (1 - p)
  have hπ : 0 < π := div_pos hp0 h1p0
  have hp_eq : p = π / (1 + π) := by dsimp [π]; field_simp [h1p0.ne']; ring
  let z₁ : ℝ → ℝ := fun d ↦ xLeft p d / (1 - xLeft p d)
  let z₂ : ℝ → ℝ := fun d ↦ xRight p d / (1 - xRight p d)
  have hz_deriv : ∀ d ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t ↦ (π - z₁ t) / (z₂ t - π))
        (((-(x₁' d / (1 - xLeft p d) ^ 2)) * (z₂ d - π) -
          (π - z₁ d) * (x₂' d / (1 - xRight p d) ^ 2)) / (z₂ d - π) ^ 2) d ∧
      HasDerivAt z₁ (x₁' d / (1 - xLeft p d) ^ 2) d ∧
      HasDerivAt z₂ (x₂' d / (1 - xRight p d) ^ 2) d := by
    intro d hd
    have hd_pos : 0 < d := hd
    have h1x1_pos : 0 < 1 - xLeft p d := by linarith [xLeft_lt hp0 hp1 hd_pos]
    have h1x2_pos : 0 < 1 - xRight p d := by linarith [xRight_lt_one hp1 hd_pos]
    have hz1_d : HasDerivAt z₁ (x₁' d / (1 - xLeft p d) ^ 2) d := by
      refine ((hasDerivAt_xLeft p hd_pos).div ((hasDerivAt_xLeft p hd_pos).const_sub 1)
        h1x1_pos.ne').congr_deriv ?_
      dsimp [x₁']; ring
    have hz2_d : HasDerivAt z₂ (x₂' d / (1 - xRight p d) ^ 2) d := by
      refine ((hasDerivAt_xRight p hd_pos).div ((hasDerivAt_xRight p hd_pos).const_sub 1)
        h1x2_pos.ne').congr_deriv ?_
      dsimp [x₂']; ring
    have hz2_ne : z₂ d - π ≠ 0 := by
      have hx2_gt : p < xRight p d := xRight_gt hp0 hp1 hd_pos
      refine sub_ne_zero.mpr fun heq ↦ ?_
      dsimp [z₂, π] at heq
      have : xRight p d = p := by field_simp [h1x2_pos.ne', h1p0.ne'] at heq; linarith
      linarith
    exact ⟨(hz1_d.const_sub π).div (hz2_d.sub_const π) hz2_ne, hz1_d, hz2_d⟩
  have hratio_eq : ∀ d ∈ Ioi (0 : ℝ),
      (x₂' d / xRight p d) / ((-x₁' d) / xLeft p d) = (π - z₁ d) / (z₂ d - π) := by
    intro d hd
    have hd_pos : 0 < d := hd
    have hx1_pos : 0 < xLeft p d := xLeft_pos hp0 hd_pos
    have hx1_lt : xLeft p d < p := xLeft_lt hp0 hp1 hd_pos
    have hx2_gt : p < xRight p d := xRight_gt hp0 hp1 hd_pos
    have h1x1_pos : 0 < 1 - xLeft p d := by linarith
    have h1x2_pos : 0 < 1 - xRight p d := by linarith [xRight_lt_one hp1 hd_pos]
    have hexp_den : Real.exp d - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hd_pos)).ne'
    have h1x1_eq : 1 - xLeft p d = Real.exp (p * d) * (1 - xRight p d) :=
      one_sub_xLeft p d hd_pos
    have hx2_pos : 0 < xRight p d := hp0.trans hx2_gt
    have hx2_p : xRight p d - p ≠ 0 := (sub_pos.mpr hx2_gt).ne'
    dsimp [x₁', x₂', π, z₁, z₂]
    have hx2_def : xRight p d = Real.exp ((1 - p) * d) * xLeft p d := rfl
    calc
      Real.exp ((1 - p) * d) * (p - xLeft p d) / (Real.exp d - 1) / xRight p d /
          (-(-Real.exp (p * d) * (xRight p d - p) / (Real.exp d - 1)) / xLeft p d)
        = (p - xLeft p d) / (Real.exp (p * d) * (xRight p d - p)) := by
          rw [hx2_def]
          field_simp [hexp_den, hx1_pos.ne', (Real.exp_pos _).ne', hx2_p, hx2_pos.ne']
      _ = ((p - xLeft p d) * (1 - xRight p d)) / ((1 - xLeft p d) * (xRight p d - p)) := by
          rw [h1x1_eq]
          field_simp [(Real.exp_pos _).ne', hx2_p, h1x2_pos.ne']
      _ = (p / (1 - p) - xLeft p d / (1 - xLeft p d)) /
            (xRight p d / (1 - xRight p d) - p / (1 - p)) := by
          rw [div_sub_div _ _ h1p0.ne' h1x1_pos.ne', div_sub_div _ _ h1x2_pos.ne' h1p0.ne',
            div_div_div_comm]
          have hsub_num : p * (1 - xLeft p d) - (1 - p) * xLeft p d = p - xLeft p d := by ring
          have hsub_den : xRight p d * (1 - p) - (1 - xRight p d) * p = xRight p d - p := by ring
          rw [hsub_num, hsub_den]
          field_simp [h1p0.ne', h1x1_pos.ne', h1x2_pos.ne', hx2_p]
  refine (strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0)
    (f' := fun d ↦ ((-(x₁' d / (1 - xLeft p d) ^ 2)) * (z₂ d - π) -
      (π - z₁ d) * (x₂' d / (1 - xRight p d) ^ 2)) / (z₂ d - π) ^ 2)
    (fun d hd ↦ (hz_deriv d hd).1.continuousAt.continuousWithinAt)
    (fun d hd ↦ by rw [interior_Ioi] at hd; exact (hz_deriv d hd).1.hasDerivWithinAt)
    (fun d hd ↦ ?_)).congr (fun d hd ↦ (hratio_eq d hd).symm)
  rw [interior_Ioi] at hd
  have hd_pos : 0 < d := hd
  have hx1_pos : 0 < xLeft p d := xLeft_pos hp0 hd_pos
  have hx1_lt : xLeft p d < p := xLeft_lt hp0 hp1 hd_pos
  have hx2_gt : p < xRight p d := xRight_gt hp0 hp1 hd_pos
  have h1x1_pos : 0 < 1 - xLeft p d := by linarith
  have h1x2_pos : 0 < 1 - xRight p d := by linarith [xRight_lt_one hp1 hd_pos]
  have hz1_pos : 0 < z₁ d := div_pos hx1_pos h1x1_pos
  have hz1_lt : z₁ d < π := by
    dsimp [z₁, π]; rw [div_lt_div_iff₀ h1x1_pos h1p0]; nlinarith
  have hz2_gt : π < z₂ d := by
    dsimp [z₂, π]; rw [div_lt_div_iff₀ h1p0 h1x2_pos]; nlinarith
  have hz2_pos : 0 < z₂ d := hπ.trans hz2_gt
  have hπ_zero : quadCmp p π π = 0 := by
    dsimp [quadCmp, logOddDiff]
    rw [div_self hπ.ne', div_self (by linarith : 1 + π ≠ 0), Real.log_one]; ring
  have hquad1 : quadCmp p π (z₁ d) < 0 := by
    linarith [quadCmp_strictMonoOn_Ioc hπ hp_eq ⟨hz1_pos, hz1_lt.le⟩ ⟨hπ, le_rfl⟩ hz1_lt]
  have hquad2 : 0 < quadCmp p π (z₂ d) := by
    linarith [quadCmp_strictMonoOn_Ici hπ hp_eq (le_rfl : π ≤ π) hz2_gt.le hz2_gt]
  have hC_pos : 0 < (1 : ℝ) / (2 * π + 2) := by positivity
  have hR_lt : (z₂ d - π) ^ 2 / (z₂ d * (1 + z₂ d)) <
      (π - z₁ d) ^ 2 / (z₁ d * (1 + z₁ d)) := by
    have h1 : (1 / (2 * π + 2)) * ((z₂ d - π) ^ 2 / (z₂ d * (1 + z₂ d))) <
        logOddDiff p π (z₂ d) := by dsimp [quadCmp] at hquad2; linarith
    have h2 : logOddDiff p π (z₁ d) <
        (1 / (2 * π + 2)) * ((z₁ d - π) ^ 2 / (z₁ d * (1 + z₁ d))) := by
      dsimp [quadCmp] at hquad1; linarith
    rw [logOddDiff_xLeft_eq_xRight hq hd_pos hm] at h2
    have h3 := lt_of_mul_lt_mul_left (h1.trans h2) hC_pos.le
    rwa [show (z₁ d - π) ^ 2 = (π - z₁ d) ^ 2 from by ring] at h3
  obtain ⟨_, hz1_d, hz2_d⟩ := hz_deriv d hd_pos
  have hcomp1 := (hasDerivAt_logOddDiff hπ hp_eq hz1_pos).comp d hz1_d
  have hcomp2 := (hasDerivAt_logOddDiff hπ hp_eq hz2_pos).comp d hz2_d
  have hcongr_L : (logOddDiff p π ∘ z₂) =ᶠ[𝓝 d] (logOddDiff p π ∘ z₁) := by
    filter_upwards [Ioi_mem_nhds hd_pos] with t ht
    exact (logOddDiff_xLeft_eq_xRight hq ht hm).symm
  have huniq := (hcomp1.congr_of_eventuallyEq hcongr_L).unique hcomp2
  have hderiv_rel : ((π - z₁ d) / (z₁ d * (1 + z₁ d))) * (-(x₁' d / (1 - xLeft p d) ^ 2)) =
      ((z₂ d - π) / (z₂ d * (1 + z₂ d))) * (x₂' d / (1 - xRight p d) ^ 2) := by
    have h1p_ne : (1 / (1 + π) : ℝ) ≠ 0 := by positivity
    have hcancel := mul_left_cancel₀ h1p_ne (by linear_combination huniq :
      (1 / (1 + π)) * (((z₁ d - π) / (z₁ d * (1 + z₁ d))) * (x₁' d / (1 - xLeft p d) ^ 2)) =
      (1 / (1 + π)) * (((z₂ d - π) / (z₂ d * (1 + z₂ d))) * (x₂' d / (1 - xRight p d) ^ 2)))
    linear_combination hcancel
  have hx2'_pos : 0 < x₂' d :=
    div_pos (mul_pos (Real.exp_pos _) (sub_pos.mpr hx1_lt))
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr hd_pos))
  have hz2'_pos : 0 < x₂' d / (1 - xRight p d) ^ 2 := by positivity
  have hfac_pos : 0 < (π - z₁ d) / (z₁ d * (1 + z₁ d)) := by
    have : 0 < π - z₁ d := sub_pos.mpr hz1_lt; positivity
  have hnum_neg : (-(x₁' d / (1 - xLeft p d) ^ 2)) * (z₂ d - π) -
      (π - z₁ d) * (x₂' d / (1 - xRight p d) ^ 2) < 0 := by
    have hprod_neg : ((π - z₁ d) / (z₁ d * (1 + z₁ d))) *
        ((-(x₁' d / (1 - xLeft p d) ^ 2)) * (z₂ d - π) -
          (π - z₁ d) * (x₂' d / (1 - xRight p d) ^ 2)) < 0 := by
      calc
        ((π - z₁ d) / (z₁ d * (1 + z₁ d))) *
            ((-(x₁' d / (1 - xLeft p d) ^ 2)) * (z₂ d - π) -
              (π - z₁ d) * (x₂' d / (1 - xRight p d) ^ 2))
          = (((π - z₁ d) / (z₁ d * (1 + z₁ d))) * (-(x₁' d / (1 - xLeft p d) ^ 2))) *
              (z₂ d - π) -
              ((π - z₁ d) ^ 2 / (z₁ d * (1 + z₁ d))) * (x₂' d / (1 - xRight p d) ^ 2) := by ring
        _ = (((z₂ d - π) / (z₂ d * (1 + z₂ d))) * (x₂' d / (1 - xRight p d) ^ 2)) *
              (z₂ d - π) -
              ((π - z₁ d) ^ 2 / (z₁ d * (1 + z₁ d))) * (x₂' d / (1 - xRight p d) ^ 2) := by
            rw [hderiv_rel]
        _ = ((z₂ d - π) ^ 2 / (z₂ d * (1 + z₂ d)) -
              (π - z₁ d) ^ 2 / (z₁ d * (1 + z₁ d))) * (x₂' d / (1 - xRight p d) ^ 2) := by ring
        _ < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hR_lt) hz2'_pos
    exact neg_of_mul_neg_right hprod_neg hfac_pos.le
  exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos (sub_pos.mpr hz2_gt))

private lemma binomial_tail_eq_beta_ratio {n m q r : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hmq : m + q = n) {p_ui : unitInterval} (hp_val : (p_ui : ℝ) = (m : ℝ) / ((m + q : ℕ) : ℝ)) :
    let p : ℝ := (m : ℝ) / ((m + q : ℕ) : ℝ)
    let f : ℝ → ℝ := fun x ↦ x ^ (r * m - 1) * (1 - x) ^ (r * q)
    (binomial (n * r) p_ui).real {j | r * m ≤ j} =
      (∫ x in (0 : ℝ)..p, f x) / ((∫ x in (0 : ℝ)..p, f x) + ∫ x in p..1, f x) := by
  intro p f
  have ha : (0 : ℝ) < (r * m : ℕ) := by exact_mod_cast Nat.mul_pos hr hm
  have hb : (0 : ℝ) < (r * q : ℕ) + 1 := by positivity
  have hmq_pos : (0 : ℝ) < ((m + q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + q)
  have hp_mem : p ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [p]; positivity,
    by dsimp [p]; exact (div_le_one hmq_pos).mpr (by exact_mod_cast (by omega : m ≤ m + q))⟩
  have hsub_eq : ((n * r : ℕ) : ℝ) - ((r * m : ℕ) : ℝ) + 1 = ((r * q : ℕ) : ℝ) + 1 := by
    have : n * r = r * m + r * q := by nlinarith [hmq]
    rw [this]; push_cast; ring
  rw [TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta, hp_val, hsub_eq,
    TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha hb hp_mem,
    ← TauCeti.integral_rpow_mul_one_sub_rpow ha hb]
  have hfn_eq : (fun t : ℝ ↦ t ^ (((r * m : ℕ) : ℝ) - 1) *
      (1 - t) ^ (((r * q : ℕ) : ℝ) + 1 - 1)) = f := by
    ext t
    have hrm1 : (((r * m : ℕ) : ℝ) - 1) = ((r * m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (Nat.mul_pos hr hm), Nat.cast_one]
    have hrq1 : ((r * q : ℕ) : ℝ) + 1 - 1 = ((r * q : ℕ) : ℝ) := by ring
    rw [hrm1, hrq1, Real.rpow_natCast, Real.rpow_natCast]
  rw [hfn_eq]
  have hf_cont : Continuous f := by fun_prop
  rw [intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable 0 p) (hf_cont.intervalIntegrable p 1)]

private lemma hasDerivAt_weighted_interval_diff {f : ℝ → ℝ} (hf : Continuous f)
    (A B p d : ℝ) (hd : 0 < d) :
    let x₁' := -Real.exp (p * d) * (xRight p d - p) / (Real.exp d - 1)
    let x₂' := Real.exp ((1 - p) * d) * (p - xLeft p d) / (Real.exp d - 1)
    HasDerivAt (fun t ↦ A * (∫ x in p..(xRight p t), f x) - B * (∫ x in (xLeft p t)..p, f x))
      (A * f (xRight p d) * x₂' + B * f (xLeft p d) * x₁') d := by
  have hR : HasDerivAt (fun t ↦ ∫ x in p..(xRight p t), f x)
      (f (xRight p d) * (Real.exp ((1 - p) * d) * (p - xLeft p d) / (Real.exp d - 1))) d :=
    (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).comp d (hasDerivAt_xRight p hd)
  have hL : HasDerivAt (fun t ↦ ∫ x in (xLeft p t)..p, f x)
      (-f (xLeft p d) * (-Real.exp (p * d) * (xRight p d - p) / (Real.exp d - 1))) d :=
    (intervalIntegral.integral_hasDerivAt_left (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).comp d (hasDerivAt_xLeft p hd)
  refine ((hR.const_mul A).sub (hL.const_mul B)).congr_deriv ?_; ring

private lemma tendsto_weighted_interval_diff_nhdsGT {f : ℝ → ℝ} (hf : Continuous f) (A B p : ℝ) :
    Tendsto (fun d ↦ A * (∫ x in p..(xRight p d), f x) - B * (∫ x in (xLeft p d)..p, f x))
      (𝓝[>] 0) (𝓝 0) := by
  have hF_r : Continuous (fun y ↦ ∫ x in p..y, f x) := continuous_iff_continuousAt.mpr fun y ↦
    (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable p y)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).continuousAt
  have hF_l : Continuous (fun y ↦ ∫ x in y..p, f x) := continuous_iff_continuousAt.mpr fun y ↦
    (intervalIntegral.integral_hasDerivAt_left (hf.intervalIntegrable y p)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).continuousAt
  have htR : Tendsto (fun d ↦ ∫ x in p..(xRight p d), f x) (𝓝[>] 0) (𝓝 0) := by
    have h := hF_r.continuousAt.tendsto.comp (tendsto_xRight_nhdsGT p)
    simpa only [Function.comp_def, intervalIntegral.integral_same] using h
  have htL : Tendsto (fun d ↦ ∫ x in (xLeft p d)..p, f x) (𝓝[>] 0) (𝓝 0) := by
    have h := hF_l.continuousAt.tendsto.comp (tendsto_xLeft_nhdsGT p)
    simpa only [Function.comp_def, intervalIntegral.integral_same] using h
  simpa only [mul_zero, sub_zero] using (htR.const_mul A).sub (htL.const_mul B)

private lemma tendsto_weighted_interval_diff_atTop {f : ℝ → ℝ} (hf : Continuous f)
    {A B p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun d ↦ A * (∫ x in p..(xRight p d), f x) - B * (∫ x in (xLeft p d)..p, f x))
      atTop (𝓝 (A * (∫ x in p..1, f x) - B * (∫ x in (0 : ℝ)..p, f x))) := by
  have hF_r : Continuous (fun y ↦ ∫ x in p..y, f x) := continuous_iff_continuousAt.mpr fun y ↦
    (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable p y)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).continuousAt
  have hF_l : Continuous (fun y ↦ ∫ x in y..p, f x) := continuous_iff_continuousAt.mpr fun y ↦
    (intervalIntegral.integral_hasDerivAt_left (hf.intervalIntegrable y p)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).continuousAt
  exact ((hF_r.continuousAt.tendsto.comp (tendsto_xRight_atTop hp0)).const_mul A).sub
    ((hF_l.continuousAt.tendsto.comp (tendsto_xLeft_atTop hp1)).const_mul B)

private lemma binomial_tail_succ_le_of_lt {n m k : ℕ} (hm : 1 ≤ m) (hmn : m < n) (hk : 1 ≤ k)
    {p_ui : unitInterval} (hp_eq : (p_ui : ℝ) = (m : ℝ) / n) :
    (binomial (n * (k + 1)) p_ui).real {j | (k + 1) * m ≤ j} ≤
      (binomial (n * k) p_ui).real {j | k * m ≤ j} := by
  let q := n - m
  have hq : 1 ≤ q := by omega
  have hmq : m + q = n := by omega
  let p : ℝ := (m : ℝ) / ((m + q : ℕ) : ℝ)
  have hp_val : (p_ui : ℝ) = p := by dsimp [p]; rw [hp_eq, hmq]
  have hmq_pos : (0 : ℝ) < ((m + q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + q)
  have hp0 : 0 < p := by dsimp [p]; positivity
  have hp1 : p < 1 := by dsimp [p]; rw [div_lt_one hmq_pos]; exact_mod_cast (by omega : m < m + q)
  let w : ℝ → ℝ := fun x ↦ x ^ (k * m - 1) * (1 - x) ^ (k * q)
  let g : ℝ → ℝ := fun x ↦ x ^ m * (1 - x) ^ q
  have hw_cont : Continuous w := by fun_prop
  have hg_cont : Continuous g := by fun_prop
  have hwg_cont : Continuous (fun x ↦ w x * g x) := hw_cont.mul hg_cont
  have hw_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ w x := fun x hx ↦ by
    have : 0 ≤ 1 - x := sub_nonneg.mpr hx.2; have hx0 : 0 ≤ x := hx.1; dsimp [w]; positivity
  have hw_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < w x := fun x hx ↦ by
    have : 0 < 1 - x := sub_pos.mpr hx.2; have hx0 : 0 < x := hx.1; dsimp [w]; positivity
  have hwg_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ w x * g x := fun x hx ↦ by
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2; have hx0 : 0 ≤ x := hx.1
    dsimp [w, g]; positivity
  have hwg_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < w x * g x := fun x hx ↦ by
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2; have hx0 : 0 < x := hx.1
    dsimp [w, g]; positivity
  let A₀ := ∫ x in (0 : ℝ)..p, w x
  let B₀ := ∫ x in p..1, w x
  let A₁ := ∫ x in (0 : ℝ)..p, w x * g x
  let B₁ := ∫ x in p..1, w x * g x
  have hA₀_pos : 0 < A₀ :=
    intervalIntegral.integral_pos hp0 hw_cont.continuousOn
      (fun x hx ↦ hw_nonneg x ⟨hx.1.le, hx.2.trans hp1.le⟩)
      ⟨p / 2, ⟨by linarith, by linarith⟩, hw_pos (p / 2) ⟨by linarith, by linarith⟩⟩
  have hB₀_pos : 0 < B₀ :=
    intervalIntegral.integral_pos hp1 hw_cont.continuousOn
      (fun x hx ↦ hw_nonneg x ⟨hp0.le.trans hx.1.le, hx.2⟩)
      ⟨(p + 1) / 2, ⟨by linarith, by linarith⟩, hw_pos ((p + 1) / 2) ⟨by linarith, by linarith⟩⟩
  have hA₁_pos : 0 < A₁ :=
    intervalIntegral.integral_pos hp0 hwg_cont.continuousOn
      (fun x hx ↦ hwg_nonneg x ⟨hx.1.le, hx.2.trans hp1.le⟩)
      ⟨p / 2, ⟨by linarith, by linarith⟩, hwg_pos (p / 2) ⟨by linarith, by linarith⟩⟩
  have hB₁_pos : 0 < B₁ :=
    intervalIntegral.integral_pos hp1 hwg_cont.continuousOn
      (fun x hx ↦ hwg_nonneg x ⟨hp0.le.trans hx.1.le, hx.2⟩)
      ⟨(p + 1) / 2, ⟨by linarith, by linarith⟩, hwg_pos ((p + 1) / 2) ⟨by linarith, by linarith⟩⟩
  have hbeta0 : (binomial (n * k) p_ui).real {j | k * m ≤ j} = A₀ / (A₀ + B₀) :=
    binomial_tail_eq_beta_ratio hm hq hk hmq hp_val
  have hbeta1 : (binomial (n * (k + 1)) p_ui).real {j | (k + 1) * m ≤ j} = A₁ / (A₁ + B₁) := by
    have h := binomial_tail_eq_beta_ratio (r := k + 1) hm hq (by omega) hmq hp_val
    have hfn : (fun x : ℝ ↦ x ^ ((k + 1) * m - 1) * (1 - x) ^ ((k + 1) * q)) =
        fun x ↦ w x * g x := by
      ext x
      have hkm1 : 1 ≤ k * m := Nat.mul_pos hk hm
      have hm_pow : (k + 1) * m - 1 = (k * m - 1) + m := by
        calc (k + 1) * m - 1 = k * m + m - 1 := by ring_nf
          _ = (k * m - 1) + m := by omega
      have hq_pow : (k + 1) * q = k * q + q := by ring
      dsimp [w, g]; rw [hm_pow, hq_pow, pow_add, pow_add]; ring
    simpa only [hfn] using h
  rw [hbeta1, hbeta0, div_le_div_iff₀ (by positivity) (by positivity)]
  suffices hmain : 0 ≤ A₀ * B₁ - B₀ * A₁ by linarith
  let φ : ℝ → ℝ := fun d ↦ g (xLeft p d)
  let H : ℝ → ℝ := fun d ↦
    A₀ * (∫ x in p..(xRight p d), w x) - B₀ * (∫ x in (xLeft p d)..p, w x)
  let J : ℝ → ℝ := fun d ↦
    (A₀ * (∫ x in p..(xRight p d), w x * g x) - B₀ * (∫ x in (xLeft p d)..p, w x * g x)) -
      φ d * H d
  let x₁' : ℝ → ℝ := fun d ↦ -Real.exp (p * d) * (xRight p d - p) / (Real.exp d - 1)
  let x₂' : ℝ → ℝ := fun d ↦ Real.exp ((1 - p) * d) * (p - xLeft p d) / (Real.exp d - 1)
  have hx₁'_neg : ∀ d > 0, x₁' d < 0 := fun d hd ↦
    div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _)) (sub_pos.mpr (xRight_gt hp0 hp1 hd)))
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr hd))
  have hg_deriv : ∀ x : ℝ,
      HasDerivAt g (m * x ^ (m - 1) * (1 - x) ^ q - q * x ^ m * (1 - x) ^ (q - 1)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ m) (m * x ^ (m - 1)) x := by
      simpa using (hasDerivAt_id x).fun_pow m
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ q) (-(q * (1 - x) ^ (q - 1))) x := by
      refine (((hasDerivAt_id x).const_sub 1).fun_pow q).congr_deriv ?_; simp only [id_eq]; ring
    refine (h1.fun_mul h2).congr_deriv ?_; ring
  have hg_deriv_pos : ∀ x ∈ Ioo (0 : ℝ) p,
      0 < (m : ℝ) * x ^ (m - 1) * (1 - x) ^ q - (q : ℝ) * x ^ m * (1 - x) ^ (q - 1) := by
    intro x hx
    have hxp : 0 < x := hx.1
    have h1x : 0 < 1 - x := by linarith [hx.2, hp1]
    have hpow_id : (m : ℝ) * x ^ (m - 1) * (1 - x) ^ q - (q : ℝ) * x ^ m * (1 - x) ^ (q - 1) =
        x ^ (m - 1) * (1 - x) ^ (q - 1) * ((m : ℝ) * (1 - x) - (q : ℝ) * x) := by
      have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
      have hq_eq : q = (q - 1) + 1 := (Nat.sub_add_cancel hq).symm
      conv_lhs => lhs; rhs; rw [hq_eq, pow_succ]
      conv_lhs => rhs; lhs; rhs; rw [hm_eq, pow_succ]
      ring
    rw [hpow_id]
    have hlin : 0 < (m : ℝ) * (1 - x) - (q : ℝ) * x := by
      have hpx : x < (m : ℝ) / ((m + q : ℕ) : ℝ) := hx.2
      rw [lt_div_iff₀ hmq_pos] at hpx; push_cast at hpx; linarith
    positivity
  have hφ_deriv : ∀ d > 0, HasDerivAt φ
      (((m : ℝ) * xLeft p d ^ (m - 1) * (1 - xLeft p d) ^ q -
        (q : ℝ) * xLeft p d ^ m * (1 - xLeft p d) ^ (q - 1)) * x₁' d) d := fun d hd ↦
    (hg_deriv (xLeft p d)).comp d (hasDerivAt_xLeft p hd)
  have hφ_deriv_neg : ∀ d > 0,
      ((m : ℝ) * xLeft p d ^ (m - 1) * (1 - xLeft p d) ^ q -
        (q : ℝ) * xLeft p d ^ m * (1 - xLeft p d) ^ (q - 1)) * x₁' d < 0 := fun d hd ↦
    mul_neg_of_pos_of_neg (hg_deriv_pos _ ⟨xLeft_pos hp0 hd, xLeft_lt hp0 hp1 hd⟩) (hx₁'_neg d hd)
  have hH_deriv : ∀ d > 0, HasDerivAt H
      (A₀ * w (xRight p d) * x₂' d + B₀ * w (xLeft p d) * x₁' d) d := fun d hd ↦
    hasDerivAt_weighted_interval_diff hw_cont A₀ B₀ p d hd
  have hH_tendsto_zero : Tendsto H (𝓝[>] 0) (𝓝 0) :=
    tendsto_weighted_interval_diff_nhdsGT hw_cont A₀ B₀ p
  have hH_tendsto_atTop : Tendsto H atTop (𝓝 0) := by
    have ht := tendsto_weighted_interval_diff_atTop hw_cont (A := A₀) (B := B₀) hp0 hp1
    change Tendsto H atTop (𝓝 (A₀ * B₀ - B₀ * A₀)) at ht
    simpa only [mul_comm A₀ B₀, sub_self] using ht
  have hH_factor : ∀ d > 0,
      A₀ * w (xRight p d) * x₂' d + B₀ * w (xLeft p d) * x₁' d =
        (φ d) ^ k * ((-x₁' d) / xLeft p d) *
          (A₀ * ((x₂' d / xRight p d) / ((-x₁' d) / xLeft p d)) - B₀) := by
    intro d hd
    have hx1_pos : 0 < xLeft p d := xLeft_pos hp0 hd
    have hx2_pos : 0 < xRight p d := hp0.trans (xRight_gt hp0 hp1 hd)
    have hx1'_ne : x₁' d ≠ 0 := (hx₁'_neg d hd).ne
    have hw_mul : ∀ x : ℝ, w x * x = (g x) ^ k := fun x ↦ by
      have hkm : (k * m - 1) + 1 = k * m := Nat.sub_add_cancel (Nat.mul_pos hk hm)
      dsimp [w, g]
      calc x ^ (k * m - 1) * (1 - x) ^ (k * q) * x
          = (x ^ (k * m - 1) * x) * (1 - x) ^ (k * q) := by ring
        _ = x ^ (k * m) * (1 - x) ^ (k * q) := by rw [← pow_succ, hkm]
        _ = (x ^ m * (1 - x) ^ q) ^ k := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring_nf
    have hg_eq : g (xRight p d) = φ d := g_xRight_eq_g_xLeft hd
    have hw1 : w (xLeft p d) * xLeft p d = (φ d) ^ k := hw_mul (xLeft p d)
    have hw2 : w (xRight p d) * xRight p d = (φ d) ^ k := by rw [hw_mul (xRight p d), hg_eq]
    calc
      A₀ * w (xRight p d) * x₂' d + B₀ * w (xLeft p d) * x₁' d
        = A₀ * (w (xRight p d) * xRight p d) * (x₂' d / xRight p d) -
            B₀ * (w (xLeft p d) * xLeft p d) * ((-x₁' d) / xLeft p d) := by
          field_simp [hx1_pos.ne', hx2_pos.ne']; ring
      _ = (φ d) ^ k * ((-x₁' d) / xLeft p d) *
            (A₀ * ((x₂' d / xRight p d) / ((-x₁' d) / xLeft p d)) - B₀) := by
          rw [hw1, hw2]; field_simp [hx1'_ne, hx1_pos.ne']; ring
  have hH_nonneg : ∀ d > 0, 0 ≤ H d := by
    intro d₀ hd₀
    by_contra hneg
    push Not at hneg
    have hanti := oddsRatio_strictAntiOn hm hq
    let r : ℝ → ℝ := fun d ↦ (x₂' d / xRight p d) / ((-x₁' d) / xLeft p d)
    have hφ_pos : ∀ d > 0, 0 < φ d := fun d hd ↦ by
      have hx1_pos : 0 < xLeft p d := xLeft_pos hp0 hd
      have h1x : 0 < 1 - xLeft p d := by linarith [xLeft_lt hp0 hp1 hd]
      dsimp [φ, g]; positivity
    have hW1_pos : ∀ d > 0, 0 < (-x₁' d) / xLeft p d := fun d hd ↦
      div_pos (neg_pos.mpr (hx₁'_neg d hd)) (xLeft_pos hp0 hd)
    by_cases hsign : 0 ≤ A₀ * r d₀ - B₀
    · have hgt : ∀ᶠ d in 𝓝[>] 0, H d₀ < H d :=
        hH_tendsto_zero.eventually (eventually_gt_nhds hneg)
      obtain ⟨ε, hε_mem, hε_H⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hd₀)).and hgt).exists
      have hmono : StrictMonoOn H (Icc ε d₀) := by
        refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc ε d₀)
          (f' := fun d ↦ A₀ * w (xRight p d) * x₂' d + B₀ * w (xLeft p d) * x₁' d)
          (fun d hd ↦ (hH_deriv d (hε_mem.1.trans_le hd.1)).continuousAt.continuousWithinAt)
          (fun d hd ↦ by
            rw [interior_Icc] at hd
            exact (hH_deriv d (hε_mem.1.trans hd.1)).hasDerivWithinAt)
          (fun d hd ↦ ?_)
        rw [interior_Icc] at hd
        have hd_pos : 0 < d := hε_mem.1.trans hd.1
        rw [hH_factor d hd_pos]
        have hr_gt : r d₀ < r d := hanti hd_pos hd₀ hd.2
        have hfac : 0 < A₀ * r d - B₀ := by nlinarith [hA₀_pos]
        exact mul_pos (mul_pos (pow_pos (hφ_pos d hd_pos) k) (hW1_pos d hd_pos)) hfac
      linarith [hmono ⟨le_rfl, hε_mem.2.le⟩ ⟨hε_mem.2.le, le_rfl⟩ hε_mem.2]
    · push Not at hsign
      have hgt : ∀ᶠ d in atTop, H d₀ < H d :=
        hH_tendsto_atTop.eventually (eventually_gt_nhds hneg)
      obtain ⟨M, hM_gt, hM_H⟩ := ((eventually_gt_atTop d₀).and hgt).exists
      have hanti_H : StrictAntiOn H (Icc d₀ M) := by
        refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc d₀ M)
          (f' := fun d ↦ A₀ * w (xRight p d) * x₂' d + B₀ * w (xLeft p d) * x₁' d)
          (fun d hd ↦ (hH_deriv d (hd₀.trans_le hd.1)).continuousAt.continuousWithinAt)
          (fun d hd ↦ by
            rw [interior_Icc] at hd
            exact (hH_deriv d (hd₀.trans hd.1)).hasDerivWithinAt)
          (fun d hd ↦ ?_)
        rw [interior_Icc] at hd
        have hd_pos : 0 < d := hd₀.trans hd.1
        rw [hH_factor d hd_pos]
        have hr_lt : r d < r d₀ := hanti hd₀ hd_pos hd.1
        have hfac : A₀ * r d - B₀ < 0 := by nlinarith [hA₀_pos]
        exact mul_neg_of_pos_of_neg (mul_pos (pow_pos (hφ_pos d hd_pos) k) (hW1_pos d hd_pos)) hfac
      linarith [hanti_H ⟨le_rfl, hM_gt.le⟩ ⟨hM_gt.le, le_rfl⟩ hM_gt]
  have hJ_deriv : ∀ d > 0, HasDerivAt J
      (-(((m : ℝ) * xLeft p d ^ (m - 1) * (1 - xLeft p d) ^ q -
        (q : ℝ) * xLeft p d ^ m * (1 - xLeft p d) ^ (q - 1)) * x₁' d) * H d) d := fun d hd ↦ by
    have hmain_d := hasDerivAt_weighted_interval_diff hwg_cont A₀ B₀ p d hd
    have hprod := (hφ_deriv d hd).mul (hH_deriv d hd)
    refine (hmain_d.sub hprod).congr_deriv ?_
    have hg_eq : g (xRight p d) = φ d := g_xRight_eq_g_xLeft hd
    have hφ_eq : g (xLeft p d) = φ d := rfl
    change A₀ * (w (xRight p d) * g (xRight p d)) * x₂' d +
        B₀ * (w (xLeft p d) * g (xLeft p d)) * x₁' d - _ = _
    rw [hg_eq, hφ_eq]; ring
  have hJ_mono : MonotoneOn J (Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (f' := fun d ↦ -(((m : ℝ) * xLeft p d ^ (m - 1) * (1 - xLeft p d) ^ q -
        (q : ℝ) * xLeft p d ^ m * (1 - xLeft p d) ^ (q - 1)) * x₁' d) * H d)
      (fun d hd ↦ (hJ_deriv d hd).continuousAt.continuousWithinAt)
      (fun d hd ↦ by rw [interior_Ioi] at hd; exact (hJ_deriv d hd).hasDerivWithinAt)
      (fun d hd ↦ ?_)
    rw [interior_Ioi] at hd
    exact mul_nonneg (neg_nonneg.mpr (hφ_deriv_neg d hd).le) (hH_nonneg d hd)
  have hJ_tendsto_zero : Tendsto J (𝓝[>] 0) (𝓝 0) := by
    have ht1 := tendsto_weighted_interval_diff_nhdsGT hwg_cont A₀ B₀ p
    have htφ : Tendsto φ (𝓝[>] 0) (𝓝 (g p)) :=
      hg_cont.continuousAt.tendsto.comp (tendsto_xLeft_nhdsGT p)
    simpa only [mul_zero, sub_zero] using ht1.sub (htφ.mul hH_tendsto_zero)
  have hJ_tendsto_atTop : Tendsto J atTop (𝓝 (A₀ * B₁ - B₀ * A₁)) := by
    have ht1 := tendsto_weighted_interval_diff_atTop hwg_cont (A := A₀) (B := B₀) hp0 hp1
    have htφ : Tendsto φ atTop (𝓝 0) := by
      have hg0 : g 0 = 0 := by dsimp [g]; rw [zero_pow (by omega), zero_mul]
      change Tendsto (g ∘ xLeft p) atTop (𝓝 0)
      simpa only [hg0] using hg_cont.continuousAt.tendsto.comp (tendsto_xLeft_atTop hp1)
    simpa only [zero_mul, sub_zero] using ht1.sub (htφ.mul hH_tendsto_atTop)
  have h0_le_J1 : 0 ≤ J 1 := by
    have hle : ∀ᶠ d in 𝓝[>] (0 : ℝ), J d ≤ J 1 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with d hd
      exact hJ_mono hd.1 zero_lt_one hd.2.le
    exact le_of_tendsto hJ_tendsto_zero hle
  have hJ1_le_lim : J 1 ≤ A₀ * B₁ - B₀ * A₁ := by
    have hle : ∀ᶠ d in atTop, J 1 ≤ J d := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with d hd
      exact hJ_mono zero_lt_one (zero_lt_one.trans_le hd) hd
    exact ge_of_tendsto hJ_tendsto_atTop hle
  exact h0_le_J1.trans hJ1_le_lim

/-- Jogdeo–Samuels binomial tail monotonicity inequality: for all positive integers `1 ≤ m ≤ n`,
a sequence `{X_i}` of independent `Bin(n, m / n)` random variables, and all `k ≥ 1`,
`P(∑_{i < k + 1} X_i ≥ (k + 1) * m) ≤ P(∑_{i < k} X_i ≥ k * m)`. -/
theorem measureReal_sum_ge_le_of_iIndepFun_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {X : ℕ → Ω → ℕ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (binomial n ⟨(m : ℝ) / n,
      div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n),
      div_le_one_of_le₀ (Nat.cast_le.mpr hmn) (Nat.cast_nonneg n)⟩) P)
    {k : ℕ} (hk : 1 ≤ k) :
    P.real {ω | (k + 1) * m ≤ ∑ i ∈ Finset.range (k + 1), X i ω} ≤
      P.real {ω | k * m ≤ ∑ i ∈ Finset.range k, X i ω} := by
  have hSk : HasLaw (fun ω ↦ ∑ i ∈ Finset.range k, X i ω) (binomial (n * k) _) P :=
    hasLaw_sum_range_binomial hindep hX k
  have hSk1 : HasLaw (fun ω ↦ ∑ i ∈ Finset.range (k + 1), X i ω) (binomial (n * (k + 1)) _) P :=
    hasLaw_sum_range_binomial hindep hX (k + 1)
  have hm1 : MeasurableSet {j : ℕ | (k + 1) * m ≤ j} := measurableSet_Ici
  have hm2 : MeasurableSet {j : ℕ | k * m ≤ j} := measurableSet_Ici
  rw [hSk1.measureReal_eq hm1, hSk.measureReal_eq hm2]
  rcases eq_or_lt_of_le hmn with rfl | hmn_lt
  · have hp1 : (⟨(m : ℝ) / m, div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg m),
        div_le_one_of_le₀ (Nat.cast_le.mpr le_rfl) (Nat.cast_nonneg m)⟩ : unitInterval).1 = 1 :=
      div_self (Nat.cast_ne_zero.mpr (by omega))
    have h_eq_one : ∀ r : ℕ, 1 ≤ r →
        (binomial (m * r) ⟨(m : ℝ) / m, div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg m),
          div_le_one_of_le₀ (Nat.cast_le.mpr le_rfl) (Nat.cast_nonneg m)⟩).real
          {j | r * m ≤ j} = 1 := fun r hr ↦ by
      rw [TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta, hp1]
      have ha : (0 : ℝ) ≤ ((r * m : ℕ) : ℝ) := Nat.cast_nonneg _
      have hb : (0 : ℝ) < ((m * r : ℕ) : ℝ) - ((r * m : ℕ) : ℝ) + 1 := by
        rw [Nat.mul_comm]; linarith
      exact TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha hb le_rfl
    rw [h_eq_one (k + 1) (by omega), h_eq_one k hk]
  · exact binomial_tail_succ_le_of_lt hm hmn_lt hk rfl

/-- Chaundy–Bullard inequality: for all positive integers `n ≥ 1` and `k ≥ 1`,
`Bin(n * (k + 1), 1 / n).real {j | k + 1 ≤ j} ≤ Bin(n * k, 1 / n).real {j | k ≤ j}`. -/
theorem binomial_tail_inv_antitone {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (binomial (n * (k + 1)) ⟨1 / (n : ℝ), by positivity,
      div_le_one_of_le₀ (by exact_mod_cast hn) (Nat.cast_nonneg n)⟩).real {j | k + 1 ≤ j} ≤
      (binomial (n * k) ⟨1 / (n : ℝ), by positivity,
        div_le_one_of_le₀ (by exact_mod_cast hn) (Nat.cast_nonneg n)⟩).real {j | k ≤ j} := by
  let p : unitInterval := ⟨((1 : ℕ) : ℝ) / n,
    div_nonneg (Nat.cast_nonneg 1) (Nat.cast_nonneg n),
    div_le_one_of_le₀ (Nat.cast_le.mpr hn) (Nat.cast_nonneg n)⟩
  let μ : ℕ → Measure ℕ := fun _ ↦ binomial n p
  let P : Measure (ℕ → ℕ) := Measure.infinitePi μ
  let X : ℕ → (ℕ → ℕ) → ℕ := fun i ω ↦ ω i
  have hindep : iIndepFun X P := iIndepFun_infinitePi (X := fun _ (x : ℕ) ↦ x) fun _ ↦ measurable_id
  have hX : ∀ i, HasLaw (X i) (binomial n p) P := fun i ↦
    (measurePreserving_eval_infinitePi μ i).hasLaw
  have hmono := measureReal_sum_ge_le_of_iIndepFun_binomial (hm := le_rfl) (hmn := hn) hindep hX hk
  have hSk : HasLaw (fun ω ↦ ∑ i ∈ Finset.range k, X i ω) (binomial (n * k) p) P :=
    hasLaw_sum_range_binomial hindep hX k
  have hSk1 : HasLaw (fun ω ↦ ∑ i ∈ Finset.range (k + 1), X i ω) (binomial (n * (k + 1)) p) P :=
    hasLaw_sum_range_binomial hindep hX (k + 1)
  have hlaw_k := hSk.measureReal_eq (measurableSet_Ici : MeasurableSet {j : ℕ | k ≤ j})
  have hlaw_k1 := hSk1.measureReal_eq (measurableSet_Ici : MeasurableSet {j : ℕ | k + 1 ≤ j})
  simp only [Nat.mul_one] at hmono
  have heq_p : p = ⟨1 / (n : ℝ), by positivity,
      div_le_one_of_le₀ (by exact_mod_cast hn) (Nat.cast_nonneg n)⟩ := by
    ext; simp [p]
  rw [← heq_p, ← hlaw_k1, ← hlaw_k]
  exact hmono

/-! ### 4. Intended-domain joint non-vacuity witnesses -/

/-- Concrete intended-domain witness in the `2 * m < n` regime (`n = 5, m = 2`) on the infinite
product space `Measure.infinitePi (fun _ : ℕ ↦ Bin(5, 2/5))`: the partial sums `S_k` are
right-skewed with mode `2 * k`, each coordinate satisfies Simmons' strict inequality, `(L_1)`,
`(L_2)`, and `IsLeftLoadedWithMean`, and the tail probabilities decrease in `k`. -/
theorem witness_binomial_five_two_tail_and_skewness {k : ℕ} (hk : 1 ≤ k) :
    let p : unitInterval := ⟨((2 : ℕ) : ℝ) / (5 : ℕ),
      div_nonneg (Nat.cast_nonneg 2) (Nat.cast_nonneg 5),
      div_le_one_of_le₀ (Nat.cast_le.mpr (by decide : 2 ≤ 5)) (Nat.cast_nonneg 5)⟩
    let P : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ ↦ binomial 5 p)
    let X : ℕ → (ℕ → ℕ) → ℕ := fun i ω ↦ ω i
    IsRightSkewedWithMode P (fun ω ↦ ∑ i ∈ Finset.range k, X i ω) (k * 2) ∧
      (P.real {ω | 2 + 1 ≤ X 0 ω} < P.real {ω | X 0 ω ≤ 2 - 1} ∧
        IsLeftLoadedL1 P (X 0) 2 ∧ IsLeftLoadedL2 P (X 0) 2 ∧ IsLeftLoadedWithMean P (X 0) 2) ∧
      P.real {ω | (k + 1) * 2 ≤ ∑ i ∈ Finset.range (k + 1), X i ω} ≤
        P.real {ω | k * 2 ≤ ∑ i ∈ Finset.range k, X i ω} := by
  intro p P X
  have hindep : iIndepFun X P :=
    iIndepFun_infinitePi (X := fun _ (x : ℕ) ↦ x) fun _ ↦ measurable_id
  have hX : ∀ i, HasLaw (X i) (binomial 5 p) P := fun i ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ binomial 5 p) i).hasLaw
  have hSk := hasLaw_sum_range_binomial hindep hX k
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact isRightSkewedWithMode_of_hasLaw_binomial (by decide) (by decide) hk hSk
  · exact measureReal_ge_add_one_lt_le_sub_one_of_hasLaw_binomial (by decide) (by decide) (hX 0)
  · exact isLeftLoadedL1_of_hasLaw_binomial (by decide) (by decide) (hX 0)
  · exact isLeftLoadedL2_of_hasLaw_binomial (by decide) (by decide) (hX 0)
  · exact isLeftLoadedWithMean_of_hasLaw_binomial (by decide) (by decide) (hX 0)
  · exact measureReal_sum_ge_le_of_iIndepFun_binomial (by decide) (by decide) hindep hX hk

/-- Concrete intended-domain witness in the complementary `m < n < 2 * m` regime (`n = 3, m = 2`)
on the infinite product space `Measure.infinitePi (fun _ : ℕ ↦ Bin(3, 2/3))`, instantiating the
general Jogdeo–Samuels binomial tail monotonicity inequality outside the `2 * m ≤ n` regime. -/
theorem witness_binomial_three_two_tail_monotone {k : ℕ} (hk : 1 ≤ k) :
    let p : unitInterval := ⟨((2 : ℕ) : ℝ) / (3 : ℕ),
      div_nonneg (Nat.cast_nonneg 2) (Nat.cast_nonneg 3),
      div_le_one_of_le₀ (Nat.cast_le.mpr (by decide : 2 ≤ 3)) (Nat.cast_nonneg 3)⟩
    let P : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ ↦ binomial 3 p)
    let X : ℕ → (ℕ → ℕ) → ℕ := fun i ω ↦ ω i
    P.real {ω | (k + 1) * 2 ≤ ∑ i ∈ Finset.range (k + 1), X i ω} ≤
      P.real {ω | k * 2 ≤ ∑ i ∈ Finset.range k, X i ω} := by
  intro p P X
  have hindep : iIndepFun X P :=
    iIndepFun_infinitePi (X := fun _ (x : ℕ) ↦ x) fun _ ↦ measurable_id
  have hX : ∀ i, HasLaw (X i) (binomial 3 p) P := fun i ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ binomial 3 p) i).hasLaw
  exact measureReal_sum_ge_le_of_iIndepFun_binomial (by decide) (by decide) hindep hX hk

end Papers.arxiv_2011_11795
