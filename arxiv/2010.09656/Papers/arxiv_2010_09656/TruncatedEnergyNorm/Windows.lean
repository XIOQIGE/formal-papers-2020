module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Philip A. Etter and Lexing Ying, "Operator shifting for noisy elliptic systems" (preprint
   title "Operator Augmentation for Noisy Elliptic Systems"), arXiv:2010.09656,
   https://arxiv.org/abs/2010.09656, DOI https://doi.org/10.1007/s40687-023-00414-x. Original
   paper copyright (c) 2023 Philip A. Etter and Lexing Ying, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Windowing Polynomials and Monotone Ratio Lemma (`arXiv:2010.09656v5`, Section 9)

Scalar polynomial and sequence foundations for Section 9 (`sec:taylorApprox`) and
Subsection 9.2 (`sec:hardwindow`) of Philip A. Etter and Lexing Ying, *Operator Shifting
for Noisy Elliptic Systems* (`arXiv:2010.09656v5`):

1. **Monotone partial-sum ratio lemma (Lemma 9.2, `lem:monotonic`, lines 864–868)**:
   `monotone_partial_sum_ratio` (0-indexed) and `monotone_partial_sum_ratio_Icc` (1-indexed),
   allowing `b k = 0` for `k ≥ 1` (requiring only `0 < b 0`, respectively `0 < b 1`).
2. **Soft windowing functions and primitive polynomials (`eq:softtruncwindows`, `eq:polydef`,
   lines 910–965)**:
   `softWindowNum`, `softWindowDenom`, `softPrimmNum`, `softPrimmDenom`, `softGenPolyNum`,
   `softGenPolyDenom`, exact coefficient agreement for all `N ≥ 1`, closed-form evaluations,
   uniform dominated bounds on `(-1, 1)`, and convergence to `(1 - x)⁻¹ ^ 2 - (1 - x)⁻¹` and
   `(1 - x)⁻¹ ^ 2`.
3. **Hard windowing functions (`eq:hardtruncwindows`, lines 978–989)**:
   `hardWindowNum`, `hardWindowDenom`, `hardGenPolyNum`, `hardGenPolyDenom`, convergence on
   `(-1, 1)`, and one-sided dominated bounds on `[-r, 1)` for `r < 1`.
-/

@[expose] public section

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

namespace Papers.arxiv_2010_09656

/-! ### 1. Monotone Partial-Sum Ratio Lemma (`\label{lem:monotonic}`) -/

section MonotoneRatio

/-- **Lemma `\label{lem:monotonic}`** (0-indexed form): if `b k ≥ 0`, `b 0 > 0`, and
`a N * b k ≥ b N * a k` for all `k < N`, then the partial-sum ratios
`(∑_{k ≤ N} a k) / (∑_{k ≤ N} b k)` are monotonically increasing in `N`. -/
theorem monotone_partial_sum_ratio {a b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k)
    (hb0 : 0 < b 0) (hcross : ∀ k N, k < N → b N * a k ≤ a N * b k) :
    Monotone (fun N ↦ (∑ k ∈ Finset.range (N + 1), a k) / (∑ k ∈ Finset.range (N + 1), b k)) := by
  refine monotone_nat_of_le_succ fun N ↦ ?_
  have h0_mem : (0 : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.succ_pos N)
  have hB : 0 < ∑ k ∈ Finset.range (N + 1), b k :=
    lt_of_lt_of_le hb0 (Finset.single_le_sum (fun k _ ↦ hb k) h0_mem)
  have hB' : 0 < ∑ k ∈ Finset.range (N + 2), b k := by
    rw [Finset.sum_range_succ]
    linarith [hb (N + 1)]
  rw [div_le_div_iff₀ hB hB', Finset.sum_range_succ (n := N + 1),
    Finset.sum_range_succ (n := N + 1), mul_add, add_mul]
  have hcross_sum : (∑ k ∈ Finset.range (N + 1), a k) * b (N + 1) ≤
      a (N + 1) * ∑ k ∈ Finset.range (N + 1), b k := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [mul_comm (a k) (b (N + 1))]
    exact hcross k (N + 1) (Finset.mem_range.mp hk)
  linarith

/-- **Lemma `\label{lem:monotonic}`** (1-indexed form matching lines 690–700): if
`b k ≥ 0` for `k ≥ 1`, `b 1 > 0`, and `a N * b k ≥ b N * a k` for all `1 ≤ k < N`, then the
1-indexed partial-sum ratios `(∑_{k = 1}^N a k) / (∑_{k = 1}^N b k)` are monotonically increasing
for `N ≥ 1`. -/
theorem monotone_partial_sum_ratio_Icc {a b : ℕ → ℝ}
    (hb : ∀ k, 1 ≤ k → 0 ≤ b k) (hb1 : 0 < b 1)
    (hcross : ∀ k N, 1 ≤ k → k < N → b N * a k ≤ a N * b k) :
    ∀ M N, 1 ≤ M → M ≤ N →
      (∑ k ∈ Finset.Icc 1 M, a k) / (∑ k ∈ Finset.Icc 1 M, b k) ≤
        (∑ k ∈ Finset.Icc 1 N, a k) / (∑ k ∈ Finset.Icc 1 N, b k) := by
  intro M N hM hMN
  have hshift : ∀ f : ℕ → ℝ, ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ Finset.range ((n - 1) + 1), f (k + 1) := by
    intro f n hn
    rw [Nat.sub_add_cancel hn]
    refine Finset.sum_nbij (fun k ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      simp only [Finset.mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
      dsimp only at h
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_range] at hj
      refine ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
      dsimp only; omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      rw [Nat.sub_add_cancel hk.1]
  rw [hshift a M hM, hshift b M hM, hshift a N (le_trans hM hMN), hshift b N (le_trans hM hMN)]
  have hmono := monotone_partial_sum_ratio (a := fun k ↦ a (k + 1)) (b := fun k ↦ b (k + 1))
    (fun k ↦ hb (k + 1) (Nat.succ_pos k))
    (by simpa using hb1) (fun k n hkn ↦ hcross (k + 1) (n + 1) (Nat.succ_pos k) (by omega))
  exact hmono (Nat.sub_le_sub_right hMN 1)

end MonotoneRatio

/-! ### 2. Soft Windowing Functions and Primitive Polynomials (`\label{eq:softtruncwindows}`) -/

section SoftWindowing

/-- Soft truncation window $\omega^N(k)$ for the energy-norm numerator
(`\label{eq:softtruncwindows}`, lines 796–800). -/
def softWindowNum (N k : ℕ) : ℝ :=
  if k < 2 * N then (k : ℝ) else if k = 2 * N then ((k : ℝ) - 1) / 2 else 0

lemma softWindowNum_def (N k : ℕ) :
    softWindowNum N k =
      if k < 2 * N then (k : ℝ) else if k = 2 * N then ((k : ℝ) - 1) / 2 else 0 := rfl

/-- Soft truncation window $\omega_*^N(k)$ for the energy-norm denominator
(`\label{eq:softtruncwindows}`, lines 801–805). -/
def softWindowDenom (N k : ℕ) : ℝ :=
  if k < 2 * N then (k : ℝ) + 1 else if k = 2 * N then (k : ℝ) / 2 else 0

lemma softWindowDenom_def (N k : ℕ) :
    softWindowDenom N k =
      if k < 2 * N then (k : ℝ) + 1 else if k = 2 * N then (k : ℝ) / 2 else 0 := rfl

/-- Primitive numerator polynomial $\Delta^j(x)$ (lines 751–753). -/
def softPrimmNum : ℕ → Polynomial ℝ
  | 0 => 0
  | 1 => X + C (1 / 2 : ℝ) * X ^ 2
  | j + 2 =>
      C (2 * ((j : ℝ) + 2) - 1) *
        (C (1 / 2 : ℝ) * X ^ (2 * j + 2) + X ^ (2 * j + 3) + C (1 / 2 : ℝ) * X ^ (2 * j + 4))

/-- Primitive denominator polynomial $\Delta_*^j(x)$ (lines 751–754). -/
def softPrimmDenom : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => C (2 : ℝ) * X + X ^ 2
  | j + 2 =>
      C (2 * ((j : ℝ) + 2)) *
        (C (1 / 2 : ℝ) * X ^ (2 * j + 2) + X ^ (2 * j + 3) + C (1 / 2 : ℝ) * X ^ (2 * j + 4))

lemma softPrimmNum_zero : softPrimmNum 0 = 0 := rfl

lemma softPrimmNum_one : softPrimmNum 1 = X + C (1 / 2 : ℝ) * X ^ 2 := rfl

lemma softPrimmDenom_zero : softPrimmDenom 0 = 1 := rfl

lemma softPrimmDenom_one : softPrimmDenom 1 = C (2 : ℝ) * X + X ^ 2 := rfl

lemma softPrimmNum_of_two_le {j : ℕ} (hj : 2 ≤ j) :
    softPrimmNum j =
      C (2 * (j : ℝ) - 1) *
        (C (1 / 2 : ℝ) * X ^ (2 * j - 2) + X ^ (2 * j - 1) + C (1 / 2 : ℝ) * X ^ (2 * j)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  simp only [softPrimmNum, Nat.cast_add, Nat.cast_ofNat]
  have h1 : 2 * (m + 2) - 2 = 2 * m + 2 := by omega
  have h2 : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
  have h3 : 2 * (m + 2) = 2 * m + 4 := by omega
  rw [h1, h2, h3]

lemma softPrimmDenom_of_two_le {j : ℕ} (hj : 2 ≤ j) :
    softPrimmDenom j =
      C (2 * (j : ℝ)) *
        (C (1 / 2 : ℝ) * X ^ (2 * j - 2) + X ^ (2 * j - 1) + C (1 / 2 : ℝ) * X ^ (2 * j)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  simp only [softPrimmDenom, Nat.cast_add, Nat.cast_ofNat]
  have h1 : 2 * (m + 2) - 2 = 2 * m + 2 := by omega
  have h2 : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
  have h3 : 2 * (m + 2) = 2 * m + 4 := by omega
  rw [h1, h2, h3]

/-- Constant-ratio identity $\Delta^j(x) = \frac{2j - 1}{2j} \Delta_*^j(x)$ for `j ≥ 1`
(`\label{eq:primmRatio}`, line 731). -/
theorem softPrimmNum_eq_ratio_mul_denom {j : ℕ} (hj : 1 ≤ j) :
    softPrimmNum j = C ((2 * (j : ℝ) - 1) / (2 * (j : ℝ))) * softPrimmDenom j := by
  rcases j with _ | j
  · omega
  · rcases j with _ | m
    · simp only [softPrimmNum, softPrimmDenom]
      have hc : (2 * ((0 + 1 : ℕ) : ℝ) - 1) / (2 * ((0 + 1 : ℕ) : ℝ)) = (1 / 2 : ℝ) := by
        push_cast; norm_num
      rw [hc, mul_add, ← mul_assoc, ← C_mul]
      norm_num
    · simp only [softPrimmNum, softPrimmDenom]
      rw [← mul_assoc, ← C_mul]
      have hne : (2 * ((m : ℝ) + 2)) ≠ 0 := by positivity
      have hc : (2 * ((m + 1 + 1 : ℕ) : ℝ) - 1) / (2 * ((m + 1 + 1 : ℕ) : ℝ)) *
          (2 * ((m : ℝ) + 2)) = 2 * ((m : ℝ) + 2) - 1 := by
        push_cast
        have heq : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
        rw [heq]
        exact div_mul_cancel₀ _ hne
      rw [hc]

/-- Factored evaluation of $\Delta^j(x)$ for `j ≥ 2` (line 758):
$\Delta^j(x) = \frac{2j - 1}{2} x^{2j - 2} (x + 1)^2$. -/
theorem softPrimmNum_eval_eq {j : ℕ} (hj : 2 ≤ j) (x : ℝ) :
    (softPrimmNum j).eval x = ((2 * (j : ℝ) - 1) / 2) * x ^ (2 * j - 2) * (x + 1) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hsub : 2 * (m + 2) - 2 = 2 * m + 2 := by omega
  rw [hsub]
  simp only [softPrimmNum, eval_mul, eval_add, eval_C, eval_pow, eval_X, Nat.cast_add,
    Nat.cast_ofNat]
  rw [show 2 * m + 3 = (2 * m + 2) + 1 by omega, show 2 * m + 4 = (2 * m + 2) + 2 by omega,
    pow_add, pow_add]
  ring

/-- Factored evaluation of $\Delta_*^j(x)$ for `j ≥ 2`:
$\Delta_*^j(x) = j \, x^{2j - 2} (x + 1)^2$. -/
theorem softPrimmDenom_eval_eq {j : ℕ} (hj : 2 ≤ j) (x : ℝ) :
    (softPrimmDenom j).eval x = (j : ℝ) * x ^ (2 * j - 2) * (x + 1) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hsub : 2 * (m + 2) - 2 = 2 * m + 2 := by omega
  rw [hsub]
  simp only [softPrimmDenom, eval_mul, eval_add, eval_C, eval_pow, eval_X, Nat.cast_add,
    Nat.cast_ofNat]
  rw [show 2 * m + 3 = (2 * m + 2) + 1 by omega, show 2 * m + 4 = (2 * m + 2) + 2 by omega,
    pow_add, pow_add]
  ring

lemma softPrimmNum_eval_nonneg {j : ℕ} (hj : 2 ≤ j) (x : ℝ) :
    0 ≤ (softPrimmNum j).eval x := by
  rw [softPrimmNum_eval_eq hj]
  have h2j : (0 : ℝ) ≤ (2 * (j : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have heven : 0 ≤ x ^ (2 * j - 2) := by
    have hpow : 2 * j - 2 = 2 * (j - 1) := by omega
    rw [hpow, pow_mul]
    exact pow_nonneg (sq_nonneg x) _
  exact mul_nonneg (mul_nonneg h2j heven) (sq_nonneg _)

lemma softPrimmDenom_eval_nonneg {j : ℕ} (hj : 2 ≤ j) (x : ℝ) :
    0 ≤ (softPrimmDenom j).eval x := by
  rw [softPrimmDenom_eval_eq hj]
  have heven : 0 ≤ x ^ (2 * j - 2) := by
    have hpow : 2 * j - 2 = 2 * (j - 1) := by omega
    rw [hpow, pow_mul]
    exact pow_nonneg (sq_nonneg x) _
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg j) heven) (sq_nonneg _)

/-- Soft generating polynomial $\Omega^N(x) = \sum_{j = 0}^N \Delta^j(x)$
(`\label{eq:polydef}`, line 729). -/
def softGenPolyNum (N : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (N + 1), softPrimmNum j

lemma softGenPolyNum_def (N : ℕ) :
    softGenPolyNum N = ∑ j ∈ Finset.range (N + 1), softPrimmNum j := rfl

/-- Soft generating denominator polynomial $\Omega_*^N(x) = \sum_{j = 0}^N \Delta_*^j(x)$
(`\label{eq:polydef}`, line 729). -/
def softGenPolyDenom (N : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (N + 1), softPrimmDenom j

lemma softGenPolyDenom_def (N : ℕ) :
    softGenPolyDenom N = ∑ j ∈ Finset.range (N + 1), softPrimmDenom j := rfl

/-- Exact coefficient identity for $\Omega^N$ against `\label{eq:softtruncwindows}`
for all `N ≥ 1` (lines 770–800). -/
theorem softGenPolyNum_eq_sum_window {N : ℕ} (hN : 1 ≤ N) :
    softGenPolyNum N = ∑ k ∈ Finset.range (2 * N + 1), C (softWindowNum N k) * X ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  clear hN
  induction m with
  | zero =>
    simp only [zero_add, softGenPolyNum_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, softPrimmNum_zero, softPrimmNum_one, softWindowNum_def]
    norm_num
  | succ m ih =>
    rw [softGenPolyNum_def, Finset.sum_range_succ, ← softGenPolyNum_def, ih]
    have hsplit_lhs :
        ∑ k ∈ Finset.range (2 * (m + 1) + 1), C (softWindowNum (m + 1) k) * X ^ k =
          (∑ k ∈ Finset.range (2 * (m + 1)), C (k : ℝ) * X ^ k) +
            C (((2 * (m + 1) : ℕ) : ℝ) / 2 - 1 / 2) * X ^ (2 * (m + 1)) := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : k < 2 * (m + 1) := Finset.mem_range.mp hk
        simp only [softWindowNum_def, hlt, ↓reduceIte]
      · simp only [softWindowNum_def, lt_irrefl, ↓reduceIte]
        congr 2; ring
    have hsplit_rhs :
        ∑ k ∈ Finset.range (2 * (m + 1 + 1) + 1), C (softWindowNum (m + 1 + 1) k) * X ^ k =
          (∑ k ∈ Finset.range (2 * (m + 1)), C (k : ℝ) * X ^ k) +
            C ((2 * (m + 1) : ℕ) : ℝ) * X ^ (2 * (m + 1)) +
            C ((2 * (m + 1) + 1 : ℕ) : ℝ) * X ^ (2 * (m + 1) + 1) +
            C (((2 * (m + 1) + 2 : ℕ) : ℝ) / 2 - 1 / 2) * X ^ (2 * (m + 1) + 2) := by
      have hr : 2 * (m + 1 + 1) + 1 = ((2 * (m + 1) + 1) + 1) + 1 := by omega
      rw [hr, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      congr 1
      · congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hlt : k < 2 * (m + 1 + 1) := by have := Finset.mem_range.mp hk; omega
            simp only [softWindowNum_def, hlt, ↓reduceIte]
          · have hlt : 2 * (m + 1) < 2 * (m + 1 + 1) := by omega
            simp only [softWindowNum_def, hlt, ↓reduceIte]
        · have hlt : 2 * (m + 1) + 1 < 2 * (m + 1 + 1) := by omega
          simp only [softWindowNum_def, hlt, ↓reduceIte]
      · have heq : 2 * (m + 1) + 2 = 2 * (m + 1 + 1) := by omega
        simp only [softWindowNum_def, heq, lt_irrefl, ↓reduceIte]
        congr 2
        ring
    rw [hsplit_lhs, hsplit_rhs, softPrimmNum_of_two_le (by omega)]
    have h1 : 2 * (m + 1 + 1) - 2 = 2 * (m + 1) := by omega
    have h2 : 2 * (m + 1 + 1) - 1 = 2 * (m + 1) + 1 := by omega
    have h3 : 2 * (m + 1 + 1) = 2 * (m + 1) + 2 := by omega
    rw [h1, h2, h3]
    set S : Polynomial ℝ := ∑ k ∈ Finset.range (2 * (m + 1)), C (k : ℝ) * X ^ k
    set e : ℕ := 2 * (m + 1)
    have hadd_C : ∀ a b : ℝ, C a * X ^ e + C b * X ^ e = C (a + b) * X ^ e := fun a b ↦ by
      rw [← add_mul, ← map_add]
    have hcoeff2 : (2 * ((m + 1 + 1 : ℕ) : ℝ) - 1) = ((e + 1 : ℕ) : ℝ) := by
      simp only [e]; push_cast; ring
    have hcoeff1 : (((e : ℝ) / 2 - 1 / 2) + ((e + 1 : ℕ) : ℝ) * (1 / 2)) = (e : ℝ) := by
      push_cast; ring
    have hcoeff3 : ((e + 1 : ℕ) : ℝ) * (1 / 2) = (((e + 2 : ℕ) : ℝ) / 2 - 1 / 2) := by
      push_cast; ring
    simp only [mul_add, ← mul_assoc, ← C_mul]
    rw [hcoeff2, hcoeff3]
    calc S + C ((e : ℝ) / 2 - 1 / 2) * X ^ e +
          (C (((e + 2 : ℕ) : ℝ) / 2 - 1 / 2) * X ^ e +
            C ((e + 1 : ℕ) : ℝ) * X ^ (e + 1) +
            C (((e + 2 : ℕ) : ℝ) / 2 - 1 / 2) * X ^ (e + 2))
        = S + (C ((e : ℝ) / 2 - 1 / 2) * X ^ e +
            C (((e + 2 : ℕ) : ℝ) / 2 - 1 / 2) * X ^ e) +
            C ((e + 1 : ℕ) : ℝ) * X ^ (e + 1) +
            C (((e + 2 : ℕ) : ℝ) / 2 - 1 / 2) * X ^ (e + 2) := by ring
      _ = S + C (e : ℝ) * X ^ e + C ((e + 1 : ℕ) : ℝ) * X ^ (e + 1) +
            C (((e + 2 : ℕ) : ℝ) / 2 - 1 / 2) * X ^ (e + 2) := by
            rw [hadd_C, ← hcoeff3, hcoeff1]

/-- Exact coefficient identity for $\Omega_*^N$ against `\label{eq:softtruncwindows}`
for all `N ≥ 1` (lines 770–805). -/
theorem softGenPolyDenom_eq_sum_window {N : ℕ} (hN : 1 ≤ N) :
    softGenPolyDenom N = ∑ k ∈ Finset.range (2 * N + 1), C (softWindowDenom N k) * X ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  clear hN
  induction m with
  | zero =>
    simp only [zero_add, softGenPolyDenom_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, softPrimmDenom_zero, softPrimmDenom_one, softWindowDenom_def]
    norm_num
    ring
  | succ m ih =>
    rw [softGenPolyDenom_def, Finset.sum_range_succ, ← softGenPolyDenom_def, ih]
    have hsplit_lhs :
        ∑ k ∈ Finset.range (2 * (m + 1) + 1), C (softWindowDenom (m + 1) k) * X ^ k =
          (∑ k ∈ Finset.range (2 * (m + 1)), C ((k : ℝ) + 1) * X ^ k) +
            C (((2 * (m + 1) : ℕ) : ℝ) / 2) * X ^ (2 * (m + 1)) := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : k < 2 * (m + 1) := Finset.mem_range.mp hk
        simp only [softWindowDenom_def, hlt, ↓reduceIte]
      · simp only [softWindowDenom_def, lt_irrefl, ↓reduceIte]
    have hsplit_rhs :
        ∑ k ∈ Finset.range (2 * (m + 1 + 1) + 1), C (softWindowDenom (m + 1 + 1) k) * X ^ k =
          (∑ k ∈ Finset.range (2 * (m + 1)), C ((k : ℝ) + 1) * X ^ k) +
            C (((2 * (m + 1) : ℕ) : ℝ) + 1) * X ^ (2 * (m + 1)) +
            C (((2 * (m + 1) + 1 : ℕ) : ℝ) + 1) * X ^ (2 * (m + 1) + 1) +
            C (((2 * (m + 1) + 2 : ℕ) : ℝ) / 2) * X ^ (2 * (m + 1) + 2) := by
      have hr : 2 * (m + 1 + 1) + 1 = ((2 * (m + 1) + 1) + 1) + 1 := by omega
      rw [hr, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      congr 1
      · congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hlt : k < 2 * (m + 1 + 1) := by have := Finset.mem_range.mp hk; omega
            simp only [softWindowDenom_def, hlt, ↓reduceIte]
          · have hlt : 2 * (m + 1) < 2 * (m + 1 + 1) := by omega
            simp only [softWindowDenom_def, hlt, ↓reduceIte]
        · have hlt : 2 * (m + 1) + 1 < 2 * (m + 1 + 1) := by omega
          simp only [softWindowDenom_def, hlt, ↓reduceIte]
      · have heq : 2 * (m + 1) + 2 = 2 * (m + 1 + 1) := by omega
        simp only [softWindowDenom_def, heq, lt_irrefl, ↓reduceIte]
    rw [hsplit_lhs, hsplit_rhs, softPrimmDenom_of_two_le (by omega)]
    have h1 : 2 * (m + 1 + 1) - 2 = 2 * (m + 1) := by omega
    have h2 : 2 * (m + 1 + 1) - 1 = 2 * (m + 1) + 1 := by omega
    have h3 : 2 * (m + 1 + 1) = 2 * (m + 1) + 2 := by omega
    rw [h1, h2, h3]
    set S : Polynomial ℝ := ∑ k ∈ Finset.range (2 * (m + 1)), C ((k : ℝ) + 1) * X ^ k
    set e : ℕ := 2 * (m + 1)
    have hadd_C : ∀ a b : ℝ, C a * X ^ e + C b * X ^ e = C (a + b) * X ^ e := fun a b ↦ by
      rw [← add_mul, ← map_add]
    have hcoeff2 : (2 * ((m + 1 + 1 : ℕ) : ℝ)) = ((e + 1 : ℕ) : ℝ) + 1 := by
      simp only [e]; push_cast; ring
    have hcoeff1 : ((e : ℝ) / 2 + (((e + 1 : ℕ) : ℝ) + 1) * (1 / 2)) = (e : ℝ) + 1 := by
      push_cast; ring
    have hcoeff3 : (((e + 1 : ℕ) : ℝ) + 1) * (1 / 2) = (((e + 2 : ℕ) : ℝ) / 2) := by
      push_cast; ring
    simp only [mul_add, ← mul_assoc, ← C_mul]
    rw [hcoeff2, hcoeff3]
    calc S + C ((e : ℝ) / 2) * X ^ e +
          (C (((e + 2 : ℕ) : ℝ) / 2) * X ^ e +
            C (((e + 1 : ℕ) : ℝ) + 1) * X ^ (e + 1) +
            C (((e + 2 : ℕ) : ℝ) / 2) * X ^ (e + 2))
        = S + (C ((e : ℝ) / 2) * X ^ e +
            C (((e + 2 : ℕ) : ℝ) / 2) * X ^ e) +
            C (((e + 1 : ℕ) : ℝ) + 1) * X ^ (e + 1) +
            C (((e + 2 : ℕ) : ℝ) / 2) * X ^ (e + 2) := by ring
      _ = S + C ((e : ℝ) + 1) * X ^ e + C (((e + 1 : ℕ) : ℝ) + 1) * X ^ (e + 1) +
            C (((e + 2 : ℕ) : ℝ) / 2) * X ^ (e + 2) := by
            rw [hadd_C, ← hcoeff3, hcoeff1]

/-- Closed-form evaluation of $\Omega_*^N(x)$ for `N ≥ 1`:
$\Omega_*^N(x) = (1 + x)^2 \sum_{j = 0}^{N - 1} (j + 1) x^{2j}$. -/
theorem softGenPolyDenom_eval_eq {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    (softGenPolyDenom N).eval x =
      (1 + x) ^ 2 * ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * x ^ (2 * j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  clear hN
  induction m with
  | zero =>
    simp only [zero_add, softGenPolyDenom_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, eval_add, softPrimmDenom_zero, softPrimmDenom_one, eval_one,
      eval_mul, eval_C, eval_X, eval_pow, Nat.cast_zero, mul_zero, pow_zero, mul_one]
    ring
  | succ m ih =>
    rw [softGenPolyDenom_def, Finset.sum_range_succ, ← softGenPolyDenom_def, eval_add, ih,
      softPrimmDenom_eval_eq (by omega)]
    have hexp : 2 * (m + 1 + 1) - 2 = 2 * (m + 1) := by omega
    rw [hexp, Finset.sum_range_succ (n := m + 1), mul_add]
    push_cast
    ring

/-- Closed-form evaluation of $\Omega^N(x)$ for `N ≥ 1`:
$\Omega^N(x) = -\frac{1}{2} + \frac{1}{2}(1 + x)^2 \sum_{j = 0}^{N - 1} (2j + 1) x^{2j}$. -/
theorem softGenPolyNum_eval_eq {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    (softGenPolyNum N).eval x =
      -(1 / 2 : ℝ) +
        (1 / 2 : ℝ) * (1 + x) ^ 2 * ∑ j ∈ Finset.range N, (2 * (j : ℝ) + 1) * x ^ (2 * j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  clear hN
  induction m with
  | zero =>
    simp only [zero_add, softGenPolyNum_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, eval_add, softPrimmNum_zero, softPrimmNum_one, eval_mul, eval_C,
      eval_X, eval_pow, Nat.cast_zero, mul_zero, pow_zero, mul_one]
    ring
  | succ m ih =>
    rw [softGenPolyNum_def, Finset.sum_range_succ, ← softGenPolyNum_def, eval_add, ih,
      softPrimmNum_eval_eq (by omega)]
    have hexp : 2 * (m + 1 + 1) - 2 = 2 * (m + 1) := by omega
    rw [hexp, Finset.sum_range_succ (n := m + 1), mul_add]
    push_cast
    ring

private lemma hasSum_succ_mul_pow {r : ℝ} (hr : |r| < 1) :
    HasSum (fun j : ℕ ↦ ((j : ℝ) + 1) * r ^ j) ((1 - r)⁻¹ ^ 2) := by
  have h1 : HasSum (fun j : ℕ ↦ (j : ℝ) * r ^ j) (r / (1 - r) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs] using hr)
  have h2 : HasSum (fun j : ℕ ↦ r ^ j) (1 - r)⁻¹ :=
    hasSum_geometric_of_abs_lt_one hr
  have h1r : 1 - r ≠ 0 := by linarith [(abs_lt.mp hr).2]
  have hval : r / (1 - r) ^ 2 + (1 - r)⁻¹ = (1 - r)⁻¹ ^ 2 := by
    field_simp [h1r]; ring
  simpa only [add_mul, one_mul, hval] using h1.add h2

/-- Nonnegativity of $\Omega_*^N(x)$ for all `N ≥ 1` and `x : ℝ`. -/
lemma softGenPolyDenom_eval_nonneg {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    0 ≤ (softGenPolyDenom N).eval x := by
  rw [softGenPolyDenom_eval_eq hN]
  refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) ?_)
  rw [pow_mul]; exact pow_nonneg (sq_nonneg x) j

/-- Upper bound $\Omega_*^N(x) \le (1 - x)^{-2}$ for all `|x| < 1` and `N ≥ 1`. -/
lemma softGenPolyDenom_eval_le {x : ℝ} (hx : |x| < 1) {N : ℕ} (hN : 1 ≤ N) :
    (softGenPolyDenom N).eval x ≤ (1 - x)⁻¹ ^ 2 := by
  rw [softGenPolyDenom_eval_eq hN]
  have hx2 : |x ^ 2| < 1 := by
    rw [abs_pow]
    have h0 : 0 ≤ |x| := abs_nonneg x
    nlinarith
  have hhas := hasSum_succ_mul_pow hx2
  have hsum_le : ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * x ^ (2 * j) ≤ (1 - x ^ 2)⁻¹ ^ 2 := by
    have heq : (fun j : ℕ ↦ ((j : ℝ) + 1) * (x ^ 2) ^ j) =
        fun j : ℕ ↦ ((j : ℝ) + 1) * x ^ (2 * j) := funext fun j ↦ by rw [← pow_mul]
    rw [← heq, ← hhas.tsum_eq]
    exact hhas.summable.sum_le_tsum (Finset.range N)
      (fun j _ ↦ mul_nonneg (by positivity) (pow_nonneg (sq_nonneg x) j))
  have h1x : 1 - x ≠ 0 := by linarith [(abs_lt.mp hx).2]
  have h1px : 1 + x ≠ 0 := by linarith [(abs_lt.mp hx).1]
  have h1x2 : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  calc (1 + x) ^ 2 * ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * x ^ (2 * j)
      ≤ (1 + x) ^ 2 * (1 - x ^ 2)⁻¹ ^ 2 := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = (1 - x)⁻¹ ^ 2 := by rw [h1x2]; field_simp [h1x, h1px]

/-- Lower bound $-\frac{1}{2} \le \Omega^N(x)$ for all `N ≥ 1` and `x : ℝ`. -/
lemma softGenPolyNum_eval_ge {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    -(1 / 2 : ℝ) ≤ (softGenPolyNum N).eval x := by
  rw [softGenPolyNum_eval_eq hN]
  have hsum : 0 ≤ ∑ j ∈ Finset.range N, (2 * (j : ℝ) + 1) * x ^ (2 * j) :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (by positivity) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) j)
  have hprod : 0 ≤ (1 / 2 : ℝ) * (1 + x) ^ 2 *
      ∑ j ∈ Finset.range N, (2 * (j : ℝ) + 1) * x ^ (2 * j) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hsum
  linarith

/-- Comparison $\Omega^N(x) \le \Omega_*^N(x)$ for all `N ≥ 1` and `x : ℝ`. -/
lemma softGenPolyNum_eval_le_denom {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    (softGenPolyNum N).eval x ≤ (softGenPolyDenom N).eval x := by
  rw [softGenPolyNum_eval_eq hN, softGenPolyDenom_eval_eq hN]
  have hsum : (1 / 2 : ℝ) * ∑ j ∈ Finset.range N, (2 * (j : ℝ) + 1) * x ^ (2 * j) ≤
      ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * x ^ (2 * j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hpow : 0 ≤ x ^ (2 * j) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) j
    nlinarith
  have hmul : (1 / 2 : ℝ) * (1 + x) ^ 2 *
      ∑ j ∈ Finset.range N, (2 * (j : ℝ) + 1) * x ^ (2 * j) ≤
      (1 + x) ^ 2 * ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * x ^ (2 * j) := by
    calc (1 / 2 : ℝ) * (1 + x) ^ 2 * ∑ j ∈ Finset.range N, (2 * (j : ℝ) + 1) * x ^ (2 * j)
        = (1 + x) ^ 2 * ((1 / 2 : ℝ) * ∑ j ∈ Finset.range N, (2 * (j : ℝ) + 1) * x ^ (2 * j)) := by
            ring
      _ ≤ (1 + x) ^ 2 * ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * x ^ (2 * j) :=
            mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
  linarith

/-- Dominated bound $|\Omega^N(x)| \le \frac{1}{2} + (1 - x)^{-2}$ for all `|x| < 1` and `N ≥ 1`. -/
lemma abs_softGenPolyNum_eval_le {x : ℝ} (hx : |x| < 1) {N : ℕ} (hN : 1 ≤ N) :
    |(softGenPolyNum N).eval x| ≤ 1 / 2 + (1 - x)⁻¹ ^ 2 := by
  rw [abs_le]
  have h1 : -(1 / 2 : ℝ) ≤ (softGenPolyNum N).eval x := softGenPolyNum_eval_ge hN x
  have h2 : (softGenPolyNum N).eval x ≤ (1 - x)⁻¹ ^ 2 :=
    (softGenPolyNum_eval_le_denom hN x).trans (softGenPolyDenom_eval_le hx hN)
  have hsq : 0 ≤ (1 - x)⁻¹ ^ 2 := sq_nonneg _
  constructor <;> linarith

/-- Pointwise convergence $\Omega_*^N(x) \to (1 - x)^{-2}$ for `|x| < 1`
(`\label{eq:polyconvergence}`, line 725). -/
theorem tendsto_softGenPolyDenom_eval {x : ℝ} (hx : |x| < 1) :
    Tendsto (fun N ↦ (softGenPolyDenom N).eval x) atTop (𝓝 ((1 - x)⁻¹ ^ 2)) := by
  have hx2 : |x ^ 2| < 1 := by
    rw [abs_pow]; have := abs_nonneg x; nlinarith
  have hhas := hasSum_succ_mul_pow hx2
  have hlim : Tendsto (fun N ↦ (1 + x) ^ 2 *
      ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * (x ^ 2) ^ j) atTop
      (𝓝 ((1 + x) ^ 2 * (1 - x ^ 2)⁻¹ ^ 2)) :=
    hhas.tendsto_sum_nat.const_mul _
  have h1x : 1 - x ≠ 0 := by linarith [(abs_lt.mp hx).2]
  have h1px : 1 + x ≠ 0 := by linarith [(abs_lt.mp hx).1]
  have hval : (1 + x) ^ 2 * (1 - x ^ 2)⁻¹ ^ 2 = (1 - x)⁻¹ ^ 2 := by
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
    field_simp [h1x, h1px]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [softGenPolyDenom_eval_eq hN]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_mul]

/-- Pointwise convergence $\Omega^N(x) \to (1 - x)^{-2} - (1 - x)^{-1}$ for `|x| < 1`
(`\label{eq:polyconvergence}`, line 725). -/
theorem tendsto_softGenPolyNum_eval {x : ℝ} (hx : |x| < 1) :
    Tendsto (fun N ↦ (softGenPolyNum N).eval x) atTop (𝓝 ((1 - x)⁻¹ ^ 2 - (1 - x)⁻¹)) := by
  have hx2 : |x ^ 2| < 1 := by
    rw [abs_pow]; have := abs_nonneg x; nlinarith
  have h1 : HasSum (fun j : ℕ ↦ (j : ℝ) * (x ^ 2) ^ j) (x ^ 2 / (1 - x ^ 2) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs] using hx2)
  have h2 : HasSum (fun j : ℕ ↦ (x ^ 2) ^ j) (1 - x ^ 2)⁻¹ :=
    hasSum_geometric_of_abs_lt_one hx2
  have hcomb : HasSum (fun j : ℕ ↦ (2 * (j : ℝ) + 1) * (x ^ 2) ^ j)
      (2 * (x ^ 2 / (1 - x ^ 2) ^ 2) + (1 - x ^ 2)⁻¹) := by
    simpa only [add_mul, one_mul, mul_assoc] using (h1.mul_left 2).add h2
  have hlim := (hcomb.tendsto_sum_nat.const_mul ((1 / 2 : ℝ) * (1 + x) ^ 2)).const_add
    (-(1 / 2 : ℝ))
  have h1x : 1 - x ≠ 0 := by linarith [(abs_lt.mp hx).2]
  have h1px : 1 + x ≠ 0 := by linarith [(abs_lt.mp hx).1]
  have hval : -(1 / 2 : ℝ) + (1 / 2 : ℝ) * (1 + x) ^ 2 *
      (2 * (x ^ 2 / (1 - x ^ 2) ^ 2) + (1 - x ^ 2)⁻¹) = (1 - x)⁻¹ ^ 2 - (1 - x)⁻¹ := by
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
    field_simp [h1x, h1px]
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [softGenPolyNum_eval_eq hN]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_mul]

end SoftWindowing

/-! ### 3. Hard Windowing Functions (`\label{sec:hardwindow}`, `\label{eq:hardtruncwindows}`) -/

section HardWindowing

/-- Hard truncation window $\omega^N(k)$ (`\label{eq:hardtruncwindows}`, lines 820–823). -/
def hardWindowNum (N k : ℕ) : ℝ :=
  if k ≤ 2 * N then (k : ℝ) else 0

lemma hardWindowNum_def (N k : ℕ) :
    hardWindowNum N k = if k ≤ 2 * N then (k : ℝ) else 0 := rfl

/-- Hard truncation denominator window $\omega_*^N(k)$
(`\label{eq:hardtruncwindows}`, lines 824–827). -/
def hardWindowDenom (N k : ℕ) : ℝ :=
  if k ≤ 2 * N then (k : ℝ) + 1 else 0

lemma hardWindowDenom_def (N k : ℕ) :
    hardWindowDenom N k = if k ≤ 2 * N then (k : ℝ) + 1 else 0 := rfl

/-- Hard generating numerator polynomial $\sum_{k = 0}^{2N} k x^k$. -/
def hardGenPolyNum (N : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (2 * N + 1), C (hardWindowNum N k) * X ^ k

lemma hardGenPolyNum_def (N : ℕ) :
    hardGenPolyNum N = ∑ k ∈ Finset.range (2 * N + 1), C (hardWindowNum N k) * X ^ k := rfl

/-- Hard generating denominator polynomial $\sum_{k = 0}^{2N} (k + 1) x^k$. -/
def hardGenPolyDenom (N : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (2 * N + 1), C (hardWindowDenom N k) * X ^ k

lemma hardGenPolyDenom_def (N : ℕ) :
    hardGenPolyDenom N = ∑ k ∈ Finset.range (2 * N + 1), C (hardWindowDenom N k) * X ^ k := rfl

lemma hardGenPolyNum_eval (N : ℕ) (x : ℝ) :
    (hardGenPolyNum N).eval x = ∑ k ∈ Finset.range (2 * N + 1), (k : ℝ) * x ^ k := by
  rw [hardGenPolyNum_def, ← coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ 2 * N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp [coe_evalRingHom, hardWindowNum_def, hle]

lemma hardGenPolyDenom_eval (N : ℕ) (x : ℝ) :
    (hardGenPolyDenom N).eval x = ∑ k ∈ Finset.range (2 * N + 1), ((k : ℝ) + 1) * x ^ k := by
  rw [hardGenPolyDenom_def, ← coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ 2 * N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp [coe_evalRingHom, hardWindowDenom_def, hle]

/-- Pointwise convergence of the hard-windowed denominator polynomial on `(-1, 1)`. -/
theorem tendsto_hardGenPolyDenom_eval {x : ℝ} (hx : |x| < 1) :
    Tendsto (fun N ↦ (hardGenPolyDenom N).eval x) atTop (𝓝 ((1 - x)⁻¹ ^ 2)) := by
  simp_rw [hardGenPolyDenom_eval]
  have hsub : Tendsto (fun N : ℕ ↦ 2 * N + 1) atTop atTop :=
    tendsto_atTop_mono (fun N ↦ by omega : ∀ N, N ≤ 2 * N + 1) tendsto_id
  exact (hasSum_succ_mul_pow hx).tendsto_sum_nat.comp hsub

/-- Pointwise convergence of the hard-windowed numerator polynomial on `(-1, 1)`. -/
theorem tendsto_hardGenPolyNum_eval {x : ℝ} (hx : |x| < 1) :
    Tendsto (fun N ↦ (hardGenPolyNum N).eval x) atTop (𝓝 ((1 - x)⁻¹ ^ 2 - (1 - x)⁻¹)) := by
  simp_rw [hardGenPolyNum_eval]
  have hhas : HasSum (fun k : ℕ ↦ (k : ℝ) * x ^ k) ((1 - x)⁻¹ ^ 2 - (1 - x)⁻¹) := by
    have h1 : HasSum (fun k : ℕ ↦ (k : ℝ) * x ^ k) (x / (1 - x) ^ 2) :=
      hasSum_coe_mul_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs] using hx)
    have h1x : 1 - x ≠ 0 := by linarith [(abs_lt.mp hx).2]
    have heq : x / (1 - x) ^ 2 = (1 - x)⁻¹ ^ 2 - (1 - x)⁻¹ := by field_simp [h1x]; ring
    rwa [heq] at h1
  have hsub : Tendsto (fun N ↦ 2 * N + 1) atTop atTop :=
    tendsto_atTop_mono (fun N ↦ by omega : ∀ N, N ≤ 2 * N + 1) tendsto_id
  exact hhas.tendsto_sum_nat.comp hsub

/-- One-sided dominated bound for the hard-windowed denominator on `[-r, 1)` (`r < 1`):
`|(hardGenPolyDenom N).eval x| ≤ (1 - r)⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2`. -/
lemma abs_hardGenPolyDenom_eval_le {r x : ℝ} (hr1 : r < 1)
    (hx_lo : -r ≤ x) (hx_hi : x < 1) (N : ℕ) :
    |(hardGenPolyDenom N).eval x| ≤ (1 - r)⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2 := by
  rw [hardGenPolyDenom_eval]
  have hle_abs : |∑ k ∈ Finset.range (2 * N + 1), ((k : ℝ) + 1) * x ^ k| ≤
      ∑ k ∈ Finset.range (2 * N + 1), ((k : ℝ) + 1) * |x| ^ k := by
    calc |∑ k ∈ Finset.range (2 * N + 1), ((k : ℝ) + 1) * x ^ k|
        ≤ ∑ k ∈ Finset.range (2 * N + 1), |((k : ℝ) + 1) * x ^ k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range (2 * N + 1), ((k : ℝ) + 1) * |x| ^ k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (by positivity), abs_pow]
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith, hx_hi⟩
  have hhas := hasSum_succ_mul_pow (by rwa [abs_abs] : |(|x|)| < 1)
  have hsum : ∑ k ∈ Finset.range (2 * N + 1), ((k : ℝ) + 1) * |x| ^ k ≤ (1 - |x|)⁻¹ ^ 2 := by
    rw [← hhas.tsum_eq]
    exact hhas.summable.sum_le_tsum (Finset.range (2 * N + 1))
      (fun k _ ↦ mul_nonneg (by positivity) (pow_nonneg (abs_nonneg x) k))
  have hbound : (1 - |x|)⁻¹ ^ 2 ≤ (1 - r)⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2 := by
    rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0]
      linarith [sq_nonneg (1 - r)⁻¹]
    · rw [abs_of_nonpos hx0]
      have h1 : 1 - r ≤ 1 - (-x) := by linarith
      have h2 : (1 - (-x))⁻¹ ≤ (1 - r)⁻¹ :=
        inv_anti₀ (by linarith) h1
      have h3 : (1 - (-x))⁻¹ ^ 2 ≤ (1 - r)⁻¹ ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) h2 2
      linarith [sq_nonneg (1 - x)⁻¹]
  exact (hle_abs.trans hsum).trans hbound

/-- One-sided dominated bound for the hard-windowed numerator on `[-r, 1)` (`r < 1`):
`|(hardGenPolyNum N).eval x| ≤ (1 - r)⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2`. -/
lemma abs_hardGenPolyNum_eval_le {r x : ℝ} (hr1 : r < 1)
    (hx_lo : -r ≤ x) (hx_hi : x < 1) (N : ℕ) :
    |(hardGenPolyNum N).eval x| ≤ (1 - r)⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2 := by
  rw [hardGenPolyNum_eval]
  have hle_abs : |∑ k ∈ Finset.range (2 * N + 1), (k : ℝ) * x ^ k| ≤
      ∑ k ∈ Finset.range (2 * N + 1), ((k : ℝ) + 1) * |x| ^ k := by
    calc |∑ k ∈ Finset.range (2 * N + 1), (k : ℝ) * x ^ k|
        ≤ ∑ k ∈ Finset.range (2 * N + 1), |(k : ℝ) * x ^ k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (2 * N + 1), ((k : ℝ) + 1) * |x| ^ k := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_pow]
            exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (abs_nonneg x) k)
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith, hx_hi⟩
  have hhas := hasSum_succ_mul_pow (by rwa [abs_abs] : |(|x|)| < 1)
  have hsum : ∑ k ∈ Finset.range (2 * N + 1), ((k : ℝ) + 1) * |x| ^ k ≤ (1 - |x|)⁻¹ ^ 2 := by
    rw [← hhas.tsum_eq]
    exact hhas.summable.sum_le_tsum (Finset.range (2 * N + 1))
      (fun k _ ↦ mul_nonneg (by positivity) (pow_nonneg (abs_nonneg x) k))
  have hbound : (1 - |x|)⁻¹ ^ 2 ≤ (1 - r)⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2 := by
    rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0]
      linarith [sq_nonneg (1 - r)⁻¹]
    · rw [abs_of_nonpos hx0]
      have h1 : 1 - r ≤ 1 - (-x) := by linarith
      have h2 : (1 - (-x))⁻¹ ≤ (1 - r)⁻¹ :=
        inv_anti₀ (by linarith) h1
      have h3 : (1 - (-x))⁻¹ ^ 2 ≤ (1 - r)⁻¹ ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) h2 2
      linarith [sq_nonneg (1 - x)⁻¹]
  exact (hle_abs.trans hsum).trans hbound

end HardWindowing

end Papers.arxiv_2010_09656
