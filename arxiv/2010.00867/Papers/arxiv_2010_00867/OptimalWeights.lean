module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Francesc Aràndiga, Dionisio F. Yáñez, "General adaptive rational interpolation with maximum
   order close to discontinuities", arXiv:2010.00867 (v1), https://arxiv.org/abs/2010.00867, DOI:
   https://doi.org/10.1016/j.amc.2021.126795. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2010_00867.StencilInterpolation

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Optimal WENO Weights and Smooth-Zone Accuracy

Exact Aitken–Neville path-product construction of the `(a, b)`-optimal weights, their recurrence
and uniqueness, the closed-form centered binomial weights, smooth-zone convergence rates for WENO
interpolants, explicit binomial formulas and symmetries for the step-`l` weights, and
counterexamples to printed statement discrepancies in F. Aràndiga and D. F. Yáñez, *General
adaptive rational interpolation with maximum order close to discontinuities* (`arXiv:2010.00867v1`).

## Main declarations

* `Papers.arxiv_2010_00867.mem_stencilIndex_sub_one_and_self_iff`,
  `Papers.arxiv_2010_00867.stencilIndex_subset_iff`: characterization of `(r + 1)`-point
  sub-stencils containing the central interface nodes `j - 1` and `j`, and inclusion inside
  `S_b^a`.
* `Papers.arxiv_2010_00867.optimalWeight`, `Papers.arxiv_2010_00867.optimalWeight_def`,
  `Papers.arxiv_2010_00867.optimalWeight_aitken`,
  `Papers.arxiv_2010_00867.stencilPoly_eval_midpoint_eq_sum_optimalWeight_Icc`,
  `Papers.arxiv_2010_00867.stencilPoly_eval_midpoint_eq_sum_optimalWeight`,
  `Papers.arxiv_2010_00867.wenoApprox_optimalWeight`,
  `Papers.arxiv_2010_00867.eq_optimalWeight_of_eval_midpoint`: explicit Aitken–Neville path-product
  definition of the `(a, b)`-optimal weights `C_{b, k}^a`, positivity on the shifted support
  `[b - (a - r), b]`, Aitken–Neville recurrence, polynomial midpoint decomposition, partition of
  unity, and uniqueness over `C^∞` test functions.
* `Papers.arxiv_2010_00867.optimalWeight_centered_eq`,
  `Papers.arxiv_2010_00867.wenoApprox_smooth_error_isBigO`,
  `Papers.arxiv_2010_00867.wenoApprox_smooth_maxOrder_isBigO`: closed-form centered binomial
  formula `C_{r-1, k}^{2r-1} = 2^{-(2r-1)} * choose (2r) (2k + 1)` and `O(h^{r+m+1})` smooth-zone
  error bounds (reaching `O(h^{2r})` at `m = r - 1`).
* `Papers.arxiv_2010_00867.optimalWeight_sub_one_eq`,
  `Papers.arxiv_2010_00867.optimalWeight_self_step_eq`,
  `Papers.arxiv_2010_00867.optimalWeight_reflect`,
  `Papers.arxiv_2010_00867.optimalWeight_sub_one_symm`: explicit binomial expressions for
  `(r + l - 1, l - 1)`- and `(r + l - 1, l)`-optimal weights, specializations at `l = 2` and
  `l = r - 1`, general reflection symmetry, and explicit `r = 3, 4` rational values.
* `Papers.arxiv_2010_00867.not_exists_unshifted_optimalWeight_r3_a4_b2`,
  `Papers.arxiv_2010_00867.printedCenteredLinearWeight_sum_ne_one`,
  `Papers.arxiv_2010_00867.printedAitkenStep_r3_xi2_ne`,
  `Papers.arxiv_2010_00867.sum_optimalWeight_r3_a5_b3_ne_one`: counterexamples demonstrating the
  shifted-index support of `(a, b)`-optimal weights, the resolution-level denominator typo in the
  centered linear weights, the left-endpoint numerator typo in Eq. (22), and the `l ≤ r - 1`
  boundary guard for `b = l` in Theorem 4.1.

## Source correspondence

* Section 2, line 211 (characterization of sub-stencils containing `x_{j-1}` and `x_j`):
  `Papers.arxiv_2010_00867.mem_stencilIndex_sub_one_and_self_iff`.
* Section 2, Proposition 2.1, lines 220–225 (centered `(2r)`-point optimal weights):
  `Papers.arxiv_2010_00867.optimalWeight_centered_eq`.
* Section 2, Eq. (7), lines 226–234 (smooth-zone WENO order `O(h^{r+m+1})`):
  `Papers.arxiv_2010_00867.wenoApprox_smooth_error_isBigO`,
  `Papers.arxiv_2010_00867.wenoApprox_smooth_maxOrder_isBigO`.
* Section 3.1, Definition 3.1, lines 445–462 (`(a, b)`-optimal weights and `r = 3` values):
  `Papers.arxiv_2010_00867.stencilIndex_subset_iff`, `Papers.arxiv_2010_00867.optimalWeight`,
  `Papers.arxiv_2010_00867.stencilPoly_eval_midpoint_eq_sum_optimalWeight_Icc`,
  `Papers.arxiv_2010_00867.eq_optimalWeight_of_eval_midpoint`, and `r = 3` rational values.
* Section 4, Theorem 4.1, lines 693–747 (explicit binomial formulas at `b = l - 1, l`,
  specializations at `l = 2` and `l = r - 1`):
  `Papers.arxiv_2010_00867.optimalWeight_sub_one_eq`,
  `Papers.arxiv_2010_00867.optimalWeight_self_step_eq`,
  `Papers.arxiv_2010_00867.optimalWeight_step_two_sub_one`,
  `Papers.arxiv_2010_00867.optimalWeight_step_two_self`,
  `Papers.arxiv_2010_00867.optimalWeight_sub_one_pred`,
  `Papers.arxiv_2010_00867.optimalWeight_self_step_pred`.
* Section 4, Proposition 4.2, lines 750–755 (weight reflection symmetry):
  `Papers.arxiv_2010_00867.optimalWeight_reflect`,
  `Papers.arxiv_2010_00867.optimalWeight_sub_one_symm`.
* Section 4.1, lines 1010–1021 (explicit optimal weights for `r = 4`):
  `r = 4` rational identities.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full details on source conventions and printed-text
discrepancies:

* In Section 3.1, Definition 3.1 (line 448), the optimal-weight decomposition for `(a, b)` writes
  the unshifted range `k = 0, …, a - r`; for `b > a - r` the supported sub-stencils are
  `k = b - (a - r), …, b` (as written for `p_2^4` on line 459). Verified for `(r, a, b) = (3, 4, 2)`
  in `Papers.arxiv_2010_00867.not_exists_unshifted_optimalWeight_r3_a4_b2` and proved in general in
  `Papers.arxiv_2010_00867.stencilPoly_eval_midpoint_eq_sum_optimalWeight_Icc`.
* In Section 2, line 194 (unnumbered display after Eq. (2)), the product denominator prints
  `i - j` instead of `\xi - j`; `Papers.arxiv_2010_00867.printedCenteredLinearWeight_sum_ne_one`
  shows that this fails constant reproduction for `r = 1`.
* In Section 4, Theorem 4.1 / Eq. (21) (lines 693–703), the `b = l` branch requires `l ≤ r - 1`
  (matching Definition 3.1's `b ≤ r - 1`; at `r = l = 3` the weights over `k < 3` sum to
  `77 / 80 ≠ 1`, verified in `Papers.arxiv_2010_00867.sum_optimalWeight_r3_a5_b3_ne_one`), and the
  `b = l - 1` branch requires `k < r` to avoid `0 / 0` at `l = k = r`.
* In Section 4, Eq. (22) (line 716 in the proof of Theorem 4.1), the second Aitken–Neville
  numerator prints `x_{j-1/2} - x_{j-r}` instead of `x_{j-1/2} - x_{j-r+\xi-1}`;
  `Papers.arxiv_2010_00867.printedAitkenStep_r3_xi2_ne` shows this yields `5 / 4 ≠ 1` for
  `r = 3, ξ = 2` on constant functions.
* In Section 4.1, line 1021, `\mathbb{O}^4` prints fourth subscript `C_{3,4}^7` instead of
  `C_{3,3}^7`; the fourth entry of `\mathbb{O}^4` is `C_{3,3}^7 = 1 / 16` (whereas
  `optimalWeight 4 7 3 4 = 0`).
-/

public section

open scoped Nat Topology

namespace Papers.arxiv_2010_00867

/-! ### 1. Sub-Stencil Characterizations -/

section SubStencil

/-- For any `r k : ℕ`, the `(r + 1)`-point stencil `S_k^r` contains both central interface nodes
`j - 1` and `j` if and only if `k < r`. -/
theorem mem_stencilIndex_sub_one_and_self_iff {j : ℤ} {r k : ℕ} :
    j - 1 ∈ stencilIndex j r k ∧ j ∈ stencilIndex j r k ↔ k < r := by
  simp only [mem_stencilIndex]
  omega

/-- For `r ≤ a`, the `(r + 1)`-point sub-stencil `S_k^r` is contained in `S_b^a` if and only if
`b ≤ a - r + k` and `k ≤ b`. -/
theorem stencilIndex_subset_iff {j : ℤ} {r a b k : ℕ} (hra : r ≤ a) :
    stencilIndex j r k ⊆ stencilIndex j a b ↔ b ≤ a - r + k ∧ k ≤ b := by
  constructor
  · intro hsub
    have hL := hsub (mem_stencilIndex.mpr ⟨le_rfl, by omega⟩)
    have hR := hsub (mem_stencilIndex.mpr ⟨by omega, le_rfl⟩)
    rw [mem_stencilIndex] at hL hR
    omega
  · rintro ⟨h1, h2⟩
    exact stencilIndex_subset_stencilIndex h2 (by omega)

/-- When `r ≤ a` and `a - r ≤ b`, `S_k^r ⊆ S_b^a` holds if and only if `k ∈ [b - (a - r), b]`. -/
theorem stencilIndex_subset_iff_Icc {j : ℤ} {r a b k : ℕ} (hra : r ≤ a) (harb : a - r ≤ b) :
    stencilIndex j r k ⊆ stencilIndex j a b ↔ b - (a - r) ≤ k ∧ k ≤ b := by
  rw [stencilIndex_subset_iff hra]
  omega

end SubStencil

/-! ### 2. `(a, b)`-Optimal Weights and Aitken–Neville Decomposition -/

section OptimalWeights

/-- The `(a, b)`-optimal weight `C_{b, k}^a` for the `(r + 1)`-point sub-stencil `S_k^r` in the
Aitken–Neville midpoint expansion of `p_b^a(x_{j - 1/2})`. -/
@[expose]
noncomputable def optimalWeight (r a b k : ℕ) : ℝ :=
  if r ≤ a ∧ k ≤ b ∧ b ≤ a - r + k ∧ k < r then
    ((a - r).choose (b - k) : ℝ) *
      ((∏ u ∈ Finset.Ico (k + 1) (b + 1), (2 * (u : ℝ) + 1)) *
        (∏ v ∈ Finset.Ico (r - k) (a - b), (2 * (v : ℝ) + 1))) /
      ((2 : ℝ) ^ (a - r) * ∏ w ∈ Finset.Ico (r + 1) (a + 1), (w : ℝ))
  else 0

theorem optimalWeight_def (r a b k : ℕ) :
    optimalWeight r a b k =
      if r ≤ a ∧ k ≤ b ∧ b ≤ a - r + k ∧ k < r then
        ((a - r).choose (b - k) : ℝ) *
          ((∏ u ∈ Finset.Ico (k + 1) (b + 1), (2 * (u : ℝ) + 1)) *
            (∏ v ∈ Finset.Ico (r - k) (a - b), (2 * (v : ℝ) + 1))) /
          ((2 : ℝ) ^ (a - r) * ∏ w ∈ Finset.Ico (r + 1) (a + 1), (w : ℝ))
      else 0 := rfl

private lemma optimalWeight_eq_of_cond {r a b k : ℕ}
    (h : r ≤ a ∧ k ≤ b ∧ b ≤ a - r + k ∧ k < r) :
    optimalWeight r a b k =
      ((a - r).choose (b - k) : ℝ) *
        ((∏ u ∈ Finset.Ico (k + 1) (b + 1), (2 * (u : ℝ) + 1)) *
          (∏ v ∈ Finset.Ico (r - k) (a - b), (2 * (v : ℝ) + 1))) /
        ((2 : ℝ) ^ (a - r) * ∏ w ∈ Finset.Ico (r + 1) (a + 1), (w : ℝ)) := by
  rw [optimalWeight_def, ite_eq_left_iff]
  exact fun hn ↦ absurd h hn

private lemma optimalWeight_eq_zero_of_not {r a b k : ℕ}
    (h : ¬(r ≤ a ∧ k ≤ b ∧ b ≤ a - r + k ∧ k < r)) :
    optimalWeight r a b k = 0 := by
  rw [optimalWeight_def, ite_eq_right_iff]
  exact fun hp ↦ absurd hp h

theorem optimalWeight_eq_zero_of_lt {r a b k : ℕ} (hk : b > a - r + k) :
    optimalWeight r a b k = 0 :=
  optimalWeight_eq_zero_of_not (by omega)

theorem optimalWeight_eq_zero_of_gt {r a b k : ℕ} (hk : b < k) :
    optimalWeight r a b k = 0 :=
  optimalWeight_eq_zero_of_not (by omega)

theorem optimalWeight_eq_zero_of_ge {r a b k : ℕ} (hk : r ≤ k) :
    optimalWeight r a b k = 0 :=
  optimalWeight_eq_zero_of_not (by omega)

theorem optimalWeight_eq_zero_of_lt_left {r a b k : ℕ} (harb : a - r ≤ b) (hk : k < b - (a - r)) :
    optimalWeight r a b k = 0 :=
  optimalWeight_eq_zero_of_lt (by omega)

/-- Every `(a, b)`-optimal weight `optimalWeight r a b k` is nonnegative. -/
theorem optimalWeight_nonneg (r a b k : ℕ) : 0 ≤ optimalWeight r a b k := by
  rw [optimalWeight_def]
  split_ifs
  · have h1 : (0 : ℝ) ≤ ∏ u ∈ Finset.Ico (k + 1) (b + 1), (2 * (u : ℝ) + 1) :=
      Finset.prod_nonneg fun u _ ↦ by positivity
    have h2 : (0 : ℝ) ≤ ∏ v ∈ Finset.Ico (r - k) (a - b), (2 * (v : ℝ) + 1) :=
      Finset.prod_nonneg fun v _ ↦ by positivity
    have h3 : (0 : ℝ) ≤ ∏ w ∈ Finset.Ico (r + 1) (a + 1), (w : ℝ) :=
      Finset.prod_nonneg fun w _ ↦ Nat.cast_nonneg w
    positivity
  · exact le_rfl

/-- Inside the shifted support `k ∈ [b - (a - r), b]` with `b ≤ r - 1`, `optimalWeight r a b k`
is strictly positive. -/
theorem optimalWeight_pos {r a b k : ℕ} (hr : 1 ≤ r) (hra : r ≤ a) (harb : a - r ≤ b)
    (hbr : b ≤ r - 1) (hk₁ : b - (a - r) ≤ k) (hk₂ : k ≤ b) :
    0 < optimalWeight r a b k := by
  have hcond_pos : r ≤ a ∧ k ≤ b ∧ b ≤ a - r + k ∧ k < r := ⟨hra, hk₂, by omega, by omega⟩
  rw [optimalWeight_eq_of_cond hcond_pos]
  have hle_choose : b - k ≤ a - r := by omega
  have hch_pos : 0 < (a - r).choose (b - k) := Nat.choose_pos hle_choose
  have hch : 0 < ((a - r).choose (b - k) : ℝ) := Nat.cast_pos.mpr hch_pos
  have h1 : 0 < ∏ u ∈ Finset.Ico (k + 1) (b + 1), (2 * (u : ℝ) + 1) :=
    Finset.prod_pos fun u _ ↦ by positivity
  have h2 : 0 < ∏ v ∈ Finset.Ico (r - k) (a - b), (2 * (v : ℝ) + 1) :=
    Finset.prod_pos fun v _ ↦ by positivity
  have h3 : 0 < ∏ w ∈ Finset.Ico (r + 1) (a + 1), (w : ℝ) :=
    Finset.prod_pos fun w hw ↦ by rw [Finset.mem_Ico] at hw; exact_mod_cast (by omega : 0 < w)
  positivity

/-- Base case `a = r`: `optimalWeight r r b k = 1` if `k = b` and `b < r`, and `0` otherwise. -/
theorem optimalWeight_self (r b k : ℕ) :
    optimalWeight r r b k = if k = b ∧ b < r then 1 else 0 := by
  by_cases h : k = b ∧ b < r
  · rcases h with ⟨rfl, hkr⟩
    rw [optimalWeight_eq_of_cond ⟨le_rfl, le_rfl, by omega, hkr⟩,
      ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨rfl, hkr⟩ hn)]
    simp
  · rw [optimalWeight_eq_zero_of_not (by omega), ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]

private lemma odd_prod_Ico_succ_top {m n : ℕ} (hmn : m ≤ n) :
    (∏ u ∈ Finset.Ico m (n + 1), (2 * (u : ℝ) + 1)) =
      (2 * (n : ℝ) + 1) * ∏ u ∈ Finset.Ico m n, (2 * (u : ℝ) + 1) := by
  rw [Finset.prod_Ico_succ_top hmn, mul_comm]

private lemma nat_prod_Ico_succ_top {r a : ℕ} (hra : r ≤ a) :
    (∏ w ∈ Finset.Ico (r + 1) (a + 2), (w : ℝ)) =
      ((a + 1 : ℕ) : ℝ) * ∏ w ∈ Finset.Ico (r + 1) (a + 1), (w : ℝ) := by
  rw [Finset.prod_Ico_succ_top (by omega), mul_comm]

/-- Aitken–Neville weight recurrence for `optimalWeight`: for `r + 1 ≤ a`, `a - r ≤ b ≤ r - 1`,
and every `k : ℕ`, `C_{b, k}^a` is the affine combination of `C_{b-1, k}^{a-1}` and
`C_{b, k}^{a-1}` with Aitken–Neville midpoint coefficients. -/
theorem optimalWeight_aitken {r a b : ℕ} (hra : r + 1 ≤ a) (harb : a - r ≤ b)
    (hbr : b ≤ r - 1) (k : ℕ) :
    optimalWeight r a b k =
      ((2 * (b : ℝ) + 1) / (2 * (a : ℝ))) * optimalWeight r (a - 1) (b - 1) k +
      ((2 * (a : ℝ) - 2 * (b : ℝ) - 1) / (2 * (a : ℝ))) * optimalWeight r (a - 1) b k := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le hra
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ b)
  have ha_pos : (0 : ℝ) < (r + 1 + a' : ℕ) := by positivity
  by_cases hkr : r ≤ k
  · rw [optimalWeight_eq_zero_of_ge hkr, optimalWeight_eq_zero_of_ge hkr,
      optimalWeight_eq_zero_of_ge hkr, mul_zero, mul_zero, add_zero]
  · by_cases hkb : 1 + b' < k
    · rw [optimalWeight_eq_zero_of_gt hkb, optimalWeight_eq_zero_of_gt (by omega),
        optimalWeight_eq_zero_of_gt hkb, mul_zero, mul_zero, add_zero]
    · by_cases hkl : k < (1 + b') - (a' + 1)
      · rw [optimalWeight_eq_zero_of_lt (by omega), optimalWeight_eq_zero_of_lt (by omega),
          optimalWeight_eq_zero_of_lt (by omega), mul_zero, mul_zero, add_zero]
      · have hL : r ≤ r + 1 + a' ∧ k ≤ 1 + b' ∧ 1 + b' ≤ (r + 1 + a') - r + k ∧ k < r :=
          ⟨by omega, by omega, by omega, by omega⟩
        have hden_rec :
            (2 : ℝ) ^ (r + 1 + a' - r) *
                ∏ w ∈ Finset.Ico (r + 1) (r + 1 + a' + 1), (w : ℝ) =
              (2 * ((r + 1 + a' : ℕ) : ℝ)) *
                ((2 : ℝ) ^ a' * ∏ w ∈ Finset.Ico (r + 1) (r + a' + 1), (w : ℝ)) := by
          have hprod := nat_prod_Ico_succ_top (r := r) (a := r + a') (by omega)
          rw [show r + 1 + a' + 1 = r + a' + 2 from by omega, hprod,
            show r + 1 + a' - r = a' + 1 from by omega, pow_succ,
            show ((r + a' + 1 : ℕ) : ℝ) = ((r + 1 + a' : ℕ) : ℝ) from by
              exact_mod_cast (by omega : r + a' + 1 = r + 1 + a')]
          ring
        have hden_ne : (2 : ℝ) ^ a' * ∏ w ∈ Finset.Ico (r + 1) (r + a' + 1), (w : ℝ) ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ two_ne_zero) (ne_of_gt (Finset.prod_pos fun w hw ↦ by
            rw [Finset.mem_Ico] at hw; exact_mod_cast (by omega : 0 < w)))
        have hcoeff :
            (2 * ((r + 1 + a' : ℕ) : ℝ) - 2 * ((1 + b' : ℕ) : ℝ) - 1) =
              2 * ((r + a' - (1 + b') : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub (by omega : 1 + b' ≤ r + a')]; push_cast; ring
        have harb' : a' + 1 ≤ 1 + b' := by omega
        have hkr' : k < r := by omega
        have hU_L : k + 1 ≤ 1 + b' →
            ∏ u ∈ Finset.Ico (k + 1) (1 + b' + 1), (2 * (u : ℝ) + 1) =
              (2 * ((1 + b' : ℕ) : ℝ) + 1) *
                ∏ u ∈ Finset.Ico (k + 1) (b' + 1), (2 * (u : ℝ) + 1) := by
          intro hk_le
          rw [show 1 + b' + 1 = (1 + b') + 1 from rfl, odd_prod_Ico_succ_top hk_le,
            show Finset.Ico (k + 1) (1 + b') = Finset.Ico (k + 1) (b' + 1) from
              congrArg (Finset.Ico (k + 1)) (by omega)]
        rcases eq_or_lt_of_le (by omega : k ≤ 1 + b') with hk_eq | hk_lt
        · subst hk_eq
          rw [optimalWeight_eq_of_cond hL, optimalWeight_eq_zero_of_gt (by omega), mul_zero,
            zero_add, show r + 1 + a' - 1 = r + a' from by omega,
            optimalWeight_eq_of_cond ⟨by omega, le_rfl, by omega, hkr'⟩]
          have htop :
              ∏ v ∈ Finset.Ico (r - (1 + b')) (r + 1 + a' - (1 + b')), (2 * (v : ℝ) + 1) =
                (2 * ((r + a' - (1 + b') : ℕ) : ℝ) + 1) *
                  ∏ v ∈ Finset.Ico (r - (1 + b')) (r + a' - (1 + b')), (2 * (v : ℝ) + 1) := by
            rw [show r + 1 + a' - (1 + b') = (r + a' - (1 + b')) + 1 from by omega,
              odd_prod_Ico_succ_top (by omega)]
          simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, Finset.Ico_self,
            Finset.prod_empty, one_mul, show r + a' - r = a' from by omega]
          rw [htop, hden_rec, ← hcoeff]
          field_simp [ha_pos.ne', hden_ne]
        · rcases eq_or_lt_of_le (by omega : (1 + b') - (a' + 1) ≤ k) with hk_left | hk_mid
          · have hlt2 : (r + 1 + a' - 1) - r + k < 1 + b' := by omega
            rw [optimalWeight_eq_of_cond hL, optimalWeight_eq_zero_of_lt hlt2, mul_zero,
              add_zero, show r + 1 + a' - 1 = r + a' from by omega,
              show 1 + b' - 1 = b' from by omega,
              optimalWeight_eq_of_cond ⟨by omega, by omega, by omega, hkr'⟩]
            have hp_v1 : ∏ v ∈ Finset.Ico (r - k) (r + 1 + a' - (1 + b')), (2 * (v : ℝ) + 1) = 1 :=
              Finset.prod_eq_one fun v hv ↦ by rw [Finset.mem_Ico] at hv; omega
            have hp_v2 : ∏ v ∈ Finset.Ico (r - k) (r + a' - b'), (2 * (v : ℝ) + 1) = 1 :=
              Finset.prod_eq_one fun v hv ↦ by rw [Finset.mem_Ico] at hv; omega
            rw [show 1 + b' - k = r + 1 + a' - r from by omega,
              show b' - k = r + a' - r from by omega, Nat.choose_self, Nat.choose_self,
              Nat.cast_one, one_mul, hp_v1, hp_v2, mul_one, hU_L hk_lt, hden_rec,
              show r + a' - r = a' from by omega]
            field_simp [ha_pos.ne', hden_ne]
          · rw [optimalWeight_eq_of_cond hL, show r + 1 + a' - 1 = r + a' from by omega,
              show 1 + b' - 1 = b' from by omega,
              optimalWeight_eq_of_cond ⟨by omega, by omega, by omega, by omega⟩,
              optimalWeight_eq_of_cond ⟨by omega, by omega, by omega, by omega⟩]
            have hV_R :
                ∏ v ∈ Finset.Ico (r - k) (r + 1 + a' - (1 + b')), (2 * (v : ℝ) + 1) =
                  (2 * ((r + a' - (1 + b') : ℕ) : ℝ) + 1) *
                    ∏ v ∈ Finset.Ico (r - k) (r + a' - (1 + b')), (2 * (v : ℝ) + 1) := by
              rw [show r + 1 + a' - (1 + b') = (r + a' - (1 + b')) + 1 from by omega,
                odd_prod_Ico_succ_top (by omega)]
            have hV_eq :
                ∏ v ∈ Finset.Ico (r - k) (r + a' - b'), (2 * (v : ℝ) + 1) =
                  (2 * ((r + a' - (1 + b') : ℕ) : ℝ) + 1) *
                    ∏ v ∈ Finset.Ico (r - k) (r + a' - (1 + b')), (2 * (v : ℝ) + 1) := by
              rw [show r + a' - b' = (r + a' - (1 + b')) + 1 from by omega,
                odd_prod_Ico_succ_top (by omega)]
            have hch :
                ((r + 1 + a' - r).choose (1 + b' - k) : ℝ) =
                  ((r + a' - r).choose (b' - k) : ℝ) +
                    ((r + a' - r).choose (1 + b' - k) : ℝ) := by
              rw [show r + 1 + a' - r = a' + 1 from by omega,
                show r + a' - r = a' from by omega, show 1 + b' - k = (b' - k) + 1 from by omega,
                Nat.choose_succ_succ', Nat.cast_add]
            rw [hch, hU_L hk_lt, hV_R, hV_eq, hden_rec, show r + a' - r = a' from by omega, hcoeff]
            field_simp [ha_pos.ne', hden_ne]

/-- Midpoint decomposition of `p_b^a` in terms of the shifted `(r + 1)`-point sub-stencil
polynomials `p_k^r` for `k ∈ [b - (a - r), b]`. -/
theorem stencilPoly_eval_midpoint_eq_sum_optimalWeight_Icc (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ)
    {r a b : ℕ} (hr : 1 ≤ r) (hra : r ≤ a) (harb : a - r ≤ b) (hbr : b ≤ r - 1)
    (hh : h ≠ 0) :
    (stencilPoly f x₀ h j a b).eval (gridMidpoint x₀ h j) =
      ∑ k ∈ Finset.Icc (b - (a - r)) b,
        optimalWeight r a b k * (stencilPoly f x₀ h j r k).eval (gridMidpoint x₀ h j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hra
  induction d generalizing b with
  | zero =>
    rw [Nat.add_zero, show b - (r - r) = b from by omega, Finset.Icc_self, Finset.sum_singleton,
      optimalWeight_self, ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨rfl, by omega⟩ hn), one_mul]
  | succ d ih =>
    rw [stencilPoly_eval_midpoint_aitken (by omega) (by omega) hh,
      show r + (d + 1) - 1 = r + d from by omega,
      ih (b := b - 1) (by omega) (Nat.le_add_right r d) (by omega),
      ih (b := b) hbr (Nat.le_add_right r d) (by omega), Finset.mul_sum, Finset.mul_sum]
    set c₁ : ℝ := (2 * (b : ℝ) + 1) / (2 * ((r + (d + 1) : ℕ) : ℝ))
    set c₂ : ℝ := (2 * ((r + (d + 1) : ℕ) : ℝ) - 2 * (b : ℝ) - 1) /
      (2 * ((r + (d + 1) : ℕ) : ℝ))
    set S := Finset.Icc (b - (r + (d + 1) - r)) b
    have hsum₁ :
        (∑ k ∈ Finset.Icc (b - 1 - (r + d - r)) (b - 1),
            c₁ * (optimalWeight r (r + d) (b - 1) k *
              (stencilPoly f x₀ h j r k).eval (gridMidpoint x₀ h j))) =
          ∑ k ∈ S, c₁ * (optimalWeight r (r + d) (b - 1) k *
            (stencilPoly f x₀ h j r k).eval (gridMidpoint x₀ h j)) := by
      refine Finset.sum_subset (fun k hk ↦ ?_) fun k hk hnot ↦ ?_
      · rw [Finset.mem_Icc] at hk ⊢; omega
      · rw [Finset.mem_Icc] at hk hnot
        rw [optimalWeight_eq_zero_of_gt (by omega), zero_mul, mul_zero]
    have hsum₂ :
        (∑ k ∈ Finset.Icc (b - (r + d - r)) b,
            c₂ * (optimalWeight r (r + d) b k *
              (stencilPoly f x₀ h j r k).eval (gridMidpoint x₀ h j))) =
          ∑ k ∈ S, c₂ * (optimalWeight r (r + d) b k *
            (stencilPoly f x₀ h j r k).eval (gridMidpoint x₀ h j)) := by
      refine Finset.sum_subset (fun k hk ↦ ?_) fun k hk hnot ↦ ?_
      · rw [Finset.mem_Icc] at hk ⊢; omega
      · rw [Finset.mem_Icc] at hk hnot
        rw [optimalWeight_eq_zero_of_lt_left (by omega) (by omega), zero_mul, mul_zero]
    rw [hsum₁, hsum₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrec := optimalWeight_aitken (r := r) (a := r + (d + 1)) (b := b)
      (by omega) (by omega) hbr k
    rw [show r + (d + 1) - 1 = r + d from by omega] at hrec
    rw [hrec]; ring

/-- Full-range midpoint decomposition `p_b^a(x_{j - 1/2}) = ∑_{k < r} C_{b, k}^a p_k^r(x_{j - 1/2})`
over `Finset.range r`. -/
theorem stencilPoly_eval_midpoint_eq_sum_optimalWeight (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ)
    {r a b : ℕ} (hr : 1 ≤ r) (hra : r ≤ a) (harb : a - r ≤ b) (hbr : b ≤ r - 1)
    (hh : h ≠ 0) :
    (stencilPoly f x₀ h j a b).eval (gridMidpoint x₀ h j) =
      ∑ k ∈ Finset.range r,
        optimalWeight r a b k * (stencilPoly f x₀ h j r k).eval (gridMidpoint x₀ h j) := by
  rw [stencilPoly_eval_midpoint_eq_sum_optimalWeight_Icc f x₀ h j hr hra harb hbr hh]
  refine Finset.sum_subset (fun k hk ↦ ?_) fun k hk hnot ↦ ?_
  · rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  · rw [Finset.mem_range] at hk; rw [Finset.mem_Icc] at hnot
    rcases lt_or_ge k (b - (a - r)) with hlt | hge
    · rw [optimalWeight_eq_zero_of_lt_left harb hlt, zero_mul]
    · rw [optimalWeight_eq_zero_of_gt (by omega), zero_mul]

/-- The WENO approximation evaluated with `(a, b)`-optimal weights reproduces
`p_b^a(x_{j - 1/2})` identically. -/
theorem wenoApprox_optimalWeight (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ)
    {r a b : ℕ} (hr : 1 ≤ r) (hra : r ≤ a) (harb : a - r ≤ b) (hbr : b ≤ r - 1)
    (hh : h ≠ 0) :
    wenoApprox f x₀ h j r (optimalWeight r a b) =
      (stencilPoly f x₀ h j a b).eval (gridMidpoint x₀ h j) := by
  rw [wenoApprox_def, stencilPoly_eval_midpoint_eq_sum_optimalWeight f x₀ h j hr hra harb hbr hh]

/-- Partition of unity on `Finset.Icc (b - (a - r)) b` for `(a, b)`-optimal weights. -/
theorem sum_optimalWeight_Icc {r a b : ℕ} (hr : 1 ≤ r) (hra : r ≤ a) (harb : a - r ≤ b)
    (hbr : b ≤ r - 1) :
    ∑ k ∈ Finset.Icc (b - (a - r)) b, optimalWeight r a b k = 1 := by
  have heval := stencilPoly_eval_midpoint_eq_sum_optimalWeight_Icc
    (fun _ ↦ (1 : ℝ)) 0 1 0 hr hra harb hbr one_ne_zero
  simp only [stencilPoly_const one_ne_zero 1, mul_one] at heval
  exact heval.symm

/-- Partition of unity on `Finset.range r` for `(a, b)`-optimal weights. -/
theorem sum_optimalWeight_range {r a b : ℕ} (hr : 1 ≤ r) (hra : r ≤ a) (harb : a - r ≤ b)
    (hbr : b ≤ r - 1) :
    ∑ k ∈ Finset.range r, optimalWeight r a b k = 1 := by
  have heval := wenoApprox_optimalWeight (fun _ ↦ (1 : ℝ)) 0 1 0 hr hra harb hbr one_ne_zero
  simp only [wenoApprox_def, stencilPoly_const one_ne_zero 1, mul_one] at heval
  exact heval

private lemma eval_testProd_ne_zero_self {x₀ h : ℝ} {j : ℤ} {r a b m : ℕ}
    (hh : h ≠ 0) (hra : r ≤ a) (harb : a - r ≤ b) (hm : m ∈ Finset.Icc (b - (a - r)) b) :
    (stencilPoly (fun x ↦
        ∏ u ∈ (stencilIndex j a b).erase (j + (m : ℤ) - (r : ℤ)), (x - gridNode x₀ h u))
      x₀ h j r m).eval (gridMidpoint x₀ h j) ≠ 0 := by
  rw [Finset.mem_Icc] at hm
  set p : ℤ := j + (m : ℤ) - (r : ℤ)
  set f : ℝ → ℝ := fun x ↦ ∏ u ∈ (stencilIndex j a b).erase p, (x - gridNode x₀ h u)
  have hfp_ne : f (gridNode x₀ h p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u hu ↦
    sub_ne_zero.mpr ((gridNode_injective hh).ne (Finset.mem_erase.mp hu).1.symm)
  have hpoly :
      stencilPoly f x₀ h j r m =
        Polynomial.C (f (gridNode x₀ h p)) *
          Lagrange.basis (stencilIndex j r m) (gridNode x₀ h) p := by
    rw [stencilPoly_def, Lagrange.interpolate_apply, Finset.sum_eq_single p]
    · intro s hs hsne
      have hfzero : f (gridNode x₀ h s) = 0 := Finset.prod_eq_zero
        (Finset.mem_erase.mpr ⟨hsne, (stencilIndex_subset_iff_Icc hra harb).mpr hm hs⟩) (sub_self _)
      rw [hfzero, Polynomial.C_0, zero_mul]
    · exact fun hp_abs ↦ absurd (mem_stencilIndex.mpr (by omega)) hp_abs
  rw [hpoly, Polynomial.eval_mul, Polynomial.eval_C, show p = j + ((m : ℤ) - (r : ℤ)) from by omega]
  exact mul_ne_zero (by rwa [← show p = j + ((m : ℤ) - (r : ℤ)) from by omega])
    (lagrange_basis_stencil_eval_midpoint_ne_zero hh (Finset.mem_Icc.mpr (by omega)))

/-- Uniqueness of `(a, b)`-optimal weights on `Finset.Icc (b - (a - r)) b`: any coefficients `c`
matching `p_b^a(x_{j - 1/2})` as a linear combination of `{p_k^r(x_{j - 1/2})}` over all `C^∞`
test functions equal `optimalWeight r a b`. -/
theorem eq_optimalWeight_of_eval_midpoint {x₀ h : ℝ} {j : ℤ} {r a b : ℕ} {c : ℕ → ℝ}
    (hr : 1 ≤ r) (hra : r ≤ a) (harb : a - r ≤ b) (hbr : b ≤ r - 1) (hh : h ≠ 0)
    (hc : ∀ f : ℝ → ℝ, ContDiff ℝ ⊤ f →
      (stencilPoly f x₀ h j a b).eval (gridMidpoint x₀ h j) =
        ∑ k ∈ Finset.Icc (b - (a - r)) b,
          c k * (stencilPoly f x₀ h j r k).eval (gridMidpoint x₀ h j)) :
    ∀ k ∈ Finset.Icc (b - (a - r)) b, c k = optimalWeight r a b k := by
  set lo : ℕ := b - (a - r)
  have hstrong : ∀ d : ℕ, ∀ m ∈ Finset.Icc lo b, m - lo = d → c m = optimalWeight r a b m := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro m hm hmd
      have hm' := Finset.mem_Icc.mp hm
      set p : ℤ := j + (m : ℤ) - (r : ℤ)
      set f : ℝ → ℝ := fun x ↦ ∏ u ∈ (stencilIndex j a b).erase p, (x - gridNode x₀ h u)
      have heq_c := hc f (contDiff_prod fun _ _ ↦ contDiff_id.sub contDiff_const)
      have heq_opt := stencilPoly_eval_midpoint_eq_sum_optimalWeight_Icc
        f x₀ h j hr hra harb hbr hh
      have hdiff_sum :
          ∑ k ∈ Finset.Icc lo b,
            (c k - optimalWeight r a b k) *
              (stencilPoly f x₀ h j r k).eval (gridMidpoint x₀ h j) = 0 := by
        simp only [sub_mul, Finset.sum_sub_distrib, ← heq_c]
        rw [heq_opt, sub_self]
      have hsplit :
          (∑ k ∈ Finset.Icc lo b,
              (c k - optimalWeight r a b k) *
                (stencilPoly f x₀ h j r k).eval (gridMidpoint x₀ h j)) =
            (c m - optimalWeight r a b m) *
              (stencilPoly f x₀ h j r m).eval (gridMidpoint x₀ h j) := by
        refine Finset.sum_eq_single m (fun k hk hne ↦ ?_) (fun hm_abs ↦ absurd hm hm_abs)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hk' := Finset.mem_Icc.mp hk
          rw [ih (k - lo) (by omega) k hk rfl, sub_self, zero_mul]
        · have hk' := Finset.mem_Icc.mp hk
          have hp0 : stencilPoly f x₀ h j r k = 0 := by
            rw [stencilPoly_def, Lagrange.interpolate_apply]
            refine Finset.sum_eq_zero fun s hs ↦ ?_
            have hs_ne : s ≠ p := by rw [mem_stencilIndex] at hs; omega
            have hf0 : f (gridNode x₀ h s) = 0 := Finset.prod_eq_zero
              (Finset.mem_erase.mpr ⟨hs_ne, (stencilIndex_subset_iff_Icc hra harb).mpr hk' hs⟩)
              (sub_self _)
            rw [hf0, Polynomial.C_0, zero_mul]
          rw [hp0, Polynomial.eval_zero, mul_zero]
      rw [hsplit] at hdiff_sum
      exact sub_eq_zero.mp (eq_zero_of_ne_zero_of_mul_right_eq_zero
        (eval_testProd_ne_zero_self hh hra harb hm) hdiff_sum)
  exact fun k hk ↦ hstrong (k - lo) k hk rfl

end OptimalWeights

/-! ### 3. Centered Optimal Weights and Smooth-Zone WENO Accuracy -/

section CenteredAndSmooth

/-- Factorial identity `(2 * m)! = 2 ^ m * m! * ∏ u ∈ Finset.Ico 0 m, (2 * u + 1)` over `ℝ`. -/
theorem cast_two_mul_factorial_eq_prod (m : ℕ) :
    ((2 * m)! : ℝ) = (2 : ℝ) ^ m * (m ! : ℝ) * ∏ u ∈ Finset.Ico 0 m, (2 * (u : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2m : (2 * (m + 1))! = (2 * m + 2) * (2 * m + 1) * (2 * m)! := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 from by omega, Nat.factorial_succ,
        Nat.factorial_succ, mul_assoc]
    rw [h2m, Finset.prod_Ico_succ_top (Nat.zero_le m)]
    push_cast
    rw [ih, pow_succ, Nat.factorial_succ]
    push_cast
    ring

private lemma odd_prod_Ico_eq_factorial_ratio (a b : ℕ) (hab : a ≤ b) :
    (∏ u ∈ Finset.Ico a b, (2 * (u : ℝ) + 1)) =
      ((2 * b)! : ℝ) * (a ! : ℝ) / ((2 : ℝ) ^ (b - a) * (b ! : ℝ) * ((2 * a)! : ℝ)) := by
  have hcons := Finset.prod_Ico_consecutive (fun u ↦ (2 * (u : ℝ) + 1)) (Nat.zero_le a) hab
  have hA := cast_two_mul_factorial_eq_prod a
  have hB := cast_two_mul_factorial_eq_prod b
  have hpow : (2 : ℝ) ^ b = (2 : ℝ) ^ (b - a) * (2 : ℝ) ^ a := by
    rw [← pow_add, Nat.sub_add_cancel hab]
  rw [eq_div_iff (by positivity)]
  calc
    (∏ u ∈ Finset.Ico a b, (2 * (u : ℝ) + 1)) * ((2 : ℝ) ^ (b - a) * (b ! : ℝ) * ((2 * a)! : ℝ))
        = (∏ u ∈ Finset.Ico a b, (2 * (u : ℝ) + 1)) *
            ((2 : ℝ) ^ (b - a) * (b ! : ℝ) *
              ((2 : ℝ) ^ a * (a ! : ℝ) * ∏ u ∈ Finset.Ico 0 a, (2 * (u : ℝ) + 1))) := by
          rw [← hA]
    _ = (2 : ℝ) ^ (b - a) * (2 : ℝ) ^ a * (b ! : ℝ) * (a ! : ℝ) *
          ((∏ u ∈ Finset.Ico 0 a, (2 * (u : ℝ) + 1)) *
            (∏ u ∈ Finset.Ico a b, (2 * (u : ℝ) + 1))) := by ring
    _ = ((2 : ℝ) ^ b * (b ! : ℝ) * ∏ u ∈ Finset.Ico 0 b, (2 * (u : ℝ) + 1)) * (a ! : ℝ) := by
          rw [hcons, ← hpow]; ring
    _ = ((2 * b)! : ℝ) * (a ! : ℝ) := by rw [← hB]

private lemma prod_Ico_eq_factorial_div {a b : ℕ} (hab : a ≤ b) :
    (∏ w ∈ Finset.Ico (a + 1) (b + 1), (w : ℝ)) = (b ! : ℝ) / (a ! : ℝ) := by
  have hcons := Finset.prod_Ico_consecutive (fun w : ℕ ↦ (w : ℝ))
    (Nat.succ_le_succ (Nat.zero_le a)) (Nat.succ_le_succ hab)
  have ha : (∏ w ∈ Finset.Ico 1 (a + 1), (w : ℝ)) = (a ! : ℝ) := by
    rw [← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial a]
  have hb : (∏ w ∈ Finset.Ico 1 (b + 1), (w : ℝ)) = (b ! : ℝ) := by
    rw [← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial b]
  have ha_ne : (a ! : ℝ) ≠ 0 := by positivity
  rw [ha, hb] at hcons
  rw [eq_div_iff ha_ne, mul_comm, hcons]

private lemma choose_eq_factorial_div_real {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℝ) = (n ! : ℝ) / ((k ! : ℝ) * ((n - k)! : ℝ)) := by
  have hmul : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k)! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hne : (k ! : ℝ) * ((n - k)! : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hne]
  linarith

private lemma cast_factorial_succ_of_add_eq {a b : ℕ} (h : a + 1 = b) :
    (b ! : ℝ) = (b : ℝ) * (a ! : ℝ) := by
  subst h; rw [Nat.factorial_succ]; push_cast; ring

/-- Centered `(2r)`-point optimal weights: for `1 ≤ r` and `k < r`,
`optimalWeight r (2 * r - 1) (r - 1) k = (1 / 2 ^ (2 * r - 1)) * (choose (2 * r) (2 * k + 1))`. -/
theorem optimalWeight_centered_eq {r k : ℕ} (hr : 1 ≤ r) (hk : k < r) :
    optimalWeight r (2 * r - 1) (r - 1) k =
      (1 / (2 : ℝ) ^ (2 * r - 1)) * ((2 * r).choose (2 * k + 1) : ℝ) := by
  rw [optimalWeight_eq_of_cond ⟨by omega, by omega, by omega, hk⟩,
    show (2 * r - 1) - r = r - 1 from by omega, show (2 * r - 1) - (r - 1) = r from by omega,
    show r - 1 + 1 = r from by omega, show 2 * r - 1 + 1 = 2 * r from by omega]
  have hch₁ : (((r - 1).choose (r - 1 - k) : ℕ) : ℝ) =
      ((r - 1)! : ℝ) / ((k ! : ℝ) * ((r - 1 - k)! : ℝ)) := by
    have heq := choose_eq_factorial_div_real (n := r - 1) (k := r - 1 - k) (by omega)
    rw [show r - 1 - (r - 1 - k) = k from by omega, mul_comm ((r - 1 - k)! : ℝ)] at heq
    exact heq
  have hch₂ : ((2 * r).choose (2 * k + 1) : ℝ) =
      ((2 * r)! : ℝ) / (((2 * k + 1)! : ℝ) * ((2 * (r - k - 1) + 1)! : ℝ)) := by
    have heq := choose_eq_factorial_div_real (n := 2 * r) (k := 2 * k + 1) (by omega)
    rwa [show 2 * r - (2 * k + 1) = 2 * (r - k - 1) + 1 from by omega] at heq
  have hU := odd_prod_Ico_eq_factorial_ratio (k + 1) r (by omega)
  have hV := odd_prod_Ico_eq_factorial_ratio (r - k) r (by omega)
  have hW := prod_Ico_eq_factorial_div (a := r) (b := 2 * r - 1) (by omega)
  rw [show 2 * r - 1 + 1 = 2 * r from by omega] at hW
  have h2r_fac := cast_factorial_succ_of_add_eq (by omega : 2 * r - 1 + 1 = 2 * r)
  have h2k_fac := cast_factorial_succ_of_add_eq (by omega : 2 * k + 1 + 1 = 2 * (k + 1))
  have h2rk_fac := cast_factorial_succ_of_add_eq (by omega : 2 * (r - k - 1) + 1 + 1 = 2 * (r - k))
  have hr_fac := cast_factorial_succ_of_add_eq (by omega : r - 1 + 1 = r)
  have hkp1_fac := cast_factorial_succ_of_add_eq (rfl : k + 1 = k + 1)
  have hrk_fac := cast_factorial_succ_of_add_eq (by omega : r - k - 1 + 1 = r - k)
  rw [hch₁, hch₂, hU, hV, hW, h2r_fac, h2k_fac, h2rk_fac, hkp1_fac, hrk_fac,
    show r - 1 - k = r - k - 1 from by omega]
  have hpow_2r1 : (2 : ℝ) ^ (2 * r - 1) = (2 : ℝ) ^ (r - 1) * (2 : ℝ) ^ r := by
    rw [← pow_add]; congr 1; omega
  have hpow_r : (2 : ℝ) ^ r = (2 : ℝ) ^ (r - (k + 1)) * (2 : ℝ) ^ (r - (r - k)) * 2 := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  rw [show ((2 * r : ℕ) : ℝ) = 2 * (r : ℝ) from by push_cast; ring,
    show ((2 * (k + 1) : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) from by push_cast; ring,
    show ((2 * (r - k) : ℕ) : ℝ) = 2 * ((r - k : ℕ) : ℝ) from by push_cast; ring]
  field_simp [Nat.cast_ne_zero.mpr (by omega : r ≠ 0), Nat.cast_ne_zero.mpr (by omega : r - k ≠ 0)]
  rw [hr_fac, hpow_2r1, hpow_r]; ring

private lemma sub_stencilPoly_isBigO_of_smooth {f : ℝ → ℝ} {A B : ℝ} {r k : ℕ}
    {x₀ : ℝ → ℝ} {j : ℝ → ℤ} (hAB : A < B) (hr : 1 ≤ r) (hk : k < r)
    (hf : ContDiffOn ℝ (2 * r) f (Set.Icc A B))
    (hsub : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      Set.Icc (gridNode (x₀ h) h (j h - (r : ℤ))) (gridNode (x₀ h) h (j h + (r : ℤ) - 1)) ⊆
        Set.Icc A B) :
    (fun h ↦ (stencilPoly f (x₀ h) h (j h) r k).eval (gridMidpoint (x₀ h) h (j h)) -
        f (gridMidpoint (x₀ h) h (j h))) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ (r + 1) := by
  have hle : (r + 1 : WithTop ℕ∞) ≤ 2 * (r : WithTop ℕ∞) := by
    have : r + 1 ≤ 2 * r := by omega
    exact_mod_cast this
  obtain ⟨K, _, hK⟩ := exists_stencilPoly_midpoint_error_bound hAB hr hk (hf.of_le hle)
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [self_mem_nhdsWithin, hsub] with h hh hsub_h
  have hsub_k :
      Set.Icc (gridNode (x₀ h) h (j h + (k : ℤ) - (r : ℤ)))
        (gridNode (x₀ h) h (j h + (k : ℤ))) ⊆ Set.Icc A B := fun y hy ↦
    hsub_h ⟨(gridNode_mono hh.le (by omega)).trans hy.1,
      hy.2.trans (gridNode_mono hh.le (by omega))⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, abs_of_pos (pow_pos hh (r + 1))]
  exact hK (x₀ h) h (j h) hh hsub_k

/-- Smooth-zone WENO accuracy: if `f` is `C^{2r}` on `[A, B]`, `∑_{k < r} ω h k = 1` eventually,
and `ω h k - C_{r-1, k}^{2r-1} = O(h^m)` for every `k < r` (`m ≤ r - 1`), then the WENO midpoint
error is `O(h^{r + m + 1})` as `h → 0+`. -/
theorem wenoApprox_smooth_error_isBigO {f : ℝ → ℝ} {A B : ℝ} {r m : ℕ}
    {x₀ : ℝ → ℝ} {j : ℝ → ℤ} {ω : ℝ → ℕ → ℝ}
    (hr : 1 ≤ r) (hm : m ≤ r - 1) (hAB : A < B)
    (hf : ContDiffOn ℝ (2 * r) f (Set.Icc A B))
    (hsub : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      Set.Icc (gridNode (x₀ h) h (j h - (r : ℤ))) (gridNode (x₀ h) h (j h + (r : ℤ) - 1)) ⊆
        Set.Icc A B)
    (hsum : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∑ k ∈ Finset.range r, ω h k = 1)
    (hω : ∀ k < r,
      (fun h ↦ ω h k - optimalWeight r (2 * r - 1) (r - 1) k) =O[𝓝[>] (0 : ℝ)]
        fun h ↦ h ^ m) :
    (fun h ↦ f (gridMidpoint (x₀ h) h (j h)) - wenoApprox f (x₀ h) h (j h) r (ω h))
      =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ (r + m + 1) := by
  have hpow_bigO : (fun h : ℝ ↦ h ^ (2 * r)) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ (r + m + 1) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hh.1 _),
      abs_of_pos (pow_pos hh.1 _), one_mul]
    exact pow_le_pow_of_le_one hh.1.le hh.2.le (by omega)
  have hcen' := (centered_stencilPoly_midpoint_isBigO hAB hr hf hsub).trans hpow_bigO
  have hterm : ∀ k ∈ Finset.range r,
      (fun h ↦ (ω h k - optimalWeight r (2 * r - 1) (r - 1) k) *
          ((stencilPoly f (x₀ h) h (j h) r k).eval (gridMidpoint (x₀ h) h (j h)) -
            f (gridMidpoint (x₀ h) h (j h)))) =O[𝓝[>] (0 : ℝ)]
        fun h ↦ h ^ (r + m + 1) := fun k hk ↦
    ((hω k (Finset.mem_range.mp hk)).mul
      (sub_stencilPoly_isBigO_of_smooth hAB hr (Finset.mem_range.mp hk) hf hsub)).congr_right
      fun h ↦ by ring
  have hsum_bigO :
      (fun h ↦ ∑ k ∈ Finset.range r,
          (ω h k - optimalWeight r (2 * r - 1) (r - 1) k) *
            ((stencilPoly f (x₀ h) h (j h) r k).eval (gridMidpoint (x₀ h) h (j h)) -
              f (gridMidpoint (x₀ h) h (j h)))) =O[𝓝[>] (0 : ℝ)]
        fun h ↦ h ^ (r + m + 1) := by
    have hs := Asymptotics.IsBigO.sum hterm
    refine hs.congr_left fun h ↦ ?_
    simp only [Finset.sum_apply]
  have hev :
      (fun h ↦ f (gridMidpoint (x₀ h) h (j h)) - wenoApprox f (x₀ h) h (j h) r (ω h))
        =ᶠ[𝓝[>] (0 : ℝ)]
        fun h ↦
          (f (gridMidpoint (x₀ h) h (j h)) -
              (stencilPoly f (x₀ h) h (j h) (2 * r - 1) (r - 1)).eval
                (gridMidpoint (x₀ h) h (j h))) -
            ∑ k ∈ Finset.range r,
              (ω h k - optimalWeight r (2 * r - 1) (r - 1) k) *
                ((stencilPoly f (x₀ h) h (j h) r k).eval (gridMidpoint (x₀ h) h (j h)) -
                  f (gridMidpoint (x₀ h) h (j h))) := by
    filter_upwards [self_mem_nhdsWithin, hsum] with h hh hsum_h
    have hopt := wenoApprox_optimalWeight f (x₀ h) h (j h) (r := r) (a := 2 * r - 1) (b := r - 1)
      hr (by omega) (by omega) (by omega) hh.ne'
    have hsum_opt : ∑ k ∈ Finset.range r, optimalWeight r (2 * r - 1) (r - 1) k = 1 :=
      sum_optimalWeight_range hr (by omega) (by omega) (by omega)
    have hsplit :
        (∑ k ∈ Finset.range r,
            (ω h k - optimalWeight r (2 * r - 1) (r - 1) k) *
              ((stencilPoly f (x₀ h) h (j h) r k).eval (gridMidpoint (x₀ h) h (j h)) -
                f (gridMidpoint (x₀ h) h (j h)))) =
          wenoApprox f (x₀ h) h (j h) r (ω h) -
            (stencilPoly f (x₀ h) h (j h) (2 * r - 1) (r - 1)).eval
              (gridMidpoint (x₀ h) h (j h)) := by
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_h, hsum_opt,
        ← wenoApprox_def, hopt]; ring
    rw [hsplit]; ring
  exact (hcen'.sub hsum_bigO).congr' hev.symm Filter.EventuallyEq.rfl

/-- Maximum-order `O(h^{2r})` specialization of `wenoApprox_smooth_error_isBigO` at `m = r - 1`.
-/
theorem wenoApprox_smooth_maxOrder_isBigO {f : ℝ → ℝ} {A B : ℝ} {r : ℕ}
    {x₀ : ℝ → ℝ} {j : ℝ → ℤ} {ω : ℝ → ℕ → ℝ}
    (hr : 1 ≤ r) (hAB : A < B) (hf : ContDiffOn ℝ (2 * r) f (Set.Icc A B))
    (hsub : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      Set.Icc (gridNode (x₀ h) h (j h - (r : ℤ))) (gridNode (x₀ h) h (j h + (r : ℤ) - 1)) ⊆
        Set.Icc A B)
    (hsum : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∑ k ∈ Finset.range r, ω h k = 1)
    (hω : ∀ k < r,
      (fun h ↦ ω h k - optimalWeight r (2 * r - 1) (r - 1) k) =O[𝓝[>] (0 : ℝ)]
        fun h ↦ h ^ (r - 1)) :
    (fun h ↦ f (gridMidpoint (x₀ h) h (j h)) - wenoApprox f (x₀ h) h (j h) r (ω h))
      =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ (2 * r) :=
  (wenoApprox_smooth_error_isBigO (m := r - 1) hr le_rfl hAB hf hsub hsum hω).congr_right
    fun _ ↦ by rw [show r + (r - 1) + 1 = 2 * r from by omega]

end CenteredAndSmooth

/-! ### 4. Explicit Binomial Formulas and Symmetries -/

section ExplicitFormulas

private lemma odd_prod_pair_sub_one {r l k : ℕ} (hk_lt : k < l) (hkr : k < r) :
    (∏ u ∈ Finset.Ico (k + 1) l, (2 * (u : ℝ) + 1)) *
        (∏ v ∈ Finset.Ico (r - k) r, (2 * (v : ℝ) + 1)) /
        (∏ w ∈ Finset.Ico (r + 1) (r + l), (w : ℝ)) =
      ((2 * l)! : ℝ) * (k + 1 : ℝ) * (k ! : ℝ) * ((2 * r)! : ℝ) * (r - k : ℝ) *
        ((r - k - 1)! : ℝ) * (r ! : ℝ) *
        ((2 : ℝ) ^ (l - k - 1 + k) * (l ! : ℝ) * ((2 * (k + 1))! : ℝ) * (r ! : ℝ) *
          ((2 * (r - k))! : ℝ) * ((r + l - 1)! : ℝ))⁻¹ := by
  have hU := odd_prod_Ico_eq_factorial_ratio (k + 1) l (by omega)
  have hV := odd_prod_Ico_eq_factorial_ratio (r - k) r (by omega)
  have hW := prod_Ico_eq_factorial_div (a := r) (b := r + l - 1) (by omega)
  rw [show r + l - 1 + 1 = r + l from by omega] at hW
  rw [hU, hV, hW, cast_factorial_succ_of_add_eq (rfl : k + 1 = k + 1),
    cast_factorial_succ_of_add_eq (by omega : r - k - 1 + 1 = r - k),
    show l - (k + 1) = l - k - 1 from by omega, show r - (r - k) = k from by omega,
    show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 from by push_cast; ring, Nat.cast_sub hkr.le]
  field_simp; rw [pow_add]; ring

private lemma step_binomial_core_eq {r l k : ℕ} (hl₁ : 1 ≤ l) (hkl : k ≤ l) (hkr : k < r) :
    ((l.choose k : ℝ) * (r.choose k : ℝ)⁻¹ * ((2 * l).choose l : ℝ) *
        ((l + r).choose r : ℝ)⁻¹ * ((2 * r).choose (2 * k + 1) : ℝ)) =
      ((2 * l)! : ℝ) * ((2 * r)! : ℝ) * ((r - k)! : ℝ) *
        (((l : ℝ) + (r : ℝ)) * ((r + l - 1)! : ℝ) * ((l - k)! : ℝ) *
          ((2 * k + 1)! : ℝ) * ((2 * (r - k - 1) + 1)! : ℝ))⁻¹ := by
  have hch_lk := choose_eq_factorial_div_real (n := l) (k := k) hkl
  have hch_rk := choose_eq_factorial_div_real (n := r) (k := k) hkr.le
  have hch_2l := choose_eq_factorial_div_real (n := 2 * l) (k := l) (by omega)
  have hch_lr := choose_eq_factorial_div_real (n := l + r) (k := r) (by omega)
  have hch_2r := choose_eq_factorial_div_real (n := 2 * r) (k := 2 * k + 1) (by omega)
  rw [show 2 * l - l = l from by omega] at hch_2l
  rw [show l + r - r = l from by omega] at hch_lr
  rw [show 2 * r - (2 * k + 1) = 2 * (r - k - 1) + 1 from by omega] at hch_2r
  rw [hch_lk, hch_rk, hch_2l, hch_lr, hch_2r,
    cast_factorial_succ_of_add_eq (by omega : r + l - 1 + 1 = l + r),
    show ((l + r : ℕ) : ℝ) = (l : ℝ) + (r : ℝ) from by push_cast; ring]
  field_simp

/-- Explicit binomial formula for `(r + l - 1, l - 1)`-optimal weights (`1 ≤ l ≤ r`, `k ≤ l`,
`k < r`). -/
theorem optimalWeight_sub_one_eq {r l k : ℕ} (hl₁ : 1 ≤ l) (hlr : l ≤ r)
    (hkl : k ≤ l) (hkr : k < r) :
    optimalWeight r (r + l - 1) (l - 1) k =
      (1 / (2 : ℝ) ^ (2 * l)) * (((r + l : ℝ) / (l : ℝ)) * (((l : ℝ) - (k : ℝ)) /
        ((r : ℝ) - (k : ℝ))) *
          ((l.choose k : ℝ) * (r.choose k : ℝ)⁻¹ * ((2 * l).choose l : ℝ) *
            ((l + r).choose r : ℝ)⁻¹ * ((2 * r).choose (2 * k + 1) : ℝ))) := by
  rcases eq_or_lt_of_le hkl with rfl | hk_lt
  · rw [optimalWeight_eq_zero_of_gt (by omega)]
    simp only [sub_self, zero_div, mul_zero, zero_mul]
  · rw [optimalWeight_eq_of_cond ⟨by omega, by omega, by omega, hkr⟩,
      show (r + l - 1) - r = l - 1 from by omega, show (r + l - 1) - (l - 1) = r from by omega,
      show (r + l - 1) + 1 = r + l from by omega, show (l - 1) + 1 = l from by omega,
      mul_div_mul_comm, odd_prod_pair_sub_one hk_lt hkr]
    have hch_l1 : ((l - 1).choose (l - 1 - k) : ℝ) =
        ((l - 1)! : ℝ) / ((k ! : ℝ) * ((l - 1 - k)! : ℝ)) := by
      have heq := choose_eq_factorial_div_real (n := l - 1) (k := l - 1 - k) (by omega)
      rwa [show l - 1 - (l - 1 - k) = k from by omega, mul_comm ((l - 1 - k)! : ℝ)] at heq
    have hpow_a : (2 : ℝ) ^ (2 * l) = (2 : ℝ) ^ (l - 1) * (2 : ℝ) ^ (l - k - 1 + k) * 4 := by
      rw [show 2 * l = (l - 1) + (l - k - 1 + k) + 2 from by omega, pow_add, pow_add]; norm_num
    have hrl_sub : ((l - k : ℕ) : ℝ) = (l : ℝ) - (k : ℝ) := Nat.cast_sub hk_lt.le
    have hrk_sub : ((r - k : ℕ) : ℝ) = (r : ℝ) - (k : ℝ) := Nat.cast_sub hkr.le
    rw [step_binomial_core_eq hl₁ hkl hkr, hch_l1,
      cast_factorial_succ_of_add_eq (by omega : 2 * k + 1 + 1 = 2 * (k + 1)),
      cast_factorial_succ_of_add_eq (by omega : 2 * (r - k - 1) + 1 + 1 = 2 * (r - k)),
      cast_factorial_succ_of_add_eq (by omega : l - 1 + 1 = l),
      cast_factorial_succ_of_add_eq (by omega : l - 1 - k + 1 = l - k),
      cast_factorial_succ_of_add_eq (by omega : r - k - 1 + 1 = r - k), hrl_sub,
      show ((2 * (k + 1) : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) from by push_cast; ring,
      show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 from by push_cast; ring,
      show ((2 * (r - k) : ℕ) : ℝ) = 2 * ((r - k : ℕ) : ℝ) from by push_cast; ring, hrk_sub]
    field_simp [Nat.cast_ne_zero.mpr (by omega : l ≠ 0), Nat.cast_ne_zero.mpr (by omega : r ≠ 0),
      sub_ne_zero.mpr (Nat.cast_injective.ne (by omega : l ≠ k)),
      sub_ne_zero.mpr (Nat.cast_injective.ne (by omega : r ≠ k))]
    rw [hpow_a, pow_add]; ring

/-- Explicit binomial formula for `(r + l - 1, l)`-optimal weights (`1 ≤ l ≤ r - 1`, `k ≤ l`). -/
theorem optimalWeight_self_step_eq {r l k : ℕ} (hl₁ : 1 ≤ l) (hlr : l ≤ r - 1) (hkl : k ≤ l) :
    optimalWeight r (r + l - 1) l k =
      (1 / (2 : ℝ) ^ (2 * l)) * (((2 * (l : ℝ) + 1) / (2 * (r : ℝ) - 1)) *
        (((r : ℝ) + (l : ℝ)) / (l : ℝ)) * ((k : ℝ) / ((r : ℝ) - (k : ℝ))) *
          ((l.choose k : ℝ) * (r.choose k : ℝ)⁻¹ * ((2 * l).choose l : ℝ) *
            ((l + r).choose r : ℝ)⁻¹ * ((2 * r).choose (2 * k + 1) : ℝ))) := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
  · rw [optimalWeight_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero, zero_div, mul_zero, zero_mul]
  · have hkr : k < r := by omega
    rw [optimalWeight_eq_of_cond ⟨by omega, hkl, by omega, hkr⟩,
      show (r + l - 1) - r = l - 1 from by omega,
      show (r + l - 1) - l = r - 1 from by omega, show (r + l - 1) + 1 = r + l from by omega]
    have hU := odd_prod_Ico_eq_factorial_ratio (k + 1) (l + 1) (by omega)
    have hV := odd_prod_Ico_eq_factorial_ratio (r - k) (r - 1) (by omega)
    have hW := prod_Ico_eq_factorial_div (a := r) (b := r + l - 1) (by omega)
    rw [show r + l - 1 + 1 = r + l from by omega] at hW
    have hch_l1 : ((l - 1).choose (l - k) : ℝ) =
        ((l - 1)! : ℝ) / (((k - 1)! : ℝ) * ((l - k)! : ℝ)) := by
      have heq := choose_eq_factorial_div_real (n := l - 1) (k := l - k) (by omega)
      rwa [show l - 1 - (l - k) = k - 1 from by omega, mul_comm ((l - k)! : ℝ)] at heq
    have h2l1_fac : ((2 * (l + 1))! : ℝ) =
        (2 * ((l + 1 : ℕ) : ℝ)) * (2 * (l : ℝ) + 1) * ((2 * l)! : ℝ) := by
      rw [show 2 * (l + 1) = (2 * l + 1) + 1 from by omega, Nat.factorial_succ,
        Nat.factorial_succ]; push_cast; ring
    have h2r_fac : ((2 * r)! : ℝ) =
        (2 * (r : ℝ)) * (2 * (r : ℝ) - 1) * ((2 * (r - 1))! : ℝ) := by
      rw [cast_factorial_succ_of_add_eq (by omega : 2 * r - 1 + 1 = 2 * r),
        cast_factorial_succ_of_add_eq (by omega : 2 * (r - 1) + 1 = 2 * r - 1),
        show ((2 * r : ℕ) : ℝ) = 2 * (r : ℝ) from by push_cast; ring,
        show ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 from by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]; push_cast; ring]; ring
    have h5 : 2 * (r : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
      linarith
    have hpow_a : (2 : ℝ) ^ (2 * l) = (2 : ℝ) ^ (l - 1) * (2 : ℝ) ^ (l + 1 - (k + 1)) *
        (2 : ℝ) ^ (r - 1 - (r - k)) * 4 := by
      rw [show 2 * l = (l - 1) + (l + 1 - (k + 1)) + (r - 1 - (r - k)) + 2 from by omega, pow_add,
        pow_add, pow_add]; norm_num
    have hrk_sub : ((r - k : ℕ) : ℝ) = (r : ℝ) - (k : ℝ) := Nat.cast_sub hkr.le
    rw [step_binomial_core_eq hl₁ hkl hkr, hU, hV, hW, hch_l1, h2l1_fac, h2r_fac,
      cast_factorial_succ_of_add_eq (by omega : 2 * k + 1 + 1 = 2 * (k + 1)),
      cast_factorial_succ_of_add_eq (by omega : 2 * (r - k - 1) + 1 + 1 = 2 * (r - k)),
      cast_factorial_succ_of_add_eq (rfl : l + 1 = l + 1),
      cast_factorial_succ_of_add_eq (by omega : l - 1 + 1 = l),
      cast_factorial_succ_of_add_eq (by omega : r - 1 + 1 = r),
      cast_factorial_succ_of_add_eq (rfl : k + 1 = k + 1),
      cast_factorial_succ_of_add_eq (by omega : k - 1 + 1 = k),
      cast_factorial_succ_of_add_eq (by omega : r - k - 1 + 1 = r - k),
      show ((2 * (k + 1) : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) from by push_cast; ring,
      show ((2 * (r - k) : ℕ) : ℝ) = 2 * ((r - k : ℕ) : ℝ) from by push_cast; ring, hrk_sub]
    field_simp [Nat.cast_ne_zero.mpr (by omega : l ≠ 0), Nat.cast_ne_zero.mpr (by omega : r ≠ 0),
      Nat.cast_ne_zero.mpr (by omega : k ≠ 0),
      sub_ne_zero.mpr (Nat.cast_injective.ne (by omega : r ≠ k)), h5]
    rw [hpow_a]; ring

/-- Explicit `l = 2` evaluations for `(r + 1, 1)`-optimal weights (`2 ≤ r`). -/
theorem optimalWeight_step_two_sub_one {r : ℕ} (hr : 2 ≤ r) :
    optimalWeight r (r + 1) 1 0 = 3 / (2 * ((r : ℝ) + 1)) ∧
      optimalWeight r (r + 1) 1 1 = (2 * (r : ℝ) - 1) / (2 * ((r : ℝ) + 1)) ∧
      optimalWeight r (r + 1) 1 2 = 0 := by
  have h1 : optimalWeight r (r + 1) 1 0 = 3 / (2 * ((r : ℝ) + 1)) := by
    rw [optimalWeight_aitken (r := r) (a := r + 1) (b := 1) (by omega) (by omega) (by omega) 0,
      show r + 1 - 1 = r from by omega, show (1 - 1 : ℕ) = 0 from rfl,
      optimalWeight_self, ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨rfl, by omega⟩ hn),
      optimalWeight_self, ite_eq_right_iff.mpr (by omega)]
    push_cast; ring
  have h2 : optimalWeight r (r + 1) 1 1 = (2 * (r : ℝ) - 1) / (2 * ((r : ℝ) + 1)) := by
    rw [optimalWeight_aitken (r := r) (a := r + 1) (b := 1) (by omega) (by omega) (by omega) 1,
      show r + 1 - 1 = r from by omega, show (1 - 1 : ℕ) = 0 from rfl,
      optimalWeight_self, ite_eq_right_iff.mpr (by omega),
      optimalWeight_self, ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨rfl, by omega⟩ hn)]
    push_cast; ring
  exact ⟨h1, h2, optimalWeight_eq_zero_of_gt (by omega)⟩

/-- Explicit `l = 2` evaluations for `(r + 1, 2)`-optimal weights (`3 ≤ r`). -/
theorem optimalWeight_step_two_self {r : ℕ} (hr : 3 ≤ r) :
    optimalWeight r (r + 1) 2 0 = 0 ∧
      optimalWeight r (r + 1) 2 1 = 5 / (2 * ((r : ℝ) + 1)) ∧
      optimalWeight r (r + 1) 2 2 = (2 * (r : ℝ) - 3) / (2 * ((r : ℝ) + 1)) := by
  have h1 : optimalWeight r (r + 1) 2 1 = 5 / (2 * ((r : ℝ) + 1)) := by
    rw [optimalWeight_aitken (r := r) (a := r + 1) (b := 2) (by omega) (by omega) (by omega) 1,
      show r + 1 - 1 = r from by omega, show (2 - 1 : ℕ) = 1 from rfl,
      optimalWeight_self, ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨rfl, by omega⟩ hn),
      optimalWeight_self, ite_eq_right_iff.mpr (by omega)]
    push_cast; ring
  have h2 : optimalWeight r (r + 1) 2 2 = (2 * (r : ℝ) - 3) / (2 * ((r : ℝ) + 1)) := by
    rw [optimalWeight_aitken (r := r) (a := r + 1) (b := 2) (by omega) (by omega) (by omega) 2,
      show r + 1 - 1 = r from by omega, show (2 - 1 : ℕ) = 1 from rfl,
      optimalWeight_self, ite_eq_right_iff.mpr (by omega),
      optimalWeight_self, ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨rfl, by omega⟩ hn)]
    push_cast; ring
  exact ⟨optimalWeight_eq_zero_of_lt (by omega), h1, h2⟩

private lemma optimalWeight_pred_common {r k : ℕ} (hr : 2 ≤ r) (hk : k < r) :
    ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 ∧
      ((r - 1).choose k : ℝ) * (r.choose k : ℝ)⁻¹ * ((2 * (r - 1)).choose (r - 1) : ℝ) *
        ((r - 1 + r).choose r : ℝ)⁻¹ = ((r : ℝ) - (k : ℝ)) / (2 * (r : ℝ) - 1) ∧
      (2 : ℝ) ^ (2 * r - 1) = 2 * (2 : ℝ) ^ (2 * (r - 1)) := by
  have hcast_r1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    exact_mod_cast Nat.cast_sub (by omega : 1 ≤ r)
  have h3 := choose_eq_factorial_div_real (n := 2 * (r - 1)) (k := r - 1) (by omega)
  have h4 := choose_eq_factorial_div_real (n := r - 1 + r) (k := r) (by omega)
  rw [show 2 * (r - 1) - (r - 1) = r - 1 from by omega] at h3
  rw [show r - 1 + r - r = r - 1 from by omega] at h4
  have h2r1_cast : ((r - 1 + r : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
    rw [show r - 1 + r = 2 * r - 1 from by omega, Nat.cast_sub (by omega : 1 ≤ 2 * r)]
    push_cast; ring
  have h2r1_ne : 2 * (r : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  refine ⟨hcast_r1, ?_, by rw [← pow_succ']; congr 1; omega⟩
  rw [choose_eq_factorial_div_real (n := r - 1) (k := k) (by omega),
    choose_eq_factorial_div_real (n := r) (k := k) hk.le, h3, h4,
    cast_factorial_succ_of_add_eq (by omega : r - 1 + 1 = r),
    cast_factorial_succ_of_add_eq (by omega : r - 1 - k + 1 = r - k),
    cast_factorial_succ_of_add_eq (by omega : 2 * (r - 1) + 1 = r - 1 + r),
    Nat.cast_sub hk.le, h2r1_cast]
  field_simp [Nat.cast_ne_zero.mpr (by omega : r ≠ 0), h2r1_ne]

/-- Specialization of `optimalWeight_sub_one_eq` at `l = r - 1` (`2 ≤ r`, `k < r`). -/
theorem optimalWeight_sub_one_pred {r k : ℕ} (hr : 2 ≤ r) (hk : k < r) :
    optimalWeight r (2 * r - 2) (r - 2) k =
      ((2 * ((r : ℝ) - 1 - (k : ℝ))) / ((r : ℝ) - 1)) * optimalWeight r (2 * r - 1) (r - 1) k := by
  have heq := optimalWeight_sub_one_eq (r := r) (l := r - 1) (k := k) (by omega) (by omega)
    (by omega) hk
  rw [show r + (r - 1) - 1 = 2 * r - 2 from by omega,
    show r - 1 - 1 = r - 2 from by omega] at heq
  rw [heq, optimalWeight_centered_eq (by omega) hk]
  obtain ⟨hcast_r1, hcomb, hpow⟩ := optimalWeight_pred_common hr hk
  have hr_ge : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  calc
    1 / (2 : ℝ) ^ (2 * (r - 1)) * (((r : ℝ) + ((r - 1 : ℕ) : ℝ)) / ((r - 1 : ℕ) : ℝ) *
        ((((r - 1 : ℕ) : ℝ) - (k : ℝ)) / ((r : ℝ) - (k : ℝ))) * (((r - 1).choose k : ℝ) *
        (r.choose k : ℝ)⁻¹ * ((2 * (r - 1)).choose (r - 1) : ℝ) * ((r - 1 + r).choose r : ℝ)⁻¹ *
        ((2 * r).choose (2 * k + 1) : ℝ)))
        = 1 / (2 : ℝ) ^ (2 * (r - 1)) * (((2 * (r : ℝ) - 1) / ((r : ℝ) - 1)) *
            (((r : ℝ) - 1 - (k : ℝ)) / ((r : ℝ) - (k : ℝ))) *
            ((((r - 1).choose k : ℝ) * (r.choose k : ℝ)⁻¹ * ((2 * (r - 1)).choose (r - 1) : ℝ) *
              ((r - 1 + r).choose r : ℝ)⁻¹) * ((2 * r).choose (2 * k + 1) : ℝ))) := by
          rw [hcast_r1]; ring
    _ = 2 * ((r : ℝ) - 1 - (k : ℝ)) / ((r : ℝ) - 1) *
          (1 / (2 : ℝ) ^ (2 * r - 1) * ((2 * r).choose (2 * k + 1) : ℝ)) := by
          rw [hcomb, hpow]
          field_simp [show (r : ℝ) - 1 ≠ 0 by linarith, show 2 * (r : ℝ) - 1 ≠ 0 by linarith,
            sub_ne_zero.mpr (Nat.cast_injective.ne (by omega : r ≠ k))]

/-- Specialization of `optimalWeight_self_step_eq` at `l = r - 1` (`2 ≤ r`, `k < r`). -/
theorem optimalWeight_self_step_pred {r k : ℕ} (hr : 2 ≤ r) (hk : k < r) :
    optimalWeight r (2 * r - 2) (r - 1) k =
      ((2 * (k : ℝ)) / ((r : ℝ) - 1)) * optimalWeight r (2 * r - 1) (r - 1) k := by
  have heq := optimalWeight_self_step_eq (r := r) (l := r - 1) (k := k) (by omega) le_rfl (by omega)
  rw [show r + (r - 1) - 1 = 2 * r - 2 from by omega] at heq
  rw [heq, optimalWeight_centered_eq (by omega) hk]
  obtain ⟨hcast_r1, hcomb, hpow⟩ := optimalWeight_pred_common hr hk
  have hr_ge : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  calc
    1 / (2 : ℝ) ^ (2 * (r - 1)) * ((2 * ((r - 1 : ℕ) : ℝ) + 1) / (2 * (r : ℝ) - 1) *
        (((r : ℝ) + ((r - 1 : ℕ) : ℝ)) / ((r - 1 : ℕ) : ℝ)) * ((k : ℝ) / ((r : ℝ) - (k : ℝ))) *
        (((r - 1).choose k : ℝ) * (r.choose k : ℝ)⁻¹ * ((2 * (r - 1)).choose (r - 1) : ℝ) *
        ((r - 1 + r).choose r : ℝ)⁻¹ * ((2 * r).choose (2 * k + 1) : ℝ)))
        = 1 / (2 : ℝ) ^ (2 * (r - 1)) * (((2 * (r : ℝ) - 1) / ((r : ℝ) - 1)) *
            ((k : ℝ) / ((r : ℝ) - (k : ℝ))) *
            ((((r - 1).choose k : ℝ) * (r.choose k : ℝ)⁻¹ * ((2 * (r - 1)).choose (r - 1) : ℝ) *
              ((r - 1 + r).choose r : ℝ)⁻¹) * ((2 * r).choose (2 * k + 1) : ℝ))) := by
          rw [hcast_r1]
          field_simp [show 2 * (r : ℝ) - 1 ≠ 0 by linarith]; ring
    _ = 2 * (k : ℝ) / ((r : ℝ) - 1) *
          (1 / (2 : ℝ) ^ (2 * r - 1) * ((2 * r).choose (2 * k + 1) : ℝ)) := by
          rw [hcomb, hpow]
          field_simp [show (r : ℝ) - 1 ≠ 0 by linarith, show 2 * (r : ℝ) - 1 ≠ 0 by linarith,
            sub_ne_zero.mpr (Nat.cast_injective.ne (by omega : r ≠ k))]

/-- General reflection symmetry `C_{b, k}^a = C_{a - 1 - b, r - 1 - k}^a` for all
`r ≤ a`, `a - r ≤ b ≤ r - 1`, and `k < r`. -/
theorem optimalWeight_reflect {r a b k : ℕ} (hra : r ≤ a) (harb : a - r ≤ b)
    (hbr : b ≤ r - 1) (hk : k < r) :
    optimalWeight r a b k = optimalWeight r a (a - 1 - b) (r - 1 - k) := by
  by_cases hcond : k ≤ b ∧ b ≤ a - r + k
  · rw [optimalWeight_eq_of_cond ⟨hra, hcond.1, hcond.2, hk⟩,
      optimalWeight_eq_of_cond ⟨hra, by omega, by omega, by omega⟩]
    have hch : (a - r).choose (b - k) = (a - r).choose ((a - 1 - b) - (r - 1 - k)) := by
      rw [← Nat.choose_symm (n := a - r) (k := b - k) (by omega)]; congr 1; omega
    have h1 : Finset.Ico (k + 1) (b + 1) = Finset.Ico (r - (r - 1 - k)) (a - (a - 1 - b)) := by
      congr 1 <;> omega
    have h2 : Finset.Ico (r - k) (a - b) = Finset.Ico ((r - 1 - k) + 1) ((a - 1 - b) + 1) := by
      congr 1 <;> omega
    rw [hch, h1, h2, mul_comm (∏ u ∈ Finset.Ico (r - (r - 1 - k)) (a - (a - 1 - b)), _)]
  · rw [optimalWeight_eq_zero_of_not (by omega), optimalWeight_eq_zero_of_not (by omega)]

/-- Reflection symmetry for `(r + l - 1, l - 1)`-optimal weights (`1 ≤ l ≤ r - 1`, `k ≤ l - 1`).
-/
theorem optimalWeight_sub_one_symm {r l k : ℕ} (hl₁ : 1 ≤ l) (hlr : l ≤ r - 1) (hk : k ≤ l - 1) :
    optimalWeight r (r + l - 1) (l - 1) k = optimalWeight r (r + l - 1) (r - 1) (r - 1 - k) := by
  have h1 := optimalWeight_reflect (r := r) (a := r + l - 1) (b := l - 1) (k := k)
    (by omega) (by omega) (by omega) (by omega)
  rwa [show r + l - 1 - 1 - (l - 1) = r - 1 from by omega] at h1

/-- Explicit `(a, b)`-optimal weight values for `r = 3`. -/
theorem optimalWeight_r3_values :
    optimalWeight 3 5 2 0 = 3 / 16 ∧ optimalWeight 3 5 2 1 = 5 / 8 ∧
      optimalWeight 3 5 2 2 = 3 / 16 ∧
      optimalWeight 3 4 1 0 = 3 / 8 ∧ optimalWeight 3 4 1 1 = 5 / 8 ∧
      optimalWeight 3 4 2 1 = 5 / 8 ∧ optimalWeight 3 4 2 2 = 3 / 8 := by
  have h50 : optimalWeight 3 5 2 0 = 3 / 16 := by
    rw [optimalWeight_centered_eq (r := 3) (k := 0) (by omega) (by omega)]; norm_num
  have h51 : optimalWeight 3 5 2 1 = 5 / 8 := by
    rw [optimalWeight_centered_eq (r := 3) (k := 1) (by omega) (by omega)]; norm_num [Nat.choose]
  have h52 : optimalWeight 3 5 2 2 = 3 / 16 := by
    rw [optimalWeight_centered_eq (r := 3) (k := 2) (by omega) (by omega)]; norm_num [Nat.choose]
  have h41 := optimalWeight_step_two_sub_one (r := 3) (by omega)
  have h42 := optimalWeight_step_two_self (r := 3) (by omega)
  refine ⟨h50, h51, h52, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Explicit `(a, b)`-optimal weight values for `r = 4`. -/
theorem optimalWeight_r4_values :
    optimalWeight 4 7 3 0 = 1 / 16 ∧ optimalWeight 4 7 3 1 = 7 / 16 ∧
      optimalWeight 4 7 3 2 = 7 / 16 ∧ optimalWeight 4 7 3 3 = 1 / 16 ∧
      optimalWeight 4 5 1 0 = 3 / 10 ∧ optimalWeight 4 5 1 1 = 7 / 10 ∧
      optimalWeight 4 5 3 2 = 7 / 10 ∧ optimalWeight 4 5 3 3 = 3 / 10 ∧
      optimalWeight 4 6 2 0 = 3 / 24 ∧ optimalWeight 4 6 2 1 = 14 / 24 ∧
      optimalWeight 4 6 2 2 = 7 / 24 ∧ optimalWeight 4 6 3 1 = 7 / 24 ∧
      optimalWeight 4 6 3 2 = 14 / 24 ∧ optimalWeight 4 6 3 3 = 3 / 24 := by
  have h70 : optimalWeight 4 7 3 0 = 1 / 16 := by
    rw [optimalWeight_centered_eq (r := 4) (k := 0) (by omega) (by omega)]; norm_num [Nat.choose]
  have h71 : optimalWeight 4 7 3 1 = 7 / 16 := by
    rw [optimalWeight_centered_eq (r := 4) (k := 1) (by omega) (by omega)]; norm_num [Nat.choose]
  have h72 : optimalWeight 4 7 3 2 = 7 / 16 := by
    rw [optimalWeight_centered_eq (r := 4) (k := 2) (by omega) (by omega)]; norm_num [Nat.choose]
  have h73 : optimalWeight 4 7 3 3 = 1 / 16 := by
    rw [optimalWeight_centered_eq (r := 4) (k := 3) (by omega) (by omega)]; norm_num [Nat.choose]
  have h51 := optimalWeight_step_two_sub_one (r := 4) (by omega)
  have h52 := optimalWeight_step_two_self (r := 4) (by omega)
  have h51_0 : optimalWeight 4 5 1 0 = 3 / 10 := by linarith [h51.1]
  have h51_1 : optimalWeight 4 5 1 1 = 7 / 10 := by linarith [h51.2.1]
  have h53_2 : optimalWeight 4 5 3 2 = 7 / 10 := by
    simpa using (optimalWeight_sub_one_symm (r := 4) (l := 2) (k := 1) (by omega) (by omega)
      (by omega)).symm.trans h51_1
  have h53_3 : optimalWeight 4 5 3 3 = 3 / 10 := by
    simpa using (optimalWeight_sub_one_symm (r := 4) (l := 2) (k := 0) (by omega) (by omega)
      (by omega)).symm.trans h51_0
  have h62_0 : optimalWeight 4 6 2 0 = 3 / 24 := by
    rw [optimalWeight_aitken (r := 4) (a := 6) (b := 2) (by omega) (by omega) (by omega) 0,
      h51_0, optimalWeight_eq_zero_of_lt (r := 4) (a := 5) (b := 2) (k := 0) (by omega)]; norm_num
  have h62_1 : optimalWeight 4 6 2 1 = 14 / 24 := by
    rw [optimalWeight_aitken (r := 4) (a := 6) (b := 2) (by omega) (by omega) (by omega) 1,
      h51_1, h52.2.1]; norm_num
  have h62_2 : optimalWeight 4 6 2 2 = 7 / 24 := by
    rw [optimalWeight_aitken (r := 4) (a := 6) (b := 2) (by omega) (by omega) (by omega) 2,
      h51.2.2, h52.2.2]; norm_num
  have h63_1 : optimalWeight 4 6 3 1 = 7 / 24 := by
    simpa using (optimalWeight_sub_one_symm (r := 4) (l := 3) (k := 2) (by omega) (by omega)
      (by omega)).symm.trans h62_2
  have h63_2 : optimalWeight 4 6 3 2 = 14 / 24 := by
    simpa using (optimalWeight_sub_one_symm (r := 4) (l := 3) (k := 1) (by omega) (by omega)
      (by omega)).symm.trans h62_1
  have h63_3 : optimalWeight 4 6 3 3 = 3 / 24 := by
    simpa using (optimalWeight_sub_one_symm (r := 4) (l := 3) (k := 0) (by omega) (by omega)
      (by omega)).symm.trans h62_0
  exact ⟨h70, h71, h72, h73, h51_0, h51_1, h53_2, h53_3, h62_0, h62_1, h62_2, h63_1, h63_2, h63_3⟩

end ExplicitFormulas

/-! ### 5. Printed-Formula Counterexamples -/

section FormalizationNotes

/-- Shows that for `(r, a, b) = (3, 4, 2)` and `0 < h`, the unshifted summation range
`k = 0 .. a - r` fails: no coefficients `c` satisfy
`p_2^4(x_{j - 1/2}) = c 0 * p_0^3(x_{j - 1/2}) + c 1 * p_1^3(x_{j - 1/2})` over all `C^∞`
functions. -/
theorem not_exists_unshifted_optimalWeight_r3_a4_b2 {x₀ h : ℝ} (hh : 0 < h) (j : ℤ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ⊤ f ∧
      ∀ c : ℕ → ℝ,
        (stencilPoly f x₀ h j 4 2).eval (gridMidpoint x₀ h j) ≠
          ∑ k ∈ Finset.Icc 0 (4 - 3),
            c k * (stencilPoly f x₀ h j 3 k).eval (gridMidpoint x₀ h j) := by
  set f : ℝ → ℝ := fun x ↦ ∏ m ∈ Finset.Icc (-3 : ℤ) 1, (x - gridNode x₀ h (j + m))
  refine ⟨f, contDiff_prod fun m _ ↦ contDiff_id.sub contDiff_const, fun c heq ↦ ?_⟩
  have hf_vanish : ∀ s : ℤ, s - j ∈ Finset.Icc (-3 : ℤ) 1 → f (gridNode x₀ h s) = 0 := fun s hs ↦
    Finset.prod_eq_zero hs (by rw [show j + (s - j) = s from by omega, sub_self])
  have hrhs : ∑ k ∈ Finset.Icc 0 (4 - 3),
      c k * (stencilPoly f x₀ h j 3 k).eval (gridMidpoint x₀ h j) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hp : stencilPoly f x₀ h j 3 k = 0 := by
      rw [stencilPoly_def, Lagrange.interpolate_apply]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [mem_stencilIndex] at hs
      rw [hf_vanish s (Finset.mem_Icc.mpr (by omega)), Polynomial.C_0, zero_mul]
    rw [hp, Polynomial.eval_zero, mul_zero]
  have hlhs_ne : (stencilPoly f x₀ h j 4 2).eval (gridMidpoint x₀ h j) ≠ 0 := by
    set p : ℤ := j + 2
    have hfp_ne : f (gridNode x₀ h p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m hm ↦ by
      rw [Finset.mem_Icc] at hm
      exact sub_ne_zero.mpr ((gridNode_injective hh.ne').ne (by omega))
    have hpoly : stencilPoly f x₀ h j 4 2 =
        Polynomial.C (f (gridNode x₀ h p)) *
          Lagrange.basis (stencilIndex j 4 2) (gridNode x₀ h) p := by
      rw [stencilPoly_def, Lagrange.interpolate_apply, Finset.sum_eq_single p]
      · intro s hs hsne
        rw [mem_stencilIndex] at hs
        rw [hf_vanish s (Finset.mem_Icc.mpr (by omega)), Polynomial.C_0, zero_mul]
      · exact fun hp_abs ↦ absurd (mem_stencilIndex.mpr (by omega)) hp_abs
    rw [hpoly, Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_ne_zero hfp_ne (lagrange_basis_stencil_eval_midpoint_ne_zero hh.ne'
      (Finset.mem_Icc.mpr (by omega)))
  exact hlhs_ne (heq.trans hrhs)

/-- Unrepaired product expression for `\beta_\xi^{2r-1}` with `(i : ℝ) - (m : ℝ)` in the
denominator in place of `(ξ : ℝ) - (m : ℝ)`. -/
@[expose]
noncomputable def printedCenteredLinearWeight (r i : ℕ) (ξ : ℤ) : ℝ :=
  ((-1 : ℝ) ^ (2 * r - 1) / (2 : ℝ) ^ (2 * r - 1)) *
    ∏ m ∈ (Finset.Icc (-(r : ℤ)) ((r : ℤ) - 1)).erase ξ,
      (2 * (m : ℝ) + 1) / ((i : ℝ) - (m : ℝ))

/-- For `r = 1`, `f = 1`, and any resolution level `1 ≤ i`, the sum of
`printedCenteredLinearWeight 1 i ξ` does not match `p_0^1(x_{j - 1/2}) = 1`. -/
theorem printedCenteredLinearWeight_sum_ne_one {i : ℕ} (hi : 1 ≤ i) (j : ℤ) :
    (∑ ξ ∈ Finset.Icc (-1 : ℤ) 0, printedCenteredLinearWeight 1 i ξ * (1 : ℝ)) ≠
      (stencilPoly (fun _ ↦ (1 : ℝ)) 0 (dyadicStep (2 ^ i)) j 1 0).eval
        (gridMidpoint 0 (dyadicStep (2 ^ i)) j) := by
  have hh : dyadicStep (2 ^ i) ≠ 0 := by rw [dyadicStep_apply]; positivity
  rw [stencilPoly_const hh 1]
  have hsum : (∑ ξ ∈ Finset.Icc (-1 : ℤ) 0, printedCenteredLinearWeight 1 i ξ * 1) =
      (-1 / 2 : ℝ) * (1 / (i : ℝ) + (-1) / ((i : ℝ) + 1)) := by
    rw [show Finset.Icc (-1 : ℤ) 0 = {-1, 0} from by decide, Finset.sum_pair (by decide)]
    simp only [printedCenteredLinearWeight, Nat.cast_one,
      show (Finset.Icc (-(1 : ℤ)) ((1 : ℤ) - 1)).erase (-1) = {0} from by decide,
      show (Finset.Icc (-(1 : ℤ)) ((1 : ℤ) - 1)).erase 0 = {-1} from by decide,
      Finset.prod_singleton, Int.cast_zero, Int.cast_neg, Int.cast_one]
    ring
  rw [hsum]
  have hi_pos : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hdiff : 1 / ((i : ℝ) + 1) ≤ 1 / (i : ℝ) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  intro heq
  have hnonneg : 0 ≤ 1 / (i : ℝ) + (-1) / ((i : ℝ) + 1) := by
    rw [neg_div, ← sub_eq_add_neg, sub_nonneg]; exact hdiff
  have hle : (-1 / 2 : ℝ) * (1 / (i : ℝ) + (-1) / ((i : ℝ) + 1)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by norm_num) hnonneg
  linarith

/-- For `r = 3`, `ξ = 2`, `0 < h`, and `f = 1`, replacing `x_{j - 1/2} - x_{j - 2}` by
`x_{j - 1/2} - x_{j - 3}` in the second Aitken–Neville numerator yields `5 / 4 ≠ 1`. -/
theorem printedAitkenStep_r3_xi2_ne {x₀ h : ℝ} (hh : 0 < h) (j : ℤ) :
    ((gridNode x₀ h (j + 2) - gridMidpoint x₀ h j) /
        (gridNode x₀ h (j + 2) - gridNode x₀ h (j - 3 + 2 - 1))) *
        (stencilPoly (fun _ ↦ (1 : ℝ)) x₀ h j 3 1).eval (gridMidpoint x₀ h j) +
      ((gridMidpoint x₀ h j - gridNode x₀ h (j - 3)) /
        (gridNode x₀ h (j + 2) - gridNode x₀ h (j - 3 + 2 - 1))) *
        (stencilPoly (fun _ ↦ (1 : ℝ)) x₀ h j 3 2).eval (gridMidpoint x₀ h j) = 5 / 4 ∧
      (5 / 4 : ℝ) ≠
        (stencilPoly (fun _ ↦ (1 : ℝ)) x₀ h j 4 2).eval (gridMidpoint x₀ h j) := by
  rw [stencilPoly_const hh.ne' 1, stencilPoly_const hh.ne' 1, stencilPoly_const hh.ne' 1]
  have hden : gridNode x₀ h (j + 2) - gridNode x₀ h (j - 3 + 2 - 1) = 4 * h := by
    simp only [gridNode_apply]; push_cast; ring
  have hnum1 : gridNode x₀ h (j + 2) - gridMidpoint x₀ h j = (5 / 2 : ℝ) * h := by
    simp only [gridNode_apply, gridMidpoint_apply]; push_cast; ring
  have hnum2 : gridMidpoint x₀ h j - gridNode x₀ h (j - 3) = (5 / 2 : ℝ) * h := by
    simp only [gridNode_apply, gridMidpoint_apply]; push_cast; ring
  rw [hden, hnum1, hnum2]
  constructor
  · field_simp [hh.ne']; norm_num
  · norm_num

/-- For `r = 3` and `l = b = 3` (outside Definition 3.1's `b ≤ r - 1`), the `(5, 3)` weights over
`k ∈ {0, 1, 2}` sum to `77 / 80 ≠ 1`, illustrating the `l ≤ r - 1` guard in
`optimalWeight_self_step_eq`. -/
theorem sum_optimalWeight_r3_a5_b3_ne_one :
    (∑ k ∈ Finset.range 3, optimalWeight 3 5 3 k) = 77 / 80 ∧
      (∑ k ∈ Finset.range 3, optimalWeight 3 5 3 k) ≠ 1 := by
  have hsum : (∑ k ∈ Finset.range 3, optimalWeight 3 5 3 k) = 77 / 80 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [optimalWeight_def]
    norm_num [Finset.prod_Ico_succ_top]
  exact ⟨hsum, by rw [hsum]; norm_num⟩

end FormalizationNotes

end Papers.arxiv_2010_00867
