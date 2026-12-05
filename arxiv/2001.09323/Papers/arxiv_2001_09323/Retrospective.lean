module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Redha Chellal, Farid Bencherif, Mohamed
   Mehbali, "Identity for generalized Bernoulli polynomials", arXiv:2001.09323,
   https://arxiv.org/abs/2001.09323v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_09323.MainIdentity

/-!
# Section 1 and Section 3: Historical and Umbral Bernoulli Identities

This module formalizes the classical and retrospective identities from Section 1 (lines 119–142)
and Section 3 (lines 322–526) of Redha Chellal, Farid Bencherif, and Mohamed Mehbali, *"Une
identité pour les polynômes de Bernoulli généralisés"* (`arXiv:2001.09323v1`), proved under
standard Lean axioms:

* **Section 1 and Agoh–Gessel**: the vanishing identity $S_{n,\ell,r}^{(1)}(1,0,0) = 0$,
  Gessel's explicit
  double-sum formulas for $S_{n,\ell,r}^{(1)}(m,0,0)$ in original and reflected forms, and the
  odd-$r$ symmetric identity in $\mathbb{C}$ and $\mathbb{Q}$;
* **Symmetry lemma and Aïder–Bencherif**: the
  even-degree antisymmetric cancellation lemma on $\sum_{k=1}^{m-1}$ for both natural and integer
  exponents, the printed and repaired Aïder–Bencherif terms `aiderBencherifTermPrinted` and
  `aiderBencherifTerm`, the repaired single-sum and `bernoulliSum` formulas for odd $r$, and a
  witness showing the discrepancies in the printed formula;
* **Classical recurrences (, , , , ,
  line 401, Vassilev–Missana, Neto)**: Cesàro self-duality, Lucas's and Kaneko's identities, the
  repaired classical recurrence for $B_{2n}$ alongside a witness for the printed coefficient on
  line 401, Vassilev–Missana's truncated identity, and Neto's generalized-order identity;
* **Gessel 2003 and Chen–Sun 2009**: Gessel's
  $r = 0$ formula, the three-way Gessel–Kaneko generalization together with a witness for the
  printed left-hand index of , and Chen–Sun's $r = 3$ identity together with a
  witness for the printed .

## Main declarations

- `Papers.arxiv_2001_09323.bernoulliSum_one_one_zero_zero`,
  `Papers.arxiv_2001_09323.gessel_bernoulliSum_reflected`,
  `Papers.arxiv_2001_09323.gessel_bernoulliSum_formula`,
  `Papers.arxiv_2001_09323.gessel_odd_bernoulli_sum`,
  `Papers.arxiv_2001_09323.gessel_odd_bernoulli_sum_rat`: Section 1 and Agoh–Gessel identities.
- `Papers.arxiv_2001_09323.sum_Ico_zpow_sub_zpow_eq_zero_of_even`,
  `Papers.arxiv_2001_09323.sum_Ico_pow_sub_pow_eq_zero_of_even`,
  `Papers.arxiv_2001_09323.aiderBencherifTermPrinted`,
  `Papers.arxiv_2001_09323.aiderBencherifTermPrinted_def`,
  `Papers.arxiv_2001_09323.aiderBencherifTermPrinted_one_zero`,
  `Papers.arxiv_2001_09323.aiderBencherifTerm`,
  `Papers.arxiv_2001_09323.aiderBencherifTerm_def`,
  `Papers.arxiv_2001_09323.aiderBencherifTerm_one_zero`,
  `Papers.arxiv_2001_09323.gessel_aider_bencherif_single_sum`,
  `Papers.arxiv_2001_09323.bernoulliSum_aider_bencherif_eq_two_mul`,
  `Papers.arxiv_2001_09323.counterexample_ges1_printed`: symmetry lemma and Aïder–Bencherif
  results.
- `Papers.arxiv_2001_09323.cesaro_bernoulli_self_dual`,
  `Papers.arxiv_2001_09323.bernoulliSum_one_zero_zero_one_zero_zero`,
  `Papers.arxiv_2001_09323.lucas_bernoulli_identity`,
  `Papers.arxiv_2001_09323.bernoulliSum_lucas_eq_zero`,
  `Papers.arxiv_2001_09323.lucas_succ_bernoulliSum_eq`,
  `Papers.arxiv_2001_09323.kaneko_bernoulli_recurrence`,
  `Papers.arxiv_2001_09323.bernoulli_two_mul_eq_neg_inv_sum`,
  `Papers.arxiv_2001_09323.counterexample_bernoulli_two_mul_printed_coeff`,
  `Papers.arxiv_2001_09323.vassilev_missana_identity`,
  `Papers.arxiv_2001_09323.vassilev_missana_bernoulliSum_eq`,
  `Papers.arxiv_2001_09323.retro_neto_bernoulliSum_eq_zero`,
  `Papers.arxiv_2001_09323.retro_neto_identity`: classical recurrences, Vassilev–Missana, and
  Neto identities.
- `Papers.arxiv_2001_09323.gessel_r_zero_bernoulliSum`,
  `Papers.arxiv_2001_09323.gesselKanekoTerm`,
  `Papers.arxiv_2001_09323.gesselKanekoTerm_def`,
  `Papers.arxiv_2001_09323.gesselKanekoTerm_zero`,
  `Papers.arxiv_2001_09323.gessel_kaneko_generalization`,
  `Papers.arxiv_2001_09323.counterexample_t24_lhs_index_printed`,
  `Papers.arxiv_2001_09323.chenSunTermPrinted`,
  `Papers.arxiv_2001_09323.chenSunTermPrinted_def`,
  `Papers.arxiv_2001_09323.chenSunTermPrinted_zero_zero`,
  `Papers.arxiv_2001_09323.chenSunTerm`,
  `Papers.arxiv_2001_09323.chenSunTerm_def`,
  `Papers.arxiv_2001_09323.chenSunTerm_zero_zero`,
  `Papers.arxiv_2001_09323.sum_chenSunTerm_eq_sum_aiderBencherifTerm`,
  `Papers.arxiv_2001_09323.chen_sun_r_three_single_sum`,
  `Papers.arxiv_2001_09323.chen_sun_r_three_bernoulliSum`,
  `Papers.arxiv_2001_09323.counterexample_c1_printed`: Gessel 2003 and Chen–Sun 2009 formulas.

## Source correspondence

Source file: `An_identity_for_generalized_bernoulli_polynomials.tex`
(`arXiv:2001.09323v1`, lines 119–142 and 322–526):

- Section 1,  (lines 119–122) and Section 3,  (lines 474–478):
  `bernoulliSum_one_one_zero_zero`.
- Section 1,  (lines 124–132): `gessel_bernoulliSum_formula`.
- Section 1,  (lines 134–141): `gessel_odd_bernoulli_sum`,
  `gessel_odd_bernoulli_sum_rat`.
- Section 3,  (lines 324–334): `gessel_bernoulliSum_reflected`.
- Section 3,  (lines 335–339): `sum_Ico_pow_sub_pow_eq_zero_of_even`,
  `sum_Ico_zpow_sub_zpow_eq_zero_of_even`.
- Section 3,  and  (lines 340–351): `aiderBencherifTermPrinted`,
  `aiderBencherifTerm`, `gessel_aider_bencherif_single_sum`,
  `bernoulliSum_aider_bencherif_eq_two_mul`, `counterexample_ges1_printed`.
- Section 3,  and display on line 365 (lines 358–366):
  `cesaro_bernoulli_self_dual`, `bernoulliSum_one_zero_zero_one_zero_zero`.
- Section 3,  and  (lines 372–382): `lucas_bernoulli_identity`,
  `bernoulliSum_lucas_eq_zero`.
- Section 3,  and  (lines 383–394): `lucas_succ_bernoulliSum_eq`,
  `kaneko_bernoulli_recurrence`.
- Section 3, line 401: `bernoulli_two_mul_eq_neg_inv_sum`,
  `counterexample_bernoulli_two_mul_printed_coeff`.
- Section 3, Vassilev–Missana (lines 434–446): `vassilev_missana_identity`,
  `vassilev_missana_bernoulliSum_eq`.
- Section 3, Neto (lines 460–472): `retro_neto_bernoulliSum_eq_zero`, `retro_neto_identity`.
- Section 3,  (lines 483–489): `gessel_r_zero_bernoulliSum`.
- Section 3,  (lines 495–507): `gesselKanekoTerm`, `gessel_kaneko_generalization`,
  `counterexample_t24_lhs_index_printed`.
- Section 3,  (lines 509–525): `chenSunTermPrinted`, `chenSunTerm`,
  `sum_chenSunTerm_eq_sum_aiderBencherifTerm`, `chen_sun_r_three_single_sum`,
  `chen_sun_r_three_bernoulliSum`, `counterexample_c1_printed`.

## Formalization Notes

Four discrepancies appear in Section 3 of `arXiv:2001.09323v1` (none of which affect the proofs in
Section 4):

1. **Equations  and  (lines 342–351)**: First, the middle summand in
   the printed definition `aiderBencherifTermPrinted` of $q_k(m, r, n)$ omits the sign factor
   $(-1)^{n + (r - 1)/2}$ arising from $k^{n + (r-1)/2} (k - m)^{n + (r-1)/2} =
   (-1)^{n + (r-1)/2} (k(m - k))^{n + (r-1)/2}$. Second,  writes
   $S_{n,n,r}^{(1)}(m, 0, 0) = \sum_{k=1}^{m-1} q_k(m, r, n)$ without the factor $\frac{1}{2}$ on
   the left-hand side (equivalently, $2$ on the right-hand side), since for odd $r$ the two
   identical sums in $S_{n,n,r}^{(1)}(m, 0, 0)$ add with $+1$. Both discrepancies are witnessed at
   $n = 2, r = 3, m = 2$ (`counterexample_ges1_printed`), while `aiderBencherifTerm` with the
   corrected sign satisfies both `gessel_aider_bencherif_single_sum` and
   `bernoulliSum_aider_bencherif_eq_two_mul`.
2. **Line 401**: The classical Bernoulli recurrence writes denominator $n + 1$ instead of $2n + 1$
   (and summation variable $k = 0$ with summand index $j$). The exact formula uses denominator
   $2n + 1$ (`bernoulli_two_mul_eq_neg_inv_sum`), and the printed coefficient $-1/(n + 1)$ disagrees
   at $n = 1$ (`counterexample_bernoulli_two_mul_printed_coeff`).
3. **Equation  (lines 498–502)**: The printed left-hand side writes
   $(n + 1) S_{n, n+1, 1}^{(1)}(m, 0, 0) := \sum_{k=0}^{n+1} m^{n+1-k} \binom{n+1}{k} (n+k+1)
   B_{n+k}$. The single sum equals both $(n + 1) S_{n, n+1, 0}^{(1)}(m, 0, 0)$ and
   $\frac{1}{2} S_{n, n, 1}^{(1)}(m, 0, 0)$ (`gessel_kaneko_generalization`), whereas
   $(n + 1) S_{n, n+1, 1}^{(1)}(m, 0, 0)$ differs at $n = 1, m = 2$
   (`counterexample_t24_lhs_index_printed`).
4. **Equation  (lines 511–525)**: Writing $p_k(m, 3, n)$ in terms of $q_k(m, 3, n)$
   and equating the single sum directly with $S_{n,n,3}^{(1)}(m, 0, 0)$ inherits both
   discrepancies of  and  at $r = 3$, as witnessed at $n = 2, m = 2$ by
   `counterexample_c1_printed`.
-/

@[expose] public section

namespace Papers.arxiv_2001_09323

open Finset

/-! ### 1. Section 1 and Agoh–Gessel identities -/

private lemma bernoulliSum_one_symm_eq_two_mul (n : ℕ) {r : ℕ} (hr : Odd r) (x : ℂ) :
    bernoulliSum 1 n n r x 0 0 =
      2 * ∑ k ∈ Finset.range (n + r + 1),
        x ^ (n + r - k) * (Nat.choose (n + r) k : ℂ) *
          (Nat.choose (n + k + r) r : ℂ) * (_root_.bernoulli (n + k) : ℂ) := by
  rw [bernoulliSum_one_zero_zero_eq]
  have hsign : (-1 : ℂ) ^ (n + n + r + 1) = 1 := by
    rw [show n + n + r + 1 = 2 * n + r + 1 by omega, pow_add, pow_add, pow_mul, pow_one,
      hr.neg_one_pow]
    norm_num
  rw [hsign, one_mul, two_mul]

/-- Vanishing of the bilateral classical Bernoulli sum at $x = 1, y = 0, z = 0$:
$S_{n,\ell,r}^{(1)}(1, 0, 0) = 0$. -/
theorem bernoulliSum_one_one_zero_zero (n ℓ r : ℕ) :
    bernoulliSum 1 n ℓ r 1 0 0 = 0 := by
  have h := bernoulliSum_one_shifted_eq 1 0 ℓ n r 0
  simpa using h

/-- Reflected explicit double-sum formula for $S_{n,\ell,r}^{(1)}(m, 0, 0)$ when $m \ge 1$ is
an integer:
$$S_{n,\ell,r}^{(1)}(m, 0, 0) = (r + 1) \sum_{k=1}^{m-1} \sum_{j=0}^{r+1}
  \binom{n + r}{j} \binom{\ell + r}{r + 1 - j} k^{n + r - j} (k - m)^{\ell + j - 1}.$$ -/
theorem gessel_bernoulliSum_reflected (n ℓ r : ℕ) {m : ℤ} (hm : 1 ≤ m) :
    bernoulliSum 1 n ℓ r (m : ℂ) 0 0 =
      ((r + 1 : ℕ) : ℂ) *
        ∑ k ∈ Finset.Ico (1 : ℤ) m, ∑ j ∈ Finset.range (r + 2),
          (Nat.choose (n + r) j : ℂ) * (Nat.choose (ℓ + r) (r + 1 - j) : ℂ) *
            (k : ℂ) ^ ((n : ℤ) + (r : ℤ) - (j : ℤ)) *
              ((k - m : ℤ) : ℂ) ^ ((ℓ : ℤ) + (j : ℤ) - 1) := by
  let s : ℕ := (m - 1).toNat
  have hs : (s : ℤ) = m - 1 := Int.toNat_of_nonneg (by omega)
  have hshift := bernoulliSum_one_shifted_eq (m : ℂ) 0 ℓ n r s
  have hz : 1 + (s : ℂ) - (m : ℂ) - 0 = 0 := by
    have hsc : (s : ℂ) = (m : ℂ) - 1 := by exact_mod_cast hs
    rw [hsc]
    ring
  rw [hz] at hshift
  rw [hshift]
  refine congrArg (((r + 1 : ℕ) : ℂ) * ·) ?_
  refine Finset.sum_nbij (fun k : ℕ ↦ m - (k : ℤ)) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_Ico]
    omega
  · intro a _ b _ hab
    exact Int.ofNat.inj (sub_right_inj.mp hab)
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_Ico] at hk
    refine ⟨(m - k).toNat, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_Icc]
      omega
    · dsimp only
      rw [Int.toNat_of_nonneg (by omega)]
      ring
  · intro k _
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : (0 : ℂ) - (k : ℂ) = ((m - (k : ℤ) - m : ℤ) : ℂ) := by
      push_cast
      ring
    have h2 : (0 : ℂ) + (m : ℂ) - (k : ℂ) = ((m - (k : ℤ) : ℤ) : ℂ) := by
      push_cast
      ring
    rw [h1, h2]
    ring

/-- Gessel's original explicit double-sum formula for $S_{n,\ell,r}^{(1)}(m, 0, 0)$ when
$m \ge 1$ is an integer:
$$S_{n,\ell,r}^{(1)}(m, 0, 0) = (r + 1) \sum_{k=1}^{m-1} \sum_{j=0}^{r+1}
  (-1)^{\ell + j - 1} \binom{n + r}{j} \binom{\ell + r}{r + 1 - j}
  k^{\ell + j - 1} (m - k)^{n + r - j}.$$ -/
theorem gessel_bernoulliSum_formula (n ℓ r : ℕ) {m : ℤ} (hm : 1 ≤ m) :
    bernoulliSum 1 n ℓ r (m : ℂ) 0 0 =
      ((r + 1 : ℕ) : ℂ) *
        ∑ k ∈ Finset.Ico (1 : ℤ) m, ∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ ((ℓ : ℤ) + (j : ℤ) - 1) *
            (Nat.choose (n + r) j : ℂ) * (Nat.choose (ℓ + r) (r + 1 - j) : ℂ) *
              (k : ℂ) ^ ((ℓ : ℤ) + (j : ℤ) - 1) *
                ((m - k : ℤ) : ℂ) ^ ((n : ℤ) + (r : ℤ) - (j : ℤ)) := by
  let s : ℕ := (m - 1).toNat
  have hs : (s : ℤ) = m - 1 := Int.toNat_of_nonneg (by omega)
  have hshift := bernoulliSum_one_shifted_eq (m : ℂ) 0 ℓ n r s
  have hz : 1 + (s : ℂ) - (m : ℂ) - 0 = 0 := by
    have hsc : (s : ℂ) = (m : ℂ) - 1 := by exact_mod_cast hs
    rw [hsc]
    ring
  rw [hz] at hshift
  rw [hshift]
  refine congrArg (((r + 1 : ℕ) : ℂ) * ·) ?_
  refine Finset.sum_nbij (fun k : ℕ ↦ (k : ℤ)) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_Ico]
    omega
  · intro a _ b _ hab
    exact Nat.cast_injective hab
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_Ico] at hk
    refine ⟨k.toNat, ?_, Int.toNat_of_nonneg (by omega)⟩
    rw [Finset.mem_coe, Finset.mem_Icc]
    omega
  · intro k _
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Int.cast_natCast]
    have h1 : ((0 : ℂ) - (k : ℂ)) ^ ((ℓ : ℤ) + (j : ℤ) - 1) =
        (-1 : ℂ) ^ ((ℓ : ℤ) + (j : ℤ) - 1) * (k : ℂ) ^ ((ℓ : ℤ) + (j : ℤ) - 1) := by
      rw [zero_sub, neg_eq_neg_one_mul, mul_zpow]
    have h2 : (0 : ℂ) + (m : ℂ) - (k : ℂ) = ((m - (k : ℤ) : ℤ) : ℂ) := by
      push_cast
      ring
    rw [h1, h2]
    ring

/-- Gessel's odd-$r$ symmetric classical Bernoulli identity over $\mathbb{C}$ for $m \ge 1$. -/
theorem gessel_odd_bernoulli_sum (n : ℕ) {r : ℕ} (hr : Odd r) {m : ℤ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.range (n + r + 1),
      (m : ℂ) ^ (n + r - k) * (Nat.choose (n + r) k : ℂ) *
        (Nat.choose (n + k + r) r : ℂ) * (_root_.bernoulli (n + k) : ℂ) =
    (((r + 1 : ℕ) : ℂ) / 2) *
      ∑ k ∈ Finset.Ico (1 : ℤ) m, ∑ j ∈ Finset.range (r + 2),
        (Nat.choose (n + r) j : ℂ) * (Nat.choose (n + r) (r + 1 - j) : ℂ) *
          (k : ℂ) ^ ((j : ℤ) + (n : ℤ) - 1) *
            ((k - m : ℤ) : ℂ) ^ ((n : ℤ) + (r : ℤ) - (j : ℤ)) := by
  have href := gessel_bernoulliSum_reflected n n r hm
  rw [bernoulliSum_one_symm_eq_two_mul n hr] at href
  have hsum :
      ∑ k ∈ Finset.Ico (1 : ℤ) m, ∑ j ∈ Finset.range (r + 2),
        (Nat.choose (n + r) j : ℂ) * (Nat.choose (n + r) (r + 1 - j) : ℂ) *
          (k : ℂ) ^ ((n : ℤ) + (r : ℤ) - (j : ℤ)) *
            ((k - m : ℤ) : ℂ) ^ ((n : ℤ) + (j : ℤ) - 1) =
      ∑ k ∈ Finset.Ico (1 : ℤ) m, ∑ j ∈ Finset.range (r + 2),
        (Nat.choose (n + r) j : ℂ) * (Nat.choose (n + r) (r + 1 - j) : ℂ) *
          (k : ℂ) ^ ((j : ℤ) + (n : ℤ) - 1) *
            ((k - m : ℤ) : ℂ) ^ ((n : ℤ) + (r : ℤ) - (j : ℤ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub1 : r + 2 - 1 - j = r + 1 - j := by omega
    have hsub2 : r + 1 - (r + 1 - j) = j := by omega
    have hcast : ((r + 1 - j : ℕ) : ℤ) = (r : ℤ) + 1 - (j : ℤ) := by omega
    simp only [hsub1]
    rw [hsub2, hcast]
    have he1 : (n : ℤ) + (r : ℤ) - ((r : ℤ) + 1 - (j : ℤ)) = (j : ℤ) + (n : ℤ) - 1 := by omega
    have he2 : (n : ℤ) + ((r : ℤ) + 1 - (j : ℤ)) - 1 = (n : ℤ) + (r : ℤ) - (j : ℤ) := by omega
    rw [he1, he2]
    ring
  rw [hsum] at href
  linear_combination (1 / 2 : ℂ) * href

/-- Gessel's odd-$r$ symmetric classical Bernoulli identity over $\mathbb{Q}$ for $m \ge 1$. -/
theorem gessel_odd_bernoulli_sum_rat (n : ℕ) {r : ℕ} (hr : Odd r) {m : ℤ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.range (n + r + 1),
      (m : ℚ) ^ (n + r - k) * (Nat.choose (n + r) k : ℚ) *
        (Nat.choose (n + k + r) r : ℚ) * _root_.bernoulli (n + k) =
    (((r + 1 : ℕ) : ℚ) / 2) *
      ∑ k ∈ Finset.Ico (1 : ℤ) m, ∑ j ∈ Finset.range (r + 2),
        (Nat.choose (n + r) j : ℚ) * (Nat.choose (n + r) (r + 1 - j) : ℚ) *
          (k : ℚ) ^ ((j : ℤ) + (n : ℤ) - 1) *
            ((k - m : ℤ) : ℚ) ^ ((n : ℤ) + (r : ℤ) - (j : ℤ)) := by
  apply Rat.cast_injective (α := ℂ)
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_zpow, Rat.cast_natCast,
    Rat.cast_intCast, Rat.cast_div, Rat.cast_ofNat]
  exact gessel_odd_bernoulli_sum n hr hm

/-! ### 2. Symmetry lemma and Aïder–Bencherif formula -/

private lemma sum_Ico_reflect_int (m : ℤ) (f : ℤ → ℂ) :
    ∑ k ∈ Finset.Ico (1 : ℤ) m, f k = ∑ k ∈ Finset.Ico (1 : ℤ) m, f (m - k) := by
  refine Finset.sum_nbij (fun k ↦ m - k) ?_ ?_ ?_ fun k _ ↦ by rw [sub_sub_cancel]
  · intro k hk
    rw [Finset.mem_Ico] at hk ⊢
    omega
  · intro a _ b _ hab
    exact sub_right_inj.mp hab
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_Ico] at hk
    refine ⟨m - k, ?_, sub_sub_cancel m k⟩
    rw [Finset.mem_coe, Finset.mem_Ico]
    omega

/-- Integer-exponent symmetry cancellation on $\sum_{k=1}^{m-1}$ when $a + b$ is even:
$\sum_{k=1}^{m-1} \bigl(k^a (k - m)^b - k^b (k - m)^a\bigr) = 0$. -/
theorem sum_Ico_zpow_sub_zpow_eq_zero_of_even {a b : ℤ} (hab : Even (a + b)) (m : ℤ) :
    ∑ k ∈ Finset.Ico (1 : ℤ) m,
      ((k : ℂ) ^ a * ((k - m : ℤ) : ℂ) ^ b - (k : ℂ) ^ b * ((k - m : ℤ) : ℂ) ^ a) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  nth_rw 1 [sum_Ico_reflect_int m]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : ((m - k : ℤ) : ℂ) = -((k - m : ℤ) : ℂ) := by
    push_cast
    ring
  have h2 : (((m - k) - m : ℤ) : ℂ) = -(k : ℂ) := by
    push_cast
    ring
  rw [h1, h2, neg_eq_neg_one_mul ((k - m : ℤ) : ℂ), neg_eq_neg_one_mul (k : ℂ),
    mul_zpow, mul_zpow]
  have hneg1 : (-1 : ℂ) ^ a * (-1 : ℂ) ^ b = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    obtain ⟨t, ht⟩ := hab
    rw [ht, ← two_mul, zpow_mul]
    norm_num
  calc
    (-1 : ℂ) ^ a * ((k - m : ℤ) : ℂ) ^ a * ((-1 : ℂ) ^ b * (k : ℂ) ^ b)
        = ((-1 : ℂ) ^ a * (-1 : ℂ) ^ b) * ((k : ℂ) ^ b * ((k - m : ℤ) : ℂ) ^ a) := by ring
    _ = (k : ℂ) ^ b * ((k - m : ℤ) : ℂ) ^ a := by rw [hneg1, one_mul]

/-- Natural-exponent symmetry cancellation on $\sum_{k=1}^{m-1}$ when $r + s$ is even:
$\sum_{k=1}^{m-1} \bigl(k^r (k - m)^s - k^s (k - m)^r\bigr) = 0$. -/
theorem sum_Ico_pow_sub_pow_eq_zero_of_even {r s : ℕ} (hrs : Even (r + s)) (m : ℤ) :
    ∑ k ∈ Finset.Ico (1 : ℤ) m,
      ((k : ℂ) ^ r * ((k - m : ℤ) : ℂ) ^ s - (k : ℂ) ^ s * ((k - m : ℤ) : ℂ) ^ r) = 0 := by
  have hz := sum_Ico_zpow_sub_zpow_eq_zero_of_even (a := (r : ℤ)) (b := (s : ℤ))
    (by exact_mod_cast hrs) m
  simpa only [zpow_natCast] using hz

/-- Printed form of the Aïder–Bencherif summand $q_k(m, r, n)$ from  (omitting
the sign $(-1)^{n + (r - 1)/2}$ on the middle summand). -/
noncomputable def aiderBencherifTermPrinted (m : ℤ) (r n : ℕ) (k : ℤ) : ℂ :=
  (((r + 1 : ℕ) : ℂ) / 2) * (Nat.choose (n + r) ((r + 1) / 2) : ℂ) ^ 2 *
      ((k * (m - k) : ℤ) : ℂ) ^ (n + (r - 1) / 2) +
    ((r + 1 : ℕ) : ℂ) *
      ∑ j ∈ Finset.range ((r - 1) / 2 + 1),
        (Nat.choose (n + r) j : ℂ) * (Nat.choose (n + r) (r + 1 - j) : ℂ) *
          (k : ℂ) ^ ((j : ℤ) + (n : ℤ) - 1) *
            ((k - m : ℤ) : ℂ) ^ ((n : ℤ) + (r : ℤ) - (j : ℤ))

/-- Definitional formula for `aiderBencherifTermPrinted`. -/
theorem aiderBencherifTermPrinted_def (m : ℤ) (r n : ℕ) (k : ℤ) :
    aiderBencherifTermPrinted m r n k =
      (((r + 1 : ℕ) : ℂ) / 2) * (Nat.choose (n + r) ((r + 1) / 2) : ℂ) ^ 2 *
          ((k * (m - k) : ℤ) : ℂ) ^ (n + (r - 1) / 2) +
        ((r + 1 : ℕ) : ℂ) *
          ∑ j ∈ Finset.range ((r - 1) / 2 + 1),
            (Nat.choose (n + r) j : ℂ) * (Nat.choose (n + r) (r + 1 - j) : ℂ) *
              (k : ℂ) ^ ((j : ℤ) + (n : ℤ) - 1) *
                ((k - m : ℤ) : ℂ) ^ ((n : ℤ) + (r : ℤ) - (j : ℤ)) := rfl

/-- Evaluation of `aiderBencherifTermPrinted` at $r = 1, n = 0$. -/
@[simp, grind =]
theorem aiderBencherifTermPrinted_one_zero (m k : ℤ) :
    aiderBencherifTermPrinted m 1 0 k = 1 := by
  rw [aiderBencherifTermPrinted_def]
  norm_num

/-- Repaired Aïder–Bencherif summand including the sign $(-1)^{n + (r - 1)/2}$ on the middle
summand. -/
noncomputable def aiderBencherifTerm (m : ℤ) (r n : ℕ) (k : ℤ) : ℂ :=
  (((r + 1 : ℕ) : ℂ) / 2) * (Nat.choose (n + r) ((r + 1) / 2) : ℂ) ^ 2 *
      (-1 : ℂ) ^ (n + (r - 1) / 2) * ((k * (m - k) : ℤ) : ℂ) ^ (n + (r - 1) / 2) +
    ((r + 1 : ℕ) : ℂ) *
      ∑ j ∈ Finset.range ((r - 1) / 2 + 1),
        (Nat.choose (n + r) j : ℂ) * (Nat.choose (n + r) (r + 1 - j) : ℂ) *
          (k : ℂ) ^ ((j : ℤ) + (n : ℤ) - 1) *
            ((k - m : ℤ) : ℂ) ^ ((n : ℤ) + (r : ℤ) - (j : ℤ))

/-- Definitional formula for `aiderBencherifTerm`. -/
theorem aiderBencherifTerm_def (m : ℤ) (r n : ℕ) (k : ℤ) :
    aiderBencherifTerm m r n k =
      (((r + 1 : ℕ) : ℂ) / 2) * (Nat.choose (n + r) ((r + 1) / 2) : ℂ) ^ 2 *
          (-1 : ℂ) ^ (n + (r - 1) / 2) * ((k * (m - k) : ℤ) : ℂ) ^ (n + (r - 1) / 2) +
        ((r + 1 : ℕ) : ℂ) *
          ∑ j ∈ Finset.range ((r - 1) / 2 + 1),
            (Nat.choose (n + r) j : ℂ) * (Nat.choose (n + r) (r + 1 - j) : ℂ) *
              (k : ℂ) ^ ((j : ℤ) + (n : ℤ) - 1) *
                ((k - m : ℤ) : ℂ) ^ ((n : ℤ) + (r : ℤ) - (j : ℤ)) := rfl

/-- Evaluation of `aiderBencherifTerm` at $r = 1, n = 0$. -/
@[simp, grind =]
theorem aiderBencherifTerm_one_zero (m k : ℤ) :
    aiderBencherifTerm m 1 0 k = 1 := by
  rw [aiderBencherifTerm_def]
  norm_num

/-- Repaired single-sum Aïder–Bencherif identity for odd $r$ and $m \ge 1$:
$$\sum_{k=0}^{n+r} m^{n+r-k} \binom{n+r}{k} \binom{n+k+r}{r} B_{n+k} =
  \sum_{k=1}^{m-1} q_k^{\mathrm{rep}}(m, r, n).$$ -/
theorem gessel_aider_bencherif_single_sum (n : ℕ) {r : ℕ} (hr : Odd r) {m : ℤ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.range (n + r + 1),
      (m : ℂ) ^ (n + r - k) * (Nat.choose (n + r) k : ℂ) *
        (Nat.choose (n + k + r) r : ℂ) * (_root_.bernoulli (n + k) : ℂ) =
      ∑ k ∈ Finset.Ico (1 : ℤ) m, aiderBencherifTerm m r n k := by
  rw [gessel_odd_bernoulli_sum n hr hm]
  obtain ⟨t, rfl⟩ := hr
  have ht1 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
  have ht2 : (2 * t + 1 - 1) / 2 = t := by omega
  let f : ℕ → ℤ → ℂ := fun j k ↦
    (Nat.choose (n + (2 * t + 1)) j : ℂ) *
      (Nat.choose (n + (2 * t + 1)) (2 * t + 1 + 1 - j) : ℂ) *
      (k : ℂ) ^ ((j : ℤ) + (n : ℤ) - 1) *
      ((k - m : ℤ) : ℂ) ^ ((n : ℤ) + ((2 * t + 1 : ℕ) : ℤ) - (j : ℤ))
  have hsplit :
      ∑ k ∈ Finset.Ico (1 : ℤ) m, ∑ j ∈ Finset.range (2 * t + 1 + 2), f j k =
        (∑ k ∈ Finset.Ico (1 : ℤ) m, f (t + 1) k) +
          2 * ∑ k ∈ Finset.Ico (1 : ℤ) m, ∑ j ∈ Finset.range (t + 1), f j k := by
    have hsplit_inner : ∀ k : ℤ,
        ∑ j ∈ Finset.range (2 * t + 1 + 2), f j k =
          f (t + 1) k + ∑ j ∈ Finset.range (t + 1), f j k +
            ∑ j ∈ Finset.range (t + 1), f (2 * t + 2 - j) k := by
      intro k
      have hrw : 2 * t + 1 + 2 = (t + 1) + (t + 2) := by omega
      rw [hrw, Finset.sum_range_add]
      conv_lhs => arg 2; rw [Finset.sum_range_succ']
      have hmid : f (t + 1 + 0) k = f (t + 1) k := by simp
      have htail :
          ∑ x ∈ Finset.range (t + 1), f (t + 1 + (x + 1)) k =
            ∑ j ∈ Finset.range (t + 1), f (2 * t + 2 - j) k := by
        rw [← Finset.sum_range_reflect (fun j ↦ f (2 * t + 2 - j) k) (t + 1)]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjle : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        congr 1
        omega
      rw [hmid, htail]
      ring
    simp_rw [hsplit_inner, Finset.sum_add_distrib]
    have hsymm :
        ∑ k ∈ Finset.Ico (1 : ℤ) m, ∑ j ∈ Finset.range (t + 1), f (2 * t + 2 - j) k =
          ∑ k ∈ Finset.Ico (1 : ℤ) m, ∑ j ∈ Finset.range (t + 1), f j k := by
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.Ico (1 : ℤ) m)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have heven : Even (((j : ℤ) + (n : ℤ) - 1) + ((n : ℤ) + ((2 * t + 1 : ℕ) : ℤ) - j)) := by
        refine ⟨(n : ℤ) + (t : ℤ), ?_⟩
        push_cast
        ring
      have hzero := sum_Ico_zpow_sub_zpow_eq_zero_of_even heven m
      rw [Finset.sum_sub_distrib, sub_eq_zero] at hzero
      have hterm :
          (∑ k ∈ Finset.Ico (1 : ℤ) m, f (2 * t + 2 - j) k) =
            (Nat.choose (n + (2 * t + 1)) j : ℂ) *
              (Nat.choose (n + (2 * t + 1)) (2 * t + 1 + 1 - j) : ℂ) *
              ∑ k ∈ Finset.Ico (1 : ℤ) m,
                (k : ℂ) ^ ((n : ℤ) + ((2 * t + 1 : ℕ) : ℤ) - j) *
                  ((k - m : ℤ) : ℂ) ^ ((j : ℤ) + (n : ℤ) - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [f]
        have hc1 : 2 * t + 1 + 1 - (2 * t + 2 - j) = j := by omega
        have hcast : ((2 * t + 2 - j : ℕ) : ℤ) = 2 * (t : ℤ) + 2 - (j : ℤ) := by omega
        have he1 : (2 * (t : ℤ) + 2 - (j : ℤ)) + (n : ℤ) - 1 =
            (n : ℤ) + ((2 * t + 1 : ℕ) : ℤ) - (j : ℤ) := by
          push_cast
          ring
        have he2 : (n : ℤ) + ((2 * t + 1 : ℕ) : ℤ) - (2 * (t : ℤ) + 2 - (j : ℤ)) =
            (j : ℤ) + (n : ℤ) - 1 := by
          push_cast
          ring
        rw [hc1, hcast, he1, he2]
        ring
      have hterm2 :
          (∑ k ∈ Finset.Ico (1 : ℤ) m, f j k) =
            (Nat.choose (n + (2 * t + 1)) j : ℂ) *
              (Nat.choose (n + (2 * t + 1)) (2 * t + 1 + 1 - j) : ℂ) *
              ∑ k ∈ Finset.Ico (1 : ℤ) m,
                (k : ℂ) ^ ((j : ℤ) + (n : ℤ) - 1) *
                  ((k - m : ℤ) : ℂ) ^ ((n : ℤ) + ((2 * t + 1 : ℕ) : ℤ) - (j : ℤ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [f]
        ring
      rw [hterm, hterm2, hzero]
    rw [hsymm]
    ring
  change (((2 * t + 1 + 1 : ℕ) : ℂ) / 2) *
      ∑ k ∈ Finset.Ico (1 : ℤ) m, ∑ j ∈ Finset.range (2 * t + 1 + 2), f j k = _
  rw [hsplit, mul_add, ← mul_assoc _ 2, div_mul_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [aiderBencherifTerm_def, ht1, ht2]
  have hmid :
      (((2 * t + 1 + 1 : ℕ) : ℂ) / 2) * f (t + 1) k =
        (((2 * t + 1 + 1 : ℕ) : ℂ) / 2) * (Nat.choose (n + (2 * t + 1)) (t + 1) : ℂ) ^ 2 *
          (-1 : ℂ) ^ (n + t) * ((k * (m - k) : ℤ) : ℂ) ^ (n + t) := by
    simp only [f]
    have hsub : 2 * t + 1 + 1 - (t + 1) = t + 1 := by omega
    have he1 : ((t + 1 : ℕ) : ℤ) + (n : ℤ) - 1 = ((n + t : ℕ) : ℤ) := by
      push_cast
      ring
    have he2 : (n : ℤ) + ((2 * t + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) = ((n + t : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hsub, he1, he2, zpow_natCast, zpow_natCast]
    have hprod : (k : ℂ) ^ (n + t) * ((k - m : ℤ) : ℂ) ^ (n + t) =
        (-1 : ℂ) ^ (n + t) * ((k * (m - k) : ℤ) : ℂ) ^ (n + t) := by
      have hkm : (k : ℂ) * ((k - m : ℤ) : ℂ) = (-1 : ℂ) * ((k * (m - k) : ℤ) : ℂ) := by
        push_cast
        ring
      rw [← mul_pow, hkm, mul_pow]
    rw [mul_assoc _ ((k : ℂ) ^ (n + t)), hprod]
    ring
  rw [hmid]

/-- Repaired Aïder–Bencherif formula for $S_{n,n,r}^{(1)}(m, 0, 0)$ when $r$ is odd and
$m \ge 1$: $S_{n,n,r}^{(1)}(m, 0, 0) = 2 \sum_{k=1}^{m-1} q_k^{\mathrm{rep}}(m, r, n)$. -/
theorem bernoulliSum_aider_bencherif_eq_two_mul (n : ℕ) {r : ℕ} (hr : Odd r) {m : ℤ}
    (hm : 1 ≤ m) :
    bernoulliSum 1 n n r (m : ℂ) 0 0 =
      2 * ∑ k ∈ Finset.Ico (1 : ℤ) m, aiderBencherifTerm m r n k := by
  rw [bernoulliSum_one_symm_eq_two_mul n hr, gessel_aider_bencherif_single_sum n hr hm]

/-- Concrete witness at $n = 2, r = 3, m = 2$ showing that the printed Aïder–Bencherif sum
with `aiderBencherifTermPrinted` disagrees with both $S_{2,2,3}^{(1)}(2, 0, 0)$ and the single
sum $\sum_{k=0}^{5} 2^{5-k} \binom{5}{k} \binom{k+5}{3} B_{k+2}$. -/
theorem counterexample_ges1_printed :
    bernoulliSum 1 2 2 3 (2 : ℂ) 0 0 ≠
        ∑ k ∈ Finset.Ico (1 : ℤ) 2, aiderBencherifTermPrinted 2 3 2 k ∧
      (∑ k ∈ Finset.range 6,
          (2 : ℂ) ^ (5 - k) * (Nat.choose 5 k : ℂ) * (Nat.choose (k + 5) 3 : ℂ) *
            (_root_.bernoulli (2 + k) : ℂ)) ≠
        ∑ k ∈ Finset.Ico (1 : ℤ) 2, aiderBencherifTermPrinted 2 3 2 k := by
  have hIco : ∀ f : ℤ → ℂ, ∑ k ∈ Finset.Ico (1 : ℤ) 2, f k = f 1 := fun f ↦ by
    rw [show Finset.Ico (1 : ℤ) 2 = {1} by decide, Finset.sum_singleton]
  have hc52 : Nat.choose 5 2 = 10 := by decide
  have hc53 : Nat.choose 5 3 = 10 := by decide
  have hS := bernoulliSum_aider_bencherif_eq_two_mul 2 (by decide : Odd 3) (by decide : (1 : ℤ) ≤ 2)
  have hsingle := gessel_aider_bencherif_single_sum 2 (by decide : Odd 3) (by decide : (1 : ℤ) ≤ 2)
  have hrep : ∑ k ∈ Finset.Ico (1 : ℤ) 2, aiderBencherifTerm 2 3 2 k = (-20 : ℂ) := by
    rw [hIco]
    norm_num [aiderBencherifTerm_def, Finset.sum_range_succ, hc52, hc53]
  have hprt : ∑ k ∈ Finset.Ico (1 : ℤ) 2, aiderBencherifTermPrinted 2 3 2 k = (380 : ℂ) := by
    rw [hIco]
    norm_num [aiderBencherifTermPrinted_def, Finset.sum_range_succ, hc52, hc53]
  rw [hrep] at hS hsingle
  rw [show (2 : ℂ) = ((2 : ℤ) : ℂ) by norm_num, hS, hprt]
  refine ⟨by norm_num, ?_⟩
  have hidx : ∀ k : ℕ, 2 + k + 3 = k + (2 + 3) := fun k ↦ by omega
  simp_rw [hidx] at hsingle
  rw [show (5 : ℕ) = 2 + 3 by rfl, show (6 : ℕ) = 2 + 3 + 1 by rfl, hsingle]
  norm_num

/-! ### 3. Classical recurrences, Vassilev–Missana, and Neto (, ,
, , , line 401) -/

/-- Cesàro self-duality of classical Bernoulli numbers:
$\sum_{k=0}^n \binom{n}{k} B_k = (-1)^n B_n$. -/
theorem cesaro_bernoulli_self_dual (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * _root_.bernoulli k =
      (-1 : ℚ) ^ n * _root_.bernoulli n := by
  rw [sum_choose_bernoulli_eq, neg_one_pow_mul_bernoulli_eq]

/-- Vanishing of $S_{n,0,0}^{(1)}(1, 0, 0)$ (line 365). -/
theorem bernoulliSum_one_zero_zero_one_zero_zero (n : ℕ) :
    bernoulliSum 1 n 0 0 1 0 0 = 0 :=
  bernoulliSum_one_one_zero_zero n 0 0

/-- Lucas's 1880 Bernoulli identity:
$\sum_{k=0}^n \binom{n}{k} B_{\ell + k} + (-1)^{\ell + n + 1}
  \sum_{k=0}^\ell \binom{\ell}{k} B_{n + k} = 0$. -/
theorem lucas_bernoulli_identity (n ℓ : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * _root_.bernoulli (ℓ + k)) +
      (-1 : ℚ) ^ (ℓ + n + 1) *
        ∑ k ∈ Finset.range (ℓ + 1), (ℓ.choose k : ℚ) * _root_.bernoulli (n + k) = 0 := by
  apply Rat.cast_injective (α := ℂ)
  have h := bernoulliSum_one_one_zero_zero n ℓ 0
  rw [bernoulliSum_one_zero_zero_eq] at h
  push_cast
  simpa using h

/-- Bilateral sum formulation of Lucas's identity:
$S_{n,\ell,0}^{(1)}(1, 0, 0) = 0$. -/
theorem bernoulliSum_lucas_eq_zero (n ℓ : ℕ) :
    bernoulliSum 1 n ℓ 0 1 0 0 = 0 :=
  bernoulliSum_one_one_zero_zero n ℓ 0

/-- Lucas's identity at $\ell = n + 1$, giving both
$(n + 1) S_{n, n+1, 0}^{(1)}(1, 0, 0) = \sum_{k=0}^{n+1} \binom{n+1}{k}(n+k+1) B_{n+k}$ in
$\mathbb{C}$ and the vanishing of that sum in $\mathbb{Q}$. -/
theorem lucas_succ_bernoulliSum_eq (n : ℕ) :
    ((n + 1 : ℕ) : ℂ) * bernoulliSum 1 n (n + 1) 0 1 0 0 =
        ∑ k ∈ Finset.range (n + 2),
          (Nat.choose (n + 1) k : ℂ) * ((n + k + 1 : ℕ) : ℂ) *
            (_root_.bernoulli (n + k) : ℂ) ∧
      ∑ k ∈ Finset.range (n + 2),
        ((n + 1).choose k : ℚ) * ((n + k + 1 : ℕ) : ℚ) * _root_.bernoulli (n + k) = 0 := by
  have hsplit :
      ((n + 1 : ℕ) : ℂ) * bernoulliSum 1 n (n + 1) 0 1 0 0 =
        ∑ k ∈ Finset.range (n + 2),
          (Nat.choose (n + 1) k : ℂ) * ((n + k + 1 : ℕ) : ℂ) *
            (_root_.bernoulli (n + k) : ℂ) := by
    rw [bernoulliSum_one_zero_zero_eq]
    have hsign : (-1 : ℂ) ^ (n + 1 + n + 0 + 1) = 1 := by
      rw [show n + 1 + n + 0 + 1 = 2 * (n + 1) by omega, pow_mul]
      norm_num
    simp only [add_zero, one_pow, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
      hsign, mul_add]
    have hreindex :
        ((n + 1 : ℕ) : ℂ) * ∑ k ∈ Finset.range (n + 1),
            (Nat.choose n k : ℂ) * (_root_.bernoulli (n + 1 + k) : ℂ) =
          ∑ k ∈ Finset.range (n + 2),
            (k : ℂ) * (Nat.choose (n + 1) k : ℂ) * (_root_.bernoulli (n + k) : ℂ) := by
      rw [Finset.mul_sum]
      symm
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmul : (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
        by_cases hkn : k ≤ n
        · have hpos : 0 < k.factorial * (n - k).factorial :=
            Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k))
          apply Nat.eq_of_mul_eq_mul_right hpos
          have hL : (n + 1).choose (k + 1) * (k + 1).factorial * (n + 1 - (k + 1)).factorial =
              (n + 1).factorial :=
            Nat.choose_mul_factorial_mul_factorial (by omega)
          have hR : n.choose k * k.factorial * (n - k).factorial = n.factorial :=
            Nat.choose_mul_factorial_mul_factorial hkn
          calc
            (k + 1) * (n + 1).choose (k + 1) * (k.factorial * (n - k).factorial)
                = (n + 1).choose (k + 1) * ((k + 1) * k.factorial) *
                    (n + 1 - (k + 1)).factorial := by
                  rw [show n + 1 - (k + 1) = n - k by omega]
                  ring
            _ = (n + 1).factorial := by
                  rw [← Nat.factorial_succ, hL]
            _ = (n + 1) * n.factorial := Nat.factorial_succ n
            _ = (n + 1) * (n.choose k * k.factorial * (n - k).factorial) := by rw [← hR]
            _ = (n + 1) * n.choose k * (k.factorial * (n - k).factorial) := by ring
        · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
            mul_zero, mul_zero]
      have hmulC : ((k + 1 : ℕ) : ℂ) * (Nat.choose (n + 1) (k + 1) : ℂ) =
          ((n + 1 : ℕ) : ℂ) * (Nat.choose n k : ℂ) := by
        exact_mod_cast hmul
      rw [mul_assoc _ (Nat.choose (n + 1) (k + 1) : ℂ), ← mul_assoc ((k + 1 : ℕ) : ℂ), hmulC,
        show n + (k + 1) = n + 1 + k by omega]
      ring
    rw [hreindex, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring
  refine ⟨hsplit, ?_⟩
  apply Rat.cast_injective (α := ℂ)
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, Rat.cast_zero]
  rw [← hsplit, bernoulliSum_lucas_eq_zero, mul_zero]

/-- Kaneko's 1995 Bernoulli recurrence for $n \ge 1$:
$\sum_{k=0}^n \binom{n + 1}{k} (n + k + 1) B_{n + k} = 0$. -/
theorem kaneko_bernoulli_recurrence {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
      ((n + 1).choose k : ℚ) * ((n + k + 1 : ℕ) : ℚ) * _root_.bernoulli (n + k) = 0 := by
  have h := (lucas_succ_bernoulliSum_eq n).2
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul,
    show n + (n + 1) = 2 * n + 1 by omega, bernoulli_two_mul_add_one_eq_zero hn, mul_zero,
    add_zero] at h
  exact h

/-- Repaired classical recurrence for $B_{2n}$ ($n \ge 1$) from line 401:
$B_{2n} = \frac{-1}{2n + 1} \sum_{j=0}^{2n - 1} \binom{2n + 1}{j} B_j$. -/
theorem bernoulli_two_mul_eq_neg_inv_sum {n : ℕ} (hn : 1 ≤ n) :
    _root_.bernoulli (2 * n) =
      (-1 / ((2 * n + 1 : ℕ) : ℚ)) *
        ∑ j ∈ Finset.range (2 * n), ((2 * n + 1).choose j : ℚ) * _root_.bernoulli j := by
  have hsum := _root_.sum_bernoulli (2 * n + 1)
  have hne : 2 * n + 1 ≠ 1 := by omega
  rw [ite_eq_right fun h ↦ absurd h hne, Finset.sum_range_succ, Nat.choose_succ_self_right] at hsum
  have hden : ((2 * n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hinv : ((2 * n + 1 : ℕ) : ℚ)⁻¹ * ((2 * n + 1 : ℕ) : ℚ) = 1 := inv_mul_cancel₀ hden
  have heq :
      ((2 * n + 1 : ℕ) : ℚ) * _root_.bernoulli (2 * n) +
        ∑ j ∈ Finset.range (2 * n), ((2 * n + 1).choose j : ℚ) * _root_.bernoulli j = 0 := by
    linarith
  rw [neg_div, one_div]
  linear_combination ((2 * n + 1 : ℕ) : ℚ)⁻¹ * heq - _root_.bernoulli (2 * n) * hinv

/-- Concrete witness at $n = 1$ showing that the denominator $n + 1$ printed on line 401 does
not reproduce $B_{2n}$. -/
theorem counterexample_bernoulli_two_mul_printed_coeff :
    _root_.bernoulli (2 * 1) ≠
      (-1 / ((1 + 1 : ℕ) : ℚ)) *
        ∑ j ∈ Finset.range (2 * 1), ((2 * 1 + 1).choose j : ℚ) * _root_.bernoulli j := by
  rw [bernoulli_two_mul_eq_neg_inv_sum (by omega : 1 ≤ 1)]
  norm_num [Finset.sum_range_succ]

/-- Vassilev–Missana truncated identity (lines 436–440) for $n \ge 1, \ell \ge 1$. -/
theorem vassilev_missana_identity {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) :
    (∑ k ∈ Finset.range n, (n.choose k : ℚ) * _root_.bernoulli (ℓ + k)) +
      (-1 : ℚ) ^ (ℓ + n + 1) *
        ∑ k ∈ Finset.range ℓ, (ℓ.choose k : ℚ) * _root_.bernoulli (n + k) = 0 := by
  have h := lucas_bernoulli_identity n ℓ
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.choose_self, Nat.choose_self,
    Nat.cast_one, one_mul, one_mul, mul_add] at h
  have hpar := neg_one_pow_mul_bernoulli_eq (n + ℓ)
  have hne : n + ℓ ≠ 1 := by omega
  rw [ite_eq_right fun h ↦ absurd h hne, add_zero] at hpar
  have hcancel :
      _root_.bernoulli (ℓ + n) + (-1 : ℚ) ^ (ℓ + n + 1) * _root_.bernoulli (n + ℓ) = 0 := by
    rw [add_comm ℓ n, pow_succ, mul_neg_one, neg_mul, hpar, add_neg_cancel]
  linarith

/-- Bilateral sum reformulation of Vassilev–Missana's identity (lines 442–445) for
$n \ge 1, \ell \ge 1$. -/
theorem vassilev_missana_bernoulliSum_eq {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) :
    bernoulliSum 1 n ℓ 0 1 0 0 -
      (1 - (-1 : ℂ) ^ (ℓ + n)) * (_root_.bernoulli (n + ℓ) : ℂ) = 0 := by
  rw [bernoulliSum_lucas_eq_zero, zero_sub, neg_eq_zero]
  have hpar := congrArg (Rat.cast (K := ℂ)) (neg_one_pow_mul_bernoulli_eq (n + ℓ))
  have hne : n + ℓ ≠ 1 := by omega
  rw [ite_eq_right fun h ↦ absurd h hne, add_zero] at hpar
  push_cast at hpar
  rw [sub_mul, one_mul, add_comm ℓ n, hpar, sub_self]

/-- Bilateral sum formulation of Neto's 2015 generalized-order identity (line 471):
$S_{n,\ell,0}^{(\alpha)}(\alpha, 0, 0) = 0$. -/
theorem retro_neto_bernoulliSum_eq_zero (α : ℂ) (n ℓ : ℕ) :
    bernoulliSum α n ℓ 0 α 0 0 = 0 := by
  have h := bernoulliSum_main_identity α α 0 ℓ n 0 0
  simpa using h

/-- Neto's corrected generalized-order identity (lines 464–467):
$$\sum_{k=0}^n \alpha^{n-k} \binom{n}{k} B_{\ell + k}^{(\alpha)} +
  (-1)^{\ell + n + 1} \sum_{k=0}^{\ell} \alpha^{\ell - k} \binom{\ell}{k}
  B_{n + k}^{(\alpha)} = 0.$$ -/
theorem retro_neto_identity (α : ℂ) (n ℓ : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      α ^ (n - k) * (n.choose k : ℂ) * genBernoulliNum α (ℓ + k)) +
      (-1 : ℂ) ^ (ℓ + n + 1) *
        ∑ k ∈ Finset.range (ℓ + 1),
          α ^ (ℓ - k) * (ℓ.choose k : ℂ) * genBernoulliNum α (n + k) = 0 := by
  have h := retro_neto_bernoulliSum_eq_zero α n ℓ
  rw [bernoulliSum_zero_zero_eq] at h
  simpa using h

/-! ### 4. Gessel 2003 and Chen–Sun 2009 -/

/-- Gessel's 2003 generalization of the Lucas–Carlitz identity at $r = 0$ for
integer $m \ge 1$. -/
theorem gessel_r_zero_bernoulliSum (n ℓ : ℕ) {m : ℤ} (hm : 1 ≤ m) :
    bernoulliSum 1 n ℓ 0 (m : ℂ) 0 0 =
      ∑ k ∈ Finset.Ico (1 : ℤ) m,
        (((n + ℓ : ℕ) : ℂ) * (k : ℂ) - (m : ℂ) * (n : ℂ)) *
          (k : ℂ) ^ ((n : ℤ) - 1) * ((k - m : ℤ) : ℂ) ^ ((ℓ : ℤ) - 1) := by
  rw [gessel_bernoulliSum_reflected n ℓ 0 hm]
  simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_mul, Finset.sum_range_succ,
    Finset.sum_range_zero, Nat.choose_zero_right, Nat.choose_one_right, Nat.sub_zero, Nat.sub_self,
    Nat.cast_add, add_zero, sub_zero, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hkm0 : ((k - m : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : k - m ≠ 0)
  have hpow1 : (k : ℂ) ^ (n : ℤ) = (k : ℂ) * (k : ℂ) ^ ((n : ℤ) - 1) := by
    conv_lhs => rw [show (n : ℤ) = 1 + ((n : ℤ) - 1) by ring]
    rw [zpow_add₀ hk0, zpow_one]
  have hpow2 : ((k - m : ℤ) : ℂ) ^ (ℓ : ℤ) =
      ((k - m : ℤ) : ℂ) * ((k - m : ℤ) : ℂ) ^ ((ℓ : ℤ) - 1) := by
    conv_lhs => rw [show (ℓ : ℤ) = 1 + ((ℓ : ℤ) - 1) by ring]
    rw [zpow_add₀ hkm0, zpow_one]
  calc
    (ℓ : ℂ) * (k : ℂ) ^ (n : ℤ) * ((k - m : ℤ) : ℂ) ^ ((ℓ : ℤ) - 1) +
        (n : ℂ) * 1 * (k : ℂ) ^ ((n : ℤ) - 1) * ((k - m : ℤ) : ℂ) ^ (ℓ : ℤ)
        = (ℓ : ℂ) * ((k : ℂ) * (k : ℂ) ^ ((n : ℤ) - 1)) *
              ((k - m : ℤ) : ℂ) ^ ((ℓ : ℤ) - 1) +
            (n : ℂ) * (k : ℂ) ^ ((n : ℤ) - 1) *
              (((k - m : ℤ) : ℂ) * ((k - m : ℤ) : ℂ) ^ ((ℓ : ℤ) - 1)) := by
          rw [hpow1, hpow2, mul_one]
    _ = (((n : ℂ) + (ℓ : ℂ)) * (k : ℂ) - (m : ℂ) * (n : ℂ)) *
          (k : ℂ) ^ ((n : ℤ) - 1) * ((k - m : ℤ) : ℂ) ^ ((ℓ : ℤ) - 1) := by
        push_cast
        ring

/-- Summand $p_k(m, 1, n)$ in Gessel's 2003 generalization of Kaneko's
recurrence. -/
noncomputable def gesselKanekoTerm (m : ℤ) (n : ℕ) (k : ℤ) : ℂ :=
  ((n + 1 : ℕ) : ℂ) ^ 2 * (k : ℂ) ^ n * ((k - m : ℤ) : ℂ) ^ n +
    (n : ℂ) * ((n + 1 : ℕ) : ℂ) * (k : ℂ) ^ (n + 1) *
      ((k - m : ℤ) : ℂ) ^ ((n : ℤ) - 1)

/-- Definitional formula for `gesselKanekoTerm`. -/
theorem gesselKanekoTerm_def (m : ℤ) (n : ℕ) (k : ℤ) :
    gesselKanekoTerm m n k =
      ((n + 1 : ℕ) : ℂ) ^ 2 * (k : ℂ) ^ n * ((k - m : ℤ) : ℂ) ^ n +
        (n : ℂ) * ((n + 1 : ℕ) : ℂ) * (k : ℂ) ^ (n + 1) *
          ((k - m : ℤ) : ℂ) ^ ((n : ℤ) - 1) := rfl

/-- Evaluation of `gesselKanekoTerm` at $n = 0$. -/
@[simp, grind =]
theorem gesselKanekoTerm_zero (m k : ℤ) :
    gesselKanekoTerm m 0 k = 1 := by
  rw [gesselKanekoTerm_def]
  simp

/-- Gessel's 2003 generalization of Kaneko's recurrence for $m \ge 1$, giving
both the single-sum identity and the corrected `bernoulliSum` identifications with
$(n + 1) S_{n, n+1, 0}^{(1)}(m, 0, 0)$ and $\frac{1}{2} S_{n, n, 1}^{(1)}(m, 0, 0)$. -/
theorem gessel_kaneko_generalization (n : ℕ) {m : ℤ} (hm : 1 ≤ m) :
    (∑ k ∈ Finset.range (n + 2),
        (m : ℂ) ^ (n + 1 - k) * (Nat.choose (n + 1) k : ℂ) * ((n + k + 1 : ℕ) : ℂ) *
          (_root_.bernoulli (n + k) : ℂ)) =
        ∑ k ∈ Finset.Ico (1 : ℤ) m, gesselKanekoTerm m n k ∧
      ((n + 1 : ℕ) : ℂ) * bernoulliSum 1 n (n + 1) 0 (m : ℂ) 0 0 =
        ∑ k ∈ Finset.Ico (1 : ℤ) m, gesselKanekoTerm m n k ∧
      (1 / 2 : ℂ) * bernoulliSum 1 n n 1 (m : ℂ) 0 0 =
        ∑ k ∈ Finset.Ico (1 : ℤ) m, gesselKanekoTerm m n k := by
  have hhalf :
      (1 / 2 : ℂ) * bernoulliSum 1 n n 1 (m : ℂ) 0 0 =
        ∑ k ∈ Finset.range (n + 2),
          (m : ℂ) ^ (n + 1 - k) * (Nat.choose (n + 1) k : ℂ) * ((n + k + 1 : ℕ) : ℂ) *
            (_root_.bernoulli (n + k) : ℂ) := by
    rw [bernoulliSum_one_symm_eq_two_mul n (by decide : Odd 1)]
    have hrw : ∀ k : ℕ, (Nat.choose (n + k + 1) 1 : ℂ) = ((n + k + 1 : ℕ) : ℂ) := fun k ↦ by
      rw [Nat.choose_one_right]
    simp_rw [hrw]
    ring
  have h3 :
      (1 / 2 : ℂ) * bernoulliSum 1 n n 1 (m : ℂ) 0 0 =
        ∑ k ∈ Finset.Ico (1 : ℤ) m, gesselKanekoTerm m n k := by
    rw [gessel_bernoulliSum_reflected n n 1 hm]
    have htwo : (1 / 2 : ℂ) * (((1 + 1 : ℕ) : ℂ) *
        ∑ k ∈ Finset.Ico (1 : ℤ) m, ∑ j ∈ Finset.range 3,
          (Nat.choose (n + 1) j : ℂ) * (Nat.choose (n + 1) (1 + 1 - j) : ℂ) *
            (k : ℂ) ^ ((n : ℤ) + (1 : ℕ) - (j : ℤ)) *
              ((k - m : ℤ) : ℂ) ^ ((n : ℤ) + (j : ℤ) - 1)) =
        ∑ k ∈ Finset.Ico (1 : ℤ) m, ∑ j ∈ Finset.range 3,
          (Nat.choose (n + 1) j : ℂ) * (Nat.choose (n + 1) (2 - j) : ℂ) *
            (k : ℂ) ^ ((n : ℤ) + 1 - (j : ℤ)) *
              ((k - m : ℤ) : ℂ) ^ ((n : ℤ) + (j : ℤ) - 1) := by
      rw [show ((1 + 1 : ℕ) : ℂ) = 2 by norm_num, ← mul_assoc,
        show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_mul]
      simp only [Nat.cast_one, show 1 + 1 = 2 by rfl]
    rw [htwo]
    have hsum3 : ∀ k : ℤ,
        (∑ j ∈ Finset.range 3,
          (Nat.choose (n + 1) j : ℂ) * (Nat.choose (n + 1) (2 - j) : ℂ) *
            (k : ℂ) ^ ((n : ℤ) + 1 - (j : ℤ)) *
              ((k - m : ℤ) : ℂ) ^ ((n : ℤ) + (j : ℤ) - 1)) =
          (Nat.choose (n + 1) 2 : ℂ) * (k : ℂ) ^ ((n : ℤ) + 1) *
              ((k - m : ℤ) : ℂ) ^ ((n : ℤ) - 1) +
            ((n + 1 : ℕ) : ℂ) ^ 2 * (k : ℂ) ^ (n : ℤ) * ((k - m : ℤ) : ℂ) ^ (n : ℤ) +
            (Nat.choose (n + 1) 2 : ℂ) * (k : ℂ) ^ ((n : ℤ) - 1) *
              ((k - m : ℤ) : ℂ) ^ ((n : ℤ) + 1) := by
      intro k
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Nat.choose_zero_right,
        Nat.choose_one_right, sub_zero, add_zero]
      have h20 : 2 - 0 = 2 := rfl
      have h21 : 2 - 1 = 1 := rfl
      have h22 : 2 - 2 = 0 := rfl
      have he1 : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
      have he2 : (n : ℤ) + 1 - 2 = (n : ℤ) - 1 := by ring
      have he3 : (n : ℤ) + 2 - 1 = (n : ℤ) + 1 := by ring
      rw [h20, h21, h22, Nat.choose_one_right, Nat.choose_zero_right, he1, he2, he3]
      push_cast
      ring
    simp_rw [hsum3, Finset.sum_add_distrib]
    have hc2 : 2 * (Nat.choose (n + 1) 2 : ℂ) = (n : ℂ) * ((n + 1 : ℕ) : ℂ) := by
      have hnat : 2 * Nat.choose (n + 1) 2 = (n + 1) * n := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (n + 1) n]
        exact Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
      exact_mod_cast hnat.trans (mul_comm _ _)
    have heven : Even (((n : ℤ) + 1) + ((n : ℤ) - 1)) := ⟨(n : ℤ), by ring⟩
    have hsym := sum_Ico_zpow_sub_zpow_eq_zero_of_even heven m
    rw [Finset.sum_sub_distrib, sub_eq_zero] at hsym
    have hsplit1 :
        (∑ k ∈ Finset.Ico (1 : ℤ) m,
            (Nat.choose (n + 1) 2 : ℂ) * (k : ℂ) ^ ((n : ℤ) + 1) *
              ((k - m : ℤ) : ℂ) ^ ((n : ℤ) - 1)) =
          (Nat.choose (n + 1) 2 : ℂ) *
            ∑ k ∈ Finset.Ico (1 : ℤ) m,
              (k : ℂ) ^ ((n : ℤ) + 1) * ((k - m : ℤ) : ℂ) ^ ((n : ℤ) - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hsplit2 :
        (∑ k ∈ Finset.Ico (1 : ℤ) m,
            (Nat.choose (n + 1) 2 : ℂ) * (k : ℂ) ^ ((n : ℤ) - 1) *
              ((k - m : ℤ) : ℂ) ^ ((n : ℤ) + 1)) =
          (Nat.choose (n + 1) 2 : ℂ) *
            ∑ k ∈ Finset.Ico (1 : ℤ) m,
              (k : ℂ) ^ ((n : ℤ) - 1) * ((k - m : ℤ) : ℂ) ^ ((n : ℤ) + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hcomb :
        (∑ k ∈ Finset.Ico (1 : ℤ) m,
            (Nat.choose (n + 1) 2 : ℂ) * (k : ℂ) ^ ((n : ℤ) + 1) *
              ((k - m : ℤ) : ℂ) ^ ((n : ℤ) - 1)) +
          ∑ k ∈ Finset.Ico (1 : ℤ) m,
            (Nat.choose (n + 1) 2 : ℂ) * (k : ℂ) ^ ((n : ℤ) - 1) *
              ((k - m : ℤ) : ℂ) ^ ((n : ℤ) + 1) =
          ∑ k ∈ Finset.Ico (1 : ℤ) m,
            (n : ℂ) * ((n + 1 : ℕ) : ℂ) * (k : ℂ) ^ (n + 1) *
              ((k - m : ℤ) : ℂ) ^ ((n : ℤ) - 1) := by
      rw [hsplit1, hsplit2, ← hsym, ← mul_add, ← two_mul, ← mul_assoc, mul_comm _ 2, hc2,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      ring
    have hmid :
        (∑ k ∈ Finset.Ico (1 : ℤ) m,
            ((n + 1 : ℕ) : ℂ) ^ 2 * (k : ℂ) ^ (n : ℤ) * ((k - m : ℤ) : ℂ) ^ (n : ℤ)) =
          ∑ k ∈ Finset.Ico (1 : ℤ) m,
            ((n + 1 : ℕ) : ℂ) ^ 2 * (k : ℂ) ^ n * ((k - m : ℤ) : ℂ) ^ n := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [zpow_natCast, zpow_natCast]
    rw [add_right_comm, hcomb, hmid]
    simp_rw [gesselKanekoTerm_def, Finset.sum_add_distrib]
    ring
  have h2 :
      ((n + 1 : ℕ) : ℂ) * bernoulliSum 1 n (n + 1) 0 (m : ℂ) 0 0 =
        ∑ k ∈ Finset.Ico (1 : ℤ) m, gesselKanekoTerm m n k := by
    rw [gessel_r_zero_bernoulliSum n (n + 1) hm, Finset.mul_sum]
    nth_rw 1 [sum_Ico_reflect_int m]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hkm0 : ((k - m : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : k - m ≠ 0)
    have h1 : (((m - k) - m : ℤ) : ℂ) = -(k : ℂ) := by
      push_cast
      ring
    have h2' : ((m - k : ℤ) : ℂ) = -((k - m : ℤ) : ℂ) := by
      push_cast
      ring
    rw [h1, h2', neg_eq_neg_one_mul (k : ℂ), neg_eq_neg_one_mul ((k - m : ℤ) : ℂ),
      mul_zpow, mul_zpow]
    have hsign : (-1 : ℂ) ^ ((n : ℤ) - 1) * (-1 : ℂ) ^ (((n + 1 : ℕ) : ℤ) - 1) = -1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      have he : ((n : ℤ) - 1) + (((n + 1 : ℕ) : ℤ) - 1) = 2 * (n : ℤ) - 1 := by
        push_cast
        ring
      rw [he, zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
      norm_num
    have hpk1 : (k : ℂ) ^ (((n + 1 : ℕ) : ℤ) - 1) = (k : ℂ) ^ n := by
      have he : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) := by
        push_cast
        ring
      rw [he, zpow_natCast]
    have hpk2 : (k : ℂ) ^ (n + 1) = (k : ℂ) * (k : ℂ) ^ n := by rw [pow_succ']
    have hpkm : ((k - m : ℤ) : ℂ) ^ n =
        ((k - m : ℤ) : ℂ) * ((k - m : ℤ) : ℂ) ^ ((n : ℤ) - 1) := by
      rw [← zpow_natCast]
      conv_lhs => rw [show (n : ℤ) = 1 + ((n : ℤ) - 1) by ring]
      rw [zpow_add₀ hkm0, zpow_one]
    rw [hpk1, gesselKanekoTerm_def, hpk2, hpkm]
    have hrearr :
        ((n + 1 : ℕ) : ℂ) *
            ((((n + (n + 1) : ℕ) : ℂ) * (-1 * ((k - m : ℤ) : ℂ)) - (m : ℂ) * (n : ℂ)) *
              ((-1 : ℂ) ^ ((n : ℤ) - 1) * ((k - m : ℤ) : ℂ) ^ ((n : ℤ) - 1)) *
              ((-1 : ℂ) ^ (((n + 1 : ℕ) : ℤ) - 1) * (k : ℂ) ^ n)) =
          ((n + 1 : ℕ) : ℂ) *
            ((((n + (n + 1) : ℕ) : ℂ) * ((m : ℂ) - (k : ℂ)) - (m : ℂ) * (n : ℂ)) *
              ((-1 : ℂ) ^ ((n : ℤ) - 1) * (-1 : ℂ) ^ (((n + 1 : ℕ) : ℤ) - 1))) *
            ((k - m : ℤ) : ℂ) ^ ((n : ℤ) - 1) * (k : ℂ) ^ n := by
      push_cast
      ring
    rw [hrearr, hsign]
    push_cast
    ring
  exact ⟨hhalf.symm.trans h3, h2, h3⟩

/-- Concrete witness at $n = 1, m = 2$ showing that the left-hand index $r = 1$ in
$(n + 1) S_{n, n+1, 1}^{(1)}(m, 0, 0)$ printed in  differs from the right-hand
single sum. -/
theorem counterexample_t24_lhs_index_printed :
    ((1 + 1 : ℕ) : ℂ) * bernoulliSum 1 1 2 1 (2 : ℂ) 0 0 ≠
      ∑ k ∈ Finset.Ico (1 : ℤ) 2, gesselKanekoTerm 2 1 k := by
  rw [show (2 : ℂ) = ((2 : ℤ) : ℂ) by norm_num,
    gessel_bernoulliSum_reflected 1 2 1 (by decide : (1 : ℤ) ≤ 2),
    show Finset.Ico (1 : ℤ) 2 = {1} by decide, Finset.sum_singleton]
  norm_num [gesselKanekoTerm_def, Finset.sum_range_succ]

/-- Printed form of Chen and Sun's $r = 3$ summand $p_k(m, 3, n)$ from  expressed
via `aiderBencherifTermPrinted`. -/
noncomputable def chenSunTermPrinted (m : ℤ) (n : ℕ) (k : ℤ) : ℂ :=
  aiderBencherifTermPrinted m 3 n k +
    (Nat.choose (n + 3) 3 : ℂ) * ((3 * n + 11 : ℕ) : ℂ) *
      ((k : ℂ) ^ (n + 2) * ((k - m : ℤ) : ℂ) ^ n -
        (k : ℂ) ^ n * ((k - m : ℤ) : ℂ) ^ (n + 2))

/-- Definitional formula for `chenSunTermPrinted`. -/
theorem chenSunTermPrinted_def (m : ℤ) (n : ℕ) (k : ℤ) :
    chenSunTermPrinted m n k =
      aiderBencherifTermPrinted m 3 n k +
        (Nat.choose (n + 3) 3 : ℂ) * ((3 * n + 11 : ℕ) : ℂ) *
          ((k : ℂ) ^ (n + 2) * ((k - m : ℤ) : ℂ) ^ n -
            (k : ℂ) ^ n * ((k - m : ℤ) : ℂ) ^ (n + 2)) := rfl

/-- Evaluation of `chenSunTermPrinted` at $m = 0, k = 0$. -/
@[simp, grind =]
theorem chenSunTermPrinted_zero_zero (n : ℕ) :
    chenSunTermPrinted 0 n 0 = 0 := by
  rw [chenSunTermPrinted_def, aiderBencherifTermPrinted_def]
  have hdiv : (3 - 1) / 2 = 1 := by decide
  rw [hdiv]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_zero,
    sub_zero, mul_zero, zero_pow (Nat.succ_ne_zero _), Nat.cast_zero, Nat.cast_one]
  have hz1 : (0 : ℂ) ^ ((n : ℤ) + ((3 : ℕ) : ℤ)) = 0 := zero_zpow _ (by omega)
  have hz2 : (0 : ℂ) ^ ((n : ℤ) + ((3 : ℕ) : ℤ) - 1) = 0 := zero_zpow _ (by omega)
  rw [hz1, hz2]
  ring

/-- Repaired form of Chen and Sun's $r = 3$ summand $p_k(m, 3, n)$ expressed via
`aiderBencherifTerm`. -/
noncomputable def chenSunTerm (m : ℤ) (n : ℕ) (k : ℤ) : ℂ :=
  aiderBencherifTerm m 3 n k +
    (Nat.choose (n + 3) 3 : ℂ) * ((3 * n + 11 : ℕ) : ℂ) *
      ((k : ℂ) ^ (n + 2) * ((k - m : ℤ) : ℂ) ^ n -
        (k : ℂ) ^ n * ((k - m : ℤ) : ℂ) ^ (n + 2))

/-- Definitional formula for `chenSunTerm`. -/
theorem chenSunTerm_def (m : ℤ) (n : ℕ) (k : ℤ) :
    chenSunTerm m n k =
      aiderBencherifTerm m 3 n k +
        (Nat.choose (n + 3) 3 : ℂ) * ((3 * n + 11 : ℕ) : ℂ) *
          ((k : ℂ) ^ (n + 2) * ((k - m : ℤ) : ℂ) ^ n -
            (k : ℂ) ^ n * ((k - m : ℤ) : ℂ) ^ (n + 2)) := rfl

/-- Evaluation of `chenSunTerm` at $m = 0, k = 0$. -/
@[simp, grind =]
theorem chenSunTerm_zero_zero (n : ℕ) :
    chenSunTerm 0 n 0 = 0 := by
  rw [chenSunTerm_def, aiderBencherifTerm_def]
  have hdiv : (3 - 1) / 2 = 1 := by decide
  rw [hdiv]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Int.cast_zero,
    sub_zero, mul_zero, zero_pow (Nat.succ_ne_zero _), Nat.cast_zero, Nat.cast_one]
  have hz1 : (0 : ℂ) ^ ((n : ℤ) + ((3 : ℕ) : ℤ)) = 0 := zero_zpow _ (by omega)
  have hz2 : (0 : ℂ) ^ ((n : ℤ) + ((3 : ℕ) : ℤ) - 1) = 0 := zero_zpow _ (by omega)
  rw [hz1, hz2]
  ring

/-- Cancellation of the antisymmetric Chen–Sun correction over $1 \le k < m$:
$\sum_{k=1}^{m-1} p_k^{\mathrm{rep}}(m, 3, n) =
  \sum_{k=1}^{m-1} q_k^{\mathrm{rep}}(m, 3, n)$. -/
theorem sum_chenSunTerm_eq_sum_aiderBencherifTerm (n : ℕ) (m : ℤ) :
    ∑ k ∈ Finset.Ico (1 : ℤ) m, chenSunTerm m n k =
      ∑ k ∈ Finset.Ico (1 : ℤ) m, aiderBencherifTerm m 3 n k := by
  simp_rw [chenSunTerm_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  have heven : Even ((n + 2) + n) := ⟨n + 1, by omega⟩
  rw [sum_Ico_pow_sub_pow_eq_zero_of_even heven m, mul_zero, add_zero]

/-- Repaired single-sum Chen–Sun identity at $r = 3$ for $m \ge 1$. -/
theorem chen_sun_r_three_single_sum (n : ℕ) {m : ℤ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.range (n + 4),
      (m : ℂ) ^ (n + 3 - k) * (Nat.choose (n + 3) k : ℂ) *
        (Nat.choose (n + k + 3) 3 : ℂ) * (_root_.bernoulli (n + k) : ℂ) =
      ∑ k ∈ Finset.Ico (1 : ℤ) m, chenSunTerm m n k := by
  rw [sum_chenSunTerm_eq_sum_aiderBencherifTerm]
  exact gessel_aider_bencherif_single_sum n (by decide : Odd 3) hm

/-- Repaired Chen–Sun `bernoulliSum` identity at $r = 3$ for $m \ge 1$:
$S_{n,n,3}^{(1)}(m, 0, 0) = 2 \sum_{k=1}^{m-1} p_k^{\mathrm{rep}}(m, 3, n)$. -/
theorem chen_sun_r_three_bernoulliSum (n : ℕ) {m : ℤ} (hm : 1 ≤ m) :
    bernoulliSum 1 n n 3 (m : ℂ) 0 0 =
      2 * ∑ k ∈ Finset.Ico (1 : ℤ) m, chenSunTerm m n k := by
  rw [sum_chenSunTerm_eq_sum_aiderBencherifTerm]
  exact bernoulliSum_aider_bencherif_eq_two_mul n (by decide : Odd 3) hm

/-- Concrete witness at $n = 2, m = 2$ showing that the printed Chen–Sun expression
`chenSunTermPrinted` disagrees with both $S_{2,2,3}^{(1)}(2, 0, 0)$ and the single sum in
. -/
theorem counterexample_c1_printed :
    bernoulliSum 1 2 2 3 (2 : ℂ) 0 0 ≠
        ∑ k ∈ Finset.Ico (1 : ℤ) 2, chenSunTermPrinted 2 2 k ∧
      (∑ k ∈ Finset.range 6,
          (2 : ℂ) ^ (5 - k) * (Nat.choose 5 k : ℂ) * (Nat.choose (k + 5) 3 : ℂ) *
            (_root_.bernoulli (2 + k) : ℂ)) ≠
        ∑ k ∈ Finset.Ico (1 : ℤ) 2, chenSunTermPrinted 2 2 k := by
  have hIco : ∀ f : ℤ → ℂ, ∑ k ∈ Finset.Ico (1 : ℤ) 2, f k = f 1 := fun f ↦ by
    rw [show Finset.Ico (1 : ℤ) 2 = {1} by decide, Finset.sum_singleton]
  have hc52 : Nat.choose 5 2 = 10 := by decide
  have hc53 : Nat.choose 5 3 = 10 := by decide
  have hS := chen_sun_r_three_bernoulliSum 2 (by decide : (1 : ℤ) ≤ 2)
  have hsingle := chen_sun_r_three_single_sum 2 (by decide : (1 : ℤ) ≤ 2)
  have hrep : ∑ k ∈ Finset.Ico (1 : ℤ) 2, chenSunTerm 2 2 k = (-20 : ℂ) := by
    rw [sum_chenSunTerm_eq_sum_aiderBencherifTerm, hIco]
    norm_num [aiderBencherifTerm_def, Finset.sum_range_succ, hc52, hc53]
  have hprt : ∑ k ∈ Finset.Ico (1 : ℤ) 2, chenSunTermPrinted 2 2 k = (380 : ℂ) := by
    rw [hIco]
    norm_num [chenSunTermPrinted_def, aiderBencherifTermPrinted_def, Finset.sum_range_succ,
      hc52, hc53]
  rw [hrep] at hS hsingle
  rw [show (2 : ℂ) = ((2 : ℤ) : ℂ) by norm_num, hS, hprt]
  refine ⟨by norm_num, ?_⟩
  have hidx : ∀ k : ℕ, 2 + k + 3 = k + 5 := fun k ↦ by omega
  simp_rw [hidx] at hsingle
  rw [show (5 : ℕ) = 2 + 3 by rfl, show (6 : ℕ) = 2 + 4 by rfl, hsingle]
  norm_num

end Papers.arxiv_2001_09323
