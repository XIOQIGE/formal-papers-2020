module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mümün Can, Levent Kargın, Ayhan Dil, Gültekin Soylu, "Euler sums of generalized harmonic numbers
and connected extensions", arXiv:2006.00620v2 (revised March 17, 2021),
https://arxiv.org/abs/2006.00620. Original paper copyright (c) 2020-2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2006_00620.ReciprocalBinomial

/-!
# Harmonic Binomial Identities, Corollary 7, Sofo's Identity, and Corollary 8

This module formalizes Chu's and Boyadzhiev's alternating harmonic binomial identities, Corollary 7,
Sofo's identity (Eq. `(23)`), Corollary 8 (Eq. `(24)`), Eq. `(25)`, and the explicit weight-$2$ and
weight-$3$ reciprocal-binomial evaluations from Section 3 of Mümün Can, Levent Kargın, Ayhan Dil,
and Gültekin Soylu, *"Euler sums of generalized harmonic numbers and connected extensions"*
(`arXiv:2006.00620v2`).

## Main declarations

- `Papers.arxiv_2006_00620.tsum_hyperharmonic_div_add_mul_choose_eq_sum`,
  `Papers.arxiv_2006_00620.tsum_hyperharmonic_div_mul_choose_eq_sum`,
  `Papers.arxiv_2006_00620.sum_alternating_choose_harmonic_div`,
  `Papers.arxiv_2006_00620.sum_alternating_choose_harmonic_div_self`,
  `Papers.arxiv_2006_00620.tsum_hyperharmonic_div_add_mul_choose`,
  `Papers.arxiv_2006_00620.tsum_hyperharmonic_div_add_mul_choose_ne_paper_rhs`,
  `Papers.arxiv_2006_00620.tsum_hyperharmonic_div_mul_choose`: Chu and Boyadzhiev identities,
  Conway--Guy hyperharmonic evaluations (Corollary 7), and disproof of the misprinted Corollary 7
  right-hand side.
- `Papers.arxiv_2006_00620.tsum_harmonic_div_add_mul_choose`,
  `Papers.arxiv_2006_00620.tsum_harmonic_div_add_mul_choose_ne_paper_rhs`,
  `Papers.arxiv_2006_00620.tsum_harmonic_div_mul_choose`,
  `Papers.arxiv_2006_00620.tsum_genHarmonic_div_mul_choose`,
  `Papers.arxiv_2006_00620.tsum_genHarmonic_div_add_mul_choose`,
  `Papers.arxiv_2006_00620.tsum_genHarmonic_two_div_add_mul_choose`,
  `Papers.arxiv_2006_00620.tsum_genHarmonic_three_div_add_mul_choose`,
  `Papers.arxiv_2006_00620.tsum_genHarmonic_two_div_add_six_choose_three`: $q = 1$
  specializations, Sofo's identity (Eq. `(23)`), Corollary 8 (Eq. `(24)`), Eq. `(25)`, and concrete
  evaluations.

## Source correspondence

- `arXiv:2006.00620v2`, Section 3 ($p = 1$ sums, Chu and Boyadzhiev identities, and Corollary 7,
  `main.tex` lines 847–884): `tsum_hyperharmonic_div_add_mul_choose_eq_sum`,
  `tsum_hyperharmonic_div_mul_choose_eq_sum`, `sum_alternating_choose_harmonic_div`,
  `sum_alternating_choose_harmonic_div_self`, `tsum_hyperharmonic_div_add_mul_choose`,
  `tsum_hyperharmonic_div_add_mul_choose_ne_paper_rhs`, `tsum_hyperharmonic_div_mul_choose`.
- `arXiv:2006.00620v2`, Section 3, Eq. `(23)`, Corollary 8 (Eq. `(24)`), Eq. `(25)`, and the
  $p = 3$ and $(m, l) = (6, 3)$ specializations (`main.tex` lines 886–942):
  `tsum_harmonic_div_add_mul_choose`, `tsum_harmonic_div_mul_choose`,
  `tsum_harmonic_div_add_mul_choose_ne_paper_rhs`, `tsum_genHarmonic_div_mul_choose`,
  `tsum_genHarmonic_div_add_mul_choose`, `tsum_genHarmonic_two_div_add_mul_choose`,
  `tsum_genHarmonic_three_div_add_mul_choose`,
  `tsum_genHarmonic_two_div_add_six_choose_three`.

## Formalization notes

- In `arXiv:2006.00620v2`, Section 3, Corollary 7 (`main.tex` lines 875–876), the bound summation
  variable $n$ appears on the right-hand side inside $\binom{n + m + l - q}{l - q}$ in place of
  $\binom{m + l - q}{l - q}$. At $q = 1$, $l = 2$, and $m = 1$, the left-hand series equals
  $\frac{1}{4}$, whereas the printed right-hand side equals $\frac{1}{2(n + 2)} \ne \frac{1}{4}$
  for every integer $n \ge 1$ (`tsum_hyperharmonic_div_add_mul_choose_ne_paper_rhs`). The repaired
  statement is `tsum_hyperharmonic_div_add_mul_choose`.
- In `arXiv:2006.00620v2`, Section 3 (`main.tex` lines 888–889), the $p = q = 1$ specialization
  prints $\frac{H_{n + q - 1} - H_{q - 1}}{n\binom{n + q - 1}{q - 1}}$ with the summation index $n$
  in place of the shift parameter $m$. At $q = 2$ and $m = 1$, the series equals $\frac{1}{4}$,
  whereas the printed right-hand side differs from $\frac{1}{4}$ for every integer $n \ge 2$
  (`tsum_harmonic_div_add_mul_choose_ne_paper_rhs`). Replacing $n$ by $m$ yields the valid closed
  form (`tsum_harmonic_div_add_mul_choose`).
-/

@[expose] public section

namespace Papers.arxiv_2006_00620

open Finset Harmonic

/-! ### Chu & Boyadzhiev Finite Binomial Sums and Corollary 7 -/

private lemma choose_succ_mul_eq' (k l : ℕ) :
    (k + 1) * (k + 1 + l).choose l = (l + 1) * (k + l + 1).choose (l + 1) := by
  have h1 := Nat.add_one_mul_choose_eq (k + l) l
  have h2 := Nat.add_one_mul_choose_eq (k + l) k
  have hsym1 : (k + l).choose k = (k + l).choose l := Nat.choose_symm_add
  have hsym2 : (k + l + 1).choose (k + 1) = (k + 1 + l).choose l := by
    rw [show k + l + 1 = (k + 1) + l by omega]
    exact Nat.choose_symm_add
  rw [hsym1, hsym2] at h2
  calc
    (k + 1) * (k + 1 + l).choose l = (k + 1 + l).choose l * (k + 1) := mul_comm _ _
    _ = (k + l + 1).choose (l + 1) * (l + 1) := h2.symm.trans h1
    _ = (l + 1) * (k + l + 1).choose (l + 1) := mul_comm _ _

private lemma one_div_mul_choose_sub_succ' {k : ℕ} (hk : 1 ≤ k) (l : ℕ) :
    1 / ((k : ℝ) * ((k + l).choose l : ℝ)) -
        1 / (((k + 1 : ℕ) : ℝ) * ((k + 1 + l).choose l : ℝ)) =
      1 / ((k : ℝ) * ((k + l + 1).choose (l + 1) : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hl1_ne : ((l + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hc1_ne : ((k + l).choose l : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
  have hc2_ne : ((k + 1 + l).choose l : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
  have hc3_ne : ((k + l + 1).choose (l + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
  have hrel1 : ((k + l + 1 : ℕ) : ℝ) * ((k + l).choose l : ℝ) =
      ((k + l + 1).choose (l + 1) : ℝ) * ((l + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (k + l) l
  have hrel2 : ((k + 1 : ℕ) : ℝ) * ((k + 1 + l).choose l : ℝ) =
      ((l + 1 : ℕ) : ℝ) * ((k + l + 1).choose (l + 1) : ℝ) := by
    exact_mod_cast choose_succ_mul_eq' k l
  field_simp
  push_cast at hrel1 hrel2 ⊢
  nlinarith

private lemma sum_alternating_choose_succ' (l : ℕ) (g : ℕ → ℝ) :
    (∑ j ∈ range (l + 2), (-1 : ℝ) ^ j * ((l + 1).choose j : ℝ) * g j) =
      (∑ j ∈ range (l + 1), (-1 : ℝ) ^ j * (l.choose j : ℝ) * g j) -
        ∑ j ∈ range (l + 1), (-1 : ℝ) ^ j * (l.choose j : ℝ) * g (j + 1) := by
  conv_lhs => rw [sum_range_succ' _ (l + 1)]
  rw [sum_range_succ' (fun j ↦ (-1 : ℝ) ^ j * (l.choose j : ℝ) * g j) l]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
  have htop : (-1 : ℝ) ^ (l + 1) * (l.choose (l + 1) : ℝ) * g (l + 1) = 0 := by simp
  have hshift :
      (∑ j ∈ range l, (-1 : ℝ) ^ (j + 1) * (l.choose (j + 1) : ℝ) * g (j + 1)) =
        ∑ j ∈ range (l + 1), (-1 : ℝ) ^ (j + 1) * (l.choose (j + 1) : ℝ) * g (j + 1) := by
    rw [sum_range_succ _ l, htop, add_zero]
  have hpas :
      (∑ j ∈ range (l + 1), (-1 : ℝ) ^ (j + 1) * ((l + 1).choose (j + 1) : ℝ) * g (j + 1)) =
        (∑ j ∈ range (l + 1), (-1 : ℝ) ^ (j + 1) * (l.choose (j + 1) : ℝ) * g (j + 1)) -
          ∑ j ∈ range (l + 1), (-1 : ℝ) ^ j * (l.choose j : ℝ) * g (j + 1) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ by rw [Nat.choose_succ_succ l j, Nat.cast_add, pow_succ]; ring
  rw [hshift]; linarith

/-- Alternating binomial sum representation of
$\sum_{n=0}^\infty \frac{h_{n+1}^{(q)}}{(n + 1 + m)\binom{n + 1 + m + l}{l}}$ for $q \le l$ and
$m \ge 1$. -/
theorem tsum_hyperharmonic_div_add_mul_choose_eq_sum {q l m : ℕ} (hql : q ≤ l) (hm : 1 ≤ m) :
    (∑' n : ℕ, hyperharmonic q (n + 1) /
        (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + l).choose l : ℝ))) =
      ∑ j ∈ Finset.range (l - q + 1),
        ((l - q).choose j : ℝ) * (-1 : ℝ) ^ j * ((harmonic (m + j) : ℝ) / ((m + j : ℕ) : ℝ)) := by
  simp_rw [← genHyperharmonic_one_left]
  have h := tsum_genHyperharmonic_div_add_mul_choose (p := 1) le_rfl hql hm
  simp only [Nat.cast_one] at h; rw [h]
  exact sum_congr rfl fun j _ ↦ by simp [mul_div_assoc]; ring

/-- Alternating binomial sum representation of
$\sum_{n=0}^\infty \frac{h_{n+1}^{(q)}}{(n + 1)\binom{n + 1 + l}{l}}$ for $q \le l$. -/
theorem tsum_hyperharmonic_div_mul_choose_eq_sum {q l : ℕ} (hql : q ≤ l) :
    (∑' n : ℕ, hyperharmonic q (n + 1) /
        (((n + 1 : ℕ) : ℝ) * ((n + 1 + l).choose l : ℝ))) =
      Real.pi ^ 2 / 6 +
        ∑ j ∈ Finset.Icc 1 (l - q),
          (-1 : ℝ) ^ j * ((l - q).choose j : ℝ) * ((harmonic j : ℝ) / (j : ℝ)) := by
  simp_rw [← genHyperharmonic_one_left]
  have h := tsum_genHyperharmonic_div_mul_choose (p := 1) le_rfl hql
  simp only [Nat.cast_one] at h; rw [h]
  simp only [Nat.reduceAdd, Nat.cast_ofNat, riemannZeta_two_re, Nat.sub_self,
    Icc_eq_empty_of_lt Nat.zero_lt_one, sum_empty, add_zero, pow_one, sub_eq_add_neg,
    ← sum_neg_distrib]
  congr 1; refine sum_congr rfl fun j _ ↦ ?_; rw [pow_succ]; ring

/-- Chu's finite alternating binomial harmonic identity: for every integer $n \ge 1$ and every
$m \in \mathbb{N}$,
$\sum_{k=0}^m (-1)^k \binom{m}{k} \frac{H_{n + k}}{n + k} =
\frac{H_{n + m} - H_m}{n\binom{n + m}{m}}$. -/
theorem sum_alternating_choose_harmonic_div {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ k * (m.choose k : ℝ) * ((harmonic (n + k) : ℝ) / ((n + k : ℕ) : ℝ))) =
      ((harmonic (n + m) : ℝ) - (harmonic m : ℝ)) / ((n : ℝ) * ((n + m).choose m : ℝ)) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [sum_alternating_choose_succ' m (fun k ↦ (harmonic (n + k) : ℝ) / ((n + k : ℕ) : ℝ)), ih hn]
    have hshift : (∑ k ∈ range (m + 1),
          (-1 : ℝ) ^ k * (m.choose k : ℝ) * ((harmonic (n + (k + 1)) : ℝ) /
            ((n + (k + 1) : ℕ) : ℝ))) =
        ∑ k ∈ range (m + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) *
          ((harmonic ((n + 1) + k) : ℝ) / (((n + 1) + k : ℕ) : ℝ)) :=
      sum_congr rfl fun k _ ↦ by rw [show n + (k + 1) = (n + 1) + k by omega]
    rw [hshift, ih (by omega : 1 ≤ n + 1)]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hnm1_ne : ((n + m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hc3_ne : ((n + m + 1).choose (m + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
    have htel' : 1 / ((n : ℝ) * ((n + m).choose m : ℝ)) -
        1 / (((n + 1 : ℕ) : ℝ) * ((n + m + 1).choose m : ℝ)) =
        1 / ((n : ℝ) * ((n + m + 1).choose (m + 1) : ℝ)) := by
      simpa [show n + 1 + m = n + m + 1 by omega] using one_div_mul_choose_sub_succ' hn m
    have hrel2 : ((n + 1 : ℕ) : ℝ) * ((n + m + 1).choose m : ℝ) =
        ((m + 1 : ℕ) : ℝ) * ((n + m + 1).choose (m + 1) : ℝ) := by
      simpa [show n + 1 + m = n + m + 1 by omega] using
        (by exact_mod_cast choose_succ_mul_eq' n m :
          ((n + 1 : ℕ) : ℝ) * ((n + 1 + m).choose m : ℝ) = _)
    have hh_nm : (harmonic (n + m + 1) : ℝ) =
        (harmonic (n + m) : ℝ) + 1 / ((n + m + 1 : ℕ) : ℝ) := by
      rw [harmonic_succ]; push_cast; rw [one_div]
    have hh_m : (harmonic (m + 1) : ℝ) = (harmonic m : ℝ) + 1 / ((m + 1 : ℕ) : ℝ) := by
      rw [harmonic_succ]; push_cast; rw [one_div]
    have hrem : 1 / (((n + m + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * ((n + m + 1).choose m : ℝ))) =
        (1 / ((m + 1 : ℕ) : ℝ) - 1 / ((n + m + 1 : ℕ) : ℝ)) /
          ((n : ℝ) * ((n + m + 1).choose (m + 1) : ℝ)) := by
      rw [hrel2]; field_simp; push_cast; ring
    have hstep1 : ((harmonic (n + m) : ℝ) - (harmonic m : ℝ)) /
          ((n : ℝ) * ((n + m).choose m : ℝ)) -
        ((harmonic (n + m) : ℝ) + 1 / ((n + m + 1 : ℕ) : ℝ) - (harmonic m : ℝ)) /
          (((n + 1 : ℕ) : ℝ) * ((n + m + 1).choose m : ℝ)) =
        ((harmonic (n + m) : ℝ) - (harmonic m : ℝ)) *
          (1 / ((n : ℝ) * ((n + m).choose m : ℝ)) -
            1 / (((n + 1 : ℕ) : ℝ) * ((n + m + 1).choose m : ℝ))) -
          1 / (((n + m + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * ((n + m + 1).choose m : ℝ))) := by
      ring
    rw [show n + 1 + m = n + m + 1 by omega, show n + (m + 1) = n + m + 1 by omega, hh_nm, hh_m,
      hstep1, htel', hrem]; ring

/-- Boyadzhiev's finite alternating binomial harmonic identity: for every $n \in \mathbb{N}$,
$\sum_{j=1}^n (-1)^{j+1} \binom{n}{j} \frac{H_j}{j} = H_n^{(2)}$. -/
theorem sum_alternating_choose_harmonic_div_self (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ (j + 1) * (n.choose j : ℝ) * ((harmonic j : ℝ) / (j : ℝ))) =
      genHarmonic n 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hext :
        (∑ j ∈ Icc 1 n, (-1 : ℝ) ^ (j + 1) * (n.choose j : ℝ) * ((harmonic j : ℝ) / (j : ℝ))) =
          ∑ j ∈ Icc 1 (n + 1),
            (-1 : ℝ) ^ (j + 1) * (n.choose j : ℝ) * ((harmonic j : ℝ) / (j : ℝ)) := by
      rw [sum_Icc_succ_top (Nat.succ_pos n), Nat.choose_eq_zero_of_lt n.lt_succ_self]; simp
    have hdiff :
        (∑ j ∈ Icc 1 (n + 1),
            (-1 : ℝ) ^ (j + 1) * ((n + 1).choose j : ℝ) * ((harmonic j : ℝ) / (j : ℝ))) -
          (∑ j ∈ Icc 1 (n + 1),
            (-1 : ℝ) ^ (j + 1) * (n.choose j : ℝ) * ((harmonic j : ℝ) / (j : ℝ))) =
          ∑ k ∈ range (n + 1),
            (-1 : ℝ) ^ k * (n.choose k : ℝ) * ((harmonic (1 + k) : ℝ) / ((1 + k : ℕ) : ℝ)) := by
      rw [← sum_sub_distrib]
      refine sum_bij (fun j _ ↦ j - 1)
        (fun j hj ↦ by rw [mem_Icc] at hj; rw [mem_range]; omega)
        (fun j₁ hj₁ j₂ hj₂ heq ↦ by rw [mem_Icc] at hj₁ hj₂; omega)
        (fun k hk ↦ ⟨k + 1, mem_Icc.mpr ⟨by omega, by rw [mem_range] at hk; omega⟩, by omega⟩)
        fun j hj ↦ ?_
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (mem_Icc.mp hj).1
      rw [Nat.add_sub_cancel, Nat.choose_succ_succ n k, Nat.cast_add]
      simp only [Nat.succ_eq_add_one, add_comm k 1]
      rw [show (-1 : ℝ) ^ (1 + k + 1) = (-1 : ℝ) ^ k by
        rw [show 1 + k + 1 = k + 2 by omega, pow_add]; norm_num]; ring
    have hchu := sum_alternating_choose_harmonic_div (n := 1) le_rfl n
    have hstep :
        ((harmonic (1 + n) : ℝ) - (harmonic n : ℝ)) / ((1 : ℝ) * ((1 + n).choose n : ℝ)) =
          ((n + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
      have hh : (harmonic (1 + n) : ℝ) - (harmonic n : ℝ) = ((n + 1 : ℕ) : ℝ)⁻¹ := by
        rw [add_comm 1 n, harmonic_succ]; push_cast; ring
      have hch : (1 + n).choose n = n + 1 := by rw [add_comm 1 n, Nat.choose_succ_self_right]
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [hh, hch, one_mul, show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
        Real.rpow_natCast]; field_simp
    rw [hext] at ih; rw [genHarmonic_succ n 2]; linarith [ih, hdiff, hchu, hstep]

/-- Closed-form evaluation of
$\sum_{n=0}^\infty \frac{h_{n+1}^{(q)}}{(n + 1 + m)\binom{n + 1 + m + l}{l}}$ for $q \le l$ and
$m \ge 1$ (repaired Corollary 7, replacing the printed $\binom{n + m + l - q}{l - q}$ by
$\binom{m + l - q}{l - q}$). -/
theorem tsum_hyperharmonic_div_add_mul_choose {q l m : ℕ} (hql : q ≤ l) (hm : 1 ≤ m) :
    (∑' n : ℕ, hyperharmonic q (n + 1) /
        (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + l).choose l : ℝ))) =
      ((harmonic (m + l - q) : ℝ) - (harmonic (l - q) : ℝ)) /
        ((m : ℝ) * ((m + l - q).choose (l - q) : ℝ)) := by
  rw [tsum_hyperharmonic_div_add_mul_choose_eq_sum hql hm, show m + l - q = m + (l - q) by omega,
    ← sum_alternating_choose_harmonic_div hm (l - q)]
  exact sum_congr rfl fun j _ ↦ by ring

/-- Counterexample at $q = 1$, $l = 2$, $m = 1$ showing that for every integer $n \ge 1$, the
series $\sum_{k=0}^\infty \frac{h_{k+1}^{(1)}}{(k + 2)\binom{k + 4}{2}}$ does not equal the printed
right-hand side $\frac{H_{1 + 2 - 1} - H_{2 - 1}}{1 \cdot \binom{n + 1 + 2 - 1}{2 - 1}}$ of
Corollary 7. -/
theorem tsum_hyperharmonic_div_add_mul_choose_ne_paper_rhs {n : ℕ} (hn : 1 ≤ n) :
    (∑' k : ℕ, hyperharmonic 1 (k + 1) /
        (((k + 1 + 1 : ℕ) : ℝ) * ((k + 1 + 1 + 2).choose 2 : ℝ))) ≠
      ((harmonic (1 + 2 - 1) : ℝ) - (harmonic (2 - 1) : ℝ)) /
        ((1 : ℝ) * ((n + 1 + 2 - 1).choose (2 - 1) : ℝ)) := by
  rw [tsum_hyperharmonic_div_add_mul_choose (q := 1) (l := 2) (m := 1) (by decide) le_rfl]
  have hh2 : (harmonic 2 : ℝ) = 3 / 2 := by
    rw [harmonic_succ 1, harmonic_succ 0, harmonic_zero]; norm_num
  have hh1 : (harmonic 1 : ℝ) = 1 := by rw [harmonic_succ, harmonic_zero]; norm_num
  simp only [show (1 + 2 - 1 : ℕ) = 2 by rfl, show (2 - 1 : ℕ) = 1 by rfl,
    show n + 1 + 2 - 1 = n + 2 by omega, Nat.choose_one_right, hh2, hh1]
  norm_num; intro heq
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  rw [eq_div_iff hpos.ne'] at heq; linarith

/-- Closed-form evaluation of
$\sum_{n=0}^\infty \frac{h_{n+1}^{(q)}}{(n + 1)\binom{n + 1 + l}{l}} =
\frac{\pi^2}{6} - H_{l - q, 2}$ for $q \le l$. -/
theorem tsum_hyperharmonic_div_mul_choose {q l : ℕ} (hql : q ≤ l) :
    (∑' n : ℕ, hyperharmonic q (n + 1) /
        (((n + 1 : ℕ) : ℝ) * ((n + 1 + l).choose l : ℝ))) =
      Real.pi ^ 2 / 6 - genHarmonic (l - q) 2 := by
  rw [tsum_hyperharmonic_div_mul_choose_eq_sum hql, ← sum_alternating_choose_harmonic_div_self,
    sub_eq_add_neg, ← sum_neg_distrib]
  exact congrArg _ (sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring)

/-! ### Classical & Generalized Harmonic Specializations ($q = 1$), Sofo, and Corollary 8 -/

/-- Closed-form evaluation of
$\sum_{n=0}^\infty \frac{H_{n+1}}{(n + 1 + m)\binom{n + 1 + m + q}{q}} =
\frac{H_{m + q - 1} - H_{q - 1}}{m\binom{m + q - 1}{q - 1}}$ for $q \ge 1$ and $m \ge 1$. -/
theorem tsum_harmonic_div_add_mul_choose {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) :
    (∑' n : ℕ, (harmonic (n + 1) : ℝ) /
        (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + q).choose q : ℝ))) =
      ((harmonic (m + q - 1) : ℝ) - (harmonic (q - 1) : ℝ)) /
        ((m : ℝ) * ((m + q - 1).choose (q - 1) : ℝ)) := by
  rw [← tsum_hyperharmonic_div_add_mul_choose hq hm]
  exact tsum_congr fun n ↦ by rw [hyperharmonic_one_left]

private lemma harmonic_succ_sub_one_le_half (n : ℕ) :
    (harmonic (n + 1) : ℝ) - 1 ≤ (n : ℝ) / 2 := by
  induction n with
  | zero => rw [zero_add, harmonic_succ, harmonic_zero]; norm_num
  | succ n ih =>
    rw [harmonic_succ (n + 1)]; push_cast
    have hinv : (((n : ℝ) + 1 + 1)⁻¹) ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith

/-- Counterexample at $q = 2$, $m = 1$ showing that for every integer $n \ge 2$, the series
$\sum_{k=0}^\infty \frac{H_{k+1}}{(k + 2)\binom{k + 4}{2}}$ does not equal the printed right-hand
side $\frac{H_{n + 2 - 1} - H_{2 - 1}}{n\binom{n + 2 - 1}{2 - 1}}$. -/
theorem tsum_harmonic_div_add_mul_choose_ne_paper_rhs {n : ℕ} (hn : 2 ≤ n) :
    (∑' k : ℕ, (harmonic (k + 1) : ℝ) /
        (((k + 1 + 1 : ℕ) : ℝ) * ((k + 1 + 1 + 2).choose 2 : ℝ))) ≠
      ((harmonic (n + 2 - 1) : ℝ) - (harmonic (2 - 1) : ℝ)) /
        ((n : ℝ) * ((n + 2 - 1).choose (2 - 1) : ℝ)) := by
  rw [tsum_harmonic_div_add_mul_choose (q := 2) (m := 1) (by decide) le_rfl]
  have hh2 : (harmonic 2 : ℝ) = 3 / 2 := by
    rw [harmonic_succ 1, harmonic_succ 0, harmonic_zero]; norm_num
  have hh1 : (harmonic 1 : ℝ) = 1 := by rw [harmonic_succ, harmonic_zero]; norm_num
  simp only [show (1 + 2 - 1 : ℕ) = 2 by rfl, show (2 - 1 : ℕ) = 1 by rfl,
    show n + 2 - 1 = n + 1 by omega, Nat.choose_one_right, hh2, hh1]
  norm_num; intro heq
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) + 1) := by positivity
  have hbd := harmonic_succ_sub_one_le_half n
  rw [harmonic_succ] at hbd; push_cast at hbd
  rw [eq_div_iff hden_pos.ne'] at heq; nlinarith

/-- Closed-form evaluation of $\sum_{n=0}^\infty \frac{H_{n+1}}{(n + 1)\binom{n + 1 + l}{l}} =
\frac{\pi^2}{6} - H_{l - 1, 2}$ for $l \ge 1$. -/
theorem tsum_harmonic_div_mul_choose {l : ℕ} (hl : 1 ≤ l) :
    (∑' n : ℕ, (harmonic (n + 1) : ℝ) /
        (((n + 1 : ℕ) : ℝ) * ((n + 1 + l).choose l : ℝ))) =
      Real.pi ^ 2 / 6 - genHarmonic (l - 1) 2 := by
  simp_rw [← hyperharmonic_one_left]; exact tsum_hyperharmonic_div_mul_choose hl

/-- Sofo's identity for $\sum_{n=0}^\infty \frac{H_{n+1, p}}{(n + 1)\binom{n + 1 + l}{l}}$ for
$p \ge 1$ and $l \ge 1$. -/
theorem tsum_genHarmonic_div_mul_choose {p l : ℕ} (hp : 1 ≤ p) (hl : 1 ≤ l) :
    (∑' n : ℕ, genHarmonic (n + 1) (p : ℝ) /
        (((n + 1 : ℕ) : ℝ) * ((n + 1 + l).choose l : ℝ))) =
      (riemannZeta (((p + 1 : ℕ) : ℂ))).re -
        ∑ j ∈ Finset.Icc 1 (l - 1), ((l - 1).choose j : ℝ) *
          ((-1 : ℝ) ^ (j + p) * (harmonic j : ℝ) / (j : ℝ) ^ p +
            ∑ k ∈ Finset.Icc 1 (p - 1),
              (-1 : ℝ) ^ (j + k) / (j : ℝ) ^ k *
                (riemannZeta (((p + 1 - k : ℕ) : ℂ))).re) := by
  simpa [genHyperharmonic_one_mid] using tsum_genHyperharmonic_div_mul_choose (q := 1) hp hl

/-- Closed-form evaluation of
$\sum_{n=0}^\infty \frac{H_{n+1, p}}{(n + 1 + m)\binom{n + 1 + m + l}{l}}$ for $m, p, l \ge 1$
(Corollary 8, Eq. `(24)`). -/
theorem tsum_genHarmonic_div_add_mul_choose {m p l : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hl : 1 ≤ l) :
    (∑' n : ℕ, genHarmonic (n + 1) (p : ℝ) /
        (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + l).choose l : ℝ))) =
      ∑ j ∈ Finset.range l, ((l - 1).choose j : ℝ) * (-1 : ℝ) ^ j *
        ((-1 : ℝ) ^ (p - 1) * (harmonic (m + j) : ℝ) / ((m + j : ℕ) : ℝ) ^ p +
          ∑ k ∈ Finset.Icc 1 (p - 1),
            (-1 : ℝ) ^ (k - 1) / ((m + j : ℕ) : ℝ) ^ k *
              (riemannZeta (((p + 1 - k : ℕ) : ℂ))).re) := by
  have h := tsum_genHyperharmonic_div_add_mul_choose (q := 1) hp hl hm
  simp only [Nat.cast_one, genHyperharmonic_one_mid, Int.cast_natCast,
    show l - 1 + 1 = l by omega] at h
  rw [h]; refine sum_congr rfl fun j _ ↦ ?_
  have hjp : (-1 : ℝ) ^ (j + p - 1) = (-1 : ℝ) ^ j * (-1 : ℝ) ^ (p - 1) := by
    rw [← pow_add, show j + p - 1 = j + (p - 1) by omega]
  have hsum : (∑ k ∈ Icc 1 (p - 1), (-1 : ℝ) ^ (j + k - 1) / ((m + j : ℕ) : ℝ) ^ k *
        (riemannZeta (((p + 1 - k : ℕ) : ℂ))).re) =
      (-1 : ℝ) ^ j * ∑ k ∈ Icc 1 (p - 1), (-1 : ℝ) ^ (k - 1) / ((m + j : ℕ) : ℝ) ^ k *
        (riemannZeta (((p + 1 - k : ℕ) : ℂ))).re := by
    rw [mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
    rw [show j + k - 1 = j + (k - 1) by have := (mem_Icc.mp hk).1; omega, pow_add]; ring
  rw [hjp, hsum]; ring

/-- Weight-$2$ specialization
$\sum_{n=0}^\infty \frac{H_{n+1, 2}}{(n + 1 + m)\binom{n + 1 + m + l}{l}} =
\frac{\pi^2}{6 m \binom{m + l - 1}{l - 1}} -
\sum_{j=0}^{l-1} (-1)^j \binom{l - 1}{j} \frac{H_{m + j}}{(m + j)^2}$ for $m, l \ge 1$. -/
theorem tsum_genHarmonic_two_div_add_mul_choose {m l : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ l) :
    (∑' n : ℕ, genHarmonic (n + 1) 2 /
        (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + l).choose l : ℝ))) =
      Real.pi ^ 2 / (6 * (m : ℝ) * ((m + l - 1).choose (l - 1) : ℝ)) -
        ∑ j ∈ Finset.range l, (-1 : ℝ) ^ j * ((l - 1).choose j : ℝ) *
          ((harmonic (m + j) : ℝ) / ((m + j : ℕ) : ℝ) ^ 2) := by
  have h := tsum_genHarmonic_div_add_mul_choose hm (p := 2) (by decide) hl
  simp only [Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 by rfl, Icc_self, sum_singleton, pow_one,
    Nat.sub_self, pow_zero, show (2 + 1 - 1 : ℕ) = 2 by rfl, riemannZeta_two_re] at h
  rw [h]
  have hbin := one_div_mul_choose_eq_sum hm (l - 1)
  rw [show m + (l - 1) = m + l - 1 by omega, show l - 1 + 1 = l by omega] at hbin
  have hsplit :
      (∑ j ∈ range l, ((l - 1).choose j : ℝ) * (-1 : ℝ) ^ j *
          ((-1 : ℝ) * (harmonic (m + j) : ℝ) / ((m + j : ℕ) : ℝ) ^ 2 +
            1 / ((m + j : ℕ) : ℝ) * (Real.pi ^ 2 / 6))) =
        (Real.pi ^ 2 / 6) * (∑ j ∈ range l,
            ((l - 1).choose j : ℝ) * (-1 : ℝ) ^ j / ((m + j : ℕ) : ℝ)) -
          ∑ j ∈ range l,
            (-1 : ℝ) ^ j * ((l - 1).choose j : ℝ) *
              ((harmonic (m + j) : ℝ) / ((m + j : ℕ) : ℝ) ^ 2) := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, ← hbin]; ring

private lemma sum_alternating_choose_inv_sq {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    (∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * (r.choose j : ℝ) / ((m + j : ℕ) : ℝ) ^ 2) =
      ((harmonic (m + r) : ℝ) - (harmonic (m - 1) : ℝ)) /
        ((m : ℝ) * ((m + r).choose r : ℝ)) := by
  induction r generalizing m with
  | zero =>
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [zero_add, range_one, sum_singleton]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero,
      Nat.add_sub_cancel, harmonic_succ]
    push_cast; field_simp; ring
  | succ r ih =>
    have hrew :
        (∑ j ∈ range (r + 2), (-1 : ℝ) ^ j * ((r + 1).choose j : ℝ) / ((m + j : ℕ) : ℝ) ^ 2) =
          ∑ j ∈ range (r + 2),
            (-1 : ℝ) ^ j * ((r + 1).choose j : ℝ) * (1 / ((m + j : ℕ) : ℝ) ^ 2) :=
      sum_congr rfl fun j _ ↦ by ring
    rw [hrew, sum_alternating_choose_succ' r (fun j ↦ 1 / ((m + j : ℕ) : ℝ) ^ 2)]
    have ih1 : (∑ j ∈ range (r + 1),
        (-1 : ℝ) ^ j * (r.choose j : ℝ) * (1 / ((m + j : ℕ) : ℝ) ^ 2)) =
        ((harmonic (m + r) : ℝ) - (harmonic (m - 1) : ℝ)) /
          ((m : ℝ) * ((m + r).choose r : ℝ)) := by
      rw [← ih hm]; exact sum_congr rfl fun j _ ↦ by ring
    have ih2 : (∑ j ∈ range (r + 1),
        (-1 : ℝ) ^ j * (r.choose j : ℝ) * (1 / ((m + (j + 1) : ℕ) : ℝ) ^ 2)) =
        ((harmonic (m + r + 1) : ℝ) - (harmonic m : ℝ)) /
          (((m + 1 : ℕ) : ℝ) * ((m + r + 1).choose r : ℝ)) := by
      have h := ih (m := m + 1) (by omega)
      simp only [Nat.add_sub_cancel, show m + 1 + r = m + r + 1 by omega] at h
      rw [← h]
      exact sum_congr rfl fun j _ ↦ by rw [show m + (j + 1) = m + 1 + j by omega]; ring
    rw [ih1, ih2]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hr1_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmr1_ne : ((m + r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hc3_ne : ((m + r + 1).choose (r + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
    have htel : 1 / ((m : ℝ) * ((m + r).choose r : ℝ)) -
        1 / (((m + 1 : ℕ) : ℝ) * ((m + r + 1).choose r : ℝ)) =
        1 / ((m : ℝ) * ((m + r + 1).choose (r + 1) : ℝ)) := by
      simpa [show m + 1 + r = m + r + 1 by omega] using one_div_mul_choose_sub_succ' hm r
    have hrel2 : ((m + 1 : ℕ) : ℝ) * ((m + r + 1).choose r : ℝ) =
        ((r + 1 : ℕ) : ℝ) * ((m + r + 1).choose (r + 1) : ℝ) := by
      simpa [show m + 1 + r = m + r + 1 by omega] using
        (by exact_mod_cast choose_succ_mul_eq' m r :
          ((m + 1 : ℕ) : ℝ) * ((m + 1 + r).choose r : ℝ) = _)
    have hh_m : (harmonic m : ℝ) = (harmonic (m - 1) : ℝ) + 1 / (m : ℝ) := by
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
      simp only [Nat.add_sub_cancel, harmonic_succ]; push_cast; rw [one_div]
    have hh_mr : (harmonic (m + r + 1) : ℝ) =
        (harmonic (m + r) : ℝ) + 1 / ((m + r + 1 : ℕ) : ℝ) := by
      rw [harmonic_succ]; push_cast; rw [one_div]
    have hrem : (1 / (m : ℝ) - 1 / ((m + r + 1 : ℕ) : ℝ)) /
          (((m + 1 : ℕ) : ℝ) * ((m + r + 1).choose r : ℝ)) =
        (1 / ((m + r + 1 : ℕ) : ℝ)) / ((m : ℝ) * ((m + r + 1).choose (r + 1) : ℝ)) := by
      rw [hrel2]; field_simp; push_cast; ring
    have hstep1 : ((harmonic (m + r) : ℝ) - (harmonic (m - 1) : ℝ)) /
          ((m : ℝ) * ((m + r).choose r : ℝ)) -
        ((harmonic (m + r) : ℝ) + 1 / ((m + r + 1 : ℕ) : ℝ) - (harmonic m : ℝ)) /
          (((m + 1 : ℕ) : ℝ) * ((m + r + 1).choose r : ℝ)) =
        ((harmonic (m + r) : ℝ) - (harmonic (m - 1) : ℝ)) *
          (1 / ((m : ℝ) * ((m + r).choose r : ℝ)) -
            1 / (((m + 1 : ℕ) : ℝ) * ((m + r + 1).choose r : ℝ))) +
          (1 / (m : ℝ) - 1 / ((m + r + 1 : ℕ) : ℝ)) /
            (((m + 1 : ℕ) : ℝ) * ((m + r + 1).choose r : ℝ)) := by rw [hh_m]; ring
    rw [show m + (r + 1) = m + r + 1 by omega, hh_mr, hstep1, htel, hrem]; ring

/-- Weight-$3$ specialization
$\sum_{n=0}^\infty \frac{H_{n+1, 3}}{(n + 1 + m)\binom{n + 1 + m + l}{l}} =
\sum_{j=0}^{l-1} (-1)^j \binom{l - 1}{j} \frac{H_{m + j}}{(m + j)^3} +
\frac{1}{m\binom{m + l - 1}{l - 1}} \bigl(\mathrm{Re}\,\zeta(3) -
\frac{\pi^2}{6}(H_{m + l - 1} - H_{m - 1})\bigr)$ for $m \ge 1$ and $l \ge 1$. -/
theorem tsum_genHarmonic_three_div_add_mul_choose {m l : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ l) :
    (∑' n : ℕ, genHarmonic (n + 1) 3 /
        (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + l).choose l : ℝ))) =
      (∑ j ∈ Finset.range l,
          (-1 : ℝ) ^ j * ((l - 1).choose j : ℝ) *
            ((harmonic (m + j) : ℝ) / ((m + j : ℕ) : ℝ) ^ 3)) +
        1 / ((m : ℝ) * ((m + l - 1).choose (l - 1) : ℝ)) *
          ((riemannZeta 3).re -
            Real.pi ^ 2 / 6 * ((harmonic (m + l - 1) : ℝ) - (harmonic (m - 1) : ℝ))) := by
  have h := tsum_genHarmonic_div_add_mul_choose hm (p := 3) (by decide) hl
  have hI2 : Icc (1 : ℕ) (3 - 1) = {1, 2} := by decide
  simp only [Nat.cast_ofNat] at h
  rw [h, hI2]
  simp only [sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), sum_singleton,
    show (3 - 1 : ℕ) = 2 by rfl, show (2 - 1 : ℕ) = 1 by rfl, Nat.sub_self, pow_zero, pow_one,
    neg_one_sq, one_mul, show (3 + 1 - 1 : ℕ) = 3 by rfl, Nat.cast_ofNat, riemannZeta_two_re]
  have hbin1 := one_div_mul_choose_eq_sum hm (l - 1)
  have hbin2 := sum_alternating_choose_inv_sq hm (l - 1)
  rw [show m + (l - 1) = m + l - 1 by omega, show l - 1 + 1 = l by omega] at hbin1 hbin2
  have hsplit :
      (∑ j ∈ range l, ((l - 1).choose j : ℝ) * (-1 : ℝ) ^ j *
          ((harmonic (m + j) : ℝ) / ((m + j : ℕ) : ℝ) ^ 3 +
            (1 / ((m + j : ℕ) : ℝ) * (riemannZeta 3).re +
              (-1 : ℝ) / ((m + j : ℕ) : ℝ) ^ 2 * (Real.pi ^ 2 / 6)))) =
        (∑ j ∈ range l, (-1 : ℝ) ^ j * ((l - 1).choose j : ℝ) *
            ((harmonic (m + j) : ℝ) / ((m + j : ℕ) : ℝ) ^ 3)) +
          (riemannZeta 3).re * (∑ j ∈ range l,
            ((l - 1).choose j : ℝ) * (-1 : ℝ) ^ j / ((m + j : ℕ) : ℝ)) -
          (Real.pi ^ 2 / 6) * (∑ j ∈ range l,
            (-1 : ℝ) ^ j * ((l - 1).choose j : ℝ) / ((m + j : ℕ) : ℝ) ^ 2) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, ← hbin1, hbin2]; ring

/-- Explicit rational-zeta evaluation at $m = 6$, $l = 3$, $p = 2$:
$\sum_{n=0}^\infty \frac{H_{n+1, 2}}{(n + 7)\binom{n + 10}{3}} =
\frac{1}{168}\,\mathrm{Re}\,\zeta(2) - \frac{37073}{7902720}$. -/
theorem tsum_genHarmonic_two_div_add_six_choose_three :
    (∑' n : ℕ, genHarmonic (n + 1) 2 /
        (((n + 1 + 6 : ℕ) : ℝ) * ((n + 1 + 9).choose 3 : ℝ))) =
      1 / 168 * (riemannZeta 2).re - 37073 / 7902720 := by
  have h := tsum_genHarmonic_two_div_add_mul_choose (m := 6) (l := 3) (by decide) (by decide)
  have hidx : (fun n : ℕ ↦ genHarmonic (n + 1) 2 /
      (((n + 1 + 6 : ℕ) : ℝ) * ((n + 1 + 9).choose 3 : ℝ))) =
      fun n : ℕ ↦ genHarmonic (n + 1) 2 /
        (((n + 1 + 6 : ℕ) : ℝ) * ((n + 1 + 6 + 3).choose 3 : ℝ)) := by
    ext n; rw [show n + 1 + 9 = n + 1 + 6 + 3 by omega]
  have hh6 : (harmonic 6 : ℝ) = 49 / 20 := by
    (iterate 6 rw [harmonic_succ]); rw [harmonic_zero]; norm_num
  have hh7 : (harmonic 7 : ℝ) = 363 / 140 := by rw [harmonic_succ 6]; push_cast; rw [hh6]; norm_num
  have hh8 : (harmonic 8 : ℝ) = 761 / 280 := by rw [harmonic_succ 7]; push_cast; rw [hh7]; norm_num
  rw [hidx, h, riemannZeta_two_re]
  simp only [sum_range_succ, sum_range_zero, Nat.choose, hh6, hh7, hh8]; norm_num; ring

end Papers.arxiv_2006_00620
