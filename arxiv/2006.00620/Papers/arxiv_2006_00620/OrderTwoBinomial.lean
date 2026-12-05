module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mümün Can, Levent Kargın, Ayhan Dil, Gültekin Soylu, "Euler sums of generalized harmonic numbers
and connected extensions", arXiv:2006.00620v2 (revised March 17, 2021),
https://arxiv.org/abs/2006.00620. Original paper copyright (c) 2020-2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2006_00620.HyperharmonicReduction
public import Papers.arxiv_2006_00620.ReciprocalBinomial

/-!
# Order-Two Reciprocal-Binomial Decompositions and Corollary 9

This module formalizes the $q = 2$ Stirling decompositions, the $l > 1$ evaluations in terms of
`shiftedHarmonicSeries` and `shiftedHarmonicClosed` (Corollary 9), and the $l = 2$ triple-factor
specializations for $p \in \{1, 2, 3\}$ from Section 3 of Mümün Can, Levent Kargın, Ayhan Dil,
and Gültekin Soylu, *"Euler sums of generalized harmonic numbers and connected extensions"*
(`arXiv:2006.00620v2`).

## Main declarations

- `Papers.arxiv_2006_00620.tsum_genHarmonic_div_choose_eq_add_sub`,
  `Papers.arxiv_2006_00620.tsum_genHarmonic_div_choose`,
  `Papers.arxiv_2006_00620.tsum_mul_genHarmonic_div_add_mul_choose_eq_add_sub`,
  `Papers.arxiv_2006_00620.tsum_mul_genHarmonic_div_add_mul_choose_series`,
  `Papers.arxiv_2006_00620.tsum_mul_genHarmonic_div_add_mul_choose`: $q = 2$ decompositions and
  Corollary 9 series/closed-form evaluations for $l > 1$.
- `Papers.arxiv_2006_00620.tsum_mul_genHarmonic_div_prod_three`,
  `Papers.arxiv_2006_00620.tsum_mul_harmonic_div_prod_three`,
  `Papers.arxiv_2006_00620.tsum_mul_genHarmonic_two_div_prod_three`,
  `Papers.arxiv_2006_00620.tsum_mul_genHarmonic_three_div_prod_three`: $l = 2$ expansions for
  general $p \ge 1$ and concrete specializations $p \in \{1, 2, 3\}$.

## Source correspondence

- `arXiv:2006.00620v2`, Section 3 ($q = 2$ decompositions, $l > 1$ identity, Corollary 9, and
  $l = 2$ specializations, `main.tex` lines 945–1021): `tsum_genHarmonic_div_choose_eq_add_sub`,
  `tsum_genHarmonic_div_choose`, `tsum_mul_genHarmonic_div_add_mul_choose_eq_add_sub`,
  `tsum_mul_genHarmonic_div_add_mul_choose_series`, `tsum_mul_genHarmonic_div_add_mul_choose`,
  `tsum_mul_genHarmonic_div_prod_three`, `tsum_mul_harmonic_div_prod_three`,
  `tsum_mul_genHarmonic_two_div_prod_three`, `tsum_mul_genHarmonic_three_div_prod_three`.

## Formalization notes

- In `arXiv:2006.00620v2`, Section 3, Corollary 9 (`main.tex` lines 984–994), the displayed
  hypotheses state only $l > 1$, omitting the standing positivity assumptions $m \ge 1$ and
  $p \ge 1$. Moreover, the series definition $\mu(p - 1, m + j)$ diverges at $p = 1$
  (`not_summable_shiftedHarmonicSeries_zero`), so the formula in terms of the convergent series
  $\mu(r, j) = \sum_{n=1}^\infty \frac{1}{n^r(n + j)}$ holds for $p \ge 2$, $m \ge 1$, and $l > 1$
  (`tsum_mul_genHarmonic_div_add_mul_choose_series`), while substituting the finite closed form of
  Eq. `(7)` with $\mu_{\mathrm{closed}}(0, k) = -H_k$ extends the identity to all $p \ge 1$,
  $m \ge 1$, and $l > 1$ (`tsum_mul_genHarmonic_div_add_mul_choose`), matching the $p = 1$
  specialization on `main.tex` lines 1009–1011.
-/

@[expose] public section

namespace Papers.arxiv_2006_00620

open Finset Harmonic

/-! ### Order-$2$ Decompositions ($q = 2$), $l > 1$ Series, and Corollary 9 -/

private lemma choose_succ_mul_eq'' (k l : ℕ) :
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

private lemma one_div_mul_choose_sub_succ'' {k : ℕ} (hk : 1 ≤ k) (l : ℕ) :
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
    exact_mod_cast choose_succ_mul_eq'' k l
  field_simp
  push_cast at hrel1 hrel2 ⊢
  nlinarith

private lemma sum_alternating_choose_succ'' (l : ℕ) (g : ℕ → ℝ) :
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

private lemma choose_add_mono'' {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) :
    (a + c).choose c ≤ (b + d).choose d := by
  calc
    (a + c).choose c ≤ (b + c).choose c := Nat.choose_le_choose c (by omega)
    _ = (b + c).choose b := Nat.choose_symm_add.symm
    _ ≤ (b + d).choose b := Nat.choose_le_choose b (by omega)
    _ = (b + d).choose d := Nat.choose_symm_add

private lemma mul_genHarmonic_eq_genHyperharmonic_two (p n : ℕ) :
    (n : ℝ) * genHarmonic n (p : ℝ) =
      genHyperharmonic (p : ℤ) 2 n + genHarmonic n (((p : ℤ) - 1 : ℤ) : ℝ) -
        genHarmonic n (p : ℝ) := by
  have h := factorial_mul_genHyperharmonic_succ (p : ℤ) 1 n
  simp only [Nat.factorial_one, Nat.cast_one, one_mul, Int.reduceAdd, sum_range_succ,
    sum_range_zero, zero_add, pow_zero, rStirlingFirst_succ_zero, mul_one, Int.ofNat_zero,
    sub_zero, Int.cast_natCast, pow_one, rStirlingFirst_self] at h
  push_cast at h ⊢; linarith

private lemma add_sub_sum_shifted_choose {l : ℕ} (hl : 1 < l) (f g : ℕ → ℝ) :
    (∑ j ∈ range (l - 2 + 1), ((l - 2).choose j : ℝ) * (-1 : ℝ) ^ j * g j) +
      (∑ j ∈ range (l - 1 + 1), ((l - 1).choose j : ℝ) * (-1 : ℝ) ^ j * f j) -
      (∑ j ∈ range (l - 1 + 1), ((l - 1).choose j : ℝ) * (-1 : ℝ) ^ j * g j) =
      f 0 + ∑ j ∈ Icc 1 (l - 1),
        (-1 : ℝ) ^ j * (((l - 1).choose j : ℝ) * f j - ((l - 2).choose (j - 1) : ℝ) * g j) := by
  have hext : (∑ j ∈ range (l - 2 + 1), ((l - 2).choose j : ℝ) * (-1 : ℝ) ^ j * g j) =
      ∑ j ∈ range (l - 1 + 1), ((l - 2).choose j : ℝ) * (-1 : ℝ) ^ j * g j := by
    conv_rhs => rw [show l - 1 + 1 = (l - 2 + 1) + 1 by omega, sum_range_succ]
    rw [Nat.choose_eq_zero_of_lt (l - 2).lt_succ_self, Nat.cast_zero, zero_mul, zero_mul, add_zero]
  have hrng : range (l - 1 + 1) = insert 0 (Icc 1 (l - 1)) := by
    ext j; simp only [mem_range, mem_insert, mem_Icc]; omega
  have hdiff : (∑ j ∈ range (l - 2 + 1), ((l - 2).choose j : ℝ) * (-1 : ℝ) ^ j * g j) -
        (∑ j ∈ range (l - 1 + 1), ((l - 1).choose j : ℝ) * (-1 : ℝ) ^ j * g j) =
      -(∑ j ∈ Icc 1 (l - 1), (-1 : ℝ) ^ j * ((l - 2).choose (j - 1) : ℝ) * g j) := by
    rw [hext, ← sum_sub_distrib, hrng, sum_insert (by simp)]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, sub_self, zero_add,
      ← sum_neg_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    have hpas : ((l - 1).choose j : ℝ) = ((l - 2).choose j : ℝ) + ((l - 2).choose (j - 1) : ℝ) := by
      conv_lhs => rw [show l - 1 = (l - 2) + 1 by omega, show j = (j - 1) + 1 by omega]
      rw [Nat.choose_succ_succ, Nat.cast_add, add_comm]
      simp only [Nat.succ_eq_add_one, Nat.sub_add_cancel hj1]
    rw [hpas]; ring
  have hlead : (∑ j ∈ range (l - 1 + 1), ((l - 1).choose j : ℝ) * (-1 : ℝ) ^ j * f j) =
      f 0 + ∑ j ∈ Icc 1 (l - 1), (-1 : ℝ) ^ j * ((l - 1).choose j : ℝ) * f j := by
    rw [hrng, sum_insert (by simp), Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, one_mul]
    exact congrArg (f 0 + ·) (sum_congr rfl fun j _ ↦ by ring)
  have hcomb : (∑ j ∈ Icc 1 (l - 1), (-1 : ℝ) ^ j * ((l - 1).choose j : ℝ) * f j) -
      (∑ j ∈ Icc 1 (l - 1), (-1 : ℝ) ^ j * ((l - 2).choose (j - 1) : ℝ) * g j) =
      ∑ j ∈ Icc 1 (l - 1),
        (-1 : ℝ) ^ j * (((l - 1).choose j : ℝ) * f j - ((l - 2).choose (j - 1) : ℝ) * g j) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ ↦ by ring
  linarith [hdiff, hlead, hcomb]

/-- Order-$2$ decomposition of $\sum_{n=0}^\infty \frac{H_{n+1, p}}{\binom{n + 1 + l}{l}}$ into
three generalized hyperharmonic reciprocal-binomial series for $p \ge 2$ and $l > 1$. -/
theorem tsum_genHarmonic_div_choose_eq_add_sub {p l : ℕ} (hp : 2 ≤ p) (hl : 1 < l) :
    (∑' n : ℕ, genHarmonic (n + 1) (p : ℝ) / ((n + 1 + l).choose l : ℝ)) =
      (∑' n : ℕ, genHyperharmonic (p : ℤ) 2 (n + 1) /
          (((n + 1 : ℕ) : ℝ) * ((n + 1 + l).choose l : ℝ))) +
        (∑' n : ℕ, genHarmonic (n + 1) ((p - 1 : ℕ) : ℝ) /
          (((n + 1 : ℕ) : ℝ) * ((n + 1 + l).choose l : ℝ))) -
        ∑' n : ℕ, genHarmonic (n + 1) (p : ℝ) /
          (((n + 1 : ℕ) : ℝ) * ((n + 1 + l).choose l : ℝ)) := by
  have hs1 : Summable (fun n : ℕ ↦ genHyperharmonic (p : ℤ) 2 (n + 1) /
      (((n + 1 : ℕ) : ℝ) * ((n + 1 + l).choose l : ℝ))) := by
    simpa using summable_genHyperharmonic_div_mul_choose (p := p) (q := 2) (by omega) (by omega)
  have hs2 : Summable (fun n : ℕ ↦ genHarmonic (n + 1) ((p - 1 : ℕ) : ℝ) /
      (((n + 1 : ℕ) : ℝ) * ((n + 1 + l).choose l : ℝ))) := by
    simpa [genHyperharmonic_one_mid] using
      summable_genHyperharmonic_div_mul_choose (p := p - 1) (q := 1) (by omega) (by omega)
  have hs3 : Summable (fun n : ℕ ↦ genHarmonic (n + 1) (p : ℝ) /
      (((n + 1 : ℕ) : ℝ) * ((n + 1 + l).choose l : ℝ))) := by
    simpa [genHyperharmonic_one_mid] using
      summable_genHyperharmonic_div_mul_choose (p := p) (q := 1) (by omega) (by omega)
  rw [← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_sub hs3]
  refine tsum_congr fun n ↦ ?_
  have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hp_sub : (((p : ℤ) - 1 : ℤ) : ℝ) = ((p - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ p)]; push_cast; rfl
  have hrel := mul_genHarmonic_eq_genHyperharmonic_two p (n + 1)
  rw [hp_sub] at hrel
  rw [← mul_div_mul_left (genHarmonic (n + 1) (p : ℝ)) _ hn_ne, hrel, sub_div, add_div]

/-- Evaluation of $\sum_{n=0}^\infty \frac{H_{n+1, p}}{\binom{n + 1 + l}{l}}$ in terms of
$\mathrm{Re}\,\zeta(p)$ and `shiftedHarmonicSeries` for $p \ge 2$ and $l > 1$. -/
theorem tsum_genHarmonic_div_choose {p l : ℕ} (hp : 2 ≤ p) (hl : 1 < l) :
    (∑' n : ℕ, genHarmonic (n + 1) (p : ℝ) / ((n + 1 + l).choose l : ℝ)) =
      (riemannZeta (p : ℂ)).re +
        ∑ j ∈ Finset.Icc 1 (l - 1),
          (-1 : ℝ) ^ j * (((l - 1).choose j : ℝ) * shiftedHarmonicSeries (p - 1) j -
            ((l - 2).choose (j - 1) : ℝ) * shiftedHarmonicSeries p j) := by
  rw [tsum_genHarmonic_div_choose_eq_add_sub hp hl]
  have ht1 := tsum_genHyperharmonic_div_add_mul_choose_eq_sum_shifted (p := p) (q := 2) (l := l)
    (by omega) (by omega) 0
  have ht2 := tsum_genHyperharmonic_div_add_mul_choose_eq_sum_shifted (p := p - 1) (q := 1)
    (l := l) (by omega) (by omega) 0
  have ht3 := tsum_genHyperharmonic_div_add_mul_choose_eq_sum_shifted (p := p) (q := 1) (l := l)
    (by omega) (by omega) 0
  simp only [Nat.add_zero, zero_add, Nat.cast_ofNat, Nat.cast_one, genHyperharmonic_one_mid,
    Int.cast_natCast] at ht1 ht2 ht3
  rw [ht1, ht2, ht3, add_sub_sum_shifted_choose hl (fun j ↦ shiftedHarmonicSeries (p - 1) j)
    (fun j ↦ shiftedHarmonicSeries p j), shiftedHarmonicSeries_zero (by omega : 1 ≤ p - 1),
    show p - 1 + 1 = p by omega]

/-- Order-$2$ decomposition of
$\sum_{n=0}^\infty \frac{(n + 1) H_{n+1, p}}{(n + 1 + m)\binom{n + 1 + m + l}{l}}$ into three
generalized hyperharmonic reciprocal-binomial series for $p \ge 2$, $m \ge 1$, and $l > 1$. -/
theorem tsum_mul_genHarmonic_div_add_mul_choose_eq_add_sub {p m l : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m)
    (hl : 1 < l) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * genHarmonic (n + 1) (p : ℝ) /
        (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + l).choose l : ℝ))) =
      (∑' n : ℕ, genHyperharmonic (p : ℤ) 2 (n + 1) /
          (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + l).choose l : ℝ))) +
        (∑' n : ℕ, genHarmonic (n + 1) ((p - 1 : ℕ) : ℝ) /
          (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + l).choose l : ℝ))) -
        ∑' n : ℕ, genHarmonic (n + 1) (p : ℝ) /
          (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + l).choose l : ℝ)) := by
  have hs1 : Summable (fun n : ℕ ↦ genHyperharmonic (p : ℤ) 2 (n + 1) /
      (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + l).choose l : ℝ))) := by
    simpa using summable_genHyperharmonic_div_add_mul_choose (p := p) (q := 2)
      (by omega) (by omega) m
  have hs2 : Summable (fun n : ℕ ↦ genHarmonic (n + 1) ((p - 1 : ℕ) : ℝ) /
      (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + l).choose l : ℝ))) := by
    simpa [genHyperharmonic_one_mid] using
      summable_genHyperharmonic_div_add_mul_choose (p := p - 1) (q := 1) (by omega) (by omega) m
  have hs3 : Summable (fun n : ℕ ↦ genHarmonic (n + 1) (p : ℝ) /
      (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + l).choose l : ℝ))) := by
    simpa [genHyperharmonic_one_mid] using
      summable_genHyperharmonic_div_add_mul_choose (p := p) (q := 1) (by omega) (by omega) m
  rw [← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_sub hs3]
  refine tsum_congr fun n ↦ ?_
  have hp_sub : (((p : ℤ) - 1 : ℤ) : ℝ) = ((p - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ p)]; push_cast; rfl
  have hm_pos : (0 : ℝ) < ((n + 1 + m : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.add_pos_right (n + 1) hm)
  have hrel := mul_genHarmonic_eq_genHyperharmonic_two p (n + 1)
  rw [hp_sub] at hrel
  have hc_ne : ((n + 1 + m + l).choose l : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
  rw [div_eq_iff (mul_ne_zero hm_pos.ne' hc_ne), hrel]; field_simp [hm_pos.ne', hc_ne]

private lemma hasSum_one_div_choose_succ_succ (k s : ℕ) :
    HasSum (fun n : ℕ ↦ 1 / ((n + k + (s + 2)).choose (s + 2) : ℝ))
      ((((s + 2 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) * (1 / ((k + (s + 1)).choose (s + 1) : ℝ))) := by
  have hstep : ∀ n : ℕ,
      1 / ((n + k + (s + 2)).choose (s + 2) : ℝ) =
        (((s + 2 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) *
          (1 / ((n + k + (s + 1)).choose (s + 1) : ℝ) -
            1 / ((n + 1 + k + (s + 1)).choose (s + 1) : ℝ)) := fun n ↦ by
    have hc1_ne : ((n + k + (s + 1)).choose (s + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
    have hc2_ne : ((n + 1 + k + (s + 1)).choose (s + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
    have hc3_ne : ((n + k + (s + 2)).choose (s + 2) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
    have hs1_ne : ((s + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h1 : ((n + k + s + 2 : ℕ) : ℝ) * ((n + k + (s + 1)).choose (s + 1) : ℝ) =
        ((n + k + (s + 2)).choose (s + 2) : ℝ) * ((s + 2 : ℕ) : ℝ) := by
      have hnat := Nat.add_one_mul_choose_eq (n + k + (s + 1)) (s + 1)
      rw [show n + k + (s + 1) + 1 = n + k + (s + 2) by omega] at hnat
      rw [show n + k + s + 2 = n + k + (s + 2) by omega]
      exact_mod_cast hnat
    have h2 : ((n + k + 1 : ℕ) : ℝ) * ((n + 1 + k + (s + 1)).choose (s + 1) : ℝ) =
        ((s + 2 : ℕ) : ℝ) * ((n + k + (s + 2)).choose (s + 2) : ℝ) := by
      have hnat := choose_succ_mul_eq'' (n + k) (s + 1)
      rw [show n + k + 1 + (s + 1) = n + 1 + k + (s + 1) by omega,
        show n + k + (s + 1) + 1 = n + k + (s + 2) by omega] at hnat
      exact_mod_cast hnat
    field_simp
    push_cast at h1 h2 ⊢
    nlinarith
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity) _).mpr ?_
  have hsum : ∀ N : ℕ,
      (∑ n ∈ range N, 1 / ((n + k + (s + 2)).choose (s + 2) : ℝ)) =
        (((s + 2 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) *
          (1 / ((k + (s + 1)).choose (s + 1) : ℝ) -
            1 / ((N + k + (s + 1)).choose (s + 1) : ℝ)) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ, ih, hstep N]; ring
  simp_rw [hsum]
  have htend : Filter.Tendsto (fun N : ℕ ↦ 1 / ((N + k + (s + 1)).choose (s + 1) : ℝ))
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ by positivity) fun N ↦ ?_
    have hge : N + 1 ≤ (N + k + (s + 1)).choose (s + 1) := by
      have hmono := choose_add_mono'' (by omega : N ≤ N + k) (by omega : 1 ≤ s + 1)
      simpa [show N + k + (s + 1) = (N + k) + (s + 1) by omega] using hmono
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hge)
  simpa using (tendsto_const_nhds.sub htend).const_mul (((s + 2 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ))

private lemma hasSum_one_div_mul_choose_succ {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    HasSum (fun n : ℕ ↦ 1 / (((n + k : ℕ) : ℝ) * ((n + k + (s + 1)).choose (s + 1) : ℝ)))
      (1 / ((k : ℝ) * ((k + s).choose s : ℝ))) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity) _).mpr ?_
  have hsum : ∀ N : ℕ, (∑ n ∈ range N,
        1 / (((n + k : ℕ) : ℝ) * ((n + k + (s + 1)).choose (s + 1) : ℝ))) =
      1 / ((k : ℝ) * ((k + s).choose s : ℝ)) -
        1 / (((N + k : ℕ) : ℝ) * ((N + k + s).choose s : ℝ)) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      have htel := one_div_mul_choose_sub_succ'' (k := N + k) (by omega) s
      rw [show N + k + 1 = N + 1 + k by omega,
        show N + k + s + 1 = N + k + (s + 1) by omega] at htel
      rw [sum_range_succ, ih]; linarith
  simp_rw [hsum]
  have htend : Filter.Tendsto
      (fun N : ℕ ↦ 1 / (((N + k : ℕ) : ℝ) * ((N + k + s).choose s : ℝ))) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ by positivity) fun N ↦ ?_
    have hch : (1 : ℝ) ≤ ((N + k + s).choose s : ℝ) :=
      Nat.one_le_cast.mpr (Nat.choose_pos (by omega))
    have hNk : (N : ℝ) + 1 ≤ ((N + k : ℕ) : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ N + k)
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  simpa using tendsto_const_nhds.sub htend

private lemma sum_alternating_choose_harmonic (m s : ℕ) :
    (∑ j ∈ range (s + 2), (-1 : ℝ) ^ j * ((s + 1).choose j : ℝ) * (harmonic (m + j) : ℝ)) =
      -(1 / (((m + 1 : ℕ) : ℝ) * ((m + 1 + s).choose s : ℝ))) := by
  induction s generalizing m with
  | zero =>
    rw [sum_range_succ, sum_range_one]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero, pow_one,
      Nat.choose_self, harmonic_succ]; push_cast; field_simp; ring
  | succ s ih =>
    rw [sum_alternating_choose_succ'' (s + 1) (fun j ↦ (harmonic (m + j) : ℝ)), ih m]
    have hshift : (∑ j ∈ range (s + 2),
          (-1 : ℝ) ^ j * ((s + 1).choose j : ℝ) * (harmonic (m + (j + 1)) : ℝ)) =
        ∑ j ∈ range (s + 2),
          (-1 : ℝ) ^ j * ((s + 1).choose j : ℝ) * (harmonic ((m + 1) + j) : ℝ) :=
      sum_congr rfl fun j _ ↦ by rw [show m + (j + 1) = (m + 1) + j by omega]
    have htel := one_div_mul_choose_sub_succ'' (k := m + 1) (by omega) s
    rw [show m + 1 + s + 1 = m + 1 + (s + 1) by omega] at htel
    rw [hshift, ih (m + 1)]; linarith

private lemma tsum_mul_harmonic_div_add_mul_choose_aux {m l : ℕ} (hm : 1 ≤ m) (hl : 1 < l) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * genHarmonic (n + 1) 1 /
        (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + l).choose l : ℝ))) =
      shiftedHarmonicClosed 0 m +
        ∑ j ∈ Icc 1 (l - 1),
          (-1 : ℝ) ^ j * (((l - 1).choose j : ℝ) * shiftedHarmonicClosed 0 (m + j) -
            ((l - 2).choose (j - 1) : ℝ) * shiftedHarmonicClosed 1 (m + j)) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hl
  have hs1 : Summable (fun n : ℕ ↦ genHyperharmonic 1 2 (n + 1) /
      (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + (s + 2)).choose (s + 2) : ℝ))) := by
    simpa using summable_genHyperharmonic_div_add_mul_choose (p := 1) (q := 2) (l := s + 2)
      le_rfl (by omega) m
  have hs3 : Summable (fun n : ℕ ↦ genHarmonic (n + 1) 1 /
      (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + (s + 2)).choose (s + 2) : ℝ))) := by
    simpa [genHyperharmonic_one_mid] using summable_genHyperharmonic_div_add_mul_choose
      (p := 1) (q := 1) (l := s + 2) le_rfl (by omega) m
  have hs_mid : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) /
      (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + (s + 2)).choose (s + 2) : ℝ)))
      (1 / (((m + 1 : ℕ) : ℝ) * ((m + 1 + s).choose s : ℝ))) := by
    have hcomb := (hasSum_one_div_choose_succ_succ (m + 1) s).sub
      ((hasSum_one_div_mul_choose_succ (k := m + 1) (by omega) (s + 1)).mul_left (m : ℝ))
    have hval : (((s + 2 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) *
          (1 / ((m + 1 + (s + 1)).choose (s + 1) : ℝ)) -
        (m : ℝ) * (1 / (((m + 1 : ℕ) : ℝ) * ((m + 1 + (s + 1)).choose (s + 1) : ℝ))) =
        1 / (((m + 1 : ℕ) : ℝ) * ((m + 1 + s).choose s : ℝ)) := by
      have hrel : ((m + 1 + s + 1 : ℕ) : ℝ) * ((m + 1 + s).choose s : ℝ) =
          ((m + 1 + (s + 1)).choose (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ) := by
        have hnat := Nat.add_one_mul_choose_eq (m + 1 + s) s
        rw [show m + 1 + s + 1 = m + 1 + (s + 1) by omega] at hnat; exact_mod_cast hnat
      have hc1_ne : ((m + 1 + (s + 1)).choose (s + 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
      have hc0_ne : ((m + 1 + s).choose s : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
      have hs1_ne : ((s + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp; push_cast at hrel ⊢; nlinarith
    rw [hval] at hcomb; refine hcomb.congr_fun fun n ↦ ?_
    have hnm_ne : ((n + 1 + m : ℕ) : ℝ) ≠ 0 := by positivity
    have hc_ne : ((n + 1 + m + (s + 2)).choose (s + 2) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
    simp only [show n + (m + 1) = n + 1 + m by omega]
    rw [show ((n + 1 : ℕ) : ℝ) = ((n + 1 + m : ℕ) : ℝ) - (m : ℝ) by push_cast; ring]; field_simp
  have hcongr : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * genHarmonic (n + 1) 1 /
      (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + (s + 2)).choose (s + 2) : ℝ))) =
      fun n ↦ genHyperharmonic 1 2 (n + 1) /
          (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + (s + 2)).choose (s + 2) : ℝ)) +
        ((n + 1 : ℕ) : ℝ) / (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + (s + 2)).choose (s + 2) : ℝ)) -
        genHarmonic (n + 1) 1 /
          (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + (s + 2)).choose (s + 2) : ℝ)) := by
    ext n; have hrel := mul_genHarmonic_eq_genHyperharmonic_two 1 (n + 1)
    simp only [Nat.cast_one, sub_self, Int.cast_zero, genHarmonic_zero] at hrel
    rw [hrel, sub_div, add_div]
  rw [hcongr, (hs1.add hs_mid.summable).tsum_sub hs3, hs1.tsum_add hs_mid.summable, hs_mid.tsum_eq]
  have ht1 := tsum_genHyperharmonic_div_add_mul_choose_eq_sum_shifted (p := 1) (q := 2)
    (l := s + 2) le_rfl (by omega) m
  have ht3 := tsum_genHyperharmonic_div_add_mul_choose_eq_sum_shifted (p := 1) (q := 1)
    (l := s + 2) le_rfl (by omega) m
  simp only [Nat.cast_one, Nat.cast_ofNat, genHyperharmonic_one_mid, Int.cast_one] at ht1 ht3
  have hcl1 : ∀ j : ℕ, shiftedHarmonicSeries 1 (m + j) = shiftedHarmonicClosed 1 (m + j) :=
    fun j ↦ shiftedHarmonicSeries_eq_closed le_rfl (by omega)
  have hmid_val : 1 / (((m + 1 : ℕ) : ℝ) * ((m + 1 + s).choose s : ℝ)) =
      ∑ j ∈ range (s + 2 - 1 + 1),
        ((s + 2 - 1).choose j : ℝ) * (-1 : ℝ) ^ j * shiftedHarmonicClosed 0 (m + j) := by
    have hharm := sum_alternating_choose_harmonic m s
    rw [show s + 2 - 1 = s + 1 by omega, show s + 1 + 1 = s + 2 from rfl]
    have hneg : (∑ j ∈ range (s + 2),
        ((s + 1).choose j : ℝ) * (-1 : ℝ) ^ j * shiftedHarmonicClosed 0 (m + j)) =
        -(∑ j ∈ range (s + 2), (-1 : ℝ) ^ j * ((s + 1).choose j : ℝ) * (harmonic (m + j) : ℝ)) := by
      simp_rw [shiftedHarmonicClosed_zero, ← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
    linarith
  rw [ht1, ht3, hmid_val]; simp_rw [hcl1]
  simpa [add_zero] using add_sub_sum_shifted_choose (l := s + 2) (by omega)
    (fun j ↦ shiftedHarmonicClosed 0 (m + j)) (fun j ↦ shiftedHarmonicClosed 1 (m + j))

/-- Closed-form evaluation of
$\sum_{n=0}^\infty \frac{(n + 1) H_{n+1, p}}{(n + 1 + m)\binom{n + 1 + m + l}{l}}$ in terms of
`shiftedHarmonicClosed` for all $p \ge 1$, $m \ge 1$, and $l > 1$, valid including $p = 1$ via
$\mu_{\mathrm{closed}}(0, k) = -H_k$. -/
theorem tsum_mul_genHarmonic_div_add_mul_choose {p m l : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    (hl : 1 < l) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * genHarmonic (n + 1) (p : ℝ) /
        (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + l).choose l : ℝ))) =
      shiftedHarmonicClosed (p - 1) m +
        ∑ j ∈ Finset.Icc 1 (l - 1),
          (-1 : ℝ) ^ j * (((l - 1).choose j : ℝ) * shiftedHarmonicClosed (p - 1) (m + j) -
            ((l - 2).choose (j - 1) : ℝ) * shiftedHarmonicClosed p (m + j)) := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · simpa using tsum_mul_harmonic_div_add_mul_choose_aux hm hl
  · rw [tsum_mul_genHarmonic_div_add_mul_choose_eq_add_sub hp2 hm hl]
    have ht1 := tsum_genHyperharmonic_div_add_mul_choose_eq_sum_shifted (p := p) (q := 2) (l := l)
      (by omega) (by omega) m
    have ht2 := tsum_genHyperharmonic_div_add_mul_choose_eq_sum_shifted (p := p - 1) (q := 1)
      (l := l) (by omega) (by omega) m
    have ht3 := tsum_genHyperharmonic_div_add_mul_choose_eq_sum_shifted (p := p) (q := 1) (l := l)
      (by omega) (by omega) m
    simp only [Nat.cast_ofNat, Nat.cast_one, genHyperharmonic_one_mid, Int.cast_natCast]
      at ht1 ht2 ht3
    rw [ht1, ht2, ht3]
    simp_rw [fun j ↦ shiftedHarmonicSeries_eq_closed (by omega : 1 ≤ p) (by omega : 1 ≤ m + j),
      fun j ↦ shiftedHarmonicSeries_eq_closed (by omega : 1 ≤ p - 1) (by omega : 1 ≤ m + j)]
    simpa [add_zero] using add_sub_sum_shifted_choose hl
      (fun j ↦ shiftedHarmonicClosed (p - 1) (m + j)) (fun j ↦ shiftedHarmonicClosed p (m + j))

/-- Evaluation of
$\sum_{n=0}^\infty \frac{(n + 1) H_{n+1, p}}{(n + 1 + m)\binom{n + 1 + m + l}{l}}$ in terms of
convergent `shiftedHarmonicSeries` values $\mu(p - 1, \cdot)$ and $\mu(p, \cdot)$ for $p \ge 2$,
$m \ge 1$, and $l > 1$ (Corollary 9). -/
theorem tsum_mul_genHarmonic_div_add_mul_choose_series {p m l : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m)
    (hl : 1 < l) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * genHarmonic (n + 1) (p : ℝ) /
        (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + l).choose l : ℝ))) =
      shiftedHarmonicSeries (p - 1) m +
        ∑ j ∈ Finset.Icc 1 (l - 1),
          (-1 : ℝ) ^ j * (((l - 1).choose j : ℝ) * shiftedHarmonicSeries (p - 1) (m + j) -
            ((l - 2).choose (j - 1) : ℝ) * shiftedHarmonicSeries p (m + j)) := by
  rw [tsum_mul_genHarmonic_div_add_mul_choose (by omega) hm hl,
    ← shiftedHarmonicSeries_eq_closed (by omega) hm]
  exact congrArg _ (sum_congr rfl fun j _ ↦ by
    rw [← shiftedHarmonicSeries_eq_closed (by omega) (by omega : 1 ≤ m + j),
      ← shiftedHarmonicSeries_eq_closed (by omega) (by omega : 1 ≤ m + j)])

/-- Closed-form evaluation of
$\sum_{n=0}^\infty \frac{(n + 1) H_{n+1, p}}{(n + 1 + m)(n + 1 + m + 1)(n + 1 + m + 2)}$ for all
$p \ge 1$ and $m \ge 1$ ($l = 2$ specialization of Corollary 9). -/
theorem tsum_mul_genHarmonic_div_prod_three {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * genHarmonic (n + 1) (p : ℝ) /
        (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + 1 : ℕ) : ℝ) * ((n + 1 + m + 2 : ℕ) : ℝ))) =
      (-1 : ℝ) ^ (p + 1) * ((m + 2 : ℕ) : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) ^ p) *
          (harmonic (m + 1) : ℝ) +
        (-1 : ℝ) ^ p * (harmonic m : ℝ) / (2 * (m : ℝ) ^ (p - 1)) +
        (∑ k ∈ Finset.Icc 1 (p - 2), (-1 : ℝ) ^ (k - 1) *
          (1 / (2 * (m : ℝ) ^ k) - 1 / (2 * ((m + 1 : ℕ) : ℝ) ^ k)) *
          (riemannZeta (((p - k : ℕ) : ℂ))).re) +
        ∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ℝ) ^ (k - 1) / (2 * ((m + 1 : ℕ) : ℝ) ^ k) *
          (riemannZeta (((p + 1 - k : ℕ) : ℂ))).re := by
  have hprod : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * genHarmonic (n + 1) (p : ℝ) /
        (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + 1 : ℕ) : ℝ) * ((n + 1 + m + 2 : ℕ) : ℝ)) =
      (1 / 2 : ℝ) * (((n + 1 : ℕ) : ℝ) * genHarmonic (n + 1) (p : ℝ) /
        (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + 2).choose 2 : ℝ))) := fun n ↦ by
    have hnat := Nat.add_one_mul_choose_eq (n + 1 + m + 1) 1
    rw [Nat.choose_one_right, show n + 1 + m + 1 + 1 = n + 1 + m + 2 by omega] at hnat
    have hch : 2 * ((n + 1 + m + 2).choose 2 : ℝ) =
        ((n + 1 + m + 1 : ℕ) : ℝ) * ((n + 1 + m + 2 : ℕ) : ℝ) := by
      have hreal : ((n + 1 + m + 2 : ℕ) : ℝ) * ((n + 1 + m + 1 : ℕ) : ℝ) =
          ((n + 1 + m + 2).choose 2 : ℝ) * 2 := by exact_mod_cast hnat
      linarith
    have hden1 : ((n + 1 + m : ℕ) : ℝ) ≠ 0 := by positivity
    have hden2 : ((n + 1 + m + 1 : ℕ) : ℝ) * ((n + 1 + m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mul_assoc ((n + 1 + m : ℕ) : ℝ), ← hch]; field_simp
  simp_rw [hprod]
  rw [tsum_mul_left, tsum_mul_genHarmonic_div_add_mul_choose hp hm (l := 2) (by decide)]
  simp only [show (2 - 1 : ℕ) = 1 by rfl, show (2 - 2 : ℕ) = 0 by rfl, Icc_self, sum_singleton,
    pow_one, Nat.choose_self, Nat.cast_one, one_mul]
  rcases eq_or_lt_of_le hp with rfl | hp2
  · simp only [show (1 - 1 : ℕ) = 0 by rfl, Icc_eq_empty_of_lt Nat.zero_lt_one, sum_empty,
      add_zero, shiftedHarmonicClosed_zero, shiftedHarmonicClosed_one (by omega : 1 ≤ m + 1),
      Nat.reduceAdd, pow_zero, mul_one, pow_one]
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hhm : (harmonic (m + 1) : ℝ) = (harmonic m : ℝ) + ((m + 1 : ℕ) : ℝ)⁻¹ := by
      rw [harmonic_succ]; push_cast; rfl
    rw [hhm]; field_simp; push_cast; ring
  · rw [shiftedHarmonicClosed_def (p - 1) m, shiftedHarmonicClosed_def (p - 1) (m + 1),
      shiftedHarmonicClosed_def p (m + 1)]
    have hpz1 : (((p - 1 : ℕ) : ℤ) - 1) = ((p - 2 : ℕ) : ℤ) := by omega
    have hpz2 : ((p : ℤ) - 1) = ((p - 1 : ℕ) : ℤ) := by omega
    have hsgn_p2 : (-1 : ℝ) ^ ((p - 2 : ℕ) : ℤ) = (-1 : ℝ) ^ p := by
      rw [zpow_natCast, show p = (p - 2) + 2 by omega, pow_add]; norm_num
    have hsgn_p1 : (-1 : ℝ) ^ ((p - 1 : ℕ) : ℤ) = (-1 : ℝ) ^ (p + 1) := by
      rw [zpow_natCast, show p + 1 = (p - 1) + 2 by omega, pow_add]; norm_num
    have hidx_k : ∀ k : ℕ, p - 1 + 1 - k = p - k := fun _ ↦ by omega
    simp only [hpz1, hpz2, hsgn_p2, hsgn_p1, hidx_k, show p - 1 - 1 = p - 2 by omega]
    have hsum1 :
        (1 / 2 : ℝ) * (∑ k ∈ Icc 1 (p - 2),
            (-1 : ℝ) ^ (k - 1) / (m : ℝ) ^ k * (riemannZeta (((p - k : ℕ) : ℂ))).re) -
          (1 / 2 : ℝ) * (∑ k ∈ Icc 1 (p - 2),
            (-1 : ℝ) ^ (k - 1) / ((m + 1 : ℕ) : ℝ) ^ k * (riemannZeta (((p - k : ℕ) : ℂ))).re) =
          ∑ k ∈ Icc 1 (p - 2),
            (-1 : ℝ) ^ (k - 1) *
              (1 / (2 * (m : ℝ) ^ k) - 1 / (2 * ((m + 1 : ℕ) : ℝ) ^ k)) *
              (riemannZeta (((p - k : ℕ) : ℂ))).re := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
    have hsum2 :
        (1 / 2 : ℝ) * (∑ k ∈ Icc 1 (p - 1),
            (-1 : ℝ) ^ (k - 1) / ((m + 1 : ℕ) : ℝ) ^ k *
              (riemannZeta (((p + 1 - k : ℕ) : ℂ))).re) =
          ∑ k ∈ Icc 1 (p - 1),
            (-1 : ℝ) ^ (k - 1) / (2 * ((m + 1 : ℕ) : ℝ) ^ k) *
              (riemannZeta (((p + 1 - k : ℕ) : ℂ))).re := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    have hhm0 :
        (1 / 2 : ℝ) * ((-1 : ℝ) ^ p * (harmonic m : ℝ) / (m : ℝ) ^ (p - 1)) =
          (-1 : ℝ) ^ p * (harmonic m : ℝ) / (2 * (m : ℝ) ^ (p - 1)) := by ring
    have hhm1 :
        -(1 / 2 : ℝ) * ((-1 : ℝ) ^ p * (harmonic (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (p - 1)) +
          (1 / 2 : ℝ) * ((-1 : ℝ) ^ (p + 1) * (harmonic (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ p) =
          (-1 : ℝ) ^ (p + 1) * ((m + 2 : ℕ) : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) ^ p) *
            (harmonic (m + 1) : ℝ) := by
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hpow_p : ((m + 1 : ℕ) : ℝ) ^ p = ((m + 1 : ℕ) : ℝ) ^ (p - 1) * ((m + 1 : ℕ) : ℝ) := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
      have hsgn : -((-1 : ℝ) ^ p) = (-1 : ℝ) ^ (p + 1) := by rw [pow_succ]; ring
      rw [hpow_p, ← hsgn, show ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
      field_simp; ring
    linarith [hsum1, hsum2, hhm0, hhm1]

/-- Weight-$1$ evaluation
$\sum_{n=0}^\infty \frac{(n + 1) H_{n+1}}{(n + 1 + m)(n + 1 + m + 1)(n + 1 + m + 2)} =
\frac{1}{2(m + 1)}(H_{m + 1} + 1)$ for $m \ge 1$. -/
theorem tsum_mul_harmonic_div_prod_three {m : ℕ} (hm : 1 ≤ m) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (harmonic (n + 1) : ℝ) /
        (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + 1 : ℕ) : ℝ) * ((n + 1 + m + 2 : ℕ) : ℝ))) =
      1 / (2 * ((m + 1 : ℕ) : ℝ)) * ((harmonic (m + 1) : ℝ) + 1) := by
  have hlhs : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (harmonic (n + 1) : ℝ) /
        (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + 1 : ℕ) : ℝ) * ((n + 1 + m + 2 : ℕ) : ℝ))) =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * genHarmonic (n + 1) 1 /
        (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + 1 : ℕ) : ℝ) * ((n + 1 + m + 2 : ℕ) : ℝ)) := by
    simp_rw [genHarmonic_one]
  have h := tsum_mul_genHarmonic_div_prod_three (p := 1) le_rfl hm
  simp only [Nat.cast_one, Nat.reduceAdd, pow_one, show (1 - 1 : ℕ) = 0 by rfl, pow_zero, mul_one,
    Icc_eq_empty_of_lt Nat.zero_lt_one, sum_empty, add_zero] at h
  rw [hlhs, h]
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hhm : (harmonic (m + 1) : ℝ) = (harmonic m : ℝ) + ((m + 1 : ℕ) : ℝ)⁻¹ := by
    rw [harmonic_succ]; push_cast; rfl
  rw [show (harmonic m : ℝ) = (harmonic (m + 1) : ℝ) - ((m + 1 : ℕ) : ℝ)⁻¹ by linarith]
  field_simp; push_cast; ring

/-- Weight-$2$ evaluation
$\sum_{n=0}^\infty \frac{(n + 1) H_{n+1, 2}}{(n + 1 + m)(n + 1 + m + 1)(n + 1 + m + 2)} =
\frac{\pi^2}{12(m + 1)} - \frac{m + 2}{2(m + 1)^2} H_{m + 1} + \frac{1}{2m} H_m$ for $m \ge 1$. -/
theorem tsum_mul_genHarmonic_two_div_prod_three {m : ℕ} (hm : 1 ≤ m) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * genHarmonic (n + 1) 2 /
        (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + 1 : ℕ) : ℝ) * ((n + 1 + m + 2 : ℕ) : ℝ))) =
      Real.pi ^ 2 / (12 * ((m + 1 : ℕ) : ℝ)) -
        ((m + 2 : ℕ) : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) ^ 2) * (harmonic (m + 1) : ℝ) +
        1 / (2 * (m : ℝ)) * (harmonic m : ℝ) := by
  have h := tsum_mul_genHarmonic_div_prod_three (p := 2) (by decide) hm
  simp only [Nat.cast_ofNat, Nat.reduceAdd, show (2 - 1 : ℕ) = 1 by rfl,
    show (2 - 2 : ℕ) = 0 by rfl, pow_one, Icc_eq_empty_of_lt Nat.zero_lt_one, Icc_self, sum_empty,
    sum_singleton, add_zero, pow_zero, show (3 - 1 : ℕ) = 2 by rfl, riemannZeta_two_re] at h
  rw [h]; ring

/-- Weight-$3$ evaluation
$\sum_{n=0}^\infty \frac{(n + 1) H_{n+1, 3}}{(n + 1 + m)(n + 1 + m + 1)(n + 1 + m + 2)} =
\frac{\mathrm{Re}\,\zeta(3)}{2(m + 1)} + \frac{\pi^2}{12 m (m + 1)^2} +
\frac{m + 2}{2(m + 1)^3} H_{m + 1} - \frac{1}{2m^2} H_m$ for $m \ge 1$. -/
theorem tsum_mul_genHarmonic_three_div_prod_three {m : ℕ} (hm : 1 ≤ m) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * genHarmonic (n + 1) 3 /
        (((n + 1 + m : ℕ) : ℝ) * ((n + 1 + m + 1 : ℕ) : ℝ) * ((n + 1 + m + 2 : ℕ) : ℝ))) =
      (riemannZeta 3).re / (2 * ((m + 1 : ℕ) : ℝ)) +
        Real.pi ^ 2 / (12 * (m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2) +
        ((m + 2 : ℕ) : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) ^ 3) * (harmonic (m + 1) : ℝ) -
        1 / (2 * (m : ℝ) ^ 2) * (harmonic m : ℝ) := by
  have h := tsum_mul_genHarmonic_div_prod_three (p := 3) (by decide) hm
  have hI2 : Icc (1 : ℕ) (3 - 1) = {1, 2} := by decide
  rw [hI2, sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), sum_singleton] at h
  simp only [Nat.cast_ofNat, Nat.reduceAdd, show (3 - 1 : ℕ) = 2 by rfl,
    show (3 - 2 : ℕ) = 1 by rfl, Icc_self, sum_singleton, Nat.sub_self, pow_zero, pow_one, one_mul,
    show (4 - 1 : ℕ) = 3 by rfl, riemannZeta_two_re] at h
  rw [h]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hpi : ((1 / (2 * (m : ℝ)) - 1 / (2 * ((m + 1 : ℕ) : ℝ))) * (Real.pi ^ 2 / 6)) +
      ((-1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) ^ 2) * (Real.pi ^ 2 / 6)) =
      Real.pi ^ 2 / (12 * (m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2) := by field_simp; push_cast; ring
  linear_combination hpi

end Papers.arxiv_2006_00620
