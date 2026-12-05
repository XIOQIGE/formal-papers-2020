module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Hoelscher, Eyvindur Ari Palsson,
   "Counting Restricted Partitions of Integers into Fractions: Symmetry and Modes of the
   Generating Function and a Connection to $\omega(t)$", arXiv:2011.14502,
   https://arxiv.org/abs/2011.14502. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_2011_14502.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Term Closed-Form Formulas, Partition Tables, and Diophantine Equations

This module formalizes the exact closed-form expressions for two-term odd-numerator fractional
partitions $f_{O_j, 2}(k)$, the vanishing criterion $f_{O_j, h}(k) = 0$ for $k \ge 2h$,
verified multi-term partition table entries for $h \in \{3, 4, 5, 6, 7, 8\}$, and the
characterization of ordered distinct integer solutions to the variable-arity nonlinear
Diophantine equation $2(n_1 + \dots + n_h) - (kj + h) = 0$ under standard Lean axioms from
Hoelscher and Palsson (`arXiv:2011.14502`).

## Main declarations

- `mem_oddFracCardSet_two_one_iff`, `oddFracPartitionsCard_two_one_nat`,
  `oddFracPartitionsCard_two_one_complex`: combinatorial characterization and closed-form complex
  expression for $f_{O_j, 2}(1)$.
- `two_terms_sum_eq_two_iff`, `odd_pair_sum_eq_two_mul_iff`, `odd_pair_equidistant_iff`,
  `mem_oddFracCardSet_two_two_iff`, `oddFracPartitionsCard_two_two_nat`,
  `oddFracPartitionsCard_two_two_add_two`, `oddFracPartitionsCard_two_two_rat`,
  `oddFracPartitionsCard_two_two_complex`: equidistant-pair uniqueness, recurrence
  $f_{O_{j+2}, 2}(2) = 1 + f_{O_j, 2}(2)$, and closed form for $f_{O_j, 2}(2)$.
- `oddFracPartitionsCard_two_three_eq_two_one`, `oddFracPartitionsCard_two_three_nat`,
  `oddFracPartitionsCard_two_three_complex`: equality $f_{O_j, 2}(3) = f_{O_j, 2}(1)$ via
  reflection symmetry and closed-form expression for $f_{O_j, 2}(3)$.
- `oddFracPartitionsCard_eq_zero_of_two_mul_le`, `oddFracPartitionsCard_two_eq_zero_of_three_lt`,
  `oddFracPartitionsCard_two_closed_form`, `rOddCardPoly_two_eq`,
  `coeff_rOddCardPoly_two_complex`, `rOddCardPoly_two_of_le_two`: general vanishing for $k \ge 2h$
  and full piecewise closed form for $f_{O_j, 2}(k)$ and $r_2(x)$.
- `oddFracPartitionsCard_nine_three_table`, `oddFracPartitionsCard_eight_four_table`,
  `oddFracPartitionsCard_nine_five_table`, `oddFracPartitionsCard_eight_six_table`,
  `oddFracPartitionsCard_nine_seven_table`, `oddFracPartitionsCard_ten_eight_table`: verified rows
  from the multi-term partition tables ($h \in \{3, 4, 5, 6, 7, 8\}$).
- `oddDiophantineSols`, `card_oddDiophantineSols_eq`,
  `oddDiophantineSols_eq_empty_of_lt_three`, `oddDiophantineSols_eq_empty_of_two_mul_le`,
  `exists_nonempty_oddDiophantineSols_of_two_lt`, `oddDiophantineSols_three_two_one_eq_empty`,
  `oddDiophantineSols_eq_empty_of_odd_of_even`, `card_oddDiophantineSols_two_mul_sub`,
  `two_mul_sub_lt_of_oddDiophantineSols_nonempty`, `oddDiophantine_characterization`: ordered
  Diophantine solution set, factorial counting bridge $h!\, f_{O_j, h}(k)$, impossibility bounds,
  contingent solvability, and reflection symmetry.

## Source correspondence

Source file:
`Counting_Restricted_Partitions_of_Integers_into_Fractions_arxiv.tex`
(`arXiv:2011.14502`).

- Section 3 (lines 400–427) and Section 7 (Lemmas 0.1–0.5, lines 893–1039):
  `oddFracPartitionsCard_two_one_nat`,
  `oddFracPartitionsCard_two_one_complex`, `two_terms_sum_eq_two_iff`,
  `oddFracPartitionsCard_two_two_nat`, `oddFracPartitionsCard_two_two_add_two`,
  `oddFracPartitionsCard_two_two_rat`, `oddFracPartitionsCard_two_two_complex`,
  `oddFracPartitionsCard_two_three_nat`, `oddFracPartitionsCard_two_three_complex`,
  `oddFracPartitionsCard_eq_zero_of_two_mul_le`, `oddFracPartitionsCard_two_eq_zero_of_three_lt`,
  `oddFracPartitionsCard_two_closed_form`, `rOddCardPoly_two_eq`.
- Section 8 (lines 1040–1282): `oddFracPartitionsCard_nine_three_table`,
  `oddFracPartitionsCard_eight_four_table`, `oddFracPartitionsCard_nine_five_table`,
  `oddFracPartitionsCard_eight_six_table`, `oddFracPartitionsCard_nine_seven_table`,
  `oddFracPartitionsCard_ten_eight_table`.
- Section 10, Proposition 0.1 (lines 1320–1374):
  `oddDiophantineSols`, `card_oddDiophantineSols_eq`,
  `oddDiophantineSols_eq_empty_of_lt_three`, `oddDiophantineSols_eq_empty_of_two_mul_le`,
  `exists_nonempty_oddDiophantineSols_of_two_lt`, `oddDiophantineSols_three_two_one_eq_empty`,
  `oddDiophantineSols_eq_empty_of_odd_of_even`, `card_oddDiophantineSols_two_mul_sub`,
  `two_mul_sub_lt_of_oddDiophantineSols_nonempty`, `oddDiophantine_characterization`.
-/

public section

namespace Papers.arxiv_2011_14502

/-! ### Reflection and complement symmetries (internal helpers) -/

private lemma reflect_mem_Icc {j n : ℕ} (hn : n ∈ Finset.Icc 1 j) :
    j + 1 - n ∈ Finset.Icc 1 j := by
  rw [Finset.mem_Icc] at hn ⊢
  omega

private lemma injOn_reflect (j : ℕ) : Set.InjOn (fun n : ℕ ↦ j + 1 - n) (Finset.Icc 1 j) := by
  intro a ha b hb hab
  rw [Finset.coe_Icc, Set.mem_Icc] at ha hb
  dsimp only at hab
  omega

private lemma image_reflect_involutive {j : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 j) :
    (A.image (fun n ↦ j + 1 - n)).image (fun n ↦ j + 1 - n) = A := by
  ext x
  simp only [Finset.mem_image]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, ⟨z, hz, rfl⟩, hy⟩
    have hz' := Finset.mem_Icc.mp (hA hz)
    obtain rfl : x = z := by omega
    exact hz
  · have hx' := Finset.mem_Icc.mp (hA hx)
    exact ⟨j + 1 - x, ⟨x, hx, rfl⟩, by omega⟩

private lemma sum_reflect_two_mul_sub_one_add {j : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 j) :
    (∑ n ∈ A.image (fun n ↦ j + 1 - n), (2 * n - 1)) + ∑ n ∈ A, (2 * n - 1) =
      2 * A.card * j := by
  rw [Finset.sum_image ((injOn_reflect j).mono hA), ← Finset.sum_add_distrib]
  have hsum : ∑ n ∈ A, ((2 * (j + 1 - n) - 1) + (2 * n - 1)) = ∑ _ ∈ A, (2 * j) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn' := Finset.mem_Icc.mp (hA hn)
    omega
  rw [hsum, Finset.sum_const, smul_eq_mul]
  ring

private lemma oddFracPartitionsCard_reflect (j h k : ℕ) (hk : k ≤ 2 * h) :
    oddFracPartitionsCard j h (2 * h - k) = oddFracPartitionsCard j h k := by
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj
  · simp
  · rw [oddFracPartitionsCard_def, oddFracPartitionsCard_def]
    refine (Finset.card_bij (fun A _ ↦ A.image (fun n ↦ j + 1 - n)) ?_ ?_ ?_).symm
    · intro A hA
      rw [mem_oddFracCardSet] at hA ⊢
      obtain ⟨_, hAsub, hAcard, hAsum⟩ := hA
      have hnum := (sum_odd_div_eq_iff hj hAsub).mp hAsum
      have hinj := (injOn_reflect j).mono hAsub
      have hBsub : A.image (fun n ↦ j + 1 - n) ⊆ Finset.Icc 1 j := fun x hx ↦ by
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
        exact reflect_mem_Icc (hAsub hn)
      have hBcard : (A.image (fun n ↦ j + 1 - n)).card = h := by
        rw [Finset.card_image_of_injOn hinj, hAcard]
      have hBsum := sum_reflect_two_mul_sub_one_add hAsub
      rw [hAcard, hnum] at hBsum
      have hmul : (2 * h - k) * j + k * j = 2 * h * j := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hk]
      have hBnum : ∑ n ∈ A.image (fun n ↦ j + 1 - n), (2 * n - 1) = (2 * h - k) * j := by
        omega
      exact ⟨hj.ne', hBsub, hBcard, (sum_odd_div_eq_iff (k := 2 * h - k) hj hBsub).mpr hBnum⟩
    · intro A₁ hA₁ A₂ hA₂ hEq
      have h1 := (mem_oddFracCardSet.mp hA₁).2.1
      have h2 := (mem_oddFracCardSet.mp hA₂).2.1
      rw [← image_reflect_involutive h1, hEq, image_reflect_involutive h2]
    · intro B hB
      rw [mem_oddFracCardSet] at hB
      obtain ⟨_, hBsub, hBcard, hBsum⟩ := hB
      have hBnum := (sum_odd_div_eq_iff (k := 2 * h - k) hj hBsub).mp hBsum
      have hinj := (injOn_reflect j).mono hBsub
      let A := B.image (fun n ↦ j + 1 - n)
      have hAsub : A ⊆ Finset.Icc 1 j := fun x hx ↦ by
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
        exact reflect_mem_Icc (hBsub hn)
      have hAcard : A.card = h := by
        rw [Finset.card_image_of_injOn hinj, hBcard]
      have hAsum : (∑ n ∈ A, (2 * n - 1)) + ∑ n ∈ B, (2 * n - 1) = 2 * B.card * j :=
        sum_reflect_two_mul_sub_one_add hBsub
      have hmul : 2 * h * j = (2 * h - k) * j + k * j := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hk]
      rw [hBcard, hBnum, hmul] at hAsum
      have hAnum : ∑ n ∈ A, (2 * n - 1) = k * j := by omega
      exact ⟨A, mem_oddFracCardSet.mpr ⟨hj.ne', hAsub, hAcard,
        (sum_odd_div_eq_iff (k := k) hj hAsub).mpr hAnum⟩, image_reflect_involutive hBsub⟩

private lemma oddFracPartitionsCard_comp {j h k : ℕ} (hh : h ≤ j) (hk : k ≤ j) :
    oddFracPartitionsCard j (j - h) (j - k) = oddFracPartitionsCard j h k := by
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj
  · simp
  · rw [oddFracPartitionsCard_def, oddFracPartitionsCard_def]
    refine (Finset.card_bij (fun A _ ↦ Finset.Icc 1 j \ A) ?_ ?_ ?_).symm
    · intro A hA
      rw [mem_oddFracCardSet] at hA ⊢
      obtain ⟨_, hAsub, hAcard, hAsum⟩ := hA
      have hAnum := (sum_odd_div_eq_iff (k := k) hj hAsub).mp hAsum
      have hIcc : (Finset.Icc 1 j).card = j := by rw [Nat.card_Icc]; omega
      have hBcard : (Finset.Icc 1 j \ A).card = j - h := by
        rw [Finset.card_sdiff_of_subset hAsub, hIcc, hAcard]
      have htot := sum_Icc_two_mul_sub_one j
      have hmul : j ^ 2 = (j - k) * j + k * j := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hk, sq]
      rw [← Finset.sdiff_union_of_subset hAsub, Finset.sum_union Finset.sdiff_disjoint,
        hAnum, hmul] at htot
      have hBnum : ∑ n ∈ Finset.Icc 1 j \ A, (2 * n - 1) = (j - k) * j := by omega
      exact ⟨hj.ne', Finset.sdiff_subset, hBcard,
        (sum_odd_div_eq_iff (k := j - k) hj Finset.sdiff_subset).mpr hBnum⟩
    · intro A₁ hA₁ A₂ hA₂ hEq
      have h1 := (mem_oddFracCardSet.mp hA₁).2.1
      have h2 := (mem_oddFracCardSet.mp hA₂).2.1
      rw [← Finset.sdiff_sdiff_eq_self h1, hEq, Finset.sdiff_sdiff_eq_self h2]
    · intro B hB
      rw [mem_oddFracCardSet] at hB
      obtain ⟨_, hBsub, hBcard, hBsum⟩ := hB
      have hBnum := (sum_odd_div_eq_iff (k := j - k) hj hBsub).mp hBsum
      let A := Finset.Icc 1 j \ B
      have hIcc : (Finset.Icc 1 j).card = j := by rw [Nat.card_Icc]; omega
      have hAcard : A.card = h := by
        rw [Finset.card_sdiff_of_subset hBsub, hIcc, hBcard]
        omega
      have htot := sum_Icc_two_mul_sub_one j
      have hmul : j ^ 2 = (j - k) * j + k * j := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hk, sq]
      rw [← Finset.sdiff_union_of_subset hBsub, Finset.sum_union Finset.sdiff_disjoint,
        hBnum, hmul] at htot
      have hAnum : ∑ n ∈ A, (2 * n - 1) = k * j := by
        change ∑ n ∈ Finset.Icc 1 j \ B, (2 * n - 1) = k * j
        omega
      exact ⟨A, mem_oddFracCardSet.mpr ⟨hj.ne', Finset.sdiff_subset, hAcard,
        (sum_odd_div_eq_iff (k := k) hj Finset.sdiff_subset).mpr hAnum⟩,
        Finset.sdiff_sdiff_eq_self hBsub⟩

/-! ### Exact closed-form expressions for `h = 2` -/

private lemma pair_eq_pair_imp_fst_eq {a b c d : ℕ} (hab : a < b) (hcd : c < d)
    (hEq : ({a, b} : Finset ℕ) = {c, d}) : a = c := by
  have ha : a ∈ ({c, d} : Finset ℕ) := by rw [← hEq]; simp
  have hc : c ∈ ({a, b} : Finset ℕ) := by rw [hEq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hc
  rcases ha with rfl | rfl <;> rcases hc with hca | hcb <;> omega

/-- For $j > 0$, a subset $A$ belongs to `oddFracCardSet j 2 1` if and only if $j$ is even and
$A = \{n, j / 2 + 1 - n\}$ for some $n \in \{1, \dots, j / 4\}$. -/
theorem mem_oddFracCardSet_two_one_iff {j : ℕ} (hj : 0 < j) {A : Finset ℕ} :
    A ∈ oddFracCardSet j 2 1 ↔
      Even j ∧ ∃ n ∈ Finset.Icc 1 (j / 4), A = {n, j / 2 + 1 - n} := by
  rw [mem_oddFracCardSet]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, hAsub, hAcard, hAsum⟩
    have hAnum := (sum_odd_div_eq_iff (k := 1) hj hAsub).mp hAsum
    rw [one_mul] at hAnum
    obtain ⟨a, b, hne, rfl⟩ := Finset.card_eq_two.mp hAcard
    have hAsub' : ∀ x ∈ ({a, b} : Finset ℕ), 1 ≤ x ∧ x ≤ j := fun x hx ↦
      Finset.mem_Icc.mp (hAsub hx)
    have ha1 := (hAsub' a (by simp)).1
    have hb1 := (hAsub' b (by simp)).1
    rw [Finset.sum_pair hne] at hAnum
    have hev : Even j := ⟨a + b - 1, by omega⟩
    rcases lt_or_gt_of_ne hne with hab | hba
    · refine ⟨hev, a, Finset.mem_Icc.mpr ⟨ha1, by omega⟩, ?_⟩
      have hb_eq : b = j / 2 + 1 - a := by omega
      rw [hb_eq]
    · refine ⟨hev, b, Finset.mem_Icc.mpr ⟨hb1, by omega⟩, ?_⟩
      have ha_eq : a = j / 2 + 1 - b := by omega
      rw [Finset.pair_comm, ha_eq]
  · rintro ⟨⟨m, hm⟩, n, hn, rfl⟩
    rw [Finset.mem_Icc] at hn
    have hj_eq : j = 2 * m := by omega
    have hne : n ≠ j / 2 + 1 - n := by omega
    have hsub : ({n, j / 2 + 1 - n} : Finset ℕ) ⊆ Finset.Icc 1 j := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine ⟨hj.ne', hsub, Finset.card_pair hne, ?_⟩
    rw [sum_odd_div_eq_iff (k := 1) hj hsub, Finset.sum_pair hne, one_mul]
    omega

/-- Combinatorial formula for two-part odd-numerator partitions of $1$:
$f_{O_j, 2}(1) = \lfloor j / 4 \rfloor$ when $j$ is even, and $0$ when $j$ is odd. -/
theorem oddFracPartitionsCard_two_one_nat (j : ℕ) :
    oddFracPartitionsCard j 2 1 = if Even j then j / 4 else 0 := by
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj
  · simp
  · split_ifs with hev
    · rw [oddFracPartitionsCard_def]
      refine Eq.trans ?_
        (by rw [Nat.card_Icc]; omega : (Finset.Icc 1 (j / 4)).card = j / 4)
      refine (Finset.card_bij (fun n _ ↦ {n, j / 2 + 1 - n}) ?_ ?_ ?_).symm
      · intro n hn
        exact (mem_oddFracCardSet_two_one_iff hj).mpr ⟨hev, n, hn, rfl⟩
      · intro n₁ hn₁ n₂ hn₂ hEq
        rw [Finset.mem_Icc] at hn₁ hn₂
        exact pair_eq_pair_imp_fst_eq (by omega) (by omega) hEq
      · intro A hA
        obtain ⟨_, n, hn, rfl⟩ := (mem_oddFracCardSet_two_one_iff hj).mp hA
        exact ⟨n, hn, rfl⟩
    · rw [oddFracPartitionsCard_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro A hA
      exact hev ((mem_oddFracCardSet_two_one_iff hj).mp hA).1

private lemma neg_one_pow_four : (-1 : ℂ) ^ 4 = 1 := by norm_num

private lemma neg_I_pow_four : (-Complex.I) ^ 4 = 1 := by
  calc
    (-Complex.I) ^ 4 = Complex.I ^ 2 * Complex.I ^ 2 := by ring
    _ = (-1) * (-1) := by rw [Complex.I_sq]
    _ = 1 := by norm_num

private lemma I_pow_four : Complex.I ^ 4 = 1 := by
  calc
    Complex.I ^ 4 = Complex.I ^ 2 * Complex.I ^ 2 := by ring
    _ = (-1) * (-1) := by rw [Complex.I_sq]
    _ = 1 := by norm_num

private lemma pow_four_mul_add {z : ℂ} (hz : z ^ 4 = 1) (q r : ℕ) :
    z ^ (4 * q + r) = z ^ r := by
  rw [pow_add, pow_mul, hz, one_pow, one_mul]

/-- Closed-form complex expression for two-part odd-numerator partitions of $1$:
$f_{O_j, 2}(1) = \frac{1}{8}\bigl((-1)^{1+j} - 1 + (-i)^j + i^j + (-1)^j j + j\bigr)$. -/
theorem oddFracPartitionsCard_two_one_complex (j : ℕ) :
    (oddFracPartitionsCard j 2 1 : ℂ) =
      ((-1 : ℂ) ^ (1 + j) - 1 + (-Complex.I) ^ j + Complex.I ^ j +
        (-1 : ℂ) ^ j * (j : ℂ) + (j : ℂ)) / 8 := by
  rw [oddFracPartitionsCard_two_one_nat]
  let q := j / 4
  let r := j % 4
  have hj_eq : j = 4 * q + r := (Nat.div_add_mod j 4).symm
  have h1 : (-1 : ℂ) ^ (1 + j) = (-1 : ℂ) * (-1 : ℂ) ^ r := by
    rw [hj_eq, pow_add, pow_one, pow_four_mul_add neg_one_pow_four]
  have h2 : (-Complex.I) ^ j = (-Complex.I) ^ r := by
    rw [hj_eq, pow_four_mul_add neg_I_pow_four]
  have h3 : Complex.I ^ j = Complex.I ^ r := by
    rw [hj_eq, pow_four_mul_add I_pow_four]
  have h4 : (-1 : ℂ) ^ j = (-1 : ℂ) ^ r := by
    rw [hj_eq, pow_four_mul_add neg_one_pow_four]
  rw [h1, h2, h3, h4]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with hr | hr | hr | hr <;>
    rw [hr] at hj_eq ⊢
  · have hev : Even (4 * q + 0) := ⟨2 * q, by omega⟩
    have hdiv : (4 * q + 0) / 4 = q := by omega
    rw [hj_eq, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hev)), hdiv]
    push_cast
    ring
  · have hodd : ¬ Even (4 * q + 1) := by rintro ⟨t, ht⟩; omega
    rw [hj_eq, ite_eq_right_iff.mpr (fun h ↦ False.elim (hodd h))]
    push_cast
    ring
  · have hev : Even (4 * q + 2) := ⟨2 * q + 1, by omega⟩
    have hdiv : (4 * q + 2) / 4 = q := by omega
    rw [hj_eq, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hev)), hdiv]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · have hodd : ¬ Even (4 * q + 3) := by rintro ⟨t, ht⟩; omega
    rw [hj_eq, ite_eq_right_iff.mpr (fun h ↦ False.elim (hodd h))]
    push_cast
    ring

/-- Uniqueness of equidistant pairs summing to $2$: for $j > 0$ and $n_1, n_2 \in \{1, \dots, j\}$,
$\frac{2n_1 - 1}{j} + \frac{2n_2 - 1}{j} = 2$ if and only if $n_1 + n_2 = j + 1$. -/
theorem two_terms_sum_eq_two_iff {j n₁ n₂ : ℕ} (hj : 0 < j) (hn₁ : n₁ ∈ Finset.Icc 1 j)
    (hn₂ : n₂ ∈ Finset.Icc 1 j) :
    ((2 * (n₁ : ℚ) - 1) / (j : ℚ)) + ((2 * (n₂ : ℚ) - 1) / (j : ℚ)) = 2 ↔
      n₁ + n₂ = j + 1 := by
  have h1 := (Finset.mem_Icc.mp hn₁).1
  have h2 := (Finset.mem_Icc.mp hn₂).1
  have hjq : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  have hcast₁ : ((2 * n₁ - 1 : ℕ) : ℚ) = 2 * (n₁ : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hcast₂ : ((2 * n₂ - 1 : ℕ) : ℚ) = 2 * (n₂ : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [← hcast₁, ← hcast₂, ← add_div, ← Nat.cast_add, div_eq_iff hjq,
    show (2 : ℚ) * (j : ℚ) = ((2 * j : ℕ) : ℚ) by push_cast; rfl, Nat.cast_inj]
  omega

/-- For ordered odd numerators $a < b$ in $\{1, 3, \dots, 2j - 1\}$, $a + b = 2j$ if and only if
$b = 2j - a$. -/
theorem odd_pair_sum_eq_two_mul_iff {j a b : ℕ} (ha : a ∈ firstOdds j)
    (hb : b ∈ firstOdds j) (hab : a < b) :
    a + b = 2 * j ↔ b = 2 * j - a := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have ha_lt : a < 2 * j := hab.trans (mem_firstOdds.mp hb).2
    omega
  · have ha_lt : a < 2 * j := (mem_firstOdds.mp ha).2
    omega

/-- For odd numerators $a, b \in \{1, 3, \dots, 2j - 1\}$, $a + b = 2j$ if and only if
$a$ and $b$ are equidistant from $1$ and $2j - 1$, i.e., $a - 1 = (2j - 1) - b$. -/
theorem odd_pair_equidistant_iff {j a b : ℕ} (ha : a ∈ firstOdds j) (hb : b ∈ firstOdds j) :
    a + b = 2 * j ↔ a - 1 = (2 * j - 1) - b := by
  obtain ⟨⟨ka, rfl⟩, ha_lt⟩ := mem_firstOdds.mp ha
  obtain ⟨⟨kb, rfl⟩, hb_lt⟩ := mem_firstOdds.mp hb
  omega

/-- For $j > 0$, a subset $A$ belongs to `oddFracCardSet j 2 2` if and only if
$A = \{n, j + 1 - n\}$ for some $n \in \{1, \dots, j / 2\}$. -/
theorem mem_oddFracCardSet_two_two_iff {j : ℕ} (hj : 0 < j) {A : Finset ℕ} :
    A ∈ oddFracCardSet j 2 2 ↔ ∃ n ∈ Finset.Icc 1 (j / 2), A = {n, j + 1 - n} := by
  rw [mem_oddFracCardSet]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, hAsub, hAcard, hAsum⟩
    have hAnum := (sum_odd_div_eq_iff (k := 2) hj hAsub).mp hAsum
    obtain ⟨a, b, hne, rfl⟩ := Finset.card_eq_two.mp hAcard
    have hAsub' : ∀ x ∈ ({a, b} : Finset ℕ), 1 ≤ x ∧ x ≤ j := fun x hx ↦
      Finset.mem_Icc.mp (hAsub hx)
    have ha1 := (hAsub' a (by simp)).1
    have hb1 := (hAsub' b (by simp)).1
    rw [Finset.sum_pair hne] at hAnum
    rcases lt_or_gt_of_ne hne with hab | hba
    · refine ⟨a, Finset.mem_Icc.mpr ⟨ha1, by omega⟩, ?_⟩
      have hb_eq : b = j + 1 - a := by omega
      rw [hb_eq]
    · refine ⟨b, Finset.mem_Icc.mpr ⟨hb1, by omega⟩, ?_⟩
      have ha_eq : a = j + 1 - b := by omega
      rw [Finset.pair_comm, ha_eq]
  · rintro ⟨n, hn, rfl⟩
    rw [Finset.mem_Icc] at hn
    have hne : n ≠ j + 1 - n := by omega
    have hsub : ({n, j + 1 - n} : Finset ℕ) ⊆ Finset.Icc 1 j := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine ⟨hj.ne', hsub, Finset.card_pair hne, ?_⟩
    rw [sum_odd_div_eq_iff (k := 2) hj hsub, Finset.sum_pair hne]
    omega

/-- Combinatorial formula for two-part odd-numerator partitions of $2$:
$f_{O_j, 2}(2) = \lfloor j / 2 \rfloor$. -/
theorem oddFracPartitionsCard_two_two_nat (j : ℕ) :
    oddFracPartitionsCard j 2 2 = j / 2 := by
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj
  · simp
  · rw [oddFracPartitionsCard_def]
    refine Eq.trans ?_ (by rw [Nat.card_Icc]; omega : (Finset.Icc 1 (j / 2)).card = j / 2)
    refine (Finset.card_bij (fun n _ ↦ {n, j + 1 - n}) ?_ ?_ ?_).symm
    · intro n hn
      exact (mem_oddFracCardSet_two_two_iff hj).mpr ⟨n, hn, rfl⟩
    · intro n₁ hn₁ n₂ hn₂ hEq
      rw [Finset.mem_Icc] at hn₁ hn₂
      exact pair_eq_pair_imp_fst_eq (by omega) (by omega) hEq
    · intro A hA
      obtain ⟨n, hn, rfl⟩ := (mem_oddFracCardSet_two_two_iff hj).mp hA
      exact ⟨n, hn, rfl⟩

/-- Recurrence relation $f_{O_{j+2}, 2}(2) = 1 + f_{O_j, 2}(2)$. -/
theorem oddFracPartitionsCard_two_two_add_two (j : ℕ) :
    oddFracPartitionsCard (j + 2) 2 2 = 1 + oddFracPartitionsCard j 2 2 := by
  simp only [oddFracPartitionsCard_two_two_nat]
  omega

/-- Base value $f_{O_3, 2}(2) = 1$. -/
theorem oddFracPartitionsCard_three_two_two : oddFracPartitionsCard 3 2 2 = 1 := by
  rw [oddFracPartitionsCard_two_two_nat]

/-- Base value $f_{O_4, 2}(2) = 2$. -/
theorem oddFracPartitionsCard_four_two_two : oddFracPartitionsCard 4 2 2 = 2 := by
  rw [oddFracPartitionsCard_two_two_nat]

/-- Closed-form rational expression for two-part odd-numerator partitions of $2$:
$f_{O_j, 2}(2) = \frac{1}{4}\bigl((-1)^j + 2j - 1\bigr)$. -/
theorem oddFracPartitionsCard_two_two_rat (j : ℕ) :
    (oddFracPartitionsCard j 2 2 : ℚ) = ((-1 : ℚ) ^ j + 2 * (j : ℚ) - 1) / 4 := by
  rw [oddFracPartitionsCard_two_two_nat]
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hdiv : (m + m) / 2 = m := by omega
    have hpow : (-1 : ℚ) ^ (m + m) = 1 := by rw [← two_mul, pow_mul]; norm_num
    rw [hdiv, hpow]
    push_cast
    ring
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    have hpow : (-1 : ℚ) ^ (2 * m + 1) = -1 := by
      rw [pow_add, pow_mul, pow_one]
      norm_num
    rw [hdiv, hpow]
    push_cast
    ring

/-- Closed-form complex expression for two-part odd-numerator partitions of $2$:
$f_{O_j, 2}(2) = \frac{1}{4}\bigl((-1)^j + 2j - 1\bigr)$. -/
theorem oddFracPartitionsCard_two_two_complex (j : ℕ) :
    (oddFracPartitionsCard j 2 2 : ℂ) = ((-1 : ℂ) ^ j + 2 * (j : ℂ) - 1) / 4 := by
  rw [oddFracPartitionsCard_two_two_nat]
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hdiv : (m + m) / 2 = m := by omega
    have hpow : (-1 : ℂ) ^ (m + m) = 1 := by rw [← two_mul, pow_mul]; norm_num
    rw [hdiv, hpow]
    push_cast
    ring
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    have hpow : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
      rw [pow_add, pow_mul, pow_one]
      norm_num
    rw [hdiv, hpow]
    push_cast
    ring

/-- Symmetry identity $f_{O_j, 2}(3) = f_{O_j, 2}(1)$. -/
theorem oddFracPartitionsCard_two_three_eq_two_one (j : ℕ) :
    oddFracPartitionsCard j 2 3 = oddFracPartitionsCard j 2 1 := by
  simpa using oddFracPartitionsCard_reflect j 2 1 (by omega)

/-- Combinatorial formula for two-part odd-numerator partitions of $3$:
$f_{O_j, 2}(3) = \lfloor j / 4 \rfloor$ when $j$ is even, and $0$ when $j$ is odd. -/
theorem oddFracPartitionsCard_two_three_nat (j : ℕ) :
    oddFracPartitionsCard j 2 3 = if Even j then j / 4 else 0 := by
  rw [oddFracPartitionsCard_two_three_eq_two_one, oddFracPartitionsCard_two_one_nat]

/-- Closed-form complex expression for two-part odd-numerator partitions of $3$:
$f_{O_j, 2}(3) = \frac{1}{8}\bigl((-1)^{1+j} - 1 + (-i)^j + i^j + (-1)^j j + j\bigr)$. -/
theorem oddFracPartitionsCard_two_three_complex (j : ℕ) :
    (oddFracPartitionsCard j 2 3 : ℂ) =
      ((-1 : ℂ) ^ (1 + j) - 1 + (-Complex.I) ^ j + Complex.I ^ j +
        (-1 : ℂ) ^ j * (j : ℂ) + (j : ℂ)) / 8 := by
  rw [oddFracPartitionsCard_two_three_eq_two_one, oddFracPartitionsCard_two_one_complex]

/-- General vanishing bound: for any $h \ge 1$ and $k \ge 2h$, no $h$-element subset of
$\left\{\frac{1}{j}, \frac{3}{j}, \dots, \frac{2j - 1}{j}\right\}$ can sum to $k$. -/
theorem oddFracPartitionsCard_eq_zero_of_two_mul_le {j h k : ℕ} (hh : 1 ≤ h) (hk : 2 * h ≤ k) :
    oddFracPartitionsCard j h k = 0 := by
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj
  · simp
  · rw [oddFracPartitionsCard_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro A hA
    rw [mem_oddFracCardSet] at hA
    obtain ⟨_, hAsub, hAcard, hAsum⟩ := hA
    have hAnum := (sum_odd_div_eq_iff (k := k) hj hAsub).mp hAsum
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hlt := Finset.sum_lt_sum_of_nonempty hAne (f := fun n ↦ 2 * n - 1) (g := fun _ ↦ 2 * j)
      fun n hn ↦ by
        have hn' := (Finset.mem_Icc.mp (hAsub hn)).2
        omega
    rw [Finset.sum_const, smul_eq_mul, hAcard, hAnum] at hlt
    have hmul : h * (2 * j) = 2 * h * j := by ring
    have hle : 2 * h * j ≤ k * j := Nat.mul_le_mul_right j hk
    omega

/-- For $k > 3$, there are no two-part odd-numerator fractional partitions of $k$. -/
theorem oddFracPartitionsCard_two_eq_zero_of_three_lt {j k : ℕ} (hk : 3 < k) :
    oddFracPartitionsCard j 2 k = 0 :=
  oddFracPartitionsCard_eq_zero_of_two_mul_le (by omega) (by omega)

/-- Combined piecewise closed-form characterization of $f_{O_j, 2}(k)$ for all $j \in \mathbb{N}$
and $k > 0$. -/
theorem oddFracPartitionsCard_two_closed_form (j k : ℕ) (hk : 0 < k) :
    (oddFracPartitionsCard j 2 k : ℂ) =
      if k = 1 ∨ k = 3 then
        ((-1 : ℂ) ^ (1 + j) - 1 + (-Complex.I) ^ j + Complex.I ^ j +
          (-1 : ℂ) ^ j * (j : ℂ) + (j : ℂ)) / 8
      else if k = 2 then
        ((-1 : ℂ) ^ j + 2 * (j : ℂ) - 1) / 4
      else 0 := by
  rcases Nat.lt_trichotomy k 2 with hk1 | rfl | hk2
  · obtain rfl : k = 1 := by omega
    simp [oddFracPartitionsCard_two_one_complex]
  · simp [oddFracPartitionsCard_two_two_complex]
  · rcases eq_or_lt_of_le (show 3 ≤ k by omega) with rfl | hk3
    · simp [oddFracPartitionsCard_two_three_complex]
    · have hne13 : ¬ (k = 1 ∨ k = 3) := by omega
      have hne2 : k ≠ 2 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne13 h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hne2 h)),
        oddFracPartitionsCard_two_eq_zero_of_three_lt hk3, Nat.cast_zero]

/-- Explicit polynomial representation of $r_2(x)$ for $j > 2$:
$r_2(x) = f_{O_j, 2}(1) x + \lfloor j / 2 \rfloor x^2 + f_{O_j, 2}(3) x^3$. -/
theorem rOddCardPoly_two_eq {j : ℕ} (hj : 2 < j) :
    rOddCardPoly j 2 =
      Polynomial.monomial 1 (if Even j then j / 4 else 0) +
        Polynomial.monomial 2 (j / 2) +
        Polynomial.monomial 3 (if Even j then j / 4 else 0) := by
  ext k
  rw [coeff_rOddCardPoly_eq_oddFracPartitionsCard (by omega) hj k,
    Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial,
    Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
  · simp [oddFracPartitionsCard_eq_zero_of_zero (j := j) (h := 2) (by omega)]
  · rcases eq_or_ne k 1 with rfl | hk1
    · simp [oddFracPartitionsCard_two_one_nat]
    · rcases eq_or_ne k 2 with rfl | hk2
      · simp [oddFracPartitionsCard_two_two_nat]
      · rcases eq_or_ne k 3 with rfl | hk3
        · simp [oddFracPartitionsCard_two_three_nat]
        · have hkgt : 3 < k := by omega
          simp [hk1.symm, hk2.symm, hk3.symm, oddFracPartitionsCard_two_eq_zero_of_three_lt hkgt]

/-- Complex closed-form evaluation of every positive-degree coefficient of $r_2(x)$ for $j > 2$. -/
theorem coeff_rOddCardPoly_two_complex {j k : ℕ} (hj : 2 < j) (hk : 0 < k) :
    ((rOddCardPoly j 2).coeff k : ℂ) =
      if k = 1 ∨ k = 3 then
        ((-1 : ℂ) ^ (1 + j) - 1 + (-Complex.I) ^ j + Complex.I ^ j +
          (-1 : ℂ) ^ j * (j : ℂ) + (j : ℂ)) / 8
      else if k = 2 then
        ((-1 : ℂ) ^ j + 2 * (j : ℂ) - 1) / 4
      else 0 := by
  rw [coeff_rOddCardPoly_eq_oddFracPartitionsCard (by omega) hj k]
  exact oddFracPartitionsCard_two_closed_form j k hk

/-- For $j \le 2$, the restricted generating polynomial $r_2(x)$ vanishes identically. -/
theorem rOddCardPoly_two_of_le_two {j : ℕ} (hj : j ≤ 2) : rOddCardPoly j 2 = 0 := by
  ext k
  rw [coeff_rOddCardPoly, Polynomial.coeff_zero]
  split_ifs with hk
  · obtain rfl : j = 2 := by omega
    obtain rfl : k = 1 := by omega
    rw [oddFracPartitionsCard_two_one_nat]
    decide
  · rfl

/-! ### Multi-term partition table verifications (`h = 3, 4, 5, 6, 7, 8`) -/

private lemma qOddCard_zero_left (h m : ℕ) :
    qOddCard 0 h m = if h = 0 ∧ m = 0 then 1 else 0 := by
  split_ifs with hhm
  · rw [hhm.1, hhm.2, qOddCard_zero_zero]
  · rcases eq_or_lt_of_le (Nat.zero_le h) with rfl | hh0
    · rw [qOddCard_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro A hA
      rw [mem_qOddCardSet] at hA
      obtain rfl : A = ∅ := Finset.card_eq_zero.mp hA.2.1
      simp only [Finset.sum_empty] at hA
      exact hhm ⟨rfl, hA.2.2.symm⟩
    · exact qOddCard_eq_zero_of_gt hh0

private lemma qOddCard_zero_parts (j m : ℕ) :
    qOddCard j 0 m = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · rw [hm, qOddCard_zero_zero]
  · rw [qOddCard_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro A hA
    rw [mem_qOddCardSet] at hA
    obtain rfl : A = ∅ := Finset.card_eq_zero.mp hA.2.1
    simp only [Finset.sum_empty] at hA
    exact hm hA.2.2.symm

private lemma qOddCard_succ (j h m : ℕ) :
    qOddCard (j + 1) (h + 1) m =
      qOddCard j (h + 1) m +
        if 2 * j + 1 ≤ m then qOddCard j h (m - (2 * j + 1)) else 0 := by
  have hdisj :
      Disjoint ((qOddCardSet (j + 1) (h + 1) m).filter (fun A ↦ j + 1 ∉ A))
        ((qOddCardSet (j + 1) (h + 1) m).filter (fun A ↦ j + 1 ∈ A)) :=
    Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₁ h₂
  have hunion :
      qOddCardSet (j + 1) (h + 1) m =
        (qOddCardSet (j + 1) (h + 1) m).filter (fun A ↦ j + 1 ∉ A) ∪
          (qOddCardSet (j + 1) (h + 1) m).filter (fun A ↦ j + 1 ∈ A) := by
    ext A; by_cases hmem : j + 1 ∈ A <;> simp [hmem]
  rw [qOddCard_def, hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  · rw [qOddCard_def]; congr 1; ext A
    simp only [Finset.mem_filter, mem_qOddCardSet]
    refine ⟨fun ⟨⟨hA, hc, hsum⟩, hnot⟩ ↦ ⟨fun x hx ↦ ?_, hc, hsum⟩,
      fun ⟨hA, hc, hsum⟩ ↦ ⟨⟨hA.trans (Finset.Icc_subset_Icc_right (Nat.le_succ j)), hc, hsum⟩,
        ?_⟩⟩
    · have hxne : x ≠ j + 1 := fun hEq ↦ hnot (hEq ▸ hx)
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA hx)).1,
        by have := (Finset.mem_Icc.mp (hA hx)).2; omega⟩
    · intro hjA
      have := (Finset.mem_Icc.mp (hA hjA)).2
      omega
  · split_ifs with hle
    · rw [qOddCard_def]
      refine Finset.card_bij (fun A _ ↦ A.erase (j + 1)) ?_ ?_ ?_
      · intro A hA
        simp only [Finset.mem_filter, mem_qOddCardSet] at hA ⊢
        refine ⟨fun x hx ↦ ?_, ?_, ?_⟩
        · obtain ⟨hxne, hxA⟩ := Finset.mem_erase.mp hx
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA.1.1 hxA)).1,
            by have := (Finset.mem_Icc.mp (hA.1.1 hxA)).2; omega⟩
        · have hc := Finset.card_erase_add_one hA.2
          omega
        · have hsum := hA.1.2.2
          rw [← Finset.insert_erase hA.2, Finset.sum_insert (Finset.notMem_erase _ _)] at hsum
          omega
      · intro A₁ hA₁ A₂ hA₂ hEq
        simp only [Finset.mem_filter] at hA₁ hA₂
        rw [← Finset.insert_erase hA₁.2, ← Finset.insert_erase hA₂.2, hEq]
      · intro B hB
        rw [mem_qOddCardSet] at hB
        have hjB : j + 1 ∉ B := fun hmem ↦ by
          have := (Finset.mem_Icc.mp (hB.1 hmem)).2
          omega
        refine ⟨insert (j + 1) B, ?_, Finset.erase_insert hjB⟩
        simp only [Finset.mem_filter, mem_qOddCardSet, Finset.mem_insert_self, and_true]
        refine ⟨fun x hx ↦ ?_, by rw [Finset.card_insert_of_notMem hjB, hB.2.1],
          by rw [Finset.sum_insert hjB, hB.2.2]; omega⟩
        rcases Finset.mem_insert.mp hx with rfl | hxB
        · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        · exact Finset.Icc_subset_Icc_right (Nat.le_succ j) (hB.1 hxB)
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro A hA
      simp only [Finset.mem_filter, mem_qOddCardSet] at hA
      have hsingle := Finset.single_le_sum (f := fun n ↦ 2 * n - 1) (fun _ _ ↦ Nat.zero_le _) hA.2
      rw [hA.1.2.2] at hsingle
      omega

private def qOddCardDP : ℕ → ℕ → ℕ → ℕ
  | 0, 0, 0 => 1
  | 0, _, _ => 0
  | _ + 1, 0, m => if m = 0 then 1 else 0
  | j + 1, h + 1, m =>
      if j + 1 < h + 1 then 0
      else qOddCardDP j (h + 1) m +
        if 2 * j + 1 ≤ m then qOddCardDP j h (m - (2 * j + 1)) else 0

private lemma qOddCardDP_eq_qOddCard (j h m : ℕ) : qOddCardDP j h m = qOddCard j h m := by
  induction j generalizing h m with
  | zero =>
    cases h with
    | zero =>
      cases m with
      | zero => simp [qOddCardDP]
      | succ m => simp [qOddCardDP, qOddCard_zero_left]
    | succ h => simp [qOddCardDP, qOddCard_zero_left]
  | succ j ih =>
    cases h with
    | zero => simp [qOddCardDP, qOddCard_zero_parts]
    | succ h =>
      rw [qOddCardDP]
      split_ifs with hlt hle
      · exact (qOddCard_eq_zero_of_gt hlt).symm
      · rw [qOddCard_succ, ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hle)), ih, ih]
      · rw [qOddCard_succ, ite_eq_right_iff.mpr (fun hl ↦ False.elim (hle hl)), ih]

/-- Verified row $j = 9$ of the $h = 3$ partition table:
$f_{O_9, 3}(1) = 1$, $f_{O_9, 3}(3) = 8$, and $f_{O_9, 3}(5) = 1$. -/
theorem oddFracPartitionsCard_nine_three_table :
    oddFracPartitionsCard 9 3 1 = 1 ∧
      oddFracPartitionsCard 9 3 3 = 8 ∧
      oddFracPartitionsCard 9 3 5 = 1 := by
  simp only [oddFracPartitionsCard_eq_qOddCard (by omega : 0 < 9), ← qOddCardDP_eq_qOddCard]
  decide

/-- Verified row $j = 8$ of the $h = 4$ partition table:
$(f_{O_8, 4}(1), \dots, f_{O_8, 4}(7)) = (0, 1, 5, 8, 5, 1, 0)$. -/
theorem oddFracPartitionsCard_eight_four_table :
    (fun k : Fin 7 ↦ oddFracPartitionsCard 8 4 (k.val + 1)) = ![0, 1, 5, 8, 5, 1, 0] := by
  ext k
  rw [oddFracPartitionsCard_eq_qOddCard (by omega : 0 < 8), ← qOddCardDP_eq_qOddCard]
  fin_cases k <;> decide

/-- Verified row $j = 9$ of the $h = 5$ partition table:
$f_{O_9, 5}(3) = 1$, $f_{O_9, 5}(5) = 12$, and $f_{O_9, 5}(7) = 1$. -/
theorem oddFracPartitionsCard_nine_five_table :
    oddFracPartitionsCard 9 5 3 = 1 ∧
      oddFracPartitionsCard 9 5 5 = 12 ∧
      oddFracPartitionsCard 9 5 7 = 1 := by
  simp only [oddFracPartitionsCard_eq_qOddCard (by omega : 0 < 9), ← qOddCardDP_eq_qOddCard]
  decide

/-- Verified row $j = 8$ of the $h = 6$ partition table:
$f_{O_8, 6}(5) = 2$, $f_{O_8, 6}(6) = 4$, and $f_{O_8, 6}(7) = 2$. -/
theorem oddFracPartitionsCard_eight_six_table :
    oddFracPartitionsCard 8 6 5 = 2 ∧
      oddFracPartitionsCard 8 6 6 = 4 ∧
      oddFracPartitionsCard 8 6 7 = 2 := by
  have h5 : oddFracPartitionsCard 8 6 5 = oddFracPartitionsCard 8 2 3 :=
    oddFracPartitionsCard_comp (j := 8) (h := 2) (k := 3) (by omega) (by omega)
  have h6 : oddFracPartitionsCard 8 6 6 = oddFracPartitionsCard 8 2 2 :=
    oddFracPartitionsCard_comp (j := 8) (h := 2) (k := 2) (by omega) (by omega)
  have h7 : oddFracPartitionsCard 8 6 7 = oddFracPartitionsCard 8 2 1 :=
    oddFracPartitionsCard_comp (j := 8) (h := 2) (k := 1) (by omega) (by omega)
  rw [h5, h6, h7, oddFracPartitionsCard_two_three_nat, oddFracPartitionsCard_two_two_nat,
    oddFracPartitionsCard_two_one_nat]
  decide

/-- Verified row $j = 9$ of the $h = 7$ partition table: $f_{O_9, 7}(7) = 4$. -/
theorem oddFracPartitionsCard_nine_seven_table : oddFracPartitionsCard 9 7 7 = 4 := by
  have h7 : oddFracPartitionsCard 9 7 7 = oddFracPartitionsCard 9 2 2 :=
    oddFracPartitionsCard_comp (j := 9) (h := 2) (k := 2) (by omega) (by omega)
  rw [h7, oddFracPartitionsCard_two_two_nat]

/-- Verified row $j = 10$ of the $h = 8$ partition table:
$f_{O_{10}, 8}(7) = 2$, $f_{O_{10}, 8}(8) = 5$, and $f_{O_{10}, 8}(9) = 2$. -/
theorem oddFracPartitionsCard_ten_eight_table :
    oddFracPartitionsCard 10 8 7 = 2 ∧
      oddFracPartitionsCard 10 8 8 = 5 ∧
      oddFracPartitionsCard 10 8 9 = 2 := by
  have h7 : oddFracPartitionsCard 10 8 7 = oddFracPartitionsCard 10 2 3 :=
    oddFracPartitionsCard_comp (j := 10) (h := 2) (k := 3) (by omega) (by omega)
  have h8 : oddFracPartitionsCard 10 8 8 = oddFracPartitionsCard 10 2 2 :=
    oddFracPartitionsCard_comp (j := 10) (h := 2) (k := 2) (by omega) (by omega)
  have h9 : oddFracPartitionsCard 10 8 9 = oddFracPartitionsCard 10 2 1 :=
    oddFracPartitionsCard_comp (j := 10) (h := 2) (k := 1) (by omega) (by omega)
  rw [h7, h8, h9, oddFracPartitionsCard_two_three_nat, oddFracPartitionsCard_two_two_nat,
    oddFracPartitionsCard_two_one_nat]
  decide

/-! ### Connection to variable-arity nonlinear Diophantine equations -/

/-- Set of ordered distinct integer solutions $n : \mathrm{Fin}\, h \to \{1, \dots, j\}$ to the
nonlinear Diophantine equation $2(n_1 + \dots + n_h) - (kj + h) = 0$. -/
def oddDiophantineSols (j h k : ℕ) : Finset (Fin h → ℕ) :=
  (Fintype.piFinset (fun _ : Fin h ↦ Finset.Icc 1 j)).filter
    (fun (n : Fin h → ℕ) ↦ Function.Injective n ∧
      2 * (∑ i : Fin h, (n i : ℤ)) - ((k : ℤ) * (j : ℤ) + (h : ℤ)) = 0)

lemma oddDiophantineSols_def (j h k : ℕ) :
    oddDiophantineSols j h k =
      (Fintype.piFinset (fun _ : Fin h ↦ Finset.Icc 1 j)).filter
        (fun (n : Fin h → ℕ) ↦ Function.Injective n ∧
          2 * (∑ i : Fin h, (n i : ℤ)) - ((k : ℤ) * (j : ℤ) + (h : ℤ)) = 0) := by rfl

@[simp, grind =]
lemma mem_oddDiophantineSols {j h k : ℕ} {n : Fin h → ℕ} :
    n ∈ oddDiophantineSols j h k ↔
      (∀ i : Fin h, n i ∈ Finset.Icc 1 j) ∧ Function.Injective n ∧
        2 * (∑ i : Fin h, (n i : ℤ)) - ((k : ℤ) * (j : ℤ) + (h : ℤ)) = 0 := by
  simp [oddDiophantineSols, Fintype.mem_piFinset]

/-- Exact counting bridge between ordered distinct Diophantine solutions and unordered
odd-numerator fractional partitions for $j > 0$:
$|\mathrm{oddDiophantineSols}\, j\, h\, k| = h!\, f_{O_j, h}(k)$. -/
theorem card_oddDiophantineSols_eq {j h k : ℕ} (hj : 0 < j) :
    (oddDiophantineSols j h k).card = h.factorial * oddFracPartitionsCard j h k := by
  classical
  have hmaps : ∀ n ∈ oddDiophantineSols j h k, Finset.univ.image n ∈ oddFracCardSet j h k := by
    intro n hn
    rw [mem_oddDiophantineSols] at hn
    obtain ⟨hn_mem, hn_inj, hn_sum⟩ := hn
    have hsub : Finset.univ.image n ⊆ Finset.Icc 1 j := fun x hx ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hn_mem i
    have hcard : (Finset.univ.image n).card = h := by
      rw [Finset.card_image_of_injective _ hn_inj, Finset.card_fin]
    have hsum_nat : 2 * (∑ i : Fin h, n i) = k * j + h := by
      have hcast : ((∑ i : Fin h, n i : ℕ) : ℤ) = ∑ i : Fin h, (n i : ℤ) := Nat.cast_sum _ _
      have hz : 2 * ((∑ i : Fin h, n i : ℕ) : ℤ) = ((k * j + h : ℕ) : ℤ) := by
        push_cast
        linarith [hn_sum, hcast]
      exact_mod_cast hz
    have hsum_img : ∑ x ∈ Finset.univ.image n, x = ∑ i : Fin h, n i :=
      Finset.sum_image (fun a _ b _ hab ↦ hn_inj hab)
    have hodd_sum := sum_two_mul_sub_one_add_card hsub
    rw [hcard, hsum_img, hsum_nat] at hodd_sum
    have hnum : ∑ x ∈ Finset.univ.image n, (2 * x - 1) = k * j := by omega
    exact mem_oddFracCardSet.mpr ⟨hj.ne', hsub, hcard, (sum_odd_div_eq_iff hj hsub).mpr hnum⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ A ∈ oddFracCardSet j h k,
      ((oddDiophantineSols j h k).filter (fun n ↦ Finset.univ.image n = A)).card = h.factorial := by
    intro A hA
    rw [mem_oddFracCardSet] at hA
    obtain ⟨_, hAsub, hAcard, hAsum⟩ := hA
    have hAnum := (sum_odd_div_eq_iff hj hAsub).mp hAsum
    have hcard_type : Fintype.card A = h := by simpa using hAcard
    let e₀ : Fin h ≃ A := (Fintype.equivFinOfCardEq hcard_type).symm
    have hcard_equiv : (Finset.univ : Finset (Fin h ≃ A)).card = h.factorial := by
      rw [Finset.card_univ, Fintype.card_equiv e₀, Fintype.card_fin]
    rw [← hcard_equiv]
    refine (Finset.card_bij (fun e _ ↦ fun i : Fin h ↦ (e i).1) ?_ ?_ ?_).symm
    · intro e _
      have he_inj : Function.Injective (fun i : Fin h ↦ (e i).1) :=
        Subtype.val_injective.comp e.injective
      have himg : Finset.univ.image (fun i : Fin h ↦ (e i).1) = A := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨?_, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
        rintro ⟨i, rfl⟩
        exact (e i).2
      have hsum_img : ∑ i : Fin h, (e i).1 = ∑ x ∈ A, x := by
        have hs : ∑ x ∈ Finset.univ.image (fun i : Fin h ↦ (e i).1), x = ∑ i : Fin h, (e i).1 :=
          Finset.sum_image (fun a _ b _ hab ↦ he_inj hab)
        rw [himg] at hs
        exact hs.symm
      have hodd_sum := sum_two_mul_sub_one_add_card hAsub
      rw [hAcard, hAnum] at hodd_sum
      have hsum_eq : 2 * ∑ i : Fin h, (e i).1 = k * j + h := by omega
      have hsum_z : 2 * (∑ i : Fin h, ((e i).1 : ℤ)) - ((k : ℤ) * (j : ℤ) + (h : ℤ)) = 0 := by
        have hcast : ((∑ i : Fin h, (e i).1 : ℕ) : ℤ) = ∑ i : Fin h, ((e i).1 : ℤ) :=
          Nat.cast_sum _ _
        have hz : ((2 * ∑ i : Fin h, (e i).1 : ℕ) : ℤ) = ((k * j + h : ℕ) : ℤ) :=
          congrArg ((↑) : ℕ → ℤ) hsum_eq
        push_cast at hz
        linarith
      rw [Finset.mem_filter, mem_oddDiophantineSols]
      exact ⟨⟨fun i ↦ hAsub (e i).2, he_inj, hsum_z⟩, himg⟩
    · intro e₁ _ e₂ _ hEq
      ext i
      exact congr_fun hEq i
    · intro n hn
      rw [Finset.mem_filter, mem_oddDiophantineSols] at hn
      obtain ⟨⟨_, hn_inj, _⟩, himg⟩ := hn
      have hn_mem : ∀ i : Fin h, n i ∈ A := fun i ↦ by
        rw [← himg]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      let g : Fin h → A := fun i ↦ ⟨n i, hn_mem i⟩
      have hg_inj : Function.Injective g := fun a b hab ↦ hn_inj (congrArg Subtype.val hab)
      have hg_bij : Function.Bijective g :=
        (Fintype.bijective_iff_injective_and_card g).mpr
          ⟨hg_inj, by rw [Fintype.card_fin, hcard_type]⟩
      refine ⟨Equiv.ofBijective g hg_bij, Finset.mem_univ _, ?_⟩
      ext i
      rfl
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, oddFracPartitionsCard_def]
  ring

/-- Impossibility when $j < 3$ (under $0 < j$, $0 < k < j$, and $0 < h$):
no distinct positive-integer solutions exist in $\{1, \dots, j\}$. -/
theorem oddDiophantineSols_eq_empty_of_lt_three {j h k : ℕ} (hj₀ : 0 < j) (hj3 : j < 3)
    (hk₀ : 0 < k) (hkj : k < j) (hh₀ : 0 < h) : oddDiophantineSols j h k = ∅ := by
  have hj2 : j = 2 := by omega
  subst hj2
  have hk1 : k = 1 := by omega
  subst hk1
  have hpart : oddFracPartitionsCard 2 h 1 = 0 := by
    have hle : oddFracPartitionsCard 2 h 1 ≤ oddFracPartitions 2 1 := by
      rw [oddFracPartitions_eq_sum_card]
      by_cases hh2 : h ≤ 2
      · exact Finset.single_le_sum (f := fun x ↦ oddFracPartitionsCard 2 x 1)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨by omega, hh2⟩)
      · have hgt : 2 < h := by omega
        rw [oddFracPartitionsCard_eq_qOddCard hj₀, qOddCard_eq_zero_of_gt hgt]
        exact Nat.zero_le _
    rw [oddFracPartitions_two_one] at hle
    omega
  rw [← Finset.card_eq_zero, card_oddDiophantineSols_eq hj₀, hpart, mul_zero]

/-- Impossibility when $k \ge 2h$ (for $h \ge 1$):
no distinct positive-integer solutions exist in $\{1, \dots, j\}$. -/
theorem oddDiophantineSols_eq_empty_of_two_mul_le {j h k : ℕ} (hh₀ : 0 < h) (hk : 2 * h ≤ k) :
    oddDiophantineSols j h k = ∅ := by
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro n hn
    rw [mem_oddDiophantineSols] at hn
    have hmem := hn.1 ⟨0, hh₀⟩
    simp at hmem
  · rw [← Finset.card_eq_zero, card_oddDiophantineSols_eq hj,
      oddFracPartitionsCard_eq_zero_of_two_mul_le hh₀ hk, mul_zero]

/-- Existence witness in the admissible window $0 < k < 2h$ and $k < j$: for every $j > 2$,
there exist $h, k \ge 1$ with $k < j$ and $k < 2h$ admitting a solution. -/
theorem exists_nonempty_oddDiophantineSols_of_two_lt {j : ℕ} (hj : 2 < j) :
    ∃ h k : ℕ, 0 < h ∧ 0 < k ∧ k < j ∧ k < 2 * h ∧ (oddDiophantineSols j h k).Nonempty := by
  obtain ⟨A, hAsub, hAsum⟩ := exists_oddFrac_subset_sum_eq hj (by omega : 0 < 1) (by omega : 1 < j)
  have hAne : A.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    subst hEmp
    simp at hAsum
  let h := A.card
  have hh₀ : 0 < h := Finset.card_pos.mpr hAne
  have hmem : A ∈ oddFracCardSet j h 1 :=
    mem_oddFracCardSet.mpr ⟨by omega, hAsub, rfl, by simpa using hAsum⟩
  have hpos : 0 < oddFracPartitionsCard j h 1 := by
    rw [oddFracPartitionsCard_def]
    exact Finset.card_pos.mpr ⟨A, hmem⟩
  have hcard_pos : 0 < (oddDiophantineSols j h 1).card := by
    rw [card_oddDiophantineSols_eq (by omega)]
    exact Nat.mul_pos (Nat.factorial_pos h) hpos
  exact ⟨h, 1, hh₀, by omega, by omega, by omega, Finset.card_pos.mp hcard_pos⟩

/-- Non-guarantee counterexample in the admissible window $0 < k < 2h$, $k < j$, $j > 2$:
at $j = 3$, $h = 2$, $k = 1$, no solution exists. -/
theorem oddDiophantineSols_three_two_one_eq_empty : oddDiophantineSols 3 2 1 = ∅ := by
  rw [← Finset.card_eq_zero, card_oddDiophantineSols_eq (by omega),
    oddFracPartitionsCard_two_one_nat]
  decide

/-- Parity obstruction in the admissible window: whenever $h$ is odd and $j$ is even,
no distinct positive-integer solutions exist. -/
theorem oddDiophantineSols_eq_empty_of_odd_of_even {j h k : ℕ} (hh : Odd h) (hj : Even j) :
    oddDiophantineSols j h k = ∅ := by
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj₀
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro n hn
    rw [mem_oddDiophantineSols] at hn
    have hh₀ : 0 < h := Nat.pos_of_ne_zero (by rintro rfl; simp at hh)
    have hmem := hn.1 ⟨0, hh₀⟩
    simp at hmem
  · have hzero : oddFracPartitionsCard j h k = 0 := by
      by_contra hne
      have hpos : 0 < qOddCard j h (k * j) := by
        rw [← oddFracPartitionsCard_eq_qOddCard hj₀]
        exact Nat.pos_of_ne_zero hne
      have hpar := (even_iff_even_of_qOddCard_pos hpos).mpr (hj.mul_left k)
      exact (Nat.not_even_iff_odd.mpr hh) hpar
    rw [← Finset.card_eq_zero, card_oddDiophantineSols_eq hj₀, hzero, mul_zero]

/-- Reflection symmetry of ordered Diophantine solution counts: for $0 < k_1 < h < j$,
$k_2 = 2h - k_1$ yields the exact same number of solutions as $k_1$. -/
theorem card_oddDiophantineSols_two_mul_sub {j h k₁ : ℕ} (hk₀ : 0 < k₁) (hkh : k₁ < h)
    (hhj : h < j) :
    (oddDiophantineSols j h (2 * h - k₁)).card = (oddDiophantineSols j h k₁).card := by
  have hj₀ : 0 < j := by omega
  rw [card_oddDiophantineSols_eq hj₀, card_oddDiophantineSols_eq hj₀,
    oddFracPartitionsCard_reflect j h k₁ (by omega)]

/-- Automatic range preservation under reflection: whenever $0 < k_1 < h < j$ and a solution
exists for $k_1$, the reflected parameter $2h - k_1$ automatically satisfies $2h - k_1 < j$. -/
theorem two_mul_sub_lt_of_oddDiophantineSols_nonempty {j h k₁ : ℕ} (hk₀ : 0 < k₁)
    (hkh : k₁ < h) (hhj : h < j) (hne : (oddDiophantineSols j h k₁).Nonempty) :
    2 * h - k₁ < j := by
  by_contra hge
  have hle : j ≤ 2 * h - k₁ := Nat.le_of_not_lt hge
  have hzero : oddFracPartitionsCard j h (2 * h - k₁) = 0 :=
    oddFracPartitionsCard_eq_zero_of_le hhj hle
  have hcard : (oddDiophantineSols j h (2 * h - k₁)).card = 0 := by
    rw [card_oddDiophantineSols_eq (by omega), hzero, mul_zero]
  rw [card_oddDiophantineSols_two_mul_sub hk₀ hkh hhj] at hcard
  exact (Finset.card_pos.mpr hne).ne' hcard

/-- Full characterization of the variable-arity nonlinear Diophantine equation
$2(n_1 + \dots + n_h) - (kj + h) = 0$ on distinct $n_i \in \{1, \dots, j\}$:
(1) impossibility for $j < 3$ or $k \ge 2h$;
(2) contingent solvability in $0 < k < 2h$ and $j > 2$; and
(3) reflection symmetry $k_1 \leftrightarrow 2h - k_1$ when $k_1 < h < j$, with automatic bound
preservation $2h - k_1 < j$ on nonempty fibers. -/
theorem oddDiophantine_characterization :
    (∀ {j h k : ℕ}, 0 < j → j < 3 → 0 < k → k < j → 0 < h → oddDiophantineSols j h k = ∅) ∧
      (∀ {j h k : ℕ}, 0 < h → 2 * h ≤ k → oddDiophantineSols j h k = ∅) ∧
      (∀ {j : ℕ}, 2 < j →
        ∃ h k : ℕ, 0 < h ∧ 0 < k ∧ k < j ∧ k < 2 * h ∧ (oddDiophantineSols j h k).Nonempty) ∧
      (∃ j h k : ℕ, 2 < j ∧ 0 < h ∧ 0 < k ∧ k < j ∧ k < 2 * h ∧
        oddDiophantineSols j h k = ∅) ∧
      (∀ {j h k₁ : ℕ}, 0 < k₁ → k₁ < h → h < j →
        (oddDiophantineSols j h (2 * h - k₁)).card = (oddDiophantineSols j h k₁).card ∧
          ((oddDiophantineSols j h k₁).Nonempty → 2 * h - k₁ < j)) := by
  refine ⟨fun hj₀ hj3 hk₀ hkj hh₀ ↦ oddDiophantineSols_eq_empty_of_lt_three hj₀ hj3 hk₀ hkj hh₀,
    fun hh₀ hk ↦ oddDiophantineSols_eq_empty_of_two_mul_le hh₀ hk,
    fun hj ↦ exists_nonempty_oddDiophantineSols_of_two_lt hj,
    ⟨3, 2, 1, by omega, by omega, by omega, by omega, by omega,
      oddDiophantineSols_three_two_one_eq_empty⟩,
    fun hk₀ hkh hhj ↦ ⟨card_oddDiophantineSols_two_mul_sub hk₀ hkh hhj,
      two_mul_sub_lt_of_oddDiophantineSols_nonempty hk₀ hkh hhj⟩⟩

end Papers.arxiv_2011_14502

end
