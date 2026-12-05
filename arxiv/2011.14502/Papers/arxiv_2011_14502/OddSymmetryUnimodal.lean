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

public import PaperLib.Order.Monotone.UnimodalSequence
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2011_14502.Defs
public import Papers.arxiv_2011_14502.GaussianBinomial

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetry, Unimodality, and Modes of Odd-Numerator Fractional Generating Polynomials

This module formalizes the odd-numerator symmetry, unimodality, and centered-mode theorems from
Hoelscher and Palsson (`arXiv:2011.14502`), proved under standard Lean axioms:

- **Bijection to Gaussian binomial coefficients**: the explicit bijection between $h$-part
  subsets of $\{1, \dots, j\}$ summing to $\binom{h+1}{2} + c$ and $h$-part subsets of
  $\{1, 3, \dots, 2j - 1\}$ summing to $h^2 + 2c$, expressing $q_{O_{2j-1}, h}(m)$ in terms of
  $\binom{j}{h}_X$ and verifying the $j = 6$, $h = 2$ subsampling benchmark.
- **Unimodality of nonzero terms of $r_h(x)$**: order-preserving subsampling of
  `QAnalogue.polyQBinom ℕ j h` via `IsUnimodalFin.comp_monotone`, proving `IsUnimodalFin` for
  `nonzeroOddCardSeq j h` together with unconditional support-level inequalities.
- **Reflection symmetry of $r_h(x)$ about $k = h$**: the index involution $n \mapsto j + 1 - n$
  establishing $f_{O_j, h}(2h - k) = f_{O_j, h}(k)$ and reversal invariance of
  `nonzeroOddCardSeq j h`, illustrated on the $j = 8, h = 4$ reflection benchmark.
- **Centered and split-end witnesses summing to $h$ and parity obstruction**: explicit $h$-part
  subsets `centeredOddIndices` (when $j - h$ is even) and `splitEndOddIndices` (when $h$ is even)
  summing to $h$, together with vanishing when $h$ is odd and $j$ is even, and the complete
  non-vanishing equivalence for $r_h(x)$.
- **Main theorem on $r_h(x)$ and symmetry of $r(x)$**: global coefficient maximum attainment at
  $k = h$, identification of the middle index $\lfloor |\mathrm{supp}(r_h)| / 2 \rfloor$ with
  $k = h$ as a mode of `nonzeroOddCardSeq j h`, and complement symmetry
  $f_{O_j}(j - k_1) = f_{O_j}(k_1)$ for $r(x)$.

## Main declarations

- `Papers.arxiv_2011_14502.powersetCard_filter_sum_eq_qOddCardSet`,
  `Papers.arxiv_2011_14502.boundedDistinctPartCount_eq_qOddCard`,
  `Papers.arxiv_2011_14502.qOddCard_add_two_mul_eq_coeff_polyQBinom`,
  `Papers.arxiv_2011_14502.qOddCard_eq_if`,
  `Papers.arxiv_2011_14502.coeff_qOddBivarGenPoly_eq_X_pow_mul_comp`: exact bridge between
  $q_{O_{2j-1}, h}$ and Gaussian binomial coefficients.
- `Papers.arxiv_2011_14502.rOddCardSupport`, `Papers.arxiv_2011_14502.nonzeroOddCardSeq`,
  `Papers.arxiv_2011_14502.isUnimodalFin_nonzeroOddCardSeq`,
  `Papers.arxiv_2011_14502.coeff_rOddCardPoly_le_of_mem_support_left`,
  `Papers.arxiv_2011_14502.coeff_rOddCardPoly_le_of_mem_support_right`: support sequence and
  unimodality of nonzero terms of $r_h(x)$.
- `Papers.arxiv_2011_14502.oddFracPartitionsCard_two_mul_sub`,
  `Papers.arxiv_2011_14502.coeff_rOddCardPoly_two_mul_sub`,
  `Papers.arxiv_2011_14502.nonzeroOddCardSeq_rev`: reflection symmetry about $k = h$.
- `Papers.arxiv_2011_14502.centeredOddIndices`,
  `Papers.arxiv_2011_14502.splitEndOddIndices`,
  `Papers.arxiv_2011_14502.oddFracPartitionsCard_eq_zero_of_odd_of_even`,
  `Papers.arxiv_2011_14502.oddFracPartitionsCard_self_pos_iff`,
  `Papers.arxiv_2011_14502.rOddCardPoly_ne_zero_iff`: explicit $k = h$ constructions, parity
  obstruction, and non-vanishing characterization.
- `Papers.arxiv_2011_14502.oddFracPartitionsCard_le_self`,
  `Papers.arxiv_2011_14502.isModeOfFin_nonzeroOddCardSeq_mid`,
  `Papers.arxiv_2011_14502.rOddCardPoly_unimodal_symm_max`: centered-mode and global maximum
  theorem for $r_h(x)$.
- `Papers.arxiv_2011_14502.oddFracPartitions_sub`,
  `Papers.arxiv_2011_14502.coeff_rOddPoly_sub`,
  `Papers.arxiv_2011_14502.isPalindromicAt_rOddPoly`,
  `Papers.arxiv_2011_14502.rOddSeq_rev`: complement symmetry of $r(x)$.

## Source correspondence

Source file:
`Counting_Restricted_Partitions_of_Integers_into_Fractions_arxiv.tex`
(`arXiv:2011.14502`):

- Section 1, Theorem 0.2 (lines 289–292) and Section 5.2 (lines 636–641):
  `oddFracPartitionsCard_le_self`, `coeff_rOddCardPoly_le_self`,
  `orderEmbOfFin_rOddCardSupport_mid`, `isModeOfFin_nonzeroOddCardSeq_mid`,
  `rOddCardPoly_unimodal_symm_max`.
- Section 1, Proposition 0.3 (lines 294–297) and Section 5.3 (lines 643–646):
  `oddFracPartitions_sub`, `coeff_rOddPoly_sub`, `isPalindromicAt_rOddPoly`, `rOddSeq_rev`.
- Section 5.1, Lemma 1.1 (lines 499–580):
  `boundedDistinctPartCount_eq_qOddCard`, `qOddCard_add_two_mul_eq_coeff_polyQBinom`,
  `qOddCard_eq_if`, `sum_monomial_qOddCard_six_two`, `rOddCardPoly_six_two`,
  `isUnimodalFin_nonzeroOddCardSeq`, `coeff_rOddCardPoly_le_of_mem_support_left`,
  `coeff_rOddCardPoly_le_of_mem_support_right`.
- Section 5.1, Lemma 1.2 (lines 582–610):
  `sum_reflect_two_mul_sub_one`, `sum_reflect_odd_div`, `oddFracPartitionsCard_two_mul_sub`,
  `coeff_rOddCardPoly_two_mul_sub`, `orderEmbOfFin_rOddCardSupport_rev`,
  `nonzeroOddCardSeq_rev`, `box_reflection_example_eight_four`.
- Section 5.1, Lemma 1.3 (lines 611–634):
  `centeredOddIndices`, `centeredOddIndices_mem_oddFracCardSet`, `splitEndOddIndices`,
  `splitEndOddIndices_mem_oddFracCardSet`, `oddFracPartitionsCard_eq_zero_of_odd_of_even`,
  `oddFracPartitionsCard_self_pos_iff`, `rOddCardPoly_ne_zero_iff`.
-/

public section

namespace Papers.arxiv_2011_14502

/-! ### Private arithmetic and reflection helpers -/

private lemma two_mul_choose_two_succ (h : ℕ) :
    2 * (h + 1).choose 2 = h ^ 2 + h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    ring

private lemma even_sq_iff (h : ℕ) : Even (h ^ 2) ↔ Even h := by
  rw [sq, Nat.even_mul, or_self]

private lemma reflectIdx_mem_Icc {j n : ℕ} (hn : n ∈ Finset.Icc 1 j) :
    j + 1 - n ∈ Finset.Icc 1 j := by
  rw [Finset.mem_Icc] at hn ⊢
  omega

private lemma reflectIdx_involutive {j n : ℕ} (hn : n ∈ Finset.Icc 1 j) :
    j + 1 - (j + 1 - n) = n := by
  rw [Finset.mem_Icc] at hn
  omega

private lemma injOn_reflectIdx {j : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 j) :
    Set.InjOn (fun n ↦ j + 1 - n) ↑A := by
  intro x hx y hy hxy
  dsimp only at hxy
  rw [← reflectIdx_involutive (hA hx), hxy, reflectIdx_involutive (hA hy)]

/-! ### Bijection between bounded distinct integer partitions and odd-integer partitions -/

/-- An $h$-element subset $A \subseteq \{1, \dots, j\}$ sums to $\binom{h+1}{2} + c$ if and only
if the corresponding odd integers $\{2n - 1 : n \in A\}$ sum to $h^2 + 2c$. -/
theorem powersetCard_filter_sum_eq_qOddCardSet (j h c : ℕ) :
    ((Finset.Icc 1 j).powersetCard h).filter (fun A ↦ ∑ n ∈ A, n = (h + 1).choose 2 + c) =
      qOddCardSet j h (h ^ 2 + 2 * c) := by
  ext A
  rw [Finset.mem_filter, Finset.mem_powersetCard, mem_qOddCardSet]
  have hch := two_mul_choose_two_succ h
  refine ⟨fun ⟨⟨hA, hcard⟩, hsum⟩ ↦ ⟨hA, hcard, ?_⟩,
    fun ⟨hA, hcard, hsum⟩ ↦ ⟨⟨hA, hcard⟩, ?_⟩⟩
  · have hrel := sum_two_mul_sub_one_add_card hA
    rw [hcard] at hrel
    omega
  · have hrel := sum_two_mul_sub_one_add_card hA
    rw [hcard] at hrel
    omega

/-- Explicit bijection showing that the number of partitions of $\binom{h+1}{2} + c$ into $h$
distinct parts from $\{1, \dots, j\}$ equals $q_{O_{2j-1}, h}(h^2 + 2c)$. -/
theorem boundedDistinctPartCount_eq_qOddCard (j h c : ℕ) :
    boundedDistinctPartCount j h ((h + 1).choose 2 + c) = qOddCard j h (h ^ 2 + 2 * c) := by
  rw [boundedDistinctPartCount_def, qOddCard_def]
  refine Finset.card_bij (fun A _ ↦ A) ?_ ?_ ?_
  · intro A hA
    rwa [← powersetCard_filter_sum_eq_qOddCardSet]
  · intro _ _ _ _ hEq
    exact hEq
  · intro B hB
    rw [← powersetCard_filter_sum_eq_qOddCardSet] at hB
    exact ⟨B, hB, rfl⟩

/-- The number of partitions of $\binom{h+1}{2} + c$ into $h$ distinct parts from $\{1, \dots, j\}$
equals the number of $h$-element subsets of $\{1, 3, \dots, 2j - 1\}$ summing to $h^2 + 2c$. -/
theorem boundedDistinctPartCount_eq_card_odd_subsets (j h c : ℕ) :
    boundedDistinctPartCount j h ((h + 1).choose 2 + c) =
      (((firstOdds j).powersetCard h).filter (fun B ↦ ∑ x ∈ B, x = h ^ 2 + 2 * c)).card := by
  rw [boundedDistinctPartCount_eq_qOddCard, qOddCard_eq_card_odd_subsets]

/-- For all $j, h, c \in \mathbb{N}$, $q_{O_{2j-1}, h}(h^2 + 2c)$ equals the $X^c$-coefficient of
the Gaussian binomial polynomial $\binom{j}{h}_X \in \mathbb{N}[X]$. -/
theorem qOddCard_add_two_mul_eq_coeff_polyQBinom (j h c : ℕ) :
    qOddCard j h (h ^ 2 + 2 * c) = (QAnalogue.polyQBinom ℕ j h).coeff c := by
  rw [← boundedDistinctPartCount_eq_qOddCard, coeff_polyQBinom_nat_eq_boundedDistinctPartCount]

/-- Complete characterization of $q_{O_{2j-1}, h}(m)$ for arbitrary $m \in \mathbb{N}$ in terms of
coefficients of $\binom{j}{h}_X$. -/
theorem qOddCard_eq_if (j h m : ℕ) :
    qOddCard j h m =
      if h ^ 2 ≤ m ∧ Even (m - h ^ 2) then
        (QAnalogue.polyQBinom ℕ j h).coeff ((m - h ^ 2) / 2)
      else 0 := by
  split_ifs with hm
  · obtain ⟨hle, c, hc⟩ := hm
    have hm_eq : m = h ^ 2 + 2 * c := by omega
    have hdiv : (h ^ 2 + 2 * c - h ^ 2) / 2 = c := by omega
    rw [hm_eq, hdiv, qOddCard_add_two_mul_eq_coeff_polyQBinom]
  · by_contra hne
    have hpos : 0 < qOddCard j h m := Nat.pos_of_ne_zero hne
    have hle : h ^ 2 ≤ m := by
      by_contra hlt
      exact hne (qOddCard_eq_zero_of_lt_sq (Nat.lt_of_not_ge hlt))
    have heven : Even (m - h ^ 2) := by
      have hpar := even_iff_even_of_qOddCard_pos hpos
      have hsq : Even (h ^ 2) ↔ Even m := (even_sq_iff h).trans hpar
      rcases Nat.even_or_odd (h ^ 2) with ⟨a, ha⟩ | ⟨a, ha⟩
      · obtain ⟨b, hb⟩ := hsq.mp ⟨a, ha⟩
        exact ⟨b - a, by omega⟩
      · have hnot : ¬ Even (h ^ 2) := Nat.not_even_iff_odd.mpr ⟨a, ha⟩
        obtain ⟨b, hb⟩ := Nat.not_even_iff_odd.mp (hsq.not.mp hnot)
        exact ⟨b - a, by omega⟩
    exact hm ⟨hle, heven⟩

private lemma coeff_X_pow_mul_comp_X_sq (p : Polynomial ℕ) (n m : ℕ) :
    ((Polynomial.X : Polynomial ℕ) ^ n * p.comp (Polynomial.X ^ 2)).coeff m =
      if n ≤ m ∧ Even (m - n) then p.coeff ((m - n) / 2) else 0 := by
  by_cases hnm : n ≤ m
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [add_comm n r, Polynomial.coeff_X_pow_mul]
    simp only [Nat.le_add_left, true_and, Nat.add_sub_cancel]
    rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
    have hterm :
        ∀ i ∈ p.support,
          (Polynomial.C (p.coeff i) * (Polynomial.X ^ 2 : Polynomial ℕ) ^ i).coeff r =
            if 2 * i = r then p.coeff i else 0 := by
      intro i _
      rw [Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow]
      by_cases h : 2 * i = r
      · simp [h]
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl hterm]
    split_ifs with heven
    · obtain ⟨c, hc⟩ := heven
      have hdiv : r / 2 = c := by omega
      have h2c : r = 2 * c := by omega
      rw [hdiv]
      by_cases hmem : c ∈ p.support
      · rw [Finset.sum_eq_single c]
        · simp [h2c]
        · intro b _ hbc
          rw [ite_eq_right_iff]
          intro h2b
          exact absurd (by omega : b = c) hbc
        · intro hnot
          exact absurd hmem hnot
      · have hzero : p.coeff c = 0 := Polynomial.notMem_support_iff.mp hmem
        rw [hzero]
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        split_ifs with h2b
        · obtain rfl : b = c := by omega
          exact absurd hb hmem
        · rfl
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [ite_eq_right_iff]
      intro h2i
      exact absurd ⟨i, by omega⟩ heven
  · have hlt : m < n := Nat.lt_of_not_ge hnm
    simp only [hnm, false_and, ↓reduceIte]
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    rw [Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (by omega), zero_mul]

/-- The $y^h$-coefficient of the bivariate generating polynomial `qOddBivarGenPoly j` equals
$X^{h^2} \binom{j}{h}_{X^2}$ in $\mathbb{N}[X]$. -/
theorem coeff_qOddBivarGenPoly_eq_X_pow_mul_comp (j h : ℕ) :
    (qOddBivarGenPoly j).coeff h =
      Polynomial.X ^ (h ^ 2) * (QAnalogue.polyQBinom ℕ j h).comp (Polynomial.X ^ 2) := by
  ext m
  rw [coeff_coeff_qOddBivarGenPoly, qOddCard_eq_if, coeff_X_pow_mul_comp_X_sq]

/-- Explicit expansion of the $y^2$-slice of `qOddBivarGenPoly 6`:
$\sum_{m=0}^{36} q_{O_{11}, 2}(m) x^m = x^4 + x^6 + 2x^8 + 2x^{10} + 3x^{12} + 2x^{14} + 2x^{16}
+ x^{18} + x^{20}$. -/
theorem sum_monomial_qOddCard_six_two :
    ∑ m ∈ Finset.Icc 0 36, Polynomial.monomial m (qOddCard 6 2 m) =
      Polynomial.X ^ 4 + Polynomial.X ^ 6 + 2 * Polynomial.X ^ 8 + 2 * Polynomial.X ^ 10 +
        3 * Polynomial.X ^ 12 + 2 * Polynomial.X ^ 14 + 2 * Polynomial.X ^ 16 +
        Polynomial.X ^ 18 + Polynomial.X ^ 20 := by
  have hslice :
      ∑ m ∈ Finset.Icc 0 36, Polynomial.monomial m (qOddCard 6 2 m) =
        (qOddBivarGenPoly 6).coeff 2 := by
    rw [qOddBivarGenPoly_def, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_Icc,
      zero_le, true_and]
    norm_num
  rw [hslice, coeff_qOddBivarGenPoly_eq_X_pow_mul_comp, polyQBinom_six_two]
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.one_comp, Polynomial.ofNat_comp]
  ring

/-- Extracting exponents divisible by $j = 6$ from the $y^2$-slice of `qOddBivarGenPoly 6`
yields $x^6 + 3x^{12} + x^{18}$. -/
theorem sum_monomial_qOddCard_six_two_mul_six :
    ∑ k ∈ Finset.Ioo 0 6, Polynomial.monomial (6 * k) (qOddCard 6 2 (6 * k)) =
      Polynomial.X ^ 6 + 3 * Polynomial.X ^ 12 + Polynomial.X ^ 18 := by
  have hIoo : Finset.Ioo 0 6 = {1, 2, 3, 4, 5} := by decide
  rw [hIoo, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [qOddCard_eq_if, polyQBinom_six_two, Nat.even_iff, Polynomial.coeff_add,
    Polynomial.coeff_ofNat_mul, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  norm_num
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_one, map_ofNat]
  ring

/-- Explicit evaluation of $r_2(x)$ at $j = 6$: $r_2(x) = x + 3x^2 + x^3$. -/
theorem rOddCardPoly_six_two :
    rOddCardPoly 6 2 = Polynomial.X + 3 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  ext k
  rw [coeff_rOddCardPoly]
  split_ifs with hk
  · obtain ⟨hk0, hk6⟩ := hk
    rw [oddFracPartitionsCard_eq_qOddCard (by decide : 0 < 6), qOddCard_eq_if, polyQBinom_six_two]
    interval_cases k <;>
      simp [Nat.even_iff, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  · simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow]
    have hk1 : (1 : ℕ) ≠ k := fun h ↦ hk (h ▸ ⟨by decide, by decide⟩)
    have hk2 : k ≠ 2 := fun h ↦ hk (h ▸ ⟨by decide, by decide⟩)
    have hk3 : k ≠ 3 := fun h ↦ hk (h ▸ ⟨by decide, by decide⟩)
    simp [hk1, hk2, hk3]

/-! ### Support and unimodality of nonzero terms of $r_h(x)$ -/

/-- Support of the restricted generating polynomial $r_h(x)$, consisting of the integers
$0 < k < j$ with $f_{O_j, h}(k) > 0$. -/
noncomputable def rOddCardSupport (j h : ℕ) : Finset ℕ :=
  (rOddCardPoly j h).support

/-- Definitional unfolding of `rOddCardSupport`. -/
lemma rOddCardSupport_def (j h : ℕ) :
    rOddCardSupport j h = (rOddCardPoly j h).support := by rfl

/-- Membership characterization for `rOddCardSupport j h`. -/
@[simp, grind =]
lemma mem_rOddCardSupport {j h k : ℕ} :
    k ∈ rOddCardSupport j h ↔ (rOddCardPoly j h).coeff k ≠ 0 := by
  rw [rOddCardSupport_def, Polynomial.mem_support_iff]

/-- Arithmetic membership characterization for `rOddCardSupport j h`. -/
lemma mem_rOddCardSupport_iff {j h k : ℕ} :
    k ∈ rOddCardSupport j h ↔ 0 < k ∧ k < j ∧ 0 < oddFracPartitionsCard j h k := by
  rw [mem_rOddCardSupport, coeff_rOddCardPoly]
  split_ifs with hk
  · exact ⟨fun hne ↦ ⟨hk.1, hk.2, Nat.pos_of_ne_zero hne⟩, fun ⟨_, _, hpos⟩ ↦ hpos.ne'⟩
  · exact ⟨fun hne ↦ absurd rfl hne, fun ⟨hk0, hkj, _⟩ ↦ absurd ⟨hk0, hkj⟩ hk⟩

/-- Nonemptiness of `rOddCardSupport j h` is equivalent to `rOddCardPoly j h ≠ 0`. -/
lemma rOddCardSupport_nonempty_iff {j h : ℕ} :
    (rOddCardSupport j h).Nonempty ↔ rOddCardPoly j h ≠ 0 := by
  rw [rOddCardSupport_def, Polynomial.support_nonempty]

/-- Order-preserving sequence of the nonzero coefficients of $r_h(x)$, indexed by
`Fin (rOddCardSupport j h).card`. -/
noncomputable def nonzeroOddCardSeq (j h : ℕ) : Fin (rOddCardSupport j h).card → ℕ :=
  fun i ↦ (rOddCardPoly j h).coeff ((rOddCardSupport j h).orderEmbOfFin rfl i)

/-- Definitional unfolding of `nonzeroOddCardSeq`. -/
lemma nonzeroOddCardSeq_def (j h : ℕ) :
    nonzeroOddCardSeq j h =
      fun i ↦ (rOddCardPoly j h).coeff ((rOddCardSupport j h).orderEmbOfFin rfl i) := by rfl

/-- Evaluation equation for `nonzeroOddCardSeq`. -/
@[simp, grind =]
lemma nonzeroOddCardSeq_apply (j h : ℕ) (i : Fin (rOddCardSupport j h).card) :
    nonzeroOddCardSeq j h i =
      (rOddCardPoly j h).coeff ((rOddCardSupport j h).orderEmbOfFin rfl i) := by rfl

/-- Every entry of `nonzeroOddCardSeq j h` is strictly positive. -/
theorem nonzeroOddCardSeq_pos {j h : ℕ} (i : Fin (rOddCardSupport j h).card) :
    0 < nonzeroOddCardSeq j h i := by
  rw [nonzeroOddCardSeq_apply]
  exact Nat.pos_of_ne_zero (mem_rOddCardSupport.mp (Finset.orderEmbOfFin_mem _ rfl i))

private lemma qOddCard_zero_eq_zero_of_pos {j k : ℕ} (hj₀ : 0 < j) (hk₀ : 0 < k) :
    qOddCard j 0 (k * j) = 0 :=
  qOddCard_eq_zero_of_gt_max (Nat.zero_le j) (by
    simp only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      tsub_zero]
    exact Nat.mul_pos hk₀ hj₀)

private lemma deg_le_of_qOddCard_pos {j h k : ℕ} (hhj : h ≤ j)
    (hpos : 0 < qOddCard j h (k * j)) :
    h ^ 2 ≤ k * j ∧ Even (k * j - h ^ 2) ∧ (k * j - h ^ 2) / 2 ≤ h * (j - h) := by
  have hsq_le : h ^ 2 ≤ k * j := by
    by_contra hnot
    have hz := qOddCard_eq_zero_of_lt_sq (j := j) (Nat.lt_of_not_ge hnot)
    omega
  have heven : Even (k * j - h ^ 2) := by
    by_contra hodd
    have hq := qOddCard_eq_if j h (k * j)
    rw [ite_eq_right (fun hc ↦ hodd hc.2)] at hq
    omega
  have hdeg : (k * j - h ^ 2) / 2 ≤ h * (j - h) := by
    obtain ⟨c, hc⟩ := heven
    have hdiv : (k * j - h ^ 2) / 2 = c := by omega
    rw [hdiv]
    by_contra hnot
    have hlt : h * (j - h) < c := Nat.lt_of_not_ge hnot
    have hmax : 2 * h * j - h ^ 2 < k * j := by
      have hsub : h ^ 2 ≤ 2 * h * j := by nlinarith
      nlinarith [Nat.sub_add_cancel hhj, Nat.sub_add_cancel hsub, Nat.sub_add_cancel hsq_le]
    have hz := qOddCard_eq_zero_of_gt_max hhj hmax
    omega
  exact ⟨hsq_le, heven, hdeg⟩

private lemma eq_self_of_oddFracPartitionsCard_self_pos {j h k : ℕ} (hj₀ : 0 < j)
    (hhj : h = j) (hk : 0 < oddFracPartitionsCard j h k) : k = h := by
  subst hhj
  rw [oddFracPartitionsCard_eq_qOddCard hj₀] at hk
  have hle : h ^ 2 ≤ k * h := by
    by_contra hnot
    have hz := qOddCard_eq_zero_of_lt_sq (j := h) (Nat.lt_of_not_ge hnot)
    omega
  have hge : k * h ≤ h ^ 2 := by
    by_contra hnot
    have hgt : 2 * h * h - h ^ 2 < k * h := by
      have hsub : h ^ 2 ≤ 2 * h * h := by nlinarith
      have hlt : h ^ 2 < k * h := Nat.lt_of_not_ge hnot
      nlinarith [Nat.sub_add_cancel hsub]
    have hz := qOddCard_eq_zero_of_gt_max le_rfl hgt
    omega
  nlinarith

private lemma support_bounds {j h k : ℕ} (hk : k ∈ rOddCardSupport j h) :
    0 < k ∧ k < j ∧ 0 < h ∧ h < j ∧ h ^ 2 ≤ k * j ∧ Even (k * j - h ^ 2) ∧
      (k * j - h ^ 2) / 2 ≤ h * (j - h) := by
  obtain ⟨hk₀, hkj, hpos⟩ := mem_rOddCardSupport_iff.mp hk
  have hj₀ : 0 < j := lt_trans hk₀ hkj
  rw [oddFracPartitionsCard_eq_qOddCard hj₀] at hpos
  have hhj_le : h ≤ j := by
    by_contra hnot
    have hgt := qOddCard_eq_zero_of_gt (Nat.lt_of_not_ge hnot) (m := k * j)
    omega
  obtain ⟨hsq_le, heven, hdeg⟩ := deg_le_of_qOddCard_pos hhj_le hpos
  have hhj : h < j := by
    have hkj_lt : k * j < j * j := Nat.mul_lt_mul_of_pos_right hkj hj₀
    have hsq_lt : h ^ 2 < j ^ 2 := by rw [sq j]; exact lt_of_le_of_lt hsq_le hkj_lt
    nlinarith
  have hh₀ : 0 < h := by
    by_contra hnot
    obtain rfl : h = 0 := by omega
    have hz := qOddCard_zero_eq_zero_of_pos hj₀ hk₀
    omega
  exact ⟨hk₀, hkj, hh₀, hhj, hsq_le, heven, hdeg⟩

private lemma coeff_rOddCardPoly_eq_polyQBinom_coeff {j h k : ℕ} (hk : k ∈ rOddCardSupport j h) :
    (rOddCardPoly j h).coeff k =
      (QAnalogue.polyQBinom ℕ j h).coeff ((k * j - h ^ 2) / 2) := by
  obtain ⟨hk₀, hkj, _, _, hsq_le, heven, _⟩ := support_bounds hk
  have hj₀ : 0 < j := lt_trans hk₀ hkj
  rw [coeff_rOddCardPoly, ite_eq_left ⟨hk₀, hkj⟩, oddFracPartitionsCard_eq_qOddCard hj₀,
    qOddCard_eq_if, ite_eq_left ⟨hsq_le, heven⟩]

/-- If $r_h(x) \ne 0$, then necessarily $0 < h < j$. -/
theorem pos_and_lt_of_rOddCardPoly_ne_zero {j h : ℕ} (hr : rOddCardPoly j h ≠ 0) :
    0 < h ∧ h < j := by
  obtain ⟨_, hk⟩ := rOddCardSupport_nonempty_iff.mpr hr
  have hb := support_bounds hk
  exact ⟨hb.2.2.1, hb.2.2.2.1⟩

/-- Every nonempty nonzero-coefficient sequence of $r_h(x)$ is unimodal. -/
theorem isUnimodalFin_nonzeroOddCardSeq {j h : ℕ} (hr : rOddCardPoly j h ≠ 0) :
    IsUnimodalFin (nonzeroOddCardSeq j h) := by
  let S := rOddCardSupport j h
  let ι : Fin S.card → Fin (h * (j - h) + 1) := fun i ↦
    ⟨((S.orderEmbOfFin rfl i) * j - h ^ 2) / 2,
      Nat.lt_succ_of_le (support_bounds (Finset.orderEmbOfFin_mem S rfl i)).2.2.2.2.2.2⟩
  have hι_mono : Monotone ι := fun i₁ i₂ hi ↦ by
    have hk_le : S.orderEmbOfFin rfl i₁ ≤ S.orderEmbOfFin rfl i₂ :=
      (S.orderEmbOfFin rfl).monotone hi
    change ((S.orderEmbOfFin rfl i₁) * j - h ^ 2) / 2 ≤
      ((S.orderEmbOfFin rfl i₂) * j - h ^ 2) / 2
    exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_right j hk_le) (h ^ 2))
  have hcomp :
      nonzeroOddCardSeq j h =
        (fun c : Fin (h * (j - h) + 1) ↦ (QAnalogue.polyQBinom ℕ j h).coeff c) ∘ ι := by
    ext i
    rw [Function.comp_apply, nonzeroOddCardSeq_apply]
    exact coeff_rOddCardPoly_eq_polyQBinom_coeff (Finset.orderEmbOfFin_mem S rfl i)
  rw [hcomp]
  exact IsUnimodalFin.comp_monotone (isUnimodalFin_polyQBinom_nat j h) hι_mono
    (Finset.card_pos.mpr (rOddCardSupport_nonempty_iff.mpr hr))

/-- On the left half $k_1 \le k_2 \le h$ of the support of $r_h(x)$, the coefficients are
non-decreasing. -/
theorem coeff_rOddCardPoly_le_of_mem_support_left {j h k₁ k₂ : ℕ}
    (hk₁ : k₁ ∈ rOddCardSupport j h) (hk₂ : k₂ ∈ rOddCardSupport j h)
    (h12 : k₁ ≤ k₂) (h2h : k₂ ≤ h) :
    (rOddCardPoly j h).coeff k₁ ≤ (rOddCardPoly j h).coeff k₂ := by
  obtain ⟨_, _, _, _, _, _, hdeg₁⟩ := support_bounds hk₁
  obtain ⟨_, _, _, _, _, _, hdeg₂⟩ := support_bounds hk₂
  have hc12 : (k₁ * j - h ^ 2) / 2 ≤ (k₂ * j - h ^ 2) / 2 :=
    Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_right j h12) (h ^ 2))
  have hc2h : (k₂ * j - h ^ 2) / 2 ≤ (h * (j - h)) / 2 := by
    have hmul : k₂ * j ≤ h * j := Nat.mul_le_mul_right j h2h
    have hsub : k₂ * j - h ^ 2 ≤ h * (j - h) := by
      rw [Nat.mul_sub_left_distrib, ← sq]
      exact Nat.sub_le_sub_right hmul (h ^ 2)
    exact Nat.div_le_div_right hsub
  let c₁ : Fin (h * (j - h) + 1) := ⟨(k₁ * j - h ^ 2) / 2, Nat.lt_succ_of_le hdeg₁⟩
  let c₂ : Fin (h * (j - h) + 1) := ⟨(k₂ * j - h ^ 2) / 2, Nat.lt_succ_of_le hdeg₂⟩
  rw [coeff_rOddCardPoly_eq_polyQBinom_coeff hk₁, coeff_rOddCardPoly_eq_polyQBinom_coeff hk₂]
  exact (isModeOfFin_polyQBinom_nat_half j h).mono_left (i := c₁) (j := c₂)
    (Fin.mk_le_mk.mpr hc12) (Fin.mk_le_mk.mpr hc2h)

/-- On the right half $h \le k_1 \le k_2$ of the support of $r_h(x)$, the coefficients are
non-increasing. -/
theorem coeff_rOddCardPoly_le_of_mem_support_right {j h k₁ k₂ : ℕ}
    (hk₁ : k₁ ∈ rOddCardSupport j h) (hk₂ : k₂ ∈ rOddCardSupport j h)
    (hh1 : h ≤ k₁) (h12 : k₁ ≤ k₂) :
    (rOddCardPoly j h).coeff k₂ ≤ (rOddCardPoly j h).coeff k₁ := by
  obtain ⟨_, _, _, _, _, _, hdeg₁⟩ := support_bounds hk₁
  obtain ⟨_, _, _, _, _, _, hdeg₂⟩ := support_bounds hk₂
  have hc12 : (k₁ * j - h ^ 2) / 2 ≤ (k₂ * j - h ^ 2) / 2 :=
    Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_right j h12) (h ^ 2))
  have hhc1 : (h * (j - h)) / 2 ≤ (k₁ * j - h ^ 2) / 2 := by
    have hmul : h * j ≤ k₁ * j := Nat.mul_le_mul_right j hh1
    have hsub : h * (j - h) ≤ k₁ * j - h ^ 2 := by
      rw [Nat.mul_sub_left_distrib, ← sq]
      exact Nat.sub_le_sub_right hmul (h ^ 2)
    exact Nat.div_le_div_right hsub
  let c₁ : Fin (h * (j - h) + 1) := ⟨(k₁ * j - h ^ 2) / 2, Nat.lt_succ_of_le hdeg₁⟩
  let c₂ : Fin (h * (j - h) + 1) := ⟨(k₂ * j - h ^ 2) / 2, Nat.lt_succ_of_le hdeg₂⟩
  rw [coeff_rOddCardPoly_eq_polyQBinom_coeff hk₁, coeff_rOddCardPoly_eq_polyQBinom_coeff hk₂]
  exact (isModeOfFin_polyQBinom_nat_half j h).anti_right (i := c₁) (j := c₂)
    (Fin.mk_le_mk.mpr hhc1) (Fin.mk_le_mk.mpr hc12)

/-- Unconditional monotonicity on the positive locus of $f_{O_j, h}$ for $k_1 \le k_2 \le h$. -/
theorem oddFracPartitionsCard_le_of_pos_left {j h k₁ k₂ : ℕ}
    (hk₁ : 0 < oddFracPartitionsCard j h k₁) (hk₂ : 0 < oddFracPartitionsCard j h k₂)
    (h12 : k₁ ≤ k₂) (h2h : k₂ ≤ h) :
    oddFracPartitionsCard j h k₁ ≤ oddFracPartitionsCard j h k₂ := by
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj₀
  · simp at hk₁
  · rcases eq_or_lt_of_le (Nat.zero_le h) with rfl | hh₀
    · obtain rfl : k₂ = 0 := Nat.eq_zero_of_le_zero h2h
      obtain rfl : k₁ = 0 := Nat.eq_zero_of_le_zero h12
      exact le_rfl
    · have hhj_le : h ≤ j := by
        rw [oddFracPartitionsCard_eq_qOddCard hj₀] at hk₁
        by_contra hnot
        have hz := qOddCard_eq_zero_of_gt (Nat.lt_of_not_ge hnot) (m := k₁ * j)
        omega
      rcases eq_or_lt_of_le hhj_le with rfl | hhj
      · rw [eq_self_of_oddFracPartitionsCard_self_pos hj₀ rfl hk₁,
          eq_self_of_oddFracPartitionsCard_self_pos hj₀ rfl hk₂]
      · have hs₁ : k₁ ∈ rOddCardSupport j h := by
          rw [mem_rOddCardSupport, coeff_rOddCardPoly_eq_oddFracPartitionsCard hh₀ hhj]
          exact hk₁.ne'
        have hs₂ : k₂ ∈ rOddCardSupport j h := by
          rw [mem_rOddCardSupport, coeff_rOddCardPoly_eq_oddFracPartitionsCard hh₀ hhj]
          exact hk₂.ne'
        rw [← coeff_rOddCardPoly_eq_oddFracPartitionsCard hh₀ hhj k₁,
          ← coeff_rOddCardPoly_eq_oddFracPartitionsCard hh₀ hhj k₂]
        exact coeff_rOddCardPoly_le_of_mem_support_left hs₁ hs₂ h12 h2h

/-- Unconditional anti-monotonicity on the positive locus of $f_{O_j, h}$ for
$h \le k_1 \le k_2$. -/
theorem oddFracPartitionsCard_le_of_pos_right {j h k₁ k₂ : ℕ}
    (hk₁ : 0 < oddFracPartitionsCard j h k₁) (hk₂ : 0 < oddFracPartitionsCard j h k₂)
    (hh1 : h ≤ k₁) (h12 : k₁ ≤ k₂) :
    oddFracPartitionsCard j h k₂ ≤ oddFracPartitionsCard j h k₁ := by
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj₀
  · simp at hk₁
  · rcases eq_or_lt_of_le (Nat.zero_le h) with rfl | hh₀
    · rw [oddFracPartitionsCard_eq_qOddCard hj₀] at hk₁ hk₂
      have hk₁_eq : k₁ = 0 := by
        by_contra hne
        have hz := qOddCard_zero_eq_zero_of_pos hj₀ (Nat.pos_of_ne_zero hne)
        omega
      have hk₂_eq : k₂ = 0 := by
        by_contra hne
        have hz := qOddCard_zero_eq_zero_of_pos hj₀ (Nat.pos_of_ne_zero hne)
        omega
      subst hk₁_eq; subst hk₂_eq; exact le_rfl
    · have hhj_le : h ≤ j := by
        rw [oddFracPartitionsCard_eq_qOddCard hj₀] at hk₁
        by_contra hnot
        have hz := qOddCard_eq_zero_of_gt (Nat.lt_of_not_ge hnot) (m := k₁ * j)
        omega
      rcases eq_or_lt_of_le hhj_le with rfl | hhj
      · rw [eq_self_of_oddFracPartitionsCard_self_pos hj₀ rfl hk₁,
          eq_self_of_oddFracPartitionsCard_self_pos hj₀ rfl hk₂]
      · have hs₁ : k₁ ∈ rOddCardSupport j h := by
          rw [mem_rOddCardSupport, coeff_rOddCardPoly_eq_oddFracPartitionsCard hh₀ hhj]
          exact hk₁.ne'
        have hs₂ : k₂ ∈ rOddCardSupport j h := by
          rw [mem_rOddCardSupport, coeff_rOddCardPoly_eq_oddFracPartitionsCard hh₀ hhj]
          exact hk₂.ne'
        rw [← coeff_rOddCardPoly_eq_oddFracPartitionsCard hh₀ hhj k₁,
          ← coeff_rOddCardPoly_eq_oddFracPartitionsCard hh₀ hhj k₂]
        exact coeff_rOddCardPoly_le_of_mem_support_right hs₁ hs₂ hh1 h12

/-! ### Reflection symmetry about $k = h$ -/

/-- Reflecting $A \subseteq \{1, \dots, j\}$ via $n \mapsto j + 1 - n$ satisfies
$\sum_{n \in A'} (2n - 1) + \sum_{n \in A} (2n - 1) = 2 |A| j$. -/
theorem sum_reflect_two_mul_sub_one {j : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 j) :
    (∑ n ∈ A.image (fun n ↦ j + 1 - n), (2 * n - 1)) + ∑ n ∈ A, (2 * n - 1) =
      2 * A.card * j := by
  rw [Finset.sum_image (injOn_reflectIdx hA), ← Finset.sum_add_distrib]
  have hpoint : ∑ n ∈ A, (2 * (j + 1 - n) - 1 + (2 * n - 1)) = ∑ _n ∈ A, 2 * j :=
    Finset.sum_congr rfl fun n hn ↦ by
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp (hA hn)
      omega
  rw [hpoint, Finset.sum_const, smul_eq_mul]
  ring

/-- Rational reflection identity: for $j > 0$ and $A \subseteq \{1, \dots, j\}$, reflecting via
$n \mapsto j + 1 - n$ sends the odd-fraction sum $s$ to $2 |A| - s$. -/
theorem sum_reflect_odd_div {j : ℕ} (hj : 0 < j) {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 j) :
    ∑ n ∈ A.image (fun n ↦ j + 1 - n), ((2 * (n : ℚ) - 1) / (j : ℚ)) =
      2 * (A.card : ℚ) - ∑ n ∈ A, ((2 * (n : ℚ) - 1) / (j : ℚ)) := by
  rw [Finset.sum_image (injOn_reflectIdx hA), eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  have hpoint :
      ∑ n ∈ A, (((2 * ((j + 1 - n : ℕ) : ℚ) - 1) / (j : ℚ)) +
          ((2 * (n : ℚ) - 1) / (j : ℚ))) =
        ∑ _n ∈ A, (2 : ℚ) :=
    Finset.sum_congr rfl fun n hn ↦ by
      rw [add_comm]
      exact odd_frac_equidistant_pair_sum hj (hA hn)
  rw [hpoint, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma reflect_mem_oddFracCardSet {j h k : ℕ} (hj₀ : 0 < j) (hk : k ≤ 2 * h)
    {A : Finset ℕ} (hA : A ∈ oddFracCardSet j h k) :
    A.image (fun n ↦ j + 1 - n) ∈ oddFracCardSet j h (2 * h - k) := by
  rw [mem_oddFracCardSet] at hA ⊢
  obtain ⟨_, hAsub, hAcard, hAsum⟩ := hA
  refine ⟨hj₀.ne', fun y hy ↦ ?_,
    by rw [Finset.card_image_of_injOn (injOn_reflectIdx hAsub), hAcard], ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact reflectIdx_mem_Icc (hAsub hx)
  · rw [sum_reflect_odd_div hj₀ hAsub, hAcard, hAsum, Nat.cast_sub hk, Nat.cast_mul,
      Nat.cast_ofNat]

private lemma reflect_image_involutive {j : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 j) :
    (A.image (fun n ↦ j + 1 - n)).image (fun n ↦ j + 1 - n) = A := by
  ext x
  simp only [Finset.mem_image]
  refine ⟨?_, fun hx ↦ ⟨j + 1 - x, ⟨x, hx, rfl⟩, reflectIdx_involutive (hA hx)⟩⟩
  rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
  rwa [reflectIdx_involutive (hA hz)]

/-- Reflection symmetry of $f_{O_j, h}(k)$ about $k = h$: for all $j, h$ and $k \le 2h$,
$f_{O_j, h}(2h - k) = f_{O_j, h}(k)$. -/
theorem oddFracPartitionsCard_two_mul_sub {j h k : ℕ} (hk : k ≤ 2 * h) :
    oddFracPartitionsCard j h (2 * h - k) = oddFracPartitionsCard j h k := by
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj₀
  · simp
  · rw [oddFracPartitionsCard_def, oddFracPartitionsCard_def]
    refine Finset.card_bij (fun A _ ↦ A.image (fun n ↦ j + 1 - n)) ?_ ?_ ?_
    · intro A hA
      have hsub := reflect_mem_oddFracCardSet hj₀ (Nat.sub_le (2 * h) k) hA
      rwa [Nat.sub_sub_self hk] at hsub
    · intro A₁ hA₁ A₂ hA₂ hEq
      have h₁ := reflect_image_involutive (mem_oddFracCardSet.mp hA₁).2.1
      have h₂ := reflect_image_involutive (mem_oddFracCardSet.mp hA₂).2.1
      rw [← h₁, hEq, h₂]
    · intro B hB
      exact ⟨B.image (fun n ↦ j + 1 - n), reflect_mem_oddFracCardSet hj₀ hk hB,
        reflect_image_involutive (mem_oddFracCardSet.mp hB).2.1⟩

/-- Coefficient symmetry of $r_h(x)$ about $k = h$ for $0 < h < j$. -/
theorem coeff_rOddCardPoly_two_mul_sub {j h k : ℕ} (hh₀ : 0 < h) (hhj : h < j) (hk : k ≤ 2 * h) :
    (rOddCardPoly j h).coeff (2 * h - k) = (rOddCardPoly j h).coeff k := by
  rw [coeff_rOddCardPoly_eq_oddFracPartitionsCard hh₀ hhj,
    coeff_rOddCardPoly_eq_oddFracPartitionsCard hh₀ hhj, oddFracPartitionsCard_two_mul_sub hk]

/-- Support reflection equivalence for $r_h(x)$ when $0 < h < j$: $k$ lies in
`rOddCardSupport j h` if and only if $k \le 2h$ and $2h - k$ lies in `rOddCardSupport j h`. -/
theorem mem_rOddCardSupport_iff_two_mul_sub {j h k : ℕ} (hh₀ : 0 < h) (hhj : h < j) :
    k ∈ rOddCardSupport j h ↔ k ≤ 2 * h ∧ 2 * h - k ∈ rOddCardSupport j h := by
  constructor
  · intro hk
    obtain ⟨hk₀, hkj, _, _, hsq_le, heven, hdeg⟩ := support_bounds hk
    have hj₀ : 0 < j := lt_trans hk₀ hkj
    have hle : k ≤ 2 * h := by
      obtain ⟨c, hc⟩ := heven
      have hmul : k * j - h ^ 2 ≤ 2 * (h * (j - h)) := by omega
      have hsub : h ^ 2 ≤ 2 * h * j := by nlinarith
      have hkj_le : k * j ≤ 2 * h * j := by
        nlinarith [Nat.sub_add_cancel hhj.le, Nat.sub_add_cancel hsq_le]
      exact Nat.le_of_mul_le_mul_right hkj_le hj₀
    refine ⟨hle, ?_⟩
    rw [mem_rOddCardSupport, coeff_rOddCardPoly_two_mul_sub hh₀ hhj hle]
    exact mem_rOddCardSupport.mp hk
  · rintro ⟨hle, hsub⟩
    rw [mem_rOddCardSupport] at hsub ⊢
    rwa [← coeff_rOddCardPoly_two_mul_sub hh₀ hhj hle]

/-- Reversal of the sorted support indices reflects the exponent across $k = h$:
`orderEmbOfFin rfl i.rev = 2 * h - orderEmbOfFin rfl i`. -/
theorem orderEmbOfFin_rOddCardSupport_rev {j h : ℕ} (hh₀ : 0 < h) (hhj : h < j)
    (i : Fin (rOddCardSupport j h).card) :
    (rOddCardSupport j h).orderEmbOfFin rfl i.rev =
      2 * h - (rOddCardSupport j h).orderEmbOfFin rfl i := by
  let S := rOddCardSupport j h
  let g : Fin S.card → ℕ := fun x ↦ 2 * h - S.orderEmbOfFin rfl x.rev
  have hg_mem : ∀ x, g x ∈ S := fun x ↦
    ((mem_rOddCardSupport_iff_two_mul_sub hh₀ hhj).mp
      (Finset.orderEmbOfFin_mem S rfl x.rev)).2
  have hg_mono : StrictMono g := fun x₁ x₂ hx ↦ by
    have hrev : x₂.rev < x₁.rev := by
      rw [Fin.lt_def, Fin.val_rev, Fin.val_rev]
      have h1 := x₁.2
      have h2 := x₂.2
      have hlt : x₁.1 < x₂.1 := Fin.lt_def.mp hx
      omega
    have hlt : S.orderEmbOfFin rfl x₂.rev < S.orderEmbOfFin rfl x₁.rev :=
      (S.orderEmbOfFin rfl).strictMono hrev
    have hle : S.orderEmbOfFin rfl x₁.rev ≤ 2 * h :=
      ((mem_rOddCardSupport_iff_two_mul_sub hh₀ hhj).mp
        (Finset.orderEmbOfFin_mem S rfl x₁.rev)).1
    dsimp only [g]
    omega
  have hEq : g = S.orderEmbOfFin rfl := Finset.orderEmbOfFin_unique rfl hg_mem hg_mono
  have hi := congr_fun hEq i.rev
  simpa [g, Fin.rev_rev] using hi.symm

/-- Reversal symmetry of the nonzero coefficient sequence of $r_h(x)$ for $0 < h < j$. -/
theorem nonzeroOddCardSeq_rev {j h : ℕ} (hh₀ : 0 < h) (hhj : h < j)
    (i : Fin (rOddCardSupport j h).card) :
    nonzeroOddCardSeq j h i.rev = nonzeroOddCardSeq j h i := by
  rw [nonzeroOddCardSeq_apply, nonzeroOddCardSeq_apply,
    orderEmbOfFin_rOddCardSupport_rev hh₀ hhj i]
  have hle : (rOddCardSupport j h).orderEmbOfFin rfl i ≤ 2 * h :=
    ((mem_rOddCardSupport_iff_two_mul_sub hh₀ hhj).mp
      (Finset.orderEmbOfFin_mem (rOddCardSupport j h) rfl i)).1
  exact coeff_rOddCardPoly_two_mul_sub hh₀ hhj hle

/-- Box-reflection benchmark for $j = 8, h = 4$: $\{2, 5, 7, 8\}$ sums to $k = 5$ (numerators
$3 + 9 + 13 + 15 = 40$) and reflects to $\{1, 2, 4, 7\}$ summing to $k = 3$ (numerators
$1 + 3 + 7 + 13 = 24$). -/
theorem box_reflection_example_eight_four :
    ({2, 5, 7, 8} : Finset ℕ) ∈ oddFracCardSet 8 4 5 ∧
      ({2, 5, 7, 8} : Finset ℕ).image (fun n ↦ 8 + 1 - n) = {1, 2, 4, 7} ∧
      ({1, 2, 4, 7} : Finset ℕ) ∈ oddFracCardSet 8 4 3 := by
  refine ⟨?_, by decide, ?_⟩
  · rw [mem_oddFracCardSet]
    refine ⟨by decide, by decide, by decide, ?_⟩
    rw [sum_odd_div_eq_iff (by decide : 0 < 8) (by decide)]
    decide
  · rw [mem_oddFracCardSet]
    refine ⟨by decide, by decide, by decide, ?_⟩
    rw [sum_odd_div_eq_iff (by decide : 0 < 8) (by decide)]
    decide

/-! ### Centered and split-end witnesses summing to $h$ and parity obstruction -/

/-- The centered block of $h$ consecutive indices in $\{1, \dots, j\}$:
$\left\{\frac{j - h}{2} + 1, \dots, \frac{j - h}{2} + h\right\}$. -/
def centeredOddIndices (j h : ℕ) : Finset ℕ :=
  Finset.Icc ((j - h) / 2 + 1) ((j - h) / 2 + h)

/-- Definitional unfolding of `centeredOddIndices`. -/
lemma centeredOddIndices_def (j h : ℕ) :
    centeredOddIndices j h = Finset.Icc ((j - h) / 2 + 1) ((j - h) / 2 + h) := by rfl

/-- The two-ended union of the first $\lfloor h/2 \rfloor$ indices and the last
$\lfloor h/2 \rfloor$ indices in $\{1, \dots, j\}$. -/
def splitEndOddIndices (j h : ℕ) : Finset ℕ :=
  Finset.Icc 1 (h / 2) ∪ Finset.Icc (j - h / 2 + 1) j

/-- Definitional unfolding of `splitEndOddIndices`. -/
lemma splitEndOddIndices_def (j h : ℕ) :
    splitEndOddIndices j h = Finset.Icc 1 (h / 2) ∪ Finset.Icc (j - h / 2 + 1) j := by rfl

private lemma sum_Icc_shifted_two_mul_sub_one (a h : ℕ) :
    ∑ n ∈ Finset.Icc (a + 1) (a + h), (2 * n - 1) = h * (2 * a + h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hsplit :
        Finset.Icc (a + 1) (a + (h + 1)) = insert (a + h + 1) (Finset.Icc (a + 1) (a + h)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : a + h + 1 ∉ Finset.Icc (a + 1) (a + h) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot, ih]
    have hlast : 2 * (a + h + 1) - 1 = 2 * a + 2 * h + 1 := by omega
    rw [hlast]
    ring

/-- Whenever $j > 0$, $h \le j$, and $j - h$ is even, the $h$ centered fractions indexed by
`centeredOddIndices j h` sum to $h$ in $\mathbb{Q}$. -/
theorem sum_centeredOddIndices_odd_div {j h : ℕ} (hj : 0 < j) (hhj : h ≤ j)
    (hpar : Even (j - h)) :
    ∑ n ∈ centeredOddIndices j h, ((2 * (n : ℚ) - 1) / (j : ℚ)) = (h : ℚ) := by
  obtain ⟨a, ha⟩ := hpar
  have hdiv : (j - h) / 2 = a := by omega
  have hj_eq : 2 * a + h = j := by omega
  have hsub : centeredOddIndices j h ⊆ Finset.Icc 1 j := fun n hn ↦ by
    rw [centeredOddIndices_def, hdiv, Finset.mem_Icc] at hn
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [sum_odd_div_eq_iff hj hsub, centeredOddIndices_def, hdiv, sum_Icc_shifted_two_mul_sub_one,
    hj_eq]

/-- Whenever $j > 0$, $h \le j$, and $j - h$ is even, `centeredOddIndices j h` belongs to
`oddFracCardSet j h h`. -/
theorem centeredOddIndices_mem_oddFracCardSet {j h : ℕ} (hj : 0 < j) (hhj : h ≤ j)
    (hpar : Even (j - h)) :
    centeredOddIndices j h ∈ oddFracCardSet j h h := by
  obtain ⟨a, ha⟩ := hpar
  have hdiv : (j - h) / 2 = a := by omega
  have hj_eq : 2 * a + h = j := by omega
  have hsub : centeredOddIndices j h ⊆ Finset.Icc 1 j := fun n hn ↦ by
    rw [centeredOddIndices_def, hdiv, Finset.mem_Icc] at hn
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcard : (centeredOddIndices j h).card = h := by
    rw [centeredOddIndices_def, hdiv, Nat.card_Icc]
    omega
  exact mem_oddFracCardSet.mpr ⟨hj.ne', hsub, hcard, sum_centeredOddIndices_odd_div hj hhj ⟨a, ha⟩⟩

/-- Whenever $j > 0$, $h \le j$, and $h$ is even, the $h$ split-end fractions indexed by
`splitEndOddIndices j h` sum to $h$ in $\mathbb{Q}$. -/
theorem sum_splitEndOddIndices_odd_div {j h : ℕ} (hj : 0 < j) (hhj : h ≤ j) (hpar : Even h) :
    ∑ n ∈ splitEndOddIndices j h, ((2 * (n : ℚ) - 1) / (j : ℚ)) = (h : ℚ) := by
  obtain ⟨r, hr⟩ := hpar
  have hdiv : h / 2 = r := by omega
  have h2r : 2 * r ≤ j := by omega
  have hdisj : Disjoint (Finset.Icc 1 r) (Finset.Icc (j - r + 1) j) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rw [Finset.mem_Icc] at hx₁ hx₂; omega
  have hsub : splitEndOddIndices j h ⊆ Finset.Icc 1 j := by
    rw [splitEndOddIndices_def, hdiv]
    exact Finset.union_subset (Finset.Icc_subset_Icc_right (by omega))
      (Finset.Icc_subset_Icc_left (by omega))
  rw [sum_odd_div_eq_iff hj hsub, splitEndOddIndices_def, hdiv, Finset.sum_union hdisj,
    sum_Icc_two_mul_sub_one]
  have hsplit : Finset.Icc 1 j = Finset.Icc 1 (j - r) ∪ Finset.Icc (j - r + 1) j := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj₂ : Disjoint (Finset.Icc 1 (j - r)) (Finset.Icc (j - r + 1) j) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rw [Finset.mem_Icc] at hx₁ hx₂; omega
  have htot := sum_Icc_two_mul_sub_one j
  rw [hsplit, Finset.sum_union hdisj₂, sum_Icc_two_mul_sub_one] at htot
  nlinarith [Nat.sub_add_cancel (show r ≤ j by omega)]

/-- Whenever $j > 0$, $h \le j$, and $h$ is even, `splitEndOddIndices j h` belongs to
`oddFracCardSet j h h`. -/
theorem splitEndOddIndices_mem_oddFracCardSet {j h : ℕ} (hj : 0 < j) (hhj : h ≤ j)
    (hpar : Even h) :
    splitEndOddIndices j h ∈ oddFracCardSet j h h := by
  obtain ⟨r, hr⟩ := hpar
  have hdiv : h / 2 = r := by omega
  have h2r : 2 * r ≤ j := by omega
  have hdisj : Disjoint (Finset.Icc 1 r) (Finset.Icc (j - r + 1) j) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rw [Finset.mem_Icc] at hx₁ hx₂; omega
  have hsub : splitEndOddIndices j h ⊆ Finset.Icc 1 j := by
    rw [splitEndOddIndices_def, hdiv]
    exact Finset.union_subset (Finset.Icc_subset_Icc_right (by omega))
      (Finset.Icc_subset_Icc_left (by omega))
  have hcard : (splitEndOddIndices j h).card = h := by
    rw [splitEndOddIndices_def, hdiv, Finset.card_union_of_disjoint hdisj, Nat.card_Icc,
      Nat.card_Icc]
    omega
  exact mem_oddFracCardSet.mpr ⟨hj.ne', hsub, hcard, sum_splitEndOddIndices_odd_div hj hhj ⟨r, hr⟩⟩

/-- Parity obstruction: when $h$ is odd and $j$ is even, no $h$-part odd-numerator fractional
partition can sum to any integer $k$. -/
theorem oddFracPartitionsCard_eq_zero_of_odd_of_even {j h : ℕ} (hh : Odd h) (hj : Even j)
    (k : ℕ) :
    oddFracPartitionsCard j h k = 0 := by
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj₀
  · simp
  · rw [oddFracPartitionsCard_eq_qOddCard hj₀]
    by_contra hne
    have hpar := even_iff_even_of_qOddCard_pos (Nat.pos_of_ne_zero hne)
    exact (Nat.not_even_iff_odd.mpr hh) (hpar.mpr (hj.mul_left k))

/-- Non-vanishing of $f_{O_j, h}(h)$ for $0 < h \le j$: $f_{O_j, h}(h) > 0$ if and only if it is
not the case that $h$ is odd and $j$ is even. -/
theorem oddFracPartitionsCard_self_pos_iff {j h : ℕ} (hh₀ : 0 < h) (hhj : h ≤ j) :
    0 < oddFracPartitionsCard j h h ↔ ¬ (Odd h ∧ Even j) := by
  have hj₀ : 0 < j := lt_of_lt_of_le hh₀ hhj
  constructor
  · rintro hpos ⟨hh, hj⟩
    rw [oddFracPartitionsCard_eq_zero_of_odd_of_even hh hj] at hpos
    exact Nat.lt_irrefl 0 hpos
  · intro hnot
    rw [oddFracPartitionsCard_def]
    rcases Nat.even_or_odd h with hhe | hho
    · exact Finset.card_pos.mpr ⟨_, splitEndOddIndices_mem_oddFracCardSet hj₀ hhj hhe⟩
    · have hj_odd : Odd j := Nat.not_even_iff_odd.mp fun hje ↦ hnot ⟨hho, hje⟩
      obtain ⟨a, ha⟩ := hho
      obtain ⟨b, hb⟩ := hj_odd
      have hpar : Even (j - h) := ⟨b - a, by omega⟩
      exact Finset.card_pos.mpr ⟨_, centeredOddIndices_mem_oddFracCardSet hj₀ hhj hpar⟩

/-- Non-vanishing criterion for $r_h(x)$ when $0 < h < j$: $r_h(x) \ne 0$ if and only if
$\neg (\mathrm{Odd}\, h \land \mathrm{Even}\, j)$. -/
theorem rOddCardPoly_ne_zero_iff {j h : ℕ} (hh₀ : 0 < h) (hhj : h < j) :
    rOddCardPoly j h ≠ 0 ↔ ¬ (Odd h ∧ Even j) := by
  constructor
  · rintro hne ⟨hh, hj⟩
    apply hne
    ext k
    rw [coeff_rOddCardPoly_eq_oddFracPartitionsCard hh₀ hhj,
      oddFracPartitionsCard_eq_zero_of_odd_of_even hh hj, Polynomial.coeff_zero]
  · intro hnot
    have hpos : 0 < (rOddCardPoly j h).coeff h := by
      rw [coeff_rOddCardPoly_eq_oddFracPartitionsCard hh₀ hhj]
      exact (oddFracPartitionsCard_self_pos_iff hh₀ hhj.le).mpr hnot
    intro hz
    rw [hz, Polynomial.coeff_zero] at hpos
    exact Nat.lt_irrefl 0 hpos

/-! ### Main theorem on $r_h(x)$ and symmetry of $r(x)$ -/

/-- Global maximum attainment for $f_{O_j, h}$: for all $j, h, k \in \mathbb{N}$,
$f_{O_j, h}(k) \le f_{O_j, h}(h)$. -/
theorem oddFracPartitionsCard_le_self (j h k : ℕ) :
    oddFracPartitionsCard j h k ≤ oddFracPartitionsCard j h h := by
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj₀
  · simp
  · rcases lt_or_ge j h with hjh | hhj
    · rw [oddFracPartitionsCard_eq_qOddCard hj₀, qOddCard_eq_zero_of_gt hjh]
      exact Nat.zero_le _
    · rcases eq_or_lt_of_le (Nat.zero_le h) with rfl | hh₀
      · rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk₀
        · exact le_rfl
        · rw [oddFracPartitionsCard_eq_qOddCard hj₀, qOddCard_zero_eq_zero_of_pos hj₀ hk₀]
          exact Nat.zero_le _
      · by_cases hpar : Odd h ∧ Even j
        · rw [oddFracPartitionsCard_eq_zero_of_odd_of_even hpar.1 hpar.2]
          exact Nat.zero_le _
        · rw [oddFracPartitionsCard_eq_qOddCard hj₀, oddFracPartitionsCard_eq_qOddCard hj₀]
          by_cases hzero : qOddCard j h (k * j) = 0
          · rw [hzero]; exact Nat.zero_le _
          · obtain ⟨hsq, hev, hdeg⟩ := deg_le_of_qOddCard_pos hhj (Nat.pos_of_ne_zero hzero)
            have heven_self : Even (h * j - h ^ 2) := by
              have hdiff : h * j - h ^ 2 = h * (j - h) := by
                rw [Nat.mul_sub_left_distrib, ← sq]
              rw [hdiff]
              rcases Nat.even_or_odd h with ⟨a, ha⟩ | ⟨a, ha⟩
              · exact ⟨a * (j - h), by rw [ha]; ring⟩
              · have hj_odd : Odd j := Nat.not_even_iff_odd.mp fun hje ↦ hpar ⟨⟨a, ha⟩, hje⟩
                obtain ⟨b, hb⟩ := hj_odd
                have hev_jh : Even (j - h) := ⟨b - a, by omega⟩
                exact hev_jh.mul_left h
            have hsq_self : h ^ 2 ≤ h * j := by rw [sq]; exact Nat.mul_le_mul_left h hhj
            have hdiv_self : (h * j - h ^ 2) / 2 = (h * (j - h)) / 2 := by
              rw [Nat.mul_sub_left_distrib, ← sq]
            rw [qOddCard_eq_if, ite_eq_left ⟨hsq, hev⟩, qOddCard_eq_if,
              ite_eq_left ⟨hsq_self, heven_self⟩, hdiv_self]
            exact (isModeOfFin_polyQBinom_nat_half j h).le_mode ⟨(k * j - h ^ 2) / 2,
              Nat.lt_succ_of_le hdeg⟩

/-- Every coefficient of $r_h(x)$ is bounded above by $f_{O_j, h}(h)$ when $0 < h < j$. -/
theorem coeff_rOddCardPoly_le_self {j h : ℕ} (hh₀ : 0 < h) (hhj : h < j) (k : ℕ) :
    (rOddCardPoly j h).coeff k ≤ oddFracPartitionsCard j h h := by
  rw [coeff_rOddCardPoly_eq_oddFracPartitionsCard hh₀ hhj]
  exact oddFracPartitionsCard_le_self j h k

/-- Every coefficient of $r_h(x)$ is at most the coefficient at $k = h$. -/
theorem coeff_rOddCardPoly_le_coeff_self (j h k : ℕ) :
    (rOddCardPoly j h).coeff k ≤ (rOddCardPoly j h).coeff h := by
  by_cases hh : 0 < h ∧ h < j
  · rw [coeff_rOddCardPoly_eq_oddFracPartitionsCard hh.1 hh.2 h]
    exact coeff_rOddCardPoly_le_self hh.1 hh.2 k
  · have hzero : rOddCardPoly j h = 0 := by
      ext m
      rw [coeff_rOddCardPoly, Polynomial.coeff_zero]
      split_ifs with hm
      · have hj₀ : 0 < j := lt_trans hm.1 hm.2
        rw [oddFracPartitionsCard_eq_qOddCard hj₀]
        rcases eq_or_lt_of_le (Nat.zero_le h) with rfl | hh₀
        · exact qOddCard_zero_eq_zero_of_pos hj₀ hm.1
        · have hjh : j ≤ h := Nat.le_of_not_lt fun hlt ↦ hh ⟨hh₀, hlt⟩
          rcases eq_or_lt_of_le hjh with rfl | hjlt
          · exact qOddCard_eq_zero_of_lt_sq (by nlinarith)
          · exact qOddCard_eq_zero_of_gt hjlt
      · rfl
    simp [hzero]

/-- Whenever $r_h(x) \ne 0$, the middle index $\lfloor |\mathrm{supp}(r_h)| / 2 \rfloor$ is a valid
index of `Fin (rOddCardSupport j h).card`. -/
lemma card_rOddCardSupport_div_two_lt {j h : ℕ} (hr : rOddCardPoly j h ≠ 0) :
    (rOddCardSupport j h).card / 2 < (rOddCardSupport j h).card :=
  Nat.div_lt_self (Finset.card_pos.mpr (rOddCardSupport_nonempty_iff.mpr hr)) Nat.one_lt_two

/-- Whenever $r_h(x) \ne 0$, the center $k = h$ belongs to `rOddCardSupport j h`. -/
theorem mem_rOddCardSupport_self {j h : ℕ} (hr : rOddCardPoly j h ≠ 0) :
    h ∈ rOddCardSupport j h := by
  obtain ⟨hh₀, hhj⟩ := pos_and_lt_of_rOddCardPoly_ne_zero hr
  have hnot := (rOddCardPoly_ne_zero_iff hh₀ hhj).mp hr
  rw [mem_rOddCardSupport, coeff_rOddCardPoly_eq_oddFracPartitionsCard hh₀ hhj]
  exact ((oddFracPartitionsCard_self_pos_iff hh₀ hhj.le).mpr hnot).ne'

/-- Whenever $r_h(x) \ne 0$, the sorted support embedding sends the middle index
$\lfloor |\mathrm{supp}(r_h)| / 2 \rfloor$ to $k = h$. -/
theorem orderEmbOfFin_rOddCardSupport_mid {j h : ℕ} (hr : rOddCardPoly j h ≠ 0) :
    (rOddCardSupport j h).orderEmbOfFin rfl
        ⟨(rOddCardSupport j h).card / 2, card_rOddCardSupport_div_two_lt hr⟩ =
      h := by
  obtain ⟨hh₀, hhj⟩ := pos_and_lt_of_rOddCardPoly_ne_zero hr
  have hmem : h ∈ Set.range ((rOddCardSupport j h).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact mem_rOddCardSupport_self hr
  obtain ⟨i₀, hi₀⟩ := hmem
  have hrev_eq : (rOddCardSupport j h).orderEmbOfFin rfl i₀.rev = h := by
    rw [orderEmbOfFin_rOddCardSupport_rev hh₀ hhj, hi₀]
    omega
  have hi₀_rev : i₀.rev = i₀ :=
    (rOddCardSupport j h).orderEmbOfFin rfl |>.injective (hrev_eq.trans hi₀.symm)
  have hmid_val : i₀.1 = (rOddCardSupport j h).card / 2 := by
    have hval := congr_arg Fin.val hi₀_rev
    rw [Fin.val_rev] at hval
    have hi_lt := i₀.2
    omega
  have hi_mid :
      (⟨(rOddCardSupport j h).card / 2, card_rOddCardSupport_div_two_lt hr⟩ :
          Fin (rOddCardSupport j h).card) = i₀ :=
    Fin.ext hmid_val.symm
  rw [hi_mid, hi₀]

/-- Whenever $r_h(x) \ne 0$, the middle index $\lfloor |\mathrm{supp}(r_h)| / 2 \rfloor$ is a
mode of `nonzeroOddCardSeq j h`. -/
theorem isModeOfFin_nonzeroOddCardSeq_mid {j h : ℕ} (hr : rOddCardPoly j h ≠ 0) :
    IsModeOfFin (nonzeroOddCardSeq j h)
      ⟨(rOddCardSupport j h).card / 2, card_rOddCardSupport_div_two_lt hr⟩ := by
  let S := rOddCardSupport j h
  let mid : Fin S.card := ⟨S.card / 2, card_rOddCardSupport_div_two_lt hr⟩
  have hmid : S.orderEmbOfFin rfl mid = h := orderEmbOfFin_rOddCardSupport_mid hr
  rw [isModeOfFin_iff]
  refine ⟨fun i₁ i₂ hij hjmid ↦ ?_, fun i₁ i₂ hmidi hij ↦ ?_⟩
  · rw [nonzeroOddCardSeq_apply, nonzeroOddCardSeq_apply]
    exact coeff_rOddCardPoly_le_of_mem_support_left
      (Finset.orderEmbOfFin_mem S rfl i₁) (Finset.orderEmbOfFin_mem S rfl i₂)
      ((S.orderEmbOfFin rfl).monotone hij)
      (le_trans ((S.orderEmbOfFin rfl).monotone hjmid) hmid.le)
  · rw [nonzeroOddCardSeq_apply, nonzeroOddCardSeq_apply]
    exact coeff_rOddCardPoly_le_of_mem_support_right
      (Finset.orderEmbOfFin_mem S rfl i₁) (Finset.orderEmbOfFin_mem S rfl i₂)
      (le_trans hmid.ge ((S.orderEmbOfFin rfl).monotone hmidi))
      ((S.orderEmbOfFin rfl).monotone hij)

/-- Complete unimodality, reflection symmetry, and centered-mode theorem for $r_h(x)$
when $0 < h < j$. -/
theorem rOddCardPoly_unimodal_symm_max {j h : ℕ} (hh₀ : 0 < h) (hhj : h < j) :
    (∀ k ≤ 2 * h, (rOddCardPoly j h).coeff (2 * h - k) = (rOddCardPoly j h).coeff k) ∧
      (∀ i : Fin (rOddCardSupport j h).card,
        nonzeroOddCardSeq j h i.rev = nonzeroOddCardSeq j h i) ∧
      ((rOddCardPoly j h).coeff h = oddFracPartitionsCard j h h ∧
        ∀ k : ℕ, (rOddCardPoly j h).coeff k ≤ oddFracPartitionsCard j h h) ∧
      (∀ hr : rOddCardPoly j h ≠ 0,
        h ∈ rOddCardSupport j h ∧
          (rOddCardSupport j h).orderEmbOfFin rfl
              ⟨(rOddCardSupport j h).card / 2, card_rOddCardSupport_div_two_lt hr⟩ = h ∧
          IsModeOfFin (nonzeroOddCardSeq j h)
            ⟨(rOddCardSupport j h).card / 2, card_rOddCardSupport_div_two_lt hr⟩ ∧
          IsUnimodalFin (nonzeroOddCardSeq j h)) := by
  refine ⟨fun k hk ↦ coeff_rOddCardPoly_two_mul_sub hh₀ hhj hk,
    fun i ↦ nonzeroOddCardSeq_rev hh₀ hhj i,
    ⟨coeff_rOddCardPoly_eq_oddFracPartitionsCard hh₀ hhj h,
      fun k ↦ coeff_rOddCardPoly_le_self hh₀ hhj k⟩,
    fun hr ↦ ⟨mem_rOddCardSupport_self hr, orderEmbOfFin_rOddCardSupport_mid hr,
      isModeOfFin_nonzeroOddCardSeq_mid hr, isUnimodalFin_nonzeroOddCardSeq hr⟩⟩

private lemma sdiff_mem_oddFracSet {j k : ℕ} (hj₀ : 0 < j) (hk : k ≤ j)
    {A : Finset ℕ} (hA : A ∈ oddFracSet j k) :
    Finset.Icc 1 j \ A ∈ oddFracSet j (j - k) := by
  rw [mem_oddFracSet] at hA ⊢
  obtain ⟨_, hAsub, hAsum⟩ := hA
  refine ⟨hj₀.ne', Finset.sdiff_subset, ?_⟩
  have htot := sum_Icc_odd_div_eq hj₀
  rw [← Finset.sdiff_union_of_subset hAsub, Finset.sum_union Finset.sdiff_disjoint, hAsum] at htot
  have hsubq : ((j - k : ℕ) : ℚ) = (j : ℚ) - (k : ℚ) := Nat.cast_sub hk
  linarith

/-- Complement symmetry of $f_{O_j}(k)$: for all $j, k_1 \in \mathbb{N}$ with $k_1 \le j$,
$f_{O_j}(j - k_1) = f_{O_j}(k_1)$. -/
theorem oddFracPartitions_sub {j k₁ : ℕ} (hk₁ : k₁ ≤ j) :
    oddFracPartitions j (j - k₁) = oddFracPartitions j k₁ := by
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj₀
  · simp
  · rw [oddFracPartitions_def, oddFracPartitions_def]
    refine Finset.card_bij (fun A _ ↦ Finset.Icc 1 j \ A) ?_ ?_ ?_
    · intro A hA
      have hsub := sdiff_mem_oddFracSet hj₀ (Nat.sub_le j k₁) hA
      rwa [Nat.sub_sub_self hk₁] at hsub
    · intro A₁ hA₁ A₂ hA₂ hEq
      have hsub₁ := (mem_oddFracSet.mp hA₁).2.1
      have hsub₂ := (mem_oddFracSet.mp hA₂).2.1
      rw [← Finset.sdiff_sdiff_eq_self hsub₁, ← Finset.sdiff_sdiff_eq_self hsub₂, hEq]
    · intro B hB
      exact ⟨Finset.Icc 1 j \ B, sdiff_mem_oddFracSet hj₀ hk₁ hB,
        Finset.sdiff_sdiff_eq_self (mem_oddFracSet.mp hB).2.1⟩

/-- Coefficient reversal symmetry of $r(x)$: for all $k_1 \le j$,
$(r(x)).\mathrm{coeff}(j - k_1) = (r(x)).\mathrm{coeff}(k_1)$. -/
theorem coeff_rOddPoly_sub {j k₁ : ℕ} (hk₁ : k₁ ≤ j) :
    (rOddPoly j).coeff (j - k₁) = (rOddPoly j).coeff k₁ := by
  rw [coeff_rOddPoly, coeff_rOddPoly]
  split_ifs with h₁ h₂ h₂
  · exact oddFracPartitions_sub hk₁
  · exfalso; exact h₂ ⟨by omega, by omega⟩
  · exfalso; exact h₁ ⟨by omega, by omega⟩
  · rfl

/-- For every $j \in \mathbb{N}$, $r(x)$ is palindromic at formal degree $j$. -/
theorem isPalindromicAt_rOddPoly (j : ℕ) : IsPalindromicAt (rOddPoly j) j := by
  refine ⟨?_, fun _ hk ↦ coeff_rOddPoly_sub hk⟩
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_rOddPoly, ite_eq_right (fun hc ↦ absurd hc.2 (not_lt.mpr hk.le))]

/-- Reversal symmetry of the interior coefficient sequence $(f_{O_j}(1), \dots, f_{O_j}(j - 1))$
of $r(x)$. -/
theorem rOddSeq_rev (j : ℕ) (i : Fin (j - 1)) :
    rOddSeq j i.rev = rOddSeq j i := by
  rw [rOddSeq_apply, rOddSeq_apply, Fin.val_rev]
  have hi_lt : i.1 < j - 1 := i.2
  have hsub : j - 1 - (i.1 + 1) + 1 = j - (i.1 + 1) := by omega
  rw [hsub]
  exact oddFracPartitions_sub (by omega)

end Papers.arxiv_2011_14502
