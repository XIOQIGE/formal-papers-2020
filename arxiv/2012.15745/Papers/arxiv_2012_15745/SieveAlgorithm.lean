module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilshat Garipov, "About one matrix of
   composite numbers and her applications", arXiv:2012.15745 (v1),
   https://arxiv.org/abs/2012.15745v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2012_15745.Asymptotics
public import Papers.arxiv_2012_15745.Matrix
public import Papers.arxiv_2012_15745.Structure

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $T$-Matrix Prime Sieve Algorithm and Complexity Analysis

Formalization of Section 5 of Ilshat Garipov's preprint *"About one matrix of composite numbers and
her applications"* (`arXiv:2012.15745v1`), proved under standard Lean axioms.

## Main declarations

- **Completeness of $T$ for composite numbers $6h \pm 1$**:
  `not_prime_mem_tMatrixSet_of_six_coprime`, `mem_tMatrixSet_iff_not_prime_six_coprime`.
- **Space complexity formula $C(n)$**:
  `sieveArrayLen`, `sieveArrayLen_def`, `sixCoprimeNat`, `sixCoprimeNat_def`,
  `sieveArrayLen_eq_card_sixCoprime_add_one`, `sieveArrayLen_eq_card_sixCoprimeSeq_add_one`,
  `sieveArrayLen_mod_term_mem`, `sieveArrayLen_lt_self`, `sieveArrayLen_isBigO`.
- **Crossed-out element formulas**:
  `stepTwoSeqJ1`, `stepTwoSeqJ1_def`, `stepTwoSeqJ2Int`, `stepTwoSeqJ2Int_def`,
  `stepTwoSeqJ1_eq_tMatrixEntry`, `stepTwoSeqJ2Int_eq_tMatrixEntry`.
- **Executable sieve algorithm and correctness**:
  `sieveStepJ1`, `sieveStepJ1_def`, `sieveStepJ2`, `sieveStepJ2_def`, `sieveBinarySearch`,
  `tMatrixSieve`, `mem_tMatrixSieve_iff`, `tMatrixSieve_pairwise_lt`.
- **Mertens formula and time complexity**:
  `mertens_second_formula_explicit`, `mertens_second_formula_isBigO`,
  `meisselMertens_eulerMascheroni_series`, `rowEntriesUpTo`, `rowEntriesUpTo_def`,
  `leadingOffset`, `leadingOffset_def`, `crossedOutCount`, `crossedOutCount_def`,
  `leadingOffset_le_rowEntriesUpTo`, `rowEntriesUpTo_lt`, `sum_crossedOutCount_isBigO`,
  `sieveWorkCount`, `sieveWorkCount_def`, `sieveWorkCount_isBigO`, `crossedOut_range_eq_Icc`.

## Source correspondence

- Section 5, Theorem 5.1: `not_prime_mem_tMatrixSet_of_six_coprime`,
  `mem_tMatrixSet_iff_not_prime_six_coprime`.
- Section 5, Algorithm №1 and `Sieve.java`: `sieveStepJ1`, `sieveStepJ2`, `sieveBinarySearch`,
  `tMatrixSieve`, `mem_tMatrixSieve_iff`, `tMatrixSieve_pairwise_lt`.
- Section 5, Theorem 5.2 / Eq. (33): `mertens_second_formula_explicit`,
  `mertens_second_formula_isBigO`, `meisselMertens_eulerMascheroni_series`.
- Section 5, Proposition 5.3 / Eqs. (34)–(37): `rowEntriesUpTo`, `leadingOffset`,
  `crossedOutCount`, `leadingOffset_le_rowEntriesUpTo`, `rowEntriesUpTo_lt`,
  `sum_crossedOutCount_isBigO`, `sieveWorkCount`, `sieveWorkCount_isBigO`.
- Section 5, Proposition 5.4 / Eqs. (38)–(39): `stepTwoSeqJ1`, `stepTwoSeqJ2Int`,
  `stepTwoSeqJ1_eq_tMatrixEntry`, `stepTwoSeqJ2Int_eq_tMatrixEntry`, `crossedOut_range_eq_Icc`.
- Section 5, Proposition 5.5 / Eq. (42): `sieveArrayLen`, `sixCoprimeNat`,
  `sieveArrayLen_eq_card_sixCoprime_add_one`, `sieveArrayLen_eq_card_sixCoprimeSeq_add_one`.
- Section 5, Corollary 5.6 / Eq. (43): `sieveArrayLen_mod_term_mem`, `sieveArrayLen_lt_self`,
  `sieveArrayLen_isBigO`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2012_15745

@[expose] public section

/-! ### 1. Completeness of $T$ for Composite Numbers $6h \pm 1$ -/

private theorem exists_sixCoprime_of_ge_five {m : ℕ} (hm5 : 5 ≤ m) (h2 : ¬ 2 ∣ m)
    (h3 : ¬ 3 ∣ m) : ∃ h : ℕ+, m = 6 * (h : ℕ) + 1 ∨ m = 6 * (h : ℕ) - 1 := by
  rcases (by omega : m % 6 = 1 ∨ m % 6 = 5) with h1 | h5
  · exact ⟨⟨m / 6, by omega⟩, Or.inl (by change m = 6 * (m / 6) + 1; omega)⟩
  · exact ⟨⟨m / 6 + 1, Nat.succ_pos _⟩, Or.inr (by change m = 6 * (m / 6 + 1) - 1; omega)⟩

/-- Every composite natural number of the form $6h \pm 1$ ($h \in \mathbb{N}^+$) belongs to the
set $\widetilde{T}$ of entries of the $T$-matrix. -/
theorem not_prime_mem_tMatrixSet_of_six_coprime {b : ℕ} (hb : ¬ b.Prime)
    (hform : ∃ h : ℕ+, b = 6 * (h : ℕ) + 1 ∨ b = 6 * (h : ℕ) - 1) : b ∈ tMatrixSet := by
  obtain ⟨h, hb_eq⟩ := hform
  have hh1 : 1 ≤ (h : ℕ) := h.pos
  have hb5 : 5 ≤ b := by rcases hb_eq with rfl | rfl <;> omega
  have h2b : ¬ 2 ∣ b := by rcases hb_eq with rfl | rfl <;> omega
  have h3b : ¬ 3 ∣ b := by rcases hb_eq with rfl | rfl <;> omega
  obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
  have hp2 : p ≠ 2 := fun heq ↦ h2b (heq ▸ hpb)
  have hp3 : p ≠ 3 := fun heq ↦ h3b (heq ▸ hpb)
  have hp4 : p ≠ 4 := fun heq ↦ absurd (heq ▸ hp) (by decide)
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  obtain ⟨k, hk⟩ := exists_shiftedPrime_eq hp hp5
  obtain ⟨q, hpq⟩ : ∃ q, b = p * q := hpb
  have h2q : ¬ 2 ∣ q := fun hd ↦ h2b (hpq ▸ dvd_mul_of_dvd_right hd p)
  have h3q : ¬ 3 ∣ q := fun hd ↦ h3b (hpq ▸ dvd_mul_of_dvd_right hd p)
  have hq0 : q ≠ 0 := fun hz ↦ by rw [hz, mul_zero] at hpq; omega
  have hq1 : q ≠ 1 := fun ho ↦ by rw [ho, mul_one] at hpq; exact hb (hpq ▸ hp)
  have hq2 : q ≠ 2 := fun h1 ↦ h2q (h1 ▸ dvd_rfl)
  have hq3 : q ≠ 3 := fun h1 ↦ h3q (h1 ▸ dvd_rfl)
  have hq4 : q ≠ 4 := fun h1 ↦ h2q (h1 ▸ by decide)
  obtain ⟨h', hh'⟩ := exists_sixCoprime_of_ge_five (by omega) h2q h3q
  obtain ⟨n, hn⟩ := (mem_range_sixCoprimeSeq_iff q).mpr ⟨h', hh'.symm⟩
  exact ⟨k, n, by rw [tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq, hk, hn, ← hpq]⟩

/-- A natural number belongs to $\widetilde{T}$ if and only if it is composite and has the form
$6h \pm 1$ for some $h \in \mathbb{N}^+$. -/
theorem mem_tMatrixSet_iff_not_prime_six_coprime (b : ℕ) :
    b ∈ tMatrixSet ↔ ¬ b.Prime ∧ ∃ h : ℕ+, b = 6 * (h : ℕ) + 1 ∨ b = 6 * (h : ℕ) - 1 := by
  constructor
  · intro hb
    refine ⟨?_, mem_tMatrixSet_six_coprime hb⟩
    obtain ⟨k, n, rfl⟩ := (mem_tMatrixSet_iff).mp hb
    rw [tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq]
    exact Nat.not_prime_mul (by have := five_le_shiftedPrime k; omega)
      (by have := five_le_sixCoprimeSeq n; omega)
  · rintro ⟨hb1, hb2⟩
    exact not_prime_mem_tMatrixSet_of_six_coprime hb1 hb2

/-! ### 2. Space Complexity Formula $C(n)$ -/

/-- Exact array length $C(n) = \lfloor (n + 2) / 3 \rfloor - \lfloor (n \bmod 6) / 4 \rfloor +
\lfloor (n \bmod 6) / 5 \rfloor$ used by the $T$-matrix sieve for $n \ge 5$. -/
def sieveArrayLen (n : ℕ) : ℕ :=
  (n + 2) / 3 - (n % 6) / 4 + (n % 6) / 5

/-- Definitional unfolding of `sieveArrayLen`. -/
theorem sieveArrayLen_def (n : ℕ) :
    sieveArrayLen n = (n + 2) / 3 - (n % 6) / 4 + (n % 6) / 5 :=
  rfl

/-- Zero-indexed $6h \pm 1$ sequence $f(i) = 3i + \frac{3 - (-1)^i}{2}$. -/
def sixCoprimeNat (i : ℕ) : ℕ :=
  3 * i + if Even i then 1 else 2

/-- Definitional unfolding of `sixCoprimeNat`. -/
theorem sixCoprimeNat_def (i : ℕ) :
    sixCoprimeNat i = 3 * i + if Even i then 1 else 2 :=
  rfl

private theorem sixCoprimeNat_pnat (k : ℕ+) : sixCoprimeNat (k : ℕ) = sixCoprimeSeq k := rfl

private theorem five_le_sixCoprimeNat {i : ℕ} (hi : 1 ≤ i) : 5 ≤ sixCoprimeNat i :=
  five_le_sixCoprimeSeq ⟨i, hi⟩

private theorem sixCoprimeNat_strictMono : StrictMono sixCoprimeNat := by
  intro i j hij; rw [sixCoprimeNat_def, sixCoprimeNat_def]; split_ifs <;> omega

private theorem sixCoprimeNat_gap (i : ℕ) :
    sixCoprimeNat i + 2 ≤ sixCoprimeNat (i + 1) := by
  rw [sixCoprimeNat_def, sixCoprimeNat_def]
  by_cases hi : Even i
  · simp [hi, mt Nat.even_add_one.mp (not_not.mpr hi)]
  · simp [hi, Nat.even_add_one.mpr hi]; omega

private theorem sixCoprimeNat_mod_two (i : ℕ) : sixCoprimeNat i % 2 = 1 := by
  rw [sixCoprimeNat_def]
  split_ifs with hi
  · obtain ⟨m, rfl⟩ := hi; omega
  · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hi; omega

private theorem sixCoprimeNat_not_dvd_two_three {m : ℕ} (hm : 1 ≤ m) :
    ¬ 2 ∣ sixCoprimeNat m ∧ ¬ 3 ∣ sixCoprimeNat m :=
  ⟨not_two_dvd_sixCoprimeSeq ⟨m, hm⟩, not_three_dvd_sixCoprimeSeq ⟨m, hm⟩⟩

private theorem exists_sixCoprimeNat_of_ge_five {q : ℕ} (hq5 : 5 ≤ q) (h2 : ¬ 2 ∣ q)
    (h3 : ¬ 3 ∣ q) : ∃ k : ℕ, 1 ≤ k ∧ sixCoprimeNat k = q := by
  obtain ⟨h, hh⟩ := exists_sixCoprime_of_ge_five hq5 h2 h3
  obtain ⟨kp, hkp⟩ := (mem_range_sixCoprimeSeq_iff q).mpr ⟨h, hh.symm⟩
  exact ⟨(kp : ℕ), kp.pos, hkp⟩

private theorem two_le_sieveArrayLen {n : ℕ} (hn : 5 ≤ n) : 2 ≤ sieveArrayLen n := by
  obtain ⟨q, r, hn_eq, hr_lt⟩ : ∃ q r, n = 6 * q + r ∧ r < 6 :=
    ⟨n / 6, n % 6, (Nat.div_add_mod n 6).symm, Nat.mod_lt n (by decide)⟩
  rw [sieveArrayLen_def, hn_eq, show (6 * q + r) % 6 = r by omega,
    show (6 * q + r + 2) / 3 = 2 * q + (r + 2) / 3 by omega]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem sieveArrayLen_le_self {n : ℕ} (hn : 5 ≤ n) : sieveArrayLen n ≤ n := by
  obtain ⟨q, r, hn_eq, hr_lt⟩ : ∃ q r, n = 6 * q + r ∧ r < 6 :=
    ⟨n / 6, n % 6, (Nat.div_add_mod n 6).symm, Nat.mod_lt n (by decide)⟩
  rw [sieveArrayLen_def, hn_eq, show (6 * q + r) % 6 = r by omega,
    show (6 * q + r + 2) / 3 = 2 * q + (r + 2) / 3 by omega]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem sixCoprimeNat_succ_le_iff {n i : ℕ} (hn : 5 ≤ n) :
    sixCoprimeNat (i + 1) ≤ n ↔ i < sieveArrayLen n - 1 := by
  obtain ⟨q, r, hn_eq, hr_lt⟩ : ∃ q r, n = 6 * q + r ∧ r < 6 :=
    ⟨n / 6, n % 6, (Nat.div_add_mod n 6).symm, Nat.mod_lt n (by decide)⟩
  have hlen : sieveArrayLen n = 2 * q + (r + 2) / 3 - r / 4 + r / 5 := by
    rw [sieveArrayLen_def, hn_eq]
    rw [show (6 * q + r) % 6 = r by omega, show (6 * q + r + 2) / 3 = 2 * q + (r + 2) / 3 by omega]
  obtain ⟨j, b, hi_eq, hb_lt⟩ : ∃ j b, i = 2 * j + b ∧ b < 2 :=
    ⟨i / 2, i % 2, (Nat.div_add_mod i 2).symm, Nat.mod_lt i (by decide)⟩
  have hval0 : b = 0 → sixCoprimeNat (i + 1) = 6 * j + 5 := by
    rintro rfl
    have hev : ¬ Even (2 * j + 0 + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨j, by omega⟩
    rw [sixCoprimeNat_def, hi_eq]; simp [hev]; omega
  have hval1 : b = 1 → sixCoprimeNat (i + 1) = 6 * j + 7 := by
    rintro rfl
    have hev : Even (2 * j + 1 + 1) := ⟨j + 1, by omega⟩
    rw [sixCoprimeNat_def, hi_eq]; simp [hev]; omega
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · rw [hval0 rfl, hlen, hn_eq, hi_eq]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · rw [hval1 rfl, hlen, hn_eq, hi_eq]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem sixCoprimeNat_le_of_lt_sieveArrayLen {n m : ℕ} (hn : 5 ≤ n)
    (hm1 : 1 ≤ m) (hm : m < sieveArrayLen n) : sixCoprimeNat m ≤ n := by
  have heq : (m - 1) + 1 = m := Nat.sub_add_cancel hm1
  rw [← heq]
  exact (sixCoprimeNat_succ_le_iff hn).mpr (by omega)

/-- Exact cardinality formula $C(n) = 1 + |\{i < n : f(i + 1) \le n\}|$ for all $n \ge 5$. -/
theorem sieveArrayLen_eq_card_sixCoprimeSeq_add_one {n : ℕ} (hn : 5 ≤ n) :
    sieveArrayLen n =
      1 + ((Finset.range n).filter (fun i ↦ sixCoprimeSeq ⟨i + 1, Nat.succ_pos i⟩ ≤ n)).card := by
  have hfilter :
      (Finset.range n).filter (fun i ↦ sixCoprimeSeq ⟨i + 1, Nat.succ_pos i⟩ ≤ n) =
        Finset.range (sieveArrayLen n - 1) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    change (i < n ∧ sixCoprimeNat (i + 1) ≤ n) ↔ i < sieveArrayLen n - 1
    rw [sixCoprimeNat_succ_le_iff hn]
    have hle := sieveArrayLen_le_self hn
    omega
  rw [hfilter, Finset.card_range]
  have h2 := two_le_sieveArrayLen hn
  omega

/-- Exact space complexity formula $C(n) = 1 + |\{m \in [1, n] : \exists h \in \mathbb{N}^+,
m = 6h \pm 1\}|$ for all $n \ge 5$. -/
theorem sieveArrayLen_eq_card_sixCoprime_add_one {n : ℕ} (hn : 5 ≤ n) :
    sieveArrayLen n = 1 + by
      classical
      exact ((Finset.Icc 1 n).filter
        (fun m ↦ ∃ h : ℕ+, m = 6 * (h : ℕ) - 1 ∨ m = 6 * (h : ℕ) + 1)).card := by
  classical
  rw [sieveArrayLen_eq_card_sixCoprimeSeq_add_one hn]
  congr 1
  refine Finset.card_bij (fun i _ ↦ sixCoprimeSeq ⟨i + 1, Nat.succ_pos i⟩) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_Icc]
    have h5 := five_le_sixCoprimeSeq ⟨i + 1, Nat.succ_pos i⟩
    exact ⟨⟨by omega, hi.2⟩, (mem_range_sixCoprimeSeq_iff _).mp ⟨⟨i + 1, Nat.succ_pos i⟩, rfl⟩⟩
  · intro i₁ _ i₂ _ heq
    exact Nat.succ.inj (Subtype.mk.inj (sixCoprimeSeq_inj heq))
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨k, rfl⟩ := (mem_range_sixCoprimeSeq_iff m).mpr hm.2
    have hkp : (⟨(k : ℕ) - 1 + 1, Nat.succ_pos ((k : ℕ) - 1)⟩ : ℕ+) = k :=
      Subtype.ext (Nat.sub_add_cancel k.pos)
    refine ⟨(k : ℕ) - 1, ?_, hkp ▸ rfl⟩
    rw [Finset.mem_filter, Finset.mem_range, hkp]
    have hge : (k : ℕ) - 1 + 1 ≤ sixCoprimeSeq k := by rw [sixCoprimeSeq_def]; split_ifs <;> omega
    exact ⟨by omega, hm.1.2⟩

/-- The modular remainder correction $-\lfloor (n \bmod 6) / 4 \rfloor +
\lfloor (n \bmod 6) / 5 \rfloor$ takes values in $\{-1, 0\}$. -/
theorem sieveArrayLen_mod_term_mem (n : ℕ) :
    -(((n % 6) / 4 : ℕ) : ℤ) + (((n % 6) / 5 : ℕ) : ℤ) = -1 ∨
      -(((n % 6) / 4 : ℕ) : ℤ) + (((n % 6) / 5 : ℕ) : ℤ) = 0 := by
  have hmod : n % 6 < 6 := Nat.mod_lt n (by decide)
  omega

/-- Strict sublinearity $C(n) < n$ of the sieve array length for all $n \ge 5$. -/
theorem sieveArrayLen_lt_self {n : ℕ} (hn : 5 ≤ n) : sieveArrayLen n < n := by
  rw [sieveArrayLen_def]
  have hmod : n % 6 < 6 := Nat.mod_lt n (by decide)
  omega

/-- Asymptotic space complexity $C(n) = O(n)$ of the $T$-matrix sieve. -/
theorem sieveArrayLen_isBigO :
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ ↦ (sieveArrayLen n : ℝ)) (fun n : ℕ ↦ (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, (Filter.eventually_ge_atTop 5).mono fun n hn ↦ ?_⟩
  have hlt : (sieveArrayLen n : ℝ) < (n : ℝ) := by exact_mod_cast sieveArrayLen_lt_self hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  linarith

/-! ### 3. Crossed-Out Element Sequences in Step $2,k$ -/

/-- Natural-number sequence $p^2 + (f(j) - 5) p$ of crossed-out elements for primes
$p \equiv 5 \pmod 6$. -/
def stepTwoSeqJ1 (p : ℕ) (j : ℕ+) : ℕ :=
  p ^ 2 + (sixCoprimeSeq j - 5) * p

/-- Definitional unfolding of `stepTwoSeqJ1`. -/
theorem stepTwoSeqJ1_def (p : ℕ) (j : ℕ+) :
    stepTwoSeqJ1 p j = p ^ 2 + (sixCoprimeSeq j - 5) * p :=
  rfl

/-- Integer sequence $p^2 + (f(j) + (-1)^j - 4) p$ of crossed-out elements for primes
$p \equiv 1 \pmod 6$. -/
def stepTwoSeqJ2Int (p : ℕ) (j : ℕ+) : ℤ :=
  (p : ℤ) ^ 2 + ((sixCoprimeSeq j : ℤ) + (-1 : ℤ) ^ (j : ℕ) - 4) * (p : ℤ)

/-- Definitional unfolding of `stepTwoSeqJ2Int`. -/
theorem stepTwoSeqJ2Int_def (p : ℕ) (j : ℕ+) :
    stepTwoSeqJ2Int p j =
      (p : ℤ) ^ 2 + ((sixCoprimeSeq j : ℤ) + (-1 : ℤ) ^ (j : ℕ) - 4) * (p : ℤ) :=
  rfl

/-- First crossing-out step sequence $J_1(p, j) = p^2 + (f(j) - 5) p$ on $\mathbb{N}$. -/
def sieveStepJ1 (p j : ℕ) : ℕ :=
  p ^ 2 + (sixCoprimeNat j - 5) * p

/-- Definitional unfolding of `sieveStepJ1`. -/
theorem sieveStepJ1_def (p j : ℕ) :
    sieveStepJ1 p j = p ^ 2 + (sixCoprimeNat j - 5) * p :=
  rfl

/-- Second crossing-out step sequence $J_2(p, j)$ on $\mathbb{N}$. -/
def sieveStepJ2 (p j : ℕ) : ℕ :=
  p ^ 2 + (sixCoprimeNat j - if Even j then 3 else 5) * p

/-- Definitional unfolding of `sieveStepJ2`. -/
theorem sieveStepJ2_def (p j : ℕ) :
    sieveStepJ2 p j = p ^ 2 + (sixCoprimeNat j - if Even j then 3 else 5) * p :=
  rfl

private theorem sieveStepJ2_coe_int_eq_stepTwoSeqJ2Int (p : ℕ) (j : ℕ+) :
    (sieveStepJ2 p (j : ℕ) : ℤ) = stepTwoSeqJ2Int p j := by
  rw [sieveStepJ2_def, stepTwoSeqJ2Int_def, sixCoprimeNat_pnat]
  have hj5 : 5 ≤ sixCoprimeSeq j := five_le_sixCoprimeSeq j
  by_cases hj : Even (j : ℕ)
  · simp only [hj, ↓reduceIte, hj.neg_one_pow]
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast; ring
  · simp only [hj, ↓reduceIte, (Nat.not_even_iff_odd.mp hj).neg_one_pow]
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_sub hj5]
    push_cast; ring

/-- In row $k$ with $p(k) \equiv 5 \pmod 6$, the $j$-th crossed-out element equals
$a(k; \#_k(p(k)^2) + j - 1)$. -/
theorem stepTwoSeqJ1_eq_tMatrixEntry {k : ℕ+} (hk : shiftedPrime k % 6 = 5) (j : ℕ+) :
    stepTwoSeqJ1 (shiftedPrime k) j =
      tMatrixEntry k (pnatAddNat (leadingCol k) ((j : ℕ) - 1)) := by
  rw [stepTwoSeqJ1_def, tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq]
  set c : ℕ+ := leadingCol k
  have hlead : sixCoprimeSeq c = shiftedPrime k := sixCoprimeSeq_leadingCol k
  have hc_odd : ¬ Even (c : ℕ) := fun hev ↦ by
    rw [sixCoprimeSeq_def, ite_eq_left hev] at hlead; omega
  have hj5 : 5 ≤ sixCoprimeSeq j := five_le_sixCoprimeSeq j
  have hsum : shiftedPrime k + (sixCoprimeSeq j - 5) =
      sixCoprimeSeq (pnatAddNat c ((j : ℕ) - 1)) := by
    rw [← hlead, sixCoprimeSeq_def, sixCoprimeSeq_def, sixCoprimeSeq_def, pnatAddNat_val]
    have hj1 : 1 ≤ (j : ℕ) := j.pos
    obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.mp hc_odd
    by_cases hj : Even (j : ℕ)
    · obtain ⟨b, hb⟩ := even_iff_two_dvd.mp hj
      have hcomb : Even ((c : ℕ) + ((j : ℕ) - 1)) := ⟨a + b, by omega⟩
      simp only [hc_odd, hj, hcomb, ↓reduceIte]; omega
    · obtain ⟨b, hb⟩ := Nat.not_even_iff_odd.mp hj
      have hcomb : ¬ Even ((c : ℕ) + ((j : ℕ) - 1)) :=
        Nat.not_even_iff_odd.mpr ⟨a + b, by omega⟩
      simp only [hc_odd, hj, hcomb, ↓reduceIte]; omega
  calc
    shiftedPrime k ^ 2 + (sixCoprimeSeq j - 5) * shiftedPrime k
        = shiftedPrime k * (shiftedPrime k + (sixCoprimeSeq j - 5)) := by ring
    _ = shiftedPrime k * sixCoprimeSeq (pnatAddNat c ((j : ℕ) - 1)) := by rw [hsum]

/-- In row $k$ with $p(k) \equiv 1 \pmod 6$, the $j$-th crossed-out element equals
$a(k; \#_k(p(k)^2) + j - 1)$. -/
theorem stepTwoSeqJ2Int_eq_tMatrixEntry {k : ℕ+} (hk : shiftedPrime k % 6 = 1) (j : ℕ+) :
    stepTwoSeqJ2Int (shiftedPrime k) j =
      (tMatrixEntry k (pnatAddNat (leadingCol k) ((j : ℕ) - 1)) : ℤ) := by
  rw [stepTwoSeqJ2Int_def, tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq]
  set c : ℕ+ := leadingCol k
  have hlead : sixCoprimeSeq c = shiftedPrime k := sixCoprimeSeq_leadingCol k
  have hc_even : Even (c : ℕ) := by
    by_contra hodd
    rw [sixCoprimeSeq_def, ite_eq_right hodd] at hlead; omega
  have hsum : (shiftedPrime k : ℤ) + ((sixCoprimeSeq j : ℤ) + (-1 : ℤ) ^ (j : ℕ) - 4) =
      (sixCoprimeSeq (pnatAddNat c ((j : ℕ) - 1)) : ℤ) := by
    rw [← hlead, sixCoprimeSeq_def, sixCoprimeSeq_def, sixCoprimeSeq_def, pnatAddNat_val]
    have hj1 : 1 ≤ (j : ℕ) := j.pos
    obtain ⟨a, ha⟩ := even_iff_two_dvd.mp hc_even
    by_cases hj : Even (j : ℕ)
    · obtain ⟨b, hb⟩ := even_iff_two_dvd.mp hj
      have hcomb : ¬ Even ((c : ℕ) + ((j : ℕ) - 1)) :=
        Nat.not_even_iff_odd.mpr ⟨a + b - 1, by omega⟩
      simp only [hc_even, hj, hcomb, ↓reduceIte, hj.neg_one_pow]; push_cast; omega
    · obtain ⟨b, hb⟩ := Nat.not_even_iff_odd.mp hj
      have hcomb : Even ((c : ℕ) + ((j : ℕ) - 1)) := ⟨a + b, by omega⟩
      simp only [hc_even, hj, hcomb, ↓reduceIte, (Nat.not_even_iff_odd.mp hj).neg_one_pow]
      push_cast; omega
  calc
    (shiftedPrime k : ℤ) ^ 2 +
        ((sixCoprimeSeq j : ℤ) + (-1 : ℤ) ^ (j : ℕ) - 4) * (shiftedPrime k : ℤ)
        = (shiftedPrime k : ℤ) *
            ((shiftedPrime k : ℤ) + ((sixCoprimeSeq j : ℤ) + (-1 : ℤ) ^ (j : ℕ) - 4)) := by ring
    _ = (shiftedPrime k : ℤ) * (sixCoprimeSeq (pnatAddNat c ((j : ℕ) - 1)) : ℤ) := by rw [hsum]
    _ = ((shiftedPrime k * sixCoprimeSeq (pnatAddNat c ((j : ℕ) - 1)) : ℕ) : ℤ) := by
          push_cast; rfl

end

/-! ### 4. Executable Sieve Algorithm and Correctness Proof -/

private def sieveBinarySearchAux (pr : Array ℕ) (key lo hi : ℕ) : ℕ :=
  if h : lo < hi then
    if hhi : hi ≤ pr.size then
      let mid := (lo + hi) / 2
      have hmid : mid < pr.size := by omega
      let v := pr[mid]
      if v < key then sieveBinarySearchAux pr key (mid + 1) hi
      else if key < v then sieveBinarySearchAux pr key lo mid
      else mid
    else 0
  else 0
termination_by hi - lo

public section

/-- Binary search over indices `1 ≤ idx < pr.size` in the sieve array `pr`, returning `idx` if
`pr[idx] = key` and `0` if `key` does not occur in `pr[1 .. pr.size - 1]`. -/
def sieveBinarySearch (pr : Array ℕ) (key : ℕ) : ℕ :=
  sieveBinarySearchAux pr key 1 pr.size

end

private def sieveCrossOutKey (pr : Array ℕ) (key : ℕ) : Array ℕ :=
  pr.modify (sieveBinarySearch pr key) (· + 1)

private theorem sieveStepJ1_ge_self {p j : ℕ} (hp : 0 < p) (hj : 1 ≤ j) :
    j ≤ sieveStepJ1 p j := by
  rw [sieveStepJ1_def, sixCoprimeNat_def]
  have hp_sq : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp
  set d : ℕ := (3 * j + if Even j then 1 else 2) - 5
  have hmul : d ≤ d * p := Nat.le_mul_of_pos_right d hp
  rcases eq_or_lt_of_le hj with rfl | hj2
  · omega
  · have hd : j ≤ d := by dsimp only [d]; split_ifs <;> omega
    omega

private theorem sieveStepJ2_ge_self {p j : ℕ} (hp : 0 < p) (hj : 1 ≤ j) :
    j ≤ sieveStepJ2 p j := by
  rw [sieveStepJ2_def, sixCoprimeNat_def]
  have hp_sq : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp
  set d : ℕ := (3 * j + if Even j then 1 else 2) - if Even j then 3 else 5
  have hmul : d ≤ d * p := Nat.le_mul_of_pos_right d hp
  rcases eq_or_lt_of_le hj with rfl | hj2
  · omega
  · have hd : j ≤ d := by dsimp only [d]; split_ifs <;> omega
    omega

private def sieveLoopJ1 (n p j : ℕ) (pr : Array ℕ) : Array ℕ :=
  if h : 0 < p ∧ 1 ≤ j ∧ sieveStepJ1 p j ≤ n then
    have hterm : n + 1 - (j + 1) < n + 1 - j := by
      have := sieveStepJ1_ge_self h.1 h.2.1; omega
    sieveLoopJ1 n p (j + 1) (sieveCrossOutKey pr (sieveStepJ1 p j))
  else pr
termination_by n + 1 - j

private def sieveLoopJ2 (n p j : ℕ) (pr : Array ℕ) : Array ℕ :=
  if h : 0 < p ∧ 1 ≤ j ∧ sieveStepJ2 p j ≤ n then
    have hterm : n + 1 - (j + 1) < n + 1 - j := by
      have := sieveStepJ2_ge_self h.1 h.2.1; omega
    sieveLoopJ2 n p (j + 1) (sieveCrossOutKey pr (sieveStepJ2 p j))
  else pr
termination_by n + 1 - j

private theorem sieveCrossOutKey_size (pr : Array ℕ) (key : ℕ) :
    (sieveCrossOutKey pr key).size = pr.size :=
  Array.size_modify

private theorem sieveLoopJ1_size (n p j : ℕ) (pr : Array ℕ) :
    (sieveLoopJ1 n p j pr).size = pr.size := by
  fun_induction sieveLoopJ1 n p j pr with
  | case1 j pr h hterm ih => rw [ih, sieveCrossOutKey_size]
  | case2 j pr h => rfl

private theorem sieveLoopJ2_size (n p j : ℕ) (pr : Array ℕ) :
    (sieveLoopJ2 n p j pr).size = pr.size := by
  fun_induction sieveLoopJ2 n p j pr with
  | case1 j pr h hterm ih => rw [ih, sieveCrossOutKey_size]
  | case2 j pr h => rfl

private def sieveOuterStep (n p : ℕ) (pr : Array ℕ) : Array ℕ :=
  if p % 2 ≠ 0 then
    if p % 6 = 5 then sieveLoopJ1 n p 1 pr
    else if p % 6 = 1 then sieveLoopJ2 n p 1 pr
    else pr
  else pr

private theorem sieveOuterStep_size (n p : ℕ) (pr : Array ℕ) :
    (sieveOuterStep n p pr).size = pr.size := by
  dsimp only [sieveOuterStep]
  split_ifs
  · exact sieveLoopJ1_size n p 1 pr
  · exact sieveLoopJ2_size n p 1 pr
  · rfl
  · rfl

private def sieveOuterLoop (n i : ℕ) (pr : Array ℕ) : Array ℕ :=
  if hi : i < pr.size then
    if hp : pr[i] * pr[i] ≤ n then
      have hterm : (sieveOuterStep n pr[i] pr).size - (i + 1) < pr.size - i := by
        rw [sieveOuterStep_size]; omega
      sieveOuterLoop n (i + 1) (sieveOuterStep n pr[i] pr)
    else pr
  else pr
termination_by pr.size - i

private def sieveCollectOdd (pr : Array ℕ) (i : ℕ) : List ℕ :=
  if hi : i < pr.size then
    if pr[i] % 2 ≠ 0 then pr[i] :: sieveCollectOdd pr (i + 1)
    else sieveCollectOdd pr (i + 1)
  else []
termination_by pr.size - i

private def sieveInitArray (n : ℕ) : Array ℕ :=
  Array.ofFn fun idx : Fin (sieveArrayLen n) ↦
    if idx.1 = 0 then 0 else sixCoprimeNat idx.1

public section

/-- Executable $T$-matrix prime sieve returning all prime numbers less than or equal to `n` in
strictly increasing order. -/
def tMatrixSieve (n : ℕ) : List ℕ :=
  if n ≤ 1 then []
  else if n = 2 then [2]
  else if n ≤ 4 then [2, 3]
  else
    let pr := sieveOuterLoop n 1 (sieveInitArray n)
    2 :: 3 :: sieveCollectOdd pr 1

end

private def SieveArrayInv (n : ℕ) (pr : Array ℕ) : Prop :=
  pr.size = sieveArrayLen n ∧
    ∀ i (hi : i < pr.size), 1 ≤ i →
      pr[i] = sixCoprimeNat i ∨ pr[i] = sixCoprimeNat i + 1

private theorem sieveArrayInv_get_eq_of_odd {n m : ℕ} {pr : Array ℕ} (hinv : SieveArrayInv n pr)
    (hm : m < pr.size) (hm1 : 1 ≤ m) (hodd : pr[m] % 2 ≠ 0) : pr[m] = sixCoprimeNat m := by
  have hmod := sixCoprimeNat_mod_two m
  rcases hinv.2 m hm hm1 with h1 | h2
  · exact h1
  · omega

private theorem sieveInitArray_inv (n : ℕ) : SieveArrayInv n (sieveInitArray n) := by
  refine ⟨Array.size_ofFn, fun i hi hi1 ↦ ?_⟩
  have hget : (sieveInitArray n)[i] = if i = 0 then 0 else sixCoprimeNat i :=
    Array.getElem_ofFn hi
  have hne : i ≠ 0 := by omega
  simp [hget, hne]

private theorem sieveArrayInv_strictMono {n : ℕ} {pr : Array ℕ} (hinv : SieveArrayInv n pr) :
    ∀ i j (hi : i < pr.size) (hj : j < pr.size), 1 ≤ i → i < j → pr[i] < pr[j] := by
  intro i j hi hj hi1 hij
  have hpi := hinv.2 i hi hi1
  have hpj := hinv.2 j hj (by omega)
  have hmono : sixCoprimeNat (i + 1) ≤ sixCoprimeNat j :=
    sixCoprimeNat_strictMono.monotone (by omega)
  have hgap := sixCoprimeNat_gap i
  rcases hpi with hpi | hpi <;> rcases hpj with hpj | hpj <;> omega

private theorem sieveBinarySearchAux_spec (pr : Array ℕ) (key lo hi : ℕ)
    (hmono : ∀ i j (hi' : i < pr.size) (hj' : j < pr.size), 1 ≤ i → i < j → pr[i] < pr[j])
    (hlo1 : 1 ≤ lo) (hhi : hi ≤ pr.size)
    (hloc : ∀ idx (hidx : idx < pr.size), 1 ≤ idx → pr[idx] = key → lo ≤ idx ∧ idx < hi) :
    ((∃ idx, ∃ hidx : idx < pr.size, 1 ≤ idx ∧ pr[idx] = key) →
      ∃ hres : sieveBinarySearchAux pr key lo hi < pr.size,
        1 ≤ sieveBinarySearchAux pr key lo hi ∧
        pr[sieveBinarySearchAux pr key lo hi] = key) ∧
    ((∀ idx (hidx : idx < pr.size), 1 ≤ idx → pr[idx] ≠ key) →
      sieveBinarySearchAux pr key lo hi = 0) := by
  fun_induction sieveBinarySearchAux pr key lo hi with
  | case1 lo hi hlt hhi' mid hmid v hlt_v ih =>
    have hloc' : ∀ idx (hidx : idx < pr.size), 1 ≤ idx → pr[idx] = key →
        mid + 1 ≤ idx ∧ idx < hi := by
      intro idx hidx hidx1 hkey
      obtain ⟨h1, h2⟩ := hloc idx hidx hidx1 hkey
      refine ⟨?_, h2⟩
      by_contra! hle
      rcases eq_or_lt_of_le (by omega : idx ≤ mid) with rfl | hlt_idx
      · exact hlt_v.ne hkey
      · have hlt_pr := hmono idx mid hidx hmid hidx1 hlt_idx; omega
    exact ih (by omega) hhi' hloc'
  | case2 lo hi hlt hhi' mid hmid v hge_v hgt_v ih =>
    have hloc' : ∀ idx (hidx : idx < pr.size), 1 ≤ idx → pr[idx] = key →
        lo ≤ idx ∧ idx < mid := by
      intro idx hidx hidx1 hkey
      obtain ⟨h1, h2⟩ := hloc idx hidx hidx1 hkey
      refine ⟨h1, ?_⟩
      by_contra! hge
      rcases eq_or_lt_of_le hge with rfl | hlt_idx
      · exact hgt_v.ne hkey.symm
      · have hlt_pr := hmono mid idx hmid hidx (by omega) hlt_idx; omega
    exact ih hlo1 (by omega) hloc'
  | case3 lo hi hlt hhi' mid hmid v hge_v hle_v =>
    have heq : pr[mid] = key := by omega
    refine ⟨fun _ ↦ ⟨hmid, by omega, heq⟩, fun hnone ↦ absurd heq (hnone mid hmid (by omega))⟩
  | case4 lo hi hlt hhi' => exact absurd hhi hhi'
  | case5 lo hi hge =>
    refine ⟨?_, fun _ ↦ rfl⟩
    rintro ⟨idx, hidx, hidx1, hkey⟩
    obtain ⟨h1, h2⟩ := hloc idx hidx hidx1 hkey
    omega

private theorem sieveBinarySearch_spec {n : ℕ} {pr : Array ℕ} (hinv : SieveArrayInv n pr)
    (key : ℕ) :
    ((∃ idx, ∃ hidx : idx < pr.size, 1 ≤ idx ∧ pr[idx] = key) →
      ∃ hres : sieveBinarySearch pr key < pr.size,
        1 ≤ sieveBinarySearch pr key ∧ pr[sieveBinarySearch pr key] = key) ∧
    ((∀ idx (hidx : idx < pr.size), 1 ≤ idx → pr[idx] ≠ key) →
      sieveBinarySearch pr key = 0) :=
  sieveBinarySearchAux_spec pr key 1 pr.size (sieveArrayInv_strictMono hinv) le_rfl le_rfl
    fun _ hidx hidx1 _ ↦ ⟨hidx1, hidx⟩

private theorem sieveCrossOutKey_spec {n : ℕ} {pr : Array ℕ} (hinv : SieveArrayInv n pr)
    {key : ℕ} (hkey : key % 2 = 1) :
    SieveArrayInv n (sieveCrossOutKey pr key) ∧
      ∀ m (hm : m < (sieveCrossOutKey pr key).size), 1 ≤ m →
        ((sieveCrossOutKey pr key)[m] = sixCoprimeNat m + 1 ↔
          pr[m]'(by rw [sieveCrossOutKey_size] at hm; exact hm) = sixCoprimeNat m + 1 ∨
            sixCoprimeNat m = key) := by
  have hsize : (sieveCrossOutKey pr key).size = pr.size := sieveCrossOutKey_size pr key
  obtain ⟨hfound, hnotfound⟩ := sieveBinarySearch_spec hinv key
  by_cases hex : ∃ idx, ∃ hidx : idx < pr.size, 1 ≤ idx ∧ pr[idx] = key
  · obtain ⟨hres, hres1, hres_eq⟩ := hfound hex
    set res : ℕ := sieveBinarySearch pr key
    have hres_eq' : pr[res] = key := hres_eq
    have hpr_res : pr[res] = sixCoprimeNat res :=
      sieveArrayInv_get_eq_of_odd hinv hres hres1 (by omega)
    have hres_key : sixCoprimeNat res = key := hpr_res.symm.trans hres_eq'
    have hget : ∀ m (hm : m < pr.size),
        (sieveCrossOutKey pr key)[m]'(by rw [hsize]; exact hm) =
          if res = m then pr[m] + 1 else pr[m] := by
      intro m hm; simp only [sieveCrossOutKey, res, Array.getElem_modify]
    refine ⟨⟨hsize.trans hinv.1, fun m hm hm1 ↦ ?_⟩, fun m hm hm1 ↦ ?_⟩
    · have hm' : m < pr.size := by rw [hsize] at hm; exact hm
      rw [hget m hm']
      split_ifs with heq
      · subst heq; exact Or.inr (by omega)
      · exact hinv.2 m hm' hm1
    · have hm' : m < pr.size := by rw [hsize] at hm; exact hm
      rw [hget m hm']
      split_ifs with heq
      · subst heq; simp [hpr_res, hres_key]
      · rcases hinv.2 m hm' hm1 with hm_eq | hm_eq
        · have hne_key : sixCoprimeNat m ≠ key := by
            intro hmk
            rcases Nat.lt_or_gt_of_ne (Ne.symm heq) with hlt | hgt
            · have hlt_pr := sieveArrayInv_strictMono hinv m res hm' hres hm1 hlt
              rw [hm_eq, hpr_res, hres_key, hmk] at hlt_pr
              exact lt_irrefl key hlt_pr
            · have hlt_pr := sieveArrayInv_strictMono hinv res m hres hm' hres1 hgt
              rw [hm_eq, hpr_res, hres_key, hmk] at hlt_pr
              exact lt_irrefl key hlt_pr
          simp [hm_eq, hne_key]
        · simp [hm_eq]
  · push Not at hex
    have hzero : sieveBinarySearch pr key = 0 := hnotfound hex
    have hget : ∀ m (hm : m < pr.size), 1 ≤ m →
        (sieveCrossOutKey pr key)[m]'(by rw [hsize]; exact hm) = pr[m] := by
      intro m hm hm1
      have hne0 : (0 : ℕ) ≠ m := by omega
      simp only [sieveCrossOutKey, hzero, Array.getElem_modify, hne0, ↓reduceIte]
    refine ⟨⟨hsize.trans hinv.1, fun m hm hm1 ↦ ?_⟩, fun m hm hm1 ↦ ?_⟩
    · have hm' : m < pr.size := by rw [hsize] at hm; exact hm
      rw [hget m hm' hm1]; exact hinv.2 m hm' hm1
    · have hm' : m < pr.size := by rw [hsize] at hm; exact hm
      rw [hget m hm' hm1]
      refine ⟨Or.inl, ?_⟩
      rintro (h1 | hmk)
      · exact h1
      · rcases hinv.2 m hm' hm1 with hm_eq | hm_eq
        · exact absurd (hm_eq.trans hmk) (hex m hm' hm1)
        · exact hm_eq

private theorem sieveStepJ1_mod_two {p j : ℕ} (hp : p % 2 = 1) (hj : 1 ≤ j) :
    sieveStepJ1 p j % 2 = 1 := by
  rw [sieveStepJ1_def]
  have h5 : 5 ≤ sixCoprimeNat j := five_le_sixCoprimeNat hj
  have hmod := sixCoprimeNat_mod_two j
  obtain ⟨a, ha⟩ := Nat.even_iff.mpr (by omega : (sixCoprimeNat j - 5) % 2 = 0)
  obtain ⟨b, hb⟩ : ∃ b, p = 2 * b + 1 := ⟨p / 2, by omega⟩
  have heq : p ^ 2 + (sixCoprimeNat j - 5) * p =
      2 * (2 * b ^ 2 + 2 * b + a * (2 * b + 1)) + 1 := by rw [ha, hb]; ring
  omega

private theorem sieveStepJ2_mod_two {p j : ℕ} (hp : p % 2 = 1) (hj : 1 ≤ j) :
    sieveStepJ2 p j % 2 = 1 := by
  rw [sieveStepJ2_def]
  have hdiff_even : (sixCoprimeNat j - if Even j then 3 else 5) % 2 = 0 := by
    rw [sixCoprimeNat_def]
    split_ifs with hev
    · obtain ⟨a, rfl⟩ := hev; omega
    · obtain ⟨a, rfl⟩ := Nat.not_even_iff_odd.mp hev; omega
  obtain ⟨a, ha⟩ := Nat.even_iff.mpr hdiff_even
  obtain ⟨b, hb⟩ : ∃ b, p = 2 * b + 1 := ⟨p / 2, by omega⟩
  have heq : p ^ 2 + (sixCoprimeNat j - if Even j then 3 else 5) * p =
      2 * (2 * b ^ 2 + 2 * b + a * (2 * b + 1)) + 1 := by rw [ha, hb]; ring
  omega

private theorem sieveStepJ1_mono {p : ℕ} {j₁ j₂ : ℕ} (hj1 : 1 ≤ j₁) (hj12 : j₁ ≤ j₂) :
    sieveStepJ1 p j₁ ≤ sieveStepJ1 p j₂ := by
  rw [sieveStepJ1_def, sieveStepJ1_def]
  have h5 : 5 ≤ sixCoprimeNat j₁ := five_le_sixCoprimeNat hj1
  have hle : sixCoprimeNat j₁ ≤ sixCoprimeNat j₂ := sixCoprimeNat_strictMono.monotone hj12
  have hdiff : sixCoprimeNat j₁ - 5 ≤ sixCoprimeNat j₂ - 5 := by omega
  gcongr

private theorem sieveStepJ2_mono {p : ℕ} {j₁ j₂ : ℕ} (hj12 : j₁ ≤ j₂) :
    sieveStepJ2 p j₁ ≤ sieveStepJ2 p j₂ := by
  rcases eq_or_lt_of_le hj12 with rfl | hlt
  · exact le_rfl
  · rw [sieveStepJ2_def, sieveStepJ2_def]
    have hle : sixCoprimeNat j₁ - (if Even j₁ then 3 else 5) ≤
        sixCoprimeNat j₂ - (if Even j₂ then 3 else 5) := by
      rw [sixCoprimeNat_def, sixCoprimeNat_def]; split_ifs <;> omega
    gcongr

private theorem sieveLoopJ1_spec {n p j : ℕ} {pr : Array ℕ} (hinv : SieveArrayInv n pr)
    (hp_pos : 0 < p) (hp_odd : p % 2 = 1) (hj1 : 1 ≤ j) :
    SieveArrayInv n (sieveLoopJ1 n p j pr) ∧
      ∀ m (hm : m < (sieveLoopJ1 n p j pr).size), 1 ≤ m →
        ((sieveLoopJ1 n p j pr)[m] = sixCoprimeNat m + 1 ↔
          pr[m]'(by rw [sieveLoopJ1_size] at hm; exact hm) = sixCoprimeNat m + 1 ∨
            ∃ j', j ≤ j' ∧ sieveStepJ1 p j' ≤ n ∧ sieveStepJ1 p j' = sixCoprimeNat m) := by
  fun_induction sieveLoopJ1 n p j pr with
  | case1 j pr h hterm ih =>
    have hloop : sieveLoopJ1 n p j pr =
        sieveLoopJ1 n p (j + 1) (sieveCrossOutKey pr (sieveStepJ1 p j)) := by
      rw [sieveLoopJ1, dite_eq_left h]
    simp only [hloop]
    obtain ⟨hinv1, hstep1⟩ := sieveCrossOutKey_spec hinv (sieveStepJ1_mod_two hp_odd h.2.1)
    obtain ⟨hinv2, hstep2⟩ := ih hinv1 (by omega)
    refine ⟨hinv2, fun m hm hm1 ↦ ?_⟩
    have hm1' : m < (sieveCrossOutKey pr (sieveStepJ1 p j)).size := by
      rw [sieveLoopJ1_size] at hm; exact hm
    rw [hstep2 m hm hm1, hstep1 m hm1' hm1]
    constructor
    · rintro ((hpr | heq) | ⟨j', hj', hle, heq⟩)
      · exact Or.inl hpr
      · exact Or.inr ⟨j, le_rfl, h.2.2, heq.symm⟩
      · exact Or.inr ⟨j', by omega, hle, heq⟩
    · rintro (hpr | ⟨j', hj', hle, heq⟩)
      · exact Or.inl (Or.inl hpr)
      · rcases eq_or_lt_of_le hj' with rfl | hlt
        · exact Or.inl (Or.inr heq.symm)
        · exact Or.inr ⟨j', hlt, hle, heq⟩
  | case2 j pr h =>
    have hloop : sieveLoopJ1 n p j pr = pr := by rw [sieveLoopJ1, dite_eq_right h]
    simp only [hloop]
    refine ⟨hinv, fun m hm hm1 ↦ ?_⟩
    have hnot : ¬ ∃ j', j ≤ j' ∧ sieveStepJ1 p j' ≤ n ∧ sieveStepJ1 p j' = sixCoprimeNat m := by
      rintro ⟨j', hj', hle, _⟩; exact h ⟨hp_pos, hj1, (sieveStepJ1_mono hj1 hj').trans hle⟩
    simp [hnot]

private theorem sieveLoopJ2_spec {n p j : ℕ} {pr : Array ℕ} (hinv : SieveArrayInv n pr)
    (hp_pos : 0 < p) (hp_odd : p % 2 = 1) (hj1 : 1 ≤ j) :
    SieveArrayInv n (sieveLoopJ2 n p j pr) ∧
      ∀ m (hm : m < (sieveLoopJ2 n p j pr).size), 1 ≤ m →
        ((sieveLoopJ2 n p j pr)[m] = sixCoprimeNat m + 1 ↔
          pr[m]'(by rw [sieveLoopJ2_size] at hm; exact hm) = sixCoprimeNat m + 1 ∨
            ∃ j', j ≤ j' ∧ sieveStepJ2 p j' ≤ n ∧ sieveStepJ2 p j' = sixCoprimeNat m) := by
  fun_induction sieveLoopJ2 n p j pr with
  | case1 j pr h hterm ih =>
    have hloop : sieveLoopJ2 n p j pr =
        sieveLoopJ2 n p (j + 1) (sieveCrossOutKey pr (sieveStepJ2 p j)) := by
      rw [sieveLoopJ2, dite_eq_left h]
    simp only [hloop]
    obtain ⟨hinv1, hstep1⟩ := sieveCrossOutKey_spec hinv (sieveStepJ2_mod_two hp_odd h.2.1)
    obtain ⟨hinv2, hstep2⟩ := ih hinv1 (by omega)
    refine ⟨hinv2, fun m hm hm1 ↦ ?_⟩
    have hm1' : m < (sieveCrossOutKey pr (sieveStepJ2 p j)).size := by
      rw [sieveLoopJ2_size] at hm; exact hm
    rw [hstep2 m hm hm1, hstep1 m hm1' hm1]
    constructor
    · rintro ((hpr | heq) | ⟨j', hj', hle, heq⟩)
      · exact Or.inl hpr
      · exact Or.inr ⟨j, le_rfl, h.2.2, heq.symm⟩
      · exact Or.inr ⟨j', by omega, hle, heq⟩
    · rintro (hpr | ⟨j', hj', hle, heq⟩)
      · exact Or.inl (Or.inl hpr)
      · rcases eq_or_lt_of_le hj' with rfl | hlt
        · exact Or.inl (Or.inr heq.symm)
        · exact Or.inr ⟨j', hlt, hle, heq⟩
  | case2 j pr h =>
    have hloop : sieveLoopJ2 n p j pr = pr := by rw [sieveLoopJ2, dite_eq_right h]
    simp only [hloop]
    refine ⟨hinv, fun m hm hm1 ↦ ?_⟩
    have hnot : ¬ ∃ j', j ≤ j' ∧ sieveStepJ2 p j' ≤ n ∧ sieveStepJ2 p j' = sixCoprimeNat m := by
      rintro ⟨j', hj', hle, _⟩; exact h ⟨hp_pos, hj1, (sieveStepJ2_mono hj').trans hle⟩
    simp [hnot]

private theorem exists_sieveStep_eq_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (stepFn : ℕ → ℕ → ℕ)
    (hstep_entry : ∀ (k : ℕ+) (j : ℕ+), shiftedPrime k = p →
      stepFn (shiftedPrime k) (j : ℕ) =
        tMatrixEntry k (pnatAddNat (leadingCol k) ((j : ℕ) - 1)))
    (x : ℕ) :
    (∃ j : ℕ, 1 ≤ j ∧ stepFn p j = x) ↔ (p ^ 2 ≤ x ∧ p ∣ x ∧ ¬ 2 ∣ x ∧ ¬ 3 ∣ x) := by
  obtain ⟨k, rfl⟩ := exists_shiftedPrime_eq hp hp5
  have h2p : ¬ 2 ∣ shiftedPrime k := fun hd ↦ by
    rcases (Nat.dvd_prime hp).mp hd with h1 | h2 <;> omega
  have h3p : ¬ 3 ∣ shiftedPrime k := fun hd ↦ by
    rcases (Nat.dvd_prime hp).mp hd with h1 | h3 <;> omega
  constructor
  · rintro ⟨j, hj1, rfl⟩
    let jp : ℕ+ := ⟨j, hj1⟩
    rw [show j = (jp : ℕ) from rfl, hstep_entry k jp rfl]
    set r : ℕ+ := pnatAddNat (leadingCol k) ((jp : ℕ) - 1)
    have hle_col : leadingCol k ≤ r := by
      change (leadingCol k : ℕ) ≤ (leadingCol k : ℕ) + ((jp : ℕ) - 1); omega
    have hsq_le : shiftedPrime k ^ 2 ≤ tMatrixEntry k r := by
      rw [← tMatrixEntry_leadingCol k]; exact (tMatrixEntry_strictMono_right k).monotone hle_col
    rw [tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq] at hsq_le ⊢
    exact ⟨hsq_le, dvd_mul_right _ _,
      Nat.prime_two.dvd_mul.not.mpr (not_or.mpr ⟨h2p, not_two_dvd_sixCoprimeSeq r⟩),
      Nat.prime_three.dvd_mul.not.mpr (not_or.mpr ⟨h3p, not_three_dvd_sixCoprimeSeq r⟩)⟩
  · rintro ⟨hsq_le, ⟨q, rfl⟩, h2x, h3x⟩
    have hpq : shiftedPrime k ≤ q := by
      rw [sq] at hsq_le; exact Nat.le_of_mul_le_mul_left hsq_le hp.pos
    have h2q : ¬ 2 ∣ q := fun hd ↦ h2x (dvd_mul_of_dvd_right hd _)
    have h3q : ¬ 3 ∣ q := fun hd ↦ h3x (dvd_mul_of_dvd_right hd _)
    obtain ⟨h', hh'⟩ := exists_sixCoprime_of_ge_five (le_trans hp5 hpq) h2q h3q
    obtain ⟨r, hr⟩ := (mem_range_sixCoprimeSeq_iff q).mpr ⟨h', hh'.symm⟩
    have hcol_le : leadingCol k ≤ r := by
      apply sixCoprimeSeq_strictMono.le_iff_le.mp
      rw [sixCoprimeSeq_leadingCol, hr]; exact hpq
    let jp : ℕ+ := ⟨(r : ℕ) - (leadingCol k : ℕ) + 1, Nat.succ_pos _⟩
    have hr_eq : pnatAddNat (leadingCol k) ((jp : ℕ) - 1) = r := by
      apply PNat.eq
      change (leadingCol k : ℕ) + ((r : ℕ) - (leadingCol k : ℕ) + 1 - 1) = (r : ℕ)
      have : (leadingCol k : ℕ) ≤ (r : ℕ) := hcol_le; omega
    refine ⟨(jp : ℕ), jp.pos, ?_⟩
    rw [hstep_entry k jp rfl, hr_eq, tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq, hr]

private theorem exists_sieveStepJ1_eq_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hmod : p % 6 = 5) (x : ℕ) :
    (∃ j : ℕ, 1 ≤ j ∧ sieveStepJ1 p j = x) ↔ (p ^ 2 ≤ x ∧ p ∣ x ∧ ¬ 2 ∣ x ∧ ¬ 3 ∣ x) :=
  exists_sieveStep_eq_iff hp hp5 sieveStepJ1
    (fun _ j hk ↦ stepTwoSeqJ1_eq_tMatrixEntry (hk ▸ hmod) j) x

private theorem exists_sieveStepJ2_eq_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hmod : p % 6 = 1) (x : ℕ) :
    (∃ j : ℕ, 1 ≤ j ∧ sieveStepJ2 p j = x) ↔ (p ^ 2 ≤ x ∧ p ∣ x ∧ ¬ 2 ∣ x ∧ ¬ 3 ∣ x) :=
  exists_sieveStep_eq_iff hp hp5 sieveStepJ2 (fun k j hk ↦ by
    have hint := sieveStepJ2_coe_int_eq_stepTwoSeqJ2Int (shiftedPrime k) j
    rw [stepTwoSeqJ2Int_eq_tMatrixEntry (hk ▸ hmod) j] at hint
    exact Int.ofNat.inj hint) x

private def SieveOuterInv (n i : ℕ) (pr : Array ℕ) : Prop :=
  SieveArrayInv n pr ∧ 1 ≤ i ∧
    ∀ m (hm : m < pr.size), 1 ≤ m →
      (pr[m] = sixCoprimeNat m + 1 ↔
        ∃ k, 1 ≤ k ∧ k < i ∧ (sixCoprimeNat k).Prime ∧
          sixCoprimeNat k ^ 2 ≤ sixCoprimeNat m ∧ sixCoprimeNat k ∣ sixCoprimeNat m)

private theorem sieveOuterInv_init (n : ℕ) : SieveOuterInv n 1 (sieveInitArray n) := by
  refine ⟨sieveInitArray_inv n, le_rfl, fun m hm _ ↦ ?_⟩
  have hget : (sieveInitArray n)[m] = if m = 0 then 0 else sixCoprimeNat m :=
    Array.getElem_ofFn hm
  have hne : (sieveInitArray n)[m] ≠ sixCoprimeNat m + 1 := by rw [hget]; split_ifs <;> omega
  simp [hne]

private theorem sixCoprimeNat_composite_witness {m : ℕ} (hm1 : 1 ≤ m)
    (hnot : ¬ (sixCoprimeNat m).Prime) :
    ∃ k, 1 ≤ k ∧ (sixCoprimeNat k).Prime ∧
      sixCoprimeNat k ^ 2 ≤ sixCoprimeNat m ∧ sixCoprimeNat k ∣ sixCoprimeNat m := by
  have hm5 : 5 ≤ sixCoprimeNat m := five_le_sixCoprimeNat hm1
  set q : ℕ := (sixCoprimeNat m).minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega : sixCoprimeNat m ≠ 1)
  have hq_sq : q ^ 2 ≤ sixCoprimeNat m := Nat.minFac_sq_le_self (by omega) hnot
  have hq_dvd : q ∣ sixCoprimeNat m := Nat.minFac_dvd (sixCoprimeNat m)
  obtain ⟨h2m, h3m⟩ := sixCoprimeNat_not_dvd_two_three hm1
  have h2q : ¬ 2 ∣ q := fun hd ↦ h2m (hd.trans hq_dvd)
  have h3q : ¬ 3 ∣ q := fun hd ↦ h3m (hd.trans hq_dvd)
  have hq2 : q ≠ 2 := fun h1 ↦ h2q (h1 ▸ dvd_rfl)
  have hq3 : q ≠ 3 := fun h1 ↦ h3q (h1 ▸ dvd_rfl)
  have hq4 : q ≠ 4 := fun h1 ↦ absurd (h1 ▸ hq_prime) (by decide)
  have hq5 : 5 ≤ q := by have := hq_prime.two_le; omega
  obtain ⟨k, hk1, hk_eq⟩ := exists_sixCoprimeNat_of_ge_five hq5 h2q h3q
  rw [← hk_eq] at hq_prime hq_sq hq_dvd
  exact ⟨k, hk1, hq_prime, hq_sq, hq_dvd⟩

private theorem sixCoprimeNat_prime_no_sq_dvd {m k : ℕ} (hk1 : 1 ≤ k)
    (hp : (sixCoprimeNat m).Prime) :
    ¬ (sixCoprimeNat k ^ 2 ≤ sixCoprimeNat m ∧ sixCoprimeNat k ∣ sixCoprimeNat m) := by
  rintro ⟨hsq, hdvd⟩
  have hk5 : 5 ≤ sixCoprimeNat k := five_le_sixCoprimeNat hk1
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | heq
  · omega
  · nlinarith

private theorem sieveOuterInv_of_prime_step {n i : ℕ} {pr pr' : Array ℕ}
    (hinv : SieveOuterInv n i pr) (hsize : pr'.size = pr.size)
    (hp_prime : (sixCoprimeNat i).Prime) (hinv' : SieveArrayInv n pr')
    (hstep : ∀ m (hm : m < pr'.size), 1 ≤ m →
      (pr'[m] = sixCoprimeNat m + 1 ↔
        pr[m]'(hsize ▸ hm) = sixCoprimeNat m + 1 ∨
          (sixCoprimeNat i ^ 2 ≤ sixCoprimeNat m ∧ sixCoprimeNat i ∣ sixCoprimeNat m))) :
    SieveOuterInv n (i + 1) pr' := by
  refine ⟨hinv', by omega, fun m hm hm1 ↦ ?_⟩
  rw [hstep m hm hm1, hinv.2.2 m (hsize ▸ hm) hm1]
  constructor
  · rintro (⟨k, hk1, hki, hkp, hksq, hkdvd⟩ | ⟨hisq, hidvd⟩)
    · exact ⟨k, hk1, by omega, hkp, hksq, hkdvd⟩
    · exact ⟨i, hinv.2.1, Nat.lt_succ_self i, hp_prime, hisq, hidvd⟩
  · rintro ⟨k, hk1, hki, hkp, hksq, hkdvd⟩
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hki) with rfl | hlt
    · exact Or.inr ⟨hksq, hkdvd⟩
    · exact Or.inl ⟨k, hk1, hlt, hkp, hksq, hkdvd⟩

private theorem sieveOuterInv_prime_of_odd {n i : ℕ} {pr : Array ℕ}
    (hinv : SieveOuterInv n i pr) (hi : i < pr.size) (hodd : pr[i] % 2 ≠ 0) :
    pr[i] = sixCoprimeNat i ∧ (sixCoprimeNat i).Prime := by
  have hp_eq := sieveArrayInv_get_eq_of_odd hinv.1 hi hinv.2.1 hodd
  refine ⟨hp_eq, ?_⟩
  by_contra hnot
  obtain ⟨k, hk1, hkp, hksq, hkdvd⟩ := sixCoprimeNat_composite_witness hinv.2.1 hnot
  have hk5 := five_le_sixCoprimeNat hk1
  have hki := sixCoprimeNat_strictMono.lt_iff_lt.mp
    (by nlinarith : sixCoprimeNat k < sixCoprimeNat i)
  have hcross := (hinv.2.2 i hi hinv.2.1).mpr ⟨k, hk1, hki, hkp, hksq, hkdvd⟩
  omega

private theorem sieveOuterStep_bridge {n p m : ℕ} (hm1 : 1 ≤ m)
    (hm_le : sixCoprimeNat m ≤ n) (stepFn : ℕ → ℕ → ℕ)
    (hstep_iff : ∀ x, (∃ j : ℕ, 1 ≤ j ∧ stepFn p j = x) ↔
      (p ^ 2 ≤ x ∧ p ∣ x ∧ ¬ 2 ∣ x ∧ ¬ 3 ∣ x)) :
    (∃ j', 1 ≤ j' ∧ stepFn p j' ≤ n ∧ stepFn p j' = sixCoprimeNat m) ↔
      (p ^ 2 ≤ sixCoprimeNat m ∧ p ∣ sixCoprimeNat m) := by
  obtain ⟨h2m, h3m⟩ := sixCoprimeNat_not_dvd_two_three hm1
  constructor
  · rintro ⟨j', hj', _, heq⟩; exact ⟨(hstep_iff _).mp ⟨j', hj', heq⟩ |>.1,
      (hstep_iff _).mp ⟨j', hj', heq⟩ |>.2.1⟩
  · rintro ⟨hsq, hdvd⟩
    obtain ⟨j', hj', heq⟩ := (hstep_iff _).mpr ⟨hsq, hdvd, h2m, h3m⟩
    exact ⟨j', hj', heq ▸ hm_le, heq⟩

private theorem sieveOuterStep_inv {n i : ℕ} {pr : Array ℕ} (hn : 5 ≤ n)
    (hinv : SieveOuterInv n i pr) (hi : i < pr.size) :
    SieveOuterInv n (i + 1) (sieveOuterStep n pr[i] pr) := by
  dsimp only [sieveOuterStep]
  split_ifs with hodd hmod5 hmod1
  · obtain ⟨hp_eq, hp_prime⟩ := sieveOuterInv_prime_of_odd hinv hi hodd
    have hp5 := five_le_sixCoprimeNat hinv.2.1
    have hmod5' : sixCoprimeNat i % 6 = 5 := hp_eq ▸ hmod5
    generalize pr[i] = p at *; subst hp_eq
    obtain ⟨hinv1, hloop1⟩ := sieveLoopJ1_spec hinv.1 hp_prime.pos (sixCoprimeNat_mod_two i) le_rfl
    refine sieveOuterInv_of_prime_step hinv (sieveLoopJ1_size n (sixCoprimeNat i) 1 pr)
      hp_prime hinv1 fun m hm hm1 ↦ ?_
    have hm_le := sixCoprimeNat_le_of_lt_sieveArrayLen hn hm1
      (hinv.1.1 ▸ sieveLoopJ1_size n (sixCoprimeNat i) 1 pr ▸ hm)
    rw [hloop1 m hm hm1, sieveOuterStep_bridge hm1 hm_le sieveStepJ1
      (exists_sieveStepJ1_eq_iff hp_prime hp5 hmod5')]
  · obtain ⟨hp_eq, hp_prime⟩ := sieveOuterInv_prime_of_odd hinv hi hodd
    have hp5 := five_le_sixCoprimeNat hinv.2.1
    have hmod1' : sixCoprimeNat i % 6 = 1 := hp_eq ▸ hmod1
    generalize pr[i] = p at *; subst hp_eq
    obtain ⟨hinv1, hloop1⟩ := sieveLoopJ2_spec hinv.1 hp_prime.pos (sixCoprimeNat_mod_two i) le_rfl
    refine sieveOuterInv_of_prime_step hinv (sieveLoopJ2_size n (sixCoprimeNat i) 1 pr)
      hp_prime hinv1 fun m hm hm1 ↦ ?_
    have hm_le := sixCoprimeNat_le_of_lt_sieveArrayLen hn hm1
      (hinv.1.1 ▸ sieveLoopJ2_size n (sixCoprimeNat i) 1 pr ▸ hm)
    rw [hloop1 m hm hm1, sieveOuterStep_bridge hm1 hm_le sieveStepJ2
      (exists_sieveStepJ2_eq_iff hp_prime hp5 hmod1')]
  · exfalso
    have hp_eq := sieveArrayInv_get_eq_of_odd hinv.1 hi hinv.2.1 hodd
    obtain ⟨h2i, h3i⟩ := sixCoprimeNat_not_dvd_two_three hinv.2.1
    rw [hp_eq] at hodd hmod5 hmod1; omega
  · have hnot_prime : ¬ (sixCoprimeNat i).Prime := by
      intro hprime
      rcases hinv.1.2 i hi hinv.2.1 with h1 | h2
      · apply hodd; rw [h1, sixCoprimeNat_mod_two]; decide
      · obtain ⟨k, hk1, _, _, hksq, hkdvd⟩ := (hinv.2.2 i hi hinv.2.1).mp h2
        exact sixCoprimeNat_prime_no_sq_dvd hk1 hprime ⟨hksq, hkdvd⟩
    refine ⟨hinv.1, by omega, fun m hm hm1 ↦ ?_⟩
    rw [hinv.2.2 m hm hm1]
    constructor
    · rintro ⟨k, hk1, hki, hkp, hksq, hkdvd⟩; exact ⟨k, hk1, by omega, hkp, hksq, hkdvd⟩
    · rintro ⟨k, hk1, hki, hkp, hksq, hkdvd⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hki) with rfl | hlt
      · exact absurd hkp hnot_prime
      · exact ⟨k, hk1, hlt, hkp, hksq, hkdvd⟩

private theorem sieveOuterInv_finish {n i : ℕ} {pr : Array ℕ} (hinv : SieveOuterInv n i pr)
    (hdone : ∀ m k, 1 ≤ m → m < pr.size → 1 ≤ k → (sixCoprimeNat k).Prime →
      sixCoprimeNat k ^ 2 ≤ sixCoprimeNat m → k < i) :
    SieveArrayInv n pr ∧ ∀ m (hm : m < pr.size), 1 ≤ m →
      (pr[m] % 2 ≠ 0 ↔ (sixCoprimeNat m).Prime) := by
  refine ⟨hinv.1, fun m hm hm1 ↦ ?_⟩
  have hmod_m := sixCoprimeNat_mod_two m
  constructor
  · intro hodd
    by_contra hnotp
    obtain ⟨k, hk1, hkp, hksq, hkdvd⟩ := sixCoprimeNat_composite_witness hm1 hnotp
    have hki := hdone m k hm1 hm hk1 hkp hksq
    have hcross := (hinv.2.2 m hm hm1).mpr ⟨k, hk1, hki, hkp, hksq, hkdvd⟩
    omega
  · intro hprime
    rcases hinv.1.2 m hm hm1 with h1 | h2
    · omega
    · obtain ⟨k, hk1, _, _, hksq, hkdvd⟩ := (hinv.2.2 m hm hm1).mp h2
      exact absurd ⟨hksq, hkdvd⟩ (sixCoprimeNat_prime_no_sq_dvd hk1 hprime)

private theorem sieveOuterLoop_spec (n i : ℕ) (pr : Array ℕ) (hn : 5 ≤ n)
    (hinv : SieveOuterInv n i pr) :
    SieveArrayInv n (sieveOuterLoop n i pr) ∧
      ∀ m (hm : m < (sieveOuterLoop n i pr).size), 1 ≤ m →
        ((sieveOuterLoop n i pr)[m] % 2 ≠ 0 ↔ (sixCoprimeNat m).Prime) := by
  fun_induction sieveOuterLoop n i pr with
  | case1 i pr hi hp hterm ih => exact ih (sieveOuterStep_inv hn hinv hi)
  | case2 i pr hi hp =>
    refine sieveOuterInv_finish hinv fun m k hm1 hm hk1 hkp hksq ↦ ?_
    have hm_le := sixCoprimeNat_le_of_lt_sieveArrayLen hn hm1 (hinv.1.1 ▸ hm)
    by_contra! hik
    rcases eq_or_lt_of_le hik with hik_eq | hlt_ik
    · subst hik_eq
      have hpr_i : pr[i] = sixCoprimeNat i := by
        rcases hinv.1.2 i hi hk1 with h1 | h2
        · exact h1
        · obtain ⟨k', hk'1, _, _, hk'sq, hk'dvd⟩ := (hinv.2.2 i hi hk1).mp h2
          exact absurd ⟨hk'sq, hk'dvd⟩ (sixCoprimeNat_prime_no_sq_dvd hk'1 hkp)
      exact hp (by rw [hpr_i, ← sq]; exact hksq.trans hm_le)
    · have hgap := sixCoprimeNat_gap i
      have hmono := sixCoprimeNat_strictMono.monotone (by omega : i + 1 ≤ k)
      have hpri_le : pr[i] ≤ sixCoprimeNat i + 1 := by
        rcases hinv.1.2 i hi hinv.2.1 with h1 | h2 <;> omega
      have hlt_k : pr[i] < sixCoprimeNat k := by omega
      have hsq_lt : pr[i] * pr[i] < sixCoprimeNat k ^ 2 := by nlinarith
      exact hp (by omega)
  | case3 i pr hi =>
    refine sieveOuterInv_finish hinv fun m k _ hm hk1 _ hksq ↦ ?_
    have hk5 : 5 ≤ sixCoprimeNat k := five_le_sixCoprimeNat hk1
    have hkm : k < m := sixCoprimeNat_strictMono.lt_iff_lt.mp (by nlinarith)
    omega

private theorem mem_sieveCollectOdd_iff (pr : Array ℕ) (i q : ℕ) :
    q ∈ sieveCollectOdd pr i ↔
      ∃ m, ∃ hm : m < pr.size, i ≤ m ∧ pr[m] % 2 ≠ 0 ∧ pr[m] = q := by
  fun_induction sieveCollectOdd pr i with
  | case1 i hi hodd ih =>
    rw [List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨m, hm, him, hm_odd, rfl⟩)
      · exact ⟨i, hi, le_rfl, hodd, rfl⟩
      · exact ⟨m, hm, by omega, hm_odd, rfl⟩
    · rintro ⟨m, hm, him, hm_odd, rfl⟩
      rcases eq_or_lt_of_le him with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨m, hm, hlt, hm_odd, rfl⟩
  | case2 i hi heven ih =>
    rw [ih]
    constructor
    · rintro ⟨m, hm, him, hm_odd, rfl⟩; exact ⟨m, hm, by omega, hm_odd, rfl⟩
    · rintro ⟨m, hm, him, hm_odd, rfl⟩
      rcases eq_or_lt_of_le him with rfl | hlt
      · exact absurd hm_odd heven
      · exact ⟨m, hm, hlt, hm_odd, rfl⟩
  | case3 i hi =>
    simp only [List.not_mem_nil, false_iff, not_exists]
    intro m hm h; omega

private theorem sieveCollectOdd_pairwise_lt {n : ℕ} {pr : Array ℕ} (hinv : SieveArrayInv n pr)
    (i : ℕ) (hi1 : 1 ≤ i) :
    (sieveCollectOdd pr i).Pairwise (· < ·) := by
  fun_induction sieveCollectOdd pr i with
  | case1 i hi hodd ih =>
    refine List.pairwise_cons.mpr ⟨fun q hq ↦ ?_, ih (by omega)⟩
    rw [mem_sieveCollectOdd_iff] at hq
    obtain ⟨m, hm, him, _, rfl⟩ := hq
    exact sieveArrayInv_strictMono hinv i m hi hm hi1 him
  | case2 i hi heven ih => exact ih (by omega)
  | case3 i hi => exact List.Pairwise.nil

@[expose] public section

/-- Correctness of `tMatrixSieve`: for every $n \ge 5$, `tMatrixSieve n` contains precisely the
prime numbers $q \le n$. -/
theorem mem_tMatrixSieve_iff {n : ℕ} (hn : 5 ≤ n) (q : ℕ) :
    q ∈ tMatrixSieve n ↔ q.Prime ∧ q ≤ n := by
  have hn1 : ¬ (n ≤ 1) := by omega
  have hn2 : n ≠ 2 := by omega
  have hn4 : ¬ (n ≤ 4) := by omega
  rw [tMatrixSieve, ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn4]
  dsimp only
  set pr := sieveOuterLoop n 1 (sieveInitArray n)
  obtain ⟨hinv, hprime_iff⟩ := sieveOuterLoop_spec n 1 (sieveInitArray n) hn (sieveOuterInv_init n)
  rw [List.mem_cons, List.mem_cons, mem_sieveCollectOdd_iff]
  constructor
  · rintro (rfl | rfl | ⟨m, hm, hm1, hm_odd, rfl⟩)
    · exact ⟨Nat.prime_two, by omega⟩
    · exact ⟨Nat.prime_three, by omega⟩
    · rw [sieveArrayInv_get_eq_of_odd hinv hm hm1 hm_odd]
      exact ⟨(hprime_iff m hm hm1).mp hm_odd,
        sixCoprimeNat_le_of_lt_sieveArrayLen hn hm1 (hinv.1 ▸ hm)⟩
  · rintro ⟨hq_prime, hq_le⟩
    rcases eq_or_ne q 2 with rfl | hq2
    · exact Or.inl rfl
    · rcases eq_or_ne q 3 with rfl | hq3
      · exact Or.inr (Or.inl rfl)
      · refine Or.inr (Or.inr ?_)
        have hq4 : q ≠ 4 := fun h1 ↦ absurd (h1 ▸ hq_prime) (by decide)
        have hq5 : 5 ≤ q := by have := hq_prime.two_le; omega
        have h2q : ¬ 2 ∣ q := fun hd ↦ by
          rcases (Nat.dvd_prime hq_prime).mp hd with h1 | h2 <;> omega
        have h3q : ¬ 3 ∣ q := fun hd ↦ by
          rcases (Nat.dvd_prime hq_prime).mp hd with h1 | h3 <;> omega
        obtain ⟨k, hk1, hkp_eq⟩ := exists_sixCoprimeNat_of_ge_five hq5 h2q h3q
        have hkp_lt : k < pr.size := by
          rw [hinv.1]
          have hsub_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
          have hlt_sub : k - 1 < sieveArrayLen n - 1 :=
            (sixCoprimeNat_succ_le_iff hn).mp (by rw [hsub_eq, hkp_eq]; exact hq_le)
          omega
        have hm_odd : pr[k] % 2 ≠ 0 := (hprime_iff k hkp_lt hk1).mpr (hkp_eq ▸ hq_prime)
        exact ⟨k, hkp_lt, hk1, hm_odd,
          (sieveArrayInv_get_eq_of_odd hinv hkp_lt hk1 hm_odd).trans hkp_eq⟩

/-- Strict sortedness: for every $n \in \mathbb{N}$, the output list `tMatrixSieve n` is strictly
increasing. -/
theorem tMatrixSieve_pairwise_lt (n : ℕ) : (tMatrixSieve n).Pairwise (· < ·) := by
  by_cases hn1 : n ≤ 1
  · rw [tMatrixSieve, ite_eq_left hn1]; exact List.Pairwise.nil
  · by_cases hn2 : n = 2
    · rw [tMatrixSieve, ite_eq_right hn1, ite_eq_left hn2]; exact List.pairwise_singleton _ _
    · by_cases hn4 : n ≤ 4
      · rw [tMatrixSieve, ite_eq_right hn1, ite_eq_right hn2, ite_eq_left hn4]; decide
      · have hn5 : 5 ≤ n := by omega
        rw [tMatrixSieve, ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn4]
        dsimp only
        set pr := sieveOuterLoop n 1 (sieveInitArray n)
        obtain ⟨hinv, _⟩ := sieveOuterLoop_spec n 1 (sieveInitArray n) hn5 (sieveOuterInv_init n)
        have htail : (sieveCollectOdd pr 1).Pairwise (· < ·) :=
          sieveCollectOdd_pairwise_lt hinv 1 le_rfl
        have h3 : ∀ q ∈ sieveCollectOdd pr 1, 3 < q := by
          intro q hq
          rw [mem_sieveCollectOdd_iff] at hq
          obtain ⟨m, hm, hm1, hm_odd, rfl⟩ := hq
          have h5 : 5 ≤ pr[m] := by
            rw [sieveArrayInv_get_eq_of_odd hinv hm hm1 hm_odd]
            exact five_le_sixCoprimeNat hm1
          omega
        refine List.pairwise_cons.mpr ⟨fun q hq ↦ ?_, List.pairwise_cons.mpr ⟨h3, htail⟩⟩
        rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · omega
        · have := h3 q hq; omega

/-! ### 5. Mertens Formula and Asymptotic Time Complexity -/

/-- Explicit Mertens second formula $\left|\sum_{p \le x} \frac{1}{p} - M - \ln \ln x\right| \le
\frac{15}{\ln x}$ for all real $x > 2$. -/
theorem mertens_second_formula_explicit {x : ℝ} (hx : 2 < x) :
    |EulerProduct.mertensSecondSum x - EulerProduct.meisselMertensConstant -
      Real.log (Real.log x)| ≤ 15 / Real.log x := by
  simpa [sub_right_comm] using
    EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hx.le

/-- Asymptotic Mertens second formula $\sum_{p \le x} \frac{1}{p} - M - \ln \ln x =
O\!\left(\frac{1}{\ln x}\right)$ as $x \to \infty$. -/
theorem mertens_second_formula_isBigO :
    Asymptotics.IsBigO Filter.atTop
      (fun x : ℝ ↦ EulerProduct.mertensSecondSum x - EulerProduct.meisselMertensConstant -
        Real.log (Real.log x))
      (fun x : ℝ ↦ 1 / Real.log x) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨15, (Filter.eventually_ge_atTop (3 : ℝ)).mono fun x hx ↦ ?_⟩
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  have hexp := mertens_second_formula_explicit (by linarith : 2 < x)
  linarith [show 15 * (1 / Real.log x) = 15 / Real.log x by ring]

/-- Euler–Mascheroni series identity $M = \gamma + \sum_{p \in \mathbb{P}}
\left(\ln\left(1 - \frac{1}{p}\right) + \frac{1}{p}\right)$ for the Meissel–Mertens constant. -/
theorem meisselMertens_eulerMascheroni_series :
    EulerProduct.meisselMertensConstant = Real.eulerMascheroniConstant +
      ∑' p : Nat.Primes, (Real.log (1 - ((p : ℕ) : ℝ)⁻¹) + ((p : ℕ) : ℝ)⁻¹) :=
  EulerProduct.meisselMertensConstant_eq_eulerMascheroni_add_tsum

/-- Total number $\tilde{m}_k(n)$ of entries in row $k$ of the $T$-matrix that are at most $n$. -/
noncomputable def rowEntriesUpTo (k : ℕ+) (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun r ↦ tMatrixEntry k ⟨r + 1, Nat.succ_pos r⟩ ≤ n)).card

/-- Definitional unfolding of `rowEntriesUpTo`. -/
theorem rowEntriesUpTo_def (k : ℕ+) (n : ℕ) :
    rowEntriesUpTo k n =
      ((Finset.range n).filter (fun r ↦ tMatrixEntry k ⟨r + 1, Nat.succ_pos r⟩ ≤ n)).card :=
  rfl

/-- Number $\Delta_k = \#_k(p(k)^2) - 1$ of entries strictly preceding the leading element in row
$k$ of the $T$-matrix. -/
noncomputable def leadingOffset (k : ℕ+) : ℕ :=
  (leadingCol k : ℕ) - 1

/-- Definitional unfolding of `leadingOffset`. -/
theorem leadingOffset_def (k : ℕ+) : leadingOffset k = (leadingCol k : ℕ) - 1 :=
  rfl

/-- Number $m_k(n) = \tilde{m}_k(n) - \Delta_k$ of composite elements crossed out in Step $2,k$ of
the sieve up to $n$. -/
noncomputable def crossedOutCount (k : ℕ+) (n : ℕ) : ℕ :=
  rowEntriesUpTo k n - leadingOffset k

/-- Definitional unfolding of `crossedOutCount`. -/
theorem crossedOutCount_def (k : ℕ+) (n : ℕ) :
    crossedOutCount k n = rowEntriesUpTo k n - leadingOffset k :=
  rfl

private theorem mem_range_filter_card_of_antitone {P : ℕ → Prop} [DecidablePred P]
    (hanti : ∀ a b, a ≤ b → P b → P a) {n k : ℕ}
    (hk : k < ((Finset.range n).filter P).card) : P k := by
  by_contra hnk
  have hsub : (Finset.range n).filter P ⊆ Finset.range k := by
    intro m hm; rw [Finset.mem_filter] at hm; rw [Finset.mem_range]
    by_contra! hkm; exact hnk (hanti k m hkm hm.2)
  have hcard := Finset.card_le_card hsub; rw [Finset.card_range] at hcard; omega

private theorem le_rowEntriesUpTo_iff {k : ℕ+} {n : ℕ} (r : ℕ+) :
    (r : ℕ) ≤ rowEntriesUpTo k n ↔ tMatrixEntry k r ≤ n := by
  rw [rowEntriesUpTo_def]
  constructor
  · intro hr
    have hlt : (r : ℕ) - 1 <
        ((Finset.range n).filter (fun x ↦ tMatrixEntry k ⟨x + 1, Nat.succ_pos x⟩ ≤ n)).card := by
      have := r.pos; omega
    have hanti : ∀ a b : ℕ, a ≤ b →
        tMatrixEntry k ⟨b + 1, Nat.succ_pos b⟩ ≤ n →
        tMatrixEntry k ⟨a + 1, Nat.succ_pos a⟩ ≤ n := fun a b hab hb ↦
      ((tMatrixEntry_strictMono_right k).monotone (Subtype.mk_le_mk.mpr (by omega))).trans hb
    have hr_eq : (⟨(r : ℕ) - 1 + 1, Nat.succ_pos ((r : ℕ) - 1)⟩ : ℕ+) = r :=
      Subtype.ext (Nat.sub_add_cancel r.pos)
    simpa [hr_eq] using mem_range_filter_card_of_antitone hanti hlt
  · intro ht
    have hsub : Finset.range (r : ℕ) ⊆
        (Finset.range n).filter (fun x ↦ tMatrixEntry k ⟨x + 1, Nat.succ_pos x⟩ ≤ n) := by
      intro x hx; rw [Finset.mem_range] at hx; rw [Finset.mem_filter, Finset.mem_range]
      let xp : ℕ+ := ⟨x + 1, Nat.succ_pos x⟩
      have htx : tMatrixEntry k xp ≤ n :=
        ((tMatrixEntry_strictMono_right k).monotone (Subtype.mk_le_mk.mpr hx)).trans ht
      have hx_le_entry : x + 1 ≤ tMatrixEntry k xp := by
        rw [tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq]
        have hp5 := five_le_shiftedPrime k
        have hf : x + 1 ≤ sixCoprimeSeq xp := by
          rw [sixCoprimeSeq_def]
          change x + 1 ≤ 3 * (x + 1) + if Even (x + 1) then 1 else 2
          split_ifs <;> omega
        nlinarith
      exact ⟨by omega, htx⟩
    simpa using Finset.card_le_card hsub

/-- Whenever $p(k)^2 \le n$, the leading offset satisfies $\Delta_k \le \tilde{m}_k(n)$. -/
theorem leadingOffset_le_rowEntriesUpTo {k : ℕ+} {n : ℕ} (hk : shiftedPrime k ^ 2 ≤ n) :
    leadingOffset k ≤ rowEntriesUpTo k n := by
  rw [leadingOffset_def]
  have hle : (leadingCol k : ℕ) ≤ rowEntriesUpTo k n :=
    (le_rowEntriesUpTo_iff (leadingCol k)).mpr (by rw [tMatrixEntry_leadingCol]; exact hk)
  omega

/-- Strict upper bound $\tilde{m}_k(n) < \frac{n}{3 p(k)}$ for all $k \in \mathbb{N}^+$ and
$n > 0$. -/
theorem rowEntriesUpTo_lt {k : ℕ+} {n : ℕ} (hn : 0 < n) :
    (rowEntriesUpTo k n : ℝ) < (n : ℝ) / (3 * (shiftedPrime k : ℝ)) := by
  have hp5 := five_le_shiftedPrime k
  have hp_pos : (0 : ℝ) < (shiftedPrime k : ℝ) := by exact_mod_cast (by omega : 0 < shiftedPrime k)
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * (shiftedPrime k : ℝ))]
  rcases Nat.eq_zero_or_pos (rowEntriesUpTo k n) with hzero | hpos
  · rw [hzero, Nat.cast_zero, zero_mul]; exact_mod_cast hn
  · let mp : ℕ+ := ⟨rowEntriesUpTo k n, hpos⟩
    have hle : tMatrixEntry k mp ≤ n := (le_rowEntriesUpTo_iff mp).mp le_rfl
    rw [tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq] at hle
    have hcop : 3 * rowEntriesUpTo k n + 1 ≤ sixCoprimeSeq mp := by
      rw [sixCoprimeSeq_def]
      change 3 * rowEntriesUpTo k n + 1 ≤
        3 * rowEntriesUpTo k n + if Even (rowEntriesUpTo k n) then 1 else 2
      split_ifs <;> omega
    have hmulR : (shiftedPrime k : ℝ) * (3 * (rowEntriesUpTo k n : ℝ) + 1) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left (shiftedPrime k) hcop).trans hle
    linarith

private theorem three_lt_log_twentyFive : (3 : ℝ) < Real.log 25 := by
  have hexp3 : Real.exp 3 < 25 := by
    have h1 : Real.exp 1 < 28 / 10 := by linarith [Real.exp_one_lt_d9]
    have h2 : (Real.exp 1) ^ 3 < (28 / 10 : ℝ) ^ 3 := by gcongr
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    linarith
  rw [← Real.log_exp 3]; exact Real.log_lt_log (Real.exp_pos 3) hexp3

private theorem one_lt_log_log_of_twentyFive_le {x : ℝ} (hx : 25 ≤ x) :
    1 < Real.log (Real.log x) := by
  have hlog25 : (3 : ℝ) < Real.log x :=
    lt_of_lt_of_le three_lt_log_twentyFive (Real.log_le_log (by norm_num) hx)
  have hexp1 : Real.exp 1 < Real.log x := by linarith [Real.exp_one_lt_d9]
  rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hexp1

/-- Aggregate number of crossed-out composites satisfies
$\sum_{k=1}^{\pi_{M_T}(n)} m_k(n) = O(n \ln \ln n)$. -/
theorem sum_crossedOutCount_isBigO :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ ∑ k ∈ Finset.range (leadingCounting n),
        (crossedOutCount ⟨k + 1, Nat.succ_pos k⟩ n : ℝ))
      (fun n : ℕ ↦ (n : ℝ) * Real.log (Real.log n)) := by
  classical
  rw [Asymptotics.isBigO_iff]
  refine ⟨(|EulerProduct.meisselMertensConstant| + 16) / 3,
    (Filter.eventually_ge_atTop 25).mono fun n hn ↦ ?_⟩
  have hnR : (25 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hloglog : 1 < Real.log (Real.log (n : ℝ)) := one_lt_log_log_of_twentyFive_le hnR
  have hrhs_nn : 0 ≤ (n : ℝ) * Real.log (Real.log (n : ℝ)) := by positivity
  have hlhs_nn : 0 ≤ ∑ k ∈ Finset.range (leadingCounting (n : ℝ)),
      (crossedOutCount ⟨k + 1, Nat.succ_pos k⟩ n : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  rw [Real.norm_of_nonneg hlhs_nn, Real.norm_of_nonneg hrhs_nn]
  have hanti : ∀ a b : ℕ, a ≤ b →
      shiftedPrime ⟨b + 1, Nat.succ_pos b⟩ ^ 2 ≤ n →
      shiftedPrime ⟨a + 1, Nat.succ_pos a⟩ ^ 2 ≤ n := fun a b hab hb ↦ by
    have hp_le := shiftedPrime_strictMono.monotone (Subtype.mk_le_mk.mpr (by omega) :
      (⟨a + 1, Nat.succ_pos a⟩ : ℕ+) ≤ ⟨b + 1, Nat.succ_pos b⟩)
    nlinarith
  have hsum_le :
      (∑ k ∈ Finset.range (leadingCounting (n : ℝ)),
        (crossedOutCount ⟨k + 1, Nat.succ_pos k⟩ n : ℝ)) ≤
        ((n : ℝ) / 3) * EulerProduct.mertensSecondSum (Real.sqrt (n : ℝ)) := by
    calc
      (∑ k ∈ Finset.range (leadingCounting (n : ℝ)),
          (crossedOutCount ⟨k + 1, Nat.succ_pos k⟩ n : ℝ))
          ≤ ∑ k ∈ Finset.range (leadingCounting (n : ℝ)),
              (rowEntriesUpTo ⟨k + 1, Nat.succ_pos k⟩ n : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ by
              exact_mod_cast Nat.sub_le (rowEntriesUpTo ⟨k + 1, Nat.succ_pos k⟩ n)
                (leadingOffset ⟨k + 1, Nat.succ_pos k⟩)
      _ ≤ ∑ k ∈ Finset.range (leadingCounting (n : ℝ)),
            (n : ℝ) / (3 * (shiftedPrime ⟨k + 1, Nat.succ_pos k⟩ : ℝ)) :=
            Finset.sum_le_sum fun k _ ↦ (rowEntriesUpTo_lt (by omega : 0 < n)).le
      _ = ((n : ℝ) / 3) * ∑ k ∈ Finset.range (leadingCounting (n : ℝ)),
            1 / (shiftedPrime ⟨k + 1, Nat.succ_pos k⟩ : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
      _ ≤ ((n : ℝ) / 3) * EulerProduct.mertensSecondSum (Real.sqrt (n : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [EulerProduct.mertensSecondSum_eq]
            let g : ℕ → ℕ := fun k ↦ shiftedPrime ⟨k + 1, Nat.succ_pos k⟩
            have hinj : Set.InjOn g (Finset.range (leadingCounting (n : ℝ))) := fun k₁ _ k₂ _ h ↦
              Nat.succ.inj (Subtype.mk.inj (shiftedPrime_inj h))
            have himg : (Finset.range (leadingCounting (n : ℝ))).image g ⊆
                Nat.primesLE ⌊Real.sqrt (n : ℝ)⌋₊ := by
              intro p hp; rw [Finset.mem_image] at hp; obtain ⟨k, hk, rfl⟩ := hp
              rw [Finset.mem_range, leadingCounting_eq_count_shiftedPrime, Nat.floor_natCast] at hk
              have hsq : ((shiftedPrime ⟨k + 1, Nat.succ_pos k⟩ : ℝ) ^ 2) ≤ (n : ℝ) := by
                exact_mod_cast mem_range_filter_card_of_antitone hanti hk
              exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (Real.le_sqrt_of_sq_le hsq),
                shiftedPrime_prime ⟨k + 1, Nat.succ_pos k⟩⟩
            have hsum_eq :
                ∑ p ∈ (Finset.range (leadingCounting (n : ℝ))).image g, (1 : ℝ) / (p : ℝ) =
                ∑ k ∈ Finset.range (leadingCounting (n : ℝ)),
                  (1 : ℝ) / (shiftedPrime ⟨k + 1, Nat.succ_pos k⟩ : ℝ) := Finset.sum_image hinj
            rw [← hsum_eq]
            exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity
  have hsqrt5 : (5 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [show (5 : ℝ) = Real.sqrt 25 by
      rw [show (25 : ℝ) = (5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hnR
  have hmertens := mertens_second_formula_explicit (by linarith : (2 : ℝ) < Real.sqrt (n : ℝ))
  have hlog_sqrt_gt1 : 1 < Real.log (Real.sqrt (n : ℝ)) := by
    have hexp1 : Real.exp 1 < Real.sqrt (n : ℝ) := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hexp1
  have hdiv_le15 : 15 / Real.log (Real.sqrt (n : ℝ)) ≤ 15 :=
    div_le_self (by norm_num) hlog_sqrt_gt1.le
  have hsqrt_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hloglog_le : Real.log (Real.log (Real.sqrt (n : ℝ))) ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log (by linarith) (Real.log_le_log (by linarith) hsqrt_le_n)
  have hmertens_upper :
      EulerProduct.mertensSecondSum (Real.sqrt (n : ℝ)) ≤
        (|EulerProduct.meisselMertensConstant| + 16) * Real.log (Real.log (n : ℝ)) := by
    have habs := (abs_le.mp hmertens).2
    have hM_le : EulerProduct.meisselMertensConstant ≤
        |EulerProduct.meisselMertensConstant| * Real.log (Real.log (n : ℝ)) :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hloglog.le)
    have h15_le : 15 / Real.log (Real.sqrt (n : ℝ)) ≤
        15 * Real.log (Real.log (n : ℝ)) := by linarith
    linarith
  exact hsum_le.trans
    ((mul_le_mul_of_nonneg_left hmertens_upper (by positivity)).trans_eq (by ring))

/-- Total asymptotic work count $\sum_{k=1}^{\pi_{M_T}(n)} (m_k(n) + \log_2 C(n))$ of the
$T$-matrix sieve algorithm. -/
noncomputable def sieveWorkCount (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (leadingCounting n),
    ((crossedOutCount ⟨k + 1, Nat.succ_pos k⟩ n : ℝ) + Real.logb 2 (sieveArrayLen n))

/-- Definitional unfolding of `sieveWorkCount`. -/
theorem sieveWorkCount_def (n : ℕ) :
    sieveWorkCount n = ∑ k ∈ Finset.range (leadingCounting n),
      ((crossedOutCount ⟨k + 1, Nat.succ_pos k⟩ n : ℝ) + Real.logb 2 (sieveArrayLen n)) :=
  rfl

/-- Asymptotic time complexity $O(n \ln \ln n)$ of the $T$-matrix prime sieve algorithm. -/
theorem sieveWorkCount_isBigO :
    Asymptotics.IsBigO Filter.atTop sieveWorkCount
      (fun n : ℕ ↦ (n : ℝ) * Real.log (Real.log n)) := by
  have hsplit : sieveWorkCount =
      (fun n : ℕ ↦ ∑ k ∈ Finset.range (leadingCounting n),
        (crossedOutCount ⟨k + 1, Nat.succ_pos k⟩ n : ℝ)) +
      (fun n : ℕ ↦ (leadingCounting n : ℝ) * Real.logb 2 (sieveArrayLen n)) := by
    ext n; simp [sieveWorkCount_def, Finset.sum_add_distrib]
  rw [hsplit]
  refine sum_crossedOutCount_isBigO.add ?_
  rw [Asymptotics.isBigO_iff]
  refine ⟨3 / Real.log 2, (Filter.eventually_ge_atTop 289).mono fun n hn ↦ ?_⟩
  have hn5 : 5 ≤ n := by omega
  have hnR : (289 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlen2 : (2 : ℝ) ≤ (sieveArrayLen n : ℝ) := by exact_mod_cast two_le_sieveArrayLen hn5
  have hlen_lt : (sieveArrayLen n : ℝ) < (n : ℝ) := by exact_mod_cast sieveArrayLen_lt_self hn5
  have hlogb_nn : 0 ≤ Real.logb 2 (sieveArrayLen n) :=
    div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le
  have hlogb_le : Real.logb 2 (sieveArrayLen n) ≤ Real.log (n : ℝ) / Real.log 2 :=
    div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hlen_lt.le) hlog2_pos.le
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlead_le : (leadingCounting (n : ℝ) : ℝ) ≤ 3 * (Real.sqrt (n : ℝ) / Real.log (n : ℝ)) := by
    linarith [(leadingCounting_explicit_bounds hnR).2]
  have hloglog : 1 < Real.log (Real.log (n : ℝ)) := one_lt_log_log_of_twentyFive_le (by linarith)
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlogb_nn),
    Real.norm_of_nonneg (by positivity)]
  have hprod_le : (leadingCounting (n : ℝ) : ℝ) * Real.logb 2 (sieveArrayLen n) ≤
      (3 / Real.log 2) * Real.sqrt (n : ℝ) := by
    calc
      (leadingCounting (n : ℝ) : ℝ) * Real.logb 2 (sieveArrayLen n)
          ≤ (3 * (Real.sqrt (n : ℝ) / Real.log (n : ℝ))) * (Real.log (n : ℝ) / Real.log 2) :=
            mul_le_mul hlead_le hlogb_le hlogb_nn (by positivity)
      _ = (3 / Real.log 2) * Real.sqrt (n : ℝ) := by field_simp [hlog_pos.ne', hlog2_pos.ne']
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) * Real.log (Real.log (n : ℝ)) :=
    (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩).trans
      (le_mul_of_one_le_right (by positivity) hloglog.le)
  exact hprod_le.trans (mul_le_mul_of_nonneg_left hsqrt_le (by positivity))

/-- Range characterization of crossed-out entries in row $k$: whenever $p(k)^2 \le n$, an entry
$a(k; r)$ satisfies $p(k)^2 \le a(k; r) \le n$ if and only if $r = \#_k(p(k)^2) + j - 1$ for some
$1 \le j \le m_k(n)$. -/
theorem crossedOut_range_eq_Icc {k : ℕ+} {n : ℕ} (hk : shiftedPrime k ^ 2 ≤ n) (r : ℕ+) :
    (shiftedPrime k ^ 2 ≤ tMatrixEntry k r ∧ tMatrixEntry k r ≤ n) ↔
      ∃ j : ℕ+, (j : ℕ) ≤ crossedOutCount k n ∧
        r = pnatAddNat (leadingCol k) ((j : ℕ) - 1) := by
  have hoff := leadingOffset_le_rowEntriesUpTo hk
  rw [crossedOutCount_def, leadingOffset_def]
  have hcol1 : 1 ≤ (leadingCol k : ℕ) := (leadingCol k).pos
  constructor
  · rintro ⟨hsq, hle⟩
    have hcol_r : (leadingCol k : ℕ) ≤ (r : ℕ) :=
      (tMatrixEntry_strictMono_right k).le_iff_le.mp (by rwa [tMatrixEntry_leadingCol])
    have hr_le : (r : ℕ) ≤ rowEntriesUpTo k n := (le_rowEntriesUpTo_iff r).mpr hle
    refine ⟨⟨(r : ℕ) - (leadingCol k : ℕ) + 1, Nat.succ_pos _⟩, ?_, PNat.eq ?_⟩
    · change (r : ℕ) - (leadingCol k : ℕ) + 1 ≤ rowEntriesUpTo k n - ((leadingCol k : ℕ) - 1); omega
    · change (r : ℕ) = (leadingCol k : ℕ) + ((r : ℕ) - (leadingCol k : ℕ) + 1 - 1); omega
  · rintro ⟨j, hj, rfl⟩
    have hcol_le : leadingCol k ≤ pnatAddNat (leadingCol k) ((j : ℕ) - 1) := by
      change (leadingCol k : ℕ) ≤ (leadingCol k : ℕ) + ((j : ℕ) - 1); omega
    refine ⟨?_, (le_rowEntriesUpTo_iff _).mp ?_⟩
    · rw [← tMatrixEntry_leadingCol k]; exact (tMatrixEntry_strictMono_right k).monotone hcol_le
    · change (leadingCol k : ℕ) + ((j : ℕ) - 1) ≤ rowEntriesUpTo k n
      have hj1 : 1 ≤ (j : ℕ) := j.pos
      have hj_le : (j : ℕ) ≤ rowEntriesUpTo k n - ((leadingCol k : ℕ) - 1) := hj
      omega

end

end Papers.arxiv_2012_15745
