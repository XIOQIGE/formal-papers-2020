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

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2012_15745.Matrix

import Mathlib.Basic.Countable.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Properties and Submatrices of the $T$-Matrix

Formalization of Section 3 and Section 4 (through Theorem 4.12 and its Comment) of Ilshat Garipov's
preprint *"About one matrix of composite numbers and her applications"* (`arXiv:2012.15745v1`),
proved under standard Lean axioms.

## Main declarations

- **Support properties and theorems (Section 3)**:
  `prime_gt_three_six_coprime`, `infinite_primes_six_mul_add_one`,
  `infinite_primes_six_mul_sub_one`, `infinite_primes`, `infinite_diff_finite`,
  `countable_infinite_diff_finite`, `countable_iUnion_of_countable`,
  `countable_infinite_iUnion`, `countable_biUnion_finite`,
  `countable_infinite_biUnion_finite`, `countable_subset_of_countable`,
  `countable_union_of_countable`, `countable_infinite_union_of_countable`,
  `unique_prime_factorization`.
- **Leading positions, row positions, and column classification**:
  `mem_tMatrixSet_six_coprime`, `existsUnique_leading_in_row`, `leadingCol`, `leadingCol_spec`,
  `leadingCol_eq_of_isLeadingAt`, `sixCoprimeSeq_leadingCol`, `tMatrixEntry_leadingCol`,
  `leadingCol_strictMono`, `two_le_leadingCol_of_one_lt`, `rowPosInRow`, `rowPosInRow_def`,
  `tMatrixEntry_rowPosInRow`, `rowPosInRow_tMatrixEntry`, `rowPosInRow_shiftedPrime_sq`,
  `isLeadingAt_iff_corner_eq`, `tMatrixEntry_mem_leadingSet_iff_corner_eq`,
  `col_has_notDefining_iff_all_notDefining`, `col_has_defining_iff_all_tail_defining`,
  `existsUnique_leading_in_defining_col`, `col_has_defining_iff_prime`, `IsDefiningCol`,
  `isDefiningCol_iff`, `isDefiningCol_iff_exists_defining`, `isDefiningCol_iff_prime_and_one_lt`,
  `IsNotDefiningCol`, `isNotDefiningCol_iff`, `isNotDefiningCol_iff_all_notDefining`,
  `isNotDefiningCol_one`, `definingColEquivPrimeGtFive`, `definingColEquivPrimeGtFive_apply`,
  `definingColEmbeddingPrime`, `notDefiningColTailEquivCompositeSixCoprime`,
  `notDefiningColTailEquivCompositeSixCoprime_apply`, `notDefiningCol_one_prime_value`.
- **Countability, transition down, and singular contiguous submatrices**:
  `tMatrixSet_countable`, `tMatrixSet_infinite`, `tMatrixSet_countable_infinite`,
  `leadingSet_countable`, `leadingSet_infinite`, `leadingSet_countable_infinite`,
  `notDefiningSet_countable`, `notDefiningSet_infinite`, `notDefiningSet_countable_infinite`,
  `definingSet_countable`, `definingSet_infinite`, `definingSet_countable_infinite`,
  `definingSixAddOne_countable`, `definingSixAddOne_infinite`,
  `definingSixAddOne_countable_infinite`, `definingSixSubOne_countable`,
  `definingSixSubOne_infinite`, `definingSixSubOne_countable_infinite`,
  `definingSixAddOne_union_definingSixSubOne`, `notDefiningSixAddOne_countable`,
  `notDefiningSixAddOne_infinite`, `notDefiningSixAddOne_countable_infinite`,
  `notDefiningSixSubOne_countable`, `notDefiningSixSubOne_infinite`,
  `notDefiningSixSubOne_countable_infinite`, `transition_down_defining`, `pnatAddNat`,
  `pnatAddNat_val`, `pnatAddNat_zero`, `tStarContiguousSquare`, `tStarContiguousSquare_apply`,
  `singular_submatrix_between_notDefiningCols`,
  `exists_consecutive_notDefiningCols_no_defining_between`.

## Source correspondence

- Section 3, Property 3.1: `prime_gt_three_six_coprime`.
- Section 3, Theorems 3.2–3.4: `infinite_primes_six_mul_add_one`,
  `infinite_primes_six_mul_sub_one`, `infinite_primes`.
- Section 3, Theorems 3.5–3.9: `infinite_diff_finite`, `countable_infinite_diff_finite`,
  `countable_iUnion_of_countable`, `countable_infinite_iUnion`, `countable_biUnion_finite`,
  `countable_infinite_biUnion_finite`, `countable_subset_of_countable`,
  `countable_union_of_countable`, `countable_infinite_union_of_countable`.
- Section 3, Theorem 3.10: `unique_prime_factorization`.
- Section 4, Lemma 4.1: `mem_tMatrixSet_six_coprime`.
- Section 4, Lemma 4.2 and row position $\#_k(a)$: `existsUnique_leading_in_row`, `leadingCol`,
  `leadingCol_spec`, `leadingCol_eq_of_isLeadingAt`, `sixCoprimeSeq_leadingCol`,
  `tMatrixEntry_leadingCol`, `leadingCol_strictMono`, `two_le_leadingCol_of_one_lt`,
  `rowPosInRow`, `rowPosInRow_def`, `tMatrixEntry_rowPosInRow`, `rowPosInRow_tMatrixEntry`,
  `rowPosInRow_shiftedPrime_sq`.
- Section 4, Theorem 4.3: `isLeadingAt_iff_corner_eq`,
  `tMatrixEntry_mem_leadingSet_iff_corner_eq`.
- Section 4, Theorem 4.4 and Corollary 4.5: `col_has_notDefining_iff_all_notDefining`,
  `col_has_defining_iff_all_tail_defining`.
- Section 4, Lemmas 4.6–4.7: `existsUnique_leading_in_defining_col`,
  `col_has_defining_iff_prime`.
- Section 4, Conclusions 4.1–4.2: `IsDefiningCol`, `IsNotDefiningCol`,
  `definingColEquivPrimeGtFive`, `definingColEmbeddingPrime`,
  `notDefiningColTailEquivCompositeSixCoprime`, `notDefiningCol_one_prime_value`.
- Section 4, Theorems 4.8–4.10: `tMatrixSet_countable`, `tMatrixSet_infinite`,
  `tMatrixSet_countable_infinite`, `leadingSet_countable`, `leadingSet_infinite`,
  `leadingSet_countable_infinite`, `notDefiningSet_countable`, `notDefiningSet_infinite`,
  `notDefiningSet_countable_infinite`, `definingSet_countable`, `definingSet_infinite`,
  `definingSet_countable_infinite`, `definingSixAddOne_countable`, `definingSixAddOne_infinite`,
  `definingSixAddOne_countable_infinite`, `definingSixSubOne_countable`,
  `definingSixSubOne_infinite`, `definingSixSubOne_countable_infinite`,
  `definingSixAddOne_union_definingSixSubOne`, `notDefiningSixAddOne_countable`,
  `notDefiningSixAddOne_infinite`, `notDefiningSixAddOne_countable_infinite`,
  `notDefiningSixSubOne_countable`, `notDefiningSixSubOne_infinite`,
  `notDefiningSixSubOne_countable_infinite`.
- Section 4, Theorem 4.11: `transition_down_defining`.
- Section 4, Theorem 4.12 and Comment: `pnatAddNat`, `tStarContiguousSquare`,
  `singular_submatrix_between_notDefiningCols`,
  `exists_consecutive_notDefiningCols_no_defining_between`.

## Formalization Notes

- **Conclusion 4.2 (`arXiv:2012.15745v1`, Section 4)**: The source statement asserts that every
  column of $T$ comprising not defining elements corresponds bijectively to a composite number of
  the form $6h \pm 1$ ($h \in \mathbb{N}^+$). Under the column correspondence $n \mapsto f(n)$,
  column $n = 1$ has entries $a(k; 1) = 5 \cdot p(k)$ divisible by $5$ and hence consists entirely
  of not defining elements (`isNotDefiningCol_one`), while $f(1) = 5$ is prime
  (`notDefiningCol_one_prime_value`). Restricting to columns $n > 1$ yields the canonical
  bijection `notDefiningColTailEquivCompositeSixCoprime` onto composite numbers $6h \pm 1$.
-/

@[expose] public section

namespace Papers.arxiv_2012_15745

/-! ### 1. Support Properties and Theorems -/

private theorem exists_sixCoprime_of_not_dvd {m : ℕ} (hm5 : 5 ≤ m) (h2 : ¬ 2 ∣ m)
    (h3 : ¬ 3 ∣ m) : ∃ h : ℕ+, m = 6 * (h : ℕ) + 1 ∨ m = 6 * (h : ℕ) - 1 := by
  have hmod : m % 6 = 1 ∨ m % 6 = 5 := by omega
  rcases hmod with h1 | h5
  · refine ⟨⟨m / 6, by omega⟩, Or.inl ?_⟩
    change m = 6 * (m / 6) + 1
    omega
  · refine ⟨⟨m / 6 + 1, Nat.succ_pos _⟩, Or.inr ?_⟩
    change m = 6 * (m / 6 + 1) - 1
    omega

private theorem not_dvd_two_three_of_prime_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ 2 ∣ p ∧ ¬ 3 ∣ p := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases (Nat.dvd_prime hp).mp h with h1 | h2 <;> omega
  · rcases (Nat.dvd_prime hp).mp h with h1 | h3 <;> omega

/-- Every prime $p > 3$ has the form $6t + 1$ or $6t - 1$ for some $t \in \mathbb{N}^+$. -/
theorem prime_gt_three_six_coprime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ∃ t : ℕ+, p = 6 * (t : ℕ) + 1 ∨ p = 6 * (t : ℕ) - 1 := by
  have hp4 : p ≠ 4 := fun h ↦ absurd (h ▸ hp) (by decide)
  have hp5 : 5 ≤ p := by omega
  obtain ⟨h2, h3⟩ := not_dvd_two_three_of_prime_ge_five hp hp5
  exact exists_sixCoprime_of_not_dvd hp5 h2 h3

/-- There are infinitely many prime numbers of the form $6t + 1$ ($t \in \mathbb{N}^+$). -/
theorem infinite_primes_six_mul_add_one :
    Set.Infinite {p : ℕ | p.Prime ∧ ∃ t : ℕ+, p = 6 * (t : ℕ) + 1} := by
  refine (Nat.infinite_setOfPred_prime_modEq_one (k := 6) (by decide)).mono ?_
  rintro p ⟨hp, hmod⟩
  refine ⟨hp, ?_⟩
  have hmod' : p % 6 = 1 := by simpa [Nat.ModEq] using hmod
  have hp2 : 2 ≤ p := hp.two_le
  refine ⟨⟨p / 6, by omega⟩, ?_⟩
  change p = 6 * (p / 6) + 1
  omega

/-- There are infinitely many prime numbers of the form $6t - 1$ ($t \in \mathbb{N}^+$). -/
theorem infinite_primes_six_mul_sub_one :
    Set.Infinite {p : ℕ | p.Prime ∧ ∃ t : ℕ+, p = 6 * (t : ℕ) - 1} := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  obtain ⟨p, hnp, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq n (q := 6) (a := 5) (by decide) (by decide)
  have hmod' : p % 6 = 5 := by simpa [Nat.ModEq] using hmod
  refine ⟨p, ⟨hp, ⟨p / 6 + 1, Nat.succ_pos _⟩, ?_⟩, hnp⟩
  change p = 6 * (p / 6 + 1) - 1
  omega

/-- Euclid's theorem: the set of prime numbers is infinite. -/
theorem infinite_primes : Set.Infinite {p : ℕ | p.Prime} :=
  Nat.infinite_setOfPred_prime

/-- Removing a finite subset from an infinite set leaves an infinite set. -/
theorem infinite_diff_finite {α : Type*} {s t : Set α} (hs : s.Infinite) (ht : t.Finite) :
    (s \ t).Infinite :=
  hs.sdiff ht

/-- Removing a finite subset from a countably infinite set leaves a countably infinite
set. -/
theorem countable_infinite_diff_finite {α : Type*} {s t : Set α}
    (hs : s.Countable ∧ s.Infinite) (ht : t.Finite) :
    (s \ t).Countable ∧ (s \ t).Infinite :=
  ⟨hs.1.mono Set.sdiff_subset, hs.2.sdiff ht⟩

/-- An indexed union over a countable index type of at-most-countable sets is at most
countable. -/
theorem countable_iUnion_of_countable {α ι : Type*} [Countable ι] {f : ι → Set α}
    (hf : ∀ i, (f i).Countable) : (⋃ i, f i).Countable :=
  Set.countable_iUnion hf

/-- A nonempty countable union of countably infinite sets is countably infinite. -/
theorem countable_infinite_iUnion {α ι : Type*} [Countable ι] [Nonempty ι] {f : ι → Set α}
    (hf : ∀ i, (f i).Countable ∧ (f i).Infinite) :
    (⋃ i, f i).Countable ∧ (⋃ i, f i).Infinite := by
  refine ⟨Set.countable_iUnion (fun i ↦ (hf i).1), ?_⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (hf i₀).2.mono (Set.subset_iUnion f i₀)

/-- A finite indexed union of at-most-countable sets is at most countable. -/
theorem countable_biUnion_finite {α ι : Type*} {s : Set ι} (hs : s.Finite) {f : ι → Set α}
    (hf : ∀ i ∈ s, (f i).Countable) : (⋃ i ∈ s, f i).Countable :=
  hs.countable.biUnion hf

/-- A nonempty finite union of countably infinite sets is countably infinite. -/
theorem countable_infinite_biUnion_finite {α ι : Type*} {s : Set ι} (hs : s.Finite)
    (hne : s.Nonempty) {f : ι → Set α}
    (hf : ∀ i ∈ s, (f i).Countable ∧ (f i).Infinite) :
    (⋃ i ∈ s, f i).Countable ∧ (⋃ i ∈ s, f i).Infinite := by
  refine ⟨hs.countable.biUnion (fun i hi ↦ (hf i hi).1), ?_⟩
  obtain ⟨i₀, hi₀⟩ := hne
  exact (hf i₀ hi₀).2.mono (Set.subset_biUnion_of_mem hi₀)

/-- Any subset of an at-most-countable (in particular, countably infinite) set is at most
countable. -/
theorem countable_subset_of_countable {α : Type*} {s t : Set α} (hst : s ⊆ t)
    (ht : t.Countable) : s.Countable :=
  ht.mono hst

/-- The union of two at-most-countable sets is at most countable. -/
theorem countable_union_of_countable {α : Type*} {s t : Set α} (hs : s.Countable)
    (ht : t.Countable) : (s ∪ t).Countable :=
  hs.union ht

/-- The union of an at-most-countable set and a countably infinite set is countably
infinite. -/
theorem countable_infinite_union_of_countable {α : Type*} {s t : Set α} (hs : s.Countable)
    (ht : t.Countable ∧ t.Infinite) : (s ∪ t).Countable ∧ (s ∪ t).Infinite :=
  ⟨hs.union ht.1, ht.2.mono Set.subset_union_right⟩

/-- Fundamental theorem of arithmetic: every natural number $n > 1$ has a unique prime-power
factorization. -/
theorem unique_prime_factorization {n : ℕ} (hn : 1 < n) :
    (n.factorization.prod (fun p e ↦ p ^ e) = n) ∧
    (∀ p ∈ n.factorization.support, p.Prime) ∧
    ∀ f : ℕ →₀ ℕ, (∀ p ∈ f.support, p.Prime) → f.prod (fun p e ↦ p ^ e) = n →
      f = n.factorization := by
  have hn0 : n ≠ 0 := by omega
  refine ⟨Nat.prod_factorization_pow_eq_self hn0, fun p hp ↦ ?_, fun f hf hprod ↦ ?_⟩
  · rw [Nat.support_factorization] at hp
    exact Nat.prime_of_mem_primeFactors hp
  · exact (Nat.eq_factorization_iff hn0 hf).mpr hprod

/-! ### 2. Leading Positions, Row Positions, and Column Classification -/

/-- Every element of $\widetilde{T}$ has the form $6h + 1$ or $6h - 1$ for some
$h \in \mathbb{N}^+$. -/
theorem mem_tMatrixSet_six_coprime {b : ℕ} (hb : b ∈ tMatrixSet) :
    ∃ h : ℕ+, b = 6 * (h : ℕ) + 1 ∨ b = 6 * (h : ℕ) - 1 := by
  rw [mem_tMatrixSet_iff] at hb
  obtain ⟨k, n, rfl⟩ := hb
  rw [tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq]
  have hp := shiftedPrime_prime k
  have hp5 := five_le_shiftedPrime k
  have hf5 := five_le_sixCoprimeSeq n
  obtain ⟨h2p, h3p⟩ := not_dvd_two_three_of_prime_ge_five hp hp5
  have h2 : ¬ 2 ∣ shiftedPrime k * sixCoprimeSeq n :=
    Nat.prime_two.dvd_mul.not.mpr (not_or.mpr ⟨h2p, not_two_dvd_sixCoprimeSeq n⟩)
  have h3 : ¬ 3 ∣ shiftedPrime k * sixCoprimeSeq n :=
    Nat.prime_three.dvd_mul.not.mpr (not_or.mpr ⟨h3p, not_three_dvd_sixCoprimeSeq n⟩)
  have hm5 : 5 ≤ shiftedPrime k * sixCoprimeSeq n := by nlinarith
  exact exists_sixCoprime_of_not_dvd hm5 h2 h3

/-- Each row $k$ of the $T$-matrix contains a unique leading position. -/
theorem existsUnique_leading_in_row (k : ℕ+) : ∃! n : ℕ+, IsLeadingAt k n := by
  have hp := shiftedPrime_prime k
  have hp5 := five_le_shiftedPrime k
  obtain ⟨h2, h3⟩ := not_dvd_two_three_of_prime_ge_five hp hp5
  obtain ⟨h, hh⟩ := exists_sixCoprime_of_not_dvd hp5 h2 h3
  obtain ⟨n, hn⟩ := (mem_range_sixCoprimeSeq_iff (shiftedPrime k)).mpr ⟨h, hh.symm⟩
  refine ⟨n, (isLeadingAt_iff_sixCoprimeSeq_eq k n).mpr hn, fun n₁ h₁ ↦ ?_⟩
  dsimp only at h₁
  rw [isLeadingAt_iff_sixCoprimeSeq_eq] at h₁
  exact sixCoprimeSeq_inj (h₁.trans hn.symm)

/-- The unique column index `leadingCol k` where row $k$ attains its leading element $p(k)^2$. -/
noncomputable def leadingCol (k : ℕ+) : ℕ+ :=
  Classical.choose (existsUnique_leading_in_row k).exists

/-- Specification of `leadingCol`: position `(k, leadingCol k)` is leading. -/
theorem leadingCol_spec (k : ℕ+) : IsLeadingAt k (leadingCol k) :=
  Classical.choose_spec (existsUnique_leading_in_row k).exists

/-- Any leading position in row $k$ equals `leadingCol k`. -/
theorem leadingCol_eq_of_isLeadingAt {k n : ℕ+} (h : IsLeadingAt k n) : n = leadingCol k :=
  (existsUnique_leading_in_row k).unique h (leadingCol_spec k)

/-- At the leading column of row $k$, `sixCoprimeSeq (leadingCol k) = shiftedPrime k`. -/
@[simp, grind =]
theorem sixCoprimeSeq_leadingCol (k : ℕ+) : sixCoprimeSeq (leadingCol k) = shiftedPrime k :=
  (isLeadingAt_iff_sixCoprimeSeq_eq k (leadingCol k)).mp (leadingCol_spec k)

/-- The entry at `(k, leadingCol k)` equals $p(k)^2$. -/
@[simp, grind =]
theorem tMatrixEntry_leadingCol (k : ℕ+) :
    tMatrixEntry k (leadingCol k) = shiftedPrime k ^ 2 :=
  (isLeadingAt_iff k (leadingCol k)).mp (leadingCol_spec k)

/-- The leading column map $k \mapsto \mathrm{leadingCol}(k)$ is strictly increasing. -/
theorem leadingCol_strictMono : StrictMono leadingCol := by
  intro k₁ k₂ hk
  have hlt : sixCoprimeSeq (leadingCol k₁) < sixCoprimeSeq (leadingCol k₂) := by
    rw [sixCoprimeSeq_leadingCol, sixCoprimeSeq_leadingCol]
    exact shiftedPrime_strictMono hk
  exact sixCoprimeSeq_strictMono.lt_iff_lt.mp hlt

/-- For every row $k > 1$, the leading column satisfies $1 < \mathrm{leadingCol}(k)$. -/
theorem two_le_leadingCol_of_one_lt {k : ℕ+} (hk : 1 < k) : 1 < leadingCol k := by
  have hlead1 : IsLeadingAt 1 1 := by
    rw [isLeadingAt_iff_sixCoprimeSeq_eq, sixCoprimeSeq_one, shiftedPrime_one]
  have hcol1 : (1 : ℕ+) = leadingCol 1 := leadingCol_eq_of_isLeadingAt hlead1
  rw [hcol1]
  exact leadingCol_strictMono hk

/-- The position $\#_k(a)$ of element $a$ in row $k$ of the $T$-matrix (returning $1$ if $a$ does
not occur in row $k$). -/
noncomputable def rowPosInRow (k : ℕ+) (a : ℕ) : ℕ+ := by
  classical
  exact if h : ∃ n : ℕ+, tMatrixEntry k n = a then Classical.choose h else 1

/-- Definitional unfolding of `rowPosInRow`. -/
theorem rowPosInRow_def (k : ℕ+) (a : ℕ) [Decidable (∃ n : ℕ+, tMatrixEntry k n = a)] :
    rowPosInRow k a = if h : ∃ n : ℕ+, tMatrixEntry k n = a then Classical.choose h else 1 := by
  rw [rowPosInRow]
  split_ifs <;> rfl

/-- If $a$ occurs in row $k$, then $a(k; \#_k(a)) = a$. -/
theorem tMatrixEntry_rowPosInRow {k : ℕ+} {a : ℕ} (h : ∃ n : ℕ+, tMatrixEntry k n = a) :
    tMatrixEntry k (rowPosInRow k a) = a := by
  classical
  rw [rowPosInRow_def]
  split_ifs
  exact Classical.choose_spec ‹_›

/-- Left-inverse property $\#_k(a(k; n)) = n$ for row positions. -/
theorem rowPosInRow_tMatrixEntry (k n : ℕ+) : rowPosInRow k (tMatrixEntry k n) = n := by
  have h : ∃ m : ℕ+, tMatrixEntry k m = tMatrixEntry k n := ⟨n, rfl⟩
  exact (tMatrixEntry_strictMono_right k).injective (tMatrixEntry_rowPosInRow h)

/-- The row position of the leading element $p(k)^2$ in row $k$ equals `leadingCol k`. -/
@[simp, grind =]
theorem rowPosInRow_shiftedPrime_sq (k : ℕ+) :
    rowPosInRow k (shiftedPrime k ^ 2) = leadingCol k := by
  rw [← tMatrixEntry_leadingCol k, rowPosInRow_tMatrixEntry]

/-- Position $(k, n)$ is leading if and only if $a(k; 1) = a(1; n)$. -/
theorem isLeadingAt_iff_corner_eq (k n : ℕ+) :
    IsLeadingAt k n ↔ tMatrixEntry k 1 = tMatrixEntry 1 n := by
  rw [isLeadingAt_iff_sixCoprimeSeq_eq, tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq,
    tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq, sixCoprimeSeq_one, shiftedPrime_one]
  omega

/-- Entry $a(k; n)$ belongs to $\mathrm{M}_T$ if and only if $a(k; 1) = a(1; n)$. -/
theorem tMatrixEntry_mem_leadingSet_iff_corner_eq (k n : ℕ+) :
    tMatrixEntry k n ∈ leadingSet ↔ tMatrixEntry k 1 = tMatrixEntry 1 n := by
  rw [tMatrixEntry_mem_leadingSet_iff, isLeadingAt_iff_corner_eq]

private theorem not_five_dvd_shiftedPrime_of_one_lt {k : ℕ+} (hk : 1 < k) :
    ¬ 5 ∣ shiftedPrime k := by
  intro hdvd
  have hp := shiftedPrime_prime k
  have hlt : 5 < shiftedPrime k := by
    rw [← shiftedPrime_one]
    exact shiftedPrime_strictMono hk
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | h5 <;> omega

private theorem tMatrixEntry_mem_notDefiningSet_iff_not_mem_definingSet (k n : ℕ+) :
    tMatrixEntry k n ∈ notDefiningSet ↔ tMatrixEntry k n ∉ definingSet := by
  rw [mem_notDefiningSet_iff, mem_definingSet_iff, isNotDefining_iff]
  have hmem := tMatrixEntry_mem_tMatrixSet k n
  tauto

/-- A column $n$ contains a not defining element below row $1$ if and only if all of its entries
are not defining. -/
theorem col_has_notDefining_iff_all_notDefining (n : ℕ+) :
    (∃ k : ℕ+, 1 < k ∧ tMatrixEntry k n ∈ notDefiningSet) ↔
      ∀ r : ℕ+, tMatrixEntry r n ∈ notDefiningSet := by
  constructor
  · rintro ⟨k, hk, hkndef⟩ r
    refine ⟨tMatrixEntry_mem_tMatrixSet r n, ?_⟩
    rw [isNotDefining_iff, isDefining_iff]
    rintro ⟨hnot5r, p₁, p₂, hp₁, hp₂, hmulr⟩
    rw [mem_notDefiningSet_iff, isNotDefining_iff, isDefining_iff, not_and] at hkndef
    have hnot5k : ¬ 5 ∣ tMatrixEntry k n := by
      rw [tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq]
      rw [tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq] at hnot5r
      have hnot5f : ¬ 5 ∣ sixCoprimeSeq n := fun h ↦ hnot5r (dvd_mul_of_dvd_right h _)
      exact Nat.prime_five.dvd_mul.not.mpr
        (not_or.mpr ⟨not_five_dvd_shiftedPrime_of_one_lt hk, hnot5f⟩)
    have hnotsemi := hkndef.2 hnot5k
    apply hnotsemi
    have hpr := shiftedPrime_prime r
    rw [tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq] at hmulr
    have hdvd : shiftedPrime r ∣ p₁ * p₂ := ⟨sixCoprimeSeq n, hmulr.symm⟩
    have hprime_f : (sixCoprimeSeq n).Prime := by
      rcases hpr.dvd_mul.mp hdvd with hd1 | hd2
      · rcases (Nat.dvd_prime hp₁).mp hd1 with h1 | heq
        · exact absurd h1 hpr.ne_one
        · rw [← heq] at hmulr
          have heq2 : sixCoprimeSeq n = p₂ := Nat.mul_left_cancel hpr.pos hmulr
          exact heq2 ▸ hp₂
      · rcases (Nat.dvd_prime hp₂).mp hd2 with h1 | heq
        · exact absurd h1 hpr.ne_one
        · rw [← heq, mul_comm p₁] at hmulr
          have heq1 : sixCoprimeSeq n = p₁ := Nat.mul_left_cancel hpr.pos hmulr
          exact heq1 ▸ hp₁
    exact ⟨shiftedPrime k, sixCoprimeSeq n, shiftedPrime_prime k, hprime_f,
      tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq k n⟩
  · intro hall
    exact ⟨2, by decide, hall 2⟩

/-- A column $n$ contains a defining element if and only if all entries in rows $k > 1$ are
defining. -/
theorem col_has_defining_iff_all_tail_defining (n : ℕ+) :
    (∃ r : ℕ+, tMatrixEntry r n ∈ definingSet) ↔
      ∀ k : ℕ+, 1 < k → tMatrixEntry k n ∈ definingSet := by
  have h := (col_has_notDefining_iff_all_notDefining n).not
  simp only [tMatrixEntry_mem_notDefiningSet_iff_not_mem_definingSet, not_exists, not_and,
    not_forall, not_not] at h
  exact h.symm

private theorem prime_sixCoprimeSeq_of_exists_defining {n : ℕ+}
    (hn : ∃ r : ℕ+, tMatrixEntry r n ∈ definingSet) : (sixCoprimeSeq n).Prime := by
  obtain ⟨r, hr⟩ := hn
  rw [mem_definingSet_iff, isDefining_iff] at hr
  obtain ⟨_, _, p₁, p₂, hp₁, hp₂, hmul⟩ := hr
  have hpr := shiftedPrime_prime r
  rw [tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq] at hmul
  have hdvd : shiftedPrime r ∣ p₁ * p₂ := ⟨sixCoprimeSeq n, hmul.symm⟩
  rcases hpr.dvd_mul.mp hdvd with hd1 | hd2
  · rcases (Nat.dvd_prime hp₁).mp hd1 with h1 | heq
    · exact absurd h1 hpr.ne_one
    · rw [← heq] at hmul
      exact (Nat.mul_left_cancel hpr.pos hmul) ▸ hp₂
  · rcases (Nat.dvd_prime hp₂).mp hd2 with h1 | heq
    · exact absurd h1 hpr.ne_one
    · rw [← heq, mul_comm p₁] at hmul
      exact (Nat.mul_left_cancel hpr.pos hmul) ▸ hp₁

/-- Every column containing a defining element contains a unique leading element. -/
theorem existsUnique_leading_in_defining_col {n : ℕ+}
    (hn : ∃ r : ℕ+, tMatrixEntry r n ∈ definingSet) : ∃! k : ℕ+, IsLeadingAt k n := by
  have hprime := prime_sixCoprimeSeq_of_exists_defining hn
  have hf5 := five_le_sixCoprimeSeq n
  obtain ⟨k, hk⟩ := exists_shiftedPrime_eq hprime hf5
  refine ⟨k, (isLeadingAt_iff_sixCoprimeSeq_eq k n).mpr hk.symm, fun k' hk' ↦ ?_⟩
  dsimp only at hk'
  rw [isLeadingAt_iff_sixCoprimeSeq_eq] at hk'
  exact shiftedPrime_inj (hk.trans hk').symm

/-- For $n > 1$, column $n$ contains a defining element if and only if $f(n)$ is prime. -/
theorem col_has_defining_iff_prime {n : ℕ+} (hn : 1 < n) :
    (∃ r : ℕ+, tMatrixEntry r n ∈ definingSet) ↔ (sixCoprimeSeq n).Prime := by
  constructor
  · exact prime_sixCoprimeSeq_of_exists_defining
  · intro hp
    refine ⟨2, tMatrixEntry_mem_tMatrixSet 2 n, ?_⟩
    rw [isDefining_iff, tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq]
    have hnot5p : ¬ 5 ∣ shiftedPrime 2 := not_five_dvd_shiftedPrime_of_one_lt (by decide)
    have h5lt : 5 < sixCoprimeSeq n := by
      rw [← sixCoprimeSeq_one]
      exact sixCoprimeSeq_strictMono hn
    have hnot5f : ¬ 5 ∣ sixCoprimeSeq n := by
      intro hdvd
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | h5 <;> omega
    exact ⟨Nat.prime_five.dvd_mul.not.mpr (not_or.mpr ⟨hnot5p, hnot5f⟩),
      shiftedPrime 2, sixCoprimeSeq n, shiftedPrime_prime 2, hp, rfl⟩

/-- Predicate stating that column $n$ of the row-shifted matrix $T^*$ consists entirely of
defining elements. -/
def IsDefiningCol (n : ℕ+) : Prop :=
  ∀ k : ℕ+, tMatrixStar k n ∈ definingSet

/-- Unfolding equivalence for `IsDefiningCol`. -/
@[simp, grind =]
theorem isDefiningCol_iff (n : ℕ+) :
    IsDefiningCol n ↔ ∀ k : ℕ+, tMatrixStar k n ∈ definingSet :=
  Iff.rfl

/-- Column $n$ is a defining column of $T^*$ if and only if column $n$ of $T$ contains a defining
element. -/
theorem isDefiningCol_iff_exists_defining (n : ℕ+) :
    IsDefiningCol n ↔ ∃ r : ℕ+, tMatrixEntry r n ∈ definingSet := by
  rw [isDefiningCol_iff, col_has_defining_iff_all_tail_defining]
  constructor
  · intro h m hm
    have hm_pos : 1 < (m : ℕ) := hm
    let k : ℕ+ := ⟨(m : ℕ) - 1, by omega⟩
    have hkm : k + 1 = m := Subtype.ext (by change (m : ℕ) - 1 + 1 = (m : ℕ); omega)
    simpa [tMatrixStar_apply, hkm] using h k
  · intro h k
    rw [tMatrixStar_apply]
    have hk_pos : 0 < (k : ℕ) := k.pos
    exact h (k + 1) (by change 1 < (k : ℕ) + 1; omega)

/-- Column $n$ is a defining column of $T^*$ if and only if $f(n)$ is prime and $1 < n$. -/
theorem isDefiningCol_iff_prime_and_one_lt (n : ℕ+) :
    IsDefiningCol n ↔ (sixCoprimeSeq n).Prime ∧ 1 < n := by
  rw [isDefiningCol_iff_exists_defining]
  constructor
  · intro h
    have hp := prime_sixCoprimeSeq_of_exists_defining h
    refine ⟨hp, ?_⟩
    by_contra hle
    have hn1 : n = 1 := le_antisymm (not_lt.mp hle) n.pos
    rw [hn1] at h
    obtain ⟨r, hr⟩ := h
    rw [mem_definingSet_iff, isDefining_iff, tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq,
      sixCoprimeSeq_one] at hr
    exact hr.2.1 (dvd_mul_left 5 _)
  · rintro ⟨hp, hn⟩
    exact (col_has_defining_iff_prime hn).mpr hp

/-- Predicate stating that column $n$ of the row-shifted matrix $T^*$ consists entirely of not
defining elements. -/
def IsNotDefiningCol (n : ℕ+) : Prop :=
  ∀ k : ℕ+, tMatrixStar k n ∈ notDefiningSet

/-- Unfolding equivalence for `IsNotDefiningCol`. -/
@[simp, grind =]
theorem isNotDefiningCol_iff (n : ℕ+) :
    IsNotDefiningCol n ↔ ∀ k : ℕ+, tMatrixStar k n ∈ notDefiningSet :=
  Iff.rfl

/-- Column $n$ is a not defining column of $T^*$ if and only if every entry of column $n$ in $T$
is not defining. -/
theorem isNotDefiningCol_iff_all_notDefining (n : ℕ+) :
    IsNotDefiningCol n ↔ ∀ r : ℕ+, tMatrixEntry r n ∈ notDefiningSet := by
  rw [isNotDefiningCol_iff, ← col_has_notDefining_iff_all_notDefining]
  constructor
  · intro h
    have h12 : (1 : ℕ+) + 1 = 2 := Subtype.ext rfl
    refine ⟨2, by decide, ?_⟩
    simpa [tMatrixStar_apply, h12] using h 1
  · intro h k
    rw [tMatrixStar_apply]
    exact (col_has_notDefining_iff_all_notDefining n).mp h (k + 1)

/-- The first column of $T^*$ consists entirely of not defining elements. -/
theorem isNotDefiningCol_one : IsNotDefiningCol 1 := by
  rw [isNotDefiningCol_iff_all_notDefining]
  intro r
  refine ⟨tMatrixEntry_mem_tMatrixSet r 1, ?_⟩
  rw [isNotDefining_iff, isDefining_iff, tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq,
    sixCoprimeSeq_one]
  rintro ⟨hnot5, _⟩
  exact hnot5 (dvd_mul_left 5 _)

/-- Canonical bijection between defining columns of $T^*$ and prime numbers greater than $5$. -/
noncomputable def definingColEquivPrimeGtFive :
    {n : ℕ+ // IsDefiningCol n} ≃ {p : ℕ // p.Prime ∧ 5 < p} where
  toFun x :=
    ⟨sixCoprimeSeq x.1, by
      obtain ⟨hp, h1⟩ := (isDefiningCol_iff_prime_and_one_lt x.1).mp x.2
      refine ⟨hp, ?_⟩
      rw [← sixCoprimeSeq_one]
      exact sixCoprimeSeq_strictMono h1⟩
  invFun y :=
    let hne : ∃ n : ℕ+, sixCoprimeSeq n = y.1 := by
      obtain ⟨h2, h3⟩ := not_dvd_two_three_of_prime_ge_five y.2.1 (by omega)
      obtain ⟨h, hh⟩ := exists_sixCoprime_of_not_dvd (by omega) h2 h3
      exact (mem_range_sixCoprimeSeq_iff y.1).mpr ⟨h, hh.symm⟩
    let n := Classical.choose hne
    ⟨n, by
      have hn : sixCoprimeSeq n = y.1 := Classical.choose_spec hne
      rw [isDefiningCol_iff_prime_and_one_lt, hn]
      refine ⟨y.2.1, ?_⟩
      have hlt : sixCoprimeSeq 1 < sixCoprimeSeq n := by
        rw [sixCoprimeSeq_one, hn]
        exact y.2.2
      exact sixCoprimeSeq_strictMono.lt_iff_lt.mp hlt⟩
  left_inv x := by
    apply Subtype.ext
    apply sixCoprimeSeq_inj
    exact Classical.choose_spec (by
      obtain ⟨hp, h1⟩ := (isDefiningCol_iff_prime_and_one_lt x.1).mp x.2
      have hp5 : 5 < sixCoprimeSeq x.1 := by
        rw [← sixCoprimeSeq_one]
        exact sixCoprimeSeq_strictMono h1
      obtain ⟨h2, h3⟩ := not_dvd_two_three_of_prime_ge_five hp (by omega)
      obtain ⟨h, hh⟩ := exists_sixCoprime_of_not_dvd (by omega) h2 h3
      exact (mem_range_sixCoprimeSeq_iff (sixCoprimeSeq x.1)).mpr ⟨h, hh.symm⟩)
  right_inv y := by
    apply Subtype.ext
    exact Classical.choose_spec (by
      obtain ⟨h2, h3⟩ := not_dvd_two_three_of_prime_ge_five y.2.1 (by omega)
      obtain ⟨h, hh⟩ := exists_sixCoprime_of_not_dvd (by omega) h2 h3
      exact (mem_range_sixCoprimeSeq_iff y.1).mpr ⟨h, hh.symm⟩)

/-- Evaluation of `definingColEquivPrimeGtFive`. -/
@[simp, grind =]
theorem definingColEquivPrimeGtFive_apply (x : {n : ℕ+ // IsDefiningCol n}) :
    (definingColEquivPrimeGtFive x : ℕ) = sixCoprimeSeq x.1 :=
  rfl

/-- Canonical embedding of defining columns of $T^*$ into the set of all prime numbers. -/
noncomputable def definingColEmbeddingPrime :
    {n : ℕ+ // IsDefiningCol n} ↪ {p : ℕ // p.Prime} :=
  definingColEquivPrimeGtFive.toEmbedding.trans
    ⟨fun y ↦ ⟨y.1, y.2.1⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩

/-- Canonical bijection between not defining columns $n > 1$ of $T^*$ and composite numbers of
the form $6h \pm 1$ ($h \in \mathbb{N}^+$). -/
noncomputable def notDefiningColTailEquivCompositeSixCoprime :
    {n : ℕ+ // 1 < n ∧ IsNotDefiningCol n} ≃
      {c : ℕ // ¬ c.Prime ∧ ∃ h : ℕ+, c = 6 * (h : ℕ) + 1 ∨ c = 6 * (h : ℕ) - 1} where
  toFun x :=
    ⟨sixCoprimeSeq x.1, by
      refine ⟨?_, ?_⟩
      · intro hp
        have hdef : IsDefiningCol x.1 :=
          (isDefiningCol_iff_prime_and_one_lt x.1).mpr ⟨hp, x.2.1⟩
        exact (Set.disjoint_left.mp disjoint_definingSet_notDefiningSet) (hdef 1) (x.2.2 1)
      · obtain ⟨h, hh⟩ := (mem_range_sixCoprimeSeq_iff (sixCoprimeSeq x.1)).mp ⟨x.1, rfl⟩
        exact ⟨h, hh.symm⟩⟩
  invFun y :=
    let hne : ∃ n : ℕ+, sixCoprimeSeq n = y.1 := by
      obtain ⟨h, hh⟩ := y.2.2
      exact (mem_range_sixCoprimeSeq_iff y.1).mpr ⟨h, hh.symm⟩
    let n := Classical.choose hne
    ⟨n, by
      have hn : sixCoprimeSeq n = y.1 := Classical.choose_spec hne
      have hn1 : 1 < n := by
        by_contra hle
        have heq1 : n = 1 := le_antisymm (not_lt.mp hle) n.pos
        rw [heq1, sixCoprimeSeq_one] at hn
        exact y.2.1 (hn ▸ Nat.prime_five)
      refine ⟨hn1, ?_⟩
      rw [isNotDefiningCol_iff_all_notDefining]
      intro r
      rw [tMatrixEntry_mem_notDefiningSet_iff_not_mem_definingSet]
      intro hr
      have hdef : IsDefiningCol n := (isDefiningCol_iff_exists_defining n).mpr ⟨r, hr⟩
      have hp : (sixCoprimeSeq n).Prime := ((isDefiningCol_iff_prime_and_one_lt n).mp hdef).1
      exact y.2.1 (hn ▸ hp)⟩
  left_inv x := by
    apply Subtype.ext
    apply sixCoprimeSeq_inj
    exact Classical.choose_spec (by
      obtain ⟨h, hh⟩ := (mem_range_sixCoprimeSeq_iff (sixCoprimeSeq x.1)).mp ⟨x.1, rfl⟩
      exact (mem_range_sixCoprimeSeq_iff (sixCoprimeSeq x.1)).mpr ⟨h, hh⟩)
  right_inv y := by
    apply Subtype.ext
    exact Classical.choose_spec (by
      obtain ⟨h, hh⟩ := y.2.2
      exact (mem_range_sixCoprimeSeq_iff y.1).mpr ⟨h, hh.symm⟩)

/-- Evaluation of `notDefiningColTailEquivCompositeSixCoprime`. -/
@[simp, grind =]
theorem notDefiningColTailEquivCompositeSixCoprime_apply
    (x : {n : ℕ+ // 1 < n ∧ IsNotDefiningCol n}) :
    (notDefiningColTailEquivCompositeSixCoprime x : ℕ) = sixCoprimeSeq x.1 :=
  rfl

/-- Column $1$ is a not defining column whose sequence value $f(1) = 5$ is prime rather than
composite. -/
theorem notDefiningCol_one_prime_value : IsNotDefiningCol 1 ∧ (sixCoprimeSeq 1).Prime := by
  refine ⟨isNotDefiningCol_one, ?_⟩
  rw [sixCoprimeSeq_one]
  exact Nat.prime_five

/-! ### 3. Countability and Infinitude of Matrix Entry Sets -/

/-- The set $\widetilde{T}$ of all entries of the $T$-matrix is at most countable. -/
theorem tMatrixSet_countable : tMatrixSet.Countable := by
  have heq : tMatrixSet = Set.range (fun p : ℕ+ × ℕ+ ↦ tMatrixEntry p.1 p.2) := by
    ext a
    simp [mem_tMatrixSet_iff]
  rw [heq]
  exact Set.countable_range _

/-- The set $\widetilde{T}$ of all entries of the $T$-matrix is infinite. -/
theorem tMatrixSet_infinite : tMatrixSet.Infinite := by
  refine (tMatrix_row_infinite 1).mono ?_
  rintro a ⟨n, rfl⟩
  exact tMatrixEntry_mem_tMatrixSet 1 n

/-- The set $\widetilde{T}$ of all entries of the $T$-matrix is countably infinite. -/
theorem tMatrixSet_countable_infinite : tMatrixSet.Countable ∧ tMatrixSet.Infinite :=
  ⟨tMatrixSet_countable, tMatrixSet_infinite⟩

/-- The set $\mathrm{M}_T$ of all leading elements of the $T$-matrix is at most countable. -/
theorem leadingSet_countable : leadingSet.Countable := by
  rw [leadingSet_eq_range]
  exact Set.countable_range _

/-- The set $\mathrm{M}_T$ of all leading elements of the $T$-matrix is infinite. -/
theorem leadingSet_infinite : leadingSet.Infinite := by
  rw [leadingSet_eq_range]
  exact Set.infinite_range_of_injective shiftedPrime_sq_strictMono.injective

/-- The set $\mathrm{M}_T$ of all leading elements of the $T$-matrix is countably infinite. -/
theorem leadingSet_countable_infinite : leadingSet.Countable ∧ leadingSet.Infinite :=
  ⟨leadingSet_countable, leadingSet_infinite⟩

/-- The set $nD_T$ of all not defining elements of the $T$-matrix is at most countable. -/
theorem notDefiningSet_countable : notDefiningSet.Countable :=
  countable_subset_of_countable (fun _ h ↦ h.1) tMatrixSet_countable

/-- The set $nD_T$ of all not defining elements of the $T$-matrix is countably infinite. -/
theorem notDefiningSet_countable_infinite :
    notDefiningSet.Countable ∧ notDefiningSet.Infinite := by
  have hrow1_sub : Set.range (tMatrix 1) ⊆ notDefiningSet := by
    rintro a ⟨n, rfl⟩
    exact first_row_notDefining_and_leading.1 n
  have hpart :
      (notDefiningSet \ Set.range (tMatrix 1)) ∪ Set.range (tMatrix 1) = notDefiningSet :=
    Set.sdiff_union_of_subset hrow1_sub
  rw [← hpart]
  exact countable_infinite_union_of_countable
    (countable_subset_of_countable Set.sdiff_subset notDefiningSet_countable)
    ⟨Set.countable_range _, tMatrix_row_infinite 1⟩

/-- The set $nD_T$ of all not defining elements of the $T$-matrix is infinite. -/
theorem notDefiningSet_infinite : notDefiningSet.Infinite :=
  notDefiningSet_countable_infinite.2

/-- The set $D_T$ of all defining elements of the $T$-matrix is at most countable. -/
theorem definingSet_countable : definingSet.Countable :=
  countable_subset_of_countable (fun _ h ↦ h.1) tMatrixSet_countable

private theorem mul_seven_mem_definingSet {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    p * 7 ∈ definingSet := by
  obtain ⟨k, rfl⟩ := exists_shiftedPrime_eq hp (by omega)
  have h62 : sixCoprimeSeq 2 = 7 := by
    have h12 : (2 : ℕ+) = 2 * 1 := Subtype.ext rfl
    rw [h12, sixCoprimeSeq_even]
    rfl
  refine ⟨?_, fun h5 ↦ ?_, shiftedPrime k, 7, hp, by decide, rfl⟩
  · rw [← h62, ← tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq]
    exact tMatrixEntry_mem_tMatrixSet k 2
  · rcases Nat.prime_five.dvd_mul.mp h5 with h5p | h57
    · rcases (Nat.dvd_prime hp).mp h5p with h1 | h5eq <;> omega
    · omega

/-- The set $D_{T, 6h+1}$ of defining elements of the form $6h + 1$ is at most countable. -/
theorem definingSixAddOne_countable : definingSixAddOne.Countable :=
  countable_subset_of_countable (fun _ h ↦ h.1) definingSet_countable

/-- The set $D_{T, 6h+1}$ of defining elements of the form $6h + 1$ is infinite. -/
theorem definingSixAddOne_infinite : definingSixAddOne.Infinite := by
  refine (infinite_primes_six_mul_add_one.image (f := fun p : ℕ ↦ p * 7)
    (fun _ _ _ _ hxy ↦ Nat.mul_right_cancel (by omega) hxy)).mono ?_
  rintro a ⟨p, ⟨hp, t, rfl⟩, rfl⟩
  have hp5 : 5 < 6 * (t : ℕ) + 1 := by have := t.pos; omega
  refine ⟨mul_seven_mem_definingSet hp hp5, ⟨7 * (t : ℕ) + 1, Nat.succ_pos _⟩, ?_⟩
  change (6 * (t : ℕ) + 1) * 7 = 6 * (7 * (t : ℕ) + 1) + 1
  omega

/-- The set $D_{T, 6h+1}$ of defining elements of the form $6h + 1$ is countably
infinite. -/
theorem definingSixAddOne_countable_infinite :
    definingSixAddOne.Countable ∧ definingSixAddOne.Infinite :=
  ⟨definingSixAddOne_countable, definingSixAddOne_infinite⟩

/-- The set $D_{T, 6h-1}$ of defining elements of the form $6h - 1$ is at most countable. -/
theorem definingSixSubOne_countable : definingSixSubOne.Countable :=
  countable_subset_of_countable (fun _ h ↦ h.1) definingSet_countable

/-- The set $D_{T, 6h-1}$ of defining elements of the form $6h - 1$ is infinite. -/
theorem definingSixSubOne_infinite : definingSixSubOne.Infinite := by
  have hinf : ({p : ℕ | p.Prime ∧ ∃ t : ℕ+, p = 6 * (t : ℕ) - 1} \ {5}).Infinite :=
    infinite_diff_finite infinite_primes_six_mul_sub_one (Set.finite_singleton 5)
  refine (hinf.image (f := fun p : ℕ ↦ p * 7)
    (fun _ _ _ _ hxy ↦ Nat.mul_right_cancel (by omega) hxy)).mono ?_
  rintro a ⟨p, ⟨⟨hp, t, rfl⟩, hpne5⟩, rfl⟩
  have hp5 : 5 < 6 * (t : ℕ) - 1 := by
    have ht := t.pos
    have hne : 6 * (t : ℕ) - 1 ≠ 5 := hpne5
    omega
  refine ⟨mul_seven_mem_definingSet hp hp5, ⟨7 * (t : ℕ) - 1, by have := t.pos; omega⟩, ?_⟩
  change (6 * (t : ℕ) - 1) * 7 = 6 * (7 * (t : ℕ) - 1) - 1
  have ht := t.pos
  omega

/-- The set $D_{T, 6h-1}$ of defining elements of the form $6h - 1$ is countably
infinite. -/
theorem definingSixSubOne_countable_infinite :
    definingSixSubOne.Countable ∧ definingSixSubOne.Infinite :=
  ⟨definingSixSubOne_countable, definingSixSubOne_infinite⟩

/-- The sets $D_{T, 6h+1}$ and $D_{T, 6h-1}$ partition $D_T$. -/
theorem definingSixAddOne_union_definingSixSubOne :
    definingSixAddOne ∪ definingSixSubOne = definingSet := by
  ext a
  simp only [Set.mem_union, mem_definingSixAddOne_iff, mem_definingSixSubOne_iff]
  constructor
  · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
  · intro ha
    obtain ⟨h, h1 | h1⟩ := mem_tMatrixSet_six_coprime ha.1
    · exact Or.inl ⟨ha, h, h1⟩
    · exact Or.inr ⟨ha, h, h1⟩

/-- The set $D_T$ of all defining elements of the $T$-matrix is countably infinite. -/
theorem definingSet_countable_infinite : definingSet.Countable ∧ definingSet.Infinite := by
  rw [← definingSixAddOne_union_definingSixSubOne]
  exact countable_infinite_union_of_countable definingSixAddOne_countable
    definingSixSubOne_countable_infinite

/-- The set $D_T$ of all defining elements of the $T$-matrix is infinite. -/
theorem definingSet_infinite : definingSet.Infinite :=
  definingSet_countable_infinite.2

/-- The set $nD_{T, 6h+1}$ of not defining elements of the form $6h + 1$ is at most
countable. -/
theorem notDefiningSixAddOne_countable : notDefiningSixAddOne.Countable :=
  countable_subset_of_countable (fun _ h ↦ h.1) notDefiningSet_countable

/-- The set $nD_{T, 6h+1}$ of not defining elements of the form $6h + 1$ is infinite. -/
theorem notDefiningSixAddOne_infinite : notDefiningSixAddOne.Infinite := by
  let oddCol : ℕ+ → ℕ+ := fun h₁ ↦ ⟨2 * (h₁ : ℕ) - 1, by have := h₁.pos; omega⟩
  let g : ℕ+ → ℕ := fun h₁ ↦ tMatrixEntry 1 (oddCol h₁)
  have hg_eq : ∀ h₁ : ℕ+, g h₁ = 5 * (6 * (h₁ : ℕ) - 1) := by
    intro h₁
    change tMatrixEntry 1 (oddCol h₁) = 5 * (6 * (h₁ : ℕ) - 1)
    rw [tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq, shiftedPrime_one, sixCoprimeSeq_odd]
  have hginj : Function.Injective g := by
    intro x y hxy
    have hx := hg_eq x
    have hy := hg_eq y
    have hxp := x.pos
    have hyp := y.pos
    apply PNat.eq
    omega
  refine (Set.infinite_range_of_injective hginj).mono ?_
  rintro a ⟨h₁, rfl⟩
  refine ⟨first_row_notDefining_and_leading.1 (oddCol h₁),
    ⟨5 * (h₁ : ℕ) - 1, by have := h₁.pos; omega⟩, ?_⟩
  rw [hg_eq]
  change 5 * (6 * (h₁ : ℕ) - 1) = 6 * (5 * (h₁ : ℕ) - 1) + 1
  have := h₁.pos
  omega

/-- The set $nD_{T, 6h+1}$ of not defining elements of the form $6h + 1$ is countably
infinite. -/
theorem notDefiningSixAddOne_countable_infinite :
    notDefiningSixAddOne.Countable ∧ notDefiningSixAddOne.Infinite :=
  ⟨notDefiningSixAddOne_countable, notDefiningSixAddOne_infinite⟩

/-- The set $nD_{T, 6h-1}$ of not defining elements of the form $6h - 1$ is at most
countable. -/
theorem notDefiningSixSubOne_countable : notDefiningSixSubOne.Countable :=
  countable_subset_of_countable (fun _ h ↦ h.1) notDefiningSet_countable

/-- The set $nD_{T, 6h-1}$ of not defining elements of the form $6h - 1$ is infinite. -/
theorem notDefiningSixSubOne_infinite : notDefiningSixSubOne.Infinite := by
  let g : ℕ+ → ℕ := fun h₂ ↦ tMatrixEntry 1 (2 * h₂)
  have hg_eq : ∀ h₂ : ℕ+, g h₂ = 5 * (6 * (h₂ : ℕ) + 1) := by
    intro h₂
    dsimp [g]
    rw [tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq, shiftedPrime_one, sixCoprimeSeq_even]
  have hginj : Function.Injective g := by
    intro x y hxy
    have hx := hg_eq x
    have hy := hg_eq y
    apply PNat.eq
    omega
  refine (Set.infinite_range_of_injective hginj).mono ?_
  rintro a ⟨h₂, rfl⟩
  refine ⟨first_row_notDefining_and_leading.1 (2 * h₂),
    ⟨5 * (h₂ : ℕ) + 1, Nat.succ_pos _⟩, ?_⟩
  rw [hg_eq]
  change 5 * (6 * (h₂ : ℕ) + 1) = 6 * (5 * (h₂ : ℕ) + 1) - 1
  omega

/-- The set $nD_{T, 6h-1}$ of not defining elements of the form $6h - 1$ is countably
infinite. -/
theorem notDefiningSixSubOne_countable_infinite :
    notDefiningSixSubOne.Countable ∧ notDefiningSixSubOne.Infinite :=
  ⟨notDefiningSixSubOne_countable, notDefiningSixSubOne_infinite⟩

/-! ### 4. Transition Down and Singular Contiguous Submatrices -/

/-- Transition down: if a defining element $a(k; n)$ exceeds the leading element $p(k)^2$ of row
$k$, then there is a lower row $j > k$ where $a(k; n) < p(j)^2$, $a(j; \#_k(p(k)^2)) = a(k; n)$,
and $a(j; n) = p(j)^2$. -/
theorem transition_down_defining {k n : ℕ+}
    (hlt : shiftedPrime k ^ 2 < tMatrixEntry k n)
    (hdef : tMatrixEntry k n ∈ definingSet) :
    ∃ j : ℕ+, k < j ∧ tMatrixEntry k n < shiftedPrime j ^ 2 ∧
      tMatrixEntry j (leadingCol k) = tMatrixEntry k n ∧
      tMatrixEntry j n = shiftedPrime j ^ 2 := by
  have hprime : (sixCoprimeSeq n).Prime := prime_sixCoprimeSeq_of_exists_defining ⟨k, hdef⟩
  obtain ⟨j, hj⟩ := exists_shiftedPrime_eq hprime (five_le_sixCoprimeSeq n)
  have hkj_prime : shiftedPrime k < shiftedPrime j := by
    rw [tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq, ← hj, sq] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hkj : k < j := shiftedPrime_strictMono.lt_iff_lt.mp hkj_prime
  refine ⟨j, hkj, ?_, ?_, ?_⟩
  · rw [tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq, ← hj, sq]
    exact Nat.mul_lt_mul_of_pos_right hkj_prime (shiftedPrime_prime j).pos
  · rw [tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq, sixCoprimeSeq_leadingCol,
      tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq, ← hj, mul_comm]
  · rw [tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq, ← hj, sq]

/-- Addition of a natural offset to a positive natural number. -/
def pnatAddNat (a : ℕ+) (i : ℕ) : ℕ+ :=
  ⟨(a : ℕ) + i, Nat.add_pos_left a.pos i⟩

/-- Value of `pnatAddNat` in $\mathbb{N}$. -/
@[simp, grind =]
theorem pnatAddNat_val (a : ℕ+) (i : ℕ) : (pnatAddNat a i : ℕ) = (a : ℕ) + i :=
  rfl

/-- Adding zero offset via `pnatAddNat` leaves the positive integer unchanged. -/
@[simp, grind =]
theorem pnatAddNat_zero (a : ℕ+) : pnatAddNat a 0 = a :=
  Subtype.ext rfl

/-- Contiguous $m \times m$ square submatrix of $T^*$ starting at row $r_0$ and column $c_0$. -/
noncomputable def tStarContiguousSquare (r₀ c₀ : ℕ+) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j : Fin m ↦
    (tMatrixStar (pnatAddNat r₀ i.1) (pnatAddNat c₀ j.1) : ℝ)

/-- Entrywise evaluation of `tStarContiguousSquare`. -/
@[simp, grind =]
theorem tStarContiguousSquare_apply (r₀ c₀ : ℕ+) (m : ℕ) (i j : Fin m) :
    tStarContiguousSquare r₀ c₀ m i j =
      (tMatrixStar (pnatAddNat r₀ i.1) (pnatAddNat c₀ j.1) : ℝ) :=
  rfl

private def pnatAddFinEmb (c : ℕ+) (m : ℕ) : Fin m ↪o ℕ+ where
  toFun i := pnatAddNat c i.1
  inj' i j h := Fin.ext (by
    have hv : (pnatAddNat c i.1 : ℕ) = (pnatAddNat c j.1 : ℕ) := congrArg PNat.val h
    simp only [pnatAddNat_val] at hv
    omega)
  map_rel_iff' {i j} := by
    change (pnatAddNat c i.1 : ℕ) ≤ (pnatAddNat c j.1 : ℕ) ↔ (i : ℕ) ≤ (j : ℕ)
    simp only [pnatAddNat_val]
    omega

private theorem pnatAddFinEmb_apply (c : ℕ+) (m : ℕ) (i : Fin m) :
    pnatAddFinEmb c m i = pnatAddNat c i.1 :=
  rfl

private theorem notDefiningCol_ne_definingCol {x y : ℕ+}
    (hx : IsNotDefiningCol x) (hy : IsDefiningCol y) : x ≠ y := by
  rintro rfl
  exact (Set.disjoint_left.mp disjoint_definingSet_notDefiningSet) (hy 1) (hx 1)

private theorem defining_block_strictly_between {a b n : ℕ+} {m : ℕ}
    (hm : 1 < m) (han : a < n) (hnb : pnatAddNat n (m - 1) < b)
    (ha : IsNotDefiningCol a) (hb : IsNotDefiningCol b)
    (hcols : ∀ j : Fin m, IsDefiningCol (pnatAddNat n j.1)) :
    1 < n ∧ n < b ∧ ∀ j : Fin m, a < pnatAddNat n j.1 ∧ pnatAddNat n j.1 < b := by
  have hn1 : 1 < n := lt_of_le_of_lt a.pos han
  have hnb_strict : n < b := by
    have hlt : n < pnatAddNat n (m - 1) := by
      change (n : ℕ) < (n : ℕ) + (m - 1)
      omega
    exact lt_trans hlt hnb
  refine ⟨hn1, hnb_strict, fun j ↦ ⟨?_, ?_⟩⟩
  · have hle : a ≤ pnatAddNat n j.1 := by
      have han_nat : (a : ℕ) < (n : ℕ) := han
      change (a : ℕ) ≤ (n : ℕ) + j.1
      omega
    exact lt_of_le_of_ne hle (notDefiningCol_ne_definingCol ha (hcols j))
  · have hle : pnatAddNat n j.1 ≤ b := by
      have hnb_nat : (n : ℕ) + (m - 1) < (b : ℕ) := hnb
      have hj_lt : j.1 < m := j.2
      change (n : ℕ) + j.1 ≤ (b : ℕ)
      omega
    exact lt_of_le_of_ne hle (notDefiningCol_ne_definingCol hb (hcols j)).symm

/-- If between two not defining columns $a < b$ of $T^*$ there lie $m > 1$ consecutive defining
columns $n, \dots, n + m - 1$, then there is a singular $m \times m$ contiguous submatrix of $T^*$
in those columns whose main diagonal entries are the leading elements $p(r_0 + 1 + i)^2$. -/
theorem singular_submatrix_between_notDefiningCols {a b n : ℕ+} {m : ℕ}
    (hm : 1 < m) (han : a < n) (hnb : pnatAddNat n (m - 1) < b)
    (ha : IsNotDefiningCol a) (hb : IsNotDefiningCol b)
    (hcols : ∀ j : Fin m, IsDefiningCol (pnatAddNat n j.1)) :
    ∃ r₀ : ℕ+, (tStarContiguousSquare r₀ n m).det = 0 ∧
      ∀ i : Fin m, tMatrixStar (pnatAddNat r₀ i.1) (pnatAddNat n i.1) ∈ leadingSet ∧
        tMatrixStar (pnatAddNat r₀ i.1) (pnatAddNat n i.1) =
          shiftedPrime (pnatAddNat (r₀ + 1) i.1) ^ 2 := by
  have hm0 : 0 < m := by omega
  obtain ⟨hn1, _, _⟩ := defining_block_strictly_between hm han hnb ha hb hcols
  have hpn : (sixCoprimeSeq n).Prime :=
    ((isDefiningCol_iff_prime_and_one_lt n).mp (by simpa using hcols ⟨0, hm0⟩)).1
  obtain ⟨k, hk⟩ := exists_shiftedPrime_eq hpn (five_le_sixCoprimeSeq n)
  have hk1 : 1 < k := by
    by_contra hle
    have hkeq : k = 1 := le_antisymm (not_lt.mp hle) k.pos
    rw [hkeq, shiftedPrime_one, ← sixCoprimeSeq_one] at hk
    have hneq : n = 1 := sixCoprimeSeq_inj hk.symm
    exact absurd hneq hn1.ne'
  have hk1_nat : 1 < (k : ℕ) := hk1
  let r₀ : ℕ+ := ⟨(k : ℕ) - 1, by omega⟩
  have hr₀k : r₀ + 1 = k := Subtype.ext (by change (k : ℕ) - 1 + 1 = (k : ℕ); omega)
  have hdiag : ∀ i : ℕ, i < m → shiftedPrime (pnatAddNat k i) = sixCoprimeSeq (pnatAddNat n i) := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa using hk
    | succ i ih =>
      intro hi1
      have hi : i < m := by omega
      have ihi := ih hi
      obtain ⟨hp_next, _⟩ :=
        (isDefiningCol_iff_prime_and_one_lt (pnatAddNat n (i + 1))).mp (hcols ⟨i + 1, hi1⟩)
      obtain ⟨k', hk'⟩ :=
        exists_shiftedPrime_eq hp_next (five_le_sixCoprimeSeq (pnatAddNat n (i + 1)))
      have hlt_n : pnatAddNat n i < pnatAddNat n (i + 1) := by
        change (n : ℕ) + i < (n : ℕ) + (i + 1)
        omega
      have hlt_k : pnatAddNat k i < k' := by
        have hlt_p : shiftedPrime (pnatAddNat k i) < shiftedPrime k' := by
          rw [ihi, hk']
          exact sixCoprimeSeq_strictMono hlt_n
        exact shiftedPrime_strictMono.lt_iff_lt.mp hlt_p
      have hle_k' : pnatAddNat k (i + 1) ≤ k' := by
        change (k : ℕ) + (i + 1) ≤ (k' : ℕ)
        have hlt_nat : (k : ℕ) + i < (k' : ℕ) := hlt_k
        omega
      have heq_k' : pnatAddNat k (i + 1) = k' := by
        by_contra hne
        have hlt_mid : pnatAddNat k (i + 1) < k' := lt_of_le_of_ne hle_k' hne
        have hp_mid := shiftedPrime_prime (pnatAddNat k (i + 1))
        have hp5_mid := five_le_shiftedPrime (pnatAddNat k (i + 1))
        obtain ⟨h2, h3⟩ := not_dvd_two_three_of_prime_ge_five hp_mid hp5_mid
        obtain ⟨h, hh⟩ := exists_sixCoprime_of_not_dvd hp5_mid h2 h3
        obtain ⟨u, hu⟩ :=
          (mem_range_sixCoprimeSeq_iff (shiftedPrime (pnatAddNat k (i + 1)))).mpr ⟨h, hh.symm⟩
        have hlt_k1 : pnatAddNat k i < pnatAddNat k (i + 1) := by
          change (k : ℕ) + i < (k : ℕ) + (i + 1)
          omega
        have hu1 : pnatAddNat n i < u := by
          apply sixCoprimeSeq_strictMono.lt_iff_lt.mp
          rw [hu, ← ihi]
          exact shiftedPrime_strictMono hlt_k1
        have hu2 : u < pnatAddNat n (i + 1) := by
          apply sixCoprimeSeq_strictMono.lt_iff_lt.mp
          rw [hu, ← hk']
          exact shiftedPrime_strictMono hlt_mid
        have hu1_nat : (n : ℕ) + i < (u : ℕ) := hu1
        have hu2_nat : (u : ℕ) < (n : ℕ) + (i + 1) := hu2
        omega
      rw [heq_k', hk']
  refine ⟨r₀, ?_, fun i ↦ ?_⟩
  · have hsub : tStarContiguousSquare r₀ n m =
        tFiniteSubmatrix (pnatAddFinEmb (r₀ + 1) m) (pnatAddFinEmb n m) := by
      ext i j
      simp only [tStarContiguousSquare_apply, tFiniteSubmatrix_apply, tMatrixStar_apply,
        pnatAddFinEmb_apply]
      have hrow : pnatAddNat r₀ i.1 + 1 = pnatAddNat (r₀ + 1) i.1 := by
        apply Subtype.ext
        change ((r₀ : ℕ) + i.1) + 1 = ((r₀ : ℕ) + 1) + i.1
        omega
      rw [hrow]
    have hrank : (tStarContiguousSquare r₀ n m).rank = 1 := by
      rw [hsub]
      exact tFiniteSubmatrix_rank_eq_one hm0 hm0 _ _
    by_contra hdet
    have hrank_m := Matrix.rank_of_det_ne_zero hdet
    rw [Fintype.card_fin] at hrank_m
    omega
  · have hrow : pnatAddNat r₀ i.1 + 1 = pnatAddNat (r₀ + 1) i.1 := by
      apply Subtype.ext
      change ((r₀ : ℕ) + i.1) + 1 = ((r₀ : ℕ) + 1) + i.1
      omega
    have hsq' : tMatrixEntry (pnatAddNat (r₀ + 1) i.1) (pnatAddNat n i.1) =
        shiftedPrime (pnatAddNat (r₀ + 1) i.1) ^ 2 := by
      rw [tMatrixEntry_eq_shiftedPrime_mul_sixCoprimeSeq, hr₀k, hdiag i.1 i.2, sq]
    refine ⟨?_, ?_⟩
    · rw [tMatrixStar_apply, hrow, tMatrixEntry_mem_leadingSet_iff, isLeadingAt_iff]
      exact hsq'
    · rw [tMatrixStar_apply, hrow]
      exact hsq'

/-- There exist two columns $q_1 < q_2$ of $T^*$ consisting of not defining elements with no
defining columns strictly between them. -/
theorem exists_consecutive_notDefiningCols_no_defining_between :
    ∃ q₁ q₂ : ℕ+, q₁ < q₂ ∧ IsNotDefiningCol q₁ ∧ IsNotDefiningCol q₂ ∧
      ∀ c : ℕ+, q₁ < c → c < q₂ → ¬ IsDefiningCol c := by
  refine ⟨39, 40, by decide, ?_, ?_, fun c hc1 hc2 ↦ ?_⟩
  · rw [isNotDefiningCol_iff_all_notDefining]
    intro r
    rw [tMatrixEntry_mem_notDefiningSet_iff_not_mem_definingSet]
    intro hr
    have hp : (sixCoprimeSeq 39).Prime := prime_sixCoprimeSeq_of_exists_defining ⟨r, hr⟩
    have hval : sixCoprimeSeq 39 = 119 := by decide
    rw [hval] at hp
    exact absurd hp (by decide)
  · rw [isNotDefiningCol_iff_all_notDefining]
    intro r
    rw [tMatrixEntry_mem_notDefiningSet_iff_not_mem_definingSet]
    intro hr
    have hp : (sixCoprimeSeq 40).Prime := prime_sixCoprimeSeq_of_exists_defining ⟨r, hr⟩
    have hval : sixCoprimeSeq 40 = 121 := by decide
    rw [hval] at hp
    exact absurd hp (by decide)
  · have hc1_nat : 39 < (c : ℕ) := hc1
    have hc2_nat : (c : ℕ) < 40 := hc2
    omega

end Papers.arxiv_2012_15745
