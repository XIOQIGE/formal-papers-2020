module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Higgins, "Structural Equivalence
   in Graphs and Complete Skeletons", arXiv:2011.11839, https://arxiv.org/abs/2011.11839.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_11839.SEPGroup
public import PaperLib.GroupTheory.Order.Spectrum
public import PaperLib.GroupTheory.FiniteSimpleGroup.AlternatingPrimeGraph
public import PaperLib.NumberTheory.Analytic.ChebyshevWindow
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Nat.Nth

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.Tactic.NormNum.Prime

/-!
# Prime Graphs of SEP Groups and Iterated SEP Prime-Graph Series

This module formalizes Section 3 of Jonathan Higgins, *"Structural Equivalence in Graphs and
Complete Skeletons"* (`arXiv:2011.11839`):

1. **Consecutive prime inequality**: `nthPrime n` (1-indexed $n$-th prime $p_n$) satisfies
   $p_{n+1} \le p_n + p_{n-1}$ for all $n \ge 2$ (`nthPrime_succ_le_add`), proved from
   `Nat.four_le_card_primesInIcc_half_of_ge_twentynine` for $n \ge 8$ and explicit small checks.
2. **Prime graph of `SEP(Γ)` and class sizes**: `tildeGraph G`, `classCardinalities G`,
   `numEquivClasses G`, `largestClassSize G` ($\alpha$), and `secondLargestClassSize G` ($\beta$),
   together with `mem_primeSpectrum_sepGroup_iff` and **Theorem 3.1** (repaired multi-class
   bound using `secondLargestClassSize G`).
3. **Cliques and completeness**: **Theorem 3.2** ($k$-cliques for $k \ge 2$) and
   **Corollary 3.3** (completeness $\tilde{\Gamma} \cong K_n$ for $n \ge 2$).
4. **Iterated SEP prime graph series**: `sepPrimeStep`, `sepPrimeVerts`, `sepPrimeGraph`,
   `sepPrimeSupport`, `sepPrimeAdj`, `card_sepPrimeVerts_lt`, **Theorem 3.4** ($i \ge 2$),
   **Corollary 3.5**, and **Theorem 3.6** (`sepSeriesLength G`, uniqueness, and minimality).
-/

@[expose] public section

namespace Papers.arxiv_2011_11839

open SimpleGraph

/-! ### 1. 1-Indexed Primes and the Consecutive Prime Inequality -/

section Primes

/-- The `1`-indexed `n`-th prime number (`nthPrime 1 = 2`, `nthPrime 2 = 3`, ...). -/
noncomputable def nthPrime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

/-- Definitional expansion of `nthPrime`. -/
theorem nthPrime_def (n : ℕ) : nthPrime n = Nat.nth Nat.Prime (n - 1) :=
  rfl

/-- Every value `nthPrime n` is prime. -/
theorem prime_nthPrime (n : ℕ) : (nthPrime n).Prime :=
  Nat.prime_nth_prime (n - 1)

@[simp] theorem nthPrime_one : nthPrime 1 = 2 := Nat.nth_prime_zero_eq_two
@[simp] theorem nthPrime_two : nthPrime 2 = 3 := Nat.nth_prime_one_eq_three
@[simp] theorem nthPrime_three : nthPrime 3 = 5 := Nat.nth_prime_two_eq_five
@[simp] theorem nthPrime_four : nthPrime 4 = 7 := Nat.nth_prime_three_eq_seven
@[simp] theorem nthPrime_five : nthPrime 5 = 11 := Nat.nth_prime_four_eq_eleven

theorem nthPrime_six : nthPrime 6 = 13 := by
  rw [nthPrime_def, show (6 - 1 : ℕ) = Nat.count Nat.Prime 13 from by decide]
  exact Nat.nth_count (by norm_num)

theorem nthPrime_seven : nthPrime 7 = 17 := by
  rw [nthPrime_def, show (7 - 1 : ℕ) = Nat.count Nat.Prime 17 from by decide]
  exact Nat.nth_count (by norm_num)

theorem nthPrime_eight : nthPrime 8 = 19 := by
  rw [nthPrime_def, show (8 - 1 : ℕ) = Nat.count Nat.Prime 19 from by decide]
  exact Nat.nth_count (by norm_num)

/-- Strict monotonicity of `nthPrime` on positive indices `1 ≤ m`. -/
theorem nthPrime_lt_nthPrime {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    nthPrime m < nthPrime n :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

/-- Monotonicity of `nthPrime` on positive indices `1 ≤ m`. -/
theorem nthPrime_le_nthPrime {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    nthPrime m ≤ nthPrime n :=
  Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)

/-- Equivalence between `Nat.primesInIcc 2 M` and `Nat.primesLE M`. -/
theorem primesInIcc_two_eq_primesLE (M : ℕ) : Nat.primesInIcc 2 M = Nat.primesLE M := by
  rw [Nat.primesInIcc_def, Nat.primesLE_eq_filter_Icc_two]

/-- Cardinality of `Nat.primesInIcc 2 M` equals `Nat.count Nat.Prime (M + 1)`. -/
theorem card_primesInIcc_two_eq_count (M : ℕ) :
    (Nat.primesInIcc 2 M).card = Nat.count Nat.Prime (M + 1) := by
  rw [primesInIcc_two_eq_primesLE, Nat.primesLE_card_eq_primeCounting,
    Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting']

/-- Exact cardinality characterization for primes up to `M`: for `1 ≤ n`,
`|(Nat.primesInIcc 2 M)| = n` iff `nthPrime n ≤ M < nthPrime (n + 1)`. -/
theorem card_primesInIcc_eq_iff {n M : ℕ} (hn : 1 ≤ n) :
    (Nat.primesInIcc 2 M).card = n ↔ nthPrime n ≤ M ∧ M < nthPrime (n + 1) := by
  rw [Nat.eq_iff_le_and_ge, card_primesInIcc_two_eq_count]
  have h1 : n ≤ Nat.count Nat.Prime (M + 1) ↔ nthPrime n ≤ M := by
    have hlt : n ≤ Nat.count Nat.Prime (M + 1) ↔ n - 1 < Nat.count Nat.Prime (M + 1) := by
      omega
    rw [hlt, Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime, nthPrime_def]
    exact Nat.lt_add_one_iff
  have h2 : Nat.count Nat.Prime (M + 1) ≤ n ↔ M < nthPrime (n + 1) := by
    rw [Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime, nthPrime_def, Nat.add_sub_cancel]
    exact Nat.add_one_le_iff
  rw [h1, h2, and_comm]

/-- **Consecutive prime inequality** (`\cite{mathoverflow_primes}`): for every `n ≥ 2`,
`nthPrime (n + 1) ≤ nthPrime n + nthPrime (n - 1)`. -/
theorem nthPrime_succ_le_add {n : ℕ} (hn : 2 ≤ n) :
    nthPrime (n + 1) ≤ nthPrime n + nthPrime (n - 1) := by
  rcases lt_or_ge n 8 with hlt | h8
  · interval_cases n <;> simp [nthPrime_six, nthPrime_seven, nthPrime_eight]
  · set q := nthPrime (n - 1)
    have hq17 : 17 ≤ q := by
      simpa [nthPrime_seven] using nthPrime_le_nthPrime (by omega) (by omega : 7 ≤ n - 1)
    have h4 := Nat.four_le_card_primesInIcc_half_of_ge_twentynine (by omega : 29 ≤ 2 * q)
    rw [show (2 * q) / 2 + 1 = q + 1 from by omega] at h4
    have hle2q : nthPrime (n + 1) ≤ 2 * q := by
      by_contra hlt2q
      push Not at hlt2q
      have hsub : Nat.primesInIcc (q + 1) (2 * q) ⊆ {nthPrime n} := by
        intro p hp
        obtain ⟨hp_gt, hp_le, hp_prime⟩ := Nat.mem_primesInIcc.mp hp
        have h_lo : nthPrime n ≤ p := by
          rw [nthPrime_def, show n - 1 = (n - 1 - 1) + 1 from by omega,
            Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hp_prime]
          change nthPrime (n - 1) < p
          omega
        have h_hi : p ≤ nthPrime n := by
          rw [nthPrime_def]
          refine Nat.le_nth_of_lt_nth_succ ?_ hp_prime
          have hltp : p < nthPrime (n + 1) := hp_le.trans_lt hlt2q
          simpa [nthPrime_def, show n - 1 + 1 = n from by omega] using hltp
        exact Finset.mem_singleton.mpr (le_antisymm h_hi h_lo)
      have hcard1 := (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
      omega
    have hqn : q ≤ nthPrime n := nthPrime_le_nthPrime (by omega) (by omega)
    omega

end Primes

/-! ### 2. The Prime Graph `tildeGraph` and Class Cardinalities -/

section ClassSizes

variable {V : Type*} (G : SimpleGraph V)

/-- The prime graph $\tilde{\Gamma} = \Gamma_{\mathrm{SEP}(\Gamma)}$ of the SEP group of `G`. -/
abbrev tildeGraph : SimpleGraph (Monoid.primeSpectrum (sepGroup G)) :=
  Monoid.primeGraph (sepGroup G)

/-- Definitional expansion of `tildeGraph`. -/
theorem tildeGraph_def : tildeGraph G = Monoid.primeGraph (sepGroup G) := rfl

/-- Adjacency characterization in `tildeGraph G`. -/
theorem tildeGraph_adj_iff {p q : Monoid.primeSpectrum (sepGroup G)} :
    (tildeGraph G).Adj p q ↔
      (p : ℕ) ≠ (q : ℕ) ∧ (p : ℕ) * (q : ℕ) ∈ Monoid.orderSpectrum (sepGroup G) :=
  Iff.rfl

/-- Number of structural equivalence classes `s(G)` of a graph `G`. -/
noncomputable def numEquivClasses : ℕ :=
  Nat.card (Quotient (structuralEquivSetoid G))

/-- Definitional expansion of `numEquivClasses`. -/
theorem numEquivClasses_def :
    numEquivClasses G = Nat.card (Quotient (structuralEquivSetoid G)) := rfl

variable [Finite V]

/-- Sorted descending list of structural equivalence class cardinalities of `G`. -/
noncomputable def classCardinalities : List ℕ :=
  ((@Finset.univ (Quotient (structuralEquivSetoid G)) (Fintype.ofFinite _)).val.map
    (fun C ↦ Nat.card (ClassSubtype G C))).sort (· ≥ ·)

/-- Cardinality of the largest structural equivalence class of `G` (or `0` if `V` is empty). -/
noncomputable def largestClassSize : ℕ :=
  (classCardinalities G).headD 0

/-- Definitional expansion of `largestClassSize`. -/
theorem largestClassSize_def : largestClassSize G = (classCardinalities G).headD 0 := rfl

/-- Cardinality of the second largest structural equivalence class of `G` (or `0` if fewer than
two classes exist). -/
noncomputable def secondLargestClassSize : ℕ :=
  ((classCardinalities G).drop 1).headD 0

/-- Definitional expansion of `secondLargestClassSize`. -/
theorem secondLargestClassSize_def :
    secondLargestClassSize G = ((classCardinalities G).drop 1).headD 0 := rfl

private lemma classCardinalities_coe_eq :
    (classCardinalities G : Multiset ℕ) =
      (@Finset.univ (Quotient (structuralEquivSetoid G)) (Fintype.ofFinite _)).val.map
        (fun C ↦ Nat.card (ClassSubtype G C)) :=
  Multiset.sort_eq _ _

/-- The list `classCardinalities G` is sorted in descending order (`Pairwise (· ≥ ·)`). -/
theorem pairwise_classCardinalities : (classCardinalities G).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

/-- The length of `classCardinalities G` equals `numEquivClasses G`. -/
theorem length_classCardinalities : (classCardinalities G).length = numEquivClasses G := by
  let _ := Fintype.ofFinite (Quotient (structuralEquivSetoid G))
  dsimp only [classCardinalities, numEquivClasses]
  rw [Multiset.length_sort, Multiset.card_map, ← Finset.card_def, Finset.card_univ,
    ← Nat.card_eq_fintype_card]

/-- Every structural equivalence class has cardinality at least `1`. -/
theorem one_le_card_classSubtype (C : Quotient (structuralEquivSetoid G)) :
    1 ≤ Nat.card (ClassSubtype G C) := by
  obtain ⟨v, hv⟩ := Quotient.exists_rep C
  have : Nonempty (ClassSubtype G C) := ⟨⟨v, hv⟩⟩
  exact Nat.card_pos

/-- The sum of `classCardinalities G` equals `Nat.card V`. -/
theorem sum_classCardinalities : (classCardinalities G).sum = Nat.card V := by
  let instF := Fintype.ofFinite (Quotient (structuralEquivSetoid G))
  let _ := instF
  have hsum : (classCardinalities G).sum =
      ∑ C ∈ @Finset.univ _ instF, Nat.card (ClassSubtype G C) := by
    rw [← Multiset.sum_coe, classCardinalities_coe_eq G, Finset.sum_eq_multiset_sum]
  have heq : V ≃ Σ C : Quotient (structuralEquivSetoid G), ClassSubtype G C :=
    (Equiv.sigmaFiberEquiv (Quotient.mk (structuralEquivSetoid G))).symm
  rw [hsum, Nat.card_congr heq, Nat.card_sigma]

/-- When `V` is empty, `largestClassSize G = 0`. -/
theorem largestClassSize_of_isEmpty [IsEmpty V] : largestClassSize G = 0 := by
  have hq : IsEmpty (Quotient (structuralEquivSetoid G)) :=
    ⟨fun q ↦ Quotient.inductionOn q fun v ↦ IsEmpty.false v⟩
  have hlen : (classCardinalities G).length = 0 := by
    rw [length_classCardinalities, numEquivClasses, Nat.card_of_isEmpty]
  simp [largestClassSize, List.length_eq_zero_iff.mp hlen]

/-- When `V` is nonempty, `1 ≤ numEquivClasses G`. -/
theorem one_le_numEquivClasses [Nonempty V] : 1 ≤ numEquivClasses G := by
  have : Nonempty (Quotient (structuralEquivSetoid G)) :=
    ⟨Quotient.mk _ (Classical.arbitrary V)⟩
  exact Nat.card_pos

/-- Every structural equivalence class has size at most `largestClassSize G`. -/
theorem card_classSubtype_le_largestClassSize (C : Quotient (structuralEquivSetoid G)) :
    Nat.card (ClassSubtype G C) ≤ largestClassSize G := by
  have hmem : Nat.card (ClassSubtype G C) ∈ classCardinalities G := by
    rw [← Multiset.mem_coe, classCardinalities_coe_eq G]
    exact Multiset.mem_map.mpr ⟨C, @Finset.mem_univ _ (Fintype.ofFinite _) C, rfl⟩
  cases hlist : classCardinalities G with
  | nil => simp [hlist] at hmem
  | cons a t =>
    have hpw := (List.pairwise_cons.mp (hlist ▸ pairwise_classCardinalities G)).1
    have hhd : largestClassSize G = a := by simp [largestClassSize, hlist]
    rw [hhd]
    rcases List.mem_cons.mp (hlist ▸ hmem) with rfl | ht
    · exact le_rfl
    · exact hpw _ ht

/-- When `V` is nonempty, some equivalence class achieves `largestClassSize G`. -/
theorem exists_class_card_eq_largestClassSize [Nonempty V] :
    ∃ C : Quotient (structuralEquivSetoid G),
      Nat.card (ClassSubtype G C) = largestClassSize G := by
  have hlen : 0 < (classCardinalities G).length := by
    rw [length_classCardinalities]; exact one_le_numEquivClasses G
  cases hlist : classCardinalities G with
  | nil => simp [hlist] at hlen
  | cons a t =>
    have hmem : a ∈ (classCardinalities G : Multiset ℕ) :=
      Multiset.mem_coe.mpr (hlist ▸ List.mem_cons_self)
    rw [classCardinalities_coe_eq G, Multiset.mem_map] at hmem
    obtain ⟨C, _, hC⟩ := hmem
    exact ⟨C, hC.trans (by simp [largestClassSize, hlist])⟩

/-- `largestClassSize G` equals the supremum of all equivalence class cardinalities. -/
theorem largestClassSize_eq_sSup :
    largestClassSize G =
      sSup (Set.range fun C : Quotient (structuralEquivSetoid G) ↦
        Nat.card (ClassSubtype G C)) := by
  by_cases hne : Nonempty V
  · have : Nonempty (Quotient (structuralEquivSetoid G)) := ⟨Quotient.mk _ hne.some⟩
    refine le_antisymm ?_ (csSup_le (Set.range_nonempty _) ?_)
    · obtain ⟨C, hC⟩ := exists_class_card_eq_largestClassSize G
      exact hC ▸ le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨C, rfl⟩
    · rintro _ ⟨C, rfl⟩
      exact card_classSubtype_le_largestClassSize G C
  · have hemp : IsEmpty V := not_nonempty_iff.mp hne
    have hq : IsEmpty (Quotient (structuralEquivSetoid G)) :=
      ⟨fun q ↦ Quotient.inductionOn q fun v ↦ hemp.false v⟩
    rw [largestClassSize_of_isEmpty G]
    simp [Set.range_eq_empty]

/-- `largestClassSize G ≤ Nat.card V`. -/
theorem largestClassSize_le_card : largestClassSize G ≤ Nat.card V := by
  by_cases hne : Nonempty V
  · obtain ⟨C, hC⟩ := exists_class_card_eq_largestClassSize G
    rw [← hC]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  · have hemp : IsEmpty V := not_nonempty_iff.mp hne
    rw [largestClassSize_of_isEmpty G]
    exact Nat.zero_le _

/-- `secondLargestClassSize G ≤ largestClassSize G`. -/
theorem secondLargestClassSize_le_largestClassSize :
    secondLargestClassSize G ≤ largestClassSize G := by
  cases hlist : classCardinalities G with
  | nil => simp [secondLargestClassSize, largestClassSize, hlist]
  | cons a t =>
    cases t with
    | nil => simp [secondLargestClassSize, hlist]
    | cons b t' =>
      have hpw := (List.pairwise_cons.mp (hlist ▸ pairwise_classCardinalities G)).1
      simpa [secondLargestClassSize, largestClassSize, hlist] using hpw b List.mem_cons_self

/-- When `2 ≤ numEquivClasses G`, there exist distinct equivalence classes `C₁ ≠ C₂` realizing
`largestClassSize G` and `secondLargestClassSize G`, and every class `C ≠ C₁` has size at most
`secondLargestClassSize G`. -/
theorem exists_classes_card_eq_largest_secondLargest (h2 : 2 ≤ numEquivClasses G) :
    ∃ C₁ C₂ : Quotient (structuralEquivSetoid G), C₁ ≠ C₂ ∧
      Nat.card (ClassSubtype G C₁) = largestClassSize G ∧
      Nat.card (ClassSubtype G C₂) = secondLargestClassSize G ∧
      ∀ C : Quotient (structuralEquivSetoid G),
        C ≠ C₁ → Nat.card (ClassSubtype G C) ≤ secondLargestClassSize G := by
  classical
  let instF := Fintype.ofFinite (Quotient (structuralEquivSetoid G))
  let _ := instF
  have hlen : 2 ≤ (classCardinalities G).length := by rwa [length_classCardinalities]
  cases hlist : classCardinalities G with
  | nil => simp [hlist] at hlen
  | cons a t =>
    cases t with
    | nil => simp [hlist] at hlen
    | cons b t' =>
      have hcoe := classCardinalities_coe_eq G
      rw [hlist] at hcoe
      have hma : a ∈ ((a :: b :: t' : List ℕ) : Multiset ℕ) :=
        Multiset.mem_coe.mpr List.mem_cons_self
      rw [hcoe, Multiset.mem_map] at hma
      obtain ⟨C₁, hC₁mem, hC₁⟩ := hma
      let m := (@Finset.univ _ instF).val
      have hm_eq : m = C₁ ::ₘ m.erase C₁ := (Multiset.cons_erase hC₁mem).symm
      have hcons : a ::ₘ (b ::ₘ (t' : Multiset ℕ)) = a ::ₘ (m.erase C₁).map
          (fun C ↦ Nat.card (ClassSubtype G C)) := by
        calc a ::ₘ (b ::ₘ (t' : Multiset ℕ))
            = m.map (fun C ↦ Nat.card (ClassSubtype G C)) := hcoe
          _ = (C₁ ::ₘ m.erase C₁).map (fun C ↦ Nat.card (ClassSubtype G C)) := by
            conv_lhs => rw [hm_eq]
          _ = a ::ₘ (m.erase C₁).map (fun C ↦ Nat.card (ClassSubtype G C)) := by
            rw [Multiset.map_cons, hC₁]
      have htail : (b ::ₘ (t' : Multiset ℕ)) =
          (m.erase C₁).map (fun C ↦ Nat.card (ClassSubtype G C)) :=
        Multiset.cons_inj_right _ |>.mp hcons
      have hmb : b ∈ (b ::ₘ (t' : Multiset ℕ)) := Multiset.mem_cons_self _ _
      rw [htail, Multiset.mem_map] at hmb
      obtain ⟨C₂, hC₂mem, hC₂⟩ := hmb
      have hC₂_ne : C₁ ≠ C₂ := by
        intro heq; subst heq
        exact (Multiset.nodup_cons.mp (hm_eq ▸ (@Finset.univ _ instF).nodup)).1 hC₂mem
      have hpw2 := (List.pairwise_cons.mp
        ((List.pairwise_cons.mp (hlist ▸ pairwise_classCardinalities G)).2)).1
      refine ⟨C₁, C₂, hC₂_ne, ?_, ?_, fun C hCC₁ ↦ ?_⟩
      · simpa [largestClassSize, hlist] using hC₁
      · simpa [secondLargestClassSize, hlist] using hC₂
      · have hCin : Nat.card (ClassSubtype G C) ∈ (b ::ₘ (t' : Multiset ℕ)) := by
          rw [htail]
          exact Multiset.mem_map.mpr ⟨C, (Multiset.mem_erase_of_ne hCC₁).mpr
            (@Finset.mem_univ _ instF C), rfl⟩
        simp only [secondLargestClassSize, hlist, List.drop_succ_cons, List.drop_zero,
          List.headD_cons]
        rcases Multiset.mem_cons.mp hCin with hEq | hIn
        · exact hEq.le
        · exact hpw2 _ (Multiset.mem_coe.mp hIn)

/-- When `2 ≤ numEquivClasses G`, `largestClassSize G + secondLargestClassSize G ≤ Nat.card V`. -/
theorem largestClassSize_add_secondLargestClassSize_le_card (h2 : 2 ≤ numEquivClasses G) :
    largestClassSize G + secondLargestClassSize G ≤ Nat.card V := by
  have hlen : 2 ≤ (classCardinalities G).length := by rwa [length_classCardinalities]
  cases hlist : classCardinalities G with
  | nil => simp [hlist] at hlen
  | cons a t =>
    cases t with
    | nil => simp [hlist] at hlen
    | cons b t' =>
      have hsum := sum_classCardinalities G
      rw [hlist, List.sum_cons, List.sum_cons] at hsum
      simp only [largestClassSize, secondLargestClassSize, hlist, List.headD_cons,
        List.drop_succ_cons, List.drop_zero]
      omega

end ClassSizes

/-! ### 3. Prime Spectrum and Adjacency Characterization of `tildeGraph` (Theorem 3.1) -/

section Theorem31

variable {V : Type*} (G : SimpleGraph V) [Finite V]

private lemma equiv_fin_natCard (α : Type*) [Finite α] : Nonempty (α ≃ Fin (Nat.card α)) := by
  let _ := Fintype.ofFinite α
  exact ⟨Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := α)).symm⟩

private lemma perm_mem_primeSpectrum_iff (α : Type*) [Finite α] {p : ℕ} :
    p ∈ Monoid.primeSpectrum (Equiv.Perm α) ↔ p.Prime ∧ p ≤ Nat.card α := by
  obtain ⟨e⟩ := equiv_fin_natCard α
  rw [e.permCongrHom.primeSpectrum_eq, Equiv.Perm.mem_primeSpectrum_iff]

private lemma perm_mul_mem_orderSpectrum_iff (α : Type*) [Finite α] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    p * q ∈ Monoid.orderSpectrum (Equiv.Perm α) ↔ p + q ≤ Nat.card α := by
  obtain ⟨e⟩ := equiv_fin_natCard α
  rw [e.permCongrHom.orderSpectrum_eq]
  constructor
  · rintro ⟨σ, _, hord⟩
    have hsum : σ.cycleType.sum ≤ Nat.card α := by
      simpa [Fintype.card_fin] using Equiv.Perm.sum_cycleType_le σ
    have hdvd : ∀ c ∈ σ.cycleType, c = p ∨ c = q ∨ c = p * q := by
      intro c hc
      have hc2 : 2 ≤ c := Equiv.Perm.two_le_of_mem_cycleType hc
      have hcdvd : c ∣ p * q := hord ▸ Equiv.Perm.dvd_of_mem_cycleType hc
      by_cases hcp : p ∣ c
      · obtain ⟨k, rfl⟩ := hcp
        rcases (Nat.dvd_prime hq).mp ((Nat.mul_dvd_mul_iff_left hp.pos).mp hcdvd) with rfl | rfl
        · exact Or.inl (mul_one p)
        · exact Or.inr (Or.inr rfl)
      · have hcq : c ∣ q := (hp.coprime_iff_not_dvd.mpr hcp).symm.dvd_of_dvd_mul_left hcdvd
        exact Or.inr (Or.inl (((Nat.dvd_prime hq).mp hcq).resolve_left (by omega)))
    by_cases hmul : p * q ∈ σ.cycleType
    · have hp2 : 2 ≤ p := hp.two_le
      have hq2 : 2 ≤ q := hq.two_le
      have hpq_le : p + q ≤ p * q := by nlinarith
      exact hpq_le.trans ((Multiset.le_sum_of_mem hmul).trans hsum)
    · have htwo : ∀ c ∈ σ.cycleType, c = p ∨ c = q := fun c hc ↦
        (hdvd c hc).elim Or.inl fun h ↦ h.elim Or.inr fun heq ↦ absurd (heq ▸ hc) hmul
      have hp_mem : p ∈ σ.cycleType := by
        by_contra hpnot
        have hdvdq : σ.cycleType.lcm ∣ q := Multiset.lcm_dvd.mpr fun c hc ↦
          (htwo c hc).elim (fun h ↦ absurd (h ▸ hc) hpnot) (fun h ↦ h ▸ dvd_refl q)
        rw [Equiv.Perm.lcm_cycleType, hord] at hdvdq
        exact hp.not_dvd_one ((Nat.mul_dvd_mul_iff_right hq.pos).mp (by simpa using hdvdq))
      have hq_mem : q ∈ σ.cycleType := by
        by_contra hqnot
        have hdvdp : σ.cycleType.lcm ∣ p := Multiset.lcm_dvd.mpr fun c hc ↦
          (htwo c hc).elim (fun h ↦ h ▸ dvd_refl p) (fun h ↦ absurd (h ▸ hc) hqnot)
        rw [Equiv.Perm.lcm_cycleType, hord] at hdvdp
        exact hq.not_dvd_one ((Nat.mul_dvd_mul_iff_left hp.pos).mp (by simpa using hdvdp))
      have hq_erase : q ∈ σ.cycleType.erase p := (Multiset.mem_erase_of_ne hpq.symm).mpr hq_mem
      have hsum_eq : σ.cycleType.sum = p + (σ.cycleType.erase p).sum := by
        rw [← Multiset.sum_cons, Multiset.cons_erase hp_mem]
      have hq_le : q ≤ (σ.cycleType.erase p).sum := Multiset.le_sum_of_mem hq_erase
      omega
  · intro hle
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin (Nat.card α)), σ.cycleType = p ::ₘ q ::ₘ 0 :=
      (Equiv.Perm.exists_with_cycleType_iff (Fin (Nat.card α))).mpr
        ⟨by simp [hle], fun a ha ↦ by
          simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha
          rcases ha with rfl | rfl <;> [exact hp.two_le; exact hq.two_le]⟩
    have hord : orderOf σ = p * q := by
      rw [← Equiv.Perm.lcm_cycleType, hσ]
      simp only [Multiset.lcm_cons, Multiset.lcm_zero, lcm_eq_nat_lcm, Nat.lcm_one_right]
      exact ((Nat.coprime_primes hp hq).mpr hpq).lcm_eq_mul
    exact ⟨σ, isOfFinOrder_of_finite σ, hord⟩

private lemma prime_dvd_finset_lcm {ι : Type*} (s : Finset ι) (f : ι → ℕ) {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ s.lcm f) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.lcm_empty] at hdvd; exact absurd hdvd hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.lcm_insert] at hdvd
    have hdiv : lcm (f a) (s.lcm f) ∣ f a * s.lcm f := by
      rw [lcm_eq_nat_lcm]; exact Nat.lcm_dvd_mul _ _
    rcases hp.dvd_mul.mp (hdvd.trans hdiv) with hfa | hs
    · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
    · obtain ⟨i, hi, hfi⟩ := ih hs; exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩

/-- Vertex set characterization for `tildeGraph G`: a natural number `p` belongs to
`Monoid.primeSpectrum (sepGroup G)` iff `p` is prime and `p ≤ largestClassSize G`. -/
theorem mem_primeSpectrum_sepGroup_iff {p : ℕ} :
    p ∈ Monoid.primeSpectrum (sepGroup G) ↔ p.Prime ∧ p ≤ largestClassSize G := by
  let _ := Fintype.ofFinite (Quotient (structuralEquivSetoid G))
  rw [(sepGroupMulEquivPi G).primeSpectrum_eq]
  have : Finite (Π C : Quotient (structuralEquivSetoid G),
      Equiv.Perm (ClassSubtype G C)) := inferInstance
  rw [Group.mem_primeSpectrum_iff_dvd_natCard, Nat.card_pi]
  simp_rw [Nat.card_perm]
  constructor
  · rintro ⟨hp, hdvd⟩
    obtain ⟨C, _, hC⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
    exact ⟨hp, (hp.dvd_factorial.mp hC).trans (card_classSubtype_le_largestClassSize G C)⟩
  · rintro ⟨hp, hle⟩
    have hne : Nonempty V := by
      by_contra h
      have hemp : IsEmpty V := not_nonempty_iff.mp h
      have h0 := largestClassSize_of_isEmpty G
      have := hp.two_le
      omega
    obtain ⟨C, hC⟩ := exists_class_card_eq_largestClassSize G
    exact ⟨hp, dvd_trans (hp.dvd_factorial.mpr (hle.trans_eq hC.symm))
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ C))⟩

private lemma nonempty_of_mem_primeSpectrum {p : ℕ}
    (hp : p ∈ Monoid.primeSpectrum (sepGroup G)) : Nonempty V := by
  have hle := ((mem_primeSpectrum_sepGroup_iff G).mp hp).2
  have hp2 := hp.2.two_le
  by_contra h
  have hemp : IsEmpty V := not_nonempty_iff.mp h
  have := largestClassSize_of_isEmpty G
  omega

/-- The prime spectrum of `sepGroup G` equals `(Nat.primesInIcc 2 (largestClassSize G))`. -/
theorem primeSpectrum_sepGroup_eq_primesInIcc :
    Monoid.primeSpectrum (sepGroup G) =
      (Nat.primesInIcc 2 (largestClassSize G) : Set ℕ) := by
  ext p
  rw [mem_primeSpectrum_sepGroup_iff, Finset.mem_coe, Nat.mem_primesInIcc]
  exact ⟨fun ⟨hp, hle⟩ ↦ ⟨hp.two_le, hle, hp⟩, fun ⟨_, hle, hp⟩ ↦ ⟨hp, hle⟩⟩

/-- Cardinality of `Monoid.primeSpectrum (sepGroup G)`. -/
theorem card_primeSpectrum_sepGroup :
    Nat.card (Monoid.primeSpectrum (sepGroup G)) =
      (Nat.primesInIcc 2 (largestClassSize G)).card := by
  rw [primeSpectrum_sepGroup_eq_primesInIcc G, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- Sufficient sum condition for an edge in `tildeGraph G`: distinct primes with
`p + q ≤ largestClassSize G` are always adjacent in `tildeGraph G`. -/
theorem tildeGraph_adj_of_add_le {p q : Monoid.primeSpectrum (sepGroup G)}
    (hne : (p : ℕ) ≠ (q : ℕ)) (hle : (p : ℕ) + (q : ℕ) ≤ largestClassSize G) :
    (tildeGraph G).Adj p q := by
  classical
  have := nonempty_of_mem_primeSpectrum G p.2
  obtain ⟨C, hC⟩ := exists_class_card_eq_largestClassSize G
  obtain ⟨σ, _, hord⟩ :=
    (perm_mul_mem_orderSpectrum_iff (ClassSubtype G C) p.2.2 q.2.2 hne).mpr (hle.trans_eq hC.symm)
  rw [tildeGraph_adj_iff, (sepGroupMulEquivPi G).orderSpectrum_eq]
  refine ⟨hne, Pi.mulSingle C σ, isOfFinOrder_of_finite _, ?_⟩
  rw [orderOf_piMulSingle, hord]

/-- **Theorem 3.1 (single-class case)**:
if `G` has only one structural equivalence class (`numEquivClasses G = 1`), then two primes
`p, q` in `tildeGraph G` are adjacent iff `p ≠ q` and `p + q ≤ largestClassSize G`. -/
theorem tildeGraph_adj_iff_of_numEquivClasses_eq_one (h1 : numEquivClasses G = 1)
    (p q : Monoid.primeSpectrum (sepGroup G)) :
    (tildeGraph G).Adj p q ↔
      (p : ℕ) ≠ (q : ℕ) ∧ (p : ℕ) + (q : ℕ) ≤ largestClassSize G := by
  constructor
  · rintro ⟨hne, hmul⟩
    refine ⟨hne, ?_⟩
    rw [(sepGroupMulEquivPi G).orderSpectrum_eq] at hmul
    obtain ⟨π, _, hord⟩ := hmul
    have := nonempty_of_mem_primeSpectrum G p.2
    let _ := Fintype.ofFinite (Quotient (structuralEquivSetoid G))
    have hsub : Subsingleton (Quotient (structuralEquivSetoid G)) :=
      Fintype.card_le_one_iff_subsingleton.mp
        (by rw [← Nat.card_eq_fintype_card]; exact h1.le)
    obtain ⟨C₀, hC₀⟩ := exists_class_card_eq_largestClassSize G
    have huniv : (Finset.univ : Finset (Quotient (structuralEquivSetoid G))) = {C₀} := by
      ext C; simp [Subsingleton.elim C C₀]
    have hordC : orderOf (π C₀) = (p : ℕ) * (q : ℕ) := by
      rw [← hord, Pi.orderOf, huniv, Finset.lcm_singleton, normalize_eq]
    have hmem : (p : ℕ) * (q : ℕ) ∈ Monoid.orderSpectrum (Equiv.Perm (ClassSubtype G C₀)) :=
      ⟨π C₀, isOfFinOrder_of_finite _, hordC⟩
    rwa [perm_mul_mem_orderSpectrum_iff (ClassSubtype G C₀) p.2.2 q.2.2 hne, hC₀] at hmem
  · rintro ⟨hne, hle⟩
    exact tildeGraph_adj_of_add_le G hne hle

private lemma tildeGraph_adj_of_classes_le {C₁ C₂ : Quotient (structuralEquivSetoid G)}
    (hC : C₁ ≠ C₂) {p q : Monoid.primeSpectrum (sepGroup G)} (hne : (p : ℕ) ≠ (q : ℕ))
    (hp : (p : ℕ) ≤ Nat.card (ClassSubtype G C₁))
    (hq : (q : ℕ) ≤ Nat.card (ClassSubtype G C₂)) :
    (tildeGraph G).Adj p q := by
  classical
  let _ := Fintype.ofFinite (Quotient (structuralEquivSetoid G))
  obtain ⟨⟨σ₁, _, hσ₁⟩, _⟩ := (perm_mem_primeSpectrum_iff (ClassSubtype G C₁)).mpr ⟨p.2.2, hp⟩
  obtain ⟨⟨σ₂, _, hσ₂⟩, _⟩ := (perm_mem_primeSpectrum_iff (ClassSubtype G C₂)).mpr ⟨q.2.2, hq⟩
  let π : Π C : Quotient (structuralEquivSetoid G), Equiv.Perm (ClassSubtype G C) :=
    Pi.mulSingle C₁ σ₁ * Pi.mulSingle C₂ σ₂
  have h1 : π C₁ = σ₁ := by
    simp [π, Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hC]
  have h2 : π C₂ = σ₂ := by
    simp [π, Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hC.symm]
  have hordπ : orderOf π = (p : ℕ) * (q : ℕ) := by
    have hleft : orderOf π ∣ (p : ℕ) * (q : ℕ) := by
      rw [Pi.orderOf]
      refine Finset.lcm_dvd fun C _ ↦ ?_
      by_cases hc1 : C = C₁
      · subst hc1; rw [h1, hσ₁]; exact dvd_mul_right _ _
      · by_cases hc2 : C = C₂
        · subst hc2; rw [h2, hσ₂]; exact dvd_mul_left _ _
        · have hc3 : π C = 1 := by
            simp [π, Pi.mul_apply, Pi.mulSingle_eq_of_ne hc1, Pi.mulSingle_eq_of_ne hc2]
          rw [hc3, orderOf_one]; exact one_dvd _
    have hp_dvd : (p : ℕ) ∣ orderOf π := by
      rw [Pi.orderOf, ← hσ₁, ← h1]; exact Finset.dvd_lcm (Finset.mem_univ C₁)
    have hq_dvd : (q : ℕ) ∣ orderOf π := by
      rw [Pi.orderOf, ← hσ₂, ← h2]; exact Finset.dvd_lcm (Finset.mem_univ C₂)
    exact Nat.dvd_antisymm hleft
      (((Nat.coprime_primes p.2.2 q.2.2).mpr hne).mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd)
  rw [tildeGraph_adj_iff, (sepGroupMulEquivPi G).orderSpectrum_eq]
  exact ⟨hne, π, isOfFinOrder_of_finite _, hordπ⟩

/-- **Theorem 3.1 (multi-class case, repaired)**:
if `G` has at least two structural equivalence classes (`2 ≤ numEquivClasses G`), then two
primes `p, q` in `tildeGraph G` are adjacent iff `p ≠ q` and either
`p + q ≤ largestClassSize G`, or
`max p q ≤ largestClassSize G ∧ min p q ≤ secondLargestClassSize G`. -/
theorem tildeGraph_adj_iff_of_two_le_numEquivClasses (h2 : 2 ≤ numEquivClasses G)
    (p q : Monoid.primeSpectrum (sepGroup G)) :
    (tildeGraph G).Adj p q ↔
      (p : ℕ) ≠ (q : ℕ) ∧
        ((p : ℕ) + (q : ℕ) ≤ largestClassSize G ∨
          (max (p : ℕ) (q : ℕ) ≤ largestClassSize G ∧
            min (p : ℕ) (q : ℕ) ≤ secondLargestClassSize G)) := by
  let _ := Fintype.ofFinite (Quotient (structuralEquivSetoid G))
  obtain ⟨C₁, C₂, hC₁₂, hC₁, hC₂, hrest⟩ :=
    exists_classes_card_eq_largest_secondLargest G h2
  constructor
  · rintro ⟨hne, hmul⟩
    refine ⟨hne, ?_⟩
    rw [(sepGroupMulEquivPi G).orderSpectrum_eq] at hmul
    obtain ⟨π, _, hord⟩ := hmul
    have hlcm : Finset.univ.lcm (fun C ↦ orderOf (π C)) = (p : ℕ) * (q : ℕ) := by
      simpa [Pi.orderOf] using hord
    obtain ⟨Cp, _, hCp⟩ := prime_dvd_finset_lcm _ _ p.2.2 (hlcm ▸ dvd_mul_right _ _)
    obtain ⟨Cq, _, hCq⟩ := prime_dvd_finset_lcm _ _ q.2.2 (hlcm ▸ dvd_mul_left _ _)
    by_cases hCeq : Cp = Cq
    · subst hCeq
      have hcop : Nat.Coprime (p : ℕ) (q : ℕ) := (Nat.coprime_primes p.2.2 q.2.2).mpr hne
      have hordCp : orderOf (π Cp) = (p : ℕ) * (q : ℕ) := Nat.dvd_antisymm
        (hlcm ▸ Finset.dvd_lcm (Finset.mem_univ Cp)) (hcop.mul_dvd_of_dvd_of_dvd hCp hCq)
      have hmem : (p : ℕ) * (q : ℕ) ∈ Monoid.orderSpectrum (Equiv.Perm (ClassSubtype G Cp)) :=
        ⟨π Cp, isOfFinOrder_of_finite _, hordCp⟩
      rw [perm_mul_mem_orderSpectrum_iff (ClassSubtype G Cp) p.2.2 q.2.2 hne] at hmem
      exact Or.inl (hmem.trans (card_classSubtype_le_largestClassSize G Cp))
    · have hp_le := ((perm_mem_primeSpectrum_iff (ClassSubtype G Cp)).mp
        ((Group.mem_primeSpectrum_iff_dvd_natCard).mpr
          ⟨p.2.2, hCp.trans (orderOf_dvd_natCard _)⟩)).2
      have hq_le := ((perm_mem_primeSpectrum_iff (ClassSubtype G Cq)).mp
        ((Group.mem_primeSpectrum_iff_dvd_natCard).mpr
          ⟨q.2.2, hCq.trans (orderOf_dvd_natCard _)⟩)).2
      refine Or.inr ⟨max_le ((mem_primeSpectrum_sepGroup_iff G).mp p.2).2
        ((mem_primeSpectrum_sepGroup_iff G).mp q.2).2, ?_⟩
      by_cases hp1 : Cp = C₁
      · exact min_le_of_right_le (hq_le.trans (hrest Cq fun h ↦ hCeq (hp1.trans h.symm)))
      · exact min_le_of_left_le (hp_le.trans (hrest Cp hp1))
  · rintro ⟨hne, hadd | ⟨hmax, hmin⟩⟩
    · exact tildeGraph_adj_of_add_le G hne hadd
    · rcases le_total (p : ℕ) (q : ℕ) with hpq | hqp
      · rw [max_eq_right hpq] at hmax
        rw [min_eq_left hpq] at hmin
        exact tildeGraph_adj_of_classes_le G hC₁₂.symm hne
          (hmin.trans_eq hC₂.symm) (hmax.trans_eq hC₁.symm)
      · rw [max_eq_left hqp] at hmax
        rw [min_eq_right hqp] at hmin
        exact tildeGraph_adj_of_classes_le G hC₁₂ hne
          (hmax.trans_eq hC₁.symm) (hmin.trans_eq hC₂.symm)

/-- **Theorem 3.1 (ordered form for `q < p`)**: for `2 ≤ numEquivClasses G` and `(q : ℕ) < p`,
`p` and `q` are adjacent in `tildeGraph G` iff `p + q ≤ largestClassSize G` or
`p ≤ largestClassSize G ∧ q ≤ secondLargestClassSize G`. -/
theorem tildeGraph_adj_iff_of_lt (h2 : 2 ≤ numEquivClasses G)
    {p q : Monoid.primeSpectrum (sepGroup G)} (hqp : (q : ℕ) < (p : ℕ)) :
    (tildeGraph G).Adj p q ↔
      (p : ℕ) + (q : ℕ) ≤ largestClassSize G ∨
        ((p : ℕ) ≤ largestClassSize G ∧ (q : ℕ) ≤ secondLargestClassSize G) := by
  rw [tildeGraph_adj_iff_of_two_le_numEquivClasses G h2 p q,
    max_eq_left hqp.le, min_eq_right hqp.le]
  exact and_iff_right hqp.ne'

end Theorem31

/-! ### 4. Cliques and Completeness of `tildeGraph` (Theorem 3.2 & Corollary 3.3) -/

section Theorem32AndCorollary33

variable {V : Type*} (G : SimpleGraph V) [Finite V]

private lemma nthPrime_le_of_sortedLT {l : List ℕ} (hs : l.SortedLT)
    (hp : ∀ x ∈ l, x.Prime) {j : ℕ} (hj : j < l.length) :
    nthPrime (j + 1) ≤ l[j] := by
  induction j with
  | zero => rw [nthPrime_one]; exact (hp _ (List.getElem_mem hj)).two_le
  | succ j ih =>
    have hlt : l[j] < l[j + 1] := hs.getElem_lt_getElem_of_lt (by omega)
    have hprev := ih (by omega)
    rw [nthPrime_def, Nat.add_sub_cancel,
      Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime (hp _ (List.getElem_mem hj))]
    change nthPrime (j + 1) < l[j + 1]
    omega

omit [Finite V] in
private lemma exists_pair_ge_nthPrime_of_isNClique {k : ℕ} (hk : 2 ≤ k)
    {s : Finset (Monoid.primeSpectrum (sepGroup G))} (hs : (tildeGraph G).IsNClique k s) :
    ∃ u v : Monoid.primeSpectrum (sepGroup G),
      u ∈ s ∧ v ∈ s ∧ (v : ℕ) < (u : ℕ) ∧
        nthPrime k ≤ (u : ℕ) ∧ nthPrime (k - 1) ≤ (v : ℕ) := by
  let t : Finset ℕ := s.image Subtype.val
  have htcard : t.card = k := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hs.card_eq]
  let l : List ℕ := t.sort (· ≤ ·)
  have hlen : l.length = k := by rw [Finset.length_sort, htcard]
  have hsorted : l.SortedLT := Finset.sortedLT_sort t
  have hprime : ∀ x ∈ l, x.Prime := by
    intro x hx; rw [Finset.mem_sort] at hx
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx; exact w.2.2
  have hk1 : k - 1 < l.length := by omega
  have hk2 : k - 2 < l.length := by omega
  obtain ⟨u, hus, hu⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp (List.getElem_mem hk1))
  obtain ⟨v, hvs, hv⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp (List.getElem_mem hk2))
  have hvu : l[k - 2] < l[k - 1] := hsorted.getElem_lt_getElem_of_lt (by omega)
  have hle1 : nthPrime k ≤ l[k - 1] := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using nthPrime_le_of_sortedLT hsorted hprime hk1
  have hle2 : nthPrime (k - 1) ≤ l[k - 2] := by
    simpa [show k - 2 + 1 = k - 1 from by omega] using
      nthPrime_le_of_sortedLT hsorted hprime hk2
  exact ⟨u, v, hus, hvs, by rw [hu, hv]; exact hvu, hu ▸ hle1, hv ▸ hle2⟩

private lemma exists_isNClique_of_le_largest {k : ℕ}
    (hle_max : nthPrime k ≤ largestClassSize G)
    (hadj : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ k →
      ∀ (hi : nthPrime i ∈ Monoid.primeSpectrum (sepGroup G))
        (hj : nthPrime j ∈ Monoid.primeSpectrum (sepGroup G)),
        (tildeGraph G).Adj ⟨nthPrime i, hi⟩ ⟨nthPrime j, hj⟩) :
    ∃ s : Finset (Monoid.primeSpectrum (sepGroup G)), (tildeGraph G).IsNClique k s := by
  have hmem : ∀ i ∈ Finset.Icc 1 k, nthPrime i ∈ Monoid.primeSpectrum (sepGroup G) := by
    intro i hi
    obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
    exact (mem_primeSpectrum_sepGroup_iff G).mpr
      ⟨prime_nthPrime i, (nthPrime_le_nthPrime hi1 hik).trans hle_max⟩
  let f : Fin k → Monoid.primeSpectrum (sepGroup G) := fun i ↦
    ⟨nthPrime (i.1 + 1), hmem (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have heq : nthPrime (i.1 + 1) = nthPrime (j.1 + 1) := congrArg Subtype.val hij
    rcases lt_trichotomy i.1 j.1 with hlt | heq' | hgt
    · exact absurd heq (nthPrime_lt_nthPrime (by omega) (by omega)).ne
    · exact Fin.ext heq'
    · exact absurd heq.symm (nthPrime_lt_nthPrime (by omega) (by omega)).ne
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    have hij : i.1 ≠ j.1 := fun h ↦ hxy (congrArg f (Fin.ext h))
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hadj (i.1 + 1) (j.1 + 1) (by omega) (by omega) (by omega) _ _
    · exact (hadj (j.1 + 1) (i.1 + 1) (by omega) (by omega) (by omega) _ _).symm
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

/-- **Theorem 3.2 (single-class case)**:
when `numEquivClasses G = 1`, `tildeGraph G` contains a `k`-clique (for `k ≥ 2`) iff
`nthPrime k + nthPrime (k - 1) ≤ largestClassSize G`. -/
theorem exists_isNClique_tildeGraph_iff_of_numEquivClasses_eq_one
    (h1 : numEquivClasses G = 1) {k : ℕ} (hk : 2 ≤ k) :
    (∃ s : Finset (Monoid.primeSpectrum (sepGroup G)), (tildeGraph G).IsNClique k s) ↔
      nthPrime k + nthPrime (k - 1) ≤ largestClassSize G := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨u, v, hus, hvs, hvu, hu, hv⟩ := exists_pair_ge_nthPrime_of_isNClique G hk hs
    have hadj : (tildeGraph G).Adj u v := hs.isClique hus hvs (fun h ↦ hvu.ne' (congrArg _ h))
    rw [tildeGraph_adj_iff_of_numEquivClasses_eq_one G h1] at hadj
    omega
  · intro hle
    refine exists_isNClique_of_le_largest G (by omega) fun i j hi hij hj _ _ ↦ ?_
    have hi_le : nthPrime i ≤ nthPrime (k - 1) := nthPrime_le_nthPrime hi (by omega)
    have hj_le : nthPrime j ≤ nthPrime k := nthPrime_le_nthPrime (by omega) hj
    refine (tildeGraph_adj_iff_of_numEquivClasses_eq_one G h1 _ _).mpr
      ⟨(nthPrime_lt_nthPrime hi hij).ne, ?_⟩
    dsimp only; omega

/-- **Theorem 3.2 (multi-class case)**:
when `2 ≤ numEquivClasses G`, `tildeGraph G` contains a `k`-clique (for `k ≥ 2`) iff either
`nthPrime k + nthPrime (k - 1) ≤ largestClassSize G`, or
`nthPrime k ≤ largestClassSize G ∧ nthPrime (k - 1) ≤ secondLargestClassSize G`. -/
theorem exists_isNClique_tildeGraph_iff_of_two_le_numEquivClasses
    (h2 : 2 ≤ numEquivClasses G) {k : ℕ} (hk : 2 ≤ k) :
    (∃ s : Finset (Monoid.primeSpectrum (sepGroup G)), (tildeGraph G).IsNClique k s) ↔
      nthPrime k + nthPrime (k - 1) ≤ largestClassSize G ∨
        (nthPrime k ≤ largestClassSize G ∧ nthPrime (k - 1) ≤ secondLargestClassSize G) := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨u, v, hus, hvs, hvu, hu, hv⟩ := exists_pair_ge_nthPrime_of_isNClique G hk hs
    have hadj : (tildeGraph G).Adj u v := hs.isClique hus hvs (fun h ↦ hvu.ne' (congrArg _ h))
    rw [tildeGraph_adj_iff_of_lt G h2 hvu] at hadj
    rcases hadj with hadd | ⟨hu_le, hv_le⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨hu.trans hu_le, hv.trans hv_le⟩
  · intro hcond
    have hpk_le : nthPrime k ≤ largestClassSize G := by
      rcases hcond with hadd | ⟨hpk, _⟩ <;> [omega; exact hpk]
    refine exists_isNClique_of_le_largest G hpk_le fun i j hi hij hj _ _ ↦ ?_
    have hi_le : nthPrime i ≤ nthPrime (k - 1) := nthPrime_le_nthPrime hi (by omega)
    have hj_le : nthPrime j ≤ nthPrime k := nthPrime_le_nthPrime (by omega) hj
    rw [adj_comm, tildeGraph_adj_iff_of_lt G h2 (nthPrime_lt_nthPrime hi hij)]
    rcases hcond with hadd | ⟨hpk, hpkm⟩
    · exact Or.inl (by dsimp only; omega)
    · exact Or.inr ⟨hj_le.trans hpk, hi_le.trans hpkm⟩

/-- **Corollary 3.3**:
for `n ≥ 2`, `tildeGraph G` is isomorphic to the complete graph `K_n` iff
`2 ≤ numEquivClasses G`, `nthPrime n ≤ largestClassSize G < nthPrime (n + 1)`, and
`nthPrime (n - 1) ≤ secondLargestClassSize G`. -/
theorem nonempty_tildeGraph_iso_top_iff {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (tildeGraph G ≃g (⊤ : SimpleGraph (Fin n))) ↔
      2 ≤ numEquivClasses G ∧
        nthPrime n ≤ largestClassSize G ∧
        largestClassSize G < nthPrime (n + 1) ∧
        nthPrime (n - 1) ≤ secondLargestClassSize G := by
  have hfin : Finite (Monoid.primeSpectrum (sepGroup G)) := by
    rw [primeSpectrum_sepGroup_eq_primesInIcc G]
    exact (Finset.finite_toSet _).to_subtype
  let _ := Fintype.ofFinite (Monoid.primeSpectrum (sepGroup G))
  constructor
  · rintro ⟨e⟩
    have hcard : (Nat.primesInIcc 2 (largestClassSize G)).card = n := by
      rw [← card_primeSpectrum_sepGroup G, Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card,
        Fintype.card_fin]
    obtain ⟨hlo, hhi⟩ := (card_primesInIcc_eq_iff (by omega)).mp hcard
    have hclq : ∃ s : Finset (Monoid.primeSpectrum (sepGroup G)), (tildeGraph G).IsNClique n s :=
      ⟨Finset.univ, fun u _ v _ huv ↦ e.map_rel_iff.mp (e.injective.ne huv), by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_congr e.toEquiv,
          Nat.card_eq_fintype_card, Fintype.card_fin]⟩
    have hneV : Nonempty V := by
      have h2le := (prime_nthPrime n).two_le
      by_contra h
      have hemp : IsEmpty V := not_nonempty_iff.mp h
      have := largestClassSize_of_isEmpty G
      omega
    have hnum1 : 1 ≤ numEquivClasses G := one_le_numEquivClasses G
    have h2 : 2 ≤ numEquivClasses G := by
      by_contra hlt2
      have hadd := (exists_isNClique_tildeGraph_iff_of_numEquivClasses_eq_one G
        (by omega) hn).mp hclq
      have hprimes := nthPrime_succ_le_add hn
      omega
    have hcond := (exists_isNClique_tildeGraph_iff_of_two_le_numEquivClasses G h2 hn).mp hclq
    rcases hcond with hadd | ⟨_, hbeta⟩
    · have hprimes := nthPrime_succ_le_add hn; omega
    · exact ⟨h2, hlo, hhi, hbeta⟩
  · rintro ⟨h2, hlo, hhi, hbeta⟩
    have hcard : Nat.card (Monoid.primeSpectrum (sepGroup G)) = n := by
      rw [card_primeSpectrum_sepGroup G, card_primesInIcc_eq_iff (by omega)]; exact ⟨hlo, hhi⟩
    obtain ⟨s, hs⟩ := (exists_isNClique_tildeGraph_iff_of_two_le_numEquivClasses G h2 hn).mpr
      (Or.inr ⟨hlo, hbeta⟩)
    have hsuniv : s = Finset.univ := Finset.eq_univ_of_card _
      (by rw [hs.card_eq, ← Nat.card_eq_fintype_card, hcard])
    have htop : tildeGraph G = ⊤ := by
      ext u v; simp only [SimpleGraph.top_adj]
      exact ⟨fun h ↦ h.ne, fun huv ↦ hs.isClique (hsuniv ▸ Finset.mem_univ u)
        (hsuniv ▸ Finset.mem_univ v) huv⟩
    obtain ⟨f⟩ := equiv_fin_natCard (Monoid.primeSpectrum (sepGroup G))
    have e : Monoid.primeSpectrum (sepGroup G) ≃ Fin n := f.trans (Equiv.cast (congrArg Fin hcard))
    refine ⟨⟨e, fun {u v} ↦ ?_⟩⟩
    rw [htop, SimpleGraph.top_adj, SimpleGraph.top_adj, e.injective.ne_iff]

end Theorem32AndCorollary33

/-! ### 5. Iterated SEP Prime-Graph Series (Theorem 3.4, Corollary 3.5, Theorem 3.6) -/

section PrimeGraphSeries

universe u

/-- Recursive step constructing `(sepPrimeVerts G i, sepPrimeGraph G i)`:
index `0` is `(V, G)`, and index `i + 1` is `tildeGraph (sepPrimeGraph G i)` lifted to `Type u`. -/
def sepPrimeStep {V : Type u} (G : SimpleGraph V) : ℕ → Σ W : Type u, SimpleGraph W
  | 0 => ⟨V, G⟩
  | i + 1 =>
    ⟨ULift.{u} (Monoid.primeSpectrum (sepGroup (sepPrimeStep G i).2)),
      SimpleGraph.comap ULift.down (tildeGraph (sepPrimeStep G i).2)⟩

/-- Vertex type `V(\tilde{\Gamma}^{(i)})` of the `i`-th iterated SEP prime graph of `G`. -/
abbrev sepPrimeVerts {V : Type u} (G : SimpleGraph V) (i : ℕ) : Type u :=
  (sepPrimeStep G i).1

/-- The `i`-th iterated SEP prime graph `\tilde{\Gamma}^{(i)}`. -/
abbrev sepPrimeGraph {V : Type u} (G : SimpleGraph V) (i : ℕ) :
    SimpleGraph (sepPrimeVerts G i) :=
  (sepPrimeStep G i).2

/-- Definitional expansion of `sepPrimeStep` at `0`. -/
theorem sepPrimeStep_zero {V : Type u} (G : SimpleGraph V) :
    sepPrimeStep G 0 = ⟨V, G⟩ := rfl

/-- Definitional expansion of `sepPrimeStep` at `i + 1`. -/
theorem sepPrimeStep_succ {V : Type u} (G : SimpleGraph V) (i : ℕ) :
    sepPrimeStep G (i + 1) =
      ⟨ULift.{u} (Monoid.primeSpectrum (sepGroup (sepPrimeGraph G i))),
        SimpleGraph.comap ULift.down (tildeGraph (sepPrimeGraph G i))⟩ := rfl

/-- Canonical graph isomorphism between `sepPrimeGraph G (i + 1)` and
`tildeGraph (sepPrimeGraph G i)`. -/
def sepPrimeGraphSuccIso {V : Type u} (G : SimpleGraph V) (i : ℕ) :
    sepPrimeGraph G (i + 1) ≃g tildeGraph (sepPrimeGraph G i) where
  toEquiv := Equiv.ulift
  map_rel_iff' := Iff.rfl

/-- Every vertex type `sepPrimeVerts G i` in the SEP prime graph series is finite when `V` is
finite. -/
theorem finite_sepPrimeVerts {V : Type u} (G : SimpleGraph V) [Finite V] (i : ℕ) :
    Finite (sepPrimeVerts G i) := by
  induction i with
  | zero => exact ‹Finite V›
  | succ i ih =>
    have := ih
    change Finite (ULift (Monoid.primeSpectrum (sepGroup (sepPrimeGraph G i))))
    have hsub : (Monoid.primeSpectrum (sepGroup (sepPrimeGraph G i))).Finite := by
      rw [primeSpectrum_sepGroup_eq_primesInIcc (sepPrimeGraph G i)]
      exact Finset.finite_toSet _
    have := hsub.to_subtype
    exact Equiv.ulift.finite_iff.mpr inferInstance

/-- The vertex support of `sepPrimeGraph G i` as a `Finset ℕ` for `1 ≤ i` (and `∅` at `0`). -/
noncomputable def sepPrimeSupport {V : Type u} (G : SimpleGraph V) [Finite V] : ℕ → Finset ℕ
  | 0 => ∅
  | i + 1 =>
    have := finite_sepPrimeVerts G i
    Nat.primesInIcc 2 (largestClassSize (sepPrimeGraph G i))

/-- Definitional expansion of `sepPrimeSupport` at `i + 1`. -/
theorem sepPrimeSupport_succ {V : Type u} (G : SimpleGraph V) [Finite V] (i : ℕ) :
    sepPrimeSupport G (i + 1) =
      have := finite_sepPrimeVerts G i
      Nat.primesInIcc 2 (largestClassSize (sepPrimeGraph G i)) := rfl

/-- Membership in `sepPrimeSupport G i` for `1 ≤ i`. -/
theorem mem_sepPrimeSupport_iff {V : Type u} (G : SimpleGraph V) [Finite V]
    {i : ℕ} (hi : 1 ≤ i) {p : ℕ} :
    p ∈ sepPrimeSupport G i ↔
      p ∈ Monoid.primeSpectrum (sepGroup (sepPrimeGraph G (i - 1))) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0) with ⟨j, rfl⟩
  have := finite_sepPrimeVerts G j
  rw [sepPrimeSupport_succ, Nat.succ_sub_one, Nat.mem_primesInIcc, mem_primeSpectrum_sepGroup_iff]
  exact ⟨fun ⟨_, hle, hp⟩ ↦ ⟨hp, hle⟩, fun ⟨hp, hle⟩ ↦ ⟨hp.two_le, hle, hp⟩⟩

/-- Cardinality of `sepPrimeVerts G (i + 1)` equals `(sepPrimeSupport G (i + 1)).card`. -/
theorem card_sepPrimeVerts_succ {V : Type u} (G : SimpleGraph V) [Finite V] (i : ℕ) :
    Nat.card (sepPrimeVerts G (i + 1)) = (sepPrimeSupport G (i + 1)).card := by
  have := finite_sepPrimeVerts G i
  change Nat.card (ULift (Monoid.primeSpectrum (sepGroup (sepPrimeGraph G i)))) = _
  rw [Nat.card_congr Equiv.ulift, card_primeSpectrum_sepGroup (sepPrimeGraph G i),
    sepPrimeSupport_succ]

/-- The labeled prime-pair adjacency relation of `sepPrimeGraph G i` for `1 ≤ i`. -/
def sepPrimeAdj {V : Type u} (G : SimpleGraph V) : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => False
  | i + 1, p, q =>
    p ∈ Monoid.primeSpectrum (sepGroup (sepPrimeGraph G i)) ∧
      q ∈ Monoid.primeSpectrum (sepGroup (sepPrimeGraph G i)) ∧
      p ≠ q ∧ p * q ∈ Monoid.orderSpectrum (sepGroup (sepPrimeGraph G i))

/-- Definitional expansion of `sepPrimeAdj` at `i + 1`. -/
theorem sepPrimeAdj_succ {V : Type u} (G : SimpleGraph V) (i p q : ℕ) :
    sepPrimeAdj G (i + 1) p q ↔
      p ∈ Monoid.primeSpectrum (sepGroup (sepPrimeGraph G i)) ∧
        q ∈ Monoid.primeSpectrum (sepGroup (sepPrimeGraph G i)) ∧
        p ≠ q ∧ p * q ∈ Monoid.orderSpectrum (sepGroup (sepPrimeGraph G i)) :=
  Iff.rfl

/-- Characterization of `sepPrimeAdj G i p q` via `tildeGraph` for `1 ≤ i`. -/
theorem sepPrimeAdj_iff {V : Type u} (G : SimpleGraph V) {i : ℕ} (hi : 1 ≤ i) {p q : ℕ} :
    sepPrimeAdj G i p q ↔
      ∃ (hp : p ∈ Monoid.primeSpectrum (sepGroup (sepPrimeGraph G (i - 1))))
        (hq : q ∈ Monoid.primeSpectrum (sepGroup (sepPrimeGraph G (i - 1)))),
        (tildeGraph (sepPrimeGraph G (i - 1))).Adj ⟨p, hp⟩ ⟨q, hq⟩ := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0) with ⟨j, rfl⟩
  rw [Nat.succ_sub_one, sepPrimeAdj_succ]
  exact ⟨fun ⟨hp, hq, hne, hmul⟩ ↦ ⟨hp, hq, hne, hmul⟩,
    fun ⟨hp, hq, hne, hmul⟩ ↦ ⟨hp, hq, hne, hmul⟩⟩

/-- Adjacency in `sepPrimeGraph G (i + 1)` matches `sepPrimeAdj G (i + 1)` on underlying primes. -/
theorem sepPrimeGraph_succ_adj_iff {V : Type u} (G : SimpleGraph V) (i : ℕ)
    (u v : sepPrimeVerts G (i + 1)) :
    (sepPrimeGraph G (i + 1)).Adj u v ↔ sepPrimeAdj G (i + 1) u.down.1 v.down.1 := by
  rw [sepPrimeAdj_succ]
  exact ⟨fun ⟨hne, hmul⟩ ↦ ⟨u.down.2, v.down.2, hne, hmul⟩,
    fun ⟨_, _, hne, hmul⟩ ↦ ⟨hne, hmul⟩⟩

/-- Strict vertex-count drop for one step of `tildeGraph` on any nonempty finite graph. -/
theorem card_primeSpectrum_sepGroup_lt {V : Type*} (G : SimpleGraph V) [Finite V] [Nonempty V] :
    Nat.card (Monoid.primeSpectrum (sepGroup G)) < Nat.card V := by
  rw [card_primeSpectrum_sepGroup G]
  have hsub : Nat.primesInIcc 2 (largestClassSize G) ⊆ Finset.Icc 2 (Nat.card V) := by
    intro p hp
    obtain ⟨hp2, hle, _⟩ := Nat.mem_primesInIcc.mp hp
    exact Finset.mem_Icc.mpr ⟨hp2, hle.trans (largestClassSize_le_card G)⟩
  have hcard : (Finset.Icc 2 (Nat.card V)).card < Nat.card V := by
    rw [Nat.card_Icc]; have : 1 ≤ Nat.card V := Nat.card_pos; omega
  exact (Finset.card_le_card hsub).trans_lt hcard

/-- Strict vertex-count drop at step `i ≥ 1` of the iterated SEP prime graph series whenever
the preceding graph is nonempty. -/
theorem card_sepPrimeVerts_lt {V : Type u} (G : SimpleGraph V) [Finite V] {i : ℕ} (hi : 1 ≤ i)
    (hne : Nonempty (sepPrimeVerts G (i - 1))) :
    Nat.card (sepPrimeVerts G i) < Nat.card (sepPrimeVerts G (i - 1)) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0) with ⟨j, rfl⟩
  rw [Nat.succ_sub_one] at hne ⊢
  have := finite_sepPrimeVerts G j
  change Nat.card (ULift (Monoid.primeSpectrum (sepGroup (sepPrimeGraph G j)))) < _
  rw [Nat.card_congr Equiv.ulift]
  exact card_primeSpectrum_sepGroup_lt (sepPrimeGraph G j)

private lemma card_primesInIcc_two_lt {M : ℕ} (hM : 2 ≤ M) :
    (Nat.primesInIcc 2 M).card < M := by
  have hsub : Nat.primesInIcc 2 M ⊆ Finset.Icc 2 M := Finset.filter_subset _ _
  have hcard : (Finset.Icc 2 M).card < M := by rw [Nat.card_Icc]; omega
  exact (Finset.card_le_card hsub).trans_lt hcard

/-- **Theorem 3.4 (strict vertex inclusion, `2 ≤ i`)**: if `2 ≤ i` and
`(sepPrimeSupport G (i - 1)).Nonempty`, then `sepPrimeSupport G i ⊂ sepPrimeSupport G (i - 1)`. -/
theorem sepPrimeSupport_ssubset {V : Type u} (G : SimpleGraph V) [Finite V] {i : ℕ}
    (hi : 2 ≤ i) (hne : (sepPrimeSupport G (i - 1)).Nonempty) :
    sepPrimeSupport G i ⊂ sepPrimeSupport G (i - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  have hj := finite_sepPrimeVerts G j
  have hj1 := finite_sepPrimeVerts G (j + 1)
  have hne_vert : Nonempty (sepPrimeVerts G (j + 1)) := by
    obtain ⟨p, hp⟩ := hne
    rw [show j + 2 - 1 = j + 1 from rfl, mem_sepPrimeSupport_iff G (by omega)] at hp
    exact ⟨⟨⟨p, hp⟩⟩⟩
  have hlt_card : Nat.card (sepPrimeVerts G (j + 2)) < Nat.card (sepPrimeVerts G (j + 1)) :=
    card_sepPrimeVerts_lt G (by omega) hne_vert
  rw [show j + 2 = j + 1 + 1 from rfl] at hlt_card
  rw [card_sepPrimeVerts_succ, card_sepPrimeVerts_succ] at hlt_card
  have hα1 : 2 ≤ largestClassSize (sepPrimeGraph G j) := by
    obtain ⟨p, hp⟩ := hne
    rw [show j + 2 - 1 = j + 1 from rfl, sepPrimeSupport_succ, Nat.mem_primesInIcc] at hp
    omega
  have hα_lt : largestClassSize (sepPrimeGraph G (j + 1)) <
      largestClassSize (sepPrimeGraph G j) := by
    have h1 := largestClassSize_le_card (sepPrimeGraph G (j + 1))
    have h2 : Nat.card (sepPrimeVerts G (j + 1)) < largestClassSize (sepPrimeGraph G j) := by
      rw [card_sepPrimeVerts_succ, sepPrimeSupport_succ]
      exact card_primesInIcc_two_lt hα1
    omega
  rw [show j + 2 - 1 = j + 1 from rfl, show j + 2 = j + 1 + 1 from rfl]
  rw [sepPrimeSupport_succ, sepPrimeSupport_succ] at hlt_card ⊢
  refine Finset.ssubset_iff_subset_ne.mpr
    ⟨Nat.primesInIcc_subset_primesInIcc le_rfl hα_lt.le, fun heq ↦ ?_⟩
  rw [heq] at hlt_card
  exact lt_irrefl _ hlt_card

/-- **Theorem 3.4 (edge inclusion, `2 ≤ i`)**: if `2 ≤ i`, every edge `(p, q)` of
`sepPrimeGraph G i` is also an edge of `sepPrimeGraph G (i - 1)`. -/
theorem sepPrimeAdj_of_succ {V : Type u} (G : SimpleGraph V) [Finite V] {i : ℕ}
    (hi : 2 ≤ i) {p q : ℕ} (hadj : sepPrimeAdj G i p q) :
    sepPrimeAdj G (i - 1) p q := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  have hj := finite_sepPrimeVerts G j
  have hj1 := finite_sepPrimeVerts G (j + 1)
  rw [show j + 2 - 1 = j + 1 from rfl]
  rw [show j + 2 = j + 1 + 1 from rfl, sepPrimeAdj_succ] at hadj
  obtain ⟨hp2, hq2, hpq, hmul2⟩ := hadj
  have hne_vert : Nonempty (sepPrimeVerts G (j + 1)) := by
    by_contra h
    have hemp : IsEmpty (sepPrimeVerts G (j + 1)) := not_nonempty_iff.mp h
    have : Subsingleton (sepPrimeGraph G (j + 1) ≃g sepPrimeGraph G (j + 1)) :=
      ⟨fun φ ψ ↦ by ext v; exact (hemp.false v).elim⟩
    have : Subsingleton (sepGroup (sepPrimeGraph G (j + 1))) :=
      ⟨fun φ ψ ↦ Subtype.ext (Subsingleton.elim φ.1 ψ.1)⟩
    rcases hp2 with ⟨⟨g, _, hord⟩, hp_prime⟩
    have hg1 : g = 1 := Subsingleton.elim g 1
    rw [hg1, orderOf_one] at hord
    exact hp_prime.ne_one hord.symm
  have hα1 : 2 ≤ largestClassSize (sepPrimeGraph G j) := by
    have hp2' := (mem_primeSpectrum_sepGroup_iff (sepPrimeGraph G (j + 1))).mp hp2
    have hcard_ge : 2 ≤ Nat.card (sepPrimeVerts G (j + 1)) :=
      (hp2'.1.two_le.trans hp2'.2).trans (largestClassSize_le_card _)
    rw [card_sepPrimeVerts_succ, sepPrimeSupport_succ] at hcard_ge
    by_contra hlt2
    have hemp : Nat.primesInIcc 2 (largestClassSize (sepPrimeGraph G j)) = ∅ :=
      Nat.primesInIcc_eq_empty_of_lt (by omega)
    simp [hemp] at hcard_ge
  have hcard_lt_α1 :
      Nat.card (sepPrimeVerts G (j + 1)) < largestClassSize (sepPrimeGraph G j) := by
    rw [card_sepPrimeVerts_succ, sepPrimeSupport_succ]
    exact card_primesInIcc_two_lt hα1
  have hadd_le_α1 : p + q ≤ largestClassSize (sepPrimeGraph G j) := by
    have hnum := one_le_numEquivClasses (sepPrimeGraph G (j + 1))
    have hadj2 : (tildeGraph (sepPrimeGraph G (j + 1))).Adj ⟨p, hp2⟩ ⟨q, hq2⟩ := ⟨hpq, hmul2⟩
    by_cases h1 : numEquivClasses (sepPrimeGraph G (j + 1)) = 1
    · rw [tildeGraph_adj_iff_of_numEquivClasses_eq_one (sepPrimeGraph G (j + 1)) h1] at hadj2
      dsimp only at hadj2
      have := largestClassSize_le_card (sepPrimeGraph G (j + 1))
      omega
    · have h2 : 2 ≤ numEquivClasses (sepPrimeGraph G (j + 1)) := by omega
      rw [tildeGraph_adj_iff_of_two_le_numEquivClasses (sepPrimeGraph G (j + 1)) h2] at hadj2
      dsimp only at hadj2
      rcases hadj2.2 with hadd2 | ⟨hmax2, hmin2⟩
      · have := largestClassSize_le_card (sepPrimeGraph G (j + 1))
        omega
      · have := largestClassSize_add_secondLargestClassSize_le_card (sepPrimeGraph G (j + 1)) h2
        omega
  have hp1 : p ∈ Monoid.primeSpectrum (sepGroup (sepPrimeGraph G j)) :=
    (mem_primeSpectrum_sepGroup_iff _).mpr ⟨hp2.2, by omega⟩
  have hq1 : q ∈ Monoid.primeSpectrum (sepGroup (sepPrimeGraph G j)) :=
    (mem_primeSpectrum_sepGroup_iff _).mpr ⟨hq2.2, by omega⟩
  have hadj1 := tildeGraph_adj_of_add_le (sepPrimeGraph G j) (p := ⟨p, hp1⟩) (q := ⟨q, hq1⟩)
    hpq hadd_le_α1
  exact (sepPrimeAdj_succ G j p q).mpr ⟨hp1, hq1, hadj1.1, hadj1.2⟩

/-- **Corollary 3.5**: no nonempty finite graph `G` is isomorphic to `tildeGraph G`. -/
theorem isEmpty_iso_tildeGraph {V : Type*} (G : SimpleGraph V) [Finite V] [Nonempty V] :
    IsEmpty (G ≃g tildeGraph G) := by
  refine ⟨fun e ↦ ?_⟩
  exact (card_primeSpectrum_sepGroup_lt G).ne (Nat.card_congr e.toEquiv).symm

/-- **Corollary 3.5 (iterated form)**: no nonempty graph `sepPrimeGraph G i` is isomorphic to its
successor `sepPrimeGraph G (i + 1)`. -/
theorem isEmpty_sepPrimeGraph_iso_succ {V : Type u} (G : SimpleGraph V) [Finite V] (i : ℕ)
    (hne : Nonempty (sepPrimeVerts G i)) :
    IsEmpty (sepPrimeGraph G i ≃g sepPrimeGraph G (i + 1)) := by
  refine ⟨fun e ↦ ?_⟩
  exact (card_sepPrimeVerts_lt G (by omega : 1 ≤ i + 1) hne).ne
    (Nat.card_congr e.toEquiv).symm

/-- If `sepPrimeVerts G k` is empty, then `sepPrimeVerts G (k + 1)` is also empty. -/
theorem isEmpty_sepPrimeVerts_succ_of_isEmpty {V : Type u} (G : SimpleGraph V) {k : ℕ}
    (h : IsEmpty (sepPrimeVerts G k)) :
    IsEmpty (sepPrimeVerts G (k + 1)) := by
  refine ⟨fun u ↦ ?_⟩
  have : Subsingleton (sepPrimeGraph G k ≃g sepPrimeGraph G k) :=
    ⟨fun φ ψ ↦ by ext v; exact (h.false v).elim⟩
  have : Subsingleton (sepGroup (sepPrimeGraph G k)) :=
    ⟨fun φ ψ ↦ Subtype.ext (Subsingleton.elim φ.1 ψ.1)⟩
  rcases u.down.2 with ⟨⟨g, _, hord⟩, hp⟩
  have h1 : g = 1 := Subsingleton.elim g 1
  rw [h1, orderOf_one] at hord
  exact hp.ne_one hord.symm

/-- Emptiness of `sepPrimeVerts G k` propagates to all `m ≥ k`. -/
theorem isEmpty_sepPrimeVerts_of_le {V : Type u} (G : SimpleGraph V) {k m : ℕ}
    (h : IsEmpty (sepPrimeVerts G k)) (hkm : k ≤ m) :
    IsEmpty (sepPrimeVerts G m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => exact h
  | succ d ih => exact isEmpty_sepPrimeVerts_succ_of_isEmpty G (ih (by omega))

private lemma card_add_index_le_of_nonempty {V : Type u} (G : SimpleGraph V) [Finite V] (k : ℕ)
    (hne : Nonempty (sepPrimeVerts G k)) :
    Nat.card (sepPrimeVerts G k) + k ≤ Nat.card V := by
  induction k with
  | zero => dsimp [sepPrimeVerts, sepPrimeStep]; exact le_rfl
  | succ k ih =>
    have hne_prev : Nonempty (sepPrimeVerts G k) := by
      by_contra h
      exact (isEmpty_sepPrimeVerts_succ_of_isEmpty G (not_nonempty_iff.mp h)).false hne.some
    have hlt := card_sepPrimeVerts_lt G (by omega : 1 ≤ k + 1) hne_prev
    rw [Nat.add_sub_cancel] at hlt
    have hprev := ih hne_prev
    omega

/-- **Theorem 3.6 (termination)**:
for every nonempty finite graph `G`, the SEP prime graph series reaches the empty graph in
finitely many steps. -/
theorem exists_isEmpty_sepPrimeVerts_succ {V : Type u} (G : SimpleGraph V)
    [Finite V] [Nonempty V] :
    ∃ n : ℕ, IsEmpty (sepPrimeVerts G (n + 1)) := by
  have hV : 1 ≤ Nat.card V := Nat.card_pos
  refine ⟨Nat.card V - 1, ?_⟩
  rw [Nat.sub_add_cancel hV]
  by_contra h
  have hne : Nonempty (sepPrimeVerts G (Nat.card V)) := not_isEmpty_iff.mp h
  have := finite_sepPrimeVerts G (Nat.card V)
  have hpos : 1 ≤ Nat.card (sepPrimeVerts G (Nat.card V)) := Nat.card_pos
  have hle := card_add_index_le_of_nonempty G (Nat.card V) hne
  omega

/-- The length `n` of the SEP prime-graph series of a nonempty finite graph `G`, defined as the
smallest `n` such that `\tilde{\Gamma}^{(n + 1)}` is empty. -/
noncomputable def sepSeriesLength {V : Type u} (G : SimpleGraph V)
    [Finite V] [Nonempty V] : ℕ := by
  classical
  exact Nat.find (exists_isEmpty_sepPrimeVerts_succ G)

/-- The terminal graph `\tilde{\Gamma}^{(sepSeriesLength G)}` is nonempty. -/
theorem nonempty_sepPrimeVerts_sepSeriesLength {V : Type u} (G : SimpleGraph V)
    [Finite V] [Nonempty V] :
    Nonempty (sepPrimeVerts G (sepSeriesLength G)) := by
  classical
  cases hlen : sepSeriesLength G with
  | zero => exact ‹Nonempty V›
  | succ m =>
    have hnot : ¬ IsEmpty (sepPrimeVerts G (m + 1)) :=
      Nat.find_min _ (by omega : m < sepSeriesLength G)
    exact not_isEmpty_iff.mp hnot

/-- The successor `\tilde{\Gamma}^{(sepSeriesLength G + 1)}` is empty. -/
theorem isEmpty_sepPrimeVerts_sepSeriesLength_succ {V : Type u} (G : SimpleGraph V)
    [Finite V] [Nonempty V] :
    IsEmpty (sepPrimeVerts G (sepSeriesLength G + 1)) := by
  classical
  exact Nat.find_spec (exists_isEmpty_sepPrimeVerts_succ G)

/-- **Theorem 3.6 (existence and uniqueness of minimal index)**: there is a unique `n : ℕ` with
`Nonempty (sepPrimeVerts G n)` and `IsEmpty (sepPrimeVerts G (n + 1))`. -/
theorem exists_unique_sepSeriesLength {V : Type u} (G : SimpleGraph V) [Finite V] [Nonempty V] :
    ∃! n : ℕ, Nonempty (sepPrimeVerts G n) ∧ IsEmpty (sepPrimeVerts G (n + 1)) := by
  refine ⟨sepSeriesLength G,
    ⟨nonempty_sepPrimeVerts_sepSeriesLength G, isEmpty_sepPrimeVerts_sepSeriesLength_succ G⟩, ?_⟩
  rintro m ⟨hm_ne, hm_emp⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (isEmpty_sepPrimeVerts_of_le G hm_emp hlt).false
      (nonempty_sepPrimeVerts_sepSeriesLength G).some
  · exact (isEmpty_sepPrimeVerts_of_le G (isEmpty_sepPrimeVerts_sepSeriesLength_succ G) hgt).false
      hm_ne.some

/-- **Theorem 3.6 (poset minimality of support)**:
`sepPrimeSupport G (sepSeriesLength G)` is minimal among all nonempty prime-graph supports
`sepPrimeSupport G j` (`1 ≤ j`) with respect to `⊆`. -/
theorem sepPrimeSupport_sepSeriesLength_subset {V : Type u} (G : SimpleGraph V)
    [Finite V] [Nonempty V] {j : ℕ} (hj : 1 ≤ j)
    (hne : (sepPrimeSupport G j).Nonempty) :
    sepPrimeSupport G (sepSeriesLength G) ⊆ sepPrimeSupport G j := by
  have hj_le : j ≤ sepSeriesLength G := by
    by_contra hgt
    push Not at hgt
    have hemp := isEmpty_sepPrimeVerts_of_le G (isEmpty_sepPrimeVerts_sepSeriesLength_succ G) hgt
    obtain ⟨p, hp⟩ := hne
    rw [mem_sepPrimeSupport_iff G hj] at hp
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨k, rfl⟩
    exact hemp.false ⟨⟨p, hp⟩⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj_le
  have hchain : ∀ t m : ℕ, 1 ≤ m → m + t ≤ sepSeriesLength G →
      sepPrimeSupport G (m + t) ⊆ sepPrimeSupport G m := by
    intro t
    induction t with
    | zero => intro m _ _; simp
    | succ t ih =>
      intro m hm hle
      have hne_prev : (sepPrimeSupport G (m + t)).Nonempty := by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : m + t ≠ 0) with ⟨r, hr⟩
        have hne_vert : Nonempty (sepPrimeVerts G (m + t)) := by
          by_contra h
          exact (isEmpty_sepPrimeVerts_of_le G (not_nonempty_iff.mp h) (by omega)).false
            (nonempty_sepPrimeVerts_sepSeriesLength G).some
        rw [hr] at hne_vert ⊢
        exact ⟨hne_vert.some.down.1,
          (mem_sepPrimeSupport_iff G (by omega)).mpr hne_vert.some.down.2⟩
      have hssub : sepPrimeSupport G (m + t + 1) ⊂ sepPrimeSupport G (m + t) := by
        simpa [Nat.add_assoc] using sepPrimeSupport_ssubset G (i := m + t + 1) (by omega) hne_prev
      exact hssub.subset.trans (ih m hm (by omega))
  simpa [hd] using hchain d j hj (by omega)

/-- At the terminal index `sepSeriesLength G`, every structural equivalence class of
`sepPrimeGraph G (sepSeriesLength G)` has size at most `1`. -/
theorem largestClassSize_sepPrimeGraph_sepSeriesLength_le_one {V : Type u} (G : SimpleGraph V)
    [Finite V] [Nonempty V] :
    have := finite_sepPrimeVerts G (sepSeriesLength G)
    largestClassSize (sepPrimeGraph G (sepSeriesLength G)) ≤ 1 := by
  have := finite_sepPrimeVerts G (sepSeriesLength G)
  by_contra hgt
  rw [not_le] at hgt
  have hp : 2 ∈ Monoid.primeSpectrum (sepGroup (sepPrimeGraph G (sepSeriesLength G))) :=
    (mem_primeSpectrum_sepGroup_iff _).mpr ⟨Nat.prime_two, hgt⟩
  exact (isEmpty_sepPrimeVerts_sepSeriesLength_succ G).false ⟨⟨2, hp⟩⟩

end PrimeGraphSeries

end Papers.arxiv_2011_11839
