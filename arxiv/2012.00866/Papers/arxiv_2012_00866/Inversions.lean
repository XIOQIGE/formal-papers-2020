module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. C. Hillyard, Yunlu Liaozheng, Sai
   Vineeth K. R, "Huskysort", arXiv:2012.00866, https://arxiv.org/abs/2012.00866. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_00866.Defs
public import Papers.arxiv_2012_00866.Introsort
public import TauCeti.Data.Finset.Inversions
public import Cslib.Algorithms.Lean.Query.Sort.Insertion.Defs
public import Cslib.Algorithms.Lean.Query.Sort.Merge.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.Basic

import Cslib.Algorithms.Lean.Query.Sort.Insertion.Lemmas
import Cslib.Algorithms.Lean.Query.Sort.Merge.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Huskysort: Inversion Analysis and Comparison Query Bounds

Formalization of the inversion and comparison-count theory in *Huskysort* (`arXiv:2012.00866`):
the inversion count of lists and permutations via `TauCeti.Data.Finset.Inversions`, the average
number of inversions `X = N (N - 1) / 4` of a uniformly random permutation (`main.tex:397`), the
post-Pass-1 inversion sandwich theorem (`main.tex:365-385`), and the inversion-sensitive
comparison bound `inv(xs) ≤ queries ≤ inv(xs) + (N - 1)` for `Cslib.Query.insertionSort`
(`main.tex:306, 388-390`).

## Main definitions

* `Papers.arxiv_2012_00866.listInversions`: Number of inversions in a list, built directly on
  `TauCeti`'s `Finset.inversions`.
* `Papers.arxiv_2012_00866.permInversions`: Number of inversions of a permutation of `Fin n`.
* `Papers.arxiv_2012_00866.strictReversals`, `Papers.arxiv_2012_00866.encodingDefects`:
  Permutation-invariant counts of order-reversing and potentially-inverting pairs under an encoder
  (`main.tex:366-379`).
* `Papers.arxiv_2012_00866.leOracle`: Standard comparison oracle for `Cslib.Query.LEQuery`.

## Main results

* `Papers.arxiv_2012_00866.listInversions_eq_zero_iff_sortedLE`: Zero inversions iff sorted.
* `Papers.arxiv_2012_00866.avg_permInversions_eq`: Average number of inversions across all
  `N!` permutations of `Fin N` equals `N (N - 1) / 4` (`main.tex:397`).
* `Papers.arxiv_2012_00866.pass1_inversions_sandwich`,
  `Papers.arxiv_2012_00866.coupledIntrosort_inversions_sandwich`:
  `strictReversals encode xs ≤ listInversions xs' ≤ encodingDefects encode xs`
  (`main.tex:377-385`).
* `Papers.arxiv_2012_00866.coupledIntrosort_inversions_zero_of_strictMono`,
  `Papers.arxiv_2012_00866.coupledIntrosort_strictReversal_forces_inversion`: Perfection
  eliminates all inversions (`main.tex:384`), whereas any strict reversal forces an inversion
  (`main.tex:378`).
* `Papers.arxiv_2012_00866.insertionSort_countQueries_ge_inversions`,
  `Papers.arxiv_2012_00866.insertionSort_countQueries_le_inversions_add_length`,
  `Papers.arxiv_2012_00866.huskyPass2_insertionSort_countQueries_le`: Exact inversion-sensitive
  comparison bounds for `Cslib.Query.insertionSort` (`main.tex:306, 388-390`).
* `Papers.arxiv_2012_00866.mergePass1_countQueries_le`: Pass-1 `Int64` merge-sort comparison
  bound via `Cslib.Query.mergeSort_countQueries_le` (`main.tex:922`).
-/

public section

namespace Papers.arxiv_2012_00866

/-! ### List and Permutation Inversions via `TauCeti.Data.Finset.Inversions` -/

/-- Number of inversions in a list `xs`, defined via `TauCeti`'s `Finset.inversions`
(`main.tex:306, 377-390`). -/
noncomputable def listInversions {α : Type*} [LinearOrder α] (xs : List α) : Nat :=
  (Finset.univ.inversions (fun i : Fin xs.length ↦ xs[i])).card

/-- Number of inversions of a permutation `σ` of `Fin n`, via `TauCeti`'s `Finset.inversions`
(`main.tex:397`). -/
noncomputable def permInversions {n : Nat} (σ : Equiv.Perm (Fin n)) : Nat :=
  (Finset.univ.inversions (fun i : Fin n ↦ σ i)).card

/-- A list has zero inversions if and only if it is sorted (`main.tex:384`). -/
theorem listInversions_eq_zero_iff_sortedLE {α : Type*} [LinearOrder α] (xs : List α) :
    listInversions xs = 0 ↔ xs.SortedLE := by
  unfold listInversions
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
    List.sortedLE_iff_getElem_le_getElem_of_le]
  constructor
  · intro h i j hi hj hij
    by_cases hlt : i < j
    · by_contra hnot
      have hgt : xs[j] < xs[i] := lt_of_not_ge hnot
      have hmem : ((⟨i, hi⟩ : Fin xs.length), (⟨j, hj⟩ : Fin xs.length)) ∈
          Finset.univ.inversions (fun k : Fin xs.length ↦ xs[k]) := by
        rw [Finset.mem_inversions]
        exact ⟨Finset.mem_univ _, Finset.mem_univ _, hlt, hgt⟩
      exact h _ hmem
    · have heq : i = j := by omega
      subst heq; exact le_rfl
  · intro h p hp
    rw [Finset.mem_inversions] at hp
    rcases hp with ⟨_, _, hlt, hgt⟩
    have hle : xs[p.1.val] ≤ xs[p.2.val] := h (hi := p.1.isLt) (hj := p.2.isLt) (Nat.le_of_lt hlt)
    exact not_lt_of_ge hle hgt

/-- Empty list has zero inversions. -/
@[simp]
theorem listInversions_nil {α : Type*} [LinearOrder α] :
    listInversions ([] : List α) = 0 := by
  rw [listInversions_eq_zero_iff_sortedLE]
  exact List.sortedLE_nil

private theorem card_filter_lt_eq_countP {α : Type*} [LinearOrder α] (a : α) (xs : List α) :
    (Finset.univ.filter fun j : Fin xs.length ↦ xs[j] < a).card =
      xs.countP (fun b ↦ decide (b < a)) := by
  induction xs with
  | nil => simp
  | cons x l ih =>
      rw [List.countP_cons]
      have hsplit :
          (Finset.univ.filter fun j : Fin (x :: l).length ↦ (x :: l)[j] < a).card =
            (if x < a then 1 else 0) +
            (Finset.univ.filter fun j : Fin l.length ↦ l[j] < a).card := by
        have hsum :
            (Finset.univ.filter fun j : Fin (l.length + 1) ↦ (x :: l)[j] < a).card =
              ∑ j : Fin (l.length + 1), if (x :: l)[j] < a then 1 else 0 := by
          rw [Finset.card_filter]
        have hsum' :
            (Finset.univ.filter fun j : Fin l.length ↦ l[j] < a).card =
              ∑ j : Fin l.length, if l[j] < a then 1 else 0 := by
          rw [Finset.card_filter]
        change (Finset.univ.filter fun j : Fin (l.length + 1) ↦ (x :: l)[j] < a).card = _
        rw [hsum, Fin.sum_univ_succ, hsum']
        rfl
      rw [hsplit, ih]
      by_cases hxa : x < a <;> simp [hxa, Nat.add_comm]

/-- Recursive inversion formula for `a :: xs`, proved directly via `TauCeti`'s
`Finset.card_univ_inversions_eq_comp_succAbove`. -/
theorem listInversions_cons {α : Type*} [LinearOrder α] (a : α) (xs : List α) :
    listInversions (a :: xs) = listInversions xs + xs.countP (fun b ↦ decide (b < a)) := by
  unfold listInversions
  have h := Finset.card_univ_inversions_eq_comp_succAbove
    (b := fun i : Fin (xs.length + 1) ↦ (a :: xs)[i]) (0 : Fin (xs.length + 1))
  have hzero : (Finset.univ.filter fun i : Fin (xs.length + 1) ↦
      i < 0 ∧ (a :: xs)[(0 : Fin (xs.length + 1))] < (a :: xs)[i]).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hlt
    exact Nat.not_lt_zero i.val hlt.1
  have hcomp : (fun i : Fin (xs.length + 1) ↦ (a :: xs)[i]) ∘ (0 : Fin (xs.length + 1)).succAbove =
      fun j : Fin xs.length ↦ xs[j] := by
    funext j
    simp [Fin.succAbove_zero]
  have htail :
      (Finset.univ.filter fun j : Fin (xs.length + 1) ↦
        (0 : Fin (xs.length + 1)) < j ∧ (a :: xs)[j] < (a :: xs)[(0 : Fin (xs.length + 1))]).card =
      (Finset.univ.filter fun j : Fin xs.length ↦ xs[j] < a).card := by
    apply Finset.card_bij (fun j hj ↦ ⟨j.val - 1, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have : 0 < j.val := hj.1
      omega⟩)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rcases j with ⟨k, hk⟩
      cases k with
      | zero => exact absurd hj.1 (lt_irrefl _)
      | succ k' => exact hj.2
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      have h1 : 0 < j₁.val := hj₁.1
      have h2 : 0 < j₂.val := hj₂.1
      have hv : j₁.val - 1 = j₂.val - 1 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨j.succ, ?_, Fin.ext (by simp)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Fin.succ_pos j, hj⟩
  change (Finset.univ.inversions (fun i : Fin (xs.length + 1) ↦ (a :: xs)[i])).card = _
  rw [h, hzero, Nat.add_zero, hcomp, htail, card_filter_lt_eq_countP]

/-! ### Average Inversions of a Uniformly Random Permutation (`X = N(N-1)/4`, §3.3 L397) -/

private theorem card_lt_pairs_fin (n : Nat) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right, ← ih]
      have hpart :
          (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2) =
          (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦
            p.1 < p.2 ∧ p.2 = Fin.last n) ∪
          (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦
            p.1 < p.2 ∧ p.2 < Fin.last n) := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hlt
          by_cases hlast : p.2 = Fin.last n
          · exact Or.inl ⟨hlt, hlast⟩
          · exact Or.inr ⟨hlt, lt_of_le_of_ne (Fin.le_last p.2) hlast⟩
        · rintro (⟨hlt, _⟩ | ⟨hlt, _⟩) <;> exact hlt
      have hdisj : Disjoint
          (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦
            p.1 < p.2 ∧ p.2 = Fin.last n)
          (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦
            p.1 < p.2 ∧ p.2 < Fin.last n) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        exact ne_of_lt hp2.2 hp1.2
      rw [hpart, Finset.card_union_of_disjoint hdisj]
      congr 1
      · trans (Finset.univ : Finset (Fin n)).card
        · apply Finset.card_bij (fun p hp ↦ (⟨p.1.val, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            have h1 : p.1.val < p.2.val := hp.1
            rw [hp.2] at h1
            exact h1⟩ : Fin n))
          · intro _ _; exact Finset.mem_univ _
          · intro p₁ hp₁ p₂ hp₂ heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
            have h1 : p₁.1.val = p₂.1.val := congrArg (Fin.val (n := n)) heq
            exact Prod.ext (Fin.ext h1) (hp₁.2.trans hp₂.2.symm)
          · intro i _
            refine ⟨(i.castSucc, Fin.last n), ?_, Fin.ext rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨i.isLt, trivial⟩
        · exact Finset.card_fin n
      · apply Finset.card_bij (fun p hp ↦ ((⟨p.1.val, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have h1 : p.1.val < p.2.val := hp.1
          have h2 : p.2.val < n := hp.2
          omega⟩ : Fin n), (⟨p.2.val, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact hp.2⟩ : Fin n)))
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp.1
        · intro p₁ _ p₂ _ heq
          have h1 : p₁.1.val = p₂.1.val := congrArg (fun q : Fin n × Fin n ↦ q.1.val) heq
          have h2 : p₁.2.val = p₂.2.val := congrArg (fun q : Fin n × Fin n ↦ q.2.val) heq
          exact Prod.ext (Fin.ext h1) (Fin.ext h2)
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          refine ⟨(q.1.castSucc, q.2.castSucc), ?_, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hq, q.2.isLt⟩

/-- Every list of length `N` has at most `N.choose 2` inversions. -/
theorem listInversions_le_choose_two {α : Type*} [LinearOrder α] (xs : List α) :
    listInversions xs ≤ xs.length.choose 2 := by
  unfold listInversions
  rw [Finset.inversions_univ, ← card_lt_pairs_fin xs.length]
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact hp.1

/-- Reversal complementarity: for every permutation `σ` of `Fin n`, the inversions of `σ` and of
its reversal `Fin.revPerm.trans σ` partition the `n.choose 2` pairs `i < j`. -/
theorem permInversions_add_rev {n : Nat} (σ : Equiv.Perm (Fin n)) :
    permInversions σ + permInversions (Fin.revPerm.trans σ) = n.choose 2 := by
  unfold permInversions
  have hrev_card :
      (Finset.univ.inversions (fun i : Fin n ↦ (Fin.revPerm.trans σ) i)).card =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.1 < σ p.2).card := by
    apply Finset.card_bij (fun p _ ↦ (Fin.rev p.2, Fin.rev p.1))
    · intro p hp
      rw [Finset.mem_inversions] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Fin.rev_lt_rev.mpr hp.2.2.1, ?_⟩
      simpa [Equiv.trans_apply, Fin.revPerm_apply] using hp.2.2.2
    · intro p₁ _ p₂ _ heq
      have h1 : Fin.rev p₁.2 = Fin.rev p₂.2 := congrArg Prod.fst heq
      have h2 : Fin.rev p₁.1 = Fin.rev p₂.1 := congrArg Prod.snd heq
      exact Prod.ext (Fin.rev_inj.mp h2) (Fin.rev_inj.mp h1)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(Fin.rev q.2, Fin.rev q.1), ?_, by simp⟩
      rw [Finset.mem_inversions]
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, Fin.rev_lt_rev.mpr hq.1, ?_⟩
      simpa [Equiv.trans_apply, Fin.revPerm_apply] using hq.2
  rw [hrev_card, Finset.inversions_univ]
  have hdisj : Disjoint
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1)
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.1 < σ p.2) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1.2 hp2.2
  rw [← Finset.card_union_of_disjoint hdisj, ← card_lt_pairs_fin n]
  congr 1
  ext p
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨hlt, _⟩ | ⟨hlt, _⟩) <;> exact hlt
  · intro hlt
    have hne : σ p.1 ≠ σ p.2 := fun heq ↦ ne_of_lt hlt (σ.injective heq)
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact Or.inr ⟨hlt, h1⟩
    · exact Or.inl ⟨hlt, h2⟩

/-- Exact natural-number sum of inversions over the symmetric group `S_n` (`main.tex:397`):
`2 * ∑ σ, inv(σ) = n! * C(n, 2)`. -/
theorem two_mul_sum_permInversions (n : Nat) :
    2 * ∑ σ : Equiv.Perm (Fin n), permInversions σ = n.factorial * n.choose 2 := by
  have hrev_sum :
      ∑ σ : Equiv.Perm (Fin n), permInversions (Fin.revPerm.trans σ) =
      ∑ σ : Equiv.Perm (Fin n), permInversions σ := by
    let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
      { toFun := fun σ ↦ Fin.revPerm.trans σ
        invFun := fun σ ↦ Fin.revPerm.trans σ
        left_inv := fun σ ↦ by ext i; simp [Equiv.trans_apply]
        right_inv := fun σ ↦ by ext i; simp [Equiv.trans_apply] }
    exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  calc 2 * ∑ σ : Equiv.Perm (Fin n), permInversions σ
      = (∑ σ : Equiv.Perm (Fin n), permInversions σ) +
          (∑ σ : Equiv.Perm (Fin n), permInversions (Fin.revPerm.trans σ)) := by
            rw [hrev_sum, two_mul]
    _ = ∑ σ : Equiv.Perm (Fin n), (permInversions σ + permInversions (Fin.revPerm.trans σ)) := by
            rw [Finset.sum_add_distrib]
    _ = ∑ _σ : Equiv.Perm (Fin n), n.choose 2 := by
            refine Finset.sum_congr rfl fun σ _ ↦ permInversions_add_rev σ
    _ = Fintype.card (Equiv.Perm (Fin n)) * n.choose 2 := by
            simp
    _ = n.factorial * n.choose 2 := by
            rw [Fintype.card_perm, Fintype.card_fin]

/-- Exact integer identity `4 * ∑ σ, inv(σ) = n! * (n * (n - 1))` (`main.tex:397`). -/
theorem four_mul_sum_permInversions (n : Nat) :
    4 * ∑ σ : Equiv.Perm (Fin n), permInversions σ = n.factorial * (n * (n - 1)) := by
  have h := two_mul_sum_permInversions n
  have hch : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    have heven : Even (n * (n - 1)) := Nat.even_mul_pred_self n
    rcases heven with ⟨k, hk⟩
    omega
  calc 4 * ∑ σ : Equiv.Perm (Fin n), permInversions σ
      = 2 * (2 * ∑ σ : Equiv.Perm (Fin n), permInversions σ) := by ring
    _ = 2 * (n.factorial * n.choose 2) := by rw [h]
    _ = n.factorial * (2 * n.choose 2) := by ring
    _ = n.factorial * (n * (n - 1)) := by rw [hch]

/-- Section 3.3 (`main.tex:397`): for a uniformly random permutation of `N` elements, the average
number of inversions before sorting is exactly `X = N (N - 1) / 4`. -/
theorem avg_permInversions_eq (n : Nat) :
    (∑ σ : Equiv.Perm (Fin n), (permInversions σ : ℝ)) / (n.factorial : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) / 4 := by
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hnat := four_mul_sum_permInversions n
  have hreal : (4 : ℝ) * ∑ σ : Equiv.Perm (Fin n), (permInversions σ : ℝ) =
      (n.factorial : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) := by
    have hcast : ((4 * ∑ σ : Equiv.Perm (Fin n), permInversions σ : Nat) : ℝ) =
        ((n.factorial * (n * (n - 1)) : Nat) : ℝ) := by exact_mod_cast hnat
    simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] at hcast
    cases n with
    | zero =>
        simp only [Nat.cast_zero, zero_mul, mul_zero] at hcast ⊢
        exact hcast
    | succ m =>
        have hsub : ((m + 1 - 1 : Nat) : ℝ) = ((m + 1 : Nat) : ℝ) - 1 := by simp
        rw [hsub] at hcast
        exact hcast
  field_simp [hfac]
  linarith

/-! ### Post-Pass-1 Inversion Sandwich Theorem (`main.tex:365-385`) -/

/-- Number of unordered index pairs in `xs` whose order is strictly reversed by `encode`
(`x > y` while `encode x < encode y`, `main.tex:378`). -/
noncomputable def strictReversals {α : Type*} [LinearOrder α] (encode : α → Int64)
    (xs : List α) : Nat :=
  (Finset.univ.filter fun p : Fin xs.length × Fin xs.length ↦
    p.1 < p.2 ∧
      ((xs[p.1] < xs[p.2] ∧ encode xs[p.2] < encode xs[p.1]) ∨
       (xs[p.2] < xs[p.1] ∧ encode xs[p.1] < encode xs[p.2]))).card

/-- Number of unordered index pairs in `xs` that are potential inversions under `encode`
(`x > y` while `encode x ≤ encode y`, combining strict reversals and ties,
`main.tex:366-379`). -/
noncomputable def encodingDefects {α : Type*} [LinearOrder α] (encode : α → Int64)
    (xs : List α) : Nat :=
  (Finset.univ.filter fun p : Fin xs.length × Fin xs.length ↦
    p.1 < p.2 ∧
      ((xs[p.1] < xs[p.2] ∧ encode xs[p.2] ≤ encode xs[p.1]) ∨
       (xs[p.2] < xs[p.1] ∧ encode xs[p.1] ≤ encode xs[p.2]))).card

private theorem exists_equiv_of_perm {α : Type*} {xs ys : List α} (h : List.Perm xs ys) :
    ∃ e : Fin xs.length ≃ Fin ys.length, ∀ i : Fin xs.length, xs[i] = ys[e i] := by
  induction h with
  | nil =>
      exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | @cons a l₁ l₂ _ ih =>
      rcases ih with ⟨e, he⟩
      let e' : Fin (a :: l₁).length ≃ Fin (a :: l₂).length :=
        { toFun := Fin.cases 0 (fun j ↦ (e j).succ)
          invFun := Fin.cases 0 (fun j ↦ (e.symm j).succ)
          left_inv := fun i ↦ by refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun i ↦ by refine Fin.cases ?_ ?_ i <;> simp }
      refine ⟨e', fun i ↦ ?_⟩
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j
        simpa [e'] using he j
  | @swap x y l =>
      let i0 : Fin (y :: x :: l).length := ⟨0, by simp⟩
      let i1 : Fin (y :: x :: l).length := ⟨1, by simp⟩
      refine ⟨Equiv.swap i0 i1, fun i ↦ ?_⟩
      rcases i with ⟨k, hk⟩
      match k with
      | 0 =>
          have h0 : (⟨0, hk⟩ : Fin (y :: x :: l).length) = i0 := rfl
          simp only [h0, Equiv.swap_apply_left]
          rfl
      | 1 =>
          have h1 : (⟨1, hk⟩ : Fin (y :: x :: l).length) = i1 := rfl
          simp only [h1, Equiv.swap_apply_right]
          rfl
      | k + 2 =>
          have hne0 : (⟨k + 2, hk⟩ : Fin (y :: x :: l).length) ≠ i0 := by
            intro h; have hv := congrArg Fin.val h; dsimp only [i0] at hv; omega
          have hne1 : (⟨k + 2, hk⟩ : Fin (y :: x :: l).length) ≠ i1 := by
            intro h; have hv := congrArg Fin.val h; dsimp only [i1] at hv; omega
          simp only [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
          rfl
  | trans _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨e₁, he₁⟩
      rcases ih₂ with ⟨e₂, he₂⟩
      exact ⟨e₁.trans e₂, fun i ↦ (he₁ i).trans (he₂ (e₁ i))⟩

private theorem card_symm_pairs_of_perm {α : Type*} (R : α → α → Prop) [DecidableRel R]
    (hsymm : ∀ a b, R a b → R b a) {xs ys : List α} (hperm : List.Perm xs ys) :
    (Finset.univ.filter fun p : Fin xs.length × Fin xs.length ↦
      p.1 < p.2 ∧ R xs[p.1] xs[p.2]).card =
    (Finset.univ.filter fun p : Fin ys.length × Fin ys.length ↦
      p.1 < p.2 ∧ R ys[p.1] ys[p.2]).card := by
  rcases exists_equiv_of_perm hperm with ⟨e, he⟩
  apply Finset.card_bij (fun p _ ↦ if e p.1 < e p.2 then (e p.1, e p.2) else (e p.2, e p.1))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have hne : e p.1 ≠ e p.2 := fun h ↦ ne_of_lt hp.1 (e.injective h)
    split_ifs with hlt
    · exact ⟨hlt, by rw [← he p.1, ← he p.2]; exact hp.2⟩
    · refine ⟨lt_of_le_of_ne (le_of_not_gt hlt) hne.symm, ?_⟩
      rw [← he p.1, ← he p.2]
      exact hsymm _ _ hp.2
  · intro p₁ hp₁ p₂ hp₂ hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    split_ifs at hEq with h1 h2 h2
    · exact Prod.ext (e.injective (congrArg Prod.fst hEq))
        (e.injective (congrArg Prod.snd hEq))
    · have ha : p₁.1 = p₂.2 := e.injective (congrArg Prod.fst hEq)
      have hb : p₁.2 = p₂.1 := e.injective (congrArg Prod.snd hEq)
      exact absurd (lt_trans hp₁.1 (hb ▸ hp₂.1)) (ha ▸ lt_irrefl p₂.2)
    · have ha : p₁.2 = p₂.1 := e.injective (congrArg Prod.fst hEq)
      have hb : p₁.1 = p₂.2 := e.injective (congrArg Prod.snd hEq)
      exact absurd (lt_trans hp₁.1 (ha ▸ hp₂.1)) (hb ▸ lt_irrefl p₂.2)
    · exact Prod.ext (e.injective (congrArg Prod.snd hEq))
        (e.injective (congrArg Prod.fst hEq))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hne : e.symm q.1 ≠ e.symm q.2 := fun h ↦ ne_of_lt hq.1 (e.symm.injective h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨(e.symm q.1, e.symm q.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hlt, ?_⟩
        rw [he (e.symm q.1), he (e.symm q.2)]
        simpa only [Equiv.apply_symm_apply] using hq.2
      · simp [hq.1]
    · refine ⟨(e.symm q.2, e.symm q.1), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hgt, ?_⟩
        rw [he (e.symm q.2), he (e.symm q.1)]
        simpa only [Equiv.apply_symm_apply] using hsymm _ _ hq.2
      · have hnot : ¬ q.2 < q.1 := not_lt_of_gt hq.1
        simp [hnot]

/-- `strictReversals` is invariant under permutations of `xs`. -/
theorem strictReversals_of_perm {α : Type*} [LinearOrder α] (encode : α → Int64)
    {xs ys : List α} (hperm : List.Perm xs ys) :
    strictReversals encode xs = strictReversals encode ys := by
  classical
  exact card_symm_pairs_of_perm
    (fun a b ↦ (a < b ∧ encode b < encode a) ∨ (b < a ∧ encode a < encode b))
    (fun _ _ h ↦ h.symm) hperm

/-- `encodingDefects` is invariant under permutations of `xs`. -/
theorem encodingDefects_of_perm {α : Type*} [LinearOrder α] (encode : α → Int64)
    {xs ys : List α} (hperm : List.Perm xs ys) :
    encodingDefects encode xs = encodingDefects encode ys := by
  classical
  exact card_symm_pairs_of_perm
    (fun a b ↦ (a < b ∧ encode b ≤ encode a) ∨ (b < a ∧ encode a ≤ encode b))
    (fun _ _ h ↦ h.symm) hperm

/-- Post-Pass-1 inversion sandwich theorem (`main.tex:366-385`): for any permutation `xs'` of `xs`
whose Husky codes `xs'.map encode` are sorted, the remaining inversions after Pass 1 are bounded
below by `strictReversals encode xs` (forced inversions, `main.tex:378`) and above by
`encodingDefects encode xs` (reversals + ties, `main.tex:379`). -/
theorem pass1_inversions_sandwich {α : Type*} [LinearOrder α] (encode : α → Int64)
    {xs xs' : List α} (hperm : List.Perm xs' xs)
    (hsorted : (xs'.map encode).Pairwise (· ≤ ·)) :
    strictReversals encode xs ≤ listInversions xs' ∧
    listInversions xs' ≤ encodingDefects encode xs := by
  rw [← strictReversals_of_perm encode hperm, ← encodingDefects_of_perm encode hperm]
  unfold strictReversals listInversions encodingDefects
  rw [Finset.inversions_univ]
  rw [List.pairwise_iff_getElem] at hsorted
  constructor
  · apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨hp.1, ?_⟩
    have hle : encode xs'[p.1] ≤ encode xs'[p.2] := by
      have h := hsorted p.1.val p.2.val (by simp) (by simp) hp.1
      rw [List.getElem_map, List.getElem_map] at h
      exact h
    rcases hp.2 with ⟨_, hrev⟩ | ⟨hgt, _⟩
    · exfalso
      rw [Int64.le_iff_toInt_le] at hle
      rw [Int64.lt_iff_toInt_lt] at hrev
      omega
    · exact hgt
  · apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have hle : encode xs'[p.1] ≤ encode xs'[p.2] := by
      have h := hsorted p.1.val p.2.val (by simp) (by simp) hp.1
      rw [List.getElem_map, List.getElem_map] at h
      exact h
    exact ⟨hp.1, Or.inr ⟨hp.2, hle⟩⟩

/-- Direct instantiation of the inversion sandwich theorem on `coupledIntrosort`
(`main.tex:353-355, 377-385, 459`). -/
theorem coupledIntrosort_inversions_sandwich {α : Type*} [LinearOrder α]
    (encode : α → Int64) (xs : Array α) :
    let xs' := (coupledIntrosort xs (xs.map encode)).1.toList
    strictReversals encode xs.toList ≤ listInversions xs' ∧
    listInversions xs' ≤ encodingDefects encode xs.toList := by
  have hperm := coupledIntrosort_perm xs (xs.map encode) (by simp)
  have hsorted := coupledIntrosort_sorted xs (xs.map encode)
  rw [coupledIntrosort_coupled encode xs] at hsorted
  exact pass1_inversions_sandwich encode hperm hsorted

/-- Perfection theorem (`p = 0`, `main.tex:382-385`): if `encode` is strictly monotone on the
elements of `xs`, then `encodingDefects = 0` and zero inversions remain after `coupledIntrosort`. -/
theorem coupledIntrosort_inversions_zero_of_strictMono {α : Type*} [LinearOrder α]
    (encode : α → Int64) (xs : Array α)
    (hstrict : ∀ x ∈ xs.toList, ∀ y ∈ xs.toList, x < y → encode x < encode y) :
    listInversions (coupledIntrosort xs (xs.map encode)).1.toList = 0 := by
  have hdef0 : encodingDefects encode xs.toList = 0 := by
    unfold encodingDefects
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ h
    rcases h.2 with ⟨hlt, hle⟩ | ⟨hlt, hle⟩
    · have henc : encode xs.toList[p.1] < encode xs.toList[p.2] :=
        hstrict _ (List.getElem_mem p.1.isLt) _ (List.getElem_mem p.2.isLt) hlt
      rw [Int64.le_iff_toInt_le] at hle; rw [Int64.lt_iff_toInt_lt] at henc; omega
    · have henc : encode xs.toList[p.2] < encode xs.toList[p.1] :=
        hstrict _ (List.getElem_mem p.2.isLt) _ (List.getElem_mem p.1.isLt) hlt
      rw [Int64.le_iff_toInt_le] at hle; rw [Int64.lt_iff_toInt_lt] at henc; omega
  have hle := (coupledIntrosort_inversions_sandwich encode xs).2
  omega

/-- Forced inversion theorem (`main.tex:378`): if `xs` contains elements `x, y` with `y < x` and
`encode x < encode y`, then `coupledIntrosort` MUST leave at least one inversion in `xs'`, so
Pass 2 cannot be skipped. -/
theorem coupledIntrosort_strictReversal_forces_inversion {α : Type*} [LinearOrder α]
    (encode : α → Int64) (xs : Array α)
    (hrev : ∃ x ∈ xs.toList, ∃ y ∈ xs.toList, y < x ∧ encode x < encode y) :
    0 < listInversions (coupledIntrosort xs (xs.map encode)).1.toList := by
  rcases hrev with ⟨x, hx, y, hy, hyx, henc⟩
  rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
  rcases List.mem_iff_getElem.mp hy with ⟨j, hj, rfl⟩
  have hij : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hyx
  have hpos : 0 < strictReversals encode xs.toList := by
    unfold strictReversals
    rw [Finset.card_pos]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine ⟨(⟨i, hi⟩, ⟨j, hj⟩), ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hlt, Or.inr ⟨hyx, henc⟩⟩
    · refine ⟨(⟨j, hj⟩, ⟨i, hi⟩), ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hgt, Or.inl ⟨hyx, henc⟩⟩
  exact lt_of_lt_of_le hpos (coupledIntrosort_inversions_sandwich encode xs).1

/-! ### Exact Inversion-Sensitive Comparison Bounds for `Cslib.Query.insertionSort` -/

/-- Standard comparison oracle answering `LEQuery.le a b` with `decide (a ≤ b)`. -/
def leOracle {α : Type} [LinearOrder α] : {ι : Type} → Cslib.Query.LEQuery α ι → ι :=
  Cslib.Query.LEQuery.oracleOf (fun a b : α ↦ decide (a ≤ b))

private theorem countQueries_orderedInsert_cons {α : Type} [LinearOrder α]
    (a b : α) (l : List α) :
    (Cslib.Query.orderedInsert a (b :: l)).countQueries leOracle =
      1 + if decide (a ≤ b) then 0
          else (Cslib.Query.orderedInsert a l).countQueries leOracle := by
  have h1 : Cslib.Query.orderedInsert a (b :: l) =
      (do
        if ← Cslib.FreeM.lift (Cslib.Query.LEQuery.le a b) then return a :: b :: l
        else return b :: (← Cslib.Query.orderedInsert a l)) :=
    List.orderedInsertM_cons _ a b l
  rw [h1, Cslib.FreeM.countQueries_liftBind]
  simp only [leOracle, Cslib.Query.LEQuery.oracleOf_le]
  by_cases hab : a ≤ b
  · simp [hab, Cslib.FreeM.countQueries_pure]
  · simp [hab]

private theorem countQueries_orderedInsert_bounds {α : Type} [LinearOrder α] (a : α) :
    ∀ s : List α, s.SortedLE →
      s.countP (fun b ↦ decide (b < a)) ≤
        (Cslib.Query.orderedInsert a s).countQueries leOracle ∧
      (Cslib.Query.orderedInsert a s).countQueries leOracle ≤
        s.countP (fun b ↦ decide (b < a)) + (if s = [] then 0 else 1)
  | [], _ => by
      have hnil : Cslib.Query.orderedInsert a [] = pure [a] := List.orderedInsertM_nil _ a
      simp [hnil, Cslib.FreeM.countQueries_pure]
  | b :: l, hs => by
      rw [List.sortedLE_cons] at hs
      rw [countQueries_orderedInsert_cons]
      by_cases hab : a ≤ b
      · have hall_ge : ∀ c ∈ b :: l, ¬ (c < a) := by
          intro c hc
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hcl
          · exact not_lt_of_ge hab
          · exact not_lt_of_ge (le_trans hab (hs.1 c hcl))
        have hcp0 : (b :: l).countP (fun c ↦ decide (c < a)) = 0 := by
          rw [List.countP_eq_zero]
          intro c hc
          simp [hall_ge c hc]
        simp [hab, hcp0]
      · have hba : b < a := lt_of_not_ge hab
        have hih := countQueries_orderedInsert_bounds a l hs.2
        rw [List.countP_cons]
        simp only [hab, decide_false, Bool.false_eq_true, ↓reduceIte, hba, decide_true,
          List.cons_ne_nil]
        split_ifs at hih <;> omega

/-- Section 2 (`main.tex:306`): `Cslib.Query.insertionSort` makes at least `listInversions xs`
comparisons. -/
theorem insertionSort_countQueries_ge_inversions {α : Type} [LinearOrder α] (xs : List α) :
    listInversions xs ≤ (Cslib.Query.insertionSort xs).countQueries leOracle := by
  induction xs with
  | nil =>
      have hnil : Cslib.Query.insertionSort ([] : List α) = pure [] := List.insertionSortM_nil _
      simp [hnil, Cslib.FreeM.countQueries_pure]
  | cons a l ih =>
      rw [listInversions_cons]
      have hcons : Cslib.Query.insertionSort (a :: l) =
          (do Cslib.Query.orderedInsert a (← Cslib.Query.insertionSort l)) :=
        List.insertionSortM_cons _ a l
      rw [hcons, Cslib.FreeM.countQueries_bind]
      have heval : (Cslib.Query.insertionSort l).eval leOracle = l.insertionSort (· ≤ ·) := by
        rw [Cslib.Query.eval_insertionSort]
        congr 1; funext x y
        simp [leOracle, Cslib.Query.LEQuery.oracleOf_le]
      rw [heval]
      have hord := (countQueries_orderedInsert_bounds a (l.insertionSort (· ≤ ·))
        List.sortedLE_insertionSort).1
      have hcp : (l.insertionSort (· ≤ ·)).countP (fun b ↦ decide (b < a)) =
          l.countP (fun b ↦ decide (b < a)) :=
        (List.perm_insertionSort (· ≤ ·) l).countP_eq _
      rw [hcp] at hord
      omega

/-- Section 2 (`main.tex:306`) & Section 3.2 (`main.tex:388-390`): `Cslib.Query.insertionSort`
makes at most `listInversions xs + (xs.length - 1)` comparisons (linear in `N` plus inversions). -/
theorem insertionSort_countQueries_le_inversions_add_length {α : Type} [LinearOrder α]
    (xs : List α) :
    (Cslib.Query.insertionSort xs).countQueries leOracle ≤
      listInversions xs + (xs.length - 1) := by
  induction xs with
  | nil =>
      have hnil : Cslib.Query.insertionSort ([] : List α) = pure [] := List.insertionSortM_nil _
      simp [hnil, Cslib.FreeM.countQueries_pure]
  | cons a l ih =>
      rw [listInversions_cons]
      have hcons : Cslib.Query.insertionSort (a :: l) =
          (do Cslib.Query.orderedInsert a (← Cslib.Query.insertionSort l)) :=
        List.insertionSortM_cons _ a l
      rw [hcons, Cslib.FreeM.countQueries_bind]
      have heval : (Cslib.Query.insertionSort l).eval leOracle = l.insertionSort (· ≤ ·) := by
        rw [Cslib.Query.eval_insertionSort]
        congr 1; funext x y
        simp [leOracle, Cslib.Query.LEQuery.oracleOf_le]
      rw [heval]
      have hord := (countQueries_orderedInsert_bounds a (l.insertionSort (· ≤ ·))
        List.sortedLE_insertionSort).2
      have hperm := List.perm_insertionSort (· ≤ ·) l
      have hcp : (l.insertionSort (· ≤ ·)).countP (fun b ↦ decide (b < a)) =
          l.countP (fun b ↦ decide (b < a)) := hperm.countP_eq _
      rw [hcp] at hord
      cases l with
      | nil =>
          rw [List.insertionSort_nil] at hord ⊢
          simp only [↓reduceIte, Nat.add_zero] at hord
          simp only [List.length_cons, List.length_nil, Nat.sub_self, Nat.add_zero] at ih ⊢
          omega
      | cons b l' =>
          have hne : (b :: l').insertionSort (· ≤ ·) ≠ [] := by
            intro hnil
            have := hperm.length_eq
            rw [hnil] at this
            simp at this
          simp only [hne, ↓reduceIte] at hord
          simp only [List.length_cons] at ih ⊢
          omega

/-- Combined Pass-1 + Pass-2 comparison bound (`main.tex:388-390`): after `coupledIntrosort`,
Pass 2 (`Cslib.Query.insertionSort`) performs at most `encodingDefects encode xs + (xs.size - 1)`
expensive object comparisons (and at most `xs.size - 1`, strictly linear in `N`, when `encode` is
perfect). -/
theorem huskyPass2_insertionSort_countQueries_le {α : Type} [LinearOrder α]
    (encode : α → Int64) (xs : Array α) :
    let xs' := (coupledIntrosort xs (xs.map encode)).1.toList
    (Cslib.Query.insertionSort xs').countQueries leOracle ≤
      encodingDefects encode xs.toList + (xs.size - 1) := by
  dsimp only
  have h1 := insertionSort_countQueries_le_inversions_add_length
    (coupledIntrosort xs (xs.map encode)).1.toList
  have h2 := (coupledIntrosort_inversions_sandwich encode xs).2
  have hlen : (coupledIntrosort xs (xs.map encode)).1.toList.length = xs.size := by
    have hsz := (coupledIntrosort_size xs (xs.map encode)).1
    simpa using hsz
  rw [hlen] at h1
  omega

/-- Pass-1 comparison bound for the merge-sort variation (`main.tex:922`) directly via
`Cslib.Query.mergeSort_countQueries_le`: sorting `N` Husky codes requires at most
`N * Nat.clog 2 N` cheap `Int64` comparisons. -/
theorem mergePass1_countQueries_le (longs : List Int64) :
    (Cslib.Query.mergeSort longs).countQueries
        (Cslib.Query.LEQuery.oracleOf (fun a b : Int64 ↦ decide (a ≤ b))) ≤
      longs.length * Nat.clog 2 longs.length :=
  Cslib.Query.mergeSort_countQueries_le _ longs

end Papers.arxiv_2012_00866
