/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Representation Counts, Frequent Sumsets, and Threshold Parameters (arXiv:2012.12017)

Foundational definitions and structural API for Zhou--Yang's sharpening of Nathanson's theorem on
$h$-fold integer sumsets $(hA)^{(t)}$ (`main.tex`).

## Main declarations

All public declarations live in `namespace Papers.arxiv_2012_12017`.

* **Set-level representation API (`Set`)**:
  `Set.nondecSumReps`, `Set.nsmulRepCount`, `Set.frequentNsmul`, `Set.frequentNsmul_one`,
  `Set.frequentNsmul_antitone_right`, `Set.frequentNsmul_mono_set`,
  `Set.frequentNsmul_add_subset`, `Set.frequentNsmul_mono_of_zero_mem`,
  `Set.nsmulRepCount_univ_two_zero`.
* **Computable finset-level representation API (`Finset`)**:
  `Finset.nondecSumReps`, `Finset.nsmulRepCount`, `Finset.frequentNsmul`,
  `Finset.frequentNsmul_subset_nsmul`, `Finset.mem_frequentNsmul_of_pos`,
  `Finset.coe_frequentNsmul`, `Finset.frequentNsmul_one`, `Finset.frequentNsmul_antitone_right`,
  `Finset.frequentNsmul_mono_set`, `Finset.frequentNsmul_add_subset`,
  `Finset.frequentNsmul_mono_of_zero_mem`, `Finset.frequentNsmul_subset_Icc`.
* **Coefficient-tuple bijection for strictly increasing nonnegative generators (`Finset`)**:
  `Finset.boundedCoeffTuples`, `Finset.coeffTupleEquivNondecSumReps`,
  `Finset.card_filter_coeffTupleEquivNondecSumReps`,
  `Finset.nsmulRepCount_image_eq_card_boundedCoeffTuples`,
  `Finset.mem_frequentNsmul_image_iff_exists_injective`.
* **Threshold parameters $h_t$ and $c'_t$ (`Nat`, `Int`)**:
  `Nat.zhouYangBound`, `Nat.cast_zhouYangBound`, `Nat.cast_zhouYangBound_add_one`,
  `Nat.zhouYangBound_add_one_eq_sum_one_le`, `Int.zhouYangPivot`, `Int.one_le_zhouYangPivot`,
  `Int.cast_zhouYangBound_add_one_eq_sum_one_le`, `Int.zhouYangPivot_eq_sum_subtype`,
  `Int.cast_zhouYangBound_add_one_eq_sum_subtype`, `Int.sum_mul_succ_eq_sum_mul_last_sub`,
  `Int.sum_sub_mul_eq_zhouYangBound_add_one_mul_sub_zhouYangPivot`,
  `Int.sum_subtype_sub_mul_eq_zhouYangBound_add_one_mul_sub_zhouYangPivot`,
  `Int.sum_mul_succ_lt_le_zhouYangPivot`, `Int.sum_lt_le_zhouYangBound_add_one`,
  `Int.sum_mul_sub_le_zhouYangBound_add_one_mul_sub_zhouYangPivot`.

## Source correspondence

* `main.tex`:
  - Section 1 ($r_{A,h}(n)$ and $(hA)^{(t)}$): `Set.nondecSumReps`, `Set.nsmulRepCount`,
    `Set.frequentNsmul`, `Finset.nondecSumReps`, `Finset.nsmulRepCount`, `Finset.frequentNsmul`.
  - Section 2 (Lemma 2.1): `Set.frequentNsmul_add_subset`, `Finset.frequentNsmul_add_subset`.
  - Section 1 & 2 (Theorem 1.1, Lemma 2.2, Lemma 2.3, $h_t$ and $c'_t$):
    `Finset.boundedCoeffTuples`, `Finset.coeffTupleEquivNondecSumReps`,
    `Finset.mem_frequentNsmul_image_iff_exists_injective`, `Nat.zhouYangBound`,
    `Int.zhouYangPivot`, `Int.sum_sub_mul_eq_zhouYangBound_add_one_mul_sub_zhouYangPivot`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2012_12017

/-! ### Set-level representation API -/

namespace Set

/-- The set of nondecreasing `h`-tuples in `A ⊆ ℤ` summing to `n`. -/
@[expose]
def nondecSumReps (A : Set ℤ) (h : ℕ) (n : ℤ) : Set (Fin h → ℤ) :=
  {x : Fin h → ℤ | (∀ i, x i ∈ A) ∧ Monotone x ∧ ∑ i, x i = n}

theorem nondecSumReps_def (A : Set ℤ) (h : ℕ) (n : ℤ) :
    nondecSumReps A h n = {x : Fin h → ℤ | (∀ i, x i ∈ A) ∧ Monotone x ∧ ∑ i, x i = n} :=
  rfl

@[simp, grind =]
theorem mem_nondecSumReps {A : Set ℤ} {h : ℕ} {n : ℤ} {x : Fin h → ℤ} :
    x ∈ nondecSumReps A h n ↔ (∀ i, x i ∈ A) ∧ Monotone x ∧ ∑ i, x i = n :=
  Iff.rfl

/-- The `h`-fold representation count `r_{A, h}(n)` as an extended natural number `ℕ∞`. -/
@[expose]
noncomputable def nsmulRepCount (A : Set ℤ) (h : ℕ) (n : ℤ) : ℕ∞ :=
  (nondecSumReps A h n).encard

theorem nsmulRepCount_def (A : Set ℤ) (h : ℕ) (n : ℤ) :
    nsmulRepCount A h n = (nondecSumReps A h n).encard :=
  rfl

/-- The set `(hA)^{(t)}` of integers with at least `t` nondecreasing `h`-fold representations in
`A`. -/
@[expose]
def frequentNsmul (A : Set ℤ) (h t : ℕ) : Set ℤ :=
  {n : ℤ | (t : ℕ∞) ≤ nsmulRepCount A h n}

theorem frequentNsmul_def (A : Set ℤ) (h t : ℕ) :
    frequentNsmul A h t = {n : ℤ | (t : ℕ∞) ≤ nsmulRepCount A h n} :=
  rfl

@[simp, grind =]
theorem mem_frequentNsmul {A : Set ℤ} {h t : ℕ} {n : ℤ} :
    n ∈ frequentNsmul A h t ↔ (t : ℕ∞) ≤ nsmulRepCount A h n :=
  Iff.rfl

/-- Having at least `1` nondecreasing `h`-tuple representation is equivalent to membership in the
pointwise `h`-fold sumset `h • A`. -/
@[simp]
theorem frequentNsmul_one (A : Set ℤ) (h : ℕ) : frequentNsmul A h 1 = h • A := by
  ext n
  rw [mem_frequentNsmul, nsmulRepCount_def, Nat.cast_one, Set.one_le_encard_iff_nonempty,
    Set.mem_nsmul]
  constructor
  · rintro ⟨x, hx⟩
    rw [mem_nondecSumReps] at hx
    exact ⟨fun i ↦ ⟨x i, hx.1 i⟩, by simp [List.sum_ofFn, hx.2.2]⟩
  · rintro ⟨f, hf⟩
    let y : Fin h → ℤ := fun i ↦ (f i : ℤ)
    refine ⟨y ∘ Tuple.sort y, ?_⟩
    rw [mem_nondecSumReps]
    refine ⟨fun i ↦ (f (Tuple.sort y i)).2, Tuple.monotone_sort y, ?_⟩
    change ∑ i, y (Tuple.sort y i) = n
    rw [Equiv.sum_comp (Tuple.sort y) y]
    simpa [y, List.sum_ofFn] using hf

/-- The frequent sumset `Set.frequentNsmul A h t` is antitone in the threshold `t`. -/
theorem frequentNsmul_antitone_right (A : Set ℤ) (h : ℕ) : Antitone (frequentNsmul A h) := by
  intro t₁ t₂ ht n hn
  rw [mem_frequentNsmul] at hn ⊢
  exact (Nat.cast_le.mpr ht).trans hn

/-- Monotonicity of `Set.frequentNsmul` in the base set `A`. -/
theorem frequentNsmul_mono_set {A B : Set ℤ} (hAB : A ⊆ B) (h t : ℕ) :
    frequentNsmul A h t ⊆ frequentNsmul B h t := by
  intro n hn
  rw [mem_frequentNsmul] at hn ⊢
  refine hn.trans ?_
  rw [nsmulRepCount_def, nsmulRepCount_def]
  exact Set.encard_le_encard fun x hx ↦ ⟨fun i ↦ hAB (hx.1 i), hx.2.1, hx.2.2⟩

/-- Pointwise addition of `A` carries `(hA)^{(t)}` into `((h + 1)A)^{(t)}`. -/
theorem frequentNsmul_add_subset (A : Set ℤ) (h t : ℕ) :
    frequentNsmul A h t + A ⊆ frequentNsmul A (h + 1) t := by
  rintro m ⟨n, hn, b, hb, rfl⟩
  rw [mem_frequentNsmul] at hn ⊢
  refine hn.trans ?_
  rw [nsmulRepCount_def, nsmulRepCount_def]
  let f : (Fin h → ℤ) → (Fin (h + 1) → ℤ) :=
    fun x ↦ (Fin.snoc x b) ∘ Tuple.sort (Fin.snoc x b)
  refine Set.encard_le_encard_of_injOn (f := f) ?_ ?_
  · intro x hx
    rw [mem_nondecSumReps] at hx ⊢
    refine ⟨fun i ↦ ?_, Tuple.monotone_sort _, ?_⟩
    · dsimp only [f, Function.comp_apply]
      refine Fin.lastCases ?_ (fun j ↦ ?_) (Tuple.sort (Fin.snoc x b) i)
      · simpa only [Fin.snoc_last] using hb
      · simpa only [Fin.snoc_castSucc] using hx.1 j
    · dsimp only [f, Function.comp_apply]
      rw [Equiv.sum_comp (Tuple.sort (Fin.snoc x b)) (Fin.snoc x b), Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last, hx.2.2]
  · intro x hx y hy hxy
    rw [mem_nondecSumReps] at hx hy
    have hperm (z : Fin h → ℤ) :
        ((List.ofFn (f z) : List ℤ) : Multiset ℤ) =
          b ::ₘ ((List.ofFn z : List ℤ) : Multiset ℤ) := by
      have h1 : List.Perm (List.ofFn (f z)) (List.ofFn (Fin.snoc z b)) :=
        (Tuple.sort (Fin.snoc z b)).ofFn_comp_perm (Fin.snoc z b)
      have h2 : List.ofFn (Fin.snoc z b) = (List.ofFn z).concat b := by
        rw [List.ofFn_succ']
        simp [Fin.snoc_castSucc, Fin.snoc_last]
      rw [Multiset.coe_eq_coe.mpr h1, h2, List.concat_eq_append, ← Multiset.coe_add, add_comm]
      rfl
    have hm :
        b ::ₘ ((List.ofFn x : List ℤ) : Multiset ℤ) =
          b ::ₘ ((List.ofFn y : List ℤ) : Multiset ℤ) := by
      rw [← hperm x, ← hperm y, hxy]
    have hm' : List.Perm (List.ofFn x) (List.ofFn y) :=
      Multiset.coe_eq_coe.mp ((Multiset.cons_inj_right b).mp hm)
    exact List.ofFn_injective
      (hm'.eq_of_pairwise' hx.2.1.sortedLE_ofFn.pairwise hy.2.1.sortedLE_ofFn.pairwise)

/-- When `0 ∈ A`, `Set.frequentNsmul A h t` is monotone in `h`. -/
theorem frequentNsmul_mono_of_zero_mem {A : Set ℤ} (h0 : (0 : ℤ) ∈ A) {h₁ h₂ : ℕ}
    (hh : h₁ ≤ h₂) (t : ℕ) : frequentNsmul A h₁ t ⊆ frequentNsmul A h₂ t := by
  induction h₂, hh using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ k _ ih =>
    intro n hn
    have hmem : n + 0 ∈ frequentNsmul A k t + A := Set.add_mem_add (ih hn) h0
    simpa only [add_zero] using frequentNsmul_add_subset A k t hmem

/-- Infinite-set witness: `0` has infinitely many nondecreasing `2`-term representations in `ℤ`. -/
theorem nsmulRepCount_univ_two_zero : nsmulRepCount (Set.univ : Set ℤ) 2 0 = ⊤ := by
  rw [nsmulRepCount_def, Set.encard_eq_top_iff]
  let g : ℕ → Fin 2 → ℤ := fun k i ↦ if i = 0 then -(k : ℤ) else (k : ℤ)
  have hg_inj : Function.Injective g := by
    intro k₁ k₂ h
    have h1 := congr_fun h 1
    simp only [g, one_ne_zero, ↓reduceIte, Nat.cast_inj] at h1
    exact h1
  have hsub : Set.range g ⊆ nondecSumReps (Set.univ : Set ℤ) 2 0 := by
    rintro _ ⟨k, rfl⟩
    rw [mem_nondecSumReps]
    refine ⟨fun _ ↦ Set.mem_univ _, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [g]
    · simp [g, Fin.sum_univ_two]
  exact (Set.infinite_range_of_injective hg_inj).mono hsub

end Set

/-! ### Computable finset-level representation API -/

namespace Finset

/-- The finite set of nondecreasing `h`-tuples in `A : Finset ℤ` summing to `n`. -/
@[expose]
def nondecSumReps (A : Finset ℤ) (h : ℕ) (n : ℤ) : Finset (Fin h → ℤ) :=
  (Fintype.piFinset fun _ : Fin h ↦ A).filter fun x ↦ Monotone x ∧ ∑ i, x i = n

theorem nondecSumReps_def (A : Finset ℤ) (h : ℕ) (n : ℤ) :
    nondecSumReps A h n =
      (Fintype.piFinset fun _ : Fin h ↦ A).filter fun x ↦ Monotone x ∧ ∑ i, x i = n :=
  rfl

@[simp, grind =]
theorem mem_nondecSumReps {A : Finset ℤ} {h : ℕ} {n : ℤ} {x : Fin h → ℤ} :
    x ∈ nondecSumReps A h n ↔ (∀ i, x i ∈ A) ∧ Monotone x ∧ ∑ i, x i = n := by
  simp [nondecSumReps, Fintype.mem_piFinset]

@[simp, grind =]
theorem coe_nondecSumReps (A : Finset ℤ) (h : ℕ) (n : ℤ) :
    (nondecSumReps A h n : Set (Fin h → ℤ)) = Set.nondecSumReps (A : Set ℤ) h n := by
  ext x
  simp

/-- The computable `h`-fold representation count `r_{A, h}(n)` for `A : Finset ℤ`. -/
@[expose]
def nsmulRepCount (A : Finset ℤ) (h : ℕ) (n : ℤ) : ℕ :=
  (nondecSumReps A h n).card

theorem nsmulRepCount_def (A : Finset ℤ) (h : ℕ) (n : ℤ) :
    nsmulRepCount A h n = (nondecSumReps A h n).card :=
  rfl

@[simp, grind =]
theorem coe_nsmulRepCount (A : Finset ℤ) (h : ℕ) (n : ℤ) :
    (nsmulRepCount A h n : ℕ∞) = Set.nsmulRepCount (A : Set ℤ) h n := by
  rw [nsmulRepCount_def, Set.nsmulRepCount_def, ← coe_nondecSumReps,
    Set.encard_coe_eq_coe_finsetCard]

/-- The finite set `(hA)^{(t)}` of integers in `h • A` with at least `t` nondecreasing
`h`-fold representations in `A`. -/
@[expose]
def frequentNsmul (A : Finset ℤ) (h t : ℕ) : Finset ℤ :=
  (h • A).filter fun n ↦ t ≤ nsmulRepCount A h n

theorem frequentNsmul_def (A : Finset ℤ) (h t : ℕ) :
    frequentNsmul A h t = (h • A).filter fun n ↦ t ≤ nsmulRepCount A h n :=
  rfl

/-- Every element of `Finset.frequentNsmul A h t` lies in the sumset `h • A`. -/
theorem frequentNsmul_subset_nsmul (A : Finset ℤ) (h t : ℕ) :
    frequentNsmul A h t ⊆ h • A :=
  Finset.filter_subset _ _

@[simp, grind =]
theorem mem_frequentNsmul_of_pos {A : Finset ℤ} {h t : ℕ} (ht : 0 < t) {n : ℤ} :
    n ∈ frequentNsmul A h t ↔ t ≤ nsmulRepCount A h n := by
  rw [frequentNsmul_def, Finset.mem_filter, and_iff_right_iff_imp]
  intro hle
  have hpos : 0 < (nondecSumReps A h n).card := lt_of_lt_of_le ht (nsmulRepCount_def A h n ▸ hle)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  rw [mem_nondecSumReps] at hx
  rw [Finset.mem_nsmul]
  exact ⟨fun i ↦ ⟨x i, hx.1 i⟩, by simp [List.sum_ofFn, hx.2.2]⟩

@[simp, grind =]
theorem coe_frequentNsmul {A : Finset ℤ} {h t : ℕ} (ht : 0 < t) :
    (frequentNsmul A h t : Set ℤ) = Set.frequentNsmul (A : Set ℤ) h t := by
  ext n
  rw [Finset.mem_coe, mem_frequentNsmul_of_pos ht, Set.mem_frequentNsmul, ← coe_nsmulRepCount,
    Nat.cast_le]

@[simp]
theorem frequentNsmul_one (A : Finset ℤ) (h : ℕ) : frequentNsmul A h 1 = h • A :=
  Finset.coe_injective
    (by rw [coe_frequentNsmul Nat.one_pos, Set.frequentNsmul_one, Finset.coe_nsmul])

/-- The frequent sumset `Finset.frequentNsmul A h t` is antitone in `t`. -/
theorem frequentNsmul_antitone_right (A : Finset ℤ) (h : ℕ) : Antitone (frequentNsmul A h) := by
  intro t₁ t₂ ht n hn
  rw [frequentNsmul_def, Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, ht.trans hn.2⟩

/-- Monotonicity of `Finset.frequentNsmul` in `A`. -/
theorem frequentNsmul_mono_set {A B : Finset ℤ} (hAB : A ⊆ B) (h t : ℕ) :
    frequentNsmul A h t ⊆ frequentNsmul B h t := by
  intro n hn
  rw [frequentNsmul_def, Finset.mem_filter] at hn ⊢
  refine ⟨Finset.nsmul_subset_nsmul_left hAB hn.1, hn.2.trans ?_⟩
  rw [nsmulRepCount_def, nsmulRepCount_def]
  exact Finset.card_le_card fun x hx ↦ by
    rw [mem_nondecSumReps] at hx ⊢
    exact ⟨fun i ↦ hAB (hx.1 i), hx.2.1, hx.2.2⟩

/-- Pointwise addition of `A` carries `(hA)^{(t)}` into `((h + 1)A)^{(t)}` for `0 < t`. -/
theorem frequentNsmul_add_subset (A : Finset ℤ) (h : ℕ) {t : ℕ} (ht : 0 < t) :
    frequentNsmul A h t + A ⊆ frequentNsmul A (h + 1) t := by
  intro m hm
  rw [← Finset.mem_coe, coe_frequentNsmul ht]
  rw [← Finset.mem_coe, Finset.coe_add, coe_frequentNsmul ht] at hm
  exact Set.frequentNsmul_add_subset (A : Set ℤ) h t hm

/-- When `0 ∈ A` and `0 < t`, `Finset.frequentNsmul A h t` is monotone in `h`. -/
theorem frequentNsmul_mono_of_zero_mem {A : Finset ℤ} (h0 : (0 : ℤ) ∈ A) {h₁ h₂ : ℕ}
    (hh : h₁ ≤ h₂) {t : ℕ} (ht : 0 < t) : frequentNsmul A h₁ t ⊆ frequentNsmul A h₂ t := by
  intro n hn
  rw [← Finset.mem_coe, coe_frequentNsmul ht] at hn ⊢
  exact Set.frequentNsmul_mono_of_zero_mem (Finset.mem_coe.mpr h0) hh t hn

/-- Range bound for `Finset.frequentNsmul A h t` when `A ⊆ [0, M]` and `0 < t`. -/
theorem frequentNsmul_subset_Icc {A : Finset ℤ} {M : ℤ} (hA : ∀ a ∈ A, 0 ≤ a ∧ a ≤ M)
    (h : ℕ) {t : ℕ} (ht : 0 < t) : frequentNsmul A h t ⊆ Finset.Icc 0 ((h : ℤ) * M) := by
  intro n hn
  have hle : t ≤ nsmulRepCount A h n := (mem_frequentNsmul_of_pos ht).mp hn
  have hpos : 0 < (nondecSumReps A h n).card := lt_of_lt_of_le ht (nsmulRepCount_def A h n ▸ hle)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  rw [mem_nondecSumReps] at hx
  rw [Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · rw [← hx.2.2]
    exact Finset.sum_nonneg fun i _ ↦ (hA _ (hx.1 i)).1
  · calc
      n = ∑ i : Fin h, x i := hx.2.2.symm
      _ ≤ ∑ _i : Fin h, M := Finset.sum_le_sum fun i _ ↦ (hA _ (hx.1 i)).2
      _ = (h : ℤ) * M := by simp

/-! ### Coefficient-tuple bijection for strictly increasing generators -/

/-- The finite set of nonnegative `k`-tuples `x : Fin k → ℕ` with `∑ i, x i ≤ h` and
`∑ i, (x i : ℤ) * a i.succ = n`. -/
@[expose]
def boundedCoeffTuples {k : ℕ} (a : Fin (k + 1) → ℤ) (h : ℕ) (n : ℤ) :
    Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic h).filter
    fun x ↦ ∑ i, x i ≤ h ∧ ∑ i, (x i : ℤ) * a i.succ = n

theorem boundedCoeffTuples_def {k : ℕ} (a : Fin (k + 1) → ℤ) (h : ℕ) (n : ℤ) :
    boundedCoeffTuples a h n =
      (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic h).filter
        fun x ↦ ∑ i, x i ≤ h ∧ ∑ i, (x i : ℤ) * a i.succ = n :=
  rfl

@[simp, grind =]
theorem mem_boundedCoeffTuples {k : ℕ} {a : Fin (k + 1) → ℤ} {h : ℕ} {n : ℤ}
    {x : Fin k → ℕ} :
    x ∈ boundedCoeffTuples a h n ↔ ∑ i, x i ≤ h ∧ ∑ i, (x i : ℤ) * a i.succ = n := by
  rw [boundedCoeffTuples_def, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun hx ↦ hx.2
  · rintro ⟨hsum, hlin⟩
    refine ⟨fun i ↦ Finset.mem_Iic.mpr ?_, hsum, hlin⟩
    exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hsum

private def tailSum {k : ℕ} (x : Fin k → ℕ) (r : ℕ) : ℕ :=
  ∑ m ∈ Finset.univ.filter fun m : Fin k ↦ r ≤ m.1, x m

private lemma tailSum_zero {k : ℕ} (x : Fin k → ℕ) : tailSum x 0 = ∑ m : Fin k, x m := by
  simp [tailSum]

private lemma tailSum_of_ge {k : ℕ} (x : Fin k → ℕ) {r : ℕ} (hr : k ≤ r) : tailSum x r = 0 := by
  have hfilt : (Finset.univ.filter fun m : Fin k ↦ r ≤ m.1) = ∅ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  rw [tailSum, hfilt, Finset.sum_empty]

private lemma tailSum_antitone {k : ℕ} (x : Fin k → ℕ) : Antitone (tailSum x) := by
  intro r₁ r₂ hr
  refine Finset.sum_le_sum_of_subset fun m hm ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
  omega

private lemma tailSum_eq_add_succ {k : ℕ} (x : Fin k → ℕ) (i : Fin k) :
    tailSum x i.1 = x i + tailSum x (i.1 + 1) := by
  have hfilt :
      (Finset.univ.filter fun m : Fin k ↦ i.1 ≤ m.1) =
        insert i (Finset.univ.filter fun m : Fin k ↦ i.1 + 1 ≤ m.1) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [tailSum, hfilt, Finset.sum_insert (by simp)]
  rfl

private lemma card_filter_val_ge_lt {h A B : ℕ} (hAB : A ≤ B) (hBh : B ≤ h) :
    (Finset.univ.filter fun j : Fin h ↦ A ≤ j.1 ∧ j.1 < B).card = B - A := by
  have hsub :
      (Finset.univ.filter fun j : Fin h ↦ j.1 < A) ⊆
        Finset.univ.filter fun j : Fin h ↦ j.1 < B := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    omega
  have hsdiff :
      (Finset.univ.filter fun j : Fin h ↦ A ≤ j.1 ∧ j.1 < B) =
        (Finset.univ.filter fun j : Fin h ↦ j.1 < B) \
          Finset.univ.filter fun j : Fin h ↦ j.1 < A := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    omega
  rw [hsdiff, Finset.card_sdiff_of_subset hsub, Fin.card_filter_val_lt, Fin.card_filter_val_lt,
    min_eq_right hBh, min_eq_right (hAB.trans hBh)]

private lemma thresh_count_eq_succ_iff {k h : ℕ} (x : Fin k → ℕ) (i : Fin k) (j : Fin h) :
    (Finset.univ.filter fun m : Fin k ↦ h - tailSum x m.1 ≤ j.1).card = i.1 + 1 ↔
      h - tailSum x i.1 ≤ j.1 ∧ j.1 < h - tailSum x (i.1 + 1) := by
  let S := Finset.univ.filter fun m : Fin k ↦ h - tailSum x m.1 ≤ j.1
  change S.card = i.1 + 1 ↔ _
  constructor
  · intro hS
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have hj : j.1 < h - tailSum x i.1 := Nat.lt_of_not_le hlt
      have hsub : S ⊆ Finset.univ.filter fun m : Fin k ↦ m.1 < i.1 := by
        intro m hm
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        by_contra hle
        have him : tailSum x m.1 ≤ tailSum x i.1 := tailSum_antitone x (Nat.le_of_not_lt hle)
        omega
      have hcard := (Finset.card_le_card hsub).trans_eq (Fin.card_filter_val_lt)
      rw [min_eq_right i.isLt.le] at hcard
      omega
    · by_contra hle
      have hj : h - tailSum x (i.1 + 1) ≤ j.1 := Nat.le_of_not_lt hle
      by_cases hik : i.1 + 1 = k
      · have h0 : tailSum x (i.1 + 1) = 0 := tailSum_of_ge x hik.ge
        rw [h0, Nat.sub_zero] at hj
        exact Nat.not_lt_of_ge hj j.isLt
      · have hi' : i.1 + 1 < k := Nat.lt_of_le_of_ne i.isLt hik
        have hsub : (Finset.univ.filter fun m : Fin k ↦ m.1 < i.1 + 2) ⊆ S := by
          intro m hm
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
          have hmle : tailSum x (i.1 + 1) ≤ tailSum x m.1 := tailSum_antitone x (by omega)
          omega
        have hcard := (Finset.card_le_card hsub)
        rw [Fin.card_filter_val_lt, min_eq_right (by omega)] at hcard
        omega
  · rintro ⟨hlo, hhi⟩
    have hEq : S = Finset.univ.filter fun m : Fin k ↦ m.1 < i.1 + 1 := by
      ext m
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hm
        by_contra hlt
        have hmle : tailSum x m.1 ≤ tailSum x (i.1 + 1) := tailSum_antitone x (by omega)
        omega
      · intro hm
        have hmle : tailSum x i.1 ≤ tailSum x m.1 := tailSum_antitone x (by omega)
        omega
    rw [hEq, Fin.card_filter_val_lt, min_eq_right i.isLt]

private lemma card_filter_thresh_eq_coeff {k h : ℕ} {a : Fin (k + 1) → ℤ}
    (ha : StrictMono a) {x : Fin k → ℕ} (hx : ∑ m : Fin k, x m ≤ h) (i : Fin k) :
    (Finset.univ.filter fun j : Fin h ↦
      a ⟨(Finset.univ.filter fun m : Fin k ↦ h - tailSum x m.1 ≤ j.1).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin k))⟩ =
        a i.succ).card = x i := by
  have hfilt :
      (Finset.univ.filter fun j : Fin h ↦
        a ⟨(Finset.univ.filter fun m : Fin k ↦ h - tailSum x m.1 ≤ j.1).card,
          Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin k))⟩ =
          a i.succ) =
        Finset.univ.filter fun j : Fin h ↦
          h - tailSum x i.1 ≤ j.1 ∧ j.1 < h - tailSum x (i.1 + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ha.injective.eq_iff, Fin.ext_iff, Fin.val_succ]
    exact thresh_count_eq_succ_iff x i j
  have hle : h - tailSum x i.1 ≤ h - tailSum x (i.1 + 1) :=
    Nat.sub_le_sub_left (tailSum_antitone x (Nat.le_succ i.1)) h
  have hle_h : h - tailSum x (i.1 + 1) ≤ h := Nat.sub_le h _
  rw [hfilt, card_filter_val_ge_lt hle hle_h]
  have hts : tailSum x i.1 ≤ h :=
    (tailSum_antitone x (Nat.zero_le i.1)).trans ((tailSum_zero x).symm ▸ hx)
  have hts_eq := tailSum_eq_add_succ x i
  omega

/-- Explicit bijection between bounded nonnegative coefficient tuples `x ∈ boundedCoeffTuples a h n`
and nondecreasing `h`-term representations `y ∈ nondecSumReps (Finset.univ.image a) h n` for a
strictly increasing sequence `0 = a 0 < a 1 < ... < a k`. -/
@[expose]
def coeffTupleEquivNondecSumReps {k : ℕ} {a : Fin (k + 1) → ℤ} (ha₀ : a 0 = 0)
    (ha : StrictMono a) (h : ℕ) (n : ℤ) :
    {x // x ∈ boundedCoeffTuples a h n} ≃
      {y // y ∈ nondecSumReps (Finset.univ.image a) h n} where
  toFun x :=
    ⟨fun j ↦
      a ⟨(Finset.univ.filter fun i : Fin k ↦
        h - ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ i ≤ m), (x : Fin k → ℕ) m ≤ j.1).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin k))⟩, by
      obtain ⟨hx_sum, hx_lin⟩ := mem_boundedCoeffTuples.mp x.2
      rw [mem_nondecSumReps]
      let c : Fin h → Fin (k + 1) := fun j ↦
        ⟨(Finset.univ.filter fun i : Fin k ↦
          h - tailSum (x : Fin k → ℕ) i.1 ≤ j.1).card,
          Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin k))⟩
      have hc_eq :
          (fun j : Fin h ↦
            a ⟨(Finset.univ.filter fun i : Fin k ↦
              h - ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ i ≤ m),
                (x : Fin k → ℕ) m ≤ j.1).card,
              Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin k))⟩) =
            fun j ↦ a (c j) := by
        ext j
        congr 1
      rw [hc_eq]
      refine ⟨fun j ↦ Finset.mem_image_of_mem a (Finset.mem_univ _), ?_, ?_⟩
      · intro j₁ j₂ hj
        apply ha.monotone
        rw [Fin.le_def]
        dsimp only [c]
        refine Finset.card_le_card fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.trans hj
      · have hfib := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (Fin h))) (t := (Finset.univ : Finset (Fin (k + 1))))
          (g := c) (fun j _ ↦ Finset.mem_univ (c j)) (fun j ↦ a (c j))
        have hfib' :
            ∑ j : Fin h, a (c j) =
              ∑ r : Fin (k + 1),
                ((Finset.univ.filter fun j : Fin h ↦ c j = r).card : ℤ) * a r := by
          rw [← hfib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_congr rfl fun j hj ↦ congrArg a (Finset.mem_filter.mp hj).2,
            Finset.sum_const, nsmul_eq_mul]
        rw [hfib', Fin.sum_univ_succ, ha₀, mul_zero, zero_add]
        have hterm :
            ∑ i : Fin k,
                ((Finset.univ.filter fun j : Fin h ↦ c j = i.succ).card : ℤ) * a i.succ =
              ∑ i : Fin k, ((x : Fin k → ℕ) i : ℤ) * a i.succ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hfilt :
              (Finset.univ.filter fun j : Fin h ↦ c j = i.succ) =
                Finset.univ.filter fun j : Fin h ↦ a (c j) = a i.succ := by
            ext j; simp [ha.injective.eq_iff]
          rw [hfilt, card_filter_thresh_eq_coeff ha hx_sum i]
        rw [hterm, hx_lin]⟩
  invFun y :=
    ⟨fun i ↦ (Finset.univ.filter fun j : Fin h ↦ (y : Fin h → ℤ) j = a i.succ).card, by
      have hy := mem_nondecSumReps.mp y.2
      rw [mem_boundedCoeffTuples]
      have hdisj :
          Set.PairwiseDisjoint (Finset.univ : Finset (Fin (k + 1)))
            (fun r : Fin (k + 1) ↦
              Finset.univ.filter fun j : Fin h ↦ (y : Fin h → ℤ) j = a r) := by
        intro r₁ _ r₂ _ hr
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro j hj₁ hj₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        exact hr (ha.injective (hj₁.symm.trans hj₂))
      have hunion :
          (Finset.univ : Finset (Fin (k + 1))).biUnion
            (fun r : Fin (k + 1) ↦ Finset.univ.filter fun j : Fin h ↦ (y : Fin h → ℤ) j = a r) =
            Finset.univ := by
        ext j
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
        obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (hy.1 j)
        exact ⟨r, hr.symm⟩
      have hcard_total :
          ∑ r : Fin (k + 1),
              (Finset.univ.filter fun j : Fin h ↦ (y : Fin h → ℤ) j = a r).card = h := by
        rw [← Finset.card_biUnion hdisj, hunion, Finset.card_fin]
      refine ⟨?_, ?_⟩
      · rw [Fin.sum_univ_succ] at hcard_total; omega
      · have hsum_part :
            ∑ r : Fin (k + 1),
                ((Finset.univ.filter fun j : Fin h ↦ (y : Fin h → ℤ) j = a r).card : ℤ) * a r =
              ∑ j : Fin h, (y : Fin h → ℤ) j := by
          conv_rhs => rw [← hunion, Finset.sum_biUnion hdisj]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2,
            Finset.sum_const, nsmul_eq_mul]
        rw [Fin.sum_univ_succ, ha₀, mul_zero, zero_add] at hsum_part
        exact hsum_part.trans hy.2.2⟩
  left_inv x := by
    obtain ⟨hx_sum, _⟩ := mem_boundedCoeffTuples.mp x.2
    ext i
    dsimp only
    convert card_filter_thresh_eq_coeff ha hx_sum i using 3
    simp only [tailSum, Fin.le_def]
    rfl
  right_inv y := by
    have hy := mem_nondecSumReps.mp y.2
    ext j
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (hy.1 j)
    dsimp only
    have hdisj :
        ∀ i : Fin k,
          Set.PairwiseDisjoint (Finset.univ.filter fun m : Fin k ↦ i ≤ m)
            (fun m : Fin k ↦
              Finset.univ.filter fun j' : Fin h ↦ (y : Fin h → ℤ) j' = a m.succ) := by
      intro i m₁ _ m₂ _ hm
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro j' hj₁ hj₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      exact hm (Fin.succ_injective k (ha.injective (hj₁.symm.trans hj₂)))
    have hunion (i : Fin k) :
        (Finset.univ.filter fun m : Fin k ↦ i ≤ m).biUnion
          (fun m : Fin k ↦ Finset.univ.filter fun j' : Fin h ↦ (y : Fin h → ℤ) j' = a m.succ) =
          Finset.univ.filter fun j' : Fin h ↦ a i.succ ≤ (y : Fin h → ℤ) j' := by
      ext j'
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨m, him, hm⟩
        rw [hm]; exact ha.monotone (Fin.succ_le_succ_iff.mpr him)
      · intro hj'
        obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (hy.1 j')
        rw [← hs] at hj'
        have hs_le : i.succ ≤ s := ha.le_iff_le.mp hj'
        have hs0 : 0 < s.1 := lt_of_lt_of_le (Nat.succ_pos i.1) hs_le
        refine ⟨⟨s.1 - 1, by omega⟩, ?_, ?_⟩
        · change i.1 ≤ s.1 - 1; change i.1 + 1 ≤ s.1 at hs_le; omega
        · rw [← hs]; congr 1; ext1; simp [Nat.sub_add_cancel hs0]
    have hthresh (i : Fin k) :
        h - ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ i ≤ m),
            (Finset.univ.filter fun j' : Fin h ↦ (y : Fin h → ℤ) j' = a m.succ).card =
          (Finset.univ.filter fun j' : Fin h ↦ (y : Fin h → ℤ) j' < a i.succ).card := by
      rw [← Finset.card_biUnion (hdisj i), hunion i]
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin h))) (p := fun j' ↦ (y : Fin h → ℤ) j' < a i.succ)
      simp only [Finset.card_univ, Fintype.card_fin, not_lt] at hsplit
      omega
    have hfilt_eq :
        (Finset.univ.filter fun i : Fin k ↦
          h - ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ i ≤ m),
            (Finset.univ.filter fun j' : Fin h ↦ (y : Fin h → ℤ) j' = a m.succ).card ≤ j.1) =
          Finset.univ.filter fun i : Fin k ↦ i.1 < r.1 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hthresh i, ← not_lt, Tuple.lt_card_lt_iff_apply_lt_of_monotone hy.2.1, not_lt, ← hr,
        ha.le_iff_le, Fin.le_def, Fin.val_succ]
      omega
    refine (congrArg a (Fin.ext ?_)).trans hr
    dsimp only
    rw [hfilt_eq, Fin.card_filter_val_lt, min_eq_right (Nat.le_of_lt_succ r.isLt)]

@[simp]
theorem coeffTupleEquivNondecSumReps_apply_coe {k : ℕ} {a : Fin (k + 1) → ℤ} (ha₀ : a 0 = 0)
    (ha : StrictMono a) (h : ℕ) (n : ℤ) (x : {x // x ∈ boundedCoeffTuples a h n}) (j : Fin h) :
    (coeffTupleEquivNondecSumReps ha₀ ha h n x : Fin h → ℤ) j =
      a ⟨(Finset.univ.filter fun i : Fin k ↦
        h - ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ i ≤ m), (x : Fin k → ℕ) m ≤ j.1).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin k))⟩ :=
  rfl

@[simp]
theorem coeffTupleEquivNondecSumReps_symm_apply_coe {k : ℕ} {a : Fin (k + 1) → ℤ}
    (ha₀ : a 0 = 0) (ha : StrictMono a) (h : ℕ) (n : ℤ)
    (y : {y // y ∈ nondecSumReps (Finset.univ.image a) h n}) (i : Fin k) :
    ((coeffTupleEquivNondecSumReps ha₀ ha h n).symm y : Fin k → ℕ) i =
      (Finset.univ.filter fun j : Fin h ↦ (y : Fin h → ℤ) j = a i.succ).card :=
  rfl

/-- In the nondecreasing tuple associated to `x`, `a i.succ` occurs exactly `(x : Fin k → ℕ) i`
times. -/
theorem card_filter_coeffTupleEquivNondecSumReps {k : ℕ} {a : Fin (k + 1) → ℤ} (ha₀ : a 0 = 0)
    (ha : StrictMono a) (h : ℕ) (n : ℤ) (x : {x // x ∈ boundedCoeffTuples a h n}) (i : Fin k) :
    (Finset.univ.filter fun j : Fin h ↦
      (coeffTupleEquivNondecSumReps ha₀ ha h n x : Fin h → ℤ) j = a i.succ).card =
      (x : Fin k → ℕ) i := by
  rw [← coeffTupleEquivNondecSumReps_symm_apply_coe ha₀ ha h n]
  rw [Equiv.symm_apply_apply]

/-- For `0 = a 0 < a 1 < ... < a k`, the `h`-fold representation count of `n` in `image a`
equals the cardinality of `boundedCoeffTuples a h n`. -/
theorem nsmulRepCount_image_eq_card_boundedCoeffTuples {k : ℕ} {a : Fin (k + 1) → ℤ}
    (ha₀ : a 0 = 0) (ha : StrictMono a) (h : ℕ) (n : ℤ) :
    nsmulRepCount (Finset.univ.image a) h n = (boundedCoeffTuples a h n).card := by
  rw [nsmulRepCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact (Fintype.card_congr (coeffTupleEquivNondecSumReps ha₀ ha h n)).symm

/-- For `0 = a 0 < a 1 < ... < a k` and `0 < t`, `n` belongs to `(h • image a)^{(t)}` if and only
if there exist `t` distinct nonnegative `k`-tuples `x s` with `∑ i, x s i ≤ h` and
`∑ i, (x s i : ℤ) * a i.succ = n`. -/
theorem mem_frequentNsmul_image_iff_exists_injective {k : ℕ} {a : Fin (k + 1) → ℤ}
    (ha₀ : a 0 = 0) (ha : StrictMono a) (h : ℕ) {t : ℕ} (ht : 0 < t) {n : ℤ} :
    n ∈ frequentNsmul (Finset.univ.image a) h t ↔
      ∃ x : Fin t → Fin k → ℕ, Function.Injective x ∧
        ∀ s, (∑ i, x s i ≤ h) ∧ ∑ i, (x s i : ℤ) * a i.succ = n := by
  rw [mem_frequentNsmul_of_pos ht, nsmulRepCount_image_eq_card_boundedCoeffTuples ha₀ ha h n]
  constructor
  · intro hcard
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard
    let e : Fin t ≃ S := (S.equivFinOfCardEq hS_card).symm
    refine ⟨fun s ↦ (e s).1, fun s₁ s₂ hs ↦ e.injective (Subtype.ext hs), fun s ↦ ?_⟩
    exact mem_boundedCoeffTuples.mp (hS_sub (e s).2)
  · rintro ⟨x, hx_inj, hx_mem⟩
    have hsub : Finset.univ.image x ⊆ boundedCoeffTuples a h n := by
      intro y hy
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hy
      exact mem_boundedCoeffTuples.mpr (hx_mem s)
    calc
      t = (Finset.univ : Finset (Fin t)).card := (Finset.card_fin t).symm
      _ = (Finset.univ.image x).card := (Finset.card_image_of_injective Finset.univ hx_inj).symm
      _ ≤ (boundedCoeffTuples a h n).card := Finset.card_le_card hsub

end Finset

/-! ### Threshold parameters `h_t` and `c'_t` -/

namespace Nat

/-- The Zhou--Yang threshold `h_t = ∑_{i=2}^k (t * a_i - 1) - 1`. -/
@[expose]
def zhouYangBound {k : ℕ} (a : Fin (k + 1) → ℤ) (t : ℕ) : ℕ :=
  (∑ i : Fin (k + 1) with 2 ≤ i.1, (t * (a i).natAbs - 1)) - 1

theorem zhouYangBound_def {k : ℕ} (a : Fin (k + 1) → ℤ) (t : ℕ) :
    zhouYangBound a t = (∑ i : Fin (k + 1) with 2 ≤ i.1, (t * (a i).natAbs - 1)) - 1 :=
  rfl

private lemma two_le_apply_of_two_le {k : ℕ} {a : Fin (k + 1) → ℤ} (ha₀ : a 0 = 0)
    (ha : StrictMono a) {i : Fin (k + 1)} (hi : 2 ≤ i.1) : (2 : ℤ) ≤ a i := by
  have h01 : a 0 < a ⟨1, by omega⟩ := ha (by simp [Fin.lt_def])
  have h1i : a ⟨1, by omega⟩ < a i := ha (by simp [Fin.lt_def]; omega)
  linarith

private lemma one_le_sum_zhouYangBound {k : ℕ} (hk : 2 ≤ k) {a : Fin (k + 1) → ℤ}
    (ha₀ : a 0 = 0) (ha : StrictMono a) {t : ℕ} (ht : 0 < t) :
    1 ≤ ∑ i : Fin (k + 1) with 2 ≤ i.1, (t * (a i).natAbs - 1) := by
  let i₂ : Fin (k + 1) := ⟨2, by omega⟩
  have hi₂_mem : i₂ ∈ (Finset.univ.filter fun i : Fin (k + 1) ↦ 2 ≤ i.1) := by
    simp [i₂]
  have ha₂ : (2 : ℤ) ≤ a i₂ := two_le_apply_of_two_le ha₀ ha (by simp [i₂])
  have hterm : 1 ≤ t * (a i₂).natAbs - 1 := by
    have hnat : 2 ≤ (a i₂).natAbs := by omega
    have hmul : 2 ≤ t * (a i₂).natAbs := by nlinarith
    omega
  exact hterm.trans
    (Finset.single_le_sum (f := fun i : Fin (k + 1) ↦ t * (a i).natAbs - 1)
      (fun _ _ ↦ Nat.zero_le _) hi₂_mem)

/-- Integer cast of `Nat.zhouYangBound a t` when `2 ≤ k`, `a 0 = 0`, `StrictMono a`, and
`0 < t`. -/
theorem cast_zhouYangBound {k : ℕ} (hk : 2 ≤ k) {a : Fin (k + 1) → ℤ} (ha₀ : a 0 = 0)
    (ha : StrictMono a) {t : ℕ} (ht : 0 < t) :
    (Nat.zhouYangBound a t : ℤ) =
      (∑ i : Fin (k + 1) with 2 ≤ i.1, ((t : ℤ) * a i - 1)) - 1 := by
  have hge := one_le_sum_zhouYangBound hk ha₀ ha ht
  rw [zhouYangBound_def, Nat.cast_sub hge, Nat.cast_one, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi2 : 2 ≤ i.1 := (Finset.mem_filter.mp hi).2
  have hai : (2 : ℤ) ≤ a i := two_le_apply_of_two_le ha₀ ha hi2
  have hnat : 2 ≤ (a i).natAbs := by omega
  have hmul : 1 ≤ t * (a i).natAbs := by nlinarith
  rw [Nat.cast_sub hmul, Nat.cast_mul, Nat.cast_one, Int.natAbs_of_nonneg (by omega)]

/-- Integer cast of `Nat.zhouYangBound a t + 1` when `2 ≤ k`, `a 0 = 0`, `StrictMono a`, and
`0 < t`. -/
theorem cast_zhouYangBound_add_one {k : ℕ} (hk : 2 ≤ k) {a : Fin (k + 1) → ℤ} (ha₀ : a 0 = 0)
    (ha : StrictMono a) {t : ℕ} (ht : 0 < t) :
    ((Nat.zhouYangBound a t + 1 : ℕ) : ℤ) =
      ∑ i : Fin (k + 1) with 2 ≤ i.1, ((t : ℤ) * a i - 1) := by
  rw [Nat.cast_add, Nat.cast_one, cast_zhouYangBound hk ha₀ ha ht]
  ring

/-- Reindexing `Nat.zhouYangBound a t + 1` onto `i : Fin k` with `1 ≤ i.1`. -/
theorem zhouYangBound_add_one_eq_sum_one_le {k : ℕ} (hk : 2 ≤ k) {a : Fin (k + 1) → ℤ}
    (ha₀ : a 0 = 0) (ha : StrictMono a) {t : ℕ} (ht : 0 < t) :
    Nat.zhouYangBound a t + 1 =
      ∑ i : Fin k with 1 ≤ i.1, (t * (a i.succ).natAbs - 1) := by
  rw [zhouYangBound_def, Nat.sub_add_cancel (one_le_sum_zhouYangBound hk ha₀ ha ht)]
  symm
  refine Finset.sum_bij (fun i _ ↦ i.succ) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ] at hi ⊢
    omega
  · intro i₁ _ i₂ _ h
    exact Fin.succ_injective k h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨⟨i.1 - 1, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · ext1
      simp only [Fin.val_succ]
      omega
  · intro i _
    rfl

end Nat

namespace Int

/-- The Zhou--Yang pivot `c'_t = ∑_{i=1}^{k-1} a_i * (t * a_{i+1} - 1)`. -/
@[expose]
def zhouYangPivot {k : ℕ} (a : Fin (k + 1) → ℤ) (t : ℕ) : ℤ :=
  ∑ i : Fin k with 1 ≤ i.1, a i.castSucc * ((t : ℤ) * a i.succ - 1)

theorem zhouYangPivot_def {k : ℕ} (a : Fin (k + 1) → ℤ) (t : ℕ) :
    zhouYangPivot a t = ∑ i : Fin k with 1 ≤ i.1, a i.castSucc * ((t : ℤ) * a i.succ - 1) :=
  rfl

/-- Positivity bound `1 ≤ Int.zhouYangPivot a t` when `2 ≤ k`, `a 0 = 0`, `StrictMono a`, and
`0 < t`. -/
theorem one_le_zhouYangPivot {k : ℕ} (hk : 2 ≤ k) {a : Fin (k + 1) → ℤ} (ha₀ : a 0 = 0)
    (ha : StrictMono a) {t : ℕ} (ht : 0 < t) : 1 ≤ Int.zhouYangPivot a t := by
  rw [zhouYangPivot_def]
  let i₁ : Fin k := ⟨1, by omega⟩
  have hi₁_mem : i₁ ∈ (Finset.univ.filter fun i : Fin k ↦ 1 ≤ i.1) := by
    simp [i₁]
  have hnonneg :
      ∀ i ∈ (Finset.univ.filter fun i : Fin k ↦ 1 ≤ i.1),
        0 ≤ a i.castSucc * ((t : ℤ) * a i.succ - 1) := by
    intro i hi
    have hi1 : 1 ≤ i.1 := (Finset.mem_filter.mp hi).2
    have ha_left : 1 ≤ a i.castSucc := by
      have h0i : a 0 < a i.castSucc := ha (by simp [Fin.lt_def]; omega)
      omega
    have ha_right : 2 ≤ a i.succ := by
      have h01 : a 0 < a ⟨1, by omega⟩ := ha (by simp [Fin.lt_def])
      have h1s : a ⟨1, by omega⟩ < a i.succ := ha (by simp [Fin.lt_def]; omega)
      omega
    have ht1 : (1 : ℤ) ≤ t := Int.ofNat_le.mpr ht
    have hfac : 1 ≤ (t : ℤ) * a i.succ - 1 := by nlinarith
    exact mul_nonneg (by omega) (by omega)
  have hterm : 1 ≤ a i₁.castSucc * ((t : ℤ) * a i₁.succ - 1) := by
    have ha_left : 1 ≤ a i₁.castSucc := by
      have h01 : a 0 < a i₁.castSucc := ha (by simp [Fin.lt_def, i₁])
      omega
    have ha_right : 2 ≤ a i₁.succ := by
      have h01 : a 0 < a i₁.castSucc := ha (by simp [Fin.lt_def, i₁])
      have h12 : a i₁.castSucc < a i₁.succ := ha Fin.castSucc_lt_succ
      omega
    have ht1 : (1 : ℤ) ≤ t := Int.ofNat_le.mpr ht
    have hfac : 1 ≤ (t : ℤ) * a i₁.succ - 1 := by nlinarith
    nlinarith
  exact hterm.trans (Finset.single_le_sum hnonneg hi₁_mem)

/-- Reindexing `((Nat.zhouYangBound a t + 1 : ℕ) : ℤ)` onto `i : Fin k` with `1 ≤ i.1`. -/
theorem cast_zhouYangBound_add_one_eq_sum_one_le {k : ℕ} (hk : 2 ≤ k) {a : Fin (k + 1) → ℤ}
    (ha₀ : a 0 = 0) (ha : StrictMono a) {t : ℕ} (ht : 0 < t) :
    ((Nat.zhouYangBound a t + 1 : ℕ) : ℤ) =
      ∑ i : Fin k with 1 ≤ i.1, ((t : ℤ) * a i.succ - 1) := by
  rw [Nat.cast_zhouYangBound_add_one hk ha₀ ha ht]
  symm
  refine Finset.sum_bij (fun i _ ↦ i.succ) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ] at hi ⊢
    omega
  · intro i₁ _ i₂ _ h
    exact Fin.succ_injective k h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨⟨i.1 - 1, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · ext1
      simp only [Fin.val_succ]
      omega
  · intro i _
    rfl

private def finSuccLtEquivFilterOneLe (k : ℕ) :
    {j : Fin k // j.1 + 1 < k} ≃
      {i : Fin k // i ∈ Finset.univ.filter fun i : Fin k ↦ 1 ≤ i.1} where
  toFun j := ⟨⟨j.1.1 + 1, j.2⟩, by simp⟩
  invFun i := ⟨⟨i.1.1 - 1, by omega⟩, by
    have hi : 1 ≤ i.1.1 := (Finset.mem_filter.mp i.2).2
    change (i.1.1 - 1) + 1 < k
    omega⟩
  left_inv j := by ext1; ext1; simp
  right_inv i := by
    have hi : 1 ≤ i.1.1 := (Finset.mem_filter.mp i.2).2
    ext1; ext1
    change (i.1.1 - 1) + 1 = i.1.1
    omega

private def finFilterSuccLtEquivSubtype (k : ℕ) :
    {j : Fin k // j ∈ Finset.univ.filter fun j : Fin k ↦ j.1 + 1 < k} ≃
      {j : Fin k // j.1 + 1 < k} where
  toFun j := ⟨j.1, (Finset.mem_filter.mp j.2).2⟩
  invFun j := ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reindexing `Int.zhouYangPivot a t` onto the subtype `{j : Fin k // j.1 + 1 < k}`. -/
theorem zhouYangPivot_eq_sum_subtype {k : ℕ} (a : Fin (k + 1) → ℤ) (t : ℕ) :
    zhouYangPivot a t =
      ∑ j : {j : Fin k // j.1 + 1 < k},
        a j.1.succ * ((t : ℤ) * a ⟨j.1.1 + 2, Nat.succ_lt_succ j.2⟩ - 1) := by
  rw [zhouYangPivot_def, ← Finset.sum_coe_sort (Finset.univ.filter fun i : Fin k ↦ 1 ≤ i.1)]
  exact (Fintype.sum_equiv (finSuccLtEquivFilterOneLe k) _ _ fun _ ↦ rfl).symm

/-- Reindexing `((Nat.zhouYangBound a t + 1 : ℕ) : ℤ)` onto the subtype
`{j : Fin k // j.1 + 1 < k}`. -/
theorem cast_zhouYangBound_add_one_eq_sum_subtype {k : ℕ} (hk : 2 ≤ k) {a : Fin (k + 1) → ℤ}
    (ha₀ : a 0 = 0) (ha : StrictMono a) {t : ℕ} (ht : 0 < t) :
    ((Nat.zhouYangBound a t + 1 : ℕ) : ℤ) =
      ∑ j : {j : Fin k // j.1 + 1 < k},
        ((t : ℤ) * a ⟨j.1.1 + 2, Nat.succ_lt_succ j.2⟩ - 1) := by
  rw [cast_zhouYangBound_add_one_eq_sum_one_le hk ha₀ ha ht,
    ← Finset.sum_coe_sort (Finset.univ.filter fun i : Fin k ↦ 1 ≤ i.1)]
  exact (Fintype.sum_equiv (finSuccLtEquivFilterOneLe k) _ _ fun _ ↦ rfl).symm

/-- Rewriting `∑ j : Fin k, x j * a j.succ` around the top term `a (Fin.last k)`. -/
theorem sum_mul_succ_eq_sum_mul_last_sub {k : ℕ} (hk : 1 ≤ k) (a : Fin (k + 1) → ℤ)
    (x : Fin k → ℤ) :
    ∑ j : Fin k, x j * a j.succ =
      (∑ j : Fin k, x j) * a (Fin.last k) -
        ∑ j : Fin k with j.1 + 1 < k, x j * (a (Fin.last k) - a j.succ) := by
  let lastIdx : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  have hsplit (f : Fin k → ℤ) :
      ∑ j : Fin k, f j = (∑ j : Fin k with j.1 + 1 < k, f j) + f lastIdx := by
    have hpart := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Fin k))) (p := fun j : Fin k ↦ j.1 + 1 < k) f
    have hsingleton :
        (Finset.univ.filter fun j : Fin k ↦ ¬ (j.1 + 1 < k)) = {lastIdx} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        lastIdx]
      omega
    rw [hsingleton, Finset.sum_singleton] at hpart
    exact hpart.symm
  have halast : a lastIdx.succ = a (Fin.last k) := by
    congr 1
    ext1
    simp [lastIdx]
    omega
  rw [hsplit (fun j ↦ x j * a j.succ), halast, hsplit x]
  have hdiff :
      ∑ j : Fin k with j.1 + 1 < k, x j * (a (Fin.last k) - a j.succ) =
        (∑ j : Fin k with j.1 + 1 < k, x j) * a (Fin.last k) -
          ∑ j : Fin k with j.1 + 1 < k, x j * a j.succ := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_mul]
  rw [hdiff]
  ring

/-- Key identity connecting the Zhou--Yang difference sum over `1 ≤ i.1` to `Nat.zhouYangBound`
and `Int.zhouYangPivot`. -/
theorem sum_sub_mul_eq_zhouYangBound_add_one_mul_sub_zhouYangPivot {k : ℕ} (hk : 2 ≤ k)
    {a : Fin (k + 1) → ℤ} (ha₀ : a 0 = 0) (ha : StrictMono a) {t : ℕ} (ht : 0 < t) :
    ∑ i : Fin k with 1 ≤ i.1,
        ((t : ℤ) * a i.succ - 1) * (a (Fin.last k) - a i.castSucc) =
      ((Nat.zhouYangBound a t + 1 : ℕ) : ℤ) * a (Fin.last k) - Int.zhouYangPivot a t := by
  have hexpand :
      ∑ i : Fin k with 1 ≤ i.1,
          ((t : ℤ) * a i.succ - 1) * (a (Fin.last k) - a i.castSucc) =
        (∑ i : Fin k with 1 ≤ i.1, ((t : ℤ) * a i.succ - 1)) * a (Fin.last k) -
          ∑ i : Fin k with 1 ≤ i.1, a i.castSucc * ((t : ℤ) * a i.succ - 1) := by
    have hmul :
        ∀ i ∈ (Finset.univ.filter fun i : Fin k ↦ 1 ≤ i.1),
          ((t : ℤ) * a i.succ - 1) * (a (Fin.last k) - a i.castSucc) =
            ((t : ℤ) * a i.succ - 1) * a (Fin.last k) -
              a i.castSucc * ((t : ℤ) * a i.succ - 1) := by
      intro i _
      ring
    rw [Finset.sum_congr rfl hmul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [hexpand, ← cast_zhouYangBound_add_one_eq_sum_one_le hk ha₀ ha ht, ← zhouYangPivot_def]

/-- Subtype version of `Int.sum_sub_mul_eq_zhouYangBound_add_one_mul_sub_zhouYangPivot` over
`{j : Fin k // j.1 + 1 < k}`. -/
theorem sum_subtype_sub_mul_eq_zhouYangBound_add_one_mul_sub_zhouYangPivot {k : ℕ} (hk : 2 ≤ k)
    {a : Fin (k + 1) → ℤ} (ha₀ : a 0 = 0) (ha : StrictMono a) {t : ℕ} (ht : 0 < t) :
    ∑ j : {j : Fin k // j.1 + 1 < k},
        ((t : ℤ) * a ⟨j.1.1 + 2, Nat.succ_lt_succ j.2⟩ - 1) * (a (Fin.last k) - a j.1.succ) =
      ((Nat.zhouYangBound a t + 1 : ℕ) : ℤ) * a (Fin.last k) - Int.zhouYangPivot a t := by
  have hsum :
      ∑ j : {j : Fin k // j.1 + 1 < k},
          ((t : ℤ) * a ⟨j.1.1 + 2, Nat.succ_lt_succ j.2⟩ - 1) * (a (Fin.last k) - a j.1.succ) =
        (∑ j : {j : Fin k // j.1 + 1 < k},
            ((t : ℤ) * a ⟨j.1.1 + 2, Nat.succ_lt_succ j.2⟩ - 1)) * a (Fin.last k) -
          ∑ j : {j : Fin k // j.1 + 1 < k},
            a j.1.succ * ((t : ℤ) * a ⟨j.1.1 + 2, Nat.succ_lt_succ j.2⟩ - 1) := by
    have hmul (j : {j : Fin k // j.1 + 1 < k}) :
        ((t : ℤ) * a ⟨j.1.1 + 2, Nat.succ_lt_succ j.2⟩ - 1) * (a (Fin.last k) - a j.1.succ) =
          ((t : ℤ) * a ⟨j.1.1 + 2, Nat.succ_lt_succ j.2⟩ - 1) * a (Fin.last k) -
            a j.1.succ * ((t : ℤ) * a ⟨j.1.1 + 2, Nat.succ_lt_succ j.2⟩ - 1) := by
      ring
    rw [Finset.sum_congr rfl fun j _ ↦ hmul j, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [hsum, ← cast_zhouYangBound_add_one_eq_sum_subtype hk ha₀ ha ht,
    ← zhouYangPivot_eq_sum_subtype]

/-- Upper bound `∑ j with j.1 + 1 < k, x j * a j.succ ≤ Int.zhouYangPivot a t` when
`x j ≤ t * a_{j+2} - 1` for `j.1 + 1 < k`. -/
theorem sum_mul_succ_lt_le_zhouYangPivot {k : ℕ} {a : Fin (k + 1) → ℤ} (ha₀ : a 0 = 0)
    (ha : StrictMono a) {t : ℕ} {x : Fin k → ℤ}
    (hx : ∀ j : Fin k, ∀ hj : j.1 + 1 < k,
      x j ≤ (t : ℤ) * a ⟨j.1 + 2, Nat.succ_lt_succ hj⟩ - 1) :
    ∑ j : Fin k with j.1 + 1 < k, x j * a j.succ ≤ Int.zhouYangPivot a t := by
  rw [zhouYangPivot_eq_sum_subtype,
    ← Finset.sum_coe_sort (Finset.univ.filter fun j : Fin k ↦ j.1 + 1 < k),
    Fintype.sum_equiv (finFilterSuccLtEquivSubtype k)
      (fun j ↦ x j.1 * a j.1.succ) (fun j ↦ x j.1 * a j.1.succ) (fun _ ↦ rfl)]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have ha_nonneg : 0 ≤ a j.1.succ := by
    have h0 : a 0 < a j.1.succ := ha (Fin.succ_pos j.1)
    linarith
  rw [mul_comm (a j.1.succ)]
  exact mul_le_mul_of_nonneg_right (hx j.1 j.2) ha_nonneg

/-- Upper bound `∑ j with j.1 + 1 < k, x j ≤ Nat.zhouYangBound a t + 1` when
`x j ≤ t * a_{j+2} - 1` for `j.1 + 1 < k`. -/
theorem sum_lt_le_zhouYangBound_add_one {k : ℕ} (hk : 2 ≤ k) {a : Fin (k + 1) → ℤ}
    (ha₀ : a 0 = 0) (ha : StrictMono a) {t : ℕ} (ht : 0 < t) {x : Fin k → ℤ}
    (hx : ∀ j : Fin k, ∀ hj : j.1 + 1 < k,
      x j ≤ (t : ℤ) * a ⟨j.1 + 2, Nat.succ_lt_succ hj⟩ - 1) :
    ∑ j : Fin k with j.1 + 1 < k, x j ≤ ((Nat.zhouYangBound a t + 1 : ℕ) : ℤ) := by
  rw [cast_zhouYangBound_add_one_eq_sum_subtype hk ha₀ ha ht,
    ← Finset.sum_coe_sort (Finset.univ.filter fun j : Fin k ↦ j.1 + 1 < k),
    Fintype.sum_equiv (finFilterSuccLtEquivSubtype k)
      (fun j ↦ x j.1) (fun j ↦ x j.1) (fun _ ↦ rfl)]
  exact Finset.sum_le_sum fun j _ ↦ hx j.1 j.2

/-- Upper bound on the difference sum `∑ j with j.1 + 1 < k, x j * (a_k - a_{j+1})` used in the
lower-bound step for `(hA)^{(t)}`. -/
theorem sum_mul_sub_le_zhouYangBound_add_one_mul_sub_zhouYangPivot {k : ℕ} (hk : 2 ≤ k)
    {a : Fin (k + 1) → ℤ} (ha₀ : a 0 = 0) (ha : StrictMono a) {t : ℕ} (ht : 0 < t)
    {x : Fin k → ℤ}
    (hx : ∀ j : Fin k, ∀ hj : j.1 + 1 < k,
      x j ≤ (t : ℤ) * a ⟨j.1 + 2, Nat.succ_lt_succ hj⟩ - 1) :
    ∑ j : Fin k with j.1 + 1 < k, x j * (a (Fin.last k) - a j.succ) ≤
      ((Nat.zhouYangBound a t + 1 : ℕ) : ℤ) * a (Fin.last k) - Int.zhouYangPivot a t := by
  rw [← sum_subtype_sub_mul_eq_zhouYangBound_add_one_mul_sub_zhouYangPivot hk ha₀ ha ht,
    ← Finset.sum_coe_sort (Finset.univ.filter fun j : Fin k ↦ j.1 + 1 < k),
    Fintype.sum_equiv (finFilterSuccLtEquivSubtype k)
      (fun j ↦ x j.1 * (a (Fin.last k) - a j.1.succ))
      (fun j ↦ x j.1 * (a (Fin.last k) - a j.1.succ)) (fun _ ↦ rfl)]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hdiff : 0 ≤ a (Fin.last k) - a j.1.succ := by
    have hle : a j.1.succ ≤ a (Fin.last k) := ha.monotone (Fin.le_last _)
    omega
  exact mul_le_mul_of_nonneg_right (hx j.1 j.2) hdiff

end Int

end Papers.arxiv_2012_12017
