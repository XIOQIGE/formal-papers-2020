module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Nabawanda, F. Rakotondrajao, A. S.
   Bamunoba, "Run Distribution Over Flattened Partitions", arXiv:2007.03821 (v1),
   https://arxiv.org/abs/2007.03821v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_03821.Defs
public import PaperLib.Combinatorics.AlternatingPerm.Basic

import Mathlib.Tactic.Linarith

/-!
# Permutation Prefix-Run Splitting and Maximum Insertion Operations

Structural permutation bijections underlying the recurrence proofs in `arXiv:2007.03821v1`:

- `prefixCombine` and `secondRunStart`: combining a strictly increasing first-run prefix
  `insert 0 S` (`0 ∉ S`, `S.card = n - 1 - m`) with a standardized suffix permutation `τ` on
  `Fin m`, and recovering `(m, S, τ)` uniquely from any flattened partition with `≥ 2` runs.
- `insertMaxAt` and `eraseMax`: inserting and deleting the maximum value `Fin.last n` in
  `Equiv.Perm (Fin (n + 1))`, with clean evaluation and inversion laws.

## Main declarations

- `Papers.arxiv_2007_03821.initRunSubset`: the initial subset `{1, ..., r}` inside `Fin n`.
- `Papers.arxiv_2007_03821.prefixCombine`: constructs a permutation of `Fin n` with increasing
  prefix `{0} ∪ S` and standardized suffix `τ : Perm (Fin m)`.
- `Papers.arxiv_2007_03821.secondRunStart`: position of the second run start when
  `2 ≤ runCount σ`.
- `Papers.arxiv_2007_03821.insertMaxAt`, `Papers.arxiv_2007_03821.eraseMax`: insertion and
  deletion of the global maximum `Fin.last n`.

## Source correspondence

- `main.tex` (v1), Section 2.1:
  prefix-run constructions for Theorem , Corollary , Theorem
  , and maximum insertion/deletion for Theorem .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2007_03821

open Equiv (Perm)
open Finset

/-! ### 1. Prefix-run combination and second-run splitting -/

section PrefixRun

/-- The initial consecutive positive subset `{1, ..., r}` inside `Fin n`. -/
def initRunSubset (n r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ 0 < x.val ∧ x.val ≤ r

theorem initRunSubset_def (n r : ℕ) :
    initRunSubset n r = Finset.univ.filter fun x : Fin n ↦ 0 < x.val ∧ x.val ≤ r := by rfl

@[simp, grind =]
theorem mem_initRunSubset_iff {n r : ℕ} (x : Fin n) :
    x ∈ initRunSubset n r ↔ 0 < x.val ∧ x.val ≤ r := by
  simp [initRunSubset_def]

theorem card_initRunSubset {n r : ℕ} (hrn : r + 1 ≤ n) :
    (initRunSubset n r).card = r := by
  have heq : initRunSubset n r =
      Finset.univ.image (fun k : Fin r ↦ (⟨k.val + 1, by omega⟩ : Fin n)) := by
    ext x
    simp only [mem_initRunSubset_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx0, hxr⟩
      exact ⟨⟨x.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
    · rintro ⟨k, rfl⟩
      exact ⟨Nat.succ_pos k.val, by have := k.isLt; dsimp; omega⟩
  have hinj : Function.Injective (fun k : Fin r ↦ (⟨k.val + 1, by omega⟩ : Fin n)) :=
    fun a b h ↦ by
      have hv := congrArg Fin.val h
      dsimp at hv
      exact Fin.ext (by omega)
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- Cardinality of `insert 0 S` when `0 ∉ S` and `S.card = n - 1 - m`. -/
theorem card_insert_zero {n m : ℕ} (hmn : m < n) {S : Finset (Fin n)}
    (h0 : (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) ∉ S) (hS : S.card = n - 1 - m) :
    (insert (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) S).card = n - m := by
  rw [Finset.card_insert_of_notMem h0, hS]
  omega

/-- Cardinality of `(insert 0 S)ᶜ` when `0 ∉ S` and `S.card = n - 1 - m`. -/
theorem card_compl_insert_zero {n m : ℕ} (hmn : m < n) {S : Finset (Fin n)}
    (h0 : (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) ∉ S) (hS : S.card = n - 1 - m) :
    (insert (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) S)ᶜ.card = m := by
  have hc := Finset.card_compl (insert (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) S)
  rw [Fintype.card_fin, card_insert_zero hmn h0 hS] at hc
  omega

/-- Combine a strictly increasing prefix `insert 0 S` (`0 ∉ S`, `S.card = n - 1 - m`) with a
standardized suffix permutation `τ : Perm (Fin m)`. -/
noncomputable def prefixCombine {n m : ℕ} (hmn : m < n) (S : Finset (Fin n))
    (h0 : (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) ∉ S) (hS : S.card = n - 1 - m)
    (τ : Perm (Fin m)) : Perm (Fin n) :=
  let A := insert (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) S
  have hA : A.card = n - m := card_insert_zero hmn h0 hS
  have hAc : Aᶜ.card = m := card_compl_insert_zero hmn h0 hS
  let f : Fin n → Fin n := fun i ↦
    if hi : i.val < n - m then (A.orderIsoOfFin hA ⟨i.val, hi⟩ : Fin n)
    else (Aᶜ.orderIsoOfFin hAc (τ ⟨i.val - (n - m), by omega⟩) : Fin n)
  Equiv.ofBijective f <| by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun x y hxy ↦ ?_, rfl⟩
    dsimp only [f] at hxy
    by_cases hx : x.val < n - m <;> by_cases hy : y.val < n - m <;>
      simp only [hx, hy, ↓reduceDIte] at hxy
    · have h2 := congrArg Fin.val ((A.orderIsoOfFin hA).injective (Subtype.ext hxy))
      exact Fin.ext h2
    · exact absurd (hxy ▸ (A.orderIsoOfFin hA _).2)
        (Finset.mem_compl.mp (Aᶜ.orderIsoOfFin hAc _).2)
    · exact absurd (hxy.symm ▸ (A.orderIsoOfFin hA _).2)
        (Finset.mem_compl.mp (Aᶜ.orderIsoOfFin hAc _).2)
    · have h2 := congrArg Fin.val
        (τ.injective ((Aᶜ.orderIsoOfFin hAc).injective (Subtype.ext hxy)))
      dsimp only at h2
      exact Fin.ext (by omega)

theorem prefixCombine_apply_lt {n m : ℕ} (hmn : m < n) (S : Finset (Fin n))
    (h0 : (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) ∉ S) (hS : S.card = n - 1 - m)
    (τ : Perm (Fin m)) {i : Fin n} (hi : i.val < n - m) :
    prefixCombine hmn S h0 hS τ i =
      ((insert (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) S).orderIsoOfFin
        (card_insert_zero hmn h0 hS) ⟨i.val, hi⟩ : Fin n) := by
  change (if h : i.val < n - m then _ else _) = _
  simp only [hi, ↓reduceDIte]

theorem prefixCombine_apply_ge {n m : ℕ} (hmn : m < n) (S : Finset (Fin n))
    (h0 : (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) ∉ S) (hS : S.card = n - 1 - m)
    (τ : Perm (Fin m)) {i : Fin n} (hi : n - m ≤ i.val) :
    prefixCombine hmn S h0 hS τ i =
      ((insert (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) S)ᶜ.orderIsoOfFin
        (card_compl_insert_zero hmn h0 hS) (τ ⟨i.val - (n - m), by omega⟩) : Fin n) := by
  change (if h : i.val < n - m then _ else _) = _
  have hnot : ¬ i.val < n - m := by omega
  simp only [hnot, ↓reduceDIte]

@[simp]
theorem prefixCombine_zero {n m : ℕ} (hmn : m < n) (S : Finset (Fin n))
    (h0 : (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) ∉ S) (hS : S.card = n - 1 - m)
    (τ : Perm (Fin m)) :
    prefixCombine hmn S h0 hS τ ⟨0, Nat.zero_lt_of_lt hmn⟩ =
      ⟨0, Nat.zero_lt_of_lt hmn⟩ := by
  have hlt : (0 : ℕ) < n - m := by omega
  rw [prefixCombine_apply_lt hmn S h0 hS τ hlt]
  set A := insert (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) S
  have hA := card_insert_zero hmn h0 hS
  have h0A : (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) ∈ A := Finset.mem_insert_self _ _
  set idx := (A.orderIsoOfFin hA).symm ⟨⟨0, Nat.zero_lt_of_lt hmn⟩, h0A⟩
  have hle : (⟨0, hlt⟩ : Fin (n - m)) ≤ idx := Fin.le_def.mpr (Nat.zero_le _)
  have hval : (A.orderIsoOfFin hA ⟨0, hlt⟩ : Fin n) ≤ ⟨0, Nat.zero_lt_of_lt hmn⟩ := by
    have hmono := (A.orderIsoOfFin hA).monotone hle
    simpa [idx] using Subtype.coe_le_coe.mpr hmono
  exact le_antisymm hval (Fin.le_def.mpr (Nat.zero_le _))

theorem prefixCombine_lt_prefixCombine_of_lt {n m : ℕ} (hmn : m < n) (S : Finset (Fin n))
    (h0 : (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) ∉ S) (hS : S.card = n - 1 - m)
    (τ : Perm (Fin m)) {i j : Fin n} (hij : i < j) (hj : j.val < n - m) :
    prefixCombine hmn S h0 hS τ i < prefixCombine hmn S h0 hS τ j := by
  have hi : i.val < n - m := (Fin.lt_def.mp hij).trans hj
  rw [prefixCombine_apply_lt hmn S h0 hS τ hi, prefixCombine_apply_lt hmn S h0 hS τ hj]
  set A := insert (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) S
  exact Subtype.coe_lt_coe.mpr
    ((A.orderIsoOfFin (card_insert_zero hmn h0 hS)).lt_iff_lt.mpr (Fin.lt_def.mp hij))

theorem not_isRunStartAt_prefixCombine_of_lt {n m : ℕ} (hmn : m < n) (S : Finset (Fin n))
    (h0 : (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) ∉ S) (hS : S.card = n - 1 - m)
    (τ : Perm (Fin m)) {i : Fin n} (hi0 : 0 < i.val) (hi : i.val < n - m) :
    ¬ IsRunStartAt (prefixCombine hmn S h0 hS τ) i := by
  rw [isRunStartAt_iff]
  rintro (hz | ⟨_, hdec⟩)
  · omega
  · have hlt := prefixCombine_lt_prefixCombine_of_lt hmn S h0 hS τ
      (Fin.lt_def.mpr (by dsimp; omega) :
        (⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin n) < i) hi
    exact lt_asymm hlt hdec

theorem blockStandardize_prefixCombine {n m : ℕ} (hmn : m < n) (S : Finset (Fin n))
    (h0 : (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) ∉ S) (hS : S.card = n - 1 - m)
    (τ : Perm (Fin m)) :
    (prefixCombine hmn S h0 hS τ).blockStandardize (n - m) m (by omega) = τ := by
  symm
  refine Equiv.Perm.standardize_eq_of_isOrderIsomorphic _ fun i j ↦ ?_
  have hi : n - m ≤ n - m + i.val := by omega
  have hj : n - m ≤ n - m + j.val := by omega
  rw [prefixCombine_apply_ge hmn S h0 hS τ hi, prefixCombine_apply_ge hmn S h0 hS τ hj]
  have heqi : (⟨n - m + i.val - (n - m), by omega⟩ : Fin m) = i :=
    Fin.ext (Nat.add_sub_cancel_left _ _)
  have heqj : (⟨n - m + j.val - (n - m), by omega⟩ : Fin m) = j :=
    Fin.ext (Nat.add_sub_cancel_left _ _)
  rw [heqi, heqj, Subtype.coe_lt_coe]
  set Ac := (insert (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) S)ᶜ
  exact ((Ac.orderIsoOfFin (card_compl_insert_zero hmn h0 hS)).lt_iff_lt).symm

theorem prefixCombine_image_prefix {n m : ℕ} (hmn : m < n) (S : Finset (Fin n))
    (h0 : (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) ∉ S) (hS : S.card = n - 1 - m)
    (τ : Perm (Fin m)) :
    Finset.univ.image (fun j : Fin (n - 1 - m) ↦
        prefixCombine hmn S h0 hS τ ⟨j.val + 1, by omega⟩) = S := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  set A := insert (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) S
  have hA := card_insert_zero hmn h0 hS
  have h0_lt_nm : 0 < n - m := Nat.sub_pos_of_lt hmn
  have h0_eq : (A.orderIsoOfFin hA ⟨0, h0_lt_nm⟩ : Fin n) = ⟨0, Nat.zero_lt_of_lt hmn⟩ := by
    have h2 := prefixCombine_zero hmn S h0 hS τ
    rw [prefixCombine_apply_lt hmn S h0 hS τ (by dsimp; omega)] at h2
    exact h2
  constructor
  · rintro ⟨j, rfl⟩
    have hj_lt : (⟨j.val + 1, by omega⟩ : Fin n).val < n - m := by dsimp; omega
    rw [prefixCombine_apply_lt hmn S h0 hS τ hj_lt]
    have hmem : (A.orderIsoOfFin hA ⟨j.val + 1, hj_lt⟩ : Fin n) ∈ A :=
      (A.orderIsoOfFin hA _).2
    rcases Finset.mem_insert.mp hmem with hzero | hxS
    · have hinj := (A.orderIsoOfFin hA).injective (Subtype.ext (hzero.trans h0_eq.symm))
      have hv := congrArg Fin.val hinj
      dsimp at hv; omega
    · exact hxS
  · intro hxS
    have hxA : x ∈ A := Finset.mem_insert_of_mem hxS
    set idx := (A.orderIsoOfFin hA).symm ⟨x, hxA⟩
    have hidx0 : 0 < idx.val := by
      by_contra hle
      have h0eq : idx = ⟨0, h0_lt_nm⟩ := Fin.ext (by dsimp; omega)
      have hx_eq : x = ⟨0, Nat.zero_lt_of_lt hmn⟩ := by
        calc
          x = (A.orderIsoOfFin hA idx : Fin n) :=
              (congrArg Subtype.val ((A.orderIsoOfFin hA).apply_symm_apply ⟨x, hxA⟩)).symm
          _ = (A.orderIsoOfFin hA ⟨0, h0_lt_nm⟩ : Fin n) := by rw [h0eq]
          _ = ⟨0, Nat.zero_lt_of_lt hmn⟩ := h0_eq
      exact h0 (hx_eq ▸ hxS)
    have hj_lt_r : idx.val - 1 < n - 1 - m := by
      have := idx.isLt; omega
    refine ⟨⟨idx.val - 1, hj_lt_r⟩, ?_⟩
    have hlt_n : (⟨(idx.val - 1) + 1, by omega⟩ : Fin n).val < n - m := by
      dsimp; have := idx.isLt; omega
    rw [prefixCombine_apply_lt hmn S h0 hS τ hlt_n]
    have heq : (⟨idx.val - 1 + 1, hlt_n⟩ : Fin (n - m)) = idx :=
      Fin.ext (by dsimp; omega)
    rw [heq]
    exact congrArg Subtype.val ((A.orderIsoOfFin hA).apply_symm_apply ⟨x, hxA⟩)

theorem isRunStartAt_prefixCombine_ge_iff {n m : ℕ} (hmn : m < n) (S : Finset (Fin n))
    (h0 : (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) ∉ S) (hS : S.card = n - 1 - m)
    (τ : Perm (Fin m)) {i : Fin n} (hi : n - m < i.val) :
    IsRunStartAt (prefixCombine hmn S h0 hS τ) i ↔
      IsRunStartAt τ ⟨i.val - (n - m), by omega⟩ := by
  have hi_ge : n - m ≤ i.val := hi.le
  have hi_prev : n - m ≤ i.val - 1 := by omega
  have h1 : IsRunStartAt (prefixCombine hmn S h0 hS τ) i ↔
      prefixCombine hmn S h0 hS τ i <
        prefixCombine hmn S h0 hS τ ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by
    rw [isRunStartAt_iff]
    exact ⟨fun h ↦ h.elim (fun hz ↦ absurd hz (by omega)) And.right,
      fun hdec ↦ Or.inr ⟨by omega, hdec⟩⟩
  have h2 : IsRunStartAt τ ⟨i.val - (n - m), by omega⟩ ↔
      τ ⟨i.val - (n - m), by omega⟩ < τ ⟨i.val - 1 - (n - m), by omega⟩ := by
    rw [isRunStartAt_iff]
    refine ⟨?_, fun hdec ↦ Or.inr ⟨by dsimp; omega, ?_⟩⟩
    · rintro (hz | ⟨_, hdec⟩)
      · dsimp at hz; omega
      · exact (show (⟨(⟨i.val - (n - m), by omega⟩ : Fin m).val - 1,
            by omega⟩ : Fin m) = ⟨i.val - 1 - (n - m), by omega⟩ from
              Fin.ext (by dsimp; omega)) ▸ hdec
    · exact (show (⟨(⟨i.val - (n - m), by omega⟩ : Fin m).val - 1,
          by omega⟩ : Fin m) = ⟨i.val - 1 - (n - m), by omega⟩ from
            Fin.ext (by dsimp; omega)) ▸ hdec
  set Ac := (insert (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) S)ᶜ
  rw [h1, h2, prefixCombine_apply_ge hmn S h0 hS τ hi_ge,
    prefixCombine_apply_ge hmn S h0 hS τ hi_prev, Subtype.coe_lt_coe,
    (Ac.orderIsoOfFin (card_compl_insert_zero hmn h0 hS)).lt_iff_lt]

private lemma prefix_max_lt_compl_min_iff {n m : ℕ} (hmn : m < n) (hm : 1 ≤ m)
    (S : Finset (Fin n)) (h0 : (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) ∉ S)
    (hS : S.card = n - 1 - m) :
    ((insert (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) S).orderIsoOfFin
        (card_insert_zero hmn h0 hS) ⟨n - 1 - m, by omega⟩ : Fin n) <
      ((insert (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) S)ᶜ.orderIsoOfFin
        (card_compl_insert_zero hmn h0 hS) ⟨0, hm⟩ : Fin n) ↔
      S = initRunSubset n (n - 1 - m) := by
  set A := insert (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) S
  have hA := card_insert_zero hmn h0 hS
  have hAc := card_compl_insert_zero hmn h0 hS
  have hIio : (Finset.Iio (⟨n - m, by omega⟩ : Fin n)).card = n - m := by rw [Fin.card_Iio]
  constructor
  · intro hlt
    have hsub : A ⊆ Finset.Iio (⟨n - m, by omega⟩ : Fin n) := by
      intro x hxA
      rw [Finset.mem_Iio, Fin.lt_def]; dsimp only
      by_contra hge
      push Not at hge
      set b := (Aᶜ.orderIsoOfFin hAc ⟨0, hm⟩ : Fin n)
      have hb_min : ∀ y ∈ Aᶜ, b ≤ y := fun y hy ↦ by
        have hle := (Aᶜ.orderIsoOfFin hAc).monotone
          (Fin.le_def.mpr (Nat.zero_le _) : ⟨0, hm⟩ ≤ (Aᶜ.orderIsoOfFin hAc).symm ⟨y, hy⟩)
        simpa [b] using Subtype.coe_le_coe.mpr hle
      have hx_le_max : x ≤ (A.orderIsoOfFin hA ⟨n - 1 - m, by omega⟩ : Fin n) := by
        set idx := (A.orderIsoOfFin hA).symm ⟨x, hxA⟩
        have hle := (A.orderIsoOfFin hA).monotone
          (Fin.le_def.mpr (by have := idx.isLt; dsimp; omega) : idx ≤ ⟨n - 1 - m, by omega⟩)
        have hval := Subtype.coe_le_coe.mpr hle
        simp only [idx, OrderIso.apply_symm_apply] at hval
        exact hval
      have hcard_ge : (Finset.Ici (⟨n - m, by omega⟩ : Fin n)).card = m := by
        rw [Fin.card_Ici]; dsimp only; omega
      have hx_le_all : insert x Aᶜ ⊆ Finset.Ici (⟨n - m, by omega⟩ : Fin n) := by
        intro z hz
        rw [Finset.mem_Ici, Fin.le_def]; dsimp only
        rcases Finset.mem_insert.mp hz with rfl | hzAc
        · exact hge
        · exact le_trans hge (Fin.le_def.mp ((hx_le_max.trans_lt hlt).le.trans (hb_min z hzAc)))
      have hle_card := Finset.card_le_card hx_le_all
      rw [Finset.card_insert_of_notMem (Finset.notMem_compl.mpr hxA), hAc, hcard_ge] at hle_card
      omega
    have hA_eq : A = Finset.Iio (⟨n - m, by omega⟩ : Fin n) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hA, hIio])
    ext y
    have hyA : y ∈ S ↔ y ∈ A ∧ y ≠ ⟨0, Nat.zero_lt_of_lt hmn⟩ := by
      simp only [A, Finset.mem_insert]
      exact ⟨fun hy ↦ ⟨Or.inr hy, fun hye ↦ h0 (hye ▸ hy)⟩, fun ⟨h, hne⟩ ↦ h.resolve_left hne⟩
    rw [hyA, hA_eq, Finset.mem_Iio, Fin.lt_def, mem_initRunSubset_iff]; dsimp only
    constructor
    · rintro ⟨hy_lt, hy_ne⟩
      have hv : y.val ≠ 0 := fun hz ↦ hy_ne (Fin.ext hz)
      omega
    · rintro ⟨_, hyle⟩
      exact ⟨by omega, fun hy_eq ↦ by have hv := congrArg Fin.val hy_eq; dsimp at hv; omega⟩
  · intro hS_eq
    have hA_eq : A = Finset.Iio (⟨n - m, by omega⟩ : Fin n) := by
      ext y
      simp only [A, Finset.mem_insert, hS_eq, mem_initRunSubset_iff, Finset.mem_Iio, Fin.lt_def]
      constructor
      · rintro (rfl | ⟨_, hle⟩)
        · dsimp only; omega
        · omega
      · intro hlt
        by_cases hy0 : y.val = 0
        · exact Or.inl (Fin.ext hy0)
        · exact Or.inr ⟨Nat.pos_of_ne_zero hy0, by omega⟩
    have ha_lt : (A.orderIsoOfFin hA ⟨n - 1 - m, by omega⟩ : Fin n).val < n - m := by
      let xA : Fin n := (A.orderIsoOfFin hA ⟨n - 1 - m, by omega⟩ : Fin n)
      have hxA : xA ∈ A := (A.orderIsoOfFin hA _).2
      exact Fin.lt_def.mp <| Finset.mem_Iio.mp (hA_eq ▸ hxA)
    have hb_ge : n - m ≤ (Aᶜ.orderIsoOfFin hAc ⟨0, hm⟩ : Fin n).val := by
      let xAc : Fin n := (Aᶜ.orderIsoOfFin hAc ⟨0, hm⟩ : Fin n)
      have hxAc_not : xAc ∉ A := Finset.mem_compl.mp (Aᶜ.orderIsoOfFin hAc _).2
      have hxAc_notIio : xAc ∉ Finset.Iio (⟨n - m, by omega⟩ : Fin n) := hA_eq ▸ hxAc_not
      rw [Finset.mem_Iio, Fin.lt_def] at hxAc_notIio
      exact not_lt.mp hxAc_notIio
    rw [Fin.lt_def]
    exact ha_lt.trans_le hb_ge

theorem isRunStartAt_boundary_prefixCombine_iff {n m : ℕ} (hmn : m < n) (hm : 1 ≤ m)
    (S : Finset (Fin n)) (h0 : (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) ∉ S)
    (hS : S.card = n - 1 - m) {τ : Perm (Fin m)} (hτ : IsFlattened τ) :
    IsRunStartAt (prefixCombine hmn S h0 hS τ) ⟨n - m, by omega⟩ ↔
      S ≠ initRunSubset n (n - 1 - m) := by
  have hτ0 : τ ⟨0, hm⟩ = ⟨0, hm⟩ := by
    rcases m with _ | m'
    · omega
    · exact apply_zero_of_isFlattened hτ
  let xA : Fin n := ((insert (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) S).orderIsoOfFin
    (card_insert_zero hmn h0 hS) ⟨n - 1 - m, by omega⟩ : Fin n)
  let xAc : Fin n := ((insert (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) S)ᶜ.orderIsoOfFin
    (card_compl_insert_zero hmn h0 hS) ⟨0, hm⟩ : Fin n)
  have hσ_r : prefixCombine hmn S h0 hS τ ⟨n - m, by omega⟩ = xAc := by
    rw [prefixCombine_apply_ge hmn S h0 hS τ (by dsimp; omega)]
    rw [show (⟨n - m - (n - m), by omega⟩ : Fin m) = ⟨0, hm⟩ from Fin.ext (Nat.sub_self _), hτ0]
  have hσ_l : prefixCombine hmn S h0 hS τ ⟨n - 1 - m, by omega⟩ = xA :=
    prefixCombine_apply_lt hmn S h0 hS τ (by dsimp; omega)
  have hrun_iff : IsRunStartAt (prefixCombine hmn S h0 hS τ) ⟨n - m, by omega⟩ ↔
      prefixCombine hmn S h0 hS τ ⟨n - m, by omega⟩ <
        prefixCombine hmn S h0 hS τ ⟨n - 1 - m, by omega⟩ := by
    rw [isRunStartAt_iff]
    refine ⟨fun h ↦ ?_, fun hdec ↦ Or.inr ⟨by dsimp; omega, ?_⟩⟩
    · rcases h with hz | ⟨_, hdec⟩
      · dsimp at hz; omega
      · exact (show (⟨n - m - 1, by omega⟩ : Fin n) = ⟨n - 1 - m, by omega⟩ from
          Fin.ext (by dsimp; omega)) ▸ hdec
    · exact (show (⟨n - m - 1, by omega⟩ : Fin n) = ⟨n - 1 - m, by omega⟩ from
        Fin.ext (by dsimp; omega)) ▸ hdec
  rw [hrun_iff, hσ_r, hσ_l]
  have hxAc_mem : xAc ∉ insert (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) S :=
    Finset.mem_compl.mp ((insert (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) S)ᶜ.orderIsoOfFin
      (card_compl_insert_zero hmn h0 hS) ⟨0, hm⟩).2
  have hxA_mem : xA ∈ insert (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) S :=
    ((insert (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) S).orderIsoOfFin
      (card_insert_zero hmn h0 hS) ⟨n - 1 - m, by omega⟩).2
  have hiff := prefix_max_lt_compl_min_iff hmn hm S h0 hS
  change xA < xAc ↔ S = initRunSubset n (n - 1 - m) at hiff
  rw [ne_eq, ← hiff]
  exact ⟨fun hlt ↦ not_lt_of_gt hlt, fun hnot ↦
    lt_of_le_of_ne (not_lt.mp hnot) fun heq ↦ hxAc_mem (heq ▸ hxA_mem)⟩

theorem isFlattened_prefixCombine {n m : ℕ} (hmn : m < n)
    (S : Finset (Fin n)) (h0 : (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) ∉ S)
    (hS : S.card = n - 1 - m) {τ : Perm (Fin m)} (hτ : IsFlattened τ) :
    IsFlattened (prefixCombine hmn S h0 hS τ) := by
  set σ := prefixCombine hmn S h0 hS τ
  rw [isFlattened_iff]
  intro i j hij hi hj
  by_cases hi0 : i.val = 0
  · have hi_eq : i = ⟨0, Nat.zero_lt_of_lt hmn⟩ := Fin.ext hi0
    rw [hi_eq, prefixCombine_zero]
    refine lt_of_le_of_ne (Fin.le_def.mpr (Nat.zero_le _)) fun h0j ↦ ?_
    have hj_eq := σ.injective ((prefixCombine_zero hmn S h0 hS τ).trans h0j)
    exact hij.ne (hi_eq.trans hj_eq)
  · have hi_ge : n - m ≤ i.val := by
      by_contra hlt
      exact not_isRunStartAt_prefixCombine_of_lt hmn S h0 hS τ
        (Nat.pos_of_ne_zero hi0) (not_le.mp hlt) hi
    have hj_gt : n - m < j.val := by
      have := Fin.lt_def.mp hij
      omega
    have hi' : IsRunStartAt τ ⟨i.val - (n - m), by omega⟩ := by
      rcases eq_or_lt_of_le hi_ge with heq | hgt
      · exact (isRunStartAt_iff τ _).mpr (Or.inl (by dsimp; omega))
      · exact (isRunStartAt_prefixCombine_ge_iff hmn S h0 hS τ hgt).mp hi
    have hj' : IsRunStartAt τ ⟨j.val - (n - m), by omega⟩ :=
      (isRunStartAt_prefixCombine_ge_iff hmn S h0 hS τ hj_gt).mp hj
    rw [prefixCombine_apply_ge hmn S h0 hS τ hi_ge,
      prefixCombine_apply_ge hmn S h0 hS τ hj_gt.le, Subtype.coe_lt_coe]
    set Ac := (insert (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) S)ᶜ
    rw [(Ac.orderIsoOfFin (card_compl_insert_zero hmn h0 hS)).lt_iff_lt]
    exact (isFlattened_iff τ).mp hτ _ _
      (Fin.lt_def.mpr (by dsimp; have := Fin.lt_def.mp hij; omega)) hi' hj'

theorem runCount_prefixCombine_of_ne {n m : ℕ} (hmn : m < n) (hm : 1 ≤ m)
    (S : Finset (Fin n)) (h0 : (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) ∉ S)
    (hS : S.card = n - 1 - m) {τ : Perm (Fin m)} (hτ : IsFlattened τ)
    (hne : S ≠ initRunSubset n (n - 1 - m)) :
    runCount (prefixCombine hmn S h0 hS τ) = runCount τ + 1 := by
  set σ := prefixCombine hmn S h0 hS τ
  let f : Fin m → Fin n := fun i ↦ ⟨n - m + i.val, by omega⟩
  have hf_inj : Function.Injective f := fun a b h ↦ by
    have hv := congrArg Fin.val h; dsimp [f] at hv; exact Fin.ext (by omega)
  have hset : runStartSet σ =
      insert ⟨0, Nat.zero_lt_of_lt hmn⟩ ((runStartSet τ).map ⟨f, hf_inj⟩) := by
    ext j
    simp only [mem_runStartSet_iff, Finset.mem_insert, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hj
      by_cases hj0 : j.val = 0
      · exact Or.inl (Fin.ext hj0)
      · have hj_ge : n - m ≤ j.val := by
          by_contra hlt
          exact not_isRunStartAt_prefixCombine_of_lt hmn S h0 hS τ
            (Nat.pos_of_ne_zero hj0) (not_le.mp hlt) hj
        refine Or.inr ⟨⟨j.val - (n - m), by omega⟩, ?_, Fin.ext (by dsimp [f]; omega)⟩
        rcases eq_or_lt_of_le hj_ge with heq | hgt
        · exact (isRunStartAt_iff τ _).mpr (Or.inl (by dsimp; omega))
        · exact (isRunStartAt_prefixCombine_ge_iff hmn S h0 hS τ hgt).mp hj
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact (isRunStartAt_iff σ _).mpr (Or.inl rfl)
      · rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
        · have hieq : f i = ⟨n - m, by omega⟩ := Fin.ext (by dsimp [f]; omega)
          rw [hieq]
          exact (isRunStartAt_boundary_prefixCombine_iff hmn hm S h0 hS hτ).mpr hne
        · exact (isRunStartAt_prefixCombine_ge_iff hmn S h0 hS τ (by dsimp [f]; omega)).mpr <| by
            simpa [f, Nat.add_sub_cancel_left] using hi
  have hnot : (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) ∉ (runStartSet τ).map ⟨f, hf_inj⟩ := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro i _ heq
    have hv := congrArg Fin.val heq
    dsimp [f] at hv; omega
  rw [runCount_def, hset, Finset.card_insert_of_notMem hnot, Finset.card_map, ← runCount_def]

theorem runCount_prefixCombine_of_eq {n m : ℕ} (hmn : m < n) (hm : 1 ≤ m)
    (S : Finset (Fin n)) (h0 : (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) ∉ S)
    (hS : S.card = n - 1 - m) {τ : Perm (Fin m)} (hτ : IsFlattened τ)
    (heq : S = initRunSubset n (n - 1 - m)) :
    runCount (prefixCombine hmn S h0 hS τ) = runCount τ := by
  set σ := prefixCombine hmn S h0 hS τ
  have hnot_bnd : ¬ IsRunStartAt σ ⟨n - m, by omega⟩ := by
    rw [isRunStartAt_boundary_prefixCombine_iff hmn hm S h0 hS hτ]
    exact not_not.mpr heq
  let f : Fin m → Fin n :=
    fun i ↦ if i.val = 0 then ⟨0, Nat.zero_lt_of_lt hmn⟩ else ⟨n - m + i.val, by omega⟩
  have hf_inj : Function.Injective f := fun a b h ↦ by
    dsimp only [f] at h
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;> simp only [ha, hb, ↓reduceIte] at h
    · exact Fin.ext (by omega)
    · have hv := congrArg Fin.val h; dsimp at hv; omega
    · have hv := congrArg Fin.val h; dsimp at hv; omega
    · have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
  have hset : runStartSet σ = (runStartSet τ).map ⟨f, hf_inj⟩ := by
    ext j
    simp only [mem_runStartSet_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hj
      by_cases hj0 : j.val = 0
      · refine ⟨⟨0, hm⟩, (isRunStartAt_iff τ _).mpr (Or.inl rfl), ?_⟩
        dsimp only [f]
        exact Fin.ext (by simp [hj0])
      · have hj_ge : n - m ≤ j.val := by
          by_contra hlt
          exact not_isRunStartAt_prefixCombine_of_lt hmn S h0 hS τ
            (Nat.pos_of_ne_zero hj0) (not_le.mp hlt) hj
        have hj_gt : n - m < j.val := by
          refine lt_of_le_of_ne hj_ge fun heq_nm ↦ hnot_bnd ?_
          have : j = ⟨n - m, by omega⟩ := Fin.ext heq_nm.symm
          exact this ▸ hj
        refine ⟨⟨j.val - (n - m), by omega⟩,
          (isRunStartAt_prefixCombine_ge_iff hmn S h0 hS τ hj_gt).mp hj, ?_⟩
        dsimp only [f]
        have hnz : j.val - (n - m) ≠ 0 := by omega
        simp [hnz, Fin.ext_iff]; omega
    · rintro ⟨i, hi, rfl⟩
      dsimp only [f]
      split_ifs with hi0
      · exact (isRunStartAt_iff σ _).mpr (Or.inl rfl)
      · exact (isRunStartAt_prefixCombine_ge_iff hmn S h0 hS τ (by dsimp; omega)).mpr <| by
          simpa [Nat.add_sub_cancel_left] using hi
  rw [runCount_def, hset, Finset.card_map, ← runCount_def]

private lemma nonempty_runStartSet_pos {n : ℕ} (σ : Perm (Fin n)) (h2 : 2 ≤ runCount σ) :
    ((runStartSet σ).filter (fun i : Fin n ↦ 0 < i.val)).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
  have hsub : runStartSet σ ⊆ {⟨0, Nat.lt_of_lt_of_le (by omega) (runCount_le σ)⟩} := by
    intro i hi
    rw [Finset.mem_singleton]
    have hnot : ¬ 0 < i.val := hempty hi
    exact Fin.ext (by dsimp; omega)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_singleton, ← runCount_def] at hle
  omega

/-- Position of the second run start of `σ : Perm (Fin n)`, defined when `2 ≤ runCount σ`. -/
def secondRunStart {n : ℕ} (σ : Perm (Fin n)) (h2 : 2 ≤ runCount σ) : Fin n :=
  ((runStartSet σ).filter (fun i : Fin n ↦ 0 < i.val)).min' (nonempty_runStartSet_pos σ h2)

theorem secondRunStart_isRunStartAt {n : ℕ} (σ : Perm (Fin n)) (h2 : 2 ≤ runCount σ) :
    IsRunStartAt σ (secondRunStart σ h2) := by
  have hmem := Finset.min'_mem ((runStartSet σ).filter (fun i : Fin n ↦ 0 < i.val))
    (nonempty_runStartSet_pos σ h2)
  exact (mem_runStartSet_iff σ _).mp (Finset.mem_filter.mp hmem).1

theorem zero_lt_secondRunStart {n : ℕ} (σ : Perm (Fin n)) (h2 : 2 ≤ runCount σ) :
    0 < (secondRunStart σ h2).val := by
  have hmem := Finset.min'_mem ((runStartSet σ).filter (fun i : Fin n ↦ 0 < i.val))
    (nonempty_runStartSet_pos σ h2)
  exact (Finset.mem_filter.mp hmem).2

theorem secondRunStart_le {n : ℕ} (σ : Perm (Fin n)) (h2 : 2 ≤ runCount σ) {r : Fin n}
    (hr0 : 0 < r.val) (hr : IsRunStartAt σ r) : secondRunStart σ h2 ≤ r :=
  Finset.min'_le _ r (Finset.mem_filter.mpr ⟨(mem_runStartSet_iff σ r).mpr hr, hr0⟩)

theorem secondRunStart_prefixCombine {n m : ℕ} (hmn : m < n) (hm : 1 ≤ m)
    (S : Finset (Fin n)) (h0 : (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) ∉ S)
    (hS : S.card = n - 1 - m) {τ : Perm (Fin m)} (hτ : IsFlattened τ)
    (hne : S ≠ initRunSubset n (n - 1 - m)) (h2 : 2 ≤ runCount (prefixCombine hmn S h0 hS τ)) :
    secondRunStart (prefixCombine hmn S h0 hS τ) h2 = ⟨n - m, by omega⟩ := by
  set σ := prefixCombine hmn S h0 hS τ
  have hle := secondRunStart_le σ h2 (by dsimp; omega)
    ((isRunStartAt_boundary_prefixCombine_iff hmn hm S h0 hS hτ).mpr hne)
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  exact not_isRunStartAt_prefixCombine_of_lt hmn S h0 hS τ (zero_lt_secondRunStart σ h2)
    (Fin.lt_def.mp hlt) (secondRunStart_isRunStartAt σ h2)

theorem two_le_secondRunStart {n : ℕ} {σ : Perm (Fin n)} (hσ : IsFlattened σ)
    (h2 : 2 ≤ runCount σ) : 2 ≤ (secondRunStart σ h2).val := by
  have hpos := zero_lt_secondRunStart σ h2
  have hn : 0 < n := Nat.lt_of_lt_of_le hpos (secondRunStart σ h2).isLt.le
  have hnot1 : ¬ IsRunStartAt σ ⟨1, by have := (secondRunStart σ h2).isLt; omega⟩ := by
    by_contra hrun1
    exact not_isRunStartAt_succ_of_isRunStartAt hσ ((isRunStartAt_iff σ ⟨0, hn⟩).mpr (Or.inl rfl))
      (by have := (secondRunStart σ h2).isLt; dsimp; omega) hrun1
  by_contra hlt2
  exact hnot1 ((Fin.ext (by dsimp; omega) :
    secondRunStart σ h2 = ⟨1, by have := (secondRunStart σ h2).isLt; omega⟩) ▸
      secondRunStart_isRunStartAt σ h2)

theorem prefixCombine_secondRunStart_recover {n : ℕ} {σ : Perm (Fin n)} (hσ : IsFlattened σ)
    (h2 : 2 ≤ runCount σ) :
    let r := secondRunStart σ h2
    let m := n - r.val
    let S := Finset.univ.image (fun j : Fin (n - 1 - m) ↦ σ ⟨j.val + 1, by omega⟩)
    have hm_lt : m < n := Nat.sub_lt (Nat.lt_of_lt_of_le (zero_lt_secondRunStart σ h2) r.isLt.le)
      (zero_lt_secondRunStart σ h2)
    have h0_not : (⟨0, Nat.zero_lt_of_lt hm_lt⟩ : Fin n) ∉ S := by
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
      rintro ⟨j, hj⟩
      have h0_eq : σ ⟨0, Nat.zero_lt_of_lt hm_lt⟩ = ⟨0, Nat.zero_lt_of_lt hm_lt⟩ := by
        rcases n with _ | n'
        · omega
        · exact apply_zero_of_isFlattened hσ
      have hinj := congrArg Fin.val (σ.injective (hj.trans h0_eq.symm))
      dsimp at hinj; omega
    have hS_card : S.card = n - 1 - m := by
      rw [Finset.card_image_of_injective _ fun a b h ↦ by
        have hv := congrArg Fin.val (σ.injective h); dsimp at hv; exact Fin.ext (by omega),
        Finset.card_fin]
    prefixCombine hm_lt S h0_not hS_card (σ.blockStandardize (n - m) m (by omega)) = σ := by
  intro r m S hm_lt h0_not hS_card
  set A := insert (⟨0, Nat.zero_lt_of_lt hm_lt⟩ : Fin n) S
  have hA := card_insert_zero hm_lt h0_not hS_card
  have hAc := card_compl_insert_zero hm_lt h0_not hS_card
  have h0_eq : σ ⟨0, Nat.zero_lt_of_lt hm_lt⟩ = ⟨0, Nat.zero_lt_of_lt hm_lt⟩ := by
    rcases n with _ | n'
    · omega
    · exact apply_zero_of_isFlattened hσ
  have hno_run : ∀ i : Fin n, 0 < i.val → i.val < n - m → ¬ IsRunStartAt σ i := fun i hi0 him hrun ↦
    absurd (Fin.le_def.mp (secondRunStart_le σ h2 hi0 hrun))
      (by dsimp only [m, r] at him; omega)
  have hprefix_mono : ∀ i j : Fin (n - m), i < j →
      σ ⟨i.val, by omega⟩ < σ ⟨j.val, by omega⟩ := fun i j hij ↦
    apply_lt_of_forall_not_isRunStartAt σ (Fin.lt_def.mpr hij) fun k hki hkj hrun ↦
      hno_run k (by have := Fin.lt_def.mp hki; dsimp at this; omega)
        (by have := Fin.le_def.mp hkj; dsimp at this; have := j.isLt; omega) hrun
  have hA_img : Finset.univ.image (fun i : Fin (n - m) ↦ σ ⟨i.val, by omega⟩) = A := by
    ext x
    simp only [A, S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
      · exact Or.inl ((congrArg σ (Fin.ext hi0)).trans h0_eq)
      · refine Or.inr ⟨⟨i.val - 1, by have := i.isLt; omega⟩, ?_⟩
        exact congrArg σ (Fin.ext (by dsimp; omega))
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨⟨0, by omega⟩, h0_eq⟩
      · exact ⟨⟨j.val + 1, by omega⟩, rfl⟩
  have hAc_img : Finset.univ.image (fun j : Fin m ↦ σ ⟨n - m + j.val, by omega⟩) = Aᶜ := by
    ext x
    simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, ← hA_img]
    constructor
    · rintro ⟨j, hj⟩ ⟨i, hi⟩
      have hv := congrArg Fin.val (σ.injective (hi.trans hj.symm))
      dsimp at hv; have := i.isLt; omega
    · intro hnot
      have hge : n - m ≤ (σ.symm x).val := by
        by_contra hlt; push Not at hlt
        exact hnot ⟨⟨(σ.symm x).val, hlt⟩, σ.apply_symm_apply x⟩
      refine ⟨⟨(σ.symm x).val - (n - m), by have := (σ.symm x).isLt; omega⟩, ?_⟩
      rw [show (⟨n - m + ((σ.symm x).val - (n - m)), by have := (σ.symm x).isLt; omega⟩ : Fin n) =
          σ.symm x from Fin.ext (by dsimp; omega), σ.apply_symm_apply]
  ext x
  by_cases hx : x.val < n - m
  · rw [prefixCombine_apply_lt hm_lt S h0_not hS_card _ hx]
    let f : Fin (n - m) → Fin n := fun i ↦ σ ⟨i.val, by omega⟩
    have hf_inj : Function.Injective f := fun _ _ h ↦ by
      have hv := congrArg Fin.val (σ.injective h); dsimp at hv; exact Fin.ext hv
    have hf_iso : Equiv.Perm.standardize f hf_inj = 1 := by
      symm
      refine Equiv.Perm.standardize_eq_of_isOrderIsomorphic hf_inj fun a b ↦ ?_
      simp only [Equiv.Perm.coe_one, id_eq]
      exact ⟨fun hab ↦ hprefix_mono a b hab, fun hlt ↦ by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hba
        · exact lt_irrefl _ hlt
        · exact lt_asymm hlt (hprefix_mono b a hba)⟩
    have horder : ∀ (k : Fin (n - m)),
        (A.orderIsoOfFin hA k : Fin n) = f k := fun k ↦ by
      let g : Perm (Fin (n - m)) :=
        Equiv.ofBijective (fun j ↦ (A.orderIsoOfFin hA).symm
          ⟨f j, hA_img ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩) <| by
          rw [Nat.bijective_iff_injective_and_card]
          exact ⟨fun _ _ h ↦ hf_inj (congrArg Subtype.val ((A.orderIsoOfFin hA).symm.injective h)),
            rfl⟩
      have hg : g = Equiv.Perm.standardize f hf_inj :=
        Equiv.Perm.standardize_eq_of_isOrderIsomorphic hf_inj fun _ _ ↦
          (A.orderIsoOfFin hA).symm.lt_iff_lt
      have hk1 := congrArg (fun p : Perm (Fin (n - m)) ↦ p k) (hg.trans hf_iso)
      have hk2 : g k = (A.orderIsoOfFin hA).symm ⟨f k, _⟩ := rfl
      rw [hk2, Equiv.Perm.coe_one, id_eq] at hk1
      have hk3 := congrArg (fun y ↦ (A.orderIsoOfFin hA y : Fin n)) hk1
      simpa using hk3.symm
    exact congrArg Fin.val (horder ⟨x.val, hx⟩)
  · have hx_ge : n - m ≤ x.val := not_lt.mp hx
    rw [prefixCombine_apply_ge hm_lt S h0_not hS_card _ hx_ge]
    let f : Fin m → Fin n := fun j ↦ σ ⟨n - m + j.val, by omega⟩
    have hf_inj : Function.Injective f := fun _ _ h ↦ by
      have hv := congrArg Fin.val (σ.injective h); dsimp at hv; exact Fin.ext (by omega)
    let g : Perm (Fin m) :=
      Equiv.ofBijective (fun j ↦ (Aᶜ.orderIsoOfFin hAc).symm
        ⟨f j, hAc_img ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩) <| by
        rw [Nat.bijective_iff_injective_and_card]
        exact ⟨fun _ _ h ↦ hf_inj (congrArg Subtype.val ((Aᶜ.orderIsoOfFin hAc).symm.injective h)),
          rfl⟩
    have hg : g = σ.blockStandardize (n - m) m (by omega) :=
      Equiv.Perm.standardize_eq_of_isOrderIsomorphic hf_inj fun _ _ ↦
        (Aᶜ.orderIsoOfFin hAc).symm.lt_iff_lt
    have hk := congrArg (fun y ↦ (Aᶜ.orderIsoOfFin hAc y : Fin n))
      (congrArg (fun p : Perm (Fin m) ↦ p ⟨x.val - (n - m), by omega⟩) hg.symm)
    have hfk : (Aᶜ.orderIsoOfFin hAc (g ⟨x.val - (n - m), by omega⟩) : Fin n) =
        f ⟨x.val - (n - m), by omega⟩ :=
      congrArg Subtype.val ((Aᶜ.orderIsoOfFin hAc).apply_symm_apply _)
    rw [hfk] at hk
    exact congrArg Fin.val (hk.trans (congrArg σ (Fin.ext (by dsimp; omega))))

end PrefixRun

/-! ### 2. Maximum insertion and deletion -/

section MaxOps

private def insertMaxFun {n : ℕ} (j : Fin (n + 1)) (π : Perm (Fin n)) :
    Fin (n + 1) → Fin (n + 1) :=
  j.insertNth (α := fun _ ↦ Fin (n + 1)) (Fin.last n) (fun i ↦ (π i).castSucc)

/-- Insert `Fin.last n` at position `j : Fin (n + 1)` into `π : Perm (Fin n)`, preserving the
relative order of all other positions and values. -/
noncomputable def insertMaxAt {n : ℕ} (j : Fin (n + 1)) (π : Perm (Fin n)) : Perm (Fin (n + 1)) :=
  Equiv.ofBijective (insertMaxFun j π) <| by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun x y hxy ↦ ?_, rfl⟩
    dsimp only [insertMaxFun] at hxy
    induction x using j.succAboveCases with
    | x =>
      induction y using j.succAboveCases with
      | x => rfl
      | p y' =>
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hxy
        have := (π y').isLt
        have hv := congrArg Fin.val hxy
        simp at hv; omega
    | p x' =>
      induction y using j.succAboveCases with
      | x =>
        simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] at hxy
        have := (π x').isLt
        have hv := congrArg Fin.val hxy
        simp at hv; omega
      | p y' =>
        simp only [Fin.insertNth_apply_succAbove] at hxy
        rw [π.injective (Fin.castSucc_inj.mp hxy)]

@[simp]
theorem insertMaxAt_apply_self {n : ℕ} (j : Fin (n + 1)) (π : Perm (Fin n)) :
    insertMaxAt j π j = Fin.last n :=
  Fin.insertNth_apply_same (α := fun _ ↦ Fin (n + 1)) j (Fin.last n) (fun i ↦ (π i).castSucc)

@[simp]
theorem insertMaxAt_apply_succAbove {n : ℕ} (j : Fin (n + 1)) (π : Perm (Fin n)) (i : Fin n) :
    insertMaxAt j π (j.succAbove i) = (π i).castSucc :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin (n + 1)) j (Fin.last n)
    (fun i ↦ (π i).castSucc) i

@[simp]
theorem symm_last_insertMaxAt {n : ℕ} (j : Fin (n + 1)) (π : Perm (Fin n)) :
    (insertMaxAt j π).symm (Fin.last n) = j :=
  (insertMaxAt j π).injective (by simp)

/-- Delete `Fin.last n` from `σ : Perm (Fin (n + 1))` and return the permutation of `Fin n`
induced on the remaining elements. -/
noncomputable def eraseMax {n : ℕ} (σ : Perm (Fin (n + 1))) : Perm (Fin n) :=
  let j := σ.symm (Fin.last n)
  Equiv.ofBijective (fun i : Fin n ↦ ⟨(σ (j.succAbove i)).val, by
    have hne : σ (j.succAbove i) ≠ Fin.last n := fun heq ↦
      Fin.succAbove_ne j i (σ.injective (heq.trans (σ.apply_symm_apply _).symm))
    have hlt := (σ (j.succAbove i)).isLt
    exact lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) fun hv ↦ hne (Fin.ext hv)⟩) <| by
    rw [Nat.bijective_iff_injective_and_card]
    exact ⟨fun a b hab ↦ j.succAbove_right_injective
      (σ.injective (Fin.ext (congrArg (Fin.val : Fin n → ℕ) hab))), rfl⟩

@[simp]
theorem castSucc_eraseMax_apply {n : ℕ} (σ : Perm (Fin (n + 1))) (i : Fin n) :
    (eraseMax σ i).castSucc = σ ((σ.symm (Fin.last n)).succAbove i) :=
  Fin.ext rfl

@[simp]
theorem eraseMax_insertMaxAt {n : ℕ} (j : Fin (n + 1)) (π : Perm (Fin n)) :
    eraseMax (insertMaxAt j π) = π := by
  ext i
  have h := castSucc_eraseMax_apply (insertMaxAt j π) i
  rw [symm_last_insertMaxAt, insertMaxAt_apply_succAbove] at h
  exact congrArg Fin.val (Fin.castSucc_inj.mp h)

@[simp]
theorem insertMaxAt_eraseMax {n : ℕ} (σ : Perm (Fin (n + 1))) :
    insertMaxAt (σ.symm (Fin.last n)) (eraseMax σ) = σ := by
  ext x
  induction x using (σ.symm (Fin.last n)).succAboveCases with
  | x => rw [insertMaxAt_apply_self, σ.apply_symm_apply]
  | p i => rw [insertMaxAt_apply_succAbove, castSucc_eraseMax_apply]

end MaxOps

end Papers.arxiv_2007_03821
