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

public import Papers.arxiv_2007_03821.PermOps

import Mathlib.Tactic.Linarith

/-!
# Cardinality of `C_{n,k}` and the Beyene–Mantaci Bijection `C_{n,k} ≃ L_{n,k}`

Formalization of Corollary , Proposition , and the accompanying
`n = 5, k = 2` examples from Section 2.1 of `main.tex`
(`arXiv:2007.03821v1`), under standard Lean axioms:

- `isFlattened_blockStandardize_of_isRunStartAt`: standardization of a run-aligned suffix block of
  a flattened partition remains flattened.
- `cSetEquiv`, `card_cSet_eq` (Corollary ): `|C_{n, k}| = (n - 2) * f_{n - 2, k - 1}`
  for all `1 ≤ k < n`.
- `insertAtVal`, `eraseAtPos`: inserting/deleting an arbitrary interior value-position pair inside
  a permutation while preserving relative order.
- `beyeneMantaciMap`, `beyeneMantaciInv`, `beyeneMantaciEquiv` (Proposition ):
  explicit bijection between `\mathcal{C}_{n, k}` (`1 X 2 ...`) and `\mathcal{L}_{n, k}`
  (`... a n b ...` with `a < b`), yielding `card_lSet_eq_card_cSet` and `card_lSet_eq`.
- Explicit checks for the six examples in Section 2.1 at `n = 5, k = 2`.

## Main declarations

- `Papers.arxiv_2007_03821.isFlattened_blockStandardize_of_isRunStartAt`
- `Papers.arxiv_2007_03821.cSetEquiv`
- `Papers.arxiv_2007_03821.card_cSet_eq`
- `Papers.arxiv_2007_03821.beyeneMantaciMap`
- `Papers.arxiv_2007_03821.beyeneMantaciInv`
- `Papers.arxiv_2007_03821.beyeneMantaciEquiv`
- `Papers.arxiv_2007_03821.card_lSet_eq_card_cSet`
- `Papers.arxiv_2007_03821.card_lSet_eq`

## Source correspondence

- `main.tex` (v1), Section 2.1:
  Corollary , Proposition , and Examples (`main.tex` lines 242–258).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2007_03821

open Equiv (Perm)
open Finset

/-! ### 1. Suffix standardization and Corollary `sss` -/

section CorollarySss

/-- A contiguous block starting at a run start of a flattened partition standardizes to a
flattened partition. -/
theorem isFlattened_blockStandardize_of_isRunStartAt {n p m : ℕ} (hp : p + m ≤ n)
    {σ : Perm (Fin n)} (hσ : IsFlattened σ)
    (hr : ∀ hm : 0 < m, IsRunStartAt σ ⟨p, by omega⟩) :
    IsFlattened (σ.blockStandardize p m hp) := by
  set τ := σ.blockStandardize p m hp
  rw [isFlattened_iff]
  intro i j hij hi hj
  have h0m : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hlift : ∀ x : Fin m, IsRunStartAt τ x → IsRunStartAt σ ⟨p + x.val, by omega⟩ := by
    intro x hx
    rcases Nat.eq_zero_or_pos x.val with hx0 | hxpos
    · exact (show (⟨p + x.val, by omega⟩ : Fin n) = ⟨p, by omega⟩ from
        Fin.ext (by dsimp; omega)) ▸ hr h0m
    · rw [isRunStartAt_iff] at hx
      rcases hx with hz | ⟨_, hdec⟩
      · exact absurd hz hxpos.ne'
      · rw [Equiv.Perm.blockStandardize_lt_iff] at hdec
        rw [isRunStartAt_iff]
        refine Or.inr ⟨by dsimp; omega, ?_⟩
        exact (show (⟨p + (⟨x.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.isLt⟩ : Fin m).val,
            by omega⟩ : Fin n) = ⟨(p + x.val) - 1, by omega⟩ from
              Fin.ext (by dsimp; omega)) ▸ hdec
  have hlt := (isFlattened_iff σ).mp hσ ⟨p + i.val, by omega⟩ ⟨p + j.val, by omega⟩
    (Fin.lt_def.mpr (by dsimp; have := Fin.lt_def.mp hij; omega)) (hlift i hi) (hlift j hj)
  exact (Equiv.Perm.blockStandardize_lt_iff σ p m hp i j).mpr hlt

private lemma orderIsoOfFin_insert_zero_singleton {n r : ℕ} {x : Fin n}
    (hcard : (insert (⟨0, x.pos⟩ : Fin n) ({x} : Finset (Fin n))).card = r) (hr : 1 < r) :
    ((insert (⟨0, x.pos⟩ : Fin n) ({x} : Finset (Fin n))).orderIsoOfFin hcard
      ⟨1, hr⟩ : Fin n) = x := by
  set A := insert (⟨0, x.pos⟩ : Fin n) ({x} : Finset (Fin n))
  rcases Finset.mem_insert.mp (A.orderIsoOfFin hcard ⟨1, hr⟩).2 with h0 | hx1
  · have hlt : (A.orderIsoOfFin hcard ⟨0, by omega⟩ : Fin n) <
        (A.orderIsoOfFin hcard ⟨1, hr⟩ : Fin n) :=
      Subtype.coe_lt_coe.mpr ((A.orderIsoOfFin hcard).lt_iff_lt.mpr (Fin.lt_def.mpr (by simp)))
    rw [h0] at hlt
    exact absurd (Fin.lt_def.mp hlt) (Nat.not_lt_zero _)
  · exact Finset.mem_singleton.mp hx1

private lemma secondRunStart_eq_two_of_mem_cSet {n k : ℕ} (h2n : 2 < n) {σ : Perm (Fin n)}
    (hσ : σ ∈ cSet n k) (h2 : 2 ≤ runCount σ) :
    secondRunStart σ h2 = ⟨2, h2n⟩ := by
  have hflat : IsFlattened σ := ((mem_flattenedPermsRuns_iff σ).mp
    ((mem_cSet_iff σ).mp hσ).1).1
  obtain ⟨_, hrun2⟩ := (isCType_iff σ).mp ((mem_cSet_iff σ).mp hσ).2
  have hle := Fin.le_def.mp (secondRunStart_le σ h2 (by simp) hrun2)
  have hge := two_le_secondRunStart hflat h2
  exact Fin.ext (by dsimp at hle ⊢; omega)

private lemma prefixCombine_congr_m {n m₁ m₂ : ℕ} (hm : m₁ = m₂) (hm₁ : m₁ < n) (hm₂ : m₂ < n)
    {S₁ S₂ : Finset (Fin n)} (hS_eq : S₁ = S₂)
    (h0₁ : (⟨0, Nat.zero_lt_of_lt hm₁⟩ : Fin n) ∉ S₁)
    (h0₂ : (⟨0, Nat.zero_lt_of_lt hm₂⟩ : Fin n) ∉ S₂)
    (hS₁ : S₁.card = n - 1 - m₁) (hS₂ : S₂.card = n - 1 - m₂)
    {τ₁ : Perm (Fin m₁)} {τ₂ : Perm (Fin m₂)}
    (hτ : ∀ i : Fin m₁, (τ₁ i).val = (τ₂ ⟨i.val, hm ▸ i.isLt⟩).val) :
    prefixCombine hm₁ S₁ h0₁ hS₁ τ₁ = prefixCombine hm₂ S₂ h0₂ hS₂ τ₂ := by
  subst hm hS_eq
  have hτ_eq : τ₁ = τ₂ := Equiv.ext fun i ↦ Fin.ext (hτ i)
  subst hτ_eq
  rfl

private lemma blockStandardize_congr_p {n p₁ p₂ m : ℕ} (hp : p₁ = p₂) (h1 : p₁ + m ≤ n)
    (h2 : p₂ + m ≤ n) (σ : Perm (Fin n)) :
    σ.blockStandardize p₁ m h1 = σ.blockStandardize p₂ m h2 := by
  subst hp; rfl

private lemma val_blockStandardize_congr {n p₁ p₂ m₁ m₂ : ℕ} (hp : p₁ = p₂) (hm : m₁ = m₂)
    (h1 : p₁ + m₁ ≤ n) (h2 : p₂ + m₂ ≤ n) (σ : Perm (Fin n)) (i : Fin m₁) :
    (σ.blockStandardize p₁ m₁ h1 i).val =
      (σ.blockStandardize p₂ m₂ h2 ⟨i.val, hm ▸ i.isLt⟩).val := by
  subst hp hm
  rfl

private lemma prefixCombine_cSet_recover {n k : ℕ} (h2n : 2 < n) {σ : Perm (Fin n)}
    (hσ : σ ∈ cSet n k) (h2 : 2 ≤ runCount σ) :
    let x := σ ⟨1, by omega⟩
    have hm_lt : n - 2 < n := by omega
    have h0 : (⟨0, Nat.zero_lt_of_lt hm_lt⟩ : Fin n) ∉ ({x} : Finset (Fin n)) := by
      have hvals := ((mem_cSet_iff_values σ).mp hσ).2
      have h1lt := Fin.lt_def.mp hvals.2.2.2
      simp only [Finset.mem_singleton]
      intro h; have hv := congrArg Fin.val h; dsimp [x] at *; omega
    have hS : ({x} : Finset (Fin n)).card = n - 1 - (n - 2) := by
      rw [Finset.card_singleton]; omega
    prefixCombine hm_lt {x} h0 hS (σ.blockStandardize 2 (n - 2) (by omega)) = σ := by
  intro x hm_lt h0 hS
  have hflat : IsFlattened σ := ((mem_flattenedPermsRuns_iff σ).mp
    ((mem_cSet_iff σ).mp hσ).1).1
  have hr2 := secondRunStart_eq_two_of_mem_cSet h2n hσ h2
  have hr_val : (secondRunStart σ h2).val = 2 := congrArg Fin.val hr2
  have hm_eq : n - (secondRunStart σ h2).val = n - 2 := by rw [hr_val]
  have hS0_eq : Finset.univ.image (fun j : Fin (n - 1 - (n - (secondRunStart σ h2).val)) ↦
      σ ⟨j.val + 1, by omega⟩) = {x} := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hz ↦ ?_⟩
    · rw [← hj]; exact congrArg σ (Fin.ext (by have := j.isLt; dsimp; omega))
    · rw [hz]; exact ⟨⟨0, by omega⟩, rfl⟩
  refine (prefixCombine_congr_m hm_eq.symm hm_lt _ hS0_eq.symm h0 _ hS _ fun i ↦ ?_).trans
    (prefixCombine_secondRunStart_recover hflat h2)
  exact val_blockStandardize_congr (by omega) hm_eq.symm (by omega) (by omega) σ i

/-- Equivalence decomposing `cSet n k` (for `2 ≤ k` and `k < n`) into choices of `x : Fin n`
with `1 < x.val` paired with `flattenedPermsRuns (n - 2) (k - 1)`. -/
noncomputable def cSetEquiv {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) :
    { σ : Perm (Fin n) // σ ∈ cSet n k } ≃
      { x : Fin n // 1 < x.val } ×
        { τ : Perm (Fin (n - 2)) // τ ∈ flattenedPermsRuns (n - 2) (k - 1) } where
  toFun s :=
    let σ := s.1
    have hσ := s.2
    have hvals := ((mem_cSet_iff_values σ).mp hσ).2
    have h2n : 2 < n := hvals.1
    have h1lt : 1 < (σ ⟨1, by omega⟩).val := Fin.lt_def.mp hvals.2.2.2
    have hruns : σ ∈ flattenedPermsRuns n k := ((mem_cSet_iff σ).mp hσ).1
    have hflat : IsFlattened σ := ((mem_flattenedPermsRuns_iff σ).mp hruns).1
    have hrun_eq : runCount σ = k := ((mem_flattenedPermsRuns_iff σ).mp hruns).2
    have h2 : 2 ≤ runCount σ := by omega
    have hr2 := secondRunStart_eq_two_of_mem_cSet h2n hσ h2
    have hτ_flat : IsFlattened (σ.blockStandardize 2 (n - 2) (by omega)) :=
      isFlattened_blockStandardize_of_isRunStartAt (by omega) hflat fun _ ↦
        hr2 ▸ secondRunStart_isRunStartAt σ h2
    have hτ_run : runCount (σ.blockStandardize 2 (n - 2) (by omega)) = k - 1 := by
      have hm_lt : n - 2 < n := by omega
      have h0 : (⟨0, Nat.zero_lt_of_lt hm_lt⟩ : Fin n) ∉ ({σ ⟨1, by omega⟩} : Finset (Fin n)) := by
        simp only [Finset.mem_singleton]
        intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
      have hS : ({σ ⟨1, by omega⟩} : Finset (Fin n)).card = n - 1 - (n - 2) := by
        rw [Finset.card_singleton]; omega
      have hne : ({σ ⟨1, by omega⟩} : Finset (Fin n)) ≠ initRunSubset n (n - 1 - (n - 2)) := by
        intro heq
        have h1mem : (⟨1, by omega⟩ : Fin n) ∈ initRunSubset n (n - 1 - (n - 2)) := by
          rw [mem_initRunSubset_iff]; dsimp; omega
        rw [← heq, Finset.mem_singleton] at h1mem
        have hv := congrArg Fin.val h1mem; dsimp at hv; omega
      have hrc := runCount_prefixCombine_of_ne hm_lt (by omega : 1 ≤ n - 2)
        {σ ⟨1, by omega⟩} h0 hS hτ_flat hne
      rw [prefixCombine_cSet_recover h2n hσ h2, hrun_eq] at hrc
      omega
    (⟨σ ⟨1, by omega⟩, h1lt⟩,
      ⟨σ.blockStandardize 2 (n - 2) (by omega),
        (mem_flattenedPermsRuns_iff _).mpr ⟨hτ_flat, hτ_run⟩⟩)
  invFun xt :=
    let x := xt.1.1
    let hx := xt.1.2
    let τ := xt.2.1
    let hτ := xt.2.2
    have hm_lt : n - 2 < n := by omega
    have h0 : (⟨0, Nat.zero_lt_of_lt hm_lt⟩ : Fin n) ∉ ({x} : Finset (Fin n)) := by
      simp only [Finset.mem_singleton]
      intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    have hS : ({x} : Finset (Fin n)).card = n - 1 - (n - 2) := by
      rw [Finset.card_singleton]; omega
    have hne : ({x} : Finset (Fin n)) ≠ initRunSubset n (n - 1 - (n - 2)) := by
      intro heq
      have h1mem : (⟨1, by omega⟩ : Fin n) ∈ initRunSubset n (n - 1 - (n - 2)) := by
        rw [mem_initRunSubset_iff]; dsimp; omega
      rw [← heq, Finset.mem_singleton] at h1mem
      have hv := congrArg Fin.val h1mem; dsimp at hv; omega
    have hτ_flat : IsFlattened τ := ((mem_flattenedPermsRuns_iff τ).mp hτ).1
    have hτ_run : runCount τ = k - 1 := ((mem_flattenedPermsRuns_iff τ).mp hτ).2
    let σ := prefixCombine hm_lt {x} h0 hS τ
    have hflat : IsFlattened σ := isFlattened_prefixCombine hm_lt {x} h0 hS hτ_flat
    have hrun : runCount σ = k := by
      rw [runCount_prefixCombine_of_ne hm_lt (by omega : 1 ≤ n - 2) {x} h0 hS hτ_flat hne,
        hτ_run]
      omega
    have hrun2 : IsRunStartAt σ ⟨n - (n - 2), by omega⟩ :=
      (isRunStartAt_boundary_prefixCombine_iff hm_lt (by omega : 1 ≤ n - 2)
        {x} h0 hS hτ_flat).mpr hne
    have hpos_eq : (⟨n - (n - 2), by omega⟩ : Fin n) = (⟨2, by omega⟩ : Fin n) :=
      Fin.ext (by dsimp; omega)
    have hct : IsCType σ := (isCType_iff σ).mpr ⟨by omega, hpos_eq ▸ hrun2⟩
    ⟨σ, (mem_cSet_iff σ).mpr ⟨(mem_flattenedPermsRuns_iff σ).mpr ⟨hflat, hrun⟩, hct⟩⟩
  left_inv s := by
    ext i
    have hσ := s.2
    have hvals := ((mem_cSet_iff_values s.1).mp hσ).2
    have hrun_eq : runCount s.1 = k := ((mem_flattenedPermsRuns_iff s.1).mp
      ((mem_cSet_iff s.1).mp hσ).1).2
    exact congrArg (fun p : Perm (Fin n) ↦ (p i).val)
      (prefixCombine_cSet_recover hvals.1 hσ (by omega))
  right_inv xt := by
    rcases xt with ⟨⟨x, hx⟩, ⟨τ, hτ⟩⟩
    have hm_lt : n - 2 < n := by omega
    have h0 : (⟨0, Nat.zero_lt_of_lt hm_lt⟩ : Fin n) ∉ ({x} : Finset (Fin n)) := by
      simp only [Finset.mem_singleton]; intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    have hS : ({x} : Finset (Fin n)).card = n - 1 - (n - 2) := by
      rw [Finset.card_singleton]; omega
    ext i
    · dsimp only
      rw [prefixCombine_apply_lt hm_lt {x} h0 hS τ (by dsimp; omega)]
      exact congrArg Fin.val
        (orderIsoOfFin_insert_zero_singleton (card_insert_zero hm_lt h0 hS) (by omega))
    · dsimp only
      have hblock : (prefixCombine hm_lt {x} h0 hS τ).blockStandardize 2 (n - 2) (by omega) =
          τ := by
        rw [blockStandardize_congr_p (by omega : (2 : ℕ) = n - (n - 2)) (by omega) (by omega),
          blockStandardize_prefixCombine]
      exact congrArg (fun p : Perm (Fin (n - 2)) ↦ (p i).val) hblock

/-- For all `1 ≤ k` and `k < n`,
`(cSet n k).card = (n - 2) * flattenedCount (n - 2) (k - 1)`. -/
theorem card_cSet_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (cSet n k).card = (n - 2) * flattenedCount (n - 2) (k - 1) := by
  by_cases hk2 : 2 ≤ k
  · have hcard := Fintype.card_congr (cSetEquiv hk2 hkn)
    rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_coe, ← flattenedCount_def] at hcard
    have hx_equiv : { x : Fin n // 1 < x.val } ≃ Fin (n - 2) :=
      { toFun := fun x ↦ ⟨x.1.val - 2, by have := x.1.isLt; omega⟩
        invFun := fun i ↦ ⟨⟨i.val + 2, by omega⟩, by dsimp; omega⟩
        left_inv := fun x ↦ Subtype.ext (Fin.ext (by have := x.2; dsimp; omega))
        right_inv := fun i ↦ Fin.ext (by dsimp; omega) }
    rw [Fintype.card_congr hx_equiv, Fintype.card_fin] at hcard
    exact hcard
  · have hk_eq : k = 1 := by omega
    subst hk_eq
    have hc_empty : cSet n 1 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro σ hσ
      have hvals := ((mem_cSet_iff_values σ).mp hσ).2
      obtain ⟨_, hrun2⟩ := (isCType_iff σ).mp ((mem_cSet_iff σ).mp hσ).2
      have hrun_eq : runCount σ = 1 := ((mem_flattenedPermsRuns_iff σ).mp
        ((mem_cSet_iff σ).mp hσ).1).2
      have hsub : {⟨0, by omega⟩, ⟨2, hvals.1⟩} ⊆ runStartSet σ := by
        intro i hi
        rw [mem_runStartSet_iff]
        rcases Finset.mem_insert.mp hi with rfl | hi2
        · exact (isRunStartAt_iff σ _).mpr (Or.inl rfl)
        · rw [Finset.mem_singleton.mp hi2]; exact hrun2
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_pair (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega),
        ← runCount_def, hrun_eq] at hcard_le
      omega
    rw [hc_empty, Finset.card_empty, Nat.sub_self]
    by_cases hn2 : n = 2
    · subst hn2; simp
    · rw [flattenedCount_zero_right (by omega), mul_zero]

end CorollarySss

/-! ### 2. Value-position insertion/deletion and Beyene–Mantaci bijection -/

section BeyeneMantaci

private def predVal {m : ℕ} (u v : Fin (m + 1)) (hne : v ≠ u) : Fin m :=
  ⟨if v.val < u.val then v.val else v.val - 1, by
    split_ifs with h
    · have := u.isLt; omega
    · have hv := v.isLt
      have hne_val : v.val ≠ u.val := fun hv_eq ↦ hne (Fin.ext hv_eq)
      omega⟩

private lemma succAbove_predVal {m : ℕ} (u v : Fin (m + 1)) (hne : v ≠ u) :
    u.succAbove (predVal u v hne) = v := by
  by_cases h : v.val < u.val
  · have hlt : (predVal u v hne).castSucc < u := by
      rw [Fin.lt_def, Fin.val_castSucc]
      dsimp [predVal]
      simp [h]
    rw [Fin.succAbove_of_castSucc_lt u _ hlt]
    ext; dsimp [predVal]; simp [h]
  · have hle : u ≤ (predVal u v hne).castSucc := by
      rw [Fin.le_def, Fin.val_castSucc]
      dsimp [predVal]
      have hne_val : v.val ≠ u.val := fun hv_eq ↦ hne (Fin.ext hv_eq)
      simp only [h, ↓reduceIte]
      omega
    rw [Fin.succAbove_of_le_castSucc u _ hle]
    ext; dsimp [predVal]
    have hne_val : v.val ≠ u.val := fun hv_eq ↦ hne (Fin.ext hv_eq)
    simp only [h, ↓reduceIte]
    omega

private lemma predVal_succAbove {m : ℕ} (u : Fin (m + 1)) (y : Fin m) :
    predVal u (u.succAbove y) (Fin.succAbove_ne u y) = y :=
  u.succAbove_right_injective (succAbove_predVal u (u.succAbove y) (Fin.succAbove_ne u y))

private lemma predVal_lt_predVal_iff {m : ℕ} (u v₁ v₂ : Fin (m + 1)) (h₁ : v₁ ≠ u) (h₂ : v₂ ≠ u) :
    predVal u v₁ h₁ < predVal u v₂ h₂ ↔ v₁ < v₂ := by
  rw [← (u.strictMono_succAbove).lt_iff_lt, succAbove_predVal, succAbove_predVal]

/-- Insert value `u` at position `q` into `τ : Perm (Fin n)`, shifting values `≥ u` up by `1`. -/
noncomputable def insertAtVal {n : ℕ} (q u : Fin (n + 1)) (τ : Perm (Fin n)) :
    Perm (Fin (n + 1)) :=
  Equiv.ofBijective (q.insertNth (α := fun _ ↦ Fin (n + 1)) u (fun i ↦ u.succAbove (τ i))) <| by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun x y hxy ↦ ?_, rfl⟩
    induction x using q.succAboveCases with
    | x =>
      induction y using q.succAboveCases with
      | x => rfl
      | p y' =>
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hxy
        exact absurd hxy.symm (Fin.succAbove_ne u (τ y'))
    | p x' =>
      induction y using q.succAboveCases with
      | x =>
        simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] at hxy
        exact absurd hxy (Fin.succAbove_ne u (τ x'))
      | p y' =>
        simp only [Fin.insertNth_apply_succAbove] at hxy
        rw [τ.injective (u.succAbove_right_injective hxy)]

@[simp]
theorem insertAtVal_apply_self {n : ℕ} (q u : Fin (n + 1)) (τ : Perm (Fin n)) :
    insertAtVal q u τ q = u :=
  Fin.insertNth_apply_same (α := fun _ ↦ Fin (n + 1)) q u (fun i ↦ u.succAbove (τ i))

@[simp]
theorem insertAtVal_apply_succAbove {n : ℕ} (q u : Fin (n + 1)) (τ : Perm (Fin n)) (i : Fin n) :
    insertAtVal q u τ (q.succAbove i) = u.succAbove (τ i) :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin (n + 1)) q u (fun i ↦ u.succAbove (τ i)) i

/-- Delete position `q` (and its value `π q`) from `π : Perm (Fin (n + 1))`, standardizing the
remaining values to `Fin n`. -/
noncomputable def eraseAtPos {n : ℕ} (q : Fin (n + 1)) (π : Perm (Fin (n + 1))) : Perm (Fin n) :=
  Equiv.ofBijective
    (fun i : Fin n ↦ predVal (π q) (π (q.succAbove i))
      (fun h ↦ Fin.succAbove_ne q i (π.injective h))) <| by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun a b hab ↦ ?_, rfl⟩
    have h' := congrArg (π q).succAbove hab
    dsimp only at h'
    rw [succAbove_predVal, succAbove_predVal] at h'
    exact q.succAbove_right_injective (π.injective h')

@[simp]
theorem succAbove_eraseAtPos_apply {n : ℕ} (q : Fin (n + 1)) (π : Perm (Fin (n + 1)))
    (i : Fin n) :
    (π q).succAbove (eraseAtPos q π i) = π (q.succAbove i) :=
  succAbove_predVal (π q) (π (q.succAbove i)) fun h ↦ Fin.succAbove_ne q i (π.injective h)

@[simp]
theorem eraseAtPos_insertAtVal {n : ℕ} (q u : Fin (n + 1)) (τ : Perm (Fin n)) :
    eraseAtPos q (insertAtVal q u τ) = τ := by
  ext i
  have h1 : (insertAtVal q u τ (q.succAbove i)) = u.succAbove (τ i) :=
    insertAtVal_apply_succAbove q u τ i
  have h2 : (insertAtVal q u τ q).succAbove (eraseAtPos q (insertAtVal q u τ) i) =
      insertAtVal q u τ (q.succAbove i) :=
    succAbove_eraseAtPos_apply q (insertAtVal q u τ) i
  rw [insertAtVal_apply_self, h1] at h2
  exact congrArg Fin.val (u.succAbove_right_injective h2)

@[simp]
theorem insertAtVal_eraseAtPos {n : ℕ} (q : Fin (n + 1)) (π : Perm (Fin (n + 1))) :
    insertAtVal q (π q) (eraseAtPos q π) = π := by
  ext x
  induction x using q.succAboveCases with
  | x => rw [insertAtVal_apply_self]
  | p i => rw [insertAtVal_apply_succAbove, succAbove_eraseAtPos_apply]

private def succSuccEmb (m : ℕ) : Fin (m + 1) ↪ Fin (m + 3) :=
  (Fin.succEmb (m + 1)).trans (Fin.succEmb (m + 2))

@[simp]
private lemma succSuccEmb_apply {m : ℕ} (i : Fin (m + 1)) :
    succSuccEmb m i = i.succ.succ :=
  rfl

private noncomputable def cBuild {m : ℕ} (u : Fin (m + 2)) (τ : Perm (Fin (m + 1))) :
    Perm (Fin (m + 3)) :=
  insertAtVal 0 0 (insertAtVal 0 u τ)

private lemma cBuild_zero {m : ℕ} (u : Fin (m + 2)) (τ : Perm (Fin (m + 1))) :
    cBuild u τ 0 = 0 := by
  simp [cBuild]

private lemma cBuild_one {m : ℕ} (u : Fin (m + 2)) (τ : Perm (Fin (m + 1))) :
    cBuild u τ 1 = u.succ := by
  have h1 : (1 : Fin (m + 3)) = (0 : Fin (m + 3)).succAbove 0 := rfl
  rw [cBuild, h1, insertAtVal_apply_succAbove, insertAtVal_apply_self, Fin.succAbove_zero]

private lemma cBuild_succ_succ {m : ℕ} (u : Fin (m + 2)) (τ : Perm (Fin (m + 1)))
    (i : Fin (m + 1)) :
    cBuild u τ i.succ.succ = (u.succAbove (τ i)).succ := by
  have hi : i.succ.succ = (0 : Fin (m + 3)).succAbove ((0 : Fin (m + 2)).succAbove i) := rfl
  rw [cBuild, hi, insertAtVal_apply_succAbove, insertAtVal_apply_succAbove, Fin.succAbove_zero]

private lemma runStartSet_cBuild {m : ℕ} {u : Fin (m + 2)} {τ : Perm (Fin (m + 1))}
    (hu : 0 < u.val) (hτ0 : τ 0 = 0) :
    runStartSet (cBuild u τ) = insert 0 ((runStartSet τ).map (succSuccEmb m)) := by
  have hc2 : cBuild u τ (0 : Fin (m + 1)).succ.succ = 1 := by
    rw [cBuild_succ_succ, hτ0, Fin.succAbove_of_castSucc_lt u 0 (Fin.lt_def.mpr hu)]
    rfl
  ext x
  simp only [mem_runStartSet_iff, Finset.mem_insert, Finset.mem_map, succSuccEmb_apply]
  rcases x with ⟨_ | _ | i, hx⟩
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ isRunStartAt_zero _⟩
  · constructor
    · intro h1
      rw [isRunStartAt_iff] at h1
      rcases h1 with hz | ⟨_, hdec⟩
      · simp only at hz; omega
      · have h0 : (⟨0 + 1, hx⟩ : Fin (m + 3)) = 1 := Fin.ext (by simp)
        have hp : (⟨(⟨0 + 1, hx⟩ : Fin (m + 3)).val - 1,
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) hx⟩ : Fin (m + 3)) = 0 := rfl
        rw [hp, h0, cBuild_one, cBuild_zero] at hdec
        exact absurd hdec (not_lt_of_ge (Fin.zero_le _))
    · rintro (h0 | ⟨j, _, hj⟩)
      · exact absurd (congrArg Fin.val h0) (by simp)
      · have hv := congrArg Fin.val hj
        rw [Fin.val_succ, Fin.val_succ] at hv
        dsimp at hv
        rw [Nat.mod_eq_of_lt (by omega)] at hv
        omega
  · have hxi : (⟨i + 1 + 1, hx⟩ : Fin (m + 3)) = (⟨i, by omega⟩ : Fin (m + 1)).succ.succ := rfl
    rw [hxi]
    rcases i with _ | i'
    · have h0_fin : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := rfl
      rw [h0_fin]
      refine ⟨fun _ ↦ Or.inr ⟨0, isRunStartAt_zero τ, rfl⟩, fun _ ↦ ?_⟩
      rw [isRunStartAt_iff]
      refine Or.inr ⟨by rw [Fin.val_succ, Fin.val_succ]; omega, ?_⟩
      have hp : (⟨((0 : Fin (m + 1)).succ.succ).val - 1, by omega⟩ : Fin (m + 3)) = 1 :=
        Fin.ext (by simp)
      rw [hp, hc2, cBuild_one, Fin.lt_def]
      change 1 < u.val + 1
      omega
    · have hiff : IsRunStartAt (cBuild u τ) (⟨i' + 1, by omega⟩ : Fin (m + 1)).succ.succ ↔
          IsRunStartAt τ ⟨i' + 1, by omega⟩ := by
        rw [isRunStartAt_iff, isRunStartAt_iff]
        have hp1 : (⟨((⟨i' + 1, by omega⟩ : Fin (m + 1)).succ.succ).val - 1,
            by omega⟩ : Fin (m + 3)) = (⟨i', by omega⟩ : Fin (m + 1)).succ.succ := rfl
        have hp2 : (⟨(⟨i' + 1, by omega⟩ : Fin (m + 1)).val - 1,
            by omega⟩ : Fin (m + 1)) = ⟨i', by omega⟩ := rfl
        rw [hp1, hp2, cBuild_succ_succ, cBuild_succ_succ, Fin.succ_lt_succ_iff,
          (u.strictMono_succAbove).lt_iff_lt]
        exact ⟨fun h ↦ h.elim (fun hz ↦ absurd hz (by simp)) fun ⟨_, hd⟩ ↦ Or.inr ⟨by simp, hd⟩,
          fun h ↦ h.elim (fun hz ↦ absurd hz (by simp)) fun ⟨_, hd⟩ ↦ Or.inr ⟨by simp, hd⟩⟩
      refine ⟨fun h ↦ Or.inr ⟨⟨i' + 1, by omega⟩, hiff.mp h, rfl⟩, ?_⟩
      rintro (h0 | ⟨j, hj, hjeq⟩)
      · exact absurd (congrArg Fin.val h0) (by simp)
      · exact hiff.mpr (Fin.succ_inj.mp (Fin.succ_inj.mp hjeq) ▸ hj)

private lemma cBuild_mem_cSet {m k : ℕ} {u : Fin (m + 2)} {τ : Perm (Fin (m + 1))}
    (hu : 0 < u.val) (hτ : τ ∈ flattenedPermsRuns (m + 1) (k - 1)) (hk2 : 2 ≤ k) :
    cBuild u τ ∈ cSet (m + 3) k := by
  obtain ⟨hτ_flat, hτ_run⟩ := (mem_flattenedPermsRuns_iff τ).mp hτ
  have hrset := runStartSet_cBuild hu (apply_zero_of_isFlattened hτ_flat)
  have hnot0 : (0 : Fin (m + 3)) ∉ (runStartSet τ).map (succSuccEmb m) := by
    simp [Fin.succ_ne_zero]
  have hrc : runCount (cBuild u τ) = k := by
    rw [runCount_def, hrset, Finset.card_insert_of_notMem hnot0, Finset.card_map, ← runCount_def,
      hτ_run]
    omega
  have hflat : IsFlattened (cBuild u τ) := by
    rw [isFlattened_iff]
    intro a b hab ha hb
    have ha_mem := hrset ▸ (mem_runStartSet_iff _ a).mpr ha
    have hb_mem := hrset ▸ (mem_runStartSet_iff _ b).mpr hb
    rcases Finset.mem_insert.mp hb_mem with rfl | hb_map
    · exact absurd hab (Fin.not_lt_zero _)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb_map
      rcases Finset.mem_insert.mp ha_mem with rfl | ha_map
      · rw [cBuild_zero, succSuccEmb_apply, cBuild_succ_succ]
        exact Fin.succ_pos _
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha_map
        simp only [succSuccEmb_apply] at hab ⊢
        rw [cBuild_succ_succ, cBuild_succ_succ, Fin.succ_lt_succ_iff,
          (u.strictMono_succAbove).lt_iff_lt]
        exact (isFlattened_iff τ).mp hτ_flat i j (by simpa using hab)
          ((mem_runStartSet_iff τ i).mp hi) ((mem_runStartSet_iff τ j).mp hj)
  have h2_mem : (0 : Fin (m + 1)).succ.succ ∈ runStartSet (cBuild u τ) := by
    rw [hrset]
    exact Finset.mem_insert_of_mem
      (Finset.mem_map.mpr ⟨0, (mem_runStartSet_iff τ 0).mpr (isRunStartAt_zero τ), rfl⟩)
  exact (mem_cSet_iff _).mpr ⟨(mem_flattenedPermsRuns_iff _).mpr ⟨hflat, hrc⟩,
    (isCType_iff _).mpr ⟨by omega, (mem_runStartSet_iff _ _).mp h2_mem⟩⟩

private def bmEmb {m : ℕ} (r : Fin (m + 1)) : Fin (m + 1) ↪ Fin (m + 3) where
  toFun i := if i ≤ r then ⟨i.val, by omega⟩ else ⟨i.val + 2, by omega⟩
  inj' a b hab := by
    dsimp only at hab
    by_cases ha : a ≤ r <;> by_cases hb : b ≤ r <;> simp only [ha, hb, ↓reduceIte] at hab
    · exact Fin.ext (congrArg (Fin.val : Fin (m + 3) → ℕ) hab)
    · have hv := congrArg (Fin.val : Fin (m + 3) → ℕ) hab
      dsimp only at hv
      have := Fin.le_def.mp ha; have := Fin.lt_def.mp (not_le.mp hb); omega
    · have hv := congrArg (Fin.val : Fin (m + 3) → ℕ) hab
      dsimp only at hv
      have := Fin.le_def.mp hb; have := Fin.lt_def.mp (not_le.mp ha); omega
    · have hv := congrArg (Fin.val : Fin (m + 3) → ℕ) hab
      dsimp only at hv
      exact Fin.ext (by omega)

private lemma bmEmb_apply {m : ℕ} (r i : Fin (m + 1)) :
    bmEmb r i = if i ≤ r then ⟨i.val, by omega⟩ else ⟨i.val + 2, by omega⟩ :=
  rfl

private lemma bmEmb_lt_bmEmb {m : ℕ} (r a b : Fin (m + 1)) :
    bmEmb r a < bmEmb r b ↔ a < b := by
  rw [bmEmb_apply, bmEmb_apply]
  by_cases ha : a ≤ r <;> by_cases hb : b ≤ r <;> simp only [ha, hb, ↓reduceIte, Fin.lt_def]
  · have := Fin.le_def.mp ha; have := Fin.lt_def.mp (not_le.mp hb)
    exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
  · have := Fin.le_def.mp hb; have := Fin.lt_def.mp (not_le.mp ha)
    exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
  · exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩

private noncomputable def bmBuild {m : ℕ} (r : Fin (m + 1)) (u : Fin (m + 2))
    (τ : Perm (Fin (m + 1))) : Perm (Fin (m + 3)) :=
  insertMaxAt r.succ.castSucc (insertAtVal r.succ u τ)

private lemma bmBuild_bmEmb {m : ℕ} (r : Fin (m + 1)) (u : Fin (m + 2))
    (τ : Perm (Fin (m + 1))) (i : Fin (m + 1)) :
    bmBuild r u τ (bmEmb r i) = (u.succAbove (τ i)).castSucc := by
  rw [bmEmb_apply]
  dsimp only [bmBuild]
  split_ifs with hir
  · have hlt1 : i.castSucc < r.succ := Fin.lt_def.mpr (by
      rw [Fin.val_castSucc, Fin.val_succ]; exact Nat.lt_succ_of_le (Fin.le_def.mp hir))
    have hlt2 : i.castSucc.castSucc < r.succ.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hlt1
    have heq : (⟨i.val, by omega⟩ : Fin (m + 3)) =
        (r.succ.castSucc).succAbove (r.succ.succAbove i) := by
      rw [Fin.succAbove_of_castSucc_lt r.succ i hlt1,
        Fin.succAbove_of_castSucc_lt r.succ.castSucc i.castSucc hlt2]
      rfl
    rw [heq, insertMaxAt_apply_succAbove, insertAtVal_apply_succAbove]
  · have hgt : r < i := not_le.mp hir
    have hle1 : r.succ ≤ i.castSucc := Fin.le_def.mpr (by
      rw [Fin.val_succ, Fin.val_castSucc]; exact Fin.lt_def.mp hgt)
    have hle2 : r.succ.castSucc ≤ i.succ.castSucc := Fin.castSucc_le_castSucc_iff.mpr
      (hle1.trans Fin.castSucc_lt_succ.le)
    have heq : (⟨i.val + 2, by omega⟩ : Fin (m + 3)) =
        (r.succ.castSucc).succAbove (r.succ.succAbove i) := by
      rw [Fin.succAbove_of_le_castSucc r.succ i hle1,
        Fin.succAbove_of_le_castSucc r.succ.castSucc i.succ hle2]
      rfl
    rw [heq, insertMaxAt_apply_succAbove, insertAtVal_apply_succAbove]

private lemma bmBuild_maxPos {m : ℕ} (r : Fin (m + 1)) (u : Fin (m + 2))
    (τ : Perm (Fin (m + 1))) :
    bmBuild r u τ r.succ.castSucc = Fin.last (m + 2) :=
  insertMaxAt_apply_self _ _

private lemma bmBuild_nextPos {m : ℕ} (r : Fin (m + 1)) (u : Fin (m + 2))
    (τ : Perm (Fin (m + 1))) :
    bmBuild r u τ ⟨r.val + 2, by omega⟩ = u.castSucc := by
  dsimp only [bmBuild]
  have heq : (⟨r.val + 2, by omega⟩ : Fin (m + 3)) = (r.succ.castSucc).succAbove r.succ := by
    rw [Fin.succAbove_of_le_castSucc r.succ.castSucc r.succ le_rfl]
    rfl
  rw [heq, insertMaxAt_apply_succAbove, insertAtVal_apply_self]

private lemma bmBuild_notMem_map_runStartSet {m : ℕ} (r : Fin (m + 1)) (τ : Perm (Fin (m + 1))) :
    (⟨r.val + 2, by omega⟩ : Fin (m + 3)) ∉ (runStartSet τ).map (bmEmb r) := by
  simp only [Finset.mem_map, not_exists, not_and]
  intro i _ heq
  rw [bmEmb_apply] at heq
  split_ifs at heq with hir
  · have hv := congrArg Fin.val heq; dsimp at hv; have := Fin.le_def.mp hir; omega
  · have hv := congrArg Fin.val heq; dsimp at hv; have := Fin.lt_def.mp (not_le.mp hir); omega

private lemma runStartSet_bmBuild {m : ℕ} {r : Fin (m + 1)} {u : Fin (m + 2)}
    {τ : Perm (Fin (m + 1))} (hr_lt : (τ r).val < u.val)
    (hr_max : ∀ i : Fin (m + 1), r < i → u.val ≤ (τ i).val) :
    runStartSet (bmBuild r u τ) =
      insert ⟨r.val + 2, by omega⟩ ((runStartSet τ).map (bmEmb r)) := by
  ext x
  simp only [mem_runStartSet_iff, Finset.mem_insert, Finset.mem_map]
  by_cases hx_le : x.val ≤ r.val
  · set i : Fin (m + 1) := ⟨x.val, by omega⟩
    have hir : i ≤ r := Fin.le_def.mpr hx_le
    have hx_emb : x = bmEmb r i := by rw [bmEmb_apply, ite_eq_left hir]
    have hiff : IsRunStartAt (bmBuild r u τ) x ↔ IsRunStartAt τ i := by
      rcases Nat.eq_zero_or_pos x.val with hx0 | hxpos
      · exact ⟨fun _ ↦ (isRunStartAt_iff τ i).mpr (Or.inl hx0),
          fun _ ↦ (isRunStartAt_iff _ x).mpr (Or.inl hx0)⟩
      · rw [isRunStartAt_iff, isRunStartAt_iff]
        set iprev : Fin (m + 1) := ⟨x.val - 1, by omega⟩
        have hiprev_r : iprev ≤ r := Fin.le_def.mpr (by dsimp [iprev]; omega)
        have hxprev : (⟨x.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.isLt⟩ : Fin (m + 3)) =
            bmEmb r iprev := by rw [bmEmb_apply, ite_eq_left hiprev_r]
        rw [hxprev, hx_emb, bmBuild_bmEmb, bmBuild_bmEmb, Fin.castSucc_lt_castSucc_iff,
          (u.strictMono_succAbove).lt_iff_lt]
        have hpos_emb : 0 < (bmEmb r i).val := by rw [← hx_emb]; exact hxpos
        exact ⟨fun h ↦ h.elim (fun hz ↦ absurd hz hpos_emb.ne') fun ⟨_, hd⟩ ↦ Or.inr ⟨hxpos, hd⟩,
          fun h ↦ h.elim (fun hz ↦ absurd hz hxpos.ne') fun ⟨_, hd⟩ ↦ Or.inr ⟨hpos_emb, hd⟩⟩
    refine ⟨fun hx_run ↦ Or.inr ⟨i, hiff.mp hx_run, hx_emb.symm⟩, ?_⟩
    rintro (hxeq | ⟨j, hj, hjx⟩)
    · have hv := congrArg Fin.val hxeq; dsimp at hv; omega
    · rw [hx_emb] at hjx; exact hiff.mpr ((bmEmb r).injective hjx ▸ hj)
  · by_cases hx1 : x.val = r.val + 1
    · have hxeq : x = r.succ.castSucc := Fin.ext hx1
      constructor
      · intro hx_run
        rw [isRunStartAt_iff] at hx_run
        rcases hx_run with hz | ⟨_, hdec⟩
        · omega
        · have hxprev : (⟨x.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.isLt⟩ : Fin (m + 3)) =
              bmEmb r r := by
            rw [bmEmb_apply, ite_eq_left le_rfl]; exact Fin.ext (by dsimp; omega)
          rw [hxprev, hxeq, bmBuild_maxPos, bmBuild_bmEmb] at hdec
          exact absurd hdec (not_lt_of_ge (Fin.le_last _))
      · rintro (hx2 | ⟨j, _, hjx⟩)
        · have hv := congrArg Fin.val hx2; dsimp at hv; omega
        · rw [bmEmb_apply] at hjx
          split_ifs at hjx with hjr
          · have hv := congrArg Fin.val hjx; dsimp at hv; have := Fin.le_def.mp hjr; omega
          · have hv := congrArg Fin.val hjx; dsimp at hv; have := Fin.lt_def.mp (not_le.mp hjr)
            omega
    · by_cases hx2 : x.val = r.val + 2
      · have hxeq : x = ⟨r.val + 2, by omega⟩ := Fin.ext hx2
        refine ⟨fun _ ↦ Or.inl hxeq, fun _ ↦ ?_⟩
        rw [hxeq, isRunStartAt_iff]
        refine Or.inr ⟨by dsimp; omega, ?_⟩
        have hxprev :
            (⟨(⟨r.val + 2, by omega⟩ : Fin (m + 3)).val - 1, by omega⟩ : Fin (m + 3)) =
              r.succ.castSucc :=
          Fin.ext (by simp [Fin.val_castSucc, Fin.val_succ])
        rw [hxprev, bmBuild_nextPos, bmBuild_maxPos]
        exact Fin.castSucc_lt_last u
      · set i : Fin (m + 1) := ⟨x.val - 2, by omega⟩
        have hri : r < i := Fin.lt_def.mpr (by dsimp [i]; omega)
        have hx_emb : x = bmEmb r i := by
          rw [bmEmb_apply, ite_eq_right (not_le.mpr hri)]
          exact Fin.ext (by dsimp [i]; omega)
        by_cases hx3 : x.val = r.val + 3
        · have hnot_σ : ¬ IsRunStartAt (bmBuild r u τ) x := by
            rw [isRunStartAt_iff]
            rintro (hz | ⟨_, hdec⟩)
            · omega
            · have hxprev : (⟨x.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.isLt⟩ :
                  Fin (m + 3)) = ⟨r.val + 2, by omega⟩ := Fin.ext (by dsimp; omega)
              have hdec' : bmBuild r u τ (bmEmb r i) < bmBuild r u τ ⟨r.val + 2, by omega⟩ := by
                rwa [← hx_emb, ← hxprev]
              rw [bmBuild_bmEmb, bmBuild_nextPos, Fin.castSucc_lt_castSucc_iff,
                Fin.succAbove_of_le_castSucc u (τ i) (Fin.le_def.mpr (hr_max i hri)),
                Fin.lt_def] at hdec'
              have := hr_max i hri; dsimp at hdec'; omega
          have hnot_τ : ¬ IsRunStartAt τ i := by
            rw [isRunStartAt_iff]
            rintro (hz | ⟨_, hdec⟩)
            · dsimp [i] at hz; omega
            · have hiprev : (⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ :
                  Fin (m + 1)) = r := Fin.ext (by dsimp [i]; omega)
              rw [hiprev, Fin.lt_def] at hdec
              have := hr_max i hri; omega
          refine ⟨fun h ↦ absurd h hnot_σ, ?_⟩
          rintro (hxeq | ⟨j, hj, hjx⟩)
          · have hv := congrArg Fin.val hxeq; dsimp at hv; omega
          · rw [hx_emb] at hjx; exact absurd ((bmEmb r).injective hjx ▸ hj) hnot_τ
        · set iprev : Fin (m + 1) := ⟨x.val - 3, by omega⟩
          have hri_prev : r < iprev := Fin.lt_def.mpr (by dsimp [iprev]; omega)
          have hxprev : (⟨x.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.isLt⟩ : Fin (m + 3)) =
              bmEmb r iprev := by
            rw [bmEmb_apply, ite_eq_right (not_le.mpr hri_prev)]
            exact Fin.ext (by dsimp [iprev]; omega)
          have hiprev : (⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin (m + 1)) =
              iprev := Fin.ext (by dsimp [i, iprev]; omega)
          have hiff : IsRunStartAt (bmBuild r u τ) x ↔ IsRunStartAt τ i := by
            rw [isRunStartAt_iff, isRunStartAt_iff, hxprev, hx_emb, hiprev, bmBuild_bmEmb,
              bmBuild_bmEmb, Fin.castSucc_lt_castSucc_iff, (u.strictMono_succAbove).lt_iff_lt]
            have hpos_emb : 0 < (bmEmb r i).val := by rw [← hx_emb]; omega
            have hpos_i : 0 < i.val := by dsimp [i]; omega
            exact ⟨fun h ↦ h.elim (fun hz ↦ absurd hz hpos_emb.ne')
                fun ⟨_, hd⟩ ↦ Or.inr ⟨hpos_i, hd⟩,
              fun h ↦ h.elim (fun hz ↦ absurd hz hpos_i.ne')
                fun ⟨_, hd⟩ ↦ Or.inr ⟨hpos_emb, hd⟩⟩
          refine ⟨fun hx_run ↦ Or.inr ⟨i, hiff.mp hx_run, hx_emb.symm⟩, ?_⟩
          rintro (hxeq | ⟨j, hj, hjx⟩)
          · have hv := congrArg Fin.val hxeq; dsimp at hv; omega
          · rw [hx_emb] at hjx; exact hiff.mpr ((bmEmb r).injective hjx ▸ hj)

private lemma bmBuild_mem_lSet {m k : ℕ} {r : Fin (m + 1)} {u : Fin (m + 2)}
    {τ : Perm (Fin (m + 1))} (hr_lt : (τ r).val < u.val)
    (hr_max : ∀ i : Fin (m + 1), r < i → u.val ≤ (τ i).val)
    (hτ : τ ∈ flattenedPermsRuns (m + 1) (k - 1)) (hk2 : 2 ≤ k) :
    bmBuild r u τ ∈ lSet (m + 3) k := by
  obtain ⟨hτ_flat, hτ_run⟩ := (mem_flattenedPermsRuns_iff τ).mp hτ
  have hrset := runStartSet_bmBuild hr_lt hr_max
  have hrc : runCount (bmBuild r u τ) = k := by
    rw [runCount_def, hrset, Finset.card_insert_of_notMem (bmBuild_notMem_map_runStartSet r τ),
      Finset.card_map, ← runCount_def, hτ_run]
    omega
  have hlt_u_of_le : ∀ i : Fin (m + 1), i ≤ r → IsRunStartAt τ i →
      (u.succAbove (τ i)).castSucc < u.castSucc := by
    intro i hir hi_run
    have hi_le_rs : i ≤ runStartOf τ r := le_runStartOf_of_isRunStartAt hi_run hir
    have hval1 : τ i ≤ τ (runStartOf τ r) := by
      rcases eq_or_lt_of_le hi_le_rs with heq | hlt
      · rw [heq]
      · exact ((isFlattened_iff τ).mp hτ_flat i (runStartOf τ r) hlt hi_run
          (runStartOf_mem_runStartSet τ r)).le
    have hval2 : τ (runStartOf τ r) ≤ τ r := apply_le_of_runStartOf_eq τ (runStartOf_le τ r)
      ((runStartOf_eq_self_iff τ _).mpr (runStartOf_mem_runStartSet τ r))
    have hi_lt_u : (τ i).val < u.val := (Fin.le_def.mp (hval1.trans hval2)).trans_lt hr_lt
    rw [Fin.castSucc_lt_castSucc_iff,
      Fin.succAbove_of_castSucc_lt u (τ i) (Fin.lt_def.mpr hi_lt_u)]
    exact Fin.lt_def.mpr hi_lt_u
  have hflat : IsFlattened (bmBuild r u τ) := by
    rw [isFlattened_iff]
    intro a b hab ha hb
    have ha_mem := hrset ▸ (mem_runStartSet_iff _ a).mpr ha
    have hb_mem := hrset ▸ (mem_runStartSet_iff _ b).mpr hb
    rcases Finset.mem_insert.mp ha_mem with rfl | ha_map
    · rcases Finset.mem_insert.mp hb_mem with rfl | hb_map
      · exact absurd hab (lt_irrefl _)
      · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hb_map
        have hrj : r < j := by
          by_contra hle; push Not at hle
          have hval := Fin.lt_def.mp hab
          rw [bmEmb_apply, ite_eq_left hle] at hval
          have := Fin.le_def.mp hle; dsimp at hval; omega
        rw [bmBuild_nextPos, bmBuild_bmEmb, Fin.castSucc_lt_castSucc_iff,
          Fin.succAbove_of_le_castSucc u (τ j) (Fin.le_def.mpr (hr_max j hrj)), Fin.lt_def]
        have := hr_max j hrj; dsimp; omega
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha_map
      rcases Finset.mem_insert.mp hb_mem with rfl | hb_map
      · have hir : i ≤ r := by
          by_contra hgt
          have hval := Fin.lt_def.mp hab
          rw [bmEmb_apply, ite_eq_right hgt] at hval
          have := Fin.lt_def.mp (not_le.mp hgt); dsimp at hval; omega
        rw [bmBuild_bmEmb, bmBuild_nextPos]
        exact hlt_u_of_le i hir ((mem_runStartSet_iff τ i).mp hi)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb_map
        rw [bmBuild_bmEmb, bmBuild_bmEmb, Fin.castSucc_lt_castSucc_iff,
          (u.strictMono_succAbove).lt_iff_lt]
        exact (isFlattened_iff τ).mp hτ_flat i j ((bmEmb_lt_bmEmb r i j).mp hab)
          ((mem_runStartSet_iff τ i).mp hi) ((mem_runStartSet_iff τ j).mp hj)
  have hltype : IsLType (bmBuild r u τ) := by
    rw [isLType_iff_of_pos (by omega)]
    have hsymm : (bmBuild r u τ).symm ⟨m + 3 - 1, by omega⟩ = r.succ.castSucc :=
      symm_last_insertMaxAt r.succ.castSucc (insertAtVal r.succ u τ)
    dsimp only
    rw [hsymm]
    have hj_val : (r.succ.castSucc).val = r.val + 1 := rfl
    refine ⟨by rw [hj_val]; omega, ⟨by rw [hj_val]; omega, ?_⟩⟩
    have hprev : (⟨(r.succ.castSucc).val - 1, by omega⟩ : Fin (m + 3)) = bmEmb r r := by
      rw [bmEmb_apply, ite_eq_left le_rfl]
      exact Fin.ext (by simp [Fin.val_castSucc, Fin.val_succ])
    have hnext : (⟨(r.succ.castSucc).val + 1, by omega⟩ : Fin (m + 3)) =
        ⟨r.val + 2, by omega⟩ :=
      Fin.ext (by simp [Fin.val_castSucc, Fin.val_succ])
    rw [hprev, hnext, bmBuild_bmEmb, bmBuild_nextPos, Fin.castSucc_lt_castSucc_iff,
      Fin.succAbove_of_castSucc_lt u (τ r) (Fin.lt_def.mpr hr_lt)]
    exact Fin.lt_def.mpr hr_lt
  exact (mem_lSet_iff _).mpr ⟨(mem_flattenedPermsRuns_iff _).mpr ⟨hflat, hrc⟩, hltype⟩

/-- The Beyene–Mantaci map sending permutations in `cSet n k` (`1 X 2 ...`) to `lSet n k`
(`... a n (X - 1) ...` with `a < X - 1`) by deleting `(1, X)`, standardizing to `τ`, and
inserting `(n, X - 1)` immediately after the rightmost entry of `τ` smaller than `X - 1`. -/
noncomputable def beyeneMantaciMap : {n : ℕ} → Perm (Fin n) → Perm (Fin n)
  | 0, π => π
  | 1, π => π
  | 2, π => π
  | m + 3, π =>
    let π₁ := eraseAtPos 0 π
    let u := π₁ 0
    let τ := eraseAtPos 0 π₁
    let S := Finset.univ.filter fun i : Fin (m + 1) ↦ (τ i).val < u.val
    if hne : S.Nonempty then
      let r := S.max' hne
      insertMaxAt r.succ.castSucc (insertAtVal r.succ u τ)
    else π

/-- The inverse Beyene–Mantaci map sending permutations in `lSet n k` (`... a n X ...` with
`a < X`) to `cSet n k` by deleting the adjacent subword `(n, X)`, standardizing to `τ`, and
prepending `(1, X + 1)`. -/
noncomputable def beyeneMantaciInv : {n : ℕ} → Perm (Fin n) → Perm (Fin n)
  | 0, σ => σ
  | 1, σ => σ
  | 2, σ => σ
  | m + 3, σ =>
    let j := σ.symm (Fin.last (m + 2))
    if hj : j.val < m + 2 then
      let q : Fin (m + 2) := ⟨j.val, hj⟩
      let σ₁ := eraseMax σ
      insertAtVal 0 0 (insertAtVal 0 (σ₁ q) (eraseAtPos q σ₁))
    else σ

private lemma cSet_empty_of_le_two {n k : ℕ} (hn : n ≤ 2) : cSet n k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  obtain ⟨h2n, _⟩ := (isCType_iff σ).mp ((mem_cSet_iff σ).mp hσ).2
  omega

private lemma lSet_empty_of_pos_le_two {n k : ℕ} (hn0 : 0 < n) (hn : n ≤ 2) : lSet n k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  obtain ⟨hj0, hj1, _⟩ := (isLType_iff_of_pos hn0 σ).mp ((mem_lSet_iff σ).mp hσ).2
  omega

private lemma cSet_decompose {m k : ℕ} {π : Perm (Fin (m + 3))} (hπ : π ∈ cSet (m + 3) k) :
    let π₁ := eraseAtPos 0 π
    let u := π₁ 0
    let τ := eraseAtPos 0 π₁
    0 < u.val ∧ 2 ≤ k ∧ τ ∈ flattenedPermsRuns (m + 1) (k - 1) ∧ cBuild u τ = π := by
  intro π₁ u τ
  obtain ⟨hruns, _, h0, h2, h1lt⟩ := (mem_cSet_iff_values π).mp hπ
  obtain ⟨hflat, hrc⟩ := (mem_flattenedPermsRuns_iff π).mp hruns
  have hc_eq : cBuild u τ = π := by
    dsimp [cBuild, τ, u, π₁]
    rw [insertAtVal_eraseAtPos 0 π₁]
    have hπ0 : π 0 = 0 := h0
    conv_rhs => rw [← insertAtVal_eraseAtPos 0 π, hπ0]
  have hu_pos : 0 < u.val := by
    have hπ1 : π 1 = u.succ := by rw [← hc_eq, cBuild_one]
    have hv := Fin.lt_def.mp h1lt
    change 1 < (π 1).val at hv
    rw [hπ1, Fin.val_succ] at hv
    omega
  have hτ0 : τ 0 = 0 := by
    have hπ2 : π ⟨2, by omega⟩ = (u.succAbove (τ 0)).succ := by
      rw [← hc_eq]; exact cBuild_succ_succ u τ 0
    rw [h2] at hπ2
    have hsa0 : u.succAbove (τ 0) = 0 := Fin.succ_inj.mp hπ2.symm
    have hlt_u : (τ 0).castSucc < u := by
      by_contra hge
      rw [Fin.succAbove_of_le_castSucc u (τ 0) (not_lt.mp hge)] at hsa0
      exact Fin.succ_ne_zero _ hsa0
    rw [Fin.succAbove_of_castSucc_lt u (τ 0) hlt_u] at hsa0
    exact Fin.castSucc_inj.mp hsa0
  have hrset := hc_eq ▸ runStartSet_cBuild hu_pos hτ0
  have hnot0 : (0 : Fin (m + 3)) ∉ (runStartSet τ).map (succSuccEmb m) := by
    simp [Fin.succ_ne_zero]
  have hrc_eq : k = runCount τ + 1 := by
    rw [← hrc, runCount_def, hrset, Finset.card_insert_of_notMem hnot0, Finset.card_map,
      ← runCount_def]
  have hk2 : 2 ≤ k := by have := one_le_runCount (by omega) τ; omega
  have hτ_flat : IsFlattened τ := by
    rw [isFlattened_iff]
    intro a b hab ha hb
    have ha' : succSuccEmb m a ∈ runStartSet π := by
      rw [hrset]
      exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨a, (mem_runStartSet_iff τ a).mpr ha, rfl⟩)
    have hb' : succSuccEmb m b ∈ runStartSet π := by
      rw [hrset]
      exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨b, (mem_runStartSet_iff τ b).mpr hb, rfl⟩)
    have hlt := (isFlattened_iff π).mp hflat (succSuccEmb m a) (succSuccEmb m b)
      (Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr hab))
      ((mem_runStartSet_iff π _).mp ha') ((mem_runStartSet_iff π _).mp hb')
    simp only [succSuccEmb_apply] at hlt
    rw [← hc_eq, cBuild_succ_succ, cBuild_succ_succ, Fin.succ_lt_succ_iff,
      (u.strictMono_succAbove).lt_iff_lt] at hlt
    exact hlt
  exact ⟨hu_pos, hk2, (mem_flattenedPermsRuns_iff τ).mpr ⟨hτ_flat, by omega⟩, hc_eq⟩

private lemma lSet_decompose {m k : ℕ} {σ : Perm (Fin (m + 3))} (hσ : σ ∈ lSet (m + 3) k) :
    let j := σ.symm (Fin.last (m + 2))
    ∃ (hj0 : 0 < j.val) (hj : j.val < m + 2),
      let r : Fin (m + 1) := ⟨j.val - 1, by omega⟩
      let σ₁ := eraseMax σ
      let u := σ₁ r.succ
      let τ := eraseAtPos r.succ σ₁
      0 < u.val ∧ (τ r).val < u.val ∧ (∀ i : Fin (m + 1), r < i → u.val ≤ (τ i).val) ∧
        2 ≤ k ∧ τ ∈ flattenedPermsRuns (m + 1) (k - 1) ∧ bmBuild r u τ = σ := by
  intro j
  obtain ⟨hflat, hrc⟩ := (mem_flattenedPermsRuns_iff σ).mp ((mem_lSet_iff σ).mp hσ).1
  have hl := (isLType_iff_of_pos (by omega) σ).mp ((mem_lSet_iff σ).mp hσ).2
  change 0 < j.val ∧ _ at hl
  obtain ⟨hj0, hj1, hlt_lr⟩ := hl
  have hj1' : j.val + 1 < m + 3 := hj1
  have hj : j.val < m + 2 := by omega
  refine ⟨hj0, hj, ?_⟩
  set r : Fin (m + 1) := ⟨j.val - 1, by omega⟩
  set σ₁ := eraseMax σ
  set u := σ₁ r.succ
  set τ := eraseAtPos r.succ σ₁
  have hbm_eq : bmBuild r u τ = σ := by
    change insertMaxAt r.succ.castSucc (insertAtVal r.succ (σ₁ r.succ) (eraseAtPos r.succ σ₁)) = σ
    rw [insertAtVal_eraseAtPos r.succ σ₁]
    have hr_j : r.succ.castSucc = j := Fin.ext (by change (r.val + 1) = j.val; dsimp [r]; omega)
    rw [hr_j]
    exact insertMaxAt_eraseMax σ
  have hu_cast : u.castSucc = σ ⟨j.val + 1, hj1⟩ := by
    rw [← hbm_eq]
    have hpos : (⟨j.val + 1, hj1⟩ : Fin (m + 3)) = ⟨r.val + 2, by omega⟩ :=
      Fin.ext (by dsimp [r]; omega)
    rw [hpos, bmBuild_nextPos]
  have hprev_eq : σ ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ =
      (u.succAbove (τ r)).castSucc := by
    rw [← hbm_eq]
    have hp : (⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ : Fin (m + 3)) =
        bmEmb r r := by
      rw [bmEmb_apply, ite_eq_left le_rfl]
    rw [hp, bmBuild_bmEmb]
  have hlt_lr' : σ ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ <
      σ ⟨j.val + 1, hj1⟩ := hlt_lr
  rw [hprev_eq, ← hu_cast, Fin.castSucc_lt_castSucc_iff] at hlt_lr'
  have hr_lt : (τ r).val < u.val := by
    by_contra hge
    rw [Fin.succAbove_of_le_castSucc u (τ r) (Fin.le_def.mpr (not_lt.mp hge)),
      Fin.lt_def] at hlt_lr'
    dsimp at hlt_lr'; have := not_lt.mp hge; omega
  have hu_pos : 0 < u.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hr_lt
  have hj1_run : IsRunStartAt σ ⟨j.val + 1, hj1⟩ := by
    rw [isRunStartAt_iff]
    refine Or.inr ⟨by dsimp; omega, ?_⟩
    have hp : (⟨(j.val + 1) - 1, by omega⟩ : Fin (m + 3)) = j := Fin.ext (Nat.add_sub_cancel _ _)
    rw [hp, ← hu_cast, show σ j = Fin.last (m + 2) from σ.apply_symm_apply _]
    exact Fin.castSucc_lt_last u
  have hr_max : ∀ i : Fin (m + 1), r < i → u.val ≤ (τ i).val := by
    intro i hri
    by_contra hlt_i
    push Not at hlt_i
    have hval_i : σ (bmEmb r i) < σ ⟨j.val + 1, hj1⟩ := by
      rw [← hu_cast, ← hbm_eq, bmBuild_bmEmb, Fin.castSucc_lt_castSucc_iff,
        Fin.succAbove_of_castSucc_lt u (τ i) (Fin.lt_def.mpr hlt_i)]
      exact Fin.lt_def.mpr hlt_i
    have hv := Fin.lt_def.mp (lt_of_isRunStartAt_of_apply_lt hflat hj1_run hval_i)
    rw [bmEmb_apply, ite_eq_right (not_le.mpr hri)] at hv
    have := Fin.lt_def.mp hri; dsimp [r] at hv this; omega
  have hrset := hbm_eq ▸ runStartSet_bmBuild hr_lt hr_max
  have hrc_eq : k = runCount τ + 1 := by
    rw [← hrc, runCount_def, hrset,
      Finset.card_insert_of_notMem (bmBuild_notMem_map_runStartSet r τ), Finset.card_map,
      ← runCount_def]
  have hk2 : 2 ≤ k := by have := one_le_runCount (by omega) τ; omega
  have hτ_flat : IsFlattened τ := by
    rw [isFlattened_iff]
    intro a b hab ha hb
    have ha' : bmEmb r a ∈ runStartSet σ := by
      rw [hrset]
      exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨a, (mem_runStartSet_iff τ a).mpr ha, rfl⟩)
    have hb' : bmEmb r b ∈ runStartSet σ := by
      rw [hrset]
      exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨b, (mem_runStartSet_iff τ b).mpr hb, rfl⟩)
    have hlt := (isFlattened_iff σ).mp hflat (bmEmb r a) (bmEmb r b)
      ((bmEmb_lt_bmEmb r a b).mpr hab)
      ((mem_runStartSet_iff σ _).mp ha') ((mem_runStartSet_iff σ _).mp hb')
    rw [← hbm_eq, bmBuild_bmEmb, bmBuild_bmEmb, Fin.castSucc_lt_castSucc_iff,
      (u.strictMono_succAbove).lt_iff_lt] at hlt
    exact hlt
  exact ⟨hu_pos, hr_lt, hr_max, hk2, (mem_flattenedPermsRuns_iff τ).mpr ⟨hτ_flat, by omega⟩,
    hbm_eq⟩

/-- `beyeneMantaciMap` maps `cSet n k` into `lSet n k`. -/
theorem beyeneMantaciMap_mem_lSet {n k : ℕ} {π : Perm (Fin n)} (hπ : π ∈ cSet n k) :
    beyeneMantaciMap π ∈ lSet n k := by
  match n with
  | 0 | 1 | 2 =>
    rw [cSet_empty_of_le_two (by omega)] at hπ
    exact absurd hπ (Finset.notMem_empty _)
  | m + 3 =>
    obtain ⟨hu_pos, hk2, hτ, _⟩ := cSet_decompose hπ
    set π₁ := eraseAtPos 0 π
    set u := π₁ 0
    set τ := eraseAtPos 0 π₁
    have hτ0 : τ 0 = 0 := apply_zero_of_isFlattened ((mem_flattenedPermsRuns_iff τ).mp hτ).1
    set S := Finset.univ.filter fun i : Fin (m + 1) ↦ (τ i).val < u.val
    have hne : S.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by rw [hτ0]; exact hu_pos⟩⟩
    change (if h : S.Nonempty then _ else π) ∈ lSet (m + 3) k
    rw [dite_eq_left hne]
    set r := S.max' hne
    have hr_lt : (τ r).val < u.val := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
    have hr_max : ∀ i : Fin (m + 1), r < i → u.val ≤ (τ i).val := fun i hri ↦ by
      by_contra hlt
      exact not_le_of_gt hri
        (Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_le.mp hlt⟩))
    exact bmBuild_mem_lSet hr_lt hr_max hτ hk2

/-- `beyeneMantaciInv` maps `lSet n k` into `cSet n k` for `1 ≤ n`. -/
theorem beyeneMantaciInv_mem_cSet {n k : ℕ} (hn : 1 ≤ n) {σ : Perm (Fin n)} (hσ : σ ∈ lSet n k) :
    beyeneMantaciInv σ ∈ cSet n k := by
  match n with
  | 0 => omega
  | 1 | 2 =>
    rw [lSet_empty_of_pos_le_two (by omega) (by omega)] at hσ
    exact absurd hσ (Finset.notMem_empty _)
  | m + 3 =>
    obtain ⟨_, hj, hu_pos, _, _, hk2, hτ, _⟩ := lSet_decompose hσ
    change (if h : (σ.symm (Fin.last (m + 2))).val < m + 2 then _ else σ) ∈ cSet (m + 3) k
    rw [dite_eq_left hj]
    have hq_eq : (⟨(σ.symm (Fin.last (m + 2))).val, hj⟩ : Fin (m + 2)) =
        (⟨(σ.symm (Fin.last (m + 2))).val - 1, by omega⟩ : Fin (m + 1)).succ :=
      Fin.ext (by dsimp; omega)
    rw [hq_eq]
    exact cBuild_mem_cSet hu_pos hτ hk2

/-- Left-inverse law on `cSet n k`: `beyeneMantaciInv (beyeneMantaciMap π) = π`. -/
theorem beyeneMantaciInv_beyeneMantaciMap {n k : ℕ} {π : Perm (Fin n)} (hπ : π ∈ cSet n k) :
    beyeneMantaciInv (beyeneMantaciMap π) = π := by
  match n with
  | 0 | 1 | 2 =>
    rw [cSet_empty_of_le_two (by omega)] at hπ
    exact absurd hπ (Finset.notMem_empty _)
  | m + 3 =>
    obtain ⟨hu_pos, _, hτ, hc_eq⟩ := cSet_decompose hπ
    set π₁ := eraseAtPos 0 π
    set u := π₁ 0
    set τ := eraseAtPos 0 π₁
    have hτ0 : τ 0 = 0 := apply_zero_of_isFlattened ((mem_flattenedPermsRuns_iff τ).mp hτ).1
    set S := Finset.univ.filter fun i : Fin (m + 1) ↦ (τ i).val < u.val
    have hne : S.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by rw [hτ0]; exact hu_pos⟩⟩
    set r := S.max' hne
    have hmap : beyeneMantaciMap π = insertMaxAt r.succ.castSucc (insertAtVal r.succ u τ) := by
      change (if h : S.Nonempty then _ else π) = _
      rw [dite_eq_left hne]
    rw [hmap]
    change (if h : _ then _ else _) = π
    rw [symm_last_insertMaxAt]
    have hj : (r.succ.castSucc).val < m + 2 := r.succ.isLt
    rw [dite_eq_left hj]
    have hq : (⟨(r.succ.castSucc).val, hj⟩ : Fin (m + 2)) = r.succ := rfl
    rw [hq, eraseMax_insertMaxAt]
    dsimp only
    rw [insertAtVal_apply_self, eraseAtPos_insertAtVal]
    exact hc_eq

/-- Right-inverse law on `lSet n k` for `1 ≤ n`: `beyeneMantaciMap (beyeneMantaciInv σ) = σ`. -/
theorem beyeneMantaciMap_beyeneMantaciInv {n k : ℕ} (hn : 1 ≤ n) {σ : Perm (Fin n)}
    (hσ : σ ∈ lSet n k) : beyeneMantaciMap (beyeneMantaciInv σ) = σ := by
  match n with
  | 0 => omega
  | 1 | 2 =>
    rw [lSet_empty_of_pos_le_two (by omega) (by omega)] at hσ
    exact absurd hσ (Finset.notMem_empty _)
  | m + 3 =>
    obtain ⟨_, hj, _, hr_lt, hr_max, _, _, hbm_eq⟩ := lSet_decompose hσ
    set j := σ.symm (Fin.last (m + 2))
    set r : Fin (m + 1) := ⟨j.val - 1, by omega⟩
    have hq_eq : (⟨j.val, hj⟩ : Fin (m + 2)) = r.succ := Fin.ext (by dsimp [r]; omega)
    set σ₁ := eraseMax σ
    set u := σ₁ r.succ
    set τ := eraseAtPos r.succ σ₁
    have hinv : beyeneMantaciInv σ = insertAtVal 0 0 (insertAtVal 0 u τ) := by
      change (if h : j.val < m + 2 then _ else σ) = _
      rw [dite_eq_left hj]
      have hq' : (⟨(σ.symm (Fin.last (m + 2))).val, hj⟩ : Fin (m + 2)) = r.succ := hq_eq
      rw [hq']
    rw [hinv]
    dsimp only [beyeneMantaciMap]
    rw [eraseAtPos_insertAtVal, insertAtVal_apply_self, eraseAtPos_insertAtVal]
    set S := Finset.univ.filter fun i : Fin (m + 1) ↦ (τ i).val < u.val
    have hr_mem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_lt⟩
    have hne : S.Nonempty := ⟨r, hr_mem⟩
    rw [dite_eq_left hne]
    have hrmax : S.max' hne = r := le_antisymm
      (Finset.max'_le S hne r fun i hi ↦ by
        by_contra hgt
        exact not_le_of_gt (Finset.mem_filter.mp hi).2 (hr_max i (not_le.mp hgt)))
      (Finset.le_max' S r hr_mem)
    rw [hrmax]
    exact hbm_eq

/-- Explicit Beyene–Mantaci bijection between `cSet n k` and `lSet n k` for `1 ≤ k` and `k < n`. -/
noncomputable def beyeneMantaciEquiv {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    { σ : Perm (Fin n) // σ ∈ cSet n k } ≃ { σ : Perm (Fin n) // σ ∈ lSet n k } where
  toFun x := ⟨beyeneMantaciMap x.1, beyeneMantaciMap_mem_lSet x.2⟩
  invFun y := ⟨beyeneMantaciInv y.1, beyeneMantaciInv_mem_cSet (by omega) y.2⟩
  left_inv x := Subtype.ext (beyeneMantaciInv_beyeneMantaciMap x.2)
  right_inv y := Subtype.ext (beyeneMantaciMap_beyeneMantaciInv (by omega) y.2)

@[simp]
theorem coe_beyeneMantaciEquiv_apply {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (x : { σ : Perm (Fin n) // σ ∈ cSet n k }) :
    (beyeneMantaciEquiv hk1 hkn x : Perm (Fin n)) = beyeneMantaciMap x.1 := by
  rfl

@[simp]
theorem coe_beyeneMantaciEquiv_symm_apply {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (y : { σ : Perm (Fin n) // σ ∈ lSet n k }) :
    ((beyeneMantaciEquiv hk1 hkn).symm y : Perm (Fin n)) = beyeneMantaciInv y.1 := by
  rfl

/-- For all `1 ≤ k` and `k < n`, `lSet n k` and `cSet n k` have equal cardinality. -/
theorem card_lSet_eq_card_cSet {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (lSet n k).card = (cSet n k).card := by
  have h := Fintype.card_congr (beyeneMantaciEquiv hk1 hkn).symm
  simpa only [Fintype.card_coe] using h

/-- For all `1 ≤ k` and `k < n`,
`(lSet n k).card = (n - 2) * flattenedCount (n - 2) (k - 1)`. -/
theorem card_lSet_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (lSet n k).card = (n - 2) * flattenedCount (n - 2) (k - 1) := by
  rw [card_lSet_eq_card_cSet hk1 hkn, card_cSet_eq hk1 hkn]

end BeyeneMantaci

/-! ### 3. Concrete examples at `n = 5, k = 2` (`main.tex` lines 242–246, 257–258) -/

section Examples52

/-- The permutation `13245` on `Fin 5` (`![0, 2, 1, 3, 4]`). -/
def perm13245 : Perm (Fin 5) where
  toFun := ![0, 2, 1, 3, 4]
  invFun := ![0, 2, 1, 3, 4]
  left_inv := by decide
  right_inv := by decide

theorem perm13245_apply (i : Fin 5) : perm13245 i = ![0, 2, 1, 3, 4] i := by rfl

/-- The permutation `14235` on `Fin 5` (`![0, 3, 1, 2, 4]`). -/
def perm14235 : Perm (Fin 5) where
  toFun := ![0, 3, 1, 2, 4]
  invFun := ![0, 2, 3, 1, 4]
  left_inv := by decide
  right_inv := by decide

theorem perm14235_apply (i : Fin 5) : perm14235 i = ![0, 3, 1, 2, 4] i := by rfl

/-- The permutation `15234` on `Fin 5` (`![0, 4, 1, 2, 3]`). -/
def perm15234 : Perm (Fin 5) where
  toFun := ![0, 4, 1, 2, 3]
  invFun := ![0, 2, 3, 4, 1]
  left_inv := by decide
  right_inv := by decide

/-- The permutation `12534` on `Fin 5` (`![0, 1, 4, 2, 3]`). -/
def perm12534 : Perm (Fin 5) where
  toFun := ![0, 1, 4, 2, 3]
  invFun := ![0, 1, 3, 4, 2]
  left_inv := by decide
  right_inv := by decide

/-- The permutation `12354` on `Fin 5` (`![0, 1, 2, 4, 3]`). -/
def perm12354 : Perm (Fin 5) where
  toFun := ![0, 1, 2, 4, 3]
  invFun := ![0, 1, 2, 4, 3]
  left_inv := by decide
  right_inv := by decide

private lemma cBuild_perm_one_eq {u : Fin 4} {π : Perm (Fin 5)}
    (h0 : π 0 = 0) (h1 : π 1 = u.succ) (h2 : π 2 = (u.succAbove 0).succ)
    (h3 : π 3 = (u.succAbove 1).succ) (h4 : π 4 = (u.succAbove 2).succ) :
    π = cBuild u (1 : Perm (Fin 3)) := by
  ext i
  fin_cases i
  · exact congrArg Fin.val (h0.trans (cBuild_zero u 1).symm)
  · exact congrArg Fin.val (h1.trans (cBuild_one u 1).symm)
  · exact congrArg Fin.val (h2.trans (cBuild_succ_succ u 1 0).symm)
  · exact congrArg Fin.val (h3.trans (cBuild_succ_succ u 1 1).symm)
  · exact congrArg Fin.val (h4.trans (cBuild_succ_succ u 1 2).symm)

private lemma perm13245_eq_cBuild : perm13245 = cBuild 1 (1 : Perm (Fin 3)) :=
  cBuild_perm_one_eq rfl rfl rfl rfl rfl

private lemma perm14235_eq_cBuild : perm14235 = cBuild 2 (1 : Perm (Fin 3)) :=
  cBuild_perm_one_eq rfl rfl rfl rfl rfl

private lemma perm15234_eq_cBuild : perm15234 = cBuild 3 (1 : Perm (Fin 3)) :=
  cBuild_perm_one_eq rfl rfl rfl rfl rfl

private lemma perm_one_mem_flattenedPermsRuns_three :
    (1 : Perm (Fin 3)) ∈ flattenedPermsRuns 3 1 := by
  rw [mem_flattenedPermsRuns_iff]
  exact ⟨isFlattened_perm_one 3, by simp⟩

private lemma beyeneMantaciMap_cBuild_perm_one (u : Fin 4) (r : Fin 3)
    (hr : r = ⟨u.val - 1, by have := u.isLt; omega⟩) (hu : 0 < u.val) :
    beyeneMantaciMap (cBuild u (1 : Perm (Fin 3))) = bmBuild r u (1 : Perm (Fin 3)) := by
  dsimp only [beyeneMantaciMap, cBuild, bmBuild]
  rw [eraseAtPos_insertAtVal, insertAtVal_apply_self, eraseAtPos_insertAtVal]
  set S := Finset.univ.filter fun i : Fin 3 ↦ ((1 : Perm (Fin 3)) i).val < u.val
  have hr_mem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, by simp [hr]; omega⟩
  have hne : S.Nonempty := ⟨r, hr_mem⟩
  simp only [hne, ↓reduceDIte]
  have hmax : S.max' hne = r := le_antisymm
    (Finset.max'_le S hne r fun i hi ↦ by
      have hi_lt := (Finset.mem_filter.mp hi).2
      simp only [Equiv.Perm.coe_one, id_eq] at hi_lt
      rw [hr, Fin.le_def]; dsimp; omega)
    (Finset.le_max' S r hr_mem)
  rw [hmax]

/-- Evaluation `f(13245) = 15234` at `n = 5, k = 2`. -/
theorem beyeneMantaciMap_perm13245 : beyeneMantaciMap perm13245 = perm15234 := by
  rw [perm13245_eq_cBuild, beyeneMantaciMap_cBuild_perm_one 1 0 rfl (by decide)]
  ext i
  fin_cases i
  · exact congrArg Fin.val (bmBuild_bmEmb 0 1 1 0)
  · exact congrArg Fin.val (bmBuild_maxPos 0 1 1)
  · exact congrArg Fin.val (bmBuild_nextPos 0 1 1)
  · exact congrArg Fin.val (bmBuild_bmEmb 0 1 1 1)
  · exact congrArg Fin.val (bmBuild_bmEmb 0 1 1 2)

/-- Evaluation `f(14235) = 12534` at `n = 5, k = 2`. -/
theorem beyeneMantaciMap_perm14235 : beyeneMantaciMap perm14235 = perm12534 := by
  rw [perm14235_eq_cBuild, beyeneMantaciMap_cBuild_perm_one 2 1 rfl (by decide)]
  ext i
  fin_cases i
  · exact congrArg Fin.val (bmBuild_bmEmb 1 2 1 0)
  · exact congrArg Fin.val (bmBuild_bmEmb 1 2 1 1)
  · exact congrArg Fin.val (bmBuild_maxPos 1 2 1)
  · exact congrArg Fin.val (bmBuild_nextPos 1 2 1)
  · exact congrArg Fin.val (bmBuild_bmEmb 1 2 1 2)

/-- Evaluation `f(15234) = 12354` at `n = 5, k = 2`. -/
theorem beyeneMantaciMap_perm15234 : beyeneMantaciMap perm15234 = perm12354 := by
  rw [perm15234_eq_cBuild, beyeneMantaciMap_cBuild_perm_one 3 2 rfl (by decide)]
  ext i
  fin_cases i
  · exact congrArg Fin.val (bmBuild_bmEmb 2 3 1 0)
  · exact congrArg Fin.val (bmBuild_bmEmb 2 3 1 1)
  · exact congrArg Fin.val (bmBuild_bmEmb 2 3 1 2)
  · exact congrArg Fin.val (bmBuild_maxPos 2 3 1)
  · exact congrArg Fin.val (bmBuild_nextPos 2 3 1)

/-- Explicit enumeration `C_{5, 2} = {13245, 14235, 15234}`. -/
theorem cSet_five_two_eq : cSet 5 2 = {perm13245, perm14235, perm15234} := by
  have hm1 : perm13245 ∈ cSet 5 2 := perm13245_eq_cBuild ▸
    cBuild_mem_cSet (by decide) perm_one_mem_flattenedPermsRuns_three (by omega)
  have hm2 : perm14235 ∈ cSet 5 2 := perm14235_eq_cBuild ▸
    cBuild_mem_cSet (by decide) perm_one_mem_flattenedPermsRuns_three (by omega)
  have hm3 : perm15234 ∈ cSet 5 2 := perm15234_eq_cBuild ▸
    cBuild_mem_cSet (by decide) perm_one_mem_flattenedPermsRuns_three (by omega)
  have hsub : ({perm13245, perm14235, perm15234} : Finset (Perm (Fin 5))) ⊆ cSet 5 2 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hm1
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hm2
      · exact Finset.mem_singleton.mp hx ▸ hm3
  have hcard_rhs : ({perm13245, perm14235, perm15234} : Finset (Perm (Fin 5))).card = 3 := by
    decide
  have hcard_lhs : (cSet 5 2).card = 3 := by
    rw [card_cSet_eq (by omega) (by omega), flattenedCount_one_right (by omega)]
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- Explicit enumeration `L_{5, 2} = {12354, 12534, 15234}`. -/
theorem lSet_five_two_eq : lSet 5 2 = {perm12354, perm12534, perm15234} := by
  have hm1 : perm12354 ∈ lSet 5 2 := beyeneMantaciMap_perm15234 ▸
    beyeneMantaciMap_mem_lSet (by rw [cSet_five_two_eq]; simp)
  have hm2 : perm12534 ∈ lSet 5 2 := beyeneMantaciMap_perm14235 ▸
    beyeneMantaciMap_mem_lSet (by rw [cSet_five_two_eq]; simp)
  have hm3 : perm15234 ∈ lSet 5 2 := beyeneMantaciMap_perm13245 ▸
    beyeneMantaciMap_mem_lSet (by rw [cSet_five_two_eq]; simp)
  have hsub : ({perm12354, perm12534, perm15234} : Finset (Perm (Fin 5))) ⊆ lSet 5 2 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hm1
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hm2
      · exact Finset.mem_singleton.mp hx ▸ hm3
  have hcard_rhs : ({perm12354, perm12534, perm15234} : Finset (Perm (Fin 5))).card = 3 := by
    decide
  have hcard_lhs : (lSet 5 2).card = 3 := by
    rw [card_lSet_eq (by omega) (by omega), flattenedCount_one_right (by omega)]
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- Inverse evaluation `f⁻¹(12354) = 15234` at `n = 5, k = 2`. -/
theorem beyeneMantaciInv_perm12354 : beyeneMantaciInv perm12354 = perm15234 := by
  rw [← beyeneMantaciMap_perm15234]
  exact beyeneMantaciInv_beyeneMantaciMap (by rw [cSet_five_two_eq]; simp)

/-- Inverse evaluation `f⁻¹(12534) = 14235` at `n = 5, k = 2`. -/
theorem beyeneMantaciInv_perm12534 : beyeneMantaciInv perm12534 = perm14235 := by
  rw [← beyeneMantaciMap_perm14235]
  exact beyeneMantaciInv_beyeneMantaciMap (by rw [cSet_five_two_eq]; simp)

/-- Inverse evaluation `f⁻¹(15234) = 13245` at `n = 5, k = 2`. -/
theorem beyeneMantaciInv_perm15234 : beyeneMantaciInv perm15234 = perm13245 := by
  rw [← beyeneMantaciMap_perm13245]
  exact beyeneMantaciInv_beyeneMantaciMap (by rw [cSet_five_two_eq]; simp)

end Examples52

end Papers.arxiv_2007_03821
