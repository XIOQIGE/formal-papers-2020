module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirko Horňák, "The achromatic number of
   $K_6\square K_q$ equals $2q+3$ if $q\ge41$ is odd", arXiv:2009.06955,
   https://arxiv.org/abs/2009.06955. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_06955.Defs

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Lower Bound for $\mathrm{achr}(K_6 \square K_q)$ (Proposition 4)

This module formalizes Section 2 (Proposition 4) of Mirko Horňák, *"The achromatic
number of $K_6\square K_q$ equals $2q+3$ if $q\ge41$ is odd"* (`arXiv:2009.06955`). For any odd
integer `q ≥ 7`, setting `s = (q - 3) / 2 ≥ 2`, an explicit `6 × (2s + 3)` proper complete
coloring matrix over `Fin 9 ⊕ (Fin 4 × Fin s)` witnesses `((2 * q + 3 : ℕ) : ℕ∞) ≤
achromaticNumber (completeGraph (Fin 6) □ completeGraph (Fin q))` under standard Lean axioms.

## Main declarations

- `lowerBoundMatrix`: the explicit `6 × (2 * s + 3)` coloring matrix over
  `Fin 9 ⊕ (Fin 4 × Fin s)` for `s ≥ 2`.
- `isProperCompleteMatrix_lowerBoundMatrix`: proof that `lowerBoundMatrix s hs` belongs to
  $\mathcal{M}(6, 2s + 3, C)$.
- `achromaticNumber_completeGraph_six_boxProd_ge`: Proposition 4, proving
  `((2 * q + 3 : ℕ) : ℕ∞) ≤ achromaticNumber (completeGraph (Fin 6) □ completeGraph (Fin q))`
  for odd `q ≥ 7`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2009.06955`), Section 2 (Proposition 4, lines 139–164):
- Matrix construction (`lines 147–155`): `lowerBoundMatrix`.
- Proof that $M \in \mathcal{M}(6, q, C)$ (`lines 157–161`):
  `isProperCompleteMatrix_lowerBoundMatrix`.
- Conclusion $\mathrm{achr}(K_6 \square K_q) \ge 2q + 3$ (`line 163`):
  `achromaticNumber_completeGraph_six_boxProd_ge`.
-/

public section

namespace Papers.arxiv_2009_06955

open SimpleGraph Finset

/-! ### 1. Cyclic Shift and Block Entries of the Lower-Bound Matrix -/

section Construction

/-- Cyclic predecessor `(k - 1) mod s` on `Fin s` (used for the shifted rows `x_s, x_1, ...`). -/
private def shiftPred (s : ℕ) (hs : 2 ≤ s) (k : Fin s) : Fin s :=
  ⟨(k.1 + s - 1) % s, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) hs)⟩

/-- Cyclic successor `(k + 1) mod s` on `Fin s`, right-inverse to `shiftPred`. -/
private def shiftSucc (s : ℕ) (hs : 2 ≤ s) (k : Fin s) : Fin s :=
  ⟨(k.1 + 1) % s, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) hs)⟩

private lemma shiftPred_val (s : ℕ) (hs : 2 ≤ s) (k : Fin s) :
    (shiftPred s hs k).1 = if k.1 = 0 then s - 1 else k.1 - 1 := by
  have hklt : k.1 < s := k.2
  split_ifs with hk
  · simp [shiftPred, hk, Nat.mod_eq_of_lt (by omega : s - 1 < s)]
  · have hsum : k.1 + s - 1 = (k.1 - 1) + s := by omega
    change (k.1 + s - 1) % s = k.1 - 1
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma shiftPred_injective (s : ℕ) (hs : 2 ≤ s) :
    Function.Injective (shiftPred s hs) := by
  intro k₁ k₂ h
  have hval := congrArg Fin.val h
  rw [shiftPred_val, shiftPred_val] at hval
  have hk₁ : k₁.1 < s := k₁.2
  have hk₂ : k₂.1 < s := k₂.2
  apply Fin.ext
  split_ifs at hval <;> omega

private lemma shiftPred_ne_self (s : ℕ) (hs : 2 ≤ s) (k : Fin s) :
    shiftPred s hs k ≠ k := by
  intro h
  have hval := congrArg Fin.val h
  rw [shiftPred_val] at hval
  have hk : k.1 < s := k.2
  split_ifs at hval <;> omega

private lemma shiftPred_shiftSucc (s : ℕ) (hs : 2 ≤ s) (k : Fin s) :
    shiftPred s hs (shiftSucc s hs k) = k := by
  apply Fin.ext
  rw [shiftPred_val]
  have hk : k.1 < s := k.2
  have hval : (shiftSucc s hs k).1 = (k.1 + 1) % s := rfl
  rw [hval]
  by_cases htop : k.1 + 1 = s
  · have hmod : (k.1 + 1) % s = 0 := by rw [htop, Nat.mod_self]
    rw [hmod]
    simp only [ite_true]
    omega
  · have hmod : (k.1 + 1) % s = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
    simp [hmod]

/-- First three columns of the lower-bound matrix (colors `1..9` encoded in `Fin 9`). -/
private def blockOneEntry : Fin 6 → Fin 3 → Fin 9
  | 0, 0 => 0
  | 0, 1 => 1
  | 0, 2 => 2
  | 1, 0 => 3
  | 1, 1 => 4
  | 1, 2 => 5
  | 2, 0 => 6
  | 2, 1 => 7
  | 2, 2 => 8
  | 3, 0 => 2
  | 3, 1 => 0
  | 3, 2 => 1
  | 4, 0 => 4
  | 4, 1 => 5
  | 4, 2 => 3
  | 5, 0 => 7
  | 5, 1 => 8
  | 5, 2 => 6

/-- Middle `s` columns `3 + k` (`0 ≤ k < s`), encoding `x, y, z, t` as `0, 1, 2, 3 : Fin 4`. -/
private def blockTwoEntry (s : ℕ) (hs : 2 ≤ s) (i : Fin 6) (k : Fin s) : Fin 4 × Fin s :=
  match i with
  | 0 => (0, k)
  | 1 => (0, shiftPred s hs k)
  | 2 => (3, k)
  | 3 => (2, k)
  | 4 => (3, shiftPred s hs k)
  | 5 => (1, k)

/-- Final `s` columns `s + 3 + k` (`0 ≤ k < s`), encoding `x, y, z, t` as `0, 1, 2, 3 : Fin 4`. -/
private def blockThreeEntry (s : ℕ) (hs : 2 ≤ s) (i : Fin 6) (k : Fin s) : Fin 4 × Fin s :=
  match i with
  | 0 => (1, k)
  | 1 => (2, k)
  | 2 => (0, k)
  | 3 => (3, k)
  | 4 => (1, shiftPred s hs k)
  | 5 => (2, shiftPred s hs k)

/-- The explicit `6 × (2s + 3)` proper complete coloring matrix used in Proposition 4
(`\label{lb}`), over the `(4s + 9)`-element palette `Fin 9 ⊕ (Fin 4 × Fin s)` for `s ≥ 2`. -/
def lowerBoundMatrix (s : ℕ) (hs : 2 ≤ s) :
    Matrix (Fin 6) (Fin (2 * s + 3)) (Fin 9 ⊕ (Fin 4 × Fin s)) :=
  fun i j ↦
    if hj3 : j.1 < 3 then
      Sum.inl (blockOneEntry i ⟨j.1, hj3⟩)
    else if hjs : j.1 < s + 3 then
      Sum.inr (blockTwoEntry s hs i ⟨j.1 - 3, by omega⟩)
    else
      Sum.inr (blockThreeEntry s hs i ⟨j.1 - (s + 3), by have := j.2; omega⟩)

private lemma lowerBoundMatrix_lt_three (s : ℕ) (hs : 2 ≤ s) (i : Fin 6)
    {j : Fin (2 * s + 3)} (hj : j.1 < 3) :
    lowerBoundMatrix s hs i j = Sum.inl (blockOneEntry i ⟨j.1, hj⟩) := by
  simp [lowerBoundMatrix, hj]

private lemma lowerBoundMatrix_mid (s : ℕ) (hs : 2 ≤ s) (i : Fin 6)
    {j : Fin (2 * s + 3)} (hj1 : 3 ≤ j.1) (hj2 : j.1 < s + 3) :
    lowerBoundMatrix s hs i j = Sum.inr (blockTwoEntry s hs i ⟨j.1 - 3, by omega⟩) := by
  have hjnot : ¬ j.1 < 3 := by omega
  simp [lowerBoundMatrix, hjnot, hj2]

private lemma lowerBoundMatrix_hi (s : ℕ) (hs : 2 ≤ s) (i : Fin 6)
    {j : Fin (2 * s + 3)} (hj : s + 3 ≤ j.1) :
    lowerBoundMatrix s hs i j =
      Sum.inr (blockThreeEntry s hs i ⟨j.1 - (s + 3), by have := j.2; omega⟩) := by
  have hj1 : ¬ j.1 < 3 := by omega
  have hj2 : ¬ j.1 < s + 3 := by omega
  simp [lowerBoundMatrix, hj1, hj2]

private lemma lowerBoundMatrix_mid_col (s : ℕ) (hs : 2 ≤ s) (i : Fin 6) (k : Fin s) :
    lowerBoundMatrix s hs i ⟨3 + k.1, by have := k.2; omega⟩ =
      Sum.inr (blockTwoEntry s hs i k) := by
  have hk : k.1 < s := k.2
  rw [lowerBoundMatrix_mid s hs i (by dsimp; omega) (by dsimp; omega)]
  congr 2
  ext
  simp

private lemma lowerBoundMatrix_hi_col (s : ℕ) (hs : 2 ≤ s) (i : Fin 6) (k : Fin s) :
    lowerBoundMatrix s hs i ⟨s + 3 + k.1, by have := k.2; omega⟩ =
      Sum.inr (blockThreeEntry s hs i k) := by
  have hk : k.1 < s := k.2
  rw [lowerBoundMatrix_hi s hs i (by dsimp; omega)]
  congr 2
  ext
  simp

end Construction

/-! ### 2. Verification of Row/Column Injectivity and Pairwise Goodness -/

section Verification

private lemma blockOneEntry_row_injective (i : Fin 6) :
    Function.Injective (fun c : Fin 3 ↦ blockOneEntry i c) := by
  intro c₁ c₂ h
  fin_cases i <;> fin_cases c₁ <;> fin_cases c₂ <;> simp_all [blockOneEntry]

private lemma blockOneEntry_col_injective (c : Fin 3) :
    Function.Injective (fun i : Fin 6 ↦ blockOneEntry i c) := by
  intro i₁ i₂ h
  fin_cases c <;> fin_cases i₁ <;> fin_cases i₂ <;> simp_all [blockOneEntry]

private lemma blockTwoEntry_fst_ne_blockThreeEntry_fst (s : ℕ) (hs : 2 ≤ s) (i : Fin 6)
    (k₁ k₂ : Fin s) :
    (blockTwoEntry s hs i k₁).1 ≠ (blockThreeEntry s hs i k₂).1 := by
  fin_cases i <;> simp [blockTwoEntry, blockThreeEntry]

private lemma blockTwoEntry_row_injective (s : ℕ) (hs : 2 ≤ s) (i : Fin 6) :
    Function.Injective (fun k : Fin s ↦ blockTwoEntry s hs i k) := by
  intro k₁ k₂ h
  fin_cases i
  · exact (Prod.mk.inj h).2
  · exact shiftPred_injective s hs (Prod.mk.inj h).2
  · exact (Prod.mk.inj h).2
  · exact (Prod.mk.inj h).2
  · exact shiftPred_injective s hs (Prod.mk.inj h).2
  · exact (Prod.mk.inj h).2

private lemma blockThreeEntry_row_injective (s : ℕ) (hs : 2 ≤ s) (i : Fin 6) :
    Function.Injective (fun k : Fin s ↦ blockThreeEntry s hs i k) := by
  intro k₁ k₂ h
  fin_cases i
  · exact (Prod.mk.inj h).2
  · exact (Prod.mk.inj h).2
  · exact (Prod.mk.inj h).2
  · exact (Prod.mk.inj h).2
  · exact shiftPred_injective s hs (Prod.mk.inj h).2
  · exact shiftPred_injective s hs (Prod.mk.inj h).2

private lemma blockTwoEntry_col_injective (s : ℕ) (hs : 2 ≤ s) (k : Fin s) :
    Function.Injective (fun i : Fin 6 ↦ blockTwoEntry s hs i k) := by
  intro i₁ i₂ h
  fin_cases i₁ <;> fin_cases i₂ <;> simp only [blockTwoEntry] at h
  all_goals
    first
    | rfl
    | exact absurd (Prod.mk.inj h).1 (by decide)
    | exact absurd (Prod.mk.inj h).2 (shiftPred_ne_self s hs k)
    | exact absurd (Prod.mk.inj h).2 (shiftPred_ne_self s hs k).symm

private lemma blockThreeEntry_col_injective (s : ℕ) (hs : 2 ≤ s) (k : Fin s) :
    Function.Injective (fun i : Fin 6 ↦ blockThreeEntry s hs i k) := by
  intro i₁ i₂ h
  fin_cases i₁ <;> fin_cases i₂ <;> simp only [blockThreeEntry] at h
  all_goals
    first
    | rfl
    | exact absurd (Prod.mk.inj h).1 (by decide)
    | exact absurd (Prod.mk.inj h).2 (shiftPred_ne_self s hs k)
    | exact absurd (Prod.mk.inj h).2 (shiftPred_ne_self s hs k).symm

private lemma lowerBoundMatrix_row_injective (s : ℕ) (hs : 2 ≤ s) (i : Fin 6) :
    Function.Injective (fun j ↦ lowerBoundMatrix s hs i j) := by
  intro j₁ j₂ h
  dsimp only at h
  by_cases hj₁3 : j₁.1 < 3 <;> by_cases hj₂3 : j₂.1 < 3
  · rw [lowerBoundMatrix_lt_three s hs i hj₁3, lowerBoundMatrix_lt_three s hs i hj₂3] at h
    have hc : (⟨j₁.1, hj₁3⟩ : Fin 3) = ⟨j₂.1, hj₂3⟩ :=
      blockOneEntry_row_injective i (Sum.inl.inj h)
    exact Fin.ext (congrArg (fun x : Fin 3 ↦ x.1) hc)
  · rw [lowerBoundMatrix_lt_three s hs i hj₁3] at h
    by_cases hj₂s : j₂.1 < s + 3
    · rw [lowerBoundMatrix_mid s hs i (by omega) hj₂s] at h
      exact absurd h (by simp)
    · rw [lowerBoundMatrix_hi s hs i (by omega)] at h
      exact absurd h (by simp)
  · rw [lowerBoundMatrix_lt_three s hs i hj₂3] at h
    by_cases hj₁s : j₁.1 < s + 3
    · rw [lowerBoundMatrix_mid s hs i (by omega) hj₁s] at h
      exact absurd h (by simp)
    · rw [lowerBoundMatrix_hi s hs i (by omega)] at h
      exact absurd h (by simp)
  · by_cases hj₁s : j₁.1 < s + 3 <;> by_cases hj₂s : j₂.1 < s + 3
    · rw [lowerBoundMatrix_mid s hs i (by omega) hj₁s,
        lowerBoundMatrix_mid s hs i (by omega) hj₂s] at h
      have hk := congrArg Fin.val (blockTwoEntry_row_injective s hs i (Sum.inr.inj h))
      dsimp only at hk
      exact Fin.ext (by omega)
    · rw [lowerBoundMatrix_mid s hs i (by omega) hj₁s,
        lowerBoundMatrix_hi s hs i (by omega)] at h
      exact absurd (congrArg Prod.fst (Sum.inr.inj h))
        (blockTwoEntry_fst_ne_blockThreeEntry_fst s hs i _ _)
    · rw [lowerBoundMatrix_hi s hs i (by omega),
        lowerBoundMatrix_mid s hs i (by omega) hj₂s] at h
      exact absurd (congrArg Prod.fst (Sum.inr.inj h)).symm
        (blockTwoEntry_fst_ne_blockThreeEntry_fst s hs i _ _)
    · rw [lowerBoundMatrix_hi s hs i (by omega),
        lowerBoundMatrix_hi s hs i (by omega)] at h
      have hk := congrArg Fin.val (blockThreeEntry_row_injective s hs i (Sum.inr.inj h))
      dsimp only at hk
      exact Fin.ext (by omega)

private lemma lowerBoundMatrix_col_injective (s : ℕ) (hs : 2 ≤ s) (j : Fin (2 * s + 3)) :
    Function.Injective (fun i ↦ lowerBoundMatrix s hs i j) := by
  intro i₁ i₂ h
  dsimp only at h
  by_cases hj3 : j.1 < 3
  · rw [lowerBoundMatrix_lt_three s hs i₁ hj3, lowerBoundMatrix_lt_three s hs i₂ hj3] at h
    exact blockOneEntry_col_injective ⟨j.1, hj3⟩ (Sum.inl.inj h)
  · by_cases hjs : j.1 < s + 3
    · rw [lowerBoundMatrix_mid s hs i₁ (by omega) hjs,
        lowerBoundMatrix_mid s hs i₂ (by omega) hjs] at h
      exact blockTwoEntry_col_injective s hs ⟨j.1 - 3, by omega⟩ (Sum.inr.inj h)
    · rw [lowerBoundMatrix_hi s hs i₁ (by omega),
        lowerBoundMatrix_hi s hs i₂ (by omega)] at h
      exact blockThreeEntry_col_injective s hs
        ⟨j.1 - (s + 3), by have := j.2; omega⟩ (Sum.inr.inj h)

/-- Row-set pattern `R(γ) ⊆ Fin 6` depending only on the class of `γ` in `Fin 9 ⊕ Fin 4`. -/
private def rowPattern : Fin 9 ⊕ Fin 4 → Finset (Fin 6)
  | Sum.inl 0 | Sum.inl 1 | Sum.inl 2 => {0, 3}
  | Sum.inl 3 | Sum.inl 4 | Sum.inl 5 => {1, 4}
  | Sum.inl 6 | Sum.inl 7 | Sum.inl 8 => {2, 5}
  | Sum.inr 0 => {0, 1, 2}
  | Sum.inr 1 => {0, 4, 5}
  | Sum.inr 2 => {1, 3, 5}
  | Sum.inr 3 => {2, 3, 4}

/-- Column index in `{0, 1, 2}` where `a : Fin 9` appears in row `i : Fin 6`, when
`i ∈ rowPattern (Sum.inl a)`. -/
private def blockOneCol (a : Fin 9) (i : Fin 6) : Fin 3 :=
  match a, i with
  | 0, 0 => 0 | 0, 3 => 1
  | 1, 0 => 1 | 1, 3 => 2
  | 2, 0 => 2 | 2, 3 => 0
  | 3, 1 => 0 | 3, 4 => 2
  | 4, 1 => 1 | 4, 4 => 0
  | 5, 1 => 2 | 5, 4 => 1
  | 6, 2 => 0 | 6, 5 => 2
  | 7, 2 => 1 | 7, 5 => 0
  | 8, 2 => 2 | 8, 5 => 1
  | _, _ => 0

private lemma blockOneEntry_blockOneCol {a : Fin 9} {i : Fin 6}
    (hi : i ∈ rowPattern (Sum.inl a)) :
    blockOneEntry i (blockOneCol a i) = a := by
  fin_cases a <;> fin_cases i <;> simp_all [rowPattern, blockOneCol, blockOneEntry]

private lemma mem_rowPattern_blockOneEntry (i : Fin 6) (c : Fin 3) :
    i ∈ rowPattern (Sum.inl (blockOneEntry i c)) := by
  fin_cases i <;> fin_cases c <;> decide

private lemma rowSet_lowerBoundMatrix (s : ℕ) (hs : 2 ≤ s) (γ : Fin 9 ⊕ (Fin 4 × Fin s)) :
    rowSet (lowerBoundMatrix s hs) γ = rowPattern (Sum.map id Prod.fst γ) := by
  ext i
  rw [mem_rowSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj⟩
    by_cases hj3 : j.1 < 3
    · rw [lowerBoundMatrix_lt_three s hs i hj3] at hj
      rw [← hj]
      exact mem_rowPattern_blockOneEntry i ⟨j.1, hj3⟩
    · by_cases hjs : j.1 < s + 3
      · rw [lowerBoundMatrix_mid s hs i (by omega) hjs] at hj
        rw [← hj]
        fin_cases i <;> simp [blockTwoEntry, rowPattern]
      · rw [lowerBoundMatrix_hi s hs i (by omega)] at hj
        rw [← hj]
        fin_cases i <;> simp [blockThreeEntry, rowPattern]
  · intro hi
    rcases γ with a | ⟨t, k⟩
    · have hcol := blockOneEntry_blockOneCol hi
      refine ⟨⟨(blockOneCol a i).1, by have := (blockOneCol a i).2; omega⟩, ?_⟩
      rw [lowerBoundMatrix_lt_three s hs i (blockOneCol a i).2]
      exact congrArg Sum.inl hcol
    · fin_cases t <;> fin_cases i <;> dsimp only at hi ⊢ <;>
        try (simp [rowPattern] at hi; done)
      · exact ⟨⟨3 + k.1, by have := k.2; omega⟩,
          by simp [lowerBoundMatrix_mid_col, blockTwoEntry]⟩
      · exact ⟨⟨3 + (shiftSucc s hs k).1, by have := (shiftSucc s hs k).2; omega⟩,
          by simp [lowerBoundMatrix_mid_col, blockTwoEntry, shiftPred_shiftSucc]⟩
      · exact ⟨⟨s + 3 + k.1, by have := k.2; omega⟩,
          by simp [lowerBoundMatrix_hi_col, blockThreeEntry]⟩
      · exact ⟨⟨s + 3 + k.1, by have := k.2; omega⟩,
          by simp [lowerBoundMatrix_hi_col, blockThreeEntry]⟩
      · exact ⟨⟨s + 3 + (shiftSucc s hs k).1, by have := (shiftSucc s hs k).2; omega⟩,
          by simp [lowerBoundMatrix_hi_col, blockThreeEntry, shiftPred_shiftSucc]⟩
      · exact ⟨⟨3 + k.1, by have := k.2; omega⟩,
          by simp [lowerBoundMatrix_mid_col, blockTwoEntry]⟩
      · exact ⟨⟨s + 3 + k.1, by have := k.2; omega⟩,
          by simp [lowerBoundMatrix_hi_col, blockThreeEntry]⟩
      · exact ⟨⟨3 + k.1, by have := k.2; omega⟩,
          by simp [lowerBoundMatrix_mid_col, blockTwoEntry]⟩
      · exact ⟨⟨s + 3 + (shiftSucc s hs k).1, by have := (shiftSucc s hs k).2; omega⟩,
          by simp [lowerBoundMatrix_hi_col, blockThreeEntry, shiftPred_shiftSucc]⟩
      · exact ⟨⟨3 + k.1, by have := k.2; omega⟩,
          by simp [lowerBoundMatrix_mid_col, blockTwoEntry]⟩
      · exact ⟨⟨s + 3 + k.1, by have := k.2; omega⟩,
          by simp [lowerBoundMatrix_hi_col, blockThreeEntry]⟩
      · exact ⟨⟨3 + (shiftSucc s hs k).1, by have := (shiftSucc s hs k).2; omega⟩,
          by simp [lowerBoundMatrix_mid_col, blockTwoEntry, shiftPred_shiftSucc]⟩

private lemma blockOne_forall_col :
    ∀ a b : Fin 9, ∃ (c : Fin 3) (i₁ i₂ : Fin 6),
      blockOneEntry i₁ c = a ∧ blockOneEntry i₂ c = b := by
  decide

private lemma rowPattern_inter_inr_nonempty :
    ∀ (p : Fin 9 ⊕ Fin 4) (t : Fin 4),
      (rowPattern p ∩ rowPattern (Sum.inr t)).Nonempty := by
  decide

private lemma isRowBased_inr_right (s : ℕ) (hs : 2 ≤ s) (α : Fin 9 ⊕ (Fin 4 × Fin s))
    (t : Fin 4) (k : Fin s) :
    IsRowBased (lowerBoundMatrix s hs) α (Sum.inr (t, k)) := by
  obtain ⟨i, hi⟩ := rowPattern_inter_inr_nonempty (Sum.map id Prod.fst α) t
  rw [mem_inter] at hi
  have h₁ : i ∈ rowSet (lowerBoundMatrix s hs) α := by
    rw [rowSet_lowerBoundMatrix s hs α]
    exact hi.1
  have h₂ : i ∈ rowSet (lowerBoundMatrix s hs) (Sum.inr (t, k)) := by
    rw [rowSet_lowerBoundMatrix s hs (Sum.inr (t, k))]
    exact hi.2
  obtain ⟨j₁, hj₁⟩ := mem_rowSet_iff.mp h₁
  obtain ⟨j₂, hj₂⟩ := mem_rowSet_iff.mp h₂
  exact ⟨i, j₁, j₂, hj₁, hj₂⟩

/-- The matrix `lowerBoundMatrix s hs` is a proper complete coloring matrix in
$\mathcal{M}(6, 2s + 3, C)$ for every `s ≥ 2`. -/
theorem isProperCompleteMatrix_lowerBoundMatrix (s : ℕ) (hs : 2 ≤ s) :
    IsProperCompleteMatrix (lowerBoundMatrix s hs) := by
  refine ⟨lowerBoundMatrix_row_injective s hs, lowerBoundMatrix_col_injective s hs, ?_⟩
  intro α β _
  rcases β with b | ⟨t, k⟩
  · rcases α with a | ⟨t, k⟩
    · obtain ⟨c, i₁, i₂, hi₁, hi₂⟩ := blockOne_forall_col a b
      refine Or.inr ⟨⟨c.1, by have := c.2; omega⟩, i₁, i₂, ?_, ?_⟩
      · rw [lowerBoundMatrix_lt_three s hs i₁ c.2]
        exact congrArg Sum.inl hi₁
      · rw [lowerBoundMatrix_lt_three s hs i₂ c.2]
        exact congrArg Sum.inl hi₂
    · exact Or.inl (IsRowBased.symm (isRowBased_inr_right s hs (Sum.inl b) t k))
  · exact Or.inl (isRowBased_inr_right s hs α t k)

end Verification

/-! ### 3. Proposition 4 (`\label{lb}`) -/

section Proposition4

/-- Proposition 4: For every odd integer `q ≥ 7`,
`((2 * q + 3 : ℕ) : ℕ∞) ≤ achromaticNumber (completeGraph (Fin 6) □ completeGraph (Fin q))`. -/
theorem achromaticNumber_completeGraph_six_boxProd_ge {q : ℕ} (hq : 7 ≤ q) (hq_odd : Odd q) :
    ((2 * q + 3 : ℕ) : ℕ∞) ≤
      achromaticNumber (completeGraph (Fin 6) □ completeGraph (Fin q)) := by
  let s : ℕ := (q - 3) / 2
  have hq_mod : q % 2 = 1 := Nat.odd_iff.mp hq_odd
  have hs : 2 ≤ s := by omega
  have hq_eq : 2 * s + 3 = q := by omega
  have hcol_eq : 9 + 4 * s = 2 * q + 3 := by omega
  let eC : Fin 9 ⊕ (Fin 4 × Fin s) ≃ Fin (2 * q + 3) :=
    (((Equiv.refl (Fin 9)).sumCongr finProdFinEquiv).trans finSumFinEquiv).trans
      (finCongr hcol_eq)
  let eQ : Fin q ≃ Fin (2 * s + 3) := finCongr hq_eq.symm
  let M₀ : Matrix (Fin 6) (Fin (2 * s + 3)) (Fin (2 * q + 3)) :=
    mapMatrix (lowerBoundMatrix s hs) eC
  have hM₀ : IsProperCompleteMatrix M₀ :=
    (isProperCompleteMatrix_lowerBoundMatrix s hs).map eC
  let M : Matrix (Fin 6) (Fin q) (Fin (2 * q + 3)) := fun i j ↦ M₀ i (eQ j)
  have hM : IsProperCompleteMatrix M := by
    refine ⟨fun i j₁ j₂ h ↦ eQ.injective (hM₀.row_injective i h),
      fun j i₁ i₂ h ↦ hM₀.col_injective (eQ j) h, fun α β hab ↦ ?_⟩
    rcases hM₀.good_pair hab with ⟨i, j₁, j₂, h₁, h₂⟩ | ⟨j, i₁, i₂, h₁, h₂⟩
    · exact Or.inl ⟨i, eQ.symm j₁, eQ.symm j₂, by simpa [M] using h₁, by simpa [M] using h₂⟩
    · exact Or.inr ⟨eQ.symm j, i₁, i₂, by simpa [M] using h₁, by simpa [M] using h₂⟩
  have hcc : CompleteColorable (completeGraph (Fin 6) □ completeGraph (Fin q)) (2 * q + 3) :=
    (completeColorable_boxProd_iff_nonempty (by decide : 0 < 6) (by omega : 0 < q)).mpr ⟨⟨M, hM⟩⟩
  exact hcc.le_achromaticNumber

end Proposition4

end Papers.arxiv_2009_06955
