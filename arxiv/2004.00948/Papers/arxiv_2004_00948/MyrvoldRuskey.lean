module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juvet K. Sadié, Leonel Moyou Metcheka, René
   Ndoundam, "Two high capacity text steganography schemes based on color coding",
   arXiv:2004.00948, https://arxiv.org/abs/2004.00948. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith

/-!
# Myrvold–Ruskey Permutation Ranking and Unranking (`arXiv:2004.00948`, Section 2.3)

This module formalizes the Myrvold–Ruskey linear-time permutation unranking and ranking algorithms
presented in Section 2.3 (`main.tex:135-166`) of Sadié, Moyou Metcheka, and Ndoundam
(`arXiv:2004.00948`), which underpin the permutation-based steganography scheme of Section 3.

## Main definitions

- `embedLast`, `restrictLast`: embedding `Equiv.Perm (Fin n)` into `Equiv.Perm (Fin (n + 1))`
  fixing `Fin.last n`, and its left/right inverse on permutations fixing `Fin.last n`.
- `myrvoldRuskeyUnrankLoop`, `myrvoldRuskeyUnrankWithKey`, `myrvoldRuskeyUnrank`: the exact
  swap-based unranking procedure of Section 2.3.1 (`main.tex:144-150`).
- `myrvoldRuskeyRank`, `myrvoldRuskeyRankLoop`: the recursive ranking function and the exact
  dual-array `(π, π⁻¹)` ranking loop of Section 2.3.2 (`main.tex:158-165`).
- `myrvoldRuskeyEquiv`: the resulting bijection `Equiv.Perm (Fin n) ≃ Fin (n !)`.

## Main results

- `myrvoldRuskeyUnrankWithKey_eq_mul`: starting `unrank` from an initial key permutation `key`
  satisfies `unrank(n, r, key) = key * unrank(n, r, 1)`.
- `myrvoldRuskeyRankStep_eq`: the dual-array swaps `swap(π[n-1], π[π⁻¹[n-1]])` and
  `swap(π⁻¹[s], π⁻¹[n-1])` in Section 2.3.2 preserve the inverse invariant and equal
  `Equiv.swap s (Fin.last n) * π`.
- `myrvoldRuskeyRankLoop_eq`: the literal dual-array loop computes `myrvoldRuskeyRank`.
- `myrvoldRuskeyRank_lt_factorial`: every permutation of `n` elements has rank in `[0, n! - 1]`.
- `myrvoldRuskeyRank_unrank`, `myrvoldRuskeyUnrank_rank`: mutual inverse bijection laws.
- `experiment1_unrank_961996`, `experiment1_unrank_1152457`: exact verification of the two
  worked permutations in Experimentation 1 (`main.tex:331, 348`).
-/

public section

namespace Papers.arxiv_2004_00948

open scoped Nat

section PermLastEmbedding

/-- Embed a permutation of `Fin n` into `Equiv.Perm (Fin (n + 1))` fixing `Fin.last n`. -/
@[expose]
def embedLast {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i ↦ (σ i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i ↦ (σ.symm i).castSucc)
  left_inv x := by
    refine Fin.lastCases ?_ ?_ x
    · simp
    · intro i
      simp
  right_inv x := by
    refine Fin.lastCases ?_ ?_ x
    · simp
    · intro i
      simp

/-- `embedLast σ` sends `i.castSucc` to `(σ i).castSucc`. -/
@[simp]
theorem embedLast_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    embedLast σ i.castSucc = (σ i).castSucc := by
  simp [embedLast]

/-- `embedLast σ` fixes `Fin.last n`. -/
@[simp]
theorem embedLast_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    embedLast σ (Fin.last n) = Fin.last n := by
  simp [embedLast]

/-- `embedLast` preserves the identity permutation. -/
@[simp]
theorem embedLast_one (n : ℕ) : embedLast (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x
  refine Fin.lastCases ?_ ?_ x <;> simp

/-- `embedLast` is a group homomorphism with respect to permutation composition. -/
theorem embedLast_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    embedLast (σ * τ) = embedLast σ * embedLast τ := by
  ext x
  refine Fin.lastCases ?_ ?_ x <;> simp

/-- `embedLast` sends `Equiv.swap a b` to `Equiv.swap a.castSucc b.castSucc`. -/
theorem embedLast_swap {n : ℕ} (a b : Fin n) :
    embedLast (Equiv.swap a b) = Equiv.swap a.castSucc b.castSucc := by
  ext x
  refine Fin.lastCases ?_ ?_ x
  · have ha : Fin.last n ≠ a.castSucc := (Fin.castSucc_ne_last a).symm
    have hb : Fin.last n ≠ b.castSucc := (Fin.castSucc_ne_last b).symm
    simp [Equiv.swap_apply_of_ne_of_ne ha hb]
  · intro i
    simp only [embedLast_castSucc]
    by_cases hia : i = a
    · subst hia
      simp
    · by_cases hib : i = b
      · subst hib
        simp
      · have hia' : i.castSucc ≠ a.castSucc := fun h ↦ hia (Fin.castSucc_injective n h)
        have hib' : i.castSucc ≠ b.castSucc := fun h ↦ hib (Fin.castSucc_injective n h)
        simp [Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_of_ne_of_ne hia' hib']

/-- Restrict a permutation `τ : Equiv.Perm (Fin (n + 1))` fixing `Fin.last n` to `Fin n`. -/
@[expose]
def restrictLast {n : ℕ} (τ : Equiv.Perm (Fin (n + 1)))
    (hlast : τ (Fin.last n) = Fin.last n) : Equiv.Perm (Fin n) where
  toFun i :=
    ⟨(τ i.castSucc).val, by
      have hne : τ i.castSucc ≠ Fin.last n := by
        intro h
        have hinj := τ.injective (h.trans hlast.symm)
        exact Fin.castSucc_ne_last i hinj
      exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (τ i.castSucc).isLt)
        (fun hv ↦ hne (Fin.ext hv))⟩
  invFun i :=
    ⟨(τ.symm i.castSucc).val, by
      have hsymm_last : τ.symm (Fin.last n) = Fin.last n := by
        simpa using congrArg τ.symm hlast.symm
      have hne : τ.symm i.castSucc ≠ Fin.last n := by
        intro h
        have hinj := τ.symm.injective (h.trans hsymm_last.symm)
        exact Fin.castSucc_ne_last i hinj
      exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (τ.symm i.castSucc).isLt)
        (fun hv ↦ hne (Fin.ext hv))⟩
  left_inv i := by
    ext
    dsimp only
    have hEq : (⟨(τ i.castSucc).val, by
      have hne : τ i.castSucc ≠ Fin.last n := by
        intro h
        exact Fin.castSucc_ne_last i (τ.injective (h.trans hlast.symm))
      exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (τ i.castSucc).isLt)
        (fun hv ↦ hne (Fin.ext hv))⟩ : Fin n).castSucc = τ i.castSucc :=
      Fin.ext rfl
    rw [hEq, Equiv.symm_apply_apply]
    rfl
  right_inv i := by
    ext
    dsimp only
    have hEq : (⟨(τ.symm i.castSucc).val, by
      have hsymm_last : τ.symm (Fin.last n) = Fin.last n := by
        simpa using congrArg τ.symm hlast.symm
      have hne : τ.symm i.castSucc ≠ Fin.last n := by
        intro h
        exact Fin.castSucc_ne_last i (τ.symm.injective (h.trans hsymm_last.symm))
      exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (τ.symm i.castSucc).isLt)
        (fun hv ↦ hne (Fin.ext hv))⟩ : Fin n).castSucc = τ.symm i.castSucc :=
      Fin.ext rfl
    rw [hEq, Equiv.apply_symm_apply]
    rfl

/-- Applying `restrictLast` followed by `embedLast` recovers `τ`. -/
@[simp]
theorem embedLast_restrictLast {n : ℕ} (τ : Equiv.Perm (Fin (n + 1)))
    (hlast : τ (Fin.last n) = Fin.last n) :
    embedLast (restrictLast τ hlast) = τ := by
  ext x
  refine Fin.lastCases ?_ ?_ x
  · simp [hlast]
  · intro i
    simp [restrictLast]

/-- Applying `embedLast` followed by `restrictLast` recovers `σ`. -/
@[simp]
theorem restrictLast_embedLast {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    restrictLast (embedLast σ) (embedLast_last σ) = σ := by
  ext i
  simp [restrictLast]

end PermLastEmbedding

section Unranking

/-- Swap-based loop of the Myrvold–Ruskey unranking procedure (`main.tex:144-150`):
at step `k + 1`, swaps entries `k` and `r % (k + 1)` of `π` and recurses with `(k, r / (k + 1))`. -/
@[expose]
def myrvoldRuskeyUnrankLoop {n : ℕ} :
    (k : ℕ) → k ≤ n → ℕ → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)
  | 0, _, _, π => π
  | k + 1, hk, r, π =>
    let i : Fin n := ⟨k, hk⟩
    let j : Fin n := ⟨r % (k + 1), Nat.lt_of_lt_of_le (Nat.mod_lt r (Nat.succ_pos k)) hk⟩
    myrvoldRuskeyUnrankLoop k (Nat.le_of_succ_le hk) (r / (k + 1)) (π * Equiv.swap i j)

/-- Myrvold–Ruskey unranking starting from an initial key permutation `key`
(`main.tex:144-150, 185`). -/
@[expose]
def myrvoldRuskeyUnrankWithKey (n r : ℕ) (key : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  myrvoldRuskeyUnrankLoop n le_rfl r key

/-- Myrvold–Ruskey unranking starting from the identity permutation (`main.tex:142-150`). -/
@[expose]
def myrvoldRuskeyUnrank (n r : ℕ) : Equiv.Perm (Fin n) :=
  myrvoldRuskeyUnrankWithKey n r 1

private theorem myrvoldRuskeyUnrankLoop_mul_left {n : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ n) (r : ℕ) (key π : Equiv.Perm (Fin n)),
      myrvoldRuskeyUnrankLoop k hk r (key * π) =
        key * myrvoldRuskeyUnrankLoop k hk r π
  | 0, _, _, _, _ => rfl
  | k + 1, hk, r, key, π => by
    simp only [myrvoldRuskeyUnrankLoop, mul_assoc]
    exact myrvoldRuskeyUnrankLoop_mul_left k (Nat.le_of_succ_le hk) (r / (k + 1)) key _

/-- Starting the Myrvold–Ruskey unranking procedure from an arbitrary key permutation `key`
composes `key` on the left with `myrvoldRuskeyUnrank n r`. -/
theorem myrvoldRuskeyUnrankWithKey_eq_mul (n r : ℕ) (key : Equiv.Perm (Fin n)) :
    myrvoldRuskeyUnrankWithKey n r key = key * myrvoldRuskeyUnrank n r := by
  simpa [myrvoldRuskeyUnrank, myrvoldRuskeyUnrankWithKey] using
    myrvoldRuskeyUnrankLoop_mul_left n le_rfl r key 1

private theorem embedLast_myrvoldRuskeyUnrankLoop {n : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ n) (r : ℕ) (π : Equiv.Perm (Fin n)),
      embedLast (myrvoldRuskeyUnrankLoop k hk r π) =
        myrvoldRuskeyUnrankLoop k (Nat.le_succ_of_le hk) r (embedLast π)
  | 0, _, _, _ => rfl
  | k + 1, hk, r, π => by
    simp only [myrvoldRuskeyUnrankLoop]
    rw [embedLast_myrvoldRuskeyUnrankLoop k (Nat.le_of_succ_le hk) (r / (k + 1)),
      embedLast_mul, embedLast_swap]
    rfl

/-- Exact one-step group-theoretic recursion for `myrvoldRuskeyUnrank`. -/
theorem myrvoldRuskeyUnrank_succ (n r : ℕ) :
    myrvoldRuskeyUnrank (n + 1) r =
      Equiv.swap (Fin.last n) ⟨r % (n + 1), Nat.mod_lt r (Nat.succ_pos n)⟩ *
        embedLast (myrvoldRuskeyUnrank n (r / (n + 1))) := by
  unfold myrvoldRuskeyUnrank myrvoldRuskeyUnrankWithKey
  simp only [myrvoldRuskeyUnrankLoop, one_mul]
  have h1 := myrvoldRuskeyUnrankLoop_mul_left n (Nat.le_succ n) (r / (n + 1))
    (Equiv.swap (Fin.last n) ⟨r % (n + 1), Nat.mod_lt r (Nat.succ_pos n)⟩) 1
  have h2 := embedLast_myrvoldRuskeyUnrankLoop n le_rfl (r / (n + 1)) 1
  rw [embedLast_one] at h2
  have hfin : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
  rw [hfin]
  simpa [h2] using h1

/-- At the last index `Fin.last n`, `myrvoldRuskeyUnrank (n + 1) r` equals `r % (n + 1)`. -/
@[simp]
theorem myrvoldRuskeyUnrank_succ_last (n r : ℕ) :
    myrvoldRuskeyUnrank (n + 1) r (Fin.last n) = ⟨r % (n + 1), Nat.mod_lt r (Nat.succ_pos n)⟩ := by
  rw [myrvoldRuskeyUnrank_succ]
  simp

end Unranking

section Ranking

/-- Verification of the dual-array swap step in Section 2.3.2 (`main.tex:161-163`):
setting `s := π (Fin.last n)`, swapping `π[n-1]` with `π[π⁻¹[n-1]]` yields
`τ = Equiv.swap s (Fin.last n) * π` (fixing `Fin.last n`), and swapping `π⁻¹[s]` with
`π⁻¹[n-1]` produces `τ⁻¹`. -/
theorem myrvoldRuskeyRankStep_eq {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    let s := π (Fin.last n)
    let τ := Equiv.swap s (Fin.last n) * π
    π * Equiv.swap (Fin.last n) (π⁻¹ (Fin.last n)) = τ ∧
    π⁻¹ * Equiv.swap s (Fin.last n) = τ⁻¹ ∧
    τ (Fin.last n) = Fin.last n := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have h := Equiv.swap_mul_eq_mul_swap π (π (Fin.last n)) (Fin.last n)
    have hinv : π⁻¹ (π (Fin.last n)) = Fin.last n := π.symm_apply_apply (Fin.last n)
    rw [hinv] at h
    exact h.symm
  · rw [mul_inv_rev, Equiv.swap_inv]
  · simp

/-- Myrvold–Ruskey ranking function on `Equiv.Perm (Fin n)` (`main.tex:158-165`). -/
@[expose]
def myrvoldRuskeyRank : (n : ℕ) → Equiv.Perm (Fin n) → ℕ
  | 0, _ => 0
  | n + 1, π =>
    let s := π (Fin.last n)
    let τ := Equiv.swap s (Fin.last n) * π
    have hlast : τ (Fin.last n) = Fin.last n := by simp [τ, s]
    s.val + (n + 1) * myrvoldRuskeyRank n (restrictLast τ hlast)

/-- Base case matching `if n = 1 then return(0)` in Section 2.3.2 (`main.tex:160`). -/
@[simp]
theorem myrvoldRuskeyRank_one (π : Equiv.Perm (Fin 1)) : myrvoldRuskeyRank 1 π = 0 := by
  simp [myrvoldRuskeyRank]

/-- Literal dual-array `(π, π⁻¹)` imperative loop from Section 2.3.2 (`main.tex:158-165`). -/
@[expose]
def myrvoldRuskeyRankLoop {n : ℕ} :
    (k : ℕ) → k ≤ n → Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℕ
  | 0, _, _, _ => 0
  | 1, _, _, _ => 0
  | k + 2, hk, π, inv =>
    let lastK : Fin n := ⟨k + 1, hk⟩
    let s := π lastK
    let π' := π * Equiv.swap lastK (inv lastK)
    let inv' := inv * Equiv.swap s lastK
    s.val + (k + 2) * myrvoldRuskeyRankLoop (k + 1) (Nat.le_of_succ_le hk) π' inv'

private theorem myrvoldRuskeyRankLoop_embedLast {n : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ n) (π : Equiv.Perm (Fin n)),
      myrvoldRuskeyRankLoop k (Nat.le_succ_of_le hk) (embedLast π) (embedLast π⁻¹) =
        myrvoldRuskeyRankLoop k hk π π⁻¹
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | k + 2, hk, π => by
    simp only [myrvoldRuskeyRankLoop]
    have hlast : (⟨k + 1, Nat.le_succ_of_le hk⟩ : Fin (n + 1)) = (⟨k + 1, hk⟩ : Fin n).castSucc :=
      rfl
    have hs : embedLast π (⟨k + 1, Nat.le_succ_of_le hk⟩ : Fin (n + 1)) =
        (π ⟨k + 1, hk⟩).castSucc := by
      rw [hlast, embedLast_castSucc]
    have hinv_last : embedLast π⁻¹ (⟨k + 1, Nat.le_succ_of_le hk⟩ : Fin (n + 1)) =
        (π⁻¹ ⟨k + 1, hk⟩).castSucc := by
      rw [hlast, embedLast_castSucc]
    have hπ' :
        embedLast π *
            Equiv.swap (⟨k + 1, Nat.le_succ_of_le hk⟩ : Fin (n + 1))
              (embedLast π⁻¹ ⟨k + 1, Nat.le_succ_of_le hk⟩) =
          embedLast (π * Equiv.swap ⟨k + 1, hk⟩ (π⁻¹ ⟨k + 1, hk⟩)) := by
      rw [hinv_last, hlast, embedLast_mul, embedLast_swap]
    have hinv_eq :
        π⁻¹ * Equiv.swap (π ⟨k + 1, hk⟩) ⟨k + 1, hk⟩ =
          (π * Equiv.swap ⟨k + 1, hk⟩ (π⁻¹ ⟨k + 1, hk⟩))⁻¹ := by
      have hstep : π * Equiv.swap (⟨k + 1, hk⟩ : Fin n) (π⁻¹ ⟨k + 1, hk⟩) =
          Equiv.swap (π ⟨k + 1, hk⟩) ⟨k + 1, hk⟩ * π := by
        have h := Equiv.swap_mul_eq_mul_swap π (π ⟨k + 1, hk⟩) ⟨k + 1, hk⟩
        have h' : π⁻¹ (π ⟨k + 1, hk⟩) = ⟨k + 1, hk⟩ := π.symm_apply_apply _
        rw [h'] at h
        exact h.symm
      rw [hstep, mul_inv_rev, Equiv.swap_inv]
    have hinv' :
        embedLast π⁻¹ *
            Equiv.swap (embedLast π ⟨k + 1, Nat.le_succ_of_le hk⟩)
              ⟨k + 1, Nat.le_succ_of_le hk⟩ =
          embedLast (π * Equiv.swap ⟨k + 1, hk⟩ (π⁻¹ ⟨k + 1, hk⟩))⁻¹ := by
      rw [hs, hlast, ← embedLast_swap, ← embedLast_mul, hinv_eq]
    rw [hπ', hinv', myrvoldRuskeyRankLoop_embedLast (k + 1) (Nat.le_of_succ_le hk), ← hinv_eq, hs]
    rfl

/-- The literal dual-array `(π, π⁻¹)` loop of Section 2.3.2 (`main.tex:158-165`) computes the exact
same integer as `myrvoldRuskeyRank`. -/
theorem myrvoldRuskeyRankLoop_eq (n : ℕ) (π : Equiv.Perm (Fin n)) :
    myrvoldRuskeyRankLoop n le_rfl π π⁻¹ = myrvoldRuskeyRank n π := by
  induction n with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => simp [myrvoldRuskeyRankLoop, myrvoldRuskeyRank]
    | succ k =>
      change (π (Fin.last (k + 1))).val +
          (k + 2) * myrvoldRuskeyRankLoop (k + 1) (Nat.le_succ (k + 1))
            (π * Equiv.swap (Fin.last (k + 1)) (π⁻¹ (Fin.last (k + 1))))
            (π⁻¹ * Equiv.swap (π (Fin.last (k + 1))) (Fin.last (k + 1))) =
        (π (Fin.last (k + 1))).val +
          (k + 2) * myrvoldRuskeyRank (k + 1)
            (restrictLast (Equiv.swap (π (Fin.last (k + 1))) (Fin.last (k + 1)) * π) (by simp))
      have hstep := myrvoldRuskeyRankStep_eq π
      rw [hstep.1, hstep.2.1]
      set τ := Equiv.swap (π (Fin.last (k + 1))) (Fin.last (k + 1)) * π
      have hlast : τ (Fin.last (k + 1)) = Fin.last (k + 1) := hstep.2.2
      set σ := restrictLast τ hlast
      have hτ : τ = embedLast σ := (embedLast_restrictLast τ hlast).symm
      have hτinv : τ⁻¹ = embedLast σ⁻¹ := by
        rw [hτ]
        ext x
        refine Fin.lastCases ?_ ?_ x
        · simp [embedLast]
        · intro i
          simp [embedLast]
      change (π (Fin.last (k + 1))).val +
          (k + 2) * myrvoldRuskeyRankLoop (k + 1) (Nat.le_succ (k + 1)) τ τ⁻¹ =
        (π (Fin.last (k + 1))).val + (k + 2) * myrvoldRuskeyRank (k + 1) σ
      rw [hτinv, hτ, myrvoldRuskeyRankLoop_embedLast (k + 1) le_rfl σ, ih σ]

end Ranking

section BijectionTheorems

/-- Every permutation of `Fin n` has Myrvold–Ruskey rank strictly less than `n !`
(`main.tex:139`). -/
theorem myrvoldRuskeyRank_lt_factorial (n : ℕ) (π : Equiv.Perm (Fin n)) :
    myrvoldRuskeyRank n π < n ! := by
  induction n with
  | zero => simp [myrvoldRuskeyRank]
  | succ n ih =>
    simp only [myrvoldRuskeyRank, Nat.factorial_succ]
    set s := π (Fin.last n)
    have hs : s.val < n + 1 := s.isLt
    set τ := Equiv.swap s (Fin.last n) * π
    have hrec := ih (restrictLast τ (by simp [τ, s]))
    have hle :
        myrvoldRuskeyRank n (restrictLast τ (by simp [τ, s])) + 1 ≤ n ! := hrec
    nlinarith

/-- Left inverse (`main.tex:139`): ranking the unranked permutation of rank `r < n !` recovers
`r`. -/
theorem myrvoldRuskeyRank_unrank (n : ℕ) :
    ∀ r, r < n ! → myrvoldRuskeyRank n (myrvoldRuskeyUnrank n r) = r := by
  induction n with
  | zero =>
    intro r hr
    simp only [Nat.factorial_zero] at hr
    have hr0 : r = 0 := by omega
    subst hr0
    rfl
  | succ n ih =>
    intro r hr
    simp only [myrvoldRuskeyRank]
    have hlast_val :
        myrvoldRuskeyUnrank (n + 1) r (Fin.last n) =
          ⟨r % (n + 1), Nat.mod_lt r (Nat.succ_pos n)⟩ :=
      myrvoldRuskeyUnrank_succ_last n r
    have hτ :
        Equiv.swap (myrvoldRuskeyUnrank (n + 1) r (Fin.last n)) (Fin.last n) *
            myrvoldRuskeyUnrank (n + 1) r =
          embedLast (myrvoldRuskeyUnrank n (r / (n + 1))) := by
      rw [hlast_val, myrvoldRuskeyUnrank_succ, Equiv.swap_comm, Equiv.swap_mul_self_mul]
    have hrest :
        restrictLast
            (Equiv.swap (myrvoldRuskeyUnrank (n + 1) r (Fin.last n)) (Fin.last n) *
              myrvoldRuskeyUnrank (n + 1) r)
            (by simp) =
          myrvoldRuskeyUnrank n (r / (n + 1)) := by
      ext i
      simp only [restrictLast, Equiv.coe_fn_mk]
      have h1 : (Equiv.swap (myrvoldRuskeyUnrank (n + 1) r (Fin.last n)) (Fin.last n) *
          myrvoldRuskeyUnrank (n + 1) r) i.castSucc =
          (myrvoldRuskeyUnrank n (r / (n + 1)) i).castSucc := by
        rw [hτ, embedLast_castSucc]
      exact congrArg Fin.val h1
    have hq_lt : r / (n + 1) < n ! := by
      rw [Nat.factorial_succ] at hr
      exact Nat.div_lt_of_lt_mul hr
    have hval : (myrvoldRuskeyUnrank (n + 1) r (Fin.last n)).val = r % (n + 1) :=
      congrArg Fin.val hlast_val
    rw [hrest, ih (r / (n + 1)) hq_lt, hval]
    exact Nat.mod_add_div r (n + 1)

/-- Right inverse (`main.tex:139`): unranking the rank of any permutation `π` recovers `π`. -/
theorem myrvoldRuskeyUnrank_rank (n : ℕ) (π : Equiv.Perm (Fin n)) :
    myrvoldRuskeyUnrank n (myrvoldRuskeyRank n π) = π := by
  induction n with
  | zero =>
    ext x
    exact Fin.elim0 x
  | succ n ih =>
    rw [myrvoldRuskeyUnrank_succ]
    simp only [myrvoldRuskeyRank]
    set s := π (Fin.last n)
    set τ := Equiv.swap s (Fin.last n) * π
    have hlast : τ (Fin.last n) = Fin.last n := by simp [τ, s]
    set q := myrvoldRuskeyRank n (restrictLast τ hlast)
    have hmod : (s.val + (n + 1) * q) % (n + 1) = s.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt]
    have hdiv : (s.val + (n + 1) * q) / (n + 1) = q := by
      rw [Nat.add_mul_div_left _ _ (Nat.succ_pos n), Nat.div_eq_of_lt s.isLt, Nat.zero_add]
    have hfin :
        (⟨(s.val + (n + 1) * q) % (n + 1),
          Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) = s :=
      Fin.ext hmod
    rw [hfin, hdiv, ih (restrictLast τ hlast), embedLast_restrictLast τ hlast]
    dsimp only [τ]
    rw [Equiv.swap_comm, Equiv.swap_mul_self_mul]

/-- The Myrvold–Ruskey bijection `Equiv.Perm (Fin n) ≃ Fin (n !)` (`main.tex:139`). -/
def myrvoldRuskeyEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃ Fin (n !) where
  toFun π := ⟨myrvoldRuskeyRank n π, myrvoldRuskeyRank_lt_factorial n π⟩
  invFun r := myrvoldRuskeyUnrank n r.val
  left_inv π := myrvoldRuskeyUnrank_rank n π
  right_inv r := Fin.ext (myrvoldRuskeyRank_unrank n r.val r.isLt)

/-- Keyed round-trip identity used by Scheme 1 (`main.tex:185, 210-211`): given any initial key
permutation `key` and rank `r < n !`, computing the relative permutation `key⁻¹ * unrank(n, r, key)`
and ranking recovers `r`. -/
theorem myrvoldRuskeyRank_key_relative (n r : ℕ) (key : Equiv.Perm (Fin n)) (hr : r < n !) :
    myrvoldRuskeyRank n (key⁻¹ * myrvoldRuskeyUnrankWithKey n r key) = r := by
  rw [myrvoldRuskeyUnrankWithKey_eq_mul, inv_mul_cancel_left]
  exact myrvoldRuskeyRank_unrank n r hr

end BijectionTheorems

section Experiment1Permutations

/-- Exact verification of Experimentation 1, block 1 (`main.tex:331`):
`unrank(10, 961996, id) = [3, 8, 5, 2, 1, 4, 9, 0, 7, 6]`. -/
theorem experiment1_unrank_961996 :
    (List.ofFn (myrvoldRuskeyUnrank 10 961996)).map Fin.val =
      [3, 8, 5, 2, 1, 4, 9, 0, 7, 6] := by
  decide

/-- Exact verification of Experimentation 1, block 2 (`main.tex:348`):
`unrank(10, 1152457, id) = [2, 9, 1, 6, 3, 8, 4, 5, 0, 7]`. -/
theorem experiment1_unrank_1152457 :
    (List.ofFn (myrvoldRuskeyUnrank 10 1152457)).map Fin.val =
      [2, 9, 1, 6, 3, 8, 4, 5, 0, 7] := by
  decide

/-- Round-trip rank verification on both worked permutations from Experimentation 1
(`main.tex:331, 348`). -/
theorem experiment1_rank_roundtrip :
    myrvoldRuskeyRank 10 (myrvoldRuskeyUnrank 10 961996) = 961996 ∧
    myrvoldRuskeyRank 10 (myrvoldRuskeyUnrank 10 1152457) = 1152457 := by
  refine ⟨myrvoldRuskeyRank_unrank 10 961996 (by decide),
    myrvoldRuskeyRank_unrank 10 1152457 (by decide)⟩

end Experiment1Permutations

end Papers.arxiv_2004_00948
