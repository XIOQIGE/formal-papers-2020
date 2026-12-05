module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavle Vuksanovic, A. J. Hildebrand, "On
   cyclic and nontransitive probabilities", arXiv:2012.05198v3, https://arxiv.org/abs/2012.05198v3,
   DOI: https://doi.org/10.2140/involve.2021.14.327. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AlternatingPerm.Basic
public import Mathlib.NumberTheory.ZetaValues

import PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Alternating Permutations and André's Asymptotic Upper Bound

Formalization of André's recurrence, generating-function and series identities, and the asymptotic
upper bound $A_n / n! \le 3 (2 / \pi)^{n+1}$ ($n \ge 1$) for the Euler zigzag numbers
`Nat.eulerZigzag n` counting up-down alternating permutations `Equiv.Perm.IsUpDown`
(`arXiv:2012.05198v3`).

## Main declarations

* `two_mul_eulerZigzag_succ`: André's recurrence
  $2 A_{n+1} = \sum_{k=0}^{n} \binom{n}{k} A_k A_{n-k}$ for $n \ge 1$.
* `eulerZigzag_odd_eq_bernoulli`, `eulerZigzag_even_eq_bernoulliFun`:
  Bernoulli and Bernoulli-polynomial identities for $A_{2m-1} / (2m-1)!$ and $A_{2m} / (2m)!$.
* `andre_series_even`, `andre_series_odd`: André's series identities expressing $A_{2m} / (2m)!$
  and $A_{2m-1} / (2m-1)!$ via $\sum_{k=0}^\infty (-1)^k / (2k+1)^{2m+1}$ and
  $\sum_{k=0}^\infty 1 / (2k+1)^{2m}$.
* `eulerZigzag_div_factorial_le`: Lemma 4.5 (`lem:An-bound`), showing
  $A_n / n! \le 3 (2 / \pi)^{n+1}$ for all $n \ge 1$.

## Source correspondence

* `Equiv.Perm.IsUpDown`, `Nat.eulerZigzag`: Section 4
  (`cyclic-triples-final3.tex`, lines 1310–1314).
* `andre_series_even`, `andre_series_odd`: equations `eq:An-bound-even` and `eq:An-bound-odd`.
* `eulerZigzag_div_factorial_le`: Lemma 4.5 (`lem:An-bound`, `eq:An-bound`).
-/

@[expose] public section

namespace Papers.arxiv_2012_05198

open Finset

/-! ### André's combinatorial recurrence -/

private noncomputable def insertMaxPerm {n : ℕ} (k : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective
    (fun i : Fin (n + 1) ↦
      if hi : i.val < k.val then Fin.castSucc (τ ⟨i.val, by omega⟩)
      else if hgt : k.val < i.val then Fin.castSucc (τ ⟨i.val - 1, by omega⟩)
      else Fin.last n)
    (by
      have hk_le : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
      rw [Nat.bijective_iff_injective_and_card]
      refine ⟨fun i j hij ↦ ?_, rfl⟩
      by_cases hi1 : i.val < k.val <;> by_cases hj1 : j.val < k.val
      · simp only [hi1, hj1, ↓reduceDIte] at hij
        have hτ := congrArg Fin.val (τ.injective (Fin.castSucc_injective n hij))
        dsimp only at hτ; exact Fin.ext hτ
      · by_cases hj2 : k.val < j.val
        · simp only [hi1, hj1, hj2, ↓reduceDIte] at hij
          have hτ := congrArg Fin.val (τ.injective (Fin.castSucc_injective n hij))
          dsimp only at hτ; omega
        · simp only [hi1, hj1, hj2, ↓reduceDIte] at hij
          exact absurd (congrArg Fin.val hij) (by simp; omega)
      · by_cases hi2 : k.val < i.val
        · simp only [hi1, hi2, hj1, ↓reduceDIte] at hij
          have hτ := congrArg Fin.val (τ.injective (Fin.castSucc_injective n hij))
          dsimp only at hτ; omega
        · simp only [hi1, hi2, hj1, ↓reduceDIte] at hij
          exact absurd (congrArg Fin.val hij) (by simp; omega)
      · by_cases hi2 : k.val < i.val <;> by_cases hj2 : k.val < j.val
        · simp only [hi1, hi2, hj1, hj2, ↓reduceDIte] at hij
          have hτ := congrArg Fin.val (τ.injective (Fin.castSucc_injective n hij))
          dsimp only at hτ; exact Fin.ext (by omega)
        · simp only [hi1, hi2, hj1, hj2, ↓reduceDIte] at hij
          exact absurd (congrArg Fin.val hij) (by simp; omega)
        · simp only [hi1, hi2, hj1, hj2, ↓reduceDIte] at hij
          exact absurd (congrArg Fin.val hij) (by simp; omega)
        · exact Fin.ext (by omega))

private lemma insertMaxPerm_apply_self {n : ℕ} (k : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    insertMaxPerm k τ k = Fin.last n := by
  change (if hi : k.val < k.val then _ else if hgt : k.val < k.val then _ else Fin.last n) = _
  simp

private lemma insertMaxPerm_apply_lt {n : ℕ} (k : Fin (n + 1)) (τ : Equiv.Perm (Fin n))
    {i : ℕ} (hi : i < k.val) :
    insertMaxPerm k τ ⟨i, by omega⟩ = Fin.castSucc (τ ⟨i, by omega⟩) := by
  change (if h1 : i < k.val then Fin.castSucc (τ ⟨i, by omega⟩) else _) = _
  simp only [hi, ↓reduceDIte]

private lemma insertMaxPerm_apply_gt {n : ℕ} (k : Fin (n + 1)) (τ : Equiv.Perm (Fin n))
    {j : ℕ} (hj : k.val + j < n) :
    insertMaxPerm k τ ⟨k.val + 1 + j, by omega⟩ = Fin.castSucc (τ ⟨k.val + j, hj⟩) := by
  have h1 : ¬ (k.val + 1 + j < k.val) := by omega
  have h2 : k.val < k.val + 1 + j := by omega
  change (if _ : k.val + 1 + j < k.val then _
    else if _ : k.val < k.val + 1 + j then
      Fin.castSucc (τ ⟨k.val + 1 + j - 1, by omega⟩)
    else _) = _
  simp only [h1, h2, ↓reduceDIte]
  congr 2
  ext; dsimp; omega

private lemma insertMaxPerm_lt_apply_self {n : ℕ} (k : Fin (n + 1)) (τ : Equiv.Perm (Fin n))
    {x : Fin (n + 1)} (hx : x ≠ k) :
    insertMaxPerm k τ x < insertMaxPerm k τ k := by
  have hk_le : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
  rw [insertMaxPerm_apply_self]
  have hne : x.val ≠ k.val := fun h ↦ hx (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hx_eq : x = ⟨x.val, by omega⟩ := rfl
    rw [hx_eq, insertMaxPerm_apply_lt k τ hlt]
    exact Fin.castSucc_lt_last _
  · set j := x.val - (k.val + 1)
    have hx_eq : x = ⟨k.val + 1 + j, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    rw [hx_eq, insertMaxPerm_apply_gt k τ (by omega)]
    exact Fin.castSucc_lt_last _

private lemma insertMaxPerm_injective {n : ℕ} (k : Fin (n + 1)) :
    Function.Injective (insertMaxPerm k) := by
  have hk_le : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
  intro τ₁ τ₂ h
  ext j
  by_cases hj : j.val < k.val
  · have h1 := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) ↦ σ ⟨j.val, by omega⟩) h
    simp only [insertMaxPerm_apply_lt k _ hj] at h1
    exact congrArg Fin.val (Fin.castSucc_injective n h1)
  · set r := j.val - k.val
    have hj_eq : j = ⟨k.val + r, by omega⟩ := Fin.ext (by dsimp [r]; omega)
    have h1 := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) ↦ σ ⟨k.val + 1 + r, by omega⟩) h
    simp only [insertMaxPerm_apply_gt k _ (by omega : k.val + r < n)] at h1
    have hτ := congrArg Fin.val (Fin.castSucc_injective n h1)
    rw [hj_eq]; exact hτ

private lemma exists_insertMaxPerm_of_apply_eq_last {n : ℕ} (k : Fin (n + 1))
    (σ : Equiv.Perm (Fin (n + 1))) (hk : σ k = Fin.last n) :
    ∃ τ : Equiv.Perm (Fin n), insertMaxPerm k τ = σ := by
  have hk_le : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
  let f : Fin n → Fin n := fun j ↦
    have hne : σ (k.succAbove j) ≠ Fin.last n := fun heq ↦
      Fin.succAbove_ne k j (σ.injective (heq.trans hk.symm))
    (σ (k.succAbove j)).castPred hne
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hcast : (σ (k.succAbove a)).castPred _ = (σ (k.succAbove b)).castPred _ := hab
    have hval := congrArg Fin.castSucc hcast
    simp only [Fin.castSucc_castPred] at hval
    exact Fin.succAbove_right_injective (σ.injective hval)
  let τ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  refine ⟨τ, ?_⟩
  ext i
  by_cases hik : i = k
  · subst hik
    rw [insertMaxPerm_apply_self, hk]
  · have hne : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hi_eq : i = ⟨i.val, by omega⟩ := rfl
      rw [hi_eq, insertMaxPerm_apply_lt k τ hlt]
      have hsub : k.succAbove ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
        rw [Fin.succAbove_of_castSucc_lt]
        · rfl
        · exact Fin.lt_def.mpr hlt
      have hval : (τ ⟨i.val, by omega⟩).castSucc = σ (k.succAbove ⟨i.val, by omega⟩) :=
        Fin.castSucc_castPred (σ (k.succAbove ⟨i.val, by omega⟩)) fun heq ↦
          Fin.succAbove_ne k ⟨i.val, by omega⟩ (σ.injective (heq.trans hk.symm))
      rw [hsub] at hval
      exact congrArg Fin.val hval
    · set j := i.val - (k.val + 1)
      have hi_eq : i = ⟨k.val + 1 + j, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      rw [hi_eq, insertMaxPerm_apply_gt k τ (by omega : k.val + j < n)]
      have hsub : k.succAbove ⟨k.val + j, by omega⟩ = ⟨k.val + 1 + j, by omega⟩ := by
        rw [Fin.succAbove_of_le_castSucc]
        · ext; dsimp; omega
        · exact Fin.le_def.mpr (by simp)
      have hval : (τ ⟨k.val + j, by omega⟩).castSucc = σ (k.succAbove ⟨k.val + j, by omega⟩) :=
        Fin.castSucc_castPred (σ (k.succAbove ⟨k.val + j, by omega⟩)) fun heq ↦
          Fin.succAbove_ne k ⟨k.val + j, by omega⟩ (σ.injective (heq.trans hk.symm))
      rw [hsub] at hval
      exact congrArg Fin.val hval

private lemma left_rev_isUpDown_iff {n : ℕ} (k : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    (τ.blockStandardize 0 k.val (by omega) * (Fin.revPerm : Equiv.Perm (Fin k.val))).IsUpDown ↔
      ∀ (i : ℕ) (hi : i + 1 < k.val),
        if Even (k.val - 2 - i) then
          insertMaxPerm k τ ⟨i + 1, by omega⟩ < insertMaxPerm k τ ⟨i, by omega⟩
        else
          insertMaxPerm k τ ⟨i, by omega⟩ < insertMaxPerm k τ ⟨i + 1, by omega⟩ := by
  let σ := insertMaxPerm k τ
  let πL : Equiv.Perm (Fin k.val) := τ.blockStandardize 0 k.val (by omega)
  have hcomp : ∀ (a b : ℕ) (ha : a < k.val) (hb : b < k.val),
      ((πL * (Fin.revPerm : Equiv.Perm (Fin k.val))) ⟨a, ha⟩ <
        (πL * (Fin.revPerm : Equiv.Perm (Fin k.val))) ⟨b, hb⟩) ↔
      σ ⟨k.val - 1 - a, by omega⟩ < σ ⟨k.val - 1 - b, by omega⟩ := by
    intro a b ha hb
    simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, πL, Equiv.Perm.blockStandardize_lt_iff]
    have h1 : (⟨0 + (Fin.rev ⟨a, ha⟩).val, by omega⟩ : Fin n) =
        ⟨k.val - 1 - a, by omega⟩ := by
      ext; simp [Fin.val_rev]; omega
    have h2 : (⟨0 + (Fin.rev ⟨b, hb⟩).val, by omega⟩ : Fin n) =
        ⟨k.val - 1 - b, by omega⟩ := by
      ext; simp [Fin.val_rev]; omega
    rw [h1, h2, ← Fin.castSucc_lt_castSucc_iff,
      ← insertMaxPerm_apply_lt k τ (by omega : k.val - 1 - a < k.val),
      ← insertMaxPerm_apply_lt k τ (by omega : k.val - 1 - b < k.val)]
  constructor
  · intro h i hi
    have h' := h (k.val - 2 - i) (by omega)
    have hid1 : k.val - 1 - (k.val - 2 - i) = i + 1 := by omega
    have hid2 : k.val - 1 - (k.val - 2 - i + 1) = i := by omega
    by_cases hev : Even (k.val - 2 - i)
    · simp only [hev, ↓reduceIte] at h' ⊢
      have hlt := (hcomp _ _ _ _).mp h'
      rwa [show (⟨k.val - 1 - (k.val - 2 - i), by omega⟩ : Fin (n + 1)) = ⟨i + 1, by omega⟩ from
          Fin.ext hid1,
        show (⟨k.val - 1 - (k.val - 2 - i + 1), by omega⟩ : Fin (n + 1)) = ⟨i, by omega⟩ from
          Fin.ext hid2] at hlt
    · simp only [hev, ↓reduceIte] at h' ⊢
      have hlt := (hcomp _ _ _ _).mp h'
      rwa [show (⟨k.val - 1 - (k.val - 2 - i), by omega⟩ : Fin (n + 1)) = ⟨i + 1, by omega⟩ from
          Fin.ext hid1,
        show (⟨k.val - 1 - (k.val - 2 - i + 1), by omega⟩ : Fin (n + 1)) = ⟨i, by omega⟩ from
          Fin.ext hid2] at hlt
  · intro h j hj
    have h' := h (k.val - 2 - j) (by omega)
    have hinv : k.val - 2 - (k.val - 2 - j) = j := by omega
    have hid1 : k.val - 2 - j + 1 = k.val - 1 - j := by omega
    have hid2 : k.val - 2 - j = k.val - 1 - (j + 1) := by omega
    rw [hinv] at h'
    by_cases hev : Even j
    · simp only [hev, ↓reduceIte] at h' ⊢
      refine (hcomp _ _ _ _).mpr ?_
      rwa [show (⟨k.val - 1 - j, by omega⟩ : Fin (n + 1)) = ⟨k.val - 2 - j + 1, by omega⟩ from
          Fin.ext hid1.symm,
        show (⟨k.val - 1 - (j + 1), by omega⟩ : Fin (n + 1)) = ⟨k.val - 2 - j, by omega⟩ from
          Fin.ext hid2.symm]
    · simp only [hev, ↓reduceIte] at h' ⊢
      refine (hcomp _ _ _ _).mpr ?_
      rwa [show (⟨k.val - 1 - j, by omega⟩ : Fin (n + 1)) = ⟨k.val - 2 - j + 1, by omega⟩ from
          Fin.ext hid1.symm,
        show (⟨k.val - 1 - (j + 1), by omega⟩ : Fin (n + 1)) = ⟨k.val - 2 - j, by omega⟩ from
          Fin.ext hid2.symm]

private lemma right_isUpDown_iff {n : ℕ} (k : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    (τ.blockStandardize k.val (n - k.val) (by omega)).IsUpDown ↔
      ∀ (j : ℕ) (hj : k.val + 1 + j + 1 < n + 1),
        if Even j then
          insertMaxPerm k τ ⟨k.val + 1 + j, by omega⟩ <
            insertMaxPerm k τ ⟨k.val + 1 + j + 1, hj⟩
        else
          insertMaxPerm k τ ⟨k.val + 1 + j + 1, hj⟩ <
            insertMaxPerm k τ ⟨k.val + 1 + j, by omega⟩ := by
  let πR : Equiv.Perm (Fin (n - k.val)) := τ.blockStandardize k.val (n - k.val) (by omega)
  have hcomp : ∀ (a b : ℕ) (ha : a < n - k.val) (hb : b < n - k.val),
      (πR ⟨a, ha⟩ < πR ⟨b, hb⟩) ↔
      insertMaxPerm k τ ⟨k.val + 1 + a, by omega⟩ <
        insertMaxPerm k τ ⟨k.val + 1 + b, by omega⟩ := by
    intro a b ha hb
    simp only [πR, Equiv.Perm.blockStandardize_lt_iff]
    rw [← Fin.castSucc_lt_castSucc_iff,
      ← insertMaxPerm_apply_gt k τ (by omega : k.val + a < n),
      ← insertMaxPerm_apply_gt k τ (by omega : k.val + b < n)]
  constructor
  · intro h j hj
    have h' := h j (by omega)
    have hidx : (⟨k.val + 1 + (j + 1), by omega⟩ : Fin (n + 1)) =
        ⟨k.val + 1 + j + 1, hj⟩ := Fin.ext (by dsimp; omega)
    by_cases hev : Even j <;> simp only [hev, ↓reduceIte] at h' ⊢
    · have hlt := (hcomp _ _ _ _).mp h'
      rwa [hidx] at hlt
    · have hlt := (hcomp _ _ _ _).mp h'
      rwa [hidx] at hlt
  · intro h j hj
    have h' := h j (by omega)
    have hidx : (⟨k.val + 1 + (j + 1), by omega⟩ : Fin (n + 1)) =
        ⟨k.val + 1 + j + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    by_cases hev : Even j <;> simp only [hev, ↓reduceIte] at h' ⊢
    · refine (hcomp _ _ _ _).mpr ?_
      rwa [hidx]
    · refine (hcomp _ _ _ _).mpr ?_
      rwa [hidx]

private lemma isAlternatingPerm_insertMaxPerm_iff {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + 1))
    (τ : Equiv.Perm (Fin n)) :
    (insertMaxPerm k τ).IsAlternatingPerm ↔
      (τ.blockStandardize 0 k.val (by omega) * (Fin.revPerm : Equiv.Perm (Fin k.val))).IsUpDown ∧
        (τ.blockStandardize k.val (n - k.val) (by omega)).IsUpDown := by
  have hk_le : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
  rw [Equiv.Perm.isAlternatingPerm_iff, left_rev_isUpDown_iff, right_isUpDown_iff]
  by_cases hk_even : Even k.val
  · constructor
    · rintro (hud | hdu)
      · exfalso
        by_cases hk0 : k.val = 0
        · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
          have h0 := hud 0 (by omega)
          simp only [Even.zero, ↓reduceIte] at h0
          rw [← hk_eq] at h0
          exact lt_asymm h0 (insertMaxPerm_lt_apply_self k τ
            (Fin.ne_of_val_ne (by simp [hk0])))
        · have hkm := hud (k.val - 1) (by omega)
          have hodd : ¬ Even (k.val - 1) := by
            simp only [Nat.even_iff] at hk_even ⊢; omega
          simp only [hodd, ↓reduceIte] at hkm
          have hk_eq : (⟨k.val - 1 + 1, by omega⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp; omega)
          rw [hk_eq] at hkm
          exact lt_asymm hkm (insertMaxPerm_lt_apply_self k τ fun heq ↦ by
            have hv := congrArg Fin.val heq; simp only at hv; omega)
      · refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
        · have h1 := hdu i (by omega)
          have hev_iff : Even (k.val - 2 - i) ↔ Even i := by
            simp only [Nat.even_iff] at hk_even ⊢; omega
          by_cases hev : Even i
          · have hev' : Even (k.val - 2 - i) := hev_iff.mpr hev
            simpa [hev, hev'] using h1
          · have hev' : ¬ Even (k.val - 2 - i) := fun h ↦ hev (hev_iff.mp h)
            simpa [hev, hev'] using h1
        · have h1 := hdu (k.val + 1 + j) hj
          have hev_iff : Even (k.val + 1 + j) ↔ ¬ Even j := by
            simp only [Nat.even_iff] at hk_even ⊢; omega
          by_cases hev : Even j
          · have hev' : ¬ Even (k.val + 1 + j) := fun h ↦ hev_iff.mp h hev
            simpa [hev, hev'] using h1
          · have hev' : Even (k.val + 1 + j) := by
              by_contra hn'; exact hn' (hev_iff.mpr hev)
            simpa [hev, hev'] using h1
    · rintro ⟨hL, hR⟩
      right
      intro i hi
      by_cases hi1 : i + 1 < k.val
      · have h1 := hL i hi1
        have hev_iff : Even (k.val - 2 - i) ↔ Even i := by
          simp only [Nat.even_iff] at hk_even ⊢; omega
        by_cases hev : Even i
        · have hev' : Even (k.val - 2 - i) := hev_iff.mpr hev
          simpa [hev, hev'] using h1
        · have hev' : ¬ Even (k.val - 2 - i) := fun h ↦ hev (hev_iff.mp h)
          simpa [hev, hev'] using h1
      · by_cases hi2 : i + 1 = k.val
        · have hodd : ¬ Even i := by
            simp only [Nat.even_iff] at hk_even ⊢; omega
          simp only [hodd, ↓reduceIte]
          have hk_eq : (⟨i + 1, hi⟩ : Fin (n + 1)) = k := Fin.ext hi2
          rw [hk_eq]
          exact insertMaxPerm_lt_apply_self k τ fun heq ↦ by
            have hv := congrArg Fin.val heq; simp only at hv; omega
        · by_cases hi3 : i = k.val
          · have hev : Even i := hi3 ▸ hk_even
            simp only [hev, ↓reduceIte]
            have hk_eq : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin (n + 1)) = k := Fin.ext hi3
            rw [hk_eq]
            exact insertMaxPerm_lt_apply_self k τ fun heq ↦ by
              have hv := congrArg Fin.val heq; simp only at hv; omega
          · set j := i - (k.val + 1)
            have hj_eq : k.val + 1 + j = i := by omega
            have h1 := hR j (by omega)
            have hev_iff : Even i ↔ ¬ Even j := by
              simp only [Nat.even_iff] at hk_even ⊢; omega
            have hidx1 : (⟨k.val + 1 + j, by omega⟩ : Fin (n + 1)) =
                ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext hj_eq
            have hidx2 : (⟨k.val + 1 + j + 1, by omega⟩ : Fin (n + 1)) =
                ⟨i + 1, hi⟩ := Fin.ext (by dsimp [j]; omega)
            rw [hidx1, hidx2] at h1
            by_cases hev : Even i
            · have hev' : ¬ Even j := fun h ↦ hev_iff.mp hev h
              simpa [hev, hev'] using h1
            · have hev' : Even j := by
                by_contra hn'; exact hev (hev_iff.mpr hn')
              simpa [hev, hev'] using h1
  · constructor
    · rintro (hud | hdu)
      · refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
        · have h1 := hud i (by omega)
          have hev_iff : Even (k.val - 2 - i) ↔ ¬ Even i := by
            simp only [Nat.even_iff] at hk_even ⊢; omega
          by_cases hev : Even i
          · have hev' : ¬ Even (k.val - 2 - i) := fun h ↦ hev_iff.mp h hev
            simpa [hev, hev'] using h1
          · have hev' : Even (k.val - 2 - i) := by
              by_contra hn'; exact hn' (hev_iff.mpr hev)
            simpa [hev, hev'] using h1
        · have h1 := hud (k.val + 1 + j) hj
          have hev_iff : Even (k.val + 1 + j) ↔ Even j := by
            simp only [Nat.even_iff] at hk_even ⊢; omega
          by_cases hev : Even j
          · have hev' : Even (k.val + 1 + j) := hev_iff.mpr hev
            simpa [hev, hev'] using h1
          · have hev' : ¬ Even (k.val + 1 + j) := fun h ↦ hev (hev_iff.mp h)
            simpa [hev, hev'] using h1
      · exfalso
        have hk_pos : 1 ≤ k.val := by
          by_contra h0; push Not at h0
          have hk0 : k.val = 0 := by omega
          exact hk_even (hk0 ▸ Even.zero)
        have hkm := hdu (k.val - 1) (by omega)
        have hev : Even (k.val - 1) := by
          simp only [Nat.even_iff] at hk_even ⊢; omega
        simp only [hev, ↓reduceIte] at hkm
        have hk_eq : (⟨k.val - 1 + 1, by omega⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp; omega)
        rw [hk_eq] at hkm
        exact lt_asymm hkm (insertMaxPerm_lt_apply_self k τ fun heq ↦ by
          have hv := congrArg Fin.val heq; simp only at hv; omega)
    · rintro ⟨hL, hR⟩
      left
      intro i hi
      by_cases hi1 : i + 1 < k.val
      · have h1 := hL i hi1
        have hev_iff : Even (k.val - 2 - i) ↔ ¬ Even i := by
          simp only [Nat.even_iff] at hk_even ⊢; omega
        by_cases hev : Even i
        · have hev' : ¬ Even (k.val - 2 - i) := fun h ↦ hev_iff.mp h hev
          simpa [hev, hev'] using h1
        · have hev' : Even (k.val - 2 - i) := by
            by_contra hn'; exact hn' (hev_iff.mpr hev)
          simpa [hev, hev'] using h1
      · by_cases hi2 : i + 1 = k.val
        · have hev : Even i := by
            simp only [Nat.even_iff] at hk_even ⊢; omega
          simp only [hev, ↓reduceIte]
          have hk_eq : (⟨i + 1, hi⟩ : Fin (n + 1)) = k := Fin.ext hi2
          rw [hk_eq]
          exact insertMaxPerm_lt_apply_self k τ fun heq ↦ by
            have hv := congrArg Fin.val heq; simp only at hv; omega
        · by_cases hi3 : i = k.val
          · have hodd : ¬ Even i := hi3 ▸ hk_even
            simp only [hodd, ↓reduceIte]
            have hk_eq : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin (n + 1)) = k := Fin.ext hi3
            rw [hk_eq]
            exact insertMaxPerm_lt_apply_self k τ fun heq ↦ by
              have hv := congrArg Fin.val heq; simp only at hv; omega
          · set j := i - (k.val + 1)
            have hj_eq : k.val + 1 + j = i := by omega
            have h1 := hR j (by omega)
            have hev_iff : Even i ↔ Even j := by
              simp only [Nat.even_iff] at hk_even ⊢; omega
            have hidx1 : (⟨k.val + 1 + j, by omega⟩ : Fin (n + 1)) =
                ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext hj_eq
            have hidx2 : (⟨k.val + 1 + j + 1, by omega⟩ : Fin (n + 1)) =
                ⟨i + 1, hi⟩ := Fin.ext (by dsimp [j]; omega)
            rw [hidx1, hidx2] at h1
            by_cases hev : Even i
            · have hev' : Even j := hev_iff.mp hev
              simpa [hev, hev'] using h1
            · have hev' : ¬ Even j := fun h ↦ hev (hev_iff.mpr h)
              simpa [hev, hev'] using h1

private lemma card_filter_alternatingPerms_apply_eq_last {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (n + 1)) :
    ((Equiv.Perm.alternatingPerms (n + 1)).filter fun σ ↦ σ k = Fin.last n).card =
      Nat.choose n k.val * Nat.eulerZigzag k.val * Nat.eulerZigzag (n - k.val) := by
  have hk_le : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
  let _ := Equiv.Perm.instDecidablePredIsUpDown
  let _ := Equiv.Perm.instDecidablePredIsAlternatingPerm
  let S : Finset (Equiv.Perm (Fin k.val)) :=
    (Equiv.Perm.upDownPerms k.val).map
      (Equiv.mulRight (Fin.revPerm : Equiv.Perm (Fin k.val))).toEmbedding
  let T : Finset (Equiv.Perm (Fin (n - k.val))) :=
    Equiv.Perm.upDownPerms (n - k.val)
  have hS_card : S.card = Nat.eulerZigzag k.val := by
    simp [S, Nat.eulerZigzag_def]
  have hT_card : T.card = Nat.eulerZigzag (n - k.val) :=
    (Nat.eulerZigzag_def _).symm
  have hmemS : ∀ π : Equiv.Perm (Fin k.val),
      π ∈ S ↔ (π * (Fin.revPerm : Equiv.Perm (Fin k.val))).IsUpDown := by
    intro π
    simp only [S, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.mem_upDownPerms_iff]
    refine ⟨?_, fun h ↦ ⟨π * Fin.revPerm, h, ?_⟩⟩
    · rintro ⟨ρ, hρ, rfl⟩
      have hinv : Equiv.mulRight (Fin.revPerm : Equiv.Perm (Fin k.val)) ρ * Fin.revPerm = ρ := by
        ext i; simp
      rwa [hinv]
    · ext i; simp
  let e : Fin (k.val + (n - k.val)) ≃ Fin n := finCongr (Nat.add_sub_of_le hk_le)
  have he_lt : ∀ a b : Fin (k.val + (n - k.val)), e a < e b ↔ a < b := by
    intro a b
    simp only [Fin.lt_def, finCongr_apply, Fin.val_cast, e]
  have he_symm_lt : ∀ a b : Fin n, e.symm a < e.symm b ↔ a < b := by
    intro a b
    simp only [Fin.lt_def, finCongr_symm, finCongr_apply, Fin.val_cast, e]
  have hbij :
      ((Equiv.Perm.alternatingPerms (n + 1)).filter fun σ ↦ σ k = Fin.last n).card =
        (Finset.univ.filter fun ρ : Equiv.Perm (Fin (k.val + (n - k.val))) ↦
          ρ.blockStandardize 0 k.val (by omega) ∈ S ∧
            ρ.blockStandardize k.val (n - k.val) le_rfl ∈ T).card := by
    symm
    refine Finset.card_bij
      (fun ρ _ ↦ insertMaxPerm k (Equiv.permCongr e ρ)) ?_ ?_ ?_
    · intro ρ hρ
      rcases (Finset.mem_filter.mp hρ).2 with ⟨hρS, hρT⟩
      refine Finset.mem_filter.mpr ⟨Equiv.Perm.mem_alternatingPerms_iff.mpr ?_,
        insertMaxPerm_apply_self k _⟩
      rw [isAlternatingPerm_insertMaxPerm_iff hn k]
      have hL_eq : (Equiv.permCongr e ρ).blockStandardize 0 k.val (by omega) =
          ρ.blockStandardize 0 k.val (by omega) := by
        symm
        refine Equiv.Perm.standardize_eq_of_isOrderIsomorphic _ fun i j ↦ ?_
        simp only [Equiv.Perm.blockStandardize_lt_iff, Equiv.permCongr_apply]
        have h1 : e.symm ⟨0 + i.val, by omega⟩ = ⟨0 + i.val, by omega⟩ := by
          ext; simp [e]
        have h2 : e.symm ⟨0 + j.val, by omega⟩ = ⟨0 + j.val, by omega⟩ := by
          ext; simp [e]
        rw [h1, h2]
        exact he_lt _ _
      have hR_eq : (Equiv.permCongr e ρ).blockStandardize k.val (n - k.val) (by omega) =
          ρ.blockStandardize k.val (n - k.val) le_rfl := by
        symm
        refine Equiv.Perm.standardize_eq_of_isOrderIsomorphic _ fun i j ↦ ?_
        simp only [Equiv.Perm.blockStandardize_lt_iff, Equiv.permCongr_apply]
        have h1 : e.symm ⟨k.val + i.val, by omega⟩ = ⟨k.val + i.val, by omega⟩ := by
          ext; simp [e]
        have h2 : e.symm ⟨k.val + j.val, by omega⟩ = ⟨k.val + j.val, by omega⟩ := by
          ext; simp [e]
        rw [h1, h2]
        exact he_lt _ _
      rw [hL_eq, hR_eq]
      exact ⟨(hmemS _).mp hρS, Equiv.Perm.mem_upDownPerms_iff.mp hρT⟩
    · intro ρ₁ _ ρ₂ _ h
      exact (Equiv.permCongr e).injective (insertMaxPerm_injective k h)
    · intro σ hσ
      rcases Finset.mem_filter.mp hσ with ⟨hσ_alt, hσ_last⟩
      obtain ⟨τ, rfl⟩ := exists_insertMaxPerm_of_apply_eq_last k σ hσ_last
      have hparts := (isAlternatingPerm_insertMaxPerm_iff hn k τ).mp
        (Equiv.Perm.mem_alternatingPerms_iff.mp hσ_alt)
      refine ⟨(Equiv.permCongr e).symm τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · rw [hmemS]
        have hL_eq : ((Equiv.permCongr e).symm τ).blockStandardize 0 k.val (by omega) =
            τ.blockStandardize 0 k.val (by omega) := by
          symm
          refine Equiv.Perm.standardize_eq_of_isOrderIsomorphic _ fun i j ↦ ?_
          simp only [Equiv.Perm.blockStandardize_lt_iff, Equiv.permCongr_symm_apply]
          have h1 : e ⟨0 + i.val, by omega⟩ = ⟨0 + i.val, by omega⟩ := by ext; simp [e]
          have h2 : e ⟨0 + j.val, by omega⟩ = ⟨0 + j.val, by omega⟩ := by ext; simp [e]
          rw [h1, h2]
          exact he_symm_lt _ _
        rw [hL_eq]
        exact hparts.1
      · rw [Equiv.Perm.mem_upDownPerms_iff]
        have hR_eq : ((Equiv.permCongr e).symm τ).blockStandardize k.val (n - k.val) le_rfl =
            τ.blockStandardize k.val (n - k.val) (by omega) := by
          symm
          refine Equiv.Perm.standardize_eq_of_isOrderIsomorphic _ fun i j ↦ ?_
          simp only [Equiv.Perm.blockStandardize_lt_iff, Equiv.permCongr_symm_apply]
          have h1 : e ⟨k.val + i.val, by omega⟩ = ⟨k.val + i.val, by omega⟩ := by ext; simp [e]
          have h2 : e ⟨k.val + j.val, by omega⟩ = ⟨k.val + j.val, by omega⟩ := by ext; simp [e]
          rw [h1, h2]
          exact he_symm_lt _ _
        rw [hR_eq]
        exact hparts.2
      · rw [Equiv.apply_symm_apply]
  rw [hbij, Equiv.Perm.card_filter_blockStandardize_two, hS_card, hT_card,
    Nat.add_sub_of_le hk_le]

/-- André's combinatorial recurrence for up-down alternating permutations:
$2 A_{n+1} = \sum_{k=0}^{n} \binom{n}{k} A_k A_{n-k}$ for all $n \ge 1$. -/
theorem two_mul_eulerZigzag_succ {n : ℕ} (hn : 1 ≤ n) :
    2 * Nat.eulerZigzag (n + 1) =
      ∑ k ∈ Finset.range (n + 1),
        Nat.choose n k * Nat.eulerZigzag k * Nat.eulerZigzag (n - k) := by
  let _ := Equiv.Perm.instDecidablePredIsAlternatingPerm
  rw [← Equiv.Perm.card_alternatingPerms_eq_two_mul_eulerZigzag (by omega : 2 ≤ n + 1)]
  have hpart : Equiv.Perm.alternatingPerms (n + 1) =
      (Finset.univ : Finset (Fin (n + 1))).biUnion fun k ↦
        (Equiv.Perm.alternatingPerms (n + 1)).filter fun σ ↦ σ k = Fin.last n := by
    ext σ
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨fun hσ ↦ ⟨σ.symm (Fin.last n), hσ, σ.apply_symm_apply _⟩, fun ⟨_, hσ, _⟩ ↦ hσ⟩
  have hdisj : ((Finset.univ : Finset (Fin (n + 1))) : Set (Fin (n + 1))).PairwiseDisjoint
      fun k ↦ (Equiv.Perm.alternatingPerms (n + 1)).filter fun σ ↦ σ k = Fin.last n := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro σ h1 h2
    have hk1 := (Finset.mem_filter.mp h1).2
    have hk2 := (Finset.mem_filter.mp h2).2
    exact hne (σ.injective (hk1.trans hk2.symm))
  rw [hpart, Finset.card_biUnion hdisj]
  simp only [card_filter_alternatingPerms_apply_eq_last hn]
  rw [← Fin.sum_univ_eq_sum_range]

/-! ### Exponential generating function and Bernoulli identities -/

private noncomputable def altEvenPS : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦
    if Even n then (-1 : ℚ) ^ (n / 2) * (Nat.eulerZigzag n : ℚ) / (n.factorial : ℚ) else 0

private noncomputable def altOddPS : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦
    if Odd n then (-1 : ℚ) ^ (n / 2) * (Nat.eulerZigzag n : ℚ) / (n.factorial : ℚ) else 0

private lemma coeff_altEvenPS (n : ℕ) :
    PowerSeries.coeff n altEvenPS =
      if Even n then (-1 : ℚ) ^ (n / 2) * (Nat.eulerZigzag n : ℚ) / (n.factorial : ℚ)
      else 0 :=
  PowerSeries.coeff_mk _ _

private lemma coeff_altOddPS (n : ℕ) :
    PowerSeries.coeff n altOddPS =
      if Odd n then (-1 : ℚ) ^ (n / 2) * (Nat.eulerZigzag n : ℚ) / (n.factorial : ℚ)
      else 0 :=
  PowerSeries.coeff_mk _ _

private lemma constantCoeff_altEvenPS : PowerSeries.constantCoeff altEvenPS = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_altEvenPS]
  simp [Nat.eulerZigzag_zero]

private lemma constantCoeff_altOddPS : PowerSeries.constantCoeff altOddPS = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_altOddPS]
  simp

private lemma sum_range_eulerZigzag_div_factorial {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
      ((Nat.eulerZigzag k : ℚ) / (k.factorial : ℚ)) *
        ((Nat.eulerZigzag (n - k) : ℚ) / ((n - k).factorial : ℚ)) =
      2 * (Nat.eulerZigzag (n + 1) : ℚ) / (n.factorial : ℚ) := by
  have hrec : (2 * (Nat.eulerZigzag (n + 1) : ℚ)) =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℚ) * (Nat.eulerZigzag k : ℚ) *
          (Nat.eulerZigzag (n - k) : ℚ) := by
    exact_mod_cast two_mul_eulerZigzag_succ hn
  have hfac_n : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [eq_div_iff hfac_n, hrec, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
  have hchoose : (Nat.choose n k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hfac_k : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfac_nk : ((n - k).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  calc
    ((Nat.eulerZigzag k : ℚ) / (k.factorial : ℚ)) *
        ((Nat.eulerZigzag (n - k) : ℚ) / ((n - k).factorial : ℚ)) * (n.factorial : ℚ)
      = ((Nat.eulerZigzag k : ℚ) / (k.factorial : ℚ)) *
          ((Nat.eulerZigzag (n - k) : ℚ) / ((n - k).factorial : ℚ)) *
          ((Nat.choose n k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ)) := by rw [hchoose]
    _ = (Nat.choose n k : ℚ) * (Nat.eulerZigzag k : ℚ) *
          (Nat.eulerZigzag (n - k) : ℚ) := by
        field_simp [hfac_k, hfac_nk]

private lemma derivative_altEvenPS :
    PowerSeries.derivative altEvenPS = -(altEvenPS * altOddPS) := by
  ext n
  rw [PowerSeries.coeff_derivative, map_neg, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hnot_even : ¬ Even (m + m + 1) := by
      simp only [Nat.even_iff]; omega
    rw [coeff_altEvenPS, ite_eq_right (fun h ↦ False.elim (hnot_even h)), zero_mul]
    symm
    rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [coeff_altEvenPS, coeff_altOddPS]
    by_cases hev : Even k
    · have hnot_odd : ¬ Odd (m + m - k) := by
        simp only [Nat.even_iff, Nat.odd_iff] at hev ⊢; omega
      simp [hev, hnot_odd]
    · simp [hev]
  · have hev_succ : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
    rw [coeff_altEvenPS, ite_eq_left hev_succ]
    have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hdiv]
    have hfac : ((2 * m + 1 + 1).factorial : ℚ) =
        ((2 * m + 1).factorial : ℚ) * ((2 * m + 1 : ℕ) + 1 : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      push_cast; ring
    have hne : ((2 * m + 1 : ℕ) + 1 : ℚ) ≠ 0 := by positivity
    have hlhs : (-1 : ℚ) ^ (m + 1) * (Nat.eulerZigzag (2 * m + 1 + 1) : ℚ) /
        ((2 * m + 1 + 1).factorial : ℚ) * ((2 * m + 1 : ℕ) + 1 : ℚ) =
        -((-1 : ℚ) ^ m * (Nat.eulerZigzag (2 * m + 1 + 1) : ℚ) /
          ((2 * m + 1).factorial : ℚ)) := by
      rw [hfac, pow_succ']
      field_simp [hne]
    rw [hlhs]
    congr 1
    let g : ℕ → ℚ := fun k ↦
      ((Nat.eulerZigzag k : ℚ) / (k.factorial : ℚ)) *
        ((Nat.eulerZigzag (2 * m + 1 - k) : ℚ) / ((2 * m + 1 - k).factorial : ℚ))
    have hterm : ∀ k ∈ Finset.range (2 * m + 1 + 1),
        PowerSeries.coeff k altEvenPS * PowerSeries.coeff (2 * m + 1 - k) altOddPS =
          if Even k then (-1 : ℚ) ^ m * g k else 0 := by
      intro k hk
      have hk_le : k ≤ 2 * m + 1 := Finset.mem_range_succ_iff.mp hk
      rw [coeff_altEvenPS, coeff_altOddPS]
      by_cases hev : Even k
      · have hodd : Odd (2 * m + 1 - k) := by
          simp only [Nat.even_iff, Nat.odd_iff] at hev ⊢; omega
        have hpow : k / 2 + (2 * m + 1 - k) / 2 = m := by
          simp only [Nat.even_iff] at hev; omega
        rw [ite_eq_left hev, ite_eq_left hodd]
        dsimp [g]
        calc
          ((-1 : ℚ) ^ (k / 2) * (Nat.eulerZigzag k : ℚ) / (k.factorial : ℚ)) *
              ((-1 : ℚ) ^ ((2 * m + 1 - k) / 2) *
                (Nat.eulerZigzag (2 * m + 1 - k) : ℚ) / ((2 * m + 1 - k).factorial : ℚ))
            = ((-1 : ℚ) ^ (k / 2) * (-1 : ℚ) ^ ((2 * m + 1 - k) / 2)) *
                (((Nat.eulerZigzag k : ℚ) / (k.factorial : ℚ)) *
                  ((Nat.eulerZigzag (2 * m + 1 - k) : ℚ) /
                    ((2 * m + 1 - k).factorial : ℚ))) := by ring
          _ = (-1 : ℚ) ^ m *
                (((Nat.eulerZigzag k : ℚ) / (k.factorial : ℚ)) *
                  ((Nat.eulerZigzag (2 * m + 1 - k) : ℚ) /
                    ((2 * m + 1 - k).factorial : ℚ))) := by
              rw [← pow_add, hpow]
          _ = if Even k then (-1 : ℚ) ^ m *
                (((Nat.eulerZigzag k : ℚ) / (k.factorial : ℚ)) *
                  ((Nat.eulerZigzag (2 * m + 1 - k) : ℚ) /
                    ((2 * m + 1 - k).factorial : ℚ))) else 0 := (ite_eq_left hev).symm
      · rw [ite_eq_right (fun h ↦ False.elim (hev h)), zero_mul,
          ite_eq_right (fun h ↦ False.elim (hev h))]
    rw [Finset.sum_congr rfl hterm]
    have hsplit : ∑ k ∈ Finset.range (2 * m + 1 + 1), g k =
        (∑ k ∈ Finset.range (2 * m + 1 + 1), if Even k then g k else 0) +
          (∑ k ∈ Finset.range (2 * m + 1 + 1), if ¬ Even k then g k else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hev : Even k <;> simp [hev]
    have hrefl : ∑ k ∈ Finset.range (2 * m + 1 + 1), (if ¬ Even k then g k else 0) =
        ∑ k ∈ Finset.range (2 * m + 1 + 1), (if Even k then g k else 0) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ 2 * m + 1 := Finset.mem_range_succ_iff.mp hk
      have hev_iff : ¬ Even (2 * m + 1 - k) ↔ Even k := by
        simp only [Nat.even_iff]; omega
      have hsub_sub : 2 * m + 1 - (2 * m + 1 - k) = k := Nat.sub_sub_self hk_le
      have hg_symm : g (2 * m + 1 - k) = g k := by
        dsimp [g]
        rw [hsub_sub, mul_comm]
      by_cases hev : Even k
      · have hodd : ¬ Even (2 * m + 1 - k) := hev_iff.mpr hev
        simp [hev, hodd, hg_symm]
      · have hnot : ¬ ¬ Even (2 * m + 1 - k) := fun h ↦ hev (hev_iff.mp h)
        simp [hev, hnot]
    have hdouble : 2 * (∑ k ∈ Finset.range (2 * m + 1 + 1), if Even k then g k else 0) =
        ∑ k ∈ Finset.range (2 * m + 1 + 1), g k := by
      linarith
    have hsum_g := sum_range_eulerZigzag_div_factorial (by omega : 1 ≤ 2 * m + 1)
    have hhalf : (∑ k ∈ Finset.range (2 * m + 1 + 1), if Even k then g k else 0) =
        (Nat.eulerZigzag (2 * m + 1 + 1) : ℚ) / ((2 * m + 1).factorial : ℚ) := by
      have hdiv2 : 2 * (∑ k ∈ Finset.range (2 * m + 1 + 1), if Even k then g k else 0) =
          2 * ((Nat.eulerZigzag (2 * m + 1 + 1) : ℚ) / ((2 * m + 1).factorial : ℚ)) := by
        rw [hdouble, hsum_g]
        ring
      exact mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0) hdiv2
    have hfactor : (∑ k ∈ Finset.range (2 * m + 1 + 1),
        if Even k then (-1 : ℚ) ^ m * g k else 0) =
        (-1 : ℚ) ^ m * ∑ k ∈ Finset.range (2 * m + 1 + 1), if Even k then g k else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    rw [hfactor, hhalf]
    ring

private lemma two_smul_derivative_altOddPS :
    (2 : ℚ) • PowerSeries.derivative altOddPS = altEvenPS ^ 2 - altOddPS ^ 2 + 1 := by
  ext n
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_derivative, smul_eq_mul, sq, sq,
    map_add, map_sub,
    PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hodd_succ : Odd (m + m + 1) := ⟨m, by omega⟩
    rw [coeff_altOddPS, ite_eq_left hodd_succ]
    have hdiv : (m + m + 1) / 2 = m := by omega
    rw [hdiv]
    have hfac : ((m + m + 1).factorial : ℚ) =
        ((m + m).factorial : ℚ) * ((m + m : ℕ) + 1 : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      push_cast; ring
    have hne : ((m + m : ℕ) + 1 : ℚ) ≠ 0 := by positivity
    have hlhs : 2 * ((-1 : ℚ) ^ m * (Nat.eulerZigzag (m + m + 1) : ℚ) /
        ((m + m + 1).factorial : ℚ) * ((m + m : ℕ) + 1 : ℚ)) =
        (-1 : ℚ) ^ m * (2 * (Nat.eulerZigzag (m + m + 1) : ℚ) / ((m + m).factorial : ℚ)) := by
      rw [hfac]
      field_simp [hne]
    rw [hlhs]
    rcases eq_or_ne m 0 with rfl | hm
    · norm_num [coeff_altEvenPS, coeff_altOddPS]
    · have h1_zero : PowerSeries.coeff (m + m) (1 : PowerSeries ℚ) = 0 := by
        rw [PowerSeries.coeff_one, ite_eq_right (by omega)]
      rw [h1_zero, add_zero]
      let g : ℕ → ℚ := fun k ↦
        ((Nat.eulerZigzag k : ℚ) / (k.factorial : ℚ)) *
          ((Nat.eulerZigzag (m + m - k) : ℚ) / ((m + m - k).factorial : ℚ))
      have hsub : (∑ k ∈ Finset.range (m + m + 1),
            PowerSeries.coeff k altEvenPS * PowerSeries.coeff (m + m - k) altEvenPS) -
          (∑ k ∈ Finset.range (m + m + 1),
            PowerSeries.coeff k altOddPS * PowerSeries.coeff (m + m - k) altOddPS) =
          ∑ k ∈ Finset.range (m + m + 1), (-1 : ℚ) ^ m * g k := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ m + m := Finset.mem_range_succ_iff.mp hk
        rw [coeff_altEvenPS, coeff_altEvenPS, coeff_altOddPS, coeff_altOddPS]
        by_cases hev : Even k
        · have hev2 : Even (m + m - k) := by
            simp only [Nat.even_iff] at hev ⊢; omega
          have hnot1 : ¬ Odd k := Nat.not_odd_iff_even.mpr hev
          have hnot2 : ¬ Odd (m + m - k) := Nat.not_odd_iff_even.mpr hev2
          have hpow : k / 2 + (m + m - k) / 2 = m := by
            simp only [Nat.even_iff] at hev; omega
          rw [ite_eq_left hev, ite_eq_left hev2,
            ite_eq_right (fun h ↦ False.elim (hnot1 h)), zero_mul, sub_zero]
          dsimp [g]
          calc
            ((-1 : ℚ) ^ (k / 2) * (Nat.eulerZigzag k : ℚ) / (k.factorial : ℚ)) *
                ((-1 : ℚ) ^ ((m + m - k) / 2) *
                  (Nat.eulerZigzag (m + m - k) : ℚ) / ((m + m - k).factorial : ℚ))
              = ((-1 : ℚ) ^ (k / 2) * (-1 : ℚ) ^ ((m + m - k) / 2)) *
                  (((Nat.eulerZigzag k : ℚ) / (k.factorial : ℚ)) *
                    ((Nat.eulerZigzag (m + m - k) : ℚ) /
                      ((m + m - k).factorial : ℚ))) := by ring
            _ = (-1 : ℚ) ^ m *
                  (((Nat.eulerZigzag k : ℚ) / (k.factorial : ℚ)) *
                    ((Nat.eulerZigzag (m + m - k) : ℚ) /
                      ((m + m - k).factorial : ℚ))) := by
                rw [← pow_add, hpow]
        · have hodd1 : Odd k := Nat.not_even_iff_odd.mp hev
          have hnot2 : ¬ Even (m + m - k) := by
            simp only [Nat.even_iff] at hev ⊢; omega
          have hodd2 : Odd (m + m - k) := Nat.not_even_iff_odd.mp hnot2
          have hpow : k / 2 + (m + m - k) / 2 + 1 = m := by
            simp only [Nat.even_iff] at hev; omega
          rw [ite_eq_right (fun h ↦ False.elim (hev h)), zero_mul, zero_sub,
            ite_eq_left hodd1, ite_eq_left hodd2]
          dsimp [g]
          calc
            -(((-1 : ℚ) ^ (k / 2) * (Nat.eulerZigzag k : ℚ) / (k.factorial : ℚ)) *
                ((-1 : ℚ) ^ ((m + m - k) / 2) *
                  (Nat.eulerZigzag (m + m - k) : ℚ) / ((m + m - k).factorial : ℚ)))
              = (-1 : ℚ) ^ (k / 2 + (m + m - k) / 2 + 1) *
                  (((Nat.eulerZigzag k : ℚ) / (k.factorial : ℚ)) *
                    ((Nat.eulerZigzag (m + m - k) : ℚ) /
                      ((m + m - k).factorial : ℚ))) := by
                  rw [pow_succ', pow_add]; ring
            _ = (-1 : ℚ) ^ m *
                  (((Nat.eulerZigzag k : ℚ) / (k.factorial : ℚ)) *
                    ((Nat.eulerZigzag (m + m - k) : ℚ) /
                      ((m + m - k).factorial : ℚ))) := by rw [hpow]
      rw [hsub, ← Finset.mul_sum,
        sum_range_eulerZigzag_div_factorial (by omega : 1 ≤ m + m)]
  · have hnot_odd : ¬ Odd (2 * m + 1 + 1) := by
      simp only [Nat.odd_iff]; omega
    rw [coeff_altOddPS, ite_eq_right (fun h ↦ False.elim (hnot_odd h)), zero_mul, mul_zero]
    symm
    have h1_zero : PowerSeries.coeff (2 * m + 1) (1 : PowerSeries ℚ) = 0 := by
      rw [PowerSeries.coeff_one, ite_eq_right (by omega)]
    rw [h1_zero, add_zero]
    have hs1 : ∑ k ∈ Finset.range (2 * m + 1 + 1),
        PowerSeries.coeff k altEvenPS * PowerSeries.coeff (2 * m + 1 - k) altEvenPS = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_le : k ≤ 2 * m + 1 := Finset.mem_range_succ_iff.mp hk
      rw [coeff_altEvenPS, coeff_altEvenPS]
      by_cases hev : Even k
      · have hnot : ¬ Even (2 * m + 1 - k) := by
          simp only [Nat.even_iff] at hev ⊢; omega
        simp [hev, hnot]
      · simp [hev]
    have hs2 : ∑ k ∈ Finset.range (2 * m + 1 + 1),
        PowerSeries.coeff k altOddPS * PowerSeries.coeff (2 * m + 1 - k) altOddPS = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_le : k ≤ 2 * m + 1 := Finset.mem_range_succ_iff.mp hk
      rw [coeff_altOddPS, coeff_altOddPS]
      by_cases hodd : Odd k
      · have hnot : ¬ Odd (2 * m + 1 - k) := by
          simp only [Nat.odd_iff] at hodd ⊢; omega
        simp [hodd, hnot]
      · simp [hodd]
    rw [hs1, hs2, sub_zero]

private lemma eq_zero_of_derivative_eq_neg_mul {f g : PowerSeries ℚ}
    (h0 : PowerSeries.constantCoeff f = 0)
    (hD : PowerSeries.derivative f = -(g * f)) :
    f = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rwa [PowerSeries.coeff_zero_eq_constantCoeff]
    · have hcoeff := congrArg (PowerSeries.coeff m) hD
      rw [PowerSeries.coeff_derivative, map_neg, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
      have hsum : ∑ k ∈ Finset.range (m + 1),
          PowerSeries.coeff k g * PowerSeries.coeff (m - k) f = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkm : m - k < m + 1 := by
          have := Finset.mem_range_succ_iff.mp hk; omega
        rw [ih (m - k) hkm, mul_zero]
      rw [hsum, neg_zero] at hcoeff
      have hne : ((m : ℚ) + 1) ≠ 0 := by positivity
      exact (mul_eq_zero.mp hcoeff).resolve_right hne

private lemma altEvenPS_sq_add_altOddPS_sq : altEvenPS ^ 2 + altOddPS ^ 2 = 1 := by
  suffices h : 1 - (altEvenPS ^ 2 + altOddPS ^ 2) = 0 from sub_eq_zero.mp h |>.symm
  refine eq_zero_of_derivative_eq_neg_mul (g := altOddPS) ?_ ?_
  · simp [constantCoeff_altEvenPS, constantCoeff_altOddPS]
  · have hsm : (2 : ℚ) • PowerSeries.derivative altOddPS =
        (2 : PowerSeries ℚ) * PowerSeries.derivative altOddPS := by
      ext k; simp
    have h1 : PowerSeries.derivative (1 - (altEvenPS ^ 2 + altOddPS ^ 2)) =
        -(2 * (altEvenPS * PowerSeries.derivative altEvenPS) +
          altOddPS * ((2 : ℚ) • PowerSeries.derivative altOddPS)) := by
      rw [map_sub, map_add, Derivation.map_one_eq_zero, zero_sub, sq, sq,
        Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hsm]
      ring
    rw [h1, derivative_altEvenPS, two_smul_derivative_altOddPS]
    ring

private lemma derivative_altOddPS : PowerSeries.derivative altOddPS = altEvenPS ^ 2 := by
  have h1 := two_smul_derivative_altOddPS
  have h2 := altEvenPS_sq_add_altOddPS_sq
  have h3 : (2 : ℚ) • PowerSeries.derivative altOddPS = (2 : ℚ) • altEvenPS ^ 2 := by
    calc
      (2 : ℚ) • PowerSeries.derivative altOddPS = altEvenPS ^ 2 - altOddPS ^ 2 + 1 := h1
      _ = altEvenPS ^ 2 - altOddPS ^ 2 + (altEvenPS ^ 2 + altOddPS ^ 2) := by rw [h2]
      _ = (2 : ℚ) • altEvenPS ^ 2 := by
          ext k; simp [two_mul]
  ext n
  have hn := congrArg (PowerSeries.coeff n) h3
  simp only [PowerSeries.coeff_smul, smul_eq_mul] at hn
  exact mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0) hn

private lemma derivative_cosh_rat :
    PowerSeries.derivative (PowerSeries.cosh ℚ) = PowerSeries.sinh ℚ := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_cosh, PowerSeries.coeff_sinh]
  rcases Nat.even_or_odd n with hev | hodd
  · have hnot : ¬ Even (n + 1) := by
      simp only [Nat.even_iff] at hev ⊢; omega
    have hnot_odd : ¬ Odd n := Nat.not_odd_iff_even.mpr hev
    simp [hnot, hnot_odd]
  · have hev_succ : Even (n + 1) := by
      simp only [Nat.even_iff, Nat.odd_iff] at hodd ⊢; omega
    simp only [hev_succ, hodd, ↓reduceIte, Algebra.algebraMap_self, RingHom.id_apply]
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hne]

private lemma derivative_sinh_rat :
    PowerSeries.derivative (PowerSeries.sinh ℚ) = PowerSeries.cosh ℚ := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_sinh, PowerSeries.coeff_cosh]
  rcases Nat.even_or_odd n with hev | hodd
  · have hodd_succ : Odd (n + 1) := by
      simp only [Nat.even_iff, Nat.odd_iff] at hev ⊢; omega
    simp only [hodd_succ, hev, ↓reduceIte, Algebra.algebraMap_self, RingHom.id_apply]
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  · have hnot : ¬ Odd (n + 1) := by
      simp only [Nat.odd_iff] at hodd ⊢; omega
    have hnot_even : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
    simp [hnot, hnot_even]

private lemma cosh_mul_altOddPS :
    PowerSeries.cosh ℚ * altOddPS = PowerSeries.sinh ℚ := by
  suffices h : PowerSeries.cosh ℚ * altOddPS - PowerSeries.sinh ℚ = 0 from sub_eq_zero.mp h
  refine eq_zero_of_derivative_eq_neg_mul (g := altOddPS) ?_ ?_
  · simp [PowerSeries.constantCoeff_cosh, PowerSeries.constantCoeff_sinh, constantCoeff_altOddPS]
  · rw [map_sub, Derivation.leibniz, derivative_cosh_rat, derivative_altOddPS, derivative_sinh_rat,
      smul_eq_mul, smul_eq_mul]
    have hsq : altEvenPS ^ 2 = 1 - altOddPS ^ 2 :=
      eq_sub_of_add_eq altEvenPS_sq_add_altOddPS_sq
    rw [hsq]
    ring

private lemma cosh_mul_altEvenPS :
    PowerSeries.cosh ℚ * altEvenPS = 1 := by
  suffices h : PowerSeries.cosh ℚ * altEvenPS - 1 = 0 from sub_eq_zero.mp h
  refine eq_zero_of_derivative_eq_neg_mul (g := 0) ?_ ?_
  · simp [PowerSeries.constantCoeff_cosh, constantCoeff_altEvenPS]
  · rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz, derivative_cosh_rat,
      derivative_altEvenPS, smul_eq_mul, smul_eq_mul, ← cosh_mul_altOddPS]
    ring

private lemma altEvenPS_eq_euler : altEvenPS = PowerSeries.euler ℚ := by
  calc
    altEvenPS = 1 * altEvenPS := (one_mul _).symm
    _ = (PowerSeries.euler ℚ * PowerSeries.cosh ℚ) * altEvenPS := by
        rw [PowerSeries.euler_mul_cosh]
    _ = PowerSeries.euler ℚ * (PowerSeries.cosh ℚ * altEvenPS) := mul_assoc _ _ _
    _ = PowerSeries.euler ℚ := by rw [cosh_mul_altEvenPS, mul_one]

private lemma altOddPS_eq_neg_rescaledBernoulli :
    altOddPS = -PowerSeries.rescaledBernoulli ℚ := by
  calc
    altOddPS = 1 * altOddPS := (one_mul _).symm
    _ = (PowerSeries.euler ℚ * PowerSeries.cosh ℚ) * altOddPS := by
        rw [PowerSeries.euler_mul_cosh]
    _ = PowerSeries.euler ℚ * (PowerSeries.cosh ℚ * altOddPS) := mul_assoc _ _ _
    _ = PowerSeries.euler ℚ * PowerSeries.sinh ℚ := by rw [cosh_mul_altOddPS]
    _ = PowerSeries.euler ℚ * (-(PowerSeries.cosh ℚ * PowerSeries.rescaledBernoulli ℚ)) := by
        rw [PowerSeries.cosh_mul_rescaledBernoulli, neg_neg]
    _ = -((PowerSeries.euler ℚ * PowerSeries.cosh ℚ) * PowerSeries.rescaledBernoulli ℚ) := by
        ring
    _ = -PowerSeries.rescaledBernoulli ℚ := by rw [PowerSeries.euler_mul_cosh, one_mul]

/-- Bernoulli-number formula for odd-index alternating permutations:
$A_{2m-1} / (2m-1)! = (-1)^{m+1} 2^{2m} (2^{2m} - 1) B_{2m} / (2m)!$ for all $m \ge 1$. -/
theorem eulerZigzag_odd_eq_bernoulli {m : ℕ} (hm : 1 ≤ m) :
    (Nat.eulerZigzag (2 * m - 1) : ℝ) / ((2 * m - 1).factorial : ℝ) =
      (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m) * ((2 : ℝ) ^ (2 * m) - 1) *
        (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ) := by
  suffices hq : (Nat.eulerZigzag (2 * m - 1) : ℚ) / ((2 * m - 1).factorial : ℚ) =
      (-1 : ℚ) ^ (m + 1) * (2 : ℚ) ^ (2 * m) * ((2 : ℚ) ^ (2 * m) - 1) *
        bernoulli (2 * m) / ((2 * m).factorial : ℚ) by
    have hr := congrArg (algebraMap ℚ ℝ) hq
    simpa using hr
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have hsub : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
  rw [hsub]
  have hcoeff := congrArg (PowerSeries.coeff (2 * r + 1)) altOddPS_eq_neg_rescaledBernoulli
  rw [coeff_altOddPS, ite_eq_left (odd_two_mul_add_one r),
    (by omega : (2 * r + 1) / 2 = r), map_neg,
    PowerSeries.coeff_rescaledBernoulli_two_mul_add_one] at hcoeff
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hcoeff
  have h2m : 2 * r + 2 = 2 * (r + 1) := by omega
  rw [h2m] at hcoeff
  have hpow4 : (4 : ℚ) ^ (r + 1) = (2 : ℚ) ^ (2 * (r + 1)) := by
    rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 (r + 1)]
  have hpow16 : (16 : ℚ) ^ (r + 1) = (2 : ℚ) ^ (2 * (r + 1)) * (2 : ℚ) ^ (2 * (r + 1)) := by
    rw [show (16 : ℚ) = (2 : ℚ) ^ 4 by norm_num, ← pow_mul, ← pow_add]
    congr 1; omega
  have hsign1 : (-1 : ℚ) ^ r * (-1 : ℚ) ^ r = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hsign2 : (-1 : ℚ) ^ (r + 1 + 1) = (-1 : ℚ) ^ r := by
    rw [show r + 1 + 1 = r + 2 by omega, pow_add, neg_one_sq, mul_one]
  calc
    (Nat.eulerZigzag (2 * r + 1) : ℚ) / ((2 * r + 1).factorial : ℚ)
      = (-1 : ℚ) ^ r * ((-1 : ℚ) ^ r *
          (Nat.eulerZigzag (2 * r + 1) : ℚ) / ((2 * r + 1).factorial : ℚ)) := by
        rw [← mul_div_assoc, ← mul_assoc, hsign1, one_mul]
    _ = (-1 : ℚ) ^ r * -(bernoulli (2 * (r + 1)) *
          ((4 : ℚ) ^ (r + 1) - (16 : ℚ) ^ (r + 1)) / ((2 * (r + 1)).factorial : ℚ)) := by
        rw [hcoeff]
    _ = (-1 : ℚ) ^ (r + 1 + 1) * (2 : ℚ) ^ (2 * (r + 1)) *
          ((2 : ℚ) ^ (2 * (r + 1)) - 1) * bernoulli (2 * (r + 1)) /
          ((2 * (r + 1)).factorial : ℚ) := by
        rw [hpow4, hpow16, hsign2]
        ring

/-- Bernoulli-polynomial formula for even-index alternating permutations:
$A_{2m} / (2m)! = (-1)^{m+1} 4^{2m+1} B_{2m+1}(1/4) / (2m+1)!$ for all $m \ge 1$. -/
theorem eulerZigzag_even_eq_bernoulliFun {m : ℕ} (hm : 1 ≤ m) :
    (Nat.eulerZigzag (2 * m) : ℝ) / ((2 * m).factorial : ℝ) =
      (-1 : ℝ) ^ (m + 1) * (4 : ℝ) ^ (2 * m + 1) *
        bernoulliFun (2 * m + 1) (1 / 4) / ((2 * m + 1).factorial : ℝ) := by
  rw [bernoulliFun_eq_aeval]
  suffices hq : (Nat.eulerZigzag (2 * m) : ℚ) / ((2 * m).factorial : ℚ) =
      (-1 : ℚ) ^ (m + 1) * (4 : ℚ) ^ (2 * m + 1) *
        (Polynomial.bernoulli (2 * m + 1)).eval (1 / 4 : ℚ) / ((2 * m + 1).factorial : ℚ) by
    have hr := congrArg (algebraMap ℚ ℝ) hq
    have hev : (((Polynomial.bernoulli (2 * m + 1)).eval (1 / 4 : ℚ) : ℚ) : ℝ) =
        Polynomial.aeval (1 / 4 : ℝ) (Polynomial.bernoulli (2 * m + 1)) := by
      rw [Polynomial.aeval_def, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range]
      push_cast
      rfl
    simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
      Rat.cast_ofNat, Rat.cast_natCast, eq_ratCast] at hr
    rwa [← hev]
  have hcoeff := congrArg (PowerSeries.coeff (2 * m)) altEvenPS_eq_euler
  rw [coeff_altEvenPS, ite_eq_left (even_two_mul m), Nat.mul_div_cancel_left _ (by omega),
    PowerSeries.coeff_euler] at hcoeff
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hcoeff
  have hsign1 : (-1 : ℚ) ^ m * (-1 : ℚ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hA : (Nat.eulerZigzag (2 * m) : ℚ) = (-1 : ℚ) ^ m * eulerNumber (2 * m) := by
    have hfac : ((2 * m).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))
    have h1 := div_eq_div_iff hfac hfac |>.mp hcoeff
    have h2 := mul_right_cancel₀ hfac h1
    calc
      (Nat.eulerZigzag (2 * m) : ℚ)
        = (-1 : ℚ) ^ m * ((-1 : ℚ) ^ m * (Nat.eulerZigzag (2 * m) : ℚ)) := by
          rw [← mul_assoc, hsign1, one_mul]
      _ = (-1 : ℚ) ^ m * eulerNumber (2 * m) := by rw [h2]
  have heuler : eulerNumber (2 * m) =
      -((2 : ℚ) ^ (4 * m + 2) / (2 * (m : ℚ) + 1)) *
        (Polynomial.bernoulli (2 * m + 1)).eval (1 / 4 : ℚ) := by
    rw [eulerNumber_def, Polynomial.eval_euler]
    have hhalf_zero : (Polynomial.bernoulli (2 * m + 1)).eval ((1 / 2 : ℚ) / 2) =
        (Polynomial.bernoulli (2 * m + 1)).eval (1 / 4 : ℚ) := by norm_num
    have hber_half : (Polynomial.bernoulli (2 * m + 1)).eval (1 / 2 : ℚ) = 0 := by
      have hreal : (((Polynomial.bernoulli (2 * m + 1)).eval (1 / 2 : ℚ) : ℚ) : ℝ) =
          bernoulliFun (2 * m + 1) (1 / 2) := by
        rw [bernoulliFun_eq_aeval, Polynomial.aeval_def, Polynomial.eval_eq_sum_range,
          Polynomial.eval₂_eq_sum_range]
        push_cast
        rfl
      have heval_half := bernoulliFun_eval_half (2 * m + 1)
      rw [bernoulli_eq_zero_of_odd (odd_two_mul_add_one m) (by omega), Rat.cast_zero,
        mul_zero] at heval_half
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, heval_half, Rat.cast_eq_zero] at hreal
      exact hreal
    rw [hhalf_zero, hber_half, zero_sub]
    have hpow : (2 : ℚ) ^ (2 * m) * ((2 : ℚ) / (2 * (m : ℚ) + 1) * (2 : ℚ) ^ (2 * m + 1)) =
        (2 : ℚ) ^ (4 * m + 2) / (2 * (m : ℚ) + 1) := by
      have hexp : (2 : ℚ) ^ (2 * m) * (2 : ℚ) * (2 : ℚ) ^ (2 * m + 1) = (2 : ℚ) ^ (4 * m + 2) := by
        rw [← pow_succ, ← pow_add]
        congr 1; omega
      calc
        (2 : ℚ) ^ (2 * m) * ((2 : ℚ) / (2 * (m : ℚ) + 1) * (2 : ℚ) ^ (2 * m + 1))
          = ((2 : ℚ) ^ (2 * m) * (2 : ℚ) * (2 : ℚ) ^ (2 * m + 1)) / (2 * (m : ℚ) + 1) := by ring
        _ = (2 : ℚ) ^ (4 * m + 2) / (2 * (m : ℚ) + 1) := by rw [hexp]
    push_cast
    calc
      (2 : ℚ) ^ (2 * m) * (2 / (2 * (m : ℚ) + 1) *
          -((2 : ℚ) ^ (2 * m + 1) * (Polynomial.bernoulli (2 * m + 1)).eval (1 / 4)))
        = -((2 : ℚ) ^ (2 * m) * ((2 : ℚ) / (2 * (m : ℚ) + 1) * (2 : ℚ) ^ (2 * m + 1))) *
            (Polynomial.bernoulli (2 * m + 1)).eval (1 / 4) := by ring
      _ = -((2 : ℚ) ^ (4 * m + 2) / (2 * (m : ℚ) + 1)) *
            (Polynomial.bernoulli (2 * m + 1)).eval (1 / 4) := by rw [hpow]
  have h4pow : (4 : ℚ) ^ (2 * m + 1) = (2 : ℚ) ^ (4 * m + 2) := by
    rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul]
    congr 1; omega
  have hfac_succ : ((2 * m + 1).factorial : ℚ) = ((2 * m).factorial : ℚ) * (2 * (m : ℚ) + 1) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    push_cast; ring
  have hne_fac : ((2 * m).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))
  have hne_den : (2 * (m : ℚ) + 1) ≠ 0 := by positivity
  rw [hA, heuler, h4pow, hfac_succ, pow_succ']
  field_simp [hne_fac, hne_den]
  ring

/-- André's alternating odd-power series identity:
$\sum_{k=0}^\infty \frac{(-1)^k}{(2k+1)^{2m+1}} = \frac{A_{2m} / (2m)!}{2 (2/\pi)^{2m+1}}$
for all $m \ge 1$, where $A_{2m} = \mathrm{eulerZigzag}(2m)$. -/
theorem andre_series_even {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k / (2 * k + 1 : ℝ) ^ (2 * m + 1))
      (((Nat.eulerZigzag (2 * m) : ℝ) / ((2 * m).factorial : ℝ)) /
        (2 * (2 / Real.pi) ^ (2 * m + 1))) := by
  have hsin := hasSum_one_div_nat_pow_mul_sin (k := m) (by omega)
    (by norm_num : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsum_val : (-1 : ℝ) ^ (m + 1) * (2 * Real.pi) ^ (2 * m + 1) / 2 /
      ((2 * m + 1).factorial : ℝ) *
      (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * m + 1))).eval (1 / 4) =
      ((Nat.eulerZigzag (2 * m) : ℝ) / ((2 * m).factorial : ℝ)) /
        (2 * (2 / Real.pi) ^ (2 * m + 1)) := by
    have hber : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * m + 1))).eval (1 / 4) =
        bernoulliFun (2 * m + 1) (1 / 4) := by
      rw [bernoulliFun_eq_aeval, Polynomial.aeval_def, Polynomial.eval_map]
    rw [hber, eulerZigzag_even_eq_bernoulliFun hm]
    have h4pow : (4 : ℝ) ^ (2 * m + 1) = (2 : ℝ) ^ (2 * m + 1) * (2 : ℝ) ^ (2 * m + 1) := by
      rw [show (4 : ℝ) = (2 : ℝ) * 2 by norm_num, mul_pow]
    rw [mul_pow, div_pow, h4pow]
    have h2 : (2 : ℝ) ^ (2 * m + 1) ≠ 0 := by positivity
    have hpi : Real.pi ^ (2 * m + 1) ≠ 0 := pow_ne_zero _ hpi_ne
    have hfac : ((2 * m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [h2, hpi, hfac]
  rw [hsum_val] at hsin
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun a b h ↦ by
    dsimp only at h; omega
  have hsin_odd : HasSum (fun k : ℕ ↦ 1 / ((2 * k + 1 : ℕ) : ℝ) ^ (2 * m + 1) *
      Real.sin (2 * Real.pi * ((2 * k + 1 : ℕ) : ℝ) * (1 / 4)))
      (((Nat.eulerZigzag (2 * m) : ℝ) / ((2 * m).factorial : ℝ)) /
        (2 * (2 / Real.pi) ^ (2 * m + 1))) := by
    refine (hinj.hasSum_iff ?_).mpr hsin
    intro n hn
    simp only [Set.mem_range] at hn
    rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hang : 2 * Real.pi * ((r + r : ℕ) : ℝ) * (1 / 4) = (r : ℝ) * Real.pi := by
        push_cast; ring
      rw [hang, Real.sin_nat_mul_pi, mul_zero]
    · exact absurd ⟨r, by omega⟩ hn
  refine hsin_odd.congr_fun fun k ↦ ?_
  have hcast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hang : 2 * Real.pi * (2 * (k : ℝ) + 1) * (1 / 4) = (k : ℝ) * Real.pi + Real.pi / 2 := by
    ring
  rw [hang, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
  ring

/-- André's even-power odd-reciprocal series identity:
$\sum_{k=0}^\infty \frac{1}{(2k+1)^{2m}} = \frac{A_{2m-1} / (2m-1)!}{2 (2/\pi)^{2m}}$
for all $m \ge 1$, where $A_{2m-1} = \mathrm{eulerZigzag}(2m - 1)$. -/
theorem andre_series_odd {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / (2 * k + 1 : ℝ) ^ (2 * m))
      (((Nat.eulerZigzag (2 * m - 1) : ℝ) / ((2 * m - 1).factorial : ℝ)) /
        (2 * (2 / Real.pi) ^ (2 * m))) := by
  have hzeta := hasSum_zeta_nat (k := m) (by omega)
  let Z : ℝ := (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) *
      (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ)
  change HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 * m)) Z at hzeta
  have hinjEven : Function.Injective (fun r : ℕ ↦ 2 * r) := fun a b h ↦ by
    dsimp only at h; omega
  have heven : HasSum (fun n : ℕ ↦ if Even n then 1 / (n : ℝ) ^ (2 * m) else 0)
      ((1 / (2 : ℝ) ^ (2 * m)) * Z) := by
    refine (hinjEven.hasSum_iff ?_).mp ?_
    · intro n hn
      simp only [Set.mem_range] at hn
      have hnot : ¬ Even n := by
        rintro ⟨r, rfl⟩
        exact hn ⟨r, by omega⟩
      rw [ite_eq_right (fun h ↦ False.elim (hnot h))]
    · have hscaled := hzeta.mul_left (1 / (2 : ℝ) ^ (2 * m))
      refine hscaled.congr_fun fun r ↦ ?_
      change (if Even (2 * r) then 1 / ((2 * r : ℕ) : ℝ) ^ (2 * m) else 0) = _
      rw [ite_eq_left (even_two_mul r)]
      simp only [Nat.cast_mul, Nat.cast_ofNat, mul_pow]
      ring
  have hodd_all : HasSum (fun n : ℕ ↦ if ¬ Even n then 1 / (n : ℝ) ^ (2 * m) else 0)
      (Z - (1 / (2 : ℝ) ^ (2 * m)) * Z) := by
    have hsub := hzeta.sub heven
    refine hsub.congr_fun fun n ↦ ?_
    by_cases hev : Even n <;> simp [hev]
  have hinjOdd : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun a b h ↦ by
    dsimp only at h; omega
  have hodd : HasSum (fun k : ℕ ↦ (1 : ℝ) / (2 * k + 1 : ℝ) ^ (2 * m))
      (Z - (1 / (2 : ℝ) ^ (2 * m)) * Z) := by
    have hodd' : HasSum (fun k : ℕ ↦ if ¬ Even (2 * k + 1) then
        1 / ((2 * k + 1 : ℕ) : ℝ) ^ (2 * m) else 0) (Z - (1 / (2 : ℝ) ^ (2 * m)) * Z) := by
      refine (hinjOdd.hasSum_iff ?_).mpr hodd_all
      intro n hn
      simp only [Set.mem_range] at hn
      rcases Nat.even_or_odd n with hev | ⟨r, rfl⟩
      · rw [ite_eq_right (fun h ↦ False.elim (h hev))]
      · exact absurd ⟨r, by omega⟩ hn
    refine hodd'.congr_fun fun k ↦ ?_
    have hnot : ¬ Even (2 * k + 1) := by simp only [Nat.even_iff]; omega
    rw [ite_eq_left hnot]
    push_cast
    rfl
  have hval : Z - (1 / (2 : ℝ) ^ (2 * m)) * Z =
      ((Nat.eulerZigzag (2 * m - 1) : ℝ) / ((2 * m - 1).factorial : ℝ)) /
        (2 * (2 / Real.pi) ^ (2 * m)) := by
    rw [eulerZigzag_odd_eq_bernoulli hm]
    dsimp [Z]
    have h2sub : (2 : ℝ) ^ (2 * m) = (2 : ℝ) * (2 : ℝ) ^ (2 * m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [div_pow, h2sub]
    have h2 : (2 : ℝ) ^ (2 * m - 1) ≠ 0 := by positivity
    have hpi : Real.pi ^ (2 * m) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
    have hfac : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [h2, hpi, hfac]
  rwa [hval] at hodd

/-! ### Lemma 4.5 (`lem:An-bound`) -/

private lemma alternating_odd_series_le_one {m : ℕ} (hm : 1 ≤ m) :
    ((Nat.eulerZigzag (2 * m) : ℝ) / ((2 * m).factorial : ℝ)) /
      (2 * (2 / Real.pi) ^ (2 * m + 1)) ≤ 1 := by
  have hsum := andre_series_even hm
  let a : ℕ → ℝ := fun k ↦ 1 / (2 * (k : ℝ) + 1) ^ (2 * m + 1)
  have ha_anti : Antitone a := by
    intro i j hij
    dsimp [a]
    gcongr
  have hodd_sum : ∀ M : ℕ,
      ∑ k ∈ Finset.range (2 * M + 1), (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ (2 * m + 1) ≤ 1 := by
    intro M
    induction M with
    | zero =>
      simp
    | succ M ih =>
      rw [show 2 * (M + 1) + 1 = 2 * M + 1 + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
      have hpair : (-1 : ℝ) ^ (2 * M + 1) / (2 * ((2 * M + 1 : ℕ) : ℝ) + 1) ^ (2 * m + 1) +
          (-1 : ℝ) ^ (2 * M + 2) / (2 * ((2 * M + 2 : ℕ) : ℝ) + 1) ^ (2 * m + 1) ≤ 0 := by
        have hodd : (-1 : ℝ) ^ (2 * M + 1) = -1 := Odd.neg_one_pow ⟨M, by omega⟩
        have heven : (-1 : ℝ) ^ (2 * M + 2) = 1 := Even.neg_one_pow ⟨M + 1, by omega⟩
        rw [hodd, heven, neg_div]
        have hle := ha_anti (by omega : 2 * M + 1 ≤ 2 * M + 2)
        dsimp [a] at hle
        linarith
      linarith
  have htend := hsum.tendsto_sum_nat
  have hsub : Filter.Tendsto
      (fun M : ℕ ↦ ∑ k ∈ Finset.range (2 * M + 1),
        (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ (2 * m + 1))
      Filter.atTop (nhds (((Nat.eulerZigzag (2 * m) : ℝ) / ((2 * m).factorial : ℝ)) /
        (2 * (2 / Real.pi) ^ (2 * m + 1)))) :=
    htend.comp (Filter.tendsto_atTop_mono (fun M : ℕ ↦ (by omega : M ≤ 2 * M + 1))
      Filter.tendsto_id)
  exact le_of_tendsto hsub (Filter.Eventually.of_forall hodd_sum)

private lemma odd_reciprocal_series_le_three_halves {m : ℕ} (hm : 1 ≤ m) :
    ((Nat.eulerZigzag (2 * m - 1) : ℝ) / ((2 * m - 1).factorial : ℝ)) /
      (2 * (2 / Real.pi) ^ (2 * m)) ≤ 3 / 2 := by
  have hsum := andre_series_odd hm
  have hzeta2 := hasSum_zeta_two
  let g : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else if n = 1 then 1 else if n = 2 then 0 else 1 / (n : ℝ) ^ 2
  have hg_sum : HasSum g (Real.pi ^ 2 / 6 - 1 / 4) := by
    have h2 : HasSum (fun n : ℕ ↦ if n = 2 then (1 / (2 : ℝ) ^ 2 : ℝ) else 0) (1 / 4) := by
      convert hasSum_single 2 (fun n hn ↦ ite_eq_right (fun h ↦ False.elim (hn h))) using 1
      norm_num
    have hsub := hzeta2.sub h2
    refine hsub.congr_fun fun n ↦ ?_
    rcases n with _ | _ | _ | n <;> simp [g]
  let f : ℕ → ℝ := fun n ↦ if Odd n then (1 : ℝ) / (n : ℝ) ^ (2 * m) else 0
  have hinjOdd : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun a b h ↦ by
    dsimp only at h; omega
  have hf_sum : HasSum f
      (((Nat.eulerZigzag (2 * m - 1) : ℝ) / ((2 * m - 1).factorial : ℝ)) /
        (2 * (2 / Real.pi) ^ (2 * m))) := by
    refine (hinjOdd.hasSum_iff ?_).mp ?_
    · intro n hn
      simp only [Set.mem_range] at hn
      have hnot : ¬ Odd n := fun ⟨r, hr⟩ ↦ hn ⟨r, by omega⟩
      exact ite_eq_right (fun h ↦ False.elim (hnot h))
    · refine hsum.congr_fun fun k ↦ ?_
      dsimp [f]
      rw [ite_eq_left (odd_two_mul_add_one k)]
      push_cast
      rfl
  have hdom : ∀ n : ℕ, f n ≤ g n := by
    intro n
    rcases n with _ | _ | _ | n
    · simp [f, g]
    · simp [f, g]
    · have hnot : ¬ Odd 2 := by simp [Nat.odd_iff]
      simp [f, g, hnot]
    · have hne0 : n + 3 ≠ 0 := by omega
      have hne1 : n + 3 ≠ 1 := by omega
      have hne2 : n + 3 ≠ 2 := by omega
      simp only [f, g, hne0, hne1, hne2, ↓reduceIte]
      by_cases hodd : Odd (n + 3)
      · rw [ite_eq_left hodd]
        have hbase : (1 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by
          norm_cast; omega
        have hexp : 2 ≤ 2 * m := by omega
        have hpow : ((n + 3 : ℕ) : ℝ) ^ 2 ≤ ((n + 3 : ℕ) : ℝ) ^ (2 * m) :=
          pow_le_pow_right₀ hbase hexp
        exact one_div_le_one_div_of_le (by positivity) hpow
      · rw [ite_eq_right (fun h ↦ False.elim (hodd h))]
        positivity
  have hle_pi : ((Nat.eulerZigzag (2 * m - 1) : ℝ) / ((2 * m - 1).factorial : ℝ)) /
      (2 * (2 / Real.pi) ^ (2 * m)) ≤ Real.pi ^ 2 / 6 - 1 / 4 :=
    hasSum_le hdom hf_sum hg_sum
  have hpi_bound : Real.pi ^ 2 / 6 - 1 / 4 ≤ 3 / 2 := by
    have hpi_lt := Real.pi_lt_d2
    have hpi_pos := Real.pi_pos
    nlinarith
  exact hle_pi.trans hpi_bound

/-- For every integer $n \ge 1$, the Euler zigzag number $A_n = \mathrm{eulerZigzag}(n)$
counting up-down alternating permutations of length $n$ satisfies
$$\frac{A_n}{n!} \le 3 \left(\frac{2}{\pi}\right)^{n+1}.$$ -/
theorem eulerZigzag_div_factorial_le {n : ℕ} (hn : 1 ≤ n) :
    (Nat.eulerZigzag n : ℝ) / (n.factorial : ℝ) ≤ 3 * (2 / Real.pi) ^ (n + 1) := by
  have hpi_pos : 0 < 2 / Real.pi := div_pos zero_lt_two Real.pi_pos
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    rw [← two_mul]
    have hden_pos : 0 < 2 * (2 / Real.pi) ^ (2 * m + 1) := by positivity
    have hle := alternating_odd_series_le_one hm
    rw [div_le_iff₀ hden_pos] at hle
    calc
      (Nat.eulerZigzag (2 * m) : ℝ) / ((2 * m).factorial : ℝ)
        ≤ 1 * (2 * (2 / Real.pi) ^ (2 * m + 1)) := hle
      _ ≤ 3 * (2 / Real.pi) ^ (2 * m + 1) := by linarith
  · have hm : 1 ≤ m + 1 := by omega
    have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have hexp : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    have hden_pos : 0 < 2 * (2 / Real.pi) ^ (2 * (m + 1)) := by positivity
    have hle := odd_reciprocal_series_le_three_halves hm
    rw [hsub, div_le_iff₀ hden_pos] at hle
    calc
      (Nat.eulerZigzag (2 * m + 1) : ℝ) / ((2 * m + 1).factorial : ℝ)
        ≤ 3 / 2 * (2 * (2 / Real.pi) ^ (2 * (m + 1))) := hle
      _ = 3 * (2 / Real.pi) ^ (2 * m + 1 + 1) := by rw [hexp]; ring

end Papers.arxiv_2012_05198
