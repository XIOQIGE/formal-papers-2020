module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Altug Alkan, Nathan Fox, Orhan Ozgur Aybar,
   Zehra Akdeniz, "On Some Solutions to Hofstadter's $V$-Recurrence", arXiv:2002.03396,
   https://arxiv.org/abs/2002.03396v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter

import Mathlib.Tactic.Ring

/-!
# Foundational Nested Recurrence and Golomb-Like Definitions

This module formalizes under standard Lean axioms the foundational nested recurrence definitions,
liveness and slowness properties, shift invariance, and Golomb-like recurrence systems studied by
Altug Alkan, Nathan Fox, Orhan Ozgur Aybar, and Zehra Akdeniz in "On Some Solutions to Hofstadter's
$V$-Recurrence" (`arXiv:2002.03396v1`).

## Main declarations

- `Papers.arxiv_2002_03396.generateQrs`, `Papers.arxiv_2002_03396.generateQ`,
  `Papers.arxiv_2002_03396.hofstadterQ`, `Papers.arxiv_2002_03396.generateV`,
  `Papers.arxiv_2002_03396.hofstadterV`, `Papers.arxiv_2002_03396.generateH`: 1-indexed
  partial evaluation of the two-parameter Hofstadter-Huber nested recurrence $Q_{r,s}$ and its
  specializations $Q = Q_{1,2}$, $V = Q_{1,4}$, and $H = Q_{2,3}$, with step-evaluation,
  step-inversion, and prefix-extension theorems.
- `Papers.arxiv_2002_03396.IsInfiniteSeq`, `Papers.arxiv_2002_03396.SeqDies`,
  `Papers.arxiv_2002_03396.IsSlowSeq`, `Papers.arxiv_2002_03396.IsTotalQrsSolutionFrom`,
  `Papers.arxiv_2002_03396.isTotalQrsSolutionFrom_shift`: liveness, mortality persistence,
  slowness monotonicity and intermediate-value surjectivity, and shift invariance of nested
  recurrences.
- `Papers.arxiv_2002_03396.golombFG`, `Papers.arxiv_2002_03396.golombF`,
  `Papers.arxiv_2002_03396.golombG`, `Papers.arxiv_2002_03396.golombIntFG`,
  `Papers.arxiv_2002_03396.golombIntF`, `Papers.arxiv_2002_03396.golombIntG`,
  `Papers.arxiv_2002_03396.IsGolombLikeSolution`,
  `Papers.arxiv_2002_03396.HasGolombAsymptoticGrowth`,
  `Papers.arxiv_2002_03396.GolombLikeAsymptoticConjecture`: 1-indexed Golomb-like systems over
  rational and integer initial conditions, cast compatibility, step-characterization and
  prefix-extension APIs, and the $\sqrt{(d_f + d_g)n}$ asymptotic growth conjecture.

## Source correspondence

- `AANFOOAZA_Vpaper.tex` (`arXiv:2002.03396v1`), Section 1
  (lines 323-332): $Q$-sequence, two-parameter Hofstadter-Huber recurrence $Q_{r,s}$,
  $V$-recurrence, $H$-recurrence, mortality ("dies"), and slow sequences.
- `AANFOOAZA_Vpaper.tex` (`arXiv:2002.03396v1`), Section 3 &
  Section 3.1 (lines 496-532, 703): shift invariance of nested recurrences, Definition 4
  (Golomb-like systems), and Conjecture 1 (asymptotic growth conjecture).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2002_03396

/-! ### Two-parameter Hofstadter-Huber nested recurrence -/

/-- Partial 1-indexed sequence generated from initial condition list `ic` by the two-parameter
Hofstadter-Huber nested recurrence
$Q_{r,s}(n) = Q_{r,s}(n - Q_{r,s}(n - r)) + Q_{r,s}(n - Q_{r,s}(n - s))$.
Returns `none` at index `0` and whenever a required lag or parent index is undefined or falls
outside `{1, ..., n - 1}`. -/
def generateQrs (r s : ℕ) (ic : List ℤ) : ℕ → Option ℤ
  | 0 => none
  | n + 1 =>
    if n + 1 ≤ ic.length then ic[n]?
    else if r = 0 ∨ s = 0 ∨ n + 1 ≤ r ∨ n + 1 ≤ s then none
    else
      match generateQrs r s ic (n + 1 - r), generateQrs r s ic (n + 1 - s) with
      | some v₁, some v₂ =>
        let p₁ : ℤ := ((n + 1 : ℕ) : ℤ) - v₁
        let p₂ : ℤ := ((n + 1 : ℕ) : ℤ) - v₂
        if hp : 1 ≤ p₁ ∧ p₁ < ((n + 1 : ℕ) : ℤ) ∧ 1 ≤ p₂ ∧ p₂ < ((n + 1 : ℕ) : ℤ) then
          have hp₁ : p₁.toNat < n + 1 := (Int.toNat_lt (by omega)).2 hp.2.1
          have hp₂ : p₂.toNat < n + 1 := (Int.toNat_lt (by omega)).2 hp.2.2.2
          match generateQrs r s ic p₁.toNat, generateQrs r s ic p₂.toNat with
          | some u₁, some u₂ => some (u₁ + u₂)
          | _, _ => none
        else none
      | _, _ => none
termination_by n => n
decreasing_by all_goals omega

/-- Partial 1-indexed sequence generated from `ic` by Hofstadter's $Q$-recurrence $Q_{1,2}$. -/
def generateQ (ic : List ℤ) : ℕ → Option ℤ := generateQrs 1 2 ic

/-- Hofstadter's classical $Q$-sequence with initial condition `[1, 1]`. -/
def hofstadterQ : ℕ → Option ℤ := generateQ [1, 1]

/-- Partial 1-indexed sequence generated from `ic` by Hofstadter's $V$-recurrence $Q_{1,4}$. -/
def generateV (ic : List ℤ) : ℕ → Option ℤ := generateQrs 1 4 ic

/-- The classical slow Hofstadter $V$-sequence with initial condition `[1, 1, 1, 1]`. -/
def hofstadterV : ℕ → Option ℤ := generateV [1, 1, 1, 1]

/-- Partial 1-indexed sequence generated from `ic` by the companion $H$-recurrence $Q_{2,3}$. -/
def generateH (ic : List ℤ) : ℕ → Option ℤ := generateQrs 2 3 ic

/-- Unfolding identity for `generateQ`. -/
theorem generateQ_def (ic : List ℤ) : generateQ ic = generateQrs 1 2 ic := by rfl
/-- Pointwise unfolding identity for `generateQ`. -/
theorem generateQ_apply (ic : List ℤ) (n : ℕ) : generateQ ic n = generateQrs 1 2 ic n := by rfl
/-- Unfolding identity for `hofstadterQ`. -/
theorem hofstadterQ_def : hofstadterQ = generateQ [1, 1] := by rfl
/-- Unfolding identity for `generateV`. -/
theorem generateV_def (ic : List ℤ) : generateV ic = generateQrs 1 4 ic := by rfl
/-- Pointwise unfolding identity for `generateV`. -/
theorem generateV_apply (ic : List ℤ) (n : ℕ) : generateV ic n = generateQrs 1 4 ic n := by rfl
/-- Unfolding identity for `hofstadterV`. -/
theorem hofstadterV_def : hofstadterV = generateV [1, 1, 1, 1] := by rfl
/-- Unfolding identity for `generateH`. -/
theorem generateH_def (ic : List ℤ) : generateH ic = generateQrs 2 3 ic := by rfl
/-- Pointwise unfolding identity for `generateH`. -/
theorem generateH_apply (ic : List ℤ) (n : ℕ) : generateH ic n = generateQrs 2 3 ic n := by rfl
/-- Every 1-indexed `generateQrs` sequence evaluates to `none` at index `0`. -/
@[simp] theorem generateQrs_zero (r s : ℕ) (ic : List ℤ) : generateQrs r s ic 0 = none := by
  rw [generateQrs]
/-- `generateQ` evaluates to `none` at index `0`. -/
@[simp] theorem generateQ_zero (ic : List ℤ) : generateQ ic 0 = none := generateQrs_zero 1 2 ic
/-- `hofstadterQ` evaluates to `none` at index `0`. -/
@[simp] theorem hofstadterQ_zero : hofstadterQ 0 = none := generateQ_zero [1, 1]
/-- `generateV` evaluates to `none` at index `0`. -/
@[simp] theorem generateV_zero (ic : List ℤ) : generateV ic 0 = none := generateQrs_zero 1 4 ic
/-- `hofstadterV` evaluates to `none` at index `0`. -/
@[simp] theorem hofstadterV_zero : hofstadterV 0 = none := generateV_zero [1, 1, 1, 1]
/-- `generateH` evaluates to `none` at index `0`. -/
@[simp] theorem generateH_zero (ic : List ℤ) : generateH ic 0 = none := generateQrs_zero 2 3 ic

/-- Initial-segment lookup for `generateQrs` on `1 ≤ n ≤ ic.length`. -/
theorem generateQrs_of_le_length (r s : ℕ) (ic : List ℤ) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : n ≤ ic.length) : generateQrs r s ic n = ic[n - 1]? := by
  cases n with | zero => omega | succ k => rw [generateQrs]; simp [hn]
/-- Initial-segment evaluation of `generateQrs` as `some (ic[n - 1])` for `1 ≤ n ≤ ic.length`. -/
theorem generateQrs_eq_some_getElem (r s : ℕ) (ic : List ℤ) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : n ≤ ic.length) : generateQrs r s ic n = some (ic[n - 1]'(by omega)) := by
  rw [generateQrs_of_le_length r s ic hn1 hn, List.getElem?_eq_getElem (by omega)]
/-- Initial-segment lookup for `generateV` on `1 ≤ n ≤ ic.length`. -/
theorem generateV_of_le_length (ic : List ℤ) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ ic.length) :
    generateV ic n = ic[n - 1]? := generateQrs_of_le_length 1 4 ic hn1 hn
/-- Initial-segment evaluation of `generateV` as `some (ic[n - 1])`. -/
theorem generateV_eq_some_getElem (ic : List ℤ) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ ic.length) :
    generateV ic n = some (ic[n - 1]'(by omega)) := generateQrs_eq_some_getElem 1 4 ic hn1 hn
/-- Initial-segment lookup for `generateH` on `1 ≤ n ≤ ic.length`. -/
theorem generateH_of_le_length (ic : List ℤ) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ ic.length) :
    generateH ic n = ic[n - 1]? := generateQrs_of_le_length 2 3 ic hn1 hn
/-- Initial-segment evaluation of `generateH` as `some (ic[n - 1])`. -/
theorem generateH_eq_some_getElem (ic : List ℤ) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ ic.length) :
    generateH ic n = some (ic[n - 1]'(by omega)) := generateQrs_eq_some_getElem 2 3 ic hn1 hn

/-- Step unfolding equation for `generateQrs` strictly past the initial condition list. -/
theorem generateQrs_of_lt_length {r s : ℕ} (ic : List ℤ) {n : ℕ} (hlen : ic.length < n) :
    generateQrs r s ic n =
      if r = 0 ∨ s = 0 ∨ n ≤ r ∨ n ≤ s then none
      else
        (generateQrs r s ic (n - r)).bind fun v₁ =>
          (generateQrs r s ic (n - s)).bind fun v₂ =>
            let p₁ : ℤ := (n : ℤ) - v₁
            let p₂ : ℤ := (n : ℤ) - v₂
            if 1 ≤ p₁ ∧ p₁ < (n : ℤ) ∧ 1 ≤ p₂ ∧ p₂ < (n : ℤ) then
              (generateQrs r s ic p₁.toNat).bind fun u₁ =>
                (generateQrs r s ic p₂.toNat).map fun u₂ => u₁ + u₂
            else none := by
  cases n with
  | zero => omega
  | succ k =>
    have hnotle : ¬ k + 1 ≤ ic.length := by omega
    rw [generateQrs]; simp only [hnotle, ↓reduceIte]
    split_ifs with hlag
    · rfl
    · cases generateQrs r s ic (k + 1 - r) with
      | none => rfl
      | some v₁ =>
        cases generateQrs r s ic (k + 1 - s) with
        | none => rfl
        | some v₂ =>
          dsimp only [Option.bind]
          split_ifs with hp
          · cases generateQrs r s ic (((k + 1 : ℕ) : ℤ) - v₁).toNat <;>
              cases generateQrs r s ic (((k + 1 : ℕ) : ℤ) - v₂).toNat <;> rfl
          · rfl

/-- Exact step characterization for `generateQrs` at indices `n > ic.length`. -/
theorem generateQrs_step_iff {r s : ℕ} {ic : List ℤ} {n : ℕ} {val : ℤ} (hlen : ic.length < n) :
    generateQrs r s ic n = some val ↔
      0 < r ∧ 0 < s ∧ r < n ∧ s < n ∧
        ∃ v₁ v₂ u₁ u₂ : ℤ,
          generateQrs r s ic (n - r) = some v₁ ∧ generateQrs r s ic (n - s) = some v₂ ∧
          1 ≤ (n : ℤ) - v₁ ∧ (n : ℤ) - v₁ < (n : ℤ) ∧
          1 ≤ (n : ℤ) - v₂ ∧ (n : ℤ) - v₂ < (n : ℤ) ∧
          generateQrs r s ic ((n : ℤ) - v₁).toNat = some u₁ ∧
          generateQrs r s ic ((n : ℤ) - v₂).toNat = some u₂ ∧ val = u₁ + u₂ := by
  rw [generateQrs_of_lt_length ic hlen]
  split_ifs with hlag
  · constructor
    · intro h; cases h
    · intro; omega
  · have hbounds : 0 < r ∧ 0 < s ∧ r < n ∧ s < n := by omega
    refine ⟨fun h => ⟨hbounds.1, hbounds.2.1, hbounds.2.2.1, hbounds.2.2.2, ?_⟩, ?_⟩
    · rcases h₁ : generateQrs r s ic (n - r) with _ | v₁
      · simp [h₁] at h
      · rcases h₂ : generateQrs r s ic (n - s) with _ | v₂
        · simp [h₁, h₂] at h
        · simp only [h₁, h₂, Option.bind_some] at h
          by_cases hp : 1 ≤ (n : ℤ) - v₁ ∧ (n : ℤ) - v₁ < (n : ℤ) ∧
              1 ≤ (n : ℤ) - v₂ ∧ (n : ℤ) - v₂ < (n : ℤ)
          · rw [ite_eq_left hp] at h
            rcases hu₁ : generateQrs r s ic ((n : ℤ) - v₁).toNat with _ | u₁
            · simp [hu₁] at h
            · rcases hu₂ : generateQrs r s ic ((n : ℤ) - v₂).toNat with _ | u₂
              · simp [hu₁, hu₂] at h
              · simp only [hu₁, hu₂, Option.bind_some, Option.map_some, Option.some.injEq] at h
                exact ⟨v₁, v₂, u₁, u₂, rfl, rfl, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2,
                  hu₁, hu₂, h.symm⟩
          · rw [ite_eq_right hp] at h; cases h
    · rintro ⟨_, _, _, _, v₁, v₂, u₁, u₂, h₁, h₂, hp₁a, hp₁b, hp₂a, hp₂b, hu₁, hu₂, rfl⟩
      rw [h₁, Option.bind_some, h₂, Option.bind_some]; dsimp only
      split_ifs with hp
      · rw [hu₁, Option.bind_some, hu₂, Option.map_some]
      · exfalso; exact hp ⟨hp₁a, hp₁b, hp₂a, hp₂b⟩

/-- Step-introduction rule for `generateQrs` past the initial condition list. -/
theorem generateQrs_eq_some_of_step {r s : ℕ} {ic : List ℤ} {n : ℕ} {v₁ v₂ u₁ u₂ : ℤ}
    (hlen : ic.length < n) (hr0 : 0 < r) (hs0 : 0 < s) (hr : r < n) (hs : s < n)
    (hv₁ : generateQrs r s ic (n - r) = some v₁) (hv₂ : generateQrs r s ic (n - s) = some v₂)
    (hp₁a : 1 ≤ (n : ℤ) - v₁) (hp₁b : (n : ℤ) - v₁ < (n : ℤ))
    (hp₂a : 1 ≤ (n : ℤ) - v₂) (hp₂b : (n : ℤ) - v₂ < (n : ℤ))
    (hu₁ : generateQrs r s ic ((n : ℤ) - v₁).toNat = some u₁)
    (hu₂ : generateQrs r s ic ((n : ℤ) - v₂).toNat = some u₂) :
    generateQrs r s ic n = some (u₁ + u₂) :=
  (generateQrs_step_iff hlen).2
    ⟨hr0, hs0, hr, hs, v₁, v₂, u₁, u₂, hv₁, hv₂, hp₁a, hp₁b, hp₂a, hp₂b, hu₁, hu₂, rfl⟩
/-- Step-introduction rule for `generateV` past the initial condition list. -/
theorem generateV_eq_some_of_step {ic : List ℤ} {n : ℕ} {v₁ v₂ u₁ u₂ : ℤ}
    (hlen : ic.length < n) (hn : 4 < n)
    (hv₁ : generateV ic (n - 1) = some v₁) (hv₂ : generateV ic (n - 4) = some v₂)
    (hp₁a : 1 ≤ (n : ℤ) - v₁) (hp₁b : (n : ℤ) - v₁ < (n : ℤ))
    (hp₂a : 1 ≤ (n : ℤ) - v₂) (hp₂b : (n : ℤ) - v₂ < (n : ℤ))
    (hu₁ : generateV ic ((n : ℤ) - v₁).toNat = some u₁)
    (hu₂ : generateV ic ((n : ℤ) - v₂).toNat = some u₂) :
    generateV ic n = some (u₁ + u₂) :=
  generateQrs_eq_some_of_step hlen (by omega) (by omega) (by omega) hn
    hv₁ hv₂ hp₁a hp₁b hp₂a hp₂b hu₁ hu₂
/-- Exact step-inversion characterization for `generateV` at indices `n > ic.length`. -/
theorem generateV_step_inv {ic : List ℤ} {n : ℕ} {val : ℤ} (hlen : ic.length < n) :
    generateV ic n = some val ↔
      4 < n ∧ ∃ v₁ v₂ u₁ u₂ : ℤ,
        generateV ic (n - 1) = some v₁ ∧ generateV ic (n - 4) = some v₂ ∧
        1 ≤ (n : ℤ) - v₁ ∧ (n : ℤ) - v₁ < (n : ℤ) ∧
        1 ≤ (n : ℤ) - v₂ ∧ (n : ℤ) - v₂ < (n : ℤ) ∧
        generateV ic ((n : ℤ) - v₁).toNat = some u₁ ∧
        generateV ic ((n : ℤ) - v₂).toNat = some u₂ ∧ val = u₁ + u₂ := by
  simp only [generateV_def]; rw [generateQrs_step_iff hlen]
  exact ⟨fun ⟨_, _, _, hs, h⟩ => ⟨hs, h⟩, fun ⟨hs, h⟩ => ⟨by omega, by omega, by omega, hs, h⟩⟩
/-- Contrapositive mortality criterion for `generateV` when a parent index is out of range. -/
theorem generateV_eq_none_of_bad_spot {ic : List ℤ} {n : ℕ} {v₁ v₂ : ℤ}
    (hlen : ic.length < n) (hv₁ : generateV ic (n - 1) = some v₁)
    (hv₂ : generateV ic (n - 4) = some v₂)
    (hbad : (n : ℤ) - v₁ ≤ 0 ∨ (n : ℤ) ≤ (n : ℤ) - v₁ ∨
      (n : ℤ) - v₂ ≤ 0 ∨ (n : ℤ) ≤ (n : ℤ) - v₂) :
    generateV ic n = none := by
  cases h : generateV ic n with
  | none => rfl
  | some val =>
    obtain ⟨_, v₁', v₂', _, _, hv₁', hv₂', _, _, _, _, _, _, _⟩ := (generateV_step_inv hlen).1 h
    rw [hv₁] at hv₁'; rw [hv₂] at hv₂'; cases hv₁'; cases hv₂'; omega
/-- Step-introduction rule for `generateH` past the initial condition list. -/
theorem generateH_eq_some_of_step {ic : List ℤ} {n : ℕ} {v₁ v₂ u₁ u₂ : ℤ}
    (hlen : ic.length < n) (hn : 3 < n)
    (hv₁ : generateH ic (n - 2) = some v₁) (hv₂ : generateH ic (n - 3) = some v₂)
    (hp₁a : 1 ≤ (n : ℤ) - v₁) (hp₁b : (n : ℤ) - v₁ < (n : ℤ))
    (hp₂a : 1 ≤ (n : ℤ) - v₂) (hp₂b : (n : ℤ) - v₂ < (n : ℤ))
    (hu₁ : generateH ic ((n : ℤ) - v₁).toNat = some u₁)
    (hu₂ : generateH ic ((n : ℤ) - v₂).toNat = some u₂) :
    generateH ic n = some (u₁ + u₂) :=
  generateQrs_eq_some_of_step hlen (by omega) (by omega) (by omega) hn
    hv₁ hv₂ hp₁a hp₁b hp₂a hp₂b hu₁ hu₂
/-- Exact step-inversion characterization for `generateH` at indices `n > ic.length`. -/
theorem generateH_step_inv {ic : List ℤ} {n : ℕ} {val : ℤ} (hlen : ic.length < n) :
    generateH ic n = some val ↔
      3 < n ∧ ∃ v₁ v₂ u₁ u₂ : ℤ,
        generateH ic (n - 2) = some v₁ ∧ generateH ic (n - 3) = some v₂ ∧
        1 ≤ (n : ℤ) - v₁ ∧ (n : ℤ) - v₁ < (n : ℤ) ∧
        1 ≤ (n : ℤ) - v₂ ∧ (n : ℤ) - v₂ < (n : ℤ) ∧
        generateH ic ((n : ℤ) - v₁).toNat = some u₁ ∧
        generateH ic ((n : ℤ) - v₂).toNat = some u₂ ∧ val = u₁ + u₂ := by
  simp only [generateH_def]; rw [generateQrs_step_iff hlen]
  exact ⟨fun ⟨_, _, _, hs, h⟩ => ⟨hs, h⟩, fun ⟨hs, h⟩ => ⟨by omega, by omega, by omega, hs, h⟩⟩
/-- Contrapositive mortality criterion for `generateH` when a parent index is out of range. -/
theorem generateH_eq_none_of_bad_spot {ic : List ℤ} {n : ℕ} {v₁ v₂ : ℤ}
    (hlen : ic.length < n) (hv₁ : generateH ic (n - 2) = some v₁)
    (hv₂ : generateH ic (n - 3) = some v₂)
    (hbad : (n : ℤ) - v₁ ≤ 0 ∨ (n : ℤ) ≤ (n : ℤ) - v₁ ∨
      (n : ℤ) - v₂ ≤ 0 ∨ (n : ℤ) ≤ (n : ℤ) - v₂) :
    generateH ic n = none := by
  cases h : generateH ic n with
  | none => rfl
  | some val =>
    obtain ⟨_, v₁', v₂', _, _, hv₁', hv₂', _, _, _, _, _, _, _⟩ := (generateH_step_inv hlen).1 h
    rw [hv₁] at hv₁'; rw [hv₂] at hv₂'; cases hv₁'; cases hv₂'; omega

/-- Prefix-extension invariance for `generateQrs`: extending `ic` to a longer initial condition
`ic'` consisting of values already generated by `ic` produces the identical sequence. -/
theorem generateQrs_prefix_eq (r s : ℕ) (ic ic' : List ℤ) (hlen : ic.length ≤ ic'.length)
    (hpref : ∀ k : ℕ, 1 ≤ k → k ≤ ic'.length → generateQrs r s ic k = ic'[k - 1]?) :
    ∀ n : ℕ, generateQrs r s ic n = generateQrs r s ic' n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · by_cases hle : n ≤ ic'.length
      · rw [generateQrs_of_le_length r s ic' (by omega) hle]; exact hpref n (by omega) hle
      · rw [generateQrs_of_lt_length ic (by omega), generateQrs_of_lt_length ic' (by omega)]
        split_ifs with hlag
        · rfl
        · rw [ih (n - r) (by omega), ih (n - s) (by omega)]
          cases generateQrs r s ic' (n - r) with
          | none => rfl
          | some v₁ =>
            cases generateQrs r s ic' (n - s) with
            | none => rfl
            | some v₂ =>
              dsimp only [Option.bind]
              split_ifs with hp
              · rw [ih _ ((Int.toNat_lt (by omega)).2 hp.2.1),
                  ih _ ((Int.toNat_lt (by omega)).2 hp.2.2.2)]
              · rfl

/-- Prefix-extension invariance for `generateV`. -/
theorem generateV_prefix_eq (ic ic' : List ℤ) (hlen : ic.length ≤ ic'.length)
    (hpref : ∀ k : ℕ, 1 ≤ k → k ≤ ic'.length → generateV ic k = ic'[k - 1]?) :
    ∀ n : ℕ, generateV ic n = generateV ic' n := generateQrs_prefix_eq 1 4 ic ic' hlen hpref

/-- Prefix-extension invariance for `generateH`. -/
theorem generateH_prefix_eq (ic ic' : List ℤ) (hlen : ic.length ≤ ic'.length)
    (hpref : ∀ k : ℕ, 1 ≤ k → k ≤ ic'.length → generateH ic k = ic'[k - 1]?) :
    ∀ n : ℕ, generateH ic n = generateH ic' n := generateQrs_prefix_eq 2 3 ic ic' hlen hpref

/-! ### Liveness, mortality, slowness, and shift invariance -/

/-- A 1-indexed partial integer sequence is infinite (lives forever) if every positive index
evaluates to `some` integer. -/
def IsInfiniteSeq (seq : ℕ → Option ℤ) : Prop := ∀ n : ℕ, 1 ≤ n → (seq n).isSome
/-- Unfolding characterization of `IsInfiniteSeq` in terms of `Option.isSome`. -/
theorem isInfiniteSeq_def (seq : ℕ → Option ℤ) :
    IsInfiniteSeq seq ↔ ∀ n : ℕ, 1 ≤ n → (seq n).isSome := by rfl
/-- Pointwise existential characterization of `IsInfiniteSeq`. -/
theorem isInfiniteSeq_iff (seq : ℕ → Option ℤ) :
    IsInfiniteSeq seq ↔ ∀ n : ℕ, 1 ≤ n → ∃ v : ℤ, seq n = some v := by
  simp [IsInfiniteSeq, Option.isSome_iff_exists]

/-- A 1-indexed partial integer sequence dies if some positive index evaluates to `none`. -/
def SeqDies (seq : ℕ → Option ℤ) : Prop := ∃ n : ℕ, 1 ≤ n ∧ seq n = none
/-- Unfolding characterization of `SeqDies`. -/
theorem seqDies_def (seq : ℕ → Option ℤ) : SeqDies seq ↔ ∃ n : ℕ, 1 ≤ n ∧ seq n = none := by rfl
/-- A 1-indexed partial sequence dies if and only if it is not infinite. -/
theorem seqDies_iff_not_isInfiniteSeq (seq : ℕ → Option ℤ) :
    SeqDies seq ↔ ¬ IsInfiniteSeq seq := by classical simp [SeqDies, IsInfiniteSeq]

/-- Mortality persistence when the first lag is `r = 1`: once `generateQrs 1 s ic m = none` at an
index `m` with `ic.length ≤ m`, every subsequent index `n ≥ max m (ic.length + 1)` also evaluates
to `none`. -/
theorem generateQrs_one_eq_none_of_ge (s : ℕ) (ic : List ℤ) {m : ℕ}
    (hm_len : ic.length ≤ m) (hm_none : generateQrs 1 s ic m = none) :
    ∀ n : ℕ, max m (ic.length + 1) ≤ n → generateQrs 1 s ic n = none := by
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (le_max_left _ _) hn)
  induction d with
  | zero => simpa using hm_none
  | succ d ih =>
    have hprev : generateQrs 1 s ic (m + d) = none := by
      rcases eq_or_ne d 0 with rfl | hd0
      · simpa using hm_none
      · exact ih (by omega)
    cases hval : generateQrs 1 s ic (m + d + 1) with
    | none => rfl
    | some val =>
      obtain ⟨_, _, _, _, v₁, _, _, _, hv₁, _⟩ := (generateQrs_step_iff (by omega)).1 hval
      rw [Nat.add_sub_cancel, hprev] at hv₁; simp at hv₁

/-- Mortality persistence for the $V$-recurrence: once `generateV ic m = none` at `m ≥ ic.length`,
all subsequent terms past the initial condition list are `none`. -/
theorem generateV_eq_none_of_ge (ic : List ℤ) {m : ℕ}
    (hm_len : ic.length ≤ m) (hm_none : generateV ic m = none) :
    ∀ n : ℕ, max m (ic.length + 1) ≤ n → generateV ic n = none :=
  generateQrs_one_eq_none_of_ge 4 ic hm_len hm_none

/-- A 1-indexed partial sequence is slow if it is infinite, increases by `0` or `1` at every step,
and is unbounded above. -/
def IsSlowSeq (seq : ℕ → Option ℤ) : Prop :=
  IsInfiniteSeq seq ∧
    (∀ n : ℕ, 1 ≤ n → ∀ a b : ℤ, seq n = some a → seq (n + 1) = some b → b = a ∨ b = a + 1) ∧
    (∀ M : ℤ, ∃ n : ℕ, 1 ≤ n ∧ ∃ v : ℤ, seq n = some v ∧ M ≤ v)
/-- Unfolding characterization of `IsSlowSeq`. -/
theorem isSlowSeq_iff (seq : ℕ → Option ℤ) :
    IsSlowSeq seq ↔
      IsInfiniteSeq seq ∧
        (∀ n : ℕ, 1 ≤ n → ∀ a b : ℤ, seq n = some a → seq (n + 1) = some b →
          b = a ∨ b = a + 1) ∧
        (∀ M : ℤ, ∃ n : ℕ, 1 ≤ n ∧ ∃ v : ℤ, seq n = some v ∧ M ≤ v) := by rfl

/-- Every slow sequence is monotone nondecreasing on positive indices. -/
theorem IsSlowSeq.monotone {seq : ℕ → Option ℤ} (hslow : IsSlowSeq seq) {m n : ℕ} {a b : ℤ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (ha : seq m = some a) (hb : seq n = some b) : a ≤ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d generalizing b with
  | zero => rw [Nat.add_zero, ha] at hb; cases hb; omega
  | succ d ih =>
    obtain ⟨c, hc⟩ := (isInfiniteSeq_iff seq).1 hslow.1 (m + d) (by omega)
    have hmc : a ≤ c := ih (by omega) hc
    have hstep := hslow.2.1 (m + d) (by omega) c b hc hb
    omega

/-- Intermediate-value surjectivity for slow sequences: if `seq 1 = some a₁`, then `seq` attains
every integer `k ≥ a₁`. -/
theorem IsSlowSeq.exists_eq_of_ge_head {seq : ℕ → Option ℤ} (hslow : IsSlowSeq seq) {a₁ k : ℤ}
    (hhead : seq 1 = some a₁) (hk : a₁ ≤ k) :
    ∃ n : ℕ, 1 ≤ n ∧ seq n = some k := by
  obtain ⟨N, hN1, vN, hvN, hkvN⟩ := hslow.2.2 k
  suffices ∀ m : ℕ, 1 ≤ m → ∀ vm : ℤ, seq m = some vm → k ≤ vm →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ m ∧ seq n = some k by
    obtain ⟨n, hn1, _, hnk⟩ := this N hN1 vN hvN hkvN; exact ⟨n, hn1, hnk⟩
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    intro vm hvm hkvm
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [hhead] at hvm; cases hvm; obtain rfl : k = a₁ := by omega
      exact ⟨1, le_rfl, le_rfl, hhead⟩
    · obtain ⟨vp, hvp⟩ := (isInfiniteSeq_iff seq).1 hslow.1 m (by omega)
      have hstep := hslow.2.1 m (by omega) vp vm hvp hvm
      by_cases hkvp : k ≤ vp
      · obtain ⟨n, hn1, hnm, hnk⟩ := ih (by omega) vp hvp hkvp
        exact ⟨n, hn1, by omega, hnk⟩
      · obtain rfl : vm = k := by omega
        exact ⟨m + 1, by omega, le_rfl, hvm⟩

/-- A total integer-indexed function `u : ℤ → ℤ` satisfies the Hofstadter-Huber recurrence
$Q_{r,s}$ from index `N` onward. -/
def IsTotalQrsSolutionFrom (r s : ℕ) (N : ℤ) (u : ℤ → ℤ) : Prop :=
  ∀ n : ℤ, N ≤ n → u n = u (n - u (n - r)) + u (n - u (n - s))
/-- Unfolding characterization of `IsTotalQrsSolutionFrom`. -/
theorem isTotalQrsSolutionFrom_def (r s : ℕ) (N : ℤ) (u : ℤ → ℤ) :
    IsTotalQrsSolutionFrom r s N u ↔
      ∀ n : ℤ, N ≤ n → u n = u (n - u (n - r)) + u (n - u (n - s)) := by rfl

/-- Shift invariance of the nested recurrence $Q_{r,s}$: shifting the index of a solution `u` by
`δ` yields a solution starting at `N + δ`. -/
theorem isTotalQrsSolutionFrom_shift {r s : ℕ} {N : ℤ} {u : ℤ → ℤ}
    (hu : IsTotalQrsSolutionFrom r s N u) (δ : ℤ) :
    IsTotalQrsSolutionFrom r s (N + δ) (fun n => u (n - δ)) := by
  intro n hn; have hstep := hu (n - δ) (by omega)
  have h₁ : n - δ - u (n - δ - (r : ℤ)) = n - u (n - (r : ℤ) - δ) - δ := by
    rw [show n - δ - (r : ℤ) = n - (r : ℤ) - δ by ring]; ring
  have h₂ : n - δ - u (n - δ - (s : ℤ)) = n - u (n - (s : ℤ) - δ) - δ := by
    rw [show n - δ - (s : ℤ) = n - (s : ℤ) - δ by ring]; ring
  dsimp only; rw [← h₁, ← h₂]; exact hstep
/-- Shift invariance specialized to Hofstadter's $V$-recurrence $Q_{1,4}$. -/
theorem isTotalVSolutionFrom_shift {N : ℤ} {u : ℤ → ℤ}
    (hu : IsTotalQrsSolutionFrom 1 4 N u) (δ : ℤ) :
    IsTotalQrsSolutionFrom 1 4 (N + δ) (fun n => u (n - δ)) := isTotalQrsSolutionFrom_shift hu δ
/-- Shift invariance specialized to the companion $H$-recurrence $Q_{2,3}$. -/
theorem isTotalHSolutionFrom_shift {N : ℤ} {u : ℤ → ℤ}
    (hu : IsTotalQrsSolutionFrom 2 3 N u) (δ : ℤ) :
    IsTotalQrsSolutionFrom 2 3 (N + δ) (fun n => u (n - δ)) := isTotalQrsSolutionFrom_shift hu δ

/-! ### Golomb-like nested recurrence systems and asymptotic conjecture -/

/-- Simultaneous 1-indexed partial evaluation of the Golomb-like nested recurrence system
$f(n) = g(n - g(n - 1) - c_f) + d_f$, $g(n) = f(n - f(n) - c_g) + d_g$ from rational initial
condition lists `fIc` and `gIc`. Every post-initial-condition lookup requires the queried parent
value to be an integer (`den = 1`) and the resulting index to stay in range. -/
def golombFG (cf df cg dg : ℤ) (fIc gIc : List ℚ) : ℕ → Option ℚ × Option ℚ
  | 0 => (none, none)
  | n + 1 =>
    let fn : Option ℚ :=
      if n + 1 ≤ fIc.length then fIc[n]?
      else if n + 1 < 2 then none
      else
        match (golombFG cf df cg dg fIc gIc n).2 with
        | some q₁ =>
          if q₁.den = 1 then
            let idx₁ : ℤ := ((n + 1 : ℕ) : ℤ) - q₁.num - cf
            if h₁ : 1 ≤ idx₁ ∧ idx₁ < ((n + 1 : ℕ) : ℤ) then
              have hlt₁ : idx₁.toNat < n + 1 := (Int.toNat_lt (by omega)).2 h₁.2
              match (golombFG cf df cg dg fIc gIc idx₁.toNat).2 with
              | some q₂ => if q₂.den = 1 then some (((q₂.num + df : ℤ) : ℚ)) else none
              | none => none
            else none
          else none
        | none => none
    let gn : Option ℚ :=
      if n + 1 ≤ gIc.length then gIc[n]?
      else
        match fn with
        | some r₁ =>
          if r₁.den = 1 then
            let idx₂ : ℤ := ((n + 1 : ℕ) : ℤ) - r₁.num - cg
            if h₂ : 1 ≤ idx₂ ∧ idx₂ ≤ ((n + 1 : ℕ) : ℤ) then
              let r₂Opt : Option ℚ :=
                if hEq : idx₂.toNat = n + 1 then fn
                else
                  have hlt₂ : idx₂.toNat < n + 1 := by
                    have hle := (Int.toNat_le).2 h₂.2; omega
                  (golombFG cf df cg dg fIc gIc idx₂.toNat).1
              match r₂Opt with
              | some r₂ => if r₂.den = 1 then some (((r₂.num + dg : ℤ) : ℚ)) else none
              | none => none
            else none
          else none
        | none => none
    (fn, gn)
termination_by n => n

/-- First component sequence $f(n)$ of the rational-initial-condition Golomb-like system. -/
def golombF (cf df cg dg : ℤ) (fIc gIc : List ℚ) (n : ℕ) : Option ℚ :=
  (golombFG cf df cg dg fIc gIc n).1
/-- Second component sequence $g(n)$ of the rational-initial-condition Golomb-like system. -/
def golombG (cf df cg dg : ℤ) (fIc gIc : List ℚ) (n : ℕ) : Option ℚ :=
  (golombFG cf df cg dg fIc gIc n).2
/-- Unfolding identity for `golombF`. -/
theorem golombF_def (cf df cg dg : ℤ) (fIc gIc : List ℚ) (n : ℕ) :
    golombF cf df cg dg fIc gIc n = (golombFG cf df cg dg fIc gIc n).1 := by rfl
/-- Unfolding identity for `golombG`. -/
theorem golombG_def (cf df cg dg : ℤ) (fIc gIc : List ℚ) (n : ℕ) :
    golombG cf df cg dg fIc gIc n = (golombFG cf df cg dg fIc gIc n).2 := by rfl

/-- Simultaneous 1-indexed partial evaluation of the integer-valued Golomb-like nested recurrence
system from integer initial condition lists `fIc` and `gIc`. -/
def golombIntFG (cf df cg dg : ℤ) (fIc gIc : List ℤ) : ℕ → Option ℤ × Option ℤ
  | 0 => (none, none)
  | n + 1 =>
    let fn : Option ℤ :=
      if n + 1 ≤ fIc.length then fIc[n]?
      else if n + 1 < 2 then none
      else
        match (golombIntFG cf df cg dg fIc gIc n).2 with
        | some z₁ =>
          let idx₁ : ℤ := ((n + 1 : ℕ) : ℤ) - z₁ - cf
          if h₁ : 1 ≤ idx₁ ∧ idx₁ < ((n + 1 : ℕ) : ℤ) then
            have hlt₁ : idx₁.toNat < n + 1 := (Int.toNat_lt (by omega)).2 h₁.2
            (golombIntFG cf df cg dg fIc gIc idx₁.toNat).2.map (· + df)
          else none
        | none => none
    let gn : Option ℤ :=
      if n + 1 ≤ gIc.length then gIc[n]?
      else
        match fn with
        | some w₁ =>
          let idx₂ : ℤ := ((n + 1 : ℕ) : ℤ) - w₁ - cg
          if h₂ : 1 ≤ idx₂ ∧ idx₂ ≤ ((n + 1 : ℕ) : ℤ) then
            let w₂Opt : Option ℤ :=
              if hEq : idx₂.toNat = n + 1 then fn
              else
                have hlt₂ : idx₂.toNat < n + 1 := by
                  have hle := (Int.toNat_le).2 h₂.2; omega
                (golombIntFG cf df cg dg fIc gIc idx₂.toNat).1
            w₂Opt.map (· + dg)
          else none
        | none => none
    (fn, gn)
termination_by n => n

/-- First component sequence $f(n)$ of the integer Golomb-like system. -/
def golombIntF (cf df cg dg : ℤ) (fIc gIc : List ℤ) (n : ℕ) : Option ℤ :=
  (golombIntFG cf df cg dg fIc gIc n).1
/-- Second component sequence $g(n)$ of the integer Golomb-like system. -/
def golombIntG (cf df cg dg : ℤ) (fIc gIc : List ℤ) (n : ℕ) : Option ℤ :=
  (golombIntFG cf df cg dg fIc gIc n).2
/-- Unfolding identity for `golombIntF`. -/
theorem golombIntF_def (cf df cg dg : ℤ) (fIc gIc : List ℤ) (n : ℕ) :
    golombIntF cf df cg dg fIc gIc n = (golombIntFG cf df cg dg fIc gIc n).1 := by rfl
/-- Unfolding identity for `golombIntG`. -/
theorem golombIntG_def (cf df cg dg : ℤ) (fIc gIc : List ℤ) (n : ℕ) :
    golombIntG cf df cg dg fIc gIc n = (golombIntFG cf df cg dg fIc gIc n).2 := by rfl

/-- `golombFG` evaluates to `(none, none)` at index `0`. -/
@[simp] theorem golombFG_zero (cf df cg dg : ℤ) (fIc gIc : List ℚ) :
    golombFG cf df cg dg fIc gIc 0 = (none, none) := by rw [golombFG]
/-- `golombF` evaluates to `none` at index `0`. -/
@[simp] theorem golombF_zero (cf df cg dg : ℤ) (fIc gIc : List ℚ) :
    golombF cf df cg dg fIc gIc 0 = none := by simp [golombF]
/-- `golombG` evaluates to `none` at index `0`. -/
@[simp] theorem golombG_zero (cf df cg dg : ℤ) (fIc gIc : List ℚ) :
    golombG cf df cg dg fIc gIc 0 = none := by simp [golombG]
/-- `golombIntFG` evaluates to `(none, none)` at index `0`. -/
@[simp] theorem golombIntFG_zero (cf df cg dg : ℤ) (fIc gIc : List ℤ) :
    golombIntFG cf df cg dg fIc gIc 0 = (none, none) := by rw [golombIntFG]
/-- `golombIntF` evaluates to `none` at index `0`. -/
@[simp] theorem golombIntF_zero (cf df cg dg : ℤ) (fIc gIc : List ℤ) :
    golombIntF cf df cg dg fIc gIc 0 = none := by simp [golombIntF]
/-- `golombIntG` evaluates to `none` at index `0`. -/
@[simp] theorem golombIntG_zero (cf df cg dg : ℤ) (fIc gIc : List ℤ) :
    golombIntG cf df cg dg fIc gIc 0 = none := by simp [golombIntG]

/-- Initial-segment lookup for `golombF` on `1 ≤ n ≤ fIc.length`. -/
theorem golombF_of_le_length (cf df cg dg : ℤ) (fIc gIc : List ℚ) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : n ≤ fIc.length) : golombF cf df cg dg fIc gIc n = fIc[n - 1]? := by
  cases n with | zero => omega | succ k => unfold golombF; rw [golombFG]; simp [hn]
/-- Initial-segment lookup for `golombG` on `1 ≤ n ≤ gIc.length`. -/
theorem golombG_of_le_length (cf df cg dg : ℤ) (fIc gIc : List ℚ) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : n ≤ gIc.length) : golombG cf df cg dg fIc gIc n = gIc[n - 1]? := by
  cases n with | zero => omega | succ k => unfold golombG; rw [golombFG]; simp [hn]
/-- Initial-segment lookup for `golombIntF` on `1 ≤ n ≤ fIc.length`. -/
theorem golombIntF_of_le_length (cf df cg dg : ℤ) (fIc gIc : List ℤ) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : n ≤ fIc.length) : golombIntF cf df cg dg fIc gIc n = fIc[n - 1]? := by
  cases n with | zero => omega | succ k => unfold golombIntF; rw [golombIntFG]; simp [hn]
/-- Initial-segment lookup for `golombIntG` on `1 ≤ n ≤ gIc.length`. -/
theorem golombIntG_of_le_length (cf df cg dg : ℤ) (fIc gIc : List ℤ) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : n ≤ gIc.length) : golombIntG cf df cg dg fIc gIc n = gIc[n - 1]? := by
  cases n with | zero => omega | succ k => unfold golombIntG; rw [golombIntFG]; simp [hn]

private theorem rat_eq_intCast_iff {q : ℚ} {z : ℤ} :
    q = (z : ℚ) ↔ q.den = 1 ∧ q.num = z :=
  ⟨fun h => h ▸ ⟨Rat.den_intCast z, Rat.num_intCast z⟩,
    fun ⟨hden, hnum⟩ => hnum ▸ (Rat.intCast_num_of_den_eq_one hden).symm⟩

/-- Unfolding formula for `golombF` strictly past `fIc.length`. -/
theorem golombF_of_lt_length (cf df cg dg : ℤ) (fIc gIc : List ℚ) {n : ℕ}
    (hlen : fIc.length < n) :
    golombF cf df cg dg fIc gIc n =
      if n < 2 then none
      else
        (golombG cf df cg dg fIc gIc (n - 1)).bind fun q₁ =>
          if q₁.den = 1 then
            let idx₁ : ℤ := (n : ℤ) - q₁.num - cf
            if 1 ≤ idx₁ ∧ idx₁ < (n : ℤ) then
              (golombG cf df cg dg fIc gIc idx₁.toNat).bind fun q₂ =>
                if q₂.den = 1 then some (((q₂.num + df : ℤ) : ℚ)) else none
            else none
          else none := by
  cases n with
  | zero => omega
  | succ k =>
    have hnotle : ¬ k + 1 ≤ fIc.length := by omega
    unfold golombF golombG; conv_lhs => rw [golombFG]
    simp only [hnotle, ↓reduceIte, Nat.add_sub_cancel]
    split_ifs with hk2
    · rfl
    · cases (golombFG cf df cg dg fIc gIc k).2 with
      | none => rfl
      | some q₁ =>
        dsimp only [Option.bind]; split_ifs with hden₁ hidx₁
        · cases (golombFG cf df cg dg fIc gIc (((k + 1 : ℕ) : ℤ) - q₁.num - cf).toNat).2 <;> rfl
        · rfl
        · rfl

private theorem golombFG_fst_eq (cf df cg dg : ℤ) (fIc gIc : List ℚ) (k : ℕ) :
    (golombFG cf df cg dg fIc gIc (k + 1)).1 =
      (if k + 1 ≤ fIc.length then fIc[k]? else if k + 1 < 2 then none else
        match (golombFG cf df cg dg fIc gIc k).2 with
        | some q₁ =>
          if q₁.den = 1 then
            if _h₁ : 1 ≤ ((k + 1 : ℕ) : ℤ) - q₁.num - cf ∧
                ((k + 1 : ℕ) : ℤ) - q₁.num - cf < ((k + 1 : ℕ) : ℤ) then
              match (golombFG cf df cg dg fIc gIc
                (((k + 1 : ℕ) : ℤ) - q₁.num - cf).toNat).2 with
              | some q₂ => if q₂.den = 1 then some (((q₂.num + df : ℤ) : ℚ)) else none
              | none => none
            else none
          else none
        | none => none) := by conv_lhs => rw [golombFG]; dsimp only

/-- Unfolding formula for `golombG` strictly past `gIc.length`, with the self-reference branch
`idx₂.toNat = n` cleanly unified with `golombF cf df cg dg fIc gIc idx₂.toNat`. -/
theorem golombG_of_lt_length (cf df cg dg : ℤ) (fIc gIc : List ℚ) {n : ℕ}
    (hlen : gIc.length < n) :
    golombG cf df cg dg fIc gIc n =
      (golombF cf df cg dg fIc gIc n).bind fun r₁ =>
        if r₁.den = 1 then
          let idx₂ : ℤ := (n : ℤ) - r₁.num - cg
          if 1 ≤ idx₂ ∧ idx₂ ≤ (n : ℤ) then
            (golombF cf df cg dg fIc gIc idx₂.toNat).bind fun r₂ =>
              if r₂.den = 1 then some (((r₂.num + dg : ℤ) : ℚ)) else none
          else none
        else none := by
  cases n with
  | zero => omega
  | succ k =>
    have hnotle : ¬ k + 1 ≤ gIc.length := by omega
    unfold golombG golombF; conv_lhs => rw [golombFG]
    dsimp only; rw [ite_eq_right hnotle, ← golombFG_fst_eq]
    cases hfn : (golombFG cf df cg dg fIc gIc (k + 1)).1 with
    | none => rfl
    | some r₁ =>
      dsimp only [Option.bind]
      by_cases hden₁ : r₁.den = 1
      · rw [ite_eq_left hden₁]
        by_cases hidx₂ : 1 ≤ ((k + 1 : ℕ) : ℤ) - r₁.num - cg ∧
            ((k + 1 : ℕ) : ℤ) - r₁.num - cg ≤ ((k + 1 : ℕ) : ℤ)
        · rw [dite_eq_left hidx₂, ite_eq_left hidx₂]
          by_cases hEq : (((k + 1 : ℕ) : ℤ) - r₁.num - cg).toNat = k + 1
          · rw [dite_eq_left hEq, hEq, hfn, ite_eq_left hden₁]
          · rw [dite_eq_right hEq, ite_eq_left hden₁]
            cases (golombFG cf df cg dg fIc gIc (((k + 1 : ℕ) : ℤ) - r₁.num - cg).toNat).1 <;> rfl
        · rw [dite_eq_right hidx₂, ite_eq_right hidx₂, ite_eq_left hden₁]
      · rw [ite_eq_right hden₁, ite_eq_right hden₁]

/-- Exact step characterization for `golombF` at indices `n > fIc.length`. -/
theorem golombF_step_iff {cf df cg dg : ℤ} {fIc gIc : List ℚ} {n : ℕ} {q : ℚ}
    (hlen : fIc.length < n) :
    golombF cf df cg dg fIc gIc n = some q ↔
      2 ≤ n ∧ ∃ z₁ z₂ : ℤ,
        golombG cf df cg dg fIc gIc (n - 1) = some (z₁ : ℚ) ∧
        1 ≤ (n : ℤ) - z₁ - cf ∧ (n : ℤ) - z₁ - cf < (n : ℤ) ∧
        golombG cf df cg dg fIc gIc ((n : ℤ) - z₁ - cf).toNat = some (z₂ : ℚ) ∧
        q = ((z₂ + df : ℤ) : ℚ) := by
  rw [golombF_of_lt_length cf df cg dg fIc gIc hlen]
  split_ifs with hn2
  · constructor
    · intro h; cases h
    · intro; omega
  · refine ⟨fun h => ⟨by omega, ?_⟩, ?_⟩
    · rcases hg₁ : golombG cf df cg dg fIc gIc (n - 1) with _ | q₁
      · simp [hg₁] at h
      · simp only [hg₁, Option.bind_some] at h
        by_cases hden₁ : q₁.den = 1
        · rw [ite_eq_left hden₁] at h
          by_cases hidx₁ : 1 ≤ (n : ℤ) - q₁.num - cf ∧ (n : ℤ) - q₁.num - cf < (n : ℤ)
          · rw [ite_eq_left hidx₁] at h
            rcases hg₂ : golombG cf df cg dg fIc gIc ((n : ℤ) - q₁.num - cf).toNat with _ | q₂
            · simp [hg₂] at h
            · simp only [hg₂, Option.bind_some] at h
              by_cases hden₂ : q₂.den = 1
              · rw [ite_eq_left hden₂] at h; simp only [Option.some.injEq] at h
                refine ⟨q₁.num, q₂.num, congrArg some (rat_eq_intCast_iff.2 ⟨hden₁, rfl⟩),
                  hidx₁.1, hidx₁.2, hg₂.trans (congrArg some (rat_eq_intCast_iff.2 ⟨hden₂, rfl⟩)),
                  h.symm⟩
              · rw [ite_eq_right hden₂] at h; cases h
          · rw [ite_eq_right hidx₁] at h; cases h
        · rw [ite_eq_right hden₁] at h; cases h
    · rintro ⟨_, z₁, z₂, hg₁, hidx₁a, hidx₁b, hg₂, rfl⟩
      rw [hg₁, Option.bind_some]; dsimp only
      rw [ite_eq_left (Rat.den_intCast z₁)]
      have hidx : 1 ≤ (n : ℤ) - (z₁ : ℚ).num - cf ∧ (n : ℤ) - (z₁ : ℚ).num - cf < (n : ℤ) := by
        simpa [Rat.num_intCast] using ⟨hidx₁a, hidx₁b⟩
      rw [ite_eq_left hidx]; simp only [Rat.num_intCast]
      rw [hg₂, Option.bind_some]; simp [Rat.den_intCast, Rat.num_intCast]

/-- Exact step characterization for `golombG` at indices `n > gIc.length`, uniformly covering both
`idx₂.toNat < n` and `idx₂.toNat = n`. -/
theorem golombG_step_iff {cf df cg dg : ℤ} {fIc gIc : List ℚ} {n : ℕ} {q : ℚ}
    (hlen : gIc.length < n) :
    golombG cf df cg dg fIc gIc n = some q ↔
      ∃ z₁ z₂ : ℤ,
        golombF cf df cg dg fIc gIc n = some (z₁ : ℚ) ∧
        1 ≤ (n : ℤ) - z₁ - cg ∧ (n : ℤ) - z₁ - cg ≤ (n : ℤ) ∧
        golombF cf df cg dg fIc gIc ((n : ℤ) - z₁ - cg).toNat = some (z₂ : ℚ) ∧
        q = ((z₂ + dg : ℤ) : ℚ) := by
  rw [golombG_of_lt_length cf df cg dg fIc gIc hlen]
  refine ⟨fun h => ?_, ?_⟩
  · rcases hf₁ : golombF cf df cg dg fIc gIc n with _ | r₁
    · simp [hf₁] at h
    · simp only [hf₁, Option.bind_some] at h
      by_cases hden₁ : r₁.den = 1
      · rw [ite_eq_left hden₁] at h
        by_cases hidx₂ : 1 ≤ (n : ℤ) - r₁.num - cg ∧ (n : ℤ) - r₁.num - cg ≤ (n : ℤ)
        · rw [ite_eq_left hidx₂] at h
          rcases hf₂ : golombF cf df cg dg fIc gIc ((n : ℤ) - r₁.num - cg).toNat with _ | r₂
          · simp [hf₂] at h
          · simp only [hf₂, Option.bind_some] at h
            by_cases hden₂ : r₂.den = 1
            · rw [ite_eq_left hden₂] at h; simp only [Option.some.injEq] at h
              refine ⟨r₁.num, r₂.num, congrArg some (rat_eq_intCast_iff.2 ⟨hden₁, rfl⟩),
                hidx₂.1, hidx₂.2, hf₂.trans (congrArg some (rat_eq_intCast_iff.2 ⟨hden₂, rfl⟩)),
                h.symm⟩
            · rw [ite_eq_right hden₂] at h; cases h
        · rw [ite_eq_right hidx₂] at h; cases h
      · rw [ite_eq_right hden₁] at h; cases h
  · rintro ⟨z₁, z₂, hf₁, hidx₂a, hidx₂b, hf₂, rfl⟩
    rw [hf₁, Option.bind_some]; dsimp only
    rw [ite_eq_left (Rat.den_intCast z₁)]
    have hidx : 1 ≤ (n : ℤ) - (z₁ : ℚ).num - cg ∧ (n : ℤ) - (z₁ : ℚ).num - cg ≤ (n : ℤ) :=
      ⟨by simpa [Rat.num_intCast] using hidx₂a, by simpa [Rat.num_intCast] using hidx₂b⟩
    rw [ite_eq_left hidx]; simp only [Rat.num_intCast]
    rw [hf₂, Option.bind_some]; simp [Rat.den_intCast, Rat.num_intCast]

private theorem golombIntFG_fst_eq (cf df cg dg : ℤ) (fIc gIc : List ℤ) (k : ℕ) :
    (golombIntFG cf df cg dg fIc gIc (k + 1)).1 =
      (if k + 1 ≤ fIc.length then fIc[k]? else if k + 1 < 2 then none else
        match (golombIntFG cf df cg dg fIc gIc k).2 with
        | some z₁ =>
          if _h₁ : 1 ≤ ((k + 1 : ℕ) : ℤ) - z₁ - cf ∧
              ((k + 1 : ℕ) : ℤ) - z₁ - cf < ((k + 1 : ℕ) : ℤ) then
            (golombIntFG cf df cg dg fIc gIc
              (((k + 1 : ℕ) : ℤ) - z₁ - cf).toNat).2.map (· + df)
          else none
        | none => none) := by conv_lhs => rw [golombIntFG]; dsimp only

/-- Simultaneous cast-compatibility bridge between `(golombF, golombG)` on integer-cast rational
initial conditions and `(golombIntF, golombIntG)`. -/
theorem golombFG_map_intCast (cf df cg dg : ℤ) (fIc gIc : List ℤ) :
    ∀ n : ℕ,
      golombF cf df cg dg (fIc.map Int.cast) (gIc.map Int.cast) n =
        (golombIntF cf df cg dg fIc gIc n).map Int.cast ∧
      golombG cf df cg dg (fIc.map Int.cast) (gIc.map Int.cast) n =
        (golombIntG cf df cg dg fIc gIc n).map Int.cast := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      have hfn :
          golombF cf df cg dg (fIc.map Int.cast) (gIc.map Int.cast) (k + 1) =
            (golombIntF cf df cg dg fIc gIc (k + 1)).map Int.cast := by
        by_cases hle : k + 1 ≤ fIc.length
        · rw [golombF_of_le_length _ _ _ _ _ _ (by omega) (by simpa using hle),
            golombIntF_of_le_length _ _ _ _ _ _ (by omega) hle, List.getElem?_map]
        · rw [golombF_of_lt_length _ _ _ _ _ _ (by simp; omega)]
          unfold golombIntF; conv_rhs => rw [golombIntFG]
          simp only [hle, ↓reduceIte]
          split_ifs with hk2
          · simp
          · rw [Nat.add_sub_cancel, (ih k (by omega)).2]; unfold golombIntG
            cases (golombIntFG cf df cg dg fIc gIc k).2 with
            | none => simp
            | some z₁ =>
              simp only [Option.map_some, Option.bind_some, Rat.den_intCast, ↓reduceIte]
              by_cases hidx₁ : 1 ≤ ((k + 1 : ℕ) : ℤ) - z₁ - cf ∧
                  ((k + 1 : ℕ) : ℤ) - z₁ - cf < ((k + 1 : ℕ) : ℤ)
              · have h1 : 1 ≤ ((k + 1 : ℕ) : ℤ) - (z₁ : ℚ).num - cf ∧
                    ((k + 1 : ℕ) : ℤ) - (z₁ : ℚ).num - cf < ((k + 1 : ℕ) : ℤ) := by
                  simpa [Rat.num_intCast] using hidx₁
                rw [ite_eq_left h1, dite_eq_left hidx₁]; simp only [Rat.num_intCast]
                rw [(ih _ ((Int.toNat_lt (by omega)).2 hidx₁.2)).2]; unfold golombIntG
                cases (golombIntFG cf df cg dg fIc gIc (((k + 1 : ℕ) : ℤ) - z₁ - cf).toNat).2 <;>
                  simp [Rat.den_intCast, Rat.num_intCast]
              · have h1 : ¬(1 ≤ ((k + 1 : ℕ) : ℤ) - (z₁ : ℚ).num - cf ∧
                    ((k + 1 : ℕ) : ℤ) - (z₁ : ℚ).num - cf < ((k + 1 : ℕ) : ℤ)) := by
                  simpa [Rat.num_intCast] using hidx₁
                rw [ite_eq_right h1, dite_eq_right hidx₁]; simp
      refine ⟨hfn, ?_⟩
      by_cases hle : k + 1 ≤ gIc.length
      · rw [golombG_of_le_length _ _ _ _ _ _ (by omega) (by simpa using hle),
          golombIntG_of_le_length _ _ _ _ _ _ (by omega) hle, List.getElem?_map]
      · rw [golombG_of_lt_length _ _ _ _ _ _ (by simp; omega), hfn]
        have hintG :
            golombIntG cf df cg dg fIc gIc (k + 1) =
              (golombIntF cf df cg dg fIc gIc (k + 1)).bind fun w₁ =>
                let idx₂ : ℤ := ((k + 1 : ℕ) : ℤ) - w₁ - cg
                if 1 ≤ idx₂ ∧ idx₂ ≤ ((k + 1 : ℕ) : ℤ) then
                  (golombIntF cf df cg dg fIc gIc idx₂.toNat).map (· + dg)
                else none := by
          unfold golombIntG golombIntF; conv_lhs => rw [golombIntFG]
          dsimp only; rw [ite_eq_right hle, ← golombIntFG_fst_eq]
          cases hfnInt : (golombIntFG cf df cg dg fIc gIc (k + 1)).1 with
          | none => rfl
          | some w₁ =>
            dsimp only [Option.bind]
            by_cases hidx₂ : 1 ≤ ((k + 1 : ℕ) : ℤ) - w₁ - cg ∧
                ((k + 1 : ℕ) : ℤ) - w₁ - cg ≤ ((k + 1 : ℕ) : ℤ)
            · rw [dite_eq_left hidx₂, ite_eq_left hidx₂]
              by_cases hEq : (((k + 1 : ℕ) : ℤ) - w₁ - cg).toNat = k + 1
              · rw [dite_eq_left hEq, hEq, hfnInt]
              · rw [dite_eq_right hEq]
            · rw [dite_eq_right hidx₂, ite_eq_right hidx₂]
        rw [hintG]
        cases golombIntF cf df cg dg fIc gIc (k + 1) with
        | none => simp
        | some w₁ =>
          simp only [Option.map_some, Option.bind_some, Rat.den_intCast, ↓reduceIte]
          by_cases hidx₂ : 1 ≤ ((k + 1 : ℕ) : ℤ) - w₁ - cg ∧
              ((k + 1 : ℕ) : ℤ) - w₁ - cg ≤ ((k + 1 : ℕ) : ℤ)
          · have h2 : 1 ≤ ((k + 1 : ℕ) : ℤ) - (w₁ : ℚ).num - cg ∧
                ((k + 1 : ℕ) : ℤ) - (w₁ : ℚ).num - cg ≤ ((k + 1 : ℕ) : ℤ) := by
              simpa [Rat.num_intCast] using hidx₂
            rw [ite_eq_left h2, ite_eq_left hidx₂]; simp only [Rat.num_intCast]
            have hf_idx :
                golombF cf df cg dg (fIc.map Int.cast) (gIc.map Int.cast)
                  (((k + 1 : ℕ) : ℤ) - w₁ - cg).toNat =
                (golombIntF cf df cg dg fIc gIc
                  (((k + 1 : ℕ) : ℤ) - w₁ - cg).toNat).map Int.cast := by
              by_cases hEq : (((k + 1 : ℕ) : ℤ) - w₁ - cg).toNat = k + 1
              · rw [hEq, hfn]
              · have := (Int.toNat_le).2 hidx₂.2; exact (ih _ (by omega)).1
            rw [hf_idx]
            cases golombIntF cf df cg dg fIc gIc (((k + 1 : ℕ) : ℤ) - w₁ - cg).toNat <;>
              simp [Rat.den_intCast, Rat.num_intCast]
          · have h2 : ¬(1 ≤ ((k + 1 : ℕ) : ℤ) - (w₁ : ℚ).num - cg ∧
                ((k + 1 : ℕ) : ℤ) - (w₁ : ℚ).num - cg ≤ ((k + 1 : ℕ) : ℤ)) := by
              simpa [Rat.num_intCast] using hidx₂
            rw [ite_eq_right h2, ite_eq_right hidx₂]; simp

/-- Cast-compatibility bridge for `golombF` and `golombIntF`. -/
theorem golombF_map_intCast (cf df cg dg : ℤ) (fIc gIc : List ℤ) (n : ℕ) :
    golombF cf df cg dg (fIc.map Int.cast) (gIc.map Int.cast) n =
      (golombIntF cf df cg dg fIc gIc n).map Int.cast :=
  (golombFG_map_intCast cf df cg dg fIc gIc n).1
/-- Cast-compatibility bridge for `golombG` and `golombIntG`. -/
theorem golombG_map_intCast (cf df cg dg : ℤ) (fIc gIc : List ℤ) (n : ℕ) :
    golombG cf df cg dg (fIc.map Int.cast) (gIc.map Int.cast) n =
      (golombIntG cf df cg dg fIc gIc n).map Int.cast :=
  (golombFG_map_intCast cf df cg dg fIc gIc n).2

/-- Exact step characterization for `golombIntF` at indices `n > fIc.length`. -/
theorem golombIntF_step_iff {cf df cg dg : ℤ} {fIc gIc : List ℤ} {n : ℕ} {v : ℤ}
    (hlen : fIc.length < n) :
    golombIntF cf df cg dg fIc gIc n = some v ↔
      2 ≤ n ∧ ∃ z₁ z₂ : ℤ,
        golombIntG cf df cg dg fIc gIc (n - 1) = some z₁ ∧
        1 ≤ (n : ℤ) - z₁ - cf ∧ (n : ℤ) - z₁ - cf < (n : ℤ) ∧
        golombIntG cf df cg dg fIc gIc ((n : ℤ) - z₁ - cf).toNat = some z₂ ∧ v = z₂ + df := by
  have hcast : golombIntF cf df cg dg fIc gIc n = some v ↔
      golombF cf df cg dg (fIc.map Int.cast) (gIc.map Int.cast) n = some (v : ℚ) := by
    rw [golombF_map_intCast]; cases golombIntF cf df cg dg fIc gIc n <;> simp
  have hmapG : ∀ (m : ℕ) (z : ℤ),
      golombG cf df cg dg (fIc.map Int.cast) (gIc.map Int.cast) m = some (z : ℚ) ↔
        golombIntG cf df cg dg fIc gIc m = some z := fun m z => by
    rw [golombG_map_intCast]; cases golombIntG cf df cg dg fIc gIc m <;> simp
  rw [hcast, golombF_step_iff (by simpa using hlen)]
  refine and_congr_right fun _ => exists_congr fun z₁ => exists_congr fun z₂ => ?_
  rw [hmapG, hmapG, Int.cast_inj]

/-- Exact step characterization for `golombIntG` at indices `n > gIc.length`. -/
theorem golombIntG_step_iff {cf df cg dg : ℤ} {fIc gIc : List ℤ} {n : ℕ} {v : ℤ}
    (hlen : gIc.length < n) :
    golombIntG cf df cg dg fIc gIc n = some v ↔
      ∃ z₁ z₂ : ℤ,
        golombIntF cf df cg dg fIc gIc n = some z₁ ∧
        1 ≤ (n : ℤ) - z₁ - cg ∧ (n : ℤ) - z₁ - cg ≤ (n : ℤ) ∧
        golombIntF cf df cg dg fIc gIc ((n : ℤ) - z₁ - cg).toNat = some z₂ ∧ v = z₂ + dg := by
  have hcast : golombIntG cf df cg dg fIc gIc n = some v ↔
      golombG cf df cg dg (fIc.map Int.cast) (gIc.map Int.cast) n = some (v : ℚ) := by
    rw [golombG_map_intCast]; cases golombIntG cf df cg dg fIc gIc n <;> simp
  have hmapF : ∀ (m : ℕ) (z : ℤ),
      golombF cf df cg dg (fIc.map Int.cast) (gIc.map Int.cast) m = some (z : ℚ) ↔
        golombIntF cf df cg dg fIc gIc m = some z := fun m z => by
    rw [golombF_map_intCast]; cases golombIntF cf df cg dg fIc gIc m <;> simp
  rw [hcast, golombG_step_iff (by simpa using hlen)]
  refine exists_congr fun z₁ => exists_congr fun z₂ => ?_
  rw [hmapF, hmapF, Int.cast_inj]

/-- Step-introduction rule for `golombIntF` past `fIc.length`. -/
theorem golombIntF_eq_some_of_step {cf df cg dg : ℤ} {fIc gIc : List ℤ} {n : ℕ} {z₁ z₂ : ℤ}
    (hlen : fIc.length < n) (hn2 : 2 ≤ n)
    (hg₁ : golombIntG cf df cg dg fIc gIc (n - 1) = some z₁)
    (hidxa : 1 ≤ (n : ℤ) - z₁ - cf) (hidxb : (n : ℤ) - z₁ - cf < (n : ℤ))
    (hg₂ : golombIntG cf df cg dg fIc gIc ((n : ℤ) - z₁ - cf).toNat = some z₂) :
    golombIntF cf df cg dg fIc gIc n = some (z₂ + df) :=
  (golombIntF_step_iff hlen).2 ⟨hn2, z₁, z₂, hg₁, hidxa, hidxb, hg₂, rfl⟩
/-- Step-introduction rule for `golombIntG` past `gIc.length`. -/
theorem golombIntG_eq_some_of_step {cf df cg dg : ℤ} {fIc gIc : List ℤ} {n : ℕ} {z₁ z₂ : ℤ}
    (hlen : gIc.length < n) (hf₁ : golombIntF cf df cg dg fIc gIc n = some z₁)
    (hidxa : 1 ≤ (n : ℤ) - z₁ - cg) (hidxb : (n : ℤ) - z₁ - cg ≤ (n : ℤ))
    (hf₂ : golombIntF cf df cg dg fIc gIc ((n : ℤ) - z₁ - cg).toNat = some z₂) :
    golombIntG cf df cg dg fIc gIc n = some (z₂ + dg) :=
  (golombIntG_step_iff hlen).2 ⟨z₁, z₂, hf₁, hidxa, hidxb, hf₂, rfl⟩

/-- Prefix-extension invariance for the rational Golomb-like system `(golombF, golombG)`. -/
theorem golombFG_prefix_eq (cf df cg dg : ℤ) (fIc gIc fIc' gIc' : List ℚ)
    (hlenF : fIc.length ≤ fIc'.length) (hlenG : gIc.length ≤ gIc'.length)
    (hprefF : ∀ k : ℕ, 1 ≤ k → k ≤ fIc'.length → golombF cf df cg dg fIc gIc k = fIc'[k - 1]?)
    (hprefG : ∀ k : ℕ, 1 ≤ k → k ≤ gIc'.length → golombG cf df cg dg fIc gIc k = gIc'[k - 1]?) :
    ∀ n : ℕ,
      golombF cf df cg dg fIc gIc n = golombF cf df cg dg fIc' gIc' n ∧
      golombG cf df cg dg fIc gIc n = golombG cf df cg dg fIc' gIc' n := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hF_eq : golombF cf df cg dg fIc gIc n = golombF cf df cg dg fIc' gIc' n := by
        by_cases hleF : n ≤ fIc'.length
        · rw [golombF_of_le_length _ _ _ _ _ _ (by omega) hleF]; exact hprefF n (by omega) hleF
        · rw [golombF_of_lt_length _ _ _ _ _ _ (by omega),
            golombF_of_lt_length _ _ _ _ _ _ (by omega)]
          split_ifs with hn2
          · rfl
          · rw [(ih (n - 1) (by omega)).2]
            cases golombG cf df cg dg fIc' gIc' (n - 1) with
            | none => rfl
            | some q₁ =>
              dsimp only [Option.bind]; split_ifs with hden₁ hidx₁
              · rw [(ih _ ((Int.toNat_lt (by omega)).2 hidx₁.2)).2]
              · rfl
              · rfl
      refine ⟨hF_eq, ?_⟩
      by_cases hleG : n ≤ gIc'.length
      · rw [golombG_of_le_length _ _ _ _ _ _ (by omega) hleG]; exact hprefG n (by omega) hleG
      · rw [golombG_of_lt_length _ _ _ _ _ _ (by omega),
          golombG_of_lt_length _ _ _ _ _ _ (by omega), hF_eq]
        cases golombF cf df cg dg fIc' gIc' n with
        | none => rfl
        | some r₁ =>
          dsimp only [Option.bind]; split_ifs with hden₁ hidx₂
          · have hf_idx : golombF cf df cg dg fIc gIc ((n : ℤ) - r₁.num - cg).toNat =
                golombF cf df cg dg fIc' gIc' ((n : ℤ) - r₁.num - cg).toNat := by
              by_cases hEq : ((n : ℤ) - r₁.num - cg).toNat = n
              · rw [hEq, hF_eq]
              · have := (Int.toNat_le).2 hidx₂.2; exact (ih _ (by omega)).1
            rw [hf_idx]
          · rfl
          · rfl

/-- Prefix-extension invariance for the integer Golomb-like system `(golombIntF, golombIntG)`. -/
theorem golombIntFG_prefix_eq (cf df cg dg : ℤ) (fIc gIc fIc' gIc' : List ℤ)
    (hlenF : fIc.length ≤ fIc'.length) (hlenG : gIc.length ≤ gIc'.length)
    (hprefF : ∀ k : ℕ, 1 ≤ k → k ≤ fIc'.length →
      golombIntF cf df cg dg fIc gIc k = fIc'[k - 1]?)
    (hprefG : ∀ k : ℕ, 1 ≤ k → k ≤ gIc'.length →
      golombIntG cf df cg dg fIc gIc k = gIc'[k - 1]?) :
    ∀ n : ℕ,
      golombIntF cf df cg dg fIc gIc n = golombIntF cf df cg dg fIc' gIc' n ∧
      golombIntG cf df cg dg fIc gIc n = golombIntG cf df cg dg fIc' gIc' n := by
  have hrat := golombFG_prefix_eq cf df cg dg
    (fIc.map Int.cast) (gIc.map Int.cast) (fIc'.map Int.cast) (gIc'.map Int.cast)
    (by simpa using hlenF) (by simpa using hlenG)
    (fun k hk1 hk => by
      rw [golombF_map_intCast, hprefF k hk1 (by simpa using hk), List.getElem?_map])
    (fun k hk1 hk => by
      rw [golombG_map_intCast, hprefG k hk1 (by simpa using hk), List.getElem?_map])
  intro n; obtain ⟨hF, hG⟩ := hrat n
  rw [golombF_map_intCast, golombF_map_intCast] at hF
  rw [golombG_map_intCast, golombG_map_intCast] at hG
  exact ⟨Option.map_injective Int.cast_injective hF, Option.map_injective Int.cast_injective hG⟩

/-- A pair of 1-indexed partial integer sequences `(f, g)` is an infinite solution to the
Golomb-like system with parameters `(cf, df, cg, dg)` if `df + dg > 0`, both `f` and `g` are
infinite, and `(f, g)` is generated from some integer initial condition lists `(fIc, gIc)`. -/
def IsGolombLikeSolution (cf df cg dg : ℤ) (f g : ℕ → Option ℤ) : Prop :=
  0 < df + dg ∧ IsInfiniteSeq f ∧ IsInfiniteSeq g ∧
    ∃ fIc gIc : List ℤ, f = golombIntF cf df cg dg fIc gIc ∧ g = golombIntG cf df cg dg fIc gIc
/-- Unfolding characterization of `IsGolombLikeSolution`. -/
theorem isGolombLikeSolution_iff (cf df cg dg : ℤ) (f g : ℕ → Option ℤ) :
    IsGolombLikeSolution cf df cg dg f g ↔
      0 < df + dg ∧ IsInfiniteSeq f ∧ IsInfiniteSeq g ∧
        ∃ fIc gIc : List ℤ,
          f = golombIntF cf df cg dg fIc gIc ∧ g = golombIntG cf df cg dg fIc gIc := by rfl
/-- Asymptotic growth predicate expressing that `df + dg > 0` and a 1-indexed partial integer
sequence `seq` is represented on all positive indices by a total sequence `u` satisfying
$u(n) / \sqrt{(d_f + d_g)n} \to 1$ as $n \to \infty$. -/
def HasGolombAsymptoticGrowth (df dg : ℤ) (seq : ℕ → Option ℤ) : Prop :=
  0 < df + dg ∧ ∃ u : ℕ → ℤ,
    (∀ n : ℕ, 1 ≤ n → seq n = some (u n)) ∧
      Filter.Tendsto (fun n : ℕ => (u n : ℝ) / Real.sqrt (((df + dg : ℤ) : ℝ) * (n : ℝ)))
        Filter.atTop (nhds 1)
/-- Unfolding characterization of `HasGolombAsymptoticGrowth`. -/
theorem hasGolombAsymptoticGrowth_iff (df dg : ℤ) (seq : ℕ → Option ℤ) :
    HasGolombAsymptoticGrowth df dg seq ↔
      0 < df + dg ∧ ∃ u : ℕ → ℤ,
        (∀ n : ℕ, 1 ≤ n → seq n = some (u n)) ∧
          Filter.Tendsto (fun n : ℕ => (u n : ℝ) / Real.sqrt (((df + dg : ℤ) : ℝ) * (n : ℝ)))
            Filter.atTop (nhds 1) := by rfl
/-- Asymptotic growth conjecture for Golomb-like systems (Alkan, Fox, Aybar, Akdeniz, 2020):
for integers $c_f, d_f, c_g, d_g$ with $d_f + d_g > 0$, every infinite solution $(f, g)$ to the
Golomb-like system grows asymptotically like $\sqrt{(d_f + d_g)n}$. -/
def GolombLikeAsymptoticConjecture (cf df cg dg : ℤ) : Prop :=
  0 < df + dg → ∀ f g : ℕ → Option ℤ,
    IsGolombLikeSolution cf df cg dg f g →
      HasGolombAsymptoticGrowth df dg f ∧ HasGolombAsymptoticGrowth df dg g
/-- Unfolding characterization of `GolombLikeAsymptoticConjecture`. -/
theorem golombLikeAsymptoticConjecture_def (cf df cg dg : ℤ) :
    GolombLikeAsymptoticConjecture cf df cg dg ↔
      (0 < df + dg → ∀ f g : ℕ → Option ℤ,
        IsGolombLikeSolution cf df cg dg f g →
          HasGolombAsymptoticGrowth df dg f ∧ HasGolombAsymptoticGrowth df dg g) := by rfl

end Papers.arxiv_2002_03396
end
