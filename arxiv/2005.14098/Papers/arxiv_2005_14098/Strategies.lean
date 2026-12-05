module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kohei Nishikawa, Takahisa Toda, "Exact
   Method for Generating Strategy-Solvable Sudoku Clues", arXiv:2005.14098,
   https://arxiv.org/abs/2005.14098, DOI: https://doi.org/10.3390/a13070171. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_14098.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Sudoku Solving Strategies and Strategy-Solvability Soundness

This module formalizes the three solving strategies of Kohei Nishikawa and Takahisa Toda,
*Exact Method for Generating Strategy-Solvable Sudoku Clues* (`arXiv:2005.14098`, Section 2.2
and Sections 4.3–4.4): **naked singles**, **hidden singles**, and **locked candidates**.

## Main definitions

* `StrategyConfig`, `paperStrategies`, `nakedSinglesOnly`: configurable subsets of the three
  strategies.
* `NakedSingleCond`, `ExactNakedSingleCond`: naked single condition (`main.tex:201`, `eq:f` at
  `main.tex:492`).
* `HiddenSingleCond`, `ExactHiddenSingleCond`: hidden single condition (`main.tex:215`, `eq:hs`
  at `main.tex:504`).
* `LockedCandidateCond`: locked candidate condition (`main.tex:222-223`, repaired `eq:lc` at
  `main.tex:545`).
* `strategyStepRel`, `exactStrategyStepRel`: `StateTransitionRelation` instances capturing
  parallel application of the enabled strategies in CSP-formula form and in exact Section 2.2
  form respectively.

## Main results

* `strategyStepRel_deterministic`, `strategyStepRel_refl_of_isFinalState`: determinism and
  fixpoint reflexivity on final states.
* `strategySolvable_isProperSudoku`, `exactStrategySolvable_isProperSudoku`: every
  strategy-solvable initial grid is a proper Sudoku (`IsProperSudoku`, unique
  `Matrix.IsSudokuMatrixFinSq` solution).
* `isStrategySolvable_strategyStepRel_iff_exact`,
  `strategySolvableClues_strategyStepRel_iff_exact`: exact equivalence between the CSP-formula
  single conditions (`main.tex:496-498`, `main.tex:508`) and the Section 2.2 strategy
  conditions.
* `strategySolvableClues_univ`, `not_strategySolvableClues_empty`: full clue grids are
  trivially strategy-solvable while empty clue grids are never strategy-solvable for `m ≥ 2`.
-/

public section

namespace Papers.arxiv_2005_14098

open Finset

/-- Selection of which Sudoku solving strategies are enabled. -/
@[ext]
structure StrategyConfig : Type where
  /-- Enable naked singles (`main.tex:201`, `eq:f`). -/
  useNakedSingles : Bool
  /-- Enable hidden singles (`main.tex:215`, `eq:hs`). -/
  useHiddenSingles : Bool
  /-- Enable locked candidates (`main.tex:222-223`, `eq:lc`). -/
  useLockedCandidates : Bool
  deriving DecidableEq

/-- The full set of three strategies employed in the paper: naked singles, hidden singles,
and locked candidates (`main.tex:139`, `main.tex:365`). -/
def paperStrategies : StrategyConfig :=
  ⟨true, true, true⟩

/-- `paperStrategies` enables naked singles. -/
@[simp]
theorem paperStrategies_useNakedSingles : paperStrategies.useNakedSingles = true := by rfl

/-- `paperStrategies` enables hidden singles. -/
@[simp]
theorem paperStrategies_useHiddenSingles : paperStrategies.useHiddenSingles = true := by rfl

/-- `paperStrategies` enables locked candidates. -/
@[simp]
theorem paperStrategies_useLockedCandidates : paperStrategies.useLockedCandidates = true := by rfl

/-- Configuration enabling only naked singles (`main.tex:148`, `main.tex:693`). -/
def nakedSinglesOnly : StrategyConfig :=
  ⟨true, false, false⟩

/-- `nakedSinglesOnly` enables naked singles. -/
@[simp]
theorem nakedSinglesOnly_useNakedSingles : nakedSinglesOnly.useNakedSingles = true := by rfl

/-- `nakedSinglesOnly` disables hidden singles. -/
@[simp]
theorem nakedSinglesOnly_useHiddenSingles : nakedSinglesOnly.useHiddenSingles = false := by rfl

/-- `nakedSinglesOnly` disables locked candidates. -/
@[simp]
theorem nakedSinglesOnly_useLockedCandidates :
    nakedSinglesOnly.useLockedCandidates = false := by rfl

/-- Formula-form naked single condition (`eq:f`, `main.tex:492`): every digit other than `n` is
ruled out as a candidate at cell `c`. -/
def NakedSingleCond {m : ℕ} (g : Cell m → Finset (Fin (m ^ 2))) (c : Cell m)
    (n : Fin (m ^ 2)) : Prop :=
  ∀ n' : Fin (m ^ 2), n' ≠ n → n' ∉ g c

/-- Characterization of `NakedSingleCond`. -/
theorem nakedSingleCond_iff {m : ℕ} (g : Cell m → Finset (Fin (m ^ 2))) (c : Cell m)
    (n : Fin (m ^ 2)) :
    NakedSingleCond g c n ↔ ∀ n' : Fin (m ^ 2), n' ≠ n → n' ∉ g c :=
  Iff.rfl

instance instDecidableNakedSingleCond {m : ℕ} (g : Cell m → Finset (Fin (m ^ 2)))
    (c : Cell m) (n : Fin (m ^ 2)) : Decidable (NakedSingleCond g c n) :=
  decidable_of_iff _ (nakedSingleCond_iff g c n).symm

/-- Exact Section 2.2 naked single condition (`main.tex:201`): `n` is the unique remaining
candidate at cell `c`. -/
def ExactNakedSingleCond {m : ℕ} (g : Cell m → Finset (Fin (m ^ 2))) (c : Cell m)
    (n : Fin (m ^ 2)) : Prop :=
  n ∈ g c ∧ NakedSingleCond g c n

/-- Characterization of `ExactNakedSingleCond`. -/
theorem exactNakedSingleCond_iff {m : ℕ} (g : Cell m → Finset (Fin (m ^ 2))) (c : Cell m)
    (n : Fin (m ^ 2)) :
    ExactNakedSingleCond g c n ↔ n ∈ g c ∧ NakedSingleCond g c n :=
  Iff.rfl

/-- On any valid `GridState m`, the formula-form naked single condition (`eq:f`) is equivalent
to the exact Section 2.2 naked single condition (`main.tex:496-498`). -/
theorem nakedSingleCond_iff_exact_on_state {m : ℕ} (q : GridState m) (c : Cell m)
    (n : Fin (m ^ 2)) :
    NakedSingleCond q.g c n ↔ ExactNakedSingleCond q.g c n := by
  constructor
  · intro h
    refine ⟨?_, h⟩
    rcases q.s1 c with ⟨n', hn'⟩
    by_cases heq : n' = n
    · exact heq ▸ hn'
    · exact (h n' heq hn').elim
  · exact fun h ↦ h.2

/-- Formula-form hidden single condition (`eq:hs`, `main.tex:504`): there exists a group `G`
containing `c` such that no other cell in `G` has `n` as a candidate. -/
def HiddenSingleCond {m : ℕ} (g : Cell m → Finset (Fin (m ^ 2))) (c : Cell m)
    (n : Fin (m ^ 2)) : Prop :=
  ∃ G : SudokuGroup m, c ∈ G.cells ∧ ∀ c' ∈ G.cells.erase c, n ∉ g c'

/-- Characterization of `HiddenSingleCond`. -/
theorem hiddenSingleCond_iff {m : ℕ} (g : Cell m → Finset (Fin (m ^ 2))) (c : Cell m)
    (n : Fin (m ^ 2)) :
    HiddenSingleCond g c n ↔
      ∃ G : SudokuGroup m, c ∈ G.cells ∧ ∀ c' ∈ G.cells.erase c, n ∉ g c' :=
  Iff.rfl

instance instDecidableHiddenSingleCond {m : ℕ} (g : Cell m → Finset (Fin (m ^ 2)))
    (c : Cell m) (n : Fin (m ^ 2)) : Decidable (HiddenSingleCond g c n) :=
  decidable_of_iff _ (hiddenSingleCond_iff g c n).symm

/-- Exact Section 2.2 hidden single condition (`main.tex:215`): `n` is a candidate at `c` and
there exists a group `G ∋ c` where no other cell has `n` as a candidate. -/
def ExactHiddenSingleCond {m : ℕ} (g : Cell m → Finset (Fin (m ^ 2))) (c : Cell m)
    (n : Fin (m ^ 2)) : Prop :=
  n ∈ g c ∧ HiddenSingleCond g c n

/-- Characterization of `ExactHiddenSingleCond`. -/
theorem exactHiddenSingleCond_iff {m : ℕ} (g : Cell m → Finset (Fin (m ^ 2))) (c : Cell m)
    (n : Fin (m ^ 2)) :
    ExactHiddenSingleCond g c n ↔ n ∈ g c ∧ HiddenSingleCond g c n :=
  Iff.rfl

/-- Locked candidate condition (`main.tex:222-223`, repaired `eq:lc` at `main.tex:545`): there
exist groups `A, B` with `|A ∩ B| = m`, `c ∈ B \ A`, and no cell in `A \ B` has `n` as a
candidate. -/
def LockedCandidateCond {m : ℕ} (g : Cell m → Finset (Fin (m ^ 2))) (c : Cell m)
    (n : Fin (m ^ 2)) : Prop :=
  ∃ A B : SudokuGroup m,
    (A.cells ∩ B.cells).card = m ∧
    c ∈ B.cells \ A.cells ∧
    ∀ c' ∈ A.cells \ B.cells, n ∉ g c'

/-- Characterization of `LockedCandidateCond`. -/
theorem lockedCandidateCond_iff {m : ℕ} (g : Cell m → Finset (Fin (m ^ 2))) (c : Cell m)
    (n : Fin (m ^ 2)) :
    LockedCandidateCond g c n ↔
      ∃ A B : SudokuGroup m,
        (A.cells ∩ B.cells).card = m ∧
        c ∈ B.cells \ A.cells ∧
        ∀ c' ∈ A.cells \ B.cells, n ∉ g c' :=
  Iff.rfl

instance instDecidableLockedCandidateCond {m : ℕ} (g : Cell m → Finset (Fin (m ^ 2)))
    (c : Cell m) (n : Fin (m ^ 2)) : Decidable (LockedCandidateCond g c n) :=
  decidable_of_iff _ (lockedCandidateCond_iff g c n).symm

/-- Predicate defining one parallel strategy transition step in CSP-formula form
(Formulas `eq:xvar`, `eq:xvar_prev`, `eq:f`, `eq:hs`, `eq:yvar`, `eq:yvar_prev`,
`eq:s2-1`, `eq:s2-2`, `eq:lc`). -/
def StrategyStepPred {m : ℕ} (cfg : StrategyConfig) (q q' : GridState m) : Prop :=
  (∀ (c : Cell m) (n : Fin (m ^ 2)),
    q'.f c = n.succ ↔
      q.f c = n.succ ∨
        (cfg.useNakedSingles = true ∧ NakedSingleCond q.g c n) ∨
        (cfg.useHiddenSingles = true ∧ HiddenSingleCond q.g c n)) ∧
  (∀ (c : Cell m) (n : Fin (m ^ 2)),
    n ∉ q'.g c ↔
      n ∉ q.g c ∨
        S2Antecedent q'.f c n ∨
        (cfg.useLockedCandidates = true ∧ LockedCandidateCond q.g c n))

/-- Predicate defining one parallel strategy transition step using the exact Section 2.2
naked-single and hidden-single guards. -/
def ExactStrategyStepPred {m : ℕ} (cfg : StrategyConfig) (q q' : GridState m) : Prop :=
  (∀ (c : Cell m) (n : Fin (m ^ 2)),
    q'.f c = n.succ ↔
      q.f c = n.succ ∨
        (cfg.useNakedSingles = true ∧ ExactNakedSingleCond q.g c n) ∨
        (cfg.useHiddenSingles = true ∧ ExactHiddenSingleCond q.g c n)) ∧
  (∀ (c : Cell m) (n : Fin (m ^ 2)),
    n ∉ q'.g c ↔
      n ∉ q.g c ∨
        S2Antecedent q'.f c n ∨
        (cfg.useLockedCandidates = true ∧ LockedCandidateCond q.g c n))

/-- Helper: two placement functions agreeing on all nonzero digits are equal. -/
private theorem fun_eq_of_succ_iff {m : ℕ} {f₁ f₂ : Cell m → Fin (m ^ 2 + 1)}
    (h : ∀ (c : Cell m) (n : Fin (m ^ 2)), f₁ c = n.succ ↔ f₂ c = n.succ) :
    f₁ = f₂ := by
  funext c
  by_cases h1 : f₁ c = 0
  · by_cases h2 : f₂ c = 0
    · exact h1.trans h2.symm
    · let n : Fin (m ^ 2) := (f₂ c).pred h2
      have hfn2 : f₂ c = n.succ := (Fin.succ_pred _ h2).symm
      have hfn1 : f₁ c = n.succ := (h c n).mpr hfn2
      exact absurd (h1.symm.trans hfn1) (Fin.succ_ne_zero n).symm
  · let n : Fin (m ^ 2) := (f₁ c).pred h1
    have hfn1 : f₁ c = n.succ := (Fin.succ_pred _ h1).symm
    have hfn2 : f₂ c = n.succ := (h c n).mp hfn1
    exact hfn1.trans hfn2.symm

/-- Helper: two candidate functions with the same non-membership relation are equal. -/
private theorem g_eq_of_not_mem_iff {m : ℕ} {g₁ g₂ : Cell m → Finset (Fin (m ^ 2))}
    (h : ∀ (c : Cell m) (n : Fin (m ^ 2)), n ∉ g₁ c ↔ n ∉ g₂ c) :
    g₁ = g₂ := by
  funext c
  ext n
  have := h c n
  tauto

/-- The state transition relation corresponding to parallel application of the strategies in
`cfg` in CSP-formula form (`main.tex:420-550`). -/
def strategyStepRel (m : ℕ) (cfg : StrategyConfig) : StateTransitionRelation m where
  rel := StrategyStepPred cfg
  mono_f h c n hf := (h.1 c n).mpr (Or.inl hf)
  mono_g h c n hnot := (h.2 c n).mpr (Or.inl hnot)
  stutter {q₁ q₂ q₃} h12 h23 hg := by
    have hf : q₂.f = q₃.f := by
      apply fun_eq_of_succ_iff
      intro c n
      constructor
      · intro h2; exact (h23.1 c n).mpr (Or.inl h2)
      · intro h3
        rcases (h23.1 c n).mp h3 with h2 | hns | hhs
        · exact h2
        · exact (h12.1 c n).mpr (Or.inr (Or.inl (by rw [hg]; exact hns)))
        · exact (h12.1 c n).mpr (Or.inr (Or.inr (by rw [hg]; exact hhs)))
    have hg23 : q₂.g = q₃.g := by
      apply g_eq_of_not_mem_iff
      intro c n
      constructor
      · intro h2; exact (h23.2 c n).mpr (Or.inl h2)
      · intro h3
        rcases (h23.2 c n).mp h3 with h2 | hs2 | hlc
        · exact h2
        · rw [← hf] at hs2
          exact q₂.s2 c n hs2
        · exact (h12.2 c n).mpr (Or.inr (Or.inr (by rw [hg]; exact hlc)))
    exact GridState.ext hf hg23

/-- Characterization of `(strategyStepRel m cfg).rel`. -/
theorem strategyStepRel_rel_iff {m : ℕ} (cfg : StrategyConfig) (q q' : GridState m) :
    (strategyStepRel m cfg).rel q q' ↔
      (∀ (c : Cell m) (n : Fin (m ^ 2)),
        q'.f c = n.succ ↔
          q.f c = n.succ ∨
            (cfg.useNakedSingles = true ∧ NakedSingleCond q.g c n) ∨
            (cfg.useHiddenSingles = true ∧ HiddenSingleCond q.g c n)) ∧
      (∀ (c : Cell m) (n : Fin (m ^ 2)),
        n ∉ q'.g c ↔
          n ∉ q.g c ∨
            S2Antecedent q'.f c n ∨
            (cfg.useLockedCandidates = true ∧ LockedCandidateCond q.g c n)) :=
  Iff.rfl

/-- The state transition relation corresponding to parallel application of the strategies in
`cfg` using the exact Section 2.2 single conditions. -/
def exactStrategyStepRel (m : ℕ) (cfg : StrategyConfig) : StateTransitionRelation m where
  rel := ExactStrategyStepPred cfg
  mono_f h c n hf := (h.1 c n).mpr (Or.inl hf)
  mono_g h c n hnot := (h.2 c n).mpr (Or.inl hnot)
  stutter {q₁ q₂ q₃} h12 h23 hg := by
    have hf : q₂.f = q₃.f := by
      apply fun_eq_of_succ_iff
      intro c n
      constructor
      · intro h2; exact (h23.1 c n).mpr (Or.inl h2)
      · intro h3
        rcases (h23.1 c n).mp h3 with h2 | hns | hhs
        · exact h2
        · exact (h12.1 c n).mpr (Or.inr (Or.inl (by rw [hg]; exact hns)))
        · exact (h12.1 c n).mpr (Or.inr (Or.inr (by rw [hg]; exact hhs)))
    have hg23 : q₂.g = q₃.g := by
      apply g_eq_of_not_mem_iff
      intro c n
      constructor
      · intro h2; exact (h23.2 c n).mpr (Or.inl h2)
      · intro h3
        rcases (h23.2 c n).mp h3 with h2 | hs2 | hlc
        · exact h2
        · rw [← hf] at hs2
          exact q₂.s2 c n hs2
        · exact (h12.2 c n).mpr (Or.inr (Or.inr (by rw [hg]; exact hlc)))
    exact GridState.ext hf hg23

/-- Characterization of `(exactStrategyStepRel m cfg).rel`. -/
theorem exactStrategyStepRel_rel_iff {m : ℕ} (cfg : StrategyConfig) (q q' : GridState m) :
    (exactStrategyStepRel m cfg).rel q q' ↔
      (∀ (c : Cell m) (n : Fin (m ^ 2)),
        q'.f c = n.succ ↔
          q.f c = n.succ ∨
            (cfg.useNakedSingles = true ∧ ExactNakedSingleCond q.g c n) ∨
            (cfg.useHiddenSingles = true ∧ ExactHiddenSingleCond q.g c n)) ∧
      (∀ (c : Cell m) (n : Fin (m ^ 2)),
        n ∉ q'.g c ↔
          n ∉ q.g c ∨
            S2Antecedent q'.f c n ∨
            (cfg.useLockedCandidates = true ∧ LockedCandidateCond q.g c n)) :=
  Iff.rfl

/-- `strategyStepRel` is deterministic: each state has at most one successor. -/
theorem strategyStepRel_deterministic {m : ℕ} (cfg : StrategyConfig)
    {q q₁ q₂ : GridState m}
    (h1 : (strategyStepRel m cfg).rel q q₁) (h2 : (strategyStepRel m cfg).rel q q₂) :
    q₁ = q₂ := by
  rw [strategyStepRel_rel_iff] at h1 h2
  have hf : q₁.f = q₂.f :=
    fun_eq_of_succ_iff fun c n ↦ (h1.1 c n).trans (h2.1 c n).symm
  have hg : q₁.g = q₂.g :=
    g_eq_of_not_mem_iff fun c n ↦ by
      rw [h1.2 c n, h2.2 c n, hf]
  exact GridState.ext hf hg

/-- `exactStrategyStepRel` is deterministic: each state has at most one successor. -/
theorem exactStrategyStepRel_deterministic {m : ℕ} (cfg : StrategyConfig)
    {q q₁ q₂ : GridState m}
    (h1 : (exactStrategyStepRel m cfg).rel q q₁)
    (h2 : (exactStrategyStepRel m cfg).rel q q₂) :
    q₁ = q₂ := by
  rw [exactStrategyStepRel_rel_iff] at h1 h2
  have hf : q₁.f = q₂.f :=
    fun_eq_of_succ_iff fun c n ↦ (h1.1 c n).trans (h2.1 c n).symm
  have hg : q₁.g = q₂.g :=
    g_eq_of_not_mem_iff fun c n ↦ by
      rw [h1.2 c n, h2.2 c n, hf]
  exact GridState.ext hf hg

/-- Every final state is a fixed point of `strategyStepRel m cfg`. -/
theorem strategyStepRel_refl_of_isFinalState {m : ℕ} (cfg : StrategyConfig)
    {q : GridState m} (hq : IsFinalState q) :
    (strategyStepRel m cfg).rel q q := by
  rw [strategyStepRel_rel_iff]
  constructor
  · intro c n
    constructor
    · exact Or.inl
    · rintro (hf | ⟨_, hns⟩ | ⟨_, G, hcG, hhs⟩)
      · exact hf
      · have h0 : q.f c ≠ 0 := (isFinalState_iff q).mp hq c
        let d : Fin (m ^ 2) := (q.f c).pred h0
        have hfd : q.f c = d.succ := (Fin.succ_pred (q.f c) h0).symm
        have hd : d ∈ q.g c := q.mem_g_of_f_eq_succ hfd
        have hEq : d = n := by
          by_contra hne
          exact hns d hne hd
        rw [hfd, hEq]
      · rcases final_state_existsUnique_digit_in_group q hq G n with ⟨c₀, ⟨hc₀G, hfc₀⟩, _⟩
        have hc₀mem : n ∈ q.g c₀ := q.mem_g_of_f_eq_succ hfc₀
        have hcEq : c₀ = c := by
          by_contra hne
          exact hhs c₀ (Finset.mem_erase.mpr ⟨hne, hc₀G⟩) hc₀mem
        rw [← hcEq, hfc₀]
  · intro c n
    constructor
    · exact Or.inl
    · rintro (hnot | hs2 | ⟨_, A, B, _, hcBA, hlc⟩)
      · exact hnot
      · exact q.s2 c n hs2
      · rcases final_state_existsUnique_digit_in_group q hq A n with ⟨c₀, ⟨hc₀A, hfc₀⟩, _⟩
        have hc₀mem : n ∈ q.g c₀ := q.mem_g_of_f_eq_succ hfc₀
        have hc₀B : c₀ ∈ B.cells := by
          by_contra hnotB
          exact hlc c₀ (Finset.mem_sdiff.mpr ⟨hc₀A, hnotB⟩) hc₀mem
        rcases Finset.mem_sdiff.mp hcBA with ⟨hcB, hcnotA⟩
        have hne : c₀ ≠ c := fun h ↦ hcnotA (h ▸ hc₀A)
        exact q.s2 c n (s2Antecedent_of_peer hne (inSameGroup_of_mem B hcB hc₀B) hfc₀)

/-- Every final state is a fixed point of `exactStrategyStepRel m cfg`. -/
theorem exactStrategyStepRel_refl_of_isFinalState {m : ℕ} (cfg : StrategyConfig)
    {q : GridState m} (hq : IsFinalState q) :
    (exactStrategyStepRel m cfg).rel q q := by
  have h := strategyStepRel_refl_of_isFinalState cfg hq
  rw [strategyStepRel_rel_iff] at h
  rw [exactStrategyStepRel_rel_iff]
  refine ⟨fun c n ↦ ⟨Or.inl, fun hr ↦ (h.1 c n).mpr ?_⟩, h.2⟩
  rcases hr with hf | ⟨hu, hns⟩ | ⟨hu, hhs⟩
  · exact Or.inl hf
  · exact Or.inr (Or.inl ⟨hu, hns.2⟩)
  · exact Or.inr (Or.inr ⟨hu, hhs.2⟩)

/-- A valid Sudoku matrix `M` is *consistent* with a grid state `q` if `M` extends `q.f` and
every entry `M c.1 c.2` remains a candidate in `q.g c`. -/
def ConsistentWithSolution {m : ℕ}
    (M : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin (m ^ 2)))
    (q : GridState m) : Prop :=
  ExtendsPartialGrid M q.f ∧ ∀ c : Cell m, M c.1 c.2 ∈ q.g c

/-- Every entry of a consistent solution remains a candidate at every cell. -/
theorem ConsistentWithSolution.mem_g {m : ℕ}
    {M : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin (m ^ 2))}
    {q : GridState m} (h : ConsistentWithSolution M q) (c : Cell m) :
    M c.1 c.2 ∈ q.g c :=
  h.2 c

/-- Any valid Sudoku solution extending the initial clues of `q₀ ∈ I(S)` is consistent with
`q₀`. -/
theorem consistentWithSolution_of_isInitialState {m : ℕ}
    {M : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin (m ^ 2))}
    (hM : M.IsSudokuMatrixFinSq) {S : Finset (Cell m)} {q₀ : GridState m}
    (hI : IsInitialState S q₀) (hext : ExtendsPartialGrid M q₀.f) :
    ConsistentWithSolution M q₀ := by
  rw [isInitialState_iff] at hI
  rw [extendsPartialGrid_iff] at hext
  refine ⟨(extendsPartialGrid_iff M q₀.f).mpr hext, fun c ↦ ?_⟩
  by_contra hnot
  have hant : S2Antecedent q₀.f c (M c.1 c.2) := (hI.2.2 c (M c.1 c.2)).mp hnot
  rw [s2Antecedent_iff] at hant
  rcases hant with ⟨h0, hne⟩ | ⟨c', hne, hG, hfc'⟩
  · let n' : Fin (m ^ 2) := (q₀.f c).pred h0
    have hfc : q₀.f c = n'.succ := (Fin.succ_pred _ h0).symm
    exact hne (by rw [hfc, hext c n' hfc])
  · exact isSudokuMatrixFinSq_ne_of_inSameGroup hM (inSameGroup_symm hG) hne
      (hext c' (M c.1 c.2) hfc')

/-- Any `exactStrategyStepRel` transition preserves consistency with any valid Sudoku
solution `M`. -/
theorem exactStrategyStepRel_preserves_consistent {m : ℕ} (cfg : StrategyConfig)
    {M : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin (m ^ 2))}
    (hM : M.IsSudokuMatrixFinSq) {q q' : GridState m}
    (hrel : (exactStrategyStepRel m cfg).rel q q')
    (hcon : ConsistentWithSolution M q) :
    ConsistentWithSolution M q' := by
  rw [exactStrategyStepRel_rel_iff] at hrel
  have hext_q := (extendsPartialGrid_iff M q.f).mp hcon.1
  have hext' : ∀ (c : Cell m) (n : Fin (m ^ 2)), q'.f c = n.succ → M c.1 c.2 = n := by
    intro c n hfc'
    rcases (hrel.1 c n).mp hfc' with hfc | ⟨_, _, hns⟩ | ⟨_, _, G, hcG, hhs⟩
    · exact hext_q c n hfc
    · by_contra hne
      exact hns (M c.1 c.2) hne (hcon.2 c)
    · rcases isSudokuMatrixFinSq_exists_in_group hM G n with ⟨c₀, hc₀G, hMc₀⟩
      have hc₀mem : n ∈ q.g c₀ := hMc₀ ▸ hcon.2 c₀
      have hcEq : c₀ = c := by
        by_contra hne
        exact hhs c₀ (Finset.mem_erase.mpr ⟨hne, hc₀G⟩) hc₀mem
      rw [← hcEq, hMc₀]
  refine ⟨(extendsPartialGrid_iff M q'.f).mpr hext', fun c ↦ ?_⟩
  by_contra hnot
  rcases (hrel.2 c (M c.1 c.2)).mp hnot with hnotq | hs2 | ⟨_, A, B, _, hcBA, hlc⟩
  · exact hnotq (hcon.2 c)
  · rw [s2Antecedent_iff] at hs2
    rcases hs2 with ⟨h0, hne⟩ | ⟨c', hne, hG, hfc'⟩
    · let n' : Fin (m ^ 2) := (q'.f c).pred h0
      have hfc : q'.f c = n'.succ := (Fin.succ_pred _ h0).symm
      exact hne (by rw [hfc, hext' c n' hfc])
    · exact isSudokuMatrixFinSq_ne_of_inSameGroup hM (inSameGroup_symm hG) hne
        (hext' c' (M c.1 c.2) hfc')
  · rcases isSudokuMatrixFinSq_exists_in_group hM A (M c.1 c.2) with ⟨c₀, hc₀A, hMc₀⟩
    have hc₀mem : M c.1 c.2 ∈ q.g c₀ := hMc₀ ▸ hcon.2 c₀
    have hc₀B : c₀ ∈ B.cells := by
      by_contra hnotB
      exact hlc c₀ (Finset.mem_sdiff.mpr ⟨hc₀A, hnotB⟩) hc₀mem
    rcases Finset.mem_sdiff.mp hcBA with ⟨hcB, hcnotA⟩
    have hne : c₀ ≠ c := fun h ↦ hcnotA (h ▸ hc₀A)
    exact isSudokuMatrixFinSq_ne_of_inSameGroup hM (inSameGroup_of_mem B hc₀B hcB) hne hMc₀

/-- Every `strategyStepRel` transition implies `exactStrategyStepRel` whenever `1 ≤ m`
(`main.tex:496-498`, `main.tex:508`). -/
theorem strategyStepRel_imp_exact {m : ℕ} (hm : 1 ≤ m) (cfg : StrategyConfig)
    {q q' : GridState m} (hrel : (strategyStepRel m cfg).rel q q') :
    (exactStrategyStepRel m cfg).rel q q' := by
  rw [strategyStepRel_rel_iff] at hrel
  rw [exactStrategyStepRel_rel_iff]
  refine ⟨fun c n ↦ ⟨?_, ?_⟩, hrel.2⟩
  · intro hfc'
    rcases (hrel.1 c n).mp hfc' with hfc | ⟨hu, hns⟩ | ⟨hu, G, hcG, hhs⟩
    · exact Or.inl hfc
    · exact Or.inr (Or.inl ⟨hu, (nakedSingleCond_iff_exact_on_state q c n).mp hns⟩)
    · refine Or.inr (Or.inr ⟨hu, ?_, G, hcG, hhs⟩)
      by_contra hnot
      have hall : ∀ c' ∈ G.cells, n ∉ q.g c' := by
        intro c' hc'G
        by_cases heq : c' = c
        · exact heq ▸ hnot
        · exact hhs c' (Finset.mem_erase.mpr ⟨heq, hc'G⟩)
      by_cases hm1 : m = 1
      · subst hm1
        rcases q.s1 c with ⟨n', hn'⟩
        have hEq : n' = n := Fin.ext (by omega)
        exact hnot (hEq ▸ hn')
      · have hcard : 2 ≤ G.cells.card := by
          rw [G.card_cells]
          have hm2 : 2 ≤ m := by omega
          nlinarith
        have hother : (G.cells.erase c).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hcG]
          omega
        rcases hother with ⟨c', hc'⟩
        rcases Finset.mem_erase.mp hc' with ⟨hne, hc'G⟩
        have hhs' : HiddenSingleCond q.g c' n :=
          ⟨G, hc'G, fun c'' hc'' ↦ hall c'' (Finset.mem_erase.mp hc'').2⟩
        have hfc'' : q'.f c' = n.succ := (hrel.1 c' n).mpr (Or.inr (Or.inr ⟨hu, hhs'⟩))
        rcases prop_state q' (inSameGroup_of_mem G hcG hc'G) (hfc'.trans hfc''.symm) with
          hEq | h0
        · exact hne hEq.symm
        · exact Fin.succ_ne_zero n (hfc'.symm.trans h0)
  · rintro (hfc | ⟨hu, _, hns⟩ | ⟨hu, _, hhs⟩)
    · exact (hrel.1 c n).mpr (Or.inl hfc)
    · exact (hrel.1 c n).mpr (Or.inr (Or.inl ⟨hu, hns⟩))
    · exact (hrel.1 c n).mpr (Or.inr (Or.inr ⟨hu, hhs⟩))

/-- Whenever a state `q` is consistent with a valid Sudoku solution `M`, `exactStrategyStepRel`
and `strategyStepRel` coincide at `q`. -/
theorem exactStrategyStepRel_imp_paper_of_consistent {m : ℕ} (cfg : StrategyConfig)
    {M : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin (m ^ 2))}
    (hM : M.IsSudokuMatrixFinSq) {q q' : GridState m}
    (hcon : ConsistentWithSolution M q)
    (hrel : (exactStrategyStepRel m cfg).rel q q') :
    (strategyStepRel m cfg).rel q q' := by
  rw [exactStrategyStepRel_rel_iff] at hrel
  rw [strategyStepRel_rel_iff]
  refine ⟨fun c n ↦ ⟨?_, ?_⟩, hrel.2⟩
  · intro hfc'
    rcases (hrel.1 c n).mp hfc' with hfc | ⟨hu, _, hns⟩ | ⟨hu, _, hhs⟩
    · exact Or.inl hfc
    · exact Or.inr (Or.inl ⟨hu, hns⟩)
    · exact Or.inr (Or.inr ⟨hu, hhs⟩)
  · rintro (hfc | ⟨hu, hns⟩ | ⟨hu, G, hcG, hhs⟩)
    · exact (hrel.1 c n).mpr (Or.inl hfc)
    · exact (hrel.1 c n).mpr
        (Or.inr (Or.inl ⟨hu, (nakedSingleCond_iff_exact_on_state q c n).mp hns⟩))
    · refine (hrel.1 c n).mpr (Or.inr (Or.inr ⟨hu, ?_, G, hcG, hhs⟩))
      rcases isSudokuMatrixFinSq_exists_in_group hM G n with ⟨c₀, hc₀G, hMc₀⟩
      have hc₀mem : n ∈ q.g c₀ := hMc₀ ▸ hcon.2 c₀
      have hcEq : c₀ = c := by
        by_contra hne
        exact hhs c₀ (Finset.mem_erase.mpr ⟨hne, hc₀G⟩) hc₀mem
      exact hcEq ▸ hc₀mem

/-- Soundness / properness of exact strategy-solvability: every strategy-solvable initial
state under `exactStrategyStepRel cfg` is a proper Sudoku (`IsProperSudoku`, unique valid
Sudoku solution). -/
theorem exactStrategySolvable_isProperSudoku {m : ℕ} (cfg : StrategyConfig)
    (S : Finset (Cell m)) (q₀ : GridState m)
    (hsol : IsStrategySolvable (sudokuModel (exactStrategyStepRel m cfg) S) q₀) :
    IsProperSudoku q₀.f := by
  rw [isStrategySolvable_iff] at hsol
  rcases hsol with ⟨k, seq, h0, hI, hF, hseq⟩
  simp only [sudokuModel_I, Set.mem_ofPred_eq, sudokuModel_F, sudokuModel_R] at hI hF hseq
  rw [isTransitionSeq_iff] at hseq
  let qf := seq (Fin.last k)
  let M₀ := qf.toSolutionMatrix hF
  have hM₀ : M₀.IsSudokuMatrixFinSq := corollary_final_state_is_sudoku_solution qf hF
  have hmono : ∀ (i : Fin (k + 1)) (c : Cell m) (n : Fin (m ^ 2)),
      (seq 0).f c = n.succ → (seq i).f c = n.succ := by
    intro i
    induction i using Fin.induction with
    | zero => intro c n h; exact h
    | succ j ih =>
      intro c n h
      exact (exactStrategyStepRel m cfg).mono_f (hseq j) c n (ih c n h)
  have hext₀ : ExtendsPartialGrid M₀ q₀.f := by
    rw [extendsPartialGrid_iff]
    intro c n hfc
    have hff : qf.f c = n.succ := hmono (Fin.last k) c n (h0.symm ▸ hfc)
    have hsucc : (M₀ c.1 c.2).succ = n.succ := by
      dsimp only [M₀]
      rw [qf.toSolutionMatrix_apply hF, hff]
    exact Fin.succ_injective _ hsucc
  rw [isProperSudoku_iff]
  refine ⟨M₀, ⟨hM₀, hext₀⟩, ?_⟩
  rintro M ⟨hM, hext⟩
  have hcon_all : ∀ i : Fin (k + 1), ConsistentWithSolution M (seq i) := by
    intro i
    induction i using Fin.induction with
    | zero =>
      rw [h0]
      exact consistentWithSolution_of_isInitialState hM hI hext
    | succ j ih =>
      exact exactStrategyStepRel_preserves_consistent cfg hM (hseq j) ih
  have hconf := hcon_all (Fin.last k)
  have hextf := (extendsPartialGrid_iff M qf.f).mp hconf.1
  exact Matrix.ext fun i j ↦ hextf (i, j) (M₀ i j) (qf.toSolutionMatrix_apply hF i j).symm

/-- Soundness / properness of formula-form strategy-solvability (`main.tex:191`,
`main.tex:272`): every strategy-solvable initial state under `strategyStepRel m cfg` (with
`1 ≤ m`) is a proper Sudoku. -/
theorem strategySolvable_isProperSudoku {m : ℕ} (hm : 1 ≤ m) (cfg : StrategyConfig)
    (S : Finset (Cell m)) (q₀ : GridState m)
    (hsol : IsStrategySolvable (sudokuModel (strategyStepRel m cfg) S) q₀) :
    IsProperSudoku q₀.f := by
  rw [isStrategySolvable_iff] at hsol
  rcases hsol with ⟨k, seq, h0, hI, hF, hseq⟩
  simp only [sudokuModel_I, sudokuModel_F, sudokuModel_R, Set.mem_ofPred_eq] at hI hF hseq
  rw [isTransitionSeq_iff] at hseq
  refine exactStrategySolvable_isProperSudoku cfg S q₀ ((isStrategySolvable_iff _ _).mpr ?_)
  refine ⟨k, seq, h0, ?_, ?_, ?_⟩
  · simpa [sudokuModel_I] using hI
  · simpa [sudokuModel_F] using hF
  · rw [sudokuModel_R, isTransitionSeq_iff]
    exact fun s ↦ strategyStepRel_imp_exact hm cfg (hseq s)

/-- Exact equivalence between formula-form strategy-solvability and exact Section 2.2
strategy-solvability (`main.tex:496-498`, `main.tex:508`). -/
theorem isStrategySolvable_strategyStepRel_iff_exact {m : ℕ} (hm : 1 ≤ m)
    (cfg : StrategyConfig) (S : Finset (Cell m)) (q₀ : GridState m) :
    IsStrategySolvable (sudokuModel (strategyStepRel m cfg) S) q₀ ↔
      IsStrategySolvable (sudokuModel (exactStrategyStepRel m cfg) S) q₀ := by
  constructor
  · intro hsol
    rw [isStrategySolvable_iff] at hsol ⊢
    rcases hsol with ⟨k, seq, h0, hI, hF, hseq⟩
    simp only [sudokuModel_I, sudokuModel_F, sudokuModel_R, Set.mem_ofPred_eq] at hI hF hseq
    rw [isTransitionSeq_iff] at hseq
    refine ⟨k, seq, h0, ?_, ?_, ?_⟩
    · simpa [sudokuModel_I] using hI
    · simpa [sudokuModel_F] using hF
    · rw [sudokuModel_R, isTransitionSeq_iff]
      exact fun s ↦ strategyStepRel_imp_exact hm cfg (hseq s)
  · intro hsol
    have hprop := exactStrategySolvable_isProperSudoku cfg S q₀ hsol
    rw [isProperSudoku_iff] at hprop
    rcases hprop with ⟨M, ⟨hM, hext⟩, _⟩
    rw [isStrategySolvable_iff] at hsol ⊢
    rcases hsol with ⟨k, seq, h0, hI, hF, hseq⟩
    simp only [sudokuModel_I, Set.mem_ofPred_eq, sudokuModel_F, sudokuModel_R] at hI hF hseq
    rw [isTransitionSeq_iff] at hseq
    have hcon_all : ∀ i : Fin (k + 1), ConsistentWithSolution M (seq i) := by
      intro i
      induction i using Fin.induction with
      | zero =>
        rw [h0]
        exact consistentWithSolution_of_isInitialState hM hI hext
      | succ j ih =>
        exact exactStrategyStepRel_preserves_consistent cfg hM (hseq j) ih
    refine ⟨k, seq, h0, ?_, ?_, ?_⟩
    · simpa [sudokuModel_I] using hI
    · simpa [sudokuModel_F] using hF
    · rw [sudokuModel_R, isTransitionSeq_iff]
      exact fun s ↦
        exactStrategyStepRel_imp_paper_of_consistent cfg hM (hcon_all s.castSucc) (hseq s)

/-- SSC equivalence between `strategyStepRel` and `exactStrategyStepRel` (`main.tex:496-508`). -/
theorem strategySolvableClues_strategyStepRel_iff_exact {m : ℕ} (hm : 1 ≤ m)
    (cfg : StrategyConfig) (S : Finset (Cell m)) :
    StrategySolvableClues (strategyStepRel m cfg) S ↔
      StrategySolvableClues (exactStrategyStepRel m cfg) S := by
  simp only [strategySolvableClues_iff]
  exact exists_congr fun q₀ ↦ isStrategySolvable_strategyStepRel_iff_exact hm cfg S q₀

/-- Along any transition sequence, clue cells keep their initial digits and singleton candidate
sets (`main.tex:566-567`). -/
theorem clue_cell_invariant_of_transitionSeq {m k : ℕ} (R : StateTransitionRelation m)
    {S : Finset (Cell m)} {seq : Fin (k + 1) → GridState m}
    (hI : IsInitialState S (seq 0)) (hseq : IsTransitionSeq R k seq)
    {c : Cell m} (hc : c ∈ S) :
    ∀ i : Fin (k + 1), (seq i).f c = (seq 0).f c ∧ (seq i).g c = (seq 0).g c := by
  rw [isInitialState_iff] at hI
  rw [isTransitionSeq_iff] at hseq
  have h0 : (seq 0).f c ≠ 0 := hI.1 c hc
  let d : Fin (m ^ 2) := ((seq 0).f c).pred h0
  have hfd : (seq 0).f c = d.succ := (Fin.succ_pred _ h0).symm
  have hgd : (seq 0).g c = {d} := (seq 0).g_eq_singleton_of_f_eq_succ hfd
  intro i
  induction i using Fin.induction with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    have hfj : (seq j.castSucc).f c = d.succ := ih.1.trans hfd
    have hfnext : (seq j.succ).f c = d.succ := R.mono_f (hseq j) c d hfj
    have hgnext : (seq j.succ).g c = {d} := (seq j.succ).g_eq_singleton_of_f_eq_succ hfnext
    exact ⟨hfnext.trans hfd.symm, hgnext.trans hgd.symm⟩

/-- Every full clue grid `S = Finset.univ` is strategy-solvable in `0` steps via
`flatCyclicSudokuMatrix m`. -/
theorem strategySolvableClues_univ (m : ℕ) (cfg : StrategyConfig) :
    StrategySolvableClues (strategyStepRel m cfg) Finset.univ := by
  rw [strategySolvableClues_iff]
  let M := flatCyclicSudokuMatrix m
  have hM := isSudokuMatrixFinSq_flatCyclicSudokuMatrix m
  let q₀ := gridStateOfSudokuMatrix M hM
  refine ⟨q₀, (isStrategySolvable_iff _ _).mpr ⟨0, fun _ ↦ q₀, rfl, ?_, ?_, ?_⟩⟩
  · simpa [sudokuModel_I] using isInitialState_univ_gridStateOfSudokuMatrix M hM
  · simpa [sudokuModel_F] using isFinalState_gridStateOfSudokuMatrix M hM
  · exact (isTransitionSeq_iff _ _ _).mpr fun s ↦ Fin.elim0 s

/-- For `2 ≤ m`, the empty clue set `∅` is never strategy-solvable under `strategyStepRel`. -/
theorem not_strategySolvableClues_empty {m : ℕ} (hm : 2 ≤ m) (cfg : StrategyConfig) :
    ¬ StrategySolvableClues (strategyStepRel m cfg) ∅ := by
  rw [strategySolvableClues_iff]
  rintro ⟨q₀, hsol⟩
  rw [isStrategySolvable_iff] at hsol
  rcases hsol with ⟨k, seq, h0, hI, hF, hseq⟩
  simp only [sudokuModel_I, Set.mem_ofPred_eq, sudokuModel_F, sudokuModel_R] at hI hF hseq
  rw [isInitialState_iff] at hI
  rw [isFinalState_iff] at hF
  rw [isTransitionSeq_iff] at hseq
  have hf0 : ∀ c : Cell m, q₀.f c = 0 := fun c ↦ hI.2.1 c (Finset.notMem_empty c)
  have hg0 : ∀ (c : Cell m) (n : Fin (m ^ 2)), n ∈ q₀.g c := by
    intro c n
    by_contra hnot
    have hant := (hI.2.2 c n).mp hnot
    rw [s2Antecedent_iff] at hant
    rcases hant with ⟨h0c, _⟩ | ⟨c', _, _, hfc'⟩
    · exact h0c (hf0 c)
    · exact Fin.succ_ne_zero n (hfc'.symm.trans (hf0 c'))
  have hfixed : ∀ q' : GridState m, (strategyStepRel m cfg).rel q₀ q' → q' = q₀ := by
    intro q' hrel
    rw [strategyStepRel_rel_iff] at hrel
    have hfq' : q'.f = q₀.f := by
      apply fun_eq_of_succ_iff
      intro c n
      constructor
      · intro hfc'
        rcases (hrel.1 c n).mp hfc' with hfc | ⟨_, hns⟩ | ⟨_, G, hcG, hhs⟩
        · exact hfc
        · have h2 : 2 ≤ m ^ 2 := by nlinarith
          let n' : Fin (m ^ 2) := if n.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
          have hne : n' ≠ n := by
            intro h
            have hv := congrArg Fin.val h
            dsimp only [n'] at hv
            by_cases h0n : n.val = 0
            · simp only [h0n, ↓reduceIte] at hv
              omega
            · simp only [h0n, ↓reduceIte] at hv
              omega
          exact (hns n' hne (hg0 c n')).elim
        · have hcard : 2 ≤ G.cells.card := by rw [G.card_cells]; nlinarith
          have hne_er : (G.cells.erase c).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hcG]
            omega
          rcases hne_er with ⟨c', hc'⟩
          exact (hhs c' hc' (hg0 c' n)).elim
      · intro hfc; exact absurd (hfc.symm.trans (hf0 c)) (Fin.succ_ne_zero n)
    have hgq' : q'.g = q₀.g := by
      apply g_eq_of_not_mem_iff
      intro c n
      constructor
      · intro hnot
        rcases (hrel.2 c n).mp hnot with hnot0 | hs2 | ⟨_, A, B, hinter, _, hlc⟩
        · exact hnot0
        · rw [hfq'] at hs2
          exact q₀.s2 c n hs2
        · have hsdiff : (A.cells \ B.cells).Nonempty := by
            rw [← Finset.card_pos]
            have hsum := Finset.card_sdiff_add_card_inter A.cells B.cells
            have hA : A.cells.card = m ^ 2 := A.card_cells
            have hlt : m < m ^ 2 := by nlinarith
            omega
          rcases hsdiff with ⟨c', hc'⟩
          exact (hlc c' hc' (hg0 c' n)).elim
      · intro hnot0; exact (hnot0 (hg0 c n)).elim
    exact GridState.ext hfq' hgq'
  have hconst : ∀ i : Fin (k + 1), seq i = q₀ := by
    intro i
    induction i using Fin.induction with
    | zero => exact h0
    | succ j ih =>
      have hrel := hseq j
      rw [ih] at hrel
      exact hfixed (seq j.succ) hrel
  have hlast : seq (Fin.last k) = q₀ := hconst (Fin.last k)
  rw [hlast] at hF
  have hm2 : 0 < m ^ 2 := by nlinarith
  exact hF (⟨0, hm2⟩, ⟨0, hm2⟩) (hf0 (⟨0, hm2⟩, ⟨0, hm2⟩))

end Papers.arxiv_2005_14098
