module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikołaj Bojańczyk, Edon Kelmendi, Rafał
   Stefański, Georg Zetzsche, "Extensions of $\omega$-Regular Languages", arXiv:2002.09393,
   https://arxiv.org/abs/2002.09393. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_09393.Logic
public import Papers.arxiv_2002_09393.UnbCountBetween

import Mathlib.Tactic.Linarith

/-!
# `MSO+langU` Formulas for Unbounded Contiguous Blocks and Gap Counts

Formalizes `HasUnbBlocks` (`langUFormula`), set infinity (`isInfiniteFormula`), and the dichotomy
`Phi0Sem ∨ Psi0Sem` (`unbCountBetweenFormula`) as explicit `MSOPlusLFormula Bool` formulas over
`langU`, together with exact semantics and free-variable bounds.

## Main definitions

* `langUFormula`: `MSO+langU` formula expressing `HasUnbBlocks (V S)`.
* `isInfiniteFormula`: `MSO+langU` formula expressing `(V X).Infinite`.
* `sameGapFormula`, `sameBlockFormula`, `isFirstBlockFormula`, `isLastBlockFormula`,
  `nextBlockFormula`: block-structure formulas in `MSO+langU`.
* `phi0Formula`, `psi0Formula`, `unbCountBetweenFormula`: explicit `MSO+langU` formalization of
  `Phi0Sem`, `Psi0Sem`, and `HasUnbCountBetween`.

## Main results

* `realize_langUFormula`, `freeFOVars_langUFormula`, `freeSOVars_langUFormula`.
* `realize_isInfiniteFormula`, `freeFOVars_isInfiniteFormula`, `freeSOVars_isInfiniteFormula`.
* `realize_unbCountBetweenFormula`, `freeFOVars_unbCountBetweenFormula`,
  `freeSOVars_unbCountBetweenFormula`.
-/

public section

namespace Papers.arxiv_2002_09393

open Cslib

/-! ### Free-variable helpers for `bigAnd` and `bigOr` -/

/-- Free FO variables of `bigAnd` are contained in any common upper bound `s`. -/
theorem freeFOVars_bigAnd_subset {α : Type} {fs : List (MSOPlusLFormula α)} {s : Finset ℕ}
    (h : ∀ φ ∈ fs, φ.freeFOVars ⊆ s) : (MSOPlusLFormula.bigAnd fs).freeFOVars ⊆ s := by
  induction fs with
  | nil => simp [MSOPlusLFormula.bigAnd_nil]
  | cons φ rest ih =>
    intro a ha
    simp only [MSOPlusLFormula.bigAnd_cons, MSOPlusLFormula.freeFOVars_and, Finset.mem_union] at ha
    rcases ha with ha | ha
    · exact h φ (List.mem_cons_self ..) ha
    · exact ih (fun ψ hψ ↦ h ψ (List.mem_cons_of_mem _ hψ)) ha

/-- Free SO variables of `bigAnd` are contained in any common upper bound `s`. -/
theorem freeSOVars_bigAnd_subset {α : Type} [Fintype α] {fs : List (MSOPlusLFormula α)}
    {s : Finset ℕ} (h : ∀ φ ∈ fs, φ.freeSOVars ⊆ s) :
    (MSOPlusLFormula.bigAnd fs).freeSOVars ⊆ s := by
  induction fs with
  | nil => simp [MSOPlusLFormula.bigAnd_nil]
  | cons φ rest ih =>
    intro a ha
    simp only [MSOPlusLFormula.bigAnd_cons, MSOPlusLFormula.freeSOVars_and, Finset.mem_union] at ha
    rcases ha with ha | ha
    · exact h φ (List.mem_cons_self ..) ha
    · exact ih (fun ψ hψ ↦ h ψ (List.mem_cons_of_mem _ hψ)) ha

/-- Free FO variables of `bigOr` are contained in any common upper bound `s`. -/
theorem freeFOVars_bigOr_subset {α : Type} {fs : List (MSOPlusLFormula α)} {s : Finset ℕ}
    (h : ∀ φ ∈ fs, φ.freeFOVars ⊆ s) : (MSOPlusLFormula.bigOr fs).freeFOVars ⊆ s := by
  induction fs with
  | nil => simp [MSOPlusLFormula.bigOr_nil]
  | cons φ rest ih =>
    intro a ha
    simp only [MSOPlusLFormula.bigOr_cons, MSOPlusLFormula.freeFOVars_or, Finset.mem_union] at ha
    rcases ha with ha | ha
    · exact h φ (List.mem_cons_self ..) ha
    · exact ih (fun ψ hψ ↦ h ψ (List.mem_cons_of_mem _ hψ)) ha

/-- Free SO variables of `bigOr` are contained in any common upper bound `s`. -/
theorem freeSOVars_bigOr_subset {α : Type} [Fintype α] {fs : List (MSOPlusLFormula α)}
    {s : Finset ℕ} (h : ∀ φ ∈ fs, φ.freeSOVars ⊆ s) :
    (MSOPlusLFormula.bigOr fs).freeSOVars ⊆ s := by
  induction fs with
  | nil => simp [MSOPlusLFormula.bigOr_nil]
  | cons φ rest ih =>
    intro a ha
    simp only [MSOPlusLFormula.bigOr_cons, MSOPlusLFormula.freeSOVars_or, Finset.mem_union] at ha
    rcases ha with ha | ha
    · exact h φ (List.mem_cons_self ..) ha
    · exact ih (fun ψ hψ ↦ h ψ (List.mem_cons_of_mem _ hψ)) ha

/-! ### `langUFormula` and `isInfiniteFormula` -/

/-- `MSO+langU` formula asserting `HasUnbBlocks (V S)`, using fresh auxiliary variables `C = S + 1`
and `x = 0`. -/
def langUFormula (S : ℕ) : MSOPlusLFormula Bool :=
  let C := S + 1
  .exSet C (.and
    (.all 0 (.iff (.mem 0 C) (.not (.mem 0 S))))
    (.langPred (fun b ↦ if b then S else C)))

/-- Semantics of `langUFormula`. -/
theorem realize_langUFormula (S : ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (langUFormula S).Realize langU v V ↔ HasUnbBlocks (V S) := by
  classical
  rw [hasUnbBlocks_iff]
  simp only [langUFormula, MSOPlusLFormula.realize_exSet, MSOPlusLFormula.realize_and,
    MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_iff, MSOPlusLFormula.realize_mem,
    MSOPlusLFormula.realize_not, MSOPlusLFormula.realize_langPred, Function.update_self]
  have hne : S ≠ S + 1 := by omega
  simp only [Function.update_of_ne hne]
  constructor
  · rintro ⟨C, _, w, hw, hwU⟩
    rw [mem_langU_iff] at hwU
    intro n
    obtain ⟨k, hk⟩ := hwU n
    refine ⟨k, fun j hj ↦ ?_⟩
    have htrue := hw (k + j) true
    simp only [↓reduceIte, Function.update_of_ne hne] at htrue
    exact htrue.2 (hk j hj)
  · intro hU
    refine ⟨(V S)ᶜ, fun a ↦ by simp, ⟨fun i ↦ decide (i ∈ V S)⟩, ?_, ?_⟩
    · intro i b
      cases b <;> simp
    · rw [mem_langU_iff]
      intro n
      obtain ⟨k, hk⟩ := hU n
      exact ⟨k, fun j hj ↦ by simp [hk j hj]⟩

/-- Free FO variables of `langUFormula`. -/
theorem freeFOVars_langUFormula (S : ℕ) : (langUFormula S).freeFOVars = ∅ := by
  simp [langUFormula]

/-- Free SO variables of `langUFormula`. -/
theorem freeSOVars_langUFormula (S : ℕ) : (langUFormula S).freeSOVars ⊆ {S} := by
  intro X hX
  simp only [langUFormula, MSOPlusLFormula.freeSOVars_exSet, MSOPlusLFormula.freeSOVars_and,
    MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_iff, MSOPlusLFormula.freeSOVars_mem,
    MSOPlusLFormula.freeSOVars_not, MSOPlusLFormula.freeSOVars_langPred, Finset.mem_erase,
    Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hX
  obtain ⟨hne, hmem⟩ := hX
  rcases hmem with (rfl | rfl) | ⟨b, hb⟩
  · exact absurd rfl hne
  · exact Finset.mem_singleton_self X
  · cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hb
      exact absurd hb.symm hne
    · simp only [↓reduceIte] at hb
      exact Finset.mem_singleton.2 hb.symm

/-- `MSO+langU` formula asserting `(V X).Infinite`. -/
def isInfiniteFormula (X : ℕ) : MSOPlusLFormula Bool :=
  .all 0 (.ex 1 (.and (.lt 0 1) (.mem 1 X)))

/-- Semantics of `isInfiniteFormula`. -/
theorem realize_isInfiniteFormula (X : ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (isInfiniteFormula X).Realize langU v V ↔ (V X).Infinite := by
  simp only [isInfiniteFormula, MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_ex,
    MSOPlusLFormula.realize_and, MSOPlusLFormula.realize_lt, MSOPlusLFormula.realize_mem,
    Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 1)]
  constructor
  · intro h
    rw [Set.infinite_iff_exists_gt]
    intro a; obtain ⟨b, hlt, hb⟩ := h a; exact ⟨b, hb, hlt⟩
  · intro h a
    obtain ⟨b, hb, hlt⟩ := h.exists_gt a
    exact ⟨b, hlt, hb⟩

/-- Free FO variables of `isInfiniteFormula`. -/
theorem freeFOVars_isInfiniteFormula (X : ℕ) : (isInfiniteFormula X).freeFOVars = ∅ := by
  ext a; simp [isInfiniteFormula]; omega

/-- Free SO variables of `isInfiniteFormula`. -/
theorem freeSOVars_isInfiniteFormula (X : ℕ) : (isInfiniteFormula X).freeSOVars ⊆ {X} := by
  intro Z hZ
  simp only [isInfiniteFormula, MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_ex,
    MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_lt, MSOPlusLFormula.freeSOVars_mem,
    Finset.empty_union, Finset.mem_singleton] at hZ
  exact Finset.mem_singleton.2 hZ

/-! ### Block-structure formulas and `unbCountBetweenFormula` -/

/-- `MSO+langU` formula asserting `SameGap (V B) (v u) (v w)`. -/
def sameGapFormula (B u w tmp : ℕ) : MSOPlusLFormula Bool :=
  .all tmp (.imp (.mem tmp B) (.not (.and (.lt u tmp) (.lt tmp w))))

/-- Semantics of `sameGapFormula`. -/
theorem realize_sameGapFormula {B u w tmp : ℕ} (hu : tmp ≠ u) (hw : tmp ≠ w)
    (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (sameGapFormula B u w tmp).Realize langU v V ↔ SameGap (V B) (v u) (v w) := by
  rw [sameGap_iff]
  simp [sameGapFormula, Function.update_of_ne hu.symm, Function.update_of_ne hw.symm]

/-- `MSO+langU` formula asserting `SameBlock (V C) (v u) (v w)`. -/
def sameBlockFormula (C u w tmp : ℕ) : MSOPlusLFormula Bool :=
  .and (.mem u C) (.and (.mem w C)
    (.all tmp (.imp (.or (.and (.le u tmp) (.le tmp w)) (.and (.le w tmp) (.le tmp u)))
      (.mem tmp C))))

/-- Semantics of `sameBlockFormula`. -/
theorem realize_sameBlockFormula {C u w tmp : ℕ} (hu : tmp ≠ u) (hw : tmp ≠ w)
    (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (sameBlockFormula C u w tmp).Realize langU v V ↔ SameBlock (V C) (v u) (v w) := by
  rw [sameBlock_iff]
  simp only [sameBlockFormula, MSOPlusLFormula.realize_and, MSOPlusLFormula.realize_mem,
    MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_imp, MSOPlusLFormula.realize_or,
    MSOPlusLFormula.realize_le, Function.update_self,
    Function.update_of_ne hu.symm, Function.update_of_ne hw.symm]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun z ↦ ⟨fun h h1 h2 ↦ h ?_, fun h h1 ↦ h ?_ ?_⟩
  · rcases le_total (v u) (v w) with hle | hle
    · exact Or.inl ⟨by rwa [min_eq_left hle] at h1, by rwa [max_eq_right hle] at h2⟩
    · exact Or.inr ⟨by rwa [min_eq_right hle] at h1, by rwa [max_eq_left hle] at h2⟩
  · rcases h1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  · rcases h1 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega

/-- `MSO+langU` formula asserting `IsFirstBlock (V C) (V B) (v x)`. -/
def isFirstBlockFormula (C B x y tmp : ℕ) : MSOPlusLFormula Bool :=
  .and (.mem x C)
    (.all y (.imp (.and (.mem y C) (.and (.lt y x) (sameGapFormula B y x tmp)))
      (sameBlockFormula C y x tmp)))

/-- Semantics of `isFirstBlockFormula`. -/
theorem realize_isFirstBlockFormula {C B x y tmp : ℕ}
    (hxy : y ≠ x) (htx : tmp ≠ x) (hty : tmp ≠ y) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (isFirstBlockFormula C B x y tmp).Realize langU v V ↔ IsFirstBlock (V C) (V B) (v x) := by
  rw [isFirstBlock_iff]
  simp only [isFirstBlockFormula, MSOPlusLFormula.realize_and,
    MSOPlusLFormula.realize_mem, MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_imp,
    MSOPlusLFormula.realize_lt, realize_sameGapFormula hty htx, realize_sameBlockFormula hty htx,
    Function.update_self, Function.update_of_ne hxy.symm, and_imp]

/-- `MSO+langU` formula asserting `IsLastBlock (V C) (V B) (v x)`. -/
def isLastBlockFormula (C B x y tmp : ℕ) : MSOPlusLFormula Bool :=
  .and (.mem x C)
    (.all y (.imp (.and (.mem y C) (.and (.lt x y) (sameGapFormula B x y tmp)))
      (sameBlockFormula C x y tmp)))

/-- Semantics of `isLastBlockFormula`. -/
theorem realize_isLastBlockFormula {C B x y tmp : ℕ}
    (hxy : y ≠ x) (htx : tmp ≠ x) (hty : tmp ≠ y) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (isLastBlockFormula C B x y tmp).Realize langU v V ↔ IsLastBlock (V C) (V B) (v x) := by
  rw [isLastBlock_iff]
  simp only [isLastBlockFormula, MSOPlusLFormula.realize_and,
    MSOPlusLFormula.realize_mem, MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_imp,
    MSOPlusLFormula.realize_lt, realize_sameGapFormula htx hty, realize_sameBlockFormula htx hty,
    Function.update_self, Function.update_of_ne hxy.symm, and_imp]

/-- `MSO+langU` formula asserting `NextBlock (V C) (V B) (v u) (v w)`. -/
def nextBlockFormula (C B u w z tmp : ℕ) : MSOPlusLFormula Bool :=
  .bigAnd [
    .mem u C, .mem w C, .lt u w,
    sameGapFormula B u w tmp,
    .not (sameBlockFormula C u w tmp),
    .all z (.imp (.and (.mem z C) (.and (.lt u z) (.lt z w)))
      (.or (sameBlockFormula C u z tmp) (sameBlockFormula C z w tmp)))
  ]

/-- Semantics of `nextBlockFormula`. -/
theorem realize_nextBlockFormula {C B u w z tmp : ℕ}
    (hzu : z ≠ u) (hzw : z ≠ w) (htu : tmp ≠ u) (htw : tmp ≠ w) (htz : tmp ≠ z)
    (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (nextBlockFormula C B u w z tmp).Realize langU v V ↔ NextBlock (V C) (V B) (v u) (v w) := by
  rw [nextBlock_iff]
  simp only [nextBlockFormula, MSOPlusLFormula.realize_bigAnd, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, MSOPlusLFormula.realize_mem,
    MSOPlusLFormula.realize_lt, MSOPlusLFormula.realize_not, MSOPlusLFormula.realize_all,
    MSOPlusLFormula.realize_imp, MSOPlusLFormula.realize_and, MSOPlusLFormula.realize_or,
    realize_sameGapFormula htu htw, realize_sameBlockFormula htu htw,
    realize_sameBlockFormula htu htz, realize_sameBlockFormula htz htw,
    Function.update_self, Function.update_of_ne hzu.symm, Function.update_of_ne hzw.symm, and_imp]

/-- `MSO+langU` formula asserting `Phi0Sem (V A) (V B)`. -/
def phi0Formula (A B : ℕ) : MSOPlusLFormula Bool :=
  let Z := max A B + 1
  let ZA := max A B + 3
  .exSet Z (.exSet ZA (.bigAnd [
    .all 0 (.imp (.mem 0 Z) (.not (.mem 0 B))),
    .all 0 (.iff (.mem 0 ZA) (.and (.mem 0 Z) (.not (.mem 0 A)))),
    langUFormula Z,
    .not (langUFormula ZA)
  ]))

/-- Semantics of `phi0Formula`. -/
theorem realize_phi0Formula (A B : ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (phi0Formula A B).Realize langU v V ↔ Phi0Sem (V A) (V B) := by
  rw [phi0Sem_iff]
  simp only [phi0Formula, MSOPlusLFormula.realize_exSet, MSOPlusLFormula.realize_bigAnd,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_imp, MSOPlusLFormula.realize_mem,
    MSOPlusLFormula.realize_not, MSOPlusLFormula.realize_iff, MSOPlusLFormula.realize_and,
    realize_langUFormula, Function.update_self,
    Function.update_of_ne (by omega : B ≠ max A B + 3),
    Function.update_of_ne (by omega : B ≠ max A B + 1),
    Function.update_of_ne (by omega : A ≠ max A B + 3),
    Function.update_of_ne (by omega : A ≠ max A B + 1),
    Function.update_of_ne (by omega : max A B + 1 ≠ max A B + 3)]
  constructor
  · rintro ⟨S, T, hSB, hT, hSU, hTnU⟩
    have hTeq : T = S \ V A := by ext a; exact hT a
    rw [hTeq] at hTnU
    exact ⟨S, hSB, hSU, hTnU⟩
  · rintro ⟨S, hSB, hSU, hSnU⟩
    exact ⟨S, S \ V A, hSB, fun _ ↦ Iff.rfl, hSU, hSnU⟩

/-- `MSO+langU` formula asserting `Psi0Sem (V A) (V B)`. -/
def psi0Formula (A B : ℕ) : MSOPlusLFormula Bool :=
  let base := max A B + 1
  let C := base
  let F := base + 1
  let L := base + 3
  let S := base + 5
  let S' := base + 7
  let validS : MSOPlusLFormula Bool := .bigAnd [
    .all 0 (.imp (.mem 0 S) (.mem 0 C)),
    .all 0 (.all 1 (.imp (.bigAnd [.mem 0 C, .mem 1 C, .lt 0 1,
        .all 2 (.imp (.and (.le 0 2) (.le 2 1)) (.mem 2 C))])
      (.iff (.mem 0 S) (.mem 1 S)))),
    .all 0 (.imp (.mem 0 S) (.not (isLastBlockFormula C B 0 1 2))),
    .all 0 (.all 1 (.imp (.bigAnd [.mem 0 S, .mem 1 S, .lt 0 1, sameGapFormula B 0 1 2])
      (sameBlockFormula C 0 1 2)))
  ]
  .exSet C (.exSet F (.exSet L (.bigAnd [
    .all 0 (.imp (.mem 0 C) (.not (.mem 0 B))),
    .all 0 (.imp (.mem 0 C) (.ex 1 (.and (.mem 1 B) (.lt 1 0)))),
    .all 0 (.all 1 (.imp (.bigAnd [.mem 0 C, .mem 1 C, .lt 0 1,
        sameGapFormula B 0 1 2, .not (sameBlockFormula C 0 1 2)])
      (.ex 2 (.and (.mem 2 A) (.and (.lt 0 2) (.lt 2 1)))))),
    .all 0 (.iff (.mem 0 F) (isFirstBlockFormula C B 0 1 2)),
    .all 0 (.iff (.mem 0 L) (isLastBlockFormula C B 0 1 2)),
    .not (langUFormula F),
    langUFormula L,
    .allSet S (.imp validS (.allSet S' (.imp
      (.all 0 (.iff (.mem 0 S') (.ex 1 (.and (.mem 1 S) (nextBlockFormula C B 1 0 2 3)))))
      (.iff (langUFormula S) (langUFormula S')))))
  ])))

/-- Semantics of `psi0Formula`. -/
theorem realize_psi0Formula (A B : ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (psi0Formula A B).Realize langU v V ↔ Psi0Sem (V A) (V B) := by
  rw [psi0Sem_iff]
  simp only [psi0Formula, MSOPlusLFormula.realize_exSet, MSOPlusLFormula.realize_bigAnd,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_allSet, MSOPlusLFormula.realize_imp,
    MSOPlusLFormula.realize_mem, MSOPlusLFormula.realize_not, MSOPlusLFormula.realize_iff,
    MSOPlusLFormula.realize_and, MSOPlusLFormula.realize_ex, MSOPlusLFormula.realize_lt,
    MSOPlusLFormula.realize_le, realize_langUFormula,
    realize_sameGapFormula (by omega : (2 : ℕ) ≠ 0) (by omega : (2 : ℕ) ≠ 1),
    realize_sameBlockFormula (by omega : (2 : ℕ) ≠ 0) (by omega : (2 : ℕ) ≠ 1),
    realize_isFirstBlockFormula (by omega : (1 : ℕ) ≠ 0) (by omega : (2 : ℕ) ≠ 0)
      (by omega : (2 : ℕ) ≠ 1),
    realize_isLastBlockFormula (by omega : (1 : ℕ) ≠ 0) (by omega : (2 : ℕ) ≠ 0)
      (by omega : (2 : ℕ) ≠ 1),
    realize_nextBlockFormula (by omega : (2 : ℕ) ≠ 1) (by omega : (2 : ℕ) ≠ 0)
      (by omega : (3 : ℕ) ≠ 1) (by omega : (3 : ℕ) ≠ 0) (by omega : (3 : ℕ) ≠ 2),
    Function.update_self,
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 2),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 2),
    Function.update_of_ne (by omega : B ≠ max A B + 1 + 3),
    Function.update_of_ne (by omega : B ≠ max A B + 1 + 1),
    Function.update_of_ne (by omega : B ≠ max A B + 1),
    Function.update_of_ne (by omega : B ≠ max A B + 1 + 5),
    Function.update_of_ne (by omega : B ≠ max A B + 1 + 7),
    Function.update_of_ne (by omega : A ≠ max A B + 1 + 3),
    Function.update_of_ne (by omega : A ≠ max A B + 1 + 1),
    Function.update_of_ne (by omega : A ≠ max A B + 1),
    Function.update_of_ne (by omega : max A B + 1 ≠ max A B + 1 + 3),
    Function.update_of_ne (by omega : max A B + 1 ≠ max A B + 1 + 1),
    Function.update_of_ne (by omega : max A B + 1 ≠ max A B + 1 + 5),
    Function.update_of_ne (by omega : max A B + 1 ≠ max A B + 1 + 7),
    Function.update_of_ne (by omega : max A B + 1 + 1 ≠ max A B + 1 + 3),
    Function.update_of_ne (by omega : max A B + 1 + 5 ≠ max A B + 1 + 7)]
  constructor
  · rintro ⟨Cs, Fs, Ls, hCB, hCbel, hCsep, hFdef, hLdef, hFnU, hLU, hAll⟩
    have hFeq : Fs = {x | IsFirstBlock Cs (V B) x} := by ext a; exact hFdef a
    have hLeq : Ls = {x | IsLastBlock Cs (V B) x} := by ext a; exact hLdef a
    rw [hFeq] at hFnU
    rw [hLeq] at hLU
    refine ⟨Cs, hCB, hCbel, fun x hx y hy hxy hgap hnsb ↦ hCsep x y ⟨hx, hy, hxy, hgap, hnsb⟩,
      hFnU, hLU, fun Ss hSs ↦ ?_⟩
    rw [isValidBlockSelector_iff] at hSs
    exact hAll Ss ⟨hSs.1,
      fun x y ⟨hx, hy, hxy, hconn⟩ ↦ hSs.2.1 x y hx hy hxy (fun z hz1 hz2 ↦ hconn z ⟨hz1, hz2⟩),
      hSs.2.2.1, fun x y ⟨hx, hy, hxy, hgap⟩ ↦ hSs.2.2.2 x hx y hy hxy hgap⟩
      {x | ∃ y ∈ Ss, NextBlock Cs (V B) y x} (fun _ ↦ Iff.rfl)
  · rintro ⟨Cs, hCB, hCbel, hCsep, hFnU, hLU, hAll⟩
    refine ⟨Cs, {x | IsFirstBlock Cs (V B) x}, {x | IsLastBlock Cs (V B) x},
      hCB, hCbel, fun x y ⟨hx, hy, hxy, hgap, hnsb⟩ ↦ hCsep x hx y hy hxy hgap hnsb,
      fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl, hFnU, hLU, fun Ss hSs Ss' hSs' ↦ ?_⟩
    have hvalid : IsValidBlockSelector Cs (V B) Ss := by
      rw [isValidBlockSelector_iff]
      exact ⟨hSs.1,
        fun x y hx hy hxy hconn ↦ hSs.2.1 x y ⟨hx, hy, hxy, fun z ⟨hz1, hz2⟩ ↦ hconn z hz1 hz2⟩,
        hSs.2.2.1, fun x hx y hy hxy hgap ↦ hSs.2.2.2 x y ⟨hx, hy, hxy, hgap⟩⟩
    have hEq : Ss' = {x | ∃ y ∈ Ss, NextBlock Cs (V B) y x} := by ext a; exact hSs' a
    rw [hEq]
    exact hAll Ss hvalid

/-- `MSO+langU` formula asserting `HasUnbCountBetween (V A) (V B)`. -/
def unbCountBetweenFormula (A B : ℕ) : MSOPlusLFormula Bool :=
  .and (isInfiniteFormula B) (.or (phi0Formula A B) (psi0Formula A B))

/-- Semantics of `unbCountBetweenFormula`. -/
theorem realize_unbCountBetweenFormula (A B : ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (unbCountBetweenFormula A B).Realize langU v V ↔ HasUnbCountBetween (V A) (V B) := by
  simp only [unbCountBetweenFormula, MSOPlusLFormula.realize_and, MSOPlusLFormula.realize_or,
    realize_isInfiniteFormula, realize_phi0Formula, realize_psi0Formula]
  constructor
  · rintro ⟨hB, h⟩
    exact (hasUnbCountBetween_iff_phi0_or_psi0 hB).2 h
  · intro h
    have hB : (V B).Infinite := ((hasUnbCountBetween_iff _ _).1 h).1
    exact ⟨hB, (hasUnbCountBetween_iff_phi0_or_psi0 hB).1 h⟩

/-! ### Free-variable bounds for `unbCountBetweenFormula` -/

private theorem freeFOVars_sameGapFormula (B u w tmp : ℕ) :
    (sameGapFormula B u w tmp).freeFOVars ⊆ {u, w} := by
  intro a ha
  simp only [sameGapFormula, MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
    MSOPlusLFormula.freeFOVars_mem, MSOPlusLFormula.freeFOVars_not, MSOPlusLFormula.freeFOVars_and,
    MSOPlusLFormula.freeFOVars_lt, Finset.mem_erase, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at ha ⊢
  rcases ha with ⟨hne, rfl | (rfl | rfl) | (rfl | rfl)⟩ <;> tauto

private theorem freeFOVars_sameBlockFormula (C u w tmp : ℕ) :
    (sameBlockFormula C u w tmp).freeFOVars ⊆ {u, w} := by
  intro a ha
  simp only [sameBlockFormula, MSOPlusLFormula.freeFOVars_and, MSOPlusLFormula.freeFOVars_mem,
    MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp, MSOPlusLFormula.freeFOVars_or,
    MSOPlusLFormula.freeFOVars_le, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
    Finset.mem_singleton] at ha ⊢
  rcases ha with rfl | rfl | ⟨hne, h⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · rcases h with (((rfl | rfl) | (rfl | rfl)) | ((rfl | rfl) | (rfl | rfl))) | rfl <;> tauto

private theorem freeFOVars_isFirstBlockFormula (C B x y tmp : ℕ) :
    (isFirstBlockFormula C B x y tmp).freeFOVars ⊆ {x} := by
  intro a ha
  simp only [isFirstBlockFormula, MSOPlusLFormula.freeFOVars_and, MSOPlusLFormula.freeFOVars_mem,
    MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp, MSOPlusLFormula.freeFOVars_lt,
    Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
  rcases ha with rfl | ⟨hne, (rfl | (rfl | rfl) | h1) | h2⟩
  · rfl
  · exact absurd rfl hne
  · exact absurd rfl hne
  · rfl
  · have := freeFOVars_sameGapFormula B y x tmp h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · exact absurd rfl hne
    · rfl
  · have := freeFOVars_sameBlockFormula C y x tmp h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · exact absurd rfl hne
    · rfl

private theorem freeFOVars_isLastBlockFormula (C B x y tmp : ℕ) :
    (isLastBlockFormula C B x y tmp).freeFOVars ⊆ {x} := by
  intro a ha
  simp only [isLastBlockFormula, MSOPlusLFormula.freeFOVars_and, MSOPlusLFormula.freeFOVars_mem,
    MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp, MSOPlusLFormula.freeFOVars_lt,
    Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
  rcases ha with rfl | ⟨hne, (rfl | (rfl | rfl) | h1) | h2⟩
  · rfl
  · exact absurd rfl hne
  · rfl
  · exact absurd rfl hne
  · have := freeFOVars_sameGapFormula B x y tmp h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · rfl
    · exact absurd rfl hne
  · have := freeFOVars_sameBlockFormula C x y tmp h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · rfl
    · exact absurd rfl hne

private theorem freeFOVars_nextBlockFormula (C B u w z tmp : ℕ) :
    (nextBlockFormula C B u w z tmp).freeFOVars ⊆ {u, w} := by
  apply freeFOVars_bigAnd_subset
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
  · intro a ha; simp at ha; simp [ha]
  · intro a ha; simp at ha; simp [ha]
  · intro a ha; simp at ha; simp [ha]
  · exact freeFOVars_sameGapFormula B u w tmp
  · simpa using freeFOVars_sameBlockFormula C u w tmp
  · intro a ha
    simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
      MSOPlusLFormula.freeFOVars_and, MSOPlusLFormula.freeFOVars_mem, MSOPlusLFormula.freeFOVars_lt,
      MSOPlusLFormula.freeFOVars_or, Finset.mem_erase, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at ha ⊢
    rcases ha with ⟨hne, (rfl | (rfl | rfl) | (rfl | rfl)) | (h1 | h2)⟩
    · exact absurd rfl hne
    · exact Or.inl rfl
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact Or.inr rfl
    · have := freeFOVars_sameBlockFormula C u z tmp h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact Or.inl rfl
      · exact absurd rfl hne
    · have := freeFOVars_sameBlockFormula C z w tmp h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact absurd rfl hne
      · exact Or.inr rfl

private theorem freeSOVars_sameGapFormula (B u w tmp : ℕ) :
    (sameGapFormula B u w tmp).freeSOVars ⊆ {B} := by
  intro X hX
  simp only [sameGapFormula, MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
    MSOPlusLFormula.freeSOVars_mem, MSOPlusLFormula.freeSOVars_not, MSOPlusLFormula.freeSOVars_and,
    MSOPlusLFormula.freeSOVars_lt, Finset.union_empty, Finset.mem_singleton] at hX
  exact Finset.mem_singleton.2 hX

private theorem freeSOVars_sameBlockFormula (C u w tmp : ℕ) :
    (sameBlockFormula C u w tmp).freeSOVars ⊆ {C} := by
  intro X hX
  simp only [sameBlockFormula, MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_mem,
    MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp, MSOPlusLFormula.freeSOVars_or,
    MSOPlusLFormula.freeSOVars_le, Finset.empty_union, Finset.union_idempotent,
    Finset.mem_singleton] at hX
  exact Finset.mem_singleton.2 hX

private theorem freeSOVars_isFirstBlockFormula (C B x y tmp : ℕ) :
    (isFirstBlockFormula C B x y tmp).freeSOVars ⊆ {C, B} := by
  intro X hX
  simp only [isFirstBlockFormula, MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_mem,
    MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp, MSOPlusLFormula.freeSOVars_lt,
    Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, false_or,
    Finset.mem_insert] at hX ⊢
  rcases hX with rfl | (rfl | h1) | h2
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr (Finset.mem_singleton.1 (freeSOVars_sameGapFormula B y x tmp h1))
  · exact Or.inl (Finset.mem_singleton.1 (freeSOVars_sameBlockFormula C y x tmp h2))

private theorem freeSOVars_isLastBlockFormula (C B x y tmp : ℕ) :
    (isLastBlockFormula C B x y tmp).freeSOVars ⊆ {C, B} := by
  intro X hX
  simp only [isLastBlockFormula, MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_mem,
    MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp, MSOPlusLFormula.freeSOVars_lt,
    Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, false_or,
    Finset.mem_insert] at hX ⊢
  rcases hX with rfl | (rfl | h1) | h2
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr (Finset.mem_singleton.1 (freeSOVars_sameGapFormula B x y tmp h1))
  · exact Or.inl (Finset.mem_singleton.1 (freeSOVars_sameBlockFormula C x y tmp h2))

private theorem freeSOVars_nextBlockFormula (C B u w z tmp : ℕ) :
    (nextBlockFormula C B u w z tmp).freeSOVars ⊆ {C, B} := by
  apply freeSOVars_bigAnd_subset
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
  · intro X hX; simp at hX; simp [hX]
  · intro X hX; simp at hX; simp [hX]
  · intro X hX; simp at hX
  · intro X hX; exact Finset.mem_insert_of_mem (freeSOVars_sameGapFormula B u w tmp hX)
  · intro X hX
    simp only [MSOPlusLFormula.freeSOVars_not] at hX
    rw [Finset.mem_singleton.1 (freeSOVars_sameBlockFormula C u w tmp hX)]
    exact Finset.mem_insert_self C {B}
  · intro X hX
    simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
      MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_mem, MSOPlusLFormula.freeSOVars_lt,
      MSOPlusLFormula.freeSOVars_or, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty,
      or_false, Finset.mem_insert] at hX ⊢
    rcases hX with rfl | h1 | h2
    · exact Or.inl rfl
    · exact Or.inl (Finset.mem_singleton.1 (freeSOVars_sameBlockFormula C u z tmp h1))
    · exact Or.inl (Finset.mem_singleton.1 (freeSOVars_sameBlockFormula C z w tmp h2))

/-- Free FO variables of `unbCountBetweenFormula`. -/
theorem freeFOVars_unbCountBetweenFormula (A B : ℕ) :
    (unbCountBetweenFormula A B).freeFOVars = ∅ := by
  have hphi : (phi0Formula A B).freeFOVars = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    simp only [phi0Formula, MSOPlusLFormula.freeFOVars_exSet] at ha
    exact Finset.notMem_empty a (freeFOVars_bigAnd_subset (s := ∅) (fun φ hφ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl
      · intro b hb; simp at hb
      · intro b hb; simp at hb
      · simp [freeFOVars_langUFormula]
      · simp [freeFOVars_langUFormula]) ha)
  have hpsi : (psi0Formula A B).freeFOVars = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    simp only [psi0Formula, MSOPlusLFormula.freeFOVars_exSet] at ha
    have hvalid : ∀ C B S : ℕ, (MSOPlusLFormula.bigAnd [
        .all 0 (.imp (.mem 0 S) (.mem 0 C)),
        .all 0 (.all 1 (.imp (.bigAnd [.mem 0 C, .mem 1 C, .lt 0 1,
            .all 2 (.imp (.and (.le 0 2) (.le 2 1)) (.mem 2 C))])
          (.iff (.mem 0 S) (.mem 1 S)))),
        .all 0 (.imp (.mem 0 S) (.not (isLastBlockFormula C B 0 1 2))),
        .all 0 (.all 1 (.imp (.bigAnd [.mem 0 S, .mem 1 S, .lt 0 1, sameGapFormula B 0 1 2])
          (sameBlockFormula C 0 1 2)))
      ]).freeFOVars ⊆ ∅ := fun C B S ↦ freeFOVars_bigAnd_subset fun φ hφ ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
        rcases hφ with rfl | rfl | rfl | rfl
        · intro b hb; simp at hb
        · intro b hb
          simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
            MSOPlusLFormula.freeFOVars_iff, MSOPlusLFormula.freeFOVars_mem, Finset.mem_erase,
            Finset.mem_union, Finset.mem_singleton] at hb
          rcases hb with ⟨hb0, hb1, hbig | rfl | rfl⟩
          · have := freeFOVars_bigAnd_subset (s := {0, 1}) (fun ψ hψ ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
              rcases hψ with rfl | rfl | rfl | rfl
              · intro c hc; simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at hc
                simp [hc]
              · intro c hc; simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at hc
                simp [hc]
              · intro c hc; simp only [MSOPlusLFormula.freeFOVars_lt] at hc; exact hc
              · intro c hc
                simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
                  MSOPlusLFormula.freeFOVars_and, MSOPlusLFormula.freeFOVars_le,
                  MSOPlusLFormula.freeFOVars_mem, Finset.mem_erase, Finset.mem_union,
                  Finset.mem_insert, Finset.mem_singleton] at hc ⊢
                rcases hc with ⟨hc2, ((rfl | rfl) | (rfl | rfl)) | rfl⟩ <;> omega) hbig
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            omega
          · exact absurd rfl hb0
          · exact absurd rfl hb1
        · intro b hb
          simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
            MSOPlusLFormula.freeFOVars_mem, MSOPlusLFormula.freeFOVars_not, Finset.mem_erase,
            Finset.mem_union, Finset.mem_singleton] at hb
          rcases hb with ⟨hb0, rfl | hlb⟩
          · exact absurd rfl hb0
          · exact absurd (Finset.mem_singleton.1 (freeFOVars_isLastBlockFormula C B 0 1 2 hlb)) hb0
        · intro b hb
          simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
            Finset.mem_erase, Finset.mem_union] at hb
          rcases hb with ⟨hb0, hb1, hbig | hsb⟩
          · have := freeFOVars_bigAnd_subset (s := {0, 1}) (fun ψ hψ ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
              rcases hψ with rfl | rfl | rfl | rfl
              · intro c hc; simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at hc
                simp [hc]
              · intro c hc; simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at hc
                simp [hc]
              · intro c hc; simp only [MSOPlusLFormula.freeFOVars_lt] at hc; exact hc
              · exact freeFOVars_sameGapFormula B 0 1 2) hbig
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            omega
          · have := freeFOVars_sameBlockFormula C 0 1 2 hsb
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            omega
    exact Finset.notMem_empty a (freeFOVars_bigAnd_subset (s := ∅) (fun φ hφ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · intro b hb; simp at hb
      · intro b hb; simp at hb
      · intro b hb
        simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
          MSOPlusLFormula.freeFOVars_ex, MSOPlusLFormula.freeFOVars_and,
          MSOPlusLFormula.freeFOVars_mem, MSOPlusLFormula.freeFOVars_lt, Finset.mem_erase,
          Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with ⟨hb0, hb1, hbig | ⟨hb2, rfl | (rfl | rfl) | (rfl | rfl)⟩⟩
        · have := freeFOVars_bigAnd_subset (s := {0, 1}) (fun ψ hψ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
            rcases hψ with rfl | rfl | rfl | rfl | rfl
            · intro c hc; simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at hc
              simp [hc]
            · intro c hc; simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at hc
              simp [hc]
            · intro c hc; simp only [MSOPlusLFormula.freeFOVars_lt] at hc; exact hc
            · exact freeFOVars_sameGapFormula B 0 1 2
            · simpa using freeFOVars_sameBlockFormula (max A B + 1) 0 1 2) hbig
          simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
        · exact absurd rfl hb2
        · exact absurd rfl hb0
        · exact absurd rfl hb2
        · exact absurd rfl hb2
        · exact absurd rfl hb1
      · intro b hb
        simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_iff,
          MSOPlusLFormula.freeFOVars_mem, Finset.mem_erase, Finset.mem_union,
          Finset.mem_singleton] at hb
        rcases hb with ⟨hb0, rfl | hfb⟩
        · exact absurd rfl hb0
        · exact absurd (Finset.mem_singleton.1 (freeFOVars_isFirstBlockFormula _ B 0 1 2 hfb)) hb0
      · intro b hb
        simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_iff,
          MSOPlusLFormula.freeFOVars_mem, Finset.mem_erase, Finset.mem_union,
          Finset.mem_singleton] at hb
        rcases hb with ⟨hb0, rfl | hlb⟩
        · exact absurd rfl hb0
        · exact absurd (Finset.mem_singleton.1 (freeFOVars_isLastBlockFormula _ B 0 1 2 hlb)) hb0
      · simp [freeFOVars_langUFormula]
      · simp [freeFOVars_langUFormula]
      · intro b hb
        simp only [MSOPlusLFormula.freeFOVars_allSet, MSOPlusLFormula.freeFOVars_imp,
          MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_iff,
          MSOPlusLFormula.freeFOVars_mem, MSOPlusLFormula.freeFOVars_ex,
          MSOPlusLFormula.freeFOVars_and, freeFOVars_langUFormula, Finset.union_empty,
          Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at hb
        rcases hb with hval | ⟨hb0, rfl | ⟨hb1, rfl | hnb⟩⟩
        · exact hvalid _ B _ hval
        · exact absurd rfl hb0
        · exact absurd rfl hb1
        · have := freeFOVars_nextBlockFormula (max A B + 1) B 1 0 2 3 hnb
          simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega) ha)
  simp [unbCountBetweenFormula, freeFOVars_isInfiniteFormula, hphi, hpsi]

/-- Free SO variables of `unbCountBetweenFormula`. -/
theorem freeSOVars_unbCountBetweenFormula (A B : ℕ) :
    (unbCountBetweenFormula A B).freeSOVars ⊆ {A, B} := by
  have hphi : (phi0Formula A B).freeSOVars ⊆ {A, B} := by
    intro X hX
    simp only [phi0Formula, MSOPlusLFormula.freeSOVars_exSet, Finset.mem_erase] at hX
    obtain ⟨hneZ, hneZA, hbig⟩ := hX
    have := freeSOVars_bigAnd_subset (s := {A, B, max A B + 1, max A B + 3}) (fun φ hφ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl
      · intro Y hY
        simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
          MSOPlusLFormula.freeSOVars_mem, MSOPlusLFormula.freeSOVars_not, Finset.mem_union,
          Finset.mem_singleton] at hY
        rcases hY with rfl | rfl <;> simp
      · intro Y hY
        simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_iff,
          MSOPlusLFormula.freeSOVars_mem, MSOPlusLFormula.freeSOVars_and,
          MSOPlusLFormula.freeSOVars_not, Finset.mem_union, Finset.mem_singleton] at hY
        rcases hY with rfl | rfl | rfl <;> simp
      · intro Y hY; have := Finset.mem_singleton.1 (freeSOVars_langUFormula _ hY); simp [this]
      · intro Y hY; simp only [MSOPlusLFormula.freeSOVars_not] at hY
        have := Finset.mem_singleton.1 (freeSOVars_langUFormula _ hY); simp [this]) hbig
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hneZ
    · exact absurd rfl hneZA
  have hpsi : (psi0Formula A B).freeSOVars ⊆ {A, B} := by
    intro X hX
    simp only [psi0Formula, MSOPlusLFormula.freeSOVars_exSet, Finset.mem_erase] at hX
    obtain ⟨hneC, hneF, hneL, hbig⟩ := hX
    set base := max A B + 1
    have hvalid : ∀ S : ℕ, (MSOPlusLFormula.bigAnd [
        .all 0 (.imp (.mem 0 S) (.mem 0 base)),
        .all 0 (.all 1 (.imp (.bigAnd [.mem 0 base, .mem 1 base, .lt 0 1,
            .all 2 (.imp (.and (.le 0 2) (.le 2 1)) (.mem 2 base))])
          (.iff (.mem 0 S) (.mem 1 S)))),
        .all 0 (.imp (.mem 0 S) (.not (isLastBlockFormula base B 0 1 2))),
        .all 0 (.all 1 (.imp (.bigAnd [.mem 0 S, .mem 1 S, .lt 0 1, sameGapFormula B 0 1 2])
          (sameBlockFormula base 0 1 2)))
      ]).freeSOVars ⊆ {B, base, S} := fun S ↦ freeSOVars_bigAnd_subset fun φ hφ ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
        rcases hφ with rfl | rfl | rfl | rfl
        · intro Y hY
          simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
            MSOPlusLFormula.freeSOVars_mem, Finset.mem_union, Finset.mem_singleton] at hY
          rcases hY with rfl | rfl <;> simp
        · intro Y hY
          simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
            MSOPlusLFormula.freeSOVars_iff, MSOPlusLFormula.freeSOVars_mem, Finset.mem_union,
            Finset.mem_singleton] at hY
          rcases hY with hbig' | rfl | rfl
          · have := freeSOVars_bigAnd_subset (s := {base}) (fun ψ hψ ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
              rcases hψ with rfl | rfl | rfl | rfl
              · intro Z hZ; simp only [MSOPlusLFormula.freeSOVars_mem] at hZ; exact hZ
              · intro Z hZ; simp only [MSOPlusLFormula.freeSOVars_mem] at hZ; exact hZ
              · intro Z hZ; simp at hZ
              · intro Z hZ
                simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
                  MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_le,
                  MSOPlusLFormula.freeSOVars_mem, Finset.empty_union] at hZ
                exact hZ) hbig'
            simp [Finset.mem_singleton.1 this]
          · simp
          · simp
        · intro Y hY
          simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
            MSOPlusLFormula.freeSOVars_mem, MSOPlusLFormula.freeSOVars_not, Finset.mem_union,
            Finset.mem_singleton] at hY
          rcases hY with rfl | hlb
          · simp
          · have := freeSOVars_isLastBlockFormula base B 0 1 2 hlb
            simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl <;> simp
        · intro Y hY
          simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
            Finset.mem_union] at hY
          rcases hY with hbig' | hsb
          · have := freeSOVars_bigAnd_subset (s := {B, S}) (fun ψ hψ ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
              rcases hψ with rfl | rfl | rfl | rfl
              · intro Z hZ; simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hZ
                simp [hZ]
              · intro Z hZ; simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hZ
                simp [hZ]
              · intro Z hZ; simp at hZ
              · intro Z hZ
                simp [Finset.mem_singleton.1 (freeSOVars_sameGapFormula B 0 1 2 hZ)]) hbig'
            simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl <;> simp
          · simp [Finset.mem_singleton.1 (freeSOVars_sameBlockFormula base 0 1 2 hsb)]
    have := freeSOVars_bigAnd_subset (s := {A, B, base, base + 1, base + 3}) (fun φ hφ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · intro Y hY
        simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
          MSOPlusLFormula.freeSOVars_mem, MSOPlusLFormula.freeSOVars_not, Finset.mem_union,
          Finset.mem_singleton] at hY
        rcases hY with rfl | rfl <;> simp
      · intro Y hY
        simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
          MSOPlusLFormula.freeSOVars_mem, MSOPlusLFormula.freeSOVars_ex,
          MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_lt, Finset.union_empty,
          Finset.mem_union, Finset.mem_singleton] at hY
        rcases hY with rfl | rfl <;> simp
      · intro Y hY
        simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
          MSOPlusLFormula.freeSOVars_ex, MSOPlusLFormula.freeSOVars_and,
          MSOPlusLFormula.freeSOVars_mem, MSOPlusLFormula.freeSOVars_lt, Finset.union_empty,
          Finset.mem_union, Finset.mem_singleton] at hY
        rcases hY with hbig' | rfl
        · have := freeSOVars_bigAnd_subset (s := {B, base}) (fun ψ hψ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
            rcases hψ with rfl | rfl | rfl | rfl | rfl
            · intro Z hZ; simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hZ
              simp [hZ]
            · intro Z hZ; simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hZ
              simp [hZ]
            · intro Z hZ; simp at hZ
            · intro Z hZ; simp [Finset.mem_singleton.1 (freeSOVars_sameGapFormula B 0 1 2 hZ)]
            · intro Z hZ; simp only [MSOPlusLFormula.freeSOVars_not] at hZ
              simp [Finset.mem_singleton.1 (freeSOVars_sameBlockFormula base 0 1 2 hZ)]) hbig'
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl <;> simp
        · simp
      · intro Y hY
        simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_iff,
          MSOPlusLFormula.freeSOVars_mem, Finset.mem_union, Finset.mem_singleton] at hY
        rcases hY with rfl | hfb
        · simp
        · have := freeSOVars_isFirstBlockFormula base B 0 1 2 hfb
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl <;> simp
      · intro Y hY
        simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_iff,
          MSOPlusLFormula.freeSOVars_mem, Finset.mem_union, Finset.mem_singleton] at hY
        rcases hY with rfl | hlb
        · simp
        · have := freeSOVars_isLastBlockFormula base B 0 1 2 hlb
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl <;> simp
      · intro Y hY; simp only [MSOPlusLFormula.freeSOVars_not] at hY
        simp [Finset.mem_singleton.1 (freeSOVars_langUFormula _ hY)]
      · intro Y hY; simp [Finset.mem_singleton.1 (freeSOVars_langUFormula _ hY)]
      · intro Y hY
        simp only [MSOPlusLFormula.freeSOVars_allSet, MSOPlusLFormula.freeSOVars_imp,
          MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_iff,
          MSOPlusLFormula.freeSOVars_mem, MSOPlusLFormula.freeSOVars_ex,
          MSOPlusLFormula.freeSOVars_and, Finset.mem_erase, Finset.mem_union,
          Finset.mem_singleton] at hY
        rcases hY with ⟨hneS, hval | ⟨hneS', (rfl | rfl | hnb) | (hU1 | hU2)⟩⟩
        · have := hvalid (base + 5) hval
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · simp
          · simp
          · exact absurd rfl hneS
        · exact absurd rfl hneS'
        · exact absurd rfl hneS
        · have := freeSOVars_nextBlockFormula base B 1 0 2 3 hnb
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl <;> simp
        · exact absurd (Finset.mem_singleton.1 (freeSOVars_langUFormula _ hU1)) hneS
        · exact absurd (Finset.mem_singleton.1 (freeSOVars_langUFormula _ hU2)) hneS') hbig
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hneC
    · exact absurd rfl hneF
    · exact absurd rfl hneL
  intro X hX
  simp only [unbCountBetweenFormula, MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_or,
    Finset.mem_union] at hX
  rcases hX with hB | h0 | h1
  · exact Finset.mem_insert_of_mem (freeSOVars_isInfiniteFormula B hB)
  · exact hphi h0
  · exact hpsi h1

end Papers.arxiv_2002_09393
