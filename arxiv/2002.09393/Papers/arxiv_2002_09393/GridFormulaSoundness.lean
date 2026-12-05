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

public import Papers.arxiv_2002_09393.GridFormulaCore
import Papers.arxiv_2002_09393.RowMatch
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Definition and Soundness of `localGridSentence`

This module defines the row-step matching subformula (`rowStepMatchFormula`) and the complete
`MSO+langU` halting-grid sentence `localGridSentence M w`, proves that it is a sentence
(`isSentence_localGridSentence`), and proves soundness: if `localGridSentence M w` holds in
`(ω, <)`, then `M` admits a valid finite halting computation grid on `w` (`HasValidTMGrid M w`).

## Main definitions

* `Papers.arxiv_2002_09393.validNonLastRowSelFormula`,
  `Papers.arxiv_2002_09393.ValidNonLastRowSel`.
* `Papers.arxiv_2002_09393.rowStepMatchFormula`: quantified `RowMatchSem` constraint across all
  infinite subsets of frames and non-last row selectors.
* `Papers.arxiv_2002_09393.localGridSentence`: `MSO+langU` sentence recognizing
  `HasValidTMGrid M w`.

## Main results

* `Papers.arxiv_2002_09393.isSentence_localGridSentence`: `localGridSentence M w` is a sentence.
* `Papers.arxiv_2002_09393.hasValidTMGrid_of_holds_localGridSentence`: soundness of
  `localGridSentence`.
-/

public section

namespace Papers.arxiv_2002_09393

open Turing

/-- `MSO+langU` formula stating that `vSU` is a valid selector of one non-last row start inside the
`vF`-frame `[f₁, f₂)` of every `f₁ ∈ vFsub`, and contains no elements outside those `vF`-frames. -/
def validNonLastRowSelFormula (vF vFsub vRow vSU : ℕ) : MSOPlusLFormula Bool :=
  .bigAnd [
    subsetFormula vSU vRow 0,
    .all 0 (.imp (.mem 0 vSU)
      (.ex 1 (.ex 2 (.bigAnd [consecInFormula vF 1 2 4, .mem 1 vFsub, .le 1 0, .lt 0 2])))),
    .all 1 (.all 2 (.imp (.and (consecInFormula vF 1 2 4) (.mem 1 vFsub))
      (.ex 0 (.bigAnd [
        .le 1 0, .lt 0 2, .mem 0 vSU,
        .all 3 (.imp (.bigAnd [.le 1 3, .lt 3 2, .mem 3 vSU]) (.eq 3 0)),
        .ex 3 (.bigAnd [.mem 3 vRow, .lt 0 3, .lt 3 2])]))))]

/-- Semantic predicate realized by `validNonLastRowSelFormula`. -/
def ValidNonLastRowSel (F Fsub R SU : Set ℕ) : Prop :=
  SU ⊆ R ∧
  (∀ u ∈ SU, ∃ f₁ f₂, ConsecIn F f₁ f₂ ∧ f₁ ∈ Fsub ∧ f₁ ≤ u ∧ u < f₂) ∧
  (∀ f₁ f₂, ConsecIn F f₁ f₂ → f₁ ∈ Fsub →
    ∃ u, f₁ ≤ u ∧ u < f₂ ∧ u ∈ SU ∧
      (∀ u', f₁ ≤ u' → u' < f₂ → u' ∈ SU → u' = u) ∧
      (∃ r' ∈ R, u < r' ∧ r' < f₂))

/-- Unfolding lemma for `ValidNonLastRowSel`. -/
theorem validNonLastRowSel_iff (F Fsub R SU : Set ℕ) :
    ValidNonLastRowSel F Fsub R SU ↔
      SU ⊆ R ∧
      (∀ u ∈ SU, ∃ f₁ f₂, ConsecIn F f₁ f₂ ∧ f₁ ∈ Fsub ∧ f₁ ≤ u ∧ u < f₂) ∧
      (∀ f₁ f₂, ConsecIn F f₁ f₂ → f₁ ∈ Fsub →
        ∃ u, f₁ ≤ u ∧ u < f₂ ∧ u ∈ SU ∧
          (∀ u', f₁ ≤ u' → u' < f₂ → u' ∈ SU → u' = u) ∧
          (∃ r' ∈ R, u < r' ∧ r' < f₂)) :=
  Iff.rfl

/-- Free FO variables of `validNonLastRowSelFormula`. -/
theorem freeFOVars_validNonLastRowSelFormula (vF vFsub vRow vSU : ℕ) :
    (validNonLastRowSelFormula vF vFsub vRow vSU).freeFOVars = ∅ := by
  ext a
  simp only [validNonLastRowSelFormula, Finset.notMem_empty, iff_false]
  intro ha
  have hsub := freeFOVars_bigAnd_subset (s := ∅) (fun ψ hψ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl
    · simp [freeFOVars_subsetFormula]
    · intro b hb
      simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
        MSOPlusLFormula.freeFOVars_mem, MSOPlusLFormula.freeFOVars_ex, Finset.mem_erase,
        Finset.mem_union, Finset.mem_singleton] at hb
      rcases hb with ⟨hb0, rfl | ⟨hb1, hb2, hbig⟩⟩
      · exact absurd rfl hb0
      · have := freeFOVars_bigAnd_subset (s := {0, 1, 2}) (fun χ hχ ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
          rcases hχ with rfl | rfl | rfl | rfl
          · intro c hc; have := freeFOVars_consecInFormula vF 1 2 4 hc
            simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl <;> simp
          · intro c hc
            simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton,
              Finset.mem_insert] at hc ⊢
            tauto
          · intro c hc; simp at hc ⊢; tauto
          · intro c hc; simp at hc ⊢; tauto) hbig
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> omega
    · intro b hb
      simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
        MSOPlusLFormula.freeFOVars_and, MSOPlusLFormula.freeFOVars_mem,
        MSOPlusLFormula.freeFOVars_ex, Finset.mem_erase, Finset.mem_union,
        Finset.mem_singleton] at hb
      rcases hb with ⟨hb1, hb2, (hcon | rfl) | ⟨hb0, hbig⟩⟩
      · have := freeFOVars_consecInFormula vF 1 2 4 hcon
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> omega
      · exact absurd rfl hb1
      · have := freeFOVars_bigAnd_subset (s := {0, 1, 2}) (fun χ hχ ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
          rcases hχ with rfl | rfl | rfl | rfl | rfl
          · intro c hc; simp at hc ⊢; tauto
          · intro c hc; simp at hc ⊢; tauto
          · intro c hc
            simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton,
              Finset.mem_insert] at hc ⊢
            tauto
          · intro c hc
            simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
              MSOPlusLFormula.freeFOVars_eq, Finset.mem_erase, Finset.mem_union,
              Finset.mem_insert, Finset.mem_singleton] at hc
            rcases hc with ⟨hc3, hpre | hEq⟩
            · have := freeFOVars_bigAnd_subset (s := {1, 2, 3}) (fun ξ hξ ↦ by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hξ
                rcases hξ with rfl | rfl | rfl <;> intro d hd <;> simp at hd ⊢ <;> tauto) hpre
              simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
              rcases this with rfl | rfl | rfl
              · right; left; rfl
              · right; right; rfl
              · exact absurd rfl hc3
            · rcases hEq with rfl | rfl
              · exact absurd rfl hc3
              · simp
          · intro c hc
            simp only [MSOPlusLFormula.freeFOVars_ex, Finset.mem_erase] at hc
            have := freeFOVars_bigAnd_subset (s := {0, 2, 3}) (fun ξ hξ ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hξ
              rcases hξ with rfl | rfl | rfl <;> intro d hd <;> simp at hd ⊢ <;> tauto) hc.2
            simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl
            · left; rfl
            · right; right; rfl
            · exact absurd rfl hc.1) hbig
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> omega) ha
  exact Finset.notMem_empty a hsub

/-- Free SO variables of `validNonLastRowSelFormula`. -/
theorem freeSOVars_validNonLastRowSelFormula (vF vFsub vRow vSU : ℕ) :
    (validNonLastRowSelFormula vF vFsub vRow vSU).freeSOVars ⊆ {vF, vFsub, vRow, vSU} := by
  refine freeSOVars_bigAnd_subset fun ψ hψ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with rfl | rfl | rfl
  · intro U hU
    have := freeSOVars_subsetFormula vSU vRow 0 hU
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with rfl | rfl <;> simp
  · intro U hU
    simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
      MSOPlusLFormula.freeSOVars_mem, MSOPlusLFormula.freeSOVars_ex, Finset.mem_union,
      Finset.mem_singleton] at hU
    rcases hU with rfl | hbig
    · simp
    · exact freeSOVars_bigAnd_subset (fun χ hχ ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
        rcases hχ with rfl | rfl | rfl | rfl
        · intro R hR; simp [Finset.mem_singleton.1 (freeSOVars_consecInFormula vF 1 2 4 hR)]
        · intro R hR; simp at hR; simp [hR]
        · intro R hR; simp at hR
        · intro R hR; simp at hR) hbig
  · intro U hU
    simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
      MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_mem,
      MSOPlusLFormula.freeSOVars_ex, Finset.mem_union, Finset.mem_singleton] at hU
    rcases hU with (hcon | rfl) | hbig
    · simp [Finset.mem_singleton.1 (freeSOVars_consecInFormula vF 1 2 4 hcon)]
    · simp
    · exact freeSOVars_bigAnd_subset (fun χ hχ ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
        rcases hχ with rfl | rfl | rfl | rfl | rfl
        · intro R hR; simp at hR
        · intro R hR; simp at hR
        · intro R hR; simp at hR; simp [hR]
        · intro R hR
          simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
            MSOPlusLFormula.freeSOVars_eq, Finset.union_empty] at hR
          exact freeSOVars_bigAnd_subset (fun ξ hξ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hξ
            rcases hξ with rfl | rfl | rfl <;> intro Q hQ <;> simp at hQ; simp [hQ]) hR
        · intro R hR
          simp only [MSOPlusLFormula.freeSOVars_ex] at hR
          exact freeSOVars_bigAnd_subset (fun ξ hξ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hξ
            rcases hξ with rfl | rfl | rfl <;> intro Q hQ <;> simp at hQ; simp [hQ]) hR) hbig

/-- Semantics of `validNonLastRowSelFormula`. -/
theorem realize_validNonLastRowSelFormula (vF vFsub vRow vSU : ℕ)
    (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (validNonLastRowSelFormula vF vFsub vRow vSU).Realize langU v V ↔
      ValidNonLastRowSel (V vF) (V vFsub) (V vRow) (V vSU) := by
  simp only [validNonLastRowSelFormula, ValidNonLastRowSel, MSOPlusLFormula.realize_bigAnd,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    realize_subsetFormula, MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_imp,
    MSOPlusLFormula.realize_mem, MSOPlusLFormula.realize_ex, MSOPlusLFormula.realize_and,
    MSOPlusLFormula.realize_le, MSOPlusLFormula.realize_lt, MSOPlusLFormula.realize_eq,
    realize_consecInFormula (by omega : (1 : ℕ) ≠ 4) (by omega : (2 : ℕ) ≠ 4),
    Function.update_self,
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 2),
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 3),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 0),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 2),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 3),
    Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
    Function.update_of_ne (by omega : (2 : ℕ) ≠ 3), and_imp]

/-- `MSO+langU` formula defining `vCU` as the cells belonging to rows starting in `vSU`. -/
def defCUFormula (vCU vCell vRow vSU : ℕ) : MSOPlusLFormula Bool :=
  .all 0 (.iff (.mem 0 vCU)
    (.and (.mem 0 vCell)
      (.ex 1 (.ex 2 (.bigAnd [.mem 1 vSU, consecInFormula vRow 1 2 4, .le 1 0, .lt 0 2])))))

/-- `MSO+langU` formula defining `vCD` as the cells belonging to the immediate successor row of each
row starting in `vSU`. -/
def defCDFormula (vCD vCell vRow vSU : ℕ) : MSOPlusLFormula Bool :=
  .all 0 (.iff (.mem 0 vCD)
    (.and (.mem 0 vCell)
      (.ex 1 (.ex 2 (.ex 3 (.bigAnd [
        .mem 1 vSU, consecInFormula vRow 1 2 4, consecInFormula vRow 2 3 4,
        .le 2 0, .lt 0 3]))))))

/-- Free FO variables of `defCUFormula`. -/
theorem freeFOVars_defCUFormula (vCU vCell vRow vSU : ℕ) :
    (defCUFormula vCU vCell vRow vSU).freeFOVars = ∅ := by
  ext a
  simp only [defCUFormula, MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_iff,
    MSOPlusLFormula.freeFOVars_mem, MSOPlusLFormula.freeFOVars_and, MSOPlusLFormula.freeFOVars_ex,
    Finset.mem_erase, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, iff_false]
  rintro ⟨ha0, rfl | rfl | ⟨ha1, ha2, hbig⟩⟩
  · exact ha0 rfl
  · exact ha0 rfl
  · have := freeFOVars_bigAnd_subset (s := {0, 1, 2}) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl
      · intro c hc
        simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at hc; simp [hc]
      · intro c hc; have := freeFOVars_consecInFormula vRow 1 2 4 hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl <;> simp
      · intro c hc; simp at hc ⊢; tauto
      · intro c hc; simp at hc ⊢; tauto) hbig
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl <;> omega

/-- Free SO variables of `defCUFormula`. -/
theorem freeSOVars_defCUFormula (vCU vCell vRow vSU : ℕ) :
    (defCUFormula vCU vCell vRow vSU).freeSOVars ⊆ {vCU, vCell, vRow, vSU} := by
  intro W hW
  simp only [defCUFormula, MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_iff,
    MSOPlusLFormula.freeSOVars_mem, MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_ex,
    Finset.mem_union, Finset.mem_singleton] at hW
  rcases hW with rfl | rfl | hbig
  · simp
  · simp
  · exact freeSOVars_bigAnd_subset (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl
      · intro U hU; simp at hU; simp [hU]
      · intro U hU; simp [Finset.mem_singleton.1 (freeSOVars_consecInFormula vRow 1 2 4 hU)]
      · intro U hU; simp at hU
      · intro U hU; simp at hU) hbig

/-- Semantics of `defCUFormula`. -/
theorem realize_defCUFormula (vCU vCell vRow vSU : ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (defCUFormula vCU vCell vRow vSU).Realize langU v V ↔
      V vCU = {c | c ∈ V vCell ∧ ∃ u u', u ∈ V vSU ∧ ConsecIn (V vRow) u u' ∧ u ≤ c ∧ c < u'} := by
  simp only [defCUFormula, MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_iff,
    MSOPlusLFormula.realize_mem, MSOPlusLFormula.realize_and, MSOPlusLFormula.realize_ex,
    MSOPlusLFormula.realize_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, MSOPlusLFormula.realize_le, MSOPlusLFormula.realize_lt,
    realize_consecInFormula (by omega : (1 : ℕ) ≠ 4) (by omega : (2 : ℕ) ≠ 4),
    Function.update_self,
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 2),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 2)]
  constructor
  · intro h; ext c; exact h c
  · intro heq c; rw [heq]; rfl

/-- Free FO variables of `defCDFormula`. -/
theorem freeFOVars_defCDFormula (vCD vCell vRow vSU : ℕ) :
    (defCDFormula vCD vCell vRow vSU).freeFOVars = ∅ := by
  ext a
  simp only [defCDFormula, MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_iff,
    MSOPlusLFormula.freeFOVars_mem, MSOPlusLFormula.freeFOVars_and, MSOPlusLFormula.freeFOVars_ex,
    Finset.mem_erase, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, iff_false]
  rintro ⟨ha0, rfl | rfl | ⟨ha1, ha2, ha3, hbig⟩⟩
  · exact ha0 rfl
  · exact ha0 rfl
  · have := freeFOVars_bigAnd_subset (s := {0, 1, 2, 3}) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl
      · intro c hc
        simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at hc; simp [hc]
      · intro c hc; have := freeFOVars_consecInFormula vRow 1 2 4 hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl <;> simp
      · intro c hc; have := freeFOVars_consecInFormula vRow 2 3 4 hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl <;> simp
      · intro c hc; simp at hc ⊢; tauto
      · intro c hc; simp at hc ⊢; tauto) hbig
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl <;> omega

/-- Free SO variables of `defCDFormula`. -/
theorem freeSOVars_defCDFormula (vCD vCell vRow vSU : ℕ) :
    (defCDFormula vCD vCell vRow vSU).freeSOVars ⊆ {vCD, vCell, vRow, vSU} := by
  intro W hW
  simp only [defCDFormula, MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_iff,
    MSOPlusLFormula.freeSOVars_mem, MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_ex,
    Finset.mem_union, Finset.mem_singleton] at hW
  rcases hW with rfl | rfl | hbig
  · simp
  · simp
  · exact freeSOVars_bigAnd_subset (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl
      · intro U hU; simp at hU; simp [hU]
      · intro U hU; simp [Finset.mem_singleton.1 (freeSOVars_consecInFormula vRow 1 2 4 hU)]
      · intro U hU; simp [Finset.mem_singleton.1 (freeSOVars_consecInFormula vRow 2 3 4 hU)]
      · intro U hU; simp at hU
      · intro U hU; simp at hU) hbig

/-- Semantics of `defCDFormula`. -/
theorem realize_defCDFormula (vCD vCell vRow vSU : ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (defCDFormula vCD vCell vRow vSU).Realize langU v V ↔
      V vCD = {c | c ∈ V vCell ∧
        ∃ u u' u'', u ∈ V vSU ∧ ConsecIn (V vRow) u u' ∧ ConsecIn (V vRow) u' u'' ∧
          u' ≤ c ∧ c < u''} := by
  simp only [defCDFormula, MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_iff,
    MSOPlusLFormula.realize_mem, MSOPlusLFormula.realize_and, MSOPlusLFormula.realize_ex,
    MSOPlusLFormula.realize_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, MSOPlusLFormula.realize_le, MSOPlusLFormula.realize_lt,
    realize_consecInFormula (by omega : (1 : ℕ) ≠ 4) (by omega : (2 : ℕ) ≠ 4),
    realize_consecInFormula (by omega : (2 : ℕ) ≠ 4) (by omega : (3 : ℕ) ≠ 4),
    Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 2), Function.update_of_ne (by omega : (0 : ℕ) ≠ 3),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 2), Function.update_of_ne (by omega : (1 : ℕ) ≠ 3),
    Function.update_of_ne (by omega : (2 : ℕ) ≠ 3)]
  constructor
  · intro h; ext c; exact h c
  · intro heq c; rw [heq]; rfl

/-- `MSO+langU` formula enforcing `RowMatchSem` for `tmTile M` across every infinite frame subset
`Fsub ⊆ F` and every valid non-last row selector `SU`. -/
noncomputable def rowStepMatchFormula {Γ Λ : Type} [Fintype Γ] [Fintype Λ]
    [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (vF vRow vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ) (baseSO : ℕ) :
    MSOPlusLFormula Bool :=
  let syms := allGridSyms Γ Λ
  let qAll := syms.flatMap fun a ↦ syms.map fun b ↦ (a, b)
  let pTiles := (qAll.flatMap fun ab ↦ qAll.map fun cd ↦ (ab.1, ab.2, cd.1, cd.2)).filter
    fun q ↦ @decide (tmTile M q.1 q.2.1 q.2.2.1 q.2.2.2) (Classical.propDecidable _)
  let vFsub := baseSO
  let vSU := baseSO + 1
  let vCU := baseSO + 2
  let vCD := baseSO + 3
  let vEU := baseSO + 4
  let vED := baseSO + 5
  .allSet vFsub (.imp (.and (subsetFormula vFsub vF 0) (isInfiniteFormula vFsub))
    (.allSet vSU (.imp (validNonLastRowSelFormula vF vFsub vRow vSU)
      (.exSet vCU (.exSet vCD (.exSet vEU (.exSet vED (.bigAnd [
        defCUFormula vCU vCell vRow vSU,
        defCDFormula vCD vCell vRow vSU,
        rowMatchFormula vFsub vCU vCD vCell vCell vEU vED lbl lbl qAll pTiles (baseSO + 6)]))))))))

/-- Free FO variables of `rowStepMatchFormula`. -/
theorem freeFOVars_rowStepMatchFormula {Γ Λ : Type} [Fintype Γ] [Fintype Λ]
    [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (vF vRow vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ) (baseSO : ℕ) :
    (rowStepMatchFormula M vF vRow vCell lbl baseSO).freeFOVars = ∅ := by
  ext a
  simp only [rowStepMatchFormula, MSOPlusLFormula.freeFOVars_allSet, MSOPlusLFormula.freeFOVars_imp,
    MSOPlusLFormula.freeFOVars_and, freeFOVars_subsetFormula, freeFOVars_isInfiniteFormula,
    freeFOVars_validNonLastRowSelFormula, MSOPlusLFormula.freeFOVars_exSet, Finset.union_empty,
    Finset.empty_union, Finset.notMem_empty, iff_false]
  intro ha
  have hsub := freeFOVars_bigAnd_subset (s := ∅) (fun ψ hψ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl
    · simp [freeFOVars_defCUFormula]
    · simp [freeFOVars_defCDFormula]
    · simp [freeFOVars_rowMatchFormula]) ha
  exact Finset.notMem_empty a hsub

/-- Free SO variables of `rowStepMatchFormula`. -/
theorem freeSOVars_rowStepMatchFormula_lt {Γ Λ : Type} [Fintype Γ] [Fintype Λ]
    [Inhabited Λ]
    {vF vRow vCell baseSO : ℕ} {lbl : TMGridSym Γ Λ → ℕ}
    (M : TM0.Machine Γ Λ)
    (hvF : vF < baseSO) (hvR : vRow < baseSO) (hvC : vCell < baseSO)
    (hlbl : ∀ s, lbl s < baseSO) :
    ∀ W ∈ (rowStepMatchFormula M vF vRow vCell lbl baseSO).freeSOVars, W < baseSO := by
  intro W hW
  dsimp only [rowStepMatchFormula] at hW
  simp only [MSOPlusLFormula.freeSOVars_allSet, MSOPlusLFormula.freeSOVars_imp,
    MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_exSet,
    Finset.mem_erase, Finset.mem_union] at hW
  rcases hW with ⟨hne0, (hsub | hinf) | ⟨hne1, hsel | ⟨hne2, hne3, hne4, hne5, hbig⟩⟩⟩
  · have := freeSOVars_subsetFormula baseSO vF 0 hsub
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> omega
  · have := freeSOVars_isInfiniteFormula baseSO hinf
    simp only [Finset.mem_singleton] at this; omega
  · have := freeSOVars_validNonLastRowSelFormula vF baseSO vRow (baseSO + 1) hsel
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl <;> omega
  · have hsub := freeSOVars_bigAnd_subset (s := Finset.range (baseSO + 6)) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · intro U hU
        have := freeSOVars_defCUFormula (baseSO + 2) vCell vRow (baseSO + 1) hU
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rw [Finset.mem_range]; rcases this with rfl | rfl | rfl | rfl <;> omega
      · intro U hU
        have := freeSOVars_defCDFormula (baseSO + 3) vCell vRow (baseSO + 1) hU
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rw [Finset.mem_range]; rcases this with rfl | rfl | rfl | rfl <;> omega
      · intro U hU
        rw [Finset.mem_range]
        exact freeSOVars_rowMatchFormula_lt (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
          (fun p _ ↦ ⟨lt_trans (hlbl p.1) (by omega), lt_trans (hlbl p.2) (by omega)⟩)
          (fun q _ ↦ ⟨lt_trans (hlbl q.1) (by omega), lt_trans (hlbl q.2.1) (by omega),
            lt_trans (hlbl q.2.2.1) (by omega), lt_trans (hlbl q.2.2.2) (by omega)⟩) U hU) hbig
    have hlt := Finset.mem_range.1 hsub
    omega

/-- Semantics of `rowStepMatchFormula`. -/
theorem realize_rowStepMatchFormula {Γ Λ : Type} [Fintype Γ] [Fintype Λ]
    [Inhabited Λ]
    {vF vRow vCell baseSO : ℕ} {lbl : TMGridSym Γ Λ → ℕ}
    (M : TM0.Machine Γ Λ)
    (hvF : vF < baseSO) (hvR : vRow < baseSO) (hvC : vCell < baseSO)
    (hlbl : ∀ s, lbl s < baseSO) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (rowStepMatchFormula M vF vRow vCell lbl baseSO).Realize langU v V ↔
      ∀ Fsub ⊆ V vF, Fsub.Infinite →
        ∀ SU, ValidNonLastRowSel (V vF) Fsub (V vRow) SU →
          ∃ EU ED,
            RowMatchSem Fsub
              {c | c ∈ V vCell ∧ ∃ u u', u ∈ SU ∧ ConsecIn (V vRow) u u' ∧ u ≤ c ∧ c < u'}
              {c | c ∈ V vCell ∧ ∃ u u' u'', u ∈ SU ∧ ConsecIn (V vRow) u u' ∧
                ConsecIn (V vRow) u' u'' ∧ u' ≤ c ∧ c < u''}
              (V vCell) (V vCell) EU ED (fun s ↦ V (lbl s)) (fun s ↦ V (lbl s))
              (fun _ _ ↦ True) (tmTile M) := by
  dsimp only [rowStepMatchFormula]
  simp only [MSOPlusLFormula.realize_allSet, MSOPlusLFormula.realize_imp,
    MSOPlusLFormula.realize_and, realize_subsetFormula, realize_isInfiniteFormula,
    realize_validNonLastRowSelFormula, MSOPlusLFormula.realize_exSet,
    MSOPlusLFormula.realize_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, realize_defCUFormula, realize_defCDFormula,
    Function.update_self,
    Function.update_of_ne (by omega : vF ≠ baseSO),
    Function.update_of_ne (by omega : vF ≠ baseSO + 1),
    Function.update_of_ne (by omega : vRow ≠ baseSO),
    Function.update_of_ne (by omega : vRow ≠ baseSO + 1),
    Function.update_of_ne (by omega : vRow ≠ baseSO + 2),
    Function.update_of_ne (by omega : vRow ≠ baseSO + 3),
    Function.update_of_ne (by omega : vRow ≠ baseSO + 4),
    Function.update_of_ne (by omega : vRow ≠ baseSO + 5),
    Function.update_of_ne (by omega : vCell ≠ baseSO),
    Function.update_of_ne (by omega : vCell ≠ baseSO + 1),
    Function.update_of_ne (by omega : vCell ≠ baseSO + 2),
    Function.update_of_ne (by omega : vCell ≠ baseSO + 3),
    Function.update_of_ne (by omega : vCell ≠ baseSO + 4),
    Function.update_of_ne (by omega : vCell ≠ baseSO + 5),
    Function.update_of_ne (by omega : baseSO ≠ baseSO + 1),
    Function.update_of_ne (by omega : baseSO + 1 ≠ baseSO + 2),
    Function.update_of_ne (by omega : baseSO + 1 ≠ baseSO + 3),
    Function.update_of_ne (by omega : baseSO + 1 ≠ baseSO + 4),
    Function.update_of_ne (by omega : baseSO + 1 ≠ baseSO + 5),
    Function.update_of_ne (by omega : baseSO + 2 ≠ baseSO + 3),
    Function.update_of_ne (by omega : baseSO + 2 ≠ baseSO + 4),
    Function.update_of_ne (by omega : baseSO + 2 ≠ baseSO + 5),
    Function.update_of_ne (by omega : baseSO + 3 ≠ baseSO + 4),
    Function.update_of_ne (by omega : baseSO + 3 ≠ baseSO + 5), and_imp]
  refine forall_congr' fun Fsub ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    forall_congr' fun SU ↦ imp_congr_right fun _ ↦ ?_
  have hrm : ∀ CU CD EU ED,
      (rowMatchFormula baseSO (baseSO + 2) (baseSO + 3) vCell vCell (baseSO + 4) (baseSO + 5)
        lbl lbl
        ((allGridSyms Γ Λ).flatMap fun a ↦ (allGridSyms Γ Λ).map fun b ↦ (a, b))
        ((((allGridSyms Γ Λ).flatMap fun a ↦ (allGridSyms Γ Λ).map fun b ↦ (a, b)).flatMap
            fun ab ↦ ((allGridSyms Γ Λ).flatMap fun a ↦ (allGridSyms Γ Λ).map fun b ↦
              (a, b)).map fun cd ↦ (ab.1, ab.2, cd.1, cd.2)).filter
          fun q ↦ @decide (tmTile M q.1 q.2.1 q.2.2.1 q.2.2.2) (Classical.propDecidable _))
        (baseSO + 6)).Realize langU v
        (Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update V baseSO Fsub) (baseSO + 1) SU)
          (baseSO + 2) CU) (baseSO + 3) CD) (baseSO + 4) EU) (baseSO + 5) ED) ↔
        RowMatchSem Fsub CU CD (V vCell) (V vCell) EU ED
          (fun s ↦ V (lbl s)) (fun s ↦ V (lbl s)) (fun _ _ ↦ True) (tmTile M) := by
    intro CU CD EU ED
    rw [realize_rowMatchFormula (Q := fun _ _ ↦ True) (P := tmTile M)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun p _ ↦ ⟨lt_trans (hlbl p.1) (by omega), lt_trans (hlbl p.2) (by omega)⟩)
      (fun q _ ↦ ⟨lt_trans (hlbl q.1) (by omega), lt_trans (hlbl q.2.1) (by omega),
        lt_trans (hlbl q.2.2.1) (by omega), lt_trans (hlbl q.2.2.2) (by omega)⟩)
      (fun a b ↦ by simp [mem_allGridSyms])
      (fun a₁ a₂ b₁ b₂ ↦ by simp [mem_allGridSyms])]
    have hlbl_upd : (fun s ↦
        Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update V baseSO Fsub) (baseSO + 1) SU)
          (baseSO + 2) CU) (baseSO + 3) CD) (baseSO + 4) EU) (baseSO + 5) ED (lbl s)) =
        fun s ↦ V (lbl s) := by
      funext s
      have hs := hlbl s
      simp only [Function.update_of_ne (by omega : lbl s ≠ baseSO + 5),
        Function.update_of_ne (by omega : lbl s ≠ baseSO + 4),
        Function.update_of_ne (by omega : lbl s ≠ baseSO + 3),
        Function.update_of_ne (by omega : lbl s ≠ baseSO + 2),
        Function.update_of_ne (by omega : lbl s ≠ baseSO + 1),
        Function.update_of_ne (by omega : lbl s ≠ baseSO)]
    simp only [Function.update_self,
      Function.update_of_ne (by omega : baseSO ≠ baseSO + 1),
      Function.update_of_ne (by omega : baseSO ≠ baseSO + 2),
      Function.update_of_ne (by omega : baseSO ≠ baseSO + 3),
      Function.update_of_ne (by omega : baseSO ≠ baseSO + 4),
      Function.update_of_ne (by omega : baseSO ≠ baseSO + 5),
      Function.update_of_ne (by omega : baseSO + 2 ≠ baseSO + 3),
      Function.update_of_ne (by omega : baseSO + 2 ≠ baseSO + 4),
      Function.update_of_ne (by omega : baseSO + 2 ≠ baseSO + 5),
      Function.update_of_ne (by omega : baseSO + 3 ≠ baseSO + 4),
      Function.update_of_ne (by omega : baseSO + 3 ≠ baseSO + 5),
      Function.update_of_ne (by omega : baseSO + 4 ≠ baseSO + 5),
      Function.update_of_ne (by omega : vCell ≠ baseSO),
      Function.update_of_ne (by omega : vCell ≠ baseSO + 1),
      Function.update_of_ne (by omega : vCell ≠ baseSO + 2),
      Function.update_of_ne (by omega : vCell ≠ baseSO + 3),
      Function.update_of_ne (by omega : vCell ≠ baseSO + 4),
      Function.update_of_ne (by omega : vCell ≠ baseSO + 5), hlbl_upd]
  constructor
  · rintro ⟨CU, CD, EU, ED, rfl, rfl, h⟩
    exact ⟨EU, ED, (hrm _ _ EU ED).1 h⟩
  · rintro ⟨EU, ED, h⟩
    exact ⟨_, _, EU, ED, rfl, rfl, (hrm _ _ EU ED).2 h⟩

/-! ### Complete `localGridSentence` -/

/-- Canonical enumeration of `TMGridSym Γ Λ` assigning SO variable `3 + i` to symbol `i`. -/
noncomputable def gridLblVar (Γ Λ : Type) [Fintype Γ] [Fintype Λ]
    (s : TMGridSym Γ Λ) : ℕ :=
  3 + (Fintype.equivFin (TMGridSym Γ Λ) s).1

/-- Definitional formula for `gridLblVar`. -/
theorem gridLblVar_eq (Γ Λ : Type) [Fintype Γ] [Fintype Λ] (s : TMGridSym Γ Λ) :
    gridLblVar Γ Λ s = 3 + (Fintype.equivFin (TMGridSym Γ Λ) s).1 := by rfl

/-- `gridLblVar` lies below `3 + Fintype.card (TMGridSym Γ Λ)`. -/
theorem gridLblVar_lt {Γ Λ : Type} [Fintype Γ] [Fintype Λ] (s : TMGridSym Γ Λ) :
    gridLblVar Γ Λ s < 3 + Fintype.card (TMGridSym Γ Λ) := by
  have h := (Fintype.equivFin (TMGridSym Γ Λ) s).2
  unfold gridLblVar; omega

/-- Body of `localGridSentence M w` before existential closure over `vF`, `vRow`, `vCell`, and
`lbl`. -/
noncomputable def localGridBody {Γ Λ : Type} [Fintype Γ] [Inhabited Γ]
    [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (w : List Γ) : MSOPlusLFormula Bool :=
  let lbl := gridLblVar Γ Λ
  let baseSO := 3 + Fintype.card (TMGridSym Γ Λ)
  .bigAnd [
    isInfiniteFormula 0,
    subsetFormula 0 1 0,
    subsetFormula 1 2 0,
    .not (unbCountBetweenFormula 2 0),
    lblPartitionFormula Γ Λ 2 lbl,
    rowLocalFormula Γ Λ 1 2 lbl,
    initRowFormula 0 1 2 lbl w,
    haltingLastRowFormula M 0 1 2 lbl,
    rowStepMatchFormula M 0 1 2 lbl baseSO]

/-- Complete `MSO+langU` sentence recognizing `HasValidTMGrid M w` over `(ω, <)`. -/
noncomputable def localGridSentence {Γ Λ : Type} [Fintype Γ] [Inhabited Γ]
    [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (w : List Γ) : MSOPlusLFormula Bool :=
  exSetRange 0 (3 + Fintype.card (TMGridSym Γ Λ)) (localGridBody M w)

/-- Unfolding lemma for `localGridBody`. -/
theorem localGridBody_eq {Γ Λ : Type} [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (w : List Γ) :
    localGridBody M w = .bigAnd [
      isInfiniteFormula 0,
      subsetFormula 0 1 0,
      subsetFormula 1 2 0,
      .not (unbCountBetweenFormula 2 0),
      lblPartitionFormula Γ Λ 2 (gridLblVar Γ Λ),
      rowLocalFormula Γ Λ 1 2 (gridLblVar Γ Λ),
      initRowFormula 0 1 2 (gridLblVar Γ Λ) w,
      haltingLastRowFormula M 0 1 2 (gridLblVar Γ Λ),
      rowStepMatchFormula M 0 1 2 (gridLblVar Γ Λ) (3 + Fintype.card (TMGridSym Γ Λ))] := by
  rfl

/-- Unfolding lemma for `localGridSentence`. -/
theorem localGridSentence_eq {Γ Λ : Type} [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (w : List Γ) :
    localGridSentence M w =
      exSetRange 0 (3 + Fintype.card (TMGridSym Γ Λ)) (localGridBody M w) := by
  rfl

/-- Free FO variables of `localGridBody`. -/
theorem freeFOVars_localGridBody {Γ Λ : Type} [Fintype Γ] [Inhabited Γ]
    [Fintype Λ] [Inhabited Λ] (M : TM0.Machine Γ Λ) (w : List Γ) :
    (localGridBody M w).freeFOVars = ∅ := by
  ext a
  simp only [Finset.notMem_empty, iff_false]
  intro ha
  have hsub := freeFOVars_bigAnd_subset (s := ∅) (fun ψ hψ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [freeFOVars_isInfiniteFormula]
    · simp [freeFOVars_subsetFormula]
    · simp [freeFOVars_subsetFormula]
    · simp [freeFOVars_unbCountBetweenFormula]
    · simp [freeFOVars_lblPartitionFormula]
    · simp [freeFOVars_rowLocalFormula]
    · simp [freeFOVars_initRowFormula]
    · simp [freeFOVars_haltingLastRowFormula]
    · simp [freeFOVars_rowStepMatchFormula]) ha
  exact Finset.notMem_empty a hsub

/-- Free SO variables of `localGridBody`. -/
theorem freeSOVars_localGridBody_lt {Γ Λ : Type} [Fintype Γ] [Inhabited Γ]
    [Fintype Λ] [Inhabited Λ] (M : TM0.Machine Γ Λ) (w : List Γ) :
    ∀ W ∈ (localGridBody M w).freeSOVars, W < 3 + Fintype.card (TMGridSym Γ Λ) := by
  intro W hW
  have hsub := freeSOVars_bigAnd_subset
    (s := Finset.range (3 + Fintype.card (TMGridSym Γ Λ))) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · intro U hU; rw [Finset.mem_range]
        have := Finset.mem_singleton.1 (freeSOVars_isInfiniteFormula 0 hU); omega
      · intro U hU; rw [Finset.mem_range]
        have := freeSOVars_subsetFormula 0 1 0 hU
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> omega
      · intro U hU; rw [Finset.mem_range]
        have := freeSOVars_subsetFormula 1 2 0 hU
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> omega
      · intro U hU; rw [Finset.mem_range]
        simp only [MSOPlusLFormula.freeSOVars_not] at hU
        have := freeSOVars_unbCountBetweenFormula 2 0 hU
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> omega
      · intro U hU; rw [Finset.mem_range]
        exact freeSOVars_lblPartitionFormula_lt (by omega) gridLblVar_lt U hU
      · intro U hU; rw [Finset.mem_range]
        exact freeSOVars_rowLocalFormula_lt (by omega) (by omega) gridLblVar_lt U hU
      · intro U hU; rw [Finset.mem_range]
        exact freeSOVars_initRowFormula_lt (by omega) (by omega) (by omega) gridLblVar_lt w U hU
      · intro U hU; rw [Finset.mem_range]
        exact freeSOVars_haltingLastRowFormula_lt M (by omega) (by omega) (by omega)
          gridLblVar_lt U hU
      · intro U hU; rw [Finset.mem_range]
        exact freeSOVars_rowStepMatchFormula_lt M (by omega) (by omega) (by omega)
          gridLblVar_lt U hU) hW
  exact Finset.mem_range.1 hsub

/-- `localGridSentence M w` has no free first-order or second-order variables. -/
theorem isSentence_localGridSentence {Γ Λ : Type} [Fintype Γ] [Inhabited Γ]
    [Fintype Λ] [Inhabited Λ] (M : TM0.Machine Γ Λ) (w : List Γ) :
    (localGridSentence M w).IsSentence := by
  rw [MSOPlusLFormula.isSentence_iff]
  refine ⟨?_, ?_⟩
  · rw [localGridSentence, freeFOVars_exSetRange, freeFOVars_localGridBody]
  · rw [localGridSentence, freeSOVars_exSetRange]
    ext W
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨hW, hnot⟩
    have hlt := freeSOVars_localGridBody_lt M w W hW
    exact hnot ⟨Nat.zero_le W, by omega⟩

/-! ### Soundness: `(localGridSentence M w).Holds langU → HasValidTMGrid M w` -/

private theorem orderEmbOfFin_eq_cast {S₁ S₂ : Finset ℕ} (hS : S₁ = S₂) {m₁ m₂ : ℕ}
    (hm₁ : S₁.card = m₁) (hm₂ : S₂.card = m₂) (hmn : m₁ = m₂) (i : Fin m₁) :
    S₁.orderEmbOfFin hm₁ i = S₂.orderEmbOfFin hm₂ (i.cast hmn) := by
  subst hS; subst hmn; rfl

/-- Elements inside consecutive `nthElem F` frames determine the frame index uniquely. -/
theorem frame_idx_inj {F : Set ℕ} (hF : F.Infinite) {r₁ r₂ z : ℕ}
    (h1 : nthElem F r₁ ≤ z) (h2 : z < nthElem F (r₁ + 1))
    (h3 : nthElem F r₂ ≤ z) (h4 : z < nthElem F (r₂ + 1)) : r₁ = r₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : nthElem F (r₁ + 1) ≤ nthElem F r₂ := (strictMono_nthElem hF).monotone (by omega)
    omega
  · have : nthElem F (r₂ + 1) ≤ nthElem F r₁ := (strictMono_nthElem hF).monotone (by omega)
    omega

/-- **Soundness of `localGridSentence`**: truth in `(ω, <)` implies `HasValidTMGrid M w`. -/
theorem hasValidTMGrid_of_holds_localGridSentence {Γ Λ : Type}
    [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (w : List Γ)
    (hHolds : (localGridSentence M w).Holds langU) :
    HasValidTMGrid M w := by
  classical
  rw [MSOPlusLFormula.holds_iff, localGridSentence,
    realize_exSetRange_zero (freeSOVars_localGridBody_lt M w)] at hHolds
  obtain ⟨V, hbody⟩ := hHolds
  simp only [localGridBody, MSOPlusLFormula.realize_bigAnd, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, realize_isInfiniteFormula, realize_subsetFormula,
    MSOPlusLFormula.realize_not, realize_unbCountBetweenFormula, realize_lblPartitionFormula,
    realize_rowLocalFormula, realize_initRowFormula, realize_haltingLastRowFormula,
    realize_rowStepMatchFormula M (by omega : (0 : ℕ) < 3 + Fintype.card (TMGridSym Γ Λ))
      (by omega : (1 : ℕ) < 3 + Fintype.card (TMGridSym Γ Λ))
      (by omega : (2 : ℕ) < 3 + Fintype.card (TMGridSym Γ Λ)) gridLblVar_lt] at hbody
  obtain ⟨hFinf, hFR, hRC, hBndC, hPart, hRowLoc, hInit, hHalt, hStep⟩ := hbody
  let F := V 0
  let R := V 1
  let C := V 2
  let lbl : TMGridSym Γ Λ → Set ℕ := fun s ↦ V (gridLblVar Γ Λ s)
  have hCinf : C.Infinite := hFinf.mono (hFR.trans hRC)
  have hRinf : R.Infinite := hFinf.mono hFR
  obtain ⟨M_bd, hM_bd⟩ := card_sliceFinset_bounded_of_not_unb hFinf hBndC
  let f := nthElem F
  have hf_con : ∀ n, ConsecIn F (f n) (f (n + 1)) := fun n ↦
    (consecIn_iff_nthElem hFinf _ _).2 ⟨n, rfl, rfl⟩
  let rowsOf : ℕ → Finset ℕ := fun n ↦ sliceFinset R (f n) (f (n + 1))
  have hrows_sub_cells : ∀ n, rowsOf n ⊆ sliceFinset C (f n) (f (n + 1)) := by
    intro n x hx
    have hm := mem_sliceFinset_iff.1 hx
    exact mem_sliceFinset_iff.2 ⟨hm.1, hm.2.1, hRC hm.2.2⟩
  have hrows_le : ∀ n, (rowsOf n).card ≤ M_bd := fun n ↦
    le_trans (Finset.card_le_card (hrows_sub_cells n)) (hM_bd _ _ (hf_con n))
  have hrows_pos : ∀ n, 1 ≤ (rowsOf n).card := fun n ↦
    Finset.card_pos.2 ⟨f n, mem_sliceFinset_iff.2
      ⟨le_rfl, (strictMono_nthElem hFinf) (Nat.lt_succ_self n), hFR (nthElem_mem hFinf n)⟩⟩
  -- Pigeonhole to an infinite set `K` of frames with constant row count `T`.
  obtain ⟨Tfin, hK_inf⟩ := Finite.exists_infinite_fiber
    (fun n : ℕ ↦ (⟨(rowsOf n).card, Nat.lt_succ_of_le (hrows_le n)⟩ : Fin (M_bd + 1)))
  let T := Tfin.1
  let K : Set ℕ := {n | (rowsOf n).card = T}
  have hK_eq : (fun n : ℕ ↦ (⟨(rowsOf n).card, Nat.lt_succ_of_le (hrows_le n)⟩ :
      Fin (M_bd + 1))) ⁻¹' {Tfin} = K := by
    ext n; simp [K, T, Fin.ext_iff]
  rw [hK_eq] at hK_inf
  have hT_pos : 1 ≤ T := by
    obtain ⟨n₀, hn₀⟩ := hK_inf.nonempty
    have := hrows_pos n₀
    have hn₀' : (rowsOf n₀).card = T := hn₀
    omega
  -- Helper: end of row `t` in frame `n` (where `t < (rowsOf n).card`).
  let rowStart : ∀ n t, t < (rowsOf n).card → ℕ := fun n t ht ↦
    (rowsOf n).orderEmbOfFin rfl ⟨t, ht⟩
  let rowEnd : ∀ n t, t < (rowsOf n).card → ℕ := fun n t ht ↦
    if ht1 : t + 1 < (rowsOf n).card then (rowsOf n).orderEmbOfFin rfl ⟨t + 1, ht1⟩ else f (n + 1)
  have hrow_consec : ∀ n t (ht : t < (rowsOf n).card),
      ConsecIn R (rowStart n t ht) (rowEnd n t ht) := by
    intro n t ht
    by_cases ht1 : t + 1 < (rowsOf n).card
    · simp only [rowStart, rowEnd, ht1, ↓reduceDIte]
      exact consecIn_orderEmbOfFin ht1
    · simp only [rowStart, rowEnd, ht1, ↓reduceDIte]
      have hm := mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨t, ht⟩)
      rw [consecIn_iff]
      refine ⟨hm.2.2, hFR (nthElem_mem hFinf (n + 1)), hm.2.1, fun z hz1 hz2 hzR ↦ ?_⟩
      have hzS : z ∈ rowsOf n := mem_sliceFinset_iff.2 ⟨le_trans hm.1 (le_of_lt hz1), hz2, hzR⟩
      have hrange := (rowsOf n).range_orderEmbOfFin rfl
      obtain ⟨k, hkeq⟩ := show z ∈ Set.range ((rowsOf n).orderEmbOfFin rfl) by
        rw [hrange]; exact hzS
      have htk : t < k.1 :=
        ((rowsOf n).orderEmbOfFin rfl).strictMono.lt_iff_lt.1 (hkeq ▸ hz1)
      have := k.2; omega
  have hrow0_eq : ∀ n, rowStart n 0 (hrows_pos n) = f n := by
    intro n
    have hm0 := mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨0, hrows_pos n⟩)
    have hfnS : f n ∈ rowsOf n := mem_sliceFinset_iff.2
      ⟨le_rfl, (strictMono_nthElem hFinf) (Nat.lt_succ_self n), hFR (nthElem_mem hFinf n)⟩
    have hrange := (rowsOf n).range_orderEmbOfFin rfl
    obtain ⟨k, hkeq⟩ := show f n ∈ Set.range ((rowsOf n).orderEmbOfFin rfl) by
      rw [hrange]; exact hfnS
    have hle : (rowsOf n).orderEmbOfFin rfl ⟨0, hrows_pos n⟩ ≤ f n := by
      rw [← hkeq]
      exact ((rowsOf n).orderEmbOfFin rfl).monotone (Nat.zero_le k.1)
    exact le_antisymm hle hm0.1
  -- Label decoding function on `C`
  let cellLbl : ℕ → TMGridSym Γ Λ := fun x ↦
    if h : ∃ a, x ∈ lbl a then Classical.choose h else .left default
  have hcellLbl_mem : ∀ x ∈ C, x ∈ lbl (cellLbl x) := fun x hx ↦ by
    have hex : ∃ a, x ∈ lbl a := (hPart x hx).1
    dsimp only [cellLbl]; simp only [hex, ↓reduceDIte]; exact Classical.choose_spec hex
  have hcellLbl_eq : ∀ x ∈ C, ∀ a, x ∈ lbl a → cellLbl x = a := fun x hx a ha ↦
    (hPart x hx).2 _ a (hcellLbl_mem x hx) ha
  -- Row-transition predicate on frame `n ∈ K` at row index `t` with `t + 1 < T`.
  let rowMatches : ℕ → ℕ → Prop := fun n t ↦
    ∃ (ht : t < (rowsOf n).card) (ht1 : t + 1 < (rowsOf n).card),
      ∃ hcard : (sliceFinset C (rowStart n t ht) (rowEnd n t ht)).card =
          (sliceFinset C (rowStart n (t + 1) ht1) (rowEnd n (t + 1) ht1)).card,
        ∀ j (hj : j + 1 < (sliceFinset C (rowStart n t ht) (rowEnd n t ht)).card),
          tmTile M
            (cellLbl ((sliceFinset C (rowStart n t ht) (rowEnd n t ht)).orderEmbOfFin rfl
              ⟨j, by omega⟩))
            (cellLbl ((sliceFinset C (rowStart n t ht) (rowEnd n t ht)).orderEmbOfFin rfl
              ⟨j + 1, hj⟩))
            (cellLbl ((sliceFinset C (rowStart n (t + 1) ht1)
              (rowEnd n (t + 1) ht1)).orderEmbOfFin hcard.symm ⟨j, by omega⟩))
            (cellLbl ((sliceFinset C (rowStart n (t + 1) ht1)
              (rowEnd n (t + 1) ht1)).orderEmbOfFin hcard.symm ⟨j + 1, hj⟩))
  -- For every `t` with `t + 1 < T`, the bad set `{n ∈ K | ¬ rowMatches n t}` is finite!
  have hBad_fin : ∀ t, t + 1 < T → {n ∈ K | ¬ rowMatches n t}.Finite := by
    intro t htT
    by_contra hBad_inf
    change {n ∈ K | ¬ rowMatches n t}.Infinite at hBad_inf
    let Bad := {n ∈ K | ¬ rowMatches n t}
    let Fsub : Set ℕ := f '' Bad
    have hFsub_sub : Fsub ⊆ F := by rintro _ ⟨n, _, rfl⟩; exact nthElem_mem hFinf n
    have hFsub_inf : Fsub.Infinite := hBad_inf.image (strictMono_nthElem hFinf).injective.injOn
    let SU : Set ℕ := {u | ∃ (n : ℕ) (hn : n ∈ Bad), u = rowStart n t (by
      have hcard : (rowsOf n).card = T := hn.1; omega)}
    have hSU_valid : ValidNonLastRowSel F Fsub R SU := by
      refine ⟨?_, ?_, ?_⟩
      · rintro u ⟨n, hn, rfl⟩
        have ht_n : t < (rowsOf n).card := by have hcard : (rowsOf n).card = T := hn.1; omega
        exact (mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨t, ht_n⟩)).2.2
      · rintro u ⟨n, hn, rfl⟩
        have ht_n : t < (rowsOf n).card := by have hcard : (rowsOf n).card = T := hn.1; omega
        have hm := mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨t, ht_n⟩)
        exact ⟨f n, f (n + 1), hf_con n, ⟨n, hn, rfl⟩, hm.1, hm.2.1⟩
      · intro f₁ f₂ hcon ⟨n, hn, hf₁eq⟩
        obtain ⟨n', hn1, hn2⟩ := (consecIn_iff_nthElem hFinf _ _).1 hcon
        have hnn' : n = n' := (strictMono_nthElem hFinf).injective (hf₁eq.trans hn1)
        subst hnn' hn1 hn2
        have ht_n : t < (rowsOf n).card := by have hcard : (rowsOf n).card = T := hn.1; omega
        have ht1_n : t + 1 < (rowsOf n).card := by have hcard : (rowsOf n).card = T := hn.1; omega
        have hm := mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨t, ht_n⟩)
        have hm1 := mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨t + 1, ht1_n⟩)
        refine ⟨rowStart n t ht_n, hm.1, hm.2.1, ⟨n, hn, rfl⟩, ?_, ?_⟩
        · rintro u' h1 h2 ⟨m, hmBad, rfl⟩
          have ht_m : t < (rowsOf m).card := by have : (rowsOf m).card = T := hmBad.1; omega
          have hm' := mem_sliceFinset_iff.1 ((rowsOf m).orderEmbOfFin_mem rfl ⟨t, ht_m⟩)
          have hmn : m = n := frame_idx_inj hFinf hm'.1 hm'.2.1 h1 h2
          rcases hmn.symm with rfl
          rfl
        · refine ⟨rowStart n (t + 1) ht1_n, hm1.2.2, ?_, hm1.2.1⟩
          exact ((rowsOf n).orderEmbOfFin rfl).strictMono
            (show (⟨t, ht_n⟩ : Fin (rowsOf n).card) < ⟨t + 1, ht1_n⟩ from Nat.lt_succ_self t)
    obtain ⟨EU, ED, hMatch⟩ := hStep Fsub hFsub_sub hFsub_inf SU hSU_valid
    let CU := {c | c ∈ C ∧ ∃ u u', u ∈ SU ∧ ConsecIn R u u' ∧ u ≤ c ∧ c < u'}
    let CD := {c | c ∈ C ∧ ∃ u u' u'', u ∈ SU ∧ ConsecIn R u u' ∧
      ConsecIn R u' u'' ∧ u' ≤ c ∧ c < u''}
    -- Characterize `sliceFinset CU g₁ g₂` and `sliceFinset CD g₁ g₂` on `Fsub`-frames.
    have hslice_eq : ∀ g₁ g₂, ConsecIn Fsub g₁ g₂ →
        ∃ (n : ℕ) (hn : n ∈ Bad), g₁ = f n ∧
          (∃ (ht : t < (rowsOf n).card) (ht1 : t + 1 < (rowsOf n).card),
            sliceFinset CU g₁ g₂ = sliceFinset C (rowStart n t ht) (rowEnd n t ht) ∧
            sliceFinset CD g₁ g₂ =
              sliceFinset C (rowStart n (t + 1) ht1) (rowEnd n (t + 1) ht1)) := by
      intro g₁ g₂ hcon
      have hcon' := (consecIn_iff Fsub g₁ g₂).1 hcon
      obtain ⟨n, hn, rfl⟩ := hcon'.1
      obtain ⟨n₂, hn₂, rfl⟩ := hcon'.2.1
      have hlt_n : n < n₂ := (strictMono_nthElem hFinf).lt_iff_lt.1 hcon'.2.2.1
      have hfn1_le : f (n + 1) ≤ f n₂ := (strictMono_nthElem hFinf).monotone (by omega)
      have ht_n : t < (rowsOf n).card := by have hcard : (rowsOf n).card = T := hn.1; omega
      have ht1_n : t + 1 < (rowsOf n).card := by have hcard : (rowsOf n).card = T := hn.1; omega
      have huniq_bad : ∀ m ∈ Bad, f n ≤ f m → f m < f n₂ → m = n := by
        intro m hm h1 h2
        by_contra hne
        have hlt1 : f n < f m := lt_of_le_of_ne h1 (fun heq ↦
          hne ((strictMono_nthElem hFinf).injective heq).symm)
        exact hcon'.2.2.2 (f m) hlt1 h2 ⟨m, hm, rfl⟩
      have hm_u := mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨t, ht_n⟩)
      have hm_u1 := mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨t + 1, ht1_n⟩)
      have hend_eq : rowEnd n t ht_n = rowStart n (t + 1) ht1_n := by
        simp [rowEnd, rowStart, ht1_n]
      have hend1_le : rowEnd n (t + 1) ht1_n ≤ f (n + 1) := by
        dsimp only [rowEnd]
        split_ifs with h2
        · exact le_of_lt (mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨t + 2, h2⟩)).2.1
        · exact le_rfl
      refine ⟨n, hn, rfl, ht_n, ht1_n, ?_, ?_⟩
      · ext c
        simp only [mem_sliceFinset_iff, Set.mem_ofPred_eq, CU]
        constructor
        · rintro ⟨hc1, hc2, hcC, u, u', ⟨m, hmBad, rfl⟩, hcuu', huc, hcu'⟩
          have htm : t < (rowsOf m).card := by have : (rowsOf m).card = T := hmBad.1; omega
          have hmu := mem_sliceFinset_iff.1 ((rowsOf m).orderEmbOfFin_mem rfl ⟨t, htm⟩)
          have htm1 : t + 1 < (rowsOf m).card := by have : (rowsOf m).card = T := hmBad.1; omega
          have hu'eq : u' = rowEnd m t htm := by
            have hc1 := nextInInf_eq_of_consecIn hRinf hcuu'
            have hc2 := nextInInf_eq_of_consecIn hRinf (hrow_consec m t htm)
            exact hc1.trans hc2.symm
          have hu'le : u' ≤ f (m + 1) := by
            rw [hu'eq]; dsimp only [rowEnd]
            simp only [htm1, ↓reduceDIte]
            exact le_of_lt
              (mem_sliceFinset_iff.1 ((rowsOf m).orderEmbOfFin_mem rfl ⟨t + 1, htm1⟩)).2.1
          have hcm1 : f m ≤ c := le_trans hmu.1 huc
          have hcm2 : c < f (m + 1) := lt_of_lt_of_le hcu' hu'le
          have hmn : f n ≤ f m ∧ f m < f n₂ := by
            constructor
            · by_contra hlt
              have hle : f (m + 1) ≤ f n := (strictMono_nthElem hFinf).monotone (by
                have : m < n := (strictMono_nthElem hFinf).lt_iff_lt.1 (not_le.1 hlt); omega)
              omega
            · omega
          have hmeq : m = n := huniq_bad m hmBad hmn.1 hmn.2
          subst hmeq
          rw [hu'eq] at hcu'
          exact ⟨huc, hcu', hcC⟩
        · rintro ⟨hc1, hc2, hcC⟩
          have hcu'le : rowEnd n t ht_n ≤ f (n + 1) := by
            rw [hend_eq]; exact le_of_lt hm_u1.2.1
          exact ⟨le_trans hm_u.1 hc1, lt_of_lt_of_le hc2 (le_trans hcu'le hfn1_le),
            hcC, rowStart n t ht_n, rowEnd n t ht_n, ⟨n, hn, rfl⟩, hrow_consec n t ht_n, hc1, hc2⟩
      · ext c
        simp only [mem_sliceFinset_iff, Set.mem_ofPred_eq, CD]
        constructor
        · rintro ⟨hc1, hc2, hcC, u, u', u'', ⟨m, hmBad, rfl⟩, hcu1, hcu2, hu'c, hcu''⟩
          have htm : t < (rowsOf m).card := by have : (rowsOf m).card = T := hmBad.1; omega
          have htm1 : t + 1 < (rowsOf m).card := by have : (rowsOf m).card = T := hmBad.1; omega
          have hu'eq : u' = rowStart m (t + 1) htm1 := by
            have hc1 := nextInInf_eq_of_consecIn hRinf hcu1
            have hc2 := nextInInf_eq_of_consecIn hRinf (hrow_consec m t htm)
            have : u' = rowEnd m t htm := hc1.trans hc2.symm
            simpa [rowEnd, rowStart, htm1] using this
          subst hu'eq
          have hu''eq : u'' = rowEnd m (t + 1) htm1 := by
            have hc1 := nextInInf_eq_of_consecIn hRinf hcu2
            have hc2 := nextInInf_eq_of_consecIn hRinf (hrow_consec m (t + 1) htm1)
            exact hc1.trans hc2.symm
          have hmu1 := mem_sliceFinset_iff.1 ((rowsOf m).orderEmbOfFin_mem rfl ⟨t + 1, htm1⟩)
          have hu''le : u'' ≤ f (m + 1) := by
            rw [hu''eq]; dsimp only [rowEnd]
            split_ifs with h2
            · exact le_of_lt
                (mem_sliceFinset_iff.1 ((rowsOf m).orderEmbOfFin_mem rfl ⟨t + 2, h2⟩)).2.1
            · exact le_rfl
          have hcm1 : f m ≤ c := le_trans hmu1.1 hu'c
          have hcm2 : c < f (m + 1) := lt_of_lt_of_le hcu'' hu''le
          have hmn : f n ≤ f m ∧ f m < f n₂ := by
            constructor
            · by_contra hlt
              have hle : f (m + 1) ≤ f n := (strictMono_nthElem hFinf).monotone (by
                have : m < n := (strictMono_nthElem hFinf).lt_iff_lt.1 (not_le.1 hlt); omega)
              omega
            · omega
          have hmeq : m = n := huniq_bad m hmBad hmn.1 hmn.2
          subst hmeq
          rw [hu''eq] at hcu''
          exact ⟨hu'c, hcu'', hcC⟩
        · rintro ⟨hc1, hc2, hcC⟩
          refine ⟨le_trans hm_u1.1 hc1, lt_of_lt_of_le hc2 (le_trans hend1_le hfn1_le),
            hcC, rowStart n t ht_n, rowStart n (t + 1) ht1_n, rowEnd n (t + 1) ht1_n,
            ⟨n, hn, rfl⟩, ?_, hrow_consec n (t + 1) ht1_n, hc1, hc2⟩
          rw [← hend_eq]; exact hrow_consec n t ht_n
    -- Verify boundedness and nonemptiness of `CU`, `CD` on `Fsub`, then apply soundness!
    have hBndU : ¬ HasUnbCountBetween CU Fsub := by
      simp only [hasUnbCountBetween_iff, Classical.not_forall, not_exists, not_and, not_le]
      intro _
      refine ⟨M_bd + 1, fun g₁ g₂ hcon ↦ ?_⟩
      obtain ⟨n, _, _, ht_n, ht1_n, hCUeq, _⟩ := hslice_eq g₁ g₂ hcon
      have hcard_le : ((Finset.Ioo g₁ g₂).filter
          (fun z ↦ @decide (z ∈ CU) (Classical.propDecidable _))).card ≤
          (sliceFinset CU g₁ g₂).card := by
        refine Finset.card_le_card fun z hz ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_Ioo, decide_eq_true_eq] at hz
        exact mem_sliceFinset_iff.2 ⟨le_of_lt hz.1.1, hz.1.2, hz.2⟩
      have hsub_frame : sliceFinset C (rowStart n t ht_n) (rowEnd n t ht_n) ⊆
          sliceFinset C (f n) (f (n + 1)) := by
        intro z hz
        have hmz := mem_sliceFinset_iff.1 hz
        have hmu := mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨t, ht_n⟩)
        have hle : rowEnd n t ht_n ≤ f (n + 1) := by
          dsimp only [rowEnd]
          simp only [ht1_n, ↓reduceDIte]
          exact le_of_lt
            (mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨t + 1, ht1_n⟩)).2.1
        exact mem_sliceFinset_iff.2 ⟨le_trans hmu.1 hmz.1, lt_of_lt_of_le hmz.2.1 hle, hmz.2.2⟩
      have hbd := le_trans (Finset.card_le_card hsub_frame) (hM_bd _ _ (hf_con n))
      rw [hCUeq] at hcard_le; omega
    have hBndD : ¬ HasUnbCountBetween CD Fsub := by
      simp only [hasUnbCountBetween_iff, Classical.not_forall, not_exists, not_and, not_le]
      intro _
      refine ⟨M_bd + 1, fun g₁ g₂ hcon ↦ ?_⟩
      obtain ⟨n, _, _, _, ht1_n, _, hCDeq⟩ := hslice_eq g₁ g₂ hcon
      have hcard_le : ((Finset.Ioo g₁ g₂).filter
          (fun z ↦ @decide (z ∈ CD) (Classical.propDecidable _))).card ≤
          (sliceFinset CD g₁ g₂).card := by
        refine Finset.card_le_card fun z hz ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_Ioo, decide_eq_true_eq] at hz
        exact mem_sliceFinset_iff.2 ⟨le_of_lt hz.1.1, hz.1.2, hz.2⟩
      have hsub_frame : sliceFinset C (rowStart n (t + 1) ht1_n) (rowEnd n (t + 1) ht1_n) ⊆
          sliceFinset C (f n) (f (n + 1)) := by
        intro z hz
        have hmz := mem_sliceFinset_iff.1 hz
        have hmu := mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨t + 1, ht1_n⟩)
        have hle : rowEnd n (t + 1) ht1_n ≤ f (n + 1) := by
          dsimp only [rowEnd]
          split_ifs with h2
          · exact le_of_lt
              (mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨t + 2, h2⟩)).2.1
          · exact le_rfl
        exact mem_sliceFinset_iff.2 ⟨le_trans hmu.1 hmz.1, lt_of_lt_of_le hmz.2.1 hle, hmz.2.2⟩
      have hbd := le_trans (Finset.card_le_card hsub_frame) (hM_bd _ _ (hf_con n))
      rw [hCDeq] at hcard_le; omega
    have hNeU : ∀ g₁ g₂, ConsecIn Fsub g₁ g₂ → ∃ x ∈ CU, g₁ ≤ x ∧ x < g₂ := by
      intro g₁ g₂ hcon
      obtain ⟨n, _, _, ht_n, _, hCUeq, _⟩ := hslice_eq g₁ g₂ hcon
      obtain ⟨c, hcC, hc1, hc2⟩ := (hRowLoc _ _ (hrow_consec n t ht_n)).1
      have hcS : c ∈ sliceFinset CU g₁ g₂ := by
        rw [hCUeq]; exact mem_sliceFinset_iff.2 ⟨le_of_lt hc1, hc2, hcC⟩
      have hm := mem_sliceFinset_iff.1 hcS
      exact ⟨c, hm.2.2, hm.1, hm.2.1⟩
    have hNeD : ∀ g₁ g₂, ConsecIn Fsub g₁ g₂ → ∃ y ∈ CD, g₁ ≤ y ∧ y < g₂ := by
      intro g₁ g₂ hcon
      obtain ⟨n, _, _, _, ht1_n, _, hCDeq⟩ := hslice_eq g₁ g₂ hcon
      obtain ⟨c, hcC, hc1, hc2⟩ := (hRowLoc _ _ (hrow_consec n (t + 1) ht1_n)).1
      have hcS : c ∈ sliceFinset CD g₁ g₂ := by
        rw [hCDeq]; exact mem_sliceFinset_iff.2 ⟨le_of_lt hc1, hc2, hcC⟩
      have hm := mem_sliceFinset_iff.1 hcS
      exact ⟨c, hm.2.2, hm.1, hm.2.1⟩
    obtain ⟨g₁, g₂, hcon, hcard, _, hP⟩ := @exists_frame_match_of_rowMatchSem (TMGridSym Γ Λ)
      ⟨.left default⟩ Fsub CU CD C C EU ED lbl lbl (fun _ _ ↦ True) (tmTile M)
      hFsub_inf hCinf hCinf (fun _ h ↦ h.1) (fun _ h ↦ h.1) hBndU hBndD hNeU hNeD
      (fun x hx ↦ (hPart x hx.1).1) (fun y hy ↦ (hPart y hy.1).1)
      (fun x hx a b ha hb ↦ (hPart x hx.1).2 a b ha hb)
      (fun y hy a b ha hb ↦ (hPart y hy.1).2 a b ha hb) hMatch
    obtain ⟨n, hnBad, _, ht_n, ht1_n, hCUeq, hCDeq⟩ := hslice_eq g₁ g₂ hcon
    apply hnBad.2
    refine ⟨ht_n, ht1_n, by rw [← hCUeq, ← hCDeq]; exact hcard, fun j hj ↦ ?_⟩
    have hj' : j + 1 < (sliceFinset CU g₁ g₂).card := by rwa [hCUeq]
    obtain ⟨a₁, a₂, b₁, b₂, ha₁, ha₂, hb₁, hb₂, htile⟩ := hP j hj'
    have hcardD : (sliceFinset C (rowStart n (t + 1) ht1_n) (rowEnd n (t + 1) ht1_n)).card =
        (sliceFinset C (rowStart n t ht_n) (rowEnd n t ht_n)).card := by
      rw [← hCUeq, ← hCDeq]; exact hcard.symm
    have heqU1 := orderEmbOfFin_eq_cast hCUeq rfl rfl (congrArg Finset.card hCUeq) ⟨j, by omega⟩
    have heqU2 := orderEmbOfFin_eq_cast hCUeq rfl rfl (congrArg Finset.card hCUeq) ⟨j + 1, hj'⟩
    have heqD1 := orderEmbOfFin_eq_cast hCDeq hcard.symm hcardD (congrArg Finset.card hCUeq)
      ⟨j, by omega⟩
    have heqD2 := orderEmbOfFin_eq_cast hCDeq hcard.symm hcardD (congrArg Finset.card hCUeq)
      ⟨j + 1, hj'⟩
    rw [heqU1] at ha₁; rw [heqU2] at ha₂; rw [heqD1] at hb₁; rw [heqD2] at hb₂
    have ha₁' : ((sliceFinset C (rowStart n t ht_n) (rowEnd n t ht_n)).orderEmbOfFin rfl
        ⟨j, by omega⟩ : ℕ) ∈ lbl a₁ := ha₁
    have ha₂' : ((sliceFinset C (rowStart n t ht_n) (rowEnd n t ht_n)).orderEmbOfFin rfl
        ⟨j + 1, hj⟩ : ℕ) ∈ lbl a₂ := ha₂
    have hb₁' : ((sliceFinset C (rowStart n (t + 1) ht1_n)
        (rowEnd n (t + 1) ht1_n)).orderEmbOfFin hcardD ⟨j, by omega⟩ : ℕ) ∈ lbl b₁ := hb₁
    have hb₂' : ((sliceFinset C (rowStart n (t + 1) ht1_n)
        (rowEnd n (t + 1) ht1_n)).orderEmbOfFin hcardD ⟨j + 1, hj⟩ : ℕ) ∈ lbl b₂ := hb₂
    have hmU1 := (mem_sliceFinset_iff.1
      ((sliceFinset C (rowStart n t ht_n) (rowEnd n t ht_n)).orderEmbOfFin_mem rfl
        ⟨j, by omega⟩)).2.2
    have hmU2 := (mem_sliceFinset_iff.1
      ((sliceFinset C (rowStart n t ht_n) (rowEnd n t ht_n)).orderEmbOfFin_mem rfl
        ⟨j + 1, hj⟩)).2.2
    have hmD1 := (mem_sliceFinset_iff.1
      ((sliceFinset C (rowStart n (t + 1) ht1_n) (rowEnd n (t + 1) ht1_n)).orderEmbOfFin_mem
        hcardD ⟨j, by omega⟩)).2.2
    have hmD2 := (mem_sliceFinset_iff.1
      ((sliceFinset C (rowStart n (t + 1) ht1_n) (rowEnd n (t + 1) ht1_n)).orderEmbOfFin_mem
        hcardD ⟨j + 1, hj⟩)).2.2
    rw [hcellLbl_eq _ hmU1 a₁ ha₁', hcellLbl_eq _ hmU2 a₂ ha₂',
      hcellLbl_eq _ hmD1 b₁ hb₁', hcellLbl_eq _ hmD2 b₂ hb₂']
    exact htile
  -- Pick a single frame `n ∈ K` outside the finite union of bad sets!
  have hUnion_fin : (⋃ t ∈ Finset.range (T - 1), {n ∈ K | ¬ rowMatches n t}).Finite :=
    (Finset.range (T - 1)).finite_toSet.biUnion fun t ht ↦
      hBad_fin t (by have := Finset.mem_range.1 ht; omega)
  obtain ⟨n, hnK, hnGood⟩ := ((Set.infinite_coe_iff.1 hK_inf).sdiff hUnion_fin).nonempty
  have hrows_n : (rowsOf n).card = T := hnK
  have hGood_all : ∀ t, t + 1 < T → rowMatches n t := by
    intro t htT
    by_contra hbad
    exact hnGood (Set.mem_biUnion (Finset.mem_range.2 (by omega)) ⟨hnK, hbad⟩)
  -- All rows of frame `n` have the same length `W`!
  let rowCells : Fin T → Finset ℕ := fun t ↦
    sliceFinset C (rowStart n t.1 (by omega)) (rowEnd n t.1 (by omega))
  let W := (rowCells ⟨0, by omega⟩).card
  have hrow_card : ∀ t : Fin T, (rowCells t).card = W := by
    rintro ⟨t, ht⟩
    induction t with
    | zero => rfl
    | succ t ih =>
      obtain ⟨ht_n, ht1_n, hcard, _⟩ := hGood_all t ht
      exact hcard.symm.trans (ih (by omega))
  have hW_ge2 : 2 ≤ W := by
    obtain ⟨c, hcC, hc1, hc2⟩ := (hRowLoc _ _ (hrow_consec n 0 (by omega))).1
    have hr0_mem : rowStart n 0 (by omega) ∈ rowCells ⟨0, by omega⟩ := by
      have hm := mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨0, by omega⟩)
      exact mem_sliceFinset_iff.2 ⟨le_rfl, lt_trans hc1 hc2, hRC hm.2.2⟩
    have hc_mem : c ∈ rowCells ⟨0, by omega⟩ :=
      mem_sliceFinset_iff.2 ⟨le_of_lt hc1, hc2, hcC⟩
    have hne : rowStart n 0 (by omega) ≠ c := ne_of_lt hc1
    have hsub : ({rowStart n 0 (by omega), c} : Finset ℕ) ⊆ rowCells ⟨0, by omega⟩ := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at this; exact this
  -- Build the `T × W` grid `g` from frame `n`!
  let g : Fin T → Fin W → TMGridSym Γ Λ := fun t j ↦
    cellLbl ((rowCells t).orderEmbOfFin (hrow_card t) j)
  have hcell_mem : ∀ t j, ((rowCells t).orderEmbOfFin (hrow_card t) j : ℕ) ∈ C := fun t j ↦
    (mem_sliceFinset_iff.1 ((rowCells t).orderEmbOfFin_mem (hrow_card t) j)).2.2
  have hfirst_eq : ∀ t : Fin T,
      ((rowCells t).orderEmbOfFin (hrow_card t) ⟨0, by omega⟩ : ℕ) = rowStart n t.1 (by omega) := by
    intro t
    have hm0 := mem_sliceFinset_iff.1 ((rowCells t).orderEmbOfFin_mem (hrow_card t) ⟨0, by omega⟩)
    have hrm := mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨t.1, by omega⟩)
    have hcon := (consecIn_iff R _ _).1 (hrow_consec n t.1 (by omega))
    have hrs_mem : rowStart n t.1 (by omega) ∈ rowCells t :=
      mem_sliceFinset_iff.2 ⟨le_rfl, hcon.2.2.1, hRC hrm.2.2⟩
    have hrange := (rowCells t).range_orderEmbOfFin (hrow_card t)
    obtain ⟨k, hkeq⟩ := show rowStart n t.1 (by omega) ∈
        Set.range ((rowCells t).orderEmbOfFin (hrow_card t)) by rw [hrange]; exact hrs_mem
    have hle : (rowCells t).orderEmbOfFin (hrow_card t) ⟨0, by omega⟩ ≤
        rowStart n t.1 (by omega) := by
      rw [← hkeq]
      exact ((rowCells t).orderEmbOfFin (hrow_card t)).monotone (Nat.zero_le k.1)
    exact le_antisymm hle hm0.1
  rw [hasValidTMGrid_iff]
  refine ⟨T, W, g, (isValidTMGrid_iff M w g).2 ⟨hT_pos, hW_ge2, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- Initial row `0`
    intro _
    have hcon0 := hrow_consec n 0 (by omega)
    rw [hrow0_eq n] at hcon0
    obtain ⟨h₀pos, endW, hh₀C, hh₀_gt, hh₀_lt, hleft, hhead, hchain,
        ⟨cR, hcRC, hcR1, hcR2⟩, hright⟩ :=
      hInit (f n) (rowEnd n 0 (by omega)) (nthElem_mem hFinf n) hcon0
    have hrc0 : rowCells ⟨0, by omega⟩ = sliceFinset C (f n) (rowEnd n 0 (by omega)) := by
      dsimp only [rowCells]; rw [hrow0_eq n]
    have hh₀_mem : h₀pos ∈ sliceFinset C (f n) (rowEnd n 0 (by omega)) :=
      mem_sliceFinset_iff.2 ⟨le_of_lt hh₀_gt, hh₀_lt, hh₀C⟩
    have hrange := (sliceFinset C (f n) (rowEnd n 0 (by omega))).range_orderEmbOfFin rfl
    obtain ⟨h₀fin, hh₀eq⟩ := show h₀pos ∈ Set.range
        ((sliceFinset C (f n) (rowEnd n 0 (by omega))).orderEmbOfFin rfl) by
      rw [hrange]; exact hh₀_mem
    have hW0 : (sliceFinset C (f n) (rowEnd n 0 (by omega))).card = W := by
      rw [← hrc0]
    have hh₀_ge1 : 1 ≤ h₀fin.1 := by
      by_contra h0
      have hz : h₀fin.1 = 0 := by omega
      have h0eq : h₀pos = f n := by
        rw [← hh₀eq]
        have : h₀fin = ⟨0, by omega⟩ := Fin.ext hz
        rw [this]
        have h0eq_emb := orderEmbOfFin_eq_cast hrc0.symm rfl (hrow_card ⟨0, by omega⟩) hW0
          ⟨0, by omega⟩
        dsimp only [Fin.cast] at h0eq_emb
        rw [h0eq_emb, hfirst_eq ⟨0, by omega⟩, hrow0_eq n]
      omega
    obtain ⟨hlen, hend_eq, htail_lbl⟩ :=
      isRightChain_slice h₀fin.2 hh₀eq.symm (lt_trans hcR1 hcR2) hchain
    have hcR_mem : cR ∈ sliceFinset C (f n) (rowEnd n 0 (by omega)) := by
      have hmEnd := mem_sliceFinset_iff.1
        ((sliceFinset C (f n) (rowEnd n 0 (by omega))).orderEmbOfFin_mem rfl
          ⟨h₀fin.1 + w.tail.length, hlen⟩)
      exact mem_sliceFinset_iff.2 ⟨le_trans hmEnd.1 (le_of_lt (hend_eq ▸ hcR1)), hcR2, hcRC⟩
    obtain ⟨cRfin, hcReq⟩ := show cR ∈ Set.range
        ((sliceFinset C (f n) (rowEnd n 0 (by omega))).orderEmbOfFin rfl) by
      rw [hrange]; exact hcR_mem
    have hlt_cR : h₀fin.1 + w.tail.length < cRfin.1 := by
      have hlt' : (sliceFinset C (f n) (rowEnd n 0 (by omega))).orderEmbOfFin rfl
          ⟨h₀fin.1 + w.tail.length, hlen⟩ <
          (sliceFinset C (f n) (rowEnd n 0 (by omega))).orderEmbOfFin rfl cRfin := by
        rw [← hend_eq, hcReq]; exact hcR1
      exact ((sliceFinset C (f n) (rowEnd n 0 (by omega))).orderEmbOfFin rfl).strictMono.lt_iff_lt.1
        hlt'
    have hcast0 : ∀ (j : Fin W),
        (rowCells ⟨0, by omega⟩).orderEmbOfFin (hrow_card ⟨0, by omega⟩) j =
          (sliceFinset C (f n) (rowEnd n 0 (by omega))).orderEmbOfFin rfl
            ⟨j.1, by rw [hW0]; exact j.2⟩ := fun j ↦
      orderEmbOfFin_eq_cast hrc0 (hrow_card ⟨0, by omega⟩) rfl hW0.symm j
    rw [isTMInitRow_iff]
    refine ⟨h₀fin.1, hh₀_ge1, by have := cRfin.2; omega, ?_, ?_, ?_, ?_⟩
    · intro c hc
      have hcW0 : c.1 < (sliceFinset C (f n) (rowEnd n 0 (by omega))).card := by
        rw [hW0]; exact c.2
      have hlt : ((rowCells ⟨0, by omega⟩).orderEmbOfFin
          (hrow_card ⟨0, by omega⟩) c : ℕ) < h₀pos := by
        rw [hcast0 c, ← hh₀eq]
        exact ((sliceFinset C (f n) (rowEnd n 0 (by omega))).orderEmbOfFin rfl).strictMono
          (show (⟨c.1, hcW0⟩ : Fin _) < h₀fin from hc)
      have hm := mem_sliceFinset_iff.1
        ((sliceFinset C (f n) (rowEnd n 0 (by omega))).orderEmbOfFin_mem rfl ⟨c.1, hcW0⟩)
      rw [← hcast0 c] at hm
      exact hcellLbl_eq _ hm.2.2 _ (hleft _ hm.2.2 hm.1 hlt)
    · intro hh
      have heq : ((rowCells ⟨0, by omega⟩).orderEmbOfFin (hrow_card ⟨0, by omega⟩)
          ⟨h₀fin.1, hh⟩ : ℕ) = h₀pos := by
        rw [hcast0 ⟨h₀fin.1, hh⟩]; exact hh₀eq
      dsimp only [g]; rw [heq]
      exact hcellLbl_eq _ hh₀C _ hhead
    · intro i hi hc
      have hcW0 : h₀fin.1 + 1 + i < (sliceFinset C (f n) (rowEnd n 0 (by omega))).card := by
        omega
      dsimp only [g]; rw [hcast0 ⟨h₀fin.1 + 1 + i, hc⟩]
      have hm := mem_sliceFinset_iff.1
        ((sliceFinset C (f n) (rowEnd n 0 (by omega))).orderEmbOfFin_mem rfl
          ⟨h₀fin.1 + 1 + i, hcW0⟩)
      exact hcellLbl_eq _ hm.2.2 _ (htail_lbl i hi hcW0)
    · intro c hc
      have hcW0 : c.1 < (sliceFinset C (f n) (rowEnd n 0 (by omega))).card := by
        rw [hW0]; exact c.2
      have hgt : endW < ((rowCells ⟨0, by omega⟩).orderEmbOfFin
          (hrow_card ⟨0, by omega⟩) c : ℕ) := by
        rw [hcast0 c, hend_eq]
        exact ((sliceFinset C (f n) (rowEnd n 0 (by omega))).orderEmbOfFin rfl).strictMono
          (show (⟨h₀fin.1 + w.tail.length, hlen⟩ : Fin _) < ⟨c.1, hcW0⟩ by
            change h₀fin.1 + w.tail.length < c.1; omega)
      have hm := mem_sliceFinset_iff.1
        ((sliceFinset C (f n) (rowEnd n 0 (by omega))).orderEmbOfFin_mem rfl ⟨c.1, hcW0⟩)
      rw [← hcast0 c] at hm
      exact hcellLbl_eq _ hm.2.2 _ (hright _ hm.2.2 hgt hm.2.1)
  · -- Left edge of every row
    intro t _
    obtain ⟨s, hs, hleft⟩ := (hRowLoc _ _ (hrow_consec n t.1 (by omega))).2.1
    dsimp only [g]
    rw [hfirst_eq t]
    have hrm := mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨t.1, by omega⟩)
    rw [hcellLbl_eq _ (hRC hrm.2.2) s hs]
    exact hleft
  · -- Right edge of every row
    intro t _
    have hcon := hrow_consec n t.1 (by omega)
    let cL := ((rowCells t).orderEmbOfFin (hrow_card t) ⟨W - 1, by omega⟩ : ℕ)
    have hmL := mem_sliceFinset_iff.1
      ((rowCells t).orderEmbOfFin_mem (hrow_card t) ⟨W - 1, by omega⟩)
    have hIsLast : IsLastInFrame R C cL := by
      rw [isLastInFrame_iff]
      refine ⟨rowStart n t.1 (by omega), rowEnd n t.1 (by omega), hcon, hmL.1, hmL.2.1, hmL.2.2,
        fun z hzC hz2 ↦ ?_⟩
      by_cases hz1 : rowStart n t.1 (by omega) ≤ z
      · have hzS : z ∈ rowCells t := mem_sliceFinset_iff.2 ⟨hz1, hz2, hzC⟩
        have hrange := (rowCells t).range_orderEmbOfFin (hrow_card t)
        obtain ⟨k, rfl⟩ := show z ∈ Set.range ((rowCells t).orderEmbOfFin (hrow_card t)) by
          rw [hrange]; exact hzS
        exact ((rowCells t).orderEmbOfFin (hrow_card t)).monotone
          (show k ≤ ⟨W - 1, by omega⟩ by have := k.2; change k.1 ≤ W - 1; omega)
      · exact le_trans (le_of_lt (not_le.1 hz1)) hmL.1
    obtain ⟨s, hs, hright⟩ := (hRowLoc _ _ hcon).2.2.1 cL hIsLast
    dsimp only [g]
    rw [hcellLbl_eq cL hmL.2.2 s hs]
    exact hright
  · -- Horizontal adjacency on every row
    intro t c hc
    have hcon := hrow_consec n t.1 (by omega)
    have hcast : ∀ (i : Fin W),
        (rowCells t).orderEmbOfFin (hrow_card t) i =
          (rowCells t).orderEmbOfFin rfl ⟨i.1, (hrow_card t).symm ▸ i.2⟩ := by
      intro i
      have h := fun {m n : ℕ} (hm : (rowCells t).card = m) (hn : (rowCells t).card = n)
          (hmn : m = n) (k : Fin m) ↦ (by subst hmn; rfl :
            (rowCells t).orderEmbOfFin hm k = (rowCells t).orderEmbOfFin hn (k.cast hmn))
      exact h (hrow_card t) rfl (hrow_card t).symm i
    have hconC : ConsecIn C ((rowCells t).orderEmbOfFin (hrow_card t) c)
        ((rowCells t).orderEmbOfFin (hrow_card t) ⟨c.1 + 1, hc⟩) := by
      rw [hcast c, hcast ⟨c.1 + 1, hc⟩]
      exact consecIn_orderEmbOfFin ((hrow_card t).symm ▸ hc)
    have hm1 := mem_sliceFinset_iff.1 ((rowCells t).orderEmbOfFin_mem (hrow_card t) c)
    have hm2 := mem_sliceFinset_iff.1 ((rowCells t).orderEmbOfFin_mem (hrow_card t) ⟨c.1 + 1, hc⟩)
    obtain ⟨a, b, ha, hb, hH⟩ := (hRowLoc _ _ hcon).2.2.2 _ _ hm1.1 hm2.2.1 hconC
    dsimp only [g]
    rw [hcellLbl_eq _ hm1.2.2 a ha, hcellLbl_eq _ hm2.2.2 b hb]
    exact hH
  · -- Vertical `tmTile M` on every adjacent pair of rows
    intro t ht c hc
    obtain ⟨ht_n, ht1_n, hcard, htile⟩ := hGood_all t.1 ht
    have hc' : c.1 + 1 < (rowCells t).card := by rw [hrow_card t]; exact hc
    have h := htile c.1 hc'
    have h1 := orderEmbOfFin_eq_cast (S₁ := rowCells t) rfl rfl (hrow_card t) (hrow_card t)
      ⟨c.1, Nat.lt_of_succ_lt hc'⟩
    have h2 := orderEmbOfFin_eq_cast (S₁ := rowCells t) rfl rfl (hrow_card t) (hrow_card t)
      ⟨c.1 + 1, hc'⟩
    have h3 := orderEmbOfFin_eq_cast (S₁ := rowCells ⟨t.1 + 1, ht⟩) rfl hcard.symm
      (hrow_card ⟨t.1 + 1, ht⟩) (hrow_card t) ⟨c.1, Nat.lt_of_succ_lt hc'⟩
    have h4 := orderEmbOfFin_eq_cast (S₁ := rowCells ⟨t.1 + 1, ht⟩) rfl hcard.symm
      (hrow_card ⟨t.1 + 1, ht⟩) (hrow_card t) ⟨c.1 + 1, hc'⟩
    dsimp only [Fin.cast] at h1 h2 h3 h4
    dsimp only [g]
    rw [← h1, ← h2, ← h3, ← h4]
    exact h
  · -- Halting cell in the last row `T - 1`
    intro _
    have hlast_end : rowEnd n (T - 1) (by omega) = f (n + 1) := by
      dsimp only [rowEnd]; simp only [show ¬ (T - 1 + 1 < (rowsOf n).card) by omega, ↓reduceDIte]
    have hconL : ConsecIn R (rowStart n (T - 1) (by omega)) (f (n + 1)) := by
      rw [← hlast_end]; exact hrow_consec n (T - 1) (by omega)
    have hmR := mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨T - 1, by omega⟩)
    obtain ⟨c, hcC, hc1, hc2, s, hs, hhalt⟩ :=
      hHalt (f n) (f (n + 1)) (hf_con n) (rowStart n (T - 1) (by omega)) hmR.1 hmR.2.1 hconL
    have hcS : c ∈ rowCells ⟨T - 1, by omega⟩ := by
      dsimp only [rowCells]; rw [hlast_end]
      exact mem_sliceFinset_iff.2 ⟨hc1, hc2, hcC⟩
    have hrange := (rowCells ⟨T - 1, by omega⟩).range_orderEmbOfFin (hrow_card ⟨T - 1, by omega⟩)
    obtain ⟨j, hjeq⟩ := show c ∈ Set.range
        ((rowCells ⟨T - 1, by omega⟩).orderEmbOfFin (hrow_card ⟨T - 1, by omega⟩)) by
      rw [hrange]; exact hcS
    refine ⟨j, ?_⟩
    dsimp only [g]; rw [hjeq, hcellLbl_eq c hcC s hs]
    exact hhalt


end Papers.arxiv_2002_09393
