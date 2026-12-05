module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dana Fisman, Hadar Frenkel, Sandra Zilles,
   "On the Complexity of Symbolic Finite-State Automata", arXiv:2011.05389,
   https://arxiv.org/abs/2011.05389. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05389.Operations
import Mathlib.Tactic.FinCases

/-!
# Counterexample to the `2^m` Determinization Out-Degree Bound (Table 1, Row 3)

Table 1, Row 3 of `arXiv:2011.05389` (`main.tex:449-450`) states that determinizing an SFA of
size `⟨n₁, m₁, l₁⟩` produces an equivalent deterministic SFA of out-degree `2^m₁`. However, a
subset state `S ⊆ Q₁` can aggregate up to `n₁ · m₁` outgoing transitions (already reflected in
the paper's predicate-size footnote at `main.tex:450`), so the sharp subset-construction bound
proved in `SFA.determinize_size` is `2^(n₁ · m₁)`.

This module constructs a concrete 10-state feasible, normalized, atomic-neat SFA
`detCounterexSFA` over `propositionalAlgebra 3` with `maxOutDegree = 2` (`2^2 = 4`), and proves
that **every** deterministic SFA `M'` (over any effective Boolean algebra on `Fin 3 → Bool`, in
particular `propositionalAlgebra 3`) accepting `detCounterexSFA.language` satisfies
`7 ≤ M'.maxOutDegree`, hence `2 ^ detCounterexSFA.maxOutDegree < M'.maxOutDegree`.
-/

public section

namespace Papers.arxiv_2011_05389

/-- States of the 10-state determinization out-degree counterexample SFA (`maxOutDegree = 2`). -/
inductive DetCEState : Type
  | root
  | b
  | c
  | l0
  | l1
  | l2
  | r0
  | r1
  | r2
  | acc
  deriving DecidableEq

/-- `Fintype` instance for `DetCEState`. -/
instance instFintypeDetCEState : Fintype DetCEState where
  elems := {.root, .b, .c, .l0, .l1, .l2, .r0, .r1, .r2, .acc}
  complete q := by cases q <;> decide

/-- Positive propositional atom `p_i` over `Fin 3`. -/
private def propAtom3 (i : Fin 3) : BoolFormula (PropLiteral 3) :=
  .atom ⟨i, true⟩

/-- A 10-state feasible, normalized, atomic-neat SFA over `propositionalAlgebra 3` with
`maxOutDegree = 2` accepting `{[v₁, v₂, v₃, v₄] | ∃ i : Fin 3, v₃ i = true ∧ v₄ i = true}`. -/
def detCounterexSFA : SFA (propositionalAlgebra 3) DetCEState where
  start := .root
  transitions := {
    ⟨.root, .top, .b⟩,
    ⟨.root, .top, .c⟩,
    ⟨.b, .top, .l0⟩,
    ⟨.b, .top, .l1⟩,
    ⟨.c, .top, .l2⟩,
    ⟨.l0, propAtom3 0, .r0⟩,
    ⟨.l1, propAtom3 1, .r1⟩,
    ⟨.l2, propAtom3 2, .r2⟩,
    ⟨.r0, propAtom3 0, .acc⟩,
    ⟨.r1, propAtom3 1, .acc⟩,
    ⟨.r2, propAtom3 2, .acc⟩
  }
  accept := {.acc}

/-- Exact state count (`10`), maximum out-degree (`2`), and maximum predicate size (`1`) of
`detCounterexSFA`. -/
theorem detCounterexSFA_size :
    detCounterexSFA.stateCount = 10 ∧
    detCounterexSFA.maxOutDegree = 2 ∧
    detCounterexSFA.maxPredSize = 1 := by
  have hst : detCounterexSFA.stateCount = 10 := by
    rw [SFA.stateCount_eq]
    rfl
  have hroot_eq : detCounterexSFA.outTransitions .root =
      {⟨.root, .top, .b⟩, ⟨.root, .top, .c⟩} := by
    ext t
    simp only [SFA.mem_outTransitions, detCounterexSFA, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, hsrc⟩ <;>
        simp_all
    · rintro (rfl | rfl) <;> simp
  have hout_le : detCounterexSFA.maxOutDegree ≤ 2 := by
    rw [SFA.maxOutDegree_le_iff]
    intro q
    rw [SFA.outDegree_eq]
    cases q with
    | root =>
      rw [hroot_eq]
      exact Finset.card_le_two
    | b =>
      have hsub : detCounterexSFA.outTransitions .b ⊆ {⟨.b, .top, .l0⟩, ⟨.b, .top, .l1⟩} := by
        intro t ht
        simp only [SFA.mem_outTransitions, detCounterexSFA, Finset.mem_insert,
          Finset.mem_singleton] at ht ⊢
        rcases ht with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, hsrc⟩ <;>
          simp_all
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
    | c =>
      have hsub : detCounterexSFA.outTransitions .c ⊆ {⟨.c, .top, .l2⟩} := by
        intro t ht
        simp only [SFA.mem_outTransitions, detCounterexSFA, Finset.mem_insert,
          Finset.mem_singleton] at ht ⊢
        rcases ht with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, hsrc⟩ <;>
          simp_all
      exact le_trans (Finset.card_le_card hsub) (by simp)
    | l0 =>
      have hsub : detCounterexSFA.outTransitions .l0 ⊆ {⟨.l0, propAtom3 0, .r0⟩} := by
        intro t ht
        simp only [SFA.mem_outTransitions, detCounterexSFA, Finset.mem_insert,
          Finset.mem_singleton] at ht ⊢
        rcases ht with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, hsrc⟩ <;>
          simp_all
      exact le_trans (Finset.card_le_card hsub) (by simp)
    | l1 =>
      have hsub : detCounterexSFA.outTransitions .l1 ⊆ {⟨.l1, propAtom3 1, .r1⟩} := by
        intro t ht
        simp only [SFA.mem_outTransitions, detCounterexSFA, Finset.mem_insert,
          Finset.mem_singleton] at ht ⊢
        rcases ht with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, hsrc⟩ <;>
          simp_all
      exact le_trans (Finset.card_le_card hsub) (by simp)
    | l2 =>
      have hsub : detCounterexSFA.outTransitions .l2 ⊆ {⟨.l2, propAtom3 2, .r2⟩} := by
        intro t ht
        simp only [SFA.mem_outTransitions, detCounterexSFA, Finset.mem_insert,
          Finset.mem_singleton] at ht ⊢
        rcases ht with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, hsrc⟩ <;>
          simp_all
      exact le_trans (Finset.card_le_card hsub) (by simp)
    | r0 =>
      have hsub : detCounterexSFA.outTransitions .r0 ⊆ {⟨.r0, propAtom3 0, .acc⟩} := by
        intro t ht
        simp only [SFA.mem_outTransitions, detCounterexSFA, Finset.mem_insert,
          Finset.mem_singleton] at ht ⊢
        rcases ht with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, hsrc⟩ <;>
          simp_all
      exact le_trans (Finset.card_le_card hsub) (by simp)
    | r1 =>
      have hsub : detCounterexSFA.outTransitions .r1 ⊆ {⟨.r1, propAtom3 1, .acc⟩} := by
        intro t ht
        simp only [SFA.mem_outTransitions, detCounterexSFA, Finset.mem_insert,
          Finset.mem_singleton] at ht ⊢
        rcases ht with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, hsrc⟩ <;>
          simp_all
      exact le_trans (Finset.card_le_card hsub) (by simp)
    | r2 =>
      have hsub : detCounterexSFA.outTransitions .r2 ⊆ {⟨.r2, propAtom3 2, .acc⟩} := by
        intro t ht
        simp only [SFA.mem_outTransitions, detCounterexSFA, Finset.mem_insert,
          Finset.mem_singleton] at ht ⊢
        rcases ht with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, hsrc⟩ <;>
          simp_all
      exact le_trans (Finset.card_le_card hsub) (by simp)
    | acc =>
      have hemp : detCounterexSFA.outTransitions .acc = ∅ := by
        ext t
        simp only [SFA.mem_outTransitions, detCounterexSFA, Finset.mem_insert,
          Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
      simp [hemp]
  have hout_ge : 2 ≤ detCounterexSFA.maxOutDegree := by
    have hroot : detCounterexSFA.outDegree .root = 2 := by
      rw [SFA.outDegree_eq, hroot_eq]
      refine Finset.card_pair ?_
      intro h
      have := congrArg Transition.dst h
      cases this
    rw [← hroot]
    exact detCounterexSFA.outDegree_le_maxOutDegree .root
  have hpred_le : detCounterexSFA.maxPredSize ≤ 1 := by
    rw [SFA.maxPredSize_le_iff]
    intro t ht
    simp only [detCounterexSFA, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [propAtom3]
  have hpred_ge : 1 ≤ detCounterexSFA.maxPredSize := by
    have hmem : Transition.mk .root .top .b ∈ detCounterexSFA.transitions := by
      simp [detCounterexSFA]
    have h := detCounterexSFA.pred_size_le_maxPredSize hmem
    simpa using h
  exact ⟨hst, le_antisymm hout_le hout_ge, le_antisymm hpred_le hpred_ge⟩

/-- `detCounterexSFA` is atomic-neat, normalized, and feasible. -/
theorem detCounterexSFA_properties :
    detCounterexSFA.IsAtomicNeat ∧
    detCounterexSFA.IsNormalized ∧
    detCounterexSFA.IsFeasible := by
  refine ⟨?_, ?_, ?_⟩
  · rw [SFA.isAtomicNeat_iff]
    intro t ht
    simp only [detCounterexSFA, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [propAtom3, BoolFormula.IsAtomic.top, BoolFormula.IsAtomic.atom]
  · rw [SFA.isNormalized_iff]
    intro t₁ ht₁ t₂ ht₂ hsrc hdst
    simp only [detCounterexSFA, Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
    rcases ht₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases ht₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all
  · rw [SFA.isFeasible_iff]
    intro t ht
    simp only [detCounterexSFA, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun _ ↦ true, by simp⟩
    · exact ⟨fun _ ↦ true, by simp⟩
    · exact ⟨fun _ ↦ true, by simp⟩
    · exact ⟨fun _ ↦ true, by simp⟩
    · exact ⟨fun _ ↦ true, by simp⟩
    · exact ⟨fun _ ↦ true, by simp [propAtom3]⟩
    · exact ⟨fun _ ↦ true, by simp [propAtom3]⟩
    · exact ⟨fun _ ↦ true, by simp [propAtom3]⟩
    · exact ⟨fun _ ↦ true, by simp [propAtom3]⟩
    · exact ⟨fun _ ↦ true, by simp [propAtom3]⟩
    · exact ⟨fun _ ↦ true, by simp [propAtom3]⟩

/-- Helper: characterizing one-step transitions of `detCounterexSFA`. -/
private theorem detCounterexSFA_step_iff (q q' : DetCEState) (v : Fin 3 → Bool) :
    (∃ ψ, ⟨q, ψ, q'⟩ ∈ detCounterexSFA.transitions ∧ v ∈ (propositionalAlgebra 3).denote ψ) ↔
      (q = .root ∧ (q' = .b ∨ q' = .c)) ∨
      (q = .b ∧ (q' = .l0 ∨ q' = .l1)) ∨
      (q = .c ∧ q' = .l2) ∨
      (q = .l0 ∧ q' = .r0 ∧ v 0 = true) ∨
      (q = .l1 ∧ q' = .r1 ∧ v 1 = true) ∨
      (q = .l2 ∧ q' = .r2 ∧ v 2 = true) ∨
      (q = .r0 ∧ q' = .acc ∧ v 0 = true) ∨
      (q = .r1 ∧ q' = .acc ∧ v 1 = true) ∨
      (q = .r2 ∧ q' = .acc ∧ v 2 = true) := by
  constructor
  · rintro ⟨ψ, ht, hv⟩
    simp only [detCounterexSFA, Finset.mem_insert, Finset.mem_singleton, Transition.ext_iff] at ht
    rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inl ⟨rfl, Or.inr rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · simp only [propositionalAlgebra_denote, propAtom3, BoolFormula.denote_atom,
        mem_propLiteralDenote] at hv
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hv⟩)))
    · simp only [propositionalAlgebra_denote, propAtom3, BoolFormula.denote_atom,
        mem_propLiteralDenote] at hv
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hv⟩))))
    · simp only [propositionalAlgebra_denote, propAtom3, BoolFormula.denote_atom,
        mem_propLiteralDenote] at hv
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hv⟩)))))
    · simp only [propositionalAlgebra_denote, propAtom3, BoolFormula.denote_atom,
        mem_propLiteralDenote] at hv
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hv⟩))))))
    · simp only [propositionalAlgebra_denote, propAtom3, BoolFormula.denote_atom,
        mem_propLiteralDenote] at hv
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hv⟩)))))))
    · simp only [propositionalAlgebra_denote, propAtom3, BoolFormula.denote_atom,
        mem_propLiteralDenote] at hv
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hv⟩)))))))
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, hv⟩ | ⟨rfl, rfl, hv⟩ |
      ⟨rfl, rfl, hv⟩ | ⟨rfl, rfl, hv⟩ | ⟨rfl, rfl, hv⟩ | ⟨rfl, rfl, hv⟩)
    · exact ⟨.top, by simp [detCounterexSFA], by simp⟩
    · exact ⟨.top, by simp [detCounterexSFA], by simp⟩
    · exact ⟨.top, by simp [detCounterexSFA], by simp⟩
    · exact ⟨.top, by simp [detCounterexSFA], by simp⟩
    · exact ⟨.top, by simp [detCounterexSFA], by simp⟩
    · exact ⟨propAtom3 0, by simp [detCounterexSFA], by simpa [propAtom3] using hv⟩
    · exact ⟨propAtom3 1, by simp [detCounterexSFA], by simpa [propAtom3] using hv⟩
    · exact ⟨propAtom3 2, by simp [detCounterexSFA], by simpa [propAtom3] using hv⟩
    · exact ⟨propAtom3 0, by simp [detCounterexSFA], by simpa [propAtom3] using hv⟩
    · exact ⟨propAtom3 1, by simp [detCounterexSFA], by simpa [propAtom3] using hv⟩
    · exact ⟨propAtom3 2, by simp [detCounterexSFA], by simpa [propAtom3] using hv⟩

/-- Exact language characterization of `detCounterexSFA`: length-4 words `[v₁, v₂, v₃, v₄]` where
`v₃` and `v₄` share at least one `true` coordinate. -/
theorem mem_language_detCounterexSFA_iff (w : List (Fin 3 → Bool)) :
    w ∈ detCounterexSFA.language ↔
      ∃ v₁ v₂ v₃ v₄, w = [v₁, v₂, v₃, v₄] ∧ ∃ i : Fin 3, v₃ i = true ∧ v₄ i = true := by
  rw [SFA.mem_language_iff]
  constructor
  · rintro ⟨qf, hqf, hrun⟩
    have hqf' : qf = .acc := by simpa [detCounterexSFA] using hqf
    subst hqf'
    cases hrun with
    | cons ht1 hd1 hrun1 =>
      rename_i q₁ v₁ w₁ ψ₁
      have hq1 : q₁ = .b ∨ q₁ = .c := by
        have := (detCounterexSFA_step_iff .root q₁ v₁).mp ⟨ψ₁, ht1, hd1⟩
        simpa using this
      cases hrun1 with
      | nil => rcases hq1 with h | h <;> cases h
      | cons ht2 hd2 hrun2 =>
        rename_i q₂ v₂ w₂ ψ₂
        have hq2 := (detCounterexSFA_step_iff q₁ q₂ v₂).mp ⟨ψ₂, ht2, hd2⟩
        cases hrun2 with
        | nil =>
          rcases hq1 with rfl | rfl <;>
            simp only [reduceCtorEq, false_and, or_false, true_and] at hq2
        | cons ht3 hd3 hrun3 =>
          rename_i q₃ v₃ w₃ ψ₃
          have hq3 := (detCounterexSFA_step_iff q₂ q₃ v₃).mp ⟨ψ₃, ht3, hd3⟩
          cases hrun3 with
          | nil =>
            rcases hq1 with rfl | rfl <;>
              simp only [reduceCtorEq, false_and, or_false, false_or, true_and] at hq2
            · rcases hq2 with rfl | rfl <;>
                simp only [reduceCtorEq, false_and, or_false, true_and] at hq3
            · subst hq2
              simp only [reduceCtorEq, false_and, or_false, true_and] at hq3
          | cons ht4 hd4 hrun4 =>
            rename_i q₄ v₄ w₄ ψ₄
            have hq4 := (detCounterexSFA_step_iff q₃ q₄ v₄).mp ⟨ψ₄, ht4, hd4⟩
            have hacc : q₄ = .acc ∧ (∃ i : Fin 3, v₃ i = true ∧ v₄ i = true) := by
              rcases hq1 with rfl | rfl
              · simp only [reduceCtorEq, false_and, or_false, false_or, true_and] at hq2
                rcases hq2 with rfl | rfl
                · simp only [reduceCtorEq, false_and, or_false, false_or, true_and] at hq3
                  obtain ⟨rfl, hv3⟩ := hq3
                  simp only [reduceCtorEq, false_and, or_false, false_or, true_and] at hq4
                  exact ⟨hq4.1, ⟨0, hv3, hq4.2⟩⟩
                · simp only [reduceCtorEq, false_and, or_false, false_or, true_and] at hq3
                  obtain ⟨rfl, hv3⟩ := hq3
                  simp only [reduceCtorEq, false_and, or_false, false_or, true_and] at hq4
                  exact ⟨hq4.1, ⟨1, hv3, hq4.2⟩⟩
              · simp only [reduceCtorEq, false_and, or_false, false_or, true_and] at hq2
                subst hq2
                simp only [reduceCtorEq, false_and, or_false, false_or, true_and] at hq3
                obtain ⟨rfl, hv3⟩ := hq3
                simp only [reduceCtorEq, false_and, false_or, true_and] at hq4
                exact ⟨hq4.1, ⟨2, hv3, hq4.2⟩⟩
            obtain ⟨rfl, hi⟩ := hacc
            cases hrun4 with
            | nil => exact ⟨v₁, v₂, v₃, v₄, rfl, hi⟩
            | cons ht5 hd5 _ =>
              have := (detCounterexSFA_step_iff .acc _ _).mp ⟨_, ht5, hd5⟩
              simp at this
  · rintro ⟨v₁, v₂, v₃, v₄, rfl, i, hv3, hv4⟩
    refine ⟨.acc, by simp [detCounterexSFA], ?_⟩
    fin_cases i
    · exact .cons (q₁ := .b) (ψ := .top) (by simp [detCounterexSFA]) (by simp)
        (.cons (q₁ := .l0) (ψ := .top) (by simp [detCounterexSFA]) (by simp)
          (.cons (q₁ := .r0) (ψ := propAtom3 0) (by simp [detCounterexSFA])
              (by simpa [propAtom3] using hv3)
            (.cons (q₁ := .acc) (ψ := propAtom3 0) (by simp [detCounterexSFA])
                (by simpa [propAtom3] using hv4)
              (.nil DetCEState.acc))))
    · exact .cons (q₁ := .b) (ψ := .top) (by simp [detCounterexSFA]) (by simp)
        (.cons (q₁ := .l1) (ψ := .top) (by simp [detCounterexSFA]) (by simp)
          (.cons (q₁ := .r1) (ψ := propAtom3 1) (by simp [detCounterexSFA])
              (by simpa [propAtom3] using hv3)
            (.cons (q₁ := .acc) (ψ := propAtom3 1) (by simp [detCounterexSFA])
                (by simpa [propAtom3] using hv4)
              (.nil DetCEState.acc))))
    · exact .cons (q₁ := .c) (ψ := .top) (by simp [detCounterexSFA]) (by simp)
        (.cons (q₁ := .l2) (ψ := .top) (by simp [detCounterexSFA]) (by simp)
          (.cons (q₁ := .r2) (ψ := propAtom3 2) (by simp [detCounterexSFA])
              (by simpa [propAtom3] using hv3)
            (.cons (q₁ := .acc) (ψ := propAtom3 2) (by simp [detCounterexSFA])
                (by simpa [propAtom3] using hv4)
              (.nil DetCEState.acc))))

/-- Helper: in any deterministic SFA (complete or incomplete), a word determines at most one
target state from a given starting state. -/
private theorem runFrom_unique_of_det {D P Q : Type*} {A : EffectiveBooleanAlgebra D P}
    {M : SFA A Q} (hDet : M.IsDeterministic) {q q₁ q₂ : Q} {w : List D}
    (h1 : M.RunFrom q w q₁) (h2 : M.RunFrom q w q₂) : q₁ = q₂ := by
  induction w generalizing q with
  | nil =>
    cases h1; cases h2; rfl
  | cons d rest ih =>
    cases h1 with
    | cons ht1 hd1 hr1 =>
      cases h2 with
      | cons ht2 hd2 hr2 =>
        have hteq := (SFA.isDeterministic_iff M).mp hDet ⟨q, _, _⟩ ht1 ⟨q, _, _⟩ ht2 rfl d hd1 hd2
        have hdst : _ = _ := congrArg Transition.dst hteq
        subst hdst
        exact ih hr1 hr2

/-- Table 1, Row 3 counterexample (`main.tex:449-450`): **every** deterministic SFA `M'` (over
any effective Boolean algebra on `Fin 3 → Bool`, in particular `propositionalAlgebra 3`) accepting
`detCounterexSFA.language` has maximum out-degree at least `7`, strictly exceeding
`2 ^ detCounterexSFA.maxOutDegree = 4`. -/
theorem det_outdegree_exceeds_two_pow_m {P' Q' : Type*} [Fintype Q'] [DecidableEq Q']
    {A' : EffectiveBooleanAlgebra (Fin 3 → Bool) P'} {M' : SFA A' Q'}
    (hDet : M'.IsDeterministic) (hLang : M'.language = detCounterexSFA.language) :
    7 ≤ M'.maxOutDegree ∧ 2 ^ detCounterexSFA.maxOutDegree < M'.maxOutDegree := by
  classical
  let v₀ : Fin 3 → Bool := fun _ ↦ false
  let NonZero := { u : Fin 3 → Bool // ∃ i : Fin 3, u i = true }
  have hcard : Fintype.card NonZero = 7 := by decide
  have hmem_self : ∀ u : NonZero, [v₀, v₀, u.1, u.1] ∈ M'.language := by
    intro u
    rw [hLang, mem_language_detCounterexSFA_iff]
    obtain ⟨i, hi⟩ := u.2
    exact ⟨v₀, v₀, u.1, u.1, rfl, i, hi, hi⟩
  -- Pick the unique state `q₂` reached from `M'.start` on `[v₀, v₀]`.
  let u0 : NonZero := ⟨fun _ ↦ true, ⟨0, rfl⟩⟩
  obtain ⟨qf0, _, hrun0⟩ := (SFA.mem_language_iff M' _).mp (hmem_self u0)
  cases hrun0 with
  | @cons _ q₁ _ _ _ ψ₁ ht1 hd1 hrun1 =>
    cases hrun1 with
    | @cons _ q₂ _ _ _ ψ₂ ht2 hd2 hrun2 =>
      have hpre : M'.RunFrom M'.start [v₀, v₀] q₂ := .cons ht1 hd1 (.cons ht2 hd2 (.nil q₂))
      -- For every nonzero valuation `u`, choose the transition out of `q₂` taken on `u`.
      have hex_tr : ∀ u : NonZero,
          ∃ t ∈ M'.outTransitions q₂, u.1 ∈ A'.denote t.pred ∧
            ∃ qf ∈ M'.accept, M'.RunFrom t.dst [u.1] qf := by
        intro u
        obtain ⟨qf, hqf, hrun⟩ := (SFA.mem_language_iff M' _).mp (hmem_self u)
        cases hrun with
        | @cons _ r₁ _ _ _ _ ha1 hda1 hr1 =>
          cases hr1 with
          | @cons _ r₂ _ _ _ _ hb1 hdb1 hr2 =>
            have hr2_eq : r₂ = q₂ :=
              runFrom_unique_of_det hDet (.cons ha1 hda1 (.cons hb1 hdb1 (.nil r₂))) hpre
            rw [hr2_eq] at hr2
            cases hr2 with
            | @cons _ r₃ _ _ _ ψc hc1 hdc1 hr3 =>
              refine ⟨⟨q₂, ψc, r₃⟩, (M'.mem_outTransitions q₂ _).mpr ⟨hc1, rfl⟩, hdc1, qf, hqf, hr3⟩
      choose f hf_mem hf_den hf_acc using hex_tr
      -- Prove `f : NonZero → Transition Q' P'` is injective.
      have hinj : Function.Injective f := by
        intro u₁ u₂ hfeq
        by_contra hne
        have hval_ne : u₁.1 ≠ u₂.1 := fun h ↦ hne (Subtype.ext h)
        have hdiff : ∃ i : Fin 3, u₁.1 i ≠ u₂.1 i := by
          by_contra hall
          push Not at hall
          exact hval_ne (funext hall)
        obtain ⟨i, hi⟩ := hdiff
        -- Helper: if `u.1 i = true` and `w.1 i = false` with `f u = f w`, derive `False`.
        have hcontra : ∀ (u w : NonZero), f u = f w → u.1 i = true → w.1 i = false → False := by
          intro u w hfw hui hwi
          let ei : Fin 3 → Bool := fun j ↦ decide (j = i)
          have hmem_ei : [v₀, v₀, u.1, ei] ∈ M'.language := by
            rw [hLang, mem_language_detCounterexSFA_iff]
            exact ⟨v₀, v₀, u.1, ei, rfl, i, hui, by simp [ei]⟩
          obtain ⟨qf, hqf, hrun⟩ := (SFA.mem_language_iff M' _).mp hmem_ei
          cases hrun with
          | @cons _ s₁ _ _ _ _ ha1 hda1 hr1 =>
            cases hr1 with
            | @cons _ s₂ _ _ _ _ hb1 hdb1 hr2 =>
              have hs2 : s₂ = q₂ :=
                runFrom_unique_of_det hDet (.cons ha1 hda1 (.cons hb1 hdb1 (.nil s₂))) hpre
              rw [hs2] at hr2
              cases hr2 with
              | @cons _ s₃ _ _ _ _ hc1 hdc1 hr3 =>
                have hfu_tr := (M'.mem_outTransitions q₂ (f u)).mp (hf_mem u)
                have hrun_u : M'.RunFrom q₂ [u.1] (f u).dst := by
                  rcases hfu_tr with ⟨ht, hsrc⟩
                  refine .cons (ψ := (f u).pred) ?_ (hf_den u) (.nil _)
                  cases h : f u
                  simp only [h] at ht hsrc ⊢
                  subst hsrc
                  exact ht
                have hs3 : s₃ = (f u).dst :=
                  runFrom_unique_of_det hDet (.cons hc1 hdc1 (.nil s₃)) hrun_u
                subst hs3
                -- Transfer the `ei` suffix to `w` via `f w = f u`.
                have hfw_tr := (M'.mem_outTransitions q₂ (f w)).mp (hf_mem w)
                have hrun_w : M'.RunFrom M'.start [v₀, v₀, w.1, ei] qf := by
                  have htw : ⟨q₂, (f w).pred, (f u).dst⟩ ∈ M'.transitions := by
                    rw [hfw]
                    rcases hfw_tr with ⟨ht, hsrc⟩
                    cases h : f w
                    simp only [h] at ht hsrc ⊢
                    subst hsrc
                    exact ht
                  exact .cons ht1 hd1 (.cons ht2 hd2 (.cons htw (hf_den w) hr3))
                have hmem_w : [v₀, v₀, w.1, ei] ∈ M'.language :=
                  (SFA.mem_language_iff M' _).mpr ⟨qf, hqf, hrun_w⟩
                rw [hLang, mem_language_detCounterexSFA_iff] at hmem_w
                obtain ⟨_, _, a₃, a₄, heq, j, hwj, heij⟩ := hmem_w
                simp only [List.cons.injEq, and_true] at heq
                obtain ⟨_, _, hw3, hei4⟩ := heq
                rw [← hw3] at hwj
                rw [← hei4] at heij
                have hji : j = i := by simpa [ei] using heij
                subst hji
                rw [hwi] at hwj
                cases hwj
        cases h1 : u₁.1 i <;> cases h2 : u₂.1 i
        · exact hi (h1.trans h2.symm)
        · exact hcontra u₂ u₁ hfeq.symm h2 h1
        · exact hcontra u₁ u₂ hfeq h1 h2
        · exact hi (h1.trans h2.symm)
      have h7 : 7 ≤ M'.outDegree q₂ := by
        rw [SFA.outDegree_eq, ← hcard]
        calc Fintype.card NonZero
            = (Finset.univ : Finset NonZero).card := rfl
          _ = ((Finset.univ : Finset NonZero).image f).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (M'.outTransitions q₂).card := by
              refine Finset.card_le_card (fun t ht ↦ ?_)
              obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht
              exact hf_mem u
      have hge : 7 ≤ M'.maxOutDegree := le_trans h7 (M'.outDegree_le_maxOutDegree q₂)
      refine ⟨hge, ?_⟩
      rw [detCounterexSFA_size.2.1]
      omega

end Papers.arxiv_2011_05389
