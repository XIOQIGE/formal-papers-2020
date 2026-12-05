module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bichler, Michael Morak, Stefan
   Woltran, "selp: A Single-Shot Epistemic Logic Program Solver", arXiv:2001.01089,
   https://arxiv.org/abs/2001.01089. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_01089.ReductionForward

/-!
# Correctness of the Single-Shot ELP-to-ASP Reduction (Theorem 6)

This module proves Theorem 6 (Section 3.1, lines 863–942) of Bichler, Morak, and Woltran
(`arXiv:2001.01089`), together with the world-view projection characterization (Section 3.3,
lines 1171–1184) and a verified single-atom formalization note on the literal reduction.

## Formalization Note (Section 3.1, `Π'_{check_2}`, lines 788–789)

In `main.tex` lines 788–789, `Π'_{check_2}` includes the unconditional fact `v_ℓ(a, η)` for every
`not ℓ ∈ elit(Π)`. When `|A| = 1` (e.g., `A = {p}`, `R = {p ←, ⊥ ← not p}`, satisfying all
standing assumptions including no duplicate atoms per rule), this unconditional fact forces
`v_p(p, 0)` into every model even when `g(p, 1)` is false, triggering the constraint for `p ←` and
eliminating all answer sets even though `Π` has the candidate world view `({ }, {{p}})`.

We establish all three results under standard Lean axioms:
1. `theorem1_literal_counterexample`: public compiling counterexample to the literal reduction for
   `|A| = 1`.
2. `theorem1_literal`: sharp Theorem 6 for the verbatim literal reduction `reduceLiteral` whenever
   `2 ≤ n ∨ P.elits = ∅`.
3. `theorem1_repaired`: unrestricted Theorem 6 for the repaired reduction `reduceRepaired`
   (conditioning `v_ℓ(a, η) ← g(ℓ, 1)` and scoping per-rule `B_val`) for all `n : ℕ`.

## Main results

* `theorem1_repaired`: unrestricted Theorem 6
  (`P.IsConsistent ↔ (reduceRepaired e P).groundRed.answerSets.Nonempty`).
* `theorem1_literal`: sharp Theorem 6 for `reduceLiteral` when `2 ≤ n ∨ P.elits = ∅`.
* `repaired_worldView_projection_iff`: exact characterization of `(g, v_{check_1})` projections of
  answer sets of `reduceRepaired e P` as pairs `(Φ, M₁)` with `M₁` in the candidate world view for
  `Φ` (Section 3.3, lines 1171–1184).
* `theorem1_literal_counterexample`: concrete 1-atom ELP refuting the unconditioned `|A| = 1` case.
* `ex2ELP_reduction_witness`: concrete 2-atom witness on Example 4.
-/

public section

namespace Papers.arxiv_2001_01089

open Cslib.Logic.PL

universe u

section Correctness

variable {A : Type u} [DecidableEq A] {n : ℕ}

omit [DecidableEq A] in
private theorem mk_eq_gLeq_c (b₁ b₂ : Bool) :
    (⟨.leq, [.bit b₁, .bit b₂]⟩ : RedGroundAtom A) = gLeq b₁ b₂ :=
  (eq_gLeq_iff _ _ _).2 ⟨rfl, rfl⟩

omit [DecidableEq A] in
private theorem mk_eq_gOr_c (b₁ b₂ b₃ : Bool) :
    (⟨.or, [.bit b₁, .bit b₂, .bit b₃]⟩ : RedGroundAtom A) = gOr b₁ b₂ b₃ :=
  (eq_gOr_iff _ _ _ _).2 ⟨rfl, rfl⟩

omit [DecidableEq A] in
private theorem mk_eq_gGuess_c (l : Literal A) (b : Bool) :
    (⟨.g, [.lit l, .bit b]⟩ : RedGroundAtom A) = gGuess l b :=
  (eq_gGuess_iff _ _ _).2 ⟨rfl, rfl⟩

omit [DecidableEq A] in
private theorem mk_eq_gVal_c (ctx : RedCtx A) (a : A) (b : Bool) :
    (⟨.v ctx, [.atom a, .bit b]⟩ : RedGroundAtom A) = gVal ctx a b :=
  (eq_gVal_iff _ _ _ _).2 ⟨rfl, rfl⟩

omit [DecidableEq A] in
private theorem pred_contra_c {g₁ g₂ : RedGroundAtom A} (h : g₁ = g₂)
    (hne : g₁.pred ≠ g₂.pred) : False :=
  hne (congrArg GroundAtom.pred h)

/-- Structural classification of every non-ground head atom `na ∈ r.head` appearing in
`redProg isRepaired e P`. -/
private theorem head_atom_cases_of_mem_redProg {isRepaired : Bool} {e : Fin n ≃ A} {P : ELP A}
    {r : RedNGRule A} {na : RedNGAtom A}
    (hr : r ∈ (redProg isRepaired e P).rules) (hna : na ∈ r.head) :
    (r ∈ factsRules e P ∧ r = ngFact na) ∨
    (r = ⟨[ngGuess (.var .litArg) (bitTerm true), ngGuess (.var .litArg) (bitTerm false)],
          [ngElit (.var .litArg)], []⟩ ∧
      (na = ngGuess (.var .litArg) (bitTerm true) ∨
       na = ngGuess (.var .litArg) (bitTerm false))) ∨
    (r = ⟨hValHead .check1, [ngAtom (.var .atomArg)], []⟩ ∧
      (na = ngVal .check1 (.var .atomArg) (bitTerm true) ∨
       na = ngVal .check1 (.var .atomArg) (bitTerm false))) ∨
    (∃ el ∈ P.elits, na.pred = .v (.check2 el)) ∨
    (r ∈ (if isRepaired then check3RulesRepaired e P else check3RulesLiteral e P) ∧
      (na.pred = .v .check3 ∨ na.pred = .sat)) := by
  rcases (mem_redProg_rules_iff isRepaired e P r).1 hr with hrf | hrg | hr1 | hr2 | hr3
  · left
    refine ⟨hrf, ?_⟩
    rw [mem_factsRules_iff] at hrf
    rcases hrf with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [ngFact_head, List.mem_singleton] at hna; subst hna; rfl)
  · right; left
    obtain rfl := (mem_guessRules_iff r).1 hrg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hna
    exact ⟨rfl, hna⟩
  · right; right; left
    have h1 : r = ⟨hValHead .check1, [ngAtom (.var .atomArg)], []⟩ := by
      cases isRepaired
      · simp only [Bool.false_eq_true, ↓reduceIte, mem_check1RulesLiteral_iff] at hr1
        rcases hr1 with rfl | ⟨_, _, rfl⟩ | rfl
        · rfl
        · simp at hna
        · simp at hna
      · simp only [↓reduceIte, mem_check1RulesRepaired_iff] at hr1
        rcases hr1 with rfl | ⟨_, _, rfl⟩ | rfl
        · rfl
        · simp at hna
        · simp at hna
    subst h1
    exact ⟨rfl, (mem_hValHead_iff .check1 na).1 hna⟩
  · right; right; right; left
    cases isRepaired
    · simp only [Bool.false_eq_true, ↓reduceIte, mem_check2RulesLiteral_iff] at hr2
      rcases hr2 with ⟨el, helMem, rfl | rfl | ⟨_, _, rfl⟩ | rfl⟩
      · rcases (mem_hValHead_iff (.check2 el) na).1 hna with rfl | rfl <;>
          exact ⟨el, (mem_distinctElits_iff P el).1 helMem, by simp⟩
      · simp only [ngFact_head, List.mem_singleton] at hna
        subst hna; exact ⟨el, (mem_distinctElits_iff P el).1 helMem, by simp⟩
      · simp at hna
      · simp at hna
    · simp only [↓reduceIte, mem_check2RulesRepaired_iff] at hr2
      rcases hr2 with ⟨el, helMem, rfl | rfl | ⟨_, _, rfl⟩ | rfl⟩
      · rcases (mem_hValHead_iff (.check2 el) na).1 hna with rfl | rfl <;>
          exact ⟨el, (mem_distinctElits_iff P el).1 helMem, by simp⟩
      · simp only [List.mem_singleton] at hna
        subst hna; exact ⟨el, (mem_distinctElits_iff P el).1 helMem, by simp⟩
      · simp at hna
      · simp at hna
  · right; right; right; right
    refine ⟨hr3, ?_⟩
    cases isRepaired
    · simp only [Bool.false_eq_true, ↓reduceIte, mem_check3RulesLiteral_iff] at hr3
      rcases hr3 with rfl | rfl | rfl | rfl | ⟨_, _, rfl⟩ | rfl | rfl
      · rcases (mem_hValHead_iff .check3 na).1 hna with rfl | rfl <;> exact Or.inl (by simp)
      · simp only [List.mem_singleton] at hna; subst hna; exact Or.inl (by simp)
      · simp only [List.mem_singleton] at hna; subst hna; exact Or.inl (by simp)
      · simp at hna
      · simp only [List.mem_singleton] at hna; subst hna; exact Or.inr (by simp)
      · simp only [List.mem_singleton] at hna; subst hna; exact Or.inr (by simp)
      · simp only [List.mem_singleton] at hna; subst hna; exact Or.inr (by simp)
    · simp only [↓reduceIte, mem_check3RulesRepaired_iff] at hr3
      rcases hr3 with rfl | rfl | rfl | rfl | ⟨_, _, rfl⟩ | rfl | rfl
      · rcases (mem_hValHead_iff .check3 na).1 hna with rfl | rfl <;> exact Or.inl (by simp)
      · simp only [List.mem_singleton] at hna; subst hna; exact Or.inl (by simp)
      · simp only [List.mem_singleton] at hna; subst hna; exact Or.inl (by simp)
      · simp at hna
      · simp only [List.mem_singleton] at hna; subst hna; exact Or.inr (by simp)
      · simp only [List.mem_singleton] at hna; subst hna; exact Or.inr (by simp)
      · simp only [List.mem_singleton] at hna; subst hna; exact Or.inr (by simp)

/-- Backward direction of Theorem 6 (unified for both `reduceRepaired` and `reduceLiteral`):
any answer set `M` of `redProg isRepaired e P` extracts a guess `Φ ⊆ P.elits` giving rise to a
candidate world view of `P`, together with an answer set `M₁ ∈ AS(P^Φ)` encoded in `v_{check_1}`. -/
private theorem extract_worldView_of_isAnswerSet {isRepaired : Bool} {e : Fin n ≃ A} {P : ELP A}
    {M : Set (RedGroundAtom A)} (hMas : (redProg isRepaired e P).groundRed.IsAnswerSet M) :
    let Φ : Set (EpistemicLit A) := { el ∈ P.elits | gGuess el.lit true ∈ M }
    let M₁ : Set A := { a | gVal .check1 a true ∈ M }
    P.IsCandidateWorldView Φ (P.epistemicReduct Φ).answerSets ∧
      M₁ ∈ (P.epistemicReduct Φ).answerSets ∧
      (∀ el ∈ P.elits, ∀ b : Bool, gGuess el.lit b ∈ M ↔ (b = true ↔ el ∈ Φ)) ∧
      (∀ a : A, ∀ b : Bool, gVal .check1 a b ∈ M ↔ (b = true ↔ a ∈ M₁)) := by
  classical
  have hMmod := ((AspProgram.isAnswerSet_iff ..).1 hMas).1
  have hMmin := ((AspProgram.isAnswerSet_iff_eq_of_subset ..).1 hMas).2
  have hMgl := AspProgram.mem_glReduct_models_self hMmod
  have hfacts : factsSet P ⊆ M := factsSet_subset_of_glReduct_model hMgl
  obtain ⟨hgChoice, hv1Choice, hv2Choice, hv2Fact, _⟩ := mem_head_choices_of_glReduct_model hMgl
  have hMrule : ∀ r ∈ (redProg isRepaired e P).rules, ∀ θ gr,
      r.groundWith RedDom.ofBit RedDom.asBit θ = some gr →
      (∀ a ∈ gr.posBody, a ∈ M) → (∀ a ∈ gr.negBody, a ∉ M) → ∃ a ∈ gr.head, a ∈ M :=
    fun r hr θ gr hgr ↦
      (AspRule.isModel_iff ..).1 ((RedNGProgram.mem_groundRed_models_iff ..).1 hMmod r hr θ gr hgr)
  -- Helper: any rule in `factsRules e P` has head predicate in `{atom, elit, leq, or}`.
  have hFactsPred : ∀ r ∈ factsRules e P, ∀ na ∈ r.head,
      na.pred = .atom ∨ na.pred = .elit ∨ na.pred = .leq ∨ na.pred = .or := by
    intro r hrf na hna
    rw [mem_factsRules_iff] at hrf
    rcases hrf with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [ngFact_head, List.mem_singleton] at hna; subst hna)
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inr (Or.inl (by simp)))
    · exact Or.inr (Or.inr (Or.inl (by simp)))
    · exact Or.inr (Or.inr (Or.inl (by simp)))
    · exact Or.inr (Or.inr (Or.inr (by simp)))
    · exact Or.inr (Or.inr (Or.inr (by simp)))
    · exact Or.inr (Or.inr (Or.inr (by simp)))
    · exact Or.inr (Or.inr (Or.inr (by simp)))
  -- Step 1: `gSat ∈ M` (from `⊥ ← ¬sat`).
  have hSatM : gSat ∈ M := by
    by_contra hnot
    have hr : (⟨[], [], [ngSat]⟩ : RedNGRule A) ∈ (redProg isRepaired e P).rules := by
      apply (mem_redProg_rules_iff isRepaired e P _).2
      right; right; right; right
      cases isRepaired
      · exact (mem_check3RulesLiteral_iff e P _).2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact (mem_check3RulesRepaired_iff e P _).2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have hgr : (⟨[], [], [ngSat]⟩ : RedNGRule A).groundWith RedDom.ofBit RedDom.asBit
        (fun _ ↦ .bit false) = some ⟨[], [], [gSat]⟩ := by
      rw [NGRule.groundWith_eq_some_iff]; simp
    have hres := hMrule _ hr _ _ hgr (by simp) (by
      intro a ha; simp only [List.mem_singleton] at ha; subst ha; exact hnot)
    simp at hres
  -- Helper: removing an atom `x` that is never the sole head witness in `(Π')^M` proves `x ∉ M`.
  have hDropImpossible : ∀ x : RedGroundAtom A,
      (∀ r ∈ (redProg isRepaired e P).rules, ∀ θ gr,
        r.groundWith RedDom.ofBit RedDom.asBit θ = some gr →
        (∀ a ∈ gr.negBody, a ∉ M) → (∀ a ∈ gr.posBody, a ∈ M \ {x}) →
        ∃ a ∈ gr.head, a ∈ M \ {x}) → x ∉ M := by
    intro x hdrop hxM
    have hsubMod : M \ {x} ∈ ((redProg isRepaired e P).groundRed.glReduct M).models :=
      (RedNGProgram.mem_groundRed_glReduct_models_iff ..).2 hdrop
    have hEq : M \ {x} = M := hMmin (M \ {x}) Set.sdiff_subset hsubMod
    have hmem : x ∈ M \ {x} := by rwa [hEq]
    exact hmem.2 rfl
  -- Step 2: No stray `atom`/`elit`/`leq`/`or` atoms outside `factsSet P` lie in `M`.
  have hNoStrayFact : ∀ x : RedGroundAtom A,
      (x.pred = .atom ∨ x.pred = .elit ∨ x.pred = .leq ∨ x.pred = .or) →
      x ∉ factsSet P → x ∉ M := by
    intro x hpred hxNot
    apply hDropImpossible x
    intro r hr θ gr hgr hneg hpos
    obtain ⟨a, ha, haM⟩ := hMrule r hr θ gr hgr (fun y hy ↦ (hpos y hy).1) hneg
    refine ⟨a, ha, haM, ?_⟩
    rintro rfl
    rw [NGRule.groundWith_eq_some_iff] at hgr
    obtain ⟨na, hna, hnaEval⟩ := (NGRule.list_mapM_eval_eq_some_all_mem hgr.1 a).1 ha
    have hnaPred : a.pred = na.pred := ((NGAtom.eval_eq_some_iff ..).1 hnaEval).1
    rcases head_atom_cases_of_mem_redProg hr hna with
      ⟨hrf, _⟩ | ⟨_, hnaG | hnaG⟩ | ⟨_, hnaV | hnaV⟩ | ⟨_, _, hnaV⟩ | ⟨_, hnaC3 | hnaC3⟩
    · rw [mem_factsRules_iff] at hrf
      rcases hrf with ⟨i, rfl⟩ | ⟨el, hel, rfl⟩ |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [ngFact_head, List.mem_singleton] at hna; subst hna)
      · exact hxNot (Option.some.inj (hnaEval.symm.trans (eval_ngAtom_const θ (e i))) ▸
          (mem_factsSet_iff P _).2 (Or.inl ⟨e i, rfl⟩))
      · exact hxNot (Option.some.inj (hnaEval.symm.trans (eval_ngElit_const θ el.lit)) ▸
          (mem_factsSet_iff P _).2 (Or.inr (Or.inl ⟨el, (mem_distinctElits_iff P el).1 hel, rfl⟩)))
      · exact hxNot (Option.some.inj (hnaEval.symm.trans
          (eval_ngLeq_bit (eval_bitTerm θ false) (eval_bitTerm θ false))) ▸
          (mem_factsSet_iff P _).2 (Or.inr (Or.inr (Or.inl ⟨false, false, rfl, rfl⟩))))
      · exact hxNot (Option.some.inj (hnaEval.symm.trans
          (eval_ngLeq_bit (eval_bitTerm θ false) (eval_bitTerm θ true))) ▸
          (mem_factsSet_iff P _).2 (Or.inr (Or.inr (Or.inl ⟨false, true, rfl, rfl⟩))))
      · exact hxNot (Option.some.inj (hnaEval.symm.trans
          (eval_ngLeq_bit (eval_bitTerm θ true) (eval_bitTerm θ true))) ▸
          (mem_factsSet_iff P _).2 (Or.inr (Or.inr (Or.inl ⟨true, true, rfl, rfl⟩))))
      · exact hxNot (Option.some.inj (hnaEval.symm.trans
          (eval_ngOr_bit (eval_bitTerm θ false) (eval_bitTerm θ false) (eval_bitTerm θ false))) ▸
          (mem_factsSet_iff P _).2 (Or.inr (Or.inr (Or.inr ⟨false, false, false, rfl, rfl⟩))))
      · exact hxNot (Option.some.inj (hnaEval.symm.trans
          (eval_ngOr_bit (eval_bitTerm θ false) (eval_bitTerm θ true) (eval_bitTerm θ true))) ▸
          (mem_factsSet_iff P _).2 (Or.inr (Or.inr (Or.inr ⟨false, true, true, rfl, rfl⟩))))
      · exact hxNot (Option.some.inj (hnaEval.symm.trans
          (eval_ngOr_bit (eval_bitTerm θ true) (eval_bitTerm θ false) (eval_bitTerm θ true))) ▸
          (mem_factsSet_iff P _).2 (Or.inr (Or.inr (Or.inr ⟨true, false, true, rfl, rfl⟩))))
      · exact hxNot (Option.some.inj (hnaEval.symm.trans
          (eval_ngOr_bit (eval_bitTerm θ true) (eval_bitTerm θ true) (eval_bitTerm θ true))) ▸
          (mem_factsSet_iff P _).2 (Or.inr (Or.inr (Or.inr ⟨true, true, true, rfl, rfl⟩))))
    · subst hnaG; rw [hnaPred] at hpred; simp at hpred
    · subst hnaG; rw [hnaPred] at hpred; simp at hpred
    · subst hnaV; rw [hnaPred] at hpred; simp at hpred
    · subst hnaV; rw [hnaPred] at hpred; simp at hpred
    · rw [hnaV] at hnaPred; rw [hnaPred] at hpred; simp at hpred
    · rw [hnaC3] at hnaPred; rw [hnaPred] at hpred; simp at hpred
    · rw [hnaC3] at hnaPred; rw [hnaPred] at hpred; simp at hpred
  -- Helper: any rule whose head evaluates to `g` with pred `.g` MUST be `guessRules`.
  have hOnlyGuessPred : ∀ r ∈ (redProg isRepaired e P).rules, ∀ na ∈ r.head,
      na.pred = .g →
      r = ⟨[ngGuess (.var .litArg) (bitTerm true), ngGuess (.var .litArg) (bitTerm false)],
           [ngElit (.var .litArg)], []⟩ ∧
      (na = ngGuess (.var .litArg) (bitTerm true) ∨
       na = ngGuess (.var .litArg) (bitTerm false)) := by
    intro r hr na hna hpred
    rcases head_atom_cases_of_mem_redProg hr hna with
      ⟨hrf, _⟩ | hG | ⟨_, hnaV | hnaV⟩ | ⟨_, _, hnaV⟩ | ⟨_, hnaC3 | hnaC3⟩
    · exfalso
      rcases hFactsPred r hrf na hna with h | h | h | h <;> (rw [h] at hpred; cases hpred)
    · exact hG
    · subst hnaV; simp at hpred
    · subst hnaV; simp at hpred
    · rw [hnaV] at hpred; cases hpred
    · rw [hnaC3] at hpred; cases hpred
    · rw [hnaC3] at hpred; cases hpred
  -- Step 3: Exact `g` uniqueness — no non-bit `g(ℓ, d)` and not both `g(ℓ, 1), g(ℓ, 0)` in `M`.
  have hGuessUnique : ∀ el ∈ P.elits, ∀ d,
      (⟨.g, [.lit el.lit, d]⟩ : RedGroundAtom A) ∈ M →
      (d = .bit true ∨ d = .bit false) ∧
      ¬ (gGuess el.lit true ∈ M ∧ gGuess el.lit false ∈ M) := by
    intro el hel d hdM
    constructor
    · by_contra hnotBit
      push Not at hnotBit
      apply hDropImpossible ⟨.g, [.lit el.lit, d]⟩ _ hdM
      intro r hr θ gr hgr hneg hpos
      obtain ⟨a, ha, haM⟩ := hMrule r hr θ gr hgr (fun y hy ↦ (hpos y hy).1) hneg
      refine ⟨a, ha, haM, ?_⟩
      rintro rfl
      rw [NGRule.groundWith_eq_some_iff] at hgr
      obtain ⟨na, hna, hnaEval⟩ := (NGRule.list_mapM_eval_eq_some_all_mem hgr.1 _).1 ha
      have hnaPred : na.pred = .g := ((NGAtom.eval_eq_some_iff ..).1 hnaEval).1.symm
      obtain ⟨_, rfl | rfl⟩ := hOnlyGuessPred r hr na hna hnaPred
      · have hev := eval_ngGuess_of_eval (NGTerm.eval_var RedDom.ofBit RedDom.asBit θ .litArg)
          (eval_bitTerm θ true)
        have hArgs := congrArg GroundAtom.args (Option.some.inj (hnaEval.symm.trans hev))
        simp only [List.cons.injEq] at hArgs
        exact hnotBit.1 hArgs.2.1
      · have hev := eval_ngGuess_of_eval (NGTerm.eval_var RedDom.ofBit RedDom.asBit θ .litArg)
          (eval_bitTerm θ false)
        have hArgs := congrArg GroundAtom.args (Option.some.inj (hnaEval.symm.trans hev))
        simp only [List.cons.injEq] at hArgs
        exact hnotBit.2 hArgs.2.1
    · rintro ⟨hT, hF⟩
      apply hDropImpossible (gGuess el.lit false) _ hF
      intro r hr θ gr hgr hneg hpos
      obtain ⟨a, ha, haM⟩ := hMrule r hr θ gr hgr (fun y hy ↦ (hpos y hy).1) hneg
      by_cases hax : a = gGuess el.lit false
      · subst hax
        rw [NGRule.groundWith_eq_some_iff] at hgr
        obtain ⟨na, hna, hnaEval⟩ := (NGRule.list_mapM_eval_eq_some_all_mem hgr.1 _).1 ha
        have hnaPred : na.pred = .g := by
          have := ((NGAtom.eval_eq_some_iff ..).1 hnaEval).1.symm
          simpa using this
        obtain ⟨hrEq, hnaG⟩ := hOnlyGuessPred r hr na hna hnaPred
        subst hrEq
        have hθl : θ .litArg = .lit el.lit := by
          rcases hnaG with rfl | rfl
          · have hev := eval_ngGuess_of_eval (NGTerm.eval_var RedDom.ofBit RedDom.asBit θ .litArg)
              (eval_bitTerm θ true)
            have hArgs := congrArg GroundAtom.args (Option.some.inj (hnaEval.symm.trans hev))
            simp only [gGuess_args, List.cons.injEq] at hArgs
            cases hArgs.2.1
          · have hev := eval_ngGuess_of_eval (NGTerm.eval_var RedDom.ofBit RedDom.asBit θ .litArg)
              (eval_bitTerm θ false)
            have hArgs := congrArg GroundAtom.args (Option.some.inj (hnaEval.symm.trans hev))
            simp only [gGuess_args, List.cons.injEq] at hArgs
            exact hArgs.1.symm
        have hh1 := eval_ngGuess_lit_bit (t₁ := .var .litArg) (l := el.lit) (by simp [hθl])
          (eval_bitTerm θ true)
        have hh2 := eval_ngGuess_lit_bit (t₁ := .var .litArg) (l := el.lit) (by simp [hθl])
          (eval_bitTerm θ false)
        have hhEq : gr.head = [gGuess el.lit true, gGuess el.lit false] := by
          simpa [hh1, hh2] using hgr.1.symm
        refine ⟨gGuess el.lit true, by simp [hhEq], hT, fun h ↦ ?_⟩
        have hArgs := congrArg GroundAtom.args h
        simp only [gGuess_args, List.cons.injEq, RedDom.bit.injEq] at hArgs
        cases hArgs.2.1
      · exact ⟨a, ha, haM, hax⟩
  -- Step 4: `v_check1` is single-valued (not both `true` and `false` in `M`).
  have hV1excl : ∀ a : A, ¬ (gVal .check1 a true ∈ M ∧ gVal .check1 a false ∈ M) := by
    intro a ⟨hT, hF⟩
    apply hDropImpossible (gVal .check1 a false) _ hF
    intro r hr θ gr hgr hneg hpos
    obtain ⟨x, hx, hxM⟩ := hMrule r hr θ gr hgr (fun y hy ↦ (hpos y hy).1) hneg
    by_cases hxeq : x = gVal .check1 a false
    · subst hxeq
      rw [NGRule.groundWith_eq_some_iff] at hgr
      obtain ⟨na, hna, hnaEval⟩ := (NGRule.list_mapM_eval_eq_some_all_mem hgr.1 _).1 hx
      have hnaPred : na.pred = .v .check1 := by
        have := ((NGAtom.eval_eq_some_iff ..).1 hnaEval).1.symm
        simpa using this
      have hV1rule : r = ⟨hValHead .check1, [ngAtom (.var .atomArg)], []⟩ ∧
          (na = ngVal .check1 (.var .atomArg) (bitTerm true) ∨
           na = ngVal .check1 (.var .atomArg) (bitTerm false)) := by
        rcases head_atom_cases_of_mem_redProg hr hna with
          ⟨hrf, _⟩ | ⟨_, hnaG | hnaG⟩ | hV1 | ⟨_, _, hnaV⟩ | ⟨_, hnaC3 | hnaC3⟩
        · exfalso
          rcases hFactsPred r hrf na hna with h | h | h | h <;>
            (rw [h] at hnaPred; cases hnaPred)
        · subst hnaG; simp at hnaPred
        · subst hnaG; simp at hnaPred
        · exact hV1
        · rw [hnaV] at hnaPred; cases hnaPred
        · rw [hnaC3] at hnaPred; cases hnaPred
        · rw [hnaC3] at hnaPred; cases hnaPred
      obtain ⟨hrEq, hnaV⟩ := hV1rule
      subst hrEq
      have hθa : θ .atomArg = .atom a := by
        rcases hnaV with rfl | rfl
        · have hev := eval_ngVal_of_eval (ctx := .check1)
            (NGTerm.eval_var RedDom.ofBit RedDom.asBit θ .atomArg) (eval_bitTerm θ true)
          have hArgs := congrArg GroundAtom.args (Option.some.inj (hnaEval.symm.trans hev))
          simp only [gVal_args, List.cons.injEq] at hArgs
          cases hArgs.2.1
        · have hev := eval_ngVal_of_eval (ctx := .check1)
            (NGTerm.eval_var RedDom.ofBit RedDom.asBit θ .atomArg) (eval_bitTerm θ false)
          have hArgs := congrArg GroundAtom.args (Option.some.inj (hnaEval.symm.trans hev))
          simp only [gVal_args, List.cons.injEq] at hArgs
          exact hArgs.1.symm
      have hhEq : gr.head = [gVal .check1 a true, gVal .check1 a false] :=
        Option.some.inj (hgr.1.symm.trans (mapM_eval_hValHead_atom .check1 hθa))
      refine ⟨gVal .check1 a true, by simp [hhEq], hT, fun h ↦ ?_⟩
      have hArgs := congrArg GroundAtom.args h
      simp only [gVal_args, List.cons.injEq, RedDom.bit.injEq] at hArgs
      cases hArgs.2.1
    · exact ⟨x, hx, hxM, hxeq⟩
  -- Step 5: Assemble `HasBaseTables P Φ M`.
  let Φ : Set (EpistemicLit A) := { el ∈ P.elits | gGuess el.lit true ∈ M }
  let Φb : EpistemicLit A → Bool := fun el ↦ decide (el ∈ Φ)
  have hΦb : ∀ el, Φb el = true ↔ el ∈ Φ := fun el ↦ by simp [Φb]
  have hBaseM : HasBaseTables P Φ M := by
    refine ⟨?_, ?_, ?_⟩
    · intro d₁ d₂
      constructor
      · intro hM
        have hF : (⟨.leq, [d₁, d₂]⟩ : RedGroundAtom A) ∈ factsSet P := by
          by_contra hnot; exact hNoStrayFact _ (Or.inr (Or.inr (Or.inl rfl))) hnot hM
        rcases (mem_factsSet_iff P _).1 hF with
          ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨b₁, b₂, hle, h⟩ | ⟨_, _, _, _, h⟩
        · exact (pred_contra_c h (by simp)).elim
        · exact (pred_contra_c h (by simp)).elim
        · rw [eq_gLeq_iff] at h
          simp only [List.cons.injEq, and_true, true_and] at h
          exact ⟨b₁, b₂, h.1, h.2, hle⟩
        · exact (pred_contra_c h (by simp)).elim
      · rintro ⟨b₁, b₂, rfl, rfl, hle⟩
        rw [mk_eq_gLeq_c]
        exact hfacts ((mem_factsSet_iff P _).2 (Or.inr (Or.inr (Or.inl ⟨b₁, b₂, hle, rfl⟩))))
    · intro d₁ d₂ d₃
      constructor
      · intro hM
        have hF : (⟨.or, [d₁, d₂, d₃]⟩ : RedGroundAtom A) ∈ factsSet P := by
          by_contra hnot; exact hNoStrayFact _ (Or.inr (Or.inr (Or.inr rfl))) hnot hM
        rcases (mem_factsSet_iff P _).1 hF with
          ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨b₁, b₂, b₃, hor, h⟩
        · exact (pred_contra_c h (by simp)).elim
        · exact (pred_contra_c h (by simp)).elim
        · exact (pred_contra_c h (by simp)).elim
        · rw [eq_gOr_iff] at h
          simp only [List.cons.injEq, and_true, true_and] at h
          exact ⟨b₁, b₂, b₃, h.1, h.2.1, h.2.2, hor⟩
      · rintro ⟨b₁, b₂, b₃, rfl, rfl, rfl, hor⟩
        rw [mk_eq_gOr_c]
        exact hfacts ((mem_factsSet_iff P _).2 (Or.inr (Or.inr (Or.inr ⟨b₁, b₂, b₃, hor, rfl⟩))))
    · intro el hel d
      constructor
      · intro hdM
        obtain ⟨hbit, hexcl⟩ := hGuessUnique el hel d hdM
        rcases hbit with rfl | rfl
        · refine ⟨true, rfl, ?_⟩
          simp only [true_iff, Φ, Set.mem_ofPred_eq]
          exact ⟨hel, by rwa [← mk_eq_gGuess_c]⟩
        · refine ⟨false, rfl, ?_⟩
          simp only [Bool.false_eq_true, false_iff, Φ, Set.mem_ofPred_eq, not_and]
          intro _ hT; exact hexcl ⟨hT, by rwa [← mk_eq_gGuess_c]⟩
      · rintro ⟨b, rfl, hb⟩
        rw [mk_eq_gGuess_c]
        cases b
        · have hnotT : gGuess el.lit true ∉ M := fun hT ↦ by
            have := hb.2 ⟨hel, hT⟩; cases this
          exact (hgChoice el hel).resolve_left hnotT
        · exact (hb.1 rfl).2
  -- Step 6: Answer-set extraction from any context (`check1` or `check2 el` with `el ∈ Φ`).
  have hCtxIsAS : ∀ (ctx : RedCtx A) (X : A → Bool),
      (∀ a, gVal ctx a (X a) ∈ M) →
      (ctx = .check1 ∨ ∃ el ∈ Φ, ctx = .check2 el) →
      (P.epistemicReduct Φ).IsAnswerSet {a | X a = true} := by
    intro ctx X hVctx hctxKind
    rw [FlpProgram.isAnswerSet_iff, ELP.mem_epistemicReduct_models_iff]
    constructor
    · intro r hr
      by_contra hnotMod
      obtain ⟨idx, hidxLt, hrEq⟩ := List.mem_iff_getElem.1 hr
      have hidx : P.rules[idx]? = some r := by rw [List.getElem?_eq_getElem hidxLt, hrEq]
      have hmemZip : (r, idx) ∈ P.rules.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?]; simp [hidx]
      have hfin : false = true ↔
          ((r.reduct Φ).BodyHolds {a | X a = true} → (r.reduct Φ).IsModel {a | X a = true}) := by
        simp only [Bool.false_eq_true, false_iff, not_imp]
        rw [FlpRule.isModel_iff] at hnotMod
        push Not at hnotMod
        exact ⟨hnotMod.1, by rw [FlpRule.isModel_iff]; push Not; exact hnotMod⟩
      obtain ⟨g2, hg2, hg2M⟩ := bSatAtoms_complete e hΦb hBaseM hidx (fun _ h ↦ h)
        (varX := RedVar.x) (varY := RedVar.x) (fun _ ↦ by simp) (fun _ ↦ by simp) hfin
      have hmod := hMrule
      rcases hctxKind with rfl | ⟨el, helΦ, rfl⟩
      · cases his : isRepaired
        · obtain ⟨g1, hg1, hg1M⟩ := bValAtoms_complete e .check1 (X := X)
            (θ := redWitnessSubst e P Φb X X) (fun _ ↦ by simp) hVctx
          have hrule : ⟨[], bValAtoms e .check1 ++
              bSatAtoms idx RedVar.x RedVar.x (bitTerm false) r, []⟩ ∈
              (redProg false e P).rules :=
            (mem_redProg_rules_iff false e P _).2 (Or.inr (Or.inr (Or.inl
              ((mem_check1RulesLiteral_iff e P _).2 (Or.inr (Or.inl ⟨(r, idx), hmemZip, rfl⟩))))))
          have hgr : (⟨[], bValAtoms e .check1 ++
              bSatAtoms idx RedVar.x RedVar.x (bitTerm false) r, []⟩ : RedNGRule A).groundWith
              RedDom.ofBit RedDom.asBit (redWitnessSubst e P Φb X X) =
              some ⟨[], g1 ++ g2, []⟩ := by
            rw [NGRule.groundWith_eq_some_iff]
            exact ⟨rfl, NGRule.list_mapM_eval_append hg1 hg2, rfl⟩
          have hcontra := hmod _ (his ▸ hrule) _ _ hgr (fun g hg ↦
            (List.mem_append.1 hg).elim (hg1M g) (hg2M g)) (by simp)
          simp at hcontra
        · obtain ⟨g1, hg1, hg1M⟩ := bValRuleAtoms_complete .check1 r (X := X)
            (θ := redWitnessSubst e P Φb X X) (fun _ ↦ by simp) hVctx
          have hrule : ⟨[], bValRuleAtoms .check1 r ++
              bSatAtoms idx RedVar.x RedVar.x (bitTerm false) r, []⟩ ∈
              (redProg true e P).rules :=
            (mem_redProg_rules_iff true e P _).2 (Or.inr (Or.inr (Or.inl
              ((mem_check1RulesRepaired_iff e P _).2 (Or.inr (Or.inl ⟨(r, idx), hmemZip, rfl⟩))))))
          have hgr : (⟨[], bValRuleAtoms .check1 r ++
              bSatAtoms idx RedVar.x RedVar.x (bitTerm false) r, []⟩ : RedNGRule A).groundWith
              RedDom.ofBit RedDom.asBit (redWitnessSubst e P Φb X X) =
              some ⟨[], g1 ++ g2, []⟩ := by
            rw [NGRule.groundWith_eq_some_iff]
            exact ⟨rfl, NGRule.list_mapM_eval_append hg1 hg2, rfl⟩
          have hcontra := hmod _ (his ▸ hrule) _ _ hgr (fun g hg ↦
            (List.mem_append.1 hg).elim (hg1M g) (hg2M g)) (by simp)
          simp at hcontra
      · have helMem : el ∈ distinctElits P := (mem_distinctElits_iff P el).2 helΦ.1
        cases his : isRepaired
        · obtain ⟨g1, hg1, hg1M⟩ := bValAtoms_complete e (.check2 el) (X := X)
            (θ := redWitnessSubst e P Φb X X) (fun _ ↦ by simp) hVctx
          have hrule : ⟨[], bValAtoms e (.check2 el) ++
              bSatAtoms idx RedVar.x RedVar.x (bitTerm false) r, []⟩ ∈
              (redProg false e P).rules :=
            (mem_redProg_rules_iff false e P _).2 (Or.inr (Or.inr (Or.inr (Or.inl
              ((mem_check2RulesLiteral_iff e P _).2
                ⟨el, helMem, Or.inr (Or.inr (Or.inl ⟨(r, idx), hmemZip, rfl⟩))⟩)))))
          have hgr : (⟨[], bValAtoms e (.check2 el) ++
              bSatAtoms idx RedVar.x RedVar.x (bitTerm false) r, []⟩ : RedNGRule A).groundWith
              RedDom.ofBit RedDom.asBit (redWitnessSubst e P Φb X X) =
              some ⟨[], g1 ++ g2, []⟩ := by
            rw [NGRule.groundWith_eq_some_iff]
            exact ⟨rfl, NGRule.list_mapM_eval_append hg1 hg2, rfl⟩
          have hcontra := hmod _ (his ▸ hrule) _ _ hgr (fun g hg ↦
            (List.mem_append.1 hg).elim (hg1M g) (hg2M g)) (by simp)
          simp at hcontra
        · obtain ⟨g1, hg1, hg1M⟩ := bValRuleAtoms_complete (.check2 el) r (X := X)
            (θ := redWitnessSubst e P Φb X X) (fun _ ↦ by simp) hVctx
          have hrule : ⟨[], ngGuess (.const (.lit el.lit)) (bitTerm true) ::
              (bValRuleAtoms (.check2 el) r ++
                bSatAtoms idx RedVar.x RedVar.x (bitTerm false) r), []⟩ ∈
              (redProg true e P).rules :=
            (mem_redProg_rules_iff true e P _).2 (Or.inr (Or.inr (Or.inr (Or.inl
              ((mem_check2RulesRepaired_iff e P _).2
                ⟨el, helMem, Or.inr (Or.inr (Or.inl ⟨(r, idx), hmemZip, rfl⟩))⟩)))))
          have hgEv := eval_ngGuess_lit_bit
            (NGTerm.eval_const RedDom.ofBit RedDom.asBit (redWitnessSubst e P Φb X X) (.lit el.lit))
            (eval_bitTerm (redWitnessSubst e P Φb X X) true)
          have hgr : (⟨[], ngGuess (.const (.lit el.lit)) (bitTerm true) ::
              (bValRuleAtoms (.check2 el) r ++
                bSatAtoms idx RedVar.x RedVar.x (bitTerm false) r), []⟩ : RedNGRule A).groundWith
              RedDom.ofBit RedDom.asBit (redWitnessSubst e P Φb X X) =
              some ⟨[], gGuess el.lit true :: (g1 ++ g2), []⟩ := by
            rw [NGRule.groundWith_eq_some_iff]
            have hcat := NGRule.list_mapM_eval_append hg1 hg2
            exact ⟨rfl, by simp [hgEv, hcat], rfl⟩
          have hcontra := hmod _ (his ▸ hrule) _ _ hgr (by
            intro g hg; rcases List.mem_cons.1 hg with rfl | hg'
            · exact helΦ.2
            · exact (List.mem_append.1 hg').elim (hg1M g) (hg2M g)) (by simp)
          simp at hcontra
    · intro Nsub hNsubStrict hNsubMod
      let Y : A → Bool := fun a ↦ decide (a ∈ Nsub)
      have hYeq : {a | Y a = true} = Nsub := by ext a; simp [Y]
      obtain ⟨gs, hgs, hgsM⟩ := bRedAtoms_complete e ctx hΦb hBaseM hVctx
        (hYeq.symm ▸ hNsubStrict) (hYeq.symm ▸ hNsubMod)
      have hmod := hMrule
      rcases hctxKind with rfl | ⟨el, helΦ, rfl⟩
      · have hrule : ⟨[], bRedAtoms e .check1 P, []⟩ ∈ (redProg isRepaired e P).rules := by
          apply (mem_redProg_rules_iff isRepaired e P _).2
          right; right; left
          cases isRepaired
          · exact (mem_check1RulesLiteral_iff e P _).2 (Or.inr (Or.inr rfl))
          · exact (mem_check1RulesRepaired_iff e P _).2 (Or.inr (Or.inr rfl))
        have hgr : (⟨[], bRedAtoms e .check1 P, []⟩ : RedNGRule A).groundWith
            RedDom.ofBit RedDom.asBit (redWitnessSubst e P Φb X Y) = some ⟨[], gs, []⟩ := by
          rw [NGRule.groundWith_eq_some_iff]; exact ⟨rfl, hgs, rfl⟩
        have hcontra := hmod _ hrule _ _ hgr hgsM (by simp)
        simp at hcontra
      · have helMem : el ∈ distinctElits P := (mem_distinctElits_iff P el).2 helΦ.1
        cases his : isRepaired
        · have hrule : ⟨[], bRedAtoms e (.check2 el) P, []⟩ ∈ (redProg false e P).rules :=
            (mem_redProg_rules_iff false e P _).2 (Or.inr (Or.inr (Or.inr (Or.inl
              ((mem_check2RulesLiteral_iff e P _).2
                ⟨el, helMem, Or.inr (Or.inr (Or.inr rfl))⟩)))))
          have hgr : (⟨[], bRedAtoms e (.check2 el) P, []⟩ : RedNGRule A).groundWith
              RedDom.ofBit RedDom.asBit (redWitnessSubst e P Φb X Y) = some ⟨[], gs, []⟩ := by
            rw [NGRule.groundWith_eq_some_iff]; exact ⟨rfl, hgs, rfl⟩
          have hcontra := hmod _ (his ▸ hrule) _ _ hgr hgsM (by simp)
          simp at hcontra
        · have hrule : ⟨[], ngGuess (.const (.lit el.lit)) (bitTerm true) ::
              bRedAtoms e (.check2 el) P, []⟩ ∈ (redProg true e P).rules :=
            (mem_redProg_rules_iff true e P _).2 (Or.inr (Or.inr (Or.inr (Or.inl
              ((mem_check2RulesRepaired_iff e P _).2
                ⟨el, helMem, Or.inr (Or.inr (Or.inr rfl))⟩)))))
          have hgEv := eval_ngGuess_lit_bit
            (NGTerm.eval_const RedDom.ofBit RedDom.asBit (redWitnessSubst e P Φb X Y) (.lit el.lit))
            (eval_bitTerm (redWitnessSubst e P Φb X Y) true)
          have hgr : (⟨[], ngGuess (.const (.lit el.lit)) (bitTerm true) ::
              bRedAtoms e (.check2 el) P, []⟩ : RedNGRule A).groundWith
              RedDom.ofBit RedDom.asBit (redWitnessSubst e P Φb X Y) =
              some ⟨[], gGuess el.lit true :: gs, []⟩ := by
            rw [NGRule.groundWith_eq_some_iff]
            exact ⟨rfl, by simp [hgEv, hgs], rfl⟩
          have hcontra := hmod _ (his ▸ hrule) _ _ hgr (by
            intro g hg; rcases List.mem_cons.1 hg with rfl | hg'
            · exact helΦ.2
            · exact hgsM g hg') (by simp)
          simp at hcontra
  -- Step 7: Extract `M₁ ∈ AS(P^Φ)` from `check1`.
  let M₁ : Set A := { a | gVal .check1 a true ∈ M }
  let X₁ : A → Bool := fun a ↦ decide (gVal .check1 a true ∈ M)
  have hV1 : ∀ a, gVal .check1 a (X₁ a) ∈ M := by
    intro a
    by_cases ht : gVal .check1 a true ∈ M
    · simp [X₁, ht]
    · simp only [X₁, ht, decide_false]; exact (hv1Choice a).resolve_left ht
  have hM₁eq : {a | X₁ a = true} = M₁ := by ext a; simp [X₁, M₁]
  have hM₁as : M₁ ∈ (P.epistemicReduct Φ).answerSets := by
    rw [← hM₁eq, FlpProgram.mem_answerSets_iff]
    exact hCtxIsAS .check1 X₁ hV1 (Or.inl rfl)
  -- Step 8: Condition (2) — for each `el ∈ Φ`, extract `M₂ el ∈ AS(P^Φ)` falsifying `el.lit`.
  have hCond2 : ∀ el ∈ Φ, ∃ M' ∈ (P.epistemicReduct Φ).answerSets, ¬ LiteralHolds M' el.lit := by
    intro el helΦ
    have hAtomFals : gVal (.check2 el) el.atom (falsifyingBit el) ∈ M :=
      hv2Fact el helΦ.1 (Or.inr helΦ.2)
    let X₂ : A → Bool := fun a ↦
      if a = el.atom then falsifyingBit el else decide (gVal (.check2 el) a true ∈ M)
    have hV2 : ∀ a, gVal (.check2 el) a (X₂ a) ∈ M := by
      intro a
      by_cases ha : a = el.atom
      · subst ha; simp [X₂, hAtomFals]
      · simp only [X₂, ha, ↓reduceIte]
        by_cases ht : gVal (.check2 el) a true ∈ M
        · simp [ht]
        · simp only [ht, decide_false]; exact (hv2Choice el helΦ.1 helΦ.2 a).resolve_left ht
    refine ⟨{a | X₂ a = true},
      (FlpProgram.mem_answerSets_iff ..).2 (hCtxIsAS (.check2 el) X₂ hV2 (Or.inr ⟨el, helΦ, rfl⟩)),
      ?_⟩
    rcases el with ⟨⟨a, pol⟩⟩
    cases pol <;> simp [X₂]
  -- Step 9: Condition (3) — by saturation in `check3`, every `M' ∈ AS(P^Φ)` satisfies all
  -- `el ∈ P.elits \ Φ`.
  have hCond3 : ∀ el ∈ P.elits \ Φ, ∀ M' ∈ (P.epistemicReduct Φ).answerSets,
      LiteralHolds M' el.lit := by
    intro el ⟨hel, helNotΦ⟩ M' hM'
    have hM'as : (P.epistemicReduct Φ).IsAnswerSet M' := (FlpProgram.mem_answerSets_iff ..).1 hM'
    let X' : A → Bool := fun a ↦ decide (a ∈ M')
    let N : Set (RedGroundAtom A) :=
      { g ∈ M | g ≠ gSat ∧ ∀ a d, g = ⟨.v .check3, [.atom a, d]⟩ → d = .bit (X' a) }
    have hNsub : N ⊆ M := fun _ hg ↦ hg.1
    have hSatNotN : gSat ∉ N := fun h ↦ h.2.1 rfl
    have hNne : N ≠ M := fun hEq ↦ hSatNotN (hEq ▸ hSatM)
    have hV3N : ∀ a, gVal .check3 a (X' a) ∈ N := by
      intro a
      have hr : ⟨[ngVal .check3 (.var .atomArg) (bitTerm (X' a))],
          [ngSat, ngAtom (.var .atomArg)], []⟩ ∈ (redProg isRepaired e P).rules := by
        apply (mem_redProg_rules_iff isRepaired e P _).2
        right; right; right; right
        cases isRepaired
        · simp only [Bool.false_eq_true, ↓reduceIte, mem_check3RulesLiteral_iff]
          cases X' a
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
        · simp only [↓reduceIte, mem_check3RulesRepaired_iff]
          cases X' a
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
      let θ : RedVar A → RedDom A := fun _ ↦ .atom a
      have hh1 := eval_ngVal_atom_bit (ctx := .check3) (θ := θ) (t₁ := .var .atomArg)
        (a := a) (b := X' a) (by simp [θ]) (eval_bitTerm θ (X' a))
      have hp2 := eval_ngAtom_atom (θ := θ) (t := .var .atomArg) (a := a) (by simp [θ])
      have hgr : (⟨[ngVal .check3 (.var .atomArg) (bitTerm (X' a))],
          [ngSat, ngAtom (.var .atomArg)], []⟩ : RedNGRule A).groundWith
          RedDom.ofBit RedDom.asBit θ = some ⟨[gVal .check3 a (X' a)], [gSat, gAtom a], []⟩ := by
        rw [NGRule.groundWith_eq_some_iff]
        simp [hh1, hp2]
      have hInM : gVal .check3 a (X' a) ∈ M := by
        simpa using hMrule _ hr θ _ hgr (by
          intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact hSatM
          · exact hfacts ((mem_factsSet_iff P _).2 (Or.inl ⟨a, rfl⟩))) (by simp)
      refine ⟨hInM, fun h ↦ pred_contra_c h (by simp), fun a' d hEq ↦ ?_⟩
      have hArgs := congrArg GroundAtom.args hEq
      simp only [gVal_args, List.cons.injEq, RedDom.atom.injEq] at hArgs
      rcases hArgs with ⟨rfl, hd, _⟩
      exact hd.symm
    have hBaseN : HasBaseTables P Φ N := by
      refine ⟨fun d₁ d₂ ↦ ⟨fun h ↦ (hBaseM.leq_iff d₁ d₂).1 h.1, fun h ↦
          ⟨(hBaseM.leq_iff d₁ d₂).2 h, fun c ↦ pred_contra_c c (by simp),
            fun _ _ c ↦ by cases c⟩⟩,
        fun d₁ d₂ d₃ ↦ ⟨fun h ↦ (hBaseM.or_iff d₁ d₂ d₃).1 h.1, fun h ↦
          ⟨(hBaseM.or_iff d₁ d₂ d₃).2 h, fun c ↦ pred_contra_c c (by simp),
            fun _ _ c ↦ by cases c⟩⟩,
        fun el' hel' d ↦ ⟨fun h ↦ (hBaseM.guess_iff el' hel' d).1 h.1, fun h ↦
          ⟨(hBaseM.guess_iff el' hel' d).2 h, fun c ↦ pred_contra_c c (by simp),
            fun _ _ c ↦ by cases c⟩⟩⟩
    have hNotMod : N ∉ ((redProg isRepaired e P).groundRed.glReduct M).models :=
      fun hNmod ↦ hNne (hMmin N hNsub hNmod)
    rw [RedNGProgram.mem_groundRed_glReduct_models_iff] at hNotMod
    push Not at hNotMod
    obtain ⟨r, hr, θ, gr, hgr, hneg, hpos, hnoHead⟩ := hNotMod
    have hV3char : ∀ a d, (⟨.v .check3, [.atom a, d]⟩ : RedGroundAtom A) ∈ N →
        ∃ b : Bool, d = .bit b ∧ (b = true ↔ a ∈ M') := fun a d h ↦
      ⟨X' a, h.2.2 a d rfl, by simp [X']⟩
    -- Every rule outside `check3` Rule 7 is satisfied by `N`, so `r` MUST be Rule 7!
    have hr7 : r = ⟨[ngSat], check3ElitSatBody P, []⟩ := by
      have hNonC3 : r ∉ (if isRepaired then check3RulesRepaired e P else check3RulesLiteral e P) →
          False := by
        intro hnotC3
        obtain ⟨a, ha, haM⟩ := hMrule r hr θ gr hgr (fun x hx ↦ (hpos x hx).1) hneg
        rw [NGRule.groundWith_eq_some_iff] at hgr
        obtain ⟨na, hna, hnaEval⟩ := (NGRule.list_mapM_eval_eq_some_all_mem hgr.1 a).1 ha
        have hpred := ((NGAtom.eval_eq_some_iff ..).1 hnaEval).1
        have haN : a ∈ N := by
          refine ⟨haM, ?_, ?_⟩
          · rintro rfl
            rcases head_atom_cases_of_mem_redProg hr hna with
              ⟨hrf, _⟩ | ⟨_, hnaG | hnaG⟩ | ⟨_, hnaV | hnaV⟩ | ⟨_, _, hnaV⟩ | ⟨hc3, _⟩
            · rcases hFactsPred r hrf na hna with h | h | h | h <;>
                (rw [h] at hpred; simp at hpred)
            · subst hnaG; simp at hpred
            · subst hnaG; simp at hpred
            · subst hnaV; simp at hpred
            · subst hnaV; simp at hpred
            · rw [hnaV] at hpred; simp at hpred
            · exact hnotC3 hc3
          · intro b d hEq; subst hEq
            rcases head_atom_cases_of_mem_redProg hr hna with
              ⟨hrf, _⟩ | ⟨_, hnaG | hnaG⟩ | ⟨_, hnaV | hnaV⟩ | ⟨_, _, hnaV⟩ | ⟨hc3, _⟩
            · rcases hFactsPred r hrf na hna with h | h | h | h <;>
                (rw [h] at hpred; cases hpred)
            · subst hnaG; simp at hpred
            · subst hnaG; simp at hpred
            · subst hnaV; simp at hpred
            · subst hnaV; simp at hpred
            · rw [hnaV] at hpred; cases hpred
            · exact (hnotC3 hc3).elim
        exact hnoHead a ha haN
      by_cases hr3 : r ∈ (if isRepaired then check3RulesRepaired e P else check3RulesLiteral e P)
      · rw [NGRule.groundWith_eq_some_iff] at hgr
        have h3cases : r = ⟨hValHead .check3, [ngAtom (.var .atomArg)], []⟩ ∨
            (∃ b : Bool, r = ⟨[ngVal .check3 (.var .atomArg) (bitTerm b)],
              [ngSat, ngAtom (.var .atomArg)], []⟩) ∨
            r = ⟨[], [], [ngSat]⟩ ∨
            (∃ r₀ ∈ P.rules, ∃ idx, r = ⟨[ngSat], (if isRepaired then bValRuleAtoms .check3 r₀
              else bValAtoms e .check3) ++
              bSatAtoms idx RedVar.x RedVar.x (bitTerm false) r₀, []⟩) ∨
            r = ⟨[ngSat], bRedAtoms e .check3 P, []⟩ ∨
            r = ⟨[ngSat], check3ElitSatBody P, []⟩ := by
          cases isRepaired
          · simp only [Bool.false_eq_true, ↓reduceIte, mem_check3RulesLiteral_iff] at hr3 ⊢
            rcases hr3 with rfl | rfl | rfl | rfl | ⟨⟨r₀, idx⟩, hmem, rfl⟩ | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨false, rfl⟩)
            · exact Or.inr (Or.inl ⟨true, rfl⟩)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r₀,
                List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hmem), idx, rfl⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          · simp only [↓reduceIte, mem_check3RulesRepaired_iff] at hr3 ⊢
            rcases hr3 with rfl | rfl | rfl | rfl | ⟨⟨r₀, idx⟩, hmem, rfl⟩ | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨false, rfl⟩)
            · exact Or.inr (Or.inl ⟨true, rfl⟩)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r₀,
                List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hmem), idx, rfl⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        rcases h3cases with rfl | ⟨b, rfl⟩ | rfl | ⟨r₀, hr₀, idx, rfl⟩ | rfl | rfl
        · exfalso
          have hp1 := eval_ngAtom_of_eval (NGTerm.eval_var RedDom.ofBit RedDom.asBit θ .atomArg)
          have hpEq : gr.posBody = [⟨.atom, [θ .atomArg]⟩] := by simpa [hp1] using hgr.2.1.symm
          have hAtomInM : (⟨.atom, [θ .atomArg]⟩ : RedGroundAtom A) ∈ M :=
            (hpos _ (by simp [hpEq])).1
          have hInF : (⟨.atom, [θ .atomArg]⟩ : RedGroundAtom A) ∈ factsSet P := by
            by_contra hnot; exact hNoStrayFact _ (Or.inl rfl) hnot hAtomInM
          obtain ⟨a, hθa⟩ : ∃ a : A, θ .atomArg = .atom a := by
            rcases (mem_factsSet_iff P _).1 hInF with
              ⟨a, hEq⟩ | ⟨_, _, hEq⟩ | ⟨_, _, _, hEq⟩ | ⟨_, _, _, _, hEq⟩
            · rw [eq_gAtom_iff] at hEq
              simp only [List.cons.injEq, and_true, true_and] at hEq
              exact ⟨a, hEq⟩
            · exact (pred_contra_c hEq (by simp)).elim
            · exact (pred_contra_c hEq (by simp)).elim
            · exact (pred_contra_c hEq (by simp)).elim
          have hhEq : gr.head = [gVal .check3 a true, gVal .check3 a false] :=
            Option.some.inj (hgr.1.symm.trans (mapM_eval_hValHead_atom .check3 hθa))
          cases hxa : X' a
          · exact hnoHead (gVal .check3 a false) (by simp [hhEq]) (hxa ▸ hV3N a)
          · exact hnoHead (gVal .check3 a true) (by simp [hhEq]) (hxa ▸ hV3N a)
        · exfalso
          have hp2 := eval_ngAtom_of_eval (NGTerm.eval_var RedDom.ofBit RedDom.asBit θ .atomArg)
          have hpEq : gr.posBody = [gSat, ⟨.atom, [θ .atomArg]⟩] := by
            simpa [hp2] using hgr.2.1.symm
          exact hSatNotN (hpos gSat (by simp [hpEq]))
        · exfalso
          have hnEq : gr.negBody = [gSat] := by simpa using hgr.2.2.symm
          exact hneg gSat (by simp [hnEq]) hSatM
        · exact (not_rule_constraint_of_isModel e hBaseN .check3
            ((FlpProgram.isAnswerSet_iff ..).1 hM'as).1 hV3char hr₀ isRepaired hgr.2.1 hpos).elim
        · exact (not_bRedAtoms_of_isAnswerSet e .check3 hBaseN hM'as hV3char hgr.2.1 hpos).elim
        · rfl
      · exact (hNonC3 hr3).elim
    -- Now `r` is Rule 7, so its body `check3ElitSatBody P` holds in `N` under `θ`!
    subst hr7
    rw [NGRule.groundWith_eq_some_iff] at hgr
    have helMem : el ∈ distinctElits P := (mem_distinctElits_iff P el).2 hel
    obtain ⟨hggN, hgvN, horN⟩ :=
      (exists_mapM_eval_check3ElitSatBody_subset_iff P θ N).1 ⟨gr.posBody, hgr.2.1, hpos⟩ el helMem
    obtain ⟨bn, hbnEq, hbnΦ⟩ := (hBaseN.guess_iff el hel _).1 hggN
    have hbnFalse : bn = false := by
      cases bn
      · rfl
      · exact (helNotΦ (hbnΦ.1 rfl)).elim
    subst hbnFalse
    have hθx : θ (.c3X el) = .bit (X' el.atom) := hgvN.2.2 el.atom _ rfl
    rcases el with ⟨⟨a, pol⟩⟩
    simp only [EpistemicLit.atom_mk] at hθx
    cases pol
    · simp only [EpistemicLit.isPos_mk, Bool.false_eq_true, ↓reduceIte] at horN
      obtain ⟨d, hdEval, hdOrN⟩ := horN
      have honeX : (NGTerm.oneSub (.var (.c3X ⟨(a, false)⟩))).eval
          RedDom.ofBit RedDom.asBit θ = some (.bit (!(X' a))) :=
        eval_oneSub_bit (by simp [hθx])
      obtain rfl : d = .bit (!(X' a)) := Option.some.inj (hdEval.symm.trans honeX)
      rw [hbnEq] at hdOrN
      obtain ⟨b₁, b₂, b₃, e1, e2, e3, hor⟩ := (hBaseN.or_iff _ _ _).1 hdOrN
      cases e1; cases e2; cases e3
      simp only [Bool.false_or, Bool.not_eq_true'] at hor
      simp only [literalHolds_neg]
      intro haM'
      have : X' a = true := by simp [X', haM']
      rw [this] at hor; cases hor
    · simp only [EpistemicLit.isPos_mk, ↓reduceIte, hbnEq, hθx] at horN
      obtain ⟨b₁, b₂, b₃, e1, e2, e3, hor⟩ := (hBaseN.or_iff _ _ _).1 horN
      cases e1; cases e2; cases e3
      simp only [Bool.false_or] at hor
      simpa [X'] using hor
  -- Final assembly of all four conjuncts.
  refine ⟨(ELP.isCandidateWorldView_iff ..).2 ⟨fun _ h ↦ h.1, rfl, ⟨M₁, hM₁as⟩, hCond2, hCond3⟩,
    hM₁as, ?_, ?_⟩
  · intro el hel b
    exact hBaseM.gGuess_mem_iff hel b
  · intro a b
    cases b
    · simp only [Bool.false_eq_true, false_iff, Set.mem_ofPred_eq]
      exact ⟨fun hF hT ↦ hV1excl a ⟨hT, hF⟩, fun hnotT ↦ (hv1Choice a).resolve_left hnotT⟩
    · simp

/-! ### Main Correctness Theorems (Theorem 6 and Section 3.3 Projection) -/

/-- **Theorem 6 (Repaired, Unrestricted)** (Section 3.1, lines 863–942): for every finite ELP `P`
(with any number `n` of atoms, including `n = 0` and `n = 1`), `P` has a candidate world view iff
the repaired single-shot ASP program `reduceRepaired e P` has an answer set. -/
theorem theorem1_repaired (e : Fin n ≃ A) (P : ELP A) :
    P.IsConsistent ↔ (reduceRepaired e P).groundRed.answerSets.Nonempty := by
  classical
  rw [ELP.isConsistent_iff]
  constructor
  · rintro ⟨Φ, ℳ, hcwv⟩
    obtain ⟨_, hℳeq, ⟨M₁, hM₁⟩, hcond2, _⟩ := (ELP.isCandidateWorldView_iff ..).1 hcwv
    let M₂ : EpistemicLit A → Set A := fun el ↦
      if h : el ∈ Φ then (hcond2 el h).choose else M₁
    have hM₂ : ∀ el ∈ Φ, M₂ el ∈ ℳ ∧ ¬ LiteralHolds (M₂ el) el.lit := by
      intro el hel
      simp only [M₂, hel, ↓reduceDIte]
      exact (hcond2 el hel).choose_spec
    have hAs := canonicalAS_isAnswerSet (isRepaired := true) (e := e) (Or.inl rfl) hcwv hM₁ hM₂
    rw [redProg_true] at hAs
    exact ⟨canonicalAS true P Φ M₁ M₂, (AspProgram.mem_answerSets_iff ..).2 hAs⟩
  · rintro ⟨M, hM⟩
    have hMas : (redProg true e P).groundRed.IsAnswerSet M := by
      simpa using (AspProgram.mem_answerSets_iff ..).1 hM
    have h := extract_worldView_of_isAnswerSet hMas
    exact ⟨_, _, h.1⟩

/-- **Theorem 6 (Sharp Literal Version)** (Section 3.1, lines 863–942): for the verbatim literal
reduction `reduceLiteral e P` as written in lines 620–853, `P` has a candidate world view iff
`reduceLiteral e P` has an answer set whenever `2 ≤ n ∨ P.elits = ∅`. -/
theorem theorem1_literal (e : Fin n ≃ A) (P : ELP A) (hguard : 2 ≤ n ∨ P.elits = ∅) :
    P.IsConsistent ↔ (reduceLiteral e P).groundRed.answerSets.Nonempty := by
  classical
  rw [ELP.isConsistent_iff]
  constructor
  · rintro ⟨Φ, ℳ, hcwv⟩
    obtain ⟨_, hℳeq, ⟨M₁, hM₁⟩, hcond2, _⟩ := (ELP.isCandidateWorldView_iff ..).1 hcwv
    let M₂ : EpistemicLit A → Set A := fun el ↦
      if h : el ∈ Φ then (hcond2 el h).choose else M₁
    have hM₂ : ∀ el ∈ Φ, M₂ el ∈ ℳ ∧ ¬ LiteralHolds (M₂ el) el.lit := by
      intro el hel
      simp only [M₂, hel, ↓reduceDIte]
      exact (hcond2 el hel).choose_spec
    have hAs := canonicalAS_isAnswerSet (isRepaired := false) (e := e) (Or.inr hguard) hcwv hM₁ hM₂
    rw [redProg_false] at hAs
    exact ⟨canonicalAS false P Φ M₁ M₂, (AspProgram.mem_answerSets_iff ..).2 hAs⟩
  · rintro ⟨M, hM⟩
    have hMas : (redProg false e P).groundRed.IsAnswerSet M := by
      simpa using (AspProgram.mem_answerSets_iff ..).1 hM
    have h := extract_worldView_of_isAnswerSet hMas
    exact ⟨_, _, h.1⟩

/-- **World-View Enumeration by Projection** (Section 3.3, lines 1171–1184): a pair `(Φ, M₁)`
appears as the `(g, v_{check_1})` projection of an answer set of `reduceRepaired e P` (with
`Φ ⊆ P.elits`) iff `Φ` induces a candidate world view `ℳ = AS(P^Φ)` of `P` with `M₁ ∈ ℳ`. -/
theorem repaired_worldView_projection_iff (e : Fin n ≃ A) (P : ELP A)
    (Φ : Set (EpistemicLit A)) (M₁ : Set A) :
    (Φ ⊆ P.elits ∧
      ∃ M ∈ (reduceRepaired e P).groundRed.answerSets,
        (∀ el ∈ P.elits, ∀ b : Bool, gGuess el.lit b ∈ M ↔ (b = true ↔ el ∈ Φ)) ∧
        (∀ a : A, ∀ b : Bool, gVal .check1 a b ∈ M ↔ (b = true ↔ a ∈ M₁))) ↔
      (P.IsCandidateWorldView Φ (P.epistemicReduct Φ).answerSets ∧
        M₁ ∈ (P.epistemicReduct Φ).answerSets) := by
  classical
  constructor
  · rintro ⟨hΦsub, M, hM, hG, hV⟩
    have hMas : (redProg true e P).groundRed.IsAnswerSet M := by
      simpa using (AspProgram.mem_answerSets_iff ..).1 hM
    obtain ⟨hcwv, hM₁', _, _⟩ := extract_worldView_of_isAnswerSet hMas
    have hΦeq : { el ∈ P.elits | gGuess el.lit true ∈ M } = Φ := by
      ext el
      constructor
      · rintro ⟨hel, hT⟩; exact ((hG el hel true).1 hT).1 rfl
      · intro helΦ; exact ⟨hΦsub helΦ, (hG el (hΦsub helΦ) true).2 (by simp [helΦ])⟩
    have hM₁eq : { a | gVal .check1 a true ∈ M } = M₁ := by
      ext a
      constructor
      · intro hT; exact ((hV a true).1 hT).1 rfl
      · intro ha; exact (hV a true).2 (by simp [ha])
    rw [hΦeq] at hcwv hM₁'
    rw [hM₁eq] at hM₁'
    exact ⟨hcwv, hM₁'⟩
  · rintro ⟨hcwv, hM₁⟩
    obtain ⟨hΦsub, _, _, hcond2, _⟩ := (ELP.isCandidateWorldView_iff ..).1 hcwv
    let M₂ : EpistemicLit A → Set A := fun el ↦
      if h : el ∈ Φ then (hcond2 el h).choose else M₁
    have hM₂ : ∀ el ∈ Φ, M₂ el ∈ (P.epistemicReduct Φ).answerSets ∧
        ¬ LiteralHolds (M₂ el) el.lit := by
      intro el hel
      simp only [M₂, hel, ↓reduceDIte]
      exact (hcond2 el hel).choose_spec
    have hAs := canonicalAS_isAnswerSet (isRepaired := true) (e := e) (Or.inl rfl) hcwv hM₁ hM₂
    rw [redProg_true] at hAs
    refine ⟨hΦsub, canonicalAS true P Φ M₁ M₂, (AspProgram.mem_answerSets_iff ..).2 hAs, ?_, ?_⟩
    · intro el hel b
      exact gGuess_mem_canonicalAS_iff true P Φ M₁ M₂ hel b
    · intro a b
      exact gVal_check1_mem_canonicalAS_iff true P Φ M₁ M₂ a b

end Correctness

/-! ### Source Note Counterexample to Literal Theorem 6 for `|A| = 1` -/

/-- Single-atom counterexample ELP `P = ({0}, {0 ←, ⊥ ← not 0})` satisfying all standing
assumptions of Section 2 (including `NoDuplicateAtoms`). -/
def singleAtomCounterexampleELP : ELP (Fin 1) where
  rules :=
    [{ head := [0], body := [] },
     { head := [], body := [.epistemic ⟨(0, true)⟩] }]

/-- **Formalization Note Counterexample (Section 3.1, lines 788–789 and Theorem 6, lines 863–867)**:
`singleAtomCounterexampleELP` satisfies `NoDuplicateAtoms` and is consistent (via `Φ = ∅`,
`ℳ = {{0}}`), yet the literal reduction `reduceLiteral (Equiv.refl _) singleAtomCounterexampleELP`
has no models and hence no answer sets (whereas `reduceRepaired` has an answer set). -/
theorem theorem1_literal_counterexample :
    singleAtomCounterexampleELP.NoDuplicateAtoms ∧
    singleAtomCounterexampleELP.IsConsistent ∧
    (reduceLiteral (Equiv.refl (Fin 1)) singleAtomCounterexampleELP).groundRed.answerSets = ∅ ∧
    (reduceRepaired (Equiv.refl (Fin 1))
      singleAtomCounterexampleELP).groundRed.answerSets.Nonempty := by
  have hnodup : singleAtomCounterexampleELP.NoDuplicateAtoms := by
    rw [ELP.noDuplicateAtoms_iff]
    intro r hr
    simp only [singleAtomCounterexampleELP, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [ElpRule.noDuplicateAtoms_iff]
  have hAS : (singleAtomCounterexampleELP.epistemicReduct ∅).answerSets = {{0}} := by
    ext M
    simp only [FlpProgram.mem_answerSets_iff, FlpProgram.isAnswerSet_iff_eq_of_subset,
      ELP.mem_epistemicReduct_models_iff, ELP.mem_epistemicReduct_flpReduct_models_iff,
      singleAtomCounterexampleELP, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Set.mem_singleton_iff,
      FlpRule.isModel_iff, FlpRule.bodyHolds_iff]
    constructor
    · rintro ⟨⟨hr1, _⟩, hmin⟩
      have h0 : (0 : Fin 1) ∈ M := by simpa using hr1 (by simp)
      have hsub : ({0} : Set (Fin 1)) ⊆ M := Set.singleton_subset_iff.2 h0
      have hmod :
          ((∀ l ∈ (ElpRule.reduct ∅ ({ head := [(0 : Fin 1)], body := [] } : ElpRule (Fin 1))).body,
              l.Holds M) →
            (∀ l ∈ (ElpRule.reduct ∅
              ({ head := [(0 : Fin 1)], body := [] } : ElpRule (Fin 1))).body,
              l.Holds {0}) →
            ∃ a ∈ (ElpRule.reduct ∅
              ({ head := [(0 : Fin 1)], body := [] } : ElpRule (Fin 1))).head,
              a ∈ ({0} : Set (Fin 1))) ∧
          ((∀ l ∈ (ElpRule.reduct ∅
              ({ head := [], body := [.epistemic ⟨((0 : Fin 1), true)⟩] } : ElpRule (Fin 1))).body,
              l.Holds M) →
            (∀ l ∈ (ElpRule.reduct ∅
              ({ head := [], body := [.epistemic ⟨((0 : Fin 1), true)⟩] } : ElpRule (Fin 1))).body,
              l.Holds {0}) →
            ∃ a ∈ (ElpRule.reduct ∅
              ({ head := [], body := [.epistemic ⟨((0 : Fin 1), true)⟩] } : ElpRule (Fin 1))).head,
              a ∈ ({0} : Set (Fin 1))) := by
        constructor
        · intro _ _; exact ⟨0, by simp, rfl⟩
        · intro hM _
          have : (0 : Fin 1) ∉ M := by simpa [ElpBodyElem.holds_reduct_iff] using hM
          exact (this h0).elim
      exact (hmin {0} hsub hmod).symm
    · rintro rfl
      refine ⟨⟨fun _ ↦ ⟨0, by simp, rfl⟩, fun h ↦ ?_⟩, ?_⟩
      · simp [ElpBodyElem.holds_reduct_iff] at h
      · intro N hN ⟨hN1, _⟩
        have h0N : (0 : Fin 1) ∈ N := by simpa using hN1 (by simp) (by simp)
        exact Set.Subset.antisymm hN (Set.singleton_subset_iff.2 h0N)
  have hElits : singleAtomCounterexampleELP.elits = {⟨(0, true)⟩} := by
    ext e
    simp only [ELP.mem_elits_iff, singleAtomCounterexampleELP, List.mem_cons, List.not_mem_nil,
      or_false, ElpRule.mem_elits_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨r, rfl | rfl, h⟩
      · simp at h
      · simpa using h
    · rintro rfl
      exact ⟨{ head := [], body := [.epistemic ⟨(0, true)⟩] }, Or.inr rfl, Or.inl (by simp)⟩
  have hcons : singleAtomCounterexampleELP.IsConsistent := by
    rw [ELP.isConsistent_iff]
    refine ⟨∅, {{0}}, (ELP.isCandidateWorldView_iff ..).2
      ⟨Set.empty_subset _, hAS.symm, ⟨{0}, rfl⟩, by simp, ?_⟩⟩
    intro el ⟨hel, _⟩ M hM
    rw [hElits] at hel
    obtain rfl : el = ⟨(0, true)⟩ := hel
    obtain rfl : M = {0} := hM
    simp
  have hLitEmpty :
      (reduceLiteral (Equiv.refl (Fin 1))
        singleAtomCounterexampleELP).groundRed.answerSets = ∅ := by
    ext M
    simp only [AspProgram.mem_answerSets_iff, Set.mem_empty_iff_false, iff_false]
    intro hMas
    have hMmod := ((AspProgram.isAnswerSet_iff ..).1 hMas).1
    have hMgl : M ∈ ((redProg false (Equiv.refl (Fin 1))
        singleAtomCounterexampleELP).groundRed.glReduct M).models := by
      simpa using AspProgram.mem_glReduct_models_self hMmod
    have hfacts := factsSet_subset_of_glReduct_model hMgl
    obtain ⟨_, _, _, hv2Fact, _⟩ := mem_head_choices_of_glReduct_model hMgl
    have hel : (⟨(0, true)⟩ : EpistemicLit (Fin 1)) ∈ singleAtomCounterexampleELP.elits := by
      rw [hElits]; rfl
    have hv0 : gVal (.check2 ⟨(0, true)⟩) 0 false ∈ M := by
      simpa using hv2Fact ⟨(0, true)⟩ hel (Or.inl rfl)
    have hor0 : gOr false false false ∈ M :=
      hfacts ((mem_factsSet_iff _ _).2 (Or.inr (Or.inr (Or.inr ⟨false, false, false, rfl, rfl⟩))))
    have helMem : (⟨(0, true)⟩ : EpistemicLit (Fin 1)) ∈
        distinctElits singleAtomCounterexampleELP := (mem_distinctElits_iff ..).2 hel
    let r0 : ElpRule (Fin 1) := { head := [0], body := [] }
    have hrConstraint : ⟨[], bValAtoms (Equiv.refl (Fin 1)) (.check2 ⟨(0, true)⟩) ++
        bSatAtoms 0 RedVar.x RedVar.x (bitTerm false) r0, []⟩ ∈
        (reduceLiteral (Equiv.refl (Fin 1)) singleAtomCounterexampleELP).rules := by
      rw [reduceLiteral_rules]
      simp only [List.mem_append, mem_check2RulesLiteral_iff]
      refine Or.inl (Or.inr ⟨⟨(0, true)⟩, helMem, Or.inr (Or.inr (Or.inl ⟨(r0, 0), ?_, rfl⟩))⟩)
      simp [singleAtomCounterexampleELP, r0]
    let θ : RedVar (Fin 1) → RedDom (Fin 1) := fun _ ↦ .bit false
    have hgr : (⟨[], bValAtoms (Equiv.refl (Fin 1)) (.check2 ⟨(0, true)⟩) ++
        bSatAtoms 0 RedVar.x RedVar.x (bitTerm false) r0, []⟩ :
        RedNGRule (Fin 1)).groundWith RedDom.ofBit RedDom.asBit θ =
        some ⟨[], [gVal (.check2 ⟨(0, true)⟩) 0 false, gOr false false false], []⟩ := by
      rw [NGRule.groundWith_eq_some_iff]
      refine ⟨rfl, ?_, rfl⟩
      have h1 : (bValAtoms (Equiv.refl (Fin 1)) (.check2 ⟨(0, true)⟩)).mapM
          (NGAtom.eval RedDom.ofBit RedDom.asBit θ) =
          some [gVal (.check2 ⟨(0, true)⟩) 0 false] := by
        rw [mapM_eval_bValAtoms]
        have hfr : List.finRange 1 = [0] := rfl
        simp only [hfr, List.map_cons, List.map_nil, Equiv.refl_apply, θ, mk_eq_gVal_c]
      have h2 : (bSatAtoms 0 RedVar.x RedVar.x (bitTerm false) r0).mapM
          (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some [gOr false false false] := by
        rw [bSatAtoms_eq_chain]
        have hor := eval_ngOr_bit (eval_bitTerm θ false)
          (t₂ := .var (.x 0)) (b₂ := false) (by simp [θ]) (eval_bitTerm θ false)
        simp [r0, hor]
      exact NGRule.list_mapM_eval_append h1 h2
    have hcontra := (AspRule.isModel_iff ..).1
      ((RedNGProgram.mem_groundRed_models_iff ..).1 hMmod _ hrConstraint θ _ hgr) (by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact hv0
      · exact hor0) (by simp)
    simp at hcontra
  exact ⟨hnodup, hcons, hLitEmpty, (theorem1_repaired (Equiv.refl (Fin 1)) _).1 hcons⟩

/-- Concrete non-degenerate 2-atom witness for Theorem 6 on Example 4 (`ex2ELP`): `ex2ELP` satisfies
`NoDuplicateAtoms`, is consistent, and both `reduceRepaired` and `reduceLiteral` have nonempty
answer sets whose `(g, v_{check_1})` projections recover `({not q}, {p})`. -/
theorem ex2ELP_reduction_witness :
    let e : Fin 2 ≃ Ex2Atom :=
      { toFun := fun i ↦ if i.val = 0 then .p else .q
        invFun := fun a ↦ match a with | .p => ⟨0, by omega⟩ | .q => ⟨1, by omega⟩
        left_inv := fun ⟨n, hn⟩ ↦ by match n, hn with | 0, _ => rfl | 1, _ => rfl
        right_inv := fun a ↦ by cases a <;> rfl }
    ex2ELP.NoDuplicateAtoms ∧
    ex2ELP.IsConsistent ∧
    (reduceRepaired e ex2ELP).groundRed.answerSets.Nonempty ∧
    (reduceLiteral e ex2ELP).groundRed.answerSets.Nonempty ∧
    ∃ M ∈ (reduceRepaired e ex2ELP).groundRed.answerSets,
      (∀ el ∈ ex2ELP.elits, ∀ b : Bool, gGuess el.lit b ∈ M ↔ (b = true ↔ el = ⟨(.q, true)⟩)) ∧
      (∀ a : Ex2Atom, ∀ b : Bool, gVal .check1 a b ∈ M ↔ (b = true ↔ a = .p)) := by
  intro e
  have hcwv : ex2ELP.IsCandidateWorldView {⟨(.q, true)⟩} {{Ex2Atom.p}} :=
    (ex2ELP_candidateWorldViews_iff _ _).2 (Or.inl ⟨rfl, rfl⟩)
  have hcons : ex2ELP.IsConsistent := (ELP.isConsistent_iff _).2 ⟨_, _, hcwv⟩
  have hEq : ({({Ex2Atom.p} : Set Ex2Atom)} : Set (Set Ex2Atom)) =
      (ex2ELP.epistemicReduct {⟨(.q, true)⟩}).answerSets :=
    ((ELP.isCandidateWorldView_iff ..).1 hcwv).2.1
  have hproj := (repaired_worldView_projection_iff e ex2ELP {⟨(.q, true)⟩} {Ex2Atom.p}).2
    ⟨hEq ▸ hcwv, hEq ▸ (rfl : ({Ex2Atom.p} : Set Ex2Atom) = {Ex2Atom.p})⟩
  obtain ⟨_, M, hM, hg, hv⟩ := hproj
  exact ⟨ex2ELP_noDuplicateAtoms, hcons,
    (theorem1_repaired e ex2ELP).1 hcons,
    (theorem1_literal e ex2ELP (Or.inl (le_refl 2))).1 hcons,
    M, hM, hg, hv⟩

end Papers.arxiv_2001_01089
