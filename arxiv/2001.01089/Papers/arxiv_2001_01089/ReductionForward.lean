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

public import Papers.arxiv_2001_01089.Reduction

/-!
# Forward Direction and Shared Building Blocks for Theorem 6

This module proves the shared semantic helpers and the forward direction of Theorem 6
(Section 3.1, lines 863–942) of Bichler, Morak, and Woltran (`arXiv:2001.01089`): given any
candidate world view `(Φ, ℳ)` of a finite ELP `P`, a chosen answer set `M₁ ∈ ℳ`, and falsifying
answer sets `M₂ el ∈ ℳ` for each `el ∈ Φ`, the canonical ground set `canonicalAS` is an answer set
of `reduceRepaired e P` (unconditionally for all `n : ℕ`) and of `reduceLiteral e P` whenever
`2 ≤ n ∨ P.elits = ∅`.

## Main definitions

* `redProg`: unified dispatch between `reduceRepaired` (`isRepaired = true`) and `reduceLiteral`
  (`isRepaired = false`).
* `factsSet`: exact set of ground facts forced by `factsRules e P`.
* `canonicalAS`: canonical ground answer set built from `(Φ, M₁, M₂)`.

## Main results

* `factsSet_subset_of_glReduct_model`: every GL-reduct model contains `factsSet P`.
* `mem_head_choices_of_glReduct_model`: disjunctive heads force bit assignments in any GL-reduct
  model.
* `not_rule_constraint_of_isModel`: per-rule constraint bodies cannot fire on a model of `P^Φ`.
* `not_bRedAtoms_of_isAnswerSet`: `B_red` cannot fire on an answer set of `P^Φ`.
* `canonicalAS_isAnswerSet`: forward direction of Theorem 6 for both reduction variants.
-/

public section

namespace Papers.arxiv_2001_01089

open Cslib.Logic.PL

universe u

section BaseHelpers

variable {A : Type u} {n : ℕ}

private theorem mk_eq_gAtom (a : A) :
    (⟨.atom, [.atom a]⟩ : RedGroundAtom A) = gAtom a :=
  (eq_gAtom_iff _ _).2 ⟨rfl, rfl⟩

private theorem mk_eq_gElit (l : Literal A) :
    (⟨.elit, [.lit l]⟩ : RedGroundAtom A) = gElit l :=
  (eq_gElit_iff _ _).2 ⟨rfl, rfl⟩

private theorem mk_eq_gLeq (b₁ b₂ : Bool) :
    (⟨.leq, [.bit b₁, .bit b₂]⟩ : RedGroundAtom A) = gLeq b₁ b₂ :=
  (eq_gLeq_iff _ _ _).2 ⟨rfl, rfl⟩

private theorem mk_eq_gOr (b₁ b₂ b₃ : Bool) :
    (⟨.or, [.bit b₁, .bit b₂, .bit b₃]⟩ : RedGroundAtom A) = gOr b₁ b₂ b₃ :=
  (eq_gOr_iff _ _ _ _).2 ⟨rfl, rfl⟩

private theorem mk_eq_gGuess (l : Literal A) (b : Bool) :
    (⟨.g, [.lit l, .bit b]⟩ : RedGroundAtom A) = gGuess l b :=
  (eq_gGuess_iff _ _ _).2 ⟨rfl, rfl⟩

private theorem mk_eq_gVal (ctx : RedCtx A) (a : A) (b : Bool) :
    (⟨.v ctx, [.atom a, .bit b]⟩ : RedGroundAtom A) = gVal ctx a b :=
  (eq_gVal_iff _ _ _ _).2 ⟨rfl, rfl⟩

private theorem mk_eq_gSat :
    (⟨.sat, []⟩ : RedGroundAtom A) = gSat :=
  (eq_gSat_iff _).2 ⟨rfl, rfl⟩

private theorem groundAtom_pred_contra {g₁ g₂ : RedGroundAtom A} (h : g₁ = g₂)
    (hne : g₁.pred ≠ g₂.pred) : False :=
  hne (congrArg GroundAtom.pred h)

/-- Exact set of ground facts produced by `factsRules e P`. -/
def factsSet (P : ELP A) : Set (RedGroundAtom A) :=
  { g | (∃ a : A, g = gAtom a) ∨
        (∃ el ∈ P.elits, g = gElit el.lit) ∨
        (∃ b₁ b₂ : Bool, (!b₁ || b₂) = true ∧ g = gLeq b₁ b₂) ∨
        (∃ b₁ b₂ b₃ : Bool, (b₁ || b₂) = b₃ ∧ g = gOr b₁ b₂ b₃) }

theorem mem_factsSet_iff (P : ELP A) (g : RedGroundAtom A) :
    g ∈ factsSet P ↔
      (∃ a : A, g = gAtom a) ∨
      (∃ el ∈ P.elits, g = gElit el.lit) ∨
      (∃ b₁ b₂ : Bool, (!b₁ || b₂) = true ∧ g = gLeq b₁ b₂) ∨
      (∃ b₁ b₂ b₃ : Bool, (b₁ || b₂) = b₃ ∧ g = gOr b₁ b₂ b₃) := by rfl

/-- Construct the canonical answer set of `redProg` corresponding to a candidate world view
`(Φ, AS(P^Φ))`, a chosen `M₁ ∈ AS(P^Φ)`, and chosen falsifying answer sets `M₂ el ∈ AS(P^Φ)` for
each `el ∈ Φ`. -/
def canonicalAS (isRepaired : Bool) (P : ELP A)
    (Φ : Set (EpistemicLit A)) (M₁ : Set A) (M₂ : EpistemicLit A → Set A) :
    Set (RedGroundAtom A) :=
  factsSet P ∪
  { g | ∃ el ∈ P.elits, ∃ b : Bool, (b = true ↔ el ∈ Φ) ∧ g = gGuess el.lit b } ∪
  { g | ∃ a : A, ∃ b : Bool, (b = true ↔ a ∈ M₁) ∧ g = gVal .check1 a b } ∪
  { g | ∃ el ∈ P.elits,
          (el ∈ Φ ∧ ∃ a : A, ∃ b : Bool, (b = true ↔ a ∈ M₂ el) ∧ g = gVal (.check2 el) a b) ∨
          (isRepaired = false ∧ el ∉ Φ ∧
            g = gVal (.check2 el) el.atom (falsifyingBit el)) } ∪
  { g | g = gSat ∨ ∃ a : A, ∃ b : Bool, g = gVal .check3 a b }

theorem gGuess_mem_canonicalAS_iff (isRepaired : Bool) (P : ELP A)
    (Φ : Set (EpistemicLit A)) (M₁ : Set A) (M₂ : EpistemicLit A → Set A)
    {el : EpistemicLit A} (hel : el ∈ P.elits) (b : Bool) :
    gGuess el.lit b ∈ canonicalAS isRepaired P Φ M₁ M₂ ↔ (b = true ↔ el ∈ Φ) := by
  constructor
  · intro h
    rcases h with (((h | h) | h) | h) | h
    · rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;>
        exact (groundAtom_pred_contra h (by simp)).elim
    · rcases h with ⟨el', _, b', hb', hEq⟩
      rw [eq_gGuess_iff] at hEq
      simp only [gGuess_pred, gGuess_args, List.cons.injEq, RedDom.lit.injEq, RedDom.bit.injEq,
        and_true, true_and] at hEq
      have helEq : el = el' := by cases el; cases el'; cases hEq.1; rfl
      subst helEq
      exact hEq.2 ▸ hb'
    · rcases h with ⟨_, _, _, h⟩; exact (groundAtom_pred_contra h (by simp)).elim
    · rcases h with ⟨_, _, ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩⟩ <;>
        exact (groundAtom_pred_contra h (by simp)).elim
    · rcases h with h | ⟨_, _, h⟩ <;> exact (groundAtom_pred_contra h (by simp)).elim
  · intro hb
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨el, hel, b, hb, rfl⟩)))

theorem gVal_check1_mem_canonicalAS_iff (isRepaired : Bool) (P : ELP A)
    (Φ : Set (EpistemicLit A)) (M₁ : Set A) (M₂ : EpistemicLit A → Set A)
    (a : A) (b : Bool) :
    gVal .check1 a b ∈ canonicalAS isRepaired P Φ M₁ M₂ ↔ (b = true ↔ a ∈ M₁) := by
  constructor
  · intro h
    rcases h with (((h | h) | h) | h) | h
    · rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;>
        exact (groundAtom_pred_contra h (by simp)).elim
    · rcases h with ⟨_, _, _, _, h⟩; exact (groundAtom_pred_contra h (by simp)).elim
    · rcases h with ⟨a', b', hb, hEq⟩
      rw [eq_gVal_iff] at hEq
      simp only [gVal_pred, gVal_args, List.cons.injEq, RedDom.atom.injEq, RedDom.bit.injEq,
        and_true, true_and] at hEq
      exact hEq.1 ▸ hEq.2 ▸ hb
    · rcases h with ⟨_, _, ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩⟩ <;>
        exact (groundAtom_pred_contra h (by simp)).elim
    · rcases h with h | ⟨_, _, h⟩ <;> exact (groundAtom_pred_contra h (by simp)).elim
  · intro hb
    exact Or.inl (Or.inl (Or.inr ⟨a, b, hb, rfl⟩))

end BaseHelpers

section ProgramBase

variable {A : Type u} [DecidableEq A] {n : ℕ}

/-- Unified view of the two reduction variants: `isRepaired = true` gives `reduceRepaired`,
`isRepaired = false` gives `reduceLiteral`. -/
def redProg (isRepaired : Bool) (e : Fin n ≃ A) (P : ELP A) : RedNGProgram A :=
  if isRepaired then reduceRepaired e P else reduceLiteral e P

@[simp]
theorem redProg_true (e : Fin n ≃ A) (P : ELP A) :
    redProg true e P = reduceRepaired e P := by rfl

@[simp]
theorem redProg_false (e : Fin n ≃ A) (P : ELP A) :
    redProg false e P = reduceLiteral e P := by rfl

theorem mem_redProg_rules_iff (isRepaired : Bool) (e : Fin n ≃ A) (P : ELP A)
    (r : RedNGRule A) :
    r ∈ (redProg isRepaired e P).rules ↔
      r ∈ factsRules e P ∨ r ∈ guessRules ∨
      r ∈ (if isRepaired then check1RulesRepaired e P else check1RulesLiteral e P) ∨
      r ∈ (if isRepaired then check2RulesRepaired e P else check2RulesLiteral e P) ∨
      r ∈ (if isRepaired then check3RulesRepaired e P else check3RulesLiteral e P) := by
  cases isRepaired
  · simp only [redProg_false, reduceLiteral_rules, List.mem_append, Bool.false_eq_true, ↓reduceIte]
    tauto
  · simp only [redProg_true, reduceRepaired_rules, List.mem_append, ↓reduceIte]
    tauto

/-- Every ground fact in `factsSet P` is forced by `factsRules e P` in any model of the GL-reduct
(hence also in any model of the program). -/
theorem factsSet_subset_of_glReduct_model {isRepaired : Bool} {e : Fin n ≃ A} {P : ELP A}
    {I N : Set (RedGroundAtom A)}
    (hN : N ∈ ((redProg isRepaired e P).groundRed.glReduct I).models) :
    factsSet P ⊆ N := by
  have hmem : ∀ r ∈ factsRules e P, r ∈ (redProg isRepaired e P).rules := fun r hr ↦
    (mem_redProg_rules_iff isRepaired e P r).2 (Or.inl hr)
  have hfact : ∀ a : RedNGAtom A, ∀ ga : RedGroundAtom A,
      ngFact a ∈ factsRules e P →
      a.eval RedDom.ofBit RedDom.asBit (fun _ ↦ .bit false) = some ga → ga ∈ N := by
    intro a ga hrf ha
    have hgr : (ngFact a).groundWith RedDom.ofBit RedDom.asBit (fun _ ↦ .bit false) =
        some ⟨[ga], [], []⟩ :=
      (ngFact_groundWith_eq_some_iff a _ _).2 ⟨ga, ha, rfl⟩
    have hmod := (RedNGProgram.mem_groundRed_glReduct_models_iff ..).1 hN _ (hmem _ hrf) _ _ hgr
      (by simp) (by simp)
    simpa using hmod
  rintro g (⟨a, rfl⟩ | ⟨el, hel, rfl⟩ | ⟨b₁, b₂, hle, rfl⟩ | ⟨b₁, b₂, b₃, hor, rfl⟩)
  · apply hfact (ngAtom (.const (.atom a))) (gAtom a)
    · exact (mem_factsRules_iff e P _).2 (Or.inl ⟨e.symm a, by simp⟩)
    · exact eval_ngAtom_const _ a
  · apply hfact (ngElit (.const (.lit el.lit))) (gElit el.lit)
    · exact (mem_factsRules_iff e P _).2
        (Or.inr (Or.inl ⟨el, (mem_distinctElits_iff P el).2 hel, rfl⟩))
    · exact eval_ngElit_const _ el.lit
  · apply hfact (ngLeq (bitTerm b₁) (bitTerm b₂)) (gLeq b₁ b₂)
    · rw [mem_factsRules_iff]
      cases b₁ <;> cases b₂ <;> simp at hle ⊢
    · exact eval_ngLeq_bit (eval_bitTerm ..) (eval_bitTerm ..)
  · apply hfact (ngOr (bitTerm b₁) (bitTerm b₂) (bitTerm b₃)) (gOr b₁ b₂ b₃)
    · rw [mem_factsRules_iff]
      cases b₁ <;> cases b₂ <;> cases b₃ <;> simp at hor ⊢
    · exact eval_ngOr_bit (eval_bitTerm ..) (eval_bitTerm ..) (eval_bitTerm ..)

omit [DecidableEq A] in
private theorem groundWith_hValHead_rule (ctx : RedCtx A) (a : A) :
    (⟨hValHead ctx, [ngAtom (.var .atomArg)], []⟩ : RedNGRule A).groundWith
      RedDom.ofBit RedDom.asBit (fun _ ↦ .atom a) =
      some ⟨[gVal ctx a true, gVal ctx a false], [gAtom a], []⟩ := by
  rw [NGRule.groundWith_eq_some_iff]
  refine ⟨mapM_eval_hValHead_atom ctx rfl, ?_, rfl⟩
  have h1 := eval_ngAtom_atom (θ := fun _ : RedVar A ↦ RedDom.atom a) (t := .var .atomArg)
    (a := a) (by simp)
  simp [h1]

/-- In any model `N` of `(redProg ...).groundRed.glReduct I`, disjunctive heads force at least one
bit for each `g(el.lit, _)`, `v_check1(a, _)`, `v_check2(a, _)` (when `g(el.lit, true) ∈ N`),
`v_check2(el.atom, falsifyingBit el)`, and `v_check3(a, _)`. -/
theorem mem_head_choices_of_glReduct_model {isRepaired : Bool} {e : Fin n ≃ A} {P : ELP A}
    {I N : Set (RedGroundAtom A)}
    (hN : N ∈ ((redProg isRepaired e P).groundRed.glReduct I).models) :
    (∀ el ∈ P.elits, gGuess el.lit true ∈ N ∨ gGuess el.lit false ∈ N) ∧
    (∀ a : A, gVal .check1 a true ∈ N ∨ gVal .check1 a false ∈ N) ∧
    (∀ el ∈ P.elits, gGuess el.lit true ∈ N →
      ∀ a : A, gVal (.check2 el) a true ∈ N ∨ gVal (.check2 el) a false ∈ N) ∧
    (∀ el ∈ P.elits, (isRepaired = false ∨ gGuess el.lit true ∈ N) →
      gVal (.check2 el) el.atom (falsifyingBit el) ∈ N) ∧
    (∀ a : A, gVal .check3 a true ∈ N ∨ gVal .check3 a false ∈ N) := by
  have hfacts : factsSet P ⊆ N := factsSet_subset_of_glReduct_model hN
  have hstep := (RedNGProgram.mem_groundRed_glReduct_models_iff ..).1 hN
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro el hel
    have hr : ⟨[ngGuess (.var .litArg) (bitTerm true), ngGuess (.var .litArg) (bitTerm false)],
        [ngElit (.var .litArg)], []⟩ ∈ (redProg isRepaired e P).rules :=
      (mem_redProg_rules_iff isRepaired e P _).2 (Or.inr (Or.inl ((mem_guessRules_iff _).2 rfl)))
    let θ : RedVar A → RedDom A := fun _ ↦ .lit el.lit
    have hgr : (⟨[ngGuess (.var .litArg) (bitTerm true), ngGuess (.var .litArg) (bitTerm false)],
        [ngElit (.var .litArg)], []⟩ : RedNGRule A).groundWith RedDom.ofBit RedDom.asBit θ =
        some ⟨[gGuess el.lit true, gGuess el.lit false], [gElit el.lit], []⟩ := by
      rw [NGRule.groundWith_eq_some_iff]
      have h1 := eval_ngGuess_lit_bit (θ := θ) (t₁ := .var .litArg) (l := el.lit) (b := true)
        (by simp [θ]) (eval_bitTerm θ true)
      have h2 := eval_ngGuess_lit_bit (θ := θ) (t₁ := .var .litArg) (l := el.lit) (b := false)
        (by simp [θ]) (eval_bitTerm θ false)
      have h3 := eval_ngElit_lit (θ := θ) (t := .var .litArg) (l := el.lit) (by simp [θ])
      simp [h1, h2, h3]
    have hres := hstep _ hr θ _ hgr (by simp) (by
      intro a ha; simp only [List.mem_singleton] at ha; subst ha
      exact hfacts (Or.inr (Or.inl ⟨el, hel, rfl⟩)))
    simpa using hres
  · intro a
    have hr : ⟨hValHead .check1, [ngAtom (.var .atomArg)], []⟩ ∈
        (redProg isRepaired e P).rules := by
      apply (mem_redProg_rules_iff isRepaired e P _).2
      right; right; left
      cases isRepaired
      · exact (mem_check1RulesLiteral_iff e P _).2 (Or.inl rfl)
      · exact (mem_check1RulesRepaired_iff e P _).2 (Or.inl rfl)
    have hres := hstep _ hr _ _ (groundWith_hValHead_rule .check1 a) (by simp) (by
      intro x hx; simp only [List.mem_singleton] at hx; subst hx
      exact hfacts (Or.inl ⟨a, rfl⟩))
    simpa using hres
  · intro el hel hgTrue a
    have helMem : el ∈ distinctElits P := (mem_distinctElits_iff P el).2 hel
    have hr : ⟨hValHead (.check2 el),
        [ngAtom (.var .atomArg), ngGuess (.const (.lit el.lit)) (bitTerm true)], []⟩ ∈
        (redProg isRepaired e P).rules := by
      apply (mem_redProg_rules_iff isRepaired e P _).2
      right; right; right; left
      cases isRepaired
      · exact (mem_check2RulesLiteral_iff e P _).2 ⟨el, helMem, Or.inl rfl⟩
      · exact (mem_check2RulesRepaired_iff e P _).2 ⟨el, helMem, Or.inl rfl⟩
    let θ : RedVar A → RedDom A := fun _ ↦ .atom a
    have hgr : (⟨hValHead (.check2 el),
        [ngAtom (.var .atomArg), ngGuess (.const (.lit el.lit)) (bitTerm true)], []⟩ :
        RedNGRule A).groundWith RedDom.ofBit RedDom.asBit θ =
        some ⟨[gVal (.check2 el) a true, gVal (.check2 el) a false],
          [gAtom a, gGuess el.lit true], []⟩ := by
      rw [NGRule.groundWith_eq_some_iff]
      have h3 := eval_ngAtom_atom (θ := θ) (t := .var .atomArg) (a := a) (by simp [θ])
      have h4 := eval_ngGuess_lit_bit (NGTerm.eval_const RedDom.ofBit RedDom.asBit θ (.lit el.lit))
        (eval_bitTerm θ true)
      refine ⟨mapM_eval_hValHead_atom (.check2 el) rfl, ?_, rfl⟩
      simp [h3, h4]
    have hres := hstep _ hr θ _ hgr (by simp) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hfacts (Or.inl ⟨a, rfl⟩)
      · exact hgTrue)
    simpa using hres
  · intro el hel hcond
    have helMem : el ∈ distinctElits P := (mem_distinctElits_iff P el).2 hel
    let θ : RedVar A → RedDom A := fun _ ↦ .bit false
    have h1 := eval_ngVal_atom_bit (ctx := .check2 el)
      (NGTerm.eval_const RedDom.ofBit RedDom.asBit θ (.atom el.atom))
      (eval_bitTerm θ (falsifyingBit el))
    cases isRepaired
    · have hr : ngFact (ngVal (.check2 el) (.const (.atom el.atom))
          (bitTerm (falsifyingBit el))) ∈ (redProg false e P).rules :=
        (mem_redProg_rules_iff false e P _).2 (Or.inr (Or.inr (Or.inr (Or.inl
          ((mem_check2RulesLiteral_iff e P _).2 ⟨el, helMem, Or.inr (Or.inl rfl)⟩)))))
      have hgr := (ngFact_groundWith_eq_some_iff _ θ
        ⟨[gVal (.check2 el) el.atom (falsifyingBit el)], [], []⟩).2 ⟨_, h1, rfl⟩
      simpa using hstep _ hr θ _ hgr (by simp) (by simp)
    · have hgTrue : gGuess el.lit true ∈ N := hcond.resolve_left (by decide)
      have hr : ⟨[ngVal (.check2 el) (.const (.atom el.atom)) (bitTerm (falsifyingBit el))],
          [ngGuess (.const (.lit el.lit)) (bitTerm true)], []⟩ ∈ (redProg true e P).rules :=
        (mem_redProg_rules_iff true e P _).2 (Or.inr (Or.inr (Or.inr (Or.inl
          ((mem_check2RulesRepaired_iff e P _).2 ⟨el, helMem, Or.inr (Or.inl rfl)⟩)))))
      have h2 := eval_ngGuess_lit_bit (NGTerm.eval_const RedDom.ofBit RedDom.asBit θ (.lit el.lit))
        (eval_bitTerm θ true)
      have hgr : (⟨[ngVal (.check2 el) (.const (.atom el.atom)) (bitTerm (falsifyingBit el))],
          [ngGuess (.const (.lit el.lit)) (bitTerm true)], []⟩ : RedNGRule A).groundWith
          RedDom.ofBit RedDom.asBit θ =
          some ⟨[gVal (.check2 el) el.atom (falsifyingBit el)], [gGuess el.lit true], []⟩ := by
        rw [NGRule.groundWith_eq_some_iff]
        simp [h1, h2]
      have hres := hstep _ hr θ _ hgr (by simp) (by
        intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hgTrue)
      simpa using hres
  · intro a
    have hr : ⟨hValHead .check3, [ngAtom (.var .atomArg)], []⟩ ∈
        (redProg isRepaired e P).rules := by
      apply (mem_redProg_rules_iff isRepaired e P _).2
      right; right; right; right
      cases isRepaired
      · exact (mem_check3RulesLiteral_iff e P _).2 (Or.inl rfl)
      · exact (mem_check3RulesRepaired_iff e P _).2 (Or.inl rfl)
    have hres := hstep _ hr _ _ (groundWith_hValHead_rule .check3 a) (by simp) (by
      intro x hx; simp only [List.mem_singleton] at hx; subst hx
      exact hfacts (Or.inl ⟨a, rfl⟩))
    simpa using hres

end ProgramBase

section EvalHelpers

variable {A : Type u} {n : ℕ}

/-- `bValAtoms e ctx` holds in `I` under `θ` iff for all `a`,
`⟨.v ctx, [.atom a, θ (.x a)]⟩ ∈ I`. -/
theorem eval_bValAtoms_iff (e : Fin n ≃ A) (ctx : RedCtx A)
    {I : Set (RedGroundAtom A)} {θ : RedVar A → RedDom A} {gs : List (RedGroundAtom A)}
    (heval : (bValAtoms e ctx).mapM (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gs) :
    (∀ g ∈ gs, g ∈ I) ↔ ∀ a : A, (⟨.v ctx, [.atom a, θ (.x a)]⟩ : RedGroundAtom A) ∈ I := by
  have hgs : gs = (List.finRange n).map fun i ↦ ⟨.v ctx, [.atom (e i), θ (.x (e i))]⟩ :=
    Option.some.inj (heval.symm.trans (mapM_eval_bValAtoms e ctx θ))
  subst hgs
  constructor
  · intro hmem a
    refine hmem _ (List.mem_map.2 ⟨e.symm a, List.mem_finRange _, ?_⟩)
    simp
  · intro hval g hg
    rcases List.mem_map.1 hg with ⟨i, _, rfl⟩
    exact hval (e i)

/-- Completeness of `bValAtoms e ctx` when `gVal ctx a (X a) ∈ I`. -/
theorem bValAtoms_complete (e : Fin n ≃ A) (ctx : RedCtx A)
    {I : Set (RedGroundAtom A)} {X : A → Bool} {θ : RedVar A → RedDom A}
    (hX : ∀ a, θ (.x a) = .bit (X a)) (hmem : ∀ a, gVal ctx a (X a) ∈ I) :
    ∃ gs, (bValAtoms e ctx).mapM (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gs ∧
      ∀ g ∈ gs, g ∈ I := by
  refine ⟨_, mapM_eval_bValAtoms e ctx θ, ?_⟩
  rw [eval_bValAtoms_iff e ctx (mapM_eval_bValAtoms e ctx θ)]
  intro a
  rw [hX a, mk_eq_gVal]
  exact hmem a

/-- `bValRuleAtoms ctx r` holds in `I` under `θ` iff for every `a ∈ r.atoms`,
`⟨.v ctx, [.atom a, θ (.x a)]⟩ ∈ I`. -/
theorem eval_bValRuleAtoms_iff (ctx : RedCtx A) (r : ElpRule A)
    {I : Set (RedGroundAtom A)} {θ : RedVar A → RedDom A} {gs : List (RedGroundAtom A)}
    (heval : (bValRuleAtoms ctx r).mapM (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gs) :
    (∀ g ∈ gs, g ∈ I) ↔ ∀ a ∈ r.atoms, (⟨.v ctx, [.atom a, θ (.x a)]⟩ : RedGroundAtom A) ∈ I := by
  have hgs : gs = r.atoms.map fun x ↦ ⟨.v ctx, [.atom x, θ (.x x)]⟩ :=
    Option.some.inj (heval.symm.trans (mapM_eval_bValRuleAtoms ctx r θ))
  subst hgs
  constructor
  · intro hmem a ha
    exact hmem _ (List.mem_map.2 ⟨a, ha, rfl⟩)
  · intro hval g hg
    rcases List.mem_map.1 hg with ⟨a, ha, rfl⟩
    exact hval a ha

/-- Completeness of `bValRuleAtoms ctx r` when `gVal ctx a (X a) ∈ I`. -/
theorem bValRuleAtoms_complete (ctx : RedCtx A) (r : ElpRule A)
    {I : Set (RedGroundAtom A)} {X : A → Bool} {θ : RedVar A → RedDom A}
    (hX : ∀ a, θ (.x a) = .bit (X a)) (hmem : ∀ a, gVal ctx a (X a) ∈ I) :
    ∃ gs, (bValRuleAtoms ctx r).mapM (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gs ∧
      ∀ g ∈ gs, g ∈ I := by
  refine ⟨_, mapM_eval_bValRuleAtoms ctx r θ, ?_⟩
  rw [eval_bValRuleAtoms_iff ctx r (mapM_eval_bValRuleAtoms ctx r θ)]
  intro a _
  rw [hX a, mk_eq_gVal]
  exact hmem a

/-- Every `RedVar.x b` variable occurring in `bSatAtoms idx RedVar.x RedVar.x (bitTerm false) r`
belongs to `r.atoms`. -/
private theorem bSatAtoms_x_var_mem_atoms (idx : ℕ) (r : ElpRule A)
    {a : RedNGAtom A} (ha : a ∈ bSatAtoms idx RedVar.x RedVar.x (bitTerm false) r)
    {b : A} (hv : RedVar.x b ∈ a.vars) : b ∈ r.atoms := by
  have hchainVars : ∀ (ds : List (RuleDisjunct A)) (j : ℕ) (prev : RedTerm A),
      (∀ b', RedVar.x b' ∈ prev.vars → b' ∈ r.atoms) →
      (∀ d ∈ ds, ∀ b', (d = .headAtom b' ∨ ∃ be, d = .bodyElem be ∧ be.atom = b') →
        b' ∈ r.atoms) →
      ∀ a' ∈ bSatChain idx RedVar.x RedVar.x (bitTerm false) j prev ds,
      RedVar.x b ∈ a'.vars → b ∈ r.atoms := by
    intro ds
    induction ds with
    | nil =>
      intro j prev hprev _ a' ha' hvb
      simp only [bSatChain_nil, List.mem_singleton] at ha'
      subst ha'
      simp only [ngOr_vars, bitTerm_vars, List.append_nil] at hvb
      exact hprev b hvb
    | cons d rest ih =>
      intro j prev hprev hds a' ha' hvb
      have hstepVars : ∀ (next : RedTerm A),
          (∀ b', RedVar.x b' ∈ next.vars → b' ∈ r.atoms) →
          ∀ x ∈ bSatStepAtoms idx j RedVar.x RedVar.x prev next d,
          RedVar.x b ∈ x.vars → b ∈ r.atoms := by
        intro next hnext x hx hvx
        cases d with
        | headAtom c =>
          simp only [bSatStepAtoms_headAtom, List.mem_singleton] at hx
          subst hx
          simp only [ngOr_vars, List.mem_append, NGTerm.vars_var, List.mem_singleton,
            RedVar.x.injEq] at hvx
          rcases hvx with h1 | rfl | h2
          · exact hprev b h1
          · exact hds (.headAtom b) (List.mem_cons_self ..) b (Or.inl rfl)
          · exact hnext b h2
        | bodyElem be =>
          cases be with
          | lit l =>
            rcases l with ⟨c, pol⟩
            cases pol <;>
            · simp only [bSatStepAtoms_lit_neg, bSatStepAtoms_lit_pos, List.mem_singleton] at hx
              subst hx
              simp only [ngOr_vars, List.mem_append, NGTerm.vars_oneSub, NGTerm.vars_var,
                List.mem_singleton, RedVar.x.injEq] at hvx
              rcases hvx with h1 | rfl | h2
              · exact hprev b h1
              · exact hds _ (List.mem_cons_self ..) b (Or.inr ⟨_, rfl, by simp⟩)
              · exact hnext b h2
          | epistemic el =>
            rcases el with ⟨⟨c, pol⟩⟩
            cases pol <;>
            · simp only [bSatStepAtoms_epistemic_neg, bSatStepAtoms_epistemic_pos,
                List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl
              · simp at hvx
              · simp only [ngOr_vars, List.mem_append, NGTerm.vars_oneSub, NGTerm.vars_var,
                  List.mem_singleton, reduceCtorEq, false_or, or_false, RedVar.x.injEq] at hvx
                subst hvx
                exact hds _ (List.mem_cons_self ..) b (Or.inr ⟨_, rfl, by simp⟩)
              · simp only [ngOr_vars, List.mem_append, NGTerm.vars_oneSub, NGTerm.vars_var,
                  List.mem_singleton, reduceCtorEq, false_or] at hvx
                rcases hvx with h1 | h2
                · exact hprev b h1
                · exact hnext b h2
          | negEpistemic el =>
            rcases el with ⟨⟨c, pol⟩⟩
            cases pol <;>
            · simp only [bSatStepAtoms_negEpistemic_neg, bSatStepAtoms_negEpistemic_pos,
                List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl
              · simp at hvx
              · simp only [ngOr_vars, List.mem_append, NGTerm.vars_var, List.mem_singleton,
                  reduceCtorEq, or_false] at hvx
                exact hprev b hvx
              · simp only [ngOr_vars, List.mem_append, NGTerm.vars_oneSub, NGTerm.vars_var,
                  List.mem_singleton, reduceCtorEq, false_or, RedVar.x.injEq] at hvx
                rcases hvx with rfl | h2
                · exact hds _ (List.mem_cons_self ..) b (Or.inr ⟨_, rfl, by simp⟩)
                · exact hnext b h2
      cases rest with
      | nil =>
        rw [bSatChain_singleton] at ha'
        exact hstepVars (bitTerm false) (by simp) a' ha' hvb
      | cons d' rest' =>
        rw [bSatChain_cons_cons, List.mem_append] at ha'
        rcases ha' with hleft | hright
        · exact hstepVars _ (by simp) a' hleft hvb
        · exact ih (j + 1) _ (by simp) (fun y hy ↦ hds y (List.mem_cons_of_mem _ hy)) a' hright hvb
  rw [bSatAtoms_eq_chain] at ha
  apply hchainVars r.disjuncts 0 (bitTerm false) (by simp) _ a ha hv
  intro d hd b' hb'
  rw [ElpRule.mem_atoms_iff]
  rw [ElpRule.mem_disjuncts_iff] at hd
  rcases hd with ⟨c, hc, rfl⟩ | ⟨be, hbe, rfl⟩
  · rcases hb' with h | ⟨_, h, _⟩
    · cases h; exact Or.inl hc
    · cases h
  · rcases hb' with h | ⟨be', h, hat⟩
    · cases h
    · cases h; exact Or.inr ⟨be, hbe, hat⟩

/-- Per-rule constraint body (`B_val` + `B_sat(X, X, 0)`) cannot fire in `I` when `v_ctx` encodes a
model `M_ctx` of `P.epistemicReduct Φ` (whether `B_val` is full or rule-scoped). -/
theorem not_rule_constraint_of_isModel (e : Fin n ≃ A) {P : ELP A} {Φ : Set (EpistemicLit A)}
    {I : Set (RedGroundAtom A)} (hI : HasBaseTables P Φ I)
    (ctx : RedCtx A) {M_ctx : Set A} (hMod : M_ctx ∈ (P.epistemicReduct Φ).models)
    (hVctx : ∀ a d, (⟨.v ctx, [.atom a, d]⟩ : RedGroundAtom A) ∈ I →
      ∃ b : Bool, d = .bit b ∧ (b = true ↔ a ∈ M_ctx))
    {r : ElpRule A} {idx : ℕ} (hr : r ∈ P.rules)
    (useRuleScope : Bool) {θ : RedVar A → RedDom A} {gs : List (RedGroundAtom A)}
    (hev : ((if useRuleScope then bValRuleAtoms ctx r else bValAtoms e ctx) ++
      bSatAtoms idx RedVar.x RedVar.x (bitTerm false) r).mapM
      (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gs)
    (hmem : ∀ g ∈ gs, g ∈ I) : False := by
  classical
  obtain ⟨g1, g2, h1, h2, rfl⟩ := (NGRule.list_mapM_eval_append_iff _ _ _).1 hev
  have h1mem : ∀ g ∈ g1, g ∈ I := fun g hg ↦ hmem g (List.mem_append_left _ hg)
  have h2mem : ∀ g ∈ g2, g ∈ I := fun g hg ↦ hmem g (List.mem_append_right _ hg)
  let X : A → Bool := fun a ↦ decide (a ∈ M_ctx)
  have hXon : ∀ a ∈ r.atoms, θ (.x a) = .bit (X a) := by
    intro a ha
    have hInI : (⟨.v ctx, [.atom a, θ (.x a)]⟩ : RedGroundAtom A) ∈ I := by
      cases useRuleScope
      · exact (eval_bValAtoms_iff e ctx h1).1 h1mem a
      · exact (eval_bValRuleAtoms_iff ctx r h1).1 h1mem a ha
    obtain ⟨b, hbEq, hbIff⟩ := hVctx a _ hInI
    have hbe : b = X a := Bool.eq_iff_iff.2 (hbIff.trans (by simp [X]))
    exact hbEq.trans (congrArg RedDom.bit hbe)
  let θ' : RedVar A → RedDom A := fun v ↦
    match v with
    | .x a => .bit (X a)
    | _ => θ v
  have hArgsEq : ∀ ts : List (RedTerm A), (∀ t ∈ ts, ∀ v ∈ t.vars, θ' v = θ v) →
      ts.mapM (NGTerm.eval RedDom.ofBit RedDom.asBit θ') =
      ts.mapM (NGTerm.eval RedDom.ofBit RedDom.asBit θ) := by
    intro ts hts
    induction ts with
    | nil => rfl
    | cons t rest ih =>
      simp only [List.mapM_cons, NGTerm.eval_congr (hts t (List.mem_cons_self ..)),
        ih (fun u hu ↦ hts u (List.mem_cons_of_mem _ hu))]
  have hEqOn : ∀ a ∈ bSatAtoms idx RedVar.x RedVar.x (bitTerm false) r,
      a.eval RedDom.ofBit RedDom.asBit θ' = a.eval RedDom.ofBit RedDom.asBit θ := by
    intro a ha
    have hvarsSub : ∀ v ∈ a.vars, θ' v = θ v := by
      intro v hv
      cases v with
      | x b => exact (hXon b (bSatAtoms_x_var_mem_atoms idx r ha hv)).symm
      | _ => rfl
    have hargsEq : a.args.mapM (NGTerm.eval RedDom.ofBit RedDom.asBit θ') =
        a.args.mapM (NGTerm.eval RedDom.ofBit RedDom.asBit θ) :=
      hArgsEq a.args fun t ht v hv ↦
        hvarsSub v (by rw [NGAtom.vars_mk]; exact List.mem_flatMap.2 ⟨t, ht, hv⟩)
    cases h1e : a.eval RedDom.ofBit RedDom.asBit θ with
    | none =>
      cases h2e : a.eval RedDom.ofBit RedDom.asBit θ' with
      | none => rfl
      | some g' =>
        exfalso
        rw [NGAtom.eval_eq_some_iff] at h2e
        have h1' : a.eval RedDom.ofBit RedDom.asBit θ = some g' :=
          (NGAtom.eval_eq_some_iff ..).2 ⟨h2e.1, hargsEq ▸ h2e.2⟩
        rw [h1e] at h1'; cases h1'
    | some g =>
      rw [NGAtom.eval_eq_some_iff] at h1e ⊢
      exact ⟨h1e.1, hargsEq.trans h1e.2⟩
  have h2' : (bSatAtoms idx RedVar.x RedVar.x (bitTerm false) r).mapM
      (NGAtom.eval RedDom.ofBit RedDom.asBit θ') = some g2 := by
    have hmap : ∀ l : List (RedNGAtom A),
        (∀ a ∈ l, a.eval RedDom.ofBit RedDom.asBit θ' = a.eval RedDom.ofBit RedDom.asBit θ) →
        l.mapM (NGAtom.eval RedDom.ofBit RedDom.asBit θ') =
        l.mapM (NGAtom.eval RedDom.ofBit RedDom.asBit θ) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.mapM_cons, hl x (List.mem_cons_self ..),
          ih (fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))]
    rw [hmap _ hEqOn, h2]
  have hiff := bSatAtoms_sound hI (fun _ h ↦ h) (X := X) (Y := X) (θ := θ')
    (fun _ ↦ rfl) (fun _ ↦ rfl) hr h2' h2mem
  have hXeq : {a | X a = true} = M_ctx := by ext a; simp [X]
  rw [hXeq] at hiff
  have hsat : (r.reduct Φ).IsModel M_ctx := (ELP.mem_epistemicReduct_models_iff ..).1 hMod r hr
  have := hiff.2 (fun _ ↦ hsat)
  cases this

/-- Completeness of `allRulesBSat P` under `redWitnessSubst` when `Y ⊂ X` models
`(P.epistemicReduct Φ).flpReduct X`. -/
private theorem allRulesBSat_complete (e : Fin n ≃ A) {P : ELP A} {Φ : Set (EpistemicLit A)}
    {Φb : EpistemicLit A → Bool} (hΦ : ∀ el, Φb el = true ↔ el ∈ Φ)
    {I : Set (RedGroundAtom A)} (hI : HasBaseTables P Φ I)
    {X Y : A → Bool} (hYX : ∀ a, Y a = true → X a = true)
    (hYmod : {a | Y a = true} ∈ ((P.epistemicReduct Φ).flpReduct {a | X a = true}).models) :
    ∃ gs, (allRulesBSat P).mapM
        (NGAtom.eval RedDom.ofBit RedDom.asBit (redWitnessSubst e P Φb X Y)) = some gs ∧
      ∀ g ∈ gs, g ∈ I := by
  have hYrules := (ELP.mem_epistemicReduct_flpReduct_models_iff ..).1 hYmod
  rw [exists_mapM_eval_allRulesBSat_subset_iff]
  rintro ⟨r, idx⟩ hmem
  have hidx : P.rules[idx]? = some r := List.mem_zipIdx_iff_getElem?.1 hmem
  have hr : r ∈ P.rules := List.mem_of_getElem? hidx
  have hfin : true = true ↔
      ((r.reduct Φ).BodyHolds {a | X a = true} → (r.reduct Φ).IsModel {a | Y a = true}) :=
    ⟨fun _ ↦ hYrules r hr, fun _ ↦ rfl⟩
  exact bSatAtoms_complete e hΦ hI hidx hYX
    (varX := RedVar.x) (varY := RedVar.y) (fun _ ↦ by simp) (fun _ ↦ by simp) hfin

/-- Soundness of `allRulesBSat P`: if all atoms hold in `I` under `θ` encoding `(X, Y)` with
`Y ⊆ X`, then `{a | Y a = true}` models `(P.epistemicReduct Φ).flpReduct {a | X a = true}`. -/
private theorem allRulesBSat_sound {P : ELP A} {Φ : Set (EpistemicLit A)}
    {I : Set (RedGroundAtom A)} (hI : HasBaseTables P Φ I)
    {X Y : A → Bool} (hYX : ∀ a, Y a = true → X a = true) {θ : RedVar A → RedDom A}
    (hX : ∀ a, θ (.x a) = .bit (X a)) (hY : ∀ a, θ (.y a) = .bit (Y a))
    {gs : List (RedGroundAtom A)}
    (heval : (allRulesBSat P).mapM (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gs)
    (hmem : ∀ g ∈ gs, g ∈ I) :
    {a | Y a = true} ∈ ((P.epistemicReduct Φ).flpReduct {a | X a = true}).models := by
  have hall := (exists_mapM_eval_allRulesBSat_subset_iff P θ I).1 ⟨gs, heval, hmem⟩
  rw [ELP.mem_epistemicReduct_flpReduct_models_iff]
  intro r hr
  obtain ⟨idx, hidx, hrEq⟩ := List.mem_iff_getElem.1 hr
  have hmemZip : (r, idx) ∈ P.rules.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp [List.getElem?_eq_getElem hidx, hrEq]
  obtain ⟨gsr, hgsr, hgsrI⟩ := hall (r, idx) hmemZip
  exact (bSatAtoms_sound hI hYX hX hY hr hgsr hgsrI).1 rfl

/-- `bRedAtoms e ctx P` cannot be satisfied in `I` when `v_ctx` encodes an answer set
`M_ctx ∈ (P.epistemicReduct Φ).answerSets`. -/
theorem not_bRedAtoms_of_isAnswerSet (e : Fin n ≃ A) (ctx : RedCtx A)
    {P : ELP A} {Φ : Set (EpistemicLit A)} {I : Set (RedGroundAtom A)} (hI : HasBaseTables P Φ I)
    {M_ctx : Set A} (hMas : (P.epistemicReduct Φ).IsAnswerSet M_ctx)
    (hV : ∀ a d, (⟨.v ctx, [.atom a, d]⟩ : RedGroundAtom A) ∈ I →
      ∃ b : Bool, d = .bit b ∧ (b = true ↔ a ∈ M_ctx))
    {θ : RedVar A → RedDom A} {gs : List (RedGroundAtom A)}
    (heval : (bRedAtoms e ctx P).mapM (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gs)
    (hmem : ∀ g ∈ gs, g ∈ I) : False := by
  classical
  rw [bRedAtoms_eq_append] at heval
  obtain ⟨g12, g3, h12, h3, rfl⟩ := (NGRule.list_mapM_eval_append_iff _ _ _).1 heval
  obtain ⟨g1, g2, h1, h2, rfl⟩ := (NGRule.list_mapM_eval_append_iff _ _ _).1 h12
  have h1mem : ∀ g ∈ g1, g ∈ I :=
    fun g hg ↦ hmem g (List.mem_append_left _ (List.mem_append_left _ hg))
  have h2mem : ∀ g ∈ g2, g ∈ I :=
    fun g hg ↦ hmem g (List.mem_append_left _ (List.mem_append_right _ hg))
  have h3mem : ∀ g ∈ g3, g ∈ I :=
    fun g hg ↦ hmem g (List.mem_append_right _ hg)
  have hval := (eval_bValAtoms_iff e ctx h1).1 h1mem
  let X : A → Bool := fun a ↦ decide (a ∈ M_ctx)
  have hX : ∀ a, θ (.x a) = .bit (X a) := by
    intro a
    obtain ⟨b, hbEq, hbIff⟩ := hV a (θ (.x a)) (hval a)
    have hbe : b = X a := Bool.eq_iff_iff.2 (hbIff.trans (by simp [X]))
    exact hbEq.trans (congrArg RedDom.bit hbe)
  have hYbit : ∀ a, ∃ b : Bool, θ (.y a) = .bit b := by
    intro a
    have hatom : ngLeq (.var (.y a)) (.var (.x a)) ∈ bSsAtoms e := mem_bSsAtoms_leq e a
    have hev := eval_ngLeq_of_eval (NGTerm.eval_var RedDom.ofBit RedDom.asBit θ (.y a))
      (NGTerm.eval_var RedDom.ofBit RedDom.asBit θ (.x a))
    have hall2 := NGRule.list_mapM_eval_eq_some_all_mem h2
    have hInI : (⟨.leq, [θ (.y a), θ (.x a)]⟩ : RedGroundAtom A) ∈ I :=
      h2mem _ ((hall2 _).2 ⟨_, hatom, hev⟩)
    obtain ⟨b₁, _, hb₁, _, _⟩ := (hI.leq_iff _ _).1 hInI
    exact ⟨b₁, hb₁⟩
  let Y : A → Bool := fun a ↦ (hYbit a).choose
  have hY : ∀ a, θ (.y a) = .bit (Y a) := fun a ↦ (hYbit a).choose_spec
  have hYXstrict : {a | Y a = true} ⊂ {a | X a = true} :=
    bSsAtoms_sound e hI hX hY h2 h2mem
  have hYmod := allRulesBSat_sound hI (fun a ha ↦ hYXstrict.1 ha) hX hY h3 h3mem
  have hXeq : {a | X a = true} = M_ctx := by ext a; simp [X]
  rw [hXeq] at hYXstrict hYmod
  exact ((FlpProgram.isAnswerSet_iff _ _).1 hMas).2 _ hYXstrict hYmod

/-- `bRedAtoms e ctx P` is satisfiable in `I` under `redWitnessSubst` whenever `v_ctx` contains
`gVal ctx a (X a)` for all `a` and `{a | Y a = true} ⊂ {a | X a = true}` models
`(P.epistemicReduct Φ).flpReduct {a | X a = true}`. -/
theorem bRedAtoms_complete (e : Fin n ≃ A) (ctx : RedCtx A)
    {P : ELP A} {Φ : Set (EpistemicLit A)} {Φb : EpistemicLit A → Bool}
    (hΦ : ∀ el, Φb el = true ↔ el ∈ Φ)
    {I : Set (RedGroundAtom A)} (hI : HasBaseTables P Φ I)
    {X Y : A → Bool} (hV : ∀ a, gVal ctx a (X a) ∈ I)
    (hYX : {a | Y a = true} ⊂ {a | X a = true})
    (hYmod : {a | Y a = true} ∈ ((P.epistemicReduct Φ).flpReduct {a | X a = true}).models) :
    ∃ gs, (bRedAtoms e ctx P).mapM
        (NGAtom.eval RedDom.ofBit RedDom.asBit (redWitnessSubst e P Φb X Y)) = some gs ∧
      ∀ g ∈ gs, g ∈ I := by
  obtain ⟨g1, hg1, hg1I⟩ := bValAtoms_complete e ctx (X := X)
    (θ := redWitnessSubst e P Φb X Y) (fun _ ↦ by simp) hV
  obtain ⟨g2, hg2, hg2I⟩ := bSsAtoms_complete e (P := P) (Φ := Φ) (Φb := Φb) hI hYX
  obtain ⟨g3, hg3, hg3I⟩ := allRulesBSat_complete e hΦ hI (fun a ha ↦ hYX.1 ha) hYmod
  refine ⟨(g1 ++ g2) ++ g3, ?_, ?_⟩
  · rw [bRedAtoms_eq_append]
    exact NGRule.list_mapM_eval_append (NGRule.list_mapM_eval_append hg1 hg2) hg3
  · intro g hg
    rcases List.mem_append.1 hg with h12 | h3
    · rcases List.mem_append.1 h12 with h1 | h2
      · exact hg1I g h1
      · exact hg2I g h2
    · exact hg3I g h3

end EvalHelpers

section ForwardMain

variable {A : Type u} [DecidableEq A] {n : ℕ}

/-- Completeness of `check3ElitSatBody P` under `redWitnessSubst e P Φb X X` whenever every
`el ∈ P.elits \ Φ` satisfies `LiteralHolds {a | X a = true} el.lit`. -/
private theorem check3ElitSatBody_complete (e : Fin n ≃ A) {P : ELP A} {Φ : Set (EpistemicLit A)}
    {Φb : EpistemicLit A → Bool} (hΦ : ∀ el, Φb el = true ↔ el ∈ Φ)
    {I : Set (RedGroundAtom A)} (hI : HasBaseTables P Φ I)
    {X : A → Bool} (hV3 : ∀ a, gVal .check3 a (X a) ∈ I)
    (hcond3 : ∀ el ∈ P.elits \ Φ, LiteralHolds {a | X a = true} el.lit) :
    ∃ gs, (check3ElitSatBody P).mapM
        (NGAtom.eval RedDom.ofBit RedDom.asBit (redWitnessSubst e P Φb X X)) = some gs ∧
      ∀ g ∈ gs, g ∈ I := by
  let θ := redWitnessSubst e P Φb X X
  rw [exists_mapM_eval_check3ElitSatBody_subset_iff]
  intro el helMem
  have hel : el ∈ P.elits := (mem_distinctElits_iff P el).1 helMem
  have h1 : (⟨.g, [.lit el.lit, θ (.c3N el)]⟩ : RedGroundAtom A) ∈ I := by
    simp only [θ, redWitnessSubst_c3N]
    exact (hI.guess_iff el hel _).2 ⟨Φb el, rfl, hΦ el⟩
  have h2 : (⟨.v .check3, [.atom el.atom, θ (.c3X el)]⟩ : RedGroundAtom A) ∈ I := by
    simp only [θ, redWitnessSubst_c3X, mk_eq_gVal]
    exact hV3 el.atom
  refine ⟨h1, h2, ?_⟩
  rcases el with ⟨⟨a, pol⟩⟩
  cases pol
  · simp only [EpistemicLit.isPos_mk, Bool.false_eq_true, ↓reduceIte]
    have horTrue : (Φb ⟨(a, false)⟩ || !(X a)) = true := by
      cases hfb : Φb ⟨(a, false)⟩
      · have hnotΦ : (⟨(a, false)⟩ : EpistemicLit A) ∉ Φ := fun h ↦ by
          have := (hΦ _).2 h; rw [hfb] at this; cases this
        have hlit := hcond3 ⟨(a, false)⟩ ⟨hel, hnotΦ⟩
        have hXa : X a = false := by
          cases hx : X a
          · rfl
          · simp [hx] at hlit
        simp [hXa]
      · simp
    have hvarX : (NGTerm.var (.c3X ⟨(a, false)⟩)).eval RedDom.ofBit RedDom.asBit θ =
        some (.bit (X a)) := by simp [θ]
    refine ⟨.bit (!(X a)), eval_oneSub_bit hvarX, ?_⟩
    simp only [redWitnessSubst_c3N]
    exact (hI.or_iff _ _ _).2 ⟨_, _, _, rfl, rfl, rfl, horTrue⟩
  · simp only [EpistemicLit.isPos_mk, ↓reduceIte, redWitnessSubst_c3N, redWitnessSubst_c3X,
      EpistemicLit.atom_mk]
    have horTrue : (Φb ⟨(a, true)⟩ || X a) = true := by
      cases hfb : Φb ⟨(a, true)⟩
      · have hnotΦ : (⟨(a, true)⟩ : EpistemicLit A) ∉ Φ := fun h ↦ by
          have := (hΦ _).2 h; rw [hfb] at this; cases this
        have hlit := hcond3 ⟨(a, true)⟩ ⟨hel, hnotΦ⟩
        have hXa : X a = true := by simpa using hlit
        simp [hXa]
      · simp
    exact (hI.or_iff _ _ _).2 ⟨_, _, _, rfl, rfl, rfl, horTrue⟩

omit [DecidableEq A] in
private theorem groundWith_ngSat_body (body : List (RedNGAtom A)) (θ : RedVar A → RedDom A)
    {gs : List (RedGroundAtom A)}
    (hgs : body.mapM (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gs) :
    (⟨[ngSat], body, []⟩ : RedNGRule A).groundWith RedDom.ofBit RedDom.asBit θ =
      some ⟨[gSat], gs, []⟩ := by
  rw [NGRule.groundWith_eq_some_iff]
  exact ⟨by simp, hgs, rfl⟩

/-- Forward direction of Theorem 6 (unified for both `reduceRepaired` and `reduceLiteral` when
`2 ≤ n ∨ P.elits = ∅`): given a candidate world view `(Φ, ℳ)` and answer sets `M₁ ∈ ℳ` and
`M₂ el ∈ ℳ` falsifying each `el ∈ Φ`, `canonicalAS` is an answer set of `redProg`. -/
theorem canonicalAS_isAnswerSet {isRepaired : Bool} {e : Fin n ≃ A} {P : ELP A}
    (hguard : isRepaired = true ∨ 2 ≤ n ∨ P.elits = ∅)
    {Φ : Set (EpistemicLit A)} {ℳ : Set (Set A)}
    (hcwv : P.IsCandidateWorldView Φ ℳ)
    {M₁ : Set A} (hM₁ : M₁ ∈ ℳ)
    {M₂ : EpistemicLit A → Set A}
    (hM₂ : ∀ el ∈ Φ, M₂ el ∈ ℳ ∧ ¬ LiteralHolds (M₂ el) el.lit) :
    (redProg isRepaired e P).groundRed.IsAnswerSet (canonicalAS isRepaired P Φ M₁ M₂) := by
  classical
  obtain ⟨hΦsub, hℳeq, _, _, hcond3⟩ := (ELP.isCandidateWorldView_iff ..).1 hcwv
  subst hℳeq
  let M := canonicalAS isRepaired P Φ M₁ M₂
  have hBaseM : HasBaseTables P Φ M := by
    refine ⟨fun d₁ d₂ ↦ ⟨fun h ↦ ?_, fun ⟨b₁, b₂, h1, h2, hle⟩ ↦ by
        subst h1 h2; rw [mk_eq_gLeq]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl ⟨b₁, b₂, hle, rfl⟩))))))⟩,
      fun d₁ d₂ d₃ ↦ ⟨fun h ↦ ?_, fun ⟨b₁, b₂, b₃, h1, h2, h3, hor⟩ ↦ by
        subst h1 h2 h3; rw [mk_eq_gOr]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr ⟨b₁, b₂, b₃, hor, rfl⟩))))))⟩,
      fun el hel d ↦ ⟨fun h ↦ ?_, fun ⟨b, hd, hb⟩ ↦ by
        subst hd; rw [mk_eq_gGuess]
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨el, hel, b, hb, rfl⟩)))⟩⟩
    · rcases h with ((((⟨_, h⟩ | ⟨_, _, h⟩ | ⟨b₁, b₂, hle, h⟩ | ⟨_, _, _, _, h⟩) |
        ⟨_, _, _, _, h⟩) | ⟨_, _, _, h⟩) | ⟨_, _, ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩⟩) |
        (h | ⟨_, _, h⟩)
      · exact (groundAtom_pred_contra h (by simp)).elim
      · exact (groundAtom_pred_contra h (by simp)).elim
      · rw [eq_gLeq_iff] at h
        simp only [List.cons.injEq, and_true, true_and] at h
        exact ⟨b₁, b₂, h.1, h.2, hle⟩
      · exact (groundAtom_pred_contra h (by simp)).elim
      · exact (groundAtom_pred_contra h (by simp)).elim
      · exact (groundAtom_pred_contra h (by simp)).elim
      · exact (groundAtom_pred_contra h (by simp)).elim
      · exact (groundAtom_pred_contra h (by simp)).elim
      · exact (groundAtom_pred_contra h (by simp)).elim
      · exact (groundAtom_pred_contra h (by simp)).elim
    · rcases h with ((((⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨b₁, b₂, b₃, hor, h⟩) |
        ⟨_, _, _, _, h⟩) | ⟨_, _, _, h⟩) | ⟨_, _, ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩⟩) |
        (h | ⟨_, _, h⟩)
      · exact (groundAtom_pred_contra h (by simp)).elim
      · exact (groundAtom_pred_contra h (by simp)).elim
      · exact (groundAtom_pred_contra h (by simp)).elim
      · rw [eq_gOr_iff] at h
        simp only [List.cons.injEq, and_true, true_and] at h
        exact ⟨b₁, b₂, b₃, h.1, h.2.1, h.2.2, hor⟩
      · exact (groundAtom_pred_contra h (by simp)).elim
      · exact (groundAtom_pred_contra h (by simp)).elim
      · exact (groundAtom_pred_contra h (by simp)).elim
      · exact (groundAtom_pred_contra h (by simp)).elim
      · exact (groundAtom_pred_contra h (by simp)).elim
      · exact (groundAtom_pred_contra h (by simp)).elim
    · rcases h with ((((⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩) |
        ⟨el', _, b, hb, hEq⟩) | ⟨_, _, _, h⟩) | ⟨_, _, ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩⟩) |
        (h | ⟨_, _, h⟩)
      · exact (groundAtom_pred_contra h (by simp)).elim
      · exact (groundAtom_pred_contra h (by simp)).elim
      · exact (groundAtom_pred_contra h (by simp)).elim
      · exact (groundAtom_pred_contra h (by simp)).elim
      · rw [eq_gGuess_iff] at hEq
        simp only [List.cons.injEq, RedDom.lit.injEq, and_true, true_and] at hEq
        have helEq : el = el' := by cases el; cases el'; cases hEq.1; rfl
        subst helEq
        exact ⟨b, hEq.2, hb⟩
      · exact (groundAtom_pred_contra h (by simp)).elim
      · exact (groundAtom_pred_contra h (by simp)).elim
      · exact (groundAtom_pred_contra h (by simp)).elim
      · exact (groundAtom_pred_contra h (by simp)).elim
      · exact (groundAtom_pred_contra h (by simp)).elim
  have hM₁as : (P.epistemicReduct Φ).IsAnswerSet M₁ := (FlpProgram.mem_answerSets_iff ..).1 hM₁
  have hV1 : ∀ a d, (⟨.v .check1, [.atom a, d]⟩ : RedGroundAtom A) ∈ M →
      ∃ b : Bool, d = .bit b ∧ (b = true ↔ a ∈ M₁) := by
    intro a d h
    rcases h with ((((⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩) |
      ⟨_, _, _, _, h⟩) | ⟨a', b, hb, hEq⟩) | ⟨_, _, ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩⟩) |
      (h | ⟨_, _, h⟩)
    · exact (groundAtom_pred_contra h (by simp)).elim
    · exact (groundAtom_pred_contra h (by simp)).elim
    · exact (groundAtom_pred_contra h (by simp)).elim
    · exact (groundAtom_pred_contra h (by simp)).elim
    · exact (groundAtom_pred_contra h (by simp)).elim
    · rw [eq_gVal_iff] at hEq
      simp only [List.cons.injEq, RedDom.atom.injEq, and_true, true_and] at hEq
      rcases hEq with ⟨rfl, hd⟩
      exact ⟨b, hd, hb⟩
    · exact (groundAtom_pred_contra h (by simp)).elim
    · exact (groundAtom_pred_contra h (by simp)).elim
    · exact (groundAtom_pred_contra h (by simp)).elim
    · exact (groundAtom_pred_contra h (by simp)).elim
  have hV2 : ∀ el ∈ Φ, ∀ a d, (⟨.v (.check2 el), [.atom a, d]⟩ : RedGroundAtom A) ∈ M →
      ∃ b : Bool, d = .bit b ∧ (b = true ↔ a ∈ M₂ el) := by
    intro el hel a d h
    rcases h with ((((⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩) |
      ⟨_, _, _, _, h⟩) | ⟨_, _, _, h⟩) | ⟨el', _, ⟨_, a', b, hb, hEq⟩ | ⟨_, hnotΦ, hEq⟩⟩) |
      (h | ⟨_, _, h⟩)
    · exact (groundAtom_pred_contra h (by simp)).elim
    · exact (groundAtom_pred_contra h (by simp)).elim
    · exact (groundAtom_pred_contra h (by simp)).elim
    · exact (groundAtom_pred_contra h (by simp)).elim
    · exact (groundAtom_pred_contra h (by simp)).elim
    · exact (groundAtom_pred_contra h (by simp)).elim
    · rw [eq_gVal_iff] at hEq
      simp only [RedPred.v.injEq, RedCtx.check2.injEq, List.cons.injEq, RedDom.atom.injEq,
        and_true] at hEq
      rcases hEq with ⟨rfl, rfl, hd⟩
      exact ⟨b, hd, hb⟩
    · rw [eq_gVal_iff] at hEq
      simp only [RedPred.v.injEq, RedCtx.check2.injEq] at hEq
      exact (hnotΦ (hEq.1 ▸ hel)).elim
    · exact (groundAtom_pred_contra h (by simp)).elim
    · exact (groundAtom_pred_contra h (by simp)).elim
  have hAtomM : ∀ d, (⟨.atom, [d]⟩ : RedGroundAtom A) ∈ M → ∃ a : A, d = .atom a := by
    intro d h
    rcases h with ((((⟨a, hEq⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩) |
      ⟨_, _, _, _, h⟩) | ⟨_, _, _, h⟩) | ⟨_, _, ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩⟩) |
      (h | ⟨_, _, h⟩)
    · rw [eq_gAtom_iff] at hEq
      simp only [List.cons.injEq, and_true, true_and] at hEq
      exact ⟨a, hEq⟩
    · exact (groundAtom_pred_contra h (by simp)).elim
    · exact (groundAtom_pred_contra h (by simp)).elim
    · exact (groundAtom_pred_contra h (by simp)).elim
    · exact (groundAtom_pred_contra h (by simp)).elim
    · exact (groundAtom_pred_contra h (by simp)).elim
    · exact (groundAtom_pred_contra h (by simp)).elim
    · exact (groundAtom_pred_contra h (by simp)).elim
    · exact (groundAtom_pred_contra h (by simp)).elim
    · exact (groundAtom_pred_contra h (by simp)).elim
  have hElitM : ∀ d, (⟨.elit, [d]⟩ : RedGroundAtom A) ∈ M → ∃ el ∈ P.elits, d = .lit el.lit := by
    intro d h
    rcases h with ((((⟨_, h⟩ | ⟨el, hel, hEq⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩) |
      ⟨_, _, _, _, h⟩) | ⟨_, _, _, h⟩) | ⟨_, _, ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩⟩) |
      (h | ⟨_, _, h⟩)
    · exact (groundAtom_pred_contra h (by simp)).elim
    · rw [eq_gElit_iff] at hEq
      simp only [List.cons.injEq, and_true, true_and] at hEq
      exact ⟨el, hel, hEq⟩
    · exact (groundAtom_pred_contra h (by simp)).elim
    · exact (groundAtom_pred_contra h (by simp)).elim
    · exact (groundAtom_pred_contra h (by simp)).elim
    · exact (groundAtom_pred_contra h (by simp)).elim
    · exact (groundAtom_pred_contra h (by simp)).elim
    · exact (groundAtom_pred_contra h (by simp)).elim
    · exact (groundAtom_pred_contra h (by simp)).elim
    · exact (groundAtom_pred_contra h (by simp)).elim
  have hSatM : gSat ∈ M := Or.inr (Or.inl rfl)
  rw [AspProgram.isAnswerSet_iff_eq_of_subset, RedNGProgram.mem_groundRed_models_iff]
  constructor
  · -- Part 1: `M` is a model of `(redProg isRepaired e P).groundRed`.
    intro r hr θ gr hgr
    rw [AspRule.isModel_iff]
    intro hpos hneg
    rcases (mem_redProg_rules_iff isRepaired e P r).1 hr with hrf | hrg | hr1 | hr2 | hr3
    · -- `factsRules`
      rw [mem_factsRules_iff] at hrf
      rcases hrf with ⟨i, rfl⟩ | ⟨el, hel, rfl⟩ |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨g, hg, rfl⟩ := (ngFact_groundWith_eq_some_iff ..).1 hgr
        obtain rfl : g = gAtom (e i) := Option.some.inj (hg.symm.trans (eval_ngAtom_const θ (e i)))
        exact ⟨gAtom (e i), by simp, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨e i, rfl⟩))))⟩
      · obtain ⟨g, hg, rfl⟩ := (ngFact_groundWith_eq_some_iff ..).1 hgr
        obtain rfl : g = gElit el.lit :=
          Option.some.inj (hg.symm.trans (eval_ngElit_const θ el.lit))
        exact ⟨gElit el.lit, by simp,
          Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl ⟨el, (mem_distinctElits_iff P el).1 hel,
            rfl⟩)))))⟩
      · obtain ⟨g, hg, rfl⟩ := (ngFact_groundWith_eq_some_iff ..).1 hgr
        obtain rfl : g = gLeq false false := Option.some.inj (hg.symm.trans
          (eval_ngLeq_bit (eval_bitTerm θ false) (eval_bitTerm θ false)))
        exact ⟨gLeq false false, by simp, hBaseM.gLeq_mem rfl⟩
      · obtain ⟨g, hg, rfl⟩ := (ngFact_groundWith_eq_some_iff ..).1 hgr
        obtain rfl : g = gLeq false true := Option.some.inj (hg.symm.trans
          (eval_ngLeq_bit (eval_bitTerm θ false) (eval_bitTerm θ true)))
        exact ⟨gLeq false true, by simp, hBaseM.gLeq_mem rfl⟩
      · obtain ⟨g, hg, rfl⟩ := (ngFact_groundWith_eq_some_iff ..).1 hgr
        obtain rfl : g = gLeq true true := Option.some.inj (hg.symm.trans
          (eval_ngLeq_bit (eval_bitTerm θ true) (eval_bitTerm θ true)))
        exact ⟨gLeq true true, by simp, hBaseM.gLeq_mem rfl⟩
      · obtain ⟨g, hg, rfl⟩ := (ngFact_groundWith_eq_some_iff ..).1 hgr
        obtain rfl : g = gOr false false false := Option.some.inj (hg.symm.trans
          (eval_ngOr_bit (eval_bitTerm θ false) (eval_bitTerm θ false) (eval_bitTerm θ false)))
        exact ⟨gOr false false false, by simp, hBaseM.gOr_mem false false⟩
      · obtain ⟨g, hg, rfl⟩ := (ngFact_groundWith_eq_some_iff ..).1 hgr
        obtain rfl : g = gOr false true true := Option.some.inj (hg.symm.trans
          (eval_ngOr_bit (eval_bitTerm θ false) (eval_bitTerm θ true) (eval_bitTerm θ true)))
        exact ⟨gOr false true true, by simp, hBaseM.gOr_mem false true⟩
      · obtain ⟨g, hg, rfl⟩ := (ngFact_groundWith_eq_some_iff ..).1 hgr
        obtain rfl : g = gOr true false true := Option.some.inj (hg.symm.trans
          (eval_ngOr_bit (eval_bitTerm θ true) (eval_bitTerm θ false) (eval_bitTerm θ true)))
        exact ⟨gOr true false true, by simp, hBaseM.gOr_mem true false⟩
      · obtain ⟨g, hg, rfl⟩ := (ngFact_groundWith_eq_some_iff ..).1 hgr
        obtain rfl : g = gOr true true true := Option.some.inj (hg.symm.trans
          (eval_ngOr_bit (eval_bitTerm θ true) (eval_bitTerm θ true) (eval_bitTerm θ true)))
        exact ⟨gOr true true true, by simp, hBaseM.gOr_mem true true⟩
    · -- `guessRules`
      rw [NGRule.groundWith_eq_some_iff] at hgr
      rcases hgr with ⟨hh, hp, _⟩
      obtain rfl := (mem_guessRules_iff r).1 hrg
      have hp1 := eval_ngElit_of_eval (NGTerm.eval_var RedDom.ofBit RedDom.asBit θ .litArg)
      have hpEq : gr.posBody = [⟨.elit, [θ .litArg]⟩] := by simpa [hp1] using hp.symm
      obtain ⟨el, hel, hθl⟩ := hElitM (θ .litArg) (hpos _ (by simp [hpEq]))
      have hh1 := eval_ngGuess_lit_bit (t₁ := .var .litArg) (l := el.lit) (by simp [hθl])
        (eval_bitTerm θ true)
      have hh2 := eval_ngGuess_lit_bit (t₁ := .var .litArg) (l := el.lit) (by simp [hθl])
        (eval_bitTerm θ false)
      have hhEq : gr.head = [gGuess el.lit true, gGuess el.lit false] := by
        simpa [hh1, hh2] using hh.symm
      by_cases hIn : el ∈ Φ
      · exact ⟨gGuess el.lit true, by simp [hhEq], hBaseM.gGuess_mem hel (by simp [hIn])⟩
      · exact ⟨gGuess el.lit false, by simp [hhEq], hBaseM.gGuess_mem hel (by simp [hIn])⟩
    · -- `check1Rules`
      rw [NGRule.groundWith_eq_some_iff] at hgr
      rcases hgr with ⟨hh, hp, _⟩
      have h1cases : r = ⟨hValHead .check1, [ngAtom (.var .atomArg)], []⟩ ∨
          (∃ r₀ ∈ P.rules, ∃ idx, r = ⟨[], (if isRepaired then bValRuleAtoms .check1 r₀
            else bValAtoms e .check1) ++ bSatAtoms idx RedVar.x RedVar.x (bitTerm false) r₀, []⟩) ∨
          r = ⟨[], bRedAtoms e .check1 P, []⟩ := by
        cases isRepaired
        · simp only [Bool.false_eq_true, ↓reduceIte, mem_check1RulesLiteral_iff] at hr1 ⊢
          rcases hr1 with rfl | ⟨⟨r₀, idx⟩, hmem, rfl⟩ | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨r₀, List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hmem),
              idx, rfl⟩)
          · exact Or.inr (Or.inr rfl)
        · simp only [↓reduceIte, mem_check1RulesRepaired_iff] at hr1 ⊢
          rcases hr1 with rfl | ⟨⟨r₀, idx⟩, hmem, rfl⟩ | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨r₀, List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hmem),
              idx, rfl⟩)
          · exact Or.inr (Or.inr rfl)
      rcases h1cases with rfl | ⟨r₀, hr₀, idx, rfl⟩ | rfl
      · have hp1 := eval_ngAtom_of_eval (NGTerm.eval_var RedDom.ofBit RedDom.asBit θ .atomArg)
        have hpEq : gr.posBody = [⟨.atom, [θ .atomArg]⟩] := by simpa [hp1] using hp.symm
        obtain ⟨a, hθa⟩ := hAtomM (θ .atomArg) (hpos _ (by simp [hpEq]))
        have hhEq : gr.head = [gVal .check1 a true, gVal .check1 a false] :=
          Option.some.inj (hh.symm.trans (mapM_eval_hValHead_atom .check1 hθa))
        by_cases ha : a ∈ M₁
        · exact ⟨gVal .check1 a true, by simp [hhEq],
            Or.inl (Or.inl (Or.inr ⟨a, true, by simp [ha], rfl⟩))⟩
        · exact ⟨gVal .check1 a false, by simp [hhEq],
            Or.inl (Or.inl (Or.inr ⟨a, false, by simp [ha], rfl⟩))⟩
      · exact (not_rule_constraint_of_isModel e hBaseM .check1
          ((FlpProgram.isAnswerSet_iff ..).1 hM₁as).1 hV1 hr₀ isRepaired hp hpos).elim
      · exact (not_bRedAtoms_of_isAnswerSet e .check1 hBaseM hM₁as hV1 hp hpos).elim
    · -- `check2Rules`
      rw [NGRule.groundWith_eq_some_iff] at hgr
      rcases hgr with ⟨hh, hp, _⟩
      have hLitOffPhi : isRepaired = false → ∀ el ∈ P.elits, el ∉ Φ → ∀ g1,
          (bValAtoms e (.check2 el)).mapM (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some g1 →
          (∀ g ∈ g1, g ∈ M) → False := by
        intro his el hel helΦ g1 h1 h1m
        have h2n : 2 ≤ n := by
          rcases hguard with h | h | h
          · rw [his] at h; cases h
          · exact h
          · rw [h] at hel; exact hel.elim
        obtain ⟨b, hba⟩ : ∃ b : A, b ≠ el.atom := by
          by_cases h0 : e ⟨0, by omega⟩ = el.atom
          · refine ⟨e ⟨1, by omega⟩, fun h1 ↦ ?_⟩
            have := e.injective (h1.trans h0.symm); cases this
          · exact ⟨e ⟨0, by omega⟩, h0⟩
        have hInM : (⟨.v (.check2 el), [.atom b, θ (.x b)]⟩ : RedGroundAtom A) ∈ M :=
          (eval_bValAtoms_iff e (.check2 el) h1).1 h1m b
        rcases hInM with (((h | h) | h) | h) | h
        · rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;>
            exact (groundAtom_pred_contra h (by simp)).elim
        · rcases h with ⟨_, _, _, _, h⟩; exact (groundAtom_pred_contra h (by simp)).elim
        · rcases h with ⟨_, _, _, h⟩; exact (groundAtom_pred_contra h (by simp)).elim
        · rcases h with ⟨el', _, ⟨hel'Φ, _, _, _, hEq⟩ | ⟨_, _, hEq⟩⟩
          · rw [eq_gVal_iff] at hEq
            simp only [RedPred.v.injEq, RedCtx.check2.injEq] at hEq
            exact helΦ (hEq.1 ▸ hel'Φ)
          · rw [eq_gVal_iff] at hEq
            simp only [RedPred.v.injEq, RedCtx.check2.injEq, List.cons.injEq,
              RedDom.atom.injEq] at hEq
            rcases hEq with ⟨rfl, hba', _⟩
            exact hba hba'
        · rcases h with h | ⟨_, _, h⟩ <;> exact (groundAtom_pred_contra h (by simp)).elim
      have hCheck2Val : ∀ el ∈ P.elits,
          r = ⟨hValHead (.check2 el),
            [ngAtom (.var .atomArg), ngGuess (.const (.lit el.lit)) (bitTerm true)], []⟩ →
          ∃ a ∈ gr.head, a ∈ M := by
        intro el hel hrEq
        subst hrEq
        have hp1 := eval_ngAtom_of_eval (NGTerm.eval_var RedDom.ofBit RedDom.asBit θ .atomArg)
        have hp2 := eval_ngGuess_lit_bit
          (NGTerm.eval_const RedDom.ofBit RedDom.asBit θ (.lit el.lit))
          (eval_bitTerm θ true)
        have hpEq : gr.posBody = [⟨.atom, [θ .atomArg]⟩, gGuess el.lit true] := by
          simpa [hp1, hp2] using hp.symm
        obtain ⟨a, hθa⟩ := hAtomM (θ .atomArg) (hpos _ (by simp [hpEq]))
        have helΦ : el ∈ Φ := ((hBaseM.gGuess_mem_iff hel true).1
          (hpos (gGuess el.lit true) (by simp [hpEq]))).1 rfl
        have hhEq : gr.head = [gVal (.check2 el) a true, gVal (.check2 el) a false] :=
          Option.some.inj (hh.symm.trans (mapM_eval_hValHead_atom (.check2 el) hθa))
        by_cases ha : a ∈ M₂ el
        · exact ⟨gVal (.check2 el) a true, by simp [hhEq],
            Or.inl (Or.inr ⟨el, hel, Or.inl ⟨helΦ, a, true, by simp [ha], rfl⟩⟩)⟩
        · exact ⟨gVal (.check2 el) a false, by simp [hhEq],
            Or.inl (Or.inr ⟨el, hel, Or.inl ⟨helΦ, a, false, by simp [ha], rfl⟩⟩)⟩
      cases his : isRepaired
      · simp only [his, Bool.false_eq_true, ↓reduceIte, mem_check2RulesLiteral_iff] at hr2
        rcases hr2 with ⟨el, helMem, rfl | rfl | ⟨⟨r₀, idx⟩, hmem, rfl⟩ | rfl⟩
        · exact his ▸ hCheck2Val el ((mem_distinctElits_iff P el).1 helMem) rfl
        · have hel : el ∈ P.elits := (mem_distinctElits_iff P el).1 helMem
          have h1 := eval_ngVal_atom_bit (ctx := .check2 el)
            (NGTerm.eval_const RedDom.ofBit RedDom.asBit θ (.atom el.atom))
            (eval_bitTerm θ (falsifyingBit el))
          have hhEq : gr.head = [gVal (.check2 el) el.atom (falsifyingBit el)] := by
            simpa [h1] using hh.symm
          refine ⟨gVal (.check2 el) el.atom (falsifyingBit el), by simp [hhEq], ?_⟩
          by_cases helΦ : el ∈ Φ
          · have hnotHolds := (hM₂ el helΦ).2
            have hbitIff : falsifyingBit el = true ↔ el.atom ∈ M₂ el := by
              rw [falsifyingBit_eq_not_isPos]
              rcases el with ⟨⟨a, pol⟩⟩
              cases pol <;> simp at hnotHolds ⊢ <;> simp [hnotHolds]
            exact Or.inl (Or.inr ⟨el, hel,
              Or.inl ⟨helΦ, el.atom, falsifyingBit el, hbitIff, rfl⟩⟩)
          · exact Or.inl (Or.inr ⟨el, hel, Or.inr ⟨rfl, helΦ, rfl⟩⟩)
        · have hel : el ∈ P.elits := (mem_distinctElits_iff P el).1 helMem
          by_cases helΦ : el ∈ Φ
          · have hr0 : r₀ ∈ P.rules := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hmem)
            have hM2as : (P.epistemicReduct Φ).IsAnswerSet (M₂ el) :=
              (FlpProgram.mem_answerSets_iff ..).1 (hM₂ el helΦ).1
            exact (not_rule_constraint_of_isModel e hBaseM (.check2 el)
              ((FlpProgram.isAnswerSet_iff ..).1 hM2as).1 (hV2 el helΦ) hr0 false hp hpos).elim
          · obtain ⟨g1, _, h1, _, hcat⟩ := (NGRule.list_mapM_eval_append_iff _ _ _).1 hp
            exact (hLitOffPhi his el hel helΦ g1 h1
              (fun g hg ↦ hpos g (hcat ▸ List.mem_append_left _ hg))).elim
        · have hel : el ∈ P.elits := (mem_distinctElits_iff P el).1 helMem
          by_cases helΦ : el ∈ Φ
          · have hM2as : (P.epistemicReduct Φ).IsAnswerSet (M₂ el) :=
              (FlpProgram.mem_answerSets_iff ..).1 (hM₂ el helΦ).1
            exact (not_bRedAtoms_of_isAnswerSet e (.check2 el) hBaseM hM2as
              (hV2 el helΦ) hp hpos).elim
          · rw [bRedAtoms_eq_append] at hp
            obtain ⟨g12, _, h12, _, hcat1⟩ := (NGRule.list_mapM_eval_append_iff _ _ _).1 hp
            obtain ⟨g1, _, h1, _, hcat2⟩ := (NGRule.list_mapM_eval_append_iff _ _ _).1 h12
            exact (hLitOffPhi his el hel helΦ g1 h1
              (fun g hg ↦ hpos g (hcat1 ▸ List.mem_append_left _
                (hcat2 ▸ List.mem_append_left _ hg)))).elim
      · simp only [his, ↓reduceIte, mem_check2RulesRepaired_iff] at hr2
        rcases hr2 with ⟨el, helMem, rfl | rfl | ⟨⟨r₀, idx⟩, hmem, rfl⟩ | rfl⟩
        · exact his ▸ hCheck2Val el ((mem_distinctElits_iff P el).1 helMem) rfl
        · have hel : el ∈ P.elits := (mem_distinctElits_iff P el).1 helMem
          have hp1 := eval_ngGuess_lit_bit
            (NGTerm.eval_const RedDom.ofBit RedDom.asBit θ (.lit el.lit))
            (eval_bitTerm θ true)
          have hpEq : gr.posBody = [gGuess el.lit true] := by simpa [hp1] using hp.symm
          have helΦ : el ∈ Φ := ((hBaseM.gGuess_mem_iff hel true).1
            (hpos (gGuess el.lit true) (by simp [hpEq]))).1 rfl
          have h1 := eval_ngVal_atom_bit (ctx := .check2 el)
            (NGTerm.eval_const RedDom.ofBit RedDom.asBit θ (.atom el.atom))
            (eval_bitTerm θ (falsifyingBit el))
          have hhEq : gr.head = [gVal (.check2 el) el.atom (falsifyingBit el)] := by
            simpa [h1] using hh.symm
          have hnotHolds := (hM₂ el helΦ).2
          have hbitIff : falsifyingBit el = true ↔ el.atom ∈ M₂ el := by
            rw [falsifyingBit_eq_not_isPos]
            rcases el with ⟨⟨a, pol⟩⟩
            cases pol <;> simp at hnotHolds ⊢ <;> simp [hnotHolds]
          exact ⟨gVal (.check2 el) el.atom (falsifyingBit el), by simp [hhEq],
            Or.inl (Or.inr ⟨el, hel, Or.inl ⟨helΦ, el.atom, falsifyingBit el, hbitIff, rfl⟩⟩)⟩
        · have hel : el ∈ P.elits := (mem_distinctElits_iff P el).1 helMem
          have hg1ev := eval_ngGuess_lit_bit
            (NGTerm.eval_const RedDom.ofBit RedDom.asBit θ (.lit el.lit)) (eval_bitTerm θ true)
          simp only [List.mapM_cons, hg1ev] at hp
          cases htail : (bValRuleAtoms (.check2 el) r₀ ++
              bSatAtoms idx RedVar.x RedVar.x (bitTerm false) r₀).mapM
              (NGAtom.eval RedDom.ofBit RedDom.asBit θ) with
          | none => simp [htail] at hp
          | some gt =>
            have hgrEq : gGuess el.lit true :: gt = gr.posBody := by simpa [htail] using hp
            have helΦ : el ∈ Φ := ((hBaseM.gGuess_mem_iff hel true).1
              (hpos (gGuess el.lit true) (by simp [← hgrEq]))).1 rfl
            have hr0 : r₀ ∈ P.rules := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hmem)
            have hM2as : (P.epistemicReduct Φ).IsAnswerSet (M₂ el) :=
              (FlpProgram.mem_answerSets_iff ..).1 (hM₂ el helΦ).1
            exact (not_rule_constraint_of_isModel e hBaseM (.check2 el)
              ((FlpProgram.isAnswerSet_iff ..).1 hM2as).1 (hV2 el helΦ) hr0 true htail
              (fun g hg ↦ hpos g (by simp [← hgrEq, hg]))).elim
        · have hel : el ∈ P.elits := (mem_distinctElits_iff P el).1 helMem
          have hg1ev := eval_ngGuess_lit_bit
            (NGTerm.eval_const RedDom.ofBit RedDom.asBit θ (.lit el.lit)) (eval_bitTerm θ true)
          simp only [List.mapM_cons, hg1ev] at hp
          cases htail : (bRedAtoms e (.check2 el) P).mapM
              (NGAtom.eval RedDom.ofBit RedDom.asBit θ) with
          | none => simp [htail] at hp
          | some gt =>
            have hgrEq : gGuess el.lit true :: gt = gr.posBody := by simpa [htail] using hp
            have helΦ : el ∈ Φ := ((hBaseM.gGuess_mem_iff hel true).1
              (hpos (gGuess el.lit true) (by simp [← hgrEq]))).1 rfl
            have hM2as : (P.epistemicReduct Φ).IsAnswerSet (M₂ el) :=
              (FlpProgram.mem_answerSets_iff ..).1 (hM₂ el helΦ).1
            exact (not_bRedAtoms_of_isAnswerSet e (.check2 el) hBaseM hM2as (hV2 el helΦ) htail
              (fun g hg ↦ hpos g (by simp [← hgrEq, hg]))).elim
    · -- `check3Rules`
      rw [NGRule.groundWith_eq_some_iff] at hgr
      rcases hgr with ⟨hh, hp, hn⟩
      have h3cases : r = ⟨hValHead .check3, [ngAtom (.var .atomArg)], []⟩ ∨
          (∃ b : Bool, r = ⟨[ngVal .check3 (.var .atomArg) (bitTerm b)],
            [ngSat, ngAtom (.var .atomArg)], []⟩) ∨
          r = ⟨[], [], [ngSat]⟩ ∨
          r.head = [ngSat] := by
        cases isRepaired
        · simp only [Bool.false_eq_true, ↓reduceIte, mem_check3RulesLiteral_iff] at hr3
          rcases hr3 with rfl | rfl | rfl | rfl | ⟨_, _, rfl⟩ | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨false, rfl⟩)
          · exact Or.inr (Or.inl ⟨true, rfl⟩)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        · simp only [↓reduceIte, mem_check3RulesRepaired_iff] at hr3
          rcases hr3 with rfl | rfl | rfl | rfl | ⟨_, _, rfl⟩ | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨false, rfl⟩)
          · exact Or.inr (Or.inl ⟨true, rfl⟩)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
      rcases h3cases with rfl | ⟨b, rfl⟩ | rfl | hheadSat
      · have hp1 := eval_ngAtom_of_eval (NGTerm.eval_var RedDom.ofBit RedDom.asBit θ .atomArg)
        have hpEq : gr.posBody = [⟨.atom, [θ .atomArg]⟩] := by simpa [hp1] using hp.symm
        obtain ⟨a, hθa⟩ := hAtomM (θ .atomArg) (hpos _ (by simp [hpEq]))
        have hhEq : gr.head = [gVal .check3 a true, gVal .check3 a false] :=
          Option.some.inj (hh.symm.trans (mapM_eval_hValHead_atom .check3 hθa))
        exact ⟨gVal .check3 a true, by simp [hhEq], Or.inr (Or.inr ⟨a, true, rfl⟩)⟩
      · have hp2 := eval_ngAtom_of_eval (NGTerm.eval_var RedDom.ofBit RedDom.asBit θ .atomArg)
        have hpEq : gr.posBody = [gSat, ⟨.atom, [θ .atomArg]⟩] := by simpa [hp2] using hp.symm
        obtain ⟨a, hθa⟩ := hAtomM (θ .atomArg) (hpos _ (by simp [hpEq]))
        have hh1 := eval_ngVal_atom_bit (ctx := .check3) (t₁ := .var .atomArg) (a := a)
          (by simp [hθa]) (eval_bitTerm θ b)
        have hhEq : gr.head = [gVal .check3 a b] := by simpa [hh1] using hh.symm
        exact ⟨gVal .check3 a b, by simp [hhEq], Or.inr (Or.inr ⟨a, b, rfl⟩)⟩
      · have hnEq : gr.negBody = [gSat] := by simpa using hn.symm
        exact (hneg gSat (by simp [hnEq]) hSatM).elim
      · have hhEq : gr.head = [gSat] := by rw [hheadSat] at hh; simpa using hh.symm
        exact ⟨gSat, by simp [hhEq], hSatM⟩
  · -- Part 2: Minimality — any `N ⊆ M` modelling the GL-reduct equals `M`.
    intro N hNsub hNmod
    have hfactsN : factsSet P ⊆ N := factsSet_subset_of_glReduct_model hNmod
    obtain ⟨hgChoice, hv1Choice, hv2Choice, hv2Fact, hv3Choice⟩ :=
      mem_head_choices_of_glReduct_model hNmod
    have hgInN : ∀ el ∈ P.elits, ∀ b : Bool, (b = true ↔ el ∈ Φ) → gGuess el.lit b ∈ N := by
      intro el hel b hb
      rcases hgChoice el hel with hT | hF
      · have hTΦ := (hBaseM.gGuess_mem_iff hel true).1 (hNsub hT)
        have hbEq : b = true := Bool.eq_iff_iff.2 (hb.trans hTΦ.symm)
        subst hbEq; exact hT
      · have hFΦ := (hBaseM.gGuess_mem_iff hel false).1 (hNsub hF)
        have hbEq : b = false := Bool.eq_iff_iff.2 (hb.trans hFΦ.symm)
        subst hbEq; exact hF
    have hBaseN : HasBaseTables P Φ N := by
      refine ⟨?_, ?_, ?_⟩
      · intro d₁ d₂
        exact ⟨fun h ↦ (hBaseM.leq_iff d₁ d₂).1 (hNsub h),
          fun ⟨b₁, b₂, h1, h2, hle⟩ ↦ hfactsN (by
            subst h1 h2; rw [mk_eq_gLeq]; exact Or.inr (Or.inr (Or.inl ⟨b₁, b₂, hle, rfl⟩)))⟩
      · intro d₁ d₂ d₃
        exact ⟨fun h ↦ (hBaseM.or_iff d₁ d₂ d₃).1 (hNsub h),
          fun ⟨b₁, b₂, b₃, h1, h2, h3, hor⟩ ↦ hfactsN (by
            subst h1 h2 h3; rw [mk_eq_gOr]; exact Or.inr (Or.inr (Or.inr ⟨b₁, b₂, b₃, hor, rfl⟩)))⟩
      · intro el hel d
        exact ⟨fun h ↦ (hBaseM.guess_iff el hel d).1 (hNsub h),
          fun ⟨b, hd, hb⟩ ↦ by subst hd; rw [mk_eq_gGuess]; exact hgInN el hel b hb⟩
    have hSatN : gSat ∈ N := by
      by_contra hSatNot
      let X : A → Bool := fun a ↦ decide (gVal .check3 a true ∈ N)
      have hV3N : ∀ a, gVal .check3 a (X a) ∈ N := by
        intro a
        by_cases ht : gVal .check3 a true ∈ N
        · simp [X, ht]
        · simp only [X, ht, decide_false]; exact (hv3Choice a).resolve_left ht
      let Φb : EpistemicLit A → Bool := fun el ↦ decide (el ∈ Φ)
      have hΦb : ∀ el, Φb el = true ↔ el ∈ Φ := fun el ↦ by simp [Φb]
      have hstep := (RedNGProgram.mem_groundRed_glReduct_models_iff ..).1 hNmod
      by_cases hXmod : {a | X a = true} ∈ (P.epistemicReduct Φ).models
      · by_cases hXas : (P.epistemicReduct Φ).IsAnswerSet {a | X a = true}
        · have hcond3X : ∀ el ∈ P.elits \ Φ, LiteralHolds {a | X a = true} el.lit :=
            fun el hel ↦ hcond3 el hel {a | X a = true} ((FlpProgram.mem_answerSets_iff ..).2 hXas)
          obtain ⟨gs, hgs, hgsN⟩ := check3ElitSatBody_complete e hΦb hBaseN hV3N hcond3X
          have hr7 : ⟨[ngSat], check3ElitSatBody P, []⟩ ∈ (redProg isRepaired e P).rules := by
            apply (mem_redProg_rules_iff isRepaired e P _).2
            right; right; right; right
            cases isRepaired
            · exact (mem_check3RulesLiteral_iff e P _).2
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
            · exact (mem_check3RulesRepaired_iff e P _).2
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
          exact hSatNot (by
            simpa using hstep _ hr7 _ _ (groundWith_ngSat_body _ _ hgs) (by simp) hgsN)
        · rw [FlpProgram.isAnswerSet_iff] at hXas
          push Not at hXas
          obtain ⟨Nsub, hNsubStrict, hNsubMod⟩ := hXas hXmod
          let Y : A → Bool := fun a ↦ decide (a ∈ Nsub)
          have hYeq : {a | Y a = true} = Nsub := by ext a; simp [Y]
          obtain ⟨gs, hgs, hgsN⟩ := bRedAtoms_complete e .check3 hΦb hBaseN hV3N
            (hYeq.symm ▸ hNsubStrict) (hYeq.symm ▸ hNsubMod)
          have hr6 : ⟨[ngSat], bRedAtoms e .check3 P, []⟩ ∈ (redProg isRepaired e P).rules := by
            apply (mem_redProg_rules_iff isRepaired e P _).2
            right; right; right; right
            cases isRepaired
            · exact (mem_check3RulesLiteral_iff e P _).2
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
            · exact (mem_check3RulesRepaired_iff e P _).2
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
          exact hSatNot (by
            simpa using hstep _ hr6 _ _ (groundWith_ngSat_body _ _ hgs) (by simp) hgsN)
      · rw [ELP.mem_epistemicReduct_models_iff] at hXmod
        push Not at hXmod
        obtain ⟨r₀, hr₀, hr₀Not⟩ := hXmod
        obtain ⟨idx, hidxLt, hr₀Eq⟩ := List.mem_iff_getElem.1 hr₀
        have hidx : P.rules[idx]? = some r₀ := by rw [List.getElem?_eq_getElem hidxLt, hr₀Eq]
        have hmemZip : (r₀, idx) ∈ P.rules.zipIdx := by
          rw [List.mem_zipIdx_iff_getElem?]; simp [hidx]
        have hfin : false = true ↔
            ((r₀.reduct Φ).BodyHolds {a | X a = true} →
              (r₀.reduct Φ).IsModel {a | X a = true}) := by
          simp only [Bool.false_eq_true, false_iff, not_imp]
          have hnotMod := hr₀Not
          rw [FlpRule.isModel_iff] at hnotMod
          push Not at hnotMod
          exact ⟨hnotMod.1, by rw [FlpRule.isModel_iff]; push Not; exact hnotMod⟩
        obtain ⟨g2, hg2, hg2N⟩ := bSatAtoms_complete e hΦb hBaseN hidx (fun _ h ↦ h)
          (varX := RedVar.x) (varY := RedVar.x) (fun _ ↦ by simp) (fun _ ↦ by simp) hfin
        cases his : isRepaired
        · obtain ⟨g1, hg1, hg1N⟩ := bValAtoms_complete e .check3 (X := X)
            (θ := redWitnessSubst e P Φb X X) (fun _ ↦ by simp) hV3N
          have hr5 : ⟨[ngSat], bValAtoms e .check3 ++
              bSatAtoms idx RedVar.x RedVar.x (bitTerm false) r₀, []⟩ ∈
              (redProg false e P).rules :=
            (mem_redProg_rules_iff false e P _).2 (Or.inr (Or.inr (Or.inr (Or.inr
              ((mem_check3RulesLiteral_iff e P _).2 (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inl ⟨(r₀, idx), hmemZip, rfl⟩))))))))))
          exact hSatNot (by
            simpa using hstep _ (his ▸ hr5) _ _
              (groundWith_ngSat_body _ _ (NGRule.list_mapM_eval_append hg1 hg2)) (by simp)
              (fun g hg ↦ (List.mem_append.1 hg).elim (hg1N g) (hg2N g)))
        · obtain ⟨g1, hg1, hg1N⟩ := bValRuleAtoms_complete .check3 r₀ (X := X)
            (θ := redWitnessSubst e P Φb X X) (fun _ ↦ by simp) hV3N
          have hr5 : ⟨[ngSat], bValRuleAtoms .check3 r₀ ++
              bSatAtoms idx RedVar.x RedVar.x (bitTerm false) r₀, []⟩ ∈
              (redProg true e P).rules :=
            (mem_redProg_rules_iff true e P _).2 (Or.inr (Or.inr (Or.inr (Or.inr
              ((mem_check3RulesRepaired_iff e P _).2 (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inl ⟨(r₀, idx), hmemZip, rfl⟩))))))))))
          exact hSatNot (by
            simpa using hstep _ (his ▸ hr5) _ _
              (groundWith_ngSat_body _ _ (NGRule.list_mapM_eval_append hg1 hg2)) (by simp)
              (fun g hg ↦ (List.mem_append.1 hg).elim (hg1N g) (hg2N g)))
    apply Set.Subset.antisymm hNsub
    rintro g ((((hg | hg) | hg) | hg) | hg)
    · exact hfactsN hg
    · rcases hg with ⟨el, hel, b, hb, rfl⟩; exact hgInN el hel b hb
    · rcases hg with ⟨a, b, hb, rfl⟩
      rcases hv1Choice a with hT | hF
      · obtain ⟨b', hb'Eq, hb'Iff⟩ := hV1 a _ (by rw [mk_eq_gVal]; exact hNsub hT)
        have : b = true := Bool.eq_iff_iff.2 (hb.trans (hb'Iff.symm.trans (by cases hb'Eq; simp)))
        subst this; exact hT
      · obtain ⟨b', hb'Eq, hb'Iff⟩ := hV1 a _ (by rw [mk_eq_gVal]; exact hNsub hF)
        have : b = false := Bool.eq_iff_iff.2 (hb.trans (hb'Iff.symm.trans (by cases hb'Eq; simp)))
        subst this; exact hF
    · rcases hg with ⟨el, hel, ⟨helΦ, a, b, hb, rfl⟩ | ⟨his, _, rfl⟩⟩
      · have hgTrueN : gGuess el.lit true ∈ N := hgInN el hel true (by simp [helΦ])
        rcases hv2Choice el hel hgTrueN a with hT | hF
        · obtain ⟨b', hb'Eq, hb'Iff⟩ := hV2 el helΦ a _ (by rw [mk_eq_gVal]; exact hNsub hT)
          have : b = true :=
            Bool.eq_iff_iff.2 (hb.trans (hb'Iff.symm.trans (by cases hb'Eq; simp)))
          subst this; exact hT
        · obtain ⟨b', hb'Eq, hb'Iff⟩ := hV2 el helΦ a _ (by rw [mk_eq_gVal]; exact hNsub hF)
          have : b = false :=
            Bool.eq_iff_iff.2 (hb.trans (hb'Iff.symm.trans (by cases hb'Eq; simp)))
          subst this; exact hF
      · exact hv2Fact el hel (Or.inl his)
    · rcases hg with rfl | ⟨a, b, rfl⟩
      · exact hSatN
      · have hstep := (RedNGProgram.mem_groundRed_glReduct_models_iff ..).1 hNmod
        let θ : RedVar A → RedDom A := fun _ ↦ .atom a
        have hr : ⟨[ngVal .check3 (.var .atomArg) (bitTerm b)],
            [ngSat, ngAtom (.var .atomArg)], []⟩ ∈ (redProg isRepaired e P).rules := by
          apply (mem_redProg_rules_iff isRepaired e P _).2
          right; right; right; right
          cases isRepaired
          · simp only [Bool.false_eq_true, ↓reduceIte, mem_check3RulesLiteral_iff]
            cases b
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
          · simp only [↓reduceIte, mem_check3RulesRepaired_iff]
            cases b
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
        have hh1 := eval_ngVal_atom_bit (ctx := .check3) (θ := θ) (t₁ := .var .atomArg)
          (a := a) (b := b) (by simp [θ]) (eval_bitTerm θ b)
        have hp2 := eval_ngAtom_atom (θ := θ) (t := .var .atomArg) (a := a) (by simp [θ])
        have hgr : (⟨[ngVal .check3 (.var .atomArg) (bitTerm b)],
            [ngSat, ngAtom (.var .atomArg)], []⟩ : RedNGRule A).groundWith
            RedDom.ofBit RedDom.asBit θ = some ⟨[gVal .check3 a b], [gSat, gAtom a], []⟩ := by
          rw [NGRule.groundWith_eq_some_iff]
          simp [hh1, hp2]
        have hres := hstep _ hr θ _ hgr (by simp) (by
          intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact hSatN
          · exact hfactsN (Or.inl ⟨a, rfl⟩))
        simpa using hres

end ForwardMain

end Papers.arxiv_2001_01089
