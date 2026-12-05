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

public import Papers.arxiv_2001_01089.ReductionParts

/-!
# Semantic Soundness and Completeness of `B_sat` and `B_ss` (Section 3.1)

This module proves semantic soundness and completeness of the core Section 3.1 shorthands
`bSatAtoms` (`B_sat^r`) and `bSsAtoms` (`B_ss`) from Bichler, Morak, and Woltran
(`arXiv:2001.01089`), defines the deterministic witness substitution `redWitnessSubst`, and
verifies Example 5 (`\label{ex:running2}`, lines 719–733) on rule `r₂` of Example 4.

## Main definitions

* `HasBaseTables`: ground-interpretation invariant capturing exact `leq`/`or`/`g` tables.
* `redWitnessSubst`: explicit deterministic variable assignment witnessing completeness of
  `B_sat`, `B_ss`, and `B_red`.

## Main results

* `bSatAtoms_sound`, `bSatAtoms_complete`: exact soundness and completeness of `B_sat^r` w.r.t.
  FLP-reduct rule satisfaction.
* `bSsAtoms_sound`, `bSsAtoms_complete`: exact soundness and completeness of `B_ss` w.r.t. strict
  subset containment `Y ⊂ X`.
* `ex3_bSat_rule2`: verifies Example 5 (`\label{ex:running2}`, lines 719–733) on rule `r₂` of
  Example 4.
-/

public section

namespace Papers.arxiv_2001_01089

open Cslib.Logic.PL

universe u

/-! ### Semantic Soundness and Completeness of `B_sat` and `B_ss` -/

section Semantics

variable {A : Type u}

/-- Ground-interpretation invariant capturing exact Boolean `leq`/`or` tables and the encoding of a
guess `Φ` in `g`. -/
structure HasBaseTables (P : ELP A) (Φ : Set (EpistemicLit A))
    (I : Set (RedGroundAtom A)) : Prop where
  /-- Exact `leq` table: `leq(d₁, d₂) ∈ I` iff `d₁, d₂` are Booleans with `d₁ ≤ d₂`. -/
  leq_iff : ∀ d₁ d₂, (⟨.leq, [d₁, d₂]⟩ : RedGroundAtom A) ∈ I ↔
    ∃ b₁ b₂ : Bool, d₁ = .bit b₁ ∧ d₂ = .bit b₂ ∧ (!b₁ || b₂) = true
  /-- Exact `or` table: `or(d₁, d₂, d₃) ∈ I` iff `d₁, d₂, d₃` are Booleans with `b₁ || b₂ = b₃`. -/
  or_iff : ∀ d₁ d₂ d₃, (⟨.or, [d₁, d₂, d₃]⟩ : RedGroundAtom A) ∈ I ↔
    ∃ b₁ b₂ b₃ : Bool, d₁ = .bit b₁ ∧ d₂ = .bit b₂ ∧ d₃ = .bit b₃ ∧ (b₁ || b₂) = b₃
  /-- Exact `g` table on `P.elits`: `g(ℓ, d) ∈ I` iff `d` is the indicator of `not ℓ ∈ Φ`. -/
  guess_iff : ∀ el ∈ P.elits, ∀ d,
    (⟨.g, [.lit el.lit, d]⟩ : RedGroundAtom A) ∈ I ↔
      ∃ b : Bool, d = .bit b ∧ (b = true ↔ el ∈ Φ)

/-- Membership of `gLeq b₁ b₂` in an interpretation with base tables. -/
theorem HasBaseTables.gLeq_mem {P : ELP A} {Φ : Set (EpistemicLit A)}
    {I : Set (RedGroundAtom A)} (hI : HasBaseTables P Φ I) {b₁ b₂ : Bool}
    (hle : (!b₁ || b₂) = true) : gLeq b₁ b₂ ∈ I := by
  have heq : (⟨.leq, [.bit b₁, .bit b₂]⟩ : RedGroundAtom A) = gLeq b₁ b₂ :=
    (eq_gLeq_iff _ _ _).2 ⟨rfl, rfl⟩
  rw [← heq]
  exact (hI.leq_iff _ _).2 ⟨b₁, b₂, rfl, rfl, hle⟩

/-- Membership of `gOr b₁ b₂ (b₁ || b₂)` in an interpretation with base tables. -/
theorem HasBaseTables.gOr_mem {P : ELP A} {Φ : Set (EpistemicLit A)}
    {I : Set (RedGroundAtom A)} (hI : HasBaseTables P Φ I) (b₁ b₂ : Bool) :
    gOr b₁ b₂ (b₁ || b₂) ∈ I := by
  have heq : (⟨.or, [.bit b₁, .bit b₂, .bit (b₁ || b₂)]⟩ : RedGroundAtom A) =
      gOr b₁ b₂ (b₁ || b₂) :=
    (eq_gOr_iff _ _ _ _).2 ⟨rfl, rfl⟩
  rw [← heq]
  exact (hI.or_iff _ _ _).2 ⟨b₁, b₂, b₁ || b₂, rfl, rfl, rfl, rfl⟩

/-- Membership of `gGuess el.lit b` in an interpretation with base tables. -/
theorem HasBaseTables.gGuess_mem {P : ELP A} {Φ : Set (EpistemicLit A)}
    {I : Set (RedGroundAtom A)} (hI : HasBaseTables P Φ I) {el : EpistemicLit A}
    (hel : el ∈ P.elits) {b : Bool} (hb : b = true ↔ el ∈ Φ) : gGuess el.lit b ∈ I := by
  have heq : (⟨.g, [.lit el.lit, .bit b]⟩ : RedGroundAtom A) = gGuess el.lit b :=
    (eq_gGuess_iff _ _ _).2 ⟨rfl, rfl⟩
  rw [← heq]
  exact (hI.guess_iff el hel _).2 ⟨b, rfl, hb⟩

/-- Membership characterization of `gGuess el.lit b` in an interpretation with base tables. -/
theorem HasBaseTables.gGuess_mem_iff {P : ELP A} {Φ : Set (EpistemicLit A)}
    {I : Set (RedGroundAtom A)} (hI : HasBaseTables P Φ I) {el : EpistemicLit A}
    (hel : el ∈ P.elits) (b : Bool) :
    gGuess el.lit b ∈ I ↔ (b = true ↔ el ∈ Φ) := by
  have heq : (⟨.g, [.lit el.lit, .bit b]⟩ : RedGroundAtom A) = gGuess el.lit b :=
    (eq_gGuess_iff _ _ _).2 ⟨rfl, rfl⟩
  rw [← heq, hI.guess_iff el hel]
  constructor
  · rintro ⟨b', hb', hΦ⟩
    cases hb'; exact hΦ
  · intro hΦ; exact ⟨b, rfl, hΦ⟩

/-- Membership characterization of `gOr b₁ b₂ b₃` in an interpretation with base tables. -/
theorem HasBaseTables.gOr_mem_iff {P : ELP A} {Φ : Set (EpistemicLit A)}
    {I : Set (RedGroundAtom A)} (hI : HasBaseTables P Φ I) (b₁ b₂ b₃ : Bool) :
    gOr b₁ b₂ b₃ ∈ I ↔ (b₁ || b₂) = b₃ := by
  have heq : (⟨.or, [.bit b₁, .bit b₂, .bit b₃]⟩ : RedGroundAtom A) = gOr b₁ b₂ b₃ :=
    (eq_gOr_iff _ _ _ _).2 ⟨rfl, rfl⟩
  rw [← heq, hI.or_iff]
  constructor
  · rintro ⟨c₁, c₂, c₃, e1, e2, e3, hor⟩
    cases e1; cases e2; cases e3; exact hor
  · intro hor; exact ⟨b₁, b₂, b₃, rfl, rfl, rfl, hor⟩

private theorem eval_ngOr_mem_iff {P : ELP A} {Φ : Set (EpistemicLit A)}
    {I : Set (RedGroundAtom A)} (hI : HasBaseTables P Φ I) {θ : RedVar A → RedDom A}
    {t₁ t₂ t₃ : RedTerm A} {g : RedGroundAtom A}
    (heval : (ngOr t₁ t₂ t₃).eval RedDom.ofBit RedDom.asBit θ = some g) :
    g ∈ I ↔ ∃ b₁ b₂ b₃ : Bool,
      t₁.eval RedDom.ofBit RedDom.asBit θ = some (.bit b₁) ∧
      t₂.eval RedDom.ofBit RedDom.asBit θ = some (.bit b₂) ∧
      t₃.eval RedDom.ofBit RedDom.asBit θ = some (.bit b₃) ∧
      (b₁ || b₂) = b₃ := by
  rw [NGAtom.eval_eq_some_iff] at heval
  rcases heval with ⟨hpred, hargs⟩
  simp only [ngOr_pred] at hpred
  simp only [ngOr_args, List.mapM_cons, List.mapM_nil] at hargs
  cases h1 : t₁.eval RedDom.ofBit RedDom.asBit θ with
  | none => simp [h1] at hargs
  | some d₁ =>
    cases h2 : t₂.eval RedDom.ofBit RedDom.asBit θ with
    | none => simp [h1, h2] at hargs
    | some d₂ =>
      cases h3 : t₃.eval RedDom.ofBit RedDom.asBit θ with
      | none => simp [h1, h2, h3] at hargs
      | some d₃ =>
        have hds : [d₁, d₂, d₃] = g.args := by simpa [h1, h2, h3] using hargs
        have hg : g = ⟨.or, [d₁, d₂, d₃]⟩ := by
          cases g
          simp only at hpred hds
          subst hpred hds
          rfl
        rw [hg, hI.or_iff]
        constructor
        · rintro ⟨b₁, b₂, b₃, rfl, rfl, rfl, hor⟩
          exact ⟨b₁, b₂, b₃, rfl, rfl, rfl, hor⟩
        · rintro ⟨b₁, b₂, b₃, e1, e2, e3, hor⟩
          exact ⟨b₁, b₂, b₃, Option.some.inj e1, Option.some.inj e2, Option.some.inj e3, hor⟩

private theorem eval_ngLeq_mem_iff {P : ELP A} {Φ : Set (EpistemicLit A)}
    {I : Set (RedGroundAtom A)} (hI : HasBaseTables P Φ I) {θ : RedVar A → RedDom A}
    {t₁ t₂ : RedTerm A} {g : RedGroundAtom A}
    (heval : (ngLeq t₁ t₂).eval RedDom.ofBit RedDom.asBit θ = some g) :
    g ∈ I ↔ ∃ b₁ b₂ : Bool,
      t₁.eval RedDom.ofBit RedDom.asBit θ = some (.bit b₁) ∧
      t₂.eval RedDom.ofBit RedDom.asBit θ = some (.bit b₂) ∧
      (!b₁ || b₂) = true := by
  rw [NGAtom.eval_eq_some_iff] at heval
  rcases heval with ⟨hpred, hargs⟩
  simp only [ngLeq_pred] at hpred
  simp only [ngLeq_args, List.mapM_cons, List.mapM_nil] at hargs
  cases h1 : t₁.eval RedDom.ofBit RedDom.asBit θ with
  | none => simp [h1] at hargs
  | some d₁ =>
    cases h2 : t₂.eval RedDom.ofBit RedDom.asBit θ with
    | none => simp [h1, h2] at hargs
    | some d₂ =>
      have hds : [d₁, d₂] = g.args := by simpa [h1, h2] using hargs
      have hg : g = ⟨.leq, [d₁, d₂]⟩ := by
        cases g
        simp only at hpred hds
        subst hpred hds
        rfl
      rw [hg, hI.leq_iff]
      constructor
      · rintro ⟨b₁, b₂, rfl, rfl, hle⟩
        exact ⟨b₁, b₂, rfl, rfl, hle⟩
      · rintro ⟨b₁, b₂, e1, e2, hle⟩
        exact ⟨b₁, b₂, Option.some.inj e1, Option.some.inj e2, hle⟩

private theorem eval_ngGuess_mem_iff {P : ELP A} {Φ : Set (EpistemicLit A)}
    {I : Set (RedGroundAtom A)} (hI : HasBaseTables P Φ I) {θ : RedVar A → RedDom A}
    {el : EpistemicLit A} (hel : el ∈ P.elits) {t : RedTerm A} {g : RedGroundAtom A}
    (heval : (ngGuess (.const (.lit el.lit)) t).eval RedDom.ofBit RedDom.asBit θ = some g) :
    g ∈ I ↔ ∃ b : Bool,
      t.eval RedDom.ofBit RedDom.asBit θ = some (.bit b) ∧ (b = true ↔ el ∈ Φ) := by
  rw [NGAtom.eval_eq_some_iff] at heval
  rcases heval with ⟨hpred, hargs⟩
  simp only [ngGuess_pred] at hpred
  simp only [ngGuess_args, List.mapM_cons, List.mapM_nil, NGTerm.eval_const] at hargs
  cases ht : t.eval RedDom.ofBit RedDom.asBit θ with
  | none => simp [ht] at hargs
  | some d =>
    have hds : [.lit el.lit, d] = g.args := by simpa [ht] using hargs
    have hg : g = ⟨.g, [.lit el.lit, d]⟩ := by
      cases g
      simp only at hpred hds
      subst hpred hds
      rfl
    rw [hg, hI.guess_iff el hel]
    constructor
    · rintro ⟨b, rfl, hb⟩; exact ⟨b, rfl, hb⟩
    · rintro ⟨b, ed, hb⟩; exact ⟨b, Option.some.inj ed, hb⟩

/-- Soundness of a single `bSatStepAtoms` step: if all atoms in the step evaluate into `I`, then
`next` evaluates to `bit (prevBit || d.evalBool Φb X Y)`. -/
private theorem bSatStepAtoms_sound {P : ELP A} {Φ : Set (EpistemicLit A)}
    {Φb : EpistemicLit A → Bool} (hΦ : ∀ el, Φb el = true ↔ el ∈ Φ)
    {I : Set (RedGroundAtom A)} (hI : HasBaseTables P Φ I)
    {ruleIdx j : ℕ} {varX varY : A → RedVar A} {X Y : A → Bool}
    {θ : RedVar A → RedDom A}
    (hX : ∀ a, θ (varX a) = .bit (X a)) (hY : ∀ a, θ (varY a) = .bit (Y a))
    {prev next : RedTerm A} {prevBit : Bool}
    (hprev : prev.eval RedDom.ofBit RedDom.asBit θ = some (.bit prevBit))
    {d : RuleDisjunct A}
    (hdEl : ∀ e, (d = .bodyElem (.epistemic e) ∨ d = .bodyElem (.negEpistemic e)) → e ∈ P.elits)
    {gs : List (RedGroundAtom A)}
    (heval : (bSatStepAtoms ruleIdx j varX varY prev next d).mapM
      (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gs)
    (hmem : ∀ g ∈ gs, g ∈ I) :
    next.eval RedDom.ofBit RedDom.asBit θ = some (.bit (prevBit || d.evalBool Φb X Y)) := by
  have hall := NGRule.list_mapM_eval_eq_some_all_mem heval
  have hAtom : ∀ a ∈ bSatStepAtoms ruleIdx j varX varY prev next d,
      ∃ g, a.eval RedDom.ofBit RedDom.asBit θ = some g ∧ g ∈ I := by
    intro a ha
    cases haEval : a.eval RedDom.ofBit RedDom.asBit θ with
    | none =>
      exfalso
      have hnone : ∀ l : List (RedNGAtom A), a ∈ l →
          l.mapM (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = none := by
        intro l hl
        induction l with
        | nil => cases hl
        | cons x xs ih =>
          rcases List.mem_cons.1 hl with rfl | hxs
          · simp [haEval]
          · simp [ih hxs]
      rw [hnone _ ha] at heval; cases heval
    | some g => exact ⟨g, rfl, hmem g ((hall g).2 ⟨a, ha, haEval⟩)⟩
  have hOr : ∀ {t₁ t₂ t₃ : RedTerm A} {b₁ b₂ : Bool},
      t₁.eval RedDom.ofBit RedDom.asBit θ = some (.bit b₁) →
      t₂.eval RedDom.ofBit RedDom.asBit θ = some (.bit b₂) →
      ngOr t₁ t₂ t₃ ∈ bSatStepAtoms ruleIdx j varX varY prev next d →
      t₃.eval RedDom.ofBit RedDom.asBit θ = some (.bit (b₁ || b₂)) := by
    intro t₁ t₂ t₃ b₁ b₂ ht₁ ht₂ hmemA
    obtain ⟨g, hg, hgI⟩ := hAtom _ hmemA
    obtain ⟨c₁, c₂, c₃, e1, e2, e3, hor⟩ := (eval_ngOr_mem_iff hI hg).1 hgI
    have hc₁ : c₁ = b₁ := by cases Option.some.inj (e1.symm.trans ht₁); rfl
    have hc₂ : c₂ = b₂ := by cases Option.some.inj (e2.symm.trans ht₂); rfl
    subst hc₁ hc₂ hor; exact e3
  have hGuess : ∀ {el : EpistemicLit A}, el ∈ P.elits →
      ngGuess (.const (.lit el.lit)) (.var (.nElit ruleIdx j)) ∈
        bSatStepAtoms ruleIdx j varX varY prev next d →
      (NGTerm.var (.nElit ruleIdx j)).eval RedDom.ofBit RedDom.asBit θ = some (.bit (Φb el)) := by
    intro el hel hmemA
    obtain ⟨g, hg, hgI⟩ := hAtom _ hmemA
    obtain ⟨bn, hbnEval, hbn⟩ := (eval_ngGuess_mem_iff hI hel hg).1 hgI
    have hbnEq : bn = Φb el := Bool.eq_iff_iff.2 (hbn.trans (hΦ el).symm)
    subst hbnEq; exact hbnEval
  have hvarX : ∀ a, (NGTerm.var (varX a)).eval RedDom.ofBit RedDom.asBit θ = some (.bit (X a)) :=
    fun a ↦ by simp [hX]
  have hvarY : ∀ a, (NGTerm.var (varY a)).eval RedDom.ofBit RedDom.asBit θ = some (.bit (Y a)) :=
    fun a ↦ by simp [hY]
  cases d with
  | headAtom a => simpa using hOr hprev (hvarY a) (by simp)
  | bodyElem b =>
    cases b with
    | lit l =>
      rcases l with ⟨a, pol⟩
      cases pol
      · simpa using hOr hprev (hvarX a) (by simp)
      · simpa using hOr hprev (eval_oneSub_bit (hvarY a)) (by simp)
    | epistemic e =>
      rcases e with ⟨⟨a, pol⟩⟩
      have hel : (⟨(a, pol)⟩ : EpistemicLit A) ∈ P.elits := hdEl _ (Or.inl rfl)
      cases pol
      · have hn := hGuess (el := ⟨(a, false)⟩) hel (by simp)
        have ht := hOr (t₃ := .var (.tAux ruleIdx j)) hn (hvarY a) (by simp)
        simpa using hOr hprev (eval_oneSub_bit ht) (by simp)
      · have hn := hGuess (el := ⟨(a, true)⟩) hel (by simp)
        have ht := hOr (t₃ := .var (.tAux ruleIdx j)) hn (eval_oneSub_bit (hvarX a)) (by simp)
        simpa using hOr hprev (eval_oneSub_bit ht) (by simp)
    | negEpistemic e =>
      rcases e with ⟨⟨a, pol⟩⟩
      have hel : (⟨(a, pol)⟩ : EpistemicLit A) ∈ P.elits := hdEl _ (Or.inr rfl)
      cases pol
      · have hn := hGuess (el := ⟨(a, false)⟩) hel (by simp)
        have hh := hOr (t₃ := .var (.hAux ruleIdx j)) hprev hn (by simp)
        simpa [Bool.or_assoc] using hOr (t₃ := next) hh (hvarX a) (by simp)
      · have hn := hGuess (el := ⟨(a, true)⟩) hel (by simp)
        have hh := hOr (t₃ := .var (.hAux ruleIdx j)) hprev hn (by simp)
        simpa [Bool.or_assoc] using hOr (t₃ := next) hh (eval_oneSub_bit (hvarY a)) (by simp)

private theorem bSatChain_sound {P : ELP A} {Φ : Set (EpistemicLit A)}
    {Φb : EpistemicLit A → Bool} (hΦ : ∀ el, Φb el = true ↔ el ∈ Φ)
    {I : Set (RedGroundAtom A)} (hI : HasBaseTables P Φ I)
    {ruleIdx : ℕ} {varX varY : A → RedVar A} {X Y : A → Bool}
    {θ : RedVar A → RedDom A}
    (hX : ∀ a, θ (varX a) = .bit (X a)) (hY : ∀ a, θ (varY a) = .bit (Y a))
    {finalTerm : RedTerm A} {j : ℕ} {prev : RedTerm A} {prevBit : Bool}
    (hprev : prev.eval RedDom.ofBit RedDom.asBit θ = some (.bit prevBit))
    {ds : List (RuleDisjunct A)}
    (hdsEl : ∀ d ∈ ds, ∀ e,
      (d = .bodyElem (.epistemic e) ∨ d = .bodyElem (.negEpistemic e)) → e ∈ P.elits)
    {gs : List (RedGroundAtom A)}
    (heval : (bSatChain ruleIdx varX varY finalTerm j prev ds).mapM
      (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gs)
    (hmem : ∀ g ∈ gs, g ∈ I) :
    finalTerm.eval RedDom.ofBit RedDom.asBit θ =
      some (.bit (prevBit || ds.any (RuleDisjunct.evalBool Φb X Y))) := by
  induction ds generalizing j prev prevBit gs with
  | nil =>
    simp only [bSatChain_nil, List.mapM_cons, List.mapM_nil] at heval
    cases h1 : (ngOr prev (bitTerm false) finalTerm).eval RedDom.ofBit RedDom.asBit θ with
    | none => simp [h1] at heval
    | some g =>
      have hgs : [g] = gs := by simpa [h1] using heval
      subst hgs
      obtain ⟨b₁, b₂, b₃, e1, e2, e3, hor⟩ := (eval_ngOr_mem_iff hI h1).1 (hmem g (by simp))
      have hb₁ : b₁ = prevBit := by
        have := Option.some.inj (e1.symm.trans hprev); cases this; rfl
      have hb₂ : b₂ = false := by
        have := Option.some.inj (e2.symm.trans (eval_bitTerm θ false)); cases this; rfl
      subst hb₁ hb₂ hor
      simpa using e3
  | cons d rest ih =>
    cases rest with
    | nil =>
      rw [bSatChain_singleton] at heval
      have hstep := bSatStepAtoms_sound hΦ hI hX hY hprev
        (hdsEl d (by simp)) heval hmem
      simpa using hstep
    | cons d' rest' =>
      rw [bSatChain_cons_cons] at heval
      obtain ⟨g₁, g₂, h1, h2, rfl⟩ := (NGRule.list_mapM_eval_append_iff _ _ _).1 heval
      have hstep := bSatStepAtoms_sound hΦ hI hX hY hprev
        (hdsEl d (by simp)) h1 (fun g hg ↦ hmem g (List.mem_append_left _ hg))
      have hrest := ih hstep (fun x hx ↦ hdsEl x (List.mem_cons_of_mem _ hx)) h2
        (fun g hg ↦ hmem g (List.mem_append_right _ hg))
      simpa [Bool.or_assoc] using hrest

/-- Soundness of `bSatAtoms`: if `B_sat^r(varX, varY, finalBit)` is satisfied in `I` under `θ`
encoding `(X, Y)` with `Y ⊆ X`, then `finalBit = true` iff `Y` satisfies the FLP-reduct of `r^Φ`
w.r.t. `X`. -/
theorem bSatAtoms_sound {P : ELP A} {Φ : Set (EpistemicLit A)}
    {I : Set (RedGroundAtom A)} (hI : HasBaseTables P Φ I)
    {ruleIdx : ℕ} {varX varY : A → RedVar A} {X Y : A → Bool}
    (hYX : ∀ a, Y a = true → X a = true)
    {θ : RedVar A → RedDom A}
    (hX : ∀ a, θ (varX a) = .bit (X a)) (hY : ∀ a, θ (varY a) = .bit (Y a))
    {r : ElpRule A} (hr : r ∈ P.rules) {finalBit : Bool}
    {gs : List (RedGroundAtom A)}
    (heval : (bSatAtoms ruleIdx varX varY (bitTerm finalBit) r).mapM
      (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gs)
    (hmem : ∀ g ∈ gs, g ∈ I) :
    finalBit = true ↔
      ((r.reduct Φ).BodyHolds {a | X a = true} → (r.reduct Φ).IsModel {a | Y a = true}) := by
  classical
  let Φb : EpistemicLit A → Bool := fun el ↦ decide (el ∈ Φ)
  have hΦ : ∀ el, Φb el = true ↔ el ∈ Φ := fun el ↦ by simp [Φb]
  have hdsEl : ∀ d ∈ r.disjuncts, ∀ e,
      (d = .bodyElem (.epistemic e) ∨ d = .bodyElem (.negEpistemic e)) → e ∈ P.elits := by
    intro d hd e hde
    rw [ELP.mem_elits_iff]
    refine ⟨r, hr, (ElpRule.mem_elits_iff r e).2 ?_⟩
    rw [ElpRule.mem_disjuncts_iff] at hd
    rcases hd with ⟨a, _, rfl⟩ | ⟨b, hb, rfl⟩
    · rcases hde with h | h <;> cases h
    · rcases hde with h | h <;> cases h
      · exact Or.inl hb
      · exact Or.inr hb
  rw [bSatAtoms_eq_chain] at heval
  have hchain := bSatChain_sound hΦ hI hX hY (prevBit := false) (eval_bitTerm θ false) hdsEl heval
    hmem
  have hfin : finalBit = r.disjuncts.any (RuleDisjunct.evalBool Φb X Y) := by
    have := Option.some.inj ((eval_bitTerm θ finalBit).symm.trans hchain)
    cases this
    simp
  have hYXsub : {a | Y a = true} ⊆ {a | X a = true} := fun a ha ↦ hYX a ha
  rw [ElpRule.reduct_flp_isModel_iff hYXsub, hfin, List.any_eq_true]
  constructor
  · rintro ⟨d, hd, hdeval⟩
    rw [RuleDisjunct.evalBool_eq_true_iff Φ Φb hΦ X Y d] at hdeval
    rw [ElpRule.mem_disjuncts_iff] at hd
    rcases hd with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact Or.inl ⟨a, ha, hdeval⟩
    · exact Or.inr ⟨b, hb, hdeval⟩
  · rintro (⟨a, ha, haY⟩ | ⟨b, hb, hnot⟩)
    · refine ⟨.headAtom a, (ElpRule.mem_disjuncts_iff r _).2 (Or.inl ⟨a, ha, rfl⟩), ?_⟩
      exact (RuleDisjunct.evalBool_eq_true_iff Φ Φb hΦ X Y (.headAtom a)).2 haY
    · refine ⟨.bodyElem b, (ElpRule.mem_disjuncts_iff r _).2 (Or.inr ⟨b, hb, rfl⟩), ?_⟩
      exact (RuleDisjunct.evalBool_eq_true_iff Φ Φb hΦ X Y (.bodyElem b)).2 hnot

/-- Explicit witness substitution for `B_sat`, `B_ss`, and Rule 7 of `Π'_{check_3}` given a guess
indicator `Φb`, truth assignments `X, Y`, an atom ordering `e`, and the ELP `P`. -/
def redWitnessSubst {n : ℕ} (e : Fin n ≃ A) (P : ELP A)
    (Φb : EpistemicLit A → Bool) (X Y : A → Bool) : RedVar A → RedDom A
  | .atomArg => .bit false
  | .litArg => .bit false
  | .x a => .bit (X a)
  | .y a => .bit (Y a)
  | .rAcc ruleIdx step =>
      match P.rules[ruleIdx]? with
      | none => .bit false
      | some r => .bit ((r.disjuncts.take step).any (RuleDisjunct.evalBool Φb X Y))
  | .nElit ruleIdx step =>
      match P.rules[ruleIdx]? with
      | none => .bit false
      | some r =>
          match r.disjuncts[step]? with
          | some (.bodyElem (.epistemic el)) => .bit (Φb el)
          | some (.bodyElem (.negEpistemic el)) => .bit (Φb el)
          | _ => .bit false
  | .tAux ruleIdx step =>
      match P.rules[ruleIdx]? with
      | none => .bit false
      | some r =>
          match r.disjuncts[step]? with
          | some (.bodyElem (.epistemic ⟨(a, true)⟩)) => .bit (Φb ⟨(a, true)⟩ || !(X a))
          | some (.bodyElem (.epistemic ⟨(a, false)⟩)) => .bit (Φb ⟨(a, false)⟩ || Y a)
          | _ => .bit false
  | .hAux ruleIdx step =>
      match P.rules[ruleIdx]? with
      | none => .bit false
      | some r =>
          let prev := (r.disjuncts.take step).any (RuleDisjunct.evalBool Φb X Y)
          match r.disjuncts[step]? with
          | some (.bodyElem (.negEpistemic el)) => .bit (prev || Φb el)
          | _ => .bit false
  | .ssN step =>
      .bit ((((List.finRange n).map e).take step).any fun a ↦ X a && !(Y a))
  | .c3N el => .bit (Φb el)
  | .c3X el => .bit (X el.atom)

@[simp] theorem redWitnessSubst_atomArg {n : ℕ} (e : Fin n ≃ A) (P : ELP A)
    (Φb : EpistemicLit A → Bool) (X Y : A → Bool) :
    redWitnessSubst e P Φb X Y .atomArg = .bit false := by rfl

@[simp] theorem redWitnessSubst_litArg {n : ℕ} (e : Fin n ≃ A) (P : ELP A)
    (Φb : EpistemicLit A → Bool) (X Y : A → Bool) :
    redWitnessSubst e P Φb X Y .litArg = .bit false := by rfl

@[simp] theorem redWitnessSubst_x {n : ℕ} (e : Fin n ≃ A) (P : ELP A)
    (Φb : EpistemicLit A → Bool) (X Y : A → Bool) (a : A) :
    redWitnessSubst e P Φb X Y (.x a) = .bit (X a) := by rfl

@[simp] theorem redWitnessSubst_y {n : ℕ} (e : Fin n ≃ A) (P : ELP A)
    (Φb : EpistemicLit A → Bool) (X Y : A → Bool) (a : A) :
    redWitnessSubst e P Φb X Y (.y a) = .bit (Y a) := by rfl

@[simp] theorem redWitnessSubst_c3N {n : ℕ} (e : Fin n ≃ A) (P : ELP A)
    (Φb : EpistemicLit A → Bool) (X Y : A → Bool) (el : EpistemicLit A) :
    redWitnessSubst e P Φb X Y (.c3N el) = .bit (Φb el) := by rfl

@[simp] theorem redWitnessSubst_c3X {n : ℕ} (e : Fin n ≃ A) (P : ELP A)
    (Φb : EpistemicLit A → Bool) (X Y : A → Bool) (el : EpistemicLit A) :
    redWitnessSubst e P Φb X Y (.c3X el) = .bit (X el.atom) := by rfl

@[simp] theorem redWitnessSubst_ssN {n : ℕ} (e : Fin n ≃ A) (P : ELP A)
    (Φb : EpistemicLit A → Bool) (X Y : A → Bool) (step : ℕ) :
    redWitnessSubst e P Φb X Y (.ssN step) =
      .bit ((((List.finRange n).map e).take step).any fun a ↦ X a && !(Y a)) := by rfl

/-- Helper: completeness of a single `bSatStepAtoms` step under any substitution matching
`X`, `Y`, `nElit`, `tAux`, `hAux`, `prev`, and `next`. -/
private theorem bSatStepAtoms_complete {P : ELP A} {Φ : Set (EpistemicLit A)}
    {Φb : EpistemicLit A → Bool} (hΦ : ∀ el, Φb el = true ↔ el ∈ Φ)
    {I : Set (RedGroundAtom A)} (hI : HasBaseTables P Φ I)
    {ruleIdx j : ℕ} {varX varY : A → RedVar A} {X Y : A → Bool}
    {θ : RedVar A → RedDom A}
    (hX : ∀ a, θ (varX a) = .bit (X a)) (hY : ∀ a, θ (varY a) = .bit (Y a))
    {prev next : RedTerm A} {prevBit : Bool}
    (hprev : prev.eval RedDom.ofBit RedDom.asBit θ = some (.bit prevBit))
    {d : RuleDisjunct A}
    (hnext : next.eval RedDom.ofBit RedDom.asBit θ = some (.bit (prevBit || d.evalBool Φb X Y)))
    (hnElit : ∀ el, (d = .bodyElem (.epistemic el) ∨ d = .bodyElem (.negEpistemic el)) →
      θ (.nElit ruleIdx j) = .bit (Φb el))
    (htAux : ∀ a pol, d = .bodyElem (.epistemic ⟨(a, pol)⟩) →
      θ (.tAux ruleIdx j) = .bit (Φb ⟨(a, pol)⟩ || if pol then !(X a) else Y a))
    (hhAux : ∀ el, d = .bodyElem (.negEpistemic el) →
      θ (.hAux ruleIdx j) = .bit (prevBit || Φb el))
    (hdEl : ∀ e, (d = .bodyElem (.epistemic e) ∨ d = .bodyElem (.negEpistemic e)) → e ∈ P.elits) :
    ∃ gs, (bSatStepAtoms ruleIdx j varX varY prev next d).mapM
        (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gs ∧ ∀ g ∈ gs, g ∈ I := by
  have horMem : ∀ b₁ b₂ : Bool, gOr b₁ b₂ (b₁ || b₂) ∈ I :=
    fun b₁ b₂ ↦ hI.gOr_mem b₁ b₂
  have hguessMem : ∀ el ∈ P.elits, gGuess el.lit (Φb el) ∈ I :=
    fun el hel ↦ hI.gGuess_mem hel (hΦ el)
  have hvarX : ∀ a, (NGTerm.var (varX a)).eval RedDom.ofBit RedDom.asBit θ = some (.bit (X a)) :=
    fun a ↦ by simp [hX]
  have hvarY : ∀ a, (NGTerm.var (varY a)).eval RedDom.ofBit RedDom.asBit θ = some (.bit (Y a)) :=
    fun a ↦ by simp [hY]
  cases d with
  | headAtom a =>
    refine ⟨[gOr prevBit (Y a) (prevBit || Y a)], ?_, by simp [horMem]⟩
    have h1 := eval_ngOr_bit hprev (hvarY a) (by simpa using hnext)
    simp [h1]
  | bodyElem b =>
    cases b with
    | lit l =>
      rcases l with ⟨a, pol⟩
      cases pol
      · refine ⟨[gOr prevBit (X a) (prevBit || X a)], ?_, by simp [horMem]⟩
        have h1 := eval_ngOr_bit hprev (hvarX a) (by simpa using hnext)
        simp [h1]
      · refine ⟨[gOr prevBit (!(Y a)) (prevBit || !(Y a))], ?_, by simp [horMem]⟩
        have hone := eval_oneSub_bit (hvarY a)
        have h1 := eval_ngOr_bit hprev hone (by simpa using hnext)
        simp [h1]
    | epistemic e =>
      rcases e with ⟨⟨a, pol⟩⟩
      have hel : (⟨(a, pol)⟩ : EpistemicLit A) ∈ P.elits := hdEl _ (Or.inl rfl)
      have hn : (NGTerm.var (.nElit ruleIdx j)).eval RedDom.ofBit RedDom.asBit θ =
          some (.bit (Φb ⟨(a, pol)⟩)) := by simp [hnElit _ (Or.inl rfl)]
      cases pol
      · have ht : (NGTerm.var (.tAux ruleIdx j)).eval RedDom.ofBit RedDom.asBit θ =
            some (.bit (Φb ⟨(a, false)⟩ || Y a)) := by
          simp [htAux a false rfl]
        let tBit := Φb ⟨(a, false)⟩ || Y a
        have h1 := eval_ngGuess_lit_bit (NGTerm.eval_const RedDom.ofBit RedDom.asBit θ
          (.lit (a, false))) hn
        have h2 := eval_ngOr_bit hn (hvarY a) ht
        have honeT := eval_oneSub_bit ht
        have h3 := eval_ngOr_bit hprev honeT (by simpa [tBit] using hnext)
        refine ⟨[gGuess (a, false) (Φb ⟨(a, false)⟩), gOr (Φb ⟨(a, false)⟩) (Y a) tBit,
          gOr prevBit (!tBit) (prevBit || !tBit)], ?_, ?_⟩
        · simp [h1, h2, h3, tBit]
        · intro g hg
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl
          · exact hguessMem ⟨(a, false)⟩ hel
          · exact horMem _ _
          · exact horMem _ _
      · have ht : (NGTerm.var (.tAux ruleIdx j)).eval RedDom.ofBit RedDom.asBit θ =
            some (.bit (Φb ⟨(a, true)⟩ || !(X a))) := by
          simp [htAux a true rfl]
        let tBit := Φb ⟨(a, true)⟩ || !(X a)
        have h1 := eval_ngGuess_lit_bit (NGTerm.eval_const RedDom.ofBit RedDom.asBit θ
          (.lit (a, true))) hn
        have honeX := eval_oneSub_bit (hvarX a)
        have h2 := eval_ngOr_bit hn honeX ht
        have honeT := eval_oneSub_bit ht
        have h3 := eval_ngOr_bit hprev honeT (by simpa [tBit] using hnext)
        refine ⟨[gGuess (a, true) (Φb ⟨(a, true)⟩), gOr (Φb ⟨(a, true)⟩) (!(X a)) tBit,
          gOr prevBit (!tBit) (prevBit || !tBit)], ?_, ?_⟩
        · simp [h1, h2, h3, tBit]
        · intro g hg
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl
          · exact hguessMem ⟨(a, true)⟩ hel
          · exact horMem _ _
          · exact horMem _ _
    | negEpistemic e =>
      rcases e with ⟨⟨a, pol⟩⟩
      have hel : (⟨(a, pol)⟩ : EpistemicLit A) ∈ P.elits := hdEl _ (Or.inr rfl)
      have hn : (NGTerm.var (.nElit ruleIdx j)).eval RedDom.ofBit RedDom.asBit θ =
          some (.bit (Φb ⟨(a, pol)⟩)) := by simp [hnElit _ (Or.inr rfl)]
      have hh : (NGTerm.var (.hAux ruleIdx j)).eval RedDom.ofBit RedDom.asBit θ =
          some (.bit (prevBit || Φb ⟨(a, pol)⟩)) := by simp [hhAux _ rfl]
      let hBit := prevBit || Φb ⟨(a, pol)⟩
      cases pol
      · have h1 := eval_ngGuess_lit_bit (NGTerm.eval_const RedDom.ofBit RedDom.asBit θ
          (.lit (a, false))) hn
        have h2 := eval_ngOr_bit hprev hn hh
        have h3 := eval_ngOr_bit hh (hvarX a)
          (by simpa [hBit, Bool.or_assoc] using hnext)
        refine ⟨[gGuess (a, false) (Φb ⟨(a, false)⟩), gOr prevBit (Φb ⟨(a, false)⟩) hBit,
          gOr hBit (X a) (hBit || X a)], ?_, ?_⟩
        · simp [h1, h2, h3, hBit, Bool.or_assoc]
        · intro g hg
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl
          · exact hguessMem ⟨(a, false)⟩ hel
          · exact horMem _ _
          · exact horMem _ _
      · have h1 := eval_ngGuess_lit_bit (NGTerm.eval_const RedDom.ofBit RedDom.asBit θ
          (.lit (a, true))) hn
        have h2 := eval_ngOr_bit hprev hn hh
        have honeY := eval_oneSub_bit (hvarY a)
        have h3 := eval_ngOr_bit hh honeY
          (by simpa [hBit, Bool.or_assoc] using hnext)
        refine ⟨[gGuess (a, true) (Φb ⟨(a, true)⟩), gOr prevBit (Φb ⟨(a, true)⟩) hBit,
          gOr hBit (!(Y a)) (hBit || !(Y a))], ?_, ?_⟩
        · simp [h1, h2, h3, hBit, Bool.or_assoc]
        · intro g hg
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl
          · exact hguessMem ⟨(a, true)⟩ hel
          · exact horMem _ _
          · exact horMem _ _

/-- Completeness of `bSatAtoms` under `redWitnessSubst`: when `finalBit` agrees with FLP-reduct
satisfaction of `r^Φ` on `(X, Y)` (with `Y ⊆ X`), `redWitnessSubst` satisfies every atom of
`bSatAtoms`. -/
theorem bSatAtoms_complete {n : ℕ} (e : Fin n ≃ A) {P : ELP A} {Φ : Set (EpistemicLit A)}
    {Φb : EpistemicLit A → Bool} (hΦ : ∀ el, Φb el = true ↔ el ∈ Φ)
    {I : Set (RedGroundAtom A)} (hI : HasBaseTables P Φ I)
    {ruleIdx : ℕ} {r : ElpRule A} (hidx : P.rules[ruleIdx]? = some r)
    {varX varY : A → RedVar A} {X Y : A → Bool}
    (hYX : ∀ a, Y a = true → X a = true)
    (hX : ∀ a, redWitnessSubst e P Φb X Y (varX a) = .bit (X a))
    (hY : ∀ a, redWitnessSubst e P Φb X Y (varY a) = .bit (Y a))
    {finalBit : Bool}
    (hfin : finalBit = true ↔
      ((r.reduct Φ).BodyHolds {a | X a = true} → (r.reduct Φ).IsModel {a | Y a = true})) :
    ∃ gs, (bSatAtoms ruleIdx varX varY (bitTerm finalBit) r).mapM
        (NGAtom.eval RedDom.ofBit RedDom.asBit (redWitnessSubst e P Φb X Y)) = some gs ∧
      ∀ g ∈ gs, g ∈ I := by
  let θ := redWitnessSubst e P Φb X Y
  have hr : r ∈ P.rules := List.mem_of_getElem? hidx
  have hYXsub : {a | Y a = true} ⊆ {a | X a = true} := fun a ha ↦ hYX a ha
  have hfinEq : finalBit = r.disjuncts.any (RuleDisjunct.evalBool Φb X Y) := by
    apply Bool.eq_iff_iff.2
    rw [hfin, ElpRule.reduct_flp_isModel_iff hYXsub, List.any_eq_true]
    constructor
    · rintro (⟨a, ha, haY⟩ | ⟨b, hb, hnot⟩)
      · refine ⟨.headAtom a, (ElpRule.mem_disjuncts_iff r _).2 (Or.inl ⟨a, ha, rfl⟩), ?_⟩
        exact (RuleDisjunct.evalBool_eq_true_iff Φ Φb hΦ X Y (.headAtom a)).2 haY
      · refine ⟨.bodyElem b, (ElpRule.mem_disjuncts_iff r _).2 (Or.inr ⟨b, hb, rfl⟩), ?_⟩
        exact (RuleDisjunct.evalBool_eq_true_iff Φ Φb hΦ X Y (.bodyElem b)).2 hnot
    · rintro ⟨d, hd, hdeval⟩
      rw [RuleDisjunct.evalBool_eq_true_iff Φ Φb hΦ X Y d] at hdeval
      rw [ElpRule.mem_disjuncts_iff] at hd
      rcases hd with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · exact Or.inl ⟨a, ha, hdeval⟩
      · exact Or.inr ⟨b, hb, hdeval⟩
  have hdsEl : ∀ d ∈ r.disjuncts, ∀ el,
      (d = .bodyElem (.epistemic el) ∨ d = .bodyElem (.negEpistemic el)) → el ∈ P.elits := by
    intro d hd el hde
    rw [ELP.mem_elits_iff]
    refine ⟨r, hr, (ElpRule.mem_elits_iff r el).2 ?_⟩
    rw [ElpRule.mem_disjuncts_iff] at hd
    rcases hd with ⟨a, _, rfl⟩ | ⟨b, hb, rfl⟩
    · rcases hde with h | h <;> cases h
    · rcases hde with h | h <;> cases h
      · exact Or.inl hb
      · exact Or.inr hb
  have haux : ∀ (ds : List (RuleDisjunct A)) (j : ℕ) (prev : RedTerm A),
      r.disjuncts.drop j = ds →
      prev.eval RedDom.ofBit RedDom.asBit θ =
        some (.bit ((r.disjuncts.take j).any (RuleDisjunct.evalBool Φb X Y))) →
      ∃ gs, (bSatChain ruleIdx varX varY (bitTerm finalBit) j prev ds).mapM
          (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gs ∧ ∀ g ∈ gs, g ∈ I := by
    intro ds
    induction ds with
    | nil =>
      intro j prev hdrop hprev
      have htake : r.disjuncts.take j = r.disjuncts := by
        have h := List.take_append_drop j r.disjuncts
        rw [hdrop, List.append_nil] at h
        exact h
      rw [htake, ← hfinEq] at hprev
      refine ⟨[gOr finalBit false finalBit], ?_, ?_⟩
      · have h1 := eval_ngOr_bit hprev (eval_bitTerm θ false) (eval_bitTerm θ finalBit)
        simp [h1]
      · intro g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        subst hg
        simpa using hI.gOr_mem finalBit false
    | cons d rest ih =>
      intro j prev hdrop hprev
      have hjlt : j < r.disjuncts.length := by
        by_contra hge
        have hnil : r.disjuncts.drop j = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)
        rw [hnil] at hdrop
        cases hdrop
      have hget : r.disjuncts[j]? = some d := by
        rw [List.getElem?_eq_getElem hjlt]
        have h0 : (r.disjuncts.drop j)[0]? = some d := by simp [hdrop]
        rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hjlt] at h0
        exact h0
      have hdMem : d ∈ r.disjuncts := List.mem_of_getElem? hget
      have htakeSucc :
          (r.disjuncts.take (j + 1)).any (RuleDisjunct.evalBool Φb X Y) =
          ((r.disjuncts.take j).any (RuleDisjunct.evalBool Φb X Y) ||
            d.evalBool Φb X Y) := by
        rw [List.take_add_one, hget, Option.toList_some, List.any_append]
        simp
      have hnElit : ∀ el, (d = .bodyElem (.epistemic el) ∨ d = .bodyElem (.negEpistemic el)) →
          θ (.nElit ruleIdx j) = .bit (Φb el) := by
        rintro el (rfl | rfl) <;> simp [θ, redWitnessSubst, hidx, hget]
      have htAux : ∀ a pol, d = .bodyElem (.epistemic ⟨(a, pol)⟩) →
          θ (.tAux ruleIdx j) = .bit (Φb ⟨(a, pol)⟩ || if pol then !(X a) else Y a) := by
        rintro a pol rfl
        cases pol <;> simp [θ, redWitnessSubst, hidx, hget]
      have hhAux : ∀ el, d = .bodyElem (.negEpistemic el) →
          θ (.hAux ruleIdx j) =
            .bit ((r.disjuncts.take j).any (RuleDisjunct.evalBool Φb X Y) || Φb el) := by
        rintro el rfl
        simp [θ, redWitnessSubst, hidx, hget]
      cases rest with
      | nil =>
        have htakeAll : r.disjuncts.take (j + 1) = r.disjuncts := by
          have h := List.take_append_drop j r.disjuncts
          rw [hdrop] at h
          have hlen : r.disjuncts.length = j + 1 := by
            have := congrArg List.length h
            simp only [List.length_append, List.length_take, List.length_singleton] at this
            omega
          rw [← hlen, List.take_length]
        have hnext : (bitTerm finalBit).eval RedDom.ofBit RedDom.asBit θ =
            some (.bit ((r.disjuncts.take j).any (RuleDisjunct.evalBool Φb X Y) ||
              d.evalBool Φb X Y)) := by
          rw [← htakeSucc, htakeAll, ← hfinEq]
          exact eval_bitTerm θ finalBit
        simpa using
          bSatStepAtoms_complete hΦ hI hX hY hprev hnext hnElit htAux hhAux (hdsEl d hdMem)
      | cons d' rest' =>
        have hnext : (NGTerm.var (RedVar.rAcc ruleIdx (j + 1))).eval RedDom.ofBit RedDom.asBit θ =
            some (.bit ((r.disjuncts.take j).any (RuleDisjunct.evalBool Φb X Y) ||
              d.evalBool Φb X Y)) := by
          simp [θ, redWitnessSubst, hidx, htakeSucc]
        obtain ⟨g1, hg1, hg1I⟩ :=
          bSatStepAtoms_complete hΦ hI hX hY hprev hnext hnElit htAux hhAux (hdsEl d hdMem)
        have hdropSucc : r.disjuncts.drop (j + 1) = d' :: rest' := by
          rw [← List.drop_drop, hdrop]
          rfl
        have hprevSucc : (NGTerm.var (RedVar.rAcc ruleIdx (j + 1))).eval
            RedDom.ofBit RedDom.asBit θ =
            some (.bit ((r.disjuncts.take (j + 1)).any (RuleDisjunct.evalBool Φb X Y))) := by
          simp [θ, redWitnessSubst, hidx]
        obtain ⟨g2, hg2, hg2I⟩ := ih (j + 1) _ hdropSucc hprevSucc
        refine ⟨g1 ++ g2, ?_, ?_⟩
        · simpa using NGRule.list_mapM_eval_append hg1 hg2
        · intro g hg
          rcases List.mem_append.1 hg with h | h
          · exact hg1I g h
          · exact hg2I g h
  rw [bSatAtoms_eq_chain]
  exact haux r.disjuncts 0 (bitTerm false) rfl (by simp)

/-- Soundness of `bSsChain`: if all atoms in `bSsChain` hold in `I` under `θ` encoding `(X, Y)`,
then `Y a ≤ X a` for every `a ∈ l` and `prevBit || ∃ a ∈ l, X a ∧ ¬Y a` is `true`. -/
private theorem bSsChain_sound {P : ELP A} {Φ : Set (EpistemicLit A)}
    {I : Set (RedGroundAtom A)} (hI : HasBaseTables P Φ I)
    {X Y : A → Bool} {θ : RedVar A → RedDom A}
    (hX : ∀ a, θ (.x a) = .bit (X a)) (hY : ∀ a, θ (.y a) = .bit (Y a))
    {j : ℕ} {prev : RedTerm A} {prevBit : Bool}
    (hprev : prev.eval RedDom.ofBit RedDom.asBit θ = some (.bit prevBit))
    {l : List A} {gs : List (RedGroundAtom A)}
    (heval : (bSsChain j prev l).mapM (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gs)
    (hmem : ∀ g ∈ gs, g ∈ I) :
    (∀ a ∈ l, Y a = true → X a = true) ∧
      (prevBit = true ∨ ∃ a ∈ l, X a = true ∧ Y a = false) := by
  have hvarX : ∀ a, (NGTerm.var (.x a)).eval RedDom.ofBit RedDom.asBit θ = some (.bit (X a)) :=
    fun a ↦ by simp [hX]
  have hvarY : ∀ a, (NGTerm.var (.y a)).eval RedDom.ofBit RedDom.asBit θ = some (.bit (Y a)) :=
    fun a ↦ by simp [hY]
  induction l generalizing j prev prevBit gs with
  | nil =>
    simp only [bSsChain_nil, List.mapM_cons, List.mapM_nil] at heval
    cases h1 : (ngOr prev (bitTerm false) (bitTerm true)).eval RedDom.ofBit RedDom.asBit θ with
    | none => simp [h1] at heval
    | some g =>
      have hgs : [g] = gs := by simpa [h1] using heval
      subst hgs
      obtain ⟨b₁, b₂, b₃, e1, e2, e3, hor⟩ := (eval_ngOr_mem_iff hI h1).1 (hmem g (by simp))
      have hb₁ : b₁ = prevBit := by
        have := Option.some.inj (e1.symm.trans hprev); cases this; rfl
      have hb₂ : b₂ = false := by
        have := Option.some.inj (e2.symm.trans (eval_bitTerm θ false)); cases this; rfl
      have hb₃ : b₃ = true := by
        have := Option.some.inj (e3.symm.trans (eval_bitTerm θ true)); cases this; rfl
      subst hb₁ hb₂ hb₃
      refine ⟨by simp, Or.inl (by simpa using hor)⟩
  | cons a rest ih =>
    cases rest with
    | nil =>
      rw [bSsChain_singleton] at heval
      have hall := NGRule.list_mapM_eval_eq_some_all_mem heval
      cases h1 : (ngLeq (.var (.y a)) (.var (.x a))).eval RedDom.ofBit RedDom.asBit θ with
      | none => simp [h1] at heval
      | some g1 =>
        cases h2 : (ngOr prev (.bitSub (.var (.x a)) (.var (.y a))) (bitTerm true)).eval
            RedDom.ofBit RedDom.asBit θ with
        | none => simp [h1, h2] at heval
        | some g2 =>
          have hg1I : g1 ∈ I := hmem g1 ((hall g1).2 ⟨_, by simp, h1⟩)
          have hg2I : g2 ∈ I := hmem g2 ((hall g2).2 ⟨_, by simp, h2⟩)
          obtain ⟨yB, xB, ey, ex, hle⟩ := (eval_ngLeq_mem_iff hI h1).1 hg1I
          have hyB : yB = Y a := by
            have := Option.some.inj (ey.symm.trans (hvarY a)); cases this; rfl
          have hxB : xB = X a := by
            have := Option.some.inj (ex.symm.trans (hvarX a)); cases this; rfl
          subst hyB hxB
          have hsubEval : (NGTerm.bitSub (.var (.x a)) (.var (.y a))).eval
              RedDom.ofBit RedDom.asBit θ = some (.bit (X a && !(Y a))) :=
            eval_bitSub_bit (hvarX a) (hvarY a) hle
          obtain ⟨b₁, b₂, b₃, e1, e2, e3, hor⟩ := (eval_ngOr_mem_iff hI h2).1 hg2I
          have hb₁ : b₁ = prevBit := by
            have := Option.some.inj (e1.symm.trans hprev); cases this; rfl
          have hb₂ : b₂ = (X a && !(Y a)) := by
            have := Option.some.inj (e2.symm.trans hsubEval); cases this; rfl
          have hb₃ : b₃ = true := by
            have := Option.some.inj (e3.symm.trans (eval_bitTerm θ true)); cases this; rfl
          subst hb₁ hb₂ hb₃
          constructor
          · intro b hb hyb
            have hba : b = a := by simpa using hb
            subst hba
            cases hXa : X b <;> simp_all
          · cases b₁
            · right; refine ⟨a, by simp, ?_⟩
              cases hXa : X a <;> cases hYa : Y a <;> simp_all
            · exact Or.inl rfl
    | cons a' rest' =>
      rw [bSsChain_cons_cons] at heval
      obtain ⟨g1, g2, h1, h2, rfl⟩ := (NGRule.list_mapM_eval_append_iff _ _ _).1 heval
      have hall1 := NGRule.list_mapM_eval_eq_some_all_mem h1
      cases he1 : (ngLeq (.var (.y a)) (.var (.x a))).eval RedDom.ofBit RedDom.asBit θ with
      | none => simp [he1] at h1
      | some ga1 =>
        cases he2 : (ngOr prev (.bitSub (.var (.x a)) (.var (.y a)))
            (.var (.ssN (j + 1)))).eval RedDom.ofBit RedDom.asBit θ with
        | none => simp [he1, he2] at h1
        | some ga2 =>
          have hga1I : ga1 ∈ I :=
            hmem ga1 (List.mem_append_left _ ((hall1 ga1).2 ⟨_, by simp, he1⟩))
          have hga2I : ga2 ∈ I :=
            hmem ga2 (List.mem_append_left _ ((hall1 ga2).2 ⟨_, by simp, he2⟩))
          obtain ⟨yB, xB, ey, ex, hle⟩ := (eval_ngLeq_mem_iff hI he1).1 hga1I
          have hyB : yB = Y a := by
            have := Option.some.inj (ey.symm.trans (hvarY a)); cases this; rfl
          have hxB : xB = X a := by
            have := Option.some.inj (ex.symm.trans (hvarX a)); cases this; rfl
          subst hyB hxB
          have hsubEval : (NGTerm.bitSub (.var (.x a)) (.var (.y a))).eval
              RedDom.ofBit RedDom.asBit θ = some (.bit (X a && !(Y a))) :=
            eval_bitSub_bit (hvarX a) (hvarY a) hle
          obtain ⟨b₁, b₂, b₃, e1, e2, e3, hor⟩ := (eval_ngOr_mem_iff hI he2).1 hga2I
          have hb₁ : b₁ = prevBit := by
            have := Option.some.inj (e1.symm.trans hprev); cases this; rfl
          have hb₂ : b₂ = (X a && !(Y a)) := by
            have := Option.some.inj (e2.symm.trans hsubEval); cases this; rfl
          subst hb₁ hb₂ hor
          have ⟨hrestLe, hrestStrict⟩ := ih e3 h2 (fun g hg ↦ hmem g (List.mem_append_right _ hg))
          constructor
          · intro b hb hyb
            rcases List.mem_cons.1 hb with rfl | hb'
            · cases hXb : X b <;> simp_all
            · exact hrestLe b hb' hyb
          · rcases hrestStrict with hprevOr | ⟨b, hb, hXb, hYb⟩
            · cases b₁
              · right; refine ⟨a, by simp, ?_⟩
                cases hXa : X a <;> cases hYa : Y a <;> simp_all
              · exact Or.inl rfl
            · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hXb, hYb⟩

/-- Soundness of `bSsAtoms`: if `B_ss(X, Y)` holds in `I` under `θ` encoding `(X, Y)`, then
`{a | Y a = true} ⊂ {a | X a = true}` (strict subset). -/
theorem bSsAtoms_sound {n : ℕ} (e : Fin n ≃ A) {P : ELP A} {Φ : Set (EpistemicLit A)}
    {I : Set (RedGroundAtom A)} (hI : HasBaseTables P Φ I)
    {X Y : A → Bool} {θ : RedVar A → RedDom A}
    (hX : ∀ a, θ (.x a) = .bit (X a)) (hY : ∀ a, θ (.y a) = .bit (Y a))
    {gs : List (RedGroundAtom A)}
    (heval : (bSsAtoms e).mapM (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gs)
    (hmem : ∀ g ∈ gs, g ∈ I) :
    {a | Y a = true} ⊂ {a | X a = true} := by
  rw [bSsAtoms_eq_chain] at heval
  have ⟨hle, hstrict⟩ := bSsChain_sound hI hX hY (prevBit := false) (eval_bitTerm θ false)
    heval hmem
  have hmemList : ∀ a : A, a ∈ (List.finRange n).map e := fun a ↦
    List.mem_map.2 ⟨e.symm a, List.mem_finRange _, e.apply_symm_apply a⟩
  refine ⟨fun a ha ↦ hle a (hmemList a) ha, fun hXY ↦ ?_⟩
  rcases hstrict with hfalse | ⟨a, _, hXa, hYa⟩
  · cases hfalse
  · have := hXY hXa
    simp [hYa] at this

/-- Completeness of `bSsAtoms` under `redWitnessSubst`: whenever
`{a | Y a = true} ⊂ {a | X a = true}`, `redWitnessSubst` satisfies every atom of `bSsAtoms`. -/
theorem bSsAtoms_complete {n : ℕ} (e : Fin n ≃ A) {P : ELP A} {Φ : Set (EpistemicLit A)}
    {Φb : EpistemicLit A → Bool} {I : Set (RedGroundAtom A)} (hI : HasBaseTables P Φ I)
    {X Y : A → Bool} (hYX : {a | Y a = true} ⊂ {a | X a = true}) :
    ∃ gs, (bSsAtoms e).mapM
        (NGAtom.eval RedDom.ofBit RedDom.asBit (redWitnessSubst e P Φb X Y)) = some gs ∧
      ∀ g ∈ gs, g ∈ I := by
  let θ := redWitnessSubst e P Φb X Y
  let fullL := (List.finRange n).map e
  have hleAll : ∀ a : A, (!Y a || X a) = true := by
    intro a
    cases hYa : Y a
    · simp
    · have hXa : X a = true := hYX.1 hYa
      simp [hXa]
  have hstrictAll : fullL.any (fun a ↦ X a && !Y a) = true := by
    have ⟨a, haX, haY⟩ : ∃ a, X a = true ∧ Y a = false := by
      by_contra hall
      push Not at hall
      apply hYX.2
      intro a haX
      cases hYa : Y a
      · exact (hall a haX hYa).elim
      · exact hYa
    refine List.any_eq_true.2
      ⟨a, List.mem_map.2 ⟨e.symm a, List.mem_finRange _, e.apply_symm_apply a⟩, ?_⟩
    simp [haX, haY]
  have horMem : ∀ b₁ b₂ : Bool, gOr b₁ b₂ (b₁ || b₂) ∈ I :=
    fun b₁ b₂ ↦ hI.gOr_mem b₁ b₂
  have hleqMem : ∀ a : A, gLeq (Y a) (X a) ∈ I :=
    fun a ↦ hI.gLeq_mem (hleAll a)
  have hvarX : ∀ a, (NGTerm.var (.x a)).eval RedDom.ofBit RedDom.asBit θ = some (.bit (X a)) :=
    fun a ↦ by simp [θ]
  have hvarY : ∀ a, (NGTerm.var (.y a)).eval RedDom.ofBit RedDom.asBit θ = some (.bit (Y a)) :=
    fun a ↦ by simp [θ]
  have haux : ∀ (l : List A) (j : ℕ) (prev : RedTerm A),
      fullL.drop j = l →
      prev.eval RedDom.ofBit RedDom.asBit θ =
        some (.bit ((fullL.take j).any fun a ↦ X a && !Y a)) →
      ∃ gs, (bSsChain j prev l).mapM (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gs ∧
        ∀ g ∈ gs, g ∈ I := by
    intro l
    induction l with
    | nil =>
      intro j prev hdrop hprev
      have htake : fullL.take j = fullL := by
        have h := List.take_append_drop j fullL
        rw [hdrop, List.append_nil] at h
        exact h
      rw [htake, hstrictAll] at hprev
      refine ⟨[gOr true false true], ?_, ?_⟩
      · have h1 := eval_ngOr_bit hprev (eval_bitTerm θ false) (eval_bitTerm θ true)
        simp [h1]
      · intro g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        subst hg
        exact horMem true false
    | cons a rest ih =>
      intro j prev hdrop hprev
      have hjlt : j < fullL.length := by
        by_contra hge
        rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)] at hdrop
        cases hdrop
      have hget : fullL[j]? = some a := by
        rw [List.getElem?_eq_getElem hjlt]
        have h0 : (fullL.drop j)[0]? = some a := by simp [hdrop]
        rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hjlt] at h0
        exact h0
      have htakeSucc :
          (fullL.take (j + 1)).any (fun b ↦ X b && !Y b) =
          ((fullL.take j).any (fun b ↦ X b && !Y b) || (X a && !Y a)) := by
        rw [List.take_add_one, hget, Option.toList_some, List.any_append]
        simp
      have hsubEval : (NGTerm.bitSub (.var (.x a)) (.var (.y a))).eval
          RedDom.ofBit RedDom.asBit θ = some (.bit (X a && !(Y a))) :=
        eval_bitSub_bit (hvarX a) (hvarY a) (hleAll a)
      have h1 := eval_ngLeq_bit (hvarY a) (hvarX a)
      cases rest with
      | nil =>
        have htakeAll : fullL.take (j + 1) = fullL := by
          have h := List.take_append_drop j fullL
          rw [hdrop] at h
          have hlen : fullL.length = j + 1 := by
            have := congrArg List.length h
            simp only [List.length_append, List.length_take, List.length_singleton] at this
            omega
          rw [← hlen, List.take_length]
        have hres : ((fullL.take j).any (fun b ↦ X b && !Y b) || (X a && !Y a)) = true := by
          rw [← htakeSucc, htakeAll, hstrictAll]
        have h2 := eval_ngOr_bit hprev hsubEval (eval_bitTerm θ true)
        refine ⟨[gLeq (Y a) (X a),
          gOr ((fullL.take j).any fun b ↦ X b && !Y b) (X a && !Y a) true], ?_, ?_⟩
        · simp [h1, h2]
        · intro g hg
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl
          · exact hleqMem a
          · rw [← hres]; exact horMem _ _
      | cons a' rest' =>
        have hnextEval : (NGTerm.var (RedVar.ssN (j + 1))).eval RedDom.ofBit RedDom.asBit θ =
            some (.bit ((fullL.take j).any (fun b ↦ X b && !Y b) || (X a && !Y a))) := by
          simp [θ, fullL, htakeSucc]
        have h2 := eval_ngOr_bit hprev hsubEval hnextEval
        have hdropSucc : fullL.drop (j + 1) = a' :: rest' := by
          rw [← List.drop_drop, hdrop]
          rfl
        have hprevSucc : (NGTerm.var (RedVar.ssN (j + 1))).eval RedDom.ofBit RedDom.asBit θ =
            some (.bit ((fullL.take (j + 1)).any fun b ↦ X b && !Y b)) := by
          simp [θ, fullL]
        obtain ⟨grest, hgrest, hgrestI⟩ := ih (j + 1) _ hdropSucc hprevSucc
        refine ⟨[gLeq (Y a) (X a),
            gOr ((fullL.take j).any fun b ↦ X b && !Y b) (X a && !Y a)
              (((fullL.take j).any fun b ↦ X b && !Y b) || (X a && !Y a))] ++ grest, ?_, ?_⟩
        · have hpair : [ngLeq (.var (.y a)) (.var (.x a)),
              ngOr prev (.bitSub (.var (.x a)) (.var (.y a))) (.var (.ssN (j + 1)))].mapM
              (NGAtom.eval RedDom.ofBit RedDom.asBit θ) =
              some [gLeq (Y a) (X a),
                gOr ((fullL.take j).any fun b ↦ X b && !Y b) (X a && !Y a)
                  (((fullL.take j).any fun b ↦ X b && !Y b) || (X a && !Y a))] := by
            simp [h1, h2]
          simpa using NGRule.list_mapM_eval_append hpair hgrest
        · intro g hg
          rcases List.mem_append.1 hg with h | h
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl
            · exact hleqMem a
            · exact horMem _ _
          · exact hgrestI g h
  rw [bSsAtoms_eq_chain]
  exact haux fullL 0 (bitTerm false) rfl (by simp)

end Semantics

/-! ### Example 5 (`\label{ex:running2}`, lines 719–733) -/

/-- Example 5: the core construct `B_sat^{r₂}(X, Y, R₂)` for rule
`r₂ : q ← not p` of Example 4 produces the exact four atoms
`or(0, Y_q, R_1), g(p, N_1), or(N_1, 1 - X_p, T_1), or(R_1, 1 - T_1, R_2)`. -/
theorem ex3_bSat_rule2 :
    bSatAtoms 1 RedVar.x RedVar.y (.var (.rAcc 1 2)) ex2Rule2 =
      [ngOr (bitTerm false) (.var (.y .q)) (.var (.rAcc 1 1)),
       ngGuess (.const (.lit (.p, true))) (.var (.nElit 1 1)),
       ngOr (.var (.nElit 1 1)) (.oneSub (.var (.x .p))) (.var (.tAux 1 1)),
       ngOr (.var (.rAcc 1 1)) (.oneSub (.var (.tAux 1 1))) (.var (.rAcc 1 2))] := by
  rw [bSatAtoms_eq_chain, ElpRule.disjuncts_eq_append]
  simp

end Papers.arxiv_2001_01089
