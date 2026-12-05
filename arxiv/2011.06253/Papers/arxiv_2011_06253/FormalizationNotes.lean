module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. N. Trahtman, "Precise estimation on the
   order of local testability of deterministic finite automaton", arXiv:2011.06253,
   https://arxiv.org/abs/2011.06253. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06253.NecessarySufficient
import Mathlib.Tactic.FinCases

/-!
# Formalization Notes: Counterexamples to Literal `SCC`-Semirestricted Inequalities

This module provides compiling, zero-`sorry` counterexamples under standard Lean axioms witnessing
the two boundary edge cases documented in `README.md` (`## Formalization Notes`) for the literal
strict-reachability definition of an `SCC`-semirestricted path in Section 2 of `arXiv:2011.06253`
(`main.tex:240-241`):

* `refute_literal_lemma_3_5_and_3_6`: a 3-state complete, reduced, 2-testable DFA possessing
  literal `SCC`-semirestricted paths (`IsLiteralSCCSemirestrictedPath`, using `p_k σ ⊁ q_k σ`) of
  arbitrary length `L` whose vertices all lie in a nontrivial `SCC` of `ΓΓ`.
* `refute_literal_lemma_4_1_and_4_3`: a 4-state complete, reduced, precisely 3-testable DFA
  satisfying `SatisfiesXYX 2`, having zero `SCC`-restricted paths, zero literal
  `SCC`-semirestricted paths (`q_k σ ≻ q₁`), and no `r`-periodic path of length `≥ 1 + r`, while
  admitting a repaired `SCC`-semirestricted path (`IsSCCSemirestrictedPath`) of length `1`.
-/

public section

namespace Papers.arxiv_2011_06253

/-! ## Counterexample 1: Refuting Literal `p_k σ ⊁ q_k σ` in Lemmas 3.5 & 3.6 -/

/-- Counterexample 1: 3-state complete, reduced, 2-testable DFA refuting the literal clause
`p_k σ ⊁ q_k σ` (`main.tex:240-241`) in Lemmas 3.5 and 3.6. -/
def literalSemirestrictedCounterexampleA : PartialDFA (Fin 3) (Fin 3) where
  step q σ :=
    match σ.val, q.val with
    | 0, 0 => some 0
    | 0, 1 => some 1
    | 0, 2 => some 1
    | 1, _ => some 2
    | 2, 0 => some 0
    | 2, 1 => some 2
    | _, _ => some 2
  start := 0
  accept := { q | q = 0 ∨ q = 1 }

private theorem cexA_evalFrom_spec (w : List (Fin 3)) (hw : w ≠ []) :
    (literalSemirestrictedCounterexampleA.evalFrom 0 w = some 0 ∧
      w.getLast hw ≠ 1 ∧ (1 : Fin 3) ∉ w) ∨
    (literalSemirestrictedCounterexampleA.evalFrom 0 w = some 1 ∧
      w.getLast hw = 0 ∧ (1 : Fin 3) ∈ w) ∨
    (literalSemirestrictedCounterexampleA.evalFrom 0 w = some 2 ∧
      (w.getLast hw = 1 ∨ (w.getLast hw = 2 ∧ (1 : Fin 3) ∈ w))) := by
  induction w using List.reverseRecOn with
  | nil => exact absurd rfl hw
  | append_singleton w' a ih =>
    by_cases hw' : w' = []
    · subst hw'
      fin_cases a <;> dsimp only
      · left
        refine ⟨by simp [literalSemirestrictedCounterexampleA, PartialDFA.evalFrom_cons],
          by simp, by simp⟩
      · right; right
        refine ⟨by simp [literalSemirestrictedCounterexampleA, PartialDFA.evalFrom_cons],
          Or.inl (by simp)⟩
      · left
        refine ⟨by simp [literalSemirestrictedCounterexampleA, PartialDFA.evalFrom_cons],
          by simp, by simp⟩
    · rw [PartialDFA.evalFrom_append]
      rcases ih hw' with ⟨he, _, hnot1⟩ | ⟨he, _, hmem1⟩ | ⟨he, hcase⟩
      · rw [he, Option.bind_some, PartialDFA.evalFrom_singleton]
        fin_cases a
        · left
          refine ⟨rfl, by simp, ?_⟩
          simp [hnot1]
        · right; right
          exact ⟨rfl, Or.inl (by simp)⟩
        · left
          refine ⟨rfl, by simp, ?_⟩
          simp [hnot1]
      · rw [he, Option.bind_some, PartialDFA.evalFrom_singleton]
        fin_cases a
        · right; left
          exact ⟨rfl, by simp, by simp [hmem1]⟩
        · right; right
          exact ⟨rfl, Or.inl (by simp)⟩
        · right; right
          exact ⟨rfl, Or.inr ⟨by simp, by simp [hmem1]⟩⟩
      · rw [he, Option.bind_some, PartialDFA.evalFrom_singleton]
        have hmem1' : (1 : Fin 3) ∈ w' := by
          rcases hcase with hlast | ⟨_, hm⟩
          · rw [← hlast]; exact List.getLast_mem hw'
          · exact hm
        fin_cases a
        · right; left
          exact ⟨rfl, by simp, by simp [hmem1']⟩
        · right; right
          exact ⟨rfl, Or.inl (by simp)⟩
        · right; right
          exact ⟨rfl, Or.inr ⟨by simp, by simp [hmem1']⟩⟩

private theorem cexA_mem_accepts_iff (w : List (Fin 3)) (hw : w ≠ []) :
    w ∈ literalSemirestrictedCounterexampleA.accepts ↔
      w.getLast hw ≠ 1 ∧ (w.getLast hw = 2 → (1 : Fin 3) ∉ w) := by
  rw [literalSemirestrictedCounterexampleA.mem_accepts_iff,
    literalSemirestrictedCounterexampleA.eval_eq_evalFrom]
  change (∃ r ∈ literalSemirestrictedCounterexampleA.accept,
    literalSemirestrictedCounterexampleA.evalFrom 0 w = some r) ↔ _
  rcases cexA_evalFrom_spec w hw with ⟨he, hne1, hnot1⟩ | ⟨he, h0, hmem1⟩ | ⟨he, hcase⟩
  · rw [he]
    constructor
    · intro _; exact ⟨hne1, fun _ => hnot1⟩
    · intro _; exact ⟨0, Or.inl rfl, rfl⟩
  · rw [he]
    constructor
    · intro _; exact ⟨by rw [h0]; decide, fun h => by rw [h0] at h; exact absurd h (by decide)⟩
    · intro _; exact ⟨1, Or.inr rfl, rfl⟩
  · rw [he]
    constructor
    · rintro ⟨r, hr, h2⟩
      have hr2 : r = 2 := Option.some.inj h2.symm
      subst hr2
      rcases hr with h | h <;> exact absurd h (by decide)
    · rintro ⟨hne1, h2⟩
      rcases hcase with h1 | ⟨hlast2, hmem1⟩
      · exact absurd h1 hne1
      · exact absurd hmem1 (h2 hlast2)

private theorem mem_iff_exists_wordFactor_two {α : Type*} {w : List α} (hw : 2 ≤ w.length)
    (x : α) : x ∈ w ↔ ∃ f ∈ wordFactors 2 w, x ∈ f := by
  constructor
  · intro hx
    rcases List.append_of_mem hx with ⟨l₁, l₂, rfl⟩
    by_cases hl₂ : l₂ = []
    · subst hl₂
      cases l₁ using List.reverseRecOn with
      | nil => simp at hw
      | append_singleton l₁' y =>
        refine ⟨[y, x], mem_wordFactors_iff.mpr ⟨rfl, ⟨l₁', [], by simp⟩⟩, by simp⟩
    · cases l₂ with
      | nil => exact absurd rfl hl₂
      | cons y l₂' =>
        refine ⟨[x, y], mem_wordFactors_iff.mpr ⟨rfl, ⟨l₁, l₂', by simp⟩⟩, by simp⟩
  · rintro ⟨f, hf, hxf⟩
    rcases (mem_wordFactors_iff.mp hf).2 with ⟨l₁, l₂, rfl⟩
    simp [hxf]

/-- **Public Refutation 1 (`## Formalization Notes`, `main.tex:240-241`)**:
`literalSemirestrictedCounterexampleA` is a complete, reduced, 2-testable finite DFA possessing
literal `SCC`-semirestricted paths `Φ_L` (`IsLiteralSCCSemirestrictedPath`, using `p_k σ ⊁ q_k σ`)
of arbitrary length `L` whose vertices all belong to a nontrivial `SCC` of `ΓΓ`. This refutes
both Lemma 3.5 and Lemma 3.6 under the literal strict-inequality phrasing `p_k σ ⊁ q_k σ`. -/
theorem refute_literal_lemma_3_5_and_3_6 :
    literalSemirestrictedCounterexampleA.IsComplete ∧
    literalSemirestrictedCounterexampleA.IsReduced ∧
    PartialDFA.IsKTestableAutomaton 2 literalSemirestrictedCounterexampleA ∧
    ∀ L : ℕ, ∃ Φ : PartialDFA.TwoTuplePath literalSemirestrictedCounterexampleA,
      Φ.IsLiteralSCCSemirestrictedPath ∧ Φ.length = L ∧ ¬ Φ.IsStronglySimplePath := by
  let A := literalSemirestrictedCounterexampleA
  have hcomp : A.IsComplete := by
    rw [A.isComplete_iff]
    intro q σ
    fin_cases q <;> fin_cases σ <;> simp [A, literalSemirestrictedCounterexampleA]
  have hred : A.IsReduced := by
    refine ⟨?_, ?_, fun h => absurd hcomp h⟩
    · intro q
      fin_cases q
      · exact ⟨[], PartialDFA.evalFrom_nil _ _⟩
      · exact ⟨[1, 0], by simp [A, literalSemirestrictedCounterexampleA, PartialDFA.evalFrom_cons]⟩
      · exact ⟨[1], by simp [A, literalSemirestrictedCounterexampleA, PartialDFA.evalFrom_cons]⟩
    · intro p q hacc
      have h0 : (0 : Fin 3) ∈ A.accept := Or.inl rfl
      have h1 : (1 : Fin 3) ∈ A.accept := Or.inr rfl
      have h2 : (2 : Fin 3) ∉ A.accept := by rintro (h | h) <;> exact absurd h (by decide)
      have hsep : ∀ (u v : Fin 3) (w : List (Fin 3)),
          A.acceptsFrom u = A.acceptsFrom v →
          (∃ r ∈ A.accept, A.evalFrom u w = some r) →
          ¬ (∃ r ∈ A.accept, A.evalFrom v w = some r) → False := by
        intro u v w huv hu hv
        have hc : w ∈ A.acceptsFrom u ↔ w ∈ A.acceptsFrom v := by rw [huv]
        exact hv ((A.mem_acceptsFrom_iff).mp (hc.mp ((A.mem_acceptsFrom_iff).mpr hu)))
      have hev0_2 : ∃ r ∈ A.accept, A.evalFrom 0 [2] = some r :=
        ⟨0, h0, by simp [A, literalSemirestrictedCounterexampleA, PartialDFA.evalFrom_cons]⟩
      have hnev1_2 : ¬ ∃ r ∈ A.accept, A.evalFrom 1 [2] = some r := by
        rintro ⟨r, hr, hr2⟩
        have hev : A.evalFrom 1 [2] = some 2 := by
          simp [A, literalSemirestrictedCounterexampleA, PartialDFA.evalFrom_cons]
        rw [hev] at hr2
        have hr_eq : r = 2 := (Option.some.inj hr2).symm
        subst hr_eq; exact h2 hr
      have hnev2_nil : ¬ ∃ r ∈ A.accept, A.evalFrom 2 [] = some r := by
        rintro ⟨r, hr, hr2⟩
        rw [PartialDFA.evalFrom_nil] at hr2
        have : r = 2 := Option.some.inj hr2.symm
        subst this; exact h2 hr
      fin_cases p <;> fin_cases q <;> dsimp only at hacc ⊢
      · exact absurd hacc fun h => hsep 0 1 [2] h hev0_2 hnev1_2
      · exact absurd hacc fun h => hsep 0 2 [] h ⟨0, h0, PartialDFA.evalFrom_nil _ _⟩ hnev2_nil
      · exact absurd hacc.symm fun h => hsep 0 1 [2] h hev0_2 hnev1_2
      · exact absurd hacc fun h => hsep 1 2 [] h ⟨1, h1, PartialDFA.evalFrom_nil _ _⟩ hnev2_nil
      · exact absurd hacc.symm fun h =>
          hsep 0 2 [] h ⟨0, h0, PartialDFA.evalFrom_nil _ _⟩ hnev2_nil
      · exact absurd hacc.symm fun h =>
          hsep 1 2 [] h ⟨1, h1, PartialDFA.evalFrom_nil _ _⟩ hnev2_nil
  have hk2 : PartialDFA.IsKTestableAutomaton 2 A := by
    rw [PartialDFA.isKTestableAutomaton_iff, isKTestableLanguage_iff]
    refine ⟨by omega, fun u v hloc => ?_⟩
    set lu := freeWordToList u
    set lv := freeWordToList v
    have hlu : lu ≠ [] := freeWordToList_ne_nil u
    have hlv : lv ≠ [] := freeWordToList_ne_nil v
    by_cases hlt : lu.length < 2
    · rw [locallyEquiv_eq_of_lt hloc hlt]
    · push Not at hlt
      have hlv2 : 2 ≤ lv.length := by
        by_contra hltv
        push Not at hltv
        have hlen_eq := congrArg List.length (locallyEquiv_eq_of_lt (locallyEquiv_symm hloc) hltv)
        omega
      rcases locallyEquiv_iff.mp hloc with ⟨_, hsuf, hfac⟩
      have hlast : lu.getLast hlu = lv.getLast hlv := by
        rw [wordSuffix_eq_drop, wordSuffix_eq_drop] at hsuf
        have hdrop : ∀ (l : List (Fin 3)) (hl : l ≠ []),
            l.drop (l.length - 1) = [l.getLast hl] := by
          intro l hl
          cases l using List.reverseRecOn with
          | nil => exact absurd rfl hl
          | append_singleton l' a => simp
        rw [hdrop lu hlu, hdrop lv hlv] at hsuf
        exact List.cons.inj hsuf |>.1
      have hmem1 : (1 : Fin 3) ∈ lu ↔ (1 : Fin 3) ∈ lv := by
        rw [mem_iff_exists_wordFactor_two hlt, mem_iff_exists_wordFactor_two hlv2, hfac]
      rw [cexA_mem_accepts_iff lu hlu, cexA_mem_accepts_iff lv hlv, hlast, hmem1]
  refine ⟨hcomp, hred, hk2, fun L => ?_⟩
  have hsr01 : A.StrictlyReaches 0 1 :=
    (A.strictlyReaches_iff).mpr
      ⟨(A.reaches_iff).mpr
        ⟨[1, 0], by simp [A, literalSemirestrictedCounterexampleA, PartialDFA.evalFrom_cons]⟩,
        by decide⟩
  have heval_rep0 : ∀ n : ℕ, A.evalFrom 0 (List.replicate n (0 : Fin 3)) = some 0 := by
    intro n; induction n with
    | zero => exact PartialDFA.evalFrom_nil _ _
    | succ n ih => rw [List.replicate_succ, PartialDFA.evalFrom_cons]; exact ih
  have heval_rep1 : ∀ n : ℕ, A.evalFrom 1 (List.replicate n (0 : Fin 3)) = some 1 := by
    intro n; induction n with
    | zero => exact PartialDFA.evalFrom_nil _ _
    | succ n ih => rw [List.replicate_succ, PartialDFA.evalFrom_cons]; exact ih
  let Φ : PartialDFA.TwoTuplePath A :=
    ⟨⟨0, 1, hsr01⟩, List.replicate L 0, fun i hi => by
      rw [List.take_replicate, Nat.min_eq_left (by simpa using hi)]
      exact ⟨0, 1, heval_rep0 i, heval_rep1 i, hsr01⟩⟩
  have hΦ_len : Φ.length = L := by rw [Φ.length_eq]; exact List.length_replicate
  have hΦ_fin : Φ.finish = ⟨0, 1, hsr01⟩ := by
    have h1 := Φ.finish_fst_eq
    have h2 := Φ.finish_snd_eq
    change A.evalFrom 0 (List.replicate L 0) = some Φ.finish.fst at h1
    change A.evalFrom 1 (List.replicate L 0) = some Φ.finish.snd at h2
    rw [heval_rep0 L] at h1
    rw [heval_rep1 L] at h2
    exact PartialDFA.TwoTupleNode.ext (Option.some.inj h1).symm (Option.some.inj h2).symm
  refine ⟨Φ, ?_, hΦ_len, ?_⟩
  · rw [PartialDFA.TwoTuplePath.isLiteralSCCSemirestrictedPath_iff]
    refine ⟨1, ?_, ?_⟩
    · rw [hΦ_fin]
      change ¬ A.OptStrictlyReaches (some 2) (some 2)
      rw [A.optStrictlyReaches_some_some, A.strictlyReaches_iff]
      intro h; exact h.2 rfl
    · rw [hΦ_fin]
      change A.OptStrictlyReaches (some 2) (some 1)
      rw [A.optStrictlyReaches_some_some, A.strictlyReaches_iff]
      exact ⟨(A.reaches_iff).mpr
        ⟨[0], by simp [A, literalSemirestrictedCounterexampleA, PartialDFA.evalFrom_cons]⟩,
        by decide⟩
  · intro hss
    have hnot0 := (PartialDFA.TwoTuplePath.isStronglySimplePath_iff).mp hss 0 (Nat.zero_le _)
    rw [Φ.nodeAt_zero] at hnot0
    apply hnot0
    rw [A.inTwoTupleSCC_iff]
    exact ⟨PartialDFA.TransitionSemigroup.ofSymbol A 0,
      (A.hasRightUnit_iff).mpr (by rw [PartialDFA.TransitionSemigroup.ofSymbol_toFun]; rfl),
      (A.hasRightUnit_iff).mpr (by rw [PartialDFA.TransitionSemigroup.ofSymbol_toFun]; rfl)⟩

/-! ## Counterexample 2: Refuting Literal `q_k σ ≻ q₁` in Lemmas 4.1, 4.2 & Theorem 4.3 -/

/-- Counterexample 2: 4-state complete, reduced, precisely 3-testable DFA refuting the literal
clause `q_k σ ≻ q₁` (`main.tex:240-241`) in Lemmas 4.1, 4.2, and Theorem 4.3. -/
def literalSemirestrictedCounterexampleB : PartialDFA (Fin 3) (Fin 4) where
  step q σ :=
    match σ.val, q.val with
    | 0, 0 => some 1
    | 0, 1 => some 3
    | 0, 2 => some 2
    | 0, _ => some 3
    | 1, 0 => some 2
    | 1, 1 => some 2
    | 1, 2 => some 2
    | 1, _ => some 3
    | _, 2 => some 2
    | _, _ => some 3
  start := 0
  accept := { q | q = 2 }

private theorem cexB_evalFrom_fix2 (w : List (Fin 3)) :
    literalSemirestrictedCounterexampleB.evalFrom 2 w = some 2 := by
  induction w with
  | nil => exact PartialDFA.evalFrom_nil _ _
  | cons a t ih =>
    rw [PartialDFA.evalFrom_cons]
    have hs : literalSemirestrictedCounterexampleB.step 2 a = some 2 := by
      fin_cases a <;> rfl
    rw [hs, Option.bind_some]; exact ih

private theorem cexB_evalFrom_fix3 (w : List (Fin 3)) :
    literalSemirestrictedCounterexampleB.evalFrom 3 w = some 3 := by
  induction w with
  | nil => exact PartialDFA.evalFrom_nil _ _
  | cons a t ih =>
    rw [PartialDFA.evalFrom_cons]
    have hs : literalSemirestrictedCounterexampleB.step 3 a = some 3 := by
      fin_cases a <;> rfl
    rw [hs, Option.bind_some]; exact ih

private theorem cexB_reaches_iff (p q : Fin 4) :
    literalSemirestrictedCounterexampleB.Reaches p q → p ≤ q := by
  rw [literalSemirestrictedCounterexampleB.reaches_iff]
  rintro ⟨w, hw⟩
  induction w generalizing p with
  | nil =>
    simp only [PartialDFA.evalFrom_nil, Option.some.injEq] at hw
    rw [hw]
  | cons a t ih =>
    rw [PartialDFA.evalFrom_cons] at hw
    cases hs : literalSemirestrictedCounterexampleB.step p a with
    | none => rw [hs, Option.bind_none] at hw; cases hw
    | some p' =>
      rw [hs, Option.bind_some] at hw
      have hle : p ≤ p' := by
        fin_cases p <;> fin_cases a <;>
          simp only [literalSemirestrictedCounterexampleB, Option.some.injEq] at hs <;>
          subst hs <;> decide
      exact le_trans hle (ih p' hw)

private theorem cexB_evalFrom_len_ge_two (q : Fin 4) (w : List (Fin 3)) (hw : 2 ≤ w.length) :
    literalSemirestrictedCounterexampleB.evalFrom q w = some 2 ∨
    literalSemirestrictedCounterexampleB.evalFrom q w = some 3 := by
  cases w with
  | nil => simp at hw
  | cons a t =>
    cases t with
    | nil => simp at hw
    | cons b t' =>
      have h2step : literalSemirestrictedCounterexampleB.evalFrom q [a, b] = some 2 ∨
          literalSemirestrictedCounterexampleB.evalFrom q [a, b] = some 3 := by
        fin_cases q <;> fin_cases a <;> fin_cases b <;>
          simp [literalSemirestrictedCounterexampleB, PartialDFA.evalFrom_cons]
      have hsplit : a :: b :: t' = [a, b] ++ t' := rfl
      rw [hsplit, PartialDFA.evalFrom_append]
      rcases h2step with h | h
      · left; rw [h, Option.bind_some, cexB_evalFrom_fix2]
      · right; rw [h, Option.bind_some, cexB_evalFrom_fix3]

private theorem cexB_mem_accepts_iff (w : List (Fin 3)) :
    w ∈ literalSemirestrictedCounterexampleB.accepts ↔
      w.take 2 = [0, 1] ∨ w.take 1 = [1] := by
  rw [literalSemirestrictedCounterexampleB.mem_accepts_iff,
    literalSemirestrictedCounterexampleB.eval_eq_evalFrom]
  change (∃ r ∈ literalSemirestrictedCounterexampleB.accept,
    literalSemirestrictedCounterexampleB.evalFrom 0 w = some r) ↔ _
  have hacc_eq : ∀ r : Fin 4, r ∈ literalSemirestrictedCounterexampleB.accept → r = 2 :=
    fun _ h => h
  cases w with
  | nil =>
    rw [PartialDFA.evalFrom_nil]
    constructor
    · rintro ⟨r, hr, h0⟩
      exact absurd ((Option.some.inj h0).trans (hacc_eq r hr)) (by decide)
    · rintro (h | h) <;> simp at h
  | cons a t =>
    fin_cases a <;> dsimp only
    · change (∃ r ∈ literalSemirestrictedCounterexampleB.accept,
          literalSemirestrictedCounterexampleB.evalFrom 0 (0 :: t) = some r) ↔
        List.take 2 (0 :: t) = [0, 1] ∨ List.take 1 (0 :: t) = [1]
      cases t with
      | nil =>
        have hev : literalSemirestrictedCounterexampleB.evalFrom 0 [0] = some 1 := by
          simp [literalSemirestrictedCounterexampleB, PartialDFA.evalFrom_cons]
        rw [hev]
        constructor
        · rintro ⟨r, hr, h1⟩
          exact absurd ((Option.some.inj h1).trans (hacc_eq r hr)) (by decide)
        · rintro (h | h) <;> simp at h
      | cons b t' =>
        fin_cases b <;> dsimp only
        · change (∃ r ∈ literalSemirestrictedCounterexampleB.accept,
              literalSemirestrictedCounterexampleB.evalFrom 0 (0 :: 0 :: t') = some r) ↔
            List.take 2 (0 :: 0 :: t') = [0, 1] ∨ List.take 1 (0 :: 0 :: t') = [1]
          have hev : literalSemirestrictedCounterexampleB.evalFrom 0 (0 :: 0 :: t') = some 3 := by
            rw [PartialDFA.evalFrom_cons]
            change literalSemirestrictedCounterexampleB.evalFrom 1 (0 :: t') = some 3
            rw [PartialDFA.evalFrom_cons]
            exact cexB_evalFrom_fix3 t'
          rw [hev]
          constructor
          · rintro ⟨r, hr, h3⟩
            exact absurd ((Option.some.inj h3).trans (hacc_eq r hr)) (by decide)
          · rintro (h | h) <;> simp at h
        · change (∃ r ∈ literalSemirestrictedCounterexampleB.accept,
              literalSemirestrictedCounterexampleB.evalFrom 0 (0 :: 1 :: t') = some r) ↔
            List.take 2 (0 :: 1 :: t') = [0, 1] ∨ List.take 1 (0 :: 1 :: t') = [1]
          have hev : literalSemirestrictedCounterexampleB.evalFrom 0 (0 :: 1 :: t') = some 2 := by
            rw [PartialDFA.evalFrom_cons]
            change literalSemirestrictedCounterexampleB.evalFrom 1 (1 :: t') = some 2
            rw [PartialDFA.evalFrom_cons]
            exact cexB_evalFrom_fix2 t'
          rw [hev]
          constructor
          · intro _; left; rfl
          · intro _; exact ⟨2, rfl, rfl⟩
        · change (∃ r ∈ literalSemirestrictedCounterexampleB.accept,
              literalSemirestrictedCounterexampleB.evalFrom 0 (0 :: 2 :: t') = some r) ↔
            List.take 2 (0 :: 2 :: t') = [0, 1] ∨ List.take 1 (0 :: 2 :: t') = [1]
          have hev : literalSemirestrictedCounterexampleB.evalFrom 0 (0 :: 2 :: t') = some 3 := by
            rw [PartialDFA.evalFrom_cons]
            change literalSemirestrictedCounterexampleB.evalFrom 1 (2 :: t') = some 3
            rw [PartialDFA.evalFrom_cons]
            exact cexB_evalFrom_fix3 t'
          rw [hev]
          constructor
          · rintro ⟨r, hr, h3⟩
            exact absurd ((Option.some.inj h3).trans (hacc_eq r hr)) (by decide)
          · rintro (h | h) <;> simp at h
    · change (∃ r ∈ literalSemirestrictedCounterexampleB.accept,
          literalSemirestrictedCounterexampleB.evalFrom 0 (1 :: t) = some r) ↔
        List.take 2 (1 :: t) = [0, 1] ∨ List.take 1 (1 :: t) = [1]
      have hev : literalSemirestrictedCounterexampleB.evalFrom 0 (1 :: t) = some 2 := by
        rw [PartialDFA.evalFrom_cons]
        exact cexB_evalFrom_fix2 t
      rw [hev]
      constructor
      · intro _; right; rfl
      · intro _; exact ⟨2, rfl, rfl⟩
    · change (∃ r ∈ literalSemirestrictedCounterexampleB.accept,
          literalSemirestrictedCounterexampleB.evalFrom 0 (2 :: t) = some r) ↔
        List.take 2 (2 :: t) = [0, 1] ∨ List.take 1 (2 :: t) = [1]
      have hev : literalSemirestrictedCounterexampleB.evalFrom 0 (2 :: t) = some 3 := by
        rw [PartialDFA.evalFrom_cons]
        exact cexB_evalFrom_fix3 t
      rw [hev]
      constructor
      · rintro ⟨r, hr, h3⟩
        exact absurd ((Option.some.inj h3).trans (hacc_eq r hr)) (by decide)
      · rintro (h | h) <;> simp at h

/-- **Public Refutation 2 (`## Formalization Notes`, `main.tex:240-241`)**:
`literalSemirestrictedCounterexampleB` is a complete, reduced, precisely 3-testable finite DFA
whose transition semigroup satisfies `SatisfiesXYX 2`, `SatisfiesAlphaAll 2`, has zero
`SCC`-restricted paths, zero literal `SCC`-semirestricted paths (`q_k σ ≻ q₁`), and no
`r`-periodic path of length `≥ 1 + r`, yet is NOT 2-testable (`¬ SatisfiesBeta 2`). Under the
sharp repair (`IsSCCSemirestrictedPath`), `(0, 2) --a--> (1, 2)` is an `SCC`-semirestricted path
of length `1`, matching exact 3-testability (`1 + 2 = 3`). -/
theorem refute_literal_lemma_4_1_and_4_3 :
    literalSemirestrictedCounterexampleB.IsComplete ∧
    literalSemirestrictedCounterexampleB.IsReduced ∧
    PartialDFA.IsPreciselyKTestable 3 literalSemirestrictedCounterexampleB ∧
    SatisfiesXYX 2 (PartialDFA.TransitionSemigroup literalSemirestrictedCounterexampleB) ∧
    (∀ Φ : PartialDFA.TwoTuplePath literalSemirestrictedCounterexampleB,
      ¬ Φ.IsSCCRestrictedPath) ∧
    (∀ Φ : PartialDFA.TwoTuplePath literalSemirestrictedCounterexampleB,
      ¬ Φ.IsLiteralSCCSemirestrictedPath) ∧
    (∀ (r : ℕ) (Φ : PartialDFA.TwoTuplePath literalSemirestrictedCounterexampleB),
      1 ≤ r → Φ.IsRPeriodicPath r → Φ.length < 1 + r) ∧
    (∃ Φ : PartialDFA.TwoTuplePath literalSemirestrictedCounterexampleB,
      Φ.IsSCCSemirestrictedPath ∧ Φ.length = 1) := by
  let B := literalSemirestrictedCounterexampleB
  have hcomp : B.IsComplete := by
    rw [B.isComplete_iff]
    intro q σ
    fin_cases q <;> fin_cases σ <;> simp [B, literalSemirestrictedCounterexampleB]
  have hred : B.IsReduced := by
    refine ⟨?_, ?_, fun h => absurd hcomp h⟩
    · intro q
      fin_cases q
      · exact ⟨[], PartialDFA.evalFrom_nil _ _⟩
      · exact ⟨[0], by simp [B, literalSemirestrictedCounterexampleB, PartialDFA.evalFrom_cons]⟩
      · exact ⟨[1], by simp [B, literalSemirestrictedCounterexampleB, PartialDFA.evalFrom_cons]⟩
      · exact ⟨[2], by simp [B, literalSemirestrictedCounterexampleB, PartialDFA.evalFrom_cons]⟩
    · intro p q hacc
      have hacc2 : (2 : Fin 4) ∈ B.accept := rfl
      have hacc_ne : ∀ r : Fin 4, r ∈ B.accept → r = 2 := fun _ h => h
      have hsep : ∀ (u v : Fin 4) (w : List (Fin 3)),
          B.acceptsFrom u = B.acceptsFrom v →
          (∃ r ∈ B.accept, B.evalFrom u w = some r) →
          ¬ (∃ r ∈ B.accept, B.evalFrom v w = some r) → False := by
        intro u v w huv hu hv
        have hc : w ∈ B.acceptsFrom u ↔ w ∈ B.acceptsFrom v := by rw [huv]
        exact hv ((B.mem_acceptsFrom_iff).mp (hc.mp ((B.mem_acceptsFrom_iff).mpr hu)))
      have hev0_01 : ∃ r ∈ B.accept, B.evalFrom 0 [0, 1] = some r :=
        ⟨2, hacc2, by simp [B, literalSemirestrictedCounterexampleB, PartialDFA.evalFrom_cons]⟩
      have hnev1_01 : ¬ ∃ r ∈ B.accept, B.evalFrom 1 [0, 1] = some r := by
        rintro ⟨r, hr, hr3⟩
        simp [B, literalSemirestrictedCounterexampleB, PartialDFA.evalFrom_cons] at hr3
        exact absurd (hr3.trans (hacc_ne r hr)) (by decide)
      have hev0_1 : ∃ r ∈ B.accept, B.evalFrom 0 [1] = some r :=
        ⟨2, hacc2, by simp [B, literalSemirestrictedCounterexampleB, PartialDFA.evalFrom_cons]⟩
      have hev1_1 : ∃ r ∈ B.accept, B.evalFrom 1 [1] = some r :=
        ⟨2, hacc2, by simp [B, literalSemirestrictedCounterexampleB, PartialDFA.evalFrom_cons]⟩
      have hnev3_1 : ¬ ∃ r ∈ B.accept, B.evalFrom 3 [1] = some r := by
        rintro ⟨r, hr, hr3⟩
        simp [B, literalSemirestrictedCounterexampleB, PartialDFA.evalFrom_cons] at hr3
        exact absurd (hr3.trans (hacc_ne r hr)) (by decide)
      have hnev_nil : ∀ s : Fin 4, s ≠ 2 → ¬ ∃ r ∈ B.accept, B.evalFrom s [] = some r := by
        intro s hs
        rintro ⟨r, hr, hrs⟩
        rw [PartialDFA.evalFrom_nil] at hrs
        exact hs ((Option.some.inj hrs).trans (hacc_ne r hr))
      have hev2_nil : ∃ r ∈ B.accept, B.evalFrom 2 [] = some r :=
        ⟨2, hacc2, PartialDFA.evalFrom_nil _ _⟩
      fin_cases p <;> fin_cases q <;> dsimp only at hacc ⊢
      · exact absurd hacc fun h => hsep 0 1 [0, 1] h hev0_01 hnev1_01
      · exact absurd hacc.symm fun h => hsep 2 0 [] h hev2_nil (hnev_nil 0 (by decide))
      · exact absurd hacc fun h => hsep 0 3 [1] h hev0_1 hnev3_1
      · exact absurd hacc.symm fun h => hsep 0 1 [0, 1] h hev0_01 hnev1_01
      · exact absurd hacc.symm fun h => hsep 2 1 [] h hev2_nil (hnev_nil 1 (by decide))
      · exact absurd hacc fun h => hsep 1 3 [1] h hev1_1 hnev3_1
      · exact absurd hacc fun h => hsep 2 0 [] h hev2_nil (hnev_nil 0 (by decide))
      · exact absurd hacc fun h => hsep 2 1 [] h hev2_nil (hnev_nil 1 (by decide))
      · exact absurd hacc fun h => hsep 2 3 [] h hev2_nil (hnev_nil 3 (by decide))
      · exact absurd hacc.symm fun h => hsep 0 3 [1] h hev0_1 hnev3_1
      · exact absurd hacc.symm fun h => hsep 1 3 [1] h hev1_1 hnev3_1
      · exact absurd hacc.symm fun h => hsep 2 3 [] h hev2_nil (hnev_nil 3 (by decide))
  have hk3 : PartialDFA.IsKTestableAutomaton 3 B := by
    rw [PartialDFA.isKTestableAutomaton_iff, isKTestableLanguage_iff]
    refine ⟨by omega, fun u v hloc => ?_⟩
    have hpref : (freeWordToList u).take 2 = (freeWordToList v).take 2 := by
      have := (locallyEquiv_iff.mp hloc).1
      simpa [wordPrefix_eq_take] using this
    have hpref1 : (freeWordToList u).take 1 = (freeWordToList v).take 1 := by
      have := congrArg (List.take 1) hpref
      simpa [List.take_take] using this
    rw [cexB_mem_accepts_iff, cexB_mem_accepts_iff, hpref, hpref1]
  have hnot2 : ¬ PartialDFA.IsKTestableAutomaton 2 B := by
    intro h2
    rw [PartialDFA.isKTestableAutomaton_iff, isKTestableLanguage_iff] at h2
    let u := freeWordOfList ([0, 1, 0, 2, 0] : List (Fin 3)) (by simp)
    let v := freeWordOfList ([0, 2, 0, 1, 0] : List (Fin 3)) (by simp)
    have hloc : LocallyEquiv 2 (freeWordToList u) (freeWordToList v) := by
      rw [locallyEquiv_iff]
      refine ⟨by simp [u, v, wordPrefix_eq_take], by simp [u, v, wordSuffix_eq_drop], ?_⟩
      ext f
      simp only [u, v, freeWordToList_ofList, mem_wordFactors_iff]
      constructor <;> rintro ⟨hflen, l₁, l₂, heq⟩
      · rcases List.length_eq_two.mp hflen with ⟨a, b, rfl⟩
        have hmem : [a, b] = [0, 1] ∨ [a, b] = [1, 0] ∨ [a, b] = [0, 2] ∨ [a, b] = [2, 0] := by
          cases l₁ with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
            rcases heq with ⟨rfl, rfl, _⟩; exact Or.inl rfl
          | cons c₁ l₁ =>
            cases l₁ with
            | nil =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
              rcases heq with ⟨_, rfl, rfl, _⟩; exact Or.inr (Or.inl rfl)
            | cons c₂ l₁ =>
              cases l₁ with
              | nil =>
                simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
                rcases heq with ⟨_, _, rfl, rfl, _⟩
                exact Or.inr (Or.inr (Or.inl rfl))
              | cons c₃ l₁ =>
                cases l₁ with
                | nil =>
                  simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
                  rcases heq with ⟨_, _, _, rfl, rfl, _⟩
                  exact Or.inr (Or.inr (Or.inr rfl))
                | cons c₄ l₁ =>
                  have := congrArg List.length heq; simp at this; omega
        refine ⟨rfl, ?_⟩
        rcases hmem with h | h | h | h <;> rw [h]
        · exact ⟨[0, 2], [0], rfl⟩
        · exact ⟨[0, 2, 0], [], rfl⟩
        · exact ⟨[], [0, 1, 0], rfl⟩
        · exact ⟨[0], [1, 0], rfl⟩
      · rcases List.length_eq_two.mp hflen with ⟨a, b, rfl⟩
        have hmem : [a, b] = [0, 2] ∨ [a, b] = [2, 0] ∨ [a, b] = [0, 1] ∨ [a, b] = [1, 0] := by
          cases l₁ with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
            rcases heq with ⟨rfl, rfl, _⟩; exact Or.inl rfl
          | cons c₁ l₁ =>
            cases l₁ with
            | nil =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
              rcases heq with ⟨_, rfl, rfl, _⟩; exact Or.inr (Or.inl rfl)
            | cons c₂ l₁ =>
              cases l₁ with
              | nil =>
                simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
                rcases heq with ⟨_, _, rfl, rfl, _⟩
                exact Or.inr (Or.inr (Or.inl rfl))
              | cons c₃ l₁ =>
                cases l₁ with
                | nil =>
                  simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
                  rcases heq with ⟨_, _, _, rfl, rfl, _⟩
                  exact Or.inr (Or.inr (Or.inr rfl))
                | cons c₄ l₁ =>
                  have := congrArg List.length heq; simp at this; omega
        refine ⟨rfl, ?_⟩
        rcases hmem with h | h | h | h <;> rw [h]
        · exact ⟨[0, 1], [0], rfl⟩
        · exact ⟨[0, 1, 0], [], rfl⟩
        · exact ⟨[], [0, 2, 0], rfl⟩
        · exact ⟨[0], [2, 0], rfl⟩
    have heqv := h2.2 u v hloc
    rw [cexB_mem_accepts_iff, cexB_mem_accepts_iff] at heqv
    have hu_in : (freeWordToList u).take 2 = [0, 1] ∨ (freeWordToList u).take 1 = [1] :=
      Or.inl (by simp [u])
    have hv_in := heqv.mp hu_in
    simp [v] at hv_in
  have hprec3 : PartialDFA.IsPreciselyKTestable 3 B :=
    (PartialDFA.isPreciselyKTestable_iff_of_ge_two (by omega) B).mpr ⟨hk3, hnot2⟩
  have hfix : ∀ (s : PartialDFA.TransitionSemigroup B),
      s.toFun 2 = some 2 ∧ s.toFun 3 = some 3 := by
    intro s
    rw [← evalFrom_semigpWord, ← evalFrom_semigpWord]
    exact ⟨cexB_evalFrom_fix2 _, cexB_evalFrom_fix3 _⟩
  have hxyx2 : SatisfiesXYX 2 (PartialDFA.TransitionSemigroup B) := by
    rw [satisfiesXYX_add_two_iff]
    intro x _ y
    apply PartialDFA.TransitionSemigroup.ext
    funext q
    have hlen2 : 2 ≤ (semigpWord x ++ semigpWord y).length := by
      have h1 : 1 ≤ (semigpWord x).length := List.length_pos_of_ne_nil (semigpWord_ne_nil x)
      have h2 : 1 ≤ (semigpWord y).length := List.length_pos_of_ne_nil (semigpWord_ne_nil y)
      simp only [List.length_append]; omega
    have hxy : (x * y).toFun q = some 2 ∨ (x * y).toFun q = some 3 := by
      have heq : (x * y).toFun q = B.evalFrom q (semigpWord x ++ semigpWord y) := by
        rw [B.evalFrom_append, evalFrom_semigpWord, PartialDFA.TransitionSemigroup.mul_toFun]
        simp only [evalFrom_semigpWord]
      rw [heq]
      exact cexB_evalFrom_len_ge_two q _ hlen2
    have h1 : (x * y * x).toFun q = ((x * y).toFun q).bind x.toFun :=
      PartialDFA.TransitionSemigroup.mul_toFun (x * y) x q
    have h2 : (x * y * x * y * x).toFun q =
        ((((x * y).toFun q).bind (x * y).toFun).bind x.toFun) := by
      have heq : x * y * x * y * x = (x * y) * (x * y) * x := by simp [mul_assoc]
      rw [heq, PartialDFA.TransitionSemigroup.mul_toFun, PartialDFA.TransitionSemigroup.mul_toFun]
    rw [h1, h2]
    rcases hxy with h | h
    · rw [h, Option.bind_some, Option.bind_some, (hfix (x * y)).1, Option.bind_some]
    · rw [h, Option.bind_some, Option.bind_some, (hfix (x * y)).2, Option.bind_some]
  have hno_res : ∀ Φ : PartialDFA.TwoTuplePath B, ¬ Φ.IsSCCRestrictedPath := by
    intro Φ hres
    have h0 := (PartialDFA.TwoTuplePath.isSCCRestrictedPath_iff).mp hres 0 (Nat.zero_le _)
    rw [Φ.nodeAt_zero] at h0
    have h1 := cexB_reaches_iff _ _ ((B.sameSCC_iff).mp h0.2).1
    have h2 := cexB_reaches_iff _ _ ((B.sameSCC_iff).mp h0.2).2
    exact ((B.strictlyReaches_iff).mp Φ.start.reaches).2 (le_antisymm h1 h2)
  have hno_lit : ∀ Φ : PartialDFA.TwoTuplePath B, ¬ Φ.IsLiteralSCCSemirestrictedPath := by
    intro Φ hlit
    rcases (PartialDFA.TwoTuplePath.isLiteralSCCSemirestrictedPath_iff).mp hlit with ⟨σ, _, hback⟩
    rw [B.optStrictlyReaches_iff] at hback
    obtain ⟨q', _, hstep, hq1, hsr⟩ := hback
    cases hq1
    have hle1 : Φ.start.snd ≤ q' :=
      cexB_reaches_iff _ _
        (B.reaches_trans ((B.reaches_iff).mpr ⟨Φ.word, Φ.finish_snd_eq⟩) (B.reaches_of_step hstep))
    have hle2 : q' ≤ Φ.start.snd := cexB_reaches_iff _ _ ((B.strictlyReaches_iff).mp hsr).1
    exact ((B.strictlyReaches_iff).mp hsr).2 (le_antisymm hle2 hle1)
  have hno_per : ∀ (r : ℕ) (Φ : PartialDFA.TwoTuplePath B),
      1 ≤ r → Φ.IsRPeriodicPath r → Φ.length < 1 + r := by
    intro r Φ hr hper
    by_contra hge
    push Not at hge
    have hlen' : 1 + r ≤ Φ.length := hge
    let Φ' := Φ.take (1 + r) hlen'
    have hnotα := lemma_3_3 (k := 2) (by omega) Φ' (hper.take hlen') (by simp [Φ'])
    apply hnotα
    rw [satisfiesAlpha_iff]
    intro xs hxs hlen
    by_cases hr1 : r = 1
    · subst hr1
      simp only [Nat.div_one, Nat.mod_one, List.take_zero, mulList_nil]
      apply PartialDFA.TransitionSemigroup.ext
      funext q
      let W := listProd xs hxs
      have h2 : (W * W).toFun q = some 2 ∨ (W * W).toFun q = some 3 := by
        have hlen2 : 2 ≤ (semigpWord W ++ semigpWord W).length := by
          have := List.length_pos_of_ne_nil (semigpWord_ne_nil W)
          simp only [List.length_append]; omega
        have heq : (W * W).toFun q = B.evalFrom q (semigpWord W ++ semigpWord W) := by
          rw [B.evalFrom_append, evalFrom_semigpWord, PartialDFA.TransitionSemigroup.mul_toFun]
          simp only [evalFrom_semigpWord]
        rw [heq]
        exact cexB_evalFrom_len_ge_two q _ hlen2
      have hpow1 : powSucc W 1 = W * W := by rw [powSucc_succ, powSucc_zero]
      have hpow2 : powSucc W 2 = (W * W) * W := by rw [powSucc_succ, hpow1]
      rw [hpow1, hpow2]
      conv_rhs => rw [PartialDFA.TransitionSemigroup.mul_toFun]
      rcases h2 with h | h
      · rw [h, Option.bind_some, (hfix W).1]
      · rw [h, Option.bind_some, (hfix W).2]
    · have hr2 : 2 ≤ r := by omega
      have hdiv0 : (2 - 1) / r = 0 := Nat.div_eq_of_lt hr2
      have hmod1 : (2 - 1) % r = 1 := Nat.mod_eq_of_lt hr2
      rw [hdiv0, hmod1]
      apply PartialDFA.TransitionSemigroup.ext
      funext q
      let W := listProd xs hxs
      have hW_len2 : 2 ≤ (xs.map semigpWord).flatten.length := by
        have := length_flatten_semigpWord xs; omega
      have hW2 : W.toFun q = some 2 ∨ W.toFun q = some 3 := by
        rw [← evalFrom_listProd_semigpWord xs hxs q]
        exact cexB_evalFrom_len_ge_two q _ hW_len2
      have htake1 : xs.take 1 ≠ [] := by
        cases xs with
        | nil => exact absurd rfl hxs
        | cons a t => simp
      rw [powSucc_zero, powSucc_succ, powSucc_zero,
        mulList_eq_mul_listProd _ _ htake1, mulList_eq_mul_listProd _ _ htake1,
        PartialDFA.TransitionSemigroup.mul_toFun, PartialDFA.TransitionSemigroup.mul_toFun,
        PartialDFA.TransitionSemigroup.mul_toFun]
      change ((W.toFun q).bind (listProd (xs.take 1) htake1).toFun) =
        (((W.toFun q).bind W.toFun).bind (listProd (xs.take 1) htake1).toFun)
      rcases hW2 with h | h
      · rw [h, Option.bind_some, Option.bind_some, (hfix W).1, Option.bind_some]
      · rw [h, Option.bind_some, Option.bind_some, (hfix W).2, Option.bind_some]
  have hrep_ex : ∃ Φ : PartialDFA.TwoTuplePath B, Φ.IsSCCSemirestrictedPath ∧ Φ.length = 1 := by
    have hsr02 : B.StrictlyReaches 0 2 :=
      (B.strictlyReaches_iff).mpr
        ⟨(B.reaches_iff).mpr
          ⟨[1], by simp [B, literalSemirestrictedCounterexampleB, PartialDFA.evalFrom_cons]⟩,
          by decide⟩
    have hsr12 : B.StrictlyReaches 1 2 :=
      (B.strictlyReaches_iff).mpr
        ⟨(B.reaches_iff).mpr
          ⟨[1], by simp [B, literalSemirestrictedCounterexampleB, PartialDFA.evalFrom_cons]⟩,
          by decide⟩
    let Φ : PartialDFA.TwoTuplePath B :=
      ⟨⟨0, 2, hsr02⟩, [0], fun i hi => by
        cases i with
        | zero => exact ⟨0, 2, PartialDFA.evalFrom_nil _ _, PartialDFA.evalFrom_nil _ _, hsr02⟩
        | succ i =>
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          exact ⟨1, 2,
            by simp [B, literalSemirestrictedCounterexampleB, PartialDFA.evalFrom_cons],
            by simp [B, literalSemirestrictedCounterexampleB, PartialDFA.evalFrom_cons], hsr12⟩⟩
    have hΦ_fin : Φ.finish = ⟨1, 2, hsr12⟩ := by
      have h1 := Φ.finish_fst_eq
      have h2 := Φ.finish_snd_eq
      change B.evalFrom 0 [0] = some Φ.finish.fst at h1
      change B.evalFrom 2 [0] = some Φ.finish.snd at h2
      simp [B, literalSemirestrictedCounterexampleB, PartialDFA.evalFrom_cons] at h1 h2
      exact PartialDFA.TwoTupleNode.ext h1.symm h2.symm
    refine ⟨Φ, ?_, by rw [Φ.length_eq]; rfl⟩
    rw [PartialDFA.TwoTuplePath.isSCCSemirestrictedPath_iff]
    refine ⟨2, ?_, ?_⟩
    · rw [hΦ_fin]
      change ¬ B.OptReaches (some 3) (some 2)
      rw [B.optReaches_some_some]
      intro hreach
      have := cexB_reaches_iff 3 2 hreach
      exact absurd this (by decide)
    · rw [hΦ_fin]
      change B.OptReaches (some 2) (some 2)
      rw [B.optReaches_some_some]
      exact B.reaches_refl 2
  exact ⟨hcomp, hred, hprec3, hxyx2, hno_res, hno_lit, hno_per, hrep_ex⟩

end Papers.arxiv_2011_06253
