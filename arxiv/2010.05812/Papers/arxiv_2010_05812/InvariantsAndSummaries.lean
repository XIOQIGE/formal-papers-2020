module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gidon Ernst, "A Complete Approach to Loop
   Verification with Invariants and Summaries", arXiv:2010.05812,
   https://arxiv.org/abs/2010.05812. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2010_05812.Semantics

/-!
# Loop Invariants and Loop Summaries: Soundness and Completeness

This module formalizes Sections 3.2 and 3.3 (`sec:invariants`, `sec:summaries`,
`main.tex:730-898`) of Gidon Ernst, "A Complete Approach to Loop Verification with Invariants and
Summaries" (`arXiv:2010.05812`).

## Main definitions

- `Papers.arxiv_2010_05812.IsInvariant`: inductive loop invariant wrt. precondition `P`
  (Definition `def:inv`, `main.tex:735-743`).
- `Papers.arxiv_2010_05812.IsSafeInvariant`: safe loop invariant ruling out body errors
  (Definition `def:inv`, `main.tex:744-748`).
- `Papers.arxiv_2010_05812.IsCorrectInvariant`: correct loop invariant establishing `Q` on
  regular and `break` exits (Definition `def:inv`, `main.tex:750-757`).
- `Papers.arxiv_2010_05812.IsSummary`: loop summary relation `R : S → S → Prop`
  (Definition `def:sm`, `main.tex:822-832`).
- `Papers.arxiv_2010_05812.IsCorrectSummary`: correct loop summary wrt. `P` and `Q`
  (Definition `def:sm`, `main.tex:833-841`).
- `Papers.arxiv_2010_05812.strongestInvariant`: strongest reachable-state invariant
  `fun s ↦ ∃ s₀, P s₀ ∧ LoopReach t B s₀ s`.
- `Papers.arxiv_2010_05812.strongestSummary`: strongest terminating loop summary
  `fun s s_n ↦ LoopSem t B s (.ok s_n)`.
- `Papers.arxiv_2010_05812.PaperIStar` and `Papers.arxiv_2010_05812.PaperRStar`:
  literal relations printed in the proof sketches of `thm:c` (`main.tex:788-793`) and `thm:cc`
  (`main.tex:879-884`), paired with counterexamples showing why the repaired least fixpoints
  `LoopReach` and `strongestSummary` are required in the proofs.

## Main results

- `Papers.arxiv_2010_05812.soundness_invariants`: Soundness of Loop Invariants
  (Theorem `thm:inv`, `main.tex:768-778`).
- `Papers.arxiv_2010_05812.completeness_invariants`: Completeness of Loop Invariants
  (Theorem `thm:c`, `main.tex:780-794`).
- `Papers.arxiv_2010_05812.soundness_summaries`: Soundness of Loop Summaries
  (Theorem `thm:sm`, `main.tex:850-860`).
- `Papers.arxiv_2010_05812.completeness_summaries`: Completeness of Loop Summaries
  (generalizing Theorem `thm:cc`, `main.tex:870-894`, by dropping the unused safe-invariant
  assumption).
- `Papers.arxiv_2010_05812.paperIStar_not_invariant` and
  `Papers.arxiv_2010_05812.paperRStar_not_summary`: compiling witnesses documenting the
  base/break-clause typos in the TeX proof sketches of `thm:c` and `thm:cc`.
-/

public section

namespace Papers.arxiv_2010_05812

universe u

section Invariants

variable {S : Type u}

/-- An inductive loop invariant `I` for loop `W(t, B)` with respect to precondition `P`
(Definition `def:inv`, `main.tex:735-743`). -/
structure IsInvariant (t : S → Prop) (B : S → Outcome S → Prop) (P I : S → Prop) : Prop where
  /-- Initialization: `P(s₀) → I(s₀)`. -/
  init : ∀ s₀, P s₀ → I s₀
  /-- Inductive preservation over regular iterations: `I(s) ∧ t(s) ∧ B(s, ok s') → I(s')`. -/
  step : ∀ s s', I s → t s → B s (.ok s') → I s'

/-- A safe loop invariant `I` prevents runtime errors in the loop body
(Definition `def:inv`, `main.tex:744-748`). -/
structure IsSafeInvariant (t : S → Prop) (B : S → Outcome S → Prop) (P I : S → Prop) : Prop
    extends IsInvariant t B P I where
  /-- Body safety: `I(s) ∧ t(s) ∧ B(s, err) → False`. -/
  safe : ∀ s, I s → t s → B s .err → False

/-- A correct loop invariant `I` is a safe invariant that additionally entails postcondition `Q`
both upon early `break` exit and upon regular loop termination
(Definition `def:inv`, `main.tex:750-757`). -/
structure IsCorrectInvariant (t : S → Prop) (B : S → Outcome S → Prop) (P Q I : S → Prop) : Prop
    extends IsSafeInvariant t B P I where
  /-- Early exit postcondition: `I(s) ∧ t(s) ∧ B(s, brk s_n) → Q(s_n)`. -/
  brk_post : ∀ s s_n, I s → t s → B s (.brk s_n) → Q s_n
  /-- Regular exit postcondition: `I(s_n) ∧ ¬ t(s_n) → Q(s_n)`. -/
  exit_post : ∀ s_n, I s_n → ¬ t s_n → Q s_n

/-- Auxiliary induction lemma for Theorem `thm:inv` (`main.tex:775`): any loop execution from a
state satisfying a correct invariant `I` produces an outcome satisfying `Q`. -/
theorem loopSem_holds_of_correctInvariant {t : S → Prop} {B : S → Outcome S → Prop}
    {P Q I : S → Prop} (hI : IsCorrectInvariant t B P Q I) {s : S} {o : Outcome S}
    (hs : I s) (hW : LoopSem t B s o) : o.holds Q := by
  induction hW with
  | exit hnt => exact Outcome.holds_ok.mpr (hI.exit_post _ hs hnt)
  | err ht hB => exact False.elim (hI.safe _ hs ht hB)
  | brk ht hB => exact Outcome.holds_ok.mpr (hI.brk_post _ _ hs ht hB)
  | step ht hB _ ih => exact ih (hI.step _ _ hs ht hB)

/-- Soundness of Loop Invariants (Theorem `thm:inv`, `main.tex:768-778`):
given a correct loop invariant `I` for `W(t, B)` wrt. `P` and `Q`, the Hoare triple
`⊨ {P} W(t, B) {Q}` is valid. -/
theorem soundness_invariants {t : S → Prop} {B : S → Outcome S → Prop}
    {P Q I : S → Prop} (hI : IsCorrectInvariant t B P Q I) :
    HoareValid P (LoopSem t B) Q :=
  hoareValid_iff.mpr fun s _ hP hW ↦
    loopSem_holds_of_correctInvariant hI (hI.init s hP) hW

/-- Strongest reachable-state invariant `λ s. ∃ s₀. P(s₀) ∧ LoopReach t B s₀ s`, correcting the
proof-sketch base clause of `I*` in `main.tex:788-793`. -/
def strongestInvariant (t : S → Prop) (B : S → Outcome S → Prop) (P : S → Prop) : S → Prop :=
  fun s ↦ ∃ s₀, P s₀ ∧ LoopReach t B s₀ s

/-- `strongestInvariant` is always an inductive loop invariant (without requiring validity of any
postcondition). -/
theorem strongestInvariant_isInvariant (t : S → Prop) (B : S → Outcome S → Prop) (P : S → Prop) :
    IsInvariant t B P (strongestInvariant t B P) where
  init s₀ hP := ⟨s₀, hP, loopReach_refl s₀⟩
  step _ _ hI ht hB := by
    rcases hI with ⟨s₀, hP, hr⟩
    exact ⟨s₀, hP, loopReach_tail hr ht hB⟩

/-- `strongestInvariant` is a correct loop invariant whenever `⊨ {P} W(t, B) {Q}`. -/
theorem strongestInvariant_isCorrect {t : S → Prop} {B : S → Outcome S → Prop}
    {P Q : S → Prop} (hvalid : HoareValid P (LoopSem t B) Q) :
    IsCorrectInvariant t B P Q (strongestInvariant t B P) where
  toIsInvariant := strongestInvariant_isInvariant t B P
  safe _ hI ht hB := by
    rcases hI with ⟨s₀, hP, hr⟩
    exact hoareValid_no_err hvalid hP (loopReach_err hr ht hB)
  brk_post _ _ hI ht hB := by
    rcases hI with ⟨s₀, hP, hr⟩
    exact hoareValid_ok hvalid hP (loopReach_brk hr ht hB)
  exit_post _ hI hnt := by
    rcases hI with ⟨s₀, hP, hr⟩
    exact hoareValid_ok hvalid hP (loopReach_exit hr hnt)

/-- Completeness of Loop Invariants (Theorem `thm:c`, `main.tex:780-794`):
every valid Hoare triple `⊨ {P} W(t, B) {Q}` admits a correct loop invariant. -/
theorem completeness_invariants {t : S → Prop} {B : S → Outcome S → Prop}
    {P Q : S → Prop} (hvalid : HoareValid P (LoopSem t B) Q) :
    ∃ I, IsCorrectInvariant t B P Q I :=
  ⟨strongestInvariant t B P, strongestInvariant_isCorrect hvalid⟩

/-- Literal relation `I*` printed in the proof sketch of Theorem `thm:c` (`main.tex:788-793`),
whose base clause requires `¬ t(s)` rather than holding unconditionally. -/
inductive PaperIStar (t : S → Prop) (B : S → Outcome S → Prop) : S → S → Prop where
  /-- Base clause as written in `main.tex:789`: `¬ t(s) → I*(s, s)`. -/
  | base {s : S} (hnt : ¬ t s) : PaperIStar t B s s
  /-- Step clause as written in `main.tex:791`: `t(s) ∧ B(s, ok s') ∧ I*(s', s'') → I*(s, s'')`. -/
  | step {s s' s'' : S} (ht : t s) (hB : B s (.ok s')) (h : PaperIStar t B s' s'') :
      PaperIStar t B s s''

/-- Every pair `(s, s')` related by `PaperIStar` satisfies `¬ t s'`. -/
theorem paperIStar_not_test_right {t : S → Prop} {B : S → Outcome S → Prop} {s s' : S}
    (h : PaperIStar t B s s') : ¬ t s' := by
  induction h with
  | base hnt => exact hnt
  | step _ _ _ ih => exact ih

/-- Witness showing that the literal proof-sketch predicate `λ s. ∃ s₀. P(s₀) ∧ PaperIStar(s₀, s)`
(`main.tex:786-793`) fails the initialization condition of `IsInvariant` on a valid 1-iteration
loop over `ℕ`. -/
theorem paperIStar_not_invariant :
    let t : ℕ → Prop := fun s ↦ s < 1
    let B : ℕ → Outcome ℕ → Prop := fun s o ↦ o = .ok (s + 1)
    let P : ℕ → Prop := fun s ↦ s = 0
    let Q : ℕ → Prop := fun s ↦ s = 1
    HoareValid P (LoopSem t B) Q ∧
      ¬ IsInvariant t B P (fun s ↦ ∃ s₀, P s₀ ∧ PaperIStar t B s₀ s) := by
  intro t B P Q
  constructor
  · refine hoareValid_iff.mpr fun s o hP hW ↦ ?_
    subst hP
    cases hW with
    | exit hnt => exact False.elim (hnt Nat.zero_lt_one)
    | err _ hB => cases hB
    | brk _ hB => cases hB
    | step _ hB hW' =>
      cases hB
      cases hW' with
      | exit _ => exact Outcome.holds_ok.mpr rfl
      | err ht' _ => exact False.elim (Nat.lt_irrefl 1 ht')
      | brk ht' _ => exact False.elim (Nat.lt_irrefl 1 ht')
      | step ht' _ _ => exact False.elim (Nat.lt_irrefl 1 ht')
  · intro hInv
    rcases hInv.init 0 rfl with ⟨_, _, hIstar⟩
    exact paperIStar_not_test_right hIstar Nat.zero_lt_one

end Invariants

section Summaries

variable {S : Type u}

/-- A loop summary relation `R : S → S → Prop` for loop `W(t, B)`
(Definition `def:sm`, `main.tex:822-832`). -/
structure IsSummary (t : S → Prop) (B : S → Outcome S → Prop) (R : S → S → Prop) : Prop where
  /-- Regular exit reflexivity: `¬ t(s_n) → R(s_n, s_n)`. -/
  exit : ∀ s_n, ¬ t s_n → R s_n s_n
  /-- Early exit summary: `t(s) ∧ B(s, brk s_n) → R(s, s_n)`. -/
  brk : ∀ s s_n, t s → B s (.brk s_n) → R s s_n
  /-- Backward propagation over one iteration:
  `t(s) ∧ B(s, ok s') ∧ R(s', s_n) → R(s, s_n)`. -/
  step : ∀ s s' s_n, t s → B s (.ok s') → R s' s_n → R s s_n

/-- A correct loop summary `R` wrt. precondition `P` and postcondition `Q`
(Definition `def:sm`, `main.tex:833-841`). -/
structure IsCorrectSummary (t : S → Prop) (B : S → Outcome S → Prop)
    (P Q : S → Prop) (R : S → S → Prop) : Prop extends IsSummary t B R where
  /-- Overall postcondition: `P(s₀) ∧ R(s₀, s_n) → Q(s_n)`. -/
  post : ∀ s₀ s_n, P s₀ → R s₀ s_n → Q s_n

/-- Auxiliary induction lemma for Theorem `thm:sm` (`main.tex:857`): under a safe invariant `I`
and a summary `R`, every loop execution from an `I`-state terminates normally in a state related
by `R`. -/
theorem loopSem_holds_summary {t : S → Prop} {B : S → Outcome S → Prop}
    {P I : S → Prop} {R : S → S → Prop}
    (hI : IsSafeInvariant t B P I) (hR : IsSummary t B R) {s : S} {o : Outcome S}
    (hs : I s) (hW : LoopSem t B s o) : o.holds (R s) := by
  induction hW with
  | exit hnt => exact Outcome.holds_ok.mpr (hR.exit _ hnt)
  | err ht hB => exact False.elim (hI.safe _ hs ht hB)
  | brk ht hB => exact Outcome.holds_ok.mpr (hR.brk _ _ ht hB)
  | step ht hB _ ih =>
    have hih := ih (hI.step _ _ hs ht hB)
    rcases Outcome.holds_iff.mp hih with ⟨s_n, rfl, hRs'⟩
    exact Outcome.holds_ok.mpr (hR.step _ _ s_n ht hB hRs')

/-- Soundness of Loop Summaries (Theorem `thm:sm`, `main.tex:850-860`):
given a safe invariant `I` and a correct summary `R` for `W(t, B)` wrt. `P` and `Q`, the Hoare
triple `⊨ {P} W(t, B) {Q}` is valid. -/
theorem soundness_summaries {t : S → Prop} {B : S → Outcome S → Prop}
    {P Q I : S → Prop} {R : S → S → Prop}
    (hI : IsSafeInvariant t B P I) (hR : IsCorrectSummary t B P Q R) :
    HoareValid P (LoopSem t B) Q :=
  hoareValid_iff.mpr fun s _ hP hW ↦ by
    have hsum := loopSem_holds_summary hI hR.toIsSummary (hI.init s hP) hW
    rcases Outcome.holds_iff.mp hsum with ⟨s_n, rfl, hRs⟩
    exact Outcome.holds_ok.mpr (hR.post s s_n hP hRs)

/-- Strongest terminating loop summary `λ s s_n. LoopSem t B s (.ok s_n)`. -/
def strongestSummary (t : S → Prop) (B : S → Outcome S → Prop) : S → S → Prop :=
  fun s s_n ↦ LoopSem t B s (.ok s_n)

/-- `strongestSummary t B` is always a summary of `W(t, B)`. -/
theorem strongestSummary_isSummary (t : S → Prop) (B : S → Outcome S → Prop) :
    IsSummary t B (strongestSummary t B) where
  exit _ hnt := LoopSem.exit hnt
  brk _ _ ht hB := LoopSem.brk ht hB
  step _ _ _ ht hB hW := LoopSem.step ht hB hW

/-- `strongestSummary t B` is a correct summary whenever `⊨ {P} W(t, B) {Q}`. -/
theorem strongestSummary_isCorrect {t : S → Prop} {B : S → Outcome S → Prop}
    {P Q : S → Prop} (hvalid : HoareValid P (LoopSem t B) Q) :
    IsCorrectSummary t B P Q (strongestSummary t B) where
  toIsSummary := strongestSummary_isSummary t B
  post _ _ hP hW := hoareValid_ok hvalid hP hW

/-- Completeness of Loop Summaries (generalizing Theorem `thm:cc`, `main.tex:870-894`):
every valid Hoare triple `⊨ {P} W(t, B) {Q}` admits a correct summary `R`. The safe-invariant
assumption stated in `thm:cc` is not needed (even in the paper's proof) and is omitted here. -/
theorem completeness_summaries {t : S → Prop} {B : S → Outcome S → Prop}
    {P Q : S → Prop} (hvalid : HoareValid P (LoopSem t B) Q) :
    ∃ R, IsCorrectSummary t B P Q R :=
  ⟨strongestSummary t B, strongestSummary_isCorrect hvalid⟩

/-- Literal relation `R*` printed in the proof sketch of Theorem `thm:cc` (`main.tex:879-884`),
whose second clause prefixes `R*(s₀, s)` onto `t(s) ∧ B(s, brk s')`. -/
inductive PaperRStar (t : S → Prop) (B : S → Outcome S → Prop) : S → S → Prop where
  /-- First clause as written in `main.tex:879`: `¬ t(s) → R*(s, s)`. -/
  | exit {s : S} (hnt : ¬ t s) : PaperRStar t B s s
  /-- Second clause as written in `main.tex:881`:
  `R*(s₀, s) ∧ t(s) ∧ B(s, brk s') → R*(s₀, s')`. -/
  | brk {s₀ s s' : S} (h : PaperRStar t B s₀ s) (ht : t s) (hB : B s (.brk s')) :
      PaperRStar t B s₀ s'
  /-- Third clause as written in `main.tex:883`:
  `t(s) ∧ B(s, ok s') ∧ R*(s', s'') → R*(s, s'')`. -/
  | step {s s' s'' : S} (ht : t s) (hB : B s (.ok s')) (h : PaperRStar t B s' s'') :
      PaperRStar t B s s''

/-- Witness showing that the literal proof-sketch relation `PaperRStar` (`main.tex:879-884`)
fails the `break` clause of `IsSummary` when a loop immediately exits via `break`. -/
theorem paperRStar_not_summary :
    let t : Bool → Prop := fun _ ↦ True
    let B : Bool → Outcome Bool → Prop := fun s o ↦ s = false ∧ o = .brk true
    ¬ IsSummary t B (PaperRStar t B) := by
  intro t B hSum
  have h : PaperRStar t B false true := hSum.brk false true trivial ⟨rfl, rfl⟩
  have hempty : ∀ a b, ¬ PaperRStar t B a b := by
    intro a b hab
    induction hab with
    | exit hnt => exact hnt trivial
    | brk _ _ _ ih => exact ih
    | step _ hB _ _ => cases hB.2
  exact hempty false true h

end Summaries

end Papers.arxiv_2010_05812
