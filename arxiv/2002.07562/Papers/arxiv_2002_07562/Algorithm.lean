module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rance Cleaveland, "Better Automata through
   Process Algebra", arXiv:2002.07562, https://arxiv.org/abs/2002.07562. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_07562.OperationalSemantics

/-!
# Outgoing Transitions, Worklist Algorithm `NFA(r)`, and Worked Examples
(`arXiv:2002.07562`, Section 4.3)

This module formalizes Section 4.3 of Rance Cleaveland, *Better Automata through Process Algebra*
(`arXiv:2002.07562`): outgoing transitions, the recursive function `out` (Figure 1,
), its correctness lemma (`main.tex:671-675`), the worklist algorithm
`NFA(r)` (Algorithm 1, , `main.tex:691-726`) with loop invariants, exact
termination in $|RS(r)| \le |r| + 1$ iterations, total correctness against $M_r$, a certified
computable list-based realization, and the paper's worked examples and sharpness/non-vacuity
witnesses.

## Main definitions

- `Papers.arxiv_2002_07562.outgoingTransitions`: the set $\{ (a, r') \mid r \xrightarrow{a} r'
  \}$ (Definition 4.10, `main.tex:627-631`).
- `Papers.arxiv_2002_07562.out`: recursive outgoing-transition function (Figure 1,
  , `main.tex:644-667`), plus computable `outList`.
- `Papers.arxiv_2002_07562.WorklistState`, `Papers.arxiv_2002_07562.WorklistStep`,
  `Papers.arxiv_2002_07562.WorklistSteps`, `Papers.arxiv_2002_07562.WorklistInvariant`:
  exact relational semantics of Algorithm 1.
- `Papers.arxiv_2002_07562.computeWorklist`: certified computable list-based execution of
  Algorithm 1.

## Main results

- `Papers.arxiv_2002_07562.out_eq_outgoingTransitions`: Lemma 4.11 (`main.tex:671-675`),
  $\mathit{out}(r) = \{ (a, r') \mid r \xrightarrow{a} r' \}$.
- `Papers.arxiv_2002_07562.worklist_terminates_in_ncard_steps`: every run of Algorithm 1 from
  $r$ terminates in at most $|RS(r)| \le |r| + 1$ iterations, and a terminating run of exactly
  $|RS(r)|$ iterations exists.
- `Papers.arxiv_2002_07562.worklist_terminal_correct`: any terminal state of Algorithm 1
  computes the exact state set $RS(r)$, accepting set, transition relation, and language of $M_r$.
- `Papers.arxiv_2002_07562.computeWorklist_correct`: total correctness of the computable
  worklist implementation.
- `Papers.arxiv_2002_07562.ncard_reachableSet_char_eq`: sharpness of Theorem 4.7
  ($|RS(a)| = |a| + 1 = 2$).
-/

public section

namespace Papers.arxiv_2002_07562

open Cslib.Automata Cslib.Automata.Acceptor
open scoped Computability

universe u

/-! ### Section 4.3: Outgoing Transitions and Figure 1 -/

/-- The set of outgoing transitions $\{ (a, r') \mid r \xrightarrow{a} r' \}$ of a regular
expression $r$ (Definition 4.10, `main.tex:627-631`). -/
def outgoingTransitions {α : Type u} (r : RegularExpression α) :
    Set (α × RegularExpression α) :=
  {p | Derives r p.1 p.2}

/-- Membership characterization of `outgoingTransitions`. -/
theorem mem_outgoingTransitions_iff {α : Type u} {r : RegularExpression α} {a : α}
    {r' : RegularExpression α} :
    (a, r') ∈ outgoingTransitions r ↔ Derives r a r' := by
  exact Iff.rfl

/-- Recursive function `out(r)` computing the outgoing transitions of a regular expression $r$
(Figure 1, , `main.tex:644-667`). -/
def out {α : Type u} : RegularExpression α → Set (α × RegularExpression α)
  | 0 => ∅
  | 1 => ∅
  | .char a => {(a, 1)}
  | .plus r₁ r₂ => out r₁ ∪ out r₂
  | .comp r₁ r₂ =>
      ((fun p : α × RegularExpression α ↦ (p.1, p.2 * r₂)) '' out r₁) ∪
        {p | p ∈ out r₂ ∧ AcceptsEmpty r₁}
  | .star r' => (fun p : α × RegularExpression α ↦ (p.1, p.2 * r'.star)) '' out r'

@[simp]
theorem out_zero {α : Type u} : out (0 : RegularExpression α) = ∅ := by
  rfl

@[simp]
theorem out_one {α : Type u} : out (1 : RegularExpression α) = ∅ := by
  rfl

@[simp]
theorem out_char {α : Type u} (a : α) : out (.char a) = {(a, (1 : RegularExpression α))} := by
  rfl

@[simp]
theorem out_add {α : Type u} (r₁ r₂ : RegularExpression α) :
    out (r₁ + r₂) = out r₁ ∪ out r₂ := by
  rfl

@[simp]
theorem out_mul {α : Type u} (r₁ r₂ : RegularExpression α) :
    out (r₁ * r₂) =
      ((fun p : α × RegularExpression α ↦ (p.1, p.2 * r₂)) '' out r₁) ∪
        {p | p ∈ out r₂ ∧ AcceptsEmpty r₁} := by
  rfl

@[simp]
theorem out_star {α : Type u} (r' : RegularExpression α) :
    out r'.star = (fun p : α × RegularExpression α ↦ (p.1, p.2 * r'.star)) '' out r' := by
  rfl

/-- Lemma 4.11 (`main.tex:671-675`): for every regular expression $r \in \mathcal{R}(\Sigma)$,
$\mathit{out}(r) = \{ (a, r') \mid r \xrightarrow{a} r' \}$. -/
theorem out_eq_outgoingTransitions {α : Type u} (r : RegularExpression α) :
    out r = outgoingTransitions r := by
  induction r with
  | zero =>
    ext ⟨a, r'⟩
    simp only [RegularExpression.zero_def, out_zero, Set.mem_empty_iff_false,
      mem_outgoingTransitions_iff, not_derives_zero]
  | epsilon =>
    ext ⟨a, r'⟩
    simp only [RegularExpression.one_def, out_one, Set.mem_empty_iff_false,
      mem_outgoingTransitions_iff, not_derives_one]
  | char b =>
    ext ⟨a, r'⟩
    simp only [out_char, Set.mem_singleton_iff, Prod.mk.injEq, mem_outgoingTransitions_iff,
      derives_char_iff, eq_comm (a := a)]
  | plus r₁ r₂ ih₁ ih₂ =>
    ext ⟨a, r'⟩
    rw [RegularExpression.plus_def, out_add, Set.mem_union, ih₁, ih₂, mem_outgoingTransitions_iff,
      mem_outgoingTransitions_iff, mem_outgoingTransitions_iff, derives_add_iff]
  | comp r₁ r₂ ih₁ ih₂ =>
    ext ⟨a, r'⟩
    rw [RegularExpression.comp_def, out_mul, Set.mem_union, Set.mem_image, ih₁, ih₂,
      mem_outgoingTransitions_iff, derives_mul_iff]
    constructor
    · rintro (⟨⟨b, r₁'⟩, hder, hmk⟩ | ⟨hder, heps⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmk
        exact Or.inl ⟨r₁', hder, rfl⟩
      · exact Or.inr ⟨heps, hder⟩
    · rintro (⟨r₁', hder, rfl⟩ | ⟨heps, hder⟩)
      · exact Or.inl ⟨(a, r₁'), hder, rfl⟩
      · exact Or.inr ⟨hder, heps⟩
  | star r' ih =>
    ext ⟨a, r_next⟩
    rw [out_star, Set.mem_image, ih, mem_outgoingTransitions_iff, derives_star_iff]
    constructor
    · rintro ⟨⟨b, r''⟩, hder, hmk⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmk
      exact ⟨r'', hder, rfl⟩
    · rintro ⟨r'', hder, rfl⟩
      exact ⟨(a, r''), hder, rfl⟩

/-- Pointwise membership characterization of `out r`. -/
theorem mem_out_iff {α : Type u} {r : RegularExpression α} {a : α} {r' : RegularExpression α} :
    (a, r') ∈ out r ↔ Derives r a r' := by
  rw [out_eq_outgoingTransitions, mem_outgoingTransitions_iff]

/-- Computable list version of `out(r)` (Figure 1, ), requiring no
`DecidableEq` on `α`. -/
def outList {α : Type u} : RegularExpression α → List (α × RegularExpression α)
  | 0 => []
  | 1 => []
  | .char a => [(a, 1)]
  | .plus r₁ r₂ => outList r₁ ++ outList r₂
  | .comp r₁ r₂ =>
      (outList r₁).map (fun p ↦ (p.1, p.2 * r₂)) ++
        if r₁.matchEpsilon then outList r₂ else []
  | .star r' => (outList r').map (fun p ↦ (p.1, p.2 * r'.star))

/-- `outList r` contains the exact pairs `(a, r')` with `Derives r a r'`. -/
theorem mem_outList_iff {α : Type u} (r : RegularExpression α) (a : α) (r' : RegularExpression α) :
    (a, r') ∈ outList r ↔ Derives r a r' := by
  induction r generalizing r' with
  | zero =>
    simp only [RegularExpression.zero_def, outList, List.not_mem_nil, not_derives_zero]
  | epsilon =>
    simp only [RegularExpression.one_def, outList, List.not_mem_nil, not_derives_one]
  | char b =>
    simp only [outList, List.mem_singleton, Prod.mk.injEq, derives_char_iff, eq_comm (a := a)]
  | plus r₁ r₂ ih₁ ih₂ =>
    simp only [RegularExpression.plus_def, outList, List.mem_append, ih₁, ih₂, derives_add_iff]
  | comp r₁ r₂ ih₁ ih₂ =>
    rw [RegularExpression.comp_def]
    simp only [outList, List.mem_append, List.mem_map, derives_mul_iff]
    constructor
    · rintro (⟨⟨b, r₁'⟩, hmem, hmk⟩ | hright)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmk
        exact Or.inl ⟨r₁', (ih₁ r₁').mp hmem, rfl⟩
      · cases hm : r₁.matchEpsilon with
        | false =>
          simp only [hm, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hright
        | true =>
          simp only [hm, ↓reduceIte] at hright
          exact Or.inr ⟨(acceptsEmpty_iff_matchEpsilon r₁).mpr hm, (ih₂ r').mp hright⟩
    · rintro (⟨r₁', hder, rfl⟩ | ⟨heps, hder⟩)
      · exact Or.inl ⟨(a, r₁'), (ih₁ r₁').mpr hder, rfl⟩
      · right
        have hm : r₁.matchEpsilon = true := (acceptsEmpty_iff_matchEpsilon r₁).mp heps
        simp only [hm, ↓reduceIte]
        exact (ih₂ r').mpr hder
  | star r_sub ih =>
    simp only [outList, List.mem_map, derives_star_iff]
    constructor
    · rintro ⟨⟨b, r''⟩, hmem, hmk⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmk
      exact ⟨r'', (ih r'').mp hmem, rfl⟩
    · rintro ⟨r'', hder, rfl⟩
      exact ⟨(a, r''), (ih r'').mpr hder, rfl⟩

/-- For every regular expression `r`, `out r` is finite. -/
theorem out_finite {α : Type u} (r : RegularExpression α) : (out r).Finite := by
  have heq : out r = {p | p ∈ outList r} := by
    ext ⟨a, r'⟩
    rw [mem_out_iff]
    exact (mem_outList_iff r a r').symm
  rw [heq]
  exact (outList r).finite_toSet

/-! ### Algorithm 1: Worklist Semantics, Termination, and Total Correctness -/

/-- The four-set state `(Q, W, δ, F)` maintained by Algorithm 1 (,
`main.tex:682-688`): discovered states `states` ($Q$), unprocessed work set `work` ($W$),
transition relation `trans` ($\delta$), and accepting states `accept` ($F$). -/
@[ext]
structure WorklistState (α : Type u) where
  /-- Discovered states $Q \subseteq \mathcal{R}(\Sigma)$. -/
  states : Set (RegularExpression α)
  /-- Unprocessed working set $W \subseteq Q$. -/
  work : Set (RegularExpression α)
  /-- Accumulated transition relation $\delta \subseteq Q \times \Sigma \times Q$. -/
  trans : Set (RegularExpression α × α × RegularExpression α)
  /-- Accumulated accepting states $F \subseteq Q$. -/
  accept : Set (RegularExpression α)

namespace WorklistState

/-- Initial state of Algorithm 1 on input $r$ (`main.tex:700-704`):
$Q = \{r\}$, $W = \{r\}$, $\delta = \emptyset$, $F = \emptyset$. -/
def init {α : Type u} (r : RegularExpression α) : WorklistState α where
  states := {r}
  work := {r}
  trans := ∅
  accept := ∅

/-- One iteration of the `while` loop of Algorithm 1 (`main.tex:706-720`) processing the chosen
state `r'`. -/
def stepAt {α : Type u} (st : WorklistState α) (r' : RegularExpression α) : WorklistState α :=
  let T := out r'
  let newStates := Prod.snd '' T \ st.states
  { states := st.states ∪ newStates
    work := (st.work \ {r'}) ∪ newStates
    trans := st.trans ∪ ((fun p : α × RegularExpression α ↦ (r', p.1, p.2)) '' T)
    accept := if AcceptsEmpty r' then insert r' st.accept else st.accept }

/-- The NFA $(Q, \Sigma, \delta, r, F)$ returned by Algorithm 1 (`main.tex:723`). -/
def toNFA {α : Type u} (r : RegularExpression α) (st : WorklistState α)
    (hr : r ∈ st.states) : NA.FinAcc st.states α where
  Tr q₁ a q₂ := (q₁.1, a, q₂.1) ∈ st.trans
  start := {⟨r, hr⟩}
  accept := {q | q.1 ∈ st.accept}

@[simp]
theorem toNFA_start {α : Type u} (r : RegularExpression α) (st : WorklistState α)
    (hr : r ∈ st.states) :
    (st.toNFA r hr).start = {⟨r, hr⟩} := by
  rfl

@[simp]
theorem toNFA_tr_iff {α : Type u} (r : RegularExpression α) (st : WorklistState α)
    (hr : r ∈ st.states) (q₁ q₂ : st.states) (a : α) :
    (st.toNFA r hr).Tr q₁ a q₂ ↔ (q₁.1, a, q₂.1) ∈ st.trans := by
  exact Iff.rfl

@[simp]
theorem toNFA_accept_iff {α : Type u} (r : RegularExpression α) (st : WorklistState α)
    (hr : r ∈ st.states) (q : st.states) :
    q ∈ (st.toNFA r hr).accept ↔ q.1 ∈ st.accept := by
  exact Iff.rfl

end WorklistState

/-- Single nondeterministic step of Algorithm 1 (, `main.tex:706-720`):
choose any $r' \in W$ and perform one loop iteration `st.stepAt r'`. -/
def WorklistStep {α : Type u} (st st' : WorklistState α) : Prop :=
  ∃ r' ∈ st.work, st' = st.stepAt r'

/-- Exact $n$-step execution relation of Algorithm 1. -/
inductive WorklistSteps {α : Type u} : ℕ → WorklistState α → WorklistState α → Prop where
  /-- Zero iterations leave the state unchanged. -/
  | zero (st : WorklistState α) : WorklistSteps 0 st st
  /-- Prepending one valid iteration increments the step count by $1$. -/
  | succ {n : ℕ} {st₁ st₂ st₃ : WorklistState α} :
      WorklistStep st₁ st₂ → WorklistSteps n st₂ st₃ → WorklistSteps (n + 1) st₁ st₃

/-- Loop invariant maintained by Algorithm 1 on input $r$. -/
structure WorklistInvariant {α : Type u} (r : RegularExpression α) (st : WorklistState α) :
    Prop where
  /-- The start expression $r$ is always in $Q$. -/
  start_mem : r ∈ st.states
  /-- The work set $W$ is always a subset of $Q$. -/
  work_subset : st.work ⊆ st.states
  /-- Every discovered state is reachable from $r$. -/
  states_subset : st.states ⊆ reachableSet r
  /-- Every accepted state has already been processed ($F \subseteq Q \setminus W$). -/
  accept_subset : st.accept ⊆ st.states \ st.work
  /-- Processed states are in $F$ iff they satisfy $\surd$. -/
  accept_iff : ∀ q ∈ st.states \ st.work, q ∈ st.accept ↔ AcceptsEmpty q
  /-- Accumulated transitions are exactly the outgoing transitions of processed states. -/
  trans_iff : ∀ q a q', (q, a, q') ∈ st.trans ↔ q ∈ st.states \ st.work ∧ Derives q a q'
  /-- Every transition target from a processed state is already in $Q$. -/
  closed : ∀ q ∈ st.states \ st.work, ∀ a q', Derives q a q' → q' ∈ st.states

/-- The initial state `WorklistState.init r` satisfies `WorklistInvariant r`. -/
theorem worklistInvariant_init {α : Type u} (r : RegularExpression α) :
    WorklistInvariant r (WorklistState.init r) where
  start_mem := Set.mem_singleton r
  work_subset := Set.Subset.rfl
  states_subset := Set.singleton_subset_iff.mpr (mem_reachableSet_self r)
  accept_subset := Set.empty_subset _
  accept_iff _ hq := by
    exfalso
    exact hq.2 hq.1
  trans_iff q a q' := by
    constructor
    · intro h
      exact False.elim h
    · rintro ⟨hq, _⟩
      exact False.elim (hq.2 hq.1)
  closed _ hq _ _ _ := False.elim (hq.2 hq.1)

private theorem processed_stepAt {α : Type u} {r : RegularExpression α} {st : WorklistState α}
    (hinv : WorklistInvariant r st) {r' : RegularExpression α} (hr' : r' ∈ st.work) :
    (st.stepAt r').states \ (st.stepAt r').work = insert r' (st.states \ st.work) := by
  ext x
  simp only [WorklistState.stepAt, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_insert_iff]
  constructor
  · rintro ⟨hxQ | hxNew, hxnot⟩
    · have hxnotW : ¬(x ∈ st.work ∧ x ≠ r') := fun h ↦ hxnot (Or.inl h)
      by_cases hxr : x = r'
      · exact Or.inl hxr
      · exact Or.inr ⟨hxQ, fun hxW ↦ hxnotW ⟨hxW, hxr⟩⟩
    · exact False.elim (hxnot (Or.inr hxNew))
  · rintro (rfl | ⟨hxQ, hxW⟩)
    · refine ⟨Or.inl (hinv.work_subset hr'), ?_⟩
      rintro (⟨_, hne⟩ | ⟨_, hnotQ⟩)
      · exact hne rfl
      · exact hnotQ (hinv.work_subset hr')
    · refine ⟨Or.inl hxQ, ?_⟩
      rintro (⟨hxW', _⟩ | ⟨_, hnotQ⟩)
      · exact hxW hxW'
      · exact hnotQ hxQ

/-- Every valid step of Algorithm 1 preserves `WorklistInvariant r`. -/
theorem worklistInvariant_stepAt {α : Type u} {r : RegularExpression α} {st : WorklistState α}
    (hinv : WorklistInvariant r st) {r' : RegularExpression α} (hr' : r' ∈ st.work) :
    WorklistInvariant r (st.stepAt r') := by
  have hproc := processed_stepAt hinv hr'
  have hr'Q : r' ∈ st.states := hinv.work_subset hr'
  have hr'R : r' ∈ reachableSet r := hinv.states_subset hr'Q
  refine
    { start_mem := Or.inl hinv.start_mem
      work_subset := ?_
      states_subset := ?_
      accept_subset := ?_
      accept_iff := ?_
      trans_iff := ?_
      closed := ?_ }
  · intro x hx
    rcases hx with ⟨hxW, _⟩ | hxNew
    · exact Or.inl (hinv.work_subset hxW)
    · exact Or.inr hxNew
  · intro x hx
    rcases hx with hxQ | ⟨⟨p, hp, rfl⟩, _⟩
    · exact hinv.states_subset hxQ
    · exact mem_reachableSet_step hr'R (mem_out_iff.mp hp)
  · rw [hproc]
    intro x hx
    change x ∈ (if AcceptsEmpty r' then insert r' st.accept else st.accept) at hx
    split_ifs at hx with heps
    · rcases hx with rfl | hxF
      · exact Or.inl rfl
      · exact Or.inr (hinv.accept_subset hxF)
    · exact Or.inr (hinv.accept_subset hx)
  · rw [hproc]
    intro q hq
    change (q ∈ if AcceptsEmpty r' then insert r' st.accept else st.accept) ↔ AcceptsEmpty q
    rcases hq with rfl | hqP
    · split_ifs with heps
      · exact ⟨fun _ ↦ heps, fun _ ↦ Or.inl rfl⟩
      · constructor
        · intro hqF
          exact False.elim ((hinv.accept_subset hqF).2 hr')
        · intro h
          exact False.elim (heps h)
    · have hne : q ≠ r' := fun h ↦ hqP.2 (h ▸ hr')
      split_ifs with heps
      · simp only [Set.mem_insert_iff, hne, false_or]
        exact hinv.accept_iff q hqP
      · exact hinv.accept_iff q hqP
  · rw [hproc]
    intro q a q'
    constructor
    · rintro (htr | ⟨⟨b, t⟩, hp, hmk⟩)
      · obtain ⟨hqP, hder⟩ := (hinv.trans_iff q a q').mp htr
        exact ⟨Or.inr hqP, hder⟩
      · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hmk
        exact ⟨Or.inl rfl, mem_out_iff.mp hp⟩
    · rintro ⟨rfl | hqP, hder⟩
      · exact Or.inr ⟨(a, q'), mem_out_iff.mpr hder, rfl⟩
      · exact Or.inl ((hinv.trans_iff q a q').mpr ⟨hqP, hder⟩)
  · rw [hproc]
    intro q hq a q' hder
    rcases hq with rfl | hqP
    · by_cases hq' : q' ∈ st.states
      · exact Or.inl hq'
      · exact Or.inr ⟨⟨(a, q'), mem_out_iff.mpr hder, rfl⟩, hq'⟩
    · exact Or.inl (hinv.closed q hqP a q' hder)

/-- Each iteration of Algorithm 1 increases the number of processed states $|Q \setminus W|$ by
exactly $1$. -/
theorem ncard_processed_stepAt {α : Type u} {r : RegularExpression α} {st : WorklistState α}
    (hinv : WorklistInvariant r st) {r' : RegularExpression α} (hr' : r' ∈ st.work) :
    ((st.stepAt r').states \ (st.stepAt r').work).ncard = (st.states \ st.work).ncard + 1 := by
  rw [processed_stepAt hinv hr']
  have hfin : (st.states \ st.work).Finite :=
    (reachableSet_finite r).subset (Set.sdiff_subset.trans hinv.states_subset)
  have hnotmem : r' ∉ st.states \ st.work := fun h ↦ h.2 hr'
  exact Set.ncard_insert_of_notMem hnotmem hfin

/-- Multi-step invariant and processed-state count for Algorithm 1. -/
theorem worklistSteps_invariant_and_ncard {α : Type u} {r : RegularExpression α}
    {n : ℕ} {st₁ st₂ : WorklistState α}
    (hinv : WorklistInvariant r st₁) (hsteps : WorklistSteps n st₁ st₂) :
    WorklistInvariant r st₂ ∧
      (st₂.states \ st₂.work).ncard = (st₁.states \ st₁.work).ncard + n := by
  induction hsteps with
  | zero st => exact ⟨hinv, by simp only [add_zero]⟩
  | @succ m s₁ s₂ s₃ hstep _ ih =>
    obtain ⟨r', hr', rfl⟩ := hstep
    have hinv₂ := worklistInvariant_stepAt hinv hr'
    obtain ⟨hinv₃, hcard⟩ := ih hinv₂
    refine ⟨hinv₃, ?_⟩
    rw [hcard, ncard_processed_stepAt hinv hr']
    lia

/-- Every execution of Algorithm 1 from `WorklistState.init r` takes at most $|RS(r)| \le |r| + 1$
iterations (universal termination bound). -/
theorem worklistSteps_le_ncard_reachableSet {α : Type u} {r : RegularExpression α}
    {n : ℕ} {st : WorklistState α}
    (hsteps : WorklistSteps n (WorklistState.init r) st) :
    n ≤ (reachableSet r).ncard ∧ n ≤ regexSize r + 1 := by
  obtain ⟨hinv, hcard⟩ := worklistSteps_invariant_and_ncard (worklistInvariant_init r) hsteps
  have hinit_empty : (WorklistState.init r).states \ (WorklistState.init r).work = ∅ := by
    simp only [WorklistState.init, Set.sdiff_self]
  rw [hinit_empty, Set.ncard_empty, zero_add] at hcard
  have hle : (st.states \ st.work).ncard ≤ (reachableSet r).ncard :=
    Set.ncard_le_ncard (Set.sdiff_subset.trans hinv.states_subset) (reachableSet_finite r)
  rw [hcard] at hle
  exact ⟨hle, hle.trans (ncard_reachableSet_le r)⟩

private theorem exists_terminal_from {α : Type u} {r : RegularExpression α} :
    ∀ k : ℕ, ∀ st : WorklistState α, WorklistInvariant r st →
      (reachableSet r).ncard - (st.states \ st.work).ncard ≤ k →
      ∃ m st', WorklistSteps m st st' ∧ st'.work = ∅ := by
  intro k
  induction k with
  | zero =>
    intro st hinv hk
    by_cases hw : st.work = ∅
    · exact ⟨0, st, WorklistSteps.zero st, hw⟩
    · exfalso
      obtain ⟨r', hr'⟩ := Set.nonempty_iff_ne_empty.mpr hw
      have hsub : insert r' (st.states \ st.work) ⊆ reachableSet r := by
        rw [← processed_stepAt hinv hr']
        exact Set.sdiff_subset.trans (worklistInvariant_stepAt hinv hr').states_subset
      have hcard_lt : (st.states \ st.work).ncard < (reachableSet r).ncard := by
        have hstep_le : ((st.stepAt r').states \ (st.stepAt r').work).ncard ≤
            (reachableSet r).ncard := by
          rw [processed_stepAt hinv hr']
          exact Set.ncard_le_ncard hsub (reachableSet_finite r)
        rw [ncard_processed_stepAt hinv hr'] at hstep_le
        lia
      lia
  | succ k ih =>
    intro st hinv hk
    by_cases hw : st.work = ∅
    · exact ⟨0, st, WorklistSteps.zero st, hw⟩
    · obtain ⟨r', hr'⟩ := Set.nonempty_iff_ne_empty.mpr hw
      have hinv' := worklistInvariant_stepAt hinv hr'
      have hk' : (reachableSet r).ncard - ((st.stepAt r').states \ (st.stepAt r').work).ncard ≤
          k := by
        rw [ncard_processed_stepAt hinv hr']
        lia
      obtain ⟨m, st', hsteps, hterm⟩ := ih (st.stepAt r') hinv' hk'
      exact ⟨m + 1, st', WorklistSteps.succ ⟨r', hr', rfl⟩ hsteps, hterm⟩

/-- Any terminal state (`st.work = ∅`) satisfying `WorklistInvariant r st` has exact state set
$RS(r)$, accepting states $\{ q \in RS(r) \mid q \surd \}$, transition relation
$\{ (q, a, q') \mid q \in RS(r) \land q \xrightarrow{a} q' \}$, and language $\mathcal{L}(M_r) =
\mathcal{L}(r)$. -/
theorem worklist_terminal_correct {α : Type u} {r : RegularExpression α} {st : WorklistState α}
    (hinv : WorklistInvariant r st) (hterm : st.work = ∅) :
    st.states = reachableSet r ∧
    st.accept = {q | q ∈ reachableSet r ∧ AcceptsEmpty q} ∧
    st.trans = {t | t.1 ∈ reachableSet r ∧ Derives t.1 t.2.1 t.2.2} ∧
    language (st.toNFA r hinv.start_mem) = language (sosNFA r) ∧
    language (st.toNFA r hinv.start_mem) = r.matches' := by
  have hdiff : st.states \ st.work = st.states := by
    rw [hterm, Set.sdiff_empty]
  have hstates : st.states = reachableSet r := by
    apply Set.Subset.antisymm hinv.states_subset
    intro q hq
    rw [mem_reachableSet_iff] at hq
    induction hq with
    | refl => exact hinv.start_mem
    | step _ hder ih =>
      exact hinv.closed _ (by rw [hdiff]; exact ih) _ _ hder
  have haccept : st.accept = {q | q ∈ reachableSet r ∧ AcceptsEmpty q} := by
    ext q
    constructor
    · intro hqF
      have hqP : q ∈ st.states \ st.work := hinv.accept_subset hqF
      have hqQ : q ∈ st.states := hqP.1
      exact ⟨hstates ▸ hqQ, (hinv.accept_iff q hqP).mp hqF⟩
    · rintro ⟨hqR, heps⟩
      have hqP : q ∈ st.states \ st.work := by
        rw [hdiff, hstates]
        exact hqR
      exact (hinv.accept_iff q hqP).mpr heps
  have htrans : st.trans = {t | t.1 ∈ reachableSet r ∧ Derives t.1 t.2.1 t.2.2} := by
    ext ⟨q, a, q'⟩
    rw [hinv.trans_iff, hdiff, hstates]
    rfl
  have haccFrom : ∀ (w : List α) (q : st.states),
      nfaAcceptsFrom (st.toNFA r hinv.start_mem) q w ↔
        nfaAcceptsFrom (sosNFA r) ⟨q.1, hstates ▸ q.2⟩ w := by
    intro w
    induction w with
    | nil =>
      intro q
      simp only [nfaAcceptsFrom_nil, WorklistState.toNFA_accept_iff, sosNFA_accept_iff, haccept]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hstates ▸ q.2, h⟩⟩
    | cons a w' ih =>
      intro q
      simp only [nfaAcceptsFrom_cons, WorklistState.toNFA_tr_iff, sosNFA_tr_iff, htrans]
      constructor
      · rintro ⟨q', ⟨_, hder⟩, hrest⟩
        exact ⟨⟨q'.1, hstates ▸ q'.2⟩, hder, (ih q').mp hrest⟩
      · rintro ⟨q', hder, hrest⟩
        let q'' : st.states := ⟨q'.1, hstates.symm ▸ q'.2⟩
        refine ⟨q'', ⟨hstates ▸ q.2, hder⟩, (ih q'').mpr hrest⟩
  have hlang : language (st.toNFA r hinv.start_mem) = language (sosNFA r) := by
    rw [language_eq_nfaAcceptsFrom _ (WorklistState.toNFA_start r st hinv.start_mem),
      language_eq_nfaAcceptsFrom _ (sosNFA_start r)]
    ext w
    exact haccFrom w ⟨r, hinv.start_mem⟩
  exact ⟨hstates, haccept, htrans, hlang, hlang.trans (language_sosNFA r)⟩

/-- Total correctness and exact iteration count of Algorithm 1 (,
`main.tex:691-726`): from `WorklistState.init r`, a terminating run exists, every terminating run
takes **exactly** $|RS(r)| \le |r| + 1$ iterations, and its output NFA has exact state set
$RS(r)$ and accepts $\mathcal{L}(r)$. -/
theorem worklist_terminates_in_ncard_steps {α : Type u} (r : RegularExpression α) :
    (∃ st, WorklistSteps (reachableSet r).ncard (WorklistState.init r) st ∧ st.work = ∅) ∧
    (∀ n st, WorklistSteps n (WorklistState.init r) st → st.work = ∅ →
      n = (reachableSet r).ncard ∧
      st.states = reachableSet r ∧
      ∃ hr : r ∈ st.states, language (st.toNFA r hr) = r.matches') := by
  have hall : ∀ n st, WorklistSteps n (WorklistState.init r) st → st.work = ∅ →
      n = (reachableSet r).ncard ∧
      st.states = reachableSet r ∧
      ∃ hr : r ∈ st.states, language (st.toNFA r hr) = r.matches' := by
    intro n st hsteps hterm
    obtain ⟨hinv, hcard⟩ := worklistSteps_invariant_and_ncard (worklistInvariant_init r) hsteps
    have hinit_empty : (WorklistState.init r).states \ (WorklistState.init r).work = ∅ := by
      simp only [WorklistState.init, Set.sdiff_self]
    rw [hinit_empty, Set.ncard_empty, zero_add] at hcard
    obtain ⟨hstates, _, _, _, hlang⟩ := worklist_terminal_correct hinv hterm
    rw [hterm, Set.sdiff_empty, hstates] at hcard
    exact ⟨hcard.symm, hstates, hinv.start_mem, hlang⟩
  refine ⟨?_, hall⟩
  obtain ⟨m, st, hsteps, hterm⟩ :=
    exists_terminal_from (reachableSet r).ncard (WorklistState.init r)
      (worklistInvariant_init r) (Nat.sub_le _ _)
  have hm := (hall m st hsteps hterm).1
  subst hm
  exact ⟨st, hsteps, hterm⟩

/-! ### Certified Computable List-Based Realization of Algorithm 1 -/

/-- Structural boolean equality on regular expressions, avoiding orphan `DecidableEq` instances
on `Mathlib`'s `RegularExpression`. -/
def beqRegExp {α : Type u} [DecidableEq α] :
    RegularExpression α → RegularExpression α → Bool
  | 0, 0 => true
  | 1, 1 => true
  | .char a, .char b => decide (a = b)
  | .plus r₁ r₂, .plus s₁ s₂ => beqRegExp r₁ s₁ && beqRegExp r₂ s₂
  | .comp r₁ r₂, .comp s₁ s₂ => beqRegExp r₁ s₁ && beqRegExp r₂ s₂
  | .star r', .star s' => beqRegExp r' s'
  | _, _ => false

/-- `beqRegExp r₁ r₂ = true` iff `r₁ = r₂`. -/
theorem beqRegExp_eq_true_iff {α : Type u} [DecidableEq α]
    (r₁ r₂ : RegularExpression α) :
    beqRegExp r₁ r₂ = true ↔ r₁ = r₂ := by
  induction r₁ generalizing r₂ with
  | zero =>
    cases r₂ <;> simp [beqRegExp]
  | epsilon =>
    cases r₂ <;> simp [beqRegExp]
  | char a =>
    cases r₂ with
    | char b =>
      simp only [beqRegExp, decide_eq_true_eq]
      exact ⟨fun h ↦ by subst h; rfl, fun h ↦ by cases h; rfl⟩
    | _ => simp [beqRegExp]
  | plus a₁ a₂ ih₁ ih₂ =>
    cases r₂ with
    | plus b₁ b₂ =>
      simp only [RegularExpression.plus_def, beqRegExp, Bool.and_eq_true, ih₁, ih₂]
      exact ⟨fun ⟨h₁, h₂⟩ ↦ by subst h₁ h₂; rfl, fun h ↦ by cases h; exact ⟨rfl, rfl⟩⟩
    | _ => simp [beqRegExp]
  | comp a₁ a₂ ih₁ ih₂ =>
    cases r₂ with
    | comp b₁ b₂ =>
      simp only [RegularExpression.comp_def, beqRegExp, Bool.and_eq_true, ih₁, ih₂]
      exact ⟨fun ⟨h₁, h₂⟩ ↦ by subst h₁ h₂; rfl, fun h ↦ by cases h; exact ⟨rfl, rfl⟩⟩
    | _ => simp [beqRegExp]
  | star a ih =>
    cases r₂ with
    | star b =>
      simp only [beqRegExp, ih]
      exact ⟨fun h ↦ by subst h; rfl, fun h ↦ by cases h; rfl⟩
    | _ => simp [beqRegExp]

private def memRegExp {α : Type u} [DecidableEq α] (x : RegularExpression α) :
    List (RegularExpression α) → Bool
  | [] => false
  | y :: ys => beqRegExp x y || memRegExp x ys

private theorem memRegExp_eq_true_iff {α : Type u} [DecidableEq α]
    (x : RegularExpression α) (xs : List (RegularExpression α)) :
    memRegExp x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [memRegExp]
  | cons y ys ih =>
    simp only [memRegExp, Bool.or_eq_true, beqRegExp_eq_true_iff, ih, List.mem_cons]

private def eraseAllRegExp {α : Type u} [DecidableEq α] (x : RegularExpression α)
    (xs : List (RegularExpression α)) : List (RegularExpression α) :=
  xs.filter (fun y ↦ !beqRegExp x y)

private theorem mem_eraseAllRegExp_iff {α : Type u} [DecidableEq α]
    (x y : RegularExpression α) (xs : List (RegularExpression α)) :
    y ∈ eraseAllRegExp x xs ↔ y ∈ xs ∧ y ≠ x := by
  simp only [eraseAllRegExp, List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro ⟨hy, hfalse⟩
    refine ⟨hy, fun h ↦ ?_⟩
    subst h
    have ht : beqRegExp y y = true := (beqRegExp_eq_true_iff y y).mpr rfl
    rw [ht] at hfalse
    cases hfalse
  · rintro ⟨hy, hne⟩
    refine ⟨hy, ?_⟩
    cases h : beqRegExp x y with
    | false => rfl
    | true => exact False.elim (hne ((beqRegExp_eq_true_iff x y).mp h).symm)

/-- Computable list-based state for executing Algorithm 1. -/
structure CompWorklistState (α : Type u) where
  /-- Discovered states list $Q$. -/
  states : List (RegularExpression α)
  /-- Unprocessed working list $W$. -/
  work : List (RegularExpression α)
  /-- Accumulated transitions list $\delta$. -/
  trans : List (RegularExpression α × α × RegularExpression α)
  /-- Accumulated accepting states list $F$. -/
  accept : List (RegularExpression α)

namespace CompWorklistState

/-- Set-level interpretation of a computable worklist state. -/
def toWorklistState {α : Type u} (st : CompWorklistState α) : WorklistState α where
  states := {q | q ∈ st.states}
  work := {q | q ∈ st.work}
  trans := {t | t ∈ st.trans}
  accept := {q | q ∈ st.accept}

/-- Initial computable worklist state for input $r$. -/
def init {α : Type u} (r : RegularExpression α) : CompWorklistState α where
  states := [r]
  work := [r]
  trans := []
  accept := []

/-- One computable iteration of Algorithm 1 when the worklist is nonempty. -/
def step {α : Type u} [DecidableEq α] (st : CompWorklistState α) : CompWorklistState α :=
  match st.work with
  | [] => st
  | r' :: ws =>
    let T := outList r'
    let newStates := (T.map Prod.snd).filter (fun q ↦ !memRegExp q st.states)
    { states := newStates ++ st.states
      work := newStates ++ eraseAllRegExp r' ws
      trans := T.map (fun p ↦ (r', p.1, p.2)) ++ st.trans
      accept := if r'.matchEpsilon then r' :: st.accept else st.accept }

/-- Execute Algorithm 1 for `fuel` iterations. -/
def run {α : Type u} [DecidableEq α] : ℕ → CompWorklistState α → CompWorklistState α
  | 0, st => st
  | fuel + 1, st =>
    match st.work with
    | [] => st
    | _ :: _ => run fuel st.step

end CompWorklistState

/-- Computable Algorithm 1 `NFA(r)` executed with exact fuel `regexSize r + 1`. -/
def computeWorklist {α : Type u} [DecidableEq α] (r : RegularExpression α) :
    CompWorklistState α :=
  (CompWorklistState.init r).run (regexSize r + 1)

private theorem toWorklistState_init {α : Type u} (r : RegularExpression α) :
    (CompWorklistState.init r).toWorklistState = WorklistState.init r := by
  ext q <;> simp [CompWorklistState.toWorklistState, CompWorklistState.init, WorklistState.init]

private theorem toWorklistState_step {α : Type u} [DecidableEq α]
    (st : CompWorklistState α) {r' : RegularExpression α} {ws : List (RegularExpression α)}
    (hw : st.work = r' :: ws) :
    st.step.toWorklistState = st.toWorklistState.stepAt r' := by
  have hnew : ∀ q, q ∈ ((outList r').map Prod.snd).filter (fun q ↦ !memRegExp q st.states) ↔
      q ∈ Prod.snd '' out r' \ st.toWorklistState.states := by
    intro q
    simp only [List.mem_filter, List.mem_map, Bool.not_eq_true', Set.mem_sdiff, Set.mem_image]
    constructor
    · rintro ⟨⟨⟨a, q'⟩, hmem, rfl⟩, hnot⟩
      refine ⟨⟨(a, q'), mem_out_iff.mpr ((mem_outList_iff r' a q').mp hmem), rfl⟩, ?_⟩
      intro hqS
      have ht : memRegExp q' st.states = true := (memRegExp_eq_true_iff q' st.states).mpr hqS
      rw [ht] at hnot
      cases hnot
    · rintro ⟨⟨⟨a, q'⟩, hout, rfl⟩, hnot⟩
      refine ⟨⟨(a, q'), (mem_outList_iff r' a q').mpr (mem_out_iff.mp hout), rfl⟩, ?_⟩
      cases hm : memRegExp q' st.states with
      | false => rfl
      | true => exact False.elim (hnot ((memRegExp_eq_true_iff q' st.states).mp hm))
  ext x
  · change x ∈ st.step.states ↔ x ∈ (st.toWorklistState.stepAt r').states
    simp only [CompWorklistState.step, hw, List.mem_append, hnew, WorklistState.stepAt,
      Set.mem_union, or_comm]
    rfl
  · change x ∈ st.step.work ↔ x ∈ (st.toWorklistState.stepAt r').work
    simp only [CompWorklistState.step, hw, List.mem_append, hnew, mem_eraseAllRegExp_iff,
      WorklistState.stepAt, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (h | ⟨hxws, hne⟩)
      · exact Or.inr h
      · refine Or.inl ⟨?_, hne⟩
        change x ∈ st.work
        rw [hw]
        exact List.mem_cons_of_mem r' hxws
    · rintro (⟨hxw, hne⟩ | h)
      · change x ∈ st.work at hxw
        rw [hw] at hxw
        rcases List.mem_cons.mp hxw with rfl | hxws
        · exact False.elim (hne rfl)
        · exact Or.inr ⟨hxws, hne⟩
      · exact Or.inl h
  · change x ∈ st.step.trans ↔ x ∈ (st.toWorklistState.stepAt r').trans
    rcases x with ⟨q, a, q'⟩
    simp only [CompWorklistState.step, hw, List.mem_append, List.mem_map, WorklistState.stepAt,
      Set.mem_union, Set.mem_image]
    constructor
    · rintro (⟨⟨b, t⟩, hmem, hmk⟩ | htr)
      · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hmk
        exact Or.inr ⟨(b, t), mem_out_iff.mpr ((mem_outList_iff r' b t).mp hmem), rfl⟩
      · exact Or.inl htr
    · rintro (htr | ⟨⟨b, t⟩, hout, hmk⟩)
      · exact Or.inr htr
      · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hmk
        exact Or.inl ⟨(b, t), (mem_outList_iff r' b t).mpr (mem_out_iff.mp hout), rfl⟩
  · change x ∈ st.step.accept ↔ x ∈ (st.toWorklistState.stepAt r').accept
    simp only [CompWorklistState.step, hw, WorklistState.stepAt]
    by_cases heps : AcceptsEmpty r'
    · have hm : r'.matchEpsilon = true := (acceptsEmpty_iff_matchEpsilon r').mp heps
      simp only [hm, heps, ↓reduceIte, List.mem_cons, Set.mem_insert_iff]
      rfl
    · have hm : r'.matchEpsilon = false := by
        cases h : r'.matchEpsilon with
        | false => rfl
        | true => exact False.elim (heps ((acceptsEmpty_iff_matchEpsilon r').mpr h))
      simp only [hm, heps, Bool.false_eq_true, ↓reduceIte]
      rfl

private theorem run_reaches_worklistSteps {α : Type u} [DecidableEq α] {r : RegularExpression α} :
    ∀ (fuel : ℕ) (st : CompWorklistState α),
      WorklistInvariant r st.toWorklistState →
      (reachableSet r).ncard - (st.toWorklistState.states \ st.toWorklistState.work).ncard ≤ fuel →
      ∃ m, WorklistSteps m st.toWorklistState (st.run fuel).toWorklistState ∧
        (st.run fuel).toWorklistState.work = ∅ := by
  intro fuel
  induction fuel with
  | zero =>
    intro st hinv hfuel
    cases hw : st.work with
    | nil =>
      refine ⟨0, WorklistSteps.zero _, ?_⟩
      simp only [CompWorklistState.run, CompWorklistState.toWorklistState, hw, List.not_mem_nil]
      rfl
    | cons r' ws =>
      exfalso
      have hr' : r' ∈ st.toWorklistState.work := by
        change r' ∈ st.work
        rw [hw]
        exact List.mem_cons_self
      have hstep_le :
          ((st.toWorklistState.stepAt r').states \ (st.toWorklistState.stepAt r').work).ncard ≤
            (reachableSet r).ncard :=
        Set.ncard_le_ncard
          (Set.sdiff_subset.trans (worklistInvariant_stepAt hinv hr').states_subset)
          (reachableSet_finite r)
      rw [ncard_processed_stepAt hinv hr'] at hstep_le
      lia
  | succ k ih =>
    intro st hinv hfuel
    cases hw : st.work with
    | nil =>
      refine ⟨0, ?_, ?_⟩
      · simp only [CompWorklistState.run, hw]
        exact WorklistSteps.zero _
      · simp only [CompWorklistState.run, hw, CompWorklistState.toWorklistState, List.not_mem_nil]
        rfl
    | cons r' ws =>
      have hr' : r' ∈ st.toWorklistState.work := by
        change r' ∈ st.work
        rw [hw]
        exact List.mem_cons_self
      have hstep_eq : st.step.toWorklistState = st.toWorklistState.stepAt r' :=
        toWorklistState_step st hw
      have hinv' : WorklistInvariant r st.step.toWorklistState := by
        rw [hstep_eq]
        exact worklistInvariant_stepAt hinv hr'
      have hfuel' :
          (reachableSet r).ncard -
            (st.step.toWorklistState.states \ st.step.toWorklistState.work).ncard ≤ k := by
        rw [hstep_eq, ncard_processed_stepAt hinv hr']
        lia
      obtain ⟨m, hsteps, hterm⟩ := ih st.step hinv' hfuel'
      refine ⟨m + 1, ?_, ?_⟩
      · simpa only [CompWorklistState.run, hw] using
          WorklistSteps.succ ⟨r', hr', hstep_eq⟩ hsteps
      · simpa only [CompWorklistState.run, hw] using hterm

/-- Total correctness of the computable realization `computeWorklist` of Algorithm 1:
it terminates with empty worklist, computes the exact state set $RS(r)$, accepting set, and
transition relation of $M_r$, and yields an NFA accepting $\mathcal{L}(r)$. -/
theorem computeWorklist_correct {α : Type u} [DecidableEq α] (r : RegularExpression α) :
    (computeWorklist r).toWorklistState.work = ∅ ∧
    (computeWorklist r).toWorklistState.states = reachableSet r ∧
    (computeWorklist r).toWorklistState.accept = {q | q ∈ reachableSet r ∧ AcceptsEmpty q} ∧
    (computeWorklist r).toWorklistState.trans =
      {t | t.1 ∈ reachableSet r ∧ Derives t.1 t.2.1 t.2.2} ∧
    ∃ hr : r ∈ (computeWorklist r).toWorklistState.states,
      language ((computeWorklist r).toWorklistState.toNFA r hr) = r.matches' := by
  have hinv0 : WorklistInvariant r (CompWorklistState.init r).toWorklistState := by
    rw [toWorklistState_init]
    exact worklistInvariant_init r
  have hfuel :
      (reachableSet r).ncard -
        ((CompWorklistState.init r).toWorklistState.states \
          (CompWorklistState.init r).toWorklistState.work).ncard ≤ regexSize r + 1 := by
    exact (Nat.sub_le _ _).trans (ncard_reachableSet_le r)
  obtain ⟨m, hsteps, hterm⟩ := run_reaches_worklistSteps (regexSize r + 1) _ hinv0 hfuel
  have hinvF : WorklistInvariant r (computeWorklist r).toWorklistState :=
    (worklistSteps_invariant_and_ncard hinv0 hsteps).1
  obtain ⟨hstates, haccept, htrans, _, hlang⟩ := worklist_terminal_correct hinvF hterm
  exact ⟨hterm, hstates, haccept, htrans, hinvF.start_mem, hlang⟩

/-! ### Worked Paper Examples, Sharpness, and Non-Vacuity Witnesses -/

/-- Tightness of Theorem 4.7 (, `main.tex:580`): for a single symbol $a$,
$RS(a) = \{a, \varepsilon\}$ has cardinality $2 = |a| + 1$. -/
theorem ncard_reachableSet_char_eq {α : Type u} (a : α) :
    (reachableSet (.char a)).ncard = regexSize (.char a) + 1 := by
  have hset : reachableSet (.char a) = {.char a, (1 : RegularExpression α)} := by
    ext r'
    constructor
    · intro h
      rw [mem_reachableSet_iff] at h
      induction h with
      | refl => exact Or.inl rfl
      | step _ hder ih =>
        rcases ih with rfl | rfl
        · exact Or.inr ((derives_char_iff a _ _).mp hder).2
        · exact False.elim (not_derives_one _ _ hder)
    · rintro (rfl | rfl)
      · exact mem_reachableSet_self (.char a)
      · exact mem_reachableSet_step (mem_reachableSet_self (.char a)) (Derives.char a)
  have hne : (.char a : RegularExpression α) ≠ 1 := by
    intro h
    cases h
  rw [hset, Set.ncard_pair hne, regexSize_char]

/-- The paper's running example $r = (abb + a)^*$ over a two-letter alphabet `Bool`
(`false` = $a$, `true` = $b$, `main.tex:406, 502-510, 563-567`). -/
def exampleRegex : RegularExpression Bool :=
  (RegularExpression.char false *
    (RegularExpression.char true * RegularExpression.char true) +
    RegularExpression.char false).star

/-- Verification of the four acceptance examples in Section 4.1 (`main.tex:371-378`). -/
theorem paper_acceptsEmpty_examples :
    AcceptsEmpty ((1 : RegularExpression Bool) * (RegularExpression.char false).star) ∧
    ¬AcceptsEmpty (RegularExpression.char false + RegularExpression.char true) ∧
    AcceptsEmpty (RegularExpression.char false * RegularExpression.char true +
      (RegularExpression.char true +
        RegularExpression.char false * RegularExpression.char true).star) ∧
    ¬AcceptsEmpty ((RegularExpression.char false * RegularExpression.char true) *
      (RegularExpression.char true +
        RegularExpression.char false * RegularExpression.char true).star) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact AcceptsEmpty.comp AcceptsEmpty.epsilon (AcceptsEmpty.star _)
  · rw [acceptsEmpty_add_iff]
    rintro (h | h) <;> cases h
  · exact AcceptsEmpty.plus_right (AcceptsEmpty.star _)
  · rw [acceptsEmpty_mul_iff]
    rintro ⟨h, _⟩
    rw [acceptsEmpty_mul_iff] at h
    exact not_acceptsEmpty_char false h.1

/-- Verification of the running example `r = (abb + a)*` (`main.tex:406, 502-510, 563-567`):
`|r| = 8`, `r --a--> (ε · (b · b)) · r`, `abba ∈ L(r)`, and `|RS(r)| = 4 ≤ |r| + 1`. -/
theorem paper_running_example :
    regexSize exampleRegex = 8 ∧
    Derives exampleRegex false
      ((1 * (RegularExpression.char true * RegularExpression.char true)) * exampleRegex) ∧
    [false, true, true, false] ∈ exampleRegex.matches' ∧
    (reachableSet exampleRegex).ncard = 4 := by
  let q₀ : RegularExpression Bool := exampleRegex
  let q₁ : RegularExpression Bool :=
    (1 * (RegularExpression.char true * RegularExpression.char true)) * exampleRegex
  let q₂ : RegularExpression Bool := (1 * RegularExpression.char true) * exampleRegex
  let q₃ : RegularExpression Bool := 1 * exampleRegex
  have h01 : Derives q₀ false q₁ :=
    Derives.star (Derives.plus_left (Derives.comp_left (Derives.char false)))
  have h03 : Derives q₀ false q₃ :=
    Derives.star (Derives.plus_right (Derives.char false))
  have h12 : Derives q₁ true q₂ :=
    Derives.comp_left
      (Derives.comp_right AcceptsEmpty.epsilon (Derives.comp_left (Derives.char true)))
  have h23 : Derives q₂ true q₃ :=
    Derives.comp_left (Derives.comp_right AcceptsEmpty.epsilon (Derives.char true))
  have h33 : Derives q₃ false q₃ :=
    Derives.comp_right AcceptsEmpty.epsilon h03
  have hmem_abba : [false, true, true, false] ∈ exampleRegex.matches' := by
    rw [mem_matches'_iff_exists_mTr_acceptsEmpty]
    refine ⟨q₃,
      .stepL (regexLTS_tr_iff.mpr h01)
        (.stepL (regexLTS_tr_iff.mpr h12)
          (.stepL (regexLTS_tr_iff.mpr h23)
            (.stepL (regexLTS_tr_iff.mpr h33) .refl))), ?_⟩
    exact AcceptsEmpty.comp AcceptsEmpty.epsilon (AcceptsEmpty.star _)
  have hRS : reachableSet exampleRegex = {q₀, q₁, q₂, q₃} := by
    ext x
    constructor
    · intro hx
      rw [mem_reachableSet_iff] at hx
      induction hx with
      | refl => exact Or.inl rfl
      | step _ hder ih =>
        rcases ih with rfl | rfl | rfl | rfl
        · obtain ⟨r'', hder', rfl⟩ := derives_star_iff.mp hder
          rcases derives_add_iff.mp hder' with hleft | hright
          · rcases derives_mul_iff.mp hleft with ⟨r₁', hch, rfl⟩ | ⟨heps, _⟩
            · obtain ⟨_, rfl⟩ := (derives_char_iff false _ _).mp hch
              exact Or.inr (Or.inl rfl)
            · exact False.elim (not_acceptsEmpty_char false heps)
          · obtain ⟨_, rfl⟩ := (derives_char_iff false _ _).mp hright
            exact Or.inr (Or.inr (Or.inr rfl))
        · rcases derives_mul_iff.mp hder with ⟨r₁', h1, rfl⟩ | ⟨heps, _⟩
          · rcases derives_mul_iff.mp h1 with ⟨_, h0, _⟩ | ⟨_, hbb⟩
            · exact False.elim (not_derives_one _ _ h0)
            · rcases derives_mul_iff.mp hbb with ⟨r₂', hch, rfl⟩ | ⟨heps, _⟩
              · obtain ⟨_, rfl⟩ := (derives_char_iff true _ _).mp hch
                exact Or.inr (Or.inr (Or.inl rfl))
              · exact False.elim (not_acceptsEmpty_char true heps)
          · rw [acceptsEmpty_mul_iff] at heps
            rw [acceptsEmpty_mul_iff] at heps
            exact False.elim (not_acceptsEmpty_char true heps.2.1)
        · rcases derives_mul_iff.mp hder with ⟨r₁', h1, rfl⟩ | ⟨heps, _⟩
          · rcases derives_mul_iff.mp h1 with ⟨_, h0, _⟩ | ⟨_, hb⟩
            · exact False.elim (not_derives_one _ _ h0)
            · obtain ⟨_, rfl⟩ := (derives_char_iff true _ _).mp hb
              exact Or.inr (Or.inr (Or.inr rfl))
          · rw [acceptsEmpty_mul_iff] at heps
            exact False.elim (not_acceptsEmpty_char true heps.2)
        · rcases derives_mul_iff.mp hder with ⟨_, h0, _⟩ | ⟨_, hstar⟩
          · exact False.elim (not_derives_one _ _ h0)
          · obtain ⟨r'', hder', rfl⟩ := derives_star_iff.mp hstar
            rcases derives_add_iff.mp hder' with hleft | hright
            · rcases derives_mul_iff.mp hleft with ⟨r₁', hch, rfl⟩ | ⟨heps, _⟩
              · obtain ⟨_, rfl⟩ := (derives_char_iff false _ _).mp hch
                exact Or.inr (Or.inl rfl)
              · exact False.elim (not_acceptsEmpty_char false heps)
            · obtain ⟨_, rfl⟩ := (derives_char_iff false _ _).mp hright
              exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact mem_reachableSet_self q₀
      · exact mem_reachableSet_step (mem_reachableSet_self q₀) h01
      · exact mem_reachableSet_step (mem_reachableSet_step (mem_reachableSet_self q₀) h01) h12
      · exact mem_reachableSet_step (mem_reachableSet_self q₀) h03
  have hcard4 : (reachableSet exampleRegex).ncard = 4 := by
    rw [hRS]
    have h01_ne : q₀ ≠ q₁ := by intro h; dsimp only [q₀, q₁, exampleRegex] at h; cases h
    have h02_ne : q₀ ≠ q₂ := by intro h; dsimp only [q₀, q₂, exampleRegex] at h; cases h
    have h03_ne : q₀ ≠ q₃ := by intro h; dsimp only [q₀, q₃, exampleRegex] at h; cases h
    have h12_ne : q₁ ≠ q₂ := by intro h; dsimp only [q₁, q₂] at h; cases h
    have h13_ne : q₁ ≠ q₃ := by intro h; dsimp only [q₁, q₃] at h; cases h
    have h23_ne : q₂ ≠ q₃ := by intro h; dsimp only [q₂, q₃] at h; cases h
    rw [Set.ncard_insert_of_notMem (by simp [h01_ne, h02_ne, h03_ne]),
      Set.ncard_insert_of_notMem (by simp [h12_ne, h13_ne]),
      Set.ncard_pair h23_ne]
  have hsize : regexSize exampleRegex = 8 := by
    simp only [exampleRegex, regexSize_star, regexSize_add, regexSize_mul, regexSize_char]
  exact ⟨hsize, h01, hmem_abba, hcard4⟩

/-- Non-degenerate joint non-vacuity witness exercising NFAs, DFAs (`IsDeterministicNFA`),
NFA-$\varepsilon$s (`epsElimNFA`), Kleene's Theorem, the SOS NFA $M_r$, and `computeWorklist`
on a two-symbol alphabet `Bool` with a nontrivial language distinguishing accepted and rejected
words. -/
theorem automata_nonvacuity_witness :
    ∃ (M : εNA.FinAcc Bool Bool),
      M.start = {false} ∧
      [false, true] ∈ language M ∧
      [true, false] ∉ language M ∧
      language (epsElimNFA M) = language M ∧
      IsDeterministicNFA (subsetDFA (epsElimNFA M)).toNAFinAcc ∧
      IsRegularLanguage (language M) := by
  let M : εNA.FinAcc Bool Bool :=
    { Tr := fun q μ q' ↦
        (q = false ∧ μ = some false ∧ q' = false) ∨
        (q = false ∧ μ = none ∧ q' = true) ∨
        (q = true ∧ μ = some true ∧ q' = true)
      start := {false}
      accept := {true} }
  have hacc : [false, true] ∈ language M := by
    rw [mem_language_enfa_iff]
    refine ⟨false, Set.mem_singleton false, ?_⟩
    exact enfaAcceptsFrom.step_char (Or.inl ⟨rfl, rfl, rfl⟩)
      (enfaAcceptsFrom.step_eps (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
        (enfaAcceptsFrom.step_char (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
          (enfaAcceptsFrom.accept_nil (Set.mem_singleton true))))
  have hno_from_true : ∀ w, enfaAcceptsFrom M true w → ∀ a ∈ w, a = true := by
    intro w h
    suffices ∀ q u, enfaAcceptsFrom M q u → q = true → ∀ a ∈ u, a = true from this true w h rfl
    intro q u hq
    induction hq with
    | accept_nil _ =>
      intro _ a ha
      cases ha
    | step_char htr _ ih =>
      intro heq a ha
      subst heq
      rcases htr with ⟨hfalse, _, _⟩ | ⟨hfalse, _, _⟩ | ⟨_, htrue, hq'⟩
      · cases hfalse
      · cases hfalse
      · cases htrue
        rcases List.mem_cons.mp ha with rfl | hmem
        · rfl
        · exact ih hq' a hmem
    | step_eps htr _ _ =>
      intro heq
      subst heq
      rcases htr with ⟨hfalse, _, _⟩ | ⟨hfalse, _, _⟩ | ⟨_, hnone, _⟩
      · cases hfalse
      · cases hfalse
      · cases hnone
  have hrej : [true, false] ∉ language M := by
    rw [mem_language_enfa_iff]
    rintro ⟨q, hq, h⟩
    obtain rfl := Set.mem_singleton_iff.mp hq
    suffices ∀ s w, enfaAcceptsFrom M s w → w = [true, false] → False from this false _ h rfl
    intro s w hsw
    induction hsw with
    | accept_nil _ => intro hw; cases hw
    | step_char htr hrest _ =>
      intro hw
      cases hw
      rcases htr with ⟨_, hfalse, _⟩ | ⟨_, hnone, _⟩ | ⟨_, _, rfl⟩
      · cases hfalse
      · cases hnone
      · have hft := hno_from_true [false] hrest false List.mem_cons_self
        cases hft
    | step_eps _ _ ih => exact ih
  have hreg : IsRegularLanguage (language M) := by
    rw [← epsElimNFA_language M, ← subsetDFA_language (epsElimNFA M)]
    exact dfa_language_isRegular (subsetDFA (epsElimNFA M))
  exact ⟨M, rfl, hacc, hrej, epsElimNFA_language M,
    da_toNAFinAcc_isDeterministic (subsetDFA (epsElimNFA M)), hreg⟩

end Papers.arxiv_2002_07562
