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

public import Cslib.Computability.Automata.DA.ToNA
public import Cslib.Computability.Automata.EpsilonNA.Basic
public import Cslib.Computability.Automata.NA.ToDA
public import Cslib.Computability.Languages.RegularLanguage
public import Mathlib.Computability.RegularExpressions

/-!
# Languages, Regular Expressions, and Finite Automata (`arXiv:2002.07562`, Section 2)

This module formalizes Section 2 of Rance Cleaveland, *Better Automata through Process Algebra*
(`arXiv:2002.07562`), connecting the paper's definitions of languages, Kleene closure, regular
expressions, NFAs, DFAs, and NFA-$\varepsilon$s to canonical `Mathlib` and `Cslib` carriers.

## Main definitions

- `Papers.arxiv_2002_07562.KleeneClosure`: inductive Kleene closure (Definition 2.2(2)).
- `Papers.arxiv_2002_07562.IsRegularLanguage`: regularity via regular expressions
  (Definition 2.4, ).
- `Papers.arxiv_2002_07562.nfaAcceptsFrom`: word acceptance from a state of an NFA
  (Definition 2.6, ).
- `Papers.arxiv_2002_07562.IsDeterministicNFA`: deterministic transition-relation condition on
  an NFA (Definition 2.7).
- `Papers.arxiv_2002_07562.enfaAcceptsFrom`: word acceptance from a state of an
  NFA-$\varepsilon$ (Definition 2.9).
- `Papers.arxiv_2002_07562.subsetDFA`, `Papers.arxiv_2002_07562.epsElimNFA`: subset
  construction $D(M)$ and single-start-preserving $\varepsilon$-elimination $N(M)$.

## Main results

- `Papers.arxiv_2002_07562.kleeneClosure_eq_kstar`: equivalence of the inductive Kleene closure
  with `Mathlib`'s `Language.kstar`.
- `Papers.arxiv_2002_07562.isRegularLanguage_iff_isRegular`: equivalence with
  `Language.IsRegular`.
- `Papers.arxiv_2002_07562.subsetDFA_language`,
  `Papers.arxiv_2002_07562.fa_equivalence_nfa_to_dfa`: Theorem 2.10(1).
- `Papers.arxiv_2002_07562.epsElimNFA_language`,
  `Papers.arxiv_2002_07562.fa_equivalence_enfa_to_nfa`: Theorem 2.10(2).
-/

public section

namespace Papers.arxiv_2002_07562

open Cslib.Automata Cslib.Automata.Acceptor
open scoped Computability

universe u v

/-! ### Section 2.1–2.2: Languages, Kleene Closure, and Regular Expressions -/

/-- Inductive definition of the Kleene closure $L^*$ of a language $L \subseteq \Sigma^*$
(Definition 2.2(2), `main.tex:140-145`): $\varepsilon \in L^*$, and if $w_1 \in L$ and
$w_2 \in L^*$ then $w_1 \cdot w_2 \in L^*$. -/
inductive KleeneClosure {α : Type u} (L : Language α) : List α → Prop where
  /-- The empty word belongs to $L^*$. -/
  | nil : KleeneClosure L []
  /-- Prepending a word of $L$ to a word of $L^*$ remains in $L^*$. -/
  | cons {w₁ w₂ : List α} : w₁ ∈ L → KleeneClosure L w₂ → KleeneClosure L (w₁ ++ w₂)

/-- The inductive Kleene closure of Definition 2.2(2) coincides with `Mathlib`'s `L∗`. -/
theorem kleeneClosure_eq_kstar {α : Type u} (L : Language α) :
    {w : List α | KleeneClosure L w} = L∗ := by
  ext w
  constructor
  · intro hw
    induction hw with
    | nil => exact Language.nil_mem_kstar L
    | cons h₁ _ ih =>
      obtain ⟨ws, rfl, hws⟩ := ih
      exact ⟨_ :: ws, rfl, List.forall_mem_cons.mpr ⟨h₁, hws⟩⟩
  · rintro ⟨ws, rfl, hws⟩
    induction ws with
    | nil => exact KleeneClosure.nil
    | cons w₁ ws ih =>
      have hcons := List.forall_mem_cons.mp hws
      exact KleeneClosure.cons hcons.1 (ih hcons.2)

/-- A language $L \subseteq \Sigma^*$ is regular if there is a regular expression $r$ over $\Sigma$
such that $\mathcal{L}(r) = L$ (Definition 2.4, , `main.tex:195`). -/
def IsRegularLanguage {α : Type u} (L : Language α) : Prop :=
  ∃ r : RegularExpression α, r.matches' = L

/-- Characterization of `IsRegularLanguage` as matching some regular expression. -/
theorem isRegularLanguage_iff {α : Type u} {L : Language α} :
    IsRegularLanguage L ↔ ∃ r : RegularExpression α, r.matches' = L := by
  exact Iff.rfl

/-- Over a finite alphabet, `IsRegularLanguage` agrees with `Mathlib`'s `Language.IsRegular`. -/
theorem isRegularLanguage_iff_isRegular {α : Type u} [Finite α] (L : Language α) :
    IsRegularLanguage L ↔ L.IsRegular := by
  rw [Cslib.Language.IsRegular.iff_regex]
  exact exists_congr fun _ ↦ eq_comm

/-! ### Section 2.3: NFAs, DFAs, and NFA-$\varepsilon$s -/

/-- Recursive word acceptance from a state $q$ of an NFA $M$ (Definition 2.6,
, `main.tex:224-228`): $M$ accepts $\varepsilon$ from $q$ iff
$q \in F$, and $M$ accepts $a w'$ from $q$ iff there exists $(q, a, q') \in \delta$ such that
$M$ accepts $w'$ from $q'$. -/
def nfaAcceptsFrom {Q : Type v} {α : Type u} (M : NA.FinAcc Q α) : Q → List α → Prop
  | q, [] => q ∈ M.accept
  | q, a :: w' => ∃ q', M.Tr q a q' ∧ nfaAcceptsFrom M q' w'

@[simp]
theorem nfaAcceptsFrom_nil {Q : Type v} {α : Type u} (M : NA.FinAcc Q α) (q : Q) :
    nfaAcceptsFrom M q [] ↔ q ∈ M.accept :=
  Iff.rfl

theorem nfaAcceptsFrom_cons {Q : Type v} {α : Type u} (M : NA.FinAcc Q α)
    (q : Q) (a : α) (w' : List α) :
    nfaAcceptsFrom M q (a :: w') ↔ ∃ q', M.Tr q a q' ∧ nfaAcceptsFrom M q' w' :=
  Iff.rfl

/-- Acceptance from state `q` in an NFA holds iff some multistep transition reaches an accepting
state. -/
theorem nfaAcceptsFrom_iff_exists_mTr {Q : Type v} {α : Type u} (M : NA.FinAcc Q α)
    (q : Q) (w : List α) :
    nfaAcceptsFrom M q w ↔ ∃ q' ∈ M.accept, M.MTr q w q' := by
  induction w generalizing q with
  | nil =>
    simp only [nfaAcceptsFrom_nil, Cslib.LTS.MTr.nil_iff, exists_eq_right']
  | cons a w' ih =>
    simp only [nfaAcceptsFrom_cons, ih, Cslib.LTS.MTr.cons_iff]
    constructor
    · rintro ⟨q₁, htr, q', hacc, hmtr⟩
      exact ⟨q', hacc, q₁, htr, hmtr⟩
    · rintro ⟨q', hacc, q₁, htr, hmtr⟩
      exact ⟨q₁, htr, q', hacc, hmtr⟩

/-- The `Cslib` language of an NFA is the union of words accepted from its initial states. -/
theorem mem_language_nfa_iff {Q : Type v} {α : Type u} (M : NA.FinAcc Q α) (w : List α) :
    w ∈ language M ↔ ∃ q ∈ M.start, nfaAcceptsFrom M q w := by
  simp only [mem_language, Accepts, nfaAcceptsFrom_iff_exists_mTr]

/-- For an NFA with a single initial state $q_I$ (Definition 2.6, ,
`main.tex:230-233`), `language M` equals $\{ w \in \Sigma^* \mid M \text{ accepts } w \text{ from }
q_I \}$. -/
theorem language_eq_nfaAcceptsFrom {Q : Type v} {α : Type u} (M : NA.FinAcc Q α) {qI : Q}
    (hstart : M.start = {qI}) :
    language M = {w : List α | nfaAcceptsFrom M qI w} := by
  ext w
  rw [mem_language_nfa_iff, hstart]
  simp only [Set.mem_singleton_iff, exists_eq_left]
  rfl

/-- An NFA is a deterministic finite automaton (DFA) if for every state $q$ and symbol $a$ there
exists a unique state $q'$ such that $(q, a, q') \in \delta$ (Definition 2.7, `main.tex:239-241`).
-/
def IsDeterministicNFA {Q : Type v} {α : Type u} (M : NA.FinAcc Q α) : Prop :=
  ∀ q : Q, ∀ a : α, ∃! q' : Q, M.Tr q a q'

/-- Viewing a `Cslib.Automata.DA.FinAcc` as an NFA yields a deterministic NFA. -/
theorem da_toNAFinAcc_isDeterministic {Q : Type v} {α : Type u} (D : DA.FinAcc Q α) :
    IsDeterministicNFA D.toNAFinAcc := by
  intro q a
  exact ⟨D.tr q a, rfl, fun _ h ↦ h.symm⟩

/-- Viewing a `Cslib.Automata.DA.FinAcc` as an NFA has singleton start set `{D.start}`. -/
@[simp]
theorem da_toNAFinAcc_start {Q : Type v} {α : Type u} (D : DA.FinAcc Q α) :
    D.toNAFinAcc.start = {D.start} :=
  rfl

/-- Viewing a `Cslib.Automata.DA.FinAcc` as an NFA preserves its language. -/
theorem da_toNAFinAcc_language {Q : Type v} {α : Type u} (D : DA.FinAcc Q α) :
    language D.toNAFinAcc = language D :=
  DA.FinAcc.toNAFinAcc_language_eq

/-- Convert a deterministic single-start NFA (Definition 2.7) into a functional
`Cslib.Automata.DA.FinAcc`. -/
noncomputable def toDAFinAccOfDeterministic {Q : Type v} {α : Type u}
    (M : NA.FinAcc Q α) (qI : Q) (hdet : IsDeterministicNFA M) : DA.FinAcc Q α where
  tr q a := (hdet q a).choose
  start := qI
  accept := M.accept

/-- The functional DFA extracted from a deterministic single-start NFA accepts the same language
as the original NFA. -/
theorem toDAFinAccOfDeterministic_language {Q : Type v} {α : Type u}
    (M : NA.FinAcc Q α) {qI : Q} (hstart : M.start = {qI}) (hdet : IsDeterministicNFA M) :
    language (toDAFinAccOfDeterministic M qI hdet) = language M := by
  have htr : ∀ q a q', (toDAFinAccOfDeterministic M qI hdet).toNAFinAcc.Tr q a q' ↔ M.Tr q a q' :=
    fun q a q' ↦ by
      constructor
      · intro h
        have hspec := (hdet q a).choose_spec.1
        change (hdet q a).choose = q' at h
        rwa [← h]
      · intro h
        exact ((hdet q a).choose_spec.2 q' h).symm
  have hmtr : ∀ q w q',
      (toDAFinAccOfDeterministic M qI hdet).toNAFinAcc.MTr q w q' ↔ M.MTr q w q' := by
    intro q w q'
    induction w generalizing q with
    | nil => simp only [Cslib.LTS.MTr.nil_iff]
    | cons a w' ih =>
      simp only [Cslib.LTS.MTr.cons_iff, htr, ih]
  rw [← DA.FinAcc.toNAFinAcc_language_eq]
  ext w
  simp only [mem_language, Accepts, da_toNAFinAcc_start, hstart, Set.mem_singleton_iff,
    exists_eq_left, hmtr]
  rfl

/-- Inductive word acceptance from a state $q$ of an NFA-$\varepsilon$ (Definition 2.9,
`main.tex:264-283`). -/
inductive enfaAcceptsFrom {Q : Type v} {α : Type u} (M : εNA.FinAcc Q α) :
    Q → List α → Prop where
  /-- If $q \in F$, then $M$ accepts $\varepsilon$ from $q$. -/
  | accept_nil {q : Q} : q ∈ M.accept → enfaAcceptsFrom M q []
  /-- If $(q, a, q') \in \delta$ and $M$ accepts $w'$ from $q'$, then $M$ accepts $a w'$
  from $q$. -/
  | step_char {q q' : Q} {a : α} {w' : List α} :
      M.Tr q (some a) q' → enfaAcceptsFrom M q' w' → enfaAcceptsFrom M q (a :: w')
  /-- If $(q, \varepsilon, q') \in \delta$ and $M$ accepts $w$ from $q'$, then $M$ accepts $w$
  from $q$. -/
  | step_eps {q q' : Q} {w : List α} :
      M.Tr q none q' → enfaAcceptsFrom M q' w → enfaAcceptsFrom M q w

/-- Acceptance from state `q` in an NFA-$\varepsilon$ matches `Cslib`'s multistep run
characterization via `List.reduceOption`. -/
theorem enfaAcceptsFrom_iff_exists_mTr {Q : Type v} {α : Type u} (M : εNA.FinAcc Q α)
    (q : Q) (w : List α) :
    enfaAcceptsFrom M q w ↔
      ∃ t ∈ M.accept, ∃ μs : List (Option α), μs.reduceOption = w ∧ M.MTr q μs t := by
  constructor
  · intro h
    induction h with
    | accept_nil hacc =>
      exact ⟨_, hacc, [], rfl, .refl⟩
    | step_char htr _ ih =>
      obtain ⟨t, ht, μs, rfl, hmtr⟩ := ih
      exact ⟨t, ht, some _ :: μs, rfl, .stepL htr hmtr⟩
    | step_eps htr _ ih =>
      obtain ⟨t, ht, μs, rfl, hmtr⟩ := ih
      exact ⟨t, ht, none :: μs, rfl, .stepL htr hmtr⟩
  · rintro ⟨t, ht, μs, rfl, hmtr⟩
    induction hmtr with
    | refl => exact enfaAcceptsFrom.accept_nil ht
    | @stepL s₁ μ s₂ μs' s₃ htr _ ih =>
      cases μ with
      | none => exact enfaAcceptsFrom.step_eps htr (ih ht)
      | some a => exact enfaAcceptsFrom.step_char htr (ih ht)

/-- The `Cslib` language of an NFA-$\varepsilon$ is the union of words accepted from its initial
states. -/
theorem mem_language_enfa_iff {Q : Type v} {α : Type u} (M : εNA.FinAcc Q α) (w : List α) :
    w ∈ language M ↔ ∃ q ∈ M.start, enfaAcceptsFrom M q w := by
  rw [εNA.FinAcc.mem_language_iff]
  exact exists_congr fun q ↦ and_congr_right fun _ ↦ (enfaAcceptsFrom_iff_exists_mTr M q w).symm

/-- For an NFA-$\varepsilon$ with a single initial state $q_I$ (Definition 2.9, `main.tex:278-282`),
`language M` equals $\{ w \in \Sigma^* \mid M \text{ accepts } w \text{ from } q_I \}$. -/
theorem language_eq_enfaAcceptsFrom {Q : Type v} {α : Type u} (M : εNA.FinAcc Q α) {qI : Q}
    (hstart : M.start = {qI}) :
    language M = {w : List α | enfaAcceptsFrom M qI w} := by
  ext w
  rw [mem_language_enfa_iff, hstart]
  simp only [Set.mem_singleton_iff, exists_eq_left]
  rfl

/-- View an NFA as an NFA-$\varepsilon$ with no $\varepsilon$-transitions (`main.tex:287`). -/
def nfaToNoEpsENFA {Q : Type v} {α : Type u} (M : NA.FinAcc Q α) : εNA.FinAcc Q α where
  Tr q μ q' := match μ with
    | none => False
    | some a => M.Tr q a q'
  start := M.start
  accept := M.accept

/-- `nfaToNoEpsENFA` preserves the initial state set. -/
@[simp]
theorem nfaToNoEpsENFA_start {Q : Type v} {α : Type u} (M : NA.FinAcc Q α) :
    (nfaToNoEpsENFA M).start = M.start := by
  rfl

/-- `nfaToNoEpsENFA` has no $\varepsilon$-transitions. -/
theorem nfaToNoEpsENFA_no_eps {Q : Type v} {α : Type u} (M : NA.FinAcc Q α) (q q' : Q) :
    ¬(nfaToNoEpsENFA M).Tr q none q' := by
  exact id

/-- Viewing an NFA as an NFA-$\varepsilon$ with no $\varepsilon$-transitions preserves its
language (`main.tex:287`). -/
theorem nfaToNoEpsENFA_language {Q : Type v} {α : Type u} (M : NA.FinAcc Q α) :
    language (nfaToNoEpsENFA M) = language M := by
  have hacc : ∀ q w, enfaAcceptsFrom (nfaToNoEpsENFA M) q w ↔ nfaAcceptsFrom M q w := by
    intro q w
    constructor
    · intro h
      induction h with
      | accept_nil hf => exact hf
      | step_char htr _ ih => exact ⟨_, htr, ih⟩
      | step_eps htr => exact False.elim htr
    · induction w generalizing q with
      | nil => exact fun hf ↦ enfaAcceptsFrom.accept_nil hf
      | cons a w' ih =>
        rintro ⟨q', htr, hrest⟩
        exact enfaAcceptsFrom.step_char htr (ih q' hrest)
  ext w
  rw [mem_language_enfa_iff, mem_language_nfa_iff, nfaToNoEpsENFA_start]
  exact exists_congr fun q ↦ and_congr_right fun _ ↦ hacc q w

/-! ### Theorem 2.10: Equivalence of DFAs, NFAs, and NFA-$\varepsilon$s -/

/-- The subset-construction DFA $D(M)$ associated with an NFA $M$ (Theorem 2.10(1),
, `main.tex:292-293`), reusing `Cslib.Automata.NA.FinAcc.toDAFinAcc`. -/
public abbrev subsetDFA {Q : Type v} {α : Type u} (M : NA.FinAcc Q α) : DA.FinAcc (Set Q) α :=
  M.toDAFinAcc

/-- Theorem 2.10(1) (, , `main.tex:292-293`):
for every NFA $M$, the subset-construction DFA $D(M)$ satisfies $\mathcal{L}(D(M)) =
\mathcal{L}(M)$. -/
theorem subsetDFA_language {Q : Type v} {α : Type u} (M : NA.FinAcc Q α) :
    language (subsetDFA M) = language M :=
  NA.FinAcc.toDAFinAcc_language_eq

/-- Theorem 2.10(1) (, , `main.tex:292-293`) in
existential form: for every NFA $M$, there exists a DFA $D$ over `Set Q` (which is finite and
nonempty whenever `Q` is finite) with $\mathcal{L}(D) = \mathcal{L}(M)$. -/
theorem fa_equivalence_nfa_to_dfa {Q : Type v} {α : Type u} (M : NA.FinAcc Q α) :
    ∃ D : DA.FinAcc (Set Q) α, language D = language M :=
  ⟨subsetDFA M, subsetDFA_language M⟩

/-- Eliminating $\varepsilon$-transitions from an NFA-$\varepsilon$ $M$ via $\varepsilon$-closure
while keeping the same state space $Q$ and initial-state set (including single initial state
$q_I$), matching the proof of Theorem 2.10(2) (, `main.tex:294-301`). -/
def epsElimNFA {Q : Type v} {α : Type u} (M : εNA.FinAcc Q α) : NA.FinAcc Q α where
  Tr q a q' := ∃ q₁ ∈ M.εClosure {q}, M.Tr q₁ (some a) q'
  start := M.start
  accept := {q : Q | ∃ q₁ ∈ M.εClosure {q}, q₁ ∈ M.accept}

/-- `epsElimNFA` preserves the initial-state set (in particular, a single initial state $q_I$). -/
@[simp]
theorem epsElimNFA_start {Q : Type v} {α : Type u} (M : εNA.FinAcc Q α) :
    (epsElimNFA M).start = M.start := by
  rfl

private theorem enfaAcceptsFrom_of_τSTr {Q : Type v} {α : Type u} {M : εNA.FinAcc Q α}
    {q q₁ : Q} {w : List α} (hτ : M.τSTr q q₁) (hw : enfaAcceptsFrom M q₁ w) :
    enfaAcceptsFrom M q w := by
  induction hτ using Relation.ReflTransGen.head_induction_on with
  | refl => exact hw
  | head hstep _ ih => exact enfaAcceptsFrom.step_eps hstep ih

private theorem enfaAcceptsFrom_nil_elim {Q : Type v} {α : Type u} {M : εNA.FinAcc Q α}
    {q : Q} {w : List α} (h : enfaAcceptsFrom M q w) (hw : w = []) :
    ∃ q₁, M.τSTr q q₁ ∧ q₁ ∈ M.accept := by
  induction h with
  | accept_nil hf => exact ⟨_, .refl, hf⟩
  | step_char => cases hw
  | step_eps htr _ ih =>
    obtain ⟨q₁, hτ, hf⟩ := ih hw
    exact ⟨q₁, .head htr hτ, hf⟩

private theorem enfaAcceptsFrom_cons_elim {Q : Type v} {α : Type u} {M : εNA.FinAcc Q α}
    {q : Q} {u : List α} {a : α} {w' : List α} (h : enfaAcceptsFrom M q u) (hu : u = a :: w') :
    ∃ q₁ q', M.τSTr q q₁ ∧ M.Tr q₁ (some a) q' ∧ enfaAcceptsFrom M q' w' := by
  induction h with
  | accept_nil => cases hu
  | step_char htr hacc =>
    cases hu
    exact ⟨_, _, .refl, htr, hacc⟩
  | step_eps htr _ ih =>
    obtain ⟨q₁, q', hτ, hstep, hacc⟩ := ih hu
    exact ⟨q₁, q', .head htr hτ, hstep, hacc⟩

/-- State-by-state acceptance equivalence between `epsElimNFA M` and `M`. -/
theorem nfaAcceptsFrom_epsElimNFA_iff {Q : Type v} {α : Type u} (M : εNA.FinAcc Q α)
    (q : Q) (w : List α) :
    nfaAcceptsFrom (epsElimNFA M) q w ↔ enfaAcceptsFrom M q w := by
  induction w generalizing q with
  | nil =>
    constructor
    · rintro ⟨q₁, hcl, hf⟩
      rw [Cslib.LTS.mem_τClosure_iff] at hcl
      obtain ⟨_, rfl, hτ⟩ := hcl
      exact enfaAcceptsFrom_of_τSTr hτ (enfaAcceptsFrom.accept_nil hf)
    · intro h
      obtain ⟨q₁, hτ, hf⟩ := enfaAcceptsFrom_nil_elim h rfl
      exact ⟨q₁, Cslib.LTS.mem_τClosure_iff.mpr ⟨q, Set.mem_singleton q, hτ⟩, hf⟩
  | cons a w' ih =>
    constructor
    · rintro ⟨q', ⟨q₁, hcl, htr⟩, hrest⟩
      rw [Cslib.LTS.mem_τClosure_iff] at hcl
      obtain ⟨_, rfl, hτ⟩ := hcl
      exact enfaAcceptsFrom_of_τSTr hτ (enfaAcceptsFrom.step_char htr ((ih q').mp hrest))
    · intro h
      obtain ⟨q₁, q', hτ, htr, hrest⟩ := enfaAcceptsFrom_cons_elim h rfl
      refine ⟨q', ⟨q₁, ?_, htr⟩, (ih q').mpr hrest⟩
      exact Cslib.LTS.mem_τClosure_iff.mpr ⟨q, Set.mem_singleton q, hτ⟩

/-- Theorem 2.10(2) (, , `main.tex:294-295`):
for every NFA-$\varepsilon$ $M$, the $\varepsilon$-free NFA $N(M)$ satisfies
$\mathcal{L}(N(M)) = \mathcal{L}(M)$. -/
theorem epsElimNFA_language {Q : Type v} {α : Type u} (M : εNA.FinAcc Q α) :
    language (epsElimNFA M) = language M := by
  ext w
  rw [mem_language_nfa_iff, mem_language_enfa_iff, epsElimNFA_start]
  exact exists_congr fun q ↦ and_congr_right fun _ ↦ nfaAcceptsFrom_epsElimNFA_iff M q w

/-- Theorem 2.10(2) (, , `main.tex:294-295`) in
existential single-start form: for every NFA-$\varepsilon$ $M$ with initial state $q_I$, there
exists an NFA $N$ on the same state set with initial state $q_I$ and
$\mathcal{L}(N) = \mathcal{L}(M)$. -/
theorem fa_equivalence_enfa_to_nfa {Q : Type v} {α : Type u} (M : εNA.FinAcc Q α) {qI : Q}
    (hstart : M.start = {qI}) :
    ∃ N : NA.FinAcc Q α, N.start = {qI} ∧ language N = language M :=
  ⟨epsElimNFA M, hstart, epsElimNFA_language M⟩

end Papers.arxiv_2002_07562
