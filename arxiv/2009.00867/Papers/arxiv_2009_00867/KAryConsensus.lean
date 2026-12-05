module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurice Tchoupé Tchendji, Milliam Maxime
   Zekeng Ndadji, "Tree Automata for Extracting Consensus from Partial Replicas of a Structured
   Document", arXiv:2009.00867, https://arxiv.org/abs/2009.00867, DOI:
   https://doi.org/10.4236/jsea.2017.105025. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_00867.ConsensusAutomaton
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.FinCases

/-!
# `k`-ary Consensus Automaton and Executable `Consensus Listing`

Formalizes the `k`-ary consensus product $\bigotimes_{i=1}^k \mathcal{A}^{(i)}$ and the
executable Haskell `Consensus Listing` (`autoconsens`) from Section 3.2.2 of *Tree Automata for
Extracting Consensus from Partial Replicas of a Structured Document* (`arXiv:2009.00867`,
`paper.md`):

- **`k`-ary consensus automaton** (`paper.md:306-338`): `AllSameType`, `JointConflict`,
  `PairwiseConflict`, `kAryConsensusAuto` (using joint `k`-way conflict), and
  `kAryProseConsensusAuto` (literal pairwise conflict from `paper.md:313-315`).
- **Structural & algebraic properties**: `kAryConsensusAuto_trans_typed`,
  `kAryConsensusAuto_accepts_wellTyped`, `kAryConsensusAuto_isTopDownDet`,
  `kAryConsensusAuto_bud_exclusive`, binary agreement (`kAryConsensusAuto_two_iff_binary`),
  and permutation invariance (`kAryConsensusAuto_perm_lang`).
- **Executable `Consensus Listing`** (`paper.md:278-365`): `ExecExitAutomaton`,
  `execHaveConsensus`, `execAreInConflict`, `execAutoConsens`, and exact semantic equivalence
  `toExitAutomaton_execAutoConsens_accepts` with `binaryConsensusAuto`.
-/

public section

namespace Papers.arxiv_2009_00867

universe u v v₁ v₂

/-! ### `k`-ary Consensus Automaton -/

/-- All components of a `k`-tuple of states share the same sort. -/
public def AllSameType {S : Type u} {k : ℕ} {Q : Fin k → Type v}
    (A : ∀ i, ExitTreeAutomaton S (Q i)) (q : ∀ i, Q i) : Prop :=
  ∀ i j : Fin k, (A i).typeState (q i) = (A j).typeState (q j)

/-- Joint `k`-way state conflict: at least two distinct components are active (non-exit), and no
single `(e, arity)` transition is simultaneously available to every active component. -/
public def JointConflict {S : Type u} {k : ℕ} {Q : Fin k → Type v}
    (A : ∀ i, ExitTreeAutomaton S (Q i)) (q : ∀ i, Q i) : Prop :=
  (∃ i j : Fin k, i ≠ j ∧ (A i).exit (q i) = false ∧ (A j).exit (q j) = false) ∧
    ¬ ∃ (e : ExtProd S) (n : ℕ),
      ∀ i, (A i).exit (q i) = false → ∃ qs, (A i).trans (q i) e qs ∧ qs.length = n

/-- Pairwise conflict condition from the prose equation (`paper.md:313-315`): there exist two
distinct active components in pairwise conflict. -/
public def PairwiseConflict {S : Type u} {k : ℕ} {Q : Fin k → Type v}
    (A : ∀ i, ExitTreeAutomaton S (Q i)) (q : ∀ i, Q i) : Prop :=
  ∃ i j : Fin k, i ≠ j ∧ (A i).exit (q i) = false ∧ (A j).exit (q j) = false ∧
    StateConflict (A i) (A j) (q i) (q j)

/-- Characterization of `AllSameType`. -/
public theorem allSameType_iff {S : Type u} {k : ℕ} {Q : Fin k → Type v}
    (A : ∀ i, ExitTreeAutomaton S (Q i)) (q : ∀ i, Q i) :
    AllSameType A q ↔ ∀ i j : Fin k, (A i).typeState (q i) = (A j).typeState (q j) := Iff.rfl

/-- Characterization of `JointConflict`. -/
public theorem jointConflict_iff {S : Type u} {k : ℕ} {Q : Fin k → Type v}
    (A : ∀ i, ExitTreeAutomaton S (Q i)) (q : ∀ i, Q i) :
    JointConflict A q ↔
      (∃ i j : Fin k, i ≠ j ∧ (A i).exit (q i) = false ∧ (A j).exit (q j) = false) ∧
      ¬ ∃ (e : ExtProd S) (n : ℕ),
        ∀ i, (A i).exit (q i) = false → ∃ qs, (A i).trans (q i) e qs ∧ qs.length = n := Iff.rfl

/-- Characterization of `PairwiseConflict`. -/
public theorem pairwiseConflict_iff {S : Type u} {k : ℕ} {Q : Fin k → Type v}
    (A : ∀ i, ExitTreeAutomaton S (Q i)) (q : ∀ i, Q i) :
    PairwiseConflict A q ↔
      ∃ i j : Fin k, i ≠ j ∧ (A i).exit (q i) = false ∧ (A j).exit (q j) = false ∧
        StateConflict (A i) (A j) (q i) (q j) := Iff.rfl

/-- Pairwise conflict always implies joint `k`-way conflict (the converse fails at `k = 3`,
as proved in `Counterexamples.lean`). -/
public theorem PairwiseConflict.to_jointConflict {S : Type u} {k : ℕ} {Q : Fin k → Type v}
    {A : ∀ i, ExitTreeAutomaton S (Q i)} {q : ∀ i, Q i} (h : PairwiseConflict A q) :
    JointConflict A q := by
  rcases h with ⟨i, j, hij, hi, hj, hconf⟩
  refine ⟨⟨i, j, hij, hi, hj⟩, ?_⟩
  rintro ⟨e, n, hall⟩
  obtain ⟨qs₁, ht₁, hl₁⟩ := hall i hi
  obtain ⟨qs₂, ht₂, hl₂⟩ := hall j hj
  exact (stateConflict_iff _ _ _ _).mp hconf ⟨e, qs₁, qs₂, ht₁, ht₂, hl₁.trans hl₂.symm⟩

/-- `k`-ary consensus automaton `⊗_{i=1}^k 𝒜^{(i)}` using joint `k`-way conflict
(`paper.md:306-338`). -/
public noncomputable def kAryConsensusAuto {S : Type u} {k : ℕ} [NeZero k] {Q : Fin k → Type v}
    (A : ∀ i, ExitTreeAutomaton S (Q i)) : ExitTreeAutomaton S (∀ i, Q i) := by
  classical
  exact
    { init := fun i ↦ (A i).init
      typeState := fun q ↦ (A 0).typeState (q 0)
      exit := fun q ↦ decide (¬ AllSameType A q ∨ ∀ i, (A i).exit (q i) = true)
      sleepState := fun x i ↦ (A i).sleepState x
      trans := fun q e qs ↦
        AllSameType A q ∧
        (((∀ i, (A i).exit (q i) = true) ∨ JointConflict A q) ∧
            e = .bud ((A 0).typeState (q 0)) ∧ qs = [] ∨
          (∃ i, (A i).exit (q i) = false) ∧ ¬ JointConflict A q ∧
            ∀ i,
              ((A i).exit (q i) = true ∧ qs.map (fun r ↦ r i) = e.rhs.map (A i).sleepState) ∨
              ((A i).exit (q i) = false ∧ (A i).trans (q i) e (qs.map fun r ↦ r i))) }

/-- `k`-ary consensus automaton using the literal prose pairwise-conflict exit formula
(`paper.md:313-327`), formalized for comparison and the `k = 3` counterexample. -/
public noncomputable def kAryProseConsensusAuto {S : Type u} {k : ℕ} [NeZero k]
    {Q : Fin k → Type v} (A : ∀ i, ExitTreeAutomaton S (Q i)) :
    ExitTreeAutomaton S (∀ i, Q i) := by
  classical
  exact
    { init := fun i ↦ (A i).init
      typeState := fun q ↦ (A 0).typeState (q 0)
      exit := fun q ↦
        decide (¬ AllSameType A q ∨ (∀ i, (A i).exit (q i) = true) ∨ PairwiseConflict A q)
      sleepState := fun x i ↦ (A i).sleepState x
      trans := fun q e qs ↦
        AllSameType A q ∧
        (((∀ i, (A i).exit (q i) = true) ∨ PairwiseConflict A q) ∧
            e = .bud ((A 0).typeState (q 0)) ∧ qs = [] ∨
          (∃ i, (A i).exit (q i) = false) ∧ ¬ PairwiseConflict A q ∧
            ∀ i,
              ((A i).exit (q i) = true ∧ qs.map (fun r ↦ r i) = e.rhs.map (A i).sleepState) ∨
              ((A i).exit (q i) = false ∧ (A i).trans (q i) e (qs.map fun r ↦ r i))) }

/-- Characterization of transitions in `kAryConsensusAuto`. -/
public theorem kAryConsensusAuto_trans_iff {S : Type u} {k : ℕ} [NeZero k] {Q : Fin k → Type v}
    (A : ∀ i, ExitTreeAutomaton S (Q i)) (q : ∀ i, Q i) (e : ExtProd S) (qs : List (∀ i, Q i)) :
    (kAryConsensusAuto A).trans q e qs ↔
      AllSameType A q ∧
      (((∀ i, (A i).exit (q i) = true) ∨ JointConflict A q) ∧
          e = .bud ((A 0).typeState (q 0)) ∧ qs = [] ∨
        (∃ i, (A i).exit (q i) = false) ∧ ¬ JointConflict A q ∧
          ∀ i,
            ((A i).exit (q i) = true ∧ qs.map (fun r ↦ r i) = e.rhs.map (A i).sleepState) ∨
            ((A i).exit (q i) = false ∧ (A i).trans (q i) e (qs.map fun r ↦ r i))) := Iff.rfl

/-- Characterization of transitions in `kAryProseConsensusAuto`. -/
public theorem kAryProseConsensusAuto_trans_iff {S : Type u} {k : ℕ} [NeZero k]
    {Q : Fin k → Type v} (A : ∀ i, ExitTreeAutomaton S (Q i)) (q : ∀ i, Q i) (e : ExtProd S)
    (qs : List (∀ i, Q i)) :
    (kAryProseConsensusAuto A).trans q e qs ↔
      AllSameType A q ∧
      (((∀ i, (A i).exit (q i) = true) ∨ PairwiseConflict A q) ∧
          e = .bud ((A 0).typeState (q 0)) ∧ qs = [] ∨
        (∃ i, (A i).exit (q i) = false) ∧ ¬ PairwiseConflict A q ∧
          ∀ i,
            ((A i).exit (q i) = true ∧ qs.map (fun r ↦ r i) = e.rhs.map (A i).sleepState) ∨
            ((A i).exit (q i) = false ∧ (A i).trans (q i) e (qs.map fun r ↦ r i))) := Iff.rfl

/-- Every transition of `kAryConsensusAuto` preserves `AllSameType` on every child state vector
and respects production sorts. -/
public theorem kAryConsensusAuto_trans_typed {S : Type u} {k : ℕ} [NeZero k] {Q : Fin k → Type v}
    {A : ∀ i, ExitTreeAutomaton S (Q i)} (hA : ∀ i, (A i).IsConsensusWellFormed)
    {q : ∀ i, Q i} {e : ExtProd S} {qs : List (∀ i, Q i)}
    (ht : (kAryConsensusAuto A).trans q e qs) :
    e.typeNode = (A 0).typeState (q 0) ∧
      qs.map (fun r ↦ (A 0).typeState (r 0)) = e.rhs ∧
      ∀ r ∈ qs, AllSameType A r := by
  rcases ht with ⟨hsame, ⟨_, rfl, rfl⟩ | ⟨⟨i₀, hi₀⟩, _, hcomp⟩⟩
  · exact ⟨rfl, rfl, fun _ hr ↦ by cases hr⟩
  · have hstep₀ : (A i₀).trans (q i₀) e (qs.map fun r ↦ r i₀) := by
      rcases hcomp i₀ with ⟨hT, _⟩ | ⟨_, htr⟩
      · rw [hi₀] at hT; cases hT
      · exact htr
    have ⟨htype₀, _⟩ := (hA i₀).trans_typed (q i₀) e _ hstep₀
    have hcomp_type : ∀ i, qs.map (fun r ↦ (A i).typeState (r i)) = e.rhs := by
      intro i
      rcases hcomp i with ⟨_, hsleep⟩ | ⟨_, htr⟩
      · have : qs.map (fun r ↦ (A i).typeState (r i)) =
            (qs.map fun r ↦ r i).map (A i).typeState := by simp [List.map_map, Function.comp_def]
        rw [this, hsleep, List.map_map]
        have hst : ((A i).typeState ∘ (A i).sleepState) = id := funext (hA i).sleep_type
        simp [hst]
      · simpa [List.map_map, Function.comp_def] using ((hA i).trans_typed (q i) e _ htr).2
    refine ⟨htype₀.trans (hsame 0 i₀).symm, hcomp_type 0, ?_⟩
    intro r hr i j
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hr
    have hlen_rhs : m < e.rhs.length := by
      have := congrArg List.length (hcomp_type i)
      simp at this
      omega
    have hi_eq : (A i).typeState (qs[m] i) = e.rhs[m] := by
      have := congrArg (fun l ↦ l[m]?) (hcomp_type i)
      simp only [List.getElem?_map, List.getElem?_eq_getElem hm, Option.map_some,
        List.getElem?_eq_getElem hlen_rhs] at this
      exact Option.some.inj this
    have hj_eq : (A j).typeState (qs[m] j) = e.rhs[m] := by
      have := congrArg (fun l ↦ l[m]?) (hcomp_type j)
      simp only [List.getElem?_map, List.getElem?_eq_getElem hm, Option.map_some,
        List.getElem?_eq_getElem hlen_rhs] at this
      exact Option.some.inj this
    exact hi_eq.trans hj_eq.symm

/-- Every tree accepted by `kAryConsensusAuto A` from a state vector `q` is structurally
well-typed of sort `(A 0).typeState (q 0)`. -/
public theorem kAryConsensusAuto_accepts_wellTyped {S : Type u} {k : ℕ} [NeZero k]
    {Q : Fin k → Type v} {A : ∀ i, ExitTreeAutomaton S (Q i)}
    (hA : ∀ i, (A i).IsConsensusWellFormed) {q : ∀ i, Q i} {t : LTree (ExtProd S)}
    (hacc : (kAryConsensusAuto A).Accepts q t) :
    IsWellTypedExtTree ((A 0).typeState (q 0)) t := by
  induction t using LTree.recOn' generalizing q with
  | hnode e cs ih =>
    cases hacc with
    | @node _ _ qs _ ht hcs =>
      have ⟨htype, hrhs, _⟩ := kAryConsensusAuto_trans_typed hA ht
      cases e with
      | bud x =>
        have hlen := hcs.length_eq
        have hqs : qs.length = 0 := by
          have := congrArg List.length hrhs; simpa using this
        have hcs_nil : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hcs_nil
        simp only [ExtProd.typeNode_bud] at htype
        rw [← htype]
        exact .bud x
      | prod p =>
        simp only [ExtProd.typeNode_prod, ExtProd.rhs_prod] at htype hrhs
        rw [← htype]
        have hlen_qs : qs.length = p.rhs.length := by
          have := congrArg List.length hrhs; simpa using this
        refine .prod (List.forall₂_of_length_eq_of_get (by
          have := hcs.length_eq; omega) fun i hi₁ hi₂ ↦ ?_)
        have hi_qs : i < qs.length := by omega
        have hts : (A 0).typeState (qs[i] 0) = p.rhs[i] := by
          have := congrArg (fun l ↦ l[i]?) hrhs
          simp only [List.getElem?_map, List.getElem?_eq_getElem hi_qs, Option.map_some,
            List.getElem?_eq_getElem hi₁] at this
          exact Option.some.inj this
        simp only [List.get_eq_getElem]
        rw [← hts]
        exact ih cs[i] (List.getElem_mem hi₂) ((List.forall₂_iff_get.mp hcs).2 i hi_qs hi₂)

/-- `kAryConsensusAuto` preserves top-down determinism (`paper.md:379`, footnote 18). -/
public theorem kAryConsensusAuto_isTopDownDet {S : Type u} {k : ℕ} [NeZero k] {Q : Fin k → Type v}
    {A : ∀ i, ExitTreeAutomaton S (Q i)} (hdet : ∀ i, (A i).IsTopDownDet) :
    (kAryConsensusAuto A).IsTopDownDet := by
  rw [TreeAutomaton.isTopDownDet_iff]
  have hdet' : ∀ i q a qs₁ qs₂, (A i).trans q a qs₁ → (A i).trans q a qs₂ → qs₁ = qs₂ :=
    fun i ↦ (TreeAutomaton.isTopDownDet_iff (A i).toTreeAutomaton).mp (hdet i)
  intro q e qs₁ qs₂ ht₁ ht₂
  rcases ht₁ with ⟨_, ⟨hcond, _, rfl⟩ | ⟨⟨i₀, hi₀⟩, hnconf, hcomp₁⟩⟩
  · rcases ht₂ with ⟨_, ⟨_, _, rfl⟩ | ⟨⟨i₁, hi₁⟩, hnconf', _⟩⟩
    · rfl
    · rcases hcond with hall | hconf
      · rw [hall i₁] at hi₁; cases hi₁
      · exact absurd hconf hnconf'
  · rcases ht₂ with ⟨_, ⟨hcond, _, _⟩ | ⟨_, _, hcomp₂⟩⟩
    · rcases hcond with hall | hconf
      · rw [hall i₀] at hi₀; cases hi₀
      · exact absurd hconf hnconf
    · have htr₀₁ : (A i₀).trans (q i₀) e (qs₁.map fun r ↦ r i₀) := by
        rcases hcomp₁ i₀ with ⟨hT, _⟩ | ⟨_, htr⟩
        · rw [hi₀] at hT; cases hT
        · exact htr
      have htr₀₂ : (A i₀).trans (q i₀) e (qs₂.map fun r ↦ r i₀) := by
        rcases hcomp₂ i₀ with ⟨hT, _⟩ | ⟨_, htr⟩
        · rw [hi₀] at hT; cases hT
        · exact htr
      have hlen : qs₁.length = qs₂.length := by
        have := congrArg List.length (hdet' i₀ (q i₀) e _ _ htr₀₁ htr₀₂)
        simpa using this
      refine List.ext_getElem hlen fun j hj₁ hj₂ ↦ funext fun i ↦ ?_
      have hmap_i : qs₁.map (fun r ↦ r i) = qs₂.map (fun r ↦ r i) := by
        cases hexi : (A i).exit (q i) with
        | true =>
          have h1 : qs₁.map (fun r ↦ r i) = e.rhs.map (A i).sleepState := by
            rcases hcomp₁ i with ⟨_, h⟩ | ⟨hF, _⟩
            · exact h
            · rw [hexi] at hF; cases hF
          have h2 : qs₂.map (fun r ↦ r i) = e.rhs.map (A i).sleepState := by
            rcases hcomp₂ i with ⟨_, h⟩ | ⟨hF, _⟩
            · exact h
            · rw [hexi] at hF; cases hF
          exact h1.trans h2.symm
        | false =>
          have h1 : (A i).trans (q i) e (qs₁.map fun r ↦ r i) := by
            rcases hcomp₁ i with ⟨hT, _⟩ | ⟨_, h⟩
            · rw [hexi] at hT; cases hT
            · exact h
          have h2 : (A i).trans (q i) e (qs₂.map fun r ↦ r i) := by
            rcases hcomp₂ i with ⟨hT, _⟩ | ⟨_, h⟩
            · rw [hexi] at hT; cases hT
            · exact h
          exact hdet' i (q i) e _ _ h1 h2
      have := congrArg (fun l ↦ l[j]?) hmap_i
      simpa [List.getElem?_eq_getElem hj₁, List.getElem?_eq_getElem hj₂] using this

/-- No state of `kAryConsensusAuto` (built from well-formed input automata) can emit both a bud
transition and a non-bud production transition (`paper.md:318-327`). -/
public theorem kAryConsensusAuto_bud_exclusive {S : Type u} {k : ℕ} [NeZero k] {Q : Fin k → Type v}
    {A : ∀ i, ExitTreeAutomaton S (Q i)} (hA : ∀ i, (A i).IsConsensusWellFormed)
    {q : ∀ i, Q i} {e₁ e₂ : ExtProd S} {qs₁ qs₂ : List (∀ i, Q i)}
    (ht₁ : (kAryConsensusAuto A).trans q e₁ qs₁) (ht₂ : (kAryConsensusAuto A).trans q e₂ qs₂)
    (hbud : e₁.isBud = true) :
    e₂ = .bud ((A 0).typeState (q 0)) ∧ qs₂ = [] := by
  rcases ht₁ with ⟨hsame, ⟨hcond, _, _⟩ | ⟨⟨i₀, hi₀⟩, hnconf, hcomp₁⟩⟩
  · rcases ht₂ with ⟨_, ⟨_, he₂, hqs₂⟩ | ⟨⟨i₁, hi₁⟩, hnconf', _⟩⟩
    · exact ⟨he₂, hqs₂⟩
    · rcases hcond with hall | hconf
      · rw [hall i₁] at hi₁; cases hi₁
      · exact absurd hconf hnconf'
  · rcases ht₂ with ⟨_, ⟨hcond, _, _⟩ | ⟨_, _, hcomp₂⟩⟩
    · rcases hcond with hall | hconf
      · rw [hall i₀] at hi₀; cases hi₀
      · exact absurd hconf hnconf
    · have htr₁ : (A i₀).trans (q i₀) e₁ (qs₁.map fun r ↦ r i₀) := by
        rcases hcomp₁ i₀ with ⟨hT, _⟩ | ⟨_, htr⟩
        · rw [hi₀] at hT; cases hT
        · exact htr
      have htr₂ : (A i₀).trans (q i₀) e₂ (qs₂.map fun r ↦ r i₀) := by
        rcases hcomp₂ i₀ with ⟨hT, _⟩ | ⟨_, htr⟩
        · rw [hi₀] at hT; cases hT
        · exact htr
      have ⟨he₂, hnil⟩ := (hA i₀).bud_exclusive (q i₀) e₁ _ e₂ _ htr₁ htr₂ hbud
      exact ⟨(hsame 0 i₀).symm ▸ he₂, List.eq_nil_of_map_eq_nil hnil⟩

/-- At `k = 2`, `kAryConsensusAuto` accepts the exact same trees as `binaryConsensusAuto`. -/
public theorem kAryConsensusAuto_two_iff_binary {S : Type u} {Q : Type v}
    {A₁ A₂ : ExitTreeAutomaton S Q}
    (h₁ : A₁.IsConsensusWellFormed) (h₂ : A₂.IsConsensusWellFormed)
    (q₁ q₂ : Q) (t : LTree (ExtProd S)) :
    (kAryConsensusAuto ![A₁, A₂]).Accepts ![q₁, q₂] t ↔
      (binaryConsensusAuto A₁ A₂).Accepts (q₁, q₂) t := by
  have htrans : ∀ (r₁ r₂ : Q) (e : ExtProd S) (qs : List (Fin 2 → Q)),
      (kAryConsensusAuto ![A₁, A₂]).trans ![r₁, r₂] e qs ↔
        (binaryConsensusAuto A₁ A₂).trans (r₁, r₂) e (qs.map fun r ↦ (r 0, r 1)) := by
    intro r₁ r₂ e qs
    have hsame_iff : AllSameType ![A₁, A₂] ![r₁, r₂] ↔ A₁.typeState r₁ = A₂.typeState r₂ := by
      constructor
      · intro h; exact h 0 1
      · intro h i j; fin_cases i <;> fin_cases j <;> simp [h]
    have hmap0 : (qs.map fun r ↦ (r 0, r 1)).map Prod.fst = qs.map (fun r ↦ r 0) := by
      simp [List.map_map, Function.comp_def]
    have hmap1 : (qs.map fun r ↦ (r 0, r 1)).map Prod.snd = qs.map (fun r ↦ r 1) := by
      simp [List.map_map, Function.comp_def]
    rw [binaryConsensusAuto_trans_iff]
    simp only [kAryConsensusAuto, hsame_iff, hmap0, hmap1]
    constructor
    · rintro ⟨htype, hbody⟩
      refine ⟨htype, ?_⟩
      cases hex₁ : A₁.exit r₁ <;> cases hex₂ : A₂.exit r₂
      · have hconf_iff : JointConflict ![A₁, A₂] ![r₁, r₂] ↔ StateConflict A₁ A₂ r₁ r₂ := by
          simp only [JointConflict, stateConflict_iff]
          constructor
          · rintro ⟨_, hneg⟩ ⟨a, l₁, l₂, ht₁, ht₂, hlen⟩
            refine hneg ⟨a, l₁.length, fun i hi ↦ ?_⟩
            fin_cases i
            · exact ⟨l₁, ht₁, rfl⟩
            · exact ⟨l₂, ht₂, hlen.symm⟩
          · intro hconf
            refine ⟨⟨0, 1, by decide, hex₁, hex₂⟩, fun ⟨a, n, hall⟩ ↦ ?_⟩
            obtain ⟨l₁, ht₁, hl₁⟩ := hall 0 hex₁
            obtain ⟨l₂, ht₂, hl₂⟩ := hall 1 hex₂
            exact hconf ⟨a, l₁, l₂, ht₁, ht₂, hl₁.trans hl₂.symm⟩
        rcases hbody with ⟨hall | hconf, rfl, rfl⟩ | ⟨_, hnconf, hcomp⟩
        · have := hall 0; simp [hex₁] at this
        · exact Or.inl ⟨hconf_iff.mp hconf, rfl, rfl⟩
        · have h0 : A₁.trans r₁ e (qs.map fun r ↦ r 0) := by
            rcases hcomp 0 with ⟨hT, _⟩ | ⟨_, h⟩
            · simp [hex₁] at hT
            · exact h
          have h1 : A₂.trans r₂ e (qs.map fun r ↦ r 1) := by
            rcases hcomp 1 with ⟨hT, _⟩ | ⟨_, h⟩
            · simp [hex₂] at hT
            · exact h
          exact Or.inr ⟨mt hconf_iff.mpr hnconf, h0, h1⟩
      · rcases hbody with ⟨hall | ⟨⟨i, j, hij, hi, hj⟩, _⟩, _, _⟩ | ⟨_, _, hcomp⟩
        · have := hall 0; simp [hex₁] at this
        · fin_cases i <;> fin_cases j <;> simp [hex₂] at hij hi hj
        · have h0 : A₁.trans r₁ e (qs.map fun r ↦ r 0) := by
            rcases hcomp 0 with ⟨hT, _⟩ | ⟨_, h⟩
            · simp [hex₁] at hT
            · exact h
          have h1 : qs.map (fun r ↦ r 1) = e.rhs.map A₂.sleepState := by
            rcases hcomp 1 with ⟨_, h⟩ | ⟨hF, _⟩
            · exact h
            · simp [hex₂] at hF
          have hrhs := (h₁.trans_typed r₁ e _ h0).2
          exact ⟨h0, by rw [h1, ← hrhs, List.map_map]; rfl⟩
      · rcases hbody with ⟨hall | ⟨⟨i, j, hij, hi, hj⟩, _⟩, _, _⟩ | ⟨_, _, hcomp⟩
        · have := hall 1; simp [hex₂] at this
        · fin_cases i <;> fin_cases j <;> simp [hex₁] at hij hi hj
        · have h1 : A₂.trans r₂ e (qs.map fun r ↦ r 1) := by
            rcases hcomp 1 with ⟨hT, _⟩ | ⟨_, h⟩
            · simp [hex₂] at hT
            · exact h
          have h0 : qs.map (fun r ↦ r 0) = e.rhs.map A₁.sleepState := by
            rcases hcomp 0 with ⟨_, h⟩ | ⟨hF, _⟩
            · exact h
            · simp [hex₁] at hF
          have hrhs := (h₂.trans_typed r₂ e _ h1).2
          exact ⟨h1, by rw [h0, ← hrhs, List.map_map]; rfl⟩
      · rcases hbody with ⟨_, rfl, rfl⟩ | ⟨⟨i, hi⟩, _, _⟩
        · exact ⟨(h₁.exit_trans r₁ hex₁ _ _).mpr ⟨rfl, rfl⟩,
            (h₂.exit_trans r₂ hex₂ _ _).mpr ⟨htype ▸ rfl, rfl⟩, rfl⟩
        · fin_cases i <;> simp [hex₁, hex₂] at hi
    · rintro ⟨htype, hbody⟩
      refine ⟨htype, ?_⟩
      cases hex₁ : A₁.exit r₁ <;> cases hex₂ : A₂.exit r₂ <;> simp only [hex₁, hex₂] at hbody
      · have hconf_iff : JointConflict ![A₁, A₂] ![r₁, r₂] ↔ StateConflict A₁ A₂ r₁ r₂ := by
          simp only [JointConflict, stateConflict_iff]
          constructor
          · rintro ⟨_, hneg⟩ ⟨a, l₁, l₂, ht₁, ht₂, hlen⟩
            refine hneg ⟨a, l₁.length, fun i hi ↦ ?_⟩
            fin_cases i
            · exact ⟨l₁, ht₁, rfl⟩
            · exact ⟨l₂, ht₂, hlen.symm⟩
          · intro hconf
            refine ⟨⟨0, 1, by decide, hex₁, hex₂⟩, fun ⟨a, n, hall⟩ ↦ ?_⟩
            obtain ⟨l₁, ht₁, hl₁⟩ := hall 0 hex₁
            obtain ⟨l₂, ht₂, hl₂⟩ := hall 1 hex₂
            exact hconf ⟨a, l₁, l₂, ht₁, ht₂, hl₁.trans hl₂.symm⟩
        rcases hbody with ⟨hconf, rfl, hnil⟩ | ⟨hnconf, ht₁, ht₂⟩
        · exact Or.inl ⟨Or.inr (hconf_iff.mpr hconf), rfl, List.eq_nil_of_map_eq_nil hnil⟩
        · refine Or.inr ⟨⟨0, hex₁⟩, mt hconf_iff.mp hnconf, fun i ↦ ?_⟩
          fin_cases i
          · exact Or.inr ⟨hex₁, ht₁⟩
          · exact Or.inr ⟨hex₂, ht₂⟩
      · rcases hbody with ⟨ht₁, hsnd⟩
        have hno : ¬ JointConflict ![A₁, A₂] ![r₁, r₂] := by
          rintro ⟨⟨i, j, hij, hi, hj⟩, _⟩
          fin_cases i <;> fin_cases j <;> simp [hex₂] at hij hi hj
        refine Or.inr ⟨⟨0, hex₁⟩, hno, fun i ↦ ?_⟩
        fin_cases i
        · exact Or.inr ⟨hex₁, ht₁⟩
        · have hrhs := (h₁.trans_typed r₁ e _ ht₁).2
          exact Or.inl ⟨hex₂, by
            change qs.map (fun r ↦ r 1) = e.rhs.map A₂.sleepState
            rw [hsnd, ← hrhs]; simp [List.map_map, Function.comp_def]⟩
      · rcases hbody with ⟨ht₂, hfst⟩
        have hno : ¬ JointConflict ![A₁, A₂] ![r₁, r₂] := by
          rintro ⟨⟨i, j, hij, hi, hj⟩, _⟩
          fin_cases i <;> fin_cases j <;> simp [hex₁] at hij hi hj
        refine Or.inr ⟨⟨1, hex₂⟩, hno, fun i ↦ ?_⟩
        fin_cases i
        · have hrhs := (h₂.trans_typed r₂ e _ ht₂).2
          exact Or.inl ⟨hex₁, by
            change qs.map (fun r ↦ r 0) = e.rhs.map A₁.sleepState
            rw [hfst, ← hrhs]; simp [List.map_map, Function.comp_def]⟩
        · exact Or.inr ⟨hex₂, ht₂⟩
      · rcases hbody with ⟨ht₁, _, hnil⟩
        refine Or.inl ⟨Or.inl (fun i ↦ by fin_cases i <;> assumption),
          ((h₁.exit_trans r₁ hex₁ e []).mp ht₁).1, List.eq_nil_of_map_eq_nil hnil⟩
  induction t using LTree.recOn' generalizing q₁ q₂ with
  | hnode e cs ih =>
    constructor
    · intro hacc
      cases hacc with
      | @node _ _ qs _ ht hcs =>
        refine .node ((htrans q₁ q₂ e qs).mp ht) ?_
        refine List.forall₂_of_length_eq_of_get (by simp [hcs.length_eq]) fun i hi₁ hi₂ ↦ ?_
        have hi_qs : i < qs.length := by simpa using hi₁
        simp only [List.get_eq_getElem, List.getElem_map]
        have hvec : ![qs[i] 0, qs[i] 1] = qs[i] := by
          funext j; fin_cases j <;> rfl
        have hrec := (List.forall₂_iff_get.mp hcs).2 i hi_qs hi₂
        simp only [List.get_eq_getElem] at hrec
        rw [← hvec] at hrec
        exact (ih cs[i] (List.getElem_mem hi₂) (qs[i] 0) (qs[i] 1)).mp hrec
    · intro hacc
      cases hacc with
      | @node _ _ qs _ ht hcs =>
        let qs' : List (Fin 2 → Q) := qs.map fun p ↦ ![p.1, p.2]
        have hmap : qs'.map (fun r ↦ (r 0, r 1)) = qs := by
          simp [qs', List.map_map, Function.comp_def]
        refine .node ((htrans q₁ q₂ e qs').mpr (hmap.symm ▸ ht)) ?_
        refine List.forall₂_of_length_eq_of_get (by simp [qs', hcs.length_eq]) fun i hi₁ hi₂ ↦ ?_
        have hi_qs : i < qs.length := by simpa [qs'] using hi₁
        simp only [qs', List.get_eq_getElem, List.getElem_map]
        exact (ih cs[i] (List.getElem_mem hi₂) qs[i].1 qs[i].2).mpr
          ((List.forall₂_iff_get.mp hcs).2 i hi_qs hi₂)

private theorem cast_apply_symm {k : ℕ} {Q : Fin k → Type v} (e : Fin k ≃ Fin k)
    (u : ∀ i, Q (e i)) (i : Fin k) :
    cast (congrArg Q (e.apply_symm_apply (e i))) (u (e.symm (e i))) = u i := by
  have h : e.symm (e i) = i := e.symm_apply_apply i
  generalize_proofs pf
  revert pf
  rw [h]
  intro _; rfl

/-- Permutation invariance of `kAryConsensusAuto`: reordering the `k` component automata leaves
the accepted consensus language unchanged (`paper.md:61, 203`). -/
public theorem kAryConsensusAuto_perm_lang {S : Type u} {k : ℕ} [NeZero k] {Q : Fin k → Type v}
    (A : ∀ i, ExitTreeAutomaton S (Q i)) (e : Fin k ≃ Fin k)
    (q : ∀ i, Q i) (t : LTree (ExtProd S)) :
    (kAryConsensusAuto (fun i ↦ A (e i))).Accepts (fun i ↦ q (e i)) t ↔
      (kAryConsensusAuto A).Accepts q t := by
  have htrans : ∀ (r : ∀ i, Q i) (a : ExtProd S) (qs : List (∀ i, Q i)),
      (kAryConsensusAuto (fun i ↦ A (e i))).trans (fun i ↦ r (e i)) a
        (qs.map fun u i ↦ u (e i)) ↔
        (kAryConsensusAuto A).trans r a qs := by
    intro r a qs
    have hsame : AllSameType (fun i ↦ A (e i)) (fun i ↦ r (e i)) ↔ AllSameType A r := by
      constructor
      · intro h i j
        have hi : e (e.symm i) = i := e.apply_symm_apply i
        have hj : e (e.symm j) = j := e.apply_symm_apply j
        have h' := h (e.symm i) (e.symm j)
        rw [← hi, ← hj]
        exact h'
      · intro h i j; exact h (e i) (e j)
    have hex_all : (∀ i, (A (e i)).exit (r (e i)) = true) ↔ ∀ i, (A i).exit (r i) = true :=
      ⟨fun h i ↦ by rw [← e.apply_symm_apply i]; exact h (e.symm i), fun h i ↦ h (e i)⟩
    have hex_ex : (∃ i, (A (e i)).exit (r (e i)) = false) ↔ ∃ i, (A i).exit (r i) = false :=
      ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨e.symm i, by rw [e.apply_symm_apply]; exact hi⟩⟩
    have hconf : JointConflict (fun i ↦ A (e i)) (fun i ↦ r (e i)) ↔ JointConflict A r := by
      simp only [JointConflict]
      refine and_congr ?_ (not_congr ?_)
      · constructor
        · rintro ⟨i, j, hij, hi, hj⟩
          exact ⟨e i, e j, fun hEq ↦ hij (e.injective hEq), hi, hj⟩
        · rintro ⟨i, j, hij, hi, hj⟩
          refine ⟨e.symm i, e.symm j, fun hEq ↦ hij (e.symm.injective hEq), ?_, ?_⟩
          · rw [e.apply_symm_apply]; exact hi
          · rw [e.apply_symm_apply]; exact hj
      · refine exists_congr fun b ↦ exists_congr fun n ↦ ?_
        exact ⟨fun h i hi ↦ by
            have := h (e.symm i) (by rw [e.apply_symm_apply]; exact hi)
            rw [e.apply_symm_apply] at this
            exact this,
          fun h i hi ↦ h (e i) hi⟩
    simp only [kAryConsensusAuto, hsame, hex_all, hex_ex, hconf]
    refine and_congr_right fun hsame_r ↦ ?_
    have hty0 : (A (e 0)).typeState (r (e 0)) = (A 0).typeState (r 0) := hsame_r (e 0) 0
    rw [hty0]
    refine or_congr ?_ ?_
    · constructor
      · rintro ⟨h1, h2, hnil⟩
        exact ⟨h1, h2, List.eq_nil_of_map_eq_nil hnil⟩
      · rintro ⟨h1, h2, rfl⟩
        exact ⟨h1, h2, rfl⟩
    · refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
      have hmap : ∀ i, (qs.map fun u j ↦ u (e j)).map (fun u ↦ u i) = qs.map (fun u ↦ u (e i)) :=
        fun i ↦ by simp [List.map_map, Function.comp_def]
      simp only [hmap]
      exact ⟨fun h i ↦ by
          have := h (e.symm i)
          rw [e.apply_symm_apply] at this
          exact this,
        fun h i ↦ h (e i)⟩
  induction t using LTree.recOn' generalizing q with
  | hnode a cs ih =>
    constructor
    · intro hacc
      cases hacc with
      | @node _ _ qs' _ ht hcs =>
        let qs : List (∀ i, Q i) := qs'.map fun u i ↦ cast (congrArg Q (e.apply_symm_apply i))
          (u (e.symm i))
        have hqs' : qs.map (fun u i ↦ u (e i)) = qs' := by
          simp only [qs, List.map_map]
          refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ funext fun i ↦ ?_
          simp only [List.getElem_map, Function.comp_apply]
          exact cast_apply_symm e qs'[j] i
        refine .node ((htrans q a qs).mp (hqs'.symm ▸ ht)) ?_
        refine List.forall₂_of_length_eq_of_get (by simp [qs, hcs.length_eq]) fun j hj₁ hj₂ ↦ ?_
        have hj' : j < qs'.length := by simpa [qs] using hj₁
        have hstep := (List.forall₂_iff_get.mp hcs).2 j hj' hj₂
        simp only [List.get_eq_getElem] at hstep ⊢
        have heq : (fun i ↦ qs[j] (e i)) = qs'[j] := by
          have := congrArg (fun l ↦ l[j]?) hqs'
          simpa [List.getElem?_eq_getElem hj₁, List.getElem?_eq_getElem hj'] using this
        exact (ih cs[j] (List.getElem_mem hj₂) qs[j]).mp (heq.symm ▸ hstep)
    · intro hacc
      cases hacc with
      | @node _ _ qs _ ht hcs =>
        refine .node ((htrans q a qs).mpr ht) ?_
        refine List.forall₂_of_length_eq_of_get (by simp [hcs.length_eq]) fun j hj₁ hj₂ ↦ ?_
        have hj_qs : j < qs.length := by simpa using hj₁
        simp only [List.get_eq_getElem, List.getElem_map]
        exact (ih cs[j] (List.getElem_mem hj₂) qs[j]).mpr
          ((List.forall₂_iff_get.mp hcs).2 j hj_qs hj₂)

/-! ### Executable Translation of Haskell `Consensus Listing` (`paper.md:278-365`) -/

/-- Executable tree automaton with exit states matching the Haskell `data Automata prod state`
type (`paper.md:278-281`). -/
public structure ExecExitAutomaton (S : Type u) (Q : Type v) where
  /-- Initial state `q₀`. -/
  init : Q
  /-- State sort (`typeState`, `paper.md:185`). -/
  typeState : Q → S
  /-- Exit-state predicate (`exit :: state -> Bool`, `paper.md:279`). -/
  exit : Q → Bool
  /-- Transition list (`next :: state -> [(prod, [state])]`, `paper.md:280`). -/
  next : Q → List (ExtProd S × List Q)
  /-- Canonical asleep state (`Open X`, `paper.md:364`). -/
  sleepState : S → Q

/-- View an executable `ExecExitAutomaton` as a relational `ExitTreeAutomaton`. -/
public def ExecExitAutomaton.toExitAutomaton {S : Type u} {Q : Type v}
    (A : ExecExitAutomaton S Q) : ExitTreeAutomaton S Q where
  init := A.init
  trans q e qs := (e, qs) ∈ A.next q
  typeState := A.typeState
  exit := A.exit
  sleepState := A.sleepState

/-- Transitions of `ExecExitAutomaton.toExitAutomaton` are list memberships in `A.next q`. -/
public theorem ExecExitAutomaton.toExitAutomaton_trans_iff {S : Type u} {Q : Type v}
    (A : ExecExitAutomaton S Q) (q : Q) (e : ExtProd S) (qs : List Q) :
    A.toExitAutomaton.trans q e qs ↔ (e, qs) ∈ A.next q := Iff.rfl

/-- Executable `haveConsensus` predicate (`paper.md:302`). -/
@[expose]
public def execHaveConsensus {S : Type u} [DecidableEq S] {Q₁ : Type v₁} {Q₂ : Type v₂}
    (A₁ : ExecExitAutomaton S Q₁) (A₂ : ExecExitAutomaton S Q₂) (q₁ : Q₁) (q₂ : Q₂) : Bool :=
  decide (A₁.typeState q₁ = A₂.typeState q₂)

/-- Executable `areInConflict` predicate (`paper.md:292-296`). -/
@[expose]
public def execAreInConflict {S : Type u} [DecidableEq S] {Q₁ : Type v₁} {Q₂ : Type v₂}
    (A₁ : ExecExitAutomaton S Q₁) (A₂ : ExecExitAutomaton S Q₂) (q₁ : Q₁) (q₂ : Q₂) : Bool :=
  ((A₁.next q₁).flatMap fun t₁ ↦
    (A₂.next q₂).filterMap fun t₂ ↦
      if t₁.1 = t₂.1 ∧ t₁.2.length = t₂.2.length then some t₁.1 else none).isEmpty

/-- Executable `autoconsens` operator translating `Consensus Listing` (`paper.md:342-365`)
verbatim into Lean 4. -/
@[expose]
public def execAutoConsens {S : Type u} [DecidableEq S] {Q₁ : Type v₁} {Q₂ : Type v₂}
    (A₁ : ExecExitAutomaton S Q₁) (A₂ : ExecExitAutomaton S Q₂) :
    ExecExitAutomaton S (Q₁ × Q₂) where
  init := (A₁.init, A₂.init)
  typeState q := A₁.typeState q.1
  sleepState x := (A₁.sleepState x, A₂.sleepState x)
  exit q :=
    if execHaveConsensus A₁ A₂ q.1 q.2 then A₁.exit q.1 && A₂.exit q.2 else true
  next q :=
    if execHaveConsensus A₁ A₂ q.1 q.2 then
      match A₁.exit q.1, A₂.exit q.2 with
      | false, false =>
        if execAreInConflict A₁ A₂ q.1 q.2 then
          [(.bud (A₁.typeState q.1), [])]
        else
          (A₁.next q.1).flatMap fun t₁ ↦
            (A₂.next q.2).filterMap fun t₂ ↦
              if t₁.1 = t₂.1 ∧ t₁.2.length = t₂.2.length then
                some (t₁.1, t₁.2.zip t₂.2)
              else none
      | false, true =>
        (A₁.next q.1).map fun t₁ ↦
          (t₁.1, t₁.2.zip (t₁.2.map fun r ↦ A₂.sleepState (A₁.typeState r)))
      | true, false =>
        (A₂.next q.2).map fun t₂ ↦
          (t₂.1, (t₂.2.map fun r ↦ A₁.sleepState (A₂.typeState r)).zip t₂.2)
      | true, true =>
        (A₁.next q.1).flatMap fun t₁ ↦
          (A₂.next q.2).filterMap fun t₂ ↦
            if t₁.2.isEmpty ∧ t₂.2.isEmpty ∧ t₁.1 = t₂.1 then some (t₁.1, []) else none
    else []

private theorem list_zip_map_fst_snd {α β : Type*} (l : List (α × β)) :
    (l.map Prod.fst).zip (l.map Prod.snd) = l := by
  induction l with
  | nil => rfl
  | cons p t ih => simp [ih]

/-- Exact semantic equivalence between `execAreInConflict` and `StateConflict`. -/
public theorem execAreInConflict_eq_true_iff {S : Type u} [DecidableEq S]
    {Q₁ : Type v₁} {Q₂ : Type v₂}
    (A₁ : ExecExitAutomaton S Q₁) (A₂ : ExecExitAutomaton S Q₂) (q₁ : Q₁) (q₂ : Q₂) :
    execAreInConflict A₁ A₂ q₁ q₂ = true ↔
      StateConflict A₁.toExitAutomaton A₂.toExitAutomaton q₁ q₂ := by
  rw [stateConflict_iff]
  simp only [execAreInConflict, List.isEmpty_iff, List.eq_nil_iff_forall_not_mem,
    List.mem_flatMap, List.mem_filterMap, ExecExitAutomaton.toExitAutomaton]
  constructor
  · rintro h ⟨e, qs₁, qs₂, ht₁, ht₂, hlen⟩
    exact h e ⟨(e, qs₁), ht₁, (e, qs₂), ht₂, by simp [hlen]⟩
  · rintro h a ⟨⟨e₁, qs₁⟩, ht₁, ⟨e₂, qs₂⟩, ht₂, hif⟩
    split_ifs at hif with hcond
    rcases hcond with ⟨rfl, hlen⟩
    exact h ⟨e₁, qs₁, qs₂, ht₁, ht₂, hlen⟩

/-- Active-active conflict case of `(execAutoConsens A₁ A₂).next` (`paper.md:350-352`). -/
public theorem execAutoConsens_next_active_active_conflict {S : Type u} [DecidableEq S]
    {Q₁ : Type v₁} {Q₂ : Type v₂}
    (A₁ : ExecExitAutomaton S Q₁) (A₂ : ExecExitAutomaton S Q₂) {q₁ : Q₁} {q₂ : Q₂}
    (htype : A₁.typeState q₁ = A₂.typeState q₂)
    (h1 : A₁.exit q₁ = false) (h2 : A₂.exit q₂ = false)
    (hconf : StateConflict A₁.toExitAutomaton A₂.toExitAutomaton q₁ q₂) :
    (execAutoConsens A₁ A₂).next (q₁, q₂) = [(.bud (A₁.typeState q₁), [])] := by
  have hhc : execHaveConsensus A₁ A₂ q₁ q₂ = true := by simp [execHaveConsensus, htype]
  have hcb : execAreInConflict A₁ A₂ q₁ q₂ = true :=
    (execAreInConflict_eq_true_iff A₁ A₂ q₁ q₂).mpr hconf
  simp [execAutoConsens, hhc, h1, h2, hcb]

/-- Active-active non-conflict synchronization case of `(execAutoConsens A₁ A₂).next`
(`paper.md:353-355`). -/
public theorem execAutoConsens_next_active_active_sync {S : Type u} [DecidableEq S]
    {Q₁ : Type v₁} {Q₂ : Type v₂}
    (A₁ : ExecExitAutomaton S Q₁) (A₂ : ExecExitAutomaton S Q₂) {q₁ : Q₁} {q₂ : Q₂}
    (htype : A₁.typeState q₁ = A₂.typeState q₂)
    (h1 : A₁.exit q₁ = false) (h2 : A₂.exit q₂ = false)
    (hnconf : ¬ StateConflict A₁.toExitAutomaton A₂.toExitAutomaton q₁ q₂) :
    (execAutoConsens A₁ A₂).next (q₁, q₂) =
      (A₁.next q₁).flatMap fun t₁ ↦
        (A₂.next q₂).filterMap fun t₂ ↦
          if t₁.1 = t₂.1 ∧ t₁.2.length = t₂.2.length then some (t₁.1, t₁.2.zip t₂.2) else none := by
  have hhc : execHaveConsensus A₁ A₂ q₁ q₂ = true := by simp [execHaveConsensus, htype]
  have hcb : execAreInConflict A₁ A₂ q₁ q₂ = false :=
    Bool.eq_false_iff.mpr fun h ↦ hnconf ((execAreInConflict_eq_true_iff A₁ A₂ q₁ q₂).mp h)
  simp [execAutoConsens, hhc, h1, h2, hcb]

/-- Active-exit sleep-expansion case of `(execAutoConsens A₁ A₂).next` (`paper.md:357-358`). -/
public theorem execAutoConsens_next_active_exit {S : Type u} [DecidableEq S]
    {Q₁ : Type v₁} {Q₂ : Type v₂}
    (A₁ : ExecExitAutomaton S Q₁) (A₂ : ExecExitAutomaton S Q₂) {q₁ : Q₁} {q₂ : Q₂}
    (htype : A₁.typeState q₁ = A₂.typeState q₂)
    (h1 : A₁.exit q₁ = false) (h2 : A₂.exit q₂ = true) :
    (execAutoConsens A₁ A₂).next (q₁, q₂) =
      (A₁.next q₁).map fun t₁ ↦
        (t₁.1, t₁.2.zip (t₁.2.map fun r ↦ A₂.sleepState (A₁.typeState r))) := by
  have hhc : execHaveConsensus A₁ A₂ q₁ q₂ = true := by simp [execHaveConsensus, htype]
  simp [execAutoConsens, hhc, h1, h2]

/-- Exit-active sleep-expansion case of `(execAutoConsens A₁ A₂).next` (`paper.md:359-360`). -/
public theorem execAutoConsens_next_exit_active {S : Type u} [DecidableEq S]
    {Q₁ : Type v₁} {Q₂ : Type v₂}
    (A₁ : ExecExitAutomaton S Q₁) (A₂ : ExecExitAutomaton S Q₂) {q₁ : Q₁} {q₂ : Q₂}
    (htype : A₁.typeState q₁ = A₂.typeState q₂)
    (h1 : A₁.exit q₁ = true) (h2 : A₂.exit q₂ = false) :
    (execAutoConsens A₁ A₂).next (q₁, q₂) =
      (A₂.next q₂).map fun t₂ ↦
        (t₂.1, (t₂.2.map fun r ↦ A₁.sleepState (A₂.typeState r)).zip t₂.2) := by
  have hhc : execHaveConsensus A₁ A₂ q₁ q₂ = true := by simp [execHaveConsensus, htype]
  simp [execAutoConsens, hhc, h1, h2]

/-- Exact transition-level equivalence between the executable Haskell `Consensus Listing`
(`execAutoConsens`) and the relational specification `binaryConsensusAuto` (`paper.md:342-365`). -/
public theorem toExitAutomaton_execAutoConsens_trans {S : Type u} [DecidableEq S]
    {Q₁ : Type v₁} {Q₂ : Type v₂}
    (A₁ : ExecExitAutomaton S Q₁) (A₂ : ExecExitAutomaton S Q₂)
    (q : Q₁ × Q₂) (e : ExtProd S) (qs : List (Q₁ × Q₂)) :
    (execAutoConsens A₁ A₂).toExitAutomaton.trans q e qs ↔
      (binaryConsensusAuto A₁.toExitAutomaton A₂.toExitAutomaton).trans q e qs := by
  rw [binaryConsensusAuto_trans_iff]
  change (e, qs) ∈ (execAutoConsens A₁ A₂).next q ↔ _
  have hty1 : A₁.toExitAutomaton.typeState q.1 = A₁.typeState q.1 := rfl
  have hty2 : A₂.toExitAutomaton.typeState q.2 = A₂.typeState q.2 := rfl
  have hex1 : A₁.toExitAutomaton.exit q.1 = A₁.exit q.1 := rfl
  have hex2 : A₂.toExitAutomaton.exit q.2 = A₂.exit q.2 := rfl
  rw [hty1, hty2, hex1, hex2]
  dsimp only [execAutoConsens]
  by_cases htype : A₁.typeState q.1 = A₂.typeState q.2
  · have hhc : execHaveConsensus A₁ A₂ q.1 q.2 = true := by
      simp [execHaveConsensus, htype]
    simp only [hhc, htype, ↓reduceIte, true_and]
    cases h1 : A₁.exit q.1 <;> cases h2 : A₂.exit q.2
    · by_cases hconf : StateConflict A₁.toExitAutomaton A₂.toExitAutomaton q.1 q.2
      · have hconf_b : execAreInConflict A₁ A₂ q.1 q.2 = true :=
          (execAreInConflict_eq_true_iff A₁ A₂ q.1 q.2).mpr hconf
        simp [hconf, hconf_b]
      · have hconf_b : execAreInConflict A₁ A₂ q.1 q.2 = false :=
          Bool.eq_false_iff.mpr fun h ↦ hconf ((execAreInConflict_eq_true_iff A₁ A₂ q.1 q.2).mp h)
        simp only [hconf, hconf_b, Bool.false_eq_true, ↓reduceIte, false_and, false_or,
          not_false_eq_true, true_and, List.mem_flatMap, List.mem_filterMap]
        constructor
        · rintro ⟨⟨e₁, qs₁⟩, ht₁, ⟨e₂, qs₂⟩, ht₂, hif⟩
          split_ifs at hif with hcond
          rcases hcond with ⟨rfl, hlen⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hif
          rcases hif with ⟨rfl, rfl⟩
          exact ⟨by simpa [ExecExitAutomaton.toExitAutomaton,
              List.map_fst_zip (le_of_eq hlen)] using ht₁,
            by simpa [ExecExitAutomaton.toExitAutomaton,
              List.map_snd_zip (le_of_eq hlen.symm)] using ht₂⟩
        · rintro ⟨ht₁, ht₂⟩
          refine ⟨(e, qs.map Prod.fst), ht₁, (e, qs.map Prod.snd), ht₂, ?_⟩
          simp [list_zip_map_fst_snd]
    · simp only [List.mem_map, ExecExitAutomaton.toExitAutomaton]
      constructor
      · rintro ⟨⟨e₁, qs₁⟩, ht₁, hEq⟩
        simp only [Prod.mk.injEq] at hEq
        rcases hEq with ⟨rfl, rfl⟩
        have hlen : qs₁.length = (qs₁.map fun r ↦ A₂.sleepState (A₁.typeState r)).length := by simp
        refine ⟨by simpa [List.map_fst_zip (le_of_eq hlen)] using ht₁, ?_⟩
        rw [List.map_snd_zip (le_of_eq hlen.symm), List.map_fst_zip (le_of_eq hlen)]
      · rintro ⟨ht₁, hsnd⟩
        refine ⟨(e, qs.map Prod.fst), ht₁, Prod.ext rfl ?_⟩
        rw [← hsnd]
        exact list_zip_map_fst_snd qs
    · simp only [List.mem_map, ExecExitAutomaton.toExitAutomaton]
      constructor
      · rintro ⟨⟨e₂, qs₂⟩, ht₂, hEq⟩
        simp only [Prod.mk.injEq] at hEq
        rcases hEq with ⟨rfl, rfl⟩
        have hlen : (qs₂.map fun r ↦ A₁.sleepState (A₂.typeState r)).length = qs₂.length := by simp
        refine ⟨by simpa [List.map_snd_zip (le_of_eq hlen.symm)] using ht₂, ?_⟩
        rw [List.map_fst_zip (le_of_eq hlen), List.map_snd_zip (le_of_eq hlen.symm)]
      · rintro ⟨ht₂, hfst⟩
        refine ⟨(e, qs.map Prod.snd), ht₂, Prod.ext rfl ?_⟩
        rw [← hfst]
        exact list_zip_map_fst_snd qs
    · simp only [List.mem_flatMap, List.mem_filterMap, ExecExitAutomaton.toExitAutomaton]
      constructor
      · rintro ⟨⟨e₁, qs₁⟩, ht₁, ⟨e₂, qs₂⟩, ht₂, hif⟩
        split_ifs at hif with hcond
        rcases hcond with ⟨hc1, hc2, rfl⟩
        simp only [List.isEmpty_iff] at hc1 hc2
        subst hc1; subst hc2
        simp only [Option.some.injEq, Prod.mk.injEq] at hif
        rcases hif with ⟨rfl, rfl⟩
        exact ⟨ht₁, ht₂, rfl⟩
      · rintro ⟨ht₁, ht₂, rfl⟩
        exact ⟨(e, []), ht₁, (e, []), ht₂, by simp⟩
  · have hhc : execHaveConsensus A₁ A₂ q.1 q.2 = false := by
      simp [execHaveConsensus, htype]
    simp [hhc, htype]

/-- Exact language-level equivalence between `execAutoConsens` (`Consensus Listing`) and
`binaryConsensusAuto` (`paper.md:342-365`). -/
public theorem toExitAutomaton_execAutoConsens_accepts {S : Type u} [DecidableEq S]
    {Q₁ : Type v₁} {Q₂ : Type v₂}
    (A₁ : ExecExitAutomaton S Q₁) (A₂ : ExecExitAutomaton S Q₂)
    (q : Q₁ × Q₂) (t : LTree (ExtProd S)) :
    (execAutoConsens A₁ A₂).toExitAutomaton.Accepts q t ↔
      (binaryConsensusAuto A₁.toExitAutomaton A₂.toExitAutomaton).Accepts q t := by
  induction t using LTree.recOn' generalizing q with
  | hnode e cs ih =>
    constructor
    · intro hacc
      cases hacc with
      | @node _ _ qs _ ht hcs =>
        refine .node ((toExitAutomaton_execAutoConsens_trans A₁ A₂ q e qs).mp ht) ?_
        refine List.forall₂_of_length_eq_of_get hcs.length_eq fun i hi₁ hi₂ ↦ ?_
        simp only [List.get_eq_getElem]
        exact (ih cs[i] (List.getElem_mem hi₂) qs[i]).mp
          ((List.forall₂_iff_get.mp hcs).2 i hi₁ hi₂)
    · intro hacc
      cases hacc with
      | @node _ _ qs _ ht hcs =>
        refine .node ((toExitAutomaton_execAutoConsens_trans A₁ A₂ q e qs).mpr ht) ?_
        refine List.forall₂_of_length_eq_of_get hcs.length_eq fun i hi₁ hi₂ ↦ ?_
        simp only [List.get_eq_getElem]
        exact (ih cs[i] (List.getElem_mem hi₂) qs[i]).mpr
          ((List.forall₂_iff_get.mp hcs).2 i hi₁ hi₂)

end Papers.arxiv_2009_00867
