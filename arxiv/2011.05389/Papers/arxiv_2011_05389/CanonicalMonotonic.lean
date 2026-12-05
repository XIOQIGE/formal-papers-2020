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

public import Papers.arxiv_2011_05389.MonotonicComplexity
public import Papers.arxiv_2011_05389.DetCounterexample

/-!
# Canonical Minimal SFAs Over Monotonic Algebras (§5.2.2, Lemma `lemma:canonical`)

This module formalizes Lemma `lemma:canonical` (`main.tex:622-644`) of `arXiv:2011.05389` and
provides concrete non-degenerate joint non-vacuity witnesses across the paper's main theorems:

1. **Counterexample to unguarded Part (1) (`minimal_state_neat_nonunique_counterexample`)**:
   Minimizing states alone does not uniquely determine a deterministic complete feasible
   atomic-neat SFA over a monotonic algebra — `univSFA1` (`[0, ∞)`) and `univSFA2`
   (`[0, 5), [5, ∞)`) are two non-isomorphic 1-state deterministic complete feasible atomic-neat
   SFAs over `natIntervalAlgebra` accepting `ℕ*`.
2. **Minimal-transition characterization (`SFA.isStrictlySeparated_of_minTransitions`)**:
   Among deterministic complete interval-atomic SFAs with a fixed state set and language,
   minimizing the number of transitions forces `SFA.IsStrictlySeparated` (no two transitions
   between the same `(q, q')` share an endpoint `I₁.hi = I₂.lo`).
3. **Repaired Lemma `lemma:canonical`, Part (1) (`lemma_canonical_neat`,
   `canonical_neat_unique_iso`)**:
   Every regular language recognized by an SFA over a monotonic algebra admits a canonical
   minimal-state, strictly-separated (minimal-transition) deterministic complete feasible
   interval-atomic SFA `SFA.canonicalNeatMonotonic`, unique up to **unique** `SFA.Iso`
   (combining `Cslib.Automata.DA.FinAcc.unique_minimal` and `canonicalIntervals_unique`).
4. **Lemma `lemma:canonical`, Part (2) (`lemma_canonical_normalized`,
   `canonical_normalized_unique_iso`)**:
   Every regular language recognized by an SFA over a monotonic algebra admits a canonical
   minimal-state deterministic complete feasible normalized SFA `SFA.canonicalNormalizedMonotonic`
   with canonical predicates (`t.pred = canonicalFormula t.pred`), unique up to **unique**
   `SFA.Iso`.
5. **Joint non-vacuity witnesses**: concrete non-degenerate instantiations on `exampleSFA`
   (Example 3 / Figure 1 over `natIntervalAlgebra`) and `detCounterexSFA` (over
   `propositionalAlgebra 3`).
-/

public section

namespace Papers.arxiv_2011_05389

open Cslib Cslib.Automata

/-! ### Part 1: Counterexample to Unguarded Part (1) of Lemma `lemma:canonical` -/

section CanonicalCounterexample

/-- Single-transition 1-state atomic-neat SFA over `natIntervalAlgebra` accepting `ℕ*`. -/
def univSFA1 : SFA natIntervalAlgebra.toEBA Unit where
  start := ()
  transitions := {⟨(), .atom ⟨(0 : WithTop ℕ), ⊤, WithTop.coe_lt_top 0⟩, ()⟩}
  accept := {()}

/-- Two-transition 1-state atomic-neat SFA over `natIntervalAlgebra` accepting `ℕ*`
(splits `[0, ∞)` into adjacent intervals `[0, 5)` and `[5, ∞)`). -/
def univSFA2 : SFA natIntervalAlgebra.toEBA Unit where
  start := ()
  transitions :=
    {⟨(), .atom ⟨(0 : WithTop ℕ), (5 : WithTop ℕ), Nat.cast_lt.mpr (by decide : (0 : ℕ) < 5)⟩, ()⟩,
     ⟨(), .atom ⟨(5 : WithTop ℕ), ⊤, WithTop.coe_lt_top 5⟩, ()⟩}
  accept := {()}

/-- Counterexample to unguarded Part (1) of Lemma `lemma:canonical` (`main.tex:622-634`):
`univSFA1` and `univSFA2` are both 1-state (minimal-state), deterministic, complete, feasible,
and atomic-neat SFAs over `natIntervalAlgebra` accepting `ℕ*`, yet they are not isomorphic
(`IsEmpty (univSFA1.Iso univSFA2)`). -/
theorem minimal_state_neat_nonunique_counterexample :
    univSFA1.IsDeterministic ∧ univSFA1.IsComplete ∧ univSFA1.IsFeasible ∧
    univSFA1.IsAtomicNeat ∧ univSFA1.stateCount = 1 ∧
    univSFA2.IsDeterministic ∧ univSFA2.IsComplete ∧ univSFA2.IsFeasible ∧
    univSFA2.IsAtomicNeat ∧ univSFA2.stateCount = 1 ∧
    univSFA1.language = univSFA2.language ∧
    IsEmpty (univSFA1.Iso univSFA2) := by
  have hDet1 : univSFA1.IsDeterministic := by
    rw [SFA.isDeterministic_iff]
    intro t₁ ht₁ t₂ ht₂ _ _ _ _
    simp only [univSFA1, Finset.mem_singleton] at ht₁ ht₂
    rw [ht₁, ht₂]
  have hComp1 : univSFA1.IsComplete := by
    rw [SFA.isComplete_iff]
    intro q n
    cases q
    refine ⟨⟨(), .atom ⟨(0 : WithTop ℕ), ⊤, WithTop.coe_lt_top 0⟩, ()⟩,
      by simp [univSFA1], rfl, ?_⟩
    simp [MonotonicAlgebra.mem_intervalDenote]
  have hFeas1 : univSFA1.IsFeasible := by
    rw [SFA.isFeasible_iff]
    intro t ht
    simp only [univSFA1, Finset.mem_singleton] at ht
    subst ht
    exact ⟨0, by simp [MonotonicAlgebra.mem_intervalDenote]⟩
  have hAtom1 : univSFA1.IsAtomicNeat := by
    rw [SFA.isAtomicNeat_iff]
    intro t ht
    simp only [univSFA1, Finset.mem_singleton] at ht
    subst ht
    exact .atom _
  have hDet2 : univSFA2.IsDeterministic := by
    rw [SFA.isDeterministic_iff]
    intro t₁ ht₁ t₂ ht₂ _ n hn₁ hn₂
    simp only [univSFA2, Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
    rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
    · rfl
    · simp only [MonotonicAlgebra.toEBA_denote, BoolFormula.denote_atom,
        MonotonicAlgebra.mem_intervalDenote, natIntervalAlgebra_emb] at hn₁ hn₂
      exact absurd hn₂.1 (not_le.mpr hn₁.2)
    · simp only [MonotonicAlgebra.toEBA_denote, BoolFormula.denote_atom,
        MonotonicAlgebra.mem_intervalDenote, natIntervalAlgebra_emb] at hn₁ hn₂
      exact absurd hn₁.1 (not_le.mpr hn₂.2)
    · rfl
  have hComp2 : univSFA2.IsComplete := by
    rw [SFA.isComplete_iff]
    intro q n
    cases q
    by_cases h5 : n < 5
    · refine ⟨⟨(), .atom ⟨(0 : WithTop ℕ), (5 : WithTop ℕ),
        Nat.cast_lt.mpr (by decide : (0 : ℕ) < 5)⟩, ()⟩, by simp [univSFA2], rfl, ?_⟩
      simp [MonotonicAlgebra.mem_intervalDenote, h5]
    · refine ⟨⟨(), .atom ⟨(5 : WithTop ℕ), ⊤, WithTop.coe_lt_top 5⟩, ()⟩,
        by simp [univSFA2], rfl, ?_⟩
      simp [MonotonicAlgebra.mem_intervalDenote]
      omega
  have hFeas2 : univSFA2.IsFeasible := by
    rw [SFA.isFeasible_iff]
    intro t ht
    simp only [univSFA2, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨0, by simp [MonotonicAlgebra.mem_intervalDenote]⟩
    · exact ⟨5, by
        rw [MonotonicAlgebra.toEBA_denote, BoolFormula.denote_atom,
          MonotonicAlgebra.mem_intervalDenote, natIntervalAlgebra_emb]
        exact ⟨le_rfl, WithTop.coe_lt_top 5⟩⟩
  have hAtom2 : univSFA2.IsAtomicNeat := by
    rw [SFA.isAtomicNeat_iff]
    intro t ht
    simp only [univSFA2, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> exact .atom _
  have hlang : univSFA1.language = univSFA2.language := by
    ext w
    have h1 : w ∈ univSFA1.language := by
      obtain ⟨q, hrun⟩ := SFA.exists_runFrom_of_complete hComp1 univSFA1.start w
      cases q
      exact (SFA.mem_language_iff univSFA1 w).mpr ⟨(), by simp [univSFA1], hrun⟩
    have h2 : w ∈ univSFA2.language := by
      obtain ⟨q, hrun⟩ := SFA.exists_runFrom_of_complete hComp2 univSFA2.start w
      cases q
      exact (SFA.mem_language_iff univSFA2 w).mpr ⟨(), by simp [univSFA2], hrun⟩
    exact iff_of_true h1 h2
  have hnoiso : IsEmpty (univSFA1.Iso univSFA2) := by
    refine ⟨fun e ↦ ?_⟩
    have ht1 : Transition.mk () (.atom ⟨(0 : WithTop ℕ), ⊤, WithTop.coe_lt_top 0⟩) () ∈
        univSFA1.transitions := by simp [univSFA1]
    have ht2 := (e.map_transitions _).mp ht1
    simp only [univSFA2, Finset.mem_insert, Finset.mem_singleton, Transition.ext_iff,
      BoolFormula.atom.injEq, IntervalAtom.ext_iff] at ht2
    rcases ht2 with ⟨_, ⟨_, htop⟩, _⟩ | ⟨_, ⟨h05, _⟩, _⟩
    · exact absurd htop (ne_of_gt (WithTop.coe_lt_top 5))
    · have : (0 : ℕ) = 5 := Nat.cast_inj.mp h05
      omega
  exact ⟨hDet1, hComp1, hFeas1, hAtom1, by simp [SFA.stateCount_eq],
    hDet2, hComp2, hFeas2, hAtom2, by simp [SFA.stateCount_eq], hlang, hnoiso⟩

end CanonicalCounterexample

/-! ### Part 2: Interval-Atomic, Strictly-Separated, and Canonical-Predicate Predicates -/

section CanonicalPredicates

variable {D E Q : Type*} [LinearOrder E] [OrderBot E] [OrderTop E]

/-- An SFA over a monotonic algebra is **interval-atomic** if every transition predicate is a
single atomic interval `.atom I` (implies `IsAtomicNeat`, `IsNeat`, and `IsFeasible`). -/
def SFA.IsIntervalAtomic {MA : MonotonicAlgebra D E} (M : SFA MA.toEBA Q) : Prop :=
  ∀ t ∈ M.transitions, ∃ I : IntervalAtom E, t.pred = .atom I

theorem SFA.isIntervalAtomic_iff {MA : MonotonicAlgebra D E} (M : SFA MA.toEBA Q) :
    M.IsIntervalAtomic ↔ ∀ t ∈ M.transitions, ∃ I : IntervalAtom E, t.pred = .atom I := Iff.rfl

/-- Every interval-atomic SFA is atomic-neat, neat, and feasible. -/
theorem SFA.IsIntervalAtomic.to_atomicNeat_feasible {MA : MonotonicAlgebra D E}
    {M : SFA MA.toEBA Q} (h : M.IsIntervalAtomic) :
    M.IsAtomicNeat ∧ M.IsNeat ∧ M.IsFeasible := by
  have hA : M.IsAtomicNeat := by
    rw [SFA.isAtomicNeat_iff]
    intro t ht
    obtain ⟨I, hI⟩ := h t ht
    rw [hI]; exact .atom I
  refine ⟨hA, hA.isNeat, ?_⟩
  rw [SFA.isFeasible_iff]
  intro t ht
  obtain ⟨I, hI⟩ := h t ht
  rw [hI]; simpa using MA.intervalDenote_nonempty I

/-- An SFA over a monotonic algebra is **strictly separated** (merged / minimal-transition) if
distinct transitions between the same `(src, dst)` labeled by atomic intervals have strictly
separated intervals (`I₁.hi < I₂.lo ∨ I₂.hi < I₁.lo`), i.e., no two adjacent intervals
`I₁.hi = I₂.lo` can be merged into one transition. -/
def SFA.IsStrictlySeparated {MA : MonotonicAlgebra D E} (M : SFA MA.toEBA Q) : Prop :=
  ∀ t₁ ∈ M.transitions, ∀ t₂ ∈ M.transitions,
    t₁.src = t₂.src → t₁.dst = t₂.dst → t₁ ≠ t₂ →
    ∀ I₁ I₂ : IntervalAtom E, t₁.pred = .atom I₁ → t₂.pred = .atom I₂ →
      I₁.hi < I₂.lo ∨ I₂.hi < I₁.lo

theorem SFA.isStrictlySeparated_iff {MA : MonotonicAlgebra D E} (M : SFA MA.toEBA Q) :
    M.IsStrictlySeparated ↔
      ∀ t₁ ∈ M.transitions, ∀ t₂ ∈ M.transitions,
        t₁.src = t₂.src → t₁.dst = t₂.dst → t₁ ≠ t₂ →
        ∀ I₁ I₂ : IntervalAtom E, t₁.pred = .atom I₁ → t₂.pred = .atom I₂ →
          I₁.hi < I₂.lo ∨ I₂.hi < I₁.lo := Iff.rfl

/-- An SFA over a monotonic algebra has **canonical predicates** if every transition predicate
equals its own `canonicalFormula` (`main.tex:611-615, 639-643`). -/
def SFA.HasCanonicalPredicates {MA : MonotonicAlgebra D E} (M : SFA MA.toEBA Q) : Prop :=
  ∀ t ∈ M.transitions, t.pred = canonicalFormula t.pred

theorem SFA.hasCanonicalPredicates_iff {MA : MonotonicAlgebra D E} (M : SFA MA.toEBA Q) :
    M.HasCanonicalPredicates ↔ ∀ t ∈ M.transitions, t.pred = canonicalFormula t.pred := Iff.rfl

/-- Minimizing transitions forces strict separation: if a deterministic, complete, interval-atomic
SFA `M` over a monotonic algebra has minimum `transitions.card` among all deterministic, complete,
interval-atomic SFAs on `Q` accepting `M.language`, then `M` is strictly separated. -/
theorem SFA.isStrictlySeparated_of_minTransitions
    {MA : MonotonicAlgebra D E} {M : SFA MA.toEBA Q}
    (hDet : M.IsDeterministic) (hComp : M.IsComplete) (hIA : M.IsIntervalAtomic)
    (hMinTr : ∀ M' : SFA MA.toEBA Q,
      M'.IsDeterministic → M'.IsComplete → M'.IsIntervalAtomic → M'.language = M.language →
        M.transitions.card ≤ M'.transitions.card) :
    M.IsStrictlySeparated := by
  classical
  intro t₁ ht₁ t₂ ht₂ hsrc hdst hne I₁ I₂ hp₁ hp₂
  by_contra hnot
  push Not at hnot
  -- By determinism, `I₁` and `I₂` have disjoint denotations, so `I₁.hi ≤ I₂.lo ∨ I₂.hi ≤ I₁.lo`.
  have hdisj : I₁.hi ≤ I₂.lo ∨ I₂.hi ≤ I₁.lo := by
    by_contra h
    push Not at h
    have hlt : max I₁.lo I₂.lo < min I₁.hi I₂.hi := by
      simp only [max_lt_iff, lt_min_iff]
      exact ⟨⟨I₁.lt, h.1⟩, ⟨h.2, I₂.lt⟩⟩
    obtain ⟨d, hd1, hd2⟩ := MA.exists_mem_Ico (max I₁.lo I₂.lo) (min I₁.hi I₂.hi) hlt
    have hdI₁ : d ∈ MA.toEBA.denote t₁.pred := by
      rw [hp₁, MonotonicAlgebra.toEBA_denote, BoolFormula.denote_atom,
        MonotonicAlgebra.mem_intervalDenote]
      exact ⟨le_trans (le_max_left _ _) hd1, lt_of_lt_of_le hd2 (min_le_left _ _)⟩
    have hdI₂ : d ∈ MA.toEBA.denote t₂.pred := by
      rw [hp₂, MonotonicAlgebra.toEBA_denote, BoolFormula.denote_atom,
        MonotonicAlgebra.mem_intervalDenote]
      exact ⟨le_trans (le_max_right _ _) hd1, lt_of_lt_of_le hd2 (min_le_right _ _)⟩
    exact hne ((SFA.isDeterministic_iff M).mp hDet t₁ ht₁ t₂ ht₂ hsrc d hdI₁ hdI₂)
  -- Hence `I₁` and `I₂` are adjacent (`I₁.hi = I₂.lo` or `I₂.hi = I₁.lo`), so they merge!
  let Im : IntervalAtom E :=
    ⟨min I₁.lo I₂.lo, max I₁.hi I₂.hi,
      lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le I₁.lt (le_max_left _ _))⟩
  have hIm_den : ∀ d : D, d ∈ MA.intervalDenote Im ↔
      d ∈ MA.intervalDenote I₁ ∨ d ∈ MA.intervalDenote I₂ := by
    intro d
    simp only [Im, MonotonicAlgebra.mem_intervalDenote, min_le_iff, lt_max_iff]
    constructor
    · rintro ⟨hlo | hlo, hhi | hhi⟩
      · exact Or.inl ⟨hlo, hhi⟩
      · rcases lt_or_ge (MA.emb d) I₁.hi with h | h
        · exact Or.inl ⟨hlo, h⟩
        · exact Or.inr ⟨le_trans hnot.1 h, hhi⟩
      · rcases lt_or_ge (MA.emb d) I₂.hi with h | h
        · exact Or.inr ⟨hlo, h⟩
        · exact Or.inl ⟨le_trans hnot.2 h, hhi⟩
      · exact Or.inr ⟨hlo, hhi⟩
    · rintro (⟨hlo, hhi⟩ | ⟨hlo, hhi⟩)
      · exact ⟨Or.inl hlo, Or.inl hhi⟩
      · exact ⟨Or.inr hlo, Or.inr hhi⟩
  let tm : Transition Q (BoolFormula (IntervalAtom E)) := ⟨t₁.src, .atom Im, t₁.dst⟩
  let M' : SFA MA.toEBA Q :=
    { start := M.start
      transitions := insert tm ((M.transitions.erase t₁).erase t₂)
      accept := M.accept }
  have hstep_eq : ∀ q q' d,
      (∃ ψ, ⟨q, ψ, q'⟩ ∈ M'.transitions ∧ d ∈ MA.toEBA.denote ψ) ↔
        (∃ ψ, ⟨q, ψ, q'⟩ ∈ M.transitions ∧ d ∈ MA.toEBA.denote ψ) := by
    intro q q' d
    constructor
    · rintro ⟨ψ, ht, hd⟩
      simp only [M', Finset.mem_insert, Finset.mem_erase] at ht
      rcases ht with htm | ⟨_, _, htM⟩
      · have hs : q = t₁.src := congrArg Transition.src htm
        have hp : ψ = .atom Im := congrArg Transition.pred htm
        have hd' : q' = t₁.dst := congrArg Transition.dst htm
        subst hs; subst hp; subst hd'
        rw [MonotonicAlgebra.toEBA_denote, BoolFormula.denote_atom, hIm_den] at hd
        rcases hd with h1 | h2
        · refine ⟨t₁.pred, ?_, ?_⟩
          · cases t₁; exact ht₁
          · rw [hp₁]; simpa using h1
        · refine ⟨t₂.pred, ?_, ?_⟩
          · rw [hsrc, hdst]; cases t₂; exact ht₂
          · rw [hp₂]; simpa using h2
      · exact ⟨ψ, htM, hd⟩
    · rintro ⟨ψ, ht, hd⟩
      by_cases h1 : Transition.mk q ψ q' = t₁
      · refine ⟨.atom Im, ?_, ?_⟩
        · have hs : q = t₁.src := congrArg Transition.src h1
          have hds : q' = t₁.dst := congrArg Transition.dst h1
          subst hs; subst hds
          exact Finset.mem_insert_self _ _
        · have hp : ψ = t₁.pred := congrArg Transition.pred h1
          subst hp
          rw [MonotonicAlgebra.toEBA_denote, BoolFormula.denote_atom, hIm_den]
          exact Or.inl (by rw [hp₁] at hd; simpa using hd)
      · by_cases h2 : Transition.mk q ψ q' = t₂
        · refine ⟨.atom Im, ?_, ?_⟩
          · have hs : q = t₁.src := (congrArg Transition.src h2).trans hsrc.symm
            have hds : q' = t₁.dst := (congrArg Transition.dst h2).trans hdst.symm
            subst hs; subst hds
            exact Finset.mem_insert_self _ _
          · have hp : ψ = t₂.pred := congrArg Transition.pred h2
            subst hp
            rw [MonotonicAlgebra.toEBA_denote, BoolFormula.denote_atom, hIm_den]
            exact Or.inr (by rw [hp₂] at hd; simpa using hd)
        · exact ⟨ψ, Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨h2, Finset.mem_erase.mpr ⟨h1, ht⟩⟩), hd⟩
  have hDet' : M'.IsDeterministic := by
    rw [SFA.isDeterministic_iff]
    intro u₁ hu₁ u₂ hu₂ husrc d hd₁ hd₂
    simp only [M', Finset.mem_insert, Finset.mem_erase] at hu₁ hu₂
    rcases hu₁ with rfl | ⟨hu₁2, hu₁1, hu₁M⟩ <;> rcases hu₂ with rfl | ⟨hu₂2, hu₂1, hu₂M⟩
    · rfl
    · rw [MonotonicAlgebra.toEBA_denote, BoolFormula.denote_atom, hIm_den] at hd₁
      rcases hd₁ with h1 | h2
      · exact absurd ((SFA.isDeterministic_iff M).mp hDet t₁ ht₁ u₂ hu₂M husrc d
          (by rw [hp₁]; simpa using h1) hd₂).symm hu₂1
      · exact absurd ((SFA.isDeterministic_iff M).mp hDet t₂ ht₂ u₂ hu₂M (hsrc.symm.trans husrc) d
          (by rw [hp₂]; simpa using h2) hd₂).symm hu₂2
    · rw [MonotonicAlgebra.toEBA_denote, BoolFormula.denote_atom, hIm_den] at hd₂
      rcases hd₂ with h1 | h2
      · exact absurd ((SFA.isDeterministic_iff M).mp hDet u₁ hu₁M t₁ ht₁ husrc d hd₁
          (by rw [hp₁]; simpa using h1)) hu₁1
      · exact absurd ((SFA.isDeterministic_iff M).mp hDet u₁ hu₁M t₂ ht₂ (husrc.trans hsrc) d hd₁
          (by rw [hp₂]; simpa using h2)) hu₁2
    · exact (SFA.isDeterministic_iff M).mp hDet u₁ hu₁M u₂ hu₂M husrc d hd₁ hd₂
  have hComp' : M'.IsComplete := by
    rw [SFA.isComplete_iff]
    intro q d
    obtain ⟨t, ht, hsrc', hd⟩ := (SFA.isComplete_iff M).mp hComp q d
    obtain ⟨ψ, ht', hd'⟩ := (hstep_eq q t.dst d).mpr ⟨t.pred, by
      cases t; dsimp only at hsrc'; subst hsrc'; exact ht, hd⟩
    exact ⟨⟨q, ψ, t.dst⟩, ht', rfl, hd'⟩
  have hIA' : M'.IsIntervalAtomic := by
    intro t ht
    simp only [M', Finset.mem_insert, Finset.mem_erase] at ht
    rcases ht with rfl | ⟨_, _, htM⟩
    · exact ⟨Im, rfl⟩
    · exact hIA t htM
  have hLang' : M'.language = M.language := by
    have hrun : ∀ q q' w, M'.RunFrom q w q' ↔ M.RunFrom q w q' := by
      intro q q' w
      induction w generalizing q with
      | nil =>
        constructor <;> (intro h; cases h; exact .nil _)
      | cons d rest ih =>
        constructor
        · intro h
          cases h with
          | @cons _ q₁ _ _ _ ψ ht hd hrest =>
            obtain ⟨ψ', ht', hd'⟩ := (hstep_eq q q₁ d).mp ⟨ψ, ht, hd⟩
            exact .cons ht' hd' ((ih q₁).mp hrest)
        · intro h
          cases h with
          | @cons _ q₁ _ _ _ ψ ht hd hrest =>
            obtain ⟨ψ', ht', hd'⟩ := (hstep_eq q q₁ d).mpr ⟨ψ, ht, hd⟩
            exact .cons ht' hd' ((ih q₁).mpr hrest)
    ext w
    simp only [SFA.mem_language_iff, M']
    constructor
    · rintro ⟨q, hq, h⟩; exact ⟨q, hq, (hrun M.start q w).mp h⟩
    · rintro ⟨q, hq, h⟩; exact ⟨q, hq, (hrun M.start q w).mpr h⟩
  have hcard_lt : M'.transitions.card < M.transitions.card := by
    dsimp only [M']
    have ht2_in : t₂ ∈ M.transitions.erase t₁ := Finset.mem_erase.mpr ⟨hne.symm, ht₂⟩
    have hc1 := Finset.card_erase_add_one ht₁
    have hc2 := Finset.card_erase_add_one ht2_in
    have hins := Finset.card_insert_le tm ((M.transitions.erase t₁).erase t₂)
    omega
  exact not_lt.mpr (hMinTr M' hDet' hComp' hIA' hLang') hcard_lt

end CanonicalPredicates

/-! ### Part 3: Canonical Interval-List Recovery for Strictly-Separated Sets -/

section InsertSepHelper

variable {E : Type*} [LinearOrder E]

/-- When `I` is strictly separated from every interval in `L`, `insertInterval I L` performs no
merges and has exact membership `X = I ∨ X ∈ L`. -/
private theorem mem_insertInterval_of_sep (I : IntervalAtom E) (L : List (IntervalAtom E))
    (hsep : ∀ J ∈ L, I.hi < J.lo ∨ J.hi < I.lo) (X : IntervalAtom E) :
    X ∈ insertInterval I L ↔ X = I ∨ X ∈ L := by
  induction L with
  | nil => simp
  | cons J rest ih =>
    have hrest : ∀ K ∈ rest, I.hi < K.lo ∨ K.hi < I.lo :=
      fun K hK ↦ hsep K (List.mem_cons_of_mem J hK)
    rcases hsep J (by simp) with h1 | h2
    · rw [insertInterval_cons_of_lt rest h1]
      simp
    · rw [insertInterval_cons_of_gt rest h2]
      simp only [List.mem_cons, ih hrest]
      tauto

/-- Folding `insertInterval` over a `Nodup` strictly-separated list yields a canonical interval
list with the exact same elements. -/
private theorem foldr_insertInterval_of_sep (l : List (IntervalAtom E)) (hnodup : l.Nodup)
    (hsep : ∀ I ∈ l, ∀ J ∈ l, I ≠ J → I.hi < J.lo ∨ J.hi < I.lo) :
    IsCanonicalIntervals (l.foldr insertInterval []) ∧
    ∀ X, X ∈ l.foldr insertInterval [] ↔ X ∈ l := by
  induction l with
  | nil => exact ⟨isCanonicalIntervals_nil, by simp⟩
  | cons a rest ih =>
    obtain ⟨hanot, hnodup'⟩ := List.nodup_cons.mp hnodup
    obtain ⟨hcan', hmem'⟩ := ih hnodup' (fun I hI J hJ ↦
      hsep I (List.mem_cons_of_mem a hI) J (List.mem_cons_of_mem a hJ))
    refine ⟨isCanonicalIntervals_insertInterval a hcan', fun X ↦ ?_⟩
    simp only [List.foldr_cons, List.mem_cons]
    rw [mem_insertInterval_of_sep a (rest.foldr insertInterval []) (fun J hJ ↦ by
      have hJ' := (hmem' J).mp hJ
      exact hsep a (by simp) J (List.mem_cons_of_mem a hJ') (fun h ↦ hanot (h ▸ hJ'))), hmem']

end InsertSepHelper

/-! ### Part 4: Canonical Minimal Neat and Normalized SFAs (Lemma `lemma:canonical`) -/

section CanonicalConstructions

variable {D : Type} {E : Type*} [LinearOrder E] [OrderBot E] [OrderTop E]
variable {Q : Type}

/-- Helper: canonical interval list for the transition set `{d | NerodeCongruenceDA.tr c d = c'}`
computed from a deterministic complete SFA `M` over `MA.toEBA`. -/
private noncomputable def canonPairIntervals [Fintype Q] [DecidableEq Q]
    (MA : MonotonicAlgebra D E) {M : SFA MA.toEBA Q}
    (hDet : M.IsDeterministic) (hComp : M.IsComplete)
    (c c' : M.language.NerodeQuotient) : List (IntervalAtom E) := by
  classical
  exact (((M.minimize hDet hComp).transitions.filter
      (fun t ↦ t.src = c ∧ t.dst = c')).toList.map (fun t ↦ toCanonicalIntervals t.pred)).foldr
    unionIntervals []

private theorem isCanonicalIntervals_canonPairIntervals [Fintype Q] [DecidableEq Q]
    (MA : MonotonicAlgebra D E) {M : SFA MA.toEBA Q}
    (hDet : M.IsDeterministic) (hComp : M.IsComplete)
    (c c' : M.language.NerodeQuotient) :
    IsCanonicalIntervals (canonPairIntervals MA hDet hComp c c') := by
  classical
  dsimp only [canonPairIntervals]
  generalize (((M.minimize hDet hComp).transitions.filter
      (fun t ↦ t.src = c ∧ t.dst = c')).toList) = ls
  induction ls with
  | nil => exact isCanonicalIntervals_nil
  | cons t rest ih => exact isCanonicalIntervals_unionIntervals _ ih

private theorem mem_denoteIntervals_canonPairIntervals [Fintype Q] [DecidableEq Q]
    (MA : MonotonicAlgebra D E) {M : SFA MA.toEBA Q}
    (hDet : M.IsDeterministic) (hComp : M.IsComplete)
    (c c' : M.language.NerodeQuotient) (d : D) :
    d ∈ denoteIntervals MA (canonPairIntervals MA hDet hComp c c') ↔
      c' = (M.language.NerodeCongruenceDA).tr c d := by
  classical
  have hfold : ∀ ls : List (Transition M.language.NerodeQuotient (BoolFormula (IntervalAtom E))),
      d ∈ denoteIntervals MA ((ls.map (fun t ↦ toCanonicalIntervals t.pred)).foldr
        unionIntervals []) ↔ ∃ t ∈ ls, d ∈ MA.toEBA.denote t.pred := by
    intro ls
    induction ls with
    | nil => simp [mem_denoteIntervals]
    | cons t rest ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [mem_denoteIntervals_unionIntervals, denoteIntervals_toCanonicalIntervals, ih]
      simp only [MonotonicAlgebra.toEBA_denote, List.mem_cons, exists_eq_or_imp]
  dsimp only [canonPairIntervals]
  rw [hfold, ← SFA.minimize_step_eq hDet hComp c c' d]
  simp only [Finset.mem_toList, Finset.mem_filter]
  constructor
  · rintro ⟨t, ⟨ht, hsrc, hdst⟩, hd⟩
    exact ⟨t.pred, by cases t; dsimp only at hsrc hdst; subst hsrc; subst hdst; exact ht, hd⟩
  · rintro ⟨ψ, ht, hd⟩
    exact ⟨⟨c, ψ, c'⟩, ⟨ht, rfl, rfl⟩, hd⟩

/-- Canonical minimal-state, strictly-separated (minimal-transition) deterministic complete
feasible interval-atomic SFA for `M.language` over a monotonic algebra `MA`
(Lemma `lemma:canonical`, Part 1, `main.tex:622-634`). -/
noncomputable def SFA.canonicalNeatMonotonic [Fintype Q] [DecidableEq Q]
    (MA : MonotonicAlgebra D E) {M : SFA MA.toEBA Q}
    (hDet : M.IsDeterministic) (hComp : M.IsComplete) :
    SFA MA.toEBA M.language.NerodeQuotient := by
  classical
  have hReg : M.language.IsRegular := SFA.isRegular_language_of_det_complete hDet hComp
  have : Finite M.language.NerodeQuotient :=
    Language.IsRegular.iff_finite_nerodeQuotient.mp hReg
  have : Fintype M.language.NerodeQuotient := Fintype.ofFinite _
  exact
    { start := ⟦[]⟧
      transitions :=
        (Finset.univ ×ˢ Finset.univ).biUnion
          (fun p : M.language.NerodeQuotient × M.language.NerodeQuotient ↦
            (canonPairIntervals MA hDet hComp p.1 p.2).toFinset.image
              (fun I ↦ Transition.mk p.1 (.atom I) p.2))
      accept := (M.minimize hDet hComp).accept }

/-- Lemma `lemma:canonical`, Part 1 (existence, `main.tex:622-634`): `SFA.canonicalNeatMonotonic`
is deterministic, complete, interval-atomic (hence atomic-neat, neat, and feasible), strictly
separated (minimal-transition), minimal-state, and accepts `M.language`. -/
theorem lemma_canonical_neat [Fintype Q] [DecidableEq Q]
    (MA : MonotonicAlgebra D E) {M : SFA MA.toEBA Q}
    (hDet : M.IsDeterministic) (hComp : M.IsComplete) :
    let C := SFA.canonicalNeatMonotonic MA hDet hComp
    C.IsDeterministic ∧ C.IsComplete ∧ C.IsIntervalAtomic ∧ C.IsStrictlySeparated ∧
    C.language = M.language ∧
    (∀ {Q' : Type} [Finite Q'] {M' : SFA MA.toEBA Q'},
      M'.IsDeterministic → M'.IsComplete → M'.language = M.language →
        Nat.card M.language.NerodeQuotient ≤ Nat.card Q') := by
  classical
  have hReg : M.language.IsRegular := SFA.isRegular_language_of_det_complete hDet hComp
  have : Finite M.language.NerodeQuotient :=
    Language.IsRegular.iff_finite_nerodeQuotient.mp hReg
  intro C
  have hstep : ∀ c c' d,
      (∃ ψ, ⟨c, ψ, c'⟩ ∈ C.transitions ∧ d ∈ MA.toEBA.denote ψ) ↔
        c' = (M.language.NerodeCongruenceDA).tr c d := by
    intro c c' d
    rw [← mem_denoteIntervals_canonPairIntervals MA hDet hComp c c' d, mem_denoteIntervals]
    constructor
    · rintro ⟨ψ, ht, hd⟩
      simp only [C, SFA.canonicalNeatMonotonic, Finset.mem_biUnion, Finset.mem_product,
        Finset.mem_univ, and_self, true_and, Finset.mem_image, List.mem_toFinset,
        Transition.ext_iff] at ht
      obtain ⟨⟨c₁, c₂⟩, I, hI, h1, h2, h3⟩ := ht
      subst h1; subst h2; subst h3
      exact ⟨I, hI, by simpa using hd⟩
    · rintro ⟨I, hI, hd⟩
      refine ⟨.atom I, ?_, by simpa using hd⟩
      simp only [C, SFA.canonicalNeatMonotonic, Finset.mem_biUnion, Finset.mem_product,
        Finset.mem_univ, and_self, true_and, Finset.mem_image, List.mem_toFinset]
      exact ⟨(c, c'), I, hI, rfl⟩
  have hSep : C.IsStrictlySeparated := by
    intro t₁ ht₁ t₂ ht₂ hsrc hdst hne I₁ I₂ hp₁ hp₂
    simp only [C, SFA.canonicalNeatMonotonic, Finset.mem_biUnion, Finset.mem_product,
      Finset.mem_univ, and_self, true_and, Finset.mem_image, List.mem_toFinset] at ht₁ ht₂
    obtain ⟨⟨c₁, c₁'⟩, J₁, hJ₁, rfl⟩ := ht₁
    obtain ⟨⟨c₂, c₂'⟩, J₂, hJ₂, rfl⟩ := ht₂
    dsimp only at hsrc hdst hp₁ hp₂
    subst hsrc; subst hdst
    have h1 : J₁ = I₁ := BoolFormula.atom.inj hp₁
    have h2 : J₂ = I₂ := BoolFormula.atom.inj hp₂
    subst h1; subst h2
    have hIne : J₁ ≠ J₂ := fun h ↦ hne (by subst h; rfl)
    have hcan := isCanonicalIntervals_iff.mp
      (isCanonicalIntervals_canonPairIntervals MA hDet hComp c₁ c₁')
    set L := canonPairIntervals MA hDet hComp c₁ c₁'
    clear_value L
    induction hcan with
    | nil => simp at hJ₁
    | @cons x xs hx _ ih =>
      rcases List.mem_cons.mp hJ₁ with rfl | h1' <;> rcases List.mem_cons.mp hJ₂ with rfl | h2'
      · exact absurd rfl hIne
      · exact Or.inl (hx J₂ h2')
      · exact Or.inr (hx J₁ h1')
      · exact ih h1' h2'
  have hDetC : C.IsDeterministic := by
    rw [SFA.isDeterministic_iff]
    intro t₁ ht₁ t₂ ht₂ hsrc d hd₁ hd₂
    have hdst₁ : t₁.dst = (M.language.NerodeCongruenceDA).tr t₁.src d :=
      (hstep t₁.src t₁.dst d).mp ⟨t₁.pred, by cases t₁; exact ht₁, hd₁⟩
    have hdst₂ : t₂.dst = (M.language.NerodeCongruenceDA).tr t₁.src d :=
      (hstep t₁.src t₂.dst d).mp ⟨t₂.pred, by rw [hsrc]; cases t₂; exact ht₂, hd₂⟩
    have hdst : t₁.dst = t₂.dst := hdst₁.trans hdst₂.symm
    by_contra hne
    have h1 := ht₁
    have h2 := ht₂
    simp only [C, SFA.canonicalNeatMonotonic, Finset.mem_biUnion, Finset.mem_product,
      Finset.mem_univ, and_self, true_and, Finset.mem_image, List.mem_toFinset] at h1 h2
    obtain ⟨⟨_, _⟩, I₁, _, ht₁eq⟩ := h1
    obtain ⟨⟨_, _⟩, I₂, _, ht₂eq⟩ := h2
    have hp₁ : t₁.pred = .atom I₁ := (congrArg Transition.pred ht₁eq).symm
    have hp₂ : t₂.pred = .atom I₂ := (congrArg Transition.pred ht₂eq).symm
    have hsep := hSep t₁ ht₁ t₂ ht₂ hsrc hdst hne I₁ I₂ hp₁ hp₂
    rw [hp₁, MonotonicAlgebra.toEBA_denote, BoolFormula.denote_atom,
      MonotonicAlgebra.mem_intervalDenote] at hd₁
    rw [hp₂, MonotonicAlgebra.toEBA_denote, BoolFormula.denote_atom,
      MonotonicAlgebra.mem_intervalDenote] at hd₂
    rcases hsep with hlt | hlt
    · exact absurd hd₂.1 (not_le.mpr (lt_trans hd₁.2 hlt))
    · exact absurd hd₁.1 (not_le.mpr (lt_trans hd₂.2 hlt))
  have hCompC : C.IsComplete := by
    rw [SFA.isComplete_iff]
    intro c d
    obtain ⟨ψ, ht, hd⟩ := (hstep c _ d).mpr rfl
    exact ⟨⟨c, ψ, _⟩, ht, rfl, hd⟩
  have hIAC : C.IsIntervalAtomic := by
    intro t ht
    simp only [C, SFA.canonicalNeatMonotonic, Finset.mem_biUnion, Finset.mem_product,
      Finset.mem_univ, and_self, true_and, Finset.mem_image, List.mem_toFinset] at ht
    obtain ⟨_, I, _, rfl⟩ := ht
    exact ⟨I, rfl⟩
  have hLangC : C.language = M.language := by
    have htr : ∀ c d, (C.toDA hDetC hCompC).tr c d = (M.language.NerodeCongruenceDA).tr c d := by
      intro c d
      rw [SFA.toDA_tr_eq_iff hDetC hCompC]
      exact (hstep c _ d).mpr rfl
    have hmtr : ∀ w, (C.toDA hDetC hCompC).mtr C.start w = ⟦w⟧ := by
      intro w
      induction w using List.reverseRecOn with
      | nil => rfl
      | append_singleton w d ih =>
        rw [FLTS.mtr_concat_eq, ih, htr]
        rfl
    rw [← SFA.language_toDA hDetC hCompC]
    ext w
    simp only [Acceptor.mem_language, Acceptor.Accepts, SFA.toDA_start, SFA.toDA_accept,
      Finset.mem_coe, hmtr]
    change (⟦w⟧ : M.language.NerodeQuotient) ∈ (M.minimize hDet hComp).accept ↔ w ∈ M.language
    rw [SFA.minimize_mem_accept hDet hComp]
    have hqeq : (⟦Quotient.out (⟦w⟧ : M.language.NerodeQuotient)⟧ :
        M.language.NerodeQuotient) = ⟦w⟧ := Quotient.out_eq ⟦w⟧
    have hrel := Quotient.exact hqeq []
    simpa using hrel
  exact ⟨hDetC, hCompC, hIAC, hSep, hLangC,
    fun hD' hC' hL' ↦ SFA.minimize_state_minimal hD' hC' hL'⟩

/-- Helper: every minimal-state deterministic complete SFA `M'` accepting `M.language` admits a
unique state bijection `φ : Q' ≃ M.language.NerodeQuotient` intertwined with `mtr`, which
furthermore preserves start state, accepting states, and one-step DA transitions. -/
private theorem minimal_sfa_unique_da_equiv [Fintype Q] [DecidableEq Q]
    (MA : MonotonicAlgebra D E) {M : SFA MA.toEBA Q}
    (hDet : M.IsDeterministic) (hComp : M.IsComplete)
    {Q' : Type} [Finite Q'] {M' : SFA MA.toEBA Q'}
    (hDet' : M'.IsDeterministic) (hComp' : M'.IsComplete)
    (hLang' : M'.language = M.language)
    (hMin' : Nat.card Q' = Nat.card M.language.NerodeQuotient) :
    ∃! φ : Q' ≃ M.language.NerodeQuotient,
      (∀ w : List D, φ ((M'.toDA hDet' hComp').mtr M'.start w) = ⟦w⟧) ∧
      φ M'.start = ⟦[]⟧ ∧
      (∀ q : Q', q ∈ M'.accept ↔ φ q ∈ (M.minimize hDet hComp).accept) ∧
      (∀ q : Q', ∀ d : D,
        φ ((M'.toDA hDet' hComp').tr q d) = (M.language.NerodeCongruenceDA).tr (φ q) d) := by
  have hReg : M.language.IsRegular := SFA.isRegular_language_of_det_complete hDet hComp
  have hm : (M'.toDA hDet' hComp').IsMinimalAutomaton M.language :=
    ⟨by rw [SFA.language_toDA hDet' hComp', hLang'], hMin'⟩
  obtain ⟨φ, hφ_mtr, hφ_uniq⟩ :=
    Cslib.Automata.DA.FinAcc.unique_minimal (M := M'.toDA hDet' hComp') M.language hReg hm
  have hreach : ∀ q : Q', ∃ w : List D, (M'.toDA hDet' hComp').mtr M'.start w = q := by
    intro q
    obtain ⟨w, hw⟩ := Quotient.exists_rep (φ q)
    refine ⟨w, φ.injective ?_⟩
    rw [SFA.toDA_start] at hφ_mtr
    rw [hφ_mtr w, hw]
  have hφ_start : φ M'.start = ⟦[]⟧ := by
    have := hφ_mtr []
    simpa [SFA.toDA_start] using this
  have hφ_acc : ∀ q : Q', q ∈ M'.accept ↔ φ q ∈ (M.minimize hDet hComp).accept := by
    intro q
    obtain ⟨w, hw⟩ := hreach q
    rw [SFA.toDA_start] at hφ_mtr
    rw [← hw, hφ_mtr w, SFA.minimize_mem_accept hDet hComp]
    have hqeq : (⟦Quotient.out (⟦w⟧ : M.language.NerodeQuotient)⟧ :
        M.language.NerodeQuotient) = ⟦w⟧ := Quotient.out_eq ⟦w⟧
    have hrel := Quotient.exact hqeq []
    simp only [List.append_nil] at hrel
    rw [hrel, ← hLang', ← SFA.language_toDA hDet' hComp']
    simp only [Acceptor.mem_language, Acceptor.Accepts, SFA.toDA_start, SFA.toDA_accept,
      Finset.mem_coe]
  have hφ_tr : ∀ q d,
      φ ((M'.toDA hDet' hComp').tr q d) = (M.language.NerodeCongruenceDA).tr (φ q) d := by
    intro q d
    obtain ⟨w, hw⟩ := hreach q
    rw [SFA.toDA_start] at hφ_mtr
    rw [← hw, hφ_mtr w]
    have h1 := hφ_mtr (w ++ [d])
    rw [FLTS.mtr_concat_eq] at h1
    exact h1
  refine ⟨φ, ⟨fun w ↦ by simpa [SFA.toDA_start] using hφ_mtr w, hφ_start, hφ_acc, hφ_tr⟩, ?_⟩
  rintro ψ ⟨hψ_mtr, _, _, _⟩
  exact hφ_uniq ψ (fun w ↦ by simpa [SFA.toDA_start] using hψ_mtr w)

/-- Lemma `lemma:canonical`, Part 1 (uniqueness, `main.tex:622-634`): every minimal-state,
strictly-separated (equivalently minimal-transition), deterministic, complete, interval-atomic
SFA `M'` accepting `M.language` is isomorphic to `SFA.canonicalNeatMonotonic` via a **unique**
`SFA.Iso`. -/
theorem canonical_neat_unique_iso [Fintype Q] [DecidableEq Q]
    (MA : MonotonicAlgebra D E) {M : SFA MA.toEBA Q}
    (hDet : M.IsDeterministic) (hComp : M.IsComplete)
    {Q' : Type} [Finite Q'] {M' : SFA MA.toEBA Q'}
    (hDet' : M'.IsDeterministic) (hComp' : M'.IsComplete)
    (hIA' : M'.IsIntervalAtomic) (hSep' : M'.IsStrictlySeparated)
    (hLang' : M'.language = M.language)
    (hMin' : Nat.card Q' = Nat.card M.language.NerodeQuotient) :
    ∃! _e : M'.Iso (SFA.canonicalNeatMonotonic MA hDet hComp), True := by
  classical
  have hReg : M.language.IsRegular := SFA.isRegular_language_of_det_complete hDet hComp
  have : Finite M.language.NerodeQuotient :=
    Language.IsRegular.iff_finite_nerodeQuotient.mp hReg
  let C := SFA.canonicalNeatMonotonic MA hDet hComp
  have hC := lemma_canonical_neat MA hDet hComp
  obtain ⟨φ, ⟨hφ_mtr, hφ_start, hφ_acc, hφ_tr⟩, hφ_uniq⟩ :=
    minimal_sfa_unique_da_equiv MA hDet hComp hDet' hComp' hLang' hMin'
  -- Prove `φ` preserves the exact transition set via `canonicalIntervals_unique`.
  have hmap_tr : ∀ t : Transition Q' (BoolFormula (IntervalAtom E)),
      t ∈ M'.transitions ↔ ⟨φ t.src, t.pred, φ t.dst⟩ ∈ C.transitions := by
    intro t
    -- For any fixed `(q₁, q₂)`, the intervals labeling transitions `q₁ → q₂` in `M'` coincide
    -- with `canonPairIntervals MA hDet hComp (φ q₁) (φ q₂)`.
    have hpair : ∀ (q₁ q₂ : Q') (I : IntervalAtom E),
        ⟨q₁, .atom I, q₂⟩ ∈ M'.transitions ↔
          I ∈ canonPairIntervals MA hDet hComp (φ q₁) (φ q₂) := by
      intro q₁ q₂ I
      let S : Finset (IntervalAtom E) :=
        (M'.transitions.filter (fun u ↦ u.src = q₁ ∧ u.dst = q₂)).biUnion (fun u ↦
          match u.pred with
          | .atom J => {J}
          | _ => ∅)
      have hS_mem : ∀ J, J ∈ S ↔ ⟨q₁, .atom J, q₂⟩ ∈ M'.transitions := by
        intro J
        simp only [S, Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · rintro ⟨u, ⟨hu, hs, hd⟩, hJ⟩
          cases hp : u.pred with
          | atom K =>
            simp only [hp, Finset.mem_singleton] at hJ
            subst hJ
            cases u; dsimp only at hs hd hp; subst hs; subst hd; subst hp; exact hu
          | bot => simp [hp] at hJ
          | top => simp [hp] at hJ
          | and _ _ => simp [hp] at hJ
          | or _ _ => simp [hp] at hJ
          | not _ => simp [hp] at hJ
        · intro hu
          exact ⟨⟨q₁, .atom J, q₂⟩, ⟨hu, rfl, rfl⟩, by simp⟩
      have hS_sep : ∀ I₁ ∈ S.toList, ∀ I₂ ∈ S.toList, I₁ ≠ I₂ →
          I₁.hi < I₂.lo ∨ I₂.hi < I₁.lo := by
        intro I₁ h1 I₂ h2 hne
        have ht1 := (hS_mem I₁).mp (Finset.mem_toList.mp h1)
        have ht2 := (hS_mem I₂).mp (Finset.mem_toList.mp h2)
        exact hSep' _ ht1 _ ht2 rfl rfl
          (fun h ↦ hne (BoolFormula.atom.inj (congrArg Transition.pred h))) I₁ I₂ rfl rfl
      obtain ⟨hLcan, hLmem⟩ := foldr_insertInterval_of_sep S.toList S.nodup_toList hS_sep
      have hden_eq : denoteIntervals MA (S.toList.foldr insertInterval []) =
          denoteIntervals MA (canonPairIntervals MA hDet hComp (φ q₁) (φ q₂)) := by
        ext d
        rw [mem_denoteIntervals, mem_denoteIntervals_canonPairIntervals MA hDet hComp]
        constructor
        · rintro ⟨J, hJ, hdJ⟩
          have htJ := (hS_mem J).mp (Finset.mem_toList.mp ((hLmem J).mp hJ))
          have htr := (SFA.toDA_tr_eq_iff hDet' hComp' q₁ q₂ d).mpr
            ⟨.atom J, htJ, by simpa using hdJ⟩
          rw [← hφ_tr q₁ d, htr]
        · intro htr
          have htr' : (M'.toDA hDet' hComp').tr q₁ d = q₂ :=
            φ.injective (by rw [hφ_tr q₁ d, htr])
          obtain ⟨ψ, ht, hd⟩ := (SFA.toDA_tr_eq_iff hDet' hComp' q₁ q₂ d).mp htr'
          obtain ⟨J, rfl⟩ := hIA' ⟨q₁, ψ, q₂⟩ ht
          exact ⟨J, (hLmem J).mpr (Finset.mem_toList.mpr ((hS_mem J).mpr ht)), by simpa using hd⟩
      have hLeq := canonicalIntervals_unique MA hLcan
        (isCanonicalIntervals_canonPairIntervals MA hDet hComp (φ q₁) (φ q₂)) hden_eq
      rw [← hS_mem I, ← Finset.mem_toList, ← hLmem I, hLeq]
    constructor
    · intro ht
      obtain ⟨I, hI⟩ := hIA' t ht
      have ht' : ⟨t.src, .atom I, t.dst⟩ ∈ M'.transitions := by
        cases t; dsimp only at hI; subst hI; exact ht
      have hmem := (hpair t.src t.dst I).mp ht'
      rw [hI]
      simp only [C, SFA.canonicalNeatMonotonic, Finset.mem_biUnion, Finset.mem_product,
        Finset.mem_univ, and_self, true_and, Finset.mem_image, List.mem_toFinset]
      exact ⟨(φ t.src, φ t.dst), I, hmem, rfl⟩
    · intro ht
      simp only [C, SFA.canonicalNeatMonotonic, Finset.mem_biUnion, Finset.mem_product,
        Finset.mem_univ, and_self, true_and, Finset.mem_image, List.mem_toFinset,
        Transition.ext_iff] at ht
      obtain ⟨⟨c₁, c₂⟩, I, hI, h1, h2, h3⟩ := ht
      subst h1; subst h3
      have ht' := (hpair t.src t.dst I).mpr hI
      cases t; dsimp only at h2; subst h2; exact ht'
  let e₀ : M'.Iso C :=
    { toEquiv := φ
      map_start := hφ_start
      map_accept := hφ_acc
      map_transitions := hmap_tr }
  refine ⟨e₀, trivial, fun e _ ↦ ?_⟩
  apply SFA.Iso.ext
  -- Every `e : M'.Iso C` satisfies `e.toEquiv (M'.toDA.mtr M'.start w) = ⟦w⟧`.
  have he_mtr : ∀ w : List D, e.toEquiv ((M'.toDA hDet' hComp').mtr M'.start w) = ⟦w⟧ := by
    intro w
    have hCmtr : (C.toDA hC.1 hC.2.1).mtr C.start w = ⟦w⟧ := by
      have htrC : ∀ c d, (C.toDA hC.1 hC.2.1).tr c d = (M.language.NerodeCongruenceDA).tr c d := by
        intro c d
        rw [SFA.toDA_tr_eq_iff hC.1 hC.2.1]
        have hmem := (mem_denoteIntervals_canonPairIntervals MA hDet hComp c
          ((M.language.NerodeCongruenceDA).tr c d) d).mpr rfl
        rw [mem_denoteIntervals] at hmem
        obtain ⟨I, hI, hdI⟩ := hmem
        refine ⟨.atom I, ?_, by simpa using hdI⟩
        simp only [SFA.canonicalNeatMonotonic, Finset.mem_biUnion, Finset.mem_product,
          Finset.mem_univ, and_self, true_and, Finset.mem_image, List.mem_toFinset]
        exact ⟨(c, (M.language.NerodeCongruenceDA).tr c d), I, hI, rfl⟩
      induction w using List.reverseRecOn with
      | nil => rfl
      | append_singleton w d ih =>
        rw [FLTS.mtr_concat_eq, ih, htrC]; rfl
    rw [← hCmtr]
    have hrun' := (SFA.toDA_mtr_eq_iff_runFrom hDet' hComp' M'.start _ w).mp rfl
    have hrunC := (e.runFrom_iff).mp hrun'
    rw [e.map_start] at hrunC
    exact ((SFA.toDA_mtr_eq_iff_runFrom hC.1 hC.2.1 C.start _ w).mpr hrunC).symm
  exact hφ_uniq e.toEquiv ⟨he_mtr, e.map_start, e.map_accept, fun q d ↦ by
    have hrun' : M'.RunFrom q [d] ((M'.toDA hDet' hComp').tr q d) :=
      (SFA.toDA_mtr_eq_iff_runFrom hDet' hComp' q _ [d]).mp rfl
    have hrunC := (e.runFrom_iff).mp hrun'
    have htrC := (SFA.toDA_mtr_eq_iff_runFrom hC.1 hC.2.1 (e.toEquiv q) _ [d]).mpr hrunC
    have hstepC : (C.toDA hC.1 hC.2.1).tr (e.toEquiv q) d =
        (M.language.NerodeCongruenceDA).tr (e.toEquiv q) d := by
      rw [SFA.toDA_tr_eq_iff hC.1 hC.2.1]
      have hmem := (mem_denoteIntervals_canonPairIntervals MA hDet hComp (e.toEquiv q)
        ((M.language.NerodeCongruenceDA).tr (e.toEquiv q) d) d).mpr rfl
      rw [mem_denoteIntervals] at hmem
      obtain ⟨I, hI, hdI⟩ := hmem
      refine ⟨.atom I, ?_, by simpa using hdI⟩
      simp only [SFA.canonicalNeatMonotonic, Finset.mem_biUnion, Finset.mem_product,
        Finset.mem_univ, and_self, true_and, Finset.mem_image, List.mem_toFinset]
      exact ⟨(e.toEquiv q, (M.language.NerodeCongruenceDA).tr (e.toEquiv q) d), I, hI, rfl⟩
    rw [← hstepC]
    simpa [FLTS.mtr] using htrC.symm⟩

/-- Canonical minimal-state deterministic complete feasible normalized SFA with canonical
predicates for `M.language` over a monotonic algebra `MA`
(Lemma `lemma:canonical`, Part 2, `main.tex:634-644`). -/
noncomputable def SFA.canonicalNormalizedMonotonic [Fintype Q] [DecidableEq Q]
    (MA : MonotonicAlgebra D E) {M : SFA MA.toEBA Q}
    (hDet : M.IsDeterministic) (hComp : M.IsComplete) :
    SFA MA.toEBA M.language.NerodeQuotient := by
  classical
  have hReg : M.language.IsRegular := SFA.isRegular_language_of_det_complete hDet hComp
  have : Finite M.language.NerodeQuotient :=
    Language.IsRegular.iff_finite_nerodeQuotient.mp hReg
  have : Fintype M.language.NerodeQuotient := Fintype.ofFinite _
  exact
    { start := ⟦[]⟧
      transitions :=
        ((Finset.univ ×ˢ Finset.univ).filter
          (fun p : M.language.NerodeQuotient × M.language.NerodeQuotient ↦
            canonPairIntervals MA hDet hComp p.1 p.2 ≠ [])).image
          (fun p ↦ Transition.mk p.1
            (BoolFormula.disjList
              ((canonPairIntervals MA hDet hComp p.1 p.2).map BoolFormula.atom))
            p.2)
      accept := (M.minimize hDet hComp).accept }

/-- Helper: `canonicalFormula` of a canonical disjunction of atomic intervals is itself. -/
private theorem canonicalFormula_disjList_canonical (MA : MonotonicAlgebra D E)
    {L : List (IntervalAtom E)} (hL : IsCanonicalIntervals L) :
    canonicalFormula (BoolFormula.disjList (L.map BoolFormula.atom)) =
      BoolFormula.disjList (L.map BoolFormula.atom) := by
  have hden : (BoolFormula.disjList (L.map BoolFormula.atom)).denote MA.intervalDenote =
      denoteIntervals MA L := by
    ext d
    rw [BoolFormula.mem_denote_disjList, mem_denoteIntervals]
    simp only [List.mem_map]
    constructor
    · rintro ⟨_, ⟨I, hI, rfl⟩, hd⟩; exact ⟨I, hI, by simpa using hd⟩
    · rintro ⟨I, hI, hd⟩; exact ⟨.atom I, ⟨I, hI, rfl⟩, by simpa using hd⟩
  have hcan : toCanonicalIntervals (BoolFormula.disjList (L.map BoolFormula.atom)) = L := by
    apply canonicalIntervals_unique MA (isCanonicalIntervals_toCanonicalIntervals _) hL
    rw [denoteIntervals_toCanonicalIntervals, hden]
  rw [canonicalFormula_eq_disjList, hcan]

/-- Lemma `lemma:canonical`, Part 2 (existence, `main.tex:634-644`):
`SFA.canonicalNormalizedMonotonic` is deterministic, complete, feasible, normalized, has
canonical predicates, is minimal-state, and accepts `M.language`. -/
theorem lemma_canonical_normalized [Fintype Q] [DecidableEq Q]
    (MA : MonotonicAlgebra D E) {M : SFA MA.toEBA Q}
    (hDet : M.IsDeterministic) (hComp : M.IsComplete) :
    let C := SFA.canonicalNormalizedMonotonic MA hDet hComp
    C.IsDeterministic ∧ C.IsComplete ∧ C.IsFeasible ∧ C.IsNormalized ∧
    C.HasCanonicalPredicates ∧ C.language = M.language ∧
    (∀ {Q' : Type} [Finite Q'] {M' : SFA MA.toEBA Q'},
      M'.IsDeterministic → M'.IsComplete → M'.language = M.language →
        Nat.card M.language.NerodeQuotient ≤ Nat.card Q') := by
  classical
  have hReg : M.language.IsRegular := SFA.isRegular_language_of_det_complete hDet hComp
  have : Finite M.language.NerodeQuotient :=
    Language.IsRegular.iff_finite_nerodeQuotient.mp hReg
  intro C
  have hdisj_den : ∀ (c c' : M.language.NerodeQuotient) (d : D),
      d ∈ MA.toEBA.denote
        (BoolFormula.disjList ((canonPairIntervals MA hDet hComp c c').map BoolFormula.atom)) ↔
        c' = (M.language.NerodeCongruenceDA).tr c d := by
    intro c c' d
    rw [MonotonicAlgebra.toEBA_denote, BoolFormula.mem_denote_disjList,
      ← mem_denoteIntervals_canonPairIntervals MA hDet hComp c c' d, mem_denoteIntervals]
    simp only [List.mem_map]
    constructor
    · rintro ⟨_, ⟨I, hI, rfl⟩, hd⟩; exact ⟨I, hI, by simpa using hd⟩
    · rintro ⟨I, hI, hd⟩; exact ⟨.atom I, ⟨I, hI, rfl⟩, by simpa using hd⟩
  have hstep : ∀ c c' d,
      (∃ ψ, ⟨c, ψ, c'⟩ ∈ C.transitions ∧ d ∈ MA.toEBA.denote ψ) ↔
        c' = (M.language.NerodeCongruenceDA).tr c d := by
    intro c c' d
    constructor
    · rintro ⟨ψ, ht, hd⟩
      simp only [C, SFA.canonicalNormalizedMonotonic, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, and_self, true_and, Transition.ext_iff] at ht
      obtain ⟨⟨c₁, c₂⟩, _, h1, h2, h3⟩ := ht
      subst h1; subst h2; subst h3
      exact (hdisj_den c₁ c₂ d).mp hd
    · intro htr
      have hne : canonPairIntervals MA hDet hComp c c' ≠ [] := by
        intro hemp
        have hmem := (mem_denoteIntervals_canonPairIntervals MA hDet hComp c c' d).mpr htr
        rw [hemp, mem_denoteIntervals] at hmem
        simp at hmem
      refine ⟨BoolFormula.disjList ((canonPairIntervals MA hDet hComp c c').map BoolFormula.atom),
        ?_, (hdisj_den c c' d).mpr htr⟩
      simp only [C, SFA.canonicalNormalizedMonotonic, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, and_self, true_and]
      exact ⟨(c, c'), hne, rfl⟩
  have hDetC : C.IsDeterministic := by
    rw [SFA.isDeterministic_iff]
    intro t₁ ht₁ t₂ ht₂ hsrc d hd₁ hd₂
    simp only [C, SFA.canonicalNormalizedMonotonic, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, and_self, true_and] at ht₁ ht₂
    obtain ⟨⟨c₁, c₁'⟩, _, rfl⟩ := ht₁
    obtain ⟨⟨c₂, c₂'⟩, _, rfl⟩ := ht₂
    dsimp only at hsrc hd₁ hd₂
    subst hsrc
    have h1 := (hdisj_den c₁ c₁' d).mp hd₁
    have h2 := (hdisj_den c₁ c₂' d).mp hd₂
    have hdst : c₁' = c₂' := h1.trans h2.symm
    subst hdst
    rfl
  have hCompC : C.IsComplete := by
    rw [SFA.isComplete_iff]
    intro c d
    obtain ⟨ψ, ht, hd⟩ := (hstep c _ d).mpr rfl
    exact ⟨⟨c, ψ, _⟩, ht, rfl, hd⟩
  have hFeasC : C.IsFeasible := by
    rw [SFA.isFeasible_iff]
    intro t ht
    simp only [C, SFA.canonicalNormalizedMonotonic, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, and_self, true_and] at ht
    obtain ⟨⟨c, c'⟩, hne, rfl⟩ := ht
    cases hL : canonPairIntervals MA hDet hComp c c' with
    | nil => exact absurd hL hne
    | cons I rest =>
      obtain ⟨d, hd⟩ := MA.intervalDenote_nonempty I
      refine ⟨d, ?_⟩
      rw [MonotonicAlgebra.toEBA_denote, BoolFormula.mem_denote_disjList]
      exact ⟨.atom I, by simp, by simpa using hd⟩
  have hNormC : C.IsNormalized := by
    rw [SFA.isNormalized_iff]
    intro t₁ ht₁ t₂ ht₂ hsrc hdst
    simp only [C, SFA.canonicalNormalizedMonotonic, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, and_self, true_and] at ht₁ ht₂
    obtain ⟨⟨c₁, c₁'⟩, _, rfl⟩ := ht₁
    obtain ⟨⟨c₂, c₂'⟩, _, rfl⟩ := ht₂
    dsimp only at hsrc hdst
    subst hsrc; subst hdst
    rfl
  have hCanC : C.HasCanonicalPredicates := by
    intro t ht
    simp only [C, SFA.canonicalNormalizedMonotonic, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, and_self, true_and] at ht
    obtain ⟨⟨c, c'⟩, _, rfl⟩ := ht
    exact (canonicalFormula_disjList_canonical MA
      (isCanonicalIntervals_canonPairIntervals MA hDet hComp c c')).symm
  have hLangC : C.language = M.language := by
    have htr : ∀ c d, (C.toDA hDetC hCompC).tr c d = (M.language.NerodeCongruenceDA).tr c d := by
      intro c d
      rw [SFA.toDA_tr_eq_iff hDetC hCompC]
      exact (hstep c _ d).mpr rfl
    have hmtr : ∀ w, (C.toDA hDetC hCompC).mtr C.start w = ⟦w⟧ := by
      intro w
      induction w using List.reverseRecOn with
      | nil => rfl
      | append_singleton w d ih =>
        rw [FLTS.mtr_concat_eq, ih, htr]; rfl
    rw [← SFA.language_toDA hDetC hCompC]
    ext w
    simp only [Acceptor.mem_language, Acceptor.Accepts, SFA.toDA_start, SFA.toDA_accept,
      Finset.mem_coe, hmtr]
    change (⟦w⟧ : M.language.NerodeQuotient) ∈ (M.minimize hDet hComp).accept ↔ w ∈ M.language
    rw [SFA.minimize_mem_accept hDet hComp]
    have hqeq : (⟦Quotient.out (⟦w⟧ : M.language.NerodeQuotient)⟧ :
        M.language.NerodeQuotient) = ⟦w⟧ := Quotient.out_eq ⟦w⟧
    have hrel := Quotient.exact hqeq []
    simpa using hrel
  exact ⟨hDetC, hCompC, hFeasC, hNormC, hCanC, hLangC,
    fun hD' hC' hL' ↦ SFA.minimize_state_minimal hD' hC' hL'⟩

/-- Lemma `lemma:canonical`, Part 2 (uniqueness, `main.tex:634-644`): every minimal-state
deterministic, complete, feasible, normalized SFA `M'` with canonical predicates accepting
`M.language` is isomorphic to `SFA.canonicalNormalizedMonotonic` via a **unique** `SFA.Iso`. -/
theorem canonical_normalized_unique_iso [Fintype Q] [DecidableEq Q]
    (MA : MonotonicAlgebra D E) {M : SFA MA.toEBA Q}
    (hDet : M.IsDeterministic) (hComp : M.IsComplete)
    {Q' : Type} [Finite Q'] {M' : SFA MA.toEBA Q'}
    (hDet' : M'.IsDeterministic) (hComp' : M'.IsComplete)
    (hFeas' : M'.IsFeasible) (hNorm' : M'.IsNormalized)
    (hCan' : M'.HasCanonicalPredicates)
    (hLang' : M'.language = M.language)
    (hMin' : Nat.card Q' = Nat.card M.language.NerodeQuotient) :
    ∃! _e : M'.Iso (SFA.canonicalNormalizedMonotonic MA hDet hComp), True := by
  classical
  have hReg : M.language.IsRegular := SFA.isRegular_language_of_det_complete hDet hComp
  have : Finite M.language.NerodeQuotient :=
    Language.IsRegular.iff_finite_nerodeQuotient.mp hReg
  let C := SFA.canonicalNormalizedMonotonic MA hDet hComp
  have hC := lemma_canonical_normalized MA hDet hComp
  obtain ⟨φ, ⟨hφ_mtr, hφ_start, hφ_acc, hφ_tr⟩, hφ_uniq⟩ :=
    minimal_sfa_unique_da_equiv MA hDet hComp hDet' hComp' hLang' hMin'
  have hpred_eq : ∀ {q₁ q₂ : Q'} {ψ : BoolFormula (IntervalAtom E)},
      ⟨q₁, ψ, q₂⟩ ∈ M'.transitions →
      ψ = BoolFormula.disjList
        ((canonPairIntervals MA hDet hComp (φ q₁) (φ q₂)).map BoolFormula.atom) ∧
      canonPairIntervals MA hDet hComp (φ q₁) (φ q₂) ≠ [] := by
    intro q₁ q₂ ψ ht
    have hden : ψ.denote MA.intervalDenote =
        (BoolFormula.disjList
          ((canonPairIntervals MA hDet hComp (φ q₁) (φ q₂)).map BoolFormula.atom)).denote
          MA.intervalDenote := by
      ext d
      rw [BoolFormula.mem_denote_disjList]
      simp only [List.mem_map]
      constructor
      · intro hd
        have htr' := (SFA.toDA_tr_eq_iff hDet' hComp' q₁ q₂ d).mpr
          ⟨ψ, ht, by rw [MonotonicAlgebra.toEBA_denote]; exact hd⟩
        have htr : φ q₂ = (M.language.NerodeCongruenceDA).tr (φ q₁) d := by
          rw [← hφ_tr q₁ d, htr']
        have hmem := (mem_denoteIntervals_canonPairIntervals MA hDet hComp (φ q₁) (φ q₂) d).mpr htr
        rw [mem_denoteIntervals] at hmem
        obtain ⟨I, hI, hdI⟩ := hmem
        exact ⟨.atom I, ⟨I, hI, rfl⟩, by simpa using hdI⟩
      · rintro ⟨_, ⟨I, hI, rfl⟩, hdI⟩
        have htr := (mem_denoteIntervals_canonPairIntervals MA hDet hComp (φ q₁) (φ q₂) d).mp
          ((mem_denoteIntervals MA _ d).mpr ⟨I, hI, by simpa using hdI⟩)
        have htr' : (M'.toDA hDet' hComp').tr q₁ d = q₂ :=
          φ.injective (by rw [hφ_tr q₁ d, htr])
        obtain ⟨ψ', ht', hd'⟩ := (SFA.toDA_tr_eq_iff hDet' hComp' q₁ q₂ d).mp htr'
        have hteq : Transition.mk q₁ ψ q₂ = Transition.mk q₁ ψ' q₂ :=
          (SFA.isNormalized_iff M').mp hNorm' _ ht _ ht' rfl rfl
        have hψeq : ψ = ψ' := congrArg Transition.pred hteq
        rw [hψeq, ← MonotonicAlgebra.toEBA_denote]; exact hd'
    have hfe := (SFA.isFeasible_iff M').mp hFeas' ⟨q₁, ψ, q₂⟩ ht
    obtain ⟨d₀, hd₀⟩ := hfe
    have hne : canonPairIntervals MA hDet hComp (φ q₁) (φ q₂) ≠ [] := by
      intro hemp
      rw [MonotonicAlgebra.toEBA_denote, hden, hemp] at hd₀
      simp at hd₀
    have hcan_eq : ψ = canonicalFormula ψ := hCan' ⟨q₁, ψ, q₂⟩ ht
    have heq : ψ = BoolFormula.disjList
        ((canonPairIntervals MA hDet hComp (φ q₁) (φ q₂)).map BoolFormula.atom) := by
      rw [hcan_eq, (denote_eq_iff_canonicalFormula_eq MA _ _).mp hden,
        canonicalFormula_disjList_canonical MA
          (isCanonicalIntervals_canonPairIntervals MA hDet hComp (φ q₁) (φ q₂))]
    exact ⟨heq, hne⟩
  have hmap_tr : ∀ t : Transition Q' (BoolFormula (IntervalAtom E)),
      t ∈ M'.transitions ↔ ⟨φ t.src, t.pred, φ t.dst⟩ ∈ C.transitions := by
    intro t
    constructor
    · intro ht
      have ⟨hψ, hne⟩ := hpred_eq (q₁ := t.src) (q₂ := t.dst) (ψ := t.pred) (by cases t; exact ht)
      rw [hψ]
      simp only [C, SFA.canonicalNormalizedMonotonic, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, and_self, true_and]
      exact ⟨(φ t.src, φ t.dst), hne, rfl⟩
    · intro ht
      simp only [C, SFA.canonicalNormalizedMonotonic, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, and_self, true_and, Transition.ext_iff] at ht
      obtain ⟨⟨c₁, c₂⟩, hne, h1, h2, h3⟩ := ht
      subst h1; subst h3
      cases hL : canonPairIntervals MA hDet hComp (φ t.src) (φ t.dst) with
      | nil => exact absurd hL hne
      | cons I rest =>
        obtain ⟨d, hdI⟩ := MA.intervalDenote_nonempty I
        have htr := (mem_denoteIntervals_canonPairIntervals MA hDet hComp (φ t.src) (φ t.dst) d).mp
          ((mem_denoteIntervals MA _ d).mpr ⟨I, by simp [hL], hdI⟩)
        have htr' : (M'.toDA hDet' hComp').tr t.src d = t.dst :=
          φ.injective (by rw [hφ_tr t.src d, htr])
        obtain ⟨ψ, ht', _⟩ := (SFA.toDA_tr_eq_iff hDet' hComp' t.src t.dst d).mp htr'
        have ⟨hψ, _⟩ := hpred_eq ht'
        cases t
        dsimp only at h2 hψ ht'
        rw [← h2, ← hψ]
        exact ht'
  let e₀ : M'.Iso C :=
    { toEquiv := φ
      map_start := hφ_start
      map_accept := hφ_acc
      map_transitions := hmap_tr }
  refine ⟨e₀, trivial, fun e _ ↦ ?_⟩
  apply SFA.Iso.ext
  have htrC : ∀ c d, (C.toDA hC.1 hC.2.1).tr c d = (M.language.NerodeCongruenceDA).tr c d := by
    intro c d
    rw [SFA.toDA_tr_eq_iff hC.1 hC.2.1]
    have hmem := (mem_denoteIntervals_canonPairIntervals MA hDet hComp c
      ((M.language.NerodeCongruenceDA).tr c d) d).mpr rfl
    have hne :
        canonPairIntervals MA hDet hComp c ((M.language.NerodeCongruenceDA).tr c d) ≠ [] := by
      intro hemp; rw [hemp, mem_denoteIntervals] at hmem; simp at hmem
    refine ⟨BoolFormula.disjList
        ((canonPairIntervals MA hDet hComp c ((M.language.NerodeCongruenceDA).tr c d)).map
          BoolFormula.atom), ?_, ?_⟩
    · simp only [SFA.canonicalNormalizedMonotonic, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, and_self, true_and]
      exact ⟨(c, (M.language.NerodeCongruenceDA).tr c d), hne, rfl⟩
    · rw [MonotonicAlgebra.toEBA_denote, BoolFormula.mem_denote_disjList]
      rw [mem_denoteIntervals] at hmem
      obtain ⟨I, hI, hdI⟩ := hmem
      exact ⟨.atom I, List.mem_map.mpr ⟨I, hI, rfl⟩, by simpa using hdI⟩
  have he_mtr : ∀ w : List D, e.toEquiv ((M'.toDA hDet' hComp').mtr M'.start w) = ⟦w⟧ := by
    intro w
    have hCmtr : (C.toDA hC.1 hC.2.1).mtr C.start w = ⟦w⟧ := by
      induction w using List.reverseRecOn with
      | nil => rfl
      | append_singleton w d ih =>
        rw [FLTS.mtr_concat_eq, ih, htrC]; rfl
    rw [← hCmtr]
    have hrun' := (SFA.toDA_mtr_eq_iff_runFrom hDet' hComp' M'.start _ w).mp rfl
    have hrunC := (e.runFrom_iff).mp hrun'
    rw [e.map_start] at hrunC
    exact ((SFA.toDA_mtr_eq_iff_runFrom hC.1 hC.2.1 C.start _ w).mpr hrunC).symm
  exact hφ_uniq e.toEquiv ⟨he_mtr, e.map_start, e.map_accept, fun q d ↦ by
    have hrun' : M'.RunFrom q [d] ((M'.toDA hDet' hComp').tr q d) :=
      (SFA.toDA_mtr_eq_iff_runFrom hDet' hComp' q _ [d]).mp rfl
    have hrunC := (e.runFrom_iff).mp hrun'
    have htr' := (SFA.toDA_mtr_eq_iff_runFrom hC.1 hC.2.1 (e.toEquiv q) _ [d]).mpr hrunC
    rw [← htrC]
    simpa [FLTS.mtr] using htr'.symm⟩

/-- General-input corollary of Lemma `lemma:canonical` (`main.tex:622-644`): **any** SFA `M`
(possibly nondeterministic or incomplete) over a monotonic algebra `MA` admits both a canonical
minimal-state strictly-separated interval-atomic SFA and a canonical minimal-state normalized
SFA accepting `M.language`, each unique up to unique `SFA.Iso`. -/
theorem lemma_canonical_of_sfa [Fintype Q] [DecidableEq Q]
    (MA : MonotonicAlgebra D E) (M : SFA MA.toEBA Q) :
    let hDet := M.determinize_isDeterministic
    let hComp := M.determinize_isComplete
    (SFA.canonicalNeatMonotonic MA hDet hComp).language = M.language ∧
    (SFA.canonicalNormalizedMonotonic MA hDet hComp).language = M.language := by
  have hN := lemma_canonical_neat MA M.determinize_isDeterministic M.determinize_isComplete
  have hNorm := lemma_canonical_normalized MA M.determinize_isDeterministic M.determinize_isComplete
  exact ⟨hN.2.2.2.2.1.trans M.determinize_language,
    hNorm.2.2.2.2.2.1.trans M.determinize_language⟩

end CanonicalConstructions

/-! ### Part 5: Concrete Non-Degenerate Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Non-degenerate joint witness on `exampleSFA` (Example 3 / Figure 1, 2 states over
`natIntervalAlgebra`, nontrivial language neither `0` nor `⊤`): jointly satisfies the hypotheses
of `lemma_monotonic_to_neat`, `product_monotonic_neat_outDegree`, `lemma_complete_monotonic`,
`lemma_canonical_neat`, and `lemma_canonical_normalized`. -/
theorem nonvacuity_monotonic_exampleSFA :
    exampleSFA.stateCount = 2 ∧
    [5] ∈ exampleSFA.language ∧
    [250] ∉ exampleSFA.language ∧
    ((exampleSFA.product exampleSFA
      (exampleSFA.accept ×ˢ exampleSFA.accept)).toFeasible).maxOutDegree ≤
      exampleSFA.maxOutDegree + exampleSFA.maxOutDegree ∧
    (exampleSFA.completeMonotonic natIntervalAlgebra).IsComplete ∧
    (SFA.canonicalNeatMonotonic natIntervalAlgebra
      exampleSFA_isDeterministic exampleSFA_isComplete).language = exampleSFA.language ∧
    (SFA.canonicalNormalizedMonotonic natIntervalAlgebra
      exampleSFA_isDeterministic exampleSFA_isComplete).language = exampleSFA.language := by
  have h5 : [5] ∈ exampleSFA.language := by
    rw [mem_language_exampleSFA_iff]
    exact ⟨[], 5, [], rfl, by omega, by simp⟩
  have h250 : [250] ∉ exampleSFA.language := by
    rw [mem_language_exampleSFA_iff]
    rintro ⟨w₁, d, w₂, heq, hd100, _⟩
    have hlen := congrArg List.length heq
    simp only [List.length_singleton, List.length_append] at hlen
    have hw1 : w₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hw2 : w₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hw1; subst hw2
    simp only [List.nil_append, List.append_nil, List.cons.injEq, and_true] at heq
    omega
  have hprod := product_monotonic_neat_outDegree natIntervalAlgebra
    (exampleSFA.accept ×ˢ exampleSFA.accept)
    exampleSFA_isDeterministic exampleSFA_isDeterministic
    exampleSFA_isNeat exampleSFA_isNeat
  have hcomp := lemma_complete_monotonic natIntervalAlgebra exampleSFA_isNeat
  have hcn := lemma_canonical_neat natIntervalAlgebra
    exampleSFA_isDeterministic exampleSFA_isComplete
  have hcnorm := lemma_canonical_normalized natIntervalAlgebra
    exampleSFA_isDeterministic exampleSFA_isComplete
  exact ⟨by rw [SFA.stateCount_eq]; rfl, h5, h250, hprod, hcomp.1, hcn.2.2.2.2.1,
    hcnorm.2.2.2.2.2.1⟩

/-- Non-degenerate joint witness on `detCounterexSFA` (10 states over `propositionalAlgebra 3`,
nontrivial language): jointly satisfies `SFA.determinize_language`, `SFA.determinize_size`, and
`neat_closure_propositional`. -/
theorem nonvacuity_propositional_detCounterexSFA :
    detCounterexSFA.stateCount = 10 ∧
    detCounterexSFA.determinize.language = detCounterexSFA.language ∧
    detCounterexSFA.determinize.maxOutDegree ≤
      2 ^ (detCounterexSFA.stateCount * detCounterexSFA.maxOutDegree) ∧
    (detCounterexSFA.determinizeNeat
      (propositionalHasAtomicNegation 3).toDisjointBasic).IsNeat ∧
    (detCounterexSFA.determinizeNeat
      (propositionalHasAtomicNegation 3).toDisjointBasic).language = detCounterexSFA.language := by
  have hsz := SFA.determinize_size (propositionalAlgebra_top 3) (propositionalAlgebra_and 3)
    (propositionalAlgebra_not 3) detCounterexSFA
  have hnc := neat_closure_propositional detCounterexSFA_properties.1.isNeat
  exact ⟨detCounterexSFA_size.1, detCounterexSFA.determinize_language, hsz.2.1,
    hnc.2.2.2.1, hnc.2.2.2.2.2.2.1⟩

end NonVacuityWitnesses

end Papers.arxiv_2011_05389
