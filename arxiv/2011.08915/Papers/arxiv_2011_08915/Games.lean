module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Gates, Robert Kelvey, "Relator
   Games on Groups", arXiv:2011.08915v2, https://arxiv.org/abs/2011.08915v2, DOI:
   https://doi.org/10.5281/zenodo.10939703. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases

/-!
# Foundations of Relator Achievement and Avoidance Games

Formalizes the definitions, backward-induction determinacy, Cayley-graph isomorphism invariance,
and $n$-player extension $\mathrm{REL}_n$ from Section 2 and Section 6 of Zachary Gates and
Robert Kelvey, *Relator Games on Groups* (`arXiv:2011.08915v2`).

## Main declarations

* `Papers.arxiv_2011_08915.RelatorState`, `Papers.arxiv_2011_08915.HasWinningStrategyREL`,
  `Papers.arxiv_2011_08915.HasWinningStrategyRAV`: state representation and winning-strategy
  definitions for $\mathrm{REL}(G, S)$ and $\mathrm{RAV}(G, S)$.
* `Papers.arxiv_2011_08915.currentWinsREL`, `Papers.arxiv_2011_08915.currentWinsRAV`,
  `Papers.arxiv_2011_08915.hasWinningStrategyREL_p1_iff`,
  `Papers.arxiv_2011_08915.hasWinningStrategyRAV_p1_iff`: backward-induction game values and
  determinacy equivalences.
* `Papers.arxiv_2011_08915.RelatorState.exists_isLegalMove_of_three_le_card`,
  `Papers.arxiv_2011_08915.hasWinningStrategy_unit_empty`,
  `Papers.arxiv_2011_08915.hasWinningStrategy_zmod_two`: Remark 2.2 legal-move guarantees for
  $|G| \ge 3$ and legal-move termination for the trivial and order-$2$ groups.
* `Papers.arxiv_2011_08915.hasWinningStrategyREL_of_invariant`,
  `Papers.arxiv_2011_08915.hasWinningStrategyRAV_of_invariant`: invariant principles for
  explicit winning strategies.
* `Papers.arxiv_2011_08915.hasWinningStrategyREL_iff_of_mulCayleyIso`,
  `Papers.arxiv_2011_08915.hasWinningStrategyRAV_iff_of_mulCayleyIso`: Cayley-graph
  isomorphism invariance.
* `Papers.arxiv_2011_08915.relOutcome`,
  `Papers.arxiv_2011_08915.HasPureWinningStrategyRELN`: $n$-player $\mathrm{REL}_n(G, S)$
  preference outcome and pure winning strategy.

## Source correspondence

* Definition 2.1, Remark 2.2 (`RelatorGames.tex:136-157`).
* Theorem 2.7 (`RelatorGames.tex:249-252`).
* Section 6 definition of $\mathrm{REL}_n$ (`RelatorGames.tex:1280-1284`).
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2011_08915

/-! ### 1. Symmetric Generating Set, Game States, and Legal Moves -/

section Core

/-- The symmetrized generator set `S ∪ S⁻¹` from which moves are chosen in relator games. -/
def symmGenSet {G : Type*} [Inv G] (S : Set G) : Set G := S ∪ S⁻¹

/-- Definitional unfolding of `symmGenSet`. -/
lemma symmGenSet_def {G : Type*} [Inv G] (S : Set G) : symmGenSet S = S ∪ S⁻¹ := rfl

/-- Membership characterization for `symmGenSet`. -/
@[simp, grind =]
lemma mem_symmGenSet {G : Type*} [InvolutiveInv G] {S : Set G} {g : G} :
    g ∈ symmGenSet S ↔ g ∈ S ∨ g⁻¹ ∈ S := Iff.rfl

/-- `symmGenSet S` is closed under inversion. -/
lemma inv_mem_symmGenSet {G : Type*} [InvolutiveInv G] {S : Set G} {g : G} :
    g⁻¹ ∈ symmGenSet S ↔ g ∈ symmGenSet S := by
  simp [symmGenSet, or_comm]

/-- A position in a relator game on a group `G`, storing the sequence of played generators in
reverse chronological order (`moves.head?` is the most recent move). -/
@[ext]
structure RelatorState (G : Type*) where
  /-- Generators played so far, most recent first. -/
  moves : List G
  deriving DecidableEq

/-- The initial empty-word position of a relator game. -/
def initialState (G : Type*) : RelatorState G := ⟨[]⟩

/-- Definitional unfolding of `initialState`. -/
lemma initialState_def (G : Type*) : initialState G = ⟨[]⟩ := rfl

@[simp, grind =]
lemma initialState_moves (G : Type*) : (initialState G).moves = [] := rfl

namespace RelatorState

/-- The last generator played (or `none` at the start of the game). -/
def lastMove {G : Type*} (st : RelatorState G) : Option G := st.moves.head?

@[simp, grind =]
lemma lastMove_initial (G : Type*) : (initialState G).lastMove = none := rfl

@[simp, grind =]
lemma lastMove_mk_cons {G : Type*} (s : G) (ms : List G) :
    (⟨s :: ms⟩ : RelatorState G).lastMove = some s := rfl

/-- The number of turns completed so far (`0` before Player 1's first move). -/
def turn {G : Type*} (st : RelatorState G) : ℕ := st.moves.length

@[simp, grind =]
lemma turn_initial (G : Type*) : (initialState G).turn = 0 := rfl

/-- Advance the game state by appending a generator `s`. -/
def step {G : Type*} (st : RelatorState G) (s : G) : RelatorState G := ⟨s :: st.moves⟩

@[simp, grind =]
lemma step_moves {G : Type*} (st : RelatorState G) (s : G) :
    (st.step s).moves = s :: st.moves := rfl

@[simp, grind =]
lemma lastMove_step {G : Type*} (st : RelatorState G) (s : G) :
    (st.step s).lastMove = some s := rfl

@[simp, grind =]
lemma turn_step {G : Type*} (st : RelatorState G) (s : G) :
    (st.step s).turn = st.turn + 1 := rfl

section Group

variable {G : Type*} [Group G]

/-- The group element represented by the current word `s₁ * s₂ * ... * s_m`. -/
def word (st : RelatorState G) : G := st.moves.reverse.prod

/-- Unfolding lemma for `RelatorState.word`. -/
lemma word_def (st : RelatorState G) : st.word = st.moves.reverse.prod := rfl

@[simp, grind =]
lemma word_initial : (initialState G).word = 1 := rfl

@[simp, grind =]
lemma word_mk_nil : (⟨[]⟩ : RelatorState G).word = 1 := rfl

@[simp, grind =]
lemma word_mk_cons (s : G) (ms : List G) :
    (⟨s :: ms⟩ : RelatorState G).word = (⟨ms⟩ : RelatorState G).word * s := by
  simp [word]

@[simp, grind =]
lemma word_step (st : RelatorState G) (s : G) : (st.step s).word = st.word * s := by
  simp [step, word]

/-- The list of group elements `[w_m, w_{m-1}, ..., w_0]` visited along the play so far. -/
def visited : RelatorState G → List G
  | ⟨[]⟩ => [1]
  | ⟨s :: ms⟩ => (⟨s :: ms⟩ : RelatorState G).word :: visited ⟨ms⟩

@[simp, grind =]
lemma visited_initial : (initialState G).visited = [1] := by
  simp [initialState, visited]

@[simp, grind =]
lemma visited_mk_nil : (⟨[]⟩ : RelatorState G).visited = [1] := by
  simp [visited]

@[simp, grind =]
lemma visited_mk_cons (s : G) (ms : List G) :
    (⟨s :: ms⟩ : RelatorState G).visited =
      ((⟨ms⟩ : RelatorState G).word * s) :: (⟨ms⟩ : RelatorState G).visited := by
  simp [visited]

@[simp, grind =]
lemma visited_step (st : RelatorState G) (s : G) :
    (st.step s).visited = (st.word * s) :: st.visited := by
  rcases st with ⟨ms⟩
  simp [step]

/-- The length of `st.visited` is `st.moves.length + 1`. -/
@[simp, grind =]
lemma length_visited (st : RelatorState G) : st.visited.length = st.moves.length + 1 := by
  rcases st with ⟨ms⟩
  induction ms with
  | nil => simp
  | cons s ms ih => simp [ih]

/-- The current word `st.word` is always the head (and a member) of `st.visited`. -/
@[simp]
lemma word_mem_visited (st : RelatorState G) : st.word ∈ st.visited := by
  rcases st with ⟨_ | ⟨s, ms⟩⟩ <;> simp

/-- The identity `1` is always in `st.visited`. -/
@[simp]
lemma one_mem_visited (st : RelatorState G) : (1 : G) ∈ st.visited := by
  rcases st with ⟨ms⟩
  induction ms with
  | nil => simp
  | cons s ms ih => simp [ih]

/-- A move `s : G` is legal from `st` in a relator game over `S` iff `s ∈ S ∪ S⁻¹` and `s` is
not the inverse of the immediately preceding generator. -/
def IsLegalMove (S : Set G) (st : RelatorState G) (s : G) : Prop :=
  s ∈ symmGenSet S ∧ ∀ prev ∈ st.lastMove, s ≠ prev⁻¹

lemma isLegalMove_def (S : Set G) (st : RelatorState G) (s : G) :
    st.IsLegalMove S s = (s ∈ symmGenSet S ∧ ∀ prev ∈ st.lastMove, s ≠ prev⁻¹) := rfl

/-- `IsLegalMove` is invariant under symmetric generator membership and last-move checks. -/
lemma isLegalMove_iff {S : Set G} {st : RelatorState G} {s : G} :
    st.IsLegalMove S s ↔ s ∈ symmGenSet S ∧ ∀ prev ∈ st.lastMove, s ≠ prev⁻¹ := Iff.rfl

/-- Membership characterization for `IsLegalMove` at the initial position. -/
@[simp, grind =]
lemma isLegalMove_initial_iff {S : Set G} {s : G} :
    (initialState G).IsLegalMove S s ↔ s ∈ symmGenSet S := by
  simp [isLegalMove_iff]

/-- Membership characterization for `IsLegalMove` after stepping by `a`. -/
@[simp, grind =]
lemma isLegalMove_step_iff {S : Set G} {st : RelatorState G} {a s : G} :
    (st.step a).IsLegalMove S s ↔ s ∈ symmGenSet S ∧ s ≠ a⁻¹ := by
  simp [isLegalMove_iff]

/-- Predicate expressing that no group element has yet been visited twice along `st`. -/
def IsNoRepeat (st : RelatorState G) : Prop := st.visited.Nodup

@[simp]
lemma isNoRepeat_initial : (initialState G).IsNoRepeat := by simp [IsNoRepeat]

/-- Playing `s` from `st` closes a relator (revisits a previously visited group element). -/
def IsRelatorMove (st : RelatorState G) (s : G) : Prop := st.word * s ∈ st.visited

@[simp, grind =]
lemma isRelatorMove_def (st : RelatorState G) (s : G) :
    st.IsRelatorMove s = (st.word * s ∈ st.visited) := rfl

lemma isNoRepeat_step_iff {st : RelatorState G} {s : G} :
    (st.step s).IsNoRepeat ↔ ¬ st.IsRelatorMove s ∧ st.IsNoRepeat := by
  simp [IsNoRepeat, IsRelatorMove]

/-- Remaining unvisited vertices in a finite group `G`, used as termination measure. -/
noncomputable def fuel (st : RelatorState G) : ℕ :=
  Nat.card G - st.visited.length

lemma length_visited_le_card [Finite G] {st : RelatorState G} (hst : st.IsNoRepeat) :
    st.visited.length ≤ Nat.card G := by
  classical
  have := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, ← List.toFinset_card_of_nodup hst]
  exact Finset.card_le_univ st.visited.toFinset

lemma fuel_step_lt [Finite G] {st : RelatorState G} {s : G}
    (hst : st.IsNoRepeat) (hno : ¬ st.IsRelatorMove s) :
    (st.step s).fuel < st.fuel := by
  have hstep : (st.step s).IsNoRepeat := isNoRepeat_step_iff.mpr ⟨hno, hst⟩
  have hle : (st.step s).visited.length ≤ Nat.card G := length_visited_le_card hstep
  simp only [fuel, visited_step, List.length_cons] at hle ⊢
  omega

/-- Remark 2.2: whenever `|S ∪ S⁻¹| ≥ 2` (for instance, for any generating set of a group of
order at least `3`), every game state has at least one legal move. -/
theorem exists_isLegalMove_of_two_le_ncard {S : Set G}
    (hcard : 2 ≤ (symmGenSet S).ncard) (st : RelatorState G) :
    ∃ s : G, st.IsLegalMove S s := by
  classical
  rcases hlast : st.lastMove with _ | prev
  · have hne : (symmGenSet S).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hcard
    obtain ⟨s, hs⟩ := hne
    exact ⟨s, hs, by simp [hlast]⟩
  · have hfin : (symmGenSet S).Finite := by
      by_contra hinf
      rw [Set.Infinite.ncard hinf] at hcard
      omega
    have hdiff : 1 ≤ (symmGenSet S \ {prev⁻¹}).ncard := by
      by_cases hmem : prev⁻¹ ∈ symmGenSet S
      · have hle := Set.ncard_sdiff_singleton_add_one hmem hfin
        omega
      · rw [Set.sdiff_singleton_eq_self hmem]
        omega
    obtain ⟨s, hs⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (symmGenSet S \ {prev⁻¹}).ncard ≠ 0)
    exact ⟨s, hs.1, by simpa [hlast] using hs.2⟩

/-- Remark 2.2: any generating set `S` of a group `G` with `3 ≤ Nat.card G` satisfies
`2 ≤ (symmGenSet S).ncard`, so neither `REL(G, S)` nor `RAV(G, S)` can end from lack of legal
moves. -/
theorem two_le_ncard_symmGenSet_of_closure_eq_top [Finite G] {S : Set G}
    (hGen : Subgroup.closure S = ⊤) (hCard : 3 ≤ Nat.card G) :
    2 ≤ (symmGenSet S).ncard := by
  classical
  have hfin : (symmGenSet S).Finite := Set.toFinite _
  by_contra hlt
  have hle : (symmGenSet S).ncard ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · have hempty : symmGenSet S = ∅ := (Set.ncard_eq_zero hfin).mp h0
    have hS : S = ∅ := Set.eq_empty_of_subset Set.subset_union_left hempty
    rw [hS, Subgroup.closure_empty] at hGen
    have hbot : (⊥ : Subgroup G) = ⊤ := hGen
    have h1 : ∀ x : G, x = 1 := fun x ↦ Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top x)
    have : Subsingleton G := ⟨fun x y ↦ (h1 x).trans (h1 y).symm⟩
    have hcard1 : Nat.card G = 1 := Nat.card_unique
    omega
  · obtain ⟨s, hs⟩ := Set.ncard_eq_one.mp h1
    have hsub : Subgroup.closure S ≤ Subgroup.zpowers s := by
      rw [Subgroup.closure_le]
      intro x hx
      have hx' : x ∈ symmGenSet S := Or.inl hx
      rw [hs, Set.mem_singleton_iff] at hx'
      rw [hx']
      exact Subgroup.mem_zpowers s
    have htop : Subgroup.zpowers s = ⊤ := top_le_iff.mp (hGen.symm.trans_le hsub)
    have hsinv : s⁻¹ ∈ symmGenSet S := inv_mem_symmGenSet.mpr (by rw [hs]; rfl)
    rw [hs, Set.mem_singleton_iff] at hsinv
    have hsq : s ^ 2 = 1 := by
      rw [sq]
      nth_rw 1 [← hsinv]
      exact inv_mul_cancel s
    have hord_dvd : orderOf s ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
    have hcard_eq : Nat.card G = orderOf s := by
      have := Fintype.ofFinite G
      let e : G ≃ Subgroup.zpowers s :=
        ⟨fun x ↦ ⟨x, htop ▸ Subgroup.mem_top x⟩, (↑), fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_zpowers]
    have hle2 : Nat.card G ≤ 2 := hcard_eq ▸ Nat.le_of_dvd (by decide) hord_dvd
    omega

/-- Remark 2.2: for any finite group `G` with `3 ≤ Nat.card G` and generating set `S`, every
game state has at least one legal move, so neither `REL(G, S)` nor `RAV(G, S)` can end from lack
of legal moves. -/
theorem exists_isLegalMove_of_three_le_card [Finite G] {S : Set G}
    (hGen : Subgroup.closure S = ⊤) (hCard : 3 ≤ Nat.card G) (st : RelatorState G) :
    ∃ s : G, st.IsLegalMove S s :=
  exists_isLegalMove_of_two_le_ncard (two_le_ncard_symmGenSet_of_closure_eq_top hGen hCard) st

end Group

end RelatorState

end Core

/-! ### 2. Strategies, Game Values, and Determinacy for `REL` and `RAV` -/

section Strategies

variable {G : Type*} [Group G]

/-- A deterministic strategy for a relator game chooses a generator `G` at each position. -/
abbrev RelatorStrategy (G : Type*) := RelatorState G → G

/-- `IsWinningStrategyREL S player σ st` holds if `σ` guarantees a win in `REL(G, S)` for
`player : Fin 2` starting from the valid position `st`. -/
def IsWinningStrategyREL [Finite G] (S : Set G) (player : Fin 2)
    (σ : RelatorStrategy G) (st : RelatorState G) : Prop :=
  ∃ _h : st.IsNoRepeat,
    if st.turn % 2 = player.val then
      st.IsLegalMove S (σ st) ∧
        (st.IsRelatorMove (σ st) ∨
          ∃ _ : ¬ st.IsRelatorMove (σ st),
            IsWinningStrategyREL S player σ (st.step (σ st)))
    else
      ∀ s : G, st.IsLegalMove S s →
        ¬ st.IsRelatorMove s ∧
          ∃ _ : ¬ st.IsRelatorMove s, IsWinningStrategyREL S player σ (st.step s)
termination_by st.fuel
decreasing_by
  all_goals exact RelatorState.fuel_step_lt ‹_› ‹_›

theorem isWinningStrategyREL_iff [Finite G] {S : Set G} {player : Fin 2}
    {σ : RelatorStrategy G} {st : RelatorState G} (hst : st.IsNoRepeat) :
    IsWinningStrategyREL S player σ st ↔
      if st.turn % 2 = player.val then
        st.IsLegalMove S (σ st) ∧
          (st.IsRelatorMove (σ st) ∨ IsWinningStrategyREL S player σ (st.step (σ st)))
      else
        ∀ s : G, st.IsLegalMove S s →
          ¬ st.IsRelatorMove s ∧ IsWinningStrategyREL S player σ (st.step s) := by
  rw [IsWinningStrategyREL]
  constructor
  · rintro ⟨_, h⟩
    split_ifs at h ⊢
    · refine ⟨h.1, h.2.imp_right fun ⟨_, hnext⟩ ↦ hnext⟩
    · intro s hs
      exact ⟨(h s hs).1, (h s hs).2.2⟩
  · intro h
    refine ⟨hst, ?_⟩
    split_ifs at h ⊢
    · refine ⟨h.1, ?_⟩
      by_cases hrel : st.IsRelatorMove (σ st)
      · exact Or.inl hrel
      · exact Or.inr ⟨hrel, h.2.resolve_left hrel⟩
    · intro s hs
      have hnot : ¬ st.IsRelatorMove s := (h s hs).1
      exact ⟨hnot, hnot, (h s hs).2⟩

/-- `IsWinningStrategyRAV S player σ st` holds if `σ` guarantees a win in `RAV(G, S)` for
`player : Fin 2` starting from the valid position `st`. -/
def IsWinningStrategyRAV [Finite G] (S : Set G) (player : Fin 2)
    (σ : RelatorStrategy G) (st : RelatorState G) : Prop :=
  ∃ _h : st.IsNoRepeat,
    if st.turn % 2 = player.val then
      st.IsLegalMove S (σ st) ∧
        ∃ _ : ¬ st.IsRelatorMove (σ st),
          IsWinningStrategyRAV S player σ (st.step (σ st))
    else
      ∀ s : G, st.IsLegalMove S s →
        st.IsRelatorMove s ∨
          ∃ _ : ¬ st.IsRelatorMove s, IsWinningStrategyRAV S player σ (st.step s)
termination_by st.fuel
decreasing_by
  all_goals exact RelatorState.fuel_step_lt ‹_› ‹_›

theorem isWinningStrategyRAV_iff [Finite G] {S : Set G} {player : Fin 2}
    {σ : RelatorStrategy G} {st : RelatorState G} (hst : st.IsNoRepeat) :
    IsWinningStrategyRAV S player σ st ↔
      if st.turn % 2 = player.val then
        st.IsLegalMove S (σ st) ∧ ¬ st.IsRelatorMove (σ st) ∧
          IsWinningStrategyRAV S player σ (st.step (σ st))
      else
        ∀ s : G, st.IsLegalMove S s →
          st.IsRelatorMove s ∨ IsWinningStrategyRAV S player σ (st.step s) := by
  rw [IsWinningStrategyRAV]
  constructor
  · rintro ⟨_, h⟩
    split_ifs at h ⊢
    · exact ⟨h.1, h.2.1, h.2.2⟩
    · intro s hs
      exact (h s hs).imp_right fun ⟨_, hnext⟩ ↦ hnext
  · intro h
    refine ⟨hst, ?_⟩
    split_ifs at h ⊢
    · exact ⟨h.1, h.2.1, h.2.2⟩
    · intro s hs
      by_cases hrel : st.IsRelatorMove s
      · exact Or.inl hrel
      · exact Or.inr ⟨hrel, (h s hs).resolve_left hrel⟩

/-- `player` (where `0` is Player 1 and `1` is Player 2) has a winning strategy for
`REL(G, S)`. -/
def HasWinningStrategyREL [Finite G] (S : Set G) (player : Fin 2) : Prop :=
  ∃ σ : RelatorStrategy G, IsWinningStrategyREL S player σ (initialState G)

lemma hasWinningStrategyREL_def [Finite G] (S : Set G) (player : Fin 2) :
    HasWinningStrategyREL S player =
      ∃ σ : RelatorStrategy G, IsWinningStrategyREL S player σ (initialState G) := rfl

/-- `player` (where `0` is Player 1 and `1` is Player 2) has a winning strategy for
`RAV(G, S)`. -/
def HasWinningStrategyRAV [Finite G] (S : Set G) (player : Fin 2) : Prop :=
  ∃ σ : RelatorStrategy G, IsWinningStrategyRAV S player σ (initialState G)

lemma hasWinningStrategyRAV_def [Finite G] (S : Set G) (player : Fin 2) :
    HasWinningStrategyRAV S player =
      ∃ σ : RelatorStrategy G, IsWinningStrategyRAV S player σ (initialState G) := rfl

/-- Backward-induction winning value for the player to move in `REL(G, S)`. -/
def currentWinsREL [Finite G] (S : Set G) (st : RelatorState G) : Prop :=
  ∃ _h : st.IsNoRepeat,
    ∃ s : G, st.IsLegalMove S s ∧
      (st.IsRelatorMove s ∨ ∃ _ : ¬ st.IsRelatorMove s, ¬ currentWinsREL S (st.step s))
termination_by st.fuel
decreasing_by exact RelatorState.fuel_step_lt ‹_› ‹_›

theorem currentWinsREL_iff [Finite G] {S : Set G} {st : RelatorState G} (hst : st.IsNoRepeat) :
    currentWinsREL S st ↔
      ∃ s : G, st.IsLegalMove S s ∧
        (st.IsRelatorMove s ∨ ¬ currentWinsREL S (st.step s)) := by
  rw [currentWinsREL]
  constructor
  · rintro ⟨_, s, hs, hwin⟩
    exact ⟨s, hs, hwin.imp_right fun ⟨_, hnext⟩ ↦ hnext⟩
  · rintro ⟨s, hs, hwin⟩
    refine ⟨hst, s, hs, ?_⟩
    by_cases hrel : st.IsRelatorMove s
    · exact Or.inl hrel
    · exact Or.inr ⟨hrel, hwin.resolve_left hrel⟩

/-- Backward-induction winning value for the player to move in `RAV(G, S)`. -/
def currentWinsRAV [Finite G] (S : Set G) (st : RelatorState G) : Prop :=
  ∃ _h : st.IsNoRepeat,
    ∃ s : G, st.IsLegalMove S s ∧
      ∃ _ : ¬ st.IsRelatorMove s, ¬ currentWinsRAV S (st.step s)
termination_by st.fuel
decreasing_by exact RelatorState.fuel_step_lt ‹_› ‹_›

theorem currentWinsRAV_iff [Finite G] {S : Set G} {st : RelatorState G} (hst : st.IsNoRepeat) :
    currentWinsRAV S st ↔
      ∃ s : G, st.IsLegalMove S s ∧
        ¬ st.IsRelatorMove s ∧ ¬ currentWinsRAV S (st.step s) := by
  rw [currentWinsRAV]
  constructor
  · rintro ⟨_, s, hs, hnot, hnext⟩
    exact ⟨s, hs, hnot, hnext⟩
  · rintro ⟨s, hs, hnot, hnext⟩
    exact ⟨hst, s, hs, hnot, hnext⟩

private lemma isWinningStrategyREL_implies_currentWinsREL [Finite G] (S : Set G)
    (player : Fin 2) (σ : RelatorStrategy G) (st : RelatorState G)
    (hwin : IsWinningStrategyREL S player σ st) :
    if st.turn % 2 = player.val then currentWinsREL S st else ¬ currentWinsREL S st := by
  induction hn : st.fuel using Nat.strong_induction_on generalizing st with
  | ind k ih =>
    have hst : st.IsNoRepeat := by
      rw [IsWinningStrategyREL] at hwin
      exact hwin.1
    rw [isWinningStrategyREL_iff hst] at hwin
    split_ifs at hwin ⊢ with hturn
    · obtain ⟨hs_leg, hs_win⟩ := hwin
      rw [currentWinsREL_iff hst]
      refine ⟨σ st, hs_leg, ?_⟩
      rcases hs_win with hrel | hnext
      · exact Or.inl hrel
      · by_cases hrel : st.IsRelatorMove (σ st)
        · exact Or.inl hrel
        · right
          have hlt : (st.step (σ st)).fuel < k := hn ▸ RelatorState.fuel_step_lt hst hrel
          have ih' := ih (st.step (σ st)).fuel hlt (st.step (σ st)) hnext rfl
          have hne : (st.step (σ st)).turn % 2 ≠ player.val := by
            simp only [RelatorState.turn_step]
            omega
          simp only [hne, ↓reduceIte] at ih'
          exact ih'
    · rw [currentWinsREL_iff hst]
      rintro ⟨s, hs_leg, hs_rel⟩
      obtain ⟨hnotrel, hnext⟩ := hwin s hs_leg
      have hrel' : ¬ currentWinsREL S (st.step s) := hs_rel.resolve_left hnotrel
      have hlt : (st.step s).fuel < k := hn ▸ RelatorState.fuel_step_lt hst hnotrel
      have ih' := ih (st.step s).fuel hlt (st.step s) hnext rfl
      have heq : (st.step s).turn % 2 = player.val := by
        simp only [RelatorState.turn_step]
        omega
      simp only [heq, ↓reduceIte] at ih'
      exact hrel' ih'

private noncomputable def optStrategyREL [Finite G] (S : Set G) : RelatorStrategy G :=
  fun st ↦ by
    classical
    exact if h : st.IsNoRepeat ∧ currentWinsREL S st then
      Classical.choose ((currentWinsREL_iff h.1).mp h.2)
    else 1

private lemma optStrategyREL_isWinning [Finite G] (S : Set G) (player : Fin 2)
    (st : RelatorState G) (hst : st.IsNoRepeat)
    (hcur : if st.turn % 2 = player.val then currentWinsREL S st else ¬ currentWinsREL S st) :
    IsWinningStrategyREL S player (optStrategyREL S) st := by
  classical
  induction hn : st.fuel using Nat.strong_induction_on generalizing st with
  | ind k ih =>
    rw [isWinningStrategyREL_iff hst]
    split_ifs at hcur ⊢ with hturn
    · set s := Classical.choose ((currentWinsREL_iff hst).mp hcur)
      have hspec := Classical.choose_spec ((currentWinsREL_iff hst).mp hcur)
      change st.IsLegalMove S s ∧ _ at hspec
      have hσ : optStrategyREL S st = s := by
        simp [optStrategyREL, hst, hcur, s]
      rw [hσ]
      refine ⟨hspec.1, ?_⟩
      rcases hspec.2 with hrel | hnotcur
      · exact Or.inl hrel
      · by_cases hrel : st.IsRelatorMove s
        · exact Or.inl hrel
        · right
          have hlt : (st.step s).fuel < k := hn ▸ RelatorState.fuel_step_lt hst hrel
          have hno' : (st.step s).IsNoRepeat :=
            RelatorState.isNoRepeat_step_iff.mpr ⟨hrel, hst⟩
          have hne : (st.step s).turn % 2 ≠ player.val := by
            simp only [RelatorState.turn_step]
            omega
          have hcur' : (if (st.step s).turn % 2 = player.val then
              currentWinsREL S (st.step s) else ¬ currentWinsREL S (st.step s)) := by
            split_ifs
            · exfalso; omega
            · exact hnotcur
          exact ih (st.step s).fuel hlt (st.step s) hno' hcur' rfl
    · intro s hs_leg
      have hnotrel : ¬ st.IsRelatorMove s := by
        intro hrel
        exact hcur ((currentWinsREL_iff hst).mpr ⟨s, hs_leg, Or.inl hrel⟩)
      have hcur' : currentWinsREL S (st.step s) := by
        by_contra hnot
        exact hcur ((currentWinsREL_iff hst).mpr ⟨s, hs_leg, Or.inr hnot⟩)
      refine ⟨hnotrel, ?_⟩
      have hlt : (st.step s).fuel < k := hn ▸ RelatorState.fuel_step_lt hst hnotrel
      have hno' : (st.step s).IsNoRepeat :=
        RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hst⟩
      have heq : (st.step s).turn % 2 = player.val := by
        simp only [RelatorState.turn_step]
        omega
      have hcur'' : (if (st.step s).turn % 2 = player.val then
          currentWinsREL S (st.step s) else ¬ currentWinsREL S (st.step s)) := by
        split_ifs
        exact hcur'
      exact ih (st.step s).fuel hlt (st.step s) hno' hcur'' rfl

/-- Player 1 has a winning strategy in `REL(G, S)` iff `currentWinsREL S (initialState G)`. -/
theorem hasWinningStrategyREL_p1_iff [Finite G] {S : Set G} :
    HasWinningStrategyREL S 0 ↔ currentWinsREL S (initialState G) := by
  constructor
  · rintro ⟨σ, hσ⟩
    have h := isWinningStrategyREL_implies_currentWinsREL S 0 σ (initialState G) hσ
    simpa using h
  · intro hcur
    exact ⟨optStrategyREL S, optStrategyREL_isWinning S 0 (initialState G)
      RelatorState.isNoRepeat_initial (by simpa using hcur)⟩

/-- Player 2 has a winning strategy in `REL(G, S)` iff `¬ currentWinsREL S (initialState G)`. -/
theorem hasWinningStrategyREL_p2_iff [Finite G] {S : Set G} :
    HasWinningStrategyREL S 1 ↔ ¬ currentWinsREL S (initialState G) := by
  constructor
  · rintro ⟨σ, hσ⟩
    have h := isWinningStrategyREL_implies_currentWinsREL S 1 σ (initialState G) hσ
    simpa using h
  · intro hcur
    exact ⟨optStrategyREL S, optStrategyREL_isWinning S 1 (initialState G)
      RelatorState.isNoRepeat_initial (by simpa using hcur)⟩

/-- Determinacy of `REL(G, S)`: Player 2 wins iff Player 1 does not win. -/
theorem not_hasWinningStrategyREL_p1_iff [Finite G] {S : Set G} :
    ¬ HasWinningStrategyREL S 0 ↔ HasWinningStrategyREL S 1 := by
  rw [hasWinningStrategyREL_p1_iff, hasWinningStrategyREL_p2_iff]

private lemma isWinningStrategyRAV_implies_currentWinsRAV [Finite G] (S : Set G)
    (player : Fin 2) (σ : RelatorStrategy G) (st : RelatorState G)
    (hwin : IsWinningStrategyRAV S player σ st) :
    if st.turn % 2 = player.val then currentWinsRAV S st else ¬ currentWinsRAV S st := by
  induction hn : st.fuel using Nat.strong_induction_on generalizing st with
  | ind k ih =>
    have hst : st.IsNoRepeat := by
      rw [IsWinningStrategyRAV] at hwin
      exact hwin.1
    rw [isWinningStrategyRAV_iff hst] at hwin
    split_ifs at hwin ⊢ with hturn
    · obtain ⟨hs_leg, hnotrel, hnext⟩ := hwin
      rw [currentWinsRAV_iff hst]
      refine ⟨σ st, hs_leg, hnotrel, ?_⟩
      have hlt : (st.step (σ st)).fuel < k := hn ▸ RelatorState.fuel_step_lt hst hnotrel
      have ih' := ih (st.step (σ st)).fuel hlt (st.step (σ st)) hnext rfl
      have hne : (st.step (σ st)).turn % 2 ≠ player.val := by
        simp only [RelatorState.turn_step]
        omega
      simp only [hne, ↓reduceIte] at ih'
      exact ih'
    · rw [currentWinsRAV_iff hst]
      rintro ⟨s, hs_leg, hnotrel, hnotcur⟩
      rcases hwin s hs_leg with hrel | hnext
      · exact hnotrel hrel
      · have hlt : (st.step s).fuel < k := hn ▸ RelatorState.fuel_step_lt hst hnotrel
        have ih' := ih (st.step s).fuel hlt (st.step s) hnext rfl
        have heq : (st.step s).turn % 2 = player.val := by
          simp only [RelatorState.turn_step]
          omega
        simp only [heq, ↓reduceIte] at ih'
        exact hnotcur ih'

private noncomputable def optStrategyRAV [Finite G] (S : Set G) : RelatorStrategy G :=
  fun st ↦ by
    classical
    exact if h : st.IsNoRepeat ∧ currentWinsRAV S st then
      Classical.choose ((currentWinsRAV_iff h.1).mp h.2)
    else 1

private lemma optStrategyRAV_isWinning [Finite G] (S : Set G) (player : Fin 2)
    (st : RelatorState G) (hst : st.IsNoRepeat)
    (hcur : if st.turn % 2 = player.val then currentWinsRAV S st else ¬ currentWinsRAV S st) :
    IsWinningStrategyRAV S player (optStrategyRAV S) st := by
  classical
  induction hn : st.fuel using Nat.strong_induction_on generalizing st with
  | ind k ih =>
    rw [isWinningStrategyRAV_iff hst]
    split_ifs at hcur ⊢ with hturn
    · set s := Classical.choose ((currentWinsRAV_iff hst).mp hcur)
      have hspec := Classical.choose_spec ((currentWinsRAV_iff hst).mp hcur)
      change st.IsLegalMove S s ∧ _ at hspec
      have hσ : optStrategyRAV S st = s := by
        simp [optStrategyRAV, hst, hcur, s]
      rw [hσ]
      refine ⟨hspec.1, hspec.2.1, ?_⟩
      have hlt : (st.step s).fuel < k := hn ▸ RelatorState.fuel_step_lt hst hspec.2.1
      have hno' : (st.step s).IsNoRepeat :=
        RelatorState.isNoRepeat_step_iff.mpr ⟨hspec.2.1, hst⟩
      have hne : (st.step s).turn % 2 ≠ player.val := by
        simp only [RelatorState.turn_step]
        omega
      have hcur' : (if (st.step s).turn % 2 = player.val then
          currentWinsRAV S (st.step s) else ¬ currentWinsRAV S (st.step s)) := by
        split_ifs
        · exfalso; omega
        · exact hspec.2.2
      exact ih (st.step s).fuel hlt (st.step s) hno' hcur' rfl
    · intro s hs_leg
      by_cases hrel : st.IsRelatorMove s
      · exact Or.inl hrel
      · right
        have hcur' : currentWinsRAV S (st.step s) := by
          by_contra hnot
          exact hcur ((currentWinsRAV_iff hst).mpr ⟨s, hs_leg, hrel, hnot⟩)
        have hlt : (st.step s).fuel < k := hn ▸ RelatorState.fuel_step_lt hst hrel
        have hno' : (st.step s).IsNoRepeat :=
          RelatorState.isNoRepeat_step_iff.mpr ⟨hrel, hst⟩
        have heq : (st.step s).turn % 2 = player.val := by
          simp only [RelatorState.turn_step]
          omega
        have hcur'' : (if (st.step s).turn % 2 = player.val then
            currentWinsRAV S (st.step s) else ¬ currentWinsRAV S (st.step s)) := by
          split_ifs
          exact hcur'
        exact ih (st.step s).fuel hlt (st.step s) hno' hcur'' rfl

/-- Player 1 has a winning strategy in `RAV(G, S)` iff `currentWinsRAV S (initialState G)`. -/
theorem hasWinningStrategyRAV_p1_iff [Finite G] {S : Set G} :
    HasWinningStrategyRAV S 0 ↔ currentWinsRAV S (initialState G) := by
  constructor
  · rintro ⟨σ, hσ⟩
    have h := isWinningStrategyRAV_implies_currentWinsRAV S 0 σ (initialState G) hσ
    simpa using h
  · intro hcur
    exact ⟨optStrategyRAV S, optStrategyRAV_isWinning S 0 (initialState G)
      RelatorState.isNoRepeat_initial (by simpa using hcur)⟩

/-- Player 2 has a winning strategy in `RAV(G, S)` iff `¬ currentWinsRAV S (initialState G)`. -/
theorem hasWinningStrategyRAV_p2_iff [Finite G] {S : Set G} :
    HasWinningStrategyRAV S 1 ↔ ¬ currentWinsRAV S (initialState G) := by
  constructor
  · rintro ⟨σ, hσ⟩
    have h := isWinningStrategyRAV_implies_currentWinsRAV S 1 σ (initialState G) hσ
    simpa using h
  · intro hcur
    exact ⟨optStrategyRAV S, optStrategyRAV_isWinning S 1 (initialState G)
      RelatorState.isNoRepeat_initial (by simpa using hcur)⟩

/-- Determinacy of `RAV(G, S)`: Player 2 wins iff Player 1 does not win. -/
theorem not_hasWinningStrategyRAV_p1_iff [Finite G] {S : Set G} :
    ¬ HasWinningStrategyRAV S 0 ↔ HasWinningStrategyRAV S 1 := by
  rw [hasWinningStrategyRAV_p1_iff, hasWinningStrategyRAV_p2_iff]

/-- Remark 2.2: on the trivial group `Unit` with its identity-free generating set `∅`, no state
has a legal move. -/
theorem not_isLegalMove_unit_empty (st : RelatorState Unit) (s : Unit) :
    ¬ st.IsLegalMove (∅ : Set Unit) s := by
  intro hs
  rcases hs with ⟨hs | hs, _⟩
  · exact hs
  · exact hs

/-- Remark 2.2: on the trivial group `Unit` with `S = ∅`, Player 1 has no legal opening move, so
Player 2 wins both `REL` and `RAV` without a relator being formed. -/
theorem hasWinningStrategy_unit_empty :
    HasWinningStrategyREL (∅ : Set Unit) 1 ∧ HasWinningStrategyRAV (∅ : Set Unit) 1 := by
  constructor
  · refine ⟨fun _ ↦ (), ?_⟩
    rw [isWinningStrategyREL_iff RelatorState.isNoRepeat_initial]
    simp only [RelatorState.turn_initial, Nat.zero_mod, Fin.val_one, zero_ne_one, ↓reduceIte]
    intro s hs
    exact False.elim (not_isLegalMove_unit_empty _ s hs)
  · refine ⟨fun _ ↦ (), ?_⟩
    rw [isWinningStrategyRAV_iff RelatorState.isNoRepeat_initial]
    simp only [RelatorState.turn_initial, Nat.zero_mod, Fin.val_one, zero_ne_one, ↓reduceIte]
    intro s hs
    exact False.elim (not_isLegalMove_unit_empty _ s hs)

/-- Remark 2.2: in `Multiplicative (ZMod 2)` with `S = {ofAdd 1}`, after Player 1 plays `ofAdd 1`,
no legal move remains for Player 2. -/
theorem not_isLegalMove_zmod_two_step (s : Multiplicative (ZMod 2)) :
    ¬ ((initialState (Multiplicative (ZMod 2))).step (Multiplicative.ofAdd 1)).IsLegalMove
      ({Multiplicative.ofAdd (1 : ZMod 2)} : Set (Multiplicative (ZMod 2))) s := by
  rw [RelatorState.isLegalMove_step_iff, mem_symmGenSet, Set.mem_singleton_iff,
    Set.mem_singleton_iff]
  rintro ⟨hs, hne⟩
  have hinv : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd 1 := by
    change Multiplicative.ofAdd (-(1 : ZMod 2)) = Multiplicative.ofAdd 1
    rw [show -(1 : ZMod 2) = 1 by decide]
  rcases hs with rfl | h
  · exact hne hinv.symm
  · exact hne (by rw [← inv_inv s, h, hinv])

/-- Remark 2.2: in `Multiplicative (ZMod 2)` with `S = {ofAdd 1}`, Player 1 wins both `REL` and
`RAV` because Player 2 has no legal move after turn 1. -/
theorem hasWinningStrategy_zmod_two :
    HasWinningStrategyREL
      ({Multiplicative.ofAdd (1 : ZMod 2)} : Set (Multiplicative (ZMod 2))) 0 ∧
    HasWinningStrategyRAV
      ({Multiplicative.ofAdd (1 : ZMod 2)} : Set (Multiplicative (ZMod 2))) 0 := by
  let S : Set (Multiplicative (ZMod 2)) := {Multiplicative.ofAdd (1 : ZMod 2)}
  have hleg0 : (initialState (Multiplicative (ZMod 2))).IsLegalMove S (Multiplicative.ofAdd 1) := by
    rw [RelatorState.isLegalMove_initial_iff, mem_symmGenSet]
    exact Or.inl rfl
  have hnotrel0 : ¬ (initialState (Multiplicative (ZMod 2))).IsRelatorMove
      (Multiplicative.ofAdd 1) := by
    simp only [RelatorState.isRelatorMove_def, RelatorState.word_initial, one_mul,
      RelatorState.visited_initial, List.mem_singleton]
    intro h
    have h0 : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd h
    exact absurd h0 (by decide)
  have hno1 : ((initialState (Multiplicative (ZMod 2))).step (Multiplicative.ofAdd 1)).IsNoRepeat :=
    RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel0, RelatorState.isNoRepeat_initial⟩
  constructor
  · refine ⟨fun _ ↦ Multiplicative.ofAdd 1, ?_⟩
    rw [isWinningStrategyREL_iff RelatorState.isNoRepeat_initial]
    simp only [RelatorState.turn_initial, Nat.zero_mod, Fin.val_zero, ↓reduceIte]
    refine ⟨hleg0, Or.inr ?_⟩
    rw [isWinningStrategyREL_iff hno1]
    simp only [RelatorState.turn_step, RelatorState.turn_initial, Nat.zero_add,
      show 1 % 2 ≠ (0 : Fin 2).val by decide, ↓reduceIte]
    intro s hs
    exact False.elim (not_isLegalMove_zmod_two_step s hs)
  · refine ⟨fun _ ↦ Multiplicative.ofAdd 1, ?_⟩
    rw [isWinningStrategyRAV_iff RelatorState.isNoRepeat_initial]
    simp only [RelatorState.turn_initial, Nat.zero_mod, Fin.val_zero, ↓reduceIte]
    refine ⟨hleg0, hnotrel0, ?_⟩
    rw [isWinningStrategyRAV_iff hno1]
    simp only [RelatorState.turn_step, RelatorState.turn_initial, Nat.zero_add,
      show 1 % 2 ≠ (0 : Fin 2).val by decide, ↓reduceIte]
    intro s hs
    exact False.elim (not_isLegalMove_zmod_two_step s hs)

/-- Invariant principle for proving `HasWinningStrategyREL`. -/
theorem hasWinningStrategyREL_of_invariant [Finite G] {S : Set G} {player : Fin 2}
    (σ : RelatorStrategy G) (Inv : RelatorState G → Prop)
    (hinit : Inv (initialState G))
    (hno : ∀ st, Inv st → st.IsNoRepeat)
    (hp : ∀ st, Inv st → st.turn % 2 = player.val →
      st.IsLegalMove S (σ st) ∧ (st.IsRelatorMove (σ st) ∨ Inv (st.step (σ st))))
    (ho : ∀ st, Inv st → st.turn % 2 ≠ player.val →
      ∀ s : G, st.IsLegalMove S s → ¬ st.IsRelatorMove s ∧ Inv (st.step s)) :
    HasWinningStrategyREL S player := by
  refine ⟨σ, ?_⟩
  have hmain : ∀ st, Inv st → IsWinningStrategyREL S player σ st := by
    intro st hinv
    induction hn : st.fuel using Nat.strong_induction_on generalizing st with
    | ind k ih =>
      have hst : st.IsNoRepeat := hno st hinv
      rw [isWinningStrategyREL_iff hst]
      split_ifs with hturn
      · obtain ⟨hleg, hwin⟩ := hp st hinv hturn
        refine ⟨hleg, ?_⟩
        rcases hwin with hrel | hnext
        · exact Or.inl hrel
        · by_cases hrel : st.IsRelatorMove (σ st)
          · exact Or.inl hrel
          · right
            have hlt : (st.step (σ st)).fuel < k := hn ▸ RelatorState.fuel_step_lt hst hrel
            exact ih _ hlt (st.step (σ st)) hnext rfl
      · intro s hs_leg
        obtain ⟨hnotrel, hnext⟩ := ho st hinv hturn s hs_leg
        refine ⟨hnotrel, ?_⟩
        have hlt : (st.step s).fuel < k := hn ▸ RelatorState.fuel_step_lt hst hnotrel
        exact ih _ hlt (st.step s) hnext rfl
  exact hmain (initialState G) hinit

/-- Invariant principle for proving `HasWinningStrategyRAV`. -/
theorem hasWinningStrategyRAV_of_invariant [Finite G] {S : Set G} {player : Fin 2}
    (σ : RelatorStrategy G) (Inv : RelatorState G → Prop)
    (hinit : Inv (initialState G))
    (hno : ∀ st, Inv st → st.IsNoRepeat)
    (hp : ∀ st, Inv st → st.turn % 2 = player.val →
      st.IsLegalMove S (σ st) ∧ ¬ st.IsRelatorMove (σ st) ∧ Inv (st.step (σ st)))
    (ho : ∀ st, Inv st → st.turn % 2 ≠ player.val →
      ∀ s : G, st.IsLegalMove S s → ¬ st.IsRelatorMove s → Inv (st.step s)) :
    HasWinningStrategyRAV S player := by
  refine ⟨σ, ?_⟩
  have hmain : ∀ st, Inv st → IsWinningStrategyRAV S player σ st := by
    intro st hinv
    induction hn : st.fuel using Nat.strong_induction_on generalizing st with
    | ind k ih =>
      have hst : st.IsNoRepeat := hno st hinv
      rw [isWinningStrategyRAV_iff hst]
      split_ifs with hturn
      · obtain ⟨hleg, hnotrel, hnext⟩ := hp st hinv hturn
        refine ⟨hleg, hnotrel, ?_⟩
        have hlt : (st.step (σ st)).fuel < k := hn ▸ RelatorState.fuel_step_lt hst hnotrel
        exact ih _ hlt (st.step (σ st)) hnext rfl
      · intro s hs_leg
        by_cases hrel : st.IsRelatorMove s
        · exact Or.inl hrel
        · right
          have hnext := ho st hinv hturn s hs_leg hrel
          have hlt : (st.step s).fuel < k := hn ▸ RelatorState.fuel_step_lt hst hrel
          exact ih _ hlt (st.step s) hnext rfl
  exact hmain (initialState G) hinit

end Strategies

/-! ### 3. Cayley Graph Isomorphism Invariance (Theorem 2.7) -/

section CayleyIso

private def IsValidPlay {G : Type*} [Group G] (S : Set G) : RelatorState G → Prop
  | ⟨[]⟩ => True
  | ⟨s :: ms⟩ => (⟨ms⟩ : RelatorState G).IsLegalMove S s ∧ IsValidPlay S ⟨ms⟩

private lemma isValidPlay_step {G : Type*} [Group G] {S : Set G} {st : RelatorState G} {s : G}
    (hst : IsValidPlay S st) (hs : st.IsLegalMove S s) : IsValidPlay S (st.step s) := by
  simp only [RelatorState.step, IsValidPlay]
  exact ⟨hs, hst⟩

private def transportState {G H : Type*} [Group G] [Group H] (ψ : G ≃ H) :
    RelatorState G → RelatorState H
  | ⟨[]⟩ => ⟨[]⟩
  | ⟨s :: ms⟩ =>
      let prev := transportState ψ ⟨ms⟩
      prev.step (prev.word⁻¹ * ψ (⟨s :: ms⟩ : RelatorState G).word)

private lemma transportState_word {G H : Type*} [Group G] [Group H] (ψ : G ≃ H)
    (h1 : ψ 1 = 1) (st : RelatorState G) :
    (transportState ψ st).word = ψ st.word := by
  rcases st with ⟨ms⟩
  induction ms with
  | nil => simp [transportState, h1]
  | cons s ms _ => simp [transportState]

private lemma transportState_visited {G H : Type*} [Group G] [Group H] (ψ : G ≃ H)
    (h1 : ψ 1 = 1) (st : RelatorState G) :
    (transportState ψ st).visited = st.visited.map ψ := by
  rcases st with ⟨ms⟩
  induction ms with
  | nil => simp [transportState, h1]
  | cons s ms ih =>
      simp only [transportState, RelatorState.visited_step, RelatorState.visited_mk_cons,
        List.map_cons, ih]
      rw [transportState_word ψ h1, RelatorState.word_mk_cons, mul_inv_cancel_left]

private lemma transportState_step {G H : Type*} [Group G] [Group H] (ψ : G ≃ H)
    (h1 : ψ 1 = 1) (st : RelatorState G) (s : G) :
    transportState ψ (st.step s) =
      (transportState ψ st).step ((ψ st.word)⁻¹ * ψ (st.word * s)) := by
  rcases st with ⟨ms⟩
  simp only [RelatorState.step, transportState, RelatorState.word_mk_cons]
  rw [transportState_word ψ h1]

private lemma transportState_isNoRepeat_iff {G H : Type*} [Group G] [Group H] (ψ : G ≃ H)
    (h1 : ψ 1 = 1) (st : RelatorState G) :
    (transportState ψ st).IsNoRepeat ↔ st.IsNoRepeat := by
  simp [RelatorState.IsNoRepeat, transportState_visited ψ h1, List.nodup_map_iff ψ.injective]

private lemma transportState_isRelatorMove_iff {G H : Type*} [Group G] [Group H] (ψ : G ≃ H)
    (h1 : ψ 1 = 1) (st : RelatorState G) (s : G) :
    (transportState ψ st).IsRelatorMove ((ψ st.word)⁻¹ * ψ (st.word * s)) ↔
      st.IsRelatorMove s := by
  simp [RelatorState.IsRelatorMove, transportState_word ψ h1, transportState_visited ψ h1,
    List.mem_map, ψ.injective.eq_iff]

private lemma one_not_mem_symmGenSet {G : Type*} [Group G] {S : Set G} (h1 : (1 : G) ∉ S) :
    (1 : G) ∉ symmGenSet S := by
  simpa [symmGenSet] using h1

private lemma adj_of_mem_symmGenSet {G : Type*} [Group G] {S : Set G}
    (u v : G) (hne : u ≠ v) (hmem : u⁻¹ * v ∈ symmGenSet S) :
    (SimpleGraph.mulCayley S).Adj u v := by
  rw [SimpleGraph.mulCayley_adj]
  refine ⟨hne, ?_⟩
  rcases hmem with h | h
  · exact Or.inl h
  · right
    simpa [mul_inv_rev] using h

private lemma mem_symmGenSet_of_adj {G : Type*} [Group G] {S : Set G}
    {u v : G} (hadj : (SimpleGraph.mulCayley S).Adj u v) :
    u⁻¹ * v ∈ symmGenSet S := by
  rw [SimpleGraph.mulCayley_adj] at hadj
  rcases hadj.2 with h | h
  · exact Or.inl h
  · right
    simpa [mul_inv_rev] using h

private lemma transport_legal_fwd {G H : Type*} [Group G] [Group H]
    {S : Set G} {T : Set H} (hS1 : (1 : G) ∉ S)
    (ψ : SimpleGraph.Iso (SimpleGraph.mulCayley S) (SimpleGraph.mulCayley T)) (hψ1 : ψ 1 = 1)
    {st : RelatorState G} (_hval : IsValidPlay S st) {s : G} (hs : st.IsLegalMove S s) :
    (transportState ψ.toEquiv st).IsLegalMove T ((ψ st.word)⁻¹ * ψ (st.word * s)) := by
  have hs1 : s ≠ 1 := fun h ↦ one_not_mem_symmGenSet hS1 (h ▸ hs.1)
  have hadj : (SimpleGraph.mulCayley S).Adj st.word (st.word * s) :=
    adj_of_mem_symmGenSet st.word (st.word * s) (by simpa using hs1)
      (by simpa using hs.1)
  have hadjT : (SimpleGraph.mulCayley T).Adj (ψ st.word) (ψ (st.word * s)) :=
    ψ.map_rel_iff.mpr hadj
  refine ⟨mem_symmGenSet_of_adj hadjT, ?_⟩
  rcases st with ⟨_ | ⟨a, ms⟩⟩
  · simp [transportState, RelatorState.lastMove]
  · intro prev hprev
    have hprev_eq : prev = (ψ (⟨ms⟩ : RelatorState G).word)⁻¹ *
        ψ (⟨a :: ms⟩ : RelatorState G).word := by
      simp only [transportState, RelatorState.lastMove_step, Option.mem_def, Option.some.injEq]
        at hprev
      rw [transportState_word ψ.toEquiv hψ1] at hprev
      exact hprev.symm
    subst hprev_eq
    intro hbad
    have hba : (ψ (⟨a :: ms⟩ : RelatorState G).word)⁻¹ * ψ ((⟨a :: ms⟩ : RelatorState G).word * s) =
        (ψ (⟨a :: ms⟩ : RelatorState G).word)⁻¹ * ψ (⟨ms⟩ : RelatorState G).word := by
      simpa [mul_inv_rev] using hbad
    have heq := ψ.injective (mul_left_cancel hba)
    rw [RelatorState.word_mk_cons, mul_assoc] at heq
    have heq' : (⟨ms⟩ : RelatorState G).word * (a * s) = (⟨ms⟩ : RelatorState G).word * 1 := by
      simpa using heq
    have has : a * s = 1 := mul_left_cancel heq'
    exact hs.2 a (by simp) (eq_inv_of_mul_eq_one_right has)

private lemma transport_legal_bwd {G H : Type*} [Group G] [Group H]
    {S : Set G} {T : Set H} (hT1 : (1 : H) ∉ T)
    (ψ : SimpleGraph.Iso (SimpleGraph.mulCayley S) (SimpleGraph.mulCayley T)) (hψ1 : ψ 1 = 1)
    {st : RelatorState G} (_hval : IsValidPlay S st) {t : H}
    (ht : (transportState ψ.toEquiv st).IsLegalMove T t) :
    let s := st.word⁻¹ * ψ.symm (ψ st.word * t)
    st.IsLegalMove S s ∧ (ψ st.word)⁻¹ * ψ (st.word * s) = t := by
  intro s
  have ht1 : t ≠ 1 := fun h ↦ one_not_mem_symmGenSet hT1 (h ▸ ht.1)
  have hadjT : (SimpleGraph.mulCayley T).Adj (ψ st.word) (ψ st.word * t) :=
    adj_of_mem_symmGenSet (ψ st.word) (ψ st.word * t) (by simpa using ht1)
      (by simpa using ht.1)
  have hadjS : (SimpleGraph.mulCayley S).Adj st.word (ψ.symm (ψ st.word * t)) := by
    rw [← ψ.map_rel_iff]
    simpa using hadjT
  have hmemS : s ∈ symmGenSet S := mem_symmGenSet_of_adj hadjS
  have hback : (ψ st.word)⁻¹ * ψ (st.word * s) = t := by
    simp [s]
  refine ⟨⟨hmemS, ?_⟩, hback⟩
  rcases st with ⟨_ | ⟨a, ms⟩⟩
  · simp [RelatorState.lastMove]
  · intro prev hprev
    have hpa : prev = a := by
      simp only [RelatorState.lastMove_mk_cons, Option.mem_def, Option.some.injEq] at hprev
      exact hprev.symm
    intro hs_eq
    rw [hpa] at hs_eq
    have hmul : (⟨a :: ms⟩ : RelatorState G).word * s = (⟨ms⟩ : RelatorState G).word := by
      rw [RelatorState.word_mk_cons, mul_assoc, hs_eq, mul_inv_cancel, mul_one]
    have ht_bad : t = ((ψ (⟨ms⟩ : RelatorState G).word)⁻¹ *
        ψ (⟨a :: ms⟩ : RelatorState G).word)⁻¹ := by
      rw [← hback, hmul]
      simp [mul_inv_rev]
    exact ht.2 ((ψ (⟨ms⟩ : RelatorState G).word)⁻¹ * ψ (⟨a :: ms⟩ : RelatorState G).word) (by
      simp [transportState, transportState_word ψ.toEquiv hψ1]) ht_bad

private lemma currentWinsREL_transport_iff {G H : Type*} [Group G] [Group H]
    [Finite G] [Finite H] {S : Set G} {T : Set H} (hS1 : (1 : G) ∉ S) (hT1 : (1 : H) ∉ T)
    (ψ : SimpleGraph.Iso (SimpleGraph.mulCayley S) (SimpleGraph.mulCayley T)) (hψ1 : ψ 1 = 1)
    (st : RelatorState G) (hval : IsValidPlay S st) (hst : st.IsNoRepeat) :
    currentWinsREL S st ↔ currentWinsREL T (transportState ψ.toEquiv st) := by
  induction hn : st.fuel using Nat.strong_induction_on generalizing st with
  | ind k ih =>
    have hnoT : (transportState ψ.toEquiv st).IsNoRepeat :=
      (transportState_isNoRepeat_iff ψ.toEquiv hψ1 st).mpr hst
    rw [currentWinsREL_iff hst, currentWinsREL_iff hnoT]
    constructor
    · rintro ⟨s, hs_leg, hs_win⟩
      refine ⟨(ψ.toEquiv st.word)⁻¹ * ψ.toEquiv (st.word * s),
        transport_legal_fwd hS1 ψ hψ1 hval hs_leg, ?_⟩
      rcases hs_win with hrel | hnotwin
      · exact Or.inl ((transportState_isRelatorMove_iff ψ.toEquiv hψ1 st s).mpr hrel)
      · by_cases hrel : st.IsRelatorMove s
        · exact Or.inl ((transportState_isRelatorMove_iff ψ.toEquiv hψ1 st s).mpr hrel)
        · right
          rw [← transportState_step ψ.toEquiv hψ1 st s]
          have hlt : (st.step s).fuel < k := hn ▸ RelatorState.fuel_step_lt hst hrel
          have hno' : (st.step s).IsNoRepeat :=
            RelatorState.isNoRepeat_step_iff.mpr ⟨hrel, hst⟩
          have hstep := ih _ hlt (st.step s) (isValidPlay_step hval hs_leg) hno' rfl
          exact fun h ↦ hnotwin (hstep.mpr h)
    · rintro ⟨t, ht_leg, ht_win⟩
      obtain ⟨hs_leg, hback⟩ := transport_legal_bwd hT1 ψ hψ1 hval ht_leg
      set s := st.word⁻¹ * ψ.symm (ψ st.word * t)
      have hback' : (ψ.toEquiv st.word)⁻¹ * ψ.toEquiv (st.word * s) = t := hback
      refine ⟨s, hs_leg, ?_⟩
      rcases ht_win with hrelT | hnotwinT
      · left
        rw [← transportState_isRelatorMove_iff ψ.toEquiv hψ1 st s, hback']
        exact hrelT
      · by_cases hrel : st.IsRelatorMove s
        · exact Or.inl hrel
        · right
          have hlt : (st.step s).fuel < k := hn ▸ RelatorState.fuel_step_lt hst hrel
          have hno' : (st.step s).IsNoRepeat :=
            RelatorState.isNoRepeat_step_iff.mpr ⟨hrel, hst⟩
          have hiff := ih _ hlt (st.step s) (isValidPlay_step hval hs_leg) hno' rfl
          rw [transportState_step ψ.toEquiv hψ1 st s, hback'] at hiff
          exact fun h ↦ hnotwinT (hiff.mp h)

private lemma currentWinsRAV_transport_iff {G H : Type*} [Group G] [Group H]
    [Finite G] [Finite H] {S : Set G} {T : Set H} (hS1 : (1 : G) ∉ S) (hT1 : (1 : H) ∉ T)
    (ψ : SimpleGraph.Iso (SimpleGraph.mulCayley S) (SimpleGraph.mulCayley T)) (hψ1 : ψ 1 = 1)
    (st : RelatorState G) (hval : IsValidPlay S st) (hst : st.IsNoRepeat) :
    currentWinsRAV S st ↔ currentWinsRAV T (transportState ψ.toEquiv st) := by
  induction hn : st.fuel using Nat.strong_induction_on generalizing st with
  | ind k ih =>
    have hnoT : (transportState ψ.toEquiv st).IsNoRepeat :=
      (transportState_isNoRepeat_iff ψ.toEquiv hψ1 st).mpr hst
    rw [currentWinsRAV_iff hst, currentWinsRAV_iff hnoT]
    constructor
    · rintro ⟨s, hs_leg, hnotrel, hnotwin⟩
      refine ⟨(ψ.toEquiv st.word)⁻¹ * ψ.toEquiv (st.word * s),
        transport_legal_fwd hS1 ψ hψ1 hval hs_leg,
        fun h ↦ hnotrel ((transportState_isRelatorMove_iff ψ.toEquiv hψ1 st s).mp h), ?_⟩
      rw [← transportState_step ψ.toEquiv hψ1 st s]
      have hlt : (st.step s).fuel < k := hn ▸ RelatorState.fuel_step_lt hst hnotrel
      have hno' : (st.step s).IsNoRepeat :=
        RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hst⟩
      have hstep := ih _ hlt (st.step s) (isValidPlay_step hval hs_leg) hno' rfl
      exact fun h ↦ hnotwin (hstep.mpr h)
    · rintro ⟨t, ht_leg, hnotrelT, hnotwinT⟩
      obtain ⟨hs_leg, hback⟩ := transport_legal_bwd hT1 ψ hψ1 hval ht_leg
      set s := st.word⁻¹ * ψ.symm (ψ st.word * t)
      have hback' : (ψ.toEquiv st.word)⁻¹ * ψ.toEquiv (st.word * s) = t := hback
      have hnotrel : ¬ st.IsRelatorMove s := by
        intro h
        exact hnotrelT (hback' ▸ (transportState_isRelatorMove_iff ψ.toEquiv hψ1 st s).mpr h)
      refine ⟨s, hs_leg, hnotrel, ?_⟩
      have hlt : (st.step s).fuel < k := hn ▸ RelatorState.fuel_step_lt hst hnotrel
      have hno' : (st.step s).IsNoRepeat :=
        RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hst⟩
      have hiff := ih _ hlt (st.step s) (isValidPlay_step hval hs_leg) hno' rfl
      rw [transportState_step ψ.toEquiv hψ1 st s, hback'] at hiff
      exact fun h ↦ hnotwinT (hiff.mp h)

private def shiftIso {G H : Type*} [Group G] [Group H] {S : Set G} {T : Set H}
    (φ : SimpleGraph.Iso (SimpleGraph.mulCayley S) (SimpleGraph.mulCayley T)) :
    SimpleGraph.Iso (SimpleGraph.mulCayley S) (SimpleGraph.mulCayley T) where
  toEquiv := φ.toEquiv.trans (Equiv.mulLeft (φ 1)⁻¹)
  map_rel_iff' := by
    intro a b
    simp [SimpleGraph.mulCayley_adj_mul_iff_right, φ.map_rel_iff]

/-- Theorem 2.7: if the undirected Cayley graphs `mulCayley S` and
`mulCayley T` are isomorphic (with `1 ∉ S` and `1 ∉ T`), then `player` has a winning strategy in
`REL(G, S)` iff `player` has a winning strategy in `REL(H, T)`. -/
theorem hasWinningStrategyREL_iff_of_mulCayleyIso {G H : Type*} [Group G] [Group H]
    [Finite G] [Finite H] {S : Set G} {T : Set H} (hS1 : (1 : G) ∉ S) (hT1 : (1 : H) ∉ T)
    (φ : SimpleGraph.Iso (SimpleGraph.mulCayley S) (SimpleGraph.mulCayley T)) (player : Fin 2) :
    HasWinningStrategyREL S player ↔ HasWinningStrategyREL T player := by
  let ψ := shiftIso φ
  have hψ1 : ψ 1 = 1 := by simp [ψ, shiftIso]
  have hiff : currentWinsREL S (initialState G) ↔ currentWinsREL T (initialState H) := by
    simpa [transportState, initialState] using
      currentWinsREL_transport_iff hS1 hT1 ψ hψ1 (initialState G)
        (by simp [IsValidPlay, initialState]) RelatorState.isNoRepeat_initial
  fin_cases player <;> dsimp
  · rw [hasWinningStrategyREL_p1_iff, hasWinningStrategyREL_p1_iff, hiff]
  · rw [hasWinningStrategyREL_p2_iff, hasWinningStrategyREL_p2_iff, hiff]

/-- Theorem 2.7 for `RAV`: if `mulCayley S ≃g mulCayley T` (with
`1 ∉ S` and `1 ∉ T`), then `player` has a winning strategy in `RAV(G, S)` iff `player` has a
winning strategy in `RAV(H, T)`. -/
theorem hasWinningStrategyRAV_iff_of_mulCayleyIso {G H : Type*} [Group G] [Group H]
    [Finite G] [Finite H] {S : Set G} {T : Set H} (hS1 : (1 : G) ∉ S) (hT1 : (1 : H) ∉ T)
    (φ : SimpleGraph.Iso (SimpleGraph.mulCayley S) (SimpleGraph.mulCayley T)) (player : Fin 2) :
    HasWinningStrategyRAV S player ↔ HasWinningStrategyRAV T player := by
  let ψ := shiftIso φ
  have hψ1 : ψ 1 = 1 := by simp [ψ, shiftIso]
  have hiff : currentWinsRAV S (initialState G) ↔ currentWinsRAV T (initialState H) := by
    simpa [transportState, initialState] using
      currentWinsRAV_transport_iff hS1 hT1 ψ hψ1 (initialState G)
        (by simp [IsValidPlay, initialState]) RelatorState.isNoRepeat_initial
  fin_cases player <;> dsimp
  · rw [hasWinningStrategyRAV_p1_iff, hasWinningStrategyRAV_p1_iff, hiff]
  · rw [hasWinningStrategyRAV_p2_iff, hasWinningStrategyRAV_p2_iff, hiff]

end CayleyIso

/-! ### 4. $n$-Player Relator Achievement Game (`REL_n`) -/

section MultiPlayer

/-- Preference rank (`0` is 1st place / best, `n - 1` is last place / worst) assigned by player `p`
to an outcome in which player `w` completes a relator. -/
def playerRank {n : ℕ} (p w : Fin n) : ℕ :=
  (p.val + n - w.val) % n

lemma playerRank_lt {n : ℕ} [NeZero n] (p w : Fin n) : playerRank p w < n :=
  Nat.mod_lt _ (NeZero.pos n)

@[simp]
lemma playerRank_self {n : ℕ} (p : Fin n) : playerRank p p = 0 := by
  simp [playerRank]

lemma playerRank_inj {n : ℕ} (p : Fin n) : Function.Injective (playerRank p) := by
  intro w₁ w₂ h
  simp only [playerRank] at h
  ext
  by_cases h₁ : w₁.val ≤ p.val <;> by_cases h₂ : w₂.val ≤ p.val
  · have hm₁ : (p.val + n - w₁.val) % n = p.val - w₁.val := by
      rw [show p.val + n - w₁.val = (p.val - w₁.val) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hm₂ : (p.val + n - w₂.val) % n = p.val - w₂.val := by
      rw [show p.val + n - w₂.val = (p.val - w₂.val) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    omega
  · have hm₁ : (p.val + n - w₁.val) % n = p.val - w₁.val := by
      rw [show p.val + n - w₁.val = (p.val - w₁.val) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hm₂ : (p.val + n - w₂.val) % n = p.val + n - w₂.val :=
      Nat.mod_eq_of_lt (by omega)
    omega
  · have hm₁ : (p.val + n - w₁.val) % n = p.val + n - w₁.val :=
      Nat.mod_eq_of_lt (by omega)
    have hm₂ : (p.val + n - w₂.val) % n = p.val - w₂.val := by
      rw [show p.val + n - w₂.val = (p.val - w₂.val) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    omega
  · have hm₁ : (p.val + n - w₁.val) % n = p.val + n - w₁.val :=
      Nat.mod_eq_of_lt (by omega)
    have hm₂ : (p.val + n - w₂.val) % n = p.val + n - w₂.val :=
      Nat.mod_eq_of_lt (by omega)
    omega

/-- Given a nonempty predicate `cand` on winning players `Fin n`, select the unique winning player
minimizing `playerRank p`. -/
noncomputable def bestOutcomeFor {n : ℕ} [NeZero n] (p : Fin n) (cand : Fin n → Prop) : Fin n := by
  classical
  exact if h : ∃ r : ℕ, ∃ w : Fin n, cand w ∧ playerRank p w = r then
    Classical.choose (Nat.find_spec h)
  else 0

lemma bestOutcomeFor_spec {n : ℕ} [NeZero n] (p : Fin n) {cand : Fin n → Prop}
    (hne : ∃ w : Fin n, cand w) :
    cand (bestOutcomeFor p cand) ∧
      ∀ w' : Fin n, cand w' → playerRank p (bestOutcomeFor p cand) ≤ playerRank p w' := by
  classical
  have hex : ∃ r : ℕ, ∃ w : Fin n, cand w ∧ playerRank p w = r := by
    obtain ⟨w, hw⟩ := hne
    exact ⟨playerRank p w, w, hw, rfl⟩
  have hdef : bestOutcomeFor p cand = Classical.choose (Nat.find_spec hex) := by
    rw [bestOutcomeFor]
    split_ifs
    rfl
  rw [hdef]
  have hspec := Classical.choose_spec (Nat.find_spec hex)
  refine ⟨hspec.1, fun w' hw' ↦ ?_⟩
  rw [hspec.2]
  exact Nat.find_min' hex ⟨w', hw', rfl⟩

lemma bestOutcomeFor_eq_iff {n : ℕ} [NeZero n] (p : Fin n) {cand : Fin n → Prop}
    (hne : ∃ w : Fin n, cand w) (w₀ : Fin n) :
    bestOutcomeFor p cand = w₀ ↔
      cand w₀ ∧ ∀ w' : Fin n, cand w' → playerRank p w₀ ≤ playerRank p w' := by
  constructor
  · rintro rfl
    exact bestOutcomeFor_spec p hne
  · rintro ⟨hw₀, hmin⟩
    obtain ⟨hcand, hopt⟩ := bestOutcomeFor_spec p hne
    have hle₁ := hopt w₀ hw₀
    have hle₂ := hmin _ hcand
    exact playerRank_inj p (le_antisymm hle₁ hle₂)

/-- Preference-optimal backward-induction winner `relOutcome S n st : Fin n` for `REL_n(G, S)`
starting from `st`. -/
noncomputable def relOutcome {G : Type*} [Group G] [Finite G] (S : Set G) (n : ℕ) [NeZero n]
    (st : RelatorState G) : Fin n :=
  have _ : Decidable st.IsNoRepeat := Classical.propDecidable _
  if h : st.IsNoRepeat then
    let p : Fin n := ⟨st.turn % n, Nat.mod_lt _ (NeZero.pos n)⟩
    let cand : Fin n → Prop := fun w ↦
      ∃ s : G, st.IsLegalMove S s ∧
        ((st.IsRelatorMove s ∧ w = p) ∨
          ∃ _ : ¬ st.IsRelatorMove s, relOutcome S n (st.step s) = w)
    have _ : Decidable (∃ w, cand w) := Classical.propDecidable _
    if ∃ w, cand w then bestOutcomeFor p cand
    else ⟨(p.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩
  else 0
termination_by st.fuel
decreasing_by exact RelatorState.fuel_step_lt h ‹_›

private lemma relOutcome_eq_best {G : Type*} [Group G] [Finite G] (S : Set G) (n : ℕ) [NeZero n]
    {st : RelatorState G} (hst : st.IsNoRepeat) (hleg : ∃ s : G, st.IsLegalMove S s) :
    relOutcome S n st =
      bestOutcomeFor ⟨st.turn % n, Nat.mod_lt _ (NeZero.pos n)⟩ (fun w ↦
        ∃ s : G, st.IsLegalMove S s ∧
          ((st.IsRelatorMove s ∧ w = ⟨st.turn % n, Nat.mod_lt _ (NeZero.pos n)⟩) ∨
            (¬ st.IsRelatorMove s ∧ relOutcome S n (st.step s) = w))) := by
  classical
  have hex : ∃ w : Fin n, ∃ s : G, st.IsLegalMove S s ∧
      ((st.IsRelatorMove s ∧ w = ⟨st.turn % n, Nat.mod_lt _ (NeZero.pos n)⟩) ∨
        ∃ _ : ¬ st.IsRelatorMove s, relOutcome S n (st.step s) = w) := by
    obtain ⟨s, hs⟩ := hleg
    by_cases hrel : st.IsRelatorMove s
    · exact ⟨⟨st.turn % n, Nat.mod_lt _ (NeZero.pos n)⟩, s, hs, Or.inl ⟨hrel, rfl⟩⟩
    · exact ⟨relOutcome S n (st.step s), s, hs, Or.inr ⟨hrel, rfl⟩⟩
  rw [relOutcome]
  simp only [hst, ↓reduceDIte]
  split_ifs with h
  · congr 1
    ext w
    simp
  · exact absurd hex h

/-- If the player to move in `REL_n(G, S)` has a legal relator move at `st`, then that player
wins under preference-optimal play from `st`. -/
theorem relOutcome_eq_turn_of_exists_relatorMove {G : Type*} [Group G] [Finite G]
    {S : Set G} {n : ℕ} [NeZero n] {st : RelatorState G} (hst : st.IsNoRepeat)
    (hwin : ∃ s : G, st.IsLegalMove S s ∧ st.IsRelatorMove s) :
    relOutcome S n st = ⟨st.turn % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
  obtain ⟨s, hs, hrel⟩ := hwin
  rw [relOutcome_eq_best S n hst ⟨s, hs⟩]
  have hp : ∃ s : G, st.IsLegalMove S s ∧
      ((st.IsRelatorMove s ∧
          (⟨st.turn % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) =
            ⟨st.turn % n, Nat.mod_lt _ (NeZero.pos n)⟩) ∨
        (¬ st.IsRelatorMove s ∧
          relOutcome S n (st.step s) = ⟨st.turn % n, Nat.mod_lt _ (NeZero.pos n)⟩)) :=
    ⟨s, hs, Or.inl ⟨hrel, rfl⟩⟩
  rw [bestOutcomeFor_eq_iff _ ⟨_, hp⟩]
  refine ⟨hp, fun w' _ ↦ ?_⟩
  simp

/-- From a valid position `st` with legal moves, if every legal move leads either to an outcome
preferred weakly less than `w₀` by the player to move (or to a relator move when `w₀ = p`),
and some legal move achieves `w₀`, then `relOutcome S n st = w₀`. -/
theorem relOutcome_eq_of_optimal {G : Type*} [Group G] [Finite G]
    {S : Set G} {n : ℕ} [NeZero n] {st : RelatorState G} (hst : st.IsNoRepeat)
    (hleg : ∃ s : G, st.IsLegalMove S s) {w₀ : Fin n}
    (hach : ∃ s : G, st.IsLegalMove S s ∧
      ((st.IsRelatorMove s ∧ w₀ = ⟨st.turn % n, Nat.mod_lt _ (NeZero.pos n)⟩) ∨
        (¬ st.IsRelatorMove s ∧ relOutcome S n (st.step s) = w₀)))
    (hmin : ∀ s : G, st.IsLegalMove S s →
      (st.IsRelatorMove s →
        playerRank ⟨st.turn % n, Nat.mod_lt _ (NeZero.pos n)⟩ w₀ ≤
          playerRank ⟨st.turn % n, Nat.mod_lt _ (NeZero.pos n)⟩
            ⟨st.turn % n, Nat.mod_lt _ (NeZero.pos n)⟩) ∧
      (¬ st.IsRelatorMove s →
        playerRank ⟨st.turn % n, Nat.mod_lt _ (NeZero.pos n)⟩ w₀ ≤
          playerRank ⟨st.turn % n, Nat.mod_lt _ (NeZero.pos n)⟩ (relOutcome S n (st.step s)))) :
    relOutcome S n st = w₀ := by
  rw [relOutcome_eq_best S n hst hleg, bestOutcomeFor_eq_iff _ ⟨w₀, hach⟩]
  refine ⟨hach, ?_⟩
  rintro w' ⟨s, hs, ⟨hrel, rfl⟩ | ⟨hnotrel, rfl⟩⟩
  · exact (hmin s hs).1 hrel
  · exact (hmin s hs).2 hnotrel

/-- If `st` is `IsNoRepeat` and has at least one legal move, then some legal move achieves
`relOutcome S n st`, and every non-relator legal move has `playerRank p (relOutcome S n st) ≤
playerRank p (relOutcome S n (st.step s))`. -/
theorem relOutcome_step_le {G : Type*} [Group G] [Finite G]
    {S : Set G} {n : ℕ} [NeZero n] {st : RelatorState G} (hst : st.IsNoRepeat)
    {s : G} (hs : st.IsLegalMove S s) (hnotrel : ¬ st.IsRelatorMove s) :
    playerRank ⟨st.turn % n, Nat.mod_lt _ (NeZero.pos n)⟩ (relOutcome S n st) ≤
      playerRank ⟨st.turn % n, Nat.mod_lt _ (NeZero.pos n)⟩ (relOutcome S n (st.step s)) := by
  rw [relOutcome_eq_best S n hst ⟨s, hs⟩]
  let cand : Fin n → Prop := fun w ↦ ∃ s' : G, st.IsLegalMove S s' ∧
    ((st.IsRelatorMove s' ∧ w = ⟨st.turn % n, Nat.mod_lt _ (NeZero.pos n)⟩) ∨
      (¬ st.IsRelatorMove s' ∧ relOutcome S n (st.step s') = w))
  have hmem : cand (relOutcome S n (st.step s)) := ⟨s, hs, Or.inr ⟨hnotrel, rfl⟩⟩
  have hspec := bestOutcomeFor_spec ⟨st.turn % n, Nat.mod_lt _ (NeZero.pos n)⟩
    (cand := cand) ⟨_, hmem⟩
  exact hspec.2 _ hmem

/-- `IsWinningStrategyRELN S n player σ st` holds if `σ` forces an unconditional win for
`player : Fin n` in `REL_n(G, S)` regardless of how all other `n - 1` players play. -/
def IsWinningStrategyRELN {G : Type*} [Group G] [Finite G] (S : Set G) (n : ℕ)
    (player : Fin n) (σ : RelatorStrategy G) (st : RelatorState G) : Prop :=
  ∃ _h : st.IsNoRepeat,
    if st.turn % n = player.val then
      st.IsLegalMove S (σ st) ∧
        (st.IsRelatorMove (σ st) ∨
          ∃ _ : ¬ st.IsRelatorMove (σ st),
            IsWinningStrategyRELN S n player σ (st.step (σ st)))
    else
      ∀ s : G, st.IsLegalMove S s →
        ¬ st.IsRelatorMove s ∧
          ∃ _ : ¬ st.IsRelatorMove s, IsWinningStrategyRELN S n player σ (st.step s)
termination_by st.fuel
decreasing_by all_goals exact RelatorState.fuel_step_lt ‹_› ‹_›

theorem isWinningStrategyRELN_iff {G : Type*} [Group G] [Finite G] {S : Set G} {n : ℕ}
    {player : Fin n} {σ : RelatorStrategy G} {st : RelatorState G} (hst : st.IsNoRepeat) :
    IsWinningStrategyRELN S n player σ st ↔
      if st.turn % n = player.val then
        st.IsLegalMove S (σ st) ∧
          (st.IsRelatorMove (σ st) ∨ IsWinningStrategyRELN S n player σ (st.step (σ st)))
      else
        ∀ s : G, st.IsLegalMove S s →
          ¬ st.IsRelatorMove s ∧ IsWinningStrategyRELN S n player σ (st.step s) := by
  rw [IsWinningStrategyRELN]
  constructor
  · rintro ⟨_, h⟩
    split_ifs at h ⊢
    · refine ⟨h.1, h.2.imp_right fun ⟨_, hnext⟩ ↦ hnext⟩
    · intro s hs
      exact ⟨(h s hs).1, (h s hs).2.2⟩
  · intro h
    refine ⟨hst, ?_⟩
    split_ifs at h ⊢
    · refine ⟨h.1, ?_⟩
      by_cases hrel : st.IsRelatorMove (σ st)
      · exact Or.inl hrel
      · exact Or.inr ⟨hrel, h.2.resolve_left hrel⟩
    · intro s hs
      have hnot : ¬ st.IsRelatorMove s := (h s hs).1
      exact ⟨hnot, hnot, (h s hs).2⟩

/-- `HasPureWinningStrategyRELN S n player` holds if `player : Fin n` has an unconditional
winning strategy in `REL_n(G, S)` against all other players. -/
def HasPureWinningStrategyRELN {G : Type*} [Group G] [Finite G] (S : Set G) (n : ℕ)
    (player : Fin n) : Prop :=
  ∃ σ : RelatorStrategy G, IsWinningStrategyRELN S n player σ (initialState G)

/-- Any pure winning strategy for `player` in `REL_n(G, S)` guarantees `relOutcome = player`
whenever every position has a legal move. -/
theorem relOutcome_eq_of_hasPureWinningStrategyRELN {G : Type*} [Group G] [Finite G]
    {S : Set G} {n : ℕ} [NeZero n] {player : Fin n}
    (hleg : ∀ st : RelatorState G, ∃ s : G, st.IsLegalMove S s)
    (hpure : HasPureWinningStrategyRELN S n player) :
    relOutcome S n (initialState G) = player := by
  obtain ⟨σ, hσ⟩ := hpure
  have hmain : ∀ st : RelatorState G,
      IsWinningStrategyRELN S n player σ st → relOutcome S n st = player := by
    intro st hwin
    induction hn : st.fuel using Nat.strong_induction_on generalizing st with
    | ind k ih =>
      have hst : st.IsNoRepeat := by
        rw [IsWinningStrategyRELN] at hwin
        exact hwin.1
      rw [isWinningStrategyRELN_iff hst] at hwin
      split_ifs at hwin with hturn
      · have hp : (⟨st.turn % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = player := by
          ext; exact hturn
        obtain ⟨hs_leg, hs_win⟩ := hwin
        rcases hs_win with hrel | hnext
        · rw [relOutcome_eq_turn_of_exists_relatorMove hst ⟨σ st, hs_leg, hrel⟩, hp]
        · by_cases hrel : st.IsRelatorMove (σ st)
          · rw [relOutcome_eq_turn_of_exists_relatorMove hst ⟨σ st, hs_leg, hrel⟩, hp]
          · have hlt : (st.step (σ st)).fuel < k := hn ▸ RelatorState.fuel_step_lt hst hrel
            have hstep := ih _ hlt (st.step (σ st)) hnext rfl
            have hle := relOutcome_step_le (n := n) hst hs_leg hrel
            rw [hp, hstep, playerRank_self] at hle
            exact playerRank_inj player (by simpa using hle)
      · have hzero : ∀ s : G, st.IsLegalMove S s →
            ¬ st.IsRelatorMove s ∧ relOutcome S n (st.step s) = player := by
          intro s hs_leg
          obtain ⟨hnotrel, hnext⟩ := hwin s hs_leg
          have hlt : (st.step s).fuel < k := hn ▸ RelatorState.fuel_step_lt hst hnotrel
          exact ⟨hnotrel, ih _ hlt (st.step s) hnext rfl⟩
        obtain ⟨s₀, hs₀⟩ := hleg st
        refine relOutcome_eq_of_optimal hst ⟨s₀, hs₀⟩
          ⟨s₀, hs₀, Or.inr (hzero s₀ hs₀)⟩ (fun s hs ↦ ?_)
        refine ⟨fun hrel ↦ False.elim ((hzero s hs).1 hrel), fun _ ↦ ?_⟩
        rw [(hzero s hs).2]
  exact hmain (initialState G) hσ

end MultiPlayer

end Papers.arxiv_2011_08915
