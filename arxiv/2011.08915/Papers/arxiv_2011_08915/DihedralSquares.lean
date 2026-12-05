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

public import Papers.arxiv_2011_08915.DihedralCoxeter

/-!
# Square Decomposition and Three-Forward Lemma on Dihedral Groups

Formalizes the square decomposition of the Cayley graph `(DihedralGroup n, {r, s})`, the
entering-a-square predicate, the inductive ladder invariant `LadderInv`, and the "three forward,
one over" lemma (`three_forward_one_over_sr`, `three_forward_one_over_r`) from Section 3 of
Zachary Gates and Robert Kelvey, *Relator Games on Groups* (`arXiv:2011.08915v2`).

## Main declarations

* `Papers.arxiv_2011_08915.squareVertices`, `Papers.arxiv_2011_08915.squareEdges`,
  `Papers.arxiv_2011_08915.traversedEdges`, `Papers.arxiv_2011_08915.entersSquare`,
  `Papers.arxiv_2011_08915.CanForceREL`, `Papers.arxiv_2011_08915.LadderInv`:
  square decomposition, forcing relation, and ladder invariant for $\mathrm{REL}(D_n, \{r, s\})$.
* `Papers.arxiv_2011_08915.three_forward_one_over_sr`,
  `Papers.arxiv_2011_08915.three_forward_one_over_r`: the "three forward, one over" lemma.

## Source correspondence

* Remark 3.3, Definition 3.6, Lemma 3.7 (`RelatorGames.tex:283-285, 359-381`).

## Implementation notes

See `README.md` (`## Formalization Notes`, entry 2) and `Papers.arxiv_2011_08915.Errata`:
`three_forward_one_over_sr` and `three_forward_one_over_r` include the entry-generator
(`hlast`) and Square `n` boundary-edge (`hk_edge`) conditions required for Lemma 3.7
(`RelatorGames.tex:366-373`).
-/

@[expose] public section

namespace Papers.arxiv_2011_08915

/-! ### 3. Square Decomposition, Entering a Square, and the Three-Forward Lemma -/

section Squares

/-- Vertices `{r (i - 1), sr (-(i - 1)), r i, sr (-i)}` of Square `i` in `DihedralGroup n`
(Remark 3.3). -/
def squareVertices (n i : ℕ) : Set (DihedralGroup n) :=
  {DihedralGroup.r ((i - 1 : ℕ) : ZMod n), DihedralGroup.sr (-((i - 1 : ℕ) : ZMod n)),
   DihedralGroup.r (i : ZMod n), DihedralGroup.sr (-(i : ZMod n))}

lemma squareVertices_def (n i : ℕ) :
    squareVertices n i =
      {DihedralGroup.r ((i - 1 : ℕ) : ZMod n), DihedralGroup.sr (-((i - 1 : ℕ) : ZMod n)),
       DihedralGroup.r (i : ZMod n), DihedralGroup.sr (-(i : ZMod n))} := rfl

@[simp, grind =]
lemma mem_squareVertices {n i : ℕ} {g : DihedralGroup n} :
    g ∈ squareVertices n i ↔
      g = DihedralGroup.r ((i - 1 : ℕ) : ZMod n) ∨
        g = DihedralGroup.sr (-((i - 1 : ℕ) : ZMod n)) ∨
        g = DihedralGroup.r (i : ZMod n) ∨
        g = DihedralGroup.sr (-(i : ZMod n)) := Iff.rfl

/-- The four undirected Cayley edges forming Square `i` in `DihedralGroup n` (Remark 3.3). -/
def squareEdges (n i : ℕ) : Set (Sym2 (DihedralGroup n)) :=
  {s(DihedralGroup.r ((i - 1 : ℕ) : ZMod n), DihedralGroup.r (i : ZMod n)),
   s(DihedralGroup.r ((i - 1 : ℕ) : ZMod n), DihedralGroup.sr (-((i - 1 : ℕ) : ZMod n))),
   s(DihedralGroup.r (i : ZMod n), DihedralGroup.sr (-(i : ZMod n))),
   s(DihedralGroup.sr (-((i - 1 : ℕ) : ZMod n)), DihedralGroup.sr (-(i : ZMod n)))}

lemma squareEdges_def (n i : ℕ) :
    squareEdges n i =
      {s(DihedralGroup.r ((i - 1 : ℕ) : ZMod n), DihedralGroup.r (i : ZMod n)),
       s(DihedralGroup.r ((i - 1 : ℕ) : ZMod n), DihedralGroup.sr (-((i - 1 : ℕ) : ZMod n))),
       s(DihedralGroup.r (i : ZMod n), DihedralGroup.sr (-(i : ZMod n))),
       s(DihedralGroup.sr (-((i - 1 : ℕ) : ZMod n)), DihedralGroup.sr (-(i : ZMod n)))} := rfl

@[simp, grind =]
lemma mem_squareEdges {n i : ℕ} {e : Sym2 (DihedralGroup n)} :
    e ∈ squareEdges n i ↔
      e = s(DihedralGroup.r ((i - 1 : ℕ) : ZMod n), DihedralGroup.r (i : ZMod n)) ∨
        e = s(DihedralGroup.r ((i - 1 : ℕ) : ZMod n),
          DihedralGroup.sr (-((i - 1 : ℕ) : ZMod n))) ∨
        e = s(DihedralGroup.r (i : ZMod n), DihedralGroup.sr (-(i : ZMod n))) ∨
        e = s(DihedralGroup.sr (-((i - 1 : ℕ) : ZMod n)),
          DihedralGroup.sr (-(i : ZMod n))) := Iff.rfl

/-- The list of undirected Cayley edges traversed so far along `st`, most recent first. -/
def traversedEdges {G : Type*} [Group G] : RelatorState G → List (Sym2 G)
  | ⟨[]⟩ => []
  | ⟨s :: ms⟩ =>
      s((⟨ms⟩ : RelatorState G).word, (⟨ms⟩ : RelatorState G).word * s) ::
        traversedEdges ⟨ms⟩

lemma traversedEdges_def {G : Type*} [Group G] (st : RelatorState G) :
    traversedEdges st = match st with
      | ⟨[]⟩ => []
      | ⟨s :: ms⟩ =>
          s((⟨ms⟩ : RelatorState G).word, (⟨ms⟩ : RelatorState G).word * s) ::
            traversedEdges ⟨ms⟩ := by
  rcases st with ⟨_ | ⟨s, ms⟩⟩ <;> simp [traversedEdges]

@[simp, grind =]
lemma traversedEdges_mk_nil (G : Type*) [Group G] :
    traversedEdges (⟨[]⟩ : RelatorState G) = [] := by
  simp [traversedEdges]

@[simp, grind =]
lemma traversedEdges_initial (G : Type*) [Group G] :
    traversedEdges (initialState G) = [] := by
  rw [initialState_def]
  exact traversedEdges_mk_nil G

@[simp, grind =]
lemma traversedEdges_mk_cons {G : Type*} [Group G] (s : G) (ms : List G) :
    traversedEdges (⟨s :: ms⟩ : RelatorState G) =
      s((⟨ms⟩ : RelatorState G).word, (⟨ms⟩ : RelatorState G).word * s) ::
        traversedEdges (⟨ms⟩ : RelatorState G) := by
  simp [traversedEdges]

@[simp, grind =]
lemma traversedEdges_step {G : Type*} [Group G] (st : RelatorState G) (s : G) :
    traversedEdges (st.step s) = s(st.word, st.word * s) :: traversedEdges st := by
  rcases st with ⟨ms⟩
  change traversedEdges ⟨s :: ms⟩ = _
  exact traversedEdges_mk_cons s ms

/-- Definition 3.6: the move creating `st` enters Square `i` at
vertex `g` if `st` extends a legal move from `prev` to `st.word = g ∈ squareVertices n i` and
no edge of Square `i` was traversed prior to that move. -/
def entersSquare (n i : ℕ) (g : DihedralGroup n)
    (st : RelatorState (DihedralGroup n)) : Prop :=
  ∃ prev s, st = prev.step s ∧ prev.IsLegalMove (dihedralGenSet n) s ∧
    st.word = g ∧ g ∈ squareVertices n i ∧
    ∀ e ∈ traversedEdges prev, e ∉ squareEdges n i

lemma entersSquare_def (n i : ℕ) (g : DihedralGroup n)
    (st : RelatorState (DihedralGroup n)) :
    entersSquare n i g st =
      (∃ prev s, st = prev.step s ∧ prev.IsLegalMove (dihedralGenSet n) s ∧
        st.word = g ∧ g ∈ squareVertices n i ∧
        ∀ e ∈ traversedEdges prev, e ∉ squareEdges n i) := rfl

/-- In `REL(G, S)` from valid state `st`, `player` can force either an immediate relator win
or a state satisfying `Goal`. -/
def CanForceREL {G : Type*} [Group G] [Finite G] (S : Set G) (player : Fin 2)
    (Goal : RelatorState G → Prop) (st : RelatorState G) : Prop :=
  ∃ _hno : st.IsNoRepeat,
    Goal st ∨
      if st.turn % 2 = player.val then
        ∃ s : G, st.IsLegalMove S s ∧
          (st.IsRelatorMove s ∨
            ∃ _hnot : ¬ st.IsRelatorMove s, CanForceREL S player Goal (st.step s))
      else
        ∀ s : G, st.IsLegalMove S s →
          ¬ st.IsRelatorMove s ∧
            ∃ _hnot : ¬ st.IsRelatorMove s, CanForceREL S player Goal (st.step s)
termination_by st.fuel
decreasing_by all_goals exact RelatorState.fuel_step_lt ‹st.IsNoRepeat› ‹¬ st.IsRelatorMove _›

theorem canForceREL_iff {G : Type*} [Group G] [Finite G] {S : Set G} {player : Fin 2}
    {Goal : RelatorState G → Prop} {st : RelatorState G} (hst : st.IsNoRepeat) :
    CanForceREL S player Goal st ↔
      Goal st ∨
        if st.turn % 2 = player.val then
          ∃ s : G, st.IsLegalMove S s ∧
            (st.IsRelatorMove s ∨ CanForceREL S player Goal (st.step s))
        else
          ∀ s : G, st.IsLegalMove S s →
            ¬ st.IsRelatorMove s ∧ CanForceREL S player Goal (st.step s) := by
  rw [CanForceREL]
  constructor
  · rintro ⟨_, hg | h⟩
    · exact Or.inl hg
    · right
      split_ifs at h ⊢
      · rcases h with ⟨s, hs, hrel | ⟨_, hnext⟩⟩
        · exact ⟨s, hs, Or.inl hrel⟩
        · exact ⟨s, hs, Or.inr hnext⟩
      · exact fun s hs ↦ ⟨(h s hs).1, (h s hs).2.2⟩
  · intro h
    refine ⟨hst, ?_⟩
    rcases h with hg | h
    · exact Or.inl hg
    · right
      split_ifs at h ⊢
      · rcases h with ⟨s, hs, hwin⟩
        by_cases hrel : st.IsRelatorMove s
        · exact ⟨s, hs, Or.inl hrel⟩
        · exact ⟨s, hs, Or.inr ⟨hrel, hwin.resolve_left hrel⟩⟩
      · exact fun s hs ↦ ⟨(h s hs).1, (h s hs).1, (h s hs).2⟩

lemma canForceREL_here {G : Type*} [Group G] [Finite G] {S : Set G} {player : Fin 2}
    {Goal : RelatorState G → Prop} {st : RelatorState G}
    (hst : st.IsNoRepeat) (hgoal : Goal st) :
    CanForceREL S player Goal st :=
  (canForceREL_iff hst).mpr (Or.inl hgoal)

lemma canForceREL_step_player {G : Type*} [Group G] [Finite G] {S : Set G}
    {player : Fin 2} {Goal : RelatorState G → Prop} {st : RelatorState G}
    (hst : st.IsNoRepeat) (hturn : st.turn % 2 = player.val)
    {s : G} (hs : st.IsLegalMove S s)
    (hwin : st.IsRelatorMove s ∨ CanForceREL S player Goal (st.step s)) :
    CanForceREL S player Goal st := by
  rw [canForceREL_iff hst]; right
  split_ifs
  exact ⟨s, hs, hwin⟩

lemma canForceREL_step_opp {G : Type*} [Group G] [Finite G] {S : Set G}
    {player : Fin 2} {Goal : RelatorState G → Prop} {st : RelatorState G}
    (hst : st.IsNoRepeat) (hturn : st.turn % 2 ≠ player.val)
    (hwin : ∀ s : G, st.IsLegalMove S s →
      ¬ st.IsRelatorMove s ∧ CanForceREL S player Goal (st.step s)) :
    CanForceREL S player Goal st := by
  rw [canForceREL_iff hst]; right
  split_ifs with h
  · exact absurd h hturn
  · exact hwin

lemma canForceREL_trans {G : Type*} [Group G] [Finite G] {S : Set G} {player : Fin 2}
    {Goal₁ Goal₂ : RelatorState G → Prop} {st : RelatorState G}
    (h₁ : CanForceREL S player Goal₁ st)
    (h₂ : ∀ st', Goal₁ st' → CanForceREL S player Goal₂ st') :
    CanForceREL S player Goal₂ st := by
  induction hn : st.fuel using Nat.strong_induction_on generalizing st with
  | ind k ih =>
    have hst : st.IsNoRepeat := by rw [CanForceREL] at h₁; exact h₁.1
    rw [canForceREL_iff hst] at h₁
    rcases h₁ with hg | hplay
    · exact h₂ st hg
    · rw [canForceREL_iff hst]; right
      split_ifs at hplay ⊢
      · rcases hplay with ⟨s, hs_leg, hrel | hnext⟩
        · exact ⟨s, hs_leg, Or.inl hrel⟩
        · by_cases hrel : st.IsRelatorMove s
          · exact ⟨s, hs_leg, Or.inl hrel⟩
          · exact ⟨s, hs_leg, Or.inr (ih _ (hn ▸ RelatorState.fuel_step_lt hst hrel) hnext rfl)⟩
      · exact fun s hs_leg ↦
          let ⟨hnot, hnext⟩ := hplay s hs_leg
          ⟨hnot, ih _ (hn ▸ RelatorState.fuel_step_lt hst hnot) hnext rfl⟩

lemma canForceREL_of_invariant {G : Type*} [Group G] [Finite G] {S : Set G}
    {player : Fin 2} (Inv : RelatorState G → Prop)
    (hno : ∀ st, Inv st → st.IsNoRepeat)
    (hp : ∀ st, Inv st → st.turn % 2 = player.val →
      ∃ s : G, st.IsLegalMove S s ∧ (st.IsRelatorMove s ∨ Inv (st.step s)))
    (ho : ∀ st, Inv st → st.turn % 2 ≠ player.val →
      ∀ s : G, st.IsLegalMove S s → ¬ st.IsRelatorMove s ∧ Inv (st.step s))
    {st : RelatorState G} (hinv : Inv st) :
    CanForceREL S player (fun _ ↦ False) st := by
  induction hn : st.fuel using Nat.strong_induction_on generalizing st with
  | ind k ih =>
    have hst := hno st hinv
    by_cases hturn : st.turn % 2 = player.val
    · obtain ⟨s, hs_leg, hrel | hnext⟩ := hp st hinv hturn
      · exact canForceREL_step_player hst hturn hs_leg (Or.inl hrel)
      · by_cases hrel : st.IsRelatorMove s
        · exact canForceREL_step_player hst hturn hs_leg (Or.inl hrel)
        · exact canForceREL_step_player hst hturn hs_leg
            (Or.inr (ih _ (hn ▸ RelatorState.fuel_step_lt hst hrel) hnext rfl))
    · refine canForceREL_step_opp hst hturn fun s hs_leg ↦ ?_
      obtain ⟨hnotrel, hnext⟩ := ho st hinv hturn s hs_leg
      exact ⟨hnotrel, ih _ (hn ▸ RelatorState.fuel_step_lt hst hnotrel) hnext rfl⟩

lemma canForceREL_to_currentWinsREL {G : Type*} [Group G] [Finite G] {S : Set G}
    {player : Fin 2} {st : RelatorState G}
    (h : CanForceREL S player (fun _ ↦ False) st) :
    if st.turn % 2 = player.val then currentWinsREL S st else ¬ currentWinsREL S st := by
  induction hn : st.fuel using Nat.strong_induction_on generalizing st with
  | ind k ih =>
    have hst : st.IsNoRepeat := by rw [CanForceREL] at h; exact h.1
    rw [canForceREL_iff hst] at h
    rcases h with hfalse | hplay
    · exact False.elim hfalse
    · split_ifs at hplay ⊢ with hturn
      · rw [currentWinsREL_iff hst]
        rcases hplay with ⟨s, hs_leg, hrel | hnext⟩
        · exact ⟨s, hs_leg, Or.inl hrel⟩
        · by_cases hrel : st.IsRelatorMove s
          · exact ⟨s, hs_leg, Or.inl hrel⟩
          · refine ⟨s, hs_leg, Or.inr ?_⟩
            have ih' := ih _ (hn ▸ RelatorState.fuel_step_lt hst hrel) hnext rfl
            have hne : (st.step s).turn % 2 ≠ player.val := by
              simp only [RelatorState.turn_step]; omega
            split_ifs at ih' with h'
            · exact absurd h' hne
            · exact ih'
      · rw [currentWinsREL_iff hst]
        rintro ⟨s, hs_leg, hwin⟩
        obtain ⟨hnotrel, hnext⟩ := hplay s hs_leg
        have ih' := ih _ (hn ▸ RelatorState.fuel_step_lt hst hnotrel) hnext rfl
        have heq : (st.step s).turn % 2 = player.val := by
          simp only [RelatorState.turn_step]; omega
        split_ifs at ih'
        exact hwin.resolve_left hnotrel ih'

private lemma r_nat_mul_r_one (n m : ℕ) :
    (DihedralGroup.r (m : ZMod n) : DihedralGroup n) * DihedralGroup.r 1 =
      DihedralGroup.r ((m + 1 : ℕ) : ZMod n) := by simp [Nat.cast_add]

private lemma r_nat_mul_r_neg_one {n m : ℕ} (hm : 1 ≤ m) :
    (DihedralGroup.r (m : ZMod n) : DihedralGroup n) * DihedralGroup.r (-1) =
      DihedralGroup.r ((m - 1 : ℕ) : ZMod n) := by
  rw [DihedralGroup.r_mul_r, Nat.cast_sub hm, Nat.cast_one, sub_eq_add_neg]

private lemma sr_neg_nat_mul_r_neg_one (n m : ℕ) :
    (DihedralGroup.sr (-(m : ZMod n)) : DihedralGroup n) * DihedralGroup.r (-1) =
      DihedralGroup.sr (-((m + 1 : ℕ) : ZMod n)) := by
  rw [DihedralGroup.sr_mul_r, Nat.cast_add, Nat.cast_one]; ring_nf

private lemma sr_neg_nat_mul_r_one {n m : ℕ} (hm : 1 ≤ m) :
    (DihedralGroup.sr (-(m : ZMod n)) : DihedralGroup n) * DihedralGroup.r 1 =
      DihedralGroup.sr (-((m - 1 : ℕ) : ZMod n)) := by
  rw [DihedralGroup.sr_mul_r, Nat.cast_sub hm, Nat.cast_one]; ring_nf

private lemma dihedral_legal_of_last_r_one {n : ℕ} (hn : 3 ≤ n)
    {st : RelatorState (DihedralGroup n)} (hlast : st.lastMove = some (DihedralGroup.r 1))
    {s : DihedralGroup n} :
    st.IsLegalMove (dihedralGenSet n) s ↔ s = DihedralGroup.r 1 ∨ s = DihedralGroup.sr 0 := by
  rw [RelatorState.isLegalMove_iff, mem_symmGenSet_dihedralGenSet, hlast]
  constructor
  · rintro ⟨h1 | h2 | h3, hne⟩
    · exact Or.inl h1
    · exact False.elim (hne _ rfl (by simp [h2]))
    · exact Or.inr h3
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, fun _ h heq ↦ by cases h; exact r_one_ne_r_neg_one hn heq⟩
    · exact ⟨Or.inr (Or.inr rfl), fun _ h heq ↦ by cases h; cases heq⟩

lemma dihedral_legal_of_last_r_neg_one {n : ℕ} (hn : 3 ≤ n)
    {st : RelatorState (DihedralGroup n)} (hlast : st.lastMove = some (DihedralGroup.r (-1)))
    {s : DihedralGroup n} :
    st.IsLegalMove (dihedralGenSet n) s ↔
      s = DihedralGroup.r (-1) ∨ s = DihedralGroup.sr 0 := by
  rw [RelatorState.isLegalMove_iff, mem_symmGenSet_dihedralGenSet, hlast]
  constructor
  · rintro ⟨h1 | h2 | h3, hne⟩
    · exact False.elim (hne _ rfl (by simp [h1]))
    · exact Or.inl h2
    · exact Or.inr h3
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl),
        fun _ h heq ↦ by cases h; exact (r_one_ne_r_neg_one hn).symm (by simpa using heq)⟩
    · exact ⟨Or.inr (Or.inr rfl), fun _ h heq ↦ by cases h; cases heq⟩

lemma dihedral_legal_of_last_sr_zero {n : ℕ}
    {st : RelatorState (DihedralGroup n)} (hlast : st.lastMove = some (DihedralGroup.sr 0))
    {s : DihedralGroup n} :
    st.IsLegalMove (dihedralGenSet n) s ↔
      s = DihedralGroup.r 1 ∨ s = DihedralGroup.r (-1) := by
  rw [RelatorState.isLegalMove_iff, mem_symmGenSet_dihedralGenSet, hlast]
  constructor
  · rintro ⟨h1 | h2 | h3, hne⟩
    · exact Or.inl h1
    · exact Or.inr h2
    · exact False.elim (hne _ rfl (by simp [h3]))
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, fun _ h heq ↦ by cases h; cases heq⟩
    · exact ⟨Or.inr (Or.inl rfl), fun _ h heq ↦ by cases h; cases heq⟩

/-- Vertex at ladder index `m` on the reflection (`side = true`) or rotation (`side = false`)
rail of `DihedralGroup n`. -/
def ladderVertex (n m : ℕ) (side : Bool) : DihedralGroup n :=
  if side then DihedralGroup.sr (-(m : ZMod n)) else DihedralGroup.r (m : ZMod n)

lemma ladderVertex_def (n m : ℕ) (side : Bool) :
    ladderVertex n m side =
      if side then DihedralGroup.sr (-(m : ZMod n)) else DihedralGroup.r (m : ZMod n) := rfl

/-- Generator advancing along the `side` rail (`r⁻¹` for `true`, `r` for `false`). -/
def ladderStep (n : ℕ) (side : Bool) : DihedralGroup n :=
  if side then DihedralGroup.r (-1) else DihedralGroup.r 1

lemma ladderStep_def (n : ℕ) (side : Bool) :
    ladderStep n side = if side then DihedralGroup.r (-1) else DihedralGroup.r 1 := rfl

lemma ladderVertex_mul_step (n m : ℕ) (side : Bool) :
    ladderVertex n m side * ladderStep n side = ladderVertex n (m + 1) side := by
  cases side
  · simp [ladderVertex, ladderStep]
  · simp [ladderVertex, ladderStep]; ring

lemma ladderVertex_mul_r_neg_one (n m : ℕ) :
    ladderVertex n m true * DihedralGroup.r (-1) = ladderVertex n (m + 1) true :=
  ladderVertex_mul_step n m true

lemma ladderVertex_mul_step_opp {n m : ℕ} (hm : 1 ≤ m) (side : Bool) :
    ladderVertex n m side * ladderStep n (!side) = ladderVertex n (m - 1) side := by
  cases side
  · simp [ladderVertex, ladderStep, r_nat_mul_r_neg_one hm]
  · simp [ladderVertex, ladderStep, sr_neg_nat_mul_r_one hm]

lemma ladderVertex_mul_step_opp' {n m : ℕ} (hm : 1 ≤ m) (side : Bool) :
    ladderVertex n m (!side) * ladderStep n side = ladderVertex n (m - 1) (!side) := by
  simpa using ladderVertex_mul_step_opp hm (!side)

lemma ladderVertex_mul_sr_zero (n m : ℕ) (side : Bool) :
    ladderVertex n m side * DihedralGroup.sr 0 = ladderVertex n m (!side) := by
  cases side <;> simp [ladderVertex]

lemma ladderVertex_mul_sr_zero' (n m : ℕ) (side : Bool) :
    ladderVertex n m (!side) * DihedralGroup.sr 0 = ladderVertex n m side := by
  simpa using ladderVertex_mul_sr_zero n m (!side)

lemma ladderVertex_inj_eq {n a b : ℕ} {side : Bool}
    (h : ladderVertex n a side = ladderVertex n b side) (ha : a < n) (hb : b < n) : a = b := by
  cases side <;> simp only [ladderVertex, Bool.false_eq_true, ↓reduceIte] at h
  · rw [DihedralGroup.r.injEq, natCast_zmod_injOn ha hb] at h; exact h
  · rw [DihedralGroup.sr.injEq, neg_inj, natCast_zmod_injOn ha hb] at h; exact h

lemma ladderVertex_ne_opp (n a b : ℕ) (side : Bool) :
    ladderVertex n a side ≠ ladderVertex n b (!side) := by
  cases side <;> simp [ladderVertex]

lemma ladderVertex_ne_opp' (n a b : ℕ) (side : Bool) :
    ladderVertex n a (!side) ≠ ladderVertex n b side := by
  simpa using ladderVertex_ne_opp n a b (!side)

lemma dihedral_legal_of_last_ladderStep {n : ℕ} (hn : 3 ≤ n) (side : Bool)
    {st : RelatorState (DihedralGroup n)} (hlast : st.lastMove = some (ladderStep n side))
    {s : DihedralGroup n} :
    st.IsLegalMove (dihedralGenSet n) s ↔ s = ladderStep n side ∨ s = DihedralGroup.sr 0 := by
  cases side
  · exact dihedral_legal_of_last_r_one hn hlast
  · exact dihedral_legal_of_last_r_neg_one hn hlast

lemma dihedral_legal_of_last_sr_zero_ladder {n : ℕ} (side : Bool)
    {st : RelatorState (DihedralGroup n)} (hlast : st.lastMove = some (DihedralGroup.sr 0))
    {s : DihedralGroup n} :
    st.IsLegalMove (dihedralGenSet n) s ↔
      s = ladderStep n side ∨ s = ladderStep n (!side) := by
  rw [dihedral_legal_of_last_sr_zero hlast]
  cases side <;> simp [ladderStep, or_comm]

private lemma ladderEdge_forward_mem {n i : ℕ} (_hi : 1 ≤ i) (side : Bool) :
    s(ladderVertex n (i - 1) side, ladderVertex n i side) ∈ squareEdges n i := by
  cases side <;> simp [ladderVertex, squareEdges]

lemma ladderEdge_forward_mem_r_neg_one {n i : ℕ} (hi : 1 ≤ i) :
    s(ladderVertex n (i - 1) true, ladderVertex n (i - 1) true * DihedralGroup.r (-1)) ∈
      squareEdges n i := by
  rw [ladderVertex_mul_r_neg_one, show i - 1 + 1 = i by omega]
  exact ladderEdge_forward_mem hi true

private lemma ladderEdge_cross_lo_mem {n i : ℕ} (_hi : 1 ≤ i) (side : Bool) :
    s(ladderVertex n (i - 1) side, ladderVertex n (i - 1) (!side)) ∈ squareEdges n i := by
  cases side <;> simp [ladderVertex, squareEdges, Sym2.eq_swap]

private lemma ladderEdge_cross_hi_mem {n i : ℕ} (side : Bool) :
    s(ladderVertex n i side, ladderVertex n i (!side)) ∈ squareEdges n i := by
  cases side <;> simp [ladderVertex, squareEdges, Sym2.eq_swap]

private lemma not_mem_visited_of_bound {n m a : ℕ} {v_list : List (DihedralGroup n)}
    (hm : m < a) (ha : a < n)
    (hvis : ∀ v ∈ v_list, (∃ i ≤ m, v = DihedralGroup.r (i : ZMod n)) ∨
      (∃ i ≤ m, v = DihedralGroup.sr (-(i : ZMod n)))) :
    DihedralGroup.r (a : ZMod n) ∉ v_list ∧ DihedralGroup.sr (-(a : ZMod n)) ∉ v_list := by
  constructor
  · intro hmem
    rcases hvis _ hmem with ⟨i, hi, heq⟩ | ⟨i, _, heq⟩
    · rw [DihedralGroup.r.injEq, natCast_zmod_injOn (by omega) (by omega)] at heq; omega
    · cases heq
  · intro hmem
    rcases hvis _ hmem with ⟨i, _, heq⟩ | ⟨i, hi, heq⟩
    · cases heq
    · rw [DihedralGroup.sr.injEq, neg_inj, natCast_zmod_injOn (by omega) (by omega)] at heq; omega

lemma not_mem_ladderVertex_of_bound {n m a : ℕ} {v_list : List (DihedralGroup n)}
    (hm : m < a) (ha : a < n) (side : Bool)
    (hvis : ∀ v ∈ v_list, (∃ i ≤ m, v = DihedralGroup.r (i : ZMod n)) ∨
      (∃ i ≤ m, v = DihedralGroup.sr (-(i : ZMod n)))) :
    ladderVertex n a side ∉ v_list := by
  have h := not_mem_visited_of_bound hm ha hvis
  cases side <;> simp [ladderVertex, h]

lemma squareEdges_disjoint_of_index {n i k : ℕ} (hi1 : 1 ≤ i) (hk2 : 2 ≤ k)
    (hkn : k ≤ n) (hik : i ≤ k - 2) (hk_lt : k < n ∨ (5 ≤ k ∧ k - 3 ≤ i))
    {e : Sym2 (DihedralGroup n)} (hei : e ∈ squareEdges n i) :
    e ∉ squareEdges n k := by
  have hex : ∃ g ∈ e,
      (g = DihedralGroup.r ((i - 1 : ℕ) : ZMod n) ∨
        g = DihedralGroup.sr (-((i - 1 : ℕ) : ZMod n)) ∨
        g = DihedralGroup.r (i : ZMod n) ∨
        g = DihedralGroup.sr (-(i : ZMod n))) := by
    rcases hei with rfl | rfl | rfl | rfl
    · exact ⟨_, Sym2.mem_mk_left _ _, Or.inl rfl⟩
    · exact ⟨_, Sym2.mem_mk_left _ _, Or.inl rfl⟩
    · exact ⟨_, Sym2.mem_mk_left _ _, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨_, Sym2.mem_mk_left _ _, Or.inr (Or.inl rfl)⟩
  have hall : ∀ e' ∈ squareEdges n k, ∀ g ∈ e',
      (g = DihedralGroup.r ((k - 1 : ℕ) : ZMod n) ∨
        g = DihedralGroup.sr (-((k - 1 : ℕ) : ZMod n)) ∨
        g = DihedralGroup.r (k : ZMod n) ∨
        g = DihedralGroup.sr (-(k : ZMod n))) := by
    intro e' he' g hg
    rcases he' with rfl | rfl | rfl | rfl <;>
      rcases Sym2.mem_iff.mp hg with rfl | rfl <;> tauto
  intro hek
  obtain ⟨g, hge, hgi⟩ := hex
  have hgk := hall e hek g hge
  have hne : ∀ a b : ℕ, a ≤ k - 2 → (k < n ∨ 1 ≤ a) → (b = k - 1 ∨ b = k) →
      (a : ZMod n) ≠ (b : ZMod n) := by
    intro a b ha ha1 hb heq
    rcases hb with rfl | rfl
    · rw [natCast_zmod_injOn (by omega) (by omega)] at heq; omega
    · rcases eq_or_lt_of_le hkn with hkn_eq | hklt
      · have heq' : ((a : ℕ) : ZMod n) = ((n : ℕ) : ZMod n) := hkn_eq ▸ heq
        have h0 : (a : ZMod n) = ((0 : ℕ) : ZMod n) := by simpa using heq'
        rw [natCast_zmod_injOn (by omega) (by omega)] at h0
        rcases ha1 with h | h
        · exact absurd (hkn_eq ▸ h) (Nat.lt_irrefl n)
        · omega
      · rw [natCast_zmod_injOn (by omega) hklt] at heq; omega
  have ha1 : k < n ∨ 1 ≤ i - 1 := by
    rcases hk_lt with h | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr (by omega)
  have ha2 : k < n ∨ 1 ≤ i := by
    rcases hk_lt with h | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr (by omega)
  rcases hgi with rfl | rfl | rfl | rfl <;> rcases hgk with heq | heq | heq | heq
  all_goals first
    | cases heq
    | (rw [DihedralGroup.r.injEq] at heq
       first
         | exact hne (i - 1) (k - 1) (by omega) ha1 (Or.inl rfl) heq
         | exact hne (i - 1) k (by omega) ha1 (Or.inr rfl) heq
         | exact hne i (k - 1) (by omega) ha2 (Or.inl rfl) heq
         | exact hne i k (by omega) ha2 (Or.inr rfl) heq)
    | (rw [DihedralGroup.sr.injEq, neg_inj] at heq
       first
         | exact hne (i - 1) (k - 1) (by omega) ha1 (Or.inl rfl) heq
         | exact hne (i - 1) k (by omega) ha1 (Or.inr rfl) heq
         | exact hne i (k - 1) (by omega) ha2 (Or.inl rfl) heq
         | exact hne i k (by omega) ha2 (Or.inr rfl) heq)

/-- Inductive state predicate at the entry of Square `m + 1`, recording that all visited vertices
have index `≤ m`, the opposite vertex at index `m` is unvisited, and all traversed edges belong to
squares `1 .. m + 1`. -/
def LadderInv (n m : ℕ) (side : Bool) (st : RelatorState (DihedralGroup n)) : Prop :=
  st.IsNoRepeat ∧
    st.word = ladderVertex n m side ∧
    st.lastMove = some (ladderStep n side) ∧
    entersSquare n (m + 1) st.word st ∧
    (∀ v ∈ st.visited, (∃ i ≤ m, v = DihedralGroup.r (i : ZMod n)) ∨
      (∃ i ≤ m, v = DihedralGroup.sr (-(i : ZMod n)))) ∧
    ladderVertex n m (!side) ∉ st.visited ∧
    (∀ e ∈ traversedEdges st, ∃ i, 1 ≤ i ∧ i ≤ m + 1 ∧ e ∈ squareEdges n i)

private lemma ladderInv_finish {n k : ℕ} [NeZero n] (hk5 : 5 ≤ k) (hkn : k ≤ n)
    (player : Fin 2) (side : Bool) {st0 st2 : RelatorState (DihedralGroup n)}
    (hturn2 : st2.turn % 2 ≠ player.val) (hno2 : st2.IsNoRepeat)
    (hword2 : st2.word = ladderVertex n (k - 3) (!side))
    (hlast2 : (st2.lastMove = some (DihedralGroup.sr 0) ∧
        ladderVertex n (k - 4) (!side) ∉ st2.visited) ∨
      (st2.lastMove = some (ladderStep n (!side)) ∧
        ladderVertex n (k - 3) side ∉ st2.visited))
    (hwin_k4 : ladderVertex n (k - 4) side ∈ st2.visited)
    (hvis2 : ∀ v ∈ st2.visited, (∃ i ≤ k - 3, v = DihedralGroup.r (i : ZMod n)) ∨
      (∃ i ≤ k - 3, v = DihedralGroup.sr (-(i : ZMod n))))
    (hedges2 : ∀ e ∈ traversedEdges st2,
      e ∈ traversedEdges st0 ∨ ∃ i, k - 3 ≤ i ∧ i ≤ k - 2 ∧ e ∈ squareEdges n i)
    (hedges0 : ∀ e ∈ traversedEdges st0, ∃ i, 1 ≤ i ∧ i ≤ k - 3 ∧ e ∈ squareEdges n i)
    (hk_edge : k < n ∨ ∀ e ∈ traversedEdges st0, e ∉ squareEdges n k)
    (hsub : ∀ x ∈ st0.visited, x ∈ st2.visited) :
    CanForceREL (dihedralGenSet n) player
      (fun st' ↦ LadderInv n (k - 1) (!side) st' ∧ st'.turn % 2 ≠ player.val ∧
        ∀ x ∈ st0.visited, x ∈ st'.visited) st2 := by
  have hn3 : 3 ≤ n := by omega
  have hleg2_iff : ∀ s : DihedralGroup n,
      st2.IsLegalMove (dihedralGenSet n) s ↔
        s = ladderStep n (!side) ∨
          (st2.lastMove = some (DihedralGroup.sr 0) ∧ s = ladderStep n side) ∨
          (st2.lastMove = some (ladderStep n (!side)) ∧ s = DihedralGroup.sr 0) := by
    intro s
    rcases hlast2 with ⟨hl, _⟩ | ⟨hl, _⟩
    · rw [dihedral_legal_of_last_sr_zero_ladder side hl, hl]
      cases side <;> simp [ladderStep, or_comm]
    · rw [dihedral_legal_of_last_ladderStep hn3 (!side) hl, hl]
      cases side <;> simp [ladderStep]
  refine canForceREL_step_opp hno2 hturn2 fun s2 hs2 ↦ ?_
  rw [hleg2_iff] at hs2
  rcases hs2 with rfl | ⟨hl, rfl⟩ | ⟨hl, rfl⟩
  · have h32 : k - 3 + 1 = k - 2 := by omega
    have h21 : k - 2 + 1 = k - 1 := by omega
    have h11 : k - 1 + 1 - 1 = k - 1 := by omega
    have h23 : k - 2 - 1 = k - 3 := by omega
    have h12 : k - 1 - 1 = k - 2 := by omega
    have hlt_all : ∀ j, k - 3 ≤ j → k < n ∨ (5 ≤ k ∧ k - 3 ≤ j) := by
      intro j hj
      rcases hk_edge with h | _
      · exact Or.inl h
      · exact Or.inr ⟨hk5, hj⟩
    have hrel3 : ¬ st2.IsRelatorMove (ladderStep n (!side)) := by
      rw [RelatorState.isRelatorMove_def, hword2, ladderVertex_mul_step, h32]
      exact not_mem_ladderVertex_of_bound (by omega) (by omega) (!side) hvis2
    refine ⟨hrel3, ?_⟩
    set st3 := st2.step (ladderStep n (!side))
    have hno3 : st3.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hrel3, hno2⟩
    have hleg3 : st3.IsLegalMove (dihedralGenSet n) (ladderStep n (!side)) := by
      rw [dihedral_legal_of_last_ladderStep hn3 (!side) rfl]; exact Or.inl rfl
    refine canForceREL_step_player hno3
      (by dsimp only [st3]; simp only [RelatorState.turn_step]; omega)
      hleg3 (Or.inr ?_)
    have hrel4 : ¬ st3.IsRelatorMove (ladderStep n (!side)) := by
      dsimp only [st3]
      rw [RelatorState.isRelatorMove_def, RelatorState.word_step, hword2,
        ladderVertex_mul_step, h32, ladderVertex_mul_step, h21, RelatorState.visited_step,
        hword2, ladderVertex_mul_step, h32]
      simp only [List.mem_cons]
      rintro (h | h)
      · exact absurd (ladderVertex_inj_eq h (by omega) (by omega)) (by omega)
      · exact not_mem_ladderVertex_of_bound (by omega) (by omega) (!side) hvis2 h
    set st4 := st3.step (ladderStep n (!side))
    have hword4 : st4.word = ladderVertex n (k - 1) (!side) := by
      dsimp only [st4, st3]
      simp only [RelatorState.word_step, hword2, ladderVertex_mul_step, h32, h21]
    refine canForceREL_here (RelatorState.isNoRepeat_step_iff.mpr ⟨hrel4, hno3⟩) ⟨?_, ?_, ?_⟩
    · refine ⟨RelatorState.isNoRepeat_step_iff.mpr ⟨hrel4, hno3⟩, hword4, rfl, ?_, ?_, ?_, ?_⟩
      · refine ⟨st3, ladderStep n (!side), rfl, hleg3, rfl, ?_, ?_⟩
        · rw [hword4]
          cases side <;> simp [ladderVertex, squareVertices, h11]
        · intro e he
          dsimp only [st3] at he
          simp only [traversedEdges_step, hword2, ladderVertex_mul_step, h32, List.mem_cons] at he
          have hk_eq : k - 1 + 1 = k := by omega
          rw [hk_eq]
          rcases he with rfl | he2
          · exact squareEdges_disjoint_of_index (by omega) (by omega) hkn (by omega)
              (hlt_all (k - 2) (by omega))
              (by simpa [h23] using ladderEdge_forward_mem (n := n) (i := k - 2) (by omega) (!side))
          · rcases hedges2 e he2 with he0 | ⟨i, hi1, hi2, hei⟩
            · rcases hk_edge with hlt | hne
              · obtain ⟨i, hi1, hik3, hei⟩ := hedges0 e he0
                exact squareEdges_disjoint_of_index hi1 (by omega) hkn (by omega) (Or.inl hlt) hei
              · exact hne e he0
            · exact squareEdges_disjoint_of_index (by omega) (by omega) hkn (by omega)
                (hlt_all i hi1) hei
      · intro v hv
        dsimp only [st4, st3] at hv
        simp only [RelatorState.visited_step, RelatorState.word_step, hword2,
          ladderVertex_mul_step, h32, h21, List.mem_cons] at hv
        rcases hv with rfl | rfl | hv2
        · cases side
          · exact Or.inr ⟨k - 1, le_rfl, rfl⟩
          · exact Or.inl ⟨k - 1, le_rfl, rfl⟩
        · cases side
          · exact Or.inr ⟨k - 2, by omega, rfl⟩
          · exact Or.inl ⟨k - 2, by omega, rfl⟩
        · rcases hvis2 v hv2 with ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩
          · exact Or.inl ⟨i, by omega, heq⟩
          · exact Or.inr ⟨i, by omega, heq⟩
      · dsimp only [st4, st3]
        simp only [Bool.not_not, RelatorState.visited_step, RelatorState.word_step, hword2,
          ladderVertex_mul_step, h32, h21, List.mem_cons]
        rintro (h | h | h)
        · exact ladderVertex_ne_opp n (k - 1) (k - 1) side h
        · exact ladderVertex_ne_opp n (k - 1) (k - 2) side h
        · exact not_mem_ladderVertex_of_bound (by omega) (by omega) side hvis2 h
      · intro e he
        dsimp only [st4, st3] at he
        simp only [traversedEdges_step, RelatorState.word_step, hword2,
          ladderVertex_mul_step, h32, h21, List.mem_cons] at he
        rcases he with rfl | rfl | he2
        · exact ⟨k - 1, by omega, by omega,
            by simpa [h12] using ladderEdge_forward_mem (n := n) (i := k - 1) (by omega) (!side)⟩
        · exact ⟨k - 2, by omega, by omega,
            by simpa [h23] using ladderEdge_forward_mem (n := n) (i := k - 2) (by omega) (!side)⟩
        · rcases hedges2 e he2 with he0 | ⟨i, hi1, hi2, hei⟩
          · obtain ⟨i, hi1, hik3, hei⟩ := hedges0 e he0
            exact ⟨i, hi1, by omega, hei⟩
          · exact ⟨i, (by omega), by omega, hei⟩
    · dsimp only [st4, st3]; simp only [RelatorState.turn_step]; omega
    · intro x hx; dsimp only [st4, st3]; simp [hsub x hx]
  · have hnv := (hlast2.resolve_right (fun ⟨h, _⟩ ↦ by
      rw [hl] at h; cases side <;> simp [ladderStep] at h)).2
    have h34 : k - 3 - 1 = k - 4 := by omega
    have hrel3 : ¬ st2.IsRelatorMove (ladderStep n side) := by
      rw [RelatorState.isRelatorMove_def, hword2, ladderVertex_mul_step_opp' (by omega), h34]
      exact hnv
    refine ⟨hrel3, ?_⟩
    set st3 := st2.step (ladderStep n side)
    have hno3 := RelatorState.isNoRepeat_step_iff.mpr ⟨hrel3, hno2⟩
    have hleg3 : st3.IsLegalMove (dihedralGenSet n) (DihedralGroup.sr 0) := by
      rw [dihedral_legal_of_last_ladderStep hn3 side rfl]; exact Or.inr rfl
    refine canForceREL_step_player hno3
      (by dsimp only [st3]; simp only [RelatorState.turn_step]; omega)
      hleg3 (Or.inl ?_)
    dsimp only [st3]
    rw [RelatorState.isRelatorMove_def, RelatorState.word_step, hword2,
      ladderVertex_mul_step_opp' (by omega), h34, ladderVertex_mul_sr_zero',
      RelatorState.visited_step, List.mem_cons]
    exact Or.inr hwin_k4
  · have hnv := (hlast2.resolve_left (fun ⟨h, _⟩ ↦ by
      rw [hl] at h; cases side <;> simp [ladderStep] at h)).2
    have h34 : k - 3 - 1 = k - 4 := by omega
    have hrel3 : ¬ st2.IsRelatorMove (DihedralGroup.sr 0) := by
      rw [RelatorState.isRelatorMove_def, hword2, ladderVertex_mul_sr_zero']
      exact hnv
    refine ⟨hrel3, ?_⟩
    set st3 := st2.step (DihedralGroup.sr 0)
    have hno3 := RelatorState.isNoRepeat_step_iff.mpr ⟨hrel3, hno2⟩
    have hleg3 : st3.IsLegalMove (dihedralGenSet n) (ladderStep n (!side)) := by
      rw [dihedral_legal_of_last_sr_zero_ladder side rfl]; exact Or.inr rfl
    refine canForceREL_step_player hno3
      (by dsimp only [st3]; simp only [RelatorState.turn_step]; omega)
      hleg3 (Or.inl ?_)
    dsimp only [st3]
    rw [RelatorState.isRelatorMove_def, RelatorState.word_step, hword2, ladderVertex_mul_sr_zero',
      ladderVertex_mul_step_opp (by omega), h34, RelatorState.visited_step, List.mem_cons]
    exact Or.inr hwin_k4

lemma three_forward_one_over_aux {n k : ℕ} [NeZero n] (hk5 : 5 ≤ k) (hkn : k ≤ n)
    (player : Fin 2) (side : Bool) {st : RelatorState (DihedralGroup n)}
    (hturn : st.turn % 2 ≠ player.val)
    (hinv : LadderInv n (k - 4) side st)
    (hk_edge : k < n ∨ ∀ e ∈ traversedEdges st, e ∉ squareEdges n k) :
    CanForceREL (dihedralGenSet n) player
      (fun st' ↦ LadderInv n (k - 1) (!side) st' ∧ st'.turn % 2 ≠ player.val ∧
        ∀ x ∈ st.visited, x ∈ st'.visited) st := by
  have hn3 : 3 ≤ n := by omega
  rcases hinv with ⟨hno, hword, hlast, _, hvis, hunvis, hedges⟩
  have h43 : k - 4 + 1 = k - 3 := by omega
  have h34 : k - 3 - 1 = k - 4 := by omega
  have hedges' : ∀ e ∈ traversedEdges st, ∃ i, 1 ≤ i ∧ i ≤ k - 3 ∧ e ∈ squareEdges n i := by
    intro e he; obtain ⟨i, hi1, hik, hei⟩ := hedges e he; exact ⟨i, hi1, by omega, hei⟩
  refine canForceREL_step_opp hno hturn fun s1 hs1 ↦ ?_
  rw [dihedral_legal_of_last_ladderStep hn3 side hlast] at hs1
  rcases hs1 with rfl | rfl
  · have hrel1 : ¬ st.IsRelatorMove (ladderStep n side) := by
      rw [RelatorState.isRelatorMove_def, hword, ladderVertex_mul_step, h43]
      exact not_mem_ladderVertex_of_bound (by omega) (by omega) side hvis
    have hno1 := RelatorState.isNoRepeat_step_iff.mpr ⟨hrel1, hno⟩
    have hleg_s : (st.step (ladderStep n side)).IsLegalMove (dihedralGenSet n)
        (DihedralGroup.sr 0) := by
      rw [dihedral_legal_of_last_ladderStep hn3 side rfl]; exact Or.inr rfl
    have hrel2 : ¬ (st.step (ladderStep n side)).IsRelatorMove (DihedralGroup.sr 0) := by
      rw [RelatorState.isRelatorMove_def, RelatorState.word_step, hword, ladderVertex_mul_step, h43,
        ladderVertex_mul_sr_zero, RelatorState.visited_step, hword, ladderVertex_mul_step, h43]
      simp only [List.mem_cons]
      rintro (h | h)
      · exact ladderVertex_ne_opp n (k - 3) (k - 3) side h.symm
      · exact not_mem_ladderVertex_of_bound (by omega) (by omega) (!side) hvis h
    set st2 := (st.step (ladderStep n side)).step (DihedralGroup.sr 0)
    refine ⟨hrel1, canForceREL_step_player hno1 (by simp only [RelatorState.turn_step]; omega)
      hleg_s (Or.inr ?_)⟩
    refine ladderInv_finish hk5 hkn player side
      (by simp only [RelatorState.turn_step]; omega)
      (RelatorState.isNoRepeat_step_iff.mpr ⟨hrel2, hno1⟩)
      (by simp only [RelatorState.word_step, hword, ladderVertex_mul_step, h43,
        ladderVertex_mul_sr_zero])
      (Or.inl ⟨rfl, ?_⟩) ?_ ?_ ?_ hedges' hk_edge (fun x hx ↦ by simp [hx])
    · simp only [RelatorState.visited_step, RelatorState.word_step, hword,
        ladderVertex_mul_step, h43, ladderVertex_mul_sr_zero, List.mem_cons]
      rintro (h | h | h)
      · exact absurd (ladderVertex_inj_eq h (by omega) (by omega)) (by omega)
      · exact ladderVertex_ne_opp' n (k - 4) (k - 3) side h
      · exact hunvis h
    · rw [RelatorState.visited_step, List.mem_cons]; right
      rw [RelatorState.visited_step, List.mem_cons]; right
      rw [← hword]
      exact RelatorState.word_mem_visited st
    · intro v hv
      simp only [RelatorState.visited_step, RelatorState.word_step, hword,
        ladderVertex_mul_step, h43, ladderVertex_mul_sr_zero, List.mem_cons] at hv
      rcases hv with rfl | rfl | hvst
      · cases side
        · exact Or.inr ⟨k - 3, le_rfl, rfl⟩
        · exact Or.inl ⟨k - 3, le_rfl, rfl⟩
      · cases side
        · exact Or.inl ⟨k - 3, le_rfl, rfl⟩
        · exact Or.inr ⟨k - 3, le_rfl, rfl⟩
      · rcases hvis v hvst with ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩
        · exact Or.inl ⟨i, by omega, heq⟩
        · exact Or.inr ⟨i, by omega, heq⟩
    · intro e he
      simp only [traversedEdges_step, RelatorState.word_step, hword,
        ladderVertex_mul_step, h43, ladderVertex_mul_sr_zero, List.mem_cons] at he
      rcases he with rfl | rfl | hest
      · exact Or.inr ⟨k - 3, le_rfl, by omega, ladderEdge_cross_hi_mem side⟩
      · exact Or.inr ⟨k - 3, le_rfl, by omega,
          by simpa [h34] using ladderEdge_forward_mem (n := n) (i := k - 3) (by omega) side⟩
      · exact Or.inl hest
  · have hrel1 : ¬ st.IsRelatorMove (DihedralGroup.sr 0) := by
      rw [RelatorState.isRelatorMove_def, hword, ladderVertex_mul_sr_zero]; exact hunvis
    have hno1 := RelatorState.isNoRepeat_step_iff.mpr ⟨hrel1, hno⟩
    have hleg_r : (st.step (DihedralGroup.sr 0)).IsLegalMove (dihedralGenSet n)
        (ladderStep n (!side)) := by
      rw [dihedral_legal_of_last_sr_zero_ladder side rfl]; exact Or.inr rfl
    have hrel2 : ¬ (st.step (DihedralGroup.sr 0)).IsRelatorMove (ladderStep n (!side)) := by
      rw [RelatorState.isRelatorMove_def, RelatorState.word_step, hword, ladderVertex_mul_sr_zero,
        ladderVertex_mul_step, h43, RelatorState.visited_step, hword, ladderVertex_mul_sr_zero]
      simp only [List.mem_cons]
      rintro (h | h)
      · exact absurd (ladderVertex_inj_eq h (by omega) (by omega)) (by omega)
      · exact not_mem_ladderVertex_of_bound (by omega) (by omega) (!side) hvis h
    set st2 := (st.step (DihedralGroup.sr 0)).step (ladderStep n (!side))
    refine ⟨hrel1, canForceREL_step_player hno1 (by simp only [RelatorState.turn_step]; omega)
      hleg_r (Or.inr ?_)⟩
    refine ladderInv_finish hk5 hkn player side
      (by simp only [RelatorState.turn_step]; omega)
      (RelatorState.isNoRepeat_step_iff.mpr ⟨hrel2, hno1⟩)
      (by simp only [RelatorState.word_step, hword, ladderVertex_mul_sr_zero,
        ladderVertex_mul_step, h43])
      (Or.inr ⟨rfl, ?_⟩) ?_ ?_ ?_ hedges' hk_edge (fun x hx ↦ by simp [hx])
    · simp only [RelatorState.visited_step, RelatorState.word_step, hword,
        ladderVertex_mul_sr_zero, ladderVertex_mul_step, h43, List.mem_cons]
      rintro (h | h | h)
      · exact ladderVertex_ne_opp n (k - 3) (k - 3) side h
      · exact ladderVertex_ne_opp n (k - 3) (k - 4) side h
      · exact not_mem_ladderVertex_of_bound (by omega) (by omega) side hvis h
    · rw [RelatorState.visited_step, List.mem_cons]; right
      rw [RelatorState.visited_step, List.mem_cons]; right
      rw [← hword]
      exact RelatorState.word_mem_visited st
    · intro v hv
      simp only [RelatorState.visited_step, RelatorState.word_step, hword,
        ladderVertex_mul_sr_zero, ladderVertex_mul_step, h43, List.mem_cons] at hv
      rcases hv with rfl | rfl | hvst
      · cases side
        · exact Or.inr ⟨k - 3, le_rfl, rfl⟩
        · exact Or.inl ⟨k - 3, le_rfl, rfl⟩
      · cases side
        · exact Or.inr ⟨k - 4, by omega, rfl⟩
        · exact Or.inl ⟨k - 4, by omega, rfl⟩
      · rcases hvis v hvst with ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩
        · exact Or.inl ⟨i, by omega, heq⟩
        · exact Or.inr ⟨i, by omega, heq⟩
    · intro e he
      simp only [traversedEdges_step, RelatorState.word_step, hword,
        ladderVertex_mul_sr_zero, ladderVertex_mul_step, h43, List.mem_cons] at he
      rcases he with rfl | rfl | hest
      · exact Or.inr ⟨k - 3, le_rfl, by omega,
          by simpa [h34] using ladderEdge_forward_mem (n := n) (i := k - 3) (by omega) (!side)⟩
      · exact Or.inr ⟨k - 3, le_rfl, by omega,
          by simpa [h34] using ladderEdge_cross_lo_mem (n := n) (i := k - 3) (by omega) side⟩
      · exact Or.inl hest

private lemma visited_eq_one_or_mem_traversedEdges {G : Type*} [Group G] (st : RelatorState G)
    {v : G} (hv : v ∈ st.visited) :
    v = 1 ∨ ∃ e ∈ traversedEdges st, v ∈ e := by
  rcases st with ⟨ms⟩
  induction ms with
  | nil =>
    simp only [RelatorState.visited_mk_nil, List.mem_singleton] at hv
    exact Or.inl hv
  | cons a ms ih =>
    simp only [RelatorState.visited_mk_cons, List.mem_cons] at hv
    rcases hv with rfl | hv'
    · refine Or.inr ⟨s((⟨ms⟩ : RelatorState G).word, (⟨ms⟩ : RelatorState G).word * a), ?_, ?_⟩
      · rw [traversedEdges_mk_cons]; exact List.mem_cons_self
      · exact Sym2.mem_mk_right _ _
    · rcases ih hv' with rfl | ⟨e, he, hve⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨e, by rw [traversedEdges_mk_cons]; exact List.mem_cons_of_mem _ he, hve⟩

private lemma exists_two_edges_of_mem_visited {G : Type*} [Group G] :
    ∀ (st : RelatorState G), st.IsNoRepeat → ∀ {u : G},
      u ∈ st.visited → u ≠ 1 → u ≠ st.word →
      ∃ x y : G, x ≠ y ∧ s(x, u) ∈ traversedEdges st ∧ s(u, y) ∈ traversedEdges st := by
  intro ⟨ms⟩
  induction ms with
  | nil =>
    intro _ u hu hu1 _
    simp only [RelatorState.visited_mk_nil, List.mem_singleton] at hu
    exact absurd hu hu1
  | cons a ms ih =>
    intro hno u hu hu1 huw
    have hno' := (RelatorState.isNoRepeat_step_iff (st := ⟨ms⟩) (s := a)).mp hno
    rw [RelatorState.visited_mk_cons] at hu
    have huw' : u ≠ (⟨ms⟩ : RelatorState G).word * a := by
      simpa [RelatorState.word_mk_cons] using huw
    rw [List.mem_cons] at hu
    have hu_prev : u ∈ (⟨ms⟩ : RelatorState G).visited := hu.resolve_left huw'
    by_cases hup : u = (⟨ms⟩ : RelatorState G).word
    · cases ms with
      | nil =>
        simp only [RelatorState.word_mk_nil] at hup
        exact absurd hup hu1
      | cons b ms' =>
        let p2 : RelatorState G := ⟨ms'⟩
        let p1 : RelatorState G := ⟨b :: ms'⟩
        have hnot_in : p1.word * a ∉ p1.visited := hno'.1
        have hp2_in : p2.word ∈ p1.visited := by
          dsimp only [p1]
          rw [RelatorState.visited_mk_cons]
          exact List.mem_cons_of_mem _ (RelatorState.word_mem_visited p2)
        have hne_xy : p2.word ≠ p1.word * a := fun heq ↦ hnot_in (heq ▸ hp2_in)
        refine ⟨p2.word, p1.word * a, hne_xy, ?_, ?_⟩
        · rw [traversedEdges_mk_cons]
          refine List.mem_cons_of_mem _ ?_
          rw [traversedEdges_mk_cons, ← RelatorState.word_mk_cons, ← hup]
          exact List.mem_cons_self
        · rw [traversedEdges_mk_cons, ← hup]
          exact List.mem_cons_self
    · obtain ⟨x, y, hne, hx, hy⟩ := ih hno'.2 hu_prev hu1 hup
      exact ⟨x, y, hne,
        by rw [traversedEdges_mk_cons]; exact List.mem_cons_of_mem _ hx,
        by rw [traversedEdges_mk_cons]; exact List.mem_cons_of_mem _ hy⟩

private lemma squareEdges_unique_incident_of_not_next {n k i : ℕ} (hk5 : 5 ≤ k) (hkn : k ≤ n)
    (hi1 : 1 ≤ i) (hik : i ≤ k - 4) (side : Bool) {e : Sym2 (DihedralGroup n)}
    (hei : e ∈ squareEdges n i) (henot : e ∉ squareEdges n (k - 3))
    (hu : ladderVertex n (k - 4) (!side) ∈ e) :
    e = s(ladderVertex n (k - 5) (!side), ladderVertex n (k - 4) (!side)) := by
  have him : i = k - 4 := by
    by_contra hne
    have hilt : i ≤ k - 5 := by omega
    have hnot : ∀ g ∈ squareVertices n i, g ≠ ladderVertex n (k - 4) (!side) := by
      intro g hg heq
      rw [mem_squareVertices] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · cases side <;> simp only [ladderVertex, Bool.not_false, Bool.not_true, ↓reduceIte] at heq
        · cases heq
        · have := ladderVertex_inj_eq (side := false) heq (by omega) (by omega)
          omega
      · cases side <;> simp only [ladderVertex, Bool.not_false, Bool.not_true, ↓reduceIte] at heq
        · have := ladderVertex_inj_eq (side := true) heq (by omega) (by omega)
          omega
        · cases heq
      · cases side <;> simp only [ladderVertex, Bool.not_false, Bool.not_true, ↓reduceIte] at heq
        · cases heq
        · have := ladderVertex_inj_eq (side := false) heq (by omega) (by omega)
          omega
      · cases side <;> simp only [ladderVertex, Bool.not_false, Bool.not_true, ↓reduceIte] at heq
        · have := ladderVertex_inj_eq (side := true) heq (by omega) (by omega)
          omega
        · cases heq
    rw [mem_squareEdges] at hei
    rcases hei with rfl | rfl | rfl | rfl <;>
      rcases Sym2.mem_iff.mp hu with h | h <;>
      exact hnot _ (by simp) h.symm
  subst him
  have hk41 : k - 4 - 1 = k - 5 := by omega
  have hk31 : k - 3 - 1 = k - 4 := by omega
  rw [mem_squareEdges, hk41] at hei
  rcases hei with rfl | rfl | rfl | rfl
  · cases side
    · rw [Sym2.mem_iff] at hu
      rcases hu with h | h <;>
        · simp only [ladderVertex, Bool.not_false, ↓reduceIte] at h
          cases h
    · rfl
  · rw [Sym2.mem_iff] at hu
    rcases hu with h | h
    · exact absurd h.symm (by
        have hlt : k - 5 < n := by omega
        intro heq
        cases side
        · exact ladderVertex_ne_opp n (k - 5) (k - 4) false heq
        · exact absurd (ladderVertex_inj_eq (side := false) heq hlt (by omega)) (by omega))
    · exact absurd h.symm (by
        have hlt : k - 5 < n := by omega
        intro heq
        cases side
        · exact absurd (ladderVertex_inj_eq (side := true) heq hlt (by omega)) (by omega)
        · exact ladderVertex_ne_opp n (k - 5) (k - 4) true heq)
  · exfalso
    apply henot
    rw [mem_squareEdges, hk31]
    exact Or.inr (Or.inl rfl)
  · cases side
    · rfl
    · rw [Sym2.mem_iff] at hu
      rcases hu with h | h <;>
        · simp only [ladderVertex, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases h

private lemma ladderInv_of_entersSquare {n k : ℕ} (hk5 : 5 ≤ k) (hkn : k ≤ n) (side : Bool)
    {st : RelatorState (DihedralGroup n)} (hno : st.IsNoRepeat)
    (hedges : ∀ e ∈ traversedEdges st, ∃ i, 1 ≤ i ∧ i ≤ k - 3 ∧ e ∈ squareEdges n i)
    (henter : entersSquare n (k - 3) (ladderVertex n (k - 4) side) st)
    (hlast : st.lastMove = some (ladderStep n side)) :
    LadderInv n (k - 4) side st := by
  rcases henter with ⟨prev, s, rfl, hleg_prev, hword, hsq, hprev_edges⟩
  have hs_eq : s = ladderStep n side := by
    simp only [RelatorState.lastMove_step, Option.some.injEq] at hlast
    exact hlast
  subst hs_eq
  have hno_prev := (RelatorState.isNoRepeat_step_iff.mp hno).2
  have hpword : prev.word = ladderVertex n (k - 5) side := by
    have hstep_inv : ladderStep n side * ladderStep n (!side) = 1 := by
      cases side <;> simp [ladderStep]
    calc prev.word = prev.word * (ladderStep n side * ladderStep n (!side)) := by
            rw [hstep_inv, mul_one]
      _ = (prev.word * ladderStep n side) * ladderStep n (!side) := by rw [mul_assoc]
      _ = ladderVertex n (k - 4) side * ladderStep n (!side) := by
            rw [← RelatorState.word_step, hword]
      _ = ladderVertex n (k - 5) side := by
            simpa [show k - 4 - 1 = k - 5 by omega] using
              ladderVertex_mul_step_opp (n := n) (m := k - 4) (by omega) side
  have hedges_prev :
      ∀ e ∈ traversedEdges prev, ∃ i, 1 ≤ i ∧ i ≤ k - 4 ∧ e ∈ squareEdges n i := by
    intro e he
    obtain ⟨i, hi1, hik3, hei⟩ := hedges e (by
      rw [traversedEdges_step]; exact List.mem_cons_of_mem _ he)
    have hne : i ≠ k - 3 := fun heq ↦ hprev_edges e he (heq ▸ hei)
    exact ⟨i, hi1, by omega, hei⟩
  have hvis_bound : ∀ v ∈ (prev.step (ladderStep n side)).visited,
      (∃ i ≤ k - 4, v = DihedralGroup.r (i : ZMod n)) ∨
        (∃ i ≤ k - 4, v = DihedralGroup.sr (-(i : ZMod n))) := by
    intro v hv
    rw [RelatorState.visited_step, List.mem_cons] at hv
    rcases hv with rfl | hv_prev
    · rw [← RelatorState.word_step, hword]
      cases side
      · exact Or.inl ⟨k - 4, le_rfl, rfl⟩
      · exact Or.inr ⟨k - 4, le_rfl, rfl⟩
    · rcases visited_eq_one_or_mem_traversedEdges prev hv_prev with rfl | ⟨e, he, hve⟩
      · exact Or.inl ⟨0, by omega, by rw [DihedralGroup.one_def, Nat.cast_zero]⟩
      · obtain ⟨i, hi1, hik4, hei⟩ := hedges_prev e he
        rw [mem_squareEdges] at hei
        have hv_sq : v ∈ squareVertices n i := by
          rcases hei with rfl | rfl | rfl | rfl <;>
            rcases Sym2.mem_iff.mp hve with rfl | rfl <;> simp [squareVertices]
        rw [mem_squareVertices] at hv_sq
        rcases hv_sq with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨i - 1, by omega, rfl⟩
        · exact Or.inr ⟨i - 1, by omega, rfl⟩
        · exact Or.inl ⟨i, by omega, rfl⟩
        · exact Or.inr ⟨i, by omega, rfl⟩
  have hunvis : ladderVertex n (k - 4) (!side) ∉ (prev.step (ladderStep n side)).visited := by
    rw [RelatorState.visited_step, List.mem_cons, not_or]
    refine ⟨?_, ?_⟩
    · rw [← RelatorState.word_step, hword]
      exact (ladderVertex_ne_opp n (k - 4) (k - 4) side).symm
    · intro hmem
      have hu1 : ladderVertex n (k - 4) (!side) ≠ 1 := by
        intro h1
        rw [DihedralGroup.one_def] at h1
        cases side
        · simp only [ladderVertex, Bool.not_false, ↓reduceIte] at h1
          cases h1
        · simp only [ladderVertex, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
          have hz : ((k - 4 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
            rw [Nat.cast_zero]
            exact DihedralGroup.r.inj h1
          rw [natCast_zmod_injOn (by omega) (by omega)] at hz
          omega
      have huw : ladderVertex n (k - 4) (!side) ≠ prev.word := by
        rw [hpword]
        exact ladderVertex_ne_opp' n (k - 4) (k - 5) side
      obtain ⟨x, y, hxy, hx, hy⟩ := exists_two_edges_of_mem_visited prev hno_prev hmem hu1 huw
      obtain ⟨ix, hix1, hixk, hex⟩ := hedges_prev _ hx
      obtain ⟨iy, hiy1, hiyk, hey⟩ := hedges_prev _ hy
      have hex_eq := squareEdges_unique_incident_of_not_next hk5 hkn hix1 hixk side hex
        (hprev_edges _ hx) (Sym2.mem_mk_right _ _)
      have hey_eq := squareEdges_unique_incident_of_not_next hk5 hkn hiy1 hiyk side hey
        (hprev_edges _ hy) (Sym2.mem_mk_left _ _)
      have hx_val : x = ladderVertex n (k - 5) (!side) := by
        rcases Sym2.eq_iff.mp hex_eq with ⟨rfl, _⟩ | ⟨_, h2⟩
        · rfl
        · have := ladderVertex_inj_eq h2 (by omega) (by omega)
          omega
      have hy_val : y = ladderVertex n (k - 5) (!side) := by
        rcases Sym2.eq_iff.mp hey_eq with ⟨h1, _⟩ | ⟨_, rfl⟩
        · have := ladderVertex_inj_eq h1 (by omega) (by omega)
          omega
        · rfl
      exact hxy (hx_val.trans hy_val.symm)
  have h43 : k - 4 + 1 = k - 3 := by omega
  refine ⟨hno, hword, rfl, ?_, hvis_bound, hunvis, ?_⟩
  · rw [h43]
    exact ⟨prev, ladderStep n side, rfl, hleg_prev, rfl, hword ▸ hsq, hprev_edges⟩
  · intro e he
    obtain ⟨i, hi1, hik3, hei⟩ := hedges e he
    exact ⟨i, hi1, by omega, hei⟩

/-- Lemma 3.7 (reflection entry case; repaired with `hlast` and `hk_edge`):
if `5 ≤ k ≤ n` and the non-moving player has entered Square `k - 3` at `r^{k-4} s` via `r⁻¹`
with all moves on squares `1 .. k - 3` (and either `k < n` or no edge of Square `k` traversed
yet), then that player can force either a win in `REL` or entering Square `k` at `r^{k-1}`. -/
theorem three_forward_one_over_sr {n k : ℕ} [NeZero n] (hk5 : 5 ≤ k) (hkn : k ≤ n)
    (player : Fin 2) {st : RelatorState (DihedralGroup n)}
    (hno : st.IsNoRepeat) (hturn : st.turn % 2 ≠ player.val)
    (hedges : ∀ e ∈ traversedEdges st, ∃ i, 1 ≤ i ∧ i ≤ k - 3 ∧ e ∈ squareEdges n i)
    (henter : entersSquare n (k - 3) (DihedralGroup.sr (-((k - 4 : ℕ) : ZMod n))) st)
    (hlast : st.lastMove = some (DihedralGroup.r (-1)))
    (hk_edge : k < n ∨ ∀ e ∈ traversedEdges st, e ∉ squareEdges n k) :
    CanForceREL (dihedralGenSet n) player
      (fun st' ↦ entersSquare n k (DihedralGroup.r ((k - 1 : ℕ) : ZMod n)) st') st := by
  have hinv : LadderInv n (k - 4) true st :=
    ladderInv_of_entersSquare hk5 hkn true hno hedges
      (by simpa [ladderVertex] using henter) (by simpa [ladderStep] using hlast)
  refine canForceREL_trans (three_forward_one_over_aux hk5 hkn player true hturn hinv hk_edge)
    fun st' ⟨hinv', _, _⟩ ↦ canForceREL_here hinv'.1 ?_
  have henter' := hinv'.2.2.2.1
  rw [show k - 1 + 1 = k by omega, hinv'.2.1] at henter'
  simpa [ladderVertex] using henter'

/-- Lemma 3.7 (rotation entry case; repaired with `hlast` and `hk_edge`):
if `5 ≤ k ≤ n` and the non-moving player has entered Square `k - 3` at `r^{k-4}` via `r` with
all moves on squares `1 .. k - 3` (and either `k < n` or no edge of Square `k` traversed yet),
then that player can force either a win in `REL` or entering Square `k` at `r^{k-1} s`. -/
theorem three_forward_one_over_r {n k : ℕ} [NeZero n] (hk5 : 5 ≤ k) (hkn : k ≤ n)
    (player : Fin 2) {st : RelatorState (DihedralGroup n)}
    (hno : st.IsNoRepeat) (hturn : st.turn % 2 ≠ player.val)
    (hedges : ∀ e ∈ traversedEdges st, ∃ i, 1 ≤ i ∧ i ≤ k - 3 ∧ e ∈ squareEdges n i)
    (henter : entersSquare n (k - 3) (DihedralGroup.r ((k - 4 : ℕ) : ZMod n)) st)
    (hlast : st.lastMove = some (DihedralGroup.r 1))
    (hk_edge : k < n ∨ ∀ e ∈ traversedEdges st, e ∉ squareEdges n k) :
    CanForceREL (dihedralGenSet n) player
      (fun st' ↦ entersSquare n k (DihedralGroup.sr (-((k - 1 : ℕ) : ZMod n))) st') st := by
  have hinv : LadderInv n (k - 4) false st :=
    ladderInv_of_entersSquare hk5 hkn false hno hedges
      (by simpa [ladderVertex] using henter) (by simpa [ladderStep] using hlast)
  refine canForceREL_trans (three_forward_one_over_aux hk5 hkn player false hturn hinv hk_edge)
    fun st' ⟨hinv', _, _⟩ ↦ canForceREL_here hinv'.1 ?_
  have henter' := hinv'.2.2.2.1
  rw [show k - 1 + 1 = k by omega, hinv'.2.1] at henter'
  simpa [ladderVertex] using henter'

end Squares

end Papers.arxiv_2011_08915
