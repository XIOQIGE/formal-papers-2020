module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avraham N. Trahtman, "Some new Features and
   Algorithms for the Study of DFA", arXiv:2011.05575, https://arxiv.org/abs/2011.05575.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05575.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimal-Length Synchronizing Word Algorithm (Section 2.1)

This module formalizes the subset-pruning breadth-first search algorithm of Section 2.1 of
Trahtman (arXiv:2011.05575, `main.tex:166-235`) for finding a synchronizing word of minimal length
of a finite deterministic automaton (complete or partial).

## Main definitions

- `PartialDFA.carefulStep`, `PartialDFA.carefulEval`: careful subset transitions for partial DFAs.
- `PartialDFA.transitionSemigroup`: the finite transition (syntactic) semigroup `N` of a partial
  DFA.
- `BFSNode`, `BFSState`, `minimalSyncWordBFS`: the subset-pruning BFS algorithm keeping bitvector
  state subsets in nondecreasing word-length order, pruning by the initial synchronizing word's
  length `L`, by earlier sequence subsets `S_w ⊆ S_{v_i} α`, and by strictly shorter prefix subsets
  `S_{s_j} ⊆ S_{v_i} α` (`j < l(v_i α)`).

## Main results

- `minimalSyncWordBFS_sound`: on any partial or complete DFA with `≥ 2` states and an initial
  synchronizing word `s`, the algorithm returns a valid synchronizing word `u`.
- `minimalSyncWordBFS_minimal`: the returned word `u` has minimum length among all synchronizing
  words of `M`.
- `minimalSyncWordBFS_space_bound`: at most `|N| + 1` state-subset vectors are retained, yielding
  `O(|V| · |N|)` bitvector space complexity.
- `minimalSyncWordBFS_comparisons_bound` and `minimalSyncWordBFS_bitOps_bound`: total subset
  comparisons are at most `(|N| + 1) · d · (|N| + 1 + |s|)`, giving `O(|V| · d · |N|²)` time when
  `|s| ≤ |N|` (which is always achievable via `exists_syncWord_length_le_transitionSemigroup`).
-/

public section

namespace Papers.arxiv_2011_05575

universe u w

section CarefulSubset

variable {V : Type u} {α : Type w}

/-- Careful single-letter image of a subset `S : Finset V` in a partial DFA: returns `some S'`
when every state in `S` has a defined `a`-transition, and `none` otherwise. -/
def PartialDFA.carefulStep [DecidableEq V] (M : PartialDFA V α) (S : Finset V) (a : α) :
    Option (Finset V) :=
  if h : ∀ x ∈ S, (M.step x a).isSome then
    some (S.attach.image fun x => (M.step x.1 a).get (h x.1 x.2))
  else
    none

/-- Careful word image of a subset `S : Finset V` in a partial DFA. -/
def PartialDFA.carefulEval [DecidableEq V] (M : PartialDFA V α) :
    Finset V → List α → Option (Finset V)
  | S, [] => some S
  | S, a :: t => (M.carefulStep S a).bind fun S' => M.carefulEval S' t

@[simp]
theorem PartialDFA.carefulEval_nil [DecidableEq V] (M : PartialDFA V α) (S : Finset V) :
    M.carefulEval S [] = some S := by
  rfl

@[simp]
theorem PartialDFA.carefulEval_cons [DecidableEq V] (M : PartialDFA V α) (S : Finset V)
    (a : α) (t : List α) :
    M.carefulEval S (a :: t) = (M.carefulStep S a).bind fun S' => M.carefulEval S' t := by
  rfl

theorem PartialDFA.carefulEval_append [DecidableEq V] (M : PartialDFA V α) (S : Finset V)
    (s t : List α) :
    M.carefulEval S (s ++ t) = (M.carefulEval S s).bind fun S' => M.carefulEval S' t := by
  induction s generalizing S with
  | nil => simp
  | cons a s ih =>
    simp only [List.cons_append, carefulEval_cons]
    cases M.carefulStep S a with
    | none => rfl
    | some S' => exact ih S'

theorem PartialDFA.carefulStep_eq_some_iff [DecidableEq V] (M : PartialDFA V α)
    (S T : Finset V) (a : α) :
    M.carefulStep S a = some T ↔
      (∀ x ∈ S, (M.step x a).isSome) ∧
      (∀ y : V, y ∈ T ↔ ∃ x ∈ S, M.step x a = some y) := by
  unfold PartialDFA.carefulStep
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      refine ⟨h, fun y => ?_⟩
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, (Option.some_get (h x hx)).symm⟩
      · rintro ⟨x, hx, hstep⟩
        exact ⟨x, hx, Option.some.inj (by rw [Option.some_get, hstep])⟩
    · rintro ⟨_, hmem⟩
      ext y
      rw [hmem y]
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, (Option.some_get (h x hx)).symm⟩
      · rintro ⟨x, hx, hstep⟩
        exact ⟨x, hx, Option.some.inj (by rw [Option.some_get, hstep])⟩
  · simp [h]

theorem PartialDFA.carefulStep_mono [DecidableEq V] (M : PartialDFA V α) {S₁ S₂ T₂ : Finset V}
    {a : α} (hsub : S₁ ⊆ S₂) (hstep : M.carefulStep S₂ a = some T₂) :
    ∃ T₁ : Finset V, M.carefulStep S₁ a = some T₁ ∧ T₁ ⊆ T₂ := by
  obtain ⟨hdef, hmem₂⟩ := (M.carefulStep_eq_some_iff S₂ T₂ a).mp hstep
  have hdef₁ : ∀ x ∈ S₁, (M.step x a).isSome := fun x hx => hdef x (hsub hx)
  refine ⟨S₁.attach.image fun x => (M.step x.1 a).get (hdef₁ x.1 x.2), ?_, ?_⟩
  · unfold PartialDFA.carefulStep
    split_ifs
    rfl
  · intro y hy
    obtain ⟨⟨x, hx⟩, -, rfl⟩ := Finset.mem_image.mp hy
    exact (hmem₂ _).mpr ⟨x, hsub hx, (Option.some_get (hdef₁ x hx)).symm⟩

theorem PartialDFA.carefulStep_nonempty [DecidableEq V] (M : PartialDFA V α) {S T : Finset V}
    {a : α} (hne : S.Nonempty) (hstep : M.carefulStep S a = some T) : T.Nonempty := by
  obtain ⟨hdef, hmem⟩ := (M.carefulStep_eq_some_iff S T a).mp hstep
  obtain ⟨x, hx⟩ := hne
  exact ⟨(M.step x a).get (hdef x hx), (hmem _).mpr ⟨x, hx, (Option.some_get _).symm⟩⟩

theorem PartialDFA.carefulEval_eq_some_iff [DecidableEq V] (M : PartialDFA V α)
    (S T : Finset V) (s : List α) :
    M.carefulEval S s = some T ↔
      (∀ x ∈ S, (M.evalFrom x s).isSome) ∧
      (∀ y : V, y ∈ T ↔ ∃ x ∈ S, M.evalFrom x s = some y) := by
  induction s generalizing S with
  | nil =>
    simp only [carefulEval_nil, Option.some.injEq, evalFrom_nil, Option.isSome_some,
      implies_true, true_and]
    constructor
    · rintro rfl y
      simp
    · intro h
      ext y
      simpa using (h y).symm
  | cons a s ih =>
    simp only [carefulEval_cons]
    constructor
    · intro h
      cases hst : M.carefulStep S a with
      | none => rw [hst] at h; simp at h
      | some S' =>
        rw [hst, Option.bind_some] at h
        obtain ⟨hdef₁, hmem₁⟩ := (M.carefulStep_eq_some_iff S S' a).mp hst
        obtain ⟨hdef₂, hmem₂⟩ := (ih S').mp h
        refine ⟨fun x hx => ?_, fun y => ?_⟩
        · have hx' : (M.step x a).get (hdef₁ x hx) ∈ S' :=
            (hmem₁ _).mpr ⟨x, hx, (Option.some_get _).symm⟩
          have hstep_eq : M.step x a = some ((M.step x a).get (hdef₁ x hx)) :=
            (Option.some_get _).symm
          rw [evalFrom_cons, hstep_eq, Option.bind_some]
          exact hdef₂ _ hx'
        · rw [hmem₂ y]
          constructor
          · rintro ⟨z, hz, hev⟩
            obtain ⟨x, hx, hstep_x⟩ := (hmem₁ z).mp hz
            exact ⟨x, hx, by rw [evalFrom_cons, hstep_x, Option.bind_some, hev]⟩
          · rintro ⟨x, hx, hev⟩
            rw [evalFrom_cons] at hev
            cases hstep_x : M.step x a with
            | none => rw [hstep_x] at hev; simp at hev
            | some z =>
              rw [hstep_x, Option.bind_some] at hev
              exact ⟨z, (hmem₁ z).mpr ⟨x, hx, hstep_x⟩, hev⟩
    · rintro ⟨hdef, hmem⟩
      have hdef₁ : ∀ x ∈ S, (M.step x a).isSome := fun x hx => by
        have h1 := hdef x hx
        rw [evalFrom_cons] at h1
        cases hstep_x : M.step x a with
        | none => rw [hstep_x] at h1; simp at h1
        | some z => simp
      let S' : Finset V := S.attach.image fun x => (M.step x.1 a).get (hdef₁ x.1 x.2)
      have hst : M.carefulStep S a = some S' := by
        unfold PartialDFA.carefulStep
        split_ifs
        rfl
      obtain ⟨_, hmem₁⟩ := (M.carefulStep_eq_some_iff S S' a).mp hst
      rw [hst, Option.bind_some]
      apply (ih S').mpr
      refine ⟨fun z hz => ?_, fun y => ?_⟩
      · obtain ⟨x, hx, hstep_x⟩ := (hmem₁ z).mp hz
        have h1 := hdef x hx
        rwa [evalFrom_cons, hstep_x, Option.bind_some] at h1
      · rw [hmem y]
        constructor
        · rintro ⟨x, hx, hev⟩
          rw [evalFrom_cons] at hev
          cases hstep_x : M.step x a with
          | none => rw [hstep_x] at hev; simp at hev
          | some z =>
            rw [hstep_x, Option.bind_some] at hev
            exact ⟨z, (hmem₁ z).mpr ⟨x, hx, hstep_x⟩, hev⟩
        · rintro ⟨z, hz, hev⟩
          obtain ⟨x, hx, hstep_x⟩ := (hmem₁ z).mp hz
          exact ⟨x, hx, by rw [evalFrom_cons, hstep_x, Option.bind_some, hev]⟩

theorem PartialDFA.carefulEval_mono [DecidableEq V] (M : PartialDFA V α) {S₁ S₂ T₂ : Finset V}
    {s : List α} (hsub : S₁ ⊆ S₂) (hev : M.carefulEval S₂ s = some T₂) :
    ∃ T₁ : Finset V, M.carefulEval S₁ s = some T₁ ∧ T₁ ⊆ T₂ := by
  induction s generalizing S₁ S₂ with
  | nil =>
    simp only [carefulEval_nil, Option.some.injEq] at hev ⊢
    exact ⟨S₁, rfl, hev ▸ hsub⟩
  | cons a s ih =>
    simp only [carefulEval_cons] at hev ⊢
    cases hst₂ : M.carefulStep S₂ a with
    | none => rw [hst₂] at hev; simp at hev
    | some S₂' =>
      rw [hst₂, Option.bind_some] at hev
      obtain ⟨S₁', hst₁, hsub'⟩ := M.carefulStep_mono hsub hst₂
      rw [hst₁, Option.bind_some]
      exact ih hsub' hev

theorem PartialDFA.carefulEval_nonempty [DecidableEq V] (M : PartialDFA V α) {S T : Finset V}
    {s : List α} (hne : S.Nonempty) (hev : M.carefulEval S s = some T) : T.Nonempty := by
  induction s generalizing S with
  | nil =>
    simp only [carefulEval_nil, Option.some.injEq] at hev
    exact hev ▸ hne
  | cons a s ih =>
    simp only [carefulEval_cons] at hev
    cases hst : M.carefulStep S a with
    | none => rw [hst] at hev; simp at hev
    | some S' =>
      rw [hst, Option.bind_some] at hev
      exact ih (M.carefulStep_nonempty hne hst) hev

theorem PartialDFA.isSynchronizingWord_iff_carefulEval_card_one [Fintype V] [DecidableEq V]
    [Nonempty V] (M : PartialDFA V α) (s : List α) :
    M.IsSynchronizingWord s ↔
      s ≠ [] ∧ ∃ T : Finset V, M.carefulEval Finset.univ s = some T ∧ T.card = 1 := by
  constructor
  · intro hs
    obtain ⟨hs_ne, q, hq⟩ := (M.isSynchronizingWord_iff s).mp hs
    refine ⟨hs_ne, {q}, (M.carefulEval_eq_some_iff Finset.univ {q} s).mpr ⟨?_, ?_⟩,
      Finset.card_singleton q⟩
    · intro x _
      simp [hq x]
    · intro y
      simp only [Finset.mem_singleton, Finset.mem_univ, true_and]
      constructor
      · rintro rfl
        obtain ⟨x₀⟩ := ‹Nonempty V›
        exact ⟨x₀, hq x₀⟩
      · rintro ⟨x, hx⟩
        exact Option.some.inj (hx.symm.trans (hq x))
  · rintro ⟨hs_ne, T, hev, hcard⟩
    obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hcard
    obtain ⟨hdef, hmem⟩ := (M.carefulEval_eq_some_iff Finset.univ {q} s).mp hev
    refine (M.isSynchronizingWord_iff s).mpr ⟨hs_ne, q, fun x => ?_⟩
    have hx_def : (M.evalFrom x s).isSome := hdef x (Finset.mem_univ x)
    set y := (M.evalFrom x s).get hx_def
    have hy_eq : M.evalFrom x s = some y := (Option.some_get hx_def).symm
    have hy_mem : y ∈ ({q} : Finset V) := (hmem y).mpr ⟨x, Finset.mem_univ x, hy_eq⟩
    rw [Finset.mem_singleton.mp hy_mem] at hy_eq
    exact hy_eq

theorem PartialDFA.carefulEval_ofFLTS [DecidableEq V] (A : Cslib.FLTS V α)
    (S : Finset V) (s : List α) :
    (PartialDFA.ofFLTS A).carefulEval S s = some (S.image fun x => A.mtr x s) := by
  apply ((PartialDFA.ofFLTS A).carefulEval_eq_some_iff S _ s).mpr
  refine ⟨fun x _ => by simp [PartialDFA.evalFrom_ofFLTS], fun y => ?_⟩
  simp [PartialDFA.evalFrom_ofFLTS]

end CarefulSubset

/-! ### Transition (syntactic) semigroup of a partial DFA -/

section TransitionSemigroup

variable {V : Type u} {α : Type w}

/-- The finite transition (syntactic) semigroup `N` of a partial DFA (`main.tex:169, 233`),
consisting of all partial state transformations induced by nonempty words `u ∈ Σ⁺`. -/
noncomputable def PartialDFA.transitionSemigroup [Fintype V] (M : PartialDFA V α) :
    Finset (V → Option V) := by
  classical
  exact Finset.univ.filter fun f => ∃ u : List α, u ≠ [] ∧ ∀ x : V, M.evalFrom x u = f x

theorem PartialDFA.mem_transitionSemigroup_iff [Fintype V] (M : PartialDFA V α)
    (f : V → Option V) :
    f ∈ M.transitionSemigroup ↔ ∃ u : List α, u ≠ [] ∧ ∀ x : V, M.evalFrom x u = f x := by
  classical
  simp [PartialDFA.transitionSemigroup]

/-- Closure of `transitionSemigroup` under Kleisli composition of partial transformations. -/
theorem PartialDFA.transitionSemigroup_comp_mem [Fintype V] (M : PartialDFA V α)
    {f g : V → Option V} (hf : f ∈ M.transitionSemigroup) (hg : g ∈ M.transitionSemigroup) :
    (fun x => (f x).bind g) ∈ M.transitionSemigroup := by
  obtain ⟨u, hu_ne, hu⟩ := (M.mem_transitionSemigroup_iff f).mp hf
  obtain ⟨v, _, hv⟩ := (M.mem_transitionSemigroup_iff g).mp hg
  refine (M.mem_transitionSemigroup_iff _).mpr ⟨u ++ v, List.append_ne_nil_of_left_ne_nil hu_ne v,
    fun x => ?_⟩
  rw [M.evalFrom_append, hu x]
  cases f x with
  | none => rfl
  | some y => exact hv y

/-- Every single-letter transition belongs to `transitionSemigroup`. -/
theorem PartialDFA.step_mem_transitionSemigroup [Fintype V] (M : PartialDFA V α) (a : α) :
    (fun x => M.step x a) ∈ M.transitionSemigroup :=
  (M.mem_transitionSemigroup_iff _).mpr ⟨[a], List.cons_ne_nil a [], fun x => by
    simp [PartialDFA.evalFrom_cons]⟩

/-- Any synchronizing partial DFA admits a minimal-length synchronizing word whose length is at
most `|N|`, the size of its transition semigroup. -/
theorem PartialDFA.exists_syncWord_length_le_transitionSemigroup [Fintype V]
    (M : PartialDFA V α) (hsync : ∃ s : List α, M.IsSynchronizingWord s) :
    ∃ u : List α, M.IsSynchronizingWord u ∧
      (∀ w : List α, M.IsSynchronizingWord w → u.length ≤ w.length) ∧
      u.length ≤ M.transitionSemigroup.card := by
  classical
  have hex_len : ∃ n : ℕ, ∃ w : List α, M.IsSynchronizingWord w ∧ w.length = n := by
    obtain ⟨s, hs⟩ := hsync
    exact ⟨s.length, s, hs, rfl⟩
  let m := Nat.find hex_len
  obtain ⟨u, hu_sync, hu_len⟩ := Nat.find_spec hex_len
  have hu_min : ∀ w : List α, M.IsSynchronizingWord w → u.length ≤ w.length := fun w hw => by
    rw [hu_len]
    exact Nat.find_min' hex_len ⟨w, hw, rfl⟩
  refine ⟨u, hu_sync, hu_min, ?_⟩
  let φ : Fin u.length → V → Option V := fun i x => M.evalFrom x (u.take (i.val + 1))
  have hmem : ∀ i : Fin u.length, φ i ∈ M.transitionSemigroup := fun i =>
    (M.mem_transitionSemigroup_iff _).mpr ⟨u.take (i.val + 1), by
      intro hnil
      have hlen : (u.take (i.val + 1)).length = 0 := by simp [hnil]
      rw [List.length_take] at hlen
      omega, fun _ => rfl⟩
  have hinj : Function.Injective φ := by
    intro i j hij
    by_contra hne
    have hlt_or : i.val < j.val ∨ j.val < i.val := Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    have hcontra : ∀ a b : Fin u.length, a.val < b.val → φ a = φ b → False := by
      intro a b hab hfab
      let u' := u.take (a.val + 1) ++ u.drop (b.val + 1)
      have hu'_ne : u' ≠ [] := by
        intro hnil
        have hlen : u'.length = 0 := by simp [hnil]
        simp only [u', List.length_append, List.length_take] at hlen
        omega
      obtain ⟨_, q, hq⟩ := (M.isSynchronizingWord_iff u).mp hu_sync
      have hu'_sync : M.IsSynchronizingWord u' := (M.isSynchronizingWord_iff u').mpr ⟨hu'_ne, q,
        fun x => by
        rw [M.evalFrom_append]
        have heq_x : M.evalFrom x (u.take (a.val + 1)) = M.evalFrom x (u.take (b.val + 1)) :=
          congrFun hfab x
        rw [heq_x, ← M.evalFrom_append, List.take_append_drop]
        exact hq x⟩
      have hlen_lt : u'.length < u.length := by
        simp only [u', List.length_append, List.length_take, List.length_drop]
        omega
      have := hu_min u' hu'_sync
      omega
    rcases hlt_or with h | h
    · exact hcontra i j h hij
    · exact hcontra j i h hij.symm
  let img : Finset (V → Option V) := Finset.univ.image φ
  have hsub : img ⊆ M.transitionSemigroup := by
    intro f hf
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hf
    exact hmem i
  calc u.length = Fintype.card (Fin u.length) := (Fintype.card_fin _).symm
    _ = img.card := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ M.transitionSemigroup.card := Finset.card_le_card hsub

end TransitionSemigroup

/-! ### Subset-pruning BFS algorithm for minimal synchronizing words -/

section MinimalSyncWordBFS

variable {V : Type u} {α : Type w}

/-- A node in the BFS subset sequence (`main.tex:190-197`, `219-223`), storing the reachable state
subset `S_{v_i}`, the witness word `u` achieving `S_{v_i}`, and parent-pointer / letter links. -/
@[ext]
structure BFSNode (V : Type u) (α : Type w) where
  /-- Reachable state subset `S_{v_i}` (bitvector of states). -/
  subset : Finset V
  /-- Path word `u` reaching `subset` from `univ`. -/
  word : List α
  /-- Index of the predecessor vector in the sequence (`none` for `v_0`). -/
  parent : Option ℕ
  /-- Letter creating this vector from its predecessor (`none` for `v_0`). -/
  lastLetter : Option α

/-- Mutable state of the subset-pruning BFS (`main.tex:188-228`), tracking the retained vector
sequence, expansion cursor, and exact number of subset-inclusion comparisons performed. -/
@[ext]
structure BFSState (V : Type u) (α : Type w) where
  /-- Sequence of retained vectors `v_0, v_1, ...` in insertion (nondecreasing length) order. -/
  seq : List (BFSNode V α)
  /-- Index `i` of the next vector `v_i` to expand. -/
  cursor : ℕ
  /-- Exact number of subset-inclusion vector comparisons performed so far. -/
  comparisons : ℕ

/-- Prefix state subsets `Γ s_j` (`0 ≤ j ≤ |s|`) of an initial synchronizing word `s`
(`main.tex:176-177`). -/
def prefixSubsets [Fintype V] [DecidableEq V] (M : PartialDFA V α) (s : List α) :
    List (Finset V) :=
  (List.range (s.length + 1)).map fun j =>
    (M.carefulEval Finset.univ (s.take j)).getD Finset.univ

theorem prefixSubsets_length [Fintype V] [DecidableEq V] (M : PartialDFA V α) (s : List α) :
    (prefixSubsets M s).length = s.length + 1 := by
  simp [prefixSubsets]

theorem prefixSubsets_getElem_of_isSynchronizingWord [Fintype V] [DecidableEq V]
    (M : PartialDFA V α) {s : List α} (hs : M.IsSynchronizingWord s)
    {j : ℕ} (hj : j < (prefixSubsets M s).length) :
    M.carefulEval Finset.univ (s.take j) = some (prefixSubsets M s)[j] := by
  have hj_le : j ≤ s.length := by
    rw [prefixSubsets_length] at hj; omega
  obtain ⟨_, q, hq⟩ := (M.isSynchronizingWord_iff s).mp hs
  have hdef : ∀ x ∈ (Finset.univ : Finset V), (M.evalFrom x (s.take j)).isSome := by
    intro x _
    have h1 := hq x
    rw [← List.take_append_drop j s, M.evalFrom_append] at h1
    cases htk : M.evalFrom x (s.take j) with
    | none => rw [htk] at h1; simp at h1
    | some _ => simp
  let T : Finset V := Finset.univ.image fun x =>
    (M.evalFrom x (s.take j)).get (hdef x (Finset.mem_univ x))
  have hev : M.carefulEval Finset.univ (s.take j) = some T := by
    apply (M.carefulEval_eq_some_iff Finset.univ T (s.take j)).mpr
    refine ⟨hdef, fun y => ?_⟩
    simp only [T, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, (Option.some_get (hdef x (Finset.mem_univ x))).symm⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, Option.some.inj (by rw [Option.some_get, hx])⟩
  have hget : (prefixSubsets M s)[j] = T := by
    simp [prefixSubsets, hev]
  rw [hget]
  exact hev

/-- Expand a single candidate transition `(parentIdx, parentNode, a)` against the current BFS
sequence and prefix subsets (`main.tex:199-210`). -/
def bfsTryLetter [DecidableEq V] (M : PartialDFA V α) (pref : List (Finset V)) (L : ℕ)
    (parentIdx : ℕ) (parentNode : BFSNode V α) (st : BFSState V α) (a : α) :
    BFSState V α :=
  match M.carefulStep parentNode.subset a with
  | none => st
  | some S' =>
    let len' := parentNode.word.length + 1
    if L < len' then
      st
    else
      let prefSlice := pref.take len'
      let cmp := st.seq.length + prefSlice.length
      let prunedBySeq := st.seq.any fun w => decide (w.subset ⊆ S')
      let prunedByPref := prefSlice.any fun P => decide (P ⊆ S')
      if prunedBySeq || prunedByPref then
        { st with comparisons := st.comparisons + cmp }
      else
        { st with
          seq := st.seq ++ [⟨S', parentNode.word ++ [a], some parentIdx, some a⟩]
          comparisons := st.comparisons + cmp }

/-- Expand the vector `v_i` at `st.cursor` across all letters of `alphabet` (`main.tex:190-212`). -/
def bfsStep [DecidableEq V] (M : PartialDFA V α) (alphabet : List α) (pref : List (Finset V))
    (L : ℕ) (st : BFSState V α) : BFSState V α :=
  if h : st.cursor < st.seq.length then
    let vi := st.seq[st.cursor]
    let st' := alphabet.foldl (bfsTryLetter M pref L st.cursor vi) st
    { st' with cursor := st.cursor + 1 }
  else
    st

/-- Initial BFS state containing `v_0` representing all states of `Γ` (`main.tex:188-190`). -/
def bfsInit [Fintype V] : BFSState V α where
  seq := [⟨Finset.univ, [], none, none⟩]
  cursor := 0
  comparisons := 0

/-- Final BFS state obtained by running `bfsStep` to completion (`2 ^ |V| + 1` steps suffice because
retained subsets are pairwise distinct). -/
def runMinimalSyncWordBFS [Fintype V] [DecidableEq V] (M : PartialDFA V α)
    (alphabet : List α) (s : List α) : BFSState V α :=
  (bfsStep M alphabet (prefixSubsets M s) s.length)^[2 ^ Fintype.card V + 1] bfsInit

/-- The Section 2.1 algorithm (`main.tex:166-235`): on a 1-state automaton returns a single
defined letter `[a]`, and on any automaton with at least `2` states returns the word of the first
nonempty vector in the BFS sequence whose subset has cardinality `1`. -/
def minimalSyncWordBFS [Fintype V] [DecidableEq V] (M : PartialDFA V α)
    (alphabet : List α) (s : List α) : Option (List α) :=
  if Fintype.card V = 1 then
    (alphabet.find? fun a => (M.carefulStep Finset.univ a).isSome).map fun a => [a]
  else
    let final := runMinimalSyncWordBFS M alphabet s
    (final.seq.find? fun v => decide (v.subset.card = 1 ∧ v.word ≠ [])).map BFSNode.word

/-! #### Invariants of the subset-pruning BFS -/

private structure BFSInv [Fintype V] [DecidableEq V] (M : PartialDFA V α) (alphabet : List α)
    (pref : List (Finset V)) (L : ℕ) (st : BFSState V α) : Prop where
  nonempty : 0 < st.seq.length
  head_init : st.seq[0]'nonempty = ⟨Finset.univ, [], none, none⟩
  cursor_le : st.cursor ≤ st.seq.length
  sound : ∀ v ∈ st.seq,
    M.carefulEval Finset.univ v.word = some v.subset ∧ v.word.length ≤ L
  tail_ne_nil : ∀ i (hi : i < st.seq.length), 0 < i → st.seq[i].word ≠ []
  parent_link : ∀ i (hi : i < st.seq.length), 0 < i →
    ∃ p a, p < st.cursor ∧ ∃ hp : p < st.seq.length,
      st.seq[i].parent = some p ∧ st.seq[i].lastLetter = some a ∧
      st.seq[i].word = st.seq[p].word ++ [a]
  sorted : (st.seq.map fun v => v.word.length).Pairwise (· ≤ ·)
  no_subsumption : ∀ i j (hi : i < st.seq.length) (hj : j < st.seq.length),
    i < j → ¬ (st.seq[i].subset ⊆ st.seq[j].subset)
  expanded : ∀ i, i < st.cursor → ∀ (hilen : i < st.seq.length),
    ∀ a ∈ alphabet, ∀ S' : Finset V,
      M.carefulStep st.seq[i].subset a = some S' →
      st.seq[i].word.length + 1 ≤ L →
      (∃ w ∈ st.seq, w.word.length ≤ st.seq[i].word.length + 1 ∧ w.subset ⊆ S') ∨
      (∃ j < st.seq[i].word.length + 1, ∃ hj : j < pref.length, pref[j] ⊆ S')

private theorem bfsInv_seq_card_le_transitionSemigroup [Fintype V] [DecidableEq V]
    {M : PartialDFA V α} {alphabet : List α} {pref : List (Finset V)} {L : ℕ}
    {st : BFSState V α} (hinv : BFSInv M alphabet pref L st) :
    st.seq.length ≤ M.transitionSemigroup.card + 1 := by
  classical
  have hnodup : ∀ i j (hi : i < st.seq.length) (hj : j < st.seq.length),
      st.seq[i].subset = st.seq[j].subset → i = j := by
    intro i j hi hj heq
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hinv.no_subsumption i j hi hj hlt (by rw [heq])
    · exact hinv.no_subsumption j i hj hi hgt (by rw [heq])
  let k := st.seq.length - 1
  let φ : Fin k → V → Option V := fun i x =>
    M.evalFrom x (st.seq[i.val + 1]'(by omega)).word
  have hmem : ∀ i : Fin k, φ i ∈ M.transitionSemigroup := fun i =>
    (M.mem_transitionSemigroup_iff _).mpr
      ⟨(st.seq[i.val + 1]'(by omega)).word, hinv.tail_ne_nil (i.val + 1) (by omega) (by omega),
        fun _ => rfl⟩
  have hinj : Function.Injective φ := by
    intro i j hij
    have hi : i.val + 1 < st.seq.length := by omega
    have hj : j.val + 1 < st.seq.length := by omega
    have hev_i := (hinv.sound _ (List.getElem_mem hi)).1
    have hev_j := (hinv.sound _ (List.getElem_mem hj)).1
    have hsub_eq : st.seq[i.val + 1].subset = st.seq[j.val + 1].subset := by
      ext y
      rw [((M.carefulEval_eq_some_iff _ _ _).mp hev_i).2 y,
        ((M.carefulEval_eq_some_iff _ _ _).mp hev_j).2 y]
      constructor
      · rintro ⟨x, hx, h1⟩
        exact ⟨x, hx, (congrFun hij x).symm.trans h1⟩
      · rintro ⟨x, hx, h1⟩
        exact ⟨x, hx, (congrFun hij x).trans h1⟩
    have := hnodup (i.val + 1) (j.val + 1) hi hj hsub_eq
    exact Fin.ext (by omega)
  let img : Finset (V → Option V) := Finset.univ.image φ
  have hsub : img ⊆ M.transitionSemigroup := by
    intro f hf
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hf
    exact hmem i
  have hkle : k ≤ M.transitionSemigroup.card := by
    calc k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
      _ = img.card := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
      _ ≤ M.transitionSemigroup.card := Finset.card_le_card hsub
  have hpos := hinv.nonempty
  omega

private theorem bfsInv_seq_card_le_pow [Fintype V] [DecidableEq V]
    {M : PartialDFA V α} {alphabet : List α} {pref : List (Finset V)} {L : ℕ}
    {st : BFSState V α} (hinv : BFSInv M alphabet pref L st) :
    st.seq.length ≤ 2 ^ Fintype.card V := by
  let φ : Fin st.seq.length → Finset V := fun i => st.seq[i.val].subset
  have hinj : Function.Injective φ := by
    intro i j hij
    dsimp only [φ] at hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hinv.no_subsumption i.val j.val i.isLt j.isLt hlt (by rw [hij])
    · exact hinv.no_subsumption j.val i.val j.isLt i.isLt hgt (by rw [hij])
  calc st.seq.length = Fintype.card (Fin st.seq.length) := (Fintype.card_fin _).symm
    _ ≤ Fintype.card (Finset V) := Fintype.card_le_of_injective φ hinj
    _ = 2 ^ Fintype.card V := Fintype.card_finset

private theorem bfsInv_init [Fintype V] [DecidableEq V] (M : PartialDFA V α) (alphabet : List α)
    (pref : List (Finset V)) (L : ℕ) :
    BFSInv M alphabet pref L (bfsInit (V := V) (α := α)) where
  nonempty := by simp [bfsInit]
  head_init := by simp [bfsInit]
  cursor_le := by simp [bfsInit]
  sound := by
    intro v hv
    simp only [bfsInit, List.mem_singleton] at hv
    subst hv
    simp
  tail_ne_nil := by
    intro i hi hpos
    simp only [bfsInit, List.length_singleton] at hi
    omega
  parent_link := by
    intro i hi hpos
    simp only [bfsInit, List.length_singleton] at hi
    omega
  sorted := by simp [bfsInit]
  no_subsumption := by
    intro i j hi hj hlt
    simp only [bfsInit, List.length_singleton] at hi hj
    omega
  expanded := by
    intro i hi
    simp only [bfsInit] at hi
    omega

private theorem pairwise_le_getElem {l : List ℕ} (h : l.Pairwise (· ≤ ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i ≤ j) :
    l[i] ≤ l[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp h) i j hi hj hlt

private theorem bfsTryLetter_step_props [DecidableEq V]
    {M : PartialDFA V α} {pref : List (Finset V)} {L : ℕ}
    {parentIdx : ℕ} {parentNode : BFSNode V α} {st : BFSState V α} (a : α)
    (hp_bound : ∀ v ∈ st.seq, v.word.length ≤ parentNode.word.length + 1)
    (hsorted : (st.seq.map fun v => v.word.length).Pairwise (· ≤ ·))
    (hnosub : ∀ i j (hi : i < st.seq.length) (hj : j < st.seq.length),
      i < j → ¬ (st.seq[i].subset ⊆ st.seq[j].subset)) :
    let st' := bfsTryLetter M pref L parentIdx parentNode st a
    (∃ ext : List (BFSNode V α), st'.seq = st.seq ++ ext ∧
      (ext = [] ∨ ∃ S' : Finset V, M.carefulStep parentNode.subset a = some S' ∧
        parentNode.word.length + 1 ≤ L ∧
        ext = [⟨S', parentNode.word ++ [a], some parentIdx, some a⟩])) ∧
    st'.cursor = st.cursor ∧
    st'.comparisons ≤
      st.comparisons + st.seq.length + min (parentNode.word.length + 1) pref.length ∧
    (∀ v ∈ st'.seq, v.word.length ≤ parentNode.word.length + 1) ∧
    (st'.seq.map fun v => v.word.length).Pairwise (· ≤ ·) ∧
    (∀ i j (hi : i < st'.seq.length) (hj : j < st'.seq.length),
      i < j → ¬ (st'.seq[i].subset ⊆ st'.seq[j].subset)) ∧
    (∀ S' : Finset V, M.carefulStep parentNode.subset a = some S' →
      parentNode.word.length + 1 ≤ L →
      (∃ w ∈ st'.seq, w.word.length ≤ parentNode.word.length + 1 ∧ w.subset ⊆ S') ∨
      (∃ j < parentNode.word.length + 1, ∃ hj : j < pref.length, pref[j] ⊆ S')) := by
  dsimp only [bfsTryLetter]
  cases hstep : M.carefulStep parentNode.subset a with
  | none =>
    dsimp only
    refine ⟨⟨[], by simp, Or.inl rfl⟩, rfl, by omega, hp_bound, hsorted, hnosub, ?_⟩
    intro S' hS'
    simp at hS'
  | some S' =>
    dsimp only
    split_ifs with hL hpruned
    · refine ⟨⟨[], by simp, Or.inl rfl⟩, rfl, by omega, hp_bound, hsorted, hnosub, ?_⟩
      intro _ _ hle
      omega
    · refine ⟨⟨[], by simp, Or.inl rfl⟩, rfl, ?_, hp_bound, hsorted, hnosub, ?_⟩
      · simp only [List.length_take]; omega
      · intro S'' hS'' _
        have hEq : S'' = S' := (Option.some.inj hS'').symm
        subst hEq
        simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hpruned
        rcases hpruned with ⟨w, hw_mem, hw_sub⟩ | ⟨P, hP_mem, hP_sub⟩
        · exact Or.inl ⟨w, hw_mem, hp_bound w hw_mem, hw_sub⟩
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hP_mem
          have hj_len : j < min (parentNode.word.length + 1) pref.length := by
            simpa [List.length_take] using hj
          rw [List.getElem_take] at hP_sub
          exact Or.inr ⟨j, lt_of_lt_of_le hj_len (Nat.min_le_left _ _),
            lt_of_lt_of_le hj_len (Nat.min_le_right _ _), hP_sub⟩
    · have hnot_seq : ∀ w ∈ st.seq, ¬ (w.subset ⊆ S') := by
        intro w hw hsub
        apply hpruned
        simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
        exact Or.inl ⟨w, hw, hsub⟩
      let newNode : BFSNode V α := ⟨S', parentNode.word ++ [a], some parentIdx, some a⟩
      refine ⟨⟨[newNode], rfl, Or.inr ⟨S', rfl, by omega, rfl⟩⟩, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_take]; omega
      · intro v hv
        simp only [List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact hp_bound v hv
        · simp
      · rw [List.map_append, List.pairwise_append]
        refine ⟨hsorted, by simp, fun x hx y hy => ?_⟩
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
        simp only [List.map_singleton, List.mem_singleton] at hy
        subst hy
        simpa [newNode] using hp_bound v hv
      · intro i j hi hj hij
        simp only [List.length_append, List.length_singleton] at hi hj
        by_cases hj_old : j < st.seq.length
        · have hi_old : i < st.seq.length := lt_trans hij hj_old
          rw [List.getElem_append_left hi_old, List.getElem_append_left hj_old]
          exact hnosub i j hi_old hj_old hij
        · have hj_eq : j = st.seq.length := by omega
          have hi_old : i < st.seq.length := by omega
          rw [List.getElem_append_left hi_old]
          subst hj_eq
          rw [List.getElem_append_right le_rfl]
          simpa [newNode] using hnot_seq st.seq[i] (List.getElem_mem hi_old)
      · intro S'' hS'' _
        have hEq : S'' = S' := (Option.some.inj hS'').symm
        subst hEq
        exact Or.inl ⟨newNode, List.mem_append_right _ (List.mem_singleton_self _),
          by simp [newNode], Finset.Subset.rfl⟩

private theorem bfsStep_preserves_inv [Fintype V] [DecidableEq V]
    {M : PartialDFA V α} {alphabet : List α} {pref : List (Finset V)} {L : ℕ}
    {st : BFSState V α} (hinv : BFSInv M alphabet pref L st) :
    BFSInv M alphabet pref L (bfsStep M alphabet pref L st) := by
  unfold bfsStep
  split_ifs with hcur
  · let vi := st.seq[st.cursor]
    have hvi_sound : M.carefulEval Finset.univ vi.word = some vi.subset :=
      (hinv.sound vi (List.getElem_mem hcur)).1
    have hbound_init : ∀ v ∈ st.seq, v.word.length ≤ vi.word.length + 1 := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      by_cases hj0 : j = 0
      · subst hj0
        have := hinv.head_init
        rw [this]; simp
      · obtain ⟨p, a, hp_lt, hp_len, _, _, hword⟩ := hinv.parent_link j hj (Nat.pos_of_ne_zero hj0)
        rw [hword, List.length_append, List.length_singleton]
        have hle : st.seq[p].word.length ≤ vi.word.length := by
          have h1 := pairwise_le_getElem hinv.sorted (i := p) (j := st.cursor)
            (by simpa using hp_len) (by simpa using hcur) (le_of_lt hp_lt)
          simpa [vi] using h1
        omega
    -- Induction along the fold over `alphabet`.
    suffices hfold : ∀ (as : List α) (cur : BFSState V α),
        (∃ ext : List (BFSNode V α), cur.seq = st.seq ++ ext ∧
          ∀ v ∈ ext, v.word.length ≤ L ∧ M.carefulEval Finset.univ v.word = some v.subset ∧
            v.word ≠ [] ∧ ∃ a : α, v.parent = some st.cursor ∧ v.lastLetter = some a ∧
              v.word = vi.word ++ [a]) →
        cur.cursor = st.cursor →
        (∀ v ∈ cur.seq, v.word.length ≤ vi.word.length + 1) →
        (cur.seq.map fun v => v.word.length).Pairwise (· ≤ ·) →
        (∀ i j (hi : i < cur.seq.length) (hj : j < cur.seq.length),
          i < j → ¬ (cur.seq[i].subset ⊆ cur.seq[j].subset)) →
        let res := as.foldl (bfsTryLetter M pref L st.cursor vi) cur
        (∃ ext : List (BFSNode V α), res.seq = st.seq ++ ext ∧
          ∀ v ∈ ext, v.word.length ≤ L ∧ M.carefulEval Finset.univ v.word = some v.subset ∧
            v.word ≠ [] ∧ ∃ a : α, v.parent = some st.cursor ∧ v.lastLetter = some a ∧
              v.word = vi.word ++ [a]) ∧
        res.cursor = st.cursor ∧
        (res.seq.map fun v => v.word.length).Pairwise (· ≤ ·) ∧
        (∀ i j (hi : i < res.seq.length) (hj : j < res.seq.length),
          i < j → ¬ (res.seq[i].subset ⊆ res.seq[j].subset)) ∧
        (∀ a ∈ as, ∀ S' : Finset V,
          M.carefulStep vi.subset a = some S' → vi.word.length + 1 ≤ L →
          (∃ w ∈ res.seq, w.word.length ≤ vi.word.length + 1 ∧ w.subset ⊆ S') ∨
          (∃ j < vi.word.length + 1, ∃ hj : j < pref.length, pref[j] ⊆ S')) by
      obtain ⟨⟨ext, hseq_eq, hext⟩, _, hsorted', hnosub', hexp_cur⟩ :=
        hfold alphabet st ⟨[], by simp, by simp⟩ rfl hbound_init hinv.sorted hinv.no_subsumption
      let res := alphabet.foldl (bfsTryLetter M pref L st.cursor vi) st
      change BFSInv M alphabet pref L { res with cursor := st.cursor + 1 }
      have hseq_eq' : res.seq = st.seq ++ ext := hseq_eq
      have hlen_ge : st.seq.length ≤ res.seq.length := by
        rw [hseq_eq', List.length_append]; omega
      have hne' : 0 < res.seq.length := lt_of_lt_of_le hinv.nonempty hlen_ge
      have hget_left : ∀ j (hj : j < st.seq.length),
          res.seq[j]'(lt_of_lt_of_le hj hlen_ge) = st.seq[j] := fun j hj => by
        simp only [hseq_eq', List.getElem_append_left hj]
      refine
        { nonempty := hne'
          head_init := (hget_left 0 hinv.nonempty).trans hinv.head_init
          cursor_le := by dsimp only; omega
          sound := by
            intro v hv
            rw [hseq_eq', List.mem_append] at hv
            rcases hv with hv | hv
            · exact hinv.sound v hv
            · obtain ⟨hl, hev, _⟩ := hext v hv
              exact ⟨hev, hl⟩
          tail_ne_nil := by
            intro i hi hpos
            by_cases hi_old : i < st.seq.length
            · rw [hget_left i hi_old]; exact hinv.tail_ne_nil i hi_old hpos
            · have hv_mem : res.seq[i] ∈ ext := by
                have h1 : res.seq[i] = ext[i - st.seq.length]'(by
                    rw [hseq_eq', List.length_append] at hi; omega) := by
                  simp only [hseq_eq', List.getElem_append_right (Nat.le_of_not_lt hi_old)]
                rw [h1]; exact List.getElem_mem _
              exact (hext _ hv_mem).2.2.1
          parent_link := by
            intro i hi hpos
            by_cases hi_old : i < st.seq.length
            · have hi_eq : res.seq[i] = st.seq[i] := hget_left i hi_old
              obtain ⟨p, a, hp_lt, hp_len, hp_eq, ha_eq, hword⟩ := hinv.parent_link i hi_old hpos
              have hp_eq' := hget_left p hp_len
              exact ⟨p, a, by dsimp only; omega, lt_of_lt_of_le hp_len hlen_ge,
                hi_eq ▸ hp_eq, hi_eq ▸ ha_eq, by rw [hi_eq, hp_eq', hword]⟩
            · have hv_mem : res.seq[i] ∈ ext := by
                have h1 : res.seq[i] = ext[i - st.seq.length]'(by
                    rw [hseq_eq', List.length_append] at hi; omega) := by
                  simp only [hseq_eq', List.getElem_append_right (Nat.le_of_not_lt hi_old)]
                rw [h1]; exact List.getElem_mem _
              obtain ⟨_, _, _, a, hp, ha, hword⟩ := hext _ hv_mem
              have hcur_eq' : res.seq[st.cursor]'(lt_of_lt_of_le hcur hlen_ge) = vi :=
                hget_left st.cursor hcur
              exact ⟨st.cursor, a, by dsimp only; omega, lt_of_lt_of_le hcur hlen_ge,
                hp, ha, by rw [hcur_eq', hword]⟩
          sorted := hsorted'
          no_subsumption := hnosub'
          expanded := by
            intro i hi hilen a ha S' hstep hle
            by_cases hi_old : i < st.cursor
            · have hi_st : i < st.seq.length := lt_trans hi_old hcur
              have hi_eq : res.seq[i] = st.seq[i] := hget_left i hi_st
              rw [hi_eq] at hstep hle ⊢
              rcases hinv.expanded i hi_old hi_st a ha S' hstep hle with
                  ⟨w, hw, hw_len, hw_sub⟩ | hpref
              · exact Or.inl ⟨w, by rw [hseq_eq']; exact List.mem_append_left _ hw, hw_len, hw_sub⟩
              · exact Or.inr hpref
            · have hi_eq_cur : i = st.cursor := by dsimp only at hi; omega
              subst hi_eq_cur
              have hvi_eq : res.seq[st.cursor] = vi := hget_left st.cursor hcur
              rw [hvi_eq] at hstep hle ⊢
              exact hexp_cur a ha S' hstep hle }
    intro as
    induction as with
    | nil =>
      intro cur hext hcur_eq _ hsorted hnosub
      exact ⟨hext, hcur_eq, hsorted, hnosub, by simp⟩
    | cons a as ih =>
      intro cur ⟨ext₁, hseq₁, hext₁⟩ hcur_eq hbound hsorted hnosub
      obtain ⟨⟨ext₂, hseq₂, hext₂⟩, hcur₂, _, hbound₂, hsorted₂, hnosub₂, hexp_a⟩ :=
        bfsTryLetter_step_props (M := M) (pref := pref) (L := L) (parentIdx := st.cursor)
          (parentNode := vi) (st := cur) a hbound hsorted hnosub
      have hext_new : ∃ ext : List (BFSNode V α),
          (bfsTryLetter M pref L st.cursor vi cur a).seq = st.seq ++ ext ∧
          ∀ v ∈ ext, v.word.length ≤ L ∧ M.carefulEval Finset.univ v.word = some v.subset ∧
            v.word ≠ [] ∧ ∃ b : α, v.parent = some st.cursor ∧ v.lastLetter = some b ∧
              v.word = vi.word ++ [b] := by
        refine ⟨ext₁ ++ ext₂, by rw [hseq₂, hseq₁, List.append_assoc], fun v hv => ?_⟩
        rw [List.mem_append] at hv
        rcases hv with hv | hv
        · exact hext₁ v hv
        · rcases hext₂ with rfl | ⟨S', hstep', hlen', rfl⟩
          · simp at hv
          · simp only [List.mem_singleton] at hv
            subst hv
            refine ⟨by simpa using hlen', ?_, by simp, a, rfl, rfl, rfl⟩
            rw [M.carefulEval_append, hvi_sound, Option.bind_some, M.carefulEval_cons, hstep',
              Option.bind_some, M.carefulEval_nil]
      obtain ⟨hext_f, hcur_f, hsorted_f, hnosub_f, hexp_as⟩ :=
        ih (bfsTryLetter M pref L st.cursor vi cur a) hext_new (hcur₂.trans hcur_eq)
          hbound₂ hsorted₂ hnosub₂
      refine ⟨hext_f, hcur_f, hsorted_f, hnosub_f, fun b hb S' hstep hle => ?_⟩
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · rcases hexp_a S' hstep hle with ⟨w, hw, hw_len, hw_sub⟩ | hpref
        · -- `w` is in `(bfsTryLetter ... cur a).seq`, which is a prefix of `res.seq`.
          have hsub_seq : ∀ (bs : List α) (s₀ : BFSState V α),
              ∀ x ∈ s₀.seq, x ∈ (bs.foldl (bfsTryLetter M pref L st.cursor vi) s₀).seq := by
            intro bs
            induction bs with
            | nil => intro s₀ x hx; exact hx
            | cons c bs ihb =>
              intro s₀ x hx
              apply ihb
              unfold bfsTryLetter
              cases M.carefulStep vi.subset c with
              | none => exact hx
              | some _ =>
                dsimp only
                split_ifs
                · exact hx
                · exact hx
                · exact List.mem_append_left _ hx
          exact Or.inl ⟨w, hsub_seq as _ w hw, hw_len, hw_sub⟩
        · exact Or.inr hpref
      · exact hexp_as b hb S' hstep hle
  · exact hinv

private theorem bfsStep_iterate_inv [Fintype V] [DecidableEq V]
    (M : PartialDFA V α) (alphabet : List α) (pref : List (Finset V)) (L : ℕ) (n : ℕ) :
    BFSInv M alphabet pref L ((bfsStep M alphabet pref L)^[n] bfsInit) := by
  induction n with
  | zero => exact bfsInv_init M alphabet pref L
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact bfsStep_preserves_inv ih

private theorem bfsStep_iterate_cursor_eq [Fintype V] [DecidableEq V]
    (M : PartialDFA V α) (alphabet : List α) (pref : List (Finset V)) (L : ℕ) :
    ∀ n : ℕ,
      let st := (bfsStep M alphabet pref L)^[n] bfsInit
      st.cursor = n ∨ st.cursor = st.seq.length := by
  intro n
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    set st := (bfsStep M alphabet pref L)^[n] bfsInit
    have hinv : BFSInv M alphabet pref L st := bfsStep_iterate_inv M alphabet pref L n
    unfold bfsStep
    split_ifs with hcur
    · rcases ih with h1 | h2
      · exact Or.inl (by dsimp only; omega)
      · omega
    · have hle := hinv.cursor_le
      exact Or.inr (by omega)

private theorem runMinimalSyncWordBFS_complete_cursor [Fintype V] [DecidableEq V]
    (M : PartialDFA V α) (alphabet : List α) (s : List α) :
    (runMinimalSyncWordBFS M alphabet s).cursor =
      (runMinimalSyncWordBFS M alphabet s).seq.length := by
  have hinv := bfsStep_iterate_inv M alphabet (prefixSubsets M s) s.length (2 ^ Fintype.card V + 1)
  have hle := bfsInv_seq_card_le_pow hinv
  rcases bfsStep_iterate_cursor_eq M alphabet (prefixSubsets M s) s.length
      (2 ^ Fintype.card V + 1) with h1 | h2
  · have := hinv.cursor_le
    dsimp only [runMinimalSyncWordBFS] at *
    omega
  · exact h2

/-! #### Main correctness, minimality, and complexity theorems (Section 2.1) -/

/-- **Soundness and Minimality of the Section 2.1 BFS algorithm (`main.tex:166-230`):**
Given a finite partial (or complete) DFA `M`, an exhaustive letter list `alphabet`, and any
initial synchronizing word `s`, `minimalSyncWordBFS M alphabet s` returns a synchronizing word `u`
of **minimum length** among all synchronizing words of `M`. -/
theorem minimalSyncWordBFS_spec [Fintype V] [DecidableEq V]
    (M : PartialDFA V α) (alphabet : List α) (hα : ∀ a : α, a ∈ alphabet)
    {s : List α} (hs : M.IsSynchronizingWord s) :
    ∃ u : List α, minimalSyncWordBFS M alphabet s = some u ∧
      M.IsSynchronizingWord u ∧
      ∀ w : List α, M.IsSynchronizingWord w → u.length ≤ w.length := by
  classical
  have hneV : Nonempty V := by
    obtain ⟨-, q, -⟩ := (M.isSynchronizingWord_iff s).mp hs
    exact ⟨q⟩
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hneV
  by_cases hcard1 : Fintype.card V = 1
  · obtain ⟨hs_ne, q₀, hq₀⟩ := (M.isSynchronizingWord_iff s).mp hs
    cases hs_eq : s with
    | nil => exact absurd hs_eq hs_ne
    | cons a₀ s' =>
      have hdef_a₀ : (M.carefulStep Finset.univ a₀).isSome = true := by
        have hstep_def : ∀ x ∈ (Finset.univ : Finset V), (M.step x a₀).isSome := by
          intro x _
          have h1 := hq₀ x
          rw [hs_eq, PartialDFA.evalFrom_cons] at h1
          cases hst : M.step x a₀ with
          | none => rw [hst] at h1; simp at h1
          | some _ => simp
        have hcs : M.carefulStep Finset.univ a₀ =
            some (Finset.univ.image fun x => (M.step x a₀).get (hstep_def x (Finset.mem_univ x))) :=
          (M.carefulStep_eq_some_iff Finset.univ _ a₀).mpr
            ⟨hstep_def, fun y => by
              simp only [Finset.mem_image, Finset.mem_univ, true_and]
              exact ⟨fun ⟨x, hx⟩ => ⟨x, hx ▸ (Option.some_get _).symm⟩,
                fun ⟨x, hx⟩ => ⟨x, Option.some.inj (by rw [Option.some_get, hx])⟩⟩⟩
        rw [hcs]; rfl
      cases hfind : alphabet.find? (fun a => (M.carefulStep Finset.univ a).isSome) with
      | none =>
        exact absurd ((List.find?_eq_none.mp hfind) a₀ (hα a₀)) (by simp [hdef_a₀])
      | some a =>
        have hdef_a : (M.carefulStep Finset.univ a).isSome = true :=
          List.find?_some (p := fun b => (M.carefulStep Finset.univ b).isSome) hfind
        obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hdef_a
        have hT_ne : T.Nonempty := by
          have hev : M.carefulEval Finset.univ [a] = some T := by
            simp [PartialDFA.carefulEval_cons, hT]
          exact M.carefulEval_nonempty Finset.univ_nonempty hev
        have hT_card : T.card = 1 := by
          have h1 := Finset.card_le_univ T
          have h2 := Finset.one_le_card.mpr hT_ne
          omega
        refine ⟨[a], ?_, ?_, fun w hw => ?_⟩
        · simp [minimalSyncWordBFS, hcard1, hfind]
        · exact (M.isSynchronizingWord_iff_carefulEval_card_one [a]).mpr
            ⟨List.cons_ne_nil _ _, T, by simp [PartialDFA.carefulEval_cons, hT], hT_card⟩
        · have hw_ne := ((M.isSynchronizingWord_iff w).mp hw).1
          cases w with
          | nil => exact absurd rfl hw_ne
          | cons _ _ => simp
  have hcard2 : 2 ≤ Fintype.card V := by omega
  let final := runMinimalSyncWordBFS M alphabet s
  have hinv : BFSInv M alphabet (prefixSubsets M s) s.length final :=
    bfsStep_iterate_inv M alphabet (prefixSubsets M s) s.length (2 ^ Fintype.card V + 1)
  have hcur_eq : final.cursor = final.seq.length :=
    runMinimalSyncWordBFS_complete_cursor M alphabet s
  -- Pick a shortest synchronizing word `w_min` of `M`.
  obtain ⟨w_min, hw_sync, hw_min, _⟩ :=
    M.exists_syncWord_length_le_transitionSemigroup ⟨s, hs⟩
  have hw_le_L : w_min.length ≤ s.length := hw_min s hs
  -- Key induction: for every `k ≤ w_min.length`, `final.seq` contains a node `v` with
  -- `v.word.length ≤ k` and `v.subset ⊆ Γ (w_min.take k)`.
  have hprefix_cover : ∀ k ≤ w_min.length,
      ∃ T : Finset V, M.carefulEval Finset.univ (w_min.take k) = some T ∧
        ∃ v ∈ final.seq, v.word.length ≤ k ∧ v.subset ⊆ T := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨Finset.univ, by simp, final.seq[0]'hinv.nonempty, List.getElem_mem hinv.nonempty,
        ?_, ?_⟩
      · rw [hinv.head_init]; simp
      · rw [hinv.head_init]
    | succ k ih =>
      obtain ⟨T_k, hTk, v, hv_mem, hv_len, hv_sub⟩ := ih (Nat.le_of_succ_le hk)
      let a := w_min[k]'(by omega)
      have htake_succ : w_min.take (k + 1) = w_min.take k ++ [a] := by
        simp [a]
      -- Evaluate `w_min.take (k + 1)` from `univ`.
      obtain ⟨_, q_min, hq_min⟩ := (M.isSynchronizingWord_iff w_min).mp hw_sync
      have hdef_succ : ∀ x ∈ (Finset.univ : Finset V),
          (M.evalFrom x (w_min.take (k + 1))).isSome := by
        intro x _
        have h1 := hq_min x
        rw [← List.take_append_drop (k + 1) w_min, M.evalFrom_append] at h1
        cases htk : M.evalFrom x (w_min.take (k + 1)) with
        | none => rw [htk] at h1; simp at h1
        | some _ => simp
      have hTk1_ex : ∃ T₁ : Finset V, M.carefulEval Finset.univ (w_min.take (k + 1)) = some T₁ := by
        refine ⟨Finset.univ.image fun x =>
          (M.evalFrom x (w_min.take (k + 1))).get (hdef_succ x (Finset.mem_univ x)), ?_⟩
        apply (M.carefulEval_eq_some_iff Finset.univ _ _).mpr
        refine ⟨hdef_succ, fun y => ?_⟩
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨x, hx⟩ => ⟨x, hx ▸ (Option.some_get _).symm⟩,
          fun ⟨x, hx⟩ => ⟨x, Option.some.inj (by rw [Option.some_get, hx])⟩⟩
      obtain ⟨T₁, hT₁⟩ := hTk1_ex
      have hstep_Tk : M.carefulStep T_k a = some T₁ := by
        have h1 := hT₁
        rw [htake_succ, M.carefulEval_append, hTk, Option.bind_some, M.carefulEval_cons] at h1
        cases hst : M.carefulStep T_k a with
        | none => rw [hst] at h1; simp at h1
        | some U =>
          rw [hst, Option.bind_some, M.carefulEval_nil] at h1
          exact congrArg some (Option.some.inj h1)
      obtain ⟨S', hstep_v, hS'_sub⟩ := M.carefulStep_mono hv_sub hstep_Tk
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hv_mem
      have hlen_le_L : final.seq[idx].word.length + 1 ≤ s.length := by omega
      rcases hinv.expanded idx (hcur_eq.symm ▸ hidx) hidx a (hα a) S' hstep_v hlen_le_L with
        ⟨w, hw_mem, hw_len, hw_sub⟩ | ⟨j, hj_lt, hj_pref, hP_sub⟩
      · exact ⟨T₁, hT₁, w, hw_mem, by omega, hw_sub.trans hS'_sub⟩
      · -- Contradiction: `s.take j ++ w_min.drop (k + 1)` would be a strictly shorter sync word!
        exfalso
        have hpref_ev := prefixSubsets_getElem_of_isSynchronizingWord M hs hj_pref
        have hsub_T₁ : (prefixSubsets M s)[j] ⊆ T₁ := hP_sub.trans hS'_sub
        -- `w_min.drop (k + 1)` maps `T₁` into `{q_min}`.
        have hdrop_T₁ : M.carefulEval T₁ (w_min.drop (k + 1)) = some {q_min} := by
          have hfull : M.carefulEval Finset.univ w_min = some {q_min} := by
            obtain ⟨_, T_f, hTf, hTf_card⟩ :=
              (M.isSynchronizingWord_iff_carefulEval_card_one w_min).mp hw_sync
            have hq_mem : q_min ∈ T_f := by
              obtain ⟨x₀⟩ := ‹Nonempty V›
              exact ((M.carefulEval_eq_some_iff _ _ _).mp hTf).2 q_min |>.mpr
                ⟨x₀, Finset.mem_univ x₀, hq_min x₀⟩
            obtain ⟨q', rfl⟩ := Finset.card_eq_one.mp hTf_card
            rw [← Finset.mem_singleton.mp hq_mem] at hTf
            exact hTf
          rw [← List.take_append_drop (k + 1) w_min, M.carefulEval_append, hT₁,
            Option.bind_some] at hfull
          exact hfull
        obtain ⟨U, hU_ev, hU_sub⟩ := M.carefulEval_mono hsub_T₁ hdrop_T₁
        have hpref_ne : ((prefixSubsets M s)[j]).Nonempty :=
          M.carefulEval_nonempty Finset.univ_nonempty hpref_ev
        have hU_ne : U.Nonempty := M.carefulEval_nonempty hpref_ne hU_ev
        have hU_eq : U = {q_min} := by
          ext y
          simp only [Finset.mem_singleton]
          constructor
          · exact fun hy => Finset.mem_singleton.mp (hU_sub hy)
          · rintro rfl
            obtain ⟨z, hz⟩ := hU_ne
            rwa [← Finset.mem_singleton.mp (hU_sub hz)]
        subst hU_eq
        let cand := s.take j ++ w_min.drop (k + 1)
        have hcand_ev : M.carefulEval Finset.univ cand = some {q_min} := by
          rw [M.carefulEval_append, hpref_ev, Option.bind_some, hU_ev]
        have hcand_ne : cand ≠ [] := by
          intro hnil
          have h1 : M.carefulEval Finset.univ [] = some {q_min} := hnil ▸ hcand_ev
          simp only [PartialDFA.carefulEval_nil, Option.some.injEq] at h1
          have hcard1 : Fintype.card V = 1 := by
            rw [← Finset.card_univ, h1, Finset.card_singleton]
          omega
        have hcand_sync : M.IsSynchronizingWord cand :=
          (M.isSynchronizingWord_iff_carefulEval_card_one cand).mpr
            ⟨hcand_ne, {q_min}, hcand_ev, Finset.card_singleton q_min⟩
        have hcand_len : cand.length < w_min.length := by
          have hj_le_s : j ≤ s.length := by
            rw [prefixSubsets_length] at hj_pref; omega
          simp only [cand, List.length_append, List.length_take, List.length_drop]
          omega
        have := hw_min cand hcand_sync
        omega
  -- Instantiate at `k = w_min.length`.
  obtain ⟨T_end, hTend, v_opt, hv_opt_mem, hv_opt_len, hv_opt_sub⟩ :=
    hprefix_cover w_min.length le_rfl
  rw [List.take_length] at hTend
  obtain ⟨_, T_sync, hTsync, hTsync_card⟩ :=
    (M.isSynchronizingWord_iff_carefulEval_card_one w_min).mp hw_sync
  have hT_eq : T_end = T_sync := Option.some.inj (hTend.symm.trans hTsync)
  subst hT_eq
  have hv_opt_ne : v_opt.subset.Nonempty :=
    M.carefulEval_nonempty Finset.univ_nonempty (hinv.sound v_opt hv_opt_mem).1
  have hv_opt_card : v_opt.subset.card = 1 := by
    have h1 := Finset.card_le_card hv_opt_sub
    have h2 := Finset.one_le_card.mpr hv_opt_ne
    omega
  have hv_opt_word_ne : v_opt.word ≠ [] := by
    intro hnil
    have h1 := (hinv.sound v_opt hv_opt_mem).1
    rw [hnil, PartialDFA.carefulEval_nil, Option.some.injEq] at h1
    have : Fintype.card V = 1 := by rw [← Finset.card_univ, h1, hv_opt_card]
    omega
  -- Therefore `final.seq.find?` finds a node `v_ans`, and since `final.seq` is sorted by word
  -- length, `v_ans` is synchronizing and has minimum length!
  let p : BFSNode V α → Bool := fun v => decide (v.subset.card = 1 ∧ v.word ≠ [])
  have hex_find : ∃ v ∈ final.seq, p v = true :=
    ⟨v_opt, hv_opt_mem, by simp [p, hv_opt_card, hv_opt_word_ne]⟩
  cases hfind : final.seq.find? p with
  | none =>
    exfalso
    obtain ⟨v, hv_mem, hvp⟩ := hex_find
    exact absurd ((List.find?_eq_none.mp hfind) v hv_mem) (by simp [hvp])
  | some v_ans =>
    have hv_ans_mem : v_ans ∈ final.seq := List.mem_of_find?_eq_some hfind
    have hv_ans_p : p v_ans = true := List.find?_some hfind
    simp only [p, decide_eq_true_eq] at hv_ans_p
    have hv_ans_sync : M.IsSynchronizingWord v_ans.word :=
      (M.isSynchronizingWord_iff_carefulEval_card_one v_ans.word).mpr
        ⟨hv_ans_p.2, v_ans.subset, (hinv.sound v_ans hv_ans_mem).1, hv_ans_p.1⟩
    -- Prove `v_ans.word.length ≤ v_opt.word.length` by `find?` returning the earliest match +
    -- sortedness of `final.seq`.
    have hv_ans_le : v_ans.word.length ≤ v_opt.word.length := by
      obtain ⟨_, idx, hidx, hget_idx, hbefore⟩ := List.find?_eq_some_iff_getElem.mp hfind
      obtain ⟨i_opt, hi_opt, hget_opt⟩ := List.getElem_of_mem hv_opt_mem
      have hidx_le : idx ≤ i_opt := by
        by_contra hlt
        have hnot := hbefore i_opt (by omega)
        rw [hget_opt] at hnot
        simp [p, hv_opt_card, hv_opt_word_ne] at hnot
      have h1 := pairwise_le_getElem hinv.sorted (i := idx) (j := i_opt)
        (by simpa using hidx) (by simpa using hi_opt) hidx_le
      simp only [List.getElem_map] at h1
      rw [hget_idx, hget_opt] at h1
      exact h1
    refine ⟨v_ans.word, ?_, hv_ans_sync, fun w hw => ?_⟩
    · simp only [minimalSyncWordBFS, hcard1, ↓reduceIte]
      change (final.seq.find? p).map BFSNode.word = some v_ans.word
      rw [hfind]
      rfl
    · exact le_trans (le_trans hv_ans_le hv_opt_len) (hw_min w hw)

/-- Corollary for complete deterministic finite automata (`Cslib.FLTS`): `minimalSyncWordBFS`
applied to `PartialDFA.ofFLTS A` finds a minimum-length synchronizing word of `A`. -/
theorem minimalSyncWordBFS_spec_flts [Fintype V] [DecidableEq V]
    (A : Cslib.FLTS V α) (alphabet : List α) (hα : ∀ a : α, a ∈ alphabet)
    {s : List α} (hs : IsSynchronizingWord A s) :
    ∃ u : List α, minimalSyncWordBFS (PartialDFA.ofFLTS A) alphabet s = some u ∧
      IsSynchronizingWord A u ∧
      ∀ w : List α, IsSynchronizingWord A w → u.length ≤ w.length := by
  obtain ⟨u, hres, hu_sync, hu_min⟩ :=
    minimalSyncWordBFS_spec (PartialDFA.ofFLTS A) alphabet hα
      ((PartialDFA.isSynchronizingWord_ofFLTS_iff A s).mpr hs)
  exact ⟨u, hres, (PartialDFA.isSynchronizingWord_ofFLTS_iff A u).mp hu_sync,
    fun w hw => hu_min w ((PartialDFA.isSynchronizingWord_ofFLTS_iff A w).mpr hw)⟩

/-- **Space complexity of the Section 2.1 algorithm (`main.tex:231-234`):**
At most `|N| + 1` distinct subset vectors are ever stored, so representing each subset as a
`|V|`-bit vector requires at most `|V| · (|N| + 1) = O(|Γ| · |N|)` bits. -/
theorem minimalSyncWordBFS_space_bound [Fintype V] [DecidableEq V]
    (M : PartialDFA V α) (alphabet : List α) (s : List α) :
    (runMinimalSyncWordBFS M alphabet s).seq.length ≤ M.transitionSemigroup.card + 1 ∧
    (runMinimalSyncWordBFS M alphabet s).seq.length * Fintype.card V ≤
      Fintype.card V * (M.transitionSemigroup.card + 1) := by
  have hinv := bfsStep_iterate_inv M alphabet (prefixSubsets M s) s.length (2 ^ Fintype.card V + 1)
  have hle := bfsInv_seq_card_le_transitionSemigroup hinv
  refine ⟨hle, ?_⟩
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ hle

/-- **Operation-count and time-complexity bound of the Section 2.1 algorithm
(`main.tex:210-212, 231-234`):**
Every expanded vector performs at most `(|N| + 1 + |s|) · d` subset-inclusion comparisons, and at
most `|N| + 1` vectors are ever expanded, yielding at most `(|N| + 1) · d · (|N| + 1 + |s|)`
vector comparisons and `|V| · d · (|N| + 1) · (|N| + 1 + |s|)` bit operations. When `|s| ≤ |N|`,
this is at most `2 · |V| · d · (|N| + 1)² = O(|Γ| · d · |N|²)`. -/
theorem minimalSyncWordBFS_time_bound [Fintype V] [DecidableEq V]
    (M : PartialDFA V α) (alphabet : List α) (s : List α) :
    (runMinimalSyncWordBFS M alphabet s).comparisons ≤
      (M.transitionSemigroup.card + 1) * alphabet.length *
        (M.transitionSemigroup.card + 1 + s.length) ∧
    (runMinimalSyncWordBFS M alphabet s).comparisons * Fintype.card V ≤
      Fintype.card V * alphabet.length * (M.transitionSemigroup.card + 1) *
        (M.transitionSemigroup.card + 1 + s.length) := by
  let pref := prefixSubsets M s
  let L := s.length
  let N1 := M.transitionSemigroup.card + 1
  -- Bound the per-step comparison increment along `bfsStep`.
  have hstep_cmp : ∀ n : ℕ,
      (bfsStep M alphabet pref L ((bfsStep M alphabet pref L)^[n] bfsInit)).comparisons ≤
        ((bfsStep M alphabet pref L)^[n] bfsInit).comparisons +
          (if ((bfsStep M alphabet pref L)^[n] bfsInit).cursor <
              ((bfsStep M alphabet pref L)^[n] bfsInit).seq.length then
            alphabet.length * (N1 + L) else 0) := by
    intro n
    set st := (bfsStep M alphabet pref L)^[n] bfsInit
    have hinv : BFSInv M alphabet pref L st := bfsStep_iterate_inv M alphabet pref L n
    unfold bfsStep
    split_ifs with hcur
    · let vi := st.seq[st.cursor]
      have hinv' : BFSInv M alphabet pref L (bfsStep M alphabet pref L st) :=
        bfsStep_preserves_inv hinv
      have hfinal_len :
          (alphabet.foldl (bfsTryLetter M pref L st.cursor vi) st).seq.length ≤ N1 := by
        have h1 := bfsInv_seq_card_le_transitionSemigroup hinv'
        simpa [bfsStep, hcur] using h1
      suffices hfold_cmp : ∀ (as : List α) (cur : BFSState V α),
          (as.foldl (bfsTryLetter M pref L st.cursor vi) cur).seq.length ≤ N1 →
          (as.foldl (bfsTryLetter M pref L st.cursor vi) cur).comparisons ≤
            cur.comparisons + as.length * (N1 + L) by
        exact hfold_cmp alphabet st hfinal_len
      intro as
      induction as with
      | nil => intro cur _; simp
      | cons a as ih =>
        intro cur hlen_end
        have hmono_one : ∀ (c : α) (s₀ : BFSState V α),
            s₀.seq.length ≤ (bfsTryLetter M pref L st.cursor vi s₀ c).seq.length := by
          intro c s₀
          unfold bfsTryLetter
          cases M.carefulStep vi.subset c with
          | none => exact le_rfl
          | some _ =>
            dsimp only
            split_ifs
            · exact le_rfl
            · exact le_rfl
            · simp
        have hmono_fold : ∀ (bs : List α) (s₀ : BFSState V α),
            s₀.seq.length ≤ (bs.foldl (bfsTryLetter M pref L st.cursor vi) s₀).seq.length := by
          intro bs
          induction bs with
          | nil => intro s₀; exact le_rfl
          | cons c bs ihb => intro s₀; exact le_trans (hmono_one c s₀) (ihb _)
        have hcur_le_N1 : cur.seq.length ≤ N1 :=
          le_trans (hmono_one a cur) (le_trans (hmono_fold as _) hlen_end)
        have hstep_a : (bfsTryLetter M pref L st.cursor vi cur a).comparisons ≤
            cur.comparisons + (N1 + L) := by
          unfold bfsTryLetter
          cases M.carefulStep vi.subset a with
          | none => dsimp only; omega
          | some _ =>
            dsimp only
            split_ifs with hL hpr
            · omega
            · simp only [List.length_take]; omega
            · simp only [List.length_take]; omega
        have hrec := ih (bfsTryLetter M pref L st.cursor vi cur a) hlen_end
        simp only [List.foldl_cons, List.length_cons] at hrec ⊢
        have : (as.length + 1) * (N1 + L) = (N1 + L) + as.length * (N1 + L) := by ring
        omega
    · simp
  -- Induction on `n`: `st.comparisons ≤ st.cursor * (alphabet.length * (N1 + L))`.
  have hiter_cmp : ∀ n : ℕ,
      ((bfsStep M alphabet pref L)^[n] bfsInit).comparisons ≤
        ((bfsStep M alphabet pref L)^[n] bfsInit).cursor * (alphabet.length * (N1 + L)) := by
    intro n
    induction n with
    | zero => simp [bfsInit]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h1 := hstep_cmp n
      set st := (bfsStep M alphabet pref L)^[n] bfsInit
      by_cases hcur : st.cursor < st.seq.length
      · have hcur_succ : (bfsStep M alphabet pref L st).cursor = st.cursor + 1 := by
          simp [bfsStep, hcur]
        rw [hcur_succ, Nat.add_mul, Nat.one_mul]
        simp only [hcur, ↓reduceIte] at h1
        omega
      · have hcur_same : (bfsStep M alphabet pref L st).cursor = st.cursor := by
          simp [bfsStep, hcur]
        rw [hcur_same]
        simp only [hcur, ↓reduceIte, Nat.add_zero] at h1
        omega
  have hfinal_inv := bfsStep_iterate_inv M alphabet pref L (2 ^ Fintype.card V + 1)
  have hcur_le_N1 : (runMinimalSyncWordBFS M alphabet s).cursor ≤ N1 :=
    le_trans hfinal_inv.cursor_le (bfsInv_seq_card_le_transitionSemigroup hfinal_inv)
  have hcmp : (runMinimalSyncWordBFS M alphabet s).comparisons ≤
      N1 * alphabet.length * (N1 + L) := by
    have h1 := hiter_cmp (2 ^ Fintype.card V + 1)
    calc (runMinimalSyncWordBFS M alphabet s).comparisons
        ≤ (runMinimalSyncWordBFS M alphabet s).cursor * (alphabet.length * (N1 + L)) := h1
      _ ≤ N1 * (alphabet.length * (N1 + L)) := Nat.mul_le_mul_right _ hcur_le_N1
      _ = N1 * alphabet.length * (N1 + L) := by ring
  refine ⟨hcmp, ?_⟩
  calc (runMinimalSyncWordBFS M alphabet s).comparisons * Fintype.card V
      ≤ (N1 * alphabet.length * (N1 + L)) * Fintype.card V := Nat.mul_le_mul_right _ hcmp
    _ = Fintype.card V * alphabet.length * N1 * (N1 + L) := by ring

/-- Quadratic-in-`|N|` specialization (`O(|Γ| · d · |N|²)`, `main.tex:231-234`): whenever the
initial synchronizing word satisfies `s.length ≤ |N|` (which is always achievable via
`PartialDFA.exists_syncWord_length_le_transitionSemigroup`), the bit-operation count is at most
`2 · |V| · d · (|N| + 1)²`. -/
theorem minimalSyncWordBFS_quadratic_time_bound [Fintype V] [DecidableEq V]
    (M : PartialDFA V α) (alphabet : List α) {s : List α}
    (hs_len : s.length ≤ M.transitionSemigroup.card) :
    (runMinimalSyncWordBFS M alphabet s).comparisons * Fintype.card V ≤
      2 * Fintype.card V * alphabet.length * (M.transitionSemigroup.card + 1) ^ 2 := by
  have h1 := (minimalSyncWordBFS_time_bound M alphabet s).2
  have h2 : M.transitionSemigroup.card + 1 + s.length ≤ 2 * (M.transitionSemigroup.card + 1) := by
    omega
  calc (runMinimalSyncWordBFS M alphabet s).comparisons * Fintype.card V
      ≤ Fintype.card V * alphabet.length * (M.transitionSemigroup.card + 1) *
          (M.transitionSemigroup.card + 1 + s.length) := h1
    _ ≤ Fintype.card V * alphabet.length * (M.transitionSemigroup.card + 1) *
          (2 * (M.transitionSemigroup.card + 1)) := Nat.mul_le_mul_left _ h2
    _ = 2 * Fintype.card V * alphabet.length * (M.transitionSemigroup.card + 1) ^ 2 := by ring

end MinimalSyncWordBFS

end Papers.arxiv_2011_05575
