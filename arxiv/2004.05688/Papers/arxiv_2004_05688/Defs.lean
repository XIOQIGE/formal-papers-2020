module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gershom Bazerman, Raymond Puzio, "The
   Topological and Logical Structure of Concurrency and Dependency via Distributive Lattices",
   arXiv:2004.05688 (v1), https://arxiv.org/abs/2004.05688. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.Cover
public import Mathlib.Order.Irreducible

import Mathlib.Data.Fintype.Order

/-!
# Dependency Structures with Choice and Reachable Dependency Posets

Formalization of Section 2 and the poset join-irreducibility prerequisite of Section 3 of
Gershom Bazerman and Raymond Puzio, *The Topological and Logical Structure of Concurrency and
Dependency via Distributive Lattices* (`arXiv:2004.05688v1`), verified under standard Lean axioms.

## Main declarations

- `PreDSC`: pre-dependency structure with choice `(E, D : E → Set (Set E))` (Section 2,
  Definition 2.1).
- `IsCompleteEventSet`, `DSC`, `CompleteEventSet`: complete event sets, dependency structures with
  choice (`DSC`, Section 2, Definition 2.2), and the reachable dependency poset `rdp`
  (`CompleteEventSet`, Section 2.1, Definition 2.3).
- `completeEventSet_bot_carrier`, `completeEventSet_sup_carrier`,
  `completeEventSet_inf_carrier`, `completeEventSet_top_carrier`: bounded complete lattice
  structure on `CompleteEventSet D`, proving joins are unions while meets are unions of complete
  subsets of the intersection.
- `exists_erase_isComplete`, `covBy_iff_card_sdiff_eq_one`, `covBy_iff_exists_insert`:
  single-step accretion theorem establishing that covering in `CompleteEventSet D` corresponds
  exactly to adding a single event.
- `PosetSupIrred`: poset-theoretic join-irreducibility (Section 3, line 129), proving equivalence
  with `SupIrred` in finite lattices (`posetSupIrred_iff_supIrred`) and checking locally vs.
  globally least elements.
- `S7Event`, `s7DSC`, `card_completeEventSet_s7DSC`: running centered-hexagon example `S₇`
  (Section 3.3, Figure 3).

## Source correspondence

- `topo-logic-draft.tex`: Section 2 (lines 93–118), Section 3
  poset join-irreducibility definition (line 129), Figure 3 (`S_7`, lines 266–281).

## Formalization Notes

None for the definitions in this file. Notice that the verbal description in Definition 2.1 calls
`D` "non-nullary" (which we allow both in the general `D e : Finset (Finset E)` form, where
`D e = ∅` renders `e` unreachable, and record the explicit nonempty predicate `NonemptyDepSets`).
-/

@[expose] public section

namespace Papers.arxiv_2004_05688

/-! ### 1. Pre-DSCs, Complete Event Sets, and DSCs -/

/-- A Pre-Dependency Structure with Choice (`PreDSC`) over a finite event type `E` assigns to each
event `e : E` a finite collection `deps e : Finset (Finset E)` of alternative dependency sets. -/
@[ext]
structure PreDSC (E : Type*) where
  /-- The alternative possible dependency sets required to enable an event `e`. -/
  deps : E → Finset (Finset E)

/-- A predicate asserting that every event has at least one alternative dependency set (`D e` is
nonempty for all `e`), capturing non-nullary dependency structures. -/
def PreDSC.NonemptyDepSets {E : Type*} (D : PreDSC E) : Prop :=
  ∀ e : E, (D.deps e).Nonempty

lemma PreDSC.nonemptyDepSets_def {E : Type*} (D : PreDSC E) :
    D.NonemptyDepSets = ∀ e : E, (D.deps e).Nonempty := rfl

@[simp, grind =]
lemma PreDSC.nonemptyDepSets_iff {E : Type*} (D : PreDSC E) :
    D.NonemptyDepSets ↔ ∀ e : E, (D.deps e).Nonempty := Iff.rfl

section BasicFinset

variable {E : Type*}

/-- An event set `X : Finset E` is a *complete event set* (reachable configuration) of `D` if
every `e ∈ X` has at least one possible dependency set `Y ∈ D.deps e` with `Y ⊆ X`. -/
def IsCompleteEventSet (D : PreDSC E) (X : Finset E) : Prop :=
  ∀ e ∈ X, ∃ Y ∈ D.deps e, Y ⊆ X

lemma isCompleteEventSet_def (D : PreDSC E) (X : Finset E) :
    IsCompleteEventSet D X = ∀ e ∈ X, ∃ Y ∈ D.deps e, Y ⊆ X := rfl

@[simp, grind =]
lemma isCompleteEventSet_iff {D : PreDSC E} {X : Finset E} :
    IsCompleteEventSet D X ↔ ∀ e ∈ X, ∃ Y ∈ D.deps e, Y ⊆ X := Iff.rfl

/-- Decidability of `IsCompleteEventSet` when `[DecidableEq E]`. -/
instance instDecidablePredIsCompleteEventSet [DecidableEq E] (D : PreDSC E) :
    DecidablePred (IsCompleteEventSet D) := fun X ↦
  inferInstanceAs (Decidable (∀ e ∈ X, ∃ Y ∈ D.deps e, Y ⊆ X))

/-- The empty event set is always complete. -/
lemma isCompleteEventSet_empty (D : PreDSC E) : IsCompleteEventSet D ∅ := fun _ h ↦ by cases h

/-- Arbitrary finite unions of complete event sets are complete. -/
lemma isCompleteEventSet_biUnion {ι : Type*} [DecidableEq E] (D : PreDSC E) (s : Finset ι)
    (f : ι → Finset E) (hf : ∀ i ∈ s, IsCompleteEventSet D (f i)) :
    IsCompleteEventSet D (s.biUnion f) := by
  intro e he
  rw [Finset.mem_biUnion] at he
  rcases he with ⟨i, hi, hei⟩
  obtain ⟨Y, hYD, hYf⟩ := hf i hi e hei
  exact ⟨Y, hYD, hYf.trans (Finset.subset_biUnion_of_mem f hi)⟩

/-- Binary unions of complete event sets are complete. -/
lemma isCompleteEventSet_union [DecidableEq E] {D : PreDSC E} {X Y : Finset E}
    (hX : IsCompleteEventSet D X) (hY : IsCompleteEventSet D Y) :
    IsCompleteEventSet D (X ∪ Y) := by
  intro e he
  rcases Finset.mem_union.mp he with heX | heY
  · obtain ⟨Z, hZD, hZX⟩ := hX e heX
    exact ⟨Z, hZD, hZX.trans Finset.subset_union_left⟩
  · obtain ⟨Z, hZD, hZY⟩ := hY e heY
    exact ⟨Z, hZD, hZY.trans Finset.subset_union_right⟩

/-- Indexed supremum (union) of complete event sets over any family is complete. -/
lemma isCompleteEventSet_sup_finset {ι : Type*} [DecidableEq E] {D : PreDSC E} (s : Finset ι)
    (f : ι → Finset E) (hf : ∀ i ∈ s, IsCompleteEventSet D (f i)) :
    IsCompleteEventSet D (s.sup f) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isCompleteEventSet_empty D
  | @insert a s _ ih =>
    rw [Finset.sup_insert]
    exact isCompleteEventSet_union (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end BasicFinset

/-- A **Dependency Structure with Choice** (`DSC`) over a finite event type `E` is a `PreDSC`
whose possible dependency sets satisfy transitivity (every `Y ∈ deps e` is complete) and
cycle-freeness (`e ∉ Y` for every `Y ∈ deps e`). -/
@[ext]
structure DSC (E : Type*) [Finite E] extends PreDSC E where
  /-- Every possible dependency set of an event is complete. -/
  complete_of_mem_deps : ∀ ⦃e : E⦄ ⦃Y : Finset E⦄, Y ∈ deps e → IsCompleteEventSet toPreDSC Y
  /-- Cycle-freeness: no possible dependency set of `e` contains `e` itself. -/
  notMem_of_mem_deps : ∀ ⦃e : E⦄ ⦃Y : Finset E⦄, Y ∈ deps e → e ∉ Y

/-- A `PreDSC` `D` induces a `DSC` whenever all possible dependency sets are complete and
acyclic. -/
lemma DSC.ext' {E : Type*} [Finite E] {D₁ D₂ : DSC E} (h : D₁.deps = D₂.deps) : D₁ = D₂ := by
  cases D₁; cases D₂; cases PreDSC.ext h; rfl

/-- In a `DSC`, for any `e : E` and `Y ∈ D.deps e`, `insert e Y` is complete
(when `[DecidableEq E]`). -/
lemma DSC.isCompleteEventSet_insert {E : Type*} [DecidableEq E] [Finite E] (D : DSC E) {e : E}
    {Y : Finset E} (hY : Y ∈ D.deps e) : IsCompleteEventSet D.toPreDSC (insert e Y) := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hxY
  · exact ⟨Y, hY, Finset.subset_insert _ _⟩
  · obtain ⟨Z, hZD, hZY⟩ := D.complete_of_mem_deps hY x hxY
    exact ⟨Z, hZD, hZY.trans (Finset.subset_insert _ _)⟩

/-- An event `e` is *enabled* (reachable) in `D` if it has at least one possible dependency set. -/
def DSC.IsEnabled {E : Type*} [Finite E] (D : DSC E) (e : E) : Prop :=
  (D.deps e).Nonempty

lemma DSC.isEnabled_def {E : Type*} [Finite E] (D : DSC E) (e : E) :
    D.IsEnabled e = (D.deps e).Nonempty := rfl

@[simp, grind =]
lemma DSC.isEnabled_iff {E : Type*} [Finite E] {D : DSC E} {e : E} :
    D.IsEnabled e ↔ (D.deps e).Nonempty := Iff.rfl

/-- An event `e` belongs to some complete event set of a `DSC` iff `D.IsEnabled e`. -/
lemma DSC.mem_exists_complete_iff_isEnabled {E : Type*} [Finite E]
    (D : DSC E) {e : E} :
    (∃ X : Finset E, IsCompleteEventSet D.toPreDSC X ∧ e ∈ X) ↔ D.IsEnabled e := by
  classical
  refine ⟨fun ⟨X, hX, he⟩ ↦ ?_, fun ⟨Y, hY⟩ ↦ ⟨insert e Y, D.isCompleteEventSet_insert hY, ?_⟩⟩
  · obtain ⟨Y, hY, _⟩ := hX e he
    exact ⟨Y, hY⟩
  · exact Finset.mem_insert_self _ _

/-! ### 2. Reachable Dependency Poset (`CompleteEventSet` / `rdp`) -/

/-- The **reachable dependency poset** (`rdp(E, D)`) of a `PreDSC` (or `DSC`) `D`: the subtype of
complete event sets ordered by subset inclusion. -/
@[ext]
structure CompleteEventSet {E : Type*} (D : PreDSC E) where
  /-- The underlying finite set of events. -/
  carrier : Finset E
  /-- Completeness witness ensuring every element has a satisfied dependency set in `carrier`. -/
  isComplete' : IsCompleteEventSet D carrier

/-- Notation/alias matching the paper's `rdp` operation sending a `DSC` to its reachable
dependency poset. -/
abbrev rdp {E : Type*} [Finite E] (D : DSC E) : Type _ :=
  CompleteEventSet D.toPreDSC

section CompleteEventSetLattice

variable {E : Type*} {D : PreDSC E}

/-- Partial order on `CompleteEventSet D` induced by inclusion of carrier finsets. -/
instance instPartialOrderCompleteEventSet : PartialOrder (CompleteEventSet D) :=
  PartialOrder.lift CompleteEventSet.carrier fun _ _ h ↦ CompleteEventSet.ext h

lemma completeEventSet_le_iff {X Y : CompleteEventSet D} : X ≤ Y ↔ X.carrier ⊆ Y.carrier :=
  Iff.rfl

lemma completeEventSet_lt_iff {X Y : CompleteEventSet D} : X < Y ↔ X.carrier ⊂ Y.carrier :=
  Iff.rfl

lemma completeEventSet_ext_iff {X Y : CompleteEventSet D} : X = Y ↔ X.carrier = Y.carrier :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ CompleteEventSet.ext h⟩

lemma CompleteEventSet.isComplete (X : CompleteEventSet D) : IsCompleteEventSet D X.carrier :=
  X.isComplete'

/-- Decidable equality on `CompleteEventSet D` induced by equality of underlying finite sets. -/
instance instDecidableEqCompleteEventSet [DecidableEq E] :
    DecidableEq (CompleteEventSet D) :=
  fun X Y ↦ decidable_of_iff (X.carrier = Y.carrier) completeEventSet_ext_iff.symm

/-- Decidability of the subset order `≤` on `CompleteEventSet D`. -/
instance instDecidableLECompleteEventSet [DecidableEq E] :
    DecidableRel (· ≤ · : CompleteEventSet D → CompleteEventSet D → Prop) :=
  fun X Y ↦ inferInstanceAs (Decidable (X.carrier ⊆ Y.carrier))

/-- Decidability of the strict subset order `<` on `CompleteEventSet D`. -/
instance instDecidableLTCompleteEventSet [DecidableEq E] :
    DecidableRel (· < · : CompleteEventSet D → CompleteEventSet D → Prop) :=
  fun X Y ↦ inferInstanceAs (Decidable (X.carrier ⊂ Y.carrier))

/-- Finiteness of `CompleteEventSet D` over a finite event type `E`. -/
instance instFiniteCompleteEventSet [Finite E] : Finite (CompleteEventSet D) := by
  classical
  have := Fintype.ofFinite E
  have : Finite (Finset E) := inferInstance
  exact Finite.of_injective CompleteEventSet.carrier fun _ _ h ↦ CompleteEventSet.ext h

/-- Explicit `Fintype` equivalence between `CompleteEventSet D` and
`{X : Finset E // IsCompleteEventSet D X}`. -/
def completeEventSetEquivSubtype (D : PreDSC E) :
    CompleteEventSet D ≃ {X : Finset E // IsCompleteEventSet D X} where
  toFun X := ⟨X.carrier, X.isComplete'⟩
  invFun X := ⟨X.1, X.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` structure on `CompleteEventSet D` over a finite decidable event type `E`. -/
instance instFintypeCompleteEventSet [Fintype E] [DecidableEq E] :
    Fintype (CompleteEventSet D) :=
  Fintype.ofEquiv {X : Finset E // IsCompleteEventSet D X} (completeEventSetEquivSubtype D).symm

/-- Bottom element `⊥` of `CompleteEventSet D` is the empty event set. -/
instance instOrderBotCompleteEventSet : OrderBot (CompleteEventSet D) where
  bot := ⟨∅, isCompleteEventSet_empty D⟩
  bot_le X := Finset.empty_subset X.carrier

/-- The carrier of the least complete event set `⊥` is the empty set `∅`. -/
@[simp, grind =]
lemma completeEventSet_bot_carrier : (⊥ : CompleteEventSet D).carrier = ∅ := rfl

/-- Default inhabitant `⊥` (`∅`) of `CompleteEventSet D`. -/
instance instInhabitedCompleteEventSet : Inhabited (CompleteEventSet D) := ⟨⊥⟩

/-- On finite `E` with `[DecidableEq E]`, `CompleteEventSet D` forms a `CompleteLattice` with
least element `∅`, joins given by unions, and meets/infima given by the union of all complete
subsets contained in the intersection. -/
noncomputable instance instCompleteLatticeCompleteEventSet [Fintype E] [DecidableEq E] :
    CompleteLattice (CompleteEventSet D) where
  __ := instPartialOrderCompleteEventSet
  __ := instOrderBotCompleteEventSet
  sup X Y := ⟨X.carrier ∪ Y.carrier, isCompleteEventSet_union X.isComplete Y.isComplete⟩
  le_sup_left X Y := Finset.subset_union_left
  le_sup_right X Y := Finset.subset_union_right
  sup_le _ _ _ hXZ hYZ := Finset.union_subset hXZ hYZ
  inf X Y :=
    ⟨(Finset.univ.filter fun Z : CompleteEventSet D ↦
        Z.carrier ⊆ X.carrier ∩ Y.carrier).sup CompleteEventSet.carrier,
      isCompleteEventSet_sup_finset _ _ fun Z _ ↦ Z.isComplete⟩
  inf_le_left X Y := show
      ((Finset.univ.filter fun Z : CompleteEventSet D ↦
        Z.carrier ⊆ X.carrier ∩ Y.carrier).sup CompleteEventSet.carrier) ⊆ X.carrier from
    Finset.sup_le (f := CompleteEventSet.carrier) fun Z hZ ↦
      (Finset.mem_filter.mp hZ).2.trans Finset.inter_subset_left
  inf_le_right X Y := show
      ((Finset.univ.filter fun Z : CompleteEventSet D ↦
        Z.carrier ⊆ X.carrier ∩ Y.carrier).sup CompleteEventSet.carrier) ⊆ Y.carrier from
    Finset.sup_le (f := CompleteEventSet.carrier) fun Z hZ ↦
      (Finset.mem_filter.mp hZ).2.trans Finset.inter_subset_right
  le_inf Z X Y hZX hZY := show
      Z.carrier ⊆ (Finset.univ.filter fun W : CompleteEventSet D ↦
        W.carrier ⊆ X.carrier ∩ Y.carrier).sup CompleteEventSet.carrier from
    Finset.le_sup (f := CompleteEventSet.carrier)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ Z, Finset.subset_inter hZX hZY⟩)
  sSup S := by
    classical
    exact ⟨(Finset.univ.filter fun Z : CompleteEventSet D ↦ Z ∈ S).sup CompleteEventSet.carrier,
      isCompleteEventSet_sup_finset _ _ fun Z _ ↦ Z.isComplete⟩
  isLUB_sSup S := by
    classical
    refine ⟨fun Z hZS ↦ ?_, fun U hU ↦ ?_⟩
    · change Z.carrier ⊆ (Finset.univ.filter fun W : CompleteEventSet D ↦ W ∈ S).sup
        CompleteEventSet.carrier
      exact Finset.le_sup (f := CompleteEventSet.carrier)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ Z, hZS⟩)
    · change (Finset.univ.filter fun W : CompleteEventSet D ↦ W ∈ S).sup
        CompleteEventSet.carrier ⊆ U.carrier
      refine Finset.sup_le (f := CompleteEventSet.carrier) fun Z hZ ↦ ?_
      rw [Finset.mem_filter] at hZ
      exact hU hZ.2
  sInf S := by
    classical
    exact ⟨(Finset.univ.filter fun Z : CompleteEventSet D ↦ ∀ W ∈ S, Z.carrier ⊆ W.carrier).sup
        CompleteEventSet.carrier,
      isCompleteEventSet_sup_finset _ _ fun Z _ ↦ Z.isComplete⟩
  isGLB_sInf S := by
    classical
    refine ⟨fun W hWS ↦ ?_, fun Z hZ ↦ ?_⟩
    · change (Finset.univ.filter fun Z : CompleteEventSet D ↦
          ∀ W ∈ S, Z.carrier ⊆ W.carrier).sup CompleteEventSet.carrier ⊆ W.carrier
      refine Finset.sup_le (f := CompleteEventSet.carrier) fun Z hZ ↦ ?_
      rw [Finset.mem_filter] at hZ
      exact hZ.2 W hWS
    · change Z.carrier ⊆ (Finset.univ.filter fun W : CompleteEventSet D ↦
        ∀ U ∈ S, W.carrier ⊆ U.carrier).sup CompleteEventSet.carrier
      exact Finset.le_sup (f := CompleteEventSet.carrier)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ Z, hZ⟩)
  top :=
    ⟨(Finset.univ : Finset (CompleteEventSet D)).sup CompleteEventSet.carrier,
      isCompleteEventSet_sup_finset _ _ fun Z _ ↦ Z.isComplete⟩
  le_top X := show X.carrier ⊆ (Finset.univ : Finset (CompleteEventSet D)).sup
      CompleteEventSet.carrier from
    Finset.le_sup (f := CompleteEventSet.carrier) (Finset.mem_univ X)

/-- The join `X ⊔ Y` in `CompleteEventSet D` has carrier `X.carrier ∪ Y.carrier`. -/
@[simp, grind =]
lemma completeEventSet_sup_carrier [Fintype E] [DecidableEq E] (X Y : CompleteEventSet D) :
    (X ⊔ Y).carrier = X.carrier ∪ Y.carrier := by
  refine Finset.Subset.antisymm ?_ (Finset.union_subset (le_sup_left (a := X) (b := Y))
    (le_sup_right (a := X) (b := Y)))
  let U : CompleteEventSet D :=
    ⟨X.carrier ∪ Y.carrier, isCompleteEventSet_union X.isComplete Y.isComplete⟩
  exact sup_le (a := X) (b := Y) (c := U) Finset.subset_union_left Finset.subset_union_right

/-- The meet `X ⊓ Y` in `CompleteEventSet D` has carrier equal to the union of all complete event
sets contained in `X.carrier ∩ Y.carrier`. -/
lemma completeEventSet_inf_carrier [Fintype E] [DecidableEq E] (X Y : CompleteEventSet D) :
    (X ⊓ Y).carrier =
      (Finset.univ.filter fun Z : CompleteEventSet D ↦
        Z.carrier ⊆ X.carrier ∩ Y.carrier).sup CompleteEventSet.carrier := by
  refine Finset.Subset.antisymm ?_ ?_
  · refine Finset.le_sup (f := CompleteEventSet.carrier) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ (X ⊓ Y), Finset.subset_inter (inf_le_left (a := X) (b := Y))
        (inf_le_right (a := X) (b := Y))⟩)
  · refine Finset.sup_le (f := CompleteEventSet.carrier) fun Z hZ ↦ ?_
    have hXY := Finset.subset_inter_iff.mp (Finset.mem_filter.mp hZ).2
    exact le_inf (a := X) (b := Y) (c := Z) hXY.1 hXY.2

/-- The greatest complete event set `⊤` in `CompleteEventSet D` is the union of all complete event
sets of `D`. -/
lemma completeEventSet_top_carrier [Fintype E] [DecidableEq E] :
    (⊤ : CompleteEventSet D).carrier =
      (Finset.univ : Finset (CompleteEventSet D)).sup CompleteEventSet.carrier := by
  refine Finset.Subset.antisymm ?_ ?_
  · exact Finset.le_sup (f := CompleteEventSet.carrier) (Finset.mem_univ (⊤ : CompleteEventSet D))
  · exact Finset.sup_le (f := CompleteEventSet.carrier) fun Z _ ↦ (le_top : Z ≤ ⊤)

/-- An element `e : E` lies in `X ⊓ Y` iff there exists a complete set `Z ⊆ X.carrier ∩ Y.carrier`
containing `e`. -/
lemma mem_completeEventSet_inf_iff [Fintype E] [DecidableEq E] {X Y : CompleteEventSet D}
    {e : E} :
    e ∈ (X ⊓ Y).carrier ↔
      ∃ Z : CompleteEventSet D, Z ≤ X ∧ Z ≤ Y ∧ e ∈ Z.carrier := by
  refine ⟨fun he ↦ ?_, fun ⟨Z, hZX, hZY, heZ⟩ ↦ ?_⟩
  · rw [completeEventSet_inf_carrier] at he
    obtain ⟨Z, hZ, heZ⟩ : ∃ Z ∈ Finset.univ.filter
        (fun Z : CompleteEventSet D ↦ Z.carrier ⊆ X.carrier ∩ Y.carrier), e ∈ Z.carrier := by
      by_contra! hnone
      have hsub : (Finset.univ.filter fun Z : CompleteEventSet D ↦
          Z.carrier ⊆ X.carrier ∩ Y.carrier).sup CompleteEventSet.carrier ⊆
            (Finset.univ.filter fun Z : CompleteEventSet D ↦
              Z.carrier ⊆ X.carrier ∩ Y.carrier).sup (fun Z ↦ Z.carrier.erase e) := by
        refine Finset.sup_le fun Z hZ ↦ ?_
        rw [← Finset.erase_eq_of_notMem (hnone Z hZ)]
        exact Finset.le_sup (f := fun Z : CompleteEventSet D ↦ Z.carrier.erase e) hZ
      have hbad : (Finset.univ.filter fun Z : CompleteEventSet D ↦
          Z.carrier ⊆ X.carrier ∩ Y.carrier).sup (fun Z ↦ Z.carrier.erase e) ⊆
            ((Finset.univ : Finset E).erase e) := by
        refine Finset.sup_le fun Z _ x hx ↦ ?_
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
      exact (Finset.mem_erase.mp (hbad (hsub he))).1 rfl
    rw [Finset.mem_filter] at hZ
    have hXY := Finset.subset_inter_iff.mp hZ.2
    exact ⟨Z, hXY.1, hXY.2, heZ⟩
  · have hle : Z ≤ X ⊓ Y := le_inf hZX hZY
    exact hle heZ

/-- Every element `e` enabled in a `DSC` belongs to `(⊤ : CompleteEventSet D.toPreDSC)`. -/
lemma mem_top_carrier_of_isEnabled [Fintype E] [DecidableEq E] {D : DSC E} {e : E}
    (he : D.IsEnabled e) : e ∈ (⊤ : CompleteEventSet D.toPreDSC).carrier := by
  obtain ⟨X, hX, heX⟩ := (D.mem_exists_complete_iff_isEnabled).mpr he
  exact (le_top (a := (⟨X, hX⟩ : CompleteEventSet D.toPreDSC))) heX

/-- When every event of a `DSC` is enabled (`D.NonemptyDepSets`), `(⊤ : rdp D).carrier = univ`. -/
lemma completeEventSet_top_carrier_eq_univ [Fintype E] [DecidableEq E] {D : DSC E}
    (hD : D.NonemptyDepSets) :
    (⊤ : CompleteEventSet D.toPreDSC).carrier = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun e ↦ mem_top_carrier_of_isEnabled (hD e)

end CompleteEventSetLattice

/-! ### 3. Single-Step Accretion & Covering Characterization -/

section SingleStepAccretion

variable {E : Type*} [DecidableEq E] [Finite E]

/-- **Single-Step Accretion Lemma**: when `X` is a nonempty complete event set of a `DSC`, there
exists `e ∈ X` such that `X.erase e` is also complete. -/
theorem exists_erase_isComplete (D : DSC E) {X : Finset E}
    (hX : IsCompleteEventSet D.toPreDSC X) (hne : X.Nonempty) :
    ∃ e ∈ X, IsCompleteEventSet D.toPreDSC (X.erase e) := by
  classical
  have := Fintype.ofFinite E
  let S : Finset (Finset E) := Finset.univ.filter fun M ↦ IsCompleteEventSet D.toPreDSC M ∧ M ⊂ X
  obtain ⟨M, hM_mem, hMmax⟩ := Finset.exists_max_image S Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCompleteEventSet_empty _,
      Finset.empty_ssubset.mpr hne⟩⟩
  obtain ⟨hMc, hMX⟩ := (Finset.mem_filter.mp hM_mem).2
  obtain ⟨e, heX, heM⟩ : ∃ e ∈ X, e ∉ M := by
    by_contra! hsub
    exact hMX.ne (Finset.Subset.antisymm hMX.1 hsub)
  obtain ⟨Y, hYD, hYX⟩ := hX e heX
  have heY : e ∉ Y := D.notMem_of_mem_deps hYD
  have hMY_sub : M ∪ Y ⊆ X.erase e :=
    Finset.union_subset
      (Finset.subset_erase.mpr ⟨hMX.1, heM⟩)
      (Finset.subset_erase.mpr ⟨hYX, heY⟩)
  have hMY_ssub : M ∪ Y ⊂ X :=
    Finset.ssubset_of_subset_of_ssubset hMY_sub (Finset.erase_ssubset heX)
  have hMY_comp : IsCompleteEventSet D.toPreDSC (M ∪ Y) :=
    isCompleteEventSet_union hMc (D.complete_of_mem_deps hYD)
  have hcard_le : (M ∪ Y).card ≤ M.card :=
    hMmax (M ∪ Y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMY_comp, hMY_ssub⟩)
  have hMY_eq : M ∪ Y = M :=
    (Finset.eq_of_subset_of_card_le Finset.subset_union_left hcard_le).symm
  have hYM : Y ⊆ M := hMY_eq ▸ Finset.subset_union_right
  have hM_insert_comp : IsCompleteEventSet D.toPreDSC (insert e M) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxM
    · exact ⟨Y, hYD, hYM.trans (Finset.subset_insert _ _)⟩
    · obtain ⟨Z, hZD, hZM⟩ := hMc x hxM
      exact ⟨Z, hZD, hZM.trans (Finset.subset_insert _ _)⟩
  have hMe_eq_X : insert e M = X := by
    by_contra hne_ins
    have hss : insert e M ⊂ X :=
      lt_of_le_of_ne (Finset.insert_subset_iff.mpr ⟨heX, hMX.1⟩) hne_ins
    have hle := hMmax (insert e M) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM_insert_comp, hss⟩)
    have hcard_lt : M.card < (insert e M).card := by
      rw [Finset.card_insert_of_notMem heM]; omega
    exact hcard_lt.not_ge hle
  have hM_eq_erase : X.erase e = M := by
    rw [← hMe_eq_X, Finset.erase_insert heM]
  exact ⟨e, heX, hM_eq_erase ▸ hMc⟩

/-- Between any two complete event sets `Y < X` of a `DSC`, there exists a complete set `Z` with
`Y < Z ≤ X` and `#(Z.carrier \ Y.carrier) = 1`. -/
theorem exists_sdiff_card_one_of_lt (D : DSC E) {Y X : CompleteEventSet D.toPreDSC}
    (hYX : Y < X) :
    ∃ Z : CompleteEventSet D.toPreDSC, Y < Z ∧ Z ≤ X ∧ (Z.carrier \ Y.carrier).card = 1 := by
  classical
  have := Fintype.ofFinite E
  suffices h : ∀ n : ℕ, ∀ X : CompleteEventSet D.toPreDSC, Y < X →
      (X.carrier \ Y.carrier).card = n →
      ∃ Z : CompleteEventSet D.toPreDSC, Y < Z ∧ Z ≤ X ∧ (Z.carrier \ Y.carrier).card = 1 from
    h (X.carrier \ Y.carrier).card X hYX rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X hYX hcard
    rcases le_or_gt n 1 with hn1 | hn1
    · have hne : (X.carrier \ Y.carrier).Nonempty :=
        Finset.sdiff_nonempty.mpr fun hsub ↦ (not_le_of_gt hYX) hsub
      have hpos : 0 < (X.carrier \ Y.carrier).card := Finset.card_pos.mpr hne
      have heq1 : (X.carrier \ Y.carrier).card = 1 := by omega
      exact ⟨X, hYX, le_rfl, heq1⟩
    · let S : Finset (Finset E) :=
        Finset.univ.filter fun M ↦ IsCompleteEventSet D.toPreDSC M ∧ Y.carrier ⊆ M ∧ M ⊂ X.carrier
      obtain ⟨M, hM_mem, hMmax⟩ := Finset.exists_max_image S Finset.card
        ⟨Y.carrier, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Y.isComplete, le_rfl, hYX⟩⟩
      obtain ⟨hMc, hYM, hMX⟩ := (Finset.mem_filter.mp hM_mem).2
      obtain ⟨e, heX, heM⟩ : ∃ e ∈ X.carrier, e ∉ M := by
        by_contra! hsub
        exact hMX.ne (Finset.Subset.antisymm hMX.1 hsub)
      obtain ⟨W, hWD, hWX⟩ := X.isComplete e heX
      have heW : e ∉ W := D.notMem_of_mem_deps hWD
      have hMW_sub : M ∪ W ⊆ X.carrier.erase e :=
        Finset.union_subset (Finset.subset_erase.mpr ⟨hMX.1, heM⟩)
          (Finset.subset_erase.mpr ⟨hWX, heW⟩)
      have hMW_ssub : M ∪ W ⊂ X.carrier :=
        Finset.ssubset_of_subset_of_ssubset hMW_sub (Finset.erase_ssubset heX)
      have hMW_comp : IsCompleteEventSet D.toPreDSC (M ∪ W) :=
        isCompleteEventSet_union hMc (D.complete_of_mem_deps hWD)
      have hcard_le : (M ∪ W).card ≤ M.card :=
        hMmax (M ∪ W) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMW_comp,
          hYM.trans Finset.subset_union_left, hMW_ssub⟩)
      have hMY_eq : M ∪ W = M :=
        (Finset.eq_of_subset_of_card_le Finset.subset_union_left hcard_le).symm
      have hWM : W ⊆ M := hMY_eq ▸ Finset.subset_union_right
      have hMe_comp : IsCompleteEventSet D.toPreDSC (insert e M) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxM
        · exact ⟨W, hWD, hWM.trans (Finset.subset_insert _ _)⟩
        · obtain ⟨Z, hZD, hZM⟩ := hMc x hxM
          exact ⟨Z, hZD, hZM.trans (Finset.subset_insert _ _)⟩
      have hMe_eq_X : insert e M = X.carrier := by
        by_contra hne_ins
        have hss : insert e M ⊂ X.carrier :=
          lt_of_le_of_ne (Finset.insert_subset_iff.mpr ⟨heX, hMX.1⟩) hne_ins
        have hle := hMmax (insert e M) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hMe_comp, hYM.trans (Finset.subset_insert _ _), hss⟩)
        have hcard_lt : M.card < (insert e M).card := by
          rw [Finset.card_insert_of_notMem heM]; omega
        exact hcard_lt.not_ge hle
      have hYM_strict : Y < ⟨M, hMc⟩ := by
        refine lt_of_le_of_ne hYM ?_
        intro heq
        have hY_eq_M : Y.carrier = M := congrArg CompleteEventSet.carrier heq
        have hcard1 : (X.carrier \ Y.carrier).card = 1 := by
          rw [← hMe_eq_X, ← hY_eq_M, Finset.insert_sdiff_cancel (hY_eq_M ▸ heM),
            Finset.card_singleton]
        omega
      let Mset : CompleteEventSet D.toPreDSC := ⟨M, hMc⟩
      have hMX_le : Mset ≤ X := hMX.1
      have hcard_M : (M \ Y.carrier).card < n := by
        rw [← hcard]
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset
          (Finset.sdiff_subset_sdiff hMX.1 le_rfl)).mpr ⟨e, Finset.mem_sdiff.mpr ⟨heX, ?_⟩, ?_⟩)
        · exact fun heY ↦ heM (hYM heY)
        · exact fun heM' ↦ heM (Finset.mem_sdiff.mp heM').1
      obtain ⟨Z, hYZ, hZM, hZcard⟩ := ih (M \ Y.carrier).card hcard_M Mset hYM_strict rfl
      exact ⟨Z, hYZ, hZM.trans hMX_le, hZcard⟩

/-- Covering characterization in `rdp D` (`CompleteEventSet D.toPreDSC`): `Y ⋖ X` if and only if
`Y.carrier ⊂ X.carrier` and `(X.carrier \ Y.carrier).card = 1`. -/
theorem covBy_iff_card_sdiff_eq_one (D : DSC E) {Y X : CompleteEventSet D.toPreDSC} :
    Y ⋖ X ↔ Y.carrier ⊂ X.carrier ∧ (X.carrier \ Y.carrier).card = 1 := by
  refine ⟨fun ⟨hYX, hno⟩ ↦ ⟨hYX, ?_⟩, fun ⟨hYX, hcard⟩ ↦ ⟨hYX, fun Z hYZ hZX ↦ ?_⟩⟩
  · obtain ⟨Z, hYZ, hZX, hcard1⟩ := exists_sdiff_card_one_of_lt D hYX
    rcases lt_or_eq_of_le hZX with hlt | rfl
    · exact (hno hYZ hlt).elim
    · exact hcard1
  · have hsub : Z.carrier \ Y.carrier ⊆ X.carrier \ Y.carrier :=
      Finset.sdiff_subset_sdiff hZX.1 le_rfl
    have hZ_ne : (Z.carrier \ Y.carrier).Nonempty :=
      Finset.sdiff_nonempty.mpr fun h ↦ hYZ.not_ge h
    have hle1 : (Z.carrier \ Y.carrier).card ≤ 1 := hcard ▸ Finset.card_le_card hsub
    have heq_sdiff : Z.carrier \ Y.carrier = X.carrier \ Y.carrier :=
      Finset.eq_of_subset_of_card_le hsub (by have := Finset.card_pos.mpr hZ_ne; omega)
    have hXY_sub : X.carrier ⊆ Z.carrier := by
      intro x hx
      by_cases hxY : x ∈ Y.carrier
      · exact hYZ.1 hxY
      · have : x ∈ Z.carrier \ Y.carrier := heq_sdiff ▸ Finset.mem_sdiff.mpr ⟨hx, hxY⟩
        exact (Finset.mem_sdiff.mp this).1
    exact hZX.not_ge hXY_sub

/-- Equivalent covering characterization in `rdp D`: `Y ⋖ X` iff there exists `e ∉ Y.carrier` such
that `X.carrier = insert e Y.carrier`. -/
theorem covBy_iff_exists_insert (D : DSC E) {Y X : CompleteEventSet D.toPreDSC} :
    Y ⋖ X ↔ ∃ e : E, e ∉ Y.carrier ∧ X.carrier = insert e Y.carrier := by
  rw [covBy_iff_card_sdiff_eq_one]
  refine ⟨fun ⟨hYX, hcard⟩ ↦ ?_, fun ⟨e, heY, hXeq⟩ ↦ ?_⟩
  · obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hcard
    have he_mem : e ∈ X.carrier \ Y.carrier := he_eq ▸ Finset.mem_singleton_self e
    obtain ⟨heX, heY⟩ := Finset.mem_sdiff.mp he_mem
    refine ⟨e, heY, ?_⟩
    ext x
    rw [Finset.mem_insert]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx.elim (fun h ↦ h ▸ heX) (fun h ↦ hYX.1 h)⟩
    by_cases hxY : x ∈ Y.carrier
    · exact Or.inr hxY
    · have : x ∈ ({e} : Finset E) := he_eq ▸ Finset.mem_sdiff.mpr ⟨hx, hxY⟩
      exact Or.inl (Finset.mem_singleton.mp this)
  · refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hXeq ▸ Finset.subset_insert _ _, ?_⟩, ?_⟩
    · intro h
      have : e ∈ Y.carrier := h ▸ hXeq ▸ Finset.mem_insert_self e Y.carrier
      exact heY this
    · rw [hXeq, Finset.insert_sdiff_cancel heY, Finset.card_singleton]

end SingleStepAccretion

/-! ### 4. Poset Join-Irreducibility (`PosetSupIrred`, Section 3 line 129) -/

section PosetSupIrred

/-- Poset-theoretic join-irreducibility in an arbitrary poset `P`: no collection of elements not
including `x` has `x` as its least upper bound (`IsLUB`). Equivalently, `x` is not the `IsLUB` of
`{y | y < x}`. -/
def PosetSupIrred {P : Type*} [PartialOrder P] (x : P) : Prop :=
  ¬ IsLUB {y : P | y < x} x

lemma posetSupIrred_def {P : Type*} [PartialOrder P] (x : P) :
    PosetSupIrred x = ¬ IsLUB {y : P | y < x} x := rfl

@[simp, grind =]
lemma posetSupIrred_iff {P : Type*} [PartialOrder P] {x : P} :
    PosetSupIrred x ↔ ¬ IsLUB {y : P | y < x} x := Iff.rfl

/-- An element `x` of a poset `P` satisfies `PosetSupIrred x` iff no subset `S` disjoint from `{x}`
has `IsLUB S x`. -/
theorem posetSupIrred_iff_forall_not_isLUB {P : Type*} [PartialOrder P] {x : P} :
    PosetSupIrred x ↔ ∀ S : Set P, x ∉ S → ¬ IsLUB S x := by
  refine ⟨fun h S hxS hlub ↦ h ?_, fun h hlub ↦ h {y | y < x} (lt_irrefl x) hlub⟩
  have hsub : S ⊆ {y : P | y < x} := fun y hy ↦
    lt_of_le_of_ne (hlub.1 hy) fun hxy ↦ hxS (hxy ▸ hy)
  refine ⟨fun y hy ↦ le_of_lt hy, fun u hu ↦ hlub.2 fun y hy ↦ hu (hsub hy)⟩

/-- In a poset with a globally least element `⊥`, `⊥` is not `PosetSupIrred`. -/
theorem not_posetSupIrred_bot {P : Type*} [PartialOrder P] [OrderBot P] :
    ¬ PosetSupIrred (⊥ : P) := by
  rw [posetSupIrred_iff, not_not]
  refine ⟨fun _ h ↦ False.elim (not_lt_of_ge bot_le h), fun _ _ ↦ bot_le⟩

/-- If `x` is a locally minimal element (`IsMin x`) in a poset with another element not above `x`
(i.e. `x` is not globally least), then `PosetSupIrred x` holds. -/
theorem posetSupIrred_of_isMin_of_not_forall_le {P : Type*} [PartialOrder P] {x : P}
    (hx : IsMin x) (hnot : ∃ z : P, ¬ x ≤ z) : PosetSupIrred x := by
  intro hlub
  obtain ⟨z, hz⟩ := hnot
  have hmem : {y : P | y < x} = ∅ := by
    ext y
    exact ⟨fun hy ↦ (hx hy.le).not_gt hy, fun h ↦ h.elim⟩
  rw [hmem] at hlub
  exact hz (hlub.2 fun _ h ↦ h.elim)

/-- In a finite lattice `L`, `PosetSupIrred x ↔ SupIrred x`. -/
theorem posetSupIrred_iff_supIrred {L : Type*} [SemilatticeSup L] [OrderBot L] [Finite L]
    {x : L} : PosetSupIrred x ↔ SupIrred x := by
  classical
  have := Fintype.ofFinite L
  refine ⟨fun hpx ↦ ⟨fun hmin ↦ ?_, fun a b hab ↦ ?_⟩, fun hx hlub ↦ ?_⟩
  · have hbot : x = ⊥ := eq_bot_iff.mpr (hmin bot_le)
    exact not_posetSupIrred_bot (hbot ▸ hpx)
  · by_contra hne
    rw [not_or] at hne
    have ha : a < x := lt_of_le_of_ne (hab ▸ le_sup_left) hne.1
    have hb : b < x := lt_of_le_of_ne (hab ▸ le_sup_right) hne.2
    refine hpx ⟨fun _ hy ↦ le_of_lt hy, fun u hu ↦ ?_⟩
    exact hab ▸ sup_le (hu ha) (hu hb)
  · let S := Finset.univ.filter fun y : L ↦ y < x
    have hx_eq : S.sup id = x := by
      refine le_antisymm (Finset.sup_le fun y hy ↦ (Finset.mem_filter.mp hy).2.le)
        (hlub.2 fun y hy ↦ ?_)
      exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
    have hex : ∃ y ∈ S, x ≤ y := by
      clear hlub
      suffices h : ∀ T : Finset L, T.sup id = x → ∃ y ∈ T, x ≤ y from h S hx_eq
      intro T hT
      induction T using Finset.induction_on with
      | empty =>
        simp only [Finset.sup_empty] at hT
        exact False.elim (hx.not_isMin (hT ▸ isMin_bot))
      | @insert a s ha ih =>
        rw [Finset.sup_insert, id_eq] at hT
        rcases hx.2 hT with ha' | hs'
        · exact ⟨a, Finset.mem_insert_self _ _, ha'.symm.le⟩
        · obtain ⟨y, hy, hxy⟩ := ih hs'
          exact ⟨y, Finset.mem_insert_of_mem hy, hxy⟩
    obtain ⟨y, hyS, hxy⟩ := hex
    exact (Finset.mem_filter.mp hyS).2.not_ge hxy

end PosetSupIrred

/-! ### 5. Running Example `S₇` (Figure 3 / Section 1) -/

section RunningExampleS7

/-- The three events `a`, `b`, `c` of the paper's running example (`a` depends on `b` or `c`). -/
inductive S7Event : Type
  | a : S7Event
  | b : S7Event
  | c : S7Event
  deriving DecidableEq, Repr

/-- `Fintype` structure on `S7Event` enumerating the three events `a`, `b`, and `c`. -/
instance instFintypeS7Event : Fintype S7Event where
  elems := {.a, .b, .c}
  complete x := by cases x <;> decide

@[simp]
lemma card_s7Event : Fintype.card S7Event = 3 := rfl

/-- The running example DSC `s7DSC`: `b` and `c` have no prerequisites (`{∅}`), while `a` depends
on `{b}` or `{c}`. -/
def s7DSC : DSC S7Event where
  deps
    | .a => {{.b}, {.c}}
    | .b => {∅}
    | .c => {∅}
  complete_of_mem_deps := by
    intro e Y hY
    cases e <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hY
    · rcases hY with rfl | rfl <;> intro x hx <;>
        rcases Finset.mem_singleton.mp hx with rfl <;> exact ⟨∅, by simp, Finset.empty_subset _⟩
    · subst hY; exact isCompleteEventSet_empty _
    · subst hY; exact isCompleteEventSet_empty _
  notMem_of_mem_deps := by
    intro e Y hY
    cases e <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hY <;>
      rcases hY with rfl | rfl <;> decide

@[simp]
lemma s7DSC_deps_a : s7DSC.deps .a = ({({S7Event.b}), ({S7Event.c})} : Finset (Finset S7Event)) :=
  rfl

@[simp]
lemma s7DSC_deps_b : s7DSC.deps .b = ({∅} : Finset (Finset S7Event)) := rfl

@[simp]
lemma s7DSC_deps_c : s7DSC.deps .c = ({∅} : Finset (Finset S7Event)) := rfl

/-- The reachable dependency poset of `s7DSC` has cardinality 7 (the centered hexagon `S₇`). -/
theorem card_completeEventSet_s7DSC : Fintype.card (CompleteEventSet s7DSC.toPreDSC) = 7 := by
  decide

end RunningExampleS7

end Papers.arxiv_2004_05688
