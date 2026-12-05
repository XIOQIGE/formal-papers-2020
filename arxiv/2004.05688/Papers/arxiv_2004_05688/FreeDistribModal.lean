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

public import PaperLib.Order.PartialOrder.SeriesParallel.Basic
public import Mathlib.Order.Hom.BoundedLattice
public import Mathlib.Order.Nucleus
public import Mathlib.Order.UpperLower.Closure
public import Mathlib.Order.UpperLower.CompleteLattice
public import Papers.arxiv_2004_05688.BrunsLakser

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Order.UpperLower.Principal
import Mathlib.Tactic.FinCases

/-!
# Free Distributive Lattices and the Modal Logic of Dependencies

Formalization of Section 5 (internal intuitionistic modal logic and Moggi computational monad
laws for Heyting nuclei, free bounded distributive lattices over posets, the compound `UBL`
construction, Theorem 5.1 lifting closure operators and version parameterizations to join-preserving
nuclei on `UBL`, and verification of Figures 5 and 6) of Gershom Bazerman and Raymond Puzio,
*The Topological and Logical Structure of Concurrency and Dependency via Distributive Lattices*
(`arXiv:2004.05688v1`), verified under standard Lean axioms.

## Main declarations

- `nucleus_unit_law`, `nucleus_join_idem_law`, `nucleus_map_himp_law`, `nucleus_map_inf_law`,
  `nucleus_strength`, `nucleus_strength_himp`, `heyting_internal_eval`,
  `heyting_internal_eval_himp`, `nucleus_internal_bind`, `nucleus_internal_bind_himp`,
  `heytingDoubleHimpNucleus`: intuitionistic modal logic axioms, Moggi computational monad laws,
  and the relative double-implication nucleus on any `HeytingAlgebra`.
- `freeDistribAtom`, `upperClosure_sup_upperClosure`, `eq_finset_inf_sup_freeDistribAtom`,
  `freeDistribLift`, `freeDistribLift_atom`, `freeDistribLift_unique`, `freeDistribMap`,
  `freeDistribProperOrderIso`: canonical atom embedding, convolution law, disjunctive normal form
  decomposition, universal property, functoriality, and linear-order characterization of the free
  bounded distributive lattice `UpperSet (LowerSet Q)` over a poset `Q`.
- `UBLOrder`, `UBL`, `ublAtom`: the compound free distributive lattice over the join-irreducibles
  of a poset `P` in specification/Hasse-diagram order (`UBLOrder P`) and set-inclusion order
  (`UBL P`).
- `upperSetPreimageBoundedLatticeHom`, `upperSetPreimageNucleus`, `upperSetImageNucleus`,
  `rangeUpperSetPreimageOrderIso`, `rangeUpperSetImageOrderIso`, `ublPreimageNucleus`,
  `ublUpperImageNucleus`, `posetClosureLift`, `posetClosureUBLOrderNucleus`,
  `posetClosureUBLNucleus`, `dscEventUpgradeClosure`, `dscEventUpgradeUBLOrderNucleus`,
  `dscEventUpgradeUBLNucleus`: Theorem 5.1 establishing that any poset closure operator (and in
  particular any idempotent enablement-preserving DSC version upgrade) induces a join-preserving
  `Nucleus` on `UBLOrder` and `UBL`.
- `discreteTwoDSC`, `chainTwoDSC`, `veeThreeDSC`, `card_freeDistrib_discreteTwo`,
  `card_ubl_discreteTwo`, `card_ubl_chainTwo`, `card_ubl_veeThree`,
  `exists_nucleus_not_map_sup_ubl`: verification of Figure 5 (`6`, `4`, and `7` elements) and
  existence of a nucleus on `UBL` not preserving binary joins (line 523).
- `card_ubl_s7`, `card_ublOrder_s7`, `s7Fig4Closure`, `card_closed_s7Fig4Closure`,
  `card_closed_posetClosureLift_s7Fig4`, `card_fixedPoints_s7Fig4_ubl`,
  `fixedPointsS7Fig4OrderIsoFin4`, `s7EventUpgradeClosure`,
  `card_fixedPoints_s7EventUpgrade_ubl`: verification of Figure 6 (`20` elements and the
  4-element linear fixed-point chain `true < bc < a_b a_c < false` under the Figure 4 closure,
  alongside the 8-element fixed-point sublattice of the asymmetric `v(b) = c` upgrade).

## Source correspondence

- `topo-logic-draft.tex`: Section 5 (lines 419–524), internal
  intuitionistic modal logic and Moggi monad laws (lines 426–429), Figure 5 (lines 438–474),
  free distributive lattice over a poset and `UBL` (lines 476–483), Theorem 5.1 (lines 490–495),
  Figure 6 (lines 502–522), non-join-preserving nuclei on free distributive lattices (line 523).

## Formalization Notes

1. In Section 5 (line 521) of `arXiv:2004.05688v1`, the prose sentence *"in this case the lattice
   of 21 elements reduces to a linear order of four elements (true, false, `bc`, `a_b a_c`)"*
   writes `21` for the Hasse diagram in Figure 6, which actually contains `20` elements
   (`card_ubl_s7`).
2. In Figure 6 and line 521 of `arXiv:2004.05688v1`, the 4 underlined fixed points (`true`, `bc`,
   `a_b a_c`, `false`) arise from lifting the 3-point symmetric closure of Figure 4 (`∅`, `{b, c}`,
   `{a, b, c}`), whereas the asymmetric `v(b) = c` event-upgrade closure also fixes `{c}` and
   `{a, c}`, producing `8` fixed points in `UBL(S₇)`. Theorem 5.1 holds for every poset closure
   operator (`posetClosureUBLOrderNucleus`, `posetClosureUBLNucleus`), and for every DSC event
   upgrade `v` satisfying idempotence and the enablement-preservation condition
   `hv_self : ∀ e Y, Y ∈ D.deps e → Y.image v ∈ D.deps (v e)` omitted from Definition 4.1's literal
   statement (`dscEventUpgradeUBLOrderNucleus`, `dscEventUpgradeUBLNucleus`).
-/

public section

namespace Papers.arxiv_2004_05688

/-! ### 1. Intuitionistic Modal Logic and Moggi Computational Monad Laws (`lines 426–433`) -/

section ModalMonadLaws

variable {L : Type*} [HeytingAlgebra L]

/-- Unit law of the internal modal logic induced by a nucleus `j` (`x ⇨ j x = ⊤`). -/
theorem nucleus_unit_law (j : Nucleus L) (x : L) : x ⇨ j x = ⊤ :=
  himp_eq_top_iff.mpr Nucleus.le_apply

/-- Idempotence / join law of the internal modal logic induced by a nucleus `j`
(`j (j x) ⇨ j x = ⊤` and `j (j x) = j x`). -/
theorem nucleus_join_idem_law (j : Nucleus L) (x : L) :
    j (j x) ⇨ j x = ⊤ ∧ j (j x) = j x :=
  ⟨himp_eq_top_iff.mpr (j.idempotent x).le, j.idempotent x⟩

/-- Modal distribution over implication in a Heyting algebra: `(x ⇨ y) ≤ (j x ⇨ j y)` and
equivalently `(x ⇨ y) ⇨ (j x ⇨ j y) = ⊤`. -/
theorem nucleus_map_himp_law (j : Nucleus L) (x y : L) :
    x ⇨ y ≤ j x ⇨ j y ∧ (x ⇨ y) ⇨ (j x ⇨ j y) = ⊤ := by
  have hle : x ⇨ y ≤ j x ⇨ j y := by
    rw [le_himp_iff]
    calc (x ⇨ y) ⊓ j x
      _ ≤ j (x ⇨ y) ⊓ j x := inf_le_inf_right (j x) Nucleus.le_apply
      _ = j ((x ⇨ y) ⊓ x) := (map_inf j (x ⇨ y) x).symm
      _ ≤ j y := j.monotone himp_inf_le
  exact ⟨hle, himp_eq_top_iff.mpr hle⟩

/-- Exact preservation of binary conjunction (meet) under a nucleus `j`. -/
theorem nucleus_map_inf_law (j : Nucleus L) (x y : L) : j (x ⊓ y) = j x ⊓ j y :=
  map_inf j x y

/-- Tensorial strength of a nucleus `j` as a computational modality: `x ⊓ j y ≤ j (x ⊓ y)`. -/
theorem nucleus_strength (j : Nucleus L) (x y : L) : x ⊓ j y ≤ j (x ⊓ y) := by
  calc x ⊓ j y
    _ ≤ j x ⊓ j y := inf_le_inf_right (j y) Nucleus.le_apply
    _ = j (x ⊓ y) := (map_inf j x y).symm

/-- Internal implication form of tensorial strength: `(x ⊓ j y) ⇨ j (x ⊓ y) = ⊤`. -/
theorem nucleus_strength_himp (j : Nucleus L) (x y : L) : (x ⊓ j y) ⇨ j (x ⊓ y) = ⊤ :=
  himp_eq_top_iff.mpr (nucleus_strength j x y)

/-- Internal Heyting evaluation (modus ponens): `x ⊓ (x ⇨ y) ≤ y`. -/
theorem heyting_internal_eval (x y : L) : x ⊓ (x ⇨ y) ≤ y :=
  inf_himp_le

/-- Internal implication form of Heyting evaluation: `(x ⊓ (x ⇨ y)) ⇨ y = ⊤`. -/
theorem heyting_internal_eval_himp (x y : L) : (x ⊓ (x ⇨ y)) ⇨ y = ⊤ :=
  himp_eq_top_iff.mpr (heyting_internal_eval x y)

/-- Internal Moggi monadic bind law derived from strength, internal evaluation, and idempotence:
`j x ⊓ (x ⇨ j y) ≤ j y`. -/
theorem nucleus_internal_bind (j : Nucleus L) (x y : L) : j x ⊓ (x ⇨ j y) ≤ j y := by
  calc j x ⊓ (x ⇨ j y)
    _ = (x ⇨ j y) ⊓ j x := inf_comm _ _
    _ ≤ j ((x ⇨ j y) ⊓ x) := nucleus_strength j (x ⇨ j y) x
    _ = j (x ⊓ (x ⇨ j y)) := by rw [inf_comm]
    _ ≤ j (j y) := j.monotone (heyting_internal_eval x (j y))
    _ = j y := j.idempotent y

/-- Internal implication form of the Moggi bind law: `(j x ⊓ (x ⇨ j y)) ⇨ j y = ⊤`. -/
theorem nucleus_internal_bind_himp (j : Nucleus L) (x y : L) :
    (j x ⊓ (x ⇨ j y)) ⇨ j y = ⊤ :=
  himp_eq_top_iff.mpr (nucleus_internal_bind j x y)

/-- Relative double-implication nucleus `x ↦ (x ⇨ a) ⇨ a` on any `HeytingAlgebra` `L`. -/
def heytingDoubleHimpNucleus (a : L) : Nucleus L where
  toFun x := (x ⇨ a) ⇨ a
  map_inf' x y := by
    refine le_antisymm (le_inf
      (himp_le_himp_right (himp_le_himp_right inf_le_left))
      (himp_le_himp_right (himp_le_himp_right inf_le_right))) ?_
    have h1 : ((y ⇨ a) ⇨ a) ⊓ ((x ⊓ y) ⇨ a) ≤ x ⇨ a := by
      rw [← himp_himp x y a, inf_comm]
      exact himp_triangle x (y ⇨ a) a
    rw [le_himp_iff, inf_assoc]
    exact (inf_le_inf_left _ h1).trans himp_inf_le
  idempotent' _ := himp_le_himp_right le_himp_himp
  le_apply' _ := le_himp_himp

@[simp, grind =]
lemma heytingDoubleHimpNucleus_apply (a x : L) :
    heytingDoubleHimpNucleus a x = (x ⇨ a) ⇨ a := by rfl

end ModalMonadLaws

/-! ### 2. Free Bounded Distributive Lattice over a Poset and `UBL` (`lines 476–483`) -/

section FreeDistribLattice

local instance instFiniteLowerSetPreorder {α : Type*} [Preorder α] [Finite α] :
    Finite (LowerSet α) :=
  Finite.of_injective (fun s : LowerSet α ↦ (s : Set α)) SetLike.coe_injective

local instance instFiniteUpperSetPreorder {α : Type*} [Preorder α] [Finite α] :
    Finite (UpperSet α) :=
  Finite.of_injective (fun s : UpperSet α ↦ (s : Set α)) SetLike.coe_injective

/-- Order-embedding of a poset `Q` into the free bounded distributive lattice
`UpperSet (LowerSet Q)`, sending `q` to the upper set `{I : LowerSet Q | q ∈ I}` (equivalently
`UpperSet.Ici (LowerSet.Iic q)`). -/
def freeDistribAtom {Q : Type*} [PartialOrder Q] : Q ↪o UpperSet (LowerSet Q) where
  toFun q := ⟨{I | q ∈ I}, fun _ _ hIJ hqI ↦ hIJ hqI⟩
  inj' q₁ q₂ h := by
    have hmem := SetLike.ext_iff.mp h
    have h1 : q₁ ∈ LowerSet.Iic q₂ :=
      (hmem (LowerSet.Iic q₂)).mpr (LowerSet.mem_Iic_iff.mpr le_rfl)
    have h2 : q₂ ∈ LowerSet.Iic q₁ :=
      (hmem (LowerSet.Iic q₁)).mp (LowerSet.mem_Iic_iff.mpr le_rfl)
    exact le_antisymm (LowerSet.mem_Iic_iff.mp h1) (LowerSet.mem_Iic_iff.mp h2)
  map_rel_iff' {q₁ q₂} := by
    refine ⟨fun h ↦ ?_, fun h I hq₂I ↦ I.lower h hq₂I⟩
    have hmem : LowerSet.Iic q₂ ∈ (⟨{I : LowerSet Q | q₁ ∈ I}, fun _ _ hIJ hqI ↦ hIJ hqI⟩ :
        UpperSet (LowerSet Q)) :=
      h (LowerSet.mem_Iic_iff.mpr le_rfl)
    exact LowerSet.mem_Iic_iff.mp hmem

lemma freeDistribAtom_def {Q : Type*} [PartialOrder Q] (q : Q) :
    freeDistribAtom q = ⟨{I : LowerSet Q | q ∈ I}, fun _ _ hIJ hqI ↦ hIJ hqI⟩ := by rfl

@[simp, grind =]
lemma mem_freeDistribAtom_iff {Q : Type*} [PartialOrder Q] {q : Q} {I : LowerSet Q} :
    I ∈ freeDistribAtom q ↔ q ∈ I := by rfl

/-- `freeDistribAtom q` agrees with the principal upper set `UpperSet.Ici (LowerSet.Iic q)`. -/
lemma freeDistribAtom_eq_Ici_Iic {Q : Type*} [PartialOrder Q] (q : Q) :
    freeDistribAtom q = UpperSet.Ici (LowerSet.Iic q) := by
  ext I; simp [LowerSet.Iic_le]

/-- Convolution law in `UpperSet α` for any join-semilattice `α` (such as `LowerSet Q`): the
join `upperClosure S ⊔ upperClosure T` (set intersection) equals the upper closure of pairwise
joins `{a ⊔ b | a ∈ S, b ∈ T}`. -/
theorem upperClosure_sup_upperClosure {α : Type*} [SemilatticeSup α] (S T : Set α) :
    upperClosure S ⊔ upperClosure T = upperClosure (Set.image2 (· ⊔ ·) S T) := by
  ext x
  simp only [SetLike.mem_coe, UpperSet.mem_sup_iff, mem_upperClosure, Set.mem_image2]
  refine ⟨fun ⟨⟨a, ha, hax⟩, ⟨b, hb, hbx⟩⟩ ↦ ⟨a ⊔ b, ⟨a, ha, b, hb, rfl⟩, sup_le hax hbx⟩,
    fun ⟨_, ⟨a, ha, b, hb, rfl⟩, habx⟩ ↦
      ⟨⟨a, ha, le_sup_left.trans habx⟩, ⟨b, hb, le_sup_right.trans habx⟩⟩⟩

private lemma finset_inf_sup_distrib_right {ι D : Type*} [DistribLattice D] [BoundedOrder D]
    (s : Finset ι) (f : ι → D) (b : D) :
    s.inf f ⊔ b = s.inf (fun i ↦ f i ⊔ b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t _ ih => simp [Finset.inf_insert, sup_inf_right, ih]

private lemma boundedLatticeHom_map_finset_sup {α β : Type*} [Lattice α] [BoundedOrder α]
    [Lattice β] [BoundedOrder β] (φ : BoundedLatticeHom α β) {ι : Type*} (s : Finset ι)
    (g : ι → α) : φ (s.sup g) = s.sup (fun i ↦ φ (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t _ ih => simp [Finset.sup_insert, map_sup, ih]

private lemma boundedLatticeHom_map_finset_inf {α β : Type*} [Lattice α] [BoundedOrder α]
    [Lattice β] [BoundedOrder β] (φ : BoundedLatticeHom α β) {ι : Type*} (s : Finset ι)
    (g : ι → α) : φ (s.inf g) = s.inf (fun i ↦ φ (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t _ ih => simp [Finset.inf_insert, map_inf, ih]

private lemma mem_finset_sup_upperSet_iff {α ι : Type*} [Preorder α] {s : Finset ι}
    {g : ι → UpperSet α} {x : α} :
    x ∈ s.sup g ↔ ∀ i ∈ s, x ∈ g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t _ ih => simp [Finset.sup_insert, UpperSet.mem_sup_iff, ih]

private lemma mem_finset_inf_upperSet_iff {α ι : Type*} [Preorder α] {s : Finset ι}
    {g : ι → UpperSet α} {x : α} :
    x ∈ s.inf g ↔ ∃ i ∈ s, x ∈ g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t _ ih => simp [Finset.inf_insert, UpperSet.mem_inf_iff, ih]

/-- Every principal clause `UpperSet.Ici I` in `UpperSet (LowerSet Q)` over a finite poset `Q`
equals the finite supremum (conjunction) of its constituent atoms `freeDistribAtom q` for
`q ∈ I`. -/
theorem upperSet_Ici_eq_finset_sup_freeDistribAtom {Q : Type*} [PartialOrder Q] [Finite Q]
    (I : LowerSet Q) :
    UpperSet.Ici I = (I : Set Q).toFinite.toFinset.sup freeDistribAtom := by
  ext K
  simp only [SetLike.mem_coe, UpperSet.mem_Ici_iff, mem_finset_sup_upperSet_iff,
    mem_freeDistribAtom_iff]
  refine ⟨fun hIK q hq ↦ hIK ((Set.Finite.mem_toFinset _).mp hq),
    fun h q hqI ↦ h q ((Set.Finite.mem_toFinset _).mpr hqI)⟩

/-- Disjunctive normal form decomposition in `UpperSet (LowerSet Q)` for finite `Q`: every formula
`U` equals the finite infimum (disjunction) over `I ∈ U` of the finite supremum (conjunction) of
`freeDistribAtom q` for `q ∈ I`. -/
theorem eq_finset_inf_sup_freeDistribAtom {Q : Type*} [PartialOrder Q] [Finite Q]
    (U : UpperSet (LowerSet Q)) :
    U = (U : Set (LowerSet Q)).toFinite.toFinset.inf
      (fun I ↦ (I : Set Q).toFinite.toFinset.sup freeDistribAtom) := by
  ext K
  simp only [SetLike.mem_coe, mem_finset_inf_upperSet_iff]
  refine ⟨fun hKU ↦ ⟨K, (Set.Finite.mem_toFinset _).mpr hKU, ?_⟩, fun ⟨I, hIU, hIK⟩ ↦ ?_⟩
  · rw [← upperSet_Ici_eq_finset_sup_freeDistribAtom]
    exact UpperSet.mem_Ici_iff.mpr le_rfl
  · rw [← upperSet_Ici_eq_finset_sup_freeDistribAtom, UpperSet.mem_Ici_iff] at hIK
    exact U.upper hIK ((Set.Finite.mem_toFinset _).mp hIU)

/-- Universal property of the free bounded distributive lattice `UpperSet (LowerSet Q)` over a
finite poset `Q`: any monotone map `f : Q →o D` into an arbitrary bounded distributive lattice `D`
extends to a `BoundedLatticeHom (UpperSet (LowerSet Q)) D`. -/
noncomputable def freeDistribLift {Q : Type*} [PartialOrder Q] [Finite Q]
    {D : Type*} [DistribLattice D] [BoundedOrder D] (f : Q →o D) :
    BoundedLatticeHom (UpperSet (LowerSet Q)) D where
  toFun U := (U : Set (LowerSet Q)).toFinite.toFinset.inf
    (fun I ↦ (I : Set Q).toFinite.toFinset.sup f)
  map_sup' U V := by
    classical
    let g : LowerSet Q → D := fun I ↦ (I : Set Q).toFinite.toFinset.sup f
    have hg_sup : ∀ I J : LowerSet Q, g I ⊔ g J = g (I ⊔ J) := by
      intro I J
      have hunion : ((I ⊔ J : LowerSet Q) : Set Q).toFinite.toFinset =
          (I : Set Q).toFinite.toFinset ∪ (J : Set Q).toFinite.toFinset := by
        ext q
        simp only [Set.Finite.mem_toFinset, SetLike.mem_coe, LowerSet.mem_sup_iff,
          Finset.mem_union]
      change (I : Set Q).toFinite.toFinset.sup f ⊔ (J : Set Q).toFinite.toFinset.sup f =
        ((I ⊔ J : LowerSet Q) : Set Q).toFinite.toFinset.sup f
      rw [hunion, Finset.sup_union]
    change ((U ⊔ V : UpperSet (LowerSet Q)) : Set (LowerSet Q)).toFinite.toFinset.inf g =
      (U : Set (LowerSet Q)).toFinite.toFinset.inf g ⊔
        (V : Set (LowerSet Q)).toFinite.toFinset.inf g
    refine le_antisymm ?_ ?_
    · rw [finset_inf_sup_distrib_right]
      refine Finset.le_inf fun I hIU ↦ ?_
      rw [sup_comm (g I), finset_inf_sup_distrib_right]
      refine Finset.le_inf fun J hJV ↦ ?_
      rw [sup_comm _ (g I), hg_sup]
      refine Finset.inf_le ((Set.Finite.mem_toFinset _).mpr ?_)
      exact UpperSet.mem_sup_iff.mpr
        ⟨U.upper le_sup_left ((Set.Finite.mem_toFinset _).mp hIU),
         V.upper le_sup_right ((Set.Finite.mem_toFinset _).mp hJV)⟩
    · refine sup_le (Finset.le_inf fun K hK ↦ ?_) (Finset.le_inf fun K hK ↦ ?_)
      · exact Finset.inf_le ((Set.Finite.mem_toFinset _).mpr
          (UpperSet.mem_sup_iff.mp ((Set.Finite.mem_toFinset _).mp hK)).1)
      · exact Finset.inf_le ((Set.Finite.mem_toFinset _).mpr
          (UpperSet.mem_sup_iff.mp ((Set.Finite.mem_toFinset _).mp hK)).2)
  map_inf' U V := by
    classical
    let g : LowerSet Q → D := fun I ↦ (I : Set Q).toFinite.toFinset.sup f
    have hunion : ((U ⊓ V : UpperSet (LowerSet Q)) : Set (LowerSet Q)).toFinite.toFinset =
        (U : Set (LowerSet Q)).toFinite.toFinset ∪ (V : Set (LowerSet Q)).toFinite.toFinset := by
      ext I
      simp only [Set.Finite.mem_toFinset, SetLike.mem_coe, UpperSet.mem_inf_iff, Finset.mem_union]
    change ((U ⊓ V : UpperSet (LowerSet Q)) : Set (LowerSet Q)).toFinite.toFinset.inf g = _
    rw [hunion, Finset.inf_union]
  map_top' := by
    have hempty : ((⊤ : UpperSet (LowerSet Q)) : Set (LowerSet Q)).toFinite.toFinset = ∅ := by
      ext I; simp
    change ((⊤ : UpperSet (LowerSet Q)) : Set (LowerSet Q)).toFinite.toFinset.inf _ = ⊤
    rw [hempty, Finset.inf_empty]
  map_bot' := by
    refine eq_bot_iff.mpr ?_
    have hmem : (⊥ : LowerSet Q) ∈
        ((⊥ : UpperSet (LowerSet Q)) : Set (LowerSet Q)).toFinite.toFinset := by simp
    have hle := Finset.inf_le
      (f := fun I : LowerSet Q ↦ (I : Set Q).toFinite.toFinset.sup f) hmem
    have hbot : ((⊥ : LowerSet Q) : Set Q).toFinite.toFinset = ∅ := by ext q; simp
    simpa [hbot] using hle

lemma freeDistribLift_def {Q : Type*} [PartialOrder Q] [Finite Q]
    {D : Type*} [DistribLattice D] [BoundedOrder D] (f : Q →o D) :
    ⇑(freeDistribLift f) = fun U : UpperSet (LowerSet Q) ↦
      (U : Set (LowerSet Q)).toFinite.toFinset.inf
        (fun I ↦ (I : Set Q).toFinite.toFinset.sup f) := by rfl

lemma freeDistribLift_apply {Q : Type*} [PartialOrder Q] [Finite Q]
    {D : Type*} [DistribLattice D] [BoundedOrder D] (f : Q →o D)
    (U : UpperSet (LowerSet Q)) :
    freeDistribLift f U =
      (U : Set (LowerSet Q)).toFinite.toFinset.inf
        (fun I ↦ (I : Set Q).toFinite.toFinset.sup f) := by rfl

/-- `freeDistribLift f` recovers `f` on every generator `freeDistribAtom q`. -/
@[simp]
theorem freeDistribLift_atom {Q : Type*} [PartialOrder Q] [Finite Q]
    {D : Type*} [DistribLattice D] [BoundedOrder D] (f : Q →o D) (q : Q) :
    freeDistribLift f (freeDistribAtom q) = f q := by
  rw [freeDistribLift_apply]
  refine le_antisymm ?_ ?_
  · have hmem : LowerSet.Iic q ∈
        (freeDistribAtom q : Set (LowerSet Q)).toFinite.toFinset := by simp
    refine (Finset.inf_le
      (f := fun I : LowerSet Q ↦ (I : Set Q).toFinite.toFinset.sup f) hmem).trans ?_
    refine Finset.sup_le fun r hr ↦ ?_
    exact f.monotone (LowerSet.mem_Iic_iff.mp ((Set.Finite.mem_toFinset _).mp hr))
  · refine Finset.le_inf fun I hI ↦ ?_
    have hI_mem : I ∈ (freeDistribAtom q : Set (LowerSet Q)) :=
      (Set.Finite.mem_toFinset _).mp hI
    exact Finset.le_sup (f := f) ((Set.Finite.mem_toFinset _).mpr hI_mem)

/-- Uniqueness of the bounded-lattice homomorphism extending `f : Q →o D` from `freeDistribAtom`. -/
theorem freeDistribLift_unique {Q : Type*} [PartialOrder Q] [Finite Q]
    {D : Type*} [DistribLattice D] [BoundedOrder D] {f : Q →o D}
    {φ : BoundedLatticeHom (UpperSet (LowerSet Q)) D}
    (hφ : ∀ q : Q, φ (freeDistribAtom q) = f q) :
    φ = freeDistribLift f := by
  ext U
  conv_lhs => rw [eq_finset_inf_sup_freeDistribAtom U]
  rw [boundedLatticeHom_map_finset_inf, freeDistribLift_apply]
  refine Finset.inf_congr rfl fun I _ ↦ ?_
  rw [boundedLatticeHom_map_finset_sup]
  exact Finset.sup_congr rfl fun q _ ↦ hφ q

/-- Contravariant preimage action of a monotone poset morphism `g : α →o β` on upper sets, yielding
a bounded distributive lattice homomorphism `BoundedLatticeHom (UpperSet β) (UpperSet α)` that
preserves both meets and joins. -/
def upperSetPreimageBoundedLatticeHom {α β : Type*} [Preorder α] [Preorder β] (g : α →o β) :
    BoundedLatticeHom (UpperSet β) (UpperSet α) where
  toFun U := ⟨g ⁻¹' (U : Set β), fun _ _ hxy hx ↦ U.upper (g.monotone hxy) hx⟩
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

lemma upperSetPreimageBoundedLatticeHom_def {α β : Type*} [Preorder α] [Preorder β] (g : α →o β) :
    ⇑(upperSetPreimageBoundedLatticeHom g) =
      fun U : UpperSet β ↦ ⟨g ⁻¹' (U : Set β), fun _ _ hxy hx ↦ U.upper (g.monotone hxy) hx⟩ := by
  rfl

@[simp, grind =]
lemma mem_upperSetPreimageBoundedLatticeHom_iff {α β : Type*} [Preorder α] [Preorder β]
    (g : α →o β) {U : UpperSet β} {x : α} :
    x ∈ upperSetPreimageBoundedLatticeHom g U ↔ g x ∈ U := by rfl

/-- Covariant functorial action of a monotone map `f : Q₁ →o Q₂` between posets on the free
bounded distributive lattice `UpperSet (LowerSet Q)`, induced by double preimage. -/
def freeDistribMap {Q₁ Q₂ : Type*} [PartialOrder Q₁] [PartialOrder Q₂] (f : Q₁ →o Q₂) :
    BoundedLatticeHom (UpperSet (LowerSet Q₁)) (UpperSet (LowerSet Q₂)) :=
  upperSetPreimageBoundedLatticeHom
    ⟨fun J : LowerSet Q₂ ↦ ⟨f ⁻¹' (J : Set Q₂), fun _ _ hxy hx ↦ J.lower (f.monotone hxy) hx⟩,
     by intro J K hJK x hx; exact hJK hx⟩

lemma freeDistribMap_def {Q₁ Q₂ : Type*} [PartialOrder Q₁] [PartialOrder Q₂] (f : Q₁ →o Q₂) :
    freeDistribMap f = upperSetPreimageBoundedLatticeHom
      ⟨fun J : LowerSet Q₂ ↦ ⟨f ⁻¹' (J : Set Q₂), fun _ _ hxy hx ↦ J.lower (f.monotone hxy) hx⟩,
       by intro J K hJK x hx; exact hJK hx⟩ := by rfl

@[simp]
lemma freeDistribMap_atom {Q₁ Q₂ : Type*} [PartialOrder Q₁] [PartialOrder Q₂] (f : Q₁ →o Q₂)
    (q : Q₁) : freeDistribMap f (freeDistribAtom q) = freeDistribAtom (f q) := by
  ext J; rfl

private lemma freeDistribAtom_proper {Q : Type*} [PartialOrder Q] (q : Q) :
    freeDistribAtom q ≠ ⊥ ∧ freeDistribAtom q ≠ ⊤ := by
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have hmem : (⊥ : LowerSet Q) ∈ freeDistribAtom q := hbot ▸ UpperSet.mem_bot
    exact hmem
  · have hmem : (⊤ : LowerSet Q) ∈ freeDistribAtom q := Set.mem_univ q
    exact UpperSet.notMem_top (htop ▸ hmem)

private lemma nonempty_iic_mem_of_proper {Q : Type*} [LinearOrder Q] [Finite Q]
    (U : {U : UpperSet (LowerSet Q) // U ≠ ⊥ ∧ U ≠ ⊤}) :
    ({q : Q | LowerSet.Iic q ∈ U.1}.toFinite.toFinset).Nonempty := by
  obtain ⟨I, hIU⟩ := UpperSet.coe_nonempty.mpr U.2.2
  have hI_ne : (I : Set Q).Nonempty := by
    by_contra hempty
    have hbot : I = ⊥ := by ext x; simp [Set.not_nonempty_iff_eq_empty.mp hempty]
    have hbot_U : (⊥ : LowerSet Q) ∈ U.1 := hbot ▸ hIU
    exact U.2.1 (by ext K; exact ⟨fun _ ↦ UpperSet.mem_bot, fun _ ↦ U.1.upper bot_le hbot_U⟩)
  let q₀ : Q := (I : Set Q).toFinite.toFinset.max'
    (by obtain ⟨x, hx⟩ := hI_ne; exact ⟨x, (Set.Finite.mem_toFinset _).mpr hx⟩)
  have hI_le : I ≤ LowerSet.Iic q₀ := fun x hx ↦
    LowerSet.mem_Iic_iff.mpr (Finset.le_max' _ x ((Set.Finite.mem_toFinset _).mpr hx))
  exact ⟨q₀, (Set.Finite.mem_toFinset _).mpr (U.1.upper hI_le hIU)⟩

/-- On a finite linear order `Q`, the non-trivial elements `{U // U ≠ ⊥ ∧ U ≠ ⊤}` of the free
bounded distributive lattice `UpperSet (LowerSet Q)` are canonically order-isomorphic to `Q` via
`freeDistribAtom`. -/
noncomputable def freeDistribProperOrderIso (Q : Type*) [LinearOrder Q] [Finite Q] :
    Q ≃o {U : UpperSet (LowerSet Q) // U ≠ ⊥ ∧ U ≠ ⊤} where
  toFun q := ⟨freeDistribAtom q, freeDistribAtom_proper q⟩
  invFun U :=
    {q : Q | LowerSet.Iic q ∈ U.1}.toFinite.toFinset.min' (nonempty_iic_mem_of_proper U)
  left_inv q := by
    let Uq : {U : UpperSet (LowerSet Q) // U ≠ ⊥ ∧ U ≠ ⊤} :=
      ⟨freeDistribAtom q, freeDistribAtom_proper q⟩
    let S := {r : Q | LowerSet.Iic r ∈ Uq.1}
    refine le_antisymm ?_ ?_
    · exact Finset.min'_le S.toFinite.toFinset q
        ((Set.Finite.mem_toFinset _).mpr (by simp [S, Uq]))
    · have hmem := Finset.min'_mem S.toFinite.toFinset (nonempty_iic_mem_of_proper Uq)
      have hS : S.toFinite.toFinset.min' (nonempty_iic_mem_of_proper Uq) ∈ S :=
        (Set.Finite.mem_toFinset _).mp hmem
      exact LowerSet.mem_Iic_iff.mp hS
  right_inv U := by
    apply Subtype.ext
    dsimp only
    let S := {q : Q | LowerSet.Iic q ∈ U.1}
    let q₀ := S.toFinite.toFinset.min' (nonempty_iic_mem_of_proper U)
    have hq₀_S : q₀ ∈ S :=
      (Set.Finite.mem_toFinset _).mp (Finset.min'_mem _ (nonempty_iic_mem_of_proper U))
    ext K
    simp only [SetLike.mem_coe, mem_freeDistribAtom_iff]
    refine ⟨fun hq₀K ↦ U.1.upper (LowerSet.Iic_le.mpr hq₀K) hq₀_S, fun hKU ↦ ?_⟩
    have hK_ne : (K : Set Q).Nonempty := by
      by_contra hempty
      have hbot : K = ⊥ := by ext x; simp [Set.not_nonempty_iff_eq_empty.mp hempty]
      have hbot_U : (⊥ : LowerSet Q) ∈ U.1 := hbot ▸ hKU
      exact U.2.1 (by ext J; exact ⟨fun _ ↦ UpperSet.mem_bot, fun _ ↦ U.1.upper bot_le hbot_U⟩)
    let kmax := (K : Set Q).toFinite.toFinset.max'
      (by obtain ⟨x, hx⟩ := hK_ne; exact ⟨x, (Set.Finite.mem_toFinset _).mpr hx⟩)
    have hkmax_K : kmax ∈ (K : Set Q) := (Set.Finite.mem_toFinset _).mp (Finset.max'_mem _ _)
    have hK_le : K ≤ LowerSet.Iic kmax := fun x hx ↦
      LowerSet.mem_Iic_iff.mpr (Finset.le_max' _ x ((Set.Finite.mem_toFinset _).mpr hx))
    have hkmax_S : kmax ∈ S := U.1.upper hK_le hKU
    have hq₀_le : q₀ ≤ kmax :=
      Finset.min'_le _ kmax ((Set.Finite.mem_toFinset _).mpr hkmax_S)
    exact K.lower hq₀_le hkmax_K
  map_rel_iff' {q₁ q₂} := by
    change freeDistribAtom q₁ ≤ freeDistribAtom q₂ ↔ q₁ ≤ q₂
    exact freeDistribAtom.map_rel_iff

/-- The compound free distributive lattice
`UBLOrder P = UpperSet (LowerSet {p : P // PosetSupIrred p})` in specification / Hasse-diagram
order (`⊥ = true = univ`, `⊤ = false = ∅`, `⊓ = ∪`, `⊔ = ∩`). -/
abbrev UBLOrder (P : Type*) [PartialOrder P] : Type _ :=
  UpperSet (LowerSet {p : P // PosetSupIrred p})

/-- The compound free distributive lattice `UBL P = (UBLOrder P)ᵒᵈ` in set-inclusion order
(`⊥ = false = ∅`, `⊤ = true = univ`, `⊔ = ∪`, `⊓ = ∩`). -/
abbrev UBL (P : Type*) [PartialOrder P] : Type _ :=
  (UBLOrder P)ᵒᵈ

/-- Generator embedding sending a join-irreducible element `j : {p : P // PosetSupIrred p}` to its
atomic requirement `ublAtom j : UBLOrder P`. -/
def ublAtom {P : Type*} [PartialOrder P] (j : {p : P // PosetSupIrred p}) : UBLOrder P :=
  freeDistribAtom j

lemma ublAtom_def {P : Type*} [PartialOrder P] (j : {p : P // PosetSupIrred p}) :
    ublAtom j = freeDistribAtom j := by rfl

@[simp, grind =]
lemma mem_ublAtom_iff {P : Type*} [PartialOrder P] {j : {p : P // PosetSupIrred p}}
    {I : LowerSet {p : P // PosetSupIrred p}} :
    I ∈ ublAtom j ↔ j ∈ I := by rfl

@[simp]
lemma ublAtom_le_ublAtom_iff {P : Type*} [PartialOrder P]
    {j₁ j₂ : {p : P // PosetSupIrred p}} :
    ublAtom j₁ ≤ ublAtom j₂ ↔ j₁ ≤ j₂ :=
  freeDistribAtom.map_rel_iff

end FreeDistribLattice

/-! ### 3. Theorem 5.1: Lifting Closure Operators and Version Upgrades to `UBL` (`lines 490–495`) -/

section Theorem51

/-- Preimage lift of any closure operator `c : ClosureOperator α` to a `Nucleus` on `(UpperSet α)ᵒᵈ`
(inclusion order), sending `U ↦ c ⁻¹' U`. -/
def upperSetPreimageNucleus {α : Type*} [PartialOrder α] (c : ClosureOperator α) :
    Nucleus (UpperSet α)ᵒᵈ where
  toFun U := OrderDual.toDual (upperSetPreimageBoundedLatticeHom c.toOrderHom (OrderDual.ofDual U))
  map_inf' U V := by
    change OrderDual.toDual (upperSetPreimageBoundedLatticeHom c.toOrderHom
      (OrderDual.ofDual U ⊔ OrderDual.ofDual V)) = _
    rw [map_sup]; rfl
  idempotent' U := by
    intro x hx
    change c (c x) ∈ OrderDual.ofDual U at hx
    rwa [c.idempotent] at hx
  le_apply' U := by
    intro x hx
    exact (OrderDual.ofDual U).upper (c.le_closure x) hx

lemma upperSetPreimageNucleus_def {α : Type*} [PartialOrder α] (c : ClosureOperator α) :
    ⇑(upperSetPreimageNucleus c) = fun U : (UpperSet α)ᵒᵈ ↦
      OrderDual.toDual (upperSetPreimageBoundedLatticeHom c.toOrderHom (OrderDual.ofDual U)) := by
  rfl

@[simp, grind =]
lemma mem_ofDual_upperSetPreimageNucleus_iff {α : Type*} [PartialOrder α] (c : ClosureOperator α)
    {U : (UpperSet α)ᵒᵈ} {x : α} :
    x ∈ OrderDual.ofDual (upperSetPreimageNucleus c U) ↔ c x ∈ OrderDual.ofDual U := by rfl

/-- `upperSetPreimageNucleus c` preserves binary joins (`⊔`) for every `ClosureOperator c`. -/
@[simp]
theorem upperSetPreimageNucleus_map_sup {α : Type*} [PartialOrder α] (c : ClosureOperator α)
    (U V : (UpperSet α)ᵒᵈ) :
    upperSetPreimageNucleus c (U ⊔ V) =
      upperSetPreimageNucleus c U ⊔ upperSetPreimageNucleus c V := by rfl

/-- `upperSetPreimageNucleus c` preserves arbitrary suprema (`sSup`) for every `ClosureOperator c`.
-/
theorem upperSetPreimageNucleus_map_sSup {α : Type*} [PartialOrder α] (c : ClosureOperator α)
    (S : Set (UpperSet α)ᵒᵈ) :
    upperSetPreimageNucleus c (sSup S) = ⨆ U ∈ S, upperSetPreimageNucleus c U := by
  apply OrderDual.ofDual.injective
  ext x; simp [UpperSet.mem_sInf_iff]

/-- `upperSetPreimageNucleus c` preserves `⊥` (`false = ∅`) for every `ClosureOperator c`. -/
@[simp]
theorem upperSetPreimageNucleus_map_bot {α : Type*} [PartialOrder α] (c : ClosureOperator α) :
    upperSetPreimageNucleus c ⊥ = ⊥ := by rfl

/-- The fixed-point sublattice of `upperSetPreimageNucleus c` on `(UpperSet α)ᵒᵈ` is canonically
order-isomorphic to `(UpperSet {x : α // c.IsClosed x})ᵒᵈ`. -/
def rangeUpperSetPreimageOrderIso {α : Type*} [PartialOrder α] (c : ClosureOperator α) :
    Set.range (upperSetPreimageNucleus c) ≃o (UpperSet {x : α // c.IsClosed x})ᵒᵈ where
  toFun U := OrderDual.toDual
    ⟨{z | z.1 ∈ OrderDual.ofDual U.1}, fun _ _ hxy hx ↦ (OrderDual.ofDual U.1).upper hxy hx⟩
  invFun W :=
    ⟨OrderDual.toDual ⟨{x | (⟨c x, c.isClosed_closure x⟩ : {z : α // c.IsClosed z}) ∈
        OrderDual.ofDual W},
      fun _ _ hxy hx ↦ (OrderDual.ofDual W).upper (c.monotone hxy) hx⟩, by
      refine ⟨OrderDual.toDual ⟨{x | (⟨c x, c.isClosed_closure x⟩ : {z : α // c.IsClosed z}) ∈
          OrderDual.ofDual W},
        fun _ _ hxy hx ↦ (OrderDual.ofDual W).upper (c.monotone hxy) hx⟩, ?_⟩
      apply OrderDual.ofDual.injective
      ext x
      have heq : (⟨c (c x), c.isClosed_closure (c x)⟩ : {z : α // c.IsClosed z}) =
          ⟨c x, c.isClosed_closure x⟩ := Subtype.ext (c.idempotent x)
      exact Iff.of_eq (congrArg (· ∈ OrderDual.ofDual W) heq)⟩
  left_inv U := by
    apply Subtype.ext
    have hfix : upperSetPreimageNucleus c U.1 = U.1 := Nucleus.mem_range.mp U.2
    apply OrderDual.ofDual.injective
    ext x
    exact SetLike.ext_iff.mp (congrArg OrderDual.ofDual hfix) x
  right_inv W := by
    apply OrderDual.ofDual.injective
    ext z
    have hcz : (⟨c z.1, c.isClosed_closure z.1⟩ : {x : α // c.IsClosed x}) = z :=
      Subtype.ext z.2.closure_eq
    exact Iff.of_eq (congrArg (· ∈ OrderDual.ofDual W) hcz)
  map_rel_iff' {U V} := by
    have hU : upperSetPreimageNucleus c U.1 = U.1 := Nucleus.mem_range.mp U.2
    have hV : upperSetPreimageNucleus c V.1 = V.1 := Nucleus.mem_range.mp V.2
    refine ⟨fun h x hx ↦ ?_, fun h _ hz ↦ h hz⟩
    have hcxU : c x ∈ OrderDual.ofDual U.1 :=
      (SetLike.ext_iff.mp (congrArg OrderDual.ofDual hU) x).mpr hx
    have hcxV : c x ∈ OrderDual.ofDual V.1 :=
      @h ⟨c x, c.isClosed_closure x⟩ hcxU
    exact (SetLike.ext_iff.mp (congrArg OrderDual.ofDual hV) x).mp hcxV

/-- Direct-image upper-closure lift of any closure operator `c : ClosureOperator α` to a `Nucleus`
on `UpperSet α` (specification / reverse-inclusion order), sending `U ↦ upperClosure (c '' U)`. -/
def upperSetImageNucleus {α : Type*} [PartialOrder α] (c : ClosureOperator α) :
    Nucleus (UpperSet α) where
  toFun U := upperClosure (c '' (U : Set α))
  map_inf' U V := by
    change upperClosure (c '' ((U : Set α) ∪ (V : Set α))) = _
    rw [Set.image_union, upperClosure_union]
  idempotent' U := by
    rw [← UpperSet.coe_subset_coe]
    intro x hx
    rw [SetLike.mem_coe, mem_upperClosure] at hx ⊢
    obtain ⟨_, ⟨z, hzU, rfl⟩, hczx⟩ := hx
    exact ⟨c (c z), ⟨c z, mem_upperClosure.mpr ⟨c z, ⟨z, hzU, rfl⟩, le_rfl⟩, rfl⟩,
      (c.idempotent z).trans_le hczx⟩
  le_apply' U := by
    rw [← UpperSet.coe_subset_coe]
    intro x hx
    rw [SetLike.mem_coe, mem_upperClosure] at hx
    obtain ⟨_, ⟨z, hzU, rfl⟩, hczx⟩ := hx
    exact U.upper ((c.le_closure z).trans hczx) hzU

lemma upperSetImageNucleus_def {α : Type*} [PartialOrder α] (c : ClosureOperator α) :
    ⇑(upperSetImageNucleus c) = fun U : UpperSet α ↦ upperClosure (c '' (U : Set α)) := by rfl

@[simp, grind =]
lemma mem_upperSetImageNucleus_iff {α : Type*} [PartialOrder α] (c : ClosureOperator α)
    {U : UpperSet α} {x : α} :
    x ∈ upperSetImageNucleus c U ↔ ∃ y ∈ U, c y ≤ x := by
  simp [upperSetImageNucleus_def, mem_upperClosure]

/-- Whenever `c : ClosureOperator α` preserves binary joins (`∀ x y, c (x ⊔ y) = c x ⊔ c y`),
`upperSetImageNucleus c` also preserves binary joins (`⊔`) on `UpperSet α`. -/
theorem upperSetImageNucleus_map_sup {α : Type*} [SemilatticeSup α] (c : ClosureOperator α)
    (hsup : ∀ x y : α, c (x ⊔ y) = c x ⊔ c y) (U V : UpperSet α) :
    upperSetImageNucleus c (U ⊔ V) = upperSetImageNucleus c U ⊔ upperSetImageNucleus c V := by
  ext x
  simp only [SetLike.mem_coe, UpperSet.mem_sup_iff, mem_upperSetImageNucleus_iff]
  refine ⟨fun ⟨y, ⟨hyU, hyV⟩, hcy⟩ ↦ ⟨⟨y, hyU, hcy⟩, ⟨y, hyV, hcy⟩⟩,
    fun ⟨⟨y₁, hy₁U, hcy₁⟩, ⟨y₂, hy₂V, hcy₂⟩⟩ ↦
      ⟨y₁ ⊔ y₂, ⟨U.upper le_sup_left hy₁U, V.upper le_sup_right hy₂V⟩,
        (hsup y₁ y₂).trans_le (sup_le hcy₁ hcy₂)⟩⟩

/-- Whenever `c : ClosureOperator α` fixes `⊥`, `upperSetImageNucleus c` preserves `⊥` (`true`). -/
theorem upperSetImageNucleus_map_bot {α : Type*} [PartialOrder α] [OrderBot α]
    (c : ClosureOperator α) (hbot : c ⊥ = ⊥) :
    upperSetImageNucleus c ⊥ = ⊥ := by
  ext x
  simp only [SetLike.mem_coe, mem_upperSetImageNucleus_iff, UpperSet.mem_bot, true_and, iff_true]
  exact ⟨⊥, hbot.trans_le bot_le⟩

/-- Galois connection between `upperSetPreimageNucleus c` (as lower adjoint on `UpperSet α`) and
`upperSetImageNucleus c` (as upper adjoint on `UpperSet α`). -/
theorem gc_upperSetPreimage_upperSetImage {α : Type*} [PartialOrder α] (c : ClosureOperator α) :
    GaloisConnection
      (fun U : UpperSet α ↦ OrderDual.ofDual (upperSetPreimageNucleus c (OrderDual.toDual U)))
      (upperSetImageNucleus c) := by
  intro U V
  rw [← UpperSet.coe_subset_coe, ← UpperSet.coe_subset_coe]
  refine ⟨fun h x hx ↦ ?_, fun h y hyV ↦ ?_⟩
  · obtain ⟨y, hyV, hcyx⟩ := (mem_upperSetImageNucleus_iff c).mp hx
    exact U.upper hcyx ((mem_ofDual_upperSetPreimageNucleus_iff c).mp (h hyV))
  · exact (mem_ofDual_upperSetPreimageNucleus_iff c).mpr
      (h ((mem_upperSetImageNucleus_iff c).mpr ⟨y, hyV, le_rfl⟩))

/-- The fixed-point sublattice of `upperSetImageNucleus c` on `UpperSet α` is canonically
order-isomorphic to `UpperSet {x : α // c.IsClosed x}`. -/
def rangeUpperSetImageOrderIso {α : Type*} [PartialOrder α] (c : ClosureOperator α) :
    Set.range (upperSetImageNucleus c) ≃o UpperSet {x : α // c.IsClosed x} where
  toFun U := ⟨{z | z.1 ∈ U.1}, fun _ _ hxy hx ↦ U.1.upper hxy hx⟩
  invFun W :=
    ⟨upperClosure (Subtype.val '' (W : Set {x : α // c.IsClosed x})), by
      refine ⟨upperClosure (Subtype.val '' (W : Set {x : α // c.IsClosed x})), ?_⟩
      ext x
      simp only [SetLike.mem_coe, mem_upperSetImageNucleus_iff, mem_upperClosure, Set.mem_image]
      refine ⟨fun ⟨y, ⟨_, ⟨z, hzW, rfl⟩, hzy⟩, hcyx⟩ ↦
        ⟨z.1, ⟨z, hzW, rfl⟩, (z.2.closure_eq ▸ c.monotone hzy).trans hcyx⟩,
        fun ⟨_, ⟨z, hzW, rfl⟩, hzx⟩ ↦
          ⟨z.1, ⟨z.1, ⟨z, hzW, rfl⟩, le_rfl⟩, z.2.closure_eq.symm ▸ hzx⟩⟩⟩
  left_inv U := by
    apply Subtype.ext
    have hfix : upperSetImageNucleus c U.1 = U.1 := Nucleus.mem_range.mp U.2
    ext x
    simp only [SetLike.mem_coe, mem_upperClosure, Set.mem_image]
    refine ⟨fun ⟨_, ⟨z, hzU, rfl⟩, hzx⟩ ↦ U.1.upper hzx hzU, fun hxU ↦ ?_⟩
    obtain ⟨y, hyU, hcyx⟩ := (mem_upperSetImageNucleus_iff c).mp (hfix.symm ▸ hxU)
    exact ⟨c y, ⟨⟨c y, c.isClosed_closure y⟩, U.1.upper (c.le_closure y) hyU, rfl⟩, hcyx⟩
  right_inv W := by
    ext z
    simp only [SetLike.mem_coe, UpperSet.mem_mk, mem_upperClosure, Set.mem_image]
    exact ⟨fun ⟨_, ⟨w, hwW, rfl⟩, hwz⟩ ↦ W.upper hwz hwW,
      fun hzW ↦ ⟨z.1, ⟨z, hzW, rfl⟩, le_rfl⟩⟩
  map_rel_iff' {U V} := by
    have hV : upperSetImageNucleus c V.1 = V.1 := Nucleus.mem_range.mp V.2
    refine ⟨fun h x (hxV : x ∈ V.1) ↦ ?_, fun (h : U.1 ≤ V.1) z (hzV : z.1 ∈ V.1) ↦ h hzV⟩
    obtain ⟨y, hyV, hcyx⟩ := (mem_upperSetImageNucleus_iff c).mp (hV.symm ▸ hxV)
    have hcyU : c y ∈ U.1 := @h ⟨c y, c.isClosed_closure y⟩ (V.1.upper (c.le_closure y) hyV)
    exact U.1.upper hcyx hcyU

/-- Preimage nucleus on `UBL P` induced by any closure operator `c` on
`BL(P) = LowerSet {p : P // PosetSupIrred p}`, preserving both meets and joins. -/
def ublPreimageNucleus {P : Type*} [PartialOrder P]
    (c : ClosureOperator (LowerSet {p : P // PosetSupIrred p})) : Nucleus (UBL P) :=
  upperSetPreimageNucleus c

lemma ublPreimageNucleus_def {P : Type*} [PartialOrder P]
    (c : ClosureOperator (LowerSet {p : P // PosetSupIrred p})) :
    ublPreimageNucleus c = upperSetPreimageNucleus c := by rfl

/-- `ublPreimageNucleus c` preserves binary joins (`⊔`) on `UBL P`. -/
@[simp]
theorem ublPreimageNucleus_map_sup {P : Type*} [PartialOrder P]
    (c : ClosureOperator (LowerSet {p : P // PosetSupIrred p})) (U V : UBL P) :
    ublPreimageNucleus c (U ⊔ V) = ublPreimageNucleus c U ⊔ ublPreimageNucleus c V :=
  upperSetPreimageNucleus_map_sup c U V

/-- `ublPreimageNucleus c` preserves arbitrary suprema (`sSup`) on `UBL P`. -/
theorem ublPreimageNucleus_map_sSup {P : Type*} [PartialOrder P]
    (c : ClosureOperator (LowerSet {p : P // PosetSupIrred p})) (S : Set (UBL P)) :
    ublPreimageNucleus c (sSup S) = ⨆ U ∈ S, ublPreimageNucleus c U :=
  upperSetPreimageNucleus_map_sSup c S

/-- `ublPreimageNucleus c` preserves `⊥` on `UBL P`. -/
@[simp]
theorem ublPreimageNucleus_map_bot {P : Type*} [PartialOrder P]
    (c : ClosureOperator (LowerSet {p : P // PosetSupIrred p})) :
    ublPreimageNucleus c ⊥ = ⊥ :=
  upperSetPreimageNucleus_map_bot c

/-- Upper-image nucleus on `UBLOrder P` induced by any closure operator `c` on
`BL(P) = LowerSet {p : P // PosetSupIrred p}`. -/
def ublUpperImageNucleus {P : Type*} [PartialOrder P]
    (c : ClosureOperator (LowerSet {p : P // PosetSupIrred p})) : Nucleus (UBLOrder P) :=
  upperSetImageNucleus c

lemma ublUpperImageNucleus_def {P : Type*} [PartialOrder P]
    (c : ClosureOperator (LowerSet {p : P // PosetSupIrred p})) :
    ublUpperImageNucleus c = upperSetImageNucleus c := by rfl

/-- Whenever `c` preserves binary joins on `BL(P)`, `ublUpperImageNucleus c` preserves both meets
and binary joins (`⊔`) on `UBLOrder P`. -/
theorem ublUpperImageNucleus_map_sup {P : Type*} [PartialOrder P]
    (c : ClosureOperator (LowerSet {p : P // PosetSupIrred p}))
    (hsup : ∀ I J, c (I ⊔ J) = c I ⊔ c J) (U V : UBLOrder P) :
    ublUpperImageNucleus c (U ⊔ V) = ublUpperImageNucleus c U ⊔ ublUpperImageNucleus c V :=
  upperSetImageNucleus_map_sup c hsup U V

/-- Whenever `c` fixes `⊥` on `BL(P)`, `ublUpperImageNucleus c` fixes `⊥` on `UBLOrder P`. -/
theorem ublUpperImageNucleus_map_bot {P : Type*} [PartialOrder P]
    (c : ClosureOperator (LowerSet {p : P // PosetSupIrred p})) (hbot : c ⊥ = ⊥) :
    ublUpperImageNucleus c ⊥ = ⊥ :=
  upperSetImageNucleus_map_bot c hbot

/-- Lift of any closure operator `c₀ : ClosureOperator P` on a finite poset `P` to a
join-preserving `ClosureOperator` on `BL(P) = LowerSet {p : P // PosetSupIrred p}` via the
join-irreducible basis embedding `DAIdeal.posetSupIrredEmbed P`. -/
noncomputable def posetClosureLift {P : Type*} [PartialOrder P] [Finite P]
    (c₀ : ClosureOperator P) : ClosureOperator (LowerSet {p : P // PosetSupIrred p}) :=
  ClosureOperator.mk'
    (fun I ↦ ⨆ p ∈ I, DAIdeal.posetSupIrredEmbed P (c₀ p.1))
    (fun _ _ hIJ ↦ iSup₂_mono' fun p hpI ↦ ⟨p, hIJ hpI, le_rfl⟩)
    (fun I p hpI ↦ by
      have hle : DAIdeal.posetSupIrredEmbed P (c₀ p.1) ≤
          ⨆ q ∈ I, DAIdeal.posetSupIrredEmbed P (c₀ q.1) :=
        le_biSup (fun q ↦ DAIdeal.posetSupIrredEmbed P (c₀ q.1)) hpI
      exact hle (DAIdeal.mem_posetSupIrredEmbed_iff.mpr (c₀.le_closure p.1)))
    (fun I ↦ iSup₂_le fun q hq ↦ by
      rw [LowerSet.mem_iSup₂_iff] at hq
      obtain ⟨p, hpI, hqp⟩ := hq
      have hqle : q.1 ≤ c₀ p.1 := DAIdeal.mem_posetSupIrredEmbed_iff.mp hqp
      have hc : c₀ q.1 ≤ c₀ p.1 := c₀.idempotent p.1 ▸ c₀.monotone hqle
      exact ((DAIdeal.posetSupIrredEmbed P).monotone hc).trans
        (le_biSup (fun r ↦ DAIdeal.posetSupIrredEmbed P (c₀ r.1)) hpI))

lemma posetClosureLift_apply {P : Type*} [PartialOrder P] [Finite P]
    (c₀ : ClosureOperator P) (I : LowerSet {p : P // PosetSupIrred p}) :
    posetClosureLift c₀ I = ⨆ p ∈ I, DAIdeal.posetSupIrredEmbed P (c₀ p.1) := by rfl

@[simp, grind =]
lemma mem_posetClosureLift_iff {P : Type*} [PartialOrder P] [Finite P]
    (c₀ : ClosureOperator P) {I : LowerSet {p : P // PosetSupIrred p}}
    {q : {p : P // PosetSupIrred p}} :
    q ∈ posetClosureLift c₀ I ↔ ∃ p ∈ I, q.1 ≤ c₀ p.1 := by
  simp [posetClosureLift_apply]

/-- `posetClosureLift c₀` unconditionally preserves `⊥` for every `c₀ : ClosureOperator P`. -/
@[simp]
theorem posetClosureLift_bot {P : Type*} [PartialOrder P] [Finite P]
    (c₀ : ClosureOperator P) : posetClosureLift c₀ ⊥ = ⊥ := by
  ext q; simp

/-- `posetClosureLift c₀` unconditionally preserves binary joins (`⊔`) on `BL(P)` for every
`c₀ : ClosureOperator P`. -/
@[simp]
theorem posetClosureLift_sup {P : Type*} [PartialOrder P] [Finite P]
    (c₀ : ClosureOperator P) (I J : LowerSet {p : P // PosetSupIrred p}) :
    posetClosureLift c₀ (I ⊔ J) = posetClosureLift c₀ I ⊔ posetClosureLift c₀ J := by
  ext q; simp [or_and_right, exists_or]

/-- Induced `Nucleus` on `UBLOrder P` from any `c₀ : ClosureOperator P` on a finite poset `P`. -/
noncomputable def posetClosureUBLOrderNucleus {P : Type*} [PartialOrder P] [Finite P]
    (c₀ : ClosureOperator P) : Nucleus (UBLOrder P) :=
  ublUpperImageNucleus (posetClosureLift c₀)

lemma posetClosureUBLOrderNucleus_def {P : Type*} [PartialOrder P] [Finite P]
    (c₀ : ClosureOperator P) :
    posetClosureUBLOrderNucleus c₀ = ublUpperImageNucleus (posetClosureLift c₀) := by rfl

/-- `posetClosureUBLOrderNucleus c₀` preserves binary joins (`⊔`) as well as meets (`⊓`) and `⊥`
for every `c₀ : ClosureOperator P` on a finite poset `P`. -/
@[simp]
theorem posetClosureUBLOrderNucleus_map_sup {P : Type*} [PartialOrder P] [Finite P]
    (c₀ : ClosureOperator P) (U V : UBLOrder P) :
    posetClosureUBLOrderNucleus c₀ (U ⊔ V) =
      posetClosureUBLOrderNucleus c₀ U ⊔ posetClosureUBLOrderNucleus c₀ V :=
  ublUpperImageNucleus_map_sup (posetClosureLift c₀) (posetClosureLift_sup c₀) U V

/-- `posetClosureUBLOrderNucleus c₀` fixes `⊥` on `UBLOrder P`. -/
@[simp]
theorem posetClosureUBLOrderNucleus_map_bot {P : Type*} [PartialOrder P] [Finite P]
    (c₀ : ClosureOperator P) :
    posetClosureUBLOrderNucleus c₀ ⊥ = ⊥ :=
  ublUpperImageNucleus_map_bot (posetClosureLift c₀) (posetClosureLift_bot c₀)

/-- Induced `Nucleus` on `UBL P` from any `c₀ : ClosureOperator P` on a finite poset `P`. -/
noncomputable def posetClosureUBLNucleus {P : Type*} [PartialOrder P] [Finite P]
    (c₀ : ClosureOperator P) : Nucleus (UBL P) :=
  ublPreimageNucleus (posetClosureLift c₀)

lemma posetClosureUBLNucleus_def {P : Type*} [PartialOrder P] [Finite P]
    (c₀ : ClosureOperator P) :
    posetClosureUBLNucleus c₀ = ublPreimageNucleus (posetClosureLift c₀) := by rfl

/-- `posetClosureUBLNucleus c₀` preserves binary joins (`⊔`) on `UBL P`. -/
@[simp]
theorem posetClosureUBLNucleus_map_sup {P : Type*} [PartialOrder P] [Finite P]
    (c₀ : ClosureOperator P) (U V : UBL P) :
    posetClosureUBLNucleus c₀ (U ⊔ V) =
      posetClosureUBLNucleus c₀ U ⊔ posetClosureUBLNucleus c₀ V :=
  ublPreimageNucleus_map_sup (posetClosureLift c₀) U V

/-- Poset version-upgrade `ClosureOperator` on `CompleteEventSet D.toPreDSC` (`rdp D`) induced by
an idempotent event upgrade `v : E → E` whose image preserves event enablement (`Y ∈ D.deps e →
Y.image v ∈ D.deps (v e)`), sending each complete event set `X` to `X ∪ v(X)`. -/
def dscEventUpgradeClosure {E : Type*} [Finite E] [DecidableEq E] (D : DSC E) (v : E → E)
    (hv_idem : ∀ e : E, v (v e) = v e)
    (hv_self : ∀ ⦃e : E⦄ ⦃Y : Finset E⦄, Y ∈ D.deps e → Y.image v ∈ D.deps (v e)) :
    ClosureOperator (CompleteEventSet D.toPreDSC) :=
  ClosureOperator.mk'
    (fun X ↦ ⟨X.carrier ∪ X.carrier.image v, by
      intro x hx
      rcases Finset.mem_union.mp hx with hxX | hxv
      · obtain ⟨Y, hYD, hYX⟩ := X.isComplete x hxX
        exact ⟨Y, hYD, hYX.trans Finset.subset_union_left⟩
      · obtain ⟨e, heX, rfl⟩ := Finset.mem_image.mp hxv
        obtain ⟨Y, hYD, hYX⟩ := X.isComplete e heX
        exact ⟨Y.image v, hv_self hYD,
          (Finset.image_subset_iff.mpr fun z hz ↦
            Finset.mem_image_of_mem v (hYX hz)).trans Finset.subset_union_right⟩⟩)
    (fun _ _ hXY ↦ Finset.union_subset_union hXY (Finset.image_subset_image hXY))
    (fun _ ↦ Finset.subset_union_left)
    (fun X ↦ by
      change (X.carrier ∪ X.carrier.image v) ∪ (X.carrier ∪ X.carrier.image v).image v ⊆
        X.carrier ∪ X.carrier.image v
      refine Finset.union_subset le_rfl ?_
      rw [Finset.image_union]
      refine Finset.union_subset Finset.subset_union_right ?_
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨e, heX, rfl⟩ := Finset.mem_image.mp hy
      rw [hv_idem e]
      exact Finset.subset_union_right (Finset.mem_image_of_mem v heX))

@[simp, grind =]
lemma dscEventUpgradeClosure_carrier {E : Type*} [Finite E] [DecidableEq E] (D : DSC E)
    (v : E → E) (hv_idem : ∀ e : E, v (v e) = v e)
    (hv_self : ∀ ⦃e : E⦄ ⦃Y : Finset E⦄, Y ∈ D.deps e → Y.image v ∈ D.deps (v e))
    (X : CompleteEventSet D.toPreDSC) :
    (dscEventUpgradeClosure D v hv_idem hv_self X).carrier = X.carrier ∪ X.carrier.image v := by
  rfl

/-- Unconditional version-upgrade nucleus on `UBLOrder (CompleteEventSet D.toPreDSC)` preserving
both meets and joins for every DSC `D` and every idempotent enablement-preserving event upgrade
`v : E → E`. -/
noncomputable def dscEventUpgradeUBLOrderNucleus {E : Type*} [Finite E] [DecidableEq E]
    (D : DSC E) (v : E → E) (hv_idem : ∀ e : E, v (v e) = v e)
    (hv_self : ∀ ⦃e : E⦄ ⦃Y : Finset E⦄, Y ∈ D.deps e → Y.image v ∈ D.deps (v e)) :
    Nucleus (UBLOrder (CompleteEventSet D.toPreDSC)) :=
  posetClosureUBLOrderNucleus (dscEventUpgradeClosure D v hv_idem hv_self)

/-- `dscEventUpgradeUBLOrderNucleus` preserves binary joins (`⊔`) on
`UBLOrder (CompleteEventSet D.toPreDSC)`. -/
@[simp]
theorem dscEventUpgradeUBLOrderNucleus_map_sup {E : Type*} [Finite E] [DecidableEq E]
    (D : DSC E) (v : E → E) (hv_idem : ∀ e : E, v (v e) = v e)
    (hv_self : ∀ ⦃e : E⦄ ⦃Y : Finset E⦄, Y ∈ D.deps e → Y.image v ∈ D.deps (v e))
    (U V : UBLOrder (CompleteEventSet D.toPreDSC)) :
    dscEventUpgradeUBLOrderNucleus D v hv_idem hv_self (U ⊔ V) =
      dscEventUpgradeUBLOrderNucleus D v hv_idem hv_self U ⊔
        dscEventUpgradeUBLOrderNucleus D v hv_idem hv_self V :=
  posetClosureUBLOrderNucleus_map_sup _ U V

/-- Dual unconditional version-upgrade nucleus on `UBL (CompleteEventSet D.toPreDSC)` preserving
both meets and joins. -/
noncomputable def dscEventUpgradeUBLNucleus {E : Type*} [Finite E] [DecidableEq E]
    (D : DSC E) (v : E → E) (hv_idem : ∀ e : E, v (v e) = v e)
    (hv_self : ∀ ⦃e : E⦄ ⦃Y : Finset E⦄, Y ∈ D.deps e → Y.image v ∈ D.deps (v e)) :
    Nucleus (UBL (CompleteEventSet D.toPreDSC)) :=
  posetClosureUBLNucleus (dscEventUpgradeClosure D v hv_idem hv_self)

/-- `dscEventUpgradeUBLNucleus` preserves binary joins (`⊔`) on
`UBL (CompleteEventSet D.toPreDSC)`. -/
@[simp]
theorem dscEventUpgradeUBLNucleus_map_sup {E : Type*} [Finite E] [DecidableEq E]
    (D : DSC E) (v : E → E) (hv_idem : ∀ e : E, v (v e) = v e)
    (hv_self : ∀ ⦃e : E⦄ ⦃Y : Finset E⦄, Y ∈ D.deps e → Y.image v ∈ D.deps (v e))
    (U V : UBL (CompleteEventSet D.toPreDSC)) :
    dscEventUpgradeUBLNucleus D v hv_idem hv_self (U ⊔ V) =
      dscEventUpgradeUBLNucleus D v hv_idem hv_self U ⊔
        dscEventUpgradeUBLNucleus D v hv_idem hv_self V :=
  posetClosureUBLNucleus_map_sup _ U V

end Theorem51

/-! ### 4. Decidable Finite Reduction Helpers, Figure 5, and Non-Join-Preserving Nuclei -/

section Figure5AndCounterexample

private def posetSupIrredDecBool {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableLE P] [DecidableLT P] (x : P) : Bool :=
  decide (∃ w : P, (∀ y : P, y < x → y ≤ w) ∧ ¬ x ≤ w)

private lemma posetSupIrred_iff_decBool {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableLE P] [DecidableLT P] (x : P) :
    PosetSupIrred x ↔ posetSupIrredDecBool x = true := by
  simp only [posetSupIrred_iff, IsLUB, IsLeast, upperBounds, lowerBounds,
    Set.mem_ofPred_eq, posetSupIrredDecBool, decide_eq_true_eq]
  refine ⟨fun h ↦ ?_, fun ⟨w, hw, hnw⟩ hlub ↦ hnw (hlub.2 hw)⟩
  by_contra! hall
  exact h ⟨fun _ hy ↦ hy.le, fun w hw ↦ hall w hw⟩

private abbrev IrredDec (P : Type*) [PartialOrder P] [Fintype P]
    [DecidableLE P] [DecidableLT P] : Type _ :=
  {p : P // posetSupIrredDecBool p = true}

private def posetSupIrredOrderIsoIrredDec (P : Type*) [PartialOrder P] [Fintype P]
    [DecidableLE P] [DecidableLT P] :
    {p : P // PosetSupIrred p} ≃o IrredDec P where
  toFun p := ⟨p.1, (posetSupIrred_iff_decBool p.1).mp p.2⟩
  invFun p := ⟨p.1, (posetSupIrred_iff_decBool p.1).mpr p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private abbrev LowerDec (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α]
    [DecidableLE α] : Type _ :=
  {S : Finset α // decide (∀ x ∈ S, ∀ y : α, y ≤ x → y ∈ S) = true}

private instance instPartialOrderLowerDec {α : Type*} [PartialOrder α] [Fintype α]
    [DecidableEq α] [DecidableLE α] : PartialOrder (LowerDec α) :=
  PartialOrder.lift Subtype.val fun _ _ ↦ Subtype.ext

private instance instDecidableLELowerDec {α : Type*} [PartialOrder α] [Fintype α]
    [DecidableEq α] [DecidableLE α] : DecidableLE (LowerDec α) :=
  fun S T ↦ inferInstanceAs (Decidable (S.1 ⊆ T.1))

private noncomputable def lowerSetOrderIsoLowerDec (α : Type*) [PartialOrder α] [Fintype α]
    [DecidableEq α] [DecidableLE α] : LowerSet α ≃o LowerDec α where
  toFun I :=
    let _ : DecidablePred (· ∈ I) := Classical.decPred _
    ⟨Finset.univ.filter (· ∈ I), decide_eq_true fun _ hx _ hyx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, I.lower hyx (Finset.mem_filter.mp hx).2⟩⟩
  invFun S := ⟨(S.1 : Set α), fun x y hyx hx ↦ (of_decide_eq_true S.2) x hx y hyx⟩
  left_inv I := by
    ext x
    change x ∈ (@Finset.filter α (· ∈ I) (Classical.decPred _) Finset.univ) ↔ x ∈ I
    simp
  right_inv S := by
    ext x
    change x ∈ (@Finset.filter α (· ∈ (S.1 : Set α)) (Classical.decPred _) Finset.univ) ↔ x ∈ S.1
    simp
  map_rel_iff' {I J} := by
    change (@Finset.filter α (· ∈ I) (Classical.decPred _) Finset.univ) ⊆
        (@Finset.filter α (· ∈ J) (Classical.decPred _) Finset.univ) ↔ I ≤ J
    simp only [Finset.subset_iff, @Finset.mem_filter, Finset.mem_univ, true_and]
    rfl

@[simp]
private lemma mem_lowerSetOrderIsoLowerDec_iff {α : Type*} [PartialOrder α] [Fintype α]
    [DecidableEq α] [DecidableLE α] (I : LowerSet α) (x : α) :
    x ∈ (lowerSetOrderIsoLowerDec α I).1 ↔ x ∈ I := by
  change x ∈ (@Finset.filter α (· ∈ I) (Classical.decPred _) Finset.univ) ↔ x ∈ I
  simp

private noncomputable def upperSetOrderIsoLowerDec (α : Type*) [PartialOrder α] [Fintype α]
    [DecidableEq α] [DecidableLE α] : UpperSet α ≃o LowerDec α :=
  upperSetIsoLowerSet.trans (lowerSetOrderIsoLowerDec α)

private lemma natCard_upperSet_eq_fintype_card (α : Type*) [PartialOrder α] [Fintype α]
    [DecidableEq α] [DecidableLE α] :
    Nat.card (UpperSet α) = Fintype.card (LowerDec α) := by
  rw [Nat.card_congr (upperSetOrderIsoLowerDec α).toEquiv, Nat.card_eq_fintype_card]

private lemma natCard_ubl_eq_fintype_card (P : Type*) [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableLE P] [DecidableLT P] :
    Nat.card (UBL P) = Fintype.card (LowerDec (LowerDec (IrredDec P))) := by
  have heq : Nat.card (UBL P) = Nat.card (UpperSet (LowerDec (IrredDec P))) :=
    Nat.card_congr (OrderDual.ofDual.trans
      (UpperSet.map ((lowerSetOrderIsoOfOrderIso (posetSupIrredOrderIsoIrredDec P)).trans
        (lowerSetOrderIsoLowerDec (IrredDec P)))).toEquiv)
  rw [heq, natCard_upperSet_eq_fintype_card]

/-- Discrete poset on `α` (where `x ≤ y ↔ x = y`). -/
@[ext]
structure DiscretePoset (α : Type*) where
  /-- The underlying element of `α`. -/
  val : α
  deriving DecidableEq

/-- Discrete partial order on `DiscretePoset α` (`x ≤ y ↔ x = y`). -/
instance instPartialOrderDiscretePoset {α : Type*} : PartialOrder (DiscretePoset α) where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

/-- Decidable `≤` on `DiscretePoset α` when `[DecidableEq α]`. -/
instance instDecidableLEDiscretePoset {α : Type*} [DecidableEq α] :
    DecidableLE (DiscretePoset α) :=
  fun x y ↦ inferInstanceAs (Decidable (x = y))

/-- `Fintype` instance on `DiscretePoset α` when `[Fintype α]`. -/
instance instFintypeDiscretePoset {α : Type*} [Fintype α] : Fintype (DiscretePoset α) :=
  Fintype.ofEquiv α ⟨DiscretePoset.mk, DiscretePoset.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The free bounded distributive lattice `UpperSet (LowerSet (DiscretePoset Bool))` on a
two-element discrete antichain poset has cardinality `6` (Dedekind number `M(2) = 6`). -/
theorem card_freeDistrib_discreteTwo :
    Nat.card (UpperSet (LowerSet (DiscretePoset Bool))) = 6 := by
  rw [Nat.card_congr (UpperSet.map (lowerSetOrderIsoLowerDec (DiscretePoset Bool))).toEquiv,
    natCard_upperSet_eq_fintype_card]
  decide

/-- Two-event independent DSC (`false` and `true` both have empty prerequisite `{∅}`). -/
def discreteTwoDSC : DSC Bool where
  deps _ := {∅}
  complete_of_mem_deps := by
    intro _ Y hY; rw [Finset.mem_singleton] at hY; subst hY
    exact isCompleteEventSet_empty _
  notMem_of_mem_deps := by
    intro _ Y hY; rw [Finset.mem_singleton] at hY; subst hY; simp

/-- `UBL` of the 2-event discrete DSC has cardinality `6`. -/
theorem card_ubl_discreteTwo :
    Nat.card (UBL (CompleteEventSet discreteTwoDSC.toPreDSC)) = 6 := by
  rw [natCard_ubl_eq_fintype_card]
  decide

private lemma dual_ublAtom_himp_singleton_top {P : Type*} [PartialOrder P]
    {u v : {p : P // PosetSupIrred p}} (hvu : ¬ v ≤ u)
    (hall : ∀ q : {p : P // PosetSupIrred p}, q = u ∨ q = v) :
    (OrderDual.toDual (ublAtom u) : UBL P) ⇨
        OrderDual.toDual (UpperSet.Ici (⊤ : LowerSet {p : P // PosetSupIrred p})) =
      OrderDual.toDual (ublAtom v) := by
  let L := LowerSet {p : P // PosetSupIrred p}
  let a : UBL P := OrderDual.toDual (UpperSet.Ici (⊤ : L))
  refine le_antisymm ?_ ?_
  · intro I hI
    have hw : (OrderDual.toDual (UpperSet.Ici I) : UBL P) ≤
        OrderDual.toDual (ublAtom u) ⇨ a :=
      fun _ hIK ↦ (OrderDual.ofDual (OrderDual.toDual (ublAtom u) ⇨ a)).upper hIK hI
    have hinf : OrderDual.toDual (UpperSet.Ici I) ⊓ OrderDual.toDual (ublAtom u) ≤ a :=
      le_himp_iff.mp hw
    have hK : I ⊔ LowerSet.Iic u ∈
        OrderDual.ofDual (OrderDual.toDual (UpperSet.Ici I) ⊓ OrderDual.toDual (ublAtom u)) :=
      ⟨UpperSet.mem_Ici_iff.mpr le_sup_left,
       LowerSet.mem_sup_iff.mpr (Or.inr (LowerSet.mem_Iic_iff.mpr le_rfl))⟩
    have htop : (⊤ : L) ≤ I ⊔ LowerSet.Iic u := UpperSet.mem_Ici_iff.mp (hinf hK)
    rcases LowerSet.mem_sup_iff.mp (htop (Set.mem_univ v)) with hvI | hvu'
    · exact hvI
    · exact absurd (LowerSet.mem_Iic_iff.mp hvu') hvu
  · rw [le_himp_iff]
    intro I ⟨hvI, huI⟩
    exact UpperSet.mem_Ici_iff.mpr fun q _ ↦ by
      rcases hall q with rfl | rfl <;> assumption

/-- Concrete witness of a `Nucleus` on `UBL (CompleteEventSet discreteTwoDSC.toPreDSC)` that does
not preserve binary joins (`⊔`), showing that not all nuclei on `UBL` arise from closure operators
on `BL`. -/
theorem exists_nucleus_not_map_sup_ubl :
    ∃ (j : Nucleus (UBL (CompleteEventSet discreteTwoDSC.toPreDSC)))
      (x y : UBL (CompleteEventSet discreteTwoDSC.toPreDSC)),
      j (x ⊔ y) ≠ j x ⊔ j y := by
  let P := CompleteEventSet discreteTwoDSC.toPreDSC
  let Q := {p : P // PosetSupIrred p}
  have hq₀ : PosetSupIrred (⟨{false}, by decide⟩ : P) :=
    (posetSupIrred_iff_decBool _).mpr (by decide)
  have hq₁ : PosetSupIrred (⟨{true}, by decide⟩ : P) :=
    (posetSupIrred_iff_decBool _).mpr (by decide)
  let q₀ : Q := ⟨⟨{false}, by decide⟩, hq₀⟩
  let q₁ : Q := ⟨⟨{true}, by decide⟩, hq₁⟩
  have hall : ∀ q : Q, q = q₀ ∨ q = q₁ := by
    intro q
    have hdec : ∀ r : IrredDec P, r.1.carrier = {false} ∨ r.1.carrier = {true} := by decide
    rcases hdec (posetSupIrredOrderIsoIrredDec P q) with h | h
    · exact Or.inl (Subtype.ext (CompleteEventSet.ext h))
    · exact Or.inr (Subtype.ext (CompleteEventSet.ext h))
  let a : UBL P := OrderDual.toDual (UpperSet.Ici (⊤ : LowerSet Q))
  let x : UBL P := OrderDual.toDual (ublAtom q₀)
  let y : UBL P := OrderDual.toDual (ublAtom q₁)
  have hxa : x ⇨ a = y := dual_ublAtom_himp_singleton_top
    (fun h ↦ absurd (show ({true} : Finset Bool) ⊆ {false} from h) (by decide)) hall
  have hya : y ⇨ a = x := dual_ublAtom_himp_singleton_top
    (fun h ↦ absurd (show ({false} : Finset Bool) ⊆ {true} from h) (by decide))
    fun q ↦ (hall q).symm
  have hxya : (x ⊔ y) ⇨ a = a :=
    le_antisymm (by rw [sup_himp_distrib, hxa, hya]; exact le_himp_iff.mp hxa.ge) le_himp
  refine ⟨heytingDoubleHimpNucleus a, x, y, ?_⟩
  rw [heytingDoubleHimpNucleus_apply, heytingDoubleHimpNucleus_apply,
    heytingDoubleHimpNucleus_apply, hxya, himp_self, hxa, hya, hxa]
  intro htop
  have hmem : (⊥ : LowerSet Q) ∈ OrderDual.ofDual (x ⊔ y) := by
    rw [← htop]; exact Set.mem_univ _
  change q₀ ∈ (⊥ : LowerSet Q) ∨ q₁ ∈ (⊥ : LowerSet Q) at hmem
  simp at hmem

/-- Two-event sequential chain DSC (`false` has `{∅}`, `true` depends on `{false}`). -/
def chainTwoDSC : DSC Bool where
  deps
    | false => {∅}
    | true => {{false}}
  complete_of_mem_deps := by
    intro b Y hY
    cases b <;> rw [Finset.mem_singleton] at hY <;> subst hY
    · exact isCompleteEventSet_empty _
    · intro x hx; rw [Finset.mem_singleton] at hx; subst hx
      exact ⟨∅, by simp, Finset.empty_subset _⟩
  notMem_of_mem_deps := by
    intro b Y hY
    cases b <;> rw [Finset.mem_singleton] at hY <;> subst hY <;> decide

/-- `UBL` of the 2-event sequential chain DSC has cardinality `4`. -/
theorem card_ubl_chainTwo :
    Nat.card (UBL (CompleteEventSet chainTwoDSC.toPreDSC)) = 4 := by
  rw [natCard_ubl_eq_fintype_card]
  decide

/-- Three-event V-shaped DSC where `a` has `{∅}` and both `b` and `c` depend on `{a}`. -/
def veeThreeDSC : DSC S7Event where
  deps
    | .a => {∅}
    | .b => {{.a}}
    | .c => {{.a}}
  complete_of_mem_deps := by
    intro e Y hY
    cases e <;> rw [Finset.mem_singleton] at hY <;> subst hY
    · exact isCompleteEventSet_empty _
    · intro x hx; rw [Finset.mem_singleton] at hx; subst hx
      exact ⟨∅, by simp, Finset.empty_subset _⟩
    · intro x hx; rw [Finset.mem_singleton] at hx; subst hx
      exact ⟨∅, by simp, Finset.empty_subset _⟩
  notMem_of_mem_deps := by
    intro e Y hY
    cases e <;> rw [Finset.mem_singleton] at hY <;> subst hY <;> decide

/-- `UBL` of the 3-event V-shaped DSC has cardinality `7`. -/
theorem card_ubl_veeThree :
    Nat.card (UBL (CompleteEventSet veeThreeDSC.toPreDSC)) = 7 := by
  rw [natCard_ubl_eq_fintype_card]
  decide

end Figure5AndCounterexample

/-! ### 5. Verification of Figure 6 (`S₇`) and Fixed-Point Chains (`lines 502–522`) -/

section Figure6S7

private def s7IrredB : IrredDec (CompleteEventSet s7DSC.toPreDSC) :=
  ⟨⟨{.b}, by decide⟩, by decide⟩

private def s7IrredC : IrredDec (CompleteEventSet s7DSC.toPreDSC) :=
  ⟨⟨{.c}, by decide⟩, by decide⟩

private def s7IrredAB : IrredDec (CompleteEventSet s7DSC.toPreDSC) :=
  ⟨⟨{.a, .b}, by decide⟩, by decide⟩

private def s7IrredAC : IrredDec (CompleteEventSet s7DSC.toPreDSC) :=
  ⟨⟨{.a, .c}, by decide⟩, by decide⟩

private def s7IrredDecOrderIso :
    IrredDec (CompleteEventSet s7DSC.toPreDSC) ≃o DiscretePoset Bool × Fin 2 where
  toFun p :=
    (⟨decide (S7Event.b ∈ p.1.carrier)⟩,
     if S7Event.a ∈ p.1.carrier then 1 else 0)
  invFun q := match q.1.val, q.2 with
    | true, ⟨0, _⟩ => s7IrredB
    | true, ⟨1, _⟩ => s7IrredAB
    | false, ⟨0, _⟩ => s7IrredC
    | false, ⟨1, _⟩ => s7IrredAC
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by decide

private def lowerSetAntichainBoolProdOrderIso (α : Type*) [PartialOrder α] :
    LowerSet (DiscretePoset Bool × α) ≃o LowerSet α × LowerSet α where
  toFun I :=
    (⟨{x | (⟨true⟩, x) ∈ I}, fun _ _ hxy hx ↦
        I.lower (Prod.mk_le_mk.mpr ⟨le_rfl, hxy⟩) (show (⟨true⟩, _) ∈ I from hx)⟩,
     ⟨{x | (⟨false⟩, x) ∈ I}, fun _ _ hxy hx ↦
        I.lower (Prod.mk_le_mk.mpr ⟨le_rfl, hxy⟩) (show (⟨false⟩, _) ∈ I from hx)⟩)
  invFun p :=
    ⟨{q | if q.1.val then q.2 ∈ p.1 else q.2 ∈ p.2}, by
      rintro ⟨⟨b₁⟩, x₁⟩ ⟨⟨b₂⟩, x₂⟩ hle hmem
      obtain ⟨hb, hx⟩ := Prod.mk_le_mk.mp hle
      have hbeq : b₁ = b₂ :=
        (congrArg DiscretePoset.val (show (⟨b₂⟩ : DiscretePoset Bool) = ⟨b₁⟩ from hb)).symm
      subst hbeq
      cases b₁
      · exact p.2.lower hx hmem
      · exact p.1.lower hx hmem⟩
  left_inv I := by ext ⟨⟨b⟩, x⟩; cases b <;> rfl
  right_inv p := by rcases p with ⟨I₁, I₂⟩; ext x <;> rfl
  map_rel_iff' {I J} := by
    refine ⟨fun ⟨h₁, h₂⟩ ⟨⟨b⟩, x⟩ hx ↦ ?_, fun h ↦ ⟨fun x hx ↦ h hx, fun x hx ↦ h hx⟩⟩
    cases b
    · exact h₂ hx
    · exact h₁ hx

private noncomputable def lowerSetFin2OrderIsoFin3 : LowerSet (Fin 2) ≃o Fin 3 :=
  (lowerSetOrderIsoLowerDec (Fin 2)).trans
    { toFun := fun S ↦ ⟨S.1.card, by
        have hle := Finset.card_le_univ S.1
        simpa using Nat.lt_succ_of_le hle⟩
      invFun := fun k ↦ match k with
        | ⟨0, _⟩ => ⟨∅, by decide⟩
        | ⟨1, _⟩ => ⟨{0}, by decide⟩
        | ⟨2, _⟩ => ⟨{0, 1}, by decide⟩
      left_inv := by decide
      right_inv := by decide
      map_rel_iff' := by decide }

private def prodOrderIsoCongr {α₁ α₂ β₁ β₂ : Type*} [Preorder α₁] [Preorder α₂]
    [Preorder β₁] [Preorder β₂] (e₁ : α₁ ≃o β₁) (e₂ : α₂ ≃o β₂) :
    α₁ × α₂ ≃o β₁ × β₂ where
  toFun p := (e₁ p.1, e₂ p.2)
  invFun q := (e₁.symm q.1, e₂.symm q.2)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  map_rel_iff' := by simp [Prod.mk_le_mk]

private noncomputable def s7BLLowerSetOrderIsoFin3Prod :
    LowerSet {p : CompleteEventSet s7DSC.toPreDSC // PosetSupIrred p} ≃o Fin 3 × Fin 3 :=
  (lowerSetOrderIsoOfOrderIso
    ((posetSupIrredOrderIsoIrredDec _).trans s7IrredDecOrderIso)).trans <|
    (lowerSetAntichainBoolProdOrderIso (Fin 2)).trans <|
      prodOrderIsoCongr lowerSetFin2OrderIsoFin3 lowerSetFin2OrderIsoFin3

private noncomputable def upperSetFin3OrderIsoFin4 : UpperSet (Fin 3) ≃o Fin 4 :=
  (upperSetOrderIsoLowerDec (Fin 3)).trans
    { toFun := fun S ↦ ⟨S.1.card, by
        have hle := Finset.card_le_univ S.1
        simpa using Nat.lt_succ_of_le hle⟩
      invFun := fun k ↦ match k with
        | ⟨0, _⟩ => ⟨∅, by decide⟩
        | ⟨1, _⟩ => ⟨{0}, by decide⟩
        | ⟨2, _⟩ => ⟨{0, 1}, by decide⟩
        | ⟨3, _⟩ => ⟨{0, 1, 2}, by decide⟩
      left_inv := by decide
      right_inv := by decide
      map_rel_iff' := by decide }

private noncomputable def upperSetFin3ProdEquivAntitone :
    UpperSet (Fin 3 × Fin 3) ≃ {f : Fin 3 → Fin 4 // Antitone f} where
  toFun U :=
    ⟨fun i ↦ upperSetFin3OrderIsoFin4 ⟨{j | (i, j) ∈ U},
        fun _ _ hxy hx ↦ U.upper (Prod.mk_le_mk.mpr ⟨le_rfl, hxy⟩) hx⟩,
     fun _ _ hi ↦ upperSetFin3OrderIsoFin4.monotone
       (fun _ hj ↦ U.upper (Prod.mk_le_mk.mpr ⟨hi, le_rfl⟩) hj)⟩
  invFun f :=
    ⟨{p | p.2 ∈ upperSetFin3OrderIsoFin4.symm (f.1 p.1)}, by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hle hmem
      obtain ⟨hi, hj⟩ := Prod.mk_le_mk.mp hle
      have hsub : upperSetFin3OrderIsoFin4.symm (f.1 i₂) ≤
          upperSetFin3OrderIsoFin4.symm (f.1 i₁) :=
        upperSetFin3OrderIsoFin4.symm.monotone (f.2 hi)
      exact (upperSetFin3OrderIsoFin4.symm (f.1 i₂)).upper hj (hsub hmem)⟩
  left_inv U := by
    ext ⟨i, j⟩
    change j ∈ upperSetFin3OrderIsoFin4.symm (upperSetFin3OrderIsoFin4 _) ↔ (i, j) ∈ U
    rw [OrderIso.symm_apply_apply]; rfl
  right_inv f := by
    apply Subtype.ext; funext i
    exact upperSetFin3OrderIsoFin4.apply_symm_apply (f.1 i)

/-- The free distributive lattice `UBLOrder (CompleteEventSet s7DSC.toPreDSC)` over `BL(S₇)` has
cardinality `20`. -/
theorem card_ublOrder_s7 :
    Nat.card (UBLOrder (CompleteEventSet s7DSC.toPreDSC)) = 20 := by
  rw [Nat.card_congr (UpperSet.map s7BLLowerSetOrderIsoFin3Prod).toEquiv,
    Nat.card_congr upperSetFin3ProdEquivAntitone]
  let e : {f : Fin 3 → Fin 4 // Antitone f} ≃
      {f : Fin 3 → Fin 4 // decide (f 1 ≤ f 0 ∧ f 2 ≤ f 1) = true} :=
    Equiv.subtypeEquivRight fun f ↦ by
      simp only [decide_eq_true_eq]
      refine ⟨fun hf ↦ ⟨hf (by decide), hf (by decide)⟩, fun ⟨h10, h21⟩ i j hij ↦ ?_⟩
      fin_cases i <;> fin_cases j
      · exact le_rfl
      · exact h10
      · exact h21.trans h10
      · exact absurd hij (by decide)
      · exact le_rfl
      · exact h21
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact le_rfl
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

/-- The free distributive lattice `UBL (CompleteEventSet s7DSC.toPreDSC)` over `BL(S₇)` has
cardinality `20`. -/
theorem card_ubl_s7 :
    Nat.card (UBL (CompleteEventSet s7DSC.toPreDSC)) = 20 := by
  rw [Nat.card_congr OrderDual.ofDual]
  exact card_ublOrder_s7

private noncomputable def irredLowerDecIso (P : Type*) [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableLE P] [DecidableLT P] :
    LowerSet {p : P // PosetSupIrred p} ≃o LowerDec (IrredDec P) :=
  (lowerSetOrderIsoOfOrderIso (posetSupIrredOrderIsoIrredDec P)).trans
    (lowerSetOrderIsoLowerDec (IrredDec P))

@[simp]
private lemma mem_irredLowerDecIso_iff {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableLE P] [DecidableLT P]
    (I : LowerSet {p : P // PosetSupIrred p}) (q : IrredDec P) :
    q ∈ (irredLowerDecIso P I).1 ↔ (posetSupIrredOrderIsoIrredDec P).symm q ∈ I := by
  rw [irredLowerDecIso, OrderIso.trans_apply, mem_lowerSetOrderIsoLowerDec_iff]
  rfl

@[simp]
private lemma mem_irredLowerDecIso_symm_iff {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableLE P] [DecidableLT P]
    (S : LowerDec (IrredDec P)) (q : {p : P // PosetSupIrred p}) :
    q ∈ (irredLowerDecIso P).symm S ↔ posetSupIrredOrderIsoIrredDec P q ∈ S.1 := by
  change q ∈ (lowerSetOrderIsoOfOrderIso (posetSupIrredOrderIsoIrredDec P)).symm
      ((lowerSetOrderIsoLowerDec (IrredDec P)).symm S) ↔ _
  rfl

private noncomputable def closedLowerDecEquiv {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableLE P] [DecidableLT P] (c₀ : ClosureOperator P) :
    {I : LowerSet {p : P // PosetSupIrred p} // (posetClosureLift c₀).IsClosed I} ≃o
      {S : LowerDec (IrredDec P) //
        decide (∀ q : IrredDec P, (∃ p ∈ S.1, q.1 ≤ c₀ p.1) → q ∈ S.1) = true} where
  toFun I :=
    ⟨irredLowerDecIso P I.1, decide_eq_true fun q ⟨p, hp, hqc⟩ ↦ by
      have hpI : (posetSupIrredOrderIsoIrredDec P).symm p ∈ I.1 :=
        (mem_irredLowerDecIso_iff I.1 p).mp hp
      have hq_lift : (posetSupIrredOrderIsoIrredDec P).symm q ∈ posetClosureLift c₀ I.1 :=
        (mem_posetClosureLift_iff c₀).mpr ⟨_, hpI, hqc⟩
      exact (mem_irredLowerDecIso_iff I.1 q).mpr (I.2.closure_eq ▸ hq_lift)⟩
  invFun S :=
    ⟨(irredLowerDecIso P).symm S.1,
      (posetClosureLift c₀).isClosed_iff_closure_le.mpr fun q hq ↦ by
        obtain ⟨p, hp, hqc⟩ := (mem_posetClosureLift_iff c₀).mp hq
        have hpS : posetSupIrredOrderIsoIrredDec P p ∈ S.1.1 :=
          (mem_irredLowerDecIso_symm_iff S.1 p).mp hp
        exact (mem_irredLowerDecIso_symm_iff S.1 q).mpr
          ((of_decide_eq_true S.2) (posetSupIrredOrderIsoIrredDec P q) ⟨_, hpS, hqc⟩)⟩
  left_inv I := Subtype.ext ((irredLowerDecIso P).symm_apply_apply I.1)
  right_inv S := Subtype.ext ((irredLowerDecIso P).apply_symm_apply S.1)
  map_rel_iff' := (irredLowerDecIso P).map_rel_iff

/-- Symmetric version-equivalence closure operator on `S₇` whose closed configurations are `∅`,
`{b, c}`, and `{a, b, c}`. -/
def s7Fig4Closure : ClosureOperator (CompleteEventSet s7DSC.toPreDSC) :=
  ClosureOperator.mk'
    (fun X ↦
      if X.carrier = ∅ then ⟨∅, by decide⟩
      else if S7Event.a ∈ X.carrier then ⟨{.a, .b, .c}, by decide⟩
      else ⟨{.b, .c}, by decide⟩)
    (by decide)
    (by decide)
    (by decide)

/-- `s7Fig4Closure` has exactly `3` closed elements (`∅`, `{b, c}`, `{a, b, c}`) in `S₇`. -/
theorem card_closed_s7Fig4Closure :
    Nat.card {X : CompleteEventSet s7DSC.toPreDSC // s7Fig4Closure.IsClosed X} = 3 := by
  let e : {X : CompleteEventSet s7DSC.toPreDSC // s7Fig4Closure.IsClosed X} ≃
      {X : CompleteEventSet s7DSC.toPreDSC // decide (s7Fig4Closure X ≤ X) = true} :=
    Equiv.subtypeEquivRight fun X ↦ by
      rw [s7Fig4Closure.isClosed_iff_closure_le, decide_eq_true_eq]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

private noncomputable def closedS7Fig4BLOrderIsoFin3 :
    {I : LowerSet {p : CompleteEventSet s7DSC.toPreDSC // PosetSupIrred p} //
      (posetClosureLift s7Fig4Closure).IsClosed I} ≃o Fin 3 :=
  (closedLowerDecEquiv s7Fig4Closure).trans
    { toFun := fun S ↦
        if S.1.1.card = 0 then 0
        else if S.1.1.card = 2 then 1
        else 2
      invFun := fun k ↦ match k with
        | ⟨0, _⟩ => ⟨⟨∅, by decide⟩, by decide⟩
        | ⟨1, _⟩ => ⟨⟨{s7IrredB, s7IrredC}, by decide⟩, by decide⟩
        | ⟨2, _⟩ => ⟨⟨Finset.univ, by decide⟩, by decide⟩
      left_inv := by decide
      right_inv := by decide
      map_rel_iff' := by decide }

/-- The lifted closure `posetClosureLift s7Fig4Closure` on `BL(S₇)` has `3` closed elements
forming a 3-element chain (`⊥ < bc < ⊤`). -/
theorem card_closed_posetClosureLift_s7Fig4 :
    Nat.card {I : LowerSet {p : CompleteEventSet s7DSC.toPreDSC // PosetSupIrred p} //
      (posetClosureLift s7Fig4Closure).IsClosed I} = 3 := by
  rw [Nat.card_congr closedS7Fig4BLOrderIsoFin3.toEquiv, Nat.card_eq_fintype_card]
  decide

/-- Order isomorphism identifying the fixed-point sublattice of
`posetClosureUBLOrderNucleus s7Fig4Closure` on `UBLOrder (CompleteEventSet s7DSC.toPreDSC)` with
the 4-element linear order `Fin 4` (`true < bc < a_b a_c < false`). -/
noncomputable def fixedPointsS7Fig4OrderIsoFin4 :
    Set.range (posetClosureUBLOrderNucleus s7Fig4Closure) ≃o Fin 4 :=
  (rangeUpperSetImageOrderIso (posetClosureLift s7Fig4Closure)).trans <|
    (UpperSet.map closedS7Fig4BLOrderIsoFin3).trans upperSetFin3OrderIsoFin4

/-- Under `s7Fig4Closure`, the 20-element lattice `UBLOrder (CompleteEventSet s7DSC.toPreDSC)`
reduces to a 4-element linear fixed-point chain. -/
theorem card_fixedPoints_s7Fig4_ubl :
    Nat.card (Set.range (posetClosureUBLOrderNucleus s7Fig4Closure)) = 4 := by
  rw [Nat.card_congr fixedPointsS7Fig4OrderIsoFin4.toEquiv, Nat.card_eq_fintype_card]
  decide

/-- Asymmetric event-upgrade closure on `s7DSC` sending `b ↦ c` (`a ↦ a`, `c ↦ c`). -/
def s7EventUpgradeClosure : ClosureOperator (CompleteEventSet s7DSC.toPreDSC) :=
  dscEventUpgradeClosure s7DSC
    (fun | .a => .a | .b => .c | .c => .c)
    (fun e ↦ by cases e <;> rfl)
    (fun e Y hY ↦ by
      cases e <;> simp only [s7DSC_deps_a, s7DSC_deps_b, s7DSC_deps_c,
        Finset.mem_insert, Finset.mem_singleton] at hY
      · rcases hY with rfl | rfl <;> decide
      · subst hY; decide
      · subst hY; decide)

/-- Under the asymmetric `v(b) = c` event-upgrade closure `s7EventUpgradeClosure`, the induced
join-preserving nucleus on `UBLOrder (CompleteEventSet s7DSC.toPreDSC)` has `8` fixed points. -/
theorem card_fixedPoints_s7EventUpgrade_ubl :
    Nat.card (Set.range (posetClosureUBLOrderNucleus s7EventUpgradeClosure)) = 8 := by
  rw [posetClosureUBLOrderNucleus_def, ublUpperImageNucleus_def,
    Nat.card_congr (rangeUpperSetImageOrderIso (posetClosureLift s7EventUpgradeClosure)).toEquiv,
    Nat.card_congr (UpperSet.map (closedLowerDecEquiv s7EventUpgradeClosure)).toEquiv,
    natCard_upperSet_eq_fintype_card]
  decide

end Figure6S7

end Papers.arxiv_2004_05688
