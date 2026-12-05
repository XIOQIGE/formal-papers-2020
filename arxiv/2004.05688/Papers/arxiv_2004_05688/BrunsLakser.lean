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

public import PaperLib.Order.Lattice.AntichainBirkhoff
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Hom.CompleteLattice
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2004_05688.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Order.UpperLower.Hom
import Mathlib.Order.UpperLower.Principal

/-!
# Birkhoff Duality and the Bruns–Lakser Completion

Formalization of Section 3 (Birkhoff duality, admissible sets, the Bruns–Lakser / MacNeille
completion `DAIdeal` as a frame/distributive lattice with its universal property, Lemma 3.2 on
finite posets/meet-semilattices, Figure 1 on `S₇`) of Gershom Bazerman and Raymond Puzio,
*The Topological and Logical Structure of Concurrency and Dependency via Distributive Lattices*
(`arXiv:2004.05688v1`), verified under standard Lean axioms.

## Main declarations

- `posetSupIrredLowerSetEquiv`, `birkhoffOrderIsoLowerSetPosetSupIrred`: Birkhoff duality for
  finite posets and finite bounded distributive lattices using `PosetSupIrred`.
- `IsAdmissible`, `DAIdeal`, `DAIdeal.instFrame`: distributive-admissible subsets and `DA`-ideals
  of a meet-semilattice `P`, proving `Order.Frame (DAIdeal P)` via residuation.
- `blEmbed`, `blEmbed_injective`, `blEmbed_inf`, `blEmbed_isLUB_of_isAdmissible`: canonical
  embedding `P → DAIdeal P` preserving meets and joins of admissible subsets.
- `DAIdeal.liftFrameHom`, `DAIdeal.liftFrameHom_blEmbed`, `DAIdeal.liftFrameHom_unique`:
  universal property (Theorem 3.1) characterizing `DAIdeal P`.
- `DAIdeal.liftLatticeHom`, `DAIdeal.liftLatticeHom_blEmbed`, `DAIdeal.liftLatticeHom_unique`:
  finite distributive-lattice universal property (Theorem 3.1 finite case).
- `posetSupIrredEmbed`, `daIdealOrderIsoLowerSetPosetSupIrred`,
  `bl_finite_distrib_idempotent`: finite characterization (Lemma 3.2) and idempotence on finite
  bounded distributive lattices.
- `card_posetSupIrred_s7`, `card_daIdeal_s7`, `card_lowerSet_posetSupIrred_s7`: verification of
  Figure 1 (`|J(S₇)| = 4`, `|BL(S₇)| = 9`).
- `card_admissible_boolProd`, `all_subsets_admissible_boolProd`, `card_daIdeal_boolProd`,
  `card_admissible_s7`, `not_closed_inter_admissible_s7`, `not_closed_union_admissible_s7`,
  `not_meetSemilattice_admissible_s7`: counterexamples showing admissible subsets of `P` do not
  themselves form a lattice or `BL(P)`.

## Source correspondence

- `topo-logic-draft.tex`: Section 3 Birkhoff duality (line 141),
  Definition 3.1 (`IsAdmissible`, lines 157–159), Theorem 3.1 (lines 161–170), idempotence (line
  172), Lemma 3.2 (lines 182–184), Figure 1 (`|BL(S₇)| = 9`, lines 189–218).

## Formalization Notes

Theorem 3.1 states "The partially ordered set of all admissible sets of a meet-semilattice `P` is a
distributive lattice, `\BLc(P)`." Taking `{S : Set P | IsAdmissible S}` directly fails even on
`Bool × Bool` (`16` admissible subsets vs `4` elements in `BL(Bool × Bool)`) and on `S₇` (`104`
admissible subsets, not closed under `∩` or `∪`, vs `9` elements in `BL(S₇)`). In the Bruns–Lakser
construction, `BL(P)` is the lattice `DAIdeal P` of `DA`-ideals (downsets closed under existing
joins of admissible subsets), which satisfies the full universal property and Lemma 3.2 isomorphism.
-/

@[expose] public section

namespace Papers.arxiv_2004_05688

/-! ### 1. Birkhoff Duality with `PosetSupIrred` -/

section BirkhoffDuality

/-- An element `x : P` of a finite poset is bounded above by `y` iff every `PosetSupIrred` element
below `x` is also below `y`. -/
theorem le_iff_forall_posetSupIrred {P : Type*} [PartialOrder P] [Finite P] {x y : P} :
    x ≤ y ↔ ∀ j : P, PosetSupIrred j → j ≤ x → j ≤ y := by
  refine ⟨fun hxy j _ hjx ↦ hjx.trans hxy, fun h ↦ ?_⟩
  by_contra hnot
  classical
  have := Fintype.ofFinite P
  let S : Finset P := Finset.univ.filter fun w : P ↦ w ≤ x ∧ ¬ w ≤ y
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_rfl, hnot⟩
  obtain ⟨w, hwS, hwmin⟩ :=
    Finset.exists_min_image S (fun w ↦ (Finset.univ.filter (· ≤ w)).card) ⟨x, hxS⟩
  have hwx : w ≤ x := (Finset.mem_filter.mp hwS).2.1
  have hwy : ¬ w ≤ y := (Finset.mem_filter.mp hwS).2.2
  have hw_irred : PosetSupIrred w := by
    intro hlub
    refine hwy (hlub.2 fun z hz ↦ ?_)
    by_contra hzy
    have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz.le.trans hwx, hzy⟩
    have hlt : (Finset.univ.filter (· ≤ z)).card < (Finset.univ.filter (· ≤ w)).card :=
      Finset.card_lt_card ⟨fun u hu ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2.trans hz.le⟩, fun hsub ↦ hz.not_ge
        ((Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ w, le_rfl⟩))).2)⟩
    exact hlt.not_ge (hwmin z hzS)
  exact hwy (h w hw_irred hwx)

/-- `PosetSupIrred` characterizes principal downsets in `LowerSet P` for any finite poset `P`. -/
theorem lowerSet_posetSupIrred_iff {P : Type*} [PartialOrder P] [Finite P] {I : LowerSet P} :
    PosetSupIrred I ↔ ∃ a : P, LowerSet.Iic a = I := by
  classical
  have := Fintype.ofFinite P
  have : Finite (LowerSet P) := Finite.of_injective (fun s : LowerSet P ↦ (s : Set P))
    SetLike.coe_injective
  rw [posetSupIrred_iff_supIrred, LowerSet.supIrred_iff_of_finite]

/-- Order equivalence between `P` and `{I : LowerSet P // PosetSupIrred I}` for a finite poset
`P` (`J(O(P)) ≃o P`, Birkhoff duality part 1). -/
noncomputable def posetSupIrredLowerSetEquiv (P : Type*) [PartialOrder P] [Finite P] :
    P ≃o {I : LowerSet P // PosetSupIrred I} where
  toFun a :=
    ⟨LowerSet.Iic a, by
      classical
      have : Finite (LowerSet P) := Finite.of_injective (fun s : LowerSet P ↦ (s : Set P))
        SetLike.coe_injective
      exact posetSupIrred_iff_supIrred.mpr (LowerSet.supIrred_Iic a)⟩
  invFun I := Classical.choose (lowerSet_posetSupIrred_iff.mp I.2)
  left_inv a := by
    classical
    have : Finite (LowerSet P) := Finite.of_injective (fun s : LowerSet P ↦ (s : Set P))
      SetLike.coe_injective
    have h := lowerSet_posetSupIrred_iff.mp
      (posetSupIrred_iff_supIrred.mpr (LowerSet.supIrred_Iic a))
    exact LowerSet.Iic_inj.mp h.choose_spec
  right_inv I := by
    apply Subtype.ext
    exact (lowerSet_posetSupIrred_iff.mp I.2).choose_spec
  map_rel_iff' {a b} := by simp

@[simp]
lemma coe_posetSupIrredLowerSetEquiv_apply {P : Type*} [PartialOrder P] [Finite P] (a : P) :
    (posetSupIrredLowerSetEquiv P a : LowerSet P) = LowerSet.Iic a := rfl

lemma posetSupIrredLowerSetEquiv_symm_Iic {P : Type*} [PartialOrder P] [Finite P] (a : P) :
    (posetSupIrredLowerSetEquiv P).symm (posetSupIrredLowerSetEquiv P a) = a :=
  (posetSupIrredLowerSetEquiv P).left_inv a

/-- Order isomorphism between `{x : L // PosetSupIrred x}` and `{x : L // SupIrred x}` in any
finite bounded-below semilattice. -/
def posetSupIrredOrderIsoSupIrred (L : Type*) [SemilatticeSup L] [OrderBot L] [Finite L] :
    {x : L // PosetSupIrred x} ≃o {x : L // SupIrred x} where
  toFun x := ⟨x.1, posetSupIrred_iff_supIrred.mp x.2⟩
  invFun x := ⟨x.1, posetSupIrred_iff_supIrred.mpr x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Lift an order isomorphism `e : α ≃o β` to an order isomorphism `LowerSet α ≃o LowerSet β`. -/
def lowerSetOrderIsoOfOrderIso {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β) :
    LowerSet α ≃o LowerSet β where
  toFun I := ⟨e.symm ⁻¹' (I : Set α), fun _ _ hba hax ↦ I.lower (e.symm.monotone hba) hax⟩
  invFun J := ⟨e ⁻¹' (J : Set β), fun _ _ hba hax ↦ J.lower (e.monotone hba) hax⟩
  left_inv I := by ext x; change e.symm (e x) ∈ I ↔ x ∈ I; simp
  right_inv J := by ext y; change e (e.symm y) ∈ J ↔ y ∈ J; simp
  map_rel_iff' {I J} := by
    refine ⟨fun h x hx ↦ ?_, fun h y hy ↦ h hy⟩
    have hx' : e x ∈ e.symm ⁻¹' (J : Set α) := h (by change e.symm (e x) ∈ I; simpa using hx)
    change e.symm (e x) ∈ J at hx'
    simpa using hx'

/-- Birkhoff duality part 2 in terms of `PosetSupIrred`: every finite bounded-below distributive
lattice `L` is order-isomorphic to `LowerSet {x : L // PosetSupIrred x}`. -/
noncomputable def birkhoffOrderIsoLowerSetPosetSupIrred (L : Type*) [DistribLattice L] [OrderBot L]
    [Finite L] : L ≃o LowerSet {x : L // PosetSupIrred x} :=
  (OrderIso.lowerSetSupIrredOfFinite L).trans
    (lowerSetOrderIsoOfOrderIso (posetSupIrredOrderIsoSupIrred L).symm)

@[simp]
lemma mem_birkhoffOrderIsoLowerSetPosetSupIrred_iff {L : Type*} [DistribLattice L] [OrderBot L]
    [Finite L] (x : L) (j : {y : L // PosetSupIrred y}) :
    j ∈ birkhoffOrderIsoLowerSetPosetSupIrred L x ↔ j.1 ≤ x := by
  change (⟨j.1, posetSupIrred_iff_supIrred.mp j.2⟩ : {y : L // SupIrred y}) ∈
    (OrderIso.lowerSetSupIrredOfFinite L x) ↔ j.1 ≤ x
  exact OrderIso.mem_lowerSetSupIrredOfFinite_iff L x _

lemma birkhoffOrderIsoLowerSetPosetSupIrred_symm_le_iff {L : Type*} [DistribLattice L] [OrderBot L]
    [Finite L] (I : LowerSet {y : L // PosetSupIrred y}) (a : L) :
    (birkhoffOrderIsoLowerSetPosetSupIrred L).symm I ≤ a ↔ ∀ j ∈ I, j.1 ≤ a := by
  rw [OrderIso.symm_apply_le]
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · exact (mem_birkhoffOrderIsoLowerSetPosetSupIrred_iff a j).mp (h hj)
  · exact (mem_birkhoffOrderIsoLowerSetPosetSupIrred_iff a j).mpr (h j hj)

end BirkhoffDuality

/-! ### 2. Admissible Sets and `DA`-Ideals (`DAIdeal`) -/

section BrunsLakser

/-- A subset `S ⊆ P` of a meet-semilattice `P` is *admissible* (in the sense of Bruns and Lakser)
if `S` has a least upper bound `u` in `P` and for every `x : P`, `x ⊓ u` is a least upper bound of
`{x ⊓ s | s ∈ S}` (i.e. `(x ⊓ ·) '' S`). -/
def IsAdmissible {P : Type*} [SemilatticeInf P] (S : Set P) : Prop :=
  ∃ u : P, IsLUB S u ∧ ∀ x : P, IsLUB ((fun s ↦ x ⊓ s) '' S) (x ⊓ u)

lemma isAdmissible_def {P : Type*} [SemilatticeInf P] (S : Set P) :
    IsAdmissible S = ∃ u : P, IsLUB S u ∧ ∀ x : P, IsLUB ((fun s ↦ x ⊓ s) '' S) (x ⊓ u) :=
  rfl

@[simp, grind =]
lemma isAdmissible_iff {P : Type*} [SemilatticeInf P] {S : Set P} :
    IsAdmissible S ↔ ∃ u : P, IsLUB S u ∧ ∀ x : P, IsLUB ((fun s ↦ x ⊓ s) '' S) (x ⊓ u) :=
  Iff.rfl

lemma isAdmissible_mono_inf {P : Type*} [SemilatticeInf P] {S : Set P} (hS : IsAdmissible S)
    (b : P) : IsAdmissible ((fun s ↦ s ⊓ b) '' S) := by
  obtain ⟨u, hu, hdist⟩ := hS
  refine ⟨u ⊓ b, ?_, fun x ↦ ?_⟩
  · simpa [inf_comm] using hdist b
  · have hstep : (fun t ↦ x ⊓ t) '' ((fun s ↦ s ⊓ b) '' S) = (fun s ↦ (x ⊓ b) ⊓ s) '' S := by
      ext y
      simp only [Set.mem_image, exists_exists_and_eq_and]
      constructor
      · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, by rw [inf_comm s b, inf_assoc]⟩
      · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, by rw [inf_comm s b, ← inf_assoc]⟩
    have h2 : x ⊓ (u ⊓ b) = (x ⊓ b) ⊓ u := by ac_rfl
    rw [hstep, h2]
    exact hdist (x ⊓ b)

lemma isAdmissible_singleton {P : Type*} [SemilatticeInf P] (a : P) :
    IsAdmissible ({a} : Set P) := by
  refine ⟨a, isLUB_singleton, fun x ↦ ?_⟩
  simpa only [Set.image_singleton] using isLUB_singleton

lemma isAdmissible_pair_of_le {P : Type*} [SemilatticeInf P] {a b : P} (hab : a ≤ b) :
    IsAdmissible ({a, b} : Set P) := by
  refine ⟨b, ?_, fun x ↦ ?_⟩
  · refine ⟨?_, fun u hu ↦ hu (Set.mem_insert_of_mem _ (Set.mem_singleton b))⟩
    rintro y (rfl | rfl) <;> [exact hab; exact le_rfl]
  · refine ⟨?_, fun u hu ↦ hu ⟨b, Set.mem_insert_of_mem _ (Set.mem_singleton b), rfl⟩⟩
    rintro y ⟨s, rfl | rfl, rfl⟩
    · exact inf_le_inf_left x hab
    · exact le_rfl

/-- In any meet-semilattice, if `IsLUB {y | y < w} w`, then `{y | y < w}` is admissible. -/
lemma isAdmissible_lt_of_isLUB {P : Type*} [SemilatticeInf P] {w : P}
    (hw : IsLUB {y : P | y < w} w) : IsAdmissible {y : P | y < w} := by
  refine ⟨w, hw, fun x ↦ ⟨?_, fun u hu ↦ ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact inf_le_inf_left x hy.le
  · by_cases hwx : w ≤ x
    · have hxw : x ⊓ w = w := inf_eq_right.mpr hwx
      rw [hxw]
      refine hw.2 fun y hy ↦ ?_
      refine hu ⟨y, hy, ?_⟩
      exact inf_eq_right.mpr (hy.le.trans hwx)
    · have hxw_lt : x ⊓ w < w := lt_of_le_of_ne inf_le_right fun h ↦ hwx (h ▸ inf_le_left)
      have hself : x ⊓ (x ⊓ w) = x ⊓ w := by rw [← inf_assoc, inf_idem]
      exact hself ▸ hu ⟨x ⊓ w, hxw_lt, rfl⟩

/-- A subset `I ⊆ P` of a meet-semilattice `P` is a **DA-ideal** (distributive-admissible ideal)
if `I` is a lower set and is closed under existing joins (`IsLUB`) of admissible subsets `S ⊆ I`. -/
def IsDAIdeal {P : Type*} [SemilatticeInf P] (I : Set P) : Prop :=
  IsLowerSet I ∧ ∀ ⦃S : Set P⦄ ⦃u : P⦄, S ⊆ I → IsAdmissible S → IsLUB S u → u ∈ I

lemma isDAIdeal_def {P : Type*} [SemilatticeInf P] (I : Set P) :
    IsDAIdeal I =
      (IsLowerSet I ∧ ∀ ⦃S : Set P⦄ ⦃u : P⦄, S ⊆ I → IsAdmissible S → IsLUB S u → u ∈ I) :=
  rfl

@[simp, grind =]
lemma isDAIdeal_iff {P : Type*} [SemilatticeInf P] {I : Set P} :
    IsDAIdeal I ↔
      IsLowerSet I ∧ ∀ ⦃S : Set P⦄ ⦃u : P⦄, S ⊆ I → IsAdmissible S → IsLUB S u → u ∈ I :=
  Iff.rfl

lemma isDAIdeal_univ (P : Type*) [SemilatticeInf P] : IsDAIdeal (Set.univ : Set P) :=
  ⟨fun _ _ _ _ ↦ Set.mem_univ _, fun _ _ _ _ _ ↦ Set.mem_univ _⟩

lemma isDAIdeal_sInter {P : Type*} [SemilatticeInf P] {𝒮 : Set (Set P)}
    (h𝒮 : ∀ I ∈ 𝒮, IsDAIdeal I) : IsDAIdeal (⋂₀ 𝒮) := by
  refine ⟨isLowerSet_sInter fun I hI ↦ (h𝒮 I hI).1, fun S u hS hAdm hu I hI ↦ ?_⟩
  exact (h𝒮 I hI).2 (hS.trans (Set.sInter_subset_of_mem hI)) hAdm hu

lemma IsDAIdeal.inter {P : Type*} [SemilatticeInf P] {I J : Set P}
    (hI : IsDAIdeal I) (hJ : IsDAIdeal J) : IsDAIdeal (I ∩ J) :=
  ⟨hI.1.inter hJ.1, fun _ _ hS hAdm hu ↦
    ⟨hI.2 (hS.trans Set.inter_subset_left) hAdm hu,
     hJ.2 (hS.trans Set.inter_subset_right) hAdm hu⟩⟩

/-- Key residuation lemma: if `I` is a `DA`-ideal and `b : P`, then `{x | x ⊓ b ∈ I}` is also
a `DA`-ideal. This yields the Heyting/Frame distributivity axiom for `DAIdeal P`. -/
lemma IsDAIdeal.residual {P : Type*} [SemilatticeInf P] {I : Set P} (hI : IsDAIdeal I) (b : P) :
    IsDAIdeal {x : P | x ⊓ b ∈ I} := by
  refine ⟨fun _ _ hyx hx ↦ hI.1 (inf_le_inf_right b hyx) hx, fun S u hS hAdm hu ↦ ?_⟩
  have himg_adm : IsAdmissible ((fun s ↦ b ⊓ s) '' S) := by
    have heq : (fun s ↦ b ⊓ s) '' S = (fun s ↦ s ⊓ b) '' S := by
      ext z; simp [inf_comm]
    rw [heq]
    exact isAdmissible_mono_inf hAdm b
  obtain ⟨v, hv, hdist⟩ := hAdm
  have huv : u = v := hu.unique hv
  subst huv
  have himg_sub : (fun s ↦ b ⊓ s) '' S ⊆ I := by
    rintro _ ⟨s, hs, rfl⟩
    have hs' : s ⊓ b ∈ I := hS hs
    change b ⊓ s ∈ I
    rwa [inf_comm]
  have hmem : b ⊓ u ∈ I := hI.2 himg_sub himg_adm (hdist b)
  change u ⊓ b ∈ I
  rwa [inf_comm]

/-- A **DA-ideal** (`DAIdeal P`) of a meet-semilattice `P`: the Bruns–Lakser / MacNeille
completion `BL(P)`. -/
structure DAIdeal (P : Type*) [SemilatticeInf P] where
  /-- Underlying subset of `P`. -/
  carrier : Set P
  /-- Proof that `carrier` is a `DA`-ideal. -/
  isDAIdeal' : IsDAIdeal carrier

namespace DAIdeal

section FrameStructure

variable {P : Type*} [SemilatticeInf P]

/-- `SetLike` membership structure on `DAIdeal P` as subsets of `P`. -/
instance instSetLike : SetLike (DAIdeal P) P where
  coe I := I.carrier
  coe_injective I J h := by cases I; cases J; congr

@[ext]
lemma ext {I J : DAIdeal P} (h : ∀ a, a ∈ I ↔ a ∈ J) : I = J := SetLike.ext h

lemma isDAIdeal (I : DAIdeal P) : IsDAIdeal (I : Set P) := I.isDAIdeal'

lemma lower (I : DAIdeal P) {a b : P} (hab : a ≤ b) (hb : b ∈ I) : a ∈ I := I.isDAIdeal.1 hab hb

lemma mem_of_isAdmissible (I : DAIdeal P) {S : Set P} {u : P} (hS : S ⊆ (I : Set P))
    (hAdm : IsAdmissible S) (hu : IsLUB S u) : u ∈ I :=
  I.isDAIdeal.2 hS hAdm hu

/-- The `DA`-ideal generated by an arbitrary subset `S ⊆ P` (the intersection of all `DA`-ideals
containing `S`). -/
def closure (S : Set P) : DAIdeal P where
  carrier := ⋂₀ {I : Set P | IsDAIdeal I ∧ S ⊆ I}
  isDAIdeal' := isDAIdeal_sInter fun _ h ↦ h.1

lemma closure_def (S : Set P) :
    (closure S : Set P) = ⋂₀ {I : Set P | IsDAIdeal I ∧ S ⊆ I} := rfl

lemma subset_closure (S : Set P) : S ⊆ (closure S : Set P) := fun _ hx _ h ↦ h.2 hx

/-- Inclusion partial order on `DAIdeal P`. -/
instance instPartialOrder : PartialOrder (DAIdeal P) :=
  PartialOrder.lift (fun I : DAIdeal P ↦ (I : Set P)) SetLike.coe_injective

lemma le_iff {I J : DAIdeal P} : I ≤ J ↔ (I : Set P) ⊆ (J : Set P) := Iff.rfl

lemma closure_le_iff {S : Set P} {I : DAIdeal P} : closure S ≤ I ↔ S ⊆ (I : Set P) :=
  ⟨fun h ↦ (subset_closure S).trans h,
   fun hS _ hx ↦ hx (I : Set P) ⟨I.isDAIdeal, hS⟩⟩

lemma closure_mono {S T : Set P} (hST : S ⊆ T) : closure S ≤ closure T :=
  closure_le_iff.mpr (hST.trans (subset_closure T))

lemma closure_coe (I : DAIdeal P) : closure (I : Set P) = I :=
  SetLike.coe_injective (le_antisymm (closure_le_iff.mpr le_rfl) (subset_closure (I : Set P)))

/-- Complete lattice structure on `DAIdeal P` with intersections as meets and generated `DA`-ideals
as joins. -/
instance instCompleteLattice : CompleteLattice (DAIdeal P) where
  __ := instPartialOrder
  sup I J := closure ((I : Set P) ∪ (J : Set P))
  le_sup_left _ _ _ hx := subset_closure _ (Or.inl hx)
  le_sup_right _ _ _ hx := subset_closure _ (Or.inr hx)
  sup_le _ _ _ hIK hJK := closure_le_iff.mpr (Set.union_subset hIK hJK)
  inf I J := ⟨(I : Set P) ∩ (J : Set P), I.isDAIdeal.inter J.isDAIdeal⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ hKI hKJ := Set.subset_inter hKI hKJ
  sSup 𝒮 := closure (⋃ I ∈ 𝒮, (I : Set P))
  isLUB_sSup 𝒮 :=
    ⟨fun _ hI _ hx ↦ subset_closure _ (Set.mem_biUnion hI hx),
     fun _ hU ↦ closure_le_iff.mpr (Set.iUnion₂_subset fun I hI ↦ hU hI)⟩
  sInf 𝒮 :=
    ⟨⋂ I ∈ 𝒮, (I : Set P), by
      have h : (⋂ I ∈ 𝒮, (I : Set P)) = ⋂₀ ((fun I : DAIdeal P ↦ (I : Set P)) '' 𝒮) := by
        ext x; simp
      rw [h]
      exact isDAIdeal_sInter (by rintro _ ⟨I, _, rfl⟩; exact I.isDAIdeal)⟩
  isGLB_sInf 𝒮 :=
    ⟨fun I hI _ hx ↦ (Set.mem_iInter₂.mp hx) I hI,
     fun _ hL _ hx ↦ Set.mem_iInter₂.mpr fun I hI ↦ hL hI hx⟩
  top := ⟨Set.univ, isDAIdeal_univ P⟩
  le_top _ _ _ := Set.mem_univ _
  bot := closure ∅
  bot_le _ := closure_le_iff.mpr (Set.empty_subset _)

@[simp]
lemma mem_inf {I J : DAIdeal P} {x : P} : x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl

@[simp]
lemma mem_top (x : P) : x ∈ (⊤ : DAIdeal P) := Set.mem_univ x

lemma sup_eq_closure_union (I J : DAIdeal P) :
    I ⊔ J = closure ((I : Set P) ∪ (J : Set P)) := rfl

lemma sSup_eq_closure_biUnion (𝒮 : Set (DAIdeal P)) :
    sSup 𝒮 = closure (⋃ I ∈ 𝒮, (I : Set P)) := rfl

lemma coe_sInf (𝒮 : Set (DAIdeal P)) : ((sInf 𝒮 : DAIdeal P) : Set P) = ⋂ I ∈ 𝒮, (I : Set P) :=
  rfl

lemma bot_eq_closure_empty : (⊥ : DAIdeal P) = closure ∅ := rfl

private lemma isDAIdeal_forall_inf_mem (I J : DAIdeal P) :
    IsDAIdeal {b : P | ∀ a ∈ I, a ⊓ b ∈ J} := by
  have heq : {b : P | ∀ a ∈ I, a ⊓ b ∈ J} =
      ⋂₀ ((fun a : P ↦ {b : P | b ⊓ a ∈ J}) '' (I : Set P)) := by
    ext b; simp [inf_comm]
  rw [heq]
  refine isDAIdeal_sInter ?_
  rintro _ ⟨a, _, rfl⟩
  exact J.isDAIdeal.residual a

/-- `DAIdeal P` is a frame (in particular, a complete Heyting algebra and distributive lattice). -/
noncomputable instance instFrame : Order.Frame (DAIdeal P) :=
  Order.Frame.ofMinimalAxioms {
    inf_sSup_le_iSup_inf := fun I 𝒮 ↦ by
      let U : DAIdeal P := ⨆ J ∈ 𝒮, I ⊓ J
      have hsub : (⋃ J ∈ 𝒮, (J : Set P)) ⊆ {b : P | ∀ a ∈ I, a ⊓ b ∈ U} := by
        intro b hb
        rw [Set.mem_iUnion₂] at hb
        obtain ⟨J, hJ, hbJ⟩ := hb
        intro a ha
        have hab : a ⊓ b ∈ I ⊓ J := mem_inf.mpr ⟨I.lower inf_le_left ha, J.lower inf_le_right hbJ⟩
        exact (le_biSup (fun K ↦ I ⊓ K) hJ) hab
      let R : DAIdeal P := ⟨{b : P | ∀ a ∈ I, a ⊓ b ∈ U}, isDAIdeal_forall_inf_mem I U⟩
      have hcle : sSup 𝒮 ≤ R := closure_le_iff.mpr hsub
      intro x ⟨hxI, hxS⟩
      have hxR : ∀ a ∈ I, a ⊓ x ∈ U := hcle hxS
      have hxx : x ⊓ x ∈ U := hxR x hxI
      rwa [inf_idem] at hxx }

lemma inf_closure_le_closure_inter (I : DAIdeal P) {T : Set P} (hT : IsLowerSet T) :
    I ⊓ closure T ≤ closure ((I : Set P) ∩ T) := by
  let K : DAIdeal P := closure ((I : Set P) ∩ T)
  let R : DAIdeal P := ⟨{b : P | ∀ a ∈ I, a ⊓ b ∈ K}, isDAIdeal_forall_inf_mem I K⟩
  have hTR : T ⊆ (R : Set P) := fun b hb a ha ↦ by
    apply subset_closure ((I : Set P) ∩ T)
    exact ⟨I.lower inf_le_left ha, hT inf_le_right hb⟩
  have hclos : closure T ≤ R := closure_le_iff.mpr hTR
  intro x hx
  have hxI : x ∈ I := (mem_inf.mp hx).1
  have hxT : x ∈ closure T := (mem_inf.mp hx).2
  have hxR : ∀ a ∈ I, a ⊓ x ∈ K := hclos hxT
  have hxx : x ⊓ x ∈ K := hxR x hxI
  rwa [inf_idem] at hxx

lemma inf_closure_eq_closure_inter (I : DAIdeal P) {T : Set P} (hT : IsLowerSet T) :
    I ⊓ closure T = closure ((I : Set P) ∩ T) :=
  le_antisymm (inf_closure_le_closure_inter I hT)
    (le_inf ((closure_mono Set.inter_subset_left).trans_eq (closure_coe I))
      (closure_mono Set.inter_subset_right))

end FrameStructure

/-! ### 3. Canonical Embedding `blEmbed` and Universal Property (Theorem 3.1) -/

section UniversalProperty

/-- The canonical embedding `bl : P → DAIdeal P` sending `p` to its principal downset `Set.Iic p`.
-/
def blEmbed (P : Type*) [SemilatticeInf P] (p : P) : DAIdeal P where
  carrier := Set.Iic p
  isDAIdeal' := ⟨fun _ _ hyx hx ↦ hyx.trans hx, fun _ _ hS _ hu ↦ hu.2 hS⟩

/-- `blEmbed` injective on any meet-semilattice `P`. -/
theorem blEmbed_injective (P : Type*) [SemilatticeInf P] : Function.Injective (blEmbed P) :=
  fun _ _ h ↦ le_antisymm (SetLike.ext_iff.mp h _ |>.mp le_rfl)
    (SetLike.ext_iff.mp h _ |>.mpr le_rfl)

variable {P : Type*} [SemilatticeInf P]

lemma mem_blEmbed_iff {p x : P} : x ∈ blEmbed P p ↔ x ≤ p := Iff.rfl

@[simp]
lemma blEmbed_le_iff {p q : P} : blEmbed P p ≤ blEmbed P q ↔ p ≤ q :=
  ⟨fun h ↦ h le_rfl, fun h _ hx ↦ hx.trans h⟩

lemma blEmbed_le_ideal_iff {p : P} {I : DAIdeal P} : blEmbed P p ≤ I ↔ p ∈ I :=
  ⟨fun h ↦ h (le_refl p), fun hp _ hx ↦ I.lower hx hp⟩

/-- `blEmbed` preserves binary meets. -/
@[simp]
theorem blEmbed_inf (a b : P) : blEmbed P (a ⊓ b) = blEmbed P a ⊓ blEmbed P b := by
  ext x
  simp [mem_blEmbed_iff]

/-- `blEmbed` preserves arbitrary existing meets when they exist. -/
theorem blEmbed_isGLB {S : Set P} {u : P} (hu : IsGLB S u) :
    IsGLB (blEmbed P '' S) (blEmbed P u) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact blEmbed_le_iff.mpr (hu.1 hs)
  · intro I hI x hx
    exact hu.2 fun s hs ↦ (hI ⟨s, hs, rfl⟩) hx

/-- `blEmbed` preserves joins (`IsLUB`) of admissible sets. -/
theorem blEmbed_isLUB_of_isAdmissible {S : Set P} {u : P} (hS : IsAdmissible S) (hu : IsLUB S u) :
    IsLUB (blEmbed P '' S) (blEmbed P u) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact blEmbed_le_iff.mpr (hu.1 hs)
  · intro I hI
    rw [blEmbed_le_ideal_iff]
    refine I.mem_of_isAdmissible (S := S) (fun s hs ↦ ?_) hS hu
    exact blEmbed_le_ideal_iff.mp (hI ⟨s, hs, rfl⟩)

/-- Equivalently, `blEmbed u = ⨆ s ∈ S, blEmbed s` whenever `S` is admissible with `IsLUB S u`. -/
theorem blEmbed_eq_iSup_of_isAdmissible {S : Set P} {u : P}
    (hS : IsAdmissible S) (hu : IsLUB S u) :
    blEmbed P u = ⨆ s ∈ S, blEmbed P s := by
  have h1 := blEmbed_isLUB_of_isAdmissible hS hu
  have h2 : IsLUB (blEmbed P '' S) (⨆ s ∈ S, blEmbed P s) := by
    have heq : ⨆ s ∈ S, blEmbed P s = sSup (blEmbed P '' S) := by
      simp [sSup_image]
    rw [heq]
    exact isLUB_sSup (blEmbed P '' S)
  exact h1.unique h2

/-- Every `DA`-ideal `I` is the supremum in `DAIdeal P` of the principal `DA`-ideals `blEmbed P a`
for `a ∈ I`. -/
theorem sSup_blEmbed_eq (I : DAIdeal P) : ⨆ a ∈ I, blEmbed P a = I := by
  refine le_antisymm (iSup₂_le fun a ha ↦ blEmbed_le_ideal_iff.mpr ha) ?_
  intro a ha
  exact (le_biSup (fun x ↦ blEmbed P x) ha) (le_refl a)

/-- Helper showing that `{x : P | f x ≤ d}` is a `DA`-ideal whenever `f : P → D` preserves
binary meets and joins of admissible subsets into a frame `D`. -/
private lemma isDAIdeal_preimage_le_frame {D : Type*} [Order.Frame D] (f : P → D)
    (hinf : ∀ a b : P, f (a ⊓ b) = f a ⊓ f b)
    (hadm : ∀ ⦃S : Set P⦄ ⦃u : P⦄, IsAdmissible S → IsLUB S u → f u = ⨆ s ∈ S, f s)
    (d : D) : IsDAIdeal {x : P | f x ≤ d} := by
  refine ⟨fun a b hba ha ↦ le_trans ?_ ha, fun S u hS hAdm hu ↦ ?_⟩
  · have hba_inf : b ⊓ a = b := inf_eq_left.mpr hba
    rw [← hba_inf, hinf]
    exact inf_le_right
  · change f u ≤ d
    rw [hadm hAdm hu]
    exact iSup₂_le fun s hs ↦ hS hs

/-- Universal property of `DAIdeal P` for frames: any map `f : P → D` into a frame `D` preserving
binary meets, top (`⨆ x, f x = ⊤`), and admissible joins factors uniquely through
`blEmbed P : P → DAIdeal P` via a `FrameHom (DAIdeal P) D`. -/
noncomputable def liftFrameHom {D : Type*} [Order.Frame D] (f : P → D)
    (hinf : ∀ a b : P, f (a ⊓ b) = f a ⊓ f b)
    (htop : ⨆ x : P, f x = ⊤)
    (hadm : ∀ ⦃S : Set P⦄ ⦃u : P⦄, IsAdmissible S → IsLUB S u → f u = ⨆ s ∈ S, f s) :
    FrameHom (DAIdeal P) D where
  toFun I := ⨆ a ∈ I, f a
  map_inf' I J := by
    refine le_antisymm (le_inf (iSup₂_mono' fun a ha ↦ ⟨a, ha.1, le_rfl⟩)
      (iSup₂_mono' fun b hb ↦ ⟨b, hb.2, le_rfl⟩)) ?_
    rw [inf_iSup₂_eq]
    refine iSup₂_le fun a ha ↦ ?_
    rw [iSup₂_inf_eq]
    refine iSup₂_le fun b hb ↦ ?_
    have hab_mem : b ⊓ a ∈ I ⊓ J := mem_inf.mpr ⟨I.lower inf_le_left hb, J.lower inf_le_right ha⟩
    have hle := le_biSup (fun x ↦ f x) hab_mem
    rwa [hinf b a] at hle
  map_top' := by
    simp [mem_top, htop]
  map_sSup' 𝒮 := by
    rw [sSup_image]
    refine le_antisymm ?_ (iSup₂_le fun I hI ↦ ?_)
    · refine iSup₂_le fun a ha ↦ ?_
      change a ∈ closure (⋃ I ∈ 𝒮, (I : Set P)) at ha
      let Dset : Set P := {x : P | f x ≤ ⨆ I ∈ 𝒮, ⨆ x ∈ I, f x}
      have hD : IsDAIdeal Dset := isDAIdeal_preimage_le_frame f hinf hadm _
      have hsub : (⋃ I ∈ 𝒮, (I : Set P)) ⊆ Dset := by
        intro x hx
        rw [Set.mem_iUnion₂] at hx
        obtain ⟨I, hI, hxI⟩ := hx
        exact le_iSup₂_of_le I hI (le_biSup (fun z ↦ f z) hxI)
      have hcl : closure (⋃ I ∈ 𝒮, (I : Set P)) ≤ ⟨Dset, hD⟩ := closure_le_iff.mpr hsub
      exact hcl ha
    · exact iSup₂_le fun x hx ↦ le_biSup (fun z ↦ f z)
        ((le_sSup (α := DAIdeal P) hI) hx)

lemma liftFrameHom_def {D : Type*} [Order.Frame D] (f : P → D)
    (hinf : ∀ a b : P, f (a ⊓ b) = f a ⊓ f b)
    (htop : ⨆ x : P, f x = ⊤)
    (hadm : ∀ ⦃S : Set P⦄ ⦃u : P⦄, IsAdmissible S → IsLUB S u → f u = ⨆ s ∈ S, f s) :
    ⇑(liftFrameHom f hinf htop hadm) = fun I : DAIdeal P ↦ ⨆ a ∈ I, f a := rfl

lemma liftFrameHom_apply {D : Type*} [Order.Frame D] (f : P → D)
    (hinf : ∀ a b : P, f (a ⊓ b) = f a ⊓ f b)
    (htop : ⨆ x : P, f x = ⊤)
    (hadm : ∀ ⦃S : Set P⦄ ⦃u : P⦄, IsAdmissible S → IsLUB S u → f u = ⨆ s ∈ S, f s)
    (I : DAIdeal P) :
    liftFrameHom f hinf htop hadm I = ⨆ a ∈ I, f a := rfl

/-- Factorization on `P`: `(liftFrameHom f ...) (blEmbed P p) = f p`. -/
@[simp]
theorem liftFrameHom_blEmbed {D : Type*} [Order.Frame D] (f : P → D)
    (hinf : ∀ a b : P, f (a ⊓ b) = f a ⊓ f b)
    (htop : ⨆ x : P, f x = ⊤)
    (hadm : ∀ ⦃S : Set P⦄ ⦃u : P⦄, IsAdmissible S → IsLUB S u → f u = ⨆ s ∈ S, f s)
    (p : P) :
    liftFrameHom f hinf htop hadm (blEmbed P p) = f p := by
  refine le_antisymm (iSup₂_le fun a ha ↦ ?_) (le_biSup (fun x ↦ f x) (le_refl p))
  have ha_inf : a ⊓ p = a := inf_eq_left.mpr ha
  rw [← ha_inf, hinf]
  exact inf_le_right

/-- Uniqueness of the `FrameHom` factoring `f` through `blEmbed P`. -/
theorem liftFrameHom_unique {D : Type*} [Order.Frame D] {f : P → D}
    {hinf : ∀ a b : P, f (a ⊓ b) = f a ⊓ f b}
    {htop : ⨆ x : P, f x = ⊤}
    {hadm : ∀ ⦃S : Set P⦄ ⦃u : P⦄, IsAdmissible S → IsLUB S u → f u = ⨆ s ∈ S, f s}
    {φ : FrameHom (DAIdeal P) D} (hφ : ∀ p : P, φ (blEmbed P p) = f p) :
    φ = liftFrameHom f hinf htop hadm := by
  ext I
  rw [liftFrameHom_apply]
  calc φ I = φ (⨆ a ∈ I, blEmbed P a) := by rw [sSup_blEmbed_eq (P := P) I]
    _ = ⨆ a ∈ I, φ (blEmbed P a) := by simp [map_iSup]
    _ = ⨆ a ∈ I, f a := by simp only [hφ]

end UniversalProperty

/-! ### 4. Finite Distributive Lattice Universal Property & Lemma 3.2 -/

section FiniteCharacterization

private lemma latticeHom_map_finset_sup {α β : Type*} [Lattice α] [OrderBot α]
    [Lattice β] [OrderBot β] (φ : LatticeHom α β) (hbot : φ ⊥ = ⊥) {ι : Type*}
    (s : Finset ι) (g : ι → α) :
    φ (s.sup g) = s.sup (fun i ↦ φ (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hbot
  | @insert a t _ ih => simp [Finset.sup_insert, map_sup, ih]

/-- Universal property of `DAIdeal P` as a `LatticeHom` on finite `P`: any map `f : P → D` from a
finite meet-semilattice `P` into a distributive lattice `D` preserving binary meets and admissible
joins factors uniquely through `blEmbed P` via a `LatticeHom` preserving `⊥`. -/
noncomputable def liftLatticeHom {P : Type*} [SemilatticeInf P] [Finite P]
    {D : Type*} [DistribLattice D] [OrderBot D] (f : P → D)
    (hinf : ∀ a b : P, f (a ⊓ b) = f a ⊓ f b)
    (hadm : ∀ ⦃S : Set P⦄ ⦃u : P⦄, IsAdmissible S → IsLUB S u →
      f u = S.toFinite.toFinset.sup f) :
    LatticeHom (DAIdeal P) D where
  toFun I := (I : Set P).toFinite.toFinset.sup f
  map_sup' I J := by
    let T := (I : Set P).toFinite.toFinset.sup f ⊔ (J : Set P).toFinite.toFinset.sup f
    have hD : IsDAIdeal {x : P | f x ≤ T} := by
      refine ⟨fun a b hba ha ↦ le_trans ?_ ha, fun S u hS hAdm hu ↦ ?_⟩
      · have hba_inf : b ⊓ a = b := inf_eq_left.mpr hba
        rw [← hba_inf, hinf]
        exact inf_le_right
      · change f u ≤ T
        rw [hadm hAdm hu]
        exact Finset.sup_le fun s hs ↦ hS ((Set.Finite.mem_toFinset _).mp hs)
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun a ha ↦ ?_
      have ha' : a ∈ closure ((I : Set P) ∪ (J : Set P)) := (Set.Finite.mem_toFinset _).mp ha
      have hsub : (I : Set P) ∪ (J : Set P) ⊆ {x : P | f x ≤ T} := by
        rintro x (hx | hx)
        · exact le_sup_of_le_left
            (Finset.le_sup (f := f) ((Set.Finite.mem_toFinset _).mpr hx))
        · exact le_sup_of_le_right
            (Finset.le_sup (f := f) ((Set.Finite.mem_toFinset _).mpr hx))
      exact (closure_le_iff (I := ⟨_, hD⟩)).mpr hsub ha'
    · refine sup_le ?_ ?_ <;> refine Finset.sup_le fun a ha ↦ ?_
      · refine Finset.le_sup (f := f) ((Set.Finite.mem_toFinset _).mpr ?_)
        exact le_sup_left (a := I) (b := J) ((Set.Finite.mem_toFinset _).mp ha)
      · refine Finset.le_sup (f := f) ((Set.Finite.mem_toFinset _).mpr ?_)
        exact le_sup_right (a := I) (b := J) ((Set.Finite.mem_toFinset _).mp ha)
  map_inf' I J := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun a ha ↦ ?_
      have ⟨haI, haJ⟩ := (Set.Finite.mem_toFinset _).mp ha
      exact le_inf (Finset.le_sup ((Set.Finite.mem_toFinset _).mpr haI))
        (Finset.le_sup ((Set.Finite.mem_toFinset _).mpr haJ))
    · rw [Finset.sup_inf_distrib_left]
      refine Finset.sup_le fun a ha ↦ ?_
      rw [Finset.sup_inf_distrib_right]
      refine Finset.sup_le fun b hb ↦ ?_
      have haJ := (Set.Finite.mem_toFinset _).mp ha
      have hbI := (Set.Finite.mem_toFinset _).mp hb
      have hab : b ⊓ a ∈ ((I ⊓ J : DAIdeal P) : Set P) :=
        mem_inf.mpr ⟨I.lower inf_le_left hbI, J.lower inf_le_right haJ⟩
      have hle := Finset.le_sup (f := f)
        ((Set.Finite.mem_toFinset ((I ⊓ J : DAIdeal P) : Set P).toFinite).mpr hab)
      rwa [hinf b a] at hle

lemma liftLatticeHom_apply {P : Type*} [SemilatticeInf P] [Finite P]
    {D : Type*} [DistribLattice D] [OrderBot D] (f : P → D)
    (hinf : ∀ a b : P, f (a ⊓ b) = f a ⊓ f b)
    (hadm : ∀ ⦃S : Set P⦄ ⦃u : P⦄, IsAdmissible S → IsLUB S u →
      f u = S.toFinite.toFinset.sup f)
    (I : DAIdeal P) :
    liftLatticeHom f hinf hadm I = (I : Set P).toFinite.toFinset.sup f := rfl

/-- Factorization on `P`: `(liftLatticeHom f ...) (blEmbed P p) = f p`. -/
@[simp]
theorem liftLatticeHom_blEmbed {P : Type*} [SemilatticeInf P] [Finite P]
    {D : Type*} [DistribLattice D] [OrderBot D] (f : P → D)
    (hinf : ∀ a b : P, f (a ⊓ b) = f a ⊓ f b)
    (hadm : ∀ ⦃S : Set P⦄ ⦃u : P⦄, IsAdmissible S → IsLUB S u →
      f u = S.toFinite.toFinset.sup f)
    (p : P) :
    liftLatticeHom f hinf hadm (blEmbed P p) = f p := by
  rw [liftLatticeHom_apply]
  refine le_antisymm (Finset.sup_le fun a ha ↦ ?_) ?_
  · have hap : a ≤ p := (Set.Finite.mem_toFinset _).mp ha
    have hinf_ap : a ⊓ p = a := inf_eq_left.mpr hap
    rw [← hinf_ap, hinf]
    exact inf_le_right
  · exact Finset.le_sup (f := f) ((Set.Finite.mem_toFinset _).mpr (le_refl p))

/-- `liftLatticeHom` maps the least `DA`-ideal `⊥` to `⊥`. -/
lemma liftLatticeHom_bot {P : Type*} [SemilatticeInf P] [Finite P]
    {D : Type*} [DistribLattice D] [OrderBot D] (f : P → D)
    (hinf : ∀ a b : P, f (a ⊓ b) = f a ⊓ f b)
    (hadm : ∀ ⦃S : Set P⦄ ⦃u : P⦄, IsAdmissible S → IsLUB S u →
      f u = S.toFinite.toFinset.sup f) :
    liftLatticeHom f hinf hadm ⊥ = ⊥ := by
  rw [liftLatticeHom_apply]
  refine eq_bot_iff.mpr (Finset.sup_le fun a ha ↦ ?_)
  have ha_bot : a ∈ (⊥ : DAIdeal P) := (Set.Finite.mem_toFinset _).mp ha
  let K : DAIdeal P := ⟨{x : P | f x = ⊥}, by
    refine ⟨fun x y hyx hx ↦ eq_bot_iff.mpr ?_, fun S u hS hAdm hu ↦ ?_⟩
    · have hyx_inf : y ⊓ x = y := inf_eq_left.mpr hyx
      rw [← hx, ← hyx_inf, hinf]
      exact inf_le_right
    · change f u = ⊥
      rw [hadm hAdm hu]
      exact eq_bot_iff.mpr (Finset.sup_le fun s hs ↦
        le_of_eq (hS ((Set.Finite.mem_toFinset _).mp hs)))⟩
  have hle : (⊥ : DAIdeal P) ≤ K := bot_le
  exact le_of_eq (hle ha_bot)

/-- Uniqueness of the `⊥`-preserving `LatticeHom` factoring `f` through `blEmbed P` on a finite
meet-semilattice `P`. -/
theorem liftLatticeHom_unique {P : Type*} [SemilatticeInf P] [Finite P]
    {D : Type*} [DistribLattice D] [OrderBot D] {f : P → D}
    {hinf : ∀ a b : P, f (a ⊓ b) = f a ⊓ f b}
    {hadm : ∀ ⦃S : Set P⦄ ⦃u : P⦄, IsAdmissible S → IsLUB S u →
      f u = S.toFinite.toFinset.sup f}
    {φ : LatticeHom (DAIdeal P) D} (hφ : ∀ p : P, φ (blEmbed P p) = f p)
    (hbot : φ ⊥ = ⊥) :
    φ = liftLatticeHom f hinf hadm := by
  ext I
  have hI_eq : I = (I : Set P).toFinite.toFinset.sup (blEmbed P) := by
    refine le_antisymm ?_
      (Finset.sup_le fun a ha ↦ blEmbed_le_ideal_iff.mpr ((Set.Finite.mem_toFinset _).mp ha))
    intro a ha
    have hle : blEmbed P a ≤ (I : Set P).toFinite.toFinset.sup (blEmbed P) :=
      Finset.le_sup (f := blEmbed P) ((Set.Finite.mem_toFinset _).mpr ha)
    exact blEmbed_le_ideal_iff.mp hle
  conv_lhs => rw [hI_eq]
  rw [latticeHom_map_finset_sup φ hbot, liftLatticeHom_apply]
  exact Finset.sup_congr rfl fun a _ ↦ hφ a

/-- For any finite poset `P`, sending `x : P` to `{j : {p : P // PosetSupIrred p} | j.1 ≤ x}`
gives an order embedding `P ↪o LowerSet {p : P // PosetSupIrred p}`. For join-irreducible `x`, this
is `LowerSet.Iic ⟨x, _⟩`; for composite `x`, this is the union (join) of its join-irreducible
basis. -/
def posetSupIrredEmbed (P : Type*) [PartialOrder P] [Finite P] :
    P ↪o LowerSet {p : P // PosetSupIrred p} where
  toFun x := ⟨{j | j.1 ≤ x}, fun a b (hba : b ≤ a) (hax : a.1 ≤ x) ↦
    show b.1 ≤ x from Subtype.mk_le_mk.mp hba |>.trans hax⟩
  inj' x y h := by
    have hmem := SetLike.ext_iff.mp h
    have hx : ∀ j : P, PosetSupIrred j → j ≤ x → j ≤ y :=
      fun j hj hjx ↦ (hmem ⟨j, hj⟩).mp hjx
    have hy : ∀ j : P, PosetSupIrred j → j ≤ y → j ≤ x :=
      fun j hj hjy ↦ (hmem ⟨j, hj⟩).mpr hjy
    exact le_antisymm (le_iff_forall_posetSupIrred.mpr hx) (le_iff_forall_posetSupIrred.mpr hy)
  map_rel_iff' {x y} := by
    refine ⟨fun h ↦ le_iff_forall_posetSupIrred.mpr fun j hj hjx ↦ @h ⟨j, hj⟩ hjx,
      fun h _ hax ↦ hax.trans h⟩

@[simp]
lemma mem_posetSupIrredEmbed_iff {P : Type*} [PartialOrder P] [Finite P] {x : P}
    {j : {p : P // PosetSupIrred p}} :
    j ∈ posetSupIrredEmbed P x ↔ j.1 ≤ x := Iff.rfl

/-- For join-irreducible `x`, `posetSupIrredEmbed P x` equals the principal downset `Iic ⟨x, hx⟩`.
-/
lemma posetSupIrredEmbed_of_posetSupIrred {P : Type*} [PartialOrder P] [Finite P] {x : P}
    (hx : PosetSupIrred x) :
    posetSupIrredEmbed P x = LowerSet.Iic ⟨x, hx⟩ := by
  apply SetLike.ext
  intro j
  simp only [mem_posetSupIrredEmbed_iff, LowerSet.mem_Iic_iff]
  rfl

/-- For any element `x` (in particular composite elements), `posetSupIrredEmbed P x` equals the
supremum (union) of `LowerSet.Iic j` over its join-irreducible basis `j ≤ x`. -/
theorem posetSupIrredEmbed_eq_iSup_Iic {P : Type*} [PartialOrder P] [Finite P] (x : P) :
    posetSupIrredEmbed P x =
      ⨆ j : {p : P // PosetSupIrred p}, ⨆ (_ : j.1 ≤ x), LowerSet.Iic j := by
  refine le_antisymm ?_ (iSup₂_le fun j hjx k hkj ↦ ?_)
  · intro j hjx
    have hle : LowerSet.Iic j ≤
        ⨆ k : {p : P // PosetSupIrred p}, ⨆ (_ : k.1 ≤ x), LowerSet.Iic k :=
      le_iSup₂_of_le j hjx le_rfl
    exact hle (LowerSet.mem_Iic_iff.mpr le_rfl)
  · have hk : k ≤ j := LowerSet.mem_Iic_iff.mp hkj
    exact (Subtype.mk_le_mk.mp hk).trans hjx

/-- `posetSupIrredEmbed` preserves binary meets in any finite meet-semilattice `P`. -/
@[simp]
lemma posetSupIrredEmbed_inf {P : Type*} [SemilatticeInf P] [Finite P] (a b : P) :
    posetSupIrredEmbed P (a ⊓ b) = posetSupIrredEmbed P a ⊓ posetSupIrredEmbed P b := by
  apply SetLike.ext
  intro j
  simp [le_inf_iff]

/-- If a `DA`-ideal `I` of a finite meet-semilattice contains every `PosetSupIrred` element below
`x`, then `x ∈ I`. -/
private lemma mem_of_forall_posetSupIrred_mem {P : Type*} [SemilatticeInf P] [Finite P]
    (I : DAIdeal P) {x : P} (h : ∀ j : P, PosetSupIrred j → j ≤ x → j ∈ I) : x ∈ I := by
  classical
  have := Fintype.ofFinite P
  induction x using WellFoundedLT.induction with
  | ind w ih =>
    by_cases hw : PosetSupIrred w
    · exact h w hw le_rfl
    · have hlub : IsLUB {y : P | y < w} w := by
        simpa [posetSupIrred_iff] using hw
      have hadm : IsAdmissible {y : P | y < w} := isAdmissible_lt_of_isLUB hlub
      have hsub : {y : P | y < w} ⊆ (I : Set P) := fun y hy ↦
        ih y hy fun j hj hjy ↦ h j hj (hjy.trans hy.le)
      exact I.mem_of_isAdmissible hsub hadm hlub

/-- For any finite meet-semilattice `P`, `DAIdeal P ≃o LowerSet {p : P // PosetSupIrred p}`. -/
noncomputable def daIdealOrderIsoLowerSetPosetSupIrred (P : Type*) [SemilatticeInf P] [Finite P] :
    DAIdeal P ≃o LowerSet {p : P // PosetSupIrred p} where
  toFun I := ⟨{j | j.1 ∈ I}, fun _ _ hba hax ↦ I.lower hba hax⟩
  invFun K :=
    ⟨{x : P | ∀ j : {p : P // PosetSupIrred p}, j.1 ≤ x → j ∈ K}, by
      refine ⟨fun a b hba ha j hjb ↦ ha j (hjb.trans hba), fun S u hS hAdm hu j hju ↦ ?_⟩
      obtain ⟨v, hv, hdist⟩ := hAdm
      have huv : u = v := hu.unique hv
      subst huv
      have hjlub : IsLUB ((fun s ↦ j.1 ⊓ s) '' S) j.1 := by
        have hju_inf : j.1 ⊓ u = j.1 := inf_eq_left.mpr hju
        simpa only [hju_inf] using hdist j.1
      have hjmem : j.1 ∈ (fun s ↦ j.1 ⊓ s) '' S := by
        by_contra hnot
        exact (posetSupIrred_iff_forall_not_isLUB.mp j.2) _ hnot hjlub
      obtain ⟨s, hs, hjs⟩ := hjmem
      have hle : j.1 ≤ s := inf_eq_left.mp hjs
      exact hS hs j hle⟩
  left_inv I := by
    ext x
    refine ⟨fun hx ↦ mem_of_forall_posetSupIrred_mem I fun j hj hjx ↦ hx ⟨j, hj⟩ hjx,
      fun hx j hjx ↦ I.lower hjx hx⟩
  right_inv K := by
    apply SetLike.ext
    intro j
    exact ⟨fun h ↦ h j le_rfl, fun hj k hkj ↦ K.lower hkj hj⟩
  map_rel_iff' {I J} := by
    refine ⟨fun h x hx ↦ mem_of_forall_posetSupIrred_mem J fun j hj hjx ↦ ?_,
      fun h j hj ↦ h hj⟩
    exact @h ⟨j, hj⟩ (I.lower hjx hx)

@[simp]
lemma mem_daIdealOrderIsoLowerSetPosetSupIrred_iff {P : Type*} [SemilatticeInf P] [Finite P]
    {I : DAIdeal P} {j : {p : P // PosetSupIrred p}} :
    j ∈ daIdealOrderIsoLowerSetPosetSupIrred P I ↔ j.1 ∈ I := Iff.rfl

@[simp]
lemma daIdealOrderIsoLowerSetPosetSupIrred_blEmbed {P : Type*} [SemilatticeInf P] [Finite P]
    (p : P) :
    daIdealOrderIsoLowerSetPosetSupIrred P (blEmbed P p) = posetSupIrredEmbed P p := by
  apply SetLike.ext
  intro j
  simp only [mem_daIdealOrderIsoLowerSetPosetSupIrred_iff, mem_posetSupIrredEmbed_iff,
    mem_blEmbed_iff]

lemma mem_daIdealOrderIsoLowerSetPosetSupIrred_symm_iff {P : Type*} [SemilatticeInf P] [Finite P]
    {K : LowerSet {p : P // PosetSupIrred p}} {x : P} :
    x ∈ (daIdealOrderIsoLowerSetPosetSupIrred P).symm K ↔
      ∀ j : {p : P // PosetSupIrred p}, j.1 ≤ x → j ∈ K := Iff.rfl

/-- **Idempotence of the Bruns–Lakser completion** on finite bounded distributive lattices:
when `L` is already a finite bounded-below distributive lattice, `DAIdeal L ≃o L`. -/
noncomputable def bl_finite_distrib_idempotent (L : Type*) [DistribLattice L] [OrderBot L]
    [Finite L] : DAIdeal L ≃o L :=
  (daIdealOrderIsoLowerSetPosetSupIrred L).trans
    (birkhoffOrderIsoLowerSetPosetSupIrred L).symm

@[simp]
lemma bl_finite_distrib_idempotent_blEmbed {L : Type*} [DistribLattice L] [OrderBot L]
    [Finite L] (x : L) :
    bl_finite_distrib_idempotent L (blEmbed L x) = x := by
  apply (birkhoffOrderIsoLowerSetPosetSupIrred L).injective
  ext j
  simp [bl_finite_distrib_idempotent]

end FiniteCharacterization

end DAIdeal

/-! ### 5. Verification of Figure 1 on `S₇` -/

section Figure1S7

private def posetSupIrredBool {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableRel (· ≤ · : P → P → Prop)] [DecidableRel (· < · : P → P → Prop)] (x : P) : Bool :=
  decide (∃ w : P, (∀ y : P, y < x → y ≤ w) ∧ ¬ x ≤ w)

private lemma posetSupIrred_iff_bool {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableRel (· ≤ · : P → P → Prop)] [DecidableRel (· < · : P → P → Prop)] (x : P) :
    PosetSupIrred x ↔ posetSupIrredBool x = true := by
  simp only [posetSupIrred_iff, IsLUB, IsLeast, upperBounds, lowerBounds,
    Set.mem_ofPred_eq, posetSupIrredBool, decide_eq_true_eq]
  constructor
  · intro h
    by_contra! hall
    exact h ⟨fun _ hy ↦ hy.le, fun w hw ↦ hall w hw⟩
  · rintro ⟨w, hw, hnw⟩ hlub
    exact hnw (hlub.2 hw)

/-- The poset `J(S₇)` of join-irreducible elements of `S₇` has cardinality `4`
(`{b}`, `{c}`, `{a, b}`, `{a, c}`). -/
theorem card_posetSupIrred_s7 :
    Nat.card {p : CompleteEventSet s7DSC.toPreDSC // PosetSupIrred p} = 4 := by
  have heq : Nat.card {p : CompleteEventSet s7DSC.toPreDSC // PosetSupIrred p} =
      Fintype.card {p : CompleteEventSet s7DSC.toPreDSC // posetSupIrredBool p = true} := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun p ↦ posetSupIrred_iff_bool p)
  rw [heq]
  decide

private def isLowerSetPosetSupIrredFinset {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] [DecidableRel (· < · : P → P → Prop)]
    (S : Finset P) : Bool :=
  decide ((∀ p ∈ S, posetSupIrredBool p = true) ∧
    (∀ x ∈ S, ∀ y : P, posetSupIrredBool y = true → y ≤ x → y ∈ S))

/-- The downsets `O(J(S₇))` of join-irreducible elements of `S₇` have cardinality `9`. -/
theorem card_lowerSet_posetSupIrred_s7 :
    Nat.card (LowerSet {p : CompleteEventSet s7DSC.toPreDSC // PosetSupIrred p}) = 9 := by
  classical
  let equivSubset :
      LowerSet {p : CompleteEventSet s7DSC.toPreDSC // PosetSupIrred p} ≃
        {S : Finset (CompleteEventSet s7DSC.toPreDSC) //
          isLowerSetPosetSupIrredFinset S = true} :=
    { toFun := fun I ↦
        ⟨Finset.univ.filter fun p ↦ ∃ hp : PosetSupIrred p, (⟨p, hp⟩ : _) ∈ I, by
          simp only [isLowerSetPosetSupIrredFinset, decide_eq_true_eq, Finset.mem_filter,
            Finset.mem_univ, true_and]
          refine ⟨fun p ⟨hp, _⟩ ↦ (posetSupIrred_iff_bool p).mp hp,
            fun x ⟨_, hxI⟩ y hyb hyx ↦ ?_⟩
          have hy := (posetSupIrred_iff_bool y).mpr hyb
          exact ⟨hy, I.lower hyx hxI⟩⟩
      invFun := fun S ↦
        ⟨{j | j.1 ∈ S.1}, fun x y hxy hx ↦ by
          have hprop : (∀ p ∈ S.1, posetSupIrredBool p = true) ∧
              (∀ x ∈ S.1, ∀ y : CompleteEventSet s7DSC.toPreDSC,
                posetSupIrredBool y = true → y ≤ x → y ∈ S.1) := by
            simpa only [isLowerSetPosetSupIrredFinset, decide_eq_true_eq] using S.2
          exact hprop.2 x.1 hx y.1 ((posetSupIrred_iff_bool y.1).mp y.2) hxy⟩
      left_inv := fun I ↦ by
        ext j
        simp only [SetLike.mem_coe, LowerSet.mem_mk, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨j.2, h⟩⟩
      right_inv := fun S ↦ by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hprop : (∀ p ∈ S.1, posetSupIrredBool p = true) ∧
            (∀ x ∈ S.1, ∀ y : CompleteEventSet s7DSC.toPreDSC,
              posetSupIrredBool y = true → y ≤ x → y ∈ S.1) := by
          simpa only [isLowerSetPosetSupIrredFinset, decide_eq_true_eq] using S.2
        exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨(posetSupIrred_iff_bool x).mpr (hprop.1 x hx), hx⟩⟩ }
  rw [Nat.card_congr equivSubset, Nat.card_eq_fintype_card]
  decide

/-- The Bruns–Lakser completion `BL(S₇) = DAIdeal (CompleteEventSet s7DSC.toPreDSC)` has
cardinality `9`. -/
theorem card_daIdeal_s7 : Nat.card (DAIdeal (CompleteEventSet s7DSC.toPreDSC)) = 9 := by
  rw [Nat.card_congr (DAIdeal.daIdealOrderIsoLowerSetPosetSupIrred _).toEquiv]
  exact card_lowerSet_posetSupIrred_s7

end Figure1S7

/-! ### 6. Counterexamples on Admissible Subsets vs `DAIdeal` -/

section AdmissibleSubsetsCounterexamples

private def isAdmissibleFinsetBool {P : Type*} [SemilatticeInf P] [Fintype P]
    [DecidableRel (· ≤ · : P → P → Prop)] (S : Finset P) : Bool :=
  decide (∃ u : P, (∀ s ∈ S, s ≤ u) ∧ (∀ w : P, (∀ s ∈ S, s ≤ w) → u ≤ w) ∧
    ∀ x : P, (∀ s ∈ S, x ⊓ s ≤ x ⊓ u) ∧ (∀ w : P, (∀ s ∈ S, x ⊓ s ≤ w) → x ⊓ u ≤ w))

private lemma isAdmissible_coe_iff_bool {P : Type*} [SemilatticeInf P] [Fintype P]
    [DecidableRel (· ≤ · : P → P → Prop)] (S : Finset P) :
    IsAdmissible (S : Set P) ↔ isAdmissibleFinsetBool S = true := by
  simp only [isAdmissible_iff, isAdmissibleFinsetBool, IsLUB, IsLeast, upperBounds, lowerBounds,
    Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, decide_eq_true_eq]
  constructor
  · rintro ⟨u, ⟨hu1, hu2⟩, hdist⟩
    exact ⟨u, hu1, hu2, fun x ↦ ⟨(hdist x).1, (hdist x).2⟩⟩
  · rintro ⟨u, hu1, hu2, hdist⟩
    exact ⟨u, ⟨hu1, hu2⟩, fun x ↦ ⟨(hdist x).1, (hdist x).2⟩⟩

private lemma natCard_admissible_eq_filter_card {P : Type*} [SemilatticeInf P] [Fintype P]
    [DecidableRel (· ≤ · : P → P → Prop)] :
    Nat.card {S : Set P // IsAdmissible S} =
      (let _ : DecidableEq P := Classical.decEq P
       (Finset.univ.filter fun S : Finset P ↦ isAdmissibleFinsetBool S).card) := by
  classical
  let e : {S : Set P // IsAdmissible S} ≃
      {S : Finset P // S ∈ Finset.univ.filter fun T : Finset P ↦ isAdmissibleFinsetBool T} :=
    { toFun := fun S ↦
        ⟨S.1.toFinite.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hc : (S.1.toFinite.toFinset : Set P) = S.1 := by simp
          exact (isAdmissible_coe_iff_bool _).mp (hc.symm ▸ S.2)⟩⟩
      invFun := fun S ↦
        ⟨(S.1 : Set P), (isAdmissible_coe_iff_bool S.1).mpr (Finset.mem_filter.mp S.2).2⟩
      left_inv := fun S ↦ by ext x; simp
      right_inv := fun S ↦ by ext x; simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma isLUB_orderIso_image {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q)
    {S : Set P} {u : P} (hu : IsLUB S u) : IsLUB (e '' S) (e u) := by
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact e.monotone (hu.1 hs)
  · exact e.le_symm_apply.mp (hu.2 fun s hs ↦ e.le_symm_apply.mpr (hw ⟨s, hs, rfl⟩))

private def isAdmissibleOrderIso {P Q : Type*} [SemilatticeInf P] [SemilatticeInf Q]
    (e : P ≃o Q) : {S : Set P // IsAdmissible S} ≃o {T : Set Q // IsAdmissible T} where
  toFun S :=
    ⟨e '' S.1, by
      obtain ⟨u, hu, hdist⟩ := S.2
      refine ⟨e u, isLUB_orderIso_image e hu, fun y ↦ ?_⟩
      have himg : (fun t ↦ y ⊓ t) '' (e '' S.1) = e '' ((fun s ↦ e.symm y ⊓ s) '' S.1) := by
        ext z
        simp only [Set.mem_image, exists_exists_and_eq_and]
        constructor
        · rintro ⟨s, hs, rfl⟩
          exact ⟨s, hs, by rw [e.map_inf, e.apply_symm_apply]⟩
        · rintro ⟨s, hs, rfl⟩
          exact ⟨s, hs, by rw [e.map_inf, e.apply_symm_apply]⟩
      rw [himg]
      have hyu : y ⊓ e u = e (e.symm y ⊓ u) := by rw [e.map_inf, e.apply_symm_apply]
      rw [hyu]
      exact isLUB_orderIso_image e (hdist (e.symm y))⟩
  invFun T :=
    ⟨e.symm '' T.1, by
      obtain ⟨u, hu, hdist⟩ := T.2
      refine ⟨e.symm u, isLUB_orderIso_image e.symm hu, fun x ↦ ?_⟩
      have himg : (fun s ↦ x ⊓ s) '' (e.symm '' T.1) =
          e.symm '' ((fun t ↦ e x ⊓ t) '' T.1) := by
        ext z
        simp only [Set.mem_image, exists_exists_and_eq_and]
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨t, ht, by rw [e.symm.map_inf, e.symm_apply_apply]⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨t, ht, by rw [e.symm.map_inf, e.symm_apply_apply]⟩
      rw [himg]
      have hxu : x ⊓ e.symm u = e.symm (e x ⊓ u) := by rw [e.symm.map_inf, e.symm_apply_apply]
      rw [hxu]
      exact isLUB_orderIso_image e.symm (hdist (e x))⟩
  left_inv S := by ext x; simp
  right_inv T := by ext y; simp
  map_rel_iff' {S₁ S₂} := by
    refine ⟨fun h x hx ↦ ?_, fun h ↦ Set.image_mono h⟩
    obtain ⟨y, hy, hyx⟩ := h ⟨x, hx, rfl⟩
    exact e.injective hyx ▸ hy

/-- Every subset of `Bool × Bool` is admissible (`16` subsets in total), whereas
`DAIdeal (Bool × Bool)` has cardinality `4` (`≃o Bool × Bool`). Thus the poset of all admissible
subsets of a meet-semilattice is strictly larger than `DAIdeal P`. -/
theorem card_admissible_boolProd :
    Nat.card {S : Set (Bool × Bool) // IsAdmissible S} = 16 := by
  rw [natCard_admissible_eq_filter_card]
  have heq : (let _ : DecidableEq (Bool × Bool) := Classical.decEq _
      (Finset.univ.filter fun S : Finset (Bool × Bool) ↦ isAdmissibleFinsetBool S).card) =
      (Finset.univ.filter fun S : Finset (Bool × Bool) ↦ isAdmissibleFinsetBool S).card :=
    congrArg Finset.card (by congr 1)
  rw [heq]
  decide

/-- Every subset of `Bool × Bool` is admissible. -/
theorem all_subsets_admissible_boolProd (S : Set (Bool × Bool)) : IsAdmissible S := by
  classical
  have hS : S = (S.toFinite.toFinset : Set (Bool × Bool)) := by simp
  rw [hS, isAdmissible_coe_iff_bool]
  have hall : ∀ T : Finset (Bool × Bool), isAdmissibleFinsetBool T = true := by decide
  exact hall _

/-- In contrast, `DAIdeal (Bool × Bool)` has cardinality `4`. -/
theorem card_daIdeal_boolProd : Nat.card (DAIdeal (Bool × Bool)) = 4 := by
  rw [Nat.card_congr (DAIdeal.bl_finite_distrib_idempotent (Bool × Bool)).toEquiv,
    Nat.card_eq_fintype_card]
  decide

/- Fast concrete meet-semilattice model for the 7 elements of `S₇`, certified order-isomorphic to
`CompleteEventSet s7DSC.toPreDSC` so kernel `decide` evaluates `⊓` in `O(1)` rather than unfolding
the noncomputable `CompleteLattice` meet over `Finset.univ`. -/
private inductive S7Fast : Type
  | emp | b | c | bc | ab | ac | abc
  deriving DecidableEq

private def s7FastList : List S7Fast := [.emp, .b, .c, .bc, .ab, .ac, .abc]

private instance instFintypeS7Fast : Fintype S7Fast where
  elems := ⟨s7FastList, by decide⟩
  complete x := by cases x <;> decide

private def s7FastToCES : S7Fast → CompleteEventSet s7DSC.toPreDSC
  | .emp => ⟨∅, by decide⟩
  | .b => ⟨{.b}, by decide⟩
  | .c => ⟨{.c}, by decide⟩
  | .bc => ⟨{.b, .c}, by decide⟩
  | .ab => ⟨{.a, .b}, by decide⟩
  | .ac => ⟨{.a, .c}, by decide⟩
  | .abc => ⟨{.a, .b, .c}, by decide⟩

private def s7FastInf : S7Fast → S7Fast → S7Fast
  | .abc, y => y
  | x, .abc => x
  | .emp, _ => .emp
  | _, .emp => .emp
  | .b, .b => .b | .b, .bc => .b | .b, .ab => .b | .b, _ => .emp
  | .c, .c => .c | .c, .bc => .c | .c, .ac => .c | .c, _ => .emp
  | .bc, .b => .b | .bc, .c => .c | .bc, .bc => .bc
  | .bc, .ab => .b | .bc, .ac => .c
  | .ab, .b => .b | .ab, .bc => .b | .ab, .ab => .ab | .ab, _ => .emp
  | .ac, .c => .c | .ac, .bc => .c | .ac, .ac => .ac | .ac, _ => .emp

private instance instSemilatticeInfS7Fast : SemilatticeInf S7Fast where
  le x y := s7FastInf x y = x
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  inf := s7FastInf
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

private instance instDecidableLES7Fast : DecidableLE S7Fast :=
  fun x y ↦ inferInstanceAs (Decidable (s7FastInf x y = x))

private def s7FastInv (X : CompleteEventSet s7DSC.toPreDSC) : S7Fast :=
  if X.carrier = ∅ then .emp
  else if X.carrier = {.b} then .b
  else if X.carrier = {.c} then .c
  else if X.carrier = {.b, .c} then .bc
  else if X.carrier = {.a, .b} then .ab
  else if X.carrier = {.a, .c} then .ac
  else .abc

private lemma s7Fast_right_inv : Function.RightInverse s7FastInv s7FastToCES := by
  intro X
  have hall : ∀ Y : CompleteEventSet s7DSC.toPreDSC, s7FastToCES (s7FastInv Y) = Y := by decide
  exact hall X

private def s7FastOrderIso : S7Fast ≃o CompleteEventSet s7DSC.toPreDSC where
  toFun := s7FastToCES
  invFun := s7FastInv
  left_inv x := by cases x <;> decide
  right_inv := s7Fast_right_inv
  map_rel_iff' {x y} := by cases x <;> cases y <;> decide

private def isAdmissibleS7List (L : List S7Fast) : Bool :=
  s7FastList.any fun u ↦
    L.all (fun s ↦ decide (s ≤ u)) &&
    s7FastList.all (fun w ↦ !(L.all fun s ↦ decide (s ≤ w)) || decide (u ≤ w)) &&
    s7FastList.all fun x ↦
      L.all (fun s ↦ decide (x ⊓ s ≤ x ⊓ u)) &&
      s7FastList.all (fun w ↦ !(L.all fun s ↦ decide (x ⊓ s ≤ w)) || decide (x ⊓ u ≤ w))

private lemma isAdmissibleFinsetBool_eq_list (L : List S7Fast) :
    isAdmissibleFinsetBool L.toFinset = isAdmissibleS7List L := by
  have mem_s7FastList : ∀ x : S7Fast, x ∈ s7FastList := by intro x; cases x <;> decide
  cases h1 : isAdmissibleFinsetBool L.toFinset
  · symm
    rw [Bool.eq_false_iff]
    intro h2
    simp only [isAdmissibleS7List, List.any_eq_true, List.all_eq_true, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', List.all_eq_false, decide_eq_true_eq] at h2
    obtain ⟨u, _, ⟨⟨hu1, hu2⟩, hdist⟩⟩ := h2
    have htrue : isAdmissibleFinsetBool L.toFinset = true := by
      simp only [isAdmissibleFinsetBool, decide_eq_true_eq, List.mem_toFinset]
      refine ⟨u, hu1, fun w hw ↦ ?_, fun x ↦ ⟨(hdist x (mem_s7FastList x)).1, fun w hw ↦ ?_⟩⟩
      · rcases (hu2 w (mem_s7FastList w)) with ⟨s, hs, hnw⟩ | huw
        · exact False.elim (hnw (hw s hs))
        · exact huw
      · rcases (hdist x (mem_s7FastList x)).2 w (mem_s7FastList w) with ⟨s, hs, hnw⟩ | hxuw
        · exact False.elim (hnw (hw s hs))
        · exact hxuw
    exact absurd (h1.symm.trans htrue) Bool.false_ne_true
  · symm
    simp only [isAdmissibleFinsetBool, decide_eq_true_eq, List.mem_toFinset] at h1
    obtain ⟨u, hu1, hu2, hdist⟩ := h1
    simp only [isAdmissibleS7List, List.any_eq_true, List.all_eq_true, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', List.all_eq_false, decide_eq_true_eq]
    refine ⟨u, mem_s7FastList u, ⟨⟨hu1, fun w _ ↦ ?_⟩, fun x _ ↦ ⟨(hdist x).1, fun w _ ↦ ?_⟩⟩⟩
    · by_cases hw : ∀ s ∈ L, s ≤ w
      · exact Or.inr (hu2 w hw)
      · push Not at hw
        exact Or.inl hw
    · by_cases hw : ∀ s ∈ L, x ⊓ s ≤ w
      · exact Or.inr ((hdist x).2 w hw)
      · push Not at hw
        exact Or.inl hw

private def allS7Masks : List (S7Fast → Bool) :=
  (List.product [false, true]
  (List.product [false, true]
  (List.product [false, true]
  (List.product [false, true]
  (List.product [false, true]
  (List.product [false, true] [false, true])))))).map fun
    ⟨b0, b1, b2, b3, b4, b5, b6⟩ x ↦
      match x with
      | .emp => b0 | .b => b1 | .c => b2 | .bc => b3
      | .ab => b4 | .ac => b5 | .abc => b6

private lemma mem_allS7Masks (m : S7Fast → Bool) : m ∈ allS7Masks := by
  simp only [allS7Masks, List.mem_map]
  refine ⟨(m .emp, m .b, m .c, m .bc, m .ab, m .ac, m .abc), ?_, ?_⟩
  · cases m .emp <;> cases m .b <;> cases m .c <;> cases m .bc <;>
      cases m .ab <;> cases m .ac <;> cases m .abc <;> decide
  · funext x
    cases x <;> rfl

private lemma nodup_allS7Masks : allS7Masks.Nodup := by
  have hb : ([false, true] : List Bool).Nodup := by decide
  have hnd := hb.product (hb.product (hb.product (hb.product (hb.product (hb.product hb)))))
  refine List.Nodup.map (fun t₁ t₂ h ↦ ?_) hnd
  rcases t₁ with ⟨a0, a1, a2, a3, a4, a5, a6⟩
  rcases t₂ with ⟨b0, b1, b2, b3, b4, b5, b6⟩
  have h0 := congrFun h .emp
  have h1 := congrFun h .b
  have h2 := congrFun h .c
  have h3 := congrFun h .bc
  have h4 := congrFun h .ab
  have h5 := congrFun h .ac
  have h6 := congrFun h .abc
  dsimp at h0 h1 h2 h3 h4 h5 h6
  subst h0 h1 h2 h3 h4 h5 h6
  rfl

/-- On `S₇ = CompleteEventSet s7DSC.toPreDSC`, there are `104` admissible subsets (compared with `9`
elements in `DAIdeal`), and `{S | IsAdmissible S}` is closed neither under `∩` nor under `∪` (nor
does it form a meet-semilattice). -/
theorem card_admissible_s7 :
    Nat.card {S : Set (CompleteEventSet s7DSC.toPreDSC) // IsAdmissible S} = 104 := by
  rw [← Nat.card_congr (isAdmissibleOrderIso s7FastOrderIso).toEquiv]
  classical
  let validMasks := allS7Masks.filter fun m ↦ isAdmissibleS7List (s7FastList.filter m)
  have hnodup : validMasks.Nodup := List.Nodup.filter _ nodup_allS7Masks
  let eMask : {S : Set S7Fast // IsAdmissible S} ≃ {m : S7Fast → Bool // m ∈ validMasks} :=
    { toFun := fun S ↦
        ⟨fun x ↦ decide (x ∈ S.1), by
          rw [List.mem_filter]
          refine ⟨mem_allS7Masks _, ?_⟩
          rw [← isAdmissibleFinsetBool_eq_list]
          have hset : ((s7FastList.filter fun x ↦ decide (x ∈ S.1)).toFinset : Set S7Fast) =
              S.1 := by
            ext x
            simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
              and_iff_right_iff_imp]
            intro _; cases x <;> decide
          have hadm : IsAdmissible
              ((s7FastList.filter fun x ↦ decide (x ∈ S.1)).toFinset : Set S7Fast) :=
            hset.symm ▸ S.2
          exact (isAdmissible_coe_iff_bool _).mp hadm⟩
      invFun := fun m ↦
        ⟨{x | m.1 x = true}, by
          have hset : {x : S7Fast | m.1 x = true} =
              ((s7FastList.filter m.1).toFinset : Set S7Fast) := by
            ext x
            simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, List.mem_filter]
            exact ⟨fun h ↦ ⟨by cases x <;> decide, h⟩, fun ⟨_, h⟩ ↦ h⟩
          rw [hset, isAdmissible_coe_iff_bool, isAdmissibleFinsetBool_eq_list]
          exact (List.mem_filter.mp m.2).2⟩
      left_inv := fun S ↦ by
        ext x
        simp
      right_inv := fun m ↦ by
        apply Subtype.ext
        funext x
        simp }
  let fFin : Fintype {m : S7Fast → Bool // m ∈ validMasks} :=
    { elems := (validMasks.attach.toFinset)
      complete := fun m ↦ List.mem_toFinset.mpr (List.mem_attach _ m) }
  rw [Nat.card_congr eMask, @Nat.card_eq_fintype_card _ fFin]
  have hcard : @Fintype.card _ fFin = validMasks.length := by
    change validMasks.attach.toFinset.card = validMasks.length
    rw [List.toFinset_card_of_nodup (List.Nodup.attach hnodup), List.length_attach]
  rw [hcard]
  decide

/-- Admissible subsets of `S₇` are not closed under binary intersection. -/
theorem not_closed_inter_admissible_s7 :
    ∃ A B : Set (CompleteEventSet s7DSC.toPreDSC),
      IsAdmissible A ∧ IsAdmissible B ∧ ¬ IsAdmissible (A ∩ B) := by
  let A₀ : Finset S7Fast := {.b, .ab, .ac}
  let B₀ : Finset S7Fast := {.b, .ac, .abc}
  have hA₀ : IsAdmissible (A₀ : Set S7Fast) := by
    have hL : A₀ = [S7Fast.b, .ab, .ac].toFinset := by decide
    rw [isAdmissible_coe_iff_bool, hL, isAdmissibleFinsetBool_eq_list]
    decide
  have hB₀ : IsAdmissible (B₀ : Set S7Fast) := by
    have hL : B₀ = [S7Fast.b, .ac, .abc].toFinset := by decide
    rw [isAdmissible_coe_iff_bool, hL, isAdmissibleFinsetBool_eq_list]
    decide
  have hAB₀ : ¬ IsAdmissible ((A₀ ∩ B₀ : Finset S7Fast) : Set S7Fast) := by
    have hL : A₀ ∩ B₀ = [S7Fast.b, .ac].toFinset := by decide
    rw [isAdmissible_coe_iff_bool, hL, isAdmissibleFinsetBool_eq_list]
    decide
  refine ⟨s7FastOrderIso '' (A₀ : Set S7Fast), s7FastOrderIso '' (B₀ : Set S7Fast),
    (isAdmissibleOrderIso s7FastOrderIso ⟨A₀, hA₀⟩).2,
    (isAdmissibleOrderIso s7FastOrderIso ⟨B₀, hB₀⟩).2, fun hbad ↦ hAB₀ ?_⟩
  have hinj : s7FastOrderIso '' ((A₀ : Set S7Fast) ∩ (B₀ : Set S7Fast)) =
      (s7FastOrderIso '' (A₀ : Set S7Fast)) ∩ (s7FastOrderIso '' (B₀ : Set S7Fast)) :=
    Set.image_inter s7FastOrderIso.injective
  have hbad' : IsAdmissible (s7FastOrderIso '' ((A₀ : Set S7Fast) ∩ (B₀ : Set S7Fast))) := by
    rwa [hinj]
  rw [Finset.coe_inter]
  have hback : IsAdmissible
      (s7FastOrderIso.symm '' (s7FastOrderIso '' ((A₀ : Set S7Fast) ∩ (B₀ : Set S7Fast)))) :=
    ((isAdmissibleOrderIso s7FastOrderIso).symm ⟨_, hbad'⟩).2
  have hpre : s7FastOrderIso.symm '' (s7FastOrderIso '' ((A₀ : Set S7Fast) ∩ (B₀ : Set S7Fast))) =
      (A₀ : Set S7Fast) ∩ (B₀ : Set S7Fast) := by
    ext x; simp
  rwa [hpre] at hback

/-- Admissible subsets of `S₇` are not closed under binary union. -/
theorem not_closed_union_admissible_s7 :
    ∃ A B : Set (CompleteEventSet s7DSC.toPreDSC),
      IsAdmissible A ∧ IsAdmissible B ∧ ¬ IsAdmissible (A ∪ B) := by
  let A₀ : Finset S7Fast := {.b}
  let B₀ : Finset S7Fast := {.ac}
  have hA₀ : IsAdmissible (A₀ : Set S7Fast) := by
    have hL : A₀ = [S7Fast.b].toFinset := by decide
    rw [isAdmissible_coe_iff_bool, hL, isAdmissibleFinsetBool_eq_list]
    decide
  have hB₀ : IsAdmissible (B₀ : Set S7Fast) := by
    have hL : B₀ = [S7Fast.ac].toFinset := by decide
    rw [isAdmissible_coe_iff_bool, hL, isAdmissibleFinsetBool_eq_list]
    decide
  have hAB₀ : ¬ IsAdmissible ((A₀ ∪ B₀ : Finset S7Fast) : Set S7Fast) := by
    have hL : A₀ ∪ B₀ = [S7Fast.b, .ac].toFinset := by decide
    rw [isAdmissible_coe_iff_bool, hL, isAdmissibleFinsetBool_eq_list]
    decide
  refine ⟨s7FastOrderIso '' (A₀ : Set S7Fast), s7FastOrderIso '' (B₀ : Set S7Fast),
    (isAdmissibleOrderIso s7FastOrderIso ⟨A₀, hA₀⟩).2,
    (isAdmissibleOrderIso s7FastOrderIso ⟨B₀, hB₀⟩).2, fun hbad ↦ hAB₀ ?_⟩
  have hun : s7FastOrderIso '' ((A₀ : Set S7Fast) ∪ (B₀ : Set S7Fast)) =
      (s7FastOrderIso '' (A₀ : Set S7Fast)) ∪ (s7FastOrderIso '' (B₀ : Set S7Fast)) :=
    Set.image_union _ _ _
  have hbad' : IsAdmissible (s7FastOrderIso '' ((A₀ : Set S7Fast) ∪ (B₀ : Set S7Fast))) := by
    rwa [hun]
  rw [Finset.coe_union]
  have hback : IsAdmissible
      (s7FastOrderIso.symm '' (s7FastOrderIso '' ((A₀ : Set S7Fast) ∪ (B₀ : Set S7Fast)))) :=
    ((isAdmissibleOrderIso s7FastOrderIso).symm ⟨_, hbad'⟩).2
  have hpre : s7FastOrderIso.symm '' (s7FastOrderIso '' ((A₀ : Set S7Fast) ∪ (B₀ : Set S7Fast))) =
      (A₀ : Set S7Fast) ∪ (B₀ : Set S7Fast) := by
    ext x; simp
  rwa [hpre] at hback

/-- The poset `{S : Set (CompleteEventSet s7DSC.toPreDSC) // IsAdmissible S}` ordered by inclusion
fails to have greatest lower bounds (`IsGLB`) for some pairs, so admissible sets do not form a
meet-semilattice (let alone a distributive lattice). -/
theorem not_meetSemilattice_admissible_s7 :
    ∃ A B : {S : Set (CompleteEventSet s7DSC.toPreDSC) // IsAdmissible S},
      ¬ ∃ G : {S : Set (CompleteEventSet s7DSC.toPreDSC) // IsAdmissible S},
        G ≤ A ∧ G ≤ B ∧ ∀ C, C ≤ A → C ≤ B → C ≤ G := by
  let A₀ : Finset S7Fast := {.b, .ab, .ac}
  let B₀ : Finset S7Fast := {.b, .ac, .abc}
  have hA₀ : IsAdmissible (A₀ : Set S7Fast) := by
    have hL : A₀ = [S7Fast.b, .ab, .ac].toFinset := by decide
    rw [isAdmissible_coe_iff_bool, hL, isAdmissibleFinsetBool_eq_list]
    decide
  have hB₀ : IsAdmissible (B₀ : Set S7Fast) := by
    have hL : B₀ = [S7Fast.b, .ac, .abc].toFinset := by decide
    rw [isAdmissible_coe_iff_bool, hL, isAdmissibleFinsetBool_eq_list]
    decide
  let e := isAdmissibleOrderIso s7FastOrderIso
  refine ⟨e ⟨A₀, hA₀⟩, e ⟨B₀, hB₀⟩, ?_⟩
  rintro ⟨G, hGA, hGB, hmax⟩
  let G₀ := e.symm G
  have hG₀A : G₀.1 ⊆ (A₀ : Set S7Fast) := (e.symm_apply_le).mpr hGA
  have hG₀B : G₀.1 ⊆ (B₀ : Set S7Fast) := (e.symm_apply_le).mpr hGB
  have hb_adm : IsAdmissible (({S7Fast.b} : Finset S7Fast) : Set S7Fast) := by
    have hL : ({S7Fast.b} : Finset S7Fast) = [S7Fast.b].toFinset := by decide
    rw [isAdmissible_coe_iff_bool, hL, isAdmissibleFinsetBool_eq_list]
    decide
  have hac_adm : IsAdmissible (({S7Fast.ac} : Finset S7Fast) : Set S7Fast) := by
    have hL : ({S7Fast.ac} : Finset S7Fast) = [S7Fast.ac].toFinset := by decide
    rw [isAdmissible_coe_iff_bool, hL, isAdmissibleFinsetBool_eq_list]
    decide
  have hb_le :
      (⟨({S7Fast.b} : Finset S7Fast), hb_adm⟩ : {S : Set S7Fast // IsAdmissible S}) ≤ G₀ := by
    rw [OrderIso.le_symm_apply]
    refine hmax (e ⟨({S7Fast.b} : Finset S7Fast), hb_adm⟩)
      (e.monotone (Finset.coe_subset.mpr (by decide)))
      (e.monotone (Finset.coe_subset.mpr (by decide)))
  have hac_le :
      (⟨({S7Fast.ac} : Finset S7Fast), hac_adm⟩ : {S : Set S7Fast // IsAdmissible S}) ≤ G₀ := by
    rw [OrderIso.le_symm_apply]
    refine hmax (e ⟨({S7Fast.ac} : Finset S7Fast), hac_adm⟩)
      (e.monotone (Finset.coe_subset.mpr (by decide)))
      (e.monotone (Finset.coe_subset.mpr (by decide)))
  have hG₀_eq : G₀.1 = (({S7Fast.b, S7Fast.ac} : Finset S7Fast) : Set S7Fast) := by
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx
      have hxA : x ∈ A₀ := hG₀A hx
      have hxB : x ∈ B₀ := hG₀B hx
      have hxAB : x ∈ A₀ ∩ B₀ := Finset.mem_inter.mpr ⟨hxA, hxB⟩
      have heq : A₀ ∩ B₀ = {.b, .ac} := by decide
      rw [heq] at hxAB
      exact hxAB
    · intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hb_le (by simp)
      · exact hac_le (by simp)
  have hbad : IsAdmissible (({S7Fast.b, S7Fast.ac} : Finset S7Fast) : Set S7Fast) :=
    hG₀_eq ▸ G₀.2
  have hL : ({S7Fast.b, S7Fast.ac} : Finset S7Fast) = [S7Fast.b, .ac].toFinset := by decide
  rw [isAdmissible_coe_iff_bool, hL, isAdmissibleFinsetBool_eq_list] at hbad
  exact absurd hbad (by decide)

end AdmissibleSubsetsCounterexamples

end BrunsLakser

end Papers.arxiv_2004_05688
