module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George M. Bergman, "A type of algebraic
   structure related to sets of intervals", arXiv:2011.07399 (v1),
   https://arxiv.org/abs/2011.07399, DOI: https://doi.org/10.1007/s11083-021-09577-0. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Indexed

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.Extension.Linear
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Order-Convex Set Families, Compactness Reduction, and Patchworks

This module formalizes Sections 1–3 and the finite-intersection closure observation of Section 6
from George M. Bergman, *A type of algebraic structure related to sets of intervals*
(`arXiv:2011.07399v1`). All results are proved under standard Lean axioms.

Given a set `Ω` and a family `C : Set (Set Ω)` of subsets of `Ω`, Wehrung's question asks when `Ω`
admits a linear order making every member of `C` order-convex (`Set.OrdConnected`). We establish:

1. **Order-convexity and `AdmitsConvexLinearOrder`**: equivalence between `Set.OrdConnected` and
   betweenness convexity on linear orders, downward monotonicity, and base cases (`∅` and
   singletons via Szpilrajn partial-order extension).
2. **Ultrafilter compactness reduction**: a family `C : Set (Set Ω)` admits a linear order making
   all of its members order-convex if and only if every finite subfamily `C' ⊆ C` does.
3. **Overlapping sets and patchworks**: the symmetric irreflexive relation `Overlaps`,
   preservation of `Set.OrdConnected` under intersection, union, and set difference of overlapping
   sets, the predicate `IsPatchwork` (including closure under all pairwise and finite
   intersections), the generated patchwork `patchworkClosure`, invariance of simultaneous
   order-convexity under `patchworkClosure`, and finiteness of `patchworkClosure C` for finite `C`.

## Main declarations

- `ordConnected_iff_forall_mem_of_le`: equivalence of `Set.OrdConnected` with betweenness convexity
  on a linear order.
- `AdmitsConvexLinearOrder`, `admitsConvexLinearOrder_def`, `admitsConvexLinearOrder_iff`,
  `AdmitsConvexLinearOrder.of_linearOrder`, `AdmitsConvexLinearOrder.mono`,
  `admitsConvexLinearOrder_empty`, `admitsConvexLinearOrder_singleton`: existence of a linear order
  on `Ω` making every member of `C` order-convex, together with basic API.
- `exists_linearOrder_ordConnected_iff_forall_finite`, `admitsConvexLinearOrder_iff_forall_finite`:
  compactness reduction of simultaneous order-convexity from arbitrary families to finite
  subfamilies.
- `Overlaps`, `overlaps_def`, `overlaps_iff`, `Overlaps.nonempty_inter`,
  `Overlaps.not_subset_left`, `Overlaps.not_subset_right`, `Overlaps.symm`, `overlaps_comm`,
  `overlaps_or_disjoint_or_subset_or_subset`: overlapping sets and pairwise set-relation dichotomy.
- `ordConnected_union_of_overlaps`, `ordConnected_diff_of_overlaps`, `ordConnected_ops_of_overlaps`,
  `ordConnected_empty_and_univ`: preservation of order-convexity under overlapping set operations
  and triviality on `∅` and `Set.univ`.
- `IsPatchwork`, `isPatchwork_def`, `isPatchwork_iff`, `IsPatchwork.empty_mem`,
  `IsPatchwork.univ_mem`, `IsPatchwork.inter_mem_of_overlaps`, `IsPatchwork.union_mem_of_overlaps`,
  `IsPatchwork.diff_mem_of_overlaps`, `IsPatchwork.inter_mem`, `IsPatchwork.biInter_finset_mem`,
  `IsPatchwork.sInter_mem_of_finite`, `isPatchwork_univ`, `isPatchwork_pair_empty_univ`,
  `isPatchwork_sInter`, `isPatchwork_ordConnected`: patchworks of subsets of `Ω`, closure under
  finite intersections, and canonical examples.
- `patchworkClosure`, `patchworkClosure_def`, `mem_patchworkClosure_iff`, `subset_patchworkClosure`,
  `isPatchwork_patchworkClosure`, `patchworkClosure_minimal`, `IsPatchwork.patchworkClosure_eq`,
  `patchworkClosure_mono`, `patchworkClosure_idem`, `patchworkClosure_empty`,
  `exists_linearOrder_ordConnected_patchworkClosure_iff`,
  `admitsConvexLinearOrder_patchworkClosure_iff`, `finite_patchworkClosure`: patchwork closure
  operator, simultaneous order-convexity invariance, and preservation of finiteness.

## Source correspondence

- Source file: `main.tex` (`arXiv:2011.07399v1`).
- Section 1, Eq. (1): `ordConnected_iff_forall_mem_of_le`, `AdmitsConvexLinearOrder`,
  `AdmitsConvexLinearOrder.mono`, `admitsConvexLinearOrder_empty`,
  `admitsConvexLinearOrder_singleton`, `exists_linearOrder_ordConnected_patchworkClosure_iff`,
  `admitsConvexLinearOrder_patchworkClosure_iff`.
- Section 2, Lemma 1: `exists_linearOrder_ordConnected_iff_forall_finite`,
  `admitsConvexLinearOrder_iff_forall_finite`.
- Section 3, Lemma 2: `ordConnected_union_of_overlaps`, `ordConnected_diff_of_overlaps`,
  `ordConnected_ops_of_overlaps`, `ordConnected_empty_and_univ`, `isPatchwork_ordConnected`.
- Section 3, Definition 3: `Overlaps`, `IsPatchwork`, `patchworkClosure`, `isPatchwork_univ`,
  `isPatchwork_pair_empty_univ`, `isPatchwork_sInter`, `subset_patchworkClosure`,
  `isPatchwork_patchworkClosure`, `patchworkClosure_minimal`, `IsPatchwork.patchworkClosure_eq`,
  `patchworkClosure_mono`, `patchworkClosure_idem`, `patchworkClosure_empty`.
- Section 3, Lemma 4: `finite_patchworkClosure`.
- Section 6 (finite-intersection observation, lines 847–854): `IsPatchwork.inter_mem`,
  `IsPatchwork.biInter_finset_mem`, `IsPatchwork.sInter_mem_of_finite`.
-/

public section

namespace Papers.arxiv_2011_07399

open Set

/-! ### Convexity of set families under a linear order -/

section LinearOrderConvexity

variable {Ω : Type*} [LinearOrder Ω]

/-- On a linearly ordered type `Ω`, a subset `A : Set Ω` is `Set.OrdConnected` if and only if for
all `p, q, r : Ω` with `p ≤ q` and `q ≤ r`, membership `p ∈ A` and `r ∈ A` implies `q ∈ A`. -/
theorem ordConnected_iff_forall_mem_of_le {A : Set Ω} :
    A.OrdConnected ↔ ∀ ⦃p q r : Ω⦄, p ≤ q → q ≤ r → p ∈ A → r ∈ A → q ∈ A :=
  ⟨fun h _ _ _ hpq hqr hp hr ↦ h.out hp hr ⟨hpq, hqr⟩,
    fun h ↦ ⟨fun _ hp _ hr _ ⟨hpq, hqr⟩ ↦ h hpq hqr hp hr⟩⟩

end LinearOrderConvexity

section AdmitsConvexLinearOrder

variable {Ω : Type*}

/-- A family `C : Set (Set Ω)` of subsets of `Ω` admits a convex linear order if there exists a
linear order on `Ω` with respect to which every member of `C` is order-convex
(`Set.OrdConnected`). -/
def AdmitsConvexLinearOrder (C : Set (Set Ω)) : Prop :=
  ∃ l : LinearOrder Ω, ∀ A ∈ C, @Set.OrdConnected Ω l.toPreorder A

theorem admitsConvexLinearOrder_def (C : Set (Set Ω)) :
    AdmitsConvexLinearOrder C =
      ∃ l : LinearOrder Ω, ∀ A ∈ C, @Set.OrdConnected Ω l.toPreorder A :=
  propext Iff.rfl

@[grind =]
theorem admitsConvexLinearOrder_iff {C : Set (Set Ω)} :
    AdmitsConvexLinearOrder C ↔
      ∃ l : LinearOrder Ω, ∀ A ∈ C, @Set.OrdConnected Ω l.toPreorder A :=
  Iff.rfl

/-- Constructor witnessing `AdmitsConvexLinearOrder C` from a given linear order `l` on `Ω`. -/
theorem AdmitsConvexLinearOrder.of_linearOrder {C : Set (Set Ω)} (l : LinearOrder Ω)
    (hl : ∀ A ∈ C, @Set.OrdConnected Ω l.toPreorder A) : AdmitsConvexLinearOrder C :=
  ⟨l, hl⟩

/-- Subfamilies of a family admitting a convex linear order also admit a convex linear order. -/
theorem AdmitsConvexLinearOrder.mono {C₁ C₂ : Set (Set Ω)} (h : C₁ ⊆ C₂)
    (hC₂ : AdmitsConvexLinearOrder C₂) : AdmitsConvexLinearOrder C₁ := by
  obtain ⟨l, hl⟩ := hC₂
  exact ⟨l, fun A hA ↦ hl A (h hA)⟩

/-- Every singleton family `{A}` of subsets of `Ω` admits a linear order making `A` order-convex,
obtained by extending the partial order placing `A` below `Aᶜ`. -/
@[simp]
theorem admitsConvexLinearOrder_singleton (A : Set Ω) :
    AdmitsConvexLinearOrder ({A} : Set (Set Ω)) := by
  let r : Ω → Ω → Prop := fun x y ↦ x = y ∨ (x ∈ A ∧ y ∉ A)
  have hr : IsPartialOrder Ω r :=
    { refl := fun _ ↦ Or.inl rfl
      trans := by
        rintro x y z (rfl | ⟨hxA, hynA⟩) (rfl | ⟨hyA, hznA⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hyA, hznA⟩
        · exact Or.inr ⟨hxA, hynA⟩
        · exact (hynA hyA).elim
      antisymm := by
        rintro x y (rfl | ⟨hxA, _⟩) (hxy | ⟨_, hxnA⟩)
        · rfl
        · rfl
        · exact hxy.symm
        · exact (hxnA hxA).elim }
  obtain ⟨s, hs, hrs⟩ := extend_partialOrder r
  let l : LinearOrder Ω :=
    { le := s
      le_refl := hs.refl
      le_trans := hs.trans
      le_antisymm := hs.antisymm
      le_total := hs.total
      toDecidableLE := Classical.decRel s }
  refine ⟨l, ?_⟩
  rintro B rfl
  refine ⟨fun x hx y hy z ⟨hxz, hzy⟩ ↦ by_contra fun hzA ↦ ?_⟩
  have hyz : s y z := hrs y z (Or.inr ⟨hy, hzA⟩)
  have hzyEq : z = y := hs.antisymm z y hzy hyz
  exact hzA (hzyEq ▸ hy)

/-- The empty family of subsets of any type `Ω` admits a convex linear order. -/
@[simp]
theorem admitsConvexLinearOrder_empty : AdmitsConvexLinearOrder (∅ : Set (Set Ω)) :=
  (admitsConvexLinearOrder_singleton (∅ : Set Ω)).mono (empty_subset _)

end AdmitsConvexLinearOrder

/-! ### Compactness reduction to finite families -/

section Compactness

variable {Ω : Type*}

/-- There exists a linear order on `Ω` making every member of `C : Set (Set Ω)` order-convex if and
only if every finite subfamily `C' ⊆ C` admits such a linear order. -/
theorem exists_linearOrder_ordConnected_iff_forall_finite (C : Set (Set Ω)) :
    (∃ l : LinearOrder Ω, ∀ A ∈ C, @Set.OrdConnected Ω l.toPreorder A) ↔
      ∀ C' ⊆ C, C'.Finite → ∃ l : LinearOrder Ω, ∀ A ∈ C', @Set.OrdConnected Ω l.toPreorder A := by
  refine ⟨fun ⟨l, hl⟩ C' hC' _ ↦ ⟨l, fun A hA ↦ hl A (hC' hA)⟩, fun h ↦ ?_⟩
  classical
  let U : Ultrafilter (Finset C) := Ultrafilter.of Filter.atTop
  have hU : (U : Filter (Finset C)) ≤ Filter.atTop := Ultrafilter.of_le Filter.atTop
  have hex : ∀ F : Finset C,
      ∃ l : LinearOrder Ω, ∀ A ∈ Subtype.val '' (F : Set C), @Set.OrdConnected Ω l.toPreorder A :=
    fun F ↦ h (Subtype.val '' (F : Set C))
      (by rintro _ ⟨B, _, rfl⟩; exact B.2) (F.finite_toSet.image Subtype.val)
  choose l hl using hex
  let leRel : Ω → Ω → Prop := fun x y ↦ {F : Finset C | @LE.le Ω (l F).toLE x y} ∈ U
  have hRefl : ∀ x : Ω, leRel x x := fun x ↦ by
    have hUniv : {F : Finset C | @LE.le Ω (l F).toLE x x} = univ :=
      eq_univ_of_forall fun F ↦ (l F).le_refl x
    change {F : Finset C | @LE.le Ω (l F).toLE x x} ∈ (U : Filter (Finset C))
    rw [hUniv]
    exact Filter.univ_mem
  have hTrans : ∀ x y z : Ω, leRel x y → leRel y z → leRel x z := fun x y z hxy hyz ↦
    Filter.mem_of_superset (Filter.inter_mem hxy hyz) fun F ⟨h1, h2⟩ ↦ (l F).le_trans x y z h1 h2
  have hAntisymm : ∀ x y : Ω, leRel x y → leRel y x → x = y := fun x y hxy hyx ↦ by
    obtain ⟨F, h1, h2⟩ := U.nonempty_of_mem (Filter.inter_mem hxy hyx)
    exact (l F).le_antisymm x y h1 h2
  have hTotal : ∀ x y : Ω, leRel x y ∨ leRel y x := fun x y ↦ by
    rw [← Ultrafilter.union_mem_iff]
    have hUniv : {F : Finset C | @LE.le Ω (l F).toLE x y} ∪
        {F : Finset C | @LE.le Ω (l F).toLE y x} = univ :=
      eq_univ_of_forall fun F ↦ (l F).le_total x y
    change _ ∈ (U : Filter (Finset C))
    rw [hUniv]
    exact Filter.univ_mem
  let l₀ : LinearOrder Ω :=
    { le := leRel
      le_refl := hRefl
      le_trans := hTrans
      le_antisymm := hAntisymm
      le_total := hTotal
      toDecidableLE := Classical.decRel leRel }
  refine ⟨l₀, fun A hA ↦ ⟨fun x hx y hy z ⟨hxz, hzy⟩ ↦ ?_⟩⟩
  have hMemAtTop : {F : Finset C | (⟨A, hA⟩ : C) ∈ F} ∈ (Filter.atTop : Filter (Finset C)) :=
    Filter.mem_of_superset (Filter.mem_atTop ({⟨A, hA⟩} : Finset C)) fun F hF ↦
      Finset.singleton_subset_iff.mp hF
  have hMemU : {F : Finset C | (⟨A, hA⟩ : C) ∈ F} ∈ U := hU hMemAtTop
  obtain ⟨F, hAF, hxzF, hzyF⟩ :=
    U.nonempty_of_mem (Filter.inter_mem hMemU (Filter.inter_mem hxz hzy))
  have hOrd : @Set.OrdConnected Ω (l F).toPreorder A := hl F A ⟨⟨A, hA⟩, hAF, rfl⟩
  exact hOrd.out' hx hy ⟨hxzF, hzyF⟩

/-- A family `C : Set (Set Ω)` admits a convex linear order if and only if every finite subfamily
`C' ⊆ C` admits a convex linear order. -/
theorem admitsConvexLinearOrder_iff_forall_finite (C : Set (Set Ω)) :
    AdmitsConvexLinearOrder C ↔ ∀ C' ⊆ C, C'.Finite → AdmitsConvexLinearOrder C' :=
  exists_linearOrder_ordConnected_iff_forall_finite C

end Compactness

/-! ### Overlapping sets, convexity preservation, and patchworks -/

section Overlaps

variable {Ω : Type*}

/-- Two subsets `A, B : Set Ω` overlap if their intersection is nonempty and neither contains the
other. -/
def Overlaps (A B : Set Ω) : Prop :=
  (A ∩ B).Nonempty ∧ ¬ A ⊆ B ∧ ¬ B ⊆ A

theorem overlaps_def (A B : Set Ω) :
    Overlaps A B = ((A ∩ B).Nonempty ∧ ¬ A ⊆ B ∧ ¬ B ⊆ A) :=
  propext Iff.rfl

@[grind =]
theorem overlaps_iff {A B : Set Ω} :
    Overlaps A B ↔ (A ∩ B).Nonempty ∧ ¬ A ⊆ B ∧ ¬ B ⊆ A :=
  Iff.rfl

/-- Two overlapping subsets have nonempty intersection. -/
theorem Overlaps.nonempty_inter {A B : Set Ω} (h : Overlaps A B) : (A ∩ B).Nonempty :=
  h.1

/-- If `A` and `B` overlap, then `A` is not a subset of `B`. -/
theorem Overlaps.not_subset_left {A B : Set Ω} (h : Overlaps A B) : ¬ A ⊆ B :=
  h.2.1

/-- If `A` and `B` overlap, then `B` is not a subset of `A`. -/
theorem Overlaps.not_subset_right {A B : Set Ω} (h : Overlaps A B) : ¬ B ⊆ A :=
  h.2.2

/-- The overlap relation on subsets is symmetric. -/
theorem Overlaps.symm {A B : Set Ω} (h : Overlaps A B) : Overlaps B A :=
  ⟨inter_comm A B ▸ h.1, h.2.2, h.2.1⟩

/-- Symmetry equivalence for `Overlaps`. -/
theorem overlaps_comm {A B : Set Ω} : Overlaps A B ↔ Overlaps B A :=
  ⟨Overlaps.symm, Overlaps.symm⟩

@[simp]
theorem not_overlaps_self (A : Set Ω) : ¬ Overlaps A A :=
  fun h ↦ h.2.1 Subset.rfl

@[simp]
theorem not_overlaps_empty_left (A : Set Ω) : ¬ Overlaps ∅ A :=
  fun h ↦ h.2.1 (empty_subset A)

@[simp]
theorem not_overlaps_empty_right (A : Set Ω) : ¬ Overlaps A ∅ :=
  fun h ↦ h.2.2 (empty_subset A)

@[simp]
theorem not_overlaps_univ_left (A : Set Ω) : ¬ Overlaps univ A :=
  fun h ↦ h.2.2 (subset_univ A)

@[simp]
theorem not_overlaps_univ_right (A : Set Ω) : ¬ Overlaps A univ :=
  fun h ↦ h.2.1 (subset_univ A)

/-- Overlapping sets are not disjoint. -/
theorem Overlaps.not_disjoint {A B : Set Ω} (h : Overlaps A B) : ¬ Disjoint A B :=
  not_disjoint_iff_nonempty_inter.mpr h.1

/-- The left set of an overlapping pair is nonempty. -/
theorem Overlaps.nonempty_left {A B : Set Ω} (h : Overlaps A B) : A.Nonempty :=
  h.1.left

/-- The right set of an overlapping pair is nonempty. -/
theorem Overlaps.nonempty_right {A B : Set Ω} (h : Overlaps A B) : B.Nonempty :=
  h.1.right

/-- The left set of an overlapping pair is nonempty (`≠ ∅`). -/
theorem Overlaps.ne_empty_left {A B : Set Ω} (h : Overlaps A B) : A ≠ ∅ :=
  h.nonempty_left.ne_empty

/-- The right set of an overlapping pair is nonempty (`≠ ∅`). -/
theorem Overlaps.ne_empty_right {A B : Set Ω} (h : Overlaps A B) : B ≠ ∅ :=
  h.nonempty_right.ne_empty

/-- The left set of an overlapping pair is not `Set.univ`. -/
theorem Overlaps.ne_univ_left {A B : Set Ω} (h : Overlaps A B) : A ≠ univ :=
  fun hA ↦ not_overlaps_univ_left B (hA ▸ h)

/-- The right set of an overlapping pair is not `Set.univ`. -/
theorem Overlaps.ne_univ_right {A B : Set Ω} (h : Overlaps A B) : B ≠ univ :=
  fun hB ↦ not_overlaps_univ_right A (hB ▸ h)

/-- If `A` and `B` overlap, then `A \ B` is nonempty. -/
theorem Overlaps.diff_nonempty_left {A B : Set Ω} (h : Overlaps A B) : (A \ B).Nonempty := by
  by_contra hne
  exact h.2.1 fun x hxA ↦ by_contra fun hxB ↦ hne ⟨x, hxA, hxB⟩

/-- If `A` and `B` overlap, then `B \ A` is nonempty. -/
theorem Overlaps.diff_nonempty_right {A B : Set Ω} (h : Overlaps A B) : (B \ A).Nonempty :=
  h.symm.diff_nonempty_left

/-- If `A` and `B` overlap, then `A` is a strict subset of `A ∪ B`. -/
theorem Overlaps.ssubset_union_left {A B : Set Ω} (h : Overlaps A B) : A ⊂ A ∪ B :=
  ⟨subset_union_left, fun hu ↦ h.2.2 (subset_union_right.trans hu)⟩

/-- If `A` and `B` overlap, then `B` is a strict subset of `A ∪ B`. -/
theorem Overlaps.ssubset_union_right {A B : Set Ω} (h : Overlaps A B) : B ⊂ A ∪ B :=
  ⟨subset_union_right, fun hu ↦ h.2.1 (subset_union_left.trans hu)⟩

/-- If `A` and `B` overlap, then `A ∩ B` is a strict subset of `A`. -/
theorem Overlaps.inter_ssubset_left {A B : Set Ω} (h : Overlaps A B) : A ∩ B ⊂ A :=
  ⟨inter_subset_left, fun hi ↦ h.2.1 (hi.trans inter_subset_right)⟩

/-- If `A` and `B` overlap, then `A ∩ B` is a strict subset of `B`. -/
theorem Overlaps.inter_ssubset_right {A B : Set Ω} (h : Overlaps A B) : A ∩ B ⊂ B :=
  ⟨inter_subset_right, fun hi ↦ h.2.2 (hi.trans inter_subset_left)⟩

/-- If `A` and `B` overlap, then `A \ B` is a strict subset of `A`. -/
theorem Overlaps.diff_ssubset_left {A B : Set Ω} (h : Overlaps A B) : A \ B ⊂ A := by
  obtain ⟨x, hxA, hxB⟩ := h.1
  exact ⟨sdiff_subset, fun hd ↦ (hd hxA).2 hxB⟩

/-- Any two subsets `A, B : Set Ω` either overlap, are disjoint, or satisfy `A ⊆ B` or `B ⊆ A`. -/
theorem overlaps_or_disjoint_or_subset_or_subset (A B : Set Ω) :
    Overlaps A B ∨ Disjoint A B ∨ A ⊆ B ∨ B ⊆ A := by
  by_cases hd : Disjoint A B
  · exact Or.inr (Or.inl hd)
  · by_cases hab : A ⊆ B
    · exact Or.inr (Or.inr (Or.inl hab))
    · by_cases hba : B ⊆ A
      · exact Or.inr (Or.inr (Or.inr hba))
      · exact Or.inl ⟨not_disjoint_iff_nonempty_inter.mp hd, hab, hba⟩

end Overlaps

section OrdConnectedOps

variable {Ω : Type*} [LinearOrder Ω]

/-- In a linear order, the union of two overlapping order-convex sets is order-convex. -/
theorem ordConnected_union_of_overlaps {A B : Set Ω} (hA : A.OrdConnected) (hB : B.OrdConnected)
    (h : Overlaps A B) : (A ∪ B).OrdConnected := by
  obtain ⟨w, hwA, hwB⟩ := h.nonempty_inter
  refine ⟨fun x hx y hy z ⟨hxz, hzy⟩ ↦ ?_⟩
  rcases le_total z w with hzw | hwz
  · rcases hx with hxA | hxB
    · exact Or.inl (hA.out hxA hwA ⟨hxz, hzw⟩)
    · exact Or.inr (hB.out hxB hwB ⟨hxz, hzw⟩)
  · rcases hy with hyA | hyB
    · exact Or.inl (hA.out hwA hyA ⟨hwz, hzy⟩)
    · exact Or.inr (hB.out hwB hyB ⟨hwz, hzy⟩)

/-- In a linear order, the set difference `A \ B` of two overlapping order-convex sets is
order-convex. -/
theorem ordConnected_diff_of_overlaps {A B : Set Ω} (hA : A.OrdConnected) (hB : B.OrdConnected)
    (h : Overlaps A B) : (A \ B).OrdConnected := by
  obtain ⟨b₀, hb₀B, hb₀nA⟩ := h.diff_nonempty_right
  refine ⟨fun x ⟨hxA, hxnB⟩ y ⟨hyA, hynB⟩ z ⟨hxz, hzy⟩ ↦ ⟨hA.out hxA hyA ⟨hxz, hzy⟩, ?_⟩⟩
  intro hzB
  rcases le_total b₀ z with hb₀z | hzb₀
  · rcases le_total b₀ x with hb₀x | hxb₀
    · exact hxnB (hB.out hb₀B hzB ⟨hb₀x, hxz⟩)
    · exact hb₀nA (hA.out hxA hyA ⟨hxb₀, hb₀z.trans hzy⟩)
  · rcases le_total y b₀ with hyb₀ | hb₀y
    · exact hynB (hB.out hzB hb₀B ⟨hzy, hyb₀⟩)
    · exact hb₀nA (hA.out hxA hyA ⟨hxz.trans hzb₀, hb₀y⟩)

/-- In a linear order, if `A` and `B` are overlapping order-convex sets, then `A ∩ B`, `A ∪ B`,
and `A \ B` are all order-convex. -/
theorem ordConnected_ops_of_overlaps {A B : Set Ω} (hA : A.OrdConnected) (hB : B.OrdConnected)
    (hab : Overlaps A B) :
    (A ∩ B).OrdConnected ∧ (A ∪ B).OrdConnected ∧ (A \ B).OrdConnected :=
  ⟨hA.inter hB, ordConnected_union_of_overlaps hA hB hab, ordConnected_diff_of_overlaps hA hB hab⟩

/-- In any linear order, both `∅` and `Set.univ` are order-convex. -/
theorem ordConnected_empty_and_univ :
    (∅ : Set Ω).OrdConnected ∧ (Set.univ : Set Ω).OrdConnected :=
  ⟨ordConnected_empty, ordConnected_univ⟩

end OrdConnectedOps

section Patchwork

variable {Ω : Type*}

/-- A family `P : Set (Set Ω)` of subsets of `Ω` is a patchwork if it contains `∅` and `Set.univ`
and is closed under intersection, union, and set difference of overlapping members. -/
def IsPatchwork (P : Set (Set Ω)) : Prop :=
  ∅ ∈ P ∧ Set.univ ∈ P ∧
    ∀ ⦃A : Set Ω⦄, A ∈ P → ∀ ⦃B : Set Ω⦄, B ∈ P → Overlaps A B →
      A ∩ B ∈ P ∧ A ∪ B ∈ P ∧ A \ B ∈ P

theorem isPatchwork_def (P : Set (Set Ω)) :
    IsPatchwork P =
      (∅ ∈ P ∧ Set.univ ∈ P ∧
        ∀ ⦃A : Set Ω⦄, A ∈ P → ∀ ⦃B : Set Ω⦄, B ∈ P → Overlaps A B →
          A ∩ B ∈ P ∧ A ∪ B ∈ P ∧ A \ B ∈ P) :=
  propext Iff.rfl

@[grind =]
theorem isPatchwork_iff {P : Set (Set Ω)} :
    IsPatchwork P ↔
      ∅ ∈ P ∧ Set.univ ∈ P ∧
        ∀ ⦃A : Set Ω⦄, A ∈ P → ∀ ⦃B : Set Ω⦄, B ∈ P → Overlaps A B →
          A ∩ B ∈ P ∧ A ∪ B ∈ P ∧ A \ B ∈ P :=
  Iff.rfl

/-- Every patchwork contains the empty set `∅`. -/
theorem IsPatchwork.empty_mem {P : Set (Set Ω)} (hP : IsPatchwork P) : ∅ ∈ P :=
  hP.1

/-- Every patchwork contains `Set.univ`. -/
theorem IsPatchwork.univ_mem {P : Set (Set Ω)} (hP : IsPatchwork P) : Set.univ ∈ P :=
  hP.2.1

/-- Simultaneous closure of a patchwork under intersection, union, and set difference of
overlapping members. -/
theorem IsPatchwork.ops_mem_of_overlaps {P : Set (Set Ω)} (hP : IsPatchwork P) {A B : Set Ω}
    (hA : A ∈ P) (hB : B ∈ P) (hab : Overlaps A B) :
    A ∩ B ∈ P ∧ A ∪ B ∈ P ∧ A \ B ∈ P :=
  hP.2.2 hA hB hab

/-- A patchwork is closed under intersections of overlapping members. -/
theorem IsPatchwork.inter_mem_of_overlaps {P : Set (Set Ω)} (hP : IsPatchwork P) {A B : Set Ω}
    (hA : A ∈ P) (hB : B ∈ P) (hab : Overlaps A B) : A ∩ B ∈ P :=
  (hP.2.2 hA hB hab).1

/-- A patchwork is closed under unions of overlapping members. -/
theorem IsPatchwork.union_mem_of_overlaps {P : Set (Set Ω)} (hP : IsPatchwork P) {A B : Set Ω}
    (hA : A ∈ P) (hB : B ∈ P) (hab : Overlaps A B) : A ∪ B ∈ P :=
  (hP.2.2 hA hB hab).2.1

/-- A patchwork is closed under `A \ B` for overlapping members `A, B`. -/
theorem IsPatchwork.diff_mem_of_overlaps {P : Set (Set Ω)} (hP : IsPatchwork P) {A B : Set Ω}
    (hA : A ∈ P) (hB : B ∈ P) (hab : Overlaps A B) : A \ B ∈ P :=
  (hP.2.2 hA hB hab).2.2

/-- A patchwork is closed under `B \ A` for overlapping members `A, B`. -/
theorem IsPatchwork.diff_mem_of_overlaps_right {P : Set (Set Ω)} (hP : IsPatchwork P)
    {A B : Set Ω} (hA : A ∈ P) (hB : B ∈ P) (hab : Overlaps A B) : B \ A ∈ P :=
  hP.diff_mem_of_overlaps hB hA hab.symm

/-- Every patchwork is closed under arbitrary pairwise intersections: if two members do not
overlap, they are either disjoint (giving `∅ ∈ P`) or comparable (giving one of the two
members). -/
theorem IsPatchwork.inter_mem {P : Set (Set Ω)} (hP : IsPatchwork P) {A B : Set Ω}
    (hA : A ∈ P) (hB : B ∈ P) : A ∩ B ∈ P := by
  rcases overlaps_or_disjoint_or_subset_or_subset A B with hab | hd | hAB | hBA
  · exact hP.inter_mem_of_overlaps hA hB hab
  · rw [disjoint_iff_inter_eq_empty.mp hd]
    exact hP.empty_mem
  · rw [inter_eq_self_of_subset_left hAB]
    exact hA
  · rw [inter_eq_self_of_subset_right hBA]
    exact hB

/-- Every patchwork is closed under `Finset`-indexed intersections of its members. -/
theorem IsPatchwork.biInter_finset_mem {ι : Type*} {P : Set (Set Ω)} (hP : IsPatchwork P)
    (s : Finset ι) {f : ι → Set Ω} (hf : ∀ i ∈ s, f i ∈ P) : (⋂ i ∈ s, f i) ∈ P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hP.univ_mem
  | insert a s _ ih =>
    have hIns : (⋂ i ∈ insert a s, f i) = f a ∩ ⋂ i ∈ s, f i := by
      ext x
      simp
    rw [hIns]
    exact hP.inter_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every patchwork is closed under intersections of finite subfamilies. -/
theorem IsPatchwork.sInter_mem_of_finite {P : Set (Set Ω)} (hP : IsPatchwork P)
    {S : Set (Set Ω)} (hSfin : S.Finite) (hSP : S ⊆ P) : ⋂₀ S ∈ P := by
  have hEq : ⋂₀ S = ⋂ A ∈ hSfin.toFinset, A := by
    ext x
    simp
  rw [hEq]
  exact hP.biInter_finset_mem hSfin.toFinset fun A hA ↦ hSP (hSfin.mem_toFinset.mp hA)

/-- The full power set `Set.univ : Set (Set Ω)` is a patchwork. -/
theorem isPatchwork_univ : IsPatchwork (Set.univ : Set (Set Ω)) :=
  ⟨trivial, trivial, fun _ _ _ _ _ ↦ ⟨trivial, trivial, trivial⟩⟩

/-- The two-element family `{∅, Set.univ}` (possibly a singleton if `Ω` is empty) is a
patchwork. -/
theorem isPatchwork_pair_empty_univ : IsPatchwork ({∅, Set.univ} : Set (Set Ω)) := by
  refine ⟨Or.inl rfl, Or.inr rfl, ?_⟩
  rintro A (rfl | rfl) B _ hab
  · exact (not_overlaps_empty_left B hab).elim
  · exact (not_overlaps_univ_left B hab).elim

/-- The intersection of any collection of patchworks on `Ω` is a patchwork on `Ω`. -/
theorem isPatchwork_sInter {𝓕 : Set (Set (Set Ω))} (h𝓕 : ∀ P ∈ 𝓕, IsPatchwork P) :
    IsPatchwork (⋂₀ 𝓕) :=
  ⟨fun P hP ↦ (h𝓕 P hP).empty_mem,
    fun P hP ↦ (h𝓕 P hP).univ_mem,
    fun _ hA _ hB hab ↦
      ⟨fun P hP ↦ (h𝓕 P hP).inter_mem_of_overlaps (hA P hP) (hB P hP) hab,
        fun P hP ↦ (h𝓕 P hP).union_mem_of_overlaps (hA P hP) (hB P hP) hab,
        fun P hP ↦ (h𝓕 P hP).diff_mem_of_overlaps (hA P hP) (hB P hP) hab⟩⟩

/-- For any linear order `l` on `Ω`, the family of `l`-order-convex subsets of `Ω` forms a
patchwork. -/
theorem isPatchwork_ordConnected (l : LinearOrder Ω) :
    IsPatchwork {A : Set Ω | @Set.OrdConnected Ω l.toPreorder A} := by
  let _ : LinearOrder Ω := l
  exact ⟨ordConnected_empty, ordConnected_univ,
    fun _ hA _ hB hab ↦ ordConnected_ops_of_overlaps hA hB hab⟩

/-! ### Generated patchwork (`patchworkClosure`) -/

/-- The patchwork on `Ω` generated by a family `C : Set (Set Ω)`, defined as the intersection of
all patchworks containing `C`. -/
def patchworkClosure (C : Set (Set Ω)) : Set (Set Ω) :=
  ⋂₀ {P : Set (Set Ω) | C ⊆ P ∧ IsPatchwork P}

theorem patchworkClosure_def (C : Set (Set Ω)) :
    patchworkClosure C = ⋂₀ {P : Set (Set Ω) | C ⊆ P ∧ IsPatchwork P} :=
  Subset.antisymm (fun _ h ↦ h) (fun _ h ↦ h)

@[grind =]
theorem mem_patchworkClosure_iff {C : Set (Set Ω)} {A : Set Ω} :
    A ∈ patchworkClosure C ↔ ∀ P : Set (Set Ω), C ⊆ P → IsPatchwork P → A ∈ P :=
  ⟨fun h P hCP hP ↦ h P ⟨hCP, hP⟩, fun h P ⟨hCP, hP⟩ ↦ h P hCP hP⟩

/-- Every family `C` is contained in `patchworkClosure C`. -/
theorem subset_patchworkClosure (C : Set (Set Ω)) : C ⊆ patchworkClosure C :=
  fun _ hA _ hP ↦ hP.1 hA

/-- For any family `C : Set (Set Ω)`, `patchworkClosure C` is a patchwork. -/
theorem isPatchwork_patchworkClosure (C : Set (Set Ω)) : IsPatchwork (patchworkClosure C) :=
  isPatchwork_sInter fun _ hP ↦ hP.2

/-- `patchworkClosure C` is the smallest patchwork containing `C`. -/
theorem patchworkClosure_minimal {C P : Set (Set Ω)} (hCP : C ⊆ P) (hP : IsPatchwork P) :
    patchworkClosure C ⊆ P :=
  sInter_subset_of_mem ⟨hCP, hP⟩

/-- If `P` is already a patchwork, its patchwork closure equals `P`. -/
theorem IsPatchwork.patchworkClosure_eq {P : Set (Set Ω)} (hP : IsPatchwork P) :
    patchworkClosure P = P :=
  Subset.antisymm (patchworkClosure_minimal Subset.rfl hP) (subset_patchworkClosure P)

/-- `patchworkClosure` is monotone with respect to inclusion of set families. -/
theorem patchworkClosure_mono {C₁ C₂ : Set (Set Ω)} (h : C₁ ⊆ C₂) :
    patchworkClosure C₁ ⊆ patchworkClosure C₂ :=
  patchworkClosure_minimal (h.trans (subset_patchworkClosure C₂)) (isPatchwork_patchworkClosure C₂)

@[simp]
theorem patchworkClosure_idem (C : Set (Set Ω)) :
    patchworkClosure (patchworkClosure C) = patchworkClosure C :=
  (isPatchwork_patchworkClosure C).patchworkClosure_eq

@[simp]
theorem patchworkClosure_empty : patchworkClosure (∅ : Set (Set Ω)) = {∅, Set.univ} :=
  Subset.antisymm
    (patchworkClosure_minimal (empty_subset _) isPatchwork_pair_empty_univ)
    (by
      rintro A (rfl | rfl)
      · exact (isPatchwork_patchworkClosure ∅).empty_mem
      · exact (isPatchwork_patchworkClosure ∅).univ_mem)

/-- A family `C : Set (Set Ω)` has all its members order-convex under some linear order on `Ω` if
and only if `patchworkClosure C` has the same property. -/
theorem exists_linearOrder_ordConnected_patchworkClosure_iff (C : Set (Set Ω)) :
    (∃ l : LinearOrder Ω, ∀ A ∈ patchworkClosure C, @Set.OrdConnected Ω l.toPreorder A) ↔
      (∃ l : LinearOrder Ω, ∀ A ∈ C, @Set.OrdConnected Ω l.toPreorder A) :=
  ⟨fun ⟨l, hl⟩ ↦ ⟨l, fun A hA ↦ hl A (subset_patchworkClosure C hA)⟩,
    fun ⟨l, hl⟩ ↦ ⟨l, patchworkClosure_minimal
      (P := {A : Set Ω | @Set.OrdConnected Ω l.toPreorder A}) hl (isPatchwork_ordConnected l)⟩⟩

/-- `patchworkClosure C` admits a convex linear order if and only if `C` admits a convex linear
order. -/
theorem admitsConvexLinearOrder_patchworkClosure_iff (C : Set (Set Ω)) :
    AdmitsConvexLinearOrder (patchworkClosure C) ↔ AdmitsConvexLinearOrder C :=
  exists_linearOrder_ordConnected_patchworkClosure_iff C

/-- The patchwork generated by a finite family `C : Set (Set Ω)` of subsets of `Ω` is finite, as
it is contained in the finite Boolean algebra of subsets generated by `C`. -/
theorem finite_patchworkClosure {C : Set (Set Ω)} (hC : C.Finite) :
    (patchworkClosure C).Finite := by
  let prof : Ω → (C → Prop) := fun x A ↦ x ∈ A.1
  let M : Set (Set Ω) := range fun T : (C → Prop) → Prop ↦ {x : Ω | T (prof x)}
  have hCM : C ⊆ M := fun A hA ↦ ⟨fun f ↦ f ⟨A, hA⟩, rfl⟩
  have hM : IsPatchwork M := by
    refine ⟨⟨fun _ ↦ False, rfl⟩, ⟨fun _ ↦ True, rfl⟩, ?_⟩
    rintro _ ⟨T₁, rfl⟩ _ ⟨T₂, rfl⟩ -
    exact ⟨⟨fun g ↦ T₁ g ∧ T₂ g, rfl⟩, ⟨fun g ↦ T₁ g ∨ T₂ g, rfl⟩,
      ⟨fun g ↦ T₁ g ∧ ¬ T₂ g, rfl⟩⟩
  have hFinC : _root_.Finite C := hC
  exact (Set.finite_range fun T : (C → Prop) → Prop ↦ {x : Ω | T (prof x)}).subset
    (patchworkClosure_minimal hCM hM)

end Patchwork

end Papers.arxiv_2011_07399
