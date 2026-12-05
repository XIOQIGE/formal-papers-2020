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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2011_07399.AutonomousCohort

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Card

/-!
# Patchwork Adjacency Graphs and Connected Autonomous Decompositions

This module formalizes the middle part of Section 4 (lines 423–579) of
George M. Bergman, *A type of algebraic structure related to sets of intervals*
(`arXiv:2011.07399v1`), covering patchwork adjacency graphs, the connected autonomous union
characterization of `P`-sets and its uniqueness for non-autonomous sets, and the clique property
for autonomous sets with at least three autonomous neighbors. All results are proved under standard
Lean axioms.

## Main declarations

- `IsPatchworkAdjacent`, `isPatchworkAdjacent_def`, `isPatchworkAdjacent_iff`,
  `IsPatchworkAdjacent.mem_left`, `IsPatchworkAdjacent.mem_right`, `IsPatchworkAdjacent.disjoint`,
  `IsPatchworkAdjacent.union_mem`, `IsPatchworkAdjacent.symm`, `isPatchworkAdjacent_comm`,
  `patchworkAdjacencyGraph`, `patchworkAdjacencyGraph_def`, `patchworkAdjacencyGraph_adj`:
  patchwork adjacency and induced simple graphs.
- `leastAutonomousSuperset_eq_of_isPatchworkAutonomous_of_adjacent`,
  `pairwiseDisjoint_of_preconnected_autonomous`: cohort sharing and pairwise disjointness of
  preconnected autonomous families.
- `connected_maxAutonomousSubsets`, `connected_maxAutonomousSubsets_of_not_autonomous`,
  `mem_iff_exists_preconnected_autonomous`, `mem_iff_exists_connected_autonomous`,
  `eq_maxAutonomousSubsets_of_preconnected_autonomous`,
  `existsUnique_connected_autonomous_of_not_autonomous`: connected autonomous union
  characterization of `P`-sets and uniqueness for non-autonomous sets.
- `isPatchworkAdjacent_of_exists_third_autonomous_neighbor`,
  `isPatchworkAdjacent_of_three_autonomous_neighbors`, `ne_univ_of_three_autonomous_neighbors`,
  `mem_patchworkCohort_of_three_autonomous_neighbors`,
  `adj_of_reachable_of_three_autonomous_neighbors`: pairwise adjacency and clique connected
  component of an autonomous set with at least three autonomous neighbors.

## Source correspondence

- Source file: `main.tex` (`arXiv:2011.07399v1`), Section 4 (Convention 5, lines 423–579).
- Definition 9 (lines 431–439): `IsPatchworkAdjacent`, `patchworkAdjacencyGraph`.
- Lemma 10 and Remark (lines 449–534): `mem_iff_exists_preconnected_autonomous`,
  `mem_iff_exists_connected_autonomous`, `connected_maxAutonomousSubsets`,
  `connected_maxAutonomousSubsets_of_not_autonomous`,
  `eq_maxAutonomousSubsets_of_preconnected_autonomous`,
  `existsUnique_connected_autonomous_of_not_autonomous`.
- Lemma 11 (lines 541–578): `isPatchworkAdjacent_of_exists_third_autonomous_neighbor`,
  `isPatchworkAdjacent_of_three_autonomous_neighbors`, `ne_univ_of_three_autonomous_neighbors`,
  `mem_patchworkCohort_of_three_autonomous_neighbors`,
  `adj_of_reachable_of_three_autonomous_neighbors`.
-/

public section

namespace Papers.arxiv_2011_07399

open Set

/-! ### Patchwork adjacency and adjacency graphs -/

section AdjacencyGraph

variable {Ω : Type*}

/-- Two subsets `A, B : Set Ω` are adjacent in `P` if both belong to `P`, they are disjoint, and
their union `A ∪ B` also belongs to `P`. -/
def IsPatchworkAdjacent (P : Set (Set Ω)) (A B : Set Ω) : Prop :=
  A ∈ P ∧ B ∈ P ∧ Disjoint A B ∧ A ∪ B ∈ P

theorem isPatchworkAdjacent_def (P : Set (Set Ω)) (A B : Set Ω) :
    IsPatchworkAdjacent P A B = (A ∈ P ∧ B ∈ P ∧ Disjoint A B ∧ A ∪ B ∈ P) :=
  propext Iff.rfl

@[grind =]
theorem isPatchworkAdjacent_iff {P : Set (Set Ω)} {A B : Set Ω} :
    IsPatchworkAdjacent P A B ↔ A ∈ P ∧ B ∈ P ∧ Disjoint A B ∧ A ∪ B ∈ P :=
  Iff.rfl

/-- The left set in a patchwork-adjacent pair belongs to `P`. -/
theorem IsPatchworkAdjacent.mem_left {P : Set (Set Ω)} {A B : Set Ω}
    (h : IsPatchworkAdjacent P A B) : A ∈ P := h.1

/-- The right set in a patchwork-adjacent pair belongs to `P`. -/
theorem IsPatchworkAdjacent.mem_right {P : Set (Set Ω)} {A B : Set Ω}
    (h : IsPatchworkAdjacent P A B) : B ∈ P := h.2.1

/-- Patchwork-adjacent sets are disjoint. -/
theorem IsPatchworkAdjacent.disjoint {P : Set (Set Ω)} {A B : Set Ω}
    (h : IsPatchworkAdjacent P A B) : Disjoint A B := h.2.2.1

/-- The union of two patchwork-adjacent sets belongs to `P`. -/
theorem IsPatchworkAdjacent.union_mem {P : Set (Set Ω)} {A B : Set Ω}
    (h : IsPatchworkAdjacent P A B) : A ∪ B ∈ P := h.2.2.2

/-- Patchwork adjacency is symmetric. -/
theorem IsPatchworkAdjacent.symm {P : Set (Set Ω)} {A B : Set Ω}
    (h : IsPatchworkAdjacent P A B) : IsPatchworkAdjacent P B A :=
  ⟨h.mem_right, h.mem_left, h.disjoint.symm, union_comm A B ▸ h.union_mem⟩

/-- Symmetry equivalence for `IsPatchworkAdjacent`. -/
theorem isPatchworkAdjacent_comm {P : Set (Set Ω)} {A B : Set Ω} :
    IsPatchworkAdjacent P A B ↔ IsPatchworkAdjacent P B A :=
  ⟨IsPatchworkAdjacent.symm, IsPatchworkAdjacent.symm⟩

/-- A nonempty set cannot be patchwork-adjacent to itself. -/
theorem IsPatchworkAdjacent.ne_of_nonempty_left {P : Set (Set Ω)} {A B : Set Ω}
    (hA : A.Nonempty) (h : IsPatchworkAdjacent P A B) : A ≠ B := by
  obtain ⟨x, hx⟩ := hA
  rintro rfl
  exact Set.disjoint_left.mp h.disjoint hx hx

/-- If `B` is nonempty and `A` is patchwork-adjacent to `B`, then `A ≠ B`. -/
theorem IsPatchworkAdjacent.ne_of_nonempty_right {P : Set (Set Ω)} {A B : Set Ω}
    (hB : B.Nonempty) (h : IsPatchworkAdjacent P A B) : A ≠ B :=
  (h.symm.ne_of_nonempty_left hB).symm

/-- The simple graph on a family `F : Set (Set Ω)` in which two distinct sets are linked by an edge
if and only if they are adjacent in `P`. -/
def patchworkAdjacencyGraph (P : Set (Set Ω)) (F : Set (Set Ω)) : SimpleGraph F where
  Adj X Y := X ≠ Y ∧ IsPatchworkAdjacent P X.1 Y.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem patchworkAdjacencyGraph_def (P : Set (Set Ω)) (F : Set (Set Ω)) :
    patchworkAdjacencyGraph P F =
      { Adj := fun X Y ↦ X ≠ Y ∧ IsPatchworkAdjacent P X.1 Y.1
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  SimpleGraph.ext (by ext; rfl)

@[simp, grind =]
theorem patchworkAdjacencyGraph_adj {P : Set (Set Ω)} {F : Set (Set Ω)} {X Y : F} :
    (patchworkAdjacencyGraph P F).Adj X Y ↔ X ≠ Y ∧ IsPatchworkAdjacent P X.1 Y.1 :=
  Iff.rfl

private lemma ssubset_leastAutonomousSuperset_of_adjacent {P : Set (Set Ω)} (hP : IsPatchwork P)
    (hPfin : P.Finite) {U V : Set Ω} (hU : IsPatchworkAutonomous P U)
    (hV : IsPatchworkAutonomous P V) (hadj : IsPatchworkAdjacent P U V) :
    U ≠ Set.univ ∧ V ≠ Set.univ ∧ leastAutonomousSuperset P V ⊆ leastAutonomousSuperset P U := by
  have hUuniv : U ≠ Set.univ := fun hEq ↦
    let ⟨y, hy⟩ := hV.nonempty; Set.disjoint_left.mp hadj.disjoint (hEq ▸ trivial) hy
  have hVuniv : V ≠ Set.univ := fun hEq ↦
    let ⟨x, hx⟩ := hU.nonempty; Set.disjoint_left.mp hadj.disjoint hx (hEq ▸ trivial)
  obtain ⟨hBUAut, hUBU, _⟩ := leastAutonomousSuperset_spec hP hPfin hU.nonempty hUuniv
  obtain ⟨_, _, hBVMin⟩ := leastAutonomousSuperset_spec hP hPfin hV.nonempty hVuniv
  have hNotBUV : ¬ leastAutonomousSuperset P U ⊆ V := fun hBUV ↦
    let ⟨x, hx⟩ := hU.nonempty; Set.disjoint_left.mp hadj.disjoint hx (hBUV (hUBU.subset hx))
  have hVSubBU : V ⊆ leastAutonomousSuperset P U := by
    rcases hBUAut.disjoint_or_subset_or_subset_of_mem hadj.union_mem with hd | hBUuv | huvBU
    · obtain ⟨x, hx⟩ := hU.nonempty
      exact (Set.disjoint_left.mp hd (hUBU.subset hx) (Or.inl hx)).elim
    · rcases disjoint_or_subset_or_subset_of_isPatchworkAutonomous hBUAut hV with
        hdV | hBUV | hVBU
      · exact (hUBU.not_ge fun x hx ↦
          (hBUuv hx).resolve_right (Set.disjoint_left.mp hdV hx)).elim
      · exact (hNotBUV hBUV).elim
      · exact hVBU
    · exact subset_union_right.trans huvBU
  exact ⟨hUuniv, hVuniv, hBVMin hBUAut ⟨hVSubBU, hNotBUV⟩⟩

/-- In a finite patchwork `P`, any two adjacent autonomous sets `U` and `V` are proper subsets of
`Ω`, share the same least autonomous strict superset, and both belong to its cohort. -/
theorem leastAutonomousSuperset_eq_of_isPatchworkAutonomous_of_adjacent {P : Set (Set Ω)}
    (hP : IsPatchwork P) (hPfin : P.Finite) {U V : Set Ω}
    (hU : IsPatchworkAutonomous P U) (hV : IsPatchworkAutonomous P V)
    (hadj : IsPatchworkAdjacent P U V) :
    U ≠ Set.univ ∧ V ≠ Set.univ ∧
      leastAutonomousSuperset P U = leastAutonomousSuperset P V ∧
      U ∈ patchworkCohort P (leastAutonomousSuperset P U) ∧
      V ∈ patchworkCohort P (leastAutonomousSuperset P U) := by
  obtain ⟨hUuniv, hVuniv, hVU⟩ := ssubset_leastAutonomousSuperset_of_adjacent hP hPfin hU hV hadj
  obtain ⟨_, _, hUV⟩ := ssubset_leastAutonomousSuperset_of_adjacent hP hPfin hV hU hadj.symm
  have hEq : leastAutonomousSuperset P U = leastAutonomousSuperset P V := Subset.antisymm hUV hVU
  have hBUAut := isPatchworkAutonomous_leastAutonomousSuperset hP hPfin hU.nonempty hUuniv
  exact ⟨hUuniv, hVuniv, hEq,
    (mem_patchworkCohort_iff_eq_leastAutonomousSuperset hP hPfin hU hUuniv hBUAut).mpr rfl,
    (mem_patchworkCohort_iff_eq_leastAutonomousSuperset hP hPfin hV hVuniv hBUAut).mpr hEq⟩

private lemma leastAutonomousSuperset_eq_of_reachable_autonomous {P : Set (Set Ω)}
    (hP : IsPatchwork P) (hPfin : P.Finite) {F : Set (Set Ω)}
    (hF : ∀ X ∈ F, IsPatchworkAutonomous P X) {X Y : F}
    (hreach : (patchworkAdjacencyGraph P F).Reachable X Y) :
    leastAutonomousSuperset P X.1 = leastAutonomousSuperset P Y.1 := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
  induction hreach with
  | refl => rfl
  | @tail b c _ hadj ih =>
    exact ih.trans (leastAutonomousSuperset_eq_of_isPatchworkAutonomous_of_adjacent
      hP hPfin (hF b.1 b.2) (hF c.1 c.2) hadj.2).2.2.1

private lemma subset_patchworkCohort_of_preconnected_autonomous {P : Set (Set Ω)}
    (hP : IsPatchwork P) (hPfin : P.Finite) {F : Set (Set Ω)}
    (hF : ∀ X ∈ F, IsPatchworkAutonomous P X)
    (hconn : (patchworkAdjacencyGraph P F).Preconnected)
    {X₀ Y₀ : Set Ω} (hX₀ : X₀ ∈ F) (hY₀ : Y₀ ∈ F) (hne₀ : X₀ ≠ Y₀) :
    IsPatchworkAutonomous P (leastAutonomousSuperset P X₀) ∧
      F ⊆ patchworkCohort P (leastAutonomousSuperset P X₀) := by
  obtain ⟨W₀, hAdj₀⟩ := (hconn ⟨X₀, hX₀⟩ ⟨Y₀, hY₀⟩).nonempty_neighborSet_left
    (fun hEq ↦ hne₀ (congrArg Subtype.val hEq))
  obtain ⟨hX₀univ, _, _, _, _⟩ := leastAutonomousSuperset_eq_of_isPatchworkAutonomous_of_adjacent
    hP hPfin (hF X₀ hX₀) (hF W₀.1 W₀.2) hAdj₀.2
  have hBAut := isPatchworkAutonomous_leastAutonomousSuperset hP hPfin (hF X₀ hX₀).nonempty hX₀univ
  refine ⟨hBAut, fun X hX ↦ ?_⟩
  obtain ⟨Z, hZ, hXZ⟩ : ∃ Z ∈ F, X ≠ Z := by
    by_cases hXX₀ : X = X₀
    · exact ⟨Y₀, hY₀, hXX₀ ▸ hne₀⟩
    · exact ⟨X₀, hX₀, hXX₀⟩
  obtain ⟨W, hAdjXW⟩ := (hconn ⟨X, hX⟩ ⟨Z, hZ⟩).nonempty_neighborSet_left
    (fun hEq ↦ hXZ (congrArg Subtype.val hEq))
  obtain ⟨hXuniv, _, _, _, _⟩ := leastAutonomousSuperset_eq_of_isPatchworkAutonomous_of_adjacent
    hP hPfin (hF X hX) (hF W.1 W.2) hAdjXW.2
  have hEqB := leastAutonomousSuperset_eq_of_reachable_autonomous hP hPfin hF
    (hconn ⟨X₀, hX₀⟩ ⟨X, hX⟩)
  exact (mem_patchworkCohort_iff_eq_leastAutonomousSuperset hP hPfin (hF X hX) hXuniv hBAut).mpr
    hEqB

/-- Any family `F` of autonomous sets in a finite patchwork `P` whose adjacency graph is
preconnected consists of pairwise disjoint sets. -/
theorem pairwiseDisjoint_of_preconnected_autonomous {P : Set (Set Ω)} (hP : IsPatchwork P)
    (hPfin : P.Finite) {F : Set (Set Ω)} (hF : ∀ X ∈ F, IsPatchworkAutonomous P X)
    (hconn : (patchworkAdjacencyGraph P F).Preconnected) :
    F.PairwiseDisjoint id := by
  intro U hU V hV hne
  have hSub := (subset_patchworkCohort_of_preconnected_autonomous hP hPfin hF hconn hU hV hne).2
  exact pairwiseDisjoint_patchworkCohort P (leastAutonomousSuperset P U) (hSub hU) (hSub hV) hne

private lemma mem_of_preconnected_autonomous {P : Set (Set Ω)} (hP : IsPatchwork P)
    (hPfin : P.Finite) {F : Set (Set Ω)} (hF : ∀ X ∈ F, IsPatchworkAutonomous P X)
    (hconn : (patchworkAdjacencyGraph P F).Preconnected) :
    ⋃₀ F ∈ P := by
  have hFfin : F.Finite := hPfin.subset fun X hX ↦ (hF X hX).mem
  generalize hn : F.ncard = n
  induction n using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · simpa using hP.empty_mem
    · have hNeType : Nonempty F := hFne.to_subtype
      by_cases hSub : Subsingleton F
      · obtain ⟨X, hX⟩ := hFne
        have hEq : F = {X} := Subset.antisymm
          (fun Y hY ↦ congrArg Subtype.val (@Subsingleton.elim F hSub ⟨Y, hY⟩ ⟨X, hX⟩))
          (singleton_subset_iff.mpr hX)
        rw [hEq, sUnion_singleton]; exact (hF X hX).mem
      · have hNontriv : Nontrivial F := not_subsingleton_iff_nontrivial.mp hSub
        have hFinType : _root_.Finite F := hFfin
        have hGConn : (patchworkAdjacencyGraph P F).Connected := ⟨hconn⟩
        obtain ⟨b, hbConn⟩ :=
          hGConn.exists_connected_induce_compl_singleton_of_finite_nontrivial
        let F' : Set (Set Ω) := F \ {b.1}
        let hom : (patchworkAdjacencyGraph P F).induce ({b}ᶜ : Set F) →g
            patchworkAdjacencyGraph P F' :=
          { toFun := fun v ↦ ⟨v.1.1, v.1.2, fun hEq ↦ v.2 (Subtype.ext hEq)⟩
            map_rel' := fun {_ _} hadj ↦
              ⟨fun hEq ↦ hadj.1 (Subtype.ext (congrArg (·.1) hEq)), hadj.2⟩ }
        have hHomSurj : Function.Surjective hom := fun ⟨Y, hYF, hYb⟩ ↦
          ⟨⟨⟨Y, hYF⟩, fun hEq ↦ hYb (congrArg Subtype.val hEq)⟩, rfl⟩
        have hF'Conn : (patchworkAdjacencyGraph P F').Preconnected :=
          (hbConn.map hom hHomSurj).preconnected
        have hF'Card : F'.ncard < n :=
          hn ▸ ncard_lt_ncard ⟨sdiff_subset, fun hsub ↦ (hsub b.2).2 rfl⟩ hFfin
        have hF'Mem : ⋃₀ F' ∈ P :=
          ih _ hF'Card (fun X hX ↦ hF X hX.1) hF'Conn (hFfin.subset sdiff_subset) rfl
        obtain ⟨y, hyb⟩ := exists_ne b
        obtain ⟨c, hAdjbc⟩ := (hconn b y).nonempty_neighborSet_left hyb.symm
        have hcF' : c.1 ∈ F' := ⟨c.2, fun hEq ↦ hAdjbc.1.symm (Subtype.ext hEq)⟩
        have hDisj : F.PairwiseDisjoint id :=
          pairwiseDisjoint_of_preconnected_autonomous hP hPfin hF hconn
        have hUnionEq : ⋃₀ F' ∪ (b.1 ∪ c.1) = ⋃₀ F := by
          ext x
          simp only [mem_union, mem_sUnion, F', mem_sdiff, mem_singleton_iff]
          refine ⟨?_, fun ⟨Y, hYF, hxY⟩ ↦ ?_⟩
          · rintro (⟨Y, ⟨hYF, _⟩, hxY⟩ | hxb | hxc)
            · exact ⟨Y, hYF, hxY⟩
            · exact ⟨b.1, b.2, hxb⟩
            · exact ⟨c.1, c.2, hxc⟩
          · exact if hYb : Y = b.1 then Or.inr (Or.inl (hYb ▸ hxY))
              else Or.inl ⟨Y, ⟨hYF, hYb⟩, hxY⟩
        by_cases hAllc : ∀ d ∈ F', d = c.1
        · have hF'Eq : F' = {c.1} :=
            Subset.antisymm (fun d hd ↦ hAllc d hd) (singleton_subset_iff.mpr hcF')
          have hUBC : ⋃₀ F = b.1 ∪ c.1 := by
            rw [← hUnionEq, hF'Eq, sUnion_singleton]
            ext x; simp only [mem_union]; tauto
          exact hUBC ▸ hAdjbc.2.union_mem
        · push Not at hAllc
          obtain ⟨d, hdF', hdc⟩ := hAllc
          have hov : Overlaps (⋃₀ F') (b.1 ∪ c.1) := by
            rw [overlaps_iff]
            refine ⟨let ⟨x, hxc⟩ := (hF c.1 c.2).nonempty;
              ⟨x, mem_sUnion.mpr ⟨c.1, hcF', hxc⟩, Or.inr hxc⟩, ?_, ?_⟩
            · obtain ⟨z, hzd⟩ := (hF d hdF'.1).nonempty
              exact fun hsub ↦ (hsub (mem_sUnion.mpr ⟨d, hdF', hzd⟩)).elim
                (Set.disjoint_left.mp (hDisj hdF'.1 b.2 hdF'.2) hzd)
                (Set.disjoint_left.mp (hDisj hdF'.1 c.2 hdc) hzd)
            · obtain ⟨w, hwb⟩ := (hF b.1 b.2).nonempty
              intro hsub
              obtain ⟨Y, ⟨hYF, hYb⟩, hwY⟩ := mem_sUnion.mp (hsub (Or.inl hwb))
              exact Set.disjoint_left.mp (hDisj b.2 hYF (Ne.symm hYb)) hwb hwY
          exact hUnionEq ▸ hP.union_mem_of_overlaps hF'Mem hAdjbc.2.union_mem hov

private lemma reachable_of_preconnected_subset {P : Set (Set Ω)} {S F : Set (Set Ω)} (hSF : S ⊆ F)
    (hS : (patchworkAdjacencyGraph P S).Preconnected) {X Y : F} (hXS : X.1 ∈ S) (hYS : Y.1 ∈ S) :
    (patchworkAdjacencyGraph P F).Reachable X Y := by
  let hom : patchworkAdjacencyGraph P S →g patchworkAdjacencyGraph P F :=
    { toFun := fun v ↦ ⟨v.1, hSF v.2⟩
      map_rel' := fun {_ _} hadj ↦
        ⟨fun hEq ↦ hadj.1 (Subtype.ext (congrArg (·.1) hEq)), hadj.2⟩ }
  exact (hS ⟨X.1, hXS⟩ ⟨Y.1, hYS⟩).map hom

private lemma sUnion_inter_of_pairwiseDisjoint {K : Set (Set Ω)} (hDisj : K.PairwiseDisjoint id)
    {S₁ S₂ : Set (Set Ω)} (hS₁ : S₁ ⊆ K) (hS₂ : S₂ ⊆ K) :
    ⋃₀ (S₁ ∩ S₂) = ⋃₀ S₁ ∩ ⋃₀ S₂ := by
  refine Subset.antisymm
    (sUnion_subset fun M hM ↦ subset_inter (subset_sUnion_of_mem hM.1) (subset_sUnion_of_mem hM.2))
    fun x ⟨hx₁, hx₂⟩ ↦ ?_
  obtain ⟨M₁, hM₁, hxM₁⟩ := mem_sUnion.mp hx₁
  obtain ⟨M₂, hM₂, hxM₂⟩ := mem_sUnion.mp hx₂
  have hEq : M₁ = M₂ := by_contra fun hne ↦
    Set.disjoint_left.mp (hDisj (hS₁ hM₁) (hS₂ hM₂) hne) hxM₁ hxM₂
  exact mem_sUnion.mpr ⟨M₁, ⟨hM₁, hEq ▸ hM₂⟩, hxM₁⟩

private lemma sUnion_diff_of_pairwiseDisjoint {K : Set (Set Ω)} (hDisj : K.PairwiseDisjoint id)
    {S₁ S₂ : Set (Set Ω)} (hS₁ : S₁ ⊆ K) (hS₂ : S₂ ⊆ K) :
    ⋃₀ (S₁ \ S₂) = ⋃₀ S₁ \ ⋃₀ S₂ := by
  refine Subset.antisymm (sUnion_subset fun M hM x hxM ↦ ⟨mem_sUnion.mpr ⟨M, hM.1, hxM⟩, ?_⟩) ?_
  · rintro ⟨M', hM', hxM'⟩
    have hEq : M = M' := by_contra fun hne ↦
      Set.disjoint_left.mp (hDisj (hS₁ hM.1) (hS₂ hM') hne) hxM hxM'
    exact hM.2 (hEq ▸ hM')
  · rintro x ⟨hx₁, hxn₂⟩
    obtain ⟨M, hM, hxM⟩ := mem_sUnion.mp hx₁
    exact mem_sUnion.mpr ⟨M, ⟨hM, fun hM₂ ↦ hxn₂ (mem_sUnion.mpr ⟨M, hM₂, hxM⟩)⟩, hxM⟩

private lemma connected_of_split_with_two_le {P : Set (Set Ω)} (hP : IsPatchwork P)
    (hPfin : P.Finite) {A B A₁ A₂ : Set Ω} {F S₁ S₂ : Set (Set Ω)}
    (hA : A ∈ P) (hAB : A ⊂ B) (hB : leastAutonomousSuperset P A = B)
    (hFCoh : F ⊆ patchworkCohort P B) (hFU : ⋃₀ F = A) (hFUnion : S₁ ∪ S₂ = F)
    (hA₁P : A₁ ∈ P) (hA₁ne : A₁.Nonempty) (hA₁A : A₁ ⊂ A) (hUnion12 : A₁ ∪ A₂ = A)
    (hS₁Coh : S₁ ⊆ patchworkCohort P B) (hS₁U : ⋃₀ S₁ = A₁)
    (hS₁Max : maxAutonomousSubsets P A₁ = S₁)
    (hS₂Coh : S₂ ⊆ patchworkCohort P B) (hS₂U : ⋃₀ S₂ = A₂)
    (hS₁Conn : (patchworkAdjacencyGraph P S₁).Connected)
    (hS₂Conn : (patchworkAdjacencyGraph P S₂).Connected) (hS₁Two : 2 ≤ S₁.ncard)
    (ih : ∀ {D : Set Ω}, D ∈ P → D.Nonempty → (maxAutonomousSubsets P D).ncard < F.ncard →
      (patchworkAdjacencyGraph P (maxAutonomousSubsets P D)).Connected) :
    (patchworkAdjacencyGraph P F).Connected := by
  have hCohDisj : (patchworkCohort P B).PairwiseDisjoint id := pairwiseDisjoint_patchworkCohort P B
  have hA₁Naut : ¬ IsPatchworkAutonomous P A₁ := fun hAut ↦ by
    rw [hAut.maxAutonomousSubsets_eq_singleton] at hS₁Max
    rw [← hS₁Max, ncard_singleton] at hS₁Two; omega
  have hexOv : ∃ C ∈ P, Overlaps A₁ C := by
    by_contra! hno
    exact hA₁Naut (isPatchworkAutonomous_iff.mpr ⟨hA₁P, hA₁ne, fun C hC ↦ hno C hC⟩)
  obtain ⟨C, hC, hov⟩ := hexOv
  have hB₁Eq : leastAutonomousSuperset P A₁ = B := by
    obtain ⟨⟨M₀, hM₀⟩⟩ := hS₁Conn.nonempty
    have hM₀Coh : M₀ ∈ patchworkCohort P B := hS₁Coh hM₀
    have hM₀Aut : IsPatchworkAutonomous P M₀ := isPatchworkAutonomous_of_mem_patchworkCohort hM₀Coh
    have hM₀univ : M₀ ≠ Set.univ := ne_univ_of_mem_patchworkCohort hM₀Coh
    have hA₁univ : A₁ ≠ Set.univ := fun hEq ↦ (hEq ▸ hA₁A.trans hAB).not_ge (subset_univ _)
    have hAuniv : A ≠ Set.univ := fun hEq ↦ (hEq ▸ hAB).not_ge (subset_univ _)
    have hBAut : IsPatchworkAutonomous P B :=
      hB ▸ isPatchworkAutonomous_leastAutonomousSuperset hP hPfin (hA₁ne.mono hA₁A.subset) hAuniv
    have hBM₀ : B = leastAutonomousSuperset P M₀ :=
      (mem_patchworkCohort_iff_eq_leastAutonomousSuperset hP hPfin hM₀Aut hM₀univ hBAut).mp hM₀Coh
    have hM₀A₁ : M₀ ⊂ A₁ := ⟨hS₁U ▸ subset_sUnion_of_mem hM₀, fun hEq ↦
      hA₁Naut (Subset.antisymm (hS₁U ▸ subset_sUnion_of_mem hM₀) hEq ▸ hM₀Aut)⟩
    obtain ⟨hL₁Aut, hA₁L₁, hL₁Min⟩ := leastAutonomousSuperset_spec hP hPfin hA₁ne hA₁univ
    obtain ⟨_, _, hLM₀Min⟩ := leastAutonomousSuperset_spec hP hPfin hM₀Aut.nonempty hM₀univ
    exact Subset.antisymm (hL₁Min hBAut (hA₁A.trans hAB))
      (hBM₀ ▸ hLM₀Min hL₁Aut (hM₀A₁.trans hA₁L₁))
  have hBCEq : leastAutonomousSuperset P C = B :=
    (leastAutonomousSuperset_eq_of_overlaps hP hPfin hA₁P hC hov).trans hB₁Eq
  let SC : Set (Set Ω) := maxAutonomousSubsets P C
  have hSCCoh : SC ⊆ patchworkCohort P B :=
    hBCEq ▸ maxAutonomousSubsets_subset_patchworkCohort hP hPfin hC
      hov.nonempty_right hov.ne_univ_right
  have hSCU : ⋃₀ SC = C := (eq_sUnion_maxAutonomousSubsets hP hPfin hC).2
  have hFFin : F.Finite := hPfin.subset fun X hX ↦ mem_of_mem_patchworkCohort (hFCoh hX)
  suffices hBridge : ∃ S₃ ⊆ F, S₃ ⊂ F ∧ ⋃₀ S₃ ∈ P ∧
      (S₁ ∩ S₃).Nonempty ∧ (S₂ ∩ S₃).Nonempty by
    obtain ⟨S₃, hS₃F, hS₃Ssub, hU₃P, ⟨M₁, hM₁S₁, hM₁S₃⟩, ⟨M₂, hM₂S₂, hM₂S₃⟩⟩ := hBridge
    have hU₃ne : (⋃₀ S₃).Nonempty :=
      (nonempty_of_mem_patchworkCohort (hS₁Coh hM₁S₁)).mono (subset_sUnion_of_mem hM₁S₃)
    have hS₃Max : maxAutonomousSubsets P (⋃₀ S₃) = S₃ :=
      maxAutonomousSubsets_eq_of_subset_patchworkCohort (hS₃F.trans hFCoh)
        (lt_of_le_of_lt (sUnion_mono hS₃F) (hFU.symm ▸ hAB))
    have hS₃Conn := hS₃Max ▸ ih hU₃P hU₃ne (hS₃Max.symm ▸ ncard_lt_ncard hS₃Ssub hFFin)
    have hS₁F : S₁ ⊆ F := hFUnion ▸ subset_union_left
    have hS₂F : S₂ ⊆ F := hFUnion ▸ subset_union_right
    refine { preconnected := fun X Y ↦ ?_, nonempty := ⟨⟨M₁, hS₁F hM₁S₁⟩⟩ }
    have hReach : ∀ Z : F, (patchworkAdjacencyGraph P F).Reachable Z ⟨M₁, hS₁F hM₁S₁⟩ := fun Z ↦
      (hFUnion ▸ Z.2 : Z.1 ∈ S₁ ∪ S₂).elim
        (fun hZ₁ ↦ reachable_of_preconnected_subset hS₁F hS₁Conn.preconnected hZ₁ hM₁S₁)
        (fun hZ₂ ↦ (reachable_of_preconnected_subset
            (Y := ⟨M₂, hS₂F hM₂S₂⟩) hS₂F hS₂Conn.preconnected hZ₂ hM₂S₂).trans
          (reachable_of_preconnected_subset hS₃F hS₃Conn.preconnected hM₂S₃ hM₁S₃))
    exact (hReach X).trans (hReach Y).symm
  by_cases hMeet2 : (A₂ ∩ C).Nonempty
  · refine ⟨F ∩ SC, inter_subset_left, ⟨inter_subset_left, fun hsub ↦ ?_⟩, ?_, ?_, ?_⟩
    · obtain ⟨y, hy₁, hynC⟩ := hov.diff_nonempty_left
      exact hynC (hSCU ▸ sUnion_mono inter_subset_right (sUnion_mono hsub (hFU.symm ▸ hA₁A.1 hy₁)))
    · rw [sUnion_inter_of_pairwiseDisjoint hCohDisj hFCoh hSCCoh, hFU, hSCU]
      exact hP.inter_mem hA hC
    · obtain ⟨x₁, hx₁⟩ := hov.nonempty_inter
      rw [← hS₁U, ← hSCU, ← sUnion_inter_of_pairwiseDisjoint hCohDisj hS₁Coh hSCCoh] at hx₁
      obtain ⟨M₁, ⟨hM₁S₁, hM₁SC⟩, _⟩ := mem_sUnion.mp hx₁
      exact ⟨M₁, hM₁S₁, hFUnion ▸ Or.inl hM₁S₁, hM₁SC⟩
    · obtain ⟨x₂, hx₂⟩ := hMeet2
      rw [← hS₂U, ← hSCU, ← sUnion_inter_of_pairwiseDisjoint hCohDisj hS₂Coh hSCCoh] at hx₂
      obtain ⟨M₂, ⟨hM₂S₂, hM₂SC⟩, _⟩ := mem_sUnion.mp hx₂
      exact ⟨M₂, hM₂S₂, hFUnion ▸ Or.inr hM₂S₂, hM₂SC⟩
  · have hDisj2C : Disjoint A₂ C :=
      disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hMeet2)
    have hovAC : Overlaps A C := by
      rw [overlaps_iff]
      refine ⟨hov.nonempty_inter.mono (inter_subset_inter_left C hA₁A.subset),
        fun hAC ↦ hov.not_subset_left (hA₁A.subset.trans hAC), fun hCA ↦ ?_⟩
      refine hov.not_subset_right fun x hxC ↦ ?_
      exact (hUnion12 ▸ hCA hxC : x ∈ A₁ ∪ A₂).resolve_right
        fun hx₂ ↦ Set.disjoint_left.mp hDisj2C hx₂ hxC
    refine ⟨F \ SC, sdiff_subset, ⟨sdiff_subset, fun hsub ↦ ?_⟩, ?_, ?_, ?_⟩
    · obtain ⟨x₁, hx₁A₁, hx₁C⟩ := hov.nonempty_inter
      have hx₁Diff : x₁ ∈ A \ C := by
        rw [← hFU, ← hSCU, ← sUnion_diff_of_pairwiseDisjoint hCohDisj hFCoh hSCCoh]
        exact sUnion_mono hsub (hFU.symm ▸ hA₁A.subset hx₁A₁)
      exact hx₁Diff.2 hx₁C
    · rw [sUnion_diff_of_pairwiseDisjoint hCohDisj hFCoh hSCCoh, hFU, hSCU]
      exact hP.diff_mem_of_overlaps hA hC hovAC
    · obtain ⟨y₁, hy₁⟩ := hov.diff_nonempty_left
      rw [← hS₁U, ← hSCU, ← sUnion_diff_of_pairwiseDisjoint hCohDisj hS₁Coh hSCCoh] at hy₁
      obtain ⟨M₁, ⟨hM₁S₁, hM₁nSC⟩, _⟩ := mem_sUnion.mp hy₁
      exact ⟨M₁, hM₁S₁, hFUnion ▸ Or.inl hM₁S₁, hM₁nSC⟩
    · obtain ⟨⟨M₂, hM₂S₂⟩⟩ := hS₂Conn.nonempty
      refine ⟨M₂, hM₂S₂, hFUnion ▸ Or.inr hM₂S₂, fun hM₂SC ↦ ?_⟩
      obtain ⟨z, hz⟩ := nonempty_of_mem_patchworkCohort (hS₂Coh hM₂S₂)
      exact Set.disjoint_left.mp hDisj2C
        (hS₂U ▸ subset_sUnion_of_mem hM₂S₂ hz) (hSCU ▸ subset_sUnion_of_mem hM₂SC hz)

private lemma connected_step_of_not_autonomous {P : Set (Set Ω)} (hP : IsPatchwork P)
    (hPfin : P.Finite) {A : Set Ω} (hA : A ∈ P) (hAne : A.Nonempty)
    (hAnaut : ¬ IsPatchworkAutonomous P A)
    (ih : ∀ {D : Set Ω}, D ∈ P → D.Nonempty →
      (maxAutonomousSubsets P D).ncard < (maxAutonomousSubsets P A).ncard →
      (patchworkAdjacencyGraph P (maxAutonomousSubsets P D)).Connected) :
    (patchworkAdjacencyGraph P (maxAutonomousSubsets P A)).Connected := by
  have hAuniv : A ≠ Set.univ := fun hEq ↦
    hAnaut (hEq ▸ hP.isPatchworkAutonomous_univ_iff.mpr (hEq ▸ hAne))
  let B : Set Ω := leastAutonomousSuperset P A
  have hAB : A ⊂ B := ssubset_leastAutonomousSuperset hP hPfin hAne hAuniv
  have hFCoh : maxAutonomousSubsets P A ⊆ patchworkCohort P B :=
    maxAutonomousSubsets_subset_patchworkCohort hP hPfin hA hAne hAuniv
  have hFU : ⋃₀ maxAutonomousSubsets P A = A := (eq_sUnion_maxAutonomousSubsets hP hPfin hA).2
  have hFFin : (maxAutonomousSubsets P A).Finite :=
    hPfin.subset fun X hX ↦ mem_of_mem_maxAutonomousSubsets hX
  obtain ⟨A₁, A₂, hA₁P, hA₂P, hA₁A, hA₂A, hDisj12, hUnion12,
    ⟨S₁, hS₁Coh, hS₁U⟩, ⟨S₂, hS₂Coh, hS₂U⟩⟩ :=
      exists_disjoint_proper_union_of_not_autonomous hP hPfin hA hAne hAnaut
  have hA₁ne : A₁.Nonempty := by_contra fun hE ↦
    hA₂A.ne ((not_nonempty_iff_eq_empty.mp hE ▸ hUnion12).symm ▸ empty_union A₂).symm
  have hA₂ne : A₂.Nonempty := by_contra fun hE ↦
    hA₁A.ne ((not_nonempty_iff_eq_empty.mp hE ▸ hUnion12).symm ▸ union_empty A₁).symm
  have hS₁Max : maxAutonomousSubsets P A₁ = S₁ :=
    hS₁U ▸ maxAutonomousSubsets_eq_of_subset_patchworkCohort hS₁Coh (hS₁U.symm ▸ hA₁A.trans hAB)
  have hS₂Max : maxAutonomousSubsets P A₂ = S₂ :=
    hS₂U ▸ maxAutonomousSubsets_eq_of_subset_patchworkCohort hS₂Coh (hS₂U.symm ▸ hA₂A.trans hAB)
  have hFUnion : S₁ ∪ S₂ = maxAutonomousSubsets P A := by
    have hU : ⋃₀ (S₁ ∪ S₂) = A := by rw [sUnion_union, hS₁U, hS₂U, hUnion12]
    exact (hU ▸ maxAutonomousSubsets_eq_of_subset_patchworkCohort
      (union_subset hS₁Coh hS₂Coh) (hU.symm ▸ hAB)).symm
  have hDisjS : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun M hM₁ hM₂ ↦
    let ⟨x, hx⟩ := nonempty_of_mem_patchworkCohort (hS₁Coh hM₁)
    Set.disjoint_left.mp hDisj12 (hS₁U ▸ subset_sUnion_of_mem hM₁ hx)
      (hS₂U ▸ subset_sUnion_of_mem hM₂ hx)
  have hS₁Ssub : S₁ ⊂ maxAutonomousSubsets P A := ⟨hFUnion ▸ subset_union_left, fun hsub ↦
    let ⟨_, hx⟩ := hA₂ne; let ⟨M₂, hM₂, _⟩ := mem_sUnion.mp (hS₂U ▸ hx)
    Set.disjoint_left.mp hDisjS (hsub (hFUnion ▸ Or.inr hM₂)) hM₂⟩
  have hS₂Ssub : S₂ ⊂ maxAutonomousSubsets P A := ⟨hFUnion ▸ subset_union_right, fun hsub ↦
    let ⟨_, hx⟩ := hA₁ne; let ⟨M₁, hM₁, _⟩ := mem_sUnion.mp (hS₁U ▸ hx)
    Set.disjoint_left.mp hDisjS hM₁ (hsub (hFUnion ▸ Or.inl hM₁))⟩
  have hS₁Conn : (patchworkAdjacencyGraph P S₁).Connected :=
    hS₁Max ▸ ih hA₁P hA₁ne (hS₁Max.symm ▸ ncard_lt_ncard hS₁Ssub hFFin)
  have hS₂Conn : (patchworkAdjacencyGraph P S₂).Connected :=
    hS₂Max ▸ ih hA₂P hA₂ne (hS₂Max.symm ▸ ncard_lt_ncard hS₂Ssub hFFin)
  by_cases hTwo1 : 2 ≤ S₁.ncard
  · exact connected_of_split_with_two_le hP hPfin hA hAB rfl hFCoh hFU hFUnion
      hA₁P hA₁ne hA₁A hUnion12 hS₁Coh hS₁U hS₁Max hS₂Coh hS₂U hS₁Conn hS₂Conn hTwo1 ih
  · by_cases hTwo2 : 2 ≤ S₂.ncard
    · exact connected_of_split_with_two_le hP hPfin hA hAB rfl hFCoh hFU
        (union_comm S₂ S₁ ▸ hFUnion) hA₂P hA₂ne hA₂A (union_comm A₂ A₁ ▸ hUnion12)
        hS₂Coh hS₂U hS₂Max hS₁Coh hS₁U hS₂Conn hS₁Conn hTwo2 ih
    · obtain ⟨⟨M₁₀, hM₁₀⟩⟩ := hS₁Conn.nonempty
      obtain ⟨⟨M₂₀, hM₂₀⟩⟩ := hS₂Conn.nonempty
      obtain ⟨M₁, rfl⟩ := ncard_eq_one.mp (le_antisymm (Nat.lt_succ_iff.mp (not_le.mp hTwo1))
        ((ncard_pos (hFFin.subset hS₁Ssub.subset)).mpr ⟨M₁₀, hM₁₀⟩))
      obtain ⟨M₂, rfl⟩ := ncard_eq_one.mp (le_antisymm (Nat.lt_succ_iff.mp (not_le.mp hTwo2))
        ((ncard_pos (hFFin.subset hS₂Ssub.subset)).mpr ⟨M₂₀, hM₂₀⟩))
      rw [sUnion_singleton] at hS₁U hS₂U
      have hM₁F : M₁ ∈ maxAutonomousSubsets P A := hFUnion ▸ Or.inl rfl
      have hM₂F : M₂ ∈ maxAutonomousSubsets P A := hFUnion ▸ Or.inr rfl
      have hNeM : (⟨M₁, hM₁F⟩ : maxAutonomousSubsets P A) ≠ ⟨M₂, hM₂F⟩ := fun hEq ↦ by
        have hM₁₂ : M₁ = M₂ := congrArg Subtype.val hEq
        exact Set.disjoint_left.mp hDisjS rfl (hM₁₂.symm ▸ rfl)
      have hAdjM : (patchworkAdjacencyGraph P (maxAutonomousSubsets P A)).Adj
          ⟨M₁, hM₁F⟩ ⟨M₂, hM₂F⟩ :=
        ⟨hNeM, hS₁U ▸ hA₁P, hS₂U ▸ hA₂P, hS₁U.symm ▸ hS₂U.symm ▸ hDisj12,
          hS₁U.symm ▸ hS₂U.symm ▸ hUnion12.symm ▸ hA⟩
      refine { preconnected := ?_, nonempty := ⟨⟨M₁, hM₁F⟩⟩ }
      rintro ⟨X, hX⟩ ⟨Y, hY⟩
      have hXPair : X ∈ ({M₁} : Set (Set Ω)) ∪ {M₂} := hFUnion.symm ▸ hX
      have hYPair : Y ∈ ({M₁} : Set (Set Ω)) ∪ {M₂} := hFUnion.symm ▸ hY
      rcases hXPair with rfl | rfl <;> rcases hYPair with rfl | rfl
      · exact .rfl
      · exact hAdjM.reachable
      · exact hAdjM.symm.reachable
      · exact .rfl

/-- In a finite patchwork `P`, for every nonempty `P`-set `A`, the adjacency graph on
`maxAutonomousSubsets P A` is connected. -/
theorem connected_maxAutonomousSubsets {P : Set (Set Ω)} (hP : IsPatchwork P) (hPfin : P.Finite)
    {A : Set Ω} (hA : A ∈ P) (hAne : A.Nonempty) :
    (patchworkAdjacencyGraph P (maxAutonomousSubsets P A)).Connected := by
  generalize hn : (maxAutonomousSubsets P A).ncard = n
  induction n using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    by_cases hAut : IsPatchworkAutonomous P A
    · rw [hAut.maxAutonomousSubsets_eq_singleton]
      exact SimpleGraph.Connected.of_subsingleton
    · exact connected_step_of_not_autonomous hP hPfin hA hAne hAut
        fun hDP hDne hDCard ↦ ih _ (hn ▸ hDCard) hDP hDne rfl

/-- Specialization of `connected_maxAutonomousSubsets` to nonempty non-autonomous `P`-sets,
whose `maxAutonomousSubsets P A` forms a connected subfamily of
`patchworkCohort P (leastAutonomousSuperset P A)`. -/
theorem connected_maxAutonomousSubsets_of_not_autonomous {P : Set (Set Ω)} (hP : IsPatchwork P)
    (hPfin : P.Finite) {A : Set Ω} (hA : A ∈ P) (hAne : A.Nonempty)
    (hAnaut : ¬ IsPatchworkAutonomous P A) :
    (patchworkAdjacencyGraph P (maxAutonomousSubsets P A)).Connected :=
  connected_step_of_not_autonomous hP hPfin hA hAne hAnaut
    fun hDP hDne _ ↦ connected_maxAutonomousSubsets hP hPfin hDP hDne

/-- In a finite patchwork `P`, a subset `A : Set Ω` belongs to `P` if and only if `A` is the union
of a family of autonomous sets whose adjacency graph is preconnected. -/
theorem mem_iff_exists_preconnected_autonomous {P : Set (Set Ω)} (hP : IsPatchwork P)
    (hPfin : P.Finite) {A : Set Ω} :
    A ∈ P ↔ ∃ F : Set (Set Ω), (∀ X ∈ F, IsPatchworkAutonomous P X) ∧
      ⋃₀ F = A ∧ (patchworkAdjacencyGraph P F).Preconnected := by
  refine ⟨fun hA ↦ ?_,
    fun ⟨F, hF, hU, hConn⟩ ↦ hU ▸ mem_of_preconnected_autonomous hP hPfin hF hConn⟩
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨∅, fun _ h ↦ h.elim, sUnion_empty, fun u ↦ u.2.elim⟩
  · exact ⟨maxAutonomousSubsets P A,
      fun _ hX ↦ isPatchworkAutonomous_of_mem_maxAutonomousSubsets hX,
      (eq_sUnion_maxAutonomousSubsets hP hPfin hA).2,
      (connected_maxAutonomousSubsets hP hPfin hA hAne).preconnected⟩

/-- In a finite patchwork `P`, a nonempty subset `A : Set Ω` belongs to `P` if and only if `A` is
the union of a family of autonomous sets whose adjacency graph is connected. -/
theorem mem_iff_exists_connected_autonomous {P : Set (Set Ω)} (hP : IsPatchwork P)
    (hPfin : P.Finite) {A : Set Ω} (hAne : A.Nonempty) :
    A ∈ P ↔ ∃ F : Set (Set Ω), (∀ X ∈ F, IsPatchworkAutonomous P X) ∧
      ⋃₀ F = A ∧ (patchworkAdjacencyGraph P F).Connected := by
  refine ⟨fun hA ↦ ⟨maxAutonomousSubsets P A,
    fun _ hX ↦ isPatchworkAutonomous_of_mem_maxAutonomousSubsets hX,
    (eq_sUnion_maxAutonomousSubsets hP hPfin hA).2,
    connected_maxAutonomousSubsets hP hPfin hA hAne⟩,
    fun ⟨F, hF, hU, hConn⟩ ↦ hU ▸ mem_of_preconnected_autonomous hP hPfin hF hConn.preconnected⟩

/-- In a finite patchwork `P`, if `A : Set Ω` is not autonomous, then `maxAutonomousSubsets P A`
is the unique autonomous family `F` with union `A` whose adjacency graph is preconnected. -/
theorem eq_maxAutonomousSubsets_of_preconnected_autonomous {P : Set (Set Ω)} (hP : IsPatchwork P)
    (hPfin : P.Finite) {A : Set Ω} (hAnaut : ¬ IsPatchworkAutonomous P A) {F : Set (Set Ω)}
    (hF : ∀ X ∈ F, IsPatchworkAutonomous P X) (hU : ⋃₀ F = A)
    (hConn : (patchworkAdjacencyGraph P F).Preconnected) :
    F = maxAutonomousSubsets P A := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨X₀, hX₀⟩
  · subst hU; simp
  · obtain ⟨Y₀, hY₀, hne₀⟩ : ∃ Y₀ ∈ F, X₀ ≠ Y₀ := by
      by_contra! hAll
      have hFEq : F = {X₀} :=
        Subset.antisymm (fun Y hY ↦ (hAll Y hY).symm) (singleton_subset_iff.mpr hX₀)
      rw [hFEq, sUnion_singleton] at hU; exact hAnaut (hU ▸ hF X₀ hX₀)
    obtain ⟨hBAut, hFCoh⟩ :=
      subset_patchworkCohort_of_preconnected_autonomous hP hPfin hF hConn hX₀ hY₀ hne₀
    have hUBSub : ⋃₀ F ⊆ leastAutonomousSuperset P X₀ :=
      (sUnion_mono hFCoh).trans (sUnion_patchworkCohort_subset P _)
    have hUB : ⋃₀ F ⊂ leastAutonomousSuperset P X₀ := ⟨hUBSub, fun hBEq ↦ by
      have hABEq : A = leastAutonomousSuperset P X₀ := hU.symm.trans (Subset.antisymm hUBSub hBEq)
      exact hAnaut (hABEq ▸ hBAut)⟩
    exact (hU ▸ maxAutonomousSubsets_eq_of_subset_patchworkCohort hFCoh hUB).symm

/-- In a finite patchwork `P`, every nonempty non-autonomous member `A ∈ P` admits a unique
autonomous family `F` with union `A` and connected adjacency graph, namely
`maxAutonomousSubsets P A`. -/
theorem existsUnique_connected_autonomous_of_not_autonomous {P : Set (Set Ω)} (hP : IsPatchwork P)
    (hPfin : P.Finite) {A : Set Ω} (hA : A ∈ P) (hAne : A.Nonempty)
    (hAnaut : ¬ IsPatchworkAutonomous P A) :
    ∃! F : Set (Set Ω), (∀ X ∈ F, IsPatchworkAutonomous P X) ∧
      ⋃₀ F = A ∧ (patchworkAdjacencyGraph P F).Connected :=
  ⟨maxAutonomousSubsets P A,
    ⟨fun _ hX ↦ isPatchworkAutonomous_of_mem_maxAutonomousSubsets hX,
      (eq_sUnion_maxAutonomousSubsets hP hPfin hA).2,
      connected_maxAutonomousSubsets_of_not_autonomous hP hPfin hA hAne hAnaut⟩,
    fun _ ⟨hF, hU, hConn⟩ ↦
      eq_maxAutonomousSubsets_of_preconnected_autonomous hP hPfin hAnaut hF hU hConn.preconnected⟩

end AdjacencyGraph

/-! ### Branching in the cohort adjacency graph -/

section ThreeAutonomousNeighbors

variable {Ω : Type*}

private lemma not_subset_of_autonomous_neighbors_ne {P : Set (Set Ω)} {A C C' : Set Ω}
    (hA : IsPatchworkAutonomous P A) (hC : IsPatchworkAutonomous P C)
    (hC' : IsPatchworkAutonomous P C') (hne : C ≠ C')
    (hadjC : IsPatchworkAdjacent P A C) (hadjC' : IsPatchworkAdjacent P A C') :
    ¬ C ⊆ C' := fun hCC' ↦
  hC'.not_overlaps hadjC.union_mem (overlaps_iff.mpr
    ⟨let ⟨x, hxC⟩ := hC.nonempty; ⟨x, hCC' hxC, Or.inr hxC⟩,
      fun hsub ↦ hne (Subset.antisymm hCC' fun _ hyC' ↦
        (hsub hyC').resolve_left (Set.disjoint_right.mp hadjC'.disjoint hyC')),
      let ⟨_, hxA⟩ := hA.nonempty
      fun hsub ↦ Set.disjoint_left.mp hadjC'.disjoint hxA (hsub (Or.inl hxA))⟩)

private lemma disjoint_of_autonomous_neighbors_ne {P : Set (Set Ω)} {A C C' : Set Ω}
    (hA : IsPatchworkAutonomous P A) (hC : IsPatchworkAutonomous P C)
    (hC' : IsPatchworkAutonomous P C') (hne : C ≠ C')
    (hadjC : IsPatchworkAdjacent P A C) (hadjC' : IsPatchworkAdjacent P A C') :
    Disjoint C C' := by
  rcases disjoint_or_subset_or_subset_of_isPatchworkAutonomous hC hC' with hd | hCC' | hC'C
  · exact hd
  · exact (not_subset_of_autonomous_neighbors_ne hA hC hC' hne hadjC hadjC' hCC').elim
  · exact (not_subset_of_autonomous_neighbors_ne hA hC' hC hne.symm hadjC' hadjC hC'C).elim

/-- In any patchwork `P`, if an autonomous set `A` is adjacent to three pairwise distinct
autonomous sets `C`, `C'`, and `C''`, then `C` and `C'` are adjacent to one another. -/
theorem isPatchworkAdjacent_of_exists_third_autonomous_neighbor {P : Set (Set Ω)}
    (hP : IsPatchwork P) {A C C' C'' : Set Ω} (hA : IsPatchworkAutonomous P A)
    (hC : IsPatchworkAutonomous P C) (hC' : IsPatchworkAutonomous P C')
    (hC'' : IsPatchworkAutonomous P C'') (hne : C ≠ C') (hne1 : C'' ≠ C) (hne2 : C'' ≠ C')
    (hadjC : IsPatchworkAdjacent P A C) (hadjC' : IsPatchworkAdjacent P A C')
    (hadjC'' : IsPatchworkAdjacent P A C'') :
    IsPatchworkAdjacent P C C' := by
  have hDisjCC' := disjoint_of_autonomous_neighbors_ne hA hC hC' hne hadjC hadjC'
  have hDisjCC'' := disjoint_of_autonomous_neighbors_ne hA hC hC'' hne1.symm hadjC hadjC''
  have hDisjC'C'' := disjoint_of_autonomous_neighbors_ne hA hC' hC'' hne2.symm hadjC' hadjC''
  have hov1 : Overlaps (A ∪ C) (A ∪ C') := by
    rw [overlaps_iff]
    refine ⟨let ⟨x, hxA⟩ := hA.nonempty; ⟨x, Or.inl hxA, Or.inl hxA⟩, ?_, ?_⟩
    · obtain ⟨y, hyC⟩ := hC.nonempty
      exact fun hsub ↦ (hsub (Or.inr hyC)).elim
        (Set.disjoint_right.mp hadjC.disjoint hyC) (Set.disjoint_left.mp hDisjCC' hyC)
    · obtain ⟨y, hyC'⟩ := hC'.nonempty
      exact fun hsub ↦ (hsub (Or.inr hyC')).elim
        (Set.disjoint_right.mp hadjC'.disjoint hyC') (Set.disjoint_right.mp hDisjCC' hyC')
  have hUnion3Mem : (A ∪ C) ∪ (A ∪ C') ∈ P :=
    hP.union_mem_of_overlaps hadjC.union_mem hadjC'.union_mem hov1
  have hov2 : Overlaps ((A ∪ C) ∪ (A ∪ C')) (A ∪ C'') := by
    rw [overlaps_iff]
    refine ⟨let ⟨x, hxA⟩ := hA.nonempty; ⟨x, Or.inl (Or.inl hxA), Or.inl hxA⟩, ?_, ?_⟩
    · obtain ⟨y, hyC⟩ := hC.nonempty
      exact fun hsub ↦ (hsub (Or.inl (Or.inr hyC))).elim
        (Set.disjoint_right.mp hadjC.disjoint hyC) (Set.disjoint_left.mp hDisjCC'' hyC)
    · obtain ⟨z, hzC''⟩ := hC''.nonempty
      refine fun hsub ↦ (hsub (Or.inr hzC'')).elim (fun hAC ↦ hAC.elim
        (Set.disjoint_right.mp hadjC''.disjoint hzC'') (Set.disjoint_right.mp hDisjCC'' hzC''))
        (fun hAC' ↦ hAC'.elim
          (Set.disjoint_right.mp hadjC''.disjoint hzC'') (Set.disjoint_right.mp hDisjC'C'' hzC''))
  have hDiffMem : ((A ∪ C) ∪ (A ∪ C')) \ (A ∪ C'') ∈ P :=
    hP.diff_mem_of_overlaps hUnion3Mem hadjC''.union_mem hov2
  have hDiffEq : ((A ∪ C) ∪ (A ∪ C')) \ (A ∪ C'') = C ∪ C' := by
    ext x; simp only [mem_sdiff, mem_union]
    refine ⟨fun ⟨h, hxn⟩ ↦ h.elim (fun h1 ↦ h1.elim (fun hxA ↦ (hxn (Or.inl hxA)).elim) Or.inl)
      (fun h2 ↦ h2.elim (fun hxA ↦ (hxn (Or.inl hxA)).elim) Or.inr), fun h ↦ ?_⟩
    exact h.elim
      (fun hxC ↦ ⟨Or.inl (Or.inr hxC), fun hx ↦ hx.elim
        (Set.disjoint_right.mp hadjC.disjoint hxC) (Set.disjoint_left.mp hDisjCC'' hxC)⟩)
      (fun hxC' ↦ ⟨Or.inr (Or.inr hxC'), fun hx ↦ hx.elim
        (Set.disjoint_right.mp hadjC'.disjoint hxC') (Set.disjoint_left.mp hDisjC'C'' hxC')⟩)
  exact ⟨hC.mem, hC'.mem, hDisjCC', hDiffEq ▸ hDiffMem⟩

private lemma exists_autonomous_neighbor_ne {P : Set (Set Ω)} (hPfin : P.Finite) {A : Set Ω}
    (h3 : 3 ≤ {X : Set Ω | IsPatchworkAutonomous P X ∧ IsPatchworkAdjacent P A X}.ncard)
    (x y : Set Ω) :
    ∃ z, IsPatchworkAutonomous P z ∧ IsPatchworkAdjacent P A z ∧ z ≠ x ∧ z ≠ y := by
  set N := {X : Set Ω | IsPatchworkAutonomous P X ∧ IsPatchworkAdjacent P A X}
  have hFin : N.Finite := hPfin.subset fun X hX ↦ hX.1.mem
  have hSub : N ⊆ (N \ {x, y}) ∪ {x, y} := fun z hz ↦
    if hxy : z ∈ ({x, y} : Set (Set Ω)) then Or.inr hxy else Or.inl ⟨hz, hxy⟩
  have hCardPair : ({x, y} : Set (Set Ω)).ncard ≤ 2 := (ncard_insert_le x {y}).trans (by simp)
  have hLe : N.ncard ≤ (N \ {x, y}).ncard + ({x, y} : Set (Set Ω)).ncard :=
    (ncard_le_ncard hSub ((hFin.subset sdiff_subset).union ((finite_singleton y).insert x))).trans
      (ncard_union_le _ _)
  obtain ⟨z, ⟨hzAut, hzAdj⟩, hzn⟩ :=
    (ncard_pos (hFin.subset sdiff_subset)).mp (by omega : 0 < (N \ {x, y}).ncard)
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hzn
  exact ⟨z, hzAut, hzAdj, hzn.1, hzn.2⟩

/-- In a finite patchwork `P`, if an autonomous set `A` is adjacent to at least three autonomous
sets, then every two distinct autonomous sets adjacent to `A` are adjacent to one another. -/
theorem isPatchworkAdjacent_of_three_autonomous_neighbors {P : Set (Set Ω)}
    (hP : IsPatchwork P) (hPfin : P.Finite) {A : Set Ω} (hA : IsPatchworkAutonomous P A)
    (h3 : 3 ≤ {X : Set Ω | IsPatchworkAutonomous P X ∧ IsPatchworkAdjacent P A X}.ncard)
    {C C' : Set Ω} (hC : IsPatchworkAutonomous P C) (hC' : IsPatchworkAutonomous P C')
    (hne : C ≠ C') (hadjC : IsPatchworkAdjacent P A C) (hadjC' : IsPatchworkAdjacent P A C') :
    IsPatchworkAdjacent P C C' := by
  obtain ⟨C'', hC'', hadjC'', hne1, hne2⟩ := exists_autonomous_neighbor_ne hPfin h3 C C'
  exact isPatchworkAdjacent_of_exists_third_autonomous_neighbor
    hP hA hC hC' hC'' hne hne1 hne2 hadjC hadjC' hadjC''

/-- If an autonomous set `A` in a finite patchwork `P` has at least three autonomous neighbors,
then `A` belongs to `patchworkCohort P (leastAutonomousSuperset P A)`. -/
theorem mem_patchworkCohort_of_three_autonomous_neighbors {P : Set (Set Ω)} (hP : IsPatchwork P)
    (hPfin : P.Finite) {A : Set Ω} (hA : IsPatchworkAutonomous P A)
    (h3 : 3 ≤ {X : Set Ω | IsPatchworkAutonomous P X ∧ IsPatchworkAdjacent P A X}.ncard) :
    A ∈ patchworkCohort P (leastAutonomousSuperset P A) := by
  obtain ⟨C, hC, hadjC, _, _⟩ := exists_autonomous_neighbor_ne hPfin h3 A A
  exact (leastAutonomousSuperset_eq_of_isPatchworkAutonomous_of_adjacent
    hP hPfin hA hC hadjC).2.2.2.1

/-- If an autonomous set `A` in a finite patchwork `P` has at least three autonomous neighbors,
then `A ≠ Set.univ`. -/
theorem ne_univ_of_three_autonomous_neighbors {P : Set (Set Ω)} (hP : IsPatchwork P)
    (hPfin : P.Finite) {A : Set Ω} (hA : IsPatchworkAutonomous P A)
    (h3 : 3 ≤ {X : Set Ω | IsPatchworkAutonomous P X ∧ IsPatchworkAdjacent P A X}.ncard) :
    A ≠ Set.univ :=
  ne_univ_of_mem_patchworkCohort (mem_patchworkCohort_of_three_autonomous_neighbors hP hPfin hA h3)

/-- In a finite patchwork `P`, if an autonomous set `A` is adjacent to at least three autonomous
sets, then in the adjacency graph of `patchworkCohort P (leastAutonomousSuperset P A)`, the
connected component of `A` is a clique: every two distinct vertices reachable from `A` are
adjacent. -/
theorem adj_of_reachable_of_three_autonomous_neighbors {P : Set (Set Ω)} (hP : IsPatchwork P)
    (hPfin : P.Finite) {A : Set Ω} (hA : IsPatchworkAutonomous P A)
    (h3 : 3 ≤ {X : Set Ω | IsPatchworkAutonomous P X ∧ IsPatchworkAdjacent P A X}.ncard)
    {X Y : patchworkCohort P (leastAutonomousSuperset P A)}
    (hX : (patchworkAdjacencyGraph P (patchworkCohort P (leastAutonomousSuperset P A))).Reachable
      ⟨A, mem_patchworkCohort_of_three_autonomous_neighbors hP hPfin hA h3⟩ X)
    (hY : (patchworkAdjacencyGraph P (patchworkCohort P (leastAutonomousSuperset P A))).Reachable
      ⟨A, mem_patchworkCohort_of_three_autonomous_neighbors hP hPfin hA h3⟩ Y)
    (hne : X ≠ Y) :
    (patchworkAdjacencyGraph P (patchworkCohort P (leastAutonomousSuperset P A))).Adj X Y := by
  let a : patchworkCohort P (leastAutonomousSuperset P A) :=
    ⟨A, mem_patchworkCohort_of_three_autonomous_neighbors hP hPfin hA h3⟩
  let G := patchworkAdjacencyGraph P (patchworkCohort P (leastAutonomousSuperset P A))
  have hStar : ∀ Z : patchworkCohort P (leastAutonomousSuperset P A),
      G.Reachable a Z → Z = a ∨ G.Adj a Z := by
    intro Z hreach
    rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
    induction hreach with
    | refl => exact Or.inl rfl
    | @tail c d _ hadjCD ih =>
      by_cases hda : d = a
      · exact Or.inl hda
      · rcases ih with rfl | hadjAC
        · exact Or.inr hadjCD
        · have hcAut := isPatchworkAutonomous_of_mem_patchworkCohort c.2
          have hdAut := isPatchworkAutonomous_of_mem_patchworkCohort d.2
          obtain ⟨C', hC'Aut, hadjAC', hC'c, hC'd⟩ :=
            exists_autonomous_neighbor_ne hPfin h3 c.1 d.1
          have hadjCC' := isPatchworkAdjacent_of_three_autonomous_neighbors hP hPfin hA h3
            hcAut hC'Aut hC'c.symm hadjAC.2 hadjAC'
          exact Or.inr ⟨Ne.symm hda, isPatchworkAdjacent_of_exists_third_autonomous_neighbor
            hP hcAut hA hdAut hC'Aut (fun hEq ↦ hda (Subtype.ext hEq.symm))
            (hadjAC'.ne_of_nonempty_left hA.nonempty).symm hC'd hadjAC.2.symm hadjCD.2 hadjCC'⟩
  rcases hStar X hX with rfl | hadjAX
  · exact (hStar Y hY).resolve_left fun hYa ↦ hne hYa.symm
  · rcases hStar Y hY with rfl | hadjAY
    · exact hadjAX.symm
    · exact ⟨hne, isPatchworkAdjacent_of_three_autonomous_neighbors hP hPfin hA h3
        (isPatchworkAutonomous_of_mem_patchworkCohort X.2)
        (isPatchworkAutonomous_of_mem_patchworkCohort Y.2)
        (fun hEq ↦ hne (Subtype.ext hEq)) hadjAX.2 hadjAY.2⟩

end ThreeAutonomousNeighbors

end Papers.arxiv_2011_07399
