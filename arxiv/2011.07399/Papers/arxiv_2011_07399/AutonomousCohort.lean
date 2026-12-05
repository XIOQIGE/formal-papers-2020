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

public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Minimal
public import Papers.arxiv_2011_07399.Patchwork

import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Set.Basic

/-!
# Autonomous Sets, Cohorts, and Least Autonomous Supersets in Finite Patchworks

This module formalizes the first part of Section 4 (lines 284–422) of
George M. Bergman, *A type of algebraic structure related to sets of intervals*
(`arXiv:2011.07399v1`), establishing the tree structure of autonomous sets, cohorts, non-cohort
elements, least autonomous strict supersets, and cohort decompositions in a finite patchwork `P` on
a type `Ω`. All results are proved under standard Lean axioms.

1. **Autonomous sets, cohorts, and non-cohort elements**: an autonomous `P`-set
   (`IsPatchworkAutonomous`) is a nonempty member of `P` overlapping no member of `P`. Any
   autonomous member is comparable or disjoint with every member of `P`, making the maximal proper
   autonomous subsets of `A` (`patchworkCohort P A`) pairwise disjoint. Minimal autonomous sets
   consist entirely of non-cohort elements (`patchworkNonCohort P A = A`), non-minimal autonomous
   sets in a finite patchwork have nonempty cohorts (`nonempty_patchworkCohort_of_ssubset`), and
   every `x : Ω` belongs to `patchworkNonCohort P B` for a unique autonomous set `B`.
2. **Least autonomous supersets and cohort decompositions**: every nonempty proper subset `A` of
   `Ω` in a finite patchwork `P` admits a unique least autonomous strict superset
   `leastAutonomousSuperset P A`, and every `A ∈ P` is the pairwise disjoint union of its maximal
   autonomous subsets (`maxAutonomousSubsets P A`). When `A` is nonempty and proper, those maximal
   autonomous subsets lie in `patchworkCohort P (leastAutonomousSuperset P A)`, overlapping
   `P`-sets share the same least autonomous strict superset, and non-autonomous nonempty `P`-sets
   split into two disjoint proper `P`-subsets that are unions of cohort subfamilies.
3. **Boundary witnesses for `A = ∅` on `Fin 3`**: concrete witnesses on `fin3OrdConnectedPatchwork`
   showing why `A.Nonempty` is required for the least autonomous strict superset and disjoint
   proper splitting when `A = ∅`.

## Main declarations

- `IsPatchworkAutonomous`, `isPatchworkAutonomous_def`, `isPatchworkAutonomous_iff`,
  `not_isPatchworkAutonomous_empty`, `IsPatchwork.isPatchworkAutonomous_univ_iff`,
  `isPatchworkAutonomous_singleton_of_mem`,
  `IsPatchworkAutonomous.disjoint_or_subset_or_subset_of_mem`,
  `disjoint_or_subset_or_subset_of_isPatchworkAutonomous`: autonomous `P`-sets and pairwise
  disjoint-or-comparable trichotomy.
- `patchworkCohort`, `patchworkCohort_def`, `mem_patchworkCohort_iff`,
  `pairwiseDisjoint_patchworkCohort`, `nonempty_patchworkCohort_of_ssubset`,
  `patchworkCohort_eq_empty_iff`, `patchworkNonCohort`, `patchworkNonCohort_def`,
  `mem_patchworkNonCohort_iff`, `patchworkNonCohort_eq_self_of_minimal`,
  `existsUnique_isPatchworkAutonomous_mem_patchworkNonCohort`: cohorts, non-cohort elements,
  nonemptiness of cohorts under non-minimal autonomous sets, and unique non-cohort membership.
- `leastAutonomousSuperset`, `leastAutonomousSuperset_def`, `leastAutonomousSuperset_spec`,
  `existsUnique_least_autonomous_superset`, `mem_patchworkCohort_iff_eq_leastAutonomousSuperset`:
  least autonomous strict superset and cohort characterization.
- `maxAutonomousSubsets`, `maxAutonomousSubsets_def`, `mem_maxAutonomousSubsets_iff`,
  `pairwiseDisjoint_maxAutonomousSubsets`, `eq_sUnion_maxAutonomousSubsets`,
  `maxAutonomousSubsets_subset_patchworkCohort`, `exists_subset_patchworkCohort_sUnion_eq`,
  `maxAutonomousSubsets_eq_of_subset_patchworkCohort`, `leastAutonomousSuperset_eq_of_overlaps`,
  `exists_disjoint_proper_union_of_not_autonomous`: decomposition of `P`-sets into maximal
  autonomous subsets and cohort subfamilies.
- `fin3OrdConnectedPatchwork`, `isPatchwork_fin3OrdConnectedPatchwork`,
  `finite_fin3OrdConnectedPatchwork`, `not_exists_least_autonomous_superset_empty_fin3`,
  `not_exists_disjoint_proper_union_empty_fin3`: `Fin 3` witnesses for the `A = ∅` boundary case.

## Source correspondence

- Source file: `main.tex` (`arXiv:2011.07399v1`), Section 4 (Convention 5, lines 284–422).
- Definition 6 (lines 295–307, 327–334): `IsPatchworkAutonomous`, `patchworkCohort`,
  `patchworkNonCohort`, `patchworkNonCohort_eq_self_of_minimal`,
  `nonempty_patchworkCohort_of_ssubset`,
  `existsUnique_isPatchworkAutonomous_mem_patchworkNonCohort`.
- Lemma 7 (lines 311–326): `IsPatchworkAutonomous.disjoint_or_subset_or_subset_of_mem`,
  `disjoint_or_subset_or_subset_of_isPatchworkAutonomous`, `leastAutonomousSuperset`,
  `leastAutonomousSuperset_spec`, `existsUnique_least_autonomous_superset`.
- Lemma 8 (lines 339–421): `maxAutonomousSubsets`, `eq_sUnion_maxAutonomousSubsets`,
  `maxAutonomousSubsets_subset_patchworkCohort`, `exists_subset_patchworkCohort_sUnion_eq`,
  `leastAutonomousSuperset_eq_of_overlaps`, `exists_disjoint_proper_union_of_not_autonomous`.

## Formalization notes

- In `arXiv:2011.07399v1`, Section 4 lines 324–325 ("for every proper subset $A$ of $\Omega,$
  there is a least autonomous $\mathcal{P}$-set $B$ properly containing $A$") and
  Lemma 8 parts (ii) and (iv) (lines 340, 347–361, quantified over $A \in \mathcal{P}$
  with $A \neq \Omega$) tacitly assume $A \neq \emptyset$ (made explicit later in
  Lemma 10, line 486). Since $\emptyset \in \mathcal{P}$ by Definition 3 and
  $\emptyset$ is non-autonomous by Definition 6, when $A = \emptyset$ and $\mathcal{P}$ contains
  two disjoint minimal autonomous sets (such as `{0}` and `{1}` in `fin3OrdConnectedPatchwork` on
  `Fin 3`), no least autonomous superset of $\emptyset$ exists
  (`not_exists_least_autonomous_superset_empty_fin3`), nor can $\emptyset$ be written as the union
  of two proper subsets (`not_exists_disjoint_proper_union_empty_fin3`). Meanwhile,
  Lemma 8(i) holds unconditionally for all $A \in \mathcal{P}$ including $A = \emptyset$
  (`eq_sUnion_maxAutonomousSubsets`), and Lemma 8(iii) needs no extra hypothesis
  because `Overlaps A A'` already entails `A.Nonempty` and `A ≠ Set.univ`. We include the explicit
  `A.Nonempty` hypothesis on `leastAutonomousSuperset_spec`,
  `maxAutonomousSubsets_subset_patchworkCohort`, and
  `exists_disjoint_proper_union_of_not_autonomous`.
-/

public section

namespace Papers.arxiv_2011_07399

open Set

/-! ### Autonomous sets, cohorts, and non-cohort elements -/

section Autonomous

variable {Ω : Type*}

/-- A member `A` of a set family `P : Set (Set Ω)` is autonomous if `A` is nonempty and does not
overlap any member of `P`. -/
def IsPatchworkAutonomous (P : Set (Set Ω)) (A : Set Ω) : Prop :=
  A ∈ P ∧ A.Nonempty ∧ ∀ ⦃B : Set Ω⦄, B ∈ P → ¬ Overlaps A B

theorem isPatchworkAutonomous_def (P : Set (Set Ω)) (A : Set Ω) :
    IsPatchworkAutonomous P A = (A ∈ P ∧ A.Nonempty ∧ ∀ ⦃B : Set Ω⦄, B ∈ P → ¬ Overlaps A B) :=
  propext Iff.rfl

@[grind =]
theorem isPatchworkAutonomous_iff {P : Set (Set Ω)} {A : Set Ω} :
    IsPatchworkAutonomous P A ↔ A ∈ P ∧ A.Nonempty ∧ ∀ ⦃B : Set Ω⦄, B ∈ P → ¬ Overlaps A B :=
  Iff.rfl

/-- An autonomous set of `P` belongs to `P`. -/
theorem IsPatchworkAutonomous.mem {P : Set (Set Ω)} {A : Set Ω}
    (hA : IsPatchworkAutonomous P A) : A ∈ P :=
  hA.1

/-- An autonomous set of `P` is nonempty. -/
theorem IsPatchworkAutonomous.nonempty {P : Set (Set Ω)} {A : Set Ω}
    (hA : IsPatchworkAutonomous P A) : A.Nonempty :=
  hA.2.1

/-- An autonomous set of `P` is distinct from `∅`. -/
theorem IsPatchworkAutonomous.ne_empty {P : Set (Set Ω)} {A : Set Ω}
    (hA : IsPatchworkAutonomous P A) : A ≠ ∅ :=
  hA.nonempty.ne_empty

/-- An autonomous set of `P` does not overlap any member of `P`. -/
theorem IsPatchworkAutonomous.not_overlaps {P : Set (Set Ω)} {A B : Set Ω}
    (hA : IsPatchworkAutonomous P A) (hB : B ∈ P) : ¬ Overlaps A B :=
  hA.2.2 hB

@[simp]
theorem not_isPatchworkAutonomous_empty (P : Set (Set Ω)) : ¬ IsPatchworkAutonomous P ∅ :=
  fun h ↦ not_nonempty_empty h.nonempty

/-- In a patchwork `P`, `Set.univ` is autonomous if and only if `Set.univ` is nonempty. -/
theorem IsPatchwork.isPatchworkAutonomous_univ_iff {P : Set (Set Ω)} (hP : IsPatchwork P) :
    IsPatchworkAutonomous P Set.univ ↔ (Set.univ : Set Ω).Nonempty :=
  ⟨fun h ↦ h.nonempty, fun hne ↦ ⟨hP.univ_mem, hne, fun B _ ↦ not_overlaps_univ_left B⟩⟩

/-- Any singleton `{x}` belonging to `P` is autonomous in `P`. -/
theorem isPatchworkAutonomous_singleton_of_mem {P : Set (Set Ω)} {x : Ω}
    (hx : ({x} : Set Ω) ∈ P) : IsPatchworkAutonomous P {x} := by
  refine ⟨hx, singleton_nonempty x, fun B _ hov ↦ ?_⟩
  obtain ⟨⟨z, hz1, hz2⟩, hnsub, _⟩ := overlaps_iff.mp hov
  rw [mem_singleton_iff] at hz1
  exact hnsub (singleton_subset_iff.mpr (hz1 ▸ hz2))

/-- An autonomous set `A` of `P` and an arbitrary member `B ∈ P` are either disjoint or comparable
under inclusion. -/
theorem IsPatchworkAutonomous.disjoint_or_subset_or_subset_of_mem {P : Set (Set Ω)} {A B : Set Ω}
    (hA : IsPatchworkAutonomous P A) (hB : B ∈ P) :
    Disjoint A B ∨ A ⊆ B ∨ B ⊆ A :=
  (overlaps_or_disjoint_or_subset_or_subset A B).resolve_left (hA.not_overlaps hB)

/-- Any two autonomous sets of `P` are either disjoint or comparable under inclusion. -/
theorem disjoint_or_subset_or_subset_of_isPatchworkAutonomous {P : Set (Set Ω)} {A B : Set Ω}
    (hA : IsPatchworkAutonomous P A) (hB : IsPatchworkAutonomous P B) :
    Disjoint A B ∨ A ⊆ B ∨ B ⊆ A :=
  hA.disjoint_or_subset_or_subset_of_mem hB.mem

/-- The cohort under `A` in `P` is the set of maximal autonomous proper subsets of `A`. -/
def patchworkCohort (P : Set (Set Ω)) (A : Set Ω) : Set (Set Ω) :=
  {B : Set Ω | Maximal (fun X ↦ IsPatchworkAutonomous P X ∧ X ⊂ A) B}

theorem patchworkCohort_def (P : Set (Set Ω)) (A : Set Ω) :
    patchworkCohort P A = {B : Set Ω | Maximal (fun X ↦ IsPatchworkAutonomous P X ∧ X ⊂ A) B} :=
  Subset.antisymm (fun _ h ↦ h) (fun _ h ↦ h)

@[grind =]
theorem mem_patchworkCohort_iff {P : Set (Set Ω)} {A B : Set Ω} :
    B ∈ patchworkCohort P A ↔ Maximal (fun X ↦ IsPatchworkAutonomous P X ∧ X ⊂ A) B :=
  Iff.rfl

/-- Every member of `patchworkCohort P A` is autonomous in `P`. -/
theorem isPatchworkAutonomous_of_mem_patchworkCohort {P : Set (Set Ω)} {A B : Set Ω}
    (hB : B ∈ patchworkCohort P A) : IsPatchworkAutonomous P B :=
  hB.1.1

/-- Every member of `patchworkCohort P A` belongs to `P`. -/
theorem mem_of_mem_patchworkCohort {P : Set (Set Ω)} {A B : Set Ω}
    (hB : B ∈ patchworkCohort P A) : B ∈ P :=
  hB.1.1.mem

/-- Every member of `patchworkCohort P A` is nonempty. -/
theorem nonempty_of_mem_patchworkCohort {P : Set (Set Ω)} {A B : Set Ω}
    (hB : B ∈ patchworkCohort P A) : B.Nonempty :=
  hB.1.1.nonempty

/-- Every member of `patchworkCohort P A` is a strict subset of `A`. -/
theorem ssubset_of_mem_patchworkCohort {P : Set (Set Ω)} {A B : Set Ω}
    (hB : B ∈ patchworkCohort P A) : B ⊂ A :=
  hB.1.2

/-- Every member of `patchworkCohort P A` is a subset of `A`. -/
theorem subset_of_mem_patchworkCohort {P : Set (Set Ω)} {A B : Set Ω}
    (hB : B ∈ patchworkCohort P A) : B ⊆ A :=
  hB.1.2.subset

/-- No member of `patchworkCohort P A` equals `Set.univ`. -/
theorem ne_univ_of_mem_patchworkCohort {P : Set (Set Ω)} {A B : Set Ω}
    (hB : B ∈ patchworkCohort P A) : B ≠ Set.univ :=
  fun hEq ↦ (hEq ▸ hB.1.2).not_ge (subset_univ A)

/-- Maximality of a cohort member `B ∈ patchworkCohort P A` among autonomous proper subsets of
`A`. -/
theorem eq_of_mem_patchworkCohort_of_subset {P : Set (Set Ω)} {A B X : Set Ω}
    (hB : B ∈ patchworkCohort P A) (hX : IsPatchworkAutonomous P X) (hXA : X ⊂ A) (hBX : B ⊆ X) :
    B = X :=
  Subset.antisymm hBX (hB.2 ⟨hX, hXA⟩ hBX)

/-- The union of the cohort under `A` is contained in `A`. -/
theorem sUnion_patchworkCohort_subset (P : Set (Set Ω)) (A : Set Ω) :
    ⋃₀ patchworkCohort P A ⊆ A :=
  sUnion_subset fun _ hB ↦ subset_of_mem_patchworkCohort hB

/-- Distinct members of `patchworkCohort P A` are pairwise disjoint. -/
theorem pairwiseDisjoint_patchworkCohort (P : Set (Set Ω)) (A : Set Ω) :
    (patchworkCohort P A).PairwiseDisjoint id := by
  intro B₁ hB₁ B₂ hB₂ hne
  rcases disjoint_or_subset_or_subset_of_isPatchworkAutonomous hB₁.1.1 hB₂.1.1 with
    hd | h12 | h21
  · exact hd
  · exact (hne (eq_of_mem_patchworkCohort_of_subset hB₁ hB₂.1.1 hB₂.1.2 h12)).elim
  · exact (hne (eq_of_mem_patchworkCohort_of_subset hB₂ hB₁.1.1 hB₁.1.2 h21).symm).elim

/-- In a finite family `P`, any set `B` properly containing an autonomous set `C` has a nonempty
cohort `patchworkCohort P B` (in particular, non-minimal autonomous sets have nonempty cohorts). -/
theorem nonempty_patchworkCohort_of_ssubset {P : Set (Set Ω)} (hPfin : P.Finite) {C B : Set Ω}
    (hC : IsPatchworkAutonomous P C) (hCB : C ⊂ B) :
    (patchworkCohort P B).Nonempty := by
  have hSubFin : {X : Set Ω | IsPatchworkAutonomous P X ∧ X ⊂ B}.Finite :=
    hPfin.subset fun X hX ↦ hX.1.mem
  obtain ⟨M, _, hMMax⟩ := hSubFin.exists_le_maximal ⟨hC, hCB⟩
  exact ⟨M, hMMax⟩

/-- In a finite family `P`, the cohort `patchworkCohort P B` is empty if and only if `B` properly
contains no autonomous set of `P`. -/
theorem patchworkCohort_eq_empty_iff {P : Set (Set Ω)} (hPfin : P.Finite) {B : Set Ω} :
    patchworkCohort P B = ∅ ↔ ∀ C, IsPatchworkAutonomous P C → ¬ C ⊂ B := by
  rw [eq_empty_iff_forall_notMem]
  refine ⟨fun h C hC hCB ↦ ?_, fun h C hC ↦ h C hC.1.1 hC.1.2⟩
  obtain ⟨M, hM⟩ := nonempty_patchworkCohort_of_ssubset hPfin hC hCB
  exact h M hM

/-- The set of non-cohort elements of `A` in `P`, consisting of those points of `A` that lie in no
member of `patchworkCohort P A`. -/
def patchworkNonCohort (P : Set (Set Ω)) (A : Set Ω) : Set Ω :=
  A \ ⋃₀ patchworkCohort P A

theorem patchworkNonCohort_def (P : Set (Set Ω)) (A : Set Ω) :
    patchworkNonCohort P A = A \ ⋃₀ patchworkCohort P A :=
  Subset.antisymm (fun _ h ↦ h) (fun _ h ↦ h)

@[simp, grind =]
theorem mem_patchworkNonCohort_iff {P : Set (Set Ω)} {A : Set Ω} {x : Ω} :
    x ∈ patchworkNonCohort P A ↔ x ∈ A ∧ ∀ B ∈ patchworkCohort P A, x ∉ B := by
  simp [patchworkNonCohort]

/-- Non-cohort elements of `A` belong to `A`. -/
theorem patchworkNonCohort_subset (P : Set (Set Ω)) (A : Set Ω) :
    patchworkNonCohort P A ⊆ A :=
  sdiff_subset

/-- Every minimal autonomous set (or any set `A` with no proper autonomous subsets) consists
entirely of non-cohort elements. -/
theorem patchworkNonCohort_eq_self_of_minimal {P : Set (Set Ω)} {A : Set Ω}
    (hmin : ∀ C, IsPatchworkAutonomous P C → ¬ C ⊂ A) :
    patchworkNonCohort P A = A := by
  ext x
  simp only [mem_patchworkNonCohort_iff, and_iff_left_iff_imp]
  intro _ B hB
  exact (hmin B hB.1.1 hB.1.2).elim

end Autonomous

/-! ### Least autonomous superset and cohort decompositions -/

section LeastAutonomousAndDecompositions

variable {Ω : Type*}

/-- The intersection of all autonomous strict supersets of `A` in `P`; when `P` is a finite
patchwork and `A` is nonempty and proper, this is the least autonomous `P`-set properly containing
`A`. -/
def leastAutonomousSuperset (P : Set (Set Ω)) (A : Set Ω) : Set Ω :=
  ⋂₀ {B : Set Ω | IsPatchworkAutonomous P B ∧ A ⊂ B}

theorem leastAutonomousSuperset_def (P : Set (Set Ω)) (A : Set Ω) :
    leastAutonomousSuperset P A = ⋂₀ {B : Set Ω | IsPatchworkAutonomous P B ∧ A ⊂ B} :=
  Subset.antisymm (fun _ h ↦ h) (fun _ h ↦ h)

/-- In a finite patchwork `P`, for every nonempty proper subset `A` of `Ω`,
`leastAutonomousSuperset P A` is the least autonomous `P`-set strictly containing `A`. -/
theorem leastAutonomousSuperset_spec {P : Set (Set Ω)} (hP : IsPatchwork P) (hPfin : P.Finite)
    {A : Set Ω} (hAne : A.Nonempty) (hAuniv : A ≠ Set.univ) :
    IsPatchworkAutonomous P (leastAutonomousSuperset P A) ∧
      A ⊂ leastAutonomousSuperset P A ∧
      ∀ ⦃D : Set Ω⦄, IsPatchworkAutonomous P D → A ⊂ D → leastAutonomousSuperset P A ⊆ D := by
  let S : Set (Set Ω) := {B : Set Ω | IsPatchworkAutonomous P B ∧ A ⊂ B}
  have hSfin : S.Finite := hPfin.subset fun B hB ↦ hB.1.mem
  have hUnivAut : IsPatchworkAutonomous P Set.univ :=
    hP.isPatchworkAutonomous_univ_iff.mpr (hAne.mono (subset_univ A))
  have hSne : S.Nonempty := ⟨Set.univ, hUnivAut, ssubset_univ_iff.mpr hAuniv⟩
  obtain ⟨B₀, hB₀⟩ := hSfin.exists_minimal hSne
  have hB₀le : ∀ D ∈ S, B₀ ⊆ D := by
    intro D hD
    rcases disjoint_or_subset_or_subset_of_isPatchworkAutonomous hB₀.prop.1 hD.1 with
      hd | hBD | hDB
    · obtain ⟨x, hx⟩ := hAne
      exact (Set.disjoint_left.mp hd (hB₀.prop.2.subset hx) (hD.2.subset hx)).elim
    · exact hBD
    · exact hB₀.le_of_le hD hDB
  have hEq : leastAutonomousSuperset P A = B₀ :=
    Subset.antisymm (sInter_subset_of_mem hB₀.prop) (subset_sInter hB₀le)
  rw [hEq]
  exact ⟨hB₀.prop.1, hB₀.prop.2, fun D hD hAD ↦ hB₀le D ⟨hD, hAD⟩⟩

/-- In a finite patchwork `P`, `leastAutonomousSuperset P A` is autonomous whenever `A` is
nonempty and proper. -/
theorem isPatchworkAutonomous_leastAutonomousSuperset {P : Set (Set Ω)} (hP : IsPatchwork P)
    (hPfin : P.Finite) {A : Set Ω} (hAne : A.Nonempty) (hAuniv : A ≠ Set.univ) :
    IsPatchworkAutonomous P (leastAutonomousSuperset P A) :=
  (leastAutonomousSuperset_spec hP hPfin hAne hAuniv).1

/-- In a finite patchwork `P`, `A` is a strict subset of `leastAutonomousSuperset P A` whenever
`A` is nonempty and proper. -/
theorem ssubset_leastAutonomousSuperset {P : Set (Set Ω)} (hP : IsPatchwork P) (hPfin : P.Finite)
    {A : Set Ω} (hAne : A.Nonempty) (hAuniv : A ≠ Set.univ) :
    A ⊂ leastAutonomousSuperset P A :=
  (leastAutonomousSuperset_spec hP hPfin hAne hAuniv).2.1

/-- `leastAutonomousSuperset P A` is contained in every autonomous strict superset of `A`. -/
theorem leastAutonomousSuperset_le {P : Set (Set Ω)} {A D : Set Ω}
    (hD : IsPatchworkAutonomous P D) (hAD : A ⊂ D) :
    leastAutonomousSuperset P A ⊆ D :=
  sInter_subset_of_mem ⟨hD, hAD⟩

/-- In a finite patchwork `P`, every nonempty proper subset `A` of `Ω` has a unique least
autonomous strict superset. -/
theorem existsUnique_least_autonomous_superset {P : Set (Set Ω)} (hP : IsPatchwork P)
    (hPfin : P.Finite) {A : Set Ω} (hAne : A.Nonempty) (hAuniv : A ≠ Set.univ) :
    ∃! B : Set Ω, IsPatchworkAutonomous P B ∧ A ⊂ B ∧
      ∀ ⦃D : Set Ω⦄, IsPatchworkAutonomous P D → A ⊂ D → B ⊆ D := by
  obtain ⟨hAut, hSub, hMin⟩ := leastAutonomousSuperset_spec hP hPfin hAne hAuniv
  refine ⟨leastAutonomousSuperset P A, ⟨hAut, hSub, hMin⟩, ?_⟩
  rintro B ⟨hBAut, hBSub, hBMin⟩
  exact Subset.antisymm (hBMin hAut hSub) (hMin hBAut hBSub)

/-- For an autonomous proper subset `C ≠ Set.univ` and an autonomous set `B` in a finite patchwork
`P`, `C` belongs to `patchworkCohort P B` if and only if `B = leastAutonomousSuperset P C`. -/
theorem mem_patchworkCohort_iff_eq_leastAutonomousSuperset {P : Set (Set Ω)}
    (hP : IsPatchwork P) (hPfin : P.Finite) {C B : Set Ω}
    (hC : IsPatchworkAutonomous P C) (hCuniv : C ≠ Set.univ) (hB : IsPatchworkAutonomous P B) :
    C ∈ patchworkCohort P B ↔ B = leastAutonomousSuperset P C := by
  obtain ⟨hLAut, hCL, hLMin⟩ := leastAutonomousSuperset_spec hP hPfin hC.nonempty hCuniv
  refine ⟨fun hCB ↦ ?_, fun hEq ↦ ?_⟩
  · have hLB : leastAutonomousSuperset P C ⊆ B := hLMin hB hCB.1.2
    rcases eq_or_ssubset_of_subset hLB with hEq | hLss
    · exact hEq.symm
    · exact (hCL.not_ge (hCB.2 ⟨hLAut, hLss⟩ hCL.subset)).elim
  · subst hEq
    refine ⟨⟨hC, hCL⟩, fun X ⟨hXAut, hXL⟩ hCX ↦ ?_⟩
    rcases eq_or_ssubset_of_subset hCX with rfl | hCXss
    · exact Subset.rfl
    · exact (hXL.not_ge (hLMin hXAut hCXss)).elim

/-- In a finite patchwork `P`, each element `x : Ω` is a non-cohort element of a unique autonomous
`P`-set, namely the least autonomous `P`-set containing `x`. -/
theorem existsUnique_isPatchworkAutonomous_mem_patchworkNonCohort {P : Set (Set Ω)}
    (hP : IsPatchwork P) (hPfin : P.Finite) (x : Ω) :
    ∃! B : Set Ω, IsPatchworkAutonomous P B ∧ x ∈ patchworkNonCohort P B := by
  let S : Set (Set Ω) := {B : Set Ω | IsPatchworkAutonomous P B ∧ x ∈ B}
  have hSfin : S.Finite := hPfin.subset fun B hB ↦ hB.1.mem
  have hUnivAut : IsPatchworkAutonomous P Set.univ :=
    hP.isPatchworkAutonomous_univ_iff.mpr ⟨x, trivial⟩
  obtain ⟨B₀, hB₀⟩ := hSfin.exists_minimal ⟨Set.univ, hUnivAut, trivial⟩
  have hB₀le : ∀ D ∈ S, B₀ ⊆ D := by
    intro D hD
    rcases disjoint_or_subset_or_subset_of_isPatchworkAutonomous hB₀.prop.1 hD.1 with
      hd | hBD | hDB
    · exact (Set.disjoint_left.mp hd hB₀.prop.2 hD.2).elim
    · exact hBD
    · exact hB₀.le_of_le hD hDB
  refine ⟨B₀, ⟨hB₀.prop.1, mem_patchworkNonCohort_iff.mpr ⟨hB₀.prop.2, fun C hC hxC ↦ ?_⟩⟩, ?_⟩
  · exact hC.1.2.not_ge (hB₀le C ⟨hC.1.1, hxC⟩)
  · rintro B ⟨hBAut, hxNon⟩
    rw [mem_patchworkNonCohort_iff] at hxNon
    have hB₀B : B₀ ⊆ B := hB₀le B ⟨hBAut, hxNon.1⟩
    rcases eq_or_ssubset_of_subset hB₀B with rfl | hss
    · rfl
    · have hSubFin : {X : Set Ω | IsPatchworkAutonomous P X ∧ X ⊂ B}.Finite :=
        hPfin.subset fun X hX ↦ hX.1.mem
      obtain ⟨C, hB₀C, hCMax⟩ := hSubFin.exists_le_maximal ⟨hB₀.prop.1, hss⟩
      exact (hxNon.2 C hCMax (hB₀C hB₀.prop.2)).elim

/-- The family of maximal autonomous subsets of `A` in `P`. -/
def maxAutonomousSubsets (P : Set (Set Ω)) (A : Set Ω) : Set (Set Ω) :=
  {C : Set Ω | Maximal (fun X ↦ IsPatchworkAutonomous P X ∧ X ⊆ A) C}

theorem maxAutonomousSubsets_def (P : Set (Set Ω)) (A : Set Ω) :
    maxAutonomousSubsets P A =
      {C : Set Ω | Maximal (fun X ↦ IsPatchworkAutonomous P X ∧ X ⊆ A) C} :=
  Subset.antisymm (fun _ h ↦ h) (fun _ h ↦ h)

@[grind =]
theorem mem_maxAutonomousSubsets_iff {P : Set (Set Ω)} {A C : Set Ω} :
    C ∈ maxAutonomousSubsets P A ↔ Maximal (fun X ↦ IsPatchworkAutonomous P X ∧ X ⊆ A) C :=
  Iff.rfl

/-- Every member of `maxAutonomousSubsets P A` is autonomous in `P`. -/
theorem isPatchworkAutonomous_of_mem_maxAutonomousSubsets {P : Set (Set Ω)} {A C : Set Ω}
    (hC : C ∈ maxAutonomousSubsets P A) : IsPatchworkAutonomous P C :=
  hC.1.1

/-- Every member of `maxAutonomousSubsets P A` belongs to `P`. -/
theorem mem_of_mem_maxAutonomousSubsets {P : Set (Set Ω)} {A C : Set Ω}
    (hC : C ∈ maxAutonomousSubsets P A) : C ∈ P :=
  hC.1.1.mem

/-- Every member of `maxAutonomousSubsets P A` is nonempty. -/
theorem nonempty_of_mem_maxAutonomousSubsets {P : Set (Set Ω)} {A C : Set Ω}
    (hC : C ∈ maxAutonomousSubsets P A) : C.Nonempty :=
  hC.1.1.nonempty

/-- Every member of `maxAutonomousSubsets P A` is contained in `A`. -/
theorem subset_of_mem_maxAutonomousSubsets {P : Set (Set Ω)} {A C : Set Ω}
    (hC : C ∈ maxAutonomousSubsets P A) : C ⊆ A :=
  hC.1.2

/-- Maximality of `C ∈ maxAutonomousSubsets P A` among autonomous subsets of `A`. -/
theorem eq_of_mem_maxAutonomousSubsets_of_subset {P : Set (Set Ω)} {A C X : Set Ω}
    (hC : C ∈ maxAutonomousSubsets P A) (hX : IsPatchworkAutonomous P X) (hXA : X ⊆ A)
    (hCX : C ⊆ X) : C = X :=
  Subset.antisymm hCX (hC.2 ⟨hX, hXA⟩ hCX)

@[simp]
theorem maxAutonomousSubsets_empty (P : Set (Set Ω)) : maxAutonomousSubsets P ∅ = ∅ := by
  ext C
  simp only [mem_maxAutonomousSubsets_iff, mem_empty_iff_false, iff_false]
  intro hC
  exact hC.1.1.ne_empty (eq_empty_of_subset hC.1.2 rfl)

/-- Distinct maximal autonomous subsets of `A` in `P` are pairwise disjoint. -/
theorem pairwiseDisjoint_maxAutonomousSubsets (P : Set (Set Ω)) (A : Set Ω) :
    (maxAutonomousSubsets P A).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  rcases disjoint_or_subset_or_subset_of_isPatchworkAutonomous hC₁.1.1 hC₂.1.1 with
    hd | h12 | h21
  · exact hd
  · exact (hne (eq_of_mem_maxAutonomousSubsets_of_subset hC₁ hC₂.1.1 hC₂.1.2 h12)).elim
  · exact (hne (eq_of_mem_maxAutonomousSubsets_of_subset hC₂ hC₁.1.1 hC₁.1.2 h21).symm).elim

private lemma exists_autonomous_subset_mem {P : Set (Set Ω)} (hP : IsPatchwork P)
    (hPfin : P.Finite) :
    ∀ {A : Set Ω}, A ∈ P → ∀ x ∈ A, ∃ C, IsPatchworkAutonomous P C ∧ C ⊆ A ∧ x ∈ C := by
  intro A hA
  generalize hn : {X ∈ P | X ⊂ A}.ncard = n
  induction n using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    intro x hx
    by_cases hAut : IsPatchworkAutonomous P A
    · exact ⟨A, hAut, Subset.rfl, hx⟩
    · have hexOv : ∃ A' ∈ P, Overlaps A A' := by
        by_contra! hno
        exact hAut ⟨hA, ⟨x, hx⟩, fun B hB ↦ hno B hB⟩
      obtain ⟨A', hA', hov⟩ := hexOv
      have hSubCard : ∀ {D : Set Ω}, D ∈ P → D ⊂ A → {X ∈ P | X ⊂ D}.ncard < n := by
        intro D hD hDA
        rw [← hn]
        refine ncard_lt_ncard ⟨fun X ⟨hXP, hXD⟩ ↦ ⟨hXP, hXD.trans hDA⟩, ?_⟩
          (hPfin.subset fun X hX ↦ hX.1)
        exact fun hsub ↦ (hsub ⟨hD, hDA⟩).2.ne rfl
      by_cases hxA' : x ∈ A'
      · have hInterMem : A ∩ A' ∈ P := hP.inter_mem_of_overlaps hA hA' hov
        obtain ⟨C, hCAut, hCSub, hxC⟩ :=
          ih _ (hSubCard hInterMem hov.inter_ssubset_left) hInterMem rfl x ⟨hx, hxA'⟩
        exact ⟨C, hCAut, hCSub.trans inter_subset_left, hxC⟩
      · have hDiffMem : A \ A' ∈ P := hP.diff_mem_of_overlaps hA hA' hov
        obtain ⟨C, hCAut, hCSub, hxC⟩ :=
          ih _ (hSubCard hDiffMem hov.diff_ssubset_left) hDiffMem rfl x ⟨hx, hxA'⟩
        exact ⟨C, hCAut, hCSub.trans sdiff_subset, hxC⟩

/-- In a finite patchwork `P`, every member `A ∈ P` is the pairwise disjoint union of the maximal
autonomous sets contained in `A`. -/
theorem eq_sUnion_maxAutonomousSubsets {P : Set (Set Ω)} (hP : IsPatchwork P) (hPfin : P.Finite)
    {A : Set Ω} (hA : A ∈ P) :
    (maxAutonomousSubsets P A).PairwiseDisjoint id ∧ ⋃₀ maxAutonomousSubsets P A = A := by
  refine ⟨pairwiseDisjoint_maxAutonomousSubsets P A, Subset.antisymm ?_ ?_⟩
  · exact sUnion_subset fun C hC ↦ hC.1.2
  · intro x hx
    obtain ⟨C, hCAut, hCA, hxC⟩ := exists_autonomous_subset_mem hP hPfin hA x hx
    have hFin : {X : Set Ω | IsPatchworkAutonomous P X ∧ X ⊆ A}.Finite :=
      hPfin.subset fun X hX ↦ hX.1.mem
    obtain ⟨M, hCM, hMMax⟩ := hFin.exists_le_maximal ⟨hCAut, hCA⟩
    exact mem_sUnion.mpr ⟨M, hMMax, hCM hxC⟩

/-- If `A` is autonomous in `P`, then `maxAutonomousSubsets P A = {A}`. -/
theorem IsPatchworkAutonomous.maxAutonomousSubsets_eq_singleton {P : Set (Set Ω)} {A : Set Ω}
    (hA : IsPatchworkAutonomous P A) : maxAutonomousSubsets P A = {A} := by
  ext C
  simp only [mem_maxAutonomousSubsets_iff, mem_singleton_iff]
  refine ⟨fun hC ↦ Subset.antisymm hC.1.2 (hC.2 ⟨hA, Subset.rfl⟩ hC.1.2), ?_⟩
  rintro rfl
  exact ⟨⟨hA, Subset.rfl⟩, fun _ hX _ ↦ hX.2⟩

/-- In a finite patchwork `P`, for any nonempty proper `P`-set `A`, every maximal autonomous subset
of `A` belongs to the cohort under `leastAutonomousSuperset P A`. -/
theorem maxAutonomousSubsets_subset_patchworkCohort {P : Set (Set Ω)} (hP : IsPatchwork P)
    (hPfin : P.Finite) {A : Set Ω} (hA : A ∈ P) (hAne : A.Nonempty) (hAuniv : A ≠ Set.univ) :
    maxAutonomousSubsets P A ⊆ patchworkCohort P (leastAutonomousSuperset P A) := by
  obtain ⟨hBAut, hAB, hBMin⟩ := leastAutonomousSuperset_spec hP hPfin hAne hAuniv
  intro C hC
  have hCB : C ⊂ leastAutonomousSuperset P A := lt_of_le_of_lt hC.1.2 hAB
  have hCuniv : C ≠ Set.univ := fun hEq ↦ (hEq ▸ hCB).not_ge (subset_univ _)
  rw [mem_patchworkCohort_iff_eq_leastAutonomousSuperset hP hPfin hC.1.1 hCuniv hBAut]
  obtain ⟨hDAut, hCD, hDMin⟩ := leastAutonomousSuperset_spec hP hPfin hC.1.1.nonempty hCuniv
  have hDB : leastAutonomousSuperset P C ⊆ leastAutonomousSuperset P A := hDMin hBAut hCB
  rcases eq_or_ssubset_of_subset hDB with hEq | hDBss
  · exact hEq.symm
  · exfalso
    have hnAD : ¬ A ⊆ leastAutonomousSuperset P C := by
      intro hAD
      rcases eq_or_ssubset_of_subset hAD with hEqA | hADss
      · have hCA : C = A := by
          have hAAut : IsPatchworkAutonomous P A := hEqA ▸ hDAut
          have hSing := hAAut.maxAutonomousSubsets_eq_singleton
          exact mem_singleton_iff.mp (hSing ▸ hC)
        exact hCD.ne (hCA.trans hEqA)
      · exact hDBss.not_ge (hBMin hDAut hADss)
    have hnDA : ¬ leastAutonomousSuperset P C ⊆ A := fun hDA ↦
      hCD.not_ge (hC.2 ⟨hDAut, hDA⟩ hCD.subset)
    have hInter : (leastAutonomousSuperset P C ∩ A).Nonempty := by
      obtain ⟨x, hx⟩ := hC.1.1.nonempty
      exact ⟨x, hCD.subset hx, hC.1.2 hx⟩
    exact hDAut.not_overlaps hA (overlaps_iff.mpr ⟨hInter, hnDA, hnAD⟩)

/-- Every nonempty proper `P`-set `A` in a finite patchwork `P` is the union of a subfamily of
`patchworkCohort P (leastAutonomousSuperset P A)`. -/
theorem exists_subset_patchworkCohort_sUnion_eq {P : Set (Set Ω)} (hP : IsPatchwork P)
    (hPfin : P.Finite) {A : Set Ω} (hA : A ∈ P) (hAne : A.Nonempty) (hAuniv : A ≠ Set.univ) :
    ∃ S ⊆ patchworkCohort P (leastAutonomousSuperset P A), ⋃₀ S = A :=
  ⟨maxAutonomousSubsets P A,
    maxAutonomousSubsets_subset_patchworkCohort hP hPfin hA hAne hAuniv,
    (eq_sUnion_maxAutonomousSubsets hP hPfin hA).2⟩

/-- If `S ⊆ patchworkCohort P B` has union `D ⊂ B`, then `maxAutonomousSubsets P D = S`. -/
theorem maxAutonomousSubsets_eq_of_subset_patchworkCohort {P : Set (Set Ω)} {B : Set Ω}
    {S : Set (Set Ω)} (hS : S ⊆ patchworkCohort P B) (hDB : ⋃₀ S ⊂ B) :
    maxAutonomousSubsets P (⋃₀ S) = S := by
  have hSubSome : ∀ {X : Set Ω}, IsPatchworkAutonomous P X → X ⊆ ⋃₀ S → ∃ M ∈ S, X ⊆ M := by
    intro X hXAut hXS
    obtain ⟨x, hxX⟩ := hXAut.nonempty
    obtain ⟨M, hMS, hxM⟩ := mem_sUnion.mp (hXS hxX)
    have hMCoh : M ∈ patchworkCohort P B := hS hMS
    rcases disjoint_or_subset_or_subset_of_isPatchworkAutonomous hXAut hMCoh.1.1 with
      hd | hXM | hMX
    · exact (Set.disjoint_left.mp hd hxX hxM).elim
    · exact ⟨M, hMS, hXM⟩
    · exact ⟨M, hMS, hMCoh.2 ⟨hXAut, lt_of_le_of_lt hXS hDB⟩ hMX⟩
  ext C
  simp only [mem_maxAutonomousSubsets_iff]
  refine ⟨fun hC ↦ ?_, fun hCS ↦ ?_⟩
  · obtain ⟨M, hMS, hCM⟩ := hSubSome hC.1.1 hC.1.2
    have hMProp : IsPatchworkAutonomous P M ∧ M ⊆ ⋃₀ S :=
      ⟨(hS hMS).1.1, subset_sUnion_of_mem hMS⟩
    exact Subset.antisymm hCM (hC.2 hMProp hCM) ▸ hMS
  · refine ⟨⟨(hS hCS).1.1, subset_sUnion_of_mem hCS⟩, fun X ⟨hXAut, hXS⟩ hCX ↦ ?_⟩
    exact (hS hCS).2 ⟨hXAut, lt_of_le_of_lt hXS hDB⟩ hCX

private lemma subset_leastAutonomousSuperset_of_overlaps {P : Set (Set Ω)} (hP : IsPatchwork P)
    (hPfin : P.Finite) {A A' : Set Ω} (hA' : A' ∈ P) (hov : Overlaps A A') :
    leastAutonomousSuperset P A' ⊆ leastAutonomousSuperset P A := by
  obtain ⟨hBAut, hAB, _⟩ :=
    leastAutonomousSuperset_spec hP hPfin hov.nonempty_left hov.ne_univ_left
  obtain ⟨_, _, hB'Min⟩ :=
    leastAutonomousSuperset_spec hP hPfin hov.nonempty_right hov.ne_univ_right
  have hA'SubB : A' ⊆ leastAutonomousSuperset P A := by
    by_contra hnA'B
    have hInter : (leastAutonomousSuperset P A ∩ A').Nonempty :=
      hov.nonempty_inter.mono (inter_subset_inter_left A' hAB.subset)
    have hnBA' : ¬ leastAutonomousSuperset P A ⊆ A' := fun hBA' ↦
      hov.not_subset_left (hAB.subset.trans hBA')
    exact hBAut.not_overlaps hA' (overlaps_iff.mpr ⟨hInter, hnBA', hnA'B⟩)
  have hA'SsubB : A' ⊂ leastAutonomousSuperset P A :=
    ⟨hA'SubB, fun hBA' ↦ hov.not_subset_left (hAB.subset.trans hBA')⟩
  exact hB'Min hBAut hA'SsubB

/-- In a finite patchwork `P`, any two overlapping `P`-sets have the same least autonomous strict
superset. -/
theorem leastAutonomousSuperset_eq_of_overlaps {P : Set (Set Ω)} (hP : IsPatchwork P)
    (hPfin : P.Finite) {A A' : Set Ω} (hA : A ∈ P) (hA' : A' ∈ P) (hov : Overlaps A A') :
    leastAutonomousSuperset P A' = leastAutonomousSuperset P A :=
  Subset.antisymm
    (subset_leastAutonomousSuperset_of_overlaps hP hPfin hA' hov)
    (subset_leastAutonomousSuperset_of_overlaps hP hPfin hA hov.symm)

/-- In a finite patchwork `P`, every nonempty non-autonomous `P`-set `A` can be written as the
disjoint union of two proper `P`-subsets, each of which is the union of a subfamily of
`patchworkCohort P (leastAutonomousSuperset P A)`. -/
theorem exists_disjoint_proper_union_of_not_autonomous {P : Set (Set Ω)} (hP : IsPatchwork P)
    (hPfin : P.Finite) {A : Set Ω} (hA : A ∈ P) (hAne : A.Nonempty)
    (hAnaut : ¬ IsPatchworkAutonomous P A) :
    ∃ A₁ A₂ : Set Ω, A₁ ∈ P ∧ A₂ ∈ P ∧ A₁ ⊂ A ∧ A₂ ⊂ A ∧ Disjoint A₁ A₂ ∧ A₁ ∪ A₂ = A ∧
      (∃ S₁ ⊆ patchworkCohort P (leastAutonomousSuperset P A), ⋃₀ S₁ = A₁) ∧
      (∃ S₂ ⊆ patchworkCohort P (leastAutonomousSuperset P A), ⋃₀ S₂ = A₂) := by
  have hAuniv : A ≠ Set.univ := fun hEq ↦
    hAnaut (hEq ▸ hP.isPatchworkAutonomous_univ_iff.mpr (hEq ▸ hAne))
  have hexOv : ∃ C ∈ P, Overlaps A C := by
    by_contra! hno
    exact hAnaut ⟨hA, hAne, fun C hC ↦ hno C hC⟩
  obtain ⟨C, hC, hov⟩ := hexOv
  have hCohSub : maxAutonomousSubsets P A ⊆ patchworkCohort P (leastAutonomousSuperset P A) :=
    maxAutonomousSubsets_subset_patchworkCohort hP hPfin hA hAne hAuniv
  have hUnionA : ⋃₀ maxAutonomousSubsets P A = A :=
    (eq_sUnion_maxAutonomousSubsets hP hPfin hA).2
  have hSplit : ∀ M ∈ maxAutonomousSubsets P A, M ⊆ C ∨ Disjoint M C := by
    intro M hM
    rcases hM.1.1.disjoint_or_subset_or_subset_of_mem hC with hd | hMC | hCM
    · exact Or.inr hd
    · exact Or.inl hMC
    · exact (hov.not_subset_right (hCM.trans hM.1.2)).elim
  refine ⟨A ∩ C, A \ C, hP.inter_mem_of_overlaps hA hC hov, hP.diff_mem_of_overlaps hA hC hov,
    hov.inter_ssubset_left, hov.diff_ssubset_left, disjoint_inf_sdiff, inter_union_sdiff A C,
    ⟨{M ∈ maxAutonomousSubsets P A | M ⊆ C}, fun M hM ↦ hCohSub hM.1, ?_⟩,
    ⟨{M ∈ maxAutonomousSubsets P A | Disjoint M C}, fun M hM ↦ hCohSub hM.1, ?_⟩⟩
  · refine Subset.antisymm (sUnion_subset fun M hM ↦ subset_inter hM.1.1.2 hM.2) ?_
    rintro x ⟨hxA, hxC⟩
    rw [← hUnionA, mem_sUnion] at hxA
    obtain ⟨M, hM, hxM⟩ := hxA
    rcases hSplit M hM with hMC | hd
    · exact mem_sUnion.mpr ⟨M, ⟨hM, hMC⟩, hxM⟩
    · exact (Set.disjoint_left.mp hd hxM hxC).elim
  · refine Subset.antisymm
      (sUnion_subset fun M hM ↦ subset_sdiff.mpr ⟨hM.1.1.2, hM.2⟩) ?_
    rintro x ⟨hxA, hxnC⟩
    rw [← hUnionA, mem_sUnion] at hxA
    obtain ⟨M, hM, hxM⟩ := hxA
    rcases hSplit M hM with hMC | hd
    · exact (hxnC (hMC hxM)).elim
    · exact mem_sUnion.mpr ⟨M, ⟨hM, hd⟩, hxM⟩

end LeastAutonomousAndDecompositions

/-! ### `Fin 3` witnesses for the `A = ∅` boundary case -/

section Fin3BoundaryWitnesses

/-- The canonical finite patchwork of order-convex subsets of `Fin 3` under its standard linear
order. -/
def fin3OrdConnectedPatchwork : Set (Set (Fin 3)) :=
  {S : Set (Fin 3) | S.OrdConnected}

theorem fin3OrdConnectedPatchwork_def :
    fin3OrdConnectedPatchwork = {S : Set (Fin 3) | S.OrdConnected} :=
  Subset.antisymm (fun _ h ↦ h) (fun _ h ↦ h)

@[simp, grind =]
theorem mem_fin3OrdConnectedPatchwork_iff {S : Set (Fin 3)} :
    S ∈ fin3OrdConnectedPatchwork ↔ S.OrdConnected :=
  Iff.rfl

/-- `fin3OrdConnectedPatchwork` is a patchwork on `Fin 3`. -/
theorem isPatchwork_fin3OrdConnectedPatchwork : IsPatchwork fin3OrdConnectedPatchwork :=
  isPatchwork_ordConnected inferInstance

/-- `fin3OrdConnectedPatchwork` is finite. -/
theorem finite_fin3OrdConnectedPatchwork : fin3OrdConnectedPatchwork.Finite :=
  Set.toFinite fin3OrdConnectedPatchwork

/-- On `Fin 3`, the proper `P`-set `∅ ∈ fin3OrdConnectedPatchwork` has no least autonomous strict
superset, since `{0}` and `{1}` are disjoint autonomous strict supersets of `∅`. -/
theorem not_exists_least_autonomous_superset_empty_fin3 :
    ¬ ∃ B : Set (Fin 3), IsPatchworkAutonomous fin3OrdConnectedPatchwork B ∧ ∅ ⊂ B ∧
      ∀ D : Set (Fin 3), IsPatchworkAutonomous fin3OrdConnectedPatchwork D → ∅ ⊂ D → B ⊆ D := by
  rintro ⟨B, hBAut, -, hMin⟩
  have hAut0 : IsPatchworkAutonomous fin3OrdConnectedPatchwork {(0 : Fin 3)} :=
    isPatchworkAutonomous_singleton_of_mem ordConnected_singleton
  have hAut1 : IsPatchworkAutonomous fin3OrdConnectedPatchwork {(1 : Fin 3)} :=
    isPatchworkAutonomous_singleton_of_mem ordConnected_singleton
  have hB0 : B ⊆ {(0 : Fin 3)} :=
    hMin {(0 : Fin 3)} hAut0 (empty_ssubset.mpr (singleton_nonempty 0))
  have hB1 : B ⊆ {(1 : Fin 3)} :=
    hMin {(1 : Fin 3)} hAut1 (empty_ssubset.mpr (singleton_nonempty 1))
  obtain ⟨x, hx⟩ := hBAut.nonempty
  have hx0 : x = 0 := mem_singleton_iff.mp (hB0 hx)
  have hx1 : x = 1 := mem_singleton_iff.mp (hB1 hx)
  exact Fin.zero_ne_one (hx0.symm.trans hx1)

/-- On `Fin 3`, the non-autonomous proper `P`-set `∅ ∈ fin3OrdConnectedPatchwork` admits no
decomposition into proper `P`-subsets. -/
theorem not_exists_disjoint_proper_union_empty_fin3 :
    ¬ ∃ A₁ A₂ : Set (Fin 3), A₁ ∈ fin3OrdConnectedPatchwork ∧
      A₂ ∈ fin3OrdConnectedPatchwork ∧ A₁ ⊂ (∅ : Set (Fin 3)) ∧
      A₂ ⊂ (∅ : Set (Fin 3)) ∧ Disjoint A₁ A₂ ∧ A₁ ∪ A₂ = ∅ := by
  rintro ⟨A₁, _, -, -, hss, -⟩
  exact hss.not_ge (empty_subset A₁)

end Fin3BoundaryWitnesses

end Papers.arxiv_2011_07399
