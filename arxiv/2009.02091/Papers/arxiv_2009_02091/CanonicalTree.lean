module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Elbracht, Jay Lilian Kneip, "A
   canonical tree-of-tangles theorem for structurally submodular separation systems",
   arXiv:2009.02091v2, https://arxiv.org/abs/2009.02091. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SeparationSystem.Defs
public import PaperLib.Combinatorics.SeparationSystem.Fish
public import PaperLib.Combinatorics.SeparationSystem.GraphSeparation
public import Papers.arxiv_2009_02091.PSubmodularity
public import Papers.arxiv_2009_02091.Exclusivity
public import Papers.arxiv_2009_02091.ExclusiveInfimum
public import Papers.arxiv_2009_02091.Restriction

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases


/-!
# Canonical Tree-of-Tangles Theorems

Explicit inductive construction and proof of the canonical tree-of-tangles theorems for finite
$\mathcal{P}$-submodular separation systems (Theorem 3) and finite structurally submodular
separation systems (Theorem 2 and finite Theorem 1), together with a concrete joint non-vacuity
instantiation on $2$-tangles in a finite graph with a non-trivial wing-swapping automorphism.

## Main declarations

- **Explicit canonical construction (Theorem 3)**:
  `Papers.arxiv_2009_02091.canonicalLayerSet`,
  `Papers.arxiv_2009_02091.canonicalNestedSet`,
  `Papers.arxiv_2009_02091.canonicalNestedSet_of_le_one`,
  `Papers.arxiv_2009_02091.canonicalNestedSet_step`,
  `Papers.arxiv_2009_02091.canonicalNestedSet_isNestedSet`,
  `Papers.arxiv_2009_02091.canonicalNestedSet_isRegularTreeSet`,
  `Papers.arxiv_2009_02091.canonicalNestedSet_isTreeSet`,
  `Papers.arxiv_2009_02091.canonicalNestedSet_distinguishesFamily`,
  `Papers.arxiv_2009_02091.SepIso.image_canonicalNestedSet`,
  `Papers.arxiv_2009_02091.exists_canonical_isRegularTreeSet_distinguishesFamily`,
  `Papers.arxiv_2009_02091.exists_canonical_isNestedSet_distinguishesFamily`.
- **Ambient subsystem construction (Theorem 2 and Theorem 1)**:
  `Papers.arxiv_2009_02091.canonicalNestedSetOn`,
  `Papers.arxiv_2009_02091.canonicalNestedSetOn_subset_unorientedSet`,
  `Papers.arxiv_2009_02091.canonicalNestedSetOn_isNestedSet`,
  `Papers.arxiv_2009_02091.canonicalNestedSetOn_isRegularTreeSet`,
  `Papers.arxiv_2009_02091.canonicalNestedSetOn_isTreeSet`,
  `Papers.arxiv_2009_02091.canonicalNestedSetOn_distinguishesFamily`,
  `Papers.arxiv_2009_02091.SepIso.image_canonicalNestedSetOn`,
  `Papers.arxiv_2009_02091.SepIso.image_canonicalNestedSetOn_of_isStructurallySubmodular`,
  `Papers.arxiv_2009_02091.exists_canonical_isRegularTreeSet_of_isStructurallySubmodular`,
  `Papers.arxiv_2009_02091.exists_canonical_isNestedSet_of_isStructurallySubmodular`,
  `Papers.arxiv_2009_02091.exists_isTreeSet_distinguishesFamily_of_isStructurallySubmodular`.
- **Intended-domain joint non-vacuity (`Fin 7` bowtie graph $2$-tangles)**:
  `Papers.arxiv_2009_02091.bowtieGraph`, `Papers.arxiv_2009_02091.bowtieWing1`,
  `Papers.arxiv_2009_02091.bowtieWing2`, `Papers.arxiv_2009_02091.bowtiePairTangle1`,
  `Papers.arxiv_2009_02091.bowtiePairTangle2`, `Papers.arxiv_2009_02091.bowtieTangle1`,
  `Papers.arxiv_2009_02091.bowtieTangle2`, `Papers.arxiv_2009_02091.wingSwapIso`,
  `Papers.arxiv_2009_02091.bowtieCanonicalTree_spec`,
  `Papers.arxiv_2009_02091.bowtieCanonicalTree_sub_spec`.

## Source correspondence

Corresponds to `canonicalsubmodular.tex`, Section 1 and Section 4:

- Theorem 3: `Papers.arxiv_2009_02091.canonicalNestedSet`,
  `Papers.arxiv_2009_02091.canonicalNestedSet_isRegularTreeSet`,
  `Papers.arxiv_2009_02091.canonicalNestedSet_distinguishesFamily`,
  `Papers.arxiv_2009_02091.SepIso.image_canonicalNestedSet`,
  `Papers.arxiv_2009_02091.exists_canonical_isNestedSet_distinguishesFamily`.
- Theorem 2: `Papers.arxiv_2009_02091.canonicalNestedSetOn`,
  `Papers.arxiv_2009_02091.SepIso.image_canonicalNestedSetOn`,
  `Papers.arxiv_2009_02091.exists_canonical_isNestedSet_of_isStructurallySubmodular`.
- Theorem 1 (finite case):
  `Papers.arxiv_2009_02091.exists_isTreeSet_distinguishesFamily_of_isStructurallySubmodular`.

## Formalization notes

Theorem 1, Theorem 2, and Theorem 3 in Section 1 of `canonicalsubmodular.tex` are stated without
an explicit finiteness hypothesis, which is disproved by
`exists_counterexample_isTreeSet_distinguishesFamily_without_finite` and
`not_exists_canonical_isNestedSet_without_finite`. All positive theorems in this file include the
required finiteness hypothesis (`[Finite α]` or `S.Finite`). See `README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2009_02091

open Separation

universe u v

/-! ### Canonical Layer Set $N_1$ and Inductive Nested Set (Theorem 3) -/

section CanonicalLayer

/-- The first layer $N_1 = \{s_P \mid P \in \mathcal{P},\ M_P \neq \emptyset\}$ of canonical
exclusive infimum representatives for `Pcal`. -/
@[expose] noncomputable def canonicalLayerSet {α : Type*} [PartialOrder α] [SepInvolution α]
    (Pcal : Set (Set α)) : Set (UnorientedSep α) :=
  {r | ∃ (P : Set α) (_ : P ∈ Pcal) (hne : (maxExclusiveSet Pcal P).Nonempty),
    r = UnorientedSep.mk (repSep Pcal P hne)}

/-- Definitional equation for `canonicalLayerSet`. -/
theorem canonicalLayerSet_def {α : Type*} [PartialOrder α] [SepInvolution α]
    (Pcal : Set (Set α)) :
    canonicalLayerSet Pcal =
      {r | ∃ (P : Set α) (_ : P ∈ Pcal) (hne : (maxExclusiveSet Pcal P).Nonempty),
        r = UnorientedSep.mk (repSep Pcal P hne)} :=
  rfl

/-- Membership characterization for `canonicalLayerSet`. -/
@[simp, grind =] theorem mem_canonicalLayerSet_iff {α : Type*} [PartialOrder α] [SepInvolution α]
    {Pcal : Set (Set α)} {r : UnorientedSep α} :
    r ∈ canonicalLayerSet Pcal ↔
      ∃ (P : Set α) (_ : P ∈ Pcal) (hne : (maxExclusiveSet Pcal P).Nonempty),
        r = UnorientedSep.mk (repSep Pcal P hne) :=
  Iff.rfl

private lemma exists_ne_of_one_lt_ncard {α : Type*} [Finite α] {Pcal : Set (Set α)}
    (hcard : 1 < Pcal.ncard) {P : Set α} (hP : P ∈ Pcal) :
    ∃ Q ∈ Pcal, Q ≠ P := by
  have hfin : Pcal.Finite := Set.toFinite Pcal
  have hpos : 0 < (Pcal \ {P}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem hP]
    omega
  obtain ⟨Q, hQ⟩ := (Set.ncard_pos (hfin.subset Set.sdiff_subset)).mp hpos
  exact ⟨Q, hQ.1, hQ.2⟩

private lemma distinguishes_repSep_of_ne {α : Type*} [Finite α] [PartialOrder α]
    [SepInvolution α] [IsOrderReversingInvolution α] {Pcal : Set (Set α)}
    (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) (hsub : IsPSubmodular Pcal)
    {P Q : Set α} (hP : P ∈ Pcal) (hQ : Q ∈ Pcal) (hne_PQ : P ≠ Q)
    (hne : (maxExclusiveSet Pcal P).Nonempty) :
    Distinguishes (UnorientedSep.mk (repSep Pcal P hne)) P Q := by
  have hexcl : IsPExclusive Pcal P (repSep Pcal P hne) :=
    repSep_isPExclusive hPcal hsub hP ⟨Q, hQ, hne_PQ.symm⟩ hne
  have horQ : IsOrientation Q := (hPcal Q hQ).1
  exact ⟨repSep Pcal P hne, UnorientedSep.mem_mk_self _, hexcl.mem,
    hexcl.sepInv_mem_of_ne horQ hQ hne_PQ.symm,
    hexcl.ne_sepInv_of_exists_ne horQ hQ hne_PQ.symm⟩

private lemma canonicalLayerSet_isNestedSet {α : Type*} [Finite α] [PartialOrder α]
    [SepInvolution α] [IsOrderReversingInvolution α] {Pcal : Set (Set α)}
    (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) (hsub : IsPSubmodular Pcal)
    (hcard : 1 < Pcal.ncard) :
    IsNestedSet (canonicalLayerSet Pcal) := by
  rintro r hr s hs
  obtain ⟨P₁, hP₁, hne₁, rfl⟩ := mem_canonicalLayerSet_iff.mp hr
  obtain ⟨P₂, hP₂, hne₂, rfl⟩ := mem_canonicalLayerSet_iff.mp hs
  by_cases hEq : P₁ = P₂
  · subst hEq
    exact UnorientedSep.IsNested.refl _
  · have hQ₁ : ∃ Q ∈ Pcal, Q ≠ P₁ := exists_ne_of_one_lt_ncard hcard hP₁
    have hQ₂ : ∃ Q ∈ Pcal, Q ≠ P₂ := exists_ne_of_one_lt_ncard hcard hP₂
    refine repSep_isNested_of_forall_mem hPcal hsub hP₂ hQ₂ hne₂ fun r₂ hr₂ ↦ ?_
    refine (repSep_isNested_of_forall_mem hPcal hsub hP₁ hQ₁ hne₁ fun r₁ hr₁ ↦ ?_).symm
    exact UnorientedSep.isNested_mk_iff.mpr
      (areNested_of_mem_maxExclusiveSet_of_ne hPcal hsub (Ne.symm hEq) hr₂ hr₁)

private lemma distinguishes_of_mem_canonicalLayerSet {α : Type*} [Finite α] [PartialOrder α]
    [SepInvolution α] [IsOrderReversingInvolution α] {Pcal : Set (Set α)}
    (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) (hsub : IsPSubmodular Pcal)
    (hcard : 1 < Pcal.ncard) {r : UnorientedSep α} (hr : r ∈ canonicalLayerSet Pcal) :
    ∃ P ∈ Pcal, ∃ Q ∈ Pcal, Distinguishes r P Q := by
  obtain ⟨P, hP, hne, rfl⟩ := mem_canonicalLayerSet_iff.mp hr
  obtain ⟨Q, hQ, hQP⟩ := exists_ne_of_one_lt_ncard hcard hP
  exact ⟨P, hP, Q, hQ, distinguishes_repSep_of_ne hPcal hsub hP hQ hQP.symm hne⟩

private lemma canonicalLayerSet_distinguishes {α : Type*} [Finite α] [PartialOrder α]
    [SepInvolution α] [IsOrderReversingInvolution α] {Pcal : Set (Set α)}
    (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) (hsub : IsPSubmodular Pcal)
    {P₁ P₂ : Set α} (hP₁ : P₁ ∈ Pcal) (hP₂ : P₂ ∈ Pcal) (hne : P₁ ≠ P₂)
    (hnot : P₁ ∉ nonExclusiveOrientations Pcal ∨ P₂ ∉ nonExclusiveOrientations Pcal) :
    ∃ r ∈ canonicalLayerSet Pcal, Distinguishes r P₁ P₂ := by
  rcases hnot with h1 | h2
  · have hne₁ : (maxExclusiveSet Pcal P₁).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hempty
      exact h1 ⟨hP₁, hempty⟩
    exact ⟨UnorientedSep.mk (repSep Pcal P₁ hne₁),
      mem_canonicalLayerSet_iff.mpr ⟨P₁, hP₁, hne₁, rfl⟩,
      distinguishes_repSep_of_ne hPcal hsub hP₁ hP₂ hne hne₁⟩
  · have hne₂ : (maxExclusiveSet Pcal P₂).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hempty
      exact h2 ⟨hP₂, hempty⟩
    exact ⟨UnorientedSep.mk (repSep Pcal P₂ hne₂),
      mem_canonicalLayerSet_iff.mpr ⟨P₂, hP₂, hne₂, rfl⟩,
      (distinguishes_repSep_of_ne hPcal hsub hP₂ hP₁ hne.symm hne₂).symm⟩

private lemma image_canonicalLayerSet {α : Type u} {β : Type v} [Finite α]
    [PartialOrder α] [SepInvolution α] [IsOrderReversingInvolution α]
    [PartialOrder β] [SepInvolution β]
    (e : SepIso α β) {Pcal : Set (Set α)}
    (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) (hsub : IsPSubmodular Pcal)
    (hcard : 1 < Pcal.ncard) :
    e.mapUnoriented '' canonicalLayerSet Pcal = canonicalLayerSet ((fun P ↦ e '' P) '' Pcal) := by
  ext s
  refine ⟨?_, ?_⟩
  · rintro ⟨_, hr, rfl⟩
    obtain ⟨P, hP, hne, rfl⟩ := mem_canonicalLayerSet_iff.mp hr
    obtain ⟨Q, hQ, hQP⟩ := exists_ne_of_one_lt_ncard hcard hP
    obtain ⟨u, hglb, -, -⟩ := exists_isGLB_maxExclusiveSet hPcal hsub hP ⟨Q, hQ, hQP⟩ hne
    have hne' : (maxExclusiveSet ((fun R ↦ e '' R) '' Pcal) (e '' P)).Nonempty := by
      rw [SepIso.image_maxExclusiveSet]
      exact hne.image e
    refine mem_canonicalLayerSet_iff.mpr ⟨e '' P, ⟨P, hP, rfl⟩, hne', ?_⟩
    rw [SepIso.mapUnoriented_mk, SepIso.map_repSep e Pcal P hne ⟨u, hglb⟩]
  · intro hs
    obtain ⟨P', ⟨P, hP, rfl⟩, hne', rfl⟩ := mem_canonicalLayerSet_iff.mp hs
    have hne : (maxExclusiveSet Pcal P).Nonempty := by
      rw [SepIso.image_maxExclusiveSet, Set.image_nonempty] at hne'
      exact hne'
    obtain ⟨Q, hQ, hQP⟩ := exists_ne_of_one_lt_ncard hcard hP
    obtain ⟨u, hglb, -, -⟩ := exists_isGLB_maxExclusiveSet hPcal hsub hP ⟨Q, hQ, hQP⟩ hne
    refine ⟨UnorientedSep.mk (repSep Pcal P hne),
      mem_canonicalLayerSet_iff.mpr ⟨P, hP, hne, rfl⟩, ?_⟩
    rw [SepIso.mapUnoriented_mk, SepIso.map_repSep e Pcal P hne ⟨u, hglb⟩]

end CanonicalLayer

section CanonicalNestedSet

/-- Explicit canonical nested set $N(\vec{S}, \mathcal{P}) \subseteq S$ for a finite separation
system `α` and orientation collection `Pcal`, built recursively by selecting exclusive infimum
representatives `canonicalLayerSet Pcal` and recursing on `reducedOrientations Pcal`. -/
@[expose] noncomputable def canonicalNestedSet {α : Type u} [Finite α] [PartialOrder α]
    [SepInvolution α] [IsOrderReversingInvolution α] (Pcal : Set (Set α)) :
    Set (UnorientedSep α) :=
  if _h : 1 < Pcal.ncard ∧ (reducedOrientations Pcal).ncard < Pcal.ncard then
    canonicalLayerSet Pcal ∪
      SepSub.toAmbientUnoriented '' canonicalNestedSet (reducedOrientations Pcal)
  else
    ∅
termination_by Pcal.ncard
decreasing_by exact _h.2

/-- When `Pcal.ncard ≤ 1`, `canonicalNestedSet Pcal` is empty. -/
theorem canonicalNestedSet_of_le_one {α : Type u} [Finite α] [PartialOrder α]
    [SepInvolution α] [IsOrderReversingInvolution α] {Pcal : Set (Set α)}
    (hcard : Pcal.ncard ≤ 1) :
    canonicalNestedSet Pcal = ∅ := by
  rw [canonicalNestedSet]
  exact dite_eq_right_of_eq_false (eq_false fun h ↦ by omega)

/-- Unfolding equation for `canonicalNestedSet` whenever `1 < Pcal.ncard` and
`(reducedOrientations Pcal).ncard < Pcal.ncard`. -/
theorem canonicalNestedSet_eq_of_lt {α : Type u} [Finite α] [PartialOrder α]
    [SepInvolution α] [IsOrderReversingInvolution α] {Pcal : Set (Set α)}
    (hcard : 1 < Pcal.ncard) (hlt : (reducedOrientations Pcal).ncard < Pcal.ncard) :
    canonicalNestedSet Pcal =
      canonicalLayerSet Pcal ∪
        SepSub.toAmbientUnoriented '' canonicalNestedSet (reducedOrientations Pcal) := by
  rw [canonicalNestedSet]
  exact dite_eq_left_of_eq_true (eq_true ⟨hcard, hlt⟩)

/-- Inductive step equation for `canonicalNestedSet` on a finite `Pcal`-submodular system of
consistent orientations with `1 < Pcal.ncard`. -/
theorem canonicalNestedSet_step {α : Type u} [Finite α] [PartialOrder α]
    [SepInvolution α] [IsOrderReversingInvolution α] {Pcal : Set (Set α)}
    (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) (hsub : IsPSubmodular Pcal)
    (hcard : 1 < Pcal.ncard) :
    canonicalNestedSet Pcal =
      canonicalLayerSet Pcal ∪
        SepSub.toAmbientUnoriented '' canonicalNestedSet (reducedOrientations Pcal) :=
  canonicalNestedSet_eq_of_lt hcard (ncard_reducedOrientations_lt hPcal hsub hcard)

/-- `canonicalNestedSet Pcal` is a nested set whenever `Pcal` consists of consistent orientations
and `α` is `Pcal`-submodular. -/
theorem canonicalNestedSet_isNestedSet {α : Type u} [Finite α] [PartialOrder α]
    [SepInvolution α] [IsOrderReversingInvolution α] {Pcal : Set (Set α)}
    (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) (hsub : IsPSubmodular Pcal) :
    IsNestedSet (canonicalNestedSet Pcal) := by
  suffices h : ∀ n : ℕ, ∀ {α : Type u} [Finite α] [PartialOrder α] [SepInvolution α]
      [IsOrderReversingInvolution α] (Pcal : Set (Set α)), Pcal.ncard = n →
      (∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) → IsPSubmodular Pcal →
      IsNestedSet (canonicalNestedSet Pcal) from
    h Pcal.ncard Pcal rfl hPcal hsub
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α _ _ _ _ Pcal hn hPcal hsub
    by_cases hcard : 1 < Pcal.ncard
    · have hlt : (reducedOrientations Pcal).ncard < Pcal.ncard :=
        ncard_reducedOrientations_lt hPcal hsub hcard
      rw [canonicalNestedSet_eq_of_lt hcard hlt]
      have hPcal' : ∀ Q ∈ reducedOrientations Pcal, IsOrientation Q ∧ IsConsistent Q :=
        fun Q hQ ↦ ⟨isOrientation_of_mem_reducedOrientations (fun R hR ↦ (hPcal R hR).1) hQ,
          isConsistent_of_mem_reducedOrientations (fun R hR ↦ (hPcal R hR).2) hQ⟩
      have hsub' : IsPSubmodular (reducedOrientations Pcal) :=
        isPSubmodular_reducedOrientations hsub
      have hN₁ : IsNestedSet (canonicalLayerSet Pcal) :=
        canonicalLayerSet_isNestedSet hPcal hsub hcard
      have hN₂_sub : IsNestedSet (canonicalNestedSet (reducedOrientations Pcal)) :=
        ih (reducedOrientations Pcal).ncard (hn ▸ hlt) (reducedOrientations Pcal) rfl hPcal' hsub'
      have hN₂ : IsNestedSet
          (SepSub.toAmbientUnoriented '' canonicalNestedSet (reducedOrientations Pcal)) :=
        SepSub.isNestedSet_toAmbientUnoriented_image_iff.mpr hN₂_sub
      refine hN₁.union hN₂ fun r hr s hs ↦ ?_
      obtain ⟨P, hP, hne, rfl⟩ := mem_canonicalLayerSet_iff.mp hr
      obtain ⟨s', -, rfl⟩ := hs
      obtain ⟨Q, hQ, hQP⟩ := exists_ne_of_one_lt_ncard hcard hP
      exact (isNested_repSep_of_mem_unorientedSet_nestedWithMaxExclusive hPcal hsub hP
        ⟨Q, hQ, hQP⟩ hne (SepSub.toAmbientUnoriented_mem s')).symm
    · rw [canonicalNestedSet_of_le_one (Nat.le_of_not_lt hcard)]
      intro _ hx
      exact hx.elim

/-- Every unoriented separation in `canonicalNestedSet Pcal` distinguishes at least one pair of
orientations in `Pcal`. -/
theorem distinguishes_of_mem_canonicalNestedSet {α : Type u} [Finite α] [PartialOrder α]
    [SepInvolution α] [IsOrderReversingInvolution α] {Pcal : Set (Set α)}
    (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) (hsub : IsPSubmodular Pcal)
    {s : UnorientedSep α} (hs : s ∈ canonicalNestedSet Pcal) :
    ∃ P ∈ Pcal, ∃ Q ∈ Pcal, Distinguishes s P Q := by
  suffices h : ∀ n : ℕ, ∀ {α : Type u} [Finite α] [PartialOrder α] [SepInvolution α]
      [IsOrderReversingInvolution α] (Pcal : Set (Set α)), Pcal.ncard = n →
      (∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) → IsPSubmodular Pcal →
      ∀ s ∈ canonicalNestedSet Pcal, ∃ P ∈ Pcal, ∃ Q ∈ Pcal, Distinguishes s P Q from
    h Pcal.ncard Pcal rfl hPcal hsub s hs
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α _ _ _ _ Pcal hn hPcal hsub s hs
    by_cases hcard : 1 < Pcal.ncard
    · have hlt : (reducedOrientations Pcal).ncard < Pcal.ncard :=
        ncard_reducedOrientations_lt hPcal hsub hcard
      rw [canonicalNestedSet_eq_of_lt hcard hlt] at hs
      rcases hs with hs₁ | ⟨r, hr, rfl⟩
      · exact distinguishes_of_mem_canonicalLayerSet hPcal hsub hcard hs₁
      · have hPcal' : ∀ Q ∈ reducedOrientations Pcal, IsOrientation Q ∧ IsConsistent Q :=
          fun Q hQ ↦ ⟨isOrientation_of_mem_reducedOrientations (fun R hR ↦ (hPcal R hR).1) hQ,
            isConsistent_of_mem_reducedOrientations (fun R hR ↦ (hPcal R hR).2) hQ⟩
        have hsub' : IsPSubmodular (reducedOrientations Pcal) :=
          isPSubmodular_reducedOrientations hsub
        obtain ⟨R₁, hR₁, R₂, hR₂, hdist⟩ :=
          ih (reducedOrientations Pcal).ncard (hn ▸ hlt) (reducedOrientations Pcal) rfl
            hPcal' hsub' r hr
        obtain ⟨P₁, hP₁, rfl⟩ := mem_reducedOrientations_iff.mp hR₁
        obtain ⟨P₂, hP₂, rfl⟩ := mem_reducedOrientations_iff.mp hR₂
        exact ⟨P₁, nonExclusiveOrientations_subset hP₁, P₂, nonExclusiveOrientations_subset hP₂,
          SepSub.distinguishes_toAmbientUnoriented_iff.mpr hdist⟩
    · rw [canonicalNestedSet_of_le_one (Nat.le_of_not_lt hcard)] at hs
      exact hs.elim

/-- `canonicalNestedSet Pcal` is a regular tree set whenever `Pcal` consists of consistent
orientations and `α` is `Pcal`-submodular. -/
theorem canonicalNestedSet_isRegularTreeSet {α : Type u} [Finite α] [PartialOrder α]
    [SepInvolution α] [IsOrderReversingInvolution α] {Pcal : Set (Set α)}
    (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) (hsub : IsPSubmodular Pcal) :
    IsRegularTreeSet (canonicalNestedSet Pcal) :=
  (canonicalNestedSet_isNestedSet hPcal hsub).isRegularTreeSet_of_distinguishes
    isSepClosed_univ fun _ hs ↦ by
      obtain ⟨P, hP, Q, hQ, hdist⟩ := distinguishes_of_mem_canonicalNestedSet hPcal hsub hs
      exact ⟨P, Q, (hPcal P hP).1, (hPcal P hP).2, (hPcal Q hQ).1, (hPcal Q hQ).2, hdist⟩

/-- `canonicalNestedSet Pcal` is a tree set whenever `Pcal` consists of consistent orientations
and `α` is `Pcal`-submodular. -/
theorem canonicalNestedSet_isTreeSet {α : Type u} [Finite α] [PartialOrder α]
    [SepInvolution α] [IsOrderReversingInvolution α] {Pcal : Set (Set α)}
    (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) (hsub : IsPSubmodular Pcal) :
    IsTreeSet (canonicalNestedSet Pcal) :=
  (canonicalNestedSet_isRegularTreeSet hPcal hsub).isTreeSet

/-- `canonicalNestedSet Pcal` distinguishes `Pcal` whenever `Pcal` consists of consistent
orientations and `α` is `Pcal`-submodular. -/
theorem canonicalNestedSet_distinguishesFamily {α : Type u} [Finite α] [PartialOrder α]
    [SepInvolution α] [IsOrderReversingInvolution α] {Pcal : Set (Set α)}
    (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) (hsub : IsPSubmodular Pcal) :
    DistinguishesFamily (canonicalNestedSet Pcal) Pcal := by
  suffices h : ∀ n : ℕ, ∀ {α : Type u} [Finite α] [PartialOrder α] [SepInvolution α]
      [IsOrderReversingInvolution α] (Pcal : Set (Set α)), Pcal.ncard = n →
      (∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) → IsPSubmodular Pcal →
      DistinguishesFamily (canonicalNestedSet Pcal) Pcal from
    h Pcal.ncard Pcal rfl hPcal hsub
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α _ _ _ _ Pcal hn hPcal hsub
    by_cases hcard : 1 < Pcal.ncard
    · have hlt : (reducedOrientations Pcal).ncard < Pcal.ncard :=
        ncard_reducedOrientations_lt hPcal hsub hcard
      rw [canonicalNestedSet_eq_of_lt hcard hlt, distinguishesFamily_iff]
      have hPcal' : ∀ Q ∈ reducedOrientations Pcal, IsOrientation Q ∧ IsConsistent Q :=
        fun Q hQ ↦ ⟨isOrientation_of_mem_reducedOrientations (fun R hR ↦ (hPcal R hR).1) hQ,
          isConsistent_of_mem_reducedOrientations (fun R hR ↦ (hPcal R hR).2) hQ⟩
      have hsub' : IsPSubmodular (reducedOrientations Pcal) :=
        isPSubmodular_reducedOrientations hsub
      have hdist_sub : DistinguishesFamily
          (SepSub.toAmbientUnoriented '' canonicalNestedSet (reducedOrientations Pcal))
          (nonExclusiveOrientations Pcal) :=
        (distinguishesFamily_toAmbientUnoriented_nonExclusiveOrientations_iff hPcal hsub).mpr
          (ih (reducedOrientations Pcal).ncard (hn ▸ hlt) (reducedOrientations Pcal) rfl
            hPcal' hsub')
      intro P₁ P₂ hP₁ hP₂ hne
      by_cases hmem : P₁ ∈ nonExclusiveOrientations Pcal ∧ P₂ ∈ nonExclusiveOrientations Pcal
      · obtain ⟨s, hs, hdist⟩ := hdist_sub hmem.1 hmem.2 hne
        exact ⟨s, Or.inr hs, hdist⟩
      · rw [not_and_or] at hmem
        obtain ⟨r, hr, hdist⟩ := canonicalLayerSet_distinguishes hPcal hsub hP₁ hP₂ hne hmem
        exact ⟨r, Or.inl hr, hdist⟩
    · intro P₁ P₂ hP₁ hP₂ hne
      have hle : Pcal.ncard ≤ 1 := Nat.le_of_not_lt hcard
      exfalso
      have hsub_pair : {P₁, P₂} ⊆ Pcal :=
        Set.insert_subset hP₁ (Set.singleton_subset_iff.mpr hP₂)
      have h2 : 2 ≤ Pcal.ncard := by
        rw [← Set.ncard_pair hne]
        exact Set.ncard_le_ncard hsub_pair (Set.toFinite Pcal)
      omega

/-- Canonicity of `canonicalNestedSet`: any separation-system isomorphism `e : SepIso α β`
across arbitrary universes `u, v` transports `canonicalNestedSet Pcal` equivariantly onto
`canonicalNestedSet ((fun P ↦ e '' P) '' Pcal)`. -/
theorem SepIso.image_canonicalNestedSet {α : Type u} {β : Type v} [Finite α] [PartialOrder α]
    [SepInvolution α] [IsOrderReversingInvolution α] [Finite β] [PartialOrder β]
    [SepInvolution β] [IsOrderReversingInvolution β]
    (e : SepIso α β) {Pcal : Set (Set α)}
    (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) (hsub : IsPSubmodular Pcal) :
    e.mapUnoriented '' canonicalNestedSet Pcal =
      canonicalNestedSet ((fun P ↦ e '' P) '' Pcal) := by
  suffices h : ∀ n : ℕ, ∀ {α : Type u} {β : Type v} [Finite α] [PartialOrder α]
      [SepInvolution α] [IsOrderReversingInvolution α] [Finite β] [PartialOrder β]
      [SepInvolution β] [IsOrderReversingInvolution β]
      (e : SepIso α β) (Pcal : Set (Set α)), Pcal.ncard = n →
      (∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) → IsPSubmodular Pcal →
      e.mapUnoriented '' canonicalNestedSet Pcal =
        canonicalNestedSet ((fun P ↦ e '' P) '' Pcal) from
    h Pcal.ncard e Pcal rfl hPcal hsub
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α β _ _ _ _ _ _ _ _ e Pcal hn hPcal hsub
    let Pcal' : Set (Set β) := (fun P ↦ e '' P) '' Pcal
    have hinj : Function.Injective (fun P : Set α ↦ e '' P) :=
      Set.image_injective.mpr (EquivLike.injective e)
    have hcard_eq : Pcal'.ncard = Pcal.ncard :=
      Set.ncard_image_of_injective Pcal hinj
    have hPcal' : ∀ Q ∈ Pcal', IsOrientation Q ∧ IsConsistent Q := by
      rintro _ ⟨P, hP, rfl⟩
      exact ⟨e.map_isOrientation_iff.mpr (hPcal P hP).1,
        e.map_isConsistent_iff.mpr (hPcal P hP).2⟩
    have hsub' : IsPSubmodular Pcal' := (SepIso.isPSubmodular_image_iff e).mpr hsub
    by_cases hcard : 1 < Pcal.ncard
    · have hcard' : 1 < Pcal'.ncard := hcard_eq.symm ▸ hcard
      rw [canonicalNestedSet_step hPcal hsub hcard,
        canonicalNestedSet_step hPcal' hsub' hcard', Set.image_union,
        image_canonicalLayerSet e hPcal hsub hcard]
      congr 1
      let er := SepIso.restrictNestedWithMaxExclusive e Pcal
      have hcomm :
          e.mapUnoriented ''
              (SepSub.toAmbientUnoriented '' canonicalNestedSet (reducedOrientations Pcal)) =
            SepSub.toAmbientUnoriented ''
              (er.mapUnoriented ''
                canonicalNestedSet (reducedOrientations Pcal)) := by
        rw [Set.image_image, Set.image_image]
        refine Set.image_congr fun r _ ↦ ?_
        exact (SepIso.toAmbientUnoriented_restrictNestedWithMaxExclusive_mapUnoriented
          e Pcal r).symm
      rw [hcomm]
      have hlt : (reducedOrientations Pcal).ncard < Pcal.ncard :=
        ncard_reducedOrientations_lt hPcal hsub hcard
      have hPcal_red : ∀ Q ∈ reducedOrientations Pcal, IsOrientation Q ∧ IsConsistent Q :=
        fun Q hQ ↦ ⟨isOrientation_of_mem_reducedOrientations (fun R hR ↦ (hPcal R hR).1) hQ,
          isConsistent_of_mem_reducedOrientations (fun R hR ↦ (hPcal R hR).2) hQ⟩
      have hsub_red : IsPSubmodular (reducedOrientations Pcal) :=
        isPSubmodular_reducedOrientations hsub
      have hih := ih (reducedOrientations Pcal).ncard (hn ▸ hlt)
        er (reducedOrientations Pcal) rfl hPcal_red hsub_red
      rw [hih, SepIso.image_restrictNestedWithMaxExclusive_reducedOrientations e Pcal]
    · have hle : Pcal.ncard ≤ 1 := Nat.le_of_not_lt hcard
      have hle' : Pcal'.ncard ≤ 1 := hcard_eq.symm ▸ hle
      rw [canonicalNestedSet_of_le_one hle, canonicalNestedSet_of_le_one hle', Set.image_empty]

end CanonicalNestedSet

/-! ### Bundled Existential Theorems for Theorem 3 -/

section TheoremCanonical

/-- Theorem 3 (regular tree-set form): for every finite separation system `α` and family `Pcal`
of consistent orientations such that `α` is `Pcal`-submodular, there is a canonical
(separation-isomorphism equivariant) regular tree set distinguishing `Pcal`. -/
theorem exists_canonical_isRegularTreeSet_distinguishesFamily :
    ∃ N : ∀ {α : Type u} [Finite α] [PartialOrder α] [SepInvolution α]
        [IsOrderReversingInvolution α], Set (Set α) → Set (UnorientedSep α),
      (∀ {α : Type u} [Finite α] [PartialOrder α] [SepInvolution α]
          [IsOrderReversingInvolution α] (Pcal : Set (Set α)),
        (∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) →
        IsPSubmodular Pcal →
        IsRegularTreeSet (N Pcal) ∧ DistinguishesFamily (N Pcal) Pcal) ∧
      (∀ {α β : Type u} [Finite α] [PartialOrder α] [SepInvolution α]
          [IsOrderReversingInvolution α]
          [Finite β] [PartialOrder β] [SepInvolution β]
          [IsOrderReversingInvolution β]
          (Pcal : Set (Set α)) (e : SepIso α β),
        (∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) →
        IsPSubmodular Pcal →
        e.mapUnoriented '' N Pcal = N ((fun P ↦ e '' P) '' Pcal)) :=
  ⟨fun Pcal ↦ canonicalNestedSet Pcal,
    fun _ hPcal hsub ↦
      ⟨canonicalNestedSet_isRegularTreeSet hPcal hsub,
        canonicalNestedSet_distinguishesFamily hPcal hsub⟩,
    fun _ e hPcal hsub ↦ SepIso.image_canonicalNestedSet e hPcal hsub⟩

/-- Theorem 3 (nested-set form): for every finite separation system `α` and family `Pcal` of
consistent orientations such that `α` is `Pcal`-submodular, there is a canonical
(separation-isomorphism equivariant) nested set distinguishing `Pcal`. -/
theorem exists_canonical_isNestedSet_distinguishesFamily :
    ∃ N : ∀ {α : Type u} [Finite α] [PartialOrder α] [SepInvolution α]
        [IsOrderReversingInvolution α], Set (Set α) → Set (UnorientedSep α),
      (∀ {α : Type u} [Finite α] [PartialOrder α] [SepInvolution α]
          [IsOrderReversingInvolution α] (Pcal : Set (Set α)),
        (∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) →
        IsPSubmodular Pcal →
        IsNestedSet (N Pcal) ∧ DistinguishesFamily (N Pcal) Pcal) ∧
      (∀ {α β : Type u} [Finite α] [PartialOrder α] [SepInvolution α]
          [IsOrderReversingInvolution α]
          [Finite β] [PartialOrder β] [SepInvolution β]
          [IsOrderReversingInvolution β]
          (Pcal : Set (Set α)) (e : SepIso α β),
        (∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) →
        IsPSubmodular Pcal →
        e.mapUnoriented '' N Pcal = N ((fun P ↦ e '' P) '' Pcal)) := by
  obtain ⟨N, hspec, hequiv⟩ := exists_canonical_isRegularTreeSet_distinguishesFamily.{u}
  exact ⟨N, fun Pcal hPcal hsub ↦
    ⟨(hspec Pcal hPcal hsub).1.isTreeSet.isNestedSet, (hspec Pcal hPcal hsub).2⟩, hequiv⟩

end TheoremCanonical

/-! ### Ambient Subsystem Construction, Theorem 2, and Finite Theorem 1 -/

section CanonicalNestedSetOn

variable {U : Type u} [PartialOrder U] [SepInvolution U] [IsOrderReversingInvolution U]

/-- Ambient-universe canonical nested set `canonicalNestedSetOn S Pcal ⊆ unorientedSet S` for a
finite separation-closed subsystem `S : Set U` and profile family `Pcal : Set (Set U)`. -/
@[expose] noncomputable def canonicalNestedSetOn (S : Set U) (Pcal : Set (Set U)) :
    Set (UnorientedSep U) :=
  by
    classical
    exact if hS : IsSepClosed S then
      if hSfin : S.Finite then
        have : Finite S := hSfin.to_subtype
        SepSub.toAmbientUnoriented '' canonicalNestedSet (restrictOrientations S hS Pcal)
      else ∅
    else ∅

/-- Definitional equation for `canonicalNestedSetOn`. -/
theorem canonicalNestedSetOn_def (S : Set U) (Pcal : Set (Set U)) :
    canonicalNestedSetOn S Pcal =
      @dite (Set (UnorientedSep U)) (IsSepClosed S) (Classical.propDecidable _)
        (fun hS ↦ @dite (Set (UnorientedSep U)) S.Finite (Classical.propDecidable _)
          (fun hSfin ↦
            have : Finite S := hSfin.to_subtype
            SepSub.toAmbientUnoriented '' canonicalNestedSet (restrictOrientations S hS Pcal))
          (fun _ ↦ ∅))
        (fun _ ↦ ∅) :=
  rfl

/-- Reduction of `canonicalNestedSetOn S Pcal` when `S` is separation-closed and `[Finite S]`. -/
theorem canonicalNestedSetOn_eq {S : Set U} (hS : IsSepClosed S) [Finite S]
    (Pcal : Set (Set U)) :
    canonicalNestedSetOn S Pcal =
      SepSub.toAmbientUnoriented '' canonicalNestedSet (restrictOrientations S hS Pcal) := by
  classical
  rw [canonicalNestedSetOn]
  have hSfin : S.Finite := Set.toFinite S
  rw [dite_eq_left_of_eq_true (eq_true hS), dite_eq_left_of_eq_true (eq_true hSfin)]

/-- Reduction of `canonicalNestedSetOn S Pcal` from explicit `hS : IsSepClosed S` and
`hSfin : S.Finite` witnesses. -/
theorem canonicalNestedSetOn_eq_of_finite {S : Set U} (hS : IsSepClosed S) (hSfin : S.Finite)
    (Pcal : Set (Set U)) :
    canonicalNestedSetOn S Pcal =
      have : Finite S := hSfin.to_subtype
      SepSub.toAmbientUnoriented '' canonicalNestedSet (restrictOrientations S hS Pcal) := by
  have : Finite S := hSfin.to_subtype
  exact canonicalNestedSetOn_eq hS Pcal

/-- Every unoriented separation in `canonicalNestedSetOn S Pcal` lies in `unorientedSet S`
whenever `S` is separation-closed. -/
theorem canonicalNestedSetOn_subset_unorientedSet {S : Set U} (hS : IsSepClosed S)
    (Pcal : Set (Set U)) :
    canonicalNestedSetOn S Pcal ⊆ unorientedSet S := by
  classical
  by_cases hSfin : S.Finite
  · have : Finite S := hSfin.to_subtype
    rw [canonicalNestedSetOn_eq hS]
    rintro _ ⟨r, -, rfl⟩
    exact SepSub.toAmbientUnoriented_mem r
  · rw [canonicalNestedSetOn, dite_eq_left_of_eq_true (eq_true hS),
      dite_eq_right_of_eq_false (eq_false hSfin)]
    exact Set.empty_subset _

end CanonicalNestedSetOn

section CanonicalNestedSetOnProps

variable {U : Type u} [Lattice U] [SepInvolution U] [IsOrderReversingInvolution U]

omit [IsOrderReversingInvolution U] in
private lemma isOrientation_and_isConsistent_restrictOrientations {S : Set U} (hS : IsSepClosed S)
    {Pcal : Set (Set U)} (hprof : ∀ P ∈ Pcal, IsProfileOn S P) :
    ∀ Q ∈ restrictOrientations S hS Pcal, IsOrientation Q ∧ IsConsistent Q :=
  fun _ hQ ↦
    ⟨isOrientation_of_mem_restrictOrientations (fun P hP ↦ (hprof P hP).isOrientationOn) hQ,
      isConsistent_of_mem_restrictOrientations (fun P hP ↦ (hprof P hP).isConsistent) hQ⟩

/-- `canonicalNestedSetOn S Pcal` is a regular tree set when `S` is finite, separation-closed, and
structurally submodular and `Pcal` consists of profiles on `S`. -/
theorem canonicalNestedSetOn_isRegularTreeSet {S : Set U} (hS : IsSepClosed S) (hSfin : S.Finite)
    (hsub : IsStructurallySubmodular S) {Pcal : Set (Set U)}
    (hprof : ∀ P ∈ Pcal, IsProfileOn S P) :
    IsRegularTreeSet (canonicalNestedSetOn S Pcal) := by
  have : Finite S := hSfin.to_subtype
  rw [canonicalNestedSetOn_eq hS, SepSub.isRegularTreeSet_toAmbientUnoriented_image_iff]
  exact canonicalNestedSet_isRegularTreeSet
    (isOrientation_and_isConsistent_restrictOrientations hS hprof)
    (isPSubmodular_of_isStructurallySubmodular hS hsub hprof)

/-- `canonicalNestedSetOn S Pcal` is a tree set under the same hypotheses. -/
theorem canonicalNestedSetOn_isTreeSet {S : Set U} (hS : IsSepClosed S) (hSfin : S.Finite)
    (hsub : IsStructurallySubmodular S) {Pcal : Set (Set U)}
    (hprof : ∀ P ∈ Pcal, IsProfileOn S P) :
    IsTreeSet (canonicalNestedSetOn S Pcal) :=
  (canonicalNestedSetOn_isRegularTreeSet hS hSfin hsub hprof).isTreeSet

/-- `canonicalNestedSetOn S Pcal` is a nested set under the same hypotheses. -/
theorem canonicalNestedSetOn_isNestedSet {S : Set U} (hS : IsSepClosed S) (hSfin : S.Finite)
    (hsub : IsStructurallySubmodular S) {Pcal : Set (Set U)}
    (hprof : ∀ P ∈ Pcal, IsProfileOn S P) :
    IsNestedSet (canonicalNestedSetOn S Pcal) :=
  (canonicalNestedSetOn_isTreeSet hS hSfin hsub hprof).isNestedSet

/-- `canonicalNestedSetOn S Pcal` distinguishes `Pcal` when `S` is finite, separation-closed, and
structurally submodular and `Pcal` consists of profiles on `S`. -/
theorem canonicalNestedSetOn_distinguishesFamily {S : Set U} (hS : IsSepClosed S)
    (hSfin : S.Finite) (hsub : IsStructurallySubmodular S) {Pcal : Set (Set U)}
    (hprof : ∀ P ∈ Pcal, IsProfileOn S P) :
    DistinguishesFamily (canonicalNestedSetOn S Pcal) Pcal := by
  have : Finite S := hSfin.to_subtype
  rw [canonicalNestedSetOn_eq hS,
    distinguishesFamily_toAmbientUnoriented_iff_of_subset
      fun P hP ↦ (hprof P hP).isOrientationOn.subset]
  exact canonicalNestedSet_distinguishesFamily
    (isOrientation_and_isConsistent_restrictOrientations hS hprof)
    (isPSubmodular_of_isStructurallySubmodular hS hsub hprof)

end CanonicalNestedSetOnProps

section CanonicalNestedSetOnIso

private lemma restrictOrientations_image_sepSub {U : Type u} {U' : Type v}
    [PartialOrder U] [SepInvolution U] [PartialOrder U'] [SepInvolution U']
    {S : Set U} (hS : IsSepClosed S) {S' : Set U'} (hS' : IsSepClosed S')
    (Pcal : Set (Set U)) (e : SepIso (SepSub S hS) (SepSub S' hS')) :
    restrictOrientations S' hS'
        ((fun P ↦ SepSub.val '' (e '' {x : SepSub S hS | x.val ∈ P})) '' Pcal) =
      (fun Q ↦ e '' Q) '' restrictOrientations S hS Pcal := by
  rw [restrictOrientations_def, restrictOrientations_def, Set.image_image, Set.image_image]
  refine Set.image_congr fun P _ ↦ ?_
  ext y
  exact ⟨by rintro ⟨z, hz, hzEq⟩; exact (SepSub.val_inj.mp hzEq) ▸ hz,
    fun hy ↦ ⟨y, hy, rfl⟩⟩

/-- Isomorphism equivariance of `canonicalNestedSetOn` across arbitrary universes `u, v`. Note
that neither `IsStructurallySubmodular S'` nor `∀ P' ∈ Pcal', IsProfileOn S' P'` is needed on
the target side, since $\mathcal{P}$-submodularity and consistent orientations transfer along
`e : SepIso (SepSub S hS) (SepSub S' hS')`. -/
theorem SepIso.image_canonicalNestedSetOn {U : Type u} {U' : Type v}
    [Lattice U] [SepInvolution U] [IsOrderReversingInvolution U]
    [Lattice U'] [SepInvolution U'] [IsOrderReversingInvolution U']
    (S : Set U) (hS : IsSepClosed S) (hSfin : S.Finite)
    (S' : Set U') (hS' : IsSepClosed S') (hS'fin : S'.Finite)
    (Pcal : Set (Set U)) (Pcal' : Set (Set U'))
    (hsub : IsStructurallySubmodular S) (hprof : ∀ P ∈ Pcal, IsProfileOn S P)
    (e : SepIso (SepSub S hS) (SepSub S' hS'))
    (hPcal' : Pcal' = (fun P ↦ SepSub.val '' (e '' {x : SepSub S hS | x.val ∈ P})) '' Pcal) :
    SepSub.toAmbientUnoriented ''
        (e.mapUnoriented '' {r : UnorientedSep (SepSub S hS) |
          SepSub.toAmbientUnoriented r ∈ canonicalNestedSetOn S Pcal}) =
      canonicalNestedSetOn S' Pcal' := by
  have : Finite S := hSfin.to_subtype
  have : Finite S' := hS'fin.to_subtype
  have hpre : {r : UnorientedSep (SepSub S hS) |
      SepSub.toAmbientUnoriented r ∈ canonicalNestedSetOn S Pcal} =
      canonicalNestedSet (restrictOrientations S hS Pcal) := by
    rw [canonicalNestedSetOn_eq hS]
    ext r
    simp [SepSub.toAmbientUnoriented_injective.eq_iff]
  rw [hpre, Set.image_image]
  have himg : SepSub.toAmbientUnoriented ''
      (e.mapUnoriented '' canonicalNestedSet (restrictOrientations S hS Pcal)) =
      canonicalNestedSetOn S' Pcal' := by
    rw [SepIso.image_canonicalNestedSet e
        (isOrientation_and_isConsistent_restrictOrientations hS hprof)
        (isPSubmodular_of_isStructurallySubmodular hS hsub hprof),
      hPcal', ← restrictOrientations_image_sepSub hS hS' Pcal e,
      ← canonicalNestedSetOn_eq hS']
  simpa [Set.image_image] using himg

/-- Specialization of `SepIso.image_canonicalNestedSetOn` when the target system `S'` is also
explicitly given as structurally submodular with profiles `Pcal'`. -/
theorem SepIso.image_canonicalNestedSetOn_of_isStructurallySubmodular {U : Type u} {U' : Type v}
    [Lattice U] [SepInvolution U] [IsOrderReversingInvolution U]
    [Lattice U'] [SepInvolution U'] [IsOrderReversingInvolution U']
    (S : Set U) (hS : IsSepClosed S) (hSfin : S.Finite)
    (S' : Set U') (hS' : IsSepClosed S') (hS'fin : S'.Finite)
    (Pcal : Set (Set U)) (Pcal' : Set (Set U'))
    (hsub : IsStructurallySubmodular S) (hprof : ∀ P ∈ Pcal, IsProfileOn S P)
    (e : SepIso (SepSub S hS) (SepSub S' hS'))
    (hPcal' : Pcal' = (fun P ↦ SepSub.val '' (e '' {x : SepSub S hS | x.val ∈ P})) '' Pcal) :
    SepSub.toAmbientUnoriented ''
        (e.mapUnoriented '' {r : UnorientedSep (SepSub S hS) |
          SepSub.toAmbientUnoriented r ∈ canonicalNestedSetOn S Pcal}) =
      canonicalNestedSetOn S' Pcal' :=
  SepIso.image_canonicalNestedSetOn S hS hSfin S' hS' hS'fin Pcal Pcal' hsub hprof e hPcal'

/-- Theorem 2 (regular tree-set form): for finite separation-closed structurally submodular
systems `(S, Pcal)` of profiles in a separation universe `U`, `canonicalNestedSetOn` yields a
canonical regular tree set in `unorientedSet S` distinguishing `Pcal`. -/
theorem exists_canonical_isRegularTreeSet_of_isStructurallySubmodular :
    ∃ N : ∀ {U : Type u} [Lattice U] [SepInvolution U] [IsOrderReversingInvolution U],
        Set U → Set (Set U) → Set (UnorientedSep U),
      (∀ {U : Type u} [Lattice U] [SepInvolution U] [IsOrderReversingInvolution U]
          (S : Set U) (Pcal : Set (Set U)),
        IsSepClosed S → S.Finite → IsStructurallySubmodular S →
        (∀ P ∈ Pcal, IsProfileOn S P) →
          N S Pcal ⊆ unorientedSet S ∧
            IsRegularTreeSet (N S Pcal) ∧
            DistinguishesFamily (N S Pcal) Pcal) ∧
      (∀ {U U' : Type u} [Lattice U] [SepInvolution U] [IsOrderReversingInvolution U]
          [Lattice U'] [SepInvolution U'] [IsOrderReversingInvolution U']
          (S : Set U) (hS : IsSepClosed S) (S' : Set U') (hS' : IsSepClosed S')
          (Pcal : Set (Set U)) (Pcal' : Set (Set U')),
        S.Finite → S'.Finite →
        IsStructurallySubmodular S → (∀ P ∈ Pcal, IsProfileOn S P) →
        ∀ e : SepIso (SepSub S hS) (SepSub S' hS'),
          Pcal' = (fun P ↦ SepSub.val '' (e '' {x : SepSub S hS | x.val ∈ P})) '' Pcal →
          SepSub.toAmbientUnoriented ''
              (e.mapUnoriented '' {r : UnorientedSep (SepSub S hS) |
                SepSub.toAmbientUnoriented r ∈ N S Pcal}) =
            N S' Pcal') :=
  ⟨fun S Pcal ↦ canonicalNestedSetOn S Pcal,
    fun _ Pcal hS hSfin hsub hprof ↦
      ⟨canonicalNestedSetOn_subset_unorientedSet hS Pcal,
        canonicalNestedSetOn_isRegularTreeSet hS hSfin hsub hprof,
        canonicalNestedSetOn_distinguishesFamily hS hSfin hsub hprof⟩,
    fun _ hS S' hS' Pcal Pcal' hSfin hS'fin hsub hprof e hPcal' ↦
      SepIso.image_canonicalNestedSetOn _ hS hSfin S' hS' hS'fin Pcal Pcal' hsub hprof e hPcal'⟩

/-- Theorem 2 (nested-set form, finite counterpart of
`not_exists_canonical_isNestedSet_without_finite`): for finite separation-closed structurally
submodular systems `(S, Pcal)` of profiles, there is a canonical nested set in `unorientedSet S`
distinguishing `Pcal`. -/
theorem exists_canonical_isNestedSet_of_isStructurallySubmodular :
    ∃ N : ∀ {U : Type u} [Lattice U] [SepInvolution U] [IsOrderReversingInvolution U],
        Set U → Set (Set U) → Set (UnorientedSep U),
      (∀ {U : Type u} [Lattice U] [SepInvolution U] [IsOrderReversingInvolution U]
          (S : Set U) (Pcal : Set (Set U)),
        IsSepClosed S → S.Finite → IsStructurallySubmodular S →
        (∀ P ∈ Pcal, IsProfileOn S P) →
          N S Pcal ⊆ unorientedSet S ∧
            IsNestedSet (N S Pcal) ∧
            DistinguishesFamily (N S Pcal) Pcal) ∧
      (∀ {U U' : Type u} [Lattice U] [SepInvolution U] [IsOrderReversingInvolution U]
          [Lattice U'] [SepInvolution U'] [IsOrderReversingInvolution U']
          (S : Set U) (hS : IsSepClosed S) (S' : Set U') (hS' : IsSepClosed S')
          (Pcal : Set (Set U)) (Pcal' : Set (Set U')),
        S.Finite → S'.Finite →
        IsStructurallySubmodular S → (∀ P ∈ Pcal, IsProfileOn S P) →
        ∀ e : SepIso (SepSub S hS) (SepSub S' hS'),
          Pcal' = (fun P ↦ SepSub.val '' (e '' {x : SepSub S hS | x.val ∈ P})) '' Pcal →
          SepSub.toAmbientUnoriented ''
              (e.mapUnoriented '' {r : UnorientedSep (SepSub S hS) |
                SepSub.toAmbientUnoriented r ∈ N S Pcal}) =
            N S' Pcal') := by
  obtain ⟨N, hspec, hequiv⟩ := exists_canonical_isRegularTreeSet_of_isStructurallySubmodular.{u}
  exact ⟨N, fun S Pcal hS hSfin hsub hprof ↦
      ⟨(hspec S Pcal hS hSfin hsub hprof).1,
        (hspec S Pcal hS hSfin hsub hprof).2.1.isTreeSet.isNestedSet,
        (hspec S Pcal hS hSfin hsub hprof).2.2⟩,
    fun _ hS S' hS' Pcal Pcal' hSfin hS'fin hsub hprof e hPcal' ↦
      hequiv _ hS S' hS' Pcal Pcal' hSfin hS'fin hsub hprof e hPcal'⟩

/-- Finite Theorem 1 (counterpart of
`exists_counterexample_isTreeSet_distinguishesFamily_without_finite`): every finite
separation-closed structurally submodular system `S` and collection `Pcal` of profiles on `S`
admits a tree set `N ⊆ unorientedSet S` distinguishing `Pcal`. -/
theorem exists_isTreeSet_distinguishesFamily_of_isStructurallySubmodular
    {U : Type*} [Lattice U] [SepInvolution U] [IsOrderReversingInvolution U]
    {S : Set U} (hS : IsSepClosed S) (hSfin : S.Finite)
    (hsub : IsStructurallySubmodular S) {Pcal : Set (Set U)}
    (hprof : ∀ P ∈ Pcal, IsProfileOn S P) :
    ∃ N ⊆ unorientedSet S, IsTreeSet N ∧ DistinguishesFamily N Pcal :=
  ⟨canonicalNestedSetOn S Pcal,
    canonicalNestedSetOn_subset_unorientedSet hS Pcal,
    canonicalNestedSetOn_isTreeSet hS hSfin hsub hprof,
    canonicalNestedSetOn_distinguishesFamily hS hSfin hsub hprof⟩

end CanonicalNestedSetOnIso

/-! ### Non-Degenerate Intended-Domain Joint Non-Vacuity (`Fin 7` Bowtie Graph $2$-Tangles) -/

section BowtieGraphNonVacuity

/-- Concrete $7$-vertex bowtie graph consisting of two $K_4$ cliques sharing vertex `0`. -/
@[expose] def bowtieGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    u ≠ v ∧ ((u.val ≤ 3 ∧ v.val ≤ 3) ∨ ((u.val = 0 ∨ 4 ≤ u.val) ∧ (v.val = 0 ∨ 4 ≤ v.val)))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional equation for `bowtieGraph.Adj`. -/
theorem bowtieGraph_adj_iff (u v : Fin 7) :
    bowtieGraph.Adj u v ↔
      u ≠ v ∧
        ((u.val ≤ 3 ∧ v.val ≤ 3) ∨ ((u.val = 0 ∨ 4 ≤ u.val) ∧ (v.val = 0 ∨ 4 ≤ v.val))) :=
  Iff.rfl

/-- The first $K_4$ wing `{0, 1, 2, 3}` of `bowtieGraph`. -/
@[expose] def bowtieWing1 : Set (Fin 7) := {i : Fin 7 | i.val ≤ 3}

/-- Definitional equation for `bowtieWing1`. -/
theorem bowtieWing1_def : bowtieWing1 = {i : Fin 7 | i.val ≤ 3} := rfl

/-- The second $K_4$ wing `{0, 4, 5, 6}` of `bowtieGraph`. -/
@[expose] def bowtieWing2 : Set (Fin 7) := {i : Fin 7 | i.val = 0 ∨ 4 ≤ i.val}

/-- Definitional equation for `bowtieWing2`. -/
theorem bowtieWing2_def : bowtieWing2 = {i : Fin 7 | i.val = 0 ∨ 4 ≤ i.val} := rfl

private lemma isClique_bowtieWing1 : bowtieGraph.IsClique bowtieWing1 :=
  fun _ hu _ hv hne ↦ ⟨hne, Or.inl ⟨hu, hv⟩⟩

private lemma isClique_bowtieWing2 : bowtieGraph.IsClique bowtieWing2 :=
  fun _ hu _ hv hne ↦ ⟨hne, Or.inr ⟨hu, hv⟩⟩

private lemma bowtieWing1_eq_coe :
    bowtieWing1 = (({0, 1, 2, 3} : Finset (Fin 7)) : Set (Fin 7)) := by
  ext i
  fin_cases i <;> simp [bowtieWing1]

private lemma bowtieWing2_eq_coe :
    bowtieWing2 = (({0, 4, 5, 6} : Finset (Fin 7)) : Set (Fin 7)) := by
  ext i
  fin_cases i <;> simp [bowtieWing2]

private lemma ncard_bowtieWing1 : bowtieWing1.ncard = 4 := by
  rw [bowtieWing1_eq_coe, Set.ncard_coe_finset]
  decide

private lemma ncard_bowtieWing2 : bowtieWing2.ncard = 4 := by
  rw [bowtieWing2_eq_coe, Set.ncard_coe_finset]
  decide

private lemma isSeparation_bowtieSplit :
    bowtieGraph.IsSeparation bowtieWing1 bowtieWing2 := by
  refine ⟨?_, ?_⟩
  · ext i
    simp only [Set.mem_union, bowtieWing1, bowtieWing2, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    omega
  · rintro u ⟨hu1, hu2⟩ v ⟨hv1, hv2⟩ ⟨_, h | h⟩
    · exact hv2 h.2
    · exact hu2 h.1

private def bowtieSplitSep : bowtieGraph.OrientedSep :=
  isSeparation_bowtieSplit.toOrientedSep

private lemma bowtieSplitSep_mem_boundedOrderSep :
    bowtieSplitSep ∈ bowtieGraph.boundedOrderSep 2 := by
  rw [SimpleGraph.mem_boundedOrderSep_iff, SimpleGraph.OrientedSep.order_def]
  have hsep : bowtieSplitSep.separator = {0} := by
    ext i
    simp only [SimpleGraph.OrientedSep.mem_separator_iff, bowtieSplitSep,
      SimpleGraph.OrientedSep.fst_toOrientedSep, SimpleGraph.OrientedSep.snd_toOrientedSep,
      bowtieWing1, bowtieWing2, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ Fin.ext (by omega), fun h ↦ h ▸ ⟨by decide, by decide⟩⟩
  rw [hsep, Set.encard_singleton]
  exact Nat.cast_lt.mpr (by decide : 1 < 2)

/-- The canonical pair-set $2$-tangle on `bowtieGraph` induced by the first $K_4$ wing
`bowtieWing1`. -/
@[expose] def bowtiePairTangle1 : Set (Set (Fin 7) × Set (Fin 7)) :=
  bowtieGraph.cliqueTangle 2 bowtieWing1

/-- Definitional equation for `bowtiePairTangle1`. -/
theorem bowtiePairTangle1_def :
    bowtiePairTangle1 = bowtieGraph.cliqueTangle 2 bowtieWing1 := rfl

/-- The canonical pair-set $2$-tangle on `bowtieGraph` induced by the second $K_4$ wing
`bowtieWing2`. -/
@[expose] def bowtiePairTangle2 : Set (Set (Fin 7) × Set (Fin 7)) :=
  bowtieGraph.cliqueTangle 2 bowtieWing2

/-- Definitional equation for `bowtiePairTangle2`. -/
theorem bowtiePairTangle2_def :
    bowtiePairTangle2 = bowtieGraph.cliqueTangle 2 bowtieWing2 := rfl

/-- The oriented-separation $2$-tangle on `bowtieGraph` induced by `bowtiePairTangle1`. -/
@[expose] def bowtieTangle1 : Set bowtieGraph.OrientedSep :=
  SimpleGraph.OrientedSep.toProd ⁻¹' bowtiePairTangle1

/-- Definitional equation for `bowtieTangle1`. -/
theorem bowtieTangle1_def :
    bowtieTangle1 = SimpleGraph.OrientedSep.toProd ⁻¹' bowtiePairTangle1 := rfl

/-- The oriented-separation $2$-tangle on `bowtieGraph` induced by `bowtiePairTangle2`. -/
@[expose] def bowtieTangle2 : Set bowtieGraph.OrientedSep :=
  SimpleGraph.OrientedSep.toProd ⁻¹' bowtiePairTangle2

/-- Definitional equation for `bowtieTangle2`. -/
theorem bowtieTangle2_def :
    bowtieTangle2 = SimpleGraph.OrientedSep.toProd ⁻¹' bowtiePairTangle2 := rfl

/-- The two-element family `{bowtieTangle1, bowtieTangle2}` of $2$-tangles of `bowtieGraph`. -/
@[expose] def bowtieTangleFamily : Set (Set bowtieGraph.OrientedSep) :=
  {bowtieTangle1, bowtieTangle2}

/-- Definitional equation for `bowtieTangleFamily`. -/
theorem bowtieTangleFamily_def :
    bowtieTangleFamily = {bowtieTangle1, bowtieTangle2} := rfl

private lemma isTangle_bowtiePairTangle1 : bowtieGraph.IsTangle 2 bowtiePairTangle1 :=
  SimpleGraph.isTangle_cliqueTangle (k := 2) (by decide) (Set.toFinite _)
    isClique_bowtieWing1 (by rw [ncard_bowtieWing1]; decide)

private lemma isTangle_bowtiePairTangle2 : bowtieGraph.IsTangle 2 bowtiePairTangle2 :=
  SimpleGraph.isTangle_cliqueTangle (k := 2) (by decide) (Set.toFinite _)
    isClique_bowtieWing2 (by rw [ncard_bowtieWing2]; decide)

private lemma isProfileOn_of_mem_bowtieTangleFamily {P : Set bowtieGraph.OrientedSep}
    (hP : P ∈ bowtieTangleFamily) : IsProfileOn (bowtieGraph.boundedOrderSep 2) P := by
  rcases hP with rfl | rfl
  · exact isTangle_bowtiePairTangle1.isProfileOn_orientedSep
  · exact isTangle_bowtiePairTangle2.isProfileOn_orientedSep

private lemma bowtieTangle1_ne_bowtieTangle2 : bowtieTangle1 ≠ bowtieTangle2 := by
  have hdist := (SimpleGraph.distinguishes_orientedSep_cliqueTangle_of_subset (k := 2) (by decide)
    (Set.toFinite _) isClique_bowtieWing1 (by rw [ncard_bowtieWing1]; decide)
    (Set.toFinite _) isClique_bowtieWing2 (by rw [ncard_bowtieWing2]; decide)
    bowtieSplitSep_mem_boundedOrderSep Set.Subset.rfl Set.Subset.rfl).2.2
  intro hEq
  rw [← bowtiePairTangle1_def, ← bowtiePairTangle2_def, ← bowtieTangle1_def, ← bowtieTangle2_def,
    ← hEq] at hdist
  obtain ⟨_, _, ha₂, ha₁, hne⟩ := distinguishes_iff.mp hdist
  obtain ⟨hsep, -, -⟩ := isTangle_bowtiePairTangle1.isProfileOn_orientedSep
  exact hsep.not_mem_of_sepInv_mem hne (by simpa [bowtieTangle1_def] using ha₁)
    (by simpa [bowtieTangle1_def] using ha₂)

private lemma wingSwap_involutive (i : Fin 7) :
    (⟨if (if i.val = 0 then 0 else if i.val ≤ 3 then i.val + 3 else i.val - 3) = 0 then 0
      else if (if i.val = 0 then 0 else if i.val ≤ 3 then i.val + 3 else i.val - 3) ≤ 3 then
        (if i.val = 0 then 0 else if i.val ≤ 3 then i.val + 3 else i.val - 3) + 3
      else (if i.val = 0 then 0 else if i.val ≤ 3 then i.val + 3 else i.val - 3) - 3, by
        have hi := i.isLt
        split_ifs <;> omega⟩ : Fin 7) = i := by
  fin_cases i <;> rfl

/-- The non-trivial graph automorphism of `bowtieGraph` fixing `0` and swapping the two $K_4$
wings `{1, 2, 3}` and `{4, 5, 6}`. -/
@[expose] def wingSwapIso : bowtieGraph ≃g bowtieGraph where
  toFun i := ⟨if i.val = 0 then 0 else if i.val ≤ 3 then i.val + 3 else i.val - 3, by
    have hi := i.isLt
    split_ifs <;> omega⟩
  invFun i := ⟨if i.val = 0 then 0 else if i.val ≤ 3 then i.val + 3 else i.val - 3, by
    have hi := i.isLt
    split_ifs <;> omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {u v} := by
    fin_cases u <;> fin_cases v <;> simp [bowtieGraph_adj_iff]

/-- Explicit coordinate formula for `wingSwapIso`. -/
theorem wingSwapIso_apply (i : Fin 7) :
    wingSwapIso i =
      ⟨if i.val = 0 then 0 else if i.val ≤ 3 then i.val + 3 else i.val - 3, by
        have hi := i.isLt
        split_ifs <;> omega⟩ :=
  rfl

private lemma wingSwapIso_involutive (i : Fin 7) : wingSwapIso (wingSwapIso i) = i :=
  wingSwap_involutive i

private lemma image_wingSwapIso_bowtieWing1 : wingSwapIso '' bowtieWing1 = bowtieWing2 := by
  ext i
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj, rfl⟩
    rw [wingSwapIso_apply]
    dsimp [bowtieWing2, bowtieWing1] at hj ⊢
    split_ifs <;> omega
  · intro hi
    refine ⟨wingSwapIso i, ?_, wingSwapIso_involutive i⟩
    rw [wingSwapIso_apply]
    dsimp [bowtieWing1, bowtieWing2] at hi ⊢
    split_ifs <;> omega

private lemma image_wingSwapIso_bowtieWing2 : wingSwapIso '' bowtieWing2 = bowtieWing1 := by
  calc
    wingSwapIso '' bowtieWing2 = wingSwapIso '' (wingSwapIso '' bowtieWing1) := by
      rw [image_wingSwapIso_bowtieWing1]
    _ = bowtieWing1 := by
      ext i
      refine ⟨?_, fun hi ↦ ⟨wingSwapIso i, ⟨i, hi, rfl⟩, wingSwapIso_involutive i⟩⟩
      rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      exact (wingSwapIso_involutive j).symm ▸ hj

/-- Joint intended-domain non-vacuity check for Theorem 2 on `bowtieGraph`:
all hypotheses hold simultaneously for `S = bowtieGraph.boundedOrderSep 2` and
`Pcal = bowtieTangleFamily`, the two canonical $2$-tangles `bowtiePairTangle1 ≠ bowtiePairTangle2`
(`SimpleGraph.IsTangle`) are distinct, and `canonicalNestedSetOn S Pcal` is nonempty, is a regular
tree set in `unorientedSet S`, distinguishes `Pcal`, and is fixed setwise by
`wingSwapIso.orientedSepIso.mapUnoriented`. -/
theorem bowtieCanonicalTree_spec :
    bowtieGraph.IsTangle 2 bowtiePairTangle1 ∧
      bowtieGraph.IsTangle 2 bowtiePairTangle2 ∧
      bowtiePairTangle1 ≠ bowtiePairTangle2 ∧
      IsSepClosed (bowtieGraph.boundedOrderSep 2) ∧
      (bowtieGraph.boundedOrderSep 2).Finite ∧
      IsStructurallySubmodular (bowtieGraph.boundedOrderSep 2) ∧
      (∀ P ∈ bowtieTangleFamily, IsProfileOn (bowtieGraph.boundedOrderSep 2) P) ∧
      (canonicalNestedSetOn (bowtieGraph.boundedOrderSep 2) bowtieTangleFamily).Nonempty ∧
      canonicalNestedSetOn (bowtieGraph.boundedOrderSep 2) bowtieTangleFamily ⊆
        unorientedSet (bowtieGraph.boundedOrderSep 2) ∧
      IsRegularTreeSet (canonicalNestedSetOn (bowtieGraph.boundedOrderSep 2) bowtieTangleFamily) ∧
      DistinguishesFamily (canonicalNestedSetOn (bowtieGraph.boundedOrderSep 2) bowtieTangleFamily)
        bowtieTangleFamily ∧
      wingSwapIso.orientedSepIso.mapUnoriented ''
          canonicalNestedSetOn (bowtieGraph.boundedOrderSep 2) bowtieTangleFamily =
        canonicalNestedSetOn (bowtieGraph.boundedOrderSep 2) bowtieTangleFamily := by
  let S := bowtieGraph.boundedOrderSep 2
  have hS : IsSepClosed S := bowtieGraph.isSepClosed_boundedOrderSep 2
  have hSfin : S.Finite := Set.toFinite S
  have hsub : IsStructurallySubmodular S := bowtieGraph.isStructurallySubmodular_boundedOrderSep 2
  have hprof : ∀ P ∈ bowtieTangleFamily, IsProfileOn S P :=
    fun _ hP ↦ isProfileOn_of_mem_bowtieTangleFamily hP
  let N := canonicalNestedSetOn S bowtieTangleFamily
  have hN_sub : N ⊆ unorientedSet S :=
    canonicalNestedSetOn_subset_unorientedSet hS bowtieTangleFamily
  have hN_reg : IsRegularTreeSet N := canonicalNestedSetOn_isRegularTreeSet hS hSfin hsub hprof
  have hN_dist : DistinguishesFamily N bowtieTangleFamily :=
    canonicalNestedSetOn_distinguishesFamily hS hSfin hsub hprof
  have hN_ne : N.Nonempty := by
    obtain ⟨s, hs, -⟩ := hN_dist (Or.inl rfl) (Or.inr rfl) bowtieTangle1_ne_bowtieTangle2
    exact ⟨s, hs⟩
  have hT1_img : wingSwapIso.orientedSepIso '' bowtieTangle1 = bowtieTangle2 := by
    rw [bowtieTangle1_def, bowtieTangle2_def, bowtiePairTangle1_def, bowtiePairTangle2_def,
      SimpleGraph.Iso.image_orientedSepIso_cliqueTangle, image_wingSwapIso_bowtieWing1]
  have hT2_img : wingSwapIso.orientedSepIso '' bowtieTangle2 = bowtieTangle1 := by
    rw [bowtieTangle1_def, bowtieTangle2_def, bowtiePairTangle1_def, bowtiePairTangle2_def,
      SimpleGraph.Iso.image_orientedSepIso_cliqueTangle, image_wingSwapIso_bowtieWing2]
  let e := wingSwapIso.boundedOrderSepIso 2
  have himg_pre : ∀ {P : Set bowtieGraph.OrientedSep}, P ⊆ S →
      SepSub.val '' (e '' {x : SepSub S hS | x.val ∈ P}) = wingSwapIso.orientedSepIso '' P := by
    intro P hPS
    ext s
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x.val, hx, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨e ⟨a, hPS ha⟩, ⟨⟨a, hPS ha⟩, ha, rfl⟩, rfl⟩
  have hPcal_eq : bowtieTangleFamily =
      (fun P ↦ SepSub.val '' (e '' {x : SepSub S hS | x.val ∈ P})) '' bowtieTangleFamily := by
    ext P
    simp only [Set.mem_image, bowtieTangleFamily_def, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl)
      · exact ⟨bowtieTangle2, Or.inr rfl,
          (himg_pre (by
            simpa [bowtieTangle2_def] using
              isTangle_bowtiePairTangle2.isProfileOn_orientedSep.isOrientationOn.subset)).trans
            hT2_img⟩
      · exact ⟨bowtieTangle1, Or.inl rfl,
          (himg_pre (by
            simpa [bowtieTangle1_def] using
              isTangle_bowtiePairTangle1.isProfileOn_orientedSep.isOrientationOn.subset)).trans
            hT1_img⟩
    · rintro ⟨Q, rfl | rfl, rfl⟩
      · rw [himg_pre (by
          simpa [bowtieTangle1_def] using
            isTangle_bowtiePairTangle1.isProfileOn_orientedSep.isOrientationOn.subset),
          hT1_img]
        exact Or.inr rfl
      · rw [himg_pre (by
          simpa [bowtieTangle2_def] using
            isTangle_bowtiePairTangle2.isProfileOn_orientedSep.isOrientationOn.subset),
          hT2_img]
        exact Or.inl rfl
  have hequiv := SepIso.image_canonicalNestedSetOn S hS hSfin S hS hSfin
    bowtieTangleFamily bowtieTangleFamily hsub hprof e hPcal_eq
  have hmap : wingSwapIso.orientedSepIso.mapUnoriented '' N =
      SepSub.toAmbientUnoriented ''
        (e.mapUnoriented '' {r : UnorientedSep (SepSub S hS) |
          SepSub.toAmbientUnoriented r ∈ N}) := by
    ext t
    refine ⟨?_, ?_⟩
    · rintro ⟨s, hsN, rfl⟩
      obtain ⟨a, haS, rfl⟩ := mem_unorientedSet_iff.mp (hN_sub hsN)
      refine ⟨e.mapUnoriented (UnorientedSep.mk ⟨a, haS⟩),
        ⟨UnorientedSep.mk ⟨a, haS⟩, hsN, rfl⟩, ?_⟩
      rfl
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      refine ⟨SepSub.toAmbientUnoriented r, hr, ?_⟩
      induction r using UnorientedSep.inductionOn with | h x => rfl
  have hN_inv : wingSwapIso.orientedSepIso.mapUnoriented '' N = N := hmap.trans hequiv
  have hP_ne : bowtiePairTangle1 ≠ bowtiePairTangle2 :=
    (SimpleGraph.distinguishesTangles_cliqueTangle_of_subset (k := 2) (by decide)
      (Set.toFinite _) isClique_bowtieWing1 (by rw [ncard_bowtieWing1]; decide)
      (Set.toFinite _) isClique_bowtieWing2 (by rw [ncard_bowtieWing2]; decide)
      isSeparation_bowtieSplit
      (by simpa [SimpleGraph.OrientedSep.order_def, SimpleGraph.OrientedSep.separator_def,
          bowtieSplitSep, SimpleGraph.OrientedSep.fst_toOrientedSep,
          SimpleGraph.OrientedSep.snd_toOrientedSep] using
        bowtieSplitSep_mem_boundedOrderSep)
      Set.Subset.rfl Set.Subset.rfl).1
  exact ⟨isTangle_bowtiePairTangle1, isTangle_bowtiePairTangle2, hP_ne,
    hS, hSfin, hsub, hprof, hN_ne, hN_sub, hN_reg, hN_dist, hN_inv⟩

/-- Corresponding joint non-vacuity check for `canonicalNestedSet` directly on the finite
subsystem `SepSub (bowtieGraph.boundedOrderSep 2) _`. -/
theorem bowtieCanonicalTree_sub_spec :
    let hS := bowtieGraph.isSepClosed_boundedOrderSep 2
    let PcalSub := restrictOrientations (bowtieGraph.boundedOrderSep 2) hS bowtieTangleFamily
    (∀ Q ∈ PcalSub, IsOrientation Q ∧ IsConsistent Q) ∧
      IsPSubmodular PcalSub ∧
      (canonicalNestedSet PcalSub).Nonempty ∧
      IsRegularTreeSet (canonicalNestedSet PcalSub) ∧
      DistinguishesFamily (canonicalNestedSet PcalSub) PcalSub ∧
      (wingSwapIso.boundedOrderSepIso 2).mapUnoriented '' canonicalNestedSet PcalSub =
        canonicalNestedSet PcalSub := by
  intro hS PcalSub
  obtain ⟨_, _, _, _, hSfin, hsub, hprof, hN_ne, _, _, _, _⟩ :=
    bowtieCanonicalTree_spec
  have : Finite (bowtieGraph.boundedOrderSep 2) := hSfin.to_subtype
  have hPcal : ∀ Q ∈ PcalSub, IsOrientation Q ∧ IsConsistent Q :=
    isOrientation_and_isConsistent_restrictOrientations hS hprof
  have hPsub : IsPSubmodular PcalSub := isPSubmodular_of_isStructurallySubmodular hS hsub hprof
  have hreg : IsRegularTreeSet (canonicalNestedSet PcalSub) :=
    canonicalNestedSet_isRegularTreeSet hPcal hPsub
  have hdist : DistinguishesFamily (canonicalNestedSet PcalSub) PcalSub :=
    canonicalNestedSet_distinguishesFamily hPcal hPsub
  have hne : (canonicalNestedSet PcalSub).Nonempty := by
    obtain ⟨s, hs⟩ := hN_ne
    rw [canonicalNestedSetOn_eq hS] at hs
    obtain ⟨r, hr, -⟩ := hs
    exact ⟨r, hr⟩
  have himg_Pcal :
      (fun Q ↦ wingSwapIso.boundedOrderSepIso 2 '' Q) '' PcalSub = PcalSub := by
    have hT1_img : wingSwapIso.orientedSepIso '' bowtieTangle1 = bowtieTangle2 := by
      rw [bowtieTangle1_def, bowtieTangle2_def, bowtiePairTangle1_def, bowtiePairTangle2_def,
        SimpleGraph.Iso.image_orientedSepIso_cliqueTangle, image_wingSwapIso_bowtieWing1]
    have hT2_img : wingSwapIso.orientedSepIso '' bowtieTangle2 = bowtieTangle1 := by
      rw [bowtieTangle1_def, bowtieTangle2_def, bowtiePairTangle1_def, bowtiePairTangle2_def,
        SimpleGraph.Iso.image_orientedSepIso_cliqueTangle, image_wingSwapIso_bowtieWing2]
    have himg_pre : ∀ {P : Set bowtieGraph.OrientedSep}, P ⊆ bowtieGraph.boundedOrderSep 2 →
        SepSub.val '' (wingSwapIso.boundedOrderSepIso 2 ''
          {x : SepSub (bowtieGraph.boundedOrderSep 2) hS | x.val ∈ P}) =
          wingSwapIso.orientedSepIso '' P := by
      intro P hPS
      ext s
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x.val, hx, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨wingSwapIso.boundedOrderSepIso 2 ⟨a, hPS ha⟩, ⟨⟨a, hPS ha⟩, ha, rfl⟩, rfl⟩
    have hPcal_eq : bowtieTangleFamily =
        (fun P ↦ SepSub.val '' (wingSwapIso.boundedOrderSepIso 2 ''
          {x : SepSub (bowtieGraph.boundedOrderSep 2) hS | x.val ∈ P})) ''
            bowtieTangleFamily := by
      ext P
      simp only [Set.mem_image, bowtieTangleFamily_def, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro (rfl | rfl)
        · exact ⟨bowtieTangle2, Or.inr rfl,
            (himg_pre (by
              simpa [bowtieTangle2_def] using
                isTangle_bowtiePairTangle2.isProfileOn_orientedSep.isOrientationOn.subset)).trans
              hT2_img⟩
        · exact ⟨bowtieTangle1, Or.inl rfl,
            (himg_pre (by
              simpa [bowtieTangle1_def] using
                isTangle_bowtiePairTangle1.isProfileOn_orientedSep.isOrientationOn.subset)).trans
              hT1_img⟩
      · rintro ⟨Q, rfl | rfl, rfl⟩
        · rw [himg_pre (by
            simpa [bowtieTangle1_def] using
              isTangle_bowtiePairTangle1.isProfileOn_orientedSep.isOrientationOn.subset),
            hT1_img]
          exact Or.inr rfl
        · rw [himg_pre (by
            simpa [bowtieTangle2_def] using
              isTangle_bowtiePairTangle2.isProfileOn_orientedSep.isOrientationOn.subset),
            hT2_img]
          exact Or.inl rfl
    calc
      (fun Q ↦ wingSwapIso.boundedOrderSepIso 2 '' Q) '' PcalSub
        = restrictOrientations (bowtieGraph.boundedOrderSep 2) hS
            ((fun P ↦ SepSub.val '' (wingSwapIso.boundedOrderSepIso 2 ''
              {x : SepSub (bowtieGraph.boundedOrderSep 2) hS | x.val ∈ P})) ''
                bowtieTangleFamily) :=
          (restrictOrientations_image_sepSub hS hS bowtieTangleFamily
            (wingSwapIso.boundedOrderSepIso 2)).symm
      _ = PcalSub := by rw [← hPcal_eq]
  have hinv : (wingSwapIso.boundedOrderSepIso 2).mapUnoriented '' canonicalNestedSet PcalSub =
      canonicalNestedSet PcalSub := by
    rw [SepIso.image_canonicalNestedSet (wingSwapIso.boundedOrderSepIso 2) hPcal hPsub, himg_Pcal]
  exact ⟨hPcal, hPsub, hne, hreg, hdist, hinv⟩

end BowtieGraphNonVacuity

end Papers.arxiv_2009_02091
