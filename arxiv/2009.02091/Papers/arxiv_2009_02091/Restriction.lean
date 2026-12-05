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
public import Papers.arxiv_2009_02091.PSubmodularity
public import Papers.arxiv_2009_02091.Exclusivity
public import Papers.arxiv_2009_02091.ExclusiveInfimum

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Minimal


/-!
# Restriction to Separations Nested with Maximal Exclusive Sets

Canonical reduction properties for the subsystem `nestedWithMaxExclusive Pcal` and its reduced
orientation family `reducedOrientations Pcal`: preservation of $\mathcal{P}$-submodularity under
restriction, distinguishing non-exclusive orientations, injectivity of the restriction map on
`nonExclusiveOrientations Pcal`, strict cardinality decrease, and nestedness with canonical
exclusive representatives.

## Main declarations

- `Papers.arxiv_2009_02091.IsLUB.mem_nestedWithMaxExclusive`,
  `Papers.arxiv_2009_02091.IsGLB.mem_nestedWithMaxExclusive`,
  `Papers.arxiv_2009_02091.isPJoin_reducedOrientations_of_ambient`,
  `Papers.arxiv_2009_02091.isPMeet_reducedOrientations_of_ambient`,
  `Papers.arxiv_2009_02091.isPSubmodular_reducedOrientations`.
- `Papers.arxiv_2009_02091.exists_mem_nestedWithMaxExclusive_distinguishes`,
  `Papers.arxiv_2009_02091.distinguishesFamily_unorientedSet_nestedWithMaxExclusive`,
  `Papers.arxiv_2009_02091.distinguishesFamily_reducedOrientations`,
  `Papers.arxiv_2009_02091.injOn_restrict_nestedWithMaxExclusive_nonExclusiveOrientations`,
  `Papers.arxiv_2009_02091.distinguishesFamily_toAmbientUnoriented_nonExclusiveOrientations_iff`.
- `Papers.arxiv_2009_02091.ncard_reducedOrientations_eq`,
  `Papers.arxiv_2009_02091.ncard_nonExclusiveOrientations_lt_of_nonempty`,
  `Papers.arxiv_2009_02091.ncard_reducedOrientations_lt_of_nonempty`,
  `Papers.arxiv_2009_02091.ncard_reducedOrientations_lt`,
  `Papers.arxiv_2009_02091.isNested_repSep_of_mem_unorientedSet_nestedWithMaxExclusive`.

## Source correspondence

Corresponds to `canonicalsubmodular.tex`, Section 4:

- Lemma 9 ($\mathcal{P}'$-submodularity of $\vec{S}'$):
  `Papers.arxiv_2009_02091.IsLUB.mem_nestedWithMaxExclusive`,
  `Papers.arxiv_2009_02091.IsGLB.mem_nestedWithMaxExclusive`,
  `Papers.arxiv_2009_02091.isPSubmodular_reducedOrientations`.
- Lemma 9 ($\vec{S}'$ distinguishes $\mathcal{P}'$):
  `Papers.arxiv_2009_02091.exists_mem_nestedWithMaxExclusive_distinguishes`,
  `Papers.arxiv_2009_02091.distinguishesFamily_unorientedSet_nestedWithMaxExclusive`,
  `Papers.arxiv_2009_02091.distinguishesFamily_reducedOrientations`,
  `Papers.arxiv_2009_02091.injOn_restrict_nestedWithMaxExclusive_nonExclusiveOrientations`.
- Section 4 (inductive cardinality decrease and nestedness of $\vec{S}'$ with representatives
  $\vec{s}_P$):
  `Papers.arxiv_2009_02091.ncard_reducedOrientations_eq`,
  `Papers.arxiv_2009_02091.ncard_reducedOrientations_lt`,
  `Papers.arxiv_2009_02091.isNested_repSep_of_mem_unorientedSet_nestedWithMaxExclusive`.
-/

public section

namespace Papers.arxiv_2009_02091

open Separation

/-! ### $\mathcal{P}'$-Submodularity of the Restricted Separation System -/

section ReducedSubmodularity
variable {α : Type*} [PartialOrder α] [SepInvolution α] [IsOrderReversingInvolution α]

/-- If two crossing separations `a, b ∈ nestedWithMaxExclusive Pcal` have a supremum `v` in `α`,
then `v ∈ nestedWithMaxExclusive Pcal` by the abstract fish lemma. -/
theorem IsLUB.mem_nestedWithMaxExclusive {Pcal : Set (Set α)} {a b v : α}
    (ha : a ∈ nestedWithMaxExclusive Pcal) (hb : b ∈ nestedWithMaxExclusive Pcal)
    (hcross : AreCrossing a b) (hlub : IsLUB {a, b} v) :
    v ∈ nestedWithMaxExclusive Pcal := by
  rw [mem_nestedWithMaxExclusive_iff] at ha hb ⊢
  intro P hP r hr
  exact (hcross.isNested_of_isLUB (ha hP hr).symm (hb hP hr).symm hlub).symm

/-- If two crossing separations `a, b ∈ nestedWithMaxExclusive Pcal` have an infimum `u` in `α`,
then `u ∈ nestedWithMaxExclusive Pcal` by the abstract fish lemma. -/
theorem IsGLB.mem_nestedWithMaxExclusive {Pcal : Set (Set α)} {a b u : α}
    (ha : a ∈ nestedWithMaxExclusive Pcal) (hb : b ∈ nestedWithMaxExclusive Pcal)
    (hcross : AreCrossing a b) (hglb : IsGLB {a, b} u) :
    u ∈ nestedWithMaxExclusive Pcal := by
  rw [mem_nestedWithMaxExclusive_iff] at ha hb ⊢
  intro P hP r hr
  exact (hcross.isNested_of_isGLB (ha hP hr).symm (hb hP hr).symm hglb).symm

/-- An ambient `Pcal`-join of two crossing elements of `nestedWithMaxExclusive Pcal` yields a
`(reducedOrientations Pcal)`-join in `SepSub (nestedWithMaxExclusive Pcal) _`. -/
theorem isPJoin_reducedOrientations_of_ambient {Pcal : Set (Set α)}
    {a b : SepSub (nestedWithMaxExclusive Pcal) (isSepClosed_nestedWithMaxExclusive Pcal)}
    {v : α} (hcross : AreCrossing a b) (hv : IsPJoin Pcal a.val b.val v) :
    IsPJoin (reducedOrientations Pcal) a b
      ⟨v, IsLUB.mem_nestedWithMaxExclusive a.mem b.mem
        (SepSub.areCrossing_iff.mp hcross) hv.isLUB⟩ := by
  rw [isPJoin_iff]
  refine ⟨SepSub.isLUB_pair_of_ambient a.mem b.mem _ hv.isLUB, ?_⟩
  rintro Q hQ haQ hbQ
  obtain ⟨P, hP, rfl⟩ := (mem_reducedOrientations_iff).mp hQ
  exact hv.mem (nonExclusiveOrientations_subset hP) haQ hbQ

/-- An ambient `Pcal`-meet of two crossing elements of `nestedWithMaxExclusive Pcal` yields a
`(reducedOrientations Pcal)`-meet in `SepSub (nestedWithMaxExclusive Pcal) _`. -/
theorem isPMeet_reducedOrientations_of_ambient {Pcal : Set (Set α)}
    {a b : SepSub (nestedWithMaxExclusive Pcal) (isSepClosed_nestedWithMaxExclusive Pcal)}
    {u : α} (hcross : AreCrossing a b) (hu : IsPMeet Pcal a.val b.val u) :
    IsPMeet (reducedOrientations Pcal) a b
      ⟨u, IsGLB.mem_nestedWithMaxExclusive a.mem b.mem
        (SepSub.areCrossing_iff.mp hcross) hu.isGLB⟩ := by
  rw [isPMeet_iff]
  refine ⟨SepSub.isGLB_pair_of_ambient a.mem b.mem _ hu.isGLB, ?_⟩
  rintro Q hQ haQ hbQ
  obtain ⟨P, hP, rfl⟩ := (mem_reducedOrientations_iff).mp hQ
  exact hu.sepInv_mem (nonExclusiveOrientations_subset hP) haQ hbQ

/-- First part of Lemma 9: whenever `α` is `Pcal`-submodular, the restricted separation system
`SepSub (nestedWithMaxExclusive Pcal) _` is `(reducedOrientations Pcal)`-submodular. -/
theorem isPSubmodular_reducedOrientations {Pcal : Set (Set α)} (hsub : IsPSubmodular Pcal) :
    IsPSubmodular (reducedOrientations Pcal) := by
  rw [isPSubmodular_iff]
  intro a b hcross
  rcases hsub (SepSub.areCrossing_iff.mp hcross) with ⟨v, hv⟩ | ⟨u, hu⟩
  · exact Or.inl ⟨_, isPJoin_reducedOrientations_of_ambient hcross hv⟩
  · exact Or.inr ⟨_, isPMeet_reducedOrientations_of_ambient hcross hu⟩

end ReducedSubmodularity

/-! ### Distinguishing Non-Exclusive Orientations (Lemma 9) -/

section ReducedDistinguishes
variable {α : Type*} [PartialOrder α] [SepInvolution α] [IsOrderReversingInvolution α]

private def nestedMaxExclSet (Pcal : Set (Set α)) (s : UnorientedSep α) : Set (Set α) :=
  {P ∈ Pcal | ∀ r ∈ maxExclusiveSet Pcal P, s.IsNested (UnorientedSep.mk r)}

private lemma distinguishes_meet_aux {Pcal : Set (Set α)}
    (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q)
    {P A B : Set α} (hA : A ∈ Pcal) (hB : B ∈ Pcal)
    {r v u : α} (hr : IsPExclusive Pcal P r) (hAP : A ≠ P) (hBP : B ≠ P)
    (hcross : AreCrossing r v) (hu : IsPMeet Pcal r v u)
    (hvA : v ∈ A) (hvinvB : sepInv v ∈ B) :
    Distinguishes (UnorientedSep.mk u) A B := by
  obtain ⟨horA, hconsA⟩ := hPcal A hA
  obtain ⟨horB, _⟩ := hPcal B hB
  have hrinvA : sepInv r ∈ A := hr.sepInv_mem_of_ne horA hA hAP
  have hrinvB : sepInv r ∈ B := hr.sepInv_mem_of_ne horB hB hBP
  have hur : u ≤ r := hu.isGLB.1 (Set.mem_insert r {v})
  have huv : u ≤ v := hu.isGLB.1 (Set.mem_insert_of_mem r rfl)
  have hu_ne_vinv : u ≠ sepInv v := fun hEq ↦
    hcross (areNested_iff.mpr (Or.inr (Or.inr (Or.inr (hEq ▸ hur)))))
  rw [isOrientation_def] at horA
  have huA : u ∈ A :=
    hconsA.mem_of_le_of_ne_sepInv horA (Set.mem_univ u) hvA huv hu_ne_vinv
  have huinvB : sepInv u ∈ B := hu.sepInv_mem hB hrinvB hvinvB
  have hu_ne_uinv : u ≠ sepInv u := fun hEq ↦ by
    have h1 : sepInv r ≤ sepInv u := sepInv_le_sepInv_iff.mpr hur
    have h2 : sepInv r ≤ v := (h1.trans_eq hEq.symm).trans huv
    exact hcross (areNested_iff.mpr (Or.inr (Or.inr (Or.inr (sepInv_le_iff_le_sepInv.mp h2)))))
  exact ⟨u, UnorientedSep.mem_mk_self u, huA, huinvB, hu_ne_uinv⟩

private lemma distinguishes_meet_of_crossing {Pcal : Set (Set α)}
    (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q)
    {P Q₁ Q₂ : Set α} (hQ₁ : Q₁ ∈ Pcal) (hQ₂ : Q₂ ∈ Pcal)
    {r v u : α} (hr : IsPExclusive Pcal P r) (hPQ₁ : P ≠ Q₁) (hPQ₂ : P ≠ Q₂)
    (hcross : AreCrossing r v) (hu : IsPMeet Pcal r v u)
    (hv_dist : Distinguishes (UnorientedSep.mk v) Q₁ Q₂) :
    Distinguishes (UnorientedSep.mk u) Q₁ Q₂ := by
  obtain ⟨x, hxv, hxQ₁, hinvQ₂, -⟩ := distinguishes_iff.mp hv_dist
  rcases UnorientedSep.mem_mk_iff.mp hxv with rfl | rfl
  · exact distinguishes_meet_aux hPcal hQ₁ hQ₂ hr hPQ₁.symm hPQ₂.symm hcross hu hxQ₁ hinvQ₂
  · have hvQ₂ : v ∈ Q₂ := by simpa using hinvQ₂
    exact (distinguishes_meet_aux hPcal hQ₂ hQ₁ hr hPQ₂.symm hPQ₁.symm
      hcross hu hvQ₂ hxQ₁).symm

/-- Second part of Lemma 9 (elementwise form): for a finite `Pcal`-submodular separation system
with consistent orientations `Pcal`, any two distinct orientations
`Q₁, Q₂ ∈ nonExclusiveOrientations Pcal` are distinguished by some `UnorientedSep.mk s` with
`s ∈ nestedWithMaxExclusive Pcal`. -/
theorem exists_mem_nestedWithMaxExclusive_distinguishes [Finite α] {Pcal : Set (Set α)}
    (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) (hsub : IsPSubmodular Pcal)
    {Q₁ Q₂ : Set α} (hQ₁ : Q₁ ∈ nonExclusiveOrientations Pcal)
    (hQ₂ : Q₂ ∈ nonExclusiveOrientations Pcal) (hne : Q₁ ≠ Q₂) :
    ∃ s ∈ nestedWithMaxExclusive Pcal, Distinguishes (UnorientedSep.mk s) Q₁ Q₂ := by
  classical
  have hQ₁_mem : Q₁ ∈ Pcal := nonExclusiveOrientations_subset hQ₁
  have hQ₂_mem : Q₂ ∈ Pcal := nonExclusiveOrientations_subset hQ₂
  obtain ⟨horQ₁, _⟩ := hPcal Q₁ hQ₁_mem
  obtain ⟨horQ₂, _⟩ := hPcal Q₂ hQ₂_mem
  let D : Set (UnorientedSep α) := {t : UnorientedSep α | Distinguishes t Q₁ Q₂}
  have hD_fin : D.Finite := Set.toFinite D
  have hD_ne : D.Nonempty := by
    obtain ⟨s₀, -, hs₀⟩ := horQ₁.exists_distinguishes_of_ne horQ₂ hne
    exact ⟨s₀, hs₀⟩
  obtain ⟨s, hs_mem, hs_max⟩ := hD_fin.toFinset.exists_max_image
    (fun t ↦ (nestedMaxExclSet Pcal t).ncard) (hD_fin.toFinset_nonempty.mpr hD_ne)
  have hs_dist : Distinguishes s Q₁ Q₂ := (hD_fin.mem_toFinset).mp hs_mem
  have hs_max' : ∀ t : UnorientedSep α, Distinguishes t Q₁ Q₂ →
      (nestedMaxExclSet Pcal t).ncard ≤ (nestedMaxExclSet Pcal s).ncard :=
    fun t ht ↦ hs_max t ((hD_fin.mem_toFinset).mpr ht)
  by_cases hall : ∀ P ∈ Pcal, ∀ r ∈ maxExclusiveSet Pcal P, s.IsNested (UnorientedSep.mk r)
  · obtain ⟨a, ha_s⟩ := s.exists_rep
    have hs_eq : UnorientedSep.mk a = s := (UnorientedSep.eq_mk_of_mem ha_s).symm
    refine ⟨a, fun P hP r hr ↦ ?_, by rwa [hs_eq]⟩
    rw [hs_eq]
    exact hall P hP r hr
  · exfalso
    push Not at hall
    obtain ⟨P, hP, r₀, hr₀, hnot_nest⟩ := hall
    let M : Set (Set α) := nestedMaxExclSet Pcal s
    have hP_not_M : P ∉ M := fun hPM ↦ hnot_nest (hPM.2 r₀ hr₀)
    let C : Set α :=
      {v : α | v ∈ P ∧ Distinguishes (UnorientedSep.mk v) Q₁ Q₂ ∧
        ∀ P' ∈ M, ∀ r' ∈ maxExclusiveSet Pcal P',
          (UnorientedSep.mk v).IsNested (UnorientedSep.mk r')}
    have hC_ne : C.Nonempty := by
      obtain ⟨a, ha_s⟩ := s.exists_rep
      have hs_eq : UnorientedSep.mk a = s := (UnorientedSep.eq_mk_of_mem ha_s).symm
      have horP : IsOrientation P := (hPcal P hP).1
      rw [isOrientation_def] at horP
      rcases horP.mem_or_sepInv_mem (Set.mem_univ a) with haP | hinvP
      · exact ⟨a, haP, hs_eq.symm ▸ hs_dist, fun P' hP' r' hr' ↦ by
          rw [hs_eq]; exact hP'.2 r' hr'⟩
      · exact ⟨sepInv a, hinvP, by rwa [UnorientedSep.mk_sepInv, hs_eq], fun P' hP' r' hr' ↦ by
          rw [UnorientedSep.mk_sepInv, hs_eq]; exact hP'.2 r' hr'⟩
    obtain ⟨v, hv_min⟩ := (Set.toFinite C).exists_minimal hC_ne
    have hvP : v ∈ P := hv_min.1.1
    have hv_dist : Distinguishes (UnorientedSep.mk v) Q₁ Q₂ := hv_min.1.2.1
    have hv_M : ∀ P' ∈ M, ∀ r' ∈ maxExclusiveSet Pcal P',
        (UnorientedSep.mk v).IsNested (UnorientedSep.mk r') := hv_min.1.2.2
    have hv_nest_P : ∀ r ∈ maxExclusiveSet Pcal P,
        (UnorientedSep.mk v).IsNested (UnorientedSep.mk r) := by
      by_contra hnot
      push Not at hnot
      obtain ⟨r, hr, hnot_rv⟩ := hnot
      have hcross : AreCrossing r v := areCrossing_iff.mpr fun h ↦
        hnot_rv (UnorientedSep.isNested_mk_iff.mpr h.symm)
      have hr_excl : IsPExclusive Pcal P r := IsPExclusive.of_mem_maxExclusiveSet hr
      rcases hsub hcross with ⟨w, hw⟩ | ⟨u, hu⟩
      · have hwP : w ∈ P := hw.mem hP hr_excl.mem hvP
        have hrw : r ≤ w := hw.isLUB.1 (Set.mem_insert r {v})
        have hvw : v ≤ w := hw.isLUB.1 (Set.mem_insert_of_mem r rfl)
        have hw_excl : IsPExclusive Pcal P w := hr_excl.of_le hPcal hwP hrw
        have hwr : w ≤ r := hr.2 hw_excl hrw
        exact hnot_rv (UnorientedSep.isNested_mk_iff.mpr (AreNested.of_le (hvw.trans hwr)))
      · have hPQ₁ : P ≠ Q₁ := fun hEq ↦ by
          have hmem := hr
          rw [hEq, (mem_nonExclusiveOrientations_iff.mp hQ₁).2] at hmem
          exact hmem
        have hPQ₂ : P ≠ Q₂ := fun hEq ↦ by
          have hmem := hr
          rw [hEq, (mem_nonExclusiveOrientations_iff.mp hQ₂).2] at hmem
          exact hmem
        have hur : u ≤ r := hu.isGLB.1 (Set.mem_insert r {v})
        have huv : u ≤ v := hu.isGLB.1 (Set.mem_insert_of_mem r rfl)
        have hu_ne_rinv : u ≠ sepInv r := fun hEq ↦
          hnot_rv (UnorientedSep.isNested_mk_iff.mpr
            (areNested_iff.mpr (Or.inr (Or.inr (Or.inr (hEq ▸ huv))))))
        obtain ⟨horP, hconsP⟩ := hPcal P hP
        rw [isOrientation_def] at horP
        have huP : u ∈ P :=
          hconsP.mem_of_le_of_ne_sepInv horP (Set.mem_univ u) hr_excl.mem hur hu_ne_rinv
        have hu_dist : Distinguishes (UnorientedSep.mk u) Q₁ Q₂ :=
          distinguishes_meet_of_crossing hPcal hQ₁_mem hQ₂_mem hr_excl hPQ₁ hPQ₂
            hcross hu hv_dist
        have hu_M : ∀ P' ∈ M, ∀ r' ∈ maxExclusiveSet Pcal P',
            (UnorientedSep.mk u).IsNested (UnorientedSep.mk r') := by
          intro P' hP' r' hr'
          have hPP' : P ≠ P' := fun hEq ↦ hP_not_M (hEq ▸ hP')
          have hrr' : (UnorientedSep.mk r').IsNested (UnorientedSep.mk r) :=
            (UnorientedSep.isNested_mk_iff.mpr
              (areNested_of_mem_maxExclusiveSet_of_ne hPcal hsub hPP' hr hr')).symm
          have hrv' : (UnorientedSep.mk r').IsNested (UnorientedSep.mk v) :=
            (hv_M P' hP' r' hr').symm
          exact (hcross.isNested_of_isGLB hrr' hrv' hu.isGLB).symm
        have hvu : v ≤ u := hv_min.2 ⟨huP, hu_dist, hu_M⟩ huv
        exact hnot_rv (UnorientedSep.isNested_mk_iff.mpr (AreNested.of_le (hvu.trans hur)))
    have hsub_ins : insert P M ⊆ nestedMaxExclSet Pcal (UnorientedSep.mk v) := by
      rintro P' (rfl | hP')
      · exact ⟨hP, hv_nest_P⟩
      · exact ⟨hP'.1, hv_M P' hP'⟩
    have hlt : M.ncard < (insert P M).ncard := by
      rw [Set.ncard_insert_of_notMem hP_not_M (Set.toFinite M)]
      omega
    have hle : (insert P M).ncard ≤ (nestedMaxExclSet Pcal (UnorientedSep.mk v)).ncard :=
      Set.ncard_le_ncard hsub_ins (Set.toFinite _)
    have hmax_v : (nestedMaxExclSet Pcal (UnorientedSep.mk v)).ncard ≤ M.ncard :=
      hs_max' (UnorientedSep.mk v) hv_dist
    exact lt_irrefl _ (hlt.trans_le (hle.trans hmax_v))

/-- In the ambient separation system `α`, `unorientedSet (nestedWithMaxExclusive Pcal)`
distinguishes `nonExclusiveOrientations Pcal`. -/
theorem distinguishesFamily_unorientedSet_nestedWithMaxExclusive [Finite α]
    {Pcal : Set (Set α)} (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q)
    (hsub : IsPSubmodular Pcal) :
    DistinguishesFamily (unorientedSet (nestedWithMaxExclusive Pcal))
      (nonExclusiveOrientations Pcal) := by
  intro Q₁ Q₂ hQ₁ hQ₂ hne
  obtain ⟨s, hs, hdist⟩ :=
    exists_mem_nestedWithMaxExclusive_distinguishes hPcal hsub hQ₁ hQ₂ hne
  exact ⟨UnorientedSep.mk s, mk_mem_unorientedSet hs, hdist⟩

/-- Second part of Lemma 9 (subsystem form): the restricted separation system
`SepSub (nestedWithMaxExclusive Pcal) _` distinguishes `reducedOrientations Pcal`. -/
theorem distinguishesFamily_reducedOrientations [Finite α] {Pcal : Set (Set α)}
    (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) (hsub : IsPSubmodular Pcal) :
    DistinguishesFamily
      (Set.univ :
        Set (UnorientedSep (SepSub (nestedWithMaxExclusive Pcal)
          (isSepClosed_nestedWithMaxExclusive Pcal))))
      (reducedOrientations Pcal) := by
  intro R₁ R₂ hR₁ hR₂ hR_ne
  obtain ⟨Q₁, hQ₁, rfl⟩ := (mem_reducedOrientations_iff).mp hR₁
  obtain ⟨Q₂, hQ₂, rfl⟩ := (mem_reducedOrientations_iff).mp hR₂
  have hQ_ne : Q₁ ≠ Q₂ := fun hEq ↦ hR_ne (hEq ▸ rfl)
  obtain ⟨s, hs, hdist⟩ :=
    exists_mem_nestedWithMaxExclusive_distinguishes hPcal hsub hQ₁ hQ₂ hQ_ne
  refine ⟨UnorientedSep.mk ⟨s, hs⟩, Set.mem_univ _, ?_⟩
  rw [← SepSub.distinguishes_toAmbientUnoriented_iff, SepSub.toAmbientUnoriented_mk]
  exact hdist

/-- Restriction of orientations to `SepSub (nestedWithMaxExclusive Pcal) _` is injective on
`nonExclusiveOrientations Pcal`. -/
theorem injOn_restrict_nestedWithMaxExclusive_nonExclusiveOrientations [Finite α]
    {Pcal : Set (Set α)} (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q)
    (hsub : IsPSubmodular Pcal) :
    Set.InjOn
      (fun Q : Set α ↦
        {x : SepSub (nestedWithMaxExclusive Pcal) (isSepClosed_nestedWithMaxExclusive Pcal) |
          x.val ∈ Q})
      (nonExclusiveOrientations Pcal) := by
  intro Q₁ hQ₁ Q₂ hQ₂ hEq
  by_contra hne
  obtain ⟨s, hs, hdist⟩ :=
    exists_mem_nestedWithMaxExclusive_distinguishes hPcal hsub hQ₁ hQ₂ hne
  obtain ⟨a, has, haQ₁, hinvQ₂, ha_ne⟩ := distinguishes_iff.mp hdist
  have ha_mem : a ∈ nestedWithMaxExclusive Pcal := by
    rcases UnorientedSep.mem_mk_iff.mp has with rfl | rfl
    · exact hs
    · exact (isSepClosed_nestedWithMaxExclusive Pcal).sepInv_mem hs
  have hxQ₁ : (⟨a, ha_mem⟩ :
      SepSub (nestedWithMaxExclusive Pcal) (isSepClosed_nestedWithMaxExclusive Pcal)) ∈
      {x : SepSub (nestedWithMaxExclusive Pcal) (isSepClosed_nestedWithMaxExclusive Pcal) |
        x.val ∈ Q₁} := haQ₁
  dsimp only at hEq
  rw [hEq] at hxQ₁
  have horQ₂ : IsOrientation Q₂ := (hPcal Q₂ (nonExclusiveOrientations_subset hQ₂)).1
  rw [isOrientation_def] at horQ₂
  exact horQ₂.not_mem_of_sepInv_mem ha_ne hinvQ₂ hxQ₁

/-- A set `N` of unoriented separations of `SepSub (nestedWithMaxExclusive Pcal) _` distinguishes
`reducedOrientations Pcal` if and only if its ambient image `SepSub.toAmbientUnoriented '' N`
distinguishes `nonExclusiveOrientations Pcal`. -/
theorem distinguishesFamily_toAmbientUnoriented_nonExclusiveOrientations_iff [Finite α]
    {Pcal : Set (Set α)} (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q)
    (hsub : IsPSubmodular Pcal)
    {N : Set (UnorientedSep (SepSub (nestedWithMaxExclusive Pcal)
      (isSepClosed_nestedWithMaxExclusive Pcal)))} :
    DistinguishesFamily (SepSub.toAmbientUnoriented '' N) (nonExclusiveOrientations Pcal) ↔
      DistinguishesFamily N (reducedOrientations Pcal) :=
  distinguishesFamily_toAmbientUnoriented_iff
    (injOn_restrict_nestedWithMaxExclusive_nonExclusiveOrientations hPcal hsub)

end ReducedDistinguishes

/-! ### Cardinality Reduction and Nestedness with Exclusive Representatives -/

section ReducedCardinality
variable {α : Type*} [PartialOrder α] [SepInvolution α] [IsOrderReversingInvolution α]

/-- `reducedOrientations Pcal` has the same cardinality as `nonExclusiveOrientations Pcal`. -/
theorem ncard_reducedOrientations_eq [Finite α] {Pcal : Set (Set α)}
    (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) (hsub : IsPSubmodular Pcal) :
    (reducedOrientations Pcal).ncard = (nonExclusiveOrientations Pcal).ncard := by
  rw [reducedOrientations_def, restrictOrientations_def]
  exact (injOn_restrict_nestedWithMaxExclusive_nonExclusiveOrientations hPcal hsub).ncard_image

/-- When `α` is non-empty and finite and `Pcal` is non-empty, `nonExclusiveOrientations Pcal` is
strictly smaller in cardinality than `Pcal`. -/
theorem ncard_nonExclusiveOrientations_lt_of_nonempty [Finite α] [Nonempty α]
    {Pcal : Set (Set α)} (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q)
    (hsub : IsPSubmodular Pcal) (hne : Pcal.Nonempty) :
    (nonExclusiveOrientations Pcal).ncard < Pcal.ncard := by
  obtain ⟨P, hP, hMP⟩ := exists_maxExclusiveSet_nonempty hPcal hsub hne
  have hP_not_mem : P ∉ nonExclusiveOrientations Pcal := fun hmem ↦ by
    rw [mem_nonExclusiveOrientations_iff] at hmem
    obtain ⟨r, hr⟩ := hMP
    rw [hmem.2] at hr
    exact hr
  exact Set.ncard_lt_ncard ⟨nonExclusiveOrientations_subset, fun hsub' ↦ hP_not_mem (hsub' hP)⟩
    (Set.toFinite Pcal)

/-- When `α` is non-empty and finite and `Pcal` is non-empty, `reducedOrientations Pcal` is
strictly smaller in cardinality than `Pcal`. -/
theorem ncard_reducedOrientations_lt_of_nonempty [Finite α] [Nonempty α]
    {Pcal : Set (Set α)} (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q)
    (hsub : IsPSubmodular Pcal) (hne : Pcal.Nonempty) :
    (reducedOrientations Pcal).ncard < Pcal.ncard := by
  rw [ncard_reducedOrientations_eq hPcal hsub]
  exact ncard_nonExclusiveOrientations_lt_of_nonempty hPcal hsub hne

private lemma nonempty_of_one_lt_ncard {β : Type*} {Pcal : Set (Set β)}
    (hcard : 1 < Pcal.ncard) : Nonempty β := by
  by_contra hempty
  have : Subsingleton (Set β) := ⟨fun _ _ ↦ Set.ext fun a ↦ (hempty ⟨a⟩).elim⟩
  exact absurd hcard (not_lt.mpr (Set.ncard_le_one_of_subsingleton Pcal))

/-- Strict inductive cardinality decrease: for any finite `Pcal`-submodular system with
`1 < Pcal.ncard`, `(reducedOrientations Pcal).ncard < Pcal.ncard`. -/
theorem ncard_reducedOrientations_lt [Finite α] {Pcal : Set (Set α)}
    (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) (hsub : IsPSubmodular Pcal)
    (hcard : 1 < Pcal.ncard) :
    (reducedOrientations Pcal).ncard < Pcal.ncard := by
  have : Nonempty α := nonempty_of_one_lt_ncard hcard
  have hne : Pcal.Nonempty := (Set.ncard_pos (Set.toFinite Pcal)).mp (by omega)
  exact ncard_reducedOrientations_lt_of_nonempty hPcal hsub hne

/-- Every unoriented separation `s ∈ unorientedSet (nestedWithMaxExclusive Pcal)` is nested with
the canonical `P`-exclusive representative `UnorientedSep.mk (repSep Pcal P hne)` for every
`P ∈ Pcal` with non-empty `maxExclusiveSet Pcal P` (when `Pcal` has at least one other member). -/
theorem isNested_repSep_of_mem_unorientedSet_nestedWithMaxExclusive [Finite α]
    {Pcal : Set (Set α)} (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q)
    (hsub : IsPSubmodular Pcal) {P : Set α} (hP : P ∈ Pcal) (hQ : ∃ Q ∈ Pcal, Q ≠ P)
    (hne : (maxExclusiveSet Pcal P).Nonempty)
    {s : UnorientedSep α} (hs : s ∈ unorientedSet (nestedWithMaxExclusive Pcal)) :
    s.IsNested (UnorientedSep.mk (repSep Pcal P hne)) := by
  obtain ⟨a, ha, rfl⟩ := mem_unorientedSet_iff.mp hs
  exact repSep_isNested_of_forall_mem hPcal hsub hP hQ hne fun r hr ↦ ha hP hr

end ReducedCardinality

end Papers.arxiv_2009_02091
