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


/-!
# $\mathcal{P}$-Exclusivity, Maximal Exclusive Sets $M_P$, and Reduction Invariants

Theory of $P$-exclusive separations, upward persistence of exclusivity, maximal exclusive sets
$M_P$, pairwise nestedness between $M_P$ and $M_{P'}$ for distinct $P \neq P'$, pairwise crossing
inside $M_P$ when $|\mathcal{P}| > 1$, and separation-isomorphism equivariance of the inductive
reduction carriers $(\vec{S}', \mathcal{P}')$.

## Main declarations

- `Papers.arxiv_2009_02091.IsPExclusive`, `Papers.arxiv_2009_02091.IsExclusive`,
  `Papers.arxiv_2009_02091.IsPExclusive.of_le`, `Papers.arxiv_2009_02091.maxExclusiveSet`,
  `Papers.arxiv_2009_02091.mem_maxExclusiveSet_iff_maximal_mem_and_isExclusive`,
  `Papers.arxiv_2009_02091.SepIso.isPExclusive_image_iff`,
  `Papers.arxiv_2009_02091.SepIso.isExclusive_image_iff`,
  `Papers.arxiv_2009_02091.SepIso.image_maxExclusiveSet`.
- `Papers.arxiv_2009_02091.areNested_of_mem_maxExclusiveSet_of_ne`,
  `Papers.arxiv_2009_02091.areCrossing_of_mem_maxExclusiveSet_of_ne`.
- `Papers.arxiv_2009_02091.nestedWithMaxExclusive`,
  `Papers.arxiv_2009_02091.isSepClosed_nestedWithMaxExclusive`,
  `Papers.arxiv_2009_02091.nonExclusiveOrientations`,
  `Papers.arxiv_2009_02091.reducedOrientations`,
  `Papers.arxiv_2009_02091.SepIso.image_nestedWithMaxExclusive`,
  `Papers.arxiv_2009_02091.SepIso.image_nonExclusiveOrientations`,
  `Papers.arxiv_2009_02091.SepIso.restrictNestedWithMaxExclusive`,
  `Papers.arxiv_2009_02091.SepIso.image_restrictNestedWithMaxExclusive_reducedOrientations`
  (and `SepIso.toAmbientUnoriented_restrictNestedWithMaxExclusive_mapUnoriented`
  inside `Papers.arxiv_2009_02091`).

## Source correspondence

Corresponds to `canonicalsubmodular.tex`, Section 4:

- Section 4 (exclusivity, maximal exclusive sets $M_P$, and inline crossing claim):
  `Papers.arxiv_2009_02091.IsPExclusive`, `Papers.arxiv_2009_02091.IsExclusive`,
  `Papers.arxiv_2009_02091.IsPExclusive.of_le`, `Papers.arxiv_2009_02091.maxExclusiveSet`,
  `Papers.arxiv_2009_02091.mem_maxExclusiveSet_iff_maximal_mem_and_isExclusive`,
  `Papers.arxiv_2009_02091.SepIso.image_maxExclusiveSet`,
  `Papers.arxiv_2009_02091.areCrossing_of_mem_maxExclusiveSet_of_ne`.
- Lemma 7: `Papers.arxiv_2009_02091.areNested_of_mem_maxExclusiveSet_of_ne`.
- Section 4 (reduction system $(\vec{S}', \mathcal{P}')$ and canonical invariance):
  `Papers.arxiv_2009_02091.nestedWithMaxExclusive`,
  `Papers.arxiv_2009_02091.isSepClosed_nestedWithMaxExclusive`,
  `Papers.arxiv_2009_02091.nonExclusiveOrientations`,
  `Papers.arxiv_2009_02091.reducedOrientations`,
  `Papers.arxiv_2009_02091.SepIso.image_nestedWithMaxExclusive`,
  `Papers.arxiv_2009_02091.SepIso.image_nonExclusiveOrientations`,
  `Papers.arxiv_2009_02091.SepIso.restrictNestedWithMaxExclusive`.
-/

@[expose] public section

namespace Papers.arxiv_2009_02091

open Separation

/-! ### Exclusivity, Maximal Exclusive Sets $M_P$, and Pairwise Nestedness -/

section ExclusiveBasic
variable {α : Type*}

/-- A separation `a` is *`P`-exclusive* for `Pcal` if `P ∈ Pcal`, `a ∈ P`, and `P` is the unique
member of `Pcal` containing `a`. -/
def IsPExclusive (Pcal : Set (Set α)) (P : Set α) (a : α) : Prop :=
  P ∈ Pcal ∧ a ∈ P ∧ ∀ ⦃Q⦄, Q ∈ Pcal → a ∈ Q → Q = P

theorem isPExclusive_def (Pcal : Set (Set α)) (P : Set α) (a : α) :
    IsPExclusive Pcal P a = (P ∈ Pcal ∧ a ∈ P ∧ ∀ ⦃Q⦄, Q ∈ Pcal → a ∈ Q → Q = P) :=
  rfl

@[grind =] theorem isPExclusive_iff {Pcal : Set (Set α)} {P : Set α} {a : α} :
    IsPExclusive Pcal P a ↔ P ∈ Pcal ∧ a ∈ P ∧ ∀ ⦃Q⦄, Q ∈ Pcal → a ∈ Q → Q = P :=
  Iff.rfl

theorem IsPExclusive.mem_pcal {Pcal : Set (Set α)} {P : Set α} {a : α}
    (h : IsPExclusive Pcal P a) : P ∈ Pcal :=
  h.1

theorem IsPExclusive.mem {Pcal : Set (Set α)} {P : Set α} {a : α}
    (h : IsPExclusive Pcal P a) : a ∈ P :=
  h.2.1

theorem IsPExclusive.eq_of_mem {Pcal : Set (Set α)} {P Q : Set α} {a : α}
    (h : IsPExclusive Pcal P a) (hQ : Q ∈ Pcal) (haQ : a ∈ Q) : Q = P :=
  h.2.2 hQ haQ

theorem IsPExclusive.not_mem_of_ne {Pcal : Set (Set α)} {P Q : Set α} {a : α}
    (h : IsPExclusive Pcal P a) (hQ : Q ∈ Pcal) (hne : Q ≠ P) : a ∉ Q :=
  fun haQ ↦ hne (h.eq_of_mem hQ haQ)

/-- A separation `a` is *exclusive* for `Pcal` if it is `P`-exclusive for some `P ∈ Pcal`. -/
def IsExclusive (Pcal : Set (Set α)) (a : α) : Prop :=
  ∃ P, IsPExclusive Pcal P a

theorem isExclusive_def (Pcal : Set (Set α)) (a : α) :
    IsExclusive Pcal a = ∃ P, IsPExclusive Pcal P a :=
  rfl

theorem isExclusive_iff {Pcal : Set (Set α)} {a : α} :
    IsExclusive Pcal a ↔ ∃ P, IsPExclusive Pcal P a :=
  Iff.rfl

/-- A separation `a` is exclusive for `Pcal` if and only if it belongs to a unique `P ∈ Pcal`. -/
theorem isExclusive_iff_existsUnique {Pcal : Set (Set α)} {a : α} :
    IsExclusive Pcal a ↔ ∃! P, P ∈ Pcal ∧ a ∈ P :=
  ⟨fun ⟨P, hP, haP, huniq⟩ ↦ ⟨P, ⟨hP, haP⟩, fun _ ⟨hQ, haQ⟩ ↦ huniq hQ haQ⟩,
    fun ⟨P, ⟨hP, haP⟩, huniq⟩ ↦ ⟨P, hP, haP, fun Q hQ haQ ↦ huniq Q ⟨hQ, haQ⟩⟩⟩

end ExclusiveBasic

section ExclusiveInvolution
variable {α : Type*} [SepInvolution α]

/-- If `a` is `P`-exclusive for `Pcal` and `Q ∈ Pcal` is an orientation distinct from `P`, then
`sepInv a ∈ Q`. -/
theorem IsPExclusive.sepInv_mem_of_ne {Pcal : Set (Set α)} {P Q : Set α} {a : α}
    (h : IsPExclusive Pcal P a) (horQ : IsOrientation Q) (hQ : Q ∈ Pcal) (hne : Q ≠ P) :
    sepInv a ∈ Q := by
  rw [isOrientation_def] at horQ
  exact horQ.sepInv_mem_of_not_mem (Set.mem_univ a) (h.not_mem_of_ne hQ hne)

/-- If `a` is `P`-exclusive for `Pcal` and there exists an orientation `Q ∈ Pcal` distinct from
`P`, then `a` is non-degenerate (`a ≠ sepInv a`). -/
theorem IsPExclusive.ne_sepInv_of_exists_ne {Pcal : Set (Set α)} {P Q : Set α} {a : α}
    (h : IsPExclusive Pcal P a) (horQ : IsOrientation Q) (hQ : Q ∈ Pcal) (hne : Q ≠ P) :
    a ≠ sepInv a := by
  intro hEq
  have hinvQ : sepInv a ∈ Q := h.sepInv_mem_of_ne horQ hQ hne
  rw [← hEq] at hinvQ
  exact h.not_mem_of_ne hQ hne hinvQ

end ExclusiveInvolution

section MaxExclusive
variable {α : Type*} [PartialOrder α]

/-- The set $M_P$ of maximal `P`-exclusive separations for `Pcal`. -/
def maxExclusiveSet (Pcal : Set (Set α)) (P : Set α) : Set α :=
  {a : α | Maximal (IsPExclusive Pcal P) a}

theorem maxExclusiveSet_def (Pcal : Set (Set α)) (P : Set α) :
    maxExclusiveSet Pcal P = {a : α | Maximal (IsPExclusive Pcal P) a} :=
  rfl

@[simp, grind =] theorem mem_maxExclusiveSet_iff {Pcal : Set (Set α)} {P : Set α} {a : α} :
    a ∈ maxExclusiveSet Pcal P ↔ Maximal (IsPExclusive Pcal P) a :=
  Iff.rfl

/-- Every element of `maxExclusiveSet Pcal P` is `P`-exclusive for `Pcal`. -/
theorem IsPExclusive.of_mem_maxExclusiveSet {Pcal : Set (Set α)} {P : Set α} {a : α}
    (h : a ∈ maxExclusiveSet Pcal P) : IsPExclusive Pcal P a :=
  h.prop

/-- If `P ∉ Pcal`, then `maxExclusiveSet Pcal P` is empty. -/
theorem not_mem_pcal_maxExclusiveSet_eq_empty {Pcal : Set (Set α)} {P : Set α} (hP : P ∉ Pcal) :
    maxExclusiveSet Pcal P = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ha ↦ hP (IsPExclusive.of_mem_maxExclusiveSet ha).mem_pcal

end MaxExclusive

section UpwardPersistenceAndMaxChar
variable {α : Type*} [PartialOrder α] [SepInvolution α]

/-- Upward persistence of `P`-exclusivity across a family of consistent orientations: if `r` is
`P`-exclusive for `Pcal`, `s ∈ P`, and `r ≤ s`, then `s` is also `P`-exclusive for `Pcal`. -/
theorem IsPExclusive.of_le {Pcal : Set (Set α)}
    (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q)
    {P : Set α} {r s : α} (hr : IsPExclusive Pcal P r) (hsP : s ∈ P) (hle : r ≤ s) :
    IsPExclusive Pcal P s := by
  refine ⟨hr.mem_pcal, hsP, fun Q hQ hsQ ↦ ?_⟩
  by_contra hne
  obtain ⟨horQ, hconsQ⟩ := hPcal Q hQ
  obtain ⟨horP, -⟩ := hPcal P hr.mem_pcal
  have hr_ne_inv : r ≠ sepInv s := by
    rintro rfl
    have hne_self : sepInv s ≠ sepInv (sepInv s) :=
      hr.ne_sepInv_of_exists_ne horQ hQ hne
    rw [isOrientation_def] at horP
    exact horP.not_mem_of_sepInv_mem hne_self (by simpa using hsP) hr.mem
  rw [isOrientation_def] at horQ
  exact hr.not_mem_of_ne hQ hne
    (hconsQ.mem_of_le_of_ne_sepInv horQ (Set.mem_univ r) hsQ hle hr_ne_inv)

/-- For a family `Pcal` of consistent orientations and `P ∈ Pcal`, an element `a` belongs to
`maxExclusiveSet Pcal P` if and only if `a` is maximal in `P` and exclusive for `Pcal`. -/
theorem mem_maxExclusiveSet_iff_maximal_mem_and_isExclusive {Pcal : Set (Set α)}
    (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) {P : Set α} (hP : P ∈ Pcal) {a : α} :
    a ∈ maxExclusiveSet Pcal P ↔ Maximal (· ∈ P) a ∧ IsExclusive Pcal a := by
  rw [mem_maxExclusiveSet_iff, isExclusive_iff]
  refine ⟨fun ha ↦ ?_, fun ⟨hmaxP, Q, hQ_excl⟩ ↦ ?_⟩
  · refine ⟨⟨ha.1.mem, fun b hbP hab ↦ ha.2 (ha.1.of_le hPcal hbP hab) hab⟩,
      P, ha.1⟩
  · have hQP : Q = P := (hQ_excl.eq_of_mem hP hmaxP.1).symm
    subst hQP
    exact ⟨hQ_excl, fun b hb hab ↦ hmaxP.2 hb.mem hab⟩

private lemma not_isPJoin_sepInv_of_mem_maxExclusiveSet_of_ne {Pcal : Set (Set α)}
    (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q)
    {P P' : Set α} (hne : P ≠ P') {r s v : α}
    (hr : r ∈ maxExclusiveSet Pcal P) (hs : s ∈ maxExclusiveSet Pcal P')
    (hcross : AreCrossing r s) (hv : IsPJoin Pcal r (sepInv s) v) : False := by
  have hr_excl : IsPExclusive Pcal P r := IsPExclusive.of_mem_maxExclusiveSet hr
  have hs_excl : IsPExclusive Pcal P' s := IsPExclusive.of_mem_maxExclusiveSet hs
  have hP : P ∈ Pcal := hr_excl.mem_pcal
  have hsinvP : sepInv s ∈ P := hs_excl.sepInv_mem_of_ne (hPcal P hP).1 hP hne
  have hvP : v ∈ P := hv.mem hP hr_excl.mem hsinvP
  have hrv : r ≤ v := hv.isLUB.1 (Set.mem_insert r {sepInv s})
  have hsinvv : sepInv s ≤ v := hv.isLUB.1 (Set.mem_insert_of_mem r rfl)
  have hv_excl : IsPExclusive Pcal P v := hr_excl.of_le hPcal hvP hrv
  have hvr : v ≤ r := hr.2 hv_excl hrv
  exact areCrossing_iff.mp hcross (Or.inr (Or.inr (Or.inr (hsinvv.trans hvr))))

end UpwardPersistenceAndMaxChar

section ExclusiveIso
variable {α β : Type*} [PartialOrder α] [SepInvolution α] [PartialOrder β] [SepInvolution β]

private lemma symm_image_family_excl (e : SepIso α β) (Pcal : Set (Set α)) :
    (fun P ↦ e.symm '' P) '' ((fun P ↦ e '' P) '' Pcal) = Pcal := by
  ext P
  simp only [Set.mem_image]
  refine ⟨?_, fun hP ↦ ⟨e '' P, ⟨P, hP, rfl⟩, ?_⟩⟩
  · rintro ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩
    convert hQ using 1
    ext a
    exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx,
      fun ha ↦ ⟨e a, ⟨a, ha, rfl⟩, e.symm_apply_apply a⟩⟩
  · ext a
    exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx,
      fun ha ↦ ⟨e a, ⟨a, ha, rfl⟩, e.symm_apply_apply a⟩⟩

/-- Separation isomorphisms preserve and reflect `P`-exclusivity. -/
@[simp] theorem SepIso.isPExclusive_image_iff (e : SepIso α β) {Pcal : Set (Set α)}
    {P : Set α} {a : α} :
    IsPExclusive ((fun Q ↦ e '' Q) '' Pcal) (e '' P) (e a) ↔ IsPExclusive Pcal P a := by
  have hinj : Function.Injective (fun Q : Set α ↦ e '' Q) :=
    Set.image_injective.mpr (EquivLike.injective e)
  rw [isPExclusive_iff, isPExclusive_iff, hinj.mem_set_image, e.mem_image_iff]
  refine and_congr_right' (and_congr_right' ⟨fun h Q hQ haQ ↦ ?_, fun h ↦ ?_⟩)
  · exact hinj (h ⟨Q, hQ, rfl⟩ ⟨a, haQ, rfl⟩)
  · rintro _ ⟨Q, hQ, rfl⟩ haQ
    exact congrArg _ (h hQ (e.mem_image_iff.mp haQ))

/-- Separation isomorphisms preserve and reflect exclusivity for `Pcal`. -/
@[simp] theorem SepIso.isExclusive_image_iff (e : SepIso α β) {Pcal : Set (Set α)} {a : α} :
    IsExclusive ((fun Q ↦ e '' Q) '' Pcal) (e a) ↔ IsExclusive Pcal a := by
  rw [isExclusive_iff, isExclusive_iff]
  refine ⟨?_, fun ⟨P, hP⟩ ↦ ⟨e '' P, (SepIso.isPExclusive_image_iff e).mpr hP⟩⟩
  rintro ⟨R, hR⟩
  obtain ⟨P, -, rfl⟩ := hR.mem_pcal
  exact ⟨P, (SepIso.isPExclusive_image_iff e).mp hR⟩

/-- Separation isomorphisms commute with `maxExclusiveSet` unconditionally. -/
@[simp] theorem SepIso.image_maxExclusiveSet (e : SepIso α β) (Pcal : Set (Set α)) (P : Set α) :
    maxExclusiveSet ((fun Q ↦ e '' Q) '' Pcal) (e '' P) = e '' maxExclusiveSet Pcal P := by
  ext b
  rw [mem_maxExclusiveSet_iff]
  refine ⟨fun hb ↦ ?_, ?_⟩
  · refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    rw [mem_maxExclusiveSet_iff]
    refine ⟨?_, fun x hx hle ↦ ?_⟩
    · have hb' : IsPExclusive ((fun Q ↦ e '' Q) '' Pcal) (e '' P) (e (e.symm b)) := by
        simpa using hb.prop
      exact (SepIso.isPExclusive_image_iff e).mp hb'
    · have hx' : IsPExclusive ((fun Q ↦ e '' Q) '' Pcal) (e '' P) (e x) :=
        (SepIso.isPExclusive_image_iff e).mpr hx
      have hle' : b ≤ e x := by
        simpa using (map_le_map_iff e).mpr hle
      exact (map_le_map_iff e).mp (by simpa using hb.2 hx' hle')
  · rintro ⟨a, ha, rfl⟩
    rw [mem_maxExclusiveSet_iff] at ha
    refine ⟨(SepIso.isPExclusive_image_iff e).mpr ha.1, fun y hy hle ↦ ?_⟩
    have hy' : IsPExclusive Pcal P (e.symm y) :=
      (SepIso.isPExclusive_image_iff e).mp (by simpa using hy)
    have hle' : a ≤ e.symm y :=
      (map_le_map_iff e).mp (by simpa using hle)
    simpa using (map_le_map_iff e).mpr (ha.2 hy' hle')

end ExclusiveIso

section MaxExclusiveNestedAndCrossing
variable {α : Type*} [PartialOrder α] [SepInvolution α] [IsOrderReversingInvolution α]

/-- For distinct members `P ≠ P'` of a family `Pcal` of consistent orientations of a
`Pcal`-submodular separation system, every `r ∈ maxExclusiveSet Pcal P` and every
`s ∈ maxExclusiveSet Pcal P'` are nested. -/
theorem areNested_of_mem_maxExclusiveSet_of_ne {Pcal : Set (Set α)}
    (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) (hsub : IsPSubmodular Pcal)
    {P P' : Set α} (hne : P ≠ P') {r s : α}
    (hr : r ∈ maxExclusiveSet Pcal P) (hs : s ∈ maxExclusiveSet Pcal P') :
    AreNested r s := by
  by_contra hnot
  have hcross : AreCrossing r s := areCrossing_iff.mpr hnot
  rcases hsub (areCrossing_sepInv_right.mpr hcross) with ⟨v, hv⟩ | ⟨u, hu⟩
  · exact not_isPJoin_sepInv_of_mem_maxExclusiveSet_of_ne hPcal hne hr hs hcross hv
  · have hu' : IsPJoin Pcal s (sepInv r) (sepInv u) := by
      have hj := (isPMeet_iff_isPJoin_sepInv.mp hu).symm
      rwa [sepInv_idem] at hj
    exact not_isPJoin_sepInv_of_mem_maxExclusiveSet_of_ne hPcal hne.symm hs hr hcross.symm hu'

/-- Whenever `Pcal` is a family of consistent orientations containing at least one orientation
distinct from `P`, any two distinct elements `r ≠ s` of `maxExclusiveSet Pcal P` cross. -/
theorem areCrossing_of_mem_maxExclusiveSet_of_ne {Pcal : Set (Set α)}
    (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) {P : Set α}
    (hQ : ∃ Q ∈ Pcal, Q ≠ P) {r s : α}
    (hr : r ∈ maxExclusiveSet Pcal P) (hs : s ∈ maxExclusiveSet Pcal P) (hne : r ≠ s) :
    AreCrossing r s := by
  rw [areCrossing_iff]
  intro hnest
  obtain ⟨Q, hQ_mem, hQP⟩ := hQ
  obtain ⟨horQ, hconsQ⟩ := hPcal Q hQ_mem
  have hr_excl : IsPExclusive Pcal P r := IsPExclusive.of_mem_maxExclusiveSet hr
  have hs_excl : IsPExclusive Pcal P s := IsPExclusive.of_mem_maxExclusiveSet hs
  obtain ⟨horP, hconsP⟩ := hPcal P hr_excl.mem_pcal
  have hnot_mk : UnorientedSep.mk s ≠ UnorientedSep.mk r := by
    intro hmk
    rcases UnorientedSep.mk_eq_iff.mp hmk with rfl | rfl
    · exact hne rfl
    · rw [isOrientation_def] at horP
      exact horP.not_mem_of_sepInv_mem (hr_excl.ne_sepInv_of_exists_ne horQ hQ_mem hQP)
        hs_excl.mem hr_excl.mem
  rcases areNested_iff.mp hnest with hrs | hrs | hsr | hsr
  · exact hne (le_antisymm hrs (hr.2 hs_excl hrs))
  · have hsinvQ : sepInv s ∈ Q := hs_excl.sepInv_mem_of_ne horQ hQ_mem hQP
    have hrinvQ : sepInv r ∈ Q := hr_excl.sepInv_mem_of_ne horQ hQ_mem hQP
    have hle : sepInv (sepInv s) ≤ sepInv r := by
      simpa using le_sepInv_iff_sepInv_le.mp hrs
    have hmk := hconsQ.eq_mk_of_sepInv_le hsinvQ hrinvQ hle
    rw [UnorientedSep.mk_sepInv, UnorientedSep.mk_sepInv] at hmk
    exact hnot_mk hmk
  · exact hne (le_antisymm (hs.2 hr_excl hsr) hsr)
  · exact hnot_mk (hconsP.eq_mk_of_sepInv_le hs_excl.mem hr_excl.mem hsr)

end MaxExclusiveNestedAndCrossing

/-! ### Reduction Carriers $(\vec{S}', \mathcal{P}')$ and `SepIso` Transport -/

section ReductionCarriers

/-- The set $\vec{S}'$ of oriented separations in `α` whose underlying unoriented separation is
nested with every element of `maxExclusiveSet Pcal P` for all `P ∈ Pcal`. -/
def nestedWithMaxExclusive {α : Type*} [PartialOrder α] [SepInvolution α]
    (Pcal : Set (Set α)) : Set α :=
  {t : α | ∀ ⦃P⦄, P ∈ Pcal → ∀ ⦃r⦄, r ∈ maxExclusiveSet Pcal P →
    (UnorientedSep.mk t).IsNested (UnorientedSep.mk r)}

theorem nestedWithMaxExclusive_def {α : Type*} [PartialOrder α] [SepInvolution α]
    (Pcal : Set (Set α)) :
    nestedWithMaxExclusive Pcal =
      {t : α | ∀ ⦃P⦄, P ∈ Pcal → ∀ ⦃r⦄, r ∈ maxExclusiveSet Pcal P →
        (UnorientedSep.mk t).IsNested (UnorientedSep.mk r)} :=
  rfl

@[simp, grind =] theorem mem_nestedWithMaxExclusive_iff {α : Type*} [PartialOrder α]
    [SepInvolution α] {Pcal : Set (Set α)} {t : α} :
    t ∈ nestedWithMaxExclusive Pcal ↔
      ∀ ⦃P⦄, P ∈ Pcal → ∀ ⦃r⦄, r ∈ maxExclusiveSet Pcal P →
        (UnorientedSep.mk t).IsNested (UnorientedSep.mk r) :=
  Iff.rfl

/-- Under an order-reversing involution, `t ∈ nestedWithMaxExclusive Pcal` holds if and only if
`AreNested t r` for all `P ∈ Pcal` and `r ∈ maxExclusiveSet Pcal P`. -/
theorem mem_nestedWithMaxExclusive_iff_areNested {α : Type*} [PartialOrder α] [SepInvolution α]
    [IsOrderReversingInvolution α] {Pcal : Set (Set α)} {t : α} :
    t ∈ nestedWithMaxExclusive Pcal ↔
      ∀ ⦃P⦄, P ∈ Pcal → ∀ ⦃r⦄, r ∈ maxExclusiveSet Pcal P → AreNested t r := by
  simp [mem_nestedWithMaxExclusive_iff]

/-- `nestedWithMaxExclusive Pcal` is closed under `sepInv`. -/
theorem isSepClosed_nestedWithMaxExclusive {α : Type*} [PartialOrder α] [SepInvolution α]
    (Pcal : Set (Set α)) : IsSepClosed (nestedWithMaxExclusive Pcal) := by
  rw [isSepClosed_iff]
  intro t ht P hP r hr
  rw [UnorientedSep.mk_sepInv]
  exact ht hP hr

/-- The subcollection $\mathcal{P}'$ of members `Q ∈ Pcal` whose maximal exclusive set is empty. -/
def nonExclusiveOrientations {α : Type*} [PartialOrder α] (Pcal : Set (Set α)) : Set (Set α) :=
  {Q ∈ Pcal | maxExclusiveSet Pcal Q = ∅}

theorem nonExclusiveOrientations_def {α : Type*} [PartialOrder α] (Pcal : Set (Set α)) :
    nonExclusiveOrientations Pcal = {Q ∈ Pcal | maxExclusiveSet Pcal Q = ∅} :=
  rfl

@[simp, grind =] theorem mem_nonExclusiveOrientations_iff {α : Type*} [PartialOrder α]
    {Pcal : Set (Set α)} {Q : Set α} :
    Q ∈ nonExclusiveOrientations Pcal ↔ Q ∈ Pcal ∧ maxExclusiveSet Pcal Q = ∅ :=
  Iff.rfl

/-- `nonExclusiveOrientations Pcal` is a subset of `Pcal`. -/
theorem nonExclusiveOrientations_subset {α : Type*} [PartialOrder α] {Pcal : Set (Set α)} :
    nonExclusiveOrientations Pcal ⊆ Pcal :=
  fun _ hQ ↦ hQ.1

/-- The restricted orientation family on `SepSub (nestedWithMaxExclusive Pcal) _` induced by
`nonExclusiveOrientations Pcal`. -/
def reducedOrientations {α : Type*} [PartialOrder α] [SepInvolution α] (Pcal : Set (Set α)) :
    Set (Set (SepSub (nestedWithMaxExclusive Pcal) (isSepClosed_nestedWithMaxExclusive Pcal))) :=
  restrictOrientations (nestedWithMaxExclusive Pcal) (isSepClosed_nestedWithMaxExclusive Pcal)
    (nonExclusiveOrientations Pcal)

theorem reducedOrientations_def {α : Type*} [PartialOrder α] [SepInvolution α]
    (Pcal : Set (Set α)) :
    reducedOrientations Pcal =
      restrictOrientations (nestedWithMaxExclusive Pcal) (isSepClosed_nestedWithMaxExclusive Pcal)
        (nonExclusiveOrientations Pcal) :=
  rfl

theorem mem_reducedOrientations_iff {α : Type*} [PartialOrder α] [SepInvolution α]
    {Pcal : Set (Set α)}
    {Q : Set (SepSub (nestedWithMaxExclusive Pcal) (isSepClosed_nestedWithMaxExclusive Pcal))} :
    Q ∈ reducedOrientations Pcal ↔
      ∃ P ∈ nonExclusiveOrientations Pcal,
        {x : SepSub (nestedWithMaxExclusive Pcal) (isSepClosed_nestedWithMaxExclusive Pcal) |
          x.val ∈ P} = Q :=
  Iff.rfl

/-- Every member of `reducedOrientations Pcal` is an orientation of the reduced separation system
whenever every `Q ∈ Pcal` is an orientation of `α`. -/
theorem isOrientation_of_mem_reducedOrientations {α : Type*} [PartialOrder α] [SepInvolution α]
    {Pcal : Set (Set α)} (hor : ∀ Q ∈ Pcal, IsOrientation Q)
    {Q : Set (SepSub (nestedWithMaxExclusive Pcal) (isSepClosed_nestedWithMaxExclusive Pcal))}
    (hQ : Q ∈ reducedOrientations Pcal) :
    IsOrientation Q :=
  isOrientation_of_mem_restrictOrientations_of_isOrientation
    (fun P hP ↦ hor P (nonExclusiveOrientations_subset hP)) hQ

/-- Every member of `reducedOrientations Pcal` is consistent whenever every `Q ∈ Pcal` is
consistent in `α`. -/
theorem isConsistent_of_mem_reducedOrientations {α : Type*} [PartialOrder α] [SepInvolution α]
    {Pcal : Set (Set α)} (hcons : ∀ Q ∈ Pcal, IsConsistent Q)
    {Q : Set (SepSub (nestedWithMaxExclusive Pcal) (isSepClosed_nestedWithMaxExclusive Pcal))}
    (hQ : Q ∈ reducedOrientations Pcal) :
    IsConsistent Q :=
  isConsistent_of_mem_restrictOrientations
    (fun P hP ↦ hcons P (nonExclusiveOrientations_subset hP)) hQ

end ReductionCarriers

section ReductionIso
variable {α β : Type*} [PartialOrder α] [SepInvolution α] [PartialOrder β] [SepInvolution β]

private lemma image_nestedWithMaxExclusive_subset (e : SepIso α β) (Pcal : Set (Set α)) :
    e '' nestedWithMaxExclusive Pcal ⊆ nestedWithMaxExclusive ((fun Q ↦ e '' Q) '' Pcal) := by
  rintro _ ⟨t, ht, rfl⟩ _ ⟨P, hP, rfl⟩ r' hr'
  rw [SepIso.image_maxExclusiveSet] at hr'
  obtain ⟨r, hr, rfl⟩ := hr'
  rw [← e.mapUnoriented_mk t, ← e.mapUnoriented_mk r, e.mapUnoriented_isNested_iff]
  exact ht hP hr

/-- Separation isomorphisms transport `nestedWithMaxExclusive` equivariantly. -/
@[simp] theorem SepIso.image_nestedWithMaxExclusive (e : SepIso α β) (Pcal : Set (Set α)) :
    e '' nestedWithMaxExclusive Pcal = nestedWithMaxExclusive ((fun Q ↦ e '' Q) '' Pcal) := by
  refine Set.Subset.antisymm (image_nestedWithMaxExclusive_subset e Pcal) (fun b hb ↦ ?_)
  have hb' : e.symm b ∈ nestedWithMaxExclusive Pcal := by
    have hsub := image_nestedWithMaxExclusive_subset e.symm ((fun Q ↦ e '' Q) '' Pcal)
    rw [symm_image_family_excl] at hsub
    exact hsub ⟨b, hb, rfl⟩
  exact ⟨e.symm b, hb', e.apply_symm_apply b⟩

/-- Separation isomorphisms transport `nonExclusiveOrientations` equivariantly. -/
@[simp] theorem SepIso.image_nonExclusiveOrientations (e : SepIso α β) (Pcal : Set (Set α)) :
    (fun Q ↦ e '' Q) '' nonExclusiveOrientations Pcal =
      nonExclusiveOrientations ((fun Q ↦ e '' Q) '' Pcal) := by
  ext R
  refine ⟨?_, ?_⟩
  · rintro ⟨Q, hQ, rfl⟩
    rw [mem_nonExclusiveOrientations_iff] at hQ ⊢
    exact ⟨⟨Q, hQ.1, rfl⟩, by simp [hQ.2]⟩
  · rintro ⟨⟨Q, hQ, rfl⟩, hempty⟩
    rw [SepIso.image_maxExclusiveSet, Set.image_eq_empty] at hempty
    exact ⟨Q, ⟨hQ, hempty⟩, rfl⟩

/-- Restriction of a separation isomorphism `e : SepIso α β` to an isomorphism between the reduced
separation systems `SepSub (nestedWithMaxExclusive Pcal) _` and
`SepSub (nestedWithMaxExclusive ((fun Q ↦ e '' Q) '' Pcal)) _`. -/
def SepIso.restrictNestedWithMaxExclusive (e : SepIso α β) (Pcal : Set (Set α)) :
    SepIso (SepSub (nestedWithMaxExclusive Pcal) (isSepClosed_nestedWithMaxExclusive Pcal))
      (SepSub (nestedWithMaxExclusive ((fun Q ↦ e '' Q) '' Pcal))
        (isSepClosed_nestedWithMaxExclusive ((fun Q ↦ e '' Q) '' Pcal))) where
  toFun x := ⟨e x.val, SepIso.image_nestedWithMaxExclusive e Pcal ▸ ⟨x.val, x.mem, rfl⟩⟩
  invFun y := ⟨e.symm y.val, e.mem_image_iff.mp (by
    rw [e.apply_symm_apply, SepIso.image_nestedWithMaxExclusive]
    exact y.mem)⟩
  left_inv x := SepSub.ext (e.symm_apply_apply x.val)
  right_inv y := SepSub.ext (e.apply_symm_apply y.val)
  map_rel_iff' := map_le_map_iff e
  map_sepInv' x := SepSub.ext (e.map_sepInv x.val)

@[simp] theorem SepIso.val_restrictNestedWithMaxExclusive (e : SepIso α β) (Pcal : Set (Set α))
    (x : SepSub (nestedWithMaxExclusive Pcal) (isSepClosed_nestedWithMaxExclusive Pcal)) :
    (SepIso.restrictNestedWithMaxExclusive e Pcal x).val = e x.val :=
  rfl

@[simp] theorem SepIso.val_restrictNestedWithMaxExclusive_symm (e : SepIso α β)
    (Pcal : Set (Set α))
    (y : SepSub (nestedWithMaxExclusive ((fun Q ↦ e '' Q) '' Pcal))
      (isSepClosed_nestedWithMaxExclusive ((fun Q ↦ e '' Q) '' Pcal))) :
    ((SepIso.restrictNestedWithMaxExclusive e Pcal).symm y).val = e.symm y.val :=
  rfl

/-- Pushing an unoriented separation along `e.restrictNestedWithMaxExclusive Pcal` and then into
the ambient carrier coincides with pushing into the ambient carrier first and then applying
`e.mapUnoriented`. -/
@[simp] theorem SepIso.toAmbientUnoriented_restrictNestedWithMaxExclusive_mapUnoriented
    (e : SepIso α β) (Pcal : Set (Set α))
    (r : UnorientedSep
      (SepSub (nestedWithMaxExclusive Pcal) (isSepClosed_nestedWithMaxExclusive Pcal))) :
    SepSub.toAmbientUnoriented ((SepIso.restrictNestedWithMaxExclusive e Pcal).mapUnoriented r) =
      e.mapUnoriented (SepSub.toAmbientUnoriented r) :=
  UnorientedSep.inductionOn r fun _ ↦ rfl

/-- The restricted separation isomorphism `e.restrictNestedWithMaxExclusive Pcal` transports
`reducedOrientations Pcal` onto `reducedOrientations ((fun Q ↦ e '' Q) '' Pcal)`. -/
@[simp] theorem SepIso.image_restrictNestedWithMaxExclusive_reducedOrientations
    (e : SepIso α β) (Pcal : Set (Set α)) :
    (fun Q ↦ SepIso.restrictNestedWithMaxExclusive e Pcal '' Q) '' reducedOrientations Pcal =
      reducedOrientations ((fun Q ↦ e '' Q) '' Pcal) := by
  rw [reducedOrientations_def, reducedOrientations_def, restrictOrientations_def,
    restrictOrientations_def, ← SepIso.image_nonExclusiveOrientations e Pcal, Set.image_image,
    Set.image_image]
  refine Set.image_congr fun Q _ ↦ ?_
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.val, hx, rfl⟩
  · refine ⟨(SepIso.restrictNestedWithMaxExclusive e Pcal).symm y, ?_,
      (SepIso.restrictNestedWithMaxExclusive e Pcal).apply_symm_apply y⟩
    change e.symm y.val ∈ Q
    exact e.mem_image_iff.mp (by simpa using hy)

end ReductionIso

end Papers.arxiv_2009_02091
