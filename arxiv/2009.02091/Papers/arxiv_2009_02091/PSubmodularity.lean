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
public import Mathlib.Data.Set.Card


/-!
# $\mathcal{P}$-Submodularity and Ambient Structural Submodularity

Theory of $\mathcal{P}$-joins, $\mathcal{P}$-meets, and $\mathcal{P}$-submodularity for
families of orientations in abstract separation systems, isomorphism invariance of
$\mathcal{P}$-submodularity, and deduction of $\mathcal{P}$-submodularity from structural
submodularity of profile families in ambient separation universes.

## Main declarations

- `Papers.arxiv_2009_02091.distinguishes_iff_exists_mem_sepInv_mem_of_isProfileOn`.
- `Papers.arxiv_2009_02091.IsPJoin`, `Papers.arxiv_2009_02091.IsPMeet`,
  `Papers.arxiv_2009_02091.isPMeet_iff_isPJoin_sepInv`,
  `Papers.arxiv_2009_02091.isPJoin_iff_isPMeet_sepInv`,
  `Papers.arxiv_2009_02091.IsPSubmodular`, `Papers.arxiv_2009_02091.SepIso.isPJoin_image_iff`,
  `Papers.arxiv_2009_02091.SepIso.isPMeet_image_iff`,
  `Papers.arxiv_2009_02091.SepIso.isPSubmodular_image_iff`.
- `Papers.arxiv_2009_02091.restrictOrientations`,
  `Papers.arxiv_2009_02091.injOn_restrictOrientations_of_subset`,
  `Papers.arxiv_2009_02091.ncard_restrictOrientations_of_subset`,
  `Papers.arxiv_2009_02091.distinguishesFamily_toAmbientUnoriented_iff`,
  `Papers.arxiv_2009_02091.exists_isPJoin_or_isPMeet_of_isStructurallySubmodular`,
  `Papers.arxiv_2009_02091.isPSubmodular_of_isStructurallySubmodular`.

## Source correspondence

Corresponds to `canonicalsubmodular.tex`, Section 2 and Section 3:

- Section 2 (profile distinguishing remark):
  `Papers.arxiv_2009_02091.distinguishes_iff_exists_mem_sepInv_mem_of_isProfileOn`.
- Section 3 ($\mathcal{P}$-joins, $\mathcal{P}$-meets, $\mathcal{P}$-submodularity, and
  isomorphism invariance):
  `Papers.arxiv_2009_02091.IsPJoin`, `Papers.arxiv_2009_02091.IsPMeet`,
  `Papers.arxiv_2009_02091.isPMeet_iff_isPJoin_sepInv`,
  `Papers.arxiv_2009_02091.isPJoin_iff_isPMeet_sepInv`,
  `Papers.arxiv_2009_02091.IsPSubmodular`, `Papers.arxiv_2009_02091.SepIso.isPJoin_image_iff`,
  `Papers.arxiv_2009_02091.SepIso.isPMeet_image_iff`,
  `Papers.arxiv_2009_02091.SepIso.isPSubmodular_image_iff`.
- Lemma 4: `Papers.arxiv_2009_02091.restrictOrientations`,
  `Papers.arxiv_2009_02091.exists_isPJoin_or_isPMeet_of_isStructurallySubmodular`,
  `Papers.arxiv_2009_02091.isPSubmodular_of_isStructurallySubmodular`.
-/

@[expose] public section

namespace Papers.arxiv_2009_02091

open Separation

/-! ### Profile Distinguishing Characterization -/

/-- When `P` is a profile on `S` in a separation universe `U`, an unoriented separation `s`
distinguishes `P` and `Q` if and only if some orientation `a ∈ s` satisfies `a ∈ P` and
`sepInv a ∈ Q`, since profiles contain no degenerate separations. -/
theorem distinguishes_iff_exists_mem_sepInv_mem_of_isProfileOn {U : Type*} [Lattice U]
    [SepInvolution U] {S P Q : Set U} (hP : IsProfileOn S P) {s : UnorientedSep U} :
    Distinguishes s P Q ↔ ∃ a ∈ s, a ∈ P ∧ sepInv a ∈ Q := by
  rw [distinguishes_iff]
  exact ⟨by rintro ⟨a, has, haP, hinvQ, -⟩; exact ⟨a, has, haP, hinvQ⟩,
    fun ⟨a, has, haP, hinvQ⟩ ↦ ⟨a, has, haP, hinvQ, hP.ne_sepInv haP⟩⟩

/-! ### $\mathcal{P}$-Joins, $\mathcal{P}$-Meets, and $\mathcal{P}$-Submodularity -/

section PJoin
variable {α : Type*} [PartialOrder α]

/-- An element `v` is a *`Pcal`-join* of `a` and `b` if `v` is the least upper bound of `{a, b}` in
`α` and every member `P ∈ Pcal` containing both `a` and `b` also contains `v`. -/
def IsPJoin (Pcal : Set (Set α)) (a b v : α) : Prop :=
  IsLUB {a, b} v ∧ ∀ ⦃P⦄, P ∈ Pcal → a ∈ P → b ∈ P → v ∈ P

theorem isPJoin_def (Pcal : Set (Set α)) (a b v : α) :
    IsPJoin Pcal a b v = (IsLUB {a, b} v ∧ ∀ ⦃P⦄, P ∈ Pcal → a ∈ P → b ∈ P → v ∈ P) :=
  rfl

theorem isPJoin_iff {Pcal : Set (Set α)} {a b v : α} :
    IsPJoin Pcal a b v ↔ IsLUB {a, b} v ∧ ∀ ⦃P⦄, P ∈ Pcal → a ∈ P → b ∈ P → v ∈ P :=
  Iff.rfl

/-- A `Pcal`-join of `a` and `b` is a least upper bound of `{a, b}` in `α`. -/
theorem IsPJoin.isLUB {Pcal : Set (Set α)} {a b v : α} (h : IsPJoin Pcal a b v) :
    IsLUB {a, b} v :=
  h.1

/-- Membership closure of a `Pcal`-join across every `P ∈ Pcal` containing `a` and `b`. -/
theorem IsPJoin.mem {Pcal : Set (Set α)} {a b v : α} (h : IsPJoin Pcal a b v)
    {P : Set α} (hP : P ∈ Pcal) (ha : a ∈ P) (hb : b ∈ P) : v ∈ P :=
  h.2 hP ha hb

/-- Symmetry of `IsPJoin` in its two separation arguments. -/
theorem IsPJoin.symm {Pcal : Set (Set α)} {a b v : α} (h : IsPJoin Pcal a b v) :
    IsPJoin Pcal b a v :=
  ⟨by simpa [Set.pair_comm] using h.1, fun _ hP hb ha ↦ h.2 hP ha hb⟩

/-- Antitone restriction of `IsPJoin` to a subcollection `Pcal ⊆ Qcal`. -/
theorem IsPJoin.mono_pcal {Pcal Qcal : Set (Set α)} {a b v : α}
    (h : IsPJoin Qcal a b v) (hsub : Pcal ⊆ Qcal) : IsPJoin Pcal a b v :=
  ⟨h.1, fun _ hP ha hb ↦ h.2 (hsub hP) ha hb⟩

end PJoin

section PMeet
variable {α : Type*} [PartialOrder α] [SepInvolution α]

/-- An element `u` is a *`Pcal`-meet* of `a` and `b` if `u` is the greatest lower bound of `{a, b}`
in `α` and every member `P ∈ Pcal` containing both `sepInv a` and `sepInv b` also contains
`sepInv u`. -/
def IsPMeet (Pcal : Set (Set α)) (a b u : α) : Prop :=
  IsGLB {a, b} u ∧ ∀ ⦃P⦄, P ∈ Pcal → sepInv a ∈ P → sepInv b ∈ P → sepInv u ∈ P

theorem isPMeet_def (Pcal : Set (Set α)) (a b u : α) :
    IsPMeet Pcal a b u =
      (IsGLB {a, b} u ∧ ∀ ⦃P⦄, P ∈ Pcal → sepInv a ∈ P → sepInv b ∈ P → sepInv u ∈ P) :=
  rfl

theorem isPMeet_iff {Pcal : Set (Set α)} {a b u : α} :
    IsPMeet Pcal a b u ↔
      IsGLB {a, b} u ∧ ∀ ⦃P⦄, P ∈ Pcal → sepInv a ∈ P → sepInv b ∈ P → sepInv u ∈ P :=
  Iff.rfl

/-- A `Pcal`-meet of `a` and `b` is a greatest lower bound of `{a, b}` in `α`. -/
theorem IsPMeet.isGLB {Pcal : Set (Set α)} {a b u : α} (h : IsPMeet Pcal a b u) :
    IsGLB {a, b} u :=
  h.1

/-- Inverse-membership closure of a `Pcal`-meet across every `P ∈ Pcal` containing `sepInv a` and
`sepInv b`. -/
theorem IsPMeet.sepInv_mem {Pcal : Set (Set α)} {a b u : α} (h : IsPMeet Pcal a b u)
    {P : Set α} (hP : P ∈ Pcal) (ha : sepInv a ∈ P) (hb : sepInv b ∈ P) : sepInv u ∈ P :=
  h.2 hP ha hb

/-- Symmetry of `IsPMeet` in its two separation arguments. -/
theorem IsPMeet.symm {Pcal : Set (Set α)} {a b u : α} (h : IsPMeet Pcal a b u) :
    IsPMeet Pcal b a u :=
  ⟨by simpa [Set.pair_comm] using h.1, fun _ hP hb ha ↦ h.2 hP ha hb⟩

/-- Antitone restriction of `IsPMeet` to a subcollection `Pcal ⊆ Qcal`. -/
theorem IsPMeet.mono_pcal {Pcal Qcal : Set (Set α)} {a b u : α}
    (h : IsPMeet Qcal a b u) (hsub : Pcal ⊆ Qcal) : IsPMeet Pcal a b u :=
  ⟨h.1, fun _ hP ha hb ↦ h.2 (hsub hP) ha hb⟩

end PMeet

section PJoinMeetDuality
variable {α : Type*} [PartialOrder α] [SepInvolution α] [IsOrderReversingInvolution α]

/-- De Morgan duality between `Pcal`-meets and `Pcal`-joins: `u` is a `Pcal`-meet of `a` and `b` if
and only if `sepInv u` is a `Pcal`-join of `sepInv a` and `sepInv b`. -/
theorem isPMeet_iff_isPJoin_sepInv {Pcal : Set (Set α)} {a b u : α} :
    IsPMeet Pcal a b u ↔ IsPJoin Pcal (sepInv a) (sepInv b) (sepInv u) := by
  rw [isPMeet_iff, isPJoin_iff, isGLB_pair_iff_isLUB_sepInv]

/-- De Morgan duality between `Pcal`-joins and `Pcal`-meets: `v` is a `Pcal`-join of `a` and `b` if
and only if `sepInv v` is a `Pcal`-meet of `sepInv a` and `sepInv b`. -/
theorem isPJoin_iff_isPMeet_sepInv {Pcal : Set (Set α)} {a b v : α} :
    IsPJoin Pcal a b v ↔ IsPMeet Pcal (sepInv a) (sepInv b) (sepInv v) := by
  rw [isPMeet_iff_isPJoin_sepInv, sepInv_idem, sepInv_idem, sepInv_idem]

end PJoinMeetDuality

section PSubmodularDefs
variable {α : Type*} [PartialOrder α] [SepInvolution α]

/-- A separation poset `α` is *`Pcal`-submodular* if every pair of crossing oriented separations
`a` and `b` admits either a `Pcal`-join or a `Pcal`-meet in `α`. -/
def IsPSubmodular (Pcal : Set (Set α)) : Prop :=
  ∀ ⦃a b : α⦄, AreCrossing a b → (∃ v, IsPJoin Pcal a b v) ∨ (∃ u, IsPMeet Pcal a b u)

theorem isPSubmodular_def (Pcal : Set (Set α)) :
    IsPSubmodular Pcal =
      (∀ ⦃a b : α⦄, AreCrossing a b → (∃ v, IsPJoin Pcal a b v) ∨ (∃ u, IsPMeet Pcal a b u)) :=
  rfl

theorem isPSubmodular_iff {Pcal : Set (Set α)} :
    IsPSubmodular Pcal ↔
      ∀ ⦃a b : α⦄, AreCrossing a b → (∃ v, IsPJoin Pcal a b v) ∨ (∃ u, IsPMeet Pcal a b u) :=
  Iff.rfl

/-- If `α` is `Qcal`-submodular, then `α` is `Pcal`-submodular for every subcollection
`Pcal ⊆ Qcal`. -/
theorem IsPSubmodular.mono {Pcal Qcal : Set (Set α)}
    (h : IsPSubmodular Qcal) (hsub : Pcal ⊆ Qcal) : IsPSubmodular Pcal :=
  fun _ _ hcross ↦ (h hcross).imp
    (fun ⟨v, hv⟩ ↦ ⟨v, hv.mono_pcal hsub⟩)
    (fun ⟨u, hu⟩ ↦ ⟨u, hu.mono_pcal hsub⟩)

end PSubmodularDefs

section PSubmodularIso
variable {α β : Type*} [PartialOrder α] [SepInvolution α] [PartialOrder β] [SepInvolution β]

private lemma symm_image_set (e : SepIso α β) (S : Set α) :
    e.symm '' (e '' S) = S := by
  ext a
  exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx,
    fun ha ↦ ⟨e a, ⟨a, ha, rfl⟩, e.symm_apply_apply a⟩⟩

private lemma symm_image_family (e : SepIso α β) (Pcal : Set (Set α)) :
    (fun P ↦ e.symm '' P) '' ((fun P ↦ e '' P) '' Pcal) = Pcal := by
  ext P
  simp [Set.mem_image, symm_image_set]

/-- Separation isomorphisms preserve and reflect `Pcal`-joins. -/
@[simp] theorem SepIso.isPJoin_image_iff (e : SepIso α β) {Pcal : Set (Set α)} {a b v : α} :
    IsPJoin ((fun P ↦ e '' P) '' Pcal) (e a) (e b) (e v) ↔ IsPJoin Pcal a b v := by
  rw [isPJoin_iff, isPJoin_iff, e.isLUB_pair_iff]
  refine and_congr_right' ⟨fun h P hP ha hb ↦ ?_, fun h ↦ ?_⟩
  · exact e.mem_image_iff.mp (h ⟨P, hP, rfl⟩ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)
  · rintro _ ⟨P, hP, rfl⟩ ha hb
    exact ⟨v, h hP (e.mem_image_iff.mp ha) (e.mem_image_iff.mp hb), rfl⟩

/-- Separation isomorphisms preserve and reflect `Pcal`-meets. -/
@[simp] theorem SepIso.isPMeet_image_iff (e : SepIso α β) {Pcal : Set (Set α)} {a b u : α} :
    IsPMeet ((fun P ↦ e '' P) '' Pcal) (e a) (e b) (e u) ↔ IsPMeet Pcal a b u := by
  rw [isPMeet_iff, isPMeet_iff, e.isGLB_pair_iff]
  refine and_congr_right' ⟨fun h P hP ha hb ↦ ?_, fun h ↦ ?_⟩
  · have hmem := h ⟨P, hP, rfl⟩ (e.map_sepInv a ▸ ⟨sepInv a, ha, rfl⟩)
      (e.map_sepInv b ▸ ⟨sepInv b, hb, rfl⟩)
    rw [← e.map_sepInv, e.mem_image_iff] at hmem
    exact hmem
  · rintro _ ⟨P, hP, rfl⟩ ha hb
    rw [← e.map_sepInv, e.mem_image_iff] at ha hb ⊢
    exact h hP ha hb

private lemma isPSubmodular_image (e : SepIso α β) {Pcal : Set (Set α)}
    (h : IsPSubmodular Pcal) : IsPSubmodular ((fun P ↦ e '' P) '' Pcal) := by
  rw [isPSubmodular_iff]
  intro x y hcross
  have hcross' : AreCrossing (e.symm x) (e.symm y) := by
    rw [← e.map_areCrossing_iff, e.apply_symm_apply, e.apply_symm_apply]
    exact hcross
  refine (h hcross').imp ?_ ?_
  · rintro ⟨v, hv⟩
    refine ⟨e v, ?_⟩
    have hv' := (SepIso.isPJoin_image_iff e).mpr hv
    rwa [e.apply_symm_apply, e.apply_symm_apply] at hv'
  · rintro ⟨u, hu⟩
    refine ⟨e u, ?_⟩
    have hu' := (SepIso.isPMeet_image_iff e).mpr hu
    rwa [e.apply_symm_apply, e.apply_symm_apply] at hu'

/-- Separation isomorphisms preserve and reflect `Pcal`-submodularity. -/
@[simp] theorem SepIso.isPSubmodular_image_iff (e : SepIso α β) {Pcal : Set (Set α)} :
    IsPSubmodular ((fun P ↦ e '' P) '' Pcal) ↔ IsPSubmodular Pcal :=
  ⟨fun h ↦ symm_image_family e Pcal ▸ isPSubmodular_image e.symm h, isPSubmodular_image e⟩

end PSubmodularIso

/-! ### Restriction of Orientations to `SepSub` and Structural Submodularity -/

section RestrictOrientations
variable {α : Type*} [SepInvolution α]

/-- Restriction of a collection `Pcal` of sets of oriented separations in `α` to the sub-carrier
`SepSub S hS`. -/
def restrictOrientations (S : Set α) (hS : IsSepClosed S) (Pcal : Set (Set α)) :
    Set (Set (SepSub S hS)) :=
  (fun P : Set α ↦ {x : SepSub S hS | x.val ∈ P}) '' Pcal

theorem restrictOrientations_def (S : Set α) (hS : IsSepClosed S) (Pcal : Set (Set α)) :
    restrictOrientations S hS Pcal = (fun P : Set α ↦ {x : SepSub S hS | x.val ∈ P}) '' Pcal :=
  rfl

@[simp, grind =] theorem mem_restrictOrientations_iff {S : Set α} {hS : IsSepClosed S}
    {Pcal : Set (Set α)} {Q : Set (SepSub S hS)} :
    Q ∈ restrictOrientations S hS Pcal ↔ ∃ P ∈ Pcal, {x : SepSub S hS | x.val ∈ P} = Q :=
  Iff.rfl

/-- Restricting a global orientation `P` of `α` to `SepSub S hS` yields a global orientation of
`SepSub S hS`. -/
theorem SepSub.isOrientation_preimage_of_isOrientation {S : Set α} {hS : IsSepClosed S}
    {P : Set α} (hP : IsOrientation P) :
    IsOrientation {x : SepSub S hS | x.val ∈ P} := by
  obtain ⟨hor, hnand⟩ := isOrientation_iff.mp hP
  exact isOrientation_iff.mpr ⟨fun x ↦ hor x.val,
    fun x hne h ↦ hnand x.val (fun hEq ↦ hne (SepSub.ext hEq)) h⟩

/-- Every member of `restrictOrientations S hS Pcal` is an orientation of `SepSub S hS` whenever
every `P ∈ Pcal` is an orientation on `S`. -/
theorem isOrientation_of_mem_restrictOrientations {S : Set α} {hS : IsSepClosed S}
    {Pcal : Set (Set α)} (hor : ∀ P ∈ Pcal, IsOrientationOn S P)
    {Q : Set (SepSub S hS)} (hQ : Q ∈ restrictOrientations S hS Pcal) :
    IsOrientation Q := by
  obtain ⟨P, hP, rfl⟩ := mem_restrictOrientations_iff.mp hQ
  exact (SepSub.isOrientation_preimage_iff (hor P hP).subset).mpr (hor P hP)

/-- Every member of `restrictOrientations S hS Pcal` is an orientation of `SepSub S hS` whenever
every `P ∈ Pcal` is a global orientation of `α`. -/
theorem isOrientation_of_mem_restrictOrientations_of_isOrientation {S : Set α}
    {hS : IsSepClosed S} {Pcal : Set (Set α)} (hor : ∀ P ∈ Pcal, IsOrientation P)
    {Q : Set (SepSub S hS)} (hQ : Q ∈ restrictOrientations S hS Pcal) :
    IsOrientation Q := by
  obtain ⟨P, hP, rfl⟩ := mem_restrictOrientations_iff.mp hQ
  exact SepSub.isOrientation_preimage_of_isOrientation (hor P hP)

/-- Restricting subsets `P ⊆ S` to `SepSub S hS` is injective on `Pcal`. -/
theorem injOn_restrictOrientations_of_subset {S : Set α} {hS : IsSepClosed S}
    {Pcal : Set (Set α)} (hsub : ∀ P ∈ Pcal, P ⊆ S) :
    Set.InjOn (fun P : Set α ↦ {x : SepSub S hS | x.val ∈ P}) Pcal := by
  intro P₁ hP₁ P₂ hP₂ hEq
  dsimp only at hEq
  ext a
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · have hx : (⟨a, hsub P₁ hP₁ ha⟩ : SepSub S hS) ∈ {x : SepSub S hS | x.val ∈ P₁} := ha
    rwa [hEq] at hx
  · have hx : (⟨a, hsub P₂ hP₂ ha⟩ : SepSub S hS) ∈ {x : SepSub S hS | x.val ∈ P₂} := ha
    rwa [← hEq] at hx

/-- When every `P ∈ Pcal` satisfies `P ⊆ S`, `restrictOrientations S hS Pcal` has the same `ncard`
as `Pcal`. -/
theorem ncard_restrictOrientations_of_subset {S : Set α} {hS : IsSepClosed S}
    {Pcal : Set (Set α)} (hsub : ∀ P ∈ Pcal, P ⊆ S) :
    (restrictOrientations S hS Pcal).ncard = Pcal.ncard := by
  rw [restrictOrientations_def]
  exact (injOn_restrictOrientations_of_subset hsub).ncard_image

@[simp] theorem SepSub.distinguishes_toAmbientUnoriented_iff {S : Set α} {hS : IsSepClosed S}
    {r : UnorientedSep (SepSub S hS)} {P Q : Set α} :
    Distinguishes (SepSub.toAmbientUnoriented r) P Q ↔
      Distinguishes r {x : SepSub S hS | x.val ∈ P} {x : SepSub S hS | x.val ∈ Q} := by
  rw [distinguishes_iff, distinguishes_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, har, haP, hinvQ, hne⟩
    have haS : a ∈ S := hS.mem_of_mem_unorientedSet (SepSub.toAmbientUnoriented_mem r) har
    exact ⟨⟨a, haS⟩, (SepSub.mem_toAmbientUnoriented_iff (x := ⟨a, haS⟩)).mp har,
      haP, hinvQ, fun hEq ↦ hne (congrArg SepSub.val hEq)⟩
  · rintro ⟨x, hxr, hxP, hinvQ, hne⟩
    exact ⟨x.val, SepSub.mem_toAmbientUnoriented_iff.mpr hxr,
      hxP, hinvQ, fun hEq ↦ hne (SepSub.ext hEq)⟩

/-- Pushing a set `N` of unoriented separations of `SepSub S hS` into the ambient carrier
distinguishes `Pcal` if and only if `N` distinguishes `restrictOrientations S hS Pcal`, provided
restriction to `SepSub S hS` is injective on `Pcal`. -/
theorem distinguishesFamily_toAmbientUnoriented_iff {S : Set α} {hS : IsSepClosed S}
    {N : Set (UnorientedSep (SepSub S hS))} {Pcal : Set (Set α)}
    (hinj : Set.InjOn (fun P : Set α ↦ {x : SepSub S hS | x.val ∈ P}) Pcal) :
    DistinguishesFamily (SepSub.toAmbientUnoriented '' N) Pcal ↔
      DistinguishesFamily N (restrictOrientations S hS Pcal) := by
  rw [distinguishesFamily_iff, distinguishesFamily_iff]
  refine ⟨fun h Q₁ Q₂ hQ₁ hQ₂ hne ↦ ?_, fun h P₁ P₂ hP₁ hP₂ hne ↦ ?_⟩
  · obtain ⟨P₁, hP₁, rfl⟩ := mem_restrictOrientations_iff.mp hQ₁
    obtain ⟨P₂, hP₂, rfl⟩ := mem_restrictOrientations_iff.mp hQ₂
    obtain ⟨_, ⟨r, hrN, rfl⟩, hdist⟩ := h hP₁ hP₂ (fun hEq ↦ hne (hEq ▸ rfl))
    exact ⟨r, hrN, SepSub.distinguishes_toAmbientUnoriented_iff.mp hdist⟩
  · obtain ⟨r, hrN, hdist⟩ := h ⟨P₁, hP₁, rfl⟩ ⟨P₂, hP₂, rfl⟩ (fun hEq ↦ hne (hinj hP₁ hP₂ hEq))
    exact ⟨SepSub.toAmbientUnoriented r, ⟨r, hrN, rfl⟩,
      SepSub.distinguishes_toAmbientUnoriented_iff.mpr hdist⟩

/-- Specialization of `distinguishesFamily_toAmbientUnoriented_iff` when every `P ∈ Pcal` satisfies
`P ⊆ S`. -/
theorem distinguishesFamily_toAmbientUnoriented_iff_of_subset {S : Set α} {hS : IsSepClosed S}
    {N : Set (UnorientedSep (SepSub S hS))} {Pcal : Set (Set α)}
    (hsub : ∀ P ∈ Pcal, P ⊆ S) :
    DistinguishesFamily (SepSub.toAmbientUnoriented '' N) Pcal ↔
      DistinguishesFamily N (restrictOrientations S hS Pcal) :=
  distinguishesFamily_toAmbientUnoriented_iff (injOn_restrictOrientations_of_subset hsub)

end RestrictOrientations

section RestrictOrientationsConsistent
variable {α : Type*} [PartialOrder α] [SepInvolution α]

/-- Every member of `restrictOrientations S hS Pcal` is consistent whenever every `P ∈ Pcal` is
consistent in `α`. -/
theorem isConsistent_of_mem_restrictOrientations {S : Set α} {hS : IsSepClosed S}
    {Pcal : Set (Set α)} (hcons : ∀ P ∈ Pcal, IsConsistent P)
    {Q : Set (SepSub S hS)} (hQ : Q ∈ restrictOrientations S hS Pcal) :
    IsConsistent Q := by
  obtain ⟨P, hP, rfl⟩ := mem_restrictOrientations_iff.mp hQ
  have heq : {x : SepSub S hS | x.val ∈ P} = {x : SepSub S hS | x.val ∈ P ∩ S} := by
    ext x
    exact ⟨fun hx ↦ ⟨hx, x.mem⟩, fun hx ↦ hx.1⟩
  rw [heq, SepSub.isConsistent_preimage_iff Set.inter_subset_right]
  exact (hcons P hP).subset Set.inter_subset_left

end RestrictOrientationsConsistent

section StructurallySubmodularProfiles
variable {U : Type*} [Lattice U] [SepInvolution U] [IsOrderReversingInvolution U]

/-- In a structurally submodular separation system `S` inside an ambient separation universe `U`,
any two separations `a, b : SepSub S hS` (not necessarily crossing) admit either a
`(restrictOrientations S hS Pcal)`-join or a `(restrictOrientations S hS Pcal)`-meet whenever
`Pcal` consists of profiles on `S`. -/
theorem exists_isPJoin_or_isPMeet_of_isStructurallySubmodular {S : Set U}
    (hS : IsSepClosed S) (hsub : IsStructurallySubmodular S) {Pcal : Set (Set U)}
    (hprof : ∀ P ∈ Pcal, IsProfileOn S P) (a b : SepSub S hS) :
    (∃ v : SepSub S hS, IsPJoin (restrictOrientations S hS Pcal) a b v) ∨
      (∃ u : SepSub S hS, IsPMeet (restrictOrientations S hS Pcal) a b u) := by
  rcases isStructurallySubmodular_iff.mp hsub a.mem b.mem with hsup | hinf
  · refine Or.inl ⟨⟨a.val ⊔ b.val, hsup⟩,
      isPJoin_iff.mpr ⟨SepSub.isLUB_pair_sup a.mem b.mem hsup, ?_⟩⟩
    rintro _ ⟨P, hP, rfl⟩ haP hbP
    exact (hprof P hP).hasProfileProperty.sup_mem_of_isOrientationOn
      (hprof P hP).isOrientationOn haP hbP hsup
  · refine Or.inr ⟨⟨a.val ⊓ b.val, hinf⟩,
      isPMeet_iff.mpr ⟨SepSub.isGLB_pair_inf a.mem b.mem hinf, ?_⟩⟩
    rintro _ ⟨P, hP, rfl⟩ haP hbP
    have hsupInv : sepInv a.val ⊔ sepInv b.val ∈ S := sepInv_inf a.val b.val ▸ hS.sepInv_mem hinf
    have hmem : sepInv a.val ⊔ sepInv b.val ∈ P :=
      (hprof P hP).hasProfileProperty.sup_mem_of_isOrientationOn
        (hprof P hP).isOrientationOn haP hbP hsupInv
    change sepInv (a.val ⊓ b.val) ∈ P
    rwa [sepInv_inf]

/-- Every structurally submodular separation system `SepSub S hS` inside an ambient separation
universe `U` is `(restrictOrientations S hS Pcal)`-submodular for any collection `Pcal` of profiles
on `S`. -/
theorem isPSubmodular_of_isStructurallySubmodular {S : Set U}
    (hS : IsSepClosed S) (hsub : IsStructurallySubmodular S) {Pcal : Set (Set U)}
    (hprof : ∀ P ∈ Pcal, IsProfileOn S P) :
    IsPSubmodular (restrictOrientations S hS Pcal) :=
  isPSubmodular_iff.mpr fun a b ↦
    imp_intro (exists_isPJoin_or_isPMeet_of_isStructurallySubmodular hS hsub hprof a b)

end StructurallySubmodularProfiles

end Papers.arxiv_2009_02091
