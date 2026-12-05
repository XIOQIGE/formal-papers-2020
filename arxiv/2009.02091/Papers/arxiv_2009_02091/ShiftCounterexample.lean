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

import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Finset.Max


/-!
# Shift-Invariant Infinite Counterexample to Unguarded Canonicity

Disproof under standard Lean axioms showing that canonical (isomorphism-equivariant) nested-set
selection fails on infinite structurally submodular separation systems even when a non-canonical
regular distinguishing tree set exists.

## Main declarations

- **Principal profiles on subset universes**:
  `Papers.arxiv_2009_02091.principalProfile`,
  `Papers.arxiv_2009_02091.isProfileOn_principalProfile`.
- **Shift-invariant counterexample to unguarded canonicity**:
  `Papers.arxiv_2009_02091.ShiftPoint`, `Papers.arxiv_2009_02091.shiftSepSystem`,
  `Papers.arxiv_2009_02091.isSepClosed_shiftSepSystem`,
  `Papers.arxiv_2009_02091.isStructurallySubmodular_shiftSepSystem`,
  `Papers.arxiv_2009_02091.shiftProfileFalse`,
  `Papers.arxiv_2009_02091.shiftProfileTrue`,
  `Papers.arxiv_2009_02091.shiftProfileFamily`,
  `Papers.arxiv_2009_02091.isProfileOn_of_mem_shiftProfileFamily`,
  `Papers.arxiv_2009_02091.shiftProfileFalse_ne_shiftProfileTrue`,
  `Papers.arxiv_2009_02091.exists_isRegularTreeSet_distinguishesFamily_shiftProfileFamily`,
  `Papers.arxiv_2009_02091.shiftPerm`,
  `Papers.arxiv_2009_02091.image_shiftPerm_mem_shiftSepSystem_iff`,
  `Papers.arxiv_2009_02091.image_shiftPerm_symm_mem_shiftSepSystem_iff`,
  `Papers.arxiv_2009_02091.shiftSepIso`,
  `Papers.arxiv_2009_02091.shiftSubProfileFamily`,
  `Papers.arxiv_2009_02091.image_shiftSepIso_shiftSubProfileFamily`,
  `Papers.arxiv_2009_02091.not_exists_shiftInvariant_isNestedSet_distinguishesFamily`,
  `Papers.arxiv_2009_02091.not_exists_canonical_isNestedSet_without_finite`.

## Source correspondence

Corresponds to the formalization note for `canonicalsubmodular.tex`,
Section 1:

- Theorem 2 (and Theorem 3 via Lemma 4):
  `Papers.arxiv_2009_02091.shiftSepSystem`,
  `Papers.arxiv_2009_02091.exists_isRegularTreeSet_distinguishesFamily_shiftProfileFamily`,
  `Papers.arxiv_2009_02091.not_exists_shiftInvariant_isNestedSet_distinguishesFamily`,
  `Papers.arxiv_2009_02091.not_exists_canonical_isNestedSet_without_finite`.

## Formalization notes

In `canonicalsubmodular.tex`, Section 1 and Section 2 state
Theorem 2 and Theorem 3 without an explicit finiteness hypothesis on the separation system. On
`ShiftPoint = ℤ ⊕ Bool`, `shiftSepSystem` is separation-closed and structurally submodular in
`Set ShiftPoint`, and its two principal profiles `shiftProfileFalse` and `shiftProfileTrue` are
distinguished by a singleton regular tree set, yet the unit-shift automorphism `shiftSepIso` fixes
both restricted profiles while no shift-invariant nested set distinguishes them.
-/

@[expose] public section

namespace Papers.arxiv_2009_02091

open Separation

/-! ### Principal Profiles on Subset Separation Systems -/

section PrincipalProfile

variable {X : Type*}

/-- The principal profile on a separation-closed subset system `S : Set (Set X)` determined by a
point `x : X`, consisting of all separations `Y ∈ S` that do not contain `x`. -/
def principalProfile (S : Set (Set X)) (x : X) : Set (Set X) :=
  {Y ∈ S | x ∉ Y}

theorem principalProfile_def (S : Set (Set X)) (x : X) :
    principalProfile S x = {Y ∈ S | x ∉ Y} := rfl

@[simp, grind =] theorem mem_principalProfile_iff {S : Set (Set X)} {x : X} {Y : Set X} :
    Y ∈ principalProfile S x ↔ Y ∈ S ∧ x ∉ Y := Iff.rfl

/-- For any separation-closed family `S : Set (Set X)` and any point `x : X`,
`principalProfile S x` is a profile on `S`. -/
theorem isProfileOn_principalProfile {S : Set (Set X)} (hS : IsSepClosed S) (x : X) :
    IsProfileOn S (principalProfile S x) := by
  rw [isProfileOn_iff, isOrientationOn_iff, isConsistent_iff, hasProfileProperty_iff]
  refine ⟨⟨fun _ h ↦ h.1, fun A hA ↦ ?_, fun A _ _ ⟨hA, hinv⟩ ↦ ?_⟩,
    fun A B hA hB hle ↦ ?_, fun A B hA hB hinf ↦ ?_⟩
  · by_cases hx : x ∈ A
    · exact Or.inr ⟨hS.sepInv_mem hA, fun hxc ↦ hxc hx⟩
    · exact Or.inl ⟨hA, hx⟩
  · exact hinv.2 hA.2
  · exact (hB.2 (hle hA.2)).elim
  · exact hinf.2 ⟨hA.2, hB.2⟩

end PrincipalProfile

/-! ### Shift-Invariant Infinite Counterexample to Unguarded Canonicity -/

/-- Underlying point set `ℤ ⊕ Bool` for the shift-invariant separation system counterexample. -/
abbrev ShiftPoint : Type := ℤ ⊕ Bool

private abbrev inlSet (F : Finset ℤ) : Set ShiftPoint :=
  (Sum.inl : ℤ → ShiftPoint) '' (F : Set ℤ)

private abbrev inrFalseSet (F : Finset ℤ) : Set ShiftPoint :=
  insert (Sum.inr false) (inlSet F)

/-- Separation system on `ShiftPoint = ℤ ⊕ Bool` consisting of finite subsets of `ℤ` and their
complements, together with unions of `{Sum.inr false}` with nonempty finite subsets of `ℤ` and
their complements. -/
def shiftSepSystem : Set (Set ShiftPoint) :=
  {Y | (∃ F : Finset ℤ, Y = (Sum.inl : ℤ → ShiftPoint) '' (F : Set ℤ)) ∨
    (∃ F : Finset ℤ, Y = ((Sum.inl : ℤ → ShiftPoint) '' (F : Set ℤ))ᶜ) ∨
    (∃ F : Finset ℤ, F.Nonempty ∧
      Y = insert (Sum.inr false) ((Sum.inl : ℤ → ShiftPoint) '' (F : Set ℤ))) ∨
    (∃ F : Finset ℤ, F.Nonempty ∧
      Y = (insert (Sum.inr false) ((Sum.inl : ℤ → ShiftPoint) '' (F : Set ℤ)))ᶜ)}

theorem shiftSepSystem_def :
    shiftSepSystem =
      {Y | (∃ F : Finset ℤ, Y = (Sum.inl : ℤ → ShiftPoint) '' (F : Set ℤ)) ∨
        (∃ F : Finset ℤ, Y = ((Sum.inl : ℤ → ShiftPoint) '' (F : Set ℤ))ᶜ) ∨
        (∃ F : Finset ℤ, F.Nonempty ∧
          Y = insert (Sum.inr false) ((Sum.inl : ℤ → ShiftPoint) '' (F : Set ℤ))) ∨
        (∃ F : Finset ℤ, F.Nonempty ∧
          Y = (insert (Sum.inr false) ((Sum.inl : ℤ → ShiftPoint) '' (F : Set ℤ)))ᶜ)} := rfl

@[simp, grind =] theorem mem_shiftSepSystem_iff {Y : Set ShiftPoint} :
    Y ∈ shiftSepSystem ↔
      (∃ F : Finset ℤ, Y = (Sum.inl : ℤ → ShiftPoint) '' (F : Set ℤ)) ∨
        (∃ F : Finset ℤ, Y = ((Sum.inl : ℤ → ShiftPoint) '' (F : Set ℤ))ᶜ) ∨
        (∃ F : Finset ℤ, F.Nonempty ∧
          Y = insert (Sum.inr false) ((Sum.inl : ℤ → ShiftPoint) '' (F : Set ℤ))) ∨
        (∃ F : Finset ℤ, F.Nonempty ∧
          Y = (insert (Sum.inr false) ((Sum.inl : ℤ → ShiftPoint) '' (F : Set ℤ)))ᶜ) := Iff.rfl

/-- `shiftSepSystem` is closed under set complementation (`sepInv`). -/
theorem isSepClosed_shiftSepSystem : IsSepClosed shiftSepSystem := by
  rw [isSepClosed_iff]
  rintro Y (⟨F, rfl⟩ | ⟨F, rfl⟩ | ⟨F, hF, rfl⟩ | ⟨F, hF, rfl⟩)
  · exact Or.inr (Or.inl ⟨F, rfl⟩)
  · exact Or.inl ⟨F, compl_compl _⟩
  · exact Or.inr (Or.inr (Or.inr ⟨F, hF, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨F, hF, compl_compl _⟩))

private lemma inlSet_union (F₁ F₂ : Finset ℤ) :
    inlSet F₁ ∪ inlSet F₂ = inlSet (F₁ ∪ F₂) := by
  rw [inlSet, inlSet, inlSet, ← Set.image_union, Finset.coe_union]

private lemma inlSet_inter_compl_inlSet (F₁ F₂ : Finset ℤ) :
    inlSet F₁ ∩ (inlSet F₂)ᶜ = inlSet (F₁ \ F₂) := by
  ext p
  rcases p with k | b
  · simp [inlSet]
  · simp [inlSet]

private lemma inlSet_union_inrFalseSet (F₁ F₂ : Finset ℤ) :
    inlSet F₁ ∪ inrFalseSet F₂ = inrFalseSet (F₁ ∪ F₂) := by
  rw [inrFalseSet, inrFalseSet, Set.union_insert, inlSet_union]

private lemma inlSet_inter_compl_inrFalseSet (F₁ F₂ : Finset ℤ) :
    inlSet F₁ ∩ (inrFalseSet F₂)ᶜ = inlSet (F₁ \ F₂) := by
  ext p
  rcases p with k | b
  · simp [inlSet, inrFalseSet]
  · simp [inlSet, inrFalseSet]

private lemma inrFalseSet_union (F₁ F₂ : Finset ℤ) :
    inrFalseSet F₁ ∪ inrFalseSet F₂ = inrFalseSet (F₁ ∪ F₂) := by
  rw [inrFalseSet, inrFalseSet, inrFalseSet, Set.insert_union, Set.union_insert,
    Set.insert_eq_of_mem (Set.mem_insert _ _), inlSet_union]

private lemma inrFalseSet_inter_compl_inrFalseSet (F₁ F₂ : Finset ℤ) :
    inrFalseSet F₁ ∩ (inrFalseSet F₂)ᶜ = inlSet (F₁ \ F₂) := by
  ext p
  rcases p with k | b
  · simp [inlSet, inrFalseSet]
  · cases b <;> simp [inlSet, inrFalseSet]

private lemma submodular_inlSet_left (F₁ : Finset ℤ) {B : Set ShiftPoint}
    (hB : B ∈ shiftSepSystem) :
    (inlSet F₁ ⊔ B) ∈ shiftSepSystem ∨ (inlSet F₁ ⊓ B) ∈ shiftSepSystem := by
  rcases hB with ⟨F₂, rfl⟩ | ⟨F₂, rfl⟩ | ⟨F₂, hF₂, rfl⟩ | ⟨F₂, -, rfl⟩
  · exact Or.inl (Or.inl ⟨F₁ ∪ F₂, inlSet_union F₁ F₂⟩)
  · exact Or.inr (Or.inl ⟨F₁ \ F₂, inlSet_inter_compl_inlSet F₁ F₂⟩)
  · exact Or.inl (Or.inr (Or.inr (Or.inl
      ⟨F₁ ∪ F₂, hF₂.mono Finset.subset_union_right, inlSet_union_inrFalseSet F₁ F₂⟩)))
  · exact Or.inr (Or.inl ⟨F₁ \ F₂, inlSet_inter_compl_inrFalseSet F₁ F₂⟩)

private lemma submodular_compl_inlSet_left (F₁ : Finset ℤ) {B : Set ShiftPoint}
    (hB : B ∈ shiftSepSystem) :
    ((inlSet F₁)ᶜ ⊔ B) ∈ shiftSepSystem ∨ ((inlSet F₁)ᶜ ⊓ B) ∈ shiftSepSystem := by
  have hBc : Bᶜ ∈ shiftSepSystem := isSepClosed_shiftSepSystem.sepInv_mem hB
  rcases submodular_inlSet_left F₁ hBc with hsup | hinf
  · right
    have hc := isSepClosed_shiftSepSystem.sepInv_mem hsup
    rwa [sepInv_set_eq, Set.compl_union, compl_compl] at hc
  · left
    have hc := isSepClosed_shiftSepSystem.sepInv_mem hinf
    rwa [sepInv_set_eq, Set.compl_inter, compl_compl] at hc

/-- `shiftSepSystem` is structurally submodular in the subset universe `Set ShiftPoint`. -/
theorem isStructurallySubmodular_shiftSepSystem :
    IsStructurallySubmodular shiftSepSystem := by
  rw [isStructurallySubmodular_iff]
  intro A B hA hB
  rcases hA with ⟨F₁, rfl⟩ | ⟨F₁, rfl⟩ | ⟨F₁, hF₁, rfl⟩ | ⟨F₁, hF₁, rfl⟩
  · exact submodular_inlSet_left F₁ hB
  · exact submodular_compl_inlSet_left F₁ hB
  · rcases hB with ⟨F₂, rfl⟩ | ⟨F₂, rfl⟩ | ⟨F₂, -, rfl⟩ | ⟨F₂, -, rfl⟩
    · rw [sup_comm, inf_comm]; exact submodular_inlSet_left F₂
        (Or.inr (Or.inr (Or.inl ⟨F₁, hF₁, rfl⟩)))
    · rw [sup_comm, inf_comm]; exact submodular_compl_inlSet_left F₂
        (Or.inr (Or.inr (Or.inl ⟨F₁, hF₁, rfl⟩)))
    · exact Or.inl (Or.inr (Or.inr (Or.inl
        ⟨F₁ ∪ F₂, hF₁.mono Finset.subset_union_left, inrFalseSet_union F₁ F₂⟩)))
    · exact Or.inr (Or.inl ⟨F₁ \ F₂, inrFalseSet_inter_compl_inrFalseSet F₁ F₂⟩)
  · rcases hB with ⟨F₂, rfl⟩ | ⟨F₂, rfl⟩ | ⟨F₂, -, rfl⟩ | ⟨F₂, -, rfl⟩
    · rw [sup_comm, inf_comm]; exact submodular_inlSet_left F₂
        (Or.inr (Or.inr (Or.inr ⟨F₁, hF₁, rfl⟩)))
    · rw [sup_comm, inf_comm]; exact submodular_compl_inlSet_left F₂
        (Or.inr (Or.inr (Or.inr ⟨F₁, hF₁, rfl⟩)))
    · rw [inf_comm]
      exact Or.inr (Or.inl ⟨F₂ \ F₁, inrFalseSet_inter_compl_inrFalseSet F₂ F₁⟩)
    · right
      change (inrFalseSet F₁)ᶜ ∩ (inrFalseSet F₂)ᶜ ∈ shiftSepSystem
      rw [← Set.compl_union, inrFalseSet_union]
      exact Or.inr (Or.inr (Or.inr ⟨F₁ ∪ F₂, hF₁.mono Finset.subset_union_left, rfl⟩))

/-- The principal profile on `shiftSepSystem` avoiding `Sum.inr false`. -/
def shiftProfileFalse : Set (Set ShiftPoint) :=
  principalProfile shiftSepSystem (Sum.inr false)

theorem shiftProfileFalse_def :
    shiftProfileFalse = principalProfile shiftSepSystem (Sum.inr false) := rfl

/-- The principal profile on `shiftSepSystem` avoiding `Sum.inr true`. -/
def shiftProfileTrue : Set (Set ShiftPoint) :=
  principalProfile shiftSepSystem (Sum.inr true)

theorem shiftProfileTrue_def :
    shiftProfileTrue = principalProfile shiftSepSystem (Sum.inr true) := rfl

/-- The two-element family `{shiftProfileFalse, shiftProfileTrue}` of profiles on
`shiftSepSystem`. -/
def shiftProfileFamily : Set (Set (Set ShiftPoint)) :=
  {shiftProfileFalse, shiftProfileTrue}

theorem shiftProfileFamily_def :
    shiftProfileFamily = {shiftProfileFalse, shiftProfileTrue} := rfl

@[simp, grind =] theorem mem_shiftProfileFamily_iff {P : Set (Set ShiftPoint)} :
    P ∈ shiftProfileFamily ↔ P = shiftProfileFalse ∨ P = shiftProfileTrue := Iff.rfl

/-- `shiftProfileFalse` is a profile on `shiftSepSystem`. -/
theorem isProfileOn_shiftProfileFalse : IsProfileOn shiftSepSystem shiftProfileFalse :=
  isProfileOn_principalProfile isSepClosed_shiftSepSystem (Sum.inr false)

/-- `shiftProfileTrue` is a profile on `shiftSepSystem`. -/
theorem isProfileOn_shiftProfileTrue : IsProfileOn shiftSepSystem shiftProfileTrue :=
  isProfileOn_principalProfile isSepClosed_shiftSepSystem (Sum.inr true)

/-- Every member of `shiftProfileFamily` is a profile on `shiftSepSystem`. -/
theorem isProfileOn_of_mem_shiftProfileFamily {P : Set (Set ShiftPoint)}
    (hP : P ∈ shiftProfileFamily) : IsProfileOn shiftSepSystem P := by
  rcases hP with rfl | rfl
  · exact isProfileOn_shiftProfileFalse
  · exact isProfileOn_shiftProfileTrue

private lemma shiftWitness_mem_shiftSepSystem :
    insert (Sum.inr false) {Sum.inl (0 : ℤ)} ∈ shiftSepSystem := by
  refine Or.inr (Or.inr (Or.inl ⟨{0}, Finset.singleton_nonempty 0, ?_⟩))
  simp

private lemma shiftWitness_mem_shiftProfileTrue :
    insert (Sum.inr false) {Sum.inl (0 : ℤ)} ∈ shiftProfileTrue :=
  ⟨shiftWitness_mem_shiftSepSystem, by simp⟩

private lemma shiftWitness_notMem_shiftProfileFalse :
    insert (Sum.inr false) {Sum.inl (0 : ℤ)} ∉ shiftProfileFalse := by
  simp [shiftProfileFalse_def]

/-- The two principal profiles `shiftProfileFalse` and `shiftProfileTrue` on `shiftSepSystem` are
distinct. -/
theorem shiftProfileFalse_ne_shiftProfileTrue :
    shiftProfileFalse ≠ shiftProfileTrue := fun hEq ↦
  shiftWitness_notMem_shiftProfileFalse (hEq ▸ shiftWitness_mem_shiftProfileTrue)

/-- A singleton regular tree set in `unorientedSet shiftSepSystem` distinguishes
`shiftProfileFamily`, witnessing that non-canonical tree-set existence holds on this instance. -/
theorem exists_isRegularTreeSet_distinguishesFamily_shiftProfileFamily :
    ∃ s ∈ unorientedSet shiftSepSystem,
      IsRegularTreeSet ({s} : Set (UnorientedSep (Set ShiftPoint))) ∧
        DistinguishesFamily ({s} : Set (UnorientedSep (Set ShiftPoint))) shiftProfileFamily := by
  let W : Set ShiftPoint := insert (Sum.inr false) {Sum.inl (0 : ℤ)}
  let s : UnorientedSep (Set ShiftPoint) := UnorientedSep.mk W
  have hs_mem : s ∈ unorientedSet shiftSepSystem :=
    mk_mem_unorientedSet shiftWitness_mem_shiftSepSystem
  have hdist : Distinguishes s shiftProfileTrue shiftProfileFalse :=
    (distinguishes_iff_mem_not_mem isProfileOn_shiftProfileTrue.isOrientationOn
      isProfileOn_shiftProfileFalse.isOrientationOn).mpr
      ⟨W, UnorientedSep.mem_mk_self W, shiftWitness_mem_shiftProfileTrue,
        shiftWitness_notMem_shiftProfileFalse⟩
  have hN : IsNestedSet ({s} : Set (UnorientedSep (Set ShiftPoint))) := by
    rw [isNestedSet_iff]
    rintro r (rfl : r = s) t (rfl : t = s)
    exact UnorientedSep.IsNested.refl s
  have hreg : IsRegularTreeSet ({s} : Set (UnorientedSep (Set ShiftPoint))) :=
    hN.isRegularTreeSet_of_distinguishes isSepClosed_shiftSepSystem fun r hr ↦ by
      rcases hr with rfl
      exact ⟨shiftProfileTrue, shiftProfileFalse,
        isProfileOn_shiftProfileTrue.isOrientationOn, isProfileOn_shiftProfileTrue.isConsistent,
        isProfileOn_shiftProfileFalse.isOrientationOn, isProfileOn_shiftProfileFalse.isConsistent,
        hdist⟩
  refine ⟨s, hs_mem, hreg, ?_⟩
  rw [distinguishesFamily_iff]
  rintro P Q (rfl | rfl) (rfl | rfl) hne
  · exact (hne rfl).elim
  · exact ⟨s, Set.mem_singleton s, hdist.symm⟩
  · exact ⟨s, Set.mem_singleton s, hdist⟩
  · exact (hne rfl).elim

/-- The unit-shift bijection on `ShiftPoint = ℤ ⊕ Bool`, translating `ℤ` by `+ 1` and fixing both
`Bool` points. -/
def shiftPerm : ShiftPoint ≃ ShiftPoint where
  toFun
    | Sum.inl k => Sum.inl (k + 1)
    | Sum.inr b => Sum.inr b
  invFun
    | Sum.inl k => Sum.inl (k - 1)
    | Sum.inr b => Sum.inr b
  left_inv
    | Sum.inl k => congrArg Sum.inl (Int.add_sub_cancel k 1)
    | Sum.inr _ => rfl
  right_inv
    | Sum.inl k => congrArg Sum.inl (Int.sub_add_cancel k 1)
    | Sum.inr _ => rfl

@[simp, grind =] theorem shiftPerm_inl (k : ℤ) :
    shiftPerm (Sum.inl k) = Sum.inl (k + 1) := rfl

@[simp, grind =] theorem shiftPerm_inr (b : Bool) :
    shiftPerm (Sum.inr b) = Sum.inr b := rfl

@[simp, grind =] theorem shiftPerm_symm_inl (k : ℤ) :
    shiftPerm.symm (Sum.inl k) = Sum.inl (k - 1) := rfl

@[simp, grind =] theorem shiftPerm_symm_inr (b : Bool) :
    shiftPerm.symm (Sum.inr b) = Sum.inr b := rfl

private lemma image_shift_mem_shiftSepSystem_aux (e : ℤ ≃ ℤ)
    {Y : Set ShiftPoint} (hY : Y ∈ shiftSepSystem) :
    Equiv.sumCongr e (Equiv.refl Bool) '' Y ∈ shiftSepSystem := by
  let σ : ShiftPoint ≃ ShiftPoint := Equiv.sumCongr e (Equiv.refl Bool)
  have hinl : ∀ F : Finset ℤ, σ '' inlSet F = inlSet (F.map e.toEmbedding) := fun F ↦ by
    ext p
    rcases p with k | b
    · simp only [inlSet, Set.mem_image, Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨q, ⟨m, hm, rfl⟩, hq⟩
        rw [Equiv.sumCongr_apply, Sum.map_inl, Sum.inl.injEq] at hq
        exact ⟨e m, ⟨m, hm, rfl⟩, congrArg Sum.inl hq⟩
      · rintro ⟨_, ⟨m, hm, rfl⟩, hEq⟩
        rw [Sum.inl.injEq] at hEq
        subst hEq
        exact ⟨Sum.inl m, ⟨m, hm, rfl⟩, rfl⟩
    · simp [σ, inlSet]
  have hinr : ∀ F : Finset ℤ, σ '' inrFalseSet F = inrFalseSet (F.map e.toEmbedding) := fun F ↦ by
    rw [inrFalseSet, Set.image_insert_eq, hinl]
    rfl
  rcases hY with ⟨F, rfl⟩ | ⟨F, rfl⟩ | ⟨F, hF, rfl⟩ | ⟨F, hF, rfl⟩
  · exact Or.inl ⟨F.map e.toEmbedding, hinl F⟩
  · rw [Set.image_compl_eq σ.bijective, hinl F]
    exact Or.inr (Or.inl ⟨F.map e.toEmbedding, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨F.map e.toEmbedding, hF.map, hinr F⟩))
  · rw [Set.image_compl_eq σ.bijective, hinr F]
    exact Or.inr (Or.inr (Or.inr ⟨F.map e.toEmbedding, hF.map, rfl⟩))

private lemma shiftPerm_eq_sumCongr :
    shiftPerm = Equiv.sumCongr (Equiv.addRight (1 : ℤ)) (Equiv.refl Bool) := by
  ext p
  rcases p with k | b <;> rfl

/-- Image under `shiftPerm` preserves membership in `shiftSepSystem`. -/
theorem image_shiftPerm_mem_shiftSepSystem_iff {Y : Set ShiftPoint} :
    shiftPerm '' Y ∈ shiftSepSystem ↔ Y ∈ shiftSepSystem := by
  let e : ℤ ≃ ℤ := Equiv.addRight (1 : ℤ)
  have hsymm : shiftPerm.symm = Equiv.sumCongr e.symm (Equiv.refl Bool) := by
    rw [shiftPerm_eq_sumCongr]; rfl
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := image_shift_mem_shiftSepSystem_aux e.symm h
    rw [← hsymm, Set.image_image] at h'
    simpa using h'
  · rw [shiftPerm_eq_sumCongr]
    exact image_shift_mem_shiftSepSystem_aux e h

/-- Image under `shiftPerm.symm` preserves membership in `shiftSepSystem`. -/
theorem image_shiftPerm_symm_mem_shiftSepSystem_iff {Y : Set ShiftPoint} :
    shiftPerm.symm '' Y ∈ shiftSepSystem ↔ Y ∈ shiftSepSystem := by
  have hid : shiftPerm '' (shiftPerm.symm '' Y) = Y := by
    ext p
    simp
  rw [← image_shiftPerm_mem_shiftSepSystem_iff (Y := shiftPerm.symm '' Y), hid]

/-- Separation-system automorphism of `SepSub shiftSepSystem isSepClosed_shiftSepSystem` induced
by the unit shift `shiftPerm`. -/
def shiftSepIso :
    SepIso (SepSub shiftSepSystem isSepClosed_shiftSepSystem)
      (SepSub shiftSepSystem isSepClosed_shiftSepSystem) where
  toFun x := ⟨shiftPerm '' x.val, image_shiftPerm_mem_shiftSepSystem_iff.mpr x.mem⟩
  invFun x := ⟨shiftPerm.symm '' x.val, image_shiftPerm_symm_mem_shiftSepSystem_iff.mpr x.mem⟩
  left_inv x := SepSub.ext (by simp [Set.image_image])
  right_inv x := SepSub.ext (by simp [Set.image_image])
  map_rel_iff' {x y} := Set.image_subset_image_iff shiftPerm.injective
  map_sepInv' x := SepSub.ext (Set.image_compl_eq shiftPerm.bijective)

@[simp, grind =] theorem shiftSepIso_val
    (x : SepSub shiftSepSystem isSepClosed_shiftSepSystem) :
    (shiftSepIso x).val = shiftPerm '' x.val := rfl

@[simp, grind =] theorem shiftSepIso_symm_val
    (x : SepSub shiftSepSystem isSepClosed_shiftSepSystem) :
    (shiftSepIso.symm x).val = shiftPerm.symm '' x.val := rfl

private lemma image_shiftSepIso_principalProfile (b : Bool) :
    shiftSepIso ''
        {x : SepSub shiftSepSystem isSepClosed_shiftSepSystem |
          x.val ∈ principalProfile shiftSepSystem (Sum.inr b)} =
      {x : SepSub shiftSepSystem isSepClosed_shiftSepSystem |
        x.val ∈ principalProfile shiftSepSystem (Sum.inr b)} := by
  have hiff : ∀ x : SepSub shiftSepSystem isSepClosed_shiftSepSystem,
      (shiftSepIso x).val ∈ principalProfile shiftSepSystem (Sum.inr b) ↔
        x.val ∈ principalProfile shiftSepSystem (Sum.inr b) := fun x ↦ by
    simp only [mem_principalProfile_iff, shiftSepIso_val, x.mem,
      image_shiftPerm_mem_shiftSepSystem_iff, true_and]
    refine not_congr ⟨?_, fun h ↦ ⟨Sum.inr b, h, rfl⟩⟩
    rintro ⟨p, hp, hp_eq⟩
    have hpb : p = Sum.inr b := shiftPerm.injective (hp_eq.trans (shiftPerm_inr b).symm)
    exact hpb ▸ hp
  ext y
  refine ⟨?_, fun hy ↦ ⟨shiftSepIso.symm y, ?_, shiftSepIso.apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact (hiff x).mpr hx
  · have hy' : (shiftSepIso (shiftSepIso.symm y)).val ∈
        principalProfile shiftSepSystem (Sum.inr b) := by
      simpa using hy
    exact (hiff (shiftSepIso.symm y)).mp hy'

/-- `shiftSepIso` fixes the restricted orientation on `SepSub` corresponding to
`shiftProfileFalse`. -/
@[simp] theorem image_shiftSepIso_shiftProfileFalse :
    shiftSepIso ''
        {x : SepSub shiftSepSystem isSepClosed_shiftSepSystem | x.val ∈ shiftProfileFalse} =
      {x : SepSub shiftSepSystem isSepClosed_shiftSepSystem | x.val ∈ shiftProfileFalse} :=
  image_shiftSepIso_principalProfile false

/-- `shiftSepIso` fixes the restricted orientation on `SepSub` corresponding to
`shiftProfileTrue`. -/
@[simp] theorem image_shiftSepIso_shiftProfileTrue :
    shiftSepIso ''
        {x : SepSub shiftSepSystem isSepClosed_shiftSepSystem | x.val ∈ shiftProfileTrue} =
      {x : SepSub shiftSepSystem isSepClosed_shiftSepSystem | x.val ∈ shiftProfileTrue} :=
  image_shiftSepIso_principalProfile true

/-- The restricted two-orientation family on `SepSub shiftSepSystem isSepClosed_shiftSepSystem`
induced by `shiftProfileFamily`. -/
def shiftSubProfileFamily :
    Set (Set (SepSub shiftSepSystem isSepClosed_shiftSepSystem)) :=
  (fun P ↦ {x : SepSub shiftSepSystem isSepClosed_shiftSepSystem | x.val ∈ P}) ''
    shiftProfileFamily

theorem shiftSubProfileFamily_def :
    shiftSubProfileFamily =
      (fun P ↦ {x : SepSub shiftSepSystem isSepClosed_shiftSepSystem | x.val ∈ P}) ''
        shiftProfileFamily := rfl

/-- `shiftSepIso` fixes `shiftSubProfileFamily` setwise (and pointwise on each orientation). -/
@[simp] theorem image_shiftSepIso_shiftSubProfileFamily :
    (fun P ↦ shiftSepIso '' P) '' shiftSubProfileFamily = shiftSubProfileFamily := by
  rw [shiftSubProfileFamily_def, Set.image_image]
  ext Q
  simp only [Set.mem_image, mem_shiftProfileFamily_iff]
  constructor
  · rintro ⟨P, rfl | rfl, rfl⟩
    · exact ⟨shiftProfileFalse, Or.inl rfl, image_shiftSepIso_shiftProfileFalse.symm⟩
    · exact ⟨shiftProfileTrue, Or.inr rfl, image_shiftSepIso_shiftProfileTrue.symm⟩
  · rintro ⟨P, rfl | rfl, rfl⟩
    · exact ⟨shiftProfileFalse, Or.inl rfl, image_shiftSepIso_shiftProfileFalse⟩
    · exact ⟨shiftProfileTrue, Or.inr rfl, image_shiftSepIso_shiftProfileTrue⟩

/-- No nested set of unoriented separations in `SepSub shiftSepSystem isSepClosed_shiftSepSystem`
can simultaneously distinguish `shiftSubProfileFamily` and be invariant under `shiftSepIso`. -/
theorem not_exists_shiftInvariant_isNestedSet_distinguishesFamily :
    ¬ ∃ N : Set (UnorientedSep (SepSub shiftSepSystem isSepClosed_shiftSepSystem)),
      IsNestedSet N ∧ DistinguishesFamily N shiftSubProfileFamily ∧
        shiftSepIso.mapUnoriented '' N = N := by
  rintro ⟨N, hN_nested, hN_dist, hN_inv⟩
  let P₀ : Set (SepSub shiftSepSystem isSepClosed_shiftSepSystem) :=
    {x | x.val ∈ shiftProfileFalse}
  let P₁ : Set (SepSub shiftSepSystem isSepClosed_shiftSepSystem) :=
    {x | x.val ∈ shiftProfileTrue}
  have hP₀ : P₀ ∈ shiftSubProfileFamily := ⟨shiftProfileFalse, Or.inl rfl, rfl⟩
  have hP₁ : P₁ ∈ shiftSubProfileFamily := ⟨shiftProfileTrue, Or.inr rfl, rfl⟩
  have hne : P₁ ≠ P₀ := fun hEq ↦ by
    let w : SepSub shiftSepSystem isSepClosed_shiftSepSystem :=
      ⟨insert (Sum.inr false) {Sum.inl (0 : ℤ)}, shiftWitness_mem_shiftSepSystem⟩
    have hw₁ : w ∈ P₁ := shiftWitness_mem_shiftProfileTrue
    rw [hEq] at hw₁
    exact shiftWitness_notMem_shiftProfileFalse hw₁
  obtain ⟨s, hsN, hdist⟩ := distinguishesFamily_iff.mp hN_dist hP₁ hP₀ hne
  obtain ⟨x, hxs, hx₁, hinv₀, -⟩ := distinguishes_iff.mp hdist
  have hx_not_true : Sum.inr true ∉ x.val :=
    (mem_principalProfile_iff.mp hx₁).2
  have hx_mem_false : Sum.inr false ∈ x.val := by
    by_contra hnf
    exact (mem_principalProfile_iff.mp hinv₀).2 hnf
  obtain ⟨F, hF, hx_eq⟩ : ∃ F : Finset ℤ, F.Nonempty ∧ x.val = inrFalseSet F := by
    rcases mem_shiftSepSystem_iff.mp x.mem with ⟨F, hF⟩ | ⟨F, hF⟩ | ⟨F, hFne, hF⟩ | ⟨F, -, hF⟩
    · exfalso; rw [hF] at hx_mem_false; simp at hx_mem_false
    · exfalso; apply hx_not_true; rw [hF]; simp
    · exact ⟨F, hFne, hF⟩
    · exfalso; rw [hF] at hx_mem_false; exact hx_mem_false (Set.mem_insert _ _)
  have hs_eq : s = UnorientedSep.mk x := UnorientedSep.eq_mk_of_mem hxs
  have hmk_mem : UnorientedSep.mk x ∈ N := hs_eq ▸ hsN
  have hshift_mem : UnorientedSep.mk (shiftSepIso x) ∈ N := by
    rw [← hN_inv]
    exact ⟨UnorientedSep.mk x, hmk_mem, rfl⟩
  have hnest : (UnorientedSep.mk x).IsNested (UnorientedSep.mk (shiftSepIso x)) :=
    isNestedSet_iff.mp hN_nested hmk_mem hshift_mem
  rw [UnorientedSep.isNested_mk_iff, SepSub.areNested_iff, areNested_iff] at hnest
  have hfalse_A : Sum.inr false ∈ x.val := hx_mem_false
  have hfalse_B : Sum.inr false ∈ (shiftSepIso x).val :=
    ⟨Sum.inr false, hx_mem_false, rfl⟩
  have htrue_not_B : Sum.inr true ∉ (shiftSepIso x).val := by
    rintro ⟨p, hp, hp_eq⟩
    have hp_true : p = Sum.inr true :=
      shiftPerm.injective (hp_eq.trans (shiftPerm_inr true).symm)
    exact hx_not_true (hp_true ▸ hp)
  have hmin_A : Sum.inl (F.min' hF) ∈ x.val := by
    rw [hx_eq]
    exact Set.mem_insert_of_mem _ ⟨F.min' hF, Finset.min'_mem F hF, rfl⟩
  have hmin_not_B : Sum.inl (F.min' hF) ∉ (shiftSepIso x).val := by
    rintro ⟨p, hp, hp_eq⟩
    have hp_inl : p = Sum.inl (F.min' hF - 1) := by
      have hsymm := congrArg shiftPerm.symm hp_eq
      simpa using hsymm
    rw [hp_inl, hx_eq] at hp
    rcases hp with h_eq | ⟨m, hmF, hm_eq⟩
    · cases h_eq
    · rw [Finset.mem_coe] at hmF
      rw [Sum.inl.injEq] at hm_eq
      have hle : F.min' hF ≤ m := Finset.min'_le F m hmF
      omega
  have hmax_B : Sum.inl (F.max' hF + 1) ∈ (shiftSepIso x).val := by
    refine ⟨Sum.inl (F.max' hF), ?_, rfl⟩
    rw [hx_eq]
    exact Set.mem_insert_of_mem _ ⟨F.max' hF, Finset.max'_mem F hF, rfl⟩
  have hmax_not_A : Sum.inl (F.max' hF + 1) ∉ x.val := by
    rw [hx_eq]
    rintro (h_eq | ⟨m, hmF, hm_eq⟩)
    · cases h_eq
    · rw [Finset.mem_coe] at hmF
      rw [Sum.inl.injEq] at hm_eq
      have hle : m ≤ F.max' hF := Finset.le_max' F m hmF
      omega
  rcases hnest with hAB | hABc | hBA | hBcA
  · exact hmin_not_B (hAB hmin_A)
  · exact hABc hfalse_A hfalse_B
  · exact hmax_not_A (hBA hmax_B)
  · exact hx_not_true (hBcA htrue_not_B)

/-- Without finiteness, there is no isomorphism-equivariant assignment mapping every
separation-closed structurally submodular system `(S, Pcal)` of profiles in a separation universe
to a nested set `N ⊆ unorientedSet S` distinguishing `Pcal`. -/
theorem not_exists_canonical_isNestedSet_without_finite :
    ¬ ∃ N : ∀ {U : Type} [Lattice U] [SepInvolution U] [IsOrderReversingInvolution U],
        Set U → Set (Set U) → Set (UnorientedSep U),
      (∀ {U : Type} [Lattice U] [SepInvolution U] [IsOrderReversingInvolution U]
          (S : Set U) (Pcal : Set (Set U)),
        IsSepClosed S → IsStructurallySubmodular S → (∀ P ∈ Pcal, IsProfileOn S P) →
          N S Pcal ⊆ unorientedSet S ∧
            IsNestedSet (N S Pcal) ∧
            DistinguishesFamily (N S Pcal) Pcal) ∧
      (∀ {U U' : Type} [Lattice U] [SepInvolution U] [IsOrderReversingInvolution U]
          [Lattice U'] [SepInvolution U'] [IsOrderReversingInvolution U']
          (S : Set U) (hS : IsSepClosed S) (S' : Set U') (hS' : IsSepClosed S')
          (Pcal : Set (Set U)) (Pcal' : Set (Set U')),
        IsStructurallySubmodular S → (∀ P ∈ Pcal, IsProfileOn S P) →
        IsStructurallySubmodular S' → (∀ P' ∈ Pcal', IsProfileOn S' P') →
        ∀ e : SepIso (SepSub S hS) (SepSub S' hS'),
          Pcal' = (fun P ↦ SepSub.val '' (e '' {x : SepSub S hS | x.val ∈ P})) '' Pcal →
          SepSub.toAmbientUnoriented ''
              (e.mapUnoriented '' {r : UnorientedSep (SepSub S hS) |
                SepSub.toAmbientUnoriented r ∈ N S Pcal}) =
            N S' Pcal') := by
  rintro ⟨N, hspec, hequiv⟩
  have hP : ∀ P ∈ shiftProfileFamily, IsProfileOn shiftSepSystem P :=
    fun _ hP ↦ isProfileOn_of_mem_shiftProfileFamily hP
  obtain ⟨hsub, hnest_amb, hdist_amb⟩ :=
    hspec shiftSepSystem shiftProfileFamily
      isSepClosed_shiftSepSystem isStructurallySubmodular_shiftSepSystem hP
  let Nsub : Set (UnorientedSep (SepSub shiftSepSystem isSepClosed_shiftSepSystem)) :=
    {r | SepSub.toAmbientUnoriented r ∈ N shiftSepSystem shiftProfileFamily}
  have himg_Nsub : SepSub.toAmbientUnoriented '' Nsub = N shiftSepSystem shiftProfileFamily := by
    refine Set.Subset.antisymm (Set.image_preimage_subset _ _) fun s hs ↦ ?_
    obtain ⟨a, haS, rfl⟩ := mem_unorientedSet_iff.mp (hsub hs)
    exact ⟨UnorientedSep.mk ⟨a, haS⟩, hs, rfl⟩
  have hnest_sub : IsNestedSet Nsub :=
    SepSub.isNestedSet_toAmbientUnoriented_image_iff.mp (himg_Nsub ▸ hnest_amb)
  have hdist_sub : DistinguishesFamily Nsub shiftSubProfileFamily := by
    rw [distinguishesFamily_iff]
    rintro _ _ ⟨P, hPm, rfl⟩ ⟨Q, hQm, rfl⟩ hne
    have hPQ_ne : P ≠ Q := fun hEq ↦ hne (hEq ▸ rfl)
    obtain ⟨s, hsN, hdist_s⟩ := distinguishesFamily_iff.mp hdist_amb hPm hQm hPQ_ne
    let s_sub : {t : UnorientedSep (Set ShiftPoint) // t ∈ unorientedSet shiftSepSystem} :=
      ⟨s, hsub hsN⟩
    let r := SepSub.unorientedEquiv shiftSepSystem isSepClosed_shiftSepSystem s_sub
    have hr_mem : r ∈ Nsub := by
      change SepSub.toAmbientUnoriented r ∈ N shiftSepSystem shiftProfileFamily
      rw [SepSub.toAmbientUnoriented_unorientedEquiv]
      exact hsN
    exact ⟨r, hr_mem, SepSub.distinguishes_unorientedEquiv_iff.mpr hdist_s⟩
  have hPcal_eq : shiftProfileFamily =
      (fun P ↦ SepSub.val ''
        (shiftSepIso '' {x : SepSub shiftSepSystem isSepClosed_shiftSepSystem | x.val ∈ P})) ''
          shiftProfileFamily := by
    have hval_pre : ∀ {P : Set (Set ShiftPoint)}, P ⊆ shiftSepSystem →
        SepSub.val '' {x : SepSub shiftSepSystem isSepClosed_shiftSepSystem | x.val ∈ P} = P := by
      intro P hPS
      ext Y
      exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hY ↦ ⟨⟨Y, hPS hY⟩, hY, rfl⟩⟩
    ext Q
    simp only [Set.mem_image, mem_shiftProfileFamily_iff]
    constructor
    · rintro (rfl | rfl)
      · refine ⟨shiftProfileFalse, Or.inl rfl, ?_⟩
        rw [image_shiftSepIso_shiftProfileFalse,
          hval_pre isProfileOn_shiftProfileFalse.isOrientationOn.subset]
      · refine ⟨shiftProfileTrue, Or.inr rfl, ?_⟩
        rw [image_shiftSepIso_shiftProfileTrue,
          hval_pre isProfileOn_shiftProfileTrue.isOrientationOn.subset]
    · rintro ⟨P, rfl | rfl, rfl⟩
      · rw [image_shiftSepIso_shiftProfileFalse,
          hval_pre isProfileOn_shiftProfileFalse.isOrientationOn.subset]
        exact Or.inl rfl
      · rw [image_shiftSepIso_shiftProfileTrue,
          hval_pre isProfileOn_shiftProfileTrue.isOrientationOn.subset]
        exact Or.inr rfl
  have heq_amb :
      SepSub.toAmbientUnoriented '' (shiftSepIso.mapUnoriented '' Nsub) =
        SepSub.toAmbientUnoriented '' Nsub := by
    rw [himg_Nsub]
    exact hequiv shiftSepSystem isSepClosed_shiftSepSystem
      shiftSepSystem isSepClosed_shiftSepSystem
      shiftProfileFamily shiftProfileFamily
      isStructurallySubmodular_shiftSepSystem hP
      isStructurallySubmodular_shiftSepSystem hP
      shiftSepIso hPcal_eq
  have hinv_sub : shiftSepIso.mapUnoriented '' Nsub = Nsub :=
    (Set.image_injective.mpr SepSub.toAmbientUnoriented_injective) heq_amb
  exact not_exists_shiftInvariant_isNestedSet_distinguishesFamily
    ⟨Nsub, hnest_sub, hdist_sub, hinv_sub⟩

end Papers.arxiv_2009_02091
