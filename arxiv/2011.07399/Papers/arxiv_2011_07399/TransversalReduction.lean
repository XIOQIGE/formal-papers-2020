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

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2011_07399.MorrisCriterion

import Mathlib.Order.Extension.Linear

/-!
# Membership-Transversal Reduction and General Interval-Graph Criteria

This module formalizes the second half of Section 7 (lines 1228–1265) of
George M. Bergman, *A type of algebraic structure related to sets of intervals*
(`arXiv:2011.07399v1`), extending D. W. Morris's finite-ground-set interval-graph criterion to
arbitrary ground sets `Ω` and arbitrary (possibly infinite) families `C : Set (Set Ω)`. All results
are proved under standard Lean axioms.

Given a not necessarily finite set `Ω` and a family `C : Set (Set Ω)` of subsets of `Ω`, we
establish:

1. **Same-membership equivalence relation and class bound**: points `a, b ∈ Ω` belonging to the
   exact same members of `C` form an equivalence relation `sameMembershipRel C` (`Setoid`
   `sameMembershipSetoid C`). When `C` is finite, `Quotient (sameMembershipSetoid C)` is finite of
   cardinality at most `2 ^ C.ncard`.
2. **Membership transversals and lexicographic order lifting**: every family `C` admits a
   transversal `Ω₀ ⊆ Ω` (`IsMembershipTransversal C Ω₀`) meeting each `sameMembershipRel C` class
   in a unique representative, in canonical bijection with `Quotient (sameMembershipSetoid C)` (so
   `Ω₀` is finite with `Ω₀.ncard ≤ 2 ^ C.ncard` whenever `C` is finite). Restricting `C` to
   `restrictToSet Ω₀ C = {A ∩ Ω₀ | A ∈ C}` preserves and reflects simultaneous order-convexity via
   lexicographic partial-order lifting along equivalence classes followed by Szpilrajn extension.
3. **General interval-graph criteria**: combining transversal reduction with D. W. Morris's
   proposition yields real interval-graph characterizations of `AdmitsConvexLinearOrder C` both for
   finite families `C` on arbitrary `Ω` and, via ultrafilter compactness, for arbitrary infinite
   families `C` on arbitrary `Ω`.

## Main declarations

- `sameMembershipRel`, `sameMembershipRel_def`, `sameMembershipRel_iff`, `sameMembershipRel_refl`,
  `sameMembershipRel_symm`, `sameMembershipRel_trans`, `equivalence_sameMembershipRel`,
  `sameMembershipSetoid`, `sameMembershipSetoid_def`, `sameMembershipSetoid_r`,
  `finite_quotient_sameMembershipSetoid`, `card_quotient_sameMembershipSetoid_le`: same-membership
  equivalence relation on `Ω` and the `2 ^ C.ncard` quotient bound for finite `C`.
- `IsMembershipTransversal`, `isMembershipTransversal_def`, `isMembershipTransversal_iff`,
  `exists_isMembershipTransversal`, `IsMembershipTransversal.equivQuotient`,
  `IsMembershipTransversal.equivQuotient_apply`, `IsMembershipTransversal.finite`,
  `IsMembershipTransversal.ncard_le_two_pow`, `restrictToSet`, `restrictToSet_def`,
  `mem_restrictToSet_iff`, `exists_linearOrder_ordConnected_iff_restrictToSet`,
  `admitsConvexLinearOrder_iff_restrictToSet`: membership transversals, trace family `C₀`, and
  lexicographic lifting of convex linear orders.
- `exists_linearOrder_ordConnected_iff_isIntervalGraph_transversal`,
  `admitsConvexLinearOrder_iff_isIntervalGraph_transversal`,
  `admitsConvexLinearOrder_iff_exists_transversal_isIntervalGraph`,
  `exists_linearOrder_ordConnected_iff_forall_finite_isIntervalGraph`,
  `admitsConvexLinearOrder_iff_forall_finite_isIntervalGraph`: interval-graph criteria for finite
  and arbitrary infinite set families `C` on arbitrary ground sets `Ω`.

## Source correspondence

- Source file: `main.tex` (`arXiv:2011.07399v1`), Section 7.
- Section 7, lines 1233–1243 (equivalence relation `a ∼ b`, `≤ 2 ^ card(C)` classes, transversal
  `Ω₀ ⊆ Ω`, and restricted family `C₀ = {A ∩ Ω₀ | A ∈ C}`):
  `sameMembershipRel`, `equivalence_sameMembershipRel`, `sameMembershipSetoid`,
  `finite_quotient_sameMembershipSetoid`, `card_quotient_sameMembershipSetoid_le`,
  `IsMembershipTransversal`, `exists_isMembershipTransversal`,
  `IsMembershipTransversal.equivQuotient`, `IsMembershipTransversal.finite`,
  `IsMembershipTransversal.ncard_le_two_pow`, `restrictToSet`.
- Section 7, lines 1244–1257 (equivalence between convex linear orders on `Ω` for `C` and on `Ω₀`
  for `C₀` by ordering equivalence classes internally and stacking them according to `≤₀`):
  `exists_linearOrder_ordConnected_iff_restrictToSet`,
  `admitsConvexLinearOrder_iff_restrictToSet`.
- Section 7, lines 1258–1265 (application of Proposition 18 to `(Ω₀, C₀)` for finite `C` and of
  Lemma 1 for infinite `C`):
  `exists_linearOrder_ordConnected_iff_isIntervalGraph_transversal`,
  `admitsConvexLinearOrder_iff_isIntervalGraph_transversal`,
  `admitsConvexLinearOrder_iff_exists_transversal_isIntervalGraph`,
  `exists_linearOrder_ordConnected_iff_forall_finite_isIntervalGraph`,
  `admitsConvexLinearOrder_iff_forall_finite_isIntervalGraph`.
-/

public section

namespace Papers.arxiv_2011_07399

open Set SimpleGraph

/-! ### Same-membership equivalence relation and class cardinality bound -/

section SameMembership

variable {Ω : Type*}

/-- Equivalence relation `a ∼_C b` on `Ω` identifying points that belong to the exact same members
of `C`. -/
def sameMembershipRel (C : Set (Set Ω)) (a b : Ω) : Prop :=
  ∀ ⦃A : Set Ω⦄, A ∈ C → (a ∈ A ↔ b ∈ A)

lemma sameMembershipRel_def (C : Set (Set Ω)) (a b : Ω) :
    sameMembershipRel C a b = ∀ ⦃A : Set Ω⦄, A ∈ C → (a ∈ A ↔ b ∈ A) := by rfl

@[simp, grind =]
theorem sameMembershipRel_iff {C : Set (Set Ω)} {a b : Ω} :
    sameMembershipRel C a b ↔ ∀ ⦃A : Set Ω⦄, A ∈ C → (a ∈ A ↔ b ∈ A) := by rfl

/-- Reflexivity of `sameMembershipRel C`. -/
@[refl]
theorem sameMembershipRel_refl (C : Set (Set Ω)) (a : Ω) : sameMembershipRel C a a := by
  exact fun _ _ ↦ Iff.rfl

/-- Symmetry of `sameMembershipRel C`. -/
@[symm]
theorem sameMembershipRel_symm {C : Set (Set Ω)} {a b : Ω} (h : sameMembershipRel C a b) :
    sameMembershipRel C b a := by
  exact fun _ hA ↦ (h hA).symm

/-- Transitivity of `sameMembershipRel C`. -/
theorem sameMembershipRel_trans {C : Set (Set Ω)} {a b c : Ω} (hab : sameMembershipRel C a b)
    (hbc : sameMembershipRel C b c) : sameMembershipRel C a c := by
  exact fun _ hA ↦ (hab hA).trans (hbc hA)

/-- `sameMembershipRel C` is an equivalence relation on `Ω`. -/
theorem equivalence_sameMembershipRel (C : Set (Set Ω)) : Equivalence (sameMembershipRel C) :=
  ⟨sameMembershipRel_refl C, sameMembershipRel_symm, sameMembershipRel_trans⟩

/-- The `Setoid Ω` attached to `sameMembershipRel C`. -/
def sameMembershipSetoid (C : Set (Set Ω)) : Setoid Ω :=
  ⟨sameMembershipRel C, equivalence_sameMembershipRel C⟩

lemma sameMembershipSetoid_def (C : Set (Set Ω)) :
    sameMembershipSetoid C = ⟨sameMembershipRel C, equivalence_sameMembershipRel C⟩ := by rfl

theorem sameMembershipSetoid_r {C : Set (Set Ω)} {a b : Ω} :
    (sameMembershipSetoid C).r a b ↔ sameMembershipRel C a b := by rfl

/-- Canonical membership-profile injection from `Quotient (sameMembershipSetoid C)` into
`C → Bool`. -/
private noncomputable def quotMembershipProfile (C : Set (Set Ω)) :
    Quotient (sameMembershipSetoid C) → (C → Bool) := by
  classical
  exact Quotient.lift (fun a : Ω ↦ fun A : C ↦ decide (a ∈ A.1)) fun a b hab ↦ by
    funext A
    exact decide_eq_decide.mpr (hab A.2)

private lemma injective_quotMembershipProfile (C : Set (Set Ω)) :
    Function.Injective (quotMembershipProfile C) := by
  classical
  intro q₁ q₂ hq
  refine Quotient.inductionOn₂ q₁ q₂ (fun a b hab ↦ Quotient.sound fun A hA ↦ ?_) hq
  have hA_eq := congrFun hab ⟨A, hA⟩
  exact decide_eq_decide.mp hA_eq

/-- When `C : Set (Set Ω)` is finite, `Quotient (sameMembershipSetoid C)` is finite. -/
theorem finite_quotient_sameMembershipSetoid {C : Set (Set Ω)} (hC : C.Finite) :
    Finite (Quotient (sameMembershipSetoid C)) := by
  have hfinC : Finite C := hC
  exact Finite.of_injective (quotMembershipProfile C) (injective_quotMembershipProfile C)

/-- When `C : Set (Set Ω)` is finite, `sameMembershipSetoid C` has at most `2 ^ C.ncard`
equivalence classes. -/
theorem card_quotient_sameMembershipSetoid_le {C : Set (Set Ω)} (hC : C.Finite) :
    Nat.card (Quotient (sameMembershipSetoid C)) ≤ 2 ^ C.ncard := by
  classical
  have hftC : Fintype C := hC.fintype
  have hfinQ : Finite (Quotient (sameMembershipSetoid C)) :=
    finite_quotient_sameMembershipSetoid hC
  cases nonempty_fintype (Quotient (sameMembershipSetoid C))
  rw [Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  calc Fintype.card (Quotient (sameMembershipSetoid C))
      ≤ Fintype.card (C → Bool) :=
        Fintype.card_le_of_injective (quotMembershipProfile C) (injective_quotMembershipProfile C)
    _ = 2 ^ Fintype.card C := by simp

end SameMembership

/-! ### Membership transversals, trace families, and lexicographic order lifting -/

section TransversalReduction

variable {Ω : Type*}

/-- A subset `Ω₀ ⊆ Ω` is a transversal of `sameMembershipRel C` if every `x : Ω` is
`sameMembershipRel C`-equivalent to a unique representative `y ∈ Ω₀`. -/
def IsMembershipTransversal (C : Set (Set Ω)) (Ω₀ : Set Ω) : Prop :=
  ∀ x : Ω, ∃! y : Ω, y ∈ Ω₀ ∧ sameMembershipRel C x y

lemma isMembershipTransversal_def (C : Set (Set Ω)) (Ω₀ : Set Ω) :
    IsMembershipTransversal C Ω₀ =
      ∀ x : Ω, ∃! y : Ω, y ∈ Ω₀ ∧ sameMembershipRel C x y := by rfl

-- `@[simp]` omitted because `sameMembershipRel_iff` simplifies inside the RHS.
@[grind =]
theorem isMembershipTransversal_iff {C : Set (Set Ω)} {Ω₀ : Set Ω} :
    IsMembershipTransversal C Ω₀ ↔
      ∀ x : Ω, ∃! y : Ω, y ∈ Ω₀ ∧ sameMembershipRel C x y := by rfl

/-- Every family `C : Set (Set Ω)` admits a `sameMembershipRel C` transversal `Ω₀ ⊆ Ω`. -/
theorem exists_isMembershipTransversal (C : Set (Set Ω)) :
    ∃ Ω₀ : Set Ω, IsMembershipTransversal C Ω₀ := by
  let outFn : Quotient (sameMembershipSetoid C) → Ω := Quotient.out
  refine ⟨Set.range outFn, fun x ↦ ?_⟩
  let q : Quotient (sameMembershipSetoid C) := @Quotient.mk' Ω (sameMembershipSetoid C) x
  refine ⟨outFn q, ⟨⟨q, rfl⟩, ?_⟩, ?_⟩
  · exact @Quotient.exact Ω (sameMembershipSetoid C) x (outFn q) (Quotient.out_eq q).symm
  · rintro y ⟨⟨q', rfl⟩, hxy⟩
    have hqq' : q' = q := by
      calc q' = @Quotient.mk' Ω (sameMembershipSetoid C) (outFn q') := (Quotient.out_eq q').symm
        _ = q := Quotient.sound (sameMembershipRel_symm hxy)
    rw [hqq']

/-- Any `sameMembershipRel C` transversal `Ω₀` is in canonical bijection with
`Quotient (sameMembershipSetoid C)`. -/
noncomputable def IsMembershipTransversal.equivQuotient {C : Set (Set Ω)} {Ω₀ : Set Ω}
    (hΩ₀ : IsMembershipTransversal C Ω₀) :
    Ω₀ ≃ Quotient (sameMembershipSetoid C) where
  toFun y := Quotient.mk (sameMembershipSetoid C) y.1
  invFun := Quotient.lift (fun x : Ω ↦ (⟨(hΩ₀ x).choose, (hΩ₀ x).choose_spec.1.1⟩ : Ω₀))
    fun x₁ x₂ hx ↦ Subtype.ext <|
      (hΩ₀ x₂).unique
        ⟨(hΩ₀ x₁).choose_spec.1.1,
          sameMembershipRel_trans (sameMembershipRel_symm hx) (hΩ₀ x₁).choose_spec.1.2⟩
        (hΩ₀ x₂).choose_spec.1
  left_inv y := Subtype.ext <|
    ((hΩ₀ y.1).unique ⟨y.2, sameMembershipRel_refl C y.1⟩ (hΩ₀ y.1).choose_spec.1).symm
  right_inv q := Quotient.inductionOn q fun x ↦
    Quotient.sound (sameMembershipRel_symm (hΩ₀ x).choose_spec.1.2)

@[simp, grind =]
theorem IsMembershipTransversal.equivQuotient_apply {C : Set (Set Ω)} {Ω₀ : Set Ω}
    (hΩ₀ : IsMembershipTransversal C Ω₀) (y : Ω₀) :
    hΩ₀.equivQuotient y = Quotient.mk (sameMembershipSetoid C) y.1 := by rfl

/-- When `C` is finite, every `sameMembershipRel C` transversal `Ω₀ ⊆ Ω` is finite. -/
theorem IsMembershipTransversal.finite {C : Set (Set Ω)} {Ω₀ : Set Ω}
    (hΩ₀ : IsMembershipTransversal C Ω₀) (hC : C.Finite) : Ω₀.Finite := by
  have hfinQ : Finite (Quotient (sameMembershipSetoid C)) :=
    finite_quotient_sameMembershipSetoid hC
  exact Finite.of_equiv (Quotient (sameMembershipSetoid C)) hΩ₀.equivQuotient.symm

/-- When `C` is finite, every `sameMembershipRel C` transversal `Ω₀ ⊆ Ω` has cardinality at most
`2 ^ C.ncard`. -/
theorem IsMembershipTransversal.ncard_le_two_pow {C : Set (Set Ω)} {Ω₀ : Set Ω}
    (hΩ₀ : IsMembershipTransversal C Ω₀) (hC : C.Finite) :
    Ω₀.ncard ≤ 2 ^ C.ncard := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr hΩ₀.equivQuotient]
  exact card_quotient_sameMembershipSetoid_le hC

/-- The trace `C₀ = {A ∩ Ω₀ | A ∈ C}` of a set family `C : Set (Set Ω)` on a subset `Ω₀ ⊆ Ω`,
viewed as a collection of subsets of the subtype `Ω₀`. -/
def restrictToSet (Ω₀ : Set Ω) (C : Set (Set Ω)) : Set (Set Ω₀) :=
  (fun A : Set Ω ↦ (Subtype.val ⁻¹' A : Set Ω₀)) '' C

lemma restrictToSet_def (Ω₀ : Set Ω) (C : Set (Set Ω)) :
    restrictToSet Ω₀ C = (fun A : Set Ω ↦ (Subtype.val ⁻¹' A : Set Ω₀)) '' C := by rfl

@[simp, grind =]
theorem mem_restrictToSet_iff {Ω₀ : Set Ω} {C : Set (Set Ω)} {S : Set Ω₀} :
    S ∈ restrictToSet Ω₀ C ↔ ∃ A ∈ C, Subtype.val ⁻¹' A = S := by rfl

@[instance_reducible]
private noncomputable def pullbackLinearOrderSub {α β : Type*} [LinearOrder β] (f : α → β)
    (hf : Function.Injective f) : LinearOrder α where
  le a b := f a ≤ f b
  le_refl a := le_refl (f a)
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := hf (le_antisymm h₁ h₂)
  le_total a b := le_total (f a) (f b)
  toDecidableLE := Classical.decRel _

/-- **Transversal reduction of simultaneous order-convexity**: for arbitrary `Ω`, arbitrary
`C : Set (Set Ω)`, and any transversal `hΩ₀ : IsMembershipTransversal C Ω₀`, `Ω` admits a linear
order making every member of `C` order-convex if and only if `Ω₀` admits a linear order making
every member of `restrictToSet Ω₀ C` order-convex. -/
theorem exists_linearOrder_ordConnected_iff_restrictToSet {C : Set (Set Ω)} {Ω₀ : Set Ω}
    (hΩ₀ : IsMembershipTransversal C Ω₀) :
    (∃ l : LinearOrder Ω, ∀ A ∈ C, @Set.OrdConnected Ω l.toPreorder A) ↔
      ∃ l₀ : LinearOrder Ω₀,
        ∀ S ∈ restrictToSet Ω₀ C, @Set.OrdConnected Ω₀ l₀.toPreorder S := by
  refine ⟨fun ⟨l, hl⟩ ↦ ?_, fun ⟨l₀, hl₀⟩ ↦ ?_⟩
  · let l₀ : LinearOrder Ω₀ :=
      @pullbackLinearOrderSub Ω₀ Ω l Subtype.val Subtype.val_injective
    refine ⟨l₀, ?_⟩
    rintro _ ⟨A, hA, rfl⟩
    exact (@ordConnected_iff_forall_mem_of_le Ω₀ l₀ (Subtype.val ⁻¹' A)).mpr
      fun x y z hxy hyz hx hy ↦
        (@ordConnected_iff_forall_mem_of_le Ω l A).mp (hl A hA) hxy hyz hx hy
  · let rep (x : Ω) : Ω₀ := ⟨(hΩ₀ x).choose, (hΩ₀ x).choose_spec.1.1⟩
    have hrep_rel (x : Ω) : sameMembershipRel C x (rep x).1 := (hΩ₀ x).choose_spec.1.2
    let r : Ω → Ω → Prop := fun x y ↦ x = y ∨ @LT.lt Ω₀ l₀.toLT (rep x) (rep y)
    have hr : IsPartialOrder Ω r :=
      { refl := fun _ ↦ .inl rfl
        trans := by
          rintro x y z (rfl | hxy) (rfl | hyz)
          · exact .inl rfl
          · exact .inr hyz
          · exact .inr hxy
          · exact .inr (@lt_trans Ω₀ l₀.toPreorder _ _ _ hxy hyz)
        antisymm := by
          rintro x y (rfl | hxy) (hyx | hyx)
          · rfl
          · rfl
          · exact hyx.symm
          · exact (@lt_asymm Ω₀ l₀.toPreorder _ _ hxy hyx).elim }
    obtain ⟨s, hs, hrs⟩ := extend_partialOrder r
    let l : LinearOrder Ω :=
      { le := s
        le_refl := hs.refl
        le_trans := hs.trans
        le_antisymm := hs.antisymm
        le_total := hs.total
        toDecidableLE := Classical.decRel s }
    have hs_imp_le {x y : Ω} (hxy : s x y) : @LE.le Ω₀ l₀.toLE (rep x) (rep y) := by
      by_contra hnot
      have hlt : @LT.lt Ω₀ l₀.toLT (rep y) (rep x) := @lt_of_not_ge Ω₀ l₀ _ _ hnot
      have hyx : s y x := hrs y x (.inr hlt)
      have heq : x = y := hs.antisymm x y hxy hyx
      exact (@lt_irrefl Ω₀ l₀.toPreorder (rep x)) (heq ▸ hlt)
    refine ⟨l, fun A hA ↦ (@ordConnected_iff_forall_mem_of_le Ω l A).mpr
      fun x z y hxz hzy hx hy ↦ ?_⟩
    have hrep_x : rep x ∈ (Subtype.val ⁻¹' A : Set Ω₀) := (hrep_rel x hA).mp hx
    have hrep_y : rep y ∈ (Subtype.val ⁻¹' A : Set Ω₀) := (hrep_rel y hA).mp hy
    have hOrdS : @Set.OrdConnected Ω₀ l₀.toPreorder (Subtype.val ⁻¹' A) :=
      hl₀ (Subtype.val ⁻¹' A) ⟨A, hA, rfl⟩
    have hrep_z : rep z ∈ (Subtype.val ⁻¹' A : Set Ω₀) :=
      (@ordConnected_iff_forall_mem_of_le Ω₀ l₀ (Subtype.val ⁻¹' A)).mp hOrdS
        (hs_imp_le hxz) (hs_imp_le hzy) hrep_x hrep_y
    exact (hrep_rel z hA).mpr hrep_z

/-- `AdmitsConvexLinearOrder` formulation of
`exists_linearOrder_ordConnected_iff_restrictToSet`. -/
theorem admitsConvexLinearOrder_iff_restrictToSet {C : Set (Set Ω)} {Ω₀ : Set Ω}
    (hΩ₀ : IsMembershipTransversal C Ω₀) :
    AdmitsConvexLinearOrder C ↔ AdmitsConvexLinearOrder (restrictToSet Ω₀ C) := by
  rw [admitsConvexLinearOrder_iff, admitsConvexLinearOrder_iff,
    exists_linearOrder_ordConnected_iff_restrictToSet hΩ₀]

/-! ### Interval-graph criteria on arbitrary ground sets -/

/-- **Interval-graph criterion for finite families on arbitrary ground sets**: for a finite family
`C : Set (Set Ω)` on an arbitrary ground set `Ω` and any transversal
`hΩ₀ : IsMembershipTransversal C Ω₀`, `C` admits a convex linear order on `Ω` if and only if
`setIntersectionGraph (singletonAugmented (restrictToSet Ω₀ C))` is a real interval graph. -/
theorem exists_linearOrder_ordConnected_iff_isIntervalGraph_transversal {C : Set (Set Ω)}
    (hC : C.Finite) {Ω₀ : Set Ω} (hΩ₀ : IsMembershipTransversal C Ω₀) :
    (∃ l : LinearOrder Ω, ∀ A ∈ C, @Set.OrdConnected Ω l.toPreorder A) ↔
      (setIntersectionGraph (singletonAugmented (restrictToSet Ω₀ C))).IsIntervalGraph := by
  have hfinΩ₀ : Finite Ω₀ := hΩ₀.finite hC
  rw [exists_linearOrder_ordConnected_iff_restrictToSet hΩ₀,
    exists_linearOrder_ordConnected_iff_isIntervalGraph_singletonAugmented]

/-- `AdmitsConvexLinearOrder` formulation of
`exists_linearOrder_ordConnected_iff_isIntervalGraph_transversal`. -/
theorem admitsConvexLinearOrder_iff_isIntervalGraph_transversal {C : Set (Set Ω)}
    (hC : C.Finite) {Ω₀ : Set Ω} (hΩ₀ : IsMembershipTransversal C Ω₀) :
    AdmitsConvexLinearOrder C ↔
      (setIntersectionGraph (singletonAugmented (restrictToSet Ω₀ C))).IsIntervalGraph := by
  rw [admitsConvexLinearOrder_iff,
    exists_linearOrder_ordConnected_iff_isIntervalGraph_transversal hC hΩ₀]

/-- Existential-transversal interval-graph criterion for a finite family `C : Set (Set Ω)` on an
arbitrary ground set `Ω`. -/
theorem admitsConvexLinearOrder_iff_exists_transversal_isIntervalGraph {C : Set (Set Ω)}
    (hC : C.Finite) :
    AdmitsConvexLinearOrder C ↔
      ∃ Ω₀ : Set Ω, IsMembershipTransversal C Ω₀ ∧
        (setIntersectionGraph (singletonAugmented (restrictToSet Ω₀ C))).IsIntervalGraph := by
  refine ⟨fun h ↦ ?_, fun ⟨Ω₀, hΩ₀, hG⟩ ↦
    (admitsConvexLinearOrder_iff_isIntervalGraph_transversal hC hΩ₀).mpr hG⟩
  obtain ⟨Ω₀, hΩ₀⟩ := exists_isMembershipTransversal C
  exact ⟨Ω₀, hΩ₀, (admitsConvexLinearOrder_iff_isIntervalGraph_transversal hC hΩ₀).mp h⟩

/-- **Interval-graph criterion for arbitrary (possibly infinite) families `C` on arbitrary `Ω`**:
there exists a linear order on `Ω` making every member of `C` order-convex if and only if for every
finite subfamily `C' ⊆ C` and every transversal `Ω₀` of `sameMembershipRel C'`, the intersection
graph of `singletonAugmented (restrictToSet Ω₀ C')` is a real interval graph. -/
theorem exists_linearOrder_ordConnected_iff_forall_finite_isIntervalGraph (C : Set (Set Ω)) :
    (∃ l : LinearOrder Ω, ∀ A ∈ C, @Set.OrdConnected Ω l.toPreorder A) ↔
      ∀ C' ⊆ C, C'.Finite → ∀ Ω₀ : Set Ω, IsMembershipTransversal C' Ω₀ →
        (setIntersectionGraph (singletonAugmented (restrictToSet Ω₀ C'))).IsIntervalGraph := by
  rw [exists_linearOrder_ordConnected_iff_forall_finite]
  refine ⟨fun h C' hC'sub hC'fin Ω₀ hΩ₀ ↦
      (exists_linearOrder_ordConnected_iff_isIntervalGraph_transversal hC'fin hΩ₀).mp
        (h C' hC'sub hC'fin),
    fun h C' hC'sub hC'fin ↦ ?_⟩
  obtain ⟨Ω₀, hΩ₀⟩ := exists_isMembershipTransversal C'
  exact (exists_linearOrder_ordConnected_iff_isIntervalGraph_transversal hC'fin hΩ₀).mpr
    (h C' hC'sub hC'fin Ω₀ hΩ₀)

/-- Existential-transversal `AdmitsConvexLinearOrder` criterion for arbitrary families `C` on
arbitrary ground sets `Ω`. -/
theorem admitsConvexLinearOrder_iff_forall_finite_isIntervalGraph (C : Set (Set Ω)) :
    AdmitsConvexLinearOrder C ↔
      ∀ C' ⊆ C, C'.Finite →
        ∃ Ω₀ : Set Ω, IsMembershipTransversal C' Ω₀ ∧
          (setIntersectionGraph (singletonAugmented (restrictToSet Ω₀ C'))).IsIntervalGraph := by
  rw [admitsConvexLinearOrder_iff_forall_finite]
  refine ⟨fun h C' hC'sub hC'fin ↦
      (admitsConvexLinearOrder_iff_exists_transversal_isIntervalGraph hC'fin).mp
        (h C' hC'sub hC'fin),
    fun h C' hC'sub hC'fin ↦
      (admitsConvexLinearOrder_iff_exists_transversal_isIntervalGraph hC'fin).mpr
        (h C' hC'sub hC'fin)⟩

end TransversalReduction

end Papers.arxiv_2011_07399
