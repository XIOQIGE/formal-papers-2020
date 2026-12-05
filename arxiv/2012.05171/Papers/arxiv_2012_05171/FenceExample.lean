module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serge Bouc, "Germs in a poset",
   arXiv:2012.05171 (v1), https://arxiv.org/abs/2012.05171v1. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Cover
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2012_05171.JoinIrreducible

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Four-Element Fence Counterexample and Partition Uniqueness

This module formalizes Paragraphs 7 and 9 of Section 5 of Serge Bouc, *"Germs in a poset"*
(`arXiv:2012.05171v1`), under standard Lean axioms:

1. **Four-element fence poset `Fence4` (`\mathrm{Irr}(G(U)) \not\simeq U`)**: defines `Fence4`,
   certifies the Hasse cover relations of `Fence4` (4 vertices, 3 edges) and `GermClosure Fence4`
   (6 vertices, 7 edges), proves `germSet Fence4 = ∅` and `Nat.card (GermClosure Fence4) = 6`,
   identifies the 3 join-irreducible elements of `GermClosure Fence4`, and proves
   `IsEmpty (joinIrreducibleSet (GermClosure Fence4) ≃o Fence4)`.
2. **Partition uniqueness of `T \ \mathrm{Grm}(T)`**: proves that every germ of a finite bounded
   lattice `T` equals the join of strictly smaller elements, deduces from the power-set interval
   partition that `(germSet T)ᶜ` is the unique germ extensible subset of `T` with germ closure
   image `Set.univ`, and derives `T ≃o G(T \ \mathrm{Grm}(T))` via the partition.

## Main declarations

- **Fence counterexample**: `Fence4`, `fence4A` (`fence4A_def`), `fence4B` (`fence4B_def`),
  `fence4C₁` (`fence4C₁_def`), `fence4C₂` (`fence4C₂_def`), `fence4_covBy_iff`, `fence4_card`,
  `fence4_germSet_empty`, `fence4_germClosureSet_eq`, `fence4_germClosure_covBy_iff`,
  `fence4_germClosure_card`, `fence4_germClosure_irr_eq`, `fence4_germClosure_irr_card`,
  `fence4_germClosure_irr_not_iso`.
- **Partition uniqueness**: `germ_eq_sup_Iio`, `compl_germSet_isGermExtensible_and_image_univ`,
  `compl_germSet_unique_image_univ`, `latticeIsoGermClosureCompl_via_partition`,
  `compl_germSet_isGermExtensibleOfNonempty_and_image_univ`,
  `compl_germSet_unique_image_univ_of_nonempty`,
  `latticeIsoGermClosureCompl_via_partition_of_nonempty`.

## Source correspondence

- `main.tex` (Section 5, , `arXiv:2012.05171v1`):
  - Paragraph 7 (lines 711–721): `Papers.arxiv_2012_05171.Fence4`,
    `Papers.arxiv_2012_05171.fence4A`, `Papers.arxiv_2012_05171.fence4B`,
    `Papers.arxiv_2012_05171.fence4C₁`, `Papers.arxiv_2012_05171.fence4C₂`,
    `Papers.arxiv_2012_05171.fence4_covBy_iff`, `Papers.arxiv_2012_05171.fence4_germSet_empty`,
    `Papers.arxiv_2012_05171.fence4_germClosureSet_eq`,
    `Papers.arxiv_2012_05171.fence4_germClosure_covBy_iff`,
    `Papers.arxiv_2012_05171.fence4_germClosure_card`,
    `Papers.arxiv_2012_05171.fence4_germClosure_irr_eq`,
    `Papers.arxiv_2012_05171.fence4_germClosure_irr_card`,
    `Papers.arxiv_2012_05171.fence4_germClosure_irr_not_iso`.
  - Paragraph 9 (line 757): `Papers.arxiv_2012_05171.germ_eq_sup_Iio`,
    `Papers.arxiv_2012_05171.compl_germSet_isGermExtensible_and_image_univ`,
    `Papers.arxiv_2012_05171.compl_germSet_unique_image_univ`,
    `Papers.arxiv_2012_05171.latticeIsoGermClosureCompl_via_partition`,
    `Papers.arxiv_2012_05171.compl_germSet_isGermExtensibleOfNonempty_and_image_univ`,
    `Papers.arxiv_2012_05171.compl_germSet_unique_image_univ_of_nonempty`,
    `Papers.arxiv_2012_05171.latticeIsoGermClosureCompl_via_partition_of_nonempty`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_05171

section PrivateHelpers

private lemma val_bot_germClosure {U : Type*} [PartialOrder U] [Finite U] :
    (⊥ : GermClosure U).1 = ⊥ :=
  SetLike.coe_injective (by simp [coe_bot_germClosure])

private lemma val_top_germClosure {U : Type*} [PartialOrder U] :
    (⊤ : GermClosure U).1 = ⊤ :=
  SetLike.coe_injective (by simp [coe_top_germClosure])

private lemma card_subtype_of_nodup_list {α : Type*} [Finite α]
    (s : Set α) (l : List α) (hSet : s = {x | x ∈ l}) (hNodup : l.Nodup) :
    Nat.card s = l.length := by
  classical
  let _ : Fintype s := Fintype.ofFinite s
  rw [Nat.card_eq_fintype_card]
  have mem_iff : ∀ x : α, x ∈ s ↔ x ∈ l := fun x ↦ by rw [hSet]; rfl
  let e : Fin l.length ≃ s :=
    { toFun := fun i ↦ ⟨l[i], (mem_iff l[i]).mpr (List.getElem_mem i.isLt)⟩
      invFun := fun x ↦ ⟨l.idxOf x.1, List.idxOf_lt_length_iff.mpr ((mem_iff x.1).mp x.2)⟩
      left_inv := fun i ↦ Fin.ext (hNodup.idxOf_getElem (i := i.1) i.2)
      right_inv := fun x ↦
        Subtype.ext (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((mem_iff x.1).mp x.2))) }
  exact (Fintype.card_congr e.symm).trans (Fintype.card_fin l.length)

private lemma nonempty_boundedOrder_of_finite_lattice (T : Type*) [Lattice T] [Finite T]
    [Nonempty T] : Nonempty (BoundedOrder T) := by
  obtain ⟨tVal, _, hTopMax⟩ := wellFounded_gt.has_min (Set.univ : Set T) Set.univ_nonempty
  obtain ⟨bVal, _, hBotMin⟩ := wellFounded_lt.has_min (Set.univ : Set T) Set.univ_nonempty
  exact ⟨{
    top := tVal
    le_top := fun x ↦ (eq_of_le_of_not_lt le_sup_left (hTopMax (tVal ⊔ x) trivial)) ▸ le_sup_right
    bot := bVal
    bot_le := fun x ↦ (eq_of_le_of_not_lt inf_le_left (hBotMin (bVal ⊓ x) trivial)) ▸ inf_le_right
  }⟩

end PrivateHelpers

section ExampleFence4

/-- The four-element fence (N-shaped) poset `{a, b, c₁, c₂}` with `a < c₁`, `b < c₁`, `b < c₂`,
and `¬ a ≤ c₂`, realized as a full subposet of `Fin 2 × Fin 2 × Fin 2`. -/
abbrev Fence4 : Type :=
  {x : Fin 2 × Fin 2 × Fin 2 //
    x = (1, 0, 0) ∨ x = (0, 1, 0) ∨ x = (1, 1, 0) ∨ x = (0, 1, 1)}

/-- Minimal element `a = (1, 0, 0)` of `Fence4`. -/
def fence4A : Fence4 := ⟨(1, 0, 0), by decide⟩

/-- Definitional unfolding of `fence4A`. -/
theorem fence4A_def : fence4A = ⟨(1, 0, 0), by decide⟩ := by rfl

/-- Minimal element `b = (0, 1, 0)` of `Fence4`. -/
def fence4B : Fence4 := ⟨(0, 1, 0), by decide⟩

/-- Definitional unfolding of `fence4B`. -/
theorem fence4B_def : fence4B = ⟨(0, 1, 0), by decide⟩ := by rfl

/-- Maximal element `c₁ = (1, 1, 0)` of `Fence4` above both `a` and `b`. -/
def fence4C₁ : Fence4 := ⟨(1, 1, 0), by decide⟩

/-- Definitional unfolding of `fence4C₁`. -/
theorem fence4C₁_def : fence4C₁ = ⟨(1, 1, 0), by decide⟩ := by rfl

/-- Maximal element `c₂ = (0, 1, 1)` of `Fence4` above `b` only. -/
def fence4C₂ : Fence4 := ⟨(0, 1, 1), by decide⟩

/-- Definitional unfolding of `fence4C₂`. -/
theorem fence4C₂_def : fence4C₂ = ⟨(0, 1, 1), by decide⟩ := by rfl

private lemma fence4_cases (x : Fence4) :
    x = fence4A ∨ x = fence4B ∨ x = fence4C₁ ∨ x = fence4C₂ := by
  rcases x with ⟨x, hx⟩
  rcases hx with rfl | rfl | rfl | rfl <;> simp [fence4A, fence4B, fence4C₁, fence4C₂]

private def fence4Ble (x y : Fence4) : Bool :=
  decide (x.1.1 ≤ y.1.1) && decide (x.1.2.1 ≤ y.1.2.1) && decide (x.1.2.2 ≤ y.1.2.2)

private lemma fence4Ble_eq_true (x y : Fence4) : fence4Ble x y = true ↔ x ≤ y := by
  rcases fence4_cases x with rfl | rfl | rfl | rfl <;>
    rcases fence4_cases y with rfl | rfl | rfl | rfl <;> decide

/-- Hasse diagram cover characterization of `Fence4`: the cover relations `x ⋖ y` are precisely
the three edges `fence4A ⋖ fence4C₁`, `fence4B ⋖ fence4C₁`, and `fence4B ⋖ fence4C₂`. -/
theorem fence4_covBy_iff (x y : Fence4) :
    x ⋖ y ↔
      (x = fence4A ∧ y = fence4C₁) ∨
      (x = fence4B ∧ y = fence4C₁) ∨
      (x = fence4B ∧ y = fence4C₂) := by
  rw [covBy_iff_lt_and_eq_or_eq]
  have hAll : (∀ c : Fence4, x ≤ c → c ≤ y → c = x ∨ c = y) ↔
      (x ≤ fence4A → fence4A ≤ y → fence4A = x ∨ fence4A = y) ∧
      (x ≤ fence4B → fence4B ≤ y → fence4B = x ∨ fence4B = y) ∧
      (x ≤ fence4C₁ → fence4C₁ ≤ y → fence4C₁ = x ∨ fence4C₁ = y) ∧
      (x ≤ fence4C₂ → fence4C₂ ≤ y → fence4C₂ = x ∨ fence4C₂ = y) :=
    ⟨fun h ↦ ⟨h fence4A, h fence4B, h fence4C₁, h fence4C₂⟩,
      fun ⟨ha, hb, hc1, hc2⟩ c ↦ by
        rcases fence4_cases c with rfl | rfl | rfl | rfl <;> assumption⟩
  rw [hAll, lt_iff_le_not_ge]
  simp only [← fence4Ble_eq_true]
  rcases fence4_cases x with rfl | rfl | rfl | rfl <;>
    rcases fence4_cases y with rfl | rfl | rfl | rfl <;>
    simp [fence4Ble, fence4A, fence4B, fence4C₁, fence4C₂]

/-- The four-element fence poset `Fence4` has cardinality `4`. -/
theorem fence4_card : Nat.card Fence4 = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide

/-- The four-element fence poset `Fence4` has no germs. -/
theorem fence4_germSet_empty : germSet Fence4 = ∅ := by
  ext u
  simp only [mem_germSet_iff, Set.mem_empty_iff_false, iff_false]
  intro hu
  rcases fence4_cases u with rfl | rfl | rfl | rfl
  · have hb : fence4B ∈ upperBounds (Set.Iio fence4A) := fun x hx ↦ by
      rw [Set.mem_Iio, lt_iff_le_not_ge] at hx
      rcases fence4_cases x with rfl | rfl | rfl | rfl <;> revert hx <;> decide
    exact absurd (hu.isLUB_Iio.2 hb) (by decide)
  · have ha : fence4A ∈ upperBounds (Set.Iio fence4B) := fun x hx ↦ by
      rw [Set.mem_Iio, lt_iff_le_not_ge] at hx
      rcases fence4_cases x with rfl | rfl | rfl | rfl <;> revert hx <;> decide
    exact absurd (hu.isLUB_Iio.2 ha) (by decide)
  · obtain ⟨v, hv⟩ := isGerm_iff.mp hu
    have hvEq : v = fence4C₁ := by
      rcases fence4_cases v with rfl | rfl | rfl | rfl <;> (have h := hv.le; revert h; decide)
    subst hvEq
    have hc2 : fence4C₂ ∈ lowerBounds (Set.Ioi fence4C₁) := fun x hx ↦ by
      rw [Set.mem_Ioi, lt_iff_le_not_ge] at hx
      rcases fence4_cases x with rfl | rfl | rfl | rfl <;> revert hx <;> decide
    exact absurd (hv.isGLB_Ioi.2 hc2) (by decide)
  · have hb : fence4B ∈ upperBounds (Set.Iio fence4C₂) := fun x hx ↦ by
      rw [Set.mem_Iio, lt_iff_le_not_ge] at hx
      rcases fence4_cases x with rfl | rfl | rfl | rfl <;> revert hx <;> decide
    exact absurd (hu.isLUB_Iio.2 hb) (by decide)

private def fence4ConeBool (b0 b1 b2 b3 : Bool) (x : Fence4) : Bool :=
  (!b0 || fence4Ble x fence4A) && (!b1 || fence4Ble x fence4B) &&
  (!b2 || fence4Ble x fence4C₁) && (!b3 || fence4Ble x fence4C₂)

private lemma fence4ConeBool_spec (b0 b1 b2 b3 : Bool) :
    (fence4ConeBool b0 b1 b2 b3 fence4A == false &&
     fence4ConeBool b0 b1 b2 b3 fence4B == false &&
     fence4ConeBool b0 b1 b2 b3 fence4C₁ == false &&
     fence4ConeBool b0 b1 b2 b3 fence4C₂ == false) ||
    (fence4ConeBool b0 b1 b2 b3 fence4A == fence4Ble fence4A fence4A &&
     fence4ConeBool b0 b1 b2 b3 fence4B == fence4Ble fence4B fence4A &&
     fence4ConeBool b0 b1 b2 b3 fence4C₁ == fence4Ble fence4C₁ fence4A &&
     fence4ConeBool b0 b1 b2 b3 fence4C₂ == fence4Ble fence4C₂ fence4A) ||
    (fence4ConeBool b0 b1 b2 b3 fence4A == fence4Ble fence4A fence4B &&
     fence4ConeBool b0 b1 b2 b3 fence4B == fence4Ble fence4B fence4B &&
     fence4ConeBool b0 b1 b2 b3 fence4C₁ == fence4Ble fence4C₁ fence4B &&
     fence4ConeBool b0 b1 b2 b3 fence4C₂ == fence4Ble fence4C₂ fence4B) ||
    (fence4ConeBool b0 b1 b2 b3 fence4A == fence4Ble fence4A fence4C₂ &&
     fence4ConeBool b0 b1 b2 b3 fence4B == fence4Ble fence4B fence4C₂ &&
     fence4ConeBool b0 b1 b2 b3 fence4C₁ == fence4Ble fence4C₁ fence4C₂ &&
     fence4ConeBool b0 b1 b2 b3 fence4C₂ == fence4Ble fence4C₂ fence4C₂) ||
    (fence4ConeBool b0 b1 b2 b3 fence4A == fence4Ble fence4A fence4C₁ &&
     fence4ConeBool b0 b1 b2 b3 fence4B == fence4Ble fence4B fence4C₁ &&
     fence4ConeBool b0 b1 b2 b3 fence4C₁ == fence4Ble fence4C₁ fence4C₁ &&
     fence4ConeBool b0 b1 b2 b3 fence4C₂ == fence4Ble fence4C₂ fence4C₁) ||
    (fence4ConeBool b0 b1 b2 b3 fence4A &&
     fence4ConeBool b0 b1 b2 b3 fence4B &&
     fence4ConeBool b0 b1 b2 b3 fence4C₁ &&
     fence4ConeBool b0 b1 b2 b3 fence4C₂) = true := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

/-- Explicit enumeration of the underlying set `germClosureSet Fence4` of `G(Fence4)` as six
distinct lower sets: `⊥`, `LowerSet.Iic fence4A`, `LowerSet.Iic fence4B`, `LowerSet.Iic fence4C₂`,
`LowerSet.Iic fence4C₁`, and `⊤`. -/
theorem fence4_germClosureSet_eq :
    germClosureSet Fence4 =
      {⊥, LowerSet.Iic fence4A, LowerSet.Iic fence4B, LowerSet.Iic fence4C₂,
        LowerSet.Iic fence4C₁, ⊤} ∧
      [⊥, LowerSet.Iic fence4A, LowerSet.Iic fence4B, LowerSet.Iic fence4C₂,
        LowerSet.Iic fence4C₁, ⊤].Nodup := by
  have hBotCone : (⊥ : LowerSet Fence4) = lowerConeIn {fence4A, fence4B} :=
    SetLike.ext fun x ↦ by
      simp only [LowerSet.notMem_bot, mem_lowerConeIn_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, false_iff, not_forall]
      rcases fence4_cases x with rfl | rfl | rfl | rfl <;>
        [exact ⟨fence4B, Or.inr rfl, by decide⟩; exact ⟨fence4A, Or.inl rfl, by decide⟩;
         exact ⟨fence4A, Or.inl rfl, by decide⟩; exact ⟨fence4A, Or.inl rfl, by decide⟩]
  have hSetEq : germClosureSet Fence4 =
      {⊥, LowerSet.Iic fence4A, LowerSet.Iic fence4B, LowerSet.Iic fence4C₂,
        LowerSet.Iic fence4C₁, ⊤} := by
    classical
    ext s
    rw [mem_germClosureSet_iff, mem_germLambdaSet_iff, mem_germHatSet_iff]
    refine ⟨?_, ?_⟩
    · rintro (⟨B, rfl⟩ | ⟨r, hr, _⟩)
      · let b0 := decide (fence4A ∈ B)
        let b1 := decide (fence4B ∈ B)
        let b2 := decide (fence4C₁ ∈ B)
        let b3 := decide (fence4C₂ ∈ B)
        have hEquiv : ∀ x : Fence4,
            x ∈ lowerConeIn B ↔ fence4ConeBool b0 b1 b2 b3 x = true := fun x ↦ by
          rw [mem_lowerConeIn_iff]
          simp only [fence4ConeBool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not, fence4Ble_eq_true, and_assoc, b0, b1, b2, b3]
          refine ⟨fun h ↦ ⟨or_iff_not_imp_left.mpr fun hna ↦ h fence4A (not_not.mp hna),
            or_iff_not_imp_left.mpr fun hnb ↦ h fence4B (not_not.mp hnb),
            or_iff_not_imp_left.mpr fun hnc1 ↦ h fence4C₁ (not_not.mp hnc1),
            or_iff_not_imp_left.mpr fun hnc2 ↦ h fence4C₂ (not_not.mp hnc2)⟩, fun h y hy ↦ ?_⟩
          rcases fence4_cases y with rfl | rfl | rfl | rfl
          · exact h.1.resolve_left (not_not.mpr hy)
          · exact h.2.1.resolve_left (not_not.mpr hy)
          · exact h.2.2.1.resolve_left (not_not.mpr hy)
          · exact h.2.2.2.resolve_left (not_not.mpr hy)
        have hSpec := fence4ConeBool_spec b0 b1 b2 b3
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hSpec
        have hBotEq : (∀ y : Fence4, fence4ConeBool b0 b1 b2 b3 y = false) →
            lowerConeIn B = ⊥ := fun h ↦ SetLike.ext fun x ↦ by rw [hEquiv x, h x]; simp
        have hIicEq : ∀ u : Fence4,
            (∀ y : Fence4, fence4ConeBool b0 b1 b2 b3 y = fence4Ble y u) →
            lowerConeIn B = LowerSet.Iic u := fun u h ↦ SetLike.ext fun x ↦ by
          rw [hEquiv x, h x, fence4Ble_eq_true, LowerSet.mem_Iic_iff]
        have hTopEq : (∀ y : Fence4, fence4ConeBool b0 b1 b2 b3 y = true) →
            lowerConeIn B = ⊤ := fun h ↦ SetLike.ext fun x ↦ by rw [hEquiv x, h x]; simp
        rcases hSpec with ((((h | h) | h) | h) | h) | h
        · rw [hBotEq fun y ↦ by rcases fence4_cases y with rfl | rfl | rfl | rfl <;>
            [exact h.1.1.1; exact h.1.1.2; exact h.1.2; exact h.2]]
          exact Set.mem_insert _ _
        · rw [hIicEq fence4A fun y ↦ by rcases fence4_cases y with rfl | rfl | rfl | rfl <;>
            [exact h.1.1.1; exact h.1.1.2; exact h.1.2; exact h.2]]
          exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · rw [hIicEq fence4B fun y ↦ by rcases fence4_cases y with rfl | rfl | rfl | rfl <;>
            [exact h.1.1.1; exact h.1.1.2; exact h.1.2; exact h.2]]
          exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        · rw [hIicEq fence4C₂ fun y ↦ by rcases fence4_cases y with rfl | rfl | rfl | rfl <;>
            [exact h.1.1.1; exact h.1.1.2; exact h.1.2; exact h.2]]
          simp
        · rw [hIicEq fence4C₁ fun y ↦ by rcases fence4_cases y with rfl | rfl | rfl | rfl <;>
            [exact h.1.1.1; exact h.1.1.2; exact h.1.2; exact h.2]]
          simp
        · rw [hTopEq fun y ↦ by rcases fence4_cases y with rfl | rfl | rfl | rfl <;>
            [exact h.1.1.1; exact h.1.1.2; exact h.1.2; exact h.2]]
          simp
      · exact False.elim (fence4_germSet_empty ▸ mem_germSet_iff.mpr hr : r ∈ (∅ : Set Fence4))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inl ⟨{fence4A, fence4B}, hBotCone⟩
      · exact Or.inl ⟨{fence4A}, (lowerConeIn_singleton fence4A).symm⟩
      · exact Or.inl ⟨{fence4B}, (lowerConeIn_singleton fence4B).symm⟩
      · exact Or.inl ⟨{fence4C₂}, (lowerConeIn_singleton fence4C₂).symm⟩
      · exact Or.inl ⟨{fence4C₁}, (lowerConeIn_singleton fence4C₁).symm⟩
      · exact Or.inl ⟨∅, lowerConeIn_empty.symm⟩
  have hBotIic : ∀ u : Fence4, (⊥ : LowerSet Fence4) ≠ LowerSet.Iic u := fun u h ↦
    (h ▸ LowerSet.mem_Iic_iff.mpr le_rfl : u ∈ (⊥ : LowerSet Fence4))
  have hTopIic : ∀ u : Fence4, (⊤ : LowerSet Fence4) ≠ LowerSet.Iic u := fun u h ↦ by
    have h1 : fence4A ≤ u := LowerSet.mem_Iic_iff.mp (h ▸ (trivial : fence4A ∈ (⊤ : LowerSet _)))
    have h2 : fence4C₂ ≤ u := LowerSet.mem_Iic_iff.mp (h ▸ (trivial : fence4C₂ ∈ (⊤ : LowerSet _)))
    rcases fence4_cases u with rfl | rfl | rfl | rfl <;> revert h1 h2 <;> decide
  have hNodup : [⊥, LowerSet.Iic fence4A, LowerSet.Iic fence4B, LowerSet.Iic fence4C₂,
      LowerSet.Iic fence4C₁, ⊤].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, ?_, ?_, ?_, fun h ↦ hTopIic fence4C₁ h.symm, by simp⟩
    · rintro (h | h | h | h | h) <;>
        [exact hBotIic _ h; exact hBotIic _ h; exact hBotIic _ h; exact hBotIic _ h;
         exact (h ▸ (trivial : fence4A ∈ (⊤ : LowerSet Fence4)) : fence4A ∈ (⊥ : LowerSet Fence4))]
    · rintro (h | h | h | h) <;>
        [exact absurd (LowerSet.Iic_injective h) (by decide);
         exact absurd (LowerSet.Iic_injective h) (by decide);
         exact absurd (LowerSet.Iic_injective h) (by decide);
         exact hTopIic fence4A h.symm]
    · rintro (h | h | h) <;>
        [exact absurd (LowerSet.Iic_injective h) (by decide);
         exact absurd (LowerSet.Iic_injective h) (by decide);
         exact hTopIic fence4B h.symm]
    · rintro (h | h) <;>
        [exact absurd (LowerSet.Iic_injective h) (by decide);
         exact hTopIic fence4C₂ h.symm]
  exact ⟨hSetEq, hNodup⟩

/-- The germ closure `G(Fence4)` has cardinality `6`. -/
theorem fence4_germClosure_card :
    Nat.card (GermClosure Fence4) = 6 := by
  obtain ⟨hSet, hNodup⟩ := fence4_germClosureSet_eq
  exact card_subtype_of_nodup_list (germClosureSet Fence4)
    [⊥, LowerSet.Iic fence4A, LowerSet.Iic fence4B, LowerSet.Iic fence4C₂,
      LowerSet.Iic fence4C₁, ⊤]
    (by rw [hSet]; ext x; simp) hNodup

private noncomputable def fence4GCElem : Fin 6 → GermClosure Fence4
  | 0 => ⊥
  | 1 => germEmbed Fence4 fence4A
  | 2 => germEmbed Fence4 fence4B
  | 3 => germEmbed Fence4 fence4C₂
  | 4 => germEmbed Fence4 fence4C₁
  | 5 => ⊤

private def fence4GCVec : Fin 6 → Bool × Bool × Bool × Bool
  | 0 => (false, false, false, false)
  | 1 => (true, false, false, false)
  | 2 => (false, true, false, false)
  | 3 => (false, true, false, true)
  | 4 => (true, true, true, false)
  | 5 => (true, true, true, true)

private lemma fence4_germClosure_cases (s : GermClosure Fence4) :
    ∃ i : Fin 6, s = fence4GCElem i := by
  have hs : s.1 ∈ ({⊥, LowerSet.Iic fence4A, LowerSet.Iic fence4B, LowerSet.Iic fence4C₂,
      LowerSet.Iic fence4C₁, ⊤} : Set (LowerSet Fence4)) := fence4_germClosureSet_eq.1 ▸ s.2
  rcases hs with h | h | h | h | h | h
  · exact ⟨0, Subtype.ext (h.trans val_bot_germClosure.symm)⟩
  · exact ⟨1, Subtype.ext (h.trans (coe_germEmbed fence4A).symm)⟩
  · exact ⟨2, Subtype.ext (h.trans (coe_germEmbed fence4B).symm)⟩
  · exact ⟨3, Subtype.ext (h.trans (coe_germEmbed fence4C₂).symm)⟩
  · exact ⟨4, Subtype.ext (h.trans (coe_germEmbed fence4C₁).symm)⟩
  · exact ⟨5, Subtype.ext (h.trans val_top_germClosure.symm)⟩

private lemma fence4GCElem_le_iff (i j : Fin 6) :
    fence4GCElem i ≤ fence4GCElem j ↔ fence4GCVec i ≤ fence4GCVec j := by
  have hMem : ∀ k : Fin 6,
      ((fence4A ∈ (fence4GCElem k).1 ↔ (fence4GCVec k).1 = true) ∧
       (fence4B ∈ (fence4GCElem k).1 ↔ (fence4GCVec k).2.1 = true) ∧
       (fence4C₁ ∈ (fence4GCElem k).1 ↔ (fence4GCVec k).2.2.1 = true) ∧
       (fence4C₂ ∈ (fence4GCElem k).1 ↔ (fence4GCVec k).2.2.2 = true)) := fun k ↦ by
    fin_cases k
    · simp [fence4GCElem, fence4GCVec, val_bot_germClosure]
    · simp only [fence4GCElem, fence4GCVec, coe_germEmbed, LowerSet.mem_Iic_iff]; decide
    · simp only [fence4GCElem, fence4GCVec, coe_germEmbed, LowerSet.mem_Iic_iff]; decide
    · simp only [fence4GCElem, fence4GCVec, coe_germEmbed, LowerSet.mem_Iic_iff]; decide
    · simp only [fence4GCElem, fence4GCVec, coe_germEmbed, LowerSet.mem_Iic_iff]; decide
    · simp [fence4GCElem, fence4GCVec, val_top_germClosure]
  change (∀ x : Fence4, x ∈ (fence4GCElem i).1 → x ∈ (fence4GCElem j).1) ↔
    fence4GCVec i ≤ fence4GCVec j
  have hAll : (∀ x : Fence4, x ∈ (fence4GCElem i).1 → x ∈ (fence4GCElem j).1) ↔
      (fence4A ∈ (fence4GCElem i).1 → fence4A ∈ (fence4GCElem j).1) ∧
      (fence4B ∈ (fence4GCElem i).1 → fence4B ∈ (fence4GCElem j).1) ∧
      (fence4C₁ ∈ (fence4GCElem i).1 → fence4C₁ ∈ (fence4GCElem j).1) ∧
      (fence4C₂ ∈ (fence4GCElem i).1 → fence4C₂ ∈ (fence4GCElem j).1) :=
    ⟨fun h ↦ ⟨h fence4A, h fence4B, h fence4C₁, h fence4C₂⟩,
      fun ⟨ha, hb, hc1, hc2⟩ x ↦ by
        rcases fence4_cases x with rfl | rfl | rfl | rfl <;> assumption⟩
  rw [hAll, (hMem i).1, (hMem j).1, (hMem i).2.1, (hMem j).2.1,
    (hMem i).2.2.1, (hMem j).2.2.1, (hMem i).2.2.2, (hMem j).2.2.2]
  fin_cases i <;> fin_cases j <;> decide

private lemma fence4GCElem_inj {i j : Fin 6} (h : fence4GCElem i = fence4GCElem j) : i = j := by
  have h1 : fence4GCVec i ≤ fence4GCVec j := (fence4GCElem_le_iff i j).mp h.le
  have h2 : fence4GCVec j ≤ fence4GCVec i := (fence4GCElem_le_iff j i).mp h.ge
  fin_cases i <;> fin_cases j <;> revert h1 h2 <;> decide

/-- Hasse diagram cover characterization of `GermClosure Fence4`: the cover relations `x ⋖ y` in
`G(Fence4)` are precisely the seven edges `⊥ ⋖ gA`, `⊥ ⋖ gB`, `gA ⋖ gC₁`, `gB ⋖ gC₁`, `gB ⋖ gC₂`,
`gC₁ ⋖ ⊤`, and `gC₂ ⋖ ⊤`, where `g_u = germEmbed Fence4 u`. -/
theorem fence4_germClosure_covBy_iff (x y : GermClosure Fence4) :
    x ⋖ y ↔
      (x = ⊥ ∧ y = germEmbed Fence4 fence4A) ∨
      (x = ⊥ ∧ y = germEmbed Fence4 fence4B) ∨
      (x = germEmbed Fence4 fence4A ∧ y = germEmbed Fence4 fence4C₁) ∨
      (x = germEmbed Fence4 fence4B ∧ y = germEmbed Fence4 fence4C₁) ∨
      (x = germEmbed Fence4 fence4B ∧ y = germEmbed Fence4 fence4C₂) ∨
      (x = germEmbed Fence4 fence4C₁ ∧ y = ⊤) ∨
      (x = germEmbed Fence4 fence4C₂ ∧ y = ⊤) := by
  obtain ⟨i, rfl⟩ := fence4_germClosure_cases x
  obtain ⟨j, rfl⟩ := fence4_germClosure_cases y
  have hCov : (fence4GCElem i ⋖ fence4GCElem j) ↔
      (fence4GCVec i < fence4GCVec j ∧
        ∀ k : Fin 6, fence4GCVec i ≤ fence4GCVec k → fence4GCVec k ≤ fence4GCVec j →
          k = i ∨ k = j) := by
    rw [covBy_iff_lt_and_eq_or_eq, lt_iff_le_not_ge, lt_iff_le_not_ge,
      fence4GCElem_le_iff, fence4GCElem_le_iff]
    refine and_congr_right fun _ ↦ ⟨fun h k hik hkj ↦ ?_, fun h c hic hcj ↦ ?_⟩
    · rcases h (fence4GCElem k) ((fence4GCElem_le_iff i k).mpr hik)
        ((fence4GCElem_le_iff k j).mpr hkj) with hEq | hEq
      · exact Or.inl (fence4GCElem_inj hEq)
      · exact Or.inr (fence4GCElem_inj hEq)
    · obtain ⟨k, rfl⟩ := fence4_germClosure_cases c
      rcases h k ((fence4GCElem_le_iff i k).mp hic) ((fence4GCElem_le_iff k j).mp hcj) with
        rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hRHS : ((fence4GCElem i = ⊥ ∧ fence4GCElem j = germEmbed Fence4 fence4A) ∨
      (fence4GCElem i = ⊥ ∧ fence4GCElem j = germEmbed Fence4 fence4B) ∨
      (fence4GCElem i = germEmbed Fence4 fence4A ∧ fence4GCElem j = germEmbed Fence4 fence4C₁) ∨
      (fence4GCElem i = germEmbed Fence4 fence4B ∧ fence4GCElem j = germEmbed Fence4 fence4C₁) ∨
      (fence4GCElem i = germEmbed Fence4 fence4B ∧ fence4GCElem j = germEmbed Fence4 fence4C₂) ∨
      (fence4GCElem i = germEmbed Fence4 fence4C₁ ∧ fence4GCElem j = ⊤) ∨
      (fence4GCElem i = germEmbed Fence4 fence4C₂ ∧ fence4GCElem j = ⊤)) ↔
      ((i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 4) ∨
       (i = 2 ∧ j = 3) ∨ (i = 4 ∧ j = 5) ∨ (i = 3 ∧ j = 5)) := by
    have hEqIff : ∀ a b : Fin 6, (fence4GCElem a = fence4GCElem b) ↔ a = b :=
      fun a b ↦ ⟨fence4GCElem_inj, fun h ↦ h ▸ rfl⟩
    change ((fence4GCElem i = fence4GCElem 0 ∧ fence4GCElem j = fence4GCElem 1) ∨
      (fence4GCElem i = fence4GCElem 0 ∧ fence4GCElem j = fence4GCElem 2) ∨
      (fence4GCElem i = fence4GCElem 1 ∧ fence4GCElem j = fence4GCElem 4) ∨
      (fence4GCElem i = fence4GCElem 2 ∧ fence4GCElem j = fence4GCElem 4) ∨
      (fence4GCElem i = fence4GCElem 2 ∧ fence4GCElem j = fence4GCElem 3) ∨
      (fence4GCElem i = fence4GCElem 4 ∧ fence4GCElem j = fence4GCElem 5) ∨
      (fence4GCElem i = fence4GCElem 3 ∧ fence4GCElem j = fence4GCElem 5)) ↔ _
    simp only [hEqIff]
  rw [hCov, lt_iff_le_not_ge, hRHS]
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit characterization of the join-irreducible elements of `GermClosure Fence4`: they are
precisely the three embedded elements `germEmbed Fence4 fence4A`, `germEmbed Fence4 fence4B`, and
`germEmbed Fence4 fence4C₂`. -/
theorem fence4_germClosure_irr_eq :
    joinIrreducibleSet (GermClosure Fence4) =
      {germEmbed Fence4 fence4A, germEmbed Fence4 fence4B, germEmbed Fence4 fence4C₂} := by
  have hSupIrredIff : ∀ i : Fin 6, SupIrred (fence4GCElem i) ↔ (i = 1 ∨ i = 2 ∨ i = 3) := by
    intro i
    fin_cases i
    · exact ⟨fun h ↦ False.elim (h.not_isMin isMin_bot), fun h ↦ by simp at h⟩
    · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨isMin_iff_eq_bot.not.mpr fun h ↦
        absurd (fence4GCElem_inj (i := 1) (j := 0) h) (by decide), fun x y hxy ↦ ?_⟩⟩
      obtain ⟨kx, rfl⟩ := fence4_germClosure_cases x
      obtain ⟨ky, rfl⟩ := fence4_germClosure_cases y
      have hxLe : fence4GCVec kx ≤ fence4GCVec 1 :=
        (fence4GCElem_le_iff kx 1).mp (hxy ▸ le_sup_left)
      have hk01 : kx = 0 ∨ kx = 1 := by fin_cases kx <;> revert hxLe <;> decide
      rcases hk01 with rfl | rfl
      · change fence4GCElem 0 = fence4GCElem 1 ∨ fence4GCElem ky = fence4GCElem 1
        have hyEq : fence4GCElem ky = fence4GCElem 1 := by
          simpa [fence4GCElem] using hxy
        exact Or.inr hyEq
      · exact Or.inl rfl
    · refine ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ ⟨isMin_iff_eq_bot.not.mpr fun h ↦
        absurd (fence4GCElem_inj (i := 2) (j := 0) h) (by decide), fun x y hxy ↦ ?_⟩⟩
      obtain ⟨kx, rfl⟩ := fence4_germClosure_cases x
      obtain ⟨ky, rfl⟩ := fence4_germClosure_cases y
      have hxLe : fence4GCVec kx ≤ fence4GCVec 2 :=
        (fence4GCElem_le_iff kx 2).mp (hxy ▸ le_sup_left)
      have hk02 : kx = 0 ∨ kx = 2 := by fin_cases kx <;> revert hxLe <;> decide
      rcases hk02 with rfl | rfl
      · have hyEq : fence4GCElem ky = fence4GCElem 2 := by
          simpa [fence4GCElem] using hxy
        exact Or.inr hyEq
      · exact Or.inl rfl
    · refine ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ ⟨isMin_iff_eq_bot.not.mpr fun h ↦
        absurd (fence4GCElem_inj (i := 3) (j := 0) h) (by decide), fun x y hxy ↦ ?_⟩⟩
      obtain ⟨kx, rfl⟩ := fence4_germClosure_cases x
      obtain ⟨ky, rfl⟩ := fence4_germClosure_cases y
      have hxLe : fence4GCVec kx ≤ fence4GCVec 3 :=
        (fence4GCElem_le_iff kx 3).mp (hxy ▸ le_sup_left)
      have hyLe : fence4GCVec ky ≤ fence4GCVec 3 :=
        (fence4GCElem_le_iff ky 3).mp (hxy ▸ le_sup_right)
      have hTot : fence4GCVec kx ≤ fence4GCVec ky ∨ fence4GCVec ky ≤ fence4GCVec kx := by
        fin_cases kx <;> fin_cases ky <;> revert hxLe hyLe <;> decide
      rcases hTot with hxyLe | hyxLe
      · rw [sup_eq_right.mpr ((fence4GCElem_le_iff kx ky).mpr hxyLe)] at hxy
        exact Or.inr hxy
      · rw [sup_eq_left.mpr ((fence4GCElem_le_iff ky kx).mpr hyxLe)] at hxy
        exact Or.inl hxy
    · refine ⟨fun hIrr ↦ False.elim ?_, fun h ↦ by simp at h⟩
      have hSup : fence4GCElem 1 ⊔ fence4GCElem 2 = fence4GCElem 4 := by
        obtain ⟨k, hk⟩ := fence4_germClosure_cases (fence4GCElem 1 ⊔ fence4GCElem 2)
        have h1 : fence4GCVec 1 ≤ fence4GCVec k :=
          (fence4GCElem_le_iff 1 k).mp (hk ▸ le_sup_left)
        have h2 : fence4GCVec 2 ≤ fence4GCVec k :=
          (fence4GCElem_le_iff 2 k).mp (hk ▸ le_sup_right)
        have hle4 : fence4GCVec k ≤ fence4GCVec 4 := (fence4GCElem_le_iff k 4).mp
          (hk ▸ sup_le ((fence4GCElem_le_iff 1 4).mpr (by decide))
            ((fence4GCElem_le_iff 2 4).mpr (by decide)))
        have hk4 : k = 4 := by fin_cases k <;> revert h1 h2 hle4 <;> decide
        exact hk.trans (congrArg fence4GCElem hk4)
      rcases hIrr.2 hSup with hEq | hEq
      · exact absurd (fence4GCElem_inj hEq) (by decide)
      · exact absurd (fence4GCElem_inj hEq) (by decide)
    · refine ⟨fun hIrr ↦ False.elim ?_, fun h ↦ by simp at h⟩
      have hSup : fence4GCElem 3 ⊔ fence4GCElem 4 = fence4GCElem 5 := by
        obtain ⟨k, hk⟩ := fence4_germClosure_cases (fence4GCElem 3 ⊔ fence4GCElem 4)
        have h3 : fence4GCVec 3 ≤ fence4GCVec k :=
          (fence4GCElem_le_iff 3 k).mp (hk ▸ le_sup_left)
        have h4 : fence4GCVec 4 ≤ fence4GCVec k :=
          (fence4GCElem_le_iff 4 k).mp (hk ▸ le_sup_right)
        have hk5 : k = 5 := by fin_cases k <;> revert h3 h4 <;> decide
        exact hk.trans (congrArg fence4GCElem hk5)
      rcases hIrr.2 hSup with hEq | hEq
      · exact absurd (fence4GCElem_inj hEq) (by decide)
      · exact absurd (fence4GCElem_inj hEq) (by decide)
  ext s
  obtain ⟨i, rfl⟩ := fence4_germClosure_cases s
  rw [mem_joinIrreducibleSet_iff, hSupIrredIff i]
  change (i = 1 ∨ i = 2 ∨ i = 3) ↔
    (fence4GCElem i = fence4GCElem 1 ∨ fence4GCElem i = fence4GCElem 2 ∨
      fence4GCElem i = fence4GCElem 3)
  exact ⟨fun h ↦ h.imp (congrArg fence4GCElem) (Or.imp (congrArg fence4GCElem)
      (congrArg fence4GCElem)),
    fun h ↦ h.imp fence4GCElem_inj (Or.imp fence4GCElem_inj fence4GCElem_inj)⟩

/-- The join-irreducible poset `\mathrm{Irr}(G(Fence4))` has cardinality `3`. -/
theorem fence4_germClosure_irr_card :
    Nat.card (joinIrreducibleSet (GermClosure Fence4)) = 3 := by
  have hNodup : [germEmbed Fence4 fence4A, germEmbed Fence4 fence4B,
      germEmbed Fence4 fence4C₂].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, ⟨fun h ↦ absurd ((germEmbed Fence4).injective h) (by decide), by simp⟩⟩
    rintro (h | h) <;> exact absurd ((germEmbed Fence4).injective h) (by decide)
  exact card_subtype_of_nodup_list (joinIrreducibleSet (GermClosure Fence4))
    [germEmbed Fence4 fence4A, germEmbed Fence4 fence4B, germEmbed Fence4 fence4C₂]
    (by rw [fence4_germClosure_irr_eq]; ext x; simp) hNodup

/-- The join-irreducible poset `\mathrm{Irr}(G(Fence4))` is not order-isomorphic to `Fence4`. -/
theorem fence4_germClosure_irr_not_iso :
    IsEmpty (joinIrreducibleSet (GermClosure Fence4) ≃o Fence4) := by
  refine ⟨fun e ↦ ?_⟩
  have hEq : Nat.card (joinIrreducibleSet (GermClosure Fence4)) = Nat.card Fence4 :=
    Nat.card_congr e.toEquiv
  rw [fence4_germClosure_irr_card, fence4_card] at hEq
  omega

end ExampleFence4

section ExamplePartitionUniqueness

/-- Every germ `s` of a finite bounded lattice `T` equals the join in `T` of all elements strictly
below `s`. -/
theorem germ_eq_sup_Iio {T : Type*} [Lattice T] [BoundedOrder T] [Finite T]
    {s : T} (hs : s ∈ germSet T) :
    s = ({t : T | t < s}.toFinite.toFinset).sup id := by
  refine le_antisymm ?_ (Finset.sup_le fun t ht ↦ ?_)
  · exact (mem_germSet_iff.mp hs).isLUB_Iio.2 fun t ht ↦
      Finset.le_sup (f := id) ((Set.Finite.mem_toFinset _).mpr ht)
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ht
    exact ht.le

private lemma germExtensibleBase_univ_eq (T : Type*) [Lattice T] [BoundedOrder T] [Finite T] :
    germExtensibleBase (Set.univ : Set T) = (germSet T)ᶜ := by
  ext x
  rw [mem_germExtensibleBase_iff, Set.mem_compl_iff, mem_germSet_iff]
  let e : (Set.univ : Set T) ≃o T := OrderIso.Set.univ (α := T)
  refine ⟨?_, fun hx ↦ ⟨trivial, fun ⟨hxGerm, _⟩ ↦
    hx ((isGerm_orderIso_iff e (u := (⟨x, trivial⟩ : (Set.univ : Set T)))).mpr hxGerm)⟩⟩
  rintro ⟨_, hNot⟩ hxGerm
  refine hNot ⟨(isGerm_orderIso_iff e (u := (⟨x, trivial⟩ : (Set.univ : Set T)))).mp hxGerm, ?_⟩
  conv_lhs => rw [germ_eq_sup_Iio (mem_germSet_iff.mpr hxGerm)]
  refine le_antisymm (Finset.sup_le fun t ht ↦ ?_) (Finset.sup_le fun u hu ↦ ?_)
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ht
    exact Finset.le_sup (f := Subtype.val) (b := (⟨t, trivial⟩ : (Set.univ : Set T)))
      ((Set.Finite.mem_toFinset _).mpr (Subtype.coe_lt_coe.mp ht))
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hu
    exact Finset.le_sup (f := id) ((Set.Finite.mem_toFinset _).mpr (Subtype.coe_lt_coe.mpr hu))

/-- For any finite bounded lattice `T`, the complement `(germSet T)ᶜ` of its germs is germ
extensible in `T` and has germ closure image `Set.univ`. -/
theorem compl_germSet_isGermExtensible_and_image_univ
    (T : Type*) [Lattice T] [BoundedOrder T] [Finite T] :
    IsGermExtensible (germSet T)ᶜ ∧ germClosureImage (germSet T)ᶜ = Set.univ := by
  obtain ⟨hExt, _, hSub⟩ := germExtensibleBase_spec (Set.univ : Set T)
  rw [germExtensibleBase_univ_eq] at hExt hSub
  exact ⟨hExt, Set.eq_univ_of_univ_subset hSub⟩

/-- In a finite bounded lattice `T`, `(germSet T)ᶜ` is the unique germ extensible subset of `T`
with germ closure image `Set.univ`. -/
theorem compl_germSet_unique_image_univ {T : Type*} [Lattice T] [BoundedOrder T] [Finite T]
    {U : Set T} (hU : IsGermExtensible U) (hImg : germClosureImage U = Set.univ) :
    U = (germSet T)ᶜ :=
  (germExtensibleBase_unique hU (Set.subset_univ U) hImg.ge).trans (germExtensibleBase_univ_eq T)

/-- Order isomorphism `T ≃o GermClosure ↥(germSet T)ᶜ` derived from the power-set interval
partition of `T`. -/
noncomputable def latticeIsoGermClosureCompl_via_partition
    (T : Type*) [Lattice T] [BoundedOrder T] [Finite T] :
    T ≃o GermClosure ↥(germSet T)ᶜ :=
  (OrderIso.Set.univ (α := T)).symm.trans
    ((Set.orderIsoOfEq Set.univ _
      (compl_germSet_isGermExtensible_and_image_univ T).2.symm).trans
      (germClosureImageIso (compl_germSet_isGermExtensible_and_image_univ T).1).symm)

/-- Definitional unfolding of `latticeIsoGermClosureCompl_via_partition`. -/
theorem latticeIsoGermClosureCompl_via_partition_def
    (T : Type*) [Lattice T] [BoundedOrder T] [Finite T] :
    latticeIsoGermClosureCompl_via_partition T =
      (OrderIso.Set.univ (α := T)).symm.trans
        ((Set.orderIsoOfEq Set.univ _
          (compl_germSet_isGermExtensible_and_image_univ T).2.symm).trans
          (germClosureImageIso (compl_germSet_isGermExtensible_and_image_univ T).1).symm) := by
  rfl

/-- Non-`BoundedOrder` bridge: for any finite nonempty lattice `T`, `(germSet T)ᶜ` is germ
extensible in `T` and has germ closure image `Set.univ`. -/
theorem compl_germSet_isGermExtensibleOfNonempty_and_image_univ
    (T : Type*) [Lattice T] [Finite T] [Nonempty T] :
    IsGermExtensibleOfNonempty (germSet T)ᶜ ∧
      germClosureImageOfNonempty (germSet T)ᶜ = Set.univ := by
  let _ : BoundedOrder T := Classical.choice (nonempty_boundedOrder_of_finite_lattice T)
  rw [isGermExtensibleOfNonempty_iff, germClosureImageOfNonempty_eq]
  exact compl_germSet_isGermExtensible_and_image_univ T

/-- Non-`BoundedOrder` bridge: in any finite nonempty lattice `T`, `(germSet T)ᶜ` is the unique
germ extensible subset with germ closure image `Set.univ`. -/
theorem compl_germSet_unique_image_univ_of_nonempty
    {T : Type*} [Lattice T] [Finite T] [Nonempty T] {U : Set T}
    (hU : IsGermExtensibleOfNonempty U) (hImg : germClosureImageOfNonempty U = Set.univ) :
    U = (germSet T)ᶜ := by
  let _ : BoundedOrder T := Classical.choice (nonempty_boundedOrder_of_finite_lattice T)
  rw [isGermExtensibleOfNonempty_iff] at hU
  rw [germClosureImageOfNonempty_eq] at hImg
  exact compl_germSet_unique_image_univ hU hImg

/-- Non-`BoundedOrder` bridge: order isomorphism `T ≃o GermClosure ↥(germSet T)ᶜ` for any finite
nonempty lattice `T` via the interval partition. -/
noncomputable def latticeIsoGermClosureCompl_via_partition_of_nonempty
    (T : Type*) [Lattice T] [Finite T] [Nonempty T] :
    T ≃o GermClosure ↥(germSet T)ᶜ :=
  let _ : BoundedOrder T := Classical.choice (nonempty_boundedOrder_of_finite_lattice T)
  latticeIsoGermClosureCompl_via_partition T

end ExamplePartitionUniqueness

end Papers.arxiv_2012_05171
