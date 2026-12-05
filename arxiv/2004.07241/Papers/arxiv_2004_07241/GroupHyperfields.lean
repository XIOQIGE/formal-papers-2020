module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqi Liu, "Finite Hyperfields of Order
   $n\leq 5$", arXiv:2004.07241 (v1), https://arxiv.org/abs/2004.07241v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_07241.Basic
public import Papers.arxiv_2004_07241.UnderlyingMonoid

import Mathlib.Data.ZMod.Basic

/-!
# Canonical Group-Hyperfield Carrier and Decidable Table Validation

This module develops the general bridge between finite Krasner hyperfields and their `1 ⊞ x`
hyperaddition tables on `WithZero G`:

1. **Canonical `WithZeroGroupHyper G e onePlus` carrier**: equips `WithZero G` with
   multiplication inherited from `G`, negation `-x = e * x` (`e * e = 1`), and hyperaddition
   uniquely determined by `onePlus : G → Set (WithZero G)` (`1 ⊞ g`) via distributivity
   `g₁ ⊞ g₂ = g₁ * (1 ⊞ g₁⁻¹ * g₂)`.
2. **Table validity & `KrasnerHyperfield` instance**: proves `ValidOnePlus e onePlus` yields a
   full `KrasnerHyperfield` instance on `WithZeroGroupHyper G e onePlus`.
3. **Fast list-based `Bool` table validator**: defines `tableOnePlus`, `wzHaddBool`,
   `validTableBool`, and `onePlusToBool`, and proves exact two-way soundness between
   `validTableBool` and `ValidOnePlus`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2004_07241

/-! ### Section 1: `WithZeroGroupHyper G e onePlus` Carrier and Operations -/

/-- Wrapper equipping `WithZero G` with a Krasner hyperfield multiplication inherited from `G`,
negation `-x = e * x`, and hyperaddition generated from `1 ⊞ g = onePlus g` via distributivity.
-/
@[ext] structure WithZeroGroupHyper (G : Type*) (e : G) (onePlus : G → Set (WithZero G)) where
  /-- Underlying value in `WithZero G`. -/
  val : WithZero G

namespace WithZeroGroupHyper

section EquivAndOps
variable {G : Type*} {e : G} {onePlus : G → Set (WithZero G)}

/-- Canonical bijection `WithZeroGroupHyper G e onePlus ≃ WithZero G`. -/
def equiv : WithZeroGroupHyper G e onePlus ≃ WithZero G :=
  ⟨WithZeroGroupHyper.val, WithZeroGroupHyper.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `WithZeroGroupHyper.equiv`. -/
@[simp, grind =] theorem equiv_apply (x : WithZeroGroupHyper G e onePlus) :
    equiv x = x.val := by rfl

/-- Inverse evaluation of `WithZeroGroupHyper.equiv`. -/
@[simp, grind =] theorem equiv_symm_apply (a : WithZero G) :
    (equiv (G := G) (e := e) (onePlus := onePlus)).symm a = ⟨a⟩ := by rfl

/-- Canonical bijection `WithZeroGroupHyper G e onePlus ≃ Option G`. -/
def equivOption : WithZeroGroupHyper G e onePlus ≃ Option G where
  toFun x := WithZero.recZeroCoe none some x.val
  invFun o := ⟨Option.elim o 0 WithZero.coe⟩
  left_inv x := by cases x with | mk v => induction v using WithZero.recZeroCoe <;> rfl
  right_inv o := by cases o <;> rfl

/-- `WithZeroGroupHyper G e onePlus` inherits `Fintype` from `Option G`. -/
instance instFintype [Fintype G] : Fintype (WithZeroGroupHyper G e onePlus) :=
  Fintype.ofEquiv (Option G) equivOption.symm

/-- Cardinality of `WithZeroGroupHyper G e onePlus` is `Fintype.card G + 1`. -/
@[simp] theorem Fintype.card_eq_succ [Fintype G] :
    Fintype.card (WithZeroGroupHyper G e onePlus) = Fintype.card G + 1 :=
  (Fintype.card_congr equivOption).trans Fintype.card_option

/-- Zero element of `WithZeroGroupHyper G e onePlus`. -/
instance instZero : Zero (WithZeroGroupHyper G e onePlus) := ⟨⟨0⟩⟩
/-- Multiplicative identity of `WithZeroGroupHyper G e onePlus`. -/
instance instOne [One G] : One (WithZeroGroupHyper G e onePlus) := ⟨⟨1⟩⟩
/-- Hyperinverse negation `-x = e * x` on nonzero elements and `-0 = 0`. -/
instance instNeg [Mul G] : Neg (WithZeroGroupHyper G e onePlus) :=
  ⟨fun x ↦ ⟨(e : WithZero G) * x.val⟩⟩
/-- Multiplicative inversion on `WithZeroGroupHyper G e onePlus`. -/
instance instInv [Inv G] : Inv (WithZeroGroupHyper G e onePlus) := ⟨fun x ↦ ⟨x.val⁻¹⟩⟩
/-- Division on `WithZeroGroupHyper G e onePlus`. -/
instance instDiv [Div G] : Div (WithZeroGroupHyper G e onePlus) := ⟨fun x y ↦ ⟨x.val / y.val⟩⟩
/-- Multiplication on `WithZeroGroupHyper G e onePlus`. -/
instance instMul [Mul G] : Mul (WithZeroGroupHyper G e onePlus) := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩

/-- `WithZeroGroupHyper G e onePlus` is nontrivial whenever `One G` holds. -/
instance instNontrivial [One G] : Nontrivial (WithZeroGroupHyper G e onePlus) :=
  ⟨⟨0, 1, fun h ↦ WithZero.zero_ne_coe (congrArg WithZeroGroupHyper.val h)⟩⟩

/-- Underlying value of `0`. -/
@[simp, grind =] theorem val_zero :
    (0 : WithZeroGroupHyper G e onePlus).val = 0 := by rfl
/-- Underlying value of `1`. -/
@[simp, grind =] theorem val_one [One G] :
    (1 : WithZeroGroupHyper G e onePlus).val = 1 := by rfl
/-- Underlying value of `-x`. -/
@[simp, grind =] theorem val_neg [Mul G] (x : WithZeroGroupHyper G e onePlus) :
    (-x).val = (e : WithZero G) * x.val := by rfl
/-- Underlying value of `x⁻¹`. -/
@[simp, grind =] theorem val_inv [Inv G] (x : WithZeroGroupHyper G e onePlus) :
    x⁻¹.val = x.val⁻¹ := by rfl
/-- Underlying value of `x / y`. -/
@[simp, grind =] theorem val_div [Div G] (x y : WithZeroGroupHyper G e onePlus) :
    (x / y).val = x.val / y.val := by rfl
/-- Underlying value of `x * y`. -/
@[simp, grind =] theorem val_mul [Mul G] (x y : WithZeroGroupHyper G e onePlus) :
    (x * y).val = x.val * y.val := by rfl

/-- Wrapping `0 : WithZero G` yields `0`. -/
@[simp, grind =] theorem mk_zero : (⟨0⟩ : WithZeroGroupHyper G e onePlus) = 0 := by rfl
/-- Wrapping `1 : WithZero G` yields `1`. -/
@[simp, grind =] theorem mk_one [One G] : (⟨1⟩ : WithZeroGroupHyper G e onePlus) = 1 := by rfl
/-- Wrapping `a⁻¹` yields `⟨a⟩⁻¹`. -/
@[simp, grind =] theorem mk_inv [Inv G] (a : WithZero G) :
    (⟨a⁻¹⟩ : WithZeroGroupHyper G e onePlus) = ⟨a⟩⁻¹ := by rfl
/-- Wrapping `a / b` yields `⟨a⟩ / ⟨b⟩`. -/
@[simp, grind =] theorem mk_div [Div G] (a b : WithZero G) :
    (⟨a / b⟩ : WithZeroGroupHyper G e onePlus) = ⟨a⟩ / ⟨b⟩ := by rfl
/-- Wrapping `a * b` yields `⟨a⟩ * ⟨b⟩`. -/
@[simp, grind =] theorem mk_mul [Mul G] (a b : WithZero G) :
    (⟨a * b⟩ : WithZeroGroupHyper G e onePlus) = ⟨a⟩ * ⟨b⟩ := by rfl

/-- Negation of `0` is `0`. -/
@[simp, grind =] theorem neg_zero [Mul G] :
    -(0 : WithZeroGroupHyper G e onePlus) = 0 := by ext; simp
/-- Negation of a nonzero element `⟨(g : WithZero G)⟩` is `⟨((e * g : G) : WithZero G)⟩`. -/
@[simp, grind =] theorem neg_coe [Mul G] (g : G) :
    -(⟨(g : WithZero G)⟩ : WithZeroGroupHyper G e onePlus) = ⟨((e * g : G) : WithZero G)⟩ := by
  ext; simp [WithZero.coe_mul]

/-- When `e * e = 1`, negation is involutive. -/
theorem neg_neg_of_mul_self [Monoid G] (he : e * e = 1)
    (x : WithZeroGroupHyper G e onePlus) : -(-x) = x := by
  ext; simp only [val_neg, ← mul_assoc, ← WithZero.coe_mul, he, WithZero.coe_one, one_mul]

/-- `CommGroupWithZero` instance on `WithZeroGroupHyper G e onePlus` inherited from `WithZero G`.
-/
instance instCommGroupWithZero [CommGroup G] :
    CommGroupWithZero (WithZeroGroupHyper G e onePlus) where
  mul_assoc a b c := WithZeroGroupHyper.ext (mul_assoc a.val b.val c.val)
  one_mul a := WithZeroGroupHyper.ext (one_mul a.val)
  mul_one a := WithZeroGroupHyper.ext (mul_one a.val)
  npow n a := ⟨a.val ^ n⟩
  npow_zero a := WithZeroGroupHyper.ext (pow_zero a.val)
  npow_succ n a := WithZeroGroupHyper.ext (pow_succ a.val n)
  mul_comm a b := WithZeroGroupHyper.ext (mul_comm a.val b.val)
  zero_mul a := WithZeroGroupHyper.ext (zero_mul a.val)
  mul_zero a := WithZeroGroupHyper.ext (mul_zero a.val)
  div_eq_mul_inv a b := WithZeroGroupHyper.ext (div_eq_mul_inv a.val b.val)
  zpow n a := ⟨a.val ^ n⟩
  zpow_zero' a := WithZeroGroupHyper.ext (DivInvMonoid.zpow_zero' a.val)
  zpow_succ' n a := WithZeroGroupHyper.ext (DivInvMonoid.zpow_succ' n a.val)
  zpow_neg' n a := WithZeroGroupHyper.ext (DivInvMonoid.zpow_neg' n a.val)
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg WithZeroGroupHyper.val h)⟩
  inv_zero := WithZeroGroupHyper.ext inv_zero
  mul_inv_cancel _ ha :=
    WithZeroGroupHyper.ext (mul_inv_cancel₀ (fun h ↦ ha (WithZeroGroupHyper.ext h)))

end EquivAndOps

section HyperAddDef

/-- Hyperaddition on `WithZero G` induced by `onePlus : G → Set (WithZero G)` (`1 ⊞ g`):
`0 ⊞ y = {y}`, `x ⊞ 0 = {x}`, and `(g₁ : WithZero G) ⊞ (g₂ : WithZero G)` is the translate
of `onePlus (g₁⁻¹ * g₂)` by `g₁`. -/
def wzHadd {G : Type*} [Group G] (onePlus : G → Set (WithZero G))
    (x y : WithZero G) : Set (WithZero G) :=
  WithZero.recZeroCoe {y} (fun g₁ ↦
    WithZero.recZeroCoe {x} (fun g₂ ↦
      {z | ((g₁ : WithZero G)⁻¹ * z) ∈ onePlus (g₁⁻¹ * g₂)}) y) x

/-- Definitional unfolding of `wzHadd`. -/
lemma wzHadd_def {G : Type*} [Group G] (onePlus : G → Set (WithZero G)) (x y : WithZero G) :
    wzHadd onePlus x y =
      WithZero.recZeroCoe {y} (fun g₁ ↦
        WithZero.recZeroCoe {x} (fun g₂ ↦
          {z | ((g₁ : WithZero G)⁻¹ * z) ∈ onePlus (g₁⁻¹ * g₂)}) y) x := by rfl

/-- Left zero identity for `wzHadd`. -/
@[simp, grind =] theorem wzHadd_zero_left {G : Type*} [Group G]
    (onePlus : G → Set (WithZero G)) (y : WithZero G) : wzHadd onePlus 0 y = {y} := by rfl

/-- Right zero identity for `wzHadd`. -/
@[simp, grind =] theorem wzHadd_zero_right {G : Type*} [Group G]
    (onePlus : G → Set (WithZero G)) (x : WithZero G) : wzHadd onePlus x 0 = {x} := by
  induction x using WithZero.recZeroCoe <;> rfl

/-- Evaluation of `wzHadd` on nonzero elements. -/
@[simp, grind =] theorem mem_wzHadd_coe {G : Type*} [Group G]
    (onePlus : G → Set (WithZero G)) (g₁ g₂ : G) (z : WithZero G) :
    z ∈ wzHadd onePlus (g₁ : WithZero G) (g₂ : WithZero G) ↔
      ((g₁ : WithZero G)⁻¹ * z) ∈ onePlus (g₁⁻¹ * g₂) := by rfl

/-- Evaluation of `wzHadd` at `1` and `(g : WithZero G)`. -/
@[simp, grind =] theorem wzHadd_one_coe {G : Type*} [Group G]
    (onePlus : G → Set (WithZero G)) (g : G) :
    wzHadd onePlus 1 (g : WithZero G) = onePlus g := by
  ext z
  change (1⁻¹ : WithZero G) * z ∈ onePlus (1⁻¹ * g) ↔ z ∈ onePlus g
  simp

/-- Scaling `wzHadd` on the left by any `g : G`. -/
theorem image_coe_mul_wzHadd {G : Type*} [CommGroup G] (onePlus : G → Set (WithZero G))
    (g : G) (x y : WithZero G) :
    ((g : WithZero G) * ·) '' wzHadd onePlus x y =
      wzHadd onePlus ((g : WithZero G) * x) ((g : WithZero G) * y) := by
  induction x using WithZero.recZeroCoe with
  | zero => simp
  | coe g₁ =>
    induction y using WithZero.recZeroCoe with
    | zero => simp
    | coe g₂ =>
      ext z
      rw [← WithZero.coe_mul, ← WithZero.coe_mul]
      simp only [Set.mem_image, mem_wzHadd_coe]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have h1 : (↑(g * g₁) : WithZero G)⁻¹ * ((g : WithZero G) * u) =
            (g₁ : WithZero G)⁻¹ * u := by
          rw [WithZero.coe_mul, mul_inv, mul_comm (g : WithZero G)⁻¹ (g₁ : WithZero G)⁻¹,
            mul_assoc, ← mul_assoc (g : WithZero G)⁻¹ (g : WithZero G) u,
            inv_mul_cancel₀ WithZero.coe_ne_zero, one_mul]
        have h2 : (g * g₁)⁻¹ * (g * g₂) = g₁⁻¹ * g₂ := by group
        rwa [h1, h2]
      · intro hz
        refine ⟨(g : WithZero G)⁻¹ * z, ?_, by
          rw [← mul_assoc, mul_inv_cancel₀ WithZero.coe_ne_zero, one_mul]⟩
        have h1 : (g₁ : WithZero G)⁻¹ * ((g : WithZero G)⁻¹ * z) =
            (↑(g * g₁) : WithZero G)⁻¹ * z := by
          rw [WithZero.coe_mul, mul_inv, mul_comm (g : WithZero G)⁻¹ (g₁ : WithZero G)⁻¹,
            mul_assoc]
        have h2 : g₁⁻¹ * g₂ = (g * g₁)⁻¹ * (g * g₂) := by group
        rwa [h1, h2]

/-- Hyperaddition instance on `WithZeroGroupHyper G e onePlus`. -/
instance instHyperAdd {G : Type*} [Group G] {e : G} {onePlus : G → Set (WithZero G)} :
    HyperAdd (WithZeroGroupHyper G e onePlus) where
  hadd x y := {z | z.val ∈ wzHadd onePlus x.val y.val}

/-- Definitional unfolding of `HyperAdd.hadd` on `WithZeroGroupHyper G e onePlus`. -/
lemma hadd_def {G : Type*} [Group G] {e : G} {onePlus : G → Set (WithZero G)}
    (x y : WithZeroGroupHyper G e onePlus) :
    HyperAdd.hadd x y = {z | z.val ∈ wzHadd onePlus x.val y.val} := by rfl

/-- Membership characterization for `HyperAdd.hadd` on `WithZeroGroupHyper G e onePlus`. -/
@[simp, grind =] theorem mem_hadd_iff {G : Type*} [Group G] {e : G}
    {onePlus : G → Set (WithZero G)} {x y z : WithZeroGroupHyper G e onePlus} :
    z ∈ HyperAdd.hadd x y ↔ z.val ∈ wzHadd onePlus x.val y.val := by rfl

/-- Evaluation of `1 ⊞ ⟨(g : WithZero G)⟩` inside `WithZeroGroupHyper G e onePlus`. -/
@[grind =] theorem mem_hadd_one_coe {G : Type*} [Group G] {e : G}
    {onePlus : G → Set (WithZero G)} (g : G) (z : WithZeroGroupHyper G e onePlus) :
    z ∈ HyperAdd.hadd (1 : WithZeroGroupHyper G e onePlus) ⟨(g : WithZero G)⟩ ↔
      z.val ∈ onePlus g := by
  simp [wzHadd_one_coe]

end HyperAddDef

end WithZeroGroupHyper

/-! ### Section 2: `ValidOnePlus` and `KrasnerHyperfield` Instance -/

/-- Exact necessary and sufficient conditions on `onePlus : G → Set (WithZero G)` (`1 ⊞ g`)
for `WithZeroGroupHyper G e onePlus` (with `e * e = 1`) to form a `KrasnerHyperfield`. -/
structure ValidOnePlus {G : Type*} [CommGroup G] (e : G)
    (onePlus : G → Set (WithZero G)) : Prop where
  /-- Zero belongs to `1 ⊞ g` iff `g = e` (`-1`). -/
  zero_mem_iff : ∀ g : G, (0 : WithZero G) ∈ onePlus g ↔ g = e
  /-- Every hypersum `1 ⊞ g` is nonempty. -/
  nonempty : ∀ g : G, (onePlus g).Nonempty
  /-- Commutativity symmetry on `1 ⊞ x`. -/
  comm : ∀ x y : G, (y : WithZero G) ∈ onePlus x →
    ((x⁻¹ * y : G) : WithZero G) ∈ onePlus x⁻¹
  /-- Reversibility symmetry on `1 ⊞ x`. -/
  rev : ∀ x y : G, (y : WithZero G) ∈ onePlus x →
    ((y⁻¹ : G) : WithZero G) ∈ onePlus (e * x * y⁻¹)
  /-- Associativity `((1 ⊞ x) ⊞ y) = (1 ⊞ (x ⊞ y))` on nonzero elements `x, y : G`. -/
  assoc_one : ∀ x y : G,
    Hyperop.hopRight (WithZeroGroupHyper.wzHadd onePlus) (onePlus x) (y : WithZero G) =
      Hyperop.hopLeft (WithZeroGroupHyper.wzHadd onePlus) (1 : WithZero G)
        (WithZeroGroupHyper.wzHadd onePlus x y)

namespace WithZeroGroupHyper

section KrasnerInstance
variable {G : Type*} [CommGroup G] {e : G} {onePlus : G → Set (WithZero G)}

private theorem wzHadd_nonempty (hv : ValidOnePlus e onePlus) (x y : WithZero G) :
    (wzHadd onePlus x y).Nonempty := by
  induction x using WithZero.recZeroCoe with
  | zero => exact ⟨y, by simp⟩
  | coe g₁ =>
    induction y using WithZero.recZeroCoe with
    | zero => exact ⟨g₁, by simp⟩
    | coe g₂ =>
      obtain ⟨w, hw⟩ := hv.nonempty (g₁⁻¹ * g₂)
      refine ⟨(g₁ : WithZero G) * w, ?_⟩
      rw [mem_wzHadd_coe, ← mul_assoc, inv_mul_cancel₀ WithZero.coe_ne_zero, one_mul]
      exact hw

private theorem wzHadd_comm (he : e * e = 1) (hv : ValidOnePlus e onePlus)
    (x y : WithZero G) : wzHadd onePlus x y = wzHadd onePlus y x := by
  have he_inv : e⁻¹ = e := inv_eq_of_mul_eq_one_right he
  have hsub : ∀ a b : WithZero G, wzHadd onePlus a b ⊆ wzHadd onePlus b a := by
    intro a b z hz
    induction a using WithZero.recZeroCoe with
    | zero => rw [wzHadd_zero_left] at hz; rw [wzHadd_zero_right]; exact hz
    | coe g₁ =>
      induction b using WithZero.recZeroCoe with
      | zero => rw [wzHadd_zero_right] at hz; rw [wzHadd_zero_left]; exact hz
      | coe g₂ =>
        rw [mem_wzHadd_coe] at hz ⊢
        induction z using WithZero.recZeroCoe with
        | zero =>
          rw [mul_zero] at hz ⊢
          have h1 : g₁⁻¹ * g₂ = e := (hv.zero_mem_iff _).mp hz
          have h2 : g₂⁻¹ * g₁ = e := by
            calc g₂⁻¹ * g₁ = (g₁⁻¹ * g₂)⁻¹ := by group
              _ = e⁻¹ := by rw [h1]
              _ = e := he_inv
          exact (hv.zero_mem_iff _).mpr h2
        | coe w =>
          rw [← WithZero.coe_inv, ← WithZero.coe_mul] at hz ⊢
          have hc := hv.comm (g₁⁻¹ * g₂) (g₁⁻¹ * w) hz
          have hg₁ : (g₁⁻¹ * g₂)⁻¹ = g₂⁻¹ * g₁ := by group
          rw [hg₁] at hc
          rwa [show g₂⁻¹ * g₁ * (g₁⁻¹ * w) = g₂⁻¹ * w by group] at hc
  exact Set.Subset.antisymm (hsub x y) (hsub y x)

private theorem wzHadd_assoc (hv : ValidOnePlus e onePlus) (a b c : WithZero G) :
    Hyperop.hopRight (wzHadd onePlus) (wzHadd onePlus a b) c =
      Hyperop.hopLeft (wzHadd onePlus) a (wzHadd onePlus b c) := by
  induction a using WithZero.recZeroCoe with
  | zero =>
    rw [wzHadd_zero_left, Hyperop.hopRight_singleton]
    ext z; simp [Hyperop.mem_hopLeft_iff]
  | coe g₁ =>
    induction b using WithZero.recZeroCoe with
    | zero =>
      rw [wzHadd_zero_right, wzHadd_zero_left, Hyperop.hopRight_singleton,
        Hyperop.hopLeft_singleton]
    | coe g₂ =>
      induction c using WithZero.recZeroCoe with
      | zero =>
        rw [wzHadd_zero_right, Hyperop.hopLeft_singleton]
        ext z; simp [Hyperop.mem_hopRight_iff]
      | coe g₃ =>
        have h1 : wzHadd onePlus (g₁ : WithZero G) (g₂ : WithZero G) =
            ((g₁ : WithZero G) * ·) '' onePlus (g₁⁻¹ * g₂) := by
          rw [← wzHadd_one_coe onePlus (g₁⁻¹ * g₂), image_coe_mul_wzHadd, mul_one,
            ← WithZero.coe_mul, mul_inv_cancel_left]
        have h2 : wzHadd onePlus (g₂ : WithZero G) (g₃ : WithZero G) =
            ((g₁ : WithZero G) * ·) ''
              wzHadd onePlus ((g₁⁻¹ * g₂ : G) : WithZero G) ((g₁⁻¹ * g₃ : G) : WithZero G) := by
          rw [image_coe_mul_wzHadd, ← WithZero.coe_mul, ← WithZero.coe_mul,
            mul_inv_cancel_left, mul_inv_cancel_left]
        have h3 : Hyperop.hopRight (wzHadd onePlus)
              (((g₁ : WithZero G) * ·) '' onePlus (g₁⁻¹ * g₂))
              ((g₁ : WithZero G) * ((g₁⁻¹ * g₃ : G) : WithZero G)) =
            ((g₁ : WithZero G) * ·) ''
              Hyperop.hopRight (wzHadd onePlus) (onePlus (g₁⁻¹ * g₂))
                ((g₁⁻¹ * g₃ : G) : WithZero G) := by
          ext w; simp only [Hyperop.mem_hopRight_iff, Set.mem_image]
          constructor
          · rintro ⟨_, ⟨u, hu, rfl⟩, hwu⟩
            have hw' : (g₁ : WithZero G)⁻¹ * w ∈
                wzHadd onePlus u ((g₁⁻¹ * g₃ : G) : WithZero G) := by
              rw [← image_coe_mul_wzHadd] at hwu
              rcases hwu with ⟨v, hv, hvw⟩
              have hv_eq : v = (g₁ : WithZero G)⁻¹ * w := by
                rw [← hvw, ← mul_assoc, inv_mul_cancel₀ WithZero.coe_ne_zero, one_mul]
              exact hv_eq ▸ hv
            exact ⟨(g₁ : WithZero G)⁻¹ * w, ⟨u, hu, hw'⟩, by
              rw [← mul_assoc, mul_inv_cancel₀ WithZero.coe_ne_zero, one_mul]⟩
          · rintro ⟨v, ⟨u, hu, hvu⟩, rfl⟩
            refine ⟨(g₁ : WithZero G) * u, ⟨u, hu, rfl⟩, ?_⟩
            rw [← image_coe_mul_wzHadd]; exact ⟨v, hvu, rfl⟩
        have h4 : Hyperop.hopLeft (wzHadd onePlus) (g₁ : WithZero G)
              (((g₁ : WithZero G) * ·) ''
                wzHadd onePlus ((g₁⁻¹ * g₂ : G) : WithZero G) ((g₁⁻¹ * g₃ : G) : WithZero G)) =
            ((g₁ : WithZero G) * ·) ''
              Hyperop.hopLeft (wzHadd onePlus) 1
                (wzHadd onePlus ((g₁⁻¹ * g₂ : G) : WithZero G) ((g₁⁻¹ * g₃ : G) : WithZero G)) := by
          ext w; simp only [Hyperop.mem_hopLeft_iff, Set.mem_image]
          constructor
          · rintro ⟨_, ⟨v, hv, rfl⟩, hvw⟩
            have hvw' : w ∈ ((g₁ : WithZero G) * ·) ''
                wzHadd onePlus 1 v := by
              rwa [image_coe_mul_wzHadd, mul_one]
            rcases hvw' with ⟨t, ht, htw⟩
            refine ⟨t, ⟨v, hv, ht⟩, htw⟩
          · rintro ⟨t, ⟨v, hv, htv⟩, rfl⟩
            refine ⟨(g₁ : WithZero G) * v, ⟨v, hv, rfl⟩, ?_⟩
            have hw' : (g₁ : WithZero G) * t ∈
                ((g₁ : WithZero G) * ·) '' wzHadd onePlus 1 v := ⟨t, htv, rfl⟩
            rwa [image_coe_mul_wzHadd, mul_one] at hw'
        have hmul_g₃ : (g₁ : WithZero G) * ((g₁⁻¹ * g₃ : G) : WithZero G) = g₃ := by
          rw [← WithZero.coe_mul, mul_inv_cancel_left]
        rw [h1, h2, ← hmul_g₃, h3, h4, hv.assoc_one (g₁⁻¹ * g₂) (g₁⁻¹ * g₃)]

private theorem wzHadd_rev_left (he : e * e = 1) (hv : ValidOnePlus e onePlus)
    {x y z : WithZero G} (hz : z ∈ wzHadd onePlus x y) :
    x ∈ wzHadd onePlus z ((e : WithZero G) * y) := by
  induction x using WithZero.recZeroCoe with
  | zero =>
    rw [wzHadd_zero_left, Set.mem_singleton_iff] at hz
    subst hz
    induction z using WithZero.recZeroCoe with
    | zero => rw [mul_zero, wzHadd_zero_left]; rfl
    | coe g₂ =>
      rw [← WithZero.coe_mul, mem_wzHadd_coe, mul_zero]
      exact (hv.zero_mem_iff _).mpr (by rw [mul_left_comm, inv_mul_cancel, mul_one])
  | coe g₁ =>
    induction y using WithZero.recZeroCoe with
    | zero =>
      rw [wzHadd_zero_right, Set.mem_singleton_iff] at hz
      rw [hz, mul_zero, wzHadd_zero_right]; rfl
    | coe g₂ =>
      rw [mem_wzHadd_coe] at hz
      induction z using WithZero.recZeroCoe with
      | zero =>
        rw [mul_zero] at hz
        have h12 : g₁⁻¹ * g₂ = e := (hv.zero_mem_iff _).mp hz
        have heq : e * g₂ = g₁ := by
          calc e * g₂ = e * (g₁ * (g₁⁻¹ * g₂)) := by rw [mul_inv_cancel_left]
            _ = e * (g₁ * e) := by rw [h12]
            _ = (e * e) * g₁ := by ac_rfl
            _ = g₁ := by rw [he, one_mul]
        rw [← WithZero.coe_mul, heq, wzHadd_zero_left]; rfl
      | coe g₃ =>
        rw [← WithZero.coe_inv, ← WithZero.coe_mul] at hz
        rw [← WithZero.coe_mul, mem_wzHadd_coe, ← WithZero.coe_inv, ← WithZero.coe_mul]
        have hr := hv.rev (g₁⁻¹ * g₂) (g₁⁻¹ * g₃) hz
        have h1 : (g₁⁻¹ * g₃)⁻¹ = g₃⁻¹ * g₁ := by group
        have h2 : e * (g₁⁻¹ * g₂) * (g₁⁻¹ * g₃)⁻¹ = g₃⁻¹ * (e * g₂) := by
          calc e * (g₁⁻¹ * g₂) * (g₁⁻¹ * g₃)⁻¹
              = e * (g₁⁻¹ * g₂) * (g₃⁻¹ * g₁) := by rw [h1]
            _ = (e * g₂ * g₃⁻¹) * (g₁⁻¹ * g₁) := by ac_rfl
            _ = g₃⁻¹ * (e * g₂) := by rw [inv_mul_cancel, mul_one]; ac_rfl
        rwa [← h1, ← h2]

/-- Constructs a `KrasnerHyperfield` on `WithZeroGroupHyper G e onePlus` from `he : e * e = 1`
and `hv : ValidOnePlus e onePlus`. -/
@[expose, instance_reducible]
def krasnerHyperfield (he : e * e = 1) (hv : ValidOnePlus e onePlus) :
    KrasnerHyperfield (WithZeroGroupHyper G e onePlus) where
  hadd_nonempty x y := by
    obtain ⟨w, hw⟩ := wzHadd_nonempty hv x.val y.val
    exact ⟨⟨w⟩, hw⟩
  hadd_assoc a b c := by
    ext w
    simp only [mem_haddRight_iff, mem_haddLeft_iff, mem_hadd_iff]
    have hL : (∃ u : WithZeroGroupHyper G e onePlus,
          u.val ∈ wzHadd onePlus a.val b.val ∧ w.val ∈ wzHadd onePlus u.val c.val) ↔
        w.val ∈ Hyperop.hopRight (wzHadd onePlus) (wzHadd onePlus a.val b.val) c.val := by
      rw [Hyperop.mem_hopRight_iff]
      exact ⟨fun ⟨u, hu, hw⟩ ↦ ⟨u.val, hu, hw⟩, fun ⟨u, hu, hw⟩ ↦ ⟨⟨u⟩, hu, hw⟩⟩
    have hR : (∃ v : WithZeroGroupHyper G e onePlus,
          v.val ∈ wzHadd onePlus b.val c.val ∧ w.val ∈ wzHadd onePlus a.val v.val) ↔
        w.val ∈ Hyperop.hopLeft (wzHadd onePlus) a.val (wzHadd onePlus b.val c.val) := by
      rw [Hyperop.mem_hopLeft_iff]
      exact ⟨fun ⟨v, hv', hw⟩ ↦ ⟨v.val, hv', hw⟩, fun ⟨v, hv', hw⟩ ↦ ⟨⟨v⟩, hv', hw⟩⟩
    rw [hL, hR, wzHadd_assoc hv]
  zero_hadd x := by ext z; simp [WithZeroGroupHyper.ext_iff]
  hadd_zero x := by ext z; simp [WithZeroGroupHyper.ext_iff]
  mem_hadd_rev {x y z} hz := by
    simp only [mem_hadd_iff] at hz ⊢
    refine ⟨wzHadd_rev_left he hv hz, ?_⟩
    rw [wzHadd_comm he hv] at hz ⊢
    exact wzHadd_rev_left he hv hz
  hadd_comm x y := by ext z; simp only [mem_hadd_iff]; rw [wzHadd_comm he hv]
  mul_hadd x y z := by
    induction hx : x.val using WithZero.recZeroCoe with
    | zero =>
      have hx0 : x = 0 := WithZeroGroupHyper.ext hx
      subst hx0
      ext w
      simp only [Set.mem_image, mem_hadd_iff, val_zero, zero_mul, wzHadd_zero_left,
        Set.mem_singleton_iff]
      refine ⟨fun ⟨u, _, hwu⟩ ↦ by subst hwu; rfl, fun hw ↦ ?_⟩
      obtain ⟨u, hu⟩ := wzHadd_nonempty hv y.val z.val
      exact ⟨⟨u⟩, hu, WithZeroGroupHyper.ext hw.symm⟩
    | coe g =>
      ext w
      simp only [Set.mem_image, mem_hadd_iff, val_mul, hx]
      have himg : w.val ∈ ((g : WithZero G) * ·) '' wzHadd onePlus y.val z.val ↔
          w.val ∈ wzHadd onePlus ((g : WithZero G) * y.val) ((g : WithZero G) * z.val) := by
        rw [image_coe_mul_wzHadd]
      rw [← himg]
      exact ⟨fun ⟨u, hu, hwu⟩ ↦ ⟨u.val, hu, by rw [← hwu, val_mul, hx]⟩,
        fun ⟨u, hu, hwu⟩ ↦ ⟨⟨u⟩, hu, WithZeroGroupHyper.ext (by simp [hx, hwu])⟩⟩
  hadd_mul x y z := by
    ext w
    have hcomm : (· * z) = (z * ·) := funext fun u ↦ mul_comm u z
    rw [hcomm, mul_comm x z, mul_comm y z]
    induction hz : z.val using WithZero.recZeroCoe with
    | zero =>
      have hz0 : z = 0 := WithZeroGroupHyper.ext hz
      subst hz0
      simp only [Set.mem_image, mem_hadd_iff, val_zero, zero_mul, wzHadd_zero_left,
        Set.mem_singleton_iff]
      refine ⟨fun ⟨u, _, hwu⟩ ↦ by subst hwu; rfl, fun hw ↦ ?_⟩
      obtain ⟨u, hu⟩ := wzHadd_nonempty hv x.val y.val
      exact ⟨⟨u⟩, hu, WithZeroGroupHyper.ext hw.symm⟩
    | coe g =>
      simp only [Set.mem_image, mem_hadd_iff, val_mul, hz]
      have himg : w.val ∈ ((g : WithZero G) * ·) '' wzHadd onePlus x.val y.val ↔
          w.val ∈ wzHadd onePlus ((g : WithZero G) * x.val) ((g : WithZero G) * y.val) := by
        rw [image_coe_mul_wzHadd]
      rw [← himg]
      exact ⟨fun ⟨u, hu, hwu⟩ ↦ ⟨u.val, hu, by rw [← hwu, val_mul, hz]⟩,
        fun ⟨u, hu, hwu⟩ ↦ ⟨⟨u⟩, hu, WithZeroGroupHyper.ext (by simp [hz, hwu])⟩⟩

end KrasnerInstance

end WithZeroGroupHyper

/-! ### Section 3: Fast List-Based `Bool` Table Validation -/

section BoolTables

/-- Convert a boolean table `t : G → WithZero G → Bool` to `G → Set (WithZero G)`. -/
def tableOnePlus {G : Type*} (t : G → WithZero G → Bool) : G → Set (WithZero G) :=
  fun g ↦ {z | t g z = true}

/-- Definitional unfolding of `tableOnePlus`. -/
lemma tableOnePlus_def {G : Type*} (t : G → WithZero G → Bool) (g : G) :
    tableOnePlus t g = {z | t g z = true} := by rfl

/-- Membership characterization for `tableOnePlus`. -/
@[simp, grind =] theorem mem_tableOnePlus {G : Type*} (t : G → WithZero G → Bool)
    (g : G) (z : WithZero G) : z ∈ tableOnePlus t g ↔ t g z = true := by rfl

/-- Decidable `Bool`-valued version of `wzHadd` for `t : G → WithZero G → Bool`. -/
@[expose] def wzHaddBool {G : Type*} [Group G] [DecidableEq G] (t : G → WithZero G → Bool)
    (x y z : WithZero G) : Bool :=
  WithZero.recZeroCoe (z == y) (fun g₁ ↦
    WithZero.recZeroCoe (z == x) (fun g₂ ↦
      t (g₁⁻¹ * g₂) ((g₁ : WithZero G)⁻¹ * z)) y) x

/-- Soundness of `wzHaddBool`: `wzHaddBool t x y z = true ↔ z ∈ wzHadd (tableOnePlus t) x y`. -/
theorem wzHaddBool_eq_true_iff {G : Type*} [Group G] [DecidableEq G]
    (t : G → WithZero G → Bool) (x y z : WithZero G) :
    wzHaddBool t x y z = true ↔ z ∈ WithZeroGroupHyper.wzHadd (tableOnePlus t) x y := by
  induction x using WithZero.recZeroCoe with
  | zero => simp [wzHaddBool]
  | coe g₁ =>
    induction y using WithZero.recZeroCoe with
    | zero => simp [wzHaddBool]
    | coe g₂ => rfl

/-- List-based decidable validity predicate checking `ValidOnePlus` for a boolean table `t`
on a group `G` enumerated by `xs : List G`. -/
@[expose] def validTableBool {G : Type*} [CommGroup G] [DecidableEq G] (xs : List G)
    (e : G) (t : G → WithZero G → Bool) : Bool :=
  let wzs : List (WithZero G) := (0 : WithZero G) :: xs.map WithZero.coe
  (xs.all fun g ↦ t g 0 == decide (g = e)) &&
  (xs.all fun g ↦ wzs.any fun z ↦ t g z) &&
  (xs.all fun x ↦ xs.all fun y ↦
    !(t x (y : WithZero G)) || t x⁻¹ ((x⁻¹ * y : G) : WithZero G)) &&
  (xs.all fun x ↦ xs.all fun y ↦
    !(t x (y : WithZero G)) || t (e * x * y⁻¹) ((y⁻¹ : G) : WithZero G)) &&
  (xs.all fun x ↦ xs.all fun y ↦ wzs.all fun w ↦
    (wzs.any fun u ↦ t x u && wzHaddBool t u (y : WithZero G) w) ==
    (wzs.any fun v ↦ wzHaddBool t (x : WithZero G) (y : WithZero G) v && wzHaddBool t 1 v w))

/-- Any element of `WithZero G` belongs to `(0 : WithZero G) :: xs.map WithZero.coe` when `xs`
covers `G`. -/
theorem mem_wzs {G : Type*} (xs : List G) (hxs : ∀ g : G, g ∈ xs) (z : WithZero G) :
    z ∈ ((0 : WithZero G) :: xs.map WithZero.coe) := by
  induction z using WithZero.recZeroCoe with
  | zero => exact List.mem_cons_self
  | coe g => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨g, hxs g, rfl⟩)

/-- Any boolean table `t` passing `validTableBool xs e t = true` (where `xs` covers `G`)
satisfies `ValidOnePlus e (tableOnePlus t)`. -/
theorem validOnePlus_of_validTableBool {G : Type*} [CommGroup G] [DecidableEq G]
    (xs : List G) (hxs : ∀ g : G, g ∈ xs) (e : G) (t : G → WithZero G → Bool)
    (ht : validTableBool xs e t = true) : ValidOnePlus e (tableOnePlus t) := by
  dsimp only [validTableBool] at ht
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_true'] at ht
  rcases ht with ⟨⟨⟨⟨hz, hne⟩, hcomm⟩, hrev⟩, hassoc⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g
    have hg := hz g (hxs g)
    exact ⟨fun h ↦ of_decide_eq_true (hg.symm.trans h),
      fun h ↦ hg.trans (decide_eq_true h)⟩
  · intro g
    obtain ⟨w, _, hw⟩ := hne g (hxs g)
    exact ⟨w, hw⟩
  · intro x y hxy
    rcases hcomm x (hxs x) y (hxs y) with hf | ht'
    · exact absurd (hf.symm.trans hxy) Bool.false_ne_true
    · exact ht'
  · intro x y hxy
    rcases hrev x (hxs x) y (hxs y) with hf | ht'
    · exact absurd (hf.symm.trans hxy) Bool.false_ne_true
    · exact ht'
  · intro x y
    ext w
    simp only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff, mem_tableOnePlus]
    have ha := hassoc x (hxs x) y (hxs y) w (mem_wzs xs hxs w)
    constructor
    · rintro ⟨u, hu, hwu⟩
      have hL : ((0 : WithZero G) :: xs.map WithZero.coe).any
          (fun u ↦ t x u && wzHaddBool t u (y : WithZero G) w) = true :=
        List.any_eq_true.mpr ⟨u, mem_wzs xs hxs u,
          Bool.and_eq_true_iff.mpr ⟨hu, (wzHaddBool_eq_true_iff t _ _ _).mpr hwu⟩⟩
      rw [hL] at ha
      obtain ⟨v, _, hv⟩ := List.any_eq_true.mp ha.symm
      rw [Bool.and_eq_true] at hv
      exact ⟨v, (wzHaddBool_eq_true_iff t _ _ _).mp hv.1,
        (wzHaddBool_eq_true_iff t _ _ _).mp hv.2⟩
    · rintro ⟨v, hv, hwv⟩
      have hR : ((0 : WithZero G) :: xs.map WithZero.coe).any
          (fun v ↦ wzHaddBool t (x : WithZero G) (y : WithZero G) v && wzHaddBool t 1 v w) = true :=
        List.any_eq_true.mpr ⟨v, mem_wzs xs hxs v, Bool.and_eq_true_iff.mpr
          ⟨(wzHaddBool_eq_true_iff t _ _ _).mpr hv,
            (wzHaddBool_eq_true_iff t _ _ _).mpr hwv⟩⟩
      rw [hR] at ha
      obtain ⟨u, _, hu⟩ := List.any_eq_true.mp ha
      rw [Bool.and_eq_true] at hu
      exact ⟨u, hu.1, (wzHaddBool_eq_true_iff t _ _ _).mp hu.2⟩

/-- Convert any `onePlus : G → Set (WithZero G)` to a boolean table using classical decidability.
-/
noncomputable def onePlusToBool {G : Type*} (onePlus : G → Set (WithZero G)) :
    G → WithZero G → Bool :=
  fun g z ↦ @decide (z ∈ onePlus g) (Classical.propDecidable _)

/-- Converting `onePlus` via `onePlusToBool` and back recovers `onePlus`. -/
theorem tableOnePlus_onePlusToBool {G : Type*} (onePlus : G → Set (WithZero G)) :
    tableOnePlus (onePlusToBool onePlus) = onePlus := by
  ext g z; simp [onePlusToBool]

/-- Every `ValidOnePlus e onePlus` passes `validTableBool xs e (onePlusToBool onePlus) = true`.
-/
theorem validTableBool_onePlusToBool {G : Type*} [CommGroup G] [DecidableEq G]
    (xs : List G) (hxs : ∀ g : G, g ∈ xs) (e : G) (onePlus : G → Set (WithZero G))
    (hv : ValidOnePlus e onePlus) :
    validTableBool xs e (onePlusToBool onePlus) = true := by
  dsimp only [validTableBool]
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro g _
    simp [onePlusToBool, hv.zero_mem_iff g]
  · intro g _
    obtain ⟨z, hz⟩ := hv.nonempty g
    exact ⟨z, mem_wzs xs hxs z, by simpa [onePlusToBool] using hz⟩
  · intro x _ y _
    by_cases hxy : (y : WithZero G) ∈ onePlus x
    · exact Or.inr (by
        rw [onePlusToBool, @decide_eq_true_eq _ (Classical.propDecidable _)]
        exact hv.comm x y hxy)
    · exact Or.inl (by simp [onePlusToBool, hxy])
  · intro x _ y _
    by_cases hxy : (y : WithZero G) ∈ onePlus x
    · exact Or.inr (by
        rw [onePlusToBool, @decide_eq_true_eq _ (Classical.propDecidable _)]
        exact hv.rev x y hxy)
    · exact Or.inl (by simp [onePlusToBool, hxy])
  · intro x _ y _ w _
    have hiff : (∃ u ∈ (0 : WithZero G) :: xs.map WithZero.coe,
          (onePlusToBool onePlus x u && wzHaddBool (onePlusToBool onePlus) u y w) = true) ↔
        (∃ v ∈ (0 : WithZero G) :: xs.map WithZero.coe,
          (wzHaddBool (onePlusToBool onePlus) x y v &&
            wzHaddBool (onePlusToBool onePlus) 1 v w) = true) := by
      have ha := hv.assoc_one x y
      have hw : w ∈ Hyperop.hopRight (WithZeroGroupHyper.wzHadd onePlus) (onePlus x) y ↔
          w ∈ Hyperop.hopLeft (WithZeroGroupHyper.wzHadd onePlus) 1
            (WithZeroGroupHyper.wzHadd onePlus x y) := by
        rw [ha]
      simp only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff] at hw
      constructor
      · rintro ⟨u, _, hu⟩
        rw [Bool.and_eq_true, wzHaddBool_eq_true_iff, tableOnePlus_onePlusToBool] at hu
        have hu1 : u ∈ onePlus x := by simpa [onePlusToBool] using hu.1
        obtain ⟨v, hv1, hv2⟩ := hw.mp ⟨u, hu1, hu.2⟩
        exact ⟨v, mem_wzs xs hxs v, Bool.and_eq_true_iff.mpr
          ⟨(wzHaddBool_eq_true_iff _ _ _ _).mpr (by rwa [tableOnePlus_onePlusToBool]),
           (wzHaddBool_eq_true_iff _ _ _ _).mpr (by rwa [tableOnePlus_onePlusToBool])⟩⟩
      · rintro ⟨v, _, hv'⟩
        rw [Bool.and_eq_true, wzHaddBool_eq_true_iff, wzHaddBool_eq_true_iff,
          tableOnePlus_onePlusToBool] at hv'
        obtain ⟨u, hu1, hu2⟩ := hw.mpr ⟨v, hv'.1, hv'.2⟩
        exact ⟨u, mem_wzs xs hxs u, Bool.and_eq_true_iff.mpr
          ⟨by simpa [onePlusToBool] using hu1,
           (wzHaddBool_eq_true_iff _ _ _ _).mpr (by rwa [tableOnePlus_onePlusToBool])⟩⟩
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    exact hiff

end BoolTables

end Papers.arxiv_2004_07241

end
