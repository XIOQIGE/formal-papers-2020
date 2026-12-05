module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soichiro Fujii, "Completeness and
   injectivity", arXiv:2005.05311, https://arxiv.org/abs/2005.05311v1, DOI:
   https://doi.org/10.1016/j.topol.2020.107503. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.InvolutiveQuantale
public import PaperLib.Order.CompleteLattice.Adjoint
public import Mathlib.Basic.ENNReal.Basic

import Mathlib.Basic.ENNReal.Operations

/-!
# Quantales, Residuation, and Examples

This module formalizes Section 2 of Soichiro Fujii, *Completeness and
injectivity* (`arXiv:2005.05311v1`), under standard Lean axioms:

- Unital quantales (`[Monoid Q] [CompleteLattice Q] [IsQuantale Q]`), left and right residuation
  (`Quantale.leftMulResiduation` and `Quantale.rightMulResiduation`), the three defining Galois
  connections, unit laws, monotonicity/antitonicity, currying identities, and infimum/supremum
  preservation laws.
- The poset-valued Adjoint Functor Theorem (`poset_adjoint_functor_right` and
  `poset_adjoint_functor_left`) characterizing maps from a complete lattice into a poset that
  admit a right or left adjoint.
- Concrete quantale examples: the two-element quantale `TwoQuantale`, the Lawvere quantale
  `LawvereQuantale` on `[0, ∞]ᵒᵈ`, locale quantales `LocaleQuantale L` and the ultrametric
  quantale `UltrametricQuantale`, the free powerset quantale `Set M` over a monoid `M`, and the
  binary relation quantale `RelQuantale A`.

## Main declarations

- `residual_adjointness`, `le_leftMulResiduation_iff_le_rightMulResiduation`,
  `galoisConnection_mul_right_leftMulResiduation`, `galoisConnection_mul_left_rightMulResiduation`,
  `galoisConnection_leftMulResiduation_rightMulResiduation`, `leftMulResiduation_mul_le`,
  `mul_rightMulResiduation_le`, `le_leftMulResiduation_mul`, `le_rightMulResiduation_mul`,
  `one_leftMulResiduation`, `one_rightMulResiduation`, `one_le_leftMulResiduation_self`,
  `one_le_rightMulResiduation_self`, `mul_rightMulResiduation`, `mul_leftMulResiduation`,
  `leftMulResiduation_rightMulResiduation_comm`, `rightMulResiduation_iInf`,
  `leftMulResiduation_iInf`.
- `poset_adjoint_functor_right`, `poset_adjoint_functor_left`.
- `TwoQuantale`, `LawvereQuantale`, `LocaleQuantale`, `UltrametricQuantale`,
  `freeQuantale_isQuantale`, `freeQuantale_one_def`, `freeQuantale_mul_def`, `RelQuantale`.

## Source correspondence

- , : unital quantales `[Monoid Q] [CompleteLattice Q]
  [IsQuantale Q]`, `one_leftMulResiduation`, `one_rightMulResiduation`,
  `one_le_leftMulResiduation_self`, `one_le_rightMulResiduation_self`,
  `leftMulResiduation_eq_rightMulResiduation`.
- : `poset_adjoint_functor_right`, `poset_adjoint_functor_left`.
- : `residual_adjointness`,
  `le_leftMulResiduation_iff_le_rightMulResiduation`,
  `galoisConnection_mul_right_leftMulResiduation`, `galoisConnection_mul_left_rightMulResiduation`,
  `galoisConnection_leftMulResiduation_rightMulResiduation`, `leftMulResiduation_mul_le`,
  `mul_rightMulResiduation_le`, `le_leftMulResiduation_mul`, `le_rightMulResiduation_mul`,
  `mul_rightMulResiduation`, `mul_leftMulResiduation`,
  `leftMulResiduation_rightMulResiduation_comm`, `rightMulResiduation_iInf`,
  `leftMulResiduation_iInf`.
- Two-element quantale, Lawvere quantale, locale/ultrametric quantale, and free powerset quantale:
  `TwoQuantale`, `LawvereQuantale`, `LocaleQuantale`, `UltrametricQuantale`,
  `freeQuantale_isQuantale`, `freeQuantale_one_def`, `freeQuantale_mul_def`.
- : `RelQuantale`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2005_05311

open scoped ENNReal Quantale

section Residuation

variable {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]

/-- Three-way defining adjointness relation `y ≤ x ⇨ₗ z ↔ y * x ≤ z ↔ x ≤ y ⇨ᵣ z` for right
extension `x ⇨ₗ z` and right lifting `y ⇨ᵣ z` in a quantale. -/
theorem residual_adjointness (x y z : Q) :
    (y ≤ x ⇨ₗ z ↔ y * x ≤ z) ∧ (y * x ≤ z ↔ x ≤ y ⇨ᵣ z) :=
  ⟨Quantale.le_leftMulResiduation_iff, Quantale.le_rightMulResiduation_iff.symm⟩

/-- Direct equivalence `y ≤ x ⇨ₗ z ↔ x ≤ y ⇨ᵣ z` between right extension and right lifting in a
quantale. -/
theorem le_leftMulResiduation_iff_le_rightMulResiduation (x y z : Q) :
    y ≤ x ⇨ₗ z ↔ x ≤ y ⇨ᵣ z :=
  Quantale.le_leftMulResiduation_iff.trans Quantale.le_rightMulResiduation_iff.symm

/-- Right multiplication `(· * x)` is left adjoint to right extension `(x ⇨ₗ ·)`. -/
theorem galoisConnection_mul_right_leftMulResiduation (x : Q) :
    GaloisConnection (· * x) (Quantale.leftMulResiduation x) :=
  Quantale.galoisConnection_mul_right_leftMulResiduation x

/-- Left multiplication `(y * ·)` is left adjoint to right lifting `(y ⇨ᵣ ·)`. -/
theorem galoisConnection_mul_left_rightMulResiduation (y : Q) :
    GaloisConnection (y * ·) (Quantale.rightMulResiduation y) :=
  Quantale.galoisConnection_mul_left_rightMulResiduation y

/-- Contravariant adjunction between `(· ⇨ₗ z) : Q → Qᵒᵈ` and `(· ⇨ᵣ z) : Qᵒᵈ → Q` for any
element `z` of a quantale. -/
theorem galoisConnection_leftMulResiduation_rightMulResiduation (z : Q) :
    GaloisConnection
      (fun x ↦ OrderDual.toDual (Quantale.leftMulResiduation x z))
      (fun y ↦ Quantale.rightMulResiduation (OrderDual.ofDual y) z) := fun x y ↦
  OrderDual.toDual_le.trans
    (le_leftMulResiduation_iff_le_rightMulResiduation x (OrderDual.ofDual y) z)

/-- Right extension `(x ⇨ₗ ·)` is monotone in the numerator. -/
theorem leftMulResiduation_mono_right (x : Q) : Monotone (Quantale.leftMulResiduation x) :=
  (galoisConnection_mul_right_leftMulResiduation x).monotone_u

/-- Right lifting `(y ⇨ᵣ ·)` is monotone in the numerator. -/
theorem rightMulResiduation_mono_right (y : Q) : Monotone (Quantale.rightMulResiduation y) :=
  (galoisConnection_mul_left_rightMulResiduation y).monotone_u

/-- Right extension `(· ⇨ₗ z)` is antitone in the denominator. -/
theorem leftMulResiduation_anti_left (z : Q) :
    Antitone (fun x ↦ Quantale.leftMulResiduation x z) :=
  (galoisConnection_leftMulResiduation_rightMulResiduation z).monotone_l

/-- Right lifting `(· ⇨ᵣ z)` is antitone in the denominator. -/
theorem rightMulResiduation_anti_left (z : Q) :
    Antitone (fun y ↦ Quantale.rightMulResiduation y z) := fun _ _ h ↦
  (galoisConnection_leftMulResiduation_rightMulResiduation z).monotone_u
    (OrderDual.toDual_le_toDual.mpr h)

/-- Counit inequality `(x ⇨ₗ z) * x ≤ z` for right extension in a quantale. -/
theorem leftMulResiduation_mul_le (x z : Q) : (x ⇨ₗ z) * x ≤ z :=
  Quantale.le_leftMulResiduation_iff.mp le_rfl

/-- Counit inequality `y * (y ⇨ᵣ z) ≤ z` for right lifting in a quantale. -/
theorem mul_rightMulResiduation_le (y z : Q) : y * (y ⇨ᵣ z) ≤ z :=
  Quantale.le_rightMulResiduation_iff.mp le_rfl

/-- Unit inequality `y ≤ x ⇨ₗ (y * x)` for right extension in a quantale. -/
theorem le_leftMulResiduation_mul (x y : Q) : y ≤ x ⇨ₗ (y * x) :=
  Quantale.le_leftMulResiduation_iff.mpr le_rfl

/-- Unit inequality `x ≤ y ⇨ᵣ (y * x)` for right lifting in a quantale. -/
theorem le_rightMulResiduation_mul (x y : Q) : x ≤ y ⇨ᵣ (y * x) :=
  Quantale.le_rightMulResiduation_iff.mpr le_rfl

/-- Internal composition law `(x ⇨ₗ y) * (z ⇨ₗ x) ≤ z ⇨ₗ y` for right extension. -/
theorem leftMulResiduation_mul_leftMulResiduation_le (x y z : Q) :
    (x ⇨ₗ y) * (z ⇨ₗ x) ≤ z ⇨ₗ y :=
  Quantale.le_leftMulResiduation_iff.mpr <|
    (mul_assoc _ _ _).trans_le <|
      (mul_le_mul' le_rfl (leftMulResiduation_mul_le z x)).trans (leftMulResiduation_mul_le x y)

/-- Internal composition law `(x ⇨ᵣ y) * (y ⇨ᵣ z) ≤ x ⇨ᵣ z` for right lifting. -/
theorem rightMulResiduation_mul_rightMulResiduation_le (x y z : Q) :
    (x ⇨ᵣ y) * (y ⇨ᵣ z) ≤ x ⇨ᵣ z :=
  Quantale.le_rightMulResiduation_iff.mpr <|
    (mul_assoc _ _ _).symm.trans_le <|
      (mul_le_mul' (mul_rightMulResiduation_le x y) le_rfl).trans (mul_rightMulResiduation_le y z)

/-- Currying law `(b * a) ⇨ᵣ c = a ⇨ᵣ (b ⇨ᵣ c)` for right lifting in a quantale. -/
theorem mul_rightMulResiduation (a b c : Q) : (b * a) ⇨ᵣ c = a ⇨ᵣ (b ⇨ᵣ c) :=
  (Quantale.rightMulResiduation_rightMulResiduation a b c).symm

/-- Currying law `(a * b) ⇨ₗ c = a ⇨ₗ (b ⇨ₗ c)` for right extension in a quantale. -/
theorem mul_leftMulResiduation (a b c : Q) : (a * b) ⇨ₗ c = a ⇨ₗ (b ⇨ₗ c) :=
  (Quantale.leftMulResiduation_leftMulResiduation a b c).symm

/-- Mixed associativity `b ⇨ₗ (a ⇨ᵣ c) = a ⇨ᵣ (b ⇨ₗ c)` between right extension and right
lifting. -/
theorem leftMulResiduation_rightMulResiduation_comm (a b c : Q) :
    b ⇨ₗ (a ⇨ᵣ c) = a ⇨ᵣ (b ⇨ₗ c) :=
  (Quantale.rightMulResiduation_leftMulResiduation a b c).symm

/-- Right lifting `(y ⇨ᵣ ·)` preserves arbitrary indexed infima in the numerator. -/
theorem rightMulResiduation_iInf {ι : Sort*} (y : Q) (f : ι → Q) :
    y ⇨ᵣ (⨅ i, f i) = ⨅ i, (y ⇨ᵣ f i) :=
  (galoisConnection_mul_left_rightMulResiduation y).u_iInf

/-- Right extension `(x ⇨ₗ ·)` preserves arbitrary indexed infima in the numerator. -/
theorem leftMulResiduation_iInf {ι : Sort*} (x : Q) (f : ι → Q) :
    x ⇨ₗ (⨅ i, f i) = ⨅ i, (x ⇨ₗ f i) :=
  (galoisConnection_mul_right_leftMulResiduation x).u_iInf

/-- Right extension `(· ⇨ₗ z)` sends indexed suprema in the denominator to indexed infima. -/
theorem leftMulResiduation_iSup {ι : Sort*} (f : ι → Q) (z : Q) :
    (⨆ i, f i) ⇨ₗ z = ⨅ i, (f i ⇨ₗ z) := by
  apply OrderDual.toDual.injective
  have h := (galoisConnection_leftMulResiduation_rightMulResiduation z).l_iSup (f := f)
  simpa only [toDual_iSup, toDual_iInf] using h

/-- Right lifting `(· ⇨ᵣ z)` sends indexed suprema in the denominator to indexed infima. -/
theorem rightMulResiduation_iSup {ι : Sort*} (f : ι → Q) (z : Q) :
    (⨆ i, f i) ⇨ᵣ z = ⨅ i, (f i ⇨ᵣ z) :=
  (galoisConnection_leftMulResiduation_rightMulResiduation z).u_iInf
    (f := fun i ↦ OrderDual.toDual (f i))

end Residuation

section UnitalAndCommutative

/-- Right extension by `1` in a unital quantale is the identity `(1 : Q) ⇨ₗ z = z`. -/
theorem one_leftMulResiduation {Q : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q] (z : Q) :
    (1 : Q) ⇨ₗ z = z :=
  Quantale.one_leftMulResiduation z

/-- Right lifting by `1` in a unital quantale is the identity `(1 : Q) ⇨ᵣ z = z`. -/
theorem one_rightMulResiduation {Q : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q] (z : Q) :
    (1 : Q) ⇨ᵣ z = z :=
  Quantale.one_rightMulResiduation z

/-- Unit reflexivity `(1 : Q) ≤ x ⇨ₗ x` in a unital quantale. -/
theorem one_le_leftMulResiduation_self {Q : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    (x : Q) : (1 : Q) ≤ x ⇨ₗ x :=
  Quantale.le_leftMulResiduation_iff.mpr (one_mul x).le

/-- Unit reflexivity `(1 : Q) ≤ x ⇨ᵣ x` in a unital quantale. -/
theorem one_le_rightMulResiduation_self {Q : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    (x : Q) : (1 : Q) ≤ x ⇨ᵣ x :=
  Quantale.le_rightMulResiduation_iff.mpr (mul_one x).le

/-- In a commutative quantale, right extension and right lifting coincide: `x ⇨ₗ z = x ⇨ᵣ z`. -/
theorem leftMulResiduation_eq_rightMulResiduation {Q : Type*} [CommSemigroup Q] [CompleteLattice Q]
    [IsQuantale Q] (x z : Q) : x ⇨ₗ z = x ⇨ᵣ z :=
  eq_of_forall_le_iff fun y ↦ by
    rw [Quantale.le_leftMulResiduation_iff, mul_comm, Quantale.le_rightMulResiduation_iff]

end UnitalAndCommutative

section AdjointFunctorTheorem

/-- **Poset-valued Adjoint Functor Theorem (right adjoints).** A map `f : L → L'` from a complete
lattice `L` into a poset `L'` preserves all arbitrary suprema (`IsLUB`) if and only if it admits a
right adjoint `u : L' → L`. -/
theorem poset_adjoint_functor_right {L L' : Type*} [CompleteLattice L] [PartialOrder L']
    (f : L → L') :
    (∀ S : Set L, IsLUB (f '' S) (f (sSup S))) ↔ ∃ u : L' → L, GaloisConnection f u :=
  Order.forall_isLUB_sSup_iff_exists_galoisConnection f

/-- **Dual Poset-valued Adjoint Functor Theorem (left adjoints).** A map `u : L → L'` from a
complete lattice `L` into a poset `L'` preserves all arbitrary infima (`IsGLB`) if and only if it
admits a left adjoint `l : L' → L`. -/
theorem poset_adjoint_functor_left {L L' : Type*} [CompleteLattice L] [PartialOrder L']
    (u : L → L') :
    (∀ S : Set L, IsGLB (u '' S) (u (sInf S))) ↔ ∃ l : L' → L, GaloisConnection l u :=
  Order.forall_isGLB_sInf_iff_exists_galoisConnection u

end AdjointFunctorTheorem

section TwoElementQuantale

/-- The two-element truth-value quantale `𝟐 = ({⊥, ⊤}, ⊢, ⊤, ∧)` modeled on `Prop`. -/
@[ext]
structure TwoQuantale where
  /-- Underlying truth value in `Prop`. -/
  val : Prop

/-- Complete lattice structure on `TwoQuantale` induced from `Prop`. -/
noncomputable instance TwoQuantale.instCompleteLattice : CompleteLattice TwoQuantale :=
  (⟨TwoQuantale.val, TwoQuantale.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ : TwoQuantale ≃ Prop).completeLattice

private lemma TwoQuantale.val_sSup (S : Set TwoQuantale) : (sSup S).val = ⨆ y ∈ S, y.val := rfl

private lemma TwoQuantale.val_iSup {ι : Sort*} (f : ι → TwoQuantale) :
    (⨆ i, f i).val = ⨆ i, (f i).val := by
  rw [iSup, TwoQuantale.val_sSup, iSup_range]

/-- Order characterization `x ≤ y ↔ (x.val → y.val)` in `TwoQuantale`. -/
@[simp, grind =] theorem TwoQuantale.le_iff (x y : TwoQuantale) : x ≤ y ↔ (x.val → y.val) :=
  Iff.rfl

/-- Commutative monoid structure on `TwoQuantale` with unit `⊤` (`True`) and conjunction `*`. -/
instance TwoQuantale.instCommMonoid : CommMonoid TwoQuantale where
  one := ⟨True⟩
  mul x y := ⟨x.val ∧ y.val⟩
  mul_assoc _ _ _ := TwoQuantale.ext (propext and_assoc)
  one_mul _ := TwoQuantale.ext (propext ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩)
  mul_one _ := TwoQuantale.ext (propext ⟨fun h ↦ h.1, fun h ↦ ⟨h, trivial⟩⟩)
  mul_comm _ _ := TwoQuantale.ext (propext and_comm)

/-- Truth characterization of `(1 : TwoQuantale)`. -/
@[simp, grind =] theorem TwoQuantale.one_val : (1 : TwoQuantale).val ↔ True := Iff.rfl

/-- Truth characterization of multiplication in `TwoQuantale`. -/
@[simp, grind =] theorem TwoQuantale.mul_val (x y : TwoQuantale) :
    (x * y).val ↔ x.val ∧ y.val := Iff.rfl

/-- The monoid unit of `TwoQuantale` equals `⊤`. -/
theorem TwoQuantale.one_eq_top : (1 : TwoQuantale) = ⊤ := rfl

/-- `TwoQuantale` is a unital commutative quantale. -/
instance TwoQuantale.instIsQuantale : IsQuantale TwoQuantale where
  mul_sSup_distrib x S := TwoQuantale.ext <| propext <| by
    rw [TwoQuantale.mul_val, TwoQuantale.val_sSup, TwoQuantale.val_iSup]
    simp only [TwoQuantale.val_iSup, TwoQuantale.mul_val, iSup_Prop_eq, exists_prop]
    exact ⟨fun ⟨hx, y, hyS, hy⟩ ↦ ⟨y, hyS, hx, hy⟩, fun ⟨y, hyS, hx, hy⟩ ↦ ⟨hx, y, hyS, hy⟩⟩
  sSup_mul_distrib S x := TwoQuantale.ext <| propext <| by
    rw [TwoQuantale.mul_val, TwoQuantale.val_sSup, TwoQuantale.val_iSup]
    simp only [TwoQuantale.val_iSup, TwoQuantale.mul_val, iSup_Prop_eq, exists_prop]
    exact ⟨fun ⟨⟨y, hyS, hy⟩, hx⟩ ↦ ⟨y, hyS, hy, hx⟩, fun ⟨y, hyS, hy, hx⟩ ↦ ⟨⟨y, hyS, hy⟩, hx⟩⟩

/-- `TwoQuantale` is nontrivial (`⊥ ≠ ⊤`). -/
instance TwoQuantale.instNontrivial : Nontrivial TwoQuantale :=
  ⟨⟨⊥, ⊤, fun h ↦ by have ht : (⊤ : TwoQuantale).val := trivial; rw [← h] at ht; exact ht⟩⟩

/-- Right extension in `TwoQuantale` is implication `⟨x.val → z.val⟩`. -/
theorem TwoQuantale.leftMulResiduation_eq (x z : TwoQuantale) : x ⇨ₗ z = ⟨x.val → z.val⟩ :=
  eq_of_forall_le_iff fun y ↦ by
    rw [Quantale.le_leftMulResiduation_iff, TwoQuantale.le_iff, TwoQuantale.mul_val,
      TwoQuantale.le_iff]
    exact and_imp

/-- Right lifting in `TwoQuantale` is implication `⟨y.val → z.val⟩`. -/
theorem TwoQuantale.rightMulResiduation_eq (y z : TwoQuantale) : y ⇨ᵣ z = ⟨y.val → z.val⟩ :=
  (leftMulResiduation_eq_rightMulResiduation y z).symm.trans (TwoQuantale.leftMulResiduation_eq y z)

/-- Truth characterization of right extension in `TwoQuantale`. -/
@[simp, grind =] theorem TwoQuantale.leftMulResiduation_val (x z : TwoQuantale) :
    (x ⇨ₗ z).val ↔ (x.val → z.val) := by
  rw [TwoQuantale.leftMulResiduation_eq]

/-- Truth characterization of right lifting in `TwoQuantale`. -/
@[simp, grind =] theorem TwoQuantale.rightMulResiduation_val (y z : TwoQuantale) :
    (y ⇨ᵣ z).val ↔ (y.val → z.val) := by
  rw [TwoQuantale.rightMulResiduation_eq]

end TwoElementQuantale

section LawvereQuantale

/-- The Lawvere quantale `([0, ∞], ≥, 0, +)` modeled on `ℝ≥0∞ᵒᵈ`. -/
@[ext]
structure LawvereQuantale where
  /-- Underlying element of `ℝ≥0∞ᵒᵈ`. -/
  val : ℝ≥0∞ᵒᵈ

/-- Embed an extended nonnegative real `r : ℝ≥0∞` into `LawvereQuantale`. -/
def LawvereQuantale.ofENNReal (r : ℝ≥0∞) : LawvereQuantale := ⟨OrderDual.toDual r⟩

/-- Definitional formula for `LawvereQuantale.ofENNReal`. -/
theorem LawvereQuantale.ofENNReal_def :
    LawvereQuantale.ofENNReal = fun r : ℝ≥0∞ ↦ (⟨OrderDual.toDual r⟩ : LawvereQuantale) := rfl

/-- Extract the underlying extended nonnegative real `ℝ≥0∞` of an element of `LawvereQuantale`. -/
def LawvereQuantale.toENNReal (x : LawvereQuantale) : ℝ≥0∞ := OrderDual.ofDual x.val

/-- Definitional formula for `LawvereQuantale.toENNReal`. -/
theorem LawvereQuantale.toENNReal_def :
    LawvereQuantale.toENNReal = fun x : LawvereQuantale ↦ OrderDual.ofDual x.val := rfl

/-- Round-trip identity `(LawvereQuantale.ofENNReal r).toENNReal = r`. -/
@[simp, grind =] theorem LawvereQuantale.toENNReal_ofENNReal (r : ℝ≥0∞) :
    (LawvereQuantale.ofENNReal r).toENNReal = r := rfl

/-- Round-trip identity `LawvereQuantale.ofENNReal x.toENNReal = x`. -/
@[simp, grind =] theorem LawvereQuantale.ofENNReal_toENNReal (x : LawvereQuantale) :
    LawvereQuantale.ofENNReal x.toENNReal = x := rfl

/-- Extensionality for `LawvereQuantale` in terms of underlying `ℝ≥0∞` values. -/
theorem LawvereQuantale.ext_toENNReal {x y : LawvereQuantale} (h : x.toENNReal = y.toENNReal) :
    x = y :=
  LawvereQuantale.ext (OrderDual.ofDual.injective h)

/-- Complete lattice structure on `LawvereQuantale` induced from `ℝ≥0∞ᵒᵈ`. -/
noncomputable instance LawvereQuantale.instCompleteLattice : CompleteLattice LawvereQuantale :=
  (⟨LawvereQuantale.val, LawvereQuantale.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
    LawvereQuantale ≃ ℝ≥0∞ᵒᵈ).completeLattice

private lemma LawvereQuantale.val_sSup (S : Set LawvereQuantale) :
    (sSup S).val = ⨆ y ∈ S, y.val := rfl

private lemma LawvereQuantale.val_iSup {ι : Sort*} (f : ι → LawvereQuantale) :
    (⨆ i, f i).val = ⨆ i, (f i).val := by
  rw [iSup, LawvereQuantale.val_sSup, iSup_range]

/-- Order characterization `x ≤ y ↔ y.toENNReal ≤ x.toENNReal` in `LawvereQuantale`. -/
@[simp, grind =] theorem LawvereQuantale.le_iff (x y : LawvereQuantale) :
    x ≤ y ↔ y.toENNReal ≤ x.toENNReal :=
  Iff.rfl

/-- Commutative monoid structure on `LawvereQuantale` with unit `0` and addition `+`. -/
instance LawvereQuantale.instCommMonoid : CommMonoid LawvereQuantale where
  one := ⟨OrderDual.toDual 0⟩
  mul x y := ⟨OrderDual.toDual (OrderDual.ofDual x.val + OrderDual.ofDual y.val)⟩
  mul_assoc _ _ _ := LawvereQuantale.ext (congrArg OrderDual.toDual (add_assoc _ _ _))
  one_mul _ := LawvereQuantale.ext (congrArg OrderDual.toDual (zero_add _))
  mul_one _ := LawvereQuantale.ext (congrArg OrderDual.toDual (add_zero _))
  mul_comm _ _ := LawvereQuantale.ext (congrArg OrderDual.toDual (add_comm _ _))

/-- The monoid unit of `LawvereQuantale` has underlying distance `0`. -/
@[simp, grind =] theorem LawvereQuantale.one_toENNReal :
    (1 : LawvereQuantale).toENNReal = 0 := rfl

/-- Multiplication in `LawvereQuantale` adds underlying distances in `ℝ≥0∞`. -/
@[simp, grind =] theorem LawvereQuantale.mul_toENNReal (x y : LawvereQuantale) :
    (x * y).toENNReal = x.toENNReal + y.toENNReal := rfl

/-- The monoid unit of `LawvereQuantale` equals `⊤`. -/
theorem LawvereQuantale.one_eq_top : (1 : LawvereQuantale) = ⊤ := rfl

/-- `LawvereQuantale` is a unital commutative quantale. -/
instance LawvereQuantale.instIsQuantale : IsQuantale LawvereQuantale where
  mul_sSup_distrib x S := by
    apply LawvereQuantale.ext; apply OrderDual.ofDual.injective
    change OrderDual.ofDual (x * sSup S).val = OrderDual.ofDual (⨆ y ∈ S, x * y).val
    rw [LawvereQuantale.val_iSup]
    simp only [LawvereQuantale.val_iSup, ofDual_iSup]
    change OrderDual.ofDual x.val + ⨅ y ∈ S, OrderDual.ofDual y.val =
      ⨅ y ∈ S, OrderDual.ofDual x.val + OrderDual.ofDual y.val
    rw [ENNReal.add_iInf]; exact iInf_congr fun y ↦ ENNReal.add_iInf
  sSup_mul_distrib S x := by
    apply LawvereQuantale.ext; apply OrderDual.ofDual.injective
    change OrderDual.ofDual (sSup S * x).val = OrderDual.ofDual (⨆ y ∈ S, y * x).val
    rw [LawvereQuantale.val_iSup]
    simp only [LawvereQuantale.val_iSup, ofDual_iSup]
    change (⨅ y ∈ S, OrderDual.ofDual y.val) + OrderDual.ofDual x.val =
      ⨅ y ∈ S, OrderDual.ofDual y.val + OrderDual.ofDual x.val
    rw [ENNReal.iInf_add]; exact iInf_congr fun y ↦ ENNReal.iInf_add

/-- `LawvereQuantale` is nontrivial (`⊥ ≠ ⊤`). -/
instance LawvereQuantale.instNontrivial : Nontrivial LawvereQuantale :=
  ⟨⟨⊥, ⊤, fun h ↦ ENNReal.top_ne_zero (congrArg LawvereQuantale.toENNReal h)⟩⟩

/-- Exact formula `x ⇨ₗ z = ⟨toDual (ofDual z.val - ofDual x.val)⟩` for right extension in
`LawvereQuantale`. -/
theorem LawvereQuantale.leftMulResiduation_eq (x z : LawvereQuantale) :
    x ⇨ₗ z = ⟨OrderDual.toDual (OrderDual.ofDual z.val - OrderDual.ofDual x.val)⟩ :=
  eq_of_forall_le_iff fun y ↦ by
    rw [Quantale.le_leftMulResiduation_iff, LawvereQuantale.le_iff, LawvereQuantale.mul_toENNReal,
      LawvereQuantale.le_iff]
    exact tsub_le_iff_right.symm

/-- Exact formula `y ⇨ᵣ z = ⟨toDual (ofDual z.val - ofDual y.val)⟩` for right lifting in
`LawvereQuantale`. -/
theorem LawvereQuantale.rightMulResiduation_eq (y z : LawvereQuantale) :
    y ⇨ᵣ z = ⟨OrderDual.toDual (OrderDual.ofDual z.val - OrderDual.ofDual y.val)⟩ :=
  (leftMulResiduation_eq_rightMulResiduation y z).symm.trans
    (LawvereQuantale.leftMulResiduation_eq y z)

/-- Finite branch of residuation in `LawvereQuantale`: `ofENNReal y ⇨ₗ ofENNReal z =
ofENNReal (z - y)` for `y, z : NNReal`. -/
theorem LawvereQuantale.leftMulResiduation_coe_coe (y z : NNReal) :
    LawvereQuantale.ofENNReal y ⇨ₗ LawvereQuantale.ofENNReal z =
      LawvereQuantale.ofENNReal (↑(z - y) : ℝ≥0∞) := by
  rw [LawvereQuantale.leftMulResiduation_eq]
  exact LawvereQuantale.ext (congrArg OrderDual.toDual ENNReal.coe_sub.symm)

/-- Infinite-denominator branch of residuation in `LawvereQuantale`: `ofENNReal ⊤ ⇨ₗ z =
ofENNReal 0`. -/
theorem LawvereQuantale.leftMulResiduation_top_left (z : LawvereQuantale) :
    LawvereQuantale.ofENNReal ⊤ ⇨ₗ z = LawvereQuantale.ofENNReal 0 := by
  rw [LawvereQuantale.leftMulResiduation_eq]
  exact LawvereQuantale.ext (congrArg OrderDual.toDual ENNReal.sub_top)

/-- Infinite-numerator, finite-denominator branch of residuation in `LawvereQuantale`:
`ofENNReal y ⇨ₗ ofENNReal ⊤ = ofENNReal ⊤` for `y ≠ ⊤`. -/
theorem LawvereQuantale.leftMulResiduation_top_right {y : ℝ≥0∞} (hy : y ≠ ⊤) :
    LawvereQuantale.ofENNReal y ⇨ₗ LawvereQuantale.ofENNReal ⊤ = LawvereQuantale.ofENNReal ⊤ := by
  rw [LawvereQuantale.leftMulResiduation_eq]
  exact LawvereQuantale.ext (congrArg OrderDual.toDual (ENNReal.top_sub hy))

end LawvereQuantale

section LocaleAndUltrametricQuantale

/-- A locale (frame) `L` viewed as a unital commutative quantale with unit `⊤` and binary meet `⊓`
as multiplication. -/
@[ext]
structure LocaleQuantale (L : Type*) where
  /-- Underlying element of the frame `L`. -/
  val : L

/-- Complete lattice structure on `LocaleQuantale L` induced from `L`. -/
noncomputable instance LocaleQuantale.instCompleteLattice {L : Type*} [Order.Frame L] :
    CompleteLattice (LocaleQuantale L) :=
  (⟨LocaleQuantale.val, LocaleQuantale.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
    LocaleQuantale L ≃ L).completeLattice

private lemma LocaleQuantale.val_sSup {L : Type*} [Order.Frame L] (S : Set (LocaleQuantale L)) :
    (sSup S).val = ⨆ b ∈ S, b.val := rfl

private lemma LocaleQuantale.val_iSup {L : Type*} [Order.Frame L] {ι : Sort*}
    (f : ι → LocaleQuantale L) : (⨆ i, f i).val = ⨆ i, (f i).val := by
  rw [iSup, LocaleQuantale.val_sSup, iSup_range]

/-- Commutative monoid structure on `LocaleQuantale L` with unit `⊤` and multiplication `⊓`. -/
instance LocaleQuantale.instCommMonoid {L : Type*} [Order.Frame L] :
    CommMonoid (LocaleQuantale L) where
  one := ⟨⊤⟩
  mul a b := ⟨a.val ⊓ b.val⟩
  mul_assoc _ _ _ := LocaleQuantale.ext (inf_assoc _ _ _)
  one_mul _ := LocaleQuantale.ext (top_inf_eq _)
  mul_one _ := LocaleQuantale.ext (inf_top_eq _)
  mul_comm _ _ := LocaleQuantale.ext (inf_comm _ _)

/-- The monoid unit of `LocaleQuantale L` equals `⊤`. -/
theorem LocaleQuantale.one_eq_top {L : Type*} [Order.Frame L] : (1 : LocaleQuantale L) = ⊤ := rfl

/-- Multiplication in `LocaleQuantale L` is binary meet `⊓`. -/
theorem LocaleQuantale.mul_eq_inf {L : Type*} [Order.Frame L] (a b : LocaleQuantale L) :
    a * b = a ⊓ b := rfl

/-- Every locale `L` forms a unital commutative quantale under binary meet `⊓`. -/
instance LocaleQuantale.instIsQuantale {L : Type*} [Order.Frame L] :
    IsQuantale (LocaleQuantale L) where
  mul_sSup_distrib a S := by
    apply LocaleQuantale.ext; rw [LocaleQuantale.val_iSup]; simp only [LocaleQuantale.val_iSup]
    change a.val ⊓ ⨆ b ∈ S, b.val = ⨆ b ∈ S, a.val ⊓ b.val
    rw [← sSup_image, inf_sSup_eq, iSup_image]
  sSup_mul_distrib S a := by
    apply LocaleQuantale.ext; rw [LocaleQuantale.val_iSup]; simp only [LocaleQuantale.val_iSup]
    change (⨆ b ∈ S, b.val) ⊓ a.val = ⨆ b ∈ S, b.val ⊓ a.val
    rw [← sSup_image, sSup_inf_eq, iSup_image]

/-- Right extension in `LocaleQuantale L` coincides with Heyting implication `⟨x.val ⇨ z.val⟩`. -/
theorem LocaleQuantale.leftMulResiduation_eq {L : Type*} [Order.Frame L]
    (x z : LocaleQuantale L) : x ⇨ₗ z = ⟨x.val ⇨ z.val⟩ :=
  eq_of_forall_le_iff fun y ↦ by rw [Quantale.le_leftMulResiduation_iff]; exact le_himp_iff.symm

/-- Right lifting in `LocaleQuantale L` coincides with Heyting implication `⟨y.val ⇨ z.val⟩`. -/
theorem LocaleQuantale.rightMulResiduation_eq {L : Type*} [Order.Frame L]
    (y z : LocaleQuantale L) : y ⇨ᵣ z = ⟨y.val ⇨ z.val⟩ :=
  (leftMulResiduation_eq_rightMulResiduation y z).symm.trans
    (LocaleQuantale.leftMulResiduation_eq y z)

/-- The ultrametric quantale `([0, ∞], ≥, 0, max)` as the locale quantale of `ℝ≥0∞ᵒᵈ`. -/
abbrev UltrametricQuantale := LocaleQuantale ℝ≥0∞ᵒᵈ

/-- Exact piecewise formula `y ⇨ᵣ z = if y ≤ z then ⊤ else z` for right lifting in
`UltrametricQuantale`. -/
theorem UltrametricQuantale.rightMulResiduation_eq (y z : UltrametricQuantale) :
    y ⇨ᵣ z = if y ≤ z then ⊤ else z := by
  rw [LocaleQuantale.rightMulResiduation_eq]
  split_ifs with h
  · exact LocaleQuantale.ext (himp_eq_top_iff.mpr h)
  · apply LocaleQuantale.ext
    change (if y.val ≤ z.val then ⊤ else z.val) = z.val
    split_ifs with h'
    · exact absurd h' h
    · rfl

/-- Exact piecewise formula `x ⇨ₗ z = if x ≤ z then ⊤ else z` for right extension in
`UltrametricQuantale`. -/
theorem UltrametricQuantale.leftMulResiduation_eq (x z : UltrametricQuantale) :
    x ⇨ₗ z = if x ≤ z then ⊤ else z :=
  (leftMulResiduation_eq_rightMulResiduation x z).trans
    (UltrametricQuantale.rightMulResiduation_eq x z)

end LocaleAndUltrametricQuantale

section FreePowersetQuantale

open scoped Pointwise

/-- The power set `Set M` of any monoid `M` forms a unital quantale under pointwise
multiplication. -/
theorem freeQuantale_isQuantale (M : Type*) [Monoid M] : IsQuantale (Set M) := Set.isQuantale

/-- The monoid unit of the free powerset quantale `Set M` is the singleton `{1}`. -/
theorem freeQuantale_one_def (M : Type*) [Monoid M] : (1 : Set M) = {1} := rfl

/-- Multiplication in the free powerset quantale `Set M` is pointwise product
`Set.image2 (· * ·)`. -/
theorem freeQuantale_mul_def (M : Type*) [Monoid M] (A B : Set M) :
    A * B = Set.image2 (· * ·) A B := rfl

/-- Explicit formula `X ⇨ₗ Z = {y : M | ∀ x ∈ X, y * x ∈ Z}` for right extension in `Set M`. -/
theorem freeQuantale_leftMulResiduation (M : Type*) [Monoid M] (X Z : Set M) :
    X ⇨ₗ Z = {y : M | ∀ x ∈ X, y * x ∈ Z} :=
  eq_of_forall_le_iff fun Y ↦ by
    rw [Quantale.le_leftMulResiduation_iff]
    refine ⟨fun h _ hy x hx ↦ h (Set.mul_mem_mul hy hx), ?_⟩
    rintro h _ ⟨y, hy, x, hx, rfl⟩
    exact h hy x hx

/-- Explicit formula `Y ⇨ᵣ Z = {x : M | ∀ y ∈ Y, y * x ∈ Z}` for right lifting in `Set M`. -/
theorem freeQuantale_rightMulResiduation (M : Type*) [Monoid M] (Y Z : Set M) :
    Y ⇨ᵣ Z = {x : M | ∀ y ∈ Y, y * x ∈ Z} :=
  eq_of_forall_le_iff fun X ↦ by
    rw [Quantale.le_rightMulResiduation_iff]
    refine ⟨fun h _ hx y hy ↦ h (Set.mul_mem_mul hy hx), ?_⟩
    rintro h _ ⟨y, hy, x, hx, rfl⟩
    exact h hx y hy

end FreePowersetQuantale

section BinaryRelationQuantale

/-- The unital quantale `(𝒫(A × A), ⊆, I_A, ∘)` of binary relations on a type `A`. -/
@[ext]
structure RelQuantale (A : Type*) where
  /-- Underlying binary relation viewed as a subset of `A × A`. -/
  val : Set (A × A)

/-- Complete lattice structure on `RelQuantale A` under inclusion of relations. -/
noncomputable instance RelQuantale.instCompleteLattice (A : Type*) :
    CompleteLattice (RelQuantale A) :=
  (⟨RelQuantale.val, RelQuantale.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
    RelQuantale A ≃ Set (A × A)).completeLattice

private lemma RelQuantale.val_sSup {A : Type*} (𝒮 : Set (RelQuantale A)) :
    (sSup 𝒮).val = ⨆ S ∈ 𝒮, S.val := rfl

private lemma RelQuantale.val_iSup {A : Type*} {ι : Sort*} (f : ι → RelQuantale A) :
    (⨆ i, f i).val = ⨆ i, (f i).val := by
  rw [iSup, RelQuantale.val_sSup, iSup_range]

private lemma RelQuantale.mem_sSup_iff {A : Type*} (𝒮 : Set (RelQuantale A)) (p : A × A) :
    p ∈ (sSup 𝒮).val ↔ ∃ S ∈ 𝒮, p ∈ S.val := by
  rw [RelQuantale.val_sSup]; simp only [Set.iSup_eq_iUnion, Set.mem_iUnion, exists_prop]

private lemma RelQuantale.mem_iSup_iff {A : Type*} {ι : Sort*} (f : ι → RelQuantale A)
    (p : A × A) : p ∈ (⨆ i, f i).val ↔ ∃ i, p ∈ (f i).val := by
  rw [RelQuantale.val_iSup]; simp only [Set.iSup_eq_iUnion, Set.mem_iUnion]

/-- Inclusion characterization `R ≤ S ↔ R.val ⊆ S.val` in `RelQuantale A`. -/
@[simp, grind =] theorem RelQuantale.le_iff {A : Type*} (R S : RelQuantale A) :
    R ≤ S ↔ R.val ⊆ S.val :=
  Iff.rfl

/-- Monoid structure on `RelQuantale A` with the diagonal relation as `1` and relational
composition `(R * S)(a, c) ↔ ∃ b, (b, c) ∈ R ∧ (a, b) ∈ S`. -/
instance RelQuantale.instMonoid (A : Type*) : Monoid (RelQuantale A) where
  one := ⟨{p : A × A | p.1 = p.2}⟩
  mul R S := ⟨{p : A × A | ∃ b : A, (b, p.2) ∈ R.val ∧ (p.1, b) ∈ S.val}⟩
  mul_assoc R S T := RelQuantale.ext <| Set.ext fun ⟨a, d⟩ ↦
    ⟨fun ⟨c, ⟨b, hR, hS⟩, hT⟩ ↦ ⟨b, hR, c, hS, hT⟩,
      fun ⟨b, hR, c, hS, hT⟩ ↦ ⟨c, ⟨b, hR, hS⟩, hT⟩⟩
  one_mul R := RelQuantale.ext <| Set.ext fun ⟨a, c⟩ ↦
    ⟨fun ⟨b, (hbc : b = c), hab⟩ ↦ hbc ▸ hab, fun hac ↦ ⟨c, rfl, hac⟩⟩
  mul_one R := RelQuantale.ext <| Set.ext fun ⟨a, c⟩ ↦
    ⟨fun ⟨b, hbc, (hab : a = b)⟩ ↦ hab.symm ▸ hbc, fun hac ↦ ⟨a, hac, rfl⟩⟩

/-- Membership characterization for the identity relation `(1 : RelQuantale A)`. -/
@[simp, grind =] theorem RelQuantale.mem_one_iff {A : Type*} (p : A × A) :
    p ∈ (1 : RelQuantale A).val ↔ p.1 = p.2 :=
  Iff.rfl

/-- Membership characterization `(a, c) ∈ (R * S).val ↔ ∃ b, (b, c) ∈ R.val ∧ (a, b) ∈ S.val`
for relational composition in `RelQuantale A`. -/
@[simp, grind =] theorem RelQuantale.mem_mul_iff {A : Type*} (R S : RelQuantale A) (a c : A) :
    (a, c) ∈ (R * S).val ↔ ∃ b : A, (b, c) ∈ R.val ∧ (a, b) ∈ S.val :=
  Iff.rfl

/-- Binary relations on `A` form a unital quantale under inclusion and relational composition. -/
instance RelQuantale.instIsQuantale (A : Type*) : IsQuantale (RelQuantale A) where
  mul_sSup_distrib R 𝒮 := RelQuantale.ext <| Set.ext fun ⟨a, c⟩ ↦ by
    simp only [RelQuantale.mem_mul_iff, RelQuantale.mem_sSup_iff, RelQuantale.mem_iSup_iff,
      exists_prop]
    exact ⟨fun ⟨b, hR, S, hS, hS'⟩ ↦ ⟨S, hS, b, hR, hS'⟩,
      fun ⟨S, hS, b, hR, hS'⟩ ↦ ⟨b, hR, S, hS, hS'⟩⟩
  sSup_mul_distrib ℛ S := RelQuantale.ext <| Set.ext fun ⟨a, c⟩ ↦ by
    simp only [RelQuantale.mem_mul_iff, RelQuantale.mem_sSup_iff, RelQuantale.mem_iSup_iff,
      exists_prop]
    exact ⟨fun ⟨b, ⟨R, hR, hR'⟩, hS⟩ ↦ ⟨R, hR, b, hR', hS⟩,
      fun ⟨R, hR, b, hR', hS⟩ ↦ ⟨b, ⟨R, hR, hR'⟩, hS⟩⟩

/-- Membership characterization for right extension `R ⇨ₗ T` in `RelQuantale A`. -/
theorem RelQuantale.mem_leftMulResiduation_iff {A : Type*} (R T : RelQuantale A) (b c : A) :
    (b, c) ∈ (R ⇨ₗ T).val ↔ ∀ a : A, (a, b) ∈ R.val → (a, c) ∈ T.val := by
  have hle : RelQuantale.mk {(b, c)} ≤ R ⇨ₗ T ↔ ∀ a : A, (a, b) ∈ R.val → (a, c) ∈ T.val := by
    rw [Quantale.le_leftMulResiduation_iff, RelQuantale.le_iff]
    refine ⟨fun h a hab ↦ @h (a, c) ⟨b, rfl, hab⟩, ?_⟩
    rintro h ⟨a, y⟩ ⟨z, (hzy : (z, y) ∈ {(b, c)}), hxz⟩
    obtain ⟨rfl, rfl⟩ := Set.mem_singleton_iff.mp hzy
    exact h a hxz
  exact ⟨fun hbc ↦ hle.mp (fun _ hp ↦ (Set.mem_singleton_iff.mp hp) ▸ hbc), fun h ↦ hle.mpr h rfl⟩

/-- Membership characterization for right lifting `S ⇨ᵣ T` in `RelQuantale A`. -/
theorem RelQuantale.mem_rightMulResiduation_iff {A : Type*} (S T : RelQuantale A) (a b : A) :
    (a, b) ∈ (S ⇨ᵣ T).val ↔ ∀ c : A, (b, c) ∈ S.val → (a, c) ∈ T.val := by
  have hle : RelQuantale.mk {(a, b)} ≤ S ⇨ᵣ T ↔ ∀ c : A, (b, c) ∈ S.val → (a, c) ∈ T.val := by
    rw [Quantale.le_rightMulResiduation_iff, RelQuantale.le_iff]
    refine ⟨fun h c hbc ↦ @h (a, c) ⟨b, hbc, rfl⟩, ?_⟩
    rintro h ⟨x, c⟩ ⟨z, hzc, (hxz : (x, z) ∈ {(a, b)})⟩
    obtain ⟨rfl, rfl⟩ := Set.mem_singleton_iff.mp hxz
    exact h c hzc
  exact ⟨fun hab ↦ hle.mp (fun _ hp ↦ (Set.mem_singleton_iff.mp hp) ▸ hab), fun h ↦ hle.mpr h rfl⟩

end BinaryRelationQuantale

end Papers.arxiv_2005_05311
