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

public import PaperLib.Algebra.Hyperstructure.Localization
public import PaperLib.Algebra.Hyperstructure.Massouros
public import PaperLib.Algebra.Hyperstructure.Multiring
public import Mathlib.Algebra.Order.GroupWithZero.Canonical
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Data.ZMod.Basic

/-!
# Hyperfield Foundations, Valuative and Weak Hyperfields, Morphisms, and Extensions

This module formalizes Sections 1.1, 1.2, and 1.4 of Ziqi Liu's paper
*"Finite Hyperfields of Order $n \le 5$"* under standard Lean axioms:

1. **Hyperoperations, hypersums, and the hypergroup bridge (Section 1.1)**: recursive finite
   hypersums `hypersum` matching `haddList` on nonempty lists, `PaperHypergroup` axiomatization,
   equivalence with `AddCanonicalHypergroup`, and the hyperfield axioms on `KrasnerHyperfield`.
2. **Valuative hyperfields (Section 1.1, Remark)**: `ValuativeHyperfield Γ` on `WithZero Γ` for
   any totally ordered abelian group `Γ`, its `KrasnerHyperfield` instance, and a multivaluedness
   witness on `ValuativeHyperfield (Multiplicative ℤ)`.
3. **General weak hyperfields `W(G, e)` (Section 1.1, Example)**: `WeakHyperfieldWithInv G e` on
   `WithZero G` (`e * e = 1`), its `KrasnerHyperfield` structure, and `KrasnerEquiv` comparisons
   with `FullNonzeroHyperfield G` and `WeakHyperfield G` when `|G| ≤ 2`.
4. **Hyperfield homomorphisms, isomorphisms, extensions, and examples (Sections 1.2 & 1.4)**:
   weak `HyperfieldHom`, mutual-inverse `HyperfieldIso` (bijective and strong), Examples
   `\ref{RK}` and `\ref{F2K}`, `IsWeakExtension` and `IsStrongExtension`, counterexamples to the
   literal `"strong"` copy-paste typo in L222, and strong field extensions (`𝔽₂ → 𝔽₄`).
-/

public section

namespace Papers.arxiv_2004_07241

section SharedHelpers

private lemma mul_hadd_zero_of_nonempty {R : Type*} [HyperAdd R] [MulZeroClass R]
    (hne : ∀ y z : R, (HyperAdd.hadd y z).Nonempty) (hz_l : ∀ x : R, HyperAdd.hadd 0 x = {x})
    (y z : R) : (0 * ·) '' HyperAdd.hadd y z = HyperAdd.hadd (0 * y) (0 * z) := by
  rw [zero_mul, zero_mul, hz_l]
  ext w; simp only [Set.mem_image, Set.mem_singleton_iff, zero_mul]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ let ⟨u, hu⟩ := hne y z; ⟨u, hu, h.symm⟩⟩

private lemma hadd_mul_of_comm_mul_hadd {R : Type*} [CommSemigroup R] [HyperAdd R]
    (hmul : ∀ x y z : R, (x * ·) '' HyperAdd.hadd y z = HyperAdd.hadd (x * y) (x * z))
    (x y z : R) : (· * z) '' HyperAdd.hadd x y = HyperAdd.hadd (x * z) (y * z) := by
  rw [(by funext w; exact mul_comm w z : (· * z) = (z * ·)), hmul, mul_comm z x, mul_comm z y]

private lemma hadd_assoc_of_zero_case {H : Type*} [HyperAdd H] [Zero H]
    (hz_l : ∀ x : H, HyperAdd.hadd 0 x = {x}) (hz_r : ∀ x : H, HyperAdd.hadd x 0 = {x})
    {a b c : H} (h : a = 0 ∨ b = 0 ∨ c = 0) :
    haddRight (HyperAdd.hadd a b) c = haddLeft a (HyperAdd.hadd b c) := by
  rcases h with rfl | rfl | rfl
  · rw [hz_l, haddRight_singleton]; ext z; simp [mem_haddLeft_iff, hz_l]
  · rw [hz_r, hz_l, haddRight_singleton, haddLeft_singleton]
  · rw [hz_r, haddLeft_singleton]; ext z; simp [mem_haddRight_iff, hz_r]

private lemma haddLeft_eq_univ_of_mem_univ {H : Type*} [HyperAdd H] (a : H) {b : H}
    (B : Set H) (hb : b ∈ B) (huniv : HyperAdd.hadd a b = Set.univ) : haddLeft a B = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun _ ↦ mem_haddLeft_iff.mpr ⟨b, hb, huniv.symm ▸ trivial⟩

private lemma haddRight_eq_univ_of_mem_univ {H : Type*} [HyperAdd H] (A : Set H) {b : H}
    (c : H) (hb : b ∈ A) (huniv : HyperAdd.hadd b c = Set.univ) : haddRight A c = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun _ ↦ mem_haddRight_iff.mpr ⟨b, hb, huniv.symm ▸ trivial⟩

end SharedHelpers

/-! ### Section 1: Hyperoperations, Hypersums, and Hypergroup Bridge -/

section HypergroupBridge

/-- Right-associated recursive hypersum `x₁ ⊞ (x₂ ⊞ ⋯ ⊞ xₙ)` on a list (`[] ↦ ∅`, `[x] ↦ {x}`).
-/
def hypersum {H : Type*} [HyperAdd H] : List H → Set H
  | [] => ∅
  | [x] => {x}
  | x :: y :: xs => haddLeft x (hypersum (y :: xs))

/-- Definitional expansion of `hypersum`. -/
lemma hypersum_def {H : Type*} [HyperAdd H] (l : List H) :
    hypersum l = match l with
      | [] => ∅ | [x] => {x} | x :: y :: xs => haddLeft x (hypersum (y :: xs)) := by
  cases l with | nil => rfl | cons x xs => cases xs <;> rfl

/-- The hypersum of the empty list is empty. -/
@[simp, grind =] theorem hypersum_nil {H : Type*} [HyperAdd H] :
    hypersum ([] : List H) = ∅ := by rfl
/-- The hypersum of a singleton list `[x]` is `{x}`. -/
@[simp, grind =] theorem hypersum_singleton {H : Type*} [HyperAdd H] (x : H) :
    hypersum [x] = {x} := by rfl
/-- Recursive step of `hypersum` on lists of length at least `2`. -/
@[simp, grind =] theorem hypersum_cons_cons {H : Type*} [HyperAdd H] (x y : H) (xs : List H) :
    hypersum (x :: y :: xs) = haddLeft x (hypersum (y :: xs)) := by rfl
/-- The hypersum of a two-element list `[x, y]` equals `HyperAdd.hadd x y`. -/
theorem hypersum_pair {H : Type*} [HyperAdd H] (x y : H) :
    hypersum [x, y] = HyperAdd.hadd x y := by simp

/-- On every nonempty list, `hypersum` agrees with `haddList`. -/
theorem hypersum_eq_haddList {H : Type*} [HyperAdd H] [Zero H] :
    ∀ {l : List H}, l ≠ [] → hypersum l = haddList l
  | [], h => absurd rfl h
  | [_], _ => by rfl
  | x :: y :: xs, _ => by
    rw [hypersum_cons_cons, haddList_cons_cons, hypersum_eq_haddList (List.cons_ne_nil y xs)]

/-- On every list of length at least `2`, `hypersum` agrees with `haddList`. -/
theorem hypersum_eq_haddList_of_two_le {H : Type*} [HyperAdd H] [Zero H] {l : List H}
    (hl : 2 ≤ l.length) : hypersum l = haddList l :=
  hypersum_eq_haddList (List.ne_nil_of_length_pos (by omega))

/-- Every nonempty list has a nonempty `hypersum` under a total hyperoperation. -/
theorem hypersum_nonempty {H : Type*} [HyperAdd H]
    (htot : Hyperop.IsTotal (HyperAdd.hadd (H := H))) :
    ∀ {l : List H}, l ≠ [] → (hypersum l).Nonempty
  | [], h => absurd rfl h
  | [x], _ => ⟨x, by simp⟩
  | x :: y :: xs, _ => by
    obtain ⟨w, hw⟩ := hypersum_nonempty htot (List.cons_ne_nil y xs)
    obtain ⟨z, hz⟩ := htot x w
    exact ⟨z, mem_haddLeft_iff.mpr ⟨w, hw, hz⟩⟩

/-- The paper's definition of a commutative hypergroup `(G, ⊞, 0)`: a total, associative,
commutative hyperoperation with left scalar identity `0`, unique hyperinverses `-x`, and the
reversibility axiom `x ∈ y ⊞ z ↔ z ∈ x ⊞ (-y)`. -/
structure PaperHypergroup (G : Type*) [HyperAdd G] [Zero G] : Prop where
  /-- Every binary hypersum `x ⊞ y` is nonempty. -/
  total : Hyperop.IsTotal (HyperAdd.hadd (H := G))
  /-- Associativity `(a ⊞ b) ⊞ c = a ⊞ (b ⊞ c)` of hyperaddition. -/
  assoc : Hyperop.IsAssoc (HyperAdd.hadd (H := G))
  /-- Commutativity `a ⊞ b = b ⊞ a` of hyperaddition. -/
  comm : Hyperop.IsComm (HyperAdd.hadd (H := G))
  /-- Left scalar identity `0 ⊞ x = {x}`. -/
  zero_hadd : ∀ x : G, HyperAdd.hadd 0 x = {x}
  /-- Unique hyperinverse `∃! y, 0 ∈ x ⊞ y` for every `x : G`. -/
  existsUnique_neg : ∀ x : G, ∃! y : G, (0 : G) ∈ HyperAdd.hadd x y
  /-- Reversibility `x ∈ y ⊞ z ↔ z ∈ x ⊞ y'` for the hyperinverse `y'` of `y`. -/
  rev : ∀ x y z : G, ∃ y' : G, (0 : G) ∈ HyperAdd.hadd y y' ∧
    (x ∈ HyperAdd.hadd y z ↔ z ∈ HyperAdd.hadd x y')

/-- Definitional characterization of `PaperHypergroup`. -/
theorem paperHypergroup_iff {G : Type*} [HyperAdd G] [Zero G] :
    PaperHypergroup G ↔
      Hyperop.IsTotal (HyperAdd.hadd (H := G)) ∧ Hyperop.IsAssoc (HyperAdd.hadd (H := G)) ∧
      Hyperop.IsComm (HyperAdd.hadd (H := G)) ∧ (∀ x : G, HyperAdd.hadd 0 x = {x}) ∧
      (∀ x : G, ∃! y : G, (0 : G) ∈ HyperAdd.hadd x y) ∧
      (∀ x y z : G, ∃ y' : G, (0 : G) ∈ HyperAdd.hadd y y' ∧
        (x ∈ HyperAdd.hadd y z ↔ z ∈ HyperAdd.hadd x y')) :=
  ⟨fun h ↦ ⟨h.total, h.assoc, h.comm, h.zero_hadd, h.existsUnique_neg, h.rev⟩,
    fun ⟨ht, ha, hc, hz, heu, hr⟩ ↦ ⟨ht, ha, hc, hz, heu, hr⟩⟩

/-- Every `AddCanonicalHypergroup` satisfies `PaperHypergroup`. -/
theorem addCanonicalHypergroup_paperHypergroup (G : Type*) [AddCanonicalHypergroup G] :
    PaperHypergroup G where
  total := Polygroup.hadd_nonempty
  assoc := Polygroup.hadd_assoc
  comm := AddCanonicalHypergroup.hadd_comm
  zero_hadd := Polygroup.zero_hadd
  existsUnique_neg x := ⟨-x, Polygroup.zero_mem_hadd_neg x, fun _ hy ↦
    Polygroup.zero_mem_hadd_iff.mp hy⟩
  rev x y z := by
    refine ⟨-y, Polygroup.zero_mem_hadd_neg y, fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [AddCanonicalHypergroup.hadd_comm]; exact (Polygroup.mem_hadd_rev h).2
    · rw [AddCanonicalHypergroup.hadd_comm]
      have hx := (Polygroup.mem_hadd_rev h).1; rwa [neg_neg] at hx

/-- Any `[HyperAdd G] [Zero G]` satisfying `PaperHypergroup` yields an `AddCanonicalHypergroup`
whose negation is the unique hyperinverse. -/
@[instance_reducible]
noncomputable def PaperHypergroup.toAddCanonicalHypergroup {G : Type*} [HyperAdd G] [Zero G]
    (h : PaperHypergroup G) : AddCanonicalHypergroup G where
  hadd_nonempty := h.total
  hadd_assoc := h.assoc
  zero_hadd := h.zero_hadd
  hadd_zero x := (h.comm x 0).trans (h.zero_hadd x)
  neg x := (h.existsUnique_neg x).choose
  mem_hadd_rev {x y z} hz := by
    rcases h.rev z y x with ⟨y', hy', hiff₁⟩
    rcases h.rev z x y with ⟨x', hx', hiff₂⟩
    have hy_eq := (h.existsUnique_neg y).choose_spec.2 y' hy'
    have hx_eq := (h.existsUnique_neg x).choose_spec.2 x' hx'
    exact ⟨hy_eq ▸ hiff₁.mp ((h.comm x y) ▸ hz), hx_eq ▸ (h.comm _ z ▸ hiff₂.mp hz)⟩
  hadd_comm := h.comm

/-- The negation constructed by `PaperHypergroup.toAddCanonicalHypergroup` is a hyperinverse of
`x`. -/
theorem PaperHypergroup.toAddCanonicalHypergroup_neg_spec {G : Type*} [HyperAdd G] [Zero G]
    (h : PaperHypergroup G) (x : G) :
    (0 : G) ∈ HyperAdd.hadd x (@Neg.neg G h.toAddCanonicalHypergroup.toNeg x) :=
  (h.existsUnique_neg x).choose_spec.1

/-- Any `y` satisfying `0 ∈ x ⊞ y` equals the negation from
`PaperHypergroup.toAddCanonicalHypergroup`. -/
theorem PaperHypergroup.toAddCanonicalHypergroup_neg_eq {G : Type*} [HyperAdd G] [Zero G]
    (h : PaperHypergroup G) {x y : G} (hy : (0 : G) ∈ HyperAdd.hadd x y) :
    @Neg.neg G h.toAddCanonicalHypergroup.toNeg x = y :=
  ((h.existsUnique_neg x).choose_spec.2 y hy).symm

/-- Every `CommKrasnerHyperring` satisfies `PaperHypergroup`. -/
theorem commKrasnerHyperring_paperHypergroup (R : Type*) [CommKrasnerHyperring R] :
    PaperHypergroup R := addCanonicalHypergroup_paperHypergroup R

/-- In any `KrasnerHyperfield`, `0 ≠ 1`. -/
theorem krasnerHyperfield_zero_ne_one (F : Type*) [KrasnerHyperfield F] : (0 : F) ≠ 1 :=
  zero_ne_one

/-- In any `KrasnerHyperfield`, every nonzero element has a multiplicative inverse. -/
theorem krasnerHyperfield_exists_mul_inv (F : Type*) [KrasnerHyperfield F] {x : F}
    (hx : x ≠ 0) : ∃ y : F, x * y = 1 := ⟨x⁻¹, mul_inv_cancel₀ hx⟩

/-- A `CommKrasnerHyperring` with `0 ≠ 1` and multiplicative inverses for all nonzero elements
forms a `KrasnerHyperfield`. -/
@[instance_reducible]
noncomputable def krasnerHyperfieldOfCommKrasnerHyperring {R : Type*} [CommKrasnerHyperring R]
    (h01 : (0 : R) ≠ 1) (hinv : ∀ x : R, x ≠ 0 → ∃ y : R, x * y = 1) :
    KrasnerHyperfield R :=
  let _ : Nontrivial R := ⟨⟨0, 1, h01⟩⟩
  Multiring.toKrasnerHyperfield fun x hx ↦
    let ⟨y, hy⟩ := hinv x hx; ⟨⟨x, y, hy, (mul_comm y x).trans hy⟩, rfl⟩

end HypergroupBridge

/-! ### Section 2: Valuative Hyperfields -/

/-- Wrapper equipping `WithZero Γ` with the valuative hyperfield structure associated to a
totally ordered abelian group `Γ`. -/
@[ext] structure ValuativeHyperfield (Γ : Type*) where
  /-- Underlying value in `WithZero Γ`. -/
  val : WithZero Γ

namespace ValuativeHyperfield

section EquivAndOps
variable {Γ : Type*}

/-- Canonical bijection `ValuativeHyperfield Γ ≃ WithZero Γ`. -/
def equiv : ValuativeHyperfield Γ ≃ WithZero Γ :=
  ⟨ValuativeHyperfield.val, ValuativeHyperfield.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Forward evaluation of `ValuativeHyperfield.equiv`. -/
@[simp, grind =] theorem equiv_apply (x : ValuativeHyperfield Γ) : equiv x = x.val := by rfl
/-- Inverse evaluation of `ValuativeHyperfield.equiv`. -/
@[simp, grind =] theorem equiv_symm_apply (a : WithZero Γ) : equiv.symm a = ⟨a⟩ := by rfl

/-- Canonical bijection `ValuativeHyperfield Γ ≃ Option Γ`. -/
def equivOption : ValuativeHyperfield Γ ≃ Option Γ where
  toFun x := WithZero.recZeroCoe none some x.val
  invFun o := ⟨Option.elim o 0 WithZero.coe⟩
  left_inv x := by cases x with | mk v => induction v using WithZero.recZeroCoe <;> rfl
  right_inv o := by cases o <;> rfl

/-- Zero element of `ValuativeHyperfield Γ`. -/
instance instZero : Zero (ValuativeHyperfield Γ) := ⟨⟨0⟩⟩
/-- Multiplicative identity of `ValuativeHyperfield Γ`. -/
instance instOne [One Γ] : One (ValuativeHyperfield Γ) := ⟨⟨1⟩⟩
/-- Self-inverse negation `-x = x` on `ValuativeHyperfield Γ`. -/
instance instNeg : Neg (ValuativeHyperfield Γ) := ⟨fun x ↦ x⟩
/-- Multiplicative inversion on `ValuativeHyperfield Γ`. -/
instance instInv [Inv Γ] : Inv (ValuativeHyperfield Γ) := ⟨fun x ↦ ⟨x.val⁻¹⟩⟩
/-- Division on `ValuativeHyperfield Γ`. -/
instance instDiv [Div Γ] : Div (ValuativeHyperfield Γ) := ⟨fun x y ↦ ⟨x.val / y.val⟩⟩
/-- Multiplication on `ValuativeHyperfield Γ`. -/
instance instMul [Mul Γ] : Mul (ValuativeHyperfield Γ) := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩

/-- `ValuativeHyperfield Γ` is nontrivial whenever `One Γ` holds. -/
instance instNontrivial [One Γ] : Nontrivial (ValuativeHyperfield Γ) :=
  ⟨⟨0, 1, fun h ↦ WithZero.zero_ne_coe (congrArg ValuativeHyperfield.val h)⟩⟩

/-- Forward evaluation of `ValuativeHyperfield.equivOption` at `0`. -/
@[simp, grind =] theorem equivOption_zero (Γ : Type*) :
    equivOption (0 : ValuativeHyperfield Γ) = none := by rfl
/-- Forward evaluation of `ValuativeHyperfield.equivOption` at a nonzero element. -/
@[simp, grind =] theorem equivOption_coe (g : Γ) :
    equivOption (⟨(g : WithZero Γ)⟩ : ValuativeHyperfield Γ) = some g := by rfl

/-- Underlying value of `0 : ValuativeHyperfield Γ`. -/
@[simp, grind =] theorem val_zero : (0 : ValuativeHyperfield Γ).val = 0 := by rfl
/-- Underlying value of `1 : ValuativeHyperfield Γ`. -/
@[simp, grind =] theorem val_one [One Γ] : (1 : ValuativeHyperfield Γ).val = 1 := by rfl
/-- Self-inverse negation `-x = x` on `ValuativeHyperfield Γ`. -/
@[simp, grind =] theorem neg_eq_self (x : ValuativeHyperfield Γ) : -x = x := by rfl
/-- Underlying value of `-x` in `ValuativeHyperfield Γ`. -/
@[grind =] theorem val_neg (x : ValuativeHyperfield Γ) : (-x).val = x.val := by rfl
/-- Underlying value of `x⁻¹` in `ValuativeHyperfield Γ`. -/
@[simp, grind =] theorem val_inv [Inv Γ] (x : ValuativeHyperfield Γ) : x⁻¹.val = x.val⁻¹ := by rfl
/-- Underlying value of `x / y` in `ValuativeHyperfield Γ`. -/
@[simp, grind =] theorem val_div [Div Γ] (x y : ValuativeHyperfield Γ) :
    (x / y).val = x.val / y.val := by rfl
/-- Underlying value of `x * y` in `ValuativeHyperfield Γ`. -/
@[simp, grind =] theorem val_mul [Mul Γ] (x y : ValuativeHyperfield Γ) :
    (x * y).val = x.val * y.val := by rfl

/-- Wrapping `0 : WithZero Γ` yields `0 : ValuativeHyperfield Γ`. -/
@[simp, grind =] theorem mk_zero : (⟨0⟩ : ValuativeHyperfield Γ) = 0 := by rfl
/-- Wrapping `1 : WithZero Γ` yields `1 : ValuativeHyperfield Γ`. -/
@[simp, grind =] theorem mk_one [One Γ] : (⟨1⟩ : ValuativeHyperfield Γ) = 1 := by rfl
/-- Wrapping `a⁻¹` yields `⟨a⟩⁻¹` in `ValuativeHyperfield Γ`. -/
@[simp, grind =] theorem mk_inv [Inv Γ] (a : WithZero Γ) :
    (⟨a⁻¹⟩ : ValuativeHyperfield Γ) = ⟨a⟩⁻¹ := by rfl
/-- Wrapping `a / b` yields `⟨a⟩ / ⟨b⟩` in `ValuativeHyperfield Γ`. -/
@[simp, grind =] theorem mk_div [Div Γ] (a b : WithZero Γ) :
    (⟨a / b⟩ : ValuativeHyperfield Γ) = ⟨a⟩ / ⟨b⟩ := by rfl
/-- Wrapping `a * b` yields `⟨a⟩ * ⟨b⟩` in `ValuativeHyperfield Γ`. -/
@[simp, grind =] theorem mk_mul [Mul Γ] (a b : WithZero Γ) :
    (⟨a * b⟩ : ValuativeHyperfield Γ) = ⟨a⟩ * ⟨b⟩ := by rfl

/-- `CommGroupWithZero` instance on `ValuativeHyperfield Γ` inherited from `WithZero Γ`. -/
instance instCommGroupWithZero [CommGroup Γ] : CommGroupWithZero (ValuativeHyperfield Γ) where
  mul_assoc a b c := ValuativeHyperfield.ext (mul_assoc a.val b.val c.val)
  one_mul a := ValuativeHyperfield.ext (one_mul a.val)
  mul_one a := ValuativeHyperfield.ext (mul_one a.val)
  npow n a := ⟨a.val ^ n⟩
  npow_zero a := ValuativeHyperfield.ext (pow_zero a.val)
  npow_succ n a := ValuativeHyperfield.ext (pow_succ a.val n)
  mul_comm a b := ValuativeHyperfield.ext (mul_comm a.val b.val)
  zero_mul a := ValuativeHyperfield.ext (zero_mul a.val)
  mul_zero a := ValuativeHyperfield.ext (mul_zero a.val)
  div_eq_mul_inv a b := ValuativeHyperfield.ext (div_eq_mul_inv a.val b.val)
  zpow n a := ⟨a.val ^ n⟩
  zpow_zero' a := ValuativeHyperfield.ext (DivInvMonoid.zpow_zero' a.val)
  zpow_succ' n a := ValuativeHyperfield.ext (DivInvMonoid.zpow_succ' n a.val)
  zpow_neg' n a := ValuativeHyperfield.ext (DivInvMonoid.zpow_neg' n a.val)
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg ValuativeHyperfield.val h)⟩
  inv_zero := ValuativeHyperfield.ext inv_zero
  mul_inv_cancel _ ha :=
    ValuativeHyperfield.ext (mul_inv_cancel₀ (fun h ↦ ha (ValuativeHyperfield.ext h)))

end EquivAndOps

section HyperAddAPI
variable {Γ : Type*} [LinearOrder Γ]

/-- Valuative hyperaddition on `ValuativeHyperfield Γ`: `x ⊞ x = {z | z.val ≤ x.val}` and
`x ⊞ y = {⟨max x.val y.val⟩}` for `x ≠ y`. -/
instance instHyperAdd : HyperAdd (ValuativeHyperfield Γ) where
  hadd x y := {z | (x = y ∧ z.val ≤ x.val) ∨ (x ≠ y ∧ z.val = max x.val y.val)}

/-- Definitional unfolding of `HyperAdd.hadd` on `ValuativeHyperfield Γ`. -/
lemma hadd_def (x y : ValuativeHyperfield Γ) :
    HyperAdd.hadd x y =
      {z | (x = y ∧ z.val ≤ x.val) ∨ (x ≠ y ∧ z.val = max x.val y.val)} := by rfl

/-- Membership characterization for `HyperAdd.hadd` on `ValuativeHyperfield Γ`. -/
@[simp, grind =] theorem mem_hadd_iff {x y z : ValuativeHyperfield Γ} :
    z ∈ HyperAdd.hadd x y ↔
      (x = y ∧ z.val ≤ x.val) ∨ (x ≠ y ∧ z.val = max x.val y.val) := by rfl

/-- Symmetric ultrametric characterization: `z ∈ x ⊞ y` iff each element is at most the maximum
of the other two. -/
theorem mem_hadd_iff_max {x y z : ValuativeHyperfield Γ} :
    z ∈ HyperAdd.hadd x y ↔
      x.val ≤ max y.val z.val ∧ y.val ≤ max x.val z.val ∧ z.val ≤ max x.val y.val := by
  rw [mem_hadd_iff]
  rcases lt_trichotomy x.val y.val with hxy | hxy | hyx
  · have hne : x ≠ y := fun h ↦ hxy.ne (congrArg ValuativeHyperfield.val h)
    have hmax : max x.val y.val = y.val := max_eq_right hxy.le
    refine ⟨?_, ?_⟩
    · rintro (⟨h, _⟩ | ⟨_, hz⟩)
      · exact (hne h).elim
      · rw [hz, hmax]; exact ⟨le_max_of_le_left hxy.le, le_max_right _ _, le_rfl⟩
    · rintro ⟨_, hy, hz⟩
      exact .inr ⟨hne, hmax.symm ▸ le_antisymm (hmax ▸ hz)
        ((le_max_iff.mp hy).resolve_left hxy.not_ge)⟩
  · obtain rfl : x = y := ValuativeHyperfield.ext hxy
    simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false, max_self]
    exact ⟨fun hz ↦ ⟨le_max_left _ _, le_max_left _ _, hz⟩, fun ⟨_, _, hz⟩ ↦ hz⟩
  · have hne : x ≠ y := fun h ↦ hyx.ne' (congrArg ValuativeHyperfield.val h)
    have hmax : max x.val y.val = x.val := max_eq_left hyx.le
    refine ⟨?_, ?_⟩
    · rintro (⟨h, _⟩ | ⟨_, hz⟩)
      · exact (hne h).elim
      · rw [hz, hmax]; exact ⟨le_max_right _ _, le_max_of_le_right hyx.le, le_rfl⟩
    · rintro ⟨hx, _, hz⟩
      exact .inr ⟨hne, hmax.symm ▸ le_antisymm (hmax ▸ hz)
        ((le_max_iff.mp hx).resolve_left hyx.not_ge)⟩

/-- Diagonal hyperaddition `x ⊞ x = {z | z.val ≤ x.val}`. -/
theorem hadd_self (x : ValuativeHyperfield Γ) :
    HyperAdd.hadd x x = {z | z.val ≤ x.val} := by ext z; simp

/-- Off-diagonal hyperaddition `x ⊞ y = {⟨max x.val y.val⟩}` for `x ≠ y`. -/
theorem hadd_of_ne {x y : ValuativeHyperfield Γ} (hne : x ≠ y) :
    HyperAdd.hadd x y = {⟨max x.val y.val⟩} := by
  ext z; simp [hne, ValuativeHyperfield.ext_iff]

/-- Hyperaddition when `x.val < y.val`: `x ⊞ y = {y}`. -/
theorem hadd_of_lt {x y : ValuativeHyperfield Γ} (hlt : x.val < y.val) :
    HyperAdd.hadd x y = {y} := by
  rw [hadd_of_ne (fun h ↦ hlt.ne (congrArg ValuativeHyperfield.val h)), max_eq_right hlt.le]

/-- Hyperaddition when `y.val < x.val`: `x ⊞ y = {x}`. -/
theorem hadd_of_gt {x y : ValuativeHyperfield Γ} (hgt : y.val < x.val) :
    HyperAdd.hadd x y = {x} := by
  rw [hadd_of_ne (fun h ↦ hgt.ne' (congrArg ValuativeHyperfield.val h)), max_eq_left hgt.le]

/-- Left scalar identity `0 ⊞ x = {x}` in `ValuativeHyperfield Γ`. -/
theorem zero_hadd (x : ValuativeHyperfield Γ) : HyperAdd.hadd 0 x = {x} := by
  ext z; by_cases hx : x = 0
  · subst hx; simp [ValuativeHyperfield.ext_iff]
  · rw [hadd_of_ne (Ne.symm hx), val_zero, max_eq_right zero_le, Set.mem_singleton_iff]

/-- Right scalar identity `x ⊞ 0 = {x}` in `ValuativeHyperfield Γ`. -/
theorem hadd_zero (x : ValuativeHyperfield Γ) : HyperAdd.hadd x 0 = {x} := by
  ext z; by_cases hx : x = 0
  · subst hx; simp [ValuativeHyperfield.ext_iff]
  · rw [hadd_of_ne hx, val_zero, max_eq_left zero_le, Set.mem_singleton_iff]

/-- Commutativity of hyperaddition on `ValuativeHyperfield Γ`. -/
theorem hadd_comm (x y : ValuativeHyperfield Γ) :
    HyperAdd.hadd x y = HyperAdd.hadd y x := by
  ext z; simp only [mem_hadd_iff_max, max_comm x.val y.val]; tauto

/-- Nonemptiness of every binary hypersum on `ValuativeHyperfield Γ`. -/
theorem hadd_nonempty (x y : ValuativeHyperfield Γ) : (HyperAdd.hadd x y).Nonempty := by
  by_cases h : x = y
  · subst h; exact ⟨0, by simp⟩
  · exact ⟨⟨max x.val y.val⟩, by rw [hadd_of_ne h]; rfl⟩

private lemma le_max_min_of_le {α : Type*} [LinearOrder α] {x y m : α}
    (h : x ≤ max y m) : x ≤ max y (min (max x y) m) := by
  rcases lt_or_ge y x with hyx | hxy
  · exact le_max_of_le_right (le_min (le_max_left x y) ((le_max_iff.mp h).resolve_left hyx.not_ge))
  · exact le_max_of_le_left hxy

private lemma mem_haddRight_iff_max {a b c w : ValuativeHyperfield Γ} :
    w ∈ haddRight (HyperAdd.hadd a b) c ↔
      a.val ≤ max b.val (max c.val w.val) ∧ b.val ≤ max a.val (max c.val w.val) ∧
      c.val ≤ max (max a.val b.val) w.val ∧ w.val ≤ max (max a.val b.val) c.val := by
  rw [mem_haddRight_iff]; constructor
  · rintro ⟨u, hu, hw⟩
    rcases mem_hadd_iff_max.mp hu with ⟨ha, hb, huab⟩
    rcases mem_hadd_iff_max.mp hw with ⟨hucw, hc, hwuc⟩
    exact ⟨ha.trans (max_le_max_left _ hucw), hb.trans (max_le_max_left _ hucw),
      hc.trans (max_le_max_right _ huab), hwuc.trans (max_le_max_right _ huab)⟩
  · rintro ⟨ha, hb, hc, hw⟩
    refine ⟨⟨min (max a.val b.val) (max c.val w.val)⟩, ?_, ?_⟩
    · refine mem_hadd_iff_max.mpr ⟨le_max_min_of_le ha, ?_, min_le_left _ _⟩
      have hb' := le_max_min_of_le hb; rwa [max_comm b.val a.val] at hb'
    · refine mem_hadd_iff_max.mpr ⟨min_le_right _ _, ?_, ?_⟩
      · have hc' := le_max_min_of_le (max_comm (max a.val b.val) w.val ▸ hc)
        rwa [max_comm w.val _, min_comm] at hc'
      · have hw' := le_max_min_of_le (max_comm (max a.val b.val) c.val ▸ hw)
        rwa [max_comm c.val _, min_comm, max_comm w.val c.val] at hw'

/-- Associativity of hyperaddition on `ValuativeHyperfield Γ`. -/
theorem hadd_assoc (a b c : ValuativeHyperfield Γ) :
    haddRight (HyperAdd.hadd a b) c = haddLeft a (HyperAdd.hadd b c) := by
  ext w
  have hl : w ∈ haddLeft a (HyperAdd.hadd b c) ↔ w ∈ haddRight (HyperAdd.hadd b c) a := by
    simp only [mem_haddLeft_iff, mem_haddRight_iff, hadd_comm a]
  rw [hl, mem_haddRight_iff_max, mem_haddRight_iff_max]; constructor
  · rintro ⟨ha, hb, hc, hw⟩
    exact ⟨hb.trans (le_of_eq (by ac_rfl)), hc.trans (le_of_eq (by ac_rfl)),
      ha.trans (le_of_eq (by ac_rfl)), hw.trans (le_of_eq (by ac_rfl))⟩
  · rintro ⟨hb, hc, ha, hw⟩
    exact ⟨ha.trans (le_of_eq (by ac_rfl)), hb.trans (le_of_eq (by ac_rfl)),
      hc.trans (le_of_eq (by ac_rfl)), hw.trans (le_of_eq (by ac_rfl))⟩

/-- Reversibility of hyperaddition on `ValuativeHyperfield Γ`. -/
theorem mem_hadd_rev {x y z : ValuativeHyperfield Γ} (hz : z ∈ HyperAdd.hadd x y) :
    x ∈ HyperAdd.hadd z (-y) ∧ y ∈ HyperAdd.hadd (-x) z := by
  simp only [neg_eq_self]
  rcases mem_hadd_iff_max.mp hz with ⟨hx, hy, hzm⟩
  exact ⟨mem_hadd_iff_max.mpr ⟨max_comm x.val y.val ▸ hzm, max_comm x.val z.val ▸ hy,
      max_comm y.val z.val ▸ hx⟩,
    mem_hadd_iff_max.mpr ⟨max_comm y.val z.val ▸ hx, hzm, hy⟩⟩

end HyperAddAPI

section HyperfieldInstance
variable {Γ : Type*} [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]

/-- Left distributivity of multiplication over hyperaddition on `ValuativeHyperfield Γ`. -/
theorem mul_hadd (x y z : ValuativeHyperfield Γ) :
    (x * ·) '' HyperAdd.hadd y z = HyperAdd.hadd (x * y) (x * z) := by
  by_cases hx : x = 0
  · subst hx; exact mul_hadd_zero_of_nonempty hadd_nonempty zero_hadd y z
  have hxval : x.val ≠ 0 := fun h ↦ hx (ValuativeHyperfield.ext h)
  have hx_mono : Monotone (x.val * ·) := fun _ _ h ↦ mul_le_mul_of_nonneg_left h zero_le
  have hinv_mono : Monotone (x⁻¹.val * ·) := fun _ _ h ↦ mul_le_mul_of_nonneg_left h zero_le
  ext w; constructor
  · rintro ⟨u, hu, rfl⟩
    rcases mem_hadd_iff_max.mp hu with ⟨hyu, hzu, huyz⟩
    refine mem_hadd_iff_max.mpr ⟨?_, ?_, ?_⟩
    · simpa only [val_mul, hx_mono.map_max] using hx_mono hyu
    · simpa only [val_mul, hx_mono.map_max] using hx_mono hzu
    · simpa only [val_mul, hx_mono.map_max] using hx_mono huyz
  · intro hw
    refine ⟨x⁻¹ * w, ?_, mul_inv_cancel_left₀ hx w⟩
    rcases mem_hadd_iff_max.mp hw with ⟨hxy, hxz, hwxyz⟩
    refine mem_hadd_iff_max.mpr ⟨?_, ?_, ?_⟩
    · have h : x⁻¹.val * (x * y).val ≤ x⁻¹.val * max (x * z).val w.val := hinv_mono hxy
      rw [hinv_mono.map_max] at h
      simpa only [val_mul, val_inv, inv_mul_cancel_left₀ hxval] using h
    · have h : x⁻¹.val * (x * z).val ≤ x⁻¹.val * max (x * y).val w.val := hinv_mono hxz
      rw [hinv_mono.map_max] at h
      simpa only [val_mul, val_inv, inv_mul_cancel_left₀ hxval] using h
    · have h : x⁻¹.val * w.val ≤ x⁻¹.val * max (x * y).val (x * z).val := hinv_mono hwxyz
      rw [hinv_mono.map_max] at h
      simpa only [val_mul, val_inv, inv_mul_cancel_left₀ hxval] using h

/-- Right distributivity of multiplication over hyperaddition on `ValuativeHyperfield Γ`. -/
theorem hadd_mul (x y z : ValuativeHyperfield Γ) :
    (· * z) '' HyperAdd.hadd x y = HyperAdd.hadd (x * z) (y * z) :=
  hadd_mul_of_comm_mul_hadd mul_hadd x y z

/-- Every totally ordered commutative group `Γ` defines a `KrasnerHyperfield` on
`ValuativeHyperfield Γ`. -/
instance instKrasnerHyperfield : KrasnerHyperfield (ValuativeHyperfield Γ) where
  hadd_nonempty := hadd_nonempty; hadd_assoc := hadd_assoc
  zero_hadd := zero_hadd; hadd_zero := hadd_zero
  mem_hadd_rev := mem_hadd_rev; hadd_comm := hadd_comm
  mul_hadd := mul_hadd; hadd_mul := hadd_mul

/-- Non-vacuity and genuine multivaluedness witness on `ValuativeHyperfield (Multiplicative ℤ)`:
it is nontrivial, and `1 ⊞ 1` contains both `0` and `1`. -/
theorem int_witness :
    Nontrivial (ValuativeHyperfield (Multiplicative ℤ)) ∧
      (0 : ValuativeHyperfield (Multiplicative ℤ)) ∈
        HyperAdd.hadd (1 : ValuativeHyperfield (Multiplicative ℤ)) 1 ∧
      (1 : ValuativeHyperfield (Multiplicative ℤ)) ∈
        HyperAdd.hadd (1 : ValuativeHyperfield (Multiplicative ℤ)) 1 :=
  ⟨inferInstance, by simp, by simp⟩

end HyperfieldInstance

end ValuativeHyperfield

/-! ### Section 3: General Weak Hyperfields `W(G, e)` -/

/-- Wrapper equipping `WithZero G` with Liu's weak hyperfield `W(G, e)` for an abelian group `G`
and parameter `e : G` (`e * e = 1`), where `-x = e * x` on `G`, `x ⊞ (-x) = Set.univ`, and
`x ⊞ y = {z | z ≠ 0}` for nonzero `y ≠ -x`. -/
@[ext] structure WeakHyperfieldWithInv (G : Type*) (e : G) where
  /-- Underlying value in `WithZero G`. -/
  val : WithZero G

namespace WeakHyperfieldWithInv

section EquivAndCard
variable {G : Type*} {e : G}

/-- Canonical bijection `WeakHyperfieldWithInv G e ≃ WithZero G`. -/
def equiv : WeakHyperfieldWithInv G e ≃ WithZero G :=
  ⟨WeakHyperfieldWithInv.val, WeakHyperfieldWithInv.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Forward evaluation of `WeakHyperfieldWithInv.equiv`. -/
@[simp, grind =] theorem equiv_apply (x : WeakHyperfieldWithInv G e) : equiv x = x.val := by rfl
/-- Inverse evaluation of `WeakHyperfieldWithInv.equiv`. -/
@[simp, grind =] theorem equiv_symm_apply (a : WithZero G) :
    (equiv (G := G) (e := e)).symm a = ⟨a⟩ := by rfl

/-- Canonical bijection `WeakHyperfieldWithInv G e ≃ Option G`. -/
def equivOption : WeakHyperfieldWithInv G e ≃ Option G where
  toFun x := WithZero.recZeroCoe none some x.val
  invFun o := ⟨Option.elim o 0 WithZero.coe⟩
  left_inv x := by cases x with | mk v => induction v using WithZero.recZeroCoe <;> rfl
  right_inv o := by cases o <;> rfl

/-- `WeakHyperfieldWithInv G e` inherits `Fintype` from `Option G`. -/
instance instFintype [Fintype G] : Fintype (WeakHyperfieldWithInv G e) :=
  Fintype.ofEquiv (Option G) equivOption.symm

/-- Cardinality of `WeakHyperfieldWithInv G e` is `Fintype.card G + 1`. -/
@[simp] theorem Fintype.card_eq_succ [Fintype G] :
    Fintype.card (WeakHyperfieldWithInv G e) = Fintype.card G + 1 :=
  (Fintype.card_congr equivOption).trans Fintype.card_option

end EquivAndCard

section Ops
variable {G : Type*} {e : G}

/-- Zero element of `WeakHyperfieldWithInv G e`. -/
instance instZero : Zero (WeakHyperfieldWithInv G e) := ⟨⟨0⟩⟩
/-- Multiplicative identity of `WeakHyperfieldWithInv G e`. -/
instance instOne [One G] : One (WeakHyperfieldWithInv G e) := ⟨⟨1⟩⟩
/-- Hyperinverse negation `-x = e * x` on nonzero elements and `-0 = 0`. -/
instance instNeg [Mul G] : Neg (WeakHyperfieldWithInv G e) :=
  ⟨fun x ↦ ⟨(e : WithZero G) * x.val⟩⟩
/-- Multiplicative inversion on `WeakHyperfieldWithInv G e`. -/
instance instInv [Inv G] : Inv (WeakHyperfieldWithInv G e) := ⟨fun x ↦ ⟨x.val⁻¹⟩⟩
/-- Division on `WeakHyperfieldWithInv G e`. -/
instance instDiv [Div G] : Div (WeakHyperfieldWithInv G e) := ⟨fun x y ↦ ⟨x.val / y.val⟩⟩
/-- Multiplication on `WeakHyperfieldWithInv G e`. -/
instance instMul [Mul G] : Mul (WeakHyperfieldWithInv G e) := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩

/-- `WeakHyperfieldWithInv G e` is nontrivial whenever `One G` holds. -/
instance instNontrivial [One G] : Nontrivial (WeakHyperfieldWithInv G e) :=
  ⟨⟨0, 1, fun h ↦ WithZero.zero_ne_coe (congrArg WeakHyperfieldWithInv.val h)⟩⟩

/-- Evaluation of `WeakHyperfieldWithInv.equivOption` at `0`. -/
@[simp, grind =] theorem equivOption_zero (G : Type*) (e : G) :
    (equivOption : WeakHyperfieldWithInv G e ≃ Option G) 0 = none := by rfl
/-- Evaluation of `WeakHyperfieldWithInv.equivOption` at a nonzero wrapped element. -/
@[simp, grind =] theorem equivOption_coe (g : G) :
    (equivOption : WeakHyperfieldWithInv G e ≃ Option G) ⟨(g : WithZero G)⟩ = some g := by rfl
/-- Inverse evaluation of `WeakHyperfieldWithInv.equivOption` at `none`. -/
@[simp, grind =] theorem equivOption_symm_none (G : Type*) (e : G) :
    (equivOption : WeakHyperfieldWithInv G e ≃ Option G).symm none = 0 := by rfl
/-- Inverse evaluation of `WeakHyperfieldWithInv.equivOption` at `some g`. -/
@[simp, grind =] theorem equivOption_symm_some (g : G) :
    (equivOption : WeakHyperfieldWithInv G e ≃ Option G).symm (some g) = ⟨(g : WithZero G)⟩ := by
  rfl

/-- Underlying value of `0 : WeakHyperfieldWithInv G e`. -/
@[simp, grind =] theorem val_zero : (0 : WeakHyperfieldWithInv G e).val = 0 := by rfl
/-- Underlying value of `1 : WeakHyperfieldWithInv G e`. -/
@[simp, grind =] theorem val_one [One G] : (1 : WeakHyperfieldWithInv G e).val = 1 := by rfl
/-- Underlying value of `-x` in `WeakHyperfieldWithInv G e`. -/
@[simp, grind =] theorem val_neg [Mul G] (x : WeakHyperfieldWithInv G e) :
    (-x).val = (e : WithZero G) * x.val := by rfl
/-- Underlying value of `x⁻¹` in `WeakHyperfieldWithInv G e`. -/
@[simp, grind =] theorem val_inv [Inv G] (x : WeakHyperfieldWithInv G e) :
    x⁻¹.val = x.val⁻¹ := by rfl
/-- Underlying value of `x / y` in `WeakHyperfieldWithInv G e`. -/
@[simp, grind =] theorem val_div [Div G] (x y : WeakHyperfieldWithInv G e) :
    (x / y).val = x.val / y.val := by rfl
/-- Underlying value of `x * y` in `WeakHyperfieldWithInv G e`. -/
@[simp, grind =] theorem val_mul [Mul G] (x y : WeakHyperfieldWithInv G e) :
    (x * y).val = x.val * y.val := by rfl

/-- Wrapping `0 : WithZero G` yields `0 : WeakHyperfieldWithInv G e`. -/
@[simp, grind =] theorem mk_zero : (⟨0⟩ : WeakHyperfieldWithInv G e) = 0 := by rfl
/-- Wrapping `1 : WithZero G` yields `1 : WeakHyperfieldWithInv G e`. -/
@[simp, grind =] theorem mk_one [One G] : (⟨1⟩ : WeakHyperfieldWithInv G e) = 1 := by rfl
/-- Wrapping `a⁻¹` yields `⟨a⟩⁻¹` in `WeakHyperfieldWithInv G e`. -/
@[simp, grind =] theorem mk_inv [Inv G] (a : WithZero G) :
    (⟨a⁻¹⟩ : WeakHyperfieldWithInv G e) = ⟨a⟩⁻¹ := by rfl
/-- Wrapping `a / b` yields `⟨a⟩ / ⟨b⟩` in `WeakHyperfieldWithInv G e`. -/
@[simp, grind =] theorem mk_div [Div G] (a b : WithZero G) :
    (⟨a / b⟩ : WeakHyperfieldWithInv G e) = ⟨a⟩ / ⟨b⟩ := by rfl
/-- Wrapping `a * b` yields `⟨a⟩ * ⟨b⟩` in `WeakHyperfieldWithInv G e`. -/
@[simp, grind =] theorem mk_mul [Mul G] (a b : WithZero G) :
    (⟨a * b⟩ : WeakHyperfieldWithInv G e) = ⟨a⟩ * ⟨b⟩ := by rfl

/-- Negation of `0` in `WeakHyperfieldWithInv G e` is `0`. -/
@[simp, grind =] theorem neg_zero [Mul G] : -(0 : WeakHyperfieldWithInv G e) = 0 := by ext; simp
/-- Negation of a nonzero element `⟨(g : WithZero G)⟩` is `⟨((e * g : G) : WithZero G)⟩`. -/
@[simp, grind =] theorem neg_coe [Mul G] (g : G) :
    -(⟨(g : WithZero G)⟩ : WeakHyperfieldWithInv G e) = ⟨((e * g : G) : WithZero G)⟩ := by
  ext; simp [WithZero.coe_mul]
/-- In `WeakHyperfieldWithInv G e`, `-x = 0 ↔ x = 0`. -/
@[simp, grind =] theorem neg_eq_zero_iff [Mul G] {x : WeakHyperfieldWithInv G e} :
    -x = 0 ↔ x = 0 := by simp [WeakHyperfieldWithInv.ext_iff, WithZero.coe_ne_zero]
/-- When `e * e = 1`, negation on `WeakHyperfieldWithInv G e` is involutive. -/
theorem neg_neg_of_mul_self [Monoid G] (he : e * e = 1) (x : WeakHyperfieldWithInv G e) :
    -(-x) = x := by
  ext; simp only [val_neg, ← mul_assoc, ← WithZero.coe_mul, he, WithZero.coe_one, one_mul]

/-- `CommGroupWithZero` instance on `WeakHyperfieldWithInv G e` inherited from `WithZero G`. -/
instance instCommGroupWithZero [CommGroup G] :
    CommGroupWithZero (WeakHyperfieldWithInv G e) where
  mul_assoc a b c := WeakHyperfieldWithInv.ext (mul_assoc a.val b.val c.val)
  one_mul a := WeakHyperfieldWithInv.ext (one_mul a.val)
  mul_one a := WeakHyperfieldWithInv.ext (mul_one a.val)
  npow n a := ⟨a.val ^ n⟩
  npow_zero a := WeakHyperfieldWithInv.ext (pow_zero a.val)
  npow_succ n a := WeakHyperfieldWithInv.ext (pow_succ a.val n)
  mul_comm a b := WeakHyperfieldWithInv.ext (mul_comm a.val b.val)
  zero_mul a := WeakHyperfieldWithInv.ext (zero_mul a.val)
  mul_zero a := WeakHyperfieldWithInv.ext (mul_zero a.val)
  div_eq_mul_inv a b := WeakHyperfieldWithInv.ext (div_eq_mul_inv a.val b.val)
  zpow n a := ⟨a.val ^ n⟩
  zpow_zero' a := WeakHyperfieldWithInv.ext (DivInvMonoid.zpow_zero' a.val)
  zpow_succ' n a := WeakHyperfieldWithInv.ext (DivInvMonoid.zpow_succ' n a.val)
  zpow_neg' n a := WeakHyperfieldWithInv.ext (DivInvMonoid.zpow_neg' n a.val)
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg WeakHyperfieldWithInv.val h)⟩
  inv_zero := WeakHyperfieldWithInv.ext inv_zero
  mul_inv_cancel _ ha :=
    WeakHyperfieldWithInv.ext (mul_inv_cancel₀ (fun h ↦ ha (WeakHyperfieldWithInv.ext h)))

end Ops

section HyperAddAPI
variable {G : Type*} {e : G} [Mul G]

/-- Hyperaddition on `WeakHyperfieldWithInv G e`: `0 ⊞ y = {y}`, `x ⊞ 0 = {x}`,
`x ⊞ (-x) = Set.univ` (`x ≠ 0`), and `x ⊞ y = {z | z ≠ 0}` (`x ≠ 0, y ≠ 0, y ≠ -x`). -/
instance instHyperAdd : HyperAdd (WeakHyperfieldWithInv G e) where
  hadd x y :=
    {z | (x = 0 ∧ z = y) ∨ (y = 0 ∧ z = x) ∨ (x ≠ 0 ∧ y ≠ 0 ∧ y = -x) ∨
      (x ≠ 0 ∧ y ≠ 0 ∧ y ≠ -x ∧ z ≠ 0)}

/-- Definitional unfolding of `HyperAdd.hadd` on `WeakHyperfieldWithInv G e`. -/
lemma hadd_def (x y : WeakHyperfieldWithInv G e) :
    HyperAdd.hadd x y =
      {z | (x = 0 ∧ z = y) ∨ (y = 0 ∧ z = x) ∨ (x ≠ 0 ∧ y ≠ 0 ∧ y = -x) ∨
        (x ≠ 0 ∧ y ≠ 0 ∧ y ≠ -x ∧ z ≠ 0)} := by rfl

/-- Membership characterization for `HyperAdd.hadd` on `WeakHyperfieldWithInv G e`. -/
@[simp, grind =] theorem mem_hadd_iff {x y z : WeakHyperfieldWithInv G e} :
    z ∈ HyperAdd.hadd x y ↔
      (x = 0 ∧ z = y) ∨ (y = 0 ∧ z = x) ∨ (x ≠ 0 ∧ y ≠ 0 ∧ y = -x) ∨
        (x ≠ 0 ∧ y ≠ 0 ∧ y ≠ -x ∧ z ≠ 0) := by rfl

/-- Left scalar identity `0 ⊞ x = {x}` in `WeakHyperfieldWithInv G e`. -/
theorem zero_hadd (x : WeakHyperfieldWithInv G e) : HyperAdd.hadd 0 x = {x} := by
  ext z; rw [mem_hadd_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ .inl ⟨rfl, h⟩⟩
  rintro (⟨_, h⟩ | ⟨h₁, h₂⟩ | ⟨h, _⟩ | ⟨h, _⟩)
  exacts [h, h₂.trans h₁.symm, (h rfl).elim, (h rfl).elim]

/-- Right scalar identity `x ⊞ 0 = {x}` in `WeakHyperfieldWithInv G e`. -/
theorem hadd_zero (x : WeakHyperfieldWithInv G e) : HyperAdd.hadd x 0 = {x} := by
  ext z; rw [mem_hadd_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ .inr (.inl ⟨rfl, h⟩)⟩
  rintro (⟨h₁, h₂⟩ | ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩)
  exacts [h₂.trans h₁.symm, h, (h rfl).elim, (h rfl).elim]

/-- For nonzero `x : WeakHyperfieldWithInv G e`, `x ⊞ (-x) = Set.univ`. -/
theorem hadd_neg_of_ne_zero {x : WeakHyperfieldWithInv G e} (hx : x ≠ 0) :
    HyperAdd.hadd x (-x) = Set.univ := by
  ext z; rw [mem_hadd_iff]
  exact ⟨fun _ ↦ trivial, fun _ ↦ .inr (.inr (.inl ⟨hx, mt neg_eq_zero_iff.mp hx, rfl⟩))⟩

/-- For nonzero `x, y : WeakHyperfieldWithInv G e` with `y ≠ -x`, `x ⊞ y = {z | z ≠ 0}`. -/
theorem hadd_of_ne_zero_of_ne_neg {x y : WeakHyperfieldWithInv G e} (hx : x ≠ 0) (hy : y ≠ 0)
    (hne : y ≠ -x) : HyperAdd.hadd x y = {z | z ≠ 0} := by
  ext z; rw [mem_hadd_iff, Set.mem_ofPred_eq]
  refine ⟨?_, fun hz ↦ .inr (.inr (.inr ⟨hx, hy, hne, hz⟩))⟩
  rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, _, hz⟩)
  exacts [(hx h).elim, (hy h).elim, (hne h).elim, hz]

/-- Nonemptiness of every binary hypersum on `WeakHyperfieldWithInv G e`. -/
theorem hadd_nonempty (x y : WeakHyperfieldWithInv G e) : (HyperAdd.hadd x y).Nonempty := by
  by_cases hx : x = 0; · subst hx; exact ⟨y, by rw [zero_hadd]; rfl⟩
  by_cases hy : y = 0; · subst hy; exact ⟨x, by rw [hadd_zero]; rfl⟩
  by_cases hne : y = -x
  · subst hne; exact ⟨0, by rw [hadd_neg_of_ne_zero hx]; trivial⟩
  · exact ⟨x, by rw [hadd_of_ne_zero_of_ne_neg hx hy hne]; exact hx⟩

private lemma left_mem_hadd_of_ne_zero {x y : WeakHyperfieldWithInv G e}
    (hx : x ≠ 0) (hy : y ≠ 0) : x ∈ HyperAdd.hadd x y := by
  by_cases hne : y = -x
  · subst hne; rw [hadd_neg_of_ne_zero hx]; trivial
  · rw [hadd_of_ne_zero_of_ne_neg hx hy hne]; exact hx

end HyperAddAPI

section MonoidHyperAdd
variable {G : Type*} {e : G} [Monoid G]

/-- Commutativity of hyperaddition on `WeakHyperfieldWithInv G e` when `e * e = 1`. -/
theorem hadd_comm_of_mul_self (he : e * e = 1) (x y : WeakHyperfieldWithInv G e) :
    HyperAdd.hadd x y = HyperAdd.hadd y x := by
  have hneg : ∀ {a b : WeakHyperfieldWithInv G e}, a = -b ↔ b = -a := fun {a b} ↦
    ⟨fun h ↦ by rw [h, neg_neg_of_mul_self he], fun h ↦ by rw [h, neg_neg_of_mul_self he]⟩
  have hsub : ∀ a b : WeakHyperfieldWithInv G e, HyperAdd.hadd a b ⊆ HyperAdd.hadd b a := by
    rintro a b z (h | h | ⟨ha, hb, hab⟩ | ⟨ha, hb, hab, hz⟩)
    exacts [.inr (.inl h), .inl h, .inr (.inr (.inl ⟨hb, ha, hneg.mp hab⟩)),
      .inr (.inr (.inr ⟨hb, ha, fun h ↦ hab (hneg.mp h), hz⟩))]
  exact Set.Subset.antisymm (hsub x y) (hsub y x)

private lemma neg_hadd_of_ne_zero (he : e * e = 1) {x : WeakHyperfieldWithInv G e} (hx : x ≠ 0) :
    HyperAdd.hadd (-x) x = Set.univ := by
  rw [hadd_comm_of_mul_self he]; exact hadd_neg_of_ne_zero hx

private lemma right_mem_hadd_of_ne_zero (he : e * e = 1)
    {x y : WeakHyperfieldWithInv G e} (hx : x ≠ 0) (hy : y ≠ 0) :
    y ∈ HyperAdd.hadd x y := by
  rw [hadd_comm_of_mul_self he]; exact left_mem_hadd_of_ne_zero hy hx

/-- Associativity of hyperaddition on `WeakHyperfieldWithInv G e` when `e * e = 1`. -/
theorem hadd_assoc_of_mul_self (he : e * e = 1) (a b c : WeakHyperfieldWithInv G e) :
    haddRight (HyperAdd.hadd a b) c = haddLeft a (HyperAdd.hadd b c) := by
  by_cases ha : a = 0; · exact hadd_assoc_of_zero_case zero_hadd hadd_zero (.inl ha)
  by_cases hb : b = 0; · exact hadd_assoc_of_zero_case zero_hadd hadd_zero (.inr (.inl hb))
  by_cases hc : c = 0; · exact hadd_assoc_of_zero_case zero_hadd hadd_zero (.inr (.inr hc))
  by_cases hab : b = -a
  · exact (haddRight_eq_univ_of_mem_univ (HyperAdd.hadd a b) c (b := -c)
        (by rw [hab, hadd_neg_of_ne_zero ha]; trivial) (neg_hadd_of_ne_zero he hc)).trans
      (haddLeft_eq_univ_of_mem_univ a (HyperAdd.hadd b c) (b := -a)
        (hab ▸ left_mem_hadd_of_ne_zero hb hc) (hadd_neg_of_ne_zero ha)).symm
  by_cases hbc : c = -b
  · have hnc : -c = b := (neg_neg_of_mul_self he b).symm ▸ congrArg (- ·) hbc
    exact (haddRight_eq_univ_of_mem_univ (HyperAdd.hadd a b) c (b := -c)
        (by rw [hnc]; exact right_mem_hadd_of_ne_zero he ha hb) (neg_hadd_of_ne_zero he hc)).trans
      (haddLeft_eq_univ_of_mem_univ a (HyperAdd.hadd b c) (b := -a)
        (by rw [hbc, hadd_neg_of_ne_zero hb]; trivial) (hadd_neg_of_ne_zero ha)).symm
  exact (haddRight_eq_univ_of_mem_univ (HyperAdd.hadd a b) c (b := -c)
      (by rw [hadd_of_ne_zero_of_ne_neg ha hb hab]; exact mt neg_eq_zero_iff.mp hc)
      (neg_hadd_of_ne_zero he hc)).trans
    (haddLeft_eq_univ_of_mem_univ a (HyperAdd.hadd b c) (b := -a)
      (by rw [hadd_of_ne_zero_of_ne_neg hb hc hbc]; exact mt neg_eq_zero_iff.mp ha)
      (hadd_neg_of_ne_zero ha)).symm

private lemma mem_hadd_rev_left_of_mul_self (he : e * e = 1)
    {x y z : WeakHyperfieldWithInv G e} (hz : z ∈ HyperAdd.hadd x y) :
    x ∈ HyperAdd.hadd z (-y) := by
  rw [mem_hadd_iff] at hz
  rcases hz with ⟨rfl, hzy⟩ | ⟨rfl, hzx⟩ | ⟨hx, hy, hyx⟩ | ⟨hx, hy, _, hz0⟩
  · rw [hzy]; by_cases hy0 : y = 0
    · subst hy0; rw [neg_zero, zero_hadd]; rfl
    · rw [hadd_neg_of_ne_zero hy0]; trivial
  · rw [hzx, neg_zero, hadd_zero]; rfl
  · rw [hyx, neg_neg_of_mul_self he]; by_cases hz0 : z = 0
    · subst hz0; rw [zero_hadd]; rfl
    · exact right_mem_hadd_of_ne_zero he hz0 hx
  · have hny0 : -y ≠ 0 := mt neg_eq_zero_iff.mp hy
    by_cases hnyz : -y = -z
    · rw [hnyz, hadd_neg_of_ne_zero hz0]; trivial
    · rw [hadd_of_ne_zero_of_ne_neg hz0 hny0 hnyz]; exact hx

/-- Reversibility of hyperaddition on `WeakHyperfieldWithInv G e` when `e * e = 1`. -/
theorem mem_hadd_rev_of_mul_self (he : e * e = 1) {x y z : WeakHyperfieldWithInv G e}
    (hz : z ∈ HyperAdd.hadd x y) :
    x ∈ HyperAdd.hadd z (-y) ∧ y ∈ HyperAdd.hadd (-x) z :=
  ⟨mem_hadd_rev_left_of_mul_self he hz,
    by rw [hadd_comm_of_mul_self he] at hz ⊢; exact mem_hadd_rev_left_of_mul_self he hz⟩

end MonoidHyperAdd

section HyperfieldInstance
variable {G : Type*} [CommGroup G] {e : G}

/-- Left distributivity of multiplication over hyperaddition on `WeakHyperfieldWithInv G e`. -/
theorem mul_hadd (x y z : WeakHyperfieldWithInv G e) :
    (x * ·) '' HyperAdd.hadd y z = HyperAdd.hadd (x * y) (x * z) := by
  by_cases hx : x = 0
  · subst hx; exact mul_hadd_zero_of_nonempty hadd_nonempty zero_hadd y z
  have hmul_inj : Function.Injective (x * ·) := mul_right_injective₀ hx
  have hmul_eq_zero : ∀ u : WeakHyperfieldWithInv G e, x * u = 0 ↔ u = 0 := fun u ↦ by
    simp [mul_eq_zero, hx]
  have hmul_neg : ∀ u : WeakHyperfieldWithInv G e, x * (-u) = -(x * u) := fun u ↦ by
    ext; simp only [val_mul, val_neg]; ac_rfl
  ext w; constructor
  · rintro ⟨u, hu, rfl⟩; rw [mem_hadd_iff] at hu ⊢
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hy, hz, heq⟩ | ⟨hy, hz, hne, hu⟩
    · exact .inl ⟨by simp, rfl⟩
    · exact .inr (.inl ⟨by simp, rfl⟩)
    · exact .inr (.inr (.inl ⟨mt (hmul_eq_zero y).mp hy, mt (hmul_eq_zero z).mp hz,
        by rw [heq, hmul_neg]⟩))
    · exact .inr (.inr (.inr ⟨mt (hmul_eq_zero y).mp hy, mt (hmul_eq_zero z).mp hz,
        fun h ↦ hne (hmul_inj (h.trans (hmul_neg y).symm)), mt (hmul_eq_zero u).mp hu⟩))
  · intro hw; refine ⟨x⁻¹ * w, ?_, mul_inv_cancel_left₀ hx w⟩; rw [mem_hadd_iff] at hw ⊢
    rcases hw with ⟨hxy, hwz⟩ | ⟨hxz, hwy⟩ | ⟨hxy, hxz, heq⟩ | ⟨hxy, hxz, hne, hw0⟩
    · exact .inl ⟨(hmul_eq_zero y).mp hxy, by rw [hwz, inv_mul_cancel_left₀ hx z]⟩
    · exact .inr (.inl ⟨(hmul_eq_zero z).mp hxz, by rw [hwy, inv_mul_cancel_left₀ hx y]⟩)
    · exact .inr (.inr (.inl ⟨fun h ↦ hxy ((hmul_eq_zero y).mpr h),
        fun h ↦ hxz ((hmul_eq_zero z).mpr h), hmul_inj (heq.trans (hmul_neg y).symm)⟩))
    · exact .inr (.inr (.inr ⟨fun h ↦ hxy ((hmul_eq_zero y).mpr h),
        fun h ↦ hxz ((hmul_eq_zero z).mpr h), fun h ↦ hne (by rw [h, hmul_neg]),
        fun h ↦ hw0 (by rw [← mul_inv_cancel_left₀ hx w, h, mul_zero])⟩))

/-- Right distributivity of multiplication over hyperaddition on `WeakHyperfieldWithInv G e`. -/
theorem hadd_mul (x y z : WeakHyperfieldWithInv G e) :
    (· * z) '' HyperAdd.hadd x y = HyperAdd.hadd (x * z) (y * z) :=
  hadd_mul_of_comm_mul_hadd mul_hadd x y z

/-- Constructs a `KrasnerHyperfield` on `WeakHyperfieldWithInv G e` from `he : e * e = 1`. -/
@[instance_reducible]
def krasnerHyperfield (he : e * e = 1) : KrasnerHyperfield (WeakHyperfieldWithInv G e) where
  hadd_nonempty := hadd_nonempty; hadd_assoc := hadd_assoc_of_mul_self he
  zero_hadd := zero_hadd; hadd_zero := hadd_zero
  mem_hadd_rev := mem_hadd_rev_of_mul_self he; hadd_comm := hadd_comm_of_mul_self he
  mul_hadd := mul_hadd; hadd_mul := hadd_mul

end HyperfieldInstance

end WeakHyperfieldWithInv

/-- For every commutative group `G`, `WeakHyperfieldWithInv G 1` is isomorphic as a Krasner
hyperfield to `FullNonzeroHyperfield G`. -/
def weakHyperfieldWithInvOneEquivFullNonzero (G : Type*) [CommGroup G] :
    KrasnerEquiv (WeakHyperfieldWithInv G 1) (FullNonzeroHyperfield G) where
  toFun x := ⟨x.val⟩; invFun x := ⟨x.val⟩
  left_inv _ := rfl; right_inv _ := rfl
  map_zero' := rfl; map_mul' _ _ := rfl
  image_hadd' x y := by
    have hneg : ∀ u : WeakHyperfieldWithInv G 1, -u = u := fun u ↦ by
      ext; simp [WithZero.coe_one]
    have hmem : ∀ z : WeakHyperfieldWithInv G 1, z ∈ HyperAdd.hadd x y ↔
        (⟨z.val⟩ : FullNonzeroHyperfield G) ∈ HyperAdd.hadd ⟨x.val⟩ ⟨y.val⟩ := by
      intro z
      simp only [WeakHyperfieldWithInv.mem_hadd_iff, FullNonzeroHyperfield.mem_hadd_iff, hneg,
        ne_eq, WeakHyperfieldWithInv.ext_iff, FullNonzeroHyperfield.ext_iff,
        WeakHyperfieldWithInv.val_zero, FullNonzeroHyperfield.val_zero,
        eq_comm (a := y.val) (b := x.val)]
      by_cases hx : x.val = 0 <;> by_cases hy : y.val = 0 <;> by_cases hxy : x.val = y.val <;>
        simp_all
    ext w
    exact ⟨fun ⟨z, hz, hzw⟩ ↦ hzw ▸ (hmem z).mp hz,
      fun hw ↦ ⟨⟨w.val⟩, (hmem _).mpr (by cases w; exact hw), by cases w; rfl⟩⟩

/-- Forward evaluation of `weakHyperfieldWithInvOneEquivFullNonzero`. -/
@[simp, grind =] theorem weakHyperfieldWithInvOneEquivFullNonzero_apply {G : Type*} [CommGroup G]
    (x : WeakHyperfieldWithInv G 1) :
    weakHyperfieldWithInvOneEquivFullNonzero G x = ⟨x.val⟩ := by rfl

/-- Inverse evaluation of `weakHyperfieldWithInvOneEquivFullNonzero`. -/
@[simp, grind =] theorem weakHyperfieldWithInvOneEquivFullNonzero_symm_apply {G : Type*}
    [CommGroup G] (y : FullNonzeroHyperfield G) :
    (weakHyperfieldWithInvOneEquivFullNonzero G).symm y = ⟨y.val⟩ := by rfl

/-- When `Fintype.card G ≤ 2`, `WeakHyperfieldWithInv G 1` is isomorphic to `WeakHyperfield G`.
(For `3 ≤ Fintype.card G`, `WeakHyperfield G` and `FullNonzeroHyperfield G` are non-isomorphic.)
-/
def weakHyperfieldWithInvOneEquivWeak_of_card_le_two (G : Type*) [CommGroup G] [Fintype G]
    (hcard : Fintype.card G ≤ 2) :
    KrasnerEquiv (WeakHyperfieldWithInv G 1) (WeakHyperfield G) where
  toFun x := ⟨x.val⟩; invFun x := ⟨x.val⟩
  left_inv _ := rfl; right_inv _ := rfl
  map_zero' := rfl; map_mul' _ _ := rfl
  image_hadd' x y := by
    classical
    have hneg : ∀ u : WeakHyperfieldWithInv G 1, -u = u := fun u ↦ by
      ext; simp [WithZero.coe_one]
    have hmem : ∀ z : WeakHyperfieldWithInv G 1, z ∈ HyperAdd.hadd x y ↔
        (⟨z.val⟩ : WeakHyperfield G) ∈ HyperAdd.hadd ⟨x.val⟩ ⟨y.val⟩ := by
      intro z
      simp only [WeakHyperfieldWithInv.mem_hadd_iff, WeakHyperfield.mem_hadd_iff, hneg, ne_eq,
        WeakHyperfieldWithInv.ext_iff, WeakHyperfield.ext_iff,
        WeakHyperfieldWithInv.val_zero, WeakHyperfield.val_zero,
        eq_comm (a := y.val) (b := x.val)]
      by_cases hx : x.val = 0 <;> by_cases hy : y.val = 0 <;> by_cases hxy : x.val = y.val
      all_goals first | (simp_all; done) |
        simp only [hx, hy, hxy, not_false_eq_true, false_and, true_and, false_or]
      refine ⟨fun hz ↦ ?_, fun h ↦ by rcases h with h | h <;> simp [h, hx, hy]⟩
      rcases WithZero.ne_zero_iff_exists.mp hx with ⟨a, ha⟩
      rcases WithZero.ne_zero_iff_exists.mp hy with ⟨b, hb⟩
      rcases WithZero.ne_zero_iff_exists.mp hz with ⟨c, hc⟩
      have hab : a ≠ b := fun h ↦ hxy (by rw [← ha, ← hb, h])
      have h2 : 2 ≤ Fintype.card G := Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩
      have huniv : ({a, b} : Finset G) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_pair hab]; omega)
      have hcab : c = a ∨ c = b := by
        simpa using (huniv ▸ Finset.mem_univ c : c ∈ ({a, b} : Finset G))
      rcases hcab with rfl | rfl
      · exact .inl (by rw [← ha, ← hc])
      · exact .inr (by rw [← hb, ← hc])
    ext w
    exact ⟨fun ⟨z, hz, hzw⟩ ↦ hzw ▸ (hmem z).mp hz,
      fun hw ↦ ⟨⟨w.val⟩, (hmem _).mpr (by cases w; exact hw), by cases w; rfl⟩⟩

/-- Forward evaluation of `weakHyperfieldWithInvOneEquivWeak_of_card_le_two`. -/
@[simp, grind =] theorem weakHyperfieldWithInvOneEquivWeak_of_card_le_two_apply {G : Type*}
    [CommGroup G] [Fintype G] (hcard : Fintype.card G ≤ 2) (x : WeakHyperfieldWithInv G 1) :
    weakHyperfieldWithInvOneEquivWeak_of_card_le_two G hcard x = ⟨x.val⟩ := by rfl

/-- Inverse evaluation of `weakHyperfieldWithInvOneEquivWeak_of_card_le_two`. -/
@[simp, grind =] theorem weakHyperfieldWithInvOneEquivWeak_of_card_le_two_symm_apply
    {G : Type*} [CommGroup G] [Fintype G] (hcard : Fintype.card G ≤ 2) (y : WeakHyperfield G) :
    (weakHyperfieldWithInvOneEquivWeak_of_card_le_two G hcard).symm y = ⟨y.val⟩ := by rfl

/-! ### Section 4: Hyperfield Homomorphisms, Isomorphisms, Extensions, and Examples -/

/-- A (weak) homomorphism of hyperfields: preserves `0`, `1`, multiplication, and satisfies
`f '' (x ⊞ y) ⊆ f x ⊞ f y`. -/
structure HyperfieldHom (F : Type*) (L : Type*)
    [HyperAdd F] [Zero F] [One F] [Mul F]
    [HyperAdd L] [Zero L] [One L] [Mul L] extends KrasnerInclHom F L where
  /-- Preservation of the multiplicative identity `1`. -/
  map_one' : toFun 1 = 1

namespace HyperfieldHom

/-- Identity hyperfield homomorphism on `F`. -/
protected def id (F : Type*) [HyperAdd F] [Zero F] [One F] [Mul F] : HyperfieldHom F F :=
  ⟨KrasnerInclHom.id F, rfl⟩

section Basic
variable {F L M : Type*} [HyperAdd F] [Zero F] [One F] [Mul F]
  [HyperAdd L] [Zero L] [One L] [Mul L] [HyperAdd M] [Zero M] [One M] [Mul M]

/-- `FunLike` coercion for `HyperfieldHom`. -/
instance instFunLike : FunLike (HyperfieldHom F L) F L where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk f _ => cases g with | mk g _ => congr; exact DFunLike.coe_injective h

/-- Extensionality for `HyperfieldHom` via underlying function evaluation. -/
@[ext] theorem ext {f g : HyperfieldHom F L} (h : ∀ x : F, f x = g x) : f = g :=
  DFunLike.coe_injective (funext h)
/-- Coercion of a `HyperfieldHom` constructed from a `KrasnerInclHom`. -/
@[simp] theorem coe_mk (f : KrasnerInclHom F L) (h1 : f 1 = 1) :
    ⇑(HyperfieldHom.mk f h1) = f := by rfl
/-- Coercion of `toKrasnerInclHom` agrees with the underlying function. -/
@[simp] theorem coe_toKrasnerInclHom (f : HyperfieldHom F L) : ⇑f.toKrasnerInclHom = f := by rfl
/-- A hyperfield homomorphism preserves `0`. -/
@[simp, grind =] theorem map_zero (f : HyperfieldHom F L) : f 0 = 0 := f.map_zero'
/-- A hyperfield homomorphism preserves `1`. -/
@[simp, grind =] theorem map_one (f : HyperfieldHom F L) : f 1 = 1 := f.map_one'
/-- A hyperfield homomorphism preserves multiplication. -/
@[simp, grind =] theorem map_mul (f : HyperfieldHom F L) (x y : F) :
    f (x * y) = f x * f y := f.map_mul' x y
/-- Inclusion compatibility `f '' (x ⊞ y) ⊆ f x ⊞ f y`. -/
theorem image_hadd_subset (f : HyperfieldHom F L) (x y : F) :
    f '' HyperAdd.hadd x y ⊆ HyperAdd.hadd (f x) (f y) :=
  f.toKrasnerInclHom.image_hadd_subset x y
/-- Membership form of inclusion compatibility: `z ∈ x ⊞ y → f z ∈ f x ⊞ f y`. -/
theorem mem_hadd_map (f : HyperfieldHom F L) {x y z : F} (hz : z ∈ HyperAdd.hadd x y) :
    f z ∈ HyperAdd.hadd (f x) (f y) := f.toKrasnerInclHom.mem_hadd_map hz
/-- Evaluation of the identity hyperfield homomorphism. -/
@[simp, grind =] theorem id_apply (x : F) : HyperfieldHom.id F x = x := by rfl

/-- Composition of hyperfield homomorphisms. -/
protected def comp (g : HyperfieldHom L M) (f : HyperfieldHom F L) : HyperfieldHom F M where
  toKrasnerInclHom := g.toKrasnerInclHom.comp f.toKrasnerInclHom
  map_one' := by change g (f 1) = 1; simp

/-- Evaluation of a composite hyperfield homomorphism. -/
@[simp, grind =] theorem comp_apply (g : HyperfieldHom L M) (f : HyperfieldHom F L) (x : F) :
    g.comp f x = g (f x) := by rfl

/-- Predicate expressing that a weak hyperfield homomorphism is strong
(`f '' (x ⊞ y) = f x ⊞ f y` for all `x, y`). -/
def IsStrong (f : HyperfieldHom F L) : Prop :=
  ∀ x y : F, f '' HyperAdd.hadd x y = HyperAdd.hadd (f x) (f y)
/-- Definitional unfolding of `HyperfieldHom.IsStrong`. -/
lemma isStrong_def (f : HyperfieldHom F L) :
    f.IsStrong = ∀ x y : F, f '' HyperAdd.hadd x y = HyperAdd.hadd (f x) (f y) := by rfl
/-- Membership characterization of `HyperfieldHom.IsStrong`. -/
@[simp, grind =] theorem isStrong_iff {f : HyperfieldHom F L} :
    f.IsStrong ↔ ∀ x y : F, f '' HyperAdd.hadd x y = HyperAdd.hadd (f x) (f y) := by rfl

/-- Upgrade a strong `HyperfieldHom` to a `UnitalKrasnerHom`. -/
def toUnitalKrasnerHom (f : HyperfieldHom F L) (hf : f.IsStrong) : UnitalKrasnerHom F L where
  toFun := f; map_zero' := f.map_zero; image_hadd' := hf
  map_mul' := f.map_mul; map_one' := f.map_one
/-- Coercion of `toUnitalKrasnerHom` agrees with the underlying function. -/
@[simp, grind =] theorem coe_toUnitalKrasnerHom (f : HyperfieldHom F L) (hf : f.IsStrong) :
    ⇑(f.toUnitalKrasnerHom hf) = f := by rfl

/-- Forgetful conversion from a `UnitalKrasnerHom` to a weak `HyperfieldHom`. -/
def ofUnitalKrasnerHom (f : UnitalKrasnerHom F L) : HyperfieldHom F L where
  toKrasnerInclHom := f.toKrasnerHom.toInclHom; map_one' := f.map_one
/-- Definitional unfolding of `HyperfieldHom.ofUnitalKrasnerHom`. -/
lemma ofUnitalKrasnerHom_def (f : UnitalKrasnerHom F L) :
    ofUnitalKrasnerHom f = ⟨f.toKrasnerHom.toInclHom, f.map_one⟩ := by rfl
/-- Coercion of `ofUnitalKrasnerHom` agrees with the underlying function. -/
@[simp, grind =] theorem coe_ofUnitalKrasnerHom (f : UnitalKrasnerHom F L) :
    ⇑(ofUnitalKrasnerHom f) = f := by rfl
/-- Every `HyperfieldHom` arising from a `UnitalKrasnerHom` is strong. -/
theorem ofUnitalKrasnerHom_isStrong (f : UnitalKrasnerHom F L) :
    (ofUnitalKrasnerHom f).IsStrong := f.image_hadd

end Basic

section PolygroupAndGroupWithZero

/-- Every hyperfield homomorphism between polygroups preserves additive negation. -/
@[simp, grind =] theorem map_neg {F L : Type*} [Polygroup F] [One F] [Mul F]
    [Polygroup L] [One L] [Mul L] (f : HyperfieldHom F L) (x : F) : f (-x) = -f x :=
  f.toKrasnerInclHom.map_neg x

/-- Every hyperfield homomorphism into a `GroupWithZero` maps nonzero elements to nonzero
elements. -/
theorem map_ne_zero {F L : Type*} [HyperAdd F] [GroupWithZero F]
    [HyperAdd L] [GroupWithZero L] (f : HyperfieldHom F L) {x : F} (hx : x ≠ 0) :
    f x ≠ 0 := by
  intro h0
  have h1 : (1 : L) = 0 := calc
    (1 : L) = f 1 := f.map_one.symm
    _ = f (x * x⁻¹) := by rw [mul_inv_cancel₀ hx]
    _ = f x * f x⁻¹ := f.map_mul x x⁻¹
    _ = 0 := by rw [h0, zero_mul]
  exact one_ne_zero h1

/-- Every hyperfield homomorphism between `GroupWithZero` hyperstructures preserves
multiplicative inversion. -/
@[simp, grind =] theorem map_inv {F L : Type*} [HyperAdd F] [GroupWithZero F]
    [HyperAdd L] [GroupWithZero L] (f : HyperfieldHom F L) (x : F) :
    f x⁻¹ = (f x)⁻¹ := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hfx : f x ≠ 0 := f.map_ne_zero hx
    have h1 : f x * f x⁻¹ = 1 := by rw [← f.map_mul, mul_inv_cancel₀ hx, f.map_one]
    calc f x⁻¹ = (f x)⁻¹ * (f x * f x⁻¹) := by rw [inv_mul_cancel_left₀ hfx]
      _ = (f x)⁻¹ := by rw [h1, mul_one]

end PolygroupAndGroupWithZero

end HyperfieldHom

/-- An isomorphism of hyperfields in the sense of Liu (Section 1.2): a pair of mutually inverse
weak hyperfield homomorphisms `toHom : HyperfieldHom F L` and `invHom : HyperfieldHom L F`. -/
structure HyperfieldIso (F : Type*) (L : Type*)
    [HyperAdd F] [Zero F] [One F] [Mul F]
    [HyperAdd L] [Zero L] [One L] [Mul L] where
  /-- Forward hyperfield homomorphism. -/
  toHom : HyperfieldHom F L
  /-- Inverse hyperfield homomorphism. -/
  invHom : HyperfieldHom L F
  /-- Left inverse identity `invHom ∘ toHom = id`. -/
  left_inv' : ∀ x : F, invHom (toHom x) = x
  /-- Right inverse identity `toHom ∘ invHom = id`. -/
  right_inv' : ∀ y : L, toHom (invHom y) = y

namespace HyperfieldIso

/-- Identity hyperfield isomorphism on `F`. -/
protected def refl (F : Type*) [HyperAdd F] [Zero F] [One F] [Mul F] : HyperfieldIso F F :=
  ⟨HyperfieldHom.id F, HyperfieldHom.id F, fun _ ↦ rfl, fun _ ↦ rfl⟩

section Basic
variable {F L M : Type*} [HyperAdd F] [Zero F] [One F] [Mul F]
  [HyperAdd L] [Zero L] [One L] [Mul L] [HyperAdd M] [Zero M] [One M] [Mul M]

/-- `EquivLike` instance on `HyperfieldIso`. -/
instance instEquivLike : EquivLike (HyperfieldIso F L) F L where
  coe e := e.toHom; inv e := e.invHom; left_inv e := e.left_inv'; right_inv e := e.right_inv'
  coe_injective' e₁ e₂ h₁ h₂ := by
    cases e₁ with | mk f₁ g₁ _ _ => cases e₂ with | mk f₂ g₂ _ _ =>
    congr; · exact DFunLike.coe_injective h₁
    · exact DFunLike.coe_injective h₂

/-- Extensionality for `HyperfieldIso` via forward evaluation. -/
@[ext] theorem ext {e₁ e₂ : HyperfieldIso F L} (h : ∀ x : F, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.coe_injective (funext h)
/-- Coercion of a `HyperfieldIso` constructed from mutually inverse homomorphisms. -/
@[simp] theorem coe_mk (f : HyperfieldHom F L) (g : HyperfieldHom L F)
    (hl : ∀ x : F, g (f x) = x) (hr : ∀ y : L, f (g y) = y) :
    ⇑(HyperfieldIso.mk f g hl hr) = f := by rfl
/-- Coercion of `toHom` agrees with the underlying function. -/
@[simp] theorem coe_toHom (e : HyperfieldIso F L) : ⇑e.toHom = e := by rfl
/-- Left-inverse evaluation `e.invHom (e x) = x`. -/
@[simp, grind =] theorem invHom_apply (e : HyperfieldIso F L) (x : F) :
    e.invHom (e x) = x := e.left_inv' x
/-- Right-inverse evaluation `e (e.invHom y) = y`. -/
@[simp, grind =] theorem apply_invHom (e : HyperfieldIso F L) (y : L) :
    e (e.invHom y) = y := e.right_inv' y
/-- A hyperfield isomorphism preserves `0`. -/
@[simp, grind =] theorem map_zero (e : HyperfieldIso F L) : e 0 = 0 := e.toHom.map_zero
/-- A hyperfield isomorphism preserves `1`. -/
@[simp, grind =] theorem map_one (e : HyperfieldIso F L) : e 1 = 1 := e.toHom.map_one
/-- A hyperfield isomorphism preserves multiplication. -/
@[simp, grind =] theorem map_mul (e : HyperfieldIso F L) (x y : F) :
    e (x * y) = e x * e y := e.toHom.map_mul x y
/-- Evaluation of the identity hyperfield isomorphism. -/
@[simp, grind =] theorem refl_apply (x : F) : HyperfieldIso.refl F x = x := by rfl

/-- Inverse hyperfield isomorphism `L ≃ F`. -/
protected def symm (e : HyperfieldIso F L) : HyperfieldIso L F :=
  ⟨e.invHom, e.toHom, e.right_inv', e.left_inv'⟩
/-- Evaluation of the inverse hyperfield isomorphism. -/
@[grind =] theorem symm_apply (e : HyperfieldIso F L) (y : L) :
    e.symm y = e.invHom y := by rfl
/-- Left-inverse cancellation `e.symm (e x) = x`. -/
@[simp, grind =] theorem symm_apply_apply (e : HyperfieldIso F L) (x : F) :
    e.symm (e x) = x := e.left_inv' x
/-- Right-inverse cancellation `e (e.symm y) = y`. -/
@[simp, grind =] theorem apply_symm_apply (e : HyperfieldIso F L) (y : L) :
    e (e.symm y) = y := e.right_inv' y

/-- Composition of hyperfield isomorphisms. -/
protected def trans (e₁ : HyperfieldIso F L) (e₂ : HyperfieldIso L M) : HyperfieldIso F M where
  toHom := e₂.toHom.comp e₁.toHom; invHom := e₁.invHom.comp e₂.invHom
  left_inv' x := by change e₁.invHom (e₂.invHom (e₂ (e₁ x))) = x; simp
  right_inv' z := by change e₂ (e₁ (e₁.invHom (e₂.invHom z))) = z; simp
/-- Evaluation of a composite hyperfield isomorphism. -/
@[simp, grind =] theorem trans_apply (e₁ : HyperfieldIso F L) (e₂ : HyperfieldIso L M) (x : F) :
    e₁.trans e₂ x = e₂ (e₁ x) := by rfl

/-- **Proposition (Section 1.2, part 1)**: every `HyperfieldIso` is a bijection. -/
theorem bijective (e : HyperfieldIso F L) : Function.Bijective e.toHom :=
  ⟨fun _ _ h ↦ by simpa only [coe_toHom, invHom_apply] using congrArg e.invHom h,
    fun y ↦ ⟨e.invHom y, e.apply_invHom y⟩⟩

/-- **Proposition (Section 1.2, part 2)**: every `HyperfieldIso` preserves hyperaddition
exactly (`e '' (x ⊞ y) = e x ⊞ e y`), i.e., is a strong hyperfield homomorphism. -/
theorem image_hadd (e : HyperfieldIso F L) (x y : F) :
    e '' HyperAdd.hadd x y = HyperAdd.hadd (e x) (e y) := by
  refine Set.Subset.antisymm (e.toHom.image_hadd_subset x y) fun w hw ↦ ?_
  have h1 : e.invHom w ∈ HyperAdd.hadd (e.invHom (e x)) (e.invHom (e y)) :=
    e.invHom.mem_hadd_map hw
  rw [e.invHom_apply, e.invHom_apply] at h1
  exact ⟨e.invHom w, h1, e.apply_invHom w⟩

/-- Every `HyperfieldIso` is a strong hyperfield homomorphism. -/
theorem isStrong (e : HyperfieldIso F L) : e.toHom.IsStrong := e.image_hadd
/-- Upgrade a `HyperfieldIso` to a `UnitalKrasnerHom`. -/
def toUnitalKrasnerHom (e : HyperfieldIso F L) : UnitalKrasnerHom F L :=
  e.toHom.toUnitalKrasnerHom e.isStrong
/-- Definitional unfolding of `HyperfieldIso.toUnitalKrasnerHom`. -/
lemma toUnitalKrasnerHom_def (e : HyperfieldIso F L) :
    e.toUnitalKrasnerHom = e.toHom.toUnitalKrasnerHom e.isStrong := by rfl
/-- Coercion of `toUnitalKrasnerHom` agrees with the underlying function. -/
@[simp, grind =] theorem coe_toUnitalKrasnerHom (e : HyperfieldIso F L) :
    ⇑e.toUnitalKrasnerHom = e := by rfl

/-- Upgrade a `HyperfieldIso` to a `KrasnerEquiv`. -/
def toKrasnerEquiv (e : HyperfieldIso F L) : KrasnerEquiv F L where
  toFun := e; invFun := e.invHom; left_inv := e.left_inv'; right_inv := e.right_inv'
  map_zero' := e.map_zero; image_hadd' := e.image_hadd; map_mul' := e.map_mul
/-- Definitional unfolding of `HyperfieldIso.toKrasnerEquiv`. -/
lemma toKrasnerEquiv_def (e : HyperfieldIso F L) : (e.toKrasnerEquiv : F → L) = e := by rfl
/-- Coercion of `toKrasnerEquiv` agrees with the underlying function. -/
@[simp, grind =] theorem coe_toKrasnerEquiv (e : HyperfieldIso F L) :
    ⇑e.toKrasnerEquiv = e := by rfl

/-- Convert any `KrasnerEquiv` between unital hyperstructures to a `HyperfieldIso`. -/
def ofKrasnerEquiv {R S : Type*} [HyperAdd R] [MonoidWithZero R]
    [HyperAdd S] [MonoidWithZero S] (e : KrasnerEquiv R S) : HyperfieldIso R S where
  toHom := HyperfieldHom.ofUnitalKrasnerHom e.toUnitalKrasnerHom
  invHom := HyperfieldHom.ofUnitalKrasnerHom e.symm.toUnitalKrasnerHom
  left_inv' x := e.symm_apply_apply x; right_inv' y := e.apply_symm_apply y
/-- Definitional unfolding of `HyperfieldIso.ofKrasnerEquiv`. -/
lemma ofKrasnerEquiv_def {R S : Type*} [HyperAdd R] [MonoidWithZero R]
    [HyperAdd S] [MonoidWithZero S] (e : KrasnerEquiv R S) :
    (ofKrasnerEquiv e : R → S) = e := by rfl
/-- Coercion of `ofKrasnerEquiv` agrees with the underlying function. -/
@[simp, grind =] theorem coe_ofKrasnerEquiv {R S : Type*} [HyperAdd R] [MonoidWithZero R]
    [HyperAdd S] [MonoidWithZero S] (e : KrasnerEquiv R S) : ⇑(ofKrasnerEquiv e) = e := by rfl

end Basic

end HyperfieldIso

/-- **Example `\ref{RK}`**: the natural weak hyperfield homomorphism `ℝ → 𝕂` sending `0 ↦ 0`
and every nonzero real number to `1`. -/
noncomputable def realToKrasnerTwo : HyperfieldHom (DiscreteHyper ℝ) KrasnerTwo where
  toFun x := @ite _ (x.val = 0) (Classical.propDecidable _) 0 1
  map_zero' := by simp [DiscreteHyper.val_zero]
  map_one' := by simp [DiscreteHyper.val_one]
  map_mul' x y := by
    classical
    by_cases hx : x.val = 0 <;> by_cases hy : y.val = 0 <;>
      simp [DiscreteHyper.val_mul, hx, hy, mul_eq_zero]
  image_hadd_subset' x y := by
    classical
    rw [DiscreteHyper.hadd_def, Set.image_singleton, Set.singleton_subset_iff]
    by_cases hx : x.val = 0
    · by_cases hy : y.val = 0 <;> simp [hx, hy]
    · by_cases hy : y.val = 0
      · simp [hx, hy]
      · simp only [hx, hy, ↓reduceIte, KrasnerTwo.hadd_one_one, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        split_ifs <;> simp

/-- Definitional evaluation of `realToKrasnerTwo`. -/
lemma realToKrasnerTwo_def (x : DiscreteHyper ℝ) :
    realToKrasnerTwo x = @ite _ (x.val = 0) (Classical.propDecidable _) 0 1 := by rfl
/-- Evaluation of `realToKrasnerTwo` at `0`. -/
theorem realToKrasnerTwo_zero : realToKrasnerTwo 0 = 0 :=
  realToKrasnerTwo.map_zero
/-- Evaluation of `realToKrasnerTwo` at `1`. -/
theorem realToKrasnerTwo_one : realToKrasnerTwo 1 = 1 :=
  realToKrasnerTwo.map_one

/-- Evaluation of `realToKrasnerTwo` on a nonzero real number. -/
theorem realToKrasnerTwo_of_ne_zero {x : DiscreteHyper ℝ} (hx : x ≠ 0) :
    realToKrasnerTwo x = 1 := by
  have hx0 : x.val ≠ 0 := fun h ↦ hx (DiscreteHyper.ext h)
  rw [realToKrasnerTwo_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hx0

/-- `realToKrasnerTwo` is not a strong hyperfield homomorphism (`1 ⊞ 1 = {2} ↦ {1} ≠ {0, 1}`). -/
theorem realToKrasnerTwo_not_strong : ¬ realToKrasnerTwo.IsStrong := by
  intro hs
  have h0 : (0 : KrasnerTwo) ∈ HyperAdd.hadd (realToKrasnerTwo 1) (realToKrasnerTwo 1) := by simp
  rw [← hs 1 1, DiscreteHyper.hadd_def, Set.image_singleton, Set.mem_singleton_iff,
    DiscreteHyper.val_one] at h0
  have h2 : (⟨(1 : ℝ) + 1⟩ : DiscreteHyper ℝ) ≠ 0 := fun h ↦ by
    have hv := congrArg DiscreteHyper.val h; norm_num at hv
  rw [realToKrasnerTwo_of_ne_zero h2] at h0
  exact zero_ne_one h0

/-- **Example `\ref{F2K}`**: the natural bijection `𝔽₂ → 𝕂` sending `0 ↦ 0` and `1 ↦ 1` as a
weak hyperfield homomorphism. -/
def f2ToKrasnerTwo : HyperfieldHom (DiscreteHyper (ZMod 2)) KrasnerTwo where
  toFun x := if x.val = 0 then 0 else 1
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by rcases x with ⟨x⟩; rcases y with ⟨y⟩; fin_cases x <;> fin_cases y <;> rfl
  image_hadd_subset' x y := by
    rw [DiscreteHyper.hadd_def, Set.image_singleton, Set.singleton_subset_iff]
    have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases h2 x.val with hx | hx <;> rcases h2 y.val with hy | hy <;>
      simp [hx, hy, h10, h11, KrasnerTwo.hadd_one_one]

/-- Definitional unfolding of `f2ToKrasnerTwo`. -/
lemma f2ToKrasnerTwo_def (x : DiscreteHyper (ZMod 2)) :
    f2ToKrasnerTwo x = if x.val = 0 then 0 else 1 := by rfl
/-- Evaluation of `f2ToKrasnerTwo`. -/
@[simp, grind =] theorem f2ToKrasnerTwo_apply (x : DiscreteHyper (ZMod 2)) :
    f2ToKrasnerTwo x = if x.val = 0 then 0 else 1 := by rfl
/-- Evaluation of `f2ToKrasnerTwo` at `0`. -/
theorem f2ToKrasnerTwo_zero : f2ToKrasnerTwo 0 = 0 := f2ToKrasnerTwo.map_zero
/-- Evaluation of `f2ToKrasnerTwo` at `1`. -/
theorem f2ToKrasnerTwo_one : f2ToKrasnerTwo 1 = 1 := f2ToKrasnerTwo.map_one

/-- `f2ToKrasnerTwo` is bijective. -/
theorem f2ToKrasnerTwo_bijective : Function.Bijective f2ToKrasnerTwo := by
  refine ⟨fun x y h ↦ ?_, fun z ↦ ?_⟩
  · have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rcases h2 x.val with hx | hx <;> rcases h2 y.val with hy | hy
    · exact DiscreteHyper.ext (hx.trans hy.symm)
    · simp [hx, hy, h10] at h
    · simp [hx, hy, h10] at h
    · exact DiscreteHyper.ext (hx.trans hy.symm)
  · cases z; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]

/-- `f2ToKrasnerTwo` is not a strong hyperfield homomorphism (`1 ⊞ 1 = {0} ↦ {0} ≠ {0, 1}`). -/
theorem f2ToKrasnerTwo_not_strong : ¬ f2ToKrasnerTwo.IsStrong := by
  intro hs
  have h1 : (1 : KrasnerTwo) ∈ HyperAdd.hadd (f2ToKrasnerTwo 1) (f2ToKrasnerTwo 1) := by simp
  rw [← hs 1 1, DiscreteHyper.hadd_def, Set.image_singleton, Set.mem_singleton_iff,
    DiscreteHyper.val_one] at h1
  have h0 : (⟨(1 : ZMod 2) + 1⟩ : DiscreteHyper (ZMod 2)) = 0 := DiscreteHyper.ext (by decide)
  rw [h0, f2ToKrasnerTwo_zero] at h1
  exact one_ne_zero h1

/-- There is no `HyperfieldIso` between `DiscreteHyper (ZMod 2)` and `KrasnerTwo`. -/
theorem isEmpty_hyperfieldIso_f2_krasnerTwo :
    IsEmpty (HyperfieldIso (DiscreteHyper (ZMod 2)) KrasnerTwo) := by
  refine ⟨fun e ↦ ?_⟩
  have h1 : (1 : KrasnerTwo) ∈ HyperAdd.hadd (e 1) (e 1) := by simp
  rw [← e.image_hadd 1 1, DiscreteHyper.hadd_def, Set.image_singleton, Set.mem_singleton_iff,
    DiscreteHyper.val_one] at h1
  have h0 : (⟨(1 : ZMod 2) + 1⟩ : DiscreteHyper (ZMod 2)) = 0 := DiscreteHyper.ext (by decide)
  rw [h0, e.map_zero] at h1
  exact one_ne_zero h1

/-- There is no `KrasnerEquiv` between `DiscreteHyper (ZMod 2)` and `KrasnerTwo`. -/
theorem isEmpty_krasnerEquiv_f2_krasnerTwo :
    IsEmpty (KrasnerEquiv (DiscreteHyper (ZMod 2)) KrasnerTwo) :=
  ⟨fun e ↦ isEmpty_hyperfieldIso_f2_krasnerTwo.false (HyperfieldIso.ofKrasnerEquiv e)⟩

/-- `L` is a (weak) hyperfield extension of `F` if there exists an injective weak hyperfield
homomorphism `HyperfieldHom F L`. -/
def IsWeakExtension (F : Type*) (L : Type*)
    [HyperAdd F] [Zero F] [One F] [Mul F] [HyperAdd L] [Zero L] [One L] [Mul L] : Prop :=
  ∃ f : HyperfieldHom F L, Function.Injective f
/-- Definitional unfolding of `IsWeakExtension`. -/
lemma isWeakExtension_def (F L : Type*)
    [HyperAdd F] [Zero F] [One F] [Mul F] [HyperAdd L] [Zero L] [One L] [Mul L] :
    IsWeakExtension F L = ∃ f : HyperfieldHom F L, Function.Injective f := by rfl
/-- Characterization of `IsWeakExtension`. -/
@[simp, grind =] theorem isWeakExtension_iff {F L : Type*}
    [HyperAdd F] [Zero F] [One F] [Mul F] [HyperAdd L] [Zero L] [One L] [Mul L] :
    IsWeakExtension F L ↔ ∃ f : HyperfieldHom F L, Function.Injective f := by rfl

/-- `L` is a strong hyperfield extension of `F` if there exists an injective strong hyperfield
homomorphism `UnitalKrasnerHom F L`. -/
def IsStrongExtension (F : Type*) (L : Type*)
    [HyperAdd F] [Zero F] [One F] [Mul F] [HyperAdd L] [Zero L] [One L] [Mul L] : Prop :=
  ∃ f : UnitalKrasnerHom F L, Function.Injective f
/-- Definitional unfolding of `IsStrongExtension`. -/
lemma isStrongExtension_def (F L : Type*)
    [HyperAdd F] [Zero F] [One F] [Mul F] [HyperAdd L] [Zero L] [One L] [Mul L] :
    IsStrongExtension F L = ∃ f : UnitalKrasnerHom F L, Function.Injective f := by rfl
/-- Characterization of `IsStrongExtension`. -/
@[simp, grind =] theorem isStrongExtension_iff {F L : Type*}
    [HyperAdd F] [Zero F] [One F] [Mul F] [HyperAdd L] [Zero L] [One L] [Mul L] :
    IsStrongExtension F L ↔ ∃ f : UnitalKrasnerHom F L, Function.Injective f := by rfl

/-- Every strong hyperfield extension is a weak hyperfield extension. -/
theorem IsStrongExtension.isWeakExtension {F L : Type*}
    [HyperAdd F] [Zero F] [One F] [Mul F] [HyperAdd L] [Zero L] [One L] [Mul L]
    (h : IsStrongExtension F L) : IsWeakExtension F L :=
  let ⟨f, hf⟩ := h; ⟨HyperfieldHom.ofUnitalKrasnerHom f, hf⟩

/-- **Example (Section 1.4)**: `WeakHyperfield (Multiplicative (ZMod 2))` (`W(C₂, 1)`) is a weak
hyperfield extension of `KrasnerTwo`. -/
theorem isWeakExtension_krasnerTwo_weakHyperfield_c2 :
    IsWeakExtension KrasnerTwo (WeakHyperfield (Multiplicative (ZMod 2))) := by
  refine ⟨{
    toFun := fun | .zero => 0 | .one => 1
    map_zero' := rfl
    map_one' := rfl
    map_mul' := fun x y ↦ by cases x <;> cases y <;> simp
    image_hadd_subset' := fun x y ↦ by
      cases x <;> cases y
      · simp [show (KrasnerTwo.zero : KrasnerTwo) = 0 from rfl]
      · simp [show (KrasnerTwo.zero : KrasnerTwo) = 0 from rfl,
          show (KrasnerTwo.one : KrasnerTwo) = 1 from rfl]
      · simp [show (KrasnerTwo.zero : KrasnerTwo) = 0 from rfl,
          show (KrasnerTwo.one : KrasnerTwo) = 1 from rfl]
      · rw [show (KrasnerTwo.one : KrasnerTwo) = 1 from rfl, KrasnerTwo.hadd_one_one,
          Set.image_pair]
        exact fun _ _ ↦ by rw [WeakHyperfield.hadd_self_of_ne_zero one_ne_zero]; trivial },
    fun x y h ↦ ?_⟩
  cases x <;> cases y
  · rfl
  · exact absurd (show (0 : WeakHyperfield (Multiplicative (ZMod 2))) = 1 from h) zero_ne_one
  · exact absurd (show (1 : WeakHyperfield (Multiplicative (ZMod 2))) = 0 from h) one_ne_zero
  · rfl

/-- **Erratum counterexample 1 (L222)**: `WeakHyperfield (Multiplicative (ZMod 2))` is NOT a
strong hyperfield extension of `KrasnerTwo` (contradicting the literal `"strong"` copy-paste
wording in L222). -/
theorem not_isStrongExtension_krasnerTwo_weakHyperfield_c2 :
    ¬ IsStrongExtension KrasnerTwo (WeakHyperfield (Multiplicative (ZMod 2))) := by
  rintro ⟨f, _⟩
  let a : WeakHyperfield (Multiplicative (ZMod 2)) :=
    ⟨WithZero.coe (Multiplicative.ofAdd (1 : ZMod 2))⟩
  have ha0 : a ≠ 0 := fun h ↦ WithZero.coe_ne_zero (congrArg WeakHyperfield.val h)
  have ha1 : a ≠ 1 := fun h ↦ by
    have hv := WithZero.coe_inj.mp (congrArg WeakHyperfield.val h)
    exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg Multiplicative.toAdd hv)
  have himg : f '' HyperAdd.hadd (1 : KrasnerTwo) 1 = Set.univ := by
    rw [f.image_hadd, f.map_one]
    exact WeakHyperfield.hadd_self_of_ne_zero one_ne_zero
  rcases (himg ▸ trivial : a ∈ f '' HyperAdd.hadd (1 : KrasnerTwo) 1) with ⟨x, _, hfx⟩
  cases x
  · exact ha0 (hfx.symm.trans f.map_zero)
  · exact ha1 (hfx.symm.trans f.map_one)

/-- `WeakHyperfieldWithInv (Multiplicative (ZMod 2)) 1` (the paper's `W(C₂, 1)`) is a weak
hyperfield extension of `KrasnerTwo`. -/
theorem isWeakExtension_krasnerTwo_weakHyperfieldWithInv_c2 :
    IsWeakExtension KrasnerTwo (WeakHyperfieldWithInv (Multiplicative (ZMod 2)) 1) := by
  rcases isWeakExtension_krasnerTwo_weakHyperfield_c2 with ⟨f, hf⟩
  let e := (weakHyperfieldWithInvOneEquivWeak_of_card_le_two
    (Multiplicative (ZMod 2)) (by decide)).symm.toUnitalKrasnerHom
  exact ⟨(HyperfieldHom.ofUnitalKrasnerHom e).comp f,
    ((weakHyperfieldWithInvOneEquivWeak_of_card_le_two
      (Multiplicative (ZMod 2)) (by decide)).symm.injective).comp hf⟩

/-- `WeakHyperfieldWithInv (Multiplicative (ZMod 2)) 1` is NOT a strong hyperfield extension of
`KrasnerTwo`. -/
theorem not_isStrongExtension_krasnerTwo_weakHyperfieldWithInv_c2 :
    ¬ IsStrongExtension KrasnerTwo (WeakHyperfieldWithInv (Multiplicative (ZMod 2)) 1) := by
  rintro ⟨f, hf⟩
  let e := weakHyperfieldWithInvOneEquivWeak_of_card_le_two (Multiplicative (ZMod 2)) (by decide)
  exact not_isStrongExtension_krasnerTwo_weakHyperfield_c2
    ⟨e.toUnitalKrasnerHom.comp f, e.injective.comp hf⟩

/-- **Example (Section 1.4)**: `KrasnerTwo` is a weak hyperfield extension of
`DiscreteHyper (ZMod 2)`. -/
theorem isWeakExtension_f2_krasnerTwo :
    IsWeakExtension (DiscreteHyper (ZMod 2)) KrasnerTwo :=
  ⟨f2ToKrasnerTwo, f2ToKrasnerTwo_bijective.1⟩

/-- **Erratum counterexample 2 (L222)**: `KrasnerTwo` is NOT a strong hyperfield extension of
`DiscreteHyper (ZMod 2)` (again refuting the literal `"strong"` copy-paste typo in L222). -/
theorem not_isStrongExtension_f2_krasnerTwo :
    ¬ IsStrongExtension (DiscreteHyper (ZMod 2)) KrasnerTwo := by
  rintro ⟨f, _⟩
  have h1 : (1 : KrasnerTwo) ∈ HyperAdd.hadd (f 1) (f 1) := by simp
  rw [← f.image_hadd 1 1, DiscreteHyper.hadd_def, Set.image_singleton, Set.mem_singleton_iff,
    DiscreteHyper.val_one] at h1
  have h0 : (⟨(1 : ZMod 2) + 1⟩ : DiscreteHyper (ZMod 2)) = 0 := DiscreteHyper.ext (by decide)
  rw [h0, f.map_zero] at h1
  exact one_ne_zero h1

/-- **Example (Section 1.4)**: every field homomorphism `φ : F →+* L` is injective and induces a
strong hyperfield extension `DiscreteHyper L / DiscreteHyper F`. -/
theorem isStrongExtension_of_injective_ringHom {F L : Type*} [Field F] [Field L]
    (φ : F →+* L) : IsStrongExtension (DiscreteHyper F) (DiscreteHyper L) :=
  ⟨φ.toUnitalKrasnerHom, fun _ _ h ↦
    DiscreteHyper.ext (φ.injective (congrArg DiscreteHyper.val h))⟩

/-- **Example (Section 1.4)**: `𝔽₄ = GaloisField 2 2` is a strong hyperfield extension of
`𝔽₂ = ZMod 2`. -/
theorem isStrongExtension_f2_f4 :
    IsStrongExtension (DiscreteHyper (ZMod 2)) (DiscreteHyper (GaloisField 2 2)) :=
  isStrongExtension_of_injective_ringHom (algebraMap (ZMod 2) (GaloisField 2 2))

end Papers.arxiv_2004_07241

end
