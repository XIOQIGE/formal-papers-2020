module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niel de Beaudrap, Aleks Kissinger,
   Konstantinos Meichanetzidis, "Tensor Network Rewriting Strategies for Satisfiability and
   Counting", arXiv:2004.06455, https://arxiv.org/abs/2004.06455, DOI:
   https://doi.org/10.4204/EPTCS.340.3. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Kleene
public import Mathlib.Basic.Complex.Basic
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Core Definitions for ZH-Calculus Tensor Networks over Semirings

This module provides the foundational algebraic, categorical, and diagrammatic carriers for
formalizing N. de Beaudrap, A. Kissinger, and K. Meichanetzidis, *Tensor Network Rewriting
Strategies for Satisfiability and Counting* (`arXiv:2004.06455`, EPTCS 340, 2021).

## Main definitions

* `BoolSemiring`: the Boolean semiring `𝔹 = {0_𝔹, 1_𝔹}` with `(+, 0_𝔹) = (∨, false)` and
  `(*, 1_𝔹) = (∧, true)`, carrying an `IdemCommSemiring` instance with `2 = 1`.
* `boolProj` and `natToComplex`: the unique semiring homomorphisms `p : ℕ →+* 𝔹` and `e : ℕ →+* ℂ`.
* `MatCat`: the category `Mat[S]` of matrices over a semiring `S` with Kronecker tensor product
  `MatCat.tensorHom` and semiring-change functors `MatCat.mapFunctor`.
* `QubitMatrix`: `(2 ^ n) × (2 ^ m)` matrices indexed by bitstrings `Fin n → Bool` and
  `Fin m → Bool`, with sequential composition `QubitMatrix.comp` and tensor product
  `QubitMatrix.tensor`.
* `ZHDiagram`: inductive syntax of ZH-calculus diagrams over a scalar type `R`, with matrix
  semantics `ZHDiagram.eval` and derived generators `ZHDiagram.xSpider`, `ZHDiagram.notGadget`,
  and `ZHDiagram.xNegSpider`.
* `NatZHDiagram`: inductive syntax of `NatZH` diagrams (Definition 3.1) generated from Z-spiders,
  `ℕ`-labelled H-boxes, and NOT-dots, with parametric semantics `NatZHDiagram.eval` over any
  commutative semiring `S` and canonical embedding `NatZHDiagram.toZHDiagram` into `ZHDiagram ℂ`.

## Main results

* `isEmpty_ringHom_complex_boolSemiring` and `isEmpty_ringHom_int_boolSemiring`: nonexistence of
  semiring homomorphisms `ℂ →+* 𝔹` and `ℤ →+* 𝔹`.
* `boolProj_universal`: universal property realizing `𝔹` as the quotient of `ℕ` by `1 = 2`.
* `MatCat.instFaithfulMapFunctorNatToComplex` and `MatCat.instFullMapFunctorBoolProj`:
  faithfulness of `E : Mat[ℕ] ⥤ Mat[ℂ]` and fullness of `P : Mat[ℕ] ⥤ Mat[𝔹]`.
-/

public section

namespace Papers.arxiv_2004_06455

open CategoryTheory

/-! ### The Boolean Semiring `𝔹` and Semiring Homomorphisms (§3.1, §3.3) -/

/-- The Boolean semiring `𝔹 = {0_𝔹, 1_𝔹}` with disjunction as addition (`+ = ∨`, `0 = false`)
and conjunction as multiplication (`* = ∧`, `1 = true`). Defined as a one-field structure to
avoid any typeclass conflict with Mathlib's `BooleanRing Bool` (where `+ = xor`). -/
@[ext]
structure BoolSemiring where
  /-- The underlying Boolean value (`false` for `0_𝔹`, `true` for `1_𝔹`). -/
  val : Bool
  deriving DecidableEq

namespace BoolSemiring

/-- Canonical equivalence between `BoolSemiring` and `Bool`. -/
def equivBool : BoolSemiring ≃ Bool where
  toFun := BoolSemiring.val
  invFun := BoolSemiring.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem equivBool_apply (a : BoolSemiring) : equivBool a = a.val := by rfl
@[simp] theorem equivBool_symm_apply (b : Bool) : equivBool.symm b = ⟨b⟩ := by rfl

instance : Fintype BoolSemiring := Fintype.ofEquiv Bool equivBool.symm

/-- Single canonical `IdemCommSemiring` instance on `BoolSemiring` (avoiding diamonds). -/
instance : IdemCommSemiring BoolSemiring where
  zero := ⟨false⟩
  one := ⟨true⟩
  add a b := ⟨a.val || b.val⟩
  mul a b := ⟨a.val && b.val⟩
  le a b := a.val ≤ b.val
  lt a b := a.val < b.val
  sup a b := ⟨a.val || b.val⟩
  bot := ⟨false⟩
  add_assoc a b c := BoolSemiring.ext (Bool.or_assoc a.val b.val c.val)
  zero_add a := BoolSemiring.ext (Bool.false_or a.val)
  add_zero a := BoolSemiring.ext (Bool.or_false a.val)
  add_comm a b := BoolSemiring.ext (Bool.or_comm a.val b.val)
  nsmul n a := if n = 0 then ⟨false⟩ else a
  nsmul_zero _ := rfl
  nsmul_succ n a := by
    cases n with
    | zero => rcases a with ⟨_ | _⟩ <;> rfl
    | succ k => rcases a with ⟨_ | _⟩ <;> exact BoolSemiring.ext rfl
  left_distrib a b c := BoolSemiring.ext (Bool.and_or_distrib_left a.val b.val c.val)
  right_distrib a b c := BoolSemiring.ext (Bool.and_or_distrib_right a.val b.val c.val)
  zero_mul a := BoolSemiring.ext (Bool.false_and a.val)
  mul_zero a := BoolSemiring.ext (Bool.and_false a.val)
  mul_assoc a b c := BoolSemiring.ext (Bool.and_assoc a.val b.val c.val)
  one_mul a := BoolSemiring.ext (Bool.true_and a.val)
  mul_one a := BoolSemiring.ext (Bool.and_true a.val)
  mul_comm a b := BoolSemiring.ext (Bool.and_comm a.val b.val)
  npow n a := if n = 0 then ⟨true⟩ else a
  npow_zero _ := rfl
  npow_succ n a := by
    cases n with
    | zero => rcases a with ⟨_ | _⟩ <;> rfl
    | succ k => rcases a with ⟨_ | _⟩ <;> exact BoolSemiring.ext rfl
  natCast n := ⟨decide (n ≠ 0)⟩
  natCast_zero := rfl
  natCast_succ n := by
    cases n with
    | zero => rfl
    | succ k =>
      exact BoolSemiring.ext (by
        change decide (k + 1 + 1 ≠ 0) = (decide (k + 1 ≠ 0) || true)
        simp)
  le_refl a := le_refl a.val
  le_trans _ _ _ h1 h2 := le_trans (a := _) h1 h2
  lt_iff_le_not_ge a b := lt_iff_le_not_ge (a := a.val) (b := b.val)
  le_antisymm _ _ h1 h2 := BoolSemiring.ext (le_antisymm h1 h2)
  le_sup_left a b := by
    change a.val ≤ (a.val || b.val)
    cases a.val <;> cases b.val <;> decide
  le_sup_right a b := by
    change b.val ≤ (a.val || b.val)
    cases a.val <;> cases b.val <;> decide
  sup_le a b c h1 h2 := by
    change a.val ≤ c.val at h1
    change b.val ≤ c.val at h2
    change (a.val || b.val) ≤ c.val
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;> simp_all
  bot_le a := by
    change false ≤ a.val
    cases a.val <;> decide
  add_eq_sup _ _ := rfl

@[simp] theorem val_zero : (0 : BoolSemiring).val = false := by rfl
@[simp] theorem val_one : (1 : BoolSemiring).val = true := by rfl
@[simp] theorem val_add (a b : BoolSemiring) : (a + b).val = (a.val || b.val) := by rfl
@[simp] theorem val_mul (a b : BoolSemiring) : (a * b).val = (a.val && b.val) := by rfl
@[simp] theorem val_sup (a b : BoolSemiring) : (a ⊔ b).val = (a.val || b.val) := by rfl
@[simp] theorem val_bot : (⊥ : BoolSemiring).val = false := by rfl

@[simp] theorem mk_false : BoolSemiring.mk false = 0 := by rfl
@[simp] theorem mk_true : BoolSemiring.mk true = 1 := by rfl

theorem le_iff_val (a b : BoolSemiring) : a ≤ b ↔ a.val ≤ b.val := by rfl
theorem lt_iff_val (a b : BoolSemiring) : a < b ↔ a.val < b.val := by rfl

instance : Nontrivial BoolSemiring := ⟨⟨0, 1, by decide⟩⟩

@[simp]
theorem one_add_self (a : BoolSemiring) : 1 + a = 1 := by
  rcases a with ⟨_ | _⟩ <;> rfl

@[simp]
theorem add_one_self (a : BoolSemiring) : a + 1 = 1 := by
  rcases a with ⟨_ | _⟩ <;> rfl

@[simp]
theorem two_eq_one : (2 : BoolSemiring) = 1 := by
  exact BoolSemiring.ext (by decide)

theorem eq_zero_or_eq_one (a : BoolSemiring) : a = 0 ∨ a = 1 := by
  rcases a with ⟨_ | _⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

@[simp]
theorem sum_eq_one_iff {ι : Type*} (s : Finset ι) (f : ι → BoolSemiring) :
    ∑ i ∈ s, f i = 1 ↔ ∃ i ∈ s, f i = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    decide
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    rcases eq_zero_or_eq_one (f a) with hfa | hfa
    · simp only [hfa, zero_add, ih, Finset.mem_insert]
      constructor
      · rintro ⟨i, hi, hfi⟩
        exact ⟨i, Or.inr hi, hfi⟩
      · rintro ⟨i, rfl | hi, hfi⟩
        · exact absurd hfi (by rw [hfa]; decide)
        · exact ⟨i, hi, hfi⟩
    · simp only [hfa, one_add_self, true_iff]
      exact ⟨a, Finset.mem_insert_self a t, hfa⟩

@[simp]
theorem prod_eq_one_iff {ι : Type*} (s : Finset ι) (f : ι → BoolSemiring) :
    ∏ i ∈ s, f i = 1 ↔ ∀ i ∈ s, f i = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    rcases eq_zero_or_eq_one (f a) with hfa | hfa
    · simp only [hfa, zero_mul, Finset.mem_insert]
      constructor
      · intro h
        exact absurd h (by decide)
      · intro h
        have := h a (Or.inl rfl)
        rw [hfa] at this
        exact absurd this (by decide)
    · simp only [hfa, one_mul, ih, Finset.mem_insert]
      constructor
      · rintro h i (rfl | hi)
        · exact hfa
        · exact h i hi
      · exact fun h i hi ↦ h i (Or.inr hi)

theorem sum_eq_zero_iff {ι : Type*} (s : Finset ι) (f : ι → BoolSemiring) :
    ∑ i ∈ s, f i = 0 ↔ ∀ i ∈ s, f i = 0 := by
  constructor
  · intro h i hi
    rcases eq_zero_or_eq_one (f i) with hfi | hfi
    · exact hfi
    · have h1 : ∑ j ∈ s, f j = 1 := (sum_eq_one_iff s f).mpr ⟨i, hi, hfi⟩
      rw [h] at h1
      exact absurd h1 (by decide)
  · intro h
    exact Finset.sum_eq_zero h

@[simp]
theorem prod_eq_zero_iff {ι : Type*} (s : Finset ι) (f : ι → BoolSemiring) :
    ∏ i ∈ s, f i = 0 ↔ ∃ i ∈ s, f i = 0 := by
  constructor
  · intro h
    by_contra hall
    push Not at hall
    have h1 : ∀ i ∈ s, f i = 1 := fun i hi ↦
      (eq_zero_or_eq_one (f i)).resolve_left (hall i hi)
    have hp := (prod_eq_one_iff s f).mpr h1
    rw [h] at hp
    exact absurd hp (by decide)
  · rintro ⟨i, hi, hfi⟩
    exact Finset.prod_eq_zero hi hfi

end BoolSemiring

/-- Any two semiring homomorphisms out of `ℕ` are equal (since `ℕ` is initial). -/
theorem natRingHom_ext {S : Type*} [Semiring S] (f g : ℕ →+* S) : f = g := by
  ext n
  induction n with
  | zero => rw [map_zero, map_zero]
  | succ k ih => rw [map_add, map_add, map_one, map_one, ih]

/-- The unique semiring homomorphism `e : ℕ →+* ℂ` (§3.1). -/
noncomputable def natToComplex : ℕ →+* ℂ := Nat.castRingHom ℂ

/-- The unique semiring projection `p : ℕ →+* 𝔹` sending `0 ↦ 0_𝔹` and `n + 1 ↦ 1_𝔹` (§3.1). -/
def boolProj : ℕ →+* BoolSemiring := Nat.castRingHom BoolSemiring

theorem natToComplex_apply (n : ℕ) : natToComplex n = (n : ℂ) := by rfl

theorem natToComplex_injective : Function.Injective natToComplex :=
  Nat.cast_injective

theorem natToComplex_unique (f : ℕ →+* ℂ) : f = natToComplex :=
  natRingHom_ext f natToComplex

theorem boolProj_apply (n : ℕ) : boolProj n = ⟨decide (n ≠ 0)⟩ := by
  change (n : BoolSemiring) = ⟨decide (n ≠ 0)⟩
  rfl

theorem boolProj_eq_one_iff (n : ℕ) : boolProj n = 1 ↔ n ≠ 0 := by
  rw [boolProj_apply, BoolSemiring.ext_iff, BoolSemiring.val_one]
  simp

theorem boolProj_eq_zero_iff (n : ℕ) : boolProj n = 0 ↔ n = 0 := by
  rw [boolProj_apply, BoolSemiring.ext_iff, BoolSemiring.val_zero]
  simp

theorem boolProj_two : boolProj 2 = 1 := by
  exact (boolProj_eq_one_iff 2).mpr (by decide)

theorem boolProj_surjective : Function.Surjective boolProj := by
  rintro ⟨_ | _⟩
  · exact ⟨0, by rw [boolProj_apply]; rfl⟩
  · exact ⟨1, by rw [boolProj_apply]; rfl⟩

theorem boolProj_unique (f : ℕ →+* BoolSemiring) : f = boolProj :=
  natRingHom_ext f boolProj

/-- Universal property of `𝔹` as the quotient of `ℕ` modulo `1 = 2` (§3.1, line 569):
a semiring homomorphism `f : ℕ →+* S` factors uniquely through `boolProj : ℕ →+* 𝔹` if and only
if `f 2 = f 1` (equivalently `(2 : S) = 1`). -/
theorem boolProj_universal {S : Type*} [CommSemiring S] (f : ℕ →+* S) (h2 : f 2 = f 1) :
    ∃! g : BoolSemiring →+* S, g.comp boolProj = f := by
  let g : BoolSemiring →+* S :=
    { toFun := fun b ↦ if b.val then 1 else 0
      map_zero' := by simp
      map_one' := by simp
      map_add' := fun a b ↦ by
        rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
        · simp
        · simp
        · simp
        · have h2' : (2 : S) = 1 := by simpa using h2
          have h11 : (1 : S) + 1 = 1 := by
            calc (1 : S) + 1 = (2 : S) := by norm_num
              _ = 1 := h2'
          change (if (true || true) then (1 : S) else 0) = 1 + 1
          simp [h11]
      map_mul' := fun a b ↦ by
        rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> simp }
  refine ⟨g, natRingHom_ext _ _, fun g' _ ↦ ?_⟩
  ext b
  rcases BoolSemiring.eq_zero_or_eq_one b with rfl | rfl
  · simp
  · simp

/-- There is no semiring homomorphism from any ring `R` (in particular `ℤ` or `ℂ`) to
`BoolSemiring` (§3.3, line 624), since `1` has no additive inverse in `𝔹`. -/
theorem isEmpty_ringHom_to_boolSemiring (R : Type*) [Ring R] :
    IsEmpty (R →+* BoolSemiring) := by
  refine ⟨fun f ↦ ?_⟩
  have h0 : f 0 = 0 := f.map_zero
  have h1 : f (1 + (-1)) = f 1 + f (-1) := f.map_add 1 (-1)
  rw [add_neg_cancel, h0, f.map_one, BoolSemiring.one_add_self] at h1
  exact absurd h1 (by decide)

/-- There is no semiring homomorphism `ℂ →+* 𝔹` (§3.3, line 624). -/
theorem isEmpty_ringHom_complex_boolSemiring : IsEmpty (ℂ →+* BoolSemiring) :=
  isEmpty_ringHom_to_boolSemiring ℂ

/-- There is no semiring homomorphism `ℤ →+* 𝔹` (§3.3, line 624). -/
theorem isEmpty_ringHom_int_boolSemiring : IsEmpty (ℤ →+* BoolSemiring) :=
  isEmpty_ringHom_to_boolSemiring ℤ

/-! ### The Monoidal Category `Mat[S]` of Matrices over a Semiring (§3.1) -/

/-- Object of the category `Mat[S]` of matrices over a semiring `S` (§3.1, line 573):
objects are natural numbers `dim : ℕ`. -/
@[ext]
structure MatCat (S : Type*) where
  /-- The dimension (natural number) of the object. -/
  dim : ℕ

namespace MatCat

/-- Category structure on `Mat[S]`: morphisms `a ⟶ b` are `b.dim × a.dim` matrices over `S`. -/
instance {S : Type*} [Semiring S] : CategoryTheory.Category (MatCat S) where
  Hom a b := Matrix (Fin b.dim) (Fin a.dim) S
  id a := (1 : Matrix (Fin a.dim) (Fin a.dim) S)
  comp f g := g * f
  id_comp _ := Matrix.mul_one _
  comp_id _ := Matrix.one_mul _
  assoc _ _ _ := (Matrix.mul_assoc _ _ _).symm

/-- Extract the underlying matrix of a morphism in `Mat[S]`. -/
@[expose]
def toMatrix {S : Type*} [Semiring S] {a b : MatCat S} (f : a ⟶ b) :
    Matrix (Fin b.dim) (Fin a.dim) S := f

/-- View a matrix as a morphism in `Mat[S]`. -/
@[expose]
def ofMatrix {S : Type*} [Semiring S] {a b : MatCat S}
    (M : Matrix (Fin b.dim) (Fin a.dim) S) : a ⟶ b := M

@[simp]
theorem toMatrix_ofMatrix {S : Type*} [Semiring S] {a b : MatCat S}
    (M : Matrix (Fin b.dim) (Fin a.dim) S) : toMatrix (ofMatrix M) = M := by rfl

@[simp]
theorem ofMatrix_toMatrix {S : Type*} [Semiring S] {a b : MatCat S}
    (f : a ⟶ b) : ofMatrix (toMatrix f) = f := by rfl

@[simp]
theorem toMatrix_id {S : Type*} [Semiring S] (a : MatCat S) :
    toMatrix (𝟙 a) = (1 : Matrix (Fin a.dim) (Fin a.dim) S) := by rfl

@[simp]
theorem toMatrix_comp {S : Type*} [Semiring S] {a b c : MatCat S} (f : a ⟶ b) (g : b ⟶ c) :
    toMatrix (f ≫ g) = toMatrix g * toMatrix f := by rfl

/-- Tensor product of objects in `Mat[S]`: `m ⊗ m' = m * m'`. -/
abbrev tensorObj {S : Type*} (a a' : MatCat S) : MatCat S := ⟨a.dim * a'.dim⟩

/-- Tensor (Kronecker) product of morphisms in `Mat[S]` (§3.1, line 573):
`(ψ ⊗ φ)_{n' j + j'}^{m' i + i'} = ψ_i^j * φ_{i'}^{j'}`. -/
def tensorHom {S : Type*} [CommSemiring S] {a b a' b' : MatCat S}
    (ψ : a ⟶ b) (φ : a' ⟶ b') : tensorObj a a' ⟶ tensorObj b b' :=
  ofMatrix <| Matrix.of fun r c ↦
    let p := finProdFinEquiv.symm r
    let q := finProdFinEquiv.symm c
    toMatrix ψ p.1 q.1 * toMatrix φ p.2 q.2

theorem tensorHom_apply {S : Type*} [CommSemiring S] {a b a' b' : MatCat S}
    (ψ : a ⟶ b) (φ : a' ⟶ b') (j : Fin b.dim) (j' : Fin b'.dim)
    (i : Fin a.dim) (i' : Fin a'.dim) :
    toMatrix (tensorHom ψ φ) (finProdFinEquiv (j, j')) (finProdFinEquiv (i, i')) =
      toMatrix ψ j i * toMatrix φ j' i' := by
  change (Matrix.of fun r c ↦
      toMatrix ψ (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm c).1 *
      toMatrix φ (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm c).2)
      (finProdFinEquiv (j, j')) (finProdFinEquiv (i, i')) = toMatrix ψ j i * toMatrix φ j' i'
  simp only [Matrix.of_apply, Equiv.symm_apply_apply]

theorem tensorHom_entry_val {S : Type*} {a b a' b' : MatCat S}
    (j : Fin b.dim) (j' : Fin b'.dim) (i : Fin a.dim) (i' : Fin a'.dim) :
    (finProdFinEquiv (j, j') : Fin (b.dim * b'.dim)).val = b'.dim * j.val + j'.val ∧
    (finProdFinEquiv (i, i') : Fin (a.dim * a'.dim)).val = a'.dim * i.val + i'.val := by
  exact ⟨by simp [finProdFinEquiv, add_comm], by simp [finProdFinEquiv, add_comm]⟩

theorem hom_ext {S : Type*} [Semiring S] {a b : MatCat S} {f g : a ⟶ b}
    (h : toMatrix f = toMatrix g) : f = g := h

theorem tensorHom_id {S : Type*} [CommSemiring S] (a a' : MatCat S) :
    tensorHom (𝟙 a) (𝟙 a') = 𝟙 (tensorObj a a') := by
  apply hom_ext
  ext r c
  obtain ⟨⟨j, j'⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨i, i'⟩, rfl⟩ := finProdFinEquiv.surjective c
  simp only [tensorHom_apply, toMatrix_id, Matrix.one_apply, finProdFinEquiv.apply_eq_iff_eq,
    Prod.mk.injEq]
  by_cases hj : j = i <;> by_cases hj' : j' = i' <;> simp [hj, hj']

theorem tensorHom_comp {S : Type*} [CommSemiring S] {a b c a' b' c' : MatCat S}
    (ψ₁ : a ⟶ b) (ψ₂ : b ⟶ c) (φ₁ : a' ⟶ b') (φ₂ : b' ⟶ c') :
    tensorHom (ψ₁ ≫ ψ₂) (φ₁ ≫ φ₂) = tensorHom ψ₁ φ₁ ≫ tensorHom ψ₂ φ₂ := by
  apply hom_ext
  ext r c
  obtain ⟨⟨j, j'⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨i, i'⟩, rfl⟩ := finProdFinEquiv.surjective c
  simp only [tensorHom_apply, toMatrix_comp, Matrix.mul_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp_rw [tensorHom_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  ring

/-- Functor `H : Mat[R] ⥤ Mat[S]` induced by applying a semiring homomorphism `h : R →+* S`
entrywise to each matrix (§3.1, line 575). -/
@[expose]
def mapFunctor {R S : Type*} [Semiring R] [Semiring S] (h : R →+* S) :
    MatCat R ⥤ MatCat S where
  obj a := ⟨a.dim⟩
  map f := ofMatrix ((toMatrix f).map h)
  map_id a := by
    apply hom_ext
    ext r c
    rw [toMatrix_ofMatrix, toMatrix_id, toMatrix_id]
    by_cases hrc : r = c <;> simp [Matrix.one_apply, hrc]
  map_comp f g := by
    apply hom_ext
    ext r c
    rw [toMatrix_ofMatrix, toMatrix_comp, toMatrix_comp, toMatrix_ofMatrix, toMatrix_ofMatrix]
    simp [Matrix.mul_apply, map_sum, map_mul]

@[simp]
theorem mapFunctor_obj {R S : Type*} [Semiring R] [Semiring S] (h : R →+* S) (a : MatCat R) :
    (mapFunctor h).obj a = ⟨a.dim⟩ := by rfl

@[simp]
theorem toMatrix_mapFunctor_map {R S : Type*} [Semiring R] [Semiring S] (h : R →+* S)
    {a b : MatCat R} (f : a ⟶ b) :
    toMatrix ((mapFunctor h).map f) = (toMatrix f).map h := by rfl

theorem mapFunctor_tensorHom {R S : Type*} [CommSemiring R] [CommSemiring S] (h : R →+* S)
    {a b a' b' : MatCat R} (ψ : a ⟶ b) (φ : a' ⟶ b') :
    (mapFunctor h).map (tensorHom ψ φ) =
      tensorHom ((mapFunctor h).map ψ) ((mapFunctor h).map φ) := by
  apply hom_ext
  ext r c
  obtain ⟨⟨j, j'⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨i, i'⟩, rfl⟩ := finProdFinEquiv.surjective c
  rw [toMatrix_mapFunctor_map, Matrix.map_apply, tensorHom_apply, map_mul]
  exact (tensorHom_apply ((mapFunctor h).map ψ) ((mapFunctor h).map φ) j j' i i').symm

/-- Faithfulness of a semiring-change functor `Mat[R] ⥤ Mat[S]` from an injective homomorphism. -/
theorem faithful_mapFunctor {R S : Type*} [Semiring R] [Semiring S] {h : R →+* S}
    (hh : Function.Injective h) : (mapFunctor h).Faithful where
  map_injective {a b} f g hfg := by
    apply hom_ext
    ext r c
    have hrc := congrFun (congrFun (congrArg toMatrix hfg) r) c
    exact hh hrc

/-- Fullness of a semiring-change functor `Mat[R] ⥤ Mat[S]` from a surjective homomorphism. -/
theorem full_mapFunctor {R S : Type*} [Semiring R] [Semiring S] {h : R →+* S}
    (hh : Function.Surjective h) : (mapFunctor h).Full where
  map_surjective {a b} f := by
    choose g hg using fun (r : Fin b.dim) (c : Fin a.dim) ↦ hh (toMatrix f r c)
    refine ⟨ofMatrix (Matrix.of g), ?_⟩
    apply hom_ext
    ext r c
    exact hg r c

/-- The inclusion functor `E : Mat[ℕ] ⥤ Mat[ℂ]` is faithful (§3.1, line 575). -/
instance instFaithfulMapFunctorNatToComplex : (mapFunctor natToComplex).Faithful :=
  faithful_mapFunctor natToComplex_injective

/-- The projection functor `P : Mat[ℕ] ⥤ Mat[𝔹]` is full (§3.1, line 575). -/
instance instFullMapFunctorBoolProj : (mapFunctor boolProj).Full :=
  full_mapFunctor boolProj_surjective

end MatCat

/-! ### Qubit Matrices, Bitstring Parity, and Binary Indexing -/

/-- A `(2 ^ n) × (2 ^ m)` matrix over a semiring `S`, representing a bond-dimension-2 tensor
with `m` input wires (columns indexed by `Fin m → Bool`) and `n` output wires (rows indexed by
`Fin n → Bool`). -/
public abbrev QubitMatrix (S : Type*) (m n : ℕ) :=
  Matrix (Fin n → Bool) (Fin m → Bool) S

/-- Big-endian binary encoding `(Fin k → Bool) ≃ Fin (2 ^ k)`, matching the lexicographic row and
column ordering of `Mat[S]` (§2.1, §3.1). -/
def bitTupleEquivFin : (k : ℕ) → (Fin k → Bool) ≃ Fin (2 ^ k)
  | 0 =>
    { toFun := fun _ ↦ ⟨0, Nat.one_pos⟩
      invFun := fun _ i ↦ Fin.elim0 i
      left_inv := fun x ↦ funext fun i ↦ Fin.elim0 i
      right_inv := fun i ↦ Fin.ext (by omega) }
  | k + 1 =>
    let step : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) :=
      { toFun := fun x ↦ (x 0, fun i ↦ x i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun x ↦ by
          funext i
          refine Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    let boolFin2 : Bool ≃ Fin 2 :=
      { toFun := fun b ↦ if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
        invFun := fun i ↦ decide (i.val = 1)
        left_inv := fun b ↦ by cases b <;> rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    let castPow : Fin (2 * 2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
      finCongr (by rw [pow_succ, mul_comm])
    (step.trans (Equiv.prodCongr boolFin2 (bitTupleEquivFin k))).trans
      (finProdFinEquiv.trans castPow)

/-- Parity (XOR sum) of a finite bitstring `Fin k → Bool`. -/
def xorSum {k : ℕ} (x : Fin k → Bool) : Bool :=
  (List.ofFn x).foldr xor false

@[simp]
theorem xorSum_zero (x : Fin 0 → Bool) : xorSum x = false := by rfl

theorem xorSum_succ {k : ℕ} (x : Fin (k + 1) → Bool) :
    xorSum x = xor (x 0) (xorSum fun i ↦ x i.succ) := by
  simp [xorSum, List.ofFn_succ]

theorem xorSum_cons {k : ℕ} (b : Bool) (x : Fin k → Bool) :
    xorSum (Fin.cons b x) = xor b (xorSum x) := by
  rw [xorSum_succ]
  simp

theorem xorSum_cast {m n : ℕ} (h : m = n) (x : Fin m → Bool) :
    xorSum (fun i : Fin n ↦ x (Fin.cast h.symm i)) = xorSum x := by
  subst h
  rfl

theorem xorSum_append {m n : ℕ} (x : Fin m → Bool) (y : Fin n → Bool) :
    xorSum (Fin.append x y) = xor (xorSum x) (xorSum y) := by
  induction m with
  | zero =>
    have h : ∀ i : Fin (0 + n), Fin.append x y i = y (Fin.cast (Nat.zero_add n) i) := by
      intro i
      simp [Fin.append, Fin.addCases]
    have hfun : Fin.append x y = fun i ↦ y (Fin.cast (Nat.zero_add n) i) := funext h
    rw [hfun, xorSum_cast (Nat.zero_add n).symm y, xorSum_zero, Bool.false_xor]
  | succ m ih =>
    have hcast : m + 1 + n = (m + n) + 1 := by omega
    have hfun : (fun i : Fin ((m + n) + 1) ↦ Fin.append x y (Fin.cast hcast.symm i)) =
        Fin.cons (x 0) (Fin.append (fun i ↦ x i.succ) y) := by
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp only [Fin.cons_zero, Fin.append, Fin.addCases]
        split_ifs with h0
        · congr 1
        · simp at h0
      · simp only [Fin.cons_succ]
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
        · have h1 : Fin.cast hcast.symm (Fin.castAdd n a).succ = Fin.castAdd n a.succ :=
            Fin.ext (by simp)
          rw [h1, Fin.append_left, Fin.append_left]
        · have h1 : Fin.cast hcast.symm (Fin.natAdd m b).succ = Fin.natAdd (m + 1) b :=
            Fin.ext (by simp; omega)
          rw [h1, Fin.append_right, Fin.append_right]
    rw [← xorSum_cast hcast (Fin.append x y), hfun, xorSum_cons, ih, xorSum_succ, Bool.xor_assoc]

theorem xorSum_const_false (k : ℕ) : xorSum (fun _ : Fin k ↦ false) = false := by
  induction k with
  | zero => rfl
  | succ k ih => rw [xorSum_succ]; simpa using ih

theorem xorSum_single_true {k : ℕ} (i₀ : Fin k) :
    xorSum (fun i : Fin k ↦ decide (i = i₀)) = true := by
  induction k with
  | zero => exact Fin.elim0 i₀
  | succ k ih =>
    rw [xorSum_succ]
    refine Fin.cases ?_ (fun j ↦ ?_) i₀
    · simp [xorSum_const_false]
    · simp only [Fin.succ_inj]
      have h0 : (0 : Fin (k + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      rw [decide_eq_false h0, Bool.false_xor]
      exact ih j

theorem xorSum_update {k : ℕ} (x : Fin k → Bool) (i₀ : Fin k) (b : Bool) :
    xorSum (Function.update x i₀ b) = xor (xorSum x) (xor (x i₀) b) := by
  induction k with
  | zero => exact Fin.elim0 i₀
  | succ k ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i₀
    · rw [xorSum_succ, xorSum_succ]
      simp only [Function.update_self]
      have htail : (fun i : Fin k ↦ Function.update x 0 b i.succ) = fun i ↦ x i.succ := by
        funext i
        exact Function.update_of_ne (Fin.succ_ne_zero i) b x
      rw [htail]
      cases x 0 <;> cases b <;> cases xorSum (fun i ↦ x i.succ) <;> decide
    · rw [xorSum_succ, xorSum_succ]
      have h0 : Function.update x j.succ b 0 = x 0 :=
        Function.update_of_ne (Fin.succ_ne_zero j).symm b x
      have htail : (fun i : Fin k ↦ Function.update x j.succ b i.succ) =
          Function.update (fun i ↦ x i.succ) j b := by
        funext i
        by_cases hij : i = j
        · subst hij; simp
        · simp [Function.update_of_ne hij, Function.update_of_ne (Fin.succ_inj.ne.mpr hij)]
      rw [h0, htail, ih]
      cases x 0 <;> cases x j.succ <;> cases b <;> cases xorSum (fun i ↦ x i.succ) <;> decide

/-- Left half of a bitstring on `Fin (m + n)`. -/
def splitLeft {m n : ℕ} (x : Fin (m + n) → Bool) : Fin m → Bool :=
  fun i ↦ x (Fin.castAdd n i)

/-- Right half of a bitstring on `Fin (m + n)`. -/
def splitRight {m n : ℕ} (x : Fin (m + n) → Bool) : Fin n → Bool :=
  fun j ↦ x (Fin.natAdd m j)

@[simp]
theorem splitLeft_apply {m n : ℕ} (x : Fin (m + n) → Bool) (i : Fin m) :
    splitLeft x i = x (Fin.castAdd n i) := by rfl

@[simp]
theorem splitRight_apply {m n : ℕ} (x : Fin (m + n) → Bool) (j : Fin n) :
    splitRight x j = x (Fin.natAdd m j) := by rfl

@[simp]
theorem splitLeft_append {m n : ℕ} (x : Fin m → Bool) (y : Fin n → Bool) :
    splitLeft (Fin.append x y) = x := by
  funext i
  simp [splitLeft, Fin.append_left]

@[simp]
theorem splitRight_append {m n : ℕ} (x : Fin m → Bool) (y : Fin n → Bool) :
    splitRight (Fin.append x y) = y := by
  funext j
  simp [splitRight, Fin.append_right]

@[simp]
theorem append_splitLeft_splitRight {m n : ℕ} (x : Fin (m + n) → Bool) :
    Fin.append (splitLeft x) (splitRight x) = x := by
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp [splitLeft]
  · simp [splitRight]

/-- Equivalence between `Fin (m + n) → Bool` and `(Fin m → Bool) × (Fin n → Bool)`. -/
def splitEquiv (m n : ℕ) : (Fin (m + n) → Bool) ≃ (Fin m → Bool) × (Fin n → Bool) where
  toFun x := (splitLeft x, splitRight x)
  invFun p := Fin.append p.1 p.2
  left_inv := append_splitLeft_splitRight
  right_inv p := Prod.ext (splitLeft_append p.1 p.2) (splitRight_append p.1 p.2)

@[simp] theorem splitEquiv_apply {m n : ℕ} (x : Fin (m + n) → Bool) :
    splitEquiv m n x = (splitLeft x, splitRight x) := by rfl

@[simp] theorem splitEquiv_symm_apply {m n : ℕ} (p : (Fin m → Bool) × (Fin n → Bool)) :
    (splitEquiv m n).symm p = Fin.append p.1 p.2 := by rfl

namespace QubitMatrix

variable {R S : Type*}

/-- Sequential composition `A ∘ B` (matrix product `A * B`) of qubit matrices. -/
def comp [Semiring S] {m k n : ℕ} (A : QubitMatrix S k n) (B : QubitMatrix S m k) :
    QubitMatrix S m n :=
  A * B

/-- Tensor product `A ⊗ B` of qubit matrices. -/
def tensor [CommSemiring S] {m₁ n₁ m₂ n₂ : ℕ}
    (A : QubitMatrix S m₁ n₁) (B : QubitMatrix S m₂ n₂) :
    QubitMatrix S (m₁ + m₂) (n₁ + n₂) :=
  Matrix.of fun x y ↦ A (splitLeft x) (splitLeft y) * B (splitRight x) (splitRight y)

@[simp]
theorem comp_apply [Semiring S] {m k n : ℕ} (A : QubitMatrix S k n) (B : QubitMatrix S m k)
    (x : Fin n → Bool) (y : Fin m → Bool) :
    comp A B x y = ∑ z : Fin k → Bool, A x z * B z y := by rfl

@[simp]
theorem tensor_apply [CommSemiring S] {m₁ n₁ m₂ n₂ : ℕ}
    (A : QubitMatrix S m₁ n₁) (B : QubitMatrix S m₂ n₂)
    (x : Fin (n₁ + n₂) → Bool) (y : Fin (m₁ + m₂) → Bool) :
    tensor A B x y = A (splitLeft x) (splitLeft y) * B (splitRight x) (splitRight y) := by rfl

theorem tensor_apply_append [CommSemiring S] {m₁ n₁ m₂ n₂ : ℕ}
    (A : QubitMatrix S m₁ n₁) (B : QubitMatrix S m₂ n₂)
    (x₁ : Fin n₁ → Bool) (x₂ : Fin n₂ → Bool)
    (y₁ : Fin m₁ → Bool) (y₂ : Fin m₂ → Bool) :
    tensor A B (Fin.append x₁ x₂) (Fin.append y₁ y₂) = A x₁ y₁ * B x₂ y₂ := by
  simp

theorem map_comp [Semiring R] [Semiring S] (h : R →+* S) {m k n : ℕ}
    (A : QubitMatrix R k n) (B : QubitMatrix R m k) :
    (comp A B).map h = comp (A.map h) (B.map h) := by
  ext x y
  simp [comp_apply, map_sum, map_mul]

theorem map_tensor [CommSemiring R] [CommSemiring S] (h : R →+* S) {m₁ n₁ m₂ n₂ : ℕ}
    (A : QubitMatrix R m₁ n₁) (B : QubitMatrix R m₂ n₂) :
    (tensor A B).map h = tensor (A.map h) (B.map h) := by
  ext x y
  simp [tensor_apply]

/-- Canonical transport of a `QubitMatrix S m n` into a morphism `2^m ⟶ 2^n` in `Mat[S]`. -/
def toMatCat {m n : ℕ} (A : QubitMatrix S m n) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) S :=
  Matrix.of fun r c ↦ A ((bitTupleEquivFin n).symm r) ((bitTupleEquivFin m).symm c)

theorem toMatCat_comp [Semiring S] {m k n : ℕ}
    (A : QubitMatrix S k n) (B : QubitMatrix S m k) :
    toMatCat (comp A B) =
      MatCat.toMatrix ((MatCat.ofMatrix (toMatCat B) ≫ MatCat.ofMatrix (toMatCat A) :
        (⟨2 ^ m⟩ : MatCat S) ⟶ ⟨2 ^ n⟩)) := by
  rw [MatCat.toMatrix_comp, MatCat.toMatrix_ofMatrix, MatCat.toMatrix_ofMatrix]
  ext r c
  simp only [toMatCat, Matrix.of_apply, comp_apply, Matrix.mul_apply]
  exact ((bitTupleEquivFin k).symm.sum_comp _).symm

/-- Matrix of a Z-spider with `m` inputs and `n` outputs (§2.1):
`|0⟩^⊗n ⟨0|^⊗m + |1⟩^⊗n ⟨1|^⊗m`. For `m = n = 0` this equals the scalar `2`. -/
def zSpiderMat (S : Type*) [CommSemiring S] (m n : ℕ) : QubitMatrix S m n :=
  Matrix.of fun x y ↦ ∑ b : Bool, if (∀ i, x i = b) ∧ (∀ j, y j = b) then 1 else 0

/-- Matrix of an `H(α)`-box with `m` inputs and `n` outputs (§2.1):
all entries equal `1` except the all-`true` entry which equals `α`. For `m = n = 0` this equals
the scalar `α`. -/
def hBoxMat (S : Type*) [CommSemiring S] (α : S) (m n : ℕ) : QubitMatrix S m n :=
  Matrix.of fun x y ↦ if (∀ i, x i = true) ∧ (∀ j, y j = true) then α else 1

/-- Matrix of a NOT-dot (`|0⟩⟨1| + |1⟩⟨0|`). -/
def notMat (S : Type*) [CommSemiring S] : QubitMatrix S 1 1 :=
  Matrix.of fun x y ↦ if x 0 = !y 0 then 1 else 0

/-- Matrix of an X-spider of phase `a ∈ Bool` (`false` = even parity, `true` = odd parity)
with `m` inputs and `n` outputs (§2.1, lines 314–328). -/
def xSpiderMat (S : Type*) [CommSemiring S] (a : Bool) (m n : ℕ) : QubitMatrix S m n :=
  Matrix.of fun x y ↦ if xor (xorSum x) (xorSum y) = a then 1 else 0

/-- Matrix of a straight identity wire `|0⟩⟨0| + |1⟩⟨1|`. -/
def idWireMat (S : Type*) [CommSemiring S] : QubitMatrix S 1 1 :=
  Matrix.of fun x y ↦ if x 0 = y 0 then 1 else 0

/-- Matrix of a wire cup `|00⟩ + |11⟩`. -/
def cupMat (S : Type*) [CommSemiring S] : QubitMatrix S 0 2 :=
  Matrix.of fun x _ ↦ if x 0 = x 1 then 1 else 0

/-- Matrix of a wire cap `⟨00| + ⟨11|`. -/
def capMat (S : Type*) [CommSemiring S] : QubitMatrix S 2 0 :=
  Matrix.of fun _ y ↦ if y 0 = y 1 then 1 else 0

/-- Matrix of a wire crossing (swap) on two qubits. -/
def swapMat (S : Type*) [CommSemiring S] : QubitMatrix S 2 2 :=
  Matrix.of fun x y ↦ if x 0 = y 1 ∧ x 1 = y 0 then 1 else 0

/-- Computational basis ket `|b⟩` (`0` inputs, `1` output). -/
def basisKetMat (S : Type*) [CommSemiring S] (b : Bool) : QubitMatrix S 0 1 :=
  Matrix.of fun x _ ↦ if x 0 = b then 1 else 0

/-- Computational basis bra `⟨b|` (`1` input, `0` outputs). -/
def basisBraMat (S : Type*) [CommSemiring S] (b : Bool) : QubitMatrix S 1 0 :=
  Matrix.of fun _ y ↦ if y 0 = b then 1 else 0

@[simp]
theorem zSpiderMat_apply [CommSemiring S] (m n : ℕ) (x : Fin n → Bool) (y : Fin m → Bool) :
    zSpiderMat S m n x y = ∑ b : Bool, if (∀ i, x i = b) ∧ (∀ j, y j = b) then 1 else 0 := by rfl

@[simp]
theorem hBoxMat_apply [CommSemiring S] (α : S) (m n : ℕ) (x : Fin n → Bool) (y : Fin m → Bool) :
    hBoxMat S α m n x y = if (∀ i, x i = true) ∧ (∀ j, y j = true) then α else 1 := by rfl

@[simp]
theorem notMat_apply [CommSemiring S] (x y : Fin 1 → Bool) :
    notMat S x y = if x 0 = !y 0 then 1 else 0 := by rfl

@[simp]
theorem xSpiderMat_apply [CommSemiring S] (a : Bool) (m n : ℕ)
    (x : Fin n → Bool) (y : Fin m → Bool) :
    xSpiderMat S a m n x y = if xor (xorSum x) (xorSum y) = a then 1 else 0 := by rfl

@[simp]
theorem idWireMat_apply [CommSemiring S] (x y : Fin 1 → Bool) :
    idWireMat S x y = if x 0 = y 0 then 1 else 0 := by rfl

@[simp]
theorem cupMat_apply [CommSemiring S] (x : Fin 2 → Bool) (y : Fin 0 → Bool) :
    cupMat S x y = if x 0 = x 1 then 1 else 0 := by rfl

@[simp]
theorem capMat_apply [CommSemiring S] (x : Fin 0 → Bool) (y : Fin 2 → Bool) :
    capMat S x y = if y 0 = y 1 then 1 else 0 := by rfl

@[simp]
theorem swapMat_apply [CommSemiring S] (x y : Fin 2 → Bool) :
    swapMat S x y = if x 0 = y 1 ∧ x 1 = y 0 then 1 else 0 := by rfl

@[simp]
theorem basisKetMat_apply [CommSemiring S] (b : Bool) (x : Fin 1 → Bool) (y : Fin 0 → Bool) :
    basisKetMat S b x y = if x 0 = b then 1 else 0 := by rfl

@[simp]
theorem basisBraMat_apply [CommSemiring S] (b : Bool) (x : Fin 0 → Bool) (y : Fin 1 → Bool) :
    basisBraMat S b x y = if y 0 = b then 1 else 0 := by rfl

theorem zSpiderMat_zero_zero [CommSemiring S] :
    zSpiderMat S 0 0 (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j) = 2 := by
  simp [zSpiderMat]

theorem hBoxMat_zero_zero [CommSemiring S] (α : S) :
    hBoxMat S α 0 0 (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j) = α := by
  simp [hBoxMat]

theorem map_zSpiderMat [CommSemiring R] [CommSemiring S] (h : R →+* S) (m n : ℕ) :
    (zSpiderMat R m n).map h = zSpiderMat S m n := by
  ext x y
  simp only [Matrix.map_apply, zSpiderMat_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs <;> simp

theorem map_hBoxMat [CommSemiring R] [CommSemiring S] (h : R →+* S) (α : R) (m n : ℕ) :
    (hBoxMat R α m n).map h = hBoxMat S (h α) m n := by
  ext x y
  simp only [Matrix.map_apply, hBoxMat_apply]
  split_ifs <;> simp

theorem map_notMat [CommSemiring R] [CommSemiring S] (h : R →+* S) :
    (notMat R).map h = notMat S := by
  ext x y
  simp only [Matrix.map_apply, notMat_apply]
  split_ifs <;> simp

theorem map_xSpiderMat [CommSemiring R] [CommSemiring S] (h : R →+* S) (a : Bool) (m n : ℕ) :
    (xSpiderMat R a m n).map h = xSpiderMat S a m n := by
  ext x y
  simp only [Matrix.map_apply, xSpiderMat_apply]
  split_ifs <;> simp

end QubitMatrix

/-! ### ZH-Calculus Diagrams and Derived Generators (§2.1) -/

universe u

/-- Inductive syntax of ZH-calculus diagrams over scalar type `R` with `m` input wires and `n`
output wires (§2.1). -/
inductive ZHDiagram (R : Type u) : ℕ → ℕ → Type u
  /-- Z-spider (white dot) with `m` inputs and `n` outputs. -/
  | zSpider (m n : ℕ) : ZHDiagram R m n
  /-- H-box labelled by `α : R` with `m` inputs and `n` outputs. -/
  | hBox (α : R) (m n : ℕ) : ZHDiagram R m n
  /-- Straight identity wire. -/
  | idWire : ZHDiagram R 1 1
  /-- Wire cup (`0` inputs, `2` outputs). -/
  | cup : ZHDiagram R 0 2
  /-- Wire cap (`2` inputs, `0` outputs). -/
  | cap : ZHDiagram R 2 0
  /-- Wire crossing (swap on `2` wires). -/
  | swap : ZHDiagram R 2 2
  /-- Sequential composition `d₂ ∘ d₁` (`d₁` followed by `d₂`). -/
  | comp {m k n : ℕ} (d₂ : ZHDiagram R k n) (d₁ : ZHDiagram R m k) : ZHDiagram R m n
  /-- Parallel juxtaposition (tensor product) `d₁ ⊗ d₂`. -/
  | tensor {m₁ n₁ m₂ n₂ : ℕ} (d₁ : ZHDiagram R m₁ n₁) (d₂ : ZHDiagram R m₂ n₂) :
      ZHDiagram R (m₁ + m₂) (n₁ + n₂)

namespace ZHDiagram

/-- Matrix interpretation `⟦ · ⟧` of a `ZHDiagram R m n` in `QubitMatrix R m n` (§2.1). -/
def eval {R : Type u} [CommSemiring R] : {m n : ℕ} → ZHDiagram R m n → QubitMatrix R m n
  | _, _, .zSpider m n => QubitMatrix.zSpiderMat R m n
  | _, _, .hBox α m n => QubitMatrix.hBoxMat R α m n
  | _, _, .idWire => QubitMatrix.idWireMat R
  | _, _, .cup => QubitMatrix.cupMat R
  | _, _, .cap => QubitMatrix.capMat R
  | _, _, .swap => QubitMatrix.swapMat R
  | _, _, .comp d₂ d₁ => QubitMatrix.comp d₂.eval d₁.eval
  | _, _, .tensor d₁ d₂ => QubitMatrix.tensor d₁.eval d₂.eval

@[simp] theorem eval_zSpider {R : Type u} [CommSemiring R] (m n : ℕ) :
    (zSpider m n : ZHDiagram R m n).eval = QubitMatrix.zSpiderMat R m n := by rfl

@[simp] theorem eval_hBox {R : Type u} [CommSemiring R] (α : R) (m n : ℕ) :
    (hBox α m n : ZHDiagram R m n).eval = QubitMatrix.hBoxMat R α m n := by rfl

@[simp] theorem eval_idWire {R : Type u} [CommSemiring R] :
    (idWire : ZHDiagram R 1 1).eval = QubitMatrix.idWireMat R := by rfl

@[simp] theorem eval_cup {R : Type u} [CommSemiring R] :
    (cup : ZHDiagram R 0 2).eval = QubitMatrix.cupMat R := by rfl

@[simp] theorem eval_cap {R : Type u} [CommSemiring R] :
    (cap : ZHDiagram R 2 0).eval = QubitMatrix.capMat R := by rfl

@[simp] theorem eval_swap {R : Type u} [CommSemiring R] :
    (swap : ZHDiagram R 2 2).eval = QubitMatrix.swapMat R := by rfl

@[simp] theorem eval_comp {R : Type u} [CommSemiring R] {m k n : ℕ}
    (d₂ : ZHDiagram R k n) (d₁ : ZHDiagram R m k) :
    (comp d₂ d₁).eval = QubitMatrix.comp d₂.eval d₁.eval := by rfl

@[simp] theorem eval_tensor {R : Type u} [CommSemiring R] {m₁ n₁ m₂ n₂ : ℕ}
    (d₁ : ZHDiagram R m₁ n₁) (d₂ : ZHDiagram R m₂ n₂) :
    (tensor d₁ d₂).eval = QubitMatrix.tensor d₁.eval d₂.eval := by rfl

/-- Parallel bundle of `k` copies of a `(1, 1)` diagram `d`. -/
def wirePow {R : Type u} [One R] (d : ZHDiagram R 1 1) : (k : ℕ) → ZHDiagram R k k
  | 0 => hBox 1 0 0
  | k + 1 => tensor (wirePow d k) d

@[simp] theorem wirePow_zero {R : Type u} [One R] (d : ZHDiagram R 1 1) :
    wirePow d 0 = hBox 1 0 0 := by rfl

@[simp] theorem wirePow_succ {R : Type u} [One R] (d : ZHDiagram R 1 1) (k : ℕ) :
    wirePow d (k + 1) = tensor (wirePow d k) d := by rfl

/-- Unlabelled Hadamard box `H(-1)` of arity `(1, 1)` (§2.1, line 269). -/
def hadamard : ZHDiagram ℂ 1 1 := hBox (-1) 1 1

@[simp] theorem eval_hadamard : hadamard.eval = QubitMatrix.hBoxMat ℂ (-1) 1 1 := by rfl

/-- Derived X-spider (gray dot) in `ZHDiagram ℂ` (§2.1, Eq. (1), `X-spider-dfn.tikz`):
scalar `H(1/2)` tensored with `H(-1)^⊗n ∘ Z(m, n) ∘ H(-1)^⊗m`. -/
noncomputable def xSpider (m n : ℕ) : ZHDiagram ℂ m n :=
  let core := comp (wirePow hadamard n) (comp (zSpider m n) (wirePow hadamard m))
  let sc : ZHDiagram ℂ 0 0 := hBox ((2 : ℂ)⁻¹) 0 0
  have h0 : 0 + m = m := Nat.zero_add m
  have h1 : 0 + n = n := Nat.zero_add n
  h0 ▸ h1 ▸ tensor sc core

theorem xSpider_eq (m n : ℕ) :
    xSpider m n =
      (Nat.zero_add m) ▸ (Nat.zero_add n) ▸
        tensor (hBox ((2 : ℂ)⁻¹) 0 0)
          (comp (wirePow hadamard n) (comp (zSpider m n) (wirePow hadamard m))) := by rfl

/-- Derived NOT-dot (Pauli `X`) in `ZHDiagram ℂ` (§2.1, Eq. (1), `negate-dfn.tikz`):
scalar `H(1/2)` tensored with `H(-1) ∘ Z(2, 1) ∘ (id ⊗ H(-1)(0, 1)) ∘ H(-1)`. -/
noncomputable def notGadget : ZHDiagram ℂ 1 1 :=
  let leg : ZHDiagram ℂ 1 2 := tensor idWire (hBox (-1) 0 1)
  let mid : ZHDiagram ℂ 1 1 := comp (zSpider 2 1) leg
  let core : ZHDiagram ℂ 1 1 := comp hadamard (comp mid hadamard)
  let sc : ZHDiagram ℂ 0 0 := hBox ((2 : ℂ)⁻¹) 0 0
  (Nat.zero_add 1) ▸ (Nat.zero_add 1) ▸ tensor sc core

theorem notGadget_eq :
    notGadget =
      (Nat.zero_add 1) ▸ (Nat.zero_add 1) ▸
        tensor (hBox ((2 : ℂ)⁻¹) 0 0)
          (comp hadamard (comp (comp (zSpider 2 1) (tensor idWire (hBox (-1) 0 1))) hadamard)) :=
  by rfl

/-- Derived negated X-spider (`X_neg`, odd-parity gray dot) in `ZHDiagram ℂ` (§2.1, line 312). -/
noncomputable def xNegSpider (m n : ℕ) : ZHDiagram ℂ m n :=
  let ket1 : ZHDiagram ℂ 0 1 := comp notGadget (xSpider 0 1)
  let plug : ZHDiagram ℂ m (m + 1) :=
    (Nat.add_zero m) ▸ tensor (wirePow idWire m) ket1
  comp (xSpider (m + 1) n) plug

theorem xNegSpider_eq (m n : ℕ) :
    xNegSpider m n =
      comp (xSpider (m + 1) n)
        ((Nat.add_zero m) ▸ tensor (wirePow idWire m) (comp notGadget (xSpider 0 1))) := by rfl

/-- Compact phased X-spider notation `X(a)` for `a ∈ Bool` (§2.1, line 325):
`false ↦ xSpider m n`, `true ↦ xNegSpider m n`. -/
noncomputable def phasedXSpider (a : Bool) (m n : ℕ) : ZHDiagram ℂ m n :=
  if a then xNegSpider m n else xSpider m n

@[simp] theorem phasedXSpider_false (m n : ℕ) :
    phasedXSpider false m n = xSpider m n := by rfl

@[simp] theorem phasedXSpider_true (m n : ℕ) :
    phasedXSpider true m n = xNegSpider m n := by rfl

end ZHDiagram

/-! ### `NatZH` Diagrams (Definition 3.1, §3.3) -/

/-- Inductive syntax of `NatZH` diagrams (Definition 3.1, `zh-sat.tex:646–658`):
ZH diagrams generated from Z-spiders, `ℕ`-labelled H-boxes, and NOT-dots, together with
monoidal wiring (`idWire`, `cup`, `cap`, `swap`, `comp`, `tensor`). -/
inductive NatZHDiagram : ℕ → ℕ → Type
  /-- Z-spider (white dot) with `m` inputs and `n` outputs. -/
  | zSpider (m n : ℕ) : NatZHDiagram m n
  /-- `ℕ`-labelled H-box with `m` inputs and `n` outputs. -/
  | hBox (a : ℕ) (m n : ℕ) : NatZHDiagram m n
  /-- NOT-dot (`|0⟩⟨1| + |1⟩⟨0|`). -/
  | notGate : NatZHDiagram 1 1
  /-- Straight identity wire. -/
  | idWire : NatZHDiagram 1 1
  /-- Wire cup (`0` inputs, `2` outputs). -/
  | cup : NatZHDiagram 0 2
  /-- Wire cap (`2` inputs, `0` outputs). -/
  | cap : NatZHDiagram 2 0
  /-- Wire crossing (swap on `2` wires). -/
  | swap : NatZHDiagram 2 2
  /-- Sequential composition `d₂ ∘ d₁`. -/
  | comp {m k n : ℕ} (d₂ : NatZHDiagram k n) (d₁ : NatZHDiagram m k) : NatZHDiagram m n
  /-- Parallel juxtaposition (tensor product) `d₁ ⊗ d₂`. -/
  | tensor {m₁ n₁ m₂ n₂ : ℕ} (d₁ : NatZHDiagram m₁ n₁) (d₂ : NatZHDiagram m₂ n₂) :
      NatZHDiagram (m₁ + m₂) (n₁ + n₂)

namespace NatZHDiagram

/-- Matrix interpretation of a `NatZHDiagram m n` over any commutative semiring `S`
(in particular `ℕ`, `ℂ`, and `BoolSemiring`). -/
def eval (S : Type*) [CommSemiring S] : {m n : ℕ} → NatZHDiagram m n → QubitMatrix S m n
  | _, _, .zSpider m n => QubitMatrix.zSpiderMat S m n
  | _, _, .hBox a m n => QubitMatrix.hBoxMat S (a : S) m n
  | _, _, .notGate => QubitMatrix.notMat S
  | _, _, .idWire => QubitMatrix.idWireMat S
  | _, _, .cup => QubitMatrix.cupMat S
  | _, _, .cap => QubitMatrix.capMat S
  | _, _, .swap => QubitMatrix.swapMat S
  | _, _, .comp d₂ d₁ => QubitMatrix.comp (d₂.eval S) (d₁.eval S)
  | _, _, .tensor d₁ d₂ => QubitMatrix.tensor (d₁.eval S) (d₂.eval S)

@[simp] theorem eval_zSpider (S : Type*) [CommSemiring S] (m n : ℕ) :
    (zSpider m n).eval S = QubitMatrix.zSpiderMat S m n := by rfl

@[simp] theorem eval_hBox (S : Type*) [CommSemiring S] (a m n : ℕ) :
    (hBox a m n).eval S = QubitMatrix.hBoxMat S (a : S) m n := by rfl

@[simp] theorem eval_notGate (S : Type*) [CommSemiring S] :
    notGate.eval S = QubitMatrix.notMat S := by rfl

@[simp] theorem eval_idWire (S : Type*) [CommSemiring S] :
    idWire.eval S = QubitMatrix.idWireMat S := by rfl

@[simp] theorem eval_cup (S : Type*) [CommSemiring S] :
    cup.eval S = QubitMatrix.cupMat S := by rfl

@[simp] theorem eval_cap (S : Type*) [CommSemiring S] :
    cap.eval S = QubitMatrix.capMat S := by rfl

@[simp] theorem eval_swap (S : Type*) [CommSemiring S] :
    swap.eval S = QubitMatrix.swapMat S := by rfl

@[simp] theorem eval_comp (S : Type*) [CommSemiring S] {m k n : ℕ}
    (d₂ : NatZHDiagram k n) (d₁ : NatZHDiagram m k) :
    (comp d₂ d₁).eval S = QubitMatrix.comp (d₂.eval S) (d₁.eval S) := by rfl

@[simp] theorem eval_tensor (S : Type*) [CommSemiring S] {m₁ n₁ m₂ n₂ : ℕ}
    (d₁ : NatZHDiagram m₁ n₁) (d₂ : NatZHDiagram m₂ n₂) :
    (tensor d₁ d₂).eval S = QubitMatrix.tensor (d₁.eval S) (d₂.eval S) := by rfl

/-- Semantic change of semiring for `NatZHDiagram` along any semiring homomorphism `h : R →+* S`. -/
theorem map_eval {R S : Type*} [CommSemiring R] [CommSemiring S] (h : R →+* S)
    {m n : ℕ} (d : NatZHDiagram m n) :
    (d.eval R).map h = d.eval S := by
  induction d with
  | zSpider m n => exact QubitMatrix.map_zSpiderMat h m n
  | hBox a m n =>
    rw [eval_hBox, QubitMatrix.map_hBoxMat, map_natCast, eval_hBox]
  | notGate => exact QubitMatrix.map_notMat h
  | idWire =>
    ext x y; simp only [eval_idWire, Matrix.map_apply, QubitMatrix.idWireMat_apply]
    split_ifs <;> simp
  | cup =>
    ext x y; simp only [eval_cup, Matrix.map_apply, QubitMatrix.cupMat_apply]
    split_ifs <;> simp
  | cap =>
    ext x y; simp only [eval_cap, Matrix.map_apply, QubitMatrix.capMat_apply]
    split_ifs <;> simp
  | swap =>
    ext x y; simp only [eval_swap, Matrix.map_apply, QubitMatrix.swapMat_apply]
    split_ifs <;> simp
  | comp d₂ d₁ ih₂ ih₁ =>
    rw [eval_comp, QubitMatrix.map_comp, ih₂, ih₁, eval_comp]
  | tensor d₁ d₂ ih₁ ih₂ =>
    rw [eval_tensor, QubitMatrix.map_tensor, ih₁, ih₂, eval_tensor]

/-- Canonical embedding of `NatZH` diagrams into `ZHDiagram ℂ` (§3.3), translating `notGate` to
the derived `ZHDiagram.notGadget` of Eq. (1). -/
noncomputable def toZHDiagram : {m n : ℕ} → NatZHDiagram m n → ZHDiagram ℂ m n
  | _, _, .zSpider m n => .zSpider m n
  | _, _, .hBox a m n => .hBox (a : ℂ) m n
  | _, _, .notGate => ZHDiagram.notGadget
  | _, _, .idWire => .idWire
  | _, _, .cup => .cup
  | _, _, .cap => .cap
  | _, _, .swap => .swap
  | _, _, .comp d₂ d₁ => .comp d₂.toZHDiagram d₁.toZHDiagram
  | _, _, .tensor d₁ d₂ => .tensor d₁.toZHDiagram d₂.toZHDiagram

@[simp] theorem toZHDiagram_zSpider (m n : ℕ) :
    (zSpider m n).toZHDiagram = ZHDiagram.zSpider m n := by rfl

@[simp] theorem toZHDiagram_hBox (a m n : ℕ) :
    (hBox a m n).toZHDiagram = ZHDiagram.hBox (a : ℂ) m n := by rfl

@[simp] theorem toZHDiagram_notGate :
    notGate.toZHDiagram = ZHDiagram.notGadget := by rfl

@[simp] theorem toZHDiagram_idWire :
    idWire.toZHDiagram = ZHDiagram.idWire := by rfl

@[simp] theorem toZHDiagram_cup :
    cup.toZHDiagram = ZHDiagram.cup := by rfl

@[simp] theorem toZHDiagram_cap :
    cap.toZHDiagram = ZHDiagram.cap := by rfl

@[simp] theorem toZHDiagram_swap :
    swap.toZHDiagram = ZHDiagram.swap := by rfl

@[simp] theorem toZHDiagram_comp {m k n : ℕ} (d₂ : NatZHDiagram k n) (d₁ : NatZHDiagram m k) :
    (comp d₂ d₁).toZHDiagram = ZHDiagram.comp d₂.toZHDiagram d₁.toZHDiagram := by rfl

@[simp] theorem toZHDiagram_tensor {m₁ n₁ m₂ n₂ : ℕ}
    (d₁ : NatZHDiagram m₁ n₁) (d₂ : NatZHDiagram m₂ n₂) :
    (tensor d₁ d₂).toZHDiagram = ZHDiagram.tensor d₁.toZHDiagram d₂.toZHDiagram := by rfl

/-- Predicate characterizing the `#SAT` generator fragment `⟨Z-spider, H(0), NOT⟩` of
Theorem 2.1 (`zh-sat.tex:390–403`): every H-box in the diagram has label `0`. -/
def UsesOnlySATGenerators : {m n : ℕ} → NatZHDiagram m n → Prop
  | _, _, .zSpider _ _ => True
  | _, _, .hBox a _ _ => a = 0
  | _, _, .notGate => True
  | _, _, .idWire => True
  | _, _, .cup => True
  | _, _, .cap => True
  | _, _, .swap => True
  | _, _, .comp d₂ d₁ => d₂.UsesOnlySATGenerators ∧ d₁.UsesOnlySATGenerators
  | _, _, .tensor d₁ d₂ => d₁.UsesOnlySATGenerators ∧ d₂.UsesOnlySATGenerators

@[simp] theorem usesOnlySATGenerators_zSpider (m n : ℕ) :
    (zSpider m n).UsesOnlySATGenerators := by trivial

@[simp] theorem usesOnlySATGenerators_hBox (a m n : ℕ) :
    (hBox a m n).UsesOnlySATGenerators ↔ a = 0 := by rfl

@[simp] theorem usesOnlySATGenerators_notGate : notGate.UsesOnlySATGenerators := by trivial

@[simp] theorem usesOnlySATGenerators_idWire : idWire.UsesOnlySATGenerators := by trivial

@[simp] theorem usesOnlySATGenerators_cup : cup.UsesOnlySATGenerators := by trivial

@[simp] theorem usesOnlySATGenerators_cap : cap.UsesOnlySATGenerators := by trivial

@[simp] theorem usesOnlySATGenerators_swap : swap.UsesOnlySATGenerators := by trivial

@[simp] theorem usesOnlySATGenerators_comp {m k n : ℕ}
    (d₂ : NatZHDiagram k n) (d₁ : NatZHDiagram m k) :
    (comp d₂ d₁).UsesOnlySATGenerators ↔
      d₂.UsesOnlySATGenerators ∧ d₁.UsesOnlySATGenerators := by rfl

@[simp] theorem usesOnlySATGenerators_tensor {m₁ n₁ m₂ n₂ : ℕ}
    (d₁ : NatZHDiagram m₁ n₁) (d₂ : NatZHDiagram m₂ n₂) :
    (tensor d₁ d₂).UsesOnlySATGenerators ↔
      d₁.UsesOnlySATGenerators ∧ d₂.UsesOnlySATGenerators := by rfl

/-- Predicate characterizing the `#2SAT` generator fragment of Eq. (4) (`zh-sat.tex:794`):
every H-box in the diagram is a binary `H(0)`-box (`a = 0` and `m + n = 2`). -/
def UsesOnlyTwoSATGenerators : {m n : ℕ} → NatZHDiagram m n → Prop
  | _, _, .zSpider _ _ => True
  | _, _, .hBox a m n => a = 0 ∧ m + n = 2
  | _, _, .notGate => True
  | _, _, .idWire => True
  | _, _, .cup => True
  | _, _, .cap => True
  | _, _, .swap => True
  | _, _, .comp d₂ d₁ => d₂.UsesOnlyTwoSATGenerators ∧ d₁.UsesOnlyTwoSATGenerators
  | _, _, .tensor d₁ d₂ => d₁.UsesOnlyTwoSATGenerators ∧ d₂.UsesOnlyTwoSATGenerators

@[simp] theorem usesOnlyTwoSATGenerators_zSpider (m n : ℕ) :
    (zSpider m n).UsesOnlyTwoSATGenerators := by trivial

@[simp] theorem usesOnlyTwoSATGenerators_hBox (a m n : ℕ) :
    (hBox a m n).UsesOnlyTwoSATGenerators ↔ a = 0 ∧ m + n = 2 := by rfl

@[simp] theorem usesOnlyTwoSATGenerators_notGate : notGate.UsesOnlyTwoSATGenerators := by trivial

@[simp] theorem usesOnlyTwoSATGenerators_idWire : idWire.UsesOnlyTwoSATGenerators := by trivial

@[simp] theorem usesOnlyTwoSATGenerators_cup : cup.UsesOnlyTwoSATGenerators := by trivial

@[simp] theorem usesOnlyTwoSATGenerators_cap : cap.UsesOnlyTwoSATGenerators := by trivial

@[simp] theorem usesOnlyTwoSATGenerators_swap : swap.UsesOnlyTwoSATGenerators := by trivial

@[simp] theorem usesOnlyTwoSATGenerators_comp {m k n : ℕ}
    (d₂ : NatZHDiagram k n) (d₁ : NatZHDiagram m k) :
    (comp d₂ d₁).UsesOnlyTwoSATGenerators ↔
      d₂.UsesOnlyTwoSATGenerators ∧ d₁.UsesOnlyTwoSATGenerators := by rfl

@[simp] theorem usesOnlyTwoSATGenerators_tensor {m₁ n₁ m₂ n₂ : ℕ}
    (d₁ : NatZHDiagram m₁ n₁) (d₂ : NatZHDiagram m₂ n₂) :
    (tensor d₁ d₂).UsesOnlyTwoSATGenerators ↔
      d₁.UsesOnlyTwoSATGenerators ∧ d₂.UsesOnlyTwoSATGenerators := by rfl

/-- Parallel bundle of `k` copies of a `(1, 1)` `NatZHDiagram`. -/
def wirePow (d : NatZHDiagram 1 1) : (k : ℕ) → NatZHDiagram k k
  | 0 => hBox 1 0 0
  | k + 1 => tensor (wirePow d k) d

/-- Scalar `1` diagram built purely from `⟨Z-spider, H(0)⟩` (`⟨0| · (|0⟩ + |1⟩) = 1`). -/
def scalarOne : NatZHDiagram 0 0 :=
  comp (zSpider 1 0) (hBox 0 0 1)

@[simp]
theorem eval_scalarOne (S : Type*) [CommSemiring S] :
    scalarOne.eval S (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j) = 1 := by
  simp only [scalarOne, eval_comp, QubitMatrix.comp_apply, eval_zSpider, eval_hBox,
    QubitMatrix.zSpiderMat_apply, QubitMatrix.hBoxMat_apply, Nat.cast_zero]
  have hsum : (∑ z : Fin 1 → Bool,
      (∑ b : Bool, if (∀ i : Fin 0, Fin.elim0 i = b) ∧ (∀ j : Fin 1, z j = b) then (1 : S) else 0) *
      (if (∀ i : Fin 1, z i = true) ∧ (∀ j : Fin 0, Fin.elim0 j = true) then (0 : S) else 1)) =
      ∑ z : Fin 1 → Bool, if z 0 = true then 0 else 1 := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hz : (∑ b : Bool, if (∀ i : Fin 0, Fin.elim0 i = b) ∧ (∀ j : Fin 1, z j = b)
        then (1 : S) else 0) = 1 := by
      rw [Fintype.sum_bool]
      cases hz0 : z 0
      · simp [Fin.forall_fin_one, hz0]
      · simp [Fin.forall_fin_one, hz0]
    rw [hz, one_mul]
    simp [Fin.forall_fin_one]
  rw [hsum]
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool)
    (fun z : Fin 1 → Bool ↦ if z 0 = true then (0 : S) else 1)
    (fun b : Bool ↦ if b = true then (0 : S) else 1) (fun _ ↦ rfl), Fintype.sum_bool]
  simp

theorem usesOnlySATGenerators_scalarOne : scalarOne.UsesOnlySATGenerators :=
  ⟨trivial, rfl⟩

/-- Parallel bundle of `k` identity wires (`UsesOnlySATGenerators` holds unconditionally). -/
def idWires : (k : ℕ) → NatZHDiagram k k
  | 0 => scalarOne
  | k + 1 => tensor (idWires k) idWire

/-- `idWires k` evaluates to the identity matrix on `Fin k → Bool` over any semiring `S`. -/
theorem eval_idWires (S : Type*) [CommSemiring S] (k : ℕ)
    (x y : Fin k → Bool) :
    (idWires k).eval S x y = if x = y then 1 else 0 := by
  induction k with
  | zero =>
    have hxy : x = y := funext fun i ↦ Fin.elim0 i
    subst hxy
    have hx : x = fun i ↦ Fin.elim0 i := funext fun i ↦ Fin.elim0 i
    subst hx
    simp [idWires]
  | succ k ih =>
    simp only [idWires, eval_tensor, QubitMatrix.tensor_apply, eval_idWire,
      QubitMatrix.idWireMat_apply, ih]
    by_cases hlast : splitRight (m := k) (n := 1) x 0 = splitRight (m := k) (n := 1) y 0
    · by_cases hinit : splitLeft (m := k) (n := 1) x = splitLeft (m := k) (n := 1) y
      · have hxy : x = y := by
          rw [← append_splitLeft_splitRight x, ← append_splitLeft_splitRight y, hinit]
          congr 1
          funext j
          fin_cases j
          exact hlast
        simp [hxy]
      · have hxy : x ≠ y := fun h ↦ hinit (by subst h; rfl)
        simp [hinit, hxy]
    · have hxy : x ≠ y := fun h ↦ hlast (by subst h; rfl)
      simp only [splitRight_apply] at hlast
      simp [hlast, hxy]

theorem usesOnlySATGenerators_idWires (k : ℕ) : (idWires k).UsesOnlySATGenerators := by
  induction k with
  | zero => exact usesOnlySATGenerators_scalarOne
  | succ k ih => exact ⟨ih, trivial⟩

/-- Parallel bundle of `k` copies of `notGate` (evaluated to `x = !y` entrywise). -/
def notWires : (k : ℕ) → NatZHDiagram k k
  | 0 => scalarOne
  | k + 1 => tensor (notWires k) notGate

theorem eval_notWires (S : Type*) [CommSemiring S] (k : ℕ) (x y : Fin k → Bool) :
    (notWires k).eval S x y = if ∀ i, x i = !y i then 1 else 0 := by
  induction k with
  | zero =>
    have hx : x = fun i ↦ Fin.elim0 i := funext fun i ↦ Fin.elim0 i
    have hy : y = fun i ↦ Fin.elim0 i := funext fun i ↦ Fin.elim0 i
    subst hx; subst hy
    simp [notWires]
  | succ k ih =>
    simp only [notWires, eval_tensor, QubitMatrix.tensor_apply, eval_notGate,
      QubitMatrix.notMat_apply, ih, splitLeft, splitRight, Fin.forall_fin_succ']
    have hsplit : (Fin.natAdd k (0 : Fin 1)) = Fin.last k := Fin.ext (by simp)
    have hcast : ∀ i : Fin k, Fin.castAdd 1 i = i.castSucc := fun _ ↦ rfl
    simp only [hsplit, hcast]
    by_cases hi : ∀ i : Fin k, x i.castSucc = !y i.castSucc <;>
      by_cases hl : x (Fin.last k) = !y (Fin.last k) <;> simp [hi, hl]

theorem usesOnlySATGenerators_notWires (k : ℕ) : (notWires k).UsesOnlySATGenerators := by
  induction k with
  | zero => exact usesOnlySATGenerators_scalarOne
  | succ k ih => exact ⟨ih, trivial⟩

/-- Optional NOT-dot on a single wire: `false ↦ idWire`, `true ↦ notGate`. -/
def maybeNot (b : Bool) : NatZHDiagram 1 1 :=
  if b then notGate else idWire

@[simp]
theorem eval_maybeNot (S : Type*) [CommSemiring S] (b : Bool) (x y : Fin 1 → Bool) :
    (maybeNot b).eval S x y = if x 0 = xor (y 0) b then 1 else 0 := by
  cases b <;> simp [maybeNot]

theorem usesOnlySATGenerators_maybeNot (b : Bool) : (maybeNot b).UsesOnlySATGenerators := by
  cases b <;> trivial

theorem usesOnlyTwoSATGenerators_maybeNot (b : Bool) : (maybeNot b).UsesOnlyTwoSATGenerators := by
  cases b <;> trivial

/-- Indexing box `b̄` (`indexing-box.tikz`, `zh-sat.tex:347–350`):
`(NOT)^{1 - b_1} ⊗ ... ⊗ (NOT)^{1 - b_n}`, negating wire `i` when `b i = false`. -/
def indexBox : {n : ℕ} → (Fin n → Bool) → NatZHDiagram n n
  | 0, _ => scalarOne
  | n + 1, b => tensor (indexBox fun i : Fin n ↦ b i.castSucc) (maybeNot (!b (Fin.last n)))

theorem eval_indexBox (S : Type*) [CommSemiring S] {n : ℕ} (b x y : Fin n → Bool) :
    (indexBox b).eval S x y = if ∀ i, x i = (y i == b i) then 1 else 0 := by
  induction n with
  | zero =>
    have hx : x = fun i ↦ Fin.elim0 i := funext fun i ↦ Fin.elim0 i
    have hy : y = fun i ↦ Fin.elim0 i := funext fun i ↦ Fin.elim0 i
    subst hx; subst hy
    simp [indexBox]
  | succ k ih =>
    simp only [indexBox, eval_tensor, QubitMatrix.tensor_apply, eval_maybeNot, ih,
      splitLeft, splitRight, Fin.forall_fin_succ']
    have hsplit : (Fin.natAdd k (0 : Fin 1)) = Fin.last k := Fin.ext (by simp)
    have hcast : ∀ i : Fin k, Fin.castAdd 1 i = i.castSucc := fun _ ↦ rfl
    simp only [hsplit, hcast]
    have hlast : (x (Fin.last k) = xor (y (Fin.last k)) (!b (Fin.last k))) ↔
        (x (Fin.last k) = (y (Fin.last k) == b (Fin.last k))) := by
      cases x (Fin.last k) <;> cases y (Fin.last k) <;> cases b (Fin.last k) <;> decide
    simp only [hlast]
    by_cases hi : ∀ i : Fin k, x i.castSucc = (y i.castSucc == b i.castSucc) <;>
      by_cases hl : x (Fin.last k) = (y (Fin.last k) == b (Fin.last k)) <;> simp [hi, hl]

end NatZHDiagram

/-- Predicate characterizing `NatZHDiagram`s whose H-boxes all have label `0` and arity `≤ 2`
(used in §4.2 to compile any `2-CNF` into `UsesOnlyTwoSATGenerators`). -/
def HasAtMostBinaryHZero : {m n : ℕ} → NatZHDiagram m n → Prop
  | _, _, .zSpider _ _ => True
  | _, _, .hBox a m n => a = 0 ∧ m + n ≤ 2
  | _, _, .notGate => True
  | _, _, .idWire => True
  | _, _, .cup => True
  | _, _, .cap => True
  | _, _, .swap => True
  | _, _, .comp d₂ d₁ => HasAtMostBinaryHZero d₂ ∧ HasAtMostBinaryHZero d₁
  | _, _, .tensor d₁ d₂ => HasAtMostBinaryHZero d₁ ∧ HasAtMostBinaryHZero d₂

@[simp] theorem hasAtMostBinaryHZero_zSpider (m n : ℕ) :
    HasAtMostBinaryHZero (.zSpider m n) := by trivial

@[simp] theorem hasAtMostBinaryHZero_hBox (a m n : ℕ) :
    HasAtMostBinaryHZero (.hBox a m n) ↔ a = 0 ∧ m + n ≤ 2 := by rfl

@[simp] theorem hasAtMostBinaryHZero_notGate : HasAtMostBinaryHZero .notGate := by trivial

@[simp] theorem hasAtMostBinaryHZero_idWire : HasAtMostBinaryHZero .idWire := by trivial

@[simp] theorem hasAtMostBinaryHZero_cup : HasAtMostBinaryHZero .cup := by trivial

@[simp] theorem hasAtMostBinaryHZero_cap : HasAtMostBinaryHZero .cap := by trivial

@[simp] theorem hasAtMostBinaryHZero_swap : HasAtMostBinaryHZero .swap := by trivial

@[simp] theorem hasAtMostBinaryHZero_comp {m k n : ℕ}
    (d₂ : NatZHDiagram k n) (d₁ : NatZHDiagram m k) :
    HasAtMostBinaryHZero (.comp d₂ d₁) ↔
      HasAtMostBinaryHZero d₂ ∧ HasAtMostBinaryHZero d₁ := by rfl

@[simp] theorem hasAtMostBinaryHZero_tensor {m₁ n₁ m₂ n₂ : ℕ}
    (d₁ : NatZHDiagram m₁ n₁) (d₂ : NatZHDiagram m₂ n₂) :
    HasAtMostBinaryHZero (.tensor d₁ d₂) ↔
      HasAtMostBinaryHZero d₁ ∧ HasAtMostBinaryHZero d₂ := by rfl

theorem hasAtMostBinaryHZero_scalarOne :
    HasAtMostBinaryHZero NatZHDiagram.scalarOne := by
  simp [NatZHDiagram.scalarOne]

theorem hasAtMostBinaryHZero_idWires (k : ℕ) :
    HasAtMostBinaryHZero (NatZHDiagram.idWires k) := by
  induction k with
  | zero => exact hasAtMostBinaryHZero_scalarOne
  | succ k ih => simp [NatZHDiagram.idWires, ih]

theorem hasAtMostBinaryHZero_maybeNot (b : Bool) :
    HasAtMostBinaryHZero (NatZHDiagram.maybeNot b) := by
  cases b <;> simp [NatZHDiagram.maybeNot]

end Papers.arxiv_2004_06455
