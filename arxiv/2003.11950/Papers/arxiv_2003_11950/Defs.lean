module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.CategoryTheory.Exact.Bicartesian
public import TauCeti.CategoryTheory.Exact.Functor

import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Foundations of Harder–Narasimhan Theory in Exact Categories

Formalization of Section 1 (`Inputs (1.2)`, `Axioms (1.3)`, slopes `(1.4)`, semistability,
and Harder–Narasimhan filtrations `(1.5)`) of Jonathan Pottharst, *Harder–Narasimhan theory*
(`arXiv:2003.11950v1`).

## Main declarations

- `Papers.arxiv_2003_11950.SlopeSpace`: the ordered `ℚ`-vector space `ℚ ⊗[ℤ] V` of slopes
  associated to a totally ordered abelian group `V`, with `SlopeSpace.ofVal`,
  `SlopeSpace.instLinearOrder`, `SlopeSpace.instIsOrderedAddMonoid`, and
  `SlopeSpace.divNat_smul_ofVal_le_iff`.
- `Papers.arxiv_2003_11950.IsStrictSubobject`, `Papers.arxiv_2003_11950.StrictSubobject`:
  strict subobjects in a Quillen exact category `(C, E)` and canonical quotient conflations.
- `Papers.arxiv_2003_11950.HNCategoryData`: the input data and axioms `(1.2)`–`(1.3)` for
  Harder–Narasimhan theory (`E`, `D`, `F`, `rk`, `deg`).
- `Papers.arxiv_2003_11950.HNCategoryData.slope`, `Papers.arxiv_2003_11950.IsSemistable`,
  `Papers.arxiv_2003_11950.IsStable`, `Papers.arxiv_2003_11950.StrictFiltration`,
  `Papers.arxiv_2003_11950.HNFiltration`: slope, semistability, stability, and
  Harder–Narasimhan filtrations `(1.4)`–`(1.5)`.

## Source correspondence

Corresponds to `HN.tex` (`arXiv:2003.11950v1`), Section 1:

- `(1.1)`–`(1.3)`: `IsStrictSubobject`, `StrictSubobject`, `HNCategoryData`.
- `(1.4)`: `SlopeSpace`, `HNCategoryData.slope`.
- `(1.5)`: `IsSemistable`, `IsStable`, `StrictFiltration`, `HNFiltration`.
-/

@[expose] public section

namespace Papers.arxiv_2003_11950

open CategoryTheory CategoryTheory.Limits TauCeti TensorProduct

noncomputable section

/-! ### Section 1.4: The ordered `ℚ`-vector space of slopes `ℚ ⊗[ℤ] V` -/

/-- The `ℚ`-vector space of slopes `ℚ ⊗[ℤ] V` attached to an additive abelian group `V`. -/
abbrev SlopeSpace (V : Type*) [AddCommGroup V] : Type _ :=
  ℚ ⊗[ℤ] V

namespace SlopeSpace

section Group

/-- Canonical additive embedding `v ↦ 1 ⊗ v` of `V` into `SlopeSpace V`. -/
def ofVal (V : Type*) [AddCommGroup V] : V →+ SlopeSpace V where
  toFun v := (1 : ℚ) ⊗ₜ[ℤ] v
  map_zero' := TensorProduct.tmul_zero V (1 : ℚ)
  map_add' x y := TensorProduct.tmul_add (1 : ℚ) x y

variable {V : Type*} [AddCommGroup V]

theorem ofVal_def (v : V) : ofVal V v = (1 : ℚ) ⊗ₜ[ℤ] v := rfl

@[simp]
theorem ofVal_zero : ofVal V 0 = 0 := (ofVal V).map_zero

@[simp]
theorem ofVal_add (x y : V) : ofVal V (x + y) = ofVal V x + ofVal V y :=
  (ofVal V).map_add x y

@[simp]
theorem ofVal_sub (x y : V) : ofVal V (x - y) = ofVal V x - ofVal V y :=
  (ofVal V).map_sub x y

@[simp]
theorem ofVal_neg (x : V) : ofVal V (-x) = -ofVal V x :=
  (ofVal V).map_neg x

@[simp]
theorem ofVal_zsmul (k : ℤ) (v : V) : ofVal V (k • v) = (k : ℚ) • ofVal V v := by
  simp [ofVal_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

@[simp]
theorem ofVal_nsmul (n : ℕ) (v : V) : ofVal V (n • v) = (n : ℚ) • ofVal V v := by
  simpa using ofVal_zsmul (n : ℤ) v

/-- Every element of `ℚ ⊗[ℤ] V` clears denominators to `(1 / n) • (1 ⊗ v)` for some `n > 0`. -/
theorem exists_posNat_smul_eq (x : SlopeSpace V) :
    ∃ (n : ℕ) (v : V), 0 < n ∧ (n : ℚ) • x = ofVal V v := by
  induction x using TensorProduct.inductionOn with
  | tmul q v =>
    refine ⟨q.den, q.num • v, q.pos, ?_⟩
    rw [TensorProduct.smul_tmul', smul_eq_mul, Rat.den_mul_eq_num q, ofVal_zsmul, ofVal_def,
      TensorProduct.smul_tmul']
    simp
  | add x y ihx ihy =>
    obtain ⟨n₁, v₁, hn₁, hx⟩ := ihx
    obtain ⟨n₂, v₂, hn₂, hy⟩ := ihy
    refine ⟨n₁ * n₂, n₂ • v₁ + n₁ • v₂, Nat.mul_pos hn₁ hn₂, ?_⟩
    have h1 : ((n₁ * n₂ : ℕ) : ℚ) • (x + y) =
        (n₂ : ℚ) • ((n₁ : ℚ) • x) + (n₁ : ℚ) • ((n₂ : ℚ) • y) := by
      push_cast
      module
    rw [h1, hx, hy, ofVal_add, ofVal_nsmul, ofVal_nsmul]

theorem ofVal_injective [IsAddTorsionFree V] : Function.Injective (ofVal V) := by
  have htf : Module.IsTorsionFree ℤ V :=
    ⟨fun k hk a b hab ↦ sub_eq_zero.mp ((IsAddTorsionFree.zsmul_eq_zero_iff_right hk.ne_zero).mp
      (by dsimp only at hab; rw [smul_sub, hab, sub_self]))⟩
  have hflat : Module.Flat ℤ V := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
    rintro v ⟨⟨k, hk⟩, hkv⟩
    rw [Submodule.mem_bot]
    exact (smul_eq_zero_iff_right (nonZeroDivisors.ne_zero hk)).mp hkv
  exact Module.Flat.tensorProduct_mk_injective ℤ V ℚ

@[simp]
theorem ofVal_eq_iff [IsAddTorsionFree V] {v w : V} : ofVal V v = ofVal V w ↔ v = w :=
  ofVal_injective.eq_iff

end Group

section Order

private lemma posNat_smul_eq_zero_iff {V : Type*} [AddCommGroup V] {n : ℕ} (hn : 0 < n)
    (x : SlopeSpace V) : (n : ℚ) • x = 0 ↔ x = 0 := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  exact smul_eq_zero_iff_right hn0

/-- Nonnegativity cone on `SlopeSpace V`: `x ≥ 0` iff `(n : ℚ) • x = 1 ⊗ v` for some `n > 0`
and `0 ≤ v` in `V`. -/
def Nonneg {V : Type*} [AddCommGroup V] [Preorder V] (x : SlopeSpace V) : Prop :=
  ∃ (n : ℕ) (v : V), 0 < n ∧ 0 ≤ v ∧ (n : ℚ) • x = ofVal V v

private lemma nonneg_zero {V : Type*} [AddCommGroup V] [Preorder V] :
    Nonneg (0 : SlopeSpace V) :=
  ⟨1, 0, Nat.one_pos, le_rfl, by simp⟩

variable {V : Type*} [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V]

private lemma nonneg_iff_of_posNat_smul {n : ℕ} (hn : 0 < n) {x : SlopeSpace V} {v : V}
    (hx : (n : ℚ) • x = ofVal V v) : Nonneg x ↔ 0 ≤ v := by
  refine ⟨?_, fun hv ↦ ⟨n, v, hn, hv, hx⟩⟩
  rintro ⟨m, w, hm, hw, hmx⟩
  have h1 : ofVal V (m • v) = ofVal V (n • w) := by
    rw [ofVal_nsmul, ofVal_nsmul, ← hx, ← hmx, ← mul_smul, ← mul_smul,
      mul_comm (m : ℚ) (n : ℚ)]
  have h2 : m • v = n • w := ofVal_injective h1
  have hmw : 0 ≤ n • w := nsmul_nonneg hw n
  rw [← h2] at hmw
  by_contra hlt
  push Not at hlt
  have hneg : m • v < 0 := nsmul_neg hlt hm.ne'
  exact not_lt_of_ge hmw hneg

private lemma nonneg_add {x y : SlopeSpace V} (hx : Nonneg x) (hy : Nonneg y) :
    Nonneg (x + y) := by
  obtain ⟨n₁, v₁, hn₁, hv₁, hx₁⟩ := hx
  obtain ⟨n₂, v₂, hn₂, hv₂, hy₂⟩ := hy
  refine ⟨n₁ * n₂, n₂ • v₁ + n₁ • v₂, Nat.mul_pos hn₁ hn₂,
    add_nonneg (nsmul_nonneg hv₁ n₂) (nsmul_nonneg hv₂ n₁), ?_⟩
  have h1 : ((n₁ * n₂ : ℕ) : ℚ) • (x + y) =
      (n₂ : ℚ) • ((n₁ : ℚ) • x) + (n₁ : ℚ) • ((n₂ : ℚ) • y) := by
    push_cast
    module
  rw [h1, hx₁, hy₂, ofVal_add, ofVal_nsmul, ofVal_nsmul]

private lemma eq_zero_of_nonneg_of_neg {x : SlopeSpace V} (hx : Nonneg x) (hnx : Nonneg (-x)) :
    x = 0 := by
  obtain ⟨n, v, hn, hv, hxv⟩ := hx
  have hneg : (n : ℚ) • (-x) = ofVal V (-v) := by
    rw [smul_neg, hxv, ofVal_neg]
  have hnv : 0 ≤ -v := (nonneg_iff_of_posNat_smul hn hneg).mp hnx
  have hv0 : v = 0 := le_antisymm (neg_nonneg.mp hnv) hv
  rw [hv0, ofVal_zero] at hxv
  exact (posNat_smul_eq_zero_iff hn x).mp hxv

private lemma nonneg_or_neg_nonneg (x : SlopeSpace V) : Nonneg x ∨ Nonneg (-x) := by
  obtain ⟨n, v, hn, hxv⟩ := exists_posNat_smul_eq x
  rcases le_total 0 v with hv | hv
  · exact Or.inl ⟨n, v, hn, hv, hxv⟩
  · refine Or.inr ⟨n, -v, hn, neg_nonneg.mpr hv, ?_⟩
    rw [smul_neg, hxv, ofVal_neg]

instance instLE : LE (SlopeSpace V) where
  le x y := Nonneg (y - x)

instance instLT : LT (SlopeSpace V) where
  lt x y := x ≤ y ∧ ¬ y ≤ x

instance instPreorder : Preorder (SlopeSpace V) where
  le_refl x := by
    change Nonneg (x - x)
    rw [sub_self]
    exact nonneg_zero
  le_trans x y z hxy hyz := by
    change Nonneg (y - x) at hxy
    change Nonneg (z - y) at hyz
    change Nonneg (z - x)
    have h : z - x = (z - y) + (y - x) := by abel
    rw [h]
    exact nonneg_add hyz hxy
  lt_iff_le_not_ge _ _ := Iff.rfl

instance instPartialOrder : PartialOrder (SlopeSpace V) where
  le_antisymm x y hxy hyx := by
    change Nonneg (y - x) at hxy
    change Nonneg (x - y) at hyx
    rw [← neg_sub y x] at hyx
    have h0 : y - x = 0 := eq_zero_of_nonneg_of_neg hxy hyx
    exact (sub_eq_zero.mp h0).symm

instance instLinearOrder : LinearOrder (SlopeSpace V) where
  le_total x y := by
    rcases nonneg_or_neg_nonneg (y - x) with h | h
    · exact Or.inl h
    · rw [neg_sub] at h
      exact Or.inr h
  toDecidableLE := Classical.decRel _

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (SlopeSpace V) where
  add_le_add_left x y hxy c := by
    change Nonneg (y - x) at hxy
    have h : (y + c) - (x + c) = y - x := by abel
    change Nonneg ((y + c) - (x + c))
    rw [h]
    exact hxy

instance instPosSMulMonoRat : PosSMulMono ℚ (SlopeSpace V) where
  smul_le_smul_of_nonneg_left q hq x y hxy := by
    rcases eq_or_lt_of_le hq with rfl | hq_pos
    · simp
    · change Nonneg (y - x) at hxy
      change Nonneg (q • y - q • x)
      rw [← smul_sub]
      obtain ⟨n, v, hn, hv, hsub⟩ := hxy
      refine ⟨n * q.den, q.num • v, Nat.mul_pos hn q.pos, ?_, ?_⟩
      · have hqnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq
        exact zsmul_nonneg hv hqnum
      · have hqeq : (q.den : ℚ) * q = (q.num : ℚ) := Rat.den_mul_eq_num q
        calc
          ((n * q.den : ℕ) : ℚ) • (q • (y - x))
            = ((q.den : ℚ) * q) • ((n : ℚ) • (y - x)) := by
              push_cast
              module
          _ = (q.num : ℚ) • ofVal V v := by rw [hqeq, hsub]
          _ = ofVal V (q.num • v) := (ofVal_zsmul q.num v).symm

instance instPosSMulStrictMonoRat : PosSMulStrictMono ℚ (SlopeSpace V) where
  smul_lt_smul_of_pos_left q hq x y hxy := by
    refine ⟨smul_le_smul_of_nonneg_left hxy.le hq.le, fun hge ↦ hxy.not_ge ?_⟩
    have hinv : 0 < q⁻¹ := inv_pos.mpr hq
    have h := smul_le_smul_of_nonneg_left hge hinv.le
    rwa [inv_smul_smul₀ hq.ne', inv_smul_smul₀ hq.ne'] at h

@[simp]
theorem ofVal_nonneg_iff {v : V} : (0 : SlopeSpace V) ≤ ofVal V v ↔ 0 ≤ v := by
  change Nonneg (ofVal V v - 0) ↔ 0 ≤ v
  rw [sub_zero]
  exact nonneg_iff_of_posNat_smul Nat.one_pos (by simp)

@[simp]
theorem ofVal_le_iff {v w : V} : ofVal V v ≤ ofVal V w ↔ v ≤ w := by
  rw [← sub_nonneg, ← ofVal_sub, ofVal_nonneg_iff, sub_nonneg]

@[simp]
theorem ofVal_lt_iff {v w : V} : ofVal V v < ofVal V w ↔ v < w := by
  simp only [lt_iff_le_not_ge, ofVal_le_iff]

/-- Cross-multiplication criterion for comparing two slopes `(1 / n) • ofVal V a` and
`(1 / m) • ofVal V b` with positive integer denominators `n, m > 0`. -/
theorem divNat_smul_ofVal_le_iff {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (a b : V) :
    (1 / (n : ℚ)) • ofVal V a ≤ (1 / (m : ℚ)) • ofVal V b ↔ m • a ≤ n • b := by
  have hnm_pos : (0 : ℚ) < ((n * m : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.mul_pos hn hm)
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [← smul_le_smul_iff_of_pos_left hnm_pos]
  have lhs_eq : ((n * m : ℕ) : ℚ) • ((1 / (n : ℚ)) • ofVal V a) = ofVal V (m • a) := by
    rw [← mul_smul, Nat.cast_mul, mul_comm (n : ℚ) (m : ℚ), mul_assoc,
      mul_one_div_cancel hn0, mul_one, ← ofVal_nsmul]
  have rhs_eq : ((n * m : ℕ) : ℚ) • ((1 / (m : ℚ)) • ofVal V b) = ofVal V (n • b) := by
    rw [← mul_smul, Nat.cast_mul, mul_assoc, mul_one_div_cancel hm0, mul_one, ← ofVal_nsmul]
  rw [lhs_eq, rhs_eq, ofVal_le_iff]

/-- Strict cross-multiplication criterion for comparing two slopes `(1 / n) • ofVal V a` and
`(1 / m) • ofVal V b` with positive integer denominators `n, m > 0`. -/
theorem divNat_smul_ofVal_lt_iff {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (a b : V) :
    (1 / (n : ℚ)) • ofVal V a < (1 / (m : ℚ)) • ofVal V b ↔ m • a < n • b := by
  simp only [lt_iff_le_not_ge, divNat_smul_ofVal_le_iff hn hm, divNat_smul_ofVal_le_iff hm hn]

end Order

end SlopeSpace

/-! ### Section 1.1: Strict subobjects in a Quillen exact category -/

section StrictSubobjects

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- A subobject `s : Subobject X` in a Quillen exact category `(C, E)` is *strict* if its
inclusion `s.arrow : (s : C) ⟶ X` is an `E`-inflation `(1.1)`. -/
def IsStrictSubobject (E : ExactStructure C) {X : C} (s : Subobject X) : Prop :=
  E.IsInflation s.arrow

theorem isStrictSubobject_def (E : ExactStructure C) {X : C} (s : Subobject X) :
    IsStrictSubobject E s = E.IsInflation s.arrow := rfl

/-- Strictness of a subobject `Subobject.mk i` reduces to `E.IsInflation i`. -/
@[simp]
theorem isStrictSubobject_mk_iff (E : ExactStructure C) {X A : C} (i : A ⟶ X) [Mono i] :
    IsStrictSubobject E (Subobject.mk i) ↔ E.IsInflation i := by
  unfold IsStrictSubobject
  have h : (Subobject.underlyingIso i).hom ≫ i = (Subobject.mk i).arrow :=
    Subobject.underlyingIso_hom_comp_eq_mk i
  rw [← h]
  exact E.inflations.cancel_left_of_respectsIso (Subobject.underlyingIso i).hom i

/-- The total subobject `⊤ : Subobject X` is strict. -/
@[simp]
theorem isStrictSubobject_top (E : ExactStructure C) (X : C) :
    IsStrictSubobject E (⊤ : Subobject X) := by
  unfold IsStrictSubobject
  have h : (⊤ : Subobject X) = Subobject.mk (𝟙 X) :=
    Quotient.sound' ⟨Iso.refl _⟩
  rw [h, ← isStrictSubobject_def, isStrictSubobject_mk_iff]
  exact E.isInflation_id X

/-- The zero subobject `⊥ : Subobject X` is strict. -/
@[simp]
theorem isStrictSubobject_bot (E : ExactStructure C) (X : C) :
    IsStrictSubobject E (⊥ : Subobject X) := by
  unfold IsStrictSubobject
  have h0 : IsZero ((⊥ : Subobject X) : C) :=
    IsZero.of_iso (isZero_zero C) Subobject.botCoeIsoZero
  have harr : (⊥ : Subobject X).arrow = 0 := h0.eq_of_src _ _
  rw [harr]
  refine (ConflationClass.isInflation_iff E.toConflationClass _).mpr ⟨X, 𝟙 X, by simp, ?_⟩
  exact E.conflation_of_splitting
    (ShortComplex.Splitting.ofIsZeroOfIsIso
      (S := ShortComplex.mk (0 : ((⊥ : Subobject X) : C) ⟶ X) (𝟙 X) (by simp))
      h0 inferInstance)

/-- The poset of strict subobjects of `X` in `(C, E)`. -/
abbrev StrictSubobject (E : ExactStructure C) (X : C) : Type _ :=
  {s : Subobject X // IsStrictSubobject E s}

namespace StrictSubobject

/-- The top strict subobject `X ⊆ X`. -/
def top (E : ExactStructure C) (X : C) : StrictSubobject E X :=
  ⟨⊤, isStrictSubobject_top E X⟩

/-- The bottom strict subobject `0 ⊆ X`. -/
def bot (E : ExactStructure C) (X : C) : StrictSubobject E X :=
  ⟨⊥, isStrictSubobject_bot E X⟩

/-- A chosen quotient object `X / X'` for a strict subobject `X'` of `X`. -/
def quotObj {E : ExactStructure C} {X : C} (s : StrictSubobject E X) : C :=
  ((ConflationClass.isInflation_iff E.toConflationClass s.1.arrow).mp s.2).choose

/-- The canonical deflation `X ⟶ X / X'` for a strict subobject `X'` of `X`. -/
def quotπ {E : ExactStructure C} {X : C} (s : StrictSubobject E X) :
    X ⟶ s.quotObj :=
  ((ConflationClass.isInflation_iff E.toConflationClass s.1.arrow).mp s.2).choose_spec.choose

@[reassoc (attr := simp)]
theorem arrow_comp_quotπ {E : ExactStructure C} {X : C} (s : StrictSubobject E X) :
    s.1.arrow ≫ s.quotπ = 0 :=
  ((ConflationClass.isInflation_iff E.toConflationClass s.1.arrow).mp s.2).choose_spec.choose_spec.1

/-- The canonical short strict exact sequence `0 → X' → X → X / X' → 0`. -/
theorem conflation {E : ExactStructure C} {X : C} (s : StrictSubobject E X) :
    E.Conflation (ShortComplex.mk s.1.arrow s.quotπ s.arrow_comp_quotπ) :=
  ((ConflationClass.isInflation_iff E.toConflationClass s.1.arrow).mp s.2).choose_spec.choose_spec.2

end StrictSubobject

end StrictSubobjects

/-! ### Section 1.2–1.5: Inputs, Axioms, Slopes, Semistability, and HN Filtrations -/

/-- The inputs `(1.2)` and axioms `(1.3)` of Harder–Narasimhan theory:
- an exact category `(C, E)`,
- an abelian category `D`,
- an exact, faithful functor `F : C ⥤ D` inducing a bijection between strict subobjects of `X`
  and subobjects of `F(X)`,
- an additive rank function `rk : |D| → ℕ` vanishing iff the object is zero, and
- an additive degree function `deg : |C| → V` into a totally ordered abelian group `V`,
  monotone under `F`-isomorphisms with equality iff the morphism is an isomorphism. -/
structure HNCategoryData {C : Type*} [Category C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] (E : ExactStructure C)
    (D : Type*) [Category D] [Abelian D] (F : C ⥤ D) [F.Additive] [F.Faithful]
    (V : Type*) [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V] where
  /-- `F` is conflation-exact into the canonical exact structure on `D`. -/
  exact_F : E.IsConflationExact (ExactStructure.abelian D) F
  /-- For every object `X : C`, `F` induces a bijection from strict subobjects of `X` to
  subobjects of `F.obj X`. -/
  strictSubobjectBijective :
    ∀ X : C, Function.Bijective (fun s : StrictSubobject E X ↦
      have : Mono (F.map s.1.arrow) :=
        (ExactStructure.abelian_isInflation_iff _).mp
          (ExactStructure.IsConflationExact.map_isInflation exact_F s.2)
      Subobject.mk (F.map s.1.arrow))
  /-- Rank function on objects of `D`. -/
  rk : D → ℕ
  /-- `rk` is invariant under isomorphism in `D`. -/
  rk_of_iso : ∀ {Y₁ Y₂ : D}, (Y₁ ≅ Y₂) → rk Y₁ = rk Y₂
  /-- `rk` is additive over short exact sequences in `D`. -/
  rk_add_of_shortExact : ∀ {S : ShortComplex D}, S.ShortExact → rk S.X₂ = rk S.X₁ + rk S.X₃
  /-- `rk Y = 0` if and only if `Y` is a zero object in `D`. -/
  rk_eq_zero_iff : ∀ Y : D, rk Y = 0 ↔ IsZero Y
  /-- Degree function on objects of `C`. -/
  deg : C → V
  /-- `deg` is invariant under isomorphism in `C`. -/
  deg_of_iso : ∀ {X₁ X₂ : C}, (X₁ ≅ X₂) → deg X₁ = deg X₂
  /-- `deg` is additive over short strict exact sequences (conflations) in `C`. -/
  deg_add_of_conflation : ∀ {S : ShortComplex C}, E.Conflation S → deg S.X₂ = deg S.X₁ + deg S.X₃
  /-- If `F(f)` is an isomorphism, then `deg X ≤ deg Y`. -/
  deg_le_of_isIso_map : ∀ {X Y : C} (f : X ⟶ Y), IsIso (F.map f) → deg X ≤ deg Y
  /-- If `F(f)` is an isomorphism, then `deg X = deg Y` if and only if `f` is an isomorphism. -/
  deg_eq_iff_isIso_of_isIso_map :
    ∀ {X Y : C} (f : X ⟶ Y), IsIso (F.map f) → (deg X = deg Y ↔ IsIso f)

namespace HNCategoryData

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {D : Type*} [Category D] [Abelian D] {F : C ⥤ D}
  [F.Additive] [F.Faithful] {V : Type*} [AddCommGroup V] [LinearOrder V]
  [IsOrderedAddMonoid V] (H : HNCategoryData E D F V)

include H in
/-- For a strict subobject `s` of `X`, `F.map s.1.arrow` is a monomorphism in `D`. -/
theorem mono_map_strictSubobject {X : C} (s : StrictSubobject E X) :
    Mono (F.map s.1.arrow) :=
  (ExactStructure.abelian_isInflation_iff _).mp
    (ExactStructure.IsConflationExact.map_isInflation H.exact_F s.2)

include H in
/-- The subobject of `F(X)` corresponding to a strict subobject `s` of `X` `(1.4)`. -/
def mapStrictSubobject {X : C} (s : StrictSubobject E X) : Subobject (F.obj X) :=
  have := H.mono_map_strictSubobject s
  Subobject.mk (F.map s.1.arrow)

include H in
theorem mapStrictSubobject_def {X : C} (s : StrictSubobject E X) :
    H.mapStrictSubobject s =
      have := H.mono_map_strictSubobject s
      Subobject.mk (F.map s.1.arrow) := rfl

include H in
theorem mapStrictSubobject_bijective (X : C) :
    Function.Bijective (H.mapStrictSubobject (X := X)) :=
  H.strictSubobjectBijective X

/-- Shorthand for the rank `H.rk (F.obj X)` of an object `X : C` `(1.4)`. -/
def objRank (X : C) : ℕ :=
  H.rk (F.obj X)

theorem objRank_def (X : C) : H.objRank X = H.rk (F.obj X) := rfl

/-- An object `X : C` has rank `0` if and only if `X` is a zero object. -/
theorem objRank_eq_zero_iff (X : C) : H.objRank X = 0 ↔ IsZero X := by
  rw [objRank_def, H.rk_eq_zero_iff]
  refine ⟨fun hY ↦ ?_, fun hX ↦ F.map_isZero hX⟩
  rw [IsZero.iff_id_eq_zero] at hY ⊢
  apply F.map_injective
  rw [F.map_id, F.map_zero, hY]

/-- Every nonzero object `X : C` has strictly positive rank. -/
theorem objRank_pos {X : C} (hX : ¬ IsZero X) : 0 < H.objRank X :=
  Nat.pos_of_ne_zero (fun h ↦ hX ((H.objRank_eq_zero_iff X).mp h))

/-- The slope `μ(X) = deg(X) / rk(X) ∈ ℚ ⊗[ℤ] V` of an object `X : C` `(1.4)`.
(Meaningful for nonzero `X`, where `0 < H.objRank X`.) -/
def slope (X : C) : SlopeSpace V :=
  (1 / (H.objRank X : ℚ)) • SlopeSpace.ofVal V (H.deg X)

theorem slope_def (X : C) :
    H.slope X = (1 / (H.objRank X : ℚ)) • SlopeSpace.ofVal V (H.deg X) := rfl

/-- Slope comparison `μ(X) ≤ μ(Y)` via cross-multiplication `rk(Y) • deg(X) ≤ rk(X) • deg(Y)`. -/
theorem slope_le_slope_iff {X Y : C} (hX : ¬ IsZero X) (hY : ¬ IsZero Y) :
    H.slope X ≤ H.slope Y ↔ H.objRank Y • H.deg X ≤ H.objRank X • H.deg Y :=
  SlopeSpace.divNat_smul_ofVal_le_iff (H.objRank_pos hX) (H.objRank_pos hY) (H.deg X) (H.deg Y)

/-- Strict slope comparison `μ(X) < μ(Y)` via cross-multiplication
`rk(Y) • deg(X) < rk(X) • deg(Y)`. -/
theorem slope_lt_slope_iff {X Y : C} (hX : ¬ IsZero X) (hY : ¬ IsZero Y) :
    H.slope X < H.slope Y ↔ H.objRank Y • H.deg X < H.objRank X • H.deg Y :=
  SlopeSpace.divNat_smul_ofVal_lt_iff (H.objRank_pos hX) (H.objRank_pos hY) (H.deg X) (H.deg Y)

/-- Slope is invariant under isomorphism in `C`. -/
theorem slope_of_iso {X Y : C} (e : X ≅ Y) : H.slope X = H.slope Y := by
  simp only [slope_def, objRank_def, H.rk_of_iso (F.mapIso e), H.deg_of_iso e]

end HNCategoryData

section SemistabilityAndFiltration

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {D : Type*} [Category D] [Abelian D] {F : C ⥤ D}
  [F.Additive] [F.Faithful] {V : Type*} [AddCommGroup V] [LinearOrder V]
  [IsOrderedAddMonoid V] (H : HNCategoryData E D F V)

/-- A nonzero object `X : C` is *semistable* `(1.5)` if `¬ IsZero X` and every nonzero proper
subobject `X' : Subobject X` satisfies `μ(X') ≤ μ(X)`. -/
def IsSemistable (X : C) : Prop :=
  ¬ IsZero X ∧ ∀ (X' : Subobject X), X' ≠ ⊥ → X' ≠ ⊤ → H.slope (X' : C) ≤ H.slope X

/-- A nonzero object `X : C` is *stable* `(1.5)` if `¬ IsZero X` and every nonzero proper
subobject `X' : Subobject X` satisfies `μ(X') < μ(X)`. -/
def IsStable (X : C) : Prop :=
  ¬ IsZero X ∧ ∀ (X' : Subobject X), X' ≠ ⊥ → X' ≠ ⊤ → H.slope (X' : C) < H.slope X

theorem IsStable.isSemistable {X : C} (hX : IsStable H X) : IsSemistable H X :=
  ⟨hX.1, fun X' hbot htop ↦ le_of_lt (hX.2 X' hbot htop)⟩

/-- A finite increasing separating and exhaustive filtration `0 = X_0 < X_1 < ⋯ < X_N = X` by
strict subobjects `(1.5)`, `(4.3)`. -/
structure StrictFiltration (E : ExactStructure C) (X : C) where
  /-- Length `N` of the filtration. -/
  length : ℕ
  /-- The steps `X_i` (`0 ≤ i ≤ N`) as strict subobjects of `X`. -/
  step : Fin (length + 1) → StrictSubobject E X
  /-- Strictly increasing chain `X_0 < X_1 < ⋯ < X_N`. -/
  strictMono : StrictMono step
  /-- Separating condition `X_0 = 0`. -/
  step_zero : (step 0).1 = ⊥
  /-- Exhaustive condition `X_N = X`. -/
  step_last : (step (Fin.last length)).1 = ⊤

/-- A *Harder–Narasimhan (HN) filtration* `(1.5)`, `(6.1)` of `X : C` is a strict filtration
`0 = X_0 < X_1 < ⋯ < X_N = X` whose successive graded quotients `Gr_i` are semistable with
strictly decreasing slopes `μ(Gr_{i+1}) < μ(Gr_i)`. -/
structure HNFiltration (X : C) extends StrictFiltration E X where
  /-- Chosen graded pieces `Gr_i` (`0 ≤ i < length`) representing `X_{i+1} / X_i`. -/
  graded : Fin length → C
  /-- Conflation `0 → X_i → X_{i+1} → Gr_i → 0` for each step `i`. -/
  graded_conflation :
    ∀ i : Fin length, ∃ (incl : ((step i.castSucc).1 : C) ⟶ ((step i.succ).1 : C))
      (proj : ((step i.succ).1 : C) ⟶ graded i) (zero : incl ≫ proj = 0),
      incl ≫ (step i.succ).1.arrow = (step i.castSucc).1.arrow ∧
        E.Conflation (ShortComplex.mk incl proj zero)
  /-- Each graded piece `Gr_i` is semistable. -/
  graded_semistable : ∀ i : Fin length, IsSemistable H (graded i)
  /-- Slopes of graded pieces strictly decrease: `μ(Gr_{i+1}) < μ(Gr_i)`. -/
  slope_anti : ∀ i j : Fin length, i < j → H.slope (graded j) < H.slope (graded i)

end SemistabilityAndFiltration

end

end Papers.arxiv_2003_11950
