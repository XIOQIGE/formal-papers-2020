module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Włodzimierz Bryc, Jacek Wesołowski,
   Agnieszka Zięba, "Flows in near algebras with applications to harnesses", arXiv:2007.03082,
   https://arxiv.org/abs/2007.03082, DOI: https://doi.org/10.4064/cm8549-1-2022. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_03082.OneWayFlows

/-!
# Double Near Algebras, Canonical Views, and Unit Structures

Formalization of Section 3 (Definition 3.1, Eq. (3.1), `main.tex` lines 436--456)
of Bryc--Wesołowski--Zięba (*Flows in near algebras with applications to harnesses*,
`arXiv:2007.03082v3`), developing double near algebras `(V, +, ⋉, ⋊)`, left/right invertibility
via canonical `LeftNearAlgebra` views, and null-shifted reciprocal identities:

1. **Double monoids and double near algebras (Definition 3.1, Eq. (3.1))**:
   `DoubleMonoid V` separates scalar-free operations (`lmul` / `⋉`, `lone`, `rmul` / `⋊`, `rone`)
   and their six monoid laws from `DoubleNearAlgebra R V` (left distributivity, left scalar
   homogeneity, and the cross-null laws `x ⋊ lone = lone` and `x ⋉ rone = rone`).
2. **Canonical left/right views and algebraic laws**:
   `DoubleNearAlgebra.LeftView V` and `DoubleNearAlgebra.RightView V` identify `(V, +, ⋉)` and
   `(V, +, ⋊)` with `LeftNearAlgebra` carriers, showing `rone` is null in `LeftView V`
   (`isNull_rone_leftView`) and `lone` is null in `RightView V` (`isNull_lone_rightView`), and
   deriving `lmul_zero`, `rmul_zero`, `lmul_neg`, `rmul_neg`, `lmul_sub`, and `rmul_sub`.
3. **Unit groups and null-shifted invertibility**:
   Bundled two-sided unit groups `DoubleNearAlgebra.LUnit V` and `DoubleNearAlgebra.RUnit V`
   (isomorphic to `(LeftView V)ˣ` and `(RightView V)ˣ` via `LUnit.mulEquiv` and
   `RUnit.mulEquiv`), predicates `DoubleNearAlgebra.IsLUnit` and `DoubleNearAlgebra.IsRUnit`,
   and null-shifted invertibility and reciprocal identities (`isLUnit_add_rone`,
   `isRUnit_add_lone`, `smul_linv_add_smul_linv_add_smul_rone_eq_lone`,
   `smul_rinv_add_smul_rinv_add_smul_lone_eq_rone`) via `OneWayFlows`.

## Main declarations

- `DoubleMonoid`, `DoubleNearAlgebra`, `DoubleNearAlgebra.lmul_zero`,
  `DoubleNearAlgebra.rmul_zero`, `DoubleNearAlgebra.lmul_neg`, `DoubleNearAlgebra.rmul_neg`,
  `DoubleNearAlgebra.lmul_sub`, `DoubleNearAlgebra.rmul_sub`
- `DoubleNearAlgebra.LeftView`, `DoubleNearAlgebra.RightView`,
  `DoubleNearAlgebra.isNull_lone_rightView`, `DoubleNearAlgebra.isNull_rone_leftView`
- `DoubleNearAlgebra.LUnit`, `DoubleNearAlgebra.RUnit`, `DoubleNearAlgebra.IsLUnit`,
  `DoubleNearAlgebra.IsRUnit`, `DoubleNearAlgebra.IsLUnit.unit`, `DoubleNearAlgebra.IsRUnit.unit`,
  `DoubleNearAlgebra.lunitAddRone`, `DoubleNearAlgebra.runitAddLone`,
  `DoubleNearAlgebra.isLUnit_add_rone`, `DoubleNearAlgebra.isRUnit_add_lone`,
  `DoubleNearAlgebra.isLUnit_smul_add_smul_add_smul_left`,
  `DoubleNearAlgebra.isLUnit_smul_add_smul_add_smul_right`,
  `DoubleNearAlgebra.smul_linv_add_smul_linv_add_smul_rone_eq_lone`,
  `DoubleNearAlgebra.smul_rinv_add_smul_rinv_add_smul_lone_eq_rone`

## Source correspondence

- `main.tex` (Section 3, lines 436--456):
  - Definition 3.1, Eq. (3.1): `DoubleMonoid`, `DoubleNearAlgebra`,
    `DoubleNearAlgebra.LUnit`, `DoubleNearAlgebra.RUnit`, `DoubleNearAlgebra.IsLUnit`,
    `DoubleNearAlgebra.IsRUnit`
  - Left/right `LeftNearAlgebra` views and null-shift reciprocal laws (combining Definition 3.1
    with Proposition 2.2, Eqs. (2.2)--(2.3) from `OneWayFlows`):
    `DoubleNearAlgebra.LeftView`, `DoubleNearAlgebra.RightView`,
    `DoubleNearAlgebra.isNull_lone_rightView`, `DoubleNearAlgebra.isNull_rone_leftView`,
    `DoubleNearAlgebra.isLUnit_add_rone`, `DoubleNearAlgebra.isRUnit_add_lone`,
    `DoubleNearAlgebra.smul_linv_add_smul_linv_add_smul_rone_eq_lone`,
    `DoubleNearAlgebra.smul_rinv_add_smul_rinv_add_smul_lone_eq_rone`
-/

@[expose] public section

namespace Papers.arxiv_2007_03082

/-! ### 1. Double monoids and double near algebras -/

/-- A *double monoid* on a carrier `V` bundles two associative unital monoid structures
`(lmul, lone)` and `(rmul, rone)` on the same type `V`, separated from scalar axioms. -/
class DoubleMonoid (V : Type*) where
  /-- Left-near multiplication `⋉`. -/
  lmul : V → V → V
  /-- Neutral element `e_⋉` for `lmul`. -/
  lone : V
  /-- Right-near multiplication `⋊`. -/
  rmul : V → V → V
  /-- Neutral element `e_⋊` for `rmul`. -/
  rone : V
  /-- Associativity of `lmul`. -/
  lmul_assoc : ∀ x y z : V, lmul (lmul x y) z = lmul x (lmul y z)
  /-- Left identity law for `lmul`. -/
  lone_lmul : ∀ x : V, lmul lone x = x
  /-- Right identity law for `lmul`. -/
  lmul_lone : ∀ x : V, lmul x lone = x
  /-- Associativity of `rmul`. -/
  rmul_assoc : ∀ x y z : V, rmul (rmul x y) z = rmul x (rmul y z)
  /-- Left identity law for `rmul`. -/
  rone_rmul : ∀ x : V, rmul rone x = x
  /-- Right identity law for `rmul`. -/
  rmul_rone : ∀ x : V, rmul x rone = x

attribute [simp, grind =] DoubleMonoid.lone_lmul DoubleMonoid.lmul_lone
  DoubleMonoid.rone_rmul DoubleMonoid.rmul_rone

/-- A *double near algebra* over a semiring `R` consists of two left near algebra structures
`(V, +, lmul, lone)` and `(V, +, rmul, rone)` on the same `R`-module `(V, +, •)` satisfying the
cross-null conditions `rmul x lone = lone` and `lmul x rone = rone` for all `x : V`. -/
class DoubleNearAlgebra (R V : Type*) [Semiring R] [AddCommGroup V] [Module R V]
    [DoubleMonoid V] : Prop where
  /-- Left distributivity of `lmul`. -/
  lmul_add : ∀ x y z : V,
    DoubleMonoid.lmul x (y + z) = DoubleMonoid.lmul x y + DoubleMonoid.lmul x z
  /-- Left scalar homogeneity of `lmul`. -/
  lmul_smul : ∀ (r : R) (x y : V), DoubleMonoid.lmul x (r • y) = r • DoubleMonoid.lmul x y
  /-- Left distributivity of `rmul`. -/
  rmul_add : ∀ x y z : V,
    DoubleMonoid.rmul x (y + z) = DoubleMonoid.rmul x y + DoubleMonoid.rmul x z
  /-- Left scalar homogeneity of `rmul`. -/
  rmul_smul : ∀ (r : R) (x y : V), DoubleMonoid.rmul x (r • y) = r • DoubleMonoid.rmul x y
  /-- Cross-null law: `lone` is `rmul`-null (`rmul x lone = lone`). -/
  rmul_lone : ∀ x : V, DoubleMonoid.rmul x DoubleMonoid.lone = DoubleMonoid.lone
  /-- Cross-null law: `rone` is `lmul`-null (`lmul x rone = rone`). -/
  lmul_rone : ∀ x : V, DoubleMonoid.lmul x DoubleMonoid.rone = DoubleMonoid.rone

attribute [simp, grind =] DoubleNearAlgebra.lmul_smul DoubleNearAlgebra.rmul_smul

namespace DoubleNearAlgebra

/-- Scoped notation `x ⋉ y` for `DoubleMonoid.lmul x y`. -/
scoped infixl:70 " ⋉ " => DoubleMonoid.lmul
/-- Scoped notation `x ⋊ y` for `DoubleMonoid.rmul x y`. -/
scoped infixl:70 " ⋊ " => DoubleMonoid.rmul
open DoubleMonoid (lone rone lmul_assoc lone_lmul lmul_lone rmul_assoc rone_rmul rmul_rone)

/-! ### 2. Canonical left and right near-algebra views -/

section Views

/-- Canonical left near-algebra view of `V` equipped with multiplication `⋉` and unit `lone`. -/
structure LeftView (V : Type*) where
  /-- Underlying element of `V`. -/
  val : V

namespace LeftView

@[ext] theorem ext {V : Type*} {a b : LeftView V} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

/-- Canonical bijection between `LeftView V` and `V`. -/
def equiv (V : Type*) : LeftView V ≃ V :=
  ⟨fun a ↦ a.val, fun x ↦ ⟨x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional formula for `LeftView.equiv`. -/
theorem equiv_def (V : Type*) :
    equiv V = ⟨fun a ↦ a.val, fun x ↦ ⟨x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

section
variable {V : Type*}
@[simp, grind =] theorem equiv_apply (a : LeftView V) : equiv V a = a.val := rfl
@[simp, grind =] theorem equiv_symm_apply (x : V) : (equiv V).symm x = ⟨x⟩ := rfl
/-- Zero element of `LeftView V`. -/
instance instZero [Zero V] : Zero (LeftView V) := ⟨⟨0⟩⟩
/-- Addition on `LeftView V`. -/
instance instAdd [Add V] : Add (LeftView V) := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩
/-- Negation on `LeftView V`. -/
instance instNeg [Neg V] : Neg (LeftView V) := ⟨fun a ↦ ⟨-a.val⟩⟩
/-- Subtraction on `LeftView V`. -/
instance instSub [Sub V] : Sub (LeftView V) := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩
/-- Scalar multiplication on `LeftView V`. -/
instance instSMul {R : Type*} [SMul R V] : SMul R (LeftView V) := ⟨fun r a ↦ ⟨r • a.val⟩⟩
/-- Multiplicative identity `lone` on `LeftView V`. -/
instance instOne [DoubleMonoid V] : One (LeftView V) := ⟨⟨lone⟩⟩
/-- Multiplication `⋉` on `LeftView V`. -/
instance instMul [DoubleMonoid V] : Mul (LeftView V) := ⟨fun a b ↦ ⟨a.val ⋉ b.val⟩⟩
@[simp, grind =] theorem zero_val [Zero V] : (0 : LeftView V).val = 0 := rfl
@[simp, grind =] theorem one_val [DoubleMonoid V] : (1 : LeftView V).val = lone := rfl
@[simp, grind =] theorem add_val [Add V] (a b : LeftView V) : (a + b).val = a.val + b.val := rfl
@[simp, grind =] theorem neg_val [Neg V] (a : LeftView V) : (-a).val = -a.val := rfl
@[simp, grind =] theorem sub_val [Sub V] (a b : LeftView V) : (a - b).val = a.val - b.val := rfl
@[simp, grind =] theorem smul_val {R : Type*} [SMul R V] (r : R) (a : LeftView V) :
    (r • a).val = r • a.val := rfl
@[simp, grind =] theorem mul_val [DoubleMonoid V] (a b : LeftView V) :
    (a * b).val = a.val ⋉ b.val := rfl
/-- Commutative additive monoid structure on `LeftView V`. -/
instance instAddCommMonoid [AddCommMonoid V] : AddCommMonoid (LeftView V) :=
  { add_assoc := fun a b c ↦ ext (add_assoc a.val b.val c.val),
    zero_add := fun a ↦ ext (zero_add a.val), add_zero := fun a ↦ ext (add_zero a.val),
    add_comm := fun a b ↦ ext (add_comm a.val b.val), nsmul := fun n a ↦ ⟨n • a.val⟩,
    nsmul_zero := fun a ↦ ext (zero_nsmul a.val), nsmul_succ := fun n a ↦ ext (succ_nsmul a.val n) }
@[simp, grind =] theorem nsmul_val [AddCommMonoid V] (n : ℕ) (a : LeftView V) :
    (n • a).val = n • a.val := rfl
/-- Commutative additive group structure on `LeftView V`. -/
instance instAddCommGroup [AddCommGroup V] : AddCommGroup (LeftView V) :=
  { instAddCommMonoid with
    zsmul := fun k a ↦ ⟨k • a.val⟩, zsmul_zero' := fun a ↦ ext (zero_zsmul a.val),
    zsmul_succ' := fun n a ↦ ext (SubNegMonoid.zsmul_succ' n a.val),
    zsmul_neg' := fun n a ↦ ext (SubNegMonoid.zsmul_neg' n a.val),
    neg_add_cancel := fun a ↦ ext (neg_add_cancel a.val),
    sub_eq_add_neg := fun a b ↦ ext (sub_eq_add_neg a.val b.val) }
@[simp, grind =] theorem zsmul_val [AddCommGroup V] (k : ℤ) (a : LeftView V) :
    (k • a).val = k • a.val := rfl
end

/-- `R`-module structure on `LeftView V`. -/
instance instModule {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] :
    Module R (LeftView V) :=
  { one_smul := fun a ↦ ext (one_smul R a.val),
    mul_smul := fun r s a ↦ ext (smul_smul r s a.val).symm, smul_zero := fun r ↦ ext (smul_zero r),
    smul_add := fun r a b ↦ ext (smul_add r a.val b.val),
    add_smul := fun r s a ↦ ext (add_smul r s a.val),
    zero_smul := fun a ↦ ext (zero_smul R a.val) }

/-- Multiplicative monoid structure `(V, ⋉, lone)` on `LeftView V`. -/
instance instMonoid {V : Type*} [DoubleMonoid V] : Monoid (LeftView V) :=
  { mul_assoc := fun a b c ↦ ext (lmul_assoc a.val b.val c.val),
    one_mul := fun a ↦ ext (lone_lmul a.val), mul_one := fun a ↦ ext (lmul_lone a.val) }

/-- Nontriviality transfer from `V` to `LeftView V`. -/
instance instNontrivial {V : Type*} [Nontrivial V] : Nontrivial (LeftView V) :=
  (equiv V).symm.injective.nontrivial

/-- Left distributivity of `LeftView V` from `DoubleNearAlgebra R V`. -/
theorem leftDistribClass (R : Type*) {V : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    [DoubleMonoid V] [DoubleNearAlgebra R V] : LeftDistribClass (LeftView V) where
  left_distrib a b c := ext (DoubleNearAlgebra.lmul_add R a.val b.val c.val)

/-- Left near-algebra structure on `LeftView V` given `LeftDistribClass (LeftView V)`. -/
instance instLeftNearAlgebra {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    [DoubleMonoid V] [DoubleNearAlgebra R V] [LeftDistribClass (LeftView V)] :
    LeftNearAlgebra R (LeftView V) where
  mul_smul_comm r a b := ext (DoubleNearAlgebra.lmul_smul r a.val b.val)

/-- Left near-algebra witness on `LeftView V` with explicit scalar ring `R`. -/
theorem leftNearAlgebra (R : Type*) {V : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    [DoubleMonoid V] [DoubleNearAlgebra R V] :
    @LeftNearAlgebra R (LeftView V) _ _ _ _ (leftDistribClass R) :=
  @LeftNearAlgebra.mk R (LeftView V) _ _ _ _ (leftDistribClass R)
    (fun r a b ↦ ext (DoubleNearAlgebra.lmul_smul r a.val b.val))

end LeftView

/-- Canonical left near-algebra view of `V` equipped with multiplication `⋊` and unit `rone`. -/
structure RightView (V : Type*) where
  /-- Underlying element of `V`. -/
  val : V

namespace RightView

@[ext] theorem ext {V : Type*} {a b : RightView V} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

/-- Canonical bijection between `RightView V` and `V`. -/
def equiv (V : Type*) : RightView V ≃ V :=
  ⟨fun a ↦ a.val, fun x ↦ ⟨x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional formula for `RightView.equiv`. -/
theorem equiv_def (V : Type*) :
    equiv V = ⟨fun a ↦ a.val, fun x ↦ ⟨x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

section
variable {V : Type*}
@[simp, grind =] theorem equiv_apply (a : RightView V) : equiv V a = a.val := rfl
@[simp, grind =] theorem equiv_symm_apply (x : V) : (equiv V).symm x = ⟨x⟩ := rfl
/-- Zero element of `RightView V`. -/
instance instZero [Zero V] : Zero (RightView V) := ⟨⟨0⟩⟩
/-- Addition on `RightView V`. -/
instance instAdd [Add V] : Add (RightView V) := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩
/-- Negation on `RightView V`. -/
instance instNeg [Neg V] : Neg (RightView V) := ⟨fun a ↦ ⟨-a.val⟩⟩
/-- Subtraction on `RightView V`. -/
instance instSub [Sub V] : Sub (RightView V) := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩
/-- Scalar multiplication on `RightView V`. -/
instance instSMul {R : Type*} [SMul R V] : SMul R (RightView V) := ⟨fun r a ↦ ⟨r • a.val⟩⟩
/-- Multiplicative identity `rone` on `RightView V`. -/
instance instOne [DoubleMonoid V] : One (RightView V) := ⟨⟨rone⟩⟩
/-- Multiplication `⋊` on `RightView V`. -/
instance instMul [DoubleMonoid V] : Mul (RightView V) := ⟨fun a b ↦ ⟨a.val ⋊ b.val⟩⟩
@[simp, grind =] theorem zero_val [Zero V] : (0 : RightView V).val = 0 := rfl
@[simp, grind =] theorem one_val [DoubleMonoid V] : (1 : RightView V).val = rone := rfl
@[simp, grind =] theorem add_val [Add V] (a b : RightView V) : (a + b).val = a.val + b.val := rfl
@[simp, grind =] theorem neg_val [Neg V] (a : RightView V) : (-a).val = -a.val := rfl
@[simp, grind =] theorem sub_val [Sub V] (a b : RightView V) : (a - b).val = a.val - b.val := rfl
@[simp, grind =] theorem smul_val {R : Type*} [SMul R V] (r : R) (a : RightView V) :
    (r • a).val = r • a.val := rfl
@[simp, grind =] theorem mul_val [DoubleMonoid V] (a b : RightView V) :
    (a * b).val = a.val ⋊ b.val := rfl
/-- Commutative additive monoid structure on `RightView V`. -/
instance instAddCommMonoid [AddCommMonoid V] : AddCommMonoid (RightView V) :=
  { add_assoc := fun a b c ↦ ext (add_assoc a.val b.val c.val),
    zero_add := fun a ↦ ext (zero_add a.val), add_zero := fun a ↦ ext (add_zero a.val),
    add_comm := fun a b ↦ ext (add_comm a.val b.val), nsmul := fun n a ↦ ⟨n • a.val⟩,
    nsmul_zero := fun a ↦ ext (zero_nsmul a.val), nsmul_succ := fun n a ↦ ext (succ_nsmul a.val n) }
@[simp, grind =] theorem nsmul_val [AddCommMonoid V] (n : ℕ) (a : RightView V) :
    (n • a).val = n • a.val := rfl
/-- Commutative additive group structure on `RightView V`. -/
instance instAddCommGroup [AddCommGroup V] : AddCommGroup (RightView V) :=
  { instAddCommMonoid with
    zsmul := fun k a ↦ ⟨k • a.val⟩, zsmul_zero' := fun a ↦ ext (zero_zsmul a.val),
    zsmul_succ' := fun n a ↦ ext (SubNegMonoid.zsmul_succ' n a.val),
    zsmul_neg' := fun n a ↦ ext (SubNegMonoid.zsmul_neg' n a.val),
    neg_add_cancel := fun a ↦ ext (neg_add_cancel a.val),
    sub_eq_add_neg := fun a b ↦ ext (sub_eq_add_neg a.val b.val) }
@[simp, grind =] theorem zsmul_val [AddCommGroup V] (k : ℤ) (a : RightView V) :
    (k • a).val = k • a.val := rfl
end

/-- `R`-module structure on `RightView V`. -/
instance instModule {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] :
    Module R (RightView V) :=
  { one_smul := fun a ↦ ext (one_smul R a.val),
    mul_smul := fun r s a ↦ ext (smul_smul r s a.val).symm, smul_zero := fun r ↦ ext (smul_zero r),
    smul_add := fun r a b ↦ ext (smul_add r a.val b.val),
    add_smul := fun r s a ↦ ext (add_smul r s a.val),
    zero_smul := fun a ↦ ext (zero_smul R a.val) }

/-- Multiplicative monoid structure `(V, ⋊, rone)` on `RightView V`. -/
instance instMonoid {V : Type*} [DoubleMonoid V] : Monoid (RightView V) :=
  { mul_assoc := fun a b c ↦ ext (rmul_assoc a.val b.val c.val),
    one_mul := fun a ↦ ext (rone_rmul a.val), mul_one := fun a ↦ ext (rmul_rone a.val) }

/-- Nontriviality transfer from `V` to `RightView V`. -/
instance instNontrivial {V : Type*} [Nontrivial V] : Nontrivial (RightView V) :=
  (equiv V).symm.injective.nontrivial

/-- Left distributivity of `RightView V` from `DoubleNearAlgebra R V`. -/
theorem leftDistribClass (R : Type*) {V : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    [DoubleMonoid V] [DoubleNearAlgebra R V] : LeftDistribClass (RightView V) where
  left_distrib a b c := ext (DoubleNearAlgebra.rmul_add R a.val b.val c.val)

/-- Left near-algebra structure on `RightView V` given `LeftDistribClass (RightView V)`. -/
instance instLeftNearAlgebra {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    [DoubleMonoid V] [DoubleNearAlgebra R V] [LeftDistribClass (RightView V)] :
    LeftNearAlgebra R (RightView V) where
  mul_smul_comm r a b := ext (DoubleNearAlgebra.rmul_smul r a.val b.val)

/-- Left near-algebra witness on `RightView V` with explicit scalar ring `R`. -/
theorem leftNearAlgebra (R : Type*) {V : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    [DoubleMonoid V] [DoubleNearAlgebra R V] :
    @LeftNearAlgebra R (RightView V) _ _ _ _ (leftDistribClass R) :=
  @LeftNearAlgebra.mk R (RightView V) _ _ _ _ (leftDistribClass R)
    (fun r a b ↦ ext (DoubleNearAlgebra.rmul_smul r a.val b.val))

end RightView

/-- `lone` is a null element in `RightView V`. -/
theorem isNull_lone_rightView (R : Type*) {V : Type*} [Semiring R] [AddCommGroup V]
    [Module R V] [DoubleMonoid V] [DoubleNearAlgebra R V] :
    LeftNearAlgebra.IsNull (⟨lone⟩ : RightView V) :=
  fun x ↦ RightView.ext (DoubleNearAlgebra.rmul_lone R x.val)

/-- `rone` is a null element in `LeftView V`. -/
theorem isNull_rone_leftView (R : Type*) {V : Type*} [Semiring R] [AddCommGroup V]
    [Module R V] [DoubleMonoid V] [DoubleNearAlgebra R V] :
    LeftNearAlgebra.IsNull (⟨rone⟩ : LeftView V) :=
  fun x ↦ LeftView.ext (DoubleNearAlgebra.lmul_rone R x.val)

end Views

section AlgebraicLaws

/-- Right multiplication by `0` annihilates every element under `⋉`: `x ⋉ 0 = 0`. -/
theorem lmul_zero (R : Type*) {V : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    [DoubleMonoid V] [DoubleNearAlgebra R V] (x : V) : x ⋉ (0 : V) = 0 :=
  let _ : LeftDistribClass (LeftView V) := LeftView.leftDistribClass R
  congrArg LeftView.val (LeftNearAlgebra.mul_zero (⟨x⟩ : LeftView V))

/-- Right multiplication by `0` annihilates every element under `⋊`: `x ⋊ 0 = 0`. -/
theorem rmul_zero (R : Type*) {V : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    [DoubleMonoid V] [DoubleNearAlgebra R V] (x : V) : x ⋊ (0 : V) = 0 :=
  let _ : LeftDistribClass (RightView V) := RightView.leftDistribClass R
  congrArg RightView.val (LeftNearAlgebra.mul_zero (⟨x⟩ : RightView V))

/-- Negation commutes with `⋉` on the right: `x ⋉ (-y) = -(x ⋉ y)`. -/
theorem lmul_neg (R : Type*) {V : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    [DoubleMonoid V] [DoubleNearAlgebra R V] (x y : V) : x ⋉ (-y) = -(x ⋉ y) :=
  let _ : LeftDistribClass (LeftView V) := LeftView.leftDistribClass R
  congrArg LeftView.val (LeftNearAlgebra.mul_neg (⟨x⟩ : LeftView V) ⟨y⟩)

/-- Negation commutes with `⋊` on the right: `x ⋊ (-y) = -(x ⋊ y)`. -/
theorem rmul_neg (R : Type*) {V : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    [DoubleMonoid V] [DoubleNearAlgebra R V] (x y : V) : x ⋊ (-y) = -(x ⋊ y) :=
  let _ : LeftDistribClass (RightView V) := RightView.leftDistribClass R
  congrArg RightView.val (LeftNearAlgebra.mul_neg (⟨x⟩ : RightView V) ⟨y⟩)

/-- Subtraction distributes over `⋉` from the left: `x ⋉ (y - z) = x ⋉ y - x ⋉ z`. -/
theorem lmul_sub (R : Type*) {V : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    [DoubleMonoid V] [DoubleNearAlgebra R V] (x y z : V) :
    x ⋉ (y - z) = x ⋉ y - x ⋉ z :=
  let _ : LeftDistribClass (LeftView V) := LeftView.leftDistribClass R
  congrArg LeftView.val (LeftNearAlgebra.mul_sub (⟨x⟩ : LeftView V) ⟨y⟩ ⟨z⟩)

/-- Subtraction distributes over `⋊` from the left: `x ⋊ (y - z) = x ⋊ y - x ⋊ z`. -/
theorem rmul_sub (R : Type*) {V : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    [DoubleMonoid V] [DoubleNearAlgebra R V] (x y z : V) :
    x ⋊ (y - z) = x ⋊ y - x ⋊ z :=
  let _ : LeftDistribClass (RightView V) := RightView.leftDistribClass R
  congrArg RightView.val (LeftNearAlgebra.mul_sub (⟨x⟩ : RightView V) ⟨y⟩ ⟨z⟩)

end AlgebraicLaws

/-! ### 3. Left/right units, invertibility, and null-shifted inversion -/

section Units

/-- Bundled `⋉`-invertible element in a `DoubleMonoid V`. -/
structure LUnit (V : Type*) [DoubleMonoid V] where
  /-- The underlying element of `V`. -/
  val : V
  /-- The two-sided `⋉`-inverse of `val`. -/
  inv : V
  /-- Right inverse law `val ⋉ inv = lone`. -/
  val_lmul_inv : val ⋉ inv = lone
  /-- Left inverse law `inv ⋉ val = lone`. -/
  inv_lmul_val : inv ⋉ val = lone

namespace LUnit

section
variable {V : Type*} [DoubleMonoid V]

@[ext] theorem ext {a b : LUnit V} (h : a.val = b.val) : a = b := by
  have hinv : a.inv = b.inv := by
    calc a.inv = a.inv ⋉ lone := (lmul_lone a.inv).symm
      _ = a.inv ⋉ (b.val ⋉ b.inv) := by rw [b.val_lmul_inv]
      _ = (a.inv ⋉ a.val) ⋉ b.inv := by rw [← lmul_assoc, h]
      _ = b.inv := by rw [a.inv_lmul_val, lone_lmul]
  cases a; cases b; simp only at h hinv; subst h hinv; rfl

/-- Multiplicative identity unit `1` in `LUnit V`. -/
instance instOne : One (LUnit V) := ⟨⟨lone, lone, lone_lmul lone, lone_lmul lone⟩⟩

/-- Multiplication of `⋉`-units in `LUnit V`. -/
instance instMul : Mul (LUnit V) :=
  ⟨fun a b ↦ ⟨a.val ⋉ b.val, b.inv ⋉ a.inv,
    by rw [lmul_assoc, ← lmul_assoc b.val, b.val_lmul_inv, lone_lmul, a.val_lmul_inv],
    by rw [lmul_assoc, ← lmul_assoc a.inv, a.inv_lmul_val, lone_lmul, b.inv_lmul_val]⟩⟩

/-- Inversion of a `⋉`-unit in `LUnit V`. -/
instance instInv : Inv (LUnit V) := ⟨fun a ↦ ⟨a.inv, a.val, a.inv_lmul_val, a.val_lmul_inv⟩⟩

@[simp, grind =] theorem one_val : (1 : LUnit V).val = lone := rfl
@[simp, grind =] theorem one_inv : (1 : LUnit V).inv = lone := rfl
@[simp, grind =] theorem mul_val (a b : LUnit V) : (a * b).val = a.val ⋉ b.val := rfl
@[simp, grind =] theorem mul_inv_field (a b : LUnit V) : (a * b).inv = b.inv ⋉ a.inv := rfl
@[simp, grind =] theorem inv_val (a : LUnit V) : (a⁻¹).val = a.inv := rfl
@[simp, grind =] theorem inv_inv_field (a : LUnit V) : (a⁻¹).inv = a.val := rfl

/-- Group structure on `LUnit V`. -/
instance instGroup : Group (LUnit V) :=
  { mul_assoc := fun a b c ↦ ext (lmul_assoc a.val b.val c.val),
    one_mul := fun a ↦ ext (lone_lmul a.val), mul_one := fun a ↦ ext (lmul_lone a.val),
    inv_mul_cancel := fun a ↦ ext a.inv_lmul_val }

end

/-- Multiplicative isomorphism between `LUnit V` and `(LeftView V)ˣ`. -/
def mulEquiv (V : Type*) [DoubleMonoid V] : LUnit V ≃* (LeftView V)ˣ :=
  { toFun := fun a ↦ ⟨⟨a.val⟩, ⟨a.inv⟩, LeftView.ext a.val_lmul_inv, LeftView.ext a.inv_lmul_val⟩,
    invFun := fun u ↦ ⟨(u : LeftView V).val, (↑u⁻¹ : LeftView V).val,
      congrArg LeftView.val u.val_inv, congrArg LeftView.val u.inv_val⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ Units.ext rfl,
    map_mul' := fun _ _ ↦ Units.ext rfl }

/-- Definitional formula for `LUnit.mulEquiv`. -/
theorem mulEquiv_def (V : Type*) [DoubleMonoid V] :
    (mulEquiv V : LUnit V → (LeftView V)ˣ) =
      fun a ↦ ⟨⟨a.val⟩, ⟨a.inv⟩, LeftView.ext a.val_lmul_inv, LeftView.ext a.inv_lmul_val⟩ := rfl

section
variable {V : Type*} [DoubleMonoid V]
@[simp, grind =] theorem mulEquiv_apply (a : LUnit V) : (mulEquiv V a : LeftView V) = ⟨a.val⟩ := rfl
@[simp, grind =] theorem mulEquiv_inv_apply (a : LUnit V) :
    (↑(mulEquiv V a)⁻¹ : LeftView V) = ⟨a.inv⟩ := rfl
@[simp, grind =] theorem mulEquiv_symm_val (u : (LeftView V)ˣ) :
    ((mulEquiv V).symm u).val = (u : LeftView V).val := rfl
@[simp, grind =] theorem mulEquiv_symm_inv (u : (LeftView V)ˣ) :
    ((mulEquiv V).symm u).inv = (↑u⁻¹ : LeftView V).val := rfl
end

end LUnit

section
variable {V : Type*} [DoubleMonoid V]
/-- Predicate asserting that `x : V` is `⋉`-invertible. -/
def IsLUnit (x : V) : Prop := ∃ u : LUnit V, u.val = x
/-- Definitional expansion of `IsLUnit`. -/
theorem isLUnit_def (x : V) : IsLUnit x = (∃ u : LUnit V, u.val = x) := rfl
@[simp, grind =] theorem isLUnit_iff {x : V} : IsLUnit x ↔ ∃ u : LUnit V, u.val = x := Iff.rfl
/-- Equivalence between `IsLUnit x` and `IsUnit (⟨x⟩ : LeftView V)`. -/
theorem isLUnit_iff_isUnit_leftView {x : V} : IsLUnit x ↔ IsUnit (⟨x⟩ : LeftView V) :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨LUnit.mulEquiv V u, LeftView.ext hu⟩,
    fun ⟨u, hu⟩ ↦ ⟨(LUnit.mulEquiv V).symm u, congrArg LeftView.val hu⟩⟩
/-- Canonical `LUnit V` witness extracted from `hx : IsLUnit x`. -/
noncomputable def IsLUnit.unit {x : V} (hx : IsLUnit x) : LUnit V := Classical.choose hx
@[simp, grind =] theorem IsLUnit.unit_val {x : V} (hx : IsLUnit x) :
    hx.unit.val = x := Classical.choose_spec hx
/-- Any `u : LUnit V` with `u.val = x` equals `hx.unit`. -/
theorem IsLUnit.unit_eq {x : V} (hx : IsLUnit x) {u : LUnit V} (hu : u.val = x) :
    u = hx.unit := LUnit.ext (hu.trans hx.unit_val.symm)
/-- The neutral element `lone` is `⋉`-invertible. -/
theorem isLUnit_lone : IsLUnit (lone : V) := ⟨1, rfl⟩
/-- `⋉`-invertibility is closed under `⋉`. -/
theorem IsLUnit.lmul {x y : V} (hx : IsLUnit x) (hy : IsLUnit y) : IsLUnit (x ⋉ y) :=
  ⟨hx.unit * hy.unit, by simp only [LUnit.mul_val, IsLUnit.unit_val]⟩
/-- The `⋉`-inverse of a `⋉`-unit is `⋉`-invertible. -/
theorem LUnit.isLUnit_inv (u : LUnit V) : IsLUnit u.inv := ⟨u⁻¹, rfl⟩
end

/-- Bundled `⋊`-invertible element in a `DoubleMonoid V`. -/
structure RUnit (V : Type*) [DoubleMonoid V] where
  /-- The underlying element of `V`. -/
  val : V
  /-- The two-sided `⋊`-inverse of `val`. -/
  inv : V
  /-- Right inverse law `val ⋊ inv = rone`. -/
  val_rmul_inv : val ⋊ inv = rone
  /-- Left inverse law `inv ⋊ val = rone`. -/
  inv_rmul_val : inv ⋊ val = rone

namespace RUnit

section
variable {V : Type*} [DoubleMonoid V]

@[ext] theorem ext {a b : RUnit V} (h : a.val = b.val) : a = b := by
  have hinv : a.inv = b.inv := by
    calc a.inv = a.inv ⋊ rone := (rmul_rone a.inv).symm
      _ = a.inv ⋊ (b.val ⋊ b.inv) := by rw [b.val_rmul_inv]
      _ = (a.inv ⋊ a.val) ⋊ b.inv := by rw [← rmul_assoc, h]
      _ = b.inv := by rw [a.inv_rmul_val, rone_rmul]
  cases a; cases b; simp only at h hinv; subst h hinv; rfl

/-- Multiplicative identity unit `1` in `RUnit V`. -/
instance instOne : One (RUnit V) := ⟨⟨rone, rone, rone_rmul rone, rone_rmul rone⟩⟩
/-- Multiplication of `⋊`-units in `RUnit V`. -/
instance instMul : Mul (RUnit V) :=
  ⟨fun a b ↦ ⟨a.val ⋊ b.val, b.inv ⋊ a.inv,
    by rw [rmul_assoc, ← rmul_assoc b.val, b.val_rmul_inv, rone_rmul, a.val_rmul_inv],
    by rw [rmul_assoc, ← rmul_assoc a.inv, a.inv_rmul_val, rone_rmul, b.inv_rmul_val]⟩⟩
/-- Inversion of a `⋊`-unit in `RUnit V`. -/
instance instInv : Inv (RUnit V) := ⟨fun a ↦ ⟨a.inv, a.val, a.inv_rmul_val, a.val_rmul_inv⟩⟩

@[simp, grind =] theorem one_val : (1 : RUnit V).val = rone := rfl
@[simp, grind =] theorem one_inv : (1 : RUnit V).inv = rone := rfl
@[simp, grind =] theorem mul_val (a b : RUnit V) : (a * b).val = a.val ⋊ b.val := rfl
@[simp, grind =] theorem mul_inv_field (a b : RUnit V) : (a * b).inv = b.inv ⋊ a.inv := rfl
@[simp, grind =] theorem inv_val (a : RUnit V) : (a⁻¹).val = a.inv := rfl
@[simp, grind =] theorem inv_inv_field (a : RUnit V) : (a⁻¹).inv = a.val := rfl

/-- Group structure on `RUnit V`. -/
instance instGroup : Group (RUnit V) :=
  { mul_assoc := fun a b c ↦ ext (rmul_assoc a.val b.val c.val),
    one_mul := fun a ↦ ext (rone_rmul a.val), mul_one := fun a ↦ ext (rmul_rone a.val),
    inv_mul_cancel := fun a ↦ ext a.inv_rmul_val }

end

/-- Multiplicative isomorphism between `RUnit V` and `(RightView V)ˣ`. -/
def mulEquiv (V : Type*) [DoubleMonoid V] : RUnit V ≃* (RightView V)ˣ :=
  { toFun := fun a ↦ ⟨⟨a.val⟩, ⟨a.inv⟩, RightView.ext a.val_rmul_inv, RightView.ext a.inv_rmul_val⟩,
    invFun := fun u ↦ ⟨(u : RightView V).val, (↑u⁻¹ : RightView V).val,
      congrArg RightView.val u.val_inv, congrArg RightView.val u.inv_val⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ Units.ext rfl,
    map_mul' := fun _ _ ↦ Units.ext rfl }

/-- Definitional formula for `RUnit.mulEquiv`. -/
theorem mulEquiv_def (V : Type*) [DoubleMonoid V] :
    (mulEquiv V : RUnit V → (RightView V)ˣ) =
      fun a ↦ ⟨⟨a.val⟩, ⟨a.inv⟩, RightView.ext a.val_rmul_inv, RightView.ext a.inv_rmul_val⟩ := rfl

section
variable {V : Type*} [DoubleMonoid V]
@[simp, grind =] theorem mulEquiv_apply (a : RUnit V) :
    (mulEquiv V a : RightView V) = ⟨a.val⟩ := rfl
@[simp, grind =] theorem mulEquiv_inv_apply (a : RUnit V) :
    (↑(mulEquiv V a)⁻¹ : RightView V) = ⟨a.inv⟩ := rfl
@[simp, grind =] theorem mulEquiv_symm_val (u : (RightView V)ˣ) :
    ((mulEquiv V).symm u).val = (u : RightView V).val := rfl
@[simp, grind =] theorem mulEquiv_symm_inv (u : (RightView V)ˣ) :
    ((mulEquiv V).symm u).inv = (↑u⁻¹ : RightView V).val := rfl
end

end RUnit

section
variable {V : Type*} [DoubleMonoid V]
/-- Predicate asserting that `x : V` is `⋊`-invertible. -/
def IsRUnit (x : V) : Prop := ∃ u : RUnit V, u.val = x
/-- Definitional expansion of `IsRUnit`. -/
theorem isRUnit_def (x : V) : IsRUnit x = (∃ u : RUnit V, u.val = x) := rfl
@[simp, grind =] theorem isRUnit_iff {x : V} : IsRUnit x ↔ ∃ u : RUnit V, u.val = x := Iff.rfl
/-- Equivalence between `IsRUnit x` and `IsUnit (⟨x⟩ : RightView V)`. -/
theorem isRUnit_iff_isUnit_rightView {x : V} : IsRUnit x ↔ IsUnit (⟨x⟩ : RightView V) :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨RUnit.mulEquiv V u, RightView.ext hu⟩,
    fun ⟨u, hu⟩ ↦ ⟨(RUnit.mulEquiv V).symm u, congrArg RightView.val hu⟩⟩
/-- Canonical `RUnit V` witness extracted from `hx : IsRUnit x`. -/
noncomputable def IsRUnit.unit {x : V} (hx : IsRUnit x) : RUnit V := Classical.choose hx
@[simp, grind =] theorem IsRUnit.unit_val {x : V} (hx : IsRUnit x) :
    hx.unit.val = x := Classical.choose_spec hx
/-- Any `u : RUnit V` with `u.val = x` equals `hx.unit`. -/
theorem IsRUnit.unit_eq {x : V} (hx : IsRUnit x) {u : RUnit V} (hu : u.val = x) :
    u = hx.unit := RUnit.ext (hu.trans hx.unit_val.symm)
/-- The neutral element `rone` is `⋊`-invertible. -/
theorem isRUnit_rone : IsRUnit (rone : V) := ⟨1, rfl⟩
/-- `⋊`-invertibility is closed under `⋊`. -/
theorem IsRUnit.rmul {x y : V} (hx : IsRUnit x) (hy : IsRUnit y) : IsRUnit (x ⋊ y) :=
  ⟨hx.unit * hy.unit, by simp only [RUnit.mul_val, IsRUnit.unit_val]⟩
/-- The `⋊`-inverse of a `⋊`-unit is `⋊`-invertible. -/
theorem RUnit.isRUnit_inv (u : RUnit V) : IsRUnit u.inv := ⟨u⁻¹, rfl⟩
end

section NullShift

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] [DoubleMonoid V]
  [DoubleNearAlgebra R V]

/-- Shifting a `⋉`-unit `x` by `r • rone` yields a `⋉`-unit `x + r • rone`. -/
def lunitAddRone (x : LUnit V) (r : R) : LUnit V :=
  (LUnit.mulEquiv V).symm <|
    @LeftNearAlgebra.unitAddOfIsNull (LeftView V) _ _ (LeftView.leftDistribClass R)
      (LUnit.mulEquiv V x) ⟨r • rone⟩
      (@LeftNearAlgebra.IsNull.smul R (LeftView V) _ _ _ _ (LeftView.leftDistribClass R)
        (LeftView.leftNearAlgebra R) ⟨rone⟩ (isNull_rone_leftView R) r)

@[simp, grind =] theorem lunitAddRone_val (x : LUnit V) (r : R) :
    (lunitAddRone x r).val = x.val + r • rone := rfl
@[simp, grind =] theorem lunitAddRone_inv (x : LUnit V) (r : R) :
    (lunitAddRone x r).inv = (lone - r • rone) ⋉ x.inv := rfl

/-- Shifting a `⋉`-invertible element by `r • rone` preserves `⋉`-invertibility. -/
theorem isLUnit_add_rone {x : V} (hx : IsLUnit x) (r : R) : IsLUnit (x + r • rone) :=
  ⟨lunitAddRone hx.unit r, by simp only [lunitAddRone_val, IsLUnit.unit_val]⟩

/-- Shifting a `⋊`-unit `x` by `r • lone` yields a `⋊`-unit `x + r • lone`. -/
def runitAddLone (x : RUnit V) (r : R) : RUnit V :=
  (RUnit.mulEquiv V).symm <|
    @LeftNearAlgebra.unitAddOfIsNull (RightView V) _ _ (RightView.leftDistribClass R)
      (RUnit.mulEquiv V x) ⟨r • lone⟩
      (@LeftNearAlgebra.IsNull.smul R (RightView V) _ _ _ _ (RightView.leftDistribClass R)
        (RightView.leftNearAlgebra R) ⟨lone⟩ (isNull_lone_rightView R) r)

@[simp, grind =] theorem runitAddLone_val (x : RUnit V) (r : R) :
    (runitAddLone x r).val = x.val + r • lone := rfl
@[simp, grind =] theorem runitAddLone_inv (x : RUnit V) (r : R) :
    (runitAddLone x r).inv = (rone - r • lone) ⋊ x.inv := rfl

/-- Shifting a `⋊`-invertible element by `r • lone` preserves `⋊`-invertibility. -/
theorem isRUnit_add_lone {x : V} (hx : IsRUnit x) (r : R) : IsRUnit (x + r • lone) :=
  ⟨runitAddLone hx.unit r, by simp only [runitAddLone_val, IsRUnit.unit_val]⟩

omit [DoubleNearAlgebra R V] in
private theorem isUnit_leftView_or (x : LUnit V) (α β : R)
    (h : IsLUnit (α • x.val + β • lone) ∨ IsLUnit (β • x.inv + α • lone)) :
    IsUnit (α • (LUnit.mulEquiv V x : LeftView V) + β • 1) ∨
      IsUnit (β • (↑(LUnit.mulEquiv V x)⁻¹ : LeftView V) + α • 1) :=
  h.elim (fun h₁ ↦ Or.inl (isLUnit_iff_isUnit_leftView.mp h₁))
    (fun h₂ ↦ Or.inr (isLUnit_iff_isUnit_leftView.mp h₂))

/-- Transfer of null-shifted left-combination invertibility from `LeftView V` to `⋉`-units. -/
theorem isLUnit_smul_add_smul_add_smul_left (x : LUnit V) (α β γ : R)
    (h : IsLUnit (α • x.val + β • lone) ∨ IsLUnit (β • x.inv + α • lone)) :
    IsLUnit (α • x.val + β • lone + γ • rone) := by
  have hld : LeftDistribClass (LeftView V) := LeftView.leftDistribClass R
  rw [isLUnit_iff_isUnit_leftView]
  exact isUnit_smul_add_smul_add_smul_left (LUnit.mulEquiv V x)
    (isNull_rone_leftView R) α β γ (isUnit_leftView_or x α β h)

/-- Transfer of null-shifted right-combination invertibility from `LeftView V` to `⋉`-units. -/
theorem isLUnit_smul_add_smul_add_smul_right (x : LUnit V) (α β γ : R)
    (h : IsLUnit (α • x.val + β • lone) ∨ IsLUnit (β • x.inv + α • lone)) :
    IsLUnit (β • x.inv + α • lone + γ • rone) := by
  have hld : LeftDistribClass (LeftView V) := LeftView.leftDistribClass R
  rw [isLUnit_iff_isUnit_leftView]
  exact isUnit_smul_add_smul_add_smul_right (LUnit.mulEquiv V x)
    (isNull_rone_leftView R) α β γ (isUnit_leftView_or x α β h)

/-- Reciprocal `⋉`-inversion identity transferred via `LeftView V`. -/
theorem smul_linv_add_smul_linv_add_smul_rone_eq_lone (x : LUnit V) (α β γ : R)
    {u₁ u₂ : LUnit V} (hu₁ : u₁.val = α • x.val + β • lone + γ • rone)
    (hu₂ : u₂.val = β • x.inv + α • lone + γ • rone) :
    β • u₁.inv + α • u₂.inv + γ • rone = lone := by
  have hld : LeftDistribClass (LeftView V) := LeftView.leftDistribClass R
  exact congrArg LeftView.val <|
    smul_inv_add_smul_inv_add_smul_eq_one (LUnit.mulEquiv V x)
      (isNull_rone_leftView R) α β γ (u₁ := LUnit.mulEquiv V u₁) (u₂ := LUnit.mulEquiv V u₂)
      (LeftView.ext hu₁) (LeftView.ext hu₂)

/-- Reciprocal `⋊`-inversion identity transferred via `RightView V`. -/
theorem smul_rinv_add_smul_rinv_add_smul_lone_eq_rone (x : RUnit V) (α β γ : R)
    {u₁ u₂ : RUnit V} (hu₁ : u₁.val = α • x.val + β • rone + γ • lone)
    (hu₂ : u₂.val = β • x.inv + α • rone + γ • lone) :
    β • u₁.inv + α • u₂.inv + γ • lone = rone := by
  have hld : LeftDistribClass (RightView V) := RightView.leftDistribClass R
  exact congrArg RightView.val <|
    smul_inv_add_smul_inv_add_smul_eq_one (RUnit.mulEquiv V x)
      (isNull_lone_rightView R) α β γ (u₁ := RUnit.mulEquiv V u₁) (u₂ := RUnit.mulEquiv V u₂)
      (RightView.ext hu₁) (RightView.ext hu₂)

end NullShift

end Units

end DoubleNearAlgebra

end Papers.arxiv_2007_03082
