module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, "Sherman-Morrison-Woodbury
   Identity for Tensors", arXiv:2007.01816 (v1), https://arxiv.org/abs/2007.01816. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.TensorProduct.OuterProduct
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.RCLike.Basic

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Preliminaries of Einstein-Product Tensors

This module formalizes Section 2 (`Preliminaries of Tensors`) of Shih Yu Chang,
*Sherman-Morrison-Woodbury Identity for Tensors* (`arXiv:2007.01816v1`), under standard Lean
axioms.

Tensors of split order `(M, N)` with row mode dimensions `I : Fin M → ℕ` and column mode
dimensions `J : Fin N → ℕ` over a scalar type `R` are modeled by `EinsteinTensor I J R`, equipped
with a linear equivalence `orderArrayEquiv` to flat order-`(M + N)` multiway arrays
`((k : Fin (M + N)) → Fin (Fin.append I J k)) → R`. We develop the Einstein product, identity
tensor, conjugate transpose, Hermitian predicate, mixed-radix unfolding equivalence `unfold` /
`fold` into `Matrix (Fin (∏ m, I m)) (Fin (∏ n, J n)) R`, unfolding rank, tensor inverse, the
full-rank invertibility criterion, the Moore–Penrose generalized inverse over `RCLike` scalars
(`ℝ` and `ℂ`), and the tensor trace, inner product, and Frobenius norm.

## Main declarations

- `EinsteinTensor`, `splitMultiIndexEquiv`, `orderArrayEquiv`: bipartite multiway tensor carrier
  and linear equivalence with flat order-`(M + N)` arrays.
- `einsteinProd`, `matrixOneModeEquiv`, `identityTensor`, `conjTranspose`, `IsHermitianTensor`:
  Einstein contraction product, one-mode matrix specialization, Kronecker-delta identity tensor,
  conjugate transpose, and Hermitian tensors.
- `unfoldIndex`, `val_unfoldIndex`, `val_unfoldIndex_add_one`, `unfold`, `fold`,
  `unfoldLinearEquiv`: column-major mixed-radix index bijection and tensor-matrix unfolding
  isomorphism preserving addition, scalar multiplication, Einstein products, identity tensors,
  and conjugate transposes.
- `unfoldingRank`, `HasFullRowRank`, `HasFullColRank`: matrix unfolding rank and full row/column
  rank predicates.
- `IsTensorInverse`, `IsInvertibleTensor`, `tensorInv`, `isInvertibleTensor_iff_unfoldingRank_eq`,
  `isInvertibleTensor_iff_unfoldingRank_eq_complex`: two-sided Einstein tensor inverse and the
  full-unfolding-rank invertibility characterization.
- `IsMoorePenroseTensor`, `mpInv`: four-equation Moore–Penrose generalized inverse of a tensor,
  existence and uniqueness over `RCLike` scalars, `unfold_mpInv` bridge to `Matrix.pinv`, and
  normal-equation identities including `mpInv_eq_mpInv_conjTranspose_einsteinProd_self` and
  `einsteinProd_mpInv_conjTranspose_self_einsteinProd_self`.
- `tensorTrace`, `tensorInner`, `frobeniusNorm`: diagonal trace, sesquilinear inner product, and
  Frobenius norm bridged to `Matrix.Norms.Frobenius` via `frobeniusNorm_eq_matrix_frobeniusNorm`.

## Source correspondence

Corresponds to `TensorSheMorWoodbury_v1.tex`, Section 2
(`\label{sec: Preliminaries of Tensors}`):
- Order-`(M + N)` tensors and entrywise addition (`\label{eq: tensor addition definition}`),
  Definition 2.1 (`\label{def: zero tensor}`): `EinsteinTensor`, `orderArrayEquiv`, `Zero`, `Add`,
  `AddCommMonoid`, `AddCommGroup`, `Module`.
- Einstein product (`\label{eq: Einstein product definition}`) and `L = M = N = 1` matrix
  reduction: `einsteinProd`, `matrixOneModeEquiv`, `matrixOneModeEquiv_einsteinProd`.
- Definition 2.2 (`\label{def: identity tensor}`, `\label{eq: identity tensor definition}`):
  `identityTensor` (with matching row and column mode dimensions `I`, as used in Eq. (2.3) and
  Definition 2.4).
- Definition 2.3 (`\label{def: tensor conjugate transpose}`,
  `\label{eq:tensor conjugate transpose definition}`): `conjTranspose`, `IsHermitianTensor`.
- Definition 2.4 (`\label{def: inverse of a tensor}`, `\label{eq:tensor invertible definition}`):
  `IsTensorInverse`, `IsInvertibleTensor`, `tensorInv`.
- Definition 2.5 (`\label{def: Moore-Penrose Inverse}`, `\label{eq: Moore-Penrose Inverse rules}`):
  `IsMoorePenroseTensor`, `mpInv` (with Penrose rule (3) contracting along the `N` shared column
  modes `einsteinProd A X`).
- Tensor trace (`\label{eq: tensor trace def}`), inner product
  (`\label{eq: tensor inner product def}`), and Frobenius norm (`\label{eq:Frobenius norm}`):
  `tensorTrace`, `tensorInner`, `frobeniusNorm`.
- Tensor unfolding map `φ` (`\label{eq:unfold mapping}`) and mixed-radix index `ϕ`
  (`\label{row indices mapping}`, `\label{column indices mapping}`): `unfoldIndex`,
  `val_unfoldIndex`, `val_unfoldIndex_add_one`, `unfold`, `fold`, `unfoldLinearEquiv`.
- Definition 2.6 (`\label{def: unfolding rank of tensor}`): `unfoldingRank`, `HasFullRowRank`,
  `HasFullColRank`.
- Lemma 2.7 (`\label{lemma:condition for the existence of a tensor inverse}`):
  `isInvertibleTensor_iff_unfoldingRank_eq`, `isInvertibleTensor_iff_unfoldingRank_eq_complex`.
-/

public section

namespace Papers.arxiv_2007_01816

open scoped Matrix

/-! ### 1. Bipartite multiway tensor carrier and unsplit array bridge -/

/-- A bipartite multiway tensor with `M` row modes of dimensions `I : Fin M → ℕ` and `N` column
modes of dimensions `J : Fin N → ℕ` over a scalar type `R`. -/
@[ext]
structure EinsteinTensor {M N : ℕ} (I : Fin M → ℕ) (J : Fin N → ℕ) (R : Type*) where
  /-- Entry `a_{i₁,…,i_M, j₁,…,j_N}` at row multi-index `i` and column multi-index `j`. -/
  entry : ((m : Fin M) → Fin (I m)) → ((n : Fin N) → Fin (J n)) → R

section CarrierAPI

variable {M N : ℕ} {I : Fin M → ℕ} {J : Fin N → ℕ} {R : Type*}

/-- Evaluating `EinsteinTensor.mk` at `(i, j)` returns the underlying function value. -/
@[simp] theorem mk_entry (f : ((m : Fin M) → Fin (I m)) → ((n : Fin N) → Fin (J n)) → R)
    (i : (m : Fin M) → Fin (I m)) (j : (n : Fin N) → Fin (J n)) :
    (EinsteinTensor.mk f).entry i j = f i j := by rfl
/-- Pointwise entry characterization of tensor equality. -/
theorem ext_iff {A B : EinsteinTensor I J R} :
    A = B ↔ ∀ i j, A.entry i j = B.entry i j :=
  ⟨fun h _ _ ↦ h ▸ rfl, fun h ↦ EinsteinTensor.ext (funext fun i ↦ funext fun j ↦ h i j)⟩
/-- Decidable equality on `EinsteinTensor I J R` inherited from decidable scalar equality. -/
instance instDecidableEq [DecidableEq R] : DecidableEq (EinsteinTensor I J R) :=
  fun A B ↦ decidable_of_iff (A.entry = B.entry) EinsteinTensor.ext_iff.symm
/-- Subsingleton structure on `EinsteinTensor I J R` over a subsingleton scalar type. -/
instance instSubsingleton [Subsingleton R] : Subsingleton (EinsteinTensor I J R) :=
  ⟨fun _ _ ↦ ext_iff.mpr fun _ _ ↦ Subsingleton.elim _ _⟩

/-- Canonical bijection splitting an order-`(M + N)` multi-index along `Fin.append I J` into a pair
of row and column multi-indices. -/
def splitMultiIndexEquiv (I : Fin M → ℕ) (J : Fin N → ℕ) :
    ((k : Fin (M + N)) → Fin (Fin.append I J k)) ≃
      (((m : Fin M) → Fin (I m)) × ((n : Fin N) → Fin (J n))) where
  toFun θ :=
    (fun m ↦ Fin.cast (Fin.append_left I J m) (θ (Fin.castAdd N m)),
     fun n ↦ Fin.cast (Fin.append_right I J n) (θ (Fin.natAdd M n)))
  invFun ij := Fin.addCases
    (fun m ↦ Fin.cast (Fin.append_left I J m).symm (ij.1 m))
    (fun n ↦ Fin.cast (Fin.append_right I J n).symm (ij.2 n))
  left_inv θ := by
    funext k; refine Fin.addCases (fun m ↦ ?_) (fun n ↦ ?_) k
    · simp [Fin.addCases_left]
    · simp [Fin.addCases_right]
  right_inv ij := by
    ext m
    · simp [Fin.addCases_left]
    · simp [Fin.addCases_right]
/-- First projection of `splitMultiIndexEquiv` extracts the left `M` coordinates. -/
@[simp, grind =] theorem splitMultiIndexEquiv_fst (I : Fin M → ℕ) (J : Fin N → ℕ)
    (θ : (k : Fin (M + N)) → Fin (Fin.append I J k)) (m : Fin M) :
    (splitMultiIndexEquiv I J θ).1 m = Fin.cast (Fin.append_left I J m) (θ (Fin.castAdd N m)) := by
  rfl
/-- Second projection of `splitMultiIndexEquiv` extracts the right `N` coordinates. -/
@[simp, grind =] theorem splitMultiIndexEquiv_snd (I : Fin M → ℕ) (J : Fin N → ℕ)
    (θ : (k : Fin (M + N)) → Fin (Fin.append I J k)) (n : Fin N) :
    (splitMultiIndexEquiv I J θ).2 n = Fin.cast (Fin.append_right I J n) (θ (Fin.natAdd M n)) := by
  rfl

/-- Zero tensor whose entries are all zero. -/
instance instZero [Zero R] : Zero (EinsteinTensor I J R) := ⟨⟨fun _ _ ↦ 0⟩⟩
/-- Inhabited instance on `EinsteinTensor I J R` defaulting to the zero tensor. -/
instance instInhabited [Zero R] : Inhabited (EinsteinTensor I J R) := ⟨0⟩
/-- Entrywise addition of tensors of the same dimensions. -/
instance instAdd [Add R] : Add (EinsteinTensor I J R) :=
  ⟨fun A B ↦ ⟨fun i j ↦ A.entry i j + B.entry i j⟩⟩
/-- Entrywise negation of a tensor. -/
instance instNeg [Neg R] : Neg (EinsteinTensor I J R) := ⟨fun A ↦ ⟨fun i j ↦ -A.entry i j⟩⟩
/-- Entrywise subtraction of tensors of the same dimensions. -/
instance instSub [Sub R] : Sub (EinsteinTensor I J R) :=
  ⟨fun A B ↦ ⟨fun i j ↦ A.entry i j - B.entry i j⟩⟩
/-- Entrywise scalar multiplication on `EinsteinTensor I J R`. -/
instance instSMul {S : Type*} [SMul S R] : SMul S (EinsteinTensor I J R) :=
  ⟨fun c A ↦ ⟨fun i j ↦ c • A.entry i j⟩⟩

/-- Every entry of the zero tensor `0` is `0`. -/
@[simp, grind =] theorem zero_entry [Zero R] (i : (m : Fin M) → Fin (I m))
    (j : (n : Fin N) → Fin (J n)) : (0 : EinsteinTensor I J R).entry i j = 0 := by rfl
/-- Entry of a tensor sum `A + B`. -/
@[simp, grind =] theorem add_entry [Add R] (A B : EinsteinTensor I J R)
    (i : (m : Fin M) → Fin (I m)) (j : (n : Fin N) → Fin (J n)) :
    (A + B).entry i j = A.entry i j + B.entry i j := by rfl
/-- Entry of a negated tensor `-A`. -/
@[simp, grind =] theorem neg_entry [Neg R] (A : EinsteinTensor I J R)
    (i : (m : Fin M) → Fin (I m)) (j : (n : Fin N) → Fin (J n)) :
    (-A).entry i j = -A.entry i j := by rfl
/-- Entry of a tensor difference `A - B`. -/
@[simp, grind =] theorem sub_entry [Sub R] (A B : EinsteinTensor I J R)
    (i : (m : Fin M) → Fin (I m)) (j : (n : Fin N) → Fin (J n)) :
    (A - B).entry i j = A.entry i j - B.entry i j := by rfl
/-- Entry of a scalar multiple `c • A`. -/
@[simp, grind =] theorem smul_entry {S : Type*} [SMul S R] (c : S) (A : EinsteinTensor I J R)
    (i : (m : Fin M) → Fin (I m)) (j : (n : Fin N) → Fin (J n)) :
    (c • A).entry i j = c • A.entry i j := by rfl

/-- Additive commutative monoid structure on `EinsteinTensor I J R`. -/
instance instAddCommMonoid [AddCommMonoid R] : AddCommMonoid (EinsteinTensor I J R) :=
  Function.Injective.addCommMonoid EinsteinTensor.entry
    (fun _ _ ↦ EinsteinTensor.ext) rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Additive commutative group structure on `EinsteinTensor I J R`. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (EinsteinTensor I J R) :=
  Function.Injective.addCommGroup EinsteinTensor.entry
    (fun _ _ ↦ EinsteinTensor.ext) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Module structure on `EinsteinTensor I J R` over any semiring `S` acting linearly on `R`. -/
instance instModule {S : Type*} [Semiring S] [AddCommMonoid R] [Module S R] :
    Module S (EinsteinTensor I J R) :=
  Function.Injective.module S
    { toFun := EinsteinTensor.entry, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ EinsteinTensor.ext) (fun _ _ ↦ rfl)
/-- Commuting scalar actions lift entrywise to `EinsteinTensor I J R`. -/
instance instSMulCommClass {S T : Type*} [SMul S R] [SMul T R] [SMulCommClass S T R] :
    SMulCommClass S T (EinsteinTensor I J R) :=
  ⟨fun s t A ↦ ext_iff.mpr fun i j ↦ smul_comm s t (A.entry i j)⟩
/-- Scalar towers lift entrywise to `EinsteinTensor I J R`. -/
instance instIsScalarTower {S T : Type*} [SMul S T] [SMul S R] [SMul T R] [IsScalarTower S T R] :
    IsScalarTower S T (EinsteinTensor I J R) :=
  ⟨fun s t A ↦ ext_iff.mpr fun i j ↦ smul_assoc s t (A.entry i j)⟩
/-- Entry of a finite sum of tensors equals the finite sum of their entries. -/
@[simp, grind =] theorem sum_entry {α : Type*} [AddCommMonoid R] (s : Finset α)
    (f : α → EinsteinTensor I J R) (i : (m : Fin M) → Fin (I m)) (j : (n : Fin N) → Fin (J n)) :
    (∑ a ∈ s, f a).entry i j = ∑ a ∈ s, (f a).entry i j :=
  map_sum
    ({ toFun := fun A : EinsteinTensor I J R ↦ A.entry i j
       map_zero' := rfl, map_add' := fun _ _ ↦ rfl } : EinsteinTensor I J R →+ R) f s

/-- Canonical `R`-linear equivalence between flat order-`(M + N)` multiway coordinate arrays
`((k : Fin (M + N)) → Fin (Fin.append I J k)) → R` and `(M, N)`-split tensors
`EinsteinTensor I J R`. -/
def orderArrayEquiv (I : Fin M → ℕ) (J : Fin N → ℕ) (R : Type*) [Semiring R] :
    (((k : Fin (M + N)) → Fin (Fin.append I J k)) → R) ≃ₗ[R] EinsteinTensor I J R where
  toFun A := ⟨fun i j ↦ A ((splitMultiIndexEquiv I J).symm (i, j))⟩
  invFun T θ := T.entry (splitMultiIndexEquiv I J θ).1 (splitMultiIndexEquiv I J θ).2
  left_inv A := by funext θ; simp only [Prod.mk.eta, Equiv.symm_apply_apply]
  right_inv T := by ext i j; simp only [Equiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Definitional characterization of `orderArrayEquiv` on entries. -/
@[simp, grind =] theorem orderArrayEquiv_entry [Semiring R] (I : Fin M → ℕ) (J : Fin N → ℕ)
    (A : ((k : Fin (M + N)) → Fin (Fin.append I J k)) → R)
    (i : (m : Fin M) → Fin (I m)) (j : (n : Fin N) → Fin (J n)) :
    (orderArrayEquiv I J R A).entry i j = A ((splitMultiIndexEquiv I J).symm (i, j)) := by rfl
/-- Evaluation of `(orderArrayEquiv I J R).symm` at an unsplit multi-index `θ`. -/
@[simp, grind =] theorem orderArrayEquiv_symm_apply [Semiring R] (I : Fin M → ℕ) (J : Fin N → ℕ)
    (T : EinsteinTensor I J R) (θ : (k : Fin (M + N)) → Fin (Fin.append I J k)) :
    (orderArrayEquiv I J R).symm T θ =
      T.entry (splitMultiIndexEquiv I J θ).1 (splitMultiIndexEquiv I J θ).2 := by rfl

end CarrierAPI

/-! ### 2. Einstein product, identity tensor, and conjugate transpose -/

section EinsteinProduct

variable {M N L P : ℕ} {I : Fin M → ℕ} {J : Fin N → ℕ} {K : Fin L → ℕ} {Q : Fin P → ℕ}

/-- The order-`N` Einstein product `A ⋆_N B` contracting the `N` column modes of
`A : EinsteinTensor I J R` against the `N` row modes of `B : EinsteinTensor J K R`. -/
def einsteinProd {R : Type*} [Semiring R]
    (A : EinsteinTensor I J R) (B : EinsteinTensor J K R) : EinsteinTensor I K R :=
  ⟨fun i k ↦ ∑ j : (n : Fin N) → Fin (J n), A.entry i j * B.entry j k⟩
/-- Definitional expansion of `einsteinProd`. -/
theorem einsteinProd_def {R : Type*} [Semiring R]
    (A : EinsteinTensor I J R) (B : EinsteinTensor J K R) :
    einsteinProd A B = ⟨fun i k ↦ ∑ j : (n : Fin N) → Fin (J n), A.entry i j * B.entry j k⟩ := by
  rfl
/-- Entry formula for the Einstein product `einsteinProd A B`. -/
@[simp, grind =] theorem einsteinProd_entry {R : Type*} [Semiring R]
    (A : EinsteinTensor I J R) (B : EinsteinTensor J K R)
    (i : (m : Fin M) → Fin (I m)) (k : (l : Fin L) → Fin (K l)) :
    (einsteinProd A B).entry i k = ∑ j : (n : Fin N) → Fin (J n), A.entry i j * B.entry j k := by
  rfl
/-- Right annihilation of `einsteinProd` by the zero tensor. -/
@[simp, grind =] theorem einsteinProd_zero {R : Type*} [Semiring R] (A : EinsteinTensor I J R) :
    einsteinProd A (0 : EinsteinTensor J K R) = 0 := by ext i k; simp
/-- Left annihilation of `einsteinProd` by the zero tensor. -/
@[simp, grind =] theorem zero_einsteinProd {R : Type*} [Semiring R] (B : EinsteinTensor J K R) :
    einsteinProd (0 : EinsteinTensor I J R) B = 0 := by ext i k; simp
/-- Left distributivity of `einsteinProd` over tensor addition. -/
theorem einsteinProd_add {R : Type*} [Semiring R]
    (A : EinsteinTensor I J R) (B₁ B₂ : EinsteinTensor J K R) :
    einsteinProd A (B₁ + B₂) = einsteinProd A B₁ + einsteinProd A B₂ := by
  ext i k; simp [mul_add, Finset.sum_add_distrib]
/-- Right distributivity of `einsteinProd` over tensor addition. -/
theorem add_einsteinProd {R : Type*} [Semiring R]
    (A₁ A₂ : EinsteinTensor I J R) (B : EinsteinTensor J K R) :
    einsteinProd (A₁ + A₂) B = einsteinProd A₁ B + einsteinProd A₂ B := by
  ext i k; simp [add_mul, Finset.sum_add_distrib]
/-- Left distributivity of `einsteinProd` over finite sums. -/
theorem einsteinProd_sum {α R : Type*} [Semiring R] (A : EinsteinTensor I J R) (s : Finset α)
    (f : α → EinsteinTensor J K R) :
    einsteinProd A (∑ a ∈ s, f a) = ∑ a ∈ s, einsteinProd A (f a) := by
  ext i k; simp only [einsteinProd_entry, sum_entry, Finset.mul_sum]; exact Finset.sum_comm
/-- Right distributivity of `einsteinProd` over finite sums. -/
theorem sum_einsteinProd {α R : Type*} [Semiring R] (s : Finset α) (f : α → EinsteinTensor I J R)
    (B : EinsteinTensor J K R) :
    einsteinProd (∑ a ∈ s, f a) B = ∑ a ∈ s, einsteinProd (f a) B := by
  ext i k; simp only [einsteinProd_entry, sum_entry, Finset.sum_mul]; exact Finset.sum_comm
/-- Left negation law for `einsteinProd`. -/
@[simp, grind =] theorem neg_einsteinProd {R : Type*} [Ring R]
    (A : EinsteinTensor I J R) (B : EinsteinTensor J K R) :
    einsteinProd (-A) B = -einsteinProd A B := by ext i k; simp
/-- Right negation law for `einsteinProd`. -/
@[simp, grind =] theorem einsteinProd_neg {R : Type*} [Ring R]
    (A : EinsteinTensor I J R) (B : EinsteinTensor J K R) :
    einsteinProd A (-B) = -einsteinProd A B := by ext i k; simp
/-- Left distributivity of `einsteinProd` over tensor subtraction. -/
theorem einsteinProd_sub {R : Type*} [Ring R]
    (A : EinsteinTensor I J R) (B₁ B₂ : EinsteinTensor J K R) :
    einsteinProd A (B₁ - B₂) = einsteinProd A B₁ - einsteinProd A B₂ := by
  rw [sub_eq_add_neg, einsteinProd_add, einsteinProd_neg, ← sub_eq_add_neg]
/-- Right distributivity of `einsteinProd` over tensor subtraction. -/
theorem sub_einsteinProd {R : Type*} [Ring R]
    (A₁ A₂ : EinsteinTensor I J R) (B : EinsteinTensor J K R) :
    einsteinProd (A₁ - A₂) B = einsteinProd A₁ B - einsteinProd A₂ B := by
  rw [sub_eq_add_neg, add_einsteinProd, neg_einsteinProd, ← sub_eq_add_neg]
/-- Left scalar linearity of `einsteinProd` over a semiring `R`. -/
theorem smul_einsteinProd {S R : Type*} [Semiring S] [Semiring R] [Module S R]
    [IsScalarTower S R R] (c : S) (A : EinsteinTensor I J R) (B : EinsteinTensor J K R) :
    einsteinProd (c • A) B = c • einsteinProd A B := by
  ext i k; simp only [einsteinProd_entry, smul_entry, smul_mul_assoc, Finset.smul_sum]
/-- Right scalar linearity of `einsteinProd` when scalar multiplication commutes with left
multiplication (in particular over any `[CommSemiring R]`). -/
theorem einsteinProd_smul {S R : Type*} [Semiring S] [Semiring R] [Module S R]
    [SMulCommClass S R R] (c : S) (A : EinsteinTensor I J R) (B : EinsteinTensor J K R) :
    einsteinProd A (c • B) = c • einsteinProd A B := by
  ext i k; simp only [einsteinProd_entry, smul_entry, mul_smul_comm, Finset.smul_sum]
/-- Associativity of the Einstein product over any semiring `R`. -/
theorem einsteinProd_assoc {R : Type*} [Semiring R]
    (A : EinsteinTensor I J R) (B : EinsteinTensor J K R) (C : EinsteinTensor K Q R) :
    einsteinProd (einsteinProd A B) C = einsteinProd A (einsteinProd B C) := by
  ext i q; simp only [einsteinProd_entry, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Canonical `R`-linear equivalence identifying `(1, 1)`-mode tensors with `m × n` matrices. -/
def matrixOneModeEquiv {m n : ℕ} (R : Type*) [Semiring R] :
    EinsteinTensor (fun _ : Fin 1 ↦ m) (fun _ : Fin 1 ↦ n) R ≃ₗ[R] Matrix (Fin m) (Fin n) R where
  toFun A := Matrix.of fun i j ↦ A.entry (fun _ ↦ i) (fun _ ↦ j)
  invFun M := ⟨fun i j ↦ M (i 0) (j 0)⟩
  left_inv A := by
    ext i j
    have hi : (fun _ : Fin 1 ↦ i 0) = i := funext fun k ↦ congrArg i (Subsingleton.elim 0 k)
    have hj : (fun _ : Fin 1 ↦ j 0) = j := funext fun k ↦ congrArg j (Subsingleton.elim 0 k)
    simp [hi, hj]
  right_inv M := by ext i j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Evaluation of `matrixOneModeEquiv` at matrix indices `(i, j)`. -/
@[simp, grind =] theorem matrixOneModeEquiv_apply {m n : ℕ} {R : Type*} [Semiring R]
    (A : EinsteinTensor (fun _ : Fin 1 ↦ m) (fun _ : Fin 1 ↦ n) R) (i : Fin m) (j : Fin n) :
    matrixOneModeEquiv R A i j = A.entry (fun _ ↦ i) (fun _ ↦ j) := by rfl
/-- Evaluation of `(matrixOneModeEquiv R).symm` at one-mode multi-indices. -/
@[simp, grind =] theorem matrixOneModeEquiv_symm_entry {m n : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin m) (Fin n) R) (i : Fin 1 → Fin m) (j : Fin 1 → Fin n) :
    ((matrixOneModeEquiv R).symm M).entry i j = M (i 0) (j 0) := by rfl
/-- When `L = M = N = 1`, the Einstein product reduces directly to standard matrix
multiplication. -/
theorem matrixOneModeEquiv_einsteinProd {m n l : ℕ} {R : Type*} [Semiring R]
    (A : EinsteinTensor (fun _ : Fin 1 ↦ m) (fun _ : Fin 1 ↦ n) R)
    (B : EinsteinTensor (fun _ : Fin 1 ↦ n) (fun _ : Fin 1 ↦ l) R) :
    matrixOneModeEquiv R (einsteinProd A B) =
      matrixOneModeEquiv R A * matrixOneModeEquiv R B := by
  ext i k; simp only [matrixOneModeEquiv_apply, einsteinProd_entry, Matrix.mul_apply]
  exact ((Equiv.funUnique (Fin 1) (Fin n)).symm.sum_comp
    (fun j : Fin 1 → Fin n ↦ A.entry (fun _ ↦ i) j * B.entry j (fun _ ↦ k))).symm

/-- The identity tensor `ℐ ∈ R^{I₁ × ⋯ × I_N × I₁ × ⋯ × I_N}` with ordered product-of-Kronecker-
deltas entries `∏_{k=1}^N δ_{i_k, j_k}`. -/
def identityTensor (I : Fin N → ℕ) (R : Type*) [Semiring R] : EinsteinTensor I I R :=
  ⟨fun i j ↦ (List.ofFn fun k : Fin N ↦ if i k = j k then (1 : R) else 0).prod⟩
/-- Definitional expansion of `identityTensor`. -/
theorem identityTensor_def (I : Fin N → ℕ) (R : Type*) [Semiring R] :
    identityTensor I R =
      ⟨fun i j ↦ (List.ofFn fun k : Fin N ↦ if i k = j k then (1 : R) else 0).prod⟩ := by rfl
/-- Product-of-Kronecker-deltas `Finset.prod` entry formula for `identityTensor` over any
commutative semiring. -/
theorem identityTensor_entry (I : Fin N → ℕ) (R : Type*) [CommSemiring R]
    (i j : (k : Fin N) → Fin (I k)) :
    (identityTensor I R).entry i j = ∏ k : Fin N, if i k = j k then 1 else 0 := by
  change (List.ofFn fun k : Fin N ↦ if i k = j k then (1 : R) else 0).prod = _
  exact Fin.prod_ofFn (fun k : Fin N ↦ if i k = j k then (1 : R) else 0)
/-- Single-indicator characterization of `identityTensor` entries over any semiring: `1` on the
multi-index diagonal `i = j` and `0` off the diagonal. -/
theorem identityTensor_entry_eq_ite (I : Fin N → ℕ) (R : Type*) [Semiring R]
    (i j : (k : Fin N) → Fin (I k)) :
    (identityTensor I R).entry i j = if i = j then 1 else 0 := by
  change (List.ofFn fun k : Fin N ↦ if i k = j k then (1 : R) else 0).prod = _
  split_ifs with h
  · subst h; refine List.prod_eq_one fun x hx ↦ ?_
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx; simp
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    exact List.prod_eq_zero (List.mem_ofFn.mpr ⟨k, by simp [hk]⟩)
/-- Diagonal entries of `identityTensor` equal `1`. -/
@[simp, grind =] theorem identityTensor_entry_self (I : Fin N → ℕ) (R : Type*) [Semiring R]
    (i : (k : Fin N) → Fin (I k)) : (identityTensor I R).entry i i = 1 := by
  simp [identityTensor_entry_eq_ite]
/-- Off-diagonal entries of `identityTensor` equal `0`. -/
theorem identityTensor_entry_of_ne {I : Fin N → ℕ} {R : Type*} [Semiring R]
    {i j : (k : Fin N) → Fin (I k)} (h : i ≠ j) : (identityTensor I R).entry i j = 0 := by
  rw [identityTensor_entry_eq_ite]; simp [h]
/-- Right identity law `A ⋆_N ℐ = A` for the Einstein product. -/
@[simp, grind =] theorem einsteinProd_identityTensor {R : Type*} [Semiring R]
    (A : EinsteinTensor I J R) : einsteinProd A (identityTensor J R) = A := by
  ext i k; simp [einsteinProd_entry, identityTensor_entry_eq_ite]
/-- Left identity law `ℐ ⋆_M A = A` for the Einstein product. -/
@[simp, grind =] theorem identityTensor_einsteinProd {R : Type*} [Semiring R]
    (A : EinsteinTensor I J R) : einsteinProd (identityTensor I R) A = A := by
  ext i k; simp [einsteinProd_entry, identityTensor_entry_eq_ite]

/-- Conjugate transpose `Aᴴ` of a tensor `A : EinsteinTensor I J R`, swapping the `M` row modes
and `N` column modes while applying `star` entrywise. -/
def conjTranspose {R : Type*} [Star R] (A : EinsteinTensor I J R) : EinsteinTensor J I R :=
  ⟨fun j i ↦ star (A.entry i j)⟩
/-- Definitional expansion of `conjTranspose`. -/
theorem conjTranspose_def {R : Type*} [Star R] (A : EinsteinTensor I J R) :
    conjTranspose A = ⟨fun j i ↦ star (A.entry i j)⟩ := by rfl
/-- Entry of `conjTranspose A` at `(j, i)` is `star (A.entry i j)`. -/
@[simp, grind =] theorem conjTranspose_entry {R : Type*} [Star R] (A : EinsteinTensor I J R)
    (j : (n : Fin N) → Fin (J n)) (i : (m : Fin M) → Fin (I m)) :
    (conjTranspose A).entry j i = star (A.entry i j) := by rfl
/-- Involution `(Aᴴ)ᴴ = A` of `conjTranspose`. -/
@[simp, grind =] theorem conjTranspose_conjTranspose {R : Type*} [InvolutiveStar R]
    (A : EinsteinTensor I J R) : conjTranspose (conjTranspose A) = A := by ext i j; simp
/-- Injectivity of `conjTranspose` over a scalar type with involutive `star`. -/
theorem conjTranspose_injective {R : Type*} [InvolutiveStar R] :
    Function.Injective (conjTranspose (I := I) (J := J) (R := R)) :=
  Function.LeftInverse.injective conjTranspose_conjTranspose
/-- Conjugate transpose of the zero tensor is the zero tensor. -/
@[simp, grind =] theorem conjTranspose_zero {R : Type*} [AddMonoid R] [StarAddMonoid R] :
    conjTranspose (0 : EinsteinTensor I J R) = 0 := by ext j i; simp
/-- `conjTranspose A = 0` if and only if `A = 0`. -/
@[simp, grind =] theorem conjTranspose_eq_zero {R : Type*} [AddMonoid R] [StarAddMonoid R]
    {A : EinsteinTensor I J R} : conjTranspose A = 0 ↔ A = 0 :=
  ⟨fun h ↦ conjTranspose_injective (h.trans conjTranspose_zero.symm),
   fun h ↦ h ▸ conjTranspose_zero⟩
/-- `conjTranspose` distributes over tensor addition. -/
@[simp, grind =] theorem conjTranspose_add {R : Type*} [AddMonoid R] [StarAddMonoid R]
    (A B : EinsteinTensor I J R) :
    conjTranspose (A + B) = conjTranspose A + conjTranspose B := by ext j i; simp
/-- `conjTranspose` commutes with finite sums. -/
theorem conjTranspose_sum {α R : Type*} [AddCommMonoid R] [StarAddMonoid R] (s : Finset α)
    (f : α → EinsteinTensor I J R) :
    conjTranspose (∑ a ∈ s, f a) = ∑ a ∈ s, conjTranspose (f a) := by ext j i; simp [star_sum]
/-- `conjTranspose` commutes with tensor negation. -/
@[simp, grind =] theorem conjTranspose_neg {R : Type*} [AddGroup R] [StarAddMonoid R]
    (A : EinsteinTensor I J R) : conjTranspose (-A) = -conjTranspose A := by ext j i; simp
/-- `conjTranspose` distributes over tensor subtraction. -/
@[simp, grind =] theorem conjTranspose_sub {R : Type*} [AddGroup R] [StarAddMonoid R]
    (A B : EinsteinTensor I J R) :
    conjTranspose (A - B) = conjTranspose A - conjTranspose B := by ext j i; simp
/-- Conjugate linearity `conjTranspose (c • A) = star c • conjTranspose A` of `conjTranspose`. -/
@[simp, grind =] theorem conjTranspose_smul {S R : Type*} [Star S] [Star R] [SMul S R]
    [StarModule S R] (c : S) (A : EinsteinTensor I J R) :
    conjTranspose (c • A) = star c • conjTranspose A := by ext j i; simp
/-- The identity tensor is invariant under `conjTranspose`. -/
@[simp, grind =] theorem conjTranspose_identityTensor (I : Fin N → ℕ) (R : Type*)
    [Semiring R] [StarRing R] :
    conjTranspose (identityTensor I R) = identityTensor I R := by
  ext j i; rw [conjTranspose_entry, identityTensor_entry_eq_ite, identityTensor_entry_eq_ite]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']
/-- Antihomomorphism law `(A ⋆_N B)ᴴ = Bᴴ ⋆_N Aᴴ` for `conjTranspose` over `einsteinProd`. -/
@[simp, grind =] theorem conjTranspose_einsteinProd {R : Type*} [Semiring R] [StarRing R]
    (A : EinsteinTensor I J R) (B : EinsteinTensor J K R) :
    conjTranspose (einsteinProd A B) = einsteinProd (conjTranspose B) (conjTranspose A) := by
  ext k i; simp [einsteinProd_entry, star_sum, star_mul]

/-- A square tensor `A : EinsteinTensor I I R` is *Hermitian* if `conjTranspose A = A`. -/
def IsHermitianTensor {R : Type*} [Star R] (A : EinsteinTensor I I R) : Prop :=
  conjTranspose A = A
/-- Definitional expansion of `IsHermitianTensor`. -/
theorem isHermitianTensor_def {R : Type*} [Star R] (A : EinsteinTensor I I R) :
    IsHermitianTensor A ↔ conjTranspose A = A := by exact Iff.rfl
/-- Characterization of `IsHermitianTensor A` as `conjTranspose A = A`. -/
@[simp, grind =] theorem isHermitianTensor_iff {R : Type*} [Star R] {A : EinsteinTensor I I R} :
    IsHermitianTensor A ↔ conjTranspose A = A := by exact Iff.rfl
/-- Extracts the equality `conjTranspose A = A` from `IsHermitianTensor A`. -/
theorem IsHermitianTensor.eq {R : Type*} [Star R] {A : EinsteinTensor I I R}
    (h : IsHermitianTensor A) : conjTranspose A = A := h
/-- The zero square tensor is Hermitian. -/
theorem isHermitianTensor_zero {R : Type*} [AddMonoid R] [StarAddMonoid R] :
    IsHermitianTensor (0 : EinsteinTensor I I R) := by simp
/-- The identity tensor is Hermitian over any star-semiring. -/
theorem isHermitianTensor_identityTensor (I : Fin M → ℕ) (R : Type*) [Semiring R] [StarRing R] :
    IsHermitianTensor (identityTensor I R) := by simp
/-- Sum of two Hermitian tensors is Hermitian. -/
theorem IsHermitianTensor.add {R : Type*} [AddMonoid R] [StarAddMonoid R]
    {A B : EinsteinTensor I I R} (hA : IsHermitianTensor A) (hB : IsHermitianTensor B) :
    IsHermitianTensor (A + B) := by rw [isHermitianTensor_iff, conjTranspose_add, hA.eq, hB.eq]
/-- Negation of a Hermitian tensor is Hermitian. -/
theorem IsHermitianTensor.neg {R : Type*} [AddGroup R] [StarAddMonoid R]
    {A : EinsteinTensor I I R} (hA : IsHermitianTensor A) :
    IsHermitianTensor (-A) := by rw [isHermitianTensor_iff, conjTranspose_neg, hA.eq]
/-- Difference of two Hermitian tensors is Hermitian. -/
theorem IsHermitianTensor.sub {R : Type*} [AddGroup R] [StarAddMonoid R]
    {A B : EinsteinTensor I I R} (hA : IsHermitianTensor A) (hB : IsHermitianTensor B) :
    IsHermitianTensor (A - B) := by rw [isHermitianTensor_iff, conjTranspose_sub, hA.eq, hB.eq]
/-- For any rectangular tensor `A`, the Gram product `A ⋆_N Aᴴ` is Hermitian. -/
theorem isHermitianTensor_einsteinProd_conjTranspose_self {R : Type*} [Semiring R] [StarRing R]
    (A : EinsteinTensor I J R) : IsHermitianTensor (einsteinProd A (conjTranspose A)) := by simp
/-- For any rectangular tensor `A`, the Gram product `Aᴴ ⋆_M A` is Hermitian. -/
theorem isHermitianTensor_conjTranspose_einsteinProd_self {R : Type*} [Semiring R] [StarRing R]
    (A : EinsteinTensor I J R) : IsHermitianTensor (einsteinProd (conjTranspose A) A) := by simp

end EinsteinProduct

/-! ### 3. Mixed-radix index bijection, unfolding isomorphism, and unfolding rank -/

section Unfolding

variable {M N L : ℕ} {I : Fin M → ℕ} {J : Fin N → ℕ} {K : Fin L → ℕ}

/-- Reverse-colexicographic (column-major, mode `0` varying fastest) mixed-radix bijection `ϕ`
mapping multi-indices `((m : Fin M) → Fin (I m))` onto `Fin (∏ m, I m)`. -/
def unfoldIndex (I : Fin M → ℕ) : ((m : Fin M) → Fin (I m)) ≃ Fin (∏ m, I m) :=
  Matrix.colMajorEquiv I
/-- Definitional equality between `unfoldIndex` and `Matrix.colMajorEquiv`. -/
theorem unfoldIndex_def (I : Fin M → ℕ) : unfoldIndex I = Matrix.colMajorEquiv I := by rfl
/-- Zero-based mixed-radix expansion of `(unfoldIndex I i : ℕ)`. -/
theorem val_unfoldIndex (I : Fin M → ℕ) (i : (m : Fin M) → Fin (I m)) :
    (unfoldIndex I i : ℕ) =
      ∑ m : Fin M, (i m : ℕ) * ∏ u : Fin m, I (Fin.castLE m.is_lt.le u) := by
  rw [unfoldIndex_def, Matrix.val_colMajorEquiv]
/-- One-based shifted mixed-radix expansion of `(unfoldIndex I i : ℕ) + 1` when `0 < M`, isolating
the leading mode `0` coordinate `(i ⟨0, hM⟩ : ℕ) + 1`. -/
theorem val_unfoldIndex_add_one (I : Fin M → ℕ) (hM : 0 < M) (i : (m : Fin M) → Fin (I m)) :
    (unfoldIndex I i : ℕ) + 1 =
      ((i ⟨0, hM⟩ : ℕ) + 1) +
        ∑ m ∈ Finset.univ.erase ⟨0, hM⟩,
          (i m : ℕ) * ∏ u : Fin m, I (Fin.castLE m.is_lt.le u) := by
  rw [val_unfoldIndex, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hM⟩ : Fin M))]
  have h0 : (∏ u : Fin (⟨0, hM⟩ : Fin M), I (Fin.castLE (⟨0, hM⟩ : Fin M).is_lt.le u)) = 1 := by
    have : IsEmpty (Fin (⟨0, hM⟩ : Fin M)) := ⟨fun u ↦ Nat.not_lt_zero u.1 u.2⟩
    exact Fintype.prod_empty _
  rw [h0, mul_one]; omega

/-- Tensor unfolding map `φ` reorganizing `A : EinsteinTensor I J R` into a matrix of size
`(∏ m, I m) × (∏ n, J n)` via `unfoldIndex`. -/
def unfold {R : Type*} (A : EinsteinTensor I J R) : Matrix (Fin (∏ m, I m)) (Fin (∏ n, J n)) R :=
  Matrix.of fun r c ↦ A.entry ((unfoldIndex I).symm r) ((unfoldIndex J).symm c)
/-- Inverse folding map reconstructing `EinsteinTensor I J R` from a `(∏ m, I m) × (∏ n, J n)`
matrix via `unfoldIndex`. -/
def fold {R : Type*} (A : Matrix (Fin (∏ m, I m)) (Fin (∏ n, J n)) R) : EinsteinTensor I J R :=
  ⟨fun i j ↦ A (unfoldIndex I i) (unfoldIndex J j)⟩
/-- Definitional expansion of `unfold`. -/
theorem unfold_def {R : Type*} (A : EinsteinTensor I J R) :
    unfold A = Matrix.of fun r c ↦ A.entry ((unfoldIndex I).symm r) ((unfoldIndex J).symm c) := by
  rfl
/-- Definitional expansion of `fold`. -/
theorem fold_def {R : Type*} (A : Matrix (Fin (∏ m, I m)) (Fin (∏ n, J n)) R) :
    fold A = ⟨fun i j ↦ A (unfoldIndex I i) (unfoldIndex J j)⟩ := by rfl
/-- Matrix entry of `unfold A` at `(r, c)`. -/
@[simp, grind =] theorem unfold_apply {R : Type*} (A : EinsteinTensor I J R)
    (r : Fin (∏ m, I m)) (c : Fin (∏ n, J n)) :
    unfold A r c = A.entry ((unfoldIndex I).symm r) ((unfoldIndex J).symm c) := by rfl
/-- Evaluating `unfold A` at `(unfoldIndex I i, unfoldIndex J j)` recovers `A.entry i j`. -/
@[grind =] theorem unfold_unfoldIndex {R : Type*} (A : EinsteinTensor I J R)
    (i : (m : Fin M) → Fin (I m)) (j : (n : Fin N) → Fin (J n)) :
    unfold A (unfoldIndex I i) (unfoldIndex J j) = A.entry i j := by simp
/-- Tensor entry of `fold A` at `(i, j)`. -/
@[simp, grind =] theorem fold_entry {R : Type*} (A : Matrix (Fin (∏ m, I m)) (Fin (∏ n, J n)) R)
    (i : (m : Fin M) → Fin (I m)) (j : (n : Fin N) → Fin (J n)) :
    (fold A).entry i j = A (unfoldIndex I i) (unfoldIndex J j) := by rfl
/-- `fold` is a left inverse to `unfold`. -/
@[simp, grind =] theorem fold_unfold {R : Type*} (A : EinsteinTensor I J R) :
    fold (unfold A) = A := by ext i j; simp
/-- `fold` is a right inverse to `unfold`. -/
@[simp, grind =] theorem unfold_fold {R : Type*} (A : Matrix (Fin (∏ m, I m)) (Fin (∏ n, J n)) R) :
    unfold (fold A) = A := by ext r c; simp
/-- Injectivity of the tensor unfolding map `unfold`. -/
theorem unfold_injective {R : Type*} : Function.Injective (unfold (I := I) (J := J) (R := R)) :=
  Function.LeftInverse.injective fold_unfold
/-- Injectivity of the matrix folding map `fold`. -/
theorem fold_injective {R : Type*} : Function.Injective (fold (I := I) (J := J) (R := R)) :=
  Function.LeftInverse.injective unfold_fold
/-- Two tensors are equal if and only if their unfolded matrices are equal. -/
theorem unfold_eq_iff {R : Type*} {A B : EinsteinTensor I J R} :
    unfold A = unfold B ↔ A = B := unfold_injective.eq_iff
/-- Two matrices are equal if and only if their folded tensors are equal. -/
theorem fold_eq_iff {R : Type*} {A B : Matrix (Fin (∏ m, I m)) (Fin (∏ n, J n)) R} :
    fold A = fold B ↔ A = B := fold_injective.eq_iff
/-- `unfold` maps the zero tensor to the zero matrix. -/
@[simp, grind =] theorem unfold_zero {R : Type*} [Zero R] :
    unfold (0 : EinsteinTensor I J R) = 0 := by ext r c; simp
/-- `fold` maps the zero matrix to the zero tensor. -/
@[simp, grind =] theorem fold_zero {R : Type*} [Zero R] :
    fold (0 : Matrix (Fin (∏ m, I m)) (Fin (∏ n, J n)) R) = 0 := by ext i j; simp
/-- `unfold A = 0` if and only if `A = 0`. -/
@[simp, grind =] theorem unfold_eq_zero {R : Type*} [Zero R] {A : EinsteinTensor I J R} :
    unfold A = 0 ↔ A = 0 := by rw [← unfold_zero, unfold_eq_iff]
/-- `fold A = 0` if and only if `A = 0`. -/
@[simp, grind =] theorem fold_eq_zero {R : Type*} [Zero R]
    {A : Matrix (Fin (∏ m, I m)) (Fin (∏ n, J n)) R} :
    fold A = 0 ↔ A = 0 := by rw [← fold_zero, fold_eq_iff]
/-- `unfold` preserves addition. -/
@[simp, grind =] theorem unfold_add {R : Type*} [Add R] (A B : EinsteinTensor I J R) :
    unfold (A + B) = unfold A + unfold B := by ext r c; simp
/-- `fold` preserves addition. -/
@[simp, grind =] theorem fold_add {R : Type*} [Add R]
    (A B : Matrix (Fin (∏ m, I m)) (Fin (∏ n, J n)) R) :
    fold (A + B) = fold A + fold B := by ext i j; simp
/-- `unfold` preserves negation. -/
@[simp, grind =] theorem unfold_neg {R : Type*} [Neg R] (A : EinsteinTensor I J R) :
    unfold (-A) = -unfold A := by ext r c; simp
/-- `fold` preserves negation. -/
@[simp, grind =] theorem fold_neg {R : Type*} [Neg R]
    (A : Matrix (Fin (∏ m, I m)) (Fin (∏ n, J n)) R) :
    fold (-A) = -fold A := by ext i j; simp
/-- `unfold` preserves subtraction. -/
@[simp, grind =] theorem unfold_sub {R : Type*} [Sub R] (A B : EinsteinTensor I J R) :
    unfold (A - B) = unfold A - unfold B := by ext r c; simp
/-- `fold` preserves subtraction. -/
@[simp, grind =] theorem fold_sub {R : Type*} [Sub R]
    (A B : Matrix (Fin (∏ m, I m)) (Fin (∏ n, J n)) R) :
    fold (A - B) = fold A - fold B := by ext i j; simp
/-- `unfold` commutes with scalar multiplication. -/
@[simp, grind =] theorem unfold_smul {S R : Type*} [SMul S R] (c : S) (A : EinsteinTensor I J R) :
    unfold (c • A) = c • unfold A := by ext r c'; simp
/-- `fold` commutes with scalar multiplication. -/
@[simp, grind =] theorem fold_smul {S R : Type*} [SMul S R] (c : S)
    (A : Matrix (Fin (∏ m, I m)) (Fin (∏ n, J n)) R) :
    fold (c • A) = c • fold A := by ext i j; simp

/-- Bundled `R`-linear equivalence between `EinsteinTensor I J R` and unfolded matrices
`Matrix (Fin (∏ m, I m)) (Fin (∏ n, J n)) R`. -/
def unfoldLinearEquiv (I : Fin M → ℕ) (J : Fin N → ℕ) (R : Type*) [Semiring R] :
    EinsteinTensor I J R ≃ₗ[R] Matrix (Fin (∏ m, I m)) (Fin (∏ n, J n)) R where
  toFun := unfold
  invFun := fold
  left_inv := fold_unfold
  right_inv := unfold_fold
  map_add' := unfold_add
  map_smul' := unfold_smul
/-- Definitional expansion of `unfoldLinearEquiv`. -/
theorem unfoldLinearEquiv_def (I : Fin M → ℕ) (J : Fin N → ℕ) (R : Type*) [Semiring R] :
    unfoldLinearEquiv I J R =
      { toFun := unfold, invFun := fold, left_inv := fold_unfold, right_inv := unfold_fold
        map_add' := unfold_add, map_smul' := unfold_smul } := by rfl
/-- Applying `unfoldLinearEquiv` computes `unfold`. -/
@[simp, grind =] theorem unfoldLinearEquiv_apply (I : Fin M → ℕ) (J : Fin N → ℕ) (R : Type*)
    [Semiring R] (A : EinsteinTensor I J R) :
    unfoldLinearEquiv I J R A = unfold A := by rfl
/-- Applying `(unfoldLinearEquiv I J R).symm` computes `fold`. -/
@[simp, grind =] theorem unfoldLinearEquiv_symm_apply (I : Fin M → ℕ) (J : Fin N → ℕ) (R : Type*)
    [Semiring R] (A : Matrix (Fin (∏ m, I m)) (Fin (∏ n, J n)) R) :
    (unfoldLinearEquiv I J R).symm A = fold A := by rfl
/-- `unfold` commutes with finite sums. -/
theorem unfold_sum {α R : Type*} [AddCommMonoid R] (s : Finset α)
    (f : α → EinsteinTensor I J R) :
    unfold (∑ a ∈ s, f a) = ∑ a ∈ s, unfold (f a) := by ext r c; simp [Matrix.sum_apply]
/-- `unfold` carries `identityTensor I R` to the identity matrix `1`. -/
@[simp, grind =] theorem unfold_identityTensor (I : Fin N → ℕ) (R : Type*) [Semiring R] :
    unfold (identityTensor I R) = 1 := by
  ext r c; rw [unfold_apply, identityTensor_entry_eq_ite, Matrix.one_apply]
  simp only [(unfoldIndex I).symm.injective.eq_iff]
/-- `fold` carries the identity matrix `1` to `identityTensor I R`. -/
@[simp, grind =] theorem fold_one {R : Type*} [Semiring R] :
    fold (1 : Matrix (Fin (∏ k, I k)) (Fin (∏ k, I k)) R) = identityTensor I R := by
  apply unfold_injective; rw [unfold_fold, unfold_identityTensor]
/-- `unfold` intertwines the Einstein product `einsteinProd` with matrix multiplication. -/
@[simp, grind =] theorem unfold_einsteinProd {R : Type*} [Semiring R]
    (A : EinsteinTensor I J R) (B : EinsteinTensor J K R) :
    unfold (einsteinProd A B) = unfold A * unfold B := by
  ext r c; simp only [unfold_apply, einsteinProd_entry, Matrix.mul_apply]
  exact ((unfoldIndex J).symm.sum_comp
    (fun j ↦ A.entry ((unfoldIndex I).symm r) j * B.entry j ((unfoldIndex K).symm c))).symm
/-- `fold` intertwines matrix multiplication with the Einstein product `einsteinProd`. -/
@[simp, grind =] theorem fold_mul {R : Type*} [Semiring R]
    (A : Matrix (Fin (∏ m, I m)) (Fin (∏ n, J n)) R)
    (B : Matrix (Fin (∏ n, J n)) (Fin (∏ l, K l)) R) :
    fold (A * B) = einsteinProd (fold A) (fold B) := by
  apply unfold_injective; rw [unfold_fold, unfold_einsteinProd, unfold_fold, unfold_fold]
/-- `unfold` intertwines tensor `conjTranspose` with matrix `conjTranspose`. -/
@[simp, grind =] theorem unfold_conjTranspose {R : Type*} [Star R] (A : EinsteinTensor I J R) :
    unfold (conjTranspose A) = (unfold A)ᴴ := by ext c r; simp
/-- `fold` intertwines matrix `conjTranspose` with tensor `conjTranspose`. -/
@[simp, grind =] theorem fold_conjTranspose {R : Type*} [Star R]
    (A : Matrix (Fin (∏ m, I m)) (Fin (∏ n, J n)) R) :
    fold Aᴴ = conjTranspose (fold A) := by ext j i; simp
/-- `A` is a Hermitian tensor if and only if `unfold A` is a Hermitian matrix. -/
theorem isHermitianTensor_iff_isHermitian_unfold {R : Type*} [Star R] {A : EinsteinTensor I I R} :
    IsHermitianTensor A ↔ (unfold A).IsHermitian := by
  rw [isHermitianTensor_def, Matrix.IsHermitian, ← unfold_conjTranspose, unfold_eq_iff]

/-- The unfolding rank of a tensor `A : EinsteinTensor I J R`, defined as `(unfold A).rank`. -/
noncomputable def unfoldingRank {R : Type*} [CommRing R] (A : EinsteinTensor I J R) : ℕ :=
  (unfold A).rank
/-- Definitional expansion of `unfoldingRank`. -/
theorem unfoldingRank_def {R : Type*} [CommRing R] (A : EinsteinTensor I J R) :
    unfoldingRank A = (unfold A).rank := by rfl
/-- A tensor `A : EinsteinTensor I J R` has *full row rank* if `unfoldingRank A = ∏ m, I m`. -/
def HasFullRowRank {R : Type*} [CommRing R] (A : EinsteinTensor I J R) : Prop :=
  unfoldingRank A = ∏ m, I m
/-- Definitional expansion of `HasFullRowRank`. -/
theorem hasFullRowRank_def {R : Type*} [CommRing R] (A : EinsteinTensor I J R) :
    HasFullRowRank A ↔ unfoldingRank A = ∏ m, I m := by exact Iff.rfl
/-- Characterization of `HasFullRowRank A` as `unfoldingRank A = ∏ m, I m`. -/
@[simp, grind =] theorem hasFullRowRank_iff {R : Type*} [CommRing R] {A : EinsteinTensor I J R} :
    HasFullRowRank A ↔ unfoldingRank A = ∏ m, I m := by exact Iff.rfl
/-- A tensor `A : EinsteinTensor I J R` has *full column rank* if `unfoldingRank A = ∏ n, J n`. -/
def HasFullColRank {R : Type*} [CommRing R] (A : EinsteinTensor I J R) : Prop :=
  unfoldingRank A = ∏ n, J n
/-- Definitional expansion of `HasFullColRank`. -/
theorem hasFullColRank_def {R : Type*} [CommRing R] (A : EinsteinTensor I J R) :
    HasFullColRank A ↔ unfoldingRank A = ∏ n, J n := by exact Iff.rfl
/-- Characterization of `HasFullColRank A` as `unfoldingRank A = ∏ n, J n`. -/
@[simp, grind =] theorem hasFullColRank_iff {R : Type*} [CommRing R] {A : EinsteinTensor I J R} :
    HasFullColRank A ↔ unfoldingRank A = ∏ n, J n := by exact Iff.rfl
/-- Over a nontrivial commutative ring, the unfolding rank of the zero tensor is `0`. -/
@[simp, grind =] theorem unfoldingRank_zero {R : Type*} [CommRing R] [Nontrivial R] :
    unfoldingRank (0 : EinsteinTensor I J R) = 0 := by
  rw [unfoldingRank_def, unfold_zero, Matrix.rank_zero]
/-- Over a nontrivial commutative ring, the unfolding rank of `identityTensor I R` is `∏ m, I m`. -/
@[simp, grind =] theorem unfoldingRank_identityTensor (I : Fin M → ℕ) (R : Type*)
    [CommRing R] [Nontrivial R] :
    unfoldingRank (identityTensor I R) = ∏ m, I m := by simp [unfoldingRank_def]
/-- Over `RCLike` scalars, `conjTranspose` preserves `unfoldingRank`. -/
@[simp, grind =] theorem unfoldingRank_conjTranspose {𝕜 : Type*} [RCLike 𝕜]
    (A : EinsteinTensor I J 𝕜) :
    unfoldingRank (conjTranspose A) = unfoldingRank A := by
  let _ : PartialOrder 𝕜 := RCLike.toPartialOrder
  let _ : StarOrderedRing 𝕜 := RCLike.toStarOrderedRing
  rw [unfoldingRank_def, unfold_conjTranspose, Matrix.rank_conjTranspose, ← unfoldingRank_def]

end Unfolding

/-! ### 4. Tensor inverse and full-rank invertibility characterization -/

section TensorInverse

variable {M : ℕ} {I : Fin M → ℕ}

/-- `X` is a two-sided Einstein inverse of a square tensor `A : EinsteinTensor I I R` if
`A ⋆_M X = ℐ` and `X ⋆_M A = ℐ`. -/
def IsTensorInverse {R : Type*} [Semiring R] (A X : EinsteinTensor I I R) : Prop :=
  einsteinProd A X = identityTensor I R ∧ einsteinProd X A = identityTensor I R
/-- Definitional expansion of `IsTensorInverse`. -/
theorem isTensorInverse_def {R : Type*} [Semiring R] (A X : EinsteinTensor I I R) :
    IsTensorInverse A X ↔
      einsteinProd A X = identityTensor I R ∧ einsteinProd X A = identityTensor I R := by
  exact Iff.rfl
/-- Characterization of `IsTensorInverse A X` by the two-sided Einstein identity equations. -/
@[simp, grind =] theorem isTensorInverse_iff {R : Type*} [Semiring R]
    {A X : EinsteinTensor I I R} :
    IsTensorInverse A X ↔
      einsteinProd A X = identityTensor I R ∧ einsteinProd X A = identityTensor I R := by
  exact Iff.rfl
/-- Symmetry of the two-sided tensor inverse relation. -/
theorem IsTensorInverse.symm {R : Type*} [Semiring R] {A X : EinsteinTensor I I R}
    (h : IsTensorInverse A X) : IsTensorInverse X A := ⟨h.2, h.1⟩
/-- Uniqueness of the two-sided inverse of a square tensor over any semiring. -/
theorem IsTensorInverse.unique {R : Type*} [Semiring R] {A X Y : EinsteinTensor I I R}
    (hX : IsTensorInverse A X) (hY : IsTensorInverse A Y) : X = Y :=
  calc X = einsteinProd X (identityTensor I R) := (einsteinProd_identityTensor X).symm
    _ = einsteinProd X (einsteinProd A Y) := by rw [hY.1]
    _ = einsteinProd (einsteinProd X A) Y := (einsteinProd_assoc X A Y).symm
    _ = einsteinProd (identityTensor I R) Y := by rw [hX.2]
    _ = Y := identityTensor_einsteinProd Y
/-- `X` is a tensor inverse of `A` if and only if `unfold X` is a two-sided matrix inverse of
`unfold A`. -/
theorem isTensorInverse_iff_unfold {R : Type*} [Semiring R] {A X : EinsteinTensor I I R} :
    IsTensorInverse A X ↔ unfold A * unfold X = 1 ∧ unfold X * unfold A = 1 := by
  rw [isTensorInverse_def, ← unfold_eq_iff (A := einsteinProd A X),
    ← unfold_eq_iff (A := einsteinProd X A), unfold_einsteinProd, unfold_einsteinProd,
    unfold_identityTensor]

/-- A square tensor `A : EinsteinTensor I I R` is invertible if it admits a two-sided Einstein
inverse. -/
def IsInvertibleTensor {R : Type*} [Semiring R] (A : EinsteinTensor I I R) : Prop :=
  ∃ X, IsTensorInverse A X
/-- Definitional expansion of `IsInvertibleTensor`. -/
theorem isInvertibleTensor_def {R : Type*} [Semiring R] (A : EinsteinTensor I I R) :
    IsInvertibleTensor A ↔ ∃ X, IsTensorInverse A X := by exact Iff.rfl
/-- Characterization of `IsInvertibleTensor A` by existence of a two-sided Einstein inverse. -/
@[simp, grind =] theorem isInvertibleTensor_iff {R : Type*} [Semiring R]
    {A : EinsteinTensor I I R} :
    IsInvertibleTensor A ↔
      ∃ X, einsteinProd A X = identityTensor I R ∧ einsteinProd X A = identityTensor I R := by
  exact Iff.rfl
/-- A square tensor `A` is invertible if and only if its unfolded matrix `unfold A` is a unit. -/
theorem isInvertibleTensor_iff_isUnit_unfold {R : Type*} [Semiring R] {A : EinsteinTensor I I R} :
    IsInvertibleTensor A ↔ IsUnit (unfold A) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨X, hX⟩
    obtain ⟨hAX, hXA⟩ := isTensorInverse_iff_unfold.mp hX
    exact ⟨⟨unfold A, unfold X, hAX, hXA⟩, rfl⟩
  · rintro ⟨u, hu⟩
    refine ⟨fold ↑u⁻¹, isTensorInverse_iff_unfold.mpr ?_⟩
    rw [unfold_fold, ← hu]; exact ⟨u.mul_inv, u.inv_mul⟩

/-- Totalized inverse `A⁻¹` of a square tensor `A : EinsteinTensor I I R`, equal to its unique
two-sided Einstein inverse when `A` is invertible and `0` otherwise. -/
noncomputable def tensorInv {R : Type*} [Semiring R]
    (A : EinsteinTensor I I R) : EinsteinTensor I I R := by
  classical
  exact if h : IsInvertibleTensor A then Exists.choose ((isInvertibleTensor_def A).mp h) else 0
/-- Definitional expansion of `tensorInv` via `Classical.propDecidable`. -/
theorem tensorInv_def {R : Type*} [Semiring R] (A : EinsteinTensor I I R) :
    tensorInv A = @dite _ (IsInvertibleTensor A) (Classical.propDecidable _)
      (fun h ↦ Exists.choose ((isInvertibleTensor_def A).mp h)) (fun _ ↦ 0) := by rfl
/-- When `A` is invertible, `tensorInv A` is a two-sided Einstein inverse of `A`. -/
theorem IsInvertibleTensor.isTensorInverse_tensorInv {R : Type*} [Semiring R]
    {A : EinsteinTensor I I R} (h : IsInvertibleTensor A) :
    IsTensorInverse A (tensorInv A) := by
  rw [tensorInv_def]; simp only [h, ↓reduceDIte]
  exact Exists.choose_spec ((isInvertibleTensor_def A).mp h)
/-- Right inverse equation `A ⋆_M A⁻¹ = ℐ` for an invertible tensor `A`. -/
theorem IsInvertibleTensor.einsteinProd_tensorInv {R : Type*} [Semiring R]
    {A : EinsteinTensor I I R} (h : IsInvertibleTensor A) :
    einsteinProd A (tensorInv A) = identityTensor I R := h.isTensorInverse_tensorInv.1
/-- Left inverse equation `A⁻¹ ⋆_M A = ℐ` for an invertible tensor `A`. -/
theorem IsInvertibleTensor.tensorInv_einsteinProd {R : Type*} [Semiring R]
    {A : EinsteinTensor I I R} (h : IsInvertibleTensor A) :
    einsteinProd (tensorInv A) A = identityTensor I R := h.isTensorInverse_tensorInv.2
/-- Any two-sided Einstein inverse `X` of `A` equals `tensorInv A`. -/
theorem IsTensorInverse.eq_tensorInv {R : Type*} [Semiring R] {A X : EinsteinTensor I I R}
    (h : IsTensorInverse A X) : X = tensorInv A :=
  h.unique (IsInvertibleTensor.isTensorInverse_tensorInv ⟨X, h⟩)
/-- When `A` is not invertible, `tensorInv A = 0`. -/
theorem tensorInv_eq_zero_of_not_isInvertibleTensor {R : Type*} [Semiring R]
    {A : EinsteinTensor I I R} (h : ¬ IsInvertibleTensor A) : tensorInv A = 0 := by
  rw [tensorInv_def]; simp only [h, ↓reduceDIte]
/-- The identity tensor is invertible over any semiring. -/
theorem isInvertibleTensor_identityTensor (I : Fin M → ℕ) (R : Type*) [Semiring R] :
    IsInvertibleTensor (identityTensor I R) :=
  ⟨identityTensor I R, einsteinProd_identityTensor _, identityTensor_einsteinProd _⟩
/-- The inverse of `identityTensor I R` is `identityTensor I R`. -/
@[simp, grind =] theorem tensorInv_identityTensor (I : Fin M → ℕ) (R : Type*) [Semiring R] :
    tensorInv (identityTensor I R) = identityTensor I R :=
  (IsTensorInverse.eq_tensorInv
    ⟨einsteinProd_identityTensor _, identityTensor_einsteinProd _⟩).symm
/-- Double inversion `(A⁻¹)⁻¹ = A` for an invertible square tensor `A`. -/
theorem IsInvertibleTensor.tensorInv_tensorInv {R : Type*} [Semiring R]
    {A : EinsteinTensor I I R} (h : IsInvertibleTensor A) :
    tensorInv (tensorInv A) = A :=
  (h.isTensorInverse_tensorInv.symm.eq_tensorInv).symm
/-- Conjugate transposition preserves `IsTensorInverse`. -/
theorem IsTensorInverse.conjTranspose {R : Type*} [Semiring R] [StarRing R]
    {A X : EinsteinTensor I I R} (h : IsTensorInverse A X) :
    IsTensorInverse (_root_.Papers.arxiv_2007_01816.conjTranspose A)
      (_root_.Papers.arxiv_2007_01816.conjTranspose X) := by
  refine ⟨?_, ?_⟩
  · rw [← conjTranspose_einsteinProd, h.2, conjTranspose_identityTensor]
  · rw [← conjTranspose_einsteinProd, h.1, conjTranspose_identityTensor]
/-- Conjugate transposition preserves `IsInvertibleTensor`. -/
theorem IsInvertibleTensor.conjTranspose {R : Type*} [Semiring R] [StarRing R]
    {A : EinsteinTensor I I R} (h : IsInvertibleTensor A) :
    IsInvertibleTensor (_root_.Papers.arxiv_2007_01816.conjTranspose A) := by
  obtain ⟨X, hX⟩ := h
  exact ⟨_root_.Papers.arxiv_2007_01816.conjTranspose X, hX.conjTranspose⟩
/-- `conjTranspose A` is invertible if and only if `A` is invertible. -/
@[grind =] theorem isInvertibleTensor_conjTranspose_iff {R : Type*} [Semiring R] [StarRing R]
    {A : EinsteinTensor I I R} :
    IsInvertibleTensor (conjTranspose A) ↔ IsInvertibleTensor A :=
  ⟨fun h ↦ by simpa only [conjTranspose_conjTranspose] using h.conjTranspose,
   IsInvertibleTensor.conjTranspose⟩
/-- Conjugate transposition commutes with `tensorInv` for all square tensors. -/
@[simp, grind =] theorem conjTranspose_tensorInv {R : Type*} [Semiring R] [StarRing R]
    (A : EinsteinTensor I I R) :
    conjTranspose (tensorInv A) = tensorInv (conjTranspose A) := by
  by_cases h : IsInvertibleTensor A
  · exact h.isTensorInverse_tensorInv.conjTranspose.eq_tensorInv
  · have h' : ¬ IsInvertibleTensor (conjTranspose A) :=
      mt isInvertibleTensor_conjTranspose_iff.mp h
    rw [tensorInv_eq_zero_of_not_isInvertibleTensor h,
      tensorInv_eq_zero_of_not_isInvertibleTensor h', conjTranspose_zero]
/-- The tensor inverse of a Hermitian tensor is Hermitian. -/
theorem IsHermitianTensor.tensorInv {R : Type*} [Semiring R] [StarRing R]
    {A : EinsteinTensor I I R} (h : IsHermitianTensor A) :
    IsHermitianTensor (_root_.Papers.arxiv_2007_01816.tensorInv A) := by
  rw [isHermitianTensor_iff, conjTranspose_tensorInv, h.eq]
/-- Over a commutative ring, unfolding an invertible tensor's inverse yields the nonsingular matrix
inverse `(unfold A)⁻¹`. -/
theorem IsInvertibleTensor.unfold_tensorInv {R : Type*} [CommRing R]
    {A : EinsteinTensor I I R} (h : IsInvertibleTensor A) :
    unfold (tensorInv A) = (unfold A)⁻¹ :=
  (Matrix.inv_eq_right_inv (isTensorInverse_iff_unfold.mp h.isTensorInverse_tensorInv).1).symm
/-- If `A` is invertible, then `tensorInv A` is also invertible. -/
theorem IsInvertibleTensor.tensorInv {R : Type*} [Semiring R] {A : EinsteinTensor I I R}
    (h : IsInvertibleTensor A) :
    IsInvertibleTensor (_root_.Papers.arxiv_2007_01816.tensorInv A) :=
  ⟨A, h.isTensorInverse_tensorInv.symm⟩
/-- Over a field, `unfold (tensorInv A) = (unfold A)⁻¹` holds unconditionally for every square
tensor `A` (both sides vanish when `A` is singular). -/
@[simp, grind =] theorem unfold_tensorInv {R : Type*} [Field R] (A : EinsteinTensor I I R) :
    unfold (tensorInv A) = (unfold A)⁻¹ := by
  by_cases h : IsInvertibleTensor A
  · exact h.unfold_tensorInv
  · have hnu : ¬ IsUnit (unfold A) := mt isInvertibleTensor_iff_isUnit_unfold.mpr h
    have hdet : ¬ IsUnit (unfold A).det := mt (Matrix.isUnit_iff_isUnit_det _).mpr hnu
    rw [tensorInv_eq_zero_of_not_isInvertibleTensor h, unfold_zero,
      Matrix.nonsing_inv_apply_not_isUnit _ hdet]

/-- Over any field `R`, a square tensor `A : EinsteinTensor I I R` is invertible if and only if
its unfolded matrix `unfold A` has full rank `∏ m, I m`. -/
theorem isInvertibleTensor_iff_unfoldingRank_eq {R : Type*} [Field R]
    (A : EinsteinTensor I I R) :
    IsInvertibleTensor A ↔ unfoldingRank A = ∏ m, I m := by
  rw [isInvertibleTensor_iff_isUnit_unfold, unfoldingRank_def,
    ← Matrix.mulVec_injective_iff_isUnit, ← Matrix.rank_eq_card_iff_mulVec_injective,
    Fintype.card_fin]
/-- Complex-scalar specialization: `A : EinsteinTensor I I ℂ` is invertible if and only if
`unfoldingRank A = ∏ m, I m`. -/
theorem isInvertibleTensor_iff_unfoldingRank_eq_complex (A : EinsteinTensor I I ℂ) :
    IsInvertibleTensor A ↔ unfoldingRank A = ∏ m, I m :=
  isInvertibleTensor_iff_unfoldingRank_eq A

end TensorInverse

/-! ### 5. Moore–Penrose generalized inverse of tensors -/

section MoorePenrose

variable {M N : ℕ} {I : Fin M → ℕ} {J : Fin N → ℕ}

/-- `X : EinsteinTensor J I R` is a *Moore–Penrose generalized inverse* of
`A : EinsteinTensor I J R` if all four Penrose tensor equations hold:
`A ⋆ X ⋆ A = A`, `X ⋆ A ⋆ X = X`, `(A ⋆ X)ᴴ = A ⋆ X`, and `(X ⋆ A)ᴴ = X ⋆ A`. -/
def IsMoorePenroseTensor {R : Type*} [Semiring R] [Star R]
    (A : EinsteinTensor I J R) (X : EinsteinTensor J I R) : Prop :=
  einsteinProd (einsteinProd A X) A = A ∧
    einsteinProd (einsteinProd X A) X = X ∧
    conjTranspose (einsteinProd A X) = einsteinProd A X ∧
    conjTranspose (einsteinProd X A) = einsteinProd X A
/-- Definitional expansion of `IsMoorePenroseTensor`. -/
theorem isMoorePenroseTensor_def {R : Type*} [Semiring R] [Star R]
    (A : EinsteinTensor I J R) (X : EinsteinTensor J I R) :
    IsMoorePenroseTensor A X ↔
      einsteinProd (einsteinProd A X) A = A ∧
        einsteinProd (einsteinProd X A) X = X ∧
        conjTranspose (einsteinProd A X) = einsteinProd A X ∧
        conjTranspose (einsteinProd X A) = einsteinProd X A := by exact Iff.rfl
/-- Characterization of `IsMoorePenroseTensor A X` by the four Penrose tensor equations. -/
@[simp, grind =] theorem isMoorePenroseTensor_iff {R : Type*} [Semiring R] [Star R]
    {A : EinsteinTensor I J R} {X : EinsteinTensor J I R} :
    IsMoorePenroseTensor A X ↔
      einsteinProd (einsteinProd A X) A = A ∧
        einsteinProd (einsteinProd X A) X = X ∧
        conjTranspose (einsteinProd A X) = einsteinProd A X ∧
        conjTranspose (einsteinProd X A) = einsteinProd X A := by exact Iff.rfl
/-- `X` is a Moore–Penrose tensor inverse of `A` if and only if `unfold X` is a Moore–Penrose
matrix inverse of `unfold A`. -/
theorem isMoorePenroseTensor_iff_unfold {R : Type*} [Semiring R] [StarRing R]
    {A : EinsteinTensor I J R} {X : EinsteinTensor J I R} :
    IsMoorePenroseTensor A X ↔ (unfold A).IsMoorePenroseInverse (unfold X) := by
  rw [isMoorePenroseTensor_def, Matrix.isMoorePenroseInverse_def, Matrix.IsHermitian,
    Matrix.IsHermitian, ← unfold_eq_iff (A := einsteinProd (einsteinProd A X) A),
    ← unfold_eq_iff (A := einsteinProd (einsteinProd X A) X),
    ← unfold_eq_iff (A := conjTranspose (einsteinProd A X)),
    ← unfold_eq_iff (A := conjTranspose (einsteinProd X A)),
    unfold_einsteinProd, unfold_einsteinProd, unfold_einsteinProd, unfold_einsteinProd,
    unfold_conjTranspose, unfold_conjTranspose, unfold_einsteinProd, unfold_einsteinProd]
/-- Symmetry of the Moore–Penrose tensor inverse relation. -/
theorem IsMoorePenroseTensor.symm {R : Type*} [Semiring R] [Star R]
    {A : EinsteinTensor I J R} {X : EinsteinTensor J I R} (h : IsMoorePenroseTensor A X) :
    IsMoorePenroseTensor X A := ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
/-- Conjugate transposition preserves `IsMoorePenroseTensor`. -/
theorem IsMoorePenroseTensor.conjTranspose {R : Type*} [Semiring R] [StarRing R]
    {A : EinsteinTensor I J R} {X : EinsteinTensor J I R} (h : IsMoorePenroseTensor A X) :
    IsMoorePenroseTensor (_root_.Papers.arxiv_2007_01816.conjTranspose A)
      (_root_.Papers.arxiv_2007_01816.conjTranspose X) := by
  rw [isMoorePenroseTensor_iff_unfold, unfold_conjTranspose, unfold_conjTranspose]
  exact Matrix.isMoorePenroseInverse_conjTranspose_iff.mpr (isMoorePenroseTensor_iff_unfold.mp h)
/-- `conjTranspose X` is a Moore–Penrose inverse of `conjTranspose A` if and only if `X` is a
Moore–Penrose inverse of `A`. -/
theorem isMoorePenroseTensor_conjTranspose_iff {R : Type*} [Semiring R] [StarRing R]
    {A : EinsteinTensor I J R} {X : EinsteinTensor J I R} :
    IsMoorePenroseTensor (conjTranspose A) (conjTranspose X) ↔ IsMoorePenroseTensor A X :=
  ⟨fun h ↦ by simpa only [conjTranspose_conjTranspose] using h.conjTranspose,
   IsMoorePenroseTensor.conjTranspose⟩
/-- The zero tensor `0` is a Moore–Penrose inverse of `0`. -/
theorem isMoorePenroseTensor_zero {R : Type*} [Semiring R] [StarRing R] :
    IsMoorePenroseTensor (0 : EinsteinTensor I J R) (0 : EinsteinTensor J I R) := by simp
/-- The identity tensor is its own Moore–Penrose inverse. -/
theorem isMoorePenroseTensor_identityTensor (I : Fin M → ℕ) (R : Type*)
    [Semiring R] [StarRing R] :
    IsMoorePenroseTensor (identityTensor I R) (identityTensor I R) := by simp
/-- Every two-sided Einstein inverse of a square tensor is also a Moore–Penrose inverse. -/
theorem IsTensorInverse.isMoorePenroseTensor {R : Type*} [Semiring R] [StarRing R]
    {A X : EinsteinTensor I I R} (h : IsTensorInverse A X) :
    IsMoorePenroseTensor A X := by simp [isMoorePenroseTensor_def, h.1, h.2]

section RCLikeMPInv

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Uniqueness of the Moore–Penrose inverse of a tensor over `RCLike` scalars. -/
theorem IsMoorePenroseTensor.unique {A : EinsteinTensor I J 𝕜} {X₁ X₂ : EinsteinTensor J I 𝕜}
    (h₁ : IsMoorePenroseTensor A X₁) (h₂ : IsMoorePenroseTensor A X₂) : X₁ = X₂ := by
  let _ : PartialOrder 𝕜 := RCLike.toPartialOrder
  let _ : StarOrderedRing 𝕜 := RCLike.toStarOrderedRing
  exact unfold_injective
    ((isMoorePenroseTensor_iff_unfold.mp h₁).eq (isMoorePenroseTensor_iff_unfold.mp h₂))
/-- Existence of a Moore–Penrose inverse for every tensor `A : EinsteinTensor I J 𝕜` over
`RCLike` scalars. -/
theorem exists_isMoorePenroseTensor (A : EinsteinTensor I J 𝕜) :
    ∃ X : EinsteinTensor J I 𝕜, IsMoorePenroseTensor A X := by
  let _ : PartialOrder 𝕜 := RCLike.toPartialOrder
  let _ : StarOrderedRing 𝕜 := RCLike.toStarOrderedRing
  refine ⟨fold (unfold A).pinv, ?_⟩
  rw [isMoorePenroseTensor_iff_unfold, unfold_fold]
  exact Matrix.isMoorePenroseInverse_pinv (unfold A)
/-- Existence and uniqueness of the Moore–Penrose inverse for every tensor over `RCLike`
scalars. -/
theorem existsUnique_isMoorePenroseTensor (A : EinsteinTensor I J 𝕜) :
    ∃! X : EinsteinTensor J I 𝕜, IsMoorePenroseTensor A X := by
  obtain ⟨X, hX⟩ := exists_isMoorePenroseTensor A
  exact ⟨X, hX, fun _ hX' ↦ hX'.unique hX⟩
/-- The canonical Moore–Penrose generalized inverse `A† : EinsteinTensor J I 𝕜` of a rectangular
tensor `A : EinsteinTensor I J 𝕜` over `RCLike` scalars. -/
noncomputable def mpInv (A : EinsteinTensor I J 𝕜) : EinsteinTensor J I 𝕜 :=
  (existsUnique_isMoorePenroseTensor A).choose
/-- Definitional expansion of `mpInv` via `existsUnique_isMoorePenroseTensor`. -/
theorem mpInv_def (A : EinsteinTensor I J 𝕜) :
    mpInv A = (existsUnique_isMoorePenroseTensor A).choose := by rfl
/-- `mpInv A` satisfies all four Moore–Penrose tensor equations for `A`. -/
theorem isMoorePenroseTensor_mpInv (A : EinsteinTensor I J 𝕜) :
    IsMoorePenroseTensor A (mpInv A) := by
  rw [mpInv_def]; exact (existsUnique_isMoorePenroseTensor A).choose_spec.1
/-- Any Moore–Penrose inverse `X` of `A` equals `mpInv A`. -/
theorem IsMoorePenroseTensor.eq_mpInv {A : EinsteinTensor I J 𝕜} {X : EinsteinTensor J I 𝕜}
    (h : IsMoorePenroseTensor A X) : X = mpInv A :=
  h.unique (isMoorePenroseTensor_mpInv A)
/-- Equality characterization `X = mpInv A ↔ IsMoorePenroseTensor A X`. -/
theorem eq_mpInv_iff_isMoorePenroseTensor {A : EinsteinTensor I J 𝕜} {X : EinsteinTensor J I 𝕜} :
    X = mpInv A ↔ IsMoorePenroseTensor A X :=
  ⟨fun h ↦ h ▸ isMoorePenroseTensor_mpInv A, IsMoorePenroseTensor.eq_mpInv⟩
/-- Symmetric equality characterization `mpInv A = X ↔ IsMoorePenroseTensor A X`. -/
theorem mpInv_eq_iff_isMoorePenroseTensor {A : EinsteinTensor I J 𝕜} {X : EinsteinTensor J I 𝕜} :
    mpInv A = X ↔ IsMoorePenroseTensor A X := by
  rw [eq_comm, eq_mpInv_iff_isMoorePenroseTensor]
/-- Unfolding `mpInv A` yields the matrix Moore–Penrose pseudoinverse `(unfold A).pinv`. -/
theorem unfold_mpInv (A : EinsteinTensor I J 𝕜) :
    let _ : PartialOrder 𝕜 := RCLike.toPartialOrder
    let _ : StarOrderedRing 𝕜 := RCLike.toStarOrderedRing
    unfold (mpInv A) = (unfold A).pinv :=
  let _ : PartialOrder 𝕜 := RCLike.toPartialOrder
  let _ : StarOrderedRing 𝕜 := RCLike.toStarOrderedRing
  Matrix.eq_pinv_iff_isMoorePenroseInverse.mpr
    (isMoorePenroseTensor_iff_unfold.mp (isMoorePenroseTensor_mpInv A))
/-- `mpInv A` equals the folded matrix Moore–Penrose pseudoinverse `fold (unfold A).pinv`. -/
theorem mpInv_eq_fold_pinv (A : EinsteinTensor I J 𝕜) :
    let _ : PartialOrder 𝕜 := RCLike.toPartialOrder
    let _ : StarOrderedRing 𝕜 := RCLike.toStarOrderedRing
    mpInv A = fold (unfold A).pinv := by
  intro _ _
  have hmp : unfold (mpInv A) = (unfold A).pinv := unfold_mpInv A
  rw [← hmp, fold_unfold]

/-- First Penrose equation `A ⋆ A† ⋆ A = A`. -/
@[simp, grind =] theorem einsteinProd_mpInv_einsteinProd (A : EinsteinTensor I J 𝕜) :
    einsteinProd (einsteinProd A (mpInv A)) A = A := (isMoorePenroseTensor_mpInv A).1
/-- Second Penrose equation `A† ⋆ A ⋆ A† = A†`. -/
@[simp, grind =] theorem mpInv_einsteinProd_mpInv (A : EinsteinTensor I J 𝕜) :
    einsteinProd (einsteinProd (mpInv A) A) (mpInv A) = mpInv A :=
  (isMoorePenroseTensor_mpInv A).2.1
/-- Third Penrose equation `(A ⋆ A†)ᴴ = A ⋆ A†`. -/
theorem conjTranspose_einsteinProd_mpInv (A : EinsteinTensor I J 𝕜) :
    conjTranspose (einsteinProd A (mpInv A)) = einsteinProd A (mpInv A) :=
  (isMoorePenroseTensor_mpInv A).2.2.1
/-- Fourth Penrose equation `(A† ⋆ A)ᴴ = A† ⋆ A`. -/
theorem conjTranspose_mpInv_einsteinProd (A : EinsteinTensor I J 𝕜) :
    conjTranspose (einsteinProd (mpInv A) A) = einsteinProd (mpInv A) A :=
  (isMoorePenroseTensor_mpInv A).2.2.2
/-- The left projector `A ⋆ A†` is a Hermitian tensor. -/
theorem isHermitianTensor_einsteinProd_mpInv (A : EinsteinTensor I J 𝕜) :
    IsHermitianTensor (einsteinProd A (mpInv A)) := conjTranspose_einsteinProd_mpInv A
/-- The right projector `A† ⋆ A` is a Hermitian tensor. -/
theorem isHermitianTensor_mpInv_einsteinProd (A : EinsteinTensor I J 𝕜) :
    IsHermitianTensor (einsteinProd (mpInv A) A) := conjTranspose_mpInv_einsteinProd A
/-- The Moore–Penrose inverse of the zero tensor is the zero tensor. -/
@[simp, grind =] theorem mpInv_zero : mpInv (0 : EinsteinTensor I J 𝕜) = 0 :=
  mpInv_eq_iff_isMoorePenroseTensor.mpr isMoorePenroseTensor_zero
/-- The Moore–Penrose inverse of the identity tensor is the identity tensor. -/
@[simp, grind =] theorem mpInv_identityTensor (I : Fin M → ℕ) :
    mpInv (identityTensor I 𝕜) = identityTensor I 𝕜 :=
  mpInv_eq_iff_isMoorePenroseTensor.mpr (isMoorePenroseTensor_identityTensor I 𝕜)
/-- Involution law `(A†)† = A` for `mpInv`. -/
@[simp, grind =] theorem mpInv_mpInv (A : EinsteinTensor I J 𝕜) : mpInv (mpInv A) = A :=
  mpInv_eq_iff_isMoorePenroseTensor.mpr (isMoorePenroseTensor_mpInv A).symm
/-- Conjugate transposition commutes with `mpInv`: `(A†)ᴴ = (Aᴴ)†`. -/
@[simp, grind =] theorem conjTranspose_mpInv (A : EinsteinTensor I J 𝕜) :
    conjTranspose (mpInv A) = mpInv (conjTranspose A) :=
  (isMoorePenroseTensor_mpInv A).conjTranspose.eq_mpInv
/-- The Moore–Penrose inverse of a Hermitian tensor is Hermitian. -/
theorem IsHermitianTensor.mpInv {A : EinsteinTensor I I 𝕜} (h : IsHermitianTensor A) :
    IsHermitianTensor (_root_.Papers.arxiv_2007_01816.mpInv A) := by
  rw [isHermitianTensor_iff, conjTranspose_mpInv, h.eq]
/-- For an invertible square tensor `A`, `mpInv A` coincides with `tensorInv A`. -/
theorem IsInvertibleTensor.mpInv_eq_tensorInv {A : EinsteinTensor I I 𝕜}
    (h : IsInvertibleTensor A) :
    mpInv A = _root_.Papers.arxiv_2007_01816.tensorInv A :=
  mpInv_eq_iff_isMoorePenroseTensor.mpr h.isTensorInverse_tensorInv.isMoorePenroseTensor
/-- Scalar inversion law `(c • A)† = c⁻¹ • A†` for all scalars `c : 𝕜` (including `c = 0`). -/
theorem mpInv_smul (c : 𝕜) (A : EinsteinTensor I J 𝕜) : mpInv (c • A) = c⁻¹ • mpInv A := by
  by_cases hc : c = 0
  · subst hc; simp
  · refine mpInv_eq_iff_isMoorePenroseTensor.mpr ?_
    have hp₁ : einsteinProd (c • A) (c⁻¹ • mpInv A) = einsteinProd A (mpInv A) := by
      rw [smul_einsteinProd, einsteinProd_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
    have hp₂ : einsteinProd (c⁻¹ • mpInv A) (c • A) = einsteinProd (mpInv A) A := by
      rw [smul_einsteinProd, einsteinProd_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [isMoorePenroseTensor_def, hp₁, hp₂, einsteinProd_smul, einsteinProd_mpInv_einsteinProd,
      einsteinProd_smul, mpInv_einsteinProd_mpInv]
    exact ⟨rfl, rfl, conjTranspose_einsteinProd_mpInv A, conjTranspose_mpInv_einsteinProd A⟩

/-- Normal-equation tensor identity `(Aᴴ ⋆ A) ⋆ A† = Aᴴ`. -/
theorem conjTranspose_einsteinProd_self_einsteinProd_mpInv (A : EinsteinTensor I J 𝕜) :
    einsteinProd (einsteinProd (conjTranspose A) A) (mpInv A) = conjTranspose A := by
  calc einsteinProd (einsteinProd (conjTranspose A) A) (mpInv A)
      = einsteinProd (conjTranspose A) (einsteinProd A (mpInv A)) :=
          einsteinProd_assoc (conjTranspose A) A (mpInv A)
    _ = einsteinProd (conjTranspose A) (conjTranspose (einsteinProd A (mpInv A))) := by
          rw [conjTranspose_einsteinProd_mpInv]
    _ = conjTranspose (einsteinProd (einsteinProd A (mpInv A)) A) :=
          (conjTranspose_einsteinProd _ A).symm
    _ = conjTranspose A := by rw [einsteinProd_mpInv_einsteinProd]
/-- Dual normal-equation tensor identity `A† ⋆ (A ⋆ Aᴴ) = Aᴴ`. -/
theorem mpInv_einsteinProd_self_conjTranspose (A : EinsteinTensor I J 𝕜) :
    einsteinProd (mpInv A) (einsteinProd A (conjTranspose A)) = conjTranspose A := by
  calc einsteinProd (mpInv A) (einsteinProd A (conjTranspose A))
      = einsteinProd (einsteinProd (mpInv A) A) (conjTranspose A) :=
          (einsteinProd_assoc (mpInv A) A (conjTranspose A)).symm
    _ = einsteinProd (conjTranspose (einsteinProd (mpInv A) A)) (conjTranspose A) := by
          rw [conjTranspose_mpInv_einsteinProd]
    _ = conjTranspose (einsteinProd A (einsteinProd (mpInv A) A)) :=
          (conjTranspose_einsteinProd A _).symm
    _ = conjTranspose (einsteinProd (einsteinProd A (mpInv A)) A) := by rw [einsteinProd_assoc]
    _ = conjTranspose A := by rw [einsteinProd_mpInv_einsteinProd]
/-- Factorization `A† = Aᴴ ⋆ ((A†)ᴴ ⋆ A†)` of the Moore–Penrose tensor inverse. -/
theorem mpInv_eq_conjTranspose_einsteinProd (A : EinsteinTensor I J 𝕜) :
    mpInv A =
      einsteinProd (conjTranspose A) (einsteinProd (conjTranspose (mpInv A)) (mpInv A)) := by
  rw [← einsteinProd_assoc, ← conjTranspose_einsteinProd, conjTranspose_mpInv_einsteinProd,
    mpInv_einsteinProd_mpInv]
/-- Factorization `A† = A† ⋆ ((A†)ᴴ ⋆ Aᴴ)` of the Moore–Penrose tensor inverse. -/
theorem mpInv_eq_einsteinProd_conjTranspose (A : EinsteinTensor I J 𝕜) :
    mpInv A =
      einsteinProd (mpInv A) (einsteinProd (conjTranspose (mpInv A)) (conjTranspose A)) := by
  rw [← conjTranspose_einsteinProd, conjTranspose_einsteinProd_mpInv, ← einsteinProd_assoc,
    mpInv_einsteinProd_mpInv]

/-- Gram cancellation identity `(A ⋆ (Aᴴ ⋆ A)†) ⋆ (Aᴴ ⋆ A) = A` valid for every rectangular
tensor `A`. -/
theorem einsteinProd_mpInv_conjTranspose_self_einsteinProd_self (A : EinsteinTensor I J 𝕜) :
    einsteinProd (einsteinProd A (mpInv (einsteinProd (conjTranspose A) A)))
      (einsteinProd (conjTranspose A) A) = A := by
  let _ : PartialOrder 𝕜 := RCLike.toPartialOrder
  let _ : StarOrderedRing 𝕜 := RCLike.toStarOrderedRing
  apply unfold_injective
  have hmp : unfold (mpInv (einsteinProd (conjTranspose A) A)) =
      (unfold (einsteinProd (conjTranspose A) A)).pinv := unfold_mpInv _
  rw [unfold_einsteinProd, unfold_einsteinProd, hmp, unfold_einsteinProd, unfold_conjTranspose]
  set M := unfold A
  set G := Mᴴ * M
  let R := (1 : Matrix (Fin (∏ n, J n)) (Fin (∏ n, J n)) 𝕜) - G.pinv * G
  have hRH : Rᴴ = R := by simp [R, (Matrix.isHermitian_pinv_mul G).eq]
  have hGR : G * R = 0 := by simp [R, Matrix.mul_sub, ← Matrix.mul_assoc]
  have hMR : (M * R)ᴴ * (M * R) = 0 := by
    calc (M * R)ᴴ * (M * R)
        = Rᴴ * (Mᴴ * M) * R := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = R * (G * R) := by rw [hRH, Matrix.mul_assoc]
      _ = 0 := by rw [hGR, Matrix.mul_zero]
  have h0 : M * R = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp hMR
  have hsub : M - M * G.pinv * G = 0 := by
    simpa only [R, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc] using h0
  exact (sub_eq_zero.mp hsub).symm

/-- Universal Gram representation `A† = (Aᴴ ⋆ A)† ⋆ Aᴴ` of the Moore–Penrose tensor inverse. -/
theorem mpInv_eq_mpInv_conjTranspose_einsteinProd_self (A : EinsteinTensor I J 𝕜) :
    mpInv A = einsteinProd (mpInv (einsteinProd (conjTranspose A) A)) (conjTranspose A) := by
  refine mpInv_eq_iff_isMoorePenroseTensor.mpr ?_
  set G := einsteinProd (conjTranspose A) A
  have hGH : IsHermitianTensor (mpInv G) :=
    (isHermitianTensor_conjTranspose_einsteinProd_self A).mpInv
  have h1 : einsteinProd (einsteinProd A (einsteinProd (mpInv G) (conjTranspose A))) A = A := by
    calc einsteinProd (einsteinProd A (einsteinProd (mpInv G) (conjTranspose A))) A
        = einsteinProd (einsteinProd A (mpInv G)) G := by simp only [G, einsteinProd_assoc]
      _ = A := einsteinProd_mpInv_conjTranspose_self_einsteinProd_self A
  have h2 : einsteinProd
      (einsteinProd (einsteinProd (mpInv G) (conjTranspose A)) A)
      (einsteinProd (mpInv G) (conjTranspose A)) =
      einsteinProd (mpInv G) (conjTranspose A) := by
    calc einsteinProd
          (einsteinProd (einsteinProd (mpInv G) (conjTranspose A)) A)
          (einsteinProd (mpInv G) (conjTranspose A))
        = einsteinProd (einsteinProd (einsteinProd (mpInv G) G) (mpInv G)) (conjTranspose A) := by
            simp only [G, einsteinProd_assoc]
      _ = einsteinProd (mpInv G) (conjTranspose A) := by rw [mpInv_einsteinProd_mpInv]
  have h3 : conjTranspose (einsteinProd A (einsteinProd (mpInv G) (conjTranspose A))) =
      einsteinProd A (einsteinProd (mpInv G) (conjTranspose A)) := by
    rw [conjTranspose_einsteinProd, conjTranspose_einsteinProd, conjTranspose_conjTranspose,
      hGH.eq, einsteinProd_assoc]
  have h4 : conjTranspose (einsteinProd (einsteinProd (mpInv G) (conjTranspose A)) A) =
      einsteinProd (einsteinProd (mpInv G) (conjTranspose A)) A := by
    rw [einsteinProd_assoc]; exact conjTranspose_mpInv_einsteinProd G
  exact ⟨h1, h2, h3, h4⟩

/-- Dual universal Gram representation `A† = Aᴴ ⋆ (A ⋆ Aᴴ)†` of the Moore–Penrose tensor
inverse. -/
theorem mpInv_eq_conjTranspose_einsteinProd_mpInv_self (A : EinsteinTensor I J 𝕜) :
    mpInv A = einsteinProd (conjTranspose A) (mpInv (einsteinProd A (conjTranspose A))) := by
  apply conjTranspose_injective
  rw [conjTranspose_mpInv, mpInv_eq_mpInv_conjTranspose_einsteinProd_self (conjTranspose A),
    conjTranspose_conjTranspose, conjTranspose_einsteinProd, conjTranspose_conjTranspose,
    (isHermitianTensor_einsteinProd_conjTranspose_self A).mpInv.eq]
/-- Auxiliary identity `A ⋆ (Aᴴ ⋆ A)† = (A†)ᴴ` identifying the orthogonal-component factor
`E = Y ⋆ (Yᴴ ⋆ Y)†` with `conjTranspose (mpInv Y)`. -/
theorem einsteinProd_self_mpInv_conjTranspose_einsteinProd_self (A : EinsteinTensor I J 𝕜) :
    einsteinProd A (mpInv (einsteinProd (conjTranspose A) A)) = conjTranspose (mpInv A) := by
  have h := congrArg conjTranspose (mpInv_eq_mpInv_conjTranspose_einsteinProd_self A)
  rwa [conjTranspose_einsteinProd, conjTranspose_conjTranspose,
    (isHermitianTensor_conjTranspose_einsteinProd_self A).mpInv.eq, eq_comm] at h
/-- `mpInv` preserves `unfoldingRank`. -/
@[simp, grind =] theorem unfoldingRank_mpInv (A : EinsteinTensor I J 𝕜) :
    unfoldingRank (mpInv A) = unfoldingRank A := by
  let _ : PartialOrder 𝕜 := RCLike.toPartialOrder
  let _ : StarOrderedRing 𝕜 := RCLike.toStarOrderedRing
  have hmp : unfold (mpInv A) = (unfold A).pinv := unfold_mpInv A
  rw [unfoldingRank_def, hmp, Matrix.rank_pinv, ← unfoldingRank_def]

end RCLikeMPInv

end MoorePenrose

/-! ### 6. Tensor trace, sesquilinear inner product, and Frobenius norm -/

section TraceInnerFrobenius

variable {M N : ℕ} {I : Fin M → ℕ} {J : Fin N → ℕ}

/-- The trace `Tr(A)` of a square tensor `A : EinsteinTensor I I R`, summing its diagonal entries
`A.entry i i` over all multi-indices `i`. -/
def tensorTrace {R : Type*} [AddCommMonoid R] (A : EinsteinTensor I I R) : R :=
  ∑ i : (m : Fin M) → Fin (I m), A.entry i i
/-- Definitional expansion of `tensorTrace`. -/
theorem tensorTrace_def {R : Type*} [AddCommMonoid R] (A : EinsteinTensor I I R) :
    tensorTrace A = ∑ i : (m : Fin M) → Fin (I m), A.entry i i := by rfl
/-- `tensorTrace A` coincides with the matrix trace `(unfold A).trace`. -/
theorem unfold_tensorTrace {R : Type*} [AddCommMonoid R] (A : EinsteinTensor I I R) :
    tensorTrace A = (unfold A).trace := by
  rw [tensorTrace_def, Matrix.trace]
  exact ((unfoldIndex I).symm.sum_comp (fun i ↦ A.entry i i)).symm
/-- Trace of the zero tensor is `0`. -/
@[simp, grind =] theorem tensorTrace_zero {R : Type*} [AddCommMonoid R] :
    tensorTrace (0 : EinsteinTensor I I R) = 0 := by simp [tensorTrace_def]
/-- Additivity of `tensorTrace`. -/
theorem tensorTrace_add {R : Type*} [AddCommMonoid R] (A B : EinsteinTensor I I R) :
    tensorTrace (A + B) = tensorTrace A + tensorTrace B := by
  simp [tensorTrace_def, Finset.sum_add_distrib]
/-- Negation linearity of `tensorTrace`. -/
@[simp, grind =] theorem tensorTrace_neg {R : Type*} [AddCommGroup R]
    (A : EinsteinTensor I I R) : tensorTrace (-A) = -tensorTrace A := by simp [tensorTrace_def]
/-- Subtraction linearity of `tensorTrace`. -/
theorem tensorTrace_sub {R : Type*} [AddCommGroup R] (A B : EinsteinTensor I I R) :
    tensorTrace (A - B) = tensorTrace A - tensorTrace B := by
  simp [tensorTrace_def, Finset.sum_sub_distrib]
/-- Scalar linearity of `tensorTrace`. -/
theorem tensorTrace_smul {S R : Type*} [Semiring S] [AddCommMonoid R] [Module S R]
    (c : S) (A : EinsteinTensor I I R) :
    tensorTrace (c • A) = c • tensorTrace A := by simp [tensorTrace_def, Finset.smul_sum]
/-- `tensorTrace` of `conjTranspose A` equals `star (tensorTrace A)`. -/
@[simp, grind =] theorem tensorTrace_conjTranspose {R : Type*} [AddCommMonoid R] [StarAddMonoid R]
    (A : EinsteinTensor I I R) : tensorTrace (conjTranspose A) = star (tensorTrace A) := by
  simp [tensorTrace_def, star_sum]
/-- Cyclic commutativity `Tr(A ⋆ B) = Tr(B ⋆ A)` over a commutative semiring. -/
theorem tensorTrace_einsteinProd_comm {R : Type*} [CommSemiring R]
    (A : EinsteinTensor I J R) (B : EinsteinTensor J I R) :
    tensorTrace (einsteinProd A B) = tensorTrace (einsteinProd B A) := by
  rw [unfold_tensorTrace, unfold_tensorTrace, unfold_einsteinProd, unfold_einsteinProd,
    Matrix.trace_mul_comm]

/-- Sesquilinear inner product `⟨A, B⟩ = Tr(Aᴴ ⋆_M B)` of two tensors
`A, B : EinsteinTensor I J R`. -/
def tensorInner {R : Type*} [Semiring R] [Star R] (A B : EinsteinTensor I J R) : R :=
  tensorTrace (einsteinProd (conjTranspose A) B)
/-- Definitional expansion of `tensorInner`. -/
theorem tensorInner_def {R : Type*} [Semiring R] [Star R] (A B : EinsteinTensor I J R) :
    tensorInner A B = tensorTrace (einsteinProd (conjTranspose A) B) := by rfl
/-- Explicit double-sum entry formula `⟨A, B⟩ = ∑ i, ∑ j, star (A.entry i j) * B.entry i j`. -/
theorem tensorInner_eq_sum {R : Type*} [Semiring R] [Star R] (A B : EinsteinTensor I J R) :
    tensorInner A B = ∑ i, ∑ j, star (A.entry i j) * B.entry i j := by
  rw [tensorInner_def, tensorTrace_def]
  simp only [einsteinProd_entry, conjTranspose_entry]; exact Finset.sum_comm
/-- Matrix trace representation `tensorInner A B = ((unfold A)ᴴ * unfold B).trace`. -/
theorem unfold_tensorInner {R : Type*} [Semiring R] [Star R] (A B : EinsteinTensor I J R) :
    tensorInner A B = ((unfold A)ᴴ * unfold B).trace := by
  rw [tensorInner_def, unfold_tensorTrace, unfold_einsteinProd, unfold_conjTranspose]
/-- Left zero annihilation of `tensorInner`. -/
@[simp, grind =] theorem tensorInner_zero_left {R : Type*} [Semiring R] [StarRing R]
    (B : EinsteinTensor I J R) : tensorInner 0 B = 0 := by simp [tensorInner_def]
/-- Right zero annihilation of `tensorInner`. -/
@[simp, grind =] theorem tensorInner_zero_right {R : Type*} [Semiring R] [Star R]
    (A : EinsteinTensor I J R) : tensorInner A 0 = 0 := by simp [tensorInner_def]
/-- Left additivity of `tensorInner`. -/
theorem tensorInner_add_left {R : Type*} [Semiring R] [StarRing R]
    (A₁ A₂ B : EinsteinTensor I J R) :
    tensorInner (A₁ + A₂) B = tensorInner A₁ B + tensorInner A₂ B := by
  rw [tensorInner_def, conjTranspose_add, add_einsteinProd, tensorTrace_add, ← tensorInner_def,
    ← tensorInner_def]
/-- Right additivity of `tensorInner`. -/
theorem tensorInner_add_right {R : Type*} [Semiring R] [Star R]
    (A B₁ B₂ : EinsteinTensor I J R) :
    tensorInner A (B₁ + B₂) = tensorInner A B₁ + tensorInner A B₂ := by
  rw [tensorInner_def, einsteinProd_add, tensorTrace_add, ← tensorInner_def, ← tensorInner_def]
/-- Left negation law of `tensorInner`. -/
@[simp, grind =] theorem tensorInner_neg_left {R : Type*} [Ring R] [StarRing R]
    (A B : EinsteinTensor I J R) : tensorInner (-A) B = -tensorInner A B := by
  simp [tensorInner_def]
/-- Right negation law of `tensorInner`. -/
@[simp, grind =] theorem tensorInner_neg_right {R : Type*} [Ring R] [Star R]
    (A B : EinsteinTensor I J R) : tensorInner A (-B) = -tensorInner A B := by
  simp [tensorInner_def]
/-- Left subtraction law of `tensorInner`. -/
theorem tensorInner_sub_left {R : Type*} [Ring R] [StarRing R] (A₁ A₂ B : EinsteinTensor I J R) :
    tensorInner (A₁ - A₂) B = tensorInner A₁ B - tensorInner A₂ B := by
  rw [tensorInner_def, conjTranspose_sub, sub_einsteinProd, tensorTrace_sub, ← tensorInner_def,
    ← tensorInner_def]
/-- Right subtraction law of `tensorInner`. -/
theorem tensorInner_sub_right {R : Type*} [Ring R] [Star R] (A B₁ B₂ : EinsteinTensor I J R) :
    tensorInner A (B₁ - B₂) = tensorInner A B₁ - tensorInner A B₂ := by
  rw [tensorInner_def, einsteinProd_sub, tensorTrace_sub, ← tensorInner_def, ← tensorInner_def]
/-- Conjugate symmetry `star ⟨A, B⟩ = ⟨B, A⟩` of `tensorInner`. -/
theorem star_tensorInner {R : Type*} [Semiring R] [StarRing R] (A B : EinsteinTensor I J R) :
    star (tensorInner A B) = tensorInner B A := by
  rw [tensorInner_def, ← tensorTrace_conjTranspose, conjTranspose_einsteinProd,
    conjTranspose_conjTranspose, tensorInner_def]
/-- Conjugate-linear left scalar law `⟨c • A, B⟩ = star c * ⟨A, B⟩`. -/
theorem tensorInner_smul_left {R : Type*} [CommSemiring R] [StarRing R]
    (c : R) (A B : EinsteinTensor I J R) :
    tensorInner (c • A) B = star c * tensorInner A B := by
  rw [tensorInner_def, conjTranspose_smul, smul_einsteinProd, tensorTrace_smul, smul_eq_mul,
    ← tensorInner_def]
/-- Linear right scalar law `⟨A, c • B⟩ = c * ⟨A, B⟩`. -/
theorem tensorInner_smul_right {R : Type*} [CommSemiring R] [Star R]
    (c : R) (A B : EinsteinTensor I J R) :
    tensorInner A (c • B) = c * tensorInner A B := by
  rw [tensorInner_def, einsteinProd_smul, tensorTrace_smul, smul_eq_mul, ← tensorInner_def]

section RCLikeFrobenius

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Over `RCLike` scalars, `⟨A, A⟩` equals the embedded real sum of squared entry norms. -/
theorem tensorInner_self_eq_ofReal_sum_norm_sq (A : EinsteinTensor I J 𝕜) :
    tensorInner A A = ((∑ i, ∑ j, ‖A.entry i j‖ ^ 2 : ℝ) : 𝕜) := by
  rw [tensorInner_eq_sum]
  simp only [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, map_sum]
/-- Real part of `⟨A, A⟩` equals the sum of squared entry norms `∑ i, ∑ j, ‖A.entry i j‖ ^ 2`. -/
theorem re_tensorInner_self_eq_sum_norm_sq (A : EinsteinTensor I J 𝕜) :
    RCLike.re (tensorInner A A) = ∑ i, ∑ j, ‖A.entry i j‖ ^ 2 := by
  rw [tensorInner_self_eq_ofReal_sum_norm_sq, RCLike.ofReal_re]
/-- Nonnegativity of `RCLike.re (tensorInner A A)`. -/
theorem re_tensorInner_self_nonneg (A : EinsteinTensor I J 𝕜) :
    0 ≤ RCLike.re (tensorInner A A) := by
  rw [re_tensorInner_self_eq_sum_norm_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- Imaginary part of `⟨A, A⟩` vanishes identically. -/
@[simp, grind =] theorem im_tensorInner_self (A : EinsteinTensor I J 𝕜) :
    RCLike.im (tensorInner A A) = 0 := by
  rw [tensorInner_self_eq_ofReal_sum_norm_sq, RCLike.ofReal_im]

/-- Frobenius norm `‖A‖ = √(Re ⟨A, A⟩)` of a tensor `A : EinsteinTensor I J 𝕜`. -/
noncomputable def frobeniusNorm (A : EinsteinTensor I J 𝕜) : ℝ :=
  Real.sqrt (RCLike.re (tensorInner A A))
/-- Definitional expansion of `frobeniusNorm`. -/
theorem frobeniusNorm_def (A : EinsteinTensor I J 𝕜) :
    frobeniusNorm A = Real.sqrt (RCLike.re (tensorInner A A)) := by rfl
/-- Explicit entrywise formula `frobeniusNorm A = √(∑ i, ∑ j, ‖A.entry i j‖ ^ 2)`. -/
theorem frobeniusNorm_eq_sqrt_sum_norm_sq (A : EinsteinTensor I J 𝕜) :
    frobeniusNorm A = Real.sqrt (∑ i, ∑ j, ‖A.entry i j‖ ^ 2) := by
  rw [frobeniusNorm_def, re_tensorInner_self_eq_sum_norm_sq]
/-- Squared Frobenius norm equals the sum of squared entry norms. -/
theorem frobeniusNorm_sq (A : EinsteinTensor I J 𝕜) :
    frobeniusNorm A ^ 2 = ∑ i, ∑ j, ‖A.entry i j‖ ^ 2 := by
  rw [frobeniusNorm_eq_sqrt_sum_norm_sq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
/-- Bridge identifying `frobeniusNorm A` with the Mathlib matrix Frobenius norm `‖unfold A‖`. -/
theorem frobeniusNorm_eq_matrix_frobeniusNorm (A : EinsteinTensor I J 𝕜) :
    let _ := Matrix.frobeniusSeminormedAddCommGroup (m := Fin (∏ m, I m)) (n := Fin (∏ n, J n))
      (α := 𝕜)
    frobeniusNorm A = ‖unfold A‖ := by
  intro _
  rw [frobeniusNorm_eq_sqrt_sum_norm_sq, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1; rw [← (unfoldIndex I).symm.sum_comp]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← (unfoldIndex J).symm.sum_comp]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [unfold_apply, Real.rpow_two]
/-- Nonnegativity of `frobeniusNorm A`. -/
theorem frobeniusNorm_nonneg (A : EinsteinTensor I J 𝕜) : 0 ≤ frobeniusNorm A :=
  Real.sqrt_nonneg _
/-- Frobenius norm of the zero tensor is `0`. -/
@[simp, grind =] theorem frobeniusNorm_zero : frobeniusNorm (0 : EinsteinTensor I J 𝕜) = 0 := by
  simp [frobeniusNorm_def]
/-- Definiteness of `frobeniusNorm`: `frobeniusNorm A = 0` if and only if `A = 0`. -/
@[simp, grind =] theorem frobeniusNorm_eq_zero_iff {A : EinsteinTensor I J 𝕜} :
    frobeniusNorm A = 0 ↔ A = 0 := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin (∏ m, I m)) (n := Fin (∏ n, J n)) (α := 𝕜)
  have h : frobeniusNorm A = ‖unfold A‖ := frobeniusNorm_eq_matrix_frobeniusNorm A
  rw [h, norm_eq_zero, unfold_eq_zero]
/-- Strict positivity `0 < frobeniusNorm A` holds if and only if `A ≠ 0`. -/
theorem frobeniusNorm_pos_iff {A : EinsteinTensor I J 𝕜} :
    0 < frobeniusNorm A ↔ A ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (frobeniusNorm_nonneg A), ne_comm, ne_eq,
    frobeniusNorm_eq_zero_iff]
/-- Invariance of `frobeniusNorm` under negation. -/
@[simp, grind =] theorem frobeniusNorm_neg (A : EinsteinTensor I J 𝕜) :
    frobeniusNorm (-A) = frobeniusNorm A := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := Fin (∏ m, I m)) (n := Fin (∏ n, J n))
    (α := 𝕜)
  have h₁ : frobeniusNorm (-A) = ‖unfold (-A)‖ := frobeniusNorm_eq_matrix_frobeniusNorm (-A)
  have h₂ : frobeniusNorm A = ‖unfold A‖ := frobeniusNorm_eq_matrix_frobeniusNorm A
  rw [h₁, h₂, unfold_neg, norm_neg]
/-- Invariance of `frobeniusNorm` under `conjTranspose`. -/
@[simp, grind =] theorem frobeniusNorm_conjTranspose (A : EinsteinTensor I J 𝕜) :
    frobeniusNorm (conjTranspose A) = frobeniusNorm A := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := Fin (∏ m, I m)) (n := Fin (∏ n, J n))
    (α := 𝕜)
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := Fin (∏ n, J n)) (n := Fin (∏ m, I m))
    (α := 𝕜)
  have h₁ : frobeniusNorm (conjTranspose A) = ‖unfold (conjTranspose A)‖ :=
    frobeniusNorm_eq_matrix_frobeniusNorm (conjTranspose A)
  have h₂ : frobeniusNorm A = ‖unfold A‖ := frobeniusNorm_eq_matrix_frobeniusNorm A
  rw [h₁, h₂, unfold_conjTranspose, Matrix.frobenius_norm_conjTranspose]
/-- Absolute homogeneity `frobeniusNorm (c • A) = ‖c‖ * frobeniusNorm A` under scalar
multiplication. -/
theorem frobeniusNorm_smul (c : 𝕜) (A : EinsteinTensor I J 𝕜) :
    frobeniusNorm (c • A) = ‖c‖ * frobeniusNorm A := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := Fin (∏ m, I m)) (n := Fin (∏ n, J n))
    (α := 𝕜)
  let _ := Matrix.frobeniusNormedSpace (R := 𝕜) (m := Fin (∏ m, I m)) (n := Fin (∏ n, J n))
    (α := 𝕜)
  have h₁ : frobeniusNorm (c • A) = ‖unfold (c • A)‖ := frobeniusNorm_eq_matrix_frobeniusNorm _
  have h₂ : frobeniusNorm A = ‖unfold A‖ := frobeniusNorm_eq_matrix_frobeniusNorm A
  rw [h₁, h₂, unfold_smul, norm_smul]
/-- Triangle inequality `frobeniusNorm (A + B) ≤ frobeniusNorm A + frobeniusNorm B`. -/
theorem frobeniusNorm_add_le (A B : EinsteinTensor I J 𝕜) :
    frobeniusNorm (A + B) ≤ frobeniusNorm A + frobeniusNorm B := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := Fin (∏ m, I m)) (n := Fin (∏ n, J n))
    (α := 𝕜)
  have h₁ : frobeniusNorm (A + B) = ‖unfold (A + B)‖ := frobeniusNorm_eq_matrix_frobeniusNorm _
  have h₂ : frobeniusNorm A = ‖unfold A‖ := frobeniusNorm_eq_matrix_frobeniusNorm A
  have h₃ : frobeniusNorm B = ‖unfold B‖ := frobeniusNorm_eq_matrix_frobeniusNorm B
  rw [h₁, h₂, h₃, unfold_add]; exact norm_add_le (unfold A) (unfold B)
/-- Subtraction triangle inequality `frobeniusNorm (A - B) ≤ frobeniusNorm A + frobeniusNorm B`. -/
theorem frobeniusNorm_sub_le (A B : EinsteinTensor I J 𝕜) :
    frobeniusNorm (A - B) ≤ frobeniusNorm A + frobeniusNorm B := by
  rw [sub_eq_add_neg, ← frobeniusNorm_neg B]; exact frobeniusNorm_add_le A (-B)
/-- Submultiplicativity `frobeniusNorm (einsteinProd A B) ≤ frobeniusNorm A * frobeniusNorm B` of
the Frobenius norm under the Einstein product. -/
theorem frobeniusNorm_einsteinProd_le {L : ℕ} {K : Fin L → ℕ}
    (A : EinsteinTensor I J 𝕜) (B : EinsteinTensor J K 𝕜) :
    frobeniusNorm (einsteinProd A B) ≤ frobeniusNorm A * frobeniusNorm B := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := Fin (∏ m, I m)) (n := Fin (∏ n, J n))
    (α := 𝕜)
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := Fin (∏ n, J n)) (n := Fin (∏ l, K l))
    (α := 𝕜)
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := Fin (∏ m, I m)) (n := Fin (∏ l, K l))
    (α := 𝕜)
  have h₁ : frobeniusNorm (einsteinProd A B) = ‖unfold (einsteinProd A B)‖ :=
    frobeniusNorm_eq_matrix_frobeniusNorm _
  have h₂ : frobeniusNorm A = ‖unfold A‖ := frobeniusNorm_eq_matrix_frobeniusNorm A
  have h₃ : frobeniusNorm B = ‖unfold B‖ := frobeniusNorm_eq_matrix_frobeniusNorm B
  rw [h₁, h₂, h₃, unfold_einsteinProd]; exact Matrix.frobenius_norm_mul (unfold A) (unfold B)

end RCLikeFrobenius

end TraceInnerFrobenius

end Papers.arxiv_2007_01816
