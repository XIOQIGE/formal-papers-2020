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

public import Mathlib.Algebra.Module.Submodule.Basic
public import Papers.arxiv_2007_01816.Preliminaries

/-!
# Sherman–Morrison–Woodbury Identity for Moore–Penrose Inverse Tensors

This module formalizes Section 4.1 (`Identity for Moore-Penrose Inverse Tensors`) of Shih Yu Chang,
*Sherman-Morrison-Woodbury Identity for Tensors* (`arXiv:2007.01816v1`), under standard Lean
axioms.

Given a rectangular base tensor `A : EinsteinTensor I J 𝕜` and a multiplicative perturbation
`U ⋆_K B ⋆_K V` with independent mode tuples `I : Fin M → ℕ`, `J : Fin N → ℕ`, and
`L : Fin K → ℕ`, we construct the tensor row and column slices, the four fundamental tensor
subspaces (`rightNullSpace`, `rowSpace`, `leftNullSpace`, `colSpace`), the column-space membership
and orthogonality predicates (`ColsInColSpace`, `ColsOrthogonalToColSpace`), the canonical
orthogonal projection decomposition `U = X + Y`, the auxiliary orthogonal-component tensor
`auxTensorE Y = Y ⋆_K (Yᴴ ⋆_M Y)†`, the general Moore–Penrose Sherman–Morrison–Woodbury identity,
and its specializations to invertible Gram factors, purely orthogonal updates, and Hermitian
perturbations.

## Main declarations

- `unitModes`, `unitMultiIndex`, `rowTensor`, `colTensor`: unit mode-dimension tuples
  `𝕀_M = (1, …, 1)` and tensor row/column slices.
- `rightNullSpace`, `rowSpace`, `leftNullSpace`, `colSpace`: the four fundamental `R`-submodules
  associated with `A : EinsteinTensor I J R`, together with `leftNullSpace_orthogonal_colSpace`,
  `rowSpace_orthogonal_rightNullSpace_of_trivialStar`,
  `colSpace_conjTranspose_orthogonal_rightNullSpace`, and the complex counterexample
  `exists_rowSpace_not_orthogonal_rightNullSpace_complex`.
- `ColsInColSpace`, `ColsOrthogonalToColSpace`, `colSpaceProj`, `colSpaceOrth`,
  `existsUnique_colSpace_decomp`: column-slice subspace membership and orthogonality predicates for
  rectangular update factors and unique orthogonal decomposition over `RCLike` scalars.
- `auxTensorE`, `auxTensorE_eq_conjTranspose_mpInv`: auxiliary factor `E = Y ⋆ (Yᴴ ⋆ Y)†`,
  its identification with `(Y†)ᴴ`, Hermitian projector identities, annihilation laws, and
  invertible-Gram specializations.
- `mpWoodburyFormula`, `einsteinProd_mpWoodburyFormula_eq`, `mpWoodburyFormula_einsteinProd_eq`,
  `mpInv_add_einsteinProd_woodbury`, `mpInv_add_einsteinProd_woodbury_complex`: Moore–Penrose
  Sherman–Morrison–Woodbury formula, intermediate projector identities, and main theorem over
  `RCLike` scalars and `ℂ`.
- `mpInv_add_einsteinProd_woodbury_of_isInvertible`,
  `mpInv_add_einsteinProd_woodbury_tensorInv_of_isInvertible`,
  `mpInv_add_einsteinProd_woodbury_of_orthogonal`,
  `mpInv_add_einsteinProd_woodbury_of_isHermitian` (and `_complex` specializations): corollaries
  for invertible `B` and `Y_iᴴ ⋆ Y_i`, zero column-space components `X_i = 0`, and Hermitian `A`
  with `Uᴴ = V`.

## Source correspondence

Corresponds to `TensorSheMorWoodbury_v1.tex`, Section 4.1
(`\label{sec: Identity for Moore-Penrose Inverse Tensors}`):
- Unit mode symbols `𝕀_M, 𝕀_N` and row/column tensors: `unitModes`, `rowTensor`, `colTensor`.
- Right null space (`\label{eq: right null space def}`), row space (`\label{eq: row space def}`),
  left null space (`\label{eq: left null space def}`), and column space
  (`\label{eq: column space def}`): `rightNullSpace`, `rowSpace`, `leftNullSpace`, `colSpace`.
- Subspace orthogonality (`\label{eq: row space orthgonal to right null}`,
  `\label{eq: column space orthgonal to left null}`): `leftNullSpace_orthogonal_colSpace`,
  `rowSpace_orthogonal_rightNullSpace_of_trivialStar`,
  `colSpace_conjTranspose_orthogonal_rightNullSpace`,
  `exists_rowSpace_not_orthogonal_rightNullSpace_complex`.
- Orthogonal decomposition of `U` and `Vᴴ` and auxiliary tensors `E_i`: `ColsInColSpace`,
  `ColsOrthogonalToColSpace`, `colSpaceProj`, `colSpaceOrth`, `existsUnique_colSpace_decomp`,
  `auxTensorE`.
- Theorem 4.1 (`\label{thm: Identity for Tensors with Moore-Penrose Inverse}`,
  `\label{eq: Sherman Morrison Woodbury identity for Moore-Penrose inverse tensors}`, and
  intermediate projector equations `\label{eq:proof in MP identity 4}`,
  `\label{eq:proof in MP identity 6}`): `mpWoodburyFormula`, `einsteinProd_mpWoodburyFormula_eq`,
  `mpWoodburyFormula_einsteinProd_eq`, `mpInv_add_einsteinProd_woodbury`,
  `mpInv_add_einsteinProd_woodbury_complex`.
- Corollary 4.2 (`\label{thm: Identity for Tensors with Moore-Penrose Inverse YY invertible}`):
  `mpInv_add_einsteinProd_woodbury_of_isInvertible`,
  `mpInv_add_einsteinProd_woodbury_of_isInvertible_complex`,
  `mpInv_add_einsteinProd_woodbury_tensorInv_of_isInvertible`,
  `mpInv_add_einsteinProd_woodbury_tensorInv_of_isInvertible_complex`.
- Corollary 4.3 (`\label{cor: Identity for Tensors with Moore-Penrose Inverse X zero}`):
  `mpInv_add_einsteinProd_woodbury_of_orthogonal`,
  `mpInv_add_einsteinProd_woodbury_of_orthogonal_complex`.
- Corollary 4.4 (`\label{thm: Identity for Tensors with Moore-Penrose Inverse Hermitian}`):
  `mpInv_add_einsteinProd_woodbury_of_isHermitian`,
  `mpInv_add_einsteinProd_woodbury_of_isHermitian_complex`.

## Formalization notes

In Section 4.1, Eq. (4.3) (`arXiv:2007.01816v1`),
the derivation `(∑_i a_i x_i)ᴴ z = (∑_i x_i a_iᴴ) z = 0` omits complex conjugation of the scalar
coefficients `x_i ∈ ℂ` (and of the entries of `a_i` relative to `A ⋆ z = 0`) when applying the
Hermitian transpose. Over `ℂ`, `rowSpace A` is in general not orthogonal under `(y, z) ↦ yᴴ ⋆ z`
to `rightNullSpace A`: for the `1 × 2` tensor `A = [1, i]`, the row tensor `y = [1, i] ∈ rowSpace A`
and `z = [1, i] ∈ rightNullSpace A` satisfy `A ⋆ z = 1 + i² = 0`, whereas `yᴴ ⋆ z = 1 + (-i) i = 2`
(`exists_rowSpace_not_orthogonal_rightNullSpace_complex`). Over scalars with trivial star involution
such as `ℝ` (`[TrivialStar R]`), Eq. (4.3) holds verbatim
(`rowSpace_orthogonal_rightNullSpace_of_trivialStar`); over general star-rings including `ℂ`, the
subspace orthogonal to `rightNullSpace A` under `(y, z) ↦ yᴴ ⋆ z` is the conjugate-row space
`colSpace (conjTranspose A)` (`colSpace_conjTranspose_orthogonal_rightNullSpace`). In Eq. (4.6),
the final displayed line contains a minor
typographic slip (`x_{i₁,…,i_M} (zᵀ a_{j₁,…,j_N})` in place of `(zᴴ a_{j₁,…,j_N}) x_{j₁,…,j_N}`),
while its conclusion `zᴴ ⋆ y = 0` for `z ∈ leftNullSpace A` and `y ∈ colSpace A` holds without
modification over `ℂ` (`leftNullSpace_orthogonal_colSpace`). Neither point affects Theorem 4.1 or
Corollaries 4.2–4.4, which formulate their hypotheses entirely via `colSpace A` and
`colSpace (conjTranspose A)`.
-/

public section

namespace Papers.arxiv_2007_01816

/-! ### 1. Unit mode tuples, row/column slices, and fundamental tensor subspaces -/

section Subspaces

variable {M N : ℕ} {I : Fin M → ℕ} {J : Fin N → ℕ}

/-- The `M`-fold unit mode-dimension tuple `𝕀_M = (1, …, 1)`. -/
def unitModes (M : ℕ) : Fin M → ℕ := fun _ ↦ 1
/-- Definitional expansion of `unitModes`. -/
theorem unitModes_def (M : ℕ) : unitModes M = fun _ ↦ 1 := by rfl
/-- Every coordinate of `unitModes M` equals `1`. -/
@[simp, grind =] theorem unitModes_apply (M : ℕ) (m : Fin M) : unitModes M m = 1 := by rfl

/-- Canonical multi-index `0` in `(m : Fin M) → Fin (unitModes M m)`. -/
def unitMultiIndex (M : ℕ) : (m : Fin M) → Fin (unitModes M m) :=
  fun m ↦ ⟨0, (unitModes_apply M m).symm ▸ Nat.zero_lt_one⟩
/-- Definitional expansion of `unitMultiIndex`. -/
theorem unitMultiIndex_def (M : ℕ) :
    unitMultiIndex M = fun m ↦ ⟨0, (unitModes_apply M m).symm ▸ Nat.zero_lt_one⟩ := by rfl
/-- Coordinate evaluation of `unitMultiIndex M`. -/
theorem unitMultiIndex_apply (M : ℕ) (m : Fin M) :
    unitMultiIndex M m = ⟨0, (unitModes_apply M m).symm ▸ Nat.zero_lt_one⟩ := by rfl
/-- Underlying natural-number value of `unitMultiIndex M m` is `0`. -/
theorem val_unitMultiIndex_apply (M : ℕ) (m : Fin M) :
    (unitMultiIndex M m : ℕ) = 0 := by rfl
/-- Every multi-index over `unitModes M` equals `unitMultiIndex M`. -/
theorem eq_unitMultiIndex (u : (m : Fin M) → Fin (unitModes M m)) : u = unitMultiIndex M := by
  funext m; exact Fin.ext (Nat.lt_one_iff.mp ((unitModes_apply M m) ▸ (u m).is_lt))
/-- Unique inhabitant structure on multi-indices bounded by `unitModes M`. -/
local instance instUniqueUnitMultiIndex (M : ℕ) :
    Unique ((m : Fin M) → Fin (unitModes M m)) where
  default := unitMultiIndex M
  uniq := eq_unitMultiIndex
/-- Summing over all multi-indices in `unitModes M` evaluates at `unitMultiIndex M`. -/
theorem sum_unitModes {α : Type*} [AddCommMonoid α]
    (f : ((m : Fin M) → Fin (unitModes M m)) → α) :
    (∑ u : (m : Fin M) → Fin (unitModes M m), f u) = f (unitMultiIndex M) := by
  rw [Fintype.sum_unique]; rfl
/-- Extensionality for tensors with `unitModes N` column dimensions via `unitMultiIndex N`. -/
theorem ext_unitModes_right {R : Type*} {x y : EinsteinTensor I (unitModes N) R}
    (h : ∀ i, x.entry i (unitMultiIndex N) = y.entry i (unitMultiIndex N)) : x = y :=
  ext_iff.mpr fun i u ↦ by rw [eq_unitMultiIndex u]; exact h i
/-- Extensionality for tensors with `unitModes M` row dimensions via `unitMultiIndex M`. -/
theorem ext_unitModes_left {R : Type*} {x y : EinsteinTensor (unitModes M) J R}
    (h : ∀ j, x.entry (unitMultiIndex M) j = y.entry (unitMultiIndex M) j) : x = y :=
  ext_iff.mpr fun u j ↦ by rw [eq_unitMultiIndex u]; exact h j
/-- Extensionality for scalar-like tensors with unit row and column mode tuples. -/
theorem ext_unitModes_both {R : Type*} {x y : EinsteinTensor (unitModes M) (unitModes N) R}
    (h : x.entry (unitMultiIndex M) (unitMultiIndex N) =
      y.entry (unitMultiIndex M) (unitMultiIndex N)) : x = y :=
  ext_iff.mpr fun u v ↦ by rw [eq_unitMultiIndex u, eq_unitMultiIndex v]; exact h

/-- The `i`-th row tensor `𝐚_{i₁,…,i_M} ∈ R^{J₁ × ⋯ × J_N × 𝕀_M}` of `A : EinsteinTensor I J R`,
obtained by fixing the row multi-index `i`. -/
def rowTensor {R : Type*} (A : EinsteinTensor I J R) (i : (m : Fin M) → Fin (I m)) :
    EinsteinTensor J (unitModes M) R :=
  ⟨fun j _ ↦ A.entry i j⟩
/-- Definitional expansion of `rowTensor`. -/
theorem rowTensor_def {R : Type*} (A : EinsteinTensor I J R) (i : (m : Fin M) → Fin (I m)) :
    rowTensor A i = ⟨fun j _ ↦ A.entry i j⟩ := by rfl
/-- Entry of `rowTensor A i` at `(j, u)` equals `A.entry i j`. -/
@[simp, grind =] theorem rowTensor_entry {R : Type*} (A : EinsteinTensor I J R)
    (i : (m : Fin M) → Fin (I m)) (j : (n : Fin N) → Fin (J n))
    (u : (m : Fin M) → Fin (unitModes M m)) :
    (rowTensor A i).entry j u = A.entry i j := by rfl

/-- The `j`-th column tensor `𝐚_{j₁,…,j_N} ∈ R^{I₁ × ⋯ × I_M × 𝕀_N}` of
`A : EinsteinTensor I J R`, obtained by fixing the column multi-index `j`. -/
def colTensor {R : Type*} (A : EinsteinTensor I J R) (j : (n : Fin N) → Fin (J n)) :
    EinsteinTensor I (unitModes N) R :=
  ⟨fun i _ ↦ A.entry i j⟩
/-- Definitional expansion of `colTensor`. -/
theorem colTensor_def {R : Type*} (A : EinsteinTensor I J R) (j : (n : Fin N) → Fin (J n)) :
    colTensor A j = ⟨fun i _ ↦ A.entry i j⟩ := by rfl
/-- Entry of `colTensor A j` at `(i, u)` equals `A.entry i j`. -/
@[simp, grind =] theorem colTensor_entry {R : Type*} (A : EinsteinTensor I J R)
    (j : (n : Fin N) → Fin (J n)) (i : (m : Fin M) → Fin (I m))
    (u : (n : Fin N) → Fin (unitModes N n)) :
    (colTensor A j).entry i u = A.entry i j := by rfl
/-- Over a scalar type with trivial star involution, column slices of `conjTranspose A` coincide
with row slices of `A`. -/
theorem colTensor_conjTranspose_of_trivialStar {R : Type*} [Star R] [TrivialStar R]
    (A : EinsteinTensor I J R) (i : (m : Fin M) → Fin (I m)) :
    colTensor (conjTranspose A) i = rowTensor A i := by ext j u; simp
/-- Expanding `einsteinProd A x` for `x : EinsteinTensor J (unitModes N) R` as a linear combination
of the column tensors of `A`. -/
theorem einsteinProd_eq_sum_colTensor {R : Type*} [CommSemiring R]
    (A : EinsteinTensor I J R) (x : EinsteinTensor J (unitModes N) R) :
    einsteinProd A x = ∑ j, x.entry j (unitMultiIndex N) • colTensor A j := by
  refine ext_unitModes_right fun i ↦ ?_
  simp [einsteinProd_entry, mul_comm]

/-- Right null space `𝔑_R(A) = {z ∈ R^{J₁ × ⋯ × J_N × 𝕀_M} : A ⋆_N z = 0}` of a tensor
`A : EinsteinTensor I J R`. -/
def rightNullSpace {R : Type*} [CommSemiring R] (A : EinsteinTensor I J R) :
    Submodule R (EinsteinTensor J (unitModes M) R) where
  carrier := { z | einsteinProd A z = 0 }
  zero_mem' := einsteinProd_zero A
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, einsteinProd_add, ha, hb, add_zero]
  smul_mem' c z hz := by
    rw [Set.mem_ofPred_eq, einsteinProd_smul, hz, smul_zero]
/-- Definitional characterization of the carrier of `rightNullSpace A`. -/
theorem rightNullSpace_def {R : Type*} [CommSemiring R] (A : EinsteinTensor I J R) :
    (rightNullSpace A : Set (EinsteinTensor J (unitModes M) R)) =
      { z | einsteinProd A z = 0 } := by rfl
/-- Membership in `rightNullSpace A` holds if and only if `einsteinProd A z = 0`. -/
@[grind =] theorem mem_rightNullSpace_iff {R : Type*} [CommSemiring R]
    {A : EinsteinTensor I J R} {z : EinsteinTensor J (unitModes M) R} :
    z ∈ rightNullSpace A ↔ einsteinProd A z = 0 := Iff.rfl

/-- Row space `ℜ(A)` of a tensor `A : EinsteinTensor I J R`, spanned over `R` by its row tensors
`rowTensor A i`. -/
def rowSpace {R : Type*} [CommSemiring R] (A : EinsteinTensor I J R) :
    Submodule R (EinsteinTensor J (unitModes M) R) where
  carrier := { y | ∃ x : ((m : Fin M) → Fin (I m)) → R, y = ∑ i, x i • rowTensor A i }
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
    exact ⟨x₁ + x₂, by simp [add_smul, Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro c _ ⟨x, rfl⟩
    exact ⟨c • x, by simp [Finset.smul_sum, smul_smul]⟩
/-- Definitional characterization of the carrier of `rowSpace A`. -/
theorem rowSpace_def {R : Type*} [CommSemiring R] (A : EinsteinTensor I J R) :
    (rowSpace A : Set (EinsteinTensor J (unitModes M) R)) =
      { y | ∃ x : ((m : Fin M) → Fin (I m)) → R, y = ∑ i, x i • rowTensor A i } := by rfl
/-- Membership in `rowSpace A` holds if and only if `y` is an `R`-linear combination of the row
tensors `rowTensor A i`. -/
@[grind =] theorem mem_rowSpace_iff {R : Type*} [CommSemiring R]
    {A : EinsteinTensor I J R} {y : EinsteinTensor J (unitModes M) R} :
    y ∈ rowSpace A ↔ ∃ x : ((m : Fin M) → Fin (I m)) → R, y = ∑ i, x i • rowTensor A i :=
  Iff.rfl
/-- Every row tensor `rowTensor A i` belongs to `rowSpace A`. -/
theorem rowTensor_mem_rowSpace {R : Type*} [CommSemiring R]
    (A : EinsteinTensor I J R) (i : (m : Fin M) → Fin (I m)) :
    rowTensor A i ∈ rowSpace A := by
  classical
  exact ⟨fun i' ↦ if i' = i then 1 else 0, by simp⟩

/-- Left null space `𝔑_L(A) = {z ∈ R^{I₁ × ⋯ × I_M × 𝕀_N} : zᴴ ⋆_M A = 0}` of a tensor
`A : EinsteinTensor I J R`. -/
def leftNullSpace {R : Type*} [CommSemiring R] [StarRing R] (A : EinsteinTensor I J R) :
    Submodule R (EinsteinTensor I (unitModes N) R) where
  carrier := { z | einsteinProd (conjTranspose z) A = 0 }
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, conjTranspose_add, add_einsteinProd, ha, hb, add_zero]
  smul_mem' c z hz := by
    rw [Set.mem_ofPred_eq, conjTranspose_smul, smul_einsteinProd, hz, smul_zero]
/-- Definitional characterization of the carrier of `leftNullSpace A`. -/
theorem leftNullSpace_def {R : Type*} [CommSemiring R] [StarRing R] (A : EinsteinTensor I J R) :
    (leftNullSpace A : Set (EinsteinTensor I (unitModes N) R)) =
      { z | einsteinProd (conjTranspose z) A = 0 } := by rfl
/-- Membership in `leftNullSpace A` holds if and only if `einsteinProd (conjTranspose z) A = 0`. -/
@[grind =] theorem mem_leftNullSpace_iff {R : Type*} [CommSemiring R] [StarRing R]
    {A : EinsteinTensor I J R} {z : EinsteinTensor I (unitModes N) R} :
    z ∈ leftNullSpace A ↔ einsteinProd (conjTranspose z) A = 0 := Iff.rfl
/-- Right null space of `A` coincides with the left null space of `conjTranspose A`. -/
theorem rightNullSpace_eq_leftNullSpace_conjTranspose {R : Type*} [CommSemiring R] [StarRing R]
    (A : EinsteinTensor I J R) :
    rightNullSpace A = leftNullSpace (conjTranspose A) := by
  ext z
  rw [mem_rightNullSpace_iff, mem_leftNullSpace_iff, ← conjTranspose_einsteinProd,
    conjTranspose_eq_zero]

/-- Column space `ℭ(A)` of a tensor `A : EinsteinTensor I J R`, spanned over `R` by its column
tensors `colTensor A j`. -/
def colSpace {R : Type*} [CommSemiring R] (A : EinsteinTensor I J R) :
    Submodule R (EinsteinTensor I (unitModes N) R) where
  carrier := { y | ∃ x : ((n : Fin N) → Fin (J n)) → R, y = ∑ j, x j • colTensor A j }
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
    exact ⟨x₁ + x₂, by simp [add_smul, Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro c _ ⟨x, rfl⟩
    exact ⟨c • x, by simp [Finset.smul_sum, smul_smul]⟩
/-- Definitional characterization of the carrier of `colSpace A`. -/
theorem colSpace_def {R : Type*} [CommSemiring R] (A : EinsteinTensor I J R) :
    (colSpace A : Set (EinsteinTensor I (unitModes N) R)) =
      { y | ∃ x : ((n : Fin N) → Fin (J n)) → R, y = ∑ j, x j • colTensor A j } := by rfl
/-- Membership in `colSpace A` holds if and only if `y` is an `R`-linear combination of the column
tensors `colTensor A j`. -/
@[grind =] theorem mem_colSpace_iff {R : Type*} [CommSemiring R]
    {A : EinsteinTensor I J R} {y : EinsteinTensor I (unitModes N) R} :
    y ∈ colSpace A ↔ ∃ x : ((n : Fin N) → Fin (J n)) → R, y = ∑ j, x j • colTensor A j :=
  Iff.rfl
/-- Every column tensor `colTensor A j` belongs to `colSpace A`. -/
theorem colTensor_mem_colSpace {R : Type*} [CommSemiring R]
    (A : EinsteinTensor I J R) (j : (n : Fin N) → Fin (J n)) :
    colTensor A j ∈ colSpace A := by
  classical
  exact ⟨fun j' ↦ if j' = j then 1 else 0, by simp⟩
/-- A tensor `y` lies in `colSpace A` if and only if `y = einsteinProd A x` for some coefficient
tensor `x : EinsteinTensor J (unitModes N) R`. -/
theorem mem_colSpace_iff_exists_einsteinProd {R : Type*} [CommSemiring R]
    {A : EinsteinTensor I J R} {y : EinsteinTensor I (unitModes N) R} :
    y ∈ colSpace A ↔ ∃ x : EinsteinTensor J (unitModes N) R, y = einsteinProd A x := by
  rw [mem_colSpace_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨⟨fun j _ ↦ x j⟩, (einsteinProd_eq_sum_colTensor A ⟨fun j _ ↦ x j⟩).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨fun j ↦ x.entry j (unitMultiIndex N), einsteinProd_eq_sum_colTensor A x⟩
/-- Over a scalar type with trivial star involution, `rowSpace A` equals
`colSpace (conjTranspose A)`. -/
theorem rowSpace_eq_colSpace_conjTranspose_of_trivialStar {R : Type*}
    [CommSemiring R] [Star R] [TrivialStar R] (A : EinsteinTensor I J R) :
    rowSpace A = colSpace (conjTranspose A) := by
  ext y; simp only [mem_rowSpace_iff, mem_colSpace_iff, colTensor_conjTranspose_of_trivialStar]

/-- Left null space orthogonality: for every `z ∈ leftNullSpace A` and `y ∈ colSpace A`,
`einsteinProd (conjTranspose z) y = 0`. -/
theorem leftNullSpace_orthogonal_colSpace {R : Type*} [CommSemiring R] [StarRing R]
    {A : EinsteinTensor I J R} {z y : EinsteinTensor I (unitModes N) R}
    (hz : z ∈ leftNullSpace A) (hy : y ∈ colSpace A) :
    einsteinProd (conjTranspose z) y = 0 := by
  obtain ⟨x, rfl⟩ := mem_colSpace_iff_exists_einsteinProd.mp hy
  rw [← einsteinProd_assoc, mem_leftNullSpace_iff.mp hz, zero_einsteinProd]
/-- Sesquilinear inner-product orthogonality `tensorInner z y = 0` between `z ∈ leftNullSpace A`
and `y ∈ colSpace A`. -/
theorem tensorInner_eq_zero_of_mem_leftNullSpace_of_mem_colSpace {R : Type*}
    [CommSemiring R] [StarRing R] {A : EinsteinTensor I J R}
    {z y : EinsteinTensor I (unitModes N) R}
    (hz : z ∈ leftNullSpace A) (hy : y ∈ colSpace A) :
    tensorInner z y = 0 := by
  rw [tensorInner_def, leftNullSpace_orthogonal_colSpace hz hy, tensorTrace_zero]
/-- Over any star-semiring (including `ℂ`), the conjugate-row space `colSpace (conjTranspose A)`
is orthogonal to `rightNullSpace A`: `einsteinProd (conjTranspose y) z = 0`. -/
theorem colSpace_conjTranspose_orthogonal_rightNullSpace {R : Type*}
    [CommSemiring R] [StarRing R] {A : EinsteinTensor I J R}
    {y z : EinsteinTensor J (unitModes M) R}
    (hy : y ∈ colSpace (conjTranspose A)) (hz : z ∈ rightNullSpace A) :
    einsteinProd (conjTranspose y) z = 0 := by
  obtain ⟨x, rfl⟩ := mem_colSpace_iff_exists_einsteinProd.mp hy
  rw [conjTranspose_einsteinProd, conjTranspose_conjTranspose, einsteinProd_assoc,
    mem_rightNullSpace_iff.mp hz, einsteinProd_zero]
/-- Sesquilinear inner-product orthogonality `tensorInner y z = 0` for
`y ∈ colSpace (conjTranspose A)` and `z ∈ rightNullSpace A`. -/
theorem tensorInner_eq_zero_of_mem_colSpace_conjTranspose_of_mem_rightNullSpace {R : Type*}
    [CommSemiring R] [StarRing R] {A : EinsteinTensor I J R}
    {y z : EinsteinTensor J (unitModes M) R}
    (hy : y ∈ colSpace (conjTranspose A)) (hz : z ∈ rightNullSpace A) :
    tensorInner y z = 0 := by
  rw [tensorInner_def, colSpace_conjTranspose_orthogonal_rightNullSpace hy hz, tensorTrace_zero]
/-- Over scalars with trivial star involution (such as `ℝ`), every `y ∈ rowSpace A` and
`z ∈ rightNullSpace A` satisfy `einsteinProd (conjTranspose y) z = 0`. -/
theorem rowSpace_orthogonal_rightNullSpace_of_trivialStar {R : Type*}
    [CommSemiring R] [StarRing R] [TrivialStar R] {A : EinsteinTensor I J R}
    {y z : EinsteinTensor J (unitModes M) R}
    (hy : y ∈ rowSpace A) (hz : z ∈ rightNullSpace A) :
    einsteinProd (conjTranspose y) z = 0 := by
  rw [rowSpace_eq_colSpace_conjTranspose_of_trivialStar] at hy
  exact colSpace_conjTranspose_orthogonal_rightNullSpace hy hz

/-- Complex counterexample showing that without scalar conjugation, `rowSpace A` is not orthogonal
under `(y, z) ↦ einsteinProd (conjTranspose y) z` to `rightNullSpace A` over `ℂ`: for
`A = [1, i]`, the single row slice `y = [1, i]` lies in both `rowSpace A` and `rightNullSpace A`
(`A ⋆ y = 1 + i² = 0`), while `yᴴ ⋆ y = 1 + (-i) i = 2 ≠ 0`. -/
theorem exists_rowSpace_not_orthogonal_rightNullSpace_complex :
    ∃ (A : EinsteinTensor (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 2) ℂ)
      (y z : EinsteinTensor (fun _ : Fin 1 ↦ 2) (unitModes 1) ℂ),
      y ∈ rowSpace A ∧ z ∈ rightNullSpace A ∧ z ≠ 0 ∧
        einsteinProd (conjTranspose y) z ≠ 0 := by
  let A : EinsteinTensor (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 2) ℂ :=
    ⟨fun _ j ↦ if (j 0 : ℕ) = 0 then 1 else Complex.I⟩
  let i₀ : Fin 1 → Fin 1 := fun _ ↦ ⟨0, Nat.zero_lt_one⟩
  let y : EinsteinTensor (fun _ : Fin 1 ↦ 2) (unitModes 1) ℂ := rowTensor A i₀
  refine ⟨A, y, y, rowTensor_mem_rowSpace A i₀, ?_, ?_, ?_⟩
  · rw [mem_rightNullSpace_iff]
    refine ext_unitModes_right fun i ↦ ?_
    rw [einsteinProd_entry, zero_entry, ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp,
      Fin.sum_univ_two]
    simp [A, y]
  · intro hy0
    have h0 := congrArg (fun T ↦ T.entry (fun _ ↦ 0) (unitMultiIndex 1)) hy0
    simp [y, A] at h0
  · intro hprod
    have h0 := congrArg (fun T ↦ T.entry (unitMultiIndex 1) (unitMultiIndex 1)) hprod
    rw [einsteinProd_entry, zero_entry, ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp,
      Fin.sum_univ_two] at h0
    simp [y, A] at h0

end Subspaces

/-! ### 2. Column-space membership, orthogonality, and canonical projection decomposition -/

section ColSpaceDecomp

variable {M N K : ℕ} {I : Fin M → ℕ} {J : Fin N → ℕ} {L : Fin K → ℕ}

/-- Every column slice of `X : EinsteinTensor I L R` (with independent column mode tuple `L`)
belongs to the column space `colSpace A` of `A : EinsteinTensor I J R`. -/
def ColsInColSpace {R : Type*} [CommSemiring R]
    (A : EinsteinTensor I J R) (X : EinsteinTensor I L R) : Prop :=
  ∀ l : (k : Fin K) → Fin (L k),
    (⟨fun i _ ↦ X.entry i l⟩ : EinsteinTensor I (unitModes N) R) ∈ colSpace A
/-- Definitional expansion of `ColsInColSpace`. -/
theorem colsInColSpace_def {R : Type*} [CommSemiring R]
    (A : EinsteinTensor I J R) (X : EinsteinTensor I L R) :
    ColsInColSpace A X ↔
      ∀ l : (k : Fin K) → Fin (L k),
        (⟨fun i _ ↦ X.entry i l⟩ : EinsteinTensor I (unitModes N) R) ∈ colSpace A := Iff.rfl

/-- Every column slice of `Y : EinsteinTensor I L R` is orthogonal to `colSpace A`. -/
def ColsOrthogonalToColSpace {R : Type*} [CommSemiring R] [StarRing R]
    (A : EinsteinTensor I J R) (Y : EinsteinTensor I L R) : Prop :=
  ∀ y ∈ colSpace A, ∀ l : (k : Fin K) → Fin (L k),
    einsteinProd (conjTranspose y)
      (⟨fun i _ ↦ Y.entry i l⟩ : EinsteinTensor I (unitModes N) R) = 0
/-- Definitional expansion of `ColsOrthogonalToColSpace`. -/
theorem colsOrthogonalToColSpace_def {R : Type*} [CommSemiring R] [StarRing R]
    (A : EinsteinTensor I J R) (Y : EinsteinTensor I L R) :
    ColsOrthogonalToColSpace A Y ↔
      ∀ y ∈ colSpace A, ∀ l : (k : Fin K) → Fin (L k),
        einsteinProd (conjTranspose y)
          (⟨fun i _ ↦ Y.entry i l⟩ : EinsteinTensor I (unitModes N) R) = 0 := Iff.rfl

/-- The zero tensor has all column slices in `colSpace A`. -/
@[simp] theorem colsInColSpace_zero {R : Type*} [CommSemiring R] (A : EinsteinTensor I J R) :
    ColsInColSpace A (0 : EinsteinTensor I L R) :=
  fun _ ↦ (colSpace A).zero_mem
/-- The zero tensor has all column slices orthogonal to `colSpace A`. -/
@[simp] theorem colsOrthogonalToColSpace_zero {R : Type*} [CommSemiring R] [StarRing R]
    (A : EinsteinTensor I J R) :
    ColsOrthogonalToColSpace A (0 : EinsteinTensor I L R) :=
  fun y _ _ ↦ einsteinProd_zero (conjTranspose y)
/-- `A` itself has all column slices in `colSpace A`. -/
theorem colsInColSpace_self {R : Type*} [CommSemiring R] (A : EinsteinTensor I J R) :
    ColsInColSpace A A :=
  fun j ↦ colTensor_mem_colSpace A j
/-- `ColsInColSpace A` is closed under addition. -/
theorem ColsInColSpace.add {R : Type*} [CommSemiring R] {A : EinsteinTensor I J R}
    {X₁ X₂ : EinsteinTensor I L R} (h₁ : ColsInColSpace A X₁) (h₂ : ColsInColSpace A X₂) :
    ColsInColSpace A (X₁ + X₂) :=
  fun l ↦ (colSpace A).add_mem (h₁ l) (h₂ l)
/-- `ColsInColSpace A` is closed under scalar multiplication. -/
theorem ColsInColSpace.smul {R : Type*} [CommSemiring R] {A : EinsteinTensor I J R}
    {X : EinsteinTensor I L R} (c : R) (h : ColsInColSpace A X) :
    ColsInColSpace A (c • X) :=
  fun l ↦ (colSpace A).smul_mem c (h l)
/-- `ColsInColSpace A` is closed under negation over a commutative ring. -/
theorem ColsInColSpace.neg {R : Type*} [CommRing R] {A : EinsteinTensor I J R}
    {X : EinsteinTensor I L R} (h : ColsInColSpace A X) :
    ColsInColSpace A (-X) :=
  fun l ↦ (colSpace A).neg_mem (h l)
/-- `ColsInColSpace A` is closed under subtraction over a commutative ring. -/
theorem ColsInColSpace.sub {R : Type*} [CommRing R] {A : EinsteinTensor I J R}
    {X₁ X₂ : EinsteinTensor I L R} (h₁ : ColsInColSpace A X₁) (h₂ : ColsInColSpace A X₂) :
    ColsInColSpace A (X₁ - X₂) :=
  fun l ↦ (colSpace A).sub_mem (h₁ l) (h₂ l)

/-- `ColsInColSpace A X` holds if and only if `X` factors as `einsteinProd A W` for some tensor
`W : EinsteinTensor J L R`. -/
theorem colsInColSpace_iff_exists_einsteinProd {R : Type*} [CommSemiring R]
    {A : EinsteinTensor I J R} {X : EinsteinTensor I L R} :
    ColsInColSpace A X ↔ ∃ W : EinsteinTensor J L R, X = einsteinProd A W := by
  classical
  rw [colsInColSpace_def]
  refine ⟨?_, ?_⟩
  · intro h
    have hex : ∀ l, ∃ w : EinsteinTensor J (unitModes N) R,
        (⟨fun i _ ↦ X.entry i l⟩ : EinsteinTensor I (unitModes N) R) = einsteinProd A w :=
      fun l ↦ mem_colSpace_iff_exists_einsteinProd.mp (h l)
    choose w hw using hex
    refine ⟨⟨fun j l ↦ (w l).entry j (unitMultiIndex N)⟩, ?_⟩
    ext i l
    have hwl := congrArg (fun T ↦ T.entry i (unitMultiIndex N)) (hw l)
    simpa only [mk_entry, einsteinProd_entry] using hwl
  · rintro ⟨W, rfl⟩ l
    refine mem_colSpace_iff_exists_einsteinProd.mpr ⟨⟨fun j _ ↦ W.entry j l⟩, ?_⟩
    ext i u; simp [einsteinProd_entry]
/-- Right-multiplying `A` by any compatible tensor `W` produces columns in `colSpace A`. -/
theorem colsInColSpace_einsteinProd_right {R : Type*} [CommSemiring R]
    (A : EinsteinTensor I J R) (W : EinsteinTensor J L R) :
    ColsInColSpace A (einsteinProd A W) :=
  colsInColSpace_iff_exists_einsteinProd.mpr ⟨W, rfl⟩

/-- `ColsOrthogonalToColSpace A Y` holds if and only if every column slice of `Y` lies in
`leftNullSpace A`. -/
theorem colsOrthogonalToColSpace_iff_mem_leftNullSpace {R : Type*} [CommSemiring R] [StarRing R]
    {A : EinsteinTensor I J R} {Y : EinsteinTensor I L R} :
    ColsOrthogonalToColSpace A Y ↔
      ∀ l : (k : Fin K) → Fin (L k),
        (⟨fun i _ ↦ Y.entry i l⟩ : EinsteinTensor I (unitModes N) R) ∈ leftNullSpace A := by
  rw [colsOrthogonalToColSpace_def]
  refine ⟨?_, ?_⟩
  · intro h l
    rw [mem_leftNullSpace_iff]
    refine ext_unitModes_left fun j ↦ ?_
    have hj := h (colTensor A j) (colTensor_mem_colSpace A j) l
    have hj' : einsteinProd
        (conjTranspose (⟨fun i _ ↦ Y.entry i l⟩ : EinsteinTensor I (unitModes N) R))
        (colTensor A j) = 0 := by
      simpa only [conjTranspose_einsteinProd, conjTranspose_conjTranspose, conjTranspose_zero]
        using congrArg conjTranspose hj
    have heval := congrArg (fun T ↦ T.entry (unitMultiIndex N) (unitMultiIndex N)) hj'
    simpa only [einsteinProd_entry, conjTranspose_entry, mk_entry, colTensor_entry, zero_entry]
      using heval
  · intro h y hy l
    have hz := leftNullSpace_orthogonal_colSpace (h l) hy
    simpa only [conjTranspose_einsteinProd, conjTranspose_conjTranspose, conjTranspose_zero]
      using congrArg conjTranspose hz
/-- `ColsOrthogonalToColSpace A Y` holds if and only if `einsteinProd (conjTranspose Y) A = 0`. -/
theorem colsOrthogonalToColSpace_iff_conjTranspose_einsteinProd_eq_zero {R : Type*}
    [CommSemiring R] [StarRing R] {A : EinsteinTensor I J R} {Y : EinsteinTensor I L R} :
    ColsOrthogonalToColSpace A Y ↔ einsteinProd (conjTranspose Y) A = 0 := by
  rw [colsOrthogonalToColSpace_iff_mem_leftNullSpace]
  refine ⟨?_, ?_⟩
  · intro h; ext l j
    have hl := congrArg (fun T ↦ T.entry (unitMultiIndex N) j) (mem_leftNullSpace_iff.mp (h l))
    simpa only [einsteinProd_entry, conjTranspose_entry, mk_entry, zero_entry] using hl
  · intro h l
    rw [mem_leftNullSpace_iff]
    refine ext_unitModes_left fun j ↦ ?_
    have hl := congrArg (fun T ↦ T.entry l j) h
    simpa only [einsteinProd_entry, conjTranspose_entry, mk_entry, zero_entry] using hl
/-- `ColsOrthogonalToColSpace A Y` holds if and only if `einsteinProd (conjTranspose A) Y = 0`. -/
theorem colsOrthogonalToColSpace_iff_einsteinProd_conjTranspose_eq_zero {R : Type*}
    [CommSemiring R] [StarRing R] {A : EinsteinTensor I J R} {Y : EinsteinTensor I L R} :
    ColsOrthogonalToColSpace A Y ↔ einsteinProd (conjTranspose A) Y = 0 := by
  rw [colsOrthogonalToColSpace_iff_conjTranspose_einsteinProd_eq_zero, ← conjTranspose_eq_zero,
    conjTranspose_einsteinProd, conjTranspose_conjTranspose]
/-- If `Y` has columns orthogonal to `colSpace A`, then `Yᴴ ⋆_M A = 0`. -/
theorem ColsOrthogonalToColSpace.conjTranspose_einsteinProd_eq_zero {R : Type*}
    [CommSemiring R] [StarRing R] {A : EinsteinTensor I J R} {Y : EinsteinTensor I L R}
    (h : ColsOrthogonalToColSpace A Y) :
    einsteinProd (conjTranspose Y) A = 0 :=
  colsOrthogonalToColSpace_iff_conjTranspose_einsteinProd_eq_zero.mp h
/-- If `Y` has columns orthogonal to `colSpace A`, then `Aᴴ ⋆_M Y = 0`. -/
theorem ColsOrthogonalToColSpace.einsteinProd_conjTranspose_eq_zero {R : Type*}
    [CommSemiring R] [StarRing R] {A : EinsteinTensor I J R} {Y : EinsteinTensor I L R}
    (h : ColsOrthogonalToColSpace A Y) :
    einsteinProd (conjTranspose A) Y = 0 :=
  colsOrthogonalToColSpace_iff_einsteinProd_conjTranspose_eq_zero.mp h
/-- If `Y₂` has columns orthogonal to `colSpace (conjTranspose A)`, then `A ⋆_N Y₂ = 0`. -/
theorem ColsOrthogonalToColSpace.einsteinProd_eq_zero_of_conjTranspose {R : Type*}
    [CommSemiring R] [StarRing R] {A : EinsteinTensor I J R} {Y₂ : EinsteinTensor J L R}
    (h : ColsOrthogonalToColSpace (conjTranspose A) Y₂) :
    einsteinProd A Y₂ = 0 := by
  simpa only [conjTranspose_conjTranspose] using h.einsteinProd_conjTranspose_eq_zero

/-- `ColsOrthogonalToColSpace A` is closed under addition. -/
theorem ColsOrthogonalToColSpace.add {R : Type*} [CommSemiring R] [StarRing R]
    {A : EinsteinTensor I J R} {Y₁ Y₂ : EinsteinTensor I L R}
    (h₁ : ColsOrthogonalToColSpace A Y₁) (h₂ : ColsOrthogonalToColSpace A Y₂) :
    ColsOrthogonalToColSpace A (Y₁ + Y₂) := by
  rw [colsOrthogonalToColSpace_iff_einsteinProd_conjTranspose_eq_zero, einsteinProd_add,
    h₁.einsteinProd_conjTranspose_eq_zero, h₂.einsteinProd_conjTranspose_eq_zero, add_zero]
/-- `ColsOrthogonalToColSpace A` is closed under scalar multiplication. -/
theorem ColsOrthogonalToColSpace.smul {R : Type*} [CommSemiring R] [StarRing R]
    {A : EinsteinTensor I J R} {Y : EinsteinTensor I L R} (c : R)
    (h : ColsOrthogonalToColSpace A Y) :
    ColsOrthogonalToColSpace A (c • Y) := by
  rw [colsOrthogonalToColSpace_iff_einsteinProd_conjTranspose_eq_zero, einsteinProd_smul,
    h.einsteinProd_conjTranspose_eq_zero, smul_zero]
/-- `ColsOrthogonalToColSpace A` is closed under negation over a commutative star-ring. -/
theorem ColsOrthogonalToColSpace.neg {R : Type*} [CommRing R] [StarRing R]
    {A : EinsteinTensor I J R} {Y : EinsteinTensor I L R} (h : ColsOrthogonalToColSpace A Y) :
    ColsOrthogonalToColSpace A (-Y) := by
  rw [colsOrthogonalToColSpace_iff_einsteinProd_conjTranspose_eq_zero, einsteinProd_neg,
    h.einsteinProd_conjTranspose_eq_zero, neg_zero]
/-- `ColsOrthogonalToColSpace A` is closed under subtraction over a commutative star-ring. -/
theorem ColsOrthogonalToColSpace.sub {R : Type*} [CommRing R] [StarRing R]
    {A : EinsteinTensor I J R} {Y₁ Y₂ : EinsteinTensor I L R}
    (h₁ : ColsOrthogonalToColSpace A Y₁) (h₂ : ColsOrthogonalToColSpace A Y₂) :
    ColsOrthogonalToColSpace A (Y₁ - Y₂) := by
  rw [colsOrthogonalToColSpace_iff_einsteinProd_conjTranspose_eq_zero, einsteinProd_sub,
    h₁.einsteinProd_conjTranspose_eq_zero, h₂.einsteinProd_conjTranspose_eq_zero, sub_zero]

/-- Mutual orthogonality `Xᴴ ⋆_M Y = 0` when `ColsInColSpace A X` and
`ColsOrthogonalToColSpace A Y`. -/
theorem ColsInColSpace.conjTranspose_einsteinProd_eq_zero {K₂ : ℕ} {L₂ : Fin K₂ → ℕ}
    {R : Type*} [CommSemiring R] [StarRing R]
    {A : EinsteinTensor I J R} {X : EinsteinTensor I L R} {Y : EinsteinTensor I L₂ R}
    (hX : ColsInColSpace A X) (hY : ColsOrthogonalToColSpace A Y) :
    einsteinProd (conjTranspose X) Y = 0 := by
  obtain ⟨W, rfl⟩ := colsInColSpace_iff_exists_einsteinProd.mp hX
  rw [conjTranspose_einsteinProd, einsteinProd_assoc, hY.einsteinProd_conjTranspose_eq_zero,
    einsteinProd_zero]
/-- Symmetric mutual orthogonality `Yᴴ ⋆_M X = 0` when `ColsOrthogonalToColSpace A Y` and
`ColsInColSpace A X`. -/
theorem ColsOrthogonalToColSpace.conjTranspose_einsteinProd_of_colsInColSpace {K₂ : ℕ}
    {L₂ : Fin K₂ → ℕ} {R : Type*} [CommSemiring R] [StarRing R]
    {A : EinsteinTensor I J R} {Y : EinsteinTensor I L R} {X : EinsteinTensor I L₂ R}
    (hY : ColsOrthogonalToColSpace A Y) (hX : ColsInColSpace A X) :
    einsteinProd (conjTranspose Y) X = 0 := by
  apply conjTranspose_injective
  rw [conjTranspose_einsteinProd, conjTranspose_conjTranspose, conjTranspose_zero]
  exact hX.conjTranspose_einsteinProd_eq_zero hY

section RCLikeColSpace

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Over `RCLike` scalars, `ColsInColSpace A X` holds if and only if `(A ⋆ A†) ⋆ X = X`. -/
theorem colsInColSpace_iff_einsteinProd_mpInv {A : EinsteinTensor I J 𝕜}
    {X : EinsteinTensor I L 𝕜} :
    ColsInColSpace A X ↔ einsteinProd (einsteinProd A (mpInv A)) X = X := by
  rw [colsInColSpace_iff_exists_einsteinProd]
  refine ⟨?_, ?_⟩
  · rintro ⟨W, rfl⟩; rw [← einsteinProd_assoc, einsteinProd_mpInv_einsteinProd]
  · intro h; exact ⟨einsteinProd (mpInv A) X, h.symm.trans (einsteinProd_assoc A (mpInv A) X)⟩
/-- Left projector invariance `(A ⋆ A†) ⋆ X = X` for `X` with columns in `colSpace A`. -/
theorem ColsInColSpace.einsteinProd_mpInv_eq {A : EinsteinTensor I J 𝕜}
    {X : EinsteinTensor I L 𝕜} (hX : ColsInColSpace A X) :
    einsteinProd (einsteinProd A (mpInv A)) X = X :=
  colsInColSpace_iff_einsteinProd_mpInv.mp hX
/-- The left projector of `conjTranspose A` coincides with the right projector `A† ⋆ A` of `A`. -/
theorem einsteinProd_conjTranspose_mpInv_conjTranspose (A : EinsteinTensor I J 𝕜) :
    einsteinProd (conjTranspose A) (mpInv (conjTranspose A)) = einsteinProd (mpInv A) A := by
  rw [← conjTranspose_mpInv, ← conjTranspose_einsteinProd, conjTranspose_mpInv_einsteinProd]
/-- Right projector invariance `(A† ⋆ A) ⋆ X₂ = X₂` when `ColsInColSpace (conjTranspose A) X₂`. -/
theorem ColsInColSpace.mpInv_einsteinProd_self_eq {A : EinsteinTensor I J 𝕜}
    {X₂ : EinsteinTensor J L 𝕜} (hX₂ : ColsInColSpace (conjTranspose A) X₂) :
    einsteinProd (einsteinProd (mpInv A) A) X₂ = X₂ := by
  rw [← einsteinProd_conjTranspose_mpInv_conjTranspose]; exact hX₂.einsteinProd_mpInv_eq
/-- Right projector invariance `X₂ᴴ ⋆ (A† ⋆ A) = X₂ᴴ` when
`ColsInColSpace (conjTranspose A) X₂`. -/
theorem ColsInColSpace.conjTranspose_einsteinProd_mpInv_eq {A : EinsteinTensor I J 𝕜}
    {X₂ : EinsteinTensor J L 𝕜} (hX₂ : ColsInColSpace (conjTranspose A) X₂) :
    einsteinProd (conjTranspose X₂) (einsteinProd (mpInv A) A) = conjTranspose X₂ := by
  calc einsteinProd (conjTranspose X₂) (einsteinProd (mpInv A) A)
      = einsteinProd (conjTranspose X₂) (conjTranspose (einsteinProd (mpInv A) A)) := by
          rw [conjTranspose_mpInv_einsteinProd]
    _ = conjTranspose (einsteinProd (einsteinProd (mpInv A) A) X₂) :=
          (conjTranspose_einsteinProd _ X₂).symm
    _ = conjTranspose X₂ := by rw [hX₂.mpInv_einsteinProd_self_eq]
/-- If `Y` has columns orthogonal to `colSpace A`, then `mpInv A ⋆_M Y = 0`. -/
theorem ColsOrthogonalToColSpace.mpInv_einsteinProd_eq_zero {A : EinsteinTensor I J 𝕜}
    {Y : EinsteinTensor I L 𝕜} (hY : ColsOrthogonalToColSpace A Y) :
    einsteinProd (mpInv A) Y = 0 := by
  rw [mpInv_eq_mpInv_conjTranspose_einsteinProd_self, einsteinProd_assoc,
    hY.einsteinProd_conjTranspose_eq_zero, einsteinProd_zero]
/-- If `Y₂` has columns orthogonal to `colSpace (conjTranspose A)`, then `Y₂ᴴ ⋆_N mpInv A = 0`. -/
theorem ColsOrthogonalToColSpace.conjTranspose_einsteinProd_mpInv_eq_zero
    {A : EinsteinTensor I J 𝕜} {Y₂ : EinsteinTensor J L 𝕜}
    (hY₂ : ColsOrthogonalToColSpace (conjTranspose A) Y₂) :
    einsteinProd (conjTranspose Y₂) (mpInv A) = 0 := by
  have h := congrArg conjTranspose hY₂.mpInv_einsteinProd_eq_zero
  rwa [conjTranspose_einsteinProd, conjTranspose_zero, ← conjTranspose_mpInv,
    conjTranspose_conjTranspose] at h

/-- Orthogonal projection `(A ⋆ A†) ⋆ U` of `U` onto `colSpace A`. -/
noncomputable def colSpaceProj (A : EinsteinTensor I J 𝕜) (U : EinsteinTensor I L 𝕜) :
    EinsteinTensor I L 𝕜 :=
  einsteinProd (einsteinProd A (mpInv A)) U
/-- Definitional expansion of `colSpaceProj`. -/
theorem colSpaceProj_def (A : EinsteinTensor I J 𝕜) (U : EinsteinTensor I L 𝕜) :
    colSpaceProj A U = einsteinProd (einsteinProd A (mpInv A)) U := by rfl
/-- Orthogonal-complement component `U - (A ⋆ A†) ⋆ U` of `U` relative to `colSpace A`. -/
noncomputable def colSpaceOrth (A : EinsteinTensor I J 𝕜) (U : EinsteinTensor I L 𝕜) :
    EinsteinTensor I L 𝕜 :=
  U - colSpaceProj A U
/-- Definitional expansion of `colSpaceOrth`. -/
theorem colSpaceOrth_def (A : EinsteinTensor I J 𝕜) (U : EinsteinTensor I L 𝕜) :
    colSpaceOrth A U = U - colSpaceProj A U := by rfl
/-- Expanded formula `colSpaceOrth A U = U - (A ⋆ A†) ⋆ U`. -/
theorem colSpaceOrth_eq_sub (A : EinsteinTensor I J 𝕜) (U : EinsteinTensor I L 𝕜) :
    colSpaceOrth A U = U - einsteinProd (einsteinProd A (mpInv A)) U := by rfl
/-- Projection of the zero tensor onto `colSpace A` is zero. -/
@[simp, grind =] theorem colSpaceProj_zero (A : EinsteinTensor I J 𝕜) :
    colSpaceProj A (0 : EinsteinTensor I L 𝕜) = 0 := by
  rw [colSpaceProj_def, einsteinProd_zero]
/-- Orthogonal complement component of the zero tensor is zero. -/
@[simp, grind =] theorem colSpaceOrth_zero (A : EinsteinTensor I J 𝕜) :
    colSpaceOrth A (0 : EinsteinTensor I L 𝕜) = 0 := by
  rw [colSpaceOrth_def, colSpaceProj_zero, sub_zero]
/-- Additive decomposition `colSpaceProj A U + colSpaceOrth A U = U`. -/
theorem colSpaceProj_add_colSpaceOrth (A : EinsteinTensor I J 𝕜) (U : EinsteinTensor I L 𝕜) :
    colSpaceProj A U + colSpaceOrth A U = U := by
  rw [colSpaceOrth_def, add_sub_cancel]
/-- `colSpaceProj A U` has all column slices in `colSpace A`. -/
theorem colsInColSpace_colSpaceProj (A : EinsteinTensor I J 𝕜) (U : EinsteinTensor I L 𝕜) :
    ColsInColSpace A (colSpaceProj A U) := by
  rw [colSpaceProj_def, einsteinProd_assoc]
  exact colsInColSpace_einsteinProd_right A (einsteinProd (mpInv A) U)
/-- `colSpaceOrth A U` has all column slices orthogonal to `colSpace A`. -/
theorem colsOrthogonalToColSpace_colSpaceOrth (A : EinsteinTensor I J 𝕜)
    (U : EinsteinTensor I L 𝕜) :
    ColsOrthogonalToColSpace A (colSpaceOrth A U) := by
  rw [colsOrthogonalToColSpace_iff_einsteinProd_conjTranspose_eq_zero, colSpaceOrth_eq_sub,
    einsteinProd_sub, ← einsteinProd_assoc, ← einsteinProd_assoc,
    conjTranspose_einsteinProd_self_einsteinProd_mpInv, sub_self]
/-- Uniqueness of the `colSpace A` component in `U = X + Y`. -/
theorem eq_colSpaceProj_of_decomp {A : EinsteinTensor I J 𝕜} {U X Y : EinsteinTensor I L 𝕜}
    (hU : U = X + Y) (hX : ColsInColSpace A X) (hY : ColsOrthogonalToColSpace A Y) :
    X = colSpaceProj A U := by
  rw [colSpaceProj_def, hU, einsteinProd_add, hX.einsteinProd_mpInv_eq, einsteinProd_assoc,
    hY.mpInv_einsteinProd_eq_zero, einsteinProd_zero, add_zero]
/-- Uniqueness of the orthogonal-complement component in `U = X + Y`. -/
theorem eq_colSpaceOrth_of_decomp {A : EinsteinTensor I J 𝕜} {U X Y : EinsteinTensor I L 𝕜}
    (hU : U = X + Y) (hX : ColsInColSpace A X) (hY : ColsOrthogonalToColSpace A Y) :
    Y = colSpaceOrth A U := by
  have hXeq := eq_colSpaceProj_of_decomp hU hX hY
  rw [colSpaceOrth_def, ← hXeq, hU, add_sub_cancel_left]
/-- Every rectangular tensor `U : EinsteinTensor I L 𝕜` decomposes uniquely as `U = X + Y` with
`ColsInColSpace A X` and `ColsOrthogonalToColSpace A Y`. -/
theorem existsUnique_colSpace_decomp (A : EinsteinTensor I J 𝕜) (U : EinsteinTensor I L 𝕜) :
    ∃! XY : EinsteinTensor I L 𝕜 × EinsteinTensor I L 𝕜,
      U = XY.1 + XY.2 ∧ ColsInColSpace A XY.1 ∧ ColsOrthogonalToColSpace A XY.2 := by
  refine ⟨(colSpaceProj A U, colSpaceOrth A U),
    ⟨(colSpaceProj_add_colSpaceOrth A U).symm,
      colsInColSpace_colSpaceProj A U, colsOrthogonalToColSpace_colSpaceOrth A U⟩, ?_⟩
  rintro ⟨X, Y⟩ ⟨hU, hX, hY⟩
  exact Prod.ext (eq_colSpaceProj_of_decomp hU hX hY) (eq_colSpaceOrth_of_decomp hU hX hY)

end RCLikeColSpace

end ColSpaceDecomp

/-! ### 3. Auxiliary orthogonal-component tensor `E = Y ⋆ (Yᴴ ⋆ Y)†` -/

section AuxTensorE

variable {M N K : ℕ} {I : Fin M → ℕ} {J : Fin N → ℕ} {L : Fin K → ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Auxiliary tensor `E = Y ⋆_K (Yᴴ ⋆_M Y)†` associated with an orthogonal update component `Y`. -/
noncomputable def auxTensorE (Y : EinsteinTensor I L 𝕜) : EinsteinTensor I L 𝕜 :=
  einsteinProd Y (mpInv (einsteinProd (conjTranspose Y) Y))
/-- Definitional expansion of `auxTensorE`. -/
theorem auxTensorE_def (Y : EinsteinTensor I L 𝕜) :
    auxTensorE Y = einsteinProd Y (mpInv (einsteinProd (conjTranspose Y) Y)) := by rfl
/-- Universal identification `auxTensorE Y = conjTranspose (mpInv Y)`. -/
theorem auxTensorE_eq_conjTranspose_mpInv (Y : EinsteinTensor I L 𝕜) :
    auxTensorE Y = conjTranspose (mpInv Y) := by
  rw [auxTensorE_def, einsteinProd_self_mpInv_conjTranspose_einsteinProd_self]
/-- Conjugate transpose of `auxTensorE Y` recovers `mpInv Y`. -/
theorem conjTranspose_auxTensorE (Y : EinsteinTensor I L 𝕜) :
    conjTranspose (auxTensorE Y) = mpInv Y := by
  rw [auxTensorE_eq_conjTranspose_mpInv, conjTranspose_conjTranspose]
/-- `auxTensorE` of the zero tensor is zero. -/
@[simp, grind =] theorem auxTensorE_zero : auxTensorE (0 : EinsteinTensor I L 𝕜) = 0 := by
  rw [auxTensorE_eq_conjTranspose_mpInv, mpInv_zero, conjTranspose_zero]
/-- The projector `Y ⋆ Eᴴ` equals `Y ⋆ Y†` and is Hermitian. -/
theorem isHermitianTensor_einsteinProd_conjTranspose_auxTensorE (Y : EinsteinTensor I L 𝕜) :
    IsHermitianTensor (einsteinProd Y (conjTranspose (auxTensorE Y))) := by
  rw [conjTranspose_auxTensorE]; exact isHermitianTensor_einsteinProd_mpInv Y
/-- `E ⋆ Yᴴ` coincides with `Y ⋆ Eᴴ` (`= Y ⋆ Y†`). -/
theorem auxTensorE_einsteinProd_conjTranspose_eq (Y : EinsteinTensor I L 𝕜) :
    einsteinProd (auxTensorE Y) (conjTranspose Y) =
      einsteinProd Y (conjTranspose (auxTensorE Y)) := by
  rw [auxTensorE_eq_conjTranspose_mpInv, conjTranspose_conjTranspose, ← conjTranspose_einsteinProd,
    conjTranspose_einsteinProd_mpInv]
/-- The projector `E ⋆ Yᴴ` is Hermitian. -/
theorem isHermitianTensor_auxTensorE_einsteinProd_conjTranspose (Y : EinsteinTensor I L 𝕜) :
    IsHermitianTensor (einsteinProd (auxTensorE Y) (conjTranspose Y)) := by
  rw [auxTensorE_einsteinProd_conjTranspose_eq]
  exact isHermitianTensor_einsteinProd_conjTranspose_auxTensorE Y
/-- Universal Penrose-type absorption `(Y ⋆ Eᴴ) ⋆ Y = Y`. -/
theorem einsteinProd_conjTranspose_auxTensorE_self (Y : EinsteinTensor I L 𝕜) :
    einsteinProd (einsteinProd Y (conjTranspose (auxTensorE Y))) Y = Y := by
  rw [conjTranspose_auxTensorE, einsteinProd_mpInv_einsteinProd]
/-- Universal Penrose-type absorption `(E ⋆ Yᴴ) ⋆ E = E`. -/
theorem auxTensorE_einsteinProd_conjTranspose_auxTensorE (Y : EinsteinTensor I L 𝕜) :
    einsteinProd (einsteinProd (auxTensorE Y) (conjTranspose Y)) (auxTensorE Y) = auxTensorE Y := by
  rw [auxTensorE_eq_conjTranspose_mpInv, ← conjTranspose_einsteinProd,
    ← conjTranspose_einsteinProd, ← einsteinProd_assoc, mpInv_einsteinProd_mpInv]

/-- Left annihilation `E₁ᴴ ⋆ A = 0` when `ColsOrthogonalToColSpace A Y₁`. -/
theorem ColsOrthogonalToColSpace.conjTranspose_auxTensorE_einsteinProd_eq_zero
    {A : EinsteinTensor I J 𝕜} {Y₁ : EinsteinTensor I L 𝕜}
    (hY₁ : ColsOrthogonalToColSpace A Y₁) :
    einsteinProd (conjTranspose (auxTensorE Y₁)) A = 0 := by
  rw [auxTensorE_def, conjTranspose_einsteinProd, einsteinProd_assoc,
    hY₁.conjTranspose_einsteinProd_eq_zero, einsteinProd_zero]
/-- Annihilation `E₁ᴴ ⋆ X₁ = 0` when `ColsInColSpace A X₁` and
`ColsOrthogonalToColSpace A Y₁`. -/
theorem ColsOrthogonalToColSpace.conjTranspose_auxTensorE_einsteinProd_of_colsInColSpace
    {K' : ℕ} {L' : Fin K' → ℕ} {A : EinsteinTensor I J 𝕜}
    {Y₁ : EinsteinTensor I L 𝕜} {X₁ : EinsteinTensor I L' 𝕜}
    (hY₁ : ColsOrthogonalToColSpace A Y₁) (hX₁ : ColsInColSpace A X₁) :
    einsteinProd (conjTranspose (auxTensorE Y₁)) X₁ = 0 := by
  obtain ⟨W, rfl⟩ := colsInColSpace_iff_exists_einsteinProd.mp hX₁
  rw [← einsteinProd_assoc, hY₁.conjTranspose_auxTensorE_einsteinProd_eq_zero, zero_einsteinProd]
/-- Right annihilation `A ⋆ E₂ = 0` when `ColsOrthogonalToColSpace (conjTranspose A) Y₂`. -/
theorem ColsOrthogonalToColSpace.einsteinProd_auxTensorE_eq_zero_of_conjTranspose
    {A : EinsteinTensor I J 𝕜} {Y₂ : EinsteinTensor J L 𝕜}
    (hY₂ : ColsOrthogonalToColSpace (conjTranspose A) Y₂) :
    einsteinProd A (auxTensorE Y₂) = 0 := by
  rw [auxTensorE_def, ← einsteinProd_assoc, hY₂.einsteinProd_eq_zero_of_conjTranspose,
    zero_einsteinProd]
/-- Mutual annihilation `X₂ᴴ ⋆ E₂ = 0` when `ColsInColSpace (conjTranspose A) X₂` and
`ColsOrthogonalToColSpace (conjTranspose A) Y₂`. -/
theorem ColsOrthogonalToColSpace.conjTranspose_einsteinProd_auxTensorE_eq_zero
    {K' : ℕ} {L' : Fin K' → ℕ} {A : EinsteinTensor I J 𝕜}
    {Y₂ : EinsteinTensor J L 𝕜} {X₂ : EinsteinTensor J L' 𝕜}
    (hY₂ : ColsOrthogonalToColSpace (conjTranspose A) Y₂)
    (hX₂ : ColsInColSpace (conjTranspose A) X₂) :
    einsteinProd (conjTranspose X₂) (auxTensorE Y₂) = 0 := by
  rw [auxTensorE_def, ← einsteinProd_assoc, hX₂.conjTranspose_einsteinProd_eq_zero hY₂,
    zero_einsteinProd]

/-- When `Yᴴ ⋆ Y` is invertible, `auxTensorE Y` reduces to `Y ⋆ (Yᴴ ⋆ Y)⁻¹`. -/
theorem auxTensorE_eq_einsteinProd_tensorInv {Y : EinsteinTensor I L 𝕜}
    (hYY : IsInvertibleTensor (einsteinProd (conjTranspose Y) Y)) :
    auxTensorE Y = einsteinProd Y (tensorInv (einsteinProd (conjTranspose Y) Y)) := by
  rw [auxTensorE_def, hYY.mpInv_eq_tensorInv]
/-- When `Yᴴ ⋆ Y` is invertible, `Eᴴ ⋆ Y` equals the identity tensor `identityTensor L 𝕜`. -/
theorem einsteinProd_conjTranspose_auxTensorE_eq_identity {Y : EinsteinTensor I L 𝕜}
    (hYY : IsInvertibleTensor (einsteinProd (conjTranspose Y) Y)) :
    einsteinProd (conjTranspose (auxTensorE Y)) Y = identityTensor L 𝕜 := by
  rw [auxTensorE_eq_einsteinProd_tensorInv hYY, conjTranspose_einsteinProd,
    (isHermitianTensor_conjTranspose_einsteinProd_self Y).tensorInv.eq, einsteinProd_assoc,
    hYY.tensorInv_einsteinProd]
/-- When `Yᴴ ⋆ Y` is invertible, `Yᴴ ⋆ E` equals the identity tensor `identityTensor L 𝕜`. -/
theorem einsteinProd_conjTranspose_self_auxTensorE_eq_identity {Y : EinsteinTensor I L 𝕜}
    (hYY : IsInvertibleTensor (einsteinProd (conjTranspose Y) Y)) :
    einsteinProd (conjTranspose Y) (auxTensorE Y) = identityTensor L 𝕜 := by
  rw [auxTensorE_eq_einsteinProd_tensorInv hYY, ← einsteinProd_assoc, hYY.einsteinProd_tensorInv]

end AuxTensorE

/-! ### 4. Sherman–Morrison–Woodbury identity for Moore–Penrose inverse tensors -/

section MoorePenroseWoodbury

variable {M N K : ℕ} {I : Fin M → ℕ} {J : Fin N → ℕ} {L : Fin K → ℕ}

/-- The Moore–Penrose Sherman–Morrison–Woodbury candidate tensor
`A† - E₂ ⋆ X₂ᴴ ⋆ A† - A† ⋆ X₁ ⋆ E₁ᴴ + E₂ ⋆ (B† + X₂ᴴ ⋆ A† ⋆ X₁) ⋆ E₁ᴴ`,
where `E_i = auxTensorE Y_i`. -/
noncomputable def mpWoodburyFormula {𝕜 : Type*} [RCLike 𝕜]
    (A : EinsteinTensor I J 𝕜) (B : EinsteinTensor L L 𝕜)
    (X₁ Y₁ : EinsteinTensor I L 𝕜) (X₂ Y₂ : EinsteinTensor J L 𝕜) :
    EinsteinTensor J I 𝕜 :=
  mpInv A -
    einsteinProd (auxTensorE Y₂) (einsteinProd (conjTranspose X₂) (mpInv A)) -
    einsteinProd (mpInv A) (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) +
    einsteinProd (auxTensorE Y₂)
      (einsteinProd (mpInv B + einsteinProd (conjTranspose X₂) (einsteinProd (mpInv A) X₁))
        (conjTranspose (auxTensorE Y₁)))
/-- Definitional expansion of `mpWoodburyFormula`. -/
theorem mpWoodburyFormula_def {𝕜 : Type*} [RCLike 𝕜]
    (A : EinsteinTensor I J 𝕜) (B : EinsteinTensor L L 𝕜)
    (X₁ Y₁ : EinsteinTensor I L 𝕜) (X₂ Y₂ : EinsteinTensor J L 𝕜) :
    mpWoodburyFormula A B X₁ Y₁ X₂ Y₂ =
      mpInv A -
        einsteinProd (auxTensorE Y₂) (einsteinProd (conjTranspose X₂) (mpInv A)) -
        einsteinProd (mpInv A) (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) +
        einsteinProd (auxTensorE Y₂)
          (einsteinProd (mpInv B + einsteinProd (conjTranspose X₂) (einsteinProd (mpInv A) X₁))
            (conjTranspose (auxTensorE Y₁))) := by rfl

/-- Left projector decomposition `(A + U ⋆ B ⋆ V) ⋆ T = A ⋆ A† + Y₁ ⋆ E₁ᴴ` for the candidate
Moore–Penrose inverse `T = mpWoodburyFormula A B X₁ Y₁ X₂ Y₂`. -/
theorem einsteinProd_mpWoodburyFormula_eq {𝕜 : Type*} [RCLike 𝕜]
    {A : EinsteinTensor I J 𝕜} {B : EinsteinTensor L L 𝕜}
    {U X₁ Y₁ : EinsteinTensor I L 𝕜} {V : EinsteinTensor L J 𝕜} {X₂ Y₂ : EinsteinTensor J L 𝕜}
    (hU : U = X₁ + Y₁) (hX₁ : ColsInColSpace A X₁)
    (hV : conjTranspose V = X₂ + Y₂)
    (hX₂ : ColsInColSpace (conjTranspose A) X₂)
    (hY₂ : ColsOrthogonalToColSpace (conjTranspose A) Y₂)
    (h41 : einsteinProd (einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂))
      (auxTensorE Y₂)) (mpInv B)) (conjTranspose (auxTensorE Y₁)) = conjTranspose (auxTensorE Y₁))
    (h42 : einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂)) (auxTensorE Y₂))
      (conjTranspose X₂) = einsteinProd B (conjTranspose X₂)) :
    einsteinProd (A + einsteinProd U (einsteinProd B V))
      (mpWoodburyFormula A B X₁ Y₁ X₂ Y₂) =
      einsteinProd A (mpInv A) + einsteinProd Y₁ (conjTranspose (auxTensorE Y₁)) := by
  set T := mpWoodburyFormula A B X₁ Y₁ X₂ Y₂ with hT_def
  have hAE₂ : einsteinProd A (auxTensorE Y₂) = 0 :=
    hY₂.einsteinProd_auxTensorE_eq_zero_of_conjTranspose
  have hX₂E₂ : einsteinProd (conjTranspose X₂) (auxTensorE Y₂) = 0 :=
    hY₂.conjTranspose_einsteinProd_auxTensorE_eq_zero hX₂
  have hY₂A : einsteinProd (conjTranspose Y₂) (mpInv A) = 0 :=
    hY₂.conjTranspose_einsteinProd_mpInv_eq_zero
  have hAT : einsteinProd A T =
      einsteinProd A (mpInv A) - einsteinProd X₁ (conjTranspose (auxTensorE Y₁)) := by
    rw [hT_def, mpWoodburyFormula_def, einsteinProd_add, einsteinProd_sub, einsteinProd_sub,
      ← einsteinProd_assoc A (auxTensorE Y₂), hAE₂, zero_einsteinProd, sub_zero,
      ← einsteinProd_assoc A (auxTensorE Y₂), hAE₂, zero_einsteinProd, add_zero,
      ← einsteinProd_assoc A (mpInv A), ← einsteinProd_assoc (einsteinProd A (mpInv A)) X₁,
      hX₁.einsteinProd_mpInv_eq]
  have hX₂T : einsteinProd (conjTranspose X₂) T =
      einsteinProd (conjTranspose X₂) (mpInv A) -
        einsteinProd (conjTranspose X₂)
          (einsteinProd (mpInv A) (einsteinProd X₁ (conjTranspose (auxTensorE Y₁)))) := by
    rw [hT_def, mpWoodburyFormula_def, einsteinProd_add, einsteinProd_sub, einsteinProd_sub,
      ← einsteinProd_assoc (conjTranspose X₂) (auxTensorE Y₂), hX₂E₂, zero_einsteinProd, sub_zero,
      ← einsteinProd_assoc (conjTranspose X₂) (auxTensorE Y₂), hX₂E₂, zero_einsteinProd, add_zero]
  have hY₂T : einsteinProd (conjTranspose Y₂) T =
      -einsteinProd (einsteinProd (conjTranspose Y₂) (auxTensorE Y₂))
          (einsteinProd (conjTranspose X₂) (mpInv A)) +
        einsteinProd (einsteinProd (conjTranspose Y₂) (auxTensorE Y₂))
          (einsteinProd (mpInv B) (conjTranspose (auxTensorE Y₁))) +
        einsteinProd (einsteinProd (conjTranspose Y₂) (auxTensorE Y₂))
          (einsteinProd (einsteinProd (conjTranspose X₂) (einsteinProd (mpInv A) X₁))
            (conjTranspose (auxTensorE Y₁))) := by
    simp only [hT_def, mpWoodburyFormula_def, einsteinProd_add, einsteinProd_sub, add_einsteinProd,
      ← einsteinProd_assoc, hY₂A, zero_einsteinProd, zero_sub, sub_zero]
    abel
  have hBV : V = conjTranspose X₂ + conjTranspose Y₂ := by
    have h := congrArg conjTranspose hV
    rwa [conjTranspose_conjTranspose, conjTranspose_add] at h
  have hBVT : einsteinProd B (einsteinProd V T) = conjTranspose (auxTensorE Y₁) := by
    rw [hBV, add_einsteinProd, einsteinProd_add, hX₂T, hY₂T, einsteinProd_sub,
      einsteinProd_add, einsteinProd_add, einsteinProd_neg]
    have ht1 : einsteinProd B
        (einsteinProd (einsteinProd (conjTranspose Y₂) (auxTensorE Y₂))
          (einsteinProd (conjTranspose X₂) (mpInv A))) =
        einsteinProd B (einsteinProd (conjTranspose X₂) (mpInv A)) := by
      calc einsteinProd B
            (einsteinProd (einsteinProd (conjTranspose Y₂) (auxTensorE Y₂))
              (einsteinProd (conjTranspose X₂) (mpInv A)))
          = einsteinProd
              (einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂)) (auxTensorE Y₂))
                (conjTranspose X₂))
              (mpInv A) := by simp only [einsteinProd_assoc]
        _ = einsteinProd B (einsteinProd (conjTranspose X₂) (mpInv A)) := by
              rw [h42, einsteinProd_assoc]
    have ht2 : einsteinProd B
        (einsteinProd (einsteinProd (conjTranspose Y₂) (auxTensorE Y₂))
          (einsteinProd (mpInv B) (conjTranspose (auxTensorE Y₁)))) =
        conjTranspose (auxTensorE Y₁) := by
      calc einsteinProd B
            (einsteinProd (einsteinProd (conjTranspose Y₂) (auxTensorE Y₂))
              (einsteinProd (mpInv B) (conjTranspose (auxTensorE Y₁))))
          = einsteinProd
              (einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂)) (auxTensorE Y₂))
                (mpInv B))
              (conjTranspose (auxTensorE Y₁)) := by simp only [einsteinProd_assoc]
        _ = conjTranspose (auxTensorE Y₁) := h41
    have ht3 : einsteinProd B
        (einsteinProd (einsteinProd (conjTranspose Y₂) (auxTensorE Y₂))
          (einsteinProd (einsteinProd (conjTranspose X₂) (einsteinProd (mpInv A) X₁))
            (conjTranspose (auxTensorE Y₁)))) =
        einsteinProd B
          (einsteinProd (conjTranspose X₂)
            (einsteinProd (mpInv A) (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))))) := by
      calc einsteinProd B
            (einsteinProd (einsteinProd (conjTranspose Y₂) (auxTensorE Y₂))
              (einsteinProd (einsteinProd (conjTranspose X₂) (einsteinProd (mpInv A) X₁))
                (conjTranspose (auxTensorE Y₁))))
          = einsteinProd
              (einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂)) (auxTensorE Y₂))
                (conjTranspose X₂))
              (einsteinProd (mpInv A) (einsteinProd X₁ (conjTranspose (auxTensorE Y₁)))) := by
                simp only [einsteinProd_assoc]
        _ = einsteinProd B
              (einsteinProd (conjTranspose X₂)
                (einsteinProd (mpInv A) (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))))) := by
              rw [h42, einsteinProd_assoc]
    rw [ht1, ht2, ht3]
    abel
  rw [add_einsteinProd, hAT, einsteinProd_assoc U (einsteinProd B V) T,
    einsteinProd_assoc B V T, hBVT, hU, add_einsteinProd]
  abel

/-- Right projector decomposition `T ⋆ (A + U ⋆ B ⋆ V) = A† ⋆ A + E₂ ⋆ Y₂ᴴ` for the candidate
Moore–Penrose inverse `T = mpWoodburyFormula A B X₁ Y₁ X₂ Y₂`. -/
theorem mpWoodburyFormula_einsteinProd_eq {𝕜 : Type*} [RCLike 𝕜]
    {A : EinsteinTensor I J 𝕜} {B : EinsteinTensor L L 𝕜}
    {U X₁ Y₁ : EinsteinTensor I L 𝕜} {V : EinsteinTensor L J 𝕜} {X₂ Y₂ : EinsteinTensor J L 𝕜}
    (hU : U = X₁ + Y₁)
    (hX₁ : ColsInColSpace A X₁) (hY₁ : ColsOrthogonalToColSpace A Y₁)
    (hV : conjTranspose V = X₂ + Y₂) (hX₂ : ColsInColSpace (conjTranspose A) X₂)
    (h31 : einsteinProd (einsteinProd (einsteinProd (einsteinProd (auxTensorE Y₂) (mpInv B))
      (conjTranspose (auxTensorE Y₁))) Y₁) B = auxTensorE Y₂)
    (h32 : einsteinProd (einsteinProd (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) Y₁) B =
      einsteinProd X₁ B) :
    einsteinProd (mpWoodburyFormula A B X₁ Y₁ X₂ Y₂)
      (A + einsteinProd U (einsteinProd B V)) =
      einsteinProd (mpInv A) A + einsteinProd (auxTensorE Y₂) (conjTranspose Y₂) := by
  set T := mpWoodburyFormula A B X₁ Y₁ X₂ Y₂ with hT_def
  have hE₁A : einsteinProd (conjTranspose (auxTensorE Y₁)) A = 0 :=
    hY₁.conjTranspose_auxTensorE_einsteinProd_eq_zero
  have hE₁X₁ : einsteinProd (conjTranspose (auxTensorE Y₁)) X₁ = 0 :=
    hY₁.conjTranspose_auxTensorE_einsteinProd_of_colsInColSpace hX₁
  have hAY₁ : einsteinProd (mpInv A) Y₁ = 0 := hY₁.mpInv_einsteinProd_eq_zero
  have hTA : einsteinProd T A =
      einsteinProd (mpInv A) A - einsteinProd (auxTensorE Y₂) (conjTranspose X₂) := by
    simp only [hT_def, mpWoodburyFormula_def, add_einsteinProd, sub_einsteinProd,
      einsteinProd_assoc, hE₁A, einsteinProd_zero, sub_zero, add_zero,
      hX₂.conjTranspose_einsteinProd_mpInv_eq]
  have hTX₁ : einsteinProd T X₁ =
      einsteinProd (mpInv A) X₁ -
        einsteinProd (auxTensorE Y₂)
          (einsteinProd (conjTranspose X₂) (einsteinProd (mpInv A) X₁)) := by
    simp only [hT_def, mpWoodburyFormula_def, add_einsteinProd, sub_einsteinProd,
      einsteinProd_assoc, hE₁X₁, einsteinProd_zero, sub_zero, add_zero]
  have hTY₁ : einsteinProd T Y₁ =
      -einsteinProd (mpInv A)
          (einsteinProd (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) Y₁) +
        einsteinProd (einsteinProd (einsteinProd (auxTensorE Y₂) (mpInv B))
          (conjTranspose (auxTensorE Y₁))) Y₁ +
        einsteinProd (auxTensorE Y₂)
          (einsteinProd (conjTranspose X₂)
            (einsteinProd (mpInv A)
              (einsteinProd (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) Y₁))) := by
    simp only [hT_def, mpWoodburyFormula_def, add_einsteinProd, sub_einsteinProd, einsteinProd_add,
      einsteinProd_assoc, hAY₁, einsteinProd_zero, sub_zero, zero_sub]
    abel
  have hTUB : einsteinProd (einsteinProd T U) B = auxTensorE Y₂ := by
    rw [hU, einsteinProd_add, add_einsteinProd, hTX₁, hTY₁, sub_einsteinProd, add_einsteinProd,
      add_einsteinProd, neg_einsteinProd]
    have hs1 : einsteinProd
        (einsteinProd (mpInv A)
          (einsteinProd (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) Y₁)) B =
        einsteinProd (einsteinProd (mpInv A) X₁) B := by
      calc einsteinProd
            (einsteinProd (mpInv A)
              (einsteinProd (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) Y₁)) B
          = einsteinProd (mpInv A)
              (einsteinProd
                (einsteinProd (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) Y₁) B) :=
              einsteinProd_assoc _ _ _
        _ = einsteinProd (einsteinProd (mpInv A) X₁) B := by rw [h32, ← einsteinProd_assoc]
    have hs2 : einsteinProd
        (einsteinProd (auxTensorE Y₂)
          (einsteinProd (conjTranspose X₂)
            (einsteinProd (mpInv A)
              (einsteinProd (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) Y₁)))) B =
        einsteinProd
          (einsteinProd (auxTensorE Y₂)
            (einsteinProd (conjTranspose X₂) (einsteinProd (mpInv A) X₁))) B := by
      calc einsteinProd
            (einsteinProd (auxTensorE Y₂)
              (einsteinProd (conjTranspose X₂)
                (einsteinProd (mpInv A)
                  (einsteinProd (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) Y₁)))) B
          = einsteinProd (auxTensorE Y₂)
              (einsteinProd (conjTranspose X₂)
                (einsteinProd (mpInv A)
                  (einsteinProd
                    (einsteinProd (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) Y₁)
                    B))) := by simp only [einsteinProd_assoc]
        _ = einsteinProd (auxTensorE Y₂)
              (einsteinProd (conjTranspose X₂)
                (einsteinProd (mpInv A) (einsteinProd X₁ B))) := by rw [h32]
        _ = einsteinProd
              (einsteinProd (auxTensorE Y₂)
                (einsteinProd (conjTranspose X₂) (einsteinProd (mpInv A) X₁))) B := by
              simp only [einsteinProd_assoc]
    rw [hs1, h31, hs2]
    abel
  have hBV : V = conjTranspose X₂ + conjTranspose Y₂ := by
    have h := congrArg conjTranspose hV
    rwa [conjTranspose_conjTranspose, conjTranspose_add] at h
  rw [einsteinProd_add, hTA, ← einsteinProd_assoc T U (einsteinProd B V),
    ← einsteinProd_assoc (einsteinProd T U) B V, hTUB, hBV, einsteinProd_add]
  abel

/-- **Sherman–Morrison–Woodbury identity for Moore–Penrose inverse tensors** over `RCLike` scalars:
given `U = X₁ + Y₁` and `Vᴴ = X₂ + Y₂` decomposed along `colSpace A` and
`colSpace (conjTranspose A)` and satisfying the mixed cancellation conditions for `B` and
`E_i = auxTensorE Y_i`, the Moore–Penrose inverse `(A + U ⋆ B ⋆ V)†` equals
`mpWoodburyFormula A B X₁ Y₁ X₂ Y₂`. -/
theorem mpInv_add_einsteinProd_woodbury {𝕜 : Type*} [RCLike 𝕜]
    {A : EinsteinTensor I J 𝕜} {B : EinsteinTensor L L 𝕜}
    {U X₁ Y₁ : EinsteinTensor I L 𝕜} {V : EinsteinTensor L J 𝕜} {X₂ Y₂ : EinsteinTensor J L 𝕜}
    (hU : U = X₁ + Y₁) (hX₁ : ColsInColSpace A X₁) (hY₁ : ColsOrthogonalToColSpace A Y₁)
    (hV : conjTranspose V = X₂ + Y₂)
    (hX₂ : ColsInColSpace (conjTranspose A) X₂)
    (hY₂ : ColsOrthogonalToColSpace (conjTranspose A) Y₂)
    (h31 : einsteinProd (einsteinProd (einsteinProd (einsteinProd (auxTensorE Y₂) (mpInv B))
      (conjTranspose (auxTensorE Y₁))) Y₁) B = auxTensorE Y₂)
    (h32 : einsteinProd (einsteinProd (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) Y₁) B =
      einsteinProd X₁ B)
    (h33 : einsteinProd (einsteinProd Y₁ (conjTranspose (auxTensorE Y₁))) Y₁ = Y₁)
    (h41 : einsteinProd (einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂))
      (auxTensorE Y₂)) (mpInv B)) (conjTranspose (auxTensorE Y₁)) = conjTranspose (auxTensorE Y₁))
    (h42 : einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂)) (auxTensorE Y₂))
      (conjTranspose X₂) = einsteinProd B (conjTranspose X₂))
    (h43 : einsteinProd (einsteinProd (auxTensorE Y₂) (conjTranspose Y₂)) (auxTensorE Y₂) =
      auxTensorE Y₂) :
    mpInv (A + einsteinProd U (einsteinProd B V)) =
      mpInv A -
        einsteinProd (auxTensorE Y₂) (einsteinProd (conjTranspose X₂) (mpInv A)) -
        einsteinProd (mpInv A) (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) +
        einsteinProd (auxTensorE Y₂)
          (einsteinProd (mpInv B + einsteinProd (conjTranspose X₂) (einsteinProd (mpInv A) X₁))
            (conjTranspose (auxTensorE Y₁))) := by
  rw [← mpWoodburyFormula_def, mpInv_eq_iff_isMoorePenroseTensor, isMoorePenroseTensor_def]
  set S := A + einsteinProd U (einsteinProd B V)
  set T := mpWoodburyFormula A B X₁ Y₁ X₂ Y₂ with hT_def
  have hST : einsteinProd S T =
      einsteinProd A (mpInv A) + einsteinProd Y₁ (conjTranspose (auxTensorE Y₁)) :=
    einsteinProd_mpWoodburyFormula_eq hU hX₁ hV hX₂ hY₂ h41 h42
  have hTS : einsteinProd T S =
      einsteinProd (mpInv A) A + einsteinProd (auxTensorE Y₂) (conjTranspose Y₂) :=
    mpWoodburyFormula_einsteinProd_eq hU hX₁ hY₁ hV hX₂ h31 h32
  have hP3 : conjTranspose (einsteinProd S T) = einsteinProd S T := by
    rw [hST]
    exact ((isHermitianTensor_einsteinProd_mpInv A).add
      (isHermitianTensor_einsteinProd_conjTranspose_auxTensorE Y₁)).eq
  have hP4 : conjTranspose (einsteinProd T S) = einsteinProd T S := by
    rw [hTS]
    exact ((isHermitianTensor_mpInv_einsteinProd A).add
      (isHermitianTensor_auxTensorE_einsteinProd_conjTranspose Y₂)).eq
  have hP1 : einsteinProd (einsteinProd S T) S = S := by
    rw [hST, einsteinProd_add]
    have hSA : einsteinProd (einsteinProd A (mpInv A) +
          einsteinProd Y₁ (conjTranspose (auxTensorE Y₁))) A = A := by
      rw [add_einsteinProd, einsteinProd_mpInv_einsteinProd, einsteinProd_assoc,
        hY₁.conjTranspose_auxTensorE_einsteinProd_eq_zero, einsteinProd_zero, add_zero]
    have hSU : einsteinProd (einsteinProd A (mpInv A) +
          einsteinProd Y₁ (conjTranspose (auxTensorE Y₁))) U = U := by
      rw [hU, einsteinProd_add, add_einsteinProd, add_einsteinProd, hX₁.einsteinProd_mpInv_eq,
        einsteinProd_assoc Y₁ _ X₁,
        hY₁.conjTranspose_auxTensorE_einsteinProd_of_colsInColSpace hX₁, einsteinProd_zero,
        add_zero, einsteinProd_assoc A (mpInv A) Y₁, hY₁.mpInv_einsteinProd_eq_zero,
        einsteinProd_zero, zero_add, h33]
    rw [hSA, ← einsteinProd_assoc _ U (einsteinProd B V), hSU]
  have hP2 : einsteinProd (einsteinProd T S) T = T := by
    set P := einsteinProd (mpInv A) A + einsteinProd (auxTensorE Y₂) (conjTranspose Y₂)
    have hPA : einsteinProd P (mpInv A) = mpInv A := by
      rw [add_einsteinProd, mpInv_einsteinProd_mpInv, einsteinProd_assoc,
        hY₂.conjTranspose_einsteinProd_mpInv_eq_zero, einsteinProd_zero, add_zero]
    have hPE₂ : einsteinProd P (auxTensorE Y₂) = auxTensorE Y₂ := by
      rw [add_einsteinProd, einsteinProd_assoc,
        hY₂.einsteinProd_auxTensorE_eq_zero_of_conjTranspose, einsteinProd_zero, zero_add, h43]
    rw [hTS]
    change einsteinProd P T = T
    rw [hT_def, mpWoodburyFormula_def, einsteinProd_add, einsteinProd_sub, einsteinProd_sub, hPA,
      ← einsteinProd_assoc P (auxTensorE Y₂), hPE₂,
      ← einsteinProd_assoc P (mpInv A), hPA,
      ← einsteinProd_assoc P (auxTensorE Y₂), hPE₂]
  exact ⟨hP1, hP2, hP3, hP4⟩

/-- Complex-scalar specialization of `mpInv_add_einsteinProd_woodbury`. -/
theorem mpInv_add_einsteinProd_woodbury_complex
    {A : EinsteinTensor I J ℂ} {B : EinsteinTensor L L ℂ}
    {U X₁ Y₁ : EinsteinTensor I L ℂ} {V : EinsteinTensor L J ℂ} {X₂ Y₂ : EinsteinTensor J L ℂ}
    (hU : U = X₁ + Y₁) (hX₁ : ColsInColSpace A X₁) (hY₁ : ColsOrthogonalToColSpace A Y₁)
    (hV : conjTranspose V = X₂ + Y₂)
    (hX₂ : ColsInColSpace (conjTranspose A) X₂)
    (hY₂ : ColsOrthogonalToColSpace (conjTranspose A) Y₂)
    (h31 : einsteinProd (einsteinProd (einsteinProd (einsteinProd (auxTensorE Y₂) (mpInv B))
      (conjTranspose (auxTensorE Y₁))) Y₁) B = auxTensorE Y₂)
    (h32 : einsteinProd (einsteinProd (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) Y₁) B =
      einsteinProd X₁ B)
    (h33 : einsteinProd (einsteinProd Y₁ (conjTranspose (auxTensorE Y₁))) Y₁ = Y₁)
    (h41 : einsteinProd (einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂))
      (auxTensorE Y₂)) (mpInv B)) (conjTranspose (auxTensorE Y₁)) = conjTranspose (auxTensorE Y₁))
    (h42 : einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂)) (auxTensorE Y₂))
      (conjTranspose X₂) = einsteinProd B (conjTranspose X₂))
    (h43 : einsteinProd (einsteinProd (auxTensorE Y₂) (conjTranspose Y₂)) (auxTensorE Y₂) =
      auxTensorE Y₂) :
    mpInv (A + einsteinProd U (einsteinProd B V)) =
      mpInv A -
        einsteinProd (auxTensorE Y₂) (einsteinProd (conjTranspose X₂) (mpInv A)) -
        einsteinProd (mpInv A) (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) +
        einsteinProd (auxTensorE Y₂)
          (einsteinProd (mpInv B + einsteinProd (conjTranspose X₂) (einsteinProd (mpInv A) X₁))
            (conjTranspose (auxTensorE Y₁))) :=
  mpInv_add_einsteinProd_woodbury hU hX₁ hY₁ hV hX₂ hY₂ h31 h32 h33 h41 h42 h43

/-! ### 5. Specializations: invertible Gram factors, zero projections, and Hermitian updates -/

/-- Moore–Penrose Sherman–Morrison–Woodbury identity when `B`, `Y₁ᴴ ⋆ Y₁`, and `Y₂ᴴ ⋆ Y₂` are
invertible tensors, expressed via `auxTensorE`. -/
theorem mpInv_add_einsteinProd_woodbury_of_isInvertible {𝕜 : Type*} [RCLike 𝕜]
    {A : EinsteinTensor I J 𝕜} {B : EinsteinTensor L L 𝕜}
    {U X₁ Y₁ : EinsteinTensor I L 𝕜} {V : EinsteinTensor L J 𝕜} {X₂ Y₂ : EinsteinTensor J L 𝕜}
    (hB : IsInvertibleTensor B)
    (hU : U = X₁ + Y₁) (hX₁ : ColsInColSpace A X₁) (hY₁ : ColsOrthogonalToColSpace A Y₁)
    (hV : conjTranspose V = X₂ + Y₂)
    (hX₂ : ColsInColSpace (conjTranspose A) X₂)
    (hY₂ : ColsOrthogonalToColSpace (conjTranspose A) Y₂)
    (hY₁Y₁ : IsInvertibleTensor (einsteinProd (conjTranspose Y₁) Y₁))
    (hY₂Y₂ : IsInvertibleTensor (einsteinProd (conjTranspose Y₂) Y₂)) :
    mpInv (A + einsteinProd U (einsteinProd B V)) =
      mpInv A -
        einsteinProd (auxTensorE Y₂) (einsteinProd (conjTranspose X₂) (mpInv A)) -
        einsteinProd (mpInv A) (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) +
        einsteinProd (auxTensorE Y₂)
          (einsteinProd (mpInv B + einsteinProd (conjTranspose X₂) (einsteinProd (mpInv A) X₁))
            (conjTranspose (auxTensorE Y₁))) := by
  have hE₁Y₁ : einsteinProd (conjTranspose (auxTensorE Y₁)) Y₁ = identityTensor L 𝕜 :=
    einsteinProd_conjTranspose_auxTensorE_eq_identity hY₁Y₁
  have hY₂E₂ : einsteinProd (conjTranspose Y₂) (auxTensorE Y₂) = identityTensor L 𝕜 :=
    einsteinProd_conjTranspose_self_auxTensorE_eq_identity hY₂Y₂
  have h31 : einsteinProd (einsteinProd (einsteinProd (einsteinProd (auxTensorE Y₂) (mpInv B))
      (conjTranspose (auxTensorE Y₁))) Y₁) B = auxTensorE Y₂ := by
    rw [einsteinProd_assoc (einsteinProd (auxTensorE Y₂) (mpInv B)) _ Y₁, hE₁Y₁,
      einsteinProd_identityTensor, einsteinProd_assoc, hB.mpInv_eq_tensorInv,
      hB.tensorInv_einsteinProd, einsteinProd_identityTensor]
  have h32 : einsteinProd (einsteinProd (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) Y₁) B =
      einsteinProd X₁ B := by
    rw [einsteinProd_assoc X₁ _ Y₁, hE₁Y₁, einsteinProd_identityTensor]
  have h33 : einsteinProd (einsteinProd Y₁ (conjTranspose (auxTensorE Y₁))) Y₁ = Y₁ := by
    rw [einsteinProd_assoc, hE₁Y₁, einsteinProd_identityTensor]
  have h41 : einsteinProd (einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂))
      (auxTensorE Y₂)) (mpInv B)) (conjTranspose (auxTensorE Y₁)) =
      conjTranspose (auxTensorE Y₁) := by
    rw [einsteinProd_assoc B (conjTranspose Y₂) (auxTensorE Y₂), hY₂E₂,
      einsteinProd_identityTensor, hB.mpInv_eq_tensorInv, hB.einsteinProd_tensorInv,
      identityTensor_einsteinProd]
  have h42 : einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂)) (auxTensorE Y₂))
      (conjTranspose X₂) = einsteinProd B (conjTranspose X₂) := by
    rw [einsteinProd_assoc B (conjTranspose Y₂) (auxTensorE Y₂), hY₂E₂,
      einsteinProd_identityTensor]
  have h43 : einsteinProd (einsteinProd (auxTensorE Y₂) (conjTranspose Y₂)) (auxTensorE Y₂) =
      auxTensorE Y₂ := by
    rw [einsteinProd_assoc, hY₂E₂, einsteinProd_identityTensor]
  exact mpInv_add_einsteinProd_woodbury hU hX₁ hY₁ hV hX₂ hY₂ h31 h32 h33 h41 h42 h43

/-- Complex-scalar specialization of `mpInv_add_einsteinProd_woodbury_of_isInvertible`. -/
theorem mpInv_add_einsteinProd_woodbury_of_isInvertible_complex
    {A : EinsteinTensor I J ℂ} {B : EinsteinTensor L L ℂ}
    {U X₁ Y₁ : EinsteinTensor I L ℂ} {V : EinsteinTensor L J ℂ} {X₂ Y₂ : EinsteinTensor J L ℂ}
    (hB : IsInvertibleTensor B)
    (hU : U = X₁ + Y₁) (hX₁ : ColsInColSpace A X₁) (hY₁ : ColsOrthogonalToColSpace A Y₁)
    (hV : conjTranspose V = X₂ + Y₂)
    (hX₂ : ColsInColSpace (conjTranspose A) X₂)
    (hY₂ : ColsOrthogonalToColSpace (conjTranspose A) Y₂)
    (hY₁Y₁ : IsInvertibleTensor (einsteinProd (conjTranspose Y₁) Y₁))
    (hY₂Y₂ : IsInvertibleTensor (einsteinProd (conjTranspose Y₂) Y₂)) :
    mpInv (A + einsteinProd U (einsteinProd B V)) =
      mpInv A -
        einsteinProd (auxTensorE Y₂) (einsteinProd (conjTranspose X₂) (mpInv A)) -
        einsteinProd (mpInv A) (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) +
        einsteinProd (auxTensorE Y₂)
          (einsteinProd (mpInv B + einsteinProd (conjTranspose X₂) (einsteinProd (mpInv A) X₁))
            (conjTranspose (auxTensorE Y₁))) :=
  mpInv_add_einsteinProd_woodbury_of_isInvertible hB hU hX₁ hY₁ hV hX₂ hY₂ hY₁Y₁ hY₂Y₂

/-- Explicit `tensorInv` form of the Moore–Penrose Sherman–Morrison–Woodbury identity when `B`,
`Y₁ᴴ ⋆ Y₁`, and `Y₂ᴴ ⋆ Y₂` are invertible tensors, with
`E_i = einsteinProd Y_i (tensorInv (einsteinProd (conjTranspose Y_i) Y_i))`. -/
theorem mpInv_add_einsteinProd_woodbury_tensorInv_of_isInvertible {𝕜 : Type*} [RCLike 𝕜]
    {A : EinsteinTensor I J 𝕜} {B : EinsteinTensor L L 𝕜}
    {U X₁ Y₁ : EinsteinTensor I L 𝕜} {V : EinsteinTensor L J 𝕜} {X₂ Y₂ : EinsteinTensor J L 𝕜}
    (hB : IsInvertibleTensor B)
    (hU : U = X₁ + Y₁) (hX₁ : ColsInColSpace A X₁) (hY₁ : ColsOrthogonalToColSpace A Y₁)
    (hV : conjTranspose V = X₂ + Y₂)
    (hX₂ : ColsInColSpace (conjTranspose A) X₂)
    (hY₂ : ColsOrthogonalToColSpace (conjTranspose A) Y₂)
    (hY₁Y₁ : IsInvertibleTensor (einsteinProd (conjTranspose Y₁) Y₁))
    (hY₂Y₂ : IsInvertibleTensor (einsteinProd (conjTranspose Y₂) Y₂)) :
    let E₁ := einsteinProd Y₁ (tensorInv (einsteinProd (conjTranspose Y₁) Y₁))
    let E₂ := einsteinProd Y₂ (tensorInv (einsteinProd (conjTranspose Y₂) Y₂))
    mpInv (A + einsteinProd U (einsteinProd B V)) =
      mpInv A -
        einsteinProd E₂ (einsteinProd (conjTranspose X₂) (mpInv A)) -
        einsteinProd (mpInv A) (einsteinProd X₁ (conjTranspose E₁)) +
        einsteinProd E₂
          (einsteinProd (mpInv B + einsteinProd (conjTranspose X₂) (einsteinProd (mpInv A) X₁))
            (conjTranspose E₁)) := by
  dsimp only
  rw [← auxTensorE_eq_einsteinProd_tensorInv hY₁Y₁,
    ← auxTensorE_eq_einsteinProd_tensorInv hY₂Y₂]
  exact mpInv_add_einsteinProd_woodbury_of_isInvertible hB hU hX₁ hY₁ hV hX₂ hY₂ hY₁Y₁ hY₂Y₂

/-- Complex-scalar specialization of
`mpInv_add_einsteinProd_woodbury_tensorInv_of_isInvertible`. -/
theorem mpInv_add_einsteinProd_woodbury_tensorInv_of_isInvertible_complex
    {A : EinsteinTensor I J ℂ} {B : EinsteinTensor L L ℂ}
    {U X₁ Y₁ : EinsteinTensor I L ℂ} {V : EinsteinTensor L J ℂ} {X₂ Y₂ : EinsteinTensor J L ℂ}
    (hB : IsInvertibleTensor B)
    (hU : U = X₁ + Y₁) (hX₁ : ColsInColSpace A X₁) (hY₁ : ColsOrthogonalToColSpace A Y₁)
    (hV : conjTranspose V = X₂ + Y₂)
    (hX₂ : ColsInColSpace (conjTranspose A) X₂)
    (hY₂ : ColsOrthogonalToColSpace (conjTranspose A) Y₂)
    (hY₁Y₁ : IsInvertibleTensor (einsteinProd (conjTranspose Y₁) Y₁))
    (hY₂Y₂ : IsInvertibleTensor (einsteinProd (conjTranspose Y₂) Y₂)) :
    let E₁ := einsteinProd Y₁ (tensorInv (einsteinProd (conjTranspose Y₁) Y₁))
    let E₂ := einsteinProd Y₂ (tensorInv (einsteinProd (conjTranspose Y₂) Y₂))
    mpInv (A + einsteinProd U (einsteinProd B V)) =
      mpInv A -
        einsteinProd E₂ (einsteinProd (conjTranspose X₂) (mpInv A)) -
        einsteinProd (mpInv A) (einsteinProd X₁ (conjTranspose E₁)) +
        einsteinProd E₂
          (einsteinProd (mpInv B + einsteinProd (conjTranspose X₂) (einsteinProd (mpInv A) X₁))
            (conjTranspose E₁)) :=
  mpInv_add_einsteinProd_woodbury_tensorInv_of_isInvertible hB hU hX₁ hY₁ hV hX₂ hY₂ hY₁Y₁ hY₂Y₂

/-- Moore–Penrose Sherman–Morrison–Woodbury identity when the column-space projections vanish
(`U = Y₁` and `Vᴴ = Y₂`): `(A + U ⋆ B ⋆ V)† = A† + E₂ ⋆ B† ⋆ E₁ᴴ`. -/
theorem mpInv_add_einsteinProd_woodbury_of_orthogonal {𝕜 : Type*} [RCLike 𝕜]
    {A : EinsteinTensor I J 𝕜} {B : EinsteinTensor L L 𝕜}
    {U Y₁ : EinsteinTensor I L 𝕜} {V : EinsteinTensor L J 𝕜} {Y₂ : EinsteinTensor J L 𝕜}
    (hU : U = Y₁) (hY₁ : ColsOrthogonalToColSpace A Y₁)
    (hV : conjTranspose V = Y₂) (hY₂ : ColsOrthogonalToColSpace (conjTranspose A) Y₂)
    (h31 : einsteinProd (einsteinProd (einsteinProd (einsteinProd (auxTensorE Y₂) (mpInv B))
      (conjTranspose (auxTensorE Y₁))) Y₁) B = auxTensorE Y₂)
    (h32 : einsteinProd (einsteinProd Y₁ (conjTranspose (auxTensorE Y₁))) Y₁ = Y₁)
    (h41 : einsteinProd (einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂))
      (auxTensorE Y₂)) (mpInv B)) (conjTranspose (auxTensorE Y₁)) = conjTranspose (auxTensorE Y₁))
    (h42 : einsteinProd (einsteinProd (auxTensorE Y₂) (conjTranspose Y₂)) (auxTensorE Y₂) =
      auxTensorE Y₂) :
    mpInv (A + einsteinProd U (einsteinProd B V)) =
      mpInv A +
        einsteinProd (auxTensorE Y₂) (einsteinProd (mpInv B) (conjTranspose (auxTensorE Y₁))) := by
  have hU0 : U = 0 + Y₁ := by rw [zero_add]; exact hU
  have hV0 : conjTranspose V = 0 + Y₂ := by rw [zero_add]; exact hV
  have h320 : einsteinProd (einsteinProd (einsteinProd (0 : EinsteinTensor I L 𝕜)
      (conjTranspose (auxTensorE Y₁))) Y₁) B = einsteinProd 0 B := by simp
  have h420 : einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂)) (auxTensorE Y₂))
      (conjTranspose (0 : EinsteinTensor J L 𝕜)) = einsteinProd B (conjTranspose 0) := by simp
  have hmain := mpInv_add_einsteinProd_woodbury hU0 (colsInColSpace_zero A) hY₁ hV0
    (colsInColSpace_zero (conjTranspose A)) hY₂ h31 h320 h32 h41 h420 h42
  simpa using hmain

/-- Complex-scalar specialization of `mpInv_add_einsteinProd_woodbury_of_orthogonal`. -/
theorem mpInv_add_einsteinProd_woodbury_of_orthogonal_complex
    {A : EinsteinTensor I J ℂ} {B : EinsteinTensor L L ℂ}
    {U Y₁ : EinsteinTensor I L ℂ} {V : EinsteinTensor L J ℂ} {Y₂ : EinsteinTensor J L ℂ}
    (hU : U = Y₁) (hY₁ : ColsOrthogonalToColSpace A Y₁)
    (hV : conjTranspose V = Y₂) (hY₂ : ColsOrthogonalToColSpace (conjTranspose A) Y₂)
    (h31 : einsteinProd (einsteinProd (einsteinProd (einsteinProd (auxTensorE Y₂) (mpInv B))
      (conjTranspose (auxTensorE Y₁))) Y₁) B = auxTensorE Y₂)
    (h32 : einsteinProd (einsteinProd Y₁ (conjTranspose (auxTensorE Y₁))) Y₁ = Y₁)
    (h41 : einsteinProd (einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂))
      (auxTensorE Y₂)) (mpInv B)) (conjTranspose (auxTensorE Y₁)) = conjTranspose (auxTensorE Y₁))
    (h42 : einsteinProd (einsteinProd (auxTensorE Y₂) (conjTranspose Y₂)) (auxTensorE Y₂) =
      auxTensorE Y₂) :
    mpInv (A + einsteinProd U (einsteinProd B V)) =
      mpInv A +
        einsteinProd (auxTensorE Y₂) (einsteinProd (mpInv B) (conjTranspose (auxTensorE Y₁))) :=
  mpInv_add_einsteinProd_woodbury_of_orthogonal hU hY₁ hV hY₂ h31 h32 h41 h42

/-- Moore–Penrose Sherman–Morrison–Woodbury identity for a Hermitian base tensor `A` with
conjugate-symmetric update factors `Uᴴ = V` and decomposition `U = X + Y`. -/
theorem mpInv_add_einsteinProd_woodbury_of_isHermitian {𝕜 : Type*} [RCLike 𝕜]
    {A : EinsteinTensor I I 𝕜} {B : EinsteinTensor L L 𝕜}
    {U X Y : EinsteinTensor I L 𝕜} {V : EinsteinTensor L I 𝕜}
    (hA : IsHermitianTensor A) (hUV : conjTranspose U = V)
    (hU : U = X + Y) (hX : ColsInColSpace A X) (hY : ColsOrthogonalToColSpace A Y)
    (h31 : einsteinProd (einsteinProd (einsteinProd (einsteinProd (auxTensorE Y) (mpInv B))
      (conjTranspose (auxTensorE Y))) Y) B = auxTensorE Y)
    (h32 : einsteinProd (einsteinProd (einsteinProd X (conjTranspose (auxTensorE Y))) Y) B =
      einsteinProd X B)
    (h33 : einsteinProd (einsteinProd Y (conjTranspose (auxTensorE Y))) Y = Y)
    (h41 : einsteinProd (einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y))
      (auxTensorE Y)) (mpInv B)) (conjTranspose (auxTensorE Y)) = conjTranspose (auxTensorE Y))
    (h42 : einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y)) (auxTensorE Y))
      (conjTranspose X) = einsteinProd B (conjTranspose X))
    (h43 : einsteinProd (einsteinProd (auxTensorE Y) (conjTranspose Y)) (auxTensorE Y) =
      auxTensorE Y) :
    mpInv (A + einsteinProd U (einsteinProd B V)) =
      mpInv A -
        einsteinProd (auxTensorE Y) (einsteinProd (conjTranspose X) (mpInv A)) -
        einsteinProd (mpInv A) (einsteinProd X (conjTranspose (auxTensorE Y))) +
        einsteinProd (auxTensorE Y)
          (einsteinProd (mpInv B + einsteinProd (conjTranspose X) (einsteinProd (mpInv A) X))
            (conjTranspose (auxTensorE Y))) := by
  have hV : conjTranspose V = X + Y := by rw [← hUV, conjTranspose_conjTranspose]; exact hU
  have hX₂ : ColsInColSpace (conjTranspose A) X := by rw [hA.eq]; exact hX
  have hY₂ : ColsOrthogonalToColSpace (conjTranspose A) Y := by rw [hA.eq]; exact hY
  exact mpInv_add_einsteinProd_woodbury hU hX hY hV hX₂ hY₂ h31 h32 h33 h41 h42 h43

/-- Complex-scalar specialization of `mpInv_add_einsteinProd_woodbury_of_isHermitian`. -/
theorem mpInv_add_einsteinProd_woodbury_of_isHermitian_complex
    {A : EinsteinTensor I I ℂ} {B : EinsteinTensor L L ℂ}
    {U X Y : EinsteinTensor I L ℂ} {V : EinsteinTensor L I ℂ}
    (hA : IsHermitianTensor A) (hUV : conjTranspose U = V)
    (hU : U = X + Y) (hX : ColsInColSpace A X) (hY : ColsOrthogonalToColSpace A Y)
    (h31 : einsteinProd (einsteinProd (einsteinProd (einsteinProd (auxTensorE Y) (mpInv B))
      (conjTranspose (auxTensorE Y))) Y) B = auxTensorE Y)
    (h32 : einsteinProd (einsteinProd (einsteinProd X (conjTranspose (auxTensorE Y))) Y) B =
      einsteinProd X B)
    (h33 : einsteinProd (einsteinProd Y (conjTranspose (auxTensorE Y))) Y = Y)
    (h41 : einsteinProd (einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y))
      (auxTensorE Y)) (mpInv B)) (conjTranspose (auxTensorE Y)) = conjTranspose (auxTensorE Y))
    (h42 : einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y)) (auxTensorE Y))
      (conjTranspose X) = einsteinProd B (conjTranspose X))
    (h43 : einsteinProd (einsteinProd (auxTensorE Y) (conjTranspose Y)) (auxTensorE Y) =
      auxTensorE Y) :
    mpInv (A + einsteinProd U (einsteinProd B V)) =
      mpInv A -
        einsteinProd (auxTensorE Y) (einsteinProd (conjTranspose X) (mpInv A)) -
        einsteinProd (mpInv A) (einsteinProd X (conjTranspose (auxTensorE Y))) +
        einsteinProd (auxTensorE Y)
          (einsteinProd (mpInv B + einsteinProd (conjTranspose X) (einsteinProd (mpInv A) X))
            (conjTranspose (auxTensorE Y))) :=
  mpInv_add_einsteinProd_woodbury_of_isHermitian hA hUV hU hX hY h31 h32 h33 h41 h42 h43

/-- Joint intended-domain non-vacuity witness: there exist a non-zero singular Hermitian complex
tensor `A`, an invertible core tensor `B`, and non-zero column-space and orthogonal components `X`
and `Y` simultaneously satisfying all hypotheses of the Moore–Penrose Sherman–Morrison–Woodbury
identity and its invertible-Gram and Hermitian specializations. -/
theorem exists_nondegenerate_mpWoodbury_witness_complex :
    ∃ (A : EinsteinTensor (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ 2) ℂ)
      (B : EinsteinTensor (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) ℂ)
      (U X Y : EinsteinTensor (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ 1) ℂ)
      (V : EinsteinTensor (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 2) ℂ),
      A ≠ 0 ∧ ¬ IsInvertibleTensor A ∧ IsHermitianTensor A ∧ IsInvertibleTensor B ∧
        X ≠ 0 ∧ Y ≠ 0 ∧ conjTranspose U = V ∧ U = X + Y ∧
        ColsInColSpace A X ∧ ColsOrthogonalToColSpace A Y ∧
        IsInvertibleTensor (einsteinProd (conjTranspose Y) Y) ∧
        mpInv (A + einsteinProd U (einsteinProd B V)) = mpWoodburyFormula A B X Y X Y := by
  let A : EinsteinTensor (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ 2) ℂ :=
    ⟨fun i j ↦ if (i 0 : ℕ) = 0 ∧ (j 0 : ℕ) = 0 then 1 else 0⟩
  let B : EinsteinTensor (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) ℂ :=
    identityTensor (fun _ : Fin 1 ↦ 1) ℂ
  let X : EinsteinTensor (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ 1) ℂ :=
    ⟨fun i _ ↦ if (i 0 : ℕ) = 0 then 1 else 0⟩
  let Y : EinsteinTensor (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ 1) ℂ :=
    ⟨fun i _ ↦ if (i 0 : ℕ) = 0 then 0 else 1⟩
  let U := X + Y
  let V := conjTranspose U
  have hA_ne : A ≠ 0 := by
    intro h
    have h0 := congrArg (fun T ↦ T.entry (fun _ ↦ 0) (fun _ ↦ 0)) h
    simp [A] at h0
  have hA_sing : ¬ IsInvertibleTensor A := by
    intro hA_inv
    obtain ⟨W, hAW, _⟩ := isInvertibleTensor_iff.mp hA_inv
    have h1 := congrArg (fun T ↦ T.entry (fun _ ↦ 1) (fun _ ↦ 1)) hAW
    rw [einsteinProd_entry, identityTensor_entry_self] at h1
    simp [A] at h1
  have hA_herm : IsHermitianTensor A := by
    rw [isHermitianTensor_iff]; ext j i; simp [A, and_comm]
  have hB : IsInvertibleTensor B := isInvertibleTensor_identityTensor _ ℂ
  have hX_ne : X ≠ 0 := by
    intro h
    have h0 := congrArg (fun T ↦ T.entry (fun _ ↦ 0) (fun _ ↦ 0)) h
    simp [X] at h0
  have hY_ne : Y ≠ 0 := by
    intro h
    have h1 := congrArg (fun T ↦ T.entry (fun _ ↦ 1) (fun _ ↦ 0)) h
    simp [Y] at h1
  have hX : ColsInColSpace A X := by
    refine colsInColSpace_iff_exists_einsteinProd.mpr ⟨X, ?_⟩
    ext i l
    rw [einsteinProd_entry, ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two]
    simp [A, X]
  have hY : ColsOrthogonalToColSpace A Y := by
    rw [colsOrthogonalToColSpace_iff_einsteinProd_conjTranspose_eq_zero]
    ext j l
    rw [einsteinProd_entry, zero_entry, ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp,
      Fin.sum_univ_two]
    simp [A, Y]
  have hYY_eq : einsteinProd (conjTranspose Y) Y = identityTensor (fun _ : Fin 1 ↦ 1) ℂ := by
    ext l₁ l₂
    have hl : l₁ = l₂ := Subsingleton.elim l₁ l₂
    subst hl
    rw [identityTensor_entry_self, einsteinProd_entry,
      ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two]
    simp [Y]
  have hYY : IsInvertibleTensor (einsteinProd (conjTranspose Y) Y) := by
    rw [hYY_eq]; exact isInvertibleTensor_identityTensor _ ℂ
  have hV : conjTranspose V = X + Y := conjTranspose_conjTranspose U
  have hX₂ : ColsInColSpace (conjTranspose A) X := by rw [hA_herm.eq]; exact hX
  have hY₂ : ColsOrthogonalToColSpace (conjTranspose A) Y := by rw [hA_herm.eq]; exact hY
  have hmp : mpInv (A + einsteinProd U (einsteinProd B V)) = mpWoodburyFormula A B X Y X Y := by
    rw [mpWoodburyFormula_def]
    exact mpInv_add_einsteinProd_woodbury_of_isInvertible hB rfl hX hY hV hX₂ hY₂ hYY hYY
  exact ⟨A, B, U, X, Y, V, hA_ne, hA_sing, hA_herm, hB, hX_ne, hY_ne, rfl, rfl, hX, hY, hYY, hmp⟩

end MoorePenroseWoodbury

end Papers.arxiv_2007_01816
