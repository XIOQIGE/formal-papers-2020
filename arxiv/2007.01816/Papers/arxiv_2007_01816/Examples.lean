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

public import Papers.arxiv_2007_01816.MoorePenroseWoodbury

/-!
# Illustrative Examples and Kronecker Contraction Identity

This module formalizes Section 4.2 (`Illustrative Examples`) of Shih Yu Chang,
*Sherman-Morrison-Woodbury Identity for Tensors* (`arXiv:2007.01816v1`), under standard Lean
axioms.

We first establish the general bipartite tensor transpose `tensorTranspose`, the bipartite tensor
Kronecker product `tensorKronecker`, the multi-mode vectorization equivalence `vecEinsteinEquiv`,
and the Kronecker contraction identity transforming two-sided Einstein products `A ⋆_N Z ⋆_M B`
into `(A ⊗ Bᵀ) ⋆_(N+M) Z` over arbitrary commutative semirings (and `(A ⊗ Bᴴ) ⋆_(N+M) Z` over
scalars with trivial star involution such as `ℝ`, together with a non-zero complex order-4
counterexample demonstrating why unconjugated transpose is required over `ℂ`).

We then build the `4 × 4` partitioned block-matrix display equivalence `blockDisplay4x4` and `2 × 2`
slice equivalences matching the paper's visual tensor layout, and formalize every tensor, column
slice, orthogonal subspace decomposition, intermediate contraction, Moore–Penrose inverse, and
two-sided tensor inverse in Examples 1 and 2 by invoking the general theorems of
`MoorePenroseWoodbury.lean`.

## Main declarations

- `tensorTranspose`, `tensorKronecker`, `vecEinsteinEquiv`: bipartite tensor transpose, bipartite
  tensor Kronecker product along `Fin.append`, and multi-mode vectorization equivalence.
- `vecEinsteinEquiv_einsteinProd_einsteinProd`,
  `einsteinProd_einsteinProd_eq_kronecker_tensorTranspose`,
  `vecEinsteinEquiv_einsteinProd_einsteinProd_conjTranspose`,
  `vecEinsteinEquiv_einsteinProd_einsteinProd_real`,
  `exists_not_einsteinProd_kronecker_conjTranspose_complex`: two-sided Einstein contraction via
  bipartite Kronecker product over commutative semirings and `TrivialStar` scalars, plus a complex
  order-4 counterexample with `conjTranspose`.
- `blockDisplay4x4`, `colDisplay2x2`, `rowDisplay2x2`, `sliceDisplay2x2`, `scalar1111Equiv`:
  `R`-linear equivalences between order-4 tensors of dimensions `2 × 2 × 2 × 2`, `2 × 2 × 1 × 1`,
  `1 × 1 × 2 × 2`, `2 × 2 × (1, 1)`, `1 × 1 × 1 × 1` and partitioned `4 × 4` / `2 × 2` matrices or
  scalars.
- `exampleA`, `exampleB`, `exampleAMpInv`, `not_isInvertibleTensor_exampleA`,
  `unfoldingRank_exampleA`, `mpInv_exampleA`: shared rank-3 singular base tensor `A`, unit core
  tensor `B`, column slices of `A` and `Aᴴ`, and exact rational Moore–Penrose inverse `A†`.
- `example1U`, `example1V`, `example1Y₁`, `example1Y₂`, `example1S`, `example1SMpInv`,
  `mpInv_example1S_woodbury`, `mpInv_example1S`, `isInvertibleTensor_example1S`,
  `tensorInv_example1S`: purely orthogonal rank-one update example verified via
  `mpInv_add_einsteinProd_woodbury_of_orthogonal`.
- `example2U`, `example2V`, `example2X₁`, `example2Y₁`, `example2X₂`, `example2Y₂`, `example2S`,
  `example2SMpInv`, `mpInv_example2S_woodbury`, `mpInv_example2S_woodbury_of_isInvertible`,
  `mpInv_example2S`, `isInvertibleTensor_example2S`, `tensorInv_example2S`: non-zero column-space
  projection update example verified via both `mpInv_add_einsteinProd_woodbury` and
  `mpInv_add_einsteinProd_woodbury_of_isInvertible`.

## Source correspondence

Corresponds to `TensorSheMorWoodbury_v1.tex`, Section 4.2
(`\label{sec: Example}`):
- Kronecker contraction formula (`\label{AZB equal D}`): `tensorTranspose`, `tensorKronecker`,
  `vecEinsteinEquiv`, `vecEinsteinEquiv_einsteinProd_einsteinProd`,
  `einsteinProd_einsteinProd_eq_kronecker_tensorTranspose`,
  `vecEinsteinEquiv_einsteinProd_einsteinProd_conjTranspose`,
  `vecEinsteinEquiv_einsteinProd_einsteinProd_real`,
  `exists_not_einsteinProd_kronecker_conjTranspose_complex`.
- First illustrative example (`\label{example 1}`, `\label{eq: tensor A at example 1}`,
  `\label{eq: tensor A H at example 1}`, `\label{eq: tensor U at example 1}`,
  `\label{eq: tensor V at example 1}`, `\label{eq: tensor S at example 1}`,
  `\label{eq: decomp U example 1}`, `\label{eq: decomp V example 1}`,
  `\label{eq: E 1 example 1}`, `\label{eq: E 2 example 1}`,
  `\label{X 2 A dagger X 1 example 1}`, `\label{E 2 B dagger X 2 example 1}`): `blockDisplay4x4`,
  `exampleA`, `exampleB`, `exampleAMpInv`, `mpInv_exampleA`, `example1U`, `example1V`,
  `example1Y₁`, `example1Y₂`, `example1S`, `example1SMpInv`, `mpInv_example1S_woodbury`,
  `mpInv_example1S`, `isInvertibleTensor_example1S`, `tensorInv_example1S`.
- Second illustrative example (`\label{example 2}`, `\label{eq: tensor U at example 2}`,
  `\label{eq: tensor V at example 2}`, `\label{eq: tensor S at example 2}`,
  `\label{eq: decomp U example 2}`, `\label{eq: decomp V example 2}`, `\label{A V 1 C 1}`,
  `\label{C 2 V 2 A}`, `\label{X 2 A dagger X 1 example 2}`,
  `\label{E 2 B dagger X 2 example 2}`): `example2U`, `example2V`, `example2X₁`, `example2Y₁`,
  `example2X₂`, `example2Y₂`, `example2S`, `example2SMpInv`, `mpInv_example2S_woodbury`,
  `mpInv_example2S_woodbury_of_isInvertible`, `mpInv_example2S`, `isInvertibleTensor_example2S`,
  `tensorInv_example2S`.

## Formalization notes

In Section 4.2 (Eq. (4.25), `arXiv:2007.01816v1`), the Kronecker contraction
identity is written as `A ⋆_N Z ⋆_M B = (A ⊗ Bᴴ) ⋆_(N+M) Z` with conjugate transpose `Bᴴ` in place
of the unconjugated bipartite transpose `Bᵀ`. Over real scalars (`ℝ`, and more generally any
commutative star-semiring with `[TrivialStar R]`), `Bᴴ = Bᵀ` and the identity holds verbatim
(`vecEinsteinEquiv_einsteinProd_einsteinProd_conjTranspose`,
`vecEinsteinEquiv_einsteinProd_einsteinProd_real`), including all applications in the illustrative
examples. Over `ℂ`, however, `A ⋆_N Z ⋆_M B` is `ℂ`-bilinear in `(A, B)` whereas `A ⊗ Bᴴ`
conjugates the entries of `B`: for `A = Z = ℐ` and `B = i • ℐ` in `ℂ^{2 × 2 × 2 × 2}`, the
left-hand side equals `i • ℐ` while the right-hand side equals `-i • ℐ`
(`exists_not_einsteinProd_kronecker_conjTranspose_complex`); replacing `Bᴴ` by `tensorTranspose B`
restores the identity over every commutative semiring
(`vecEinsteinEquiv_einsteinProd_einsteinProd`).
In addition, in the symbolic index array (Eq. (4.26)), the `(4, 3)` entry
label `a_{11,22}` is a typographic slip for `a_{21,22}`, as confirmed by the column slice
`𝐚_{22}` and the conjugate-transpose display (Eq. (4.27)).
-/

public section

namespace Papers.arxiv_2007_01816

open scoped Matrix

/-! ### 1. Bipartite tensor transpose, Kronecker product, and contraction identity -/

section KroneckerContraction

variable {K₁ N K₂ M L : ℕ} {I₁ : Fin K₁ → ℕ} {J₁ : Fin N → ℕ}
  {I₂ : Fin K₂ → ℕ} {J₂ : Fin M → ℕ} {K : Fin L → ℕ}

/-- Unconjugated bipartite transpose `Aᵀ` of `A : EinsteinTensor I₁ J₁ R`, swapping the row mode
tuple `I₁` and column mode tuple `J₁` without scalar conjugation. -/
def tensorTranspose {R : Type*} (A : EinsteinTensor I₁ J₁ R) : EinsteinTensor J₁ I₁ R :=
  ⟨fun j i ↦ A.entry i j⟩

/-- Definitional expansion of `tensorTranspose`. -/
theorem tensorTranspose_def {R : Type*} (A : EinsteinTensor I₁ J₁ R) :
    tensorTranspose A = ⟨fun j i ↦ A.entry i j⟩ := by rfl
/-- Entry of `tensorTranspose A` at `(j, i)` equals `A.entry i j`. -/
@[simp, grind =] theorem tensorTranspose_entry {R : Type*} (A : EinsteinTensor I₁ J₁ R)
    (j : (n : Fin N) → Fin (J₁ n)) (i : (k : Fin K₁) → Fin (I₁ k)) :
    (tensorTranspose A).entry j i = A.entry i j := by rfl
/-- Involution `(Aᵀ)ᵀ = A` of `tensorTranspose`. -/
@[simp, grind =] theorem tensorTranspose_tensorTranspose {R : Type*} (A : EinsteinTensor I₁ J₁ R) :
    tensorTranspose (tensorTranspose A) = A := by ext i j; rfl
/-- Injectivity of `tensorTranspose`. -/
theorem tensorTranspose_injective {R : Type*} :
    Function.Injective (tensorTranspose (I₁ := I₁) (J₁ := J₁) (R := R)) :=
  Function.LeftInverse.injective tensorTranspose_tensorTranspose
/-- `tensorTranspose` maps the zero tensor to the zero tensor. -/
@[simp, grind =] theorem tensorTranspose_zero {R : Type*} [Zero R] :
    tensorTranspose (0 : EinsteinTensor I₁ J₁ R) = 0 := by ext j i; rfl
/-- `tensorTranspose` distributes over tensor addition. -/
@[simp, grind =] theorem tensorTranspose_add {R : Type*} [Add R]
    (A B : EinsteinTensor I₁ J₁ R) :
    tensorTranspose (A + B) = tensorTranspose A + tensorTranspose B := by ext j i; rfl
/-- `tensorTranspose` commutes with scalar multiplication. -/
@[simp, grind =] theorem tensorTranspose_smul {S R : Type*} [SMul S R]
    (c : S) (A : EinsteinTensor I₁ J₁ R) :
    tensorTranspose (c • A) = c • tensorTranspose A := by ext j i; rfl
/-- Over a commutative semiring, `tensorTranspose` reverses the order of `einsteinProd`. -/
@[simp, grind =] theorem tensorTranspose_einsteinProd {R : Type*} [CommSemiring R]
    (A : EinsteinTensor I₁ J₁ R) (B : EinsteinTensor J₁ K R) :
    tensorTranspose (einsteinProd A B) =
      einsteinProd (tensorTranspose B) (tensorTranspose A) := by
  ext k i; simp only [tensorTranspose_entry, einsteinProd_entry, mul_comm]
/-- `unfold` intertwines `tensorTranspose` with matrix transposition `Matrix.transpose`. -/
@[simp, grind =] theorem unfold_tensorTranspose {R : Type*} (A : EinsteinTensor I₁ J₁ R) :
    unfold (tensorTranspose A) = (unfold A)ᵀ := by
  ext c r; simp only [unfold_apply, tensorTranspose_entry, Matrix.transpose_apply]
/-- Over a scalar type with trivial star involution (`[TrivialStar R]`, such as `ℝ`),
`conjTranspose` coincides with `tensorTranspose`. -/
theorem conjTranspose_eq_tensorTranspose {R : Type*} [Star R] [TrivialStar R]
    (A : EinsteinTensor I₁ J₁ R) : conjTranspose A = tensorTranspose A := by
  ext j i; simp only [conjTranspose_entry, star_trivial, tensorTranspose_entry]

/-- Bipartite tensor Kronecker product `P ⊗ Q` of `P : EinsteinTensor I₁ J₁ R` and
`Q : EinsteinTensor I₂ J₂ R`, concatenating row modes along `Fin.append I₁ I₂` and column modes
along `Fin.append J₁ J₂` via `splitMultiIndexEquiv`. -/
def tensorKronecker {R : Type*} [Mul R]
    (P : EinsteinTensor I₁ J₁ R) (Q : EinsteinTensor I₂ J₂ R) :
    EinsteinTensor (Fin.append I₁ I₂) (Fin.append J₁ J₂) R :=
  ⟨fun i j ↦
    P.entry (splitMultiIndexEquiv I₁ I₂ i).1 (splitMultiIndexEquiv J₁ J₂ j).1 *
      Q.entry (splitMultiIndexEquiv I₁ I₂ i).2 (splitMultiIndexEquiv J₁ J₂ j).2⟩
/-- Definitional expansion of `tensorKronecker`. -/
theorem tensorKronecker_def {R : Type*} [Mul R]
    (P : EinsteinTensor I₁ J₁ R) (Q : EinsteinTensor I₂ J₂ R) :
    tensorKronecker P Q =
      ⟨fun i j ↦
        P.entry (splitMultiIndexEquiv I₁ I₂ i).1 (splitMultiIndexEquiv J₁ J₂ j).1 *
          Q.entry (splitMultiIndexEquiv I₁ I₂ i).2 (splitMultiIndexEquiv J₁ J₂ j).2⟩ := by rfl
/-- Entry formula for `tensorKronecker P Q` at concatenated multi-indices `(i, j)`. -/
@[simp, grind =] theorem tensorKronecker_entry {R : Type*} [Mul R]
    (P : EinsteinTensor I₁ J₁ R) (Q : EinsteinTensor I₂ J₂ R)
    (i : (k : Fin (K₁ + K₂)) → Fin (Fin.append I₁ I₂ k))
    (j : (k : Fin (N + M)) → Fin (Fin.append J₁ J₂ k)) :
    (tensorKronecker P Q).entry i j =
      P.entry (splitMultiIndexEquiv I₁ I₂ i).1 (splitMultiIndexEquiv J₁ J₂ j).1 *
        Q.entry (splitMultiIndexEquiv I₁ I₂ i).2 (splitMultiIndexEquiv J₁ J₂ j).2 := by rfl
/-- Evaluating `tensorKronecker P Q` on unsplit pairs `(i₁, i₂)` and `(j₁, j₂)` multiplies
`P.entry i₁ j₁` and `Q.entry i₂ j₂`. -/
@[grind =] theorem tensorKronecker_entry_symm {R : Type*} [Mul R]
    (P : EinsteinTensor I₁ J₁ R) (Q : EinsteinTensor I₂ J₂ R)
    (i₁ : (k : Fin K₁) → Fin (I₁ k)) (i₂ : (k : Fin K₂) → Fin (I₂ k))
    (j₁ : (n : Fin N) → Fin (J₁ n)) (j₂ : (m : Fin M) → Fin (J₂ m)) :
    (tensorKronecker P Q).entry
        ((splitMultiIndexEquiv I₁ I₂).symm (i₁, i₂))
        ((splitMultiIndexEquiv J₁ J₂).symm (j₁, j₂)) =
      P.entry i₁ j₁ * Q.entry i₂ j₂ := by
  have hi := (splitMultiIndexEquiv I₁ I₂).apply_symm_apply (i₁, i₂)
  have hj := (splitMultiIndexEquiv J₁ J₂).apply_symm_apply (j₁, j₂)
  rw [tensorKronecker_entry, hi, hj]
/-- Left zero annihilation of `tensorKronecker`. -/
@[simp, grind =] theorem zero_tensorKronecker {R : Type*} [MulZeroClass R]
    (Q : EinsteinTensor I₂ J₂ R) : tensorKronecker (0 : EinsteinTensor I₁ J₁ R) Q = 0 := by
  ext i j; simp
/-- Right zero annihilation of `tensorKronecker`. -/
@[simp, grind =] theorem tensorKronecker_zero {R : Type*} [MulZeroClass R]
    (P : EinsteinTensor I₁ J₁ R) : tensorKronecker P (0 : EinsteinTensor I₂ J₂ R) = 0 := by
  ext i j; simp
/-- Right distributivity of `tensorKronecker` over tensor addition in the first factor. -/
theorem add_tensorKronecker {R : Type*} [Distrib R]
    (P₁ P₂ : EinsteinTensor I₁ J₁ R) (Q : EinsteinTensor I₂ J₂ R) :
    tensorKronecker (P₁ + P₂) Q = tensorKronecker P₁ Q + tensorKronecker P₂ Q := by
  ext i j; simp [add_mul]
/-- Left distributivity of `tensorKronecker` over tensor addition in the second factor. -/
theorem tensorKronecker_add {R : Type*} [Distrib R]
    (P : EinsteinTensor I₁ J₁ R) (Q₁ Q₂ : EinsteinTensor I₂ J₂ R) :
    tensorKronecker P (Q₁ + Q₂) = tensorKronecker P Q₁ + tensorKronecker P Q₂ := by
  ext i j; simp [mul_add]
/-- Left scalar linearity of `tensorKronecker`. -/
theorem smul_tensorKronecker {S R : Type*} [SMul S R] [Mul R] [IsScalarTower S R R]
    (c : S) (P : EinsteinTensor I₁ J₁ R) (Q : EinsteinTensor I₂ J₂ R) :
    tensorKronecker (c • P) Q = c • tensorKronecker P Q := by ext i j; simp [smul_mul_assoc]
/-- Right scalar linearity of `tensorKronecker`. -/
theorem tensorKronecker_smul {S R : Type*} [SMul S R] [Mul R] [SMulCommClass S R R]
    (c : S) (P : EinsteinTensor I₁ J₁ R) (Q : EinsteinTensor I₂ J₂ R) :
    tensorKronecker P (c • Q) = c • tensorKronecker P Q := by ext i j; simp [mul_smul_comm]
/-- `tensorTranspose` distributes factorwise across `tensorKronecker`. -/
@[simp, grind =] theorem tensorTranspose_tensorKronecker {R : Type*} [Mul R]
    (P : EinsteinTensor I₁ J₁ R) (Q : EinsteinTensor I₂ J₂ R) :
    tensorTranspose (tensorKronecker P Q) =
      tensorKronecker (tensorTranspose P) (tensorTranspose Q) := by ext j i; rfl
/-- Over a commutative star-semiring, `conjTranspose` distributes factorwise across
`tensorKronecker`. -/
@[simp, grind =] theorem conjTranspose_tensorKronecker {R : Type*} [CommSemiring R] [StarRing R]
    (P : EinsteinTensor I₁ J₁ R) (Q : EinsteinTensor I₂ J₂ R) :
    conjTranspose (tensorKronecker P Q) =
      tensorKronecker (conjTranspose P) (conjTranspose Q) := by ext j i; simp [star_mul, mul_comm]

/-- Kronecker product of two identity tensors is the concatenated identity tensor. -/
@[simp, grind =] theorem tensorKronecker_identityTensor (I₁ : Fin K₁ → ℕ) (I₂ : Fin K₂ → ℕ)
    (R : Type*) [Semiring R] :
    tensorKronecker (identityTensor I₁ R) (identityTensor I₂ R) =
      identityTensor (Fin.append I₁ I₂) R := by
  ext i j
  rw [tensorKronecker_entry, identityTensor_entry_eq_ite, identityTensor_entry_eq_ite,
    identityTensor_entry_eq_ite]
  have heq : (i = j) ↔
      (splitMultiIndexEquiv I₁ I₂ i).1 = (splitMultiIndexEquiv I₁ I₂ j).1 ∧
        (splitMultiIndexEquiv I₁ I₂ i).2 = (splitMultiIndexEquiv I₁ I₂ j).2 := by
    rw [← Prod.ext_iff, (splitMultiIndexEquiv I₁ I₂).injective.eq_iff]
  by_cases h : i = j
  · simp [h]
  · simp only [h, ↓reduceIte]
    by_cases h₁ : (splitMultiIndexEquiv I₁ I₂ i).1 = (splitMultiIndexEquiv I₁ I₂ j).1
    · have h₂ : (splitMultiIndexEquiv I₁ I₂ i).2 ≠ (splitMultiIndexEquiv I₁ I₂ j).2 :=
        fun h₂ ↦ h (heq.mpr ⟨h₁, h₂⟩)
      simp [h₁, h₂]
    · simp [h₁]

/-- Mixed-product property `(P₁ ⊗ Q₁) ⋆ (P₂ ⊗ Q₂) = (P₁ ⋆ P₂) ⊗ (Q₁ ⋆ Q₂)` for bipartite tensor
Kronecker and Einstein products over a commutative semiring. -/
theorem tensorKronecker_einsteinProd {L₁ L₂ : ℕ} {Q₁' : Fin L₁ → ℕ} {Q₂' : Fin L₂ → ℕ}
    {R : Type*} [CommSemiring R]
    (P₁ : EinsteinTensor I₁ J₁ R) (Q₁ : EinsteinTensor I₂ J₂ R)
    (P₂ : EinsteinTensor J₁ Q₁' R) (Q₂ : EinsteinTensor J₂ Q₂' R) :
    einsteinProd (tensorKronecker P₁ Q₁) (tensorKronecker P₂ Q₂) =
      tensorKronecker (einsteinProd P₁ P₂) (einsteinProd Q₁ Q₂) := by
  ext i k
  rw [einsteinProd_entry, tensorKronecker_entry, einsteinProd_entry, einsteinProd_entry,
    Finset.sum_mul_sum, ← (splitMultiIndexEquiv J₁ J₂).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  have hj := (splitMultiIndexEquiv J₁ J₂).apply_symm_apply (j₁, j₂)
  rw [tensorKronecker_entry, tensorKronecker_entry, hj]
  ring

/-- Multi-mode vectorization `R`-linear equivalence reorganizing a bipartite tensor
`Z : EinsteinTensor J₁ J₂ R` into an order-`(N + M)` column-style tensor
`EinsteinTensor (Fin.append J₁ J₂) (unitModes 0) R` so that `einsteinProd` contracts all `N + M`
modes simultaneously. -/
def vecEinsteinEquiv (R : Type*) [Semiring R] :
    EinsteinTensor J₁ J₂ R ≃ₗ[R] EinsteinTensor (Fin.append J₁ J₂) (unitModes 0) R where
  toFun Z := ⟨fun j _ ↦
    Z.entry (splitMultiIndexEquiv J₁ J₂ j).1 (splitMultiIndexEquiv J₁ J₂ j).2⟩
  invFun W := ⟨fun j₁ j₂ ↦
    W.entry ((splitMultiIndexEquiv J₁ J₂).symm (j₁, j₂)) (unitMultiIndex 0)⟩
  left_inv Z := by
    ext j₁ j₂
    have hj := (splitMultiIndexEquiv J₁ J₂).apply_symm_apply (j₁, j₂)
    simp only [hj]
  right_inv W := by
    refine ext_unitModes_right fun j ↦ ?_
    have hj := (splitMultiIndexEquiv J₁ J₂).symm_apply_apply j
    simp only [Prod.mk.eta, hj]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional expansion of `vecEinsteinEquiv`. -/
theorem vecEinsteinEquiv_def (R : Type*) [Semiring R] (Z : EinsteinTensor J₁ J₂ R) :
    vecEinsteinEquiv R Z =
      ⟨fun j _ ↦ Z.entry (splitMultiIndexEquiv J₁ J₂ j).1 (splitMultiIndexEquiv J₁ J₂ j).2⟩ := by
  rfl

/-- Entry evaluation of `vecEinsteinEquiv R Z`. -/
@[simp, grind =] theorem vecEinsteinEquiv_entry {R : Type*} [Semiring R]
    (Z : EinsteinTensor J₁ J₂ R)
    (j : (k : Fin (N + M)) → Fin (Fin.append J₁ J₂ k))
    (u : (m : Fin 0) → Fin (unitModes 0 m)) :
    (vecEinsteinEquiv R Z).entry j u =
      Z.entry (splitMultiIndexEquiv J₁ J₂ j).1 (splitMultiIndexEquiv J₁ J₂ j).2 := by rfl

/-- Entry evaluation of `(vecEinsteinEquiv R).symm W`. -/
@[simp, grind =] theorem vecEinsteinEquiv_symm_entry {R : Type*} [Semiring R]
    (W : EinsteinTensor (Fin.append J₁ J₂) (unitModes 0) R)
    (j₁ : (n : Fin N) → Fin (J₁ n)) (j₂ : (m : Fin M) → Fin (J₂ m)) :
    ((vecEinsteinEquiv R).symm W).entry j₁ j₂ =
      W.entry ((splitMultiIndexEquiv J₁ J₂).symm (j₁, j₂)) (unitMultiIndex 0) := by rfl

/-- **Kronecker contraction identity** over any commutative semiring `R`: vectorizing the two-sided
Einstein product `(A ⋆_N Z) ⋆_M B` equals contracting all `N + M` modes of `A ⊗ Bᵀ` against the
vectorized tensor `Z`. -/
theorem vecEinsteinEquiv_einsteinProd_einsteinProd {R : Type*} [CommSemiring R]
    (A : EinsteinTensor I₁ J₁ R) (Z : EinsteinTensor J₁ J₂ R) (B : EinsteinTensor J₂ I₂ R) :
    vecEinsteinEquiv R (einsteinProd (einsteinProd A Z) B) =
      einsteinProd (tensorKronecker A (tensorTranspose B)) (vecEinsteinEquiv R Z) := by
  refine ext_unitModes_right fun i ↦ ?_
  rw [vecEinsteinEquiv_entry, einsteinProd_entry, einsteinProd_entry]
  simp_rw [einsteinProd_entry, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [← (splitMultiIndexEquiv J₁ J₂).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  have hj := (splitMultiIndexEquiv J₁ J₂).apply_symm_apply (j₁, j₂)
  rw [tensorKronecker_entry, vecEinsteinEquiv_entry, tensorTranspose_entry, hj]
  ring

/-- Unvectorized Kronecker contraction identity recovering `(A ⋆_N Z) ⋆_M B` from
`(A ⊗ Bᵀ) ⋆_(N+M) Z` via `(vecEinsteinEquiv R).symm`. -/
theorem einsteinProd_einsteinProd_eq_kronecker_tensorTranspose {R : Type*} [CommSemiring R]
    (A : EinsteinTensor I₁ J₁ R) (Z : EinsteinTensor J₁ J₂ R) (B : EinsteinTensor J₂ I₂ R) :
    einsteinProd (einsteinProd A Z) B =
      (vecEinsteinEquiv R).symm
        (einsteinProd (tensorKronecker A (tensorTranspose B)) (vecEinsteinEquiv R Z)) := by
  rw [← vecEinsteinEquiv_einsteinProd_einsteinProd, LinearEquiv.symm_apply_apply]

/-- Over scalars with trivial star involution (`[TrivialStar R]`), the Kronecker contraction
identity holds directly with `conjTranspose B`:
`vec(A ⋆_N Z ⋆_M B) = (A ⊗ Bᴴ) ⋆_(N+M) vec(Z)`. -/
theorem vecEinsteinEquiv_einsteinProd_einsteinProd_conjTranspose {R : Type*}
    [CommSemiring R] [Star R] [TrivialStar R]
    (A : EinsteinTensor I₁ J₁ R) (Z : EinsteinTensor J₁ J₂ R) (B : EinsteinTensor J₂ I₂ R) :
    vecEinsteinEquiv R (einsteinProd (einsteinProd A Z) B) =
      einsteinProd (tensorKronecker A (conjTranspose B)) (vecEinsteinEquiv R Z) := by
  rw [conjTranspose_eq_tensorTranspose, vecEinsteinEquiv_einsteinProd_einsteinProd]

/-- Unvectorized `[TrivialStar R]` Kronecker contraction identity with `conjTranspose B`. -/
theorem einsteinProd_einsteinProd_eq_kronecker_conjTranspose {R : Type*}
    [CommSemiring R] [Star R] [TrivialStar R]
    (A : EinsteinTensor I₁ J₁ R) (Z : EinsteinTensor J₁ J₂ R) (B : EinsteinTensor J₂ I₂ R) :
    einsteinProd (einsteinProd A Z) B =
      (vecEinsteinEquiv R).symm
        (einsteinProd (tensorKronecker A (conjTranspose B)) (vecEinsteinEquiv R Z)) := by
  rw [← vecEinsteinEquiv_einsteinProd_einsteinProd_conjTranspose, LinearEquiv.symm_apply_apply]

/-- Real-scalar specialization of the Kronecker contraction identity with `conjTranspose B`. -/
theorem vecEinsteinEquiv_einsteinProd_einsteinProd_real
    (A : EinsteinTensor I₁ J₁ ℝ) (Z : EinsteinTensor J₁ J₂ ℝ) (B : EinsteinTensor J₂ I₂ ℝ) :
    vecEinsteinEquiv ℝ (einsteinProd (einsteinProd A Z) B) =
      einsteinProd (tensorKronecker A (conjTranspose B)) (vecEinsteinEquiv ℝ Z) :=
  vecEinsteinEquiv_einsteinProd_einsteinProd_conjTranspose A Z B

/-- Complex counterexample showing that over `ℂ`, replacing `tensorTranspose B` by
`conjTranspose B` in the Kronecker contraction identity fails on non-zero invertible order-4
tensors of positive mode dimensions `2 × 2 × 2 × 2`. -/
theorem exists_not_einsteinProd_kronecker_conjTranspose_complex :
    ∃ A Z B : EinsteinTensor ![2, 2] ![2, 2] ℂ,
      A ≠ 0 ∧ Z ≠ 0 ∧ B ≠ 0 ∧
        IsInvertibleTensor A ∧ IsInvertibleTensor Z ∧ IsInvertibleTensor B ∧
        vecEinsteinEquiv ℂ (einsteinProd (einsteinProd A Z) B) ≠
          einsteinProd (tensorKronecker A (conjTranspose B)) (vecEinsteinEquiv ℂ Z) := by
  let A : EinsteinTensor ![2, 2] ![2, 2] ℂ := identityTensor ![2, 2] ℂ
  let Z : EinsteinTensor ![2, 2] ![2, 2] ℂ := identityTensor ![2, 2] ℂ
  let B : EinsteinTensor ![2, 2] ![2, 2] ℂ := Complex.I • identityTensor ![2, 2] ℂ
  let i₀ : (m : Fin 2) → Fin (![2, 2] m) := fun m ↦ ⟨0, by fin_cases m <;> decide⟩
  have hA_inv : IsInvertibleTensor A := isInvertibleTensor_identityTensor ![2, 2] ℂ
  have hB_inv : IsInvertibleTensor B := by
    rw [isInvertibleTensor_iff]
    refine ⟨(-Complex.I) • identityTensor ![2, 2] ℂ, ?_, ?_⟩
    · simp [B, einsteinProd_smul, smul_smul]
    · simp [B, smul_einsteinProd, smul_smul]
  have hA_ne : A ≠ 0 := by
    intro h; have h0 := congrArg (fun T ↦ T.entry i₀ i₀) h; simp [A] at h0
  have hB_ne : B ≠ 0 := by
    intro h; have h0 := congrArg (fun T ↦ T.entry i₀ i₀) h
    simp [B, Complex.I_ne_zero] at h0
  have hconj : conjTranspose B = tensorTranspose (-B) := by
    ext j i
    simp [B, identityTensor_entry_eq_ite, eq_comm]
  refine ⟨A, Z, B, hA_ne, hA_ne, hB_ne, hA_inv, hA_inv, hB_inv, ?_⟩
  rw [hconj, ← vecEinsteinEquiv_einsteinProd_einsteinProd A Z (-B)]
  intro heq
  have heq' := (vecEinsteinEquiv ℂ).injective heq
  have hval : B = -B := by simpa [A, Z] using heq'
  have h0 := congrArg (fun T ↦ T.entry i₀ i₀) hval
  simp only [B, neg_entry, smul_entry, identityTensor_entry_self, smul_eq_mul, mul_one] at h0
  exact Complex.I_ne_zero (CharZero.eq_neg_self_iff.mp h0)

end KroneckerContraction

/-! ### 2. Partitioned block-matrix display bridges and shared tensors -/

section BlockDisplayAndSharedTensors

/-- Explicit two-mode multi-index `(a, b)` for mode-dimension tuple `![2, 2]`. -/
def mkIdx22 (a b : Fin 2) : (m : Fin 2) → Fin (![2, 2] m) :=
  fun m ↦ match m with
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
/-- Definitional expansion of `mkIdx22`. -/
theorem mkIdx22_def (a b : Fin 2) :
    mkIdx22 a b = fun m ↦ match m with | ⟨0, _⟩ => a | ⟨1, _⟩ => b := by rfl
/-- Evaluating `mkIdx22 a b` at mode `0` yields `a`. -/
@[simp, grind =] theorem mkIdx22_zero (a b : Fin 2) : mkIdx22 a b 0 = a := by rfl
/-- Evaluating `mkIdx22 a b` at mode `1` yields `b`. -/
@[simp, grind =] theorem mkIdx22_one (a b : Fin 2) : mkIdx22 a b 1 = b := by rfl
/-- Every multi-index `i : (m : Fin 2) → Fin (![2, 2] m)` equals `mkIdx22 (i 0) (i 1)`. -/
theorem mkIdx22_eta (i : (m : Fin 2) → Fin (![2, 2] m)) : mkIdx22 (i 0) (i 1) = i := by
  funext m; rcases m with ⟨_ | _ | n, hm⟩
  · rfl
  · rfl
  · omega
/-- Unique multi-index `(0, 0)` for mode-dimension tuple `![1, 1]`. -/
def idx11 : (m : Fin 2) → Fin (![1, 1] m) := fun m ↦ ⟨0, by fin_cases m <;> decide⟩
/-- Definitional expansion of `idx11`. -/
theorem idx11_def : idx11 = fun m ↦ ⟨0, by fin_cases m <;> decide⟩ := by rfl
/-- Every multi-index over `![1, 1]` equals `idx11`. -/
theorem eq_idx11 (l : (m : Fin 2) → Fin (![1, 1] m)) : l = idx11 := by
  funext m; rcases m with ⟨_ | _ | n, hm⟩
  · exact Fin.ext (Nat.lt_one_iff.mp (l 0).is_lt)
  · exact Fin.ext (Nat.lt_one_iff.mp (l 1).is_lt)
  · omega
/-- Unique inhabitant instance on multi-indices bounded by `![1, 1]`. -/
local instance instUniqueIdx11 : Unique ((m : Fin 2) → Fin (![1, 1] m)) where
  default := idx11
  uniq := eq_idx11
/-- Summing over all multi-indices in `![1, 1]` evaluates at `idx11`. -/
theorem sum_idx11 {α : Type*} [AddCommMonoid α] (f : ((m : Fin 2) → Fin (![1, 1] m)) → α) :
    (∑ l : (m : Fin 2) → Fin (![1, 1] m), f l) = f idx11 := by
  rw [Fintype.sum_unique]; rfl
/-- Summing over all multi-indices in `![2, 2]` expands as the double `Fin 2` sum over `mkIdx22`. -/
theorem sum_mkIdx22 {α : Type*} [AddCommMonoid α] (f : ((m : Fin 2) → Fin (![2, 2] m)) → α) :
    (∑ i : (m : Fin 2) → Fin (![2, 2] m), f i) =
      ∑ i₀ : Fin 2, ∑ i₁ : Fin 2, f (mkIdx22 i₀ i₁) := by
  let e : (Fin 2 × Fin 2) ≃ ((m : Fin 2) → Fin (![2, 2] m)) :=
    { toFun := fun p ↦ mkIdx22 p.1 p.2
      invFun := fun i ↦ (i 0, i 1)
      left_inv := fun _ ↦ rfl
      right_inv := mkIdx22_eta }
  rw [← e.sum_comp, Fintype.sum_prod_type]; rfl

/-- Partitioned `4 × 4` block-matrix display `R`-linear equivalence for `2 × 2 × 2 × 2` tensors:
row `r : Fin 4` encodes `i₁ = r % 2` and `j₁ = r / 2`, while column `c : Fin 4` encodes
`i₂ = c % 2` and `j₂ = c / 2`, so the `(j₁, j₂)`-th `2 × 2` block displays the column slice at
`(j₁, j₂)`. -/
def blockDisplay4x4 (R : Type*) [Semiring R] :
    EinsteinTensor ![2, 2] ![2, 2] R ≃ₗ[R] Matrix (Fin 4) (Fin 4) R where
  toFun T := Matrix.of fun r c ↦
    T.entry (mkIdx22 ⟨r.1 % 2, by omega⟩ ⟨c.1 % 2, by omega⟩)
      (mkIdx22 ⟨r.1 / 2, by omega⟩ ⟨c.1 / 2, by omega⟩)
  invFun M := ⟨fun i j ↦
    M ⟨2 * (j 0).1 + (i 0).1, by
          have h0 := (j 0).is_lt; have h1 := (i 0).is_lt; simp at h0 h1; omega⟩
      ⟨2 * (j 1).1 + (i 1).1, by
          have h0 := (j 1).is_lt; have h1 := (i 1).is_lt; simp at h0 h1; omega⟩⟩
  left_inv T := by
    ext i j
    have hi0lt : (i 0).1 < 2 := by simpa using (i 0).is_lt
    have hi1lt : (i 1).1 < 2 := by simpa using (i 1).is_lt
    have hj0lt : (j 0).1 < 2 := by simpa using (j 0).is_lt
    have hj1lt : (j 1).1 < 2 := by simpa using (j 1).is_lt
    have hi₀ : (⟨(2 * (j 0).1 + (i 0).1) % 2, by omega⟩ : Fin 2) = i 0 := by ext; simp; omega
    have hi₁ : (⟨(2 * (j 1).1 + (i 1).1) % 2, by omega⟩ : Fin 2) = i 1 := by ext; simp; omega
    have hj₀ : (⟨(2 * (j 0).1 + (i 0).1) / 2, by omega⟩ : Fin 2) = j 0 := by ext; simp; omega
    have hj₁ : (⟨(2 * (j 1).1 + (i 1).1) / 2, by omega⟩ : Fin 2) = j 1 := by ext; simp; omega
    simp only [Matrix.of_apply, hi₀, hi₁, hj₀, hj₁, mkIdx22_eta]
  right_inv M := by
    ext r c
    have hr : (⟨2 * (r.1 / 2) + r.1 % 2, by omega⟩ : Fin 4) = r := by ext; simp; omega
    have hc : (⟨2 * (c.1 / 2) + c.1 % 2, by omega⟩ : Fin 4) = c := by ext; simp; omega
    simp only [Matrix.of_apply, mkIdx22_zero, mkIdx22_one, hr, hc]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Definitional expansion of `blockDisplay4x4`. -/
theorem blockDisplay4x4_def (R : Type*) [Semiring R] (T : EinsteinTensor ![2, 2] ![2, 2] R) :
    blockDisplay4x4 R T = Matrix.of fun r c ↦
      T.entry (mkIdx22 ⟨r.1 % 2, by omega⟩ ⟨c.1 % 2, by omega⟩)
        (mkIdx22 ⟨r.1 / 2, by omega⟩ ⟨c.1 / 2, by omega⟩) := by rfl
/-- Matrix entry evaluation of `blockDisplay4x4 R T` at `(r, c)`. -/
@[simp, grind =] theorem blockDisplay4x4_apply {R : Type*} [Semiring R]
    (T : EinsteinTensor ![2, 2] ![2, 2] R) (r c : Fin 4) :
    blockDisplay4x4 R T r c =
      T.entry (mkIdx22 ⟨r.1 % 2, by omega⟩ ⟨c.1 % 2, by omega⟩)
        (mkIdx22 ⟨r.1 / 2, by omega⟩ ⟨c.1 / 2, by omega⟩) := by rfl
/-- Tensor entry evaluation of `(blockDisplay4x4 R).symm M` at `(i, j)`. -/
@[simp, grind =] theorem blockDisplay4x4_symm_entry {R : Type*} [Semiring R]
    (M : Matrix (Fin 4) (Fin 4) R) (i j : (m : Fin 2) → Fin (![2, 2] m)) :
    ((blockDisplay4x4 R).symm M).entry i j =
      M ⟨2 * (j 0).1 + (i 0).1, by
            have h0 := (j 0).is_lt; have h1 := (i 0).is_lt; simp at h0 h1; omega⟩
        ⟨2 * (j 1).1 + (i 1).1, by
            have h0 := (j 1).is_lt; have h1 := (i 1).is_lt; simp at h0 h1; omega⟩ := by rfl
/-- Linear equivalence displaying a `2 × 2 × 1 × 1` tensor as a `2 × 2` matrix. -/
def colDisplay2x2 (R : Type*) [Semiring R] :
    EinsteinTensor ![2, 2] ![1, 1] R ≃ₗ[R] Matrix (Fin 2) (Fin 2) R where
  toFun U := Matrix.of fun i₀ i₁ ↦ U.entry (mkIdx22 i₀ i₁) idx11
  invFun M := ⟨fun i _ ↦ M (i 0) (i 1)⟩
  left_inv U := by
    ext i l; rw [eq_idx11 l]
    change U.entry (mkIdx22 (i 0) (i 1)) idx11 = U.entry i idx11; rw [mkIdx22_eta]
  right_inv M := by ext i₀ i₁; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Definitional expansion of `colDisplay2x2`. -/
theorem colDisplay2x2_def (R : Type*) [Semiring R] (U : EinsteinTensor ![2, 2] ![1, 1] R) :
    colDisplay2x2 R U = Matrix.of fun i₀ i₁ ↦ U.entry (mkIdx22 i₀ i₁) idx11 := by rfl
/-- Matrix entry evaluation of `colDisplay2x2 R U`. -/
@[simp, grind =] theorem colDisplay2x2_apply {R : Type*} [Semiring R]
    (U : EinsteinTensor ![2, 2] ![1, 1] R) (i₀ i₁ : Fin 2) :
    colDisplay2x2 R U i₀ i₁ = U.entry (mkIdx22 i₀ i₁) idx11 := by rfl
/-- Tensor entry evaluation of `(colDisplay2x2 R).symm M`. -/
@[simp, grind =] theorem colDisplay2x2_symm_entry {R : Type*} [Semiring R]
    (M : Matrix (Fin 2) (Fin 2) R)
    (i : (m : Fin 2) → Fin (![2, 2] m)) (l : (m : Fin 2) → Fin (![1, 1] m)) :
    ((colDisplay2x2 R).symm M).entry i l = M (i 0) (i 1) := by rfl
/-- Linear equivalence displaying a `1 × 1 × 2 × 2` tensor as a `2 × 2` matrix. -/
def rowDisplay2x2 (R : Type*) [Semiring R] :
    EinsteinTensor ![1, 1] ![2, 2] R ≃ₗ[R] Matrix (Fin 2) (Fin 2) R where
  toFun V := Matrix.of fun j₀ j₁ ↦ V.entry idx11 (mkIdx22 j₀ j₁)
  invFun M := ⟨fun _ j ↦ M (j 0) (j 1)⟩
  left_inv V := by
    ext l j; rw [eq_idx11 l]
    change V.entry idx11 (mkIdx22 (j 0) (j 1)) = V.entry idx11 j; rw [mkIdx22_eta]
  right_inv M := by ext j₀ j₁; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Definitional expansion of `rowDisplay2x2`. -/
theorem rowDisplay2x2_def (R : Type*) [Semiring R] (V : EinsteinTensor ![1, 1] ![2, 2] R) :
    rowDisplay2x2 R V = Matrix.of fun j₀ j₁ ↦ V.entry idx11 (mkIdx22 j₀ j₁) := by rfl
/-- Matrix entry evaluation of `rowDisplay2x2 R V`. -/
@[simp, grind =] theorem rowDisplay2x2_apply {R : Type*} [Semiring R]
    (V : EinsteinTensor ![1, 1] ![2, 2] R) (j₀ j₁ : Fin 2) :
    rowDisplay2x2 R V j₀ j₁ = V.entry idx11 (mkIdx22 j₀ j₁) := by rfl
/-- Tensor entry evaluation of `(rowDisplay2x2 R).symm M`. -/
@[simp, grind =] theorem rowDisplay2x2_symm_entry {R : Type*} [Semiring R]
    (M : Matrix (Fin 2) (Fin 2) R)
    (l : (m : Fin 2) → Fin (![1, 1] m)) (j : (m : Fin 2) → Fin (![2, 2] m)) :
    ((rowDisplay2x2 R).symm M).entry l j = M (j 0) (j 1) := by rfl
/-- Linear equivalence displaying a column slice `EinsteinTensor ![2, 2] (unitModes 2) R` as a
`2 × 2` matrix. -/
def sliceDisplay2x2 (R : Type*) [Semiring R] :
    EinsteinTensor ![2, 2] (unitModes 2) R ≃ₗ[R] Matrix (Fin 2) (Fin 2) R where
  toFun S := Matrix.of fun i₀ i₁ ↦ S.entry (mkIdx22 i₀ i₁) (unitMultiIndex 2)
  invFun M := ⟨fun i _ ↦ M (i 0) (i 1)⟩
  left_inv S := by
    refine ext_unitModes_right fun i ↦ ?_
    change S.entry (mkIdx22 (i 0) (i 1)) (unitMultiIndex 2) = S.entry i (unitMultiIndex 2)
    rw [mkIdx22_eta]
  right_inv M := by ext i₀ i₁; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Definitional expansion of `sliceDisplay2x2`. -/
theorem sliceDisplay2x2_def (R : Type*) [Semiring R] (S : EinsteinTensor ![2, 2] (unitModes 2) R) :
    sliceDisplay2x2 R S = Matrix.of fun i₀ i₁ ↦ S.entry (mkIdx22 i₀ i₁) (unitMultiIndex 2) := by
  rfl
/-- Matrix entry evaluation of `sliceDisplay2x2 R S`. -/
@[simp, grind =] theorem sliceDisplay2x2_apply {R : Type*} [Semiring R]
    (S : EinsteinTensor ![2, 2] (unitModes 2) R) (i₀ i₁ : Fin 2) :
    sliceDisplay2x2 R S i₀ i₁ = S.entry (mkIdx22 i₀ i₁) (unitMultiIndex 2) := by rfl
/-- Tensor entry evaluation of `(sliceDisplay2x2 R).symm M`. -/
@[simp, grind =] theorem sliceDisplay2x2_symm_entry {R : Type*} [Semiring R]
    (M : Matrix (Fin 2) (Fin 2) R)
    (i : (m : Fin 2) → Fin (![2, 2] m)) (u : (m : Fin 2) → Fin (unitModes 2 m)) :
    ((sliceDisplay2x2 R).symm M).entry i u = M (i 0) (i 1) := by rfl
/-- Linear equivalence identifying single-entry order-4 tensors `EinsteinTensor ![1, 1] ![1, 1] R`
with scalars `R`. -/
def scalar1111Equiv (R : Type*) [Semiring R] :
    EinsteinTensor ![1, 1] ![1, 1] R ≃ₗ[R] R where
  toFun B := B.entry idx11 idx11
  invFun c := ⟨fun _ _ ↦ c⟩
  left_inv B := by ext l₁ l₂; rw [eq_idx11 l₁, eq_idx11 l₂]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Definitional expansion of `scalar1111Equiv`. -/
theorem scalar1111Equiv_def (R : Type*) [Semiring R] (B : EinsteinTensor ![1, 1] ![1, 1] R) :
    scalar1111Equiv R B = B.entry idx11 idx11 := by rfl
/-- Evaluation of `scalar1111Equiv R B`. -/
@[simp, grind =] theorem scalar1111Equiv_apply {R : Type*} [Semiring R]
    (B : EinsteinTensor ![1, 1] ![1, 1] R) : scalar1111Equiv R B = B.entry idx11 idx11 := by rfl
/-- Entry evaluation of `(scalar1111Equiv R).symm c`. -/
@[simp, grind =] theorem scalar1111Equiv_symm_entry {R : Type*} [Semiring R] (c : R)
    (l₁ l₂ : (m : Fin 2) → Fin (![1, 1] m)) :
    ((scalar1111Equiv R).symm c).entry l₁ l₂ = c := by rfl
/-- Under `scalar1111Equiv`, `identityTensor ![1, 1] R` corresponds to `(1 : R)`. -/
@[grind =] theorem scalar1111Equiv_identityTensor (R : Type*) [Semiring R] :
    scalar1111Equiv R (identityTensor ![1, 1] R) = 1 := by simp

/-- Helper expressing `blockDisplay4x4 R (einsteinProd P Q)` directly in terms of the `4 × 4`
displayed entries of `P` and `Q`. -/
private theorem blockDisplay4x4_einsteinProd_apply {R : Type*} [Semiring R]
    (P Q : EinsteinTensor ![2, 2] ![2, 2] R) (r c : Fin 4) :
    blockDisplay4x4 R (einsteinProd P Q) r c =
      ∑ k₀ : Fin 2, ∑ k₁ : Fin 2,
        blockDisplay4x4 R P ⟨2 * k₀.1 + r.1 % 2, by omega⟩ ⟨2 * k₁.1 + c.1 % 2, by omega⟩ *
          blockDisplay4x4 R Q ⟨2 * (r.1 / 2) + k₀.1, by omega⟩
            ⟨2 * (c.1 / 2) + k₁.1, by omega⟩ := by
  rw [blockDisplay4x4_apply, einsteinProd_entry, sum_mkIdx22]
  refine Finset.sum_congr rfl fun k₀ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ ?_
  have hp : P.entry (mkIdx22 ⟨r.1 % 2, by omega⟩ ⟨c.1 % 2, by omega⟩) (mkIdx22 k₀ k₁) =
      blockDisplay4x4 R P ⟨2 * k₀.1 + r.1 % 2, by omega⟩ ⟨2 * k₁.1 + c.1 % 2, by omega⟩ := by
    have hr' : (⟨(2 * k₀.1 + r.1 % 2) % 2, by omega⟩ : Fin 2) = ⟨r.1 % 2, by omega⟩ := by
      ext; simp
    have hc' : (⟨(2 * k₁.1 + c.1 % 2) % 2, by omega⟩ : Fin 2) = ⟨c.1 % 2, by omega⟩ := by
      ext; simp
    have hr'' : (⟨(2 * k₀.1 + r.1 % 2) / 2, by omega⟩ : Fin 2) = k₀ := by ext; simp; omega
    have hc'' : (⟨(2 * k₁.1 + c.1 % 2) / 2, by omega⟩ : Fin 2) = k₁ := by ext; simp; omega
    rw [blockDisplay4x4_apply, hr', hc', hr'', hc'']
  have hq : Q.entry (mkIdx22 k₀ k₁) (mkIdx22 ⟨r.1 / 2, by omega⟩ ⟨c.1 / 2, by omega⟩) =
      blockDisplay4x4 R Q ⟨2 * (r.1 / 2) + k₀.1, by omega⟩
        ⟨2 * (c.1 / 2) + k₁.1, by omega⟩ := by
    have hr' : (⟨(2 * (r.1 / 2) + k₀.1) % 2, by omega⟩ : Fin 2) = k₀ := by ext; simp; omega
    have hc' : (⟨(2 * (c.1 / 2) + k₁.1) % 2, by omega⟩ : Fin 2) = k₁ := by ext; simp; omega
    have hr'' : (⟨(2 * (r.1 / 2) + k₀.1) / 2, by omega⟩ : Fin 2) = ⟨r.1 / 2, by omega⟩ := by
      ext; simp; omega
    have hc'' : (⟨(2 * (c.1 / 2) + k₁.1) / 2, by omega⟩ : Fin 2) = ⟨c.1 / 2, by omega⟩ := by
      ext; simp; omega
    rw [blockDisplay4x4_apply, hr', hc', hr'', hc'']
  rw [hp, hq]

/-- Helper proving `blockDisplay4x4 ℝ (einsteinProd P Q) = M` from concrete `4 × 4` matrix
displays `MP` and `MQ`. -/
private theorem blockDisplay4x4_einsteinProd_of_eq {P Q : EinsteinTensor ![2, 2] ![2, 2] ℝ}
    {MP MQ M : Matrix (Fin 4) (Fin 4) ℝ}
    (hP : blockDisplay4x4 ℝ P = MP) (hQ : blockDisplay4x4 ℝ Q = MQ)
    (hM : ∀ r c : Fin 4,
      ∑ k₀ : Fin 2, ∑ k₁ : Fin 2,
        MP ⟨2 * k₀.1 + r.1 % 2, by omega⟩ ⟨2 * k₁.1 + c.1 % 2, by omega⟩ *
          MQ ⟨2 * (r.1 / 2) + k₀.1, by omega⟩ ⟨2 * (c.1 / 2) + k₁.1, by omega⟩ = M r c) :
    blockDisplay4x4 ℝ (einsteinProd P Q) = M := by
  ext r c; rw [blockDisplay4x4_einsteinProd_apply, hP, hQ]; exact hM r c

/-- Helper proving `colDisplay2x2 ℝ (einsteinProd P U) = M` for `2 × 2 × 2 × 2` and `2 × 2 × 1 × 1`
factors from concrete matrix displays. -/
private theorem colDisplay2x2_einsteinProd_of_eq
    {P : EinsteinTensor ![2, 2] ![2, 2] ℝ} {U : EinsteinTensor ![2, 2] ![1, 1] ℝ}
    {MP : Matrix (Fin 4) (Fin 4) ℝ} {MU M : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : blockDisplay4x4 ℝ P = MP) (hU : colDisplay2x2 ℝ U = MU)
    (hM : ∀ i₀ i₁ : Fin 2,
      ∑ k₀ : Fin 2, ∑ k₁ : Fin 2,
        MP ⟨2 * k₀.1 + i₀.1, by omega⟩ ⟨2 * k₁.1 + i₁.1, by omega⟩ * MU k₀ k₁ = M i₀ i₁) :
    colDisplay2x2 ℝ (einsteinProd P U) = M := by
  ext i₀ i₁
  rw [colDisplay2x2_apply, einsteinProd_entry, sum_mkIdx22]
  refine (Finset.sum_congr rfl fun k₀ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ ?_).trans (hM i₀ i₁)
  have hp : P.entry (mkIdx22 i₀ i₁) (mkIdx22 k₀ k₁) =
      MP ⟨2 * k₀.1 + i₀.1, by omega⟩ ⟨2 * k₁.1 + i₁.1, by omega⟩ := by
    rw [← hP, blockDisplay4x4_apply]
    have h0 : (⟨(2 * k₀.1 + i₀.1) % 2, by omega⟩ : Fin 2) = i₀ := by ext; simp; omega
    have h1 : (⟨(2 * k₁.1 + i₁.1) % 2, by omega⟩ : Fin 2) = i₁ := by ext; simp; omega
    have h2 : (⟨(2 * k₀.1 + i₀.1) / 2, by omega⟩ : Fin 2) = k₀ := by ext; simp; omega
    have h3 : (⟨(2 * k₁.1 + i₁.1) / 2, by omega⟩ : Fin 2) = k₁ := by ext; simp; omega
    rw [h0, h1, h2, h3]
  have hu : U.entry (mkIdx22 k₀ k₁) idx11 = MU k₀ k₁ := by rw [← hU, colDisplay2x2_apply]
  rw [hp, hu]

/-- Helper proving `conjTranspose P = P` from a symmetric `4 × 4` block-matrix display `M`. -/
private theorem conjTranspose_eq_self_of_blockDisplay4x4 {P : EinsteinTensor ![2, 2] ![2, 2] ℝ}
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hP : blockDisplay4x4 ℝ P = M)
    (hsymm : ∀ a0 a1 b0 b1 : Fin 2,
      M ⟨2 * b0.1 + a0.1, by omega⟩ ⟨2 * b1.1 + a1.1, by omega⟩ =
        M ⟨2 * a0.1 + b0.1, by omega⟩ ⟨2 * a1.1 + b1.1, by omega⟩) :
    conjTranspose P = P := by
  ext i j
  have hmem : ∀ u v : (m : Fin 2) → Fin (![2, 2] m),
      P.entry u v = M ⟨2 * (v 0).1 + (u 0).1, by
          have h0 := (v 0).is_lt; have h1 := (u 0).is_lt; simp at h0 h1; omega⟩
        ⟨2 * (v 1).1 + (u 1).1, by
          have h0 := (v 1).is_lt; have h1 := (u 1).is_lt; simp at h0 h1; omega⟩ := by
    intro u v; rw [← (blockDisplay4x4 ℝ).symm_apply_apply P, hP]; rfl
  rw [conjTranspose_entry, star_trivial, hmem j i, hmem i j]
  have hf : ∀ k : Fin (![2, 2] 0), ∃ a : Fin 2, (k : ℕ) = a.1 := fun k ↦
    ⟨⟨k.1, by simpa using k.is_lt⟩, rfl⟩
  have hf1 : ∀ k : Fin (![2, 2] 1), ∃ a : Fin 2, (k : ℕ) = a.1 := fun k ↦
    ⟨⟨k.1, by simpa using k.is_lt⟩, rfl⟩
  obtain ⟨a0, ha0⟩ := hf (i 0); obtain ⟨a1, ha1⟩ := hf1 (i 1)
  obtain ⟨b0, hb0⟩ := hf (j 0); obtain ⟨b1, hb1⟩ := hf1 (j 1)
  simpa [ha0, ha1, hb0, hb1] using hsymm b0 b1 a0 a1

/-- Shared singular base tensor `A ∈ ℝ^{2 × 2 × 2 × 2}` of the illustrative examples. -/
noncomputable def exampleA : EinsteinTensor ![2, 2] ![2, 2] ℝ :=
  (blockDisplay4x4 ℝ).symm !![1, -1, 0, 0; 0, 0, -1, 0; 0, 1, 0, 0; 0, 0, 1, 0]
/-- Definitional expansion of `exampleA`. -/
theorem exampleA_def :
    exampleA = (blockDisplay4x4 ℝ).symm
      !![1, -1, 0, 0; 0, 0, -1, 0; 0, 1, 0, 0; 0, 0, 1, 0] := by rfl
/-- Partitioned `4 × 4` block-matrix display of `exampleA`. -/
@[simp, grind =] theorem blockDisplay4x4_exampleA :
    blockDisplay4x4 ℝ exampleA =
      !![1, -1, 0, 0; 0, 0, -1, 0; 0, 1, 0, 0; 0, 0, 1, 0] := by
  rw [exampleA_def, LinearEquiv.apply_symm_apply]
/-- First column tensor slice `(0, 0)` of `exampleA` equals `[[1, -1], [0, 0]]`. -/
theorem colTensor_exampleA_00 :
    sliceDisplay2x2 ℝ (colTensor exampleA (mkIdx22 0 0)) = !![1, -1; 0, 0] := by
  ext i₀ i₁; fin_cases i₀ <;> fin_cases i₁ <;> simp [exampleA_def]
/-- Second column tensor slice `(0, 1)` of `exampleA` equals `[[0, 0], [-1, 0]]`. -/
theorem colTensor_exampleA_01 :
    sliceDisplay2x2 ℝ (colTensor exampleA (mkIdx22 0 1)) = !![0, 0; -1, 0] := by
  ext i₀ i₁; fin_cases i₀ <;> fin_cases i₁ <;> simp [exampleA_def]
/-- Third column tensor slice `(1, 0)` of `exampleA` equals `[[0, 1], [0, 0]]`. -/
theorem colTensor_exampleA_10 :
    sliceDisplay2x2 ℝ (colTensor exampleA (mkIdx22 1 0)) = !![0, 1; 0, 0] := by
  ext i₀ i₁; fin_cases i₀ <;> fin_cases i₁ <;> simp [exampleA_def]
/-- Fourth column tensor slice `(1, 1)` of `exampleA` equals `[[0, 0], [1, 0]]`. -/
theorem colTensor_exampleA_11 :
    sliceDisplay2x2 ℝ (colTensor exampleA (mkIdx22 1 1)) = !![0, 0; 1, 0] := by
  ext i₀ i₁; fin_cases i₀ <;> fin_cases i₁ <;> simp [exampleA_def]
/-- Partitioned `4 × 4` block-matrix display of `conjTranspose exampleA`. -/
theorem blockDisplay4x4_conjTranspose_exampleA :
    blockDisplay4x4 ℝ (conjTranspose exampleA) =
      !![1, 0, -1, 0; 0, 0, 1, 0; 0, -1, 0, 0; 0, 1, 0, 0] := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [exampleA_def]
/-- First column tensor slice `(0, 0)` of `conjTranspose exampleA` equals `[[1, 0], [0, 0]]`. -/
theorem colTensor_conjTranspose_exampleA_00 :
    sliceDisplay2x2 ℝ (colTensor (conjTranspose exampleA) (mkIdx22 0 0)) = !![1, 0; 0, 0] := by
  ext i₀ i₁; fin_cases i₀ <;> fin_cases i₁ <;> simp [exampleA_def]
/-- Second column tensor slice `(0, 1)` of `conjTranspose exampleA` equals `[[-1, 0], [1, 0]]`. -/
theorem colTensor_conjTranspose_exampleA_01 :
    sliceDisplay2x2 ℝ (colTensor (conjTranspose exampleA) (mkIdx22 0 1)) = !![-1, 0; 1, 0] := by
  ext i₀ i₁; fin_cases i₀ <;> fin_cases i₁ <;> simp [exampleA_def]
/-- Third column tensor slice `(1, 0)` of `conjTranspose exampleA` equals `[[0, -1], [0, 1]]`. -/
theorem colTensor_conjTranspose_exampleA_10 :
    sliceDisplay2x2 ℝ (colTensor (conjTranspose exampleA) (mkIdx22 1 0)) = !![0, -1; 0, 1] := by
  ext i₀ i₁; fin_cases i₀ <;> fin_cases i₁ <;> simp [exampleA_def]
/-- Fourth column tensor slice `(1, 1)` of `conjTranspose exampleA` vanishes identically. -/
theorem colTensor_conjTranspose_exampleA_11 :
    colTensor (conjTranspose exampleA) (mkIdx22 1 1) = 0 := by
  apply (sliceDisplay2x2 ℝ).injective
  ext i₀ i₁; fin_cases i₀ <;> fin_cases i₁ <;> simp [exampleA_def]
/-- `2 × 2` matrix display of the `(1, 1)` column slice of `conjTranspose exampleA` is zero. -/
theorem sliceDisplay2x2_colTensor_conjTranspose_exampleA_11 :
    sliceDisplay2x2 ℝ (colTensor (conjTranspose exampleA) (mkIdx22 1 1)) = !![0, 0; 0, 0] := by
  rw [colTensor_conjTranspose_exampleA_11, map_zero]
  ext i₀ i₁; fin_cases i₀ <;> fin_cases i₁ <;> simp

/-- Shared single-entry unit core tensor `B = 1 ∈ ℝ^{1 × 1 × 1 × 1}`. -/
noncomputable def exampleB : EinsteinTensor ![1, 1] ![1, 1] ℝ := identityTensor ![1, 1] ℝ
/-- Definitional expansion of `exampleB`. -/
theorem exampleB_def : exampleB = identityTensor ![1, 1] ℝ := by rfl
/-- Scalar value of `exampleB` under `scalar1111Equiv` is `1`. -/
@[grind =] theorem scalar1111Equiv_exampleB : scalar1111Equiv ℝ exampleB = 1 := by
  rw [exampleB_def, scalar1111Equiv_identityTensor]
/-- `exampleB` is an invertible tensor. -/
theorem isInvertibleTensor_exampleB : IsInvertibleTensor exampleB := by
  rw [exampleB_def]; exact isInvertibleTensor_identityTensor ![1, 1] ℝ
/-- The Moore–Penrose inverse of `exampleB` is `exampleB`. -/
@[simp, grind =] theorem mpInv_exampleB : mpInv exampleB = exampleB := by
  rw [exampleB_def, mpInv_identityTensor]
/-- `exampleA` is not invertible because its `(1, 1)` row slice vanishes identically. -/
theorem not_isInvertibleTensor_exampleA : ¬ IsInvertibleTensor exampleA := by
  intro hA
  obtain ⟨X, hAX, _⟩ := isInvertibleTensor_iff.mp hA
  have h11 := congrArg (fun T ↦ T.entry (mkIdx22 1 1) (mkIdx22 1 1)) hAX
  rw [einsteinProd_entry, identityTensor_entry_self, sum_mkIdx22, Fin.sum_univ_two] at h11
  simp [Fin.sum_univ_two, exampleA_def] at h11
/-- Explicit rational tensor representing the Moore–Penrose inverse `A†` of `exampleA`. -/
noncomputable def exampleAMpInv : EinsteinTensor ![2, 2] ![2, 2] ℝ :=
  (blockDisplay4x4 ℝ).symm !![1, 0, 0, 0; 1, 0, 1, 0; 0, -1 / 2, 0, 0; 0, 1 / 2, 0, 0]
/-- Definitional expansion of `exampleAMpInv`. -/
theorem exampleAMpInv_def :
    exampleAMpInv = (blockDisplay4x4 ℝ).symm
      !![1, 0, 0, 0; 1, 0, 1, 0; 0, -1 / 2, 0, 0; 0, 1 / 2, 0, 0] := by rfl
/-- Partitioned `4 × 4` block-matrix display of `exampleAMpInv`. -/
@[simp, grind =] theorem blockDisplay4x4_exampleAMpInv :
    blockDisplay4x4 ℝ exampleAMpInv =
      !![1, 0, 0, 0; 1, 0, 1, 0; 0, -1 / 2, 0, 0; 0, 1 / 2, 0, 0] := by
  rw [exampleAMpInv_def, LinearEquiv.apply_symm_apply]

/-- `exampleAMpInv` satisfies all four Moore–Penrose equations for `exampleA`. -/
theorem isMoorePenroseTensor_exampleA : IsMoorePenroseTensor exampleA exampleAMpInv := by
  have hAX : blockDisplay4x4 ℝ (einsteinProd exampleA exampleAMpInv) =
      !![1, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0] := by
    ext r c; rw [blockDisplay4x4_einsteinProd_apply, blockDisplay4x4_exampleA,
      blockDisplay4x4_exampleAMpInv]
    fin_cases r <;> fin_cases c <;> simp [Fin.sum_univ_two]
    norm_num
  have hXA : blockDisplay4x4 ℝ (einsteinProd exampleAMpInv exampleA) =
      !![1, 0, 0, 1 / 2; 0, 0, 0, -1 / 2; 0, 0, 0, -1 / 2; 1, 0, 0, 1 / 2] := by
    ext r c; rw [blockDisplay4x4_einsteinProd_apply, blockDisplay4x4_exampleAMpInv,
      blockDisplay4x4_exampleA]
    fin_cases r <;> fin_cases c <;> simp [Fin.sum_univ_two] <;> norm_num
  have hAApA : blockDisplay4x4 ℝ (einsteinProd (einsteinProd exampleA exampleAMpInv) exampleA) =
      blockDisplay4x4 ℝ exampleA := by
    rw [blockDisplay4x4_exampleA]
    exact blockDisplay4x4_einsteinProd_of_eq hAX blockDisplay4x4_exampleA fun r c ↦ by
      fin_cases r <;> fin_cases c <;> simp [Fin.sum_univ_two]
  have hApAAp : blockDisplay4x4 ℝ
      (einsteinProd (einsteinProd exampleAMpInv exampleA) exampleAMpInv) =
      blockDisplay4x4 ℝ exampleAMpInv := by
    rw [blockDisplay4x4_exampleAMpInv]
    exact blockDisplay4x4_einsteinProd_of_eq hXA blockDisplay4x4_exampleAMpInv fun r c ↦ by
      fin_cases r <;> fin_cases c <;> simp [Fin.sum_univ_two] <;> norm_num
  rw [isMoorePenroseTensor_def]
  refine ⟨(blockDisplay4x4 ℝ).injective hAApA, (blockDisplay4x4 ℝ).injective hApAAp, ?_, ?_⟩
  · exact conjTranspose_eq_self_of_blockDisplay4x4 hAX fun a0 a1 b0 b1 ↦ by
      fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;> simp
  · exact conjTranspose_eq_self_of_blockDisplay4x4 hXA fun a0 a1 b0 b1 ↦ by
      fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;> simp
/-- The canonical Moore–Penrose inverse `mpInv exampleA` equals `exampleAMpInv`. -/
theorem mpInv_exampleA : mpInv exampleA = exampleAMpInv :=
  mpInv_eq_iff_isMoorePenroseTensor.mpr isMoorePenroseTensor_exampleA
/-- Partitioned `4 × 4` block-matrix display of `mpInv exampleA`. -/
theorem blockDisplay4x4_mpInv_exampleA :
    blockDisplay4x4 ℝ (mpInv exampleA) =
      !![1, 0, 0, 0; 1, 0, 1, 0; 0, -1 / 2, 0, 0; 0, 1 / 2, 0, 0] := by
  rw [mpInv_exampleA, blockDisplay4x4_exampleAMpInv]

/-- The unfolding rank of `exampleA` is `3`. -/
theorem unfoldingRank_exampleA : unfoldingRank exampleA = 3 := by
  have hprod : (∏ m : Fin 2, ![2, 2] m) = 4 := by decide
  have hne : unfoldingRank exampleA ≠ 4 := by
    rw [← hprod]
    exact mt (isInvertibleTensor_iff_unfoldingRank_eq exampleA).mpr not_isInvertibleTensor_exampleA
  have hle : unfoldingRank exampleA ≤ 4 := by
    rw [unfoldingRank_def]
    exact (Matrix.rank_le_card_height (unfold exampleA)).trans (by simp [hprod])
  set P := einsteinProd exampleA exampleAMpInv
  have hP_le : (unfold P).rank ≤ unfoldingRank exampleA := by
    rw [unfoldingRank_def, unfold_einsteinProd]
    exact Matrix.rank_mul_le_left (unfold exampleA) (unfold exampleAMpInv)
  let r₀ := unfoldIndex ![2, 2] (mkIdx22 0 0)
  let r₁ := unfoldIndex ![2, 2] (mkIdx22 0 1)
  let r₂ := unfoldIndex ![2, 2] (mkIdx22 1 0)
  let f : Fin 3 → Fin (∏ m : Fin 2, ![2, 2] m) := ![r₀, r₁, r₂]
  have hf_inj : Function.Injective f := by
    intro a b hab; fin_cases a <;> fin_cases b
    all_goals first | rfl | (
      have hidx := (unfoldIndex ![2, 2]).injective (by simpa [f, r₀, r₁, r₂] using hab)
      have h0 := congrArg (fun x ↦ x 0) hidx; have h1 := congrArg (fun x ↦ x 1) hidx
      simp at h0 h1)
  have hP_entry : ∀ i j, P.entry i j =
      if i 0 = j 0 ∧ i 1 = j 1 ∧ ¬(i 0 = ⟨1, by decide⟩ ∧ i 1 = ⟨1, by decide⟩) then 1 else 0 := by
    intro i j
    rw [einsteinProd_entry, sum_mkIdx22]
    have hi0 : i 0 = ⟨0, by decide⟩ ∨ i 0 = ⟨1, by decide⟩ := by
      rcases i 0 with ⟨_ | _ | _, hi⟩ <;> [left; right; simp at hi] <;> rfl
    have hi1 : i 1 = ⟨0, by decide⟩ ∨ i 1 = ⟨1, by decide⟩ := by
      rcases i 1 with ⟨_ | _ | _, hi⟩ <;> [left; right; simp at hi] <;> rfl
    have hj0 : j 0 = ⟨0, by decide⟩ ∨ j 0 = ⟨1, by decide⟩ := by
      rcases j 0 with ⟨_ | _ | _, hj⟩ <;> [left; right; simp at hj] <;> rfl
    have hj1 : j 1 = ⟨0, by decide⟩ ∨ j 1 = ⟨1, by decide⟩ := by
      rcases j 1 with ⟨_ | _ | _, hj⟩ <;> [left; right; simp at hj] <;> rfl
    have hi_eq : i = mkIdx22 (i 0) (i 1) := (mkIdx22_eta i).symm
    have hj_eq : j = mkIdx22 (j 0) (j 1) := (mkIdx22_eta j).symm
    rw [hi_eq, hj_eq]
    rcases hi0 with h0 | h0 <;> rcases hi1 with h1 | h1 <;>
      rcases hj0 with k0 | k0 <;> rcases hj1 with k1 | k1 <;>
      (first
        | (simp [h0, h1, k0, k1, Fin.sum_univ_two, exampleA_def, exampleAMpInv_def]; norm_num)
        | simp [h0, h1, k0, k1, Fin.sum_univ_two, exampleA_def, exampleAMpInv_def])
  have hP_fix : ∀ k : Fin 3, (unfold P).mulVecLin (Pi.single (f k) 1) = Pi.single (f k) 1 := by
    intro k; ext r
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_smul,
      smul_eq_mul, Matrix.col_apply, unfold_apply]
    have hnot11 : ¬(((unfoldIndex ![2, 2]).symm (f k)) 0 = ⟨1, by decide⟩ ∧
        ((unfoldIndex ![2, 2]).symm (f k)) 1 = ⟨1, by decide⟩) := by
      fin_cases k <;> simp [f, r₀, r₁, r₂]
    rw [hP_entry]
    by_cases hr : r = f k
    · subst hr
      rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn ⟨rfl, rfl, hnot11⟩)), Pi.single_eq_same,
        mul_one]
    · have hne_symm : (unfoldIndex ![2, 2]).symm r ≠ (unfoldIndex ![2, 2]).symm (f k) :=
        fun h ↦ hr ((unfoldIndex ![2, 2]).symm.injective h)
      have hne_coord : ¬(((unfoldIndex ![2, 2]).symm r) 0 = ((unfoldIndex ![2, 2]).symm (f k)) 0 ∧
          ((unfoldIndex ![2, 2]).symm r) 1 = ((unfoldIndex ![2, 2]).symm (f k)) 1) := by
        intro ⟨h0, h1⟩
        exact hne_symm (by rw [← mkIdx22_eta ((unfoldIndex ![2, 2]).symm r),
          ← mkIdx22_eta ((unfoldIndex ![2, 2]).symm (f k)), h0, h1])
      rw [Pi.single_eq_of_ne hr,
        ite_eq_right_iff.mpr fun (hc : _ ∧ _ ∧ _) ↦ False.elim (hne_coord ⟨hc.1, hc.2.1⟩),
        mul_zero]
  let g : Fin 3 → LinearMap.range (unfold P).mulVecLin := fun k ↦
    ⟨Pi.single (f k) 1, Pi.single (f k) 1, hP_fix k⟩
  have hg_li : LinearIndependent ℝ g := by
    rw [Fintype.linearIndependent_iff]; intro c hc k
    have hc_val := congrArg (fun v : LinearMap.range (unfold P).mulVecLin ↦ (v : _ → ℝ) (f k)) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
      Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, g, smul_eq_mul] at hc_val
    rw [Finset.sum_eq_single k] at hc_val
    · simpa using hc_val
    · intro b _ hb; rw [Pi.single_eq_of_ne (fun h ↦ hb (hf_inj h.symm)), mul_zero]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  have h3_le : 3 ≤ (unfold P).rank := by
    change 3 ≤ Module.finrank ℝ (LinearMap.range (unfold P).mulVecLin)
    simpa using hg_li.fintype_card_le_finrank
  omega

end BlockDisplayAndSharedTensors

/-! ### 3. Purely orthogonal update example -/

section OrthogonalUpdateExample

/-- Left update factor `U = [[0, 0], [0, 1]] ∈ ℝ^{2 × 2 × 1 × 1}` for the orthogonal update
example. -/
noncomputable def example1U : EinsteinTensor ![2, 2] ![1, 1] ℝ :=
  (colDisplay2x2 ℝ).symm !![0, 0; 0, 1]
/-- Definitional expansion of `example1U`. -/
theorem example1U_def : example1U = (colDisplay2x2 ℝ).symm !![0, 0; 0, 1] := by rfl
/-- `2 × 2` matrix display of `example1U`. -/
@[simp, grind =] theorem colDisplay2x2_example1U :
    colDisplay2x2 ℝ example1U = !![0, 0; 0, 1] := by
  rw [example1U_def, LinearEquiv.apply_symm_apply]
/-- Right update factor `V = [[0, 1], [0, 1]] ∈ ℝ^{1 × 1 × 2 × 2}` for the orthogonal update
example. -/
noncomputable def example1V : EinsteinTensor ![1, 1] ![2, 2] ℝ :=
  (rowDisplay2x2 ℝ).symm !![0, 1; 0, 1]
/-- Definitional expansion of `example1V`. -/
theorem example1V_def : example1V = (rowDisplay2x2 ℝ).symm !![0, 1; 0, 1] := by rfl
/-- `2 × 2` matrix display of `example1V`. -/
@[simp, grind =] theorem rowDisplay2x2_example1V :
    rowDisplay2x2 ℝ example1V = !![0, 1; 0, 1] := by
  rw [example1V_def, LinearEquiv.apply_symm_apply]
/-- Orthogonal component `Y₁ = U` in the orthogonal update example. -/
noncomputable def example1Y₁ : EinsteinTensor ![2, 2] ![1, 1] ℝ := example1U
/-- Definitional expansion of `example1Y₁`. -/
theorem example1Y₁_def : example1Y₁ = example1U := by rfl
/-- Orthogonal component `Y₂ = Vᴴ` in the orthogonal update example. -/
noncomputable def example1Y₂ : EinsteinTensor ![2, 2] ![1, 1] ℝ := conjTranspose example1V
/-- Definitional expansion of `example1Y₂`. -/
theorem example1Y₂_def : example1Y₂ = conjTranspose example1V := by rfl
/-- `2 × 2` matrix display of `example1Y₂` equals `[[0, 1], [0, 1]]`. -/
@[simp, grind =] theorem colDisplay2x2_example1Y₂ :
    colDisplay2x2 ℝ example1Y₂ = !![0, 1; 0, 1] := by
  ext i₀ i₁; fin_cases i₀ <;> fin_cases i₁ <;> simp [example1Y₂_def, example1V_def]
/-- Perturbed tensor `S = A + U ⋆ B ⋆ V` in the orthogonal update example. -/
noncomputable def example1S : EinsteinTensor ![2, 2] ![2, 2] ℝ :=
  exampleA + einsteinProd example1U (einsteinProd exampleB example1V)
/-- Definitional expansion of `example1S`. -/
theorem example1S_def :
    example1S = exampleA + einsteinProd example1U (einsteinProd exampleB example1V) := by rfl
/-- Kronecker contraction representation `(U ⊗ Vᴴ) ⋆_4 vec(B)` of the perturbation term
`U ⋆_2 B ⋆_2 V` in `example1S`. -/
theorem vecEinsteinEquiv_example1_perturbation :
    vecEinsteinEquiv ℝ (einsteinProd example1U (einsteinProd exampleB example1V)) =
      einsteinProd (tensorKronecker example1U (conjTranspose example1V))
        (vecEinsteinEquiv ℝ exampleB) := by
  rw [← einsteinProd_assoc, vecEinsteinEquiv_einsteinProd_einsteinProd_real]
/-- Partitioned `4 × 4` block-matrix display of the perturbation `U ⋆ B ⋆ V` in `example1S`. -/
theorem blockDisplay4x4_example1_perturbation :
    blockDisplay4x4 ℝ (einsteinProd example1U (einsteinProd exampleB example1V)) =
      !![0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 1] := by
  rw [exampleB_def, identityTensor_einsteinProd]
  ext r c; fin_cases r <;> fin_cases c <;> simp [einsteinProd_entry, example1U_def, example1V_def]
/-- Partitioned `4 × 4` block-matrix display of `example1S`. -/
theorem blockDisplay4x4_example1S :
    blockDisplay4x4 ℝ example1S = !![1, -1, 0, 0; 0, 0, -1, 1; 0, 1, 0, 0; 0, 0, 1, 1] := by
  rw [example1S_def, map_add, blockDisplay4x4_exampleA, blockDisplay4x4_example1_perturbation]
  ext r c; fin_cases r <;> fin_cases c <;> simp
/-- `example1Y₁` has columns orthogonal to `colSpace exampleA`. -/
theorem colsOrthogonalToColSpace_example1Y₁ : ColsOrthogonalToColSpace exampleA example1Y₁ := by
  rw [colsOrthogonalToColSpace_iff_einsteinProd_conjTranspose_eq_zero]
  apply (colDisplay2x2 ℝ).injective
  ext j₀ j₁; fin_cases j₀ <;> fin_cases j₁ <;>
    simp [einsteinProd_entry, sum_mkIdx22, Fin.sum_univ_two, exampleA_def, example1Y₁_def,
      example1U_def]
/-- `example1Y₂` has columns orthogonal to `colSpace (conjTranspose exampleA)`. -/
theorem colsOrthogonalToColSpace_example1Y₂ :
    ColsOrthogonalToColSpace (conjTranspose exampleA) example1Y₂ := by
  rw [colsOrthogonalToColSpace_iff_einsteinProd_conjTranspose_eq_zero, conjTranspose_conjTranspose]
  apply (colDisplay2x2 ℝ).injective
  ext i₀ i₁; fin_cases i₀ <;> fin_cases i₁ <;>
    simp [einsteinProd_entry, sum_mkIdx22, Fin.sum_univ_two, exampleA_def, example1Y₂_def,
      example1V_def]
/-- The projection of `example1U` onto `colSpace exampleA` is zero. -/
theorem colSpaceProj_example1U : colSpaceProj exampleA example1U = 0 :=
  (eq_colSpaceProj_of_decomp (by simp [example1Y₁_def]) (colsInColSpace_zero exampleA)
    colsOrthogonalToColSpace_example1Y₁).symm
/-- The projection of `conjTranspose example1V` onto `colSpace (conjTranspose exampleA)` is
zero. -/
theorem colSpaceProj_conjTranspose_example1V :
    colSpaceProj (conjTranspose exampleA) (conjTranspose example1V) = 0 :=
  (eq_colSpaceProj_of_decomp (by simp [example1Y₂_def])
    (colsInColSpace_zero (conjTranspose exampleA)) colsOrthogonalToColSpace_example1Y₂).symm
/-- Gram tensor `Y₁ᴴ ⋆ Y₁` equals `identityTensor ![1, 1] ℝ`. -/
theorem gram_example1Y₁ :
    einsteinProd (conjTranspose example1Y₁) example1Y₁ = identityTensor ![1, 1] ℝ := by
  apply (scalar1111Equiv ℝ).injective
  simp [einsteinProd_entry, sum_mkIdx22, Fin.sum_univ_two, example1Y₁_def, example1U_def]
/-- `Y₁ᴴ ⋆ Y₁` is invertible in the orthogonal update example. -/
theorem isInvertibleTensor_gram_example1Y₁ :
    IsInvertibleTensor (einsteinProd (conjTranspose example1Y₁) example1Y₁) := by
  rw [gram_example1Y₁]; exact isInvertibleTensor_identityTensor ![1, 1] ℝ
/-- Gram tensor `Y₂ᴴ ⋆ Y₂` equals `2 • identityTensor ![1, 1] ℝ`. -/
theorem gram_example1Y₂ :
    einsteinProd (conjTranspose example1Y₂) example1Y₂ = (2 : ℝ) • identityTensor ![1, 1] ℝ := by
  apply (scalar1111Equiv ℝ).injective
  simp [einsteinProd_entry, sum_mkIdx22, Fin.sum_univ_two, example1Y₂_def, example1V_def]; norm_num
/-- `Y₂ᴴ ⋆ Y₂` is invertible in the orthogonal update example. -/
theorem isInvertibleTensor_gram_example1Y₂ :
    IsInvertibleTensor (einsteinProd (conjTranspose example1Y₂) example1Y₂) := by
  rw [gram_example1Y₂, isInvertibleTensor_iff]
  refine ⟨(1 / 2 : ℝ) • identityTensor ![1, 1] ℝ, ?_, ?_⟩
  · simp [einsteinProd_smul, smul_smul]
  · simp [smul_einsteinProd, smul_smul]
/-- Moore–Penrose inverse `(Y₂ᴴ ⋆ Y₂)†` equals `(1 / 2) • identityTensor ![1, 1] ℝ`. -/
theorem mpInv_gram_example1Y₂ :
    mpInv (einsteinProd (conjTranspose example1Y₂) example1Y₂) =
      (1 / 2 : ℝ) • identityTensor ![1, 1] ℝ := by
  rw [gram_example1Y₂, mpInv_smul, mpInv_identityTensor]; norm_num
/-- Auxiliary tensor `E₁ = auxTensorE example1Y₁` equals `example1Y₁` (`[[0, 0], [0, 1]]`). -/
theorem auxTensorE_example1Y₁ : auxTensorE example1Y₁ = example1Y₁ := by
  rw [auxTensorE_def, gram_example1Y₁, mpInv_identityTensor, einsteinProd_identityTensor]
/-- `2 × 2` matrix display of `auxTensorE example1Y₁` equals `[[0, 0], [0, 1]]`. -/
theorem colDisplay2x2_auxTensorE_example1Y₁ :
    colDisplay2x2 ℝ (auxTensorE example1Y₁) = !![0, 0; 0, 1] := by
  rw [auxTensorE_example1Y₁, example1Y₁_def, colDisplay2x2_example1U]
/-- Auxiliary tensor `E₂ = auxTensorE example1Y₂` equals `(1 / 2) • example1Y₂`. -/
theorem auxTensorE_example1Y₂ : auxTensorE example1Y₂ = (1 / 2 : ℝ) • example1Y₂ := by
  rw [auxTensorE_def, mpInv_gram_example1Y₂, einsteinProd_smul, einsteinProd_identityTensor]
/-- `2 × 2` matrix display of `auxTensorE example1Y₂` equals `[[0, 1 / 2], [0, 1 / 2]]`. -/
theorem colDisplay2x2_auxTensorE_example1Y₂ :
    colDisplay2x2 ℝ (auxTensorE example1Y₂) = !![0, 1 / 2; 0, 1 / 2] := by
  rw [auxTensorE_example1Y₂, map_smul, colDisplay2x2_example1Y₂]
  ext i₀ i₁; fin_cases i₀ <;> fin_cases i₁ <;> simp
/-- Partitioned `4 × 4` block-matrix display of `E₂ ⋆ B† ⋆ E₁ᴴ` in the orthogonal update
example. -/
theorem blockDisplay4x4_example1_rankOneCorrection :
    blockDisplay4x4 ℝ
      (einsteinProd (auxTensorE example1Y₂)
        (einsteinProd (mpInv exampleB) (conjTranspose (auxTensorE example1Y₁)))) =
      !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1 / 2; 0, 0, 0, 1 / 2] := by
  rw [mpInv_exampleB, exampleB_def, identityTensor_einsteinProd, auxTensorE_example1Y₁,
    auxTensorE_example1Y₂]
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [einsteinProd_entry, example1Y₁_def, example1U_def, example1Y₂_def, example1V_def]
/-- Explicit rational tensor representing the Moore–Penrose inverse (and tensor inverse) of
`example1S`. -/
noncomputable def example1SMpInv : EinsteinTensor ![2, 2] ![2, 2] ℝ :=
  (blockDisplay4x4 ℝ).symm !![1, 0, 0, 0; 1, 0, 1, 0; 0, -1 / 2, 0, 1 / 2; 0, 1 / 2, 0, 1 / 2]
/-- Definitional expansion of `example1SMpInv`. -/
theorem example1SMpInv_def :
    example1SMpInv = (blockDisplay4x4 ℝ).symm
      !![1, 0, 0, 0; 1, 0, 1, 0; 0, -1 / 2, 0, 1 / 2; 0, 1 / 2, 0, 1 / 2] := by rfl
/-- Partitioned `4 × 4` block-matrix display of `example1SMpInv`. -/
@[simp, grind =] theorem blockDisplay4x4_example1SMpInv :
    blockDisplay4x4 ℝ example1SMpInv =
      !![1, 0, 0, 0; 1, 0, 1, 0; 0, -1 / 2, 0, 1 / 2; 0, 1 / 2, 0, 1 / 2] := by
  rw [example1SMpInv_def, LinearEquiv.apply_symm_apply]

/-- Moore–Penrose Sherman–Morrison–Woodbury formula for `example1S`, derived directly by invoking
`mpInv_add_einsteinProd_woodbury_of_orthogonal`. -/
theorem mpInv_example1S_woodbury :
    mpInv example1S =
      mpInv exampleA +
        einsteinProd (auxTensorE example1Y₂)
          (einsteinProd (mpInv exampleB) (conjTranspose (auxTensorE example1Y₁))) := by
  have hE₁Y₁ : einsteinProd (conjTranspose (auxTensorE example1Y₁)) example1Y₁ =
      identityTensor ![1, 1] ℝ :=
    einsteinProd_conjTranspose_auxTensorE_eq_identity isInvertibleTensor_gram_example1Y₁
  have hY₂E₂ : einsteinProd (conjTranspose example1Y₂) (auxTensorE example1Y₂) =
      identityTensor ![1, 1] ℝ :=
    einsteinProd_conjTranspose_self_auxTensorE_eq_identity isInvertibleTensor_gram_example1Y₂
  rw [example1S_def]
  refine mpInv_add_einsteinProd_woodbury_of_orthogonal
    example1Y₁_def.symm colsOrthogonalToColSpace_example1Y₁
    example1Y₂_def.symm colsOrthogonalToColSpace_example1Y₂ ?_ ?_ ?_ ?_
  · rw [einsteinProd_assoc (einsteinProd (auxTensorE example1Y₂) (mpInv exampleB)) _ example1Y₁,
      hE₁Y₁, einsteinProd_identityTensor, mpInv_exampleB, exampleB_def, einsteinProd_identityTensor,
      einsteinProd_identityTensor]
  · exact einsteinProd_conjTranspose_auxTensorE_self example1Y₁
  · rw [einsteinProd_assoc exampleB (conjTranspose example1Y₂) (auxTensorE example1Y₂), hY₂E₂,
      einsteinProd_identityTensor, mpInv_exampleB, exampleB_def, identityTensor_einsteinProd,
      identityTensor_einsteinProd]
  · exact auxTensorE_einsteinProd_conjTranspose_auxTensorE example1Y₂
/-- Exact evaluation `mpInv example1S = example1SMpInv` deduced from `mpInv_example1S_woodbury`. -/
theorem mpInv_example1S : mpInv example1S = example1SMpInv := by
  apply (blockDisplay4x4 ℝ).injective
  rw [mpInv_example1S_woodbury, map_add, blockDisplay4x4_mpInv_exampleA,
    blockDisplay4x4_example1_rankOneCorrection, blockDisplay4x4_example1SMpInv]
  ext r c; fin_cases r <;> fin_cases c <;> simp
/-- Partitioned `4 × 4` block-matrix display of `mpInv example1S`. -/
theorem blockDisplay4x4_mpInv_example1S :
    blockDisplay4x4 ℝ (mpInv example1S) =
      !![1, 0, 0, 0; 1, 0, 1, 0; 0, -1 / 2, 0, 1 / 2; 0, 1 / 2, 0, 1 / 2] := by
  rw [mpInv_example1S, blockDisplay4x4_example1SMpInv]
/-- Helper displaying `blockDisplay4x4 ℝ (identityTensor ![2, 2] ℝ)`. -/
private theorem blockDisplay4x4_identityTensor22 :
    blockDisplay4x4 ℝ (identityTensor ![2, 2] ℝ) =
      !![1, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 1] := by
  ext r c
  rw [blockDisplay4x4_apply, identityTensor_entry_eq_ite]
  have heq : (mkIdx22 ⟨r.1 % 2, by omega⟩ ⟨c.1 % 2, by omega⟩ =
      mkIdx22 ⟨r.1 / 2, by omega⟩ ⟨c.1 / 2, by omega⟩) ↔
      (r.1 % 2 = r.1 / 2 ∧ c.1 % 2 = c.1 / 2) := by
    refine ⟨fun h ↦ ⟨Fin.ext_iff.mp (congrArg (fun f ↦ f 0) h),
        Fin.ext_iff.mp (congrArg (fun f ↦ f 1) h)⟩,
      fun ⟨h0, h1⟩ ↦ ?_⟩
    funext m; rcases m with ⟨_ | _ | n, hm⟩
    · exact Fin.ext h0
    · exact Fin.ext h1
    · omega
  by_cases h : mkIdx22 ⟨r.1 % 2, by omega⟩ ⟨c.1 % 2, by omega⟩ =
      mkIdx22 ⟨r.1 / 2, by omega⟩ ⟨c.1 / 2, by omega⟩
  · have h' := heq.mp h
    rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h))]
    fin_cases r <;> fin_cases c <;> simp_all
  · have h' := mt heq.mpr h
    rw [ite_eq_right_iff.mpr (fun hn ↦ False.elim (h hn))]
    fin_cases r <;> fin_cases c <;> simp_all
/-- `example1SMpInv` is a two-sided Einstein tensor inverse of `example1S`. -/
theorem isTensorInverse_example1S : IsTensorInverse example1S example1SMpInv := by
  have hS : blockDisplay4x4 ℝ example1S =
      !![1, -1, 0, 0; 0, 0, -1, 1; 0, 1, 0, 0; 0, 0, 1, 1] := blockDisplay4x4_example1S
  rw [isTensorInverse_def]
  refine ⟨?_, ?_⟩ <;> apply (blockDisplay4x4 ℝ).injective <;> rw [blockDisplay4x4_identityTensor22]
  · ext r c; rw [blockDisplay4x4_einsteinProd_apply, hS, blockDisplay4x4_example1SMpInv]
    fin_cases r <;> fin_cases c <;> simp [Fin.sum_univ_two] <;> norm_num
  · ext r c; rw [blockDisplay4x4_einsteinProd_apply, blockDisplay4x4_example1SMpInv, hS]
    fin_cases r <;> fin_cases c <;> simp [Fin.sum_univ_two] <;> norm_num
/-- `example1S` is an invertible tensor. -/
theorem isInvertibleTensor_example1S : IsInvertibleTensor example1S :=
  isInvertibleTensor_iff.mpr
    ⟨example1SMpInv, (isTensorInverse_def _ _).mp isTensorInverse_example1S⟩
/-- For `example1S`, the two-sided tensor inverse `tensorInv example1S` coincides with
`mpInv example1S`. -/
theorem tensorInv_example1S : tensorInv example1S = mpInv example1S :=
  isInvertibleTensor_example1S.mpInv_eq_tensorInv.symm
/-- Exact evaluation `tensorInv example1S = example1SMpInv`. -/
theorem tensorInv_example1S_eq : tensorInv example1S = example1SMpInv := by
  rw [tensorInv_example1S, mpInv_example1S]

end OrthogonalUpdateExample

/-! ### 4. Non-zero column-space projection update example -/

section GeneralProjectionExample

/-- Left update factor `U = [[0, 1], [0, 1]] ∈ ℝ^{2 × 2 × 1 × 1}` with non-zero column-space
component. -/
noncomputable def example2U : EinsteinTensor ![2, 2] ![1, 1] ℝ :=
  (colDisplay2x2 ℝ).symm !![0, 1; 0, 1]
/-- Definitional expansion of `example2U`. -/
theorem example2U_def : example2U = (colDisplay2x2 ℝ).symm !![0, 1; 0, 1] := by rfl
/-- `2 × 2` matrix display of `example2U`. -/
@[simp, grind =] theorem colDisplay2x2_example2U :
    colDisplay2x2 ℝ example2U = !![0, 1; 0, 1] := by
  rw [example2U_def, LinearEquiv.apply_symm_apply]
/-- Right update factor `V = [[0, 0], [0, 2]] ∈ ℝ^{1 × 1 × 2 × 2}` with non-zero column-space
component. -/
noncomputable def example2V : EinsteinTensor ![1, 1] ![2, 2] ℝ :=
  (rowDisplay2x2 ℝ).symm !![0, 0; 0, 2]
/-- Definitional expansion of `example2V`. -/
theorem example2V_def : example2V = (rowDisplay2x2 ℝ).symm !![0, 0; 0, 2] := by rfl
/-- `2 × 2` matrix display of `example2V`. -/
@[simp, grind =] theorem rowDisplay2x2_example2V :
    rowDisplay2x2 ℝ example2V = !![0, 0; 0, 2] := by
  rw [example2V_def, LinearEquiv.apply_symm_apply]
/-- Perturbed tensor `S = A + U ⋆ B ⋆ V` in the general projection update example. -/
noncomputable def example2S : EinsteinTensor ![2, 2] ![2, 2] ℝ :=
  exampleA + einsteinProd example2U (einsteinProd exampleB example2V)
/-- Definitional expansion of `example2S`. -/
theorem example2S_def :
    example2S = exampleA + einsteinProd example2U (einsteinProd exampleB example2V) := by rfl
/-- Kronecker contraction representation `(U ⊗ Vᴴ) ⋆_4 vec(B)` of the perturbation term
`U ⋆_2 B ⋆_2 V` in `example2S`. -/
theorem vecEinsteinEquiv_example2_perturbation :
    vecEinsteinEquiv ℝ (einsteinProd example2U (einsteinProd exampleB example2V)) =
      einsteinProd (tensorKronecker example2U (conjTranspose example2V))
        (vecEinsteinEquiv ℝ exampleB) := by
  rw [← einsteinProd_assoc, vecEinsteinEquiv_einsteinProd_einsteinProd_real]
/-- Partitioned `4 × 4` block-matrix display of the perturbation `U ⋆ B ⋆ V` in `example2S`. -/
theorem blockDisplay4x4_example2_perturbation :
    blockDisplay4x4 ℝ (einsteinProd example2U (einsteinProd exampleB example2V)) =
      !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 2; 0, 0, 0, 2] := by
  rw [exampleB_def, identityTensor_einsteinProd]
  ext r c; fin_cases r <;> fin_cases c <;> simp [einsteinProd_entry, example2U_def, example2V_def]
/-- Partitioned `4 × 4` block-matrix display of `example2S`. -/
theorem blockDisplay4x4_example2S :
    blockDisplay4x4 ℝ example2S = !![1, -1, 0, 0; 0, 0, -1, 0; 0, 1, 0, 2; 0, 0, 1, 2] := by
  rw [example2S_def, map_add, blockDisplay4x4_exampleA, blockDisplay4x4_example2_perturbation]
  ext r c; fin_cases r <;> fin_cases c <;> simp
/-- Column-space projection component `X₁ = [[0, 1], [0, 0]]` of `example2U` onto
`colSpace exampleA`. -/
noncomputable def example2X₁ : EinsteinTensor ![2, 2] ![1, 1] ℝ :=
  (colDisplay2x2 ℝ).symm !![0, 1; 0, 0]
/-- Definitional expansion of `example2X₁`. -/
theorem example2X₁_def : example2X₁ = (colDisplay2x2 ℝ).symm !![0, 1; 0, 0] := by rfl
/-- `2 × 2` matrix display of `example2X₁`. -/
@[simp, grind =] theorem colDisplay2x2_example2X₁ :
    colDisplay2x2 ℝ example2X₁ = !![0, 1; 0, 0] := by
  rw [example2X₁_def, LinearEquiv.apply_symm_apply]
/-- Orthogonal component `Y₁ = [[0, 0], [0, 1]]` of `example2U` relative to `colSpace exampleA`. -/
noncomputable def example2Y₁ : EinsteinTensor ![2, 2] ![1, 1] ℝ :=
  (colDisplay2x2 ℝ).symm !![0, 0; 0, 1]
/-- Definitional expansion of `example2Y₁`. -/
theorem example2Y₁_def : example2Y₁ = (colDisplay2x2 ℝ).symm !![0, 0; 0, 1] := by rfl
/-- `example2Y₁` coincides with `example1Y₁`. -/
private lemma example2Y₁_eq_example1Y₁ : example2Y₁ = example1Y₁ := by rfl
/-- `2 × 2` matrix display of `example2Y₁`. -/
@[simp, grind =] theorem colDisplay2x2_example2Y₁ :
    colDisplay2x2 ℝ example2Y₁ = !![0, 0; 0, 1] := by
  rw [example2Y₁_def, LinearEquiv.apply_symm_apply]
/-- Column-space projection component `X₂ = [[0, -1], [0, 1]]` of `conjTranspose example2V` onto
`colSpace (conjTranspose exampleA)`. -/
noncomputable def example2X₂ : EinsteinTensor ![2, 2] ![1, 1] ℝ :=
  (colDisplay2x2 ℝ).symm !![0, -1; 0, 1]
/-- Definitional expansion of `example2X₂`. -/
theorem example2X₂_def : example2X₂ = (colDisplay2x2 ℝ).symm !![0, -1; 0, 1] := by rfl
/-- `2 × 2` matrix display of `example2X₂`. -/
@[simp, grind =] theorem colDisplay2x2_example2X₂ :
    colDisplay2x2 ℝ example2X₂ = !![0, -1; 0, 1] := by
  rw [example2X₂_def, LinearEquiv.apply_symm_apply]
/-- Orthogonal component `Y₂ = [[0, 1], [0, 1]]` of `conjTranspose example2V` relative to
`colSpace (conjTranspose exampleA)`. -/
noncomputable def example2Y₂ : EinsteinTensor ![2, 2] ![1, 1] ℝ :=
  (colDisplay2x2 ℝ).symm !![0, 1; 0, 1]
/-- Definitional expansion of `example2Y₂`. -/
theorem example2Y₂_def : example2Y₂ = (colDisplay2x2 ℝ).symm !![0, 1; 0, 1] := by rfl
/-- `2 × 2` matrix display of `example2Y₂`. -/
@[simp, grind =] theorem colDisplay2x2_example2Y₂ :
    colDisplay2x2 ℝ example2Y₂ = !![0, 1; 0, 1] := by
  rw [example2Y₂_def, LinearEquiv.apply_symm_apply]
/-- `example2Y₂` coincides with `example1Y₂`. -/
theorem example2Y₂_eq_example1Y₂ : example2Y₂ = example1Y₂ := by
  apply (colDisplay2x2 ℝ).injective; rw [colDisplay2x2_example2Y₂, colDisplay2x2_example1Y₂]
/-- `example2X₁` is non-zero. -/
theorem example2X₁_ne_zero : example2X₁ ≠ 0 := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) (congrArg (colDisplay2x2 ℝ) h)
  rw [colDisplay2x2_example2X₁, map_zero] at h01; simp at h01
/-- `example2X₂` is non-zero. -/
theorem example2X₂_ne_zero : example2X₂ ≠ 0 := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) (congrArg (colDisplay2x2 ℝ) h)
  rw [colDisplay2x2_example2X₂, map_zero] at h01; simp at h01
/-- Additive decomposition `example2U = example2X₁ + example2Y₁`. -/
theorem example2U_decomp : example2U = example2X₁ + example2Y₁ := by
  apply (colDisplay2x2 ℝ).injective
  rw [map_add, colDisplay2x2_example2U, colDisplay2x2_example2X₁, colDisplay2x2_example2Y₁]
  ext i₀ i₁; fin_cases i₀ <;> fin_cases i₁ <;> simp
/-- Additive decomposition `conjTranspose example2V = example2X₂ + example2Y₂`. -/
theorem conjTranspose_example2V_decomp : conjTranspose example2V = example2X₂ + example2Y₂ := by
  apply (colDisplay2x2 ℝ).injective
  have hV : colDisplay2x2 ℝ (conjTranspose example2V) = !![0, 0; 0, 2] := by
    ext i₀ i₁; fin_cases i₀ <;> fin_cases i₁ <;> simp [example2V_def]
  rw [map_add, hV, colDisplay2x2_example2X₂, colDisplay2x2_example2Y₂]
  ext i₀ i₁; fin_cases i₀ <;> fin_cases i₁ <;> simp; norm_num
/-- Equivalent row-form decomposition `example2V = X₂ᴴ + Y₂ᴴ`. -/
theorem example2V_decomp : example2V = conjTranspose example2X₂ + conjTranspose example2Y₂ := by
  have h := congrArg conjTranspose conjTranspose_example2V_decomp
  rwa [conjTranspose_conjTranspose, conjTranspose_add] at h
/-- `example2X₁` has columns in `colSpace exampleA` (`example2X₁ = exampleA ⋆ [[0, 0], [1, 0]]`). -/
theorem colsInColSpace_example2X₁ : ColsInColSpace exampleA example2X₁ := by
  let C : EinsteinTensor ![2, 2] ![1, 1] ℝ := (colDisplay2x2 ℝ).symm !![0, 0; 1, 0]
  refine colsInColSpace_iff_exists_einsteinProd.mpr ⟨C, ?_⟩
  apply (colDisplay2x2 ℝ).injective; rw [colDisplay2x2_example2X₁]
  refine (colDisplay2x2_einsteinProd_of_eq blockDisplay4x4_exampleA
    (by simp [C] : colDisplay2x2 ℝ C = !![0, 0; 1, 0]) fun i₀ i₁ ↦ ?_).symm
  fin_cases i₀ <;> fin_cases i₁ <;> simp [Fin.sum_univ_two]
/-- `example2Y₁` has columns orthogonal to `colSpace exampleA`. -/
theorem colsOrthogonalToColSpace_example2Y₁ : ColsOrthogonalToColSpace exampleA example2Y₁ := by
  rw [example2Y₁_eq_example1Y₁]; exact colsOrthogonalToColSpace_example1Y₁
/-- `example2X₂` has columns in `colSpace (conjTranspose exampleA)`
(`example2X₂ = conjTranspose exampleA ⋆ [[0, 0], [1, 0]]`). -/
theorem colsInColSpace_example2X₂ : ColsInColSpace (conjTranspose exampleA) example2X₂ := by
  let C : EinsteinTensor ![2, 2] ![1, 1] ℝ := (colDisplay2x2 ℝ).symm !![0, 0; 1, 0]
  refine colsInColSpace_iff_exists_einsteinProd.mpr ⟨C, ?_⟩
  apply (colDisplay2x2 ℝ).injective; rw [colDisplay2x2_example2X₂]
  refine (colDisplay2x2_einsteinProd_of_eq blockDisplay4x4_conjTranspose_exampleA
    (by simp [C] : colDisplay2x2 ℝ C = !![0, 0; 1, 0]) fun j₀ j₁ ↦ ?_).symm
  fin_cases j₀ <;> fin_cases j₁ <;> simp [Fin.sum_univ_two]
/-- `example2Y₂` has columns orthogonal to `colSpace (conjTranspose exampleA)`. -/
theorem colsOrthogonalToColSpace_example2Y₂ :
    ColsOrthogonalToColSpace (conjTranspose exampleA) example2Y₂ := by
  rw [example2Y₂_eq_example1Y₂]; exact colsOrthogonalToColSpace_example1Y₂
/-- `example2X₁` is the canonical orthogonal projection `colSpaceProj exampleA example2U`. -/
theorem example2X₁_eq_colSpaceProj : example2X₁ = colSpaceProj exampleA example2U :=
  eq_colSpaceProj_of_decomp example2U_decomp colsInColSpace_example2X₁
    colsOrthogonalToColSpace_example2Y₁
/-- `example2Y₁` is the canonical orthogonal complement component
`colSpaceOrth exampleA example2U`. -/
theorem example2Y₁_eq_colSpaceOrth : example2Y₁ = colSpaceOrth exampleA example2U :=
  eq_colSpaceOrth_of_decomp example2U_decomp colsInColSpace_example2X₁
    colsOrthogonalToColSpace_example2Y₁
/-- `example2X₂` is the canonical orthogonal projection
`colSpaceProj (conjTranspose exampleA) (conjTranspose example2V)`. -/
theorem example2X₂_eq_colSpaceProj :
    example2X₂ = colSpaceProj (conjTranspose exampleA) (conjTranspose example2V) :=
  eq_colSpaceProj_of_decomp conjTranspose_example2V_decomp colsInColSpace_example2X₂
    colsOrthogonalToColSpace_example2Y₂
/-- `example2Y₂` is the canonical orthogonal complement component
`colSpaceOrth (conjTranspose exampleA) (conjTranspose example2V)`. -/
theorem example2Y₂_eq_colSpaceOrth :
    example2Y₂ = colSpaceOrth (conjTranspose exampleA) (conjTranspose example2V) :=
  eq_colSpaceOrth_of_decomp conjTranspose_example2V_decomp colsInColSpace_example2X₂
    colsOrthogonalToColSpace_example2Y₂
/-- Auxiliary tensor `auxTensorE example2Y₁` equals `example2Y₁` (`[[0, 0], [0, 1]]`). -/
theorem auxTensorE_example2Y₁ : auxTensorE example2Y₁ = example2Y₁ := by
  rw [example2Y₁_eq_example1Y₁, auxTensorE_example1Y₁]
/-- Auxiliary tensor `auxTensorE example2Y₂` equals `(1 / 2) • example2Y₂`
(`[[0, 1 / 2], [0, 1 / 2]]`). -/
theorem auxTensorE_example2Y₂ : auxTensorE example2Y₂ = (1 / 2 : ℝ) • example2Y₂ := by
  rw [example2Y₂_eq_example1Y₂, auxTensorE_example1Y₂]
/-- Intermediate `4 × 4` block-matrix display of `X₁ ⋆ E₁ᴴ`. -/
theorem blockDisplay4x4_example2_X₁_E₁ :
    blockDisplay4x4 ℝ (einsteinProd example2X₁ (conjTranspose (auxTensorE example2Y₁))) =
      !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0] := by
  rw [auxTensorE_example2Y₁]
  ext r c; fin_cases r <;> fin_cases c <;> simp [einsteinProd_entry, example2X₁_def, example2Y₁_def]
/-- Partitioned `4 × 4` block-matrix display of `A† ⋆ X₁ ⋆ E₁ᴴ`. -/
theorem blockDisplay4x4_example2_mpInvA_X₁_E₁ :
    blockDisplay4x4 ℝ
      (einsteinProd (mpInv exampleA)
        (einsteinProd example2X₁ (conjTranspose (auxTensorE example2Y₁)))) =
      !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0] :=
  blockDisplay4x4_einsteinProd_of_eq blockDisplay4x4_mpInv_exampleA
    blockDisplay4x4_example2_X₁_E₁ fun r c ↦ by
      fin_cases r <;> fin_cases c <;> simp [Fin.sum_univ_two]
/-- Intermediate `4 × 4` block-matrix display of `E₂ ⋆ X₂ᴴ`. -/
theorem blockDisplay4x4_example2_E₂_X₂ :
    blockDisplay4x4 ℝ (einsteinProd (auxTensorE example2Y₂) (conjTranspose example2X₂)) =
      !![0, 0, 0, -1 / 2; 0, 0, 0, -1 / 2; 0, 0, 0, 1 / 2; 0, 0, 0, 1 / 2] := by
  rw [auxTensorE_example2Y₂]
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [einsteinProd_entry, example2Y₂_def, example2X₂_def] <;> norm_num
/-- Partitioned `4 × 4` block-matrix display of `E₂ ⋆ X₂ᴴ ⋆ A†`. -/
theorem blockDisplay4x4_example2_E₂_X₂_mpInvA :
    blockDisplay4x4 ℝ
      (einsteinProd (auxTensorE example2Y₂)
        (einsteinProd (conjTranspose example2X₂) (mpInv exampleA))) =
      !![0, 0, 0, 0; 0, 0, 0, 0; 0, 1 / 2, 0, 0; 0, 1 / 2, 0, 0] := by
  rw [← einsteinProd_assoc]
  exact blockDisplay4x4_einsteinProd_of_eq blockDisplay4x4_example2_E₂_X₂
    blockDisplay4x4_mpInv_exampleA fun r c ↦ by
      fin_cases r <;> fin_cases c <;> simp [Fin.sum_univ_two] <;> norm_num
/-- Intermediate `2 × 2` matrix display of `A† ⋆ X₁` equals `[[0, 0], [1, 0]]`. -/
theorem colDisplay2x2_example2_mpInvA_X₁ :
    colDisplay2x2 ℝ (einsteinProd (mpInv exampleA) example2X₁) = !![0, 0; 1, 0] :=
  colDisplay2x2_einsteinProd_of_eq blockDisplay4x4_mpInv_exampleA colDisplay2x2_example2X₁
    fun j₀ j₁ ↦ by fin_cases j₀ <;> fin_cases j₁ <;> simp [Fin.sum_univ_two]
/-- Vanishing of the mixed core term `X₂ᴴ ⋆ A† ⋆ X₁ = 0` in the general projection example. -/
theorem example2_X₂_mpInvA_X₁_eq_zero :
    einsteinProd (conjTranspose example2X₂) (einsteinProd (mpInv exampleA) example2X₁) = 0 := by
  have hAX₁ : einsteinProd (mpInv exampleA) example2X₁ =
      (colDisplay2x2 ℝ).symm !![0, 0; 1, 0] := by
    apply (colDisplay2x2 ℝ).injective
    rw [colDisplay2x2_example2_mpInvA_X₁, LinearEquiv.apply_symm_apply]
  rw [hAX₁]
  apply (scalar1111Equiv ℝ).injective
  simp [einsteinProd_entry, sum_mkIdx22, Fin.sum_univ_two, example2X₂_def]
/-- Partitioned `4 × 4` block-matrix display of `E₂ ⋆ (B† + X₂ᴴ ⋆ A† ⋆ X₁) ⋆ E₁ᴴ` in the general
projection example. -/
theorem blockDisplay4x4_example2_coreCorrection :
    blockDisplay4x4 ℝ
      (einsteinProd (auxTensorE example2Y₂)
        (einsteinProd
          (mpInv exampleB +
            einsteinProd (conjTranspose example2X₂) (einsteinProd (mpInv exampleA) example2X₁))
          (conjTranspose (auxTensorE example2Y₁)))) =
      !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1 / 2; 0, 0, 0, 1 / 2] := by
  rw [example2_X₂_mpInvA_X₁_eq_zero, add_zero, example2Y₁_eq_example1Y₁, example2Y₂_eq_example1Y₂,
    blockDisplay4x4_example1_rankOneCorrection]
/-- Explicit rational tensor representing the Moore–Penrose inverse (and tensor inverse) of
`example2S`. -/
noncomputable def example2SMpInv : EinsteinTensor ![2, 2] ![2, 2] ℝ :=
  (blockDisplay4x4 ℝ).symm !![1, 0, 0, 0; 1, 0, 1, 0; 0, -1, 0, 1 / 2; 0, 0, -1, 1 / 2]
/-- Definitional expansion of `example2SMpInv`. -/
theorem example2SMpInv_def :
    example2SMpInv = (blockDisplay4x4 ℝ).symm
      !![1, 0, 0, 0; 1, 0, 1, 0; 0, -1, 0, 1 / 2; 0, 0, -1, 1 / 2] := by rfl
/-- Partitioned `4 × 4` block-matrix display of `example2SMpInv`. -/
@[simp, grind =] theorem blockDisplay4x4_example2SMpInv :
    blockDisplay4x4 ℝ example2SMpInv =
      !![1, 0, 0, 0; 1, 0, 1, 0; 0, -1, 0, 1 / 2; 0, 0, -1, 1 / 2] := by
  rw [example2SMpInv_def, LinearEquiv.apply_symm_apply]

/-- Moore–Penrose Sherman–Morrison–Woodbury formula for `example2S`, derived by invoking
`mpInv_add_einsteinProd_woodbury_of_isInvertible`. -/
theorem mpInv_example2S_woodbury_of_isInvertible :
    mpInv example2S =
      mpInv exampleA -
        einsteinProd (auxTensorE example2Y₂)
          (einsteinProd (conjTranspose example2X₂) (mpInv exampleA)) -
        einsteinProd (mpInv exampleA)
          (einsteinProd example2X₁ (conjTranspose (auxTensorE example2Y₁))) +
        einsteinProd (auxTensorE example2Y₂)
          (einsteinProd
            (mpInv exampleB +
              einsteinProd (conjTranspose example2X₂) (einsteinProd (mpInv exampleA) example2X₁))
            (conjTranspose (auxTensorE example2Y₁))) := by
  have hY₁Y₁ : IsInvertibleTensor (einsteinProd (conjTranspose example2Y₁) example2Y₁) := by
    rw [example2Y₁_eq_example1Y₁]; exact isInvertibleTensor_gram_example1Y₁
  have hY₂Y₂ : IsInvertibleTensor (einsteinProd (conjTranspose example2Y₂) example2Y₂) := by
    rw [example2Y₂_eq_example1Y₂]; exact isInvertibleTensor_gram_example1Y₂
  rw [example2S_def]
  exact mpInv_add_einsteinProd_woodbury_of_isInvertible isInvertibleTensor_exampleB
    example2U_decomp colsInColSpace_example2X₁ colsOrthogonalToColSpace_example2Y₁
    conjTranspose_example2V_decomp colsInColSpace_example2X₂ colsOrthogonalToColSpace_example2Y₂
    hY₁Y₁ hY₂Y₂
/-- Moore–Penrose Sherman–Morrison–Woodbury formula for `example2S`, derived directly by invoking
`mpInv_add_einsteinProd_woodbury`. -/
theorem mpInv_example2S_woodbury :
    mpInv example2S =
      mpInv exampleA -
        einsteinProd (auxTensorE example2Y₂)
          (einsteinProd (conjTranspose example2X₂) (mpInv exampleA)) -
        einsteinProd (mpInv exampleA)
          (einsteinProd example2X₁ (conjTranspose (auxTensorE example2Y₁))) +
        einsteinProd (auxTensorE example2Y₂)
          (einsteinProd
            (mpInv exampleB +
              einsteinProd (conjTranspose example2X₂) (einsteinProd (mpInv exampleA) example2X₁))
            (conjTranspose (auxTensorE example2Y₁))) := by
  have hY₁Y₁ : IsInvertibleTensor (einsteinProd (conjTranspose example2Y₁) example2Y₁) := by
    rw [example2Y₁_eq_example1Y₁]; exact isInvertibleTensor_gram_example1Y₁
  have hY₂Y₂ : IsInvertibleTensor (einsteinProd (conjTranspose example2Y₂) example2Y₂) := by
    rw [example2Y₂_eq_example1Y₂]; exact isInvertibleTensor_gram_example1Y₂
  have hE₁Y₁ : einsteinProd (conjTranspose (auxTensorE example2Y₁)) example2Y₁ =
      identityTensor ![1, 1] ℝ :=
    einsteinProd_conjTranspose_auxTensorE_eq_identity hY₁Y₁
  have hY₂E₂ : einsteinProd (conjTranspose example2Y₂) (auxTensorE example2Y₂) =
      identityTensor ![1, 1] ℝ :=
    einsteinProd_conjTranspose_self_auxTensorE_eq_identity hY₂Y₂
  rw [example2S_def]
  refine mpInv_add_einsteinProd_woodbury
    example2U_decomp colsInColSpace_example2X₁ colsOrthogonalToColSpace_example2Y₁
    conjTranspose_example2V_decomp colsInColSpace_example2X₂ colsOrthogonalToColSpace_example2Y₂
    ?_ ?_ ?_ ?_ ?_ ?_
  · rw [einsteinProd_assoc (einsteinProd (auxTensorE example2Y₂) (mpInv exampleB)) _ example2Y₁,
      hE₁Y₁, einsteinProd_identityTensor, mpInv_exampleB, exampleB_def, einsteinProd_identityTensor,
      einsteinProd_identityTensor]
  · rw [einsteinProd_assoc example2X₁ _ example2Y₁, hE₁Y₁, einsteinProd_identityTensor]
  · exact einsteinProd_conjTranspose_auxTensorE_self example2Y₁
  · rw [einsteinProd_assoc exampleB (conjTranspose example2Y₂) (auxTensorE example2Y₂), hY₂E₂,
      einsteinProd_identityTensor, mpInv_exampleB, exampleB_def, identityTensor_einsteinProd,
      identityTensor_einsteinProd]
  · rw [einsteinProd_assoc exampleB (conjTranspose example2Y₂) (auxTensorE example2Y₂), hY₂E₂,
      einsteinProd_identityTensor]
  · exact auxTensorE_einsteinProd_conjTranspose_auxTensorE example2Y₂
/-- Exact evaluation `mpInv example2S = example2SMpInv` deduced from `mpInv_example2S_woodbury`. -/
theorem mpInv_example2S : mpInv example2S = example2SMpInv := by
  apply (blockDisplay4x4 ℝ).injective
  rw [mpInv_example2S_woodbury, map_add, map_sub, map_sub, blockDisplay4x4_mpInv_exampleA,
    blockDisplay4x4_example2_E₂_X₂_mpInvA, blockDisplay4x4_example2_mpInvA_X₁_E₁,
    blockDisplay4x4_example2_coreCorrection, blockDisplay4x4_example2SMpInv]
  ext r c; fin_cases r <;> fin_cases c <;> simp; norm_num
/-- Partitioned `4 × 4` block-matrix display of `mpInv example2S`. -/
theorem blockDisplay4x4_mpInv_example2S :
    blockDisplay4x4 ℝ (mpInv example2S) =
      !![1, 0, 0, 0; 1, 0, 1, 0; 0, -1, 0, 1 / 2; 0, 0, -1, 1 / 2] := by
  rw [mpInv_example2S, blockDisplay4x4_example2SMpInv]
/-- `example2SMpInv` is a two-sided Einstein tensor inverse of `example2S`. -/
theorem isTensorInverse_example2S : IsTensorInverse example2S example2SMpInv := by
  have hS : blockDisplay4x4 ℝ example2S =
      !![1, -1, 0, 0; 0, 0, -1, 0; 0, 1, 0, 2; 0, 0, 1, 2] := blockDisplay4x4_example2S
  rw [isTensorInverse_def]
  refine ⟨?_, ?_⟩ <;> apply (blockDisplay4x4 ℝ).injective <;> rw [blockDisplay4x4_identityTensor22]
  · ext r c; rw [blockDisplay4x4_einsteinProd_apply, hS, blockDisplay4x4_example2SMpInv]
    fin_cases r <;> fin_cases c <;> simp [Fin.sum_univ_two]
  · ext r c; rw [blockDisplay4x4_einsteinProd_apply, blockDisplay4x4_example2SMpInv, hS]
    fin_cases r <;> fin_cases c <;> simp [Fin.sum_univ_two]
/-- `example2S` is an invertible tensor. -/
theorem isInvertibleTensor_example2S : IsInvertibleTensor example2S :=
  isInvertibleTensor_iff.mpr
    ⟨example2SMpInv, (isTensorInverse_def _ _).mp isTensorInverse_example2S⟩
/-- For `example2S`, the two-sided tensor inverse `tensorInv example2S` coincides with
`mpInv example2S`. -/
theorem tensorInv_example2S : tensorInv example2S = mpInv example2S :=
  isInvertibleTensor_example2S.mpInv_eq_tensorInv.symm
/-- Exact evaluation `tensorInv example2S = example2SMpInv`. -/
theorem tensorInv_example2S_eq : tensorInv example2S = example2SMpInv := by
  rw [tensorInv_example2S, mpInv_example2S]

end GeneralProjectionExample

end Papers.arxiv_2007_01816
