module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houwang Tu, Yongxian Wang, Qiang Lan, Wei
   Liu, Wenbin Xiao, Shuqing Ma, "A Chebyshev-Tau spectral method for normal modes of underwater
   sound propagation with a layered marine environment", arXiv:2010.06228 (v1),
   https://arxiv.org/abs/2010.06228, DOI: https://doi.org/10.1016/j.jsv.2020.115784. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2010_06228.DomainDecomposition
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Block Splitting, Nonsingular Boundary Elimination, and Schur-Complement Reduction

This module formalizes the second half of Section 3.2 of Tu et al. (`arXiv:2010.06228v1`),
covering the $(N - 1) + 2$ interior/boundary block decomposition of $\mathbf{A}, \mathbf{B}$
and the boundary/interface rows (`Eq. (32)`), assembly of the permuted $(2N - 2) + 4$
differential-algebraic eigensystem (`Eqs. (38)-(39)`), closed-form determinant formulas proving
$\det \mathbf{L}_{22} \neq 0$ for both perfectly free and perfectly rigid bottoms (whenever
$N \ge 2$ and $\rho_w(h), \rho_b(h) > 0$), and exact Schur-complement reduction to the
$(2N - 2) \times (2N - 2)$ standard matrix eigenvalue problem (`Eq. (40)`).

## Main declarations

* `Papers.arxiv_2010_06228.InteriorIndex`, `Papers.arxiv_2010_06228.BoundaryTailIndex`:
  exact index partitions `Fin (N - 1)` (interior modes $0, \dots, N - 2$) and `Fin 2` (highest
  modes $N - 1, N$) for a Chebyshev truncation order $N \ge 2$.
* `Papers.arxiv_2010_06228.block11`, `Papers.arxiv_2010_06228.block12`,
  `Papers.arxiv_2010_06228.block21`, `Papers.arxiv_2010_06228.block22`,
  `Papers.arxiv_2010_06228.vecInterior`, `Papers.arxiv_2010_06228.vecBoundary`:
  $(N - 1) \times (N - 1)$, $(N - 1) \times 2$, $2 \times (N - 1)$, and $2 \times 2$ matrix
  and vector block splittings (`Eq. (32)`).
* `Papers.arxiv_2010_06228.tauBlockL11`, `Papers.arxiv_2010_06228.tauBlockL12`,
  `Papers.arxiv_2010_06228.tauBlockL21`, `Papers.arxiv_2010_06228.tauBlockL22`,
  `Papers.arxiv_2010_06228.tauSystemMatrix`: assembled block differential-algebraic matrix
  $\mathbf{L}$ of `Eqs. (38)-(39)` supporting both corrected and unscaled interface rows and
  both bottom boundary conditions.
* `Papers.arxiv_2010_06228.chebyshevTauSystem_iff_blockSystem`,
  `Papers.arxiv_2010_06228.chebyshevTauWeakForm_and_bc_iff_blockSystem`: exact equivalence between
  the coupled $(N+1)$-dimensional spectral equations (and directly between the `Eq. (27)` weighted
  residuals plus physical boundary/interface conditions `Eqs. (5)-(9)`) and the permuted block DAE
  `Eqs. (38)-(39)`.
* `Papers.arxiv_2010_06228.det_tauBlockL22_free`,
  `Papers.arxiv_2010_06228.det_tauBlockL22_rigid`,
  `Papers.arxiv_2010_06228.tauBlockL22_det_ne_zero`: exact closed-form formulas and
  nonvanishing proofs for $\det \mathbf{L}_{22}$ (always nonzero for $N \ge 2$ and positive
  interface densities).
* `Papers.arxiv_2010_06228.schurReducedOperator`,
  `Papers.arxiv_2010_06228.schurComplementReduction_iff`,
  `Papers.arxiv_2010_06228.tauPencilDet_eq_det_L22_mul_det_schur`: Schur-complement boundary
  elimination (`Eq. (40)`) proving equivalence with the reduced $(2N - 2) \times (2N - 2)$
  eigenproblem and determinant factorization of $\mathbf{L} - k_r^2 \mathrm{diag}(\mathbf{I}, 0)$.

## Source correspondence

`main.tex` (`arXiv:2010.06228v1`, Section 3.2):
* Matrix and vector block splitting (`Eq. (32)`): `block11`, `block12`, `block21`,
  `block22`, `vecInterior`, `vecBoundary`.
* Permuted block DAE matrix (`Eq. (38)`, `Eq. (39)`): `tauBlockL11`, `tauBlockL12`,
  `tauBlockL21`, `tauBlockL22`, `tauSystemMatrix`, `chebyshevTauSystem_iff_blockSystem`,
  `chebyshevTauWeakForm_and_bc_iff_blockSystem`.
* Boundary-block invertibility (`Eq. (40)` implicit): `det_tauBlockL22_free`,
  `det_tauBlockL22_rigid`, `tauBlockL22_det_ne_zero`.
* Schur-complement reduction (`Eq. (40)`): `schurReducedOperator`,
  `schurComplementReduction_iff`, `tauPencilDet_eq_det_L22_mul_det_schur`.

## Formalization notes

* Uses `rowPCorrected` and `rowQCorrected` from `DomainDecomposition.lean`, while proving the
  closed-form nonvanishing determinant of $\mathbf{L}_{22}$ for arbitrary positive interface scaling
  coefficients.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2010_06228

open Polynomial.Chebyshev
open PaperLib.Polynomial.Chebyshev

/-! ### Section 1: Block Partitioning into Interior ($0 \dots N-2$) and Boundary ($N-1, N$) Modes -/

/-- Interior Chebyshev mode index $0 \le k \le N - 2$. -/
abbrev InteriorIndex (N : ℕ) := Fin (N - 1)

/-- Highest-order Chebyshev mode index $\{0, 1\}$ corresponding to modes $N - 1$ and $N$. -/
abbrev BoundaryTailIndex := Fin 2

/-- Embedding of an interior mode index $i < N - 1$ into `Fin (N + 1)`. -/
def embedInterior {N : ℕ} (hN : 2 ≤ N) (i : InteriorIndex N) : Fin (N + 1) :=
  ⟨i.1, by omega⟩

/-- Embedding of a tail index $i \in \{0, 1\}$ into `Fin (N + 1)` as $N - 1 + i$. -/
def embedBoundary {N : ℕ} (hN : 2 ≤ N) (i : BoundaryTailIndex) : Fin (N + 1) :=
  ⟨N - 1 + i.1, by omega⟩

/-- Upper-left $(N - 1) \times (N - 1)$ block of a matrix of order $N + 1$ (`Eq. (32)`). -/
def block11 {N : ℕ} (hN : 2 ≤ N) (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    Matrix (InteriorIndex N) (InteriorIndex N) ℂ :=
  Matrix.of fun i j ↦ M (embedInterior hN i) (embedInterior hN j)

/-- Upper-right $(N - 1) \times 2$ block of a matrix of order $N + 1$ (`Eq. (32)`). -/
def block12 {N : ℕ} (hN : 2 ≤ N) (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    Matrix (InteriorIndex N) BoundaryTailIndex ℂ :=
  Matrix.of fun i j ↦ M (embedInterior hN i) (embedBoundary hN j)

/-- Lower-left $2 \times (N - 1)$ block of a matrix of order $N + 1$ (`Eq. (32)`). -/
def block21 {N : ℕ} (hN : 2 ≤ N) (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    Matrix BoundaryTailIndex (InteriorIndex N) ℂ :=
  Matrix.of fun i j ↦ M (embedBoundary hN i) (embedInterior hN j)

/-- Lower-right $2 \times 2$ block of a matrix of order $N + 1$ (`Eq. (32)`). -/
def block22 {N : ℕ} (hN : 2 ≤ N) (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    Matrix BoundaryTailIndex BoundaryTailIndex ℂ :=
  Matrix.of fun i j ↦ M (embedBoundary hN i) (embedBoundary hN j)

/-- First $N - 1$ components $\hat{\mathbf{u}}_1$ of a vector $\hat{\mathbf{u}}$ of length
$N + 1$ (`Eq. (32)` prose). -/
def vecInterior {N : ℕ} (hN : 2 ≤ N) (v : Fin (N + 1) → ℂ) : InteriorIndex N → ℂ :=
  fun i ↦ v (embedInterior hN i)

/-- Last two components $\hat{\mathbf{u}}_2 = [\hat{u}_{N-1}, \hat{u}_N]^T$ of a vector
$\hat{\mathbf{u}}$ of length $N + 1$ (`Eq. (32)` prose). -/
def vecBoundary {N : ℕ} (hN : 2 ≤ N) (v : Fin (N + 1) → ℂ) : BoundaryTailIndex → ℂ :=
  fun i ↦ v (embedBoundary hN i)

/-- Reassemble a vector of length $N + 1$ from its interior $(N - 1)$ and tail $2$ parts. -/
def joinInteriorBoundary {N : ℕ} (hN : 2 ≤ N) (v₁ : InteriorIndex N → ℂ)
    (v₂ : BoundaryTailIndex → ℂ) : Fin (N + 1) → ℂ :=
  fun k ↦ if hk : k.1 < N - 1 then v₁ ⟨k.1, hk⟩ else v₂ ⟨k.1 - (N - 1), by omega⟩

theorem joinInteriorBoundary_vecInterior_vecBoundary {N : ℕ} (hN : 2 ≤ N)
    (v : Fin (N + 1) → ℂ) :
    joinInteriorBoundary hN (vecInterior hN v) (vecBoundary hN v) = v := by
  ext k
  rw [joinInteriorBoundary]
  split_ifs with hk
  · rfl
  · refine congrArg v ?_
    ext
    simp only [embedBoundary]
    omega

theorem vecInterior_join {N : ℕ} (hN : 2 ≤ N) (v₁ : InteriorIndex N → ℂ)
    (v₂ : BoundaryTailIndex → ℂ) :
    vecInterior hN (joinInteriorBoundary hN v₁ v₂) = v₁ := by
  ext i
  simp [vecInterior, joinInteriorBoundary, embedInterior, i.isLt]

theorem vecBoundary_join {N : ℕ} (hN : 2 ≤ N) (v₁ : InteriorIndex N → ℂ)
    (v₂ : BoundaryTailIndex → ℂ) :
    vecBoundary hN (joinInteriorBoundary hN v₁ v₂) = v₂ := by
  ext i
  have hnot : ¬ N - 1 + i.1 < N - 1 := by omega
  simp [vecBoundary, joinInteriorBoundary, embedBoundary, hnot]

private lemma sum_fin_succ_split {N : ℕ} (hN : 2 ≤ N) (f : Fin (N + 1) → ℂ) :
    (∑ k : Fin (N + 1), f k) =
      (∑ i : InteriorIndex N, f (embedInterior hN i)) +
        (∑ j : BoundaryTailIndex, f (embedBoundary hN j)) := by
  have heq : N - 1 + 2 = N + 1 := by omega
  let e1 : Fin (N - 1 + 2) ≃ Fin (N + 1) := (Fin.castOrderIso heq).toEquiv
  rw [← Equiv.sum_comp e1, Fin.sum_univ_add]
  rfl

theorem mulVec_interior_eq_blocks {N : ℕ} (hN : 2 ≤ N)
    (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (v : Fin (N + 1) → ℂ) (i : InteriorIndex N) :
    (M *ᵥ v) (embedInterior hN i) =
      (block11 hN M *ᵥ vecInterior hN v + block12 hN M *ᵥ vecBoundary hN v) i := by
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, block11, block12, Matrix.of_apply,
    vecInterior, vecBoundary]
  exact sum_fin_succ_split hN (fun k ↦ M (embedInterior hN i) k * v k)

theorem dotProduct_eq_blocks {N : ℕ} (hN : 2 ≤ N) (r v : Fin (N + 1) → ℂ) :
    r ⬝ᵥ v = vecInterior hN r ⬝ᵥ vecInterior hN v + vecBoundary hN r ⬝ᵥ vecBoundary hN v := by
  simp only [dotProduct, vecInterior, vecBoundary]
  exact sum_fin_succ_split hN (fun k ↦ r k * v k)

/-! ### Section 2: Permuted Chebyshev-Tau Block System (`Eqs. (38)-(39)`) -/

/-- Stacked interior index type `Fin (N - 1) ⊕ Fin (N - 1)` for $\hat{\bm{\psi}}_1 =
[\hat{\bm{\psi}}_{w1}; \hat{\bm{\psi}}_{b1}]$. -/
abbrev TwoLayerInteriorIndex (N : ℕ) := InteriorIndex N ⊕ InteriorIndex N

/-- Boundary/interface equation index type `Fin 4` indexing Eqs. `(33)`, `(36)`, `(37)`, and the
bottom condition `(34)` or `(35)`. -/
abbrev TauBoundaryEqIndex := Fin 4

/-- Boundary tail unknown index type `BoundaryTailIndex ⊕ BoundaryTailIndex` indexing
$\hat{\bm{\psi}}_2 =
[\hat{\psi}_{w,N-1}, \hat{\psi}_{w,N}, \hat{\psi}_{b,N-1}, \hat{\psi}_{b,N}]^T$. -/
abbrev TwoLayerBoundaryIndex := BoundaryTailIndex ⊕ BoundaryTailIndex

/-- Block $\mathbf{L}_{11} = \mathrm{diag}(\mathbf{A}_{11}, \mathbf{B}_{11})$ (`Eqs. (38)-(39)`). -/
def tauBlockL11 {N : ℕ} (hN : 2 ≤ N)
    (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    Matrix (TwoLayerInteriorIndex N) (TwoLayerInteriorIndex N) ℂ :=
  Matrix.fromBlocks (block11 hN A) 0 0 (block11 hN B)

/-- Block $\mathbf{L}_{12} = \mathrm{diag}(\mathbf{A}_{12}, \mathbf{B}_{12})$ (`Eqs. (38)-(39)`). -/
def tauBlockL12 {N : ℕ} (hN : 2 ≤ N)
    (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    Matrix (TwoLayerInteriorIndex N) TwoLayerBoundaryIndex ℂ :=
  Matrix.fromBlocks (block12 hN A) 0 0 (block12 hN B)

/-- Lower boundary condition row vector at $z = H$: `rowS N` for a free bottom (`Eq. (34)`) and
`rowS N ᵥ* D` for a rigid bottom (`Eq. (35)`). -/
def bottomBoundaryRow (bc : BottomBoundaryCondition) (N : ℕ) : Fin (N + 1) → ℂ :=
  match bc with
  | .free => rowS N
  | .rigid => rowS N ᵥ* chebyshevDiffMatrix ℂ N

/-- Block $\mathbf{L}_{21}$ encoding the interior $0 \dots N-2$ columns of the four
boundary/interface equations (`Eq. (38)`). -/
def tauBlockL21 {N : ℕ} (hN : 2 ≤ N) (bc : BottomBoundaryCondition)
    (pRow qRow : Fin (N + 1) → ℂ) :
    Matrix TauBoundaryEqIndex (TwoLayerInteriorIndex N) ℂ :=
  Matrix.of fun r c ↦
    match r, c with
    | 0, .inl j => vecInterior hN (rowT N) j
    | 0, .inr _ => 0
    | 1, .inl j => vecInterior hN (rowS N) j
    | 1, .inr j => -vecInterior hN (rowT N) j
    | 2, .inl j => vecInterior hN pRow j
    | 2, .inr j => -vecInterior hN qRow j
    | 3, .inl _ => 0
    | 3, .inr j => vecInterior hN (bottomBoundaryRow bc N) j

/-- Block $\mathbf{L}_{22}$ encoding the $4 \times 4$ highest-mode $(N-1, N)$ columns of the four
boundary/interface equations (`Eq. (38)`). -/
def tauBlockL22 {N : ℕ} (hN : 2 ≤ N) (bc : BottomBoundaryCondition)
    (pRow qRow : Fin (N + 1) → ℂ) :
    Matrix TauBoundaryEqIndex TwoLayerBoundaryIndex ℂ :=
  Matrix.of fun r c ↦
    match r, c with
    | 0, .inl j => vecBoundary hN (rowT N) j
    | 0, .inr _ => 0
    | 1, .inl j => vecBoundary hN (rowS N) j
    | 1, .inr j => -vecBoundary hN (rowT N) j
    | 2, .inl j => vecBoundary hN pRow j
    | 2, .inr j => -vecBoundary hN qRow j
    | 3, .inl _ => 0
    | 3, .inr j => vecBoundary hN (bottomBoundaryRow bc N) j

/-- Equivalence identifying `TauBoundaryEqIndex` (`Fin 4`) with `TwoLayerBoundaryIndex`
(`Fin 2 ⊕ Fin 2`) so that `Matrix.SchurComplement` lemmas apply directly to `tauBlockL22`. -/
def boundaryEqEquiv : TauBoundaryEqIndex ≃ TwoLayerBoundaryIndex where
  toFun
    | 0 => .inl 0
    | 1 => .inl 1
    | 2 => .inr 0
    | 3 => .inr 1
  invFun
    | .inl 0 => 0
    | .inl 1 => 1
    | .inr 0 => 2
    | .inr 1 => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv j := by rcases j with j | j <;> fin_cases j <;> rfl

/-- Square $4 \times 4$ boundary/interface block `tauBlockL22` reindexed on `TauBoundaryEqIndex ×
TauBoundaryEqIndex` for determinant and inverse operations. -/
def tauBlockL22Sq {N : ℕ} (hN : 2 ≤ N) (bc : BottomBoundaryCondition)
    (pRow qRow : Fin (N + 1) → ℂ) :
    Matrix TauBoundaryEqIndex TauBoundaryEqIndex ℂ :=
  (tauBlockL22 hN bc pRow qRow).submatrix id boundaryEqEquiv

/-- Square $4 \times (2N - 2)$ block `tauBlockL12Sq` aligned with `tauBlockL22Sq`. -/
def tauBlockL12Sq {N : ℕ} (hN : 2 ≤ N)
    (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    Matrix (TwoLayerInteriorIndex N) TauBoundaryEqIndex ℂ :=
  (tauBlockL12 hN A B).submatrix id boundaryEqEquiv

/-- Assembled block differential-algebraic matrix $\mathbf{L}$ (`Eq. (39)`). -/
def tauSystemMatrix {N : ℕ} (hN : 2 ≤ N) (bc : BottomBoundaryCondition)
    (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (pRow qRow : Fin (N + 1) → ℂ) :
    Matrix (TwoLayerInteriorIndex N ⊕ TauBoundaryEqIndex)
      (TwoLayerInteriorIndex N ⊕ TauBoundaryEqIndex) ℂ :=
  Matrix.fromBlocks (tauBlockL11 hN A B) (tauBlockL12Sq hN A B)
    (tauBlockL21 hN bc pRow qRow) (tauBlockL22Sq hN bc pRow qRow)

private lemma mulVec_tauBlockL21 {N : ℕ} (hN : 2 ≤ N) (bc : BottomBoundaryCondition)
    (pRow qRow : Fin (N + 1) → ℂ) (ψw₁ ψb₁ : InteriorIndex N → ℂ) :
    (tauBlockL21 hN bc pRow qRow *ᵥ Sum.elim ψw₁ ψb₁) =
      ![vecInterior hN (rowT N) ⬝ᵥ ψw₁,
        vecInterior hN (rowS N) ⬝ᵥ ψw₁ - vecInterior hN (rowT N) ⬝ᵥ ψb₁,
        vecInterior hN pRow ⬝ᵥ ψw₁ - vecInterior hN qRow ⬝ᵥ ψb₁,
        vecInterior hN (bottomBoundaryRow bc N) ⬝ᵥ ψb₁] := by
  ext r
  fin_cases r <;>
    simp [Matrix.mulVec, dotProduct, tauBlockL21, Fintype.sum_sum_type, sub_eq_add_neg]

private lemma mulVec_tauBlockL22 {N : ℕ} (hN : 2 ≤ N) (bc : BottomBoundaryCondition)
    (pRow qRow : Fin (N + 1) → ℂ) (ψw₂ ψb₂ : BoundaryTailIndex → ℂ) :
    (tauBlockL22Sq hN bc pRow qRow *ᵥ (Sum.elim ψw₂ ψb₂ ∘ boundaryEqEquiv)) =
      ![vecBoundary hN (rowT N) ⬝ᵥ ψw₂,
        vecBoundary hN (rowS N) ⬝ᵥ ψw₂ - vecBoundary hN (rowT N) ⬝ᵥ ψb₂,
        vecBoundary hN pRow ⬝ᵥ ψw₂ - vecBoundary hN qRow ⬝ᵥ ψb₂,
        vecBoundary hN (bottomBoundaryRow bc N) ⬝ᵥ ψb₂] := by
  ext r
  have hsum :
      (tauBlockL22Sq hN bc pRow qRow *ᵥ (Sum.elim ψw₂ ψb₂ ∘ boundaryEqEquiv)) r =
        ∑ c : TwoLayerBoundaryIndex, tauBlockL22 hN bc pRow qRow r c * Sum.elim ψw₂ ψb₂ c := by
    simp only [Matrix.mulVec, dotProduct, tauBlockL22Sq, Matrix.submatrix_apply, id_eq]
    exact Equiv.sum_comp boundaryEqEquiv
      (fun c ↦ tauBlockL22 hN bc pRow qRow r c * Sum.elim ψw₂ ψb₂ c)
  rw [hsum]
  fin_cases r <;>
    simp [tauBlockL22, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]

/-- Exact block-system equivalence (`Eqs. (38)-(39)`): a Chebyshev coefficient pair
$(\hat{\bm{\psi}}_w, \hat{\bm{\psi}}_b)$ solves the $2N - 2$ interior rows of $\mathbf{A},
\mathbf{B}$ together with the four boundary/interface constraints if and only if the permuted
interior-boundary vector $[\hat{\bm{\psi}}_1; \hat{\bm{\psi}}_2]$ solves the block DAE
`Eq. (39)`. -/
theorem chebyshevTauSystem_iff_blockSystem {N : ℕ} (hN : 2 ≤ N)
    (bc : BottomBoundaryCondition) (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (pRow qRow ψw ψb : Fin (N + 1) → ℂ) (μ : ℂ) :
    ((∀ i : InteriorIndex N, (A *ᵥ ψw) (embedInterior hN i) = μ * ψw (embedInterior hN i)) ∧
      (∀ i : InteriorIndex N, (B *ᵥ ψb) (embedInterior hN i) = μ * ψb (embedInterior hN i)) ∧
      rowT N ⬝ᵥ ψw = 0 ∧
      rowS N ⬝ᵥ ψw - rowT N ⬝ᵥ ψb = 0 ∧
      pRow ⬝ᵥ ψw - qRow ⬝ᵥ ψb = 0 ∧
      bottomBoundaryRow bc N ⬝ᵥ ψb = 0) ↔
    let ψ₁ : TwoLayerInteriorIndex N → ℂ := Sum.elim (vecInterior hN ψw) (vecInterior hN ψb)
    let ψ₂ : TauBoundaryEqIndex → ℂ :=
      Sum.elim (vecBoundary hN ψw) (vecBoundary hN ψb) ∘ boundaryEqEquiv
    (tauBlockL11 hN A B *ᵥ ψ₁ + tauBlockL12Sq hN A B *ᵥ ψ₂ = μ • ψ₁ ∧
      tauBlockL21 hN bc pRow qRow *ᵥ ψ₁ + tauBlockL22Sq hN bc pRow qRow *ᵥ ψ₂ = 0) := by
  dsimp only
  set ψ₁ : TwoLayerInteriorIndex N → ℂ := Sum.elim (vecInterior hN ψw) (vecInterior hN ψb)
  set ψ₂ : TauBoundaryEqIndex → ℂ :=
    Sum.elim (vecBoundary hN ψw) (vecBoundary hN ψb) ∘ boundaryEqEquiv
  have hrow1 :
      tauBlockL11 hN A B *ᵥ ψ₁ + tauBlockL12Sq hN A B *ᵥ ψ₂ = μ • ψ₁ ↔
        (∀ i : InteriorIndex N, (A *ᵥ ψw) (embedInterior hN i) = μ * ψw (embedInterior hN i)) ∧
          (∀ i : InteriorIndex N,
            (B *ᵥ ψb) (embedInterior hN i) = μ * ψb (embedInterior hN i)) := by
    have h12 :
        tauBlockL12Sq hN A B *ᵥ ψ₂ =
          tauBlockL12 hN A B *ᵥ Sum.elim (vecBoundary hN ψw) (vecBoundary hN ψb) := by
      ext row
      simp only [Matrix.mulVec, dotProduct, tauBlockL12Sq, Matrix.submatrix_apply, id_eq, ψ₂,
        Function.comp_apply]
      exact Equiv.sum_comp boundaryEqEquiv
        (fun c ↦ tauBlockL12 hN A B row c * Sum.elim (vecBoundary hN ψw) (vecBoundary hN ψb) c)
    rw [h12, tauBlockL11, tauBlockL12]
    have hsplit :
        Matrix.fromBlocks (block11 hN A) 0 0 (block11 hN B) *ᵥ ψ₁ +
          Matrix.fromBlocks (block12 hN A) 0 0 (block12 hN B) *ᵥ
            Sum.elim (vecBoundary hN ψw) (vecBoundary hN ψb) =
          Sum.elim
            (fun i ↦ (A *ᵥ ψw) (embedInterior hN i))
            (fun i ↦ (B *ᵥ ψb) (embedInterior hN i)) := by
      rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec]
      ext c
      rcases c with i | i
      · simp only [Pi.add_apply, Sum.elim_inl, Matrix.zero_mulVec, add_zero, ψ₁]
        exact (mulVec_interior_eq_blocks hN A ψw i).symm
      · simp only [Pi.add_apply, Sum.elim_inr, Matrix.zero_mulVec, zero_add, ψ₁]
        exact (mulVec_interior_eq_blocks hN B ψb i).symm
    rw [hsplit]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · simpa [ψ₁, vecInterior] using congrArg (fun f ↦ f (.inl i)) h
      · simpa [ψ₁, vecInterior] using congrArg (fun f ↦ f (.inr i)) h
    · rintro ⟨hw, hb⟩
      ext c
      rcases c with i | i
      · simpa [ψ₁, vecInterior] using hw i
      · simpa [ψ₁, vecInterior] using hb i
  have hrow2 :
      tauBlockL21 hN bc pRow qRow *ᵥ ψ₁ + tauBlockL22Sq hN bc pRow qRow *ᵥ ψ₂ = 0 ↔
        (rowT N ⬝ᵥ ψw = 0 ∧
          rowS N ⬝ᵥ ψw - rowT N ⬝ᵥ ψb = 0 ∧
          pRow ⬝ᵥ ψw - qRow ⬝ᵥ ψb = 0 ∧
          bottomBoundaryRow bc N ⬝ᵥ ψb = 0) := by
    rw [mulVec_tauBlockL21, mulVec_tauBlockL22]
    have hs :
        (![vecInterior hN (rowT N) ⬝ᵥ vecInterior hN ψw,
            vecInterior hN (rowS N) ⬝ᵥ vecInterior hN ψw -
              vecInterior hN (rowT N) ⬝ᵥ vecInterior hN ψb,
            vecInterior hN pRow ⬝ᵥ vecInterior hN ψw -
              vecInterior hN qRow ⬝ᵥ vecInterior hN ψb,
            vecInterior hN (bottomBoundaryRow bc N) ⬝ᵥ vecInterior hN ψb] +
          ![vecBoundary hN (rowT N) ⬝ᵥ vecBoundary hN ψw,
            vecBoundary hN (rowS N) ⬝ᵥ vecBoundary hN ψw -
              vecBoundary hN (rowT N) ⬝ᵥ vecBoundary hN ψb,
            vecBoundary hN pRow ⬝ᵥ vecBoundary hN ψw -
              vecBoundary hN qRow ⬝ᵥ vecBoundary hN ψb,
            vecBoundary hN (bottomBoundaryRow bc N) ⬝ᵥ vecBoundary hN ψb]) =
          ![rowT N ⬝ᵥ ψw,
            rowS N ⬝ᵥ ψw - rowT N ⬝ᵥ ψb,
            pRow ⬝ᵥ ψw - qRow ⬝ᵥ ψb,
            bottomBoundaryRow bc N ⬝ᵥ ψb] := by
      ext r
      fin_cases r <;>
        simp [dotProduct_eq_blocks hN] <;> ring
    rw [hs]
    constructor
    · intro h
      refine ⟨congrArg (fun f ↦ f 0) h, congrArg (fun f ↦ f 1) h,
        congrArg (fun f ↦ f 2) h, congrArg (fun f ↦ f 3) h⟩
    · rintro ⟨h0, h1, h2, h3⟩
      ext r
      fin_cases r <;> simp [h0, h1, h2, h3]
  rw [hrow1, hrow2]
  tauto

/-- End-to-end weak-form-to-block-DAE equivalence (`Eqs. (5)-(9), (27)-(39)`): for a two-layer
waveguide `env` with nonzero interface densities and polynomial layer profiles satisfying the
non-aliasing degree bounds, the water-column and bottom-sediment Chebyshev-Tau weighted residuals
(`Eq. (27)`, $k = 0, \dots, N - 2$) together with the continuous physical boundary and interface
conditions (`Eqs. (5)-(9)`) hold if and only if the permuted coefficient blocks satisfy the block
DAE system (`Eqs. (38)-(39)`) with `waterSpectralMatrix`, `bottomSpectralMatrix`, `rowPCorrected`,
and `rowQCorrected`. -/
theorem chebyshevTauWeakForm_and_bc_iff_blockSystem
    {N Mw Vw Rw Kw Mb Vb Rb Kb : ℕ} (hN : 2 ≤ N)
    (hw1 : Mw - 1 + Vw ≤ N) (hw2 : (Mw - 1 + Vw) - 1 + Rw ≤ N) (hw3 : Mw + Kw ≤ N)
    (hb1 : Mb - 1 + Vb ≤ N) (hb2 : (Mb - 1 + Vb) - 1 + Rb ≤ N) (hb3 : Mb + Kb ≤ N)
    (env : LayeredEnvironment) (bc : BottomBoundaryCondition)
    (hρwh : env.ρw env.h ≠ 0) (hρbh : env.ρb env.h ≠ 0)
    (ρwCoeff vwCoeff kwSqCoeff ψwCoeff : Fin (N + 1) → ℂ)
    (ρbCoeff vbCoeff kbSqCoeff ψbCoeff : Fin (N + 1) → ℂ)
    (hψw_deg : ∀ k : Fin (N + 1), Mw < k.1 → ψwCoeff k = 0)
    (hvw_deg : ∀ k : Fin (N + 1), Vw < k.1 → vwCoeff k = 0)
    (hρw_deg : ∀ k : Fin (N + 1), Rw < k.1 → ρwCoeff k = 0)
    (hkw_deg : ∀ k : Fin (N + 1), Kw < k.1 → kwSqCoeff k = 0)
    (hψb_deg : ∀ k : Fin (N + 1), Mb < k.1 → ψbCoeff k = 0)
    (hvb_deg : ∀ k : Fin (N + 1), Vb < k.1 → vbCoeff k = 0)
    (hρb_deg : ∀ k : Fin (N + 1), Rb < k.1 → ρbCoeff k = 0)
    (hkb_deg : ∀ k : Fin (N + 1), Kb < k.1 → kbSqCoeff k = 0)
    (ρwTilde vwTilde kwSqTilde ρbTilde vbTilde kbSqTilde : ℝ → ℂ)
    (hρw_eq : ∀ x : ℝ, ρwTilde x = ∑ j : Fin (N + 1), ρwCoeff j * (T ℂ j.1).eval (x : ℂ))
    (hvw_eq : ∀ x : ℝ, vwTilde x = ∑ j : Fin (N + 1), vwCoeff j * (T ℂ j.1).eval (x : ℂ))
    (hkw_eq : ∀ x : ℝ, kwSqTilde x = ∑ j : Fin (N + 1), kwSqCoeff j * (T ℂ j.1).eval (x : ℂ))
    (hρb_eq : ∀ x : ℝ, ρbTilde x = ∑ j : Fin (N + 1), ρbCoeff j * (T ℂ j.1).eval (x : ℂ))
    (hvb_eq : ∀ x : ℝ, vbTilde x = ∑ j : Fin (N + 1), vbCoeff j * (T ℂ j.1).eval (x : ℂ))
    (hkb_eq : ∀ x : ℝ, kbSqTilde x = ∑ j : Fin (N + 1), kbSqCoeff j * (T ℂ j.1).eval (x : ℂ))
    (μ : ℂ) :
    let ψwTilde : ℝ → ℂ := fun x ↦ ∑ j : Fin (N + 1), ψwCoeff j * (T ℂ j.1).eval (x : ℂ)
    let ψbTilde : ℝ → ℂ := fun x ↦ ∑ j : Fin (N + 1), ψbCoeff j * (T ℂ j.1).eval (x : ℂ)
    let ψw : ℝ → ℂ := fun z ↦ ψwTilde (waterToChebyshev env.h z)
    let ψb : ℝ → ℂ := fun z ↦ ψbTilde (bottomToChebyshev env.h env.H z)
    let A := waterSpectralMatrix N env.h ρwCoeff vwCoeff kwSqCoeff
    let B := bottomSpectralMatrix N env.h env.H ρbCoeff vbCoeff kbSqCoeff
    let pRow := rowPCorrected N env.h (env.ρw env.h)
    let qRow := rowQCorrected N env.h env.H (env.ρb env.h)
    let ψ₁ : TwoLayerInteriorIndex N → ℂ :=
      Sum.elim (vecInterior hN ψwCoeff) (vecInterior hN ψbCoeff)
    let ψ₂ : TauBoundaryEqIndex → ℂ :=
      Sum.elim (vecBoundary hN ψwCoeff) (vecBoundary hN ψbCoeff) ∘ boundaryEqEquiv
    ((∀ i : InteriorIndex N,
        chebyshevWeightedResidual
          (fun x ↦ rescaledLayerModalOpWithCoeff env.h ρwTilde vwTilde kwSqTilde ψwTilde x -
            μ * ψwTilde x) i.1 = 0) ∧
      (∀ i : InteriorIndex N,
        chebyshevWeightedResidual
          (fun x ↦
            rescaledLayerModalOpWithCoeff (env.H - env.h) ρbTilde vbTilde kbSqTilde ψbTilde x -
              μ * ψbTilde x) i.1 = 0) ∧
      ψw 0 = 0 ∧
      (match bc with | .free => ψb env.H = 0 | .rigid => deriv ψb env.H = 0) ∧
      ψw env.h = ψb env.h ∧
      ((env.ρw env.h : ℂ)⁻¹) * deriv ψw env.h = ((env.ρb env.h : ℂ)⁻¹) * deriv ψb env.h) ↔
    (tauBlockL11 hN A B *ᵥ ψ₁ + tauBlockL12Sq hN A B *ᵥ ψ₂ = μ • ψ₁ ∧
      tauBlockL21 hN bc pRow qRow *ᵥ ψ₁ + tauBlockL22Sq hN bc pRow qRow *ᵥ ψ₂ = 0) := by
  dsimp only
  have hw := chebyshevTauWeakForm_iff_interiorRows hN hw1 hw2 hw3 env.h
    ρwCoeff vwCoeff kwSqCoeff ψwCoeff hψw_deg hvw_deg hρw_deg hkw_deg
    ρwTilde vwTilde kwSqTilde hρw_eq hvw_eq hkw_eq μ
  have hb := chebyshevTauWeakForm_iff_interiorRows hN hb1 hb2 hb3 (env.H - env.h)
    ρbCoeff vbCoeff kbSqCoeff ψbCoeff hψb_deg hvb_deg hρb_deg hkb_deg
    ρbTilde vbTilde kbSqTilde hρb_eq hvb_eq hkb_eq μ
  have hbc := boundary_interface_conditions_iff_spectral env bc N ψwCoeff ψbCoeff hρwh hρbh
  have hsys := chebyshevTauSystem_iff_blockSystem hN bc
    (waterSpectralMatrix N env.h ρwCoeff vwCoeff kwSqCoeff)
    (bottomSpectralMatrix N env.h env.H ρbCoeff vbCoeff kbSqCoeff)
    (rowPCorrected N env.h (env.ρw env.h))
    (rowQCorrected N env.h env.H (env.ρb env.h))
    ψwCoeff ψbCoeff μ
  dsimp only [embedInterior] at hw hb hbc hsys ⊢
  rw [← hsys, waterSpectralMatrix_def, bottomSpectralMatrix_def]
  refine and_congr hw (and_congr hb ?_)
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have ⟨s1, s2, s3, s4⟩ := hbc.mp ⟨h1, h2, h3, h4⟩
    exact ⟨s1, s3, s4, by cases bc <;> exact s2⟩
  · rintro ⟨s1, s3, s4, s2⟩
    exact hbc.mpr ⟨s1, by cases bc <;> exact s2, s3, s4⟩

/-! ### Section 3: Closed-Form Determinant and Invertibility of $\mathbf{L}_{22}$ -/

private lemma vecBoundary_rowT {N : ℕ} (hN : 2 ≤ N) (j : BoundaryTailIndex) :
    vecBoundary hN (rowT N) j = 1 := by
  rw [vecBoundary, rowT_def, chebyshevPosOneRow_apply]

private lemma vecBoundary_rowS {N : ℕ} (hN : 2 ≤ N) (j : BoundaryTailIndex) :
    vecBoundary hN (rowS N) j = (-1 : ℂ) ^ (N - 1 + j.1) := by
  rw [vecBoundary, rowS_def, embedBoundary, chebyshevNegOneRow_apply]

private lemma vecBoundary_rowS_mul_diffMatrix {N : ℕ} (hN : 2 ≤ N) (j : BoundaryTailIndex) :
    vecBoundary hN (rowS N ᵥ* chebyshevDiffMatrix ℂ N) j =
      (-1 : ℂ) ^ (N + j.1) * ((N - 1 + j.1 : ℕ) : ℂ) ^ 2 := by
  rw [vecBoundary, rowS_def, embedBoundary, chebyshevNegOneRow_vecMul_diffMatrix_apply]
  have heq : N - 1 + j.1 + 1 = N + j.1 := by omega
  rw [heq]

private lemma vecBoundary_rowT_mul_diffMatrix {N : ℕ} (hN : 2 ≤ N) (j : BoundaryTailIndex) :
    vecBoundary hN (rowT N ᵥ* chebyshevDiffMatrix ℂ N) j =
      ((N - 1 + j.1 : ℕ) : ℂ) ^ 2 := by
  rw [vecBoundary, rowT_def, embedBoundary, chebyshevPosOneRow_vecMul_diffMatrix_apply]

private lemma det_fin4_free_ring (M : Matrix TauBoundaryEqIndex TauBoundaryEqIndex ℂ)
    (cw cb n s : ℂ) (hs : s ^ 2 = 1)
    (h00 : M 0 0 = 1) (h01 : M 0 1 = 1) (h02 : M 0 2 = 0) (h03 : M 0 3 = 0)
    (h10 : M 1 0 = s) (h11 : M 1 1 = -s) (h12 : M 1 2 = -1) (h13 : M 1 3 = -1)
    (h20 : M 2 0 = cw * (-s * (n - 1) ^ 2)) (h21 : M 2 1 = cw * (s * n ^ 2))
    (h22 : M 2 2 = -(cb * (n - 1) ^ 2)) (h23 : M 2 3 = -(cb * n ^ 2))
    (h30 : M 3 0 = 0) (h31 : M 3 1 = 0) (h32 : M 3 2 = s) (h33 : M 3 3 = -s) :
    M.det = -2 * (cw + cb) * ((n - 1) ^ 2 + n ^ 2) := by
  rw [Matrix.det_fin_four, h00, h01, h02, h03, h10, h11, h12, h13,
    h20, h21, h22, h23, h30, h31, h32, h33]
  linear_combination (-2 * (cw + cb) * ((n - 1) ^ 2 + n ^ 2)) * hs

private lemma det_fin4_rigid_ring (M : Matrix TauBoundaryEqIndex TauBoundaryEqIndex ℂ)
    (cw cb n s : ℂ) (hs : s ^ 2 = 1)
    (h00 : M 0 0 = 1) (h01 : M 0 1 = 1) (h02 : M 0 2 = 0) (h03 : M 0 3 = 0)
    (h10 : M 1 0 = s) (h11 : M 1 1 = -s) (h12 : M 1 2 = -1) (h13 : M 1 3 = -1)
    (h20 : M 2 0 = cw * (-s * (n - 1) ^ 2)) (h21 : M 2 1 = cw * (s * n ^ 2))
    (h22 : M 2 2 = -(cb * (n - 1) ^ 2)) (h23 : M 2 3 = -(cb * n ^ 2))
    (h30 : M 3 0 = 0) (h31 : M 3 1 = 0)
    (h32 : M 3 2 = -s * (n - 1) ^ 2) (h33 : M 3 3 = s * n ^ 2) :
    M.det = cw * ((n - 1) ^ 2 + n ^ 2) ^ 2 + 4 * cb * (n - 1) ^ 2 * n ^ 2 := by
  rw [Matrix.det_fin_four, h00, h01, h02, h03, h10, h11, h12, h13,
    h20, h21, h22, h23, h30, h31, h32, h33]
  linear_combination (cw * ((n - 1) ^ 2 + n ^ 2) ^ 2 + 4 * cb * (n - 1) ^ 2 * n ^ 2) * hs

/-- Closed-form $4 \times 4$ determinant of $\mathbf{L}_{22}$ for a perfectly free lower boundary
($\psi_b(H) = 0$) and scaled interface flux rows $p = c_w (\mathbf{s}\mathbf{D})$,
$q = c_b (\mathbf{t}\mathbf{D})$:
$$\det \mathbf{L}_{22} = -2(c_w + c_b)\big((N - 1)^2 + N^2\big).$$ -/
theorem det_tauBlockL22_free {N : ℕ} (hN : 2 ≤ N) (cw cb : ℂ) :
    (tauBlockL22Sq hN .free (cw • (rowS N ᵥ* chebyshevDiffMatrix ℂ N))
      (cb • (rowT N ᵥ* chebyshevDiffMatrix ℂ N))).det =
      -2 * (cw + cb) * (((N - 1 : ℕ) : ℂ) ^ 2 + (N : ℂ) ^ 2) := by
  let M := tauBlockL22Sq hN .free (cw • (rowS N ᵥ* chebyshevDiffMatrix ℂ N))
    (cb • (rowT N ᵥ* chebyshevDiffMatrix ℂ N))
  have hs_sq : ((-1 : ℂ) ^ (N - 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
  have hNs : (-1 : ℂ) ^ N = -((-1 : ℂ) ^ (N - 1)) := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega]
    rw [pow_succ]
    ring
  have hN1 : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := Nat.cast_pred (by omega)
  have hm00 : M 0 0 = 1 := by
    simp [M, tauBlockL22Sq, tauBlockL22, boundaryEqEquiv, vecBoundary_rowT]
  have hm01 : M 0 1 = 1 := by
    simp [M, tauBlockL22Sq, tauBlockL22, boundaryEqEquiv, vecBoundary_rowT]
  have hm02 : M 0 2 = 0 := by simp [M, tauBlockL22Sq, tauBlockL22, boundaryEqEquiv]
  have hm03 : M 0 3 = 0 := by simp [M, tauBlockL22Sq, tauBlockL22, boundaryEqEquiv]
  have hm10 : M 1 0 = (-1 : ℂ) ^ (N - 1) := by
    simp [M, tauBlockL22Sq, tauBlockL22, boundaryEqEquiv, vecBoundary_rowS]
  have hm11 : M 1 1 = -((-1 : ℂ) ^ (N - 1)) := by
    have hpow : (-1 : ℂ) ^ (N - 1 + 1) = -((-1 : ℂ) ^ (N - 1)) := by
      rw [pow_succ]; ring
    simpa [M, tauBlockL22Sq, tauBlockL22, boundaryEqEquiv, vecBoundary_rowS] using hpow
  have hm12 : M 1 2 = -1 := by
    simp [M, tauBlockL22Sq, tauBlockL22, boundaryEqEquiv, vecBoundary_rowT]
  have hm13 : M 1 3 = -1 := by
    simp [M, tauBlockL22Sq, tauBlockL22, boundaryEqEquiv, vecBoundary_rowT]
  have hm20 : M 2 0 = cw * (-((-1 : ℂ) ^ (N - 1)) * ((N : ℂ) - 1) ^ 2) := by
    change vecBoundary hN (cw • (rowS N ᵥ* chebyshevDiffMatrix ℂ N)) 0 = _
    simp only [vecBoundary, Pi.smul_apply, smul_eq_mul]
    have h0 := vecBoundary_rowS_mul_diffMatrix hN 0
    simp only [vecBoundary, Fin.val_zero, add_zero] at h0
    rw [h0, hNs, hN1]
  have hm21 : M 2 1 = cw * ((-1 : ℂ) ^ (N - 1) * (N : ℂ) ^ 2) := by
    change vecBoundary hN (cw • (rowS N ᵥ* chebyshevDiffMatrix ℂ N)) 1 = _
    simp only [vecBoundary, Pi.smul_apply, smul_eq_mul]
    have h1 := vecBoundary_rowS_mul_diffMatrix hN 1
    simp only [vecBoundary, Fin.val_one] at h1
    have heq1 : N - 1 + 1 = N := by omega
    have hpow : (-1 : ℂ) ^ (N + 1) = (-1 : ℂ) ^ (N - 1) := by
      rw [pow_succ, hNs]
      ring
    rw [heq1, hpow] at h1
    rw [h1]
  have hm22 : M 2 2 = -(cb * ((N : ℂ) - 1) ^ 2) := by
    change -(vecBoundary hN (cb • (rowT N ᵥ* chebyshevDiffMatrix ℂ N)) 0) = _
    simp only [vecBoundary, Pi.smul_apply, smul_eq_mul]
    have h0 := vecBoundary_rowT_mul_diffMatrix hN 0
    simp only [vecBoundary, Fin.val_zero, add_zero] at h0
    rw [h0, hN1]
  have hm23 : M 2 3 = -(cb * (N : ℂ) ^ 2) := by
    change -(vecBoundary hN (cb • (rowT N ᵥ* chebyshevDiffMatrix ℂ N)) 1) = _
    simp only [vecBoundary, Pi.smul_apply, smul_eq_mul]
    have h1 := vecBoundary_rowT_mul_diffMatrix hN 1
    simp only [vecBoundary, Fin.val_one, show N - 1 + 1 = N by omega] at h1
    rw [h1]
  have hm30 : M 3 0 = 0 := by simp [M, tauBlockL22Sq, tauBlockL22, boundaryEqEquiv]
  have hm31 : M 3 1 = 0 := by simp [M, tauBlockL22Sq, tauBlockL22, boundaryEqEquiv]
  have hm32 : M 3 2 = (-1 : ℂ) ^ (N - 1) := by
    simp [M, tauBlockL22Sq, tauBlockL22, boundaryEqEquiv, bottomBoundaryRow, vecBoundary_rowS]
  have hm33 : M 3 3 = -((-1 : ℂ) ^ (N - 1)) := by
    have hpow : (-1 : ℂ) ^ (N - 1 + 1) = -((-1 : ℂ) ^ (N - 1)) := by
      rw [pow_succ]; ring
    simpa [M, tauBlockL22Sq, tauBlockL22, boundaryEqEquiv, bottomBoundaryRow, vecBoundary_rowS]
      using hpow
  change M.det = -2 * (cw + cb) * (((N - 1 : ℕ) : ℂ) ^ 2 + (N : ℂ) ^ 2)
  rw [hN1]
  exact det_fin4_free_ring M cw cb (N : ℂ) ((-1 : ℂ) ^ (N - 1)) hs_sq
    hm00 hm01 hm02 hm03 hm10 hm11 hm12 hm13 hm20 hm21 hm22 hm23 hm30 hm31 hm32 hm33

/-- Closed-form $4 \times 4$ determinant of $\mathbf{L}_{22}$ for a perfectly rigid lower boundary
($\psi_b'(H) = 0$) and scaled interface flux rows $p = c_w (\mathbf{s}\mathbf{D})$,
$q = c_b (\mathbf{t}\mathbf{D})$:
$$\det \mathbf{L}_{22} = c_w \big((N - 1)^2 + N^2\big)^2 + 4 c_b (N - 1)^2 N^2.$$ -/
theorem det_tauBlockL22_rigid {N : ℕ} (hN : 2 ≤ N) (cw cb : ℂ) :
    (tauBlockL22Sq hN .rigid (cw • (rowS N ᵥ* chebyshevDiffMatrix ℂ N))
      (cb • (rowT N ᵥ* chebyshevDiffMatrix ℂ N))).det =
      cw * (((N - 1 : ℕ) : ℂ) ^ 2 + (N : ℂ) ^ 2) ^ 2 +
        4 * cb * ((N - 1 : ℕ) : ℂ) ^ 2 * (N : ℂ) ^ 2 := by
  let M := tauBlockL22Sq hN .rigid (cw • (rowS N ᵥ* chebyshevDiffMatrix ℂ N))
    (cb • (rowT N ᵥ* chebyshevDiffMatrix ℂ N))
  have hs_sq : ((-1 : ℂ) ^ (N - 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
  have hNs : (-1 : ℂ) ^ N = -((-1 : ℂ) ^ (N - 1)) := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega]
    rw [pow_succ]
    ring
  have hN1 : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := Nat.cast_pred (by omega)
  have hm00 : M 0 0 = 1 := by
    simp [M, tauBlockL22Sq, tauBlockL22, boundaryEqEquiv, vecBoundary_rowT]
  have hm01 : M 0 1 = 1 := by
    simp [M, tauBlockL22Sq, tauBlockL22, boundaryEqEquiv, vecBoundary_rowT]
  have hm02 : M 0 2 = 0 := by simp [M, tauBlockL22Sq, tauBlockL22, boundaryEqEquiv]
  have hm03 : M 0 3 = 0 := by simp [M, tauBlockL22Sq, tauBlockL22, boundaryEqEquiv]
  have hm10 : M 1 0 = (-1 : ℂ) ^ (N - 1) := by
    simp [M, tauBlockL22Sq, tauBlockL22, boundaryEqEquiv, vecBoundary_rowS]
  have hm11 : M 1 1 = -((-1 : ℂ) ^ (N - 1)) := by
    have hpow : (-1 : ℂ) ^ (N - 1 + 1) = -((-1 : ℂ) ^ (N - 1)) := by
      rw [pow_succ]; ring
    simpa [M, tauBlockL22Sq, tauBlockL22, boundaryEqEquiv, vecBoundary_rowS] using hpow
  have hm12 : M 1 2 = -1 := by
    simp [M, tauBlockL22Sq, tauBlockL22, boundaryEqEquiv, vecBoundary_rowT]
  have hm13 : M 1 3 = -1 := by
    simp [M, tauBlockL22Sq, tauBlockL22, boundaryEqEquiv, vecBoundary_rowT]
  have hm20 : M 2 0 = cw * (-((-1 : ℂ) ^ (N - 1)) * ((N : ℂ) - 1) ^ 2) := by
    change vecBoundary hN (cw • (rowS N ᵥ* chebyshevDiffMatrix ℂ N)) 0 = _
    simp only [vecBoundary, Pi.smul_apply, smul_eq_mul]
    have h0 := vecBoundary_rowS_mul_diffMatrix hN 0
    simp only [vecBoundary, Fin.val_zero, add_zero] at h0
    rw [h0, hNs, hN1]
  have hm21 : M 2 1 = cw * ((-1 : ℂ) ^ (N - 1) * (N : ℂ) ^ 2) := by
    change vecBoundary hN (cw • (rowS N ᵥ* chebyshevDiffMatrix ℂ N)) 1 = _
    simp only [vecBoundary, Pi.smul_apply, smul_eq_mul]
    have h1 := vecBoundary_rowS_mul_diffMatrix hN 1
    simp only [vecBoundary, Fin.val_one] at h1
    have heq1 : N - 1 + 1 = N := by omega
    have hpow : (-1 : ℂ) ^ (N + 1) = (-1 : ℂ) ^ (N - 1) := by
      rw [pow_succ, hNs]
      ring
    rw [heq1, hpow] at h1
    rw [h1]
  have hm22 : M 2 2 = -(cb * ((N : ℂ) - 1) ^ 2) := by
    change -(vecBoundary hN (cb • (rowT N ᵥ* chebyshevDiffMatrix ℂ N)) 0) = _
    simp only [vecBoundary, Pi.smul_apply, smul_eq_mul]
    have h0 := vecBoundary_rowT_mul_diffMatrix hN 0
    simp only [vecBoundary, Fin.val_zero, add_zero] at h0
    rw [h0, hN1]
  have hm23 : M 2 3 = -(cb * (N : ℂ) ^ 2) := by
    change -(vecBoundary hN (cb • (rowT N ᵥ* chebyshevDiffMatrix ℂ N)) 1) = _
    simp only [vecBoundary, Pi.smul_apply, smul_eq_mul]
    have h1 := vecBoundary_rowT_mul_diffMatrix hN 1
    simp only [vecBoundary, Fin.val_one, show N - 1 + 1 = N by omega] at h1
    rw [h1]
  have hm30 : M 3 0 = 0 := by simp [M, tauBlockL22Sq, tauBlockL22, boundaryEqEquiv]
  have hm31 : M 3 1 = 0 := by simp [M, tauBlockL22Sq, tauBlockL22, boundaryEqEquiv]
  have hm32 : M 3 2 = -((-1 : ℂ) ^ (N - 1)) * ((N : ℂ) - 1) ^ 2 := by
    change vecBoundary hN (rowS N ᵥ* chebyshevDiffMatrix ℂ N) 0 = _
    have h0 := vecBoundary_rowS_mul_diffMatrix hN 0
    simp only [Fin.val_zero, add_zero] at h0
    rw [h0, hNs, hN1]
  have hm33 : M 3 3 = (-1 : ℂ) ^ (N - 1) * (N : ℂ) ^ 2 := by
    change vecBoundary hN (rowS N ᵥ* chebyshevDiffMatrix ℂ N) 1 = _
    have h1 := vecBoundary_rowS_mul_diffMatrix hN 1
    simp only [Fin.val_one, show N - 1 + 1 = N by omega] at h1
    have hpow : (-1 : ℂ) ^ (N + 1) = (-1 : ℂ) ^ (N - 1) := by
      rw [pow_succ, hNs]
      ring
    rw [hpow] at h1
    rw [h1]
  change M.det = cw * (((N - 1 : ℕ) : ℂ) ^ 2 + (N : ℂ) ^ 2) ^ 2 +
    4 * cb * ((N - 1 : ℕ) : ℂ) ^ 2 * (N : ℂ) ^ 2
  rw [hN1]
  exact det_fin4_rigid_ring M cw cb (N : ℂ) ((-1 : ℂ) ^ (N - 1)) hs_sq
    hm00 hm01 hm02 hm03 hm10 hm11 hm12 hm13 hm20 hm21 hm22 hm23 hm30 hm31 hm32 hm33

/-- Positivity / nonvanishing of $\det \mathbf{L}_{22}$ for every Chebyshev truncation order
$N \ge 2$, every positive interface scaling coefficients $c_w, c_b > 0$ (covering both the
chain-rule-corrected $c_w = 1 / (h \rho_w(h)), c_b = 1 / ((H - h)\rho_b(h))$ and the unscaled
$c_w = 1/\rho_w(h), c_b = 1/\rho_b(h)$), and both free and rigid bottom boundary conditions. -/
theorem tauBlockL22_det_ne_zero {N : ℕ} (hN : 2 ≤ N) (bc : BottomBoundaryCondition)
    {cw cb : ℝ} (hcw : 0 < cw) (hcb : 0 < cb) :
    IsUnit (tauBlockL22Sq hN bc ((cw : ℂ) • (rowS N ᵥ* chebyshevDiffMatrix ℂ N))
      ((cb : ℂ) • (rowT N ᵥ* chebyshevDiffMatrix ℂ N))).det := by
  rw [isUnit_iff_ne_zero]
  have hNm1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  cases bc
  · rw [det_tauBlockL22_free hN (cw : ℂ) (cb : ℂ)]
    have hpos : (0 : ℝ) < 2 * (cw + cb) * (((N - 1 : ℕ) : ℝ) ^ 2 + (N : ℝ) ^ 2) := by
      positivity
    rw [show -2 * ((cw : ℂ) + (cb : ℂ)) * (((N - 1 : ℕ) : ℂ) ^ 2 + (N : ℂ) ^ 2) =
      ((-(2 * (cw + cb) * (((N - 1 : ℕ) : ℝ) ^ 2 + (N : ℝ) ^ 2)) : ℝ) : ℂ) by
        push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hpos.ne')
  · rw [det_tauBlockL22_rigid hN (cw : ℂ) (cb : ℂ)]
    have hpos :
        (0 : ℝ) < cw * (((N - 1 : ℕ) : ℝ) ^ 2 + (N : ℝ) ^ 2) ^ 2 +
          4 * cb * ((N - 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ 2 := by
      positivity
    rw [show (cw : ℂ) * (((N - 1 : ℕ) : ℂ) ^ 2 + (N : ℂ) ^ 2) ^ 2 +
        4 * (cb : ℂ) * ((N - 1 : ℕ) : ℂ) ^ 2 * (N : ℂ) ^ 2 =
      ((cw * (((N - 1 : ℕ) : ℝ) ^ 2 + (N : ℝ) ^ 2) ^ 2 +
        4 * cb * ((N - 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'

/-! ### Section 4: Schur-Complement Boundary Elimination (`Eq. (40)`) -/

/-- Schur-complement reduced $(2N - 2) \times (2N - 2)$ modal matrix
$\mathbf{L}_{11} - \mathbf{L}_{12} \mathbf{L}_{22}^{-1} \mathbf{L}_{21}$ (`Eq. (40)`). -/
noncomputable def schurReducedOperator {N : ℕ} (hN : 2 ≤ N)
    (bc : BottomBoundaryCondition) (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (pRow qRow : Fin (N + 1) → ℂ) :
    Matrix (TwoLayerInteriorIndex N) (TwoLayerInteriorIndex N) ℂ :=
  tauBlockL11 hN A B -
    tauBlockL12Sq hN A B * (tauBlockL22Sq hN bc pRow qRow)⁻¹ * tauBlockL21 hN bc pRow qRow

/-- Exact Schur-complement elimination theorem (`Eq. (40)`): when $\mathbf{L}_{22}$ is
invertible, solving the coupled DAE `Eq. (39)` for $(\hat{\bm{\psi}}_1, \hat{\bm{\psi}}_2)$ is
equivalent to eliminating the four highest-order boundary/interface coefficients via
$\hat{\bm{\psi}}_2 = -\mathbf{L}_{22}^{-1}\mathbf{L}_{21}\hat{\bm{\psi}}_1$ and solving the
reduced $(2N - 2)$-dimensional standard eigenvalue equation
`schurReducedOperator *ᵥ ψ₁ = μ • ψ₁`. -/
theorem schurComplementReduction_iff {N : ℕ} (hN : 2 ≤ N)
    (bc : BottomBoundaryCondition) (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (pRow qRow : Fin (N + 1) → ℂ) [Invertible (tauBlockL22Sq hN bc pRow qRow)]
    (ψ₁ : TwoLayerInteriorIndex N → ℂ) (ψ₂ : TauBoundaryEqIndex → ℂ) (μ : ℂ) :
    (tauBlockL11 hN A B *ᵥ ψ₁ + tauBlockL12Sq hN A B *ᵥ ψ₂ = μ • ψ₁ ∧
      tauBlockL21 hN bc pRow qRow *ᵥ ψ₁ + tauBlockL22Sq hN bc pRow qRow *ᵥ ψ₂ = 0) ↔
    (ψ₂ = -(⅟(tauBlockL22Sq hN bc pRow qRow) *ᵥ (tauBlockL21 hN bc pRow qRow *ᵥ ψ₁)) ∧
      schurReducedOperator hN bc A B pRow qRow *ᵥ ψ₁ = μ • ψ₁) := by
  have hinv_eq :
      (tauBlockL22Sq hN bc pRow qRow)⁻¹ = ⅟(tauBlockL22Sq hN bc pRow qRow) :=
    Matrix.inv_eq_left_inv (invOf_mul_self _)
  have h2_equiv :
      tauBlockL21 hN bc pRow qRow *ᵥ ψ₁ + tauBlockL22Sq hN bc pRow qRow *ᵥ ψ₂ = 0 ↔
        ψ₂ = -(⅟(tauBlockL22Sq hN bc pRow qRow) *ᵥ (tauBlockL21 hN bc pRow qRow *ᵥ ψ₁)) := by
    constructor
    · intro h2
      have hmul := congrArg (⅟(tauBlockL22Sq hN bc pRow qRow) *ᵥ ·) h2
      rw [Matrix.mulVec_add, Matrix.mulVec_zero, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, invOf_mul_self, Matrix.one_mulVec] at hmul
      have hsub := eq_neg_of_add_eq_zero_right hmul
      rw [← Matrix.mulVec_mulVec] at hsub
      exact hsub
    · intro hψ₂
      rw [hψ₂, Matrix.mulVec_neg, Matrix.mulVec_mulVec, mul_invOf_self, Matrix.one_mulVec,
        add_neg_cancel]
  have hschur_mul :
      schurReducedOperator hN bc A B pRow qRow *ᵥ ψ₁ =
        tauBlockL11 hN A B *ᵥ ψ₁ +
          tauBlockL12Sq hN A B *ᵥ
            (-(⅟(tauBlockL22Sq hN bc pRow qRow) *ᵥ (tauBlockL21 hN bc pRow qRow *ᵥ ψ₁))) := by
    rw [schurReducedOperator, hinv_eq, Matrix.sub_mulVec, Matrix.mulVec_neg, sub_eq_add_neg]
    congr 2
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  constructor
  · rintro ⟨h1, h2⟩
    have hψ₂ := h2_equiv.mp h2
    refine ⟨hψ₂, ?_⟩
    rw [hschur_mul, ← hψ₂]
    exact h1
  · rintro ⟨hψ₂, h1⟩
    refine ⟨?_, h2_equiv.mpr hψ₂⟩
    rw [← h1, hschur_mul, ← hψ₂]

/-- Characteristic-polynomial / block-determinant factorization connecting the full $(2N + 2) \times
(2N + 2)$ DAE matrix pencil `L - μ * diag(I, 0)` to the reduced $(2N - 2) \times (2N - 2)$
Schur-complement pencil `schurReducedOperator - μ * 1`. -/
theorem tauPencilDet_eq_det_L22_mul_det_schur {N : ℕ} (hN : 2 ≤ N)
    (bc : BottomBoundaryCondition) (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (pRow qRow : Fin (N + 1) → ℂ) [Invertible (tauBlockL22Sq hN bc pRow qRow)] (μ : ℂ) :
    (Matrix.fromBlocks (tauBlockL11 hN A B - μ • 1) (tauBlockL12Sq hN A B)
        (tauBlockL21 hN bc pRow qRow) (tauBlockL22Sq hN bc pRow qRow)).det =
      (tauBlockL22Sq hN bc pRow qRow).det *
        (schurReducedOperator hN bc A B pRow qRow - μ • 1).det := by
  have hinv_eq : (tauBlockL22Sq hN bc pRow qRow)⁻¹ = ⅟(tauBlockL22Sq hN bc pRow qRow) :=
    Matrix.inv_eq_left_inv (invOf_mul_self _)
  rw [Matrix.det_fromBlocks₂₂, schurReducedOperator, hinv_eq]
  congr 2
  rw [sub_right_comm]

end Papers.arxiv_2010_06228

end
