module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn P. Drake, Grady B. Wright, "A
   stable algorithm for divergence-free radial basis functions in the flat limit",
   arXiv:2001.04557 (v2), https://arxiv.org/abs/2001.04557, DOI:
   https://doi.org/10.1016/j.jcp.2020.109595. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder

/-!
# Analytical Cancellation and Block QR Matrix Factorization for Vector RBF-QR

This module formalizes the algebraic, combinatorial, and numerical-linear-algebraic core of the
Vector RBF-QR algorithm from Section 3 of Kathryn P. Drake and Grady B. Wright, *A stable algorithm
for divergence-free radial basis functions in the flat limit* (`arXiv:2001.04557v2`).

1. **Diagonal–Hadamard identities (`Matrix`)**: Entrywise evaluation of
   `diagonal d₁ * (Matrix.of 1 : Matrix m n R) * diagonal d₂`, the Horn–Johnson factorization
   `diagonal d₁ * A * diagonal d₂ = A ⊙ (diagonal d₁ * (Matrix.of 1 : Matrix m n R) * diagonal d₂)`,
   and its nonsingular-inverse form over a field when all entries of `e₁` are nonzero.
2. **Arithmetic indexing of divergence-free vector spherical harmonic modes (`SphericalHarmonic`)**:
   Mode count $\sum_{\mu=1}^{M} (2\mu + 1) = M(M + 2)$, 0-indexed degree `vshModeDegree`, order
   `vshModeOrder`, inverse index `vshModeIndex`, monotonicity of degree, the bijection
   `vshModeEquiv`, and the minimal truncation degree `minTruncationDegree n = ⌈√(2n + 1) - 1⌉₊`.
3. **Diagonal power matrices and analytical cancellation (`Matrix`)**: Power matrices `rbfQrDiagE`,
   `rbfQrDiagE1`, `rbfQrDiagE2`, and division-free `rbfQrEtilde`, proving
   `(rbfQrDiagE1 N₁ ε)⁻¹ * W * rbfQrDiagE2 N₁ N₂ ε = W ⊙ rbfQrEtilde N₁ N₂ ε` for `ε ≠ 0`, uniform
   $\mathcal{O}(\varepsilon^2)$ decay and vanishing at `ε = 0` when `N₁ = μ₀ * (μ₀ + 2)`, and
   `ε ^ 0 = 1` entries when `N₁` splits a degree block.
4. **Block QR factorization, basis equivalence, and $\varepsilon$-independent QR (`Matrix`)**:
   Horizontal block splitting `(leftSquareBlock, rightRectBlock)`, transformed coefficient matrix
   `rbfQrBtilde`, block QR existence via `Matrix.exists_qr_factorization`, QR-choice invariance of
   `R₁⁻¹ * R₂`, exact factorization and transposed column-space span equality, and single-QR
   $\varepsilon$-independent rescaling via `rbfQrCoeffEtilde`.

## Main declarations

* `Matrix.diagonal_mul_of_one_mul_diagonal_apply`, `Matrix.diagonal_mul_of_one_mul_diagonal`,
  `Matrix.diagonal_mul_mul_diagonal_eq_hadamard`, `Matrix.inv_diagonal_eq_of_ne_zero`,
  `Matrix.inv_diagonal_mul_mul_diagonal_eq_hadamard`.
* `SphericalHarmonic.sum_Icc_two_mul_add_one`, `SphericalHarmonic.vshModeDegree`,
  `SphericalHarmonic.vshModeOrder`, `SphericalHarmonic.vshModeIndex`,
  `SphericalHarmonic.vshModeEquiv`, `SphericalHarmonic.minTruncationDegree`.
* `Matrix.rbfQrDiagE`, `Matrix.rbfQrDiagE1`, `Matrix.rbfQrDiagE2`, `Matrix.rbfQrEtilde`,
  `Matrix.inv_rbfQrDiagE1_mul_of_one_mul_rbfQrDiagE2`,
  `Matrix.inv_rbfQrDiagE1_mul_mul_rbfQrDiagE2`, `Matrix.rbfQrEtilde_zero`,
  `Matrix.abs_rbfQrEtilde_le_sq`, `Matrix.exists_rbfQrEtilde_eq_one_of_split_degree`.
* `Matrix.leftSquareBlock`, `Matrix.rightRectBlock`, `Matrix.rbfQrBtilde`,
  `Matrix.exists_block_qr_factorization`, `Matrix.rbfQr_factorization_eq`,
  `Matrix.isUnit_det_rbfQrTransition`, `Matrix.colSpace_transpose_rbfQr_eq`,
  `Matrix.rbfQrCoeffEtilde`, `Matrix.rbfQrBtilde_mul_diagonal_eq`,
  `Matrix.exists_eps_indep_qr_rbfQrBtilde`.

## Source correspondence

* `vector_rbf_qr_short_arxiv.tex` (`arXiv:2001.04557v2`), Section 3:
  * Mode ordering and truncation (Eqs. (19)–(21)): `SphericalHarmonic.sum_Icc_two_mul_add_one`,
    `SphericalHarmonic.vshModeDegree`, `SphericalHarmonic.vshModeOrder`,
    `SphericalHarmonic.vshModeIndex`, `SphericalHarmonic.vshModeEquiv`,
    `SphericalHarmonic.minTruncationDegree`,
    `SphericalHarmonic.two_mul_le_minTruncationDegree_mul_add_two`,
    `SphericalHarmonic.minTruncationDegree_sub_one_mul_add_one_lt_two_mul`,
    `SphericalHarmonic.minTruncationDegree_of_two_mul_eq`.
  * Diagonal power blocks and Hadamard cancellation (Eqs. (22), (26), (27), and Horn & Johnson
    Lemma 5.1.2):
    `Matrix.diagonal_mul_of_one_mul_diagonal_apply`, `Matrix.diagonal_mul_mul_diagonal_eq_hadamard`,
    `Matrix.inv_diagonal_mul_mul_diagonal_eq_hadamard`, `Matrix.rbfQrDiagE`, `Matrix.rbfQrDiagE1`,
    `Matrix.rbfQrDiagE2`, `Matrix.rbfQrEtilde`, `Matrix.inv_rbfQrDiagE1_mul_mul_rbfQrDiagE2`,
    `Matrix.rbfQrEtilde_top_left_apply`, `Matrix.rbfQrEtilde_bottom_left_apply`,
    `Matrix.rbfQrEtilde_zero`, `Matrix.abs_rbfQrEtilde_le_sq`.
  * Block QR factorization and basis equivalence (Eqs. (23)–(25)): `Matrix.leftSquareBlock`,
    `Matrix.rightRectBlock`,
    `Matrix.rbfQrBtilde`, `Matrix.exists_block_qr_factorization`, `Matrix.rbfQr_factorization_eq`,
    `Matrix.isUnit_det_rbfQrTransition`, `Matrix.colSpace_transpose_rbfQr_eq`,
    `Matrix.exists_rbfQr_basis_factorization`.
  * Remarks 3.1 and 3.2 (lines 1098–1104): `Matrix.rbfQrCoeffEtilde`,
    `Matrix.inv_leftSquareBlock_mul_rightRectBlock_mul_diagonal`,
    `Matrix.rightRectBlock_rbfQrBtilde_mul_diagonal`, `Matrix.rbfQrBtilde_mul_diagonal_eq`,
    `Matrix.exists_eps_indep_qr_rbfQrBtilde`, `Matrix.exists_rbfQrEtilde_eq_one_of_split_degree`,
    `Matrix.exists_rbfQrEtilde_eq_one_of_two_mul_lt_minTruncationDegree`.

## Formalization notes

* Section 3, Eq. (26) (`vector_rbf_qr_short_arxiv.tex`, line 1072) omits the trailing $Y$ factor
  on the middle and right-hand expressions.
-/

public section

namespace Papers.arxiv_2001_04557
open _root_.Matrix


open scoped Matrix

/-! ### 1. Diagonal–Hadamard product identities -/

namespace Matrix

section DiagonalHadamardSemiring
variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Semiring R]

/-- Entrywise evaluation of `diagonal d₁ * (Matrix.of 1 : Matrix m n R) * diagonal d₂` against the
all-ones matrix `Matrix.of 1`. -/
@[grind =] theorem diagonal_mul_of_one_mul_diagonal_apply (d₁ : m → R) (d₂ : n → R) (i : m)
    (j : n) : (diagonal d₁ * (Matrix.of 1 : Matrix m n R) * diagonal d₂) i j = d₁ i * d₂ j := by
  rw [mul_diagonal, diagonal_mul, of_apply, Pi.one_apply, Pi.one_apply, mul_one]

/-- Explicit outer-product representation of
`diagonal d₁ * (Matrix.of 1 : Matrix m n R) * diagonal d₂`. -/
theorem diagonal_mul_of_one_mul_diagonal (d₁ : m → R) (d₂ : n → R) :
    diagonal d₁ * (Matrix.of 1 : Matrix m n R) * diagonal d₂ =
      Matrix.of fun i j ↦ d₁ i * d₂ j := by
  ext i j; exact diagonal_mul_of_one_mul_diagonal_apply d₁ d₂ i j
end DiagonalHadamardSemiring

section DiagonalHadamardCommSemiring
variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommSemiring R]

/-- **Diagonal–Hadamard factorization**: multiplying a rectangular matrix `A` on the left and right
by diagonal matrices equals the Hadamard product of `A` with the corresponding diagonal sandwich of
the all-ones matrix `Matrix.of 1`. -/
theorem diagonal_mul_mul_diagonal_eq_hadamard (d₁ : m → R) (A : Matrix m n R) (d₂ : n → R) :
    diagonal d₁ * A * diagonal d₂ =
      A ⊙ (diagonal d₁ * (Matrix.of 1 : Matrix m n R) * diagonal d₂) := by
  ext i j
  rw [hadamard_apply, diagonal_mul_of_one_mul_diagonal_apply, mul_diagonal, diagonal_mul]; ring
end DiagonalHadamardCommSemiring

section DiagonalHadamardField
variable {m n K : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Field K]

private lemma isUnit_det_diagonal_of_ne_zero {e₁ : m → K} (he₁ : ∀ i, e₁ i ≠ 0) :
    IsUnit (diagonal e₁).det := by
  rw [det_diagonal, isUnit_iff_ne_zero]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ he₁ i

/-- Over a field, when every entry of `e₁` is nonzero, the nonsingular matrix inverse of
`diagonal e₁` is the entrywise inverse diagonal matrix `diagonal fun i ↦ (e₁ i)⁻¹`. -/
@[grind =] theorem inv_diagonal_eq_of_ne_zero {e₁ : m → K} (he₁ : ∀ i, e₁ i ≠ 0) :
    (diagonal e₁)⁻¹ = diagonal fun i ↦ (e₁ i)⁻¹ := by
  apply inv_eq_left_inv; rw [diagonal_mul_diagonal]
  convert diagonal_one (n := m) (α := K) with i; exact inv_mul_cancel₀ (he₁ i)

/-- Entrywise evaluation of `(diagonal e₁)⁻¹ * (Matrix.of 1 : Matrix m n K) * diagonal e₂` when all
entries of `e₁` are nonzero. -/
@[grind =] theorem inv_diagonal_mul_of_one_mul_diagonal_apply {e₁ : m → K} (he₁ : ∀ i, e₁ i ≠ 0)
    (e₂ : n → K) (i : m) (j : n) :
    ((diagonal e₁)⁻¹ * (Matrix.of 1 : Matrix m n K) * diagonal e₂) i j = (e₁ i)⁻¹ * e₂ j := by
  rw [inv_diagonal_eq_of_ne_zero he₁, diagonal_mul_of_one_mul_diagonal_apply]

/-- Nonsingular-inverse form of the diagonal–Hadamard identity over a field: when every entry of
`e₁` is nonzero, `(diagonal e₁)⁻¹ * A * diagonal e₂` equals the Hadamard product of `A` with
`(diagonal e₁)⁻¹ * (Matrix.of 1 : Matrix m n K) * diagonal e₂`. -/
theorem inv_diagonal_mul_mul_diagonal_eq_hadamard {e₁ : m → K} (he₁ : ∀ i, e₁ i ≠ 0)
    (A : Matrix m n K) (e₂ : n → K) :
    (diagonal e₁)⁻¹ * A * diagonal e₂ =
      A ⊙ ((diagonal e₁)⁻¹ * (Matrix.of 1 : Matrix m n K) * diagonal e₂) := by
  rw [inv_diagonal_eq_of_ne_zero he₁, diagonal_mul_mul_diagonal_eq_hadamard]
end DiagonalHadamardField

end Matrix

/-! ### 2. Arithmetic indexing of divergence-free vector spherical harmonic modes -/

namespace SphericalHarmonic

/-- Cumulative mode count $\sum_{\mu=1}^{M} (2\mu + 1) = M(M + 2)$ of divergence-free vector
spherical harmonics of degrees $1 \le \mu \le M$. -/
theorem sum_Icc_two_mul_add_one (M : ℕ) :
    ∑ μ ∈ Finset.Icc 1 M, (2 * μ + 1) = M * (M + 2) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos M), ih]; ring

/-- Spherical harmonic degree $\mu = \lfloor\sqrt{k + 1}\rfloor \ge 1$ of the 0-indexed
divergence-free vector spherical harmonic mode $k \in \mathbb{N}$. -/
def vshModeDegree (k : ℕ) : ℕ := Nat.sqrt (k + 1)
/-- Definitional formula for `SphericalHarmonic.vshModeDegree`. -/
theorem vshModeDegree_def (k : ℕ) : vshModeDegree k = Nat.sqrt (k + 1) := by rfl

/-- Azimuthal order $\nu = k + 1 - (\mu^2 + \mu) \in \{-\mu, \dots, \mu\}$ of the 0-indexed
divergence-free vector spherical harmonic mode $k \in \mathbb{N}$, where
$\mu = \lfloor\sqrt{k + 1}\rfloor$. -/
def vshModeOrder (k : ℕ) : ℤ :=
  (k : ℤ) + 1 - ((Nat.sqrt (k + 1) : ℤ) ^ 2 + (Nat.sqrt (k + 1) : ℤ))
/-- Definitional formula for `SphericalHarmonic.vshModeOrder`. -/
theorem vshModeOrder_def (k : ℕ) :
    vshModeOrder k = (k : ℤ) + 1 - ((Nat.sqrt (k + 1) : ℤ) ^ 2 + (Nat.sqrt (k + 1) : ℤ)) := by
  rfl

/-- 0-based column index `((μ : ℤ) * (μ + 1) - 1 + ν).toNat` of the divergence-free vector
spherical harmonic mode of degree $\mu \ge 1$ and azimuthal order $-\mu \le \nu \le \mu$. -/
def vshModeIndex (μ : ℕ) (ν : ℤ) : ℕ := ((μ : ℤ) * ((μ : ℤ) + 1) - 1 + ν).toNat
/-- Definitional formula for `SphericalHarmonic.vshModeIndex`. -/
theorem vshModeIndex_def (μ : ℕ) (ν : ℤ) :
    vshModeIndex μ ν = ((μ : ℤ) * ((μ : ℤ) + 1) - 1 + ν).toNat := by rfl

private lemma nat_sqrt_three : Nat.sqrt 3 = 1 :=
  le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by decide))) (Nat.le_sqrt.mpr (by decide))

@[simp, grind =] theorem vshModeDegree_zero : vshModeDegree 0 = 1 := by decide
@[simp, grind =] theorem vshModeOrder_zero : vshModeOrder 0 = -1 := by decide
@[simp, grind =] theorem vshModeDegree_one : vshModeDegree 1 = 1 := by simp [vshModeDegree]
@[simp, grind =] theorem vshModeOrder_one : vshModeOrder 1 = 0 := by simp [vshModeOrder]
@[simp, grind =] theorem vshModeDegree_two : vshModeDegree 2 = 1 := by
  simp [vshModeDegree, nat_sqrt_three]
@[simp, grind =] theorem vshModeOrder_two : vshModeOrder 2 = 1 := by
  simp [vshModeOrder, nat_sqrt_three]
@[simp, grind =] theorem vshModeIndex_one_neg_one : vshModeIndex 1 (-1) = 0 := by decide
@[simp, grind =] theorem vshModeIndex_one_zero : vshModeIndex 1 0 = 1 := by decide
@[simp, grind =] theorem vshModeIndex_one_one : vshModeIndex 1 1 = 2 := by decide

/-- Every divergence-free vector spherical harmonic mode index `k` has degree at least `1`
(excluding the $\mu = 0$ scalar mode annihilated by the surface-curl operator). -/
theorem one_le_vshModeDegree (k : ℕ) : 1 ≤ vshModeDegree k := Nat.le_sqrt.mpr (by omega)
/-- Strict positivity of `SphericalHarmonic.vshModeDegree k`. -/
theorem vshModeDegree_pos (k : ℕ) : 0 < vshModeDegree k := one_le_vshModeDegree k

/-- The azimuthal order `vshModeOrder k` always satisfies `|vshModeOrder k| ≤ vshModeDegree k`. -/
theorem abs_vshModeOrder_le (k : ℕ) : |vshModeOrder k| ≤ (vshModeDegree k : ℤ) := by
  rw [vshModeOrder_def, vshModeDegree_def]; set s := Nat.sqrt (k + 1)
  have hloZ : (s : ℤ) ^ 2 ≤ (k : ℤ) + 1 := by
    simpa [sq] using (Int.ofNat_le.mpr (Nat.sqrt_le (k + 1)) : ((s * s : ℕ) : ℤ) ≤ _)
  have hhiZ : (k : ℤ) + 1 ≤ (s : ℤ) ^ 2 + 2 * (s : ℤ) := by
    have hhi : ((k + 1 : ℕ) : ℤ) < (((s + 1) * (s + 1) : ℕ) : ℤ) :=
      Int.ofNat_lt.mpr (Nat.lt_succ_sqrt (k + 1))
    push_cast at hhi; linarith
  rw [abs_le]; constructor <;> linarith

/-- A 0-based mode index `k` lies strictly below the cumulative count `M * (M + 2)` if and only if
its degree `vshModeDegree k` is at most `M`. -/
theorem lt_mul_add_two_iff_vshModeDegree_le {k M : ℕ} :
    k < M * (M + 2) ↔ vshModeDegree k ≤ M := by
  rw [vshModeDegree_def, ← Nat.lt_succ_iff, Nat.sqrt_lt, show (M + 1) * (M + 1) = M * (M + 2) + 1
    by ring]; omega

/-- Complement characterization: `M * (M + 2) ≤ k` if and only if `M < vshModeDegree k`. -/
theorem mul_add_two_le_iff_lt_vshModeDegree {k M : ℕ} :
    M * (M + 2) ≤ k ↔ M < vshModeDegree k := by
  rw [← not_lt, lt_mul_add_two_iff_vshModeDegree_le, not_le]

/-- Monotonicity of `SphericalHarmonic.vshModeDegree` along column indices. -/
theorem vshModeDegree_mono : Monotone vshModeDegree := fun _ _ h ↦
  Nat.sqrt_le_sqrt (Nat.add_le_add_right h 1)
/-- Explicit two-point monotonicity of `SphericalHarmonic.vshModeDegree`. -/
theorem vshModeDegree_le_vshModeDegree {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    vshModeDegree k₁ ≤ vshModeDegree k₂ := vshModeDegree_mono h

/-- At the boundary index `M * (M + 2)` beginning the `(M + 1)`-st degree block, the degree equals
`M + 1`. -/
@[simp, grind =] theorem vshModeDegree_mul_add_two (M : ℕ) :
    vshModeDegree (M * (M + 2)) = M + 1 := by
  rw [vshModeDegree_def, show M * (M + 2) + 1 = (M + 1) * (M + 1) by ring, Nat.sqrt_eq]

/-- At the final index `M * (M + 2) - 1` of the `M`-th degree block (`1 ≤ M`), the degree equals
`M`. -/
theorem vshModeDegree_mul_add_two_sub_one {M : ℕ} (hM : 1 ≤ M) :
    vshModeDegree (M * (M + 2) - 1) = M := by
  apply le_antisymm
  · exact lt_mul_add_two_iff_vshModeDegree_le.mp (Nat.sub_lt (by nlinarith) zero_lt_one)
  · have hprev : (M - 1) * ((M - 1) + 2) ≤ M * (M + 2) - 1 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM
      have hmul : m * (m + 2) + 1 ≤ (m + 1) * (m + 1 + 2) := by nlinarith
      simp only [Nat.add_sub_cancel]; omega
    have hlt := mul_add_two_le_iff_lt_vshModeDegree.mp hprev; omega

/-- Left-inverse identity: `vshModeIndex` recovers `k` from `(vshModeDegree k, vshModeOrder k)`. -/
@[simp, grind =] theorem vshModeIndex_vshModeDegree_vshModeOrder (k : ℕ) :
    vshModeIndex (vshModeDegree k) (vshModeOrder k) = k := by
  rw [vshModeIndex_def, vshModeDegree_def, vshModeOrder_def]
  have h : ((Nat.sqrt (k + 1) : ℤ) * ((Nat.sqrt (k + 1) : ℤ) + 1) - 1 +
      ((k : ℤ) + 1 - ((Nat.sqrt (k + 1) : ℤ) ^ 2 + (Nat.sqrt (k + 1) : ℤ)))) = (k : ℤ) := by ring
  rw [h, Int.toNat_natCast]

private lemma vshModeIndex_coe_of_valid {μ : ℕ} {ν : ℤ} (hμ : 1 ≤ μ) (hν : |ν| ≤ (μ : ℤ)) :
    (vshModeIndex μ ν : ℤ) = (μ : ℤ) * ((μ : ℤ) + 1) - 1 + ν := by
  rw [vshModeIndex_def, Int.toNat_of_nonneg]
  nlinarith [(abs_le.mp hν).1, Int.ofNat_le.mpr hμ]

/-- Degree recovery for `vshModeIndex μ ν` when `1 ≤ μ` and `|ν| ≤ μ`. -/
@[simp, grind =] theorem vshModeDegree_vshModeIndex {μ : ℕ} {ν : ℤ} (hμ : 1 ≤ μ)
    (hν : |ν| ≤ (μ : ℤ)) : vshModeDegree (vshModeIndex μ ν) = μ := by
  rw [vshModeDegree_def]
  have hcoe := vshModeIndex_coe_of_valid hμ hν
  obtain ⟨hν₁, hν₂⟩ := abs_le.mp hν
  have hloZ : ((μ * μ : ℕ) : ℤ) ≤ ((vshModeIndex μ ν + 1 : ℕ) : ℤ) := by push_cast; nlinarith
  have hhiZ : ((vshModeIndex μ ν + 1 : ℕ) : ℤ) < (((μ + 1) * (μ + 1) : ℕ) : ℤ) := by
    push_cast; nlinarith
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (Int.ofNat_lt.mp hhiZ))
  · exact Nat.le_sqrt.mpr (Int.ofNat_le.mp hloZ)

/-- Azimuthal-order recovery for `vshModeIndex μ ν` when `1 ≤ μ` and `|ν| ≤ μ`. -/
@[simp, grind =] theorem vshModeOrder_vshModeIndex {μ : ℕ} {ν : ℤ} (hμ : 1 ≤ μ)
    (hν : |ν| ≤ (μ : ℤ)) : vshModeOrder (vshModeIndex μ ν) = ν := by
  have hdeg := vshModeDegree_vshModeIndex hμ hν
  rw [vshModeDegree_def] at hdeg
  rw [vshModeOrder_def, hdeg, vshModeIndex_coe_of_valid hμ hν]; ring

/-- For `1 ≤ μ ≤ M` and `|ν| ≤ μ`, `vshModeIndex μ ν` lies strictly below `M * (M + 2)`. -/
theorem vshModeIndex_lt_mul_add_two {μ M : ℕ} {ν : ℤ} (hμ : 1 ≤ μ) (hμM : μ ≤ M)
    (hν : |ν| ≤ (μ : ℤ)) : vshModeIndex μ ν < M * (M + 2) := by
  rw [lt_mul_add_two_iff_vshModeDegree_le, vshModeDegree_vshModeIndex hμ hν]; exact hμM

/-- Intra-block column formula matching `B_μ` and `Y_μ`: for `1 ≤ μ` and `j : Fin (2 * μ + 1)`,
the column at offset `(μ - 1) * (μ + 1) + j.1` equals `vshModeIndex μ ((j.1 : ℤ) - (μ : ℤ))`,
corresponding to 1-indexed order `(j + 1) - (μ + 1)` for `j + 1 ∈ {1, …, 2μ + 1}`. -/
theorem vshModeIndex_sub_eq_block_offset {μ : ℕ} (hμ : 1 ≤ μ) (j : Fin (2 * μ + 1)) :
    vshModeIndex μ ((j.1 : ℤ) - (μ : ℤ)) = (μ - 1) * (μ + 1) + j.1 := by
  have hν : |(j.1 : ℤ) - (μ : ℤ)| ≤ (μ : ℤ) := by rw [abs_le]; constructor <;> omega
  apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast]
  rw [vshModeIndex_coe_of_valid hμ hν]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hμ; push_cast; ring

/-- Canonical bijection between the `M * (M + 2)` column indices `Fin (M * (M + 2))` of a degree-`M`
truncated divergence-free vector spherical harmonic expansion and the valid `(μ, ν)` mode pairs
satisfying `1 ≤ μ ≤ M` and `|ν| ≤ μ`. -/
def vshModeEquiv (M : ℕ) :
    Fin (M * (M + 2)) ≃ {p : ℕ × ℤ // 1 ≤ p.1 ∧ p.1 ≤ M ∧ |p.2| ≤ (p.1 : ℤ)} where
  toFun k := ⟨(vshModeDegree k.1, vshModeOrder k.1), one_le_vshModeDegree k.1,
    lt_mul_add_two_iff_vshModeDegree_le.mp k.2, abs_vshModeOrder_le k.1⟩
  invFun p := ⟨vshModeIndex p.1.1 p.1.2, vshModeIndex_lt_mul_add_two p.2.1 p.2.2.1 p.2.2.2⟩
  left_inv k := Fin.ext (vshModeIndex_vshModeDegree_vshModeOrder k.1)
  right_inv p := by
    ext
    · exact vshModeDegree_vshModeIndex p.2.1 p.2.2.2
    · exact vshModeOrder_vshModeIndex p.2.1 p.2.2.2

/-- Definitional characterization of `SphericalHarmonic.vshModeEquiv` on underlying pairs. -/
theorem vshModeEquiv_def (M : ℕ) (k : Fin (M * (M + 2))) :
    (vshModeEquiv M k : ℕ × ℤ) = (vshModeDegree k.1, vshModeOrder k.1) := by rfl
@[simp, grind =] theorem vshModeEquiv_apply_coe (M : ℕ) (k : Fin (M * (M + 2))) :
    (vshModeEquiv M k : ℕ × ℤ) = (vshModeDegree k.1, vshModeOrder k.1) := by rfl
@[simp, grind =] theorem vshModeEquiv_symm_apply_val (M : ℕ)
    (p : {p : ℕ × ℤ // 1 ≤ p.1 ∧ p.1 ≤ M ∧ |p.2| ≤ (p.1 : ℤ)}) :
    ((vshModeEquiv M).symm p : ℕ) = vshModeIndex p.1.1 p.1.2 := by rfl

/-- The subtype of valid divergence-free vector spherical harmonic mode pairs up to degree `M` has
cardinality `M * (M + 2)`. -/
theorem natCard_vshModeSubtype (M : ℕ) :
    Nat.card {p : ℕ × ℤ // 1 ≤ p.1 ∧ p.1 ≤ M ∧ |p.2| ≤ (p.1 : ℤ)} = M * (M + 2) := by
  simpa using Nat.card_congr (vshModeEquiv M).symm

/-- Minimal spherical harmonic truncation degree $\mu_0(n) = \lceil \sqrt{2n + 1} - 1 \rceil$
ensuring at least $2n$ divergence-free vector spherical harmonic columns ($\mu_0(\mu_0 + 2) \ge 2n$)
for $n$ sphere interpolation nodes. -/
noncomputable def minTruncationDegree (n : ℕ) : ℕ := Nat.ceil (Real.sqrt (2 * (n : ℝ) + 1) - 1)
/-- Definitional formula for `SphericalHarmonic.minTruncationDegree`. -/
theorem minTruncationDegree_def (n : ℕ) :
    minTruncationDegree n = Nat.ceil (Real.sqrt (2 * (n : ℝ) + 1) - 1) := by rfl
@[simp, grind =] theorem minTruncationDegree_zero : minTruncationDegree 0 = 0 := by
  simp [minTruncationDegree]

/-- For every node count `n : ℕ`, the cumulative column count at `minTruncationDegree n` is at
least `2 * n`. -/
theorem two_mul_le_minTruncationDegree_mul_add_two (n : ℕ) :
    2 * n ≤ minTruncationDegree n * (minTruncationDegree n + 2) := by
  set μ₀ := minTruncationDegree n
  have hceil : Real.sqrt (2 * (n : ℝ) + 1) - 1 ≤ (μ₀ : ℝ) := Nat.le_ceil _
  have hle : Real.sqrt (2 * (n : ℝ) + 1) ≤ (μ₀ : ℝ) + 1 := by linarith
  have hsq : 2 * (n : ℝ) + 1 ≤ ((μ₀ : ℝ) + 1) ^ 2 := by
    calc 2 * (n : ℝ) + 1 = Real.sqrt (2 * (n : ℝ) + 1) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ ((μ₀ : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  have hreal : (2 * n : ℝ) ≤ (μ₀ * (μ₀ + 2) : ℝ) := by linarith
  exact_mod_cast hreal

/-- For `1 ≤ n`, `minTruncationDegree n` is at least `1`. -/
theorem one_le_minTruncationDegree {n : ℕ} (hn : 1 ≤ n) : 1 ≤ minTruncationDegree n := by
  rw [minTruncationDegree_def, Nat.one_le_iff_ne_zero, ne_eq, Nat.ceil_eq_zero, not_le, sub_pos]
  have hnR : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ < Real.sqrt (2 * (n : ℝ) + 1) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)

/-- Minimality of `minTruncationDegree n`: for `1 ≤ n`, truncating at degree
`minTruncationDegree n - 1` yields strictly fewer than `2 * n` columns. -/
theorem minTruncationDegree_sub_one_mul_add_one_lt_two_mul {n : ℕ} (hn : 1 ≤ n) :
    (minTruncationDegree n - 1) * (minTruncationDegree n + 1) < 2 * n := by
  have hμ₁ : 1 ≤ minTruncationDegree n := one_le_minTruncationDegree hn
  set μ₀ := minTruncationDegree n
  have hlt : ((μ₀ - 1 : ℕ) : ℝ) < Real.sqrt (2 * (n : ℝ) + 1) - 1 :=
    Nat.lt_ceil.mp (Nat.sub_lt hμ₁ zero_lt_one)
  have hμR : (μ₀ : ℝ) < Real.sqrt (2 * (n : ℝ) + 1) := by
    rw [Nat.cast_sub hμ₁, Nat.cast_one] at hlt; linarith
  have hsq : (μ₀ : ℝ) ^ 2 < 2 * (n : ℝ) + 1 := by
    calc (μ₀ : ℝ) ^ 2 < Real.sqrt (2 * (n : ℝ) + 1) ^ 2 :=
          pow_lt_pow_left₀ hμR (Nat.cast_nonneg μ₀) (by decide)
      _ = 2 * (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hnat : μ₀ * μ₀ < 2 * n + 1 := by
    have hcast : ((μ₀ * μ₀ : ℕ) : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hcast
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hμ₁
  rw [hm] at hnat ⊢; simp only [Nat.add_sub_cancel]; nlinarith

/-- Exact square-block characterization: whenever `2 * n = μ₀ * (μ₀ + 2)`,
`minTruncationDegree n = μ₀`. -/
theorem minTruncationDegree_of_two_mul_eq {n μ₀ : ℕ} (h : 2 * n = μ₀ * (μ₀ + 2)) :
    minTruncationDegree n = μ₀ := by
  rw [minTruncationDegree_def]
  have hR : 2 * (n : ℝ) + 1 = ((μ₀ : ℝ) + 1) ^ 2 := by
    have hcast : (2 : ℝ) * (n : ℝ) = (μ₀ : ℝ) * ((μ₀ : ℝ) + 2) := by exact_mod_cast h
    linarith
  rw [hR, Real.sqrt_sq (by positivity), add_sub_cancel_right, Nat.ceil_natCast]

/-- Benchmark `T42` evaluation: for `n = 924` scattered sphere nodes (`2 * 924 = 42 * 44`), the
minimal truncation degree is `42`. -/
theorem minTruncationDegree_t42 : minTruncationDegree 924 = 42 :=
  minTruncationDegree_of_two_mul_eq (by norm_num)

end SphericalHarmonic

/-! ### 3. Diagonal power matrices $E, E_1, E_2$ and cancellation matrix $\widetilde{E}$ -/

namespace Matrix

noncomputable section RbfQrDiagonalPowers

/-- Full `M × M` diagonal shape-parameter power matrix `E` with `(k, k)` entry
$\varepsilon^{2 \mu(k)}$, where $\mu(k)$ is `SphericalHarmonic.vshModeDegree k.1`. -/
def rbfQrDiagE (M : ℕ) (ε : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  diagonal fun k ↦ ε ^ (2 * SphericalHarmonic.vshModeDegree k.1)
/-- Definitional formula for `Matrix.rbfQrDiagE`. -/
theorem rbfQrDiagE_def (M : ℕ) (ε : ℝ) :
    rbfQrDiagE M ε = diagonal fun k ↦ ε ^ (2 * SphericalHarmonic.vshModeDegree k.1) := by rfl
@[simp, grind =] theorem rbfQrDiagE_apply_diag (M : ℕ) (ε : ℝ) (k : Fin M) :
    rbfQrDiagE M ε k k = ε ^ (2 * SphericalHarmonic.vshModeDegree k.1) := by simp [rbfQrDiagE]

/-- Entrywise formula for `Matrix.rbfQrDiagE`. -/
theorem rbfQrDiagE_apply (M : ℕ) (ε : ℝ) (i j : Fin M) :
    rbfQrDiagE M ε i j =
      if i = j then ε ^ (2 * SphericalHarmonic.vshModeDegree i.1) else 0 := by
  simp [rbfQrDiagE, diagonal_apply]

/-- Leading `N₁ × N₁` diagonal block `E₁` of `rbfQrDiagE` on the first `N₁` columns (`N₁ = 2n`). -/
def rbfQrDiagE1 (N₁ : ℕ) (ε : ℝ) : Matrix (Fin N₁) (Fin N₁) ℝ :=
  diagonal fun i ↦ ε ^ (2 * SphericalHarmonic.vshModeDegree i.1)
/-- Definitional formula for `Matrix.rbfQrDiagE1`. -/
theorem rbfQrDiagE1_def (N₁ : ℕ) (ε : ℝ) :
    rbfQrDiagE1 N₁ ε = diagonal fun i ↦ ε ^ (2 * SphericalHarmonic.vshModeDegree i.1) := by rfl
/-- `rbfQrDiagE1 N₁ ε` coincides with the `N₁ × N₁` matrix `rbfQrDiagE N₁ ε`. -/
theorem rbfQrDiagE1_eq_rbfQrDiagE (N₁ : ℕ) (ε : ℝ) : rbfQrDiagE1 N₁ ε = rbfQrDiagE N₁ ε := by rfl
@[simp, grind =] theorem rbfQrDiagE1_apply_diag (N₁ : ℕ) (ε : ℝ) (i : Fin N₁) :
    rbfQrDiagE1 N₁ ε i i = ε ^ (2 * SphericalHarmonic.vshModeDegree i.1) := by simp [rbfQrDiagE1]

/-- Trailing `N₂ × N₂` diagonal block `E₂` of `rbfQrDiagE (N₁ + N₂) ε` on columns `N₁ + j`. -/
def rbfQrDiagE2 (N₁ N₂ : ℕ) (ε : ℝ) : Matrix (Fin N₂) (Fin N₂) ℝ :=
  diagonal fun j ↦ ε ^ (2 * SphericalHarmonic.vshModeDegree (N₁ + j.1))
/-- Definitional formula for `Matrix.rbfQrDiagE2`. -/
theorem rbfQrDiagE2_def (N₁ N₂ : ℕ) (ε : ℝ) :
    rbfQrDiagE2 N₁ N₂ ε =
      diagonal fun j ↦ ε ^ (2 * SphericalHarmonic.vshModeDegree (N₁ + j.1)) := by rfl
@[simp, grind =] theorem rbfQrDiagE2_apply_diag (N₁ N₂ : ℕ) (ε : ℝ) (j : Fin N₂) :
    rbfQrDiagE2 N₁ N₂ ε j j = ε ^ (2 * SphericalHarmonic.vshModeDegree (N₁ + j.1)) := by
  simp [rbfQrDiagE2]

/-- Block-diagonal decomposition `E = diag(E₁, E₂)` of `rbfQrDiagE (N₁ + N₂) ε` along
`finSumFinEquiv : Fin N₁ ⊕ Fin N₂ ≃ Fin (N₁ + N₂)`. -/
theorem rbfQrDiagE_submatrix_finSumFinEquiv (N₁ N₂ : ℕ) (ε : ℝ) :
    (rbfQrDiagE (N₁ + N₂) ε).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (rbfQrDiagE1 N₁ ε) 0 0 (rbfQrDiagE2 N₁ N₂ ε) := by
  ext (i | j) (i' | j')
  · by_cases h : i = i' <;> simp [rbfQrDiagE, rbfQrDiagE1, h]
  · rw [submatrix_apply, rbfQrDiagE_def,
      diagonal_apply_ne _ (finSumFinEquiv.injective.ne Sum.inl_ne_inr)]; rfl
  · rw [submatrix_apply, rbfQrDiagE_def,
      diagonal_apply_ne _ (finSumFinEquiv.injective.ne Sum.inr_ne_inl)]; rfl
  · by_cases h : j = j' <;> simp [rbfQrDiagE, rbfQrDiagE2, h]

/-- Analytical division-free exponent-difference matrix
$\widetilde{E} \in M_{N_1 \times N_2}(\mathbb{R})$ with `(i, j)` entry
$\varepsilon^{2(\mu(N_1 + j) - \mu(i))}$. -/
def rbfQrEtilde (N₁ N₂ : ℕ) (ε : ℝ) : Matrix (Fin N₁) (Fin N₂) ℝ :=
  Matrix.of fun i j ↦
    ε ^ (2 * (SphericalHarmonic.vshModeDegree (N₁ + j.1) - SphericalHarmonic.vshModeDegree i.1))
/-- Definitional formula for `Matrix.rbfQrEtilde`. -/
theorem rbfQrEtilde_def (N₁ N₂ : ℕ) (ε : ℝ) :
    rbfQrEtilde N₁ N₂ ε = Matrix.of fun i j ↦
      ε ^ (2 * (SphericalHarmonic.vshModeDegree (N₁ + j.1) -
        SphericalHarmonic.vshModeDegree i.1)) := by rfl
@[simp, grind =] theorem rbfQrEtilde_apply (N₁ N₂ : ℕ) (ε : ℝ) (i : Fin N₁) (j : Fin N₂) :
    rbfQrEtilde N₁ N₂ ε i j =
      ε ^ (2 * (SphericalHarmonic.vshModeDegree (N₁ + j.1) -
        SphericalHarmonic.vshModeDegree i.1)) := by rfl

/-- Across any horizontal split `N₁ + N₂`, every left-block index `i : Fin N₁` and right-block
index `j : Fin N₂` satisfy `vshModeDegree i.1 ≤ vshModeDegree (N₁ + j.1)`, ensuring that the
natural-number subtraction in `rbfQrEtilde` is never truncated. -/
theorem vshModeDegree_le_of_fin_split {N₁ N₂ : ℕ} (i : Fin N₁) (j : Fin N₂) :
    SphericalHarmonic.vshModeDegree i.1 ≤ SphericalHarmonic.vshModeDegree (N₁ + j.1) :=
  SphericalHarmonic.vshModeDegree_mono (by omega)

/-- For every nonzero shape parameter `ε ≠ 0`, `rbfQrDiagE1 N₁ ε` has unit determinant. -/
theorem isUnit_det_rbfQrDiagE1 {N₁ : ℕ} {ε : ℝ} (hε : ε ≠ 0) :
    IsUnit (rbfQrDiagE1 N₁ ε).det :=
  isUnit_det_diagonal_of_ne_zero fun _ ↦ pow_ne_zero _ hε

/-- Entrywise diagonal inverse of `rbfQrDiagE1 N₁ ε` when `ε ≠ 0`. -/
theorem inv_rbfQrDiagE1 {N₁ : ℕ} {ε : ℝ} (hε : ε ≠ 0) :
    (rbfQrDiagE1 N₁ ε)⁻¹ =
      diagonal fun i : Fin N₁ ↦ (ε ^ (2 * SphericalHarmonic.vshModeDegree i.1))⁻¹ :=
  inv_diagonal_eq_of_ne_zero fun _ ↦ pow_ne_zero _ hε

/-- **Analytical cancellation of negative powers of $\varepsilon$**: for every `ε ≠ 0`,
`(rbfQrDiagE1 N₁ ε)⁻¹ * (Matrix.of 1 : Matrix (Fin N₁) (Fin N₂) ℝ) * rbfQrDiagE2 N₁ N₂ ε` equals
the division-free matrix `rbfQrEtilde N₁ N₂ ε`. -/
theorem inv_rbfQrDiagE1_mul_of_one_mul_rbfQrDiagE2 {N₁ N₂ : ℕ} {ε : ℝ} (hε : ε ≠ 0) :
    (rbfQrDiagE1 N₁ ε)⁻¹ * (Matrix.of 1 : Matrix (Fin N₁) (Fin N₂) ℝ) * rbfQrDiagE2 N₁ N₂ ε =
      rbfQrEtilde N₁ N₂ ε := by
  ext i j
  rw [rbfQrDiagE1_def, rbfQrDiagE2_def,
    inv_diagonal_mul_of_one_mul_diagonal_apply (fun _ ↦ pow_ne_zero _ hε), rbfQrEtilde_apply]
  have hle := vshModeDegree_le_of_fin_split i j
  have hadd : 2 * SphericalHarmonic.vshModeDegree (N₁ + j.1) =
      2 * SphericalHarmonic.vshModeDegree i.1 +
        2 * (SphericalHarmonic.vshModeDegree (N₁ + j.1) - SphericalHarmonic.vshModeDegree i.1) := by
    omega
  rw [hadd, pow_add, inv_mul_cancel_left₀ (pow_ne_zero _ hε)]

/-- **Exact Hadamard cancellation identity**: for every `ε ≠ 0` and every
`W : Matrix (Fin N₁) (Fin N₂) ℝ`,
`(rbfQrDiagE1 N₁ ε)⁻¹ * W * rbfQrDiagE2 N₁ N₂ ε = W ⊙ rbfQrEtilde N₁ N₂ ε`. -/
theorem inv_rbfQrDiagE1_mul_mul_rbfQrDiagE2 {N₁ N₂ : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    (W : Matrix (Fin N₁) (Fin N₂) ℝ) :
    (rbfQrDiagE1 N₁ ε)⁻¹ * W * rbfQrDiagE2 N₁ N₂ ε = W ⊙ rbfQrEtilde N₁ N₂ ε := by
  rw [rbfQrDiagE1_def, rbfQrDiagE2_def,
    inv_diagonal_mul_mul_diagonal_eq_hadamard (fun _ ↦ pow_ne_zero _ hε),
    ← rbfQrDiagE1_def, ← rbfQrDiagE2_def, inv_rbfQrDiagE1_mul_of_one_mul_rbfQrDiagE2 hε]

/-- Block-entry evaluation of `rbfQrEtilde`: if row `i` belongs to degree `r` and column `N₁ + j`
belongs to degree `s`, then `rbfQrEtilde N₁ N₂ ε i j = ε ^ (2 * (s - r))`. -/
theorem rbfQrEtilde_apply_of_vshModeDegree_eq {N₁ N₂ r s : ℕ} {i : Fin N₁} {j : Fin N₂}
    (hr : SphericalHarmonic.vshModeDegree i.1 = r)
    (hs : SphericalHarmonic.vshModeDegree (N₁ + j.1) = s) (ε : ℝ) :
    rbfQrEtilde N₁ N₂ ε i j = ε ^ (2 * (s - r)) := by
  rw [rbfQrEtilde_apply, hr, hs]

/-- In the square-block degree case `N₁ = μ₀ * (μ₀ + 2)`, every entry of `rbfQrEtilde` carries an
even exponent of `ε` at least `2`. -/
theorem two_le_rbfQrEtilde_exponent {μ₀ N₂ : ℕ} (i : Fin (μ₀ * (μ₀ + 2))) (j : Fin N₂) :
    2 ≤ 2 * (SphericalHarmonic.vshModeDegree (μ₀ * (μ₀ + 2) + j.1) -
      SphericalHarmonic.vshModeDegree i.1) := by
  have hi := SphericalHarmonic.lt_mul_add_two_iff_vshModeDegree_le.mp i.2
  have hj := SphericalHarmonic.mul_add_two_le_iff_lt_vshModeDegree.mp
    (Nat.le_add_right (μ₀ * (μ₀ + 2)) j.1)
  omega

/-- Top-left block entry (`r = 1, s = μ₀ + 1`) of `rbfQrEtilde (μ₀ * (μ₀ + 2)) N₂ ε`, equal to
`ε ^ (2 * μ₀)` whenever `1 ≤ μ₀` and `1 ≤ N₂`. -/
theorem rbfQrEtilde_top_left_apply {μ₀ N₂ : ℕ} (hμ₀ : 1 ≤ μ₀) (hN₂ : 1 ≤ N₂) (ε : ℝ) :
    rbfQrEtilde (μ₀ * (μ₀ + 2)) N₂ ε ⟨0, by nlinarith⟩ ⟨0, hN₂⟩ = ε ^ (2 * μ₀) := by
  rw [rbfQrEtilde_apply]; simp [SphericalHarmonic.vshModeDegree_mul_add_two]

/-- Bottom-left block entry (`r = μ₀, s = μ₀ + 1`) of `rbfQrEtilde (μ₀ * (μ₀ + 2)) N₂ ε`, equal to
`ε ^ 2` whenever `1 ≤ μ₀` and `1 ≤ N₂`, showing that the $\mathcal{O}(\varepsilon^2)$ bound is
attained. -/
theorem rbfQrEtilde_bottom_left_apply {μ₀ N₂ : ℕ} (hμ₀ : 1 ≤ μ₀) (hN₂ : 1 ≤ N₂) (ε : ℝ) :
    rbfQrEtilde (μ₀ * (μ₀ + 2)) N₂ ε
      ⟨μ₀ * (μ₀ + 2) - 1, Nat.sub_lt (by nlinarith) zero_lt_one⟩ ⟨0, hN₂⟩ = ε ^ 2 := by
  simp [rbfQrEtilde_apply, SphericalHarmonic.vshModeDegree_mul_add_two_sub_one hμ₀,
    SphericalHarmonic.vshModeDegree_mul_add_two]

/-- When `N₁ = μ₀ * (μ₀ + 2)`, `rbfQrEtilde` vanishes identically at `ε = 0`. -/
@[simp, grind =] theorem rbfQrEtilde_zero (μ₀ N₂ : ℕ) :
    rbfQrEtilde (μ₀ * (μ₀ + 2)) N₂ 0 = 0 := by
  ext i j; rw [rbfQrEtilde_apply, Matrix.zero_apply, zero_pow]
  have h2 := two_le_rbfQrEtilde_exponent i j; omega

/-- Uniform $\mathcal{O}(\varepsilon^2)$ bound: when `|ε| ≤ 1` and `N₁ = μ₀ * (μ₀ + 2)`, every entry
satisfies `|rbfQrEtilde (μ₀ * (μ₀ + 2)) N₂ ε i j| ≤ ε ^ 2`. -/
theorem abs_rbfQrEtilde_le_sq {μ₀ N₂ : ℕ} {ε : ℝ} (hε : |ε| ≤ 1)
    (i : Fin (μ₀ * (μ₀ + 2))) (j : Fin N₂) :
    |rbfQrEtilde (μ₀ * (μ₀ + 2)) N₂ ε i j| ≤ ε ^ 2 := by
  rw [rbfQrEtilde_apply, abs_pow, ← sq_abs]
  exact pow_le_pow_of_le_one (abs_nonneg ε) hε (two_le_rbfQrEtilde_exponent i j)

/-- For arbitrary split sizes `N₁ N₂ : ℕ`, every entry of `rbfQrEtilde N₁ N₂ ε` is bounded in
magnitude by `1` whenever `|ε| ≤ 1`. -/
theorem abs_rbfQrEtilde_le_one {N₁ N₂ : ℕ} {ε : ℝ} (hε : |ε| ≤ 1) (i : Fin N₁) (j : Fin N₂) :
    |rbfQrEtilde N₁ N₂ ε i j| ≤ 1 := by
  rw [rbfQrEtilde_apply, abs_pow]; exact pow_le_one₀ (abs_nonneg ε) hε

/-- General-`n` split-degree theorem: when `(μ₀ - 1) * (μ₀ + 1) < N₁ < μ₀ * (μ₀ + 2)` and
`1 ≤ N₂`, `rbfQrEtilde N₁ N₂ ε` contains constant `ε ^ 0 = 1` entries for every `ε : ℝ`. -/
theorem exists_rbfQrEtilde_eq_one_of_split_degree {μ₀ N₁ N₂ : ℕ}
    (hlo : (μ₀ - 1) * (μ₀ + 1) < N₁) (hhi : N₁ < μ₀ * (μ₀ + 2)) (hN₂ : 1 ≤ N₂) :
    ∃ (i : Fin N₁) (j : Fin N₂), ∀ ε : ℝ, rbfQrEtilde N₁ N₂ ε i j = 1 := by
  have hμ₀ : 1 ≤ μ₀ := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hhi
  have hN₁ : 1 ≤ N₁ := by omega
  have hdeg : ∀ k : ℕ, (μ₀ - 1) * (μ₀ + 1) ≤ k → k < μ₀ * (μ₀ + 2) →
      SphericalHarmonic.vshModeDegree k = μ₀ := fun k hk₁ hk₂ ↦ by
    have h1 := SphericalHarmonic.lt_mul_add_two_iff_vshModeDegree_le.mp hk₂
    have h2 := (SphericalHarmonic.mul_add_two_le_iff_lt_vshModeDegree (k := k) (M := μ₀ - 1)).mp
      (by rwa [show (μ₀ - 1) + 2 = μ₀ + 1 by omega])
    omega
  refine ⟨⟨N₁ - 1, Nat.sub_lt hN₁ zero_lt_one⟩, ⟨0, hN₂⟩, fun ε ↦ ?_⟩
  rw [rbfQrEtilde_apply]; simp [hdeg (N₁ - 1) (by omega) (by omega), hdeg N₁ (by omega) hhi]

/-- Specialization of the split-degree `ε ^ 0 = 1` phenomenon to arbitrary node counts `1 ≤ n` with
`2 * n < minTruncationDegree n * (minTruncationDegree n + 2)` and `1 ≤ N₂`. -/
theorem exists_rbfQrEtilde_eq_one_of_two_mul_lt_minTruncationDegree {n N₂ : ℕ} (hn : 1 ≤ n)
    (hlt : 2 * n < SphericalHarmonic.minTruncationDegree n *
      (SphericalHarmonic.minTruncationDegree n + 2)) (hN₂ : 1 ≤ N₂) :
    ∃ (i : Fin (2 * n)) (j : Fin N₂), ∀ ε : ℝ, rbfQrEtilde (2 * n) N₂ ε i j = 1 :=
  exists_rbfQrEtilde_eq_one_of_split_degree
    (SphericalHarmonic.minTruncationDegree_sub_one_mul_add_one_lt_two_mul hn) hlt hN₂
end RbfQrDiagonalPowers

/-! ### 4. Block QR factorization, basis span equivalence, and $\varepsilon$-independent QR -/

section HorizontalBlockPartition

/-- Leading square `N₁ × N₁` submatrix `B₁` of `B : Matrix (Fin N₁) (Fin (N₁ + N₂)) R`. -/
def leftSquareBlock {N₁ N₂ : ℕ} {R : Type*} (B : Matrix (Fin N₁) (Fin (N₁ + N₂)) R) :
    Matrix (Fin N₁) (Fin N₁) R := Matrix.of fun i j ↦ B i (Fin.castAdd N₂ j)
/-- Definitional formula for `Matrix.leftSquareBlock`. -/
theorem leftSquareBlock_def {N₁ N₂ : ℕ} {R : Type*} (B : Matrix (Fin N₁) (Fin (N₁ + N₂)) R) :
    leftSquareBlock B = Matrix.of fun i j ↦ B i (Fin.castAdd N₂ j) := by rfl
@[simp, grind =] theorem leftSquareBlock_apply {N₁ N₂ : ℕ} {R : Type*}
    (B : Matrix (Fin N₁) (Fin (N₁ + N₂)) R) (i j : Fin N₁) :
    leftSquareBlock B i j = B i (Fin.castAdd N₂ j) := by rfl

/-- Trailing rectangular `N₁ × N₂` submatrix `B₂` of `B : Matrix (Fin N₁) (Fin (N₁ + N₂)) R`. -/
def rightRectBlock {N₁ N₂ : ℕ} {R : Type*} (B : Matrix (Fin N₁) (Fin (N₁ + N₂)) R) :
    Matrix (Fin N₁) (Fin N₂) R := Matrix.of fun i j ↦ B i (Fin.natAdd N₁ j)
/-- Definitional formula for `Matrix.rightRectBlock`. -/
theorem rightRectBlock_def {N₁ N₂ : ℕ} {R : Type*} (B : Matrix (Fin N₁) (Fin (N₁ + N₂)) R) :
    rightRectBlock B = Matrix.of fun i j ↦ B i (Fin.natAdd N₁ j) := by rfl
@[simp, grind =] theorem rightRectBlock_apply {N₁ N₂ : ℕ} {R : Type*}
    (B : Matrix (Fin N₁) (Fin (N₁ + N₂)) R) (i : Fin N₁) (j : Fin N₂) :
    rightRectBlock B i j = B i (Fin.natAdd N₁ j) := by rfl

/-- Two `N₁ × (N₁ + N₂)` matrices are equal whenever both their left square and right rectangular
blocks coincide. -/
theorem ext_of_leftSquareBlock_eq_of_rightRectBlock_eq {N₁ N₂ : ℕ} {R : Type*}
    {B₁ B₂ : Matrix (Fin N₁) (Fin (N₁ + N₂)) R}
    (hL : leftSquareBlock B₁ = leftSquareBlock B₂)
    (hR : rightRectBlock B₁ = rightRectBlock B₂) : B₁ = B₂ := by
  ext i k; obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective k
  · simpa using congrFun (congrFun hL i) j
  · simpa using congrFun (congrFun hR i) j

@[simp, grind =] theorem leftSquareBlock_mul {N₁ N₂ : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin N₁) (Fin N₁) R) (B : Matrix (Fin N₁) (Fin (N₁ + N₂)) R) :
    leftSquareBlock (M * B) = M * leftSquareBlock B := by
  ext i j; simp [leftSquareBlock, Matrix.mul_apply]
@[simp, grind =] theorem rightRectBlock_mul {N₁ N₂ : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin N₁) (Fin N₁) R) (B : Matrix (Fin N₁) (Fin (N₁ + N₂)) R) :
    rightRectBlock (M * B) = M * rightRectBlock B := by
  ext i j; simp [rightRectBlock, Matrix.mul_apply]
@[simp, grind =] theorem leftSquareBlock_mul_diagonal {N₁ N₂ : ℕ} {R : Type*} [Semiring R]
    (B : Matrix (Fin N₁) (Fin (N₁ + N₂)) R) (d : Fin (N₁ + N₂) → R) :
    leftSquareBlock (B * diagonal d) =
      leftSquareBlock B * diagonal fun i ↦ d (Fin.castAdd N₂ i) := by
  ext i j; simp [leftSquareBlock]
@[simp, grind =] theorem rightRectBlock_mul_diagonal {N₁ N₂ : ℕ} {R : Type*} [Semiring R]
    (B : Matrix (Fin N₁) (Fin (N₁ + N₂)) R) (d : Fin (N₁ + N₂) → R) :
    rightRectBlock (B * diagonal d) =
      rightRectBlock B * diagonal fun j ↦ d (Fin.natAdd N₁ j) := by
  ext i j; simp [rightRectBlock]

/-- Multiplication of a horizontally partitioned matrix `B : Matrix (Fin N₁) (Fin (N₁ + N₂)) R` by
`Y : Matrix (Fin (N₁ + N₂)) κ R` splits as the sum of its left-block and right-block products. -/
theorem mul_eq_leftSquareBlock_mul_add_rightRectBlock_mul {N₁ N₂ : ℕ} {κ R : Type*} [Semiring R]
    (B : Matrix (Fin N₁) (Fin (N₁ + N₂)) R) (Y : Matrix (Fin (N₁ + N₂)) κ R) :
    B * Y = leftSquareBlock B * (Matrix.of fun i a ↦ Y (Fin.castAdd N₂ i) a) +
      rightRectBlock B * (Matrix.of fun j a ↦ Y (Fin.natAdd N₁ j) a) := by
  ext i a
  simp only [Matrix.mul_apply, Matrix.add_apply, leftSquareBlock_apply, rightRectBlock_apply,
    of_apply]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]; rfl
end HorizontalBlockPartition

noncomputable section BlockQrAndBasis

/-- Division-free transformed Vector RBF-QR basis coefficient matrix
$\widetilde{B}_{\mathrm{div}}(\varepsilon) =
[I_{N_1} \mid ((B_1^{-1} B_2) \odot \widetilde{E}(\varepsilon))]$ of size
$N_1 \times (N_1 + N_2)$. -/
def rbfQrBtilde {N₁ N₂ : ℕ} (B : Matrix (Fin N₁) (Fin (N₁ + N₂)) ℝ) (ε : ℝ) :
    Matrix (Fin N₁) (Fin (N₁ + N₂)) ℝ :=
  Matrix.of fun i ↦
    Fin.addCases ((1 : Matrix (Fin N₁) (Fin N₁) ℝ) i)
      ((((leftSquareBlock B)⁻¹ * rightRectBlock B) ⊙ rbfQrEtilde N₁ N₂ ε) i)
/-- Definitional formula for `Matrix.rbfQrBtilde`. -/
theorem rbfQrBtilde_def {N₁ N₂ : ℕ} (B : Matrix (Fin N₁) (Fin (N₁ + N₂)) ℝ) (ε : ℝ) :
    rbfQrBtilde B ε = Matrix.of fun i ↦
      Fin.addCases ((1 : Matrix (Fin N₁) (Fin N₁) ℝ) i)
        ((((leftSquareBlock B)⁻¹ * rightRectBlock B) ⊙ rbfQrEtilde N₁ N₂ ε) i) := by rfl
@[simp, grind =] theorem rbfQrBtilde_apply_castAdd {N₁ N₂ : ℕ}
    (B : Matrix (Fin N₁) (Fin (N₁ + N₂)) ℝ) (ε : ℝ) (i j : Fin N₁) :
    rbfQrBtilde B ε i (Fin.castAdd N₂ j) = (1 : Matrix (Fin N₁) (Fin N₁) ℝ) i j := by
  simp [rbfQrBtilde]
@[simp, grind =] theorem rbfQrBtilde_apply_natAdd {N₁ N₂ : ℕ}
    (B : Matrix (Fin N₁) (Fin (N₁ + N₂)) ℝ) (ε : ℝ) (i : Fin N₁) (j : Fin N₂) :
    rbfQrBtilde B ε i (Fin.natAdd N₁ j) =
      (((leftSquareBlock B)⁻¹ * rightRectBlock B) ⊙ rbfQrEtilde N₁ N₂ ε) i j := by
  simp [rbfQrBtilde]
@[simp, grind =] theorem leftSquareBlock_rbfQrBtilde {N₁ N₂ : ℕ}
    (B : Matrix (Fin N₁) (Fin (N₁ + N₂)) ℝ) (ε : ℝ) :
    leftSquareBlock (rbfQrBtilde B ε) = 1 := by ext i j; simp [rbfQrBtilde, leftSquareBlock]
@[simp, grind =] theorem rightRectBlock_rbfQrBtilde {N₁ N₂ : ℕ}
    (B : Matrix (Fin N₁) (Fin (N₁ + N₂)) ℝ) (ε : ℝ) :
    rightRectBlock (rbfQrBtilde B ε) =
      ((leftSquareBlock B)⁻¹ * rightRectBlock B) ⊙ rbfQrEtilde N₁ N₂ ε := by
  ext i j; simp [rbfQrBtilde, rightRectBlock]

/-- Flat-limit specialization at `ε = 0` in the square-degree case `N₁ = μ₀ * (μ₀ + 2)`: the right
rectangular perturbation block of `rbfQrBtilde B 0` vanishes identically. -/
@[grind =] theorem rightRectBlock_rbfQrBtilde_zero {μ₀ N₂ : ℕ}
    (B : Matrix (Fin (μ₀ * (μ₀ + 2))) (Fin (μ₀ * (μ₀ + 2) + N₂)) ℝ) :
    rightRectBlock (rbfQrBtilde B 0) = 0 := by simp

/-- At `ε = 0` in the square-degree case `N₁ = μ₀ * (μ₀ + 2)`, `rbfQrBtilde B 0 * Y` restricts `Y`
identically to the pure divergence-free vector spherical harmonics of degree `≤ μ₀`. -/
@[simp, grind =] theorem rbfQrBtilde_zero_mul_apply {μ₀ N₂ : ℕ} {κ : Type*}
    (B : Matrix (Fin (μ₀ * (μ₀ + 2))) (Fin (μ₀ * (μ₀ + 2) + N₂)) ℝ)
    (Y : Matrix (Fin (μ₀ * (μ₀ + 2) + N₂)) κ ℝ) (i : Fin (μ₀ * (μ₀ + 2))) (a : κ) :
    (rbfQrBtilde B 0 * Y) i a = Y (Fin.castAdd N₂ i) a := by
  rw [mul_eq_leftSquareBlock_mul_add_rightRectBlock_mul]; simp

/-- **QR-choice invariance**: for any factorization `leftSquareBlock B = Q * R₁` and
`rightRectBlock B = Q * R₂` with `IsUnit (leftSquareBlock B).det` and `IsUnit R₁.det`,
`R₁⁻¹ * R₂` equals `(leftSquareBlock B)⁻¹ * rightRectBlock B` independently of `(Q, R)`. -/
theorem inv_mul_eq_inv_leftSquareBlock_mul_rightRectBlock {N₁ N₂ : ℕ}
    {B : Matrix (Fin N₁) (Fin (N₁ + N₂)) ℝ} (hB : IsUnit (leftSquareBlock B).det)
    {Q R₁ : Matrix (Fin N₁) (Fin N₁) ℝ} {R₂ : Matrix (Fin N₁) (Fin N₂) ℝ}
    (hR₁ : IsUnit R₁.det) (hL : leftSquareBlock B = Q * R₁) (hR : rightRectBlock B = Q * R₂) :
    R₁⁻¹ * R₂ = (leftSquareBlock B)⁻¹ * rightRectBlock B := by
  have hQR₂ : Q * R₂ = (Q * R₁) * (R₁⁻¹ * R₂) := by
    calc Q * R₂ = Q * ((R₁ * R₁⁻¹) * R₂) := by rw [mul_nonsing_inv _ hR₁, Matrix.one_mul]
      _ = (Q * R₁) * (R₁⁻¹ * R₂) := by simp only [Matrix.mul_assoc]
  rw [hR, hQR₂, ← hL, ← Matrix.mul_assoc, nonsing_inv_mul _ hB, Matrix.one_mul]

/-- **Block QR existence and invariance**: every `B : Matrix (Fin N₁) (Fin (N₁ + N₂)) ℝ` whose
leading square block `leftSquareBlock B` has unit determinant admits an orthogonal matrix
`Q ∈ unitaryGroup (Fin N₁) ℝ`, an invertible upper-triangular matrix `R₁` with strictly positive
diagonal entries, and a rectangular block `R₂` such that `leftSquareBlock B = Q * R₁`,
`rightRectBlock B = Q * R₂`, and `R₁⁻¹ * R₂ = (leftSquareBlock B)⁻¹ * rightRectBlock B`. -/
theorem exists_block_qr_factorization {N₁ N₂ : ℕ}
    {B : Matrix (Fin N₁) (Fin (N₁ + N₂)) ℝ} (hB : IsUnit (leftSquareBlock B).det) :
    ∃ Q ∈ unitaryGroup (Fin N₁) ℝ,
      ∃ (R₁ : Matrix (Fin N₁) (Fin N₁) ℝ) (R₂ : Matrix (Fin N₁) (Fin N₂) ℝ),
        R₁.IsUpperTriangular ∧ (∀ i : Fin N₁, 0 < R₁ i i) ∧ IsUnit R₁.det ∧
          leftSquareBlock B = Q * R₁ ∧ rightRectBlock B = Q * R₂ ∧
          R₁⁻¹ * R₂ = (leftSquareBlock B)⁻¹ * rightRectBlock B := by
  obtain ⟨Q, hQ, R, hR_trap, hR_diag, hB_qr⟩ := exists_qr_factorization B
  let R₁ := leftSquareBlock R; let R₂ := rightRectBlock R
  have hL : leftSquareBlock B = Q * R₁ := by rw [hB_qr, leftSquareBlock_mul]
  have hR : rightRectBlock B = Q * R₂ := by rw [hB_qr, rightRectBlock_mul]
  have hR₁_tri : R₁.IsUpperTriangular := fun i j hji ↦
    isUpperTrapezoidal_iff.mp hR_trap i (Fin.castAdd N₂ j) hji
  have hR₁_det : IsUnit R₁.det :=
    isUnit_of_mul_isUnit_right (by rwa [← det_mul, ← hL] : IsUnit (Q.det * R₁.det))
  have hR₁_pos : ∀ i : Fin N₁, 0 < R₁ i i := fun i ↦ by
    have hprod_ne : ∏ k : Fin N₁, R₁ k k ≠ 0 := by
      rw [← det_of_isUpperTriangular hR₁_tri]; exact isUnit_iff_ne_zero.mp hR₁_det
    exact lt_of_le_of_ne (hR_diag i (Fin.castAdd N₂ i) rfl)
      ((Finset.prod_ne_zero_iff.mp hprod_ne) i (Finset.mem_univ i)).symm
  exact ⟨Q, hQ, R₁, R₂, hR₁_tri, hR₁_pos, hR₁_det, hL, hR,
    inv_mul_eq_inv_leftSquareBlock_mul_rightRectBlock hB hR₁_det hL hR⟩

/-- Canonical transition factorization before multiplying by `Y`: when
`IsUnit (leftSquareBlock B).det` and `ε ≠ 0`,
`B * rbfQrDiagE (N₁ + N₂) ε = leftSquareBlock B * rbfQrDiagE1 N₁ ε * rbfQrBtilde B ε`. -/
theorem mul_rbfQrDiagE_eq_leftSquareBlock_mul_rbfQrBtilde {N₁ N₂ : ℕ}
    {B : Matrix (Fin N₁) (Fin (N₁ + N₂)) ℝ} (hB : IsUnit (leftSquareBlock B).det)
    {ε : ℝ} (hε : ε ≠ 0) :
    B * rbfQrDiagE (N₁ + N₂) ε =
      leftSquareBlock B * rbfQrDiagE1 N₁ ε * rbfQrBtilde B ε := by
  apply ext_of_leftSquareBlock_eq_of_rightRectBlock_eq
  · rw [rbfQrDiagE_def, leftSquareBlock_mul_diagonal, leftSquareBlock_mul,
      leftSquareBlock_rbfQrBtilde, Matrix.mul_one]; rfl
  · rw [rbfQrDiagE_def, rightRectBlock_mul_diagonal, rightRectBlock_mul,
      rightRectBlock_rbfQrBtilde, ← inv_rbfQrDiagE1_mul_mul_rbfQrDiagE2 hε]
    have hE1 : rbfQrDiagE1 N₁ ε * (rbfQrDiagE1 N₁ ε)⁻¹ = 1 :=
      mul_nonsing_inv _ (isUnit_det_rbfQrDiagE1 hε)
    calc rightRectBlock B * (diagonal fun j : Fin N₂ ↦
          ε ^ (2 * SphericalHarmonic.vshModeDegree (Fin.natAdd N₁ j).1))
        = (leftSquareBlock B * (leftSquareBlock B)⁻¹) * rightRectBlock B *
            rbfQrDiagE2 N₁ N₂ ε := by rw [mul_nonsing_inv _ hB, Matrix.one_mul]; rfl
      _ = leftSquareBlock B * (rbfQrDiagE1 N₁ ε * (rbfQrDiagE1 N₁ ε)⁻¹) *
            ((leftSquareBlock B)⁻¹ * rightRectBlock B) * rbfQrDiagE2 N₁ N₂ ε := by
            rw [hE1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = leftSquareBlock B * rbfQrDiagE1 N₁ ε *
            ((rbfQrDiagE1 N₁ ε)⁻¹ * ((leftSquareBlock B)⁻¹ * rightRectBlock B) *
              rbfQrDiagE2 N₁ N₂ ε) := by simp only [Matrix.mul_assoc]

/-- **Exact Vector RBF-QR factorization identity**: for `leftSquareBlock B = Q * R₁`,
`IsUnit (leftSquareBlock B).det`, `ε ≠ 0`, and `Y : Matrix (Fin (N₁ + N₂)) κ ℝ`,
`B * rbfQrDiagE (N₁ + N₂) ε * Y = Q * R₁ * rbfQrDiagE1 N₁ ε * (rbfQrBtilde B ε * Y)`. -/
theorem rbfQr_factorization_eq {N₁ N₂ : ℕ} {κ : Type*}
    {B : Matrix (Fin N₁) (Fin (N₁ + N₂)) ℝ} (hB : IsUnit (leftSquareBlock B).det)
    {Q R₁ : Matrix (Fin N₁) (Fin N₁) ℝ} (hL : leftSquareBlock B = Q * R₁)
    {ε : ℝ} (hε : ε ≠ 0) (Y : Matrix (Fin (N₁ + N₂)) κ ℝ) :
    B * rbfQrDiagE (N₁ + N₂) ε * Y = Q * R₁ * rbfQrDiagE1 N₁ ε * (rbfQrBtilde B ε * Y) := by
  rw [mul_rbfQrDiagE_eq_leftSquareBlock_mul_rbfQrBtilde hB hε, hL, Matrix.mul_assoc]

/-- Invertibility of the transition matrix `Q * R₁ * rbfQrDiagE1 N₁ ε` for `ε ≠ 0`. -/
theorem isUnit_det_rbfQrTransition {N₁ N₂ : ℕ}
    {B : Matrix (Fin N₁) (Fin (N₁ + N₂)) ℝ} (hB : IsUnit (leftSquareBlock B).det)
    {Q R₁ : Matrix (Fin N₁) (Fin N₁) ℝ} (hL : leftSquareBlock B = Q * R₁) {ε : ℝ} (hε : ε ≠ 0) :
    IsUnit (Q * R₁ * rbfQrDiagE1 N₁ ε).det := by
  rw [← hL, det_mul]; exact hB.mul (isUnit_det_rbfQrDiagE1 hε)

/-- **Exact column-space equivalence of transposed basis matrices**: when
`IsUnit (leftSquareBlock B).det` and `ε ≠ 0`, `(B * rbfQrDiagE (N₁ + N₂) ε * Y)ᵀ` and
`(rbfQrBtilde B ε * Y)ᵀ` have equal column spaces for every `Y : Matrix (Fin (N₁ + N₂)) κ ℝ`. -/
theorem colSpace_transpose_rbfQr_eq {N₁ N₂ : ℕ} {κ : Type*}
    {B : Matrix (Fin N₁) (Fin (N₁ + N₂)) ℝ} (hB : IsUnit (leftSquareBlock B).det)
    {ε : ℝ} (hε : ε ≠ 0) (Y : Matrix (Fin (N₁ + N₂)) κ ℝ) :
    {v : κ → ℝ | ∃ w : Fin N₁ → ℝ, (B * rbfQrDiagE (N₁ + N₂) ε * Y)ᵀ *ᵥ w = v} =
      {v : κ → ℝ | ∃ w' : Fin N₁ → ℝ, (rbfQrBtilde B ε * Y)ᵀ *ᵥ w' = v} := by
  set T := leftSquareBlock B * rbfQrDiagE1 N₁ ε
  have hT : IsUnit T.det := by rw [det_mul]; exact hB.mul (isUnit_det_rbfQrDiagE1 hε)
  have hTt : IsUnit Tᵀ.det := by rwa [det_transpose]
  have hfacT : (B * rbfQrDiagE (N₁ + N₂) ε * Y)ᵀ = (rbfQrBtilde B ε * Y)ᵀ * Tᵀ := by
    rw [mul_rbfQrDiagE_eq_leftSquareBlock_mul_rbfQrBtilde hB hε, Matrix.mul_assoc, transpose_mul]
  ext v; simp only [Set.mem_ofPred]
  constructor
  · rintro ⟨w, rfl⟩; exact ⟨Tᵀ *ᵥ w, by rw [hfacT, mulVec_mulVec]⟩
  · rintro ⟨w', rfl⟩
    exact ⟨(Tᵀ)⁻¹ *ᵥ w', by rw [hfacT, mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv _ hTt,
      Matrix.mul_one]⟩

/-- Complete packaged Vector RBF-QR theorem: given `IsUnit (leftSquareBlock B).det`, there exist
`Q ∈ unitaryGroup (Fin N₁) ℝ`, upper-triangular invertible `R₁`, and `R₂` realizing the block QR
splitting of `B`, QR-choice invariance of `R₁⁻¹ * R₂`, invertibility of `Q * R₁ * rbfQrDiagE1 N₁ ε`,
and exact factorization and column-space span equality for all `ε ≠ 0` and `Y`. -/
theorem exists_rbfQr_basis_factorization {N₁ N₂ : ℕ} {κ : Type*}
    {B : Matrix (Fin N₁) (Fin (N₁ + N₂)) ℝ} (hB : IsUnit (leftSquareBlock B).det) :
    ∃ Q ∈ unitaryGroup (Fin N₁) ℝ,
      ∃ (R₁ : Matrix (Fin N₁) (Fin N₁) ℝ) (R₂ : Matrix (Fin N₁) (Fin N₂) ℝ),
        R₁.IsUpperTriangular ∧ IsUnit R₁.det ∧
          leftSquareBlock B = Q * R₁ ∧ rightRectBlock B = Q * R₂ ∧
          R₁⁻¹ * R₂ = (leftSquareBlock B)⁻¹ * rightRectBlock B ∧
          ∀ {ε : ℝ}, ε ≠ 0 → IsUnit (Q * R₁ * rbfQrDiagE1 N₁ ε).det ∧
            ∀ Y : Matrix (Fin (N₁ + N₂)) κ ℝ,
              B * rbfQrDiagE (N₁ + N₂) ε * Y =
                Q * R₁ * rbfQrDiagE1 N₁ ε * (rbfQrBtilde B ε * Y) ∧
              {v : κ → ℝ | ∃ w : Fin N₁ → ℝ, (B * rbfQrDiagE (N₁ + N₂) ε * Y)ᵀ *ᵥ w = v} =
                {v : κ → ℝ | ∃ w' : Fin N₁ → ℝ, (rbfQrBtilde B ε * Y)ᵀ *ᵥ w' = v} := by
  obtain ⟨Q, hQ, R₁, R₂, htri, _, hR₁, hL, hR, hinv⟩ := exists_block_qr_factorization hB
  exact ⟨Q, hQ, R₁, R₂, htri, hR₁, hL, hR, hinv, fun hε ↦ ⟨isUnit_det_rbfQrTransition hB hL hε,
    fun Y ↦ ⟨rbfQr_factorization_eq hB hL hε Y, colSpace_transpose_rbfQr_eq hB hε Y⟩⟩⟩

/-! #### $\varepsilon$-independent QR rescaling with kernel expansion coefficients -/

/-- Combined coefficient-and-power cancellation matrix
$\widetilde{E}_c(\varepsilon)_{i,j} = c_1(i)^{-1} c_2(j)\,\widetilde{E}(\varepsilon)_{i,j}$
absorbing radial kernel expansion coefficients `c : Fin (N₁ + N₂) → ℝ` so that QR factorization is
computed once on the pure node-harmonic matrix `B_pure` independently of `ε` and of the kernel. -/
def rbfQrCoeffEtilde {N₁ N₂ : ℕ} (c : Fin (N₁ + N₂) → ℝ) (ε : ℝ) :
    Matrix (Fin N₁) (Fin N₂) ℝ :=
  Matrix.of fun i j ↦
    (c (Fin.castAdd N₂ i))⁻¹ * c (Fin.natAdd N₁ j) * rbfQrEtilde N₁ N₂ ε i j
/-- Definitional formula for `Matrix.rbfQrCoeffEtilde`. -/
theorem rbfQrCoeffEtilde_def {N₁ N₂ : ℕ} (c : Fin (N₁ + N₂) → ℝ) (ε : ℝ) :
    rbfQrCoeffEtilde c ε = Matrix.of fun i j ↦
      (c (Fin.castAdd N₂ i))⁻¹ * c (Fin.natAdd N₁ j) * rbfQrEtilde N₁ N₂ ε i j := by rfl
@[simp, grind =] theorem rbfQrCoeffEtilde_apply {N₁ N₂ : ℕ} (c : Fin (N₁ + N₂) → ℝ) (ε : ℝ)
    (i : Fin N₁) (j : Fin N₂) :
    rbfQrCoeffEtilde c ε i j =
      (c (Fin.castAdd N₂ i))⁻¹ * c (Fin.natAdd N₁ j) * rbfQrEtilde N₁ N₂ ε i j := by rfl

/-- Hadamard factorization of `rbfQrCoeffEtilde c ε` when `∀ k, c k ≠ 0`. -/
theorem rbfQrCoeffEtilde_eq_inv_diagonal_hadamard {N₁ N₂ : ℕ} {c : Fin (N₁ + N₂) → ℝ}
    (hc : ∀ k, c k ≠ 0) (ε : ℝ) :
    rbfQrCoeffEtilde c ε =
      ((diagonal fun i ↦ c (Fin.castAdd N₂ i))⁻¹ * (Matrix.of 1 : Matrix (Fin N₁) (Fin N₂) ℝ) *
        diagonal fun j ↦ c (Fin.natAdd N₁ j)) ⊙ rbfQrEtilde N₁ N₂ ε := by
  ext i j; rw [rbfQrCoeffEtilde_apply, hadamard_apply,
    inv_diagonal_mul_of_one_mul_diagonal_apply (fun i ↦ hc (Fin.castAdd N₂ i))]

/-- Combined-diagonal sandwich identity: when `∀ k, c k ≠ 0` and `ε ≠ 0`, `rbfQrCoeffEtilde c ε`
equals the analytical cancellation of `(c_1 E_1)⁻¹ * Matrix.of 1 * (c_2 E_2)`. -/
theorem rbfQrCoeffEtilde_eq_inv_combined_diagonal {N₁ N₂ : ℕ} {c : Fin (N₁ + N₂) → ℝ}
    (hc : ∀ k, c k ≠ 0) {ε : ℝ} (hε : ε ≠ 0) :
    (diagonal fun i : Fin N₁ ↦
        c (Fin.castAdd N₂ i) * ε ^ (2 * SphericalHarmonic.vshModeDegree i.1))⁻¹ *
      (Matrix.of 1 : Matrix (Fin N₁) (Fin N₂) ℝ) *
      (diagonal fun j : Fin N₂ ↦
        c (Fin.natAdd N₁ j) * ε ^ (2 * SphericalHarmonic.vshModeDegree (N₁ + j.1))) =
      rbfQrCoeffEtilde c ε := by
  ext i j
  rw [inv_diagonal_mul_of_one_mul_diagonal_apply
      (fun i ↦ mul_ne_zero (hc (Fin.castAdd N₂ i)) (pow_ne_zero _ hε)),
    rbfQrCoeffEtilde_apply, ← inv_rbfQrDiagE1_mul_of_one_mul_rbfQrDiagE2 hε,
    rbfQrDiagE1_def, rbfQrDiagE2_def,
    inv_diagonal_mul_of_one_mul_diagonal_apply (fun _ ↦ pow_ne_zero _ hε), mul_inv]; ring

/-- Right-scaling `B_pure` by a nowhere-vanishing diagonal coefficient vector `c` preserves
invertibility of the leading square block. -/
theorem isUnit_det_leftSquareBlock_mul_diagonal {N₁ N₂ : ℕ}
    {B_pure : Matrix (Fin N₁) (Fin (N₁ + N₂)) ℝ} (hB : IsUnit (leftSquareBlock B_pure).det)
    {c : Fin (N₁ + N₂) → ℝ} (hc : ∀ k, c k ≠ 0) :
    IsUnit (leftSquareBlock (B_pure * diagonal c)).det := by
  rw [leftSquareBlock_mul_diagonal, det_mul]
  exact hB.mul (isUnit_det_diagonal_of_ne_zero fun i ↦ hc (Fin.castAdd N₂ i))

/-- **$\varepsilon$-independent QR block-ratio rescaling**: if `B_pure` has block QR factors
`(Q_pure, R₁, R₂)` (independent of `ε` and `c`) and `∀ k, c k ≠ 0`, then
`(leftSquareBlock (B_pure * diagonal c))⁻¹ * rightRectBlock (B_pure * diagonal c)` equals both
`(diagonal c₁)⁻¹ * (R₁⁻¹ * R₂) * diagonal c₂` and its Hadamard form. -/
theorem inv_leftSquareBlock_mul_rightRectBlock_mul_diagonal {N₁ N₂ : ℕ}
    {B_pure : Matrix (Fin N₁) (Fin (N₁ + N₂)) ℝ} (hB : IsUnit (leftSquareBlock B_pure).det)
    {Q_pure R₁ : Matrix (Fin N₁) (Fin N₁) ℝ} {R₂ : Matrix (Fin N₁) (Fin N₂) ℝ}
    (hR₁ : IsUnit R₁.det) (hL : leftSquareBlock B_pure = Q_pure * R₁)
    (hR : rightRectBlock B_pure = Q_pure * R₂) {c : Fin (N₁ + N₂) → ℝ} (hc : ∀ k, c k ≠ 0) :
    (leftSquareBlock (B_pure * diagonal c))⁻¹ * rightRectBlock (B_pure * diagonal c) =
      (diagonal fun i ↦ c (Fin.castAdd N₂ i))⁻¹ * (R₁⁻¹ * R₂) *
        (diagonal fun j ↦ c (Fin.natAdd N₁ j)) ∧
    (leftSquareBlock (B_pure * diagonal c))⁻¹ * rightRectBlock (B_pure * diagonal c) =
      (R₁⁻¹ * R₂) ⊙ ((diagonal fun i ↦ c (Fin.castAdd N₂ i))⁻¹ *
        (Matrix.of 1 : Matrix (Fin N₁) (Fin N₂) ℝ) * diagonal fun j ↦ c (Fin.natAdd N₁ j)) := by
  set D₁ : Matrix (Fin N₁) (Fin N₁) ℝ := diagonal fun i ↦ c (Fin.castAdd N₂ i)
  set D₂ : Matrix (Fin N₂) (Fin N₂) ℝ := diagonal fun j ↦ c (Fin.natAdd N₁ j)
  have hD₁ : IsUnit D₁.det := isUnit_det_diagonal_of_ne_zero fun i ↦ hc (Fin.castAdd N₂ i)
  have hBD₁_inv : (leftSquareBlock B_pure * D₁)⁻¹ = D₁⁻¹ * (leftSquareBlock B_pure)⁻¹ := by
    apply inv_eq_left_inv
    calc D₁⁻¹ * (leftSquareBlock B_pure)⁻¹ * (leftSquareBlock B_pure * D₁)
        = D₁⁻¹ * ((leftSquareBlock B_pure)⁻¹ * leftSquareBlock B_pure) * D₁ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul _ hB, Matrix.mul_one, nonsing_inv_mul _ hD₁]
  have hfirst : (leftSquareBlock (B_pure * diagonal c))⁻¹ * rightRectBlock (B_pure * diagonal c) =
      D₁⁻¹ * (R₁⁻¹ * R₂) * D₂ := by
    rw [leftSquareBlock_mul_diagonal, rightRectBlock_mul_diagonal]
    change (leftSquareBlock B_pure * D₁)⁻¹ * (rightRectBlock B_pure * D₂) = _
    rw [hBD₁_inv, Matrix.mul_assoc D₁⁻¹, ← Matrix.mul_assoc (leftSquareBlock B_pure)⁻¹,
      ← inv_mul_eq_inv_leftSquareBlock_mul_rightRectBlock hB hR₁ hL hR, ← Matrix.mul_assoc]
  exact ⟨hfirst, by rw [hfirst, inv_diagonal_mul_mul_diagonal_eq_hadamard fun i ↦
    hc (Fin.castAdd N₂ i)]⟩

/-- Right rectangular block of `rbfQrBtilde (B_pure * diagonal c) ε` computed from a single
`(ε, c)`-independent QR factorization `(Q_pure, R₁, R₂)` of `B_pure`. -/
theorem rightRectBlock_rbfQrBtilde_mul_diagonal {N₁ N₂ : ℕ}
    {B_pure : Matrix (Fin N₁) (Fin (N₁ + N₂)) ℝ} (hB : IsUnit (leftSquareBlock B_pure).det)
    {Q_pure R₁ : Matrix (Fin N₁) (Fin N₁) ℝ} {R₂ : Matrix (Fin N₁) (Fin N₂) ℝ}
    (hR₁ : IsUnit R₁.det) (hL : leftSquareBlock B_pure = Q_pure * R₁)
    (hR : rightRectBlock B_pure = Q_pure * R₂) {c : Fin (N₁ + N₂) → ℝ} (hc : ∀ k, c k ≠ 0)
    (ε : ℝ) : rightRectBlock (rbfQrBtilde (B_pure * diagonal c) ε) =
      (R₁⁻¹ * R₂) ⊙ rbfQrCoeffEtilde c ε := by
  rw [rightRectBlock_rbfQrBtilde,
    (inv_leftSquareBlock_mul_rightRectBlock_mul_diagonal hB hR₁ hL hR hc).2,
    hadamard_assoc, ← rbfQrCoeffEtilde_eq_inv_diagonal_hadamard hc ε]

/-- Full matrix expression for `rbfQrBtilde (B_pure * diagonal c) ε` as `1` beside
`(R₁⁻¹ * R₂) ⊙ rbfQrCoeffEtilde c ε` from a single `(ε, c)`-independent QR of `B_pure`. -/
theorem rbfQrBtilde_mul_diagonal_eq {N₁ N₂ : ℕ}
    {B_pure : Matrix (Fin N₁) (Fin (N₁ + N₂)) ℝ} (hB : IsUnit (leftSquareBlock B_pure).det)
    {Q_pure R₁ : Matrix (Fin N₁) (Fin N₁) ℝ} {R₂ : Matrix (Fin N₁) (Fin N₂) ℝ}
    (hR₁ : IsUnit R₁.det) (hL : leftSquareBlock B_pure = Q_pure * R₁)
    (hR : rightRectBlock B_pure = Q_pure * R₂) {c : Fin (N₁ + N₂) → ℝ} (hc : ∀ k, c k ≠ 0)
    (ε : ℝ) : rbfQrBtilde (B_pure * diagonal c) ε = Matrix.of fun i ↦
      Fin.addCases ((1 : Matrix (Fin N₁) (Fin N₁) ℝ) i)
        (((R₁⁻¹ * R₂) ⊙ rbfQrCoeffEtilde c ε) i) := by
  apply ext_of_leftSquareBlock_eq_of_rightRectBlock_eq
  · rw [leftSquareBlock_rbfQrBtilde]; ext i j; simp [leftSquareBlock]
  · rw [rightRectBlock_rbfQrBtilde_mul_diagonal hB hR₁ hL hR hc ε]; ext i j; simp [rightRectBlock]

/-- **Single-QR $\varepsilon$- and kernel-independent Vector RBF-QR theorem**: for any `B_pure` with
`IsUnit (leftSquareBlock B_pure).det`, there exist `(Q_pure, R₁, R₂)` independent of `ε` and `c`
computing `rbfQrBtilde (B_pure * diagonal c) ε` for all nowhere-vanishing `c` and all `ε : ℝ`. -/
theorem exists_eps_indep_qr_rbfQrBtilde {N₁ N₂ : ℕ}
    {B_pure : Matrix (Fin N₁) (Fin (N₁ + N₂)) ℝ} (hB : IsUnit (leftSquareBlock B_pure).det) :
    ∃ Q_pure ∈ unitaryGroup (Fin N₁) ℝ,
      ∃ (R₁ : Matrix (Fin N₁) (Fin N₁) ℝ) (R₂ : Matrix (Fin N₁) (Fin N₂) ℝ),
        R₁.IsUpperTriangular ∧ IsUnit R₁.det ∧
          leftSquareBlock B_pure = Q_pure * R₁ ∧ rightRectBlock B_pure = Q_pure * R₂ ∧
          ∀ {c : Fin (N₁ + N₂) → ℝ}, (∀ k, c k ≠ 0) → ∀ ε : ℝ,
            leftSquareBlock (rbfQrBtilde (B_pure * diagonal c) ε) = 1 ∧
              rightRectBlock (rbfQrBtilde (B_pure * diagonal c) ε) =
                (R₁⁻¹ * R₂) ⊙ rbfQrCoeffEtilde c ε := by
  obtain ⟨Q_pure, hQ, R₁, R₂, htri, _, hR₁, hL, hR, _⟩ := exists_block_qr_factorization hB
  exact ⟨Q_pure, hQ, R₁, R₂, htri, hR₁, hL, hR, fun hc ε ↦
    ⟨leftSquareBlock_rbfQrBtilde _ _, rightRectBlock_rbfQrBtilde_mul_diagonal hB hR₁ hL hR hc ε⟩⟩

/-- Non-degenerate intended-domain sanity check on `n = 4` sphere nodes (`N₁ = 8 = 2 * (2 + 2)` at
degree `μ₀ = 2`) truncated at `μ_trunc = 3` (`N₁ + N₂ = 15`, `N₂ = 7`). -/
theorem exists_nondegenerate_rbfQr_degree_two_witness :
    SphericalHarmonic.minTruncationDegree 4 = 2 ∧
      ∃ B : Matrix (Fin 8) (Fin 15) ℝ,
        IsUnit (leftSquareBlock (N₁ := 8) (N₂ := 7) B).det ∧
        leftSquareBlock (N₁ := 8) (N₂ := 7) B 0 1 = 1 ∧
        rightRectBlock (N₁ := 8) (N₂ := 7) B ≠ 0 ∧
        ∀ {ε : ℝ}, ε ≠ 0 → ∀ Y : Matrix (Fin 15) (Fin 2) ℝ,
          {v : Fin 2 → ℝ | ∃ w : Fin 8 → ℝ, (B * rbfQrDiagE 15 ε * Y)ᵀ *ᵥ w = v} =
            {v : Fin 2 → ℝ | ∃ w' : Fin 8 → ℝ,
              (rbfQrBtilde (N₁ := 8) (N₂ := 7) B ε * Y)ᵀ *ᵥ w' = v} := by
  refine ⟨SphericalHarmonic.minTruncationDegree_of_two_mul_eq (by norm_num), ?_⟩
  let B : Matrix (Fin 8) (Fin 15) ℝ := Matrix.of fun i k ↦ if i.1 ≤ k.1 then (1 : ℝ) else 0
  have hB : IsUnit (leftSquareBlock (N₁ := 8) (N₂ := 7) B).det := by
    have hut : (leftSquareBlock (N₁ := 8) (N₂ := 7) B).IsUpperTriangular := fun i j hji ↦ by
      simp only [leftSquareBlock_apply, B, of_apply, Fin.val_castAdd, ite_eq_right_iff]
      intro hij; exact absurd hij (not_le.mpr hji)
    rw [det_of_isUpperTriangular hut]; simp [leftSquareBlock, B]
  have hR_ne : rightRectBlock (N₁ := 8) (N₂ := 7) B ≠ 0 := by
    intro h0; have h00 := congrFun (congrFun h0 0) 0; simp [rightRectBlock, B] at h00
  exact ⟨B, hB, by simp [leftSquareBlock, B], hR_ne, fun hε Y ↦ colSpace_transpose_rbfQr_eq hB hε Y⟩
end BlockQrAndBasis
end Matrix

end Papers.arxiv_2001_04557
