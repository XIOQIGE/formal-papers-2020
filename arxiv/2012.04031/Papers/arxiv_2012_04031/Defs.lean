module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigoriy Blekherman, Santanu S. Dey, Kevin
   Shu, Shengding Sun, "Hyperbolic Relaxation of $k$-Locally Positive Semidefinite Matrices",
   arXiv:2012.04031, https://arxiv.org/abs/2012.04031, DOI: https://doi.org/10.1137/20m1387407.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Polynomial.Splits
public import TauCeti.LinearAlgebra.Matrix.Minor
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Analysis.Matrix.PencilInertia
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Classical

import PaperLib.Analysis.Matrix.HermitianSpectralCount
import TauCeti.Data.Fintype.Fiber
import TauCeti.LinearAlgebra.Matrix.Determinant.Jacobi
import TauCeti.RingTheory.Polynomial.Roots
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten

/-!
# Core Definitions and Section 4.2 Preliminaries for `arxiv-2012.04031`

Defines the central objects from *Hyperbolic Relaxation of $k$-Locally Positive Semidefinite
Matrices* (`arXiv:2012.04031`): the cone $\mathcal{S}^{n,k}$ of $k$-locally PSD matrices, the
extremal matrices $G(n,k)$, diagonal congruence, the hyperbolic cones $H(c_k^n)$ and
$H(e_k^n)$, eigenvalue vectors, admissible objective functions $\mathcal{F}$, locally
singular and NLS matrices, single-coordinate Schur complements, general hyperbolic polynomials
and cones, quartic polynomial root predicates, and bridges for Cauchy interlacing and Jacobi's
complementary minors formula.

## Main declarations

- `isKLocallyPosSemidef`: the cone $\mathcal{S}^{n,k}$ of symmetric matrices whose
  $k \times k$ principal submatrices are PSD.
- `genMat`: the family $G(n,k) = \frac{k}{k-1} I - \frac{1}{k-1} \mathbf{1}\mathbf{1}^\top$.
- `IsDiagonallyCongruent`: diagonal congruence $M = D N D$ for nonsingular diagonal $D$.
- `hyperbolicConeMat`, `hyperbolicConeEsymm`: the closed Gårding cones $H(c_k^n)$ and $H(e_k^n)$.
- `IsEigenvalueVec`, `minEigenvalue`: unordered eigenvalue vectors and minimum eigenvalue.
- `IsAdmissibleObjective`, `normalizedGenMat`: class $\mathcal{F}$ (trace or unitarily
  invariant matrix norm) and $\tilde{G}(n,k)$.
- `IsLocallySingular`, `IsNLS`, `schurComp`: $(n,k)$-locally singular and NLS matrices and
  single-entry Schur complements.
- `linePoly`, `IsHyperbolicPoly`, `hyperbolicityCone`: general homogeneous hyperbolic
  polynomials and closed hyperbolicity cones.
- `HasGoodRoots`, `almostNonnegAuxPoly`, `IsAlmostNonnegativeRooted`,
  `BoundaryRealizabilityConjecture`: degree-4 root predicates and the open conjecture.
- `cauchy_interlacing`, `jacobi_complementary_minors`: paper Section 4.2 preliminaries.

## Source correspondence

- Equation `(1)` (`def:s_n_k`): `isKLocallyPosSemidef`.
- Equation `(2)` (`eqn:g_n_k`): `genMat`.
- Section 1.2–1.3: `hyperbolicConeMat`, `hyperbolicConeEsymm`, `IsEigenvalueVec`,
  `IsDiagonallyCongruent`.
- Section 2.1: `IsAdmissibleObjective`, `minEigenvalue`, `normalizedGenMat`.
- Section 2.2: `IsLocallySingular`, `IsNLS`.
- Section 4.1: `linePoly`, `IsHyperbolicPoly`, `hyperbolicityCone`.
- Section 4.2 (`thm:Cauchy`, `thm:compMinors`/`thm:jacobi`): `cauchy_interlacing`,
  `jacobi_complementary_minors`.
- Section 7.1: `schurComp`.
- Section 8: `BoundaryRealizabilityConjecture`, `HasGoodRoots`, `IsAlmostNonnegativeRooted`.

## Formalization Notes

None for these core definitions.
-/

public section

namespace Papers.arxiv_2012_04031

open Matrix Polynomial Finset
open scoped ENNReal

/-! ### 1. The Cone of $k$-Locally PSD Matrices -/

/-- A real $n \times n$ matrix is **$k$-locally positive semidefinite** (`X ∈ S^{n,k}`) if it
is symmetric (`IsHermitian` over `ℝ`) and every $k \times k$ principal submatrix is positive
semidefinite. -/
def isKLocallyPosSemidef {n : ℕ} (k : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X.IsHermitian ∧
    ∀ s : Finset (Fin n), s.card = k →
      (X.submatrix (Subtype.val : s → Fin n) Subtype.val).PosSemidef

theorem isKLocallyPosSemidef_def {n : ℕ} (k : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) :
    isKLocallyPosSemidef k X ↔ X.IsHermitian ∧
      ∀ s : Finset (Fin n), s.card = k →
        (X.submatrix (Subtype.val : s → Fin n) Subtype.val).PosSemidef :=
  Iff.rfl

/-- Hermiticity of any matrix in $\mathcal{S}^{n,k}$. -/
theorem isKLocallyPosSemidef.isHermitian {n k : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : isKLocallyPosSemidef k X) : X.IsHermitian :=
  hX.1

/-- Principal $k \times k$ submatrices of a matrix in $\mathcal{S}^{n,k}$ are PSD. -/
theorem isKLocallyPosSemidef.submatrix_posSemidef {n k : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : isKLocallyPosSemidef k X) {s : Finset (Fin n)} (hs : s.card = k) :
    (X.submatrix (Subtype.val : s → Fin n) Subtype.val).PosSemidef :=
  hX.2 s hs

/-- Characterization of $\mathcal{S}^{n,k}$ via injective embeddings `Fin k ↪ Fin n`. -/
theorem isKLocallyPosSemidef_iff_embedding {n k : ℕ}
    (X : Matrix (Fin n) (Fin n) ℝ) :
    isKLocallyPosSemidef k X ↔
      X.IsHermitian ∧ ∀ e : Fin k ↪ Fin n, (X.submatrix e e).PosSemidef := by
  constructor
  · rintro ⟨hH, hsub⟩
    refine ⟨hH, fun e ↦ ?_⟩
    set s : Finset (Fin n) := Finset.univ.map e
    have hs : s.card = k := by simp [s]
    have hpsd := hsub s hs
    let φ : Fin k → s := fun i ↦ ⟨e i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
    exact hpsd.submatrix φ
  · rintro ⟨hH, hemb⟩
    refine ⟨hH, fun s hs ↦ ?_⟩
    let φ : s ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using hs)
    let e : Fin k ↪ Fin n := ⟨fun i ↦ (φ.symm i).1,
      fun i j h ↦ φ.symm.injective (Subtype.ext h)⟩
    have hpsd := hemb e
    have hmat : X.submatrix (Subtype.val : s → Fin n) Subtype.val =
        (X.submatrix e e).submatrix φ φ := by
      ext a b
      simp only [Matrix.submatrix_apply]
      change X a.1 b.1 = X (φ.symm (φ a)).1 (φ.symm (φ b)).1
      simp only [Equiv.symm_apply_apply]
    rw [hmat]
    exact hpsd.submatrix φ

/-- Taking a principal submatrix preserves membership in $\mathcal{S}^{\cdot, k}$. -/
theorem isKLocallyPosSemidef.submatrix {m n k : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : isKLocallyPosSemidef k X) (e : Fin m ↪ Fin n) :
    isKLocallyPosSemidef k (X.submatrix e e) := by
  refine ⟨hX.isHermitian.submatrix e, fun s hs ↦ ?_⟩
  have hsub := hX.submatrix_posSemidef (s := s.map e) (by simpa using hs)
  let φ : s → (s.map e) := fun x ↦ ⟨e x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
  exact hsub.submatrix φ

/-- Monotonicity of $\mathcal{S}^{n,k}$ in $k$ (for $j \le k \le n$). -/
theorem isKLocallyPosSemidef.mono {n j k : ℕ} (hjk : j ≤ k) (hkn : k ≤ n)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : isKLocallyPosSemidef k X) :
    isKLocallyPosSemidef j X := by
  refine ⟨hX.isHermitian, fun t ht ↦ ?_⟩
  have hcompl : k - j ≤ (tᶜ : Finset (Fin n)).card := by
    rw [Finset.card_compl, Fintype.card_fin, ht]
    omega
  obtain ⟨u, hu_sub, hu_card⟩ := Finset.exists_subset_card_eq hcompl
  have hdisj : Disjoint t u :=
    Finset.disjoint_left.mpr fun x hx hxu ↦ (Finset.mem_compl.mp (hu_sub hxu)) hx
  have hs_card : (t ∪ u).card = k := by
    rw [Finset.card_union_of_disjoint hdisj, ht, hu_card]
    omega
  have hpsd := hX.submatrix_posSemidef hs_card
  let ι : t → (t ∪ u : Finset (Fin n)) :=
    fun x ↦ ⟨x.1, Finset.mem_union_left u x.2⟩
  exact hpsd.submatrix ι

/-- Every PSD matrix lies in $\mathcal{S}^{n,k}$ for all $k$. -/
theorem isKLocallyPosSemidef_of_posSemidef {n : ℕ} (k : ℕ) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) : isKLocallyPosSemidef k X :=
  ⟨hX.isHermitian, fun _ _ ↦ hX.submatrix Subtype.val⟩

/-- $\mathcal{S}^{n,n}$ is precisely the cone of $n \times n$ PSD matrices. -/
@[simp]
theorem isKLocallyPosSemidef_self_iff {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} :
    isKLocallyPosSemidef n X ↔ X.PosSemidef := by
  constructor
  · intro hX
    have hpsd := hX.submatrix_posSemidef (s := Finset.univ) (by simp)
    let φ : Fin n → (Finset.univ : Finset (Fin n)) := fun i ↦ ⟨i, Finset.mem_univ i⟩
    exact hpsd.submatrix φ
  · exact isKLocallyPosSemidef_of_posSemidef n

/-- $\mathcal{S}^{n,1}$ consists of symmetric matrices with nonnegative diagonal entries. -/
@[simp]
theorem isKLocallyPosSemidef_one_iff {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} :
    isKLocallyPosSemidef 1 X ↔ X.IsHermitian ∧ ∀ i : Fin n, 0 ≤ X i i := by
  constructor
  · intro hX
    refine ⟨hX.isHermitian, fun i ↦ ?_⟩
    have hpsd := hX.submatrix_posSemidef (s := {i}) (Finset.card_singleton i)
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (fun _ ↦ 1)
    simpa [dotProduct, mulVec] using hv
  · rintro ⟨hH, hdiag⟩
    refine ⟨hH, fun s hs ↦ ?_⟩
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hH.submatrix Subtype.val, fun v ↦ ?_⟩
    let x₀ : ↥({i} : Finset (Fin n)) := ⟨i, Finset.mem_singleton_self i⟩
    have huniv : (Finset.univ : Finset ↥({i} : Finset (Fin n))) = {x₀} := by
      ext x
      simp [x₀, Finset.mem_singleton, Subtype.ext_iff]
    let S : Matrix ↥({i} : Finset (Fin n)) ↥({i} : Finset (Fin n)) ℝ :=
      X.submatrix Subtype.val Subtype.val
    have hsum : v ⬝ᵥ S *ᵥ v = v x₀ * (X i i * v x₀) := by
      simp only [S, dotProduct, mulVec, huniv, Finset.sum_singleton, Matrix.submatrix_apply, x₀]
    rw [star_trivial]
    change 0 ≤ v ⬝ᵥ S *ᵥ v
    rw [hsum]
    nlinarith [hdiag i, sq_nonneg (v x₀)]

/-- $\mathcal{S}^{n,k}$ is closed under nonnegative scalar multiplication. -/
theorem isKLocallyPosSemidef.smul {n k : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : isKLocallyPosSemidef k X) :
    isKLocallyPosSemidef k (c • X) := by
  refine ⟨hX.isHermitian.smul (IsSelfAdjoint.all c), fun s hs ↦ ?_⟩
  rw [Matrix.submatrix_smul]
  exact (hX.submatrix_posSemidef hs).smul hc

/-- $\mathcal{S}^{n,k}$ is closed under addition. -/
theorem isKLocallyPosSemidef.add {n k : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : isKLocallyPosSemidef k X) (hY : isKLocallyPosSemidef k Y) :
    isKLocallyPosSemidef k (X + Y) := by
  refine ⟨hX.isHermitian.add hY.isHermitian, fun s hs ↦ ?_⟩
  rw [Matrix.submatrix_add]
  exact (hX.submatrix_posSemidef hs).add (hY.submatrix_posSemidef hs)

/-- $\mathcal{S}^{n,k}$ is a convex cone. -/
theorem convex_isKLocallyPosSemidef (n k : ℕ) :
    Convex ℝ {X : Matrix (Fin n) (Fin n) ℝ | isKLocallyPosSemidef k X} :=
  fun _ hX _ hY _ _ ha hb _ ↦ (hX.smul ha).add (hY.smul hb)

/-- Every $k \times k$ principal minor of a matrix in $\mathcal{S}^{n,k}$ is nonnegative. -/
theorem isKLocallyPosSemidef.principalMinor_nonneg {n k : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : isKLocallyPosSemidef k X) {s : Finset (Fin n)} (hs : s.card = k) :
    0 ≤ X.principalMinor s := by
  rw [Matrix.principalMinor_def]
  exact (hX.submatrix_posSemidef hs).det_nonneg

/-- Every principal minor of size $j \le k$ ($k \le n$) of a matrix in $\mathcal{S}^{n,k}$ is
nonnegative. -/
theorem isKLocallyPosSemidef.principalMinor_nonneg_of_le {n j k : ℕ} (hjk : j ≤ k) (hkn : k ≤ n)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : isKLocallyPosSemidef k X)
    {s : Finset (Fin n)} (hs : s.card = j) :
    0 ≤ X.principalMinor s :=
  (hX.mono hjk hkn).principalMinor_nonneg hs

/-! ### 2. The Extremal Matrix Family $G(n,k)$ -/

/-- The $n \times n$ matrix $G(n,k) = \frac{k}{k-1} I - \frac{1}{k-1} \mathbf{1}\mathbf{1}^\top$,
with diagonal entries $1$ and off-diagonal entries $-\frac{1}{k-1}$ for $k \ge 2$. -/
noncomputable def genMat (n k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ((k : ℝ) / ((k : ℝ) - 1)) • (1 : Matrix (Fin n) (Fin n) ℝ) -
    ((1 : ℝ) / ((k : ℝ) - 1)) • Matrix.of (fun _ _ ↦ (1 : ℝ))

theorem genMat_def (n k : ℕ) :
    genMat n k = ((k : ℝ) / ((k : ℝ) - 1)) • (1 : Matrix (Fin n) (Fin n) ℝ) -
      ((1 : ℝ) / ((k : ℝ) - 1)) • Matrix.of (fun _ _ ↦ (1 : ℝ)) :=
  (rfl)

@[simp]
theorem genMat_apply_diag {n k : ℕ} (hk : 2 ≤ k) (i : Fin n) :
    genMat n k i i = 1 := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ k := Nat.cast_le.mpr hk
    linarith
  rw [genMat_def]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Matrix.of_apply]
  field_simp [hk1]

@[simp]
theorem genMat_apply_ne {n k : ℕ} {i j : Fin n} (hij : i ≠ j) :
    genMat n k i j = -(1 : ℝ) / ((k : ℝ) - 1) := by
  rw [genMat_def]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero,
    Matrix.of_apply, mul_one, zero_sub]
  ring

/-- Every $G(n,k)$ is symmetric (`IsHermitian` over `ℝ`). -/
theorem isHermitian_genMat (n k : ℕ) : (genMat n k).IsHermitian := by
  rw [isHermitian_iff_isSymm, IsSymm.ext_iff]
  intro i j
  rw [genMat_def]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, Ne.symm hij]

/-- Every $m \times m$ principal submatrix of $G(n,k)$ equals $G(m,k)$ (for $k \ge 2$). -/
theorem genMat_submatrix {m n k : ℕ} (hk : 2 ≤ k) (e : Fin m ↪ Fin n) :
    (genMat n k).submatrix e e = genMat m k := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp [genMat_apply_diag hk]
  · simp [genMat_apply_ne hij, genMat_apply_ne (e.injective.ne hij)]

/-! ### 3. Diagonal Congruence -/

/-- Two $n \times n$ matrices $M, N$ are **diagonally congruent** if there exists a nonsingular
diagonal matrix $D$ (`∀ i, d i ≠ 0`) such that $M = D N D$. -/
def IsDiagonallyCongruent {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ d : Fin n → ℝ, (∀ i, d i ≠ 0) ∧ M = Matrix.diagonal d * N * Matrix.diagonal d

theorem isDiagonallyCongruent_def {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    IsDiagonallyCongruent M N ↔
      ∃ d : Fin n → ℝ, (∀ i, d i ≠ 0) ∧ M = Matrix.diagonal d * N * Matrix.diagonal d :=
  Iff.rfl

/-- Diagonal congruence is reflexive. -/
theorem IsDiagonallyCongruent.refl {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    IsDiagonallyCongruent M M :=
  ⟨fun _ ↦ 1, fun _ ↦ one_ne_zero, by simp⟩

/-- Diagonal congruence is symmetric. -/
theorem IsDiagonallyCongruent.symm {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (h : IsDiagonallyCongruent M N) : IsDiagonallyCongruent N M := by
  rcases h with ⟨d, hd, rfl⟩
  refine ⟨fun i ↦ (d i)⁻¹, fun i ↦ inv_ne_zero (hd i), ?_⟩
  ext i j
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul, hd i, hd j, mul_assoc]

/-- Diagonal congruence is transitive. -/
theorem IsDiagonallyCongruent.trans {n : ℕ} {M N P : Matrix (Fin n) (Fin n) ℝ}
    (h1 : IsDiagonallyCongruent M N) (h2 : IsDiagonallyCongruent N P) :
    IsDiagonallyCongruent M P := by
  rcases h1 with ⟨d₁, hd₁, rfl⟩
  rcases h2 with ⟨d₂, hd₂, rfl⟩
  refine ⟨fun i ↦ d₁ i * d₂ i, fun i ↦ mul_ne_zero (hd₁ i) (hd₂ i), ?_⟩
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

/-- Matrix inversion preserves diagonal congruence on invertible matrices. -/
theorem IsDiagonallyCongruent.inv {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (h : IsDiagonallyCongruent M N) (hM : IsUnit M.det) :
    IsDiagonallyCongruent M⁻¹ N⁻¹ := by
  rcases h with ⟨d, hd, rfl⟩
  have hNdet : IsUnit N.det := by
    rw [Matrix.det_mul, Matrix.det_mul] at hM
    exact (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp hM).1).2
  have hNinv : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv N hNdet
  have hd1 : Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hd]
    · simp [hij]
  have hmul : (Matrix.diagonal d * N * Matrix.diagonal d) *
      (Matrix.diagonal (fun i ↦ (d i)⁻¹) * N⁻¹ * Matrix.diagonal (fun i ↦ (d i)⁻¹)) = 1 := by
    calc (Matrix.diagonal d * N * Matrix.diagonal d) *
          (Matrix.diagonal (fun i ↦ (d i)⁻¹) * N⁻¹ * Matrix.diagonal (fun i ↦ (d i)⁻¹))
        = Matrix.diagonal d * N * (Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹)) *
            N⁻¹ * Matrix.diagonal (fun i ↦ (d i)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d * (N * N⁻¹) * Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
            rw [hd1, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hNinv, Matrix.mul_one, hd1]
  refine ⟨fun i ↦ (d i)⁻¹, fun i ↦ inv_ne_zero (hd i), ?_⟩
  exact Matrix.inv_eq_right_inv hmul

/-- Diagonal congruence preserves Hermiticity (`IsHermitian`). -/
theorem IsDiagonallyCongruent.isHermitian {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (h : IsDiagonallyCongruent M N) (hN : N.IsHermitian) : M.IsHermitian := by
  rcases h with ⟨d, _, rfl⟩
  rw [isHermitian_iff_isSymm] at hN ⊢
  rw [IsSymm.ext_iff] at hN ⊢
  intro i j
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul, hN i j, mul_comm, mul_left_comm]

/-- Diagonal congruence passes to principal submatrices. -/
theorem IsDiagonallyCongruent.submatrix {m n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (h : IsDiagonallyCongruent M N) (e : Fin m ↪ Fin n) :
    IsDiagonallyCongruent (M.submatrix e e) (N.submatrix e e) := by
  rcases h with ⟨d, hd, rfl⟩
  refine ⟨d ∘ e, fun i ↦ hd (e i), ?_⟩
  ext i j
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Diagonal congruence scales principal minors by positive squares. -/
theorem IsDiagonallyCongruent.principalMinor_eq {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    {d : Fin n → ℝ} (hM : M = Matrix.diagonal d * N * Matrix.diagonal d)
    (s : Finset (Fin n)) :
    M.principalMinor s = (∏ i ∈ s, d i ^ 2) * N.principalMinor s := by
  rw [Matrix.principalMinor_def, Matrix.principalMinor_def]
  have hsub : M.submatrix (Subtype.val : s → Fin n) Subtype.val =
      Matrix.diagonal (d ∘ (Subtype.val : s → Fin n)) *
        (N.submatrix (Subtype.val : s → Fin n) Subtype.val) *
        Matrix.diagonal (d ∘ (Subtype.val : s → Fin n)) := by
    ext i j
    simp [hM, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hp : (∏ i : s, d i.1) * (∏ i : s, d i.1) = ∏ i ∈ s, d i ^ 2 := by
    rw [← Finset.prod_mul_distrib]
    simp_rw [← sq]
    exact Finset.prod_coe_sort s fun i ↦ d i ^ 2
  calc (∏ i : s, d i.1) * (N.submatrix (Subtype.val : s → Fin n) Subtype.val).det *
        (∏ i : s, d i.1)
      = ((∏ i : s, d i.1) * (∏ i : s, d i.1)) *
          (N.submatrix (Subtype.val : s → Fin n) Subtype.val).det := by ring
    _ = (∏ i ∈ s, d i ^ 2) * (N.submatrix (Subtype.val : s → Fin n) Subtype.val).det := by
          rw [hp]

/-- Diagonal congruence preserves $\mathcal{S}^{n,k}$. -/
theorem IsDiagonallyCongruent.isKLocallyPosSemidef_iff {n k : ℕ}
    {M N : Matrix (Fin n) (Fin n) ℝ} (h : IsDiagonallyCongruent M N) :
    isKLocallyPosSemidef k M ↔ isKLocallyPosSemidef k N := by
  suffices hfwd : ∀ A B : Matrix (Fin n) (Fin n) ℝ,
      IsDiagonallyCongruent A B → isKLocallyPosSemidef k B → isKLocallyPosSemidef k A by
    exact ⟨hfwd N M h.symm, hfwd M N h⟩
  intro A B hAB hB
  refine ⟨hAB.isHermitian hB.isHermitian, fun s hs ↦ ?_⟩
  rcases hAB with ⟨d, _, rfl⟩
  have hpsd := hB.submatrix_posSemidef hs
  have hsub : (Matrix.diagonal d * B * Matrix.diagonal d).submatrix
      (Subtype.val : s → Fin n) Subtype.val =
      Matrix.diagonal (d ∘ (Subtype.val : s → Fin n)) *
        (B.submatrix (Subtype.val : s → Fin n) Subtype.val) *
        (Matrix.diagonal (d ∘ (Subtype.val : s → Fin n)))ᴴ := by
    ext i j
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [hsub]
  exact hpsd.mul_mul_conjTranspose_same (Matrix.diagonal (d ∘ (Subtype.val : s → Fin n)))

/-- Diagonal congruence preserves invertibility (`IsUnit M.det`). -/
theorem IsDiagonallyCongruent.isUnit_det_iff {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (h : IsDiagonallyCongruent M N) : IsUnit M.det ↔ IsUnit N.det := by
  rcases h with ⟨d, hd, rfl⟩
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hD : IsUnit (∏ i : Fin n, d i) :=
    IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i)
  simp only [IsUnit.mul_iff, hD, true_and, and_true]

/-- Diagonal congruence preserves negative inertia (Sylvester's law of inertia). -/
theorem IsDiagonallyCongruent.negInertia_eq {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (h : IsDiagonallyCongruent M N) (hN : N.IsHermitian) :
    (h.isHermitian hN).negInertia = hN.negInertia := by
  rcases h with ⟨d, hd, rfl⟩
  have hDdet : IsUnit (Matrix.diagonal d).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i)
  have hcongr : Matrix.diagonal d * N * Matrix.diagonal d =
      (Matrix.diagonal d)ᵀ * N * Matrix.diagonal d := by
    simp
  have h1 := Matrix.IsHermitian.negInertia_transpose_mul_mul (C := Matrix.diagonal d) hDdet hN
  exact (Matrix.IsHermitian.negInertia_congr_eq hcongr _ _).trans h1

/-! ### 4. Hyperbolic Cones $H(c_k^n)$ and $H(e_k^n)$, Eigenvalues, and Objectives $\mathcal{F}$ -/

/-- The matrix hyperbolicity cone $H(c_k^n) = \{X \in \mathrm{Sym}_n :
\forall \ell \le k,\, c_\ell^n(X) \ge 0\}$, defined via `TauCeti.PDE.IsKAdmissibleMatrix`. -/
def hyperbolicConeMat (n k : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | TauCeti.PDE.IsKAdmissibleMatrix k X}

@[simp]
theorem mem_hyperbolicConeMat_iff {n k : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ hyperbolicConeMat n k ↔
      X.IsHermitian ∧ ∀ l : ℕ, 1 ≤ l → l ≤ k → 0 ≤ TauCeti.PDE.elemSymmMatrix l X :=
  TauCeti.PDE.isKAdmissibleMatrix_iff k X

/-- The coordinate hyperbolicity cone $H(e_k^n) = \{x \in \mathbb{R}^n :
\forall \ell \le k,\, e_\ell^n(x) \ge 0\}$. -/
def hyperbolicConeEsymm (n k : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ l : ℕ, l ≤ k → 0 ≤ MvPolynomial.eval x (MvPolynomial.esymm (Fin n) ℝ l)}

@[simp]
theorem mem_hyperbolicConeEsymm_iff {n k : ℕ} {x : Fin n → ℝ} :
    x ∈ hyperbolicConeEsymm n k ↔
      ∀ l : ℕ, l ≤ k → 0 ≤ MvPolynomial.eval x (MvPolynomial.esymm (Fin n) ℝ l) :=
  Iff.rfl

/-- Evaluation of the $l$-th elementary symmetric polynomial at
$x : \mathrm{Fin}\, n \to \mathbb{R}$. -/
theorem eval_esymm_eq_sum {n : ℕ} (x : Fin n → ℝ) (l : ℕ) :
    MvPolynomial.eval x (MvPolynomial.esymm (Fin n) ℝ l) =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard l, ∏ i ∈ s, x i := by
  simp [MvPolynomial.esymm]

/-- Permutation invariance of $H(e_k^n)$. -/
theorem mem_hyperbolicConeEsymm_comp_perm_iff {n k : ℕ} {x : Fin n → ℝ}
    (σ : Equiv.Perm (Fin n)) :
    x ∘ σ ∈ hyperbolicConeEsymm n k ↔ x ∈ hyperbolicConeEsymm n k := by
  have heval : ∀ l : ℕ,
      MvPolynomial.eval (x ∘ σ) (MvPolynomial.esymm (Fin n) ℝ l) =
        MvPolynomial.eval x (MvPolynomial.esymm (Fin n) ℝ l) := fun l ↦ by
    rw [eval_esymm_eq_sum, eval_esymm_eq_sum]
    refine Finset.sum_bij (fun s _ ↦ s.map σ.toEmbedding) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_powersetCard] at hs ⊢
      exact ⟨Finset.subset_univ _, by simpa using hs.2⟩
    · intro s₁ _ s₂ _ h
      exact Finset.map_injective σ.toEmbedding h
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      refine ⟨t.map σ.symm.toEmbedding,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simpa using ht.2⟩, ?_⟩
      ext i
      simp
    · intro s _
      rw [Finset.prod_map]
      rfl
  simp [mem_hyperbolicConeEsymm_iff, heval]

/-- Nonnegative scalar multiplication preserves $H(e_k^n)$. -/
theorem mem_hyperbolicConeEsymm_smul {n k : ℕ} {c : ℝ} (hc : 0 ≤ c) {x : Fin n → ℝ}
    (hx : x ∈ hyperbolicConeEsymm n k) : c • x ∈ hyperbolicConeEsymm n k := by
  intro l hl
  rw [eval_esymm_eq_sum]
  have hprod : ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard l, ∏ i ∈ s, (c • x) i =
      c ^ l * MvPolynomial.eval x (MvPolynomial.esymm (Fin n) ℝ l) := by
    rw [eval_esymm_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hcard := (Finset.mem_powersetCard.mp hs).2
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, hcard]
  rw [hprod]
  exact mul_nonneg (pow_nonneg hc l) (hx l hl)

/-- Predicate stating that `v : Fin n → ℝ` is a vector of eigenvalues of `M` (in any order). -/
def IsEigenvalueVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : Prop :=
  ∃ hM : M.IsHermitian, ∃ σ : Equiv.Perm (Fin n), v = hM.eigenvalues ∘ σ

theorem isEigenvalueVec_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    IsEigenvalueVec M v ↔ ∃ hM : M.IsHermitian, ∃ σ : Equiv.Perm (Fin n), v = hM.eigenvalues ∘ σ :=
  Iff.rfl

/-- `IsEigenvalueVec` is invariant under coordinate permutations. -/
theorem IsEigenvalueVec.comp_perm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → ℝ}
    (hv : IsEigenvalueVec M v) (τ : Equiv.Perm (Fin n)) :
    IsEigenvalueVec M (v ∘ τ) := by
  rcases hv with ⟨hM, σ, rfl⟩
  exact ⟨hM, σ * τ, rfl⟩

/-- `diagonal v` has `v` as a vector of eigenvalues. -/
theorem isEigenvalueVec_diagonal {n : ℕ} (v : Fin n → ℝ) :
    IsEigenvalueVec (Matrix.diagonal v) v := by
  have hD : (Matrix.diagonal v).IsHermitian := by
    rw [isHermitian_iff_isSymm, IsSymm.ext_iff]
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hchar : (Matrix.diagonal v).charpoly = ∏ i : Fin n, (X - C (v i)) :=
    Matrix.charpoly_diagonal v
  have hchar' : ∏ i : Fin n, (X - C (hD.eigenvalues i)) = ∏ i : Fin n, (X - C (v i)) := by
    simpa [hD.charpoly_eq] using hchar
  have hroots : Finset.univ.val.map v = Finset.univ.val.map hD.eigenvalues := by
    have hr := congr_arg Polynomial.roots hchar'
    simpa [Polynomial.roots_prod_X_sub_C_map] using hr.symm
  obtain ⟨σ, hσ⟩ := Function.exists_perm_of_map_univ_eq hroots
  exact ⟨hD, σ, hσ.symm⟩

/-- Characterization of `IsEigenvalueVec` via characteristic polynomial equality. -/
theorem isEigenvalueVec_iff_charpoly {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (v : Fin n → ℝ) :
    IsEigenvalueVec M v ↔
      M.IsHermitian ∧ M.charpoly = ∏ i : Fin n, (X - C (v i)) := by
  constructor
  · rintro ⟨hM, σ, rfl⟩
    refine ⟨hM, ?_⟩
    have hcp : M.charpoly = ∏ i : Fin n, (X - C (hM.eigenvalues i)) := by
      simpa using hM.charpoly_eq
    rw [hcp]
    exact (Equiv.prod_comp σ fun i ↦ X - C (hM.eigenvalues i)).symm
  · rintro ⟨hM, hcp⟩
    have hcp' : ∏ i : Fin n, (X - C (hM.eigenvalues i)) = ∏ i : Fin n, (X - C (v i)) := by
      simpa [hM.charpoly_eq] using hcp
    have hroots : Finset.univ.val.map v = Finset.univ.val.map hM.eigenvalues := by
      have hr := congr_arg Polynomial.roots hcp'
      simpa [Polynomial.roots_prod_X_sub_C_map] using hr.symm
    obtain ⟨σ, hσ⟩ := Function.exists_perm_of_map_univ_eq hroots
    exact ⟨hM, σ, hσ.symm⟩

/-- Characterization of `IsEigenvalueVec` via ascending eigenvalues `eigenvaluesInc`. -/
theorem isEigenvalueVec_iff_eigenvaluesInc {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (v : Fin n → ℝ) :
    IsEigenvalueVec M v ↔
      ∃ hM : M.IsHermitian, ∃ σ : Equiv.Perm (Fin n),
        v = fun i ↦ hM.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm (σ i)) := by
  have hmult : ∀ (hM : M.IsHermitian),
      Finset.univ.val.map hM.eigenvalues =
        Finset.univ.val.map
          (fun i : Fin n ↦ hM.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i)) := by
    intro hM
    let f : Fin n → ℝ :=
      fun i ↦ hM.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i)
    change Finset.univ.val.map hM.eigenvalues = Finset.univ.val.map f
    ext x
    have hcard := hM.card_eigenvalues_eq_card_eigenvaluesInc (· = x)
    have h1 : (Finset.univ.val.map hM.eigenvalues).count x =
        #{i : Fin n | hM.eigenvalues i = x} :=
      (Function.occCount_eq_count_map_univ hM.eigenvalues x).symm.trans
        (Function.occCount_eq_card_filter hM.eigenvalues x)
    have h2 : (Finset.univ.val.map f).count x =
        #{i : Fin (Fintype.card (Fin n)) | hM.eigenvaluesInc i = x} := by
      have hf := (Function.occCount_eq_count_map_univ f x).symm.trans
        (Function.occCount_eq_card_filter f x)
      rw [hf]
      let e : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
      refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
      · intro a₁ _ a₂ _ h
        exact e.injective h
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact ⟨e.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [f, e] using hb⟩,
          by simp⟩
    rw [h1, h2, hcard]
  constructor
  · rintro ⟨hM, σ, rfl⟩
    obtain ⟨τ, hτ⟩ := Function.exists_perm_of_map_univ_eq (hmult hM)
    refine ⟨hM, τ * σ, funext fun i ↦ (congrFun hτ (σ i)).symm⟩
  · rintro ⟨hM, σ, rfl⟩
    obtain ⟨τ, hτ⟩ := Function.exists_perm_of_map_univ_eq (hmult hM).symm
    refine ⟨hM, τ * σ, funext fun i ↦ (congrFun hτ (σ i)).symm⟩

/-- Minimum eigenvalue $\lambda_1(M)$ of a Hermitian $n \times n$ matrix ($n \ge 1$). -/
noncomputable def minEigenvalue {n : ℕ} (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : ℝ :=
  hM.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; exact hn⟩

theorem minEigenvalue_def {n : ℕ} (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    minEigenvalue hn hM = hM.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; exact hn⟩ :=
  (rfl)

/-- Admissible objective class $\mathcal{F}$: either the matrix trace or a
unitarily invariant matrix norm on `EuclideanSpace ℝ (Fin n)`. -/
def IsAdmissibleObjective {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ → ℝ) : Prop :=
  F = Matrix.trace ∨
    ∃ N : TauCeti.UnitarilyInvariantSeminorm ℝ
        (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
      (∀ L, N L = 0 → L = 0) ∧ ∀ M : Matrix (Fin n) (Fin n) ℝ, F M = N (Matrix.toEuclideanLin M)

theorem isAdmissibleObjective_def {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ → ℝ) :
    IsAdmissibleObjective F ↔
      F = Matrix.trace ∨
        ∃ N : TauCeti.UnitarilyInvariantSeminorm ℝ
            (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
          (∀ L, N L = 0 → L = 0) ∧
            ∀ M : Matrix (Fin n) (Fin n) ℝ, F M = N (Matrix.toEuclideanLin M) :=
  Iff.rfl

/-- Matrix trace belongs to $\mathcal{F}$. -/
theorem isAdmissibleObjective_trace (n : ℕ) :
    IsAdmissibleObjective (Matrix.trace : Matrix (Fin n) (Fin n) ℝ → ℝ) :=
  Or.inl rfl

/-- Schatten $p$-norms ($1 \le p \le \infty$) belong to $\mathcal{F}$. -/
theorem isAdmissibleObjective_schatten (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsAdmissibleObjective (fun M : Matrix (Fin n) (Fin n) ℝ ↦
      TauCeti.UnitarilyInvariantSeminorm.schatten ℝ
        (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) p (Matrix.toEuclideanLin M)) :=
  Or.inr ⟨_, fun _ hL ↦ by
    simpa [TauCeti.UnitarilyInvariantSeminorm.schatten_apply_eq_zero_iff] using hL, fun _ ↦ rfl⟩

/-- Admissible objectives are positively $1$-homogeneous. -/
theorem IsAdmissibleObjective.smul_of_nonneg {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF : IsAdmissibleObjective F) {c : ℝ} (hc : 0 ≤ c) (M : Matrix (Fin n) (Fin n) ℝ) :
    F (c • M) = c * F M := by
  rcases hF with rfl | ⟨N, _, hN⟩
  · simp [Matrix.trace_smul, smul_eq_mul]
  · rw [hN, map_smul, map_smul_eq_mul, hN, Real.norm_of_nonneg hc]

/-- Normalized extremal matrix $\tilde{G}(n,k) = \frac{G(n,k)}{F(G(n,k))}$. -/
noncomputable def normalizedGenMat {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ → ℝ) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (F (genMat n k))⁻¹ • genMat n k

theorem normalizedGenMat_def {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ → ℝ) (k : ℕ) :
    normalizedGenMat F k = (F (genMat n k))⁻¹ • genMat n k :=
  (rfl)

/-! ### 5. Locally Singular Matrices, NLS Matrices, and Schur Complements -/

/-- A matrix $M$ is **$(n,k)$-locally singular** if $M \in \mathcal{S}^{n,k}$ and every
$k \times k$ principal minor vanishes. -/
def IsLocallySingular {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  isKLocallyPosSemidef k M ∧ ∀ s : Finset (Fin n), s.card = k → M.principalMinor s = 0

theorem isLocallySingular_def {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    IsLocallySingular k M ↔
      isKLocallyPosSemidef k M ∧ ∀ s : Finset (Fin n), s.card = k → M.principalMinor s = 0 :=
  Iff.rfl

/-- An **NLS matrix** is a nonsingular $(n,k)$-locally singular matrix. -/
def IsNLS {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsLocallySingular k M ∧ IsUnit M.det

theorem isNLS_def {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    IsNLS k M ↔ IsLocallySingular k M ∧ IsUnit M.det :=
  Iff.rfl

/-- Diagonal congruence preserves `(n,k)`-local singularity. -/
theorem IsDiagonallyCongruent.isLocallySingular_iff {n k : ℕ}
    {M N : Matrix (Fin n) (Fin n) ℝ} (h : IsDiagonallyCongruent M N) :
    IsLocallySingular k M ↔ IsLocallySingular k N := by
  suffices hfwd : ∀ A B : Matrix (Fin n) (Fin n) ℝ,
      IsDiagonallyCongruent A B → IsLocallySingular k B → IsLocallySingular k A by
    exact ⟨hfwd N M h.symm, hfwd M N h⟩
  intro A B hAB ⟨hB_psd, hB_min⟩
  refine ⟨hAB.isKLocallyPosSemidef_iff.mpr hB_psd, fun s hs ↦ ?_⟩
  rcases hAB with ⟨d, _, rfl⟩
  rw [IsDiagonallyCongruent.principalMinor_eq rfl s, hB_min s hs, mul_zero]

/-- Diagonal congruence preserves the NLS property. -/
theorem IsDiagonallyCongruent.isNLS_iff {n k : ℕ}
    {M N : Matrix (Fin n) (Fin n) ℝ} (h : IsDiagonallyCongruent M N) :
    IsNLS k M ↔ IsNLS k N := by
  simp only [IsNLS, h.isLocallySingular_iff, h.isUnit_det_iff]

/-- Single-entry Schur complement $M \setminus \{i\}$ removing row/column $i$. -/
noncomputable def schurComp {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b ↦
    M (i.succAbove a) (i.succAbove b) - M (i.succAbove a) i * M i (i.succAbove b) / M i i

theorem schurComp_def {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) :
    schurComp M i = Matrix.of fun a b ↦
      M (i.succAbove a) (i.succAbove b) - M (i.succAbove a) i * M i (i.succAbove b) / M i i :=
  (rfl)

@[simp]
theorem schurComp_apply {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) (a b : Fin n) :
    schurComp M i a b =
      M (i.succAbove a) (i.succAbove b) - M (i.succAbove a) i * M i (i.succAbove b) / M i i :=
  (rfl)

/-- Symmetry is preserved by single-entry Schur complements. -/
theorem isHermitian_schurComp {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : M.IsHermitian) (i : Fin (n + 1)) : (schurComp M i).IsHermitian := by
  rw [isHermitian_iff_isSymm] at hM ⊢
  rw [IsSymm.ext_iff] at hM ⊢
  intro a b
  simp only [schurComp_apply]
  rw [hM (i.succAbove a) (i.succAbove b), hM (i.succAbove a) i, hM i (i.succAbove b)]
  ring

/-! ### 6. General Hyperbolic Polynomials, Quartic Predicates & Conjecture -/

/-- Univariate restriction $t \mapsto p(x + t v)$ of a multivariate polynomial $p$. -/
noncomputable def linePoly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x v : Fin n → ℝ) : ℝ[X] :=
  MvPolynomial.aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) p

theorem linePoly_def {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x v : Fin n → ℝ) :
    linePoly p x v =
      MvPolynomial.aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) p :=
  (rfl)

@[simp]
theorem eval_linePoly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x v : Fin n → ℝ) (t : ℝ) :
    (linePoly p x v).eval t = MvPolynomial.eval (x + t • v) p := by
  rw [linePoly_def]
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, eval_mul, hp, MvPolynomial.aeval_X,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- A homogeneous degree-$d$ polynomial $p$ is **hyperbolic** with respect to $v$ if $p(v) > 0$
and $t \mapsto p(x - t v)$ has only real roots (`Splits` over `ℝ`) for every $x \in \mathbb{R}^n$.
-/
def IsHyperbolicPoly {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ) (v : Fin n → ℝ) : Prop :=
  p.IsHomogeneous d ∧ 0 < MvPolynomial.eval v p ∧ ∀ x : Fin n → ℝ, (linePoly p x (-v)).Splits

theorem isHyperbolicPoly_def {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ) (v : Fin n → ℝ) :
    IsHyperbolicPoly d p v ↔
      p.IsHomogeneous d ∧ 0 < MvPolynomial.eval v p ∧ ∀ x : Fin n → ℝ, (linePoly p x (-v)).Splits :=
  Iff.rfl

/-- The closed hyperbolicity cone $H_v(p)$: closure of the connected component of
$\{x \in \mathbb{R}^n \mid p(x) \ne 0\}$ containing $v$. -/
noncomputable def hyperbolicityCone {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (v : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  closure (connectedComponentIn {x | MvPolynomial.eval x p ≠ 0} v)

theorem hyperbolicityCone_def {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (v : Fin n → ℝ) :
    hyperbolicityCone p v = closure (connectedComponentIn {x | MvPolynomial.eval x p ≠ 0} v) :=
  (rfl)

/-- A monic degree-4 polynomial $p = a_0 + a_1 x + a_2 x^2 + a_3 x^3 + x^4$ has **good roots**
if it is real-rooted with $a_0 < 0$, $a_2 = 0$, and $a_3 \le 0$. -/
def HasGoodRoots (p : ℝ[X]) : Prop :=
  p.Monic ∧ p.natDegree = 4 ∧ p.Splits ∧ p.coeff 0 < 0 ∧ p.coeff 2 = 0 ∧ p.coeff 3 ≤ 0

theorem hasGoodRoots_def (p : ℝ[X]) :
    HasGoodRoots p ↔
      p.Monic ∧ p.natDegree = 4 ∧ p.Splits ∧ p.coeff 0 < 0 ∧ p.coeff 2 = 0 ∧ p.coeff 3 ≤ 0 :=
  Iff.rfl

/-- The auxiliary quartic $q(x) = -\frac{a_0}{16} - \frac{a_1}{4} x + k x^2 + a_3 x^3 + x^4$. -/
noncomputable def almostNonnegAuxPoly (p : ℝ[X]) (k : ℝ) : ℝ[X] :=
  C (-p.coeff 0 / 16) + C (-p.coeff 1 / 4) * X + C k * X ^ 2 + C (p.coeff 3) * X ^ 3 + X ^ 4

theorem almostNonnegAuxPoly_def (p : ℝ[X]) (k : ℝ) :
    almostNonnegAuxPoly p k =
      C (-p.coeff 0 / 16) + C (-p.coeff 1 / 4) * X +
        C k * X ^ 2 + C (p.coeff 3) * X ^ 3 + X ^ 4 :=
  (rfl)

/-- A monic degree-4 polynomial $p$ is **almost-nonnegative rooted** if there exists
$k \in \mathbb{R}$ such that `almostNonnegAuxPoly p k` has only nonnegative real roots. -/
def IsAlmostNonnegativeRooted (p : ℝ[X]) : Prop :=
  p.Monic ∧ p.natDegree = 4 ∧
    ∃ k : ℝ, (almostNonnegAuxPoly p k).Splits ∧ ∀ r ∈ (almostNonnegAuxPoly p k).roots, 0 ≤ r

theorem isAlmostNonnegativeRooted_def (p : ℝ[X]) :
    IsAlmostNonnegativeRooted p ↔
      p.Monic ∧ p.natDegree = 4 ∧
        ∃ k : ℝ, (almostNonnegAuxPoly p k).Splits ∧ ∀ r ∈ (almostNonnegAuxPoly p k).roots, 0 ≤ r :=
  Iff.rfl

/-- Open boundary-realizability conjecture: every
$\lambda \in H(e_k^n)$ with $e_k^n(\lambda) = 0$ and at most one negative entry is a vector of
eigenvalues of $D G(n,k) D$ for some diagonal matrix $D$ ($2 \le k \le n$). Stated only as a
`Prop` definition and never assumed. -/
def BoundaryRealizabilityConjecture : Prop :=
  ∀ (n k : ℕ), 2 ≤ k → k ≤ n →
    ∀ v : Fin n → ℝ,
      v ∈ hyperbolicConeEsymm n k →
      MvPolynomial.eval v (MvPolynomial.esymm (Fin n) ℝ k) = 0 →
      #{i : Fin n | v i < 0} ≤ 1 →
      ∃ d : Fin n → ℝ, IsEigenvalueVec (Matrix.diagonal d * genMat n k * Matrix.diagonal d) v

/-! ### 7. Cauchy Interlacing & Jacobi Complementary Minors (Paper Section 4.2) -/

/-- **Cauchy's interlacing theorem** (`thm:Cauchy`): for any symmetric $n \times n$ matrix $A$
and $k \times k$ principal submatrix $A|_e$, the ascending eigenvalues satisfy
$\lambda_i(A) \le \lambda_i(A|_e) \le \lambda_{n - k + i}(A)$. -/
theorem cauchy_interlacing {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (e : Fin k ↪ Fin n) (i : Fin k) :
    hA.eigenvaluesInc (Fin.castLE (by simpa using Fintype.card_le_of_embedding e)
        (Fin.cast (Fintype.card_fin k).symm i)) ≤
      (hA.submatrix e).eigenvaluesInc (Fin.cast (Fintype.card_fin k).symm i) ∧
    (hA.submatrix e).eigenvaluesInc (Fin.cast (Fintype.card_fin k).symm i) ≤
      hA.eigenvaluesInc ⟨i.1 + (n - k), by
        have hk : k ≤ n := by simpa using Fintype.card_le_of_embedding e
        rw [Fintype.card_fin]
        omega⟩ := by
  have hint := Matrix.Interlaces.submatrix hA e
  refine ⟨?_, ?_⟩
  · simpa using hint.le_eigenvaluesInc (Fin.cast (Fintype.card_fin k).symm i)
  · have h2 := hint.eigenvaluesInc_le (Fin.cast (Fintype.card_fin k).symm i)
    refine h2.trans_eq (congr_arg hA.eigenvaluesInc (Fin.ext ?_))
    simp [Fintype.card_fin]

/-- **Jacobi's complementary minors formula** (`thm:compMinors`/`thm:jacobi`): for any invertible
$n \times n$ matrix $M$ and subset $S \subseteq [n]$,
$\det(M|_S) = \det(M) \det(M^{-1}|_{S^c})$. -/
theorem jacobi_complementary_minors {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (s : Finset (Fin n)) :
    M.principalMinor s = M.det * M⁻¹.principalMinor sᶜ := by
  have hjac := Matrix.det_mul_det_submatrix_adjugate M (I := s) (J := s) rfl rfl
  have hsign : (-1 : ℝ) ^ (∑ i ∈ s, (i : ℕ) + ∑ j ∈ s, (j : ℕ)) = 1 := by
    rw [← two_mul, pow_mul]
    simp
  rw [hsign, one_mul] at hjac
  have hsub_s : (M.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)).det =
      M.principalMinor s := by
    rw [Matrix.principalMinor_def]
    let φ : s ≃ Fin s.card := (s.orderIsoOfFin rfl).symm.toEquiv
    have hmat : M.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl) =
        (M.submatrix Subtype.val Subtype.val).reindex φ φ := by
      ext a b
      simp [φ, Matrix.reindex_apply, Equiv.symm_symm]
    rw [hmat, Matrix.det_reindex_self]
  let sc : Finset (Fin n) := sᶜ
  have hsc_card : sc.card = n - s.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hsub_sc : ((M.adjugate).submatrix
      (sc.orderEmbOfFin hsc_card) (sc.orderEmbOfFin hsc_card)).det =
      (M.adjugate).principalMinor sc := by
    rw [Matrix.principalMinor_def]
    let ψ : sc ≃ Fin (n - s.card) := (sc.orderIsoOfFin hsc_card).symm.toEquiv
    have hmat : (M.adjugate).submatrix (sc.orderEmbOfFin hsc_card) (sc.orderEmbOfFin hsc_card) =
        ((M.adjugate).submatrix Subtype.val Subtype.val).reindex ψ ψ := by
      ext a b
      simp [ψ, Matrix.reindex_apply, Equiv.symm_symm]
    rw [hmat, Matrix.det_reindex_self]
  have hadj : M.adjugate = M.det • M⁻¹ := by
    rw [Matrix.inv_def]
    simp only [Ring.inverse_eq_inv]
    rw [smul_smul, mul_inv_cancel₀ hM.ne_zero, one_smul]
  rw [hsub_s, hsub_sc, hadj, Matrix.principalMinor_smul, hsc_card] at hjac
  have hdet_pow : M.det ^ (n - s.card) ≠ 0 := pow_ne_zero _ hM.ne_zero
  have heq : M.det ^ (n - s.card) * (M.det * M⁻¹.principalMinor sc) =
      M.det ^ (n - s.card) * M.principalMinor s := by
    linear_combination hjac
  exact (mul_left_cancel₀ hdet_pow heq).symm

end Papers.arxiv_2012_04031
