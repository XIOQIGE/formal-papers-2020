/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Fasondini, Sheehan Olver, Yuan Xu,
   "Orthogonal Polynomials on Planar Cubic Curves", arXiv:2011.10884v1,
   https://arxiv.org/abs/2011.10884v1, DOI: https://doi.org/10.1007/s10208-021-09540-w. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2011_10884.OrthogonalBasis

/-!
# Jacobi Operators and Three-Term Recurrences on Planar Cubic Curves

Formalizes Section 2.4 (lines 773–827) of Fasondini, Olver, and Xu,
*Orthogonal polynomials on planar cubic curves*
(`paper_OPs_cubic.tex`): the orthonormal basis
`\wh Y_{n, i} = Y_{n, i} / \sqrt{H_{n, i}}`, the block Jacobi matrices `A_{n, 1}`, `B_{n, 1}`,
`A_{n, 2}`, `B_{n, 2}`, symmetry of the diagonal blocks `B_{n, i}`, the two-variable three-term
recurrences (Eqs. (2.12)–(2.13)) for multiplication by `x` and `y` in `CoordinateRing φ`,
all twelve structural sparsity patterns displayed on lines 800–818, and the explicit row-2
recurrence example on line 823.

## Main declarations

- **Orthonormal basis & multiplication self-adjointness**:
  `curveOrthonormalBasis`, `curveInner_curveOrthonormalBasis_eq`,
  `curveOrthonormalBasis_mem_polySubspace`, `eq_sum_curveOrthonormalBasis_of_mem_polySubspace`,
  `curveInner_mul_left`, `mul_mem_polySubspace`, `x_mul_mem_polySubspace`,
  `y_mul_mem_polySubspace`.
- **Jacobi block matrices & three-term recurrences (`eq:xrec`, `eq:yrec`)**:
  `jacobiA1`, `jacobiB1`, `jacobiA2`, `jacobiB2`, `jacobiB1_transpose`, `jacobiB2_transpose`,
  `x_mul_curveOrthonormalBasis_zero`, `x_mul_curveOrthonormalBasis_succ`,
  `y_mul_curveOrthonormalBasis_zero`, `y_mul_curveOrthonormalBasis_succ`.
- **Sparsity patterns (lines 800–818) & row-2 example (line 823)**:
  `jacobiA1_one_eq_zero`, `jacobiA1_even_eq_zero`, `jacobiA1_odd_eq_zero`,
  `jacobiB1_one_eq_zero`, `jacobiB1_even_eq_zero`, `jacobiB1_odd_eq_zero`,
  `jacobiA2_one_eq_zero`, `jacobiA2_even_eq_zero`, `jacobiA2_odd_eq_zero`,
  `jacobiB2_one_eq_zero`, `jacobiB2_even_eq_zero`, `jacobiB2_odd_eq_zero`,
  `x_mul_curveOrthonormalBasis_even_one`, `jacobi_line823_transpose_erratum_counterexample`.

## Source correspondence

- `paper_OPs_cubic.tex` §2.4 (Eq. (2.12), Eq. (2.13), lines 773–797):
  `curveOrthonormalBasis`, `jacobiA1`, `jacobiB1`, `jacobiA2`, `jacobiB2`,
  `jacobiB1_transpose`, `jacobiB2_transpose`, `x_mul_curveOrthonormalBasis_succ`,
  `y_mul_curveOrthonormalBasis_succ`.
- `paper_OPs_cubic.tex` §2.4 (lines 800–818): `jacobiA1_one_eq_zero` through
  `jacobiB2_odd_eq_zero`.
- `paper_OPs_cubic.tex` §2.4 (lines 822–824): `x_mul_curveOrthonormalBasis_even_one`,
  `jacobi_line823_transpose_erratum_counterexample`.

## Formalization notes

- Line 789 prints "$B_{n,0}$ is a real number", referring to the $1 \times 1$ scalar blocks
  $B_{0, i}$ ($i \in \{1, 2\}$) where $n \ge 0$ is the degree index and $i \in \{1, 2\}$ indexes
  multiplication by $x$ or $y$.
- **Missing transpose on $A_{2m-1, 1}$ (`line 823`)**: Line 823 writes
  `x \wh Y_{2m,2} = (B_{2m,1})_{2,1} \wh Y_{2m,1} + (B_{2m,1})_{2,2} \wh Y_{2m,2}`
  `+ (A_{2m-1,1})_{2,1} \wh Y_{2m-1,1}`,
  omitting the transpose on $A_{2m-1,1}$ from Eq. (2.12): the true coefficient of
  $\wh Y_{2m-1,1}$ is $(A_{2m-1,1}^t)_{2,1} = (A_{2m-1,1})_{1,2} \neq 0$, whereas
  $(A_{2m-1,1})_{2,1} = 0$ (`x_mul_curveOrthonormalBasis_even_one`,
  `jacobi_line823_transpose_erratum_counterexample`).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped Matrix

namespace Papers.arxiv_2011_10884

/-! ### Section 1: Orthonormal Basis and Multiplication in `CoordinateRing φ` -/

section OrthonormalBasisAPI

/-- Orthonormal basis elements `\wh Y_{n, i} = Y_{n, i} / \sqrt{H_{n, i}}` (`line 774`). -/
def curveOrthonormalBasis (φ : ℝ[X]) (p q : ℕ → ℝ[X]) (hp hq : ℕ → ℝ)
    (n : ℕ) (i : Fin (orthSpaceDim n)) : CoordinateRing φ :=
  (Real.sqrt (curveOrthNormSq hp hq n i))⁻¹ • curveOrthBasis φ p q n i

/-- Definitional unfolding of `curveOrthonormalBasis`. -/
theorem curveOrthonormalBasis_def (φ : ℝ[X]) (p q : ℕ → ℝ[X]) (hp hq : ℕ → ℝ)
    (n : ℕ) (i : Fin (orthSpaceDim n)) :
    curveOrthonormalBasis φ p q hp hq n i =
      (Real.sqrt (curveOrthNormSq hp hq n i))⁻¹ • curveOrthBasis φ p q n i := rfl

/-- Orthonormality `⟨\wh Y_{n, i}, \wh Y_{n', i'}⟩_{γ, w} = δ_{(n, i), (n', i')}` (`line 774`). -/
theorem curveInner_curveOrthonormalBasis_eq {φ : ℝ[X]} {μ : Measure ℝ} {p q : ℕ → ℝ[X]}
    {hp hq : ℕ → ℝ} (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0)
    (n n' : ℕ) (i : Fin (orthSpaceDim n)) (i' : Fin (orthSpaceDim n')) :
    curveInner φ μ (curveOrthonormalBasis φ p q hp hq n i)
        (curveOrthonormalBasis φ p q hp hq n' i') =
      if n = n' ∧ (i : ℕ) = (i' : ℕ) then 1 else 0 := by
  rw [curveOrthonormalBasis_def, curveOrthonormalBasis_def,
    curveInner_smul_left, curveInner_smul_right,
    curveInner_curveOrthBasis_eq hOp hOq hsupp n n' i i']
  by_cases h : n = n' ∧ (i : ℕ) = (i' : ℕ)
  · simp only [h]
    have hpos := curveOrthNormSq_pos hOp hOq n i
    obtain ⟨rfl, hi⟩ := h
    have hfin : i = i' := Fin.ext hi
    subst hfin
    calc (Real.sqrt (curveOrthNormSq hp hq n i))⁻¹ *
          ((Real.sqrt (curveOrthNormSq hp hq n i))⁻¹ * curveOrthNormSq hp hq n i)
        = (Real.sqrt (curveOrthNormSq hp hq n i) * Real.sqrt (curveOrthNormSq hp hq n i))⁻¹ *
            curveOrthNormSq hp hq n i := by ring
      _ = (curveOrthNormSq hp hq n i)⁻¹ * curveOrthNormSq hp hq n i := by
          rw [Real.mul_self_sqrt hpos.le]
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  · simp only [h, ↓reduceIte, mul_zero]

/-- Every orthonormal basis element `\wh Y_{n, i}` belongs to `polySubspace φ n`. -/
theorem curveOrthonormalBasis_mem_polySubspace {φ : ℝ[X]} (hdeg : φ.natDegree = 3)
    {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq)
    (n : ℕ) (i : Fin (orthSpaceDim n)) :
    curveOrthonormalBasis φ p q hp hq n i ∈ polySubspace φ n :=
  Submodule.smul_mem _ _ (curveOrthBasis_mem_polySubspace hdeg hOp hOq n i)

/-- Orthogonality of `\wh Y_{n, i}` to `polySubspace φ m` whenever `m < n`. -/
theorem curveInner_eq_zero_of_mem_polySubspace_of_lt {φ : ℝ[X]} (hdeg : φ.natDegree = 3)
    {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) {m n : ℕ} (hmn : m < n)
    {g : CoordinateRing φ} (hg : g ∈ polySubspace φ m) (i : Fin (orthSpaceDim n)) :
    curveInner φ μ g (curveOrthonormalBasis φ p q hp hq n i) = 0 :=
  curveInner_eq_zero_of_mem_polySubspace_of_mem_curveOrthSubspace hdeg hOp hOq hsupp hmn hg
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

/-- Orthonormal basis expansion of any `f ∈ polySubspace φ n`. -/
theorem eq_sum_curveOrthonormalBasis_of_mem_polySubspace {φ : ℝ[X]} (hdeg : φ.natDegree = 3)
    {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) {n : ℕ} {f : CoordinateRing φ}
    (hf : f ∈ polySubspace φ n) :
    f = ∑ k ∈ Finset.range (n + 1), ∑ i : Fin (orthSpaceDim k),
      curveInner φ μ f (curveOrthonormalBasis φ p q hp hq k i) •
        curveOrthonormalBasis φ p q hp hq k i := by
  conv_lhs => rw [eq_sum_curveOrthBasis_of_mem_polySubspace hdeg hOp hOq hsupp hf]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos := curveOrthNormSq_pos hOp hOq k i
  rw [curveOrthonormalBasis_def, curveInner_smul_right, smul_smul, div_eq_mul_inv]
  congr 1
  calc curveInner φ μ f (curveOrthBasis φ p q k i) * (curveOrthNormSq hp hq k i)⁻¹
      = curveInner φ μ f (curveOrthBasis φ p q k i) *
          (Real.sqrt (curveOrthNormSq hp hq k i) * Real.sqrt (curveOrthNormSq hp hq k i))⁻¹ := by
        rw [Real.mul_self_sqrt hpos.le]
    _ = (Real.sqrt (curveOrthNormSq hp hq k i))⁻¹ * curveInner φ μ f (curveOrthBasis φ p q k i) *
          (Real.sqrt (curveOrthNormSq hp hq k i))⁻¹ := by ring

/-- Multiplication in `CoordinateRing φ` is self-adjoint with respect to `curveInner φ μ`
whenever `μ` is supported on `nonnegDomain φ`. -/
theorem curveInner_mul_left {φ : ℝ[X]} {μ : Measure ℝ}
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) (a f g : CoordinateRing φ) :
    curveInner φ μ (a * f) g = curveInner φ μ f (a * g) := by
  rw [curveInner_def, curveInner_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr (curveMeasure_compl_locus_eq_zero hsupp)] with pt hpt
  rw [curveEval_eq_evalPoint φ hpt, curveEval_eq_evalPoint φ hpt,
    curveEval_eq_evalPoint φ hpt, curveEval_eq_evalPoint φ hpt, map_mul, map_mul]
  ring

/-- Product of `a ∈ polySubspace φ m` and `f ∈ polySubspace φ n` lies in
`polySubspace φ (m + n)`. -/
theorem mul_mem_polySubspace {R : Type*} [CommRing R] {φ : R[X]} {m n : ℕ}
    {a f : CoordinateRing φ} (ha : a ∈ polySubspace φ m) (hf : f ∈ polySubspace φ n) :
    a * f ∈ polySubspace φ (m + n) := by
  rw [polySubspace_def] at ha hf ⊢
  obtain ⟨P, hP, rfl⟩ := ha
  obtain ⟨Q, hQ, rfl⟩ := hf
  refine ⟨P * Q, ?_, by simp⟩
  simp only [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree] at hP hQ ⊢
  exact (MvPolynomial.totalDegree_mul P Q).trans (add_le_add hP hQ)

/-- `x φ ∈ polySubspace φ 1`. -/
theorem x_mem_polySubspace_one {R : Type*} [CommRing R] (φ : R[X]) :
    x φ ∈ polySubspace φ 1 := by
  rw [polySubspace_def]
  refine ⟨MvPolynomial.X 0, ?_, mvToCoordinateRing_X_zero φ⟩
  simp only [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree]
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) 0,
      MvPolynomial.totalDegree_zero]
    exact zero_le_one
  · exact (MvPolynomial.totalDegree_X 0).le

/-- `y φ ∈ polySubspace φ 1`. -/
theorem y_mem_polySubspace_one {R : Type*} [CommRing R] (φ : R[X]) :
    y φ ∈ polySubspace φ 1 := by
  rw [polySubspace_def]
  refine ⟨MvPolynomial.X 1, ?_, mvToCoordinateRing_X_one φ⟩
  simp only [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree]
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) 0,
      MvPolynomial.totalDegree_zero]
    exact zero_le_one
  · exact (MvPolynomial.totalDegree_X 1).le

/-- `f ∈ polySubspace φ n → x φ * f ∈ polySubspace φ (n + 1)`. -/
theorem x_mul_mem_polySubspace {R : Type*} [CommRing R] {φ : R[X]} {n : ℕ}
    {f : CoordinateRing φ} (hf : f ∈ polySubspace φ n) :
    x φ * f ∈ polySubspace φ (n + 1) :=
  add_comm 1 n ▸ mul_mem_polySubspace (x_mem_polySubspace_one φ) hf

/-- `f ∈ polySubspace φ n → y φ * f ∈ polySubspace φ (n + 1)`. -/
theorem y_mul_mem_polySubspace {R : Type*} [CommRing R] {φ : R[X]} {n : ℕ}
    {f : CoordinateRing φ} (hf : f ∈ polySubspace φ n) :
    y φ * f ∈ polySubspace φ (n + 1) :=
  add_comm 1 n ▸ mul_mem_polySubspace (y_mem_polySubspace_one φ) hf

end OrthonormalBasisAPI

/-! ### Section 2: Jacobi Block Matrices and Three-Term Recurrences (`eq:xrec`, `eq:yrec`) -/

section JacobiRecurrence

/-- Off-diagonal Jacobi block `A_{n, 1} = ⟨x \wh Y_n \wh Y_{n+1}^t⟩_{γ, w}` (`line 795`). -/
def jacobiA1 (φ : ℝ[X]) (μ : Measure ℝ) (p q : ℕ → ℝ[X]) (hp hq : ℕ → ℝ) (n : ℕ) :
    Matrix (Fin (orthSpaceDim n)) (Fin (orthSpaceDim (n + 1))) ℝ :=
  Matrix.of fun i j ↦
    curveInner φ μ (x φ * curveOrthonormalBasis φ p q hp hq n i)
      (curveOrthonormalBasis φ p q hp hq (n + 1) j)

/-- Definitional unfolding of `jacobiA1`. -/
theorem jacobiA1_def (φ : ℝ[X]) (μ : Measure ℝ) (p q : ℕ → ℝ[X]) (hp hq : ℕ → ℝ) (n : ℕ) :
    jacobiA1 φ μ p q hp hq n =
      Matrix.of fun i j ↦
        curveInner φ μ (x φ * curveOrthonormalBasis φ p q hp hq n i)
          (curveOrthonormalBasis φ p q hp hq (n + 1) j) := rfl

/-- Diagonal Jacobi block `B_{n, 1} = ⟨x \wh Y_n \wh Y_n^t⟩_{γ, w}` (`line 795`). -/
def jacobiB1 (φ : ℝ[X]) (μ : Measure ℝ) (p q : ℕ → ℝ[X]) (hp hq : ℕ → ℝ) (n : ℕ) :
    Matrix (Fin (orthSpaceDim n)) (Fin (orthSpaceDim n)) ℝ :=
  Matrix.of fun i j ↦
    curveInner φ μ (x φ * curveOrthonormalBasis φ p q hp hq n i)
      (curveOrthonormalBasis φ p q hp hq n j)

/-- Definitional unfolding of `jacobiB1`. -/
theorem jacobiB1_def (φ : ℝ[X]) (μ : Measure ℝ) (p q : ℕ → ℝ[X]) (hp hq : ℕ → ℝ) (n : ℕ) :
    jacobiB1 φ μ p q hp hq n =
      Matrix.of fun i j ↦
        curveInner φ μ (x φ * curveOrthonormalBasis φ p q hp hq n i)
          (curveOrthonormalBasis φ p q hp hq n j) := rfl

/-- Off-diagonal Jacobi block `A_{n, 2} = ⟨y \wh Y_n \wh Y_{n+1}^t⟩_{γ, w}` (`line 795`). -/
def jacobiA2 (φ : ℝ[X]) (μ : Measure ℝ) (p q : ℕ → ℝ[X]) (hp hq : ℕ → ℝ) (n : ℕ) :
    Matrix (Fin (orthSpaceDim n)) (Fin (orthSpaceDim (n + 1))) ℝ :=
  Matrix.of fun i j ↦
    curveInner φ μ (y φ * curveOrthonormalBasis φ p q hp hq n i)
      (curveOrthonormalBasis φ p q hp hq (n + 1) j)

/-- Definitional unfolding of `jacobiA2`. -/
theorem jacobiA2_def (φ : ℝ[X]) (μ : Measure ℝ) (p q : ℕ → ℝ[X]) (hp hq : ℕ → ℝ) (n : ℕ) :
    jacobiA2 φ μ p q hp hq n =
      Matrix.of fun i j ↦
        curveInner φ μ (y φ * curveOrthonormalBasis φ p q hp hq n i)
          (curveOrthonormalBasis φ p q hp hq (n + 1) j) := rfl

/-- Diagonal Jacobi block `B_{n, 2} = ⟨y \wh Y_n \wh Y_n^t⟩_{γ, w}` (`line 795`). -/
def jacobiB2 (φ : ℝ[X]) (μ : Measure ℝ) (p q : ℕ → ℝ[X]) (hp hq : ℕ → ℝ) (n : ℕ) :
    Matrix (Fin (orthSpaceDim n)) (Fin (orthSpaceDim n)) ℝ :=
  Matrix.of fun i j ↦
    curveInner φ μ (y φ * curveOrthonormalBasis φ p q hp hq n i)
      (curveOrthonormalBasis φ p q hp hq n j)

/-- Definitional unfolding of `jacobiB2`. -/
theorem jacobiB2_def (φ : ℝ[X]) (μ : Measure ℝ) (p q : ℕ → ℝ[X]) (hp hq : ℕ → ℝ) (n : ℕ) :
    jacobiB2 φ μ p q hp hq n =
      Matrix.of fun i j ↦
        curveInner φ μ (y φ * curveOrthonormalBasis φ p q hp hq n i)
          (curveOrthonormalBasis φ p q hp hq n j) := rfl

/-- Symmetry `B_{n, 1}ᵀ = B_{n, 1}`. -/
theorem jacobiB1_transpose {φ : ℝ[X]} {μ : Measure ℝ} (hsupp : μ (nonnegDomain φ)ᶜ = 0)
    (p q : ℕ → ℝ[X]) (hp hq : ℕ → ℝ) (n : ℕ) :
    (jacobiB1 φ μ p q hp hq n)ᵀ = jacobiB1 φ μ p q hp hq n := by
  ext i j
  simp only [Matrix.transpose_apply, jacobiB1_def, Matrix.of_apply]
  rw [curveInner_mul_left hsupp, curveInner_comm]

/-- Symmetry `B_{n, 2}ᵀ = B_{n, 2}`. -/
theorem jacobiB2_transpose {φ : ℝ[X]} {μ : Measure ℝ} (hsupp : μ (nonnegDomain φ)ᶜ = 0)
    (p q : ℕ → ℝ[X]) (hp hq : ℕ → ℝ) (n : ℕ) :
    (jacobiB2 φ μ p q hp hq n)ᵀ = jacobiB2 φ μ p q hp hq n := by
  ext i j
  simp only [Matrix.transpose_apply, jacobiB2_def, Matrix.of_apply]
  rw [curveInner_mul_left hsupp, curveInner_comm]

private lemma mul_curveOrthonormalBasis_zero {φ : ℝ[X]} (hdeg : φ.natDegree = 3)
    {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) {a : CoordinateRing φ} (ha : a ∈ polySubspace φ 1)
    (i : Fin (orthSpaceDim 0)) :
    a * curveOrthonormalBasis φ p q hp hq 0 i =
      ∑ j : Fin (orthSpaceDim 1),
        curveInner φ μ (a * curveOrthonormalBasis φ p q hp hq 0 i)
          (curveOrthonormalBasis φ p q hp hq 1 j) • curveOrthonormalBasis φ p q hp hq 1 j +
      ∑ j : Fin (orthSpaceDim 0),
        curveInner φ μ (a * curveOrthonormalBasis φ p q hp hq 0 i)
          (curveOrthonormalBasis φ p q hp hq 0 j) • curveOrthonormalBasis φ p q hp hq 0 j := by
  have hmem : a * curveOrthonormalBasis φ p q hp hq 0 i ∈ polySubspace φ (1 + 0) :=
    mul_mem_polySubspace ha (curveOrthonormalBasis_mem_polySubspace hdeg hOp hOq 0 i)
  rw [add_zero] at hmem
  conv_lhs => rw [eq_sum_curveOrthonormalBasis_of_mem_polySubspace hdeg hOp hOq hsupp hmem]
  rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  abel

private lemma mul_curveOrthonormalBasis_succ {φ : ℝ[X]} (hdeg : φ.natDegree = 3)
    {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) {a : CoordinateRing φ} (ha : a ∈ polySubspace φ 1)
    (m : ℕ) (i : Fin (orthSpaceDim (m + 1))) :
    a * curveOrthonormalBasis φ p q hp hq (m + 1) i =
      ∑ j : Fin (orthSpaceDim (m + 2)),
        curveInner φ μ (a * curveOrthonormalBasis φ p q hp hq (m + 1) i)
          (curveOrthonormalBasis φ p q hp hq (m + 2) j) •
          curveOrthonormalBasis φ p q hp hq (m + 2) j +
      ∑ j : Fin (orthSpaceDim (m + 1)),
        curveInner φ μ (a * curveOrthonormalBasis φ p q hp hq (m + 1) i)
          (curveOrthonormalBasis φ p q hp hq (m + 1) j) •
          curveOrthonormalBasis φ p q hp hq (m + 1) j +
      ∑ j : Fin (orthSpaceDim m),
        curveInner φ μ (a * curveOrthonormalBasis φ p q hp hq m j)
          (curveOrthonormalBasis φ p q hp hq (m + 1) i) •
          curveOrthonormalBasis φ p q hp hq m j := by
  have hmem : a * curveOrthonormalBasis φ p q hp hq (m + 1) i ∈ polySubspace φ (m + 2) := by
    have h :=
      mul_mem_polySubspace ha (curveOrthonormalBasis_mem_polySubspace hdeg hOp hOq (m + 1) i)
    rwa [add_comm 1 (m + 1)] at h
  conv_lhs => rw [eq_sum_curveOrthonormalBasis_of_mem_polySubspace hdeg hOp hOq hsupp hmem]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have hlow : ∑ k ∈ Finset.range m, ∑ j : Fin (orthSpaceDim k),
      curveInner φ μ (a * curveOrthonormalBasis φ p q hp hq (m + 1) i)
        (curveOrthonormalBasis φ p q hp hq k j) • curveOrthonormalBasis φ p q hp hq k j = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hk_lt : k + 1 < m + 1 := Nat.add_lt_add_right (Finset.mem_range.mp hk) 1
    have hkj_mem : a * curveOrthonormalBasis φ p q hp hq k j ∈ polySubspace φ (k + 1) := by
      have h := mul_mem_polySubspace ha (curveOrthonormalBasis_mem_polySubspace hdeg hOp hOq k j)
      rwa [add_comm 1 k] at h
    rw [curveInner_mul_left hsupp, curveInner_comm,
      curveInner_eq_zero_of_mem_polySubspace_of_lt hdeg hOp hOq hsupp hk_lt hkj_mem i, zero_smul]
  rw [hlow, zero_add]
  have hprev : ∑ j : Fin (orthSpaceDim m),
      curveInner φ μ (a * curveOrthonormalBasis φ p q hp hq (m + 1) i)
        (curveOrthonormalBasis φ p q hp hq m j) • curveOrthonormalBasis φ p q hp hq m j =
      ∑ j : Fin (orthSpaceDim m),
        curveInner φ μ (a * curveOrthonormalBasis φ p q hp hq m j)
          (curveOrthonormalBasis φ p q hp hq (m + 1) i) •
          curveOrthonormalBasis φ p q hp hq m j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [curveInner_mul_left hsupp, curveInner_comm]
  rw [hprev]
  abel

/-- **Three-term recurrence `eq:xrec` (`n = 0`)**:
`x \wh Y_0 = A_{0, 1} \wh Y_1 + B_{0, 1} \wh Y_0`. -/
theorem x_mul_curveOrthonormalBasis_zero {φ : ℝ[X]} (hdeg : φ.natDegree = 3)
    {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) (i : Fin (orthSpaceDim 0)) :
    x φ * curveOrthonormalBasis φ p q hp hq 0 i =
      ∑ j : Fin (orthSpaceDim 1),
        jacobiA1 φ μ p q hp hq 0 i j • curveOrthonormalBasis φ p q hp hq 1 j +
      ∑ j : Fin (orthSpaceDim 0),
        jacobiB1 φ μ p q hp hq 0 i j • curveOrthonormalBasis φ p q hp hq 0 j :=
  mul_curveOrthonormalBasis_zero hdeg hOp hOq hsupp (x_mem_polySubspace_one φ) i

/-- **Three-term recurrence `eq:xrec` (`n = m + 1`)**:
`x \wh Y_{m+1} = A_{m+1, 1} \wh Y_{m+2} + B_{m+1, 1} \wh Y_{m+1} + A_{m, 1}^t \wh Y_m`. -/
theorem x_mul_curveOrthonormalBasis_succ {φ : ℝ[X]} (hdeg : φ.natDegree = 3)
    {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) (m : ℕ) (i : Fin (orthSpaceDim (m + 1))) :
    x φ * curveOrthonormalBasis φ p q hp hq (m + 1) i =
      ∑ j : Fin (orthSpaceDim (m + 2)),
        jacobiA1 φ μ p q hp hq (m + 1) i j • curveOrthonormalBasis φ p q hp hq (m + 2) j +
      ∑ j : Fin (orthSpaceDim (m + 1)),
        jacobiB1 φ μ p q hp hq (m + 1) i j • curveOrthonormalBasis φ p q hp hq (m + 1) j +
      ∑ j : Fin (orthSpaceDim m),
        (jacobiA1 φ μ p q hp hq m)ᵀ i j • curveOrthonormalBasis φ p q hp hq m j :=
  mul_curveOrthonormalBasis_succ hdeg hOp hOq hsupp (x_mem_polySubspace_one φ) m i

/-- **Three-term recurrence `eq:yrec` (`n = 0`)**:
`y \wh Y_0 = A_{0, 2} \wh Y_1 + B_{0, 2} \wh Y_0`. -/
theorem y_mul_curveOrthonormalBasis_zero {φ : ℝ[X]} (hdeg : φ.natDegree = 3)
    {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) (i : Fin (orthSpaceDim 0)) :
    y φ * curveOrthonormalBasis φ p q hp hq 0 i =
      ∑ j : Fin (orthSpaceDim 1),
        jacobiA2 φ μ p q hp hq 0 i j • curveOrthonormalBasis φ p q hp hq 1 j +
      ∑ j : Fin (orthSpaceDim 0),
        jacobiB2 φ μ p q hp hq 0 i j • curveOrthonormalBasis φ p q hp hq 0 j :=
  mul_curveOrthonormalBasis_zero hdeg hOp hOq hsupp (y_mem_polySubspace_one φ) i

/-- **Three-term recurrence `eq:yrec` (`n = m + 1`)**:
`y \wh Y_{m+1} = A_{m+1, 2} \wh Y_{m+2} + B_{m+1, 2} \wh Y_{m+1} + A_{m, 2}^t \wh Y_m`. -/
theorem y_mul_curveOrthonormalBasis_succ {φ : ℝ[X]} (hdeg : φ.natDegree = 3)
    {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) (m : ℕ) (i : Fin (orthSpaceDim (m + 1))) :
    y φ * curveOrthonormalBasis φ p q hp hq (m + 1) i =
      ∑ j : Fin (orthSpaceDim (m + 2)),
        jacobiA2 φ μ p q hp hq (m + 1) i j • curveOrthonormalBasis φ p q hp hq (m + 2) j +
      ∑ j : Fin (orthSpaceDim (m + 1)),
        jacobiB2 φ μ p q hp hq (m + 1) i j • curveOrthonormalBasis φ p q hp hq (m + 1) j +
      ∑ j : Fin (orthSpaceDim m),
        (jacobiA2 φ μ p q hp hq m)ᵀ i j • curveOrthonormalBasis φ p q hp hq m j :=
  mul_curveOrthonormalBasis_succ hdeg hOp hOq hsupp (y_mem_polySubspace_one φ) m i

end JacobiRecurrence

/-! ### Section 3: Structural Block Sparsity Patterns (lines 800–818) & Row-2 Example (line 823) -/

section SparsityPatterns

private lemma integral_eval_mul_ortho_eq_zero {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) {r : ℝ[X]} {b : ℕ} (hr : r.natDegree < b) :
    ∫ x, r.eval x * (p b).eval x ∂μ = 0 := by
  rcases b with _ | d
  · omega
  · obtain ⟨c, hc⟩ := hO.exists_sum_eq r d (by omega)
    have hfun : (fun x ↦ r.eval x * (p (d + 1)).eval x) =
        fun x ↦ ∑ k ∈ Finset.range (d + 1), c k * ((p k).eval x * (p (d + 1)).eval x) := by
      ext x; conv_lhs => rw [hc]; rw [eval_finsetSum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [eval_mul, eval_C]; ring
    rw [hfun, integral_finsetSum _ fun k _ ↦
      (hO.integrable_eval_mul (p k) (p (d + 1))).const_mul (c k)]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [integral_const_mul,
        hO.integral_mul_eq_zero (by have := Finset.mem_range.mp hk; omega), mul_zero]

private lemma curveInner_x_mul_even_even_eq_zero {φ : ℝ[X]} {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    {hp : ℕ → ℝ} (hOp : IsOrthogonalPolyMeasure μ p hp) {a b : ℕ}
    (hab : a + 1 < b ∨ b + 1 < a) :
    curveInner φ μ (x φ * algebraMap ℝ[X] (CoordinateRing φ) (p a))
      (algebraMap ℝ[X] (CoordinateRing φ) (p b)) = 0 := by
  rw [x_def, ← map_mul, curveInner_algebraMap_eq]
  rcases hab with hlt | hgt
  · have hdeg : (X * p a).natDegree < b :=
      (natDegree_mul_le.trans (by rw [natDegree_X, hOp.natDegree_eq a])).trans_lt (by omega)
    rw [integral_eval_mul_ortho_eq_zero hOp hdeg, mul_zero]
  · have hswap : (fun t : ℝ ↦ (X * p a).eval t * (p b).eval t) =
        fun t ↦ (X * p b).eval t * (p a).eval t := by
      ext t; simp only [eval_mul, eval_X]; ring
    have hdeg : (X * p b).natDegree < a :=
      (natDegree_mul_le.trans (by rw [natDegree_X, hOp.natDegree_eq b])).trans_lt (by omega)
    rw [hswap, integral_eval_mul_ortho_eq_zero hOp hdeg, mul_zero]

private lemma curveInner_x_mul_odd_odd_eq_zero {φ : ℝ[X]} {μ : Measure ℝ} {q : ℕ → ℝ[X]}
    {hq : ℕ → ℝ} (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) {a b : ℕ} (hab : a + 1 < b ∨ b + 1 < a) :
    curveInner φ μ (x φ * (algebraMap ℝ[X] (CoordinateRing φ) (q a) * y φ))
      (algebraMap ℝ[X] (CoordinateRing φ) (q b) * y φ) = 0 := by
  rw [x_def, ← mul_assoc, ← map_mul, curveInner_algebraMap_mul_y_eq hsupp]
  rcases hab with hlt | hgt
  · have hdeg : (X * q a).natDegree < b :=
      (natDegree_mul_le.trans (by rw [natDegree_X, hOq.natDegree_eq a])).trans_lt (by omega)
    rw [integral_eval_mul_ortho_eq_zero hOq hdeg, mul_zero]
  · have hswap : (fun t : ℝ ↦ (X * q a).eval t * (q b).eval t) =
        fun t ↦ (X * q b).eval t * (q a).eval t := by
      ext t; simp only [eval_mul, eval_X]; ring
    have hdeg : (X * q b).natDegree < a :=
      (natDegree_mul_le.trans (by rw [natDegree_X, hOq.natDegree_eq b])).trans_lt (by omega)
    rw [hswap, integral_eval_mul_ortho_eq_zero hOq hdeg, mul_zero]

private lemma curveInner_x_mul_even_odd_eq_zero (φ : ℝ[X]) (μ : Measure ℝ) (r s : ℝ[X]) :
    curveInner φ μ (x φ * algebraMap ℝ[X] (CoordinateRing φ) r)
      (algebraMap ℝ[X] (CoordinateRing φ) s * y φ) = 0 := by
  rw [x_def, ← map_mul, curveInner_algebraMap_mul_y_eq_zero]

private lemma curveInner_x_mul_odd_even_eq_zero {φ : ℝ[X]} {μ : Measure ℝ}
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) (r s : ℝ[X]) :
    curveInner φ μ (x φ * (algebraMap ℝ[X] (CoordinateRing φ) r * y φ))
      (algebraMap ℝ[X] (CoordinateRing φ) s) = 0 := by
  rw [curveInner_mul_left hsupp, curveInner_comm, curveInner_x_mul_even_odd_eq_zero]

private lemma curveInner_y_mul_even_even_eq_zero (φ : ℝ[X]) (μ : Measure ℝ) (r s : ℝ[X]) :
    curveInner φ μ (y φ * algebraMap ℝ[X] (CoordinateRing φ) r)
      (algebraMap ℝ[X] (CoordinateRing φ) s) = 0 := by
  rw [mul_comm (y φ), curveInner_comm, curveInner_algebraMap_mul_y_eq_zero]

private lemma curveInner_y_mul_odd_odd_eq_zero (φ : ℝ[X]) (μ : Measure ℝ) (r s : ℝ[X]) :
    curveInner φ μ (y φ * (algebraMap ℝ[X] (CoordinateRing φ) r * y φ))
      (algebraMap ℝ[X] (CoordinateRing φ) s * y φ) = 0 := by
  have h : y φ * (algebraMap ℝ[X] (CoordinateRing φ) r * y φ) =
      algebraMap ℝ[X] (CoordinateRing φ) (φ * r) := by
    calc y φ * (algebraMap ℝ[X] (CoordinateRing φ) r * y φ)
        = algebraMap ℝ[X] (CoordinateRing φ) r * y φ ^ 2 := by ring
      _ = algebraMap ℝ[X] (CoordinateRing φ) r * algebraMap ℝ[X] (CoordinateRing φ) φ := by
          rw [y_sq]
      _ = algebraMap ℝ[X] (CoordinateRing φ) (φ * r) := by rw [← map_mul, mul_comm]
  rw [h, curveInner_algebraMap_mul_y_eq_zero]

private lemma curveInner_y_mul_even_odd_eq_zero {φ : ℝ[X]} {μ : Measure ℝ} {p q : ℕ → ℝ[X]}
    {hp hq : ℕ → ℝ} (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) {a b : ℕ} (hab : a < b) :
    curveInner φ μ (y φ * algebraMap ℝ[X] (CoordinateRing φ) (p a))
      (algebraMap ℝ[X] (CoordinateRing φ) (q b) * y φ) = 0 := by
  rw [mul_comm (y φ), curveInner_algebraMap_mul_y_eq hsupp,
    integral_eval_mul_ortho_eq_zero hOq (by rw [hOp.natDegree_eq a]; exact hab), mul_zero]

private lemma curveInner_y_mul_odd_even_eq_zero {φ : ℝ[X]} (hdeg : φ.natDegree = 3)
    {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) {a b : ℕ} (hab : b < a ∨ a + 3 < b) :
    curveInner φ μ (y φ * (algebraMap ℝ[X] (CoordinateRing φ) (q a) * y φ))
      (algebraMap ℝ[X] (CoordinateRing φ) (p b)) = 0 := by
  rcases hab with hlt | hgt
  · rw [curveInner_mul_left hsupp, curveInner_comm]
    exact curveInner_y_mul_even_odd_eq_zero hOp hOq hsupp hlt
  · have h : y φ * (algebraMap ℝ[X] (CoordinateRing φ) (q a) * y φ) =
        algebraMap ℝ[X] (CoordinateRing φ) (φ * q a) := by
      calc y φ * (algebraMap ℝ[X] (CoordinateRing φ) (q a) * y φ)
          = algebraMap ℝ[X] (CoordinateRing φ) (q a) * y φ ^ 2 := by ring
        _ = algebraMap ℝ[X] (CoordinateRing φ) (q a) * algebraMap ℝ[X] (CoordinateRing φ) φ := by
            rw [y_sq]
        _ = algebraMap ℝ[X] (CoordinateRing φ) (φ * q a) := by rw [← map_mul, mul_comm]
    have hdeg_φq : (φ * q a).natDegree < b :=
      (natDegree_mul_le.trans (by rw [hdeg, hOq.natDegree_eq a])).trans_lt (by omega)
    rw [h, curveInner_algebraMap_eq, integral_eval_mul_ortho_eq_zero hOp hdeg_φq, mul_zero]

private lemma jacobiA1_eq_zero_of_inner {φ : ℝ[X]} {μ : Measure ℝ}
    {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ} {n : ℕ} {i : Fin (orthSpaceDim n)}
    {j : Fin (orthSpaceDim (n + 1))}
    (h : curveInner φ μ (x φ * curveOrthBasis φ p q n i) (curveOrthBasis φ p q (n + 1) j) = 0) :
    jacobiA1 φ μ p q hp hq n i j = 0 := by
  rw [jacobiA1_def, Matrix.of_apply, curveOrthonormalBasis_def, curveOrthonormalBasis_def,
    mul_smul_comm, curveInner_smul_left, curveInner_smul_right, h, mul_zero, mul_zero]

private lemma jacobiB1_eq_zero_of_inner {φ : ℝ[X]} {μ : Measure ℝ}
    {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ} {n : ℕ} {i j : Fin (orthSpaceDim n)}
    (h : curveInner φ μ (x φ * curveOrthBasis φ p q n i) (curveOrthBasis φ p q n j) = 0) :
    jacobiB1 φ μ p q hp hq n i j = 0 := by
  rw [jacobiB1_def, Matrix.of_apply, curveOrthonormalBasis_def, curveOrthonormalBasis_def,
    mul_smul_comm, curveInner_smul_left, curveInner_smul_right, h, mul_zero, mul_zero]

private lemma jacobiA2_eq_zero_of_inner {φ : ℝ[X]} {μ : Measure ℝ}
    {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ} {n : ℕ} {i : Fin (orthSpaceDim n)}
    {j : Fin (orthSpaceDim (n + 1))}
    (h : curveInner φ μ (y φ * curveOrthBasis φ p q n i) (curveOrthBasis φ p q (n + 1) j) = 0) :
    jacobiA2 φ μ p q hp hq n i j = 0 := by
  rw [jacobiA2_def, Matrix.of_apply, curveOrthonormalBasis_def, curveOrthonormalBasis_def,
    mul_smul_comm, curveInner_smul_left, curveInner_smul_right, h, mul_zero, mul_zero]

private lemma jacobiB2_eq_zero_of_inner {φ : ℝ[X]} {μ : Measure ℝ}
    {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ} {n : ℕ} {i j : Fin (orthSpaceDim n)}
    (h : curveInner φ μ (y φ * curveOrthBasis φ p q n i) (curveOrthBasis φ p q n j) = 0) :
    jacobiB2 φ μ p q hp hq n i j = 0 := by
  rw [jacobiB2_def, Matrix.of_apply, curveOrthonormalBasis_def, curveOrthonormalBasis_def,
    mul_smul_comm, curveInner_smul_left, curveInner_smul_right, h, mul_zero, mul_zero]

private lemma fin_orthSpaceDim_one_lt {i : Fin (orthSpaceDim 1)} : (i : ℕ) < 2 :=
  i.isLt.trans_eq orthSpaceDim_one

private lemma fin_orthSpaceDim_two_le_lt {n : ℕ} (hn : 2 ≤ n) {i : Fin (orthSpaceDim n)} :
    (i : ℕ) < 3 :=
  i.isLt.trans_eq (orthSpaceDim_of_two_le hn)

private lemma curveOrthBasis_one_cast (φ : ℝ[X]) (p q : ℕ → ℝ[X]) (i : Fin (orthSpaceDim 1)) :
    curveOrthBasis φ p q 1 i =
      if (i : ℕ) = 0 then algebraMap ℝ[X] (CoordinateRing φ) (p 1)
      else algebraMap ℝ[X] (CoordinateRing φ) (q 0) * y φ := by
  have hv2 : (i : ℕ) < 2 := fin_orthSpaceDim_one_lt
  rcases hvi : (i : ℕ) with _ | _ | v
  · have hi0 : i = 0 := Fin.ext hvi
    rw [hi0, curveOrthBasis_one_zero]; rfl
  · have hi1 : i = 1 := Fin.ext hvi
    rw [hi1, curveOrthBasis_one_one]; rfl
  · omega

private lemma curveOrthBasis_even_cast (φ : ℝ[X]) (p q : ℕ → ℝ[X]) (k : ℕ)
    (i : Fin (orthSpaceDim (2 * (k + 1)))) :
    curveOrthBasis φ p q (2 * (k + 1)) i =
      if (i : ℕ) = 0 then algebraMap ℝ[X] (CoordinateRing φ) (p (3 * (k + 1)))
      else if (i : ℕ) = 1 then algebraMap ℝ[X] (CoordinateRing φ) (p (3 * (k + 1) - 1))
      else algebraMap ℝ[X] (CoordinateRing φ) (q (3 * (k + 1) - 2)) * y φ := by
  have hev := congrFun (curveOrthBasis_even φ p q (Nat.succ_pos k)) i
  have hv3 : (i : ℕ) < 3 := fin_orthSpaceDim_two_le_lt (by omega)
  rcases hvi : (i : ℕ) with _ | _ | _ | v
  · simp [hev, Fin.cast, hvi]
  · simp [hev, Fin.cast, hvi]
  · simp [hev, Fin.cast, hvi]
  · omega

private lemma curveOrthBasis_odd_cast (φ : ℝ[X]) (p q : ℕ → ℝ[X]) (k : ℕ)
    (i : Fin (orthSpaceDim (2 * (k + 1) + 1))) :
    curveOrthBasis φ p q (2 * (k + 1) + 1) i =
      if (i : ℕ) = 0 then algebraMap ℝ[X] (CoordinateRing φ) (p (3 * (k + 1) + 1))
      else if (i : ℕ) = 1 then algebraMap ℝ[X] (CoordinateRing φ) (q (3 * (k + 1))) * y φ
      else algebraMap ℝ[X] (CoordinateRing φ) (q (3 * (k + 1) - 1)) * y φ := by
  have hodd := congrFun (curveOrthBasis_odd φ p q (Nat.succ_pos k)) i
  have hv3 : (i : ℕ) < 3 := fin_orthSpaceDim_two_le_lt (by omega)
  rcases hvi : (i : ℕ) with _ | _ | _ | v
  · simp [hodd, Fin.cast, hvi]
  · simp [hodd, Fin.cast, hvi]
  · simp [hodd, Fin.cast, hvi]
  · omega

private lemma curveOrthBasis_odd_add_one_cast (φ : ℝ[X]) (p q : ℕ → ℝ[X]) (k : ℕ)
    (j : Fin (orthSpaceDim (2 * (k + 1) + 1 + 1))) :
    curveOrthBasis φ p q (2 * (k + 1) + 1 + 1) j =
      if (j : ℕ) = 0 then algebraMap ℝ[X] (CoordinateRing φ) (p (3 * (k + 1 + 1)))
      else if (j : ℕ) = 1 then algebraMap ℝ[X] (CoordinateRing φ) (p (3 * (k + 1 + 1) - 1))
      else algebraMap ℝ[X] (CoordinateRing φ) (q (3 * (k + 1 + 1) - 2)) * y φ := by
  have h2k : 2 * (k + 1) + 1 + 1 = 2 * (k + 1 + 1) := by omega
  have hcast : ∀ (a b : ℕ) (hab : a = b) (j : Fin (orthSpaceDim a)),
      curveOrthBasis φ p q a j = curveOrthBasis φ p q b (j.cast (by rw [hab])) := by
    rintro a _ rfl j; rfl
  rw [hcast _ _ h2k j, curveOrthBasis_even_cast φ p q (k + 1)]; rfl

private lemma fin_one_two_cases {i : Fin (orthSpaceDim 1)} {j : Fin (orthSpaceDim 2)}
    (P : ℕ → ℕ → Prop)
    (h00 : P 0 0) (h01 : P 0 1) (h02 : P 0 2)
    (h10 : P 1 0) (h11 : P 1 1) (h12 : P 1 2) : P i j := by
  have hi := fin_orthSpaceDim_one_lt (i := i)
  have hj := fin_orthSpaceDim_two_le_lt (n := 2) (le_refl 2) (i := j)
  rcases hvi : (i : ℕ) with _ | _ | iv <;> [skip; skip; omega] <;>
    (rcases hvj : (j : ℕ) with _ | _ | _ | jv <;> [skip; skip; skip; omega])
  · exact h00
  · exact h01
  · exact h02
  · exact h10
  · exact h11
  · exact h12

private lemma fin_three_three_cases {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {i : Fin (orthSpaceDim m)} {j : Fin (orthSpaceDim n)} (P : ℕ → ℕ → Prop)
    (h00 : P 0 0) (h01 : P 0 1) (h02 : P 0 2)
    (h10 : P 1 0) (h11 : P 1 1) (h12 : P 1 2)
    (h20 : P 2 0) (h21 : P 2 1) (h22 : P 2 2) : P i j := by
  have hi := fin_orthSpaceDim_two_le_lt hm (i := i)
  have hj := fin_orthSpaceDim_two_le_lt hn (i := j)
  rcases hvi : (i : ℕ) with _ | _ | _ | iv <;> [skip; skip; skip; omega] <;>
    (rcases hvj : (j : ℕ) with _ | _ | _ | jv <;> [skip; skip; skip; omega])
  · exact h00
  · exact h01
  · exact h02
  · exact h10
  · exact h11
  · exact h12
  · exact h20
  · exact h21
  · exact h22

/-- **Sparsity pattern of `A_{1, 1}` (`line 800`)**:
`A_{1, 1}` has nonzero support contained in `{(0, 1), (1, 2)}` (0-indexed). -/
theorem jacobiA1_one_eq_zero {φ : ℝ[X]} {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0)
    (i : Fin (orthSpaceDim 1)) (j : Fin (orthSpaceDim 2))
    (hij : ¬ ((i : ℕ) = 0 ∧ (j : ℕ) = 1 ∨ (i : ℕ) = 1 ∧ (j : ℕ) = 2)) :
    jacobiA1 φ μ p q hp hq 1 i j = 0 := by
  refine jacobiA1_eq_zero_of_inner ?_
  rw [curveOrthBasis_one_cast, curveOrthBasis_even_cast φ p q 0]
  refine fin_one_two_cases (fun iv jv ↦ ¬ (iv = 0 ∧ jv = 1 ∨ iv = 1 ∧ jv = 2) → curveInner φ μ
    (x φ * if iv = 0 then algebraMap ℝ[X] (CoordinateRing φ) (p 1)
      else algebraMap ℝ[X] (CoordinateRing φ) (q 0) * y φ)
    (if jv = 0 then algebraMap ℝ[X] (CoordinateRing φ) (p 3)
      else if jv = 1 then algebraMap ℝ[X] (CoordinateRing φ) (p 2)
      else algebraMap ℝ[X] (CoordinateRing φ) (q 1) * y φ) = 0)
    (fun _ ↦ curveInner_x_mul_even_even_eq_zero hOp (by omega))
    (fun h ↦ absurd (Or.inl ⟨rfl, rfl⟩) h)
    (fun _ ↦ curveInner_x_mul_even_odd_eq_zero φ μ _ _)
    (fun _ ↦ curveInner_x_mul_odd_even_eq_zero hsupp _ _)
    (fun _ ↦ curveInner_x_mul_odd_even_eq_zero hsupp _ _)
    (fun h ↦ absurd (Or.inr ⟨rfl, rfl⟩) h)
    hij

/-- **Sparsity pattern of `A_{2m, 1}` (`line 801`)**:
For `1 ≤ m`, `A_{2m, 1}` is diagonal with `(1, 1)` entry `0` (`{(0, 0), (2, 2)}` support). -/
theorem jacobiA1_even_eq_zero {φ : ℝ[X]} {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) {m : ℕ} (hm : 1 ≤ m)
    (i : Fin (orthSpaceDim (2 * m))) (j : Fin (orthSpaceDim (2 * m + 1)))
    (hij : ¬ ((i : ℕ) = 0 ∧ (j : ℕ) = 0 ∨ (i : ℕ) = 2 ∧ (j : ℕ) = 2)) :
    jacobiA1 φ μ p q hp hq (2 * m) i j = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine jacobiA1_eq_zero_of_inner ?_
  rw [curveOrthBasis_even_cast φ p q k, curveOrthBasis_odd_cast φ p q k]
  refine fin_three_three_cases (by omega) (by omega)
    (fun iv jv ↦ ¬ (iv = 0 ∧ jv = 0 ∨ iv = 2 ∧ jv = 2) → curveInner φ μ
      (x φ * if iv = 0 then algebraMap ℝ[X] (CoordinateRing φ) (p (3 * (k + 1)))
        else if iv = 1 then algebraMap ℝ[X] (CoordinateRing φ) (p (3 * (k + 1) - 1))
        else algebraMap ℝ[X] (CoordinateRing φ) (q (3 * (k + 1) - 2)) * y φ)
      (if jv = 0 then algebraMap ℝ[X] (CoordinateRing φ) (p (3 * (k + 1) + 1))
        else if jv = 1 then algebraMap ℝ[X] (CoordinateRing φ) (q (3 * (k + 1))) * y φ
        else algebraMap ℝ[X] (CoordinateRing φ) (q (3 * (k + 1) - 1)) * y φ) = 0)
    (fun h ↦ absurd (Or.inl ⟨rfl, rfl⟩) h)
    (fun _ ↦ curveInner_x_mul_even_odd_eq_zero φ μ _ _)
    (fun _ ↦ curveInner_x_mul_even_odd_eq_zero φ μ _ _)
    (fun _ ↦ curveInner_x_mul_even_even_eq_zero hOp (by omega))
    (fun _ ↦ curveInner_x_mul_even_odd_eq_zero φ μ _ _)
    (fun _ ↦ curveInner_x_mul_even_odd_eq_zero φ μ _ _)
    (fun _ ↦ curveInner_x_mul_odd_even_eq_zero hsupp _ _)
    (fun _ ↦ curveInner_x_mul_odd_odd_eq_zero hOq hsupp (by omega))
    (fun h ↦ absurd (Or.inr ⟨rfl, rfl⟩) h)
    hij

/-- **Sparsity pattern of `A_{2m+1, 1}` (`line 803`)**:
For `1 ≤ m`, `A_{2m+1, 1}` has nonzero support contained in `{(0, 1), (1, 2)}`. -/
theorem jacobiA1_odd_eq_zero {φ : ℝ[X]} {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) {m : ℕ} (hm : 1 ≤ m)
    (i : Fin (orthSpaceDim (2 * m + 1))) (j : Fin (orthSpaceDim (2 * m + 1 + 1)))
    (hij : ¬ ((i : ℕ) = 0 ∧ (j : ℕ) = 1 ∨ (i : ℕ) = 1 ∧ (j : ℕ) = 2)) :
    jacobiA1 φ μ p q hp hq (2 * m + 1) i j = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine jacobiA1_eq_zero_of_inner ?_
  rw [curveOrthBasis_odd_cast φ p q k, curveOrthBasis_odd_add_one_cast φ p q k]
  refine fin_three_three_cases (by omega) (by omega)
    (fun iv jv ↦ ¬ (iv = 0 ∧ jv = 1 ∨ iv = 1 ∧ jv = 2) → curveInner φ μ
      (x φ * if iv = 0 then algebraMap ℝ[X] (CoordinateRing φ) (p (3 * (k + 1) + 1))
        else if iv = 1 then algebraMap ℝ[X] (CoordinateRing φ) (q (3 * (k + 1))) * y φ
        else algebraMap ℝ[X] (CoordinateRing φ) (q (3 * (k + 1) - 1)) * y φ)
      (if jv = 0 then algebraMap ℝ[X] (CoordinateRing φ) (p (3 * (k + 1 + 1)))
        else if jv = 1 then algebraMap ℝ[X] (CoordinateRing φ) (p (3 * (k + 1 + 1) - 1))
        else algebraMap ℝ[X] (CoordinateRing φ) (q (3 * (k + 1 + 1) - 2)) * y φ) = 0)
    (fun _ ↦ curveInner_x_mul_even_even_eq_zero hOp (by omega))
    (fun h ↦ absurd (Or.inl ⟨rfl, rfl⟩) h)
    (fun _ ↦ curveInner_x_mul_even_odd_eq_zero φ μ _ _)
    (fun _ ↦ curveInner_x_mul_odd_even_eq_zero hsupp _ _)
    (fun _ ↦ curveInner_x_mul_odd_even_eq_zero hsupp _ _)
    (fun h ↦ absurd (Or.inr ⟨rfl, rfl⟩) h)
    (fun _ ↦ curveInner_x_mul_odd_even_eq_zero hsupp _ _)
    (fun _ ↦ curveInner_x_mul_odd_even_eq_zero hsupp _ _)
    (fun _ ↦ curveInner_x_mul_odd_odd_eq_zero hOq hsupp (by omega))
    hij

/-- **Sparsity pattern of `B_{1, 1}` (`line 804`)**: `B_{1, 1}` is diagonal. -/
theorem jacobiB1_one_eq_zero {φ : ℝ[X]} {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hsupp : μ (nonnegDomain φ)ᶜ = 0)
    (i j : Fin (orthSpaceDim 1)) (hij : (i : ℕ) ≠ (j : ℕ)) :
    jacobiB1 φ μ p q hp hq 1 i j = 0 := by
  refine jacobiB1_eq_zero_of_inner ?_
  rw [curveOrthBasis_one_cast, curveOrthBasis_one_cast]
  have hi := fin_orthSpaceDim_one_lt (i := i); have hj := fin_orthSpaceDim_one_lt (i := j)
  rcases hvi : (i : ℕ) with _ | _ | iv <;> [skip; skip; omega] <;>
    (rcases hvj : (j : ℕ) with _ | _ | jv <;> [skip; skip; omega])
  · exact absurd (by omega) hij
  · exact curveInner_x_mul_even_odd_eq_zero φ μ _ _
  · exact curveInner_x_mul_odd_even_eq_zero hsupp _ _
  · exact absurd (by omega) hij

/-- **Sparsity pattern of `B_{2m, 1}` (`line 805`)**:
For `1 ≤ m`, `B_{2m, 1}` is block-diagonal with `2 × 2` and `1 × 1` blocks. -/
theorem jacobiB1_even_eq_zero {φ : ℝ[X]} {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) {m : ℕ} (hm : 1 ≤ m)
    (i j : Fin (orthSpaceDim (2 * m)))
    (hij : ((i : ℕ) < 2 ∧ (j : ℕ) = 2) ∨ ((i : ℕ) = 2 ∧ (j : ℕ) < 2)) :
    jacobiB1 φ μ p q hp hq (2 * m) i j = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine jacobiB1_eq_zero_of_inner ?_
  rw [curveOrthBasis_even_cast φ p q k, curveOrthBasis_even_cast φ p q k]
  refine fin_three_three_cases (by omega) (by omega)
    (fun iv jv ↦ (iv < 2 ∧ jv = 2 ∨ iv = 2 ∧ jv < 2) → curveInner φ μ
      (x φ * if iv = 0 then algebraMap ℝ[X] (CoordinateRing φ) (p (3 * (k + 1)))
        else if iv = 1 then algebraMap ℝ[X] (CoordinateRing φ) (p (3 * (k + 1) - 1))
        else algebraMap ℝ[X] (CoordinateRing φ) (q (3 * (k + 1) - 2)) * y φ)
      (if jv = 0 then algebraMap ℝ[X] (CoordinateRing φ) (p (3 * (k + 1)))
        else if jv = 1 then algebraMap ℝ[X] (CoordinateRing φ) (p (3 * (k + 1) - 1))
        else algebraMap ℝ[X] (CoordinateRing φ) (q (3 * (k + 1) - 2)) * y φ) = 0)
    (fun h ↦ by omega) (fun h ↦ by omega) (fun _ ↦ curveInner_x_mul_even_odd_eq_zero φ μ _ _)
    (fun h ↦ by omega) (fun h ↦ by omega) (fun _ ↦ curveInner_x_mul_even_odd_eq_zero φ μ _ _)
    (fun _ ↦ curveInner_x_mul_odd_even_eq_zero hsupp _ _)
    (fun _ ↦ curveInner_x_mul_odd_even_eq_zero hsupp _ _)
    (fun h ↦ by omega) hij

/-- **Sparsity pattern of `B_{2m+1, 1}` (`line 807`)**:
For `1 ≤ m`, `B_{2m+1, 1}` is block-diagonal with `1 × 1` and `2 × 2` blocks. -/
theorem jacobiB1_odd_eq_zero {φ : ℝ[X]} {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) {m : ℕ} (hm : 1 ≤ m)
    (i j : Fin (orthSpaceDim (2 * m + 1)))
    (hij : ((i : ℕ) = 0 ∧ 0 < (j : ℕ)) ∨ (0 < (i : ℕ) ∧ (j : ℕ) = 0)) :
    jacobiB1 φ μ p q hp hq (2 * m + 1) i j = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine jacobiB1_eq_zero_of_inner ?_
  rw [curveOrthBasis_odd_cast φ p q k, curveOrthBasis_odd_cast φ p q k]
  refine fin_three_three_cases (by omega) (by omega)
    (fun iv jv ↦ (iv = 0 ∧ 0 < jv ∨ 0 < iv ∧ jv = 0) → curveInner φ μ
      (x φ * if iv = 0 then algebraMap ℝ[X] (CoordinateRing φ) (p (3 * (k + 1) + 1))
        else if iv = 1 then algebraMap ℝ[X] (CoordinateRing φ) (q (3 * (k + 1))) * y φ
        else algebraMap ℝ[X] (CoordinateRing φ) (q (3 * (k + 1) - 1)) * y φ)
      (if jv = 0 then algebraMap ℝ[X] (CoordinateRing φ) (p (3 * (k + 1) + 1))
        else if jv = 1 then algebraMap ℝ[X] (CoordinateRing φ) (q (3 * (k + 1))) * y φ
        else algebraMap ℝ[X] (CoordinateRing φ) (q (3 * (k + 1) - 1)) * y φ) = 0)
    (fun h ↦ by omega) (fun _ ↦ curveInner_x_mul_even_odd_eq_zero φ μ _ _)
    (fun _ ↦ curveInner_x_mul_even_odd_eq_zero φ μ _ _)
    (fun _ ↦ curveInner_x_mul_odd_even_eq_zero hsupp _ _) (fun h ↦ by omega) (fun h ↦ by omega)
    (fun _ ↦ curveInner_x_mul_odd_even_eq_zero hsupp _ _) (fun h ↦ by omega) (fun h ↦ by omega)
    hij

/-- **Sparsity pattern of `A_{1, 2}` (`line 811`)**:
`A_{1, 2}` has nonzero support contained in `{(0, 2), (1, 0), (1, 1)}`. -/
theorem jacobiA2_one_eq_zero {φ : ℝ[X]} {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (i : Fin (orthSpaceDim 1)) (j : Fin (orthSpaceDim 2))
    (hij : ¬ ((i : ℕ) = 0 ∧ (j : ℕ) = 2 ∨ (i : ℕ) = 1 ∧ (j : ℕ) = 0 ∨
      (i : ℕ) = 1 ∧ (j : ℕ) = 1)) :
    jacobiA2 φ μ p q hp hq 1 i j = 0 := by
  refine jacobiA2_eq_zero_of_inner ?_
  rw [curveOrthBasis_one_cast, curveOrthBasis_even_cast φ p q 0]
  refine fin_one_two_cases
    (fun iv jv ↦ ¬ (iv = 0 ∧ jv = 2 ∨ iv = 1 ∧ jv = 0 ∨ iv = 1 ∧ jv = 1) → curveInner φ μ
      (y φ * if iv = 0 then algebraMap ℝ[X] (CoordinateRing φ) (p 1)
        else algebraMap ℝ[X] (CoordinateRing φ) (q 0) * y φ)
      (if jv = 0 then algebraMap ℝ[X] (CoordinateRing φ) (p 3)
        else if jv = 1 then algebraMap ℝ[X] (CoordinateRing φ) (p 2)
        else algebraMap ℝ[X] (CoordinateRing φ) (q 1) * y φ) = 0)
    (fun _ ↦ curveInner_y_mul_even_even_eq_zero φ μ _ _)
    (fun _ ↦ curveInner_y_mul_even_even_eq_zero φ μ _ _)
    (fun h ↦ absurd (Or.inl ⟨rfl, rfl⟩) h)
    (fun h ↦ absurd (Or.inr (Or.inl ⟨rfl, rfl⟩)) h)
    (fun h ↦ absurd (Or.inr (Or.inr ⟨rfl, rfl⟩)) h)
    (fun _ ↦ curveInner_y_mul_odd_odd_eq_zero φ μ _ _)
    hij

/-- **Sparsity pattern of `A_{2m, 2}` (`line 812`)**:
For `1 ≤ m`, `A_{2m, 2}` has nonzero support contained in `{(0, 1), (0, 2), (1, 2), (2, 0)}`. -/
theorem jacobiA2_even_eq_zero {φ : ℝ[X]} {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) {m : ℕ} (hm : 1 ≤ m)
    (i : Fin (orthSpaceDim (2 * m))) (j : Fin (orthSpaceDim (2 * m + 1)))
    (hij : ¬ ((i : ℕ) = 0 ∧ (j : ℕ) = 1 ∨ (i : ℕ) = 0 ∧ (j : ℕ) = 2 ∨
      (i : ℕ) = 1 ∧ (j : ℕ) = 2 ∨ (i : ℕ) = 2 ∧ (j : ℕ) = 0)) :
    jacobiA2 φ μ p q hp hq (2 * m) i j = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine jacobiA2_eq_zero_of_inner ?_
  rw [curveOrthBasis_even_cast φ p q k, curveOrthBasis_odd_cast φ p q k]
  refine fin_three_three_cases (by omega) (by omega)
    (fun iv jv ↦ ¬ (iv = 0 ∧ jv = 1 ∨ iv = 0 ∧ jv = 2 ∨ iv = 1 ∧ jv = 2 ∨ iv = 2 ∧ jv = 0) →
      curveInner φ μ
        (y φ * if iv = 0 then algebraMap ℝ[X] (CoordinateRing φ) (p (3 * (k + 1)))
          else if iv = 1 then algebraMap ℝ[X] (CoordinateRing φ) (p (3 * (k + 1) - 1))
          else algebraMap ℝ[X] (CoordinateRing φ) (q (3 * (k + 1) - 2)) * y φ)
        (if jv = 0 then algebraMap ℝ[X] (CoordinateRing φ) (p (3 * (k + 1) + 1))
          else if jv = 1 then algebraMap ℝ[X] (CoordinateRing φ) (q (3 * (k + 1))) * y φ
          else algebraMap ℝ[X] (CoordinateRing φ) (q (3 * (k + 1) - 1)) * y φ) = 0)
    (fun _ ↦ curveInner_y_mul_even_even_eq_zero φ μ _ _)
    (fun h ↦ absurd (Or.inl ⟨rfl, rfl⟩) h)
    (fun h ↦ absurd (Or.inr (Or.inl ⟨rfl, rfl⟩)) h)
    (fun _ ↦ curveInner_y_mul_even_even_eq_zero φ μ _ _)
    (fun _ ↦ curveInner_y_mul_even_odd_eq_zero hOp hOq hsupp (by omega))
    (fun h ↦ absurd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) h)
    (fun h ↦ absurd (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) h)
    (fun _ ↦ curveInner_y_mul_odd_odd_eq_zero φ μ _ _)
    (fun _ ↦ curveInner_y_mul_odd_odd_eq_zero φ μ _ _)
    hij

/-- **Sparsity pattern of `A_{2m+1, 2}` (`line 814`)**:
For `1 ≤ m`, `A_{2m+1, 2}` has nonzero support contained in `{(0, 2), (1, 0), (1, 1), (2, 1)}`. -/
theorem jacobiA2_odd_eq_zero {φ : ℝ[X]} (hdeg : φ.natDegree = 3)
    {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) {m : ℕ} (hm : 1 ≤ m)
    (i : Fin (orthSpaceDim (2 * m + 1))) (j : Fin (orthSpaceDim (2 * m + 1 + 1)))
    (hij : ¬ ((i : ℕ) = 0 ∧ (j : ℕ) = 2 ∨ (i : ℕ) = 1 ∧ (j : ℕ) = 0 ∨
      (i : ℕ) = 1 ∧ (j : ℕ) = 1 ∨ (i : ℕ) = 2 ∧ (j : ℕ) = 1)) :
    jacobiA2 φ μ p q hp hq (2 * m + 1) i j = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine jacobiA2_eq_zero_of_inner ?_
  rw [curveOrthBasis_odd_cast φ p q k, curveOrthBasis_odd_add_one_cast φ p q k]
  refine fin_three_three_cases (by omega) (by omega)
    (fun iv jv ↦ ¬ (iv = 0 ∧ jv = 2 ∨ iv = 1 ∧ jv = 0 ∨ iv = 1 ∧ jv = 1 ∨ iv = 2 ∧ jv = 1) →
      curveInner φ μ
        (y φ * if iv = 0 then algebraMap ℝ[X] (CoordinateRing φ) (p (3 * (k + 1) + 1))
          else if iv = 1 then algebraMap ℝ[X] (CoordinateRing φ) (q (3 * (k + 1))) * y φ
          else algebraMap ℝ[X] (CoordinateRing φ) (q (3 * (k + 1) - 1)) * y φ)
        (if jv = 0 then algebraMap ℝ[X] (CoordinateRing φ) (p (3 * (k + 1 + 1)))
          else if jv = 1 then algebraMap ℝ[X] (CoordinateRing φ) (p (3 * (k + 1 + 1) - 1))
          else algebraMap ℝ[X] (CoordinateRing φ) (q (3 * (k + 1 + 1) - 2)) * y φ) = 0)
    (fun _ ↦ curveInner_y_mul_even_even_eq_zero φ μ _ _)
    (fun _ ↦ curveInner_y_mul_even_even_eq_zero φ μ _ _)
    (fun h ↦ absurd (Or.inl ⟨rfl, rfl⟩) h)
    (fun h ↦ absurd (Or.inr (Or.inl ⟨rfl, rfl⟩)) h)
    (fun h ↦ absurd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) h)
    (fun _ ↦ curveInner_y_mul_odd_odd_eq_zero φ μ _ _)
    (fun _ ↦ curveInner_y_mul_odd_even_eq_zero hdeg hOp hOq hsupp (by omega))
    (fun h ↦ absurd (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) h)
    (fun _ ↦ curveInner_y_mul_odd_odd_eq_zero φ μ _ _)
    hij

/-- **Sparsity pattern of `B_{1, 2}` (`line 815`)**: `B_{1, 2}` has zero diagonal. -/
theorem jacobiB2_one_eq_zero (φ : ℝ[X]) (μ : Measure ℝ) (p q : ℕ → ℝ[X]) (hp hq : ℕ → ℝ)
    (i j : Fin (orthSpaceDim 1)) (hij : (i : ℕ) = (j : ℕ)) :
    jacobiB2 φ μ p q hp hq 1 i j = 0 := by
  refine jacobiB2_eq_zero_of_inner ?_
  rw [curveOrthBasis_one_cast, curveOrthBasis_one_cast]
  have hi := fin_orthSpaceDim_one_lt (i := i); have hj := fin_orthSpaceDim_one_lt (i := j)
  rcases hvi : (i : ℕ) with _ | _ | iv <;> [skip; skip; omega] <;>
    (rcases hvj : (j : ℕ) with _ | _ | jv <;> [skip; skip; omega])
  · exact curveInner_y_mul_even_even_eq_zero φ μ _ _
  · exact absurd hij (by omega)
  · exact absurd hij (by omega)
  · exact curveInner_y_mul_odd_odd_eq_zero φ μ _ _

/-- **Sparsity pattern of `B_{2m, 2}` (`line 816`)**:
For `1 ≤ m`, `B_{2m, 2}` vanishes on the `2 × 2` upper-left and `1 × 1` lower-right blocks. -/
theorem jacobiB2_even_eq_zero {φ : ℝ[X]} {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    {m : ℕ} (hm : 1 ≤ m) (i j : Fin (orthSpaceDim (2 * m)))
    (hij : ((i : ℕ) < 2 ∧ (j : ℕ) < 2) ∨ ((i : ℕ) = 2 ∧ (j : ℕ) = 2)) :
    jacobiB2 φ μ p q hp hq (2 * m) i j = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine jacobiB2_eq_zero_of_inner ?_
  rw [curveOrthBasis_even_cast φ p q k, curveOrthBasis_even_cast φ p q k]
  refine fin_three_three_cases (by omega) (by omega)
    (fun iv jv ↦ (iv < 2 ∧ jv < 2 ∨ iv = 2 ∧ jv = 2) → curveInner φ μ
      (y φ * if iv = 0 then algebraMap ℝ[X] (CoordinateRing φ) (p (3 * (k + 1)))
        else if iv = 1 then algebraMap ℝ[X] (CoordinateRing φ) (p (3 * (k + 1) - 1))
        else algebraMap ℝ[X] (CoordinateRing φ) (q (3 * (k + 1) - 2)) * y φ)
      (if jv = 0 then algebraMap ℝ[X] (CoordinateRing φ) (p (3 * (k + 1)))
        else if jv = 1 then algebraMap ℝ[X] (CoordinateRing φ) (p (3 * (k + 1) - 1))
        else algebraMap ℝ[X] (CoordinateRing φ) (q (3 * (k + 1) - 2)) * y φ) = 0)
    (fun _ ↦ curveInner_y_mul_even_even_eq_zero φ μ _ _)
    (fun _ ↦ curveInner_y_mul_even_even_eq_zero φ μ _ _) (fun h ↦ by omega)
    (fun _ ↦ curveInner_y_mul_even_even_eq_zero φ μ _ _)
    (fun _ ↦ curveInner_y_mul_even_even_eq_zero φ μ _ _) (fun h ↦ by omega)
    (fun h ↦ by omega) (fun h ↦ by omega) (fun _ ↦ curveInner_y_mul_odd_odd_eq_zero φ μ _ _)
    hij

/-- **Sparsity pattern of `B_{2m+1, 2}` (`line 818`)**:
For `1 ≤ m`, `B_{2m+1, 2}` vanishes on the `1 × 1` upper-left and `2 × 2` lower-right blocks. -/
theorem jacobiB2_odd_eq_zero {φ : ℝ[X]} {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    {m : ℕ} (hm : 1 ≤ m) (i j : Fin (orthSpaceDim (2 * m + 1)))
    (hij : ((i : ℕ) = 0 ∧ (j : ℕ) = 0) ∨ (0 < (i : ℕ) ∧ 0 < (j : ℕ))) :
    jacobiB2 φ μ p q hp hq (2 * m + 1) i j = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine jacobiB2_eq_zero_of_inner ?_
  rw [curveOrthBasis_odd_cast φ p q k, curveOrthBasis_odd_cast φ p q k]
  refine fin_three_three_cases (by omega) (by omega)
    (fun iv jv ↦ (iv = 0 ∧ jv = 0 ∨ 0 < iv ∧ 0 < jv) → curveInner φ μ
      (y φ * if iv = 0 then algebraMap ℝ[X] (CoordinateRing φ) (p (3 * (k + 1) + 1))
        else if iv = 1 then algebraMap ℝ[X] (CoordinateRing φ) (q (3 * (k + 1))) * y φ
        else algebraMap ℝ[X] (CoordinateRing φ) (q (3 * (k + 1) - 1)) * y φ)
      (if jv = 0 then algebraMap ℝ[X] (CoordinateRing φ) (p (3 * (k + 1) + 1))
        else if jv = 1 then algebraMap ℝ[X] (CoordinateRing φ) (q (3 * (k + 1))) * y φ
        else algebraMap ℝ[X] (CoordinateRing φ) (q (3 * (k + 1) - 1)) * y φ) = 0)
    (fun _ ↦ curveInner_y_mul_even_even_eq_zero φ μ _ _) (fun h ↦ by omega) (fun h ↦ by omega)
    (fun h ↦ by omega) (fun _ ↦ curveInner_y_mul_odd_odd_eq_zero φ μ _ _)
    (fun _ ↦ curveInner_y_mul_odd_odd_eq_zero φ μ _ _)
    (fun h ↦ by omega) (fun _ ↦ curveInner_y_mul_odd_odd_eq_zero φ μ _ _)
    (fun _ ↦ curveInner_y_mul_odd_odd_eq_zero φ μ _ _)
    hij

/-- **Row-2 recurrence example (`line 823`, corrected transpose)**:
For `1 ≤ m`, with 0-indexed `1` corresponding to 1-based index `2`,
`x \wh Y_{2m, 2} = (B_{2m, 1})_{2, 1} \wh Y_{2m, 1} + (B_{2m, 1})_{2, 2} \wh Y_{2m, 2}`
`+ (A_{2m-1, 1}^t)_{2, 1} \wh Y_{2m-1, 1}`. -/
theorem x_mul_curveOrthonormalBasis_even_one {φ : ℝ[X]} (hdeg : φ.natDegree = 3)
    {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) {m : ℕ} (hm : 1 ≤ m) :
    let i0 : Fin (orthSpaceDim (2 * m)) := ⟨0, by rw [orthSpaceDim_of_two_le (by omega)]; decide⟩
    let i1 : Fin (orthSpaceDim (2 * m)) := ⟨1, by rw [orthSpaceDim_of_two_le (by omega)]; decide⟩
    let i1' : Fin (orthSpaceDim ((2 * m - 1) + 1)) :=
      ⟨1, by rw [orthSpaceDim_of_two_le (by omega)]; decide⟩
    let j0 : Fin (orthSpaceDim (2 * m - 1)) := ⟨0, NeZero.pos _⟩
    x φ * curveOrthonormalBasis φ p q hp hq (2 * m) i1 =
      jacobiB1 φ μ p q hp hq (2 * m) i1 i0 • curveOrthonormalBasis φ p q hp hq (2 * m) i0 +
      jacobiB1 φ μ p q hp hq (2 * m) i1 i1 • curveOrthonormalBasis φ p q hp hq (2 * m) i1 +
      (jacobiA1 φ μ p q hp hq (2 * m - 1))ᵀ i1' j0 •
        curveOrthonormalBasis φ p q hp hq (2 * m - 1) j0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  intro i0 i1 i1' j0
  have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have hdim_even : orthSpaceDim ((2 * k + 1) + 1) = 3 := orthSpaceDim_of_two_le (by omega)
  let e1 : Fin (orthSpaceDim ((2 * k + 1) + 1)) := ⟨1, by rw [hdim_even]; decide⟩
  let e0 : Fin (orthSpaceDim ((2 * k + 1) + 1)) := ⟨0, by rw [hdim_even]; decide⟩
  let e2 : Fin (orthSpaceDim ((2 * k + 1) + 1)) := ⟨2, by rw [hdim_even]; decide⟩
  have heq_rec :
      x φ * curveOrthonormalBasis φ p q hp hq (2 * (k + 1)) i1 =
        x φ * curveOrthonormalBasis φ p q hp hq ((2 * k + 1) + 1) e1 := by
    have hs : ∀ (a b : ℕ) (hab : a = b) (ha : 1 < orthSpaceDim a) (hb : 1 < orthSpaceDim b),
        x φ * curveOrthonormalBasis φ p q hp hq a ⟨1, ha⟩ =
          x φ * curveOrthonormalBasis φ p q hp hq b ⟨1, hb⟩ := by
      rintro a _ rfl _ _; rfl
    exact hs (2 * (k + 1)) ((2 * k + 1) + 1) h2k _ _
  have hrec := x_mul_curveOrthonormalBasis_succ hdeg hOp hOq hsupp (2 * k + 1) e1
  have hsum_next : ∑ j : Fin (orthSpaceDim ((2 * k + 1) + 2)),
      jacobiA1 φ μ p q hp hq ((2 * k + 1) + 1) e1 j •
        curveOrthonormalBasis φ p q hp hq ((2 * k + 1) + 2) j = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hdim_2k : orthSpaceDim (2 * (k + 1)) = 3 := orthSpaceDim_of_two_le (by omega)
    have hlt_2k : 1 < orthSpaceDim (2 * (k + 1)) := by rw [hdim_2k]; decide
    have hz := jacobiA1_even_eq_zero hOp hOq hsupp (Nat.succ_pos k)
      ⟨1, hlt_2k⟩
      (j.cast (by rw [show (2 * k + 1) + 2 = 2 * (k + 1) + 1 by omega])) (by simp)
    have hs : ∀ (a b : ℕ) (hab : a = b) (ha : 1 < orthSpaceDim a) (hb : 1 < orthSpaceDim b)
        (j : Fin (orthSpaceDim (a + 1))),
        jacobiA1 φ μ p q hp hq a ⟨1, ha⟩ j =
          jacobiA1 φ μ p q hp hq b ⟨1, hb⟩ (j.cast (by rw [hab])) := by
      rintro a _ rfl _ _ j; rfl
    rw [hs ((2 * k + 1) + 1) (2 * (k + 1)) h2k.symm e1.isLt hlt_2k j, hz, zero_smul]
  have hsum_curr : ∑ j : Fin (orthSpaceDim ((2 * k + 1) + 1)),
      jacobiB1 φ μ p q hp hq ((2 * k + 1) + 1) e1 j •
        curveOrthonormalBasis φ p q hp hq ((2 * k + 1) + 1) j =
      jacobiB1 φ μ p q hp hq (2 * (k + 1)) i1 i0 •
        curveOrthonormalBasis φ p q hp hq (2 * (k + 1)) i0 +
      jacobiB1 φ μ p q hp hq (2 * (k + 1)) i1 i1 •
        curveOrthonormalBasis φ p q hp hq (2 * (k + 1)) i1 := by
    have h3 : ∀ (f : Fin (orthSpaceDim ((2 * k + 1) + 1)) → CoordinateRing φ),
        ∑ j, f j = f e0 + f e1 + f e2 := by
      intro f
      have heq_f : ∑ j, f j = ∑ j : Fin 3, f (j.cast hdim_even.symm) :=
        (Equiv.sum_comp (finCongr hdim_even.symm) f).symm
      rw [heq_f, Fin.sum_univ_three]
      rfl
    rw [h3]
    have hz2 : jacobiB1 φ μ p q hp hq ((2 * k + 1) + 1) e1 e2 = 0 := by
      have hdim_2k : orthSpaceDim (2 * (k + 1)) = 3 := orthSpaceDim_of_two_le (by omega)
      have hz := jacobiB1_even_eq_zero (φ := φ) (μ := μ) (p := p) (q := q) (hp := hp) (hq := hq)
        hsupp (m := k + 1) (Nat.succ_pos k)
        ⟨1, by rw [hdim_2k]; decide⟩ ⟨2, by rw [hdim_2k]; decide⟩ (Or.inl ⟨by simp, rfl⟩)
      have hs : ∀ (a b : ℕ) (hab : a = b) (ha1 : 1 < orthSpaceDim a) (ha2 : 2 < orthSpaceDim a)
          (hb1 : 1 < orthSpaceDim b) (hb2 : 2 < orthSpaceDim b),
          jacobiB1 φ μ p q hp hq a ⟨1, ha1⟩ ⟨2, ha2⟩ =
            jacobiB1 φ μ p q hp hq b ⟨1, hb1⟩ ⟨2, hb2⟩ := by
        rintro a _ rfl _ _ _ _; rfl
      rw [hs ((2 * k + 1) + 1) (2 * (k + 1)) h2k.symm e1.isLt e2.isLt
        (by rw [hdim_2k]; decide) (by rw [hdim_2k]; decide), hz]
    rw [hz2, zero_smul, add_zero]
    have hs : ∀ (a b : ℕ) (hab : a = b) (ha0 : 0 < orthSpaceDim a) (ha1 : 1 < orthSpaceDim a)
        (hb0 : 0 < orthSpaceDim b) (hb1 : 1 < orthSpaceDim b),
        jacobiB1 φ μ p q hp hq a ⟨1, ha1⟩ ⟨0, ha0⟩ •
            curveOrthonormalBasis φ p q hp hq a ⟨0, ha0⟩ +
          jacobiB1 φ μ p q hp hq a ⟨1, ha1⟩ ⟨1, ha1⟩ •
            curveOrthonormalBasis φ p q hp hq a ⟨1, ha1⟩ =
        jacobiB1 φ μ p q hp hq b ⟨1, hb1⟩ ⟨0, hb0⟩ •
            curveOrthonormalBasis φ p q hp hq b ⟨0, hb0⟩ +
          jacobiB1 φ μ p q hp hq b ⟨1, hb1⟩ ⟨1, hb1⟩ •
            curveOrthonormalBasis φ p q hp hq b ⟨1, hb1⟩ := by
      rintro a _ rfl _ _ _ _; rfl
    exact hs ((2 * k + 1) + 1) (2 * (k + 1)) h2k.symm _ _ _ _
  have hsum_prev : ∑ j : Fin (orthSpaceDim (2 * k + 1)),
      (jacobiA1 φ μ p q hp hq (2 * k + 1))ᵀ e1 j •
        curveOrthonormalBasis φ p q hp hq (2 * k + 1) j =
      (jacobiA1 φ μ p q hp hq (2 * (k + 1) - 1))ᵀ i1' j0 •
        curveOrthonormalBasis φ p q hp hq (2 * (k + 1) - 1) j0 := by
    rcases k with _ | k
    · have h2 : ∀ (f : Fin (orthSpaceDim 1) → CoordinateRing φ),
          ∑ j, f j = f ⟨0, by simp⟩ + f ⟨1, by simp⟩ := by
        intro f
        have heq_f : ∑ j, f j = ∑ j : Fin 2, f (j.cast orthSpaceDim_one.symm) :=
          (Equiv.sum_comp (finCongr orthSpaceDim_one.symm) f).symm
        rw [heq_f, Fin.sum_univ_two]
        rfl
      rw [h2]
      have hz1 : (jacobiA1 φ μ p q hp hq 1)ᵀ e1 ⟨1, by simp⟩ = 0 := by
        rw [Matrix.transpose_apply]
        exact jacobiA1_one_eq_zero hOp hsupp ⟨1, by simp⟩ e1 (by simp [e1])
      rw [hz1, zero_smul, add_zero]
    · have hdim_odd : orthSpaceDim (2 * (k + 1) + 1) = 3 := orthSpaceDim_of_two_le (by omega)
      have h3 : ∀ (f : Fin (orthSpaceDim (2 * (k + 1) + 1)) → CoordinateRing φ),
          ∑ j, f j = f ⟨0, by rw [hdim_odd]; decide⟩ +
            f ⟨1, by rw [hdim_odd]; decide⟩ + f ⟨2, by rw [hdim_odd]; decide⟩ := by
        intro f
        have heq_f : ∑ j, f j = ∑ j : Fin 3, f (j.cast hdim_odd.symm) :=
          (Equiv.sum_comp (finCongr hdim_odd.symm) f).symm
        rw [heq_f, Fin.sum_univ_three]
        rfl
      rw [h3]
      have hz1 : (jacobiA1 φ μ p q hp hq (2 * (k + 1) + 1))ᵀ
          e1 ⟨1, by rw [hdim_odd]; decide⟩ = 0 := by
        rw [Matrix.transpose_apply]
        exact jacobiA1_odd_eq_zero hOp hOq hsupp (Nat.succ_pos k)
          ⟨1, by rw [hdim_odd]; decide⟩ e1 (by simp [e1])
      have hz2 : (jacobiA1 φ μ p q hp hq (2 * (k + 1) + 1))ᵀ
          e1 ⟨2, by rw [hdim_odd]; decide⟩ = 0 := by
        rw [Matrix.transpose_apply]
        exact jacobiA1_odd_eq_zero hOp hOq hsupp (Nat.succ_pos k)
          ⟨2, by rw [hdim_odd]; decide⟩ e1 (by simp [e1])
      rw [hz1, hz2, zero_smul, zero_smul, add_zero, add_zero]
      have hs : ∀ (a b : ℕ) (hab : a = b) (ha0 : 0 < orthSpaceDim a) (hb0 : 0 < orthSpaceDim b)
          (ha1 : 1 < orthSpaceDim (a + 1)) (hb1 : 1 < orthSpaceDim (b + 1)),
          (jacobiA1 φ μ p q hp hq a)ᵀ ⟨1, ha1⟩ ⟨0, ha0⟩ •
              curveOrthonormalBasis φ p q hp hq a ⟨0, ha0⟩ =
            (jacobiA1 φ μ p q hp hq b)ᵀ ⟨1, hb1⟩ ⟨0, hb0⟩ •
              curveOrthonormalBasis φ p q hp hq b ⟨0, hb0⟩ := by
        rintro a _ rfl _ _ _ _; rfl
      exact hs (2 * (k + 1) + 1) (2 * (k + 1 + 1) - 1) hsub.symm _ _ _ _
  rw [heq_rec, hrec, hsum_next, hsum_curr, hsum_prev, zero_add]

/-- **Source erratum counterexample (`line 823`)**: `paper_OPs_cubic.tex` prints
`(A_{2m-1,1})_{2,1}` instead of `(A_{2m-1,1}^t)_{2,1} = (A_{2m-1,1})_{1,2}` in the expansion of
`x \wh Y_{2m,2}`. At `m = 1` (0-indexed `(1, 0)` vs `(0, 1)`), `jacobiA1 ... 1 1 0 = 0`, whereas
`(jacobiA1 ... 1)ᵀ 1 0 ≠ 0` for every orthogonal polynomial system. -/
theorem jacobi_line823_transpose_erratum_counterexample {φ : ℝ[X]} {μ : Measure ℝ}
    {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ} (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) :
    let i1 : Fin (orthSpaceDim 2) := ⟨1, by decide⟩
    let j0 : Fin (orthSpaceDim 1) := ⟨0, by decide⟩
    jacobiA1 φ μ p q hp hq 1 ⟨1, by decide⟩ ⟨0, by decide⟩ = 0 ∧
      (jacobiA1 φ μ p q hp hq 1)ᵀ i1 j0 ≠ 0 := by
  intro i1 j0
  refine ⟨jacobiA1_one_eq_zero hOp hsupp ⟨1, by decide⟩ ⟨0, by decide⟩ (by simp), ?_⟩
  rw [Matrix.transpose_apply, jacobiA1_def, Matrix.of_apply, curveOrthonormalBasis_def,
    curveOrthonormalBasis_def, mul_smul_comm, curveInner_smul_left, curveInner_smul_right]
  have hs1 : (Real.sqrt (curveOrthNormSq hp hq 1 j0))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (curveOrthNormSq_pos hOp hOq 1 j0)).ne'
  have hs2 : (Real.sqrt (curveOrthNormSq hp hq 2 i1))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (curveOrthNormSq_pos hOp hOq 2 i1)).ne'
  refine mul_ne_zero hs1 (mul_ne_zero hs2 ?_)
  have hB1 : curveOrthBasis φ p q 1 j0 = algebraMap ℝ[X] (CoordinateRing φ) (p 1) := rfl
  have hB2 : curveOrthBasis φ p q 2 i1 = algebraMap ℝ[X] (CoordinateRing φ) (p 2) := by
    rw [curveOrthBasis_even_cast φ p q 0 i1]; rfl
  rw [hB1, hB2, x_def, ← map_mul, curveInner_algebraMap_eq]
  refine mul_ne_zero two_ne_zero ?_
  have h1 : (p 1).natDegree = 1 := hOp.natDegree_eq 1
  have h2 : (p 2).natDegree = 2 := hOp.natDegree_eq 2
  have h1_lc : (p 1).leadingCoeff ≠ 0 := hOp.leadingCoeff_ne_zero 1
  have h2_lc : (p 2).leadingCoeff ≠ 0 := hOp.leadingCoeff_ne_zero 2
  let c : ℝ := (p 1).leadingCoeff / (p 2).leadingCoeff
  let r : ℝ[X] := X * p 1 - C c * p 2
  have hr_le : r.natDegree ≤ 2 :=
    (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (by rw [natDegree_X, h1]))
      ((natDegree_C_mul_le c _).trans h2.le))
  have hr_c2 : r.coeff 2 = 0 := by
    simp only [r, c, coeff_sub, coeff_X_mul, coeff_C_mul]
    rw [show (p 1).coeff 1 = (p 1).leadingCoeff by rw [leadingCoeff, h1],
      show (p 2).coeff 2 = (p 2).leadingCoeff by rw [leadingCoeff, h2],
      div_mul_cancel₀ _ h2_lc, sub_self]
  have hr_lt : r.natDegree < 2 := by
    rcases eq_or_ne r 0 with hr0 | hr0
    · simp [hr0]
    · exact lt_of_le_of_ne hr_le fun heq ↦
        Polynomial.leadingCoeff_ne_zero.mpr hr0 (by rw [leadingCoeff, heq]; exact hr_c2)
  have horth : ∫ x, r.eval x * (p 2).eval x ∂μ = 0 := integral_eval_mul_ortho_eq_zero hOp hr_lt
  have hsplit : ∫ x, r.eval x * (p 2).eval x ∂μ =
      (∫ x, (X * p 1).eval x * (p 2).eval x ∂μ) -
        c * ∫ x, (p 2).eval x * (p 2).eval x ∂μ := by
    have hfun : (fun x ↦ r.eval x * (p 2).eval x) =
        fun x ↦ (X * p 1).eval x * (p 2).eval x - c * ((p 2).eval x * (p 2).eval x) := by
      ext x; simp only [r, eval_sub, eval_mul, eval_C]; ring
    rw [hfun, integral_sub (hOp.integrable_eval_mul (X * p 1) (p 2))
      ((hOp.integrable_eval_mul (p 2) (p 2)).const_mul c), integral_const_mul]
  rw [horth, eq_comm, sub_eq_zero] at hsplit
  have hsq : ∫ x, (p 2).eval x * (p 2).eval x ∂μ = hp 2 := by
    have h := hOp.integral_mul_eq 2 2
    rwa [ite_eq_left rfl] at h
  rw [hsplit, hsq]
  exact mul_ne_zero (div_ne_zero h1_lc h2_lc) (hOp.normSq_pos 2).ne'

end SparsityPatterns

end Papers.arxiv_2011_10884
