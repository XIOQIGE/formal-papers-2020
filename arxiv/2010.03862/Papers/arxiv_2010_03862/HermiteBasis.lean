module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Moucouf, S. Zriaa, "New approaches for
   solving linear confluent Vandermonde systems and inverse of their corresponding matrices via
   Taylor's expansion", arXiv:2010.03862 (v1), https://arxiv.org/abs/2010.03862. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.RatFunc.Derivative
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Polynomial.DegreeLT

/-!
# Generalized Hermite Basis and Single-Node Confluent Vandermonde Matrices

This module formalizes under standard Lean axioms the polynomial and rational-function
foundations for inverting confluent Vandermonde matrices via Taylor expansion:

1. The canonical monomial basis `canonicalDegreeLTBasis` of `Polynomial.degreeLT F n`, the Taylor
   derivative coefficient formula at `0`, and iterated derivatives of monomials.
2. Rectangular confluent node blocks `confluentNodeBlock`, the single-node confluent Vandermonde
   matrix `singleConfluentVandermonde` and its explicit inverse `singleConfluentVandermondeInv`,
   and the shifted monomial basis `shiftedMonomialBasis` whose transposed change-of-basis matrix
   is `singleConfluentVandermonde`.
3. The node polynomial `nodePoly`, cofactor polynomials `cofactorPoly`, rational reciprocals
   `invCofactorRatFunc`, their iterated formal derivatives `invCofactorIterDerivEval` (including
   the closed form for single-power cofactors), and the generalized Hermite basis polynomials
   `hermiteBasisPoly` together with their iterated-derivative Kronecker delta property.
4. The generalized Hermite basis `hermiteBasis` (and `Fin n`-reindexed `hermiteFinBasis`) of
   `Polynomial.degreeLT F (∑ j, m j)`, Spitzbart's generalized Hermite interpolation formula,
   the partition-of-unity identity, the partial-fraction expansion of `(nodePoly α m)⁻¹` in
   `RatFunc F`, and the specialization to Lagrange basis polynomials when all multiplicities are
   `1`.

## Main declarations

- `Papers.arxiv_2010_03862.canonicalDegreeLTBasis`: canonical monomial basis of
  `Polynomial.degreeLT F n`.
- `Papers.arxiv_2010_03862.coeff_eq_inv_factorial_mul_iterDeriv_eval_zero`,
  `Papers.arxiv_2010_03862.eq_sum_iterDeriv_eval_zero_of_mem_degreeLT`,
  `Papers.arxiv_2010_03862.iterDeriv_X_pow_eval`: Taylor coefficient formula at `0` and monomial
  iterated-derivative evaluation.
- `Papers.arxiv_2010_03862.confluentNodeBlock`,
  `Papers.arxiv_2010_03862.singleConfluentVandermonde`,
  `Papers.arxiv_2010_03862.singleConfluentVandermondeInv`: confluent Vandermonde node block and
  single-node square matrix with its explicit inverse.
- `Papers.arxiv_2010_03862.shiftedMonomialPoly`,
  `Papers.arxiv_2010_03862.shiftedMonomialBasis`,
  `Papers.arxiv_2010_03862.transpose_toMatrix_shiftedMonomialBasis`,
  `Papers.arxiv_2010_03862.singleConfluentVandermonde_mul_inv`,
  `Papers.arxiv_2010_03862.singleConfluentVandermondeInv_mul`,
  `Papers.arxiv_2010_03862.isUnit_singleConfluentVandermonde`,
  `Papers.arxiv_2010_03862.singleConfluentVandermonde_inv`: shifted monomial basis and explicit
  inversion of the single-node confluent Vandermonde matrix.
- `Papers.arxiv_2010_03862.nodePoly`, `Papers.arxiv_2010_03862.cofactorPoly`,
  `Papers.arxiv_2010_03862.invCofactorRatFunc`,
  `Papers.arxiv_2010_03862.invCofactorIterDerivEval`,
  `Papers.arxiv_2010_03862.invCofactorIterDerivEval_of_cofactorPoly_eq_pow`,
  `Papers.arxiv_2010_03862.hermiteBasisPoly`: node polynomial, cofactors, rational reciprocals,
  and generalized Hermite basis polynomials.
- `Papers.arxiv_2010_03862.iterDeriv_hermiteBasisPoly_eval`,
  `Papers.arxiv_2010_03862.iterDeriv_hermiteBasisPoly_eval_counterexample`: Kronecker delta
  property of iterated derivatives for `l < m i` and sharpness counterexample for `l ≥ m i`.
- `Papers.arxiv_2010_03862.hermiteBasis`, `Papers.arxiv_2010_03862.hermiteFinBasis`,
  `Papers.arxiv_2010_03862.eq_sum_hermiteBasisPoly`,
  `Papers.arxiv_2010_03862.hermiteBasis_repr_apply`: generalized Hermite basis of
  `Polynomial.degreeLT F (∑ j, m j)` and Spitzbart's interpolation formula.
- `Papers.arxiv_2010_03862.sum_hermiteBasisPoly_zero_eq_one`,
  `Papers.arxiv_2010_03862.inv_nodePoly_eq_sum_partialFractions`,
  `Papers.arxiv_2010_03862.hermiteBasisPoly_ones_eq_lagrangeBasis`: partition of unity,
  explicit partial-fraction decomposition in `RatFunc F`, and specialization to `Lagrange.basis`.

## Source correspondence

- `arXiv:2010.03862v1` (`main.tex`, lines 55–76, equations (2.1)–(2.5)):
  `nodePoly`, `cofactorPoly`, `invCofactorRatFunc`, `invCofactorIterDerivEval`,
  `hermiteBasisPoly`, `iterDeriv_hermiteBasisPoly_eval`, `eq_sum_hermiteBasisPoly`.
- `arXiv:2010.03862v1` (`main.tex`, lines 82–95):
  `confluentNodeBlock`, `confluentNodeBlock_apply_eq_choose_mul_pow`,
  `confluentNodeBlock_apply_eq_iterDeriv`.
- `arXiv:2010.03862v1` (`main.tex`, lines 98–134, Proposition 2.1):
  `shiftedMonomialPoly`, `shiftedMonomialPoly_eq_sum`, `shiftedMonomialBasis`,
  `singleConfluentVandermonde`, `singleConfluentVandermondeInv`,
  `transpose_toMatrix_shiftedMonomialBasis`, `singleConfluentVandermonde_mul_inv`,
  `singleConfluentVandermondeInv_mul`, `isUnit_singleConfluentVandermonde`,
  `singleConfluentVandermonde_inv`.
- `arXiv:2010.03862v1` (`main.tex`, lines 136–152, Theorem 2.2):
  `hermiteBasis`, `hermiteFinBasis`.
- `arXiv:2010.03862v1` (`main.tex`, lines 153–166, Remark 2.3):
  `hermiteBasis_repr_apply`, `sum_hermiteBasisPoly_zero_eq_one`,
  `inv_nodePoly_eq_sum_partialFractions`.
- `arXiv:2010.03862v1` (`main.tex`, lines 209–211 and 231–235):
  `iterDeriv_X_pow_eval`, `coeff_eq_inv_factorial_mul_iterDeriv_eval_zero`,
  `eq_sum_iterDeriv_eval_zero_of_mem_degreeLT`.
- `arXiv:2010.03862v1` (`main.tex`, lines 320–327 and 466–472):
  `invCofactorIterDerivEval_of_cofactorPoly_eq_pow`,
  `hermiteBasisPoly_ones_eq_lagrangeBasis`.

## Formalization Notes

- In `arXiv:2010.03862v1` (`main.tex`, line 71 and lines 147–148), the derivative-evaluation
  identity $L_{j, k_j}^{(l)}(\alpha_i)[P] = l! \, \delta_{i j} \, \delta_{l k_j}$ is stated
  without an upper bound on $l$ on line 71 and applied for all
  $l \le \max(m_1 - 1, \ldots, m_s - 1)$ at an arbitrary node $\alpha_r$ on lines 147–148. At node
  $\alpha_i$, the identity holds for derivative orders $l < m_i$ (`iterDeriv_hermiteBasisPoly_eval`,
  which suffices for the linear-independence proof in Theorem 2.2 by restricting to $l < m_r$ at
  each node $\alpha_r$). When $m_i \le l \le \max_q (m_q - 1)$, $L_{j, k_j}^{(l)}(\alpha_i)[P]$
  need not vanish: for $\mathbb{F} = \mathbb{Q}$, $\alpha = (0, 1)$, $m = (3, 1)$, $j = 0$,
  $k = 0$, $i = 1$, and $l = 1 \le \max(2, 0)$, one has $L_{0, 0}(x) = 1 - x^3$ and
  $L_{0, 0}^{(1)}(1) = -3 \ne 0$ (`iterDeriv_hermiteBasisPoly_eval_counterexample`). See
  `README.md` (`## Formalization Notes`) for details.
-/

public section

open Polynomial
open scoped BigOperators Matrix

namespace Papers.arxiv_2010_03862

/-! ### 1. Canonical monomial basis of `Polynomial.degreeLT` and iterated derivatives -/

section CanonicalBasis

/-- The canonical monomial basis $(1, X, \ldots, X^{n-1})$ of the submodule
`Polynomial.degreeLT F n` of polynomials of degree strictly less than $n$. -/
noncomputable def canonicalDegreeLTBasis (F : Type*) [CommRing F] (n : ℕ) :
    Module.Basis (Fin n) F (Polynomial.degreeLT F n) :=
  Polynomial.degreeLT.basis F n

/-- Definitional unfolding of `canonicalDegreeLTBasis`. -/
theorem canonicalDegreeLTBasis_def (F : Type*) [CommRing F] (n : ℕ) :
    canonicalDegreeLTBasis F n = Polynomial.degreeLT.basis F n := by rfl

@[simp, grind =]
theorem coe_canonicalDegreeLTBasis_apply {F : Type*} [CommRing F] {n : ℕ} (i : Fin n) :
    ((canonicalDegreeLTBasis F n i : Polynomial.degreeLT F n) : F[X]) = X ^ i.val :=
  Polynomial.degreeLT.basis_val i

@[simp, grind =]
theorem canonicalDegreeLTBasis_repr_apply {F : Type*} [CommRing F] {n : ℕ}
    (p : Polynomial.degreeLT F n) (i : Fin n) :
    (canonicalDegreeLTBasis F n).repr p i = (p : F[X]).coeff i.val := by rfl

/-- Over a commutative ring, evaluating the $k$-th formal derivative of $X^r$ at $\alpha$ yields
$k! \binom{r}{k} \alpha^{r - k}$ (vanishing automatically when $k > r$). -/
theorem iterDeriv_X_pow_eval {F : Type*} [CommRing F] (r k : ℕ) (α : F) :
    (Polynomial.derivative^[k] (X ^ r : F[X])).eval α =
      (k.factorial : F) * ((r.choose k : F) * α ^ (r - k)) := by
  rw [Polynomial.iterate_derivative_X_pow_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, mul_assoc]

/-- Over a field of characteristic zero, the $i$-th coefficient of a polynomial $p \in F[X]$ equals
$(i!)^{-1} p^{(i)}(0)$. -/
theorem coeff_eq_inv_factorial_mul_iterDeriv_eval_zero {F : Type*} [Field F] [CharZero F]
    (p : F[X]) (i : ℕ) :
    p.coeff i = ((i.factorial : F))⁻¹ * (Polynomial.derivative^[i] p).eval 0 := by
  have h0 : (Polynomial.derivative^[i] p).eval 0 = (i.factorial : F) * p.coeff i := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul]
  rw [h0, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr i.factorial_ne_zero)]

/-- Over a field of characteristic zero, every polynomial $p \in \mathrm{degreeLT}\,F\,n$ equals
its Maclaurin expansion $\sum_{i=0}^{n-1} \frac{p^{(i)}(0)}{i!} X^i$. -/
theorem eq_sum_iterDeriv_eval_zero_of_mem_degreeLT {F : Type*} [Field F] [CharZero F] {n : ℕ}
    {p : F[X]} (hp : p ∈ Polynomial.degreeLT F n) :
    p = ∑ i ∈ Finset.range n,
      C (((i.factorial : F))⁻¹ * (Polynomial.derivative^[i] p).eval 0) * X ^ i := by
  ext k
  have hsum :
      (∑ i ∈ Finset.range n,
        C (((i.factorial : F))⁻¹ * (Polynomial.derivative^[i] p).eval 0) * X ^ i).coeff k =
      ∑ i ∈ Finset.range n,
        (C (((i.factorial : F))⁻¹ * (Polynomial.derivative^[i] p).eval 0) * X ^ i).coeff k :=
    map_sum (Polynomial.lcoeff F k) _ _
  rw [hsum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_boole]
  rw [Finset.sum_ite_eq (Finset.range n) k]
  split_ifs with hk
  · exact coeff_eq_inv_factorial_mul_iterDeriv_eval_zero p k
  · rw [Finset.mem_range] at hk; push Not at hk
    exact Polynomial.coeff_eq_zero_of_degree_lt
      ((Polynomial.mem_degreeLT.mp hp).trans_le (Nat.cast_le.mpr hk))

end CanonicalBasis

/-! ### 2. Confluent node block and single-node confluent Vandermonde matrix -/

section SingleConfluentVandermonde

/-- The $n \times m$ confluent Vandermonde block $V_G((X - \alpha)^m)$ associated with a node
$\alpha \in F$, with $(i, j)$ entry $\binom{i}{j} \alpha^{i - j}$ for $j \le i$ and $0$
otherwise. -/
def confluentNodeBlock {F : Type*} [CommRing F] (n m : ℕ) (α : F) : Matrix (Fin n) (Fin m) F :=
  Matrix.of fun i j ↦
    if j.val ≤ i.val then (i.val.choose j.val : F) * α ^ (i.val - j.val) else 0

/-- Definitional unfolding of `confluentNodeBlock`. -/
theorem confluentNodeBlock_def {F : Type*} [CommRing F] (n m : ℕ) (α : F) :
    confluentNodeBlock n m α = Matrix.of fun i j ↦
      if j.val ≤ i.val then (i.val.choose j.val : F) * α ^ (i.val - j.val) else 0 := by rfl

@[simp, grind =]
theorem confluentNodeBlock_apply {F : Type*} [CommRing F] (n m : ℕ) (α : F)
    (i : Fin n) (j : Fin m) :
    confluentNodeBlock n m α i j =
      if j.val ≤ i.val then (i.val.choose j.val : F) * α ^ (i.val - j.val) else 0 := by rfl

/-- Since $\binom{i}{j} = 0$ for $j > i$, the $(i, j)$ entry of `confluentNodeBlock n m α` is
unconditionally $\binom{i}{j} \alpha^{i - j}$. -/
theorem confluentNodeBlock_apply_eq_choose_mul_pow {F : Type*} [CommRing F] (n m : ℕ) (α : F)
    (i : Fin n) (j : Fin m) :
    confluentNodeBlock n m α i j = (i.val.choose j.val : F) * α ^ (i.val - j.val) := by
  rw [confluentNodeBlock_apply]
  split_ifs with h
  · rfl
  · push Not at h; rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]

/-- Over a field of characteristic zero, the $(i, j)$ entry of `confluentNodeBlock n m α` equals
$(j!)^{-1} (X^i)^{(j)}(\alpha)$. -/
theorem confluentNodeBlock_apply_eq_iterDeriv {F : Type*} [Field F] [CharZero F] (n m : ℕ)
    (α : F) (i : Fin n) (j : Fin m) :
    confluentNodeBlock n m α i j =
      ((j.val.factorial : F))⁻¹ *
        (Polynomial.derivative^[j.val] (X ^ i.val : F[X])).eval α := by
  rw [confluentNodeBlock_apply_eq_choose_mul_pow, iterDeriv_X_pow_eval,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr j.val.factorial_ne_zero)]

/-- The square $n \times n$ single-node confluent Vandermonde matrix $V_G((X - \alpha)^n)$. -/
def singleConfluentVandermonde {F : Type*} [CommRing F] (n : ℕ) (α : F) :
    Matrix (Fin n) (Fin n) F :=
  confluentNodeBlock n n α

/-- Definitional unfolding of `singleConfluentVandermonde`. -/
theorem singleConfluentVandermonde_def {F : Type*} [CommRing F] (n : ℕ) (α : F) :
    singleConfluentVandermonde n α = confluentNodeBlock n n α := by rfl

@[simp, grind =]
theorem singleConfluentVandermonde_apply {F : Type*} [CommRing F] (n : ℕ) (α : F) (i j : Fin n) :
    singleConfluentVandermonde n α i j =
      if j.val ≤ i.val then (i.val.choose j.val : F) * α ^ (i.val - j.val) else 0 := by rfl

/-- The explicit inverse matrix $V_G((X + \alpha)^n) = \mathrm{confluentNodeBlock}\,n\,n\,(-\alpha)$
of the single-node confluent Vandermonde matrix `singleConfluentVandermonde n α`. -/
def singleConfluentVandermondeInv {F : Type*} [CommRing F] (n : ℕ) (α : F) :
    Matrix (Fin n) (Fin n) F :=
  confluentNodeBlock n n (-α)

/-- Definitional unfolding of `singleConfluentVandermondeInv`. -/
theorem singleConfluentVandermondeInv_def {F : Type*} [CommRing F] (n : ℕ) (α : F) :
    singleConfluentVandermondeInv n α = confluentNodeBlock n n (-α) := by rfl

@[simp, grind =]
theorem singleConfluentVandermondeInv_apply {F : Type*} [CommRing F] (n : ℕ) (α : F)
    (i j : Fin n) :
    singleConfluentVandermondeInv n α i j =
      if j.val ≤ i.val then (i.val.choose j.val : F) * (-α) ^ (i.val - j.val) else 0 := by rfl

/-- The $i$-th shifted monomial polynomial $L_i(X) = (X - \alpha)^i \in F[X]$. -/
noncomputable def shiftedMonomialPoly {F : Type*} [CommRing F] (α : F) (i : ℕ) : F[X] :=
  (X - C α) ^ i

/-- Definitional unfolding of `shiftedMonomialPoly`. -/
theorem shiftedMonomialPoly_def {F : Type*} [CommRing F] (α : F) (i : ℕ) :
    shiftedMonomialPoly α i = (X - C α) ^ i := by rfl

/-- Binomial expansion $(X - \alpha)^i = \sum_{j=0}^i \binom{i}{j} (-\alpha)^{i - j} X^j$ of
`shiftedMonomialPoly α i` in the canonical monomial basis. -/
theorem shiftedMonomialPoly_eq_sum {F : Type*} [CommRing F] (α : F) (i : ℕ) :
    shiftedMonomialPoly α i =
      ∑ j ∈ Finset.range (i + 1), C ((i.choose j : F) * (-α) ^ (i - j)) * X ^ j := by
  rw [shiftedMonomialPoly_def, sub_eq_add_neg, ← C_neg, add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [C_mul, C_pow, C_eq_natCast]; ring

/-- The shifted monomial basis $((X - \alpha)^0, (X - \alpha)^1, \ldots, (X - \alpha)^{n-1})$ of
`Polynomial.degreeLT F n`. -/
noncomputable def shiftedMonomialBasis (F : Type*) [CommRing F] (n : ℕ) (α : F) :
    Module.Basis (Fin n) F (Polynomial.degreeLT F n) :=
  (canonicalDegreeLTBasis F n).map (Polynomial.taylorLinearEquiv (-α) n)

/-- Definitional unfolding of `shiftedMonomialBasis`. -/
theorem shiftedMonomialBasis_def (F : Type*) [CommRing F] (n : ℕ) (α : F) :
    shiftedMonomialBasis F n α =
      (canonicalDegreeLTBasis F n).map (Polynomial.taylorLinearEquiv (-α) n) := by rfl

@[simp, grind =]
theorem coe_shiftedMonomialBasis_apply {F : Type*} [CommRing F] {n : ℕ} (α : F) (i : Fin n) :
    ((shiftedMonomialBasis F n α i : Polynomial.degreeLT F n) : F[X]) = (X - C α) ^ i.val := by
  rw [shiftedMonomialBasis_def, Module.Basis.map_apply]
  change Polynomial.taylor (-α) ((canonicalDegreeLTBasis F n i : Polynomial.degreeLT F n) : F[X]) =
    (X - C α) ^ i.val
  rw [coe_canonicalDegreeLTBasis_apply, Polynomial.taylor_X_pow, C_neg, ← sub_eq_add_neg]

/-- Each vector of `shiftedMonomialBasis F n α` coerces to `shiftedMonomialPoly α i.val`. -/
theorem coe_shiftedMonomialBasis_apply_eq_shiftedMonomialPoly {F : Type*} [CommRing F] {n : ℕ}
    (α : F) (i : Fin n) :
    ((shiftedMonomialBasis F n α i : Polynomial.degreeLT F n) : F[X]) =
      shiftedMonomialPoly α i.val :=
  coe_shiftedMonomialBasis_apply α i

private theorem coeff_taylor_X_pow {F : Type*} [CommRing F] (β : F) (r k : ℕ) :
    (Polynomial.taylor β (X ^ r : F[X])).coeff k = (r.choose k : F) * β ^ (r - k) := by
  have hXr : (X ^ r : F[X]) = Polynomial.monomial r 1 := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, C_1, one_mul]
  rw [Polynomial.taylor_coeff, hXr, Polynomial.hasseDeriv_monomial, Polynomial.eval_monomial,
    mul_one]

/-- The transpose of the change-of-basis matrix from `shiftedMonomialBasis F n α` to
`canonicalDegreeLTBasis F n` equals `singleConfluentVandermonde n α`. -/
theorem transpose_toMatrix_shiftedMonomialBasis {F : Type*} [CommRing F] (n : ℕ) (α : F) :
    ((shiftedMonomialBasis F n α).toMatrix (canonicalDegreeLTBasis F n))ᵀ =
      singleConfluentVandermonde n α := by
  ext i j
  rw [Matrix.transpose_apply, Module.Basis.toMatrix_apply, shiftedMonomialBasis_def,
    Module.Basis.map_repr, LinearEquiv.trans_apply, Polynomial.taylorLinearEquiv_symm, neg_neg,
    canonicalDegreeLTBasis_repr_apply]
  change (Polynomial.taylor α
      ((canonicalDegreeLTBasis F n i : Polynomial.degreeLT F n) : F[X])).coeff j.val =
    singleConfluentVandermonde n α i j
  rw [coe_canonicalDegreeLTBasis_apply, coeff_taylor_X_pow, singleConfluentVandermonde_def,
    confluentNodeBlock_apply_eq_choose_mul_pow]

/-- The transpose of the change-of-basis matrix from `canonicalDegreeLTBasis F n` to
`shiftedMonomialBasis F n α` equals `singleConfluentVandermondeInv n α`. -/
theorem transpose_toMatrix_canonicalDegreeLTBasis_shiftedMonomialBasis {F : Type*} [CommRing F]
    (n : ℕ) (α : F) :
    ((canonicalDegreeLTBasis F n).toMatrix (shiftedMonomialBasis F n α))ᵀ =
      singleConfluentVandermondeInv n α := by
  ext i j
  rw [Matrix.transpose_apply, Module.Basis.toMatrix_apply, canonicalDegreeLTBasis_repr_apply,
    coe_shiftedMonomialBasis_apply, sub_eq_add_neg, ← C_neg, ← Polynomial.taylor_X_pow,
    coeff_taylor_X_pow, singleConfluentVandermondeInv_def,
    confluentNodeBlock_apply_eq_choose_mul_pow]

/-- Right-inverse identity $V_G((X - \alpha)^n) \, V_G((X + \alpha)^n) = I_n$. -/
theorem singleConfluentVandermonde_mul_inv {F : Type*} [CommRing F] (n : ℕ) (α : F) :
    singleConfluentVandermonde n α * singleConfluentVandermondeInv n α = 1 := by
  rw [← transpose_toMatrix_shiftedMonomialBasis,
    ← transpose_toMatrix_canonicalDegreeLTBasis_shiftedMonomialBasis,
    ← Matrix.transpose_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]

/-- Left-inverse identity $V_G((X + \alpha)^n) \, V_G((X - \alpha)^n) = I_n$. -/
theorem singleConfluentVandermondeInv_mul {F : Type*} [CommRing F] (n : ℕ) (α : F) :
    singleConfluentVandermondeInv n α * singleConfluentVandermonde n α = 1 := by
  rw [← transpose_toMatrix_shiftedMonomialBasis,
    ← transpose_toMatrix_canonicalDegreeLTBasis_shiftedMonomialBasis,
    ← Matrix.transpose_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]

/-- The single-node confluent Vandermonde matrix `singleConfluentVandermonde n α` is a unit in the
matrix ring $M_n(F)$ over any commutative ring $F$. -/
theorem isUnit_singleConfluentVandermonde {F : Type*} [CommRing F] (n : ℕ) (α : F) :
    IsUnit (singleConfluentVandermonde n α) :=
  ⟨⟨singleConfluentVandermonde n α, singleConfluentVandermondeInv n α,
    singleConfluentVandermonde_mul_inv n α, singleConfluentVandermondeInv_mul n α⟩, rfl⟩

/-- The nonsingular inverse of `singleConfluentVandermonde n α` equals
`singleConfluentVandermondeInv n α`. -/
theorem singleConfluentVandermonde_inv {F : Type*} [CommRing F] (n : ℕ) (α : F) :
    (singleConfluentVandermonde n α)⁻¹ = singleConfluentVandermondeInv n α := by
  let _ : Invertible (singleConfluentVandermonde n α) :=
    ⟨singleConfluentVandermondeInv n α,
      singleConfluentVandermondeInv_mul n α, singleConfluentVandermonde_mul_inv n α⟩
  rw [← Matrix.mul_one (singleConfluentVandermonde n α)⁻¹, ← singleConfluentVandermonde_mul_inv n α,
    ← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]

end SingleConfluentVandermonde

/-! ### 3. Node polynomial, cofactors, rational reciprocals, and Hermite basis polynomials -/

section NodeAndCofactor

private theorem eval_sum_finset {F : Type*} [CommRing F] {ι : Type*} (s : Finset ι)
    (f : ι → F[X]) (a : F) : (∑ i ∈ s, f i).eval a = ∑ i ∈ s, (f i).eval a :=
  map_sum (Polynomial.evalRingHom a) f s

private theorem iterDeriv_eval_eq_zero_of_pow_dvd {F : Type*} [CommRing F] {p : F[X]} {a : F}
    {M k : ℕ} (hdvd : (X - C a) ^ M ∣ p) (hk : k < M) :
    (Polynomial.derivative^[k] p).eval a = 0 := by
  have hsub := Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd k hdvd
  exact Polynomial.dvd_iff_isRoot.mp <|
    dvd_trans (by simpa only [pow_one] using pow_dvd_pow (X - C a) (by omega : 1 ≤ M - k)) hsub

/-- The monic confluent node polynomial $P(X) = \prod_{i=0}^{s-1} (X - \alpha_i)^{m_i}$. -/
noncomputable def nodePoly {F : Type*} [CommRing F] {s : ℕ} (α : Fin s → F) (m : Fin s → ℕ) :
    F[X] :=
  ∏ i : Fin s, (X - C (α i)) ^ m i

/-- Definitional unfolding of `nodePoly`. -/
theorem nodePoly_def {F : Type*} [CommRing F] {s : ℕ} (α : Fin s → F) (m : Fin s → ℕ) :
    nodePoly α m = ∏ i : Fin s, (X - C (α i)) ^ m i := by rfl

/-- The node polynomial `nodePoly α m` is monic. -/
theorem monic_nodePoly {F : Type*} [CommRing F] {s : ℕ} (α : Fin s → F) (m : Fin s → ℕ) :
    (nodePoly α m).Monic :=
  Polynomial.monic_prod_of_monic Finset.univ _ fun i _ ↦ (Polynomial.monic_X_sub_C (α i)).pow (m i)

/-- Over a nontrivial commutative ring, `nodePoly α m` has degree $\sum_i m_i$. -/
theorem natDegree_nodePoly {F : Type*} [CommRing F] [Nontrivial F] {s : ℕ} (α : Fin s → F)
    (m : Fin s → ℕ) : (nodePoly α m).natDegree = ∑ i : Fin s, m i := by
  rw [nodePoly_def, Polynomial.natDegree_prod_of_monic Finset.univ _
    (fun i _ ↦ (Polynomial.monic_X_sub_C (α i)).pow (m i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(Polynomial.monic_X_sub_C (α i)).natDegree_pow (m i), Polynomial.natDegree_X_sub_C, mul_one]

/-- Each primary factor $(X - \alpha_j)^{m_j}$ divides `nodePoly α m`. -/
theorem pow_X_sub_C_dvd_nodePoly {F : Type*} [CommRing F] {s : ℕ} (α : Fin s → F)
    (m : Fin s → ℕ) (j : Fin s) : (X - C (α j)) ^ m j ∣ nodePoly α m :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ j)

/-- Every formal derivative of `nodePoly α m` of order $k < m_j$ vanishes at $\alpha_j$. -/
theorem iterDeriv_nodePoly_eval_eq_zero {F : Type*} [CommRing F] {s : ℕ} (α : Fin s → F)
    (m : Fin s → ℕ) (j : Fin s) {k : ℕ} (hk : k < m j) :
    (Polynomial.derivative^[k] (nodePoly α m)).eval (α j) = 0 :=
  iterDeriv_eval_eq_zero_of_pow_dvd (pow_X_sub_C_dvd_nodePoly α m j) hk

/-- The $j$-th cofactor polynomial $P_j(X) = \prod_{i \ne j} (X - \alpha_i)^{m_i}$. -/
noncomputable def cofactorPoly {F : Type*} [CommRing F] {s : ℕ} (α : Fin s → F)
    (m : Fin s → ℕ) (j : Fin s) : F[X] :=
  ∏ i ∈ Finset.univ.erase j, (X - C (α i)) ^ m i

/-- Definitional unfolding of `cofactorPoly`. -/
theorem cofactorPoly_def {F : Type*} [CommRing F] {s : ℕ} (α : Fin s → F) (m : Fin s → ℕ)
    (j : Fin s) : cofactorPoly α m j = ∏ i ∈ Finset.univ.erase j, (X - C (α i)) ^ m i := by rfl

/-- Each cofactor polynomial `cofactorPoly α m j` is monic. -/
theorem monic_cofactorPoly {F : Type*} [CommRing F] {s : ℕ} (α : Fin s → F) (m : Fin s → ℕ)
    (j : Fin s) : (cofactorPoly α m j).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C (α i)).pow (m i)

/-- Over a nontrivial commutative ring, `cofactorPoly α m j` has degree $\sum_{i \ne j} m_i$. -/
theorem natDegree_cofactorPoly {F : Type*} [CommRing F] [Nontrivial F] {s : ℕ} (α : Fin s → F)
    (m : Fin s → ℕ) (j : Fin s) :
    (cofactorPoly α m j).natDegree = ∑ i ∈ Finset.univ.erase j, m i := by
  rw [cofactorPoly_def, Polynomial.natDegree_prod_of_monic _ _
    (fun i _ ↦ (Polynomial.monic_X_sub_C (α i)).pow (m i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(Polynomial.monic_X_sub_C (α i)).natDegree_pow (m i), Polynomial.natDegree_X_sub_C, mul_one]

/-- Factorization $P(X) = P_j(X) (X - \alpha_j)^{m_j}$ of `nodePoly` at node $j$. -/
theorem nodePoly_eq_cofactorPoly_mul {F : Type*} [CommRing F] {s : ℕ} (α : Fin s → F)
    (m : Fin s → ℕ) (j : Fin s) : nodePoly α m = cofactorPoly α m j * (X - C (α j)) ^ m j :=
  (Finset.prod_erase_mul Finset.univ (fun i ↦ (X - C (α i)) ^ m i) (Finset.mem_univ j)).symm

/-- For $i \ne j$, $(X - \alpha_i)^{m_i}$ divides `cofactorPoly α m j`. -/
theorem pow_X_sub_C_dvd_cofactorPoly_of_ne {F : Type*} [CommRing F] {s : ℕ} (α : Fin s → F)
    (m : Fin s → ℕ) {i j : Fin s} (hij : i ≠ j) :
    (X - C (α i)) ^ m i ∣ cofactorPoly α m j :=
  Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)

/-- Over an integral domain, if the nodes $\alpha$ are pairwise distinct, then
$P_j(\alpha_j) \ne 0$. -/
theorem eval_cofactorPoly_ne_zero {F : Type*} [CommRing F] [IsDomain F] {s : ℕ} {α : Fin s → F}
    (hα : Function.Injective α) (m : Fin s → ℕ) (j : Fin s) :
    (cofactorPoly α m j).eval (α j) ≠ 0 := by
  rw [cofactorPoly_def, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro i hi
  rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact pow_ne_zero (m i) (sub_ne_zero.mpr (hα.ne (Finset.mem_erase.mp hi).1.symm))

end NodeAndCofactor

section HermiteBasisPoly

/-- The rational function $g_j(X) = P_j(X)^{-1} \in F(X)$ reciprocal to `cofactorPoly α m j`. -/
noncomputable def invCofactorRatFunc {F : Type*} [Field F] {s : ℕ} (α : Fin s → F)
    (m : Fin s → ℕ) (j : Fin s) : RatFunc F :=
  (algebraMap F[X] (RatFunc F) (cofactorPoly α m j))⁻¹

/-- Definitional unfolding of `invCofactorRatFunc`. -/
theorem invCofactorRatFunc_def {F : Type*} [Field F] {s : ℕ} (α : Fin s → F) (m : Fin s → ℕ)
    (j : Fin s) :
    invCofactorRatFunc α m j = (algebraMap F[X] (RatFunc F) (cofactorPoly α m j))⁻¹ := by rfl

/-- Evaluation $g_j^{(i)}(\alpha_j) \in F$ of the $i$-th formal derivative of `invCofactorRatFunc`
at the node $\alpha_j$. -/
noncomputable def invCofactorIterDerivEval {F : Type*} [Field F] {s : ℕ} (α : Fin s → F)
    (m : Fin s → ℕ) (j : Fin s) (i : ℕ) : F :=
  RatFunc.eval (RingHom.id F) (α j) (RatFunc.deriv^[i] (invCofactorRatFunc α m j))

/-- Definitional unfolding of `invCofactorIterDerivEval`. -/
theorem invCofactorIterDerivEval_def {F : Type*} [Field F] {s : ℕ} (α : Fin s → F)
    (m : Fin s → ℕ) (j : Fin s) (i : ℕ) :
    invCofactorIterDerivEval α m j i =
      RatFunc.eval (RingHom.id F) (α j) (RatFunc.deriv^[i] (invCofactorRatFunc α m j)) := by rfl

@[simp]
theorem invCofactorIterDerivEval_zero {F : Type*} [Field F] {s : ℕ} (α : Fin s → F)
    (m : Fin s → ℕ) (j : Fin s) :
    invCofactorIterDerivEval α m j 0 = ((cofactorPoly α m j).eval (α j))⁻¹ := by
  have hz_eq : invCofactorRatFunc α m j =
      algebraMap F[X] (RatFunc F) 1 / algebraMap F[X] (RatFunc F) (cofactorPoly α m j) := by
    rw [map_one, one_div]; rfl
  obtain ⟨hnum, hden⟩ :=
    (RatFunc.num_eq_and_denom_eq_iff_eq_div isCoprime_one_left (monic_cofactorPoly α m j)).mpr
      hz_eq
  rw [invCofactorIterDerivEval_def, Function.iterate_zero_apply, RatFunc.eval, hnum, hden,
    Polynomial.eval₂_id, Polynomial.eval₂_id, Polynomial.eval_one, one_div]

private theorem ratFunc_eval_div {F : Type*} [Field F] {p q : F[X]} {a : F} (hq : q.eval a ≠ 0) :
    RatFunc.eval (RingHom.id F) a
      (algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q) = p.eval a / q.eval a := by
  have hq_ne : q ≠ 0 := fun h ↦ hq (by simp [h])
  set z : RatFunc F := algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q
  have hz_den : z.denom.eval a ≠ 0 := fun h0 ↦
    hq (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero ((RatFunc.denom_dvd hq_ne).2 ⟨p, rfl⟩) h0)
  have hcross : z.num * q = p * z.denom := (RatFunc.num_mul_eq_mul_denom_iff hq_ne).2 rfl
  have heval := congrArg (Polynomial.eval a) hcross
  simp only [Polynomial.eval_mul] at heval
  rwa [RatFunc.eval, Polynomial.eval₂_id, Polynomial.eval₂_id, div_eq_div_iff hz_den hq]

private theorem iterDeriv_inv_X_sub_C_pow {F : Type*} [Field F] (β : F) {d : ℕ} (hd : 0 < d)
    (i : ℕ) :
    RatFunc.deriv^[i] ((algebraMap F[X] (RatFunc F) ((X - C β) ^ d))⁻¹) =
      algebraMap F[X] (RatFunc F)
          (C ((-1 : F) ^ i * (i.factorial : F) * ((d + i - 1).choose (d - 1) : F))) /
        algebraMap F[X] (RatFunc F) ((X - C β) ^ (d + i)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  rw [Nat.succ_eq_add_one]
  induction i with
  | zero => simp [one_div]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, RatFunc.deriv_div]
    have hXne : (X - C β : F[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero β
    rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 (pow_ne_zero _ hXne)))
      (RatFunc.algebraMap_ne_zero (pow_ne_zero _ hXne)), ← map_mul, ← map_mul]
    congr 1
    have hbin : (i + 1).factorial * (m + 1 + (i + 1) - 1).choose m =
        i.factorial * (m + 1 + i - 1).choose m * (m + 1 + i) := by
      rw [show m + 1 + (i + 1) - 1 = m + (i + 1) by omega,
        show m + 1 + i - 1 = m + i by omega, Nat.choose_symm_add, Nat.choose_symm_add,
        Nat.factorial_succ, show m + (i + 1) = m + i + 1 by omega]
      linear_combination i.factorial * (Nat.add_one_mul_choose_eq (m + i) i).symm
    have hbinF : ((i + 1).factorial : F) * ((m + 1 + (i + 1) - 1).choose m : F) =
        (i.factorial : F) * ((m + 1 + i - 1).choose m : F) * ((m + 1 + i : ℕ) : F) := by
      have hcast := congrArg (Nat.cast (R := F)) hbin; push_cast at hcast ⊢; exact hcast
    have hpow_deriv : Polynomial.derivative ((X - C β) ^ (m + 1 + i)) =
        C ((m + 1 + i : ℕ) : F) * (X - C β) ^ (m + i) := by
      rw [show m + 1 + i = (m + i) + 1 by omega, Polynomial.derivative_pow_succ,
        Polynomial.derivative_X_sub_C, mul_one]; push_cast; ring
    simp only [Polynomial.derivative_C, zero_mul, zero_sub, hpow_deriv]
    have hpow1 : (X - C β) ^ (m + 1 + i) = (X - C β) ^ (m + i) * (X - C β) := by
      rw [← pow_succ]; congr 1; omega
    have hpow2 : (X - C β) ^ (m + 1 + (i + 1)) = (X - C β) ^ (m + i) * (X - C β) ^ 2 := by
      rw [← pow_add]; congr 1; omega
    have hconst : -C ((-1 : F) ^ i * (i.factorial : F) * ((m + 1 + i - 1).choose m : F)) *
          C ((m + 1 + i : ℕ) : F) =
        C ((-1 : F) ^ (i + 1) * ((i + 1).factorial : F) *
          ((m + 1 + (i + 1) - 1).choose m : F)) := by
      rw [← C_neg, ← C_mul]; congr 1
      rw [mul_assoc ((-1 : F) ^ (i + 1)), hbinF, pow_succ (-1 : F) i]; ring
    calc
      -(C ((-1 : F) ^ i * (i.factorial : F) * ((m + 1 + i - 1).choose m : F)) *
          (C ((m + 1 + i : ℕ) : F) * (X - C β) ^ (m + i))) * (X - C β) ^ (m + 1 + (i + 1))
        = (-C ((-1 : F) ^ i * (i.factorial : F) * ((m + 1 + i - 1).choose m : F)) *
            C ((m + 1 + i : ℕ) : F)) *
            ((X - C β) ^ (m + i) * ((X - C β) ^ (m + i) * (X - C β) ^ 2)) := by rw [hpow2]; ring
      _ = C ((-1 : F) ^ (i + 1) * ((i + 1).factorial : F) *
            ((m + 1 + (i + 1) - 1).choose m : F)) * ((X - C β) ^ (m + 1 + i)) ^ 2 := by
          rw [hconst, hpow1]; ring

/-- Closed-form evaluation of $g_j^{(i)}(\alpha_j)$ when the cofactor polynomial is a single power
$(X - \beta)^d$ with $d > 0$ and $\alpha_j \ne \beta$:
$$g_j^{(i)}(\alpha_j) = \frac{(-1)^i \, i! \,
  \binom{d + i - 1}{d - 1}}{(\alpha_j - \beta)^{d + i}}.$$ -/
theorem invCofactorIterDerivEval_of_cofactorPoly_eq_pow {F : Type*} [Field F] {s : ℕ}
    (α : Fin s → F) (m : Fin s → ℕ) (j : Fin s) {β : F} {d : ℕ}
    (hcof : cofactorPoly α m j = (X - C β) ^ d) (hd : 0 < d) (hαβ : α j ≠ β) (i : ℕ) :
    invCofactorIterDerivEval α m j i =
      (-1 : F) ^ i * (i.factorial : F) * ((d + i - 1).choose (d - 1) : F) /
        (α j - β) ^ (d + i) := by
  rw [invCofactorIterDerivEval_def, invCofactorRatFunc_def, hcof,
    iterDeriv_inv_X_sub_C_pow β hd i]
  have hden : (((X - C β) ^ (d + i) : F[X])).eval (α j) ≠ 0 := by
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr hαβ)
  rw [ratFunc_eval_div hden, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]

/-- The generalized Hermite basis polynomial
$$L_{j, k}(X)[P] = P_j(X) (X - \alpha_j)^k \sum_{i=0}^{m_j - 1 - k}
  \frac{g_j^{(i)}(\alpha_j)}{i!} (X - \alpha_j)^i.$$ -/
noncomputable def hermiteBasisPoly {F : Type*} [Field F] {s : ℕ} (α : Fin s → F)
    (m : Fin s → ℕ) (j : Fin s) (k : ℕ) : F[X] :=
  cofactorPoly α m j * (X - C (α j)) ^ k *
    ∑ i ∈ Finset.range (m j - k),
      C (((i.factorial : F))⁻¹ * invCofactorIterDerivEval α m j i) * (X - C (α j)) ^ i

/-- Definitional unfolding of `hermiteBasisPoly`. -/
theorem hermiteBasisPoly_def {F : Type*} [Field F] {s : ℕ} (α : Fin s → F) (m : Fin s → ℕ)
    (j : Fin s) (k : ℕ) :
    hermiteBasisPoly α m j k =
      cofactorPoly α m j * (X - C (α j)) ^ k *
        ∑ i ∈ Finset.range (m j - k),
          C (((i.factorial : F))⁻¹ * invCofactorIterDerivEval α m j i) *
            (X - C (α j)) ^ i := by rfl

/-- For $k < m_j$, `hermiteBasisPoly α m j k` has degree strictly less than $\sum_i m_i$. -/
theorem hermiteBasisPoly_mem_degreeLT {F : Type*} [Field F] {s : ℕ} (α : Fin s → F)
    (m : Fin s → ℕ) (j : Fin s) {k : ℕ} (hk : k < m j) :
    hermiteBasisPoly α m j k ∈ Polynomial.degreeLT F (∑ i : Fin s, m i) := by
  rw [Polynomial.mem_degreeLT, hermiteBasisPoly_def]
  have hcof_deg : (cofactorPoly α m j).degree =
      ((∑ i ∈ Finset.univ.erase j, m i : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree (monic_cofactorPoly α m j).ne_zero, natDegree_cofactorPoly]
  have hpow_deg : ∀ r : ℕ, ((X - C (α j)) ^ r).degree = (r : WithBot ℕ) := fun r ↦ by
    rw [Polynomial.degree_eq_natDegree ((Polynomial.monic_X_sub_C (α j)).pow r).ne_zero,
      (Polynomial.monic_X_sub_C (α j)).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hsum_deg :
      (∑ i ∈ Finset.range (m j - k),
        C (((i.factorial : F))⁻¹ * invCofactorIterDerivEval α m j i) *
          (X - C (α j)) ^ i).degree ≤ ((m j - 1 - k : ℕ) : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun i hi ↦ ?_)
    rw [Finset.mem_range] at hi
    have hC :=
      Polynomial.degree_C_le (a := ((i.factorial : F))⁻¹ * invCofactorIterDerivEval α m j i)
    refine (Polynomial.degree_mul_le _ _).trans ((add_le_add_left hC _).trans ?_)
    rw [zero_add, hpow_deg i]; exact Nat.cast_le.mpr (by omega)
  have htotal := Finset.sum_erase_add Finset.univ m (Finset.mem_univ j)
  refine ((Polynomial.degree_mul_le _ _).trans
    (add_le_add (Polynomial.degree_mul_le _ _) hsum_deg)).trans_lt ?_
  rw [hcof_deg, hpow_deg k, ← Nat.cast_add, ← Nat.cast_add]
  exact Nat.cast_lt.mpr (by omega)

/-! #### Auxiliary rational-function calculus lemmas for the Hermite Kronecker delta identity -/

private noncomputable def invDerivNum {F : Type*} [Field F] (P : F[X]) : ℕ → F[X]
  | 0 => 1
  | i + 1 =>
    (invDerivNum P i).derivative * P - C ((i + 1 : ℕ) : F) * invDerivNum P i * P.derivative

private theorem ratFunc_iterDeriv_inv_algebraMap {F : Type*} [Field F] (P : F[X]) (i : ℕ) :
    RatFunc.deriv^[i] ((algebraMap F[X] (RatFunc F) P)⁻¹) =
      algebraMap F[X] (RatFunc F) (invDerivNum P i) /
        algebraMap F[X] (RatFunc F) (P ^ (i + 1)) := by
  by_cases hP : P = 0
  · subst hP; induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply', ih]; simp [zero_pow (Nat.succ_ne_zero _)]
  · induction i with
    | zero => simp [invDerivNum, one_div]
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, RatFunc.deriv_div,
        div_eq_div_iff (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 (pow_ne_zero _ hP)))
          (RatFunc.algebraMap_ne_zero (pow_ne_zero _ hP)), ← map_mul, ← map_mul]
      congr 1; rw [Polynomial.derivative_pow_succ]; dsimp only [invDerivNum]; push_cast; ring

private theorem ratFunc_iterDeriv_algebraMap {F : Type*} [Field F] (P : F[X]) (k : ℕ) :
    RatFunc.deriv^[k] (algebraMap F[X] (RatFunc F) P) =
      algebraMap F[X] (RatFunc F) (Polynomial.derivative^[k] P) := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, RatFunc.deriv_algebraMap, ih, Function.iterate_succ_apply]

private theorem ratFunc_deriv_sum {F : Type*} [Field F] {ι : Type*} (s : Finset ι)
    (f : ι → RatFunc F) : RatFunc.deriv (∑ x ∈ s, f x) = ∑ x ∈ s, RatFunc.deriv (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, RatFunc.deriv_add, ih, Finset.sum_insert ha]

private theorem ratFunc_iterate_deriv_mul {F : Type*} [Field F] (n : ℕ) (u v : RatFunc F) :
    RatFunc.deriv^[n] (u * v) =
      ∑ k ∈ Finset.range (n + 1), n.choose k • (RatFunc.deriv^[n - k] u * RatFunc.deriv^[k] v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ratFunc_deriv_sum]
    have hsplit : (∑ k ∈ Finset.range (n + 1),
          RatFunc.deriv (n.choose k • (RatFunc.deriv^[n - k] u * RatFunc.deriv^[k] v))) =
        (∑ k ∈ Finset.range (n + 1),
          n.choose k • (RatFunc.deriv^[n - k + 1] u * RatFunc.deriv^[k] v)) +
        ∑ k ∈ Finset.range (n + 1),
          n.choose k • (RatFunc.deriv^[n - k] u * RatFunc.deriv^[k + 1] v) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [RatFunc.deriv_nsmul, RatFunc.deriv_mul, smul_add, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
    have h1 : (∑ k ∈ Finset.range (n + 1),
          n.choose k • (RatFunc.deriv^[n - k + 1] u * RatFunc.deriv^[k] v)) =
        (1 : ℕ) • (RatFunc.deriv^[n + 1] u * RatFunc.deriv^[0] v) +
          ∑ k ∈ Finset.range n,
            n.choose (k + 1) • (RatFunc.deriv^[n - k] u * RatFunc.deriv^[k + 1] v) := by
      rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.sub_zero, add_comm]; congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk; rw [show n - (k + 1) + 1 = n - k by omega]
    have h2 : (∑ k ∈ Finset.range (n + 1),
          n.choose k • (RatFunc.deriv^[n - k] u * RatFunc.deriv^[k + 1] v)) =
        (∑ k ∈ Finset.range n, n.choose k • (RatFunc.deriv^[n - k] u * RatFunc.deriv^[k + 1] v)) +
          (1 : ℕ) • (RatFunc.deriv^[0] u * RatFunc.deriv^[n + 1] v) := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self]
    rw [hsplit, h1, h2, add_assoc, ← add_assoc (∑ k ∈ Finset.range n, _), ← Finset.sum_add_distrib]
    have hcomb : (∑ x ∈ Finset.range n,
          (n.choose (x + 1) • (RatFunc.deriv^[n - x] u * RatFunc.deriv^[x + 1] v) +
            n.choose x • (RatFunc.deriv^[n - x] u * RatFunc.deriv^[x + 1] v))) =
        ∑ x ∈ Finset.range n, (n + 1).choose (x + 1) •
          (RatFunc.deriv^[n + 1 - (x + 1)] u * RatFunc.deriv^[x + 1] v) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← add_smul, add_comm (n.choose (x + 1)), ← Nat.choose_succ_succ, Nat.succ_sub_succ]
    rw [hcomb]; symm
    rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.choose_self, Nat.sub_self,
      Nat.choose_zero_right, Nat.sub_zero]; abel

private theorem denom_eval_ne_zero_add {F : Type*} [Field F] {x y : RatFunc F} {a : F}
    (hx : x.denom.eval a ≠ 0) (hy : y.denom.eval a ≠ 0) : (x + y).denom.eval a ≠ 0 := by
  intro h0
  have hmul := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd x y) h0
  rw [Polynomial.eval_mul] at hmul; exact mul_ne_zero hx hy hmul

private theorem denom_eval_ne_zero_mul {F : Type*} [Field F] {x y : RatFunc F} {a : F}
    (hx : x.denom.eval a ≠ 0) (hy : y.denom.eval a ≠ 0) : (x * y).denom.eval a ≠ 0 := by
  intro h0
  have hmul := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd x y) h0
  rw [Polynomial.eval_mul] at hmul; exact mul_ne_zero hx hy hmul

private theorem denom_eval_ne_zero_nsmul {F : Type*} [Field F] (n : ℕ) {x : RatFunc F} {a : F}
    (hx : x.denom.eval a ≠ 0) : (n • x).denom.eval a ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul]; exact denom_eval_ne_zero_add ih hx

private theorem ratFunc_eval_nsmul {F : Type*} [Field F] (n : ℕ) {x : RatFunc F} {a : F}
    (hx : x.denom.eval a ≠ 0) :
    RatFunc.eval (RingHom.id F) a (n • x) = (n : F) * RatFunc.eval (RingHom.id F) a x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, RatFunc.eval_add (RingHom.id F) a
      (by simpa using denom_eval_ne_zero_nsmul n hx) (by simpa using hx),
      ih, Nat.cast_succ, add_mul, one_mul]

private theorem ratFunc_eval_sum {F : Type*} [Field F] {ι : Type*} (s : Finset ι)
    (f : ι → RatFunc F) {a : F} (hs : ∀ i ∈ s, (f i).denom.eval a ≠ 0) :
    (∑ i ∈ s, f i).denom.eval a ≠ 0 ∧
      RatFunc.eval (RingHom.id F) a (∑ i ∈ s, f i) =
        ∑ i ∈ s, RatFunc.eval (RingHom.id F) a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    have hb_ne := hs b (Finset.mem_insert_self b s)
    obtain ⟨hs_den, hs_eval⟩ := ih (fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert hb, Finset.sum_insert hb]
    exact ⟨denom_eval_ne_zero_add hb_ne hs_den, by
      rw [RatFunc.eval_add (RingHom.id F) a (by simpa using hb_ne) (by simpa using hs_den),
        hs_eval]⟩

private theorem iterDeriv_X_sub_C_pow_eval_self {F : Type*} [CommRing F] (a : F) (k l : ℕ) :
    (Polynomial.derivative^[l] ((X - C a) ^ k : F[X])).eval a =
      if l = k then (l.factorial : F) else 0 := by
  rw [show (X - C a : F[X]) = X + C (-a) by rw [sub_eq_add_neg, C_neg],
    Polynomial.iterate_derivative_X_add_pow, nsmul_eq_mul, Polynomial.eval_mul,
    Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, add_neg_cancel]
  split_ifs with hlk
  · subst hlk; rw [Nat.sub_self, pow_zero, Nat.descFactorial_self, mul_one]
  · rcases lt_or_gt_of_ne hlk with hlt | hgt
    · rw [zero_pow (by omega : k - l ≠ 0), mul_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt, Nat.cast_zero, zero_mul]

private theorem pow_X_sub_C_dvd_of_forall_iterDeriv_eval_eq_zero {F : Type*} [Field F]
    [CharZero F] {p : F[X]} {a : F} {M : ℕ}
    (h : ∀ l < M, (Polynomial.derivative^[l] p).eval a = 0) : (X - C a) ^ M ∣ p := by
  have htaylor_dvd : X ^ M ∣ Polynomial.taylor a p := by
    rw [Polynomial.X_pow_dvd_iff]; intro l hl; rw [Polynomial.taylor_coeff]
    have hsmul := congr_fun (Polynomial.factorial_smul_hasseDeriv (R := F) l) p
    rw [LinearMap.smul_apply, nsmul_eq_mul] at hsmul
    have heval := congrArg (Polynomial.eval a) hsmul
    rw [Polynomial.eval_mul, Polynomial.eval_natCast, h l hl] at heval
    exact (mul_eq_zero.mp heval).resolve_left (Nat.cast_ne_zero.mpr l.factorial_ne_zero)
  have himg := map_dvd (Polynomial.taylorAlgHom (-a)) htaylor_dvd
  rwa [map_pow, Polynomial.taylorAlgHom_apply, Polynomial.taylorAlgHom_apply,
    Polynomial.taylor_X, C_neg, ← sub_eq_add_neg, Polynomial.taylor_taylor,
    neg_add_cancel, Polynomial.taylor_zero] at himg

private theorem poly_iterDeriv_add {F : Type*} [CommRing F] (p q : F[X]) (r : ℕ) :
    Polynomial.derivative^[r] (p + q) =
      Polynomial.derivative^[r] p + Polynomial.derivative^[r] q := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_add,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

private theorem poly_iterDeriv_smul {F : Type*} [CommRing F] (c : F) (p : F[X]) (r : ℕ) :
    Polynomial.derivative^[r] (c • p) = c • Polynomial.derivative^[r] p := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_smul, Function.iterate_succ_apply']

private theorem poly_iterDeriv_sum_C_mul {F : Type*} [CommRing F] {ι : Type*} (s : Finset ι)
    (c : ι → F) (g : ι → F[X]) (r : ℕ) :
    Polynomial.derivative^[r] (∑ i ∈ s, C (c i) * g i) =
      ∑ i ∈ s, C (c i) * Polynomial.derivative^[r] (g i) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Polynomial.derivative_C_mul, Function.iterate_succ_apply']

private theorem pow_X_sub_C_dvd_hermiteBasisPoly_sub_pow {F : Type*} [Field F] [CharZero F]
    {s : ℕ} {α : Fin s → F} (hα : Function.Injective α) (m : Fin s → ℕ) (j : Fin s) {k : ℕ}
    (hk : k < m j) :
    (X - C (α j)) ^ m j ∣ hermiteBasisPoly α m j k - (X - C (α j)) ^ k := by
  set P : F[X] := cofactorPoly α m j
  set M : ℕ := m j - k
  set T : F[X] := ∑ r ∈ Finset.range M,
    C (((r.factorial : F))⁻¹ * invCofactorIterDerivEval α m j r) * (X - C (α j)) ^ r
  have hPa : P.eval (α j) ≠ 0 := eval_cofactorPoly_ne_zero hα m j
  have hP_ne : P ≠ 0 := fun h0 ↦ hPa (by simp [h0])
  have hT_deriv : ∀ r < M, (Polynomial.derivative^[r] T).eval (α j) =
      invCofactorIterDerivEval α m j r := fun r hr ↦ by
    dsimp only [T]; rw [poly_iterDeriv_sum_C_mul, eval_sum_finset]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, iterDeriv_X_sub_C_pow_eval_self]
    rw [Finset.sum_eq_single r]
    · simp only [↓reduceIte]
      have hfac : (r.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
      field_simp [hfac]
    · intro i _ hir; simp [Ne.symm hir]
    · intro hr_mem; exact absurd (Finset.mem_range.mpr hr) hr_mem
  have hdvd_PT : (X - C (α j)) ^ M ∣ P * T - 1 := by
    refine pow_X_sub_C_dvd_of_forall_iterDeriv_eval_eq_zero fun l hl ↦ ?_
    rw [Polynomial.iterate_derivative_sub, Polynomial.eval_sub, sub_eq_zero,
      Polynomial.iterate_derivative_mul, eval_sum_finset]
    set g : RatFunc F := invCofactorRatFunc α m j
    have hg_den : ∀ r : ℕ, (RatFunc.deriv^[r] g).denom.eval (α j) ≠ 0 := fun r h0 ↦ by
      have hform : RatFunc.deriv^[r] g =
          algebraMap F[X] (RatFunc F) (invDerivNum P r) /
            algebraMap F[X] (RatFunc F) (P ^ (r + 1)) :=
        ratFunc_iterDeriv_inv_algebraMap P r
      have hdvd_den : (RatFunc.deriv^[r] g).denom ∣ P ^ (r + 1) := by
        rw [hform]; exact (RatFunc.denom_dvd (pow_ne_zero _ hP_ne)).2 ⟨invDerivNum P r, rfl⟩
      have hPr_zero := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd_den h0
      rw [Polynomial.eval_pow] at hPr_zero; exact pow_ne_zero (r + 1) hPa hPr_zero
    have hP_rat : algebraMap F[X] (RatFunc F) P * g = 1 :=
      mul_inv_cancel₀ (RatFunc.algebraMap_ne_zero hP_ne)
    have hleib :=
      congrArg (fun z ↦ RatFunc.eval (RingHom.id F) (α j) (RatFunc.deriv^[l] z)) hP_rat
    rw [ratFunc_iterate_deriv_mul] at hleib
    have hden_P : ∀ q : ℕ,
        (RatFunc.deriv^[q] (algebraMap F[X] (RatFunc F) P)).denom.eval (α j) ≠ 0 := fun q ↦ by
      rw [ratFunc_iterDeriv_algebraMap, RatFunc.denom_algebraMap, Polynomial.eval_one]
      exact one_ne_zero
    have hterm_den : ∀ r ∈ Finset.range (l + 1),
        (l.choose r • (RatFunc.deriv^[l - r] (algebraMap F[X] (RatFunc F) P) *
          RatFunc.deriv^[r] g)).denom.eval (α j) ≠ 0 :=
      fun r _ ↦ denom_eval_ne_zero_nsmul _ (denom_eval_ne_zero_mul (hden_P _) (hg_den r))
    rw [(ratFunc_eval_sum _ _ hterm_den).2] at hleib
    have hsum_eq :
        (∑ k ∈ Finset.range (l + 1),
          (l.choose k • (Polynomial.derivative^[l - k] P *
            Polynomial.derivative^[k] T)).eval (α j)) =
        ∑ r ∈ Finset.range (l + 1),
          RatFunc.eval (RingHom.id F) (α j)
            (l.choose r • (RatFunc.deriv^[l - r] (algebraMap F[X] (RatFunc F) P) *
              RatFunc.deriv^[r] g)) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      have heval_P : RatFunc.eval (RingHom.id F) (α j)
          (algebraMap F[X] (RatFunc F) (Polynomial.derivative^[l - r] P)) =
          (Polynomial.derivative^[l - r] P).eval (α j) := by simp
      rw [ratFunc_eval_nsmul _ (denom_eval_ne_zero_mul (hden_P _) (hg_den r)),
        RatFunc.eval_mul (RingHom.id F) (α j) (by simpa using hden_P (l - r))
          (by simpa using hg_den r),
        ratFunc_iterDeriv_algebraMap, heval_P, nsmul_eq_mul, Polynomial.eval_mul,
        Polynomial.eval_natCast, Polynomial.eval_mul, hT_deriv r (by omega)]
      rfl
    rw [hsum_eq, hleib]
    cases l with
    | zero => simp
    | succ l =>
      have hone_poly := Polynomial.iterate_derivative_one (R := F) (Nat.succ_pos l)
      have hone_rat : RatFunc.deriv^[l + 1] (1 : RatFunc F) = 0 := by
        rw [← map_one (algebraMap F[X] (RatFunc F)), ratFunc_iterDeriv_algebraMap, hone_poly,
          map_zero]
      rw [hone_poly, hone_rat, Polynomial.eval_zero, RatFunc.eval_zero]
  obtain ⟨Q, hQ⟩ := hdvd_PT
  refine ⟨Q, ?_⟩
  have hL : hermiteBasisPoly α m j k = P * T * (X - C (α j)) ^ k := by
    rw [hermiteBasisPoly_def]; dsimp only [P, T, M]; ring
  calc
    hermiteBasisPoly α m j k - (X - C (α j)) ^ k
      = (P * T - 1) * (X - C (α j)) ^ k := by rw [hL]; ring
    _ = ((X - C (α j)) ^ M * Q) * (X - C (α j)) ^ k := by rw [hQ]
    _ = (X - C (α j)) ^ (M + k) * Q := by rw [pow_add]; ring
    _ = (X - C (α j)) ^ m j * Q := by rw [show M + k = m j by omega]

/-- Iterated-derivative Kronecker delta property of the generalized Hermite basis polynomials:
over a field of characteristic zero with distinct nodes $\alpha$, for $k < m_j$ and $l < m_i$,
$$(L_{j, k}[P])^{(l)}(\alpha_i) = \begin{cases} l! & \text{if } i = j \text{ and } l = k, \\
0 & \text{otherwise.} \end{cases}$$ -/
theorem iterDeriv_hermiteBasisPoly_eval {F : Type*} [Field F] [CharZero F] {s : ℕ}
    {α : Fin s → F} (hα : Function.Injective α) (m : Fin s → ℕ) (j i : Fin s) {k l : ℕ}
    (hk : k < m j) (hl : l < m i) :
    (Polynomial.derivative^[l] (hermiteBasisPoly α m j k)).eval (α i) =
      if i = j ∧ l = k then (l.factorial : F) else 0 := by
  by_cases hij : i = j
  · subst hij
    have hdiff := iterDeriv_eval_eq_zero_of_pow_dvd
      (pow_X_sub_C_dvd_hermiteBasisPoly_sub_pow hα m i hk) hl
    rw [Polynomial.iterate_derivative_sub, Polynomial.eval_sub, sub_eq_zero] at hdiff
    rw [hdiff, iterDeriv_X_sub_C_pow_eval_self]; simp
  · have hdvd : (X - C (α i)) ^ m i ∣ hermiteBasisPoly α m j k := by
      rw [hermiteBasisPoly_def, mul_assoc]
      exact dvd_mul_of_dvd_left (pow_X_sub_C_dvd_cofactorPoly_of_ne α m hij) _
    rw [iterDeriv_eval_eq_zero_of_pow_dvd hdvd hl]; simp [hij]

/-- Sharpness counterexample showing that `iterDeriv_hermiteBasisPoly_eval` requires $l < m_i$:
on $F = \mathbb{Q}$ with distinct nodes $\alpha = (0, 1)$ and positive multiplicities $m = (3, 1)$,
at $j = 0$, $k = 0$, $i = 1$, and $l = 1 \le \max(3 - 1, 1 - 1) = 2$ (where $l \ge m_1 = 1$),
one has $(L_{0, 0}[P])^{(1)}(\alpha_1) = -3 \ne 0$. -/
theorem iterDeriv_hermiteBasisPoly_eval_counterexample :
    Function.Injective (![0, 1] : Fin 2 → ℚ) ∧
      (∀ q : Fin 2, 0 < (![3, 1] : Fin 2 → ℕ) q) ∧
      (Polynomial.derivative^[1]
        (hermiteBasisPoly (![0, 1] : Fin 2 → ℚ) ![3, 1] 0 0)).eval
          ((![0, 1] : Fin 2 → ℚ) 1) = -3 := by
  refine ⟨fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all,
    fun q ↦ by fin_cases q <;> decide, ?_⟩
  have hcof : cofactorPoly (![0, 1] : Fin 2 → ℚ) ![3, 1] 0 = (X - C (1 : ℚ)) ^ 1 := by
    rw [cofactorPoly_def, show (Finset.univ.erase (0 : Fin 2)) = {1} by decide,
      Finset.prod_singleton]; simp
  have hinv : ∀ r : ℕ,
      invCofactorIterDerivEval (![0, 1] : Fin 2 → ℚ) ![3, 1] 0 r = -(r.factorial : ℚ) := fun r ↦ by
    rw [invCofactorIterDerivEval_of_cofactorPoly_eq_pow (![0, 1] : Fin 2 → ℚ) ![3, 1] 0 hcof
      Nat.one_pos (by norm_num) r, show (1 + r - 1).choose (1 - 1) = 1 by simp]
    have hpow : ((0 : ℚ) - 1) ^ (1 + r) = -((-1 : ℚ) ^ r) := by
      rw [zero_sub, pow_add, pow_one, neg_one_mul]
    simp only [Matrix.cons_val_zero, Nat.cast_one, mul_one, hpow]
    have hne : (-1 : ℚ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
    field_simp [hne]
  have hpoly : hermiteBasisPoly (![0, 1] : Fin 2 → ℚ) ![3, 1] 0 0 = 1 - X ^ 3 := by
    rw [hermiteBasisPoly_def, hcof]
    simp only [Matrix.cons_val_zero, Nat.sub_zero, pow_zero, pow_one, C_0, sub_zero, mul_one,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hinv]
    norm_num; ring
  rw [hpoly]
  simp only [Function.iterate_one, Polynomial.derivative_sub, Polynomial.derivative_one,
    Polynomial.derivative_X_pow, Matrix.cons_val_one, Matrix.cons_val_zero]
  norm_num

end HermiteBasisPoly

/-! ### 4. Generalized Hermite basis, Spitzbart's formula, partial fractions, and Lagrange bridge -/

section HermiteBasisAndApplications

private theorem hermiteBasisPoly_mem_degreeLT_of_le_sub_one {F : Type*} [Field F] {s : ℕ}
    (α : Fin s → F) (m : Fin s → ℕ) (hm : ∀ j, 0 < m j) (j : Fin s) {k : ℕ}
    (hk : k ≤ m j - 1) :
    hermiteBasisPoly α m j k ∈ Polynomial.degreeLT F (∑ i : Fin s, m i) := by
  have hmj := hm j; exact hermiteBasisPoly_mem_degreeLT α m j (by omega)

private noncomputable def hermiteBasisSubmoduleElem {F : Type*} [Field F] {s : ℕ}
    (α : Fin s → F) (m : Fin s → ℕ) (hm : ∀ j, 0 < m j) (p : Σ j : Fin s, Fin (m j)) :
    Polynomial.degreeLT F (∑ i : Fin s, m i) :=
  ⟨hermiteBasisPoly α m p.1 p.2.val,
    hermiteBasisPoly_mem_degreeLT_of_le_sub_one α m hm p.1 (Nat.le_sub_one_of_lt p.2.isLt)⟩

private noncomputable def hermiteCoordLinearMap {F : Type*} [Field F] {s : ℕ}
    (α : Fin s → F) (m : Fin s → ℕ) :
    Polynomial.degreeLT F (∑ j : Fin s, m j) →ₗ[F] (Σ j : Fin s, Fin (m j)) → F where
  toFun Q p :=
    ((p.2.val.factorial : F))⁻¹ * (Polynomial.derivative^[p.2.val] (Q : F[X])).eval (α p.1)
  map_add' Q₁ Q₂ := by
    ext p
    change _ * (Polynomial.derivative^[p.2.val] ((Q₁ : F[X]) + (Q₂ : F[X]))).eval (α p.1) = _
    rw [poly_iterDeriv_add, Polynomial.eval_add, mul_add]; rfl
  map_smul' c Q := by
    ext p
    change _ * (Polynomial.derivative^[p.2.val] (c • (Q : F[X]))).eval (α p.1) = _
    rw [poly_iterDeriv_smul, Polynomial.eval_smul, smul_eq_mul, RingHom.id_apply, Pi.smul_apply,
      smul_eq_mul]
    ring

private noncomputable def hermiteInterpLinearMap {F : Type*} [Field F] {s : ℕ}
    (α : Fin s → F) (m : Fin s → ℕ) (hm : ∀ j, 0 < m j) :
    ((Σ j : Fin s, Fin (m j)) → F) →ₗ[F] Polynomial.degreeLT F (∑ j : Fin s, m j) where
  toFun u := ∑ p : (Σ j : Fin s, Fin (m j)), u p • hermiteBasisSubmoduleElem α m hm p
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, ← Finset.smul_sum]

private theorem hermiteCoord_comp_interp {F : Type*} [Field F] [CharZero F] {s : ℕ}
    {α : Fin s → F} (hα : Function.Injective α) (m : Fin s → ℕ) (hm : ∀ j, 0 < m j)
    (u : (Σ j : Fin s, Fin (m j)) → F) :
    hermiteCoordLinearMap α m (hermiteInterpLinearMap α m hm u) = u := by
  ext ⟨i, l⟩
  have hcoe : ((hermiteInterpLinearMap α m hm u : Polynomial.degreeLT F _) : F[X]) =
      ∑ p : (Σ j : Fin s, Fin (m j)), C (u p) * hermiteBasisPoly α m p.1 p.2.val := by
    refine (map_sum (Polynomial.degreeLT F (∑ j : Fin s, m j)).subtype
      (fun p ↦ u p • hermiteBasisSubmoduleElem α m hm p) Finset.univ).trans ?_
    exact Finset.sum_congr rfl fun p _ ↦ by
      simp [hermiteBasisSubmoduleElem, Polynomial.smul_eq_C_mul]
  change ((l.val.factorial : F))⁻¹ *
    (Polynomial.derivative^[l.val] ((hermiteInterpLinearMap α m hm u : Polynomial.degreeLT F _) :
      F[X])).eval (α i) = u ⟨i, l⟩
  rw [hcoe, poly_iterDeriv_sum_C_mul, eval_sum_finset]
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  have hsum : (∑ p : (Σ j : Fin s, Fin (m j)),
        u p * (Polynomial.derivative^[l.val] (hermiteBasisPoly α m p.1 p.2.val)).eval (α i)) =
      u ⟨i, l⟩ * (l.val.factorial : F) := by
    rw [Finset.sum_eq_single ⟨i, l⟩]
    · rw [iterDeriv_hermiteBasisPoly_eval hα m i i l.isLt l.isLt]; simp
    · rintro ⟨j, k⟩ _ hne
      rw [iterDeriv_hermiteBasisPoly_eval hα m j i k.isLt l.isLt]
      have hcond : ¬ (i = j ∧ l.val = k.val) := by
        rintro ⟨rfl, hval⟩; obtain rfl := Fin.ext hval.symm; exact hne rfl
      simp [hcond]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hsum]
  have hfac : (l.val.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr l.val.factorial_ne_zero
  field_simp [hfac]

private theorem hermiteCoord_injective {F : Type*} [Field F] [CharZero F] {s : ℕ}
    {α : Fin s → F} (hα : Function.Injective α) (m : Fin s → ℕ) :
    Function.Injective (hermiteCoordLinearMap α m) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro Q hQ; rw [LinearMap.mem_ker] at hQ
  have hdvd_each : ∀ j ∈ (Finset.univ : Finset (Fin s)), (X - C (α j)) ^ m j ∣ (Q : F[X]) := by
    intro j _
    refine pow_X_sub_C_dvd_of_forall_iterDeriv_eval_eq_zero fun l hl ↦ ?_
    have hp := congr_fun hQ ⟨j, ⟨l, hl⟩⟩
    change ((l.factorial : F))⁻¹ * (Polynomial.derivative^[l] (Q : F[X])).eval (α j) = 0 at hp
    exact (mul_eq_zero.mp hp).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr l.factorial_ne_zero))
  have hcop : Set.Pairwise (↑(Finset.univ : Finset (Fin s)) : Set (Fin s))
      (fun i j ↦ IsCoprime ((X - C (α i)) ^ m i) ((X - C (α j)) ^ m j)) :=
    fun _ _ _ _ hij ↦
      (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hα.ne hij)).isUnit).pow
  have hdvd_prod : nodePoly α m ∣ (Q : F[X]) := Finset.prod_dvd_of_coprime hcop hdvd_each
  by_contra hQ_ne
  have hQ_poly_ne : (Q : F[X]) ≠ 0 := fun h0 ↦ hQ_ne (Subtype.ext h0)
  have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd_prod hQ_poly_ne
  rw [natDegree_nodePoly] at hdeg_le
  have hdeg_lt := Polynomial.mem_degreeLT.mp Q.2
  rw [Polynomial.degree_eq_natDegree hQ_poly_ne, Nat.cast_lt] at hdeg_lt
  omega

private theorem hermiteInterp_comp_coord {F : Type*} [Field F] [CharZero F] {s : ℕ}
    {α : Fin s → F} (hα : Function.Injective α) (m : Fin s → ℕ) (hm : ∀ j, 0 < m j)
    (Q : Polynomial.degreeLT F (∑ j : Fin s, m j)) :
    hermiteInterpLinearMap α m hm (hermiteCoordLinearMap α m Q) = Q :=
  hermiteCoord_injective hα m (hermiteCoord_comp_interp hα m hm (hermiteCoordLinearMap α m Q))

private noncomputable def hermiteCoordLinearEquiv {F : Type*} [Field F] [CharZero F] {s : ℕ}
    (α : Fin s → F) (hα : Function.Injective α) (m : Fin s → ℕ) (hm : ∀ j, 0 < m j) :
    Polynomial.degreeLT F (∑ j : Fin s, m j) ≃ₗ[F] ((Σ j : Fin s, Fin (m j)) → F) :=
  LinearEquiv.ofLinearMap (hermiteCoordLinearMap α m) (hermiteInterpLinearMap α m hm)
    (LinearMap.ext (hermiteCoord_comp_interp hα m hm))
    (LinearMap.ext (hermiteInterp_comp_coord hα m hm))

/-- Over a field of characteristic zero with distinct nodes $\alpha_0, \ldots, \alpha_{s-1}$ and
positive multiplicities $m_0, \ldots, m_{s-1}$, the generalized Hermite polynomials
$L_{j, k}[P]$ ($0 \le j < s$, $0 \le k < m_j$) form an $F$-basis of
`Polynomial.degreeLT F (∑ j, m j)`. -/
noncomputable def hermiteBasis {F : Type*} [Field F] [CharZero F] {s : ℕ}
    (α : Fin s → F) (hα : Function.Injective α) (m : Fin s → ℕ) (hm : ∀ j, 0 < m j) :
    Module.Basis (Σ j : Fin s, Fin (m j)) F (Polynomial.degreeLT F (∑ j : Fin s, m j)) :=
  Module.Basis.ofEquivFun (hermiteCoordLinearEquiv α hα m hm)

/-- Coordinates of any $Q \in \mathrm{degreeLT}\,F\,(\sum_j m_j)$ in `hermiteBasis` are given by
$(k!)^{-1} Q^{(k)}(\alpha_j)$. -/
@[simp]
theorem hermiteBasis_repr_apply {F : Type*} [Field F] [CharZero F] {s : ℕ}
    (α : Fin s → F) (hα : Function.Injective α) (m : Fin s → ℕ) (hm : ∀ j, 0 < m j)
    (Q : Polynomial.degreeLT F (∑ j : Fin s, m j)) (j : Fin s) (k : Fin (m j)) :
    (hermiteBasis α hα m hm).repr Q ⟨j, k⟩ =
      ((k.val.factorial : F))⁻¹ * (Polynomial.derivative^[k.val] (Q : F[X])).eval (α j) := by rfl

@[simp, grind =]
theorem coe_hermiteBasis_apply {F : Type*} [Field F] [CharZero F] {s : ℕ}
    (α : Fin s → F) (hα : Function.Injective α) (m : Fin s → ℕ) (hm : ∀ j, 0 < m j)
    (p : Σ j : Fin s, Fin (m j)) :
    ((hermiteBasis α hα m hm p : Polynomial.degreeLT F (∑ j : Fin s, m j)) : F[X]) =
      hermiteBasisPoly α m p.1 p.2.val := by
  classical
  have happly := congr_fun (Module.Basis.coe_ofEquivFun (hermiteCoordLinearEquiv α hα m hm)) p
  change ((Module.Basis.ofEquivFun (hermiteCoordLinearEquiv α hα m hm) p :
    Polynomial.degreeLT F _) : F[X]) = _
  rw [happly]
  let e1 : (Σ j : Fin s, Fin (m j)) → F := Pi.single p 1
  change ((hermiteInterpLinearMap α m hm e1 : Polynomial.degreeLT F _) : F[X]) = _
  refine (map_sum (Polynomial.degreeLT F (∑ j : Fin s, m j)).subtype
    (fun q ↦ e1 q • hermiteBasisSubmoduleElem α m hm q) Finset.univ).trans ?_
  rw [Finset.sum_eq_single p]
  · simp [e1, hermiteBasisSubmoduleElem]
  · intro q _ hqp; simp [e1, Pi.single_eq_of_ne hqp]
  · intro hmem; exact absurd (Finset.mem_univ p) hmem

/-- The generalized Hermite basis reindexed by `Fin n` (via `finSigmaFinEquiv.trans (finCongr hn)`)
when $\sum_j m_j = n$. -/
noncomputable def hermiteFinBasis {F : Type*} [Field F] [CharZero F] {s n : ℕ}
    (α : Fin s → F) (hα : Function.Injective α) (m : Fin s → ℕ) (hm : ∀ j, 0 < m j)
    (hn : ∑ j : Fin s, m j = n) :
    Module.Basis (Fin n) F (Polynomial.degreeLT F n) :=
  ((hermiteBasis α hα m hm).map
      (LinearEquiv.ofEq _ _ (congrArg (Polynomial.degreeLT F) hn))).reindex
    (finSigmaFinEquiv.trans (finCongr hn))

/-- Definitional unfolding of `hermiteFinBasis`. -/
theorem hermiteFinBasis_def {F : Type*} [Field F] [CharZero F] {s n : ℕ}
    (α : Fin s → F) (hα : Function.Injective α) (m : Fin s → ℕ) (hm : ∀ j, 0 < m j)
    (hn : ∑ j : Fin s, m j = n) :
    hermiteFinBasis α hα m hm hn =
      ((hermiteBasis α hα m hm).map
          (LinearEquiv.ofEq _ _ (congrArg (Polynomial.degreeLT F) hn))).reindex
        (finSigmaFinEquiv.trans (finCongr hn)) := by rfl

@[simp, grind =]
theorem coe_hermiteFinBasis_apply {F : Type*} [Field F] [CharZero F] {s n : ℕ}
    (α : Fin s → F) (hα : Function.Injective α) (m : Fin s → ℕ) (hm : ∀ j, 0 < m j)
    (hn : ∑ j : Fin s, m j = n) (i : Fin n) :
    ((hermiteFinBasis α hα m hm hn i : Polynomial.degreeLT F n) : F[X]) =
      hermiteBasisPoly α m ((finSigmaFinEquiv.trans (finCongr hn)).symm i).1
        ((finSigmaFinEquiv.trans (finCongr hn)).symm i).2.val := by
  rw [hermiteFinBasis_def, Module.Basis.reindex_apply, Module.Basis.map_apply,
    LinearEquiv.coe_ofEq_apply, coe_hermiteBasis_apply]

@[simp]
theorem hermiteFinBasis_repr_apply {F : Type*} [Field F] [CharZero F] {s n : ℕ}
    (α : Fin s → F) (hα : Function.Injective α) (m : Fin s → ℕ) (hm : ∀ j, 0 < m j)
    (hn : ∑ j : Fin s, m j = n) (Q : Polynomial.degreeLT F n) (i : Fin n) :
    (hermiteFinBasis α hα m hm hn).repr Q i =
      (((finSigmaFinEquiv.trans (finCongr hn)).symm i).2.val.factorial : F)⁻¹ *
        (Polynomial.derivative^[((finSigmaFinEquiv.trans (finCongr hn)).symm i).2.val]
          (Q : F[X])).eval (α ((finSigmaFinEquiv.trans (finCongr hn)).symm i).1) := by
  rw [hermiteFinBasis_def, Module.Basis.repr_reindex_apply, Module.Basis.map_repr,
    LinearEquiv.trans_apply]
  generalize (finSigmaFinEquiv.trans (finCongr hn)).symm i = p
  rcases p with ⟨j, k⟩; rw [hermiteBasis_repr_apply]; rfl

/-- Spitzbart's generalized Hermite interpolation formula: over a field of characteristic zero
with distinct nodes $\alpha$ and positive multiplicities $m$, every polynomial
$Q \in \mathrm{degreeLT}\,F\,(\sum_j m_j)$ expands as
$$Q(X) = \sum_{j=0}^{s-1} \sum_{k=0}^{m_j - 1} \frac{Q^{(k)}(\alpha_j)}{k!} L_{j, k}(X)[P].$$ -/
theorem eq_sum_hermiteBasisPoly {F : Type*} [Field F] [CharZero F] {s : ℕ}
    {α : Fin s → F} (hα : Function.Injective α) {m : Fin s → ℕ} (hm : ∀ j, 0 < m j)
    {Q : F[X]} (hQ : Q ∈ Polynomial.degreeLT F (∑ j : Fin s, m j)) :
    Q = ∑ j : Fin s, ∑ k : Fin (m j),
      C (((k.val.factorial : F))⁻¹ * (Polynomial.derivative^[k.val] Q).eval (α j)) *
        hermiteBasisPoly α m j k.val := by
  have hrepr := (hermiteBasis α hα m hm).sum_repr ⟨Q, hQ⟩
  have hval : Q = ∑ p : (Σ j : Fin s, Fin (m j)),
      C ((hermiteBasis α hα m hm).repr ⟨Q, hQ⟩ p) * hermiteBasisPoly α m p.1 p.2.val := by
    have hsub := congrArg (Subtype.val : Polynomial.degreeLT F (∑ j, m j) → F[X]) hrepr.symm
    rw [show (⟨Q, hQ⟩ : Polynomial.degreeLT F (∑ j, m j)).val = Q from rfl] at hsub
    refine hsub.trans ((map_sum (Polynomial.degreeLT F (∑ j : Fin s, m j)).subtype
      (fun p ↦ (hermiteBasis α hα m hm).repr ⟨Q, hQ⟩ p • hermiteBasis α hα m hm p)
      Finset.univ).trans (Finset.sum_congr rfl fun p _ ↦ ?_))
    simp [coe_hermiteBasis_apply, Polynomial.smul_eq_C_mul]
  conv_lhs => rw [hval]
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
    rw [hermiteBasis_repr_apply]

/-- Partition-of-unity identity $\sum_{j=0}^{s-1} L_{j, 0}(X)[P] = 1$ for $s > 0$, distinct nodes
$\alpha$, and positive multiplicities $m$. -/
theorem sum_hermiteBasisPoly_zero_eq_one {F : Type*} [Field F] [CharZero F] {s : ℕ}
    (hs : 0 < s) {α : Fin s → F} (hα : Function.Injective α) {m : Fin s → ℕ}
    (hm : ∀ j, 0 < m j) : ∑ j : Fin s, hermiteBasisPoly α m j 0 = 1 := by
  let j0 : Fin s := ⟨0, hs⟩
  have hn_pos : 0 < ∑ j : Fin s, m j :=
    lt_of_lt_of_le (hm j0) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j0))
  have hone_mem : (1 : F[X]) ∈ Polynomial.degreeLT F (∑ j : Fin s, m j) := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_one]; exact Nat.cast_pos.mpr hn_pos
  refine (Eq.trans ?_ (eq_sum_hermiteBasisPoly hα hm hone_mem).symm)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let k0 : Fin (m j) := ⟨0, hm j⟩
  rw [Finset.sum_eq_single k0]
  · simp [k0]
  · intro k _ hk0
    have hk_pos : 0 < k.val := Nat.pos_of_ne_zero (fun h ↦ hk0 (Fin.ext h))
    rw [Polynomial.iterate_derivative_one hk_pos, Polynomial.eval_zero, mul_zero, map_zero,
      zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem finset_sum_div {K : Type*} [DivisionRing K] {ι : Type*} (s : Finset ι)
    (f : ι → K) (d : K) : (∑ i ∈ s, f i) / d = ∑ i ∈ s, f i / d := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Explicit partial-fraction decomposition of $P(X)^{-1} \in F(X)$ for
$P = \mathrm{nodePoly}\,\alpha\,m$ over a field $F$ of characteristic zero with $s > 0$, distinct
nodes $\alpha$, and positive multiplicities $m$:
$$\frac{1}{P(X)} = \sum_{j=0}^{s-1} \sum_{k=0}^{m_j - 1}
  \frac{g_j^{(k)}(\alpha_j)}{k! \, (X - \alpha_j)^{m_j - k}}.$$ -/
theorem inv_nodePoly_eq_sum_partialFractions {F : Type*} [Field F] [CharZero F] {s : ℕ}
    (hs : 0 < s) {α : Fin s → F} (hα : Function.Injective α) {m : Fin s → ℕ}
    (hm : ∀ j, 0 < m j) :
    (algebraMap F[X] (RatFunc F) (nodePoly α m))⁻¹ =
      ∑ j : Fin s, ∑ k : Fin (m j),
        RatFunc.C (invCofactorIterDerivEval α m j k.val / (k.val.factorial : F)) /
          (RatFunc.X - RatFunc.C (α j)) ^ (m j - k.val) := by
  have hsum_one :=
    congrArg (algebraMap F[X] (RatFunc F)) (sum_hermiteBasisPoly_zero_eq_one hs hα hm)
  rw [map_sum, map_one] at hsum_one
  rw [← one_div, ← hsum_one, finset_sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hermiteBasisPoly_def, nodePoly_eq_cofactorPoly_mul α m j, pow_zero, mul_one, Nat.sub_zero,
    map_mul, map_mul,
    mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero (monic_cofactorPoly α m j).ne_zero),
    map_sum, finset_sum_div, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlin_map : algebraMap F[X] (RatFunc F) (X - C (α j)) = RatFunc.X - RatFunc.C (α j) := by
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  have hlin_ne : RatFunc.X - RatFunc.C (α j) ≠ 0 :=
    hlin_map ▸ RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero (α j))
  rw [map_mul, RatFunc.algebraMap_C, map_pow, map_pow, hlin_map]
  conv_lhs => rhs; rw [← Nat.sub_add_cancel k.isLt.le, pow_add]
  rw [mul_div_mul_right _ _ (pow_ne_zero k.val hlin_ne), inv_mul_eq_div]

/-- When all multiplicities equal $1$, the $0$-th generalized Hermite basis polynomial
`hermiteBasisPoly α (fun _ ↦ 1) j 0` coincides with the Lagrange basis polynomial
`Lagrange.basis Finset.univ α j`. -/
@[simp, grind =]
theorem hermiteBasisPoly_ones_eq_lagrangeBasis {F : Type*} [Field F] {s : ℕ}
    (α : Fin s → F) (j : Fin s) :
    hermiteBasisPoly α (fun _ ↦ 1) j 0 = Lagrange.basis Finset.univ α j := by
  rw [hermiteBasisPoly_def, Nat.sub_zero, Finset.range_one, Finset.sum_singleton, pow_zero,
    mul_one, mul_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    invCofactorIterDerivEval_zero, cofactorPoly_def, Polynomial.eval_prod]
  simp only [pow_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [← Finset.prod_inv_distrib, map_prod, mul_comm, ← Finset.prod_mul_distrib, Lagrange.basis]
  exact Finset.prod_congr rfl fun _ _ ↦ rfl

end HermiteBasisAndApplications

end Papers.arxiv_2010_03862
