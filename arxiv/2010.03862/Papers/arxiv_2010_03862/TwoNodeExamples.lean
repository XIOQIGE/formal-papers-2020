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

public import Papers.arxiv_2010_03862.ConfluentInverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Two-Node Confluent Vandermonde Inverse, Worked Examples, and Multi-Node Benchmarks

This module formalizes under standard Lean axioms the explicit double-binomial closed form for
the inverse of two-node confluent Vandermonde matrices, the worked $4 \times 4$ confluent and
$\mathbf{r}_2$-confluent Vandermonde examples with multiplicities $(3, 1)$, and a concrete
three-node $6 \times 6$ benchmark over $\mathbb{Q}$:

1. Closed-form cofactor evaluations and generalized Hermite basis polynomials
   `hermiteBasisPoly_twoNode_first` and `hermiteBasisPoly_twoNode_second` for two distinct nodes
   $\alpha_1 \ne \alpha_2$ with positive multiplicities $(m_1, m_2)$.
2. The square two-node confluent Vandermonde matrix `twoNodeConfluentVandermonde` on
   `Fin (m₁ + m₂)`, the explicit double-binomial inverse blocks `twoNodeInvBlockA` and
   `twoNodeInvBlockB`, the stacked inverse matrix `twoNodeConfluentVandermondeInv`, and the
   two-sided inversion theorems culminating in `twoNodeConfluentVandermonde_inv`.
3. The explicit $4 \times 4$ confluent Vandermonde matrix `exampleConfluentMatrix` for
   multiplicities $(3, 1)$, canonical-basis expansions of its four generalized Hermite basis
   polynomials, and its explicit inverse `exampleConfluentInvMatrix`.
4. The explicit $4 \times 4$ $\mathbf{r}_2$-confluent Vandermonde matrix `exampleRConfluentMatrix`
   with shift parameters $(r_{11}, r_{12}, r_{13}, r_{21})$ and its explicit inverse
   `exampleRConfluentInvMatrix`.
5. A concrete three-node $6 \times 6$ benchmark `threeNode_confluent_benchmark_rat` over
   $\mathbb{Q}$ with $\alpha = (1, -2, 3)$, $m = (2, 3, 1)$, and nontrivial shift exponents,
   simultaneously witnessing invertibility, explicit inversion, companion-matrix Jordan conjugation,
   and $\mathbf{r}_3$-confluent inversion.

## Main declarations

- `Papers.arxiv_2010_03862.hermiteBasisPoly_twoNode_first`,
  `Papers.arxiv_2010_03862.hermiteBasisPoly_twoNode_second`: closed-form generalized Hermite basis
  polynomials for two distinct nodes.
- `Papers.arxiv_2010_03862.twoNodeConfluentVandermonde`,
  `Papers.arxiv_2010_03862.twoNodeInvBlockA`,
  `Papers.arxiv_2010_03862.twoNodeInvBlockB`,
  `Papers.arxiv_2010_03862.twoNodeConfluentVandermondeInv`: two-node confluent Vandermonde matrix
  and its explicit double-binomial inverse.
- `Papers.arxiv_2010_03862.confluentInvBlock_twoNode_first_eq`,
  `Papers.arxiv_2010_03862.confluentInvBlock_twoNode_second_eq`,
  `Papers.arxiv_2010_03862.twoNodeConfluentVandermonde_mul_inv`,
  `Papers.arxiv_2010_03862.twoNodeConfluentVandermondeInv_mul`,
  `Papers.arxiv_2010_03862.isUnit_twoNodeConfluentVandermonde`,
  `Papers.arxiv_2010_03862.twoNodeConfluentVandermonde_inv`: identification of the Maclaurin
  inverse blocks with the double-binomial formulas and explicit inversion of
  `twoNodeConfluentVandermonde`.
- `Papers.arxiv_2010_03862.exampleConfluentMatrix`,
  `Papers.arxiv_2010_03862.hermiteBasisPoly_example_00`,
  `Papers.arxiv_2010_03862.hermiteBasisPoly_example_01`,
  `Papers.arxiv_2010_03862.hermiteBasisPoly_example_02`,
  `Papers.arxiv_2010_03862.hermiteBasisPoly_example_10`,
  `Papers.arxiv_2010_03862.exampleConfluentInvMatrix`,
  `Papers.arxiv_2010_03862.exampleConfluentMatrix_inv`: explicit $4 \times 4$ confluent
  Vandermonde example with multiplicities $(3, 1)$ and its closed-form inverse.
- `Papers.arxiv_2010_03862.exampleRConfluentMatrix`,
  `Papers.arxiv_2010_03862.exampleRConfluentInvMatrix`,
  `Papers.arxiv_2010_03862.exampleRConfluentMatrix_inv`: explicit $4 \times 4$
  $\mathbf{r}_2$-confluent Vandermonde example and its closed-form inverse.
- `Papers.arxiv_2010_03862.threeNode_confluent_benchmark_rat`: concrete three-node $6 \times 6$
  intended-domain witness over $\mathbb{Q}$.

## Source correspondence

- `arXiv:2010.03862v1` (`main.tex`, lines 281–329, Corollary 2.6):
  `hermiteBasisPoly_twoNode_first`, `hermiteBasisPoly_twoNode_second`,
  `twoNodeConfluentVandermonde`, `twoNodeInvBlockA`, `twoNodeInvBlockB`,
  `twoNodeConfluentVandermondeInv`, `confluentInvBlock_twoNode_first_eq`,
  `confluentInvBlock_twoNode_second_eq`, `twoNodeConfluentVandermonde_mul_inv`,
  `twoNodeConfluentVandermondeInv_mul`, `isUnit_twoNodeConfluentVandermonde`,
  `twoNodeConfluentVandermonde_inv`.
- `arXiv:2010.03862v1` (`main.tex`, lines 331–366, Example 2.7):
  `exampleConfluentMatrix`, `exampleConfluentMatrix_eq_twoNodeConfluentVandermonde`,
  `hermiteBasisPoly_example_00`, `hermiteBasisPoly_example_01`, `hermiteBasisPoly_example_02`,
  `hermiteBasisPoly_example_10`, `exampleConfluentInvMatrix`,
  `twoNodeConfluentVandermondeInv_example_eq`, `exampleConfluentMatrix_mul_inv`,
  `exampleConfluentInvMatrix_mul`, `exampleConfluentMatrix_inv`.
- `arXiv:2010.03862v1` (`main.tex`, lines 405–423, Example 2.10):
  `exampleRShift`, `exampleRConfluentMatrix`, `exampleRConfluentMatrix_eq_rConfluentVandermonde`,
  `exampleRConfluentInvMatrix`, `rConfluentVandermondeInv_example_reindex_eq`,
  `exampleRConfluentMatrix_mul_inv`, `exampleRConfluentInvMatrix_mul`,
  `exampleRConfluentMatrix_inv`.

## Formalization Notes

See `README.md` (`## Formalization Notes`); all results in this module hold verbatim as stated.
-/

public section

open Polynomial
open scoped BigOperators Matrix

namespace Papers.arxiv_2010_03862

/-! ### 1. Two-node polynomial, cofactors, and generalized Hermite basis polynomials -/

section TwoNodeHermiteBasis

private theorem twoNode_injective {F : Type*} {α₁ α₂ : F} (hα : α₁ ≠ α₂) :
    Function.Injective (![α₁, α₂] : Fin 2 → F) := by
  intro a b hab
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd (by simpa using hab) hα
  · exact absurd (by simpa using hab.symm) hα
  · rfl

private theorem twoNode_pos {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    ∀ j : Fin 2, 0 < (![m₁, m₂] : Fin 2 → ℕ) j := by
  intro j
  fin_cases j
  · exact hm₁
  · exact hm₂

/-- For two nodes $(\alpha_1, \alpha_2)$ with multiplicities $(m_1, m_2)$, `nodePoly` equals
$(X - \alpha_1)^{m_1} (X - \alpha_2)^{m_2}$. -/
@[simp, grind =]
theorem nodePoly_twoNode {F : Type*} [CommRing F] (α₁ α₂ : F) (m₁ m₂ : ℕ) :
    nodePoly (![α₁, α₂] : Fin 2 → F) ![m₁, m₂] = (X - C α₁) ^ m₁ * (X - C α₂) ^ m₂ := by
  rw [nodePoly_def, Fin.prod_univ_two]
  rfl

/-- First cofactor polynomial $P_0(X) = (X - \alpha_2)^{m_2}$ for two nodes $(\alpha_1, \alpha_2)$
with multiplicities $(m_1, m_2)$. -/
@[simp, grind =]
theorem cofactorPoly_twoNode_first {F : Type*} [CommRing F] (α₁ α₂ : F) (m₁ m₂ : ℕ) :
    cofactorPoly (![α₁, α₂] : Fin 2 → F) ![m₁, m₂] 0 = (X - C α₂) ^ m₂ := by
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [cofactorPoly_def, herase, Finset.prod_singleton]
  rfl

/-- Second cofactor polynomial $P_1(X) = (X - \alpha_1)^{m_1}$ for two nodes $(\alpha_1, \alpha_2)$
with multiplicities $(m_1, m_2)$. -/
@[simp, grind =]
theorem cofactorPoly_twoNode_second {F : Type*} [CommRing F] (α₁ α₂ : F) (m₁ m₂ : ℕ) :
    cofactorPoly (![α₁, α₂] : Fin 2 → F) ![m₁, m₂] 1 = (X - C α₁) ^ m₁ := by
  have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [cofactorPoly_def, herase, Finset.prod_singleton]
  rfl

/-- Closed-form iterated derivative evaluation $g_0^{(i)}(\alpha_1)$ of the reciprocal first
cofactor for two distinct nodes $\alpha_1 \ne \alpha_2$ with $m_2 > 0$. -/
theorem invCofactorIterDerivEval_twoNode_first {F : Type*} [Field F] {α₁ α₂ : F} (hα : α₁ ≠ α₂)
    (m₁ : ℕ) {m₂ : ℕ} (hm₂ : 0 < m₂) (i : ℕ) :
    invCofactorIterDerivEval (![α₁, α₂] : Fin 2 → F) ![m₁, m₂] 0 i =
      (-1 : F) ^ i * (i.factorial : F) * ((m₂ + i - 1).choose (m₂ - 1) : F) /
        (α₁ - α₂) ^ (m₂ + i) :=
  invCofactorIterDerivEval_of_cofactorPoly_eq_pow (![α₁, α₂] : Fin 2 → F) ![m₁, m₂] 0
    (cofactorPoly_twoNode_first α₁ α₂ m₁ m₂) hm₂ hα i

/-- Closed-form iterated derivative evaluation $g_1^{(i)}(\alpha_2)$ of the reciprocal second
cofactor for two distinct nodes $\alpha_1 \ne \alpha_2$ with $m_1 > 0$. -/
theorem invCofactorIterDerivEval_twoNode_second {F : Type*} [Field F] {α₁ α₂ : F} (hα : α₁ ≠ α₂)
    {m₁ : ℕ} (hm₁ : 0 < m₁) (m₂ : ℕ) (i : ℕ) :
    invCofactorIterDerivEval (![α₁, α₂] : Fin 2 → F) ![m₁, m₂] 1 i =
      (-1 : F) ^ i * (i.factorial : F) * ((m₁ + i - 1).choose (m₁ - 1) : F) /
        (α₂ - α₁) ^ (m₁ + i) :=
  invCofactorIterDerivEval_of_cofactorPoly_eq_pow (![α₁, α₂] : Fin 2 → F) ![m₁, m₂] 1
    (cofactorPoly_twoNode_second α₁ α₂ m₁ m₂) hm₁ hα.symm i

/-- Closed-form expression for the generalized Hermite basis polynomial at the first node of a
two-node polynomial $(X - \alpha_1)^{m_1} (X - \alpha_2)^{m_2}$ over a field of characteristic
zero:
$$L_{0, k_1}(X)[P] = \sum_{i=0}^{m_1 - k_1 - 1}
  \frac{(-1)^i \binom{m_2 + i - 1}{m_2 - 1}}{(\alpha_1 - \alpha_2)^{m_2 + i}}
  (X - \alpha_1)^{i + k_1} (X - \alpha_2)^{m_2}.$$ -/
theorem hermiteBasisPoly_twoNode_first {F : Type*} [Field F] [CharZero F] {α₁ α₂ : F}
    (hα : α₁ ≠ α₂) (m₁ : ℕ) {m₂ : ℕ} (hm₂ : 0 < m₂) (k₁ : ℕ) :
    hermiteBasisPoly (![α₁, α₂] : Fin 2 → F) ![m₁, m₂] 0 k₁ =
      ∑ i ∈ Finset.range (m₁ - k₁),
        C (((-1 : F) ^ i * ((m₂ + i - 1).choose (m₂ - 1) : F)) / (α₁ - α₂) ^ (m₂ + i)) *
          (X - C α₁) ^ (i + k₁) * (X - C α₂) ^ m₂ := by
  rw [hermiteBasisPoly_def, cofactorPoly_twoNode_first]
  change (X - C α₂) ^ m₂ * (X - C α₁) ^ k₁ *
      ∑ i ∈ Finset.range (m₁ - k₁),
        C (((i.factorial : F))⁻¹ *
            invCofactorIterDerivEval (![α₁, α₂] : Fin 2 → F) ![m₁, m₂] 0 i) *
          (X - C α₁) ^ i = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [invCofactorIterDerivEval_twoNode_first hα m₁ hm₂ i]
  have hfac : (i.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have hcoeff : ((i.factorial : F))⁻¹ *
      ((-1 : F) ^ i * (i.factorial : F) * ((m₂ + i - 1).choose (m₂ - 1) : F) /
        (α₁ - α₂) ^ (m₂ + i)) =
      ((-1 : F) ^ i * ((m₂ + i - 1).choose (m₂ - 1) : F)) / (α₁ - α₂) ^ (m₂ + i) := by
    field_simp [hfac]
  rw [hcoeff, pow_add]
  ring

/-- Closed-form expression for the generalized Hermite basis polynomial at the second node of a
two-node polynomial $(X - \alpha_1)^{m_1} (X - \alpha_2)^{m_2}$ over a field of characteristic
zero:
$$L_{1, k_2}(X)[P] = \sum_{i=0}^{m_2 - k_2 - 1}
  \frac{(-1)^i \binom{m_1 + i - 1}{m_1 - 1}}{(\alpha_2 - \alpha_1)^{m_1 + i}}
  (X - \alpha_1)^{m_1} (X - \alpha_2)^{i + k_2}.$$ -/
theorem hermiteBasisPoly_twoNode_second {F : Type*} [Field F] [CharZero F] {α₁ α₂ : F}
    (hα : α₁ ≠ α₂) {m₁ : ℕ} (hm₁ : 0 < m₁) (m₂ : ℕ) (k₂ : ℕ) :
    hermiteBasisPoly (![α₁, α₂] : Fin 2 → F) ![m₁, m₂] 1 k₂ =
      ∑ i ∈ Finset.range (m₂ - k₂),
        C (((-1 : F) ^ i * ((m₁ + i - 1).choose (m₁ - 1) : F)) / (α₂ - α₁) ^ (m₁ + i)) *
          (X - C α₁) ^ m₁ * (X - C α₂) ^ (i + k₂) := by
  rw [hermiteBasisPoly_def, cofactorPoly_twoNode_second]
  change (X - C α₁) ^ m₁ * (X - C α₂) ^ k₂ *
      ∑ i ∈ Finset.range (m₂ - k₂),
        C (((i.factorial : F))⁻¹ *
            invCofactorIterDerivEval (![α₁, α₂] : Fin 2 → F) ![m₁, m₂] 1 i) *
          (X - C α₂) ^ i = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [invCofactorIterDerivEval_twoNode_second hα hm₁ m₂ i]
  have hfac : (i.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have hcoeff : ((i.factorial : F))⁻¹ *
      ((-1 : F) ^ i * (i.factorial : F) * ((m₁ + i - 1).choose (m₁ - 1) : F) /
        (α₂ - α₁) ^ (m₁ + i)) =
      ((-1 : F) ^ i * ((m₁ + i - 1).choose (m₁ - 1) : F)) / (α₂ - α₁) ^ (m₁ + i) := by
    field_simp [hfac]
  rw [hcoeff, pow_add]
  ring

end TwoNodeHermiteBasis

/-! ### 2. Two-node confluent Vandermonde matrix and explicit double-binomial inverse -/

section TwoNodeConfluentInverse

private theorem twoNode_sum_eq (m₁ m₂ : ℕ) :
    ∑ k : Fin 2, (![m₁, m₂] : Fin 2 → ℕ) k = m₁ + m₂ := by
  simp

private theorem finCongr_symm_castAdd_twoNode {m₁ m₂ : ℕ} (j : Fin m₁) :
    (finCongr (twoNode_sum_eq m₁ m₂)).symm (Fin.castAdd m₂ j) =
      finSigmaFinEquiv (n := (![m₁, m₂] : Fin 2 → ℕ))
        ⟨0, Fin.cast (rfl : m₁ = (![m₁, m₂] : Fin 2 → ℕ) 0) j⟩ := by
  ext
  simp [Fin.castAdd]

private theorem finCongr_symm_natAdd_twoNode {m₁ m₂ : ℕ} (j : Fin m₂) :
    (finCongr (twoNode_sum_eq m₁ m₂)).symm (Fin.natAdd m₁ j) =
      finSigmaFinEquiv (n := (![m₁, m₂] : Fin 2 → ℕ))
        ⟨1, Fin.cast (rfl : m₂ = (![m₁, m₂] : Fin 2 → ℕ) 1) j⟩ := by
  ext
  simp [Fin.natAdd]

/-- The $(m_1 + m_2) \times (m_1 + m_2)$ two-node confluent Vandermonde matrix
$(V_G((X - \alpha_1)^{m_1}) \mid V_G((X - \alpha_2)^{m_2}))$, obtained by reindexing
`confluentVandermonde ![α₁, α₂] ![m₁, m₂]` to `Fin (m₁ + m₂)`. -/
def twoNodeConfluentVandermonde {F : Type*} [CommRing F] (α₁ α₂ : F) (m₁ m₂ : ℕ) :
    Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) F :=
  Matrix.reindex (finCongr (by simp : ∑ k : Fin 2, (![m₁, m₂] : Fin 2 → ℕ) k = m₁ + m₂))
    (finCongr (by simp : ∑ k : Fin 2, (![m₁, m₂] : Fin 2 → ℕ) k = m₁ + m₂))
    (confluentVandermonde (![α₁, α₂] : Fin 2 → F) ![m₁, m₂])

/-- Definitional unfolding of `twoNodeConfluentVandermonde`. -/
theorem twoNodeConfluentVandermonde_def {F : Type*} [CommRing F] (α₁ α₂ : F) (m₁ m₂ : ℕ) :
    twoNodeConfluentVandermonde α₁ α₂ m₁ m₂ =
      Matrix.reindex (finCongr (by simp : ∑ k : Fin 2, (![m₁, m₂] : Fin 2 → ℕ) k = m₁ + m₂))
        (finCongr (by simp : ∑ k : Fin 2, (![m₁, m₂] : Fin 2 → ℕ) k = m₁ + m₂))
        (confluentVandermonde (![α₁, α₂] : Fin 2 → F) ![m₁, m₂]) := by rfl

/-- Left-block entry formula for `twoNodeConfluentVandermonde` on columns `Fin.castAdd m₂ j`. -/
@[simp, grind =]
theorem twoNodeConfluentVandermonde_apply_castAdd {F : Type*} [CommRing F] (α₁ α₂ : F)
    (m₁ m₂ : ℕ) (i : Fin (m₁ + m₂)) (j : Fin m₁) :
    twoNodeConfluentVandermonde α₁ α₂ m₁ m₂ i (Fin.castAdd m₂ j) =
      confluentNodeBlock (m₁ + m₂) m₁ α₁ i j := by
  rw [twoNodeConfluentVandermonde_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    finCongr_symm_castAdd_twoNode]
  refine (confluentVandermonde_apply_finSigmaFinEquiv (![α₁, α₂] : Fin 2 → F) ![m₁, m₂]
    ((finCongr (twoNode_sum_eq m₁ m₂)).symm i) 0
    (Fin.cast (rfl : m₁ = (![m₁, m₂] : Fin 2 → ℕ) 0) j)).trans ?_
  rw [confluentNodeBlock_apply, confluentNodeBlock_apply]
  rfl

/-- Right-block entry formula for `twoNodeConfluentVandermonde` on columns `Fin.natAdd m₁ j`. -/
@[simp, grind =]
theorem twoNodeConfluentVandermonde_apply_natAdd {F : Type*} [CommRing F] (α₁ α₂ : F)
    (m₁ m₂ : ℕ) (i : Fin (m₁ + m₂)) (j : Fin m₂) :
    twoNodeConfluentVandermonde α₁ α₂ m₁ m₂ i (Fin.natAdd m₁ j) =
      confluentNodeBlock (m₁ + m₂) m₂ α₂ i j := by
  rw [twoNodeConfluentVandermonde_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    finCongr_symm_natAdd_twoNode]
  refine (confluentVandermonde_apply_finSigmaFinEquiv (![α₁, α₂] : Fin 2 → F) ![m₁, m₂]
    ((finCongr (twoNode_sum_eq m₁ m₂)).symm i) 1
    (Fin.cast (rfl : m₂ = (![m₁, m₂] : Fin 2 → ℕ) 1) j)).trans ?_
  rw [confluentNodeBlock_apply, confluentNodeBlock_apply]
  rfl

/-- Upper $m_1 \times (m_1 + m_2)$ block $(a_{i j})$ of the explicit two-node confluent Vandermonde
inverse, given in $0$-based indexing ($i' = i + 1$, $j' = j + 1$) by the double-binomial sum:
$$a_{i, j} = \sum_{p=0}^{m_1 - 1 - i}
  \frac{(-1)^{m_2 + (i + 1) + (j + 1)} \binom{m_2 + p - 1}{m_2 - 1}}
    {(\alpha_1 - \alpha_2)^{m_2 + p}}
  \sum_{r=0}^j \binom{i + p}{r} \binom{m_2}{j - r} \alpha_1^{p + i - r}
  \alpha_2^{m_2 + r - j}.$$ -/
def twoNodeInvBlockA {F : Type*} [Field F] (α₁ α₂ : F) (m₁ m₂ : ℕ) :
    Matrix (Fin m₁) (Fin (m₁ + m₂)) F :=
  Matrix.of fun i j ↦
    ∑ p ∈ Finset.range (m₁ - i.val),
      ((-1 : F) ^ (m₂ + (i.val + 1) + (j.val + 1)) *
        ((m₂ + p - 1).choose (m₂ - 1) : F) / (α₁ - α₂) ^ (m₂ + p)) *
      ∑ r ∈ Finset.range (j.val + 1),
        ((i.val + p).choose r : F) * (m₂.choose (j.val - r) : F) *
          α₁ ^ (p + i.val - r) * α₂ ^ (m₂ + r - j.val)

/-- Definitional unfolding of `twoNodeInvBlockA`. -/
theorem twoNodeInvBlockA_def {F : Type*} [Field F] (α₁ α₂ : F) (m₁ m₂ : ℕ) :
    twoNodeInvBlockA α₁ α₂ m₁ m₂ = Matrix.of fun i j ↦
      ∑ p ∈ Finset.range (m₁ - i.val),
        ((-1 : F) ^ (m₂ + (i.val + 1) + (j.val + 1)) *
          ((m₂ + p - 1).choose (m₂ - 1) : F) / (α₁ - α₂) ^ (m₂ + p)) *
        ∑ r ∈ Finset.range (j.val + 1),
          ((i.val + p).choose r : F) * (m₂.choose (j.val - r) : F) *
            α₁ ^ (p + i.val - r) * α₂ ^ (m₂ + r - j.val) := by rfl

@[simp, grind =]
theorem twoNodeInvBlockA_apply {F : Type*} [Field F] (α₁ α₂ : F) (m₁ m₂ : ℕ)
    (i : Fin m₁) (j : Fin (m₁ + m₂)) :
    twoNodeInvBlockA α₁ α₂ m₁ m₂ i j =
      ∑ p ∈ Finset.range (m₁ - i.val),
        ((-1 : F) ^ (m₂ + (i.val + 1) + (j.val + 1)) *
          ((m₂ + p - 1).choose (m₂ - 1) : F) / (α₁ - α₂) ^ (m₂ + p)) *
        ∑ r ∈ Finset.range (j.val + 1),
          ((i.val + p).choose r : F) * (m₂.choose (j.val - r) : F) *
            α₁ ^ (p + i.val - r) * α₂ ^ (m₂ + r - j.val) := by rfl

/-- Lower $m_2 \times (m_1 + m_2)$ block $(b_{i j})$ of the explicit two-node confluent Vandermonde
inverse, given in $0$-based indexing ($i' = i + 1$, $j' = j + 1$) by the double-binomial sum:
$$b_{i, j} = \sum_{p=0}^{m_2 - 1 - i}
  \frac{(-1)^{m_1 + (i + 1) + (j + 1)} \binom{m_1 + p - 1}{m_1 - 1}}
    {(\alpha_2 - \alpha_1)^{m_1 + p}}
  \sum_{r=0}^j \binom{m_1}{j - r} \binom{i + p}{r} \alpha_1^{m_1 + r - j}
  \alpha_2^{p + i - r}.$$ -/
def twoNodeInvBlockB {F : Type*} [Field F] (α₁ α₂ : F) (m₁ m₂ : ℕ) :
    Matrix (Fin m₂) (Fin (m₁ + m₂)) F :=
  Matrix.of fun i j ↦
    ∑ p ∈ Finset.range (m₂ - i.val),
      ((-1 : F) ^ (m₁ + (i.val + 1) + (j.val + 1)) *
        ((m₁ + p - 1).choose (m₁ - 1) : F) / (α₂ - α₁) ^ (m₁ + p)) *
      ∑ r ∈ Finset.range (j.val + 1),
        (m₁.choose (j.val - r) : F) * ((i.val + p).choose r : F) *
          α₁ ^ (m₁ + r - j.val) * α₂ ^ (p + i.val - r)

/-- Definitional unfolding of `twoNodeInvBlockB`. -/
theorem twoNodeInvBlockB_def {F : Type*} [Field F] (α₁ α₂ : F) (m₁ m₂ : ℕ) :
    twoNodeInvBlockB α₁ α₂ m₁ m₂ = Matrix.of fun i j ↦
      ∑ p ∈ Finset.range (m₂ - i.val),
        ((-1 : F) ^ (m₁ + (i.val + 1) + (j.val + 1)) *
          ((m₁ + p - 1).choose (m₁ - 1) : F) / (α₂ - α₁) ^ (m₁ + p)) *
        ∑ r ∈ Finset.range (j.val + 1),
          (m₁.choose (j.val - r) : F) * ((i.val + p).choose r : F) *
            α₁ ^ (m₁ + r - j.val) * α₂ ^ (p + i.val - r) := by rfl

@[simp, grind =]
theorem twoNodeInvBlockB_apply {F : Type*} [Field F] (α₁ α₂ : F) (m₁ m₂ : ℕ)
    (i : Fin m₂) (j : Fin (m₁ + m₂)) :
    twoNodeInvBlockB α₁ α₂ m₁ m₂ i j =
      ∑ p ∈ Finset.range (m₂ - i.val),
        ((-1 : F) ^ (m₁ + (i.val + 1) + (j.val + 1)) *
          ((m₁ + p - 1).choose (m₁ - 1) : F) / (α₂ - α₁) ^ (m₁ + p)) *
        ∑ r ∈ Finset.range (j.val + 1),
          (m₁.choose (j.val - r) : F) * ((i.val + p).choose r : F) *
            α₁ ^ (m₁ + r - j.val) * α₂ ^ (p + i.val - r) := by rfl

/-- The explicit $(m_1 + m_2) \times (m_1 + m_2)$ two-node confluent Vandermonde inverse matrix,
stacking `twoNodeInvBlockA` above `twoNodeInvBlockB` along `finSumFinEquiv`. -/
def twoNodeConfluentVandermondeInv {F : Type*} [Field F] (α₁ α₂ : F) (m₁ m₂ : ℕ) :
    Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) F :=
  Matrix.of fun r c ↦
    Sum.elim (fun i ↦ twoNodeInvBlockA α₁ α₂ m₁ m₂ i c)
      (fun i ↦ twoNodeInvBlockB α₁ α₂ m₁ m₂ i c) (finSumFinEquiv.symm r)

/-- Definitional unfolding of `twoNodeConfluentVandermondeInv`. -/
theorem twoNodeConfluentVandermondeInv_def {F : Type*} [Field F] (α₁ α₂ : F) (m₁ m₂ : ℕ) :
    twoNodeConfluentVandermondeInv α₁ α₂ m₁ m₂ = Matrix.of fun r c ↦
      Sum.elim (fun i ↦ twoNodeInvBlockA α₁ α₂ m₁ m₂ i c)
        (fun i ↦ twoNodeInvBlockB α₁ α₂ m₁ m₂ i c) (finSumFinEquiv.symm r) := by rfl

/-- Upper-block row formula for `twoNodeConfluentVandermondeInv` at `Fin.castAdd m₂ i`. -/
@[simp, grind =]
theorem twoNodeConfluentVandermondeInv_apply_castAdd {F : Type*} [Field F] (α₁ α₂ : F)
    (m₁ m₂ : ℕ) (i : Fin m₁) (j : Fin (m₁ + m₂)) :
    twoNodeConfluentVandermondeInv α₁ α₂ m₁ m₂ (Fin.castAdd m₂ i) j =
      twoNodeInvBlockA α₁ α₂ m₁ m₂ i j := by
  simp [twoNodeConfluentVandermondeInv_def]

/-- Lower-block row formula for `twoNodeConfluentVandermondeInv` at `Fin.natAdd m₁ i`. -/
@[simp, grind =]
theorem twoNodeConfluentVandermondeInv_apply_natAdd {F : Type*} [Field F] (α₁ α₂ : F)
    (m₁ m₂ : ℕ) (i : Fin m₂) (j : Fin (m₁ + m₂)) :
    twoNodeConfluentVandermondeInv α₁ α₂ m₁ m₂ (Fin.natAdd m₁ i) j =
      twoNodeInvBlockB α₁ α₂ m₁ m₂ i j := by
  simp [twoNodeConfluentVandermondeInv_def]

/-! #### Binomial-antidiagonal coefficient extraction for two-factor shifted monomials -/

private theorem coeff_X_sub_C_pow {F : Type*} [CommRing F] (α : F) (n k : ℕ) :
    ((X - C α) ^ n).coeff k = (n.choose k : F) * (-α) ^ (n - k) := by
  rw [← shiftedMonomialPoly_def, shiftedMonomialPoly_eq_sum, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_boole]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · rw [Finset.mem_range] at hk
    push Not at hk
    rw [Nat.choose_eq_zero_of_lt (by omega : n < k), Nat.cast_zero, zero_mul]

private theorem neg_one_pow_eq_of_add_two_mul {F : Type*} [Ring F] {u v k p : ℕ}
    (h : u + 2 * k = 2 * p + v) : (-1 : F) ^ u = (-1 : F) ^ v := by
  have h1 : (-1 : F) ^ (u + 2 * k) = (-1 : F) ^ u := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  have h2 : (-1 : F) ^ (2 * p + v) = (-1 : F) ^ v := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [← h1, h, h2]

private theorem coeff_twoNode_monomial_term {F : Type*} [CommRing F] (α₁ α₂ : F)
    (i p m₂ j : ℕ) :
    ((-1 : F) ^ p *
        (((X - C α₁) ^ (p + i) * (X - C α₂) ^ m₂ : F[X]).coeff j)) =
      (-1 : F) ^ (m₂ + (i + 1) + (j + 1)) *
        ∑ r ∈ Finset.range (j + 1),
          ((i + p).choose r : F) * (m₂.choose (j - r) : F) *
            α₁ ^ (p + i - r) * α₂ ^ (m₂ + r - j) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  rw [coeff_X_sub_C_pow, coeff_X_sub_C_pow, add_comm p i]
  by_cases hr1 : r ≤ i + p
  · by_cases hr2 : j - r ≤ m₂
    · have hsub : m₂ - (j - r) = m₂ + r - j := by omega
      have hneg1 : (-α₁) ^ (i + p - r) = (-1 : F) ^ (i + p - r) * α₁ ^ (i + p - r) := by
        rw [neg_eq_neg_one_mul, mul_pow]
      have hneg2 : (-α₂) ^ (m₂ - (j - r)) = (-1 : F) ^ (m₂ + r - j) * α₂ ^ (m₂ + r - j) := by
        rw [hsub, neg_eq_neg_one_mul, mul_pow]
      have hsign :
          (-1 : F) ^ p * ((-1 : F) ^ (i + p - r) * (-1 : F) ^ (m₂ + r - j)) =
            (-1 : F) ^ (m₂ + (i + 1) + (j + 1)) := by
        rw [← pow_add, ← pow_add]
        exact neg_one_pow_eq_of_add_two_mul (k := j + 1) (p := p) (by omega)
      rw [hneg1, hneg2]
      linear_combination
        ((i + p).choose r : F) * (m₂.choose (j - r) : F) *
          α₁ ^ (i + p - r) * α₂ ^ (m₂ + r - j) * hsign
    · push Not at hr2
      rw [Nat.choose_eq_zero_of_lt hr2]
      simp
  · push Not at hr1
    rw [Nat.choose_eq_zero_of_lt hr1]
    simp

/-- Over a field of characteristic zero, the first Maclaurin inverse block
`confluentInvBlock ![α₁, α₂] ![m₁, m₂] 0` coincides entrywise with the explicit double-binomial
block `twoNodeInvBlockA α₁ α₂ m₁ m₂` (up to `finCongr` on the column index). -/
theorem confluentInvBlock_twoNode_first_eq {F : Type*} [Field F] [CharZero F] {α₁ α₂ : F}
    (hα : α₁ ≠ α₂) (m₁ : ℕ) {m₂ : ℕ} (hm₂ : 0 < m₂)
    (i : Fin m₁) (j : Fin (∑ k : Fin 2, (![m₁, m₂] : Fin 2 → ℕ) k)) :
    confluentInvBlock (![α₁, α₂] : Fin 2 → F) ![m₁, m₂] 0 i j =
      twoNodeInvBlockA α₁ α₂ m₁ m₂ i (finCongr (by simp) j) := by
  refine (confluentInvBlock_apply_eq_coeff (![α₁, α₂] : Fin 2 → F) ![m₁, m₂] 0
    (Fin.cast (rfl : m₁ = (![m₁, m₂] : Fin 2 → ℕ) 0) i) j).trans ?_
  change (hermiteBasisPoly (![α₁, α₂] : Fin 2 → F) ![m₁, m₂] 0 i.val).coeff j.val = _
  rw [hermiteBasisPoly_twoNode_first hα m₁ hm₂ i.val,
    Polynomial.finsetSum_coeff, twoNodeInvBlockA_apply]
  change (∑ p ∈ Finset.range (m₁ - i.val),
      (C (((-1 : F) ^ p * ((m₂ + p - 1).choose (m₂ - 1) : F)) / (α₁ - α₂) ^ (m₂ + p)) *
        (X - C α₁) ^ (p + i.val) * (X - C α₂) ^ m₂).coeff j.val) = _
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [mul_assoc, Polynomial.coeff_C_mul]
  have hterm := coeff_twoNode_monomial_term α₁ α₂ i.val p m₂ j.val
  have hjval : (finCongr (twoNode_sum_eq m₁ m₂) j).val = j.val := rfl
  rw [hjval]
  calc
    ((-1 : F) ^ p * ((m₂ + p - 1).choose (m₂ - 1) : F) / (α₁ - α₂) ^ (m₂ + p)) *
        ((X - C α₁) ^ (p + i.val) * (X - C α₂) ^ m₂).coeff j.val
      = (((m₂ + p - 1).choose (m₂ - 1) : F) / (α₁ - α₂) ^ (m₂ + p)) *
          ((-1 : F) ^ p * ((X - C α₁) ^ (p + i.val) * (X - C α₂) ^ m₂).coeff j.val) := by ring
    _ = (((m₂ + p - 1).choose (m₂ - 1) : F) / (α₁ - α₂) ^ (m₂ + p)) *
          ((-1 : F) ^ (m₂ + (i.val + 1) + (j.val + 1)) *
            ∑ r ∈ Finset.range (j.val + 1),
              ((i.val + p).choose r : F) * (m₂.choose (j.val - r) : F) *
                α₁ ^ (p + i.val - r) * α₂ ^ (m₂ + r - j.val)) := by rw [hterm]
    _ = ((-1 : F) ^ (m₂ + (i.val + 1) + (j.val + 1)) *
          ((m₂ + p - 1).choose (m₂ - 1) : F) / (α₁ - α₂) ^ (m₂ + p)) *
          ∑ r ∈ Finset.range (j.val + 1),
            ((i.val + p).choose r : F) * (m₂.choose (j.val - r) : F) *
              α₁ ^ (p + i.val - r) * α₂ ^ (m₂ + r - j.val) := by ring

/-- Over a field of characteristic zero, the second Maclaurin inverse block
`confluentInvBlock ![α₁, α₂] ![m₁, m₂] 1` coincides entrywise with the explicit double-binomial
block `twoNodeInvBlockB α₁ α₂ m₁ m₂` (up to `finCongr` on the column index). -/
theorem confluentInvBlock_twoNode_second_eq {F : Type*} [Field F] [CharZero F] {α₁ α₂ : F}
    (hα : α₁ ≠ α₂) {m₁ : ℕ} (hm₁ : 0 < m₁) (m₂ : ℕ)
    (i : Fin m₂) (j : Fin (∑ k : Fin 2, (![m₁, m₂] : Fin 2 → ℕ) k)) :
    confluentInvBlock (![α₁, α₂] : Fin 2 → F) ![m₁, m₂] 1 i j =
      twoNodeInvBlockB α₁ α₂ m₁ m₂ i (finCongr (by simp) j) := by
  refine (confluentInvBlock_apply_eq_coeff (![α₁, α₂] : Fin 2 → F) ![m₁, m₂] 1
    (Fin.cast (rfl : m₂ = (![m₁, m₂] : Fin 2 → ℕ) 1) i) j).trans ?_
  change (hermiteBasisPoly (![α₁, α₂] : Fin 2 → F) ![m₁, m₂] 1 i.val).coeff j.val = _
  rw [hermiteBasisPoly_twoNode_second hα hm₁ m₂ i.val,
    Polynomial.finsetSum_coeff, twoNodeInvBlockB_apply]
  change (∑ p ∈ Finset.range (m₂ - i.val),
      (C (((-1 : F) ^ p * ((m₁ + p - 1).choose (m₁ - 1) : F)) / (α₂ - α₁) ^ (m₁ + p)) *
        (X - C α₁) ^ m₁ * (X - C α₂) ^ (p + i.val)).coeff j.val) = _
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [mul_assoc, Polynomial.coeff_C_mul,
    mul_comm ((X - C α₁) ^ m₁) ((X - C α₂) ^ (p + i.val))]
  have hterm := coeff_twoNode_monomial_term α₂ α₁ i.val p m₁ j.val
  have hjval : (finCongr (twoNode_sum_eq m₁ m₂) j).val = j.val := rfl
  rw [hjval]
  have hinner :
      (∑ r ∈ Finset.range (j.val + 1),
          ((i.val + p).choose r : F) * (m₁.choose (j.val - r) : F) *
            α₂ ^ (p + i.val - r) * α₁ ^ (m₁ + r - j.val)) =
        ∑ r ∈ Finset.range (j.val + 1),
          (m₁.choose (j.val - r) : F) * ((i.val + p).choose r : F) *
            α₁ ^ (m₁ + r - j.val) * α₂ ^ (p + i.val - r) :=
    Finset.sum_congr rfl fun r _ ↦ by ring
  calc
    ((-1 : F) ^ p * ((m₁ + p - 1).choose (m₁ - 1) : F) / (α₂ - α₁) ^ (m₁ + p)) *
        ((X - C α₂) ^ (p + i.val) * (X - C α₁) ^ m₁).coeff j.val
      = (((m₁ + p - 1).choose (m₁ - 1) : F) / (α₂ - α₁) ^ (m₁ + p)) *
          ((-1 : F) ^ p * ((X - C α₂) ^ (p + i.val) * (X - C α₁) ^ m₁).coeff j.val) := by ring
    _ = (((m₁ + p - 1).choose (m₁ - 1) : F) / (α₂ - α₁) ^ (m₁ + p)) *
          ((-1 : F) ^ (m₁ + (i.val + 1) + (j.val + 1)) *
            ∑ r ∈ Finset.range (j.val + 1),
              (m₁.choose (j.val - r) : F) * ((i.val + p).choose r : F) *
                α₁ ^ (m₁ + r - j.val) * α₂ ^ (p + i.val - r)) := by rw [hterm, hinner]
    _ = ((-1 : F) ^ (m₁ + (i.val + 1) + (j.val + 1)) *
          ((m₁ + p - 1).choose (m₁ - 1) : F) / (α₂ - α₁) ^ (m₁ + p)) *
          ∑ r ∈ Finset.range (j.val + 1),
            (m₁.choose (j.val - r) : F) * ((i.val + p).choose r : F) *
              α₁ ^ (m₁ + r - j.val) * α₂ ^ (p + i.val - r) := by ring

/-- Reindexing `confluentVandermondeInv ![α₁, α₂] ![m₁, m₂]` to `Fin (m₁ + m₂)` yields
`twoNodeConfluentVandermondeInv α₁ α₂ m₁ m₂`. -/
theorem confluentVandermondeInv_twoNode_reindex_eq {F : Type*} [Field F] [CharZero F]
    {α₁ α₂ : F} (hα : α₁ ≠ α₂) {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    Matrix.reindex (finCongr (by simp : ∑ k : Fin 2, (![m₁, m₂] : Fin 2 → ℕ) k = m₁ + m₂))
      (finCongr (by simp : ∑ k : Fin 2, (![m₁, m₂] : Fin 2 → ℕ) k = m₁ + m₂))
      (confluentVandermondeInv (![α₁, α₂] : Fin 2 → F) ![m₁, m₂]) =
      twoNodeConfluentVandermondeInv α₁ α₂ m₁ m₂ := by
  ext r c
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) r
  · rw [twoNodeConfluentVandermondeInv_apply_castAdd, Matrix.reindex_apply, Matrix.submatrix_apply,
      finCongr_symm_castAdd_twoNode]
    refine (confluentVandermondeInv_apply_finSigmaFinEquiv (![α₁, α₂] : Fin 2 → F) ![m₁, m₂] 0
      (Fin.cast (rfl : m₁ = (![m₁, m₂] : Fin 2 → ℕ) 0) i)
      ((finCongr (twoNode_sum_eq m₁ m₂)).symm c)).trans ?_
    refine (confluentInvBlock_twoNode_first_eq hα m₁ hm₂ i
      ((finCongr (twoNode_sum_eq m₁ m₂)).symm c)).trans ?_
    simp
  · rw [twoNodeConfluentVandermondeInv_apply_natAdd, Matrix.reindex_apply, Matrix.submatrix_apply,
      finCongr_symm_natAdd_twoNode]
    refine (confluentVandermondeInv_apply_finSigmaFinEquiv (![α₁, α₂] : Fin 2 → F) ![m₁, m₂] 1
      (Fin.cast (rfl : m₂ = (![m₁, m₂] : Fin 2 → ℕ) 1) i)
      ((finCongr (twoNode_sum_eq m₁ m₂)).symm c)).trans ?_
    refine (confluentInvBlock_twoNode_second_eq hα hm₁ m₂ i
      ((finCongr (twoNode_sum_eq m₁ m₂)).symm c)).trans ?_
    simp

private theorem matrix_reindex_mul_eq {l l' R : Type*} [Fintype l] [Fintype l']
    [NonUnitalNonAssocSemiring R] (e : l ≃ l') (A B : Matrix l l R) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm fun k ↦ A (e.symm i) k * B k (e.symm j)

private theorem matrix_reindex_one_eq {l l' R : Type*} [DecidableEq l] [DecidableEq l']
    [Zero R] [One R] (e : l ≃ l') :
    Matrix.reindex e e (1 : Matrix l l R) = 1 := by
  ext i j
  simp [Matrix.one_apply]

/-- Right-inverse identity for `twoNodeConfluentVandermonde` and `twoNodeConfluentVandermondeInv`
over a field of characteristic zero with $\alpha_1 \ne \alpha_2$, $m_1 > 0$, and $m_2 > 0$. -/
theorem twoNodeConfluentVandermonde_mul_inv {F : Type*} [Field F] [CharZero F] {α₁ α₂ : F}
    (hα : α₁ ≠ α₂) {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    twoNodeConfluentVandermonde α₁ α₂ m₁ m₂ *
      twoNodeConfluentVandermondeInv α₁ α₂ m₁ m₂ = 1 := by
  rw [twoNodeConfluentVandermonde_def, ← confluentVandermondeInv_twoNode_reindex_eq hα hm₁ hm₂,
    matrix_reindex_mul_eq,
    confluentVandermonde_mul_inv (twoNode_injective hα) (twoNode_pos hm₁ hm₂),
    matrix_reindex_one_eq]

/-- Left-inverse identity for `twoNodeConfluentVandermondeInv` and `twoNodeConfluentVandermonde`
over a field of characteristic zero with $\alpha_1 \ne \alpha_2$, $m_1 > 0$, and $m_2 > 0$. -/
theorem twoNodeConfluentVandermondeInv_mul {F : Type*} [Field F] [CharZero F] {α₁ α₂ : F}
    (hα : α₁ ≠ α₂) {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    twoNodeConfluentVandermondeInv α₁ α₂ m₁ m₂ *
      twoNodeConfluentVandermonde α₁ α₂ m₁ m₂ = 1 := by
  rw [twoNodeConfluentVandermonde_def, ← confluentVandermondeInv_twoNode_reindex_eq hα hm₁ hm₂,
    matrix_reindex_mul_eq,
    confluentVandermondeInv_mul (twoNode_injective hα) (twoNode_pos hm₁ hm₂),
    matrix_reindex_one_eq]

/-- `twoNodeConfluentVandermonde α₁ α₂ m₁ m₂` is a unit over a field of characteristic zero when
$\alpha_1 \ne \alpha_2$, $m_1 > 0$, and $m_2 > 0$. -/
theorem isUnit_twoNodeConfluentVandermonde {F : Type*} [Field F] [CharZero F] {α₁ α₂ : F}
    (hα : α₁ ≠ α₂) {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    IsUnit (twoNodeConfluentVandermonde α₁ α₂ m₁ m₂) :=
  ⟨⟨twoNodeConfluentVandermonde α₁ α₂ m₁ m₂, twoNodeConfluentVandermondeInv α₁ α₂ m₁ m₂,
    twoNodeConfluentVandermonde_mul_inv hα hm₁ hm₂,
    twoNodeConfluentVandermondeInv_mul hα hm₁ hm₂⟩, rfl⟩

/-- Explicit closed-form inverse of the two-node confluent Vandermonde matrix over a field of
characteristic zero with $\alpha_1 \ne \alpha_2$ and positive multiplicities $m_1, m_2 > 0$. -/
theorem twoNodeConfluentVandermonde_inv {F : Type*} [Field F] [CharZero F] {α₁ α₂ : F}
    (hα : α₁ ≠ α₂) {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    (twoNodeConfluentVandermonde α₁ α₂ m₁ m₂)⁻¹ =
      twoNodeConfluentVandermondeInv α₁ α₂ m₁ m₂ := by
  rw [twoNodeConfluentVandermonde_def,
    confluentVandermonde_reindex_inv (twoNode_injective hα) (twoNode_pos hm₁ hm₂)
      (twoNode_sum_eq m₁ m₂),
    confluentVandermondeInv_twoNode_reindex_eq hα hm₁ hm₂]

end TwoNodeConfluentInverse

/-! ### 3. Explicit $4 \times 4$ confluent Vandermonde example with multiplicities $(3, 1)$ -/

section ExampleConfluent31

/-- The $4 \times 4$ two-node confluent Vandermonde matrix associated with $(X - \alpha_1)^3
(X - \alpha_2)$:
$$K = \begin{pmatrix}
  1 & 0 & 0 & 1 \\
  \alpha_1 & 1 & 0 & \alpha_2 \\
  \alpha_1^2 & 2\alpha_1 & 1 & \alpha_2^2 \\
  \alpha_1^3 & 3\alpha_1^2 & 3\alpha_1 & \alpha_2^3
\end{pmatrix}.$$ -/
def exampleConfluentMatrix {F : Type*} [CommRing F] (α₁ α₂ : F) : Matrix (Fin 4) (Fin 4) F :=
  Matrix.of ![![1, 0, 0, 1],
              ![α₁, 1, 0, α₂],
              ![α₁ ^ 2, 2 * α₁, 1, α₂ ^ 2],
              ![α₁ ^ 3, 3 * α₁ ^ 2, 3 * α₁, α₂ ^ 3]]

/-- Definitional unfolding of `exampleConfluentMatrix`. -/
theorem exampleConfluentMatrix_def {F : Type*} [CommRing F] (α₁ α₂ : F) :
    exampleConfluentMatrix α₁ α₂ =
      Matrix.of ![![1, 0, 0, 1],
                  ![α₁, 1, 0, α₂],
                  ![α₁ ^ 2, 2 * α₁, 1, α₂ ^ 2],
                  ![α₁ ^ 3, 3 * α₁ ^ 2, 3 * α₁, α₂ ^ 3]] := by rfl

/-- `exampleConfluentMatrix α₁ α₂` equals `twoNodeConfluentVandermonde α₁ α₂ 3 1`. -/
theorem exampleConfluentMatrix_eq_twoNodeConfluentVandermonde {F : Type*} [CommRing F]
    (α₁ α₂ : F) :
    exampleConfluentMatrix α₁ α₂ = twoNodeConfluentVandermonde α₁ α₂ 3 1 := by
  ext i j
  have hcol : ∀ c : Fin 4,
      twoNodeConfluentVandermonde α₁ α₂ 3 1 i c =
        if c = 0 then confluentNodeBlock 4 3 α₁ i 0
        else if c = 1 then confluentNodeBlock 4 3 α₁ i 1
        else if c = 2 then confluentNodeBlock 4 3 α₁ i 2
        else confluentNodeBlock 4 1 α₂ i 0 := by
    intro c
    fin_cases c
    · simpa using twoNodeConfluentVandermonde_apply_castAdd α₁ α₂ 3 1 i 0
    · simpa using twoNodeConfluentVandermonde_apply_castAdd α₁ α₂ 3 1 i 1
    · simpa using twoNodeConfluentVandermonde_apply_castAdd α₁ α₂ 3 1 i 2
    · simpa using twoNodeConfluentVandermonde_apply_natAdd α₁ α₂ 3 1 i 0
  rw [hcol j, exampleConfluentMatrix_def]
  fin_cases i <;> fin_cases j <;> simp [confluentNodeBlock_apply]

private theorem poly_eq_of_mul_C {F : Type*} [Field F] {p q : F[X]} {d : F} (hd : d ≠ 0)
    (h : p * C d = q * C d) : p = q :=
  mul_right_cancel₀ (Polynomial.C_ne_zero.mpr hd) h

private theorem C_div_mul_C_pow {F : Type*} [Field F] (a b : F) {k n : ℕ} (hb : b ≠ 0)
    (hkn : k ≤ n) :
    C (a / b ^ k) * C (b ^ n) = C (a * b ^ (n - k)) := by
  rw [← Polynomial.C_mul]
  congr 1
  have hbk : b ^ k ≠ 0 := pow_ne_zero k hb
  have hpow : b ^ n = b ^ k * b ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [hpow, ← mul_assoc, div_mul_cancel₀ a hbk]

/-- Explicit canonical-basis expansion of $L_{0, 0}(X)[P]$ for $P(X) = (X - \alpha_1)^3
(X - \alpha_2)$ with $\alpha_1 \ne \alpha_2$:
$$L_{0, 0}(X)[P] = \frac{-3\alpha_1^2 \alpha_2 + 3\alpha_1 \alpha_2^2 - \alpha_2^3}
  {(\alpha_1 - \alpha_2)^3}
  + \frac{3\alpha_1^2}{(\alpha_1 - \alpha_2)^3} X
  + \frac{-3\alpha_1}{(\alpha_1 - \alpha_2)^3} X^2
  + \frac{1}{(\alpha_1 - \alpha_2)^3} X^3.$$ -/
theorem hermiteBasisPoly_example_00 {F : Type*} [Field F] [CharZero F] {α₁ α₂ : F}
    (hα : α₁ ≠ α₂) :
    hermiteBasisPoly (![α₁, α₂] : Fin 2 → F) ![3, 1] 0 0 =
      C ((-3 * α₁ ^ 2 * α₂ + 3 * α₁ * α₂ ^ 2 - α₂ ^ 3) / (α₁ - α₂) ^ 3) +
        C (3 * α₁ ^ 2 / (α₁ - α₂) ^ 3) * X +
        C (-3 * α₁ / (α₁ - α₂) ^ 3) * X ^ 2 +
        C (1 / (α₁ - α₂) ^ 3) * X ^ 3 := by
  have hd : α₁ - α₂ ≠ 0 := sub_ne_zero.mpr hα
  refine poly_eq_of_mul_C (pow_ne_zero 3 hd) ?_
  rw [hermiteBasisPoly_twoNode_first hα 3 Nat.one_pos 0]
  simp only [Nat.sub_zero, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h0 := C_div_mul_C_pow (k := 1) (n := 3) ((-1 : F) ^ 0) (α₁ - α₂) hd (by decide)
  have h1 := C_div_mul_C_pow (k := 2) (n := 3) ((-1 : F) ^ 1) (α₁ - α₂) hd (by decide)
  have h2 := C_div_mul_C_pow (k := 3) (n := 3) ((-1 : F) ^ 2) (α₁ - α₂) hd (by decide)
  have hr0 := C_div_mul_C_pow (k := 3) (n := 3)
    (-3 * α₁ ^ 2 * α₂ + 3 * α₁ * α₂ ^ 2 - α₂ ^ 3) (α₁ - α₂) hd (by decide)
  have hr1 := C_div_mul_C_pow (k := 3) (n := 3) (3 * α₁ ^ 2) (α₁ - α₂) hd (by decide)
  have hr2 := C_div_mul_C_pow (k := 3) (n := 3) (-3 * α₁) (α₁ - α₂) hd (by decide)
  have hr3 := C_div_mul_C_pow (k := 3) (n := 3) (1 : F) (α₁ - α₂) hd (by decide)
  calc
    (C ((-1 : F) ^ 0 / (α₁ - α₂) ^ 1) * (X - C α₁) ^ 0 * (X - C α₂) ^ 1 +
        C ((-1 : F) ^ 1 / (α₁ - α₂) ^ 2) * (X - C α₁) ^ 1 * (X - C α₂) ^ 1 +
        C ((-1 : F) ^ 2 / (α₁ - α₂) ^ 3) * (X - C α₁) ^ 2 * (X - C α₂) ^ 1) *
        C ((α₁ - α₂) ^ 3)
      = (C ((-1 : F) ^ 0 / (α₁ - α₂) ^ 1) * C ((α₁ - α₂) ^ 3)) * (X - C α₂) +
          (C ((-1 : F) ^ 1 / (α₁ - α₂) ^ 2) * C ((α₁ - α₂) ^ 3)) * (X - C α₁) * (X - C α₂) +
          (C ((-1 : F) ^ 2 / (α₁ - α₂) ^ 3) * C ((α₁ - α₂) ^ 3)) * (X - C α₁) ^ 2 *
            (X - C α₂) := by ring
    _ = C ((-1 : F) ^ 0 * (α₁ - α₂) ^ (3 - 1)) * (X - C α₂) +
          C ((-1 : F) ^ 1 * (α₁ - α₂) ^ (3 - 2)) * (X - C α₁) * (X - C α₂) +
          C ((-1 : F) ^ 2 * (α₁ - α₂) ^ (3 - 3)) * (X - C α₁) ^ 2 * (X - C α₂) := by
          rw [h0, h1, h2]
    _ = C ((-3 * α₁ ^ 2 * α₂ + 3 * α₁ * α₂ ^ 2 - α₂ ^ 3) * (α₁ - α₂) ^ (3 - 3)) +
          C (3 * α₁ ^ 2 * (α₁ - α₂) ^ (3 - 3)) * X +
          C (-3 * α₁ * (α₁ - α₂) ^ (3 - 3)) * X ^ 2 +
          C ((1 : F) * (α₁ - α₂) ^ (3 - 3)) * X ^ 3 := by
          norm_num [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
          ring
    _ = (C ((-3 * α₁ ^ 2 * α₂ + 3 * α₁ * α₂ ^ 2 - α₂ ^ 3) / (α₁ - α₂) ^ 3) +
          C (3 * α₁ ^ 2 / (α₁ - α₂) ^ 3) * X +
          C (-3 * α₁ / (α₁ - α₂) ^ 3) * X ^ 2 +
          C (1 / (α₁ - α₂) ^ 3) * X ^ 3) * C ((α₁ - α₂) ^ 3) := by
          rw [← hr0, ← hr1, ← hr2, ← hr3]
          ring

/-- Explicit canonical-basis expansion of $L_{0, 1}(X)[P]$ for $P(X) = (X - \alpha_1)^3
(X - \alpha_2)$ with $\alpha_1 \ne \alpha_2$:
$$L_{0, 1}(X)[P] = \frac{2\alpha_1^2 \alpha_2 - \alpha_1 \alpha_2^2}{(\alpha_1 - \alpha_2)^2}
  + \frac{\alpha_2^2 - 2\alpha_1^2 - 2\alpha_1 \alpha_2}{(\alpha_1 - \alpha_2)^2} X
  + \frac{3\alpha_1}{(\alpha_1 - \alpha_2)^2} X^2
  + \frac{-1}{(\alpha_1 - \alpha_2)^2} X^3.$$ -/
theorem hermiteBasisPoly_example_01 {F : Type*} [Field F] [CharZero F] {α₁ α₂ : F}
    (hα : α₁ ≠ α₂) :
    hermiteBasisPoly (![α₁, α₂] : Fin 2 → F) ![3, 1] 0 1 =
      C ((2 * α₁ ^ 2 * α₂ - α₁ * α₂ ^ 2) / (α₁ - α₂) ^ 2) +
        C ((α₂ ^ 2 - 2 * α₁ ^ 2 - 2 * α₁ * α₂) / (α₁ - α₂) ^ 2) * X +
        C (3 * α₁ / (α₁ - α₂) ^ 2) * X ^ 2 +
        C (-1 / (α₁ - α₂) ^ 2) * X ^ 3 := by
  have hd : α₁ - α₂ ≠ 0 := sub_ne_zero.mpr hα
  refine poly_eq_of_mul_C (pow_ne_zero 2 hd) ?_
  rw [hermiteBasisPoly_twoNode_first hα 3 Nat.one_pos 1]
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h0 := C_div_mul_C_pow (k := 1) (n := 2) ((-1 : F) ^ 0) (α₁ - α₂) hd (by decide)
  have h1 := C_div_mul_C_pow (k := 2) (n := 2) ((-1 : F) ^ 1) (α₁ - α₂) hd (by decide)
  have hr0 := C_div_mul_C_pow (k := 2) (n := 2)
    (2 * α₁ ^ 2 * α₂ - α₁ * α₂ ^ 2) (α₁ - α₂) hd (by decide)
  have hr1 := C_div_mul_C_pow (k := 2) (n := 2)
    (α₂ ^ 2 - 2 * α₁ ^ 2 - 2 * α₁ * α₂) (α₁ - α₂) hd (by decide)
  have hr2 := C_div_mul_C_pow (k := 2) (n := 2) (3 * α₁) (α₁ - α₂) hd (by decide)
  have hr3 := C_div_mul_C_pow (k := 2) (n := 2) (-1 : F) (α₁ - α₂) hd (by decide)
  calc
    (C ((-1 : F) ^ 0 / (α₁ - α₂) ^ 1) * (X - C α₁) ^ 1 * (X - C α₂) ^ 1 +
        C ((-1 : F) ^ 1 / (α₁ - α₂) ^ 2) * (X - C α₁) ^ 2 * (X - C α₂) ^ 1) *
        C ((α₁ - α₂) ^ 2)
      = (C ((-1 : F) ^ 0 / (α₁ - α₂) ^ 1) * C ((α₁ - α₂) ^ 2)) * (X - C α₁) * (X - C α₂) +
          (C ((-1 : F) ^ 1 / (α₁ - α₂) ^ 2) * C ((α₁ - α₂) ^ 2)) * (X - C α₁) ^ 2 *
            (X - C α₂) := by ring
    _ = C ((-1 : F) ^ 0 * (α₁ - α₂) ^ (2 - 1)) * (X - C α₁) * (X - C α₂) +
          C ((-1 : F) ^ 1 * (α₁ - α₂) ^ (2 - 2)) * (X - C α₁) ^ 2 * (X - C α₂) := by
          rw [h0, h1]
    _ = C ((2 * α₁ ^ 2 * α₂ - α₁ * α₂ ^ 2) * (α₁ - α₂) ^ (2 - 2)) +
          C ((α₂ ^ 2 - 2 * α₁ ^ 2 - 2 * α₁ * α₂) * (α₁ - α₂) ^ (2 - 2)) * X +
          C (3 * α₁ * (α₁ - α₂) ^ (2 - 2)) * X ^ 2 +
          C ((-1 : F) * (α₁ - α₂) ^ (2 - 2)) * X ^ 3 := by
          norm_num [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
          ring
    _ = (C ((2 * α₁ ^ 2 * α₂ - α₁ * α₂ ^ 2) / (α₁ - α₂) ^ 2) +
          C ((α₂ ^ 2 - 2 * α₁ ^ 2 - 2 * α₁ * α₂) / (α₁ - α₂) ^ 2) * X +
          C (3 * α₁ / (α₁ - α₂) ^ 2) * X ^ 2 +
          C (-1 / (α₁ - α₂) ^ 2) * X ^ 3) * C ((α₁ - α₂) ^ 2) := by
          rw [← hr0, ← hr1, ← hr2, ← hr3]
          ring

/-- Explicit canonical-basis expansion of $L_{0, 2}(X)[P]$ for $P(X) = (X - \alpha_1)^3
(X - \alpha_2)$ with $\alpha_1 \ne \alpha_2$:
$$L_{0, 2}(X)[P] = \frac{-\alpha_1^2 \alpha_2}{\alpha_1 - \alpha_2}
  + \frac{\alpha_1^2 + 2\alpha_1 \alpha_2}{\alpha_1 - \alpha_2} X
  - \frac{2\alpha_1 + \alpha_2}{\alpha_1 - \alpha_2} X^2
  + \frac{1}{\alpha_1 - \alpha_2} X^3.$$ -/
theorem hermiteBasisPoly_example_02 {F : Type*} [Field F] [CharZero F] {α₁ α₂ : F}
    (hα : α₁ ≠ α₂) :
    hermiteBasisPoly (![α₁, α₂] : Fin 2 → F) ![3, 1] 0 2 =
      C (-α₁ ^ 2 * α₂ / (α₁ - α₂)) +
        C ((α₁ ^ 2 + 2 * α₁ * α₂) / (α₁ - α₂)) * X -
        C ((2 * α₁ + α₂) / (α₁ - α₂)) * X ^ 2 +
        C (1 / (α₁ - α₂)) * X ^ 3 := by
  have hd : α₁ - α₂ ≠ 0 := sub_ne_zero.mpr hα
  have h32 : 3 - 2 = 1 := rfl
  refine poly_eq_of_mul_C hd ?_
  rw [hermiteBasisPoly_twoNode_first hα 3 Nat.one_pos 2, h32]
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one, Finset.range_one,
    Finset.sum_singleton, zero_add, add_zero, pow_zero, pow_one]
  have hmul : ∀ a : F, C (a / (α₁ - α₂)) * C (α₁ - α₂) = C a := fun a ↦ by
    rw [← Polynomial.C_mul, div_mul_cancel₀ a hd]
  calc
    C (1 / (α₁ - α₂)) * (X - C α₁) ^ 2 * (X - C α₂) * C (α₁ - α₂)
      = (C ((1 : F) / (α₁ - α₂)) * C (α₁ - α₂)) * (X - C α₁) ^ 2 * (X - C α₂) := by ring
    _ = C (1 : F) * (X - C α₁) ^ 2 * (X - C α₂) := by rw [hmul]
    _ = C (-α₁ ^ 2 * α₂) + C (α₁ ^ 2 + 2 * α₁ * α₂) * X -
          C (2 * α₁ + α₂) * X ^ 2 + C (1 : F) * X ^ 3 := by
          norm_num [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
          ring
    _ = (C (-α₁ ^ 2 * α₂ / (α₁ - α₂)) +
          C ((α₁ ^ 2 + 2 * α₁ * α₂) / (α₁ - α₂)) * X -
          C ((2 * α₁ + α₂) / (α₁ - α₂)) * X ^ 2 +
          C (1 / (α₁ - α₂)) * X ^ 3) * C (α₁ - α₂) := by
          rw [← hmul (-α₁ ^ 2 * α₂), ← hmul (α₁ ^ 2 + 2 * α₁ * α₂),
            ← hmul (2 * α₁ + α₂), ← hmul 1]
          ring

/-- Explicit canonical-basis expansion of $L_{1, 0}(X)[P]$ for $P(X) = (X - \alpha_1)^3
(X - \alpha_2)$ with $\alpha_1 \ne \alpha_2$:
$$L_{1, 0}(X)[P] = \frac{-\alpha_1^3}{(\alpha_2 - \alpha_1)^3}
  + \frac{3\alpha_1^2}{(\alpha_2 - \alpha_1)^3} X
  - \frac{3\alpha_1}{(\alpha_2 - \alpha_1)^3} X^2
  + \frac{1}{(\alpha_2 - \alpha_1)^3} X^3.$$ -/
theorem hermiteBasisPoly_example_10 {F : Type*} [Field F] [CharZero F] {α₁ α₂ : F}
    (hα : α₁ ≠ α₂) :
    hermiteBasisPoly (![α₁, α₂] : Fin 2 → F) ![3, 1] 1 0 =
      C (-α₁ ^ 3 / (α₂ - α₁) ^ 3) +
        C (3 * α₁ ^ 2 / (α₂ - α₁) ^ 3) * X -
        C (3 * α₁ / (α₂ - α₁) ^ 3) * X ^ 2 +
        C (1 / (α₂ - α₁) ^ 3) * X ^ 3 := by
  have hd : α₂ - α₁ ≠ 0 := sub_ne_zero.mpr hα.symm
  refine poly_eq_of_mul_C (pow_ne_zero 3 hd) ?_
  rw [hermiteBasisPoly_twoNode_second hα (by decide : 0 < 3) 1 0]
  simp only [Nat.sub_zero, Finset.range_one, Finset.sum_singleton, add_zero, Nat.choose_self,
    Nat.cast_one, mul_one, pow_zero]
  have hmul : ∀ a : F, C (a / (α₂ - α₁) ^ 3) * C ((α₂ - α₁) ^ 3) = C a := fun a ↦ by
    rw [← Polynomial.C_mul, div_mul_cancel₀ a (pow_ne_zero 3 hd)]
  calc
    C (1 / (α₂ - α₁) ^ 3) * (X - C α₁) ^ 3 * C ((α₂ - α₁) ^ 3)
      = (C ((1 : F) / (α₂ - α₁) ^ 3) * C ((α₂ - α₁) ^ 3)) * (X - C α₁) ^ 3 := by ring
    _ = C (1 : F) * (X - C α₁) ^ 3 := by rw [hmul]
    _ = C (-α₁ ^ 3) + C (3 * α₁ ^ 2) * X - C (3 * α₁) * X ^ 2 + C (1 : F) * X ^ 3 := by
          norm_num [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
          ring
    _ = (C (-α₁ ^ 3 / (α₂ - α₁) ^ 3) +
          C (3 * α₁ ^ 2 / (α₂ - α₁) ^ 3) * X -
          C (3 * α₁ / (α₂ - α₁) ^ 3) * X ^ 2 +
          C (1 / (α₂ - α₁) ^ 3) * X ^ 3) * C ((α₂ - α₁) ^ 3) := by
          rw [← hmul (-α₁ ^ 3), ← hmul (3 * α₁ ^ 2), ← hmul (3 * α₁), ← hmul 1]
          ring

/-- The explicit $4 \times 4$ inverse matrix of `exampleConfluentMatrix α₁ α₂`:
$$K^{-1} = \begin{pmatrix}
  \frac{-3\alpha_1^2 \alpha_2 + 3\alpha_1 \alpha_2^2 - \alpha_2^3}{(\alpha_1 - \alpha_2)^3}
    & \frac{3\alpha_1^2}{(\alpha_1 - \alpha_2)^3}
    & \frac{-3\alpha_1}{(\alpha_1 - \alpha_2)^3}
    & \frac{1}{(\alpha_1 - \alpha_2)^3} \\
  \frac{2\alpha_1^2 \alpha_2 - \alpha_1 \alpha_2^2}{(\alpha_1 - \alpha_2)^2}
    & \frac{\alpha_2^2 - 2\alpha_1^2 - 2\alpha_1 \alpha_2}{(\alpha_1 - \alpha_2)^2}
    & \frac{3\alpha_1}{(\alpha_1 - \alpha_2)^2}
    & \frac{-1}{(\alpha_1 - \alpha_2)^2} \\
  \frac{-\alpha_1^2 \alpha_2}{\alpha_1 - \alpha_2}
    & \frac{\alpha_1^2 + 2\alpha_1 \alpha_2}{\alpha_1 - \alpha_2}
    & \frac{-2\alpha_1 - \alpha_2}{\alpha_1 - \alpha_2}
    & \frac{1}{\alpha_1 - \alpha_2} \\
  \frac{-\alpha_1^3}{(\alpha_2 - \alpha_1)^3}
    & \frac{3\alpha_1^2}{(\alpha_2 - \alpha_1)^3}
    & \frac{-3\alpha_1}{(\alpha_2 - \alpha_1)^3}
    & \frac{1}{(\alpha_2 - \alpha_1)^3}
\end{pmatrix}.$$ -/
def exampleConfluentInvMatrix {F : Type*} [Field F] (α₁ α₂ : F) : Matrix (Fin 4) (Fin 4) F :=
  Matrix.of
    ![![(-3 * α₁ ^ 2 * α₂ + 3 * α₁ * α₂ ^ 2 - α₂ ^ 3) / (α₁ - α₂) ^ 3,
        3 * α₁ ^ 2 / (α₁ - α₂) ^ 3,
        -3 * α₁ / (α₁ - α₂) ^ 3,
        1 / (α₁ - α₂) ^ 3],
      ![(2 * α₁ ^ 2 * α₂ - α₁ * α₂ ^ 2) / (α₁ - α₂) ^ 2,
        (α₂ ^ 2 - 2 * α₁ ^ 2 - 2 * α₁ * α₂) / (α₁ - α₂) ^ 2,
        3 * α₁ / (α₁ - α₂) ^ 2,
        -1 / (α₁ - α₂) ^ 2],
      ![-α₁ ^ 2 * α₂ / (α₁ - α₂),
        (α₁ ^ 2 + 2 * α₁ * α₂) / (α₁ - α₂),
        (-2 * α₁ - α₂) / (α₁ - α₂),
        1 / (α₁ - α₂)],
      ![-α₁ ^ 3 / (α₂ - α₁) ^ 3,
        3 * α₁ ^ 2 / (α₂ - α₁) ^ 3,
        -3 * α₁ / (α₂ - α₁) ^ 3,
        1 / (α₂ - α₁) ^ 3]]

/-- Definitional unfolding of `exampleConfluentInvMatrix`. -/
theorem exampleConfluentInvMatrix_def {F : Type*} [Field F] (α₁ α₂ : F) :
    exampleConfluentInvMatrix α₁ α₂ = Matrix.of
      ![![(-3 * α₁ ^ 2 * α₂ + 3 * α₁ * α₂ ^ 2 - α₂ ^ 3) / (α₁ - α₂) ^ 3,
          3 * α₁ ^ 2 / (α₁ - α₂) ^ 3,
          -3 * α₁ / (α₁ - α₂) ^ 3,
          1 / (α₁ - α₂) ^ 3],
        ![(2 * α₁ ^ 2 * α₂ - α₁ * α₂ ^ 2) / (α₁ - α₂) ^ 2,
          (α₂ ^ 2 - 2 * α₁ ^ 2 - 2 * α₁ * α₂) / (α₁ - α₂) ^ 2,
          3 * α₁ / (α₁ - α₂) ^ 2,
          -1 / (α₁ - α₂) ^ 2],
        ![-α₁ ^ 2 * α₂ / (α₁ - α₂),
          (α₁ ^ 2 + 2 * α₁ * α₂) / (α₁ - α₂),
          (-2 * α₁ - α₂) / (α₁ - α₂),
          1 / (α₁ - α₂)],
        ![-α₁ ^ 3 / (α₂ - α₁) ^ 3,
          3 * α₁ ^ 2 / (α₂ - α₁) ^ 3,
          -3 * α₁ / (α₂ - α₁) ^ 3,
          1 / (α₂ - α₁) ^ 3]] := by rfl

private theorem coeff_cubic_add {F : Type*} [CommRing F] (c₀ c₁ c₂ c₃ : F) (j : Fin 4) :
    (C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3 : F[X]).coeff j.val =
      ![c₀, c₁, c₂, c₃] j := by
  fin_cases j <;> simp

private theorem coeff_cubic_sub {F : Type*} [CommRing F] (c₀ c₁ c₂ c₃ : F) (j : Fin 4) :
    (C c₀ + C c₁ * X - C c₂ * X ^ 2 + C c₃ * X ^ 3 : F[X]).coeff j.val =
      ![c₀, c₁, -c₂, c₃] j := by
  fin_cases j <;> simp

/-- For multiplicities $(3, 1)$ and $\alpha_1 \ne \alpha_2$, `twoNodeConfluentVandermondeInv`
specializes entry-for-entry to `exampleConfluentInvMatrix`. -/
theorem twoNodeConfluentVandermondeInv_example_eq {F : Type*} [Field F] [CharZero F] {α₁ α₂ : F}
    (hα : α₁ ≠ α₂) :
    twoNodeConfluentVandermondeInv α₁ α₂ 3 1 = exampleConfluentInvMatrix α₁ α₂ := by
  rw [← confluentVandermondeInv_twoNode_reindex_eq hα (by decide : 0 < 3) Nat.one_pos]
  ext r j
  have hrow : ∀ q : Fin 4,
      Matrix.reindex (finCongr (twoNode_sum_eq 3 1)) (finCongr (twoNode_sum_eq 3 1))
        (confluentVandermondeInv (![α₁, α₂] : Fin 2 → F) ![3, 1]) q j =
        if q = 0 then (hermiteBasisPoly (![α₁, α₂] : Fin 2 → F) ![3, 1] 0 0).coeff j.val
        else if q = 1 then (hermiteBasisPoly (![α₁, α₂] : Fin 2 → F) ![3, 1] 0 1).coeff j.val
        else if q = 2 then (hermiteBasisPoly (![α₁, α₂] : Fin 2 → F) ![3, 1] 0 2).coeff j.val
        else (hermiteBasisPoly (![α₁, α₂] : Fin 2 → F) ![3, 1] 1 0).coeff j.val := by
    intro q
    have hcast : ∀ i : Fin 3,
        Matrix.reindex (finCongr (twoNode_sum_eq 3 1)) (finCongr (twoNode_sum_eq 3 1))
          (confluentVandermondeInv (![α₁, α₂] : Fin 2 → F) ![3, 1]) (Fin.castAdd 1 i) j =
          (hermiteBasisPoly (![α₁, α₂] : Fin 2 → F) ![3, 1] 0 i.val).coeff j.val := fun i ↦ by
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm_castAdd_twoNode]
      refine (confluentVandermondeInv_apply_finSigmaFinEquiv (![α₁, α₂] : Fin 2 → F) ![3, 1] 0
        (Fin.cast (rfl : 3 = (![3, 1] : Fin 2 → ℕ) 0) i)
        ((finCongr (twoNode_sum_eq 3 1)).symm j)).trans ?_
      exact confluentInvBlock_apply_eq_coeff (![α₁, α₂] : Fin 2 → F) ![3, 1] 0
        (Fin.cast (rfl : 3 = (![3, 1] : Fin 2 → ℕ) 0) i)
        ((finCongr (twoNode_sum_eq 3 1)).symm j)
    have hnat : ∀ i : Fin 1,
        Matrix.reindex (finCongr (twoNode_sum_eq 3 1)) (finCongr (twoNode_sum_eq 3 1))
          (confluentVandermondeInv (![α₁, α₂] : Fin 2 → F) ![3, 1]) (Fin.natAdd 3 i) j =
          (hermiteBasisPoly (![α₁, α₂] : Fin 2 → F) ![3, 1] 1 i.val).coeff j.val := fun i ↦ by
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm_natAdd_twoNode]
      refine (confluentVandermondeInv_apply_finSigmaFinEquiv (![α₁, α₂] : Fin 2 → F) ![3, 1] 1
        (Fin.cast (rfl : 1 = (![3, 1] : Fin 2 → ℕ) 1) i)
        ((finCongr (twoNode_sum_eq 3 1)).symm j)).trans ?_
      exact confluentInvBlock_apply_eq_coeff (![α₁, α₂] : Fin 2 → F) ![3, 1] 1
        (Fin.cast (rfl : 1 = (![3, 1] : Fin 2 → ℕ) 1) i)
        ((finCongr (twoNode_sum_eq 3 1)).symm j)
    fin_cases q
    · simpa using hcast 0
    · simpa using hcast 1
    · simpa using hcast 2
    · simpa using hnat 0
  rw [hrow r, hermiteBasisPoly_example_00 hα, hermiteBasisPoly_example_01 hα,
    hermiteBasisPoly_example_02 hα, hermiteBasisPoly_example_10 hα,
    coeff_cubic_add, coeff_cubic_add, coeff_cubic_sub, coeff_cubic_sub,
    exampleConfluentInvMatrix_def]
  fin_cases r <;> fin_cases j <;> simp <;> ring

/-- Right-inverse identity $K \, K^{-1} = I_4$ for `exampleConfluentMatrix` and
`exampleConfluentInvMatrix` over a field of characteristic zero with $\alpha_1 \ne \alpha_2$. -/
theorem exampleConfluentMatrix_mul_inv {F : Type*} [Field F] [CharZero F] {α₁ α₂ : F}
    (hα : α₁ ≠ α₂) :
    exampleConfluentMatrix α₁ α₂ * exampleConfluentInvMatrix α₁ α₂ = 1 := by
  rw [exampleConfluentMatrix_eq_twoNodeConfluentVandermonde,
    ← twoNodeConfluentVandermondeInv_example_eq hα]
  exact twoNodeConfluentVandermonde_mul_inv hα (by decide) Nat.one_pos

/-- Left-inverse identity $K^{-1} \, K = I_4$ for `exampleConfluentInvMatrix` and
`exampleConfluentMatrix` over a field of characteristic zero with $\alpha_1 \ne \alpha_2$. -/
theorem exampleConfluentInvMatrix_mul {F : Type*} [Field F] [CharZero F] {α₁ α₂ : F}
    (hα : α₁ ≠ α₂) :
    exampleConfluentInvMatrix α₁ α₂ * exampleConfluentMatrix α₁ α₂ = 1 := by
  rw [exampleConfluentMatrix_eq_twoNodeConfluentVandermonde,
    ← twoNodeConfluentVandermondeInv_example_eq hα]
  exact twoNodeConfluentVandermondeInv_mul hα (by decide) Nat.one_pos

/-- Explicit matrix inversion formula $(K)^{-1} = K^{-1}$ for `exampleConfluentMatrix` over a
field of characteristic zero with $\alpha_1 \ne \alpha_2$. -/
theorem exampleConfluentMatrix_inv {F : Type*} [Field F] [CharZero F] {α₁ α₂ : F}
    (hα : α₁ ≠ α₂) :
    (exampleConfluentMatrix α₁ α₂)⁻¹ = exampleConfluentInvMatrix α₁ α₂ := by
  rw [exampleConfluentMatrix_eq_twoNodeConfluentVandermonde,
    twoNodeConfluentVandermonde_inv hα (by decide) Nat.one_pos,
    twoNodeConfluentVandermondeInv_example_eq hα]

end ExampleConfluent31

/-! ### 4. Explicit $4 \times 4$ $\mathbf{r}_2$-confluent Vandermonde example -/

section ExampleRConfluent31

/-- Shift-exponent family $\mathbf{r}_2 = ((r_{11}, r_{12}, r_{13}), (r_{21}))$ for multiplicities
$(3, 1)$. -/
def exampleRShift (r₁₁ r₁₂ r₁₃ r₂₁ : ℕ) : (k : Fin 2) → Fin ((![3, 1] : Fin 2 → ℕ) k) → ℕ
  | ⟨0, _⟩ => ![r₁₁, r₁₂, r₁₃]
  | ⟨1, _⟩ => ![r₂₁]

/-- Definitional unfolding of `exampleRShift`. -/
theorem exampleRShift_def (r₁₁ r₁₂ r₁₃ r₂₁ : ℕ) (k : Fin 2) :
    exampleRShift r₁₁ r₁₂ r₁₃ r₂₁ k =
      match k with
      | ⟨0, _⟩ => ![r₁₁, r₁₂, r₁₃]
      | ⟨1, _⟩ => ![r₂₁] := by
  fin_cases k <;> rfl

@[simp, grind =]
theorem exampleRShift_zero (r₁₁ r₁₂ r₁₃ r₂₁ : ℕ) :
    exampleRShift r₁₁ r₁₂ r₁₃ r₂₁ 0 = ![r₁₁, r₁₂, r₁₃] := by rfl

@[simp, grind =]
theorem exampleRShift_one (r₁₁ r₁₂ r₁₃ r₂₁ : ℕ) :
    exampleRShift r₁₁ r₁₂ r₁₃ r₂₁ 1 = ![r₂₁] := by rfl

/-- The $4 \times 4$ $\mathbf{r}_2$-confluent Vandermonde matrix with multiplicities $(3, 1)$ and
shift parameters $(r_{11}, r_{12}, r_{13}, r_{21})$:
$$K = \begin{pmatrix}
  \alpha_1^{r_{11}} & 0 & 0 & \alpha_2^{r_{21}} \\
  \alpha_1^{r_{11} + 1} & \alpha_1^{r_{12}} & 0 & \alpha_2^{r_{21} + 1} \\
  \alpha_1^{r_{11} + 2} & 2\alpha_1^{r_{12} + 1} & \alpha_1^{r_{13}} & \alpha_2^{r_{21} + 2} \\
  \alpha_1^{r_{11} + 3} & 3\alpha_1^{r_{12} + 2} & 3\alpha_1^{r_{13} + 1} & \alpha_2^{r_{21} + 3}
\end{pmatrix}.$$ -/
def exampleRConfluentMatrix {F : Type*} [CommRing F] (α₁ α₂ : F) (r₁₁ r₁₂ r₁₃ r₂₁ : ℕ) :
    Matrix (Fin 4) (Fin 4) F :=
  Matrix.of
    ![![α₁ ^ r₁₁, 0, 0, α₂ ^ r₂₁],
      ![α₁ ^ (r₁₁ + 1), α₁ ^ r₁₂, 0, α₂ ^ (r₂₁ + 1)],
      ![α₁ ^ (r₁₁ + 2), 2 * α₁ ^ (r₁₂ + 1), α₁ ^ r₁₃, α₂ ^ (r₂₁ + 2)],
      ![α₁ ^ (r₁₁ + 3), 3 * α₁ ^ (r₁₂ + 2), 3 * α₁ ^ (r₁₃ + 1), α₂ ^ (r₂₁ + 3)]]

/-- Definitional unfolding of `exampleRConfluentMatrix`. -/
theorem exampleRConfluentMatrix_def {F : Type*} [CommRing F] (α₁ α₂ : F)
    (r₁₁ r₁₂ r₁₃ r₂₁ : ℕ) :
    exampleRConfluentMatrix α₁ α₂ r₁₁ r₁₂ r₁₃ r₂₁ = Matrix.of
      ![![α₁ ^ r₁₁, 0, 0, α₂ ^ r₂₁],
        ![α₁ ^ (r₁₁ + 1), α₁ ^ r₁₂, 0, α₂ ^ (r₂₁ + 1)],
        ![α₁ ^ (r₁₁ + 2), 2 * α₁ ^ (r₁₂ + 1), α₁ ^ r₁₃, α₂ ^ (r₂₁ + 2)],
        ![α₁ ^ (r₁₁ + 3), 3 * α₁ ^ (r₁₂ + 2), 3 * α₁ ^ (r₁₃ + 1), α₂ ^ (r₂₁ + 3)]] := by rfl

/-- `exampleRConfluentMatrix` equals the `Fin 4`-reindexed `rConfluentVandermonde` for nodes
$(\alpha_1, \alpha_2)$, multiplicities $(3, 1)$, and shift `exampleRShift r₁₁ r₁₂ r₁₃ r₂₁`. -/
theorem exampleRConfluentMatrix_eq_rConfluentVandermonde {F : Type*} [CommRing F] (α₁ α₂ : F)
    (r₁₁ r₁₂ r₁₃ r₂₁ : ℕ) :
    exampleRConfluentMatrix α₁ α₂ r₁₁ r₁₂ r₁₃ r₂₁ =
      Matrix.reindex (finCongr (by simp : ∑ k : Fin 2, (![3, 1] : Fin 2 → ℕ) k = 4))
        (finCongr (by simp : ∑ k : Fin 2, (![3, 1] : Fin 2 → ℕ) k = 4))
        (rConfluentVandermonde (![α₁, α₂] : Fin 2 → F) ![3, 1]
          (exampleRShift r₁₁ r₁₂ r₁₃ r₂₁)) := by
  ext i j
  have hcast : ∀ c : Fin 3,
      Matrix.reindex (finCongr (twoNode_sum_eq 3 1)) (finCongr (twoNode_sum_eq 3 1))
        (rConfluentVandermonde (![α₁, α₂] : Fin 2 → F) ![3, 1]
          (exampleRShift r₁₁ r₁₂ r₁₃ r₂₁)) i (Fin.castAdd 1 c) =
        rConfluentNodeBlock 4 3 α₁ ![r₁₁, r₁₂, r₁₃] i c := fun c ↦ by
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm_castAdd_twoNode]
    refine (rConfluentVandermonde_apply_finSigmaFinEquiv (![α₁, α₂] : Fin 2 → F) ![3, 1]
      (exampleRShift r₁₁ r₁₂ r₁₃ r₂₁) ((finCongr (twoNode_sum_eq 3 1)).symm i) 0
      (Fin.cast (rfl : 3 = (![3, 1] : Fin 2 → ℕ) 0) c)).trans ?_
    rw [rConfluentNodeBlock_apply, rConfluentNodeBlock_apply]
    rfl
  have hnat : ∀ c : Fin 1,
      Matrix.reindex (finCongr (twoNode_sum_eq 3 1)) (finCongr (twoNode_sum_eq 3 1))
        (rConfluentVandermonde (![α₁, α₂] : Fin 2 → F) ![3, 1]
          (exampleRShift r₁₁ r₁₂ r₁₃ r₂₁)) i (Fin.natAdd 3 c) =
        rConfluentNodeBlock 4 1 α₂ ![r₂₁] i c := fun c ↦ by
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm_natAdd_twoNode]
    refine (rConfluentVandermonde_apply_finSigmaFinEquiv (![α₁, α₂] : Fin 2 → F) ![3, 1]
      (exampleRShift r₁₁ r₁₂ r₁₃ r₂₁) ((finCongr (twoNode_sum_eq 3 1)).symm i) 1
      (Fin.cast (rfl : 1 = (![3, 1] : Fin 2 → ℕ) 1) c)).trans ?_
    rw [rConfluentNodeBlock_apply, rConfluentNodeBlock_apply]
    rfl
  have hcol : ∀ c : Fin 4,
      Matrix.reindex (finCongr (twoNode_sum_eq 3 1)) (finCongr (twoNode_sum_eq 3 1))
        (rConfluentVandermonde (![α₁, α₂] : Fin 2 → F) ![3, 1]
          (exampleRShift r₁₁ r₁₂ r₁₃ r₂₁)) i c =
        if c = 0 then rConfluentNodeBlock 4 3 α₁ ![r₁₁, r₁₂, r₁₃] i 0
        else if c = 1 then rConfluentNodeBlock 4 3 α₁ ![r₁₁, r₁₂, r₁₃] i 1
        else if c = 2 then rConfluentNodeBlock 4 3 α₁ ![r₁₁, r₁₂, r₁₃] i 2
        else rConfluentNodeBlock 4 1 α₂ ![r₂₁] i 0 := by
    intro c
    fin_cases c
    · simpa using hcast 0
    · simpa using hcast 1
    · simpa using hcast 2
    · simpa using hnat 0
  change exampleRConfluentMatrix α₁ α₂ r₁₁ r₁₂ r₁₃ r₂₁ i j =
    Matrix.reindex (finCongr (twoNode_sum_eq 3 1)) (finCongr (twoNode_sum_eq 3 1))
      (rConfluentVandermonde (![α₁, α₂] : Fin 2 → F) ![3, 1]
        (exampleRShift r₁₁ r₁₂ r₁₃ r₂₁)) i j
  rw [hcol j, exampleRConfluentMatrix_def]
  fin_cases i <;> fin_cases j <;> simp [rConfluentNodeBlock_apply, add_tsub_cancel_right]

/-- The explicit $4 \times 4$ inverse matrix of `exampleRConfluentMatrix α₁ α₂ r₁₁ r₁₂ r₁₃ r₂₁`:
$$K^{-1} = \begin{pmatrix}
  \frac{-3\alpha_1^2 \alpha_2 + 3\alpha_1 \alpha_2^2 - \alpha_2^3}
    {\alpha_1^{r_{11}}(\alpha_1 - \alpha_2)^3}
    & \frac{3\alpha_1^2}{\alpha_1^{r_{11}}(\alpha_1 - \alpha_2)^3}
    & \frac{-3\alpha_1}{\alpha_1^{r_{11}}(\alpha_1 - \alpha_2)^3}
    & \frac{1}{\alpha_1^{r_{11}}(\alpha_1 - \alpha_2)^3} \\
  \frac{2\alpha_1^2 \alpha_2 - \alpha_1 \alpha_2^2}{\alpha_1^{r_{12}}(\alpha_1 - \alpha_2)^2}
    & \frac{\alpha_2^2 - 2\alpha_1^2 - 2\alpha_1 \alpha_2}{\alpha_1^{r_{12}}(\alpha_1 - \alpha_2)^2}
    & \frac{3\alpha_1}{\alpha_1^{r_{12}}(\alpha_1 - \alpha_2)^2}
    & \frac{-1}{\alpha_1^{r_{12}}(\alpha_1 - \alpha_2)^2} \\
  \frac{-\alpha_1^2 \alpha_2}{\alpha_1^{r_{13}}(\alpha_1 - \alpha_2)}
    & \frac{\alpha_1^2 + 2\alpha_1 \alpha_2}{\alpha_1^{r_{13}}(\alpha_1 - \alpha_2)}
    & \frac{-2\alpha_1 - \alpha_2}{\alpha_1^{r_{13}}(\alpha_1 - \alpha_2)}
    & \frac{1}{\alpha_1^{r_{13}}(\alpha_1 - \alpha_2)} \\
  \frac{-\alpha_1^3}{\alpha_2^{r_{21}}(\alpha_2 - \alpha_1)^3}
    & \frac{3\alpha_1^2}{\alpha_2^{r_{21}}(\alpha_2 - \alpha_1)^3}
    & \frac{-3\alpha_1}{\alpha_2^{r_{21}}(\alpha_2 - \alpha_1)^3}
    & \frac{1}{\alpha_2^{r_{21}}(\alpha_2 - \alpha_1)^3}
\end{pmatrix}.$$ -/
def exampleRConfluentInvMatrix {F : Type*} [Field F] (α₁ α₂ : F) (r₁₁ r₁₂ r₁₃ r₂₁ : ℕ) :
    Matrix (Fin 4) (Fin 4) F :=
  Matrix.of
    ![![(-3 * α₁ ^ 2 * α₂ + 3 * α₁ * α₂ ^ 2 - α₂ ^ 3) / (α₁ ^ r₁₁ * (α₁ - α₂) ^ 3),
        3 * α₁ ^ 2 / (α₁ ^ r₁₁ * (α₁ - α₂) ^ 3),
        -3 * α₁ / (α₁ ^ r₁₁ * (α₁ - α₂) ^ 3),
        1 / (α₁ ^ r₁₁ * (α₁ - α₂) ^ 3)],
      ![(2 * α₁ ^ 2 * α₂ - α₁ * α₂ ^ 2) / (α₁ ^ r₁₂ * (α₁ - α₂) ^ 2),
        (α₂ ^ 2 - 2 * α₁ ^ 2 - 2 * α₁ * α₂) / (α₁ ^ r₁₂ * (α₁ - α₂) ^ 2),
        3 * α₁ / (α₁ ^ r₁₂ * (α₁ - α₂) ^ 2),
        -1 / (α₁ ^ r₁₂ * (α₁ - α₂) ^ 2)],
      ![-α₁ ^ 2 * α₂ / (α₁ ^ r₁₃ * (α₁ - α₂)),
        (α₁ ^ 2 + 2 * α₁ * α₂) / (α₁ ^ r₁₃ * (α₁ - α₂)),
        (-2 * α₁ - α₂) / (α₁ ^ r₁₃ * (α₁ - α₂)),
        1 / (α₁ ^ r₁₃ * (α₁ - α₂))],
      ![-α₁ ^ 3 / (α₂ ^ r₂₁ * (α₂ - α₁) ^ 3),
        3 * α₁ ^ 2 / (α₂ ^ r₂₁ * (α₂ - α₁) ^ 3),
        -3 * α₁ / (α₂ ^ r₂₁ * (α₂ - α₁) ^ 3),
        1 / (α₂ ^ r₂₁ * (α₂ - α₁) ^ 3)]]

/-- Definitional unfolding of `exampleRConfluentInvMatrix`. -/
theorem exampleRConfluentInvMatrix_def {F : Type*} [Field F] (α₁ α₂ : F)
    (r₁₁ r₁₂ r₁₃ r₂₁ : ℕ) :
    exampleRConfluentInvMatrix α₁ α₂ r₁₁ r₁₂ r₁₃ r₂₁ = Matrix.of
      ![![(-3 * α₁ ^ 2 * α₂ + 3 * α₁ * α₂ ^ 2 - α₂ ^ 3) / (α₁ ^ r₁₁ * (α₁ - α₂) ^ 3),
          3 * α₁ ^ 2 / (α₁ ^ r₁₁ * (α₁ - α₂) ^ 3),
          -3 * α₁ / (α₁ ^ r₁₁ * (α₁ - α₂) ^ 3),
          1 / (α₁ ^ r₁₁ * (α₁ - α₂) ^ 3)],
        ![(2 * α₁ ^ 2 * α₂ - α₁ * α₂ ^ 2) / (α₁ ^ r₁₂ * (α₁ - α₂) ^ 2),
          (α₂ ^ 2 - 2 * α₁ ^ 2 - 2 * α₁ * α₂) / (α₁ ^ r₁₂ * (α₁ - α₂) ^ 2),
          3 * α₁ / (α₁ ^ r₁₂ * (α₁ - α₂) ^ 2),
          -1 / (α₁ ^ r₁₂ * (α₁ - α₂) ^ 2)],
        ![-α₁ ^ 2 * α₂ / (α₁ ^ r₁₃ * (α₁ - α₂)),
          (α₁ ^ 2 + 2 * α₁ * α₂) / (α₁ ^ r₁₃ * (α₁ - α₂)),
          (-2 * α₁ - α₂) / (α₁ ^ r₁₃ * (α₁ - α₂)),
          1 / (α₁ ^ r₁₃ * (α₁ - α₂))],
        ![-α₁ ^ 3 / (α₂ ^ r₂₁ * (α₂ - α₁) ^ 3),
          3 * α₁ ^ 2 / (α₂ ^ r₂₁ * (α₂ - α₁) ^ 3),
          -3 * α₁ / (α₂ ^ r₂₁ * (α₂ - α₁) ^ 3),
          1 / (α₂ ^ r₂₁ * (α₂ - α₁) ^ 3)]] := by rfl

/-- Reindexing `rConfluentVandermondeInv` for multiplicities $(3, 1)$ and shift
`exampleRShift r₁₁ r₁₂ r₁₃ r₂₁` yields `exampleRConfluentInvMatrix`. -/
theorem rConfluentVandermondeInv_example_reindex_eq {F : Type*} [Field F] [CharZero F]
    {α₁ α₂ : F} (hα : α₁ ≠ α₂) (r₁₁ r₁₂ r₁₃ r₂₁ : ℕ) :
    Matrix.reindex (finCongr (by simp : ∑ k : Fin 2, (![3, 1] : Fin 2 → ℕ) k = 4))
      (finCongr (by simp : ∑ k : Fin 2, (![3, 1] : Fin 2 → ℕ) k = 4))
      (rConfluentVandermondeInv (![α₁, α₂] : Fin 2 → F) ![3, 1]
        (exampleRShift r₁₁ r₁₂ r₁₃ r₂₁)) =
      exampleRConfluentInvMatrix α₁ α₂ r₁₁ r₁₂ r₁₃ r₂₁ := by
  have hex := confluentVandermondeInv_twoNode_reindex_eq hα (by decide : 0 < 3) Nat.one_pos
  rw [twoNodeConfluentVandermondeInv_example_eq hα] at hex
  ext q j
  have hbase :
      confluentVandermondeInv (![α₁, α₂] : Fin 2 → F) ![3, 1]
        ((finCongr (twoNode_sum_eq 3 1)).symm q)
        ((finCongr (twoNode_sum_eq 3 1)).symm j) =
      exampleConfluentInvMatrix α₁ α₂ q j := by
    rw [← hex, Matrix.reindex_apply, Matrix.submatrix_apply]
  change rConfluentVandermondeInv (![α₁, α₂] : Fin 2 → F) ![3, 1]
      (exampleRShift r₁₁ r₁₂ r₁₃ r₂₁)
      ((finCongr (twoNode_sum_eq 3 1)).symm q)
      ((finCongr (twoNode_sum_eq 3 1)).symm j) =
    exampleRConfluentInvMatrix α₁ α₂ r₁₁ r₁₂ r₁₃ r₂₁ q j
  rw [rConfluentVandermondeInv_def, Matrix.diagonal_mul, hbase]
  have hdiag :
      ((![α₁, α₂] : Fin 2 → F)
          (finSigmaFinEquiv.symm ((finCongr (twoNode_sum_eq 3 1)).symm q)).1 ^
        exampleRShift r₁₁ r₁₂ r₁₃ r₂₁
          (finSigmaFinEquiv.symm ((finCongr (twoNode_sum_eq 3 1)).symm q)).1
          (finSigmaFinEquiv.symm ((finCongr (twoNode_sum_eq 3 1)).symm q)).2)⁻¹ =
      if q = 0 then (α₁ ^ r₁₁)⁻¹
      else if q = 1 then (α₁ ^ r₁₂)⁻¹
      else if q = 2 then (α₁ ^ r₁₃)⁻¹
      else (α₂ ^ r₂₁)⁻¹ := by
    have hc : ∀ c : Fin 3,
        finSigmaFinEquiv.symm ((finCongr (twoNode_sum_eq 3 1)).symm (Fin.castAdd 1 c)) =
          ⟨0, Fin.cast (rfl : 3 = (![3, 1] : Fin 2 → ℕ) 0) c⟩ := fun c ↦ by
      rw [finCongr_symm_castAdd_twoNode, Equiv.symm_apply_apply]
    have hn : ∀ c : Fin 1,
        finSigmaFinEquiv.symm ((finCongr (twoNode_sum_eq 3 1)).symm (Fin.natAdd 3 c)) =
          ⟨1, Fin.cast (rfl : 1 = (![3, 1] : Fin 2 → ℕ) 1) c⟩ := fun c ↦ by
      rw [finCongr_symm_natAdd_twoNode, Equiv.symm_apply_apply]
    fin_cases q
    · simpa using congrArg (fun p : (k : Fin 2) × Fin ((![3, 1] : Fin 2 → ℕ) k) ↦
        ((![α₁, α₂] : Fin 2 → F) p.1 ^ exampleRShift r₁₁ r₁₂ r₁₃ r₂₁ p.1 p.2)⁻¹) (hc 0)
    · simpa using congrArg (fun p : (k : Fin 2) × Fin ((![3, 1] : Fin 2 → ℕ) k) ↦
        ((![α₁, α₂] : Fin 2 → F) p.1 ^ exampleRShift r₁₁ r₁₂ r₁₃ r₂₁ p.1 p.2)⁻¹) (hc 1)
    · simpa using congrArg (fun p : (k : Fin 2) × Fin ((![3, 1] : Fin 2 → ℕ) k) ↦
        ((![α₁, α₂] : Fin 2 → F) p.1 ^ exampleRShift r₁₁ r₁₂ r₁₃ r₂₁ p.1 p.2)⁻¹) (hc 2)
    · simpa using congrArg (fun p : (k : Fin 2) × Fin ((![3, 1] : Fin 2 → ℕ) k) ↦
        ((![α₁, α₂] : Fin 2 → F) p.1 ^ exampleRShift r₁₁ r₁₂ r₁₃ r₂₁ p.1 p.2)⁻¹) (hn 0)
  have hinv_div : ∀ c num den : F, c⁻¹ * (num / den) = num / (c * den) := fun c num den ↦ by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  rw [hdiag, exampleConfluentInvMatrix_def, exampleRConfluentInvMatrix_def]
  fin_cases q <;> fin_cases j <;> simp [hinv_div] <;> ring

/-- Right-inverse identity $K \, K^{-1} = I_4$ for `exampleRConfluentMatrix` and
`exampleRConfluentInvMatrix` over a field of characteristic zero with nonzero distinct nodes
$\alpha_1, \alpha_2$. -/
theorem exampleRConfluentMatrix_mul_inv {F : Type*} [Field F] [CharZero F] {α₁ α₂ : F}
    (hα : α₁ ≠ α₂) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (r₁₁ r₁₂ r₁₃ r₂₁ : ℕ) :
    exampleRConfluentMatrix α₁ α₂ r₁₁ r₁₂ r₁₃ r₂₁ *
      exampleRConfluentInvMatrix α₁ α₂ r₁₁ r₁₂ r₁₃ r₂₁ = 1 := by
  have hα0 : ∀ k : Fin 2, (![α₁, α₂] : Fin 2 → F) k ≠ 0 := fun k ↦ by
    fin_cases k
    · exact hα₁
    · exact hα₂
  rw [exampleRConfluentMatrix_eq_rConfluentVandermonde,
    ← rConfluentVandermondeInv_example_reindex_eq hα,
    matrix_reindex_mul_eq,
    rConfluentVandermonde_mul_inv (twoNode_injective hα) hα0
      (twoNode_pos (by decide) Nat.one_pos) (exampleRShift r₁₁ r₁₂ r₁₃ r₂₁),
    matrix_reindex_one_eq]

/-- Left-inverse identity $K^{-1} \, K = I_4$ for `exampleRConfluentInvMatrix` and
`exampleRConfluentMatrix` over a field of characteristic zero with nonzero distinct nodes
$\alpha_1, \alpha_2$. -/
theorem exampleRConfluentInvMatrix_mul {F : Type*} [Field F] [CharZero F] {α₁ α₂ : F}
    (hα : α₁ ≠ α₂) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (r₁₁ r₁₂ r₁₃ r₂₁ : ℕ) :
    exampleRConfluentInvMatrix α₁ α₂ r₁₁ r₁₂ r₁₃ r₂₁ *
      exampleRConfluentMatrix α₁ α₂ r₁₁ r₁₂ r₁₃ r₂₁ = 1 := by
  have hα0 : ∀ k : Fin 2, (![α₁, α₂] : Fin 2 → F) k ≠ 0 := fun k ↦ by
    fin_cases k
    · exact hα₁
    · exact hα₂
  rw [exampleRConfluentMatrix_eq_rConfluentVandermonde,
    ← rConfluentVandermondeInv_example_reindex_eq hα,
    matrix_reindex_mul_eq,
    rConfluentVandermondeInv_mul (twoNode_injective hα) hα0
      (twoNode_pos (by decide) Nat.one_pos) (exampleRShift r₁₁ r₁₂ r₁₃ r₂₁),
    matrix_reindex_one_eq]

/-- Explicit matrix inversion formula $(K)^{-1} = K^{-1}$ for `exampleRConfluentMatrix` over a
field of characteristic zero with nonzero distinct nodes $\alpha_1, \alpha_2$. -/
theorem exampleRConfluentMatrix_inv {F : Type*} [Field F] [CharZero F] {α₁ α₂ : F}
    (hα : α₁ ≠ α₂) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (r₁₁ r₁₂ r₁₃ r₂₁ : ℕ) :
    (exampleRConfluentMatrix α₁ α₂ r₁₁ r₁₂ r₁₃ r₂₁)⁻¹ =
      exampleRConfluentInvMatrix α₁ α₂ r₁₁ r₁₂ r₁₃ r₂₁ :=
  Matrix.inv_eq_right_inv (exampleRConfluentMatrix_mul_inv hα hα₁ hα₂ r₁₁ r₁₂ r₁₃ r₂₁)

end ExampleRConfluent31

/-! ### 5. Concrete three-node benchmark over $\mathbb{Q}$ -/

section ThreeNodeBenchmark

/-- Shift-exponent family $\mathbf{r}_3 = ((1, 2), (0, 3, 1), (2))$ for the three-node
multiplicities $(2, 3, 1)$. -/
def threeNodeBenchmarkShift : (k : Fin 3) → Fin ((![2, 3, 1] : Fin 3 → ℕ) k) → ℕ
  | ⟨0, _⟩ => ![1, 2]
  | ⟨1, _⟩ => ![0, 3, 1]
  | ⟨2, _⟩ => ![2]

/-- Definitional unfolding of `threeNodeBenchmarkShift`. -/
theorem threeNodeBenchmarkShift_def (k : Fin 3) :
    threeNodeBenchmarkShift k =
      match k with
      | ⟨0, _⟩ => ![1, 2]
      | ⟨1, _⟩ => ![0, 3, 1]
      | ⟨2, _⟩ => ![2] := by
  fin_cases k <;> rfl

@[simp, grind =]
theorem threeNodeBenchmarkShift_zero : threeNodeBenchmarkShift 0 = ![1, 2] := by rfl

@[simp, grind =]
theorem threeNodeBenchmarkShift_one : threeNodeBenchmarkShift 1 = ![0, 3, 1] := by rfl

@[simp, grind =]
theorem threeNodeBenchmarkShift_two : threeNodeBenchmarkShift 2 = ![2] := by rfl

/-- Concrete three-node $6 \times 6$ benchmark over $\mathbb{Q}$ with distinct nonzero nodes
$\alpha = (1, -2, 3)$, multiplicities $m = (2, 3, 1)$ ($\sum_k m_k = 6$), and nontrivial shift
exponents `threeNodeBenchmarkShift`, simultaneously verifying the hypotheses and conclusions of
confluent Vandermonde inversion, companion-matrix Jordan conjugation, and $\mathbf{r}_3$-confluent
Vandermonde inversion. -/
theorem threeNode_confluent_benchmark_rat :
    let α : Fin 3 → ℚ := ![1, -2, 3]
    let m : Fin 3 → ℕ := ![2, 3, 1]
    let r : (k : Fin 3) → Fin (m k) → ℕ := threeNodeBenchmarkShift
    Function.Injective α ∧
      (∀ k : Fin 3, α k ≠ 0) ∧
      (∀ k : Fin 3, 0 < m k) ∧
      IsUnit (confluentVandermonde α m) ∧
      (confluentVandermonde α m)⁻¹ = confluentVandermondeInv α m ∧
      monicCompanion 6 (nodePoly α m) =
        confluentVandermonde α m * confluentJordanForm α m * (confluentVandermonde α m)⁻¹ ∧
      (rConfluentVandermonde α m r)⁻¹ = rConfluentVandermondeInv α m r := by
  intro α m r
  have hα : Function.Injective α := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | norm_num [α] at hab
  have hα0 : ∀ k : Fin 3, α k ≠ 0 := fun k ↦ by
    fin_cases k <;> simp [α]
  have hm : ∀ k : Fin 3, 0 < m k := fun k ↦ by
    fin_cases k <;> decide
  exact ⟨hα, hα0, hm, isUnit_confluentVandermonde hα hm, confluentVandermonde_inv hα hm,
    monicCompanion_nodePoly_eq_conj_confluentJordanForm hα hm,
    rConfluentVandermonde_inv hα hα0 hm r⟩

end ThreeNodeBenchmark

end Papers.arxiv_2010_03862
