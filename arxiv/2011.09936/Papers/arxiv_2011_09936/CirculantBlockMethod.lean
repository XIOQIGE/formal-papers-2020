module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Dahari, Nati Linial, "Hyperpaths", arXiv:2011.09936 (arXiv:2011.09936v1),
https://arxiv.org/abs/2011.09936. Original paper copyright (c) 2020 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.CirculantBlock
public import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Matrices with Circulant Blocks: Block-Swap Similarity, Horner Evaluation, and Complexity

This module formalizes Section 3 (Matrices with Circulant Blocks) and Section 3.1 (Computational
Aspects of MCB) of Amir Dahari and Nathan Linial, *Hyperpaths* (`arXiv:2011.09936v1`), building on
`PaperLib.LinearAlgebra.Matrix.CirculantBlock` and the explicit sub-polynomial divisor bound
`Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow` from
`PaperLib.NumberTheory.SmoothNumbers.DivisorTotient`.

## Main declarations

1. **Stride-swap permutation and Section 3 paper-level MCB structural theorems**:
   - `Papers.arxiv_2011_09936.mcbBlockSwapPerm`,
     `Papers.arxiv_2011_09936.mcbBlockSwapPerm_def`,
     `Papers.arxiv_2011_09936.mcbBlockSwapPerm_apply`,
     `Papers.arxiv_2011_09936.mcbBlockSwapPerm_symm`,
     `Papers.arxiv_2011_09936.mcbBlockSwapPerm_symm_apply`,
     `Papers.arxiv_2011_09936.mcbBlockSwapPerm_val_mul_add`,
     `Papers.arxiv_2011_09936.mcbBlockSwapPerm_val`: the explicit stride-commutation bijection
     `φ : Fin (t * r) ≃ Fin (r * t)` sending `α * r + β ↦ β * t + α` (`j ↦ (j % r) * t + j / r`).
   - `Papers.arxiv_2011_09936.circulant_dft_diagonalization`: order-`r` DFT diagonalization of
     `r × r` circulant matrices (Lemma 3.3).
   - `Papers.arxiv_2011_09936.mcb_similar_blockDiagonal`: flat `Fin (t * r)` similarity of any
     complex `MCB_{r, t}` matrix to the `r`-block diagonal matrix of `t × t` evaluations
     `E(ω_r ^ (-i))`, including the permuted `Fin (r * t)` block-diagonal identity via
     `mcbBlockSwapPerm` (Claim 3.2).
   - `Papers.arxiv_2011_09936.det_circulantBlockPoly_eval`: evaluation of `det(E(P))` at any
     power `ω_r ^ j` equals `det(E(ω_r ^ j))` (Lemma 3.4).
   - `Papers.arxiv_2011_09936.circulantBlock_invertible_subgroup`: nonsingular matrices in
     `MCB_{r, t}(K)` form a subgroup of `GL_{Fin t × Fin r}(K)` (Lemma 3.5).
   - `Papers.arxiv_2011_09936.det_circulantBlock_rat_eq_zero_iff`,
     `Papers.arxiv_2011_09936.isUnit_circulantBlock_rat_iff_forall_divisors_det_ne_zero`:
     rational `MCB_{r, t}(ℚ)` singularity and invertibility reduction to `t × t` cyclotomic
     evaluations over `k ∈ r.divisors` (Theorem 3.1).

2. **Horner polynomial evaluation and exact arithmetic operation count**:
   - `Papers.arxiv_2011_09936.hornerEval`, `Papers.arxiv_2011_09936.hornerEval_def`,
     `Papers.arxiv_2011_09936.hornerEval_zero`, `Papers.arxiv_2011_09936.hornerEval_succ`,
     `Papers.arxiv_2011_09936.hornerEval_eq_aeval_circulantPoly`,
     `Papers.arxiv_2011_09936.hornerEval_eq_eval_circulantPoly`: recursive Horner evaluation
     `a_0 + z * (a_1 + z * (...))` of degree-`< r` representer polynomials, proved equal to
     `Polynomial.aeval z (Matrix.circulantPoly a)`.
   - `Papers.arxiv_2011_09936.hornerEvalWithOps`,
     `Papers.arxiv_2011_09936.hornerEvalWithOps_def`,
     `Papers.arxiv_2011_09936.hornerEvalWithOps_zero`,
     `Papers.arxiv_2011_09936.hornerEvalWithOps_succ`,
     `Papers.arxiv_2011_09936.hornerEvalWithOps_fst`,
     `Papers.arxiv_2011_09936.hornerEvalWithOps_add_count`,
     `Papers.arxiv_2011_09936.hornerEvalWithOps_mul_count`,
     `Papers.arxiv_2011_09936.hornerEvalWithOps_op_count`,
     `Papers.arxiv_2011_09936.hornerEval_matrix_eq_circulantBlockEval`,
     `Papers.arxiv_2011_09936.hornerEvalWithOps_matrix_op_count`: exact operation-counting Horner
     evaluation performing `r` additions and `r` multiplications (`2 * r` total arithmetic
     operations) per entry, and `2 * r * t ^ 2` arithmetic operations across all `t ^ 2` blocks.

3. **Section 3.1 — Algorithmic singularity decision and asymptotic operation complexity**:
   - `Papers.arxiv_2011_09936.mcbDivisorInvertibleCheck`,
     `Papers.arxiv_2011_09936.mcbDivisorInvertibleCheck_def`,
     `Papers.arxiv_2011_09936.mcbDivisorInvertibleCheck_iff`,
     `Papers.arxiv_2011_09936.mcbDivisorInvertibleCheck_iff_isUnit`,
     `Papers.arxiv_2011_09936.not_mcbDivisorInvertibleCheck_iff_det_eq_zero`: exact
     divisor-enumeration decision criterion testing
     `(circulantBlockEval c (primRootComplex k)).det ≠ 0` across `k ∈ r.divisors`.
   - `Papers.arxiv_2011_09936.mcbSingularityCheckCount`,
     `Papers.arxiv_2011_09936.mcbSingularityCheckCount_def`,
     `Papers.arxiv_2011_09936.read_bound_le_mcbSingularityCheckCount`: total arithmetic
     operation count `r * t ^ 2 + r + d(r) * (2 * r * t ^ 2 + detCost t)` of the 3-step MCB
     invertibility decision procedure and its `r * t ^ 2` input-reading lower bound (Note 3.8).
   - `Papers.arxiv_2011_09936.mcbComplexityConst`,
     `Papers.arxiv_2011_09936.mcbComplexityConst_def`,
     `Papers.arxiv_2011_09936.mcbComplexityConst_pos`,
     `Papers.arxiv_2011_09936.corollary_T_op_bound`,
     `Papers.arxiv_2011_09936.corollary_T_op_bound_rpow_add`: explicit closed-form constant
     `C(ε, C_ω) > 0` bounding `mcbSingularityCheckCount r t detCost` by
     `C * (r ^ (1 + ε) * t ^ 2 + r ^ ε * t ^ ω)` (and by
     `C * (r ^ (1 + ε) * t ^ 2 + r ^ ε * t ^ (ω + ε))` when `detCost t ≤ C_ω * t ^ (ω + ε)`) for
     every `ε > 0`, `r ≥ 1`, `t ≥ 1` (Proposition 3.7).
   - `Papers.arxiv_2011_09936.tendsto_mcb_complexity_div_general_atTop_zero`,
     `Papers.arxiv_2011_09936.tendsto_mcb_complexity_rpow_add_div_general_atTop_zero`: asymptotic
     dominance over general `rt × rt` matrix algorithms as `r → ∞` (Note 3.8).

## Source correspondence

Corresponds to `main_extended.tex` (`arXiv:2011.09936v1`,
Section 3 and Section 3.1, lines 249–472):
- Equation (3.7): `mcbBlockSwapPerm`, `mcbBlockSwapPerm_val_mul_add`,
  `mcbBlockSwapPerm_val`.
- Lemma 3.3: `circulant_dft_diagonalization`.
- Claim 3.2: `mcb_similar_blockDiagonal`.
- Lemma 3.4: `det_circulantBlockPoly_eval`.
- Lemma 3.5: `circulantBlock_invertible_subgroup`.
- Theorem 3.1: `det_circulantBlock_rat_eq_zero_iff`,
  `isUnit_circulantBlock_rat_iff_forall_divisors_det_ne_zero`.
- Proposition 3.7, Step 2.1: `hornerEval`, `hornerEval_eq_aeval_circulantPoly`,
  `hornerEvalWithOps`, `hornerEvalWithOps_fst`, `hornerEvalWithOps_op_count`,
  `hornerEval_matrix_eq_circulantBlockEval`, `hornerEvalWithOps_matrix_op_count`.
- Proposition 3.7 (including Steps 2 and 2.2):
  `mcbDivisorInvertibleCheck`, `mcbDivisorInvertibleCheck_iff_isUnit`, `mcbSingularityCheckCount`,
  `mcbComplexityConst`, `corollary_T_op_bound`, `corollary_T_op_bound_rpow_add`.
- Note 3.8: `read_bound_le_mcbSingularityCheckCount`,
  `tendsto_mcb_complexity_div_general_atTop_zero`,
  `tendsto_mcb_complexity_rpow_add_div_general_atTop_zero`.

## Formalization Notes

- **Matrix multiplication exponent $\omega$ in Proposition 3.7**:
  Line 443 defines $\omega$ as the infimum of real exponents such that two $n \times n$ matrices
  can be multiplied in $O(n^{\omega + \epsilon})$ arithmetic operations for every $\epsilon > 0$,
  while Proposition 3.7 (line 446) and its proof (line 467) write $O(t^\omega)$ and state the
  bound $O(r^{1 + \epsilon} t^2 + r^\epsilon t^\omega)$. Both formulations are formalized:
  `corollary_T_op_bound` proves the $O(r^{1 + \epsilon} t^2 + r^\epsilon t^\omega)$ bound
  under `detCost t ≤ C_ω * t ^ ω`, and `corollary_T_op_bound_rpow_add` proves the infimum
  form $O(r^{1 + \epsilon} t^2 + r^\epsilon t^{\omega + \epsilon})$ under
  `detCost t ≤ C_ω * t ^ (ω + ε)`.
- **Minor typo in row/column stride of the block-swap display (lines 348–349)**:
  Lines 348–349 write $i \cdot r + k$ and $i \cdot r + l$ instead of $i \cdot t + k$ and
  $i \cdot t + l$, whereas Equation (3.7) (line 323) defines the bijection
  $\varphi : \alpha r + \beta \mapsto \beta t + \alpha$. `mcbBlockSwapPerm` formalizes
  $\alpha r + \beta \mapsto \beta t + \alpha$ on `Fin (t * r) ≃ Fin (r * t)`.
-/

@[expose] public section

namespace Papers.arxiv_2011_09936

open Matrix
open scoped BigOperators Polynomial Matrix

/-! ### 1. Stride-swap permutation and Section 3 paper-level MCB structural theorems -/

section Section3PaperInterface

/-- The stride-commutation permutation equivalence `φ : Fin (t * r) ≃ Fin (r * t)` sending block
coordinate `α * r + β` (`0 ≤ α < t`, `0 ≤ β < r`) to `β * t + α`. This converts a `t × t` block
matrix of `r × r` blocks into an `r × r` block matrix of `t × t` blocks. -/
def mcbBlockSwapPerm (r t : ℕ) : Fin (t * r) ≃ Fin (r * t) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin t) (Fin r)).trans finProdFinEquiv)

theorem mcbBlockSwapPerm_def (r t : ℕ) :
    mcbBlockSwapPerm r t =
      finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin t) (Fin r)).trans finProdFinEquiv) :=
  rfl

@[simp, grind =]
theorem mcbBlockSwapPerm_symm (r t : ℕ) :
    (mcbBlockSwapPerm r t).symm = mcbBlockSwapPerm t r := by
  ext x
  simp [mcbBlockSwapPerm_def]

@[simp, grind =]
theorem mcbBlockSwapPerm_apply {r t : ℕ} (p : Fin t × Fin r) :
    mcbBlockSwapPerm r t (finProdFinEquiv p) = finProdFinEquiv (p.2, p.1) := by
  simp only [mcbBlockSwapPerm_def, Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.prodComm_apply]
  rfl

@[grind =]
theorem mcbBlockSwapPerm_symm_apply {r t : ℕ} (q : Fin r × Fin t) :
    (mcbBlockSwapPerm r t).symm (finProdFinEquiv q) = finProdFinEquiv (q.2, q.1) := by
  simp only [mcbBlockSwapPerm_symm, mcbBlockSwapPerm_apply]

/-- Explicit index formula on decomposed indices: `mcbBlockSwapPerm r t` maps index
`(α : ℕ) * r + (β : ℕ)` to `(β : ℕ) * t + (α : ℕ)`. -/
theorem mcbBlockSwapPerm_val_mul_add {r t : ℕ} (α : Fin t) (β : Fin r) :
    (mcbBlockSwapPerm r t
        ⟨(α : ℕ) * r + (β : ℕ), by
          have h1 : (α : ℕ) * r + (β : ℕ) < ((α : ℕ) + 1) * r := by
            rw [Nat.add_mul, one_mul]
            exact Nat.add_lt_add_left β.isLt _
          exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right r (Nat.succ_le_of_lt α.isLt))⟩ : ℕ) =
      (β : ℕ) * t + (α : ℕ) := by
  have heq :
      (⟨(α : ℕ) * r + (β : ℕ), by
        have h1 : (α : ℕ) * r + (β : ℕ) < ((α : ℕ) + 1) * r := by
          rw [Nat.add_mul, one_mul]
          exact Nat.add_lt_add_left β.isLt _
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right r (Nat.succ_le_of_lt α.isLt))⟩ :
          Fin (t * r)) =
        finProdFinEquiv (α, β) := by
    apply Fin.ext
    change (α : ℕ) * r + (β : ℕ) = (β : ℕ) + r * (α : ℕ)
    ring
  rw [heq, mcbBlockSwapPerm_apply]
  change (α : ℕ) + t * (β : ℕ) = (β : ℕ) * t + (α : ℕ)
  ring

/-- Closed-form Euclidean division formula for `mcbBlockSwapPerm r t`: every flat index
`j : Fin (t * r)` is mapped to `((j : ℕ) % r) * t + (j : ℕ) / r`. -/
theorem mcbBlockSwapPerm_val {r t : ℕ} (j : Fin (t * r)) :
    (mcbBlockSwapPerm r t j : ℕ) = ((j : ℕ) % r) * t + (j : ℕ) / r := by
  simp only [mcbBlockSwapPerm_def, Equiv.trans_apply, finProdFinEquiv_symm_apply,
    Equiv.prodComm_apply]
  change (j : ℕ) / r + t * ((j : ℕ) % r) = ((j : ℕ) % r) * t + (j : ℕ) / r
  ring

/-- **DFT diagonalization of circulant matrices**: for `0 < r` and first column `c : Fin r → ℂ`,
conjugating `Matrix.circulant c` by the order-`r` DFT matrix `Matrix.dftMatrix r` produces the
diagonal matrix whose `j`-th diagonal entry is
`∑ k : Fin r, c k * ((primRootComplex r) ^ (-(j : ℤ))) ^ (k : ℕ)`. -/
theorem circulant_dft_diagonalization {r : ℕ} (hr : 0 < r) (c : Fin r → ℂ) :
    dftMatrix r * Matrix.circulant c * (dftMatrix r)⁻¹ =
      Matrix.diagonal (fun j : Fin r ↦
        ∑ k : Fin r, c k * ((primRootComplex r) ^ (-(j : ℤ))) ^ (k : ℕ)) := by
  rw [dftMatrix_mul_circulant_mul_inv hr c]
  ext i j
  simp [Matrix.diagonal_apply, Matrix.eval_circulantPoly]

/-- **Flat `Fin (t * r)` block-diagonal similarity of `MCB_{r, t}` matrices**: for `0 < r` and
`c : Fin t → Fin t → Fin r → ℂ`, there exists an invertible matrix
`X : Matrix (Fin (t * r)) (Fin (t * r)) ℂ` conjugating the flattened `MCB_{r, t}` matrix
`(circulantBlock c).reindex finProdFinEquiv finProdFinEquiv` to the `r`-block diagonal matrix of
`t × t` evaluations `circulantBlockEval c ((primRootComplex r) ^ (-(i : ℤ)))`, reindexed to
`Fin (t * r)` via `(mcbBlockSwapPerm r t).trans (finCongr (Nat.mul_comm r t))`. Equivalently, at
block coordinates `(i, α)` and `(j, β)` in `Fin r × Fin t`, the `(i * t + α, j * t + β)` entry of
the `mcbBlockSwapPerm`-reindexed conjugate equals
`if i = j then circulantBlockEval c ((primRootComplex r) ^ (-(i : ℤ))) α β else 0`. -/
theorem mcb_similar_blockDiagonal {r t : ℕ} (hr : 0 < r)
    (c : Fin t → Fin t → Fin r → ℂ) :
    ∃ X : Matrix (Fin (t * r)) (Fin (t * r)) ℂ,
      IsUnit X ∧
      X * (circulantBlock c).reindex finProdFinEquiv finProdFinEquiv * X⁻¹ =
        (Matrix.blockDiagonal
          (fun i : Fin r ↦ circulantBlockEval c ((primRootComplex r) ^ (-(i : ℤ))))).reindex
            (finProdFinEquiv.trans
              ((mcbBlockSwapPerm r t).trans (finCongr (Nat.mul_comm r t))))
            (finProdFinEquiv.trans
              ((mcbBlockSwapPerm r t).trans (finCongr (Nat.mul_comm r t)))) ∧
      (∀ (i j : Fin r) (α β : Fin t),
        ((X * (circulantBlock c).reindex finProdFinEquiv finProdFinEquiv * X⁻¹).reindex
            (finCongr (Nat.mul_comm t r)) (finCongr (Nat.mul_comm t r)))
            (finProdFinEquiv (i, α)) (finProdFinEquiv (j, β)) =
          if i = j then circulantBlockEval c ((primRootComplex r) ^ (-(i : ℤ))) α β else 0) := by
  obtain ⟨X, hX_unit, hX_eq⟩ := exists_isUnit_conj_circulantBlock_reindex_eq_blockDiagonal hr c
  have hequiv :
      finProdFinEquiv.trans ((mcbBlockSwapPerm r t).trans (finCongr (Nat.mul_comm r t))) =
        (Equiv.prodComm (Fin t) (Fin r)).trans
          (finProdFinEquiv.trans (finCongr (Nat.mul_comm r t))) := by
    ext ⟨α, i⟩
    simp [mcbBlockSwapPerm_def]
  refine ⟨X, hX_unit, ?_, ?_⟩
  · rwa [hequiv]
  · intro i j α β
    rw [hX_eq]
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal_apply]

/-- **Evaluation of the quotient-ring determinant at `r`-th roots of unity**: for any commutative
ring `R` with `[Algebra R ℂ]`, generator family `c : Fin t → Fin t → Fin r → R`, and integer
exponent `j : ℤ`, evaluating `(circulantBlockPoly c).det` at `(primRootComplex r) ^ j` yields
`(circulantBlockEval c ((primRootComplex r) ^ j)).det`. -/
theorem det_circulantBlockPoly_eval {R : Type*} [CommRing R] [Algebra R ℂ] {r t : ℕ}
    (c : Fin t → Fin t → Fin r → R) (j : ℤ) :
    let z : ℂ := (primRootComplex r) ^ j
    have hz : z ^ r = 1 := by
      dsimp only [z]
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
        primRootComplex_pow_self, _root_.one_zpow]
    AdjoinRoot.lift (algebraMap R ℂ) z
        (by simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, hz])
        (circulantBlockPoly c).det =
      (circulantBlockEval c z).det := by
  intro z hz
  exact lift_det_circulantBlockPoly_eq_det_eval c hz

/-- **Group structure of nonsingular `MCB_{r, t}` matrices**: over any field `K` and `[NeZero r]`,
the nonsingular matrices with circulant blocks form the subgroup `Matrix.circulantBlockSubgroup`
of `Matrix.GeneralLinearGroup (Fin t × Fin r) K`, closed under multiplication, identity, and
matrix inversion. -/
theorem circulantBlock_invertible_subgroup {K : Type*} [Field K] {r t : ℕ} [NeZero r]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin t × Fin r) K)
    (hg₁ : IsCirculantBlock (g₁ : Matrix (Fin t × Fin r) (Fin t × Fin r) K))
    (hg₂ : IsCirculantBlock (g₂ : Matrix (Fin t × Fin r) (Fin t × Fin r) K)) :
    g₁ * g₂ ∈ circulantBlockSubgroup K r t ∧
      (1 : Matrix.GeneralLinearGroup (Fin t × Fin r) K) ∈ circulantBlockSubgroup K r t ∧
      g₁⁻¹ ∈ circulantBlockSubgroup K r t :=
  ⟨(circulantBlockSubgroup K r t).mul_mem hg₁ hg₂,
   (circulantBlockSubgroup K r t).one_mem,
   (circulantBlockSubgroup K r t).inv_mem hg₁⟩

/-- **Rational `MCB_{r, t}(ℚ)` singularity reduction to small cyclotomic matrices**: for `0 < r`
and `c : Fin t → Fin t → Fin r → ℚ`, `circulantBlock c` is singular if and only if the `t × t`
complex matrix `circulantBlockEval c (primRootComplex k)` is singular for some divisor
`k ∈ r.divisors`. -/
theorem det_circulantBlock_rat_eq_zero_iff {r t : ℕ} (hr : 0 < r)
    (c : Fin t → Fin t → Fin r → ℚ) :
    (circulantBlock c).det = 0 ↔
      ∃ k ∈ r.divisors, (circulantBlockEval c (primRootComplex k)).det = 0 :=
  det_circulantBlock_eq_zero_iff_exists_divisor_det_eval_eq_zero hr c

/-- **Rational `MCB_{r, t}(ℚ)` invertibility reduction to small cyclotomic matrices**: for `0 < r`
and `c : Fin t → Fin t → Fin r → ℚ`, `circulantBlock c` is invertible (`IsUnit`) if and only if
`(circulantBlockEval c (primRootComplex k)).det ≠ 0` for every divisor `k ∈ r.divisors`. -/
theorem isUnit_circulantBlock_rat_iff_forall_divisors_det_ne_zero {r t : ℕ} (hr : 0 < r)
    (c : Fin t → Fin t → Fin r → ℚ) :
    IsUnit (circulantBlock c) ↔
      ∀ k ∈ r.divisors, (circulantBlockEval c (primRootComplex k)).det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ne_eq,
    det_circulantBlock_eq_zero_iff_exists_divisor_det_eval_eq_zero hr c]
  push Not
  rfl

end Section3PaperInterface

/-! ### 2. Horner polynomial evaluation and exact arithmetic operation count -/

section HornerEvaluation

/-- Recursive **Horner's rule** evaluating the degree-`< r` polynomial with coefficient vector
`a : Fin r → R` at `z : S`, mapping `0` to `0` and `(r + 1)`-tuples `a` to
`algebraMap R S (a 0) + z * hornerEval (Fin.tail a) z`. -/
def hornerEval {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] :
    {r : ℕ} → (Fin r → R) → S → S
  | 0, _, _ => 0
  | _ + 1, a, z => algebraMap R S (a 0) + z * hornerEval (Fin.tail a) z

theorem hornerEval_def {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {r : ℕ} (a : Fin r → R) (z : S) :
    hornerEval a z =
      match r, a with
      | 0, _ => 0
      | _ + 1, a => algebraMap R S (a 0) + z * hornerEval (Fin.tail a) z := by
  cases r <;> rfl

@[simp, grind =]
theorem hornerEval_zero {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (a : Fin 0 → R) (z : S) :
    hornerEval a z = 0 :=
  rfl

@[simp, grind =]
theorem hornerEval_succ {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {r : ℕ} (a : Fin (r + 1) → R) (z : S) :
    hornerEval a z = algebraMap R S (a 0) + z * hornerEval (Fin.tail a) z :=
  rfl

/-- **Correctness of Horner's rule**: for every coefficient vector `a : Fin r → R` and evaluation
point `z : S`, `hornerEval a z` equals `Polynomial.aeval z (Matrix.circulantPoly a)`. -/
theorem hornerEval_eq_aeval_circulantPoly {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {r : ℕ} (a : Fin r → R) (z : S) :
    hornerEval a z = Polynomial.aeval z (Matrix.circulantPoly a) := by
  induction r with
  | zero =>
    simp [Matrix.aeval_circulantPoly]
  | succ r ih =>
    rw [hornerEval_succ, ih, Matrix.aeval_circulantPoly, Matrix.aeval_circulantPoly,
      Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.tail_def, Fin.val_succ, pow_succ']
    ring

/-- Same-ring specialization of `hornerEval_eq_aeval_circulantPoly`: `hornerEval a z` equals
`(Matrix.circulantPoly a).eval z`. -/
theorem hornerEval_eq_eval_circulantPoly {R : Type*} [CommSemiring R] {r : ℕ}
    (a : Fin r → R) (z : R) :
    hornerEval a z = (Matrix.circulantPoly a).eval z := by
  simpa using hornerEval_eq_aeval_circulantPoly (R := R) (S := R) a z

/-- Operation-instrumented Horner evaluation returning `(value, (addCount, mulCount))`, recording
one scalar multiplication and one scalar addition at each recursive Horner step. -/
def hornerEvalWithOps {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] :
    {r : ℕ} → (Fin r → R) → S → S × (ℕ × ℕ)
  | 0, _, _ => (0, (0, 0))
  | _ + 1, a, z =>
      let prev := hornerEvalWithOps (Fin.tail a) z
      (algebraMap R S (a 0) + z * prev.1, (prev.2.1 + 1, prev.2.2 + 1))

theorem hornerEvalWithOps_def {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {r : ℕ} (a : Fin r → R) (z : S) :
    hornerEvalWithOps a z =
      match r, a with
      | 0, _ => (0, (0, 0))
      | _ + 1, a =>
          let prev := hornerEvalWithOps (Fin.tail a) z
          (algebraMap R S (a 0) + z * prev.1, (prev.2.1 + 1, prev.2.2 + 1)) := by
  cases r <;> rfl

@[simp, grind =]
theorem hornerEvalWithOps_zero {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (a : Fin 0 → R) (z : S) :
    hornerEvalWithOps a z = (0, (0, 0)) :=
  rfl

@[simp, grind =]
theorem hornerEvalWithOps_succ {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {r : ℕ} (a : Fin (r + 1) → R) (z : S) :
    hornerEvalWithOps a z =
      (algebraMap R S (a 0) + z * (hornerEvalWithOps (Fin.tail a) z).1,
        ((hornerEvalWithOps (Fin.tail a) z).2.1 + 1,
          (hornerEvalWithOps (Fin.tail a) z).2.2 + 1)) :=
  rfl

/-- The value returned by `hornerEvalWithOps` agrees with `hornerEval`. -/
@[simp, grind =]
theorem hornerEvalWithOps_fst {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {r : ℕ} (a : Fin r → R) (z : S) :
    (hornerEvalWithOps a z).1 = hornerEval a z := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp [hornerEvalWithOps_succ, hornerEval_succ, ih]

/-- Evaluating a length-`r` coefficient vector via `hornerEvalWithOps` performs `r` additions. -/
@[simp, grind =]
theorem hornerEvalWithOps_add_count {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {r : ℕ} (a : Fin r → R) (z : S) :
    (hornerEvalWithOps a z).2.1 = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp [hornerEvalWithOps_succ, ih]

/-- Evaluating a length-`r` coefficient vector via `hornerEvalWithOps` performs `r`
multiplications. -/
@[simp, grind =]
theorem hornerEvalWithOps_mul_count {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {r : ℕ} (a : Fin r → R) (z : S) :
    (hornerEvalWithOps a z).2.2 = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp [hornerEvalWithOps_succ, ih]

/-- Total arithmetic operation count (additions plus multiplications) of `hornerEvalWithOps a z`
equals `2 * r`. -/
theorem hornerEvalWithOps_op_count {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {r : ℕ} (a : Fin r → R) (z : S) :
    (hornerEvalWithOps a z).2.1 + (hornerEvalWithOps a z).2.2 = 2 * r := by
  rw [hornerEvalWithOps_add_count, hornerEvalWithOps_mul_count, two_mul]

/-- Entrywise Horner evaluation across all `t × t` blocks produces the exact scalar evaluation
matrix `Matrix.circulantBlockEval c z`. -/
theorem hornerEval_matrix_eq_circulantBlockEval {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {r t : ℕ} (c : Fin t → Fin t → Fin r → R) (z : S) :
    Matrix.of (fun α β : Fin t ↦ hornerEval (c α β) z) = circulantBlockEval c z := by
  ext α β
  simp [hornerEval_eq_aeval_circulantPoly]

/-- Total Horner arithmetic operation count across all `t × t` entries of `circulantBlockEval c z`
equals `2 * r * t ^ 2`. -/
theorem hornerEvalWithOps_matrix_op_count {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {r t : ℕ} (c : Fin t → Fin t → Fin r → R) (z : S) :
    (∑ α : Fin t, ∑ β : Fin t,
      ((hornerEvalWithOps (c α β) z).2.1 + (hornerEvalWithOps (c α β) z).2.2)) =
      2 * r * t ^ 2 := by
  simp only [hornerEvalWithOps_op_count, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  ring

end HornerEvaluation

/-! ### 3. Section 3.1 — Algorithmic singularity decision and asymptotic operation complexity -/

section AlgorithmicComplexity

/-- The Section 3.1 divisor-enumeration invertibility predicate for `MCB_{r, t}(ℚ)`: tests whether
every divisor `k ∈ r.divisors` yields an invertible `t × t` Horner-evaluated scalar matrix
`Matrix.of (fun α β ↦ hornerEval (c α β) (primRootComplex k))`. -/
def mcbDivisorInvertibleCheck {r t : ℕ} (c : Fin t → Fin t → Fin r → ℚ) : Prop :=
  ∀ k ∈ r.divisors,
    (Matrix.of (fun α β : Fin t ↦ hornerEval (c α β) (primRootComplex k))).det ≠ 0

theorem mcbDivisorInvertibleCheck_def {r t : ℕ} (c : Fin t → Fin t → Fin r → ℚ) :
    mcbDivisorInvertibleCheck c ↔
      ∀ k ∈ r.divisors,
        (Matrix.of (fun α β : Fin t ↦ hornerEval (c α β) (primRootComplex k))).det ≠ 0 :=
  Iff.rfl

@[simp, grind =]
theorem mcbDivisorInvertibleCheck_iff {r t : ℕ} (c : Fin t → Fin t → Fin r → ℚ) :
    mcbDivisorInvertibleCheck c ↔
      ∀ k ∈ r.divisors, (circulantBlockEval c (primRootComplex k)).det ≠ 0 := by
  rw [mcbDivisorInvertibleCheck_def]
  refine forall₂_congr fun k _ ↦ ?_
  rw [hornerEval_matrix_eq_circulantBlockEval]

/-- **Correctness of the MCB divisor-enumeration decision procedure**: for `0 < r` and
`c : Fin t → Fin t → Fin r → ℚ`, `mcbDivisorInvertibleCheck c` holds if and only if
`circulantBlock c` is invertible (`IsUnit`). -/
theorem mcbDivisorInvertibleCheck_iff_isUnit {r t : ℕ} (hr : 0 < r)
    (c : Fin t → Fin t → Fin r → ℚ) :
    mcbDivisorInvertibleCheck c ↔ IsUnit (circulantBlock c) := by
  rw [mcbDivisorInvertibleCheck_iff,
    isUnit_circulantBlock_rat_iff_forall_divisors_det_ne_zero hr]

/-- Negated form of `mcbDivisorInvertibleCheck_iff_isUnit`: for `0 < r`,
`¬ mcbDivisorInvertibleCheck c` holds if and only if `(circulantBlock c).det = 0`. -/
theorem not_mcbDivisorInvertibleCheck_iff_det_eq_zero {r t : ℕ} (hr : 0 < r)
    (c : Fin t → Fin t → Fin r → ℚ) :
    ¬ mcbDivisorInvertibleCheck c ↔ (circulantBlock c).det = 0 := by
  rw [mcbDivisorInvertibleCheck_iff_isUnit hr, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    not_not]

/-- Exact arithmetic operation count of the 3-step `MCB_{r, t}(ℚ)` invertibility decision
procedure:
- `r * t ^ 2` operations to read the `t ^ 2` circulant block generators into `E(P)`,
- `r` operations for divisor enumeration up to `r`,
- for each of the `r.divisors.card` divisors `k ∣ r`: `2 * r * t ^ 2` operations to evaluate all
  `t ^ 2` polynomials at `ω_k` via Horner's rule plus `detCost t` operations to decide
  invertibility of the `t × t` matrix `E(ω_k)`. -/
def mcbSingularityCheckCount (r t : ℕ) (detCost : ℕ → ℕ) : ℕ :=
  r * t ^ 2 + r + r.divisors.card * (2 * r * t ^ 2 + detCost t)

theorem mcbSingularityCheckCount_def (r t : ℕ) (detCost : ℕ → ℕ) :
    mcbSingularityCheckCount r t detCost =
      r * t ^ 2 + r + r.divisors.card * (2 * r * t ^ 2 + detCost t) :=
  rfl

/-- Input-reading lower bound: `mcbSingularityCheckCount r t detCost` is at least `r * t ^ 2`, the
number of parameters specifying a matrix in `MCB_{r, t}(ℚ)`. -/
theorem read_bound_le_mcbSingularityCheckCount (r t : ℕ) (detCost : ℕ → ℕ) :
    r * t ^ 2 ≤ mcbSingularityCheckCount r t detCost := by
  rw [mcbSingularityCheckCount_def]
  omega

/-- Explicit closed-form asymptotic constant
`C(ε, C_ω) := 2 + (2 + max C_ω 0) * Nat.divisorRpowBoundConst ε`
for the `MCB_{r, t}(ℚ)` invertibility decision bound. -/
noncomputable def mcbComplexityConst (ε C_ω : ℝ) : ℝ :=
  2 + (2 + max C_ω 0) * Nat.divisorRpowBoundConst ε

theorem mcbComplexityConst_def (ε C_ω : ℝ) :
    mcbComplexityConst ε C_ω = 2 + (2 + max C_ω 0) * Nat.divisorRpowBoundConst ε :=
  rfl

/-- For every `ε > 0` and any `C_ω : ℝ`, `mcbComplexityConst ε C_ω` is strictly positive. -/
theorem mcbComplexityConst_pos {ε : ℝ} (hε : 0 < ε) (C_ω : ℝ) :
    0 < mcbComplexityConst ε C_ω := by
  rw [mcbComplexityConst_def]
  have hdiv : 0 < Nat.divisorRpowBoundConst ε := Nat.divisorRpowBoundConst_pos hε
  have hmax : 0 ≤ max C_ω 0 := le_max_right C_ω 0
  positivity

private lemma mcbSingularityCheckCount_le_aux {ε C_ω : ℝ} (hε : 0 < ε)
    {detCost : ℕ → ℕ} {exp_t : ℝ}
    (hdet : ∀ t : ℕ, 1 ≤ t → (detCost t : ℝ) ≤ C_ω * (t : ℝ) ^ exp_t)
    {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    (mcbSingularityCheckCount r t detCost : ℝ) ≤
      mcbComplexityConst ε C_ω *
        ((r : ℝ) ^ (1 + ε) * (t : ℝ) ^ (2 : ℕ) + (r : ℝ) ^ ε * (t : ℝ) ^ exp_t) := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le zero_lt_one hr1
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le zero_lt_one ht1
  have ht_sq : (1 : ℝ) ≤ (t : ℝ) ^ (2 : ℕ) := one_le_pow₀ ht1
  have hr_rpow : (r : ℝ) ≤ (r : ℝ) ^ (1 + ε) := by
    conv_lhs => rw [← Real.rpow_one (r : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
  have hr_mul_rpow : (r : ℝ) ^ ε * (r : ℝ) = (r : ℝ) ^ (1 + ε) := by
    rw [Real.rpow_add hr0, Real.rpow_one, mul_comm]
  have hdiv : (r.divisors.card : ℝ) ≤ Nat.divisorRpowBoundConst ε * (r : ℝ) ^ ε :=
    Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε r
  have hCdiv_pos : 0 < Nat.divisorRpowBoundConst ε := Nat.divisorRpowBoundConst_pos hε
  have hdet_t : (detCost t : ℝ) ≤ max C_ω 0 * (t : ℝ) ^ exp_t :=
    (hdet t ht).trans (mul_le_mul_of_nonneg_right (le_max_left C_ω 0) (Real.rpow_nonneg ht0.le _))
  have hstep1 : (r : ℝ) * (t : ℝ) ^ (2 : ℕ) + (r : ℝ) ≤
      2 * ((r : ℝ) ^ (1 + ε) * (t : ℝ) ^ (2 : ℕ)) := by
    have hr_le_rt : (r : ℝ) ≤ (r : ℝ) * (t : ℝ) ^ (2 : ℕ) :=
      le_mul_of_one_le_right hr0.le ht_sq
    have hrt_le : (r : ℝ) * (t : ℝ) ^ (2 : ℕ) ≤ (r : ℝ) ^ (1 + ε) * (t : ℝ) ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_right hr_rpow (by positivity)
    linarith
  have hstep2 :
      (r.divisors.card : ℝ) * (2 * (r : ℝ) * (t : ℝ) ^ (2 : ℕ) + (detCost t : ℝ)) ≤
        Nat.divisorRpowBoundConst ε *
          (2 * ((r : ℝ) ^ (1 + ε) * (t : ℝ) ^ (2 : ℕ)) +
            max C_ω 0 * ((r : ℝ) ^ ε * (t : ℝ) ^ exp_t)) := by
    calc
      (r.divisors.card : ℝ) * (2 * (r : ℝ) * (t : ℝ) ^ (2 : ℕ) + (detCost t : ℝ))
        ≤ (Nat.divisorRpowBoundConst ε * (r : ℝ) ^ ε) *
            (2 * (r : ℝ) * (t : ℝ) ^ (2 : ℕ) + max C_ω 0 * (t : ℝ) ^ exp_t) := by
          refine mul_le_mul hdiv (by linarith) (by positivity) (by positivity)
      _ = Nat.divisorRpowBoundConst ε *
            (2 * (((r : ℝ) ^ ε * (r : ℝ)) * (t : ℝ) ^ (2 : ℕ)) +
              max C_ω 0 * ((r : ℝ) ^ ε * (t : ℝ) ^ exp_t)) := by
          ring
      _ = Nat.divisorRpowBoundConst ε *
            (2 * ((r : ℝ) ^ (1 + ε) * (t : ℝ) ^ (2 : ℕ)) +
              max C_ω 0 * ((r : ℝ) ^ ε * (t : ℝ) ^ exp_t)) := by
          rw [hr_mul_rpow]
  have hA_nn : 0 ≤ (r : ℝ) ^ (1 + ε) * (t : ℝ) ^ (2 : ℕ) := by positivity
  have hB_nn : 0 ≤ (r : ℝ) ^ ε * (t : ℝ) ^ exp_t := by positivity
  have hmax_nn : 0 ≤ max C_ω 0 := le_max_right C_ω 0
  rw [mcbSingularityCheckCount_def, mcbComplexityConst_def]
  push_cast
  nlinarith [mul_nonneg hCdiv_pos.le hA_nn, mul_nonneg hCdiv_pos.le hB_nn,
    mul_nonneg hmax_nn hA_nn, mul_nonneg hmax_nn hB_nn,
    mul_nonneg (mul_nonneg hCdiv_pos.le hmax_nn) hA_nn]

/-- **Asymptotic operation-count bound for `MCB_{r, t}(ℚ)` invertibility
(`O(r^{1+ε} t^2 + r^ε t^ω)`)**: for every `ε > 0` and any `t × t` singularity-test cost
`detCost : ℕ → ℕ` satisfying `detCost t ≤ C_ω * t ^ ω` for `t ≥ 1`, the total arithmetic operation
count `mcbSingularityCheckCount r t detCost` is at most
`mcbComplexityConst ε C_ω * (r ^ (1 + ε) * t ^ 2 + r ^ ε * t ^ ω)` for all `r ≥ 1` and `t ≥ 1`. -/
theorem corollary_T_op_bound {ε ω C_ω : ℝ} (hε : 0 < ε) {detCost : ℕ → ℕ}
    (hdet : ∀ t : ℕ, 1 ≤ t → (detCost t : ℝ) ≤ C_ω * (t : ℝ) ^ ω)
    {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    (mcbSingularityCheckCount r t detCost : ℝ) ≤
      mcbComplexityConst ε C_ω *
        ((r : ℝ) ^ (1 + ε) * (t : ℝ) ^ (2 : ℕ) + (r : ℝ) ^ ε * (t : ℝ) ^ ω) :=
  mcbSingularityCheckCount_le_aux hε hdet hr ht

/-- **Infimum-exponent operation-count bound (`O(r^{1+ε} t^2 + r^ε t^{ω+ε})`)**:
for every `ε > 0` and any `t × t` singularity-test cost `detCost : ℕ → ℕ` satisfying
`detCost t ≤ C_ω * t ^ (ω + ε)` for `t ≥ 1` (matching the definition of `ω` as an infimum of
achievable matrix-multiplication exponents), `mcbSingularityCheckCount r t detCost` is at most
`mcbComplexityConst ε C_ω * (r ^ (1 + ε) * t ^ 2 + r ^ ε * t ^ (ω + ε))` for all `r, t ≥ 1`. -/
theorem corollary_T_op_bound_rpow_add {ε ω C_ω : ℝ} (hε : 0 < ε) {detCost : ℕ → ℕ}
    (hdet : ∀ t : ℕ, 1 ≤ t → (detCost t : ℝ) ≤ C_ω * (t : ℝ) ^ (ω + ε))
    {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    (mcbSingularityCheckCount r t detCost : ℝ) ≤
      mcbComplexityConst ε C_ω *
        ((r : ℝ) ^ (1 + ε) * (t : ℝ) ^ (2 : ℕ) + (r : ℝ) ^ ε * (t : ℝ) ^ (ω + ε)) :=
  mcbSingularityCheckCount_le_aux hε hdet hr ht

/-- **Asymptotic comparison with general `rt × rt` matrix algorithms
(`(rt)^ω ≫ r^{1+ε} t^2 + r^ε t^ω`)**: for fixed `t ≥ 1`, `ω ≥ 2`, and `0 < ε < 1`, the ratio
`((r : ℝ) ^ (1 + ε) * t ^ 2 + (r : ℝ) ^ ε * t ^ ω) / ((r * t : ℝ) ^ ω)` tends to `0` as
`r → ∞`. -/
theorem tendsto_mcb_complexity_div_general_atTop_zero {ω ε : ℝ} (hω : 2 ≤ ω)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) {t : ℕ} (ht : 1 ≤ t) :
    Filter.Tendsto
      (fun r : ℕ ↦
        ((r : ℝ) ^ (1 + ε) * (t : ℝ) ^ (2 : ℕ) + (r : ℝ) ^ ε * (t : ℝ) ^ ω) /
          (((r * t : ℕ) : ℝ) ^ ω))
      Filter.atTop (nhds 0) := by
  have h1 : 0 < ω - (1 + ε) := by linarith
  have h2 : 0 < ω - ε := by linarith [hε_pos]
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one ht)
  have ht_pow_ne : ((t : ℝ) ^ ω) ≠ 0 := (Real.rpow_pos_of_pos ht_pos ω).ne'
  have hlim1 : Filter.Tendsto
      (fun r : ℕ ↦ ((t : ℝ) ^ (2 : ℕ) / (t : ℝ) ^ ω) * (r : ℝ) ^ (-(ω - (1 + ε))))
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using
      ((tendsto_rpow_neg_atTop h1).comp
        tendsto_natCast_atTop_atTop).const_mul ((t : ℝ) ^ (2 : ℕ) / (t : ℝ) ^ ω)
  have hlim2 : Filter.Tendsto
      (fun r : ℕ ↦ (r : ℝ) ^ (-(ω - ε)))
      Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop h2).comp tendsto_natCast_atTop_atTop
  have hsum : Filter.Tendsto
      (fun r : ℕ ↦
        ((t : ℝ) ^ (2 : ℕ) / (t : ℝ) ^ ω) * (r : ℝ) ^ (-(ω - (1 + ε))) +
          (r : ℝ) ^ (-(ω - ε)))
      Filter.atTop (nhds 0) := by
    simpa using hlim1.add hlim2
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with r hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr_pow_ne : ((r : ℝ) ^ ω) ≠ 0 := (Real.rpow_pos_of_pos hr_pos ω).ne'
  rw [Nat.cast_mul, Real.mul_rpow hr_pos.le ht_pos.le, add_div]
  have hleft :
      ((t : ℝ) ^ (2 : ℕ) / (t : ℝ) ^ ω) * (r : ℝ) ^ (-(ω - (1 + ε))) =
        ((r : ℝ) ^ (1 + ε) * (t : ℝ) ^ (2 : ℕ)) / ((r : ℝ) ^ ω * (t : ℝ) ^ ω) := by
    have hr_sub : (r : ℝ) ^ (-(ω - (1 + ε))) = (r : ℝ) ^ (1 + ε) / (r : ℝ) ^ ω := by
      rw [show -(ω - (1 + ε)) = (1 + ε) - ω by ring, Real.rpow_sub hr_pos]
    rw [hr_sub]
    field_simp [ht_pow_ne, hr_pow_ne]
  have hright :
      (r : ℝ) ^ (-(ω - ε)) = ((r : ℝ) ^ ε * (t : ℝ) ^ ω) / ((r : ℝ) ^ ω * (t : ℝ) ^ ω) := by
    have hr_sub : (r : ℝ) ^ (-(ω - ε)) = (r : ℝ) ^ ε / (r : ℝ) ^ ω := by
      rw [show -(ω - ε) = ε - ω by ring, Real.rpow_sub hr_pos]
    rw [hr_sub]
    field_simp [ht_pow_ne, hr_pow_ne]
  rw [hleft, hright]

/-- **Infimum-exponent asymptotic comparison**: for fixed `t ≥ 1`, `ω ≥ 2`, and `0 < ε < 1`,
the ratio `((r : ℝ) ^ (1 + ε) * t ^ 2 + (r : ℝ) ^ ε * t ^ (ω + ε)) / ((r * t : ℝ) ^ ω)` also tends
to `0` as `r → ∞`. -/
theorem tendsto_mcb_complexity_rpow_add_div_general_atTop_zero {ω ε : ℝ} (hω : 2 ≤ ω)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) {t : ℕ} (ht : 1 ≤ t) :
    Filter.Tendsto
      (fun r : ℕ ↦
        ((r : ℝ) ^ (1 + ε) * (t : ℝ) ^ (2 : ℕ) + (r : ℝ) ^ ε * (t : ℝ) ^ (ω + ε)) /
          (((r * t : ℕ) : ℝ) ^ ω))
      Filter.atTop (nhds 0) := by
  have h1 : 0 < ω - (1 + ε) := by linarith
  have h2 : 0 < ω - ε := by linarith [hε_pos]
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one ht)
  have ht_pow_ne : ((t : ℝ) ^ ω) ≠ 0 := (Real.rpow_pos_of_pos ht_pos ω).ne'
  have hlim1 : Filter.Tendsto
      (fun r : ℕ ↦ ((t : ℝ) ^ (2 : ℕ) / (t : ℝ) ^ ω) * (r : ℝ) ^ (-(ω - (1 + ε))))
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using
      ((tendsto_rpow_neg_atTop h1).comp
        tendsto_natCast_atTop_atTop).const_mul ((t : ℝ) ^ (2 : ℕ) / (t : ℝ) ^ ω)
  have hlim2 : Filter.Tendsto
      (fun r : ℕ ↦ ((t : ℝ) ^ (ω + ε) / (t : ℝ) ^ ω) * (r : ℝ) ^ (-(ω - ε)))
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using
      ((tendsto_rpow_neg_atTop h2).comp
        tendsto_natCast_atTop_atTop).const_mul ((t : ℝ) ^ (ω + ε) / (t : ℝ) ^ ω)
  have hsum : Filter.Tendsto
      (fun r : ℕ ↦
        ((t : ℝ) ^ (2 : ℕ) / (t : ℝ) ^ ω) * (r : ℝ) ^ (-(ω - (1 + ε))) +
          ((t : ℝ) ^ (ω + ε) / (t : ℝ) ^ ω) * (r : ℝ) ^ (-(ω - ε)))
      Filter.atTop (nhds 0) := by
    simpa using hlim1.add hlim2
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with r hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr_pow_ne : ((r : ℝ) ^ ω) ≠ 0 := (Real.rpow_pos_of_pos hr_pos ω).ne'
  rw [Nat.cast_mul, Real.mul_rpow hr_pos.le ht_pos.le, add_div]
  have hleft :
      ((t : ℝ) ^ (2 : ℕ) / (t : ℝ) ^ ω) * (r : ℝ) ^ (-(ω - (1 + ε))) =
        ((r : ℝ) ^ (1 + ε) * (t : ℝ) ^ (2 : ℕ)) / ((r : ℝ) ^ ω * (t : ℝ) ^ ω) := by
    have hr_sub : (r : ℝ) ^ (-(ω - (1 + ε))) = (r : ℝ) ^ (1 + ε) / (r : ℝ) ^ ω := by
      rw [show -(ω - (1 + ε)) = (1 + ε) - ω by ring, Real.rpow_sub hr_pos]
    rw [hr_sub]
    field_simp [ht_pow_ne, hr_pow_ne]
  have hright :
      ((t : ℝ) ^ (ω + ε) / (t : ℝ) ^ ω) * (r : ℝ) ^ (-(ω - ε)) =
        ((r : ℝ) ^ ε * (t : ℝ) ^ (ω + ε)) / ((r : ℝ) ^ ω * (t : ℝ) ^ ω) := by
    have hr_sub : (r : ℝ) ^ (-(ω - ε)) = (r : ℝ) ^ ε / (r : ℝ) ^ ω := by
      rw [show -(ω - ε) = ε - ω by ring, Real.rpow_sub hr_pos]
    rw [hr_sub]
    field_simp [ht_pow_ne, hr_pow_ne]
  rw [hleft, hright]

end AlgorithmicComplexity

end Papers.arxiv_2011_09936
