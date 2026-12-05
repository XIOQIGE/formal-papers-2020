module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Li, Ian McInerney, James J. Davis,
   George A. Constantinides, "Digit Stability Inference for Iterative Methods Using Redundant
   Number Representation", arXiv:2006.09427 (v1), https://arxiv.org/abs/2006.09427, DOI:
   https://doi.org/10.1109/TC.2020.3003529. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2006_09427.DigitStability

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Jacobi Benchmark Family, Non-Vacuity Witness, and Boundary Counterexamples

This module formalizes the concrete `2 × 2` benchmark linear systems of `arXiv:2006.09427v1`
(Sections 5 and 6.2, Equation (11)), constructs a joint intended-domain non-vacuity witness
satisfying every hypothesis of Theorem 1 on a non-trivial radix-2 Jacobi system, and provides
compiling counterexamples documenting the boundary hypotheses recorded in `README.md`
(`## Formalization Notes`):
1. **Equation (11) benchmark matrix family**:
   `benchmarkMatrix m = [[1, 1 - 2 ^ (-m)], [1 - 2 ^ (-m), 1]]`, with Jacobi splitting
   `(1, 1 - benchmarkMatrix m)`, explicit Jacobi iteration matrix
   `jacobiMatrix_benchmarkMatrix`, exact `L∞` operator norm `1 - 2 ^ (-m) < 1` for `m ≥ 0`,
   invertibility, and specialization to `m = 1` (`‖G₁‖ = 1 / 2`, `α = -2`, `β = -1`,
   `ψ^{(k)} = D + (k - kHat) - 2`), `m = 3` (`‖G₃‖ = 7 / 8 > 1 / 4`, outside the E-method
   regime), and `m = 0` (`G₀ = 0`).
2. **Joint intended-domain non-vacuity (`exists_nonvacuous_jacobi_digit_stability_witness`)**:
   instantiates every hypothesis of Theorem 1 (`norm_residue_lt_rpow_neg_exponent`,
   `stableDigits_consistency_inference`, and `stableDigits_frozen_elision_inference`) on the
   concrete radix-2 Jacobi system for `A₁` with `D = 2`, `kHat = 1`, `b = ![3 / 8, 3 / 8]`,
   and `x^(0) = ![1 / 4, 1 / 4]`.
3. **Compiling boundary counterexamples**:
   - `counterexample_lemma2_strict_zero_G`: strict inequality `<` in Lemma 2 fails at `G = 0`.
   - `counterexample_lemma3_consistency`: consistency of `x_j^*` with the `D - 1` MSDs of
     `x_j^{(kHat)}` fails when `x_j^{(kHat)}` has word length `L > D` (`r = 2, D = 3, L = 4`).
   - `counterexample_lemma3_stability`: raw digit stability across `k > kHat` fails without MSD
     freezing when an iterate switches between overlapping redundant encodings (`r = 2, D = 3`).

## Main declarations

- `Papers.arxiv_2006_09427.benchmarkMatrix`,
  `Papers.arxiv_2006_09427.benchmarkMatrix_diagPart`,
  `Papers.arxiv_2006_09427.isMatrixSplitting_jacobi_benchmarkMatrix`,
  `Papers.arxiv_2006_09427.jacobiMatrix_benchmarkMatrix`,
  `Papers.arxiv_2006_09427.linfty_opNorm_jacobiMatrix_benchmarkMatrix_eq`,
  `Papers.arxiv_2006_09427.linfty_opNorm_jacobiMatrix_benchmarkMatrix_lt_one`,
  `Papers.arxiv_2006_09427.isUnit_benchmarkMatrix`.
- `Papers.arxiv_2006_09427.stableDigitCount_benchmarkMatrix_one`,
  `Papers.arxiv_2006_09427.linfty_opNorm_jacobiMatrix_benchmarkMatrix_three`.
- `Papers.arxiv_2006_09427.exists_nonvacuous_jacobi_digit_stability_witness`,
  `Papers.arxiv_2006_09427.wordQuarter`,
  `Papers.arxiv_2006_09427.wordQuarter3`.
- `Papers.arxiv_2006_09427.counterexample_lemma2_strict_zero_G`,
  `Papers.arxiv_2006_09427.wordSevenSixteenths`,
  `Papers.arxiv_2006_09427.counterexample_lemma3_consistency`,
  `Papers.arxiv_2006_09427.wordIterZero`,
  `Papers.arxiv_2006_09427.wordIterOne`,
  `Papers.arxiv_2006_09427.counterexample_lemma3_stability`.

## Source correspondence

- `main.tex` (`arXiv:2006.09427v1`):
  - Section 5 and Section 6.2, Equation (11):
    `benchmarkMatrix`, `isMatrixSplitting_jacobi_benchmarkMatrix`,
    `jacobiMatrix_benchmarkMatrix`, `linfty_opNorm_jacobiMatrix_benchmarkMatrix_eq`.
  - Section 6.2.1 (`m = 1`): `stableDigitCount_benchmarkMatrix_one`.
  - Section 6.2.2 (`m > 2`): `linfty_opNorm_jacobiMatrix_benchmarkMatrix_three`.

## Formalization notes

- `counterexample_lemma2_strict_zero_G`, `counterexample_lemma3_consistency`, and
  `counterexample_lemma3_stability` provide self-contained Lean witnesses for the boundary
  hypotheses documented in `README.md` (`## Formalization Notes`).
-/

@[expose] public section

open scoped BigOperators Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2006_09427

/-! ### Two-Dimensional Benchmark Matrix Family `A_m` (Equation (11)) -/

section BenchmarkFamily

/-- **Equation (11)**: the parameterized `2 × 2` test matrix
`A_m = [[1, 1 - 2 ^ (-m)], [1 - 2 ^ (-m), 1]]`. -/
noncomputable def benchmarkMatrix (m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else 1 - (2 : ℝ) ^ (-m)

/-- Entrywise evaluation of `benchmarkMatrix`. -/
@[simp, grind =] theorem benchmarkMatrix_apply (m : ℝ) (i j : Fin 2) :
    benchmarkMatrix m i j = if i = j then 1 else 1 - (2 : ℝ) ^ (-m) := rfl

/-- The diagonal part of `benchmarkMatrix m` is the `2 × 2` identity matrix. -/
@[simp, grind =] theorem benchmarkMatrix_diagPart (m : ℝ) :
    (benchmarkMatrix m).diagPart = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- Jacobi splitting `(1, 1 - benchmarkMatrix m)` of `benchmarkMatrix m`. -/
theorem isMatrixSplitting_jacobi_benchmarkMatrix (m : ℝ) :
    (benchmarkMatrix m).IsMatrixSplitting 1 (1 - benchmarkMatrix m) := by
  rw [Matrix.isMatrixSplitting_iff]
  exact ⟨isUnit_one, (sub_sub_cancel _ _).symm⟩

/-- Entrywise formula for the Jacobi iteration matrix `(benchmarkMatrix m).jacobiMatrix`. -/
theorem jacobiMatrix_benchmarkMatrix (m : ℝ) :
    (benchmarkMatrix m).jacobiMatrix =
      Matrix.of fun i j ↦ if i = j then 0 else -(1 - (2 : ℝ) ^ (-m)) := by
  rw [Matrix.jacobiMatrix_def, benchmarkMatrix_diagPart, inv_one, Matrix.one_mul]
  ext i j
  by_cases h : i = j <;> simp [h]

/-- Exact `L∞` operator norm of `(benchmarkMatrix m).jacobiMatrix` for `0 ≤ m`:
`‖(benchmarkMatrix m).jacobiMatrix‖ = 1 - 2 ^ (-m)`. -/
theorem linfty_opNorm_jacobiMatrix_benchmarkMatrix_eq {m : ℝ} (hm : 0 ≤ m) :
    ‖(benchmarkMatrix m).jacobiMatrix‖ = 1 - (2 : ℝ) ^ (-m) := by
  have hpow_le : (2 : ℝ) ^ (-m) ≤ 1 := by
    calc
      (2 : ℝ) ^ (-m) ≤ (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 := Real.rpow_zero 2
  have hc_nn : 0 ≤ 1 - (2 : ℝ) ^ (-m) := sub_nonneg.mpr hpow_le
  have habs_c : |1 - (2 : ℝ) ^ (-m)| = 1 - (2 : ℝ) ^ (-m) := abs_of_nonneg hc_nn
  rw [Matrix.linfty_opNorm_def, jacobiMatrix_benchmarkMatrix]
  have hrow0 : ∑ j : Fin 2, ‖(Matrix.of fun i j : Fin 2 ↦
      if i = j then (0 : ℝ) else -(1 - (2 : ℝ) ^ (-m))) 0 j‖₊ =
      ⟨1 - (2 : ℝ) ^ (-m), hc_nn⟩ := by
    rw [Fin.sum_univ_two]
    ext
    simp only [neg_sub, Fin.isValue, Matrix.of_apply, ↓reduceIte, nnNorm_zero, zero_ne_one,
      zero_add, coe_nnNorm, Real.norm_eq_abs]
    rw [abs_sub_comm, habs_c]
    rfl
  have hrow1 : ∑ j : Fin 2, ‖(Matrix.of fun i j : Fin 2 ↦
      if i = j then (0 : ℝ) else -(1 - (2 : ℝ) ^ (-m))) 1 j‖₊ =
      ⟨1 - (2 : ℝ) ^ (-m), hc_nn⟩ := by
    rw [Fin.sum_univ_two]
    ext
    simp only [neg_sub, Fin.isValue, Matrix.of_apply, one_ne_zero, ↓reduceIte, nnNorm_zero,
      add_zero, coe_nnNorm, Real.norm_eq_abs]
    rw [abs_sub_comm, habs_c]
    rfl
  have hsup : (Finset.univ : Finset (Fin 2)).sup (fun i ↦ ∑ j : Fin 2,
      ‖(Matrix.of fun i j : Fin 2 ↦
        if i = j then (0 : ℝ) else -(1 - (2 : ℝ) ^ (-m))) i j‖₊) =
      ⟨1 - (2 : ℝ) ^ (-m), hc_nn⟩ := by
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [huniv, Finset.sup_insert, Finset.sup_singleton, ← huniv, hrow0, hrow1]
    exact max_self (⟨1 - (2 : ℝ) ^ (-m), hc_nn⟩ : NNReal)
  rw [hsup]
  rfl

/-- For every `m ≥ 0`, `‖(benchmarkMatrix m).jacobiMatrix‖ < 1`. -/
theorem linfty_opNorm_jacobiMatrix_benchmarkMatrix_lt_one {m : ℝ} (hm : 0 ≤ m) :
    ‖(benchmarkMatrix m).jacobiMatrix‖ < 1 := by
  rw [linfty_opNorm_jacobiMatrix_benchmarkMatrix_eq hm]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-m) := Real.rpow_pos_of_pos (by norm_num) _
  linarith

/-- For every `m > 0`, `0 < ‖(benchmarkMatrix m).jacobiMatrix‖`. -/
theorem linfty_opNorm_jacobiMatrix_benchmarkMatrix_pos {m : ℝ} (hm : 0 < m) :
    0 < ‖(benchmarkMatrix m).jacobiMatrix‖ := by
  rw [linfty_opNorm_jacobiMatrix_benchmarkMatrix_eq hm.le]
  have hlt : (2 : ℝ) ^ (-m) < 1 := by
    calc
      (2 : ℝ) ^ (-m) < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _ = 1 := Real.rpow_zero 2
  linarith

/-- For every `m ≥ 0`, `benchmarkMatrix m` is invertible (`IsUnit (benchmarkMatrix m)`). -/
theorem isUnit_benchmarkMatrix {m : ℝ} (hm : 0 ≤ m) : IsUnit (benchmarkMatrix m) := by
  refine isUnit_of_isMatrixSplitting_of_linfty_opNorm_lt_one
    (isMatrixSplitting_jacobi_benchmarkMatrix m) ?_
  have hiter : Matrix.splittingIterMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 - benchmarkMatrix m) = (benchmarkMatrix m).jacobiMatrix := by
    rw [Matrix.splittingIterMatrix_one_left, Matrix.jacobiMatrix_def, benchmarkMatrix_diagPart,
      inv_one, Matrix.one_mul]
  rw [hiter]
  exact linfty_opNorm_jacobiMatrix_benchmarkMatrix_lt_one hm

/-- **Section 6.2.1 (`m = 1`)**: for `benchmarkMatrix 1` in radix `r = 2`,
`‖G₁‖ = 1 / 2` and `stableDigitCount 2 ‖G₁‖ D kHat k = D + (k - kHat) - 2` for `kHat ≤ k`. -/
theorem stableDigitCount_benchmarkMatrix_one (D kHat k : ℕ) :
    stableDigitCount 2 ‖(benchmarkMatrix 1).jacobiMatrix‖ D kHat k =
      (D : ℤ) + ((k - kHat : ℕ) : ℤ) - 2 := by
  have hnorm : ‖(benchmarkMatrix 1).jacobiMatrix‖ = 1 / 2 := by
    rw [linfty_opNorm_jacobiMatrix_benchmarkMatrix_eq (by norm_num)]
    norm_num [Real.rpow_neg_one]
  rw [hnorm, stableDigitCount_eq_linearStableDigitCount (by omega : 2 ≤ 2) (by norm_num)
    (by norm_num), linearStableDigitCount_def]
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [h2]
  have halpha : Real.logb 2 ((1 - (1 / 2 : ℝ)) / 2) = -2 := by
    have heq : (1 - (1 / 2 : ℝ)) / 2 = (2 : ℝ) ^ ((-2 : ℤ) : ℝ) := by
      rw [Real.rpow_intCast]; norm_num
    rw [heq, Real.logb_rpow (by norm_num) (by norm_num)]
    norm_num
  have hbeta : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    have heq : (1 / 2 : ℝ) = (2 : ℝ) ^ ((-1 : ℤ) : ℝ) := by
      rw [Real.rpow_intCast]; norm_num
    rw [heq, Real.logb_rpow (by norm_num) (by norm_num)]
    norm_num
  rw [halpha, hbeta]
  have harg : (-2 : ℝ) - ((k - kHat + 1 : ℕ) : ℝ) * (-1) =
      (((k - kHat : ℕ) : ℤ) - 1 : ℤ) := by
    push_cast
    ring
  rw [harg, Int.floor_intCast]
  omega

/-- **Section 6.2.2 (`m = 3`)**: for `benchmarkMatrix 3` in radix `r = 2`,
`‖G₃‖ = 7 / 8 ∈ (1 / 4, 1)`, outside the E-method's `‖G‖ ≤ 1 / (2 * r) = 1 / 4` regime, while
still satisfying `‖G₃‖ < 1` so Theorem 1 guarantees unbounded stable digit growth. -/
theorem linfty_opNorm_jacobiMatrix_benchmarkMatrix_three :
    ‖(benchmarkMatrix 3).jacobiMatrix‖ = 7 / 8 := by
  rw [linfty_opNorm_jacobiMatrix_benchmarkMatrix_eq (by norm_num)]
  have h3 : (2 : ℝ) ^ (-(3 : ℝ)) = (2 : ℝ) ^ (-3 : ℤ) := by norm_cast
  rw [h3]
  norm_num

end BenchmarkFamily

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete `2`-bit signed-digit word `(0, 1)_2 = 1 / 4` in radix `2`. -/
def wordQuarter : SignedDigitWord 2 2 where
  digit := ![0, 1]
  digit_mem := fun j ↦ by
    fin_cases j <;> simp [isMaxRedundantDigit_iff]

/-- Exact value `wordQuarter.val = 1 / 4`. -/
theorem wordQuarter_val : wordQuarter.val = 1 / 4 := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [SignedDigitWord.val_def, hIcc]
  simp [wordQuarter]
  norm_num

/-- Concrete `3`-bit signed-digit word `(0, 1, 0)_2 = 1 / 4` in radix `2`. -/
def wordQuarter3 : SignedDigitWord 2 3 where
  digit := ![0, 1, 0]
  digit_mem := fun j ↦ by
    fin_cases j <;> simp [isMaxRedundantDigit_iff]

/-- Exact value `wordQuarter3.val = 1 / 4`. -/
theorem wordQuarter3_val : wordQuarter3.val = 1 / 4 := by
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [SignedDigitWord.val_def, hIcc]
  simp [wordQuarter3]
  norm_num

/-- **Joint intended-domain non-vacuity witness**: on the non-trivial `2 × 2` Jacobi system
`A = benchmarkMatrix 1` (`‖G‖ = 1 / 2 ∈ (0, 1)`), `b = ![3 / 8, 3 / 8]`, `x^(0) = ![1 / 4, 1 / 4]`,
`x^(1) = ![1 / 4, 1 / 4]` (exact fixed point `x^* = ![1 / 4, 1 / 4]`), iterates `kHat - 1 = 0` and
`kHat = 1` share `D = 2` identical MSDs `(0, 1)`, every hypothesis of Theorem 1
(`norm_residue_lt_rpow_neg_exponent`) is jointly satisfied, and at `k = 2`
(`ψ^{(2)} = 2 + 1 - 2 = 1`) Theorem 1 certifies `1` permanently stable MSD across all future
iterations. -/
theorem exists_nonvacuous_jacobi_digit_stability_witness :
    ∃ (A M N : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (x : ℕ → Fin 2 → ℝ),
      A.IsMatrixSplitting M N ∧
      0 < ‖Matrix.splittingIterMatrix M N‖ ∧
      ‖Matrix.splittingIterMatrix M N‖ < 1 ∧
      (∀ n, x (n + 1) = Matrix.splittingStep M N b (x n)) ∧
      (∀ j : Fin 2, x 0 j = wordQuarter.val) ∧
      (∀ j : Fin 2, x 1 j = wordQuarter3.val) ∧
      (∀ d ∈ Finset.Icc 1 2, wordQuarter.msd d = wordQuarter3.msd d) ∧
      stableDigitCount 2 ‖Matrix.splittingIterMatrix M N‖ 2 1 2 = 1 := by
  let A := benchmarkMatrix 1
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  let N : Matrix (Fin 2) (Fin 2) ℝ := 1 - A
  let b : Fin 2 → ℝ := fun _ ↦ 3 / 8
  let x : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 4
  have hsplit : A.IsMatrixSplitting M N := isMatrixSplitting_jacobi_benchmarkMatrix 1
  have hiter : Matrix.splittingIterMatrix M N = A.jacobiMatrix := by
    rw [Matrix.splittingIterMatrix_one_left, Matrix.jacobiMatrix_def, benchmarkMatrix_diagPart,
      inv_one, Matrix.one_mul]
  refine ⟨A, M, N, b, x, hsplit, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hiter]
    exact linfty_opNorm_jacobiMatrix_benchmarkMatrix_pos (by norm_num)
  · rw [hiter]
    exact linfty_opNorm_jacobiMatrix_benchmarkMatrix_lt_one (by norm_num)
  · intro n
    ext i
    fin_cases i
    · simp only [x, Matrix.splittingStep_def, M, N, A, inv_one,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
        benchmarkMatrix_apply, Pi.add_apply, b]
      norm_num [Real.rpow_neg_one]
    · simp only [x, Matrix.splittingStep_def, M, N, A, inv_one,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
        benchmarkMatrix_apply, Pi.add_apply, b]
      norm_num [Real.rpow_neg_one]
  · intro j; simp [x, wordQuarter_val]
  · intro j; simp [x, wordQuarter3_val]
  · intro d hd
    obtain ⟨hd1, hd2⟩ := Finset.mem_Icc.mp hd
    interval_cases d <;> simp [wordQuarter, wordQuarter3]
  · rw [hiter, stableDigitCount_benchmarkMatrix_one 2 1 2]
    norm_num

end NonVacuityWitness

/-! ### Compiling Counterexamples for Formalization Notes -/

section ErrataCounterexamples

/-- **Counterexample 1 (Formalization Note 1, Lemma 2 strict inequality at `G = 0`)**:
For `A = benchmarkMatrix 0 = 1`, `M = 1`, `N = 0`, `G = 0`, `b = 0`, `r = 2`, `D = 1`,
`x^(0) = ![1/4, 1/4]`, and `x^(1) = ![0, 0]`, every hypothesis of Lemma 2 holds (`‖G‖ = 0 < 1`
and `x^(0)`, `x^(1)` share `D = 1` MSD `0`), yet `‖x^(1) - A⁻¹ *ᵥ b‖ = 0` is not strictly less
than `(2 * ‖G‖ / (1 - ‖G‖)) * 2 ^ (-1) = 0`. -/
theorem counterexample_lemma2_strict_zero_G :
    let A := benchmarkMatrix 0
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    let N : Matrix (Fin 2) (Fin 2) ℝ := 0
    let b : Fin 2 → ℝ := 0
    let x₀ : Fin 2 → ℝ := fun _ ↦ 1 / 4
    let x₁ : Fin 2 → ℝ := 0
    A.IsMatrixSplitting M N ∧
    ‖Matrix.splittingIterMatrix M N‖ < 1 ∧
    x₁ = Matrix.splittingStep M N b x₀ ∧
    (∀ j : Fin 2, x₀ j = wordQuarter.val) ∧
    (∀ j : Fin 2, x₁ j = (SignedDigitWord.zero 2 1 (by omega)).val) ∧
    (∀ d ∈ Finset.Icc 1 1,
      wordQuarter.msd d = (SignedDigitWord.zero 2 1 (by omega)).msd d) ∧
    ¬ (‖x₁ - A⁻¹ *ᵥ b‖ <
      (2 * ‖Matrix.splittingIterMatrix M N‖ / (1 - ‖Matrix.splittingIterMatrix M N‖)) *
        (2 : ℝ) ^ (-(1 : ℤ))) := by
  dsimp only
  have hA1 : benchmarkMatrix 0 = 1 := by
    ext i j
    by_cases h : i = j <;> simp [benchmarkMatrix, Matrix.one_apply, h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.isMatrixSplitting_iff]
    exact ⟨isUnit_one, by rw [hA1, sub_zero]⟩
  · simp
  · ext i; simp [Matrix.splittingStep_def]
  · intro j; exact wordQuarter_val.symm
  · intro j; simp
  · intro d hd
    obtain ⟨hd1, hd2⟩ := Finset.mem_Icc.mp hd
    interval_cases d
    simp [wordQuarter]
  · simp

/-- `4`-bit word `(0, 1, 1, 1)_2 = 7 / 16` in radix `2`. -/
def wordSevenSixteenths : SignedDigitWord 2 4 where
  digit := ![0, 1, 1, 1]
  digit_mem := fun j ↦ by
    fin_cases j <;> simp [isMaxRedundantDigit_iff]

/-- Exact value `wordSevenSixteenths.val = 7 / 16`. -/
theorem wordSevenSixteenths_val : wordSevenSixteenths.val = 7 / 16 := by
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [SignedDigitWord.val_def, hIcc]
  simp [wordSevenSixteenths]
  norm_num

/-- Prefix value of the first `2` MSDs of `wordSevenSixteenths` is `1 / 4`. -/
theorem wordSevenSixteenths_prefixVal_two : wordSevenSixteenths.prefixVal 2 = 1 / 4 := by
  rw [SignedDigitWord.prefixVal_def, Finset.Icc_eq_cons_Ioc (by omega : 1 ≤ 2)]
  simp [wordSevenSixteenths]
  norm_num

/-- **Counterexample 2 (Formalization Note 2, Lemma 3 consistency when word length `L > D`)**:
For `r = 2`, `D = 3`, `L = 4`, `wHat = (0, 1, 1, 1)_2` (`val = 7 / 16`), and `xStar = 43 / 80`,
the residue bound `|wHat.val - xStar| = 1 / 10 < 1 / 8 = 2 ^ (-3)` holds, yet `xStar` is NOT
consistent with the `D - 1 = 2` MSDs of `wHat` (whose prefix value is `1 / 4`, giving consistency
interval `(0, 1 / 2)`, whereas `43 / 80 > 1 / 2`). -/
theorem counterexample_lemma3_consistency :
    |wordSevenSixteenths.val - (43 / 80 : ℝ)| < (2 : ℝ) ^ (-(3 : ℤ)) ∧
    ¬ IsDigitConsistent 2 (wordSevenSixteenths.prefixVal (3 - 1)) (43 / 80 : ℝ) (3 - 1) := by
  rw [wordSevenSixteenths_val, show (3 - 1 : ℕ) = 2 from rfl,
    wordSevenSixteenths_prefixVal_two, isDigitConsistent_iff]
  norm_num

/-- `6`-bit word `(0, 1, 1, 0, 0, 1)_2 = 25 / 64 = 100 / 256` in radix `2`. -/
def wordIterZero : SignedDigitWord 2 6 where
  digit := ![0, 1, 1, 0, 0, 1]
  digit_mem := fun j ↦ by
    fin_cases j <;> simp [isMaxRedundantDigit_iff]

/-- `8`-bit word `(1, 0, 0, 0, -1, -1, 0, -1)_2 = 115 / 256` in radix `2`. -/
def wordIterOne : SignedDigitWord 2 8 where
  digit := ![1, 0, 0, 0, -1, -1, 0, -1]
  digit_mem := fun j ↦ by
    fin_cases j <;> simp [isMaxRedundantDigit_iff]

/-- Exact value `wordIterZero.val = 100 / 256`. -/
theorem wordIterZero_val : wordIterZero.val = 100 / 256 := by
  have hIcc : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
  rw [SignedDigitWord.val_def, hIcc]
  simp [wordIterZero]
  norm_num

/-- Exact value `wordIterOne.val = 115 / 256`. -/
theorem wordIterOne_val : wordIterOne.val = 115 / 256 := by
  have hIcc : Finset.Icc 1 8 = {1, 2, 3, 4, 5, 6, 7, 8} := by decide
  rw [SignedDigitWord.val_def, hIcc]
  simp [wordIterOne]
  norm_num

/-- **Counterexample 3 (Formalization Note 3, Lemma 3 raw digit stability without MSD freezing)**:
On the `1 × 1` stationary linear system `A = 1`, `M = 2 • 1`, `N = 1` (`‖G‖ = 1 / 2 < 1`),
`b = ![130 / 256]` (exact solution `x^* = ![130 / 256]`), the iterates `x^(0) = ![100 / 256]`
(`(0, 1, 1, 0, 0, 1)_2`) and `x^(1) = ![115 / 256]` (`(1, 0, 0, 0, -1, -1, 0, -1)_2`) satisfy
`‖x^(0) - x^*‖ = 30 / 256 < 1 / 8 = 2 ^ (-3)` and `x^(1) = splittingStep M N b x^(0)`, yet their
first `D - 1 = 2` MSDs change from `(0, 1)` to `(1, 0)`. -/
theorem counterexample_lemma3_stability :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let M : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let N : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : Fin 1 → ℝ := fun _ ↦ 130 / 256
    let x₀ : Fin 1 → ℝ := fun _ ↦ wordIterZero.val
    let x₁ : Fin 1 → ℝ := fun _ ↦ wordIterOne.val
    A.IsMatrixSplitting M N ∧
    ‖Matrix.splittingIterMatrix M N‖ < 1 ∧
    x₁ = Matrix.splittingStep M N b x₀ ∧
    ‖x₀ - A⁻¹ *ᵥ b‖ < (2 : ℝ) ^ (-(3 : ℤ)) ∧
    wordIterZero.msd 1 ≠ wordIterOne.msd 1 := by
  dsimp only
  have hM : IsUnit ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [isUnit_iff_exists_inv]
    refine ⟨(1 / 2 : ℝ) • 1, ?_⟩
    rw [smul_mul_smul_comm]
    norm_num
  have hMinv : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = (1 / 2 : ℝ) • 1 := by
    apply Matrix.inv_eq_right_inv
    rw [smul_mul_smul_comm]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.isMatrixSplitting_iff]
    exact ⟨hM, by ext i j; simp; ring⟩
  · rw [Matrix.splittingIterMatrix_def, hMinv, Matrix.mul_one, Matrix.linfty_opNorm_def]
    simp
    norm_num
  · ext i
    fin_cases i
    simp [Matrix.splittingStep_def, hMinv, Matrix.mulVec, dotProduct,
      wordIterZero_val, wordIterOne_val]
    norm_num
  · rw [pi_norm_lt_iff (by norm_num : (0 : ℝ) < (2 : ℝ) ^ (-(3 : ℤ)))]
    intro i
    fin_cases i
    simp [Real.norm_eq_abs, wordIterZero_val]
    norm_num
  · simp [wordIterZero, wordIterOne]

end ErrataCounterexamples

end Papers.arxiv_2006_09427
