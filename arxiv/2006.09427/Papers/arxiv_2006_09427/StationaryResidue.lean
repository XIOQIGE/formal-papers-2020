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

public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2006_09427.SignedDigit

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stationary Iterative Method Residue Bounds via Neumann Series

This module formalizes the stationary iterative method residue analysis of `arXiv:2006.09427v1`
(Section 2.4 and Section 4, Lemma 2) on canonical `Matrix I I ℝ` splittings
(`Matrix.IsMatrixSplitting`, `Matrix.splittingIterMatrix`, `Matrix.splittingStep` from
`PaperLib.NumericalAnalysis.LinearAlgebra.Splitting`) equipped with the `L∞` operator norm
(`open scoped Matrix.Norms.Operator`):
1. Equivalence between `M *ᵥ x_next = N *ᵥ x + b` (Equation (1)) and
   `x_next = Matrix.splittingStep M N b x` (Equation (2)).
2. Invertibility of `1 - G` and `A` when `‖G‖ < 1`, Neumann series identity
   `(1 - G)⁻¹ = ∑' i : ℕ, G ^ i`, and operator norm bound `‖(1 - G)⁻¹‖ ≤ (1 - ‖G‖)⁻¹`.
3. Stationary iteration error recurrence `s^{(k)} = x^{(k)} - x^*`, one-step contraction
   `‖s^{(k+1)}‖ ≤ ‖G‖ * ‖s^{(k)}‖` (Equation (5)), multi-step contraction
   `‖s^{(kHat + m)}‖ ≤ ‖G‖ ^ m * ‖s^{(kHat)}‖` (Equation (8)), and Neumann series bound
   `‖s^{(k)}‖ ≤ (1 - ‖G‖)⁻¹ * ‖x^{(k)} - x^{(k+1)}‖` (Equation (3)).
4. **Lemma 2**: if consecutive approximants `x^{(k)}` and `x^{(k+1)}` are represented by
   radix-`r` signed-digit words sharing `D` identical MSDs on every coordinate, then
   `‖s^{(k+1)}‖ ≤ (2 * ‖G‖ / (1 - ‖G‖)) * r ^ (-D)`, with strict inequality `<` whenever
   `0 < ‖G‖` (i.e. `G ≠ 0`).

## Main declarations

- `Papers.arxiv_2006_09427.splittingStep_eq_iff_mulVec_eq`,
  `Papers.arxiv_2006_09427.isUnit_one_sub_of_linfty_opNorm_lt_one`,
  `Papers.arxiv_2006_09427.isUnit_of_isMatrixSplitting_of_linfty_opNorm_lt_one`,
  `Papers.arxiv_2006_09427.inv_one_sub_eq_tsum_pow`,
  `Papers.arxiv_2006_09427.linfty_opNorm_inv_one_sub_le`.
- `Papers.arxiv_2006_09427.residue_succ_eq_mulVec`,
  `Papers.arxiv_2006_09427.norm_residue_succ_le_mul`,
  `Papers.arxiv_2006_09427.norm_residue_add_le_pow_mul`,
  `Papers.arxiv_2006_09427.norm_residue_le_of_step_sub`.
- `Papers.arxiv_2006_09427.norm_residue_succ_le_of_agreeing_msds`,
  `Papers.arxiv_2006_09427.norm_residue_succ_lt_of_agreeing_msds`.

## Source correspondence

- `main.tex` (`arXiv:2006.09427v1`):
  - Section 2.4, Equations (1)–(2) (`M x^{(k+1)} = N x^{(k)} + b`, `G = M^{-1} N`):
    `splittingStep_eq_iff_mulVec_eq`, `Matrix.IsMatrixSplitting`, `Matrix.splittingIterMatrix`,
    `Matrix.splittingStep`.
  - Section 4, Equation (3) (`‖s^{(k)}‖_∞ ≤ (1 - ‖G‖_∞)^{-1} ‖x^{(k)} - x^{(k+1)}‖_∞`):
    `norm_residue_le_of_step_sub`.
  - Section 4, Equations (5) and (8) (`‖s^{(k+1)}‖_∞ ≤ ‖G‖_∞ ‖s^{(k)}‖_∞` and
    `‖s^{(k)}‖_∞ ≤ ‖G‖_∞^{k - kHat} ‖s^{(kHat)}‖_∞`): `norm_residue_succ_le_mul`,
    `norm_residue_add_le_pow_mul`.
  - Section 4, Lemma 2 (Equation (6)):
    `norm_residue_succ_le_of_agreeing_msds` (non-strict `≤` valid for all `0 ≤ ‖G‖ < 1`) and
    `norm_residue_succ_lt_of_agreeing_msds` (strict `<` valid for `0 < ‖G‖ < 1`).

## Formalization notes

- Lemma 2 states a strict inequality `<` without explicitly excluding `‖G‖_∞ = 0` (`G = 0`),
  where both sides equal `0`. We provide both the universal non-strict bound
  (`norm_residue_succ_le_of_agreeing_msds`) and the strict bound under `0 < ‖G‖`
  (`norm_residue_succ_lt_of_agreeing_msds`); see `README.md` (`## Formalization Notes`).
-/

@[expose] public section

open scoped BigOperators Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2006_09427

/-! ### Stationary Splitting Equations and Neumann Series -/

section NeumannSeries

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Equations (1)–(2)**: for a nonsingular preconditioner `M`, the implicit linear splitting
step `M *ᵥ x_next = N *ᵥ x + b` is equivalent to the explicit iteration
`x_next = Matrix.splittingStep M N b x` (`= G *ᵥ x + M⁻¹ *ᵥ b`). -/
theorem splittingStep_eq_iff_mulVec_eq {M N : Matrix I I ℝ} (hM : IsUnit M) (b x x_next : I → ℝ) :
    x_next = Matrix.splittingStep M N b x ↔ M *ᵥ x_next = N *ᵥ x + b := by
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  constructor
  · rintro rfl
    rw [Matrix.splittingStep_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hMdet,
      Matrix.one_mulVec]
  · intro h
    rw [Matrix.splittingStep_def, ← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hMdet,
      Matrix.one_mulVec]

/-- If `‖G‖ < 1` in the `L∞` matrix operator norm, then `1 - G` is a unit. -/
theorem isUnit_one_sub_of_linfty_opNorm_lt_one {G : Matrix I I ℝ} (hG : ‖G‖ < 1) :
    IsUnit (1 - G) :=
  (Units.oneSub G hG).isUnit

/-- **Neumann series identity**: when `‖G‖ < 1`, `(1 - G)⁻¹ = ∑' i : ℕ, G ^ i`. -/
theorem inv_one_sub_eq_tsum_pow {G : Matrix I I ℝ} (hG : ‖G‖ < 1) :
    (1 - G)⁻¹ = ∑' i : ℕ, G ^ i := by
  have hunit_eq : (Units.oneSub G hG : Matrix I I ℝ) = 1 - G := rfl
  have hinv : (1 - G)⁻¹ = ↑(Units.oneSub G hG)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [← hunit_eq, Units.mul_inv]
  exact hinv

private lemma linfty_opNorm_pow_le (G : Matrix I I ℝ) (i : ℕ) : ‖G ^ i‖ ≤ ‖G‖ ^ i := by
  cases i with
  | zero =>
    rw [pow_zero, pow_zero, ← Matrix.diagonal_one, Matrix.linfty_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num
  | succ n =>
    exact norm_pow_le' G (Nat.succ_pos n)

/-- **Neumann series `L∞` operator norm bound**: when `‖G‖ < 1`, `‖(1 - G)⁻¹‖ ≤ (1 - ‖G‖)⁻¹`. -/
theorem linfty_opNorm_inv_one_sub_le {G : Matrix I I ℝ} (hG : ‖G‖ < 1) :
    ‖(1 - G)⁻¹‖ ≤ (1 - ‖G‖)⁻¹ := by
  rw [inv_one_sub_eq_tsum_pow hG]
  have hnn : 0 ≤ ‖G‖ := norm_nonneg G
  have hgeom : Summable fun i : ℕ ↦ ‖G‖ ^ i := summable_geometric_of_lt_one hnn hG
  have hsumm : Summable fun i : ℕ ↦ ‖G ^ i‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (linfty_opNorm_pow_le G) hgeom
  calc
    ‖∑' i : ℕ, G ^ i‖ ≤ ∑' i : ℕ, ‖G ^ i‖ := norm_tsum_le_tsum_norm hsumm
    _ ≤ ∑' i : ℕ, ‖G‖ ^ i := hsumm.tsum_le_tsum (linfty_opNorm_pow_le G) hgeom
    _ = (1 - ‖G‖)⁻¹ := tsum_geometric_of_lt_one hnn hG

/-- Factoring `A = M * (1 - G)` for a matrix splitting `A = M - N` with `G = M⁻¹ * N`. -/
theorem eq_mul_one_sub_splittingIterMatrix {A M N : Matrix I I ℝ}
    (hsplit : A.IsMatrixSplitting M N) :
    A = M * (1 - Matrix.splittingIterMatrix M N) := by
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hsplit.isUnit
  rw [Matrix.one_sub_splittingIterMatrix hsplit, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv M hMdet, Matrix.one_mul]

/-- If `A = M - N` is a nonsingular matrix splitting whose iteration matrix `G = M⁻¹ * N`
satisfies `‖G‖ < 1`, then `A` is invertible (`IsUnit A`). -/
theorem isUnit_of_isMatrixSplitting_of_linfty_opNorm_lt_one {A M N : Matrix I I ℝ}
    (hsplit : A.IsMatrixSplitting M N) (hG : ‖Matrix.splittingIterMatrix M N‖ < 1) :
    IsUnit A := by
  rw [eq_mul_one_sub_splittingIterMatrix hsplit]
  exact hsplit.isUnit.mul (isUnit_one_sub_of_linfty_opNorm_lt_one hG)

/-- Identity `A⁻¹ = (1 - G)⁻¹ * M⁻¹` for a convergent matrix splitting `A = M - N`. -/
theorem inv_eq_inv_one_sub_mul_inv {A M N : Matrix I I ℝ}
    (hsplit : A.IsMatrixSplitting M N) (hG : ‖Matrix.splittingIterMatrix M N‖ < 1) :
    A⁻¹ = (1 - Matrix.splittingIterMatrix M N)⁻¹ * M⁻¹ := by
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hsplit.isUnit
  have h1Gdet : IsUnit (1 - Matrix.splittingIterMatrix M N).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_linfty_opNorm_lt_one hG)
  apply Matrix.inv_eq_right_inv
  conv_lhs => rw [eq_mul_one_sub_splittingIterMatrix hsplit]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 - Matrix.splittingIterMatrix M N),
    Matrix.mul_nonsing_inv _ h1Gdet, Matrix.one_mul, Matrix.mul_nonsing_inv M hMdet]

end NeumannSeries

/-! ### Stationary Error Recurrence and Residue Bounds (Equations (3)–(6), (8), Lemma 2) -/

section ResidueBounds

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Exact error recurrence `s^{(k+1)} = G *ᵥ s^{(k)}` where `s^{(k)} = x^{(k)} - A⁻¹ *ᵥ b`. -/
theorem residue_succ_eq_mulVec {A M N : Matrix I I ℝ} (hsplit : A.IsMatrixSplitting M N)
    (hG : ‖Matrix.splittingIterMatrix M N‖ < 1) (b : I → ℝ) {x x_next : I → ℝ}
    (hstep : x_next = Matrix.splittingStep M N b x) :
    x_next - A⁻¹ *ᵥ b = Matrix.splittingIterMatrix M N *ᵥ (x - A⁻¹ *ᵥ b) := by
  have hA : IsUnit A := isUnit_of_isMatrixSplitting_of_linfty_opNorm_lt_one hsplit hG
  rw [hstep]
  conv_lhs =>
    rw [← Matrix.splittingStep_inv_mulVec hsplit hA b,
      Matrix.splittingStep_eq_splittingIterMatrix_mulVec_add,
      Matrix.splittingStep_eq_splittingIterMatrix_mulVec_add]
  rw [add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]

/-- **Equation (5)**: one-step residue norm contraction `‖s^{(k+1)}‖ ≤ ‖G‖ * ‖s^{(k)}‖`. -/
theorem norm_residue_succ_le_mul {A M N : Matrix I I ℝ} (hsplit : A.IsMatrixSplitting M N)
    (hG : ‖Matrix.splittingIterMatrix M N‖ < 1) (b : I → ℝ) {x x_next : I → ℝ}
    (hstep : x_next = Matrix.splittingStep M N b x) :
    ‖x_next - A⁻¹ *ᵥ b‖ ≤ ‖Matrix.splittingIterMatrix M N‖ * ‖x - A⁻¹ *ᵥ b‖ := by
  rw [residue_succ_eq_mulVec hsplit hG b hstep]
  exact Matrix.linfty_opNorm_mulVec _ _

/-- **Equation (8)**: multi-step residue norm contraction
`‖s^{(kHat + m)}‖ ≤ ‖G‖ ^ m * ‖s^{(kHat)}‖` for any stationary iterate sequence `x`. -/
theorem norm_residue_add_le_pow_mul {A M N : Matrix I I ℝ} (hsplit : A.IsMatrixSplitting M N)
    (hG : ‖Matrix.splittingIterMatrix M N‖ < 1) (b : I → ℝ) (x : ℕ → I → ℝ)
    (hx : ∀ k, x (k + 1) = Matrix.splittingStep M N b (x k)) (kHat m : ℕ) :
    ‖x (kHat + m) - A⁻¹ *ᵥ b‖ ≤
      ‖Matrix.splittingIterMatrix M N‖ ^ m * ‖x kHat - A⁻¹ *ᵥ b‖ := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [← Nat.add_assoc, pow_succ', mul_assoc]
    exact (norm_residue_succ_le_mul hsplit hG b (hx (kHat + m))).trans
      (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

/-- Algebraic identity `(1 - G) *ᵥ (x - A⁻¹ *ᵥ b) = x - Matrix.splittingStep M N b x`. -/
theorem one_sub_splittingIterMatrix_mulVec_residue {A M N : Matrix I I ℝ}
    (hsplit : A.IsMatrixSplitting M N) (hG : ‖Matrix.splittingIterMatrix M N‖ < 1)
    (b x : I → ℝ) :
    (1 - Matrix.splittingIterMatrix M N) *ᵥ (x - A⁻¹ *ᵥ b) =
      x - Matrix.splittingStep M N b x := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec,
    ← residue_succ_eq_mulVec hsplit hG b (rfl : Matrix.splittingStep M N b x = _)]
  abel

/-- **Equation (3)**: Neumann series bound on the current residue in terms of the step difference:
`‖s^{(k)}‖ ≤ (1 - ‖G‖)⁻¹ * ‖x^{(k)} - x^{(k+1)}‖`. -/
theorem norm_residue_le_of_step_sub {A M N : Matrix I I ℝ} (hsplit : A.IsMatrixSplitting M N)
    (hG : ‖Matrix.splittingIterMatrix M N‖ < 1) (b : I → ℝ) {x x_next : I → ℝ}
    (hstep : x_next = Matrix.splittingStep M N b x) :
    ‖x - A⁻¹ *ᵥ b‖ ≤ (1 - ‖Matrix.splittingIterMatrix M N‖)⁻¹ * ‖x - x_next‖ := by
  set G := Matrix.splittingIterMatrix M N
  have h1Gdet : IsUnit (1 - G).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_linfty_opNorm_lt_one hG)
  have hres : x - A⁻¹ *ᵥ b = (1 - G)⁻¹ *ᵥ (x - x_next) := by
    rw [hstep, ← one_sub_splittingIterMatrix_mulVec_residue hsplit hG b x,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h1Gdet, Matrix.one_mulVec]
  rw [hres]
  calc
    ‖(1 - G)⁻¹ *ᵥ (x - x_next)‖ ≤ ‖(1 - G)⁻¹‖ * ‖x - x_next‖ :=
      Matrix.linfty_opNorm_mulVec _ _
    _ ≤ (1 - ‖G‖)⁻¹ * ‖x - x_next‖ :=
      mul_le_mul_of_nonneg_right (linfty_opNorm_inv_one_sub_le hG) (norm_nonneg _)

omit [DecidableEq I] in
/-- **Equation (4) vector `L∞` bound**: if every coordinate `i : I` of `x` and `x_next` is
represented by a radix-`r` signed-digit word sharing at least `D` identical MSDs, then
`‖x - x_next‖ < 2 * r ^ (-D)`. -/
theorem norm_sub_lt_two_mul_zpow_of_agreeing_msds {r D : ℕ} (hr : 2 ≤ r) {L₀ L₁ : I → ℕ}
    (hDL₀ : ∀ i, D ≤ L₀ i) (hDL₁ : ∀ i, D ≤ L₁ i)
    (w₀ : ∀ i, SignedDigitWord r (L₀ i)) (w₁ : ∀ i, SignedDigitWord r (L₁ i))
    {x x_next : I → ℝ} (hx₀ : ∀ i, x i = (w₀ i).val) (hx₁ : ∀ i, x_next i = (w₁ i).val)
    (hagree : ∀ i, ∀ d ∈ Finset.Icc 1 D, (w₀ i).msd d = (w₁ i).msd d) :
    ‖x - x_next‖ < 2 * (r : ℝ) ^ (-(D : ℤ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hrhs_pos : 0 < 2 * (r : ℝ) ^ (-(D : ℤ)) := by positivity
  rw [pi_norm_lt_iff hrhs_pos]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, hx₀ i, hx₁ i]
  exact SignedDigitWord.abs_val_sub_lt_two_mul_zpow hr (hDL₀ i) (hDL₁ i) (w₀ i) (w₁ i) (hagree i)

/-- **Lemma 2 (universal non-strict form)**: if consecutive
stationary iterates `x` and `x_next = splittingStep M N b x` share `D` identical MSDs on every
coordinate, then `‖x_next - A⁻¹ *ᵥ b‖ ≤ (2 * ‖G‖ / (1 - ‖G‖)) * r ^ (-D)` for all `‖G‖ < 1`
(including `G = 0`). -/
theorem norm_residue_succ_le_of_agreeing_msds {A M N : Matrix I I ℝ}
    (hsplit : A.IsMatrixSplitting M N) (hG : ‖Matrix.splittingIterMatrix M N‖ < 1)
    {r D : ℕ} (hr : 2 ≤ r) {L₀ L₁ : I → ℕ} (hDL₀ : ∀ i, D ≤ L₀ i) (hDL₁ : ∀ i, D ≤ L₁ i)
    (w₀ : ∀ i, SignedDigitWord r (L₀ i)) (w₁ : ∀ i, SignedDigitWord r (L₁ i))
    (b x x_next : I → ℝ) (hstep : x_next = Matrix.splittingStep M N b x)
    (hx₀ : ∀ i, x i = (w₀ i).val) (hx₁ : ∀ i, x_next i = (w₁ i).val)
    (hagree : ∀ i, ∀ d ∈ Finset.Icc 1 D, (w₀ i).msd d = (w₁ i).msd d) :
    ‖x_next - A⁻¹ *ᵥ b‖ ≤
      (2 * ‖Matrix.splittingIterMatrix M N‖ / (1 - ‖Matrix.splittingIterMatrix M N‖)) *
        (r : ℝ) ^ (-(D : ℤ)) := by
  set G := Matrix.splittingIterMatrix M N
  have h1 : ‖x_next - A⁻¹ *ᵥ b‖ ≤ ‖G‖ * ‖x - A⁻¹ *ᵥ b‖ :=
    norm_residue_succ_le_mul hsplit hG b hstep
  have h2 : ‖x - A⁻¹ *ᵥ b‖ ≤ (1 - ‖G‖)⁻¹ * ‖x - x_next‖ :=
    norm_residue_le_of_step_sub hsplit hG b hstep
  have h3 : ‖x - x_next‖ ≤ 2 * (r : ℝ) ^ (-(D : ℤ)) :=
    (norm_sub_lt_two_mul_zpow_of_agreeing_msds hr hDL₀ hDL₁ w₀ w₁ hx₀ hx₁ hagree).le
  have hG_nn : 0 ≤ ‖G‖ := norm_nonneg G
  have h1G_pos : 0 < 1 - ‖G‖ := sub_pos.mpr hG
  calc
    ‖x_next - A⁻¹ *ᵥ b‖ ≤ ‖G‖ * ‖x - A⁻¹ *ᵥ b‖ := h1
    _ ≤ ‖G‖ * ((1 - ‖G‖)⁻¹ * ‖x - x_next‖) := mul_le_mul_of_nonneg_left h2 hG_nn
    _ ≤ ‖G‖ * ((1 - ‖G‖)⁻¹ * (2 * (r : ℝ) ^ (-(D : ℤ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr h1G_pos.le)) hG_nn
    _ = (2 * ‖G‖ / (1 - ‖G‖)) * (r : ℝ) ^ (-(D : ℤ)) := by ring

/-- **Lemma 2 (strict form for `G ≠ 0`)**: when `0 < ‖G‖ < 1` and
consecutive stationary iterates `x` and `x_next` share `D` identical MSDs on every coordinate,
`‖x_next - A⁻¹ *ᵥ b‖ < (2 * ‖G‖ / (1 - ‖G‖)) * r ^ (-D)`. -/
theorem norm_residue_succ_lt_of_agreeing_msds {A M N : Matrix I I ℝ}
    (hsplit : A.IsMatrixSplitting M N) (hG_pos : 0 < ‖Matrix.splittingIterMatrix M N‖)
    (hG : ‖Matrix.splittingIterMatrix M N‖ < 1)
    {r D : ℕ} (hr : 2 ≤ r) {L₀ L₁ : I → ℕ} (hDL₀ : ∀ i, D ≤ L₀ i) (hDL₁ : ∀ i, D ≤ L₁ i)
    (w₀ : ∀ i, SignedDigitWord r (L₀ i)) (w₁ : ∀ i, SignedDigitWord r (L₁ i))
    (b x x_next : I → ℝ) (hstep : x_next = Matrix.splittingStep M N b x)
    (hx₀ : ∀ i, x i = (w₀ i).val) (hx₁ : ∀ i, x_next i = (w₁ i).val)
    (hagree : ∀ i, ∀ d ∈ Finset.Icc 1 D, (w₀ i).msd d = (w₁ i).msd d) :
    ‖x_next - A⁻¹ *ᵥ b‖ <
      (2 * ‖Matrix.splittingIterMatrix M N‖ / (1 - ‖Matrix.splittingIterMatrix M N‖)) *
        (r : ℝ) ^ (-(D : ℤ)) := by
  set G := Matrix.splittingIterMatrix M N
  have h1 : ‖x_next - A⁻¹ *ᵥ b‖ ≤ ‖G‖ * ‖x - A⁻¹ *ᵥ b‖ :=
    norm_residue_succ_le_mul hsplit hG b hstep
  have h2 : ‖x - A⁻¹ *ᵥ b‖ ≤ (1 - ‖G‖)⁻¹ * ‖x - x_next‖ :=
    norm_residue_le_of_step_sub hsplit hG b hstep
  have h3 : ‖x - x_next‖ < 2 * (r : ℝ) ^ (-(D : ℤ)) :=
    norm_sub_lt_two_mul_zpow_of_agreeing_msds hr hDL₀ hDL₁ w₀ w₁ hx₀ hx₁ hagree
  have h1G_pos : 0 < 1 - ‖G‖ := sub_pos.mpr hG
  calc
    ‖x_next - A⁻¹ *ᵥ b‖ ≤ ‖G‖ * ‖x - A⁻¹ *ᵥ b‖ := h1
    _ ≤ ‖G‖ * ((1 - ‖G‖)⁻¹ * ‖x - x_next‖) := mul_le_mul_of_nonneg_left h2 hG_pos.le
    _ < ‖G‖ * ((1 - ‖G‖)⁻¹ * (2 * (r : ℝ) ^ (-(D : ℤ)))) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h3 (inv_pos.mpr h1G_pos)) hG_pos
    _ = (2 * ‖G‖ / (1 - ‖G‖)) * (r : ℝ) ^ (-(D : ℤ)) := by ring

end ResidueBounds

end Papers.arxiv_2006_09427
