module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salihah Alwadani, Heinz H. Bauschke, Julian
   P. Revalski, Xianfu Wang, "The difference vectors for convex sets and a resolution of the
   geometry conjecture", arXiv:2012.04784, https://arxiv.org/abs/2012.04784. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04784.GeometryConjecture
public import PaperLib.Optimization.MonotoneOperator.KroneckerProduct
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis

/-!
# Matrix Representation and Spectral Analysis for the Banach Contraction Method

Matrix representations, Gram matrices, spectral orthogonal decompositions, eigenvalues with
multiplicities, and exact operator norms of `(1 / 2) • 1 - bT m X` for `m ∈ {2, 3, 4, 5, 6}`
from Section 6 of Alwadani, Bauschke, Revalski, and Wang, *The difference vectors for convex sets
and a resolution of the geometry conjecture* (`arXiv:2012.04784`), under standard Lean axioms.

## Main declarations

Unless prefixed, all declarations live in `namespace Papers.arxiv_2012_04784`:
- `circShiftMat`, `skewDispMat`, `halfIdSubTMat`, `halfIdSubTGramMat`, `bR_eq_kroneckerActCLM`,
  `bT_eq_kroneckerActCLM`, `half_id_sub_bT_eq_kroneckerActCLM`, `norm_sq_half_id_sub_bT_apply`:
  matrix representation of the circular shift and displacement operators.
- `halfIdSubTGramMat_two_eq`, `halfIdSubTGramMat_three_eq`, `halfIdSubTGramMat_four_eq`,
  `halfIdSubTGramMat_five_eq`, `halfIdSubTGramMat_six_eq`: explicit Gram matrices.
- `halfIdSubTGramMat_three_spectral_decomp`, `halfIdSubTGramMat_four_spectral_decomp`,
  `halfIdSubTGramMat_five_spectral_decomp`, `halfIdSubTGramMat_six_spectral_decomp`: spectral
  orthogonal decompositions.
- `halfIdSubTGramMat_two_charpoly`, `halfIdSubTGramMat_two_eigenvalues`,
  `halfIdSubTGramMat_three_eigenvalues`, `halfIdSubTGramMat_four_eigenvalues`,
  `halfIdSubTGramMat_five_eigenvalues`, `halfIdSubTGramMat_six_eigenvalues`: characteristic
  polynomials, eigenvalues with multiplicities, and spectra.
- `norm_half_id_sub_bT_two_le`, `norm_half_id_sub_bT_two_eq`,
  `norm_half_id_sub_bT_three_le`, `norm_half_id_sub_bT_three_eq`,
  `norm_half_id_sub_bT_four_le`, `norm_half_id_sub_bT_four_eq`,
  `norm_half_id_sub_bT_five_le`, `norm_half_id_sub_bT_five_eq`,
  `norm_half_id_sub_bT_six_le`, `norm_half_id_sub_bT_six_eq`: operator-norm bounds and exact
  operator norms for `m ∈ {2, 3, 4, 5, 6}`.

## Source correspondence

- `finalandarxiv.tex`: Section 6, including
  the Gram matrix and spectral data summarized in .

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2012_04784

open Filter Set Topology
open scoped Fin.NatCast InnerProductSpace Matrix MonotoneOperator NNReal Pointwise

section MatrixRepresentation

section KroneckerHelpers

variable {m : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma kroneckerActCLM_one :
    MonotoneOperator.kroneckerActCLM (H := X) (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  ext x i; simp

private lemma kroneckerActCLM_mul (M N : Matrix (Fin m) (Fin m) ℝ) :
    MonotoneOperator.kroneckerActCLM (H := X) (M * N) =
      MonotoneOperator.kroneckerActCLM M * MonotoneOperator.kroneckerActCLM N := by
  ext x i; simp [MonotoneOperator.kroneckerActLp_mul]

private lemma kroneckerActCLM_pow (M : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    MonotoneOperator.kroneckerActCLM (H := X) (M ^ k) =
      MonotoneOperator.kroneckerActCLM M ^ k := by
  induction k with
  | zero => simp [kroneckerActCLM_one]
  | succ k ih => rw [pow_succ, pow_succ, kroneckerActCLM_mul, ih]

private lemma kroneckerActCLM_add (M N : Matrix (Fin m) (Fin m) ℝ) :
    MonotoneOperator.kroneckerActCLM (H := X) (M + N) =
      MonotoneOperator.kroneckerActCLM M + MonotoneOperator.kroneckerActCLM N := by
  ext x i; simp [add_smul, Finset.sum_add_distrib]

private lemma kroneckerActCLM_sub (M N : Matrix (Fin m) (Fin m) ℝ) :
    MonotoneOperator.kroneckerActCLM (H := X) (M - N) =
      MonotoneOperator.kroneckerActCLM M - MonotoneOperator.kroneckerActCLM N := by
  ext x i; simp [sub_smul, Finset.sum_sub_distrib]

private lemma kroneckerActCLM_smul (c : ℝ) (M : Matrix (Fin m) (Fin m) ℝ) :
    MonotoneOperator.kroneckerActCLM (H := X) (c • M) =
      c • MonotoneOperator.kroneckerActCLM M := by
  ext x i; simp [mul_smul, Finset.smul_sum]

private lemma kroneckerActCLM_sum {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Fin m) (Fin m) ℝ) :
    MonotoneOperator.kroneckerActCLM (H := X) (∑ k ∈ s, M k) =
      ∑ k ∈ s, MonotoneOperator.kroneckerActCLM (H := X) (M k) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext x i; simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, kroneckerActCLM_add, ih]

end KroneckerHelpers

variable (m : ℕ) [NeZero m]

/-- The `m × m` circular right-shift matrix with `(i, j)` entry `1` if `i - 1 = j` and `0`
otherwise. -/
def circShiftMat : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j : Fin m ↦ if i - 1 = j then (1 : ℝ) else 0

/-- Definitional unfolding of `circShiftMat`. -/
theorem circShiftMat_def :
    circShiftMat m = Matrix.of fun i j : Fin m ↦ if i - 1 = j then (1 : ℝ) else 0 := by rfl

/-- Entrywise evaluation of `circShiftMat`. -/
@[simp, grind =]
theorem circShiftMat_apply (i j : Fin m) :
    circShiftMat m i j = if i - 1 = j then (1 : ℝ) else 0 := by rfl

/-- Entrywise formula for powers of `circShiftMat`. -/
theorem circShiftMat_pow_apply (k : ℕ) (i j : Fin m) :
    (circShiftMat m ^ k) i j = if i - (k : Fin m) = j then (1 : ℝ) else 0 := by
  induction k generalizing i j with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      have hterm : ∀ l : Fin m, (circShiftMat m ^ k) i l * circShiftMat m l j =
          if l = i - (k : Fin m) then (if (i - (k : Fin m)) - 1 = j then 1 else 0) else 0 :=
        fun l ↦ by
          rw [ih i l, circShiftMat_apply]
          by_cases hl : l = i - (k : Fin m)
          · subst hl; simp
          · simp [hl, Ne.symm hl]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub]

/-- `circShiftMat m ^ m = 1`. -/
theorem circShiftMat_pow_self : circShiftMat m ^ m = 1 := by
  ext i j; rw [circShiftMat_pow_apply, Fin.natCast_self, sub_zero, Matrix.one_apply]

/-- Transpose of a power of `circShiftMat`: `(R^k)ᵀ = R^(m - k)` for `k ≤ m`. -/
theorem circShiftMat_pow_transpose {k : ℕ} (hk : k ≤ m) :
    (circShiftMat m ^ k)ᵀ = circShiftMat m ^ (m - k) := by
  ext i j; rw [Matrix.transpose_apply, circShiftMat_pow_apply, circShiftMat_pow_apply]
  have hcast : ((m - k : ℕ) : Fin m) = -(k : Fin m) := by
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, Nat.sub_add_cancel hk, Fin.natCast_self]
  rw [hcast, sub_neg_eq_add]
  simp only [show j - (k : Fin m) = i ↔ i + (k : Fin m) = j from
    ⟨fun h ↦ by rw [← h, sub_add_cancel], fun h ↦ by rw [← h, add_sub_cancel_right]⟩]

/-- Vector multiplication by `(circShiftMat m) ^ k` shifts indices by `k`. -/
theorem circShiftMat_pow_mulVec (k : ℕ) (v : Fin m → ℝ) (i : Fin m) :
    ((circShiftMat m ^ k) *ᵥ v) i = v (i - (k : Fin m)) := by
  simp [Matrix.mulVec, dotProduct, circShiftMat_pow_apply]

private lemma circShiftMat_pow_eq_mod (k : ℕ) :
    circShiftMat m ^ k = circShiftMat m ^ (k % m) := by
  conv_lhs => rw [← Nat.div_add_mod k m]
  rw [pow_add, pow_mul, circShiftMat_pow_self, one_pow, one_mul]

private lemma circShiftMat_pow_mul_pow (a b : ℕ) :
    circShiftMat m ^ a * circShiftMat m ^ b = circShiftMat m ^ ((a + b) % m) := by
  rw [← pow_add, circShiftMat_pow_eq_mod]

private lemma circShiftMat_mul_pow (b : ℕ) :
    circShiftMat m * circShiftMat m ^ b = circShiftMat m ^ ((1 + b) % m) := by
  rw [← pow_succ', add_comm, circShiftMat_pow_eq_mod]

private lemma circShiftMat_pow_mul (a : ℕ) :
    circShiftMat m ^ a * circShiftMat m = circShiftMat m ^ ((a + 1) % m) := by
  rw [← pow_succ, circShiftMat_pow_eq_mod]

private lemma circShiftMat_mul_self :
    circShiftMat m * circShiftMat m = circShiftMat m ^ (2 % m) := by
  rw [← pow_two, circShiftMat_pow_eq_mod]

private lemma circShiftMat_mulVec_apply (v : Fin m → ℝ) (i : Fin m) :
    (circShiftMat m *ᵥ v) i = v (i - 1) := by simpa using circShiftMat_pow_mulVec m 1 v i

/-- The `m × m` skew-symmetric displacement matrix representing `bT m X`. -/
noncomputable def skewDispMat : Matrix (Fin m) (Fin m) ℝ :=
  ((2 * (m : ℝ))⁻¹) • ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) - 2 * (k : ℝ)) • circShiftMat m ^ k

/-- Definitional unfolding of `skewDispMat`. -/
theorem skewDispMat_def :
    skewDispMat m = ((2 * (m : ℝ))⁻¹) •
      ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) - 2 * (k : ℝ)) • circShiftMat m ^ k := by rfl

/-- The `m × m` matrix `(1 / 2) • 1 - skewDispMat m` representing `(1 / 2) • 1 - bT m X`. -/
noncomputable def halfIdSubTMat : Matrix (Fin m) (Fin m) ℝ := (1 / 2 : ℝ) • 1 - skewDispMat m

/-- Definitional unfolding of `halfIdSubTMat`. -/
theorem halfIdSubTMat_def : halfIdSubTMat m = (1 / 2 : ℝ) • 1 - skewDispMat m := by rfl

/-- The symmetric Gram matrix `((1/2)•1 - T_m)ᵀ * ((1/2)•1 - T_m)` from Table 1. -/
noncomputable def halfIdSubTGramMat : Matrix (Fin m) (Fin m) ℝ :=
  (halfIdSubTMat m)ᵀ * halfIdSubTMat m

/-- Definitional unfolding of `halfIdSubTGramMat`. -/
theorem halfIdSubTGramMat_def :
    halfIdSubTGramMat m = (halfIdSubTMat m)ᵀ * halfIdSubTMat m := by rfl

/-- `halfIdSubTGramMat m` is Hermitian (symmetric). -/
theorem isHermitian_halfIdSubTGramMat : (halfIdSubTGramMat m).IsHermitian := by
  rw [halfIdSubTGramMat_def, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-- `halfIdSubTGramMat m` is positive semidefinite. -/
theorem posSemidef_halfIdSubTGramMat : (halfIdSubTGramMat m).PosSemidef := by
  rw [halfIdSubTGramMat_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self (halfIdSubTMat m)

private lemma skewDispMat_transpose : (skewDispMat m)ᵀ = -skewDispMat m := by
  rw [skewDispMat_def, Matrix.transpose_smul, Matrix.transpose_sum]
  conv_rhs => rw [← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ m - k)
    (fun k hk ↦ Finset.mem_Ico.mpr <| by rw [Finset.mem_Ico] at hk; omega)
    (fun a ha b hb hab ↦ by rw [Finset.mem_Ico] at ha hb; omega)
    (fun k hk ↦ ⟨m - k, Finset.mem_Ico.mpr <| by rw [Finset.mem_Ico] at hk; omega,
      by rw [Finset.mem_Ico] at hk; omega⟩) fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  rw [Matrix.transpose_smul, circShiftMat_pow_transpose m hk.2.le, ← neg_smul,
    Nat.cast_sub hk.2.le]
  congr 1; ring

private lemma halfIdSubTGramMat_eq_quarter_sub_sq :
    halfIdSubTGramMat m = (1 / 4 : ℝ) • 1 - skewDispMat m * skewDispMat m := by
  rw [halfIdSubTGramMat_def, halfIdSubTMat_def, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one, skewDispMat_transpose, sub_neg_eq_add]
  simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module

/-- `bR m X` equals the Kronecker action of `circShiftMat m`. -/
theorem bR_eq_kroneckerActCLM (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    bR m X = MonotoneOperator.kroneckerActCLM (circShiftMat m) := by
  ext x i
  rw [bR_apply, MonotoneOperator.kroneckerActCLM_apply, MonotoneOperator.kroneckerActLp_apply]
  have hsum : (∑ j : Fin m, circShiftMat m i j • x j) =
      ∑ j : Fin m, (if j = i - 1 then x (i - 1) else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [circShiftMat_apply]; by_cases hj : j = i - 1; · subst hj; simp
      · simp [hj, Ne.symm hj]
  rw [hsum]; simp

/-- `bT m X` equals the Kronecker action of `skewDispMat m`. -/
theorem bT_eq_kroneckerActCLM (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    bT m X = MonotoneOperator.kroneckerActCLM (skewDispMat m) := by
  rw [bT_def, MonotoneOperator.skewDispOp_def, skewDispMat_def, kroneckerActCLM_smul,
    kroneckerActCLM_sum, bR_eq_kroneckerActCLM]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [kroneckerActCLM_smul, kroneckerActCLM_pow]

/-- `(1 / 2) • 1 - bT m X` equals the Kronecker action of `halfIdSubTMat m`. -/
theorem half_id_sub_bT_eq_kroneckerActCLM (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] :
    (1 / 2 : ℝ) •
        (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) - bT m X =
      MonotoneOperator.kroneckerActCLM (halfIdSubTMat m) := by
  rw [halfIdSubTMat_def, kroneckerActCLM_sub, kroneckerActCLM_smul, kroneckerActCLM_one,
    bT_eq_kroneckerActCLM]

/-- Squared norm formula via the Gram Kronecker quadratic form. -/
theorem norm_sq_half_id_sub_bT_apply (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (x : PiLp 2 (fun _ : Fin m ↦ X)) :
    ‖((1 / 2 : ℝ) •
          (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) -
        bT m X) x‖ ^ 2 =
      MonotoneOperator.kroneckerQuadForm (halfIdSubTGramMat m) (WithLp.ofLp x) := by
  rw [half_id_sub_bT_eq_kroneckerActCLM, halfIdSubTGramMat_def,
    MonotoneOperator.kroneckerQuadForm_transpose_mul_self, PiLp.norm_sq_eq_of_L2]; rfl

end MatrixRepresentation

section SpectralHelpers

private lemma opNorm_half_id_sub_bT_le_sqrt_of_posSemidef_sub {m : ℕ} [NeZero m]
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {c : ℝ} (hc : 0 ≤ c)
    (hpsd : (c • (1 : Matrix (Fin m) (Fin m) ℝ) - halfIdSubTGramMat m).PosSemidef) :
    ‖(1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) -
        bT m X‖ ≤ Real.sqrt c := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg c) fun x ↦
    le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg x))
  rw [norm_sq_half_id_sub_bT_apply, mul_pow, Real.sq_sqrt hc, PiLp.norm_sq_eq_of_L2]
  simpa [MonotoneOperator.kroneckerQuadForm_smul_matrix, MonotoneOperator.kroneckerQuadForm_one]
    using MonotoneOperator.kroneckerQuadForm_le_of_posSemidef_sub hpsd (WithLp.ofLp x)

private lemma sqrt_le_opNorm_half_id_sub_bT_of_eigenvector {m : ℕ} [NeZero m]
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [Nontrivial X]
    {c : ℝ} (hc : 0 ≤ c) {w : Fin m → ℝ} (hw0 : w 0 ≠ 0)
    (heig : halfIdSubTGramMat m *ᵥ w = c • w) :
    Real.sqrt c ≤
      ‖(1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) -
        bT m X‖ := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  let u : X := ‖x₀‖⁻¹ • x₀
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]
  let z : PiLp 2 (fun _ : Fin m ↦ X) := WithLp.toLp 2 (fun i : Fin m ↦ w i • u)
  have hz_norm_sq : ‖z‖ ^ 2 = ∑ i : Fin m, (w i) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change ‖w i • u‖ ^ 2 = (w i) ^ 2; rw [norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs]
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr fun hz0 ↦ hw0 <| by
    have h0 : w 0 • u = 0 := by
      simpa [z] using congr_fun (congrArg WithLp.ofLp hz0) 0
    exact (smul_eq_zero.mp h0).resolve_right (norm_ne_zero_iff.mp (by rw [hu]; norm_num))
  have hquad_eq : MonotoneOperator.kroneckerQuadForm (halfIdSubTGramMat m) (WithLp.ofLp z) =
      w ⬝ᵥ (halfIdSubTGramMat m *ᵥ w) := by
    rw [MonotoneOperator.kroneckerQuadForm_eq_sum_sum, dotProduct]
    simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change halfIdSubTGramMat m i j * ⟪w j • u, w i • u⟫_ℝ = _
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow,
      mul_one]; ring
  have hsq :
      ‖((1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) -
          bT m X) z‖ ^ 2 = (Real.sqrt c * ‖z‖) ^ 2 := by
    rw [norm_sq_half_id_sub_bT_apply, hquad_eq, heig, dotProduct,
      Finset.sum_congr rfl fun i _ ↦ show w i * (c • w) i = c * (w i) ^ 2 by
        simp [Pi.smul_apply, smul_eq_mul]; ring,
      ← Finset.mul_sum, ← hz_norm_sq, mul_pow, Real.sq_sqrt hc]
  have hle := ContinuousLinearMap.le_opNorm
    ((1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) -
      bT m X) z
  rw [(sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg z))).mp hsq] at hle
  exact le_of_mul_le_mul_right hle hz_pos

private lemma posSemidef_of_transpose_eq_self_mul_self {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} (hT : Pᵀ = P) (hsq : P * P = P) : P.PosSemidef := by
  rw [show P = Pᴴ * P by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hT, hsq]]
  exact Matrix.posSemidef_conjTranspose_mul_self P

private lemma trace_circShiftMat_pow_eq_zero {m : ℕ} [NeZero m] {k : ℕ}
    (hk0 : 0 < k) (hkm : k < m) : (circShiftMat m ^ k).trace = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by
    simp [Matrix.diag_apply, circShiftMat_pow_apply, Nat.not_dvd_of_pos_of_lt hk0 hkm]

private lemma rootMultiplicity_prod_X_sub_C {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).rootMultiplicity r =
      (s.filter fun i ↦ f i = r).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hne : (Polynomial.X - Polynomial.C (f a)) *
          ∏ i ∈ s, (Polynomial.X - Polynomial.C (f i)) ≠ 0 :=
        mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
          (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)
      rw [Finset.prod_insert ha, Finset.filter_insert, Polynomial.rootMultiplicity_mul hne,
        Polynomial.rootMultiplicity_X_sub_C, ih]
      by_cases h1 : f a = r
      · simp [h1, ha, add_comm]
      · simp [h1, Ne.symm h1]

private lemma spectral_of_eigenvectorBasis {m : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian)
    {v : Fin m → (Fin m → ℝ)} {μ : Fin m → ℝ}
    (hv : LinearIndependent ℝ v) (heig : ∀ i : Fin m, A *ᵥ v i = μ i • v i) :
    A.charpoly = ∏ i : Fin m, (Polynomial.X - Polynomial.C (μ i)) ∧
      (∀ i : Fin m, Module.End.HasEigenvector (Matrix.toLin' A) (μ i) (v i)) ∧
      (∀ r : ℝ, Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' A) r) =
        (Finset.univ.filter fun i : Fin m ↦ μ i = r).card) ∧
      (∀ r : ℝ, (Finset.univ.filter fun i : Fin m ↦ hA.eigenvalues i = r).card =
        (Finset.univ.filter fun i : Fin m ↦ μ i = r).card) ∧
      spectrum ℝ A = Set.range μ := by
  classical
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne m))
  let b : Module.Basis (Fin m) ℝ (Fin m → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hv (by simp)
  have hb_eig : ∀ i : Fin m, Matrix.toLin' A (b i) = μ i • b i := fun i ↦ by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.toLin'_apply, heig i]
  have htoMat : LinearMap.toMatrix b b (Matrix.toLin' A) = Matrix.diagonal μ := by
    ext i j
    rw [LinearMap.toMatrix_apply, hb_eig j, map_smul, Finsupp.smul_apply, b.repr_self,
      Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hchar : A.charpoly = ∏ i : Fin m, (Polynomial.X - Polynomial.C (μ i)) := by
    rw [← Matrix.charpoly_toLin' A, ← LinearMap.charpoly_toMatrix (Matrix.toLin' A) b, htoMat,
      Matrix.charpoly_diagonal]
  have hmult : ∀ r : ℝ, (Finset.univ.filter fun i : Fin m ↦ hA.eigenvalues i = r).card =
      (Finset.univ.filter fun i : Fin m ↦ μ i = r).card := fun r ↦ by
    have h1 := hA.charpoly_eq; simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
    have hrm := congrArg (fun p : Polynomial ℝ ↦ p.rootMultiplicity r) (h1.symm.trans hchar)
    rwa [rootMultiplicity_prod_X_sub_C, rootMultiplicity_prod_X_sub_C] at hrm
  have hex_pos : ∀ (f : Fin m → ℝ) (r : ℝ),
      (∃ i : Fin m, f i = r) ↔ 0 < (Finset.univ.filter fun i : Fin m ↦ f i = r).card :=
    fun f r ↦ ⟨fun ⟨i, hi⟩ ↦ Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩,
      fun h ↦ let ⟨i, hi⟩ := Finset.card_pos.mp h; ⟨i, (Finset.mem_filter.mp hi).2⟩⟩
  refine ⟨hchar, fun i ↦ Module.End.hasEigenvector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mpr (by rw [Matrix.toLin'_apply, heig i]), hv.ne_zero i⟩,
    fun r ↦ by rw [b.finrank_eigenspace_eq_card hb_eig r, Nat.card_eq_fintype_card,
      Fintype.card_subtype], hmult, by
      rw [hA.spectrum_real_eq_range_eigenvalues]; ext r
      simp only [Set.mem_range, hex_pos _ r, hmult r]⟩

private lemma symmSum_transpose {m : ℕ} [NeZero m] {k : ℕ} (hk : k ≤ m) :
    (circShiftMat m ^ k + circShiftMat m ^ (m - k))ᵀ =
      circShiftMat m ^ k + circShiftMat m ^ (m - k) := by
  rw [Matrix.transpose_add, circShiftMat_pow_transpose m hk,
    circShiftMat_pow_transpose m (Nat.sub_le m k), Nat.sub_sub_self hk, add_comm]

private lemma symmSum_trace {m : ℕ} [NeZero m] {k : ℕ} (hk0 : 0 < k) (hkm : k < m) :
    (circShiftMat m ^ k + circShiftMat m ^ (m - k)).trace = 0 := by
  rw [Matrix.trace_add, trace_circShiftMat_pow_eq_zero hk0 hkm,
    trace_circShiftMat_pow_eq_zero (Nat.sub_pos_of_lt hkm) (Nat.sub_lt (Nat.zero_lt_of_lt hkm) hk0),
    add_zero]

private lemma opNorm_half_id_sub_bT_le_of_decomp2 {m : ℕ} [NeZero m]
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {P₀ P₁ : Matrix (Fin m) (Fin m) ℝ} {l₀ l₁ : ℝ}
    (h0T : P₀ᵀ = P₀) (h0sq : P₀ * P₀ = P₀) (hsum : P₀ + P₁ = 1)
    (hdec : halfIdSubTGramMat m = l₀ • P₀ + l₁ • P₁) (hl0 : l₀ ≤ l₁) (hl1 : 0 ≤ l₁) :
    ‖(1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) -
        bT m X‖ ≤ Real.sqrt l₁ :=
  opNorm_half_id_sub_bT_le_sqrt_of_posSemidef_sub hl1 <| by
    rw [show l₁ • (1 : Matrix (Fin m) (Fin m) ℝ) - halfIdSubTGramMat m = (l₁ - l₀) • P₀ by
      rw [hdec, ← hsum]; module]
    exact (posSemidef_of_transpose_eq_self_mul_self h0T h0sq).smul (sub_nonneg.mpr hl0)

private lemma opNorm_half_id_sub_bT_le_of_decomp3 {m : ℕ} [NeZero m]
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {P₀ P₁ P₂ : Matrix (Fin m) (Fin m) ℝ} {l₀ l₁ l₂ : ℝ}
    (h0T : P₀ᵀ = P₀) (h0sq : P₀ * P₀ = P₀) (h2T : P₂ᵀ = P₂) (h2sq : P₂ * P₂ = P₂)
    (hsum : P₀ + P₁ + P₂ = 1) (hdec : halfIdSubTGramMat m = l₀ • P₀ + l₁ • P₁ + l₂ • P₂)
    (hl0 : l₀ ≤ l₁) (hl2 : l₂ ≤ l₁) (hl1 : 0 ≤ l₁) :
    ‖(1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) -
        bT m X‖ ≤ Real.sqrt l₁ :=
  opNorm_half_id_sub_bT_le_sqrt_of_posSemidef_sub hl1 <| by
    rw [show l₁ • (1 : Matrix (Fin m) (Fin m) ℝ) - halfIdSubTGramMat m =
        (l₁ - l₀) • P₀ + (l₁ - l₂) • P₂ by rw [hdec, ← hsum]; module]
    exact ((posSemidef_of_transpose_eq_self_mul_self h0T h0sq).smul (sub_nonneg.mpr hl0)).add
      ((posSemidef_of_transpose_eq_self_mul_self h2T h2sq).smul (sub_nonneg.mpr hl2))

end SpectralHelpers

section TableOne

section CaseTwo

private lemma skewDispMat_two : skewDispMat 2 = 0 := by
  rw [skewDispMat_def, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton]; norm_num

/-- Explicit formula `halfIdSubTGramMat 2 = (1 / 4) • 1` (`tab:table1`, `m = 2`). -/
theorem halfIdSubTGramMat_two_eq :
    halfIdSubTGramMat 2 = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [halfIdSubTGramMat_eq_quarter_sub_sq, skewDispMat_two, mul_zero, sub_zero]

/-- Characteristic polynomial of `halfIdSubTGramMat 2`: `(X - 1/4)^2` (`tab:table1`, `m = 2`). -/
theorem halfIdSubTGramMat_two_charpoly :
    (halfIdSubTGramMat 2).charpoly = (Polynomial.X - Polynomial.C (1 / 4 : ℝ)) ^ 2 := by
  rw [halfIdSubTGramMat_two_eq, show (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal (fun _ : Fin 2 ↦ (1 / 4 : ℝ)) from by
    ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply], Matrix.charpoly_diagonal]
  simp [sq]

/-- Exact eigenvalues with multiplicities and spectrum of `halfIdSubTGramMat 2`
(`1/4` with multiplicity `2`). -/
theorem halfIdSubTGramMat_two_eigenvalues :
    (∀ r : ℝ, (Finset.univ.filter fun i : Fin 2 ↦
        (isHermitian_halfIdSubTGramMat 2).eigenvalues i = r).card =
        if r = 1 / 4 then 2 else 0) ∧
      (∀ r : ℝ, Module.finrank ℝ
        (Module.End.eigenspace (Matrix.toLin' (halfIdSubTGramMat 2)) r) =
          if r = 1 / 4 then 2 else 0) ∧
      spectrum ℝ (halfIdSubTGramMat 2) = {1 / 4} := by
  let μ : Fin 2 → ℝ := fun _ ↦ 1 / 4
  obtain ⟨_, _, hfin, hmult, hspec⟩ := spectral_of_eigenvectorBasis
    (isHermitian_halfIdSubTGramMat 2) (Pi.basisFun ℝ (Fin 2)).linearIndependent fun i ↦ by
      rw [halfIdSubTGramMat_two_eq, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hcard : ∀ r : ℝ, (Finset.univ.filter fun i : Fin 2 ↦ μ i = r).card =
      if r = 1 / 4 then 2 else 0 := fun r ↦ by
    by_cases hr : r = 1 / 4; · subst hr; simp [μ]
    simp only [μ, hr, Ne.symm hr, ↓reduceIte, Finset.filter_false, Finset.card_empty]
  exact ⟨fun r ↦ (hmult r).trans (hcard r), fun r ↦ (hfin r).trans (hcard r),
    by rw [hspec]; ext r; simp⟩

/-- Upper bound `‖(1/2) • 1 - bT 2 X‖ ≤ 1 / 2` for any real inner product space `X`. -/
theorem norm_half_id_sub_bT_two_le (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] :
    ‖(1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin 2 ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin 2 ↦ X)) -
        bT 2 X‖ ≤ 1 / 2 := by
  have h := opNorm_half_id_sub_bT_le_sqrt_of_posSemidef_sub (X := X) (c := 1 / 4) (by norm_num) <|
    by rw [halfIdSubTGramMat_two_eq, sub_self]; exact Matrix.PosSemidef.zero
  rwa [show Real.sqrt (1 / 4 : ℝ) = 1 / 2 from by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h

/-- Exact operator norm `‖(1/2) • 1 - bT 2 X‖ = 1 / 2` when `[Nontrivial X]`
(`tab:table1`, `m = 2`). -/
theorem norm_half_id_sub_bT_two_eq (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [Nontrivial X] :
    ‖(1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin 2 ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin 2 ↦ X)) -
        bT 2 X‖ = 1 / 2 := by
  refine le_antisymm (norm_half_id_sub_bT_two_le X) ?_
  have h := sqrt_le_opNorm_half_id_sub_bT_of_eigenvector (X := X) (c := 1 / 4) (w := ![1, 0])
    (by norm_num) (by simp)
    (by rw [halfIdSubTGramMat_two_eq, Matrix.smul_mulVec, Matrix.one_mulVec])
  rwa [show Real.sqrt (1 / 4 : ℝ) = 1 / 2 from by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h

end CaseTwo

section CaseThree

private lemma skewDispMat_three :
    skewDispMat 3 = (1 / 6 : ℝ) • (circShiftMat 3 - circShiftMat 3 ^ 2) := by
  rw [skewDispMat_def, show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by decide)]
  simp only [pow_one, Nat.cast_ofNat, Nat.cast_one]; module

/-- Explicit formula `halfIdSubTGramMat 3 = (11/36)•1 - (1/36)•R - (1/36)•R²`
(`tab:table1`, `m = 3`). -/
theorem halfIdSubTGramMat_three_eq :
    halfIdSubTGramMat 3 =
      (11 / 36 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
        (1 / 36 : ℝ) • circShiftMat 3 - (1 / 36 : ℝ) • circShiftMat 3 ^ 2 := by
  rw [halfIdSubTGramMat_eq_quarter_sub_sq, skewDispMat_three]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, circShiftMat_pow_mul_pow,
    circShiftMat_mul_pow, circShiftMat_pow_mul, circShiftMat_mul_self,
    Nat.reduceAdd, Nat.reduceMod, pow_zero, pow_one]; module

/-- Spectral orthogonal decomposition `A₃ = (1/4) P₀ + (1/3) P₁` (`tab:table1`, `m = 3`). -/
theorem halfIdSubTGramMat_three_spectral_decomp :
    let P₀ : Matrix (Fin 3) (Fin 3) ℝ :=
      (1 / 3 : ℝ) • (1 + circShiftMat 3 + circShiftMat 3 ^ 2)
    let P₁ : Matrix (Fin 3) (Fin 3) ℝ := 1 - P₀
    P₀ᵀ = P₀ ∧ P₁ᵀ = P₁ ∧ P₀ * P₀ = P₀ ∧ P₁ * P₁ = P₁ ∧ P₀ * P₁ = 0 ∧
      P₀ + P₁ = 1 ∧ P₀.trace = 1 ∧ P₁.trace = 2 ∧
      halfIdSubTGramMat 3 = (1 / 4 : ℝ) • P₀ + (1 / 3 : ℝ) • P₁ := by
  intro P₀ P₁
  let S : Matrix (Fin 3) (Fin 3) ℝ := circShiftMat 3 + circShiftMat 3 ^ 2
  have hP0S : P₀ = (1 / 3 : ℝ) • (1 + S) := by dsimp only [P₀, S]; rw [add_assoc]
  have hP0T : P₀ᵀ = P₀ := by
    rw [hP0S, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one,
      show Sᵀ = S by simpa [S] using symmSum_transpose (m := 3) (k := 1) (by decide)]
  have hP0sq : P₀ * P₀ = P₀ := by
    dsimp only [P₀]; simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one,
      circShiftMat_pow_mul_pow, circShiftMat_mul_pow, circShiftMat_pow_mul, circShiftMat_mul_self,
      Nat.reduceAdd, Nat.reduceMod, pow_zero, pow_one]; module
  have htr0 : P₀.trace = 1 := by
    rw [hP0S, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one,
      show S.trace = 0 by simpa [S] using symmSum_trace (m := 3) (k := 1) (by decide) (by decide)]
    simp [Fintype.card_fin]
  refine ⟨hP0T, by dsimp only [P₁]; rw [Matrix.transpose_sub, Matrix.transpose_one, hP0T], hP0sq,
    by dsimp only [P₁]; simp only [sub_mul, mul_sub, one_mul, mul_one, hP0sq]; abel,
    by dsimp only [P₁]; rw [mul_sub, mul_one, hP0sq, sub_self], by dsimp only [P₁]; abel,
    htr0, by dsimp only [P₁]; rw [Matrix.trace_sub, Matrix.trace_one, htr0, Fintype.card_fin]
             norm_num,
    by rw [halfIdSubTGramMat_three_eq]; dsimp only [P₁, P₀]; module⟩

/-- Characteristic polynomial, eigenvalues with multiplicities (`1/3` twice, `1/4` once),
and spectrum of `halfIdSubTGramMat 3` (`tab:table1`, `m = 3`). -/
theorem halfIdSubTGramMat_three_eigenvalues :
    (halfIdSubTGramMat 3).charpoly =
      (Polynomial.X - Polynomial.C (1 / 4 : ℝ)) * (Polynomial.X - Polynomial.C (1 / 3 : ℝ)) ^ 2 ∧
    (∀ r : ℝ, (Finset.univ.filter fun i : Fin 3 ↦
        (isHermitian_halfIdSubTGramMat 3).eigenvalues i = r).card =
        if r = 1 / 3 then 2 else if r = 1 / 4 then 1 else 0) ∧
    (∀ r : ℝ, Module.finrank ℝ
      (Module.End.eigenspace (Matrix.toLin' (halfIdSubTGramMat 3)) r) =
        if r = 1 / 3 then 2 else if r = 1 / 4 then 1 else 0) ∧
    spectrum ℝ (halfIdSubTGramMat 3) = {1 / 4, 1 / 3} := by
  let v : Fin 3 → (Fin 3 → ℝ) := ![ ![1, 1, 1], ![1, -1, 0], ![0, 1, -1] ]
  let μ : Fin 3 → ℝ := ![1 / 4, 1 / 3, 1 / 3]
  have hv : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have h0 := congr_fun ha 0; have h1 := congr_fun ha 1; have h2 := congr_fun ha 2
    simp only [Finset.sum_apply, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Fin.isValue,
      Pi.zero_apply, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    intro i; fin_cases i <;> dsimp at * <;> linarith
  have heig : ∀ i : Fin 3, halfIdSubTGramMat 3 *ᵥ v i = μ i • v i := fun i ↦ by
    ext j; rw [halfIdSubTGramMat_three_eq]
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, circShiftMat_mulVec_apply, circShiftMat_pow_mulVec]
    fin_cases i <;> fin_cases j <;> simp [v, μ] <;> norm_num
  obtain ⟨hchar, _, hfin, hmult, hspec⟩ :=
    spectral_of_eigenvectorBasis (isHermitian_halfIdSubTGramMat 3) hv heig
  have hcard : ∀ r : ℝ, (Finset.univ.filter fun i : Fin 3 ↦ μ i = r).card =
      if r = 1 / 3 then 2 else if r = 1 / 4 then 1 else 0 := fun r ↦ by
    rw [Finset.card_filter, Fin.sum_univ_three]
    simp only [μ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    by_cases h3 : r = 1 / 3; · subst h3; norm_num
    by_cases h4 : r = 1 / 4; · subst h4; norm_num
    simp only [h3, h4, Ne.symm h3, Ne.symm h4, ↓reduceIte, add_zero]
  refine ⟨by rw [hchar, Fin.prod_univ_three]; simp only [μ, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring,
    fun r ↦ (hmult r).trans (hcard r), fun r ↦ (hfin r).trans (hcard r), ?_⟩
  rw [hspec]; ext r
  exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [μ],
    fun hr ↦ by
      rcases hr with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩⟩

/-- Upper bound `‖(1/2) • 1 - bT 3 X‖ ≤ 1 / Real.sqrt 3` for any real inner product space `X`. -/
theorem norm_half_id_sub_bT_three_le (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] :
    ‖(1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin 3 ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin 3 ↦ X)) -
        bT 3 X‖ ≤ 1 / Real.sqrt 3 := by
  obtain ⟨h0T, _, h0sq, _, _, hsum, _, _, hdec⟩ := halfIdSubTGramMat_three_spectral_decomp
  have h := opNorm_half_id_sub_bT_le_of_decomp2 (X := X) h0T h0sq hsum hdec (by norm_num)
    (by norm_num)
  rwa [Real.sqrt_div (by norm_num), Real.sqrt_one] at h

/-- Exact operator norm `‖(1/2) • 1 - bT 3 X‖ = 1 / Real.sqrt 3` when `[Nontrivial X]`
(`tab:table1`, `m = 3`). -/
theorem norm_half_id_sub_bT_three_eq (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [Nontrivial X] :
    ‖(1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin 3 ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin 3 ↦ X)) -
        bT 3 X‖ = 1 / Real.sqrt 3 := by
  refine le_antisymm (norm_half_id_sub_bT_three_le X) ?_
  let w : Fin 3 → ℝ := ![1, -1, 0]
  have h := sqrt_le_opNorm_half_id_sub_bT_of_eigenvector (X := X) (c := 1 / 3) (w := w)
    (by norm_num) (by simp [w]) <| by
      ext j; rw [halfIdSubTGramMat_three_eq]
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, circShiftMat_mulVec_apply, circShiftMat_pow_mulVec]
      fin_cases j <;> simp [w] <;> norm_num
  rwa [Real.sqrt_div (by norm_num), Real.sqrt_one] at h

end CaseThree

section CaseFour

private lemma skewDispMat_four :
    skewDispMat 4 = (1 / 4 : ℝ) • (circShiftMat 4 - circShiftMat 4 ^ 3) := by
  rw [skewDispMat_def, show Finset.Ico 1 4 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  simp only [pow_one, Nat.cast_ofNat, Nat.cast_one]; module

/-- Explicit formula `halfIdSubTGramMat 4 = (3/8)•1 - (1/8)•R²` (`tab:table1`, `m = 4`). -/
theorem halfIdSubTGramMat_four_eq :
    halfIdSubTGramMat 4 =
      (3 / 8 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) - (1 / 8 : ℝ) • circShiftMat 4 ^ 2 := by
  rw [halfIdSubTGramMat_eq_quarter_sub_sq, skewDispMat_four]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, circShiftMat_pow_mul_pow,
    circShiftMat_mul_pow, circShiftMat_pow_mul, circShiftMat_mul_self,
    Nat.reduceAdd, Nat.reduceMod, pow_zero]; module

/-- Spectral orthogonal decomposition `A₄ = (1/4) P₀ + (1/2) P₁` (`tab:table1`, `m = 4`). -/
theorem halfIdSubTGramMat_four_spectral_decomp :
    let P₀ : Matrix (Fin 4) (Fin 4) ℝ := (1 / 2 : ℝ) • (1 + circShiftMat 4 ^ 2)
    let P₁ : Matrix (Fin 4) (Fin 4) ℝ := (1 / 2 : ℝ) • (1 - circShiftMat 4 ^ 2)
    P₀ᵀ = P₀ ∧ P₁ᵀ = P₁ ∧ P₀ * P₀ = P₀ ∧ P₁ * P₁ = P₁ ∧ P₀ * P₁ = 0 ∧
      P₀ + P₁ = 1 ∧ P₀.trace = 2 ∧ P₁.trace = 2 ∧
      halfIdSubTGramMat 4 = (1 / 4 : ℝ) • P₀ + (1 / 2 : ℝ) • P₁ := by
  intro P₀ P₁
  have h2T := circShiftMat_pow_transpose 4 (k := 2) (by decide)
  have hR2sq : circShiftMat 4 ^ 2 * circShiftMat 4 ^ 2 = 1 := by
    rw [circShiftMat_pow_mul_pow]; norm_num
  have htrR2 : (circShiftMat 4 ^ 2).trace = 0 :=
    trace_circShiftMat_pow_eq_zero (m := 4) (k := 2) (by decide) (by decide)
  refine ⟨by dsimp only [P₀]; simp [h2T], by dsimp only [P₁]; simp [h2T],
    by dsimp only [P₀]; simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul,
      mul_one, hR2sq]; module,
    by dsimp only [P₁]; simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul,
      mul_one, hR2sq]; module,
    by dsimp only [P₀, P₁]; simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_sub, one_mul,
      mul_one, hR2sq]; module,
    by dsimp only [P₀, P₁]; module,
    by dsimp only [P₀]; simp [htrR2]; norm_num, by dsimp only [P₁]; simp [htrR2]; norm_num,
    by rw [halfIdSubTGramMat_four_eq]; dsimp only [P₀, P₁]; module⟩

/-- Characteristic polynomial, eigenvalues with multiplicities (`1/2` twice, `1/4` twice),
and spectrum of `halfIdSubTGramMat 4` (`tab:table1`, `m = 4`). -/
theorem halfIdSubTGramMat_four_eigenvalues :
    (halfIdSubTGramMat 4).charpoly =
      (Polynomial.X - Polynomial.C (1 / 4 : ℝ)) ^ 2 *
        (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) ^ 2 ∧
    (∀ r : ℝ, (Finset.univ.filter fun i : Fin 4 ↦
        (isHermitian_halfIdSubTGramMat 4).eigenvalues i = r).card =
        if r = 1 / 2 then 2 else if r = 1 / 4 then 2 else 0) ∧
    (∀ r : ℝ, Module.finrank ℝ
      (Module.End.eigenspace (Matrix.toLin' (halfIdSubTGramMat 4)) r) =
        if r = 1 / 2 then 2 else if r = 1 / 4 then 2 else 0) ∧
    spectrum ℝ (halfIdSubTGramMat 4) = {1 / 4, 1 / 2} := by
  let v : Fin 4 → (Fin 4 → ℝ) :=
    ![ ![1, 0, 1, 0], ![0, 1, 0, 1], ![1, 0, -1, 0], ![0, 1, 0, -1] ]
  let μ : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 2, 1 / 2]
  have hv : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have h0 := congr_fun ha 0; have h1 := congr_fun ha 1
    have h2 := congr_fun ha 2; have h3 := congr_fun ha 3
    simp only [Finset.sum_apply, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul, Fin.isValue,
      Pi.zero_apply, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at h0 h1 h2 h3
    intro i; fin_cases i <;> dsimp at * <;> linarith
  have heig : ∀ i : Fin 4, halfIdSubTGramMat 4 *ᵥ v i = μ i • v i := fun i ↦ by
    ext j; rw [halfIdSubTGramMat_four_eq]
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, circShiftMat_pow_mulVec]
    fin_cases i <;> fin_cases j <;> simp [v, μ] <;> norm_num
  obtain ⟨hchar, _, hfin, hmult, hspec⟩ :=
    spectral_of_eigenvectorBasis (isHermitian_halfIdSubTGramMat 4) hv heig
  have hcard : ∀ r : ℝ, (Finset.univ.filter fun i : Fin 4 ↦ μ i = r).card =
      if r = 1 / 2 then 2 else if r = 1 / 4 then 2 else 0 := fun r ↦ by
    rw [Finset.card_filter, Fin.sum_univ_four]
    simp only [μ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    by_cases h2 : r = 1 / 2; · subst h2; norm_num
    by_cases h4 : r = 1 / 4; · subst h4; norm_num
    simp only [h2, h4, Ne.symm h2, Ne.symm h4, ↓reduceIte, add_zero]
  refine ⟨by rw [hchar, Fin.prod_univ_four]; simp only [μ, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring,
    fun r ↦ (hmult r).trans (hcard r), fun r ↦ (hfin r).trans (hcard r), ?_⟩
  rw [hspec]; ext r
  exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [μ],
    fun hr ↦ by
      rcases hr with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩⟩

/-- Upper bound `‖(1/2) • 1 - bT 4 X‖ ≤ 1 / Real.sqrt 2` for any real inner product space `X`. -/
theorem norm_half_id_sub_bT_four_le (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] :
    ‖(1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin 4 ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin 4 ↦ X)) -
        bT 4 X‖ ≤ 1 / Real.sqrt 2 := by
  obtain ⟨h0T, _, h0sq, _, _, hsum, _, _, hdec⟩ := halfIdSubTGramMat_four_spectral_decomp
  have h := opNorm_half_id_sub_bT_le_of_decomp2 (X := X) h0T h0sq hsum hdec (by norm_num)
    (by norm_num)
  rwa [Real.sqrt_div (by norm_num), Real.sqrt_one] at h

/-- Exact operator norm `‖(1/2) • 1 - bT 4 X‖ = 1 / Real.sqrt 2` when `[Nontrivial X]`
(`tab:table1`, `m = 4`). -/
theorem norm_half_id_sub_bT_four_eq (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [Nontrivial X] :
    ‖(1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin 4 ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin 4 ↦ X)) -
        bT 4 X‖ = 1 / Real.sqrt 2 := by
  refine le_antisymm (norm_half_id_sub_bT_four_le X) ?_
  let w : Fin 4 → ℝ := ![1, 0, -1, 0]
  have h := sqrt_le_opNorm_half_id_sub_bT_of_eigenvector (X := X) (c := 1 / 2) (w := w)
    (by norm_num) (by simp [w]) <| by
      ext j; rw [halfIdSubTGramMat_four_eq]
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, circShiftMat_pow_mulVec]
      fin_cases j <;> simp [w] <;> norm_num
  rwa [Real.sqrt_div (by norm_num), Real.sqrt_one] at h

end CaseFour

section CaseFive

private lemma skewDispMat_five :
    skewDispMat 5 = (3 / 10 : ℝ) • (circShiftMat 5 - circShiftMat 5 ^ 4) +
      (1 / 10 : ℝ) • (circShiftMat 5 ^ 2 - circShiftMat 5 ^ 3) := by
  rw [skewDispMat_def, show Finset.Ico 1 5 = {1, 2, 3, 4} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [pow_one, Nat.cast_ofNat, Nat.cast_one]; module

/-- Explicit formula `halfIdSubTGramMat 5 = (9/20)•1 + (1/20)•(R + R⁴) - (3/20)•(R² + R³)`
(`tab:table1`, `m = 5`). -/
theorem halfIdSubTGramMat_five_eq :
    halfIdSubTGramMat 5 =
      (9 / 20 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ) +
        (1 / 20 : ℝ) • (circShiftMat 5 + circShiftMat 5 ^ 4) -
        (3 / 20 : ℝ) • (circShiftMat 5 ^ 2 + circShiftMat 5 ^ 3) := by
  rw [halfIdSubTGramMat_eq_quarter_sub_sq, skewDispMat_five]
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    circShiftMat_pow_mul_pow, circShiftMat_mul_pow, circShiftMat_pow_mul, circShiftMat_mul_self,
    Nat.reduceAdd, Nat.reduceMod, pow_zero, pow_one]; module

private lemma halfIdSubTGramMat_five_mulVec_eig {s : ℝ} (hs : s ^ 2 = 5) (hs0 : s ≠ 0) :
    let c₁ : ℝ := (s - 1) / 4; let c₂ : ℝ := -(s + 1) / 4
    halfIdSubTGramMat 5 *ᵥ ![1, c₁, c₂, c₂, c₁] =
      (1 / 2 + 1 / (2 * s)) • ![1, c₁, c₂, c₂, c₁] := by
  intro c₁ c₂; ext j; rw [halfIdSubTGramMat_five_eq]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, circShiftMat_mulVec_apply,
    circShiftMat_pow_mulVec]
  fin_cases j <;> simp [c₁, c₂] <;> · field_simp [hs0]; linarith [hs]

/-- Spectral orthogonal decomposition of `halfIdSubTGramMat 5` (`tab:table1`, `m = 5`). -/
theorem halfIdSubTGramMat_five_spectral_decomp :
    let c₁ : ℝ := (Real.sqrt 5 - 1) / 4
    let c₂ : ℝ := -(Real.sqrt 5 + 1) / 4
    let S₁ : Matrix (Fin 5) (Fin 5) ℝ := circShiftMat 5 + circShiftMat 5 ^ 4
    let S₂ : Matrix (Fin 5) (Fin 5) ℝ := circShiftMat 5 ^ 2 + circShiftMat 5 ^ 3
    let P₀ : Matrix (Fin 5) (Fin 5) ℝ := (1 / 5 : ℝ) • (1 + S₁ + S₂)
    let P₁ : Matrix (Fin 5) (Fin 5) ℝ := (2 / 5 : ℝ) • (1 + c₁ • S₁ + c₂ • S₂)
    let P₂ : Matrix (Fin 5) (Fin 5) ℝ := (2 / 5 : ℝ) • (1 + c₂ • S₁ + c₁ • S₂)
    P₀ᵀ = P₀ ∧ P₁ᵀ = P₁ ∧ P₂ᵀ = P₂ ∧ P₀ * P₀ = P₀ ∧ P₁ * P₁ = P₁ ∧ P₂ * P₂ = P₂ ∧
      P₀ * P₁ = 0 ∧ P₀ * P₂ = 0 ∧ P₁ * P₂ = 0 ∧ P₀ + P₁ + P₂ = 1 ∧
      P₀.trace = 1 ∧ P₁.trace = 2 ∧ P₂.trace = 2 ∧
      halfIdSubTGramMat 5 = (1 / 4 : ℝ) • P₀ +
        (1 / 2 + 1 / (2 * Real.sqrt 5)) • P₁ + (1 / 2 - 1 / (2 * Real.sqrt 5)) • P₂ := by
  intro c₁ c₂ S₁ S₂ P₀ P₁ P₂
  let M : ℝ → ℝ → ℝ → Matrix (Fin 5) (Fin 5) ℝ := fun a b c ↦ a • 1 + b • S₁ + c • S₂
  have hS1T : S₁ᵀ = S₁ := by simpa [S₁] using symmSum_transpose (m := 5) (k := 1) (by decide)
  have hS2T : S₂ᵀ = S₂ := by simpa [S₂] using symmSum_transpose (m := 5) (k := 2) (by decide)
  have htrS1 : S₁.trace = 0 := by
    simpa [S₁] using symmSum_trace (m := 5) (k := 1) (by decide) (by decide)
  have htrS2 : S₂.trace = 0 := by
    simpa [S₂] using symmSum_trace (m := 5) (k := 2) (by decide) (by decide)
  have hMT : ∀ a b c : ℝ, (M a b c)ᵀ = M a b c := fun a b c ↦ by
    dsimp only [M]; simp [Matrix.transpose_smul, hS1T, hS2T]
  have hMtr : ∀ a b c : ℝ, (M a b c).trace = 5 * a := fun a b c ↦ by
    dsimp only [M]; simp [Matrix.trace_smul, htrS1, htrS2]; ring
  have hMmul : ∀ a b c d e f : ℝ, M a b c * M d e f =
      M (a * d + 2 * b * e + 2 * c * f) (a * e + b * d + b * f + c * e + c * f)
        (a * f + b * e + b * f + c * d + c * e) := fun a b c d e f ↦ by
    dsimp only [M, S₁, S₂]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      circShiftMat_pow_mul_pow, circShiftMat_mul_pow, circShiftMat_pow_mul,
      circShiftMat_mul_self, Nat.reduceAdd, Nat.reduceMod, pow_zero, pow_one]; module
  have hMeq : ∀ {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ},
      a₀ = b₀ → a₁ = b₁ → a₂ = b₂ → M a₀ a₁ a₂ = M b₀ b₁ b₂ := fun h0 h1 h2 ↦ by rw [h0, h1, h2]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hM0 : M 0 0 0 = 0 := by dsimp only [M]; simp
  have hP0e : P₀ = M (1 / 5) (1 / 5) (1 / 5) := by dsimp only [P₀, M]; module
  have hP1e : P₁ = M (2 / 5) (2 / 5 * c₁) (2 / 5 * c₂) := by dsimp only [P₁, M]; module
  have hP2e : P₂ = M (2 / 5) (2 / 5 * c₂) (2 / 5 * c₁) := by dsimp only [P₂, M]; module
  refine ⟨by rw [hP0e, hMT], by rw [hP1e, hMT], by rw [hP2e, hMT],
    by rw [hP0e, hMmul]; exact hMeq (by norm_num) (by norm_num) (by norm_num),
    by rw [hP1e, hMmul]; dsimp only [c₁, c₂]
       exact hMeq (by nlinarith [hsq5]) (by nlinarith [hsq5]) (by nlinarith [hsq5]),
    by rw [hP2e, hMmul]; dsimp only [c₁, c₂]
       exact hMeq (by nlinarith [hsq5]) (by nlinarith [hsq5]) (by nlinarith [hsq5]),
    by rw [hP0e, hP1e, hMmul, ← hM0]; dsimp only [c₁, c₂]
       exact hMeq (by ring) (by ring) (by ring),
    by rw [hP0e, hP2e, hMmul, ← hM0]; dsimp only [c₁, c₂]
       exact hMeq (by ring) (by ring) (by ring),
    by rw [hP1e, hP2e, hMmul, ← hM0]; dsimp only [c₁, c₂]
       exact hMeq (by nlinarith [hsq5]) (by nlinarith [hsq5]) (by nlinarith [hsq5]),
    by dsimp only [P₀, P₁, P₂, c₁, c₂]; module,
    by rw [hP0e, hMtr]; norm_num, by rw [hP1e, hMtr]; norm_num, by rw [hP2e, hMtr]; norm_num, ?_⟩
  rw [halfIdSubTGramMat_five_eq, hP0e, hP1e, hP2e]
  simp only [show ∀ k a b c : ℝ, k • M a b c = M (k * a) (k * b) (k * c) from
      fun _ _ _ _ ↦ by dsimp only [M]; module,
    show ∀ a b c d e f : ℝ, M a b c + M d e f = M (a + d) (b + e) (c + f) from
      fun _ _ _ _ _ _ ↦ by dsimp only [M]; module,
    show (9 / 20 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ) +
        (1 / 20 : ℝ) • (circShiftMat 5 + circShiftMat 5 ^ 4) -
        (3 / 20 : ℝ) • (circShiftMat 5 ^ 2 + circShiftMat 5 ^ 3) = M (9 / 20) (1 / 20) (-3 / 20)
      from by dsimp only [M, S₁, S₂]; module]
  have hsq5_ne : Real.sqrt 5 ≠ 0 := by positivity
  dsimp only [c₁, c₂]; exact hMeq (by ring) (by field_simp; linarith [hsq5])
    (by field_simp; linarith [hsq5])

/-- Characteristic polynomial, eigenvalues with multiplicities, and spectrum of
`halfIdSubTGramMat 5` (`tab:table1`, `m = 5`). -/
theorem halfIdSubTGramMat_five_eigenvalues :
    let lam₁ : ℝ := 1 / 2 + 1 / (2 * Real.sqrt 5)
    let lam₂ : ℝ := 1 / 2 - 1 / (2 * Real.sqrt 5)
    (halfIdSubTGramMat 5).charpoly =
      (Polynomial.X - Polynomial.C (1 / 4 : ℝ)) *
        (Polynomial.X - Polynomial.C lam₁) ^ 2 * (Polynomial.X - Polynomial.C lam₂) ^ 2 ∧
    (∀ r : ℝ, (Finset.univ.filter fun i : Fin 5 ↦
        (isHermitian_halfIdSubTGramMat 5).eigenvalues i = r).card =
        if r = lam₁ then 2 else if r = lam₂ then 2 else if r = 1 / 4 then 1 else 0) ∧
    (∀ r : ℝ, Module.finrank ℝ
      (Module.End.eigenspace (Matrix.toLin' (halfIdSubTGramMat 5)) r) =
        if r = lam₁ then 2 else if r = lam₂ then 2 else if r = 1 / 4 then 1 else 0) ∧
    spectrum ℝ (halfIdSubTGramMat 5) = {1 / 4, lam₁, lam₂} := by
  intro lam₁ lam₂
  let c₁ : ℝ := (Real.sqrt 5 - 1) / 4; let c₂ : ℝ := -(Real.sqrt 5 + 1) / 4
  let v : Fin 5 → (Fin 5 → ℝ) :=
    ![ ![1, 1, 1, 1, 1], ![1, c₁, c₂, c₂, c₁], ![c₁, 1, c₁, c₂, c₂],
       ![1, c₂, c₁, c₁, c₂], ![c₂, 1, c₂, c₁, c₁] ]
  let μ : Fin 5 → ℝ := ![1 / 4, lam₁, lam₁, lam₂, lam₂]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq5_pos : 0 < Real.sqrt 5 := by positivity
  have hcomm : halfIdSubTGramMat 5 * circShiftMat 5 = circShiftMat 5 * halfIdSubTGramMat 5 := by
    rw [halfIdSubTGramMat_five_eq]
    simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      circShiftMat_pow_mul, circShiftMat_mul_pow, Nat.reduceAdd, Nat.reduceMod]
  have heig1 : halfIdSubTGramMat 5 *ᵥ v 1 = lam₁ • v 1 :=
    halfIdSubTGramMat_five_mulVec_eig hsq5 hsq5_pos.ne'
  have heig3 : halfIdSubTGramMat 5 *ᵥ v 3 = lam₂ • v 3 := by
    rw [show v 3 = ![1, (-Real.sqrt 5 - 1) / 4, -(-Real.sqrt 5 + 1) / 4,
          -(-Real.sqrt 5 + 1) / 4, (-Real.sqrt 5 - 1) / 4] from by
        ext j; fin_cases j <;> simp [v, c₁, c₂] <;> ring,
      show lam₂ = 1 / 2 + 1 / (2 * -Real.sqrt 5) from by dsimp only [lam₂]; ring]
    exact halfIdSubTGramMat_five_mulVec_eig (s := -Real.sqrt 5)
      (by rw [neg_sq]; exact hsq5) (neg_ne_zero.mpr hsq5_pos.ne')
  have heig : ∀ i : Fin 5, halfIdSubTGramMat 5 *ᵥ v i = μ i • v i := fun i ↦ by
    fin_cases i
    · ext j; rw [halfIdSubTGramMat_five_eq]
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, circShiftMat_mulVec_apply,
        circShiftMat_pow_mulVec]; fin_cases j <;> simp [v, μ] <;> norm_num
    · exact heig1
    · change halfIdSubTGramMat 5 *ᵥ v 2 = lam₁ • v 2
      have hv2 : v 2 = circShiftMat 5 *ᵥ v 1 := by
        ext j; simp only [v, circShiftMat_mulVec_apply]; fin_cases j <;> rfl
      rw [hv2, Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, heig1, Matrix.mulVec_smul]
    · exact heig3
    · change halfIdSubTGramMat 5 *ᵥ v 4 = lam₂ • v 4
      have hv4 : v 4 = circShiftMat 5 *ᵥ v 3 := by
        ext j; simp only [v, circShiftMat_mulVec_apply]; fin_cases j <;> rfl
      rw [hv4, Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, heig3, Matrix.mulVec_smul]
  have hv : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have h0 := congr_fun ha 0; have h1 := congr_fun ha 1; have h2 := congr_fun ha 2
    have h3 := congr_fun ha 3; have h4 := congr_fun ha 4
    simp only [Finset.sum_apply, Fin.sum_univ_five, Pi.smul_apply, smul_eq_mul, Fin.isValue,
      Pi.zero_apply, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at h0 h1 h2 h3 h4
    have ha0 : a 0 = 0 := by dsimp only [c₁, c₂] at *; linarith
    have ha2_eq : a 2 = a 4 := sub_eq_zero.mp ((mul_eq_zero.mp (by
      dsimp only [c₁, c₂] at *; linarith : (a 2 - a 4) * Real.sqrt 5 = 0)).resolve_right
        hsq5_pos.ne')
    have ha2 : a 2 = 0 := by dsimp only [c₁, c₂] at *; linarith
    have ha4 : a 4 = 0 := ha2_eq.symm.trans ha2
    have ha3 : a 3 = -a 1 := by rw [ha0, ha2, ha4] at h0; linarith
    have ha1 : a 1 = 0 := (mul_eq_zero.mp (by
      rw [ha0, ha2, ha4, ha3] at h1; dsimp only [c₁, c₂] at h1
      linear_combination 2 * h1 : a 1 * Real.sqrt 5 = 0)).resolve_right hsq5_pos.ne'
    intro i; fin_cases i <;> simp [ha0, ha1, ha2, ha3, ha4]
  obtain ⟨hchar, _, hfin, hmult, hspec⟩ :=
    spectral_of_eigenvectorBasis (isHermitian_halfIdSubTGramMat 5) hv heig
  have h14_lt_l2 : (1 / 4 : ℝ) < lam₂ := by
    have : 1 / (2 * Real.sqrt 5) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hsq5]
    dsimp only [lam₂]; linarith
  have hl2_lt_l1 : lam₂ < lam₁ := by
    dsimp only [lam₁, lam₂]; linarith [show (0 : ℝ) < 1 / (2 * Real.sqrt 5) by positivity]
  have h14_1 : (1 / 4 : ℝ) ≠ lam₁ := by linarith
  have hcard : ∀ r : ℝ, (Finset.univ.filter fun i : Fin 5 ↦ μ i = r).card =
      if r = lam₁ then 2 else if r = lam₂ then 2 else if r = 1 / 4 then 1 else 0 := fun r ↦ by
    rw [Finset.card_filter, Fin.sum_univ_five]
    simp only [μ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    by_cases h1 : r = lam₁; · subst h1; simp only [↓reduceIte, hl2_lt_l1.ne, h14_1]
    by_cases h2 : r = lam₂; · subst h2; simp only [h1, ↓reduceIte, hl2_lt_l1.ne', h14_lt_l2.ne]
    by_cases h4 : r = 1 / 4; · subst h4; simp only [h1, h2, ↓reduceIte, h14_1.symm, h14_lt_l2.ne']
    simp only [h1, h2, h4, Ne.symm h1, Ne.symm h2, Ne.symm h4, ↓reduceIte, add_zero]
  refine ⟨by rw [hchar, Fin.prod_univ_five]; simp only [μ, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring,
    fun r ↦ (hmult r).trans (hcard r), fun r ↦ (hfin r).trans (hcard r), ?_⟩
  rw [hspec]; ext r
  exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [μ],
    fun hr ↦ by
      rcases hr with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩⟩

/-- Upper bound `‖(1/2) • 1 - bT 5 X‖ ≤ Real.sqrt (1 / 2 + 1 / (2 * Real.sqrt 5))`
(`tab:table1`, `m = 5`). -/
theorem norm_half_id_sub_bT_five_le (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] :
    ‖(1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin 5 ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin 5 ↦ X)) -
        bT 5 X‖ ≤ Real.sqrt (1 / 2 + 1 / (2 * Real.sqrt 5)) := by
  obtain ⟨h0T, _, h2T, h0sq, _, h2sq, _, _, _, hsum, _, _, _, hdec⟩ :=
    halfIdSubTGramMat_five_spectral_decomp
  have hpos : (0 : ℝ) < 1 / (2 * Real.sqrt 5) := by positivity
  exact opNorm_half_id_sub_bT_le_of_decomp3 (X := X) h0T h0sq h2T h2sq hsum hdec
    (by linarith) (by linarith) (by positivity)

/-- Exact operator norm `‖(1/2) • 1 - bT 5 X‖ = Real.sqrt (1 / 2 + 1 / (2 * Real.sqrt 5))`
when `[Nontrivial X]` (`tab:table1`, `m = 5`). -/
theorem norm_half_id_sub_bT_five_eq (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [Nontrivial X] :
    ‖(1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin 5 ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin 5 ↦ X)) -
        bT 5 X‖ = Real.sqrt (1 / 2 + 1 / (2 * Real.sqrt 5)) :=
  le_antisymm (norm_half_id_sub_bT_five_le X) <|
    sqrt_le_opNorm_half_id_sub_bT_of_eigenvector (X := X) (by positivity) (by simp)
      (halfIdSubTGramMat_five_mulVec_eig (Real.sq_sqrt (by norm_num)) (by positivity))

end CaseFive

section CaseSix

private lemma skewDispMat_six :
    skewDispMat 6 = (1 / 3 : ℝ) • (circShiftMat 6 - circShiftMat 6 ^ 5) +
      (1 / 6 : ℝ) • (circShiftMat 6 ^ 2 - circShiftMat 6 ^ 4) := by
  rw [skewDispMat_def, show Finset.Ico 1 6 = {1, 2, 3, 4, 5} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [pow_one, Nat.cast_ofNat, Nat.cast_one]; module

/-- Explicit formula
`halfIdSubTGramMat 6 = (19/36)•1 + (1/9)•(R + R⁵) - (5/36)•(R² + R⁴) - (2/9)•R³`
(`tab:table1`, `m = 6`). -/
theorem halfIdSubTGramMat_six_eq :
    halfIdSubTGramMat 6 =
      (19 / 36 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) +
        (1 / 9 : ℝ) • (circShiftMat 6 + circShiftMat 6 ^ 5) -
        (5 / 36 : ℝ) • (circShiftMat 6 ^ 2 + circShiftMat 6 ^ 4) -
        (2 / 9 : ℝ) • circShiftMat 6 ^ 3 := by
  rw [halfIdSubTGramMat_eq_quarter_sub_sq, skewDispMat_six]
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    circShiftMat_pow_mul_pow, circShiftMat_mul_pow, circShiftMat_pow_mul, circShiftMat_mul_self,
    Nat.reduceAdd, Nat.reduceMod, pow_zero, pow_one]; module

/-- Spectral orthogonal decomposition `A₆ = (1/4) Q₀ + Q₁ + (1/3) Q₂` (`tab:table1`, `m = 6`). -/
theorem halfIdSubTGramMat_six_spectral_decomp :
    let S₁ : Matrix (Fin 6) (Fin 6) ℝ := circShiftMat 6 + circShiftMat 6 ^ 5
    let S₂ : Matrix (Fin 6) (Fin 6) ℝ := circShiftMat 6 ^ 2 + circShiftMat 6 ^ 4
    let S₃ : Matrix (Fin 6) (Fin 6) ℝ := circShiftMat 6 ^ 3
    let Q₀ : Matrix (Fin 6) (Fin 6) ℝ := (1 / 3 : ℝ) • (1 + S₂)
    let Q₁ : Matrix (Fin 6) (Fin 6) ℝ :=
      (1 / 3 : ℝ) • (1 + (1 / 2 : ℝ) • S₁ - (1 / 2 : ℝ) • S₂ - S₃)
    let Q₂ : Matrix (Fin 6) (Fin 6) ℝ :=
      (1 / 3 : ℝ) • (1 - (1 / 2 : ℝ) • S₁ - (1 / 2 : ℝ) • S₂ + S₃)
    Q₀ᵀ = Q₀ ∧ Q₁ᵀ = Q₁ ∧ Q₂ᵀ = Q₂ ∧ Q₀ * Q₀ = Q₀ ∧ Q₁ * Q₁ = Q₁ ∧ Q₂ * Q₂ = Q₂ ∧
      Q₀ * Q₁ = 0 ∧ Q₀ * Q₂ = 0 ∧ Q₁ * Q₂ = 0 ∧ Q₀ + Q₁ + Q₂ = 1 ∧
      Q₀.trace = 2 ∧ Q₁.trace = 2 ∧ Q₂.trace = 2 ∧
      halfIdSubTGramMat 6 = (1 / 4 : ℝ) • Q₀ + Q₁ + (1 / 3 : ℝ) • Q₂ := by
  intro S₁ S₂ S₃ Q₀ Q₁ Q₂
  let M : ℝ → ℝ → ℝ → ℝ → Matrix (Fin 6) (Fin 6) ℝ :=
    fun a b c d ↦ a • 1 + b • S₁ + c • S₂ + d • S₃
  have hS1T : S₁ᵀ = S₁ := by simpa [S₁] using symmSum_transpose (m := 6) (k := 1) (by decide)
  have hS2T : S₂ᵀ = S₂ := by simpa [S₂] using symmSum_transpose (m := 6) (k := 2) (by decide)
  have hS3T : S₃ᵀ = S₃ := by simpa [S₃] using circShiftMat_pow_transpose 6 (k := 3) (by decide)
  have htrS1 : S₁.trace = 0 := by
    simpa [S₁] using symmSum_trace (m := 6) (k := 1) (by decide) (by decide)
  have htrS2 : S₂.trace = 0 := by
    simpa [S₂] using symmSum_trace (m := 6) (k := 2) (by decide) (by decide)
  have htrS3 : S₃.trace = 0 :=
    trace_circShiftMat_pow_eq_zero (m := 6) (k := 3) (by decide) (by decide)
  have hMT : ∀ a b c d : ℝ, (M a b c d)ᵀ = M a b c d := fun a b c d ↦ by
    dsimp only [M]; simp [Matrix.transpose_smul, hS1T, hS2T, hS3T]
  have hMtr : ∀ a b c d : ℝ, (M a b c d).trace = 6 * a := fun a b c d ↦ by
    dsimp only [M]; simp [Matrix.trace_smul, htrS1, htrS2, htrS3]; ring
  have hMmul : ∀ a b c d e f g h : ℝ,
      M a b c d * M e f g h = M (a * e + 2 * b * f + 2 * c * g + d * h)
        (a * f + b * e + b * g + c * f + c * h + d * g)
        (a * g + b * f + b * h + c * e + c * g + d * f)
        (a * h + 2 * b * g + 2 * c * f + d * e) := fun a b c d e f g h ↦ by
    dsimp only [M, S₁, S₂, S₃]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      circShiftMat_pow_mul_pow, circShiftMat_mul_pow, circShiftMat_pow_mul, circShiftMat_mul_self,
      Nat.reduceAdd, Nat.reduceMod, pow_zero, pow_one]; module
  have hMeq : ∀ {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ}, a₀ = b₀ → a₁ = b₁ → a₂ = b₂ → a₃ = b₃ →
      M a₀ a₁ a₂ a₃ = M b₀ b₁ b₂ b₃ := fun h0 h1 h2 h3 ↦ by rw [h0, h1, h2, h3]
  have hM0 : M 0 0 0 0 = 0 := by dsimp only [M]; simp
  have hQ0e : Q₀ = M (1 / 3) 0 (1 / 3) 0 := by dsimp only [Q₀, M]; module
  have hQ1e : Q₁ = M (1 / 3) (1 / 6) (-1 / 6) (-1 / 3) := by dsimp only [Q₁, M]; module
  have hQ2e : Q₂ = M (1 / 3) (-1 / 6) (-1 / 6) (1 / 3) := by dsimp only [Q₂, M]; module
  refine ⟨by rw [hQ0e, hMT], by rw [hQ1e, hMT], by rw [hQ2e, hMT],
    by rw [hQ0e, hMmul]; exact hMeq (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    by rw [hQ1e, hMmul]; exact hMeq (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    by rw [hQ2e, hMmul]; exact hMeq (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    by rw [hQ0e, hQ1e, hMmul, ← hM0]
       exact hMeq (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    by rw [hQ0e, hQ2e, hMmul, ← hM0]
       exact hMeq (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    by rw [hQ1e, hQ2e, hMmul, ← hM0]
       exact hMeq (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    by dsimp only [Q₀, Q₁, Q₂]; module,
    by rw [hQ0e, hMtr]; norm_num, by rw [hQ1e, hMtr]; norm_num, by rw [hQ2e, hMtr]; norm_num,
    by rw [halfIdSubTGramMat_six_eq, hQ0e, hQ1e, hQ2e]; dsimp only [M, S₁, S₂, S₃]; module⟩

/-- Characteristic polynomial, eigenvalues with multiplicities (`1` twice, `1/3` twice,
`1/4` twice), and spectrum of `halfIdSubTGramMat 6` (`tab:table1`, `m = 6`). -/
theorem halfIdSubTGramMat_six_eigenvalues :
    (halfIdSubTGramMat 6).charpoly =
      (Polynomial.X - Polynomial.C (1 / 4 : ℝ)) ^ 2 *
        (Polynomial.X - Polynomial.C (1 : ℝ)) ^ 2 *
        (Polynomial.X - Polynomial.C (1 / 3 : ℝ)) ^ 2 ∧
    (∀ r : ℝ, (Finset.univ.filter fun i : Fin 6 ↦
        (isHermitian_halfIdSubTGramMat 6).eigenvalues i = r).card =
        if r = 1 then 2 else if r = 1 / 3 then 2 else if r = 1 / 4 then 2 else 0) ∧
    (∀ r : ℝ, Module.finrank ℝ
      (Module.End.eigenspace (Matrix.toLin' (halfIdSubTGramMat 6)) r) =
        if r = 1 then 2 else if r = 1 / 3 then 2 else if r = 1 / 4 then 2 else 0) ∧
    spectrum ℝ (halfIdSubTGramMat 6) = {1 / 4, 1, 1 / 3} := by
  let v : Fin 6 → (Fin 6 → ℝ) :=
    ![ ![1, 0, 1, 0, 1, 0], ![0, 1, 0, 1, 0, 1], ![2, 1, -1, -2, -1, 1],
       ![0, 1, 1, 0, -1, -1], ![2, -1, -1, 2, -1, -1], ![0, 1, -1, 0, 1, -1] ]
  let μ : Fin 6 → ℝ := ![1 / 4, 1 / 4, 1, 1, 1 / 3, 1 / 3]
  have hv : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have h0 := congr_fun ha 0; have h1 := congr_fun ha 1; have h2 := congr_fun ha 2
    have h3 := congr_fun ha 3; have h4 := congr_fun ha 4; have h5 := congr_fun ha 5
    simp only [Finset.sum_apply, Fin.sum_univ_six, Pi.smul_apply, smul_eq_mul, Fin.isValue,
      Pi.zero_apply, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at h0 h1 h2 h3 h4 h5
    intro i; fin_cases i <;> dsimp at * <;> linarith
  have heig : ∀ i : Fin 6, halfIdSubTGramMat 6 *ᵥ v i = μ i • v i := fun i ↦ by
    ext j; rw [halfIdSubTGramMat_six_eq]
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, circShiftMat_mulVec_apply,
      circShiftMat_pow_mulVec]
    fin_cases i <;> fin_cases j <;> simp [v, μ] <;> norm_num
  obtain ⟨hchar, _, hfin, hmult, hspec⟩ :=
    spectral_of_eigenvectorBasis (isHermitian_halfIdSubTGramMat 6) hv heig
  have hcard : ∀ r : ℝ, (Finset.univ.filter fun i : Fin 6 ↦ μ i = r).card =
      if r = 1 then 2 else if r = 1 / 3 then 2 else if r = 1 / 4 then 2 else 0 := fun r ↦ by
    rw [Finset.card_filter, Fin.sum_univ_six]
    simp only [μ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    by_cases h1 : r = 1; · subst h1; norm_num
    by_cases h3 : r = 1 / 3; · subst h3; norm_num
    by_cases h4 : r = 1 / 4; · subst h4; norm_num
    simp only [h1, h3, h4, Ne.symm h1, Ne.symm h3, Ne.symm h4, ↓reduceIte, add_zero]
  refine ⟨by rw [hchar, Fin.prod_univ_six]; simp only [μ, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring,
    fun r ↦ (hmult r).trans (hcard r), fun r ↦ (hfin r).trans (hcard r), ?_⟩
  rw [hspec]; ext r
  exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [μ],
    fun hr ↦ by
      rcases hr with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨4, rfl⟩⟩

/-- Upper bound `‖(1/2) • 1 - bT 6 X‖ ≤ 1` for any real inner product space `X`. -/
theorem norm_half_id_sub_bT_six_le (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] :
    ‖(1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin 6 ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin 6 ↦ X)) -
        bT 6 X‖ ≤ 1 := by
  obtain ⟨h0T, _, h2T, h0sq, _, h2sq, _, _, _, hsum, _, _, _, hdec⟩ :=
    halfIdSubTGramMat_six_spectral_decomp
  have h := opNorm_half_id_sub_bT_le_of_decomp3 (X := X) (l₀ := 1 / 4) (l₁ := 1) (l₂ := 1 / 3)
    h0T h0sq h2T h2sq hsum (by rw [hdec, one_smul]) (by norm_num) (by norm_num) (by norm_num)
  rwa [Real.sqrt_one] at h

/-- Exact operator norm `‖(1/2) • 1 - bT 6 X‖ = 1` when `[Nontrivial X]`
(`tab:table1`, `m = 6`). -/
theorem norm_half_id_sub_bT_six_eq (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [Nontrivial X] :
    ‖(1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin 6 ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin 6 ↦ X)) -
        bT 6 X‖ = 1 := by
  refine le_antisymm (norm_half_id_sub_bT_six_le X) ?_
  let w : Fin 6 → ℝ := ![2, 1, -1, -2, -1, 1]
  have h := sqrt_le_opNorm_half_id_sub_bT_of_eigenvector (X := X) (c := 1) (w := w) (by norm_num)
    (by simp [w]) <| by
      ext j; rw [halfIdSubTGramMat_six_eq]
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, circShiftMat_mulVec_apply,
        circShiftMat_pow_mulVec]
      fin_cases j <;> simp [w] <;> norm_num
  rwa [Real.sqrt_one] at h

end CaseSix

end TableOne

end Papers.arxiv_2012_04784
