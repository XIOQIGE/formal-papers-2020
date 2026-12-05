module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Stilck França, Raul Garcia-Patron,
   "A game of quantum advantage: linking verification and simulation", arXiv:2011.12173,
   https://arxiv.org/abs/2011.12173, DOI: https://doi.org/10.22331/q-2022-06-30-753. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Block
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix 2-Entropy, Compact Resolvent Integrals, and Bipartite Log-Mean Inequality

This module defines the normalized Hilbert–Schmidt norm and matrix 2-entropy, proves their
unitary, adjoint, block-diagonal, and Hermitian-dilation invariances, and establishes the compact
`[0, 1]` resolvent operator concavity of `log` together with the bipartite log-mean matrix entropy
inequality needed for `MatrixEntropy.lean` and `DepolarizingSDPI.lean`.

## Main definitions

* `Papers.arxiv_2011_12173.normTrace`: normalized real trace `τ(A) = |ι|⁻¹ Re(tr A)`.
* `Papers.arxiv_2011_12173.l2NormSq`: normalized Hilbert–Schmidt norm squared `‖A‖₂² = τ(Aᴴ A)`.
* `Papers.arxiv_2011_12173.matrixEntropy2`: matrix 2-entropy
  `Ent₂(A) = τ(Aᴴ A log(Aᴴ A)) - ‖A‖₂² log(‖A‖₂²)`.
* `Papers.arxiv_2011_12173.dilateMatrix`: Hermitian dilation `[[0, M], [Mᴴ, 0]]`.

## Main results

* `unitary_mul_conjTranspose`, `unitary_conjTranspose_mul`, `trace_fromBlocks`: shared unitary
  and block-trace identities used across the matrix-entropy and depolarizing-channel modules.
* `re_dotProduct_cfc_log_sub_le`: compact `[0, 1]` resolvent operator-concavity upper bound for
  `log` on positive definite matrices.
* `sum_normSq_mul_log_avg_le_trace_sq_log_sq`: bipartite log-mean matrix entropy inequality
  `∑_{i,j} ‖W i j‖² log((a i + a j) / 2) ≤ Re tr(W² log(W²))`.
-/

public section

namespace Papers.arxiv_2011_12173

open Finset Matrix MeasureTheory Set
open scoped BigOperators ComplexOrder Interval MatrixOrder Kronecker

/-! ### Unitary and block-trace helpers -/

/-- `U * Uᴴ = 1` for any element `U` of `Matrix.unitaryGroup κ ℂ`. -/
theorem unitary_mul_conjTranspose {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Matrix.unitaryGroup κ ℂ) :
    (U : Matrix κ κ ℂ) * (U : Matrix κ κ ℂ)ᴴ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2

/-- `Uᴴ * U = 1` for any element `U` of `Matrix.unitaryGroup κ ℂ`. -/
theorem unitary_conjTranspose_mul {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Matrix.unitaryGroup κ ℂ) :
    (U : Matrix κ κ ℂ)ᴴ * (U : Matrix κ κ ℂ) = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2

/-- `Uᴴ` lies in `Matrix.unitaryGroup κ ℂ` whenever `U` does. -/
theorem conjTranspose_mem_unitaryGroup {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : Matrix κ κ ℂ} (hU : U ∈ Matrix.unitaryGroup κ ℂ) :
    Uᴴ ∈ Matrix.unitaryGroup κ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU

/-- Trace of a `2 × 2` block matrix is the sum of the diagonal block traces. -/
theorem trace_fromBlocks {ι : Type*} [Fintype ι] (A B C D : Matrix ι ι ℂ) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type]

/-! ### Normalized trace, `L²` norm, and matrix 2-entropy -/

/-- Normalized real trace `τ(A) = |ι|⁻¹ Re(tr A)`. -/
@[expose] noncomputable def normTrace {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * A.trace.re

/-- Normalized real trace formula `normTrace A = |ι|⁻¹ Re(tr A)`. -/
theorem normTrace_eq_card_inv_mul_trace_re {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    normTrace A = (Fintype.card ι : ℝ)⁻¹ * A.trace.re :=
  rfl

/-- Normalized squared Hilbert–Schmidt norm `‖A‖₂² = τ(Aᴴ A)`. -/
@[expose] noncomputable def l2NormSq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : ℝ :=
  normTrace (Aᴴ * A)

/-- Normalized trace representation of `l2NormSq`. -/
theorem l2NormSq_eq_normTrace {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    l2NormSq A = normTrace (Aᴴ * A) :=
  rfl

/-- `l2NormSq 0 = 0`. -/
theorem l2NormSq_zero {ι : Type*} [Fintype ι] :
    l2NormSq (0 : Matrix ι ι ℂ) = 0 := by
  simp [l2NormSq, normTrace]

/-- Sign invariance of `l2NormSq`: `‖-A‖₂² = ‖A‖₂²`. -/
theorem l2NormSq_neg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    l2NormSq (-A) = l2NormSq A := by
  simp [l2NormSq, normTrace]

/-- Matrix 2-entropy `Ent₂(A) = τ(Aᴴ A log(Aᴴ A)) - ‖A‖₂² log(‖A‖₂²)` (in natural logarithm,
matching `Real.log 0 = 0`). -/
@[expose] noncomputable def matrixEntropy2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : ℝ :=
  normTrace (Aᴴ * A * cfc Real.log (Aᴴ * A)) - l2NormSq A * Real.log (l2NormSq A)

/-- Entropy expansion of `matrixEntropy2`. -/
theorem matrixEntropy2_eq_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    matrixEntropy2 A =
      normTrace (Aᴴ * A * cfc Real.log (Aᴴ * A)) - l2NormSq A * Real.log (l2NormSq A) :=
  rfl

/-- Entrywise expansion of `l2NormSq`: `‖A‖₂² = |ι|⁻¹ ∑_{i,j} ‖A i j‖²`. -/
theorem l2NormSq_eq_sum {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    l2NormSq A = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2 := by
  simp only [l2NormSq, normTrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Nonnegativity of `l2NormSq`. -/
theorem l2NormSq_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : 0 ≤ l2NormSq A := by
  rw [l2NormSq_eq_sum]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Adjoint invariance of `l2NormSq`. -/
theorem l2NormSq_conjTranspose {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    l2NormSq Aᴴ = l2NormSq A := by
  simp only [l2NormSq, normTrace, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm A Aᴴ]

/-- Parallelogram law for `l2NormSq`:
`(‖U + V‖₂² + ‖U - V‖₂²) / 2 = ‖U‖₂² + ‖V‖₂²`. -/
theorem l2NormSq_parallelogram {ι : Type*} [Fintype ι] (U V : Matrix ι ι ℂ) :
    (l2NormSq (U + V) + l2NormSq (U - V)) / 2 = l2NormSq U + l2NormSq V := by
  simp only [l2NormSq, normTrace, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
    Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re]
  ring

/-- `l2NormSq` of a block matrix is half the sum of the `l2NormSq` of its four blocks. -/
theorem l2NormSq_fromBlocks {ι : Type*} [Fintype ι] (A B C D : Matrix ι ι ℂ) :
    l2NormSq (Matrix.fromBlocks A B C D) =
      (l2NormSq A + l2NormSq B + l2NormSq C + l2NormSq D) / 2 := by
  simp only [l2NormSq, normTrace, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    trace_fromBlocks, Matrix.trace_add, Complex.add_re, Fintype.card_sum, Nat.cast_add]
  have h2 : (Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) = 2 * (Fintype.card ι : ℝ) := by ring
  rw [h2, mul_inv]
  ring

/-- `l2NormSq` is invariant under left unitary multiplication. -/
theorem l2NormSq_unitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    l2NormSq (U * A) = l2NormSq A := by
  have hUU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  simp only [l2NormSq, normTrace, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U A, hUU, Matrix.one_mul]

/-- `l2NormSq` is invariant under right unitary multiplication. -/
theorem l2NormSq_mul_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    l2NormSq (A * U) = l2NormSq A := by
  rw [← l2NormSq_conjTranspose, Matrix.conjTranspose_mul,
    l2NormSq_unitary_mul (conjTranspose_mem_unitaryGroup hU), l2NormSq_conjTranspose]

/-- Spectral formula for `Re tr(H * cfc f H)` for any Hermitian matrix `H`. -/
theorem trace_mul_cfc_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    (H * cfc f H).trace.re = ∑ i : ι, hH.eigenvalues i * f (hH.eigenvalues i) := by
  let U := hH.eigenvectorUnitary
  let D := Matrix.diagonal fun i ↦ (hH.eigenvalues i : ℂ)
  let Df := Matrix.diagonal fun i ↦ (f (hH.eigenvalues i) : ℂ)
  have hH_eq : H = Unitary.conjStarAlgAut ℂ _ U D := hH.spectral_theorem
  have hcfc : cfc f H = Unitary.conjStarAlgAut ℂ _ U Df := hH.cfc_eq f
  have htr : (H * cfc f H).trace = (D * Df).trace := by
    rw [hcfc]
    conv_lhs => rw [hH_eq]
    rw [← map_mul, Matrix.trace_conjStarAlgAut]
  rw [htr, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

/-- Spectral formula for `Re tr(cfc f H)` for any Hermitian matrix `H`. -/
theorem trace_cfc_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    (cfc f H).trace.re = ∑ i : ι, f (hH.eigenvalues i) := by
  let U := hH.eigenvectorUnitary
  let Df := Matrix.diagonal fun i ↦ (f (hH.eigenvalues i) : ℂ)
  have hcfc : cfc f H = Unitary.conjStarAlgAut ℂ _ U Df := hH.cfc_eq f
  rw [hcfc, Matrix.trace_conjStarAlgAut, Matrix.trace_diagonal, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _

/-- Unitary equivariance of `cfc`: `cfc f (U * H * Uᴴ) = U * cfc f H * Uᴴ`. -/
theorem cfc_conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (U : Matrix.unitaryGroup ι ℂ) (f : ℝ → ℝ) :
    cfc f ((U : Matrix ι ι ℂ) * H * (U : Matrix ι ι ℂ)ᴴ) =
      (U : Matrix ι ι ℂ) * cfc f H * (U : Matrix ι ι ℂ)ᴴ := by
  let F := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U
  have hFH : F H = (U : Matrix ι ι ℂ) * H * (U : Matrix ι ι ℂ)ᴴ := rfl
  rw [← hFH]
  exact (StarAlgHomClass.map_cfc F f H (H.finite_real_spectrum.continuousOn _)
    F.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
    hH.isSelfAdjoint (hH.isSelfAdjoint.map F)).symm

/-- `cfc` acts entrywise on real diagonal matrices. -/
theorem cfc_diagonal_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal fun i ↦ (d i : ℂ)) = Matrix.diagonal fun i ↦ (f (d i) : ℂ) := by
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (d i : ℂ)
  have hD : D.IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ Complex.conj_ofReal _)
  let U := hD.eigenvectorUnitary
  have hconj : cfc f D = (U : Matrix ι ι ℂ) *
      Matrix.diagonal (fun k ↦ (f (hD.eigenvalues k) : ℂ)) * (U : Matrix ι ι ℂ)ᴴ := hD.cfc_eq f
  have hdiag_mul (i k : ι) :
      ((d i : ℂ) - (hD.eigenvalues k : ℂ)) * (U : Matrix ι ι ℂ) i k = 0 := by
    have hUD : D * (U : Matrix ι ι ℂ) =
        (U : Matrix ι ι ℂ) * Matrix.diagonal (fun k ↦ (hD.eigenvalues k : ℂ)) := by
      have hspec : D = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun k ↦ (hD.eigenvalues k : ℂ)) *
          (U : Matrix ι ι ℂ)ᴴ := hD.spectral_theorem
      conv_lhs => rw [hspec]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, unitary_conjTranspose_mul U, Matrix.mul_one]
    have hij := congrFun (congrFun hUD i) k
    simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
    linear_combination hij
  ext i j
  rw [hconj, Matrix.mul_apply]
  have hterm (k : ι) :
      ((U : Matrix ι ι ℂ) * Matrix.diagonal (fun m ↦ (f (hD.eigenvalues m) : ℂ))) i k =
        (f (d i) : ℂ) * (U : Matrix ι ι ℂ) i k := by
    rw [Matrix.mul_diagonal]
    by_cases hUik : (U : Matrix ι ι ℂ) i k = 0
    · rw [hUik, zero_mul, mul_zero]
    · have hdeq : d i = hD.eigenvalues k := by
        have hsub : (d i : ℂ) - (hD.eigenvalues k : ℂ) = 0 :=
          (mul_eq_zero.mp (hdiag_mul i k)).resolve_right hUik
        exact_mod_cast sub_eq_zero.mp hsub
      rw [hdeq, mul_comm]
  simp_rw [hterm, mul_assoc]
  rw [← Finset.mul_sum]
  have hUU : ∑ k : ι, (U : Matrix ι ι ℂ) i k * (U : Matrix ι ι ℂ)ᴴ k j =
      ((1 : Matrix ι ι ℂ) i j) := by
    rw [← Matrix.mul_apply, unitary_mul_conjTranspose U]
  rw [hUU, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij; simp
  · simp

/-- `cfc` commutes with block-diagonal matrices `fromBlocks M 0 0 N` for Hermitian `M, N`. -/
theorem cfc_fromBlocks_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N : Matrix ι ι ℂ} (hM : M.IsHermitian) (hN : N.IsHermitian) (f : ℝ → ℝ) :
    cfc f (Matrix.fromBlocks M 0 0 N) = Matrix.fromBlocks (cfc f M) 0 0 (cfc f N) := by
  let UM : Matrix ι ι ℂ := hM.eigenvectorUnitary
  let UN : Matrix ι ι ℂ := hN.eigenvectorUnitary
  let W : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := Matrix.fromBlocks UM 0 0 UN
  have hW : W ∈ Matrix.unitaryGroup (ι ⊕ ι) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    simp only [W, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [show UM * UMᴴ = 1 from unitary_mul_conjTranspose hM.eigenvectorUnitary,
      show UN * UNᴴ = 1 from unitary_mul_conjTranspose hN.eigenvectorUnitary,
      Matrix.fromBlocks_one]
  let Wu : Matrix.unitaryGroup (ι ⊕ ι) ℂ := ⟨W, hW⟩
  let d : ι ⊕ ι → ℝ := Sum.elim hM.eigenvalues hN.eigenvalues
  have hD_herm : (Matrix.diagonal fun k ↦ (d k : ℂ)).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun k ↦ Complex.conj_ofReal _)
  have hdiag_block (g : ℝ → ℝ) :
      Matrix.diagonal (fun k : ι ⊕ ι ↦ (g (d k) : ℂ)) =
        Matrix.fromBlocks (Matrix.diagonal fun i ↦ (g (hM.eigenvalues i) : ℂ)) 0 0
          (Matrix.diagonal fun i ↦ (g (hN.eigenvalues i) : ℂ)) := by
    ext x y
    rcases x with i | i <;> rcases y with j | j <;>
      simp [Matrix.diagonal_apply, Matrix.fromBlocks, d]
  have hblock_eq : Matrix.fromBlocks M 0 0 N =
      (Wu : Matrix _ _ ℂ) * Matrix.diagonal (fun k ↦ (d k : ℂ)) * (Wu : Matrix _ _ ℂ)ᴴ := by
    have hdid : (Matrix.diagonal fun k : ι ⊕ ι ↦ (d k : ℂ)) =
        Matrix.fromBlocks (Matrix.diagonal fun i ↦ (hM.eigenvalues i : ℂ)) 0 0
          (Matrix.diagonal fun i ↦ (hN.eigenvalues i : ℂ)) := hdiag_block id
    rw [hdid]
    simp only [Wu, W, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1
    · exact hM.spectral_theorem
    · exact hN.spectral_theorem
  rw [hblock_eq, cfc_conj_unitary hD_herm Wu f, cfc_diagonal_ofReal d f, hdiag_block f]
  simp only [Wu, W, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  congr 1
  · exact (hM.cfc_eq f).symm
  · exact (hN.cfc_eq f).symm

/-- Left unitary invariance of `matrixEntropy2`. -/
theorem matrixEntropy2_unitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    matrixEntropy2 (U * A) = matrixEntropy2 A := by
  have hUU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hprod : (U * A)ᴴ * (U * A) = Aᴴ * A := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A, hUU, Matrix.one_mul]
  simp only [matrixEntropy2, l2NormSq, hprod]

/-- Right unitary invariance of `matrixEntropy2`. -/
theorem matrixEntropy2_mul_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    matrixEntropy2 (A * U) = matrixEntropy2 A := by
  let Uu : Matrix.unitaryGroup ι ℂ := ⟨Uᴴ, conjTranspose_mem_unitaryGroup hU⟩
  have hprod : (A * U)ᴴ * (A * U) = (Uu : Matrix ι ι ℂ) * (Aᴴ * A) * (Uu : Matrix ι ι ℂ)ᴴ := by
    simp only [Uu, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hH : (Aᴴ * A).IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
  have htr : ((A * U)ᴴ * (A * U) * cfc Real.log ((A * U)ᴴ * (A * U))).trace =
      (Aᴴ * A * cfc Real.log (Aᴴ * A)).trace := by
    rw [hprod, cfc_conj_unitary hH Uu Real.log]
    change (Unitary.conjStarAlgAut ℂ _ Uu (Aᴴ * A) *
      Unitary.conjStarAlgAut ℂ _ Uu (cfc Real.log (Aᴴ * A))).trace = _
    rw [← map_mul, Matrix.trace_conjStarAlgAut]
  simp only [matrixEntropy2, normTrace, htr, l2NormSq_mul_unitary A hU]

/-- Adjoint invariance of `matrixEntropy2`: `Ent₂(Aᴴ) = Ent₂(A)`, via polar decomposition. -/
theorem matrixEntropy2_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : matrixEntropy2 Aᴴ = matrixEntropy2 A := by
  obtain ⟨U, hU, hpolar⟩ := Matrix.exists_unitary_polar A
  set P : Matrix ι ι ℂ := CFC.sqrt (Aᴴ * A)
  have hP_herm : P.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))).isHermitian
  have hA : A = U * P := hpolar.symm
  have hAh : Aᴴ = P * Uᴴ := by rw [hA, Matrix.conjTranspose_mul, hP_herm.eq]
  rw [hAh, matrixEntropy2_mul_unitary P (conjTranspose_mem_unitaryGroup hU),
    hA, matrixEntropy2_unitary_mul hU P]

/-- Block-diagonal trace-log identity for `matrixEntropy2 (fromBlocks A 0 0 D)`. -/
theorem matrixEntropy2_fromBlocks_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A D : Matrix ι ι ℂ) :
    matrixEntropy2 (Matrix.fromBlocks A 0 0 D) =
      (normTrace (Aᴴ * A * cfc Real.log (Aᴴ * A)) +
        normTrace (Dᴴ * D * cfc Real.log (Dᴴ * D))) / 2 -
      ((l2NormSq A + l2NormSq D) / 2) * Real.log ((l2NormSq A + l2NormSq D) / 2) := by
  have hl2 : l2NormSq (Matrix.fromBlocks A 0 0 D) = (l2NormSq A + l2NormSq D) / 2 := by
    rw [l2NormSq_fromBlocks]
    simp [l2NormSq, normTrace]
  have hprod : (Matrix.fromBlocks A 0 0 D)ᴴ * Matrix.fromBlocks A 0 0 D =
      Matrix.fromBlocks (Aᴴ * A) 0 0 (Dᴴ * D) := by
    simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  have hcfc := cfc_fromBlocks_diag (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
    (Matrix.posSemidef_conjTranspose_mul_self D).isHermitian Real.log
  rw [matrixEntropy2, hl2, hprod, hcfc]
  congr 1
  simp only [normTrace, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, trace_fromBlocks, Complex.add_re, Fintype.card_sum, Nat.cast_add]
  have h2 : (Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) = 2 * (Fintype.card ι : ℝ) := by ring
  rw [h2, mul_inv]
  ring

/-- Equal-norm off-diagonal block identity: if `‖B‖₂² = ‖C‖₂²`, then
`Ent₂([[0, B], [C, 0]]) = (Ent₂(B) + Ent₂(C)) / 2`. -/
theorem matrixEntropy2_fromBlocks_offDiag_of_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B C : Matrix ι ι ℂ} (hBC : l2NormSq B = l2NormSq C) :
    matrixEntropy2 (Matrix.fromBlocks 0 B C 0) = (matrixEntropy2 B + matrixEntropy2 C) / 2 := by
  let S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := Matrix.fromBlocks 0 1 1 0
  have hS : S ∈ Matrix.unitaryGroup (ι ⊕ ι) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    simp [S, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hmul : S * Matrix.fromBlocks 0 B C 0 = Matrix.fromBlocks C 0 0 B := by
    simp [S, Matrix.fromBlocks_multiply]
  rw [← matrixEntropy2_unitary_mul hS, hmul, matrixEntropy2_fromBlocks_diag, hBC]
  simp only [matrixEntropy2, hBC]
  have havg : (l2NormSq C + l2NormSq C) / 2 = l2NormSq C := by ring
  rw [havg]
  ring

/-- Hermitian dilation `[[0, M], [Mᴴ, 0]]` of an arbitrary matrix `M`. -/
@[expose] def dilateMatrix {ι : Type*} (M : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks 0 M Mᴴ 0

/-- Block-matrix formula for `dilateMatrix`. -/
theorem dilateMatrix_eq_fromBlocks {ι : Type*} (M : Matrix ι ι ℂ) :
    dilateMatrix M = Matrix.fromBlocks 0 M Mᴴ 0 :=
  rfl

theorem dilateMatrix_isHermitian {ι : Type*} (M : Matrix ι ι ℂ) :
    (dilateMatrix M).IsHermitian := by
  simp [Matrix.IsHermitian, dilateMatrix, Matrix.fromBlocks_conjTranspose]

theorem l2NormSq_dilateMatrix {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) :
    l2NormSq (dilateMatrix M) = l2NormSq M := by
  rw [dilateMatrix, l2NormSq_fromBlocks, l2NormSq_conjTranspose]
  simp only [l2NormSq, normTrace, Matrix.conjTranspose_zero, Matrix.trace_zero,
    Complex.zero_re, mul_zero]
  ring

theorem matrixEntropy2_dilateMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) : matrixEntropy2 (dilateMatrix M) = matrixEntropy2 M := by
  rw [dilateMatrix, matrixEntropy2_fromBlocks_offDiag_of_eq (l2NormSq_conjTranspose M).symm,
    matrixEntropy2_conjTranspose]
  ring

/-! ### Compact `[0, 1]` scalar resolvent integrals and spectral inverse -/

/-- Exact compact `[0, 1]` integral representation of `-log x` for `x > 0`. -/
theorem integral_one_sub_div_convex {x : ℝ} (hx : 0 < x) :
    ∫ u in (0 : ℝ)..1, (1 - x) / ((1 - u) * x + u) = -Real.log x := by
  have hpos (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 < (1 - u) * x + u := by
    rcases eq_or_lt_of_le hu.1 with rfl | h
    · simpa using hx
    · nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) hx.le]
  have hcont : ContinuousOn (fun u : ℝ ↦ (1 - x) / ((1 - u) * x + u)) (Icc 0 1) :=
    continuousOn_const.div (by fun_prop) fun u hu ↦ (hpos u hu).ne'
  have hderiv (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun v ↦ Real.log ((1 - v) * x + v)) ((1 - x) / ((1 - u) * x + u)) u := by
    have hu' : u ∈ Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at hu
    have hlin : HasDerivAt (fun v : ℝ ↦ (1 - v) * x + v) (1 - x) u := by
      have h1 : HasDerivAt (fun v : ℝ ↦ (1 - v) * x) ((-1) * x) u :=
        ((hasDerivAt_id' u).const_sub 1).mul_const x
      have h2 := h1.fun_add (hasDerivAt_id' u)
      simpa only [show (-1 : ℝ) * x + 1 = 1 - x by ring] using h2
    exact hlin.log (hpos u hu').ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc zero_le_one)]
  simp [Real.log_one]

/-- Exact compact `[0, 1]` integral `∫₀¹ ((1-u)y + u)⁻² du = y⁻¹` for `y > 0`. -/
theorem integral_inv_convex_sq {y : ℝ} (hy : 0 < y) :
    ∫ u in (0 : ℝ)..1, (1 : ℝ) / ((1 - u) * y + u) ^ 2 = y⁻¹ := by
  have hpos (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 < (1 - u) * y + u := by
    rcases eq_or_lt_of_le hu.1 with rfl | h
    · simpa using hy
    · nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) hy.le]
  have hcont : ContinuousOn (fun u : ℝ ↦ (1 : ℝ) / ((1 - u) * y + u) ^ 2) (Icc 0 1) :=
    continuousOn_const.div ((by fun_prop : ContinuousOn (fun u : ℝ ↦ (1 - u) * y + u) _).pow 2)
      fun u hu ↦ pow_ne_zero 2 (hpos u hu).ne'
  have hderiv (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun v ↦ v / (y * ((1 - v) * y + v)))
        (1 / ((1 - u) * y + u) ^ 2) u := by
    have hu' : u ∈ Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at hu
    have hden : y * ((1 - u) * y + u) ≠ 0 := mul_ne_zero hy.ne' (hpos u hu').ne'
    have hlin : HasDerivAt (fun v : ℝ ↦ y * ((1 - v) * y + v)) (y * (1 - y)) u := by
      have h0 : HasDerivAt (fun v : ℝ ↦ (1 - v) * y) ((-1) * y) u :=
        ((hasDerivAt_id' u).const_sub 1).mul_const y
      have h1 : HasDerivAt (fun v : ℝ ↦ (1 - v) * y + v) (1 - y) u := by
        simpa only [show (-1 : ℝ) * y + 1 = 1 - y by ring] using h0.fun_add (hasDerivAt_id' u)
      exact h1.const_mul y
    have hdiv := (hasDerivAt_id' u).fun_div hlin hden
    have hval : (1 * (y * ((1 - u) * y + u)) - u * (y * (1 - y))) /
        (y * ((1 - u) * y + u)) ^ 2 = 1 / ((1 - u) * y + u) ^ 2 := by
      field_simp [hy.ne', (hpos u hu').ne']
      ring
    simpa only [hval] using hdiv
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc zero_le_one)]
  simp

/-- Exact compact `[0, 1]` integral `∫₀¹ (((1-u)a + u)((1-u)b + u))⁻¹ du`. -/
theorem integral_inv_convex_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ u in (0 : ℝ)..1, (1 : ℝ) / (((1 - u) * a + u) * ((1 - u) * b + u)) =
      if a = b then a⁻¹ else (Real.log a - Real.log b) / (a - b) := by
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    simpa only [sq] using integral_inv_convex_sq ha
  · simp only [hab, ↓reduceIte]
    have hpos (x : ℝ) (hx : 0 < x) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 < (1 - u) * x + u := by
      rcases eq_or_lt_of_le hu.1 with rfl | h
      · simpa using hx
      · nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) hx.le]
    have hcont : ContinuousOn
        (fun u : ℝ ↦ (1 : ℝ) / (((1 - u) * a + u) * ((1 - u) * b + u))) (Icc 0 1) :=
      continuousOn_const.div (by fun_prop) fun u hu ↦
        mul_ne_zero (hpos a ha u hu).ne' (hpos b hb u hu).ne'
    have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
    have hderiv (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun v ↦ (Real.log ((1 - v) * b + v) - Real.log ((1 - v) * a + v)) / (a - b))
          (1 / (((1 - u) * a + u) * ((1 - u) * b + u))) u := by
      have hu' : u ∈ Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at hu
      have hd (x : ℝ) (hx : 0 < x) :
          HasDerivAt (fun v ↦ Real.log ((1 - v) * x + v)) ((1 - x) / ((1 - u) * x + u)) u := by
        have h0 : HasDerivAt (fun v : ℝ ↦ (1 - v) * x) ((-1) * x) u :=
          ((hasDerivAt_id' u).const_sub 1).mul_const x
        have hlin : HasDerivAt (fun v : ℝ ↦ (1 - v) * x + v) (1 - x) u := by
          simpa only [show (-1 : ℝ) * x + 1 = 1 - x by ring] using h0.fun_add (hasDerivAt_id' u)
        exact hlin.log (hpos x hx u hu').ne'
      have hdiff := ((hd b hb).fun_sub (hd a ha)).div_const (a - b)
      have ha_ne := (hpos a ha u hu').ne'
      have hb_ne := (hpos b hb u hu').ne'
      have hval : ((1 - b) / ((1 - u) * b + u) - (1 - a) / ((1 - u) * a + u)) / (a - b) =
          1 / (((1 - u) * a + u) * ((1 - u) * b + u)) := by
        rw [div_sub_div _ _ hb_ne ha_ne, div_div,
          div_eq_div_iff (mul_ne_zero (mul_ne_zero hb_ne ha_ne) hsub) (mul_ne_zero ha_ne hb_ne)]
        ring
      simpa only [hval] using hdiff
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable_of_Icc zero_le_one)]
    simp only [sub_self, zero_mul, zero_add, Real.log_one, sub_zero, one_mul, add_zero]
    ring

/-- Convex combination `(1 - u) • X + u • 1` of a positive definite matrix `X` and `1` is
positive definite for every `u ∈ [0, 1]`. -/
theorem posDef_convex_one {κ : Type*} [DecidableEq κ]
    {X : Matrix κ κ ℂ} (hX : X.PosDef) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ((1 - u) • X + u • (1 : Matrix κ κ ℂ)).PosDef := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · simpa using hX
  · rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · simpa using (Matrix.PosDef.one : (1 : Matrix κ κ ℂ).PosDef).smul (by norm_num : (0 : ℝ) < 1)
    · exact (hX.smul (sub_pos.mpr hu1)).add
        ((Matrix.PosDef.one : (1 : Matrix κ κ ℂ).PosDef).smul hu0)

/-- Spectral factorization of `((1 - u) • (U * diagonal d * Uᴴ) + u • 1)⁻¹` for any unitary `U`
and strictly positive spectrum `d`. -/
theorem convex_one_inv_eq_spectral {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Matrix.unitaryGroup κ ℂ) {d : κ → ℝ} (hd : ∀ k, 0 < d k)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ((1 - u) • ((U : Matrix κ κ ℂ) * Matrix.diagonal (fun k ↦ (d k : ℂ)) * (U : Matrix κ κ ℂ)ᴴ) +
      u • (1 : Matrix κ κ ℂ))⁻¹ =
      (U : Matrix κ κ ℂ) * Matrix.diagonal (fun k ↦ (((1 - u) * d k + u : ℝ) : ℂ)⁻¹) *
        (U : Matrix κ κ ℂ)ᴴ := by
  have hpos (k : κ) : 0 < (1 - u) * d k + u := by
    rcases eq_or_lt_of_le hu.1 with rfl | h0
    · simpa using hd k
    · nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (hd k).le]
  have h1 : (1 : Matrix κ κ ℂ) = (U : Matrix κ κ ℂ) * 1 * (U : Matrix κ κ ℂ)ᴴ := by
    rw [Matrix.mul_one, unitary_mul_conjTranspose U]
  have hcomb : (1 - u) • ((U : Matrix κ κ ℂ) * Matrix.diagonal (fun k ↦ (d k : ℂ)) *
        (U : Matrix κ κ ℂ)ᴴ) + u • (1 : Matrix κ κ ℂ) =
      (U : Matrix κ κ ℂ) * Matrix.diagonal (fun k ↦ (((1 - u) * d k + u : ℝ) : ℂ)) *
        (U : Matrix κ κ ℂ)ᴴ := by
    conv_lhs => rw [h1]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply,
      Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
    by_cases hij : i = j <;> simp [hij]
  refine Matrix.inv_eq_right_inv ?_
  rw [hcomb]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U : Matrix κ κ ℂ)ᴴ (U : Matrix κ κ ℂ),
    unitary_conjTranspose_mul U, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  have hdd : Matrix.diagonal (fun k ↦ (((1 - u) * d k + u : ℝ) : ℂ) *
      (((1 - u) * d k + u : ℝ) : ℂ)⁻¹) = 1 := by
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hpos i).ne')]
    · simp [hij]
  rw [hdd, Matrix.one_mul, unitary_mul_conjTranspose U]

/-- Resolvent inequality for positive definite matrices:
`Re ⟨ψ, (B⁻¹ - A⁻¹) ψ⟩ ≤ Re ⟨ψ, B⁻¹ (A - B) B⁻¹ ψ⟩`. -/
private theorem re_dotProduct_inv_sub_inv_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A B : Matrix κ κ ℂ} (hA : A.PosDef) (hB : B.PosDef) (ψ : κ → ℂ) :
    (star ψ ⬝ᵥ (B⁻¹ - A⁻¹) *ᵥ ψ).re ≤
      (star ψ ⬝ᵥ (B⁻¹ * (A - B) * B⁻¹) *ᵥ ψ).re := by
  have hAA : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hAA' : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hBB : B * B⁻¹ = 1 :=
    Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit)
  let M : Matrix κ κ ℂ := A * B⁻¹ - 1
  have hM_adj : Mᴴ = B⁻¹ * A - 1 := by
    simp only [M, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_one,
      hA.isHermitian.eq, hB.inv.isHermitian.eq]
  have hid : Mᴴ * A⁻¹ * M = B⁻¹ * (A - B) * B⁻¹ - (B⁻¹ - A⁻¹) := by
    calc Mᴴ * A⁻¹ * M
        = (B⁻¹ * A - 1) * A⁻¹ * (A * B⁻¹ - 1) := by rw [hM_adj]
      _ = (B⁻¹ * (A * A⁻¹) - A⁻¹) * (A * B⁻¹ - 1) := by
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = (B⁻¹ - A⁻¹) * (A * B⁻¹ - 1) := by rw [hAA, Matrix.mul_one]
      _ = B⁻¹ * A * B⁻¹ - B⁻¹ - (A⁻¹ * A) * B⁻¹ + A⁻¹ := by
            rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
            abel
      _ = B⁻¹ * A * B⁻¹ - B⁻¹ * (B * B⁻¹) - (B⁻¹ - A⁻¹) := by
            rw [hAA', hBB, Matrix.one_mul, Matrix.mul_one]
            abel
      _ = B⁻¹ * (A - B) * B⁻¹ - (B⁻¹ - A⁻¹) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hnn : 0 ≤ (star (M *ᵥ ψ) ⬝ᵥ A⁻¹ *ᵥ (M *ᵥ ψ)).re := hA.inv.posSemidef.re_dotProduct_nonneg _
  have hrew : star (M *ᵥ ψ) ⬝ᵥ A⁻¹ *ᵥ (M *ᵥ ψ) = star ψ ⬝ᵥ (Mᴴ * A⁻¹ * M) *ᵥ ψ := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  rw [hrew, hid, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hnn
  linarith

/-- Spectral quadratic form of `((1 - u) • X + u • 1)⁻¹` for positive definite `X`. -/
private theorem dotProduct_convex_inv_eq_sum {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Matrix κ κ ℂ} (hX : X.PosDef) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ψ : κ → ℂ) :
    (star ψ ⬝ᵥ ((1 - u) • X + u • (1 : Matrix κ κ ℂ))⁻¹ *ᵥ ψ).re =
      ∑ k : κ, ‖((hX.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ)ᴴ *ᵥ ψ) k‖ ^ 2 /
        ((1 - u) * hX.isHermitian.eigenvalues k + u) := by
  let U := hX.isHermitian.eigenvectorUnitary
  let d := hX.isHermitian.eigenvalues
  let Dinv : Matrix κ κ ℂ := Matrix.diagonal fun k ↦ (((1 - u) * d k + u : ℝ) : ℂ)⁻¹
  have hinv : ((1 - u) • X + u • (1 : Matrix κ κ ℂ))⁻¹ =
      (U : Matrix κ κ ℂ) * Dinv * (U : Matrix κ κ ℂ)ᴴ := by
    conv_lhs => rw [hX.isHermitian.spectral_theorem]
    exact convex_one_inv_eq_spectral U hX.eigenvalues_pos hu
  rw [hinv]
  let w : κ → ℂ := (U : Matrix κ κ ℂ)ᴴ *ᵥ ψ
  have hrew : star ψ ⬝ᵥ ((U : Matrix κ κ ℂ) * Dinv * (U : Matrix κ κ ℂ)ᴴ) *ᵥ ψ =
      star w ⬝ᵥ Dinv *ᵥ w := by
    simp only [w, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  rw [hrew]
  simp only [Dinv, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc, mul_comm (star (w k)) (((((1 - u) * d k + u : ℝ) : ℂ)⁻¹)), mul_assoc,
    mul_comm (star (w k)) (w k), Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re, div_eq_mul_inv, mul_comm]

/-- Spectral quadratic form of `cfc f X` for Hermitian `X`. -/
private theorem dotProduct_cfc_eq_sum {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Matrix κ κ ℂ} (hX : X.IsHermitian) (f : ℝ → ℝ) (ψ : κ → ℂ) :
    (star ψ ⬝ᵥ cfc f X *ᵥ ψ).re =
      ∑ k : κ, ‖((hX.eigenvectorUnitary : Matrix κ κ ℂ)ᴴ *ᵥ ψ) k‖ ^ 2 * f (hX.eigenvalues k) := by
  let U := hX.eigenvectorUnitary
  let w : κ → ℂ := (U : Matrix κ κ ℂ)ᴴ *ᵥ ψ
  have hcfc : cfc f X = (U : Matrix κ κ ℂ) *
      Matrix.diagonal (fun k ↦ (f (hX.eigenvalues k) : ℂ)) * (U : Matrix κ κ ℂ)ᴴ := hX.cfc_eq f
  rw [hcfc]
  have hrew : star ψ ⬝ᵥ ((U : Matrix κ κ ℂ) *
      Matrix.diagonal (fun k ↦ (f (hX.eigenvalues k) : ℂ)) * (U : Matrix κ κ ℂ)ᴴ) *ᵥ ψ =
      star w ⬝ᵥ Matrix.diagonal (fun k ↦ (f (hX.eigenvalues k) : ℂ)) *ᵥ w := by
    simp only [w, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  rw [hrew]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc, mul_comm (star (w k)) ((f (hX.eigenvalues k) : ℂ)), mul_assoc,
    mul_comm (star (w k)) (w k), Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

/-- Compact `[0, 1]` operator-concavity upper bound for `log`:
for positive definite `X, Y` and any vector `ψ`,
`Re ⟨ψ, (log X - log Y) ψ⟩ ≤ ∫₀¹ Re ⟨ψ, Y_u⁻¹ (X - Y) Y_u⁻¹ ψ⟩ du`
where `Y_u = (1 - u) • Y + u • 1`. -/
theorem re_dotProduct_cfc_log_sub_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X Y : Matrix κ κ ℂ} (hX : X.PosDef) (hY : Y.PosDef) (ψ : κ → ℂ) :
    (star ψ ⬝ᵥ (cfc Real.log X - cfc Real.log Y) *ᵥ ψ).re ≤
      ∫ u in (0 : ℝ)..1,
        (star ψ ⬝ᵥ (((1 - u) • Y + u • (1 : Matrix κ κ ℂ))⁻¹ * (X - Y) *
          ((1 - u) • Y + u • (1 : Matrix κ κ ℂ))⁻¹) *ᵥ ψ).re := by
  let U := hX.isHermitian.eigenvectorUnitary
  let V := hY.isHermitian.eigenvectorUnitary
  let x := hX.isHermitian.eigenvalues
  let y := hY.isHermitian.eigenvalues
  let a (k : κ) : ℝ := ‖((U : Matrix κ κ ℂ)ᴴ *ᵥ ψ) k‖ ^ 2
  let b (k : κ) : ℝ := ‖((V : Matrix κ κ ℂ)ᴴ *ᵥ ψ) k‖ ^ 2
  have hsum_eq : ∑ k : κ, a k = ∑ k : κ, b k := by
    have hnorm (W : Matrix.unitaryGroup κ ℂ) :
        ∑ k : κ, ‖((W : Matrix κ κ ℂ)ᴴ *ᵥ ψ) k‖ ^ 2 = ∑ k : κ, ‖ψ k‖ ^ 2 := by
      have h1 : (star ((W : Matrix κ κ ℂ)ᴴ *ᵥ ψ) ⬝ᵥ ((W : Matrix κ κ ℂ)ᴴ *ᵥ ψ)).re =
          (star ψ ⬝ᵥ ψ).re := by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
          Matrix.vecMul_vecMul, unitary_mul_conjTranspose W, Matrix.vecMul_one]
      have h2 (v : κ → ℂ) : (star v ⬝ᵥ v).re = ∑ k : κ, ‖v k‖ ^ 2 := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_re]
      rw [← h2, ← h2, h1]
    exact (hnorm U).trans (hnorm V).symm
  let L (u : ℝ) : ℝ :=
    (∑ k : κ, b k * ((1 - y k) / ((1 - u) * y k + u))) -
    (∑ k : κ, a k * ((1 - x k) / ((1 - u) * x k + u)))
  let R (u : ℝ) : ℝ :=
    (star ψ ⬝ᵥ (((1 - u) • Y + u • (1 : Matrix κ κ ℂ))⁻¹ * (X - Y) *
      ((1 - u) • Y + u • (1 : Matrix κ κ ℂ))⁻¹) *ᵥ ψ).re
  have hpos_val (z : ℝ) (hz : 0 < z) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 < (1 - u) * z + u := by
    rcases eq_or_lt_of_le hu.1 with rfl | h0
    · simpa using hz
    · nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) hz.le]
  have hL_int : IntervalIntegrable L volume 0 1 := by
    have hcont : ContinuousOn L (Icc 0 1) := by
      refine ContinuousOn.sub ?_ ?_
      · exact continuousOn_finsetSum _ fun k _ ↦ continuousOn_const.mul
          (continuousOn_const.div (by fun_prop) fun u hu ↦
            (hpos_val (y k) (hY.eigenvalues_pos k) u hu).ne')
      · exact continuousOn_finsetSum _ fun k _ ↦ continuousOn_const.mul
          (continuousOn_const.div (by fun_prop) fun u hu ↦
            (hpos_val (x k) (hX.eigenvalues_pos k) u hu).ne')
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  have hL_eval : ∫ u in (0 : ℝ)..1, L u =
      (star ψ ⬝ᵥ (cfc Real.log X - cfc Real.log Y) *ᵥ ψ).re := by
    have hi_b (k : κ) : IntervalIntegrable
        (fun u ↦ b k * ((1 - y k) / ((1 - u) * y k + u))) volume 0 1 :=
      (continuousOn_const.mul (continuousOn_const.div (by fun_prop) fun u hu ↦
        (hpos_val (y k) (hY.eigenvalues_pos k) u hu).ne')).intervalIntegrable_of_Icc zero_le_one
    have hi_a (k : κ) : IntervalIntegrable
        (fun u ↦ a k * ((1 - x k) / ((1 - u) * x k + u))) volume 0 1 :=
      (continuousOn_const.mul (continuousOn_const.div (by fun_prop) fun u hu ↦
        (hpos_val (x k) (hX.eigenvalues_pos k) u hu).ne')).intervalIntegrable_of_Icc zero_le_one
    have hsum_b : IntervalIntegrable (fun u ↦ ∑ k : κ, b k * ((1 - y k) / ((1 - u) * y k + u)))
        volume 0 1 := by
      convert IntervalIntegrable.sum univ fun k _ ↦ hi_b k using 1
      ext u; simp [Finset.sum_apply]
    have hsum_a : IntervalIntegrable (fun u ↦ ∑ k : κ, a k * ((1 - x k) / ((1 - u) * x k + u)))
        volume 0 1 := by
      convert IntervalIntegrable.sum univ fun k _ ↦ hi_a k using 1
      ext u; simp [Finset.sum_apply]
    simp only [L]
    rw [intervalIntegral.integral_sub hsum_b hsum_a,
      intervalIntegral.integral_finsetSum fun k _ ↦ hi_b k,
      intervalIntegral.integral_finsetSum fun k _ ↦ hi_a k]
    have hIy (k : κ) : ∫ u in (0 : ℝ)..1, (1 - y k) / ((1 - u) * y k + u) = -Real.log (y k) :=
      integral_one_sub_div_convex (hY.eigenvalues_pos k)
    have hIx (k : κ) : ∫ u in (0 : ℝ)..1, (1 - x k) / ((1 - u) * x k + u) = -Real.log (x k) :=
      integral_one_sub_div_convex (hX.eigenvalues_pos k)
    simp_rw [intervalIntegral.integral_const_mul, hIy, hIx]
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re,
      dotProduct_cfc_eq_sum hX.isHermitian Real.log ψ,
      dotProduct_cfc_eq_sum hY.isHermitian Real.log ψ]
    have hneg_b : ∑ k : κ, b k * -Real.log (y k) = -(∑ k : κ, b k * Real.log (y k)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hneg_a : ∑ k : κ, a k * -Real.log (x k) = -(∑ k : κ, a k * Real.log (x k)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hneg_b, hneg_a]
    ring
  have hR_cont : ContinuousOn R (Icc 0 1) := by
    let w (u : ℝ) (k : κ) : ℂ :=
      ((V : Matrix κ κ ℂ)ᴴ *ᵥ ψ) k / (((1 - u) * y k + u : ℝ) : ℂ)
    have hR_eq (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
        R u = (star (w u) ⬝ᵥ ((V : Matrix κ κ ℂ)ᴴ * (X - Y) * (V : Matrix κ κ ℂ)) *ᵥ w u).re := by
      have hYu : ((1 - u) • Y + u • (1 : Matrix κ κ ℂ))⁻¹ =
          (V : Matrix κ κ ℂ) *
            Matrix.diagonal (fun k ↦ (((1 - u) * y k + u : ℝ) : ℂ)⁻¹) *
            (V : Matrix κ κ ℂ)ᴴ := by
        conv_lhs => rw [hY.isHermitian.spectral_theorem]
        exact convex_one_inv_eq_spectral V hY.eigenvalues_pos hu
      have hw : Matrix.diagonal (fun k ↦ (((1 - u) * y k + u : ℝ) : ℂ)⁻¹) *ᵥ
          ((V : Matrix κ κ ℂ)ᴴ *ᵥ ψ) = w u := by
        ext k; simp [w, Matrix.mulVec_diagonal, div_eq_mul_inv, mul_comm]
      have hYu_vec : ((1 - u) • Y + u • (1 : Matrix κ κ ℂ))⁻¹ *ᵥ ψ =
          (V : Matrix κ κ ℂ) *ᵥ w u := by
        rw [hYu, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hw]
      have hYu_herm : (((1 - u) • Y + u • (1 : Matrix κ κ ℂ))⁻¹).IsHermitian :=
        (posDef_convex_one hY hu).inv.isHermitian
      have hstar_vec : star ψ ᵥ* ((1 - u) • Y + u • (1 : Matrix κ κ ℂ))⁻¹ =
          star (((1 - u) • Y + u • (1 : Matrix κ κ ℂ))⁻¹ *ᵥ ψ) := by
        rw [Matrix.star_mulVec, hYu_herm.eq]
      simp only [R]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hYu_vec,
        Matrix.dotProduct_mulVec, hstar_vec, hYu_vec, Matrix.star_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_assoc]
    refine ContinuousOn.congr ?_ hR_eq
    have hw_cont (k : κ) : ContinuousOn (fun u : ℝ ↦ w u k) (Icc 0 1) :=
      continuousOn_const.div (Complex.continuous_ofReal.comp_continuousOn (by fun_prop))
        fun u hu ↦ Complex.ofReal_ne_zero.mpr (hpos_val (y k) (hY.eigenvalues_pos k) u hu).ne'
    refine Complex.continuous_re.comp_continuousOn ?_
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    exact continuousOn_finsetSum _ fun k _ ↦
      (continuous_star.comp_continuousOn (hw_cont k)).mul
        (continuousOn_finsetSum _ fun l _ ↦ continuousOn_const.mul (hw_cont l))
  have hmono (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : L u ≤ R u := by
    have hu_cc : u ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hu
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    let Xu := (1 - u) • X + u • (1 : Matrix κ κ ℂ)
    let Yu := (1 - u) • Y + u • (1 : Matrix κ κ ℂ)
    have hL_eq : L u = (1 - u)⁻¹ * (star ψ ⬝ᵥ (Yu⁻¹ - Xu⁻¹) *ᵥ ψ).re := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re,
        dotProduct_convex_inv_eq_sum hY hu_cc ψ, dotProduct_convex_inv_eq_sum hX hu_cc ψ]
      have hterm (z : ℝ) (hz : 0 < z) :
          (1 - u)⁻¹ * (1 / ((1 - u) * z + u) - 1) = (1 - z) / ((1 - u) * z + u) := by
        have hp := (hpos_val z hz u hu_cc).ne'
        field_simp [h1u.ne', hp]
        ring
      have hsb : ∑ k : κ, b k * ((1 - y k) / ((1 - u) * y k + u)) =
          (1 - u)⁻¹ * ((∑ k : κ, b k / ((1 - u) * y k + u)) - ∑ k : κ, b k) := by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← hterm (y k) (hY.eigenvalues_pos k), div_eq_mul_inv]
        ring
      have hsa : ∑ k : κ, a k * ((1 - x k) / ((1 - u) * x k + u)) =
          (1 - u)⁻¹ * ((∑ k : κ, a k / ((1 - u) * x k + u)) - ∑ k : κ, a k) := by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← hterm (x k) (hX.eigenvalues_pos k), div_eq_mul_inv]
        ring
      simp only [L]
      rw [hsb, hsa, hsum_eq]
      ring
    have hineq := re_dotProduct_inv_sub_inv_le (posDef_convex_one hX hu_cc)
      (posDef_convex_one hY hu_cc) ψ
    have hdiff : Xu - Yu = (1 - u) • (X - Y) := by
      simp only [Xu, Yu, smul_sub]; abel
    have hR_eq : (1 - u)⁻¹ * (star ψ ⬝ᵥ (Yu⁻¹ * (Xu - Yu) * Yu⁻¹) *ᵥ ψ).re = R u := by
      rw [hdiff, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul]
      have hre_s : ((1 - u) • (star ψ ⬝ᵥ (Yu⁻¹ * (X - Y) * Yu⁻¹) *ᵥ ψ)).re =
          (1 - u) * R u := Complex.reLm.map_smul (1 - u) _
      rw [hre_s, ← mul_assoc, inv_mul_cancel₀ h1u.ne', one_mul]
    rw [hL_eq, ← hR_eq]
    exact mul_le_mul_of_nonneg_left hineq (inv_nonneg.mpr h1u.le)
  rw [← hL_eval]
  exact intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hL_int
    (hR_cont.intervalIntegrable_of_Icc zero_le_one) hmono

/-! ### Step 2: Bipartite log-mean matrix entropy inequality -/

/-- Bipartite log-mean matrix entropy inequality: for positive weights `a` with `∑ a = 1`
and Hermitian `W` with `∑ |W i j|² = 1`,
`∑_{i,j} ‖W i j‖² log((a i + a j) / 2) ≤ Re tr(W² log(W²))`. -/
theorem sum_normSq_mul_log_avg_le_trace_sq_log_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) (ha_sum : ∑ i : ι, a i = 1)
    {W : Matrix ι ι ℂ} (hW : W.IsHermitian) (hW_norm : (W * W).trace.re = 1) :
    ∑ i : ι, ∑ j : ι, ‖W i j‖ ^ 2 * Real.log ((a i + a j) / 2) ≤
      (W * W * cfc Real.log (W * W)).trace.re := by
  let U := hW.eigenvectorUnitary
  let μ := hW.eigenvalues
  let lam (k : ι) : ℝ := μ k ^ 2
  have hW2 : W * W = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun k ↦ (lam k : ℂ)) *
      (U : Matrix ι ι ℂ)ᴴ := by
    have hspec : W = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun k ↦ (μ k : ℂ)) *
        (U : Matrix ι ι ℂ)ᴴ := hW.spectral_theorem
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Matrix ι ι ℂ)ᴴ (U : Matrix ι ι ℂ),
      unitary_conjTranspose_mul U, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    congr 2; ext i j
    simp only [Matrix.diagonal_apply, lam, sq, Complex.ofReal_mul]
  have hlam_sum : ∑ k : ι, lam k = 1 := by
    have htr : (W * W).trace.re = ∑ k : ι, lam k := by
      rw [hW2]
      change (Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal fun k ↦ (lam k : ℂ))).trace.re = _
      rw [Matrix.trace_conjStarAlgAut, Matrix.trace_diagonal, Complex.re_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Complex.ofReal_re _
    linarith
  have hRHS_eq : (W * W * cfc Real.log (W * W)).trace.re = ∑ k : ι, lam k * Real.log (lam k) := by
    have hD_herm : (Matrix.diagonal fun k ↦ (lam k : ℂ)).IsHermitian :=
      Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun k ↦ Complex.conj_ofReal _)
    rw [hW2, cfc_conj_unitary hD_herm U Real.log, cfc_diagonal_ofReal lam Real.log]
    change (Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal fun k ↦ (lam k : ℂ)) *
      Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal fun k ↦ (Real.log (lam k) : ℂ))).trace.re = _
    rw [← map_mul, Matrix.trace_conjStarAlgAut, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← Complex.ofReal_mul, Complex.ofReal_re]
  -- Prove for every η > 0: LHS ≤ ∑ k, lam k * log (lam k + η)
  have hbound_eta (η : ℝ) (hη : 0 < η) :
      ∑ i : ι, ∑ j : ι, ‖W i j‖ ^ 2 * Real.log ((a i + a j) / 2) ≤
        ∑ k : ι, lam k * Real.log (lam k + η) := by
    let ψ : ι × ι → ℂ := fun p ↦ W p.1 p.2
    let X : Matrix (ι × ι) (ι × ι) ℂ :=
      Matrix.diagonal fun p ↦ (((a p.1 + a p.2) / 2 : ℝ) : ℂ)
    have hX : X.PosDef := Matrix.PosDef.diagonal fun p ↦ by
      exact_mod_cast div_pos (add_pos (ha p.1) (ha p.2)) (by norm_num)
    let Ubar : Matrix ι ι ℂ := (U : Matrix ι ι ℂ).map (starRingEnd ℂ)
    let Uk : Matrix (ι × ι) (ι × ι) ℂ := (U : Matrix ι ι ℂ) ⊗ₖ Ubar
    have hUbar_mul_star : Ubar * Ubarᴴ = 1 := by
      ext i j
      have hij := congrArg (starRingEnd ℂ) (congrFun (congrFun (unitary_mul_conjTranspose U) i) j)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, map_sum,
        map_mul, Complex.star_def, Complex.conj_conj, apply_ite (starRingEnd ℂ), map_one,
        map_zero] at hij
      simpa only [Ubar, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
        Matrix.one_apply, Complex.star_def, Complex.conj_conj] using hij
    have hUk : Uk ∈ Matrix.unitaryGroup (ι × ι) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      simp only [Uk, Matrix.conjTranspose_kronecker]
      rw [← Matrix.mul_kronecker_mul, unitary_mul_conjTranspose U, hUbar_mul_star,
        Matrix.one_kronecker_one]
    let Uku : Matrix.unitaryGroup (ι × ι) ℂ := ⟨Uk, hUk⟩
    let dY (p : ι × ι) : ℝ := Real.sqrt (lam p.1 + η) * Real.sqrt (lam p.2 + η)
    have hdY_pos (p : ι × ι) : 0 < dY p :=
      mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))
    have hdY_diag (k : ι) : dY (k, k) = lam k + η := Real.mul_self_sqrt (by positivity)
    let DY : Matrix (ι × ι) (ι × ι) ℂ := Matrix.diagonal fun p ↦ (dY p : ℂ)
    have hDY : DY.PosDef := Matrix.PosDef.diagonal fun p ↦ by exact_mod_cast hdY_pos p
    let Y : Matrix (ι × ι) (ι × ι) ℂ := (Uku : Matrix _ _ ℂ) * DY * (Uku : Matrix _ _ ℂ)ᴴ
    have hUku_unit : IsUnit (Uku : Matrix (ι × ι) (ι × ι) ℂ) :=
      ⟨⟨Uku, (Uku : Matrix (ι × ι) (ι × ι) ℂ)ᴴ,
        unitary_mul_conjTranspose Uku, unitary_conjTranspose_mul Uku⟩, rfl⟩
    have hY : Y.PosDef :=
      hDY.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hUku_unit)
    have hUku_psi (p : ι × ι) : ((Uku : Matrix _ _ ℂ)ᴴ *ᵥ ψ) p =
        if p.1 = p.2 then (μ p.1 : ℂ) else 0 := by
      have hdiagW : (U : Matrix ι ι ℂ)ᴴ * W * (U : Matrix ι ι ℂ) =
          Matrix.diagonal fun k ↦ (μ k : ℂ) := by
        have hspec : W = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun k ↦ (μ k : ℂ)) *
            (U : Matrix ι ι ℂ)ᴴ := hW.spectral_theorem
        conv_lhs => rw [hspec]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (U : Matrix ι ι ℂ)ᴴ (U : Matrix ι ι ℂ),
          unitary_conjTranspose_mul U, Matrix.one_mul, Matrix.mul_one]
      have hval := congrFun (congrFun hdiagW p.1) p.2
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply] at hval
      rw [← hval]
      simp only [Matrix.mulVec, dotProduct, Uku, Uk, Matrix.kroneckerMap_apply,
        Matrix.conjTranspose_apply, Ubar, Matrix.map_apply, Complex.star_def, map_mul,
        Complex.conj_conj, ψ, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hLHS_eq : (star ψ ⬝ᵥ cfc Real.log X *ᵥ ψ).re =
        ∑ i : ι, ∑ j : ι, ‖W i j‖ ^ 2 * Real.log ((a i + a j) / 2) := by
      rw [cfc_diagonal_ofReal (fun p : ι × ι ↦ (a p.1 + a p.2) / 2) Real.log]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, ψ, Complex.re_sum,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, mul_comm (star (W i j)) _, mul_assoc, mul_comm (star (W i j)) (W i j),
        Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
    have hY_log : (star ψ ⬝ᵥ cfc Real.log Y *ᵥ ψ).re =
        ∑ k : ι, lam k * Real.log (lam k + η) := by
      rw [show Y = (Uku : Matrix _ _ ℂ) * DY * (Uku : Matrix _ _ ℂ)ᴴ from rfl,
        cfc_conj_unitary hDY.isHermitian Uku Real.log,
        cfc_diagonal_ofReal dY Real.log]
      let w : ι × ι → ℂ := (Uku : Matrix _ _ ℂ)ᴴ *ᵥ ψ
      have hrew : star ψ ⬝ᵥ ((Uku : Matrix _ _ ℂ) *
          Matrix.diagonal (fun p ↦ (Real.log (dY p) : ℂ)) * (Uku : Matrix _ _ ℂ)ᴴ) *ᵥ ψ =
          star w ⬝ᵥ Matrix.diagonal (fun p ↦ (Real.log (dY p) : ℂ)) *ᵥ w := by
        simp only [w, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
          ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      rw [hrew]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp only [w, hUku_psi, ↓reduceIte, hdY_diag, Complex.star_def, Complex.conj_ofReal,
          ← Complex.ofReal_mul, Complex.ofReal_re, lam, sq]
        ring
      · intro l _ hlk; simp [w, hUku_psi, Ne.symm hlk]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hineq := re_dotProduct_cfc_log_sub_le hX hY ψ
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hLHS_eq, hY_log] at hineq
    have hRHS_nonpos : ∫ u in (0 : ℝ)..1,
        (star ψ ⬝ᵥ (((1 - u) • Y + u • (1 : Matrix (ι × ι) (ι × ι) ℂ))⁻¹ * (X - Y) *
          ((1 - u) • Y + u • (1 : Matrix (ι × ι) (ι × ι) ℂ))⁻¹) *ᵥ ψ).re ≤ 0 := by
      have hpt (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
          (star ψ ⬝ᵥ (((1 - u) • Y + u • (1 : Matrix (ι × ι) (ι × ι) ℂ))⁻¹ * (X - Y) *
            ((1 - u) • Y + u • (1 : Matrix (ι × ι) (ι × ι) ℂ))⁻¹) *ᵥ ψ).re =
          ∑ k : ι, (lam k * ((∑ i : ι, a i * ‖(U : Matrix ι ι ℂ) i k‖ ^ 2) - (lam k + η))) *
            (1 / ((1 - u) * (lam k + η) + u) ^ 2) := by
        let c (k : ι) : ℝ := μ k / ((1 - u) * (lam k + η) + u)
        let w : ι × ι → ℂ := fun p ↦ if p.1 = p.2 then (c p.1 : ℂ) else 0
        have hYu_inv : ((1 - u) • Y + u • (1 : Matrix (ι × ι) (ι × ι) ℂ))⁻¹ =
            (Uku : Matrix _ _ ℂ) *
              Matrix.diagonal (fun p ↦ (((1 - u) * dY p + u : ℝ) : ℂ)⁻¹) *
              (Uku : Matrix _ _ ℂ)ᴴ :=
          convex_one_inv_eq_spectral Uku hdY_pos hu
        have hYu_psi : ((1 - u) • Y + u • (1 : Matrix (ι × ι) (ι × ι) ℂ))⁻¹ *ᵥ ψ =
            (Uku : Matrix _ _ ℂ) *ᵥ w := by
          rw [hYu_inv, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          congr 1; ext p
          simp only [Matrix.mulVec_diagonal, hUku_psi, w, c]
          by_cases hp : p.1 = p.2
          · rw [ite_eq_left hp, ite_eq_left hp]
            have hdp : dY p = lam p.1 + η := by
              rw [show p = (p.1, p.1) from Prod.ext rfl hp.symm, hdY_diag]
            rw [hdp, Complex.ofReal_div, div_eq_mul_inv, mul_comm]
          · simp [hp]
        have hYu_herm : (((1 - u) • Y + u • (1 : Matrix (ι × ι) (ι × ι) ℂ))⁻¹).IsHermitian :=
          (posDef_convex_one hY hu).inv.isHermitian
        have hstar_vec : star ψ ᵥ* ((1 - u) • Y + u • (1 : Matrix (ι × ι) (ι × ι) ℂ))⁻¹ =
            star (((1 - u) • Y + u • (1 : Matrix (ι × ι) (ι × ι) ℂ))⁻¹ *ᵥ ψ) := by
          rw [Matrix.star_mulVec, hYu_herm.eq]
        have hquad : star ψ ⬝ᵥ (((1 - u) • Y + u • (1 : Matrix (ι × ι) (ι × ι) ℂ))⁻¹ *
            (X - Y) * ((1 - u) • Y + u • (1 : Matrix (ι × ι) (ι × ι) ℂ))⁻¹) *ᵥ ψ =
            star ((Uku : Matrix _ _ ℂ) *ᵥ w) ⬝ᵥ X *ᵥ ((Uku : Matrix _ _ ℂ) *ᵥ w) -
            star w ⬝ᵥ DY *ᵥ w := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hYu_psi,
            Matrix.dotProduct_mulVec, hstar_vec, hYu_psi, Matrix.sub_mulVec, dotProduct_sub]
          congr 1
          simp only [Y, Matrix.star_mulVec, Matrix.mul_assoc, ← Matrix.dotProduct_mulVec,
            Matrix.mulVec_mulVec]
          rw [unitary_conjTranspose_mul Uku, Matrix.mul_one,
            ← Matrix.mul_assoc (Uku : Matrix (ι × ι) (ι × ι) ℂ)ᴴ,
            unitary_conjTranspose_mul Uku, Matrix.one_mul]
        rw [hquad, Complex.sub_re]
        have htermY : (star w ⬝ᵥ DY *ᵥ w).re = ∑ k : ι, c k ^ 2 * (lam k + η) := by
          simp only [DY, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum,
            Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_eq_single k]
          · simp only [w, ↓reduceIte, hdY_diag, Complex.star_def, Complex.conj_ofReal,
              ← Complex.ofReal_mul, Complex.ofReal_re, sq]
            ring
          · intro l _ hlk; simp [w, Ne.symm hlk]
          · intro h; exact absurd (Finset.mem_univ k) h
        have htermX : (star ((Uku : Matrix _ _ ℂ) *ᵥ w) ⬝ᵥ X *ᵥ ((Uku : Matrix _ _ ℂ) *ᵥ w)).re =
            ∑ k : ι, c k ^ 2 * ∑ i : ι, a i * ‖(U : Matrix ι ι ℂ) i k‖ ^ 2 := by
          have hvec (i j : ι) : ((Uku : Matrix _ _ ℂ) *ᵥ w) (i, j) =
              ∑ k : ι, (c k : ℂ) * ((U : Matrix ι ι ℂ) i k * star ((U : Matrix ι ι ℂ) j k)) := by
            simp only [Matrix.mulVec, dotProduct, Uku, Uk, Matrix.kroneckerMap_apply, Ubar,
              Matrix.map_apply, Fintype.sum_prod_type, Complex.star_def]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_eq_single k]
            · simp only [w, ↓reduceIte]; ring
            · intro l _ hlk; simp [w, Ne.symm hlk]
            · intro h; exact absurd (Finset.mem_univ k) h
          have horth (k l : ι) :
              ∑ j : ι, (U : Matrix ι ι ℂ) j k * star ((U : Matrix ι ι ℂ) j l) =
                if k = l then 1 else 0 := by
            have h := congrFun (congrFun (unitary_conjTranspose_mul U) l) k
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
            have hswap : (if k = l then (1 : ℂ) else 0) = if l = k then 1 else 0 := by
              by_cases hkl : k = l <;> simp [hkl, eq_comm]
            rw [hswap, ← h]
            exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
          have hstar_vec_ij (i j : ι) :
              star (((Uku : Matrix _ _ ℂ) *ᵥ w) (i, j)) =
                ∑ k : ι, (c k : ℂ) * ((U : Matrix ι ι ℂ) j k *
                  (starRingEnd ℂ) ((U : Matrix ι ι ℂ) i k)) := by
            rw [hvec i j, star_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
            ring
          have hsum_A : ∑ i : ι, ∑ j : ι, (a i : ℂ) *
              (star (((Uku : Matrix _ _ ℂ) *ᵥ w) (i, j)) * ((Uku : Matrix _ _ ℂ) *ᵥ w) (i, j)) =
              ∑ k : ι, ((c k ^ 2 * ∑ i : ι, a i * ‖(U : Matrix ι ι ℂ) i k‖ ^ 2 : ℝ) : ℂ) := by
            simp_rw [hstar_vec_ij, hvec, Complex.star_def]
            calc ∑ i : ι, ∑ j : ι, (a i : ℂ) *
                  ((∑ k : ι, (c k : ℂ) * ((U : Matrix ι ι ℂ) j k *
                    (starRingEnd ℂ) ((U : Matrix ι ι ℂ) i k))) *
                  (∑ l : ι, (c l : ℂ) * ((U : Matrix ι ι ℂ) i l *
                    (starRingEnd ℂ) ((U : Matrix ι ι ℂ) j l))))
                = ∑ k : ι, ∑ l : ι, (c k : ℂ) * (c l : ℂ) *
                    (∑ i : ι, (a i : ℂ) * ((starRingEnd ℂ) ((U : Matrix ι ι ℂ) i k) *
                      (U : Matrix ι ι ℂ) i l)) *
                    (∑ j : ι, (U : Matrix ι ι ℂ) j k *
                      (starRingEnd ℂ) ((U : Matrix ι ι ℂ) j l)) := by
                  simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
                  trans ∑ i : ι, ∑ k : ι, ∑ l : ι, ∑ j : ι,
                      (a i : ℂ) * ((c k : ℂ) * ((U : Matrix ι ι ℂ) j k *
                        (starRingEnd ℂ) ((U : Matrix ι ι ℂ) i k)) *
                      ((c l : ℂ) * ((U : Matrix ι ι ℂ) i l *
                        (starRingEnd ℂ) ((U : Matrix ι ι ℂ) j l))))
                  · refine Finset.sum_congr rfl fun i _ ↦ ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
                  · rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun k _ ↦ ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun l _ ↦ ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun j _ ↦ ?_
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun i _ ↦ by ring
              _ = ∑ k : ι, ((c k ^ 2 * ∑ i : ι, a i * ‖(U : Matrix ι ι ℂ) i k‖ ^ 2 : ℝ) : ℂ) := by
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  rw [Finset.sum_eq_single k]
                  · have h1 := horth k k
                    simp only [↓reduceIte, Complex.star_def] at h1
                    rw [h1, mul_one, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum,
                      sq]
                    congr 1
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    rw [Complex.ofReal_mul, mul_comm ((starRingEnd ℂ) ((U : Matrix ι ι ℂ) i k)),
                      Complex.mul_conj, Complex.normSq_eq_norm_sq]
                  · intro l _ hlk
                    have h0 := horth k l
                    simp only [Ne.symm hlk, ↓reduceIte, Complex.star_def] at h0
                    rw [h0, mul_zero]
                  · intro h; exact absurd (Finset.mem_univ k) h
          have hsymm : (star ((Uku : Matrix _ _ ℂ) *ᵥ w) ⬝ᵥ X *ᵥ ((Uku : Matrix _ _ ℂ) *ᵥ w)) =
              ∑ i : ι, ∑ j : ι, (a i : ℂ) *
                (star (((Uku : Matrix _ _ ℂ) *ᵥ w) (i, j)) *
                  ((Uku : Matrix _ _ ℂ) *ᵥ w) (i, j)) := by
            have hconj_swap (i j : ι) :
                star (((Uku : Matrix _ _ ℂ) *ᵥ w) (i, j)) * ((Uku : Matrix _ _ ℂ) *ᵥ w) (i, j) =
                star (((Uku : Matrix _ _ ℂ) *ᵥ w) (j, i)) * ((Uku : Matrix _ _ ℂ) *ᵥ w) (j, i) := by
              have hflip : ((Uku : Matrix _ _ ℂ) *ᵥ w) (j, i) =
                  star (((Uku : Matrix _ _ ℂ) *ᵥ w) (i, j)) := by
                rw [hstar_vec_ij i j, hvec j i]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                simp only [Complex.star_def]
              rw [hflip, star_star, mul_comm]
            simp only [X, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Fintype.sum_prod_type]
            have hsplit : ∑ i : ι, ∑ j : ι,
                star (((Uku : Matrix _ _ ℂ) *ᵥ w) (i, j)) *
                  ((((a i + a j) / 2 : ℝ) : ℂ) * ((Uku : Matrix _ _ ℂ) *ᵥ w) (i, j)) =
                (∑ i : ι, ∑ j : ι, (a i : ℂ) *
                  (star (((Uku : Matrix _ _ ℂ) *ᵥ w) (i, j)) *
                    ((Uku : Matrix _ _ ℂ) *ᵥ w) (i, j))) / 2 +
                (∑ i : ι, ∑ j : ι, (a j : ℂ) *
                  (star (((Uku : Matrix _ _ ℂ) *ᵥ w) (i, j)) *
                    ((Uku : Matrix _ _ ℂ) *ᵥ w) (i, j))) / 2 := by
              rw [← add_div, ← Finset.sum_add_distrib, Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.sum_add_distrib, Finset.sum_div]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              push_cast
              ring
            have hswap_sum : ∑ i : ι, ∑ j : ι, (a j : ℂ) *
                (star (((Uku : Matrix _ _ ℂ) *ᵥ w) (i, j)) *
                  ((Uku : Matrix _ _ ℂ) *ᵥ w) (i, j)) =
                ∑ i : ι, ∑ j : ι, (a i : ℂ) *
                  (star (((Uku : Matrix _ _ ℂ) *ᵥ w) (i, j)) *
                    ((Uku : Matrix _ _ ℂ) *ᵥ w) (i, j)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hconj_swap j i]
            rw [hsplit, hswap_sum, add_halves]
          rw [hsymm, hsum_A, Complex.re_sum]
          exact Finset.sum_congr rfl fun k _ ↦ Complex.ofReal_re _
        rw [htermX, htermY, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [c, lam, div_pow, one_div]
        ring
      have hcongr : ∫ u in (0 : ℝ)..1,
          (star ψ ⬝ᵥ (((1 - u) • Y + u • (1 : Matrix (ι × ι) (ι × ι) ℂ))⁻¹ * (X - Y) *
            ((1 - u) • Y + u • (1 : Matrix (ι × ι) (ι × ι) ℂ))⁻¹) *ᵥ ψ).re =
          ∫ u in (0 : ℝ)..1, ∑ k : ι,
            (lam k * ((∑ i : ι, a i * ‖(U : Matrix ι ι ℂ) i k‖ ^ 2) - (lam k + η))) *
              (1 / ((1 - u) * (lam k + η) + u) ^ 2) :=
        intervalIntegral.integral_congr fun u hu ↦
          hpt u (by rwa [Set.uIcc_of_le zero_le_one] at hu)
      have hpos_lam (k : ι) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
          0 < (1 - u) * (lam k + η) + u := by
        have hk : 0 < lam k + η := by positivity
        rcases eq_or_lt_of_le hu.1 with rfl | h0
        · simpa using hk
        · nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) hk.le]
      have hi (k : ι) : IntervalIntegrable (fun u : ℝ ↦
          (lam k * ((∑ i : ι, a i * ‖(U : Matrix ι ι ℂ) i k‖ ^ 2) - (lam k + η))) *
            (1 / ((1 - u) * (lam k + η) + u) ^ 2)) volume 0 1 :=
        (continuousOn_const.mul (continuousOn_const.div
          ((by fun_prop : ContinuousOn (fun u : ℝ ↦ (1 - u) * (lam k + η) + u) _).pow 2)
          fun u hu ↦ pow_ne_zero 2 (hpos_lam k u hu).ne')).intervalIntegrable_of_Icc zero_le_one
      rw [hcongr, intervalIntegral.integral_finsetSum fun k _ ↦ hi k]
      have hterm_int (k : ι) :
          ∫ u in (0 : ℝ)..1,
            (lam k * ((∑ i : ι, a i * ‖(U : Matrix ι ι ℂ) i k‖ ^ 2) - (lam k + η))) *
              (1 / ((1 - u) * (lam k + η) + u) ^ 2) =
          lam k * ((∑ i : ι, a i * ‖(U : Matrix ι ι ℂ) i k‖ ^ 2) - (lam k + η)) *
            (lam k + η)⁻¹ := by
        rw [intervalIntegral.integral_const_mul,
          integral_inv_convex_sq (by positivity : 0 < lam k + η)]
      simp_rw [hterm_int]
      have hterm_le (k : ι) :
          lam k * ((∑ i : ι, a i * ‖(U : Matrix ι ι ℂ) i k‖ ^ 2) - (lam k + η)) *
            (lam k + η)⁻¹ ≤
          (∑ i : ι, a i * ‖(U : Matrix ι ι ℂ) i k‖ ^ 2) - lam k := by
        have hkpos : 0 < lam k + η := by positivity
        have h1 : lam k * (lam k + η)⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one hkpos]; linarith
        have hnn : 0 ≤ ∑ i : ι, a i * ‖(U : Matrix ι ι ℂ) i k‖ ^ 2 :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i).le (sq_nonneg _)
        have hrew : lam k * ((∑ i : ι, a i * ‖(U : Matrix ι ι ℂ) i k‖ ^ 2) - (lam k + η)) *
            (lam k + η)⁻¹ =
            (lam k * (lam k + η)⁻¹) * (∑ i : ι, a i * ‖(U : Matrix ι ι ℂ) i k‖ ^ 2) - lam k := by
          field_simp [hkpos.ne']
        rw [hrew]
        nlinarith
      calc ∑ k : ι, lam k * ((∑ i : ι, a i * ‖(U : Matrix ι ι ℂ) i k‖ ^ 2) - (lam k + η)) *
              (lam k + η)⁻¹
          ≤ ∑ k : ι, ((∑ i : ι, a i * ‖(U : Matrix ι ι ℂ) i k‖ ^ 2) - lam k) :=
            Finset.sum_le_sum fun k _ ↦ hterm_le k
        _ = (∑ i : ι, a i * ∑ k : ι, ‖(U : Matrix ι ι ℂ) i k‖ ^ 2) - ∑ k : ι, lam k := by
            rw [Finset.sum_sub_distrib, Finset.sum_comm]
            congr 1
            exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        _ = (∑ i : ι, a i * 1) - 1 := by
            rw [hlam_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            congr 1
            have h := congrFun (congrFun (unitary_mul_conjTranspose U) i) i
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
            have hre := congrArg Complex.re h
            simp only [Complex.re_sum, Complex.one_re] at hre
            rw [← hre]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        _ = 0 := by simp [ha_sum]
    linarith
  rw [hRHS_eq]
  have htend : Filter.Tendsto (fun η : ℝ ↦ ∑ k : ι, lam k * Real.log (lam k + η))
      (nhdsWithin 0 (Ioi 0)) (nhds (∑ k : ι, lam k * Real.log (lam k))) := by
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    by_cases hk : lam k = 0
    · simp only [hk, zero_mul]
      exact tendsto_const_nhds
    · have hkpos : 0 < lam k := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hk)
      have hcont : ContinuousAt (fun η : ℝ ↦ lam k * Real.log (lam k + η)) 0 :=
        continuousAt_const.mul
          ((continuousAt_const.fun_add continuousAt_id).log
            (by simpa only [id_eq, add_zero] using hkpos.ne'))
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend
    (Filter.eventually_of_mem self_mem_nhdsWithin fun η hη ↦ hbound_eta η hη)

end Papers.arxiv_2011_12173
