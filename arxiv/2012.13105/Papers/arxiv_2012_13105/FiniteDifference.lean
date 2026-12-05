module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dong An, Di Fang, Lin Lin, "Time-dependent unbounded Hamiltonian simulation with vector norm
scaling", arXiv:2012.13105 (v1), https://arxiv.org/abs/2012.13105v1 (DOI:
10.22331/q-2021-05-26-459; Quantum 5, 459 (2021)). Original paper copyright (c) 2020-2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2012_13105.TrotterSchemes

import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import all TauCeti.Analysis.ODE.DysonSeries

/-!
# Spatial Central Finite-Difference Discretization for Time-Dependent Hamiltonians

Formalization of Section 6.1 and Appendices C–D (,
, , and the cyclic DFT
diagonalization remark) of Dong An, Di Fang, and Lin Lin, *Time-dependent unbounded Hamiltonian
simulation with vector norm scaling* (`arXiv:2012.13105v1`).

## Main declarations

- **Equidistant spatial grid and periodic finite-difference matrices**:
  `gridPoint`, `gridPoint_def`,
  `gridPoint_apply`, `gridPoint_nonneg`,
  `gridPoint_lt_one`, `gridPoint_mem_Icc`,
  `fdLaplacianMatrix`, `fdLaplacianMatrix_def`,
  `fdLaplacianMatrix_apply`, `fdDiffMatrix`,
  `fdDiffMatrix_def`, `fdDiffMatrix_apply`,
  `fdPotentialMatrix`, `fdPotentialMatrix_def`,
  `fdPotentialMatrix_apply`.
- **Bounded finite-difference operators and grid sampling on `EuclideanSpace ℂ (ZMod n)`**:
  `fdLaplacianOp`, `fdLaplacianOp_def`,
  `fdLaplacianOp_apply`, `fdDiffOp`,
  `fdDiffOp_def`, `fdDiffOp_apply`,
  `fdPotentialOp`, `fdPotentialOp_def`,
  `fdPotentialOp_apply`, `fdLaplacianOp_eq_adjoint_mul_self`,
  `isSelfAdjoint_fdLaplacianOp`,
  `isSelfAdjoint_fdPotentialOp`, `norm_fdDiffOp_le_add`,
  `rescaledNorm_fdDiffOp_le`, `dft_fdLaplacianOp_apply`,
  `sampleGrid`, `sampleGrid_def`,
  `sampleGrid_apply`, `rescaledNorm_sampleGrid_le`.
- **Commutator bounds**:
  `norm_ad_fdLaplacianOp_fdPotentialOp_le`,
  `rescaledNorm_ad_fdLaplacianOp_fdPotentialOp_le`,
  `norm_ad_fdLaplacianOp_sq_fdPotentialOp_le`,
  `rescaledNorm_ad_fdLaplacianOp_sq_fdPotentialOp_le`.
- **Operator-norm scalings**:
  `norm_fdDiffOp_le`, `norm_fdLaplacianOp_le`,
  `norm_fdPotentialOp_le`,
  `norm_ad_fdLaplacianOp_fdPotentialOp_op_le`,
  `norm_ad_fdPotentialOp_comm_le`,
  `norm_ad_fdPotentialOp_comm_op_le`,
  `norm_ad_fdLaplacianOp_sq_fdPotentialOp_op_le`.
- **Spatial discretization error**:
  `centeredSecondDiff_complex_sub_iteratedDeriv_two_le`,
  `harmonic_space_error`.

## Source correspondence

- `main.tex` (`arXiv:2012.13105v1`), Section 6.1 and Appendices C–D:
  - Spatial grid $x_k = k/n$ (`main.tex:912`): `gridPoint`,
    `sampleGrid`.
  - Negative discrete Laplacian $H_1$:
    `fdLaplacianMatrix`, `fdLaplacianOp`.
  - Diagonal potential $H_2$:
    `fdPotentialMatrix`, `fdPotentialOp`.
  - Forward difference $D_1$ and $H_1 = D_1^{\dagger} D_1$:
    `fdDiffMatrix`, `fdDiffOp`,
    `fdLaplacianOp_eq_adjoint_mul_self`.
  - Commutator bounds (, Appendix C
    ):
    `norm_ad_fdLaplacianOp_fdPotentialOp_le`,
    `rescaledNorm_ad_fdLaplacianOp_fdPotentialOp_le`,
    `norm_ad_fdLaplacianOp_sq_fdPotentialOp_le`,
    `rescaledNorm_ad_fdLaplacianOp_sq_fdPotentialOp_le`.
  - Operator-norm scaling:
    `norm_fdDiffOp_le`, `norm_fdLaplacianOp_le`,
    `norm_fdPotentialOp_le`,
    `norm_ad_fdLaplacianOp_fdPotentialOp_op_le`,
    `norm_ad_fdPotentialOp_comm_le`,
    `norm_ad_fdPotentialOp_comm_op_le`,
    `norm_ad_fdLaplacianOp_sq_fdPotentialOp_op_le`.
  - Cyclic DFT diagonalization remark (`main.tex:968-973`):
    `dft_fdLaplacianOp_apply`.
  - Spatial discretization error (, Appendix D
    ):
    `centeredSecondDiff_complex_sub_iteratedDeriv_two_le`,
    `harmonic_space_error`.

## Formalization Notes

None.
-/

public section

open Set intervalIntegral
open scoped BigOperators InnerProductSpace ZMod

namespace Papers.arxiv_2012_13105

/-! ### Equidistant Spatial Grid and Periodic Finite-Difference Operators -/

section GridAndOperators

/-- The `k`-th equidistant spatial grid point `x_k = k / n` in `[0, 1)` indexed by `ZMod n`. -/
noncomputable def gridPoint (n : ℕ) (k : ZMod n) : ℝ := (k.val : ℝ) / (n : ℝ)

/-- Function-level unfolding of `gridPoint`. -/
theorem gridPoint_def (n : ℕ) :
    gridPoint n = fun k : ZMod n ↦ (k.val : ℝ) / (n : ℝ) := by rfl

/-- Pointwise evaluation of `gridPoint`. -/
@[simp, grind =]
theorem gridPoint_apply (n : ℕ) (k : ZMod n) :
    gridPoint n k = (k.val : ℝ) / (n : ℝ) := by rfl

/-- Every spatial grid point `gridPoint n k` is nonnegative. -/
theorem gridPoint_nonneg (n : ℕ) (k : ZMod n) : 0 ≤ gridPoint n k := by
  rw [gridPoint_apply]
  positivity

/-- For `n ≠ 0`, every spatial grid point `gridPoint n k` satisfies `gridPoint n k < 1`. -/
theorem gridPoint_lt_one (n : ℕ) [NeZero n] (k : ZMod n) : gridPoint n k < 1 := by
  rw [gridPoint_apply, div_lt_one (Nat.cast_pos.mpr (NeZero.pos n))]
  exact Nat.cast_lt.mpr (ZMod.val_lt k)

/-- For `n ≠ 0`, every spatial grid point `gridPoint n k` lies in `Set.Icc 0 1`. -/
theorem gridPoint_mem_Icc (n : ℕ) [NeZero n] (k : ZMod n) :
    gridPoint n k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨gridPoint_nonneg n k, (gridPoint_lt_one n k).le⟩

/-- The negative periodic discrete Laplacian matrix `H₁ = n² L_n` on `ZMod n`. -/
noncomputable def fdLaplacianMatrix (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℂ :=
  ((n : ℂ) ^ 2) • (Matrix.periodicLaplacian n).map Complex.ofReal

/-- Definition unfolding of `fdLaplacianMatrix`. -/
theorem fdLaplacianMatrix_def (n : ℕ) [NeZero n] :
    fdLaplacianMatrix n = ((n : ℂ) ^ 2) • (Matrix.periodicLaplacian n).map Complex.ofReal := by
  rfl

/-- Entrywise evaluation of `fdLaplacianMatrix`. -/
@[simp, grind =]
theorem fdLaplacianMatrix_apply (n : ℕ) [NeZero n] (i j : ZMod n) :
    fdLaplacianMatrix n i j =
      ((n : ℂ) ^ 2) * ((if j = i then (2 : ℂ) else 0) -
        (if j = i + 1 then 1 else 0) - (if j = i - 1 then 1 else 0)) := by
  rw [fdLaplacianMatrix_def, Matrix.smul_apply, Matrix.map_apply, Matrix.periodicLaplacian_apply,
    smul_eq_mul]
  push_cast
  simp only [apply_ite Complex.ofReal, Complex.ofReal_ofNat, Complex.ofReal_one,
    Complex.ofReal_zero]

/-- The periodic backward-difference matrix `D₁ = n D_nᵀ` on `ZMod n`. -/
noncomputable def fdDiffMatrix (n : ℕ) : Matrix (ZMod n) (ZMod n) ℂ :=
  (n : ℂ) • ((Matrix.periodicDiffMatrix n).transpose.map Complex.ofReal)

/-- Definition unfolding of `fdDiffMatrix`. -/
theorem fdDiffMatrix_def (n : ℕ) :
    fdDiffMatrix n = (n : ℂ) • ((Matrix.periodicDiffMatrix n).transpose.map Complex.ofReal) := by
  rfl

/-- Entrywise evaluation of `fdDiffMatrix`. -/
@[simp, grind =]
theorem fdDiffMatrix_apply (n : ℕ) (i j : ZMod n) :
    fdDiffMatrix n i j =
      (n : ℂ) * ((if i = j + 1 then (1 : ℂ) else 0) - (if i = j then 1 else 0)) := by
  rw [fdDiffMatrix_def, Matrix.smul_apply, Matrix.map_apply, Matrix.transpose_apply,
    Matrix.periodicDiffMatrix_apply, smul_eq_mul]
  push_cast
  simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]

/-- The diagonal discrete potential matrix `H₂ = diag(V(0), V(1/n), ..., V((n-1)/n))`. -/
noncomputable def fdPotentialMatrix (V : ℝ → ℝ) (n : ℕ) : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.diagonal fun k : ZMod n ↦ (V ((k.val : ℝ) / (n : ℝ)) : ℂ)

/-- Definition unfolding of `fdPotentialMatrix`. -/
theorem fdPotentialMatrix_def (V : ℝ → ℝ) (n : ℕ) :
    fdPotentialMatrix V n = Matrix.diagonal fun k : ZMod n ↦ (V ((k.val : ℝ) / (n : ℝ)) : ℂ) := by
  rfl

/-- Entrywise evaluation of `fdPotentialMatrix`. -/
@[simp, grind =]
theorem fdPotentialMatrix_apply (V : ℝ → ℝ) (n : ℕ) (i j : ZMod n) :
    fdPotentialMatrix V n i j = if i = j then (V ((i.val : ℝ) / (n : ℝ)) : ℂ) else 0 := by
  simp [fdPotentialMatrix_def, Matrix.diagonal_apply]

private lemma fdLaplacianMatrix_mulVec (n : ℕ) [NeZero n] (z : ZMod n → ℂ) (i : ZMod n) :
    Matrix.mulVec (fdLaplacianMatrix n) z i =
      (n : ℂ) ^ 2 * (2 * z i - z (i + 1) - z (i - 1)) := by
  rw [fdLaplacianMatrix_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  exact congrArg ((n : ℂ) ^ 2 * ·) (Matrix.periodicLaplacian_map_ofReal_mulVec n z i)

private lemma fdDiffMatrix_mulVec (n : ℕ) [NeZero n] (z : ZMod n → ℂ) (i : ZMod n) :
    Matrix.mulVec (fdDiffMatrix n) z i = (n : ℂ) * (z (i - 1) - z i) := by
  simp only [Matrix.mulVec, dotProduct, fdDiffMatrix_apply, mul_assoc, ← Finset.mul_sum,
    sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
  have h1 : (∑ x : ZMod n, if i = x + 1 then z x else 0) = z (i - 1) := by
    have hiff : ∀ x : ZMod n, (i = x + 1) ↔ (x = i - 1) := fun x ↦
      ⟨fun h ↦ by rw [h, add_sub_cancel_right], fun h ↦ by rw [h, sub_add_cancel]⟩
    simp_rw [hiff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h2 : (∑ x : ZMod n, if i = x then z x else 0) = z i := by
    have hiff : ∀ x : ZMod n, (i = x) ↔ (x = i) := fun _ ↦ eq_comm
    simp_rw [hiff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [h1, h2]

/-- The negative periodic discrete Laplacian operator `H₁` on `EuclideanSpace ℂ (ZMod n)`. -/
noncomputable def fdLaplacianOp (n : ℕ) [NeZero n] :
    EuclideanSpace ℂ (ZMod n) →L[ℂ] EuclideanSpace ℂ (ZMod n) :=
  (fdLaplacianMatrix n).toEuclideanLin.toContinuousLinearMap

/-- Definition unfolding of `fdLaplacianOp`. -/
theorem fdLaplacianOp_def (n : ℕ) [NeZero n] :
    fdLaplacianOp n = (fdLaplacianMatrix n).toEuclideanLin.toContinuousLinearMap := by rfl

/-- Coordinatewise evaluation of `fdLaplacianOp`. -/
@[simp, grind =]
theorem fdLaplacianOp_apply (n : ℕ) [NeZero n] (v : EuclideanSpace ℂ (ZMod n)) (i : ZMod n) :
    (fdLaplacianOp n v) i = (n : ℂ) ^ 2 * (2 * v i - v (i + 1) - v (i - 1)) := by
  change ((fdLaplacianMatrix n).toEuclideanLin v) i = _
  rw [Matrix.toLpLin_apply]
  exact fdLaplacianMatrix_mulVec n v.ofLp i

/-- The periodic discrete difference operator `D₁` on `EuclideanSpace ℂ (ZMod n)`. -/
noncomputable def fdDiffOp (n : ℕ) [NeZero n] :
    EuclideanSpace ℂ (ZMod n) →L[ℂ] EuclideanSpace ℂ (ZMod n) :=
  (fdDiffMatrix n).toEuclideanLin.toContinuousLinearMap

/-- Definition unfolding of `fdDiffOp`. -/
theorem fdDiffOp_def (n : ℕ) [NeZero n] :
    fdDiffOp n = (fdDiffMatrix n).toEuclideanLin.toContinuousLinearMap := by rfl

/-- Coordinatewise evaluation of `fdDiffOp`. -/
@[simp, grind =]
theorem fdDiffOp_apply (n : ℕ) [NeZero n] (v : EuclideanSpace ℂ (ZMod n)) (i : ZMod n) :
    (fdDiffOp n v) i = (n : ℂ) * (v (i - 1) - v i) := by
  change ((fdDiffMatrix n).toEuclideanLin v) i = _
  rw [Matrix.toLpLin_apply]
  exact fdDiffMatrix_mulVec n v.ofLp i

/-- The diagonal discrete potential operator `H₂` on `EuclideanSpace ℂ (ZMod n)`. -/
noncomputable def fdPotentialOp (V : ℝ → ℝ) (n : ℕ) [NeZero n] :
    EuclideanSpace ℂ (ZMod n) →L[ℂ] EuclideanSpace ℂ (ZMod n) :=
  (fdPotentialMatrix V n).toEuclideanLin.toContinuousLinearMap

/-- Definition unfolding of `fdPotentialOp`. -/
theorem fdPotentialOp_def (V : ℝ → ℝ) (n : ℕ) [NeZero n] :
    fdPotentialOp V n = (fdPotentialMatrix V n).toEuclideanLin.toContinuousLinearMap := by rfl

/-- Coordinatewise evaluation of `fdPotentialOp`. -/
@[simp, grind =]
theorem fdPotentialOp_apply (V : ℝ → ℝ) (n : ℕ) [NeZero n]
    (v : EuclideanSpace ℂ (ZMod n)) (i : ZMod n) :
    (fdPotentialOp V n v) i = (V ((i.val : ℝ) / (n : ℝ)) : ℂ) * v i := by
  change ((fdPotentialMatrix V n).toEuclideanLin v) i = _
  rw [Matrix.toLpLin_apply]
  simp [fdPotentialMatrix_def, Matrix.mulVec_diagonal]

private lemma inner_fdLaplacianOp_eq_inner_fdDiffOp (n : ℕ) [NeZero n]
    (u v : EuclideanSpace ℂ (ZMod n)) :
    ⟪fdLaplacianOp n v, u⟫_ℂ = ⟪fdDiffOp n v, fdDiffOp n u⟫_ℂ := by
  have hL : ∀ x : ZMod n, (fdLaplacianOp n v) x =
      (n : ℂ) ^ 2 * (2 * v x - v (x + 1) - v (x - 1)) :=
    fdLaplacianOp_apply n v
  have hD : ∀ (w : EuclideanSpace ℂ (ZMod n)) (x : ZMod n), (fdDiffOp n w) x =
      (n : ℂ) * (w (x - 1) - w x) :=
    fdDiffOp_apply n
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  change (∑ x : ZMod n, u x * star ((fdLaplacianOp n v) x)) =
    ∑ x : ZMod n, (fdDiffOp n u) x * star ((fdDiffOp n v) x)
  have hs : ∑ x : ZMod n, u (x - 1) * star (v (x - 1) - v x) =
      ∑ x : ZMod n, u x * star (v x - v (x + 1)) := by
    refine Eq.trans (Finset.sum_congr rfl fun x _ ↦ ?_)
      (Equiv.sum_comp (Equiv.subRight (1 : ZMod n))
        fun y ↦ u y * star (v y - v (y + 1)))
    simp only [Equiv.subRight_apply, sub_add_cancel]
  have h1 : (∑ x : ZMod n, u x * star ((fdLaplacianOp n v) x)) =
      (n : ℂ) ^ 2 * ((∑ x : ZMod n, u x * star (v x - v (x + 1))) -
        (∑ x : ZMod n, u x * star (v (x - 1) - v x))) := by
    have hterm : ∀ x : ZMod n, u x * star ((fdLaplacianOp n v) x) =
        (n : ℂ) ^ 2 * (u x * star (v x - v (x + 1)) - u x * star (v (x - 1) - v x)) := fun x ↦ by
      rw [hL]
      simp only [star_mul', star_pow, star_natCast, star_ofNat, star_sub]
      ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have h2 : (∑ x : ZMod n, (fdDiffOp n u) x * star ((fdDiffOp n v) x)) =
      (n : ℂ) ^ 2 * ((∑ x : ZMod n, u (x - 1) * star (v (x - 1) - v x)) -
        (∑ x : ZMod n, u x * star (v (x - 1) - v x))) := by
    have hterm : ∀ x : ZMod n, (fdDiffOp n u) x * star ((fdDiffOp n v) x) =
        (n : ℂ) ^ 2 * (u (x - 1) * star (v (x - 1) - v x) -
          u x * star (v (x - 1) - v x)) := fun x ↦ by
      rw [hD, hD]
      simp only [star_mul', star_natCast, star_sub]
      ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [h1, h2, hs]

/-- Factorization `H₁ = D₁† D₁` of the negative discrete Laplacian on
`EuclideanSpace ℂ (ZMod n)`. -/
theorem fdLaplacianOp_eq_adjoint_mul_self (n : ℕ) [NeZero n] :
    fdLaplacianOp n = ContinuousLinearMap.adjoint (fdDiffOp n) * fdDiffOp n := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
  rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm u (fdLaplacianOp n v), inner_fdLaplacianOp_eq_inner_fdDiffOp,
    inner_conj_symm]

/-- Self-adjointness of `fdLaplacianOp` on `EuclideanSpace ℂ (ZMod n)`. -/
theorem isSelfAdjoint_fdLaplacianOp (n : ℕ) [NeZero n] :
    IsSelfAdjoint (fdLaplacianOp n) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, fdLaplacianOp_eq_adjoint_mul_self,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.mul_def]

/-- Self-adjointness of `fdPotentialOp` on `EuclideanSpace ℂ (ZMod n)`. -/
theorem isSelfAdjoint_fdPotentialOp (V : ℝ → ℝ) (n : ℕ) [NeZero n] :
    IsSelfAdjoint (fdPotentialOp V n) := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun u v ↦ ?_
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  change (∑ x : ZMod n, v x * star ((fdPotentialOp V n u) x)) =
    ∑ x : ZMod n, (fdPotentialOp V n v) x * star (u x)
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [fdPotentialOp_apply, fdPotentialOp_apply]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

/-- First-order discrete gradient domination:
`‖fdDiffOp n v‖ ≤ ‖fdLaplacianOp n v‖ + ‖v‖`. -/
theorem norm_fdDiffOp_le_add (n : ℕ) [NeZero n] (v : EuclideanSpace ℂ (ZMod n)) :
    ‖fdDiffOp n v‖ ≤ ‖fdLaplacianOp n v‖ + ‖v‖ := by
  have hsq : ‖fdDiffOp n v‖ ^ 2 ≤ (‖fdLaplacianOp n v‖ + ‖v‖) ^ 2 := by
    have hin : (‖fdDiffOp n v‖ ^ 2 : ℝ) = (⟪v, fdLaplacianOp n v⟫_ℂ).re := by
      have h1 : ⟪v, fdLaplacianOp n v⟫_ℂ = ⟪fdDiffOp n v, fdDiffOp n v⟫_ℂ := by
        rw [fdLaplacianOp_eq_adjoint_mul_self, mul_apply_eq_comp,
          ContinuousLinearMap.adjoint_inner_right]
      rw [h1, inner_self_eq_norm_sq_to_K, ← map_pow]
      exact (Complex.ofReal_re _).symm
    have hcs : (⟪v, fdLaplacianOp n v⟫_ℂ).re ≤ ‖v‖ * ‖fdLaplacianOp n v‖ :=
      (le_abs_self _).trans
        ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm v (fdLaplacianOp n v)))
    nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖fdLaplacianOp n v‖]
  exact (abs_le_of_sq_le_sq' hsq (add_nonneg (norm_nonneg _) (norm_nonneg _))).2

/-- First-order discrete gradient domination in `rescaledNorm`:
`rescaledNorm (fdDiffOp n v) ≤ rescaledNorm (fdLaplacianOp n v) + rescaledNorm v`. -/
theorem rescaledNorm_fdDiffOp_le (n : ℕ) [NeZero n] (v : EuclideanSpace ℂ (ZMod n)) :
    rescaledNorm (fdDiffOp n v) ≤ rescaledNorm (fdLaplacianOp n v) + rescaledNorm v := by
  simp only [rescaledNorm_apply, ZMod.card, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_fdDiffOp_le_add n v) (by positivity)

/-- **Cyclic DFT diagonalization of `fdLaplacianOp n`**: for every `v : EuclideanSpace ℂ (ZMod n)`
and frequency index `j : ZMod n`,
`ZMod.dft (fdLaplacianOp n v) j = (2 * n² * (1 - cos(2 π j.val / n))) * ZMod.dft v j`. -/
theorem dft_fdLaplacianOp_apply (n : ℕ) [NeZero n]
    (v : EuclideanSpace ℂ (ZMod n)) (j : ZMod n) :
    ZMod.dft (fdLaplacianOp n v) j =
      ((2 * (n : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi * (j.val : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
        ZMod.dft v j := by
  have hvec : ⇑(fdLaplacianOp n v) =
      ((n : ℂ) ^ 2) • Matrix.mulVec ((Matrix.periodicLaplacian n).map Complex.ofReal) ⇑v := by
    ext k
    rw [fdLaplacianOp_apply, Pi.smul_apply, smul_eq_mul,
      (Matrix.periodicLaplacian_map_ofReal_mulVec n (⇑v) k).symm]
  rw [hvec, map_smul, Pi.smul_apply, smul_eq_mul]
  change (n : ℂ) ^ 2 *
      ZMod.dft (Matrix.mulVec ((Matrix.periodicLaplacian n).map Complex.ofReal) ⇑v) j = _
  rw [Matrix.dft_periodicLaplacian_map_mulVec, Matrix.periodicLaplacianEig_eq_two_sub_two_cos]
  push_cast
  ring

/-- Equidistant grid sampler evaluating `u : ℝ → ℂ` at `k / n` for `k : ZMod n`. -/
noncomputable def sampleGrid (n : ℕ) (u : ℝ → ℂ) : EuclideanSpace ℂ (ZMod n) :=
  WithLp.toLp 2 fun k : ZMod n ↦ u ((k.val : ℝ) / (n : ℝ))

/-- Function-level unfolding of `sampleGrid`. -/
theorem sampleGrid_def (n : ℕ) (u : ℝ → ℂ) :
    sampleGrid n u = WithLp.toLp 2 fun k : ZMod n ↦ u ((k.val : ℝ) / (n : ℝ)) := by rfl

/-- Coordinatewise evaluation of `sampleGrid`. -/
@[simp, grind =]
theorem sampleGrid_apply (n : ℕ) (u : ℝ → ℂ) (k : ZMod n) :
    sampleGrid n u k = u ((k.val : ℝ) / (n : ℝ)) := by rfl

/-- Helper bound: if each coordinate `k` satisfies `‖u k‖ ≤ c * ‖w (f k)‖` for an equivalence `f`
and `0 ≤ c`, then `‖u‖ ≤ c * ‖w‖`. -/
private lemma norm_le_mul_of_pointwise_equiv {ι : Type*} [Fintype ι]
    (u w : EuclideanSpace ℂ ι) (f : ι ≃ ι) {c : ℝ} (hc : 0 ≤ c)
    (hpt : ∀ k : ι, ‖u k‖ ≤ c * ‖w (f k)‖) :
    ‖u‖ ≤ c * ‖w‖ := by
  have hsq : ‖u‖ ^ 2 ≤ (c * ‖w‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq u, EuclideanSpace.norm_sq_eq w]
    have hsum : ∑ k : ι, ‖w (f k)‖ ^ 2 = ∑ k : ι, ‖w k‖ ^ 2 :=
      Equiv.sum_comp f fun k ↦ ‖w k‖ ^ 2
    rw [← hsum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk : ‖u k‖ ^ 2 ≤ (c * ‖w (f k)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hpt k) 2
    linarith [show (c * ‖w (f k)‖) ^ 2 = c ^ 2 * ‖w (f k)‖ ^ 2 by ring]
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hc (norm_nonneg _))).2

/-- Uniform bound on `[0, 1]` controls `rescaledNorm` of `sampleGrid n u`. -/
theorem rescaledNorm_sampleGrid_le (n : ℕ) [NeZero n] {u : ℝ → ℂ} {M : ℝ}
    (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖u x‖ ≤ M) :
    rescaledNorm (sampleGrid n u) ≤ M := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsq : rescaledNorm (sampleGrid n u) ^ 2 ≤ M ^ 2 := by
    rw [rescaledNorm_sq_eq, ZMod.card]
    have hsum : ∑ k : ZMod n, ‖sampleGrid n u k‖ ^ 2 ≤ ∑ _k : ZMod n, M ^ 2 := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [sampleGrid_apply]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM _ (gridPoint_mem_Icc n k)) 2
    have hconst : ∑ _k : ZMod n, M ^ 2 = (n : ℝ) * M ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    calc (n : ℝ)⁻¹ * ∑ k : ZMod n, ‖sampleGrid n u k‖ ^ 2
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * M ^ 2) := by gcongr; exact hsum.trans_eq hconst
      _ = M ^ 2 := inv_mul_cancel_left₀ hn_pos.ne' (M ^ 2)
  exact (abs_le_of_sq_le_sq' hsq hM0).2

end GridAndOperators

/-! ### Continuous and Discrete Forward-Difference Bounds via Mean Value Theorem -/

section DiscreteLeibnizAndMVT

/-- Continuous forward difference operator `h⁻¹ * (g (t + h) - g t)`. -/
private noncomputable def fwdDiffOp (h : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ := h⁻¹ * (g (t + h) - g t)

/-- `m`-fold iterated continuous forward difference operator. -/
private noncomputable def fwdDiffIter : ℕ → ℝ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, _, g => g
  | m + 1, h, g => fwdDiffOp h (fwdDiffIter m h g)

private lemma iteratedDeriv_comp_add_const (j : ℕ) (h : ℝ) (g : ℝ → ℝ) :
    iteratedDeriv j (fun x ↦ g (x + h)) = fun x ↦ iteratedDeriv j g (x + h) := by
  induction j with
  | zero => ext x; simp only [iteratedDeriv_zero]
  | succ j ih =>
      ext x
      rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
      exact deriv_comp_add_const (iteratedDeriv j g) h x

private lemma iteratedDeriv_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ} {g : ℝ → E} (hg : Function.Periodic g 1) :
    Function.Periodic (iteratedDeriv j g) 1 := by
  induction j with
  | zero => intro x; simpa only [iteratedDeriv_zero] using hg x
  | succ j ih =>
      intro x
      have hfn : (fun y ↦ iteratedDeriv j g (y + 1)) = iteratedDeriv j g := funext ih
      rw [iteratedDeriv_succ, ← deriv_comp_add_const, hfn, ← iteratedDeriv_succ]

private lemma norm_iteratedDeriv_le_of_periodic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {j : ℕ} {g : ℝ → E} (hg : Function.Periodic g 1) {M : ℝ}
    (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖iteratedDeriv j g x‖ ≤ M) (x : ℝ) :
    ‖iteratedDeriv j g x‖ ≤ M := by
  have hper := iteratedDeriv_periodic (j := j) hg
  have hx : Int.fract x + (⌊x⌋ : ℝ) = x := Int.fract_add_floor x
  have hper_int :
      iteratedDeriv j g (Int.fract x + (⌊x⌋ : ℝ)) = iteratedDeriv j g (Int.fract x) := by
    simpa only [mul_one] using (hper.int_mul ⌊x⌋) (Int.fract x)
  rw [← hx, hper_int]
  exact hM (Int.fract x) ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

private lemma periodic_fwdDiffIter {m : ℕ} {h : ℝ} {g : ℝ → ℝ}
    (hg : Function.Periodic g 1) :
    Function.Periodic (fwdDiffIter m h g) 1 := by
  induction m with
  | zero => exact hg
  | succ m ih =>
      intro x
      simp only [fwdDiffIter, fwdDiffOp, add_right_comm x 1 h, ih (x + h), ih x]

private lemma contDiff_fwdDiffIter {n m k : ℕ} {h : ℝ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ n g) (hmn : m + k ≤ n) :
    ContDiff ℝ k (fwdDiffIter m h g) := by
  induction m generalizing k with
  | zero => exact hg.of_le (Nat.cast_le.mpr (by omega))
  | succ m ih =>
      have h1 : ContDiff ℝ (k + 1) (fwdDiffIter m h g) := ih (k := k + 1) (by omega)
      have h2 : ContDiff ℝ k (fwdDiffIter m h g) := ih (k := k) (by omega)
      exact contDiff_const.mul
        ((h1.of_le (Nat.cast_le.mpr (Nat.le_succ k))).comp
          (contDiff_id.add contDiff_const) |>.sub h2)

private lemma iteratedDeriv_fwdDiffIter_le {n m j : ℕ} {V : ℝ → ℝ}
    (hper : Function.Periodic V 1) (hcd : ContDiff ℝ n V) (hn : m + j ≤ n)
    {M : ℕ → ℝ} (hM : ∀ (k : ℕ), k ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDeriv k V x‖ ≤ M k) (h : ℝ) (hh : 0 < h) (x : ℝ) :
    ‖iteratedDeriv j (fwdDiffIter m h V) x‖ ≤ M (m + j) := by
  induction m generalizing j x with
  | zero =>
      simpa only [fwdDiffIter, zero_add] using
        norm_iteratedDeriv_le_of_periodic hper (hM j (by omega)) x
  | succ m ih =>
      have hcdj : ContDiff ℝ (j + 1) (fwdDiffIter m h V) :=
        contDiff_fwdDiffIter (m := m) (k := j + 1) hcd (by omega)
      have hcdj0 : ContDiff ℝ j (fwdDiffIter m h V) :=
        hcdj.of_le (Nat.cast_le.mpr (Nat.le_succ j))
      have hshift : ContDiff ℝ j (fun y ↦ fwdDiffIter m h V (y + h)) :=
        hcdj0.comp (contDiff_id.add contDiff_const)
      have hfun : fwdDiffIter (m + 1) h V =
          h⁻¹ • ((fun y ↦ fwdDiffIter m h V (y + h)) - fwdDiffIter m h V) := by
        ext y
        simp only [fwdDiffIter, fwdDiffOp, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [hfun, iteratedDeriv_const_smul_field,
        iteratedDeriv_sub hshift.contDiffAt hcdj0.contDiffAt]
      simp only [iteratedDeriv_comp_add_const]
      have hd_bound : ∀ y ∈ Set.Icc x (x + h),
          ‖deriv (iteratedDeriv j (fwdDiffIter m h V)) y‖ ≤ M (m + (j + 1)) := fun y _ ↦ by
        rw [← iteratedDeriv_succ]
        exact ih (j := j + 1) (by omega) y
      have hmvt : ‖iteratedDeriv j (fwdDiffIter m h V) (x + h) -
          iteratedDeriv j (fwdDiffIter m h V) x‖ ≤
          M (m + (j + 1)) * ‖(x + h) - x‖ := by
        have hdiff : ∀ y ∈ Set.Icc x (x + h),
            DifferentiableAt ℝ (iteratedDeriv j (fwdDiffIter m h V)) y := fun y _ ↦
          hcdj.differentiable_iteratedDeriv' j y
        exact Convex.norm_image_sub_le_of_norm_deriv_le hdiff hd_bound (convex_Icc x (x + h))
          ⟨le_rfl, le_add_of_nonneg_right hh.le⟩ ⟨le_add_of_nonneg_right hh.le, le_rfl⟩
      have hnorm_sub : ‖(x + h) - x‖ = h := by
        simp only [add_sub_cancel_left, Real.norm_of_nonneg hh.le]
      rw [hnorm_sub, show m + (j + 1) = m + 1 + j from by omega] at hmvt
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
      calc h⁻¹ * ‖iteratedDeriv j (fwdDiffIter m h V) (x + h) -
              iteratedDeriv j (fwdDiffIter m h V) x‖
          ≤ h⁻¹ * (M (m + 1 + j) * h) :=
            mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr hh.le)
        _ = M (m + 1 + j) := by field_simp

/-- Recursive `m`-th discrete forward difference of `k ↦ V (gridPoint n k)` on `ZMod n`. -/
private noncomputable def discreteFwdDiff (n : ℕ) (V : ℝ → ℝ) : ℕ → ZMod n → ℝ
  | 0, k => V (gridPoint n k)
  | m + 1, k => (n : ℝ) * (discreteFwdDiff n V m (k + 1) - discreteFwdDiff n V m k)

private lemma periodic_eval_gridPoint_add_one {E : Type*} {n : ℕ} [NeZero n] {g : ℝ → E}
    (hg : Function.Periodic g 1) (k : ZMod n) :
    g (gridPoint n (k + 1)) = g (gridPoint n k + (n : ℝ)⁻¹) := by
  have hk_lt : k.val < n := ZMod.val_lt k
  have h1 : (1 : ZMod n).val = 1 % n := by rw [← Nat.cast_one, ZMod.val_natCast]
  have hval : (k + 1).val = (k.val + 1) % n := by rw [ZMod.val_add, h1, Nat.add_mod_mod]
  by_cases hlt : k.val + 1 < n
  · rw [gridPoint_apply, gridPoint_apply, hval, Nat.mod_eq_of_lt hlt]
    push_cast
    ring_nf
  · have heq : k.val + 1 = n := by omega
    have hmod : (k.val + 1) % n = 0 := by rw [heq, Nat.mod_self]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hsum : gridPoint n k + (n : ℝ)⁻¹ = 0 + 1 := by
      rw [gridPoint_apply, zero_add]
      have hcast : ((k.val : ℝ) + 1) = (n : ℝ) := by exact_mod_cast heq
      calc (k.val : ℝ) / (n : ℝ) + (n : ℝ)⁻¹
          = ((k.val : ℝ) + 1) / (n : ℝ) := by ring
        _ = (n : ℝ) / (n : ℝ) := by rw [hcast]
        _ = 1 := div_self hn_ne
    rw [gridPoint_apply, hval, hmod, Nat.cast_zero, zero_div, hsum, hg 0]

private lemma discreteFwdDiff_eq_fwdDiffIter {n : ℕ} [NeZero n] {V : ℝ → ℝ}
    (hper : Function.Periodic V 1) (m : ℕ) (k : ZMod n) :
    discreteFwdDiff n V m k = fwdDiffIter m (n : ℝ)⁻¹ V (gridPoint n k) := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
      rw [discreteFwdDiff, ih (k + 1), ih k, fwdDiffIter, fwdDiffOp, inv_inv,
        periodic_eval_gridPoint_add_one (periodic_fwdDiffIter hper) k]

private lemma abs_discreteFwdDiff_le {n m deg : ℕ} [NeZero n] {V : ℝ → ℝ}
    (hper : Function.Periodic V 1) (hcd : ContDiff ℝ deg V) (hm : m ≤ deg)
    {M : ℕ → ℝ} (hM : ∀ (k : ℕ), k ≤ deg → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDeriv k V x‖ ≤ M k) (k : ZMod n) :
    |discreteFwdDiff n V m k| ≤ M m := by
  rw [discreteFwdDiff_eq_fwdDiffIter hper m k]
  have hh : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  have hbound := iteratedDeriv_fwdDiffIter_le (j := 0) hper hcd (by omega) hM (n : ℝ)⁻¹ hh
    (gridPoint n k)
  simpa only [iteratedDeriv_zero, add_zero, Real.norm_eq_abs] using hbound

/-- Coordinatewise multiplication operator `diagOp f v = (i ↦ f i * v i)` on
`EuclideanSpace ℂ (ZMod n)`. -/
private noncomputable def diagOp {n : ℕ} [NeZero n] (f : ZMod n → ℂ) :
    EuclideanSpace ℂ (ZMod n) →L[ℂ] EuclideanSpace ℂ (ZMod n) :=
  (Matrix.diagonal f).toEuclideanLin.toContinuousLinearMap

@[simp]
private lemma diagOp_apply {n : ℕ} [NeZero n] (f : ZMod n → ℂ)
    (v : EuclideanSpace ℂ (ZMod n)) (i : ZMod n) :
    (diagOp f v) i = f i * v i := by
  change ((Matrix.diagonal f).toEuclideanLin v) i = _
  simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- Periodic forward finite-difference operator `D₁⁺ v = (i ↦ n * (v (i + 1) - v i))` on
`EuclideanSpace ℂ (ZMod n)`. -/
private noncomputable def fwdDiffPlusOp (n : ℕ) [NeZero n] :
    EuclideanSpace ℂ (ZMod n) →L[ℂ] EuclideanSpace ℂ (ZMod n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun i : ZMod n ↦ (n : ℂ) * (v (i + 1) - v i)
      map_add' := fun u v ↦ by ext i; simp only [PiLp.add_apply]; ring
      map_smul' := fun c v ↦ by
        ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

@[simp]
private lemma fwdDiffPlusOp_apply (n : ℕ) [NeZero n]
    (v : EuclideanSpace ℂ (ZMod n)) (i : ZMod n) :
    (fwdDiffPlusOp n v) i = (n : ℂ) * (v (i + 1) - v i) := by rfl

private lemma norm_fwdDiffPlusOp_apply (n : ℕ) [NeZero n]
    (v : EuclideanSpace ℂ (ZMod n)) :
    ‖fwdDiffPlusOp n v‖ = ‖fdDiffOp n v‖ := by
  have hpt : ∀ i : ZMod n, ‖(fwdDiffPlusOp n v) i‖ = ‖(fdDiffOp n v) (i + 1)‖ := fun i ↦ by
    rw [fwdDiffPlusOp_apply, fdDiffOp_apply, add_sub_cancel_right, ← neg_sub (v i) (v (i + 1)),
      mul_neg, norm_neg]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp_rw [hpt]
  exact Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) fun k ↦ ‖(fdDiffOp n v) k‖ ^ 2

private lemma norm_fdDiffOp_fwdDiffPlusOp (n : ℕ) [NeZero n]
    (v : EuclideanSpace ℂ (ZMod n)) :
    ‖fdDiffOp n (fwdDiffPlusOp n v)‖ = ‖fdLaplacianOp n v‖ := by
  have heq : fdDiffOp n (fwdDiffPlusOp n v) = fdLaplacianOp n v := by
    ext i
    rw [fdDiffOp_apply, fwdDiffPlusOp_apply, fwdDiffPlusOp_apply, sub_add_cancel,
      fdLaplacianOp_apply]
    ring
  rw [heq]

private lemma norm_fdDiffOp_fdDiffOp (n : ℕ) [NeZero n]
    (v : EuclideanSpace ℂ (ZMod n)) :
    ‖fdDiffOp n (fdDiffOp n v)‖ = ‖fdLaplacianOp n v‖ := by
  have hpt : ∀ i : ZMod n, ‖(fdDiffOp n (fdDiffOp n v)) i‖ = ‖(fdLaplacianOp n v) (i - 1)‖ := by
    intro i
    have hsub : (i - 1 + 1 : ZMod n) = i := sub_add_cancel i 1
    have hcalc : (fdDiffOp n (fdDiffOp n v)) i = -(fdLaplacianOp n v) (i - 1) := by
      rw [fdDiffOp_apply, fdDiffOp_apply, fdDiffOp_apply, fdLaplacianOp_apply, hsub]
      ring
    rw [hcalc, norm_neg]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp_rw [hpt]
  exact Equiv.sum_comp (Equiv.subRight (1 : ZMod n)) fun k ↦ ‖(fdLaplacianOp n v) k‖ ^ 2

/-- Exact stencil commutator identity for `[fdLaplacianOp n, diagOp f]` for arbitrary
`f : ZMod n → ℂ`:
`(fdLaplacianOp n (diagOp f v) - diagOp f (fdLaplacianOp n v)) i =
  n * (f i - f (i + 1)) * (n * (v (i + 1) - v i)) +
  n * (f i - f (i - 1)) * (n * (v (i - 1) - v i)) +
  n² * (2 * f i - f (i + 1) - f (i - 1)) * v i`. -/
private lemma fdLaplacianOp_diagOp_comm_apply (n : ℕ) [NeZero n] (f : ZMod n → ℂ)
    (v : EuclideanSpace ℂ (ZMod n)) (i : ZMod n) :
    (fdLaplacianOp n (diagOp f v) - diagOp f (fdLaplacianOp n v)) i =
      (n : ℂ) * (f i - f (i + 1)) * ((n : ℂ) * (v (i + 1) - v i)) +
        (n : ℂ) * (f i - f (i - 1)) * ((n : ℂ) * (v (i - 1) - v i)) +
        (n : ℂ) ^ 2 * (2 * f i - f (i + 1) - f (i - 1)) * v i := by
  simp only [PiLp.sub_apply, fdLaplacianOp_apply, diagOp_apply]
  ring

private lemma norm_ad_fdLaplacianOp_diagOp_le (n : ℕ) [NeZero n] (f : ZMod n → ℂ)
    {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hf₁ : ∀ i : ZMod n, ‖(n : ℂ) * (f (i + 1) - f i)‖ ≤ A₁)
    (hf₂ : ∀ i : ZMod n, ‖(n : ℂ) ^ 2 * (2 * f i - f (i + 1) - f (i - 1))‖ ≤ A₂)
    (v : EuclideanSpace ℂ (ZMod n)) :
    ‖ad (fdLaplacianOp n) (diagOp f) v‖ ≤ 2 * A₁ * ‖fdDiffOp n v‖ + A₂ * ‖v‖ := by
  let u₁ : EuclideanSpace ℂ (ZMod n) :=
    WithLp.toLp 2 fun i ↦ (n : ℂ) * (f i - f (i + 1)) * ((n : ℂ) * (v (i + 1) - v i))
  let u₂ : EuclideanSpace ℂ (ZMod n) :=
    WithLp.toLp 2 fun i ↦ (n : ℂ) * (f i - f (i - 1)) * ((n : ℂ) * (v (i - 1) - v i))
  let u₃ : EuclideanSpace ℂ (ZMod n) :=
    WithLp.toLp 2 fun i ↦ (n : ℂ) ^ 2 * (2 * f i - f (i + 1) - f (i - 1)) * v i
  have hu₁_apply : ∀ i, u₁ i = (n : ℂ) * (f i - f (i + 1)) * ((n : ℂ) * (v (i + 1) - v i)) :=
    fun _ ↦ rfl
  have hu₂_apply : ∀ i, u₂ i = (n : ℂ) * (f i - f (i - 1)) * ((n : ℂ) * (v (i - 1) - v i)) :=
    fun _ ↦ rfl
  have hu₃_apply : ∀ i, u₃ i = (n : ℂ) ^ 2 * (2 * f i - f (i + 1) - f (i - 1)) * v i :=
    fun _ ↦ rfl
  have hsplit : ad (fdLaplacianOp n) (diagOp f) v = u₁ + u₂ + u₃ := by
    ext i
    rw [ad_apply, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      PiLp.add_apply, PiLp.add_apply, hu₁_apply, hu₂_apply, hu₃_apply]
    exact fdLaplacianOp_diagOp_comm_apply n f v i
  have hu₁ : ‖u₁‖ ≤ A₁ * ‖fdDiffOp n v‖ :=
    norm_le_mul_of_pointwise_equiv u₁ (fdDiffOp n v) (Equiv.addRight 1) hA₁ fun i ↦ by
      rw [hu₁_apply, norm_mul, fdDiffOp_apply, Equiv.coe_addRight]
      dsimp only
      rw [add_sub_cancel_right]
      have hneg : ‖(n : ℂ) * (f i - f (i + 1))‖ = ‖(n : ℂ) * (f (i + 1) - f i)‖ := by
        rw [← neg_sub (f (i + 1)) (f i), mul_neg, norm_neg]
      have hnegv : ‖(n : ℂ) * (v (i + 1) - v i)‖ = ‖(n : ℂ) * (v i - v (i + 1))‖ := by
        rw [← neg_sub (v i) (v (i + 1)), mul_neg, norm_neg]
      rw [hneg, hnegv]
      exact mul_le_mul_of_nonneg_right (hf₁ i) (norm_nonneg _)
  have hu₂ : ‖u₂‖ ≤ A₁ * ‖fdDiffOp n v‖ :=
    norm_le_mul_of_pointwise_equiv u₂ (fdDiffOp n v) (Equiv.refl _) hA₁ fun i ↦ by
      rw [hu₂_apply, norm_mul, fdDiffOp_apply, Equiv.refl_apply]
      have hidx : (i - 1 + 1 : ZMod n) = i := sub_add_cancel i 1
      have hneg : ‖(n : ℂ) * (f i - f (i - 1))‖ = ‖(n : ℂ) * (f (i - 1 + 1) - f (i - 1))‖ := by
        rw [hidx, ← neg_sub (f (i - 1)) (f i), mul_neg, norm_neg]
      rw [hneg]
      exact mul_le_mul_of_nonneg_right (hf₁ (i - 1)) (norm_nonneg _)
  have hu₃ : ‖u₃‖ ≤ A₂ * ‖v‖ :=
    norm_le_mul_of_pointwise_equiv u₃ v (Equiv.refl _) hA₂ fun i ↦ by
      rw [hu₃_apply, norm_mul, Equiv.refl_apply]
      exact mul_le_mul_of_nonneg_right (hf₂ i) (norm_nonneg _)
  have h12 : ‖u₁ + u₂‖ ≤ ‖u₁‖ + ‖u₂‖ := norm_add_le u₁ u₂
  have h123 : ‖u₁ + u₂ + u₃‖ ≤ ‖u₁ + u₂‖ + ‖u₃‖ := norm_add_le (u₁ + u₂) u₃
  rw [hsplit]
  linarith

private lemma norm_ad_fdLaplacianOp_diagOp_discreteFwdDiff_le (n m deg : ℕ) [NeZero n]
    {V : ℝ → ℝ} (hper : Function.Periodic V 1) (hcd : ContDiff ℝ deg V) (hm : m + 2 ≤ deg)
    {M : ℕ → ℝ} (hM : ∀ (j : ℕ), j ≤ deg → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDeriv j V x‖ ≤ M j)
    (hM1 : 0 ≤ M (m + 1)) (hM2 : 0 ≤ M (m + 2))
    (ε : ℂ) (hε : ‖ε‖ = 1) (s : ZMod n) (v : EuclideanSpace ℂ (ZMod n)) :
    ‖ad (fdLaplacianOp n) (diagOp fun i ↦ ε * (discreteFwdDiff n V m (i + s) : ℂ)) v‖ ≤
      2 * M (m + 1) * ‖fdDiffOp n v‖ + M (m + 2) * ‖v‖ := by
  refine norm_ad_fdLaplacianOp_diagOp_le n _ hM1 hM2 (fun i ↦ ?_) (fun i ↦ ?_) v
  · have h1 : (n : ℂ) * (ε * (discreteFwdDiff n V m (i + 1 + s) : ℂ) -
        ε * (discreteFwdDiff n V m (i + s) : ℂ)) =
        ε * (discreteFwdDiff n V (m + 1) (i + s) : ℂ) := by
      simp only [discreteFwdDiff, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast,
        add_right_comm i 1 s]
      ring
    rw [h1, norm_mul, hε, one_mul, Complex.norm_real]
    exact abs_discreteFwdDiff_le hper hcd (by omega) hM (i + s)
  · have h2 : (n : ℂ) ^ 2 * (2 * (ε * (discreteFwdDiff n V m (i + s) : ℂ)) -
        ε * (discreteFwdDiff n V m (i + 1 + s) : ℂ) -
        ε * (discreteFwdDiff n V m (i - 1 + s) : ℂ)) =
        -ε * (discreteFwdDiff n V (m + 2) (i - 1 + s) : ℂ) := by
      have hsub : i - 1 + s + 1 = i + s := by ring
      have hadd : i + s + 1 = i + 1 + s := add_right_comm i s 1
      simp only [discreteFwdDiff, hsub, hadd, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_natCast]
      ring
    rw [h2, norm_mul, norm_neg, hε, one_mul, Complex.norm_real]
    exact abs_discreteFwdDiff_le hper hcd hm hM (i - 1 + s)

private lemma fdPotentialOp_eq_diagOp (V : ℝ → ℝ) (n : ℕ) [NeZero n] :
    fdPotentialOp V n = diagOp fun i : ZMod n ↦ (1 : ℂ) * (discreteFwdDiff n V 0 (i + 0) : ℂ) := by
  ext v i
  simp only [fdPotentialOp_apply, diagOp_apply, one_mul, add_zero, discreteFwdDiff, gridPoint_apply]

end DiscreteLeibnizAndMVT

/-! ### Commutator Bounds -/

section CommutatorBounds

private noncomputable def derivSupIcc (V : ℝ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then supNormIcc V 1
  else if j = 1 then supNormIcc (deriv V) 1
  else supNormIcc (iteratedDeriv j V) 1

private lemma norm_iteratedDeriv_le_derivSupIcc {deg : ℕ} {V : ℝ → ℝ} (hcd : ContDiff ℝ deg V)
    {j : ℕ} (hj : j ≤ deg) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖iteratedDeriv j V x‖ ≤ derivSupIcc V j := by
  by_cases hj0 : j = 0
  · subst hj0
    simp only [derivSupIcc, ↓reduceIte, iteratedDeriv_zero, Real.norm_eq_abs]
    exact abs_le_supNormIcc hcd.continuous.continuousOn hx
  · by_cases hj1 : j = 1
    · subst hj1
      simp only [derivSupIcc, one_ne_zero, ↓reduceIte, Real.norm_eq_abs, iteratedDeriv_one]
      exact abs_le_supNormIcc ((hcd.continuous_iteratedDeriv 1
        (by exact_mod_cast hj)).continuousOn.congr
        fun y _ ↦ (funext_iff.mp iteratedDeriv_one y).symm) hx
    · simp only [derivSupIcc, hj0, hj1, ↓reduceIte, Real.norm_eq_abs]
      exact abs_le_supNormIcc
        (hcd.continuous_iteratedDeriv j (by exact_mod_cast hj)).continuousOn hx

/-- **First-order commutator bound**:
for a 1-periodic `C²` potential `V : ℝ → ℝ`,
`‖[H₁, H₂] v‖ ≤ (2 ‖V'‖_∞ + ‖V''‖_∞) (‖D₁ v‖ + ‖v‖)` uniformly for all `n ≥ 1`. -/
theorem norm_ad_fdLaplacianOp_fdPotentialOp_le (n : ℕ) [NeZero n]
    {V : ℝ → ℝ} (hper : Function.Periodic V 1) (hcd : ContDiff ℝ 2 V)
    (v : EuclideanSpace ℂ (ZMod n)) :
    ‖ad (fdLaplacianOp n) (fdPotentialOp V n) v‖ ≤
      (2 * supNormIcc (deriv V) 1 + supNormIcc (iteratedDeriv 2 V) 1) *
        (‖fdDiffOp n v‖ + ‖v‖) := by
  have hM : ∀ (j : ℕ), j ≤ 2 → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDeriv j V x‖ ≤ derivSupIcc V j :=
    fun _ hj _ hx ↦ norm_iteratedDeriv_le_derivSupIcc hcd hj hx
  have hbound := norm_ad_fdLaplacianOp_diagOp_discreteFwdDiff_le n 0 2 hper hcd le_rfl hM
    (supNormIcc_nonneg _ 1) (supNormIcc_nonneg _ 1) 1 norm_one 0 v
  rw [← fdPotentialOp_eq_diagOp V n] at hbound
  change ‖ad (fdLaplacianOp n) (fdPotentialOp V n) v‖ ≤
    2 * supNormIcc (deriv V) 1 * ‖fdDiffOp n v‖ +
      supNormIcc (iteratedDeriv 2 V) 1 * ‖v‖ at hbound
  have h1 : 0 ≤ supNormIcc (deriv V) 1 := supNormIcc_nonneg _ 1
  have h2 : 0 ≤ supNormIcc (iteratedDeriv 2 V) 1 := supNormIcc_nonneg _ 1
  calc ‖ad (fdLaplacianOp n) (fdPotentialOp V n) v‖
      ≤ 2 * supNormIcc (deriv V) 1 * ‖fdDiffOp n v‖ +
          supNormIcc (iteratedDeriv 2 V) 1 * ‖v‖ := hbound
    _ ≤ (2 * supNormIcc (deriv V) 1 + supNormIcc (iteratedDeriv 2 V) 1) * ‖fdDiffOp n v‖ +
          (2 * supNormIcc (deriv V) 1 + supNormIcc (iteratedDeriv 2 V) 1) * ‖v‖ := by
        gcongr <;> linarith
    _ = (2 * supNormIcc (deriv V) 1 + supNormIcc (iteratedDeriv 2 V) 1) *
          (‖fdDiffOp n v‖ + ‖v‖) := by ring

/-- **First-order commutator bound in rescaled norm**: for a 1-periodic `C²` potential `V : ℝ → ℝ`,
`‖[H₁, H₂] v‖_⋆ ≤ (2 ‖V'‖_∞ + ‖V''‖_∞) (‖D₁ v‖_⋆ + ‖v‖_⋆)` uniformly for all `n ≥ 1`. -/
theorem rescaledNorm_ad_fdLaplacianOp_fdPotentialOp_le (n : ℕ) [NeZero n]
    {V : ℝ → ℝ} (hper : Function.Periodic V 1) (hcd : ContDiff ℝ 2 V)
    (v : EuclideanSpace ℂ (ZMod n)) :
    rescaledNorm (ad (fdLaplacianOp n) (fdPotentialOp V n) v) ≤
      (2 * supNormIcc (deriv V) 1 + supNormIcc (iteratedDeriv 2 V) 1) *
        (rescaledNorm (fdDiffOp n v) + rescaledNorm v) := by
  simp only [rescaledNorm_apply, ZMod.card, ← mul_add,
    mul_left_comm (2 * supNormIcc (deriv V) 1 + supNormIcc (iteratedDeriv 2 V) 1)]
  exact mul_le_mul_of_nonneg_left
    (norm_ad_fdLaplacianOp_fdPotentialOp_le n hper hcd v) (by positivity)

/-- **Second-order nested commutator bound**:
for a 1-periodic `C⁴` potential `V : ℝ → ℝ`,
`‖[H₁, [H₁, H₂]] v‖ ≤ (4 ‖V''‖_∞ + 4 ‖V'''‖_∞ + 2 ‖V⁽⁴⁾‖_∞) (‖H₁ v‖ + ‖v‖)`
uniformly for all `n ≥ 1`. -/
theorem norm_ad_fdLaplacianOp_sq_fdPotentialOp_le (n : ℕ) [NeZero n]
    {V : ℝ → ℝ} (hper : Function.Periodic V 1) (hcd : ContDiff ℝ 4 V)
    (v : EuclideanSpace ℂ (ZMod n)) :
    ‖ad (fdLaplacianOp n) (ad (fdLaplacianOp n) (fdPotentialOp V n)) v‖ ≤
      (4 * supNormIcc (iteratedDeriv 2 V) 1 + 4 * supNormIcc (iteratedDeriv 3 V) 1 +
        2 * supNormIcc (iteratedDeriv 4 V) 1) * (‖fdLaplacianOp n v‖ + ‖v‖) := by
  let M : ℕ → ℝ := derivSupIcc V
  have hM : ∀ (j : ℕ), j ≤ 4 → ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖iteratedDeriv j V x‖ ≤ M j :=
    fun _ hj _ hx ↦ norm_iteratedDeriv_le_derivSupIcc hcd hj hx
  have hM2 : M 2 = supNormIcc (iteratedDeriv 2 V) 1 := rfl
  have hM3 : M 3 = supNormIcc (iteratedDeriv 3 V) 1 := rfl
  have hM4 : M 4 = supNormIcc (iteratedDeriv 4 V) 1 := rfl
  let g₁ : ZMod n → ℂ := fun i ↦ (-1 : ℂ) * (discreteFwdDiff n V 1 (i + 0) : ℂ)
  let g₂ : ZMod n → ℂ := fun i ↦ (1 : ℂ) * (discreteFwdDiff n V 1 (i + (-1)) : ℂ)
  let g₃ : ZMod n → ℂ := fun i ↦ (-1 : ℂ) * (discreteFwdDiff n V 2 (i + (-1)) : ℂ)
  have hpot : fdPotentialOp V n =
      diagOp fun j : ZMod n ↦ (V (gridPoint n j) : ℂ) := by
    ext w j; simp only [fdPotentialOp_apply, diagOp_apply, gridPoint_apply]
  have hcomm1 : ad (fdLaplacianOp n) (fdPotentialOp V n) =
      diagOp g₁ * fwdDiffPlusOp n + diagOp g₂ * fdDiffOp n + diagOp g₃ := by
    ext w i
    rw [hpot, ad_apply, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      fdLaplacianOp_diagOp_comm_apply]
    simp only [PiLp.add_apply, add_apply, mul_apply_eq_comp, diagOp_apply, fwdDiffPlusOp_apply,
      fdDiffOp_apply, g₁, g₂, g₃, add_zero]
    have hsub2 : (i + -1 : ZMod n) = i - 1 := by ring
    have hsub1 : (i - 1 + 1 : ZMod n) = i := sub_add_cancel i 1
    simp only [discreteFwdDiff, hsub2, hsub1, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_natCast]
    generalize (V (gridPoint n i) : ℂ) = v₀
    generalize (V (gridPoint n (i + 1)) : ℂ) = v₁
    generalize (V (gridPoint n (i - 1)) : ℂ) = v₂
    ring
  have hcomm_plus : fdLaplacianOp n * fwdDiffPlusOp n = fwdDiffPlusOp n * fdLaplacianOp n := by
    ext w i
    simp only [mul_apply_eq_comp, fdLaplacianOp_apply, fwdDiffPlusOp_apply, sub_add_cancel,
      add_sub_cancel_right]
    ring
  have hcomm_diff : fdLaplacianOp n * fdDiffOp n = fdDiffOp n * fdLaplacianOp n := by
    ext w i
    simp only [mul_apply_eq_comp, fdLaplacianOp_apply, fdDiffOp_apply, add_sub_cancel_right,
      sub_add_cancel]
    ring
  have had_mul_right : ∀ A B C : EuclideanSpace ℂ (ZMod n) →L[ℂ] EuclideanSpace ℂ (ZMod n),
      A * C = C * A → ad A (B * C) = ad A B * C := fun A B C hAC ↦ by
    rw [ad_apply, ad_apply, sub_mul, ← mul_assoc A B C, mul_assoc B C A, ← hAC, ← mul_assoc B A C]
  have hsplit : ad (fdLaplacianOp n) (ad (fdLaplacianOp n) (fdPotentialOp V n)) v =
      ad (fdLaplacianOp n) (diagOp g₁) (fwdDiffPlusOp n v) +
        ad (fdLaplacianOp n) (diagOp g₂) (fdDiffOp n v) +
        ad (fdLaplacianOp n) (diagOp g₃) v := by
    rw [hcomm1, ad_add_right, ad_add_right, had_mul_right _ _ _ hcomm_plus,
      had_mul_right _ _ _ hcomm_diff]
    rfl
  have hε : ‖(-1 : ℂ)‖ = 1 := by simp
  have hb1 : ‖ad (fdLaplacianOp n) (diagOp g₁) (fwdDiffPlusOp n v)‖ ≤
      2 * M 2 * ‖fdLaplacianOp n v‖ + M 3 * ‖fdDiffOp n v‖ := by
    have h := norm_ad_fdLaplacianOp_diagOp_discreteFwdDiff_le n 1 4 hper hcd (by decide) hM
      (supNormIcc_nonneg _ 1) (supNormIcc_nonneg _ 1) (-1) hε 0 (fwdDiffPlusOp n v)
    rwa [norm_fdDiffOp_fwdDiffPlusOp, norm_fwdDiffPlusOp_apply] at h
  have hb2 : ‖ad (fdLaplacianOp n) (diagOp g₂) (fdDiffOp n v)‖ ≤
      2 * M 2 * ‖fdLaplacianOp n v‖ + M 3 * ‖fdDiffOp n v‖ := by
    have h := norm_ad_fdLaplacianOp_diagOp_discreteFwdDiff_le n 1 4 hper hcd (by decide) hM
      (supNormIcc_nonneg _ 1) (supNormIcc_nonneg _ 1) 1 norm_one (-1) (fdDiffOp n v)
    rwa [norm_fdDiffOp_fdDiffOp] at h
  have hb3 : ‖ad (fdLaplacianOp n) (diagOp g₃) v‖ ≤
      2 * M 3 * ‖fdDiffOp n v‖ + M 4 * ‖v‖ :=
    norm_ad_fdLaplacianOp_diagOp_discreteFwdDiff_le n 2 4 hper hcd le_rfl hM
      (supNormIcc_nonneg _ 1) (supNormIcc_nonneg _ 1) (-1) hε (-1) v
  have htri : ‖ad (fdLaplacianOp n) (ad (fdLaplacianOp n) (fdPotentialOp V n)) v‖ ≤
      ‖ad (fdLaplacianOp n) (diagOp g₁) (fwdDiffPlusOp n v)‖ +
        ‖ad (fdLaplacianOp n) (diagOp g₂) (fdDiffOp n v)‖ +
        ‖ad (fdLaplacianOp n) (diagOp g₃) v‖ := by
    have h12 := norm_add_le (ad (fdLaplacianOp n) (diagOp g₁) (fwdDiffPlusOp n v))
      (ad (fdLaplacianOp n) (diagOp g₂) (fdDiffOp n v))
    have h123 := norm_add_le
      (ad (fdLaplacianOp n) (diagOp g₁) (fwdDiffPlusOp n v) +
        ad (fdLaplacianOp n) (diagOp g₂) (fdDiffOp n v))
      (ad (fdLaplacianOp n) (diagOp g₃) v)
    rw [hsplit]
    linarith
  have hgrad := norm_fdDiffOp_le_add n v
  have hM2_nn : 0 ≤ M 2 := supNormIcc_nonneg _ 1
  have hM3_nn : 0 ≤ M 3 := supNormIcc_nonneg _ 1
  have hM4_nn : 0 ≤ M 4 := supNormIcc_nonneg _ 1
  have hstep : ‖ad (fdLaplacianOp n) (ad (fdLaplacianOp n) (fdPotentialOp V n)) v‖ ≤
      (4 * M 2 + 4 * M 3 + 2 * M 4) * (‖fdLaplacianOp n v‖ + ‖v‖) := by
    calc ‖ad (fdLaplacianOp n) (ad (fdLaplacianOp n) (fdPotentialOp V n)) v‖
        ≤ ‖ad (fdLaplacianOp n) (diagOp g₁) (fwdDiffPlusOp n v)‖ +
            ‖ad (fdLaplacianOp n) (diagOp g₂) (fdDiffOp n v)‖ +
            ‖ad (fdLaplacianOp n) (diagOp g₃) v‖ := htri
      _ ≤ (2 * M 2 * ‖fdLaplacianOp n v‖ + M 3 * ‖fdDiffOp n v‖) +
            (2 * M 2 * ‖fdLaplacianOp n v‖ + M 3 * ‖fdDiffOp n v‖) +
            (2 * M 3 * ‖fdDiffOp n v‖ + M 4 * ‖v‖) := add_le_add (add_le_add hb1 hb2) hb3
      _ = 4 * M 2 * ‖fdLaplacianOp n v‖ + 4 * M 3 * ‖fdDiffOp n v‖ + M 4 * ‖v‖ := by ring
      _ ≤ 4 * M 2 * ‖fdLaplacianOp n v‖ + 4 * M 3 * (‖fdLaplacianOp n v‖ + ‖v‖) +
            M 4 * ‖v‖ := by gcongr
      _ ≤ (4 * M 2 + 4 * M 3 + 2 * M 4) * (‖fdLaplacianOp n v‖ + ‖v‖) := by
          have ha : 0 ≤ 2 * M 4 * ‖fdLaplacianOp n v‖ := by positivity
          have hb : 0 ≤ (4 * M 2 + M 4) * ‖v‖ := by positivity
          linarith
  rwa [hM2, hM3, hM4] at hstep

/-- **Second-order nested commutator bound in rescaled 2-norm**: for a 1-periodic `C⁴` potential
`V : ℝ → ℝ`,
`‖[H₁, [H₁, H₂]] v‖_⋆ ≤ (4 ‖V''‖_∞ + 4 ‖V'''‖_∞ + 2 ‖V⁽⁴⁾‖_∞) (‖H₁ v‖_⋆ + ‖v‖_⋆)`
uniformly for all `n ≥ 1`. -/
theorem rescaledNorm_ad_fdLaplacianOp_sq_fdPotentialOp_le (n : ℕ) [NeZero n]
    {V : ℝ → ℝ} (hper : Function.Periodic V 1) (hcd : ContDiff ℝ 4 V)
    (v : EuclideanSpace ℂ (ZMod n)) :
    rescaledNorm (ad (fdLaplacianOp n) (ad (fdLaplacianOp n) (fdPotentialOp V n)) v) ≤
      (4 * supNormIcc (iteratedDeriv 2 V) 1 + 4 * supNormIcc (iteratedDeriv 3 V) 1 +
        2 * supNormIcc (iteratedDeriv 4 V) 1) *
        (rescaledNorm (fdLaplacianOp n v) + rescaledNorm v) := by
  rw [rescaledNorm_apply, rescaledNorm_apply, rescaledNorm_apply, ZMod.card]
  calc (Real.sqrt n)⁻¹ *
        ‖ad (fdLaplacianOp n) (ad (fdLaplacianOp n) (fdPotentialOp V n)) v‖
      ≤ (Real.sqrt n)⁻¹ *
          ((4 * supNormIcc (iteratedDeriv 2 V) 1 + 4 * supNormIcc (iteratedDeriv 3 V) 1 +
            2 * supNormIcc (iteratedDeriv 4 V) 1) * (‖fdLaplacianOp n v‖ + ‖v‖)) :=
        mul_le_mul_of_nonneg_left
          (norm_ad_fdLaplacianOp_sq_fdPotentialOp_le n hper hcd v) (by positivity)
    _ = (4 * supNormIcc (iteratedDeriv 2 V) 1 + 4 * supNormIcc (iteratedDeriv 3 V) 1 +
          2 * supNormIcc (iteratedDeriv 4 V) 1) *
          ((Real.sqrt n)⁻¹ * ‖fdLaplacianOp n v‖ + (Real.sqrt n)⁻¹ * ‖v‖) := by ring

end CommutatorBounds

/-! ### Operator-Norm Scaling in Grid Size `n` -/

section OperatorNormScaling

/-- **Operator-norm scaling of `D₁`**:
`‖fdDiffOp n‖ ≤ 2 n` uniformly for all `n ≥ 1`. -/
theorem norm_fdDiffOp_le (n : ℕ) [NeZero n] :
    ‖fdDiffOp n‖ ≤ 2 * (n : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let s : EuclideanSpace ℂ (ZMod n) := WithLp.toLp 2 fun k ↦ (n : ℂ) * v (k - 1)
  let d : EuclideanSpace ℂ (ZMod n) := WithLp.toLp 2 fun k ↦ (n : ℂ) * v k
  have hs_apply : ∀ k, s k = (n : ℂ) * v (k - 1) := fun _ ↦ rfl
  have hd_apply : ∀ k, d k = (n : ℂ) * v k := fun _ ↦ rfl
  have hsplit : fdDiffOp n v = s - d := by
    ext k
    rw [fdDiffOp_apply, PiLp.sub_apply, hs_apply, hd_apply]
    ring
  have hs : ‖s‖ ≤ (n : ℝ) * ‖v‖ :=
    norm_le_mul_of_pointwise_equiv s v (Equiv.subRight 1) (Nat.cast_nonneg n) fun k ↦ by
      rw [hs_apply, norm_mul, Complex.norm_natCast, Equiv.subRight_apply]
  have hd : ‖d‖ ≤ (n : ℝ) * ‖v‖ :=
    norm_le_mul_of_pointwise_equiv d v (Equiv.refl _) (Nat.cast_nonneg n) fun k ↦ by
      rw [hd_apply, norm_mul, Complex.norm_natCast, Equiv.refl_apply]
  have htri : ‖fdDiffOp n v‖ ≤ ‖s‖ + ‖d‖ := by
    rw [hsplit]
    exact norm_sub_le s d
  linarith

/-- **Operator-norm scaling of `H₁`**:
`‖fdLaplacianOp n‖ ≤ 4 n²` uniformly for all `n ≥ 1`. -/
theorem norm_fdLaplacianOp_le (n : ℕ) [NeZero n] :
    ‖fdLaplacianOp n‖ ≤ 4 * (n : ℝ) ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [fdLaplacianOp_eq_adjoint_mul_self, mul_apply_eq_comp]
  have hadj : ‖ContinuousLinearMap.adjoint (fdDiffOp n)‖ = ‖fdDiffOp n‖ :=
    LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (fdDiffOp n)
  calc ‖ContinuousLinearMap.adjoint (fdDiffOp n) (fdDiffOp n v)‖
      ≤ ‖ContinuousLinearMap.adjoint (fdDiffOp n)‖ * ‖fdDiffOp n v‖ :=
        (ContinuousLinearMap.adjoint (fdDiffOp n)).le_opNorm _
    _ = ‖fdDiffOp n‖ * ‖fdDiffOp n v‖ := by rw [hadj]
    _ ≤ ‖fdDiffOp n‖ * (‖fdDiffOp n‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((fdDiffOp n).le_opNorm v) (norm_nonneg _)
    _ = ‖fdDiffOp n‖ ^ 2 * ‖v‖ := by ring
    _ ≤ (2 * (n : ℝ)) ^ 2 * ‖v‖ :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (norm_fdDiffOp_le n) 2) (norm_nonneg _)
    _ = 4 * (n : ℝ) ^ 2 * ‖v‖ := by ring

/-- **Operator-norm scaling of `H₂`**:
`‖fdPotentialOp V n‖ ≤ ‖V‖_∞` uniformly for all `n ≥ 1` for continuous `V : ℝ → ℝ`. -/
theorem norm_fdPotentialOp_le (V : ℝ → ℝ) (n : ℕ) [NeZero n] (hV : Continuous V) :
    ‖fdPotentialOp V n‖ ≤ supNormIcc V 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (supNormIcc_nonneg V 1) fun v ↦ ?_
  refine norm_le_mul_of_pointwise_equiv (fdPotentialOp V n v) v (Equiv.refl _)
    (supNormIcc_nonneg V 1) fun k ↦ ?_
  rw [fdPotentialOp_apply, norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right
    (abs_le_supNormIcc hV.continuousOn (gridPoint_mem_Icc n k)) (norm_nonneg _)

/-- **Linear-in-`n` operator-norm scaling of `[H₁, H₂]`**:
`‖[H₁, H₂]‖ ≤ 3 C₁ n` uniformly for all `n ≥ 1`, where `C₁ = 2 ‖V'‖_∞ + ‖V''‖_∞`. -/
theorem norm_ad_fdLaplacianOp_fdPotentialOp_op_le (n : ℕ) [NeZero n]
    {V : ℝ → ℝ} (hper : Function.Periodic V 1) (hcd : ContDiff ℝ 2 V) :
    ‖ad (fdLaplacianOp n) (fdPotentialOp V n)‖ ≤
      3 * (2 * supNormIcc (deriv V) 1 + supNormIcc (iteratedDeriv 2 V) 1) * (n : ℝ) := by
  set C₁ : ℝ := 2 * supNormIcc (deriv V) 1 + supNormIcc (iteratedDeriv 2 V) 1
  have hC1 : 0 ≤ C₁ :=
    add_nonneg (mul_nonneg zero_le_two (supNormIcc_nonneg _ 1)) (supNormIcc_nonneg _ 1)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have h1 := norm_ad_fdLaplacianOp_fdPotentialOp_le n hper hcd v
  have h2 : ‖fdDiffOp n v‖ ≤ (2 * (n : ℝ)) * ‖v‖ :=
    (fdDiffOp n).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right (norm_fdDiffOp_le n)
      (norm_nonneg v))
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
  calc ‖ad (fdLaplacianOp n) (fdPotentialOp V n) v‖
      ≤ C₁ * (‖fdDiffOp n v‖ + ‖v‖) := h1
    _ ≤ C₁ * ((2 * (n : ℝ)) * ‖v‖ + (n : ℝ) * ‖v‖) := by
        gcongr
        exact le_mul_of_one_le_left (norm_nonneg v) hn1
    _ = 3 * C₁ * (n : ℝ) * ‖v‖ := by ring

/-- **Submultiplicative commutator bound**:
`‖[H₂, [H₁, H₂]]‖ ≤ 2 ‖H₂‖ ‖[H₁, H₂]‖`. -/
theorem norm_ad_fdPotentialOp_comm_le (V : ℝ → ℝ) (n : ℕ) [NeZero n] :
    ‖ad (fdPotentialOp V n) (ad (fdLaplacianOp n) (fdPotentialOp V n))‖ ≤
      2 * ‖fdPotentialOp V n‖ * ‖ad (fdLaplacianOp n) (fdPotentialOp V n)‖ := by
  let H₁ := fdLaplacianOp n
  let H₂ := fdPotentialOp V n
  rw [ad_apply]
  calc ‖H₂ * ad H₁ H₂ - ad H₁ H₂ * H₂‖
      ≤ ‖H₂ * ad H₁ H₂‖ + ‖ad H₁ H₂ * H₂‖ := norm_sub_le _ _
    _ ≤ ‖H₂‖ * ‖ad H₁ H₂‖ + ‖ad H₁ H₂‖ * ‖H₂‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          (ContinuousLinearMap.opNorm_comp_le _ _)
    _ = 2 * ‖H₂‖ * ‖ad H₁ H₂‖ := by ring

/-- **Linear-in-`n` operator-norm scaling of `[H₂, [H₁, H₂]]`**:
`‖[H₂, [H₁, H₂]]‖ ≤ 6 ‖V‖_∞ C₁ n` uniformly for all `n ≥ 1`. -/
theorem norm_ad_fdPotentialOp_comm_op_le (n : ℕ) [NeZero n]
    {V : ℝ → ℝ} (hper : Function.Periodic V 1) (hcd : ContDiff ℝ 2 V) :
    ‖ad (fdPotentialOp V n) (ad (fdLaplacianOp n) (fdPotentialOp V n))‖ ≤
      6 * supNormIcc V 1 *
        (2 * supNormIcc (deriv V) 1 + supNormIcc (iteratedDeriv 2 V) 1) * (n : ℝ) := by
  have hH2 := norm_fdPotentialOp_le V n hcd.continuous
  have hcomm := norm_ad_fdLaplacianOp_fdPotentialOp_op_le n hper hcd
  have hC1 : 0 ≤ 2 * supNormIcc (deriv V) 1 + supNormIcc (iteratedDeriv 2 V) 1 :=
    add_nonneg (mul_nonneg zero_le_two (supNormIcc_nonneg _ 1)) (supNormIcc_nonneg _ 1)
  calc ‖ad (fdPotentialOp V n) (ad (fdLaplacianOp n) (fdPotentialOp V n))‖
      ≤ 2 * ‖fdPotentialOp V n‖ * ‖ad (fdLaplacianOp n) (fdPotentialOp V n)‖ :=
        norm_ad_fdPotentialOp_comm_le V n
    _ ≤ 2 * supNormIcc V 1 *
          (3 * (2 * supNormIcc (deriv V) 1 + supNormIcc (iteratedDeriv 2 V) 1) * (n : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hH2 (by norm_num)) hcomm
          (norm_nonneg _) (mul_nonneg (by norm_num) (supNormIcc_nonneg V 1))
    _ = 6 * supNormIcc V 1 *
          (2 * supNormIcc (deriv V) 1 + supNormIcc (iteratedDeriv 2 V) 1) * (n : ℝ) := by ring

/-- **Quadratic-in-`n` operator-norm scaling of `[H₁, [H₁, H₂]]`**:
`‖[H₁, [H₁, H₂]]‖ ≤ 5 C₂ n²` uniformly for all `n ≥ 1`, where
`C₂ = 4 ‖V''‖_∞ + 4 ‖V'''‖_∞ + 2 ‖V⁽⁴⁾‖_∞`. -/
theorem norm_ad_fdLaplacianOp_sq_fdPotentialOp_op_le (n : ℕ) [NeZero n]
    {V : ℝ → ℝ} (hper : Function.Periodic V 1) (hcd : ContDiff ℝ 4 V) :
    ‖ad (fdLaplacianOp n) (ad (fdLaplacianOp n) (fdPotentialOp V n))‖ ≤
      5 * (4 * supNormIcc (iteratedDeriv 2 V) 1 + 4 * supNormIcc (iteratedDeriv 3 V) 1 +
        2 * supNormIcc (iteratedDeriv 4 V) 1) * (n : ℝ) ^ 2 := by
  set C₂ : ℝ := 4 * supNormIcc (iteratedDeriv 2 V) 1 +
    4 * supNormIcc (iteratedDeriv 3 V) 1 + 2 * supNormIcc (iteratedDeriv 4 V) 1
  have hC2 : 0 ≤ C₂ := by
    have h2 := supNormIcc_nonneg (iteratedDeriv 2 V) 1
    have h3 := supNormIcc_nonneg (iteratedDeriv 3 V) 1
    have h4 := supNormIcc_nonneg (iteratedDeriv 4 V) 1
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have h1 := norm_ad_fdLaplacianOp_sq_fdPotentialOp_le n hper hcd v
  have h2 : ‖fdLaplacianOp n v‖ ≤ (4 * (n : ℝ) ^ 2) * ‖v‖ :=
    (fdLaplacianOp n).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right
      (norm_fdLaplacianOp_le n) (norm_nonneg v))
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast NeZero.pos n)
  calc ‖ad (fdLaplacianOp n) (ad (fdLaplacianOp n) (fdPotentialOp V n)) v‖
      ≤ C₂ * (‖fdLaplacianOp n v‖ + ‖v‖) := h1
    _ ≤ C₂ * ((4 * (n : ℝ) ^ 2) * ‖v‖ + (n : ℝ) ^ 2 * ‖v‖) := by
        gcongr
        exact le_mul_of_one_le_left (norm_nonneg v) hn1
    _ = 5 * C₂ * (n : ℝ) ^ 2 * ‖v‖ := by ring

end OperatorNormScaling

/-! ### Spatial Discretization Error -/

section SpatialError

private lemma continuousLinearMap_comp_iteratedDeriv (L : ℂ →L[ℝ] ℝ) {u : ℝ → ℂ} {j : ℕ}
    (hcd : ContDiff ℝ j u) :
    iteratedDeriv j (L ∘ u) = L ∘ iteratedDeriv j u := by
  induction j with
  | zero =>
      ext x
      simp only [iteratedDeriv_zero, Function.comp_apply]
  | succ j ih =>
      ext x
      rw [iteratedDeriv_succ, ih (hcd.of_le (Nat.cast_le.mpr (Nat.le_succ j))),
        iteratedDeriv_succ]
      have hdiff : DifferentiableAt ℝ (iteratedDeriv j u) x :=
        hcd.differentiable_iteratedDeriv' j x
      exact (L.hasFDerivAt.comp_hasDerivAt x hdiff.hasDerivAt).deriv

/-- **Pointwise second-order centered finite-difference error (,
Part 1)**: for `u : ℝ → ℂ` with `ContDiff ℝ 4 u` and `Function.Periodic u 1`, `n ≥ 1`, and any
`x : ℝ`,
`‖n² (u (x + 1 / n) - 2 u x + u (x - 1 / n)) - u'' x‖ ≤ (1 / (3 n²)) sup_{y ∈ [0, 1]} ‖u⁽⁴⁾ y‖`. -/
theorem centeredSecondDiff_complex_sub_iteratedDeriv_two_le {u : ℝ → ℂ}
    (hcd : ContDiff ℝ 4 u) (hper : Function.Periodic u 1) (n : ℕ) [NeZero n] (x : ℝ) :
    ‖((n : ℂ) ^ 2) * (u (x + 1 / (n : ℝ)) - 2 * u x + u (x - 1 / (n : ℝ))) -
        iteratedDeriv 2 u x‖ ≤
      (1 / (3 * (n : ℝ) ^ 2)) * sSup ((fun y ↦ ‖iteratedDeriv 4 u y‖) '' Set.Icc 0 1) := by
  let uRe : ℝ → ℝ := Complex.reCLM ∘ u
  let uIm : ℝ → ℝ := Complex.imCLM ∘ u
  let h : ℝ := 1 / (n : ℝ)
  have hh : 0 < h := one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  have hcd_re : ContDiff ℝ 4 uRe := Complex.reCLM.contDiff.comp hcd
  have hcd_im : ContDiff ℝ 4 uIm := Complex.imCLM.contDiff.comp hcd
  have hd2_re : iteratedDeriv 2 uRe = Complex.reCLM ∘ iteratedDeriv 2 u :=
    continuousLinearMap_comp_iteratedDeriv Complex.reCLM (hcd.of_le (by decide))
  have hd2_im : iteratedDeriv 2 uIm = Complex.imCLM ∘ iteratedDeriv 2 u :=
    continuousLinearMap_comp_iteratedDeriv Complex.imCLM (hcd.of_le (by decide))
  have hd4_re : iteratedDeriv 4 uRe = Complex.reCLM ∘ iteratedDeriv 4 u :=
    continuousLinearMap_comp_iteratedDeriv Complex.reCLM hcd
  have hd4_im : iteratedDeriv 4 uIm = Complex.imCLM ∘ iteratedDeriv 4 u :=
    continuousLinearMap_comp_iteratedDeriv Complex.imCLM hcd
  let M₄ : ℝ := sSup ((fun y ↦ ‖iteratedDeriv 4 u y‖) '' Set.Icc 0 1)
  have hM₄_nonneg : 0 ≤ M₄ := Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _
  have hbdd : BddAbove ((fun y ↦ ‖iteratedDeriv 4 u y‖) '' Set.Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn
      (hcd.continuous_iteratedDeriv' 4).norm.continuousOn).bddAbove
  have hM₄_all : ∀ t : ℝ, ‖iteratedDeriv 4 u t‖ ≤ M₄ :=
    norm_iteratedDeriv_le_of_periodic hper fun y hy ↦ le_csSup hbdd ⟨y, hy, rfl⟩
  have hre := NumericalAnalysis.centeredSecondDiff_sub_iteratedDeriv_two_le
    (f := uRe) (a := x) (h := h) (M₄ := M₄) hh hcd_re.contDiffOn
    fun t _ ↦ by
      rw [hd4_re, Function.comp_apply, Complex.reCLM_apply]
      exact (Complex.abs_re_le_norm _).trans (hM₄_all t)
  have him := NumericalAnalysis.centeredSecondDiff_sub_iteratedDeriv_two_le
    (f := uIm) (a := x) (h := h) (M₄ := M₄) hh hcd_im.contDiffOn
    fun t _ ↦ by
      rw [hd4_im, Function.comp_apply, Complex.imCLM_apply]
      exact (Complex.abs_im_le_norm _).trans (hM₄_all t)
  let z : ℂ := ((n : ℂ) ^ 2) * (u (x + 1 / (n : ℝ)) - 2 * u x + u (x - 1 / (n : ℝ))) -
    iteratedDeriv 2 u x
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hn_sq : ((n : ℂ) ^ 2) = (((n ^ 2 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
  have hre_eq :
      z.re = (uRe (x + h) - 2 * uRe x + uRe (x - h)) / h ^ 2 - iteratedDeriv 2 uRe x := by
    rw [hd2_re, Function.comp_apply, Complex.reCLM_apply]
    simp only [z, uRe, h, hn_sq, Function.comp_apply, Complex.reCLM_apply, Complex.sub_re,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
      Complex.im_ofNat]
    push_cast; field_simp; ring
  have him_eq :
      z.im = (uIm (x + h) - 2 * uIm x + uIm (x - h)) / h ^ 2 - iteratedDeriv 2 uIm x := by
    rw [hd2_im, Function.comp_apply, Complex.imCLM_apply]
    simp only [z, uIm, h, hn_sq, Function.comp_apply, Complex.imCLM_apply, Complex.sub_im,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
      Complex.im_ofNat]
    push_cast; field_simp; ring
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  calc ‖z‖
      ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ (M₄ / 12) * h ^ 2 + (M₄ / 12) * h ^ 2 := by rw [hre_eq, him_eq]; exact add_le_add hre him
    _ = (1 / (6 * (n : ℝ) ^ 2)) * M₄ := by dsimp [h]; ring
    _ ≤ (1 / (3 * (n : ℝ) ^ 2)) * M₄ :=
        mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (by nlinarith))
          hM₄_nonneg

private lemma dysonSeries_eq_tsum {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (p : ℝ → B) (t : ℝ) : TauCeti.dysonSeries p t = ∑' m, TauCeti.dysonTerm p m t := rfl

private lemma dysonTerm_eq_of_eqOn_Icc {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {T : ℝ} {p q : ℝ → B} (hpq : Set.EqOn p q (Set.Icc 0 T))
    (m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    TauCeti.dysonTerm p m t = TauCeti.dysonTerm q m t := by
  induction m generalizing t with
  | zero => simp only [TauCeti.dysonTerm_zero]
  | succ m ih =>
      rw [TauCeti.dysonTerm_succ, TauCeti.dysonTerm_succ]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht.1] at hs
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      rw [ih hsT, hpq hsT]

private lemma linearPropagator_eq_of_eqOn_Icc {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {T : ℝ} {p q : ℝ → B} (hpq : Set.EqOn p q (Set.Icc 0 T))
    {t s : ℝ} (ht : t ∈ Set.Icc 0 T) (hs : s ∈ Set.Icc 0 T) :
    TauCeti.linearPropagator p t s = TauCeti.linearPropagator q t s := by
  rw [TauCeti.linearPropagator_def, TauCeti.linearPropagator_def]
  have hL : TauCeti.dysonSeriesLeft p t = TauCeti.dysonSeriesLeft q t := by
    apply MulOpposite.op_injective
    rw [TauCeti.op_dysonSeriesLeft, TauCeti.op_dysonSeriesLeft, dysonSeries_eq_tsum,
      dysonSeries_eq_tsum]
    exact tsum_congr fun m ↦
      dysonTerm_eq_of_eqOn_Icc (fun r hr ↦ congrArg MulOpposite.op (hpq hr)) m ht
  have hR : TauCeti.dysonSeries (-p) s = TauCeti.dysonSeries (-q) s := by
    rw [dysonSeries_eq_tsum, dysonSeries_eq_tsum]
    exact tsum_congr fun m ↦
      dysonTerm_eq_of_eqOn_Icc (fun r hr ↦ congrArg Neg.neg (hpq hr)) m hs
  rw [hL, hR]

private lemma exactPropagator_eq_of_eqOn_Icc {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    {T : ℝ} {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf₁ : Set.EqOn f₁ g₁ (Set.Icc 0 T)) (hf₂ : Set.EqOn f₂ g₂ (Set.Icc 0 T))
    (H₁ H₂ : B) {t s : ℝ} (ht : t ∈ Set.Icc 0 T) (hs : s ∈ Set.Icc 0 T) :
    exactPropagator f₁ f₂ H₁ H₂ t s = exactPropagator g₁ g₂ H₁ H₂ t s := by
  rw [exactPropagator_def, exactPropagator_def]
  refine linearPropagator_eq_of_eqOn_Icc (fun r hr ↦ ?_) ht hs
  rw [controlGenerator_apply, controlGenerator_apply, hf₁ hr, hf₂ hr]

private lemma sampleGrid_add_one_eq {n : ℕ} [NeZero n] {u : ℝ → ℂ}
    (hper : Function.Periodic u 1) (k : ZMod n) :
    u (((((k + 1 : ZMod n).val : ℝ)) / (n : ℝ))) =
      u ((k.val : ℝ) / (n : ℝ) + 1 / (n : ℝ)) := by
  have h := periodic_eval_gridPoint_add_one hper k
  rw [gridPoint_apply, gridPoint_apply, inv_eq_one_div] at h
  exact h

private lemma sampleGrid_sub_one_eq {n : ℕ} [NeZero n] {u : ℝ → ℂ}
    (hper : Function.Periodic u 1) (k : ZMod n) :
    u (((((k - 1 : ZMod n).val : ℝ)) / (n : ℝ))) =
      u ((k.val : ℝ) / (n : ℝ) - 1 / (n : ℝ)) := by
  have hn_pos : 0 < n := NeZero.pos n
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  by_cases hk0 : k = 0
  · subst hk0
    have hcast_eq : (((n - 1 : ℕ) : ZMod n)) = (-1 : ZMod n) := by
      rw [← add_left_inj (1 : ZMod n), ← Nat.cast_one (R := ZMod n), ← Nat.cast_add,
        Nat.sub_add_cancel hn_pos, ZMod.natCast_self, neg_add_cancel]
    have hval : ((0 - 1 : ZMod n)).val = n - 1 := by
      rw [zero_sub, ← hcast_eq, ZMod.val_natCast_of_lt (Nat.sub_lt hn_pos zero_lt_one)]
    have hsub : ((((0 - 1 : ZMod n).val : ℝ)) / (n : ℝ)) =
        (((0 : ZMod n).val : ℝ) / (n : ℝ) - 1 / (n : ℝ)) + 1 := by
      rw [hval, ZMod.val_zero, Nat.cast_sub hn_pos, Nat.cast_one, Nat.cast_zero]
      field_simp; ring
    rw [hsub, hper]
  · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun h ↦ hk0 ((ZMod.val_eq_zero k).mp h)
    have hk_lt : k.val < n := ZMod.val_lt k
    have hcast_eq : (((k.val - 1 : ℕ) : ZMod n)) = k - 1 := by
      rw [← add_left_inj (1 : ZMod n), ← Nat.cast_one (R := ZMod n), ← Nat.cast_add,
        Nat.sub_add_cancel hk_pos, ZMod.natCast_zmod_val, sub_add_cancel]
    have hval : (k - 1).val = k.val - 1 := by
      rw [← hcast_eq, ZMod.val_natCast_of_lt (by omega)]
    rw [hval, Nat.cast_sub hk_pos, Nat.cast_one]; ring_nf

private lemma continuousOn_iteratedDeriv_two {T : ℝ} {φ : ℝ → ℝ → ℂ}
    (hφ : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 4 (φ t) ∧ Function.Periodic (φ t) 1)
    (hφ4 : ContinuousOn (fun p : ℝ × ℝ ↦ ‖iteratedDeriv 4 (φ p.1) p.2‖)
      (Set.Icc 0 T ×ˢ Set.Icc 0 1))
    (hcont : ∀ x : ℝ, ContinuousOn (fun τ ↦ φ τ x) (Set.Icc 0 T)) (x : ℝ) :
    ContinuousOn (fun τ ↦ iteratedDeriv 2 (φ τ) x) (Set.Icc 0 T) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hφ4
  set M₄ : ℝ := max C 0
  have hM₄_nonneg : 0 ≤ M₄ := le_max_right C 0
  have hM₄_bound : ∀ t ∈ Set.Icc 0 T, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDeriv 4 (φ t) y‖ ≤ M₄ := fun t ht y hy ↦ by
    have hnorm : ‖‖iteratedDeriv 4 (φ t) y‖‖ ≤ C := hC (t, y) ⟨ht, hy⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hnorm
    exact hnorm.trans (le_max_left C 0)
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * M₄ / (3 * (ε / 2)))
  let m : ℕ := k + 1
  have hm_ne : NeZero m := ⟨Nat.succ_ne_zero k⟩
  have hm_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    nlinarith [show (1 : ℝ) ≤ m from by exact_mod_cast Nat.succ_pos k]
  have hrem_lt : (1 / (3 * (m : ℝ) ^ 2)) * (2 * M₄) < ε / 2 := by
    have h1 : 2 * M₄ / (3 * (ε / 2)) < (m : ℝ) ^ 2 :=
      lt_of_lt_of_le (hk.trans (by exact_mod_cast Nat.lt_succ_self k)) hm_sq
    have h2 : 2 * M₄ < (m : ℝ) ^ 2 * (3 * (ε / 2)) := (div_lt_iff₀ (by positivity)).mp h1
    rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]; linarith
  let g : ℝ → ℂ := fun t ↦ ((m : ℂ) ^ 2) *
    ((φ t (x + 1 / (m : ℝ)) - φ t₀ (x + 1 / (m : ℝ))) -
      2 * (φ t x - φ t₀ x) + (φ t (x - 1 / (m : ℝ)) - φ t₀ (x - 1 / (m : ℝ))))
  have hg_cont : ContinuousWithinAt g (Set.Icc 0 T) t₀ := by
    have h1 := (hcont (x + 1 / (m : ℝ)) t₀ ht₀).sub
      (continuousWithinAt_const (b := φ t₀ (x + 1 / (m : ℝ))))
    have h2 := (continuousWithinAt_const (b := (2 : ℂ))).mul
      ((hcont x t₀ ht₀).sub (continuousWithinAt_const (b := φ t₀ x)))
    have h3 := (hcont (x - 1 / (m : ℝ)) t₀ ht₀).sub
      (continuousWithinAt_const (b := φ t₀ (x - 1 / (m : ℝ))))
    exact (continuousWithinAt_const (b := ((m : ℂ) ^ 2))).mul ((h1.sub h2).add h3)
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.continuousWithinAt_iff.mp hg_cont (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  rw [dist_eq_norm]
  let u : ℝ → ℂ := fun y ↦ φ t y - φ t₀ y
  have hu_cd : ContDiff ℝ 4 u := (hφ t ht).1.sub (hφ t₀ ht₀).1
  have hu_per : Function.Periodic u 1 := fun y ↦ by simp only [u, (hφ t ht).2 y, (hφ t₀ ht₀).2 y]
  have hd2 : iteratedDeriv 2 u x = iteratedDeriv 2 (φ t) x - iteratedDeriv 2 (φ t₀) x :=
    iteratedDeriv_sub ((hφ t ht).1.of_le (by decide)).contDiffAt
      ((hφ t₀ ht₀).1.of_le (by decide)).contDiffAt
  have hd4 : ∀ y ∈ Set.Icc (0 : ℝ) 1, ‖iteratedDeriv 4 u y‖ ≤ 2 * M₄ := fun y hy ↦ by
    have hsub : iteratedDeriv 4 u y = iteratedDeriv 4 (φ t) y - iteratedDeriv 4 (φ t₀) y :=
      iteratedDeriv_sub (hφ t ht).1.contDiffAt (hφ t₀ ht₀).1.contDiffAt
    rw [hsub]
    exact (norm_sub_le _ _).trans (by linarith [hM₄_bound t ht y hy, hM₄_bound t₀ ht₀ y hy])
  have hsSup_le : sSup ((fun y ↦ ‖iteratedDeriv 4 u y‖) '' Set.Icc 0 1) ≤ 2 * M₄ :=
    Real.sSup_le (fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ hd4 y hy) (by positivity)
  have herr' : ‖g t - (iteratedDeriv 2 (φ t) x - iteratedDeriv 2 (φ t₀) x)‖ ≤
      (1 / (3 * (m : ℝ) ^ 2)) * (2 * M₄) := by
    rw [show g t = ((m : ℂ) ^ 2) * (u (x + 1 / (m : ℝ)) - 2 * u x + u (x - 1 / (m : ℝ))) from rfl,
      ← hd2]
    exact (centeredSecondDiff_complex_sub_iteratedDeriv_two_le hu_cd hu_per m x).trans
      (mul_le_mul_of_nonneg_left hsSup_le (by positivity))
  have hg_lt : ‖g t‖ < ε / 2 := by
    have h0 : g t₀ = 0 := by simp [g]
    simpa [dist_eq_norm, h0] using hδ_bound ht hdist
  have htri : ‖iteratedDeriv 2 (φ t) x - iteratedDeriv 2 (φ t₀) x‖ ≤
      ‖g t‖ + ‖g t - (iteratedDeriv 2 (φ t) x - iteratedDeriv 2 (φ t₀) x)‖ := by
    calc ‖iteratedDeriv 2 (φ t) x - iteratedDeriv 2 (φ t₀) x‖
        = ‖g t - (g t - (iteratedDeriv 2 (φ t) x - iteratedDeriv 2 (φ t₀) x))‖ := by ring_nf
      _ ≤ ‖g t‖ + ‖g t - (iteratedDeriv 2 (φ t) x - iteratedDeriv 2 (φ t₀) x)‖ :=
          norm_sub_le _ _
  linarith

/-- **Global spatial finite-difference discretization error (,
Part 2)**: for `T ≥ 0`, `n ≥ 1`, `f₁, f₂` continuous on `[0, T]`, and `φ` solving the continuous
time-dependent Schrödinger equation `i ∂_t φ = (-f₁(t) ∂_x² + f₂(t) V(x)) φ` with `C⁴`
1-periodic spatial slices and continuous fourth spatial derivative norm on `[0, T] × [0, 1]`,
`‖sampleGrid n (φ t) - exactPropagator f₁ f₂ H₁ H₂ t 0 (sampleGrid n (φ 0))‖_⋆ ≤
  (t / (3 n²)) ‖f₁‖_∞ sup_{s ∈ [0, t], y ∈ [0, 1]} ‖∂_x⁴ φ(s, y)‖`. -/
theorem harmonic_space_error {T : ℝ} (hT : 0 ≤ T) (n : ℕ) [NeZero n]
    {f₁ f₂ : ℝ → ℝ} (hf₁ : ContinuousOn f₁ (Set.Icc 0 T))
    (hf₂ : ContinuousOn f₂ (Set.Icc 0 T)) (V : ℝ → ℝ) {φ : ℝ → ℝ → ℂ}
    (hφ : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 4 (φ t) ∧ Function.Periodic (φ t) 1)
    (hφ4 : ContinuousOn (fun p : ℝ × ℝ ↦ ‖iteratedDeriv 4 (φ p.1) p.2‖)
      (Set.Icc 0 T ×ˢ Set.Icc 0 1))
    (hPDE : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      HasDerivAt (fun τ ↦ φ τ x)
        (-Complex.I * ((f₁ t : ℂ) * (-iteratedDeriv 2 (φ t) x) +
          (f₂ t : ℂ) * ((V x : ℂ) * φ t x))) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    rescaledNorm
        (sampleGrid n (φ t) -
          exactPropagator f₁ f₂ (fdLaplacianOp n) (fdPotentialOp V n) t 0
            (sampleGrid n (φ 0))) ≤
      (t / (3 * (n : ℝ) ^ 2)) * supNormIcc f₁ T *
        sSup ((fun p : ℝ × ℝ ↦ ‖iteratedDeriv 4 (φ p.1) p.2‖) ''
          (Set.Icc 0 t ×ˢ Set.Icc 0 1)) := by
  let H₁ := fdLaplacianOp n
  let H₂ := fdPotentialOp V n
  let f₁' := TauCeti.extendIcc 0 T hT f₁
  let f₂' := TauCeti.extendIcc 0 T hT f₂
  have hf₁' : Continuous f₁' := TauCeti.continuous_extendIcc_of_continuousOn hT hf₁
  have hf₂' : Continuous f₂' := TauCeti.continuous_extendIcc_of_continuousOn hT hf₂
  have hcont_pt : ∀ x : ℝ, ContinuousOn (fun τ ↦ φ τ x) (Set.Icc 0 T) := fun x τ hτ ↦
    (hPDE τ hτ x).continuousAt.continuousWithinAt
  have hcont_d2 : ∀ x : ℝ, ContinuousOn (fun τ ↦ iteratedDeriv 2 (φ τ) x) (Set.Icc 0 T) :=
    fun x ↦ continuousOn_iteratedDeriv_two hφ hφ4 hcont_pt x
  let r : ℝ → ℝ → ℂ := fun τ x ↦
    ((n : ℂ) ^ 2) * (φ τ (x + 1 / (n : ℝ)) - 2 * φ τ x + φ τ (x - 1 / (n : ℝ))) -
      iteratedDeriv 2 (φ τ) x
  let R : ℝ → EuclideanSpace ℂ (ZMod n) := fun τ ↦
    (-Complex.I * (f₁ τ : ℂ)) • sampleGrid n (r τ)
  let u_tilde : ℝ → EuclideanSpace ℂ (ZMod n) := fun τ ↦ sampleGrid n (φ τ)
  have hR_cont : ContinuousOn R (Set.Icc 0 T) := by
    have hcoeff : ContinuousOn (fun τ : ℝ ↦ -Complex.I * (f₁ τ : ℂ)) (Set.Icc 0 T) :=
      continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hf₁)
    have hgrid_pi : ContinuousOn
        (fun τ : ℝ ↦ fun k : ZMod n ↦ r τ ((k.val : ℝ) / (n : ℝ))) (Set.Icc 0 T) := by
      rw [continuousOn_pi]
      intro k
      set xk : ℝ := (k.val : ℝ) / (n : ℝ)
      exact (continuousOn_const.mul
        (((hcont_pt (xk + 1 / (n : ℝ))).sub (continuousOn_const.mul (hcont_pt xk))).add
          (hcont_pt (xk - 1 / (n : ℝ))))).sub (hcont_d2 xk)
    have htoLp : Continuous (WithLp.toLp 2 : (ZMod n → ℂ) → EuclideanSpace ℂ (ZMod n)) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ZMod n ↦ ℂ)).symm.continuous
    exact hcoeff.smul (htoLp.comp_continuousOn hgrid_pi)
  have hu_deriv : ∀ τ ∈ Set.Icc 0 T,
      HasDerivAt u_tilde (controlGenerator f₁' f₂' H₁ H₂ τ (u_tilde τ) + R τ) τ := by
    intro τ hτ
    have hpi : HasDerivAt (fun s : ℝ ↦ fun k : ZMod n ↦ φ s ((k.val : ℝ) / (n : ℝ)))
        (fun k : ZMod n ↦
          -Complex.I * ((f₁ τ : ℂ) * (-iteratedDeriv 2 (φ τ) ((k.val : ℝ) / (n : ℝ))) +
            (f₂ τ : ℂ) * ((V ((k.val : ℝ) / (n : ℝ)) : ℂ) *
              φ τ ((k.val : ℝ) / (n : ℝ))))) τ :=
      hasDerivAt_pi.2 fun k ↦ hPDE τ hτ ((k.val : ℝ) / (n : ℝ))
    let e : (ZMod n → ℂ) →L[ℝ] EuclideanSpace ℂ (ZMod n) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ZMod n ↦ ℂ)).symm.toContinuousLinearMap
    refine (e.hasFDerivAt.comp_hasDerivAt τ hpi).congr_deriv ?_
    ext k
    have hf1_eq : f₁' τ = f₁ τ := TauCeti.extendIcc_of_mem hT f₁ hτ
    have hf2_eq : f₂' τ = f₂ τ := TauCeti.extendIcc_of_mem hT f₂ hτ
    have hp1 := sampleGrid_add_one_eq (hφ τ hτ).2 k
    have hm1 := sampleGrid_sub_one_eq (hφ τ hτ).2 k
    have he_apply : ∀ (f : ZMod n → ℂ) (j : ZMod n), (e f) j = f j := fun _ _ ↦ rfl
    have hL : ∀ j : ZMod n, (fdLaplacianOp n (sampleGrid n (φ τ))) j =
        (n : ℂ) ^ 2 * (2 * φ τ ((j.val : ℝ) / (n : ℝ)) -
          φ τ (((j + 1 : ZMod n).val : ℝ) / (n : ℝ)) -
          φ τ (((j - 1 : ZMod n).val : ℝ) / (n : ℝ))) := fun j ↦ by
      rw [fdLaplacianOp_apply, sampleGrid_apply, sampleGrid_apply, sampleGrid_apply]
    have hP : ∀ j : ZMod n, (fdPotentialOp V n (sampleGrid n (φ τ))) j =
        (V ((j.val : ℝ) / (n : ℝ)) : ℂ) * φ τ ((j.val : ℝ) / (n : ℝ)) := fun j ↦ by
      rw [fdPotentialOp_apply, sampleGrid_apply]
    change (e _) k = (controlGenerator f₁' f₂' (fdLaplacianOp n) (fdPotentialOp V n) τ
      (sampleGrid n (φ τ)) + R τ) k
    simp only [he_apply, PiLp.add_apply, controlGenerator_apply, sub_apply, smul_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hL k, hP k, hf1_eq, hf2_eq, hp1, hm1, R,
      sampleGrid_apply, r]
    ring
  have hduhamel := exactPropagator_apply_sub_of_hasDerivAt hf₁' hf₂' H₁ H₂ ht.1
    (u_tilde := u_tilde) (u₀ := sampleGrid n (φ 0)) rfl
    (hR_cont.mono (Set.Icc_subset_Icc_right ht.2)) fun τ hτ ↦ hu_deriv τ ⟨hτ.1, hτ.2.trans ht.2⟩
  have hexact_eq : exactPropagator f₁' f₂' H₁ H₂ t 0 = exactPropagator f₁ f₂ H₁ H₂ t 0 :=
    exactPropagator_eq_of_eqOn_Icc (TauCeti.extendIcc_eqOn_Icc hT f₁)
      (TauCeti.extendIcc_eqOn_Icc hT f₂) H₁ H₂ ht ⟨le_rfl, hT⟩
  let M₄ : ℝ :=
    sSup ((fun p : ℝ × ℝ ↦ ‖iteratedDeriv 4 (φ p.1) p.2‖) '' (Set.Icc 0 t ×ˢ Set.Icc 0 1))
  have hM₄_nonneg : 0 ≤ M₄ := Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _
  have hbdd : BddAbove
      ((fun p : ℝ × ℝ ↦ ‖iteratedDeriv 4 (φ p.1) p.2‖) '' (Set.Icc 0 t ×ˢ Set.Icc 0 1)) :=
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (hφ4.mono (Set.prod_mono_left (Set.Icc_subset_Icc_right ht.2)))).bddAbove
  have hR_bound : ∀ s ∈ Set.Icc 0 t,
      ‖R s‖ ≤ Real.sqrt n * ((1 / (3 * (n : ℝ) ^ 2)) * M₄) * supNormIcc f₁ T := fun s hs ↦ by
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hsSup_s : sSup ((fun y ↦ ‖iteratedDeriv 4 (φ s) y‖) '' Set.Icc 0 1) ≤ M₄ :=
      Real.sSup_le (fun _ ⟨y, hy, h⟩ ↦ h ▸ le_csSup hbdd ⟨(s, y), ⟨hs, hy⟩, rfl⟩) hM₄_nonneg
    have hr_pt : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖r s x‖ ≤ (1 / (3 * (n : ℝ) ^ 2)) * M₄ := fun x _ ↦
      (centeredSecondDiff_complex_sub_iteratedDeriv_two_le (hφ s hsT).1 (hφ s hsT).2 n x).trans
        (mul_le_mul_of_nonneg_left hsSup_s (by positivity))
    have hr_rescaled := rescaledNorm_sampleGrid_le n hr_pt
    have hr_norm : ‖sampleGrid n (r s)‖ ≤ Real.sqrt n * ((1 / (3 * (n : ℝ) ^ 2)) * M₄) := by
      have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
      rw [rescaledNorm_apply, ZMod.card] at hr_rescaled
      calc ‖sampleGrid n (r s)‖
          = Real.sqrt n * ((Real.sqrt n)⁻¹ * ‖sampleGrid n (r s)‖) :=
            (mul_inv_cancel_left₀ hsqrt.ne' _).symm
        _ ≤ Real.sqrt n * ((1 / (3 * (n : ℝ) ^ 2)) * M₄) :=
            mul_le_mul_of_nonneg_left hr_rescaled hsqrt.le
    have hcoeff_norm : ‖-Complex.I * (f₁ s : ℂ)‖ ≤ supNormIcc f₁ T := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le_supNormIcc hf₁ hsT
    calc ‖R s‖
        = ‖-Complex.I * (f₁ s : ℂ)‖ * ‖sampleGrid n (r s)‖ := norm_smul _ _
      _ ≤ supNormIcc f₁ T * (Real.sqrt n * ((1 / (3 * (n : ℝ) ^ 2)) * M₄)) :=
          mul_le_mul hcoeff_norm hr_norm (norm_nonneg _) (supNormIcc_nonneg f₁ T)
      _ = Real.sqrt n * ((1 / (3 * (n : ℝ) ^ 2)) * M₄) * supNormIcc f₁ T := by ring
  have hint_bound : ∀ s ∈ Set.uIoc 0 t,
      ‖exactPropagator f₁' f₂' H₁ H₂ t s (R s)‖ ≤
        Real.sqrt n * ((1 / (3 * (n : ℝ) ^ 2)) * M₄) * supNormIcc f₁ T := fun s hs ↦ by
    have hs' := Set.uIoc_subset_uIcc hs
    rw [Set.uIcc_of_le ht.1] at hs'
    rw [norm_exactPropagator_apply hf₁' hf₂' (isSelfAdjoint_fdLaplacianOp n)
      (isSelfAdjoint_fdPotentialOp V n) t s (R s)]
    exact hR_bound s hs'
  have hnorm_diff :
      ‖sampleGrid n (φ t) - exactPropagator f₁ f₂ H₁ H₂ t 0 (sampleGrid n (φ 0))‖ ≤
        Real.sqrt n * ((1 / (3 * (n : ℝ) ^ 2)) * M₄) * supNormIcc f₁ T * t := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hint_bound
    rw [show |t - 0| = t from by simp [abs_of_nonneg ht.1]] at hle
    rw [← hexact_eq, show sampleGrid n (φ t) = u_tilde t from rfl, hduhamel]
    exact hle
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  rw [rescaledNorm_apply, ZMod.card]
  calc (Real.sqrt n)⁻¹ *
        ‖sampleGrid n (φ t) - exactPropagator f₁ f₂ H₁ H₂ t 0 (sampleGrid n (φ 0))‖
      ≤ (Real.sqrt n)⁻¹ *
          (Real.sqrt n * ((1 / (3 * (n : ℝ) ^ 2)) * M₄) * supNormIcc f₁ T * t) :=
        mul_le_mul_of_nonneg_left hnorm_diff (by positivity)
    _ = (t / (3 * (n : ℝ) ^ 2)) * supNormIcc f₁ T * M₄ := by
        rw [← mul_assoc ((Real.sqrt n)⁻¹), ← mul_assoc ((Real.sqrt n)⁻¹),
          inv_mul_cancel_left₀ hsqrt.ne']
        ring

end SpatialError

end Papers.arxiv_2012_13105
