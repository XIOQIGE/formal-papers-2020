module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jemima M. Tabeart, Sarah L. Dance, Amos S.
   Lawless, Nancy K. Nichols, Joanne A. Waller, "New bounds on the condition number of the
   Hessian of the preconditioned variational data assimilation problem", arXiv:2010.08416,
   https://arxiv.org/abs/2010.08416. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2010_08416.Defs
public import PaperLib.Analysis.Fourier.MaternKernel
public import PaperLib.Analysis.Matrix.CirculantHermitian
public import PaperLib.Combinatorics.HadamardMatrix.BackCirculant
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient

import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Numerical Framework: SOAR Correlation Matrices, Observation Operators, and CG Conditioning

This module formalizes Section 4 and the exact analytical properties underlying Section 5 of
Tabeart et al., "New bounds on the condition number of the Hessian of the preconditioned
variational data assimilation problem" (`arXiv:2010.08416`):

- **Definition 3 (`soarMatrix`)**: Second-order autoregressive (SOAR) correlation matrix on the
  unit circle with chordal distance `|2 sin(π (j - i) / N)|` and correlation lengthscale `L > 0`,
  together with unit diagonal, symmetry, entrywise positivity, row-circulant structure, and strict
  positive definiteness proved via 2D unit-circle embedding into the Matérn-`3/2` correlation
  kernel (`Real.maternCorrelation_three_halves`) and Fourier spectral density inversion.
- **Definition 4 (`directObsOp`, `obsOpH1`, `obsOpH2`, `obsOpH3`, `obsOpH4Example`)**: Direct
  observation operators, alternating-grid operator `H₂`, 5-point smoothed operator `H₃`, and a
  clustered direct observation selector representing `H₄`.
- **Section 4.1 & Section 5 analytical properties**:
  - Orthonormal row property `H Hᵀ = I` for direct observation operators
    (`directObsOp_mul_transpose_eq_one`), implying that the first term in the factorised lower
    bound dominates the second (`directObsOp_factorised_lower_first_ge_second`).
  - Universal lower bound `2 ≤ κ(Ŝ)` for any direct observation operator with `0 < p < N` and any
    background and observation correlation matrices
    (`two_le_condNumber_precondHessian_of_directObsOp`,
    `two_le_condNumber_precondHessian_soar_directObsOp`).
  - Circulant structure preservation `(H B Hᵀ).IsRowCirculant` for both `H₂` and `H₃`
    (`obsOpH2_mul_circulant_mul_transpose`, `obsOpH3_mul_circulant_mul_transpose`).
  - Exact equal-lengthscale identity `H₂ B H₂ᵀ = R` when `L_R = L_B = L`
    (`obsOpH2_mul_soarMatrix_mul_transpose_eq`), yielding exact preconditioned Hessian condition
    number `κ(Ŝ) = 2` (`condNumber_precondHessian_soar_equal_lengthscale`).
- **Section 4.2 & Section 5 Conjugate Gradient bounds & non-vacuity witness**: Energy-norm
  convergence rate in terms of `κ(Ŝ)` (`cgIterate_precondHessian_energyNorm_bound`), Krylov
  finite-termination bound (`cgIterate_precondHessian_finrank_termination`), and an explicit
  3D-Var SOAR witness (`exists_threeDVar_soar_nonvacuous_witness`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `Tabeart20PreconditioningResubCleanCopy.tex` (`arXiv:2010.08416`):
  - Section 4, Definition 3 (, eqs.
    `\eqref{eq:6:SOAReq}`, `\eqref{eq:6:Deltax}`): `gridAngleStep`, `gridChordalStep`,
    `soarChordalDist`, `soarMatrix`, `soarMatrix_isRowCirculant`, `soarMatrix_posDef`,
    `isCorrelationMatrix_soarMatrix`.
  - Definition 4 & Figure 1: `directObsOp`,
    `obsOpH1`, `obsOpH2`, `obsOpH3`, `obsOpH4Example`.
  - Section 4.1: `directObsOp_mul_transpose_eq_one`,
    `directObsOp_factorised_lower_first_ge_second`.
  - Section 4.2: `cgIterate_precondHessian_energyNorm_bound`,
    `cgIterate_precondHessian_finrank_termination`.
  - Section 5 & Conclusions: `obsOpH2_mul_circulant_mul_transpose`,
    `obsOpH3_mul_circulant_mul_transpose`, `obsOpH2_mul_soarMatrix_mul_transpose_eq`,
    `condNumber_precondHessian_soar_equal_lengthscale`,
    `two_le_condNumber_precondHessian_of_directObsOp`,
    `two_le_condNumber_precondHessian_soar_directObsOp`,
    `exists_threeDVar_soar_nonvacuous_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2010_08416

open Matrix
open scoped InnerProductSpace MatrixOrder

/-! ### 1. SOAR Correlation Matrix on the Unit Circle (Definition 3) -/

section SOARMatrix

/-- Angular spacing `θ = 2π / N` between adjacent grid points on the unit circle. -/
noncomputable def gridAngleStep (N : ℕ) : ℝ :=
  2 * Real.pi / (N : ℝ)

theorem gridAngleStep_def (N : ℕ) :
    gridAngleStep N = 2 * Real.pi / (N : ℝ) := by
  rfl

@[simp]
theorem gridAngleStep_apply (N : ℕ) :
    gridAngleStep N = 2 * Real.pi / (N : ℝ) := by
  rfl

/-- Chordal distance `Δx = 2 sin(π / N)` between adjacent grid points on the unit circle. -/
noncomputable def gridChordalStep (N : ℕ) : ℝ :=
  2 * Real.sin (Real.pi / (N : ℝ))

theorem gridChordalStep_def (N : ℕ) :
    gridChordalStep N = 2 * Real.sin (Real.pi / (N : ℝ)) := by
  rfl

@[simp]
theorem gridChordalStep_apply (N : ℕ) :
    gridChordalStep N = 2 * Real.sin (Real.pi / (N : ℝ)) := by
  rfl

/-- Chordal distance `|2 sin(π (j - i) / N)|` between grid points `i` and `j` on the unit
circle. -/
noncomputable def soarChordalDist (N : ℕ) (i j : Fin N) : ℝ :=
  |2 * Real.sin (Real.pi * ((j.1 : ℝ) - (i.1 : ℝ)) / (N : ℝ))|

theorem soarChordalDist_def (N : ℕ) :
    soarChordalDist N = fun i j ↦
      |2 * Real.sin (Real.pi * ((j.1 : ℝ) - (i.1 : ℝ)) / (N : ℝ))| := by
  rfl

@[simp]
theorem soarChordalDist_apply (N : ℕ) (i j : Fin N) :
    soarChordalDist N i j =
      |2 * Real.sin (Real.pi * ((j.1 : ℝ) - (i.1 : ℝ)) / (N : ℝ))| := by
  rfl

/-- Chordal distance is always nonnegative. -/
theorem soarChordalDist_nonneg (N : ℕ) (i j : Fin N) :
    0 ≤ soarChordalDist N i j :=
  abs_nonneg _

/-- Chordal distance from a grid point to itself vanishes. -/
theorem soarChordalDist_self (N : ℕ) (i : Fin N) :
    soarChordalDist N i i = 0 := by
  simp [soarChordalDist_apply]

/-- Chordal distance is symmetric in `i` and `j`. -/
theorem soarChordalDist_symm (N : ℕ) (i j : Fin N) :
    soarChordalDist N i j = soarChordalDist N j i := by
  simp only [soarChordalDist_apply]
  have harg : Real.pi * ((j.1 : ℝ) - (i.1 : ℝ)) / (N : ℝ) =
      -(Real.pi * ((i.1 : ℝ) - (j.1 : ℝ)) / (N : ℝ)) := by
    ring
  rw [harg, Real.sin_neg, mul_neg, abs_neg]

/-- For `2 ≤ N`, the chordal distance between consecutive grid points `i` and `i + 1` equals
`gridChordalStep N`. -/
theorem soarChordalDist_adjacent {N : ℕ} (hN : 2 ≤ N) (i : Fin N) (hi : i.1 + 1 < N) :
    soarChordalDist N i ⟨i.1 + 1, hi⟩ = gridChordalStep N := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have harg : Real.pi * (((i.1 + 1 : ℕ) : ℝ) - (i.1 : ℝ)) / (N : ℝ) = Real.pi / (N : ℝ) := by
    push_cast
    ring
  rw [soarChordalDist_apply, gridChordalStep_apply, harg]
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi / (N : ℝ)) :=
    Real.sin_nonneg_of_mem_Icc
      ⟨by positivity, div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ N))⟩
  exact abs_of_nonneg (by positivity)

/-- Chordal distance depends only on the cyclic difference `(j - i : Fin N)`. -/
theorem soarChordalDist_sub (N : ℕ) (i j : Fin N) :
    soarChordalDist N i j =
      |2 * Real.sin (Real.pi * ((j - i : Fin N).1 : ℝ) / (N : ℝ))| := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr i.pos
  simp only [soarChordalDist_apply, Fin.val_sub]
  by_cases hij : i.1 ≤ j.1
  · have hmod : (N - i.1 + j.1) % N = j.1 - i.1 := by
      rw [show N - i.1 + j.1 = (j.1 - i.1) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hmod, Nat.cast_sub hij]
  · have hmod : (N - i.1 + j.1) % N = N - i.1 + j.1 := Nat.mod_eq_of_lt (by omega)
    have hcast : ((N - i.1 + j.1 : ℕ) : ℝ) = (j.1 : ℝ) - (i.1 : ℝ) + (N : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub (by omega)]
      ring
    have harg : Real.pi * ((j.1 : ℝ) - (i.1 : ℝ) + (N : ℝ)) / (N : ℝ) =
        Real.pi * ((j.1 : ℝ) - (i.1 : ℝ)) / (N : ℝ) + Real.pi := by
      field_simp [hN_pos.ne']
    rw [hmod, hcast, harg, Real.sin_add_pi, mul_neg, abs_neg]

/-- Second-order autoregressive (SOAR) correlation matrix
`D(i, j) = (1 + d_{i,j}/L) exp(-d_{i,j}/L)` on `N` equispaced grid points on the unit circle with
correlation lengthscale `L`. -/
noncomputable def soarMatrix (N : ℕ) (L : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    (1 + soarChordalDist N i j / L) * Real.exp (-soarChordalDist N i j / L)

theorem soarMatrix_def (N : ℕ) (L : ℝ) :
    soarMatrix N L = Matrix.of fun i j ↦
      (1 + soarChordalDist N i j / L) * Real.exp (-soarChordalDist N i j / L) := by
  rfl

@[simp]
theorem soarMatrix_apply (N : ℕ) (L : ℝ) (i j : Fin N) :
    soarMatrix N L i j =
      (1 + soarChordalDist N i j / L) * Real.exp (-soarChordalDist N i j / L) := by
  rfl

/-- Every diagonal entry of `soarMatrix N L` equals `1`. -/
theorem soarMatrix_diag (N : ℕ) (L : ℝ) (i : Fin N) :
    soarMatrix N L i i = 1 := by
  simp [soarMatrix_apply]

/-- `soarMatrix N L` is symmetric (`Dᵀ = D`). -/
theorem soarMatrix_transpose (N : ℕ) (L : ℝ) :
    (soarMatrix N L)ᵀ = soarMatrix N L := by
  ext i j
  simp only [Matrix.transpose_apply, soarMatrix_apply, soarChordalDist_symm]

/-- `soarMatrix N L` is real symmetric (Hermitian). -/
theorem soarMatrix_isHermitian (N : ℕ) (L : ℝ) :
    (soarMatrix N L).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, soarMatrix_apply, soarChordalDist_symm]

/-- Every entry of `soarMatrix N L` is strictly positive when `0 < L`. -/
theorem soarMatrix_pos_entry (N : ℕ) {L : ℝ} (hL : 0 < L) (i j : Fin N) :
    0 < soarMatrix N L i j := by
  rw [soarMatrix_apply]
  have hd : 0 ≤ soarChordalDist N i j := soarChordalDist_nonneg N i j
  positivity

/-- `soarMatrix N L` is row-circulant for every `N` and `L`. -/
theorem soarMatrix_isRowCirculant (N : ℕ) (L : ℝ) :
    (soarMatrix N L).IsRowCirculant := by
  let a : Fin N → ℝ := fun k ↦
    (1 + |2 * Real.sin (Real.pi * (k.1 : ℝ) / (N : ℝ))| / L) *
      Real.exp (-|2 * Real.sin (Real.pi * (k.1 : ℝ) / (N : ℝ))| / L)
  refine ⟨a, ?_⟩
  ext i j
  simp only [soarMatrix_apply, Matrix.rowCirculant_apply, soarChordalDist_sub, a]

/-! #### Positive Definiteness via Unit-Circle Embedding and Matérn-`3/2` Spectral Representation -/

/-- Embedding of the `j`-th equispaced grid point on the unit circle into
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def circleGridPoint (N : ℕ) (j : Fin N) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![Real.cos (2 * Real.pi * (j.1 : ℝ) / (N : ℝ)),
      Real.sin (2 * Real.pi * (j.1 : ℝ) / (N : ℝ))]

private lemma circleGridPoint_norm_sq (N : ℕ) (j : Fin N) :
    ‖circleGridPoint N j‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, circleGridPoint, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  exact Real.cos_sq_add_sin_sq _

/-- The Euclidean distance between `circleGridPoint N i` and `circleGridPoint N j` equals the
chordal distance `soarChordalDist N i j`. -/
theorem norm_circleGridPoint_sub (N : ℕ) (i j : Fin N) :
    ‖circleGridPoint N i - circleGridPoint N j‖ = soarChordalDist N i j := by
  set α : ℝ := 2 * Real.pi * (i.1 : ℝ) / (N : ℝ)
  set β : ℝ := 2 * Real.pi * (j.1 : ℝ) / (N : ℝ)
  set φ : ℝ := Real.pi * ((j.1 : ℝ) - (i.1 : ℝ)) / (N : ℝ)
  have hsq : ‖circleGridPoint N i - circleGridPoint N j‖ ^ 2 = (2 * Real.sin φ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, circleGridPoint,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have hcs1 : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
    have hcs2 : Real.cos β ^ 2 + Real.sin β ^ 2 = 1 := Real.cos_sq_add_sin_sq β
    have hsub : Real.cos α * Real.cos β + Real.sin α * Real.sin β = Real.cos (α - β) :=
      (Real.cos_sub α β).symm
    have hαβ : α - β = -(2 * φ) := by
      dsimp only [α, β, φ]
      ring
    have hcos2 : Real.cos (2 * φ) = 1 - 2 * Real.sin φ ^ 2 := by
      rw [Real.cos_two_mul]
      linarith [Real.cos_sq_add_sin_sq φ]
    have hcos_eq : Real.cos (α - β) = 1 - 2 * Real.sin φ ^ 2 := by
      rw [hαβ, Real.cos_neg, hcos2]
    linear_combination hcs1 + hcs2 - 2 * hsub - 2 * hcos_eq
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs, soarChordalDist_apply]

/-- Equispaced grid points on the unit circle are pairwise distinct. -/
theorem circleGridPoint_injective (N : ℕ) :
    Function.Injective (circleGridPoint N) := by
  intro i j hij
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr i.pos
  have hdist : soarChordalDist N i j = 0 := by
    rw [← norm_circleGridPoint_sub, hij, sub_self, norm_zero]
  simp only [soarChordalDist_apply, abs_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero,
    false_or] at hdist
  set φ : ℝ := Real.pi * ((j.1 : ℝ) - (i.1 : ℝ)) / (N : ℝ)
  have hi_lt : (i.1 : ℝ) < (N : ℝ) := Nat.cast_lt.mpr i.isLt
  have hj_lt : (j.1 : ℝ) < (N : ℝ) := Nat.cast_lt.mpr j.isLt
  have hφ_gt : -Real.pi < φ := by
    dsimp only [φ]
    rw [lt_div_iff₀ hN_pos]
    nlinarith [Real.pi_pos]
  have hφ_lt : φ < Real.pi := by
    dsimp only [φ]
    rw [div_lt_iff₀ hN_pos]
    nlinarith [Real.pi_pos]
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hdist
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by
    nlinarith [Real.pi_pos]
  have hk_lt : (k : ℝ) < (1 : ℝ) := by
    nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by
    have hk_int_gt : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    have hk_int_lt : k < (1 : ℤ) := by exact_mod_cast hk_lt
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hk
  have hdiff : (j.1 : ℝ) - (i.1 : ℝ) = 0 := by
    dsimp only [φ] at hk
    have hmul := (div_eq_zero_iff.mp hk.symm).resolve_right hN_pos.ne'
    exact (mul_eq_zero.mp hmul).resolve_left Real.pi_ne_zero
  have hij_nat : j.1 = i.1 := Nat.cast_injective (sub_eq_zero.mp hdiff)
  exact Fin.ext hij_nat.symm

/-- Each entry `soarMatrix N L i j` equals the isotropic Matérn-`3/2` correlation function
`Real.maternCorrelation (3 / 2) (1 / L) (circleGridPoint N i - circleGridPoint N j)`. -/
theorem soarMatrix_eq_maternCorrelation (N : ℕ) {L : ℝ} (hL : 0 < L) (i j : Fin N) :
    soarMatrix N L i j =
      Real.maternCorrelation (3 / 2) (1 / L) (circleGridPoint N i - circleGridPoint N j) := by
  rw [Real.maternCorrelation_three_halves (one_div_pos.mpr hL), norm_circleGridPoint_sub,
    soarMatrix_apply]
  have h1 : (1 / L) * soarChordalDist N i j = soarChordalDist N i j / L := by ring
  have h2 : -(1 / L) * soarChordalDist N i j = -soarChordalDist N i j / L := by ring
  rw [h1, h2]

private lemma exists_unit_roots_vandermonde_injective {N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (hx : Function.Injective x)
    (hx_unit : ∀ j : Fin N, ‖x j‖ = 1) :
    ∃ (u : EuclideanSpace ℝ (Fin 2)) (z : Fin N → ℂ),
      Function.Injective z ∧
      ∀ j : Fin N, z j = Complex.exp ((⟪u, x j⟫_ℝ : ℂ) * Complex.I) := by
  let bad : Finset ℝ := Finset.univ.image fun p : Fin N × Fin N ↦
    -(x p.1 - x p.2).ofLp 0 / (x p.1 - x p.2).ofLp 1
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, t]
  have hu₀_inj : Function.Injective (fun j : Fin N ↦ ⟪u₀, x j⟫_ℝ) := by
    intro i j hij
    dsimp only at hij
    by_contra hne
    have hdiff_ne : x i - x j ≠ 0 := sub_ne_zero.mpr (fun h ↦ hne (hx h))
    have hinner0 : ⟪u₀, x i - x j⟫_ℝ = 0 := by
      rw [inner_sub_right, hij, sub_self]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner0
    simp only [Fin.sum_univ_two, star_trivial, u₀, Matrix.cons_val_zero,
      Matrix.cons_val_one, dotProduct] at hinner0
    by_cases hy1 : (x i - x j).ofLp 1 = 0
    · rw [hy1, zero_mul, add_zero, mul_one] at hinner0
      apply hdiff_ne
      apply WithLp.ofLp_injective 2
      ext k
      fin_cases k <;> simp [hinner0, hy1]
    · apply ht
      refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, ?_⟩
      field_simp [hy1]
      linarith
  let c : ℝ := (‖u₀‖ + 1)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (by positivity)
  let u : EuclideanSpace ℝ (Fin 2) := c • u₀
  let z : Fin N → ℂ := fun j ↦ Complex.exp ((⟪u, x j⟫_ℝ : ℂ) * Complex.I)
  refine ⟨u, z, fun i j hij ↦ ?_, fun _ ↦ rfl⟩
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hij
  have hre : ⟪u, x i⟫_ℝ - ⟪u, x j⟫_ℝ = 2 * Real.pi * (k : ℝ) := by
    have him := congrArg Complex.im hk
    simp at him
    linarith
  have hnorm_u : ‖u‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, inv_mul_lt_iff₀ (by positivity)]
    linarith
  have hnorm_diff : ‖x i - x j‖ ≤ 2 := by
    calc ‖x i - x j‖ ≤ ‖x i‖ + ‖x j‖ := norm_sub_le _ _
      _ = 2 := by rw [hx_unit i, hx_unit j]; norm_num
  have habs : |⟪u, x i⟫_ℝ - ⟪u, x j⟫_ℝ| < 2 * Real.pi := by
    rw [← inner_sub_right]
    calc |⟪u, x i - x j⟫_ℝ| ≤ ‖u‖ * ‖x i - x j‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u‖ * 2 := mul_le_mul_of_nonneg_left hnorm_diff (norm_nonneg _)
      _ < 1 * 2 := mul_lt_mul_of_pos_right hnorm_u two_pos
      _ < 2 * Real.pi := by linarith [Real.two_le_pi]
  rw [hre, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at habs
  have hk_abs : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
  have hk_int : |k| < 1 := by exact_mod_cast hk_abs
  have hk0 : k = 0 := by
    rcases abs_lt.mp hk_int with ⟨h1, h2⟩
    omega
  rw [hk0, Int.cast_zero, mul_zero, sub_eq_zero] at hre
  simp only [u, inner_smul_left, RCLike.conj_to_real] at hre
  exact hu₀_inj (mul_left_cancel₀ hc_pos.ne' hre)

/-- For every `N` and `0 < L`, the SOAR correlation matrix `soarMatrix N L` is positive
definite (`(soarMatrix N L).PosDef`). -/
theorem soarMatrix_posDef (N : ℕ) {L : ℝ} (hL : 0 < L) :
    (soarMatrix N L).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨soarMatrix_isHermitian N L, fun v hv ↦ ?_⟩
  let x : Fin N → EuclideanSpace ℝ (Fin 2) := circleGridPoint N
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := Real.maternSpectralDensity 2 (3 / 2) (1 / L)
  have hnu : (0 : ℝ) < 3 / 2 := by norm_num
  have ha : 0 < 1 / L := one_div_pos.mpr hL
  have hf_int : MeasureTheory.Integrable f := by
    simpa only [finrank_euclideanSpace_fin] using
      Real.integrable_maternSpectralDensity (E := EuclideanSpace ℝ (Fin 2)) hnu ha
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun ω ↦
    ‖∑ j : Fin N, (v j : ℂ) * Complex.exp ((⟪ω, x j⟫_ℝ : ℂ) * Complex.I)‖ ^ 2 * f ω
  have hg_nonneg : ∀ ω, 0 ≤ g ω := fun ω ↦ by
    have hf_pos : 0 < f ω := Real.maternSpectralDensity_pos 2 hnu ha ω
    positivity
  have hg_cont : Continuous g := by
    have hsum_cont : Continuous fun ω : EuclideanSpace ℝ (Fin 2) ↦
        ∑ j : Fin N, (v j : ℂ) * Complex.exp ((⟪ω, x j⟫_ℝ : ℂ) * Complex.I) := by
      refine Finset.univ.induction_on continuous_const fun a s _ ih ↦ ?_
      simp_rw [Finset.sum_insert ‹a ∉ s›]
      exact (continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
          continuous_const))).add ih
    exact (hsum_cont.norm.pow 2).mul (Real.continuous_maternSpectralDensity 2 (3 / 2) ha)
  have hg_int : MeasureTheory.Integrable g := by
    let B : ℝ := (∑ j : Fin N, |v j|) ^ 2
    refine (hf_int.const_mul B).mono' hg_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hg_nonneg ω)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.maternSpectralDensity_pos 2 hnu ha ω).le
    have hnorm_le : ‖∑ j : Fin N, (v j : ℂ) * Complex.exp ((⟪ω, x j⟫_ℝ : ℂ) * Complex.I)‖ ≤
        ∑ j : Fin N, |v j| := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
      exact hnorm_le)
  have hterm_int : ∀ i j : Fin N, MeasureTheory.Integrable fun ω : EuclideanSpace ℝ (Fin 2) ↦
      (v i : ℂ) * (v j : ℂ) *
        (Complex.exp ((⟪ω, x i - x j⟫_ℝ : ℂ) * Complex.I) * (f ω : ℂ)) := by
    intro i j
    refine (hf_int.norm.mono' ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)).const_mul _
    · exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
          continuous_const)).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hf_int.aestronglyMeasurable)
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  have hquad_c : ((star v ⬝ᵥ (soarMatrix N L) *ᵥ v : ℝ) : ℂ) = ((∫ ω, g ω : ℝ) : ℂ) := by
    have hlhs : ((star v ⬝ᵥ (soarMatrix N L) *ᵥ v : ℝ) : ℂ) =
        ∑ i : Fin N, ∑ j : Fin N, (v i : ℂ) * (v j : ℂ) * (soarMatrix N L i j : ℂ) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Complex.ofReal_sum, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlhs]
    calc ∑ i : Fin N, ∑ j : Fin N, (v i : ℂ) * (v j : ℂ) * (soarMatrix N L i j : ℂ)
        = ∑ i : Fin N, ∑ j : Fin N,
            ∫ ω : EuclideanSpace ℝ (Fin 2), (v i : ℂ) * (v j : ℂ) *
              (Complex.exp ((⟪ω, x i - x j⟫_ℝ : ℂ) * Complex.I) * (f ω : ℂ)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [soarMatrix_eq_maternCorrelation N hL i j,
              ← Real.integral_cexp_inner_mul_maternSpectralDensity_euclideanSpace 2 hnu ha
                (x i - x j),
              MeasureTheory.integral_const_mul]
      _ = ∫ ω : EuclideanSpace ℝ (Fin 2), ∑ i : Fin N, ∑ j : Fin N,
            (v i : ℂ) * (v j : ℂ) *
              (Complex.exp ((⟪ω, x i - x j⟫_ℝ : ℂ) * Complex.I) * (f ω : ℂ)) := by
          simp_rw [← MeasureTheory.integral_finsetSum _ fun j _ ↦ hterm_int _ j]
          rw [← MeasureTheory.integral_finsetSum _
            fun i _ ↦ MeasureTheory.integrable_finsetSum _ fun j _ ↦ hterm_int i j]
      _ = ∫ ω : EuclideanSpace ℝ (Fin 2), ((g ω : ℝ) : ℂ) := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
          dsimp only [g]
          set z : ℂ := ∑ i : Fin N, (v i : ℂ) * Complex.exp ((⟪ω, x i⟫_ℝ : ℂ) * Complex.I)
          rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
          have hconj_exp : ∀ j : Fin N,
              starRingEnd ℂ (Complex.exp ((⟪ω, x j⟫_ℝ : ℂ) * Complex.I)) =
                Complex.exp (-(⟪ω, x j⟫_ℝ : ℂ) * Complex.I) := fun j ↦ by
            rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
            congr 1
            ring
          have hmul : z * starRingEnd ℂ z = ∑ i : Fin N, ∑ j : Fin N,
              (v i : ℂ) * (v j : ℂ) * Complex.exp ((⟪ω, x i - x j⟫_ℝ : ℂ) * Complex.I) := by
            dsimp only [z]
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_mul, Complex.conj_ofReal, hconj_exp j, inner_sub_right, Complex.ofReal_sub,
              sub_mul, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg, neg_mul]
            ring
          rw [hmul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ((∫ ω : EuclideanSpace ℝ (Fin 2), g ω : ℝ) : ℂ) := integral_complex_ofReal
  have hquad : star v ⬝ᵥ (soarMatrix N L) *ᵥ v = ∫ ω, g ω :=
    Complex.ofReal_injective hquad_c
  rw [hquad]
  have hint_nonneg : 0 ≤ ∫ ω, g ω := MeasureTheory.integral_nonneg hg_nonneg
  rcases lt_or_eq_of_le hint_nonneg with hpos | hzero
  · exact hpos
  · exfalso
    have hae_zero : g =ᶠ[MeasureTheory.ae MeasureTheory.volume] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg (μ := MeasureTheory.volume)
        hg_nonneg hg_int).mp hzero.symm
    have hall_zero : ∀ ω : EuclideanSpace ℝ (Fin 2), g ω = 0 :=
      fun ω ↦ congrFun
        ((hg_cont.ae_eq_iff_eq (μ := MeasureTheory.volume) continuous_zero).mp hae_zero)
        ω
    have hsum_zero : ∀ ω : EuclideanSpace ℝ (Fin 2),
        ∑ j : Fin N, (v j : ℂ) * Complex.exp ((⟪ω, x j⟫_ℝ : ℂ) * Complex.I) = 0 := by
      intro ω
      have hg0 := hall_zero ω
      dsimp only [g] at hg0
      have hf_pos : 0 < f ω := Real.maternSpectralDensity_pos 2 hnu ha ω
      have hsq0 : ‖∑ j : Fin N, (v j : ℂ) * Complex.exp ((⟪ω, x j⟫_ℝ : ℂ) * Complex.I)‖ ^ 2 = 0 :=
        (mul_eq_zero.mp hg0).resolve_right hf_pos.ne'
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hx_unit : ∀ j : Fin N, ‖x j‖ = 1 := fun j ↦ by
      nlinarith [norm_nonneg (x j), circleGridPoint_norm_sq N j]
    obtain ⟨u, z, hz_inj, hz_def⟩ :=
      exists_unit_roots_vandermonde_injective x (circleGridPoint_injective N) hx_unit
    have hvan_mul : (Matrix.vandermonde z)ᵀ *ᵥ (fun j : Fin N ↦ (v j : ℂ)) = 0 := by
      ext m
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
        Pi.zero_apply]
      have hm := hsum_zero ((m.1 : ℝ) • u)
      rw [← hm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm ((z j) ^ m.1), hz_def j, ← Complex.exp_nat_mul]
      congr 2
      simp only [inner_smul_left, RCLike.conj_to_real, Complex.ofReal_mul, Complex.ofReal_natCast]
      ring
    have hdet_ne : (Matrix.vandermonde z)ᵀ.det ≠ 0 := by
      rw [Matrix.det_transpose, Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
      exact sub_ne_zero.mpr fun h ↦ hij (hz_inj h).symm
    have hv_c : (fun j : Fin N ↦ (v j : ℂ)) = 0 :=
      Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hvan_mul
    apply hv
    ext j
    exact Complex.ofReal_eq_zero.mp (congrFun hv_c j)

/-- For every `N` and `0 < L`, `soarMatrix N L` is a valid correlation matrix (positive definite
with unit diagonal). -/
theorem isCorrelationMatrix_soarMatrix (N : ℕ) {L : ℝ} (hL : 0 < L) :
    IsCorrelationMatrix (soarMatrix N L) :=
  (isCorrelationMatrix_iff _).mpr ⟨soarMatrix_posDef N hL, soarMatrix_diag N L⟩

end SOARMatrix

/-! ### 2. Observation Operators (Definition 4 & Figure 1) -/

section ObservationOperators

/-- Direct observation operator `H ∈ ℝ^{p × N}` selecting `p` distinct state indices specified by
an embedding `sel : Fin p ↪ Fin N`. -/
def directObsOp {p N : ℕ} (sel : Fin p ↪ Fin N) : Matrix (Fin p) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if j = sel i then 1 else 0

theorem directObsOp_def {p N : ℕ} (sel : Fin p ↪ Fin N) :
    directObsOp sel = Matrix.of fun i j ↦ if j = sel i then 1 else 0 := by
  rfl

@[simp]
theorem directObsOp_apply {p N : ℕ} (sel : Fin p ↪ Fin N) (i : Fin p) (j : Fin N) :
    directObsOp sel i j = if j = sel i then 1 else 0 := by
  rfl

/-- Observation operator `H₁ ∈ ℝ^{p × 2p}` observing the first half of the state variables
(`j = i` in 1-based indexing). -/
def obsOpH1 (p : ℕ) : Matrix (Fin p) (Fin (2 * p)) ℝ :=
  directObsOp ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩

theorem obsOpH1_def (p : ℕ) :
    obsOpH1 p = directObsOp ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
  rfl

@[simp]
theorem obsOpH1_apply (p : ℕ) (i : Fin p) (j : Fin (2 * p)) :
    obsOpH1 p i j = if j.1 = i.1 then 1 else 0 := by
  simp only [obsOpH1_def, directObsOp_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (congrArg Fin.val h1) h2
  · exact absurd (Fin.ext h2) h1
  · rfl

/-- Observation operator `H₂ ∈ ℝ^{p × 2p}` directly observing alternating state variables
(`j = 2i` in 1-based indexing, i.e. `j = 2 i + 1` in 0-based indexing). -/
def obsOpH2 (p : ℕ) : Matrix (Fin p) (Fin (2 * p)) ℝ :=
  directObsOp ⟨fun i ↦ ⟨2 * i.1 + 1, by omega⟩,
    fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩

theorem obsOpH2_def (p : ℕ) :
    obsOpH2 p = directObsOp ⟨fun i ↦ ⟨2 * i.1 + 1, by omega⟩,
      fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩ := by
  rfl

@[simp]
theorem obsOpH2_apply (p : ℕ) (i : Fin p) (j : Fin (2 * p)) :
    obsOpH2 p i j = if j.1 = 2 * i.1 + 1 then 1 else 0 := by
  simp only [obsOpH2_def, directObsOp_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (congrArg Fin.val h1) h2
  · exact absurd (Fin.ext h2) h1
  · rfl

/-- Observation operator `H₃ ∈ ℝ^{p × 2p}` smoothing alternating observations equally with weight
`1 / 5` across the 5 cyclic neighbors `{2i - 2, 2i - 1, 2i, 2i + 1, 2i + 2 (mod 2p)}`. -/
noncomputable def obsOpH3 (p : ℕ) : Matrix (Fin p) (Fin (2 * p)) ℝ :=
  Matrix.of fun i j ↦
    if (j.1 + 2 * p - (2 * i.1 + 1)) % (2 * p) ∈ ({0, 1, 2 * p - 1, 2 * p - 2, 2} : Finset ℕ) then
      1 / 5
    else 0

theorem obsOpH3_def (p : ℕ) :
    obsOpH3 p = Matrix.of fun i j ↦
      if (j.1 + 2 * p - (2 * i.1 + 1)) % (2 * p) ∈ ({0, 1, 2 * p - 1, 2 * p - 2, 2} : Finset ℕ) then
        1 / 5
      else 0 := by
  rfl

@[simp]
theorem obsOpH3_apply (p : ℕ) (i : Fin p) (j : Fin (2 * p)) :
    obsOpH3 p i j =
      if (j.1 + 2 * p - (2 * i.1 + 1)) % (2 * p) ∈ ({0, 1, 2 * p - 1, 2 * p - 2, 2} : Finset ℕ) then
        1 / 5
      else 0 := by
  rfl

/-- Concrete clustered direct observation operator `H₄` on `p = 2, N = 4` selecting adjacent
indices `![0, 1]` (non-equispaced on the 4-point circle). -/
def obsOpH4Example : Matrix (Fin 2) (Fin 4) ℝ :=
  directObsOp ⟨![0, 1], by decide⟩

theorem obsOpH4Example_def :
    obsOpH4Example = directObsOp ⟨![0, 1], by decide⟩ := by
  rfl

@[simp]
theorem obsOpH4Example_apply (i : Fin 2) (j : Fin 4) :
    obsOpH4Example i j = if j = ![0, 1] i then 1 else 0 := by
  rfl

end ObservationOperators

/-! ### 3. Direct Observation Gram Identity, Circulant Closure, and Equal-Lengthscale Exactness -/

section AnalyticalProperties

/-- Every direct observation operator `H = directObsOp sel` satisfies `H * Hᵀ = I`. -/
theorem directObsOp_mul_transpose_eq_one {p N : ℕ} (sel : Fin p ↪ Fin N) :
    directObsOp sel * (directObsOp sel)ᵀ = 1 := by
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, directObsOp_apply, Matrix.one_apply]
  by_cases h : i₁ = i₂
  · subst h
    simp [Finset.sum_ite_eq']
  · have hne : sel i₁ ≠ sel i₂ := fun heq ↦ h (sel.injective heq)
    rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hne
    · simp
    · simp
    · simp

/-- Every direct observation operator `H = directObsOp sel` has positive definite Gram matrix
`H * Hᵀ`. -/
theorem directObsOp_mul_transpose_posDef {p N : ℕ} (sel : Fin p ↪ Fin N) :
    (directObsOp sel * (directObsOp sel)ᵀ).PosDef := by
  rw [directObsOp_mul_transpose_eq_one]
  exact Matrix.PosDef.one

/-- The direct observation operator `H₁` satisfies `H₁ * H₁ᵀ = I`. -/
theorem obsOpH1_mul_transpose (p : ℕ) :
    obsOpH1 p * (obsOpH1 p)ᵀ = 1 :=
  directObsOp_mul_transpose_eq_one _

/-- The direct observation operator `H₂` satisfies `H₂ * H₂ᵀ = I`. -/
theorem obsOpH2_mul_transpose (p : ℕ) :
    obsOpH2 p * (obsOpH2 p)ᵀ = 1 :=
  directObsOp_mul_transpose_eq_one _

/-- The clustered direct observation example `obsOpH4Example` satisfies `H₄ * H₄ᵀ = I`. -/
theorem obsOpH4Example_mul_transpose :
    obsOpH4Example * obsOpH4Exampleᵀ = 1 :=
  directObsOp_mul_transpose_eq_one _

/-- Conjugating a matrix `B` by `directObsOp sel` extracts the principal submatrix indexed by
`sel`. -/
theorem directObsOp_mul_mul_transpose {p N : ℕ} (sel : Fin p ↪ Fin N)
    (B : Matrix (Fin N) (Fin N) ℝ) (i j : Fin p) :
    (directObsOp sel * B * (directObsOp sel)ᵀ) i j = B (sel i) (sel j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, directObsOp_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma maxEigenvalue_congr {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n ℝ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h
  rfl

/-- For any direct observation operator `H = directObsOp sel` (`0 < p`, `0 < N`), all eigenvalues
of `H Hᵀ` equal `1`, so the second term in the factorised lower bound never exceeds the first term
(Section 4.1). -/
theorem directObsOp_factorised_lower_first_ge_second {p N : ℕ} [NeZero p] [NeZero N]
    (sel : Fin p ↪ Fin N) {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.PosDef)
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) :
    let hHHT := directObsOp_mul_transpose_posDef sel
    1 + (hHHT.isHermitian.maxEigenvalue * hB.isHermitian.minEigenvalue) /
        hR.isHermitian.maxEigenvalue ≤
      1 + (hHHT.isHermitian.minEigenvalue * hB.isHermitian.minEigenvalue) /
        hR.isHermitian.minEigenvalue := by
  intro hHHT
  have h1 : directObsOp sel * (directObsOp sel)ᵀ = 1 := directObsOp_mul_transpose_eq_one sel
  have hmin1 : hHHT.isHermitian.minEigenvalue = 1 :=
    (hHHT.isHermitian.minEigenvalue_congr h1 isHermitian_one).trans
      Matrix.IsHermitian.minEigenvalue_one
  have hmax1 : hHHT.isHermitian.maxEigenvalue = 1 :=
    (maxEigenvalue_congr h1 hHHT.isHermitian isHermitian_one).trans
      Matrix.IsHermitian.maxEigenvalue_one
  rw [hmin1, hmax1, one_mul]
  exact add_le_add le_rfl
    (div_le_div_of_nonneg_left hB.minEigenvalue_pos.le hR.minEigenvalue_pos
      hR.isHermitian.minEigenvalue_le_maxEigenvalue)

private lemma isRowCirculant_of_shift_invariant {p : ℕ} [NeZero p]
    {M : Matrix (Fin p) (Fin p) ℝ}
    (hshift : ∀ i j : Fin p, M (i + 1) (j + 1) = M i j) :
    M.IsRowCirculant := by
  let toFin (k : ℕ) : Fin p := ⟨k % p, Nat.mod_lt k (NeZero.pos p)⟩
  have htoFin_zero : toFin 0 = 0 := Fin.ext (Nat.zero_mod p)
  have htoFin_succ : ∀ k : ℕ, toFin (k + 1) = toFin k + (1 : Fin p) := by
    intro k
    apply Fin.ext
    simp only [toFin, Fin.val_add, Fin.val_one', Nat.mod_add_mod, Nat.add_mod_mod]
  have hshift_nat : ∀ (k : ℕ) (i j : Fin p),
      M (i + toFin k) (j + toFin k) = M i j := by
    intro k
    induction k with
    | zero => intro i j; simp [htoFin_zero]
    | succ k ih =>
      intro i j
      rw [htoFin_succ, ← add_assoc, ← add_assoc, hshift, ih]
  rw [Matrix.isRowCirculant_iff_apply_eq_zero_sub]
  intro i j
  have hi : (0 : Fin p) + toFin i.1 = i := by
    rw [zero_add]
    exact Fin.ext (Nat.mod_eq_of_lt i.2)
  have hj : (j - i) + toFin i.1 = j := by
    have hto : toFin i.1 = i := Fin.ext (Nat.mod_eq_of_lt i.2)
    rw [hto, sub_add_cancel]
  calc M i j = M ((0 : Fin p) + toFin i.1) ((j - i) + toFin i.1) := by rw [hi, hj]
    _ = M 0 (j - i) := hshift_nat i.1 0 (j - i)

private lemma isRowCirculant_conj_of_shift2 {p : ℕ} [NeZero p] [NeZero (2 * p)]
    (H : Matrix (Fin p) (Fin (2 * p)) ℝ)
    (hH : ∀ (i : Fin p) (j : Fin (2 * p)), H (i + 1) (j + 2) = H i j)
    {B : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ} (hB : B.IsRowCirculant) :
    (H * B * Hᵀ).IsRowCirculant := by
  rcases hB with ⟨b, rfl⟩
  refine isRowCirculant_of_shift_invariant fun i₁ i₂ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine (Fintype.sum_equiv (Equiv.addRight (2 : Fin (2 * p)))
    (fun j₂ : Fin (2 * p) ↦ (∑ j₁ : Fin (2 * p), H i₁ j₁ * Matrix.rowCirculant b j₁ j₂) * H i₂ j₂) _
    fun j₂ ↦ ?_).symm
  simp only [Equiv.coe_addRight, hH]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight (2 : Fin (2 * p)))
    (fun j₁ : Fin (2 * p) ↦ H i₁ j₁ * Matrix.rowCirculant b j₁ j₂) _
    fun j₁ ↦ ?_
  simp only [Equiv.coe_addRight, hH]
  congr 1
  simp only [Matrix.rowCirculant_apply]
  congr 1
  abel

/-- Alternating direct observation operator `H₂` preserves row-circulant structure:
if `B` is row-circulant, then `H₂ B H₂ᵀ` is row-circulant (Section 5). -/
theorem obsOpH2_mul_circulant_mul_transpose {p : ℕ}
    {B : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ} (hB : B.IsRowCirculant) :
    (obsOpH2 p * B * (obsOpH2 p)ᵀ).IsRowCirculant := by
  rcases Nat.lt_or_ge p 2 with hp | hp
  · interval_cases p
    · exact ⟨Fin.elim0, ext fun i ↦ Fin.elim0 i⟩
    · refine ⟨(obsOpH2 1 * B * (obsOpH2 1)ᵀ) 0, ?_⟩
      ext i j
      fin_cases i
      fin_cases j
      simp [Matrix.rowCirculant_apply]
  · have : NeZero p := ⟨by omega⟩
    have : NeZero (2 * p) := ⟨by omega⟩
    refine isRowCirculant_conj_of_shift2 (obsOpH2 p) (fun i j ↦ ?_) hB
    simp only [obsOpH2_apply, Fin.val_add]
    have hi : i.1 < p := i.2
    have hj : j.1 < 2 * p := j.2
    have h1 : (1 : Fin p).1 = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < p)]
    have h2 : (2 : Fin (2 * p)).1 = 2 := by simp [Nat.mod_eq_of_lt (by omega : 2 < 2 * p)]
    simp only [h1, h2]
    have hcond : ((j.1 + 2) % (2 * p) = 2 * ((i.1 + 1) % p) + 1) ↔
        (j.1 = 2 * i.1 + 1) := by
      by_cases hi1 : i.1 + 1 < p <;> by_cases hj2 : j.1 + 2 < 2 * p
      · rw [Nat.mod_eq_of_lt hj2, Nat.mod_eq_of_lt hi1]; omega
      · rw [Nat.mod_eq_sub_mod (by omega : 2 * p ≤ j.1 + 2),
          Nat.mod_eq_of_lt (by omega : j.1 + 2 - 2 * p < 2 * p),
          Nat.mod_eq_of_lt hi1]; omega
      · rw [Nat.mod_eq_of_lt hj2, show i.1 + 1 = p by omega, Nat.mod_self]; omega
      · rw [Nat.mod_eq_sub_mod (by omega : 2 * p ≤ j.1 + 2),
          Nat.mod_eq_of_lt (by omega : j.1 + 2 - 2 * p < 2 * p),
          show i.1 + 1 = p by omega, Nat.mod_self]; omega
    split_ifs with h1' h2' h2'
    · rfl
    · exact absurd (hcond.mp h1') h2'
    · exact absurd (hcond.mpr h2') h1'
    · rfl

/-- Smoothed alternating observation operator `H₃` preserves row-circulant structure for `2 ≤ p`:
if `B` is row-circulant, then `H₃ B H₃ᵀ` is row-circulant (Section 5). -/
theorem obsOpH3_mul_circulant_mul_transpose {p : ℕ} (hp : 2 ≤ p)
    {B : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ} (hB : B.IsRowCirculant) :
    (obsOpH3 p * B * (obsOpH3 p)ᵀ).IsRowCirculant := by
  have : NeZero p := ⟨by omega⟩
  have : NeZero (2 * p) := ⟨by omega⟩
  refine isRowCirculant_conj_of_shift2 (obsOpH3 p) (fun i j ↦ ?_) hB
  simp only [obsOpH3_apply, Fin.val_add]
  have hi : i.1 < p := i.2
  have hj : j.1 < 2 * p := j.2
  have h1 : (1 : Fin p).1 = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < p)]
  have h2 : (2 : Fin (2 * p)).1 = 2 := by simp [Nat.mod_eq_of_lt (by omega : 2 < 2 * p)]
  simp only [h1, h2]
  have hmod_eq :
      ((j.1 + 2) % (2 * p) + 2 * p - (2 * ((i.1 + 1) % p) + 1)) % (2 * p) =
        (j.1 + 2 * p - (2 * i.1 + 1)) % (2 * p) := by
    by_cases hi1 : i.1 + 1 < p <;> by_cases hj2 : j.1 + 2 < 2 * p
    · rw [Nat.mod_eq_of_lt hj2, Nat.mod_eq_of_lt hi1]
      congr 1
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : 2 * p ≤ j.1 + 2),
        Nat.mod_eq_of_lt (by omega : j.1 + 2 - 2 * p < 2 * p),
        Nat.mod_eq_of_lt hi1]
      have hrewrite : j.1 + 2 - 2 * p + 2 * p - (2 * (i.1 + 1) + 1) =
          j.1 + 2 * p - (2 * i.1 + 1) - 2 * p := by omega
      rw [hrewrite, Nat.mod_eq_sub_mod (by omega : 2 * p ≤ j.1 + 2 * p - (2 * i.1 + 1))]
    · rw [Nat.mod_eq_of_lt hj2, show i.1 + 1 = p by omega, Nat.mod_self]
      have hrewrite : j.1 + 2 + 2 * p - (2 * 0 + 1) = j.1 + 2 * p - (2 * i.1 + 1) + 2 * p := by
        omega
      rw [hrewrite, Nat.add_mod_right]
    · rw [Nat.mod_eq_sub_mod (by omega : 2 * p ≤ j.1 + 2),
        Nat.mod_eq_of_lt (by omega : j.1 + 2 - 2 * p < 2 * p),
        show i.1 + 1 = p by omega, Nat.mod_self]
      congr 1
      omega
  simp only [hmod_eq]

/-- Chordal distance on the `2p`-point grid between alternating indices `2i + 1` and `2j + 1`
coincides with the chordal distance on the `p`-point grid between `i` and `j`. -/
theorem soarChordalDist_double_index (p : ℕ) (i j : Fin p) :
    soarChordalDist (2 * p) ⟨2 * i.1 + 1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩ =
      soarChordalDist p i j := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr i.pos
  simp only [soarChordalDist_apply]
  have harg :
      Real.pi * (((2 * j.1 + 1 : ℕ) : ℝ) - ((2 * i.1 + 1 : ℕ) : ℝ)) / ((2 * p : ℕ) : ℝ) =
        Real.pi * ((j.1 : ℝ) - (i.1 : ℝ)) / (p : ℝ) := by
    push_cast
    field_simp [hp_pos.ne']
    ring
  rw [harg]

/-- Under alternating direct observations `H₂`, sampling a `2p × 2p` SOAR correlation matrix
yields the `p × p` SOAR correlation matrix with the same lengthscale `L`:
`H₂ D_{2p}(L) H₂ᵀ = D_p(L)` (Section 5). -/
theorem obsOpH2_mul_soarMatrix_mul_transpose_eq (p : ℕ) (L : ℝ) :
    obsOpH2 p * soarMatrix (2 * p) L * (obsOpH2 p)ᵀ = soarMatrix p L := by
  ext i j
  rw [obsOpH2_def, directObsOp_mul_mul_transpose]
  exact congrArg (fun k ↦ (1 + k / L) * Real.exp (-k / L)) (soarChordalDist_double_index p i j)

private lemma isHermitian_one_add {n : Type*} [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    (1 + M).IsHermitian :=
  isHermitian_one.add hM

private lemma dotProduct_eigenvectorBasis_self {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (k : n) :
    (hA.eigenvectorBasis k).ofLp ⬝ᵥ (hA.eigenvectorBasis k).ofLp = 1 := by
  have hnorm : ‖hA.eigenvectorBasis k‖ ^ 2 = 1 := by
    rw [hA.eigenvectorBasis.norm_eq_one k, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hnorm
  simp only [dotProduct, ← sq]
  simpa only [Real.norm_eq_abs, sq_abs] using hnorm

private lemma maxEigenvalue_one_add {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    (isHermitian_one_add hM).maxEigenvalue = 1 + hM.maxEigenvalue := by
  let h1M := isHermitian_one_add hM
  have hquad : ∀ x : n → ℝ, x ⬝ᵥ (1 + M) *ᵥ x = x ⬝ᵥ x + x ⬝ᵥ M *ᵥ x := fun x ↦ by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
  refine le_antisymm ?_ ?_
  · obtain ⟨k, hk⟩ := h1M.isGreatest_range_eigenvalues_maxEigenvalue.1
    let v : n → ℝ := (h1M.eigenvectorBasis k).ofLp
    have hv_dot : v ⬝ᵥ v = 1 := dotProduct_eigenvectorBasis_self h1M k
    have hv_eig : (1 + M) *ᵥ v = h1M.maxEigenvalue • v := by
      simpa only [v, hk, RCLike.real_smul_eq_coe_smul, id_eq] using h1M.mulVec_eigenvectorBasis k
    have hinner : v ⬝ᵥ (1 + M) *ᵥ v = h1M.maxEigenvalue := by
      rw [hv_eig, dotProduct_smul, hv_dot, smul_eq_mul, mul_one]
    have hle := hM.dotProduct_le_maxEigenvalue_mul v
    rw [hv_dot, mul_one] at hle
    have hq := hquad v
    rw [hinner, hv_dot] at hq
    linarith
  · obtain ⟨k, hk⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
    let v : n → ℝ := (hM.eigenvectorBasis k).ofLp
    have hv_dot : v ⬝ᵥ v = 1 := dotProduct_eigenvectorBasis_self hM k
    have hv_eig : M *ᵥ v = hM.maxEigenvalue • v := by
      simpa only [v, hk, RCLike.real_smul_eq_coe_smul, id_eq] using hM.mulVec_eigenvectorBasis k
    have hinner : v ⬝ᵥ M *ᵥ v = hM.maxEigenvalue := by
      rw [hv_eig, dotProduct_smul, hv_dot, smul_eq_mul, mul_one]
    have hle := h1M.dotProduct_le_maxEigenvalue_mul v
    rw [hv_dot, mul_one] at hle
    have hq := hquad v
    rw [hinner, hv_dot] at hq
    linarith

private lemma minEigenvalue_one_add {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    (isHermitian_one_add hM).minEigenvalue = 1 + hM.minEigenvalue := by
  let h1M := isHermitian_one_add hM
  have hquad : ∀ x : n → ℝ, x ⬝ᵥ (1 + M) *ᵥ x = x ⬝ᵥ x + x ⬝ᵥ M *ᵥ x := fun x ↦ by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
  refine le_antisymm ?_ ?_
  · obtain ⟨k, hk⟩ := hM.isLeast_range_eigenvalues_minEigenvalue.1
    let v : n → ℝ := (hM.eigenvectorBasis k).ofLp
    have hv_dot : v ⬝ᵥ v = 1 := dotProduct_eigenvectorBasis_self hM k
    have hv_eig : M *ᵥ v = hM.minEigenvalue • v := by
      simpa only [v, hk, RCLike.real_smul_eq_coe_smul, id_eq] using hM.mulVec_eigenvectorBasis k
    have hinner : v ⬝ᵥ M *ᵥ v = hM.minEigenvalue := by
      rw [hv_eig, dotProduct_smul, hv_dot, smul_eq_mul, mul_one]
    have hle := h1M.minEigenvalue_mul_dotProduct_le v
    rw [hv_dot, mul_one] at hle
    have hq := hquad v
    rw [hinner, hv_dot] at hq
    linarith
  · obtain ⟨k, hk⟩ := h1M.isLeast_range_eigenvalues_minEigenvalue.1
    let v : n → ℝ := (h1M.eigenvectorBasis k).ofLp
    have hv_dot : v ⬝ᵥ v = 1 := dotProduct_eigenvectorBasis_self h1M k
    have hv_eig : (1 + M) *ᵥ v = h1M.minEigenvalue • v := by
      simpa only [v, hk, RCLike.real_smul_eq_coe_smul, id_eq] using h1M.mulVec_eigenvectorBasis k
    have hinner : v ⬝ᵥ (1 + M) *ᵥ v = h1M.minEigenvalue := by
      rw [hv_eig, dotProduct_smul, hv_dot, smul_eq_mul, mul_one]
    have hle := hM.minEigenvalue_mul_dotProduct_le v
    rw [hv_dot, mul_one] at hle
    have hq := hquad v
    rw [hinner, hv_dot] at hq
    linarith

/-- **Equal-lengthscale exactness (`L_R = L_B = L`, Section 5)**: for `0 < p` and `0 < L`, when
`B = soarMatrix (2 * p) L`, `R = soarMatrix p L`, and `H = obsOpH2 p`, we have `H B Hᵀ = R` and
the preconditioned Hessian `Ŝ = I + B¹/² Hᵀ R⁻¹ H B¹/²` has exact condition number `κ(Ŝ) = 2`. -/
theorem condNumber_precondHessian_soar_equal_lengthscale {p : ℕ} (hp : 0 < p) {L : ℝ} (hL : 0 < L) :
    condNumber (precondHessian (soarMatrix (2 * p) L) (soarMatrix p L) (obsOpH2 p)) = 2 := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have : Nonempty (Fin (2 * p)) := ⟨⟨0, by omega⟩⟩
  let B : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ := soarMatrix (2 * p) L
  let R : Matrix (Fin p) (Fin p) ℝ := soarMatrix p L
  let H : Matrix (Fin p) (Fin (2 * p)) ℝ := obsOpH2 p
  have hB : B.PosDef := soarMatrix_posDef (2 * p) hL
  have hR : R.PosDef := soarMatrix_posDef p hL
  let X : Matrix (Fin p) (Fin (2 * p)) ℝ := CFC.sqrt R⁻¹ * H * CFC.sqrt B
  have hRinv_pd : R⁻¹.PosDef := Matrix.PosDef.inv hR
  have hsqrtB_herm : (CFC.sqrt B).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg B)).isHermitian
  have hsqrtRinv_herm : (CFC.sqrt R⁻¹).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg R⁻¹)).isHermitian
  have hsqrtB_sym : (CFC.sqrt B)ᵀ = CFC.sqrt B := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hsqrtB_herm.eq
  have hsqrtRinv_sym : (CFC.sqrt R⁻¹)ᵀ = CFC.sqrt R⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hsqrtRinv_herm.eq
  have hX_gram_left : X * Xᴴ = 1 := by
    have hXH : Xᴴ = CFC.sqrt B * Hᵀ * CFC.sqrt R⁻¹ := by
      simp only [X, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        hsqrtB_sym, hsqrtRinv_sym, Matrix.mul_assoc]
    have hHBHT : H * (CFC.sqrt B * CFC.sqrt B) * Hᵀ = R := by
      rw [CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
      exact obsOpH2_mul_soarMatrix_mul_transpose_eq p L
    have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
    have hleft_inv : CFC.sqrt R⁻¹ * (CFC.sqrt R⁻¹ * R) = 1 := by
      rw [← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self R⁻¹ hRinv_pd.posSemidef.nonneg,
        Matrix.nonsing_inv_mul R hRdet]
    have hsqrtRinv_unit : IsUnit (CFC.sqrt R⁻¹) :=
      ⟨⟨CFC.sqrt R⁻¹, CFC.sqrt R⁻¹ * R, hleft_inv, mul_eq_one_comm.mp hleft_inv⟩, rfl⟩
    let P : Matrix (Fin p) (Fin p) ℝ := CFC.sqrt R⁻¹ * R * CFC.sqrt R⁻¹
    have hPP : P * P = P := by
      calc P * P
          = (CFC.sqrt R⁻¹ * R * CFC.sqrt R⁻¹) * (CFC.sqrt R⁻¹ * R * CFC.sqrt R⁻¹) := rfl
        _ = CFC.sqrt R⁻¹ * (R * (CFC.sqrt R⁻¹ * CFC.sqrt R⁻¹)) * R * CFC.sqrt R⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = CFC.sqrt R⁻¹ * (R * R⁻¹) * R * CFC.sqrt R⁻¹ := by
              rw [CFC.sqrt_mul_sqrt_self R⁻¹ hRinv_pd.posSemidef.nonneg]
        _ = P := by
              rw [Matrix.mul_nonsing_inv R hRdet, Matrix.mul_one]
    have hP_unit : IsUnit P := (hsqrtRinv_unit.mul hR.isUnit).mul hsqrtRinv_unit
    have hP1 : P = 1 :=
      (IsUnit.mul_right_inj hP_unit).mp (by simpa only [Matrix.mul_one] using hPP)
    calc X * Xᴴ
        = CFC.sqrt R⁻¹ * (H * (CFC.sqrt B * CFC.sqrt B) * Hᵀ) * CFC.sqrt R⁻¹ := by
            rw [hXH]
            simp only [X, Matrix.mul_assoc]
      _ = P := by rw [hHBHT]
      _ = 1 := hP1
  have hX_gram_right : Xᴴ * X = CFC.sqrt B * Hᵀ * R⁻¹ * H * CFC.sqrt B := by
    have hXH : Xᴴ = CFC.sqrt B * Hᵀ * CFC.sqrt R⁻¹ := by
      simp only [X, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        hsqrtB_sym, hsqrtRinv_sym, Matrix.mul_assoc]
    calc Xᴴ * X
        = CFC.sqrt B * Hᵀ * (CFC.sqrt R⁻¹ * CFC.sqrt R⁻¹) * H * CFC.sqrt B := by
            rw [hXH]
            simp only [X, Matrix.mul_assoc]
      _ = CFC.sqrt B * Hᵀ * R⁻¹ * H * CFC.sqrt B := by
            rw [CFC.sqrt_mul_sqrt_self R⁻¹ hRinv_pd.posSemidef.nonneg]
  let M : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ := Xᴴ * X
  let hM : M.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self X
  have hM_max : hM.maxEigenvalue = 1 := by
    have hmax_eq : (Matrix.isHermitian_mul_conjTranspose_self X).maxEigenvalue = hM.maxEigenvalue :=
      Matrix.maxEigenvalue_mul_conjTranspose_self_eq X
    have h1 : (Matrix.isHermitian_mul_conjTranspose_self X).maxEigenvalue = 1 :=
      (maxEigenvalue_congr hX_gram_left (Matrix.isHermitian_mul_conjTranspose_self X)
        isHermitian_one).trans Matrix.IsHermitian.maxEigenvalue_one
    linarith
  have hM_min : hM.minEigenvalue = 0 := by
    rw [hM.minEigenvalue_eq_eigenvalues₀_last]
    simp only [Fintype.card_fin]
    exact Matrix.eigenvalues₀_conjTranspose_mul_self_eq_zero_of_le X
      ⟨2 * p - 1, by simp only [Fintype.card_fin]; omega⟩
      (by simp only [Fintype.card_fin]; omega)
  have hS_eq : precondHessian B R H = 1 + M := by
    rw [precondHessian_def]
    dsimp only [M]
    rw [hX_gram_right]
  have hS_pd : (precondHessian B R H).PosDef := precondHessian_posDef hB hR H
  have hS_max : hS_pd.isHermitian.maxEigenvalue = 2 := by
    rw [maxEigenvalue_congr hS_eq hS_pd.isHermitian (isHermitian_one_add hM),
      maxEigenvalue_one_add hM, hM_max]
    norm_num
  have hS_min : hS_pd.isHermitian.minEigenvalue = 1 := by
    rw [hS_pd.isHermitian.minEigenvalue_congr hS_eq (isHermitian_one_add hM),
      minEigenvalue_one_add hM, hM_min]
    norm_num
  rw [condNumber_precondHessian_eq_ratio hB hR H, hS_max, hS_min, div_one]

/-- **Global lower bound for direct observations (Section 5 & Conclusions)**: for any `0 < p < N`,
any positive-definite correlation matrices `B ∈ ℝ^{N × N}` and `R ∈ ℝ^{p × p}`, and any direct
observation operator `H = directObsOp sel`, the preconditioned Hessian satisfies `2 ≤ κ(Ŝ)`.
Hence the value `κ(Ŝ) = 2` achieved at equal lengthscales `L_R = L_B` for `H₂`
(`condNumber_precondHessian_soar_equal_lengthscale`) is globally minimal. -/
theorem two_le_condNumber_precondHessian_of_directObsOp {p N : ℕ} [NeZero p] [NeZero N]
    (hKey : p < N) {B : Matrix (Fin N) (Fin N) ℝ} (hB : IsCorrelationMatrix B)
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : IsCorrelationMatrix R) (sel : Fin p ↪ Fin N) :
    2 ≤ condNumber (precondHessian B R (directObsOp sel)) := by
  let H : Matrix (Fin p) (Fin N) ℝ := directObsOp sel
  obtain ⟨hB_pd, hB_diag⟩ := (isCorrelationMatrix_iff B).mp hB
  obtain ⟨hR_pd, hR_diag⟩ := (isCorrelationMatrix_iff R).mp hR
  let X : Matrix (Fin p) (Fin N) ℝ := (CFC.sqrt R)⁻¹ * H * CFC.sqrt B
  have hsqrtB_sym : (CFC.sqrt B)ᵀ = CFC.sqrt B := hB_pd.posDef_cfc_sqrt.isHermitian.isSymm.eq
  have hsqrtR_sym : (CFC.sqrt R)ᵀ = CFC.sqrt R := hR_pd.posDef_cfc_sqrt.isHermitian.isSymm.eq
  have hsqrtRinv_sym : (CFC.sqrt R)⁻¹ᵀ = (CFC.sqrt R)⁻¹ := hR_pd.inv_cfc_sqrt_transpose
  have hBsq : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB_pd.posSemidef.nonneg
  have hRsq : CFC.sqrt R * CFC.sqrt R = R := CFC.sqrt_mul_sqrt_self R hR_pd.posSemidef.nonneg
  have hRinv : (CFC.sqrt R)⁻¹ * (CFC.sqrt R)⁻¹ = R⁻¹ := by
    calc (CFC.sqrt R)⁻¹ * (CFC.sqrt R)⁻¹
        = (CFC.sqrt R)⁻¹ * (CFC.sqrt R)⁻¹ᵀ := by rw [hsqrtRinv_sym]
      _ = R⁻¹ := hR_pd.inv_cfc_sqrt_mul_transpose
  have hXH : Xᴴ = CFC.sqrt B * Hᵀ * (CFC.sqrt R)⁻¹ := by
    simp only [X, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      hsqrtB_sym, hsqrtRinv_sym, Matrix.mul_assoc]
  have hXXH : X * Xᴴ = (CFC.sqrt R)⁻¹ * (H * B * Hᵀ) * (CFC.sqrt R)⁻¹ := by
    calc X * Xᴴ
        = (CFC.sqrt R)⁻¹ * (H * (CFC.sqrt B * CFC.sqrt B) * Hᵀ) * (CFC.sqrt R)⁻¹ := by
            rw [hXH]; simp only [X, Matrix.mul_assoc]
      _ = (CFC.sqrt R)⁻¹ * (H * B * Hᵀ) * (CFC.sqrt R)⁻¹ := by rw [hBsq]
  have hXHX : Xᴴ * X = CFC.sqrt B * Hᵀ * R⁻¹ * H * CFC.sqrt B := by
    calc Xᴴ * X
        = CFC.sqrt B * Hᵀ * ((CFC.sqrt R)⁻¹ * (CFC.sqrt R)⁻¹) * H * CFC.sqrt B := by
            rw [hXH]; simp only [X, Matrix.mul_assoc]
      _ = CFC.sqrt B * Hᵀ * R⁻¹ * H * CFC.sqrt B := by rw [hRinv]
  let M : Matrix (Fin N) (Fin N) ℝ := Xᴴ * X
  let hM : M.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self X
  let e₀ : Fin p → ℝ := Pi.single 0 1
  let v : Fin p → ℝ := CFC.sqrt R *ᵥ e₀
  have hv_dot : v ⬝ᵥ v = 1 := by
    calc v ⬝ᵥ v
        = ((CFC.sqrt R)ᵀ *ᵥ e₀) ⬝ᵥ (CFC.sqrt R *ᵥ e₀) := by rw [hsqrtR_sym]
      _ = (e₀ ᵥ* CFC.sqrt R) ⬝ᵥ (CFC.sqrt R *ᵥ e₀) := by rw [Matrix.mulVec_transpose]
      _ = e₀ ⬝ᵥ (CFC.sqrt R *ᵥ (CFC.sqrt R *ᵥ e₀)) := by rw [← Matrix.dotProduct_mulVec]
      _ = e₀ ⬝ᵥ (R *ᵥ e₀) := by rw [Matrix.mulVec_mulVec, hRsq]
      _ = R 0 0 := by
          simp only [e₀, dotProduct, mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      _ = 1 := hR_diag 0
  have hv_quad : v ⬝ᵥ ((X * Xᴴ) *ᵥ v) = 1 := by
    have hmulv : (X * Xᴴ) *ᵥ v = ((CFC.sqrt R)⁻¹ * (H * B * Hᵀ)) *ᵥ e₀ := by
      rw [hXXH]
      dsimp only [v]
      rw [mulVec_mulVec, Matrix.mul_assoc ((CFC.sqrt R)⁻¹ * (H * B * Hᵀ)),
        hR_pd.inv_cfc_sqrt_mul_cfc_sqrt, Matrix.mul_one]
    calc v ⬝ᵥ ((X * Xᴴ) *ᵥ v)
        = ((CFC.sqrt R)ᵀ *ᵥ e₀) ⬝ᵥ (((CFC.sqrt R)⁻¹ * (H * B * Hᵀ)) *ᵥ e₀) := by
            rw [hmulv, hsqrtR_sym]
      _ = (e₀ ᵥ* CFC.sqrt R) ⬝ᵥ (((CFC.sqrt R)⁻¹ * (H * B * Hᵀ)) *ᵥ e₀) := by
            rw [Matrix.mulVec_transpose]
      _ = e₀ ⬝ᵥ (CFC.sqrt R *ᵥ (((CFC.sqrt R)⁻¹ * (H * B * Hᵀ)) *ᵥ e₀)) := by
            rw [← Matrix.dotProduct_mulVec]
      _ = e₀ ⬝ᵥ ((CFC.sqrt R * ((CFC.sqrt R)⁻¹ * (H * B * Hᵀ))) *ᵥ e₀) := by
            rw [Matrix.mulVec_mulVec]
      _ = e₀ ⬝ᵥ ((H * B * Hᵀ) *ᵥ e₀) := by
            rw [← Matrix.mul_assoc (CFC.sqrt R), hR_pd.cfc_sqrt_mul_inv_cfc_sqrt, Matrix.one_mul]
      _ = (H * B * Hᵀ) 0 0 := by
            simp only [e₀, dotProduct, mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
              mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      _ = B (sel 0) (sel 0) := directObsOp_mul_mul_transpose sel B 0 0
      _ = 1 := hB_diag (sel 0)
  have hXXH_max_ge : 1 ≤ (Matrix.isHermitian_mul_conjTranspose_self X).maxEigenvalue := by
    have hle := (Matrix.isHermitian_mul_conjTranspose_self X).dotProduct_le_maxEigenvalue_mul v
    rw [hv_dot, mul_one, hv_quad] at hle
    exact hle
  have hM_max_ge : 1 ≤ hM.maxEigenvalue := by
    rwa [← Matrix.maxEigenvalue_mul_conjTranspose_self_eq X]
  have hM_min : hM.minEigenvalue = 0 := by
    rw [hM.minEigenvalue_eq_eigenvalues₀_last]
    simp only [Fintype.card_fin]
    exact Matrix.eigenvalues₀_conjTranspose_mul_self_eq_zero_of_le X
      ⟨N - 1, by simp only [Fintype.card_fin]; exact Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩
      (by simp only [Fintype.card_fin]; omega)
  have hS_eq : precondHessian B R H = 1 + M := by
    rw [precondHessian_def]
    dsimp only [M]
    rw [hXHX]
  have hS_pd : (precondHessian B R H).PosDef := precondHessian_posDef hB_pd hR_pd H
  have hS_max : 2 ≤ hS_pd.isHermitian.maxEigenvalue := by
    rw [maxEigenvalue_congr hS_eq hS_pd.isHermitian (isHermitian_one_add hM),
      maxEigenvalue_one_add hM]
    linarith
  have hS_min : hS_pd.isHermitian.minEigenvalue = 1 := by
    rw [hS_pd.isHermitian.minEigenvalue_congr hS_eq (isHermitian_one_add hM),
      minEigenvalue_one_add hM, hM_min, add_zero]
  rw [condNumber_precondHessian_eq_ratio hB_pd hR_pd H, hS_min, div_one]
  exact hS_max

/-- **SOAR specialization of global optimality (`2 ≤ κ(Ŝ)`)**: for any `0 < p < N`, any SOAR
correlation lengthscales `0 < L_B` and `0 < L_R`, and any direct observation operator
`H = directObsOp sel`, `2 ≤ condNumber (precondHessian (soarMatrix N L_B) (soarMatrix p L_R) H)`.
-/
theorem two_le_condNumber_precondHessian_soar_directObsOp {p N : ℕ} (hp : 0 < p) (hKey : p < N)
    {L_B L_R : ℝ} (hLB : 0 < L_B) (hLR : 0 < L_R) (sel : Fin p ↪ Fin N) :
    2 ≤ condNumber (precondHessian (soarMatrix N L_B) (soarMatrix p L_R) (directObsOp sel)) := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  have : NeZero N := ⟨by omega⟩
  exact two_le_condNumber_precondHessian_of_directObsOp hKey
    (isCorrelationMatrix_soarMatrix N hLB) (isCorrelationMatrix_soarMatrix p hLR) sel

end AnalyticalProperties

/-! ### 4. Conjugate Gradient Convergence & Non-Vacuity Witness (Sections 4.2 & 5) -/

section ConjugateGradientAndWitness

/-- **Conjugate Gradient energy-norm convergence bound** for the preconditioned Hessian `Ŝ`
(Section 4.2): after `k` iterations,
`‖x_k - x_*‖_{Ŝ} ≤ 2 ((√κ(Ŝ) - 1) / (√κ(Ŝ) + 1))^k ‖x_0 - x_*‖_{Ŝ}`. -/
theorem cgIterate_precondHessian_energyNorm_bound {ιN ιp : Type*}
    [Fintype ιN] [DecidableEq ιN] [Nonempty ιN] [Fintype ιp] [DecidableEq ιp]
    {B : Matrix ιN ιN ℝ} (hB : B.PosDef) {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef)
    (Hhat : Matrix ιp ιN ℝ) (b x₀ : EuclideanSpace ℝ ιN) (k : ℕ) :
    let S := precondHessian B Rhat Hhat
    let x_star := S⁻¹.toEuclideanLin b
    let κ := condNumber S
    S.energyNorm (S.cgIterate b x₀ k - x_star) ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k * S.energyNorm (x₀ - x_star) := by
  intro S x_star κ
  have hκ : κ = S.l2CondNumber := by
    dsimp only [κ]
    rw [condNumber_def, Matrix.l2CondNumber_def]
  rw [hκ]
  exact Matrix.energyNorm_cgIterate_sub_le_l2CondNumber (precondHessian_posDef hB hR Hhat) b x₀ k

/-- **Finite termination of Conjugate Gradients on clustered spectra** (Section 4.2 & Section 5):
CG reaches the exact solution `Ŝ⁻¹ b` in at most `dim K(Ŝ, b - Ŝ x₀)` iterations, which is at most
the number of distinct eigenvalues of `Ŝ`. -/
theorem cgIterate_precondHessian_finrank_termination {ιN ιp : Type*}
    [Fintype ιN] [DecidableEq ιN] [Fintype ιp] [DecidableEq ιp]
    {B : Matrix ιN ιN ℝ} (hB : B.PosDef) {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef)
    (Hhat : Matrix ιp ιN ℝ) (b x₀ : EuclideanSpace ℝ ιN) {k : ℕ}
    (hk : Module.finrank ℝ
      (Module.End.krylovSubmodule (precondHessian B Rhat Hhat).toEuclideanLin
        (b - (precondHessian B Rhat Hhat).toEuclideanLin x₀)) ≤ k) :
    (precondHessian B Rhat Hhat).cgIterate b x₀ k =
      (precondHessian B Rhat Hhat)⁻¹.toEuclideanLin b :=
  Matrix.cgIterate_eq_of_finrank_le (precondHessian_posDef hB hR Hhat) b x₀ hk

/-- **Equal-lengthscale SOAR Conjugate Gradient convergence rate** (Section 5): when
`B = soarMatrix (2 * p) L`, `R = soarMatrix p L`, and `H = obsOpH2 p` (`0 < p`, `0 < L`), the
CG energy-norm error decays at the uniform rate `((√2 - 1) / (√2 + 1))^k`. -/
theorem cgIterate_soar_equal_lengthscale_energyNorm_bound {p : ℕ} (hp : 0 < p) {L : ℝ} (hL : 0 < L)
    (b x₀ : EuclideanSpace ℝ (Fin (2 * p))) (k : ℕ) :
    let S := precondHessian (soarMatrix (2 * p) L) (soarMatrix p L) (obsOpH2 p)
    let x_star := S⁻¹.toEuclideanLin b
    S.energyNorm (S.cgIterate b x₀ k - x_star) ≤
      2 * ((Real.sqrt 2 - 1) / (Real.sqrt 2 + 1)) ^ k * S.energyNorm (x₀ - x_star) := by
  have : Nonempty (Fin (2 * p)) := ⟨⟨0, by omega⟩⟩
  have hbound := cgIterate_precondHessian_energyNorm_bound
    (soarMatrix_posDef (2 * p) hL) (soarMatrix_posDef p hL) (obsOpH2 p) b x₀ k
  dsimp only at hbound ⊢
  rwa [condNumber_precondHessian_soar_equal_lengthscale hp hL] at hbound

/-- **Concrete 3D-Var SOAR non-vacuity witness**: for `p = 2 < N = 4`, `B = soarMatrix 4 1`,
`R = soarMatrix 2 1`, and `H = obsOpH2 2`, both `B` and `R` are strictly positive definite
correlation matrices and `condNumber (precondHessian B R H) = 2`. -/
theorem exists_threeDVar_soar_nonvacuous_witness :
    let B : Matrix (Fin 4) (Fin 4) ℝ := soarMatrix 4 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := soarMatrix 2 1
    let H : Matrix (Fin 2) (Fin 4) ℝ := obsOpH2 2
    (2 : ℕ) < 4 ∧
      B.PosDef ∧
      R.PosDef ∧
      IsCorrelationMatrix B ∧
      IsCorrelationMatrix R ∧
      condNumber (precondHessian B R H) = 2 := by
  refine ⟨by norm_num, soarMatrix_posDef 4 zero_lt_one, soarMatrix_posDef 2 zero_lt_one,
    isCorrelationMatrix_soarMatrix 4 zero_lt_one, isCorrelationMatrix_soarMatrix 2 zero_lt_one,
    condNumber_precondHessian_soar_equal_lengthscale (p := 2) (by norm_num) zero_lt_one⟩

end ConjugateGradientAndWitness

end Papers.arxiv_2010_08416
