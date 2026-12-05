module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuxin Lin, Ning Hong, Baochang Shi, and Zhenhua Chai, "A multiple-relaxation-time lattice
Boltzmann model based four-level finite-difference scheme for one-dimensional diffusion equation",
arXiv:2012.10678 (v1), https://arxiv.org/abs/2012.10678v1, DOI: 10.1103/PhysRevE.104.015312.
Original paper copyright (c) 2020 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# D1Q3 Multiple-Relaxation-Time Lattice Boltzmann Model and Four-Level Finite-Difference Scheme

Formalization of Section 2 (together with the `s₀`-independence property noted in Section 3
Remark I) of Yuxin Lin, Ning Hong, Baochang Shi, and Zhenhua Chai, *A multiple-relaxation-time
lattice Boltzmann model based four-level finite-difference scheme for one-dimensional diffusion
equation* (`arXiv:2012.10678v1`, `manuscript.tex`):

1. **D1Q3 lattice structure**: discrete velocities `d1q3Velocity`, integer streaming shifts
   `d1q3Shift`, moment transformation matrix `d1q3TransformMatrix` (`M`) and its explicit inverse
   `d1q3TransformMatrixInv` (`M⁻¹`) with `det M = 6 * c ^ 3`, diagonal relaxation matrix
   `d1q3RelaxationMatrix`, free-parameter weights `d1q3Weight`, equilibrium distribution
   `d1q3Equilibrium`, discrete source `d1q3DiscreteSource`, equilibrium moment identities, and
   Chapman–Enskog diffusion coefficient `diffusionCoeff`.
2. **MRT-LB evolution and componentwise updates**: `IsMRTLBSolution` encoding the matrix collision-
   streaming evolution and macroscopic variable relation, lattice-speed independence of
   `M⁻¹ * S * M` and `M⁻¹ * (1 - (1 / 2) • S) * M`, componentwise updates for the three velocity
   channels (`0 ↦ -1`, `1 ↦ 0`, `2 ↦ +1`), and complete `s₀`-independence.
3. **Elimination to the explicit four-level finite-difference scheme**: scheme coefficients
   `fdAlpha1`, `fdAlpha2`, `fdBeta1`, `fdBeta2`, `fdGamma`, `fdDelta`, scheme predicate
   `IsFourLevelFDSolution`, every intermediate elimination identity, the main equivalence theorem
   `IsMRTLBSolution.isFourLevelFDSolution`, and recursive time-marching construction `mrtLBOrbit` /
   `mrtLBOrbitPhi` establishing non-vacuity on arbitrary initial data.
4. **Specializations**: exact reductions for SRT-LB, TRT-LB, RLB (which reduces to a three-level
   scheme via `fdGamma = 0`), and MLK.
5. **Verified errata counterexamples**: explicit `mrtLBOrbit` witnesses disproving the printed
   forms of `(2.12)` and `(2.19)` (and the intermediate step in `(2.18)`) while establishing their
   corrected forms.

## Main declarations

* Lattice structure: `Papers.arxiv_2012_10678.d1q3Velocity`,
  `Papers.arxiv_2012_10678.d1q3Shift`,
  `Papers.arxiv_2012_10678.d1q3TransformMatrix`,
  `Papers.arxiv_2012_10678.d1q3TransformMatrixInv`,
  `Papers.arxiv_2012_10678.d1q3TransformMatrix_det`,
  `Papers.arxiv_2012_10678.d1q3TransformMatrix_mul_inv`,
  `Papers.arxiv_2012_10678.d1q3TransformMatrixInv_mul`,
  `Papers.arxiv_2012_10678.d1q3RelaxationMatrix`, `Papers.arxiv_2012_10678.d1q3Weight`,
  `Papers.arxiv_2012_10678.d1q3Weight_pos`, `Papers.arxiv_2012_10678.sum_d1q3Weight`,
  `Papers.arxiv_2012_10678.d1q3Weight_symm`, `Papers.arxiv_2012_10678.d1q3Equilibrium`,
  `Papers.arxiv_2012_10678.d1q3DiscreteSource`, `Papers.arxiv_2012_10678.sum_d1q3Equilibrium`,
  `Papers.arxiv_2012_10678.sum_d1q3Velocity_mul_equilibrium`,
  `Papers.arxiv_2012_10678.sum_d1q3Velocity_mul_self_mul_equilibrium`,
  `Papers.arxiv_2012_10678.sum_d1q3Velocity_sq_mul_equilibrium`,
  `Papers.arxiv_2012_10678.diffusionCoeff`, `Papers.arxiv_2012_10678.diffusionCoeff_pos`.
* MRT-LB evolution & componentwise equations: `Papers.arxiv_2012_10678.IsMRTLBSolution`,
  `Papers.arxiv_2012_10678.d1q3CollisionMatrix`,
  `Papers.arxiv_2012_10678.d1q3TransformMatrixInv_mul_relaxation_mul_transform`,
  `Papers.arxiv_2012_10678.d1q3TransformMatrixInv_mul_sourceOp_mul_transform`,
  `Papers.arxiv_2012_10678.IsMRTLBSolution.update_neg`,
  `Papers.arxiv_2012_10678.IsMRTLBSolution.update_zero`,
  `Papers.arxiv_2012_10678.IsMRTLBSolution.update_pos`,
  `Papers.arxiv_2012_10678.IsMRTLBSolution.s0_independent`.
* Four-level FD elimination & orbit construction: `Papers.arxiv_2012_10678.fdAlpha1`,
  `Papers.arxiv_2012_10678.fdAlpha2`, `Papers.arxiv_2012_10678.fdBeta1`,
  `Papers.arxiv_2012_10678.fdBeta2`, `Papers.arxiv_2012_10678.fdGamma`,
  `Papers.arxiv_2012_10678.fdDelta`, `Papers.arxiv_2012_10678.IsFourLevelFDSolution`,
  `Papers.arxiv_2012_10678.IsMRTLBSolution.isFourLevelFDSolution`,
  `Papers.arxiv_2012_10678.mrtLBStep`, `Papers.arxiv_2012_10678.mrtLBOrbit`,
  `Papers.arxiv_2012_10678.mrtLBOrbitPhi`,
  `Papers.arxiv_2012_10678.mrtLBOrbit_isMRTLBSolution`,
  `Papers.arxiv_2012_10678.mrtLBOrbitPhi_isFourLevelFDSolution`,
  `Papers.arxiv_2012_10678.exists_nontrivial_isMRTLBSolution`.
* Specializations & errata: `Papers.arxiv_2012_10678.IsMRTLBSolution.srt_fourLevelFDSolution`,
  `Papers.arxiv_2012_10678.IsMRTLBSolution.trt_fourLevelFDSolution`,
  `Papers.arxiv_2012_10678.IsMRTLBSolution.rlb_threeLevelFDSolution`,
  `Papers.arxiv_2012_10678.IsMRTLBSolution.mlk_fourLevelFDSolution`,
  `Papers.arxiv_2012_10678.erratum_eq2_12_counterexample`,
  `Papers.arxiv_2012_10678.erratum_eq2_18_mid_counterexample`,
  `Papers.arxiv_2012_10678.erratum_eq2_19_counterexample`.

## Source correspondence

`manuscript.tex`:
* : `d1q3Velocity`, `d1q3Shift`
* : `d1q3TransformMatrix`, `d1q3TransformMatrixInv`, `d1q3TransformMatrix_det`,
  `d1q3TransformMatrix_mul_inv`, `d1q3TransformMatrixInv_mul`
* : `d1q3RelaxationMatrix`
* : `d1q3DiscreteSource`
* : `d1q3Equilibrium`
* , , : `sum_d1q3Equilibrium`,
  `sum_d1q3Velocity_mul_equilibrium`, `sum_d1q3Velocity_mul_self_mul_equilibrium`,
  `sum_d1q3Velocity_sq_mul_equilibrium`
* : `d1q3Weight`, `d1q3Weight_pos`, `sum_d1q3Weight`, `d1q3Weight_symm`
* : `IsMRTLBSolution.macroscopic_eq`
* : `diffusionCoeff`, `diffusionCoeff_eq_two_mul_weight`, `diffusionCoeff_pos`
* : `IsMRTLBSolution`, `IsMRTLBSolution.evolution_eq`
* , , :
  `IsMRTLBSolution.update_neg`, `IsMRTLBSolution.update_zero`, `IsMRTLBSolution.update_pos`
* : `IsMRTLBSolution.macroscopic_step_raw`
* : `IsMRTLBSolution.center_elim_step` (corrected `1 - s₂ / 2`)
* : `IsMRTLBSolution.anti_diag_sum`
* : `IsMRTLBSolution.stream_sum_elim_mid`, `IsMRTLBSolution.stream_sum_elim`
* : `IsMRTLBSolution.first_moment_diff_elim_mid`,
  `IsMRTLBSolution.first_moment_diff_elim`
* : `IsMRTLBSolution.macroscopic_coupled_step`
* : `IsMRTLBSolution.center_laplacian_expand_mid`,
  `IsMRTLBSolution.center_laplacian_expand`
* : `IsMRTLBSolution.side_sum_elim_mid_corrected`,
  `IsMRTLBSolution.side_sum_elim`
* : `IsMRTLBSolution.center_laplacian_recurrence` (corrected)
* : `IsMRTLBSolution.macroscopic_lagged_coupled_step`
* , , : `fdAlpha1`, `fdAlpha2`, `fdBeta1`,
  `fdBeta2`, `fdGamma`, `fdDelta`, `IsFourLevelFDSolution`,
  `IsMRTLBSolution.isFourLevelFDSolution_explicit`, `IsMRTLBSolution.isFourLevelFDSolution`
* Remark I: `fdAlpha1_srt`, `fdAlpha2_srt`, `fdBeta1_srt`, `fdBeta2_srt`,
  `fdGamma_srt`, `IsMRTLBSolution.srt_fourLevelFDSolution`
* Remark II: `IsMRTLBSolution.trt_fourLevelFDSolution`, `fdAlpha1_rlb`, `fdAlpha2_rlb`,
  `fdBeta1_rlb`, `fdBeta2_rlb`, `fdGamma_rlb`, `fdDelta_rlb`,
  `IsMRTLBSolution.rlb_threeLevelFDSolution`, `fdAlpha1_mlk`, `fdAlpha2_mlk`, `fdBeta1_mlk`,
  `fdBeta2_mlk`, `fdGamma_mlk`, `fdDelta_mlk`, `IsMRTLBSolution.mlk_fourLevelFDSolution`
* Section 3 Remark I: `IsMRTLBSolution.s0_independent`

## Formalization Notes

*  (`manuscript.tex` line 164): prints `1 - s_2 / 4` instead of `1 - s_2 / 2` in
  the source coefficient; disproved by `erratum_eq2_12_counterexample` and repaired in
  `IsMRTLBSolution.center_elim_step`.
*  (`manuscript.tex` line 207): intermediate expression prints
  `-2(f_{-1,j}^{n-1} + f_{1,j}^{n-1})` instead of `-2(f_{1,j+1}^{n-1} + f_{-1,j-1}^{n-1})`;
  disproved by `erratum_eq2_18_mid_counterexample`, while the outer equality
  `IsMRTLBSolution.side_sum_elim` holds.
*  (`manuscript.tex` line 215): prints
  `(2 - s_1)\phi_j^{n-2} - (2s_1 - 2)\phi_j^{n-2}` instead of
  `(2 - s_1)\phi_{j+1}^{n-1} + (2s_1 - 2)\phi_j^{n-2}`; disproved by
  `erratum_eq2_19_counterexample` and repaired in `IsMRTLBSolution.center_laplacian_recurrence`.
-/

@[expose] public section

namespace Papers.arxiv_2012_10678

/-! ### 1. D1Q3 Lattice Velocities, Transformation Matrix, Weights, and Diffusion Coefficient -/

section LatticeStructure

/-- Discrete velocity vector `(-c, 0, c)` of the D1Q3 lattice, indexed by `Fin 3` with
`0 ↦ -c`, `1 ↦ 0`, and `2 ↦ c`. -/
noncomputable def d1q3Velocity (c : ℝ) : Fin 3 → ℝ :=
  fun i ↦ match i.1 with
  | 0 => -c
  | 1 => 0
  | _ => c

/-- Definitional formula for `d1q3Velocity`. -/
theorem d1q3Velocity_def (c : ℝ) :
    d1q3Velocity c = fun i ↦ match i.1 with | 0 => -c | 1 => 0 | _ => c := rfl

@[simp, grind =]
theorem d1q3Velocity_zero (c : ℝ) : d1q3Velocity c 0 = -c := rfl

@[simp, grind =]
theorem d1q3Velocity_one (c : ℝ) : d1q3Velocity c 1 = 0 := rfl

@[simp, grind =]
theorem d1q3Velocity_two (c : ℝ) : d1q3Velocity c 2 = c := rfl

/-- Integer spatial grid shift `(-1, 0, 1)` per time step on the D1Q3 lattice, indexed by `Fin 3`
with `0 ↦ -1`, `1 ↦ 0`, and `2 ↦ 1`. -/
def d1q3Shift : Fin 3 → ℤ :=
  fun i ↦ match i.1 with
  | 0 => -1
  | 1 => 0
  | _ => 1

/-- Definitional formula for `d1q3Shift`. -/
theorem d1q3Shift_def :
    d1q3Shift = fun i ↦ match i.1 with | 0 => -1 | 1 => 0 | _ => 1 := rfl

@[simp, grind =]
theorem d1q3Shift_zero : d1q3Shift 0 = -1 := rfl

@[simp, grind =]
theorem d1q3Shift_one : d1q3Shift 1 = 0 := rfl

@[simp, grind =]
theorem d1q3Shift_two : d1q3Shift 2 = 1 := rfl

/-- Relates the integer lattice shift `d1q3Shift` to the real velocity `d1q3Velocity`. -/
theorem d1q3Shift_cast_mul (c : ℝ) (i : Fin 3) : (d1q3Shift i : ℝ) * c = d1q3Velocity c i := by
  fin_cases i <;> simp

/-- D1Q3 moment transformation matrix `M` mapping distribution values `(f_{-1}, f_0, f_1)` to
moments `(m_0, m_1, m_2)`. -/
noncomputable def d1q3TransformMatrix (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
  | 0, _ => 1
  | 1, 0 => -c
  | 1, 1 => 0
  | 1, _ => c
  | _, 0 => c ^ 2
  | _, 1 => -2 * c ^ 2
  | _, _ => c ^ 2

/-- Definitional formula for `d1q3TransformMatrix`. -/
theorem d1q3TransformMatrix_def (c : ℝ) :
    d1q3TransformMatrix c = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, _ => 1
      | 1, 0 => -c
      | 1, 1 => 0
      | 1, _ => c
      | _, 0 => c ^ 2
      | _, 1 => -2 * c ^ 2
      | _, _ => c ^ 2 := rfl

@[simp, grind =]
theorem d1q3TransformMatrix_zero_zero (c : ℝ) : d1q3TransformMatrix c 0 0 = 1 := rfl
@[simp, grind =]
theorem d1q3TransformMatrix_zero_one (c : ℝ) : d1q3TransformMatrix c 0 1 = 1 := rfl
@[simp, grind =]
theorem d1q3TransformMatrix_zero_two (c : ℝ) : d1q3TransformMatrix c 0 2 = 1 := rfl
@[simp, grind =]
theorem d1q3TransformMatrix_one_zero (c : ℝ) : d1q3TransformMatrix c 1 0 = -c := rfl
@[simp, grind =]
theorem d1q3TransformMatrix_one_one (c : ℝ) : d1q3TransformMatrix c 1 1 = 0 := rfl
@[simp, grind =]
theorem d1q3TransformMatrix_one_two (c : ℝ) : d1q3TransformMatrix c 1 2 = c := rfl
@[simp, grind =]
theorem d1q3TransformMatrix_two_zero (c : ℝ) : d1q3TransformMatrix c 2 0 = c ^ 2 := rfl
@[simp, grind =]
theorem d1q3TransformMatrix_two_one (c : ℝ) : d1q3TransformMatrix c 2 1 = -2 * c ^ 2 := rfl
@[simp, grind =]
theorem d1q3TransformMatrix_two_two (c : ℝ) : d1q3TransformMatrix c 2 2 = c ^ 2 := rfl

/-- Explicit inverse `M⁻¹` of the D1Q3 transformation matrix for nonzero lattice speed `c`. -/
noncomputable def d1q3TransformMatrixInv (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
  | 0, 0 => 1 / 3
  | 0, 1 => -(1 / (2 * c))
  | 0, _ => 1 / (6 * c ^ 2)
  | 1, 0 => 1 / 3
  | 1, 1 => 0
  | 1, _ => -(1 / (3 * c ^ 2))
  | _, 0 => 1 / 3
  | _, 1 => 1 / (2 * c)
  | _, _ => 1 / (6 * c ^ 2)

/-- Definitional formula for `d1q3TransformMatrixInv`. -/
theorem d1q3TransformMatrixInv_def (c : ℝ) :
    d1q3TransformMatrixInv c = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => 1 / 3
      | 0, 1 => -(1 / (2 * c))
      | 0, _ => 1 / (6 * c ^ 2)
      | 1, 0 => 1 / 3
      | 1, 1 => 0
      | 1, _ => -(1 / (3 * c ^ 2))
      | _, 0 => 1 / 3
      | _, 1 => 1 / (2 * c)
      | _, _ => 1 / (6 * c ^ 2) := rfl

@[simp, grind =]
theorem d1q3TransformMatrixInv_zero_zero (c : ℝ) : d1q3TransformMatrixInv c 0 0 = 1 / 3 := rfl
@[simp, grind =]
theorem d1q3TransformMatrixInv_zero_one (c : ℝ) :
    d1q3TransformMatrixInv c 0 1 = -(1 / (2 * c)) := rfl
@[simp, grind =]
theorem d1q3TransformMatrixInv_zero_two (c : ℝ) :
    d1q3TransformMatrixInv c 0 2 = 1 / (6 * c ^ 2) := rfl
@[simp, grind =]
theorem d1q3TransformMatrixInv_one_zero (c : ℝ) : d1q3TransformMatrixInv c 1 0 = 1 / 3 := rfl
@[simp, grind =]
theorem d1q3TransformMatrixInv_one_one (c : ℝ) : d1q3TransformMatrixInv c 1 1 = 0 := rfl
@[simp, grind =]
theorem d1q3TransformMatrixInv_one_two (c : ℝ) :
    d1q3TransformMatrixInv c 1 2 = -(1 / (3 * c ^ 2)) := rfl
@[simp, grind =]
theorem d1q3TransformMatrixInv_two_zero (c : ℝ) : d1q3TransformMatrixInv c 2 0 = 1 / 3 := rfl
@[simp, grind =]
theorem d1q3TransformMatrixInv_two_one (c : ℝ) :
    d1q3TransformMatrixInv c 2 1 = 1 / (2 * c) := rfl
@[simp, grind =]
theorem d1q3TransformMatrixInv_two_two (c : ℝ) :
    d1q3TransformMatrixInv c 2 2 = 1 / (6 * c ^ 2) := rfl

/-- Exact determinant of the D1Q3 transformation matrix: `(d1q3TransformMatrix c).det = 6 * c ^ 3`.
-/
theorem d1q3TransformMatrix_det (c : ℝ) : (d1q3TransformMatrix c).det = 6 * c ^ 3 := by
  rw [Matrix.det_fin_three]
  simp only [d1q3TransformMatrix_zero_zero, d1q3TransformMatrix_zero_one,
    d1q3TransformMatrix_zero_two, d1q3TransformMatrix_one_zero, d1q3TransformMatrix_one_one,
    d1q3TransformMatrix_one_two, d1q3TransformMatrix_two_zero, d1q3TransformMatrix_two_one,
    d1q3TransformMatrix_two_two]
  ring

/-- The D1Q3 transformation matrix has nonzero determinant whenever the lattice speed `c` is
nonzero. -/
theorem d1q3TransformMatrix_det_ne_zero {c : ℝ} (hc : c ≠ 0) :
    (d1q3TransformMatrix c).det ≠ 0 := by
  rw [d1q3TransformMatrix_det]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hc)

/-- Right inverse identity `M * M⁻¹ = 1` for nonzero lattice speed `c`. -/
theorem d1q3TransformMatrix_mul_inv {c : ℝ} (hc : c ≠ 0) :
    d1q3TransformMatrix c * d1q3TransformMatrixInv c = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring

/-- Left inverse identity `M⁻¹ * M = 1` for nonzero lattice speed `c`. -/
theorem d1q3TransformMatrixInv_mul {c : ℝ} (hc : c ≠ 0) :
    d1q3TransformMatrixInv c * d1q3TransformMatrix c = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring

/-- Diagonal relaxation matrix `diag(s₀, s₁, s₂)` in moment space. -/
noncomputable def d1q3RelaxationMatrix (s₀ s₁ s₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
  | 0, 0 => s₀
  | 1, 1 => s₁
  | 2, 2 => s₂
  | _, _ => 0

/-- Definitional formula for `d1q3RelaxationMatrix`. -/
theorem d1q3RelaxationMatrix_def (s₀ s₁ s₂ : ℝ) :
    d1q3RelaxationMatrix s₀ s₁ s₂ = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => s₀
      | 1, 1 => s₁
      | 2, 2 => s₂
      | _, _ => 0 := rfl

@[simp, grind =]
theorem d1q3RelaxationMatrix_zero_zero (s₀ s₁ s₂ : ℝ) :
    d1q3RelaxationMatrix s₀ s₁ s₂ 0 0 = s₀ := rfl
@[simp, grind =]
theorem d1q3RelaxationMatrix_zero_one (s₀ s₁ s₂ : ℝ) :
    d1q3RelaxationMatrix s₀ s₁ s₂ 0 1 = 0 := rfl
@[simp, grind =]
theorem d1q3RelaxationMatrix_zero_two (s₀ s₁ s₂ : ℝ) :
    d1q3RelaxationMatrix s₀ s₁ s₂ 0 2 = 0 := rfl
@[simp, grind =]
theorem d1q3RelaxationMatrix_one_zero (s₀ s₁ s₂ : ℝ) :
    d1q3RelaxationMatrix s₀ s₁ s₂ 1 0 = 0 := rfl
@[simp, grind =]
theorem d1q3RelaxationMatrix_one_one (s₀ s₁ s₂ : ℝ) :
    d1q3RelaxationMatrix s₀ s₁ s₂ 1 1 = s₁ := rfl
@[simp, grind =]
theorem d1q3RelaxationMatrix_one_two (s₀ s₁ s₂ : ℝ) :
    d1q3RelaxationMatrix s₀ s₁ s₂ 1 2 = 0 := rfl
@[simp, grind =]
theorem d1q3RelaxationMatrix_two_zero (s₀ s₁ s₂ : ℝ) :
    d1q3RelaxationMatrix s₀ s₁ s₂ 2 0 = 0 := rfl
@[simp, grind =]
theorem d1q3RelaxationMatrix_two_one (s₀ s₁ s₂ : ℝ) :
    d1q3RelaxationMatrix s₀ s₁ s₂ 2 1 = 0 := rfl
@[simp, grind =]
theorem d1q3RelaxationMatrix_two_two (s₀ s₁ s₂ : ℝ) :
    d1q3RelaxationMatrix s₀ s₁ s₂ 2 2 = s₂ := rfl

/-- D1Q3 lattice weights parameterized by the rest weight `ω₀`, with
`ω_{-1} = ω₁ = (1 - ω₀) / 2`. -/
noncomputable def d1q3Weight (ω₀ : ℝ) : Fin 3 → ℝ :=
  fun i ↦ match i.1 with
  | 0 => (1 - ω₀) / 2
  | 1 => ω₀
  | _ => (1 - ω₀) / 2

/-- Definitional formula for `d1q3Weight`. -/
theorem d1q3Weight_def (ω₀ : ℝ) :
    d1q3Weight ω₀ = fun i ↦ match i.1 with
      | 0 => (1 - ω₀) / 2
      | 1 => ω₀
      | _ => (1 - ω₀) / 2 := rfl

@[simp, grind =]
theorem d1q3Weight_zero (ω₀ : ℝ) : d1q3Weight ω₀ 0 = (1 - ω₀) / 2 := rfl

@[simp, grind =]
theorem d1q3Weight_one (ω₀ : ℝ) : d1q3Weight ω₀ 1 = ω₀ := rfl

@[simp, grind =]
theorem d1q3Weight_two (ω₀ : ℝ) : d1q3Weight ω₀ 2 = (1 - ω₀) / 2 := rfl

/-- Strict positivity of all D1Q3 weights when `0 < ω₀ < 1`. -/
theorem d1q3Weight_pos {ω₀ : ℝ} (h0 : 0 < ω₀) (h1 : ω₀ < 1) (i : Fin 3) :
    0 < d1q3Weight ω₀ i := by
  fin_cases i <;> simp <;> linarith

/-- The D1Q3 weights sum to `1`. -/
theorem sum_d1q3Weight (ω₀ : ℝ) : ∑ i : Fin 3, d1q3Weight ω₀ i = 1 := by
  rw [Fin.sum_univ_three]
  simp
  ring

/-- Left-right symmetry of the moving D1Q3 weights (`ω_{-1} = ω₁`). -/
theorem d1q3Weight_symm (ω₀ : ℝ) : d1q3Weight ω₀ 0 = d1q3Weight ω₀ 2 := rfl

/-- Local equilibrium distribution `f_i^{eq} = ω_i * φ`. -/
noncomputable def d1q3Equilibrium (ω₀ φ : ℝ) : Fin 3 → ℝ :=
  fun i ↦ d1q3Weight ω₀ i * φ

/-- Definitional formula for `d1q3Equilibrium`. -/
theorem d1q3Equilibrium_def (ω₀ φ : ℝ) :
    d1q3Equilibrium ω₀ φ = fun i ↦ d1q3Weight ω₀ i * φ := rfl

@[simp, grind =]
theorem d1q3Equilibrium_apply (ω₀ φ : ℝ) (i : Fin 3) :
    d1q3Equilibrium ω₀ φ i = d1q3Weight ω₀ i * φ := rfl

/-- Discrete source vector `R_i = ω_i * R`. -/
noncomputable def d1q3DiscreteSource (ω₀ R : ℝ) : Fin 3 → ℝ :=
  fun i ↦ d1q3Weight ω₀ i * R

/-- Definitional formula for `d1q3DiscreteSource`. -/
theorem d1q3DiscreteSource_def (ω₀ R : ℝ) :
    d1q3DiscreteSource ω₀ R = fun i ↦ d1q3Weight ω₀ i * R := rfl

@[simp, grind =]
theorem d1q3DiscreteSource_apply (ω₀ R : ℝ) (i : Fin 3) :
    d1q3DiscreteSource ω₀ R i = d1q3Weight ω₀ i * R := rfl

/-- Zeroth moment condition of the equilibrium distribution: `∑ i, f_i^{eq} = φ`. -/
theorem sum_d1q3Equilibrium (ω₀ φ : ℝ) :
    ∑ i : Fin 3, d1q3Equilibrium ω₀ φ i = φ := by
  rw [Fin.sum_univ_three]
  simp
  ring

/-- Zeroth moment of the discrete source vector: `∑ i, R_i = R`. -/
theorem sum_d1q3DiscreteSource (ω₀ R : ℝ) :
    ∑ i : Fin 3, d1q3DiscreteSource ω₀ R i = R :=
  sum_d1q3Equilibrium ω₀ R

/-- First moment condition of the equilibrium distribution: `∑ i, c_i * f_i^{eq} = 0`. -/
theorem sum_d1q3Velocity_mul_equilibrium (c ω₀ φ : ℝ) :
    ∑ i : Fin 3, d1q3Velocity c i * d1q3Equilibrium ω₀ φ i = 0 := by
  rw [Fin.sum_univ_three]
  simp

/-- Second moment condition of the equilibrium distribution:
`∑ i, c_i * c_i * f_i^{eq} = 2 * ω₁ * φ * c ^ 2`. -/
theorem sum_d1q3Velocity_mul_self_mul_equilibrium (c ω₀ φ : ℝ) :
    ∑ i : Fin 3, d1q3Velocity c i * d1q3Velocity c i * d1q3Equilibrium ω₀ φ i =
      2 * d1q3Weight ω₀ 2 * φ * c ^ 2 := by
  rw [Fin.sum_univ_three]
  simp
  ring

/-- Squared-velocity form of the second moment condition of the equilibrium distribution:
`∑ i, c_i ^ 2 * f_i^{eq} = 2 * ω₁ * φ * c ^ 2`. -/
theorem sum_d1q3Velocity_sq_mul_equilibrium (c ω₀ φ : ℝ) :
    ∑ i : Fin 3, d1q3Velocity c i ^ 2 * d1q3Equilibrium ω₀ φ i =
      2 * d1q3Weight ω₀ 2 * φ * c ^ 2 := by
  simpa only [sq] using sum_d1q3Velocity_mul_self_mul_equilibrium c ω₀ φ

/-- Macroscopic diffusion coefficient recovered by Chapman–Enskog expansion:
`κ = (1 - ω₀) * (1 / s₁ - 1 / 2) * (dx ^ 2 / dt)`. -/
noncomputable def diffusionCoeff (ω₀ s₁ dx dt : ℝ) : ℝ :=
  (1 - ω₀) * (1 / s₁ - 1 / 2) * (dx ^ 2 / dt)

/-- Definitional formula for `diffusionCoeff`. -/
theorem diffusionCoeff_def (ω₀ s₁ dx dt : ℝ) :
    diffusionCoeff ω₀ s₁ dx dt = (1 - ω₀) * (1 / s₁ - 1 / 2) * (dx ^ 2 / dt) := rfl

/-- Expresses `diffusionCoeff` in terms of the side weight `ω₁ = d1q3Weight ω₀ 2`. -/
theorem diffusionCoeff_eq_two_mul_weight (ω₀ s₁ dx dt : ℝ) :
    diffusionCoeff ω₀ s₁ dx dt =
      2 * d1q3Weight ω₀ 2 * (1 / s₁ - 1 / 2) * (dx ^ 2 / dt) := by
  rw [diffusionCoeff_def, d1q3Weight_two]
  ring

/-- Positivity of the macroscopic diffusion coefficient whenever `ω₀ < 1`, `0 < s₁ < 2`,
`dx ≠ 0`, and `0 < dt` (in particular under the physical bounds `0 < ω₀ < 1` and `0 < s₁ < 2`). -/
theorem diffusionCoeff_pos {ω₀ s₁ dx dt : ℝ} (hω1 : ω₀ < 1)
    (hs0 : 0 < s₁) (hs2 : s₁ < 2) (hdx : dx ≠ 0) (hdt : 0 < dt) :
    0 < diffusionCoeff ω₀ s₁ dx dt := by
  rw [diffusionCoeff_def]
  have h1 : 0 < 1 - ω₀ := sub_pos.mpr hω1
  have h2 : 0 < 1 / s₁ - 1 / 2 := by
    rw [sub_pos, one_div, one_div]
    exact inv_strictAnti₀ hs0 hs2
  have h3 : 0 < dx ^ 2 / dt := div_pos (sq_pos_of_ne_zero hdx) hdt
  exact mul_pos (mul_pos h1 h2) h3

end LatticeStructure

/-! ### 2. MRT-LB Evolution, Speed Independence, Componentwise Updates, and `s₀`-Independence -/

section MRTLBEvolution

/-- Predicate characterizing a discrete-time, integer-grid solution `(f, φ)` of the D1Q3 MRT-LB
model with relaxation parameters `(s₀, s₁, s₂)`, rest weight `ω₀`, spatial step `dx`, time step
`dt`, and constant source `R`. -/
def IsMRTLBSolution (s₀ s₁ s₂ ω₀ dx dt R : ℝ)
    (f : ℕ → ℤ → Fin 3 → ℝ) (φ : ℕ → ℤ → ℝ) : Prop :=
  (∀ n j, φ n j = (∑ i : Fin 3, f n j i) + (dt / 2) * R) ∧
  (∀ n j i, f (n + 1) (j + d1q3Shift i) i = f n j i -
    ((d1q3TransformMatrixInv (dx / dt) * d1q3RelaxationMatrix s₀ s₁ s₂ *
      d1q3TransformMatrix (dx / dt)).mulVec (fun k ↦ f n j k - d1q3Equilibrium ω₀ (φ n j) k)) i +
    dt * ((d1q3TransformMatrixInv (dx / dt) * (1 - (1 / 2 : ℝ) • d1q3RelaxationMatrix s₀ s₁ s₂) *
      d1q3TransformMatrix (dx / dt)).mulVec (d1q3DiscreteSource ω₀ R)) i)

/-- Definitional equality for `IsMRTLBSolution`. -/
theorem isMRTLBSolution_def (s₀ s₁ s₂ ω₀ dx dt R : ℝ)
    (f : ℕ → ℤ → Fin 3 → ℝ) (φ : ℕ → ℤ → ℝ) :
    IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt R f φ =
      ((∀ n j, φ n j = (∑ i : Fin 3, f n j i) + (dt / 2) * R) ∧
      (∀ n j i, f (n + 1) (j + d1q3Shift i) i = f n j i -
        ((d1q3TransformMatrixInv (dx / dt) * d1q3RelaxationMatrix s₀ s₁ s₂ *
          d1q3TransformMatrix (dx / dt)).mulVec
            (fun k ↦ f n j k - d1q3Equilibrium ω₀ (φ n j) k)) i +
        dt * ((d1q3TransformMatrixInv (dx / dt) *
          (1 - (1 / 2 : ℝ) • d1q3RelaxationMatrix s₀ s₁ s₂) *
          d1q3TransformMatrix (dx / dt)).mulVec (d1q3DiscreteSource ω₀ R)) i)) := rfl

@[simp, grind =]
theorem isMRTLBSolution_iff (s₀ s₁ s₂ ω₀ dx dt R : ℝ)
    (f : ℕ → ℤ → Fin 3 → ℝ) (φ : ℕ → ℤ → ℝ) :
    IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt R f φ ↔
      ((∀ n j, φ n j = (∑ i : Fin 3, f n j i) + (dt / 2) * R) ∧
      (∀ n j i, f (n + 1) (j + d1q3Shift i) i = f n j i -
        ((d1q3TransformMatrixInv (dx / dt) * d1q3RelaxationMatrix s₀ s₁ s₂ *
          d1q3TransformMatrix (dx / dt)).mulVec
            (fun k ↦ f n j k - d1q3Equilibrium ω₀ (φ n j) k)) i +
        dt * ((d1q3TransformMatrixInv (dx / dt) *
          (1 - (1 / 2 : ℝ) • d1q3RelaxationMatrix s₀ s₁ s₂) *
          d1q3TransformMatrix (dx / dt)).mulVec (d1q3DiscreteSource ω₀ R)) i)) := Iff.rfl

/-- Macroscopic variable equation extracted from an MRT-LB solution. -/
theorem IsMRTLBSolution.macroscopic_eq {s₀ s₁ s₂ ω₀ dx dt R : ℝ}
    {f : ℕ → ℤ → Fin 3 → ℝ} {φ : ℕ → ℤ → ℝ}
    (h : IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt R f φ) (n : ℕ) (j : ℤ) :
    φ n j = (∑ i : Fin 3, f n j i) + (dt / 2) * R :=
  h.1 n j

/-- Matrix collision-streaming evolution equation extracted from an MRT-LB solution. -/
theorem IsMRTLBSolution.evolution_eq {s₀ s₁ s₂ ω₀ dx dt R : ℝ}
    {f : ℕ → ℤ → Fin 3 → ℝ} {φ : ℕ → ℤ → ℝ}
    (h : IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt R f φ) (n : ℕ) (j : ℤ) (i : Fin 3) :
    f (n + 1) (j + d1q3Shift i) i = f n j i -
      ((d1q3TransformMatrixInv (dx / dt) * d1q3RelaxationMatrix s₀ s₁ s₂ *
        d1q3TransformMatrix (dx / dt)).mulVec
          (fun k ↦ f n j k - d1q3Equilibrium ω₀ (φ n j) k)) i +
      dt * ((d1q3TransformMatrixInv (dx / dt) *
        (1 - (1 / 2 : ℝ) • d1q3RelaxationMatrix s₀ s₁ s₂) *
        d1q3TransformMatrix (dx / dt)).mulVec (d1q3DiscreteSource ω₀ R)) i :=
  h.2 n j i

/-- Exact speed-independent collision matrix `M⁻¹ * diag(s₀, s₁, s₂) * M`. -/
noncomputable def d1q3CollisionMatrix (s₀ s₁ s₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
  | 0, 0 => s₀ / 3 + s₁ / 2 + s₂ / 6
  | 0, 1 => s₀ / 3 - s₂ / 3
  | 0, _ => s₀ / 3 - s₁ / 2 + s₂ / 6
  | 1, 0 => s₀ / 3 - s₂ / 3
  | 1, 1 => s₀ / 3 + 2 * s₂ / 3
  | 1, _ => s₀ / 3 - s₂ / 3
  | _, 0 => s₀ / 3 - s₁ / 2 + s₂ / 6
  | _, 1 => s₀ / 3 - s₂ / 3
  | _, _ => s₀ / 3 + s₁ / 2 + s₂ / 6

/-- Definitional formula for `d1q3CollisionMatrix`. -/
theorem d1q3CollisionMatrix_def (s₀ s₁ s₂ : ℝ) :
    d1q3CollisionMatrix s₀ s₁ s₂ = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => s₀ / 3 + s₁ / 2 + s₂ / 6
      | 0, 1 => s₀ / 3 - s₂ / 3
      | 0, _ => s₀ / 3 - s₁ / 2 + s₂ / 6
      | 1, 0 => s₀ / 3 - s₂ / 3
      | 1, 1 => s₀ / 3 + 2 * s₂ / 3
      | 1, _ => s₀ / 3 - s₂ / 3
      | _, 0 => s₀ / 3 - s₁ / 2 + s₂ / 6
      | _, 1 => s₀ / 3 - s₂ / 3
      | _, _ => s₀ / 3 + s₁ / 2 + s₂ / 6 := rfl

@[simp, grind =]
theorem d1q3CollisionMatrix_zero_zero (s₀ s₁ s₂ : ℝ) :
    d1q3CollisionMatrix s₀ s₁ s₂ 0 0 = s₀ / 3 + s₁ / 2 + s₂ / 6 := rfl
@[simp, grind =]
theorem d1q3CollisionMatrix_zero_one (s₀ s₁ s₂ : ℝ) :
    d1q3CollisionMatrix s₀ s₁ s₂ 0 1 = s₀ / 3 - s₂ / 3 := rfl
@[simp, grind =]
theorem d1q3CollisionMatrix_zero_two (s₀ s₁ s₂ : ℝ) :
    d1q3CollisionMatrix s₀ s₁ s₂ 0 2 = s₀ / 3 - s₁ / 2 + s₂ / 6 := rfl
@[simp, grind =]
theorem d1q3CollisionMatrix_one_zero (s₀ s₁ s₂ : ℝ) :
    d1q3CollisionMatrix s₀ s₁ s₂ 1 0 = s₀ / 3 - s₂ / 3 := rfl
@[simp, grind =]
theorem d1q3CollisionMatrix_one_one (s₀ s₁ s₂ : ℝ) :
    d1q3CollisionMatrix s₀ s₁ s₂ 1 1 = s₀ / 3 + 2 * s₂ / 3 := rfl
@[simp, grind =]
theorem d1q3CollisionMatrix_one_two (s₀ s₁ s₂ : ℝ) :
    d1q3CollisionMatrix s₀ s₁ s₂ 1 2 = s₀ / 3 - s₂ / 3 := rfl
@[simp, grind =]
theorem d1q3CollisionMatrix_two_zero (s₀ s₁ s₂ : ℝ) :
    d1q3CollisionMatrix s₀ s₁ s₂ 2 0 = s₀ / 3 - s₁ / 2 + s₂ / 6 := rfl
@[simp, grind =]
theorem d1q3CollisionMatrix_two_one (s₀ s₁ s₂ : ℝ) :
    d1q3CollisionMatrix s₀ s₁ s₂ 2 1 = s₀ / 3 - s₂ / 3 := rfl
@[simp, grind =]
theorem d1q3CollisionMatrix_two_two (s₀ s₁ s₂ : ℝ) :
    d1q3CollisionMatrix s₀ s₁ s₂ 2 2 = s₀ / 3 + s₁ / 2 + s₂ / 6 := rfl

/-- Rewrites `1 - (1 / 2) • diag(s₀, s₁, s₂)` as `diag(1 - s₀ / 2, 1 - s₁ / 2, 1 - s₂ / 2)`. -/
theorem one_sub_half_smul_relaxationMatrix (s₀ s₁ s₂ : ℝ) :
    1 - (1 / 2 : ℝ) • d1q3RelaxationMatrix s₀ s₁ s₂ =
      d1q3RelaxationMatrix (1 - s₀ / 2) (1 - s₁ / 2) (1 - s₂ / 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Exact entrywise formula for `M⁻¹ * S * M` showing independence of any nonzero lattice speed
`c`. -/
theorem d1q3TransformMatrixInv_mul_relaxation_mul_transform {c : ℝ} (hc : c ≠ 0)
    (s₀ s₁ s₂ : ℝ) :
    d1q3TransformMatrixInv c * d1q3RelaxationMatrix s₀ s₁ s₂ * d1q3TransformMatrix c =
      d1q3CollisionMatrix s₀ s₁ s₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring

/-- Exact entrywise formula for `M⁻¹ * (1 - (1 / 2) • S) * M` showing independence of any nonzero
lattice speed `c`. -/
theorem d1q3TransformMatrixInv_mul_sourceOp_mul_transform {c : ℝ} (hc : c ≠ 0)
    (s₀ s₁ s₂ : ℝ) :
    d1q3TransformMatrixInv c * (1 - (1 / 2 : ℝ) • d1q3RelaxationMatrix s₀ s₁ s₂) *
      d1q3TransformMatrix c =
      d1q3CollisionMatrix (1 - s₀ / 2) (1 - s₁ / 2) (1 - s₂ / 2) := by
  rw [one_sub_half_smul_relaxationMatrix,
    d1q3TransformMatrixInv_mul_relaxation_mul_transform hc]

/-- Independence of `M⁻¹ * S * M` from the choice of nonzero lattice speed `c₁` vs `c₂`. -/
theorem d1q3TransformMatrixInv_mul_relaxation_mul_transform_indep {c₁ c₂ : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (s₀ s₁ s₂ : ℝ) :
    d1q3TransformMatrixInv c₁ * d1q3RelaxationMatrix s₀ s₁ s₂ * d1q3TransformMatrix c₁ =
      d1q3TransformMatrixInv c₂ * d1q3RelaxationMatrix s₀ s₁ s₂ * d1q3TransformMatrix c₂ := by
  rw [d1q3TransformMatrixInv_mul_relaxation_mul_transform hc₁,
    d1q3TransformMatrixInv_mul_relaxation_mul_transform hc₂]

/-- Independence of `M⁻¹ * (1 - (1 / 2) • S) * M` from the choice of nonzero lattice speed `c₁`
vs `c₂`. -/
theorem d1q3TransformMatrixInv_mul_sourceOp_mul_transform_indep {c₁ c₂ : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (s₀ s₁ s₂ : ℝ) :
    d1q3TransformMatrixInv c₁ * (1 - (1 / 2 : ℝ) • d1q3RelaxationMatrix s₀ s₁ s₂) *
      d1q3TransformMatrix c₁ =
      d1q3TransformMatrixInv c₂ * (1 - (1 / 2 : ℝ) • d1q3RelaxationMatrix s₀ s₁ s₂) *
        d1q3TransformMatrix c₂ := by
  rw [d1q3TransformMatrixInv_mul_sourceOp_mul_transform hc₁,
    d1q3TransformMatrixInv_mul_sourceOp_mul_transform hc₂]

private lemma collision_source_cancel (s₀ s₁ s₂ ω₀ dt R : ℝ) (g : Fin 3 → ℝ) (φ₀ : ℝ)
    (hφ : φ₀ = (∑ k : Fin 3, g k) + (dt / 2) * R) (i : Fin 3) :
    g i - (d1q3CollisionMatrix s₀ s₁ s₂).mulVec (fun k ↦ g k - d1q3Equilibrium ω₀ φ₀ k) i +
      dt * (d1q3CollisionMatrix (1 - s₀ / 2) (1 - s₁ / 2) (1 - s₂ / 2)).mulVec
        (d1q3DiscreteSource ω₀ R) i =
      match i.1 with
      | 0 => g 0 - (s₁ / 2) * (g 0 - g 2) + (s₂ / 2) * g 1 - (ω₀ * s₂ / 2) * φ₀ +
          (d1q3Weight ω₀ 0 + ω₀ * s₂ / 4) * dt * R
      | 1 => g 1 - s₂ * g 1 + ω₀ * s₂ * φ₀ + ω₀ * (1 - s₂ / 2) * dt * R
      | _ => g 2 + (s₁ / 2) * (g 0 - g 2) + (s₂ / 2) * g 1 - (ω₀ * s₂ / 2) * φ₀ +
          (d1q3Weight ω₀ 2 + ω₀ * s₂ / 4) * dt * R := by
  rw [Fin.sum_univ_three] at hφ
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    subst hφ <;>
    ring

/-- Componentwise update for the backward-moving velocity (`i = -1`, index `0`). -/
theorem IsMRTLBSolution.update_neg {s₀ s₁ s₂ ω₀ dx dt R : ℝ}
    {f : ℕ → ℤ → Fin 3 → ℝ} {φ : ℕ → ℤ → ℝ}
    (h : IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt R f φ)
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) (n : ℕ) (j : ℤ) :
    f (n + 1) j 0 = f n (j + 1) 0 - (s₁ / 2) * (f n (j + 1) 0 - f n (j + 1) 2) +
      (s₂ / 2) * f n (j + 1) 1 - (ω₀ * s₂ / 2) * φ n (j + 1) +
      (d1q3Weight ω₀ 0 + ω₀ * s₂ / 4) * dt * R := by
  have hc : dx / dt ≠ 0 := div_ne_zero hdx hdt
  have hev := h.evolution_eq n (j + 1) 0
  have hj : (j + 1) + d1q3Shift 0 = j := by simp
  rw [hj, d1q3TransformMatrixInv_mul_relaxation_mul_transform hc,
    d1q3TransformMatrixInv_mul_sourceOp_mul_transform hc] at hev
  simpa using hev.trans (collision_source_cancel s₀ s₁ s₂ ω₀ dt R (f n (j + 1))
    (φ n (j + 1)) (h.macroscopic_eq n (j + 1)) 0)

/-- Componentwise update for the rest velocity (`i = 0`, index `1`). -/
theorem IsMRTLBSolution.update_zero {s₀ s₁ s₂ ω₀ dx dt R : ℝ}
    {f : ℕ → ℤ → Fin 3 → ℝ} {φ : ℕ → ℤ → ℝ}
    (h : IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt R f φ)
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) (n : ℕ) (j : ℤ) :
    f (n + 1) j 1 = f n j 1 - s₂ * f n j 1 + ω₀ * s₂ * φ n j +
      ω₀ * (1 - s₂ / 2) * dt * R := by
  have hc : dx / dt ≠ 0 := div_ne_zero hdx hdt
  have hev := h.evolution_eq n j 1
  have hj : j + d1q3Shift 1 = j := by simp
  rw [hj, d1q3TransformMatrixInv_mul_relaxation_mul_transform hc,
    d1q3TransformMatrixInv_mul_sourceOp_mul_transform hc] at hev
  simpa using hev.trans (collision_source_cancel s₀ s₁ s₂ ω₀ dt R (f n j)
    (φ n j) (h.macroscopic_eq n j) 1)

/-- Componentwise update for the forward-moving velocity (`i = 1`, index `2`). -/
theorem IsMRTLBSolution.update_pos {s₀ s₁ s₂ ω₀ dx dt R : ℝ}
    {f : ℕ → ℤ → Fin 3 → ℝ} {φ : ℕ → ℤ → ℝ}
    (h : IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt R f φ)
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) (n : ℕ) (j : ℤ) :
    f (n + 1) j 2 = f n (j - 1) 2 + (s₁ / 2) * (f n (j - 1) 0 - f n (j - 1) 2) +
      (s₂ / 2) * f n (j - 1) 1 - (ω₀ * s₂ / 2) * φ n (j - 1) +
      (d1q3Weight ω₀ 2 + ω₀ * s₂ / 4) * dt * R := by
  have hc : dx / dt ≠ 0 := div_ne_zero hdx hdt
  have hev := h.evolution_eq n (j - 1) 2
  have hj : (j - 1) + d1q3Shift 2 = j := by simp
  rw [hj, d1q3TransformMatrixInv_mul_relaxation_mul_transform hc,
    d1q3TransformMatrixInv_mul_sourceOp_mul_transform hc] at hev
  simpa using hev.trans (collision_source_cancel s₀ s₁ s₂ ω₀ dt R (f n (j - 1))
    (φ n (j - 1)) (h.macroscopic_eq n (j - 1)) 2)

/-- Complete `s₀`-independence of the MRT-LB evolution: any MRT-LB solution with relaxation
parameters `(s₀, s₁, s₂)` and nonzero `dx, dt` is simultaneously a solution for every `s₀'`. -/
theorem IsMRTLBSolution.s0_independent {s₀ s₁ s₂ ω₀ dx dt R : ℝ}
    {f : ℕ → ℤ → Fin 3 → ℝ} {φ : ℕ → ℤ → ℝ}
    (h : IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt R f φ)
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) (s₀' : ℝ) :
    IsMRTLBSolution s₀' s₁ s₂ ω₀ dx dt R f φ := by
  have hc : dx / dt ≠ 0 := div_ne_zero hdx hdt
  refine ⟨h.1, fun n j i ↦ ?_⟩
  rw [d1q3TransformMatrixInv_mul_relaxation_mul_transform hc,
    d1q3TransformMatrixInv_mul_sourceOp_mul_transform hc]
  have h1 := collision_source_cancel s₀ s₁ s₂ ω₀ dt R (f n j) (φ n j) (h.macroscopic_eq n j) i
  have h2 := collision_source_cancel s₀' s₁ s₂ ω₀ dt R (f n j) (φ n j) (h.macroscopic_eq n j) i
  have hev := h.evolution_eq n j i
  rw [d1q3TransformMatrixInv_mul_relaxation_mul_transform hc,
    d1q3TransformMatrixInv_mul_sourceOp_mul_transform hc] at hev
  exact hev.trans (h1.trans h2.symm)

end MRTLBEvolution

/-! ### 3. Elimination to the Explicit Four-Level Finite-Difference Scheme -/

section FourLevelScheme

/-- Coefficient `α₁ = 1 - s₁ / 2 - ω₀ * s₂ / 2` of the four-level finite-difference scheme. -/
noncomputable def fdAlpha1 (ω₀ s₁ s₂ : ℝ) : ℝ :=
  1 - s₁ / 2 - ω₀ * s₂ / 2

/-- Definitional formula for `fdAlpha1`. -/
theorem fdAlpha1_def (ω₀ s₁ s₂ : ℝ) :
    fdAlpha1 ω₀ s₁ s₂ = 1 - s₁ / 2 - ω₀ * s₂ / 2 := rfl

/-- Coefficient `α₂ = (ω₀ - 1) * s₂ + 1` of the four-level finite-difference scheme. -/
noncomputable def fdAlpha2 (ω₀ s₂ : ℝ) : ℝ :=
  (ω₀ - 1) * s₂ + 1

/-- Definitional formula for `fdAlpha2`. -/
theorem fdAlpha2_def (ω₀ s₂ : ℝ) :
    fdAlpha2 ω₀ s₂ = (ω₀ - 1) * s₂ + 1 := rfl

/-- Coefficient `β₁` of the `(n - 1, j ± 1)` stencil points in the four-level finite-difference
scheme. -/
noncomputable def fdBeta1 (ω₀ s₁ s₂ : ℝ) : ℝ :=
  ω₀ * s₁ * s₂ / 2 - s₁ * s₂ / 2 - ω₀ * s₂ / 2 + s₁ / 2 + s₂ - 1

/-- Definitional formula for `fdBeta1`. -/
theorem fdBeta1_def (ω₀ s₁ s₂ : ℝ) :
    fdBeta1 ω₀ s₁ s₂ =
      ω₀ * s₁ * s₂ / 2 - s₁ * s₂ / 2 - ω₀ * s₂ / 2 + s₁ / 2 + s₂ - 1 := rfl

/-- Coefficient `β₂` of the `(n - 1, j)` stencil point in the four-level finite-difference
scheme. -/
noncomputable def fdBeta2 (ω₀ s₁ s₂ : ℝ) : ℝ :=
  -ω₀ * s₁ * s₂ + ω₀ * s₂ + s₁ - 1

/-- Definitional formula for `fdBeta2`. -/
theorem fdBeta2_def (ω₀ s₁ s₂ : ℝ) :
    fdBeta2 ω₀ s₁ s₂ = -ω₀ * s₁ * s₂ + ω₀ * s₂ + s₁ - 1 := rfl

/-- Coefficient `γ = (s₁ - 1) * (s₂ - 1)` of the `(n - 2, j)` stencil point in the four-level
finite-difference scheme. -/
noncomputable def fdGamma (s₁ s₂ : ℝ) : ℝ :=
  (s₁ - 1) * (s₂ - 1)

/-- Definitional formula for `fdGamma`. -/
theorem fdGamma_def (s₁ s₂ : ℝ) :
    fdGamma s₁ s₂ = (s₁ - 1) * (s₂ - 1) := rfl

/-- Source coefficient `δ = s₁ * s₂` in the four-level finite-difference scheme. -/
noncomputable def fdDelta (s₁ s₂ : ℝ) : ℝ :=
  s₁ * s₂

/-- Definitional formula for `fdDelta`. -/
theorem fdDelta_def (s₁ s₂ : ℝ) :
    fdDelta s₁ s₂ = s₁ * s₂ := rfl

/-- Explicit four-level finite-difference scheme predicate for `φ : ℕ → ℤ → ℝ`. -/
def IsFourLevelFDSolution (ω₀ s₁ s₂ dt R : ℝ) (φ : ℕ → ℤ → ℝ) : Prop :=
  ∀ n ≥ 2, ∀ j : ℤ,
    φ (n + 1) j =
      fdAlpha1 ω₀ s₁ s₂ * φ n (j - 1) + fdAlpha2 ω₀ s₂ * φ n j +
        fdAlpha1 ω₀ s₁ s₂ * φ n (j + 1) +
      fdBeta1 ω₀ s₁ s₂ * φ (n - 1) (j - 1) + fdBeta2 ω₀ s₁ s₂ * φ (n - 1) j +
        fdBeta1 ω₀ s₁ s₂ * φ (n - 1) (j + 1) +
      fdGamma s₁ s₂ * φ (n - 2) j + fdDelta s₁ s₂ * dt * R

/-- Definitional equality for `IsFourLevelFDSolution`. -/
theorem isFourLevelFDSolution_def (ω₀ s₁ s₂ dt R : ℝ) (φ : ℕ → ℤ → ℝ) :
    IsFourLevelFDSolution ω₀ s₁ s₂ dt R φ =
      (∀ n ≥ 2, ∀ j : ℤ,
        φ (n + 1) j =
          fdAlpha1 ω₀ s₁ s₂ * φ n (j - 1) + fdAlpha2 ω₀ s₂ * φ n j +
            fdAlpha1 ω₀ s₁ s₂ * φ n (j + 1) +
          fdBeta1 ω₀ s₁ s₂ * φ (n - 1) (j - 1) + fdBeta2 ω₀ s₁ s₂ * φ (n - 1) j +
            fdBeta1 ω₀ s₁ s₂ * φ (n - 1) (j + 1) +
          fdGamma s₁ s₂ * φ (n - 2) j + fdDelta s₁ s₂ * dt * R) := rfl

@[simp, grind =]
theorem isFourLevelFDSolution_iff (ω₀ s₁ s₂ dt R : ℝ) (φ : ℕ → ℤ → ℝ) :
    IsFourLevelFDSolution ω₀ s₁ s₂ dt R φ ↔
      (∀ n ≥ 2, ∀ j : ℤ,
        φ (n + 1) j =
          fdAlpha1 ω₀ s₁ s₂ * φ n (j - 1) + fdAlpha2 ω₀ s₂ * φ n j +
            fdAlpha1 ω₀ s₁ s₂ * φ n (j + 1) +
          fdBeta1 ω₀ s₁ s₂ * φ (n - 1) (j - 1) + fdBeta2 ω₀ s₁ s₂ * φ (n - 1) j +
            fdBeta1 ω₀ s₁ s₂ * φ (n - 1) (j + 1) +
          fdGamma s₁ s₂ * φ (n - 2) j + fdDelta s₁ s₂ * dt * R) := Iff.rfl

/-- Extracts the four-level finite-difference step equation at `n ≥ 2` and `j : ℤ`. -/
theorem IsFourLevelFDSolution.step_eq {ω₀ s₁ s₂ dt R : ℝ} {φ : ℕ → ℤ → ℝ}
    (h : IsFourLevelFDSolution ω₀ s₁ s₂ dt R φ) {n : ℕ} (hn : 2 ≤ n) (j : ℤ) :
    φ (n + 1) j =
      fdAlpha1 ω₀ s₁ s₂ * φ n (j - 1) + fdAlpha2 ω₀ s₂ * φ n j +
        fdAlpha1 ω₀ s₁ s₂ * φ n (j + 1) +
      fdBeta1 ω₀ s₁ s₂ * φ (n - 1) (j - 1) + fdBeta2 ω₀ s₁ s₂ * φ (n - 1) j +
        fdBeta1 ω₀ s₁ s₂ * φ (n - 1) (j + 1) +
      fdGamma s₁ s₂ * φ (n - 2) j + fdDelta s₁ s₂ * dt * R :=
  h n hn j

/-- Raw macroscopic step obtained by summing the three componentwise MRT-LB update equations. -/
theorem IsMRTLBSolution.macroscopic_step_raw {s₀ s₁ s₂ ω₀ dx dt R : ℝ}
    {f : ℕ → ℤ → Fin 3 → ℝ} {φ : ℕ → ℤ → ℝ}
    (h : IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt R f φ)
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) (n : ℕ) (j : ℤ) :
    φ (n + 1) j =
      f n (j + 1) 0 + f n j 1 + f n (j - 1) 2 -
        (s₁ / 2) * ((f n (j + 1) 0 - f n (j + 1) 2) - (f n (j - 1) 0 - f n (j - 1) 2)) +
        (s₂ / 2) * (f n (j - 1) 1 - 2 * f n j 1 + f n (j + 1) 1) -
        (ω₀ * s₂ / 2) * (φ n (j + 1) - 2 * φ n j + φ n (j - 1)) +
        (3 / 2 : ℝ) * dt * R := by
  have hφ := h.macroscopic_eq (n + 1) j
  rw [Fin.sum_univ_three] at hφ
  have h0 := h.update_neg hdx hdt n j
  have h1 := h.update_zero hdx hdt n j
  have h2 := h.update_pos hdx hdt n j
  have hw0 : d1q3Weight ω₀ 0 = (1 - ω₀) / 2 := rfl
  have hw2 : d1q3Weight ω₀ 2 = (1 - ω₀) / 2 := rfl
  rw [hw0] at h0
  rw [hw2] at h2
  linarith

/-- Rest-population elimination identity (corrected coefficient `1 - s₂ / 2`). -/
theorem IsMRTLBSolution.center_elim_step {s₀ s₁ s₂ ω₀ dx dt R : ℝ}
    {f : ℕ → ℤ → Fin 3 → ℝ} {φ : ℕ → ℤ → ℝ}
    (h : IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt R f φ)
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) (n : ℕ) (j : ℤ) :
    -f n j 1 + s₂ * f n j 1 - ω₀ * s₂ * φ n j =
      -f (n + 1) j 1 + ω₀ * (1 - s₂ / 2) * dt * R := by
  have h1 := h.update_zero hdx hdt n j
  linarith

/-- Anti-diagonal moving-population sum at time `n ≥ 1`. -/
theorem IsMRTLBSolution.anti_diag_sum {s₀ s₁ s₂ ω₀ dx dt R : ℝ}
    {f : ℕ → ℤ → Fin 3 → ℝ} {φ : ℕ → ℤ → ℝ}
    (h : IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt R f φ)
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    f n (j + 1) 2 + f n (j - 1) 0 =
      -f n j 1 + φ (n - 1) j + (1 / 2 : ℝ) * dt * R := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  have hneg := h.update_neg hdx hdt m (j - 1)
  have hpos := h.update_pos hdx hdt m (j + 1)
  have hj1 : j - 1 + 1 = j := by ring
  have hj2 : j + 1 - 1 = j := by ring
  rw [hj1, d1q3Weight_zero] at hneg
  rw [hj2, d1q3Weight_two] at hpos
  have hφ := h.macroscopic_eq m j
  rw [Fin.sum_univ_three] at hφ
  have hcenter := h.center_elim_step hdx hdt m j
  linarith

/-- Intermediate step in the elimination of `f_{-1,j+1}^n + f_{0,j}^n + f_{1,j-1}^n`. -/
theorem IsMRTLBSolution.stream_sum_elim_mid {s₀ s₁ s₂ ω₀ dx dt R : ℝ}
    {f : ℕ → ℤ → Fin 3 → ℝ} {φ : ℕ → ℤ → ℝ}
    (h : IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt R f φ) (n : ℕ) (j : ℤ) :
    f n (j + 1) 0 + f n j 1 + f n (j - 1) 2 =
      -f n (j - 1) 0 - f n (j + 1) 2 - f n (j - 1) 1 - f n (j + 1) 1 + f n j 1 +
        φ n (j + 1) + φ n (j - 1) - dt * R := by
  have hφm := h.macroscopic_eq n (j - 1)
  have hφp := h.macroscopic_eq n (j + 1)
  rw [Fin.sum_univ_three] at hφm hφp
  linarith

/-- Elimination of `f_{-1,j+1}^n + f_{0,j}^n + f_{1,j-1}^n` for `n ≥ 1`. -/
theorem IsMRTLBSolution.stream_sum_elim {s₀ s₁ s₂ ω₀ dx dt R : ℝ}
    {f : ℕ → ℤ → Fin 3 → ℝ} {φ : ℕ → ℤ → ℝ}
    (h : IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt R f φ)
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    f n (j + 1) 0 + f n j 1 + f n (j - 1) 2 =
      -(f n (j - 1) 1 - 2 * f n j 1 + f n (j + 1) 1) +
        φ n (j + 1) + φ n (j - 1) - φ (n - 1) j - (3 / 2 : ℝ) * dt * R := by
  have hmid := h.stream_sum_elim_mid n j
  have had := h.anti_diag_sum hdx hdt hn j
  linarith

/-- Intermediate step in the elimination of `(f_{-1,j+1}^n - f_{1,j+1}^n) - (f_{-1,j-1}^n -
f_{1,j-1}^n)`. -/
theorem IsMRTLBSolution.first_moment_diff_elim_mid {s₀ s₁ s₂ ω₀ dx dt R : ℝ}
    {f : ℕ → ℤ → Fin 3 → ℝ} {φ : ℕ → ℤ → ℝ}
    (h : IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt R f φ) (n : ℕ) (j : ℤ) :
    (f n (j + 1) 0 - f n (j + 1) 2) - (f n (j - 1) 0 - f n (j - 1) 2) =
      -2 * (f n (j + 1) 2 + f n (j - 1) 0) - f n (j + 1) 1 - f n (j - 1) 1 +
        φ n (j + 1) + φ n (j - 1) - dt * R := by
  have hφm := h.macroscopic_eq n (j - 1)
  have hφp := h.macroscopic_eq n (j + 1)
  rw [Fin.sum_univ_three] at hφm hφp
  linarith

/-- Elimination of `(f_{-1,j+1}^n - f_{1,j+1}^n) - (f_{-1,j-1}^n - f_{1,j-1}^n)` for `n ≥ 1`. -/
theorem IsMRTLBSolution.first_moment_diff_elim {s₀ s₁ s₂ ω₀ dx dt R : ℝ}
    {f : ℕ → ℤ → Fin 3 → ℝ} {φ : ℕ → ℤ → ℝ}
    (h : IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt R f φ)
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    (f n (j + 1) 0 - f n (j + 1) 2) - (f n (j - 1) 0 - f n (j - 1) 2) =
      -(f n (j - 1) 1 - 2 * f n j 1 + f n (j + 1) 1) +
        φ n (j + 1) + φ n (j - 1) - 2 * φ (n - 1) j - 2 * dt * R := by
  have hmid := h.first_moment_diff_elim_mid n j
  have had := h.anti_diag_sum hdx hdt hn j
  linarith

/-- Coupled macroscopic update retaining only the rest-population discrete Laplacian
`f_{0,j-1}^n - 2 * f_{0,j}^n + f_{0,j+1}^n`, valid for all `n ≥ 1`. -/
theorem IsMRTLBSolution.macroscopic_coupled_step {s₀ s₁ s₂ ω₀ dx dt R : ℝ}
    {f : ℕ → ℤ → Fin 3 → ℝ} {φ : ℕ → ℤ → ℝ}
    (h : IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt R f φ)
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    φ (n + 1) j =
      (s₁ / 2 + s₂ / 2 - 1) * (f n (j - 1) 1 - 2 * f n j 1 + f n (j + 1) 1) +
        (1 - s₁ / 2 - ω₀ * s₂ / 2) * φ n (j + 1) + ω₀ * s₂ * φ n j +
        (1 - s₁ / 2 - ω₀ * s₂ / 2) * φ n (j - 1) + (s₁ - 1) * φ (n - 1) j +
        dt * s₁ * R := by
  have hraw := h.macroscopic_step_raw hdx hdt n j
  have hs := h.stream_sum_elim hdx hdt hn j
  have hf := h.first_moment_diff_elim hdx hdt hn j
  rw [hs, hf] at hraw
  linarith

/-- Intermediate algebraic step for expanding the rest-population discrete Laplacian. -/
theorem IsMRTLBSolution.center_laplacian_expand_mid {s₀ s₁ s₂ ω₀ dx dt R : ℝ}
    {f : ℕ → ℤ → Fin 3 → ℝ} {φ : ℕ → ℤ → ℝ}
    (h : IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt R f φ) (n : ℕ) (j : ℤ) :
    f n (j - 1) 1 - 2 * f n j 1 + f n (j + 1) 1 =
      2 * (f n j 0 + f n j 2) + f n (j - 1) 1 + f n (j + 1) 1 - 2 * φ n j + dt * R := by
  have hφ := h.macroscopic_eq n j
  rw [Fin.sum_univ_three] at hφ
  linarith

/-- Expansion of the rest-population discrete Laplacian at time `n ≥ 1` in terms of values at
time `n - 1`. -/
theorem IsMRTLBSolution.center_laplacian_expand {s₀ s₁ s₂ ω₀ dx dt R : ℝ}
    {f : ℕ → ℤ → Fin 3 → ℝ} {φ : ℕ → ℤ → ℝ}
    (h : IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt R f φ)
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    f n (j - 1) 1 - 2 * f n j 1 + f n (j + 1) 1 =
      f (n - 1) (j + 1) 1 + 2 * f (n - 1) (j + 1) 0 + f (n - 1) (j - 1) 1 +
        2 * f (n - 1) (j - 1) 2 -
        s₁ * ((f (n - 1) (j + 1) 0 - f (n - 1) (j + 1) 2) -
          (f (n - 1) (j - 1) 0 - f (n - 1) (j - 1) 2)) -
        2 * φ n j + 3 * dt * R := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  have hmid := h.center_laplacian_expand_mid (m + 1) j
  have hn0 := h.update_neg hdx hdt m j
  have hn2 := h.update_pos hdx hdt m j
  have hzm := h.update_zero hdx hdt m (j - 1)
  have hzp := h.update_zero hdx hdt m (j + 1)
  rw [d1q3Weight_zero] at hn0
  rw [d1q3Weight_two] at hn2
  linarith

/-- Corrected intermediate expression for the side-population sum at time `m`. -/
theorem IsMRTLBSolution.side_sum_elim_mid_corrected {s₀ s₁ s₂ ω₀ dx dt R : ℝ}
    {f : ℕ → ℤ → Fin 3 → ℝ} {φ : ℕ → ℤ → ℝ}
    (h : IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt R f φ) (m : ℕ) (j : ℤ) :
    f m (j + 1) 1 + 2 * f m (j + 1) 0 + f m (j - 1) 1 + 2 * f m (j - 1) 2 =
      -f m (j + 1) 1 - f m (j - 1) 1 - 2 * (f m (j + 1) 2 + f m (j - 1) 0) +
        2 * φ m (j + 1) + 2 * φ m (j - 1) - 2 * dt * R := by
  have hφm := h.macroscopic_eq m (j - 1)
  have hφp := h.macroscopic_eq m (j + 1)
  rw [Fin.sum_univ_three] at hφm hφp
  linarith

/-- Elimination of the side-population sum at time `n - 1` for `n ≥ 2`. -/
theorem IsMRTLBSolution.side_sum_elim {s₀ s₁ s₂ ω₀ dx dt R : ℝ}
    {f : ℕ → ℤ → Fin 3 → ℝ} {φ : ℕ → ℤ → ℝ}
    (h : IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt R f φ)
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) {n : ℕ} (hn : 2 ≤ n) (j : ℤ) :
    f (n - 1) (j + 1) 1 + 2 * f (n - 1) (j + 1) 0 + f (n - 1) (j - 1) 1 +
      2 * f (n - 1) (j - 1) 2 =
      -(f (n - 1) (j - 1) 1 - 2 * f (n - 1) j 1 + f (n - 1) (j + 1) 1) +
        2 * φ (n - 1) (j + 1) + 2 * φ (n - 1) (j - 1) - 2 * φ (n - 2) j - 3 * dt * R := by
  have hnm1 : 1 ≤ n - 1 := by omega
  have hmid := h.side_sum_elim_mid_corrected (n - 1) j
  have had := h.anti_diag_sum hdx hdt hnm1 j
  have hsub : n - 1 - 1 = n - 2 := by omega
  rw [hsub] at had
  linarith

/-- Recurrence for the rest-population discrete Laplacian `f_{0,j-1}^n - 2 * f_{0,j}^n +
f_{0,j+1}^n` for `n ≥ 2` (with corrected `φ_{j+1}^{n-1}` and `+(2 * s₁ - 2) * φ_j^{n-2}`). -/
theorem IsMRTLBSolution.center_laplacian_recurrence {s₀ s₁ s₂ ω₀ dx dt R : ℝ}
    {f : ℕ → ℤ → Fin 3 → ℝ} {φ : ℕ → ℤ → ℝ}
    (h : IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt R f φ)
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) {n : ℕ} (hn : 2 ≤ n) (j : ℤ) :
    f n (j - 1) 1 - 2 * f n j 1 + f n (j + 1) 1 =
      (s₁ - 1) * (f (n - 1) (j - 1) 1 - 2 * f (n - 1) j 1 + f (n - 1) (j + 1) 1) -
        2 * φ n j + (2 - s₁) * φ (n - 1) (j - 1) + (2 - s₁) * φ (n - 1) (j + 1) +
        (2 * s₁ - 2) * φ (n - 2) j + 2 * s₁ * dt * R := by
  have hn1 : 1 ≤ n := by omega
  have hnm1 : 1 ≤ n - 1 := by omega
  have hexp := h.center_laplacian_expand hdx hdt hn1 j
  have hside := h.side_sum_elim hdx hdt hn j
  have hdiff := h.first_moment_diff_elim hdx hdt hnm1 j
  have hsub : n - 1 - 1 = n - 2 := by omega
  rw [hsub] at hdiff
  rw [hdiff] at hexp
  linarith

/-- Lagged coupled macroscopic step obtained by substituting the rest-population Laplacian
recurrence for `n ≥ 2`. -/
theorem IsMRTLBSolution.macroscopic_lagged_coupled_step {s₀ s₁ s₂ ω₀ dx dt R : ℝ}
    {f : ℕ → ℤ → Fin 3 → ℝ} {φ : ℕ → ℤ → ℝ}
    (h : IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt R f φ)
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) {n : ℕ} (hn : 2 ≤ n) (j : ℤ) :
    φ (n + 1) j =
      (s₁ - 1) * (s₁ / 2 + s₂ / 2 - 1) *
          (f (n - 1) (j - 1) 1 - 2 * f (n - 1) j 1 + f (n - 1) (j + 1) 1) +
        (1 - s₁ / 2 - ω₀ * s₂ / 2) * φ n (j - 1) +
        (ω₀ * s₂ - 2 * (s₁ / 2 + s₂ / 2 - 1)) * φ n j +
        (1 - s₁ / 2 - ω₀ * s₂ / 2) * φ n (j + 1) +
        (2 - s₁) * (s₁ / 2 + s₂ / 2 - 1) * φ (n - 1) (j - 1) +
        (s₁ - 1) * φ (n - 1) j +
        (2 - s₁) * (s₁ / 2 + s₂ / 2 - 1) * φ (n - 1) (j + 1) +
        (2 * s₁ - 2) * (s₁ / 2 + s₂ / 2 - 1) * φ (n - 2) j +
        s₁ * (s₁ + s₂ - 1) * dt * R := by
  have hn1 : 1 ≤ n := by omega
  have hcoup := h.macroscopic_coupled_step hdx hdt hn1 j
  have hrec := h.center_laplacian_recurrence hdx hdt hn j
  rw [hrec] at hcoup
  linarith

/-- Explicit unbundled four-level finite-difference recurrence satisfied by the macroscopic field
of every MRT-LB solution with `dx ≠ 0` and `dt ≠ 0` at `n ≥ 2`. -/
theorem IsMRTLBSolution.isFourLevelFDSolution_explicit {s₀ s₁ s₂ ω₀ dx dt R : ℝ}
    {f : ℕ → ℤ → Fin 3 → ℝ} {φ : ℕ → ℤ → ℝ}
    (h : IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt R f φ)
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) {n : ℕ} (hn : 2 ≤ n) (j : ℤ) :
    φ (n + 1) j =
      (1 - s₁ / 2 - ω₀ * s₂ / 2) * φ n (j - 1) + ((ω₀ - 1) * s₂ + 1) * φ n j +
        (1 - s₁ / 2 - ω₀ * s₂ / 2) * φ n (j + 1) +
        (ω₀ * s₁ * s₂ / 2 - s₁ * s₂ / 2 - ω₀ * s₂ / 2 + s₁ / 2 + s₂ - 1) * φ (n - 1) (j - 1) +
        (-ω₀ * s₁ * s₂ + ω₀ * s₂ + s₁ - 1) * φ (n - 1) j +
        (ω₀ * s₁ * s₂ / 2 - s₁ * s₂ / 2 - ω₀ * s₂ / 2 + s₁ / 2 + s₂ - 1) * φ (n - 1) (j + 1) +
        (s₁ - 1) * (s₂ - 1) * φ (n - 2) j + s₁ * s₂ * dt * R := by
  have hlag := h.macroscopic_lagged_coupled_step hdx hdt hn j
  have hnm1 : 1 ≤ n - 1 := by omega
  have hcoup := h.macroscopic_coupled_step hdx hdt hnm1 j
  have hsucc : n - 1 + 1 = n := by omega
  have hsub : n - 1 - 1 = n - 2 := by omega
  rw [hsucc, hsub] at hcoup
  have helim : (s₁ / 2 + s₂ / 2 - 1) *
      (f (n - 1) (j - 1) 1 - 2 * f (n - 1) j 1 + f (n - 1) (j + 1) 1) =
      φ n j - (1 - s₁ / 2 - ω₀ * s₂ / 2) * φ (n - 1) (j + 1) - ω₀ * s₂ * φ (n - 1) j -
        (1 - s₁ / 2 - ω₀ * s₂ / 2) * φ (n - 1) (j - 1) - (s₁ - 1) * φ (n - 2) j -
        dt * s₁ * R := by
    linarith
  rw [mul_assoc (s₁ - 1), helim] at hlag
  linarith

/-- Main equivalence theorem: the macroscopic variable `φ` of every MRT-LB solution with nonzero
`dx` and `dt` satisfies the explicit four-level finite-difference scheme `IsFourLevelFDSolution`. -/
theorem IsMRTLBSolution.isFourLevelFDSolution {s₀ s₁ s₂ ω₀ dx dt R : ℝ}
    {f : ℕ → ℤ → Fin 3 → ℝ} {φ : ℕ → ℤ → ℝ}
    (h : IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt R f φ)
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) :
    IsFourLevelFDSolution ω₀ s₁ s₂ dt R φ := by
  intro n hn j
  rw [fdAlpha1_def, fdAlpha2_def, fdBeta1_def, fdBeta2_def, fdGamma_def, fdDelta_def]
  exact h.isFourLevelFDSolution_explicit hdx hdt hn j

/-- Single-step MRT-LB time-marching operator advancing a distribution `g : ℤ → Fin 3 → ℝ` by one
time step via the matrix collision-streaming rule. -/
noncomputable def mrtLBStep (s₀ s₁ s₂ ω₀ dx dt R : ℝ)
    (g : ℤ → Fin 3 → ℝ) (j : ℤ) (i : Fin 3) : ℝ :=
  let j0 := j - d1q3Shift i
  let φ0 := (∑ k : Fin 3, g j0 k) + (dt / 2) * R
  g j0 i -
    ((d1q3TransformMatrixInv (dx / dt) * d1q3RelaxationMatrix s₀ s₁ s₂ *
      d1q3TransformMatrix (dx / dt)).mulVec (fun k ↦ g j0 k - d1q3Equilibrium ω₀ φ0 k)) i +
    dt * ((d1q3TransformMatrixInv (dx / dt) * (1 - (1 / 2 : ℝ) • d1q3RelaxationMatrix s₀ s₁ s₂) *
      d1q3TransformMatrix (dx / dt)).mulVec (d1q3DiscreteSource ω₀ R)) i

/-- Definitional formula for `mrtLBStep`. -/
theorem mrtLBStep_def (s₀ s₁ s₂ ω₀ dx dt R : ℝ)
    (g : ℤ → Fin 3 → ℝ) (j : ℤ) (i : Fin 3) :
    mrtLBStep s₀ s₁ s₂ ω₀ dx dt R g j i =
      let j0 := j - d1q3Shift i
      let φ0 := (∑ k : Fin 3, g j0 k) + (dt / 2) * R
      g j0 i -
        ((d1q3TransformMatrixInv (dx / dt) * d1q3RelaxationMatrix s₀ s₁ s₂ *
          d1q3TransformMatrix (dx / dt)).mulVec (fun k ↦ g j0 k - d1q3Equilibrium ω₀ φ0 k)) i +
        dt * ((d1q3TransformMatrixInv (dx / dt) *
          (1 - (1 / 2 : ℝ) • d1q3RelaxationMatrix s₀ s₁ s₂) *
          d1q3TransformMatrix (dx / dt)).mulVec (d1q3DiscreteSource ω₀ R)) i := rfl

/-- Recursive MRT-LB distribution orbit starting from an arbitrary initial distribution `f₀`. -/
noncomputable def mrtLBOrbit (s₀ s₁ s₂ ω₀ dx dt R : ℝ)
    (f₀ : ℤ → Fin 3 → ℝ) : ℕ → ℤ → Fin 3 → ℝ
  | 0 => f₀
  | n + 1 => mrtLBStep s₀ s₁ s₂ ω₀ dx dt R (mrtLBOrbit s₀ s₁ s₂ ω₀ dx dt R f₀ n)

@[simp, grind =]
theorem mrtLBOrbit_zero (s₀ s₁ s₂ ω₀ dx dt R : ℝ) (f₀ : ℤ → Fin 3 → ℝ) :
    mrtLBOrbit s₀ s₁ s₂ ω₀ dx dt R f₀ 0 = f₀ := rfl

@[simp, grind =]
theorem mrtLBOrbit_succ (s₀ s₁ s₂ ω₀ dx dt R : ℝ) (f₀ : ℤ → Fin 3 → ℝ) (n : ℕ) :
    mrtLBOrbit s₀ s₁ s₂ ω₀ dx dt R f₀ (n + 1) =
      mrtLBStep s₀ s₁ s₂ ω₀ dx dt R (mrtLBOrbit s₀ s₁ s₂ ω₀ dx dt R f₀ n) := rfl

/-- Macroscopic field `φ` induced by `mrtLBOrbit` from an initial distribution `f₀`. -/
noncomputable def mrtLBOrbitPhi (s₀ s₁ s₂ ω₀ dx dt R : ℝ)
    (f₀ : ℤ → Fin 3 → ℝ) (n : ℕ) (j : ℤ) : ℝ :=
  (∑ i : Fin 3, mrtLBOrbit s₀ s₁ s₂ ω₀ dx dt R f₀ n j i) + (dt / 2) * R

/-- Definitional formula for `mrtLBOrbitPhi`. -/
theorem mrtLBOrbitPhi_def (s₀ s₁ s₂ ω₀ dx dt R : ℝ) (f₀ : ℤ → Fin 3 → ℝ) :
    mrtLBOrbitPhi s₀ s₁ s₂ ω₀ dx dt R f₀ =
      fun n j ↦ (∑ i : Fin 3, mrtLBOrbit s₀ s₁ s₂ ω₀ dx dt R f₀ n j i) + (dt / 2) * R := rfl

@[simp, grind =]
theorem mrtLBOrbitPhi_apply (s₀ s₁ s₂ ω₀ dx dt R : ℝ)
    (f₀ : ℤ → Fin 3 → ℝ) (n : ℕ) (j : ℤ) :
    mrtLBOrbitPhi s₀ s₁ s₂ ω₀ dx dt R f₀ n j =
      (∑ i : Fin 3, mrtLBOrbit s₀ s₁ s₂ ω₀ dx dt R f₀ n j i) + (dt / 2) * R := rfl

/-- The recursive orbit `(mrtLBOrbit, mrtLBOrbitPhi)` is an `IsMRTLBSolution` for arbitrary
initial data `f₀` and parameters. -/
theorem mrtLBOrbit_isMRTLBSolution (s₀ s₁ s₂ ω₀ dx dt R : ℝ) (f₀ : ℤ → Fin 3 → ℝ) :
    IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt R
      (mrtLBOrbit s₀ s₁ s₂ ω₀ dx dt R f₀) (mrtLBOrbitPhi s₀ s₁ s₂ ω₀ dx dt R f₀) := by
  refine ⟨fun n j ↦ rfl, fun n j i ↦ ?_⟩
  rw [mrtLBOrbit_succ, mrtLBStep_def]
  simp only [add_sub_cancel_right, mrtLBOrbitPhi_apply]

/-- For nonzero `dx` and `dt`, the macroscopic orbit `mrtLBOrbitPhi` satisfies the explicit
four-level finite-difference scheme `IsFourLevelFDSolution`. -/
theorem mrtLBOrbitPhi_isFourLevelFDSolution (s₀ s₁ s₂ ω₀ dx dt R : ℝ)
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) (f₀ : ℤ → Fin 3 → ℝ) :
    IsFourLevelFDSolution ω₀ s₁ s₂ dt R (mrtLBOrbitPhi s₀ s₁ s₂ ω₀ dx dt R f₀) :=
  (mrtLBOrbit_isMRTLBSolution s₀ s₁ s₂ ω₀ dx dt R f₀).isFourLevelFDSolution hdx hdt

/-- Non-vacuity witness: there exists a non-constant MRT-LB solution satisfying all physical
parameter bounds (`0 < ω₀ < 1`, `0 < s₀, s₁, s₂ < 2`, `0 < dx`, `0 < dt`) together with the
explicit four-level finite-difference scheme. -/
theorem exists_nontrivial_isMRTLBSolution :
    ∃ (s₀ s₁ s₂ ω₀ dx dt R : ℝ) (f : ℕ → ℤ → Fin 3 → ℝ) (φ : ℕ → ℤ → ℝ),
      0 < ω₀ ∧ ω₀ < 1 ∧ 0 < s₀ ∧ s₀ < 2 ∧ 0 < s₁ ∧ s₁ < 2 ∧ 0 < s₂ ∧ s₂ < 2 ∧
        0 < dx ∧ 0 < dt ∧ IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt R f φ ∧
        IsFourLevelFDSolution ω₀ s₁ s₂ dt R φ ∧ φ 0 1 ≠ φ 0 0 := by
  let f₀ : ℤ → Fin 3 → ℝ := fun j _ ↦ if j = 1 then 1 else 0
  refine ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2, 1, 1, 0,
    mrtLBOrbit (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1 0 f₀,
    mrtLBOrbitPhi (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1 0 f₀, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact mrtLBOrbit_isMRTLBSolution (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1 0 f₀
  · exact mrtLBOrbitPhi_isFourLevelFDSolution (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1 0
      one_ne_zero one_ne_zero f₀
  · simp [f₀]

end FourLevelScheme

/-! ### 4. Specializations: SRT-LB, TRT-LB, RLB, and MLK -/

section Specializations

/-- SRT-LB specialization of `fdAlpha1` (`s₁ = s₂ = ω`, `Ω = 1 - ω`, `ω₁ = d1q3Weight ω₀ 2`). -/
theorem fdAlpha1_srt (ω₀ ω : ℝ) :
    fdAlpha1 ω₀ ω ω = (1 - ω) + d1q3Weight ω₀ 2 * ω := by
  rw [fdAlpha1_def, d1q3Weight_two]
  ring

/-- SRT-LB specialization of `fdAlpha2` (`s₂ = ω`, `Ω = 1 - ω`, `ω₁ = d1q3Weight ω₀ 2`). -/
theorem fdAlpha2_srt (ω₀ ω : ℝ) :
    fdAlpha2 ω₀ ω = (1 - ω) + (1 - 2 * d1q3Weight ω₀ 2) * ω := by
  rw [fdAlpha2_def, d1q3Weight_two]
  ring

/-- SRT-LB specialization of `fdBeta1` (`s₁ = s₂ = ω`, `Ω = 1 - ω`, `ω₁ = d1q3Weight ω₀ 2`). -/
theorem fdBeta1_srt (ω₀ ω : ℝ) :
    fdBeta1 ω₀ ω ω = -((1 - ω) + (1 - d1q3Weight ω₀ 2) * ω) * (1 - ω) := by
  rw [fdBeta1_def, d1q3Weight_two]
  ring

/-- SRT-LB specialization of `fdBeta2` (`s₁ = s₂ = ω`, `Ω = 1 - ω`, `ω₁ = d1q3Weight ω₀ 2`). -/
theorem fdBeta2_srt (ω₀ ω : ℝ) :
    fdBeta2 ω₀ ω ω = -((1 - ω) + 2 * d1q3Weight ω₀ 2 * ω) * (1 - ω) := by
  rw [fdBeta2_def, d1q3Weight_two]
  ring

/-- SRT-LB specialization of `fdGamma` (`s₁ = s₂ = ω`, `Ω = 1 - ω`). -/
theorem fdGamma_srt (ω : ℝ) : fdGamma ω ω = (1 - ω) ^ 2 := by
  rw [fdGamma_def]
  ring

/-- SRT-LB specialization (`s₀ = s₁ = s₂ = ω`, `R = 0`): recovers the four-level finite-difference
scheme of the single-relaxation-time D1Q3 model with `Ω = 1 - ω` and `ω₁ = d1q3Weight ω₀ 2`. -/
theorem IsMRTLBSolution.srt_fourLevelFDSolution {ω ω₀ dx dt : ℝ}
    {f : ℕ → ℤ → Fin 3 → ℝ} {φ : ℕ → ℤ → ℝ}
    (h : IsMRTLBSolution ω ω ω ω₀ dx dt 0 f φ)
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) {n : ℕ} (hn : 2 ≤ n) (j : ℤ) :
    let Ω := 1 - ω
    let ω₁ := d1q3Weight ω₀ 2
    φ (n + 1) j =
      (Ω + ω₁ * ω) * φ n (j - 1) + (Ω + (1 - 2 * ω₁) * ω) * φ n j +
        (Ω + ω₁ * ω) * φ n (j + 1) -
        (Ω + (1 - ω₁) * ω) * Ω * φ (n - 1) (j - 1) -
        (Ω + 2 * ω₁ * ω) * Ω * φ (n - 1) j -
        (Ω + (1 - ω₁) * ω) * Ω * φ (n - 1) (j + 1) +
        Ω ^ 2 * φ (n - 2) j := by
  have hfd := (h.isFourLevelFDSolution hdx hdt).step_eq hn j
  rw [fdAlpha1_srt, fdAlpha2_srt, fdBeta1_srt, fdBeta2_srt, fdGamma_srt, fdDelta_def] at hfd
  dsimp only
  linarith

/-- TRT-LB specialization (`s₀ = s₂ = sPlus`, `s₁ = sMinus`): every TRT-LB solution with nonzero
`dx` and `dt` satisfies the four-level finite-difference scheme with `(s₁, s₂) = (sMinus, sPlus)`.
-/
theorem IsMRTLBSolution.trt_fourLevelFDSolution {sPlus sMinus ω₀ dx dt R : ℝ}
    {f : ℕ → ℤ → Fin 3 → ℝ} {φ : ℕ → ℤ → ℝ}
    (h : IsMRTLBSolution sPlus sMinus sPlus ω₀ dx dt R f φ)
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) :
    IsFourLevelFDSolution ω₀ sMinus sPlus dt R φ :=
  h.isFourLevelFDSolution hdx hdt

/-- RLB specialization (`s₂ = 1`, `s₁ = ω`) of `fdAlpha1`. -/
theorem fdAlpha1_rlb (ω₀ ω : ℝ) : fdAlpha1 ω₀ ω 1 = (2 - ω₀ - ω) / 2 := by
  rw [fdAlpha1_def]
  ring

/-- RLB specialization (`s₂ = 1`) of `fdAlpha2`. -/
theorem fdAlpha2_rlb (ω₀ : ℝ) : fdAlpha2 ω₀ 1 = ω₀ := by
  rw [fdAlpha2_def]
  ring

/-- RLB specialization (`s₂ = 1`, `s₁ = ω`) of `fdBeta1`. -/
theorem fdBeta1_rlb (ω₀ ω : ℝ) : fdBeta1 ω₀ ω 1 = ω₀ * (ω - 1) / 2 := by
  rw [fdBeta1_def]
  ring

/-- RLB specialization (`s₂ = 1`, `s₁ = ω`) of `fdBeta2`. -/
theorem fdBeta2_rlb (ω₀ ω : ℝ) : fdBeta2 ω₀ ω 1 = (1 - ω₀) * (ω - 1) := by
  rw [fdBeta2_def]
  ring

/-- RLB specialization (`s₂ = 1`, `s₁ = ω`) of `fdGamma`: the `n - 2` term vanishes identically. -/
theorem fdGamma_rlb (ω : ℝ) : fdGamma ω 1 = 0 := by
  rw [fdGamma_def]
  ring

/-- RLB specialization (`s₂ = 1`, `s₁ = ω`) of `fdDelta`. -/
theorem fdDelta_rlb (ω : ℝ) : fdDelta ω 1 = ω := by
  rw [fdDelta_def]
  ring

/-- Regularized-LB (RLB) specialization (`s₀ = s₂ = 1`, `s₁ = ω`): because `fdGamma ω 1 = 0`, the
four-level scheme collapses to an explicit three-level scheme valid for all `n ≥ 1`. -/
theorem IsMRTLBSolution.rlb_threeLevelFDSolution {ω ω₀ dx dt R : ℝ}
    {f : ℕ → ℤ → Fin 3 → ℝ} {φ : ℕ → ℤ → ℝ}
    (h : IsMRTLBSolution 1 ω 1 ω₀ dx dt R f φ)
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    φ (n + 1) j =
      ((2 - ω₀ - ω) / 2) * φ n (j - 1) + ω₀ * φ n j + ((2 - ω₀ - ω) / 2) * φ n (j + 1) +
        (ω₀ * (ω - 1) / 2) * φ (n - 1) (j - 1) + ((1 - ω₀) * (ω - 1)) * φ (n - 1) j +
        (ω₀ * (ω - 1) / 2) * φ (n - 1) (j + 1) + ω * dt * R := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hcoup := h.macroscopic_coupled_step hdx hdt (by omega : 1 ≤ m + 1) j
  simp only [Nat.add_sub_cancel] at hcoup ⊢
  have hzm := h.update_zero hdx hdt m (j - 1)
  have hzc := h.update_zero hdx hdt m j
  have hzp := h.update_zero hdx hdt m (j + 1)
  have hlap : f (m + 1) (j - 1) 1 - 2 * f (m + 1) j 1 + f (m + 1) (j + 1) 1 =
      ω₀ * (φ m (j - 1) - 2 * φ m j + φ m (j + 1)) := by
    linarith
  rw [hlap] at hcoup
  rw [hcoup]
  ring

/-- MLK specialization (`s₂ = ω`, `s₁ = ω / (1 - ω * η)`) of `fdAlpha1`. -/
theorem fdAlpha1_mlk (ω₀ ω η : ℝ) :
    fdAlpha1 ω₀ (ω / (1 - ω * η)) ω = 1 - ω / (2 * (1 - ω * η)) - ω₀ * ω / 2 := by
  rw [fdAlpha1_def, div_div]
  ring

/-- MLK specialization (`s₂ = ω`) of `fdAlpha2`. -/
theorem fdAlpha2_mlk (ω₀ ω : ℝ) :
    fdAlpha2 ω₀ ω = (ω₀ - 1) * ω + 1 :=
  fdAlpha2_def ω₀ ω

/-- MLK specialization (`s₂ = ω`, `s₁ = ω / (1 - ω * η)`) of `fdBeta1` when `1 - ω * η ≠ 0`. -/
theorem fdBeta1_mlk {ω η : ℝ} (hden : 1 - ω * η ≠ 0) (ω₀ : ℝ) :
    fdBeta1 ω₀ (ω / (1 - ω * η)) ω =
      ((ω₀ - 1) * ω ^ 2 + ((2 - ω₀) * ω - 2) * (1 - ω * η) + ω) / (2 * (1 - ω * η)) := by
  rw [fdBeta1_def]
  field_simp
  ring

/-- MLK specialization (`s₂ = ω`, `s₁ = ω / (1 - ω * η)`) of `fdBeta2` when `1 - ω * η ≠ 0`. -/
theorem fdBeta2_mlk {ω η : ℝ} (hden : 1 - ω * η ≠ 0) (ω₀ : ℝ) :
    fdBeta2 ω₀ (ω / (1 - ω * η)) ω =
      (-ω₀ * ω ^ 2 + (ω₀ * ω - 1) * (1 - ω * η) + ω) / (1 - ω * η) := by
  rw [fdBeta2_def]
  field_simp
  ring

/-- MLK specialization (`s₂ = ω`, `s₁ = ω / (1 - ω * η)`) of `fdGamma` when `1 - ω * η ≠ 0`. -/
theorem fdGamma_mlk {ω η : ℝ} (hden : 1 - ω * η ≠ 0) :
    fdGamma (ω / (1 - ω * η)) ω = (ω * (1 + η) - 1) * (ω - 1) / (1 - ω * η) := by
  rw [fdGamma_def]
  field_simp
  ring

/-- MLK specialization (`s₂ = ω`, `s₁ = ω / (1 - ω * η)`) of `fdDelta`. -/
theorem fdDelta_mlk (ω η : ℝ) :
    fdDelta (ω / (1 - ω * η)) ω = ω ^ 2 / (1 - ω * η) := by
  rw [fdDelta_def, div_mul_eq_mul_div, sq]

/-- Modified-lattice-kinetic (MLK) specialization (`s₀ = s₂ = ω`, `s₁ = ω / (1 - ω * η)`): every
MLK solution with nonzero `dx` and `dt` satisfies the four-level finite-difference scheme. -/
theorem IsMRTLBSolution.mlk_fourLevelFDSolution {ω η ω₀ dx dt R : ℝ}
    {f : ℕ → ℤ → Fin 3 → ℝ} {φ : ℕ → ℤ → ℝ}
    (h : IsMRTLBSolution ω (ω / (1 - ω * η)) ω ω₀ dx dt R f φ)
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) :
    IsFourLevelFDSolution ω₀ (ω / (1 - ω * η)) ω dt R φ :=
  h.isFourLevelFDSolution hdx hdt

end Specializations

/-! ### 5. Verified Errata Counterexamples for Section 2 -/

section ErrataCounterexamples

/-- Counterexample showing that the printed rest-population elimination identity with source
coefficient `ω₀ * (1 - s₂ / 4)` fails on a genuine MRT-LB solution (`ω₀ = 1 / 2`,
`s₀ = s₁ = s₂ = 1`, `dx = 1`, `dt = 1`, `R = 1`), whereas the corrected coefficient
`ω₀ * (1 - s₂ / 2)` holds. -/
theorem erratum_eq2_12_counterexample :
    ∃ (s₀ s₁ s₂ ω₀ dx dt R : ℝ) (f : ℕ → ℤ → Fin 3 → ℝ) (φ : ℕ → ℤ → ℝ),
      0 < ω₀ ∧ ω₀ < 1 ∧ 0 < s₀ ∧ s₀ < 2 ∧ 0 < s₁ ∧ s₁ < 2 ∧ 0 < s₂ ∧ s₂ < 2 ∧
        0 < dx ∧ 0 < dt ∧ IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt R f φ ∧
        -f 0 0 1 + s₂ * f 0 0 1 - ω₀ * s₂ * φ 0 0 ≠
          -f 1 0 1 + ω₀ * (1 - s₂ / 4) * dt * R ∧
        -f 0 0 1 + s₂ * f 0 0 1 - ω₀ * s₂ * φ 0 0 =
          -f 1 0 1 + ω₀ * (1 - s₂ / 2) * dt * R := by
  let f₀ : ℤ → Fin 3 → ℝ := fun _ _ ↦ 0
  refine ⟨1, 1, 1, 1 / 2, 1, 1, 1,
    mrtLBOrbit 1 1 1 (1 / 2) 1 1 1 f₀,
    mrtLBOrbitPhi 1 1 1 (1 / 2) 1 1 1 f₀, ?_⟩
  have hsol := mrtLBOrbit_isMRTLBSolution 1 1 1 (1 / 2) 1 1 1 f₀
  have hcorr := hsol.center_elim_step one_ne_zero one_ne_zero 0 0
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, hsol, ?_, hcorr⟩
  intro hbad
  linarith

private lemma point_orbit_phi_zero (j : ℤ) :
    mrtLBOrbitPhi (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1 0 (fun k _ ↦ if k = 1 then 1 else 0)
      0 j = if j = 1 then 3 else 0 := by
  simp [mrtLBOrbitPhi_apply]

/-- Counterexample showing that the intermediate expression in the side-population elimination step
with `-2 * (f (n - 1) j 0 + f (n - 1) j 2)` instead of
`-2 * (f (n - 1) (j + 1) 2 + f (n - 1) (j - 1) 0)` fails at `n = 2, j = 0` on a genuine
MRT-LB solution (`ω₀ = s₀ = s₁ = s₂ = 1 / 2`, `dx = 1`, `dt = 1`, `R = 0`), while the corrected
intermediate expression and the outer equality both hold. -/
theorem erratum_eq2_18_mid_counterexample :
    ∃ (s₀ s₁ s₂ ω₀ dx dt R : ℝ) (f : ℕ → ℤ → Fin 3 → ℝ) (φ : ℕ → ℤ → ℝ),
      0 < ω₀ ∧ ω₀ < 1 ∧ 0 < s₀ ∧ s₀ < 2 ∧ 0 < s₁ ∧ s₁ < 2 ∧ 0 < s₂ ∧ s₂ < 2 ∧
        0 < dx ∧ 0 < dt ∧ IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt R f φ ∧
        f 1 1 1 + 2 * f 1 1 0 + f 1 (-1) 1 + 2 * f 1 (-1) 2 ≠
          -f 1 1 1 - f 1 (-1) 1 - 2 * (f 1 0 0 + f 1 0 2) +
            2 * φ 1 1 + 2 * φ 1 (-1) - 2 * dt * R ∧
        f 1 1 1 + 2 * f 1 1 0 + f 1 (-1) 1 + 2 * f 1 (-1) 2 =
          -f 1 1 1 - f 1 (-1) 1 - 2 * (f 1 1 2 + f 1 (-1) 0) +
            2 * φ 1 1 + 2 * φ 1 (-1) - 2 * dt * R := by
  let f₀ : ℤ → Fin 3 → ℝ := fun j _ ↦ if j = 1 then 1 else 0
  let f := mrtLBOrbit (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1 0 f₀
  let φ := mrtLBOrbitPhi (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1 0 f₀
  refine ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2, 1, 1, 0, f, φ, ?_⟩
  have hsol : IsMRTLBSolution (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1 0 f φ :=
    mrtLBOrbit_isMRTLBSolution (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1 0 f₀
  have hcorr := hsol.side_sum_elim_mid_corrected 1 0
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, hsol, ?_, by simpa using hcorr⟩
  have hcorr' := hcorr
  norm_num at hcorr'
  have h100 := hsol.update_neg one_ne_zero one_ne_zero 0 0
  have h102 := hsol.update_pos one_ne_zero one_ne_zero 0 0
  have h112 := hsol.update_pos one_ne_zero one_ne_zero 0 1
  have h1m0 := hsol.update_neg one_ne_zero one_ne_zero 0 (-1)
  have hf0 : ∀ j i, f 0 j i = if j = 1 then 1 else 0 := fun _ _ ↦ rfl
  have hφ0 : ∀ j, φ 0 j = if j = 1 then 3 else 0 := point_orbit_phi_zero
  simp only [hf0, hφ0, d1q3Weight_zero, d1q3Weight_two] at h100 h102 h112 h1m0
  norm_num at h100 h102 h112 h1m0
  intro hbad
  linarith

/-- Counterexample showing that the printed rest-population Laplacian recurrence at `n = 2, j = 0`
(with `(2 - s₁) * φ 0 0 - (2 * s₁ - 2) * φ 0 0`) fails on a genuine MRT-LB solution
(`ω₀ = s₀ = s₁ = s₂ = 1 / 2`, `dx = 1`, `dt = 1`, `R = 0`), whereas the corrected recurrence with
`(2 - s₁) * φ 1 1 + (2 * s₁ - 2) * φ 0 0` holds. -/
theorem erratum_eq2_19_counterexample :
    ∃ (s₀ s₁ s₂ ω₀ dx dt R : ℝ) (f : ℕ → ℤ → Fin 3 → ℝ) (φ : ℕ → ℤ → ℝ),
      0 < ω₀ ∧ ω₀ < 1 ∧ 0 < s₀ ∧ s₀ < 2 ∧ 0 < s₁ ∧ s₁ < 2 ∧ 0 < s₂ ∧ s₂ < 2 ∧
        0 < dx ∧ 0 < dt ∧ IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt R f φ ∧
        f 2 (-1) 1 - 2 * f 2 0 1 + f 2 1 1 ≠
          (s₁ - 1) * (f 1 (-1) 1 - 2 * f 1 0 1 + f 1 1 1) -
            2 * φ 2 0 + (2 - s₁) * φ 1 (-1) + (2 - s₁) * φ 0 0 -
            (2 * s₁ - 2) * φ 0 0 + 2 * s₁ * dt * R ∧
        f 2 (-1) 1 - 2 * f 2 0 1 + f 2 1 1 =
          (s₁ - 1) * (f 1 (-1) 1 - 2 * f 1 0 1 + f 1 1 1) -
            2 * φ 2 0 + (2 - s₁) * φ 1 (-1) + (2 - s₁) * φ 1 1 +
            (2 * s₁ - 2) * φ 0 0 + 2 * s₁ * dt * R := by
  let f₀ : ℤ → Fin 3 → ℝ := fun j _ ↦ if j = 1 then 1 else 0
  let f := mrtLBOrbit (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1 0 f₀
  let φ := mrtLBOrbitPhi (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1 0 f₀
  refine ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2, 1, 1, 0, f, φ, ?_⟩
  have hsol : IsMRTLBSolution (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1 0 f φ :=
    mrtLBOrbit_isMRTLBSolution (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1 0 f₀
  have hcorr := hsol.center_laplacian_recurrence one_ne_zero one_ne_zero (n := 2) (by decide) 0
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, hsol, ?_, hcorr⟩
  have hcorr' := hcorr
  norm_num at hcorr'
  have h110 := hsol.update_neg one_ne_zero one_ne_zero 0 1
  have h111 := hsol.update_zero one_ne_zero one_ne_zero 0 1
  have h112 := hsol.update_pos one_ne_zero one_ne_zero 0 1
  have hφ11 := hsol.macroscopic_eq 1 1
  rw [Fin.sum_univ_three] at hφ11
  have hf0 : ∀ j i, f 0 j i = if j = 1 then 1 else 0 := fun _ _ ↦ rfl
  have hφ0 : ∀ j, φ 0 j = if j = 1 then 3 else 0 := point_orbit_phi_zero
  simp only [hf0, hφ0, d1q3Weight_zero, d1q3Weight_two] at h110 h111 h112
  norm_num at h110 h111 h112 hφ11
  have hφ00 : φ 0 0 = 0 := hφ0 0
  intro hbad
  linarith

end ErrataCounterexamples

end Papers.arxiv_2012_10678
