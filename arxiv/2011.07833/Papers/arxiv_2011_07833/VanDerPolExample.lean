module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Meichen Guo, Claudio De Persis, Pietro
Tesi, "Data-driven stabilization of nonlinear polynomial systems with noisy data",
arXiv:2011.07833v6, https://arxiv.org/abs/2011.07833. Original paper copyright (c) 2020 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_07833.SystemModel
public import Papers.arxiv_2011_07833.NoisyStabilizationI
public import Papers.arxiv_2011_07833.NoisyStabilizationII

/-!
# Section IV Van der Pol Oscillator Model, Factorization Witness, and Joint Non-Vacuity Witnesses

This module formalizes Section IV (lines 827–956) of
Meichen Guo, Claudio De Persis, and Pietro Tesi,
*Data-driven stabilization of nonlinear polynomial systems with noisy data* (`arXiv:2011.07833v6`,
`Bx_stabilization_v6.tex`) and provides explicit, algebraically
verified non-degenerate witness systems demonstrating joint hypothesis satisfiability and global
asymptotic stabilization for Theorem 1 (`noisyAsymptoticStabilizationI`), Theorem 2
(`noisyAsymptoticStabilizationII`), and Corollary 1 (`noisyAsymptoticStabilizationIII`):

1. **Controlled Van der Pol oscillator (Eq. (25), lines 832–844)**: `vdpDynamics`,
   the degree `1`–`3` monomial basis `vdpZ`, reduced basis `vdpZHat`, the printed `9 × 2`
   factorization matrix `vdpHPrinted`, its corrected form `vdpHCorrected`, system matrices
   `vdpA`, `vdpB`, `vdpW`, exact open-loop equivalence `vdpOpenLoopField_eq_vdpDynamics`, and
   the counterexample `vdpHPrinted_mulVec_vdpZHat_ne_vdpZ` showing that entry `(9,2)` of `H(x)` in
   lines 840–843 (`x_2` instead of `x_2^2`) yields `x_2^2` rather than `x_2^3` as the ninth
   monomial.
2. **Joint non-vacuity and concrete stabilization witnesses**: an explicit `n = 2, p = 2, N = 3,
   q = 1, m = 1, T = 4` noisy nonlinear polynomial control system (`witnessA`, `witnessB`,
   `witnessW`, `witnessZ`, `witnessH`, `witnessD₀`, `witnessRD`, `witnessP`, `witnessY`,
   `witnessK`) with nonzero process noise `D₀ ≠ 0`, state-dependent input polynomial matrix
   `W(x) = [1 + x_1^2]`, and `N = 3 > p = 2` reduced basis, together with complete proofs of
   all SOS matrix and Lyapunov hypotheses for Theorem 1, Theorem 2, and Corollary 1.

## Main declarations

- `vdpDynamics`, `vdpZ`, `vdpZHat`, `vdpHPrinted`, `vdpHCorrected`, `vdpA`, `vdpB`, `vdpW`.
- `vdpZHat_zero`, `vdpZHat_rad`, `vdpZ_eq_vdpHCorrected_mulVec_vdpZHat`,
  `vdpHPrinted_mulVec_vdpZHat_eight`, `vdpHPrinted_mulVec_vdpZHat_ne_vdpZ`,
  `vdpOpenLoopField_eq_vdpDynamics`, `vdpOpenLoopField_printed_eq_vdpDynamics`.
- `witnessZ`, `witnessH`, `witnessA`, `witnessB`, `witnessW`, `witnessZ₀`, `witnessU₀`,
  `witnessUBar₀`, `witnessD₀`, `witnessRD`, `witnessX₁`, `witnessP`, `witnessY`, `witnessK`,
  `witnessEps₁`, `witnessEps₁_pos`, `witnessSOS_I`, `witnessSOS_II`,
  `witness_theoremI_stabilizes`, `witness_theoremII_stabilizes`, `witness_corollaryI_stabilizes`.

## Source correspondence

- `Bx_stabilization_v6.tex`, Section IV (lines 827–956):
  - Eq. (25) (lines 833–835) and `Z(x), \hat{Z}(x), H(x)` (lines 838–844):
    `vdpDynamics`, `vdpZ`, `vdpZHat`, `vdpHPrinted`, `vdpHCorrected`, `vdpA`, `vdpB`, `vdpW`,
    `vdpZ_eq_vdpHCorrected_mulVec_vdpZHat`, `vdpOpenLoopField_eq_vdpDynamics`.
  - Note on `H(x)` entry `(9, 2)` (lines 840–843): `vdpHPrinted *ᵥ vdpZHat` has ninth entry
    `x_2^2 ≠ x_2^3` (`vdpHPrinted_mulVec_vdpZHat_ne_vdpZ`); see `README.md`, Formalization Note 1.
-/

@[expose] public section

namespace Papers.arxiv_2011_07833

open Filter Matrix ODE Optimization.SumOfSquares Set Topology
open scoped Matrix

/-! ## 1. Section IV Controlled Van der Pol Oscillator and `H(x)` Factorization Witness -/

section VanDerPolModel

/-- Controlled Van der Pol oscillator dynamics Eq. (25) (lines 833–835):
`\dot{x}_1 = x_2`, `\dot{x}_2 = -x_1 + (1 - x_1^2) x_2 + u`. -/
noncomputable def vdpDynamics (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x.ofLp 1, -x.ofLp 0 + (1 - (x.ofLp 0) ^ 2) * x.ofLp 1 + u]

/-- Monomial vector `Z(x)` of degrees `1` to `3` in `x = (x_1, x_2)` (line 838). -/
noncomputable def vdpZ : Fin 9 → MvPolynomial (Fin 2) ℝ :=
  ![MvPolynomial.X 0,
    MvPolynomial.X 1,
    MvPolynomial.X 0 * MvPolynomial.X 1,
    MvPolynomial.X 0 ^ 2,
    MvPolynomial.X 1 ^ 2,
    MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1,
    MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2,
    MvPolynomial.X 0 ^ 3,
    MvPolynomial.X 1 ^ 3]

/-- Reduced state basis `\hat{Z}(x) = [x_1, x_2]ᵀ` (line 838). -/
noncomputable def vdpZHat : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![MvPolynomial.X 0, MvPolynomial.X 1]

/-- Polynomial matrix `H(x)` literally printed in lines 840–843 of `Bx_stabilization_v6.tex`,
whose `(9, 2)` entry is printed as `x_2` rather than `x_2^2`. -/
noncomputable def vdpHPrinted : Matrix (Fin 9) (Fin 2) (MvPolynomial (Fin 2) ℝ) :=
  Matrix.of
    ![![1, 0],
      ![0, 1],
      ![MvPolynomial.X 1, 0],
      ![MvPolynomial.X 0, 0],
      ![0, MvPolynomial.X 1],
      ![MvPolynomial.X 0 * MvPolynomial.X 1, 0],
      ![0, MvPolynomial.X 0 * MvPolynomial.X 1],
      ![MvPolynomial.X 0 ^ 2, 0],
      ![0, MvPolynomial.X 1]]

/-- Corrected `9 × 2` polynomial matrix `H(x)` with `(9, 2)` entry `x_2^2`, satisfying
`vdpZ = vdpHCorrected *ᵥ vdpZHat`. -/
noncomputable def vdpHCorrected : Matrix (Fin 9) (Fin 2) (MvPolynomial (Fin 2) ℝ) :=
  Matrix.of
    ![![1, 0],
      ![0, 1],
      ![MvPolynomial.X 1, 0],
      ![MvPolynomial.X 0, 0],
      ![0, MvPolynomial.X 1],
      ![MvPolynomial.X 0 * MvPolynomial.X 1, 0],
      ![0, MvPolynomial.X 0 * MvPolynomial.X 1],
      ![MvPolynomial.X 0 ^ 2, 0],
      ![0, MvPolynomial.X 1 ^ 2]]

/-- Drift matrix `A ∈ ℝ^{2 × 9}` representing the Van der Pol open-loop drift
`[x_2, -x_1 + x_2 - x_1^2 x_2]ᵀ` on `vdpZ`. -/
def vdpA : Matrix (Fin 2) (Fin 9) ℝ :=
  Matrix.of
    ![![0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![-1, 1, 0, 0, 0, -1, 0, 0, 0]]

/-- Input matrix `B = [0, 1]ᵀ ∈ ℝ^{2 × 1}` for Eq. (25). -/
def vdpB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![0], ![1]]

/-- Constant scalar input polynomial matrix `W(x) = [1]` for Eq. (25). -/
noncomputable def vdpW : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 2) ℝ) := 1

private theorem vdpZHat_eq_X (i : Fin 2) :
    vdpZHat i = MvPolynomial.X (Fin.castLE (le_refl 2) i) := by
  fin_cases i <;> rfl

/-- `\hat{Z}(x) = [x_1, x_2]ᵀ = 0 ↔ x = 0`. -/
theorem vdpZHat_zero (x : EuclideanSpace ℝ (Fin 2)) :
    polyEvalVec vdpZHat x = 0 ↔ x = 0 :=
  polyEvalVec_eq_zero_iff_of_castLE (le_refl 2)
    (by ext i; fin_cases i <;> simp [vdpZHat, polyEvalVec_apply]) vdpZHat_eq_X x

/-- Radial unboundedness of `\hat{Z}(x) = [x_1, x_2]ᵀ`. -/
theorem vdpZHat_rad :
    Filter.Tendsto
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖WithLp.toLp 2 (polyEvalVec vdpZHat x)‖)
      (Filter.cocompact _) Filter.atTop :=
  tendsto_norm_toLp_polyEvalVec_cocompact_of_castLE (le_refl 2) vdpZHat_eq_X

/-- The corrected matrix `vdpHCorrected` satisfies `Z(x) = H(x) \hat{Z}(x)` identically. -/
theorem vdpZ_eq_vdpHCorrected_mulVec_vdpZHat :
    vdpZ = vdpHCorrected *ᵥ vdpZHat := by
  apply funext
  intro i
  fin_cases i <;>
    simp [vdpZ, vdpHCorrected, vdpZHat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

/-- Erratum witness (Section IV, lines 840–843): multiplying the printed `H(x)` by
`\hat{Z}(x) = [x_1, x_2]ᵀ` produces `x_2^2` in row `9` (`Fin 8`) instead of `x_2^3`. -/
theorem vdpHPrinted_mulVec_vdpZHat_eight :
    (vdpHPrinted *ᵥ vdpZHat) 8 = MvPolynomial.X 1 ^ 2 := by
  simp [vdpHPrinted, vdpZHat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Counterexample showing `vdpHPrinted *ᵥ vdpZHat ≠ vdpZ` (at `(x_1, x_2) = (0, 2)`, the
ninth component evaluates to `4 ≠ 8`). -/
theorem vdpHPrinted_mulVec_vdpZHat_ne_vdpZ :
    vdpHPrinted *ᵥ vdpZHat ≠ vdpZ := by
  intro h
  have h8 := congrArg (MvPolynomial.eval (![0, 2] : Fin 2 → ℝ)) (congrFun h 8)
  rw [vdpHPrinted_mulVec_vdpZHat_eight] at h8
  simp [vdpZ] at h8

/-- Exact representation of the controlled Van der Pol oscillator Eq. (25) in the
polynomial framework `polyOpenLoopField vdpA vdpB vdpZ vdpW`. -/
theorem vdpOpenLoopField_eq_vdpDynamics
    (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    polyOpenLoopField vdpA vdpB vdpZ vdpW x u = vdpDynamics x (u.ofLp 0) := by
  ext i
  fin_cases i
  · simp [polyOpenLoopField_ofLp, vdpDynamics, vdpA, vdpB, vdpZ, vdpW, polyEvalVec_apply,
      dotProduct, Fin.sum_univ_succ]
  · simp [polyOpenLoopField_ofLp, vdpDynamics, vdpA, vdpB, vdpZ, vdpW, polyEvalVec_apply,
      dotProduct, Fin.sum_univ_succ]
    ring

/-- Even with `vdpHPrinted *ᵥ vdpZHat`, the open-loop dynamics matches Eq. (25)
because the ninth column of `vdpA` is zero. -/
theorem vdpOpenLoopField_printed_eq_vdpDynamics
    (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    polyOpenLoopField vdpA vdpB (vdpHPrinted *ᵥ vdpZHat) vdpW x u =
      vdpDynamics x (u.ofLp 0) := by
  ext i
  fin_cases i
  · simp [polyOpenLoopField_ofLp, vdpDynamics, vdpA, vdpB, vdpHPrinted, vdpZHat, vdpW,
      polyEvalVec_apply, dotProduct, Fin.sum_univ_succ]
  · simp [polyOpenLoopField_ofLp, vdpDynamics, vdpA, vdpB, vdpHPrinted, vdpZHat, vdpW,
      polyEvalVec_apply, dotProduct, Fin.sum_univ_succ]
    ring

end VanDerPolModel

/-! ## 2. Joint Non-Vacuity & Concrete Stabilization Witnesses (Theorems 1–2 & Corollary 1) -/

section JointNonVacuityWitness

/-- Reduced-basis polynomial vector `Z(x) = [x_1, x_2, 0]ᵀ` (`N = 3 > p = 2`) for the concrete
noisy polynomial stabilization witness. -/
noncomputable def witnessZ : Fin 3 → MvPolynomial (Fin 2) ℝ :=
  ![MvPolynomial.X 0, MvPolynomial.X 1, 0]

/-- `3 × 2` factor matrix `H(x)` satisfying `witnessZ = witnessH *ᵥ vdpZHat`. -/
noncomputable def witnessH : Matrix (Fin 3) (Fin 2) (MvPolynomial (Fin 2) ℝ) :=
  Matrix.of ![![1, 0], ![0, 1], ![0, 0]]

/-- Drift matrix `A ∈ ℝ^{2 × 3}` for the concrete witness system. -/
def witnessA : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![-3, 1, 0], ![-1, -3, 0]]

/-- Input matrix `B = [0, 1]ᵀ ∈ ℝ^{2 × 1}` for the concrete witness system. -/
def witnessB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![0], ![1]]

/-- State-dependent nonlinear input polynomial matrix `W(x) = [1 + x_1^2]` (`q = 1, m = 1`). -/
noncomputable def witnessW : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 2) ℝ) :=
  Matrix.of ![![1 + MvPolynomial.X 0 ^ 2]]

/-- Sampled regressor matrix `Z₀ ∈ ℝ^{3 × 4}` (`N = 3, T = 4`). -/
def witnessZ₀ : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of
    ![![1, 0, 0, 0],
      ![0, 1, 0, 0],
      ![0, 0, 1, 0]]

/-- Sampled input matrix `U₀ ∈ ℝ^{1 × 4}`. -/
def witnessU₀ : Matrix (Fin 1) (Fin 4) ℝ := 0

/-- Sampled input-regressor matrix `\overline{U}₀ ∈ ℝ^{1 × 4}`. -/
def witnessUBar₀ : Matrix (Fin 1) (Fin 4) ℝ := 0

/-- Nonzero process noise matrix `D₀ ∈ ℝ^{2 × 4}` (`‖D₀‖ > 0`). -/
noncomputable def witnessD₀ : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of
    ![![1 / 4, 0, 0, 0],
      ![0, 1 / 4, 0, 0]]

/-- Noise bound matrix `R_D ∈ ℝ^{2 × 4}` satisfying `D₀ D₀ᵀ ⪯ R_D R_Dᵀ`. -/
noncomputable def witnessRD : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of
    ![![1 / 2, 0, 0, 0],
      ![0, 1 / 2, 0, 0]]

/-- Sampled next-state matrix `X₁ = A Z₀ + B \overline{U}₀ + D₀ ∈ ℝ^{2 × 4}`. -/
noncomputable def witnessX₁ : Matrix (Fin 2) (Fin 4) ℝ :=
  witnessA * witnessZ₀ + witnessB * witnessUBar₀ + witnessD₀

/-- Symmetric positive definite Lyapunov inverse matrix `P = (1/4) I_2 ≻ 0`. -/
noncomputable def witnessP : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 4 : ℝ) • 1

/-- Decision matrix `Y(x) ∈ \mathcal{P}^{4 × 2}` satisfying `Z₀ Y(x) = H(x) P`. -/
noncomputable def witnessY : Matrix (Fin 4) (Fin 2) (MvPolynomial (Fin 2) ℝ) :=
  Matrix.of
    ![![MvPolynomial.C (1 / 4 : ℝ), 0],
      ![0, MvPolynomial.C (1 / 4 : ℝ)],
      ![0, 0],
      ![0, 0]]

/-- Direct controller decision matrix `K(x) = U₀ Y(x) ∈ \mathcal{P}^{1 × 2}` for Corollary 1. -/
noncomputable def witnessK : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin 2) ℝ) := 0

/-- Positive scalar SOS polynomial `ε₁(x) = 1 / 16`. -/
noncomputable def witnessEps₁ : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C (1 / 16 : ℝ)

/-- Verification of `witnessZ = witnessH *ᵥ vdpZHat`. -/
theorem witnessZ_eq_mulVec : witnessZ = witnessH *ᵥ vdpZHat := by
  ext i
  fin_cases i <;>
    simp [witnessZ, witnessH, vdpZHat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Positive definiteness of `witnessP = (1 / 4) I_2`. -/
theorem witnessP_posDef : witnessP.PosDef := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  simpa [witnessP] using h1.smul (by norm_num : (0 : ℝ) < 1 / 4)

/-- Verification of the linear data-basis matching condition `Z₀ Y(x) = H(x) P`. -/
theorem witnessZY_eq : constPolyMat witnessZ₀ * witnessY = witnessH * constPolyMat witnessP := by
  rw [witnessP, constPolyMat_smul, constPolyMat_one]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [constPolyMat_apply, witnessZ₀, witnessY, witnessH, Matrix.mul_apply,
      Fin.sum_univ_four, Fin.sum_univ_two, MvPolynomial.smul_eq_C_mul]

/-- Verification of Assumption 1 (`D₀ D₀ᵀ ⪯ R_D R_Dᵀ`) for the nonzero noise witness. -/
theorem witnessAssumpD : (witnessRD * witnessRDᵀ - witnessD₀ * witnessD₀ᵀ).PosSemidef := by
  have heq :
      witnessRD * witnessRDᵀ - witnessD₀ * witnessD₀ᵀ =
        (3 / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, witnessRD, witnessD₀, Matrix.of_apply, Fin.sum_univ_four, smul_eq_mul] <;>
      norm_num
  rw [heq]
  exact Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 3 / 16)

/-- Verification of Assumption 2 (`B Bᵀ ⪯ R_B R_Bᵀ` with `R_B = B`). -/
theorem witnessAssumpB : (witnessB * witnessBᵀ - witnessB * witnessBᵀ).PosSemidef := by
  rw [sub_self]
  exact Matrix.PosSemidef.zero

/-- Sum-of-squares certificate for `witnessEps₁ = 1 / 16`. -/
theorem witnessEps₁_isSumSq : IsSumSq witnessEps₁ := by
  let c : MvPolynomial (Fin 2) ℝ := MvPolynomial.C (1 / 4 : ℝ)
  have hsq : IsSumSq (c ^ 2) := by
    convert IsSumSq.sum_sq ({0} : Finset (Fin 1)) (fun _ ↦ c)
    simp
  have heq : witnessEps₁ = c ^ 2 := by
    rw [witnessEps₁]
    dsimp [c]
    rw [← map_pow]
    norm_num
  rwa [heq]

/-- Strict positivity of `witnessEps₁` on `ℝ² \ {0}`. -/
theorem witnessEps₁_pos (x : EuclideanSpace ℝ (Fin 2)) (_ : x ≠ 0) :
    0 < MvPolynomial.eval x.ofLp witnessEps₁ := by
  simp [witnessEps₁]

private theorem isSOSMatrix_const_of_transpose_mul {σ ι κ : Type*} [Fintype ι]
    (R : Matrix ι κ ℝ) :
    IsSOSMatrix (constPolyMat (σ := σ) (Rᵀ * R)) := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, constPolyMat (σ := σ) (R.submatrix e id), ?_⟩
  apply Matrix.ext
  intro i j
  simp only [constPolyMat_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, id_eq, map_sum, map_mul]
  exact (Equiv.sum_comp e fun k => MvPolynomial.C (R k i) * MvPolynomial.C (R k j)).symm

private theorem fromBlocks_eq_of_blocks {m₁ m₂ n₁ n₂ α : Type*}
    {A₁₁ B₁₁ : Matrix m₁ n₁ α} {A₁₂ B₁₂ : Matrix m₁ n₂ α}
    {A₂₁ B₂₁ : Matrix m₂ n₁ α} {A₂₂ B₂₂ : Matrix m₂ n₂ α}
    (h₁₁ : A₁₁ = B₁₁) (h₁₂ : A₁₂ = B₁₂) (h₂₁ : A₂₁ = B₂₁) (h₂₂ : A₂₂ = B₂₂) :
    Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ = Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ := by
  rw [h₁₁, h₁₂, h₂₁, h₂₂]

private theorem transpose_fromBlocks_mul_fromBlocks_zero {m₁ m₂ n₁ n₂ α : Type*}
    [Fintype m₁] [Fintype m₂] [NonUnitalNonAssocSemiring α]
    (L₁₁ : Matrix m₁ n₁ α) (L₂₁ : Matrix m₂ n₁ α) (L₂₂ : Matrix m₂ n₂ α) :
    (Matrix.fromBlocks L₁₁ (0 : Matrix m₁ n₂ α) L₂₁ L₂₂)ᵀ *
      Matrix.fromBlocks L₁₁ (0 : Matrix m₁ n₂ α) L₂₁ L₂₂ =
      Matrix.fromBlocks
        (L₁₁ᵀ * L₁₁ + L₂₁ᵀ * L₂₁)
        (L₂₁ᵀ * L₂₂)
        (L₂₂ᵀ * L₂₁)
        (L₂₂ᵀ * L₂₂) := by
  ext (i | i) (j | j) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- SOS matrix certificate for Theorem 1 (`noisyAsymptoticStabilizationI`) on the concrete
nonlinear witness system (`ε₂ = 1 / 16`). -/
theorem witnessSOS_I :
    IsSOSMatrix
      (Matrix.fromBlocks
        (upsilonE vdpZHat witnessX₁ (Matrix.fromCols witnessB witnessRD) witnessY (1 / 16) -
          witnessEps₁ • 1)
        (witnessYᵀ * (augmentedInputDataUHat₀ witnessU₀ witnessUBar₀ witnessW)ᵀ)
        (augmentedInputDataUHat₀ witnessU₀ witnessUBar₀ witnessW * witnessY)
        ((1 / 16 : ℝ) • 1)) := by
  let L₁₁ : Matrix (Fin 8) (Fin 2) ℝ :=
    Matrix.of
      ![![4 / 8, 0],
        ![1 / 8, 0],
        ![1 / 8, 0],
        ![1 / 8, 0],
        ![0, 3 / 8],
        ![0, 2 / 8],
        ![0, 1 / 8],
        ![0, 1 / 8]]
  let L₂₁ : Matrix (Fin 1 ⊕ Fin 4) (Fin 2) ℝ :=
    Matrix.fromRows 0 (Matrix.of ![![1, 0], ![0, 1], ![0, 0], ![0, 0]])
  let L₂₂ : Matrix (Fin 1 ⊕ Fin 4) (Fin 1 ⊕ Fin 4) ℝ := (1 / 4 : ℝ) • 1
  let L : Matrix (Fin 8 ⊕ (Fin 1 ⊕ Fin 4)) (Fin 2 ⊕ (Fin 1 ⊕ Fin 4)) ℝ :=
    Matrix.fromBlocks L₁₁ 0 L₂₁ L₂₂
  have h₁₁ :
      upsilonE vdpZHat witnessX₁ (Matrix.fromCols witnessB witnessRD) witnessY (1 / 16) -
        witnessEps₁ • 1 =
      constPolyMat (σ := Fin 2) (L₁₁ᵀ * L₁₁ + L₂₁ᵀ * L₂₁) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
    · conv_lhs =>
        simp [upsilonE_def, witnessX₁, witnessA, witnessZ₀, witnessB, witnessUBar₀,
          witnessD₀, witnessRD, witnessY, witnessEps₁, polyJacobian_apply, vdpZHat,
          constPolyMat_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four]
      conv_rhs =>
        simp [L₁₁, L₂₁, constPolyMat_apply, Matrix.mul_apply, Fintype.sum_sum_type,
          Fin.sum_univ_four, Fin.sum_univ_eight]
      first
      | done
      | exact (by
          simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← MvPolynomial.C_1,
            ← map_mul, ← map_add, ← map_sub, ← map_neg]
          exact congrArg MvPolynomial.C (by norm_num))
  have h₁₂ :
      witnessYᵀ * (augmentedInputDataUHat₀ witnessU₀ witnessUBar₀ witnessW)ᵀ =
        constPolyMat (σ := Fin 2) (L₂₁ᵀ * L₂₂) := by
    apply Matrix.ext
    rintro i (j | j) <;>
      fin_cases i <;> fin_cases j <;>
    · conv_lhs =>
        simp [augmentedInputDataUHat₀_def, witnessU₀, witnessUBar₀, witnessW, witnessY,
          constPolyMat_apply, Matrix.mul_apply, Fin.sum_univ_four]
      conv_rhs =>
        simp [L₂₁, L₂₂, constPolyMat_apply]
  have h₂₁ :
      augmentedInputDataUHat₀ witnessU₀ witnessUBar₀ witnessW * witnessY =
        constPolyMat (σ := Fin 2) (L₂₂ᵀ * L₂₁) := by
    apply Matrix.ext
    rintro (i | i) j <;>
      fin_cases i <;> fin_cases j <;>
    · conv_lhs =>
        simp [augmentedInputDataUHat₀_def, witnessU₀, witnessUBar₀, witnessW, witnessY,
          constPolyMat_apply, Matrix.mul_apply, Fin.sum_univ_four]
      conv_rhs =>
        simp [L₂₁, L₂₂, constPolyMat_apply]
  have h₂₂ :
      ((1 / 16 : ℝ) • 1 : Matrix (Fin 1 ⊕ Fin 4) (Fin 1 ⊕ Fin 4) (MvPolynomial (Fin 2) ℝ)) =
        constPolyMat (σ := Fin 2) (L₂₂ᵀ * L₂₂) := by
    apply Matrix.ext
    rintro (i | i) (j | j) <;>
      fin_cases i <;> fin_cases j <;>
    · conv_lhs => simp
      conv_rhs => simp [L₂₂, constPolyMat_apply]
      first
      | done
      | exact (by
          simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← MvPolynomial.C_1, ← map_mul]
          exact congrArg MvPolynomial.C (by norm_num))
  have hEq :
      Matrix.fromBlocks
        (upsilonE vdpZHat witnessX₁ (Matrix.fromCols witnessB witnessRD) witnessY (1 / 16) -
          witnessEps₁ • 1)
        (witnessYᵀ * (augmentedInputDataUHat₀ witnessU₀ witnessUBar₀ witnessW)ᵀ)
        (augmentedInputDataUHat₀ witnessU₀ witnessUBar₀ witnessW * witnessY)
        ((1 / 16 : ℝ) • 1) = constPolyMat (σ := Fin 2) (Lᵀ * L) := by
    dsimp [L]
    rw [transpose_fromBlocks_mul_fromBlocks_zero, constPolyMat_fromBlocks]
    exact fromBlocks_eq_of_blocks h₁₁ h₁₂ h₂₁ h₂₂
  rw [hEq]
  exact isSOSMatrix_const_of_transpose_mul (σ := Fin 2) L

/-- SOS matrix certificate for Theorem 2 (`noisyAsymptoticStabilizationII`) on the concrete
nonlinear witness system (`ε₂ = C (1 / 16)`). -/
theorem witnessSOS_II :
    IsSOSMatrix
      (Matrix.fromBlocks
        (upsilonD vdpZHat witnessX₁ witnessRD (MvPolynomial.C (1 / 16 : ℝ)) - witnessEps₁ • 1)
        (-(regressorW₀ witnessU₀ witnessZ₀ witnessW * witnessY)ᵀ -
          (MvPolynomial.C (1 / 16 : ℝ) : MvPolynomial (Fin 2) ℝ) •
            (polyJacobian vdpZHat *
              constPolyMat (witnessX₁ * (dataRegressorWBar₀ witnessUBar₀ witnessZ₀)ᵀ)))
        (-(regressorW₀ witnessU₀ witnessZ₀ witnessW * witnessY) -
          (MvPolynomial.C (1 / 16 : ℝ) : MvPolynomial (Fin 2) ℝ) •
            (constPolyMat (dataRegressorWBar₀ witnessUBar₀ witnessZ₀ * witnessX₁ᵀ) *
              (polyJacobian vdpZHat)ᵀ))
        ((MvPolynomial.C (1 / 16 : ℝ) : MvPolynomial (Fin 2) ℝ) •
          constPolyMat
            (dataRegressorWBar₀ witnessUBar₀ witnessZ₀ *
              (dataRegressorWBar₀ witnessUBar₀ witnessZ₀)ᵀ))) := by
  let L₁₁ : Matrix (Fin 8) (Fin 2) ℝ :=
    Matrix.of
      ![![8 / 16, 0],
        ![2 / 16, 0],
        ![2 / 16, 0],
        ![2 / 16, 0],
        ![0, 8 / 16],
        ![0, 2 / 16],
        ![0, 2 / 16],
        ![0, 2 / 16]]
  let L₂₁ : Matrix (Fin 1 ⊕ Fin 3) (Fin 2) ℝ :=
    Matrix.fromRows
      0
      (Matrix.of
        ![![-5 / 16, 1 / 4],
          ![-1 / 4, -5 / 16],
          ![0, 0]])
  let L₂₂ : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
    Matrix.fromBlocks 0 0 0 ((1 / 4 : ℝ) • 1)
  let L : Matrix (Fin 8 ⊕ (Fin 1 ⊕ Fin 3)) (Fin 2 ⊕ (Fin 1 ⊕ Fin 3)) ℝ :=
    Matrix.fromBlocks L₁₁ 0 L₂₁ L₂₂
  have h₁₁ :
      upsilonD vdpZHat witnessX₁ witnessRD (MvPolynomial.C (1 / 16 : ℝ)) - witnessEps₁ • 1 =
        constPolyMat (σ := Fin 2) (L₁₁ᵀ * L₁₁ + L₂₁ᵀ * L₂₁) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
    · conv_lhs =>
        simp [upsilonD_def, witnessX₁, witnessA, witnessZ₀, witnessB, witnessUBar₀,
          witnessD₀, witnessRD, witnessEps₁, polyJacobian_apply, vdpZHat, constPolyMat_apply,
          Matrix.mul_apply, Matrix.vecMul, Matrix.vecHead, Matrix.vecTail,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.succ_zero_eq_one,
          Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four]
      conv_rhs =>
        simp [L₁₁, L₂₁, constPolyMat_apply, Matrix.mul_apply, Fintype.sum_sum_type,
          Fin.sum_univ_three, Fin.sum_univ_eight]
      first
      | exact (by
          simp only [← MvPolynomial.C_1, ← map_mul, ← map_add, ← map_sub, ← map_neg]
          exact congrArg MvPolynomial.C (by norm_num))
      | exact (by
          simp only [← MvPolynomial.C_0, ← map_mul, ← map_add]
          exact congrArg MvPolynomial.C (by norm_num))
  have h₁₂ :
      -(regressorW₀ witnessU₀ witnessZ₀ witnessW * witnessY)ᵀ -
        (MvPolynomial.C (1 / 16 : ℝ) : MvPolynomial (Fin 2) ℝ) •
          (polyJacobian vdpZHat *
            constPolyMat (witnessX₁ * (dataRegressorWBar₀ witnessUBar₀ witnessZ₀)ᵀ)) =
        constPolyMat (σ := Fin 2) (L₂₁ᵀ * L₂₂) := by
    apply Matrix.ext
    rintro i (j | j) <;>
      fin_cases i <;> fin_cases j <;>
    · conv_lhs =>
        simp [regressorW₀_def, dataRegressorWBar₀_def, witnessX₁, witnessA, witnessZ₀,
          witnessB, witnessUBar₀, witnessU₀, witnessD₀, witnessW, witnessY, polyJacobian_apply,
          vdpZHat, constPolyMat_apply, Matrix.mul_apply, Matrix.vecMul, Matrix.vecHead,
          Matrix.vecTail, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.sum_sum_type,
          Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four]
      conv_rhs =>
        simp [L₂₁, L₂₂, constPolyMat_apply, Matrix.mul_apply, Fintype.sum_sum_type,
          Fin.sum_univ_three]
      first
      | done
      | exact (by
          simp only [← map_mul, ← map_add, ← map_sub, ← map_neg]
          exact congrArg MvPolynomial.C (by norm_num))
  have h₂₁ :
      -(regressorW₀ witnessU₀ witnessZ₀ witnessW * witnessY) -
        (MvPolynomial.C (1 / 16 : ℝ) : MvPolynomial (Fin 2) ℝ) •
          (constPolyMat (dataRegressorWBar₀ witnessUBar₀ witnessZ₀ * witnessX₁ᵀ) *
            (polyJacobian vdpZHat)ᵀ) =
        constPolyMat (σ := Fin 2) (L₂₂ᵀ * L₂₁) := by
    apply Matrix.ext
    rintro (i | i) j <;>
      fin_cases i <;> fin_cases j <;>
    · conv_lhs =>
        simp [regressorW₀_def, dataRegressorWBar₀_def, witnessX₁, witnessA, witnessZ₀,
          witnessB, witnessUBar₀, witnessU₀, witnessD₀, witnessW, witnessY, polyJacobian_apply,
          vdpZHat, constPolyMat_apply, Matrix.mul_apply, Matrix.vecMul, Matrix.vecHead,
          Matrix.vecTail, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.sum_sum_type,
          Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four]
      conv_rhs =>
        simp [L₂₁, L₂₂, constPolyMat_apply, Matrix.mul_apply, Fintype.sum_sum_type,
          Fin.sum_univ_three]
      first
      | done
      | exact (by
          simp only [← map_mul, ← map_add, ← map_sub, ← map_neg]
          exact congrArg MvPolynomial.C (by norm_num))
  have h₂₂ :
      (MvPolynomial.C (1 / 16 : ℝ) : MvPolynomial (Fin 2) ℝ) •
        constPolyMat
          (dataRegressorWBar₀ witnessUBar₀ witnessZ₀ *
            (dataRegressorWBar₀ witnessUBar₀ witnessZ₀)ᵀ) =
        constPolyMat (σ := Fin 2) (L₂₂ᵀ * L₂₂) := by
    apply Matrix.ext
    rintro (i | i) (j | j) <;>
      fin_cases i <;> fin_cases j <;>
    · conv_lhs =>
        simp [dataRegressorWBar₀_def, witnessUBar₀, witnessZ₀, constPolyMat_apply,
          Matrix.mul_apply, Matrix.vecMul, Fintype.sum_sum_type, Fin.sum_univ_three,
          Fin.sum_univ_four]
      conv_rhs =>
        simp [L₂₂, constPolyMat_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three]
      first
      | done
      | exact (by
          simp only [← map_mul]
          exact congrArg MvPolynomial.C (by norm_num))
  have hEq :
      Matrix.fromBlocks
        (upsilonD vdpZHat witnessX₁ witnessRD (MvPolynomial.C (1 / 16 : ℝ)) - witnessEps₁ • 1)
        (-(regressorW₀ witnessU₀ witnessZ₀ witnessW * witnessY)ᵀ -
          (MvPolynomial.C (1 / 16 : ℝ) : MvPolynomial (Fin 2) ℝ) •
            (polyJacobian vdpZHat *
              constPolyMat (witnessX₁ * (dataRegressorWBar₀ witnessUBar₀ witnessZ₀)ᵀ)))
        (-(regressorW₀ witnessU₀ witnessZ₀ witnessW * witnessY) -
          (MvPolynomial.C (1 / 16 : ℝ) : MvPolynomial (Fin 2) ℝ) •
            (constPolyMat (dataRegressorWBar₀ witnessUBar₀ witnessZ₀ * witnessX₁ᵀ) *
              (polyJacobian vdpZHat)ᵀ))
        ((MvPolynomial.C (1 / 16 : ℝ) : MvPolynomial (Fin 2) ℝ) •
          constPolyMat
            (dataRegressorWBar₀ witnessUBar₀ witnessZ₀ *
              (dataRegressorWBar₀ witnessUBar₀ witnessZ₀)ᵀ)) =
      constPolyMat (σ := Fin 2) (Lᵀ * L) := by
    dsimp [L]
    rw [transpose_fromBlocks_mul_fromBlocks_zero, constPolyMat_fromBlocks]
    exact fromBlocks_eq_of_blocks h₁₁ h₁₂ h₂₁ h₂₂
  rw [hEq]
  exact isSOSMatrix_const_of_transpose_mul (σ := Fin 2) L

/-- Joint non-vacuity instantiation of **Theorem 1** (`noisyAsymptoticStabilizationI`) on the
concrete noisy nonlinear witness system. -/
theorem witness_theoremI_stabilizes :
    IsGloballyAsymptoticallyStable
      (polyClosedLoopField witnessA witnessB witnessZ witnessW
        (constPolyMat witnessU₀ * witnessY * constPolyMat witnessP⁻¹) vdpZHat) :=
  noisyAsymptoticStabilizationI witnessA witnessB witnessD₀ witnessRD witnessB witnessX₁
    witnessU₀ witnessZ₀ witnessUBar₀ witnessW witnessP_posDef witnessZ_eq_mulVec
    vdpZHat_zero vdpZHat_rad witnessZY_eq rfl witnessAssumpD witnessAssumpB
    witnessEps₁_isSumSq witnessEps₁_pos (by norm_num : (0 : ℝ) < 1 / 16) witnessSOS_I

/-- Joint non-vacuity instantiation of **Theorem 2** (`noisyAsymptoticStabilizationII`) on the
concrete noisy nonlinear witness system. -/
theorem witness_theoremII_stabilizes :
    IsGloballyAsymptoticallyStable
      (polyClosedLoopField witnessA witnessB witnessZ witnessW
        (constPolyMat witnessU₀ * witnessY * constPolyMat witnessP⁻¹) vdpZHat) :=
  noisyAsymptoticStabilizationII witnessA witnessB witnessD₀ witnessRD witnessX₁
    witnessU₀ witnessZ₀ witnessUBar₀ witnessW witnessP_posDef witnessZ_eq_mulVec
    vdpZHat_zero vdpZHat_rad witnessZY_eq rfl witnessAssumpD
    witnessEps₁_isSumSq witnessEps₁_pos witnessEps₁_isSumSq witnessSOS_II

/-- Joint non-vacuity instantiation of **Corollary 1** (`noisyAsymptoticStabilizationIII`) on the
concrete noisy nonlinear witness system. -/
theorem witness_corollaryI_stabilizes :
    IsGloballyAsymptoticallyStable
      (polyClosedLoopField witnessA witnessB witnessZ witnessW
        (witnessK * constPolyMat witnessP⁻¹) vdpZHat) := by
  have hSOS_III :
      IsSOSMatrix
        (Matrix.fromBlocks
          (upsilonD vdpZHat witnessX₁ witnessRD (MvPolynomial.C (1 / 16 : ℝ)) - witnessEps₁ • 1)
          (-(closedLoopGainMat witnessW witnessH witnessP witnessK)ᵀ -
            (MvPolynomial.C (1 / 16 : ℝ) : MvPolynomial (Fin 2) ℝ) •
              (polyJacobian vdpZHat *
                constPolyMat (witnessX₁ * (dataRegressorWBar₀ witnessUBar₀ witnessZ₀)ᵀ)))
          (-(closedLoopGainMat witnessW witnessH witnessP witnessK) -
            (MvPolynomial.C (1 / 16 : ℝ) : MvPolynomial (Fin 2) ℝ) •
              (constPolyMat (dataRegressorWBar₀ witnessUBar₀ witnessZ₀ * witnessX₁ᵀ) *
                (polyJacobian vdpZHat)ᵀ))
          ((MvPolynomial.C (1 / 16 : ℝ) : MvPolynomial (Fin 2) ℝ) •
            constPolyMat
              (dataRegressorWBar₀ witnessUBar₀ witnessZ₀ *
                (dataRegressorWBar₀ witnessUBar₀ witnessZ₀)ᵀ))) := by
    have hGain :
        closedLoopGainMat witnessW witnessH witnessP witnessK =
          regressorW₀ witnessU₀ witnessZ₀ witnessW * witnessY := by
      rw [closedLoopGainMat_def, regressorW₀_def, witnessP, constPolyMat_smul, constPolyMat_one]
      apply Matrix.ext
      rintro (i | i) j <;>
        fin_cases i <;> fin_cases j <;>
        simp [witnessW, witnessH, witnessK, witnessU₀, witnessZ₀, witnessY, constPolyMat_apply,
          Matrix.mul_apply, Fin.sum_univ_four, MvPolynomial.smul_eq_C_mul]
    rw [hGain]
    exact witnessSOS_II
  exact noisyAsymptoticStabilizationIII witnessA witnessB witnessD₀ witnessRD witnessX₁
    witnessZ₀ witnessUBar₀ witnessW witnessP_posDef witnessK witnessZ_eq_mulVec
    vdpZHat_zero vdpZHat_rad rfl witnessAssumpD
    witnessEps₁_isSumSq witnessEps₁_pos witnessEps₁_isSumSq hSOS_III

end JointNonVacuityWitness

end Papers.arxiv_2011_07833
