module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youle Wang, Guangxi Li, Xin Wang,
   "Variational quantum Gibbs state preparation with a truncated Taylor series",
   arXiv:2005.08797 (v1), https://arxiv.org/abs/2005.08797v1, DOI:
   https://doi.org/10.1103/PhysRevApplied.16.054035. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2005_08797.SwapOverlap

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Pauli-Rotation Ansatz Circuits and Analytical Parameter-Shift Gradients

This module formalizes parameterized Pauli-rotation gates `U(θ) = exp(-i (θ / 2) G)`, the matrix
Euler identity and `±π / 2` commutator shift identity for involutive Hermitian generators, layered
variational ansatz unitaries on `A × B`, the absorbed Heisenberg observables `K, O, G` and shifted
expectations `⟨K⟩_α, ⟨O⟩_{α, β}, ⟨G⟩_{α, β, γ}`, the analytical parameter-shift gradient formula
for the second-order truncated free energy `F₂(θ)`, and a concrete two-qubit non-vacuity witness
with nonzero gradient (all proved under standard Lean axioms).

## Main declarations

- Pauli-rotation gates & commutator shift rule:
  `pauliRotGate`, `pauliRotGate_add`, `hasDerivAt_pauliRotGate`, `pauliRotGate_eq_cos_sub_sin`,
  `conjTranspose_pauliRotGate`, `pauliRotGate_mem_unitaryGroup`,
  `commutator_eq_pauliRotGate_shift_sub`, `hasDerivAt_pauliRotGate_conj`.
- Layered variational ansatz & reduced states:
  `layeredCircuitUnitary`, `layeredCircuitUnitary_mem_unitaryGroup`, `circuitBefore`,
  `circuitAfter`, `layeredCircuitUnitary_split`, `hasDerivAt_layeredCircuitUnitary`,
  `circuitJointState`, `circuitMarginalState`, `isDensityMatrix_circuitMarginalState`,
  `hasDerivAt_circuitMarginalState`.
- Loss decomposition, Heisenberg observables & parameter-shift gradient theorem:
  `lossTerm1`, `lossTerm2`, `lossTerm3`, `truncatedFreeEnergy_two_circuitMarginalState_eq`,
  `bipartiteSwapB`, `tripartiteSwapB`, `stateBefore`, `obsK`, `obsO`, `obsG`, `expectK`,
  `expectO`, `expectG`, `expectK_eq`, `expectO_eq`, `expectG_eq`, `deriv_lossTerm1`,
  `deriv_lossTerm2`, `deriv_lossTerm3`, `deriv_circuitTruncatedFreeEnergy_two`,
  `circuitTruncatedFreeEnergyGrad`, `circuitTruncatedFreeEnergyGrad_apply`,
  `exists_twoQubit_nonzero_parameterShift_deriv`.

## Source correspondence

From `Gibbs_PRApplied_v3.tex` (`arXiv:2005.08797v1`):
- Eqs. `\eqref{EQ:41}`–`\eqref{eq:notation:g}` (lines 355–376):
  `circuitTruncatedFreeEnergyGrad`, `deriv_circuitTruncatedFreeEnergy_two`,
  `expectK`, `expectO`, `expectG`.
- Appendix `\ref{app:gradient}` (lines 1672–1726):
  `lossTerm1`, `lossTerm2`, `lossTerm3`, `bipartiteSwapB`, `tripartiteSwapB`,
  `stateBefore`, `obsK`, `obsO`, `obsG`, `hasDerivAt_layeredCircuitUnitary`,
  `commutator_eq_pauliRotGate_shift_sub`, `deriv_lossTerm1`, `deriv_lossTerm2`, `deriv_lossTerm3`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2005_08797

open Matrix
open scoped ComplexOrder Kronecker Matrix

/-! ### Section 1: Pauli-Rotation Gates, Euler Formula, and Commutator Shift Rule -/

section PauliRotation

/-- Parameterized Pauli-string rotation gate `U(θ) = exp(-i (θ / 2) G)`. -/
def pauliRotGate {d : Type*} [Fintype d] [DecidableEq d] (G : Matrix d d ℂ) (θ : ℝ) :
    Matrix d d ℂ :=
  NormedSpace.exp (((-Complex.I * ((θ / 2 : ℝ) : ℂ)) : ℂ) • G)

theorem pauliRotGate_def {d : Type*} [Fintype d] [DecidableEq d] (G : Matrix d d ℂ) (θ : ℝ) :
    pauliRotGate G θ = NormedSpace.exp (((-Complex.I * ((θ / 2 : ℝ) : ℂ)) : ℂ) • G) := by rfl

@[simp, grind =] theorem pauliRotGate_zero {d : Type*} [Fintype d] [DecidableEq d]
    (G : Matrix d d ℂ) : pauliRotGate G 0 = 1 := by simp [pauliRotGate_def]

/-- Composition law `U(θ₁ + θ₂) = U(θ₁) * U(θ₂)` for Pauli-rotation gates. -/
theorem pauliRotGate_add {d : Type*} [Fintype d] [DecidableEq d]
    (G : Matrix d d ℂ) (θ₁ θ₂ : ℝ) :
    pauliRotGate G (θ₁ + θ₂) = pauliRotGate G θ₁ * pauliRotGate G θ₂ := by
  open scoped Matrix.Norms.Frobenius in
  let z₁ : ℂ := -Complex.I * ((θ₁ / 2 : ℝ) : ℂ)
  let z₂ : ℂ := -Complex.I * ((θ₂ / 2 : ℝ) : ℂ)
  have hsum : ((-Complex.I * (((θ₁ + θ₂) / 2 : ℝ) : ℂ)) : ℂ) • G = z₁ • G + z₂ • G := by
    rw [← add_smul]; congr 1; dsimp only [z₁, z₂]; push_cast; ring
  rw [pauliRotGate_def, pauliRotGate_def, pauliRotGate_def, hsum]
  exact NormedSpace.exp_add_of_commute (((Commute.refl G).smul_left z₁).smul_right z₂)

/-- Derivative `(d/dθ) U(θ) = (-i / 2) G * U(θ)` of a Pauli-rotation gate. -/
theorem hasDerivAt_pauliRotGate {d : Type*} [Fintype d] [DecidableEq d]
    (G : Matrix d d ℂ) (θ : ℝ) :
    HasDerivAt (pauliRotGate G) ((-Complex.I / 2 : ℂ) • (G * pauliRotGate G θ)) θ := by
  open scoped Matrix.Norms.Frobenius in
  let A : Matrix d d ℂ := (-Complex.I / 2 : ℂ) • G
  have heq : pauliRotGate G = fun t : ℝ ↦ NormedSpace.exp (t • A) := by
    funext t
    have hs : (-Complex.I * ((t / 2 : ℝ) : ℂ)) = (t : ℂ) * (-Complex.I / 2) := by push_cast; ring
    rw [pauliRotGate_def, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, hs]; rfl
  rw [heq]
  exact Matrix.smul_mul (-Complex.I / 2 : ℂ) G _ ▸ hasDerivAt_exp_smul_const' A θ

/-- Closed Euler formula `exp(-i (θ / 2) G) = cos(θ / 2) I - i sin(θ / 2) G` for any
involutive generator `G * G = 1`. -/
theorem pauliRotGate_eq_cos_sub_sin {d : Type*} [Fintype d] [DecidableEq d]
    {G : Matrix d d ℂ} (hG2 : G * G = 1) (θ : ℝ) :
    pauliRotGate G θ =
      ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix d d ℂ) -
        (Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) • G := by
  open scoped Matrix.Norms.Frobenius in
  let R : ℝ → Matrix d d ℂ := fun t ↦
    ((Real.cos (t / 2) : ℝ) : ℂ) • (1 : Matrix d d ℂ) +
      (Complex.I * ((Real.sin (t / 2) : ℝ) : ℂ)) • G
  let Φ : ℝ → Matrix d d ℂ := fun t ↦ pauliRotGate G t * R t
  have hR_deriv (t : ℝ) :
      HasDerivAt R
        (((1 / 2 : ℝ) : ℂ) •
          (-((Real.sin (t / 2) : ℝ) : ℂ) • (1 : Matrix d d ℂ) +
            (Complex.I * ((Real.cos (t / 2) : ℝ) : ℂ)) • G)) t := by
    rw [hasDerivAt_matrix_iff]; intro i j
    have hhalf : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) t := by
      simpa using (hasDerivAt_id' t).div_const (2 : ℝ)
    have hcos := ((Real.hasDerivAt_cos (t / 2)).comp t hhalf).ofReal_comp
    have hsin := ((Real.hasDerivAt_sin (t / 2)).comp t hhalf).ofReal_comp
    refine ((hcos.mul_const ((1 : Matrix d d ℂ) i j)).add
      ((hsin.const_mul Complex.I).mul_const (G i j))).congr_deriv ?_
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring
  have hΦ_deriv (t : ℝ) : HasDerivAt Φ 0 t := by
    refine (hasDerivAt_matrix_mul (hasDerivAt_pauliRotGate G t) (hR_deriv t)).congr_deriv ?_
    have hcomm : G * pauliRotGate G t = pauliRotGate G t * G := by
      rw [pauliRotGate_def]; exact ((Commute.refl G).smul_right _).exp_right.eq
    have hfac : (-Complex.I / 2 : ℂ) • (G * pauliRotGate G t) * R t =
        pauliRotGate G t * (((-Complex.I / 2 : ℂ) • G) * R t) := by
      rw [hcomm, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_smul, ← Matrix.smul_mul]
    rw [hfac, ← Matrix.mul_add]
    have hzero : (((-Complex.I / 2 : ℂ) • G) * R t +
        ((1 / 2 : ℝ) : ℂ) • (-((Real.sin (t / 2) : ℝ) : ℂ) • (1 : Matrix d d ℂ) +
          (Complex.I * ((Real.cos (t / 2) : ℝ) : ℂ)) • G)) = 0 := by
      dsimp only [R]
      simp only [Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, hG2]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
      push_cast; ring_nf; simp [Complex.I_sq]
    rw [hzero, Matrix.mul_zero]
  have hΦ_const : Φ θ = Φ 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hΦ_deriv t).differentiableAt)
      (fun t ↦ (hΦ_deriv t).deriv) θ 0
  have hΦ0 : Φ 0 = 1 := by simp [Φ, R]
  have hR_inv : R θ * (((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix d d ℂ) -
      (Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) • G) = 1 := by
    dsimp only [R]
    rw [add_mul, mul_sub, mul_sub]
    simp only [smul_mul_smul_comm, Matrix.mul_one, Matrix.one_mul, hG2]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hcs2 : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have hcs2c : ((Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2) = 1 := by
      exact_mod_cast hcs2
    ring_nf at hcs2c ⊢; simp only [Complex.I_sq]
    linear_combination ((1 : Matrix d d ℂ) i j) * hcs2c
  calc
    pauliRotGate G θ = pauliRotGate G θ * 1 := (Matrix.mul_one _).symm
    _ = Φ θ * (((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix d d ℂ) -
          (Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) • G) := by
          dsimp only [Φ]; rw [Matrix.mul_assoc, hR_inv]
    _ = ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix d d ℂ) -
          (Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) • G := by
          rw [hΦ_const, hΦ0, Matrix.one_mul]

/-- Hermitian conjugate of `pauliRotGate G θ` for Hermitian `G`: `U(θ)ᴴ = U(-θ)`. -/
theorem conjTranspose_pauliRotGate {d : Type*} [Fintype d] [DecidableEq d]
    {G : Matrix d d ℂ} (hG : G.IsHermitian) (θ : ℝ) :
    (pauliRotGate G θ)ᴴ = pauliRotGate G (-θ) := by
  rw [pauliRotGate_def, pauliRotGate_def, ← Matrix.exp_conjTranspose, conjTranspose_smul, hG.eq]
  congr 1
  simp only [RCLike.star_def, map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
  push_cast; ring

/-- Every Pauli-rotation gate generated by a Hermitian matrix `G` is unitary. -/
theorem pauliRotGate_mem_unitaryGroup {d : Type*} [Fintype d] [DecidableEq d]
    {G : Matrix d d ℂ} (hG : G.IsHermitian) (θ : ℝ) :
    pauliRotGate G θ ∈ Matrix.unitaryGroup d ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_pauliRotGate hG,
    ← pauliRotGate_add, add_neg_cancel, pauliRotGate_zero]

/-- Key commutator identity (Appendix B.4):
`i [G, M] = U(-π / 2) M U(-π / 2)ᴴ - U(π / 2) M U(π / 2)ᴴ` for Hermitian involutive `G`. -/
theorem commutator_eq_pauliRotGate_shift_sub {d : Type*} [Fintype d] [DecidableEq d]
    {G : Matrix d d ℂ} (hG : G.IsHermitian) (hG2 : G * G = 1) (M : Matrix d d ℂ) :
    Complex.I • (G * M - M * G) =
      pauliRotGate G (-(Real.pi / 2)) * M * (pauliRotGate G (-(Real.pi / 2)))ᴴ -
        pauliRotGate G (Real.pi / 2) * M * (pauliRotGate G (Real.pi / 2))ᴴ := by
  have hp4 : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
  have hn4 : (-(Real.pi / 2)) / 2 = -(Real.pi / 4) := by ring
  have hU_pos : pauliRotGate G (Real.pi / 2) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) • ((1 : Matrix d d ℂ) - Complex.I • G) := by
    rw [pauliRotGate_eq_cos_sub_sin hG2, hp4, Real.cos_pi_div_four, Real.sin_pi_div_four,
      mul_comm Complex.I, mul_smul, ← smul_sub]
  have hU_neg : pauliRotGate G (-(Real.pi / 2)) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) • ((1 : Matrix d d ℂ) + Complex.I • G) := by
    rw [pauliRotGate_eq_cos_sub_sin hG2, hn4, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
      Real.sin_pi_div_four, Complex.ofReal_neg, mul_neg, neg_smul, sub_neg_eq_add,
      mul_comm Complex.I, mul_smul, ← smul_add]
  have hUd_pos : (pauliRotGate G (Real.pi / 2))ᴴ =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) • ((1 : Matrix d d ℂ) + Complex.I • G) := by
    rw [conjTranspose_pauliRotGate hG, hU_neg]
  have hUd_neg : (pauliRotGate G (-(Real.pi / 2)))ᴴ =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) • ((1 : Matrix d d ℂ) - Complex.I • G) := by
    rw [conjTranspose_pauliRotGate hG, neg_neg, hU_pos]
  have hhalf : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hr : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = (1 / 2 : ℝ) := by linarith
    rw [hr]; push_cast; rfl
  rw [hUd_pos, hUd_neg, hU_pos, hU_neg]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hhalf]
  simp only [add_mul, sub_mul, mul_add, mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul]
  module

/-- Exact parameter-shift derivative identity for Pauli-rotation conjugation:
`(d/dθ)[U(θ) M U(θ)ᴴ] = (1 / 2) (U(θ + π / 2) M U(θ + π / 2)ᴴ - U(θ - π / 2) M U(θ - π / 2)ᴴ)`. -/
theorem hasDerivAt_pauliRotGate_conj {d : Type*} [Fintype d] [DecidableEq d]
    {G : Matrix d d ℂ} (hG : G.IsHermitian) (hG2 : G * G = 1) (M : Matrix d d ℂ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ pauliRotGate G t * M * (pauliRotGate G t)ᴴ)
      ((1 / 2 : ℂ) •
        (pauliRotGate G (θ + Real.pi / 2) * M * (pauliRotGate G (θ + Real.pi / 2))ᴴ -
          pauliRotGate G (θ - Real.pi / 2) * M * (pauliRotGate G (θ - Real.pi / 2))ᴴ)) θ := by
  open scoped Matrix.Norms.Frobenius in
  have hU := hasDerivAt_pauliRotGate G θ
  have hUd : HasDerivAt (fun t : ℝ ↦ (pauliRotGate G t)ᴴ)
      ((Complex.I / 2 : ℂ) • ((pauliRotGate G θ)ᴴ * G)) θ := by
    refine (hasDerivAt_matrix_conjTranspose hU).congr_deriv ?_
    rw [conjTranspose_smul, conjTranspose_mul, hG.eq]
    simp only [RCLike.star_def, map_div₀, map_neg, Complex.conj_I, neg_neg, map_ofNat]
  refine (hasDerivAt_matrix_mul (hasDerivAt_matrix_mul_const hU M) hUd).congr_deriv ?_
  let X : Matrix d d ℂ := pauliRotGate G θ * M * (pauliRotGate G θ)ᴴ
  have hshift_pos : pauliRotGate G (θ + Real.pi / 2) * M * (pauliRotGate G (θ + Real.pi / 2))ᴴ =
      pauliRotGate G (Real.pi / 2) * X * (pauliRotGate G (Real.pi / 2))ᴴ := by
    rw [add_comm θ, pauliRotGate_add, conjTranspose_mul]; dsimp only [X]; simp [Matrix.mul_assoc]
  have hshift_neg : pauliRotGate G (θ - Real.pi / 2) * M * (pauliRotGate G (θ - Real.pi / 2))ᴴ =
      pauliRotGate G (-(Real.pi / 2)) * X * (pauliRotGate G (-(Real.pi / 2)))ᴴ := by
    have hsub : θ - Real.pi / 2 = -(Real.pi / 2) + θ := by ring
    rw [hsub, pauliRotGate_add, conjTranspose_mul]; dsimp only [X]; simp [Matrix.mul_assoc]
  rw [hshift_pos, hshift_neg, ← neg_sub, smul_neg, ← commutator_eq_pauliRotGate_shift_sub hG hG2 X]
  dsimp only [X]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, Matrix.mul_assoc]
  have hc1 : (-Complex.I / 2 : ℂ) = (1 / 2 : ℂ) * (-Complex.I) := by ring
  have hc2 : (Complex.I / 2 : ℂ) = -((1 / 2 : ℂ) * (-Complex.I)) := by ring
  rw [hc1, hc2]; module

end PauliRotation

/-! ### Section 2: Layered Variational Ansatz and Parameter-Shift Gradient Theorem -/

section LayeredParameterShift

/-- Layered parameterized ansatz unitary `U(θ) = V_N U_N(θ_N) ... V_1 U_1(θ_1) V_0` with fixed
unitaries `V_0, ..., V_N` and Pauli-rotation generators `G_1, ..., G_N`. -/
def layeredCircuitUnitary {d : Type*} [Fintype d] [DecidableEq d] :
    ∀ {N : ℕ}, (Fin (N + 1) → Matrix d d ℂ) → (Fin N → Matrix d d ℂ) → (Fin N → ℝ) →
      Matrix d d ℂ
  | 0, V, _, _ => V 0
  | _ + 1, V, G, θ =>
      V (Fin.last _) * pauliRotGate (G (Fin.last _)) (θ (Fin.last _)) *
        layeredCircuitUnitary (fun i ↦ V i.castSucc) (fun i ↦ G i.castSucc)
          (fun i ↦ θ i.castSucc)

@[simp, grind =] theorem layeredCircuitUnitary_zero {d : Type*} [Fintype d] [DecidableEq d]
    (V : Fin 1 → Matrix d d ℂ) (G : Fin 0 → Matrix d d ℂ) (θ : Fin 0 → ℝ) :
    layeredCircuitUnitary V G θ = V 0 := by rfl

@[simp, grind =] theorem layeredCircuitUnitary_succ {d : Type*} [Fintype d] [DecidableEq d]
    {N : ℕ} (V : Fin (N + 2) → Matrix d d ℂ) (G : Fin (N + 1) → Matrix d d ℂ)
    (θ : Fin (N + 1) → ℝ) :
    layeredCircuitUnitary V G θ =
      V (Fin.last (N + 1)) * pauliRotGate (G (Fin.last N)) (θ (Fin.last N)) *
        layeredCircuitUnitary (fun i ↦ V i.castSucc) (fun i ↦ G i.castSucc)
          (fun i ↦ θ i.castSucc) := by rfl

/-- Every `layeredCircuitUnitary` is unitary when its fixed gates are unitary and its generators
are Hermitian. -/
theorem layeredCircuitUnitary_mem_unitaryGroup {d : Type*} [Fintype d] [DecidableEq d] :
    ∀ {N : ℕ} {V : Fin (N + 1) → Matrix d d ℂ} {G : Fin N → Matrix d d ℂ},
      (∀ k, V k ∈ Matrix.unitaryGroup d ℂ) → (∀ m, (G m).IsHermitian) →
      ∀ θ : Fin N → ℝ, layeredCircuitUnitary V G θ ∈ Matrix.unitaryGroup d ℂ
  | 0, _, _, hV, _, _ => hV 0
  | _ + 1, _, _, hV, hG, _ =>
      Submonoid.mul_mem _
        (Submonoid.mul_mem _ (hV _) (pauliRotGate_mem_unitaryGroup (hG _) _))
        (layeredCircuitUnitary_mem_unitaryGroup (fun i ↦ hV i.castSucc) (fun i ↦ hG i.castSucc) _)

/-- Prefix subcircuit `U_{< m}(θ)` acting before the `m`-th parameterized gate. -/
def circuitBefore {d : Type*} [Fintype d] [DecidableEq d] :
    ∀ {N : ℕ}, (Fin (N + 1) → Matrix d d ℂ) → (Fin N → Matrix d d ℂ) → (Fin N → ℝ) → Fin N →
      Matrix d d ℂ
  | 0, _, _, _, m => Fin.elim0 m
  | _ + 1, V, G, θ, m =>
      Fin.lastCases
        (layeredCircuitUnitary (fun i ↦ V i.castSucc) (fun i ↦ G i.castSucc)
          (fun i ↦ θ i.castSucc))
        (fun j ↦ circuitBefore (fun i ↦ V i.castSucc) (fun i ↦ G i.castSucc)
          (fun i ↦ θ i.castSucc) j)
        m

/-- Suffix subcircuit `U_{> m}(θ)` acting after the `m`-th parameterized gate. -/
def circuitAfter {d : Type*} [Fintype d] [DecidableEq d] :
    ∀ {N : ℕ}, (Fin (N + 1) → Matrix d d ℂ) → (Fin N → Matrix d d ℂ) → (Fin N → ℝ) → Fin N →
      Matrix d d ℂ
  | 0, _, _, _, m => Fin.elim0 m
  | _ + 1, V, G, θ, m =>
      Fin.lastCases (V (Fin.last _))
        (fun j ↦ V (Fin.last _) * pauliRotGate (G (Fin.last _)) (θ (Fin.last _)) *
          circuitAfter (fun i ↦ V i.castSucc) (fun i ↦ G i.castSucc)
            (fun i ↦ θ i.castSucc) j)
        m

/-- Exact factorization `U(θ[m ↦ t]) = U_{> m}(θ) * U_m(t) * U_{< m}(θ)` isolating the `m`-th
parameter `t`. -/
theorem layeredCircuitUnitary_split {d : Type*} [Fintype d] [DecidableEq d] :
    ∀ {N : ℕ} (V : Fin (N + 1) → Matrix d d ℂ) (G : Fin N → Matrix d d ℂ)
      (θ : Fin N → ℝ) (m : Fin N) (t : ℝ),
      layeredCircuitUnitary V G (Function.update θ m t) =
        circuitAfter V G θ m * pauliRotGate (G m) t * circuitBefore V G θ m
  | 0, _, _, _, m, _ => Fin.elim0 m
  | _ + 1, V, G, θ, m, t => by
      refine Fin.lastCases ?_ ?_ m
      · simp [layeredCircuitUnitary, circuitAfter, circuitBefore]
      · intro j
        have hupd : (fun i ↦ Function.update θ j.castSucc t i.castSucc) =
            Function.update (fun i ↦ θ i.castSucc) j t := by
          ext i; simp [Function.update_apply]
        simp only [layeredCircuitUnitary, circuitAfter, circuitBefore, Fin.lastCases_castSucc,
          Function.update_of_ne (Fin.castSucc_ne_last j).symm, hupd,
          layeredCircuitUnitary_split (fun i ↦ V i.castSucc) (fun i ↦ G i.castSucc)
            (fun i ↦ θ i.castSucc) j t,
          Matrix.mul_assoc]

/-- Prefix subcircuit `U_{< m}(θ)` is unitary. -/
theorem circuitBefore_mem_unitaryGroup {d : Type*} [Fintype d] [DecidableEq d] :
    ∀ {N : ℕ} {V : Fin (N + 1) → Matrix d d ℂ} {G : Fin N → Matrix d d ℂ},
      (∀ k, V k ∈ Matrix.unitaryGroup d ℂ) → (∀ m, (G m).IsHermitian) →
      ∀ (θ : Fin N → ℝ) (m : Fin N), circuitBefore V G θ m ∈ Matrix.unitaryGroup d ℂ
  | 0, _, _, _, _, _, m => Fin.elim0 m
  | _ + 1, _, _, hV, hG, _, m => by
      refine Fin.lastCases ?_ ?_ m
      · simp only [circuitBefore, Fin.lastCases_last]
        exact layeredCircuitUnitary_mem_unitaryGroup (fun i ↦ hV i.castSucc)
          (fun i ↦ hG i.castSucc) _
      · intro j
        simp only [circuitBefore, Fin.lastCases_castSucc]
        exact circuitBefore_mem_unitaryGroup (fun i ↦ hV i.castSucc) (fun i ↦ hG i.castSucc) _ j

/-- Suffix subcircuit `U_{> m}(θ)` is unitary. -/
theorem circuitAfter_mem_unitaryGroup {d : Type*} [Fintype d] [DecidableEq d] :
    ∀ {N : ℕ} {V : Fin (N + 1) → Matrix d d ℂ} {G : Fin N → Matrix d d ℂ},
      (∀ k, V k ∈ Matrix.unitaryGroup d ℂ) → (∀ m, (G m).IsHermitian) →
      ∀ (θ : Fin N → ℝ) (m : Fin N), circuitAfter V G θ m ∈ Matrix.unitaryGroup d ℂ
  | 0, _, _, _, _, _, m => Fin.elim0 m
  | _ + 1, _, _, hV, hG, _, m => by
      refine Fin.lastCases ?_ ?_ m
      · simp only [circuitAfter, Fin.lastCases_last]; exact hV _
      · intro j
        simp only [circuitAfter, Fin.lastCases_castSucc]
        exact Submonoid.mul_mem _
          (Submonoid.mul_mem _ (hV _) (pauliRotGate_mem_unitaryGroup (hG _) _))
          (circuitAfter_mem_unitaryGroup (fun i ↦ hV i.castSucc) (fun i ↦ hG i.castSucc) _ j)

/-- Joint circuit state `ρ_{AB}(θ) = U(θ) ρ_init U(θ)ᴴ` on registers `A × B`. -/
def circuitJointState {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {N : ℕ} (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    (G : Fin N → Matrix (A × B) (A × B) ℂ) (ρ_init : Matrix (A × B) (A × B) ℂ)
    (θ : Fin N → ℝ) : Matrix (A × B) (A × B) ℂ :=
  layeredCircuitUnitary V G θ * ρ_init * (layeredCircuitUnitary V G θ)ᴴ

theorem circuitJointState_def {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {N : ℕ}
    (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    (G : Fin N → Matrix (A × B) (A × B) ℂ) (ρ_init : Matrix (A × B) (A × B) ℂ) :
    circuitJointState V G ρ_init =
      fun θ ↦ layeredCircuitUnitary V G θ * ρ_init * (layeredCircuitUnitary V G θ)ᴴ := by rfl

/-- Reduced state `ρ_B(θ) = Tr_A(ρ_{AB}(θ))` on register `B`. -/
def circuitMarginalState {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {N : ℕ} (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    (G : Fin N → Matrix (A × B) (A × B) ℂ) (ρ_init : Matrix (A × B) (A × B) ℂ)
    (θ : Fin N → ℝ) : Matrix B B ℂ :=
  (circuitJointState V G ρ_init θ).partialTraceLeft

theorem circuitMarginalState_def {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {N : ℕ}
    (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    (G : Fin N → Matrix (A × B) (A × B) ℂ) (ρ_init : Matrix (A × B) (A × B) ℂ) :
    circuitMarginalState V G ρ_init =
      fun θ ↦ (circuitJointState V G ρ_init θ).partialTraceLeft := by rfl

/-- Whenever `ρ_init` is a density matrix, `V` consists of unitaries, and `G` consists of
Hermitian generators, `circuitMarginalState V G ρ_init θ` is a density matrix on `B`. -/
theorem isDensityMatrix_circuitMarginalState {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {N : ℕ}
    {V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ} {G : Fin N → Matrix (A × B) (A × B) ℂ}
    (hV : ∀ k, V k ∈ Matrix.unitaryGroup (A × B) ℂ) (hG : ∀ m, (G m).IsHermitian)
    {ρ_init : Matrix (A × B) (A × B) ℂ} (hρ : ρ_init.IsDensityMatrix) (θ : Fin N → ℝ) :
    (circuitMarginalState V G ρ_init θ).IsDensityMatrix := by
  have hU_iso : (layeredCircuitUnitary V G θ)ᴴ * layeredCircuitUnitary V G θ = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (layeredCircuitUnitary_mem_unitaryGroup hV hG θ)
  have hjoint : (circuitJointState V G ρ_init θ).IsDensityMatrix :=
    hρ.conj_of_conjTranspose_mul_self hU_iso
  exact Matrix.isDensityMatrix_iff.mpr
    ⟨hjoint.posSemidef.partialTraceLeft, (Matrix.trace_partialTraceLeft _).trans hjoint.trace⟩

/-- First loss term `L₁(θ) = Re Tr(H * ρ_B(θ))` (Appendix B.4). -/
def lossTerm1 {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {N : ℕ} (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    (G : Fin N → Matrix (A × B) (A × B) ℂ) (ρ_init : Matrix (A × B) (A × B) ℂ)
    (H : Matrix B B ℂ) (θ : Fin N → ℝ) : ℝ :=
  RCLike.re (H * circuitMarginalState V G ρ_init θ).trace

theorem lossTerm1_def {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {N : ℕ} (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    (G : Fin N → Matrix (A × B) (A × B) ℂ) (ρ_init : Matrix (A × B) (A × B) ℂ)
    (H : Matrix B B ℂ) :
    lossTerm1 V G ρ_init H =
      fun θ ↦ RCLike.re (H * circuitMarginalState V G ρ_init θ).trace := by rfl

/-- Second loss term `L₂(θ) = 2 β⁻¹ Re Tr(ρ_B(θ)^2)` (Appendix B.4). -/
def lossTerm2 {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {N : ℕ} (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    (G : Fin N → Matrix (A × B) (A × B) ℂ) (ρ_init : Matrix (A × B) (A × B) ℂ)
    (β : ℝ) (θ : Fin N → ℝ) : ℝ :=
  2 * β⁻¹ * RCLike.re (circuitMarginalState V G ρ_init θ ^ 2).trace

theorem lossTerm2_def {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {N : ℕ} (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    (G : Fin N → Matrix (A × B) (A × B) ℂ) (ρ_init : Matrix (A × B) (A × B) ℂ) (β : ℝ) :
    lossTerm2 V G ρ_init β =
      fun θ ↦ 2 * β⁻¹ * RCLike.re (circuitMarginalState V G ρ_init θ ^ 2).trace := by rfl

/-- Third loss term `L₃(θ) = -(β⁻¹ / 2) Re Tr(ρ_B(θ)^3)` (Appendix B.4). -/
def lossTerm3 {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {N : ℕ} (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    (G : Fin N → Matrix (A × B) (A × B) ℂ) (ρ_init : Matrix (A × B) (A × B) ℂ)
    (β : ℝ) (θ : Fin N → ℝ) : ℝ :=
  -(β⁻¹ / 2) * RCLike.re (circuitMarginalState V G ρ_init θ ^ 3).trace

theorem lossTerm3_def {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {N : ℕ} (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    (G : Fin N → Matrix (A × B) (A × B) ℂ) (ρ_init : Matrix (A × B) (A × B) ℂ) (β : ℝ) :
    lossTerm3 V G ρ_init β =
      fun θ ↦ -(β⁻¹ / 2) * RCLike.re (circuitMarginalState V G ρ_init θ ^ 3).trace := by rfl

/-- On density matrices prepared by `layeredCircuitUnitary`, the 2-truncated free energy
decomposes as `F₂(θ) = L₁(θ) + L₂(θ) + L₃(θ) - (3 / 2) β⁻¹`. -/
theorem truncatedFreeEnergy_two_circuitMarginalState_eq {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {N : ℕ}
    {V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ} {G : Fin N → Matrix (A × B) (A × B) ℂ}
    (hV : ∀ k, V k ∈ Matrix.unitaryGroup (A × B) ℂ) (hG : ∀ m, (G m).IsHermitian)
    {ρ_init : Matrix (A × B) (A × B) ℂ} (hρ : ρ_init.IsDensityMatrix)
    (H : Matrix B B ℂ) (β : ℝ) (θ : Fin N → ℝ) :
    truncatedFreeEnergy 2 H β (circuitMarginalState V G ρ_init θ) =
      lossTerm1 V G ρ_init H θ + lossTerm2 V G ρ_init β θ +
        lossTerm3 V G ρ_init β θ - (3 / 2 : ℝ) * β⁻¹ := by
  have hm := isDensityMatrix_circuitMarginalState hV hG hρ θ
  rw [truncatedFreeEnergy_two_eq H β hm, lossTerm1, lossTerm2, lossTerm3]
  ring

/-- Two-copy register swap operator `W₁` swapping `B₂` and `B₃` while acting trivially on
`A₂, A₃` (Appendix B.4). -/
def bipartiteSwapB (A B : Type*) [DecidableEq A] [DecidableEq B] :
    Matrix ((A × B) × (A × B)) ((A × B) × (A × B)) ℂ :=
  Matrix.of fun ij kl ↦
    if ij.1.1 = kl.1.1 ∧ ij.2.1 = kl.2.1 ∧ ij.1.2 = kl.2.2 ∧ ij.2.2 = kl.1.2 then 1 else 0

theorem bipartiteSwapB_def (A B : Type*) [DecidableEq A] [DecidableEq B] :
    bipartiteSwapB A B = Matrix.of fun ij kl ↦
      if ij.1.1 = kl.1.1 ∧ ij.2.1 = kl.2.1 ∧ ij.1.2 = kl.2.2 ∧ ij.2.2 = kl.1.2 then 1 else 0 :=
  by rfl

private lemma trace_kronecker_mul_bipartiteSwapB {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (X Y : Matrix (A × B) (A × B) ℂ) :
    ((X ⊗ₖ Y) * bipartiteSwapB A B).trace = (X.partialTraceLeft * Y.partialTraceLeft).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    bipartiteSwapB, Matrix.of_apply, mul_ite, mul_one, mul_zero, Matrix.partialTraceLeft_apply,
    ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
  symm
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_comm

/-- Three-copy cyclic register swap operator `W₂` acting cyclically on `B₄, B₅, B₆` while
leaving `A₄, A₅, A₆` invariant (Appendix B.4). -/
def tripartiteSwapB (A B : Type*) [DecidableEq A] [DecidableEq B] :
    Matrix (((A × B) × (A × B)) × (A × B)) (((A × B) × (A × B)) × (A × B)) ℂ :=
  Matrix.of fun ij kl ↦
    if ij.1.1.1 = kl.1.1.1 ∧ ij.1.2.1 = kl.1.2.1 ∧ ij.2.1 = kl.2.1 ∧
        ij.1.1.2 = kl.2.2 ∧ ij.1.2.2 = kl.1.1.2 ∧ ij.2.2 = kl.1.2.2 then 1 else 0

theorem tripartiteSwapB_def (A B : Type*) [DecidableEq A] [DecidableEq B] :
    tripartiteSwapB A B = Matrix.of fun ij kl ↦
      if ij.1.1.1 = kl.1.1.1 ∧ ij.1.2.1 = kl.1.2.1 ∧ ij.2.1 = kl.2.1 ∧
          ij.1.1.2 = kl.2.2 ∧ ij.1.2.2 = kl.1.1.2 ∧ ij.2.2 = kl.1.2.2 then 1 else 0 :=
  by rfl

private lemma trace_kronecker3_mul_tripartiteSwapB {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (X Y Z : Matrix (A × B) (A × B) ℂ) :
    (((X ⊗ₖ Y) ⊗ₖ Z) * tripartiteSwapB A B).trace =
      (X.partialTraceLeft * Z.partialTraceLeft * Y.partialTraceLeft).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    tripartiteSwapB, Matrix.of_apply, mul_ite, mul_one, mul_zero, Matrix.partialTraceLeft_apply,
    ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
  have step1 : (∑ a₁ : A, ∑ a₂ : A, ∑ b₂ : B, ∑ a₃ : A, ∑ b₃ : B,
      (X (a₁, b₁) (a₁, b₃) * Y (a₂, b₂) (a₂, b₁)) * Z (a₃, b₃) (a₃, b₂)) =
      ∑ a₁ : A, ∑ a₂ : A, ∑ b₂ : B, ∑ b₃ : B,
        (X (a₁, b₁) (a₁, b₃) * Y (a₂, b₂) (a₂, b₁)) * ∑ a₃ : A, Z (a₃, b₃) (a₃, b₂) := by
    refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦
      Finset.sum_congr rfl fun b₂ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b₃ _ ↦ (Finset.mul_sum _ _ _).symm
  have step2 : (∑ a₁ : A, ∑ a₂ : A, ∑ b₂ : B, ∑ b₃ : B,
      (X (a₁, b₁) (a₁, b₃) * Y (a₂, b₂) (a₂, b₁)) * ∑ a₃ : A, Z (a₃, b₃) (a₃, b₂)) =
      ∑ a₁ : A, ∑ b₂ : B, (∑ a₂ : A, Y (a₂, b₂) (a₂, b₁)) *
        ∑ b₃ : B, X (a₁, b₁) (a₁, b₃) * ∑ a₃ : A, Z (a₃, b₃) (a₃, b₂) := by
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b₃ _ ↦ by ring
  refine step1.trans (step2.trans ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
  rw [← Finset.mul_sum, mul_comm (∑ a₂ : A, _), Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun b₃ _ ↦ (Finset.sum_mul _ _ _).symm

/-- State `ψ_{AB} = U_{< m}(θ) ρ_init U_{< m}(θ)ᴴ` prepared immediately before the `m`-th
parameterized gate (Appendix B.4). -/
def stateBefore {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {N : ℕ} (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    (G : Fin N → Matrix (A × B) (A × B) ℂ) (ρ_init : Matrix (A × B) (A × B) ℂ)
    (θ : Fin N → ℝ) (m : Fin N) : Matrix (A × B) (A × B) ℂ :=
  circuitBefore V G θ m * ρ_init * (circuitBefore V G θ m)ᴴ

theorem stateBefore_def {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {N : ℕ} (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    (G : Fin N → Matrix (A × B) (A × B) ℂ) (ρ_init : Matrix (A × B) (A × B) ℂ)
    (θ : Fin N → ℝ) (m : Fin N) :
    stateBefore V G ρ_init θ m =
      circuitBefore V G θ m * ρ_init * (circuitBefore V G θ m)ᴴ := by rfl

/-- Single-copy Heisenberg observable `K = U_{> m}(θ)ᴴ (I_A ⊗ H_B) U_{> m}(θ)` (Appendix B.4). -/
def obsK {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {N : ℕ} (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    (G : Fin N → Matrix (A × B) (A × B) ℂ) (H : Matrix B B ℂ)
    (θ : Fin N → ℝ) (m : Fin N) : Matrix (A × B) (A × B) ℂ :=
  (circuitAfter V G θ m)ᴴ * ((1 : Matrix A A ℂ) ⊗ₖ H) * circuitAfter V G θ m

theorem obsK_def {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {N : ℕ} (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    (G : Fin N → Matrix (A × B) (A × B) ℂ) (H : Matrix B B ℂ)
    (θ : Fin N → ℝ) (m : Fin N) :
    obsK V G H θ m =
      (circuitAfter V G θ m)ᴴ * ((1 : Matrix A A ℂ) ⊗ₖ H) * circuitAfter V G θ m := by rfl

/-- Two-copy Heisenberg swap observable `O = (U_{> m}(θ)ᴴ)⊗2 W₁ U_{> m}(θ)⊗2` (Appendix B.4). -/
def obsO {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {N : ℕ} (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    (G : Fin N → Matrix (A × B) (A × B) ℂ)
    (θ : Fin N → ℝ) (m : Fin N) : Matrix ((A × B) × (A × B)) ((A × B) × (A × B)) ℂ :=
  ((circuitAfter V G θ m)ᴴ ⊗ₖ (circuitAfter V G θ m)ᴴ) * bipartiteSwapB A B *
    (circuitAfter V G θ m ⊗ₖ circuitAfter V G θ m)

theorem obsO_def {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {N : ℕ} (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    (G : Fin N → Matrix (A × B) (A × B) ℂ) (θ : Fin N → ℝ) (m : Fin N) :
    obsO V G θ m =
      ((circuitAfter V G θ m)ᴴ ⊗ₖ (circuitAfter V G θ m)ᴴ) * bipartiteSwapB A B *
        (circuitAfter V G θ m ⊗ₖ circuitAfter V G θ m) := by rfl

/-- Three-copy Heisenberg cyclic-swap observable `G = (U_{> m}(θ)ᴴ)⊗3 W₂ U_{> m}(θ)⊗3`
(Appendix B.4). -/
def obsG {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {N : ℕ} (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    (G : Fin N → Matrix (A × B) (A × B) ℂ) (θ : Fin N → ℝ) (m : Fin N) :
    Matrix (((A × B) × (A × B)) × (A × B)) (((A × B) × (A × B)) × (A × B)) ℂ :=
  (((circuitAfter V G θ m)ᴴ ⊗ₖ (circuitAfter V G θ m)ᴴ) ⊗ₖ (circuitAfter V G θ m)ᴴ) *
    tripartiteSwapB A B *
    ((circuitAfter V G θ m ⊗ₖ circuitAfter V G θ m) ⊗ₖ circuitAfter V G θ m)

theorem obsG_def {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {N : ℕ} (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    (G : Fin N → Matrix (A × B) (A × B) ℂ) (θ : Fin N → ℝ) (m : Fin N) :
    obsG V G θ m =
      (((circuitAfter V G θ m)ᴴ ⊗ₖ (circuitAfter V G θ m)ᴴ) ⊗ₖ (circuitAfter V G θ m)ᴴ) *
        tripartiteSwapB A B *
        ((circuitAfter V G θ m ⊗ₖ circuitAfter V G θ m) ⊗ₖ circuitAfter V G θ m) := by rfl

/-- Shifted single-copy expectation `⟨K⟩_α = Re Tr((U_m(α) ψ U_m(α)ᴴ) K)`. -/
def expectK {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {N : ℕ} (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    (G : Fin N → Matrix (A × B) (A × B) ℂ) (ρ_init : Matrix (A × B) (A × B) ℂ)
    (H : Matrix B B ℂ) (θ : Fin N → ℝ) (m : Fin N) (α : ℝ) : ℝ :=
  RCLike.re (((pauliRotGate (G m) α * stateBefore V G ρ_init θ m * (pauliRotGate (G m) α)ᴴ) *
    obsK V G H θ m).trace)

theorem expectK_def {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {N : ℕ} (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    (G : Fin N → Matrix (A × B) (A × B) ℂ) (ρ_init : Matrix (A × B) (A × B) ℂ)
    (H : Matrix B B ℂ) (θ : Fin N → ℝ) (m : Fin N) :
    expectK V G ρ_init H θ m = fun α ↦ RCLike.re
      (((pauliRotGate (G m) α * stateBefore V G ρ_init θ m * (pauliRotGate (G m) α)ᴴ) *
        obsK V G H θ m).trace) := by rfl

/-- Shifted two-copy swap expectation `⟨O⟩_{α, β}`. -/
def expectO {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {N : ℕ} (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    (G : Fin N → Matrix (A × B) (A × B) ℂ) (ρ_init : Matrix (A × B) (A × B) ℂ)
    (θ : Fin N → ℝ) (m : Fin N) (α β : ℝ) : ℝ :=
  RCLike.re ((((pauliRotGate (G m) α * stateBefore V G ρ_init θ m * (pauliRotGate (G m) α)ᴴ) ⊗ₖ
      (pauliRotGate (G m) β * stateBefore V G ρ_init θ m * (pauliRotGate (G m) β)ᴴ)) *
    obsO V G θ m).trace)

theorem expectO_def {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {N : ℕ} (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    (G : Fin N → Matrix (A × B) (A × B) ℂ) (ρ_init : Matrix (A × B) (A × B) ℂ)
    (θ : Fin N → ℝ) (m : Fin N) :
    expectO V G ρ_init θ m = fun α β ↦ RCLike.re
      ((((pauliRotGate (G m) α * stateBefore V G ρ_init θ m * (pauliRotGate (G m) α)ᴴ) ⊗ₖ
          (pauliRotGate (G m) β * stateBefore V G ρ_init θ m * (pauliRotGate (G m) β)ᴴ)) *
        obsO V G θ m).trace) := by rfl

/-- Shifted three-copy cyclic-swap expectation `⟨G⟩_{α, β, γ}`. -/
def expectG {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {N : ℕ} (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    (G : Fin N → Matrix (A × B) (A × B) ℂ) (ρ_init : Matrix (A × B) (A × B) ℂ)
    (θ : Fin N → ℝ) (m : Fin N) (α β γ : ℝ) : ℝ :=
  RCLike.re (((((pauliRotGate (G m) α * stateBefore V G ρ_init θ m * (pauliRotGate (G m) α)ᴴ) ⊗ₖ
        (pauliRotGate (G m) β * stateBefore V G ρ_init θ m * (pauliRotGate (G m) β)ᴴ)) ⊗ₖ
      (pauliRotGate (G m) γ * stateBefore V G ρ_init θ m * (pauliRotGate (G m) γ)ᴴ)) *
    obsG V G θ m).trace)

theorem expectG_def {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {N : ℕ} (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    (G : Fin N → Matrix (A × B) (A × B) ℂ) (ρ_init : Matrix (A × B) (A × B) ℂ)
    (θ : Fin N → ℝ) (m : Fin N) :
    expectG V G ρ_init θ m = fun α β γ ↦ RCLike.re
      (((((pauliRotGate (G m) α * stateBefore V G ρ_init θ m * (pauliRotGate (G m) α)ᴴ) ⊗ₖ
            (pauliRotGate (G m) β * stateBefore V G ρ_init θ m * (pauliRotGate (G m) β)ᴴ)) ⊗ₖ
          (pauliRotGate (G m) γ * stateBefore V G ρ_init θ m * (pauliRotGate (G m) γ)ᴴ)) *
        obsG V G θ m).trace) := by rfl

private lemma circuitAfter_conj_stateBefore {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {N : ℕ}
    (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    (G : Fin N → Matrix (A × B) (A × B) ℂ) (ρ_init : Matrix (A × B) (A × B) ℂ)
    (θ : Fin N → ℝ) (m : Fin N) (t : ℝ) :
    circuitAfter V G θ m *
        (pauliRotGate (G m) t * stateBefore V G ρ_init θ m * (pauliRotGate (G m) t)ᴴ) *
        (circuitAfter V G θ m)ᴴ =
      circuitJointState V G ρ_init (Function.update θ m t) := by
  simp only [circuitJointState, layeredCircuitUnitary_split, stateBefore,
    conjTranspose_mul, Matrix.mul_assoc]

/-- Evaluation of `expectK` as the reduced Hamiltonian expectation at `θ[m ↦ t]`. -/
theorem expectK_eq {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {N : ℕ} (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    (G : Fin N → Matrix (A × B) (A × B) ℂ) (ρ_init : Matrix (A × B) (A × B) ℂ)
    (H : Matrix B B ℂ) (θ : Fin N → ℝ) (m : Fin N) (t : ℝ) :
    expectK V G ρ_init H θ m t =
      RCLike.re (H * circuitMarginalState V G ρ_init (Function.update θ m t)).trace := by
  rw [expectK, obsK]; congr 1
  let X := pauliRotGate (G m) t * stateBefore V G ρ_init θ m * (pauliRotGate (G m) t)ᴴ
  let U := circuitAfter V G θ m
  calc (X * (Uᴴ * ((1 : Matrix A A ℂ) ⊗ₖ H) * U)).trace
      = (U * (X * (Uᴴ * ((1 : Matrix A A ℂ) ⊗ₖ H)))).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    _ = (((1 : Matrix A A ℂ) ⊗ₖ H) *
          circuitJointState V G ρ_init (Function.update θ m t)).trace := by
          simp only [← Matrix.mul_assoc]
          rw [circuitAfter_conj_stateBefore, Matrix.trace_mul_comm]
    _ = (H * circuitMarginalState V G ρ_init (Function.update θ m t)).trace := by
          rw [← Matrix.trace_partialTraceLeft, Matrix.partialTraceLeft_one_kronecker_mul,
            circuitMarginalState]

/-- Evaluation of `expectO` as the two-point reduced overlap `Re Tr(ρ_B(α) ρ_B(β))`. -/
theorem expectO_eq {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {N : ℕ} (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    (G : Fin N → Matrix (A × B) (A × B) ℂ) (ρ_init : Matrix (A × B) (A × B) ℂ)
    (θ : Fin N → ℝ) (m : Fin N) (α β : ℝ) :
    expectO V G ρ_init θ m α β =
      RCLike.re (circuitMarginalState V G ρ_init (Function.update θ m α) *
        circuitMarginalState V G ρ_init (Function.update θ m β)).trace := by
  rw [expectO, obsO]; congr 1
  let X₁ := pauliRotGate (G m) α * stateBefore V G ρ_init θ m * (pauliRotGate (G m) α)ᴴ
  let X₂ := pauliRotGate (G m) β * stateBefore V G ρ_init θ m * (pauliRotGate (G m) β)ᴴ
  let U := circuitAfter V G θ m
  calc ((X₁ ⊗ₖ X₂) * ((Uᴴ ⊗ₖ Uᴴ) * bipartiteSwapB A B * (U ⊗ₖ U))).trace
      = (((U ⊗ₖ U) * (X₁ ⊗ₖ X₂) * (Uᴴ ⊗ₖ Uᴴ)) * bipartiteSwapB A B).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = (((U * X₁ * Uᴴ) ⊗ₖ (U * X₂ * Uᴴ)) * bipartiteSwapB A B).trace := by
          simp only [← Matrix.mul_kronecker_mul]
    _ = (circuitMarginalState V G ρ_init (Function.update θ m α) *
          circuitMarginalState V G ρ_init (Function.update θ m β)).trace := by
          rw [circuitAfter_conj_stateBefore, circuitAfter_conj_stateBefore,
            trace_kronecker_mul_bipartiteSwapB, circuitMarginalState, circuitMarginalState]

/-- Evaluation of `expectG` as the three-point reduced overlap `Re Tr(ρ_B(α) ρ_B(γ) ρ_B(β))`. -/
theorem expectG_eq {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {N : ℕ} (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    (G : Fin N → Matrix (A × B) (A × B) ℂ) (ρ_init : Matrix (A × B) (A × B) ℂ)
    (θ : Fin N → ℝ) (m : Fin N) (α β γ : ℝ) :
    expectG V G ρ_init θ m α β γ =
      RCLike.re (circuitMarginalState V G ρ_init (Function.update θ m α) *
        circuitMarginalState V G ρ_init (Function.update θ m γ) *
        circuitMarginalState V G ρ_init (Function.update θ m β)).trace := by
  rw [expectG, obsG]; congr 1
  let X₁ := pauliRotGate (G m) α * stateBefore V G ρ_init θ m * (pauliRotGate (G m) α)ᴴ
  let X₂ := pauliRotGate (G m) β * stateBefore V G ρ_init θ m * (pauliRotGate (G m) β)ᴴ
  let X₃ := pauliRotGate (G m) γ * stateBefore V G ρ_init θ m * (pauliRotGate (G m) γ)ᴴ
  let U := circuitAfter V G θ m
  calc (((X₁ ⊗ₖ X₂) ⊗ₖ X₃) *
        (((Uᴴ ⊗ₖ Uᴴ) ⊗ₖ Uᴴ) * tripartiteSwapB A B * ((U ⊗ₖ U) ⊗ₖ U))).trace
      = ((((U ⊗ₖ U) ⊗ₖ U) * ((X₁ ⊗ₖ X₂) ⊗ₖ X₃) * ((Uᴴ ⊗ₖ Uᴴ) ⊗ₖ Uᴴ)) *
          tripartiteSwapB A B).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = ((((U * X₁ * Uᴴ) ⊗ₖ (U * X₂ * Uᴴ)) ⊗ₖ (U * X₃ * Uᴴ)) * tripartiteSwapB A B).trace := by
          simp only [← Matrix.mul_kronecker_mul]
    _ = (circuitMarginalState V G ρ_init (Function.update θ m α) *
          circuitMarginalState V G ρ_init (Function.update θ m γ) *
          circuitMarginalState V G ρ_init (Function.update θ m β)).trace := by
          rw [circuitAfter_conj_stateBefore, circuitAfter_conj_stateBefore,
            circuitAfter_conj_stateBefore, trace_kronecker3_mul_tripartiteSwapB,
            circuitMarginalState, circuitMarginalState, circuitMarginalState]

/-- Coordinate partial derivative
`(∂/∂θ_m) U(θ) = (-i / 2) U_{> m}(θ) (G_m U_m(θ_m)) U_{< m}(θ)`. -/
theorem hasDerivAt_layeredCircuitUnitary {d : Type*} [Fintype d] [DecidableEq d] {N : ℕ}
    (V : Fin (N + 1) → Matrix d d ℂ) (G : Fin N → Matrix d d ℂ) (θ : Fin N → ℝ) (m : Fin N) :
    HasDerivAt (fun t ↦ layeredCircuitUnitary V G (Function.update θ m t))
      ((-Complex.I / 2 : ℂ) •
        (circuitAfter V G θ m * (G m * pauliRotGate (G m) (θ m)) * circuitBefore V G θ m))
      (θ m) := by
  open scoped Matrix.Norms.Frobenius in
  have heq : (fun t ↦ layeredCircuitUnitary V G (Function.update θ m t)) =
      fun t ↦ circuitAfter V G θ m * pauliRotGate (G m) t * circuitBefore V G θ m :=
    funext fun t ↦ layeredCircuitUnitary_split V G θ m t
  rw [heq]
  refine (hasDerivAt_matrix_mul_const
    (hasDerivAt_matrix_const_mul (circuitAfter V G θ m) (hasDerivAt_pauliRotGate (G m) (θ m)))
    (circuitBefore V G θ m)).congr_deriv ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Parameter-shift derivative of the reduced state `ρ_B(θ[m ↦ t])` at `t = θ m`. -/
theorem hasDerivAt_circuitMarginalState {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {N : ℕ}
    (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    {G : Fin N → Matrix (A × B) (A × B) ℂ} (ρ_init : Matrix (A × B) (A × B) ℂ)
    (θ : Fin N → ℝ) {m : Fin N} (hGm : (G m).IsHermitian) (hGm2 : G m * G m = 1) :
    HasDerivAt (fun t ↦ circuitMarginalState V G ρ_init (Function.update θ m t))
      ((1 / 2 : ℂ) •
        (circuitMarginalState V G ρ_init (Function.update θ m (θ m + Real.pi / 2)) -
          circuitMarginalState V G ρ_init (Function.update θ m (θ m - Real.pi / 2))))
      (θ m) := by
  open scoped Matrix.Norms.Frobenius in
  have hjoint_eq : (fun t ↦ circuitJointState V G ρ_init (Function.update θ m t)) =
      fun t ↦ circuitAfter V G θ m *
        (pauliRotGate (G m) t * stateBefore V G ρ_init θ m * (pauliRotGate (G m) t)ᴴ) *
        (circuitAfter V G θ m)ᴴ :=
    funext fun t ↦ (circuitAfter_conj_stateBefore V G ρ_init θ m t).symm
  have hconj := hasDerivAt_pauliRotGate_conj hGm hGm2 (stateBefore V G ρ_init θ m) (θ m)
  have hjoint : HasDerivAt (fun t ↦ circuitJointState V G ρ_init (Function.update θ m t))
      ((1 / 2 : ℂ) •
        (circuitJointState V G ρ_init (Function.update θ m (θ m + Real.pi / 2)) -
          circuitJointState V G ρ_init (Function.update θ m (θ m - Real.pi / 2))))
      (θ m) := by
    rw [hjoint_eq]
    refine (hasDerivAt_matrix_mul_const
      (hasDerivAt_matrix_const_mul (circuitAfter V G θ m) hconj)
      (circuitAfter V G θ m)ᴴ).congr_deriv ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      circuitAfter_conj_stateBefore, circuitAfter_conj_stateBefore]
  have hsub : ∀ X Y : Matrix (A × B) (A × B) ℂ,
      (X - Y).partialTraceLeft = X.partialTraceLeft - Y.partialTraceLeft := fun X Y ↦ by
    ext i j; simp [Matrix.partialTraceLeft_apply, Finset.sum_sub_distrib]
  let J := fun s ↦ circuitJointState V G ρ_init (Function.update θ m s)
  change HasDerivAt (fun t ↦ (J t).partialTraceLeft)
    ((1 / 2 : ℂ) • ((J (θ m + Real.pi / 2)).partialTraceLeft -
      (J (θ m - Real.pi / 2)).partialTraceLeft)) (θ m)
  rw [← hsub, ← Matrix.partialTraceLeft_smul]
  exact hasDerivAt_matrix_partialTraceLeft hjoint

private lemma hasDerivAt_lossTerm1 {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {N : ℕ}
    (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    {G : Fin N → Matrix (A × B) (A × B) ℂ} (ρ_init : Matrix (A × B) (A × B) ℂ)
    (H : Matrix B B ℂ) (θ : Fin N → ℝ) {m : Fin N}
    (hGm : (G m).IsHermitian) (hGm2 : G m * G m = 1) :
    HasDerivAt (fun t ↦ lossTerm1 V G ρ_init H (Function.update θ m t))
      ((1 / 2 : ℝ) * (expectK V G ρ_init H θ m (θ m + Real.pi / 2) -
        expectK V G ρ_init H θ m (θ m - Real.pi / 2))) (θ m) := by
  refine (hasDerivAt_matrix_re_trace
    (hasDerivAt_matrix_const_mul H
      (hasDerivAt_circuitMarginalState V ρ_init θ hGm hGm2))).congr_deriv ?_
  rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub,
    expectK_eq, expectK_eq]
  simp only [RCLike.re_eq_complex_re, smul_eq_mul, Complex.mul_re, Complex.sub_re]
  norm_num

/-- Exact parameter-shift partial derivative of `lossTerm1`. -/
theorem deriv_lossTerm1 {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {N : ℕ} (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    {G : Fin N → Matrix (A × B) (A × B) ℂ} (ρ_init : Matrix (A × B) (A × B) ℂ)
    (H : Matrix B B ℂ) (θ : Fin N → ℝ) {m : Fin N}
    (hGm : (G m).IsHermitian) (hGm2 : G m * G m = 1) :
    deriv (fun t ↦ lossTerm1 V G ρ_init H (Function.update θ m t)) (θ m) =
      (1 / 2 : ℝ) * (expectK V G ρ_init H θ m (θ m + Real.pi / 2) -
        expectK V G ρ_init H θ m (θ m - Real.pi / 2)) :=
  (hasDerivAt_lossTerm1 V ρ_init H θ hGm hGm2).deriv

private lemma hasDerivAt_lossTerm2 {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {N : ℕ}
    (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    {G : Fin N → Matrix (A × B) (A × B) ℂ} (ρ_init : Matrix (A × B) (A × B) ℂ)
    (β : ℝ) (θ : Fin N → ℝ) {m : Fin N}
    (hGm : (G m).IsHermitian) (hGm2 : G m * G m = 1) :
    HasDerivAt (fun t ↦ lossTerm2 V G ρ_init β (Function.update θ m t))
      (2 * β⁻¹ * (expectO V G ρ_init θ m (θ m + Real.pi / 2) (θ m) -
        expectO V G ρ_init θ m (θ m - Real.pi / 2) (θ m))) (θ m) := by
  let ρ := fun t ↦ circuitMarginalState V G ρ_init (Function.update θ m t)
  have hρ' := hasDerivAt_circuitMarginalState V ρ_init θ hGm hGm2
  have hsq_eq : (fun t ↦ lossTerm2 V G ρ_init β (Function.update θ m t)) =
      fun t ↦ (2 * β⁻¹) * RCLike.re (ρ t * ρ t).trace := by
    funext t; simp only [lossTerm2, sq, ρ]
  rw [hsq_eq]
  refine ((hasDerivAt_matrix_re_trace
    (hasDerivAt_matrix_mul hρ' hρ')).const_mul (2 * β⁻¹)).congr_deriv ?_
  congr 1
  rw [Matrix.trace_add, Matrix.trace_mul_comm (ρ (θ m))]
  dsimp only [ρ]
  rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.trace_smul, Matrix.trace_sub,
    expectO_eq, expectO_eq]
  simp only [RCLike.re_eq_complex_re, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.sub_re]
  norm_num; ring

/-- Exact parameter-shift partial derivative of `lossTerm2`. -/
theorem deriv_lossTerm2 {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {N : ℕ} (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    {G : Fin N → Matrix (A × B) (A × B) ℂ} (ρ_init : Matrix (A × B) (A × B) ℂ)
    (β : ℝ) (θ : Fin N → ℝ) {m : Fin N}
    (hGm : (G m).IsHermitian) (hGm2 : G m * G m = 1) :
    deriv (fun t ↦ lossTerm2 V G ρ_init β (Function.update θ m t)) (θ m) =
      2 * β⁻¹ * (expectO V G ρ_init θ m (θ m + Real.pi / 2) (θ m) -
        expectO V G ρ_init θ m (θ m - Real.pi / 2) (θ m)) :=
  (hasDerivAt_lossTerm2 V ρ_init β θ hGm hGm2).deriv

private lemma hasDerivAt_lossTerm3 {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {N : ℕ}
    (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    {G : Fin N → Matrix (A × B) (A × B) ℂ} (ρ_init : Matrix (A × B) (A × B) ℂ)
    (β : ℝ) (θ : Fin N → ℝ) {m : Fin N}
    (hGm : (G m).IsHermitian) (hGm2 : G m * G m = 1) :
    HasDerivAt (fun t ↦ lossTerm3 V G ρ_init β (Function.update θ m t))
      (-(3 * β⁻¹ / 4) * (expectG V G ρ_init θ m (θ m + Real.pi / 2) (θ m) (θ m) -
        expectG V G ρ_init θ m (θ m - Real.pi / 2) (θ m) (θ m))) (θ m) := by
  have hρ' := hasDerivAt_circuitMarginalState V ρ_init θ hGm hGm2
  refine ((hasDerivAt_re_trace_pow_three_eq_tripartiteSwap hρ').const_mul
    (-(β⁻¹ / 2))).congr_deriv ?_
  rw [trace_kronecker3_mul_tripartiteSwap, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_smul, Matrix.trace_sub,
    expectG_eq, expectG_eq]
  simp only [RCLike.re_eq_complex_re, smul_eq_mul, Complex.mul_re, Complex.sub_re]
  norm_num; ring

/-- Exact parameter-shift partial derivative of `lossTerm3`. -/
theorem deriv_lossTerm3 {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {N : ℕ} (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    {G : Fin N → Matrix (A × B) (A × B) ℂ} (ρ_init : Matrix (A × B) (A × B) ℂ)
    (β : ℝ) (θ : Fin N → ℝ) {m : Fin N}
    (hGm : (G m).IsHermitian) (hGm2 : G m * G m = 1) :
    deriv (fun t ↦ lossTerm3 V G ρ_init β (Function.update θ m t)) (θ m) =
      -(3 * β⁻¹ / 4) * (expectG V G ρ_init θ m (θ m + Real.pi / 2) (θ m) (θ m) -
        expectG V G ρ_init θ m (θ m - Real.pi / 2) (θ m) (θ m)) :=
  (hasDerivAt_lossTerm3 V ρ_init β θ hGm hGm2).deriv

/-- **Parameter-Shift Gradient Theorem** for the second-order truncated free energy `F₂(θ)`. -/
theorem deriv_circuitTruncatedFreeEnergy_two {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {N : ℕ}
    {V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ}
    {G : Fin N → Matrix (A × B) (A × B) ℂ}
    (hV : ∀ k, V k ∈ Matrix.unitaryGroup (A × B) ℂ)
    (hG : ∀ k, (G k).IsHermitian)
    {ρ_init : Matrix (A × B) (A × B) ℂ} (hρ : ρ_init.IsDensityMatrix)
    (H : Matrix B B ℂ) (β : ℝ) (θ : Fin N → ℝ) {m : Fin N} (hGm2 : G m * G m = 1) :
    deriv (fun t ↦
        truncatedFreeEnergy 2 H β (circuitMarginalState V G ρ_init (Function.update θ m t)))
      (θ m) =
      (1 / 2 : ℝ) * (expectK V G ρ_init H θ m (θ m + Real.pi / 2) -
        expectK V G ρ_init H θ m (θ m - Real.pi / 2)) +
      β⁻¹ * (2 * (expectO V G ρ_init θ m (θ m + Real.pi / 2) (θ m) -
          expectO V G ρ_init θ m (θ m - Real.pi / 2) (θ m)) -
        (3 / 4 : ℝ) * (expectG V G ρ_init θ m (θ m + Real.pi / 2) (θ m) (θ m) -
          expectG V G ρ_init θ m (θ m - Real.pi / 2) (θ m) (θ m))) := by
  have hdecomp : (fun t ↦
      truncatedFreeEnergy 2 H β (circuitMarginalState V G ρ_init (Function.update θ m t))) =
      fun t ↦ (lossTerm1 V G ρ_init H (Function.update θ m t) +
        lossTerm2 V G ρ_init β (Function.update θ m t) +
        lossTerm3 V G ρ_init β (Function.update θ m t)) - (3 / 2 : ℝ) * β⁻¹ :=
    funext fun t ↦
      truncatedFreeEnergy_two_circuitMarginalState_eq hV hG hρ H β (Function.update θ m t)
  rw [hdecomp]
  refine ((((hasDerivAt_lossTerm1 V ρ_init H θ (hG m) hGm2).add
    (hasDerivAt_lossTerm2 V ρ_init β θ (hG m) hGm2)).add
    (hasDerivAt_lossTerm3 V ρ_init β θ (hG m) hGm2)).sub_const ((3 / 2 : ℝ) * β⁻¹)).deriv.trans ?_
  ring

/-- Coordinate-wise parameter-space gradient vector `∇_θ F₂(θ)` of the 2-truncated free energy. -/
def circuitTruncatedFreeEnergyGrad {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {N : ℕ}
    (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    (G : Fin N → Matrix (A × B) (A × B) ℂ) (ρ_init : Matrix (A × B) (A × B) ℂ)
    (H : Matrix B B ℂ) (β : ℝ) (θ : Fin N → ℝ) : Fin N → ℝ :=
  fun m ↦ deriv (fun t ↦
    truncatedFreeEnergy 2 H β (circuitMarginalState V G ρ_init (Function.update θ m t))) (θ m)

theorem circuitTruncatedFreeEnergyGrad_def {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {N : ℕ}
    (V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ)
    (G : Fin N → Matrix (A × B) (A × B) ℂ) (ρ_init : Matrix (A × B) (A × B) ℂ)
    (H : Matrix B B ℂ) (β : ℝ) (θ : Fin N → ℝ) :
    circuitTruncatedFreeEnergyGrad V G ρ_init H β θ = fun m ↦ deriv (fun t ↦
      truncatedFreeEnergy 2 H β (circuitMarginalState V G ρ_init (Function.update θ m t)))
      (θ m) := by rfl

/-- Each coordinate of `circuitTruncatedFreeEnergyGrad` satisfies the parameter-shift formula. -/
theorem circuitTruncatedFreeEnergyGrad_apply {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {N : ℕ}
    {V : Fin (N + 1) → Matrix (A × B) (A × B) ℂ}
    {G : Fin N → Matrix (A × B) (A × B) ℂ}
    (hV : ∀ k, V k ∈ Matrix.unitaryGroup (A × B) ℂ)
    (hG : ∀ k, (G k).IsHermitian) (hG2 : ∀ k, G k * G k = 1)
    {ρ_init : Matrix (A × B) (A × B) ℂ} (hρ : ρ_init.IsDensityMatrix)
    (H : Matrix B B ℂ) (β : ℝ) (θ : Fin N → ℝ) (m : Fin N) :
    circuitTruncatedFreeEnergyGrad V G ρ_init H β θ m =
      (1 / 2 : ℝ) * (expectK V G ρ_init H θ m (θ m + Real.pi / 2) -
        expectK V G ρ_init H θ m (θ m - Real.pi / 2)) +
      β⁻¹ * (2 * (expectO V G ρ_init θ m (θ m + Real.pi / 2) (θ m) -
          expectO V G ρ_init θ m (θ m - Real.pi / 2) (θ m)) -
        (3 / 4 : ℝ) * (expectG V G ρ_init θ m (θ m + Real.pi / 2) (θ m) (θ m) -
          expectG V G ρ_init θ m (θ m - Real.pi / 2) (θ m) (θ m))) :=
  deriv_circuitTruncatedFreeEnergy_two hV hG hρ H β θ (hG2 m)

/-- Concrete 2-qubit (`Bool × Bool`, `N = 1`) non-vacuity witness where all ansatz and density-state
hypotheses hold jointly and the parameter-shift partial derivative of `F₂` is nonzero. -/
theorem exists_twoQubit_nonzero_parameterShift_deriv :
    ∃ (V : Fin 2 → Matrix (Bool × Bool) (Bool × Bool) ℂ)
      (G : Fin 1 → Matrix (Bool × Bool) (Bool × Bool) ℂ)
      (ρ_init : Matrix (Bool × Bool) (Bool × Bool) ℂ)
      (H : Matrix Bool Bool ℂ) (β : ℝ) (θ : Fin 1 → ℝ),
      (∀ k, V k ∈ Matrix.unitaryGroup (Bool × Bool) ℂ) ∧
      (∀ k, (G k).IsHermitian) ∧ (∀ k, G k * G k = 1) ∧
      ρ_init.IsDensityMatrix ∧ H.IsHermitian ∧ 0 < β ∧
      circuitTruncatedFreeEnergyGrad V G ρ_init H β θ 0 ≠ 0 := by
  let V : Fin 2 → Matrix (Bool × Bool) (Bool × Bool) ℂ := fun _ ↦ 1
  let G0 : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
    Matrix.of fun ij kl ↦ if ij = (!kl.1, !kl.2) then 1 else 0
  let G : Fin 1 → Matrix (Bool × Bool) (Bool × Bool) ℂ := fun _ ↦ G0
  let ρ_init : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
    Matrix.diagonal fun ab ↦ if ab = (false, false) then 1 else 0
  let H : Matrix Bool Bool ℂ := Matrix.diagonal fun b ↦ if b then (-1 : ℂ) else 1
  let θ : Fin 1 → ℝ := fun _ ↦ Real.pi / 2
  have hV : ∀ k, V k ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := fun _ ↦ Submonoid.one_mem _
  have hG0 : G0.IsHermitian := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp [G0]
  have hG02 : G0 * G0 = 1 := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp [G0, Matrix.mul_apply]
  have hG : ∀ k, (G k).IsHermitian := fun _ ↦ hG0
  have hG2 : ∀ k, G k * G k = 1 := fun _ ↦ hG02
  have hρ : ρ_init.IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨Matrix.posSemidef_diagonal_iff.mpr fun ab ↦ ?_, ?_⟩
    · rcases ab with ⟨a, b⟩; cases a <;> cases b <;> simp
    · simp [ρ_init, Matrix.trace, Matrix.diag_apply]
  have hH : H.IsHermitian := by ext b₁ b₂; cases b₁ <;> cases b₂ <;> simp [H]
  refine ⟨V, G, ρ_init, H, 1, θ, hV, hG, hG2, hρ, hH, zero_lt_one, ?_⟩
  rw [circuitTruncatedFreeEnergyGrad_apply hV hG hG2 hρ H 1 θ 0]
  have hupd_eq : ∀ t : ℝ, circuitMarginalState V G ρ_init (Function.update θ 0 t) =
      Matrix.diagonal fun b : Bool ↦
        if b then (((Real.sin (t / 2)) ^ 2 : ℝ) : ℂ)
        else (((Real.cos (t / 2)) ^ 2 : ℝ) : ℂ) := by
    intro t
    have hU : layeredCircuitUnitary V G (Function.update θ 0 t) =
        ((Real.cos (t / 2) : ℝ) : ℂ) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) -
          (Complex.I * ((Real.sin (t / 2) : ℝ) : ℂ)) • G0 := by
      simp [layeredCircuitUnitary, V, G, pauliRotGate_eq_cos_sub_sin hG02]
    ext b₁ b₂
    simp only [circuitMarginalState, circuitJointState, hU, Matrix.partialTraceLeft_apply]
    cases b₁ <;> cases b₂ <;>
      simp only [G0, ρ_init, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Matrix.one_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
        Fintype.sum_prod_type, Fintype.sum_bool, smul_eq_mul, RCLike.star_def, map_sub, map_mul,
        Complex.conj_I, Complex.conj_ofReal, Bool.not_false, Bool.not_true, Prod.mk.injEq,
        and_self, and_false, false_and, ↓reduceIte, reduceCtorEq, mul_zero, zero_mul, mul_one,
        add_zero, zero_add, sub_zero, zero_sub, map_zero, map_one, Complex.ofReal_pow] <;>
      ring_nf; simp [Complex.I_sq]
  have hpi : θ 0 + Real.pi / 2 = Real.pi := by dsimp [θ]; ring
  have hzero : θ 0 - Real.pi / 2 = 0 := by dsimp [θ]; ring
  have hhalf_sq : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 ∧ Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    constructor <;> nlinarith
  have hm_pi : circuitMarginalState V G ρ_init (Function.update θ 0 (θ 0 + Real.pi / 2)) =
      Matrix.diagonal fun b : Bool ↦ if b then 1 else 0 := by
    rw [hupd_eq, hpi]; ext b₁ b₂; cases b₁ <;> cases b₂ <;> simp
  have hm_0 : circuitMarginalState V G ρ_init (Function.update θ 0 (θ 0 - Real.pi / 2)) =
      Matrix.diagonal fun b : Bool ↦ if b then 0 else 1 := by
    rw [hupd_eq, hzero]; ext b₁ b₂; cases b₁ <;> cases b₂ <;> simp
  have hm_half : circuitMarginalState V G ρ_init (Function.update θ 0 (θ 0)) =
      Matrix.diagonal fun _ : Bool ↦ (1 / 2 : ℂ) := by
    rw [hupd_eq]
    have h4 : θ 0 / 2 = Real.pi / 4 := by dsimp [θ]; ring
    rw [h4, hhalf_sq.1, hhalf_sq.2]; ext b₁ b₂; cases b₁ <;> cases b₂ <;> simp
  simp only [expectK_eq, expectO_eq, expectG_eq, hm_pi, hm_0, hm_half]
  simp only [H, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  norm_num

end LayeredParameterShift

end Papers.arxiv_2005_08797
